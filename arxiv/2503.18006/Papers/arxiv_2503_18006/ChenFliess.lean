module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v1), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18006.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2503_18006.OscillatoryIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chen–Fliess Expansion and Closed-Loop Asymptotic Remainder Bounds

Second-order Chen–Fliess series expansion for control-affine systems (Lemma 1 of
`arXiv:2503.18006v1`), uniform simplex remainder bounds, the specialized closed-loop expansion
`(2.7)` with uniform compact-set remainder bound `‖R(x⁰, ε, γ)‖ ≤ C_R`,
and the Lyapunov increment expansion `(2.9)`.

## Main declarations

* `Papers.arxiv_2503_18006.chenFliessRemainder`: triple-integral remainder `ρ(t)` of the
  second-order Chen–Fliess series.
* `Papers.arxiv_2503_18006.chenFliess_expansion`: Lemma 1 (second-order Chen–Fliess expansion
  for `C²` control-affine vector fields).
* `Papers.arxiv_2503_18006.norm_chenFliessRemainder_le`: uniform simplex bound on `ρ(t)`.
* `Papers.arxiv_2503_18006.closedLoop_chenFliess_eps`: specialized expansion `(2.7)` at `t = ε`
  under non-resonance `(2.4)`.
* `Papers.arxiv_2503_18006.lyapunov_increment_expansion`: Lyapunov increment expansion `(2.9)`
  with explicit `C²` Taylor remainder bound.

## Source correspondence

* Section 2, Lemma 1 (lines 145–162), Eq. `(2.7)`,
  compact remainder bound (lines 173–175), and Eq. `(2.9)`.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral VectorField
open scoped Topology

namespace Papers.arxiv_2503_18006

/-! ### 1. Second-Order Chen–Fliess Series Expansion (Lemma 1) -/

/-- Triple-integral remainder `ρ(t)` in the second-order Chen–Fliess expansion (Lemma 1). -/
def chenFliessRemainder {n ℓ : ℕ}
    (ψ : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : Fin (ℓ + 1) → ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
    ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
      (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
        vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃)

private lemma intervalIntegral_finset_sum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hj_int : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hs_int : IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b :=
      (IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).congr
        (fun _ _ ↦ Finset.sum_apply _ _ _)
    rw [intervalIntegral.integral_add hj_int hs_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuousOn_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun u ↦ ∑ i ∈ s, f i u) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_fderiv_of_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hD : IsOpen D) {g : E → F} (hg : ContDiffOn ℝ 2 g D) :
    ContDiffOn ℝ 1 (fderiv ℝ g) D := fun y hy ↦
  ((hg y hy).contDiffAt (hD.mem_nhds hy)).fderiv_right_succ.contDiffWithinAt

private lemma contDiffOn_vecFieldDeriv {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffOn ℝ 1 f D) (hg : ContDiffOn ℝ 2 g D) :
    ContDiffOn ℝ 1 (vecFieldDeriv f g) D :=
  (contDiffOn_fderiv_of_two hD hg).clm_apply hf

private lemma hasDerivAt_comp_controlAffine {n ℓ : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {ψ : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w : Fin (ℓ + 1) → ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ D) {s : ℝ} (hsD : x s ∈ D)
    (hx : HasDerivAt x (∑ i : Fin (ℓ + 1), w i s • ψ i (x s)) s) :
    HasDerivAt (fun u ↦ Φ (x u))
      (∑ i : Fin (ℓ + 1), w i s • vecFieldDeriv (ψ i) Φ (x s)) s := by
  have hΦ_diff : DifferentiableAt ℝ Φ (x s) :=
    (hΦ.differentiableOn one_ne_zero (x s) hsD).differentiableAt (hD.mem_nhds hsD)
  have hcomp := hΦ_diff.hasFDerivAt.comp_hasDerivAt s hx
  have heq : fderiv ℝ Φ (x s) (∑ i : Fin (ℓ + 1), w i s • ψ i (x s)) =
      ∑ i : Fin (ℓ + 1), w i s • vecFieldDeriv (ψ i) Φ (x s) := by
    simp [map_sum, map_smul, vecFieldDeriv_def]
  rwa [heq] at hcomp

/-- **Lemma 1 (Chen–Fliess series expansion).** Let `D ⊆ ℝⁿ` be open, `ψ_i ∈ C²(D; ℝⁿ)` for
`i ∈ {0, …, ℓ}`, `w_i ∈ C([0, τ]; ℝ)`, and let `x : [0, τ] → D` solve
`x'(t) = ∑_{i=0}^ℓ w_i(t) ψ_i(x(t))` with `x(0) = x⁰`. Then for every `t ∈ [0, τ]`,
`x(t)` equals the second-order Chen–Fliess expansion plus `chenFliessRemainder ψ w x t`. -/
theorem chenFliess_expansion {n ℓ : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {ψ : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ : ∀ i, ContDiffOn ℝ 2 (ψ i) D)
    {τ : ℝ}
    {w : Fin (ℓ + 1) → ℝ → ℝ}
    (hw : ∀ i, ContinuousOn (w i) (Icc 0 τ))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 = x0)
    (hsol : ∀ s ∈ Icc 0 τ,
      x s ∈ D ∧ HasDerivAt x (∑ i : Fin (ℓ + 1), w i s • ψ i (x s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    x t = x0 +
      ∑ i : Fin (ℓ + 1), (∫ s₁ in (0 : ℝ)..t, w i s₁) • ψ i x0 +
      ∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1),
        (∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁, w i₁ s₁ * w i₂ s₂) •
          vecFieldDeriv (ψ i₂) (ψ i₁) x0 +
      chenFliessRemainder ψ w x t := by
  have hx_cont : ContinuousOn x (Icc 0 τ) :=
    fun s hs ↦ (hsol s hs).2.continuousAt.continuousWithinAt
  have hψ_cont : ∀ i, ContinuousOn (ψ i) D := fun i ↦ (hψ i).continuousOn
  have step_ftc : ∀ {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      ContDiffOn ℝ 1 Φ D → ∀ s ∈ Icc 0 τ,
        Φ (x s) = Φ x0 + ∑ j : Fin (ℓ + 1),
          ∫ u in (0 : ℝ)..s, w j u • vecFieldDeriv (ψ j) Φ (x u) := by
    intro Φ hΦ s hs
    have hsub : uIcc 0 s ⊆ Icc 0 τ := by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc_right hs.2
    have hdg : ContinuousOn (fderiv ℝ Φ) D := hΦ.continuousOn_fderiv_of_isOpen hD le_rfl
    have hcont_sum : ContinuousOn
        (fun u ↦ ∑ j : Fin (ℓ + 1), w j u • vecFieldDeriv (ψ j) Φ (x u)) (Icc 0 τ) := by
      refine continuousOn_finset_sum fun j _ ↦ (hw j).smul ?_
      exact (hdg.comp hx_cont fun u hu ↦ (hsol u hu).1).clm_apply
        ((hψ_cont j).comp hx_cont fun u hu ↦ (hsol u hu).1)
    have hint : ∀ j : Fin (ℓ + 1),
        IntervalIntegrable (fun u ↦ w j u • vecFieldDeriv (ψ j) Φ (x u)) volume 0 s := by
      intro j
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.1]
      exact ((hw j).mono (Icc_subset_Icc_right hs.2)).smul
        ((hdg.comp (hx_cont.mono (Icc_subset_Icc_right hs.2))
          fun u hu ↦ (hsol u (Icc_subset_Icc_right hs.2 hu)).1).clm_apply
          ((hψ_cont j).comp (hx_cont.mono (Icc_subset_Icc_right hs.2))
            fun u hu ↦ (hsol u (Icc_subset_Icc_right hs.2 hu)).1))
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hasDerivAt_comp_controlAffine hD hΦ (hsol u (hsub hu)).1 (hsol u (hsub hu)).2)
      (hcont_sum.mono hsub).intervalIntegrable
    rw [hx0] at hftc
    rw [intervalIntegral_finset_sum (fun j _ ↦ hint j)] at hftc
    exact (eq_add_of_sub_eq hftc.symm).trans (add_comm _ _)
  have hsub_t : uIcc 0 t ⊆ Icc 0 τ := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hcont_rhs : ContinuousOn (fun s₁ ↦ ∑ i : Fin (ℓ + 1), w i s₁ • ψ i (x s₁)) (Icc 0 τ) :=
    continuousOn_finset_sum fun i _ ↦
      (hw i).smul ((hψ_cont i).comp hx_cont fun u hu ↦ (hsol u hu).1)
  have hint_rhs : ∀ i : Fin (ℓ + 1),
      IntervalIntegrable (fun s₁ ↦ w i s₁ • ψ i (x s₁)) volume 0 t := by
    intro i
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    exact ((hw i).mono (Icc_subset_Icc_right ht.2)).smul
      ((hψ_cont i).comp (hx_cont.mono (Icc_subset_Icc_right ht.2))
        fun u hu ↦ (hsol u (Icc_subset_Icc_right ht.2 hu)).1)
  have hx_eq1 : x t = x0 + ∑ i : Fin (ℓ + 1), ∫ s₁ in (0 : ℝ)..t, w i s₁ • ψ i (x s₁) := by
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun s₁ hs₁ ↦ (hsol s₁ (hsub_t hs₁)).2)
      (hcont_rhs.mono hsub_t).intervalIntegrable
    rw [hx0] at hftc
    rw [intervalIntegral_finset_sum (fun i _ ↦ hint_rhs i)] at hftc
    exact (eq_add_of_sub_eq hftc.symm).trans (add_comm _ _)
  rw [hx_eq1]
  have hterm : ∀ i₁ : Fin (ℓ + 1),
      (∫ s₁ in (0 : ℝ)..t, w i₁ s₁ • ψ i₁ (x s₁)) =
      (∫ s₁ in (0 : ℝ)..t, w i₁ s₁) • ψ i₁ x0 +
      ∑ i₂ : Fin (ℓ + 1),
        (∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁, w i₁ s₁ * w i₂ s₂) •
          vecFieldDeriv (ψ i₂) (ψ i₁) x0 +
      ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
        ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
          (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
            vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃) := by
    intro i₁
    have hψ1 : ContDiffOn ℝ 1 (ψ i₁) D := (hψ i₁).of_le one_le_two
    have h_inner1 : ∀ s₁ ∈ uIcc 0 t,
        w i₁ s₁ • ψ i₁ (x s₁) =
        w i₁ s₁ • ψ i₁ x0 +
        ∑ i₂ : Fin (ℓ + 1),
          ∫ s₂ in (0 : ℝ)..s₁, (w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂) := by
      intro s₁ hs₁
      rw [step_ftc hψ1 s₁ (hsub_t hs₁), smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [← intervalIntegral.integral_smul]
      refine integral_congr fun s₂ _ ↦ ?_
      rw [smul_smul]
    rw [integral_congr h_inner1]
    have h_int_const : IntervalIntegrable (fun s₁ ↦ w i₁ s₁ • ψ i₁ x0) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      exact ((hw i₁).mono (Icc_subset_Icc_right ht.2)).smul continuousOn_const
    have h_int_j : ∀ i₂ : Fin (ℓ + 1),
        IntervalIntegrable
          (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..s₁, (w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂))
          volume 0 t := by
      intro i₂
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      have hL1 : ContDiffOn ℝ 1 (vecFieldDeriv (ψ i₂) (ψ i₁)) D :=
        contDiffOn_vecFieldDeriv hD ((hψ i₂).of_le one_le_two) (hψ i₁)
      have hcont_g : ContinuousOn
          (fun s₂ ↦ w i₂ s₂ • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂)) (Icc 0 t) :=
        ((hw i₂).mono (Icc_subset_Icc_right ht.2)).smul
          (hL1.continuousOn.comp (hx_cont.mono (Icc_subset_Icc_right ht.2))
            fun u hu ↦ (hsol u (Icc_subset_Icc_right ht.2 hu)).1)
      have hprim : ContinuousOn
          (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..s₁, w i₂ s₂ • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂))
          (Icc 0 t) := by
        have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (by rw [uIcc_of_le ht.1]; exact hcont_g.integrableOn_Icc)
        rwa [uIcc_of_le ht.1] at hp
      have heq_f : EqOn
          (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..s₁, (w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂))
          (fun s₁ ↦ w i₁ s₁ • ∫ s₂ in (0 : ℝ)..s₁, w i₂ s₂ • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂))
          (Icc 0 t) := by
        intro s₁ _
        dsimp only
        rw [← intervalIntegral.integral_smul]
        exact integral_congr fun s₂ _ ↦ (smul_smul _ _ _).symm
      exact (((hw i₁).mono (Icc_subset_Icc_right ht.2)).smul hprim).congr heq_f
    have h_int_j_sum : IntervalIntegrable
        (fun s₁ ↦ ∑ i₂ : Fin (ℓ + 1), ∫ s₂ in (0 : ℝ)..s₁,
          (w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂)) volume 0 t :=
      (IntervalIntegrable.sum Finset.univ fun i₂ _ ↦ h_int_j i₂).congr
        (fun _ _ ↦ Finset.sum_apply _ _ _)
    rw [intervalIntegral.integral_add h_int_const h_int_j_sum,
      intervalIntegral.integral_smul_const, intervalIntegral_finset_sum fun i₂ _ ↦ h_int_j i₂,
      add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    have hL1 : ContDiffOn ℝ 1 (vecFieldDeriv (ψ i₂) (ψ i₁)) D :=
      contDiffOn_vecFieldDeriv hD ((hψ i₂).of_le one_le_two) (hψ i₁)
    have h_inner2 : ∀ s₁ ∈ uIcc 0 t,
        (∫ s₂ in (0 : ℝ)..s₁, (w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂)) =
        (∫ s₂ in (0 : ℝ)..s₁, w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) x0 +
        ∑ i₃ : Fin (ℓ + 1),
          ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
            (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃) := by
      intro s₁ hs₁
      have hs₁_mem := hsub_t hs₁
      have hsub_s₁ : uIcc 0 s₁ ⊆ Icc 0 τ := by
        rw [uIcc_of_le hs₁_mem.1]
        exact Icc_subset_Icc_right hs₁_mem.2
      have h_s2 : ∀ s₂ ∈ uIcc 0 s₁,
          (w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) (x s₂) =
          (w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) x0 +
          ∑ i₃ : Fin (ℓ + 1),
            ∫ s₃ in (0 : ℝ)..s₂, (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃) := by
        intro s₂ hs₂
        rw [step_ftc hL1 s₂ (hsub_s₁ hs₂), smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
        rw [← intervalIntegral.integral_smul]
        refine integral_congr fun s₃ _ ↦ ?_
        rw [smul_smul, mul_assoc]
      rw [integral_congr h_s2]
      have h_s2_const : IntervalIntegrable
          (fun s₂ ↦ (w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) x0) volume 0 s₁ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hs₁_mem.1]
        exact (continuousOn_const.mul ((hw i₂).mono (Icc_subset_Icc_right hs₁_mem.2))).smul
          continuousOn_const
      have h_s2_k : ∀ i₃ : Fin (ℓ + 1),
          IntervalIntegrable
            (fun s₂ ↦ ∫ s₃ in (0 : ℝ)..s₂, (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
            volume 0 s₁ := by
        intro i₃
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hs₁_mem.1]
        have hcont_h : ContinuousOn
            (fun s₃ ↦ w i₃ s₃ • vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
            (Icc 0 s₁) :=
          ((hw i₃).mono (Icc_subset_Icc_right hs₁_mem.2)).smul
            (((hL1.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply (hψ_cont i₃)).comp
              (hx_cont.mono (Icc_subset_Icc_right hs₁_mem.2))
              fun u hu ↦ (hsol u (Icc_subset_Icc_right hs₁_mem.2 hu)).1)
        have hprim2 : ContinuousOn
            (fun s₂ ↦ ∫ s₃ in (0 : ℝ)..s₂,
              w i₃ s₃ • vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
            (Icc 0 s₁) := by
          have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
            (by rw [uIcc_of_le hs₁_mem.1]; exact hcont_h.integrableOn_Icc)
          rwa [uIcc_of_le hs₁_mem.1] at hp
        have heq_h : EqOn
            (fun s₂ ↦ ∫ s₃ in (0 : ℝ)..s₂, (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
            (fun s₂ ↦ (w i₁ s₁ * w i₂ s₂) • ∫ s₃ in (0 : ℝ)..s₂,
              w i₃ s₃ • vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
            (Icc 0 s₁) := by
          intro s₂ _
          dsimp only
          rw [← intervalIntegral.integral_smul]
          exact integral_congr fun s₃ _ ↦ by rw [smul_smul, mul_assoc]
        exact ((continuousOn_const.mul ((hw i₂).mono (Icc_subset_Icc_right hs₁_mem.2))).smul
          hprim2).congr heq_h
      have h_s2_sum : IntervalIntegrable
          (fun s₂ ↦ ∑ i₃ : Fin (ℓ + 1), ∫ s₃ in (0 : ℝ)..s₂,
            (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃)) volume 0 s₁ :=
        (IntervalIntegrable.sum Finset.univ fun i₃ _ ↦ h_s2_k i₃).congr
          (fun _ _ ↦ Finset.sum_apply _ _ _)
      rw [intervalIntegral.integral_add h_s2_const h_s2_sum,
          intervalIntegral.integral_smul_const,
          intervalIntegral_finset_sum fun i₃ _ ↦ h_s2_k i₃]
    rw [integral_congr h_inner2]
    have h_out_const : IntervalIntegrable
        (fun s₁ ↦ (∫ s₂ in (0 : ℝ)..s₁, w i₁ s₁ * w i₂ s₂) • vecFieldDeriv (ψ i₂) (ψ i₁) x0)
        volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      have hprim3 : ContinuousOn (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..s₁, w i₂ s₂) (Icc 0 t) := by
        have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (by rw [uIcc_of_le ht.1]
              exact ((hw i₂).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc)
        rwa [uIcc_of_le ht.1] at hp
      have heq_c : EqOn (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..s₁, w i₁ s₁ * w i₂ s₂)
          (fun s₁ ↦ w i₁ s₁ * ∫ s₂ in (0 : ℝ)..s₁, w i₂ s₂) (Icc 0 t) := fun s₁ _ ↦
        intervalIntegral.integral_const_mul _ _
      exact ((((hw i₁).mono (Icc_subset_Icc_right ht.2)).mul hprim3).congr heq_c).smul
        continuousOn_const
    have h_out_k : ∀ i₃ : Fin (ℓ + 1),
        IntervalIntegrable
          (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
            (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
          volume 0 t := by
      intro i₃
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      have hcont_h : ContinuousOn
          (fun s₃ ↦ w i₃ s₃ • vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
          (Icc 0 t) :=
        ((hw i₃).mono (Icc_subset_Icc_right ht.2)).smul
          (((hL1.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply (hψ_cont i₃)).comp
            (hx_cont.mono (Icc_subset_Icc_right ht.2))
            fun u hu ↦ (hsol u (Icc_subset_Icc_right ht.2 hu)).1)
      have hprim_s3 : ContinuousOn
          (fun s₂ ↦ ∫ s₃ in (0 : ℝ)..s₂,
            w i₃ s₃ • vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
          (Icc 0 t) := by
        have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (by rw [uIcc_of_le ht.1]; exact hcont_h.integrableOn_Icc)
        rwa [uIcc_of_le ht.1] at hp
      have hcont_s2 : ContinuousOn
          (fun s₂ ↦ w i₂ s₂ • ∫ s₃ in (0 : ℝ)..s₂,
            w i₃ s₃ • vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
          (Icc 0 t) :=
        ((hw i₂).mono (Icc_subset_Icc_right ht.2)).smul hprim_s3
      have hprim_s2 : ContinuousOn
          (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..s₁, w i₂ s₂ • ∫ s₃ in (0 : ℝ)..s₂,
            w i₃ s₃ • vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
          (Icc 0 t) := by
        have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (by rw [uIcc_of_le ht.1]; exact hcont_s2.integrableOn_Icc)
        rwa [uIcc_of_le ht.1] at hp
      have heq_o : EqOn
          (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
            (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
          (fun s₁ ↦ w i₁ s₁ • ∫ s₂ in (0 : ℝ)..s₁, w i₂ s₂ • ∫ s₃ in (0 : ℝ)..s₂,
            w i₃ s₃ • vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))
          (Icc 0 t) := by
        intro s₁ _
        dsimp only
        rw [← intervalIntegral.integral_smul]
        refine integral_congr fun s₂ _ ↦ ?_
        rw [← intervalIntegral.integral_smul]
        rw [← intervalIntegral.integral_smul]
        refine integral_congr fun s₃ _ ↦ ?_
        rw [smul_smul, smul_smul, mul_assoc]
      exact (((hw i₁).mono (Icc_subset_Icc_right ht.2)).smul hprim_s2).congr heq_o
    have h_out_sum : IntervalIntegrable
        (fun s₁ ↦ ∑ i₃ : Fin (ℓ + 1), ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
          (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
            vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃)) volume 0 t :=
      (IntervalIntegrable.sum Finset.univ fun i₃ _ ↦ h_out_k i₃).congr
        (fun _ _ ↦ Finset.sum_apply _ _ _)
    rw [intervalIntegral.integral_add h_out_const h_out_sum,
      intervalIntegral.integral_smul_const, intervalIntegral_finset_sum fun i₃ _ ↦ h_out_k i₃]
  simp only [hterm, Finset.sum_add_distrib, chenFliessRemainder]
  abel

/-! ### 2. Simplex Bound on Remainder & Closed-Loop Expansion `(2.7)` -/

private lemma cle_intervalIntegral_comm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] F) (f : ℝ → E) (a b : ℝ) :
    L (∫ s in a..b, f s) = ∫ s in a..b, L (f s) := by
  simp only [intervalIntegral, map_sub, L.integral_comp_comm]

/-- Weighted simplex bound on `T (chenFliessRemainder ψ w x t)` for any continuous linear
equivalence `T` and `0 ≤ t`. -/
theorem norm_chenFliessRemainder_equiv_le {n ℓ : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {ψ : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w : Fin (ℓ + 1) → ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {t M₃ : ℝ} (ht : 0 ≤ t)
    {B : Fin (ℓ + 1) → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hw_bound : ∀ i, ∀ s ∈ Icc 0 t, |w i s| ≤ B i)
    (hψ_bound : ∀ i₁ i₂ i₃, ∀ s ∈ Icc 0 t,
      ‖T (vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s))‖ ≤ M₃) :
    ‖T (chenFliessRemainder ψ w x t)‖ ≤
      (∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
        B i₁ * B i₂ * B i₃) * M₃ * (t ^ 3 / 6) := by
  have hterm : ∀ i₁ i₂ i₃ : Fin (ℓ + 1),
      ‖∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
        (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
          T (vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))‖ ≤
      B i₁ * B i₂ * B i₃ * M₃ * (t ^ 3 / 6) := by
    intro i₁ i₂ i₃
    have h_s1 : ∀ s₁ ∈ Ioc 0 t,
        ‖∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
          (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
            T (vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))‖ ≤
        B i₁ * B i₂ * B i₃ * M₃ * (s₁ ^ 2 / 2) := by
      intro s₁ hs₁
      have hs₁_nonneg : 0 ≤ s₁ := hs₁.1.le
      have h_s2 : ∀ s₂ ∈ Ioc 0 s₁,
          ‖∫ s₃ in (0 : ℝ)..s₂,
            (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              T (vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))‖ ≤
          B i₁ * B i₂ * B i₃ * M₃ * s₂ := by
        intro s₂ hs₂
        have hs₂_nonneg : 0 ≤ s₂ := hs₂.1.le
        have h_s3 : ∀ s₃ ∈ uIoc 0 s₂,
            ‖(w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              T (vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))‖ ≤
            B i₁ * B i₂ * B i₃ * M₃ := by
          intro s₃ hs₃
          rw [uIoc_of_le hs₂_nonneg] at hs₃
          have hs₃_mem : s₃ ∈ Icc 0 t := ⟨hs₃.1.le, hs₃.2.trans (hs₂.2.trans hs₁.2)⟩
          have hs₂_mem : s₂ ∈ Icc 0 t := ⟨hs₂_nonneg, hs₂.2.trans hs₁.2⟩
          have hs₁_mem : s₁ ∈ Icc 0 t := ⟨hs₁_nonneg, hs₁.2⟩
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (mul_le_mul (hw_bound i₁ s₁ hs₁_mem) (hw_bound i₂ s₂ hs₂_mem)
              (abs_nonneg _) (hB i₁)) (hw_bound i₃ s₃ hs₃_mem) (abs_nonneg _)
              (mul_nonneg (hB i₁) (hB i₂)))
            (hψ_bound i₁ i₂ i₃ s₃ hs₃_mem) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hB i₁) (hB i₂)) (hB i₃))
        refine (intervalIntegral.norm_integral_le_of_norm_le_const h_s3).trans ?_
        rw [sub_zero, abs_of_nonneg hs₂_nonneg]
      refine (intervalIntegral.norm_integral_le_of_norm_le hs₁_nonneg
        (ae_of_all _ fun s₂ hs₂ ↦ h_s2 s₂ hs₂) ?_).trans ?_
      · exact (continuous_const.mul continuous_id).intervalIntegrable 0 s₁
      · rw [intervalIntegral.integral_const_mul]
        have hint_s2 : ∫ s₂ in (0 : ℝ)..s₁, s₂ = s₁ ^ 2 / 2 := by
          have hd : ∀ u ∈ uIcc 0 s₁, HasDerivAt (fun z ↦ z ^ 2 / 2) u u := fun u _ ↦ by
            have h2 := ((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const 2
            convert h2 using 1 <;> [ext z; skip] <;> simp [sq]
          rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
          ring
        rw [hint_s2]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht
      (ae_of_all _ fun s₁ hs₁ ↦ h_s1 s₁ hs₁) ?_).trans ?_
    · exact (continuous_const.mul ((continuous_pow 2).div_const 2)).intervalIntegrable 0 t
    · rw [intervalIntegral.integral_const_mul]
      have hint_s1 : ∫ s₁ in (0 : ℝ)..t, s₁ ^ 2 / 2 = t ^ 3 / 6 := by
        have hd : ∀ u ∈ uIcc 0 t, HasDerivAt (fun z ↦ z ^ 3 / 6) (u ^ 2 / 2) u := fun u _ ↦ by
          have h3 := ((hasDerivAt_id u).mul ((hasDerivAt_id u).mul (hasDerivAt_id u))).div_const 6
          convert h3 using 1 <;> [ext z; skip] <;> [(simp; ring); (simp; ring)]
        rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
        ring
      rw [hint_s1]
  have hT_rem : T (chenFliessRemainder ψ w x t) =
      ∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
        ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
          (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
            T (vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃)) := by
    simp only [chenFliessRemainder, map_sum, cle_intervalIntegral_comm, map_smul]
  rw [hT_rem]
  calc ‖∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
          ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
            (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
              T (vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))‖
      ≤ ∑ i₁ : Fin (ℓ + 1),
          ‖∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
            ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..s₁, ∫ s₃ in (0 : ℝ)..s₂,
              (w i₁ s₁ * w i₂ s₂ * w i₃ s₃) •
                T (vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s₃))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
          B i₁ * B i₂ * B i₃ * M₃ * (t ^ 3 / 6) := by
        refine Finset.sum_le_sum fun i₁ _ ↦ (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun i₂ _ ↦ (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun i₃ _ ↦ hterm i₁ i₂ i₃
    _ = (∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
          B i₁ * B i₂ * B i₃) * M₃ * (t ^ 3 / 6) := by
        simp [Finset.sum_mul]

/-- Uniform simplex bound on the triple-integral Chen–Fliess remainder `ρ(t)` for `0 ≤ t`. -/
theorem norm_chenFliessRemainder_le {n ℓ : ℕ}
    {ψ : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w : Fin (ℓ + 1) → ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {t M₃ : ℝ} (ht : 0 ≤ t)
    {B : Fin (ℓ + 1) → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hw_bound : ∀ i, ∀ s ∈ Icc 0 t, |w i s| ≤ B i)
    (hψ_bound : ∀ i₁ i₂ i₃, ∀ s ∈ Icc 0 t,
      ‖vecFieldDeriv (ψ i₃) (vecFieldDeriv (ψ i₂) (ψ i₁)) (x s)‖ ≤ M₃) :
    ‖chenFliessRemainder ψ w x t‖ ≤
      (∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
        B i₁ * B i₂ * B i₃) * M₃ * (t ^ 3 / 6) :=
  norm_chenFliessRemainder_equiv_le (ContinuousLinearEquiv.refl ℝ _) ht hB hw_bound hψ_bound

private lemma fin_sum_cast {E : Type*} [AddCommMonoid E] {a b : ℕ} (h : a = b)
    (f : Fin b → E) :
    (∑ i : Fin a, f (Fin.cast h i)) = ∑ i : Fin b, f i := by
  subst h
  rfl

private lemma sum_toList_map {α E : Type*} [AddCommMonoid E] (S : Finset α) (f : α → E) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  classical
  induction S using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [((Finset.toList_cons ha).map f).sum_eq, List.map_cons, List.sum_cons, ih, Finset.sum_cons]

/-- **Weighted closed-loop Chen–Fliess expansion at `t = ε` (Eq. `(2.7)`).**
For any continuous linear equivalence `T : ℝⁿ ≃L[ℝ] ℝⁿ` (such as a diagonal homogeneous scaling
operator), the closed-loop remainder `R(x⁰, ε, γ)` satisfies `‖T R(x⁰, ε, γ)‖ ≤ C_R` whenever the
`T`-transformed second and third directional derivatives are bounded by `M₂` and `M₃`. -/
theorem closedLoop_chenFliess_eps_equiv {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)}
    (hS_ne : ∀ I ∈ S, I.1 ≠ I.2)
    {κ : Fin m × Fin m → ℕ} (hκ : IsNonresonant S κ)
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg0 : ContDiffOn ℝ 2 g0 D)
    (hgI : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 2 (gI I k) D)
    (hgI_supp : ∀ I ∈ S, ∀ k : Fin m, k ≠ I.1 → k ≠ I.2 → gI I k = 0)
    {γ ε ε_bar M₂ M₃ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ ε_bar) (hM₃ : 0 ≤ M₃)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 = x0)
    (hsol : IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D (Icc 0 ε) x)
    (hM₂_g0 : ‖T (vecFieldDeriv g0 g0 x0)‖ ≤ M₂)
    (hM₂_gI : ∀ I ∈ S, ‖T (VectorField.lieBracket ℝ g0 (gI I I.2) x0)‖ ≤ M₂)
    (hM₃_bound : ∀ h₁ h₂ h₃ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (h₁ = g0 ∨ ∃ I ∈ S, ∃ k : Fin m, h₁ = gI I k) →
      (h₂ = g0 ∨ ∃ I ∈ S, ∃ k : Fin m, h₂ = gI I k) →
      (h₃ = g0 ∨ ∃ I ∈ S, ∃ k : Fin m, h₃ = gI I k) →
      ∀ s ∈ Icc 0 ε, ‖T (vecFieldDeriv h₃ (vecFieldDeriv h₂ h₁) (x s))‖ ≤ M₃) :
    let B_osc : ℝ := 2 * |γ| * Real.sqrt ((S.sup κ : ℕ) : ℝ) * Real.sqrt Real.pi
    let C_R : ℝ :=
      (Real.sqrt ε_bar / 2) * M₂ +
      (|γ| / Real.sqrt Real.pi) * (∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) * M₂) +
      ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ *
        (max (ε_bar ^ ((3 : ℝ) / 2)) 1 / 6)
    ∃ R_eps : EuclideanSpace ℝ (Fin n),
      x ε = x0 +
        ε • (g0 x0 +
          γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) +
        (ε ^ ((3 : ℝ) / 2)) • R_eps ∧
      ‖T R_eps‖ ≤ C_R := by
  let pairs : List (Fin m × Fin m) := S.toList
  have hpairs_nodup : pairs.Nodup := Finset.nodup_toList S
  have hpairs_mem : ∀ I, I ∈ pairs ↔ I ∈ S := fun I ↦ Finset.mem_toList
  let ℓ := 2 * pairs.length
  let idxOf : Fin ℓ → (Fin m × Fin m) × Bool := fun r ↦
    let q := r.1 / 2
    have hq : q < pairs.length := Nat.div_lt_of_lt_mul r.2
    (pairs[q], decide (r.1 % 2 = 1))
  let ψ : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    Fin.cases g0 fun r ↦
      let p := idxOf r
      if p.2 then gI p.1 p.1.2 else gI p.1 p.1.1
  let w : Fin (ℓ + 1) → ℝ → ℝ :=
    Fin.cases (fun _ ↦ 1) fun r t ↦
      let p := idxOf r
      if p.2 then γ * oscillatingInput m κ p.1 ε p.1.2 t
      else γ * oscillatingInput m κ p.1 ε p.1.1 t
  have hψ_smooth : ∀ i : Fin (ℓ + 1), ContDiffOn ℝ 2 (ψ i) D := by
    refine Fin.cases hg0 fun r ↦ ?_
    dsimp only [ψ, Fin.cases_succ]
    have hmem : (idxOf r).1 ∈ S := (hpairs_mem _).mp (List.getElem_mem _)
    split_ifs
    · exact hgI _ hmem _
    · exact hgI _ hmem _
  have hw_cont : ∀ i : Fin (ℓ + 1), ContinuousOn (w i) (Icc 0 ε) := by
    refine Fin.cases continuousOn_const fun r ↦ ?_
    dsimp only [w, Fin.cases_succ]
    simp only [oscillatingInput_def]
    split_ifs <;> fun_prop
  have hsum_pairs : ∀ (F : (Fin m × Fin m) × Bool → EuclideanSpace ℝ (Fin n)),
      (∑ r : Fin ℓ, F (idxOf r)) =
        (pairs.map fun I ↦ F (I, false) + F (I, true)).sum := by
    intro F
    have hgen : ∀ (L : List (Fin m × Fin m)),
        (∑ r : Fin (2 * L.length), F (L[r.1 / 2], decide (r.1 % 2 = 1))) =
          (L.map fun I ↦ F (I, false) + F (I, true)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        have h2 : 2 * (hd :: tl).length = 2 + 2 * tl.length := by simp; omega
        refine (fin_sum_cast h2 fun k : Fin (2 + 2 * tl.length) ↦
          F ((hd :: tl)[k.1 / 2], decide (k.1 % 2 = 1))).trans ?_
        rw [Fin.sum_univ_add, Fin.sum_univ_two]
        have h1div : 1 / 2 = 0 := rfl
        simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one,
          Nat.zero_mod, zero_ne_one, decide_false,
          List.getElem_cons_zero, h1div, Nat.mod_succ, decide_true,
          List.map_cons, List.sum_cons]
        have htail : (∑ i : Fin (2 * tl.length),
            F ((hd :: tl)[(2 + i.1) / 2], decide ((2 + i.1) % 2 = 1))) =
            ∑ i : Fin (2 * tl.length), F (tl[i.1 / 2], decide (i.1 % 2 = 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hd' : (2 + i.1) / 2 = i.1 / 2 + 1 := by omega
          have hm' : (2 + i.1) % 2 = i.1 % 2 := by omega
          simp only [hd', hm', List.getElem_cons_succ]
        rw [htail, ih, add_assoc]
    exact hgen pairs
  have hsum_field : ∀ y : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      (∑ i : Fin (ℓ + 1), w i t • ψ i y) = closedLoopField S κ g0 gI γ ε y t := by
    intro y t
    rw [Fin.sum_univ_succ]
    simp only [w, ψ, Fin.cases_zero, Fin.cases_succ, one_smul, closedLoopField_def]
    congr 1
    have hpair_sum : ∀ I ∈ S,
        (∑ k : Fin m, oscillatingInput m κ I ε k t • gI I k y) =
          oscillatingInput m κ I ε I.1 t • gI I I.1 y +
          oscillatingInput m κ I ε I.2 t • gI I I.2 y := by
      intro I hI
      have hne : I.1 ≠ I.2 := hS_ne I hI
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I.1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ I.2⟩)]
      have hzero : ∑ k ∈ (Finset.univ.erase I.1).erase I.2,
          oscillatingInput m κ I ε k t • gI I k y = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk2 : k ≠ I.2 := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ I.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hgI_supp I hI k hk1 hk2]
      rw [hzero, add_zero]
    have hS_eq : (∑ I ∈ S, ∑ k : Fin m, oscillatingInput m κ I ε k t • gI I k y) =
        (pairs.map fun I ↦
          oscillatingInput m κ I ε I.1 t • gI I I.1 y +
          oscillatingInput m κ I ε I.2 t • gI I I.2 y).sum := by
      rw [← sum_toList_map S]
      exact congrArg List.sum (List.map_congr_left fun I hI ↦ hpair_sum I ((hpairs_mem I).mp hI))
    rw [hS_eq, hsum_pairs (fun p ↦
      (if p.2 then γ * oscillatingInput m κ p.1 ε p.1.2 t
       else γ * oscillatingInput m κ p.1 ε p.1.1 t) •
      (if p.2 then gI p.1 p.1.2 else gI p.1 p.1.1) y)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsmul_list : ∀ (L : List (Fin m × Fin m)),
        (L.map fun I ↦
          (γ * oscillatingInput m κ I ε I.1 t) • gI I I.1 y +
          (γ * oscillatingInput m κ I ε I.2 t) • gI I I.2 y).sum =
        γ • (L.map fun I ↦
          oscillatingInput m κ I ε I.1 t • gI I I.1 y +
          oscillatingInput m κ I ε I.2 t • gI I I.2 y).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [mul_smul, mul_smul, ← smul_add, ih, ← smul_add, add_assoc]
    exact hsmul_list pairs
  have hsol' : ∀ s ∈ Icc 0 ε,
      x s ∈ D ∧ HasDerivAt x (∑ i : Fin (ℓ + 1), w i s • ψ i (x s)) s := by
    intro s hs
    refine ⟨(hsol s hs).1, ?_⟩
    rw [hsum_field (x s) s]
    exact (hsol s hs).2
  have hexp := chenFliess_expansion hD hψ_smooth hw_cont hx0 hsol' ⟨hε.le, le_rfl⟩
  have h1st : (∑ i : Fin (ℓ + 1), (∫ s₁ in (0 : ℝ)..ε, w i s₁) • ψ i x0) = ε • g0 x0 := by
    rw [Fin.sum_univ_succ]
    simp only [w, ψ, Fin.cases_zero, Fin.cases_succ, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
    have hzero : ∀ r : Fin ℓ,
        (∫ s₁ in (0 : ℝ)..ε,
          if (idxOf r).2 then γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.2 s₁
          else γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.1 s₁) = 0 := by
      intro r
      have hmem : (idxOf r).1 ∈ S := (hpairs_mem _).mp (List.getElem_mem _)
      have hk : 0 < κ (idxOf r).1 := hκ.1 _ hmem
      have hne : (idxOf r).1.1 ≠ (idxOf r).1.2 := hS_ne _ hmem
      split_ifs
      · simp only [oscillatingInput_snd κ _ hne, ← mul_assoc, intervalIntegral.integral_const_mul,
          integral_sin_osc hε hk, mul_zero]
      · simp only [oscillatingInput_fst, ← mul_assoc, intervalIntegral.integral_const_mul,
          integral_cos_osc hε hk, mul_zero]
    simp only [hzero, zero_smul, Finset.sum_const_zero, add_zero]
  have h2nd : (∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1),
      (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁, w i₁ s₁ * w i₂ s₂) •
        vecFieldDeriv (ψ i₂) (ψ i₁) x0) =
      (ε ^ 2 / 2) • vecFieldDeriv g0 g0 x0 +
      (ε • (γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) -
        (ε ^ ((3 : ℝ) / 2) * γ / Real.sqrt Real.pi) •
          ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
            VectorField.lieBracket ℝ g0 (gI I I.2) x0) := by
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    simp only [w, ψ, Fin.cases_zero, Fin.cases_succ, one_mul, mul_one]
    have h00 : (∫ s₁ in (0 : ℝ)..ε, ∫ _s₂ in (0 : ℝ)..s₁, (1 : ℝ)) • vecFieldDeriv g0 g0 x0 =
        (ε ^ 2 / 2) • vecFieldDeriv g0 g0 x0 := by
      congr 1
      have h1 : ∀ s₁ : ℝ, (∫ _s₂ in (0 : ℝ)..s₁, (1 : ℝ)) = s₁ := fun s₁ ↦ by simp
      simp_rw [h1]
      have hd : ∀ u ∈ uIcc 0 ε, HasDerivAt (fun z ↦ z ^ 2 / 2) u u := fun u _ ↦ by
        have h2 := ((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const 2
        convert h2 using 1 <;> [ext z; skip] <;> simp [sq]
      rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have hcross_g0 :
        (∑ r : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            if (idxOf r).2 then γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.2 s₂
            else γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.1 s₂) •
            vecFieldDeriv (if (idxOf r).2 then gI (idxOf r).1 (idxOf r).1.2
              else gI (idxOf r).1 (idxOf r).1.1) g0 x0) +
        (∑ r : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            if (idxOf r).2 then γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.2 s₁
            else γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.1 s₁) •
            vecFieldDeriv g0 (if (idxOf r).2 then gI (idxOf r).1 (idxOf r).1.2
              else gI (idxOf r).1 (idxOf r).1.1) x0) =
        -((ε ^ ((3 : ℝ) / 2) * γ / Real.sqrt Real.pi) •
          ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
            VectorField.lieBracket ℝ g0 (gI I I.2) x0) := by
      rw [← Finset.sum_add_distrib, hsum_pairs (fun p ↦
        (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
          if p.2 then γ * oscillatingInput m κ p.1 ε p.1.2 s₂
          else γ * oscillatingInput m κ p.1 ε p.1.1 s₂) •
          vecFieldDeriv (if p.2 then gI p.1 p.1.2 else gI p.1 p.1.1) g0 x0 +
        (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
          if p.2 then γ * oscillatingInput m κ p.1 ε p.1.2 s₁
          else γ * oscillatingInput m κ p.1 ε p.1.1 s₁) •
          vecFieldDeriv g0 (if p.2 then gI p.1 p.1.2 else gI p.1 p.1.1) x0)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpair_term : ∀ I ∈ pairs,
          ((∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            γ * oscillatingInput m κ I ε I.1 s₂) • vecFieldDeriv (gI I I.1) g0 x0 +
           (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            γ * oscillatingInput m κ I ε I.1 s₁) • vecFieldDeriv g0 (gI I I.1) x0) +
          ((∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            γ * oscillatingInput m κ I ε I.2 s₂) • vecFieldDeriv (gI I I.2) g0 x0 +
           (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            γ * oscillatingInput m κ I ε I.2 s₁) • vecFieldDeriv g0 (gI I I.2) x0) =
          -((ε ^ ((3 : ℝ) / 2) * γ / Real.sqrt Real.pi) •
            ((1 / Real.sqrt (κ I : ℝ)) • VectorField.lieBracket ℝ g0 (gI I I.2) x0)) := by
        intro I hI
        have hIS : I ∈ S := (hpairs_mem I).mp hI
        have hk : 0 < κ I := hκ.1 I hIS
        have hne : I.1 ≠ I.2 := hS_ne I hIS
        have hk_pos : (0 : ℝ) < (κ I : ℝ) := Nat.cast_pos.mpr hk
        have h1 : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            γ * oscillatingInput m κ I ε I.1 s₂) = 0 := by
          simp only [oscillatingInput_fst, ← mul_assoc, intervalIntegral.integral_const_mul,
            iterated_one_cos_osc hε hk, mul_zero]
        have h2 : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            γ * oscillatingInput m κ I ε I.1 s₁) = 0 := by
          simp only [oscillatingInput_fst, ← mul_assoc, intervalIntegral.integral_const_mul,
            iterated_cos_one_osc hε hk, mul_zero]
        have h3 : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            γ * oscillatingInput m κ I ε I.2 s₂) =
            ε ^ ((3 : ℝ) / 2) * γ / Real.sqrt Real.pi * (1 / Real.sqrt (κ I : ℝ)) := by
          simp only [oscillatingInput_snd κ I hne, ← mul_assoc, intervalIntegral.integral_const_mul,
            iterated_one_sin_osc hε hk]
          have hsq : Real.sqrt ((κ I : ℝ) * Real.pi / ε) =
              Real.sqrt (κ I : ℝ) * Real.sqrt Real.pi / Real.sqrt ε := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul hk_pos.le]
          have hε32 : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
            have h32 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
            rw [h32, Real.rpow_add hε, Real.rpow_one, Real.sqrt_eq_rpow]
          rw [hsq, hε32]
          have hsk : Real.sqrt (κ I : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
          have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hse : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
          field_simp [hsk, hsp, hse]
          rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hε.le]
          ring
        have h4 : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            γ * oscillatingInput m κ I ε I.2 s₁) =
            -(ε ^ ((3 : ℝ) / 2) * γ / Real.sqrt Real.pi * (1 / Real.sqrt (κ I : ℝ))) := by
          simp only [oscillatingInput_snd κ I hne, ← mul_assoc, intervalIntegral.integral_const_mul,
            iterated_sin_one_osc hε hk]
          have hsq : Real.sqrt ((κ I : ℝ) * Real.pi / ε) =
              Real.sqrt (κ I : ℝ) * Real.sqrt Real.pi / Real.sqrt ε := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul hk_pos.le]
          have hε32 : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
            have h32 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
            rw [h32, Real.rpow_add hε, Real.rpow_one, Real.sqrt_eq_rpow]
          rw [hsq, hε32]
          have hsk : Real.sqrt (κ I : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
          have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hse : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
          field_simp [hsk, hsp, hse]
          rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hε.le]
          ring
        rw [h1, h2, h3, h4]
        simp only [zero_smul, zero_add, add_zero, neg_smul, ← sub_eq_add_neg,
          ← vecFieldDeriv_sub_symm, smul_smul, smul_sub]
        abel
      rw [List.map_congr_left hpair_term, sum_toList_map, Finset.sum_neg_distrib, Finset.smul_sum]
    have hosc_osc :
        (∑ r₁ : Fin ℓ, ∑ r₂ : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            (if (idxOf r₁).2 then γ * oscillatingInput m κ (idxOf r₁).1 ε (idxOf r₁).1.2 s₁
             else γ * oscillatingInput m κ (idxOf r₁).1 ε (idxOf r₁).1.1 s₁) *
            (if (idxOf r₂).2 then γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.2 s₂
             else γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.1 s₂)) •
            vecFieldDeriv
              (if (idxOf r₂).2 then gI (idxOf r₂).1 (idxOf r₂).1.2
               else gI (idxOf r₂).1 (idxOf r₂).1.1)
              (if (idxOf r₁).2 then gI (idxOf r₁).1 (idxOf r₁).1.2
               else gI (idxOf r₁).1 (idxOf r₁).1.1) x0) =
        ε • (γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) := by
      rw [hsum_pairs (fun p ↦ ∑ r₂ : Fin ℓ,
        (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
          (if p.2 then γ * oscillatingInput m κ p.1 ε p.1.2 s₁
           else γ * oscillatingInput m κ p.1 ε p.1.1 s₁) *
          (if (idxOf r₂).2 then γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.2 s₂
           else γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.1 s₂)) •
          vecFieldDeriv
            (if (idxOf r₂).2 then gI (idxOf r₂).1 (idxOf r₂).1.2
             else gI (idxOf r₂).1 (idxOf r₂).1.1)
            (if p.2 then gI p.1 p.1.2 else gI p.1 p.1.1) x0)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have houter : ∀ I ∈ pairs,
          (∑ r₂ : Fin ℓ,
            (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.1 s₁) *
              (if (idxOf r₂).2 then γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.2 s₂
               else γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.1 s₂)) •
              vecFieldDeriv
                (if (idxOf r₂).2 then gI (idxOf r₂).1 (idxOf r₂).1.2
                 else gI (idxOf r₂).1 (idxOf r₂).1.1)
                (gI I I.1) x0) +
          (∑ r₂ : Fin ℓ,
            (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.2 s₁) *
              (if (idxOf r₂).2 then γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.2 s₂
               else γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.1 s₂)) •
              vecFieldDeriv
                (if (idxOf r₂).2 then gI (idxOf r₂).1 (idxOf r₂).1.2
                 else gI (idxOf r₂).1 (idxOf r₂).1.1)
                (gI I I.2) x0) =
          ε • (γ ^ 2 • VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) := by
        intro I hI
        have hIS : I ∈ S := (hpairs_mem I).mp hI
        have hk : 0 < κ I := hκ.1 I hIS
        have hne : I.1 ≠ I.2 := hS_ne I hIS
        have hk_pos : (0 : ℝ) < (κ I : ℝ) := Nat.cast_pos.mpr hk
        rw [← Finset.sum_add_distrib, hsum_pairs (fun q ↦
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            (γ * oscillatingInput m κ I ε I.1 s₁) *
            (if q.2 then γ * oscillatingInput m κ q.1 ε q.1.2 s₂
             else γ * oscillatingInput m κ q.1 ε q.1.1 s₂)) •
            vecFieldDeriv (if q.2 then gI q.1 q.1.2 else gI q.1 q.1.1) (gI I I.1) x0 +
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            (γ * oscillatingInput m κ I ε I.2 s₁) *
            (if q.2 then γ * oscillatingInput m κ q.1 ε q.1.2 s₂
             else γ * oscillatingInput m κ q.1 ε q.1.1 s₂)) •
            vecFieldDeriv (if q.2 then gI q.1 q.1.2 else gI q.1 q.1.1) (gI I I.2) x0)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hinner : ∀ J ∈ pairs,
            ((∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.1 s₁) *
              (γ * oscillatingInput m κ J ε J.1 s₂)) • vecFieldDeriv (gI J J.1) (gI I I.1) x0 +
             (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.2 s₁) *
              (γ * oscillatingInput m κ J ε J.1 s₂)) • vecFieldDeriv (gI J J.1) (gI I I.2) x0) +
            ((∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.1 s₁) *
              (γ * oscillatingInput m κ J ε J.2 s₂)) • vecFieldDeriv (gI J J.2) (gI I I.1) x0 +
             (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.2 s₁) *
              (γ * oscillatingInput m κ J ε J.2 s₂)) • vecFieldDeriv (gI J J.2) (gI I I.2) x0) =
            if J = I then ε • (γ ^ 2 • VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0)
            else 0 := by
          intro J hJ
          have hJS : J ∈ S := (hpairs_mem J).mp hJ
          have hkJ : 0 < κ J := hκ.1 J hJS
          have hneJ : J.1 ≠ J.2 := hS_ne J hJS
          have hcc : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.1 s₁) *
              (γ * oscillatingInput m κ J ε J.1 s₂)) = 0 := by
            simp only [oscillatingInput_fst]
            have hpull : ∀ s₁ s₂ : ℝ,
                (γ * (2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * s₁))) *
                (γ * (2 * Real.sqrt ((κ J : ℝ) * Real.pi / ε) *
                  Real.cos ((κ J : ℝ) * (2 * Real.pi / ε) * s₂))) =
                (4 * γ ^ 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sqrt ((κ J : ℝ) * Real.pi / ε)) *
                (Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * s₁) *
                  Real.cos ((κ J : ℝ) * (2 * Real.pi / ε) * s₂)) := fun _ _ ↦ by ring
            have heq_int : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
                (γ * (2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * s₁))) *
                (γ * (2 * Real.sqrt ((κ J : ℝ) * Real.pi / ε) *
                  Real.cos ((κ J : ℝ) * (2 * Real.pi / ε) * s₂)))) =
                (4 * γ ^ 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sqrt ((κ J : ℝ) * Real.pi / ε)) *
                ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
                  Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * s₁) *
                    Real.cos ((κ J : ℝ) * (2 * Real.pi / ε) * s₂) := by
              simp only [hpull, intervalIntegral.integral_const_mul]
            rw [heq_int, iterated_cos_cos_osc hε hk hkJ, mul_zero]
          have hss : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.2 s₁) *
              (γ * oscillatingInput m κ J ε J.2 s₂)) = 0 := by
            simp only [oscillatingInput_snd κ I hne, oscillatingInput_snd κ J hneJ]
            have hpull : ∀ s₁ s₂ : ℝ,
                (γ * (2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * s₁))) *
                (γ * (2 * Real.sqrt ((κ J : ℝ) * Real.pi / ε) *
                  Real.sin ((κ J : ℝ) * (2 * Real.pi / ε) * s₂))) =
                (4 * γ ^ 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sqrt ((κ J : ℝ) * Real.pi / ε)) *
                (Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * s₁) *
                  Real.sin ((κ J : ℝ) * (2 * Real.pi / ε) * s₂)) := fun _ _ ↦ by ring
            have heq_int : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
                (γ * (2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * s₁))) *
                (γ * (2 * Real.sqrt ((κ J : ℝ) * Real.pi / ε) *
                  Real.sin ((κ J : ℝ) * (2 * Real.pi / ε) * s₂)))) =
                (4 * γ ^ 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sqrt ((κ J : ℝ) * Real.pi / ε)) *
                ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
                  Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * s₁) *
                    Real.sin ((κ J : ℝ) * (2 * Real.pi / ε) * s₂) := by
              simp only [hpull, intervalIntegral.integral_const_mul]
            rw [heq_int, iterated_sin_sin_osc hε hk hkJ, mul_zero]
          have hcs : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.1 s₁) *
              (γ * oscillatingInput m κ J ε J.2 s₂)) =
              if J = I then -(ε * γ ^ 2) else 0 := by
            simp only [oscillatingInput_fst, oscillatingInput_snd κ J hneJ]
            have hpull : ∀ s₁ s₂ : ℝ,
                (γ * (2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * s₁))) *
                (γ * (2 * Real.sqrt ((κ J : ℝ) * Real.pi / ε) *
                  Real.sin ((κ J : ℝ) * (2 * Real.pi / ε) * s₂))) =
                (4 * γ ^ 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sqrt ((κ J : ℝ) * Real.pi / ε)) *
                (Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * s₁) *
                  Real.sin ((κ J : ℝ) * (2 * Real.pi / ε) * s₂)) := fun _ _ ↦ by ring
            have heq_int : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
                (γ * (2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * s₁))) *
                (γ * (2 * Real.sqrt ((κ J : ℝ) * Real.pi / ε) *
                  Real.sin ((κ J : ℝ) * (2 * Real.pi / ε) * s₂)))) =
                (4 * γ ^ 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sqrt ((κ J : ℝ) * Real.pi / ε)) *
                ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
                  Real.cos ((κ I : ℝ) * (2 * Real.pi / ε) * s₁) *
                    Real.sin ((κ J : ℝ) * (2 * Real.pi / ε) * s₂) := by
              simp only [hpull, intervalIntegral.integral_const_mul]
            rw [heq_int, iterated_cos_sin_osc hε hk hkJ]
            by_cases hJI : J = I
            · subst hJI
              simp only [↓reduceIte, mul_neg]
              congr 1
              ring_nf
              rw [Real.sq_sqrt (by positivity)]
              field_simp [hε.ne', Real.pi_ne_zero, hk_pos.ne']
            · have hk_ne : κ I ≠ κ J := fun h ↦ hJI (hκ.2 hJS hIS h.symm)
              simp only [hJI, hk_ne, ↓reduceIte, mul_zero]
          have hsc : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
              (γ * oscillatingInput m κ I ε I.2 s₁) *
              (γ * oscillatingInput m κ J ε J.1 s₂)) =
              if J = I then ε * γ ^ 2 else 0 := by
            simp only [oscillatingInput_snd κ I hne, oscillatingInput_fst]
            have hpull : ∀ s₁ s₂ : ℝ,
                (γ * (2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * s₁))) *
                (γ * (2 * Real.sqrt ((κ J : ℝ) * Real.pi / ε) *
                  Real.cos ((κ J : ℝ) * (2 * Real.pi / ε) * s₂))) =
                (4 * γ ^ 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sqrt ((κ J : ℝ) * Real.pi / ε)) *
                (Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * s₁) *
                  Real.cos ((κ J : ℝ) * (2 * Real.pi / ε) * s₂)) := fun _ _ ↦ by ring
            have heq_int : (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
                (γ * (2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * s₁))) *
                (γ * (2 * Real.sqrt ((κ J : ℝ) * Real.pi / ε) *
                  Real.cos ((κ J : ℝ) * (2 * Real.pi / ε) * s₂)))) =
                (4 * γ ^ 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε) *
                  Real.sqrt ((κ J : ℝ) * Real.pi / ε)) *
                ∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
                  Real.sin ((κ I : ℝ) * (2 * Real.pi / ε) * s₁) *
                    Real.cos ((κ J : ℝ) * (2 * Real.pi / ε) * s₂) := by
              simp only [hpull, intervalIntegral.integral_const_mul]
            rw [heq_int, iterated_sin_cos_osc hε hk hkJ]
            by_cases hJI : J = I
            · subst hJI
              simp only [↓reduceIte]
              ring_nf
              rw [Real.sq_sqrt (by positivity)]
              field_simp [hε.ne', Real.pi_ne_zero, hk_pos.ne']
            · have hk_ne : κ I ≠ κ J := fun h ↦ hJI (hκ.2 hJS hIS h.symm)
              simp only [hJI, hk_ne, ↓reduceIte, mul_zero]
          rw [hcc, hss, hcs, hsc]
          split_ifs with hJI
          · subst hJI
            simp only [zero_smul, zero_add, add_zero, neg_smul, ← sub_eq_add_neg,
              ← vecFieldDeriv_sub_symm, smul_smul, smul_sub]
          · simp
        rw [List.map_congr_left hinner]
        have hlist_pick : ∀ (L : List (Fin m × Fin m)), L.Nodup → I ∈ L →
            (L.map fun J ↦ if J = I then
              ε • (γ ^ 2 • VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) else 0).sum =
            ε • (γ ^ 2 • VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) := by
          intro L hnd hmem
          induction L with
          | nil => cases hmem
          | cons hd tl ih =>
            rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hmem with rfl | hmem_tl
            · have htl_zero : (tl.map fun J ↦ if J = I then
                  ε • (γ ^ 2 • VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) else 0).sum =
                  0 := by
                refine List.sum_eq_zero fun v hv ↦ ?_
                rcases List.mem_map.mp hv with ⟨J, hJ, rfl⟩
                have hne' : J ≠ I := fun h ↦ hnd.1 (h ▸ hJ)
                simp only [hne', ↓reduceIte]
              simp only [List.map_cons, ↓reduceIte, List.sum_cons, htl_zero, add_zero]
            · have hne' : hd ≠ I := fun h ↦ hnd.1 (h ▸ hmem_tl)
              simp only [List.map_cons, hne', ↓reduceIte, List.sum_cons, zero_add, ih hnd.2 hmem_tl]
        exact hlist_pick pairs hpairs_nodup hI
      rw [List.map_congr_left houter, sum_toList_map, Finset.smul_sum, Finset.smul_sum]
    rw [h00, Finset.sum_add_distrib]
    have hrearr :
        (ε ^ 2 / 2) • vecFieldDeriv g0 g0 x0 +
        (∑ r : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            if (idxOf r).2 then γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.2 s₂
            else γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.1 s₂) •
            vecFieldDeriv (if (idxOf r).2 then gI (idxOf r).1 (idxOf r).1.2
              else gI (idxOf r).1 (idxOf r).1.1) g0 x0) +
        ((∑ r : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            if (idxOf r).2 then γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.2 s₁
            else γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.1 s₁) •
            vecFieldDeriv g0 (if (idxOf r).2 then gI (idxOf r).1 (idxOf r).1.2
              else gI (idxOf r).1 (idxOf r).1.1) x0) +
         (∑ r₁ : Fin ℓ, ∑ r₂ : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            (if (idxOf r₁).2 then γ * oscillatingInput m κ (idxOf r₁).1 ε (idxOf r₁).1.2 s₁
             else γ * oscillatingInput m κ (idxOf r₁).1 ε (idxOf r₁).1.1 s₁) *
            (if (idxOf r₂).2 then γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.2 s₂
             else γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.1 s₂)) •
            vecFieldDeriv
              (if (idxOf r₂).2 then gI (idxOf r₂).1 (idxOf r₂).1.2
               else gI (idxOf r₂).1 (idxOf r₂).1.1)
              (if (idxOf r₁).2 then gI (idxOf r₁).1 (idxOf r₁).1.2
               else gI (idxOf r₁).1 (idxOf r₁).1.1) x0)) =
        (ε ^ 2 / 2) • vecFieldDeriv g0 g0 x0 +
        ((∑ r : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            if (idxOf r).2 then γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.2 s₂
            else γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.1 s₂) •
            vecFieldDeriv (if (idxOf r).2 then gI (idxOf r).1 (idxOf r).1.2
              else gI (idxOf r).1 (idxOf r).1.1) g0 x0) +
         (∑ r : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            if (idxOf r).2 then γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.2 s₁
            else γ * oscillatingInput m κ (idxOf r).1 ε (idxOf r).1.1 s₁) •
            vecFieldDeriv g0 (if (idxOf r).2 then gI (idxOf r).1 (idxOf r).1.2
              else gI (idxOf r).1 (idxOf r).1.1) x0)) +
        (∑ r₁ : Fin ℓ, ∑ r₂ : Fin ℓ,
          (∫ s₁ in (0 : ℝ)..ε, ∫ s₂ in (0 : ℝ)..s₁,
            (if (idxOf r₁).2 then γ * oscillatingInput m κ (idxOf r₁).1 ε (idxOf r₁).1.2 s₁
             else γ * oscillatingInput m κ (idxOf r₁).1 ε (idxOf r₁).1.1 s₁) *
            (if (idxOf r₂).2 then γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.2 s₂
             else γ * oscillatingInput m κ (idxOf r₂).1 ε (idxOf r₂).1.1 s₂)) •
            vecFieldDeriv
              (if (idxOf r₂).2 then gI (idxOf r₂).1 (idxOf r₂).1.2
               else gI (idxOf r₂).1 (idxOf r₂).1.1)
              (if (idxOf r₁).2 then gI (idxOf r₁).1 (idxOf r₁).1.2
               else gI (idxOf r₁).1 (idxOf r₁).1.1) x0) := by
      abel
    rw [hrearr, hcross_g0, hosc_osc]
    abel
  have hcf_exact : x ε = x0 +
      ε • (g0 x0 +
        γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) +
      (ε ^ 2 / 2) • vecFieldDeriv g0 g0 x0 -
      (ε ^ ((3 : ℝ) / 2) * γ / Real.sqrt Real.pi) •
        ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
          VectorField.lieBracket ℝ g0 (gI I I.2) x0 +
      chenFliessRemainder ψ w x ε := by
    rw [hexp, h1st, h2nd]
    simp only [smul_add]
    abel
  let B_osc : ℝ := 2 * |γ| * Real.sqrt ((S.sup κ : ℕ) : ℝ) * Real.sqrt Real.pi
  let R_eps : EuclideanSpace ℝ (Fin n) :=
    (Real.sqrt ε / 2) • vecFieldDeriv g0 g0 x0 -
    (γ / Real.sqrt Real.pi) •
      ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
        VectorField.lieBracket ℝ g0 (gI I I.2) x0 +
    (ε ^ (-(3 : ℝ) / 2)) • chenFliessRemainder ψ w x ε
  have h_eq :
      x ε = x0 +
        ε • (g0 x0 +
          γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) +
        (ε ^ ((3 : ℝ) / 2)) • R_eps := by
    have he1 : ε ^ ((3 : ℝ) / 2) * (Real.sqrt ε / 2) = ε ^ 2 / 2 := by
      rw [Real.sqrt_eq_rpow, ← mul_div_assoc, ← Real.rpow_add hε]
      have h2 : (3 : ℝ) / 2 + (1 : ℝ) / 2 = (2 : ℕ) := by norm_num
      rw [h2, Real.rpow_natCast]
    have he2 : ε ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hε]
      have h0 : (3 : ℝ) / 2 + (-(3 : ℝ) / 2) = 0 := by norm_num
      rw [h0, Real.rpow_zero]
    rw [hcf_exact]
    dsimp only [R_eps]
    simp only [smul_add, smul_sub, smul_smul, he1, he2, one_smul, mul_div_assoc]
    abel
  have h_le :
      ‖T R_eps‖ ≤
        (Real.sqrt ε_bar / 2) * M₂ +
        (|γ| / Real.sqrt Real.pi) * (∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) * M₂) +
        ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ *
          (max (ε_bar ^ ((3 : ℝ) / 2)) 1 / 6) := by
    have hB_osc_nonneg : 0 ≤ B_osc := by dsimp only [B_osc]; positivity
    let B : Fin (ℓ + 1) → ℝ := fun _ ↦ max 1 B_osc * max 1 (ε ^ (-(1 : ℝ) / 2))
    have hB_nonneg : ∀ i : Fin (ℓ + 1), 0 ≤ B i := fun _ ↦ by dsimp only [B]; positivity
    have hw_bound : ∀ i : Fin (ℓ + 1), ∀ s ∈ Icc 0 ε, |w i s| ≤ B i := by
      refine Fin.cases (fun s _ ↦ ?_) (fun r s _ ↦ ?_)
      · dsimp only [w, B, Fin.cases_zero]
        rw [abs_one]
        exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
      · dsimp only [w, B, Fin.cases_succ]
        have hmem : (idxOf r).1 ∈ S := (hpairs_mem _).mp (List.getElem_mem _)
        have hκ_le : (κ (idxOf r).1 : ℝ) ≤ ((S.sup κ : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Finset.le_sup hmem)
        have hosc_le : ∀ k : Fin m,
            |oscillatingInput m κ (idxOf r).1 ε k s| ≤
              2 * Real.sqrt (κ (idxOf r).1 : ℝ) * Real.sqrt Real.pi * (Real.sqrt ε)⁻¹ := by
          intro k
          simp only [oscillatingInput_def]
          split_ifs
          · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg _),
              Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv,
              ← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity) |>.trans_eq
              (mul_one _)
          · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg _),
              Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv,
              ← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity) |>.trans_eq
              (mul_one _)
          · simp only [abs_zero]; positivity
        have hsqrt_inv : (Real.sqrt ε)⁻¹ = ε ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε.le]
          congr 1; ring
        have hosc_step : ∀ k : Fin m,
            |γ * oscillatingInput m κ (idxOf r).1 ε k s| ≤
              max 1 B_osc * max 1 (ε ^ (-(1 : ℝ) / 2)) := by
          intro k
          rw [abs_mul]
          have h1 : |γ| * |oscillatingInput m κ (idxOf r).1 ε k s| ≤
              B_osc * (ε ^ (-(1 : ℝ) / 2)) := by
            calc |γ| * |oscillatingInput m κ (idxOf r).1 ε k s|
                ≤ |γ| * (2 * Real.sqrt (κ (idxOf r).1 : ℝ) * Real.sqrt Real.pi *
                    (Real.sqrt ε)⁻¹) :=
                  mul_le_mul_of_nonneg_left (hosc_le k) (abs_nonneg _)
              _ = (2 * |γ| * Real.sqrt (κ (idxOf r).1 : ℝ) * Real.sqrt Real.pi) *
                    (ε ^ (-(1 : ℝ) / 2)) := by
                  rw [hsqrt_inv]; ring
              _ ≤ B_osc * (ε ^ (-(1 : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hκ_le) (by positivity))
                      (Real.sqrt_nonneg _))
                    (Real.rpow_nonneg hε.le _)
          exact h1.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
            (Real.rpow_nonneg hε.le _) (le_trans zero_le_one (le_max_left _ _)))
        split_ifs
        · exact hosc_step _
        · exact hosc_step _
    have hψ_mem : ∀ i : Fin (ℓ + 1),
        ψ i = g0 ∨ ∃ I ∈ S, ∃ k : Fin m, ψ i = gI I k := by
      refine Fin.cases (Or.inl rfl) fun r ↦ ?_
      dsimp only [ψ, Fin.cases_succ]
      have hmem : (idxOf r).1 ∈ S := (hpairs_mem _).mp (List.getElem_mem _)
      split_ifs
      · exact Or.inr ⟨(idxOf r).1, hmem, (idxOf r).1.2, rfl⟩
      · exact Or.inr ⟨(idxOf r).1, hmem, (idxOf r).1.1, rfl⟩
    have hrem_bound := norm_chenFliessRemainder_equiv_le T hε.le hB_nonneg hw_bound
      (fun i₁ i₂ i₃ s hs ↦ hM₃_bound _ _ _ (hψ_mem i₁) (hψ_mem i₂) (hψ_mem i₃) s hs)
    have hcard_l : (ℓ : ℝ) = 2 * (S.card : ℝ) := by
      dsimp only [ℓ, pairs]
      rw [Finset.length_toList, Nat.cast_mul, Nat.cast_ofNat]
    have hsum_B :
        (∑ i₁ : Fin (ℓ + 1), ∑ i₂ : Fin (ℓ + 1), ∑ i₃ : Fin (ℓ + 1),
          B i₁ * B i₂ * B i₃) =
        ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 *
          (max 1 (ε ^ (-(1 : ℝ) / 2))) ^ 3 := by
      simp only [B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
        Nat.cast_one, hcard_l, nsmul_eq_mul]
      ring
    have he_pow_le :
        ε ^ (-(3 : ℝ) / 2) * ((max 1 (ε ^ (-(1 : ℝ) / 2))) ^ 3 * ε ^ 3) ≤
          max (ε_bar ^ ((3 : ℝ) / 2)) 1 := by
      by_cases hε1 : ε ≤ 1
      · have hge1 : 1 ≤ ε ^ (-(1 : ℝ) / 2) := by
          have h0 : (1 : ℝ) = ε ^ (0 : ℝ) := (Real.rpow_zero ε).symm
          rw [h0]
          exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
        rw [max_eq_right hge1]
        have h3 : (ε ^ (-(1 : ℝ) / 2)) ^ 3 = ε ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
          congr 1; norm_num
        have hnat3 : ε ^ (3 : ℕ) = ε ^ (3 : ℝ) := (Real.rpow_natCast ε 3).symm
        rw [h3, hnat3, ← mul_assoc, ← Real.rpow_add hε, ← Real.rpow_add hε]
        have h0 : -(3 : ℝ) / 2 + -(3 : ℝ) / 2 + 3 = 0 := by norm_num
        rw [h0, Real.rpow_zero]
        exact le_max_right _ _
      · have hgt1 : 1 ≤ ε := le_of_not_ge hε1
        have hle1 : ε ^ (-(1 : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hgt1 (by norm_num)
        rw [max_eq_left hle1, one_pow, one_mul]
        have hnat3 : ε ^ (3 : ℕ) = ε ^ (3 : ℝ) := (Real.rpow_natCast ε 3).symm
        rw [hnat3, ← Real.rpow_add hε]
        have h32 : -(3 : ℝ) / 2 + 3 = (3 : ℝ) / 2 := by norm_num
        rw [h32]
        exact (Real.rpow_le_rpow hε.le hε_le (by norm_num)).trans (le_max_left _ _)
    have hterm1 :
        ‖(Real.sqrt ε / 2) • T (vecFieldDeriv g0 g0 x0)‖ ≤ (Real.sqrt ε_bar / 2) * M₂ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hε_le) two_pos.le)
        hM₂_g0 (norm_nonneg _) (by positivity)
    have hterm2 :
        ‖(γ / Real.sqrt Real.pi) • ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
          T (VectorField.lieBracket ℝ g0 (gI I I.2) x0)‖ ≤
          (|γ| / Real.sqrt Real.pi) * (∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) * M₂) := by
      rw [norm_smul, norm_div, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      refine Finset.sum_le_sum fun I hI ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM₂_gI I hI) (by positivity)
    have hterm3 :
        ‖(ε ^ (-(3 : ℝ) / 2)) • T (chenFliessRemainder ψ w x ε)‖ ≤
          ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ *
            (max (ε_bar ^ ((3 : ℝ) / 2)) 1 / 6) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
      calc ε ^ (-(3 : ℝ) / 2) * ‖T (chenFliessRemainder ψ w x ε)‖
          ≤ ε ^ (-(3 : ℝ) / 2) *
              (((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 *
                (max 1 (ε ^ (-(1 : ℝ) / 2))) ^ 3 * M₃ * (ε ^ 3 / 6)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.le _)
            simpa only [hsum_B] using hrem_bound
        _ = ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ *
              ((ε ^ (-(3 : ℝ) / 2) * ((max 1 (ε ^ (-(1 : ℝ) / 2))) ^ 3 * ε ^ 3)) / 6) := by
            ring
        _ ≤ ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ *
              (max (ε_bar ^ ((3 : ℝ) / 2)) 1 / 6) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right he_pow_le (by norm_num)) (by positivity)
    have hT_R : T R_eps =
        (Real.sqrt ε / 2) • T (vecFieldDeriv g0 g0 x0) -
        (γ / Real.sqrt Real.pi) • ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
          T (VectorField.lieBracket ℝ g0 (gI I I.2) x0) +
        (ε ^ (-(3 : ℝ) / 2)) • T (chenFliessRemainder ψ w x ε) := by
      dsimp only [R_eps]
      simp only [map_add, map_sub, map_smul, map_sum]
    rw [hT_R]
    calc ‖(Real.sqrt ε / 2) • T (vecFieldDeriv g0 g0 x0) -
            (γ / Real.sqrt Real.pi) • ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
              T (VectorField.lieBracket ℝ g0 (gI I I.2) x0) +
            (ε ^ (-(3 : ℝ) / 2)) • T (chenFliessRemainder ψ w x ε)‖
        ≤ ‖(Real.sqrt ε / 2) • T (vecFieldDeriv g0 g0 x0) -
            (γ / Real.sqrt Real.pi) • ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
              T (VectorField.lieBracket ℝ g0 (gI I I.2) x0)‖ +
          ‖(ε ^ (-(3 : ℝ) / 2)) • T (chenFliessRemainder ψ w x ε)‖ := norm_add_le _ _
      _ ≤ ‖(Real.sqrt ε / 2) • T (vecFieldDeriv g0 g0 x0)‖ +
          ‖(γ / Real.sqrt Real.pi) • ∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) •
            T (VectorField.lieBracket ℝ g0 (gI I I.2) x0)‖ +
          ‖(ε ^ (-(3 : ℝ) / 2)) • T (chenFliessRemainder ψ w x ε)‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ ≤ (Real.sqrt ε_bar / 2) * M₂ +
          (|γ| / Real.sqrt Real.pi) * (∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) * M₂) +
          ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ *
            (max (ε_bar ^ ((3 : ℝ) / 2)) 1 / 6) :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
  change ∃ R_eps : EuclideanSpace ℝ (Fin n),
    x ε = x0 +
      ε • (g0 x0 +
        γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) +
      (ε ^ ((3 : ℝ) / 2)) • R_eps ∧
    ‖T R_eps‖ ≤
      (Real.sqrt ε_bar / 2) * M₂ +
      (|γ| / Real.sqrt Real.pi) * (∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) * M₂) +
      ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ *
        (max (ε_bar ^ ((3 : ℝ) / 2)) 1 / 6)
  exact ⟨R_eps, h_eq, h_le⟩

/-- **Closed-loop Chen–Fliess expansion at `t = ε` (Eq. `(2.7)`).**
Specializing Lemma 1 to the oscillatory closed-loop system `(2.5)` under non-resonance `(2.4)`
and support condition `g_k^I = 0` for `k ∉ {I.1, I.2}`, all first-order oscillatory integrals
vanish, the second-order oscillatory cross-integrals collapse to
`ε γ² ∑_{I ∈ S} [g_{I.1}^I, g_{I.2}^I](x⁰)`, and under uniform derivative bounds on `[0, ε]`
(`0 < ε ≤ ε_bar`) the remainder satisfies `x(ε) = x⁰ + ε (g_0(x⁰) + γ² ∑ [g_i^I, g_j^I](x⁰)) +
ε^{3/2} R(x⁰, ε, γ)` with uniform bound `‖R(x⁰, ε, γ)‖ ≤ C_R`. -/
theorem closedLoop_chenFliess_eps {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)} (hS_ne : ∀ I ∈ S, I.1 ≠ I.2)
    {κ : Fin m × Fin m → ℕ} (hκ : IsNonresonant S κ)
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg0 : ContDiffOn ℝ 2 g0 D)
    (hgI : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 2 (gI I k) D)
    (hgI_supp : ∀ I ∈ S, ∀ k : Fin m, k ≠ I.1 → k ≠ I.2 → gI I k = 0)
    {γ ε ε_bar M₂ M₃ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ ε_bar) (hM₃_nonneg : 0 ≤ M₃)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 = x0)
    (hsol : IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D (Icc 0 ε) x)
    (hM₂_g0 : ‖vecFieldDeriv g0 g0 x0‖ ≤ M₂)
    (hM₂_gI : ∀ I ∈ S, ‖VectorField.lieBracket ℝ g0 (gI I I.2) x0‖ ≤ M₂)
    (hM₃ : ∀ h₁ h₂ h₃ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (h₁ = g0 ∨ ∃ I ∈ S, ∃ k : Fin m, h₁ = gI I k) →
      (h₂ = g0 ∨ ∃ I ∈ S, ∃ k : Fin m, h₂ = gI I k) →
      (h₃ = g0 ∨ ∃ I ∈ S, ∃ k : Fin m, h₃ = gI I k) →
      ∀ s ∈ Icc 0 ε, ‖vecFieldDeriv h₃ (vecFieldDeriv h₂ h₁) (x s)‖ ≤ M₃) :
    let B_osc : ℝ := 2 * |γ| * Real.sqrt ((S.sup κ : ℕ) : ℝ) * Real.sqrt Real.pi
    let C_R : ℝ :=
      (Real.sqrt ε_bar / 2) * M₂ +
      (|γ| / Real.sqrt Real.pi) * (∑ I ∈ S, (1 / Real.sqrt (κ I : ℝ)) * M₂) +
      ((2 * (S.card : ℝ) + 1) * max 1 B_osc) ^ 3 * M₃ * (max (ε_bar ^ ((3 : ℝ) / 2)) 1 / 6)
    ∃ R_eps : EuclideanSpace ℝ (Fin n),
      x ε = x0 + ε • (g0 x0 + γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) +
        (ε ^ ((3 : ℝ) / 2)) • R_eps ∧ ‖R_eps‖ ≤ C_R :=
  closedLoop_chenFliess_eps_equiv (ContinuousLinearEquiv.refl ℝ _) hD hS_ne hκ hg0 hgI hgI_supp
    hε hε_le hM₃_nonneg hx0 hsol hM₂_g0 hM₂_gI hM₃

/-! ### 3. Lyapunov Increment Formula `(2.9)` with `C²` Taylor Remainder Estimate -/

/-- **Lyapunov increment formula `(2.9)`.**
Given a `C²` scalar Lyapunov candidate `V` on an open set `D`, a point `x⁰ ∈ D` with
`Metric.closedBall x⁰ r₀ ⊆ D` (`0 < r₀`), a derivative bound `‖D²V(y)‖ ≤ L_DV` on
`Metric.closedBall x⁰ r₀`, and a one-period state increment
`x(ε) = x⁰ + ε (g_0(x⁰) + γ² ∑_{I ∈ S} [g_{I.1}^I, g_{I.2}^I](x⁰)) + ε^{3/2} R`
lying in `Metric.closedBall x⁰ r₀`, we obtain `(V(x(ε)) - V(x⁰)) / ε = W(x⁰) + ε^{1/2} r`
with the explicit remainder bound `|r| ≤ ‖DV(x⁰)‖ ‖R‖ + √ε L_DV (‖v_main‖ + √ε ‖R‖)²`. -/
theorem lyapunov_increment_expansion {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {S : Finset (Fin m × Fin m)}
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 2 V D)
    {γ ε r₀ L_DV : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) (hL_DV : 0 ≤ L_DV)
    {x0 x_eps R : EuclideanSpace ℝ (Fin n)}
    (hball : Metric.closedBall x0 r₀ ⊆ D) (hx_eps_ball : x_eps ∈ Metric.closedBall x0 r₀)
    (hD2V : ∀ y ∈ Metric.closedBall x0 r₀, ‖fderiv ℝ (fderiv ℝ V) y‖ ≤ L_DV)
    (hx_eps : x_eps = x0 +
      ε • (g0 x0 + γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0) +
      (ε ^ ((3 : ℝ) / 2)) • R) :
    let v_main := g0 x0 + γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ (gI I I.1) (gI I I.2) x0
    ∃ r : ℝ, (V x_eps - V x0) / ε = lyapunovMainPart S g0 gI V γ x0 + Real.sqrt ε * r ∧
      |r| ≤ ‖fderiv ℝ V x0‖ * ‖R‖ + Real.sqrt ε * L_DV * (‖v_main‖ + Real.sqrt ε * ‖R‖) ^ 2 := by
  intro v_main
  have hconv : Convex ℝ (Metric.closedBall x0 r₀) := convex_closedBall x0 r₀
  have hx0_ball : x0 ∈ Metric.closedBall x0 r₀ := Metric.mem_closedBall_self hr₀.le
  have hΔx : x_eps - x0 = ε • v_main + (ε ^ ((3 : ℝ) / 2)) • R := by rw [hx_eps]; abel
  have hΔx_norm : ‖x_eps - x0‖ ≤ ε * (‖v_main‖ + Real.sqrt ε * ‖R‖) := by
    have hε32 : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
        Real.sqrt_eq_rpow]
    calc ‖x_eps - x0‖ = ‖ε • v_main + (ε ^ ((3 : ℝ) / 2)) • R‖ := by rw [hΔx]
      _ ≤ ‖ε • v_main‖ + ‖(ε ^ ((3 : ℝ) / 2)) • R‖ := norm_add_le _ _
      _ = ε * ‖v_main‖ + (ε * Real.sqrt ε) * ‖R‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le,
            Real.norm_of_nonneg (Real.rpow_nonneg hε.le _), hε32]
      _ = ε * (‖v_main‖ + Real.sqrt ε * ‖R‖) := by ring
  have hDV_diff : ∀ y ∈ Metric.closedBall x0 r₀,
      HasFDerivWithinAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) y) (Metric.closedBall x0 r₀) y :=
    fun y hy ↦ (((contDiffOn_fderiv_of_two hD hV).differentiableOn one_ne_zero y
      (hball hy)).differentiableAt (hD.mem_nhds (hball hy))).hasFDerivAt.hasFDerivWithinAt
  have hDV_lip : ∀ y ∈ Metric.closedBall x0 r₀, ‖fderiv ℝ V y - fderiv ℝ V x0‖ ≤ L_DV * ‖y - x0‖ :=
    fun y hy ↦ hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hDV_diff hD2V hx0_ball hy
  have hseg_sub : segment ℝ x0 x_eps ⊆ Metric.closedBall x0 r₀ :=
    hconv.segment_subset hx0_ball hx_eps_ball
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ V y - fderiv ℝ V x0 y
  have hg_diff : ∀ y ∈ segment ℝ x0 x_eps,
      HasFDerivWithinAt g (fderiv ℝ V y - fderiv ℝ V x0) (segment ℝ x0 x_eps) y := fun y hy ↦
    ((((hV.of_le one_le_two).differentiableOn one_ne_zero y (hball (hseg_sub hy))).differentiableAt
      (hD.mem_nhds (hball (hseg_sub hy)))).hasFDerivAt.sub
      (fderiv ℝ V x0).hasFDerivAt).hasFDerivWithinAt
  have hg_bound : ∀ y ∈ segment ℝ x0 x_eps,
      ‖fderiv ℝ V y - fderiv ℝ V x0‖ ≤ L_DV * ‖x_eps - x0‖ := by
    intro y hy
    have hy_dist : ‖y - x0‖ ≤ ‖x_eps - x0‖ := by
      rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
      have heq : (a • x0 + b • x_eps) - x0 = b • (x_eps - x0) := by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; module
      rw [heq, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact (hDV_lip y (hseg_sub hy)).trans (mul_le_mul_of_nonneg_left hy_dist hL_DV)
  have htaylor : |V x_eps - V x0 - fderiv ℝ V x0 (x_eps - x0)| ≤ L_DV * ‖x_eps - x0‖ ^ 2 := by
    have h1 := (convex_segment x0 x_eps).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hg_diff hg_bound (left_mem_segment ℝ x0 x_eps) (right_mem_segment ℝ x0 x_eps)
    have hg_sub : g x_eps - g x0 = V x_eps - V x0 - fderiv ℝ V x0 (x_eps - x0) := by
      dsimp only [g]; rw [map_sub]; ring
    rw [hg_sub, Real.norm_eq_abs] at h1; linarith [sq ‖x_eps - x0‖]
  let rem := V x_eps - V x0 - fderiv ℝ V x0 (x_eps - x0)
  let r := fderiv ℝ V x0 R + rem / (ε * Real.sqrt ε)
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine ⟨r, ?_, ?_⟩
  · have hW_eq : lyapunovMainPart S g0 gI V γ x0 = fderiv ℝ V x0 v_main := by
      simp only [lyapunovMainPart_def, lieDeriv_def, v_main, map_add, map_smul, map_sum,
        smul_eq_mul]
    have hε32 : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hlin : fderiv ℝ V x0 (x_eps - x0) =
        ε * lyapunovMainPart S g0 gI V γ x0 + (ε * Real.sqrt ε) * fderiv ℝ V x0 R := by
      rw [hΔx, hε32, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hW_eq]
    have hV_eq : V x_eps - V x0 =
        ε * lyapunovMainPart S g0 gI V γ x0 + (ε * Real.sqrt ε) * fderiv ℝ V x0 R + rem := by
      simp only [rem, hlin]; ring
    rw [hV_eq]; simp only [r]; field_simp [hε.ne', hsqrt_pos.ne']; ring
  · have hrem_bound : |rem / (ε * Real.sqrt ε)| ≤
        Real.sqrt ε * L_DV * (‖v_main‖ + Real.sqrt ε * ‖R‖) ^ 2 := by
      rw [abs_div, abs_of_pos (mul_pos hε hsqrt_pos)]
      have hnum : |rem| ≤ L_DV * (ε * (‖v_main‖ + Real.sqrt ε * ‖R‖)) ^ 2 :=
        htaylor.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hΔx_norm 2) hL_DV)
      refine (div_le_div_of_nonneg_right hnum (mul_pos hε hsqrt_pos).le).trans ?_
      rw [div_le_iff₀ (mul_pos hε hsqrt_pos)]
      have hε2 : ε ^ 2 = Real.sqrt ε * (ε * Real.sqrt ε) := by
        calc ε ^ 2 = (Real.sqrt ε * Real.sqrt ε) * ε := by rw [sq, Real.mul_self_sqrt hε.le]
          _ = Real.sqrt ε * (ε * Real.sqrt ε) := by ring
      exact le_of_eq (by rw [mul_pow, hε2]; ring)
    calc |r| ≤ |fderiv ℝ V x0 R| + |rem / (ε * Real.sqrt ε)| := abs_add_le _ _
      _ ≤ ‖fderiv ℝ V x0‖ * ‖R‖ + Real.sqrt ε * L_DV * (‖v_main‖ + Real.sqrt ε * ‖R‖) ^ 2 :=
          add_le_add ((fderiv ℝ V x0).le_opNorm R) hrem_bound

end Papers.arxiv_2503_18006
