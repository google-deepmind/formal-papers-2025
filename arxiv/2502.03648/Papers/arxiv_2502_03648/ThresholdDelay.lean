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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# State-Dependent Cyclic DDEs and Threshold-Type Delay

Formalization of Section 4 and Section 4.1 of Balázs and Garab
(`arXiv:2502.03648`): reduction of state-dependent unidirectional cyclic DDEs `\eqref{eq:sdde}`
to time-variable systems `\eqref{eq:x_unidir}` along trajectories, and well-posedness, strict
monotonicity, and uniform Lipschitz iterates `(H_3)` and `(H_5)` for threshold-type delays
`\eqref{eq:thr_delay}`.

## Main declarations

- `SDDECyclic`, `SDDECyclic.toCyclicDDE`, `IsSDDESolOn`, `IsSDDEEntireSol`,
  `IsSDDESolOn.to_isSolOn`, `IsSDDEEntireSol.to_isEntireSol`: state-dependent unidirectional
  cyclic DDE `\eqref{eq:sdde}` and its reduction to `CyclicDDE`.
- `thresholdDelay`, `thresholdDelay_spec`, `thresholdSDDECyclic`,
  `thresholdDelay_one_step_integral`, `thresholdDelay_iterate_integral`,
  `thresholdDelay_iterate_strictMono_and_lip`, `thresholdDelay_iterate_strictMono`,
  `thresholdDelay_iterate_lip`, `thresholdDelay_isValidDelay_and_uniformLip`: threshold-type
  delay `\eqref{eq:thr_delay}` (Section 4.1).

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 4 (`\eqref{eq:sdde}`): `SDDECyclic`, `SDDECyclic.toCyclicDDE`, `IsSDDESolOn`,
    `IsSDDEEntireSol`, `IsSDDESolOn.to_isSolOn`, `IsSDDEEntireSol.to_isEntireSol`.
  - Section 4.1 (`\eqref{eq:thr_delay}`): `thresholdDelay`, `thresholdDelay_spec`,
    `thresholdSDDECyclic`, `thresholdDelay_one_step_integral`, `thresholdDelay_iterate_integral`,
    `thresholdDelay_iterate_strictMono_and_lip`, `thresholdDelay_iterate_strictMono`,
    `thresholdDelay_iterate_lip`, `thresholdDelay_isValidDelay_and_uniformLip`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal

/-! ### State-dependent cyclic DDEs (`\eqref{eq:sdde}`) -/

section StateDependentSystem

/-- Unidirectional cyclic system of differential equations with state-dependent delay
`\eqref{eq:sdde}`. -/
structure SDDECyclic (N : ℕ) where
  /-- Right-hand side nonlinearities $f^0, \dots, f^N(t, u, v)$. -/
  f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ
  /-- Feedback sign $\delta \in \{1, -1\}$. -/
  δ : ℝ
  /-- Upper bound $r > 0$ on the delay $\tau(t, \varphi)$. -/
  r : ℝ
  /-- State-dependent delay functional $\tau : \mathbb{R} \times \mathcal{C}_{\mathbb{K}} \to
  \mathbb{R}$. -/
  τ : ℝ → PhaseSpace r N → ℝ

/-- Time-variable cyclic DDE induced along a trajectory $x$ by setting
$\eta(t) = t - \tau(t, x_t)$. -/
@[expose] noncomputable def SDDECyclic.toCyclicDDE {N : ℕ} (sys : SDDECyclic N)
    (x : Fin (N + 1) → ℝ → ℝ) : CyclicDDE N where
  f := sys.f
  η t := t - sys.τ t (segment sys.r N x t)
  δ := sys.δ
  r := sys.r

/-- Projection of `f` on `SDDECyclic.toCyclicDDE`. -/
@[simp]
lemma SDDECyclic.toCyclicDDE_f {N : ℕ} (sys : SDDECyclic N) (x : Fin (N + 1) → ℝ → ℝ) :
    (sys.toCyclicDDE x).f = sys.f := rfl

/-- Projection of `η` on `SDDECyclic.toCyclicDDE`. -/
@[simp]
lemma SDDECyclic.toCyclicDDE_η {N : ℕ} (sys : SDDECyclic N) (x : Fin (N + 1) → ℝ → ℝ) (t : ℝ) :
    (sys.toCyclicDDE x).η t = t - sys.τ t (segment sys.r N x t) := rfl

/-- Projection of `δ` on `SDDECyclic.toCyclicDDE`. -/
@[simp]
lemma SDDECyclic.toCyclicDDE_δ {N : ℕ} (sys : SDDECyclic N) (x : Fin (N + 1) → ℝ → ℝ) :
    (sys.toCyclicDDE x).δ = sys.δ := rfl

/-- Projection of `r` on `SDDECyclic.toCyclicDDE`. -/
@[simp]
lemma SDDECyclic.toCyclicDDE_r {N : ℕ} (sys : SDDECyclic N) (x : Fin (N + 1) → ℝ → ℝ) :
    (sys.toCyclicDDE x).r = sys.r := rfl

/-- Delay function of `SDDECyclic.toCyclicDDE`. -/
@[simp]
lemma SDDECyclic.toCyclicDDE_delay {N : ℕ} (sys : SDDECyclic N) (x : Fin (N + 1) → ℝ → ℝ)
    (t : ℝ) :
    (sys.toCyclicDDE x).delay t = sys.τ t (segment sys.r N x t) := by
  rw [CyclicDDE.delay_def, SDDECyclic.toCyclicDDE_η]; ring

/-- Solution of `sys : SDDECyclic N` on an interval $I \subseteq \mathbb{R}$
(`\eqref{eq:sdde}`). -/
structure IsSDDESolOn {N : ℕ} (sys : SDDECyclic N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) : Prop where
  /-- The time domain $I$ is an interval. -/
  interval_ordConnected : I.OrdConnected
  /-- The interval $I$ has nonempty interior. -/
  interval_nonempty_interior : (interior I).Nonempty
  /-- $x^0$ is continuous on all history intervals $[t - r, t]$ for $t \in I$. -/
  continuousOn_coord0 : ContinuousOn (coord N x 0) {s : ℝ | ∃ t ∈ I, s ∈ Icc (t - sys.r) t}
  /-- Each coordinate $x^i$ is $C^1$ on $I$. -/
  contDiffOn_coord : ∀ i : Fin (N + 1), ContDiffOn ℝ 1 (x i) I
  /-- Each coordinate $x^i$ satisfies `\eqref{eq:sdde}` on $I$. -/
  hasDerivWithinAt : ∀ (i : Fin (N + 1)) (t : ℝ), t ∈ I →
    HasDerivWithinAt (x i)
      (sys.f i t (x i t) (nextCoord N (fun s ↦ s - sys.τ s (segment sys.r N x s)) x i.val t))
      I t

/-- Entire solution of `sys : SDDECyclic N` on $\mathbb{R}$. -/
def IsSDDEEntireSol {N : ℕ} (sys : SDDECyclic N) (x : Fin (N + 1) → ℝ → ℝ) : Prop :=
  IsSDDESolOn sys univ x

/-- Characterization of `IsSDDEEntireSol`. -/
lemma isSDDEEntireSol_iff {N : ℕ} {sys : SDDECyclic N} {x : Fin (N + 1) → ℝ → ℝ} :
    IsSDDEEntireSol sys x ↔ IsSDDESolOn sys univ x := Iff.rfl

/-- Any solution $x$ of `sys : SDDECyclic N` on $I$ solves `sys.toCyclicDDE x` on $I$. -/
theorem IsSDDESolOn.to_isSolOn {N : ℕ} {sys : SDDECyclic N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDESolOn sys I x) :
    IsSolOn (sys.toCyclicDDE x) I x :=
  ⟨hx.interval_ordConnected, hx.interval_nonempty_interior, hx.continuousOn_coord0,
    hx.contDiffOn_coord, hx.hasDerivWithinAt⟩

/-- Any entire solution $x$ of `sys : SDDECyclic N` is an entire solution of
`sys.toCyclicDDE x`. -/
theorem IsSDDEEntireSol.to_isEntireSol {N : ℕ} {sys : SDDECyclic N}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDEEntireSol sys x) :
    IsEntireSol (sys.toCyclicDDE x) x :=
  hx.to_isSolOn

end StateDependentSystem

/-! ### Section 4.1: Threshold-type delay (`\eqref{eq:thr_delay}`) -/

section ThresholdDelay

/-- Threshold-type delay $\tau(\varphi) \in [1/a_{\max}, 1/a_{\min}]$ defined implicitly by
$\int_{-\tau(\varphi)}^0 a(\varphi(s))\,ds = 1$ (`\eqref{eq:thr_delay}`). -/
noncomputable def thresholdDelay {N : ℕ} (a : ℝ → ℝ) (a_min : ℝ)
    (φ : PhaseSpace (1 / a_min) N) : ℝ := by
  classical
  exact if h : ∃! τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 / a_min ∧
      (∫ s in (-τ)..0, a (extendByZero (1 / a_min) N φ s)) = 1 then
    Classical.choose h
  else
    1 / a_min

/-- Continuity of $s \mapsto a(\varphi(s))$ on $[-1/a_{\min}, 0]$. -/
lemma continuousOn_comp_extendByZero {N : ℕ} {a : ℝ → ℝ} (ha_cont : Continuous a)
    {a_min : ℝ} (φ : PhaseSpace (1 / a_min) N) :
    ContinuousOn (fun s ↦ a (extendByZero (1 / a_min) N φ s)) (Icc (-(1 / a_min)) 0) := by
  have heq : (fun u : Icc (-(1 / a_min)) 0 ↦ extendByZero (1 / a_min) N φ u.1) =
      fun u : Icc (-(1 / a_min)) 0 ↦ φ ⟨u.1, mem_KSet_of_mem_Icc u.2⟩ := by
    ext u; exact extendByZero_of_mem φ (mem_KSet_of_mem_Icc u.2)
  have hφ_rest : Continuous (fun u : Icc (-(1 / a_min)) 0 ↦ extendByZero (1 / a_min) N φ u.1) := by
    rw [heq]; exact φ.continuous.comp (continuous_induced_rng.mpr continuous_subtype_val)
  exact ha_cont.comp_continuousOn (continuousOn_iff_continuous_domRestrict.mpr hφ_rest)

/-- Existence, uniqueness, and bounds $1/a_{\max} \le \tau(\varphi) \le 1/a_{\min}$ for the
threshold delay `\eqref{eq:thr_delay}`. -/
theorem thresholdDelay_spec {N : ℕ} {a : ℝ → ℝ} {a_min a_max : ℝ}
    (ha_cont : Continuous a) (ha_min : 0 < a_min) (ha_lt : a_min < a_max)
    (ha_bounds : ∀ u, a u ∈ Icc a_min a_max) (φ : PhaseSpace (1 / a_min) N) :
    1 / a_max ≤ thresholdDelay a a_min φ ∧
    thresholdDelay a a_min φ ≤ 1 / a_min ∧
    (∫ s in (-thresholdDelay a a_min φ)..0, a (extendByZero (1 / a_min) N φ s)) = 1 ∧
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / a_min →
      (∫ s in (-τ)..0, a (extendByZero (1 / a_min) N φ s)) = 1 →
      τ = thresholdDelay a a_min φ := by
  have ha_max : 0 < a_max := ha_min.trans ha_lt
  let r := 1 / a_min
  have hr_pos : 0 < r := one_div_pos.mpr ha_min
  have h1max_le_r : 1 / a_max ≤ r := one_div_le_one_div_of_le ha_min ha_lt.le
  let g : ℝ → ℝ := fun s ↦ a (extendByZero r N φ s)
  have hg_cont : ContinuousOn g (Icc (-r) 0) := continuousOn_comp_extendByZero ha_cont φ
  have hint_of_le : ∀ {u v : ℝ}, -r ≤ u → u ≤ v → v ≤ 0 → IntervalIntegrable g volume u v := by
    intro u v h1 h2 h3
    have hc : ContinuousOn g (uIcc u v) := by
      rw [uIcc_of_le h2]; exact hg_cont.mono (Icc_subset_Icc h1 h3)
    exact hc.intervalIntegrable
  let F : ℝ → ℝ := fun τ ↦ ∫ s in (-τ)..0, g s
  have hF_mono : StrictMonoOn F (Icc 0 r) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hlt
    have hint1 : IntervalIntegrable g volume (-τ₂) (-τ₁) :=
      hint_of_le (by linarith [hτ₂.2]) (by linarith) (by linarith [hτ₁.1])
    have hint2 : IntervalIntegrable g volume (-τ₁) 0 :=
      hint_of_le (by linarith [hτ₁.2]) (by linarith [hτ₁.1]) le_rfl
    have hsplit : F τ₂ = (∫ s in (-τ₂)..(-τ₁), g s) + F τ₁ :=
      (integral_add_adjacent_intervals hint1 hint2).symm
    have hlow : (τ₂ - τ₁) * a_min ≤ ∫ s in (-τ₂)..(-τ₁), g s := by
      have hconst : ∫ _ in (-τ₂)..(-τ₁), a_min = (τ₂ - τ₁) * a_min := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const hint1 fun s _ ↦ (ha_bounds _).1
    have hpos : 0 < (τ₂ - τ₁) * a_min := mul_pos (sub_pos.mpr hlt) ha_min
    linarith
  have hF_cont : ContinuousOn F (Icc 0 r) := by
    have hint_icc : IntegrableOn g (uIcc (-r) 0) volume := by
      rw [uIcc_of_le (by linarith)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
        (hint_of_le le_rfl (by linarith) le_rfl)
    have hprim : ContinuousOn (fun u ↦ ∫ s in (-r)..u, g s) (Icc (-r) 0) := by
      simpa [uIcc_of_le (by linarith : -r ≤ 0)] using
        intervalIntegral.continuousOn_primitive_interval hint_icc
    refine ((continuousOn_const (c := ∫ s in (-r)..0, g s)).sub (hprim.comp
      continuous_neg.continuousOn fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)).congr
      fun τ hτ ↦ ?_
    have hadj := integral_add_adjacent_intervals
      (hint_of_le (u := -r) (v := -τ) le_rfl (by linarith [hτ.2]) (by linarith [hτ.1]))
      (hint_of_le (u := -τ) (v := 0) (by linarith [hτ.2]) (by linarith [hτ.1]) le_rfl)
    dsimp only [F, Pi.sub_apply, Function.comp_apply]; linarith
  have hF_low : F (1 / a_max) ≤ 1 := by
    have hconst : ∫ _ in (-(1 / a_max))..0, a_max = 1 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add]
      exact one_div_mul_cancel (ne_of_gt ha_max)
    have hle : ∫ s in (-(1 / a_max))..0, g s ≤ ∫ _ in (-(1 / a_max))..0, a_max :=
      intervalIntegral.integral_mono_on (by linarith [one_div_pos.mpr ha_max])
        (hint_of_le (u := -(1 / a_max)) (v := 0) (by linarith)
          (by linarith [one_div_pos.mpr ha_max]) le_rfl)
        intervalIntegrable_const fun s _ ↦ (ha_bounds _).2
    exact hle.trans_eq hconst
  have hF_high : 1 ≤ F r := by
    have hconst : ∫ _ in (-r)..0, a_min = 1 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add]
      exact one_div_mul_cancel (ne_of_gt ha_min)
    have hle : ∫ _ in (-r)..0, a_min ≤ ∫ s in (-r)..0, g s :=
      intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (hint_of_le (u := -r) (v := 0) le_rfl (by linarith) le_rfl)
        fun s _ ↦ (ha_bounds _).1
    exact hconst.symm.trans_le hle
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := intermediate_value_Icc h1max_le_r
    (hF_cont.mono (Icc_subset_Icc_left (one_div_nonneg.mpr ha_max.le))) ⟨hF_low, hF_high⟩
  have hτ₀_Icc : τ₀ ∈ Icc 0 r := ⟨(one_div_nonneg.mpr ha_max.le).trans hτ₀_mem.1, hτ₀_mem.2⟩
  have hex_uniq : ∃! τ : ℝ, 0 ≤ τ ∧ τ ≤ r ∧ F τ = 1 :=
    ⟨τ₀, ⟨hτ₀_Icc.1, hτ₀_Icc.2, hτ₀_eq⟩, fun τ ⟨h0, hr, hFeq⟩ ↦
      hF_mono.injOn ⟨h0, hr⟩ hτ₀_Icc (hFeq.trans hτ₀_eq.symm)⟩
  have hdef : thresholdDelay a a_min φ = τ₀ := by
    classical
    unfold thresholdDelay
    rw [dite_eq_left hex_uniq]
    exact ((Classical.choose_spec hex_uniq).2 τ₀ ⟨hτ₀_Icc.1, hτ₀_Icc.2, hτ₀_eq⟩).symm
  rw [hdef]
  exact ⟨hτ₀_mem.1, hτ₀_mem.2, hτ₀_eq, fun τ h0 hr hFeq ↦
    hF_mono.injOn ⟨h0, hr⟩ hτ₀_Icc (hFeq.trans hτ₀_eq.symm)⟩

/-- State-dependent cyclic DDE with threshold-type delay `\eqref{eq:thr_delay}`. -/
@[expose] noncomputable def thresholdSDDECyclic {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (a_min δ : ℝ) : SDDECyclic N where
  f := f
  δ := δ
  r := 1 / a_min
  τ _ φ := thresholdDelay a a_min φ

/-- Projection of `f` on `thresholdSDDECyclic`. -/
@[simp]
lemma thresholdSDDECyclic_f {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (a_min δ : ℝ) :
    (thresholdSDDECyclic f a a_min δ).f = f := rfl

/-- Projection of `δ` on `thresholdSDDECyclic`. -/
@[simp]
lemma thresholdSDDECyclic_δ {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (a_min δ : ℝ) :
    (thresholdSDDECyclic f a a_min δ).δ = δ := rfl

/-- Projection of `r` on `thresholdSDDECyclic`. -/
@[simp]
lemma thresholdSDDECyclic_r {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (a_min δ : ℝ) :
    (thresholdSDDECyclic f a a_min δ).r = 1 / a_min := rfl

/-- Projection of `τ` on `thresholdSDDECyclic`. -/
@[simp]
lemma thresholdSDDECyclic_τ {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (a_min δ : ℝ) (t : ℝ) (φ : PhaseSpace (1 / a_min) N) :
    (thresholdSDDECyclic f a a_min δ).τ t φ = thresholdDelay a a_min φ := rfl

/-- One-step integral identity $\int_{\eta(t)}^t a(x^0(s))\,ds = 1$ for a solution of
`\eqref{eq:sdde}`--`\eqref{eq:thr_delay}`. -/
lemma thresholdDelay_one_step_integral {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {a : ℝ → ℝ} {a_min a_max δ : ℝ} (ha_cont : Continuous a) (ha_min : 0 < a_min)
    (ha_lt : a_min < a_max) (ha_bounds : ∀ u, a u ∈ Icc a_min a_max) {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDESolOn (thresholdSDDECyclic f a a_min δ) I x)
    {t : ℝ} (ht : t ∈ I) :
    (∫ s in ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η t..t, a (x 0 s)) = 1 := by
  set sys := (thresholdSDDECyclic f a a_min δ).toCyclicDDE x
  set r := 1 / a_min
  set τt := thresholdDelay a a_min (segment r N x t)
  have hspec := thresholdDelay_spec ha_cont ha_min ha_lt ha_bounds (segment r N x t)
  have hτ_pos : 0 < τt := (one_div_pos.mpr (ha_min.trans ha_lt)).trans_le hspec.1
  have hx0_cont : ContinuousOn (coord N x 0) (Icc (t - r) t) := hx.to_isSolOn.continuousOn_Icc ht
  have heq_seg : ∀ s ∈ uIcc (-τt) 0,
      a (extendByZero r N (segment r N x t) s) = a (x 0 (t + s)) := by
    intro s hs; rw [uIcc_of_le (by linarith)] at hs
    rw [segment_apply_Icc (one_div_pos.mpr ha_min) N hx0_cont
      ⟨by linarith [hspec.2.1, hs.1], hs.2⟩, coord_of_le _ (Nat.zero_le N)]; rfl
  have hint_shift : (∫ s in (-τt)..0, a (x 0 (t + s))) = ∫ u in (t - τt)..t, a (x 0 u) := by
    simpa [add_comm t, sub_eq_add_neg] using
      intervalIntegral.integral_comp_add_right (fun u ↦ a (x 0 u)) t (a := -τt) (b := 0)
  have hη_eq : sys.η t = t - τt := rfl
  rw [hη_eq, ← hint_shift, ← intervalIntegral.integral_congr heq_seg]
  exact hspec.2.2.1

/-- Multi-step integral identity $\int_{\eta^k(t)}^t a(x^0(s))\,ds = k$ whenever
$t, \eta^k(t) \in I$ (`\eqref{eq:thr_delay}`). -/
theorem thresholdDelay_iterate_integral {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {a : ℝ → ℝ} {a_min a_max δ : ℝ} (ha_cont : Continuous a) (ha_min : 0 < a_min)
    (ha_lt : a_min < a_max) (ha_bounds : ∀ u, a u ∈ Icc a_min a_max) {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDESolOn (thresholdSDDECyclic f a a_min δ) I x)
    (k : ℕ) {t : ℝ} (ht : t ∈ I)
    (hηk : ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t ∈ I) :
    (∫ s in (((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t)..t, a (x 0 s)) =
      (k : ℝ) := by
  set sys := (thresholdSDDECyclic f a a_min δ).toCyclicDDE x
  have hstep_le : ∀ w : ℝ, sys.η w ≤ w := by
    intro w
    have hspec := thresholdDelay_spec ha_cont ha_min ha_lt ha_bounds (segment (1 / a_min) N x w)
    have hpos : 0 < thresholdDelay a a_min (segment (1 / a_min) N x w) :=
      (one_div_pos.mpr (ha_min.trans ha_lt)).trans_le hspec.1
    dsimp only [sys, SDDECyclic.toCyclicDDE, thresholdSDDECyclic]; linarith
  have hiter_le : ∀ j : ℕ, sys.η^[j] t ≤ t := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply']; exact (hstep_le _).trans ih
  have hiter_antitone : Antitone (fun j : ℕ ↦ sys.η^[j] t) :=
    antitone_nat_of_succ_le fun j ↦ by rw [Function.iterate_succ_apply']; exact hstep_le _
  have hiter_mem : ∀ n : ℕ, sys.η^[n] t ∈ I → ∀ j : ℕ, j ≤ n → sys.η^[j] t ∈ I := by
    intro n hηn j hj
    have hsub := hx.interval_ordConnected.uIcc_subset hηn ht
    rw [uIcc_of_le (hiter_le n)] at hsub; exact hsub ⟨hiter_antitone hj, hiter_le j⟩
  have hcont_I : ContinuousOn (fun s ↦ a (x 0 s)) I :=
    ha_cont.comp_continuousOn (hx.contDiffOn_coord 0).continuousOn
  have hint : ∀ u v : ℝ, u ∈ I → v ∈ I → IntervalIntegrable (fun s ↦ a (x 0 s)) volume u v :=
    fun u v hu hv ↦ (hcont_I.mono (hx.interval_ordConnected.uIcc_subset hu hv)).intervalIntegrable
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_mem : sys.η^[m] t ∈ I := hiter_mem (m + 1) hηk m (Nat.le_succ m)
    have hint1 := hint _ _ hηk hm_mem
    have hint2 := hint _ _ hm_mem ht
    rw [Function.iterate_succ_apply'] at hint1 ⊢
    rw [← integral_add_adjacent_intervals hint1 hint2,
      thresholdDelay_one_step_integral ha_cont ha_min ha_lt ha_bounds hx hm_mem, ih hm_mem]
    push_cast; ring

/-- Strict monotonicity and uniform Lipschitz bound $|\eta^k(t_1) - \eta^k(t_2)| \le
(a_{\max}/a_{\min})|t_1 - t_2|$ for threshold delays (Section 4.1). -/
theorem thresholdDelay_iterate_strictMono_and_lip {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {a : ℝ → ℝ} {a_min a_max δ : ℝ} (ha_cont : Continuous a) (ha_min : 0 < a_min)
    (ha_lt : a_min < a_max) (ha_bounds : ∀ u, a u ∈ Icc a_min a_max) {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDESolOn (thresholdSDDECyclic f a a_min δ) I x)
    (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I)
    (hηk₁ : ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t₁ ∈ I)
    (hηk₂ : ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t₂ ∈ I)
    (hlt : t₁ < t₂) :
    ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t₁ <
      ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t₂ ∧
    |((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t₁ -
      ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t₂| ≤
      (a_max / a_min) * |t₁ - t₂| := by
  set sys := (thresholdSDDECyclic f a a_min δ).toCyclicDDE x
  have h1 := thresholdDelay_iterate_integral ha_cont ha_min ha_lt ha_bounds hx k ht₁ hηk₁
  have h2 := thresholdDelay_iterate_integral ha_cont ha_min ha_lt ha_bounds hx k ht₂ hηk₂
  have hcont_I : ContinuousOn (fun s ↦ a (x 0 s)) I :=
    ha_cont.comp_continuousOn (hx.contDiffOn_coord 0).continuousOn
  have hint : ∀ u v : ℝ, u ∈ I → v ∈ I → IntervalIntegrable (fun s ↦ a (x 0 s)) volume u v :=
    fun u v hu hv ↦ (hcont_I.mono (hx.interval_ordConnected.uIcc_subset hu hv)).intervalIntegrable
  have hadj1 : (∫ s in (sys.η^[k] t₁)..(sys.η^[k] t₂), a (x 0 s)) +
      (∫ s in (sys.η^[k] t₂)..t₁, a (x 0 s)) = (k : ℝ) := by
    rw [integral_add_adjacent_intervals (hint _ _ hηk₁ hηk₂) (hint _ _ hηk₂ ht₁), h1]
  have hadj2 : (∫ s in (sys.η^[k] t₂)..t₁, a (x 0 s)) +
      (∫ s in t₁..t₂, a (x 0 s)) = (k : ℝ) := by
    rw [integral_add_adjacent_intervals (hint _ _ hηk₂ ht₁) (hint _ _ ht₁ ht₂), h2]
  have heq_int : ∫ s in (sys.η^[k] t₁)..(sys.η^[k] t₂), a (x 0 s) = ∫ s in t₁..t₂, a (x 0 s) := by
    linarith
  have hconst_mono : ∀ {c u v : ℝ}, u ≤ v → u ∈ I → v ∈ I → (∀ s, c ≤ a s) →
      (v - u) * c ≤ ∫ s in u..v, a (x 0 s) := by
    intro c u v huv hu hv hca
    have hc : ∫ _ in u..v, c = (v - u) * c := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on huv intervalIntegrable_const (hint u v hu hv)
      fun s _ ↦ hca _
  have hrhs_pos : 0 < ∫ s in t₁..t₂, a (x 0 s) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hlt) ha_min)
      (hconst_mono hlt.le ht₁ ht₂ fun s ↦ (ha_bounds s).1)
  have hη_lt : sys.η^[k] t₁ < sys.η^[k] t₂ := by
    by_contra hge; push Not at hge
    have hnonneg : 0 ≤ ∫ s in (sys.η^[k] t₂)..(sys.η^[k] t₁), a (x 0 s) :=
      intervalIntegral.integral_nonneg hge fun s _ ↦ ha_min.le.trans (ha_bounds _).1
    rw [intervalIntegral.integral_symm] at heq_int; linarith
  have hlow_lhs := hconst_mono hη_lt.le hηk₁ hηk₂ fun s ↦ (ha_bounds s).1
  have hhigh_rhs : (∫ s in t₁..t₂, a (x 0 s)) ≤ (t₂ - t₁) * a_max := by
    have hc : ∫ _ in t₁..t₂, a_max = (t₂ - t₁) * a_max := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on hlt.le (hint _ _ ht₁ ht₂)
      intervalIntegrable_const fun s _ ↦ (ha_bounds _).2
  refine ⟨hη_lt, ?_⟩
  rw [abs_of_neg (sub_neg.mpr hη_lt), abs_of_neg (sub_neg.mpr hlt),
    div_mul_eq_mul_div, le_div_iff₀ ha_min]
  linarith

/-- Strict monotonicity of $\eta^k$ for an entire solution of
`\eqref{eq:sdde}`--`\eqref{eq:thr_delay}`. -/
theorem thresholdDelay_iterate_strictMono {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {a : ℝ → ℝ} {a_min a_max δ : ℝ} (ha_cont : Continuous a) (ha_min : 0 < a_min)
    (ha_lt : a_min < a_max) (ha_bounds : ∀ u, a u ∈ Icc a_min a_max)
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDEEntireSol (thresholdSDDECyclic f a a_min δ) x)
    (k : ℕ) :
    StrictMono (((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k]) :=
  fun _ _ hlt ↦ (thresholdDelay_iterate_strictMono_and_lip ha_cont ha_min ha_lt ha_bounds hx k
    trivial trivial trivial trivial hlt).1

/-- Uniform Lipschitz bound $|\eta^k(t_1) - \eta^k(t_2)| \le (a_{\max}/a_{\min})|t_1 - t_2|$ for
an entire solution of `\eqref{eq:sdde}`--`\eqref{eq:thr_delay}`. -/
theorem thresholdDelay_iterate_lip {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {a : ℝ → ℝ} {a_min a_max δ : ℝ} (ha_cont : Continuous a) (ha_min : 0 < a_min)
    (ha_lt : a_min < a_max) (ha_bounds : ∀ u, a u ∈ Icc a_min a_max)
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDEEntireSol (thresholdSDDECyclic f a a_min δ) x)
    (k : ℕ) (t₁ t₂ : ℝ) :
    |((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t₁ -
      ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η^[k] t₂| ≤
      (a_max / a_min) * |t₁ - t₂| := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact (thresholdDelay_iterate_strictMono_and_lip ha_cont ha_min ha_lt ha_bounds hx k
      trivial trivial trivial trivial hlt).2
  · simp
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]
    exact (thresholdDelay_iterate_strictMono_and_lip ha_cont ha_min ha_lt ha_bounds hx k
      trivial trivial trivial trivial hgt).2

/-- Hypotheses `(H_3)` and `(H_5)` hold for the induced `CyclicDDE` of any entire solution with
threshold-type delay `\eqref{eq:thr_delay}`. -/
theorem thresholdDelay_isValidDelay_and_uniformLip {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {a : ℝ → ℝ} {a_min a_max δ : ℝ} (ha_cont : Continuous a) (ha_min : 0 < a_min)
    (ha_lt : a_min < a_max) (ha_bounds : ∀ u, a u ∈ Icc a_min a_max)
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDEEntireSol (thresholdSDDECyclic f a a_min δ) x) :
    ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).IsValidDelay ∧
    ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).HasUniformLipIterates := by
  have hlip1 : LipschitzWith (Real.toNNReal (a_max / a_min))
      ((thresholdSDDECyclic f a a_min δ).toCyclicDDE x).η := by
    rw [lipschitzWith_iff_dist_le_mul]; intro t₁ t₂
    rw [Real.coe_toNNReal _ (div_nonneg (ha_min.trans ha_lt).le ha_min.le),
      Real.dist_eq, Real.dist_eq]
    exact thresholdDelay_iterate_lip ha_cont ha_min ha_lt ha_bounds hx 1 t₁ t₂
  refine ⟨⟨one_div_pos.mpr ha_min, hlip1.continuous,
    by simpa using thresholdDelay_iterate_strictMono ha_cont ha_min ha_lt ha_bounds hx 1,
    fun t ↦ ?_⟩, ⟨a_max / a_min, div_pos (ha_min.trans ha_lt) ha_min,
      thresholdDelay_iterate_lip ha_cont ha_min ha_lt ha_bounds hx⟩⟩
  have hspec := thresholdDelay_spec ha_cont ha_min ha_lt ha_bounds (segment (1 / a_min) N x t)
  rw [SDDECyclic.toCyclicDDE_delay]
  dsimp only [SDDECyclic.toCyclicDDE, thresholdSDDECyclic]
  exact ⟨(one_div_pos.mpr (ha_min.trans ha_lt)).trans_le hspec.1, hspec.2.1⟩

end ThresholdDelay

end Papers.arxiv_2502_03648
