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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2502_03648.RegularityFiniteness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear System Reduction and Node Sign Persistence

Linearization of a solution $x$ of the nonlinear unidirectional cyclic DDE system along the
trajectory via integral mean-value coefficients $a^i(t), b^i(t)$, exponential rescaling
$y^i(t) = \exp(-\int_{t_0}^t a^i(s)\,ds) x^i(t)$ to the pure-coupling linear system,
equivalence of sign changes, Lyapunov functional $V$, zero invariance, and regularity
membership $\mathcal{R}_{-\tau(t)}$, together with local sign persistence at nonzero nodes.

## Main declarations

- `coeffA`, `coeffB`: integral mean-value coefficients $a^i(t)$ and $b^i(t)$ (`\eqref{def:ab}`).
- `sol_linearized_hasDerivWithinAt`: $\dot x^i(t) = a^i(t) x^i(t) + b^i(t) x^{i+1}(t)$
  (`\eqref{eq:x}`).
- `rescaledSol`, `rescaledCoeffC`, `linearizedCyclicDDE`: rescaled solution $y$ and linear
  cyclic system (`\eqref{def:y}`, `\eqref{eq:y}`).
- `linearReduction_isSolOn`, `linearReduction_segment_eq_factor_mul`,
  `linearReduction_zero_invariant`, `linearReduction_signChanges_and_lyapunovV_eq`,
  `linearReduction_mem_regularSet`: Lemma 2.2.
- `eventually_segment_mul_pos_of_ne_zero`: local sign persistence at nonzero nodes
  (Remark 3.2, ).

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 2.3 (`\eqref{def:ab}`--`\eqref{eq:y}`, Lemma 2.2 ): `coeffA`,
    `coeffB`, `rescaledSol`, `rescaledCoeffC`, `linearizedCyclicDDE`, and the
    `linearReduction_*` theorems.
  - Section 3.1 (Remark 3.2 ): `eventually_segment_mul_pos_of_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Integral mean-value coefficients and linearized system -/

section Linearization

/-- Integral mean-value coefficient $a^i(t) = \int_0^1 D_2 f^i(t, h x^i(t), x^{i+1}(t))\,dh$. -/
noncomputable def coeffA {N : ℕ} (sys : CyclicDDE N) (x : Fin (N + 1) → ℝ → ℝ)
    (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  ∫ h in (0 : ℝ)..1,
    deriv (fun u' ↦ sys.f i t u' (nextCoord N sys.η x i.val t)) (h * x i t)

/-- Integral mean-value coefficient $b^i(t) = \int_0^1 D_3 f^i(t, 0, h x^{i+1}(t))\,dh$. -/
noncomputable def coeffB {N : ℕ} (sys : CyclicDDE N) (x : Fin (N + 1) → ℝ → ℝ)
    (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  ∫ h in (0 : ℝ)..1,
    deriv (fun v' ↦ sys.f i t 0 v') (h * nextCoord N sys.η x i.val t)

/-- Continuity of `nextCoord N sys.η x i.val` on $I$ for a solution `x` of `sys` on $I$. -/
lemma continuousOn_nextCoord {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSolOn sys I x) (hdelay : sys.IsValidDelay)
    (i : ℕ) :
    ContinuousOn (nextCoord N sys.η x i) I := by
  by_cases hi : i < N
  · have hle : i + 1 ≤ N := Nat.succ_le_of_lt hi
    have hcongr : EqOn (nextCoord N sys.η x i) (x ⟨i + 1, Nat.lt_succ_of_le hle⟩) I := by
      intro t _
      rw [nextCoord_of_lt _ _ hi, coord_of_le x hle t]
    exact (hx.contDiffOn_coord ⟨i + 1, Nat.lt_succ_of_le hle⟩).continuousOn.congr hcongr
  · have hsub : MapsTo sys.η I {s : ℝ | ∃ t ∈ I, s ∈ Icc (t - sys.r) t} := by
      intro t ht
      refine ⟨t, ht, ?_⟩
      have hd := hdelay.2.2.2 t
      rw [CyclicDDE.delay_def] at hd
      exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
    have hcongr : EqOn (nextCoord N sys.η x i) (fun t ↦ coord N x 0 (sys.η t)) I := by
      intro t _
      simp [nextCoord_def, hi]
    exact (hx.continuousOn_coord0.comp hdelay.2.1.continuousOn hsub).congr hcongr

/-- Continuity of $t \mapsto a^i(t)$ on $I$ under `(H_1)` and `(H_3)`. -/
lemma continuousOn_coeffA {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (i : Fin (N + 1)) :
    ContinuousOn (coeffA sys x i) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : I → ℝ → ℝ := fun t h ↦
    deriv (fun u' ↦ sys.f i t.1 u' (nextCoord N sys.η x i.val t.1)) (h * x i t.1)
  have hg_cont : Continuous g.uncurry := by
    have hxi : Continuous (fun t : I ↦ x i t.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hx.contDiffOn_coord i).continuousOn
    have hv : Continuous (fun t : I ↦ nextCoord N sys.η x i.val t.1) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_nextCoord hx hdelay i.val)
    have hmap : Continuous (fun p : I × ℝ ↦
        (p.1.1, (p.2 * x i p.1.1, nextCoord N sys.η x i.val p.1.1))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_snd.mul (hxi.comp continuous_fst)).prodMk (hv.comp continuous_fst))
    exact (hf1 i).2.2.2.1.comp hmap
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 1

/-- Continuity of $t \mapsto b^i(t)$ on $I$ under `(H_1)` and `(H_3)`. -/
lemma continuousOn_coeffB {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (i : Fin (N + 1)) :
    ContinuousOn (coeffB sys x i) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : I → ℝ → ℝ := fun t h ↦
    deriv (fun v' ↦ sys.f i t.1 0 v') (h * nextCoord N sys.η x i.val t.1)
  have hg_cont : Continuous g.uncurry := by
    have hv : Continuous (fun t : I ↦ nextCoord N sys.η x i.val t.1) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_nextCoord hx hdelay i.val)
    have hmap : Continuous (fun p : I × ℝ ↦
        (p.1.1, ((0 : ℝ), p.2 * nextCoord N sys.η x i.val p.1.1))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.prodMk (continuous_snd.mul (hv.comp continuous_fst)))
    exact (hf1 i).2.2.2.2.comp hmap
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 1

/-- Under `(H_1)` and `(H_2)`, $f^i(t, 0, 0) = 0$ for every $0 \le i \le N$ and
$t \in \mathbb{R}$. -/
lemma f_zero_zero {N : ℕ} {sys : CyclicDDE N} (hf1 : sys.IsContinuousC1)
    (hf2 : sys.HasFeedback) (i : Fin (N + 1)) (t : ℝ) :
    sys.f i t 0 0 = 0 := by
  have hcont : Continuous (fun v : ℝ ↦ sys.f i t 0 v) :=
    (hf1 i).1.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have ht0 : Tendsto (fun v : ℝ ↦ sys.f i t 0 v) (𝓝 0) (𝓝 (sys.f i t 0 0)) :=
    hcont.continuousAt
  by_cases hi : i.val < N
  · have hpos : ∀ v : ℝ, 0 < v → 0 ≤ sys.f i t 0 v := by
      intro v hv
      have hmul := (hf2.2.1 i hi t v).1 (ne_of_gt hv)
      exact le_of_lt (pos_of_mul_pos_right hmul hv.le)
    have hneg : ∀ v : ℝ, v < 0 → sys.f i t 0 v ≤ 0 := by
      intro v hv
      have hmul := (hf2.2.1 i hi t v).1 (ne_of_lt hv)
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hv.le hgt.le) hmul
    have hge0 : 0 ≤ sys.f i t 0 0 :=
      ge_of_tendsto (ht0.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
        (eventually_nhdsWithin_of_forall fun v hv ↦ hpos v hv)
    have hle0 : sys.f i t 0 0 ≤ 0 :=
      le_of_tendsto (ht0.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ))))
        (eventually_nhdsWithin_of_forall fun v hv ↦ hneg v hv)
    exact le_antisymm hle0 hge0
  · have hi_lt := i.isLt
    have hi_eq : i = Fin.last N := by ext; dsimp; omega
    subst hi_eq
    have hδ_ne : sys.δ ≠ 0 := by rcases hf2.1 with h | h <;> simp [h]
    have hpos : ∀ v : ℝ, 0 < v → 0 ≤ sys.δ * sys.f (Fin.last N) t 0 v := by
      intro v hv
      have hmul := (hf2.2.2 t v).1 (ne_of_gt hv)
      have hmul' : 0 < v * (sys.δ * sys.f (Fin.last N) t 0 v) := by
        linarith [show v * (sys.δ * sys.f (Fin.last N) t 0 v) =
          sys.δ * v * sys.f (Fin.last N) t 0 v by ring]
      exact le_of_lt (pos_of_mul_pos_right hmul' hv.le)
    have hneg : ∀ v : ℝ, v < 0 → sys.δ * sys.f (Fin.last N) t 0 v ≤ 0 := by
      intro v hv
      have hmul := (hf2.2.2 t v).1 (ne_of_lt hv)
      by_contra hgt; push Not at hgt
      have hnp : v * (sys.δ * sys.f (Fin.last N) t 0 v) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hv.le hgt.le
      linarith [show v * (sys.δ * sys.f (Fin.last N) t 0 v) =
        sys.δ * v * sys.f (Fin.last N) t 0 v by ring]
    have ht0' : Tendsto (fun v : ℝ ↦ sys.δ * sys.f (Fin.last N) t 0 v) (𝓝 0)
        (𝓝 (sys.δ * sys.f (Fin.last N) t 0 0)) :=
      tendsto_const_nhds.mul ht0
    have hge0 : 0 ≤ sys.δ * sys.f (Fin.last N) t 0 0 :=
      ge_of_tendsto (ht0'.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
        (eventually_nhdsWithin_of_forall fun v hv ↦ hpos v hv)
    have hle0 : sys.δ * sys.f (Fin.last N) t 0 0 ≤ 0 :=
      le_of_tendsto (ht0'.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ))))
        (eventually_nhdsWithin_of_forall fun v hv ↦ hneg v hv)
    have hprod0 : sys.δ * sys.f (Fin.last N) t 0 0 = 0 := le_antisymm hle0 hge0
    exact (mul_eq_zero.mp hprod0).resolve_left hδ_ne

/-- Mean-value integral identity for `coeffA`:
$a^i(t) x^i(t) = f^i(t, x^i(t), x^{i+1}(t)) - f^i(t, 0, x^{i+1}(t))$. -/
lemma coeffA_mul_eq {N : ℕ} (sys : CyclicDDE N) (hf1 : sys.IsContinuousC1)
    (x : Fin (N + 1) → ℝ → ℝ) (i : Fin (N + 1)) (t : ℝ) :
    coeffA sys x i t * x i t =
      sys.f i t (x i t) (nextCoord N sys.η x i.val t) -
        sys.f i t 0 (nextCoord N sys.η x i.val t) := by
  set u := x i t
  set v := nextCoord N sys.η x i.val t
  let g : ℝ → ℝ := fun h ↦ sys.f i t (h * u) v
  let g' : ℝ → ℝ := fun h ↦ deriv (fun u' ↦ sys.f i t u' v) (h * u) * u
  have hderiv : ∀ h ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' h) h := by
    intro h _
    have h1 := ((hf1 i).2.1 t (h * u) v).hasDerivAt
    have h2 : HasDerivAt (fun h : ℝ ↦ h * u) u h := by
      simpa using (hasDerivAt_id h).mul_const u
    exact h1.comp h h2
  have hint : IntervalIntegrable g' volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hc : Continuous (fun h : ℝ ↦ deriv (fun u' ↦ sys.f i t u' v) (h * u)) :=
      (hf1 i).2.2.2.1.comp
        (continuous_const.prodMk ((continuous_id.mul continuous_const).prodMk continuous_const))
    exact hc.mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmul : ∫ h in (0 : ℝ)..1, g' h = coeffA sys x i t * u :=
    intervalIntegral.integral_mul_const u _
  rw [hmul] at hftc
  simpa [g] using hftc

/-- Mean-value integral identity for `coeffB`:
$b^i(t) x^{i+1}(t) = f^i(t, 0, x^{i+1}(t))$. -/
lemma coeffB_mul_eq {N : ℕ} (sys : CyclicDDE N) (hf1 : sys.IsContinuousC1)
    (hf2 : sys.HasFeedback) (x : Fin (N + 1) → ℝ → ℝ) (i : Fin (N + 1)) (t : ℝ) :
    coeffB sys x i t * nextCoord N sys.η x i.val t =
      sys.f i t 0 (nextCoord N sys.η x i.val t) := by
  set v := nextCoord N sys.η x i.val t
  let g : ℝ → ℝ := fun h ↦ sys.f i t 0 (h * v)
  let g' : ℝ → ℝ := fun h ↦ deriv (fun v' ↦ sys.f i t 0 v') (h * v) * v
  have hderiv : ∀ h ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' h) h := by
    intro h _
    have h1 := ((hf1 i).2.2.1 t 0 (h * v)).hasDerivAt
    have h2 : HasDerivAt (fun h : ℝ ↦ h * v) v h := by
      simpa using (hasDerivAt_id h).mul_const v
    exact h1.comp h h2
  have hint : IntervalIntegrable g' volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hc : Continuous (fun h : ℝ ↦ deriv (fun v' ↦ sys.f i t 0 v') (h * v)) :=
      (hf1 i).2.2.2.2.comp
        (continuous_const.prodMk (continuous_const.prodMk (continuous_id.mul continuous_const)))
    exact hc.mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmul : ∫ h in (0 : ℝ)..1, g' h = coeffB sys x i t * v :=
    intervalIntegral.integral_mul_const v _
  rw [hmul] at hftc
  have hg0 : g 0 = 0 := by simpa [g] using f_zero_zero hf1 hf2 i t
  have hg1 : g 1 = sys.f i t 0 v := by simp [g]
  linarith

/-- Strict positivity $b^i(t) > 0$ for $0 \le i \le N - 1$. -/
lemma coeffB_pos {N : ℕ} (sys : CyclicDDE N) (hf1 : sys.IsContinuousC1)
    (hf2 : sys.HasFeedback) (x : Fin (N + 1) → ℝ → ℝ)
    {i : Fin (N + 1)} (hi : i.val < N) (t : ℝ) :
    0 < coeffB sys x i t := by
  set v := nextCoord N sys.η x i.val t
  by_cases hv : v = 0
  · dsimp only [coeffB]
    simp only [v, hv, mul_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    exact (hf2.2.1 i hi t 0).2
  · have hmul := coeffB_mul_eq sys hf1 hf2 x i t
    have hpos : 0 < coeffB sys x i t * v ^ 2 := by
      calc coeffB sys x i t * v ^ 2
          = v * (coeffB sys x i t * v) := by ring
        _ = v * sys.f i t 0 v := by rw [hmul]
        _ > 0 := (hf2.2.1 i hi t v).1 hv
    exact pos_of_mul_pos_left hpos (sq_nonneg v)

/-- Strict positivity $\delta b^N(t) > 0$. -/
lemma delta_mul_coeffB_pos {N : ℕ} (sys : CyclicDDE N) (hf1 : sys.IsContinuousC1)
    (hf2 : sys.HasFeedback) (x : Fin (N + 1) → ℝ → ℝ) (t : ℝ) :
    0 < sys.δ * coeffB sys x (Fin.last N) t := by
  set v := nextCoord N sys.η x (Fin.last N).val t
  by_cases hv : v = 0
  · dsimp only [coeffB]
    simp only [v, hv, mul_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    exact (hf2.2.2 t 0).2
  · have hmul := coeffB_mul_eq sys hf1 hf2 x (Fin.last N) t
    have hpos : 0 < (sys.δ * coeffB sys x (Fin.last N) t) * v ^ 2 := by
      calc (sys.δ * coeffB sys x (Fin.last N) t) * v ^ 2
          = sys.δ * v * (coeffB sys x (Fin.last N) t * v) := by ring
        _ = sys.δ * v * sys.f (Fin.last N) t 0 v := by rw [hmul]
        _ > 0 := (hf2.2.2 t v).1 hv
    exact pos_of_mul_pos_left hpos (sq_nonneg v)

/-- Equation `\eqref{eq:x}`: any solution `x` of `sys` on $I$ satisfies
$\dot x^i(t) = a^i(t) x^i(t) + b^i(t) x^{i+1}(t)$ on $I$. -/
theorem sol_linearized_hasDerivWithinAt {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hx : IsSolOn sys I x) (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (x i)
      (coeffA sys x i t * x i t + coeffB sys x i t * nextCoord N sys.η x i.val t) I t := by
  have hd := hx.hasDerivWithinAt i t ht
  have heq : sys.f i t (x i t) (nextCoord N sys.η x i.val t) =
      coeffA sys x i t * x i t + coeffB sys x i t * nextCoord N sys.η x i.val t := by
    have hA := coeffA_mul_eq sys hf1 x i t
    have hB := coeffB_mul_eq sys hf1 hf2 x i t
    linarith
  rwa [heq] at hd

end Linearization

/-! ### Exponential rescaling and Lemma 2.2 -/

section RescaledSystem

/-- Left-continuous extension of `coeffA`: equals `coeffA sys x i s` on $I$, and is held constant
at `coeffA sys x i (sInf I)` to the left of $I$ when $I$ is bounded below. -/
noncomputable def extCoeffA {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (i : Fin (N + 1)) (s : ℝ) : ℝ := by
  classical
  exact if BddBelow I then coeffA sys x i (max (sInf I) s) else coeffA sys x i s

/-- `extCoeffA` agrees with `coeffA` on $I$. -/
lemma extCoeffA_eq_coeffA_of_mem {N : ℕ} (sys : CyclicDDE N) {I : Set ℝ}
    (x : Fin (N + 1) → ℝ → ℝ) (i : Fin (N + 1)) {s : ℝ} (hs : s ∈ I) :
    extCoeffA sys I x i s = coeffA sys x i s := by
  dsimp only [extCoeffA]
  split_ifs with hbdd
  · rw [max_eq_right (csInf_le hbdd hs)]
  · rfl

/-- Closed intervals $[a, b]$ ($a \le b$) are left-closed (`BddBelow I → sInf I ∈ I`). -/
lemma leftClosed_Icc {a b : ℝ} (hab : a ≤ b) :
    BddBelow (Icc a b) → sInf (Icc a b) ∈ Icc a b := fun _ ↦ by
  rw [csInf_Icc hab]; exact left_mem_Icc.mpr hab

/-- Positive exponential rescaling factor $\exp(-\int_{t_0}^t \tilde a^i(s)\,ds)$. -/
noncomputable def expRescaleFactor {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in t₀..t, extCoeffA sys I x i s)

/-- `expRescaleFactor` is strictly positive everywhere. -/
lemma expRescaleFactor_pos {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (i : Fin (N + 1)) (t : ℝ) :
    0 < expRescaleFactor sys I x t₀ i t :=
  Real.exp_pos _

/-- Rescaled coordinate $y^i(t) = \exp(-\int_{t_0}^t \tilde a^i(s)\,ds) x^i(t)$
(`\eqref{def:y}`). -/
noncomputable def rescaledSol {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  expRescaleFactor sys I x t₀ i t * x i t

/-- Coupling coefficients $c^i(t)$ of the rescaled linear cyclic system (`\eqref{eq:y}`). -/
noncomputable def rescaledCoeffC {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (i : Fin (N + 1)) (t : ℝ) : ℝ :=
  if hi : i.val < N then
    coeffB sys x i t *
      Real.exp ((∫ s in t₀..t, extCoeffA sys I x ⟨i.val + 1, by omega⟩ s) -
        (∫ s in t₀..t, extCoeffA sys I x i s))
  else
    coeffB sys x i t *
      Real.exp ((∫ s in t₀..sys.η t, extCoeffA sys I x 0 s) -
        (∫ s in t₀..t, extCoeffA sys I x i s))

/-- Linearized unidirectional cyclic DDE system `\eqref{eq:y}` associated with $(x, t_0)$. -/
noncomputable def linearizedCyclicDDE {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) : CyclicDDE N where
  f i t _u v := rescaledCoeffC sys I x t₀ i t * v
  η := sys.η
  δ := sys.δ
  r := sys.r

/-- Strict positivity $c^i(t) > 0$ for $0 \le i \le N - 1$. -/
lemma rescaledCoeffC_pos {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) {i : Fin (N + 1)} (hi : i.val < N) (t : ℝ) :
    0 < rescaledCoeffC sys I x t₀ i t := by
  dsimp only [rescaledCoeffC]
  rw [dite_eq_left hi]
  exact mul_pos (coeffB_pos sys hf1 hf2 x hi t) (Real.exp_pos _)

/-- Strict positivity $\delta c^N(t) > 0$. -/
lemma delta_mul_rescaledCoeffC_pos {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (t : ℝ) :
    0 < sys.δ * rescaledCoeffC sys I x t₀ (Fin.last N) t := by
  dsimp only [rescaledCoeffC]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  rw [← mul_assoc]
  exact mul_pos (delta_mul_coeffB_pos sys hf1 hf2 x t) (Real.exp_pos _)

/-- `linearizedCyclicDDE` satisfies `(H_2)` (`HasFeedback`). -/
lemma linearizedCyclicDDE_hasFeedback {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) :
    (linearizedCyclicDDE sys I x t₀).HasFeedback := by
  refine ⟨hf2.1, fun i hi t v ↦ ?_, fun t v ↦ ?_⟩
  · have hc := rescaledCoeffC_pos sys I hf1 hf2 x t₀ hi t
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hprod : 0 < rescaledCoeffC sys I x t₀ i t * v ^ 2 :=
        mul_pos hc (sq_pos_of_ne_zero hv)
      have hid : v * (linearizedCyclicDDE sys I x t₀).f i t 0 v =
          rescaledCoeffC sys I x t₀ i t * v ^ 2 := by
        dsimp only [linearizedCyclicDDE]; ring
      rwa [hid]
    · have hd : HasDerivAt (fun v' : ℝ ↦ rescaledCoeffC sys I x t₀ i t * v')
          (rescaledCoeffC sys I x t₀ i t) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (rescaledCoeffC sys I x t₀ i t)
      dsimp only [linearizedCyclicDDE]
      rw [hd.deriv]; exact hc
  · have hc := delta_mul_rescaledCoeffC_pos sys I hf1 hf2 x t₀ t
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hprod : 0 < (sys.δ * rescaledCoeffC sys I x t₀ (Fin.last N) t) * v ^ 2 :=
        mul_pos hc (sq_pos_of_ne_zero hv)
      have hid : (linearizedCyclicDDE sys I x t₀).δ * v *
          (linearizedCyclicDDE sys I x t₀).f (Fin.last N) t 0 v =
          (sys.δ * rescaledCoeffC sys I x t₀ (Fin.last N) t) * v ^ 2 := by
        dsimp only [linearizedCyclicDDE]; ring
      rwa [hid]
    · have hd : HasDerivAt (fun v' : ℝ ↦ rescaledCoeffC sys I x t₀ (Fin.last N) t * v')
          (rescaledCoeffC sys I x t₀ (Fin.last N) t) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul
          (rescaledCoeffC sys I x t₀ (Fin.last N) t)
      dsimp only [linearizedCyclicDDE]
      rw [hd.deriv]; exact hc

/-- On a left-closed solution interval $I$ (`BddBelow I → sInf I ∈ I`), `extCoeffA` is continuous
on the downward closure $\{s \in \mathbb{R} \mid \exists u \in I,\ s \le u\}$. -/
lemma continuousOn_extCoeffA_downward {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (hI_left : BddBelow I → sInf I ∈ I) (i : Fin (N + 1)) :
    ContinuousOn (extCoeffA sys I x i) {s : ℝ | ∃ u ∈ I, s ≤ u} := by
  have hcontA := continuousOn_coeffA hf1 hdelay hx i
  unfold extCoeffA
  split_ifs with hbdd
  · have hm : sInf I ∈ I := hI_left hbdd
    have hmaps : MapsTo (fun s : ℝ ↦ max (sInf I) s) {s : ℝ | ∃ u ∈ I, s ≤ u} I := by
      rintro s ⟨u, hu, hsu⟩
      have hmu : sInf I ≤ u := csInf_le hbdd hu
      have hsub := hx.interval_ordConnected.uIcc_subset hm hu
      rw [uIcc_of_le hmu] at hsub
      exact hsub ⟨le_max_left _ _, max_le hmu hsu⟩
    exact hcontA.comp (continuous_const.max continuous_id).continuousOn hmaps
  · have hsub : {s : ℝ | ∃ u ∈ I, s ≤ u} ⊆ I := by
      rintro s ⟨u, hu, hsu⟩
      rw [not_bddBelow_iff] at hbdd
      obtain ⟨v, hv, hvs⟩ := hbdd s
      have hvu := hx.interval_ordConnected.uIcc_subset hv hu
      rw [uIcc_of_le (hvs.le.trans hsu)] at hvu
      exact hvu ⟨hvs.le, hsu⟩
    exact hcontA.mono hsub

/-- On an order-connected set $I$, for $t_0, t \in I$, `extCoeffA` is interval integrable on
$t_0..t$. -/
lemma intervalIntegrable_extCoeffA_of_mem {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (i : Fin (N + 1)) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    IntervalIntegrable (extCoeffA sys I x i) volume t₀ t := by
  have hsub : uIcc t₀ t ⊆ I := hx.interval_ordConnected.uIcc_subset ht₀ ht
  refine ((continuousOn_coeffA hf1 hdelay hx i).mono hsub).intervalIntegrable.congr fun s hs ↦ ?_
  exact (extCoeffA_eq_coeffA_of_mem sys x i (hsub (uIoc_subset_uIcc hs))).symm

/-- On a left-closed solution interval $I$, `extCoeffA` is interval integrable between any two
points of $\{s \in \mathbb{R} \mid \exists u \in I,\ s \le u\}$. -/
lemma intervalIntegrable_extCoeffA_downward {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (hI_left : BddBelow I → sInf I ∈ I) (i : Fin (N + 1))
    {u v : ℝ} (hu : u ∈ {s : ℝ | ∃ w ∈ I, s ≤ w}) (hv : v ∈ {s : ℝ | ∃ w ∈ I, s ≤ w}) :
    IntervalIntegrable (extCoeffA sys I x i) volume u v := by
  have hcont := continuousOn_extCoeffA_downward hf1 hdelay hx hI_left i
  obtain ⟨wu, hwu, huw⟩ := hu
  obtain ⟨wv, hwv, hvw⟩ := hv
  have hsub : uIcc u v ⊆ {s : ℝ | ∃ w ∈ I, s ≤ w} := by
    intro s hs
    rcases le_total wu wv with h | h
    · exact ⟨wv, hwv, hs.2.trans (max_le (huw.trans h) hvw)⟩
    · exact ⟨wu, hwu, hs.2.trans (max_le huw (hvw.trans h))⟩
  exact (hcont.mono hsub).intervalIntegrable

/-- On a left-closed solution interval $I$ with $t_0 \in I$, `expRescaleFactor` is continuous on
the downward closure $\{s \in \mathbb{R} \mid \exists u \in I,\ s \le u\}$. -/
lemma continuousOn_expRescaleFactor_downward {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (hI_left : BddBelow I → sInf I ∈ I)
    (i : Fin (N + 1)) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ContinuousOn (expRescaleFactor sys I x t₀ i) {s : ℝ | ∃ u ∈ I, s ≤ u} := by
  let U : Set ℝ := {s : ℝ | ∃ u ∈ I, s ≤ u}
  let g : ℝ → ℝ := extCoeffA sys I x i
  have ht₀U : t₀ ∈ U := ⟨t₀, ht₀, le_rfl⟩
  have hg_cont : ContinuousOn g U := continuousOn_extCoeffA_downward hf1 hdelay hx hI_left i
  have hg_int : ∀ u ∈ U, ∀ v ∈ U, IntervalIntegrable g volume u v := fun u hu v hv ↦
    intervalIntegrable_extCoeffA_downward hf1 hdelay hx hI_left i hu hv
  have hint_cont : ContinuousOn (fun s ↦ ∫ u in t₀..s, g u) U := by
    intro s hs
    obtain ⟨w₀, hw₀, hsw₀⟩ := hs
    have hsm1U : s - 1 ∈ U := ⟨w₀, hw₀, by linarith⟩
    by_cases h_above : ∃ w ∈ I, s < w
    · obtain ⟨w, hw, hsw⟩ := h_above
      have hle : s - 1 ≤ w := by linarith
      have hsub : Icc (s - 1) w ⊆ U := fun v hv ↦ ⟨w, hw, hv.2⟩
      have h_int : IntegrableOn g (uIcc (s - 1) w) volume := by
        rw [uIcc_of_le hle]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
          (hg_int _ hsm1U _ ⟨w, hw, le_rfl⟩)
      have hprim := intervalIntegral.continuousOn_primitive_interval h_int
      rw [uIcc_of_le hle] at hprim
      have hmem : s ∈ Ioo (s - 1) w := ⟨by linarith, hsw⟩
      have hcont_at : ContinuousAt (fun v ↦ ∫ u in (s - 1)..v, g u) s :=
        (hprim s (Ioo_subset_Icc_self hmem)).continuousAt (Icc_mem_nhds hmem.1 hmem.2)
      have heq : (fun v ↦ ∫ u in t₀..v, g u) =ᶠ[𝓝 s]
          (fun v ↦ (∫ u in t₀..(s - 1), g u) + ∫ u in (s - 1)..v, g u) := by
        filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with v hv
        exact (integral_add_adjacent_intervals (hg_int _ ht₀U _ hsm1U)
          (hg_int _ hsm1U _ (hsub hv))).symm
      have hval : (∫ u in t₀..(s - 1), g u) + ∫ u in (s - 1)..s, g u = ∫ u in t₀..s, g u :=
        integral_add_adjacent_intervals (hg_int _ ht₀U _ hsm1U) (hg_int _ hsm1U _ ⟨w₀, hw₀, hsw₀⟩)
      have hcat : ContinuousAt (fun v ↦ ∫ u in t₀..v, g u) s := by
        rw [ContinuousAt, ← hval]
        exact (tendsto_const_nhds.add hcont_at).congr' heq.symm
      exact hcat.continuousWithinAt
    · push Not at h_above
      have hle : s - 1 ≤ s := by linarith
      have hsub : Icc (s - 1) s ⊆ U := fun v hv ↦ ⟨w₀, hw₀, hv.2.trans hsw₀⟩
      have h_int : IntegrableOn g (uIcc (s - 1) s) volume := by
        rw [uIcc_of_le hle]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
          (hg_int _ hsm1U _ ⟨w₀, hw₀, hsw₀⟩)
      have hprim := intervalIntegral.continuousOn_primitive_interval h_int
      rw [uIcc_of_le hle] at hprim
      have hmem_nhds : Icc (s - 1) s ∈ 𝓝[U] s := by
        refine Filter.mem_of_superset
          (inter_mem_nhdsWithin U (Ici_mem_nhds (by linarith : s - 1 < s))) ?_
        rintro v ⟨⟨w, hw, hvw⟩, hv1⟩
        exact ⟨hv1, hvw.trans (h_above w hw)⟩
      have hcont_w : ContinuousWithinAt (fun v ↦ ∫ u in (s - 1)..v, g u) U s :=
        (hprim s (right_mem_Icc.mpr hle)).mono_of_mem_nhdsWithin hmem_nhds
      have heq : (fun v ↦ ∫ u in t₀..v, g u) =ᶠ[𝓝[U] s]
          (fun v ↦ (∫ u in t₀..(s - 1), g u) + ∫ u in (s - 1)..v, g u) := by
        filter_upwards [hmem_nhds] with v hv
        exact (integral_add_adjacent_intervals (hg_int _ ht₀U _ hsm1U)
          (hg_int _ hsm1U _ (hsub hv))).symm
      have hval : (∫ u in t₀..(s - 1), g u) + ∫ u in (s - 1)..s, g u = ∫ u in t₀..s, g u :=
        integral_add_adjacent_intervals (hg_int _ ht₀U _ hsm1U) (hg_int _ hsm1U _ ⟨w₀, hw₀, hsw₀⟩)
      rw [ContinuousWithinAt, ← hval]
      exact (tendsto_const_nhds.add hcont_w).congr' heq.symm
  exact Real.continuous_exp.comp_continuousOn hint_cont.neg

/-- Fundamental theorem of calculus for a continuous function on $[a, b]$ ($a < b$) at every
point $s \in [a, b]$. -/
lemma integral_hasDerivWithinAt_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ v in a..u, f v) (f s) (Icc a b) s := by
  have hint : IntervalIntegrable f volume a s :=
    (hf.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hs)).intervalIntegrable
  rcases eq_or_lt_of_le hs.1 with hsa_eq | has
  · subst hsa_eq
    have hmem_ici : Icc a b ∈ 𝓝[Ici a] a := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin (Ici a) (Iic_mem_nhds hab)
    have hmem_ioi : Icc a b ∈ 𝓝[Ioi a] a :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi a) (Iic_mem_nhds hab))
        (fun x hx ↦ ⟨hx.1.le, hx.2⟩)
    have hsm : StronglyMeasurableAtFilter f (𝓝[Ioi a] a) volume :=
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc a).filter_mono
        (nhdsWithin_le_of_mem hmem_ioi)
    have hcont : ContinuousWithinAt f (Ioi a) a := (hf a hs).mono_of_mem_nhdsWithin hmem_ioi
    have h1 : HasDerivWithinAt (fun u ↦ ∫ v in a..u, f v) (f a) (Ici a) a :=
      integral_hasDerivWithinAt_right hint hsm hcont
    exact h1.mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hs.2 with hsb_eq | hsb
    · subst hsb_eq
      have hmem_iic : Icc a s ∈ 𝓝[Iic s] s := by
        rw [← Ici_inter_Iic, inter_comm]
        exact inter_mem_nhdsWithin (Iic s) (Ici_mem_nhds has)
      have hsm : StronglyMeasurableAtFilter f (𝓝[Iic s] s) volume :=
        (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
          (nhdsWithin_le_of_mem hmem_iic)
      have hcont : ContinuousWithinAt f (Iic s) s := (hf s hs).mono_of_mem_nhdsWithin hmem_iic
      have h1 : HasDerivWithinAt (fun u ↦ ∫ v in a..u, f v) (f s) (Iic s) s :=
        integral_hasDerivWithinAt_right hint hsm hcont
      exact h1.mono Icc_subset_Iic_self
    · have hnhds : Ioo a b ∈ 𝓝 s := Ioo_mem_nhds has hsb
      have hsm : StronglyMeasurableAtFilter f (𝓝 s) volume := by
        rw [← nhdsWithin_eq_nhds.mpr hnhds]
        exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo s
      have hderivAt : HasDerivAt (fun u ↦ ∫ v in a..u, f v) (f s) s :=
        integral_hasDerivAt_right hint hsm (hf.continuousAt (Icc_mem_nhds has hsb))
      exact hderivAt.hasDerivWithinAt

/-- Any point $t$ of an order-connected subset $I \subseteq \mathbb{R}$ with nonempty interior
lies in a closed subinterval $[a, b] \subseteq I$ with $a < b$ whose neighborhood filter within
$[a, b]$ agrees with $\mathcal{N}_I(t)$. -/
lemma exists_Icc_nhdsWithin_eq {I : Set ℝ} (hI_ord : I.OrdConnected)
    (hI_int : (interior I).Nonempty) {t : ℝ} (ht : t ∈ I) :
    ∃ a b : ℝ, a < b ∧ t ∈ Icc a b ∧ Icc a b ⊆ I ∧ 𝓝[I] t = 𝓝[Icc a b] t := by
  obtain ⟨c, hc_mem⟩ := hI_int
  have hc_int := hc_mem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hc_int
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hc_int
  have hball_Icc : Icc (c - δ / 2) (c + δ / 2) ⊆ I := by
    intro w hw
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  by_cases h_above : ∃ u ∈ I, t < u
  · obtain ⟨u, huI, htu⟩ := h_above
    by_cases h_below : ∃ l ∈ I, l < t
    · obtain ⟨l, hlI, hlt⟩ := h_below
      have hsub : Icc l u ⊆ I := by
        have := hI_ord.uIcc_subset hlI huI
        rwa [uIcc_of_le (hlt.trans htu).le] at this
      have hnhds : Icc l u ∈ 𝓝 t := Icc_mem_nhds hlt htu
      refine ⟨l, u, hlt.trans htu, ⟨hlt.le, htu.le⟩, hsub, ?_⟩
      rw [nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset hnhds hsub),
        nhdsWithin_eq_nhds.mpr hnhds]
    · push Not at h_below
      have htc : t < c := by
        by_contra hge; push Not at hge
        have : c - δ / 2 < t := by linarith
        linarith [h_below (c - δ / 2) (hball_Icc ⟨le_rfl, by linarith⟩)]
      have hsub : Icc t c ⊆ I := by
        have := hI_ord.uIcc_subset ht (interior_subset hc_mem)
        rwa [uIcc_of_le htc.le] at this
      have hinter_eq : Iio c ∩ I = Iio c ∩ Icc t c := by
        ext w
        simp only [mem_inter_iff, mem_Icc, mem_Iio]
        exact ⟨fun ⟨hwc, hwI⟩ ↦ ⟨hwc, ⟨h_below w hwI, hwc.le⟩⟩,
          fun ⟨hwc, hw_tc⟩ ↦ ⟨hwc, hsub hw_tc⟩⟩
      refine ⟨t, c, htc, left_mem_Icc.mpr htc.le, hsub, ?_⟩
      rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds htc)), hinter_eq,
        nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds htc))]
  · push Not at h_above
    have hct : c < t := by
      by_contra hle; push Not at hle
      have : t < c + δ / 2 := by linarith
      linarith [h_above (c + δ / 2) (hball_Icc ⟨by linarith, le_rfl⟩)]
    have hsub : Icc c t ⊆ I := by
      have := hI_ord.uIcc_subset (interior_subset hc_mem) ht
      rwa [uIcc_of_le hct.le] at this
    have hinter_eq : Ioi c ∩ I = Ioi c ∩ Icc c t := by
      ext w
      simp only [mem_inter_iff, mem_Icc, mem_Ioi]
      exact ⟨fun ⟨hcw, hwI⟩ ↦ ⟨hcw, ⟨hcw.le, h_above w hwI⟩⟩,
        fun ⟨hcw, hw_ct⟩ ↦ ⟨hcw, hsub hw_ct⟩⟩
    refine ⟨c, t, hct, right_mem_Icc.mpr hct.le, hsub, ?_⟩
    rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hct)), hinter_eq,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hct))]

/-- `UniqueDiffOn` for an order-connected subset of $\mathbb{R}$ with nonempty interior. -/
lemma uniqueDiffOn_of_ordConnected {I : Set ℝ} (hI_ord : I.OrdConnected)
    (hI_int : (interior I).Nonempty) :
    UniqueDiffOn ℝ I := by
  intro t ht
  obtain ⟨a, b, hab, ht_ab, hsub, _⟩ := exists_Icc_nhdsWithin_eq hI_ord hI_int ht
  exact ((uniqueDiffOn_Icc hab) t ht_ab).mono hsub

/-- Derivative of `expRescaleFactor` within $I$ at $t \in I$ when $t_0 \in I$. -/
lemma hasDerivWithinAt_expRescaleFactor {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (i : Fin (N + 1))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (expRescaleFactor sys I x t₀ i)
      (-coeffA sys x i t * expRescaleFactor sys I x t₀ i t) I t := by
  have hcontA := continuousOn_coeffA hf1 hdelay hx i
  obtain ⟨a, b, hab, ht_ab, hsub_ab, hnhds_eq⟩ :=
    exists_Icc_nhdsWithin_eq hx.interval_ordConnected hx.interval_nonempty_interior ht
  have hsub_int : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, extCoeffA sys I x i s)
      (coeffA sys x i t) I t := by
    have hftc := integral_hasDerivWithinAt_Icc hab (hcontA.mono hsub_ab) ht_ab
    have hftc_I : HasDerivWithinAt (fun u ↦ ∫ s in a..u, coeffA sys x i s)
        (coeffA sys x i t) I t := by
      dsimp only [HasDerivWithinAt, HasFDerivWithinAt] at hftc ⊢
      rwa [hnhds_eq]
    have hint_t₀a : IntervalIntegrable (extCoeffA sys I x i) volume t₀ a :=
      intervalIntegrable_extCoeffA_of_mem hf1 hdelay hx i ht₀
        (hsub_ab (left_mem_Icc.mpr hab.le))
    have hcongr : ∀ u ∈ Icc a b, ∫ s in t₀..u, extCoeffA sys I x i s =
        (∫ s in t₀..a, extCoeffA sys I x i s) + ∫ s in a..u, coeffA sys x i s := by
      intro u hu
      have hint_au : IntervalIntegrable (extCoeffA sys I x i) volume a u :=
        intervalIntegrable_extCoeffA_of_mem hf1 hdelay hx i
          (hsub_ab (left_mem_Icc.mpr hab.le)) (hsub_ab hu)
      rw [← integral_add_adjacent_intervals hint_t₀a hint_au]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_ab : s ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hu hs
      exact extCoeffA_eq_coeffA_of_mem sys x i (hsub_ab hs_ab)
    have hev : (fun u ↦ ∫ s in t₀..u, extCoeffA sys I x i s) =ᶠ[𝓝[I] t]
        (fun u ↦ (∫ s in t₀..a, extCoeffA sys I x i s) +
          ∫ s in a..u, coeffA sys x i s) := by
      rw [hnhds_eq]
      exact Filter.eventually_of_mem self_mem_nhdsWithin hcongr
    exact (hftc_I.const_add _).congr_of_eventuallyEq hev (hcongr t ht_ab)
  have hneg : HasDerivWithinAt (fun u ↦ -∫ s in t₀..u, extCoeffA sys I x i s)
      (-coeffA sys x i t) I t := hsub_int.neg
  have hexp := (Real.hasDerivAt_exp _).comp_hasDerivWithinAt t hneg
  exact hexp.congr_deriv (by dsimp only [expRescaleFactor]; ring)

/-- Algebraic coupling identity relating `expRescaleFactor * (coeffB * x^{i+1})` to
`rescaledCoeffC * y^{i+1}`. -/
lemma rescaled_rhs_eq {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (i : Fin (N + 1)) (t : ℝ) :
    expRescaleFactor sys I x t₀ i t * (coeffB sys x i t * nextCoord N sys.η x i.val t) =
      rescaledCoeffC sys I x t₀ i t * nextCoord N sys.η (rescaledSol sys I x t₀) i.val t := by
  rw [nextCoord_def, nextCoord_def]
  dsimp only [rescaledCoeffC, expRescaleFactor, rescaledSol]
  split_ifs with hi
  · simp only [coord_of_le _ (Nat.succ_le_of_lt hi)]
    have hexp : Real.exp ((∫ s in t₀..t,
        extCoeffA sys I x ⟨i.val + 1, by omega⟩ s) -
        (∫ s in t₀..t, extCoeffA sys I x i s)) *
        Real.exp (-∫ s in t₀..t,
          extCoeffA sys I x ⟨i.val + 1, by omega⟩ s) =
        Real.exp (-∫ s in t₀..t, extCoeffA sys I x i s) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc Real.exp (-∫ s in t₀..t, extCoeffA sys I x i s) *
          (coeffB sys x i t * x ⟨i.val + 1, by omega⟩ t)
        = coeffB sys x i t * Real.exp (-∫ s in t₀..t, extCoeffA sys I x i s) *
            x ⟨i.val + 1, by omega⟩ t := by ring
      _ = coeffB sys x i t *
            (Real.exp ((∫ s in t₀..t,
              extCoeffA sys I x ⟨i.val + 1, by omega⟩ s) -
              (∫ s in t₀..t, extCoeffA sys I x i s)) *
            Real.exp (-∫ s in t₀..t,
              extCoeffA sys I x ⟨i.val + 1, by omega⟩ s)) *
            x ⟨i.val + 1, by omega⟩ t := by rw [hexp]
      _ = coeffB sys x i t *
            Real.exp ((∫ s in t₀..t,
              extCoeffA sys I x ⟨i.val + 1, by omega⟩ s) -
              (∫ s in t₀..t, extCoeffA sys I x i s)) *
            (Real.exp (-∫ s in t₀..t,
              extCoeffA sys I x ⟨i.val + 1, by omega⟩ s) *
              x ⟨i.val + 1, by omega⟩ t) := by ring
  · simp only [coord_of_le _ (Nat.zero_le N)]
    have hexp : Real.exp ((∫ s in t₀..sys.η t, extCoeffA sys I x 0 s) -
        (∫ s in t₀..t, extCoeffA sys I x i s)) *
        Real.exp (-∫ s in t₀..sys.η t, extCoeffA sys I x 0 s) =
        Real.exp (-∫ s in t₀..t, extCoeffA sys I x i s) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc Real.exp (-∫ s in t₀..t, extCoeffA sys I x i s) *
          (coeffB sys x i t * x 0 (sys.η t))
        = coeffB sys x i t * Real.exp (-∫ s in t₀..t, extCoeffA sys I x i s) *
            x 0 (sys.η t) := by ring
      _ = coeffB sys x i t *
            (Real.exp ((∫ s in t₀..sys.η t, extCoeffA sys I x 0 s) -
              (∫ s in t₀..t, extCoeffA sys I x i s)) *
            Real.exp (-∫ s in t₀..sys.η t, extCoeffA sys I x 0 s)) *
            x 0 (sys.η t) := by rw [hexp]
      _ = coeffB sys x i t *
            Real.exp ((∫ s in t₀..sys.η t, extCoeffA sys I x 0 s) -
              (∫ s in t₀..t, extCoeffA sys I x i s)) *
            (Real.exp (-∫ s in t₀..sys.η t, extCoeffA sys I x 0 s) *
              x 0 (sys.η t)) := by ring

/-- Lemma 2.2(i) ( `\ref{y-is-sol}`): on any left-closed solution interval $I$
(covering $[t_0, \omega)$ for $\omega \in (t_0, \infty]$, $[a, b]$, $(-\infty, b]$, and
$\mathbb{R}$) with $t_0 \in I$, the rescaled trajectory $y$ solves `\eqref{eq:y}` on $I$. -/
theorem linearReduction_isSolOn {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    (hI_left : BddBelow I → sInf I ∈ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    IsSolOn (linearizedCyclicDDE sys I x t₀) I (rescaledSol sys I x t₀) := by
  have hcont_exp0 : ContinuousOn (expRescaleFactor sys I x t₀ 0)
      {s : ℝ | ∃ t ∈ I, s ∈ Icc (t - sys.r) t} :=
    (continuousOn_expRescaleFactor_downward hf1 hdelay hx hI_left 0 ht₀).mono
      fun _ ⟨t, ht, hs⟩ ↦ ⟨t, ht, hs.2⟩
  have hI_udiff : UniqueDiffOn ℝ I :=
    uniqueDiffOn_of_ordConnected hx.interval_ordConnected hx.interval_nonempty_interior
  refine ⟨hx.interval_ordConnected, hx.interval_nonempty_interior, ?_, ?_, ?_⟩
  · have hcongr : EqOn (coord N (rescaledSol sys I x t₀) 0)
        (fun s ↦ expRescaleFactor sys I x t₀ 0 s * coord N x 0 s)
        {s : ℝ | ∃ t ∈ I, s ∈ Icc (t - sys.r) t} := by
      intro s _
      simp [coord_of_le, rescaledSol]
    exact (hcont_exp0.mul hx.continuousOn_coord0).congr hcongr
  · intro i
    rw [contDiffOn_one_iff_derivWithin hI_udiff]
    have hd_all : ∀ t ∈ I, HasDerivWithinAt (rescaledSol sys I x t₀ i)
        (expRescaleFactor sys I x t₀ i t *
          (coeffB sys x i t * nextCoord N sys.η x i.val t)) I t := by
      intro t ht
      have hd_exp := hasDerivWithinAt_expRescaleFactor hf1 hdelay hx i ht₀ ht
      have hd_x := sol_linearized_hasDerivWithinAt hf1 hf2 hx i ht
      have hfn : rescaledSol sys I x t₀ i = fun u ↦ expRescaleFactor sys I x t₀ i u * x i u := rfl
      rw [hfn]
      convert hd_exp.mul hd_x using 1
      ring
    refine ⟨fun t ht ↦ (hd_all t ht).differentiableWithinAt, ?_⟩
    have hcongr : EqOn (derivWithin (rescaledSol sys I x t₀ i) I)
        (fun t ↦ expRescaleFactor sys I x t₀ i t *
          (coeffB sys x i t * nextCoord N sys.η x i.val t)) I :=
      fun t ht ↦ (hd_all t ht).derivWithin (hI_udiff t ht)
    have hcont_exp_i : ContinuousOn (expRescaleFactor sys I x t₀ i) I :=
      fun t ht ↦
        (hasDerivWithinAt_expRescaleFactor hf1 hdelay hx i ht₀ ht).continuousWithinAt
    have hcont_B := continuousOn_coeffB hf1 hdelay hx i
    have hcont_v := continuousOn_nextCoord hx hdelay i.val
    exact (hcont_exp_i.mul (hcont_B.mul hcont_v)).congr hcongr
  · intro i t ht
    have hd_exp := hasDerivWithinAt_expRescaleFactor hf1 hdelay hx i ht₀ ht
    have hd_x := sol_linearized_hasDerivWithinAt hf1 hf2 hx i ht
    have hfn : rescaledSol sys I x t₀ i = fun u ↦ expRescaleFactor sys I x t₀ i u * x i u := rfl
    have hprod : HasDerivWithinAt (rescaledSol sys I x t₀ i)
        (expRescaleFactor sys I x t₀ i t *
          (coeffB sys x i t * nextCoord N sys.η x i.val t)) I t := by
      rw [hfn]
      convert hd_exp.mul hd_x using 1
      ring
    rwa [rescaled_rhs_eq] at hprod

/-- Lemma 2.2(ii) ( `\ref{sgnx=sgny}`): $x_t(s)$ and $y_t(s)$ are related by a
strictly positive factor for all $t \in I$ and $s \in \mathbb{K}$, so they have identical signs
and zero sets. -/
theorem linearReduction_segment_eq_factor_mul {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    (hI_left : BddBelow I → sInf I ∈ I) (hf1 : sys.IsContinuousC1) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {t : ℝ} (ht : t ∈ I) {s : ℝ} (hs : s ∈ KSet sys.r N) :
    ∃ c > 0, extendByZero sys.r N (segment sys.r N (rescaledSol sys I x t₀) t) s =
      c * extendByZero sys.r N (segment sys.r N x t) s := by
  have hy_cont : ContinuousOn (coord N (rescaledSol sys I x t₀) 0) (Icc (t - sys.r) t) := by
    have hcont_exp0 : ContinuousOn (expRescaleFactor sys I x t₀ 0) (Icc (t - sys.r) t) :=
      (continuousOn_expRescaleFactor_downward hf1 hdelay hx hI_left 0 ht₀).mono
        fun _ hw ↦ ⟨t, ht, hw.2⟩
    have hcongr : EqOn (coord N (rescaledSol sys I x t₀) 0)
        (fun w ↦ expRescaleFactor sys I x t₀ 0 w * coord N x 0 w) (Icc (t - sys.r) t) := by
      intro w _; simp [coord_of_le, rescaledSol]
    exact (hcont_exp0.mul (hx.continuousOn_Icc ht)).congr hcongr
  rcases hs with hsIcc | ⟨k, hk, rfl⟩
  · refine ⟨expRescaleFactor sys I x t₀ 0 (t + s), expRescaleFactor_pos _ _ _ _ _ _, ?_⟩
    rw [segment_apply_Icc hdelay.1 N hy_cont hsIcc,
      segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hsIcc]
    simp [coord_of_le, rescaledSol]
  · refine ⟨expRescaleFactor sys I x t₀ ⟨k, Nat.lt_succ_of_le hk.2⟩ t,
      expRescaleFactor_pos _ _ _ _ _ _, ?_⟩
    rw [segment_apply_nat hdelay.1 N hy_cont hk,
      segment_apply_nat hdelay.1 N (hx.continuousOn_Icc ht) hk]
    simp [coord_of_le, rescaledSol, hk.2]

/-- Lemma 2.2(iv) ( `\ref{Vx-equal-Vy}`): $\mathrm{sc}(x_t, -\tau(t)) =
\mathrm{sc}(y_t, -\tau(t))$ and $V(x_t, -\tau(t)) = V(y_t, -\tau(t))$ for all $t \in I$. -/
theorem linearReduction_signChanges_and_lyapunovV_eq {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (hI_left : BddBelow I → sInf I ∈ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {t : ℝ} (ht : t ∈ I) :
    signChangesAt sys.r N (segment sys.r N x t) (-sys.delay t) =
      signChangesAt sys.r N (segment sys.r N (rescaledSol sys I x t₀) t) (-sys.delay t) ∧
    lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) =
      lyapunovVAt sys.δ sys.r N (segment sys.r N (rescaledSol sys I x t₀) t) (-sys.delay t) := by
  have hd := hdelay.2.2.2 t
  have hsub : truncKSet (-sys.delay t) N ⊆ KSet sys.r N := by
    intro s hs
    rcases hs with hsIcc | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨by linarith [hd.2, hsIcc.1], hsIcc.2⟩
    · exact Or.inr ⟨k, hk, rfl⟩
  have hsc : signChangesAt sys.r N (segment sys.r N x t) (-sys.delay t) =
      signChangesAt sys.r N (segment sys.r N (rescaledSol sys I x t₀) t) (-sys.delay t) := by
    refine signChanges_congr_sign fun s hs s' hs' ↦ ?_
    obtain ⟨c₁, hc₁, heq₁⟩ :=
      linearReduction_segment_eq_factor_mul hdelay hx hI_left hf1 ht₀ ht (hsub hs)
    obtain ⟨c₂, hc₂, heq₂⟩ :=
      linearReduction_segment_eq_factor_mul hdelay hx hI_left hf1 ht₀ ht (hsub hs')
    rw [heq₁, heq₂]
    have hprod_eq : c₁ * extendByZero sys.r N (segment sys.r N x t) s *
        (c₂ * extendByZero sys.r N (segment sys.r N x t) s') =
        (c₁ * c₂) * (extendByZero sys.r N (segment sys.r N x t) s *
          extendByZero sys.r N (segment sys.r N x t) s') := by ring
    rw [hprod_eq]
    exact ⟨fun h ↦ mul_neg_of_pos_of_neg (mul_pos hc₁ hc₂) h,
      fun h ↦ ((mul_neg_iff.mp h).resolve_right
        (fun hc ↦ not_lt_of_gt (mul_pos hc₁ hc₂) hc.1)).2⟩
  refine ⟨hsc, ?_⟩
  rw [signChangesAt_def, signChangesAt_def] at hsc
  rw [lyapunovVAt_def, lyapunovVAt_def, lyapunovV_def, lyapunovV_def, hsc]

/-- Internal forward zero-invariance step on a left-closed interval. -/
private lemma linearReduction_zero_invariant_of_leftClosed {N : ℕ} {sys : CyclicDDE N}
    {I : Set ℝ} {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x) (hI_left : BddBelow I → sInf I ∈ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hx₀ : segment sys.r N x t₀ = 0)
    {t : ℝ} (ht : t ∈ I) (ht₀t : t₀ ≤ t) :
    segment sys.r N x t = 0 := by
  let y := rescaledSol sys I x t₀
  have hy_sol : IsSolOn (linearizedCyclicDDE sys I x t₀) I y :=
    linearReduction_isSolOn hf1 hf2 hdelay hx hI_left ht₀
  -- Step 1: y_{t₀} = 0 on [-r, 0] and {1, ..., N}:
  have hy₀_Icc : ∀ s ∈ Icc (t₀ - sys.r) t₀, coord N y 0 s = 0 := by
    intro s hs
    have hsK : s - t₀ ∈ Icc (-sys.r) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨c, _, heq⟩ :=
      linearReduction_segment_eq_factor_mul hdelay hx hI_left hf1 ht₀ ht₀ (Or.inl hsK)
    have hzero : extendByZero sys.r N (segment sys.r N x t₀) (s - t₀) = 0 := by
      simp [hx₀]
    rw [hzero, mul_zero] at heq
    rw [segment_apply_Icc hdelay.1 N (hy_sol.continuousOn_Icc ht₀) hsK] at heq
    simpa [coord_of_le, sub_add_cancel] using heq
  have hy₀_coord : ∀ i : Fin (N + 1), y i t₀ = 0 := by
    intro i
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      have := hy₀_Icc t₀ ⟨by linarith [hdelay.1], le_rfl⟩
      simpa [coord_of_le] using this
    · have hk : i.val ∈ Icc 1 N := ⟨hipos, Nat.le_of_lt_succ i.isLt⟩
      obtain ⟨c, _, heq⟩ :=
        linearReduction_segment_eq_factor_mul hdelay hx hI_left hf1 ht₀ ht₀
          (Or.inr ⟨i.val, hk, rfl⟩)
      have hzero : extendByZero sys.r N (segment sys.r N x t₀) (i.val : ℝ) = 0 := by
        simp [hx₀]
      rw [hzero, mul_zero] at heq
      have hseg_val := segment_apply_nat hdelay.1 N (hy_sol.continuousOn_Icc ht₀) hk
      rw [hseg_val] at heq
      simpa [coord_of_le, hk.2] using heq
  -- Helper: to show segment sys.r N x t = 0, it suffices to show y^0 = 0 on [t - r, t]
  -- and y^i(t) = 0 for all i
  have hseg_of_y : ∀ t ∈ I, (∀ s ∈ Icc (t - sys.r) t, coord N y 0 s = 0) →
      (∀ i : Fin (N + 1), y i t = 0) → segment sys.r N x t = 0 := by
    intro t ht hy0_t hyi_t
    ext ⟨s, hsK⟩
    simp only [ContinuousMap.zero_apply]
    have hzero_ext : extendByZero sys.r N (segment sys.r N x t) s = 0 := by
      obtain ⟨c, hc, heq⟩ :=
        linearReduction_segment_eq_factor_mul hdelay hx hI_left hf1 ht₀ ht hsK
      have hy_val : extendByZero sys.r N (segment sys.r N y t) s = 0 := by
        rcases hsK with hsIcc | ⟨k, hk, rfl⟩
        · rw [segment_apply_Icc hdelay.1 N (hy_sol.continuousOn_Icc ht) hsIcc]
          exact hy0_t (t + s) ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
        · rw [segment_apply_nat hdelay.1 N (hy_sol.continuousOn_Icc ht) hk]
          have hle : k ≤ N := hk.2
          simp only [coord_of_le _ hle]
          exact hyi_t ⟨k, Nat.lt_succ_of_le hle⟩
      rw [hy_val] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left (ne_of_gt hc)
    rwa [extendByZero_of_mem _ hsK] at hzero_ext
  -- Step 2: Forward propagation (t₀ ≤ t, t ∈ I):
  have hsub_t₀t : Icc t₀ t ⊆ I := by
    have := hx.interval_ordConnected.uIcc_subset ht₀ ht
    rwa [uIcc_of_le ht₀t] at this
  obtain ⟨w_min, hw_min, hw_isMin⟩ := isCompact_Icc.exists_isMinOn
    ⟨t₀, left_mem_Icc.mpr ht₀t⟩ (continuous_id.sub hdelay.2.1).continuousOn
  set τmin := sys.delay w_min
  have hτmin_pos : 0 < τmin := (hdelay.2.2.2 w_min).1
  have hτmin_le : ∀ u ∈ Icc t₀ t, τmin ≤ sys.delay u :=
    fun u hu ↦ hw_isMin hu
  have hstep : ∀ m : ℕ, ∀ s ∈ Icc t₀ t, s ≤ t₀ + (m : ℝ) * τmin →
      (∀ w ∈ Icc (t₀ - sys.r) s, coord N y 0 w = 0) ∧ (∀ i : Fin (N + 1), y i s = 0) := by
    intro m
    induction m with
    | zero =>
      intro s hs hle
      simp only [Nat.cast_zero, zero_mul, add_zero] at hle
      have hst₀ : s = t₀ := le_antisymm hle hs.1
      subst hst₀
      exact ⟨hy₀_Icc, hy₀_coord⟩
    | succ m ih =>
      intro s hs hle
      set a := min t (t₀ + (m : ℝ) * τmin)
      have ha_mem : a ∈ Icc t₀ t :=
        ⟨le_min ht₀t (by nlinarith [Nat.cast_nonneg (α := ℝ) m]), min_le_left _ _⟩
      have ha_le_m : a ≤ t₀ + (m : ℝ) * τmin := min_le_right _ _
      obtain ⟨iha_0, iha_i⟩ := ih a ha_mem ha_le_m
      rcases le_or_gt s a with hsa | has
      · exact ih s hs (hsa.trans ha_le_m)
      · have ha_eq : a = t₀ + (m : ℝ) * τmin := by
          have : t₀ + (m : ℝ) * τmin < t := by
            by_contra hge; push Not at hge
            have : a = t := min_eq_left hge
            linarith [hs.2]
          exact min_eq_right this.le
        have hsub_as : Icc a s ⊆ Icc t₀ t := Icc_subset_Icc ha_mem.1 hs.2
        have hyN_zero : ∀ u ∈ Icc a s, y (Fin.last N) u = 0 := by
          have hd0 : ∀ u ∈ Icc a s, HasDerivWithinAt (y (Fin.last N)) 0 (Icc a s) u := by
            intro u hu
            have huI : u ∈ I := hsub_t₀t (hsub_as hu)
            have hd := (hy_sol.hasDerivWithinAt (Fin.last N) u huI).mono (hsub_as.trans hsub_t₀t)
            dsimp only [linearizedCyclicDDE] at hd
            have hηu_mem : sys.η u ∈ Icc (t₀ - sys.r) a := by
              have hdu := hdelay.2.2.2 u
              have hτu := hτmin_le u (hsub_as hu)
              rw [CyclicDDE.delay_def] at hdu hτu
              refine ⟨by linarith [(hsub_as hu).1, hdu.2], ?_⟩
              have : u ≤ t₀ + ((m + 1 : ℕ) : ℝ) * τmin := hu.2.trans hle
              push_cast at this
              linarith [hu.2]
            simp only [Fin.val_last, nextCoord_last, iha_0 (sys.η u) hηu_mem, mul_zero] at hd
            exact hd
          intro u hu
          have hconst := (convex_Icc a s).is_const_of_fderivWithin_eq_zero
            (fun w hw ↦ (hd0 w hw).differentiableWithinAt)
            (fun w hw ↦ by
              ext
              rw [HasFDerivWithinAt.fderivWithin (hd0 w hw) ((uniqueDiffOn_Icc has) w hw)]
              simp)
            (left_mem_Icc.mpr has.le) hu
          exact hconst.symm.trans (iha_i (Fin.last N))
        have hy_down : ∀ d : ℕ, d ≤ N → ∀ u ∈ Icc a s, y ⟨N - d, by omega⟩ u = 0 := by
          intro d
          induction d with
          | zero =>
            intro _ u hu
            simpa [Fin.last] using hyN_zero u hu
          | succ d ihd =>
            intro hdN u hu
            have hd0 : ∀ w ∈ Icc a s,
                HasDerivWithinAt (y ⟨N - (d + 1), by omega⟩) 0 (Icc a s) w := by
              intro w hw
              have hwI : w ∈ I := hsub_t₀t (hsub_as hw)
              have hd := (hy_sol.hasDerivWithinAt ⟨N - (d + 1), by omega⟩ w hwI).mono
                (hsub_as.trans hsub_t₀t)
              dsimp only [linearizedCyclicDDE] at hd
              have hltN : N - (d + 1) < N := by omega
              rw [nextCoord_of_lt _ _ hltN, coord_of_le _ (by omega)] at hd
              have hidx : (⟨N - (d + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨N - d, by omega⟩ := by
                ext; dsimp; omega
              rw [hidx, ihd (by omega) w hw, mul_zero] at hd
              exact hd
            have hconst := (convex_Icc a s).is_const_of_fderivWithin_eq_zero
              (fun w hw ↦ (hd0 w hw).differentiableWithinAt)
              (fun w hw ↦ by
                ext
                rw [HasFDerivWithinAt.fderivWithin (hd0 w hw) ((uniqueDiffOn_Icc has) w hw)]
                simp)
              (left_mem_Icc.mpr has.le) hu
            exact hconst.symm.trans (iha_i ⟨N - (d + 1), by omega⟩)
        have hy0_as : ∀ u ∈ Icc a s, y 0 u = 0 := by
          intro u hu
          simpa using hy_down N le_rfl u hu
        refine ⟨fun w hw ↦ ?_, fun i ↦ ?_⟩
        · simp only [coord_of_le _ (Nat.zero_le N)]
          rcases le_or_gt w a with hwa | haw
          · simpa [coord_of_le] using iha_0 w ⟨hw.1, hwa⟩
          · exact hy0_as w ⟨haw.le, hw.2⟩
        · have hidx : i = ⟨N - (N - i.val), by omega⟩ := by ext; dsimp; omega
          rw [hidx]
          exact hy_down (N - i.val) (Nat.sub_le N i.val) s (right_mem_Icc.mpr has.le)
  obtain ⟨m, hm⟩ := exists_nat_gt ((t - t₀) / τmin)
  have htm : t ≤ t₀ + (m : ℝ) * τmin := by
    rw [div_lt_iff₀ hτmin_pos] at hm; linarith
  obtain ⟨h0, hi⟩ := hstep m t ⟨ht₀t, le_rfl⟩ htm
  exact hseg_of_y t ht (fun w hw ↦ h0 w ⟨by linarith [ht₀t, hw.1], hw.2⟩) hi

/-- Lemma 2.2(iii) ( `\ref{0-is-invariant}`): forward invariance of the zero
state — if $x_{t_0} = 0$ for some $t_0 \in I$, then $x_t = 0$ for all $t \in I$ with $t_0 \le t$
(for arbitrary solution intervals $I$). -/
theorem linearReduction_zero_invariant {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hx₀ : segment sys.r N x t₀ = 0)
    {t : ℝ} (ht : t ∈ I) (ht₀t : t₀ ≤ t) :
    segment sys.r N x t = 0 := by
  rcases eq_or_lt_of_le ht₀t with rfl | hlt
  · exact hx₀
  · have hsub : Icc t₀ t ⊆ I := by
      have := hx.interval_ordConnected.uIcc_subset ht₀ ht
      rwa [uIcc_of_le hlt.le] at this
    have hxJ : IsSolOn sys (Icc t₀ t) x :=
      ⟨ordConnected_Icc, ⟨(t₀ + t) / 2, by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩⟩,
        hx.continuousOn_coord0.mono fun _ ⟨u, hu, hwu⟩ ↦ ⟨u, hsub hu, hwu⟩,
        fun i ↦ (hx.contDiffOn_coord i).mono hsub,
        fun i u hu ↦ (hx.hasDerivWithinAt i u (hsub hu)).mono hsub⟩
    exact linearReduction_zero_invariant_of_leftClosed hf1 hf2 hdelay hxJ
      (leftClosed_Icc hlt.le) (left_mem_Icc.mpr hlt.le) hx₀ (right_mem_Icc.mpr hlt.le) hlt.le

/-- Lemma 2.2(v) ( `\ref{x-and-y-in-R}`): on any left-closed solution interval $I$
with $t_0, t \in I$, if $y_t \in \mathcal{R}_{-\tau(t)}$, then $x_t \in \mathcal{R}_{-\tau(t)}$. -/
theorem linearReduction_mem_regularSet {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hdelay : sys.IsValidDelay)
    (hx : IsSolOn sys I x) (hI_left : BddBelow I → sInf I ∈ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {t : ℝ} (ht : t ∈ I)
    (hy_reg : segment sys.r N (rescaledSol sys I x t₀) t ∈
      RegularSet sys.δ sys.r N (-sys.delay t)) :
    segment sys.r N x t ∈ RegularSet sys.δ sys.r N (-sys.delay t) := by
  let y := rescaledSol sys I x t₀
  have hcontA0_down := continuousOn_extCoeffA_downward hf1 hdelay hx hI_left 0
  have hcont_exp0 : ContinuousOn (expRescaleFactor sys I x t₀ 0) (Icc (t - sys.r) t) :=
    (continuousOn_expRescaleFactor_downward hf1 hdelay hx hI_left 0 ht₀).mono
      fun _ hw ↦ ⟨t, ht, hw.2⟩
  have hy_cont0 : ContinuousOn (coord N y 0) (Icc (t - sys.r) t) := by
    have hcongr : EqOn (coord N y 0)
        (fun w ↦ expRescaleFactor sys I x t₀ 0 w * coord N x 0 w) (Icc (t - sys.r) t) := by
      intro w _; simp [y, coord_of_le, rescaledSol]
    exact (hcont_exp0.mul (hx.continuousOn_Icc ht)).congr hcongr
  -- Positive inverse factor E_pos(s) = exp(+∫_{t₀}^{t+s} extCoeffA^0) on [-r, 0]:
  let E_pos : ℝ → ℝ := fun s ↦ Real.exp (∫ u in t₀..(t + s), extCoeffA sys I x 0 u)
  have hE_pos_gt : ∀ s : ℝ, 0 < E_pos s := fun _ ↦ Real.exp_pos _
  have hE_cancel : ∀ s : ℝ, expRescaleFactor sys I x t₀ 0 (t + s) * E_pos s = 1 := by
    intro s
    dsimp only [expRescaleFactor, E_pos]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hE_c1 : ContDiffOn ℝ 1 E_pos (Icc (-sys.r) 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (by linarith [hdelay.1]))]
    have hcont_shift : ContinuousOn (fun w ↦ extCoeffA sys I x 0 (t + w)) (Icc (-sys.r) 0) :=
      hcontA0_down.comp (continuous_const.add continuous_id).continuousOn
        (fun w hw ↦ ⟨t, ht, by linarith [hw.2]⟩)
    have hd_all : ∀ s ∈ Icc (-sys.r) 0,
        HasDerivWithinAt E_pos (extCoeffA sys I x 0 (t + s) * E_pos s) (Icc (-sys.r) 0) s := by
      intro s hs
      have hd_int : HasDerivWithinAt
          (fun w ↦ ∫ u in t₀..(t + w), extCoeffA sys I x 0 u)
          (extCoeffA sys I x 0 (t + s)) (Icc (-sys.r) 0) s := by
        have hftc := integral_hasDerivWithinAt_Icc (by linarith [hdelay.1] : -sys.r < 0)
          hcont_shift hs
        have hbase : IntervalIntegrable (extCoeffA sys I x 0) volume t₀ (t - sys.r) :=
          intervalIntegrable_extCoeffA_downward hf1 hdelay hx hI_left 0
            ⟨t₀, ht₀, le_rfl⟩ ⟨t, ht, by linarith [hdelay.1]⟩
        have hcongr_int : ∀ w ∈ Icc (-sys.r) 0,
            ∫ u in t₀..(t + w), extCoeffA sys I x 0 u =
              (∫ u in t₀..(t - sys.r), extCoeffA sys I x 0 u) +
                ∫ v in (-sys.r)..w, extCoeffA sys I x 0 (t + v) := by
          intro w hw
          have hshift_eq : ∫ v in (-sys.r)..w, extCoeffA sys I x 0 (t + v) =
              ∫ u in (t - sys.r)..(t + w), extCoeffA sys I x 0 u := by
            simp [sub_eq_add_neg]
          rw [hshift_eq, integral_add_adjacent_intervals hbase
            (intervalIntegrable_extCoeffA_downward hf1 hdelay hx hI_left 0
              ⟨t, ht, by linarith [hdelay.1]⟩ ⟨t, ht, by linarith [hw.2]⟩)]
        exact (hftc.const_add _).congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin hcongr_int) (hcongr_int s hs)
      have hexp := (Real.hasDerivAt_exp _).comp_hasDerivWithinAt s hd_int
      exact hexp.congr_deriv (by dsimp only [E_pos]; ring)
    refine ⟨fun s hs ↦ (hd_all s hs).differentiableWithinAt, ?_⟩
    have hcongr : EqOn (derivWithin E_pos (Icc (-sys.r) 0))
        (fun s ↦ extCoeffA sys I x 0 (t + s) * E_pos s) (Icc (-sys.r) 0) :=
      fun s hs ↦ (hd_all s hs).derivWithin ((uniqueDiffOn_Icc (by linarith [hdelay.1])) s hs)
    have hcontE : ContinuousOn E_pos (Icc (-sys.r) 0) :=
      fun s hs ↦ (hd_all s hs).continuousWithinAt
    exact (hcont_shift.mul hcontE).congr hcongr
  have hy_c1 : IsC1Segment sys.r N (segment sys.r N y t) := hy_reg.1.1.1.1.1
  have hx_eq_E : ∀ s ∈ Icc (-sys.r) 0,
      extendByZero sys.r N (segment sys.r N x t) s =
        E_pos s * extendByZero sys.r N (segment sys.r N y t) s := by
    intro s hs
    rw [segment_apply_Icc hdelay.1 N hy_cont0 hs,
      segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hs]
    rw [coord_of_le _ (Nat.zero_le N), coord_of_le _ (Nat.zero_le N)]
    dsimp only [y, rescaledSol]
    calc x 0 (t + s)
        = (expRescaleFactor sys I x t₀ 0 (t + s) * E_pos s) * x 0 (t + s) := by
          rw [hE_cancel s, one_mul]
      _ = E_pos s * (expRescaleFactor sys I x t₀ 0 (t + s) * x 0 (t + s)) := by ring
  have hx_c1 : IsC1Segment sys.r N (segment sys.r N x t) :=
    (hE_c1.mul hy_c1).congr hx_eq_E
  -- Derivative relation at any zero s ∈ [-r, 0] of x_t:
  have hderiv_at_zero : ∀ s ∈ Icc (-sys.r) 0,
      extendByZero sys.r N (segment sys.r N x t) s = 0 →
      segDeriv sys.r N (segment sys.r N x t) s =
        E_pos s * segDeriv sys.r N (segment sys.r N y t) s := by
    intro s hs hx0
    have hy0 : extendByZero sys.r N (segment sys.r N y t) s = 0 := by
      have := hx_eq_E s hs
      rw [hx0] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (ne_of_gt (hE_pos_gt s))
    have hE_diff : DifferentiableWithinAt ℝ E_pos (Icc (-sys.r) 0) s :=
      hE_c1.differentiableOn one_ne_zero s hs
    have hy_diff : DifferentiableWithinAt ℝ (extendByZero sys.r N (segment sys.r N y t))
        (Icc (-sys.r) 0) s := hy_c1.differentiableOn one_ne_zero s hs
    have hprod_deriv : HasDerivWithinAt
        (fun w ↦ E_pos w * extendByZero sys.r N (segment sys.r N y t) w)
        (derivWithin E_pos (Icc (-sys.r) 0) s * extendByZero sys.r N (segment sys.r N y t) s +
          E_pos s * segDeriv sys.r N (segment sys.r N y t) s) (Icc (-sys.r) 0) s :=
      hE_diff.hasDerivWithinAt.mul hy_diff.hasDerivWithinAt
    rw [hy0, mul_zero, zero_add] at hprod_deriv
    have hx_deriv := hprod_deriv.congr hx_eq_E (hx_eq_E s hs)
    exact hx_deriv.derivWithin ((uniqueDiffOn_Icc (by linarith [hdelay.1])) s hs)
  -- Sign relation at discrete nodes k ∈ {1, ..., N}:
  have hnode_rel : ∀ k ∈ Icc 1 N,
      ∃ c > 0, extendByZero sys.r N (segment sys.r N y t) (k : ℝ) =
        c * extendByZero sys.r N (segment sys.r N x t) (k : ℝ) :=
    fun k hk ↦ linearReduction_segment_eq_factor_mul hdelay hx hI_left hf1 ht₀ ht
      (Or.inr ⟨k, hk, rfl⟩)
  have hd := hdelay.2.2.2 t
  have ha_Icc : -sys.delay t ∈ Icc (-sys.r) 0 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  dsimp only [y] at hx_eq_E hderiv_at_zero hnode_rel
  have hy_eq_E_inv : ∀ s ∈ Icc (-sys.r) 0,
      extendByZero sys.r N (segment sys.r N (rescaledSol sys I x t₀) t) s =
        (1 / E_pos s) * extendByZero sys.r N (segment sys.r N x t) s := by
    intro s hs
    rw [hx_eq_E s hs]
    have hEne : E_pos s ≠ 0 := ne_of_gt (hE_pos_gt s)
    field_simp
  -- Assemble membership in all 5 components of RegularSet:
  refine ⟨⟨⟨⟨⟨hx_c1, fun ha0 ↦ ?_⟩, ⟨hx_c1, fun h00 ↦ ?_⟩⟩, ⟨hx_c1, fun hN1 hN0 ↦ ?_⟩⟩,
    ⟨hx_c1, fun s hs hxs0 ↦ ?_⟩⟩, ?_⟩
  · -- SEnd:
    have hya0 : extendByZero sys.r N (segment sys.r N y t) (-sys.delay t) = 0 := by
      have := hx_eq_E (-sys.delay t) ha_Icc
      rw [ha0] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (ne_of_gt (hE_pos_gt _))
    have hySEnd := hy_reg.1.1.1.1.2 hya0
    rw [hderiv_at_zero (-sys.delay t) ha_Icc ha0]
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · have h0_eq := hy_eq_E_inv 0 ⟨by linarith [hdelay.1], le_rfl⟩
      rw [Nat.cast_zero] at hySEnd ⊢
      rw [h0_eq] at hySEnd
      have hid : sys.δ * ((1 / E_pos 0) * extendByZero sys.r 0 (segment sys.r 0 x t) 0) *
          segDeriv sys.r 0 (segment sys.r 0 y t) (-sys.delay t) =
          (1 / (E_pos 0 * E_pos (-sys.delay t))) *
            (sys.δ * extendByZero sys.r 0 (segment sys.r 0 x t) 0 *
              (E_pos (-sys.delay t) * segDeriv sys.r 0 (segment sys.r 0 y t) (-sys.delay t))) := by
        have hEne1 : E_pos 0 ≠ 0 := ne_of_gt (hE_pos_gt 0)
        have hEne2 : E_pos (-sys.delay t) ≠ 0 := ne_of_gt (hE_pos_gt _)
        field_simp
      rw [hid] at hySEnd
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg (one_div_nonneg.mpr
        (mul_pos (hE_pos_gt 0) (hE_pos_gt _)).le) hge) hySEnd
    · obtain ⟨cN, hcN, hNeq⟩ := hnode_rel N ⟨hN1, le_rfl⟩
      rw [hNeq] at hySEnd
      have hid : sys.δ * (cN * extendByZero sys.r N (segment sys.r N x t) (N : ℝ)) *
          segDeriv sys.r N (segment sys.r N y t) (-sys.delay t) =
          (cN / E_pos (-sys.delay t)) *
            (sys.δ * extendByZero sys.r N (segment sys.r N x t) (N : ℝ) *
              (E_pos (-sys.delay t) * segDeriv sys.r N (segment sys.r N y t) (-sys.delay t))) := by
        have hEne : E_pos (-sys.delay t) ≠ 0 := ne_of_gt (hE_pos_gt _)
        field_simp
      rw [hid] at hySEnd
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg (div_pos hcN (hE_pos_gt _)).le hge) hySEnd
  · -- SZero:
    have h0_Icc : (0 : ℝ) ∈ Icc (-sys.r) 0 := ⟨by linarith [hdelay.1], le_rfl⟩
    have hy00 : extendByZero sys.r N (segment sys.r N y t) 0 = 0 := by
      have := hx_eq_E 0 h0_Icc
      rw [h00] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (ne_of_gt (hE_pos_gt 0))
    have hyS0 := hy_reg.1.1.1.2.2 hy00
    rw [hderiv_at_zero 0 h0_Icc h00]
    split_ifs at hyS0 ⊢ with hN1
    · obtain ⟨c1, hc1, h1eq⟩ := hnode_rel 1 ⟨le_rfl, hN1⟩
      norm_num at h1eq
      rw [h1eq] at hyS0
      have hid : 1 * segDeriv sys.r N (segment sys.r N y t) 0 *
          (c1 * extendByZero sys.r N (segment sys.r N x t) 1) =
          (c1 / E_pos 0) * (1 * (E_pos 0 * segDeriv sys.r N (segment sys.r N y t) 0) *
            extendByZero sys.r N (segment sys.r N x t) 1) := by
        have hEne : E_pos 0 ≠ 0 := ne_of_gt (hE_pos_gt 0)
        field_simp
      rw [hid] at hyS0
      exact pos_of_mul_pos_right hyS0 (div_pos hc1 (hE_pos_gt 0)).le
    · have ha_eq := hy_eq_E_inv (-sys.delay t) ha_Icc
      rw [ha_eq] at hyS0
      have hid : sys.δ * segDeriv sys.r N (segment sys.r N y t) 0 *
          ((1 / E_pos (-sys.delay t)) *
            extendByZero sys.r N (segment sys.r N x t) (-sys.delay t)) =
          (1 / (E_pos (-sys.delay t) * E_pos 0)) *
            (sys.δ * (E_pos 0 * segDeriv sys.r N (segment sys.r N y t) 0) *
              extendByZero sys.r N (segment sys.r N x t) (-sys.delay t)) := by
        have hEne1 : E_pos 0 ≠ 0 := ne_of_gt (hE_pos_gt 0)
        have hEne2 : E_pos (-sys.delay t) ≠ 0 := ne_of_gt (hE_pos_gt _)
        field_simp
      rw [hid] at hyS0
      exact pos_of_mul_pos_right hyS0
        (one_div_pos.mpr (mul_pos (hE_pos_gt _) (hE_pos_gt 0))).le
  · -- SN:
    obtain ⟨cN, hcN, hNeq⟩ := hnode_rel N ⟨hN1, le_rfl⟩
    have hyN0 : extendByZero sys.r N (segment sys.r N y t) (N : ℝ) = 0 := by
      rw [hNeq, hN0, mul_zero]
    have hySN := hy_reg.1.1.2.2 hN1 hyN0
    have ha_eq := hy_eq_E_inv (-sys.delay t) ha_Icc
    rw [ha_eq] at hySN
    rcases eq_or_lt_of_le (Nat.zero_le (N - 1)) with hNm1_0 | hNm1_pos
    · have hN_eq1 : N = 1 := by omega
      subst hN_eq1
      simp only [Nat.sub_self, Nat.cast_zero] at hySN ⊢
      have h0_eq := hy_eq_E_inv 0 ⟨by linarith [hdelay.1], le_rfl⟩
      rw [h0_eq] at hySN
      have hid : sys.δ * ((1 / E_pos 0) * extendByZero sys.r 1 (segment sys.r 1 x t) 0) *
          ((1 / E_pos (-sys.delay t)) *
            extendByZero sys.r 1 (segment sys.r 1 x t) (-sys.delay t)) =
          (1 / (E_pos 0 * E_pos (-sys.delay t))) *
            (sys.δ * extendByZero sys.r 1 (segment sys.r 1 x t) 0 *
              extendByZero sys.r 1 (segment sys.r 1 x t) (-sys.delay t)) := by
        have hEne1 : E_pos 0 ≠ 0 := ne_of_gt (hE_pos_gt 0)
        have hEne2 : E_pos (-sys.delay t) ≠ 0 := ne_of_gt (hE_pos_gt _)
        field_simp
      rw [hid] at hySN
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg
        (one_div_nonneg.mpr (mul_pos (hE_pos_gt 0) (hE_pos_gt _)).le) hge) hySN
    · have hNm1_mem : N - 1 ∈ Icc 1 N := ⟨hNm1_pos, Nat.sub_le N 1⟩
      obtain ⟨cNm1, hcNm1, hNm1eq⟩ := hnode_rel (N - 1) hNm1_mem
      rw [hNm1eq] at hySN
      have hid : sys.δ * (cNm1 * extendByZero sys.r N (segment sys.r N x t) ((N - 1 : ℕ) : ℝ)) *
          ((1 / E_pos (-sys.delay t)) *
            extendByZero sys.r N (segment sys.r N x t) (-sys.delay t)) =
          (cNm1 / E_pos (-sys.delay t)) *
            (sys.δ * extendByZero sys.r N (segment sys.r N x t) ((N - 1 : ℕ) : ℝ) *
              extendByZero sys.r N (segment sys.r N x t) (-sys.delay t)) := by
        have hEne : E_pos (-sys.delay t) ≠ 0 := ne_of_gt (hE_pos_gt _)
        field_simp
      rw [hid] at hySN
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg (div_pos hcNm1 (hE_pos_gt _)).le hge) hySN
  · -- SStar:
    have hs_Icc : s ∈ Icc (-sys.r) 0 := ⟨by linarith [hd.2, hs.1], hs.2⟩
    have hys0 : extendByZero sys.r N (segment sys.r N y t) s = 0 := by
      have := hx_eq_E s hs_Icc
      rw [hxs0] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (ne_of_gt (hE_pos_gt s))
    have hySStar := hy_reg.1.2.2 s hs hys0
    rw [hderiv_at_zero s hs_Icc hxs0]
    exact mul_ne_zero (ne_of_gt (hE_pos_gt s)) hySStar
  · -- SMid:
    simp only [mem_iInter]
    intro i hi
    refine ⟨hx_c1, fun hi1 hiN hxi0 ↦ ?_⟩
    obtain ⟨ci, hci, hieq⟩ := hnode_rel i ⟨hi1, by omega⟩
    have hyi0 : extendByZero sys.r N (segment sys.r N y t) (i : ℝ) = 0 := by
      rw [hieq, hxi0, mul_zero]
    have hySMid := (mem_iInter.mp (mem_iInter.mp hy_reg.2 i) hi).2 hi1 hiN hyi0
    obtain ⟨cip1, hcip1, hip1eq⟩ := hnode_rel (i + 1) ⟨by omega, hiN⟩
    rw [hip1eq] at hySMid
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · simp only [Nat.sub_self, Nat.cast_zero] at hySMid ⊢
      have h0_eq := hy_eq_E_inv 0 ⟨by linarith [hdelay.1], le_rfl⟩
      rw [h0_eq] at hySMid
      have hid : ((1 / E_pos 0) * extendByZero sys.r N (segment sys.r N x t) 0) *
          (cip1 * extendByZero sys.r N (segment sys.r N x t) ((1 + 1 : ℕ) : ℝ)) =
          (cip1 / E_pos 0) * (extendByZero sys.r N (segment sys.r N x t) 0 *
            extendByZero sys.r N (segment sys.r N x t) ((1 + 1 : ℕ) : ℝ)) := by
        have hEne : E_pos 0 ≠ 0 := ne_of_gt (hE_pos_gt 0)
        field_simp
      rw [hid] at hySMid
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg (div_pos hcip1 (hE_pos_gt 0)).le hge) hySMid
    · obtain ⟨cim1, hcim1, him1eq⟩ := hnode_rel (i - 1) ⟨by omega, by omega⟩
      rw [him1eq] at hySMid
      have hid : (cim1 * extendByZero sys.r N (segment sys.r N x t) ((i - 1 : ℕ) : ℝ)) *
          (cip1 * extendByZero sys.r N (segment sys.r N x t) ((i + 1 : ℕ) : ℝ)) =
          (cim1 * cip1) * (extendByZero sys.r N (segment sys.r N x t) ((i - 1 : ℕ) : ℝ) *
            extendByZero sys.r N (segment sys.r N x t) ((i + 1 : ℕ) : ℝ)) := by ring
      rw [hid] at hySMid
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg (mul_pos hcim1 hcip1).le hge) hySMid

end RescaledSystem

/-! ### Local sign persistence at nonzero nodes (Remark 3.2) -/

section NodeSignPersistence

/-- Remark 3.2: for any solution $y$ of `sys` on $I$, $t \in I$, and finite
collection $\theta_0, \dots, \theta_k \in \mathbb{K}$ with $y_t(\theta_i) \ne 0$, there exists
$\varepsilon > 0$ such that $y_s(\theta_i) y_t(\theta_i) > 0$ for all $s \in (t - \varepsilon,
t + \varepsilon) \cap I$ and all $i \in \{0, \dots, k\}$. -/
theorem eventually_segment_mul_pos_of_ne_zero {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {y : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hy : IsSolOn sys I y)
    {t : ℝ} (ht : t ∈ I) {k : ℕ} {θ : Fin (k + 1) → ℝ}
    (hθK : ∀ i : Fin (k + 1), θ i ∈ KSet sys.r N)
    (hθ_ne : ∀ i : Fin (k + 1),
      extendByZero sys.r N (segment sys.r N y t) (θ i) ≠ 0) :
    ∃ ε > 0, ∀ s ∈ Ioo (t - ε) (t + ε) ∩ I, ∀ i : Fin (k + 1),
      0 < extendByZero sys.r N (segment sys.r N y s) (θ i) *
        extendByZero sys.r N (segment sys.r N y t) (θ i) := by
  have hev_i : ∀ i : Fin (k + 1), ∀ᶠ s in 𝓝[I] t,
      0 < extendByZero sys.r N (segment sys.r N y s) (θ i) *
        extendByZero sys.r N (segment sys.r N y t) (θ i) := by
    intro i
    have hpos_t : 0 < extendByZero sys.r N (segment sys.r N y t) (θ i) *
        extendByZero sys.r N (segment sys.r N y t) (θ i) :=
      mul_self_pos.mpr (hθ_ne i)
    have hcont_i : ContinuousWithinAt
        (fun s ↦ extendByZero sys.r N (segment sys.r N y s) (θ i)) I t := by
      rcases hθK i with hsIcc | ⟨m, hm, hm_eq⟩
      · have hshift_maps : MapsTo (fun s ↦ s + θ i) I
            {w : ℝ | ∃ u ∈ I, w ∈ Icc (u - sys.r) u} :=
          fun s hs ↦ ⟨s, hs, ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩⟩
        have hcomp : ContinuousWithinAt (fun s ↦ coord N y 0 (s + θ i)) I t :=
          (hy.continuousOn_coord0.comp (continuous_id.add continuous_const).continuousOn
            hshift_maps) t ht
        refine hcomp.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc hs) hsIcc
        · exact segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht) hsIcc
      · rw [← hm_eq]
        have hle : m ≤ N := hm.2
        have hcomp : ContinuousWithinAt (y ⟨m, Nat.lt_succ_of_le hle⟩) I t :=
          (hy.contDiffOn_coord ⟨m, Nat.lt_succ_of_le hle⟩).continuousOn t ht
        refine hcomp.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with s hs
          rw [segment_apply_nat hdelay.1 N (hy.continuousOn_Icc hs) hm, coord_of_le _ hle]
        · rw [segment_apply_nat hdelay.1 N (hy.continuousOn_Icc ht) hm, coord_of_le _ hle]
    have hmul_cont : ContinuousWithinAt
        (fun s ↦ extendByZero sys.r N (segment sys.r N y s) (θ i) *
          extendByZero sys.r N (segment sys.r N y t) (θ i)) I t :=
      hcont_i.mul continuousWithinAt_const
    exact Tendsto.eventually_lt tendsto_const_nhds hmul_cont hpos_t
  have hev_all : ∀ᶠ s in 𝓝[I] t, ∀ i : Fin (k + 1),
      0 < extendByZero sys.r N (segment sys.r N y s) (θ i) *
        extendByZero sys.r N (segment sys.r N y t) (θ i) :=
    eventually_all.mpr hev_i
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨ε, hε_pos, hε_spec⟩ := hev_all
  refine ⟨ε, hε_pos, fun s hs i ↦ ?_⟩
  have hdist : dist s t < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  exact hε_spec hdist hs.2 i

end NodeSignPersistence

end Papers.arxiv_2502_03648
