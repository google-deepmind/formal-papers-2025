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

public import Papers.arxiv_2502_03648.LinearReduction

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Infinite Oscillation Points and Backwards Boundedness

Formalization of the first half of Section 3.2 of Balázs–Garab
(`arXiv:2502.03648`): infinite oscillation points (IOPs), existence of an IOP from infinite sign
changes or $V(x_t, -\tau(t)) = \infty$, vanishing of all coordinates and backward propagation
$\sigma \mapsto \eta(\sigma)$ along a solution, linear boundedness in the autonomous case,
backwards boundedness of trajectories, and divergence of the backward delay orbit
$\eta^k(\sigma) \to -\infty$.

## Main declarations

- `IsInfiniteOscillationPoint`, `isInfiniteOscillationPoint_iff`: infinite oscillation points
  (Definition 3.6).
- `IsSolOn.mono_interval`: restriction of a solution to a subinterval.
- `exists_isInfiniteOscillationPoint_of_signChanges_eq_top`,
  `signChanges_Icc_eq_top_of_lyapunovVAt_eq_top`,
  `exists_isInfiniteOscillationPoint_of_lyapunovVAt_eq_top`: existence of IOPs from infinitely
  many sign changes or $V(x_t, -\tau(t)) = \infty$.
- `eq_zero_of_isInfiniteOscillationPoint`, `isInfiniteOscillationPoint_eta`: vanishing of all
  coordinates at an IOP $\sigma > \inf I$ and backward propagation to $\eta(\sigma)$
  (Lemma 3.7, ).
- `isLinearlyBounded_of_autonomous`: verification of `(H_4)` in the autonomous case (Remark 3.8).
- `IsBackwardsBounded`, `isBackwardsBounded_iff`, `IsBackwardsBounded.exists_bound_le`:
  backwards-bounded trajectories and uniform bounds on $(-\infty, T']$.
- `tendsto_eta_iterate_atBot`: divergence $\eta^k(\sigma) \to -\infty$ under `(H_3)`.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 3.2 (Definition 3.6, Lemma 3.7 , Remark 3.8).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

private lemma rescaledSol_def {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (i : Fin (N + 1)) (t : ℝ) :
    rescaledSol sys I x t₀ i t = expRescaleFactor sys I x t₀ i t * x i t := rfl

private lemma linearizedCyclicDDE_f_def {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ)
    (x : Fin (N + 1) → ℝ → ℝ) (t₀ : ℝ) (i : Fin (N + 1)) (t u v : ℝ) :
    (linearizedCyclicDDE sys I x t₀).f i t u v = rescaledCoeffC sys I x t₀ i t * v := rfl

/-! ### Infinite oscillation points (Definition 3.6 and Lemma 3.7) -/

section InfiniteOscillationPoints

/-- Definition 3.6: $\sigma \in I$ is an *infinite oscillation point* (IOP) of $x$ on $I$ (with
delay bound $r$) if there exists a strictly monotone or strictly antitone sequence $t_n$ in the
history-extended domain $\{s \in \mathbb{R} \mid \exists u \in I,\ s \in [u - r, u]\}$ of $x^0$
converging to $\sigma$ such that $x^0(t_n) x^0(t_{n+1}) < 0$ for all $n \in \mathbb{N}$. -/
def IsInfiniteOscillationPoint {N : ℕ} (r : ℝ) (I : Set ℝ) (x : Fin (N + 1) → ℝ → ℝ) (σ : ℝ) :
    Prop :=
  σ ∈ I ∧ ∃ t : ℕ → ℝ, (∀ n, ∃ u ∈ I, t n ∈ Icc (u - r) u) ∧ (StrictMono t ∨ StrictAnti t) ∧
    Tendsto t atTop (𝓝 σ) ∧ ∀ n, x 0 (t n) * x 0 (t (n + 1)) < 0

/-- Characterization of `IsInfiniteOscillationPoint`. -/
lemma isInfiniteOscillationPoint_iff {N : ℕ} {r : ℝ} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} {σ : ℝ} :
    IsInfiniteOscillationPoint r I x σ ↔
      σ ∈ I ∧ ∃ t : ℕ → ℝ, (∀ n, ∃ u ∈ I, t n ∈ Icc (u - r) u) ∧
        (StrictMono t ∨ StrictAnti t) ∧ Tendsto t atTop (𝓝 σ) ∧
        ∀ n, x 0 (t n) * x 0 (t (n + 1)) < 0 := Iff.rfl

/-- Restriction of a solution `IsSolOn sys I x` to a subinterval `J ⊆ I` with nonempty interior. -/
lemma IsSolOn.mono_interval {N : ℕ} {sys : CyclicDDE N} {I J : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSolOn sys I x) (hJI : J ⊆ I)
    (hJ_ord : J.OrdConnected) (hJ_int : (interior J).Nonempty) :
    IsSolOn sys J x :=
  ⟨hJ_ord, hJ_int,
    hx.continuousOn_coord0.mono fun _ ⟨t, ht, hs⟩ ↦ ⟨t, hJI ht, hs⟩,
    fun i ↦ (hx.contDiffOn_coord i).mono hJI,
    fun i t ht ↦ (hx.hasDerivWithinAt i t (hJI ht)).mono hJI⟩

/-- Ordered union bound for `signChanges`: if every element of `A` is $\le$ every element of `B`,
and both `signChanges φ A < ⊤` and `signChanges φ B < ⊤`, then `signChanges φ (A ∪ B) < ⊤`. -/
private lemma signChanges_union_lt_top_of_le {φ : ℝ → ℝ} {A B : Set ℝ}
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x ≤ y)
    (hA : signChanges φ A < ⊤) (hB : signChanges φ B < ⊤) :
    signChanges φ (A ∪ B) < ⊤ := by
  obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp hA.ne
  obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp hB.ne
  refine lt_of_le_of_lt
    (signChanges_le_natCast_of_not_isAltSeq (k := k₁ + k₂ + 1) fun θ halt ↦ ?_)
    (ENat.natCast_lt_top _)
  by_cases hmid : θ ⟨k₂ + 1, by omega⟩ ∈ B
  · have haltB : IsAltSeq φ B (k₂ + 1) (fun j : Fin (k₂ + 2) ↦ θ ⟨j.val, by omega⟩) := by
      refine ⟨fun j ↦ ?_, fun j ↦ halt.2.1 ⟨j.val, by omega⟩,
        fun j ↦ halt.2.2 ⟨j.val, by omega⟩⟩
      dsimp only
      rcases halt.1 ⟨j.val, by omega⟩ with hjA | hjB
      · have hle1 : θ ⟨k₂ + 1, by omega⟩ ≤ θ ⟨j.val, by omega⟩ :=
          halt.strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
        have heq : θ ⟨j.val, by omega⟩ = θ ⟨k₂ + 1, by omega⟩ :=
          le_antisymm (hAB _ hjA _ hmid) hle1
        rwa [heq]
      · exact hjB
    have hle := natCast_le_signChanges_of_isAltSeq haltB
    rw [← hk₂] at hle; exact not_lt_of_ge hle (Nat.cast_lt.mpr (by omega))
  · have hmidA : θ ⟨k₂ + 1, by omega⟩ ∈ A := (halt.1 _).resolve_right hmid
    have haltA :
        IsAltSeq φ A (k₁ + 1) (fun j : Fin (k₁ + 2) ↦ θ ⟨k₂ + 1 + j.val, by omega⟩) := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · dsimp only
        rcases halt.1 ⟨k₂ + 1 + j.val, by omega⟩ with hjA | hjB
        · exact hjA
        · have hle1 : θ ⟨k₂ + 1 + j.val, by omega⟩ ≤ θ ⟨k₂ + 1, by omega⟩ :=
            halt.strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
          have heq : θ ⟨k₂ + 1 + j.val, by omega⟩ = θ ⟨k₂ + 1, by omega⟩ :=
            le_antisymm hle1 (hAB _ hmidA _ hjB)
          rwa [heq]
      · have hlt := halt.2.1 ⟨k₂ + 1 + j.val, by omega⟩
        have h1 : (⟨k₂ + 1 + j.val, by omega⟩ : Fin (k₁ + k₂ + 2)).succ =
            ⟨k₂ + 1 + j.succ.val, by omega⟩ := by ext; dsimp; omega
        rwa [h1] at hlt
      · have hneg := halt.2.2 ⟨k₂ + 1 + j.val, by omega⟩
        have h1 : (⟨k₂ + 1 + j.val, by omega⟩ : Fin (k₁ + k₂ + 2)).succ =
            ⟨k₂ + 1 + j.succ.val, by omega⟩ := by ext; dsimp; omega
        rwa [h1] at hneg
    have hle := natCast_le_signChanges_of_isAltSeq haltA
    rw [← hk₁] at hle; exact not_lt_of_ge hle (Nat.cast_lt.mpr (by omega))

/-- Algebraic sign-transfer lemma: if `u * v > 0` and `v * w < 0`, then `u * w < 0`. -/
private lemma mul_neg_of_mul_pos_of_mul_neg {u v w : ℝ} (huv : 0 < u * v) (hvw : v * w < 0) :
    u * w < 0 := by
  have hprod := mul_neg_of_pos_of_neg huv hvw
  have heq : (u * v) * (v * w) = v ^ 2 * (u * w) := by ring
  rw [heq] at hprod
  by_contra hnonneg; push Not at hnonneg
  exact not_lt_of_ge (mul_nonneg (sq_nonneg v) hnonneg) hprod

/-- Build a strictly increasing alternating sequence converging to $\sigma \in [a, b]$ from
sign-changing pairs $(p_n, q_n) \subset [a, b]$ accumulating arbitrarily close to the left of
$\sigma$. -/
private lemma exists_strictMono_alt_seq_left {f : ℝ → ℝ} {a b σ : ℝ} (hσ : σ ∈ Icc a b)
    {p q : ℕ → ℝ} (hpq_Icc : ∀ n, p n ∈ Icc a b ∧ q n ∈ Icc a b)
    (hpq_lt : ∀ n, p n < q n) (hpq_sign : ∀ n, f (p n) * f (q n) < 0)
    (hleft : ∀ B < σ, ∃ n, B < p n ∧ q n < σ) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Icc a b) ∧ StrictMono t ∧ Tendsto t atTop (𝓝 σ) ∧
      ∀ n, f (t n) * f (t (n + 1)) < 0 := by
  classical
  have hstep : ∀ B < σ, ∀ u : ℝ, u < σ → f u ≠ 0 →
      ∃ v : ℝ, v ∈ Icc a b ∧ max B u < v ∧ v < σ ∧ f u * f v < 0 := by
    intro B hB u hu hfu
    obtain ⟨n, hpn, hqn⟩ := hleft (max B u) (max_lt hB hu)
    by_cases hup : f u * f (p n) < 0
    · exact ⟨p n, (hpq_Icc n).1, hpn, (hpq_lt n).trans hqn, hup⟩
    · push Not at hup
      have hp_ne : f (p n) ≠ 0 := fun h0 ↦ by have := hpq_sign n; simp [h0] at this
      have hpos : 0 < f u * f (p n) := lt_of_le_of_ne hup (mul_ne_zero hfu hp_ne).symm
      exact ⟨q n, (hpq_Icc n).2, hpn.trans (hpq_lt n), hqn,
        mul_neg_of_mul_pos_of_mul_neg hpos (hpq_sign n)⟩
  choose next hnext_mem hnext_gt hnext_lt hnext_sign using hstep
  obtain ⟨n₀, _, hq0_lt⟩ := hleft (a - 1) (by linarith [hσ.1])
  have hp0_ne : f (p n₀) ≠ 0 := fun h0 ↦ by have := hpq_sign n₀; simp [h0] at this
  let P : ℝ → Prop := fun u ↦ u ∈ Icc a b ∧ u < σ ∧ f u ≠ 0
  let B : ℕ → ℝ := fun n ↦ σ - 1 / ((n + 1 : ℕ) : ℝ)
  have hB_lt : ∀ n, B n < σ := fun n ↦ sub_lt_self σ (by positivity)
  let t : ℕ → ℝ := Nat.rec (p n₀) fun n u ↦
    if hu : P u then next (B n) (hB_lt n) u hu.2.1 hu.2.2 else u
  have htP : ∀ n, P (t n) := by
    intro n; induction n with
    | zero => exact ⟨(hpq_Icc n₀).1, (hpq_lt n₀).trans hq0_lt, hp0_ne⟩
    | succ n ih =>
      dsimp only [t]; rw [dite_eq_left ih]
      exact ⟨hnext_mem _ _ _ _ _, hnext_lt _ _ _ _ _, fun h0 ↦
        absurd (mul_eq_zero.mpr (Or.inr h0)) (ne_of_lt (hnext_sign _ _ _ _ _))⟩
  have ht_succ : ∀ n, t (n + 1) = next (B n) (hB_lt n) (t n) (htP n).2.1 (htP n).2.2 :=
    fun n ↦ by dsimp only [t]; rw [dite_eq_left (htP n)]
  refine ⟨t, fun n ↦ (htP n).1, strictMono_nat_of_lt_succ fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · rw [ht_succ n]; exact (le_max_right _ _).trans_lt (hnext_gt _ _ _ _ _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n ↦ if n = 0 then a else B (n - 1)) (h := fun _ ↦ σ) ?_ tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ (htP n).2.1.le)
    · rw [← tendsto_add_atTop_iff_nat 1]
      simpa [B, Nat.cast_add] using
        (tendsto_const_nhds (x := σ)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    · cases n with
      | zero => exact (htP 0).1.1
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [ht_succ m]; exact ((le_max_left _ _).trans_lt (hnext_gt _ _ _ _ _)).le
  · rw [ht_succ n]; exact hnext_sign _ _ _ _ _

/-- If $x^0$ has infinitely many sign changes on a closed interval $[a, b] \subseteq I$ ($a < b$),
then $[a, b]$ contains an infinite oscillation point of $x$ on $I$. -/
theorem exists_isInfiniteOscillationPoint_of_signChanges_eq_top {N : ℕ} {r : ℝ} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} {a b : ℝ} (hr : 0 ≤ r) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hsc : signChanges (x 0) (Icc a b) = ⊤) :
    ∃ σ ∈ Icc a b, IsInfiniteOscillationPoint r I x σ := by
  classical
  have hex_bisect : ∃ lu : ℕ → ℝ × ℝ,
      lu 0 = (a, b) ∧ (∀ n, (lu n).1 ≤ (lu n).2) ∧
      (∀ n, (lu (n + 1)).1 ∈ Icc (lu n).1 (lu n).2 ∧
        (lu (n + 1)).2 ∈ Icc (lu n).1 (lu n).2) ∧
      (∀ n, (lu n).2 - (lu n).1 = (b - a) / (2 : ℝ) ^ n) ∧
      (∀ n, signChanges (x 0) (Icc (lu n).1 (lu n).2) = ⊤) := by
    let P : ℝ × ℝ → Prop := fun p ↦ p.1 ≤ p.2 ∧ signChanges (x 0) (Icc p.1 p.2) = ⊤
    have hstep : ∀ p : ℝ × ℝ, P p → ∃ q : ℝ × ℝ, P q ∧
        q.1 ∈ Icc p.1 p.2 ∧ q.2 ∈ Icc p.1 p.2 ∧ q.2 - q.1 = (p.2 - p.1) / 2 := by
      rintro ⟨l, u⟩ ⟨hlu, hsc_lu⟩
      set mid := (l + u) / 2
      have hmid_l : l ≤ mid := by dsimp [mid]; linarith
      have hmid_u : mid ≤ u := by dsimp [mid]; linarith
      by_cases hleft : signChanges (x 0) (Icc l mid) = ⊤
      · exact ⟨(l, mid), ⟨hmid_l, hleft⟩, ⟨le_rfl, hlu⟩, ⟨hmid_l, hmid_u⟩, by dsimp [mid]; ring⟩
      · have hright : signChanges (x 0) (Icc mid u) = ⊤ := by
          by_contra hnot
          have hfin := signChanges_union_lt_top_of_le (φ := x 0) (A := Icc l mid) (B := Icc mid u)
            (fun _ hy₁ _ hy₂ ↦ hy₁.2.trans hy₂.1)
            (lt_top_iff_ne_top.mpr hleft) (lt_top_iff_ne_top.mpr hnot)
          rw [Icc_union_Icc_eq_Icc hmid_l hmid_u, hsc_lu] at hfin; exact lt_irrefl _ hfin
        exact ⟨(mid, u), ⟨hmid_u, hright⟩, ⟨hmid_l, hmid_u⟩, ⟨hlu, le_rfl⟩, by dsimp [mid]; ring⟩
    choose next hnextP hnext1 hnext2 hnextlen using hstep
    let lu : ℕ → ℝ × ℝ := Nat.rec (a, b) fun _ p ↦ if hp : P p then next p hp else p
    have hluP : ∀ n, P (lu n) := by
      intro n; induction n with
      | zero => exact ⟨hab.le, hsc⟩
      | succ n ih => dsimp only [lu]; rw [dite_eq_left ih]; exact hnextP _ ih
    refine ⟨lu, rfl, fun n ↦ (hluP n).1, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ (hluP n).2⟩
    · dsimp only [lu]; rw [dite_eq_left (hluP n)]; exact ⟨hnext1 _ (hluP n), hnext2 _ (hluP n)⟩
    · induction n with
      | zero => simp [lu]
      | succ n ih =>
        dsimp only [lu]; rw [dite_eq_left (hluP n), hnextlen _ (hluP n), ih, pow_succ]; ring
  obtain ⟨lu, hlu0, hlu_le, hlu_nest, hlu_len, hlu_sc⟩ := hex_bisect
  have ha_le_lu : ∀ n, a ≤ (lu n).1 := by
    intro n; induction n with | zero => simp [hlu0] | succ n ih => exact ih.trans (hlu_nest n).1.1
  have hlu_le_b : ∀ n, (lu n).2 ≤ b := by
    intro n; induction n with | zero => simp [hlu0] | succ n ih => exact (hlu_nest n).2.2.trans ih
  have ha_mono : Monotone (fun n ↦ (lu n).1) := monotone_nat_of_le_succ fun n ↦ (hlu_nest n).1.1
  have hb_anti : Antitone (fun n ↦ (lu n).2) := antitone_nat_of_succ_le fun n ↦ (hlu_nest n).2.2
  have hb_bdd : BddAbove (range fun n ↦ (lu n).1) :=
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (hlu_le n).trans (hlu_le_b n)⟩
  set σ := ⨆ n, (lu n).1
  have ha_le_σ : ∀ n, (lu n).1 ≤ σ := fun n ↦ le_ciSup hb_bdd n
  have hσ_le_b : ∀ n, σ ≤ (lu n).2 := fun n ↦ ciSup_le fun m ↦
    (le_total m n).elim (fun h ↦ (ha_mono h).trans (hlu_le n))
      (fun h ↦ (hlu_le m).trans (hb_anti h))
  have hσ_mem : σ ∈ Icc a b := ⟨(ha_le_lu 0).trans (ha_le_σ 0), (hσ_le_b 0).trans (hlu_le_b 0)⟩
  have hlen_lim : Tendsto (fun n ↦ (lu n).2 - (lu n).1) atTop (𝓝 0) := by
    simp_rw [hlu_len]
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := b - a)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have ha_lim : Tendsto (fun n ↦ (lu n).1) atTop (𝓝 σ) := tendsto_atTop_ciSup ha_mono hb_bdd
  have hb_lim : Tendsto (fun n ↦ (lu n).2) atTop (𝓝 σ) := by simpa using ha_lim.add hlen_lim
  have hex_side : ∀ n : ℕ, ∃ p q : ℝ,
      p ∈ Icc (lu n).1 (lu n).2 ∧ q ∈ Icc (lu n).1 (lu n).2 ∧
      p < q ∧ x 0 p * x 0 q < 0 ∧ (q < σ ∨ σ < p) := by
    intro n
    obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges
      (φ := x 0) (A := Icc (lu n).1 (lu n).2) (k := 3) (by omega)
      (by rw [hlu_sc n]; exact le_top)
    rcases lt_trichotomy (θ 1) σ with hlt | heq | hgt
    · exact ⟨θ 2, θ 1, halt.1 2, halt.1 1, halt.2.1 1, halt.2.2 1, Or.inl hlt⟩
    · exact ⟨θ 3, θ 2, halt.1 3, halt.1 2, halt.2.1 2, halt.2.2 2, Or.inl (heq ▸ halt.2.1 1)⟩
    · exact ⟨θ 1, θ 0, halt.1 1, halt.1 0, halt.2.1 0, halt.2.2 0, Or.inr hgt⟩
  choose p q hp_mem hq_mem hpq_lt hpq_sign hpq_side using hex_side
  have hp_lim : Tendsto p atTop (𝓝 σ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha_lim hb_lim
      (fun n ↦ (hp_mem n).1) (fun n ↦ (hp_mem n).2)
  have hq_lim : Tendsto q atTop (𝓝 σ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha_lim hb_lim
      (fun n ↦ (hq_mem n).1) (fun n ↦ (hq_mem n).2)
  have hpq_Icc : ∀ n, p n ∈ Icc a b ∧ q n ∈ Icc a b := fun n ↦
    ⟨⟨(ha_le_lu n).trans (hp_mem n).1, (hp_mem n).2.trans (hlu_le_b n)⟩,
     ⟨(ha_le_lu n).trans (hq_mem n).1, (hq_mem n).2.trans (hlu_le_b n)⟩⟩
  refine ⟨σ, hσ_mem, hsub hσ_mem, ?_⟩
  by_cases hleft_inf : ∀ B < σ, ∃ n, B < p n ∧ q n < σ
  · obtain ⟨t, ht_Icc, ht_mono, ht_lim, ht_sign⟩ :=
      exists_strictMono_alt_seq_left hσ_mem hpq_Icc hpq_lt hpq_sign hleft_inf
    exact ⟨t, fun n ↦ ⟨t n, hsub (ht_Icc n), by linarith, le_rfl⟩, Or.inl ht_mono, ht_lim, ht_sign⟩
  · push Not at hleft_inf
    obtain ⟨B₀, hB₀_lt, hB₀_no⟩ := hleft_inf
    have hright_inf : ∀ B < -σ, ∃ n, B < -q n ∧ -p n < -σ := by
      intro B hB
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp_lim (-σ - B) (by linarith)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hq_lim (-σ - B) (by linarith)
      obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hp_lim (σ - B₀) (sub_pos.mpr hB₀_lt)
      let n := max N₁ (max N₂ N₃)
      have hp_dist := hN₁ n (le_max_left _ _)
      have hq_dist := hN₂ n ((le_max_left _ _).trans (le_max_right _ _))
      have hp_B₀ := hN₃ n ((le_max_right _ _).trans (le_max_right _ _))
      rw [Real.dist_eq, abs_lt] at hp_dist hq_dist hp_B₀
      have hσ_lt_pn : σ < p n := (hpq_side n).elim
        (fun hqn_lt ↦ False.elim (not_lt_of_ge (hB₀_no n (by linarith [hp_B₀.1])) hqn_lt)) id
      exact ⟨n, by linarith [hq_dist.2], by linarith⟩
    obtain ⟨t', ht'_Icc, ht'_mono, ht'_lim, ht'_sign⟩ :=
      exists_strictMono_alt_seq_left (f := fun s ↦ x 0 (-s)) (a := -b) (b := -a) (σ := -σ)
        ⟨by linarith [hσ_mem.2], by linarith [hσ_mem.1]⟩
        (fun n ↦ ⟨⟨by linarith [(hq_mem n).2.trans (hlu_le_b n)],
          by linarith [(ha_le_lu n).trans (hq_mem n).1]⟩,
          ⟨by linarith [(hp_mem n).2.trans (hlu_le_b n)],
          by linarith [(ha_le_lu n).trans (hp_mem n).1]⟩⟩)
        (fun n ↦ neg_lt_neg (hpq_lt n))
        (fun n ↦ by simpa [mul_comm] using hpq_sign n)
        hright_inf
    refine ⟨fun n ↦ -t' n, fun n ↦
        ⟨-t' n, hsub ⟨by linarith [(ht'_Icc n).2], by linarith [(ht'_Icc n).1]⟩,
          by linarith, le_rfl⟩,
      Or.inr (ht'_mono.neg), ?_, fun n ↦ by simpa using ht'_sign n⟩
    simpa using ht'_lim.neg

/-- If $V(x_t, -\tau(t)) = \infty$ with $t \in I$, then $\mathrm{sc}(x^0, [\eta(t), t]) =
\infty$. -/
lemma signChanges_Icc_eq_top_of_lyapunovVAt_eq_top {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I)
    (hV : lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) = ⊤) :
    signChanges (x 0) (Icc (sys.η t) t) = ⊤ := by
  have hsc_top : signChangesAt sys.r N (segment sys.r N x t) (-sys.delay t) = ⊤ := by
    by_contra hne
    have hlt : lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) < ⊤ := by
      rw [lyapunovVAt_def]
      exact lyapunovV_lt_top_iff.mpr (lt_top_iff_ne_top.mpr hne)
    rw [hV] at hlt; exact lt_irrefl _ hlt
  have hdisc_fin : signChanges (extendByZero sys.r N (segment sys.r N x t))
      ((fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N) < ⊤ := by
    refine lt_of_le_of_lt
      (signChanges_le_natCast_of_not_isAltSeq (k := N) fun θ halt ↦ ?_)
      (ENat.natCast_lt_top N)
    choose idx hidx_mem hidx_eq using halt.1
    have hinj : Function.Injective idx := fun i j hij ↦ by
      have heq_cast : ((idx i : ℕ) : ℝ) = ((idx j : ℕ) : ℝ) := congrArg Nat.cast hij
      dsimp only at hidx_eq; rw [hidx_eq i, hidx_eq j] at heq_cast
      exact halt.strictAnti.injective heq_cast
    have hsub_fin : Finset.image idx Finset.univ ⊆ Finset.Icc 1 N := fun m hm ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_Icc.mpr (hidx_mem i)
    have hle_N : (Finset.image idx Finset.univ).card ≤ N :=
      (Finset.card_le_card hsub_fin).trans (by simp)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hle_N; omega
  have hseg_Icc_top : signChanges (extendByZero sys.r N (segment sys.r N x t))
      (Icc (-sys.delay t) 0) = ⊤ := by
    by_contra hnot
    have hfin := signChanges_union_lt_top_of_le
      (φ := extendByZero sys.r N (segment sys.r N x t))
      (A := Icc (-sys.delay t) 0) (B := (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N)
      (fun u hu k ⟨m, hm, hm_eq⟩ ↦ by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm.1
        linarith [hu.2, hm_eq])
      (lt_top_iff_ne_top.mpr hnot) hdisc_fin
    rw [← truncKSet_def, ← signChangesAt_def, hsc_top] at hfin
    exact lt_irrefl _ hfin
  have hshift_eq : signChanges (x 0) (Icc (sys.η t) t) =
      signChanges (extendByZero sys.r N (segment sys.r N x t)) (Icc (-sys.delay t) 0) := by
    refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · rintro n ⟨k, θ, rfl, halt⟩
      let θ' : Fin (k + 1) → ℝ := fun i ↦ θ i - t
      refine natCast_le_signChanges_of_isAltSeq (θ := θ')
        ⟨fun i ↦ ?_, fun i ↦ sub_lt_sub_right (halt.2.1 i) t, fun i ↦ ?_⟩
      · have hi := halt.1 i; rw [CyclicDDE.delay_def]; dsimp only [θ']
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      · have hd := (hdelay.2.2.2 t).2; rw [CyclicDDE.delay_def] at hd
        have hi1 := halt.1 i.succ; have hi0 := halt.1 i.castSucc
        have hs1 : θ' i.succ ∈ Icc (-sys.r) 0 := ⟨by linarith [hi1.1], by linarith [hi1.2]⟩
        have hs0 : θ' i.castSucc ∈ Icc (-sys.r) 0 := ⟨by linarith [hi0.1], by linarith [hi0.2]⟩
        rw [segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hs1,
          segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hs0,
          coord_of_le _ (Nat.zero_le N), coord_of_le _ (Nat.zero_le N)]
        simpa [θ'] using halt.2.2 i
    · rintro n ⟨k, θ', rfl, halt'⟩
      let θ : Fin (k + 1) → ℝ := fun i ↦ t + θ' i
      refine natCast_le_signChanges_of_isAltSeq (θ := θ)
        ⟨fun i ↦ ?_, fun i ↦ add_lt_add_right (halt'.2.1 i) t, fun i ↦ ?_⟩
      · have hi := halt'.1 i; rw [CyclicDDE.delay_def] at hi; dsimp only [θ]
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      · have hs1 : θ' i.succ ∈ Icc (-sys.r) 0 :=
          ⟨by linarith [(hdelay.2.2.2 t).2, (halt'.1 i.succ).1], (halt'.1 i.succ).2⟩
        have hs0 : θ' i.castSucc ∈ Icc (-sys.r) 0 :=
          ⟨by linarith [(hdelay.2.2.2 t).2, (halt'.1 i.castSucc).1], (halt'.1 i.castSucc).2⟩
        have h1 := segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hs1
        have h0 := segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hs0
        rw [coord_of_le _ (Nat.zero_le N)] at h1 h0
        have hprod := halt'.2.2 i; rw [h1, h0] at hprod; simpa [θ] using hprod
  rw [hshift_eq]; exact hseg_Icc_top

/-- Corollary for Definition 3.6: if $V(x_t, -\tau(t)) = \infty$ with $t, \eta(t) \in I$, then
$[\eta(t), t]$ contains an infinite oscillation point of $x$ on $I$. -/
theorem exists_isInfiniteOscillationPoint_of_lyapunovVAt_eq_top {N : ℕ} {sys : CyclicDDE N}
    {I : Set ℝ} {x : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x)
    {t : ℝ} (ht : t ∈ I) (hηt : sys.η t ∈ I)
    (hV : lyapunovVAt sys.δ sys.r N (segment sys.r N x t) (-sys.delay t) = ⊤) :
    ∃ σ ∈ Icc (sys.η t) t, IsInfiniteOscillationPoint sys.r I x σ := by
  have hlt : sys.η t < t := by
    have hd := (hdelay.2.2.2 t).1; rw [CyclicDDE.delay_def] at hd; linarith
  have hsub : Icc (sys.η t) t ⊆ I := by
    have := hx.interval_ordConnected.uIcc_subset hηt ht; rwa [uIcc_of_le hlt.le] at this
  exact exists_isInfiniteOscillationPoint_of_signChanges_eq_top hdelay.1.le hlt hsub
    (signChanges_Icc_eq_top_of_lyapunovVAt_eq_top hdelay hx ht hV)

/-- MVT helper: given $s_0 \ne s_1$ in $(a, b)$ with $f(s_0) f(s_1) < 0$, there is $w$ strictly
between $s_0$ and $s_1$ such that $f'(w) f(\max(s_0, s_1)) > 0$. -/
private lemma exists_mid_deriv_mul_pos {f f' : ℝ → ℝ} {a b s₀ s₁ : ℝ}
    (hs₀ : s₀ ∈ Ioo a b) (hs₁ : s₁ ∈ Ioo a b) (hne : s₀ ≠ s₁)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u)
    (hsign : f s₀ * f s₁ < 0) :
    ∃ w : ℝ, w ∈ Ioo a b ∧ ((s₀ < w ∧ w < s₁) ∨ (s₁ < w ∧ w < s₀)) ∧
      ((s₀ < s₁ ∧ 0 < f' w * f s₁) ∨ (s₁ < s₀ ∧ 0 < f' w * f s₀)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsq : 0 < f s₁ ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at hsign
    obtain ⟨w, hw_mem, hw_eq⟩ := exists_deriv_eq_slope f hlt
      (hf_cont.mono fun u hu ↦ ⟨hs₀.1.le.trans hu.1, hu.2.trans hs₁.2.le⟩)
      (fun u hu ↦
        (hf_deriv u ⟨hs₀.1.trans hu.1, hu.2.trans hs₁.2⟩).differentiableAt.differentiableWithinAt)
    have hderiv_w : deriv f w = f' w :=
      (hf_deriv w ⟨hs₀.1.trans hw_mem.1, hw_mem.2.trans hs₁.2⟩).deriv
    refine ⟨w, ⟨hs₀.1.trans hw_mem.1, hw_mem.2.trans hs₁.2⟩, Or.inl hw_mem, Or.inl ⟨hlt, ?_⟩⟩
    rw [← hderiv_w, hw_eq, div_mul_eq_mul_div]
    refine div_pos ?_ (sub_pos.mpr hlt)
    linarith [hsign, hsq, show (f s₁ - f s₀) * f s₁ = f s₁ ^ 2 - f s₀ * f s₁ by ring]
  · have hsq : 0 < f s₀ ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at hsign
    obtain ⟨w, hw_mem, hw_eq⟩ := exists_deriv_eq_slope f hgt
      (hf_cont.mono fun u hu ↦ ⟨hs₁.1.le.trans hu.1, hu.2.trans hs₀.2.le⟩)
      (fun u hu ↦
        (hf_deriv u ⟨hs₁.1.trans hu.1, hu.2.trans hs₀.2⟩).differentiableAt.differentiableWithinAt)
    have hderiv_w : deriv f w = f' w :=
      (hf_deriv w ⟨hs₁.1.trans hw_mem.1, hw_mem.2.trans hs₀.2⟩).deriv
    refine ⟨w, ⟨hs₁.1.trans hw_mem.1, hw_mem.2.trans hs₀.2⟩, Or.inr hw_mem, Or.inr ⟨hgt, ?_⟩⟩
    rw [← hderiv_w, hw_eq, div_mul_eq_mul_div]
    refine div_pos ?_ (sub_pos.mpr hgt)
    linarith [hsign, hsq, show (f s₀ - f s₁) * f s₀ = f s₀ ^ 2 - f s₀ * f s₁ by ring]

/-- Core inductive step for Lemma 3.7: given an open subinterval
$(a, b) \subseteq I$ containing $\sigma \in [a, b]$ and a strictly monotone or antitone sequence
$t_n \in (a, b)$ converging to $\sigma$ with $x^0(t_n) x^0(t_{n+1}) < 0$, all coordinates
$x^i(\sigma)$ vanish and $x^0(\eta(w_n)) x^0(\eta(w_{n+1})) < 0$ along a strictly monotone or
antitone sequence $w_n \in (a, b)$ converging to $\sigma$. -/
private lemma iop_linear_step {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x) {a b σ : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ I) (hσ_mem : σ ∈ Icc a b)
    {t₀ : ℕ → ℝ} (ht₀_in : ∀ n, t₀ n ∈ Ioo a b) (ht₀_mono : StrictMono t₀ ∨ StrictAnti t₀)
    (ht₀_lim : Tendsto t₀ atTop (𝓝 σ))
    (ht₀_sign : ∀ n, x 0 (t₀ n) * x 0 (t₀ (n + 1)) < 0) :
    (∀ i : Fin (N + 1), x i σ = 0) ∧
    ∃ w : ℕ → ℝ, (∀ n, w n ∈ Ioo a b) ∧ (StrictMono w ∨ StrictAnti w) ∧
      Tendsto w atTop (𝓝 σ) ∧ ∀ n, x 0 (sys.η (w n)) * x 0 (sys.η (w (n + 1))) < 0 := by
  let J := Icc a b
  have hxJ : IsSolOn sys J x :=
    hx.mono_interval hsub ordConnected_Icc ⟨(a + b) / 2, by
      rw [interior_Icc]; exact ⟨by linarith, by linarith⟩⟩
  let y := rescaledSol sys J x a
  let linSys := linearizedCyclicDDE sys J x a
  have hy : IsSolOn linSys J y :=
    linearReduction_isSolOn hf1 hf2 hdelay hxJ (leftClosed_Icc hab.le) (left_mem_Icc.mpr hab.le)
  have hy_sign_eq : ∀ (i : Fin (N + 1)) (u v : ℝ),
      y i u * y i v < 0 ↔ x i u * x i v < 0 := by
    intro i u v; dsimp only [y]; rw [rescaledSol_def, rescaledSol_def]
    have hc₁ := expRescaleFactor_pos sys J x a i u
    have hc₂ := expRescaleFactor_pos sys J x a i v
    have heq : (expRescaleFactor sys J x a i u * x i u) *
        (expRescaleFactor sys J x a i v * x i v) =
        (expRescaleFactor sys J x a i u * expRescaleFactor sys J x a i v) *
          (x i u * x i v) := by ring
    rw [heq]
    exact ⟨fun h ↦ ((mul_neg_iff.mp h).resolve_right
      fun hc ↦ not_lt_of_gt (mul_pos hc₁ hc₂) hc.1).2,
      fun h ↦ mul_neg_of_pos_of_neg (mul_pos hc₁ hc₂) h⟩
  have hy_zero_iff : ∀ (i : Fin (N + 1)) (u : ℝ), y i u = 0 ↔ x i u = 0 := by
    intro i u; dsimp only [y]; rw [rescaledSol_def]
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left
      (ne_of_gt (expRescaleFactor_pos sys J x a i u)), fun h ↦ by simp [h]⟩
  have hmvt_step : ∀ (i : Fin (N + 1)) (s : ℕ → ℝ),
      (∀ n, s n ∈ Ioo a b) → (StrictMono s ∨ StrictAnti s) →
      Tendsto s atTop (𝓝 σ) → (∀ n, y i (s n) * y i (s (n + 1)) < 0) →
      y i σ = 0 ∧ ∃ s' : ℕ → ℝ, (∀ n, s' n ∈ Ioo a b) ∧ (StrictMono s' ∨ StrictAnti s') ∧
        Tendsto s' atTop (𝓝 σ) ∧
        ∀ n, nextCoord N sys.η y i.val (s' n) * nextCoord N sys.η y i.val (s' (n + 1)) < 0 := by
    intro i s hs_in hs_mono hs_lim hs_sign
    refine ⟨?_, ?_⟩
    · have hcont := (hy.contDiffOn_coord i).continuousOn
      have hprod_lim : Tendsto (fun n ↦ y i (s n) * y i (s (n + 1))) atTop
          (𝓝 (y i σ * y i σ)) :=
        ((hcont σ hσ_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
            (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hs_in n)))).mul
          ((hcont σ hσ_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (hs_lim.comp (tendsto_add_atTop_nat 1))
              (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hs_in (n + 1)))))
      have hle0 : y i σ * y i σ ≤ 0 :=
        le_of_tendsto hprod_lim (Eventually.of_forall fun n ↦ (hs_sign n).le)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq (y i σ)]) (sq_nonneg _))
    · have hdiff_i : ∀ u ∈ Ioo a b, HasDerivAt (y i)
          (rescaledCoeffC sys J x a i u * nextCoord N sys.η y i.val u) u := by
        intro u hu
        have hd := hy.hasDerivWithinAt i u (Ioo_subset_Icc_self hu)
        dsimp only [linSys] at hd; rw [linearizedCyclicDDE_f_def] at hd
        exact hd.hasDerivAt (Icc_mem_nhds hu.1 hu.2)
      have hex_mid : ∀ n : ℕ, ∃ w : ℝ, w ∈ Ioo a b ∧
          ((s n < w ∧ w < s (n + 1)) ∨ (s (n + 1) < w ∧ w < s n)) ∧
          ((s n < s (n + 1) ∧
            0 < (rescaledCoeffC sys J x a i w * nextCoord N sys.η y i.val w) * y i (s (n + 1))) ∨
           (s (n + 1) < s n ∧
            0 < (rescaledCoeffC sys J x a i w * nextCoord N sys.η y i.val w) * y i (s n))) := by
        intro n
        have hne : s n ≠ s (n + 1) := hs_mono.elim (fun h ↦ (h (Nat.lt_add_one n)).ne)
          (fun h ↦ (h (Nat.lt_add_one n)).ne')
        exact exists_mid_deriv_mul_pos (hs_in n) (hs_in (n + 1)) hne
          (hy.contDiffOn_coord i).continuousOn hdiff_i (hs_sign n)
      choose s' hs'_in hs'_btw hs'_sign using hex_mid
      have hs'_mono : StrictMono s' ∨ StrictAnti s' := by
        rcases hs_mono with hsm | hsa
        · left; refine strictMono_nat_of_lt_succ fun n ↦ ?_
          have h1 : s' n < s (n + 1) := (hs'_btw n).elim (fun h ↦ h.2)
            (fun h ↦ absurd (h.1.trans h.2) (not_lt_of_gt (hsm (Nat.lt_add_one n))))
          have h2 : s (n + 1) < s' (n + 1) := (hs'_btw (n + 1)).elim (fun h ↦ h.1)
            (fun h ↦ absurd (h.1.trans h.2) (not_lt_of_gt (hsm (Nat.lt_add_one (n + 1)))))
          exact h1.trans h2
        · right; refine strictAnti_nat_of_succ_lt fun n ↦ ?_
          have h1 : s' (n + 1) < s (n + 1) := (hs'_btw (n + 1)).elim
            (fun h ↦ absurd (h.1.trans h.2) (not_lt_of_gt (hsa (Nat.lt_add_one (n + 1)))))
            (fun h ↦ h.2)
          have h2 : s (n + 1) < s' n := (hs'_btw n).elim
            (fun h ↦ absurd (h.1.trans h.2) (not_lt_of_gt (hsa (Nat.lt_add_one n))))
            (fun h ↦ h.1)
          exact h1.trans h2
      have hs'_lim : Tendsto s' atTop (𝓝 σ) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n ↦ min (s n) (s (n + 1))) (h := fun n ↦ max (s n) (s (n + 1)))
          (by simpa using hs_lim.min (hs_lim.comp (tendsto_add_atTop_nat 1)))
          (by simpa using hs_lim.max (hs_lim.comp (tendsto_add_atTop_nat 1)))
          (fun n ↦ (hs'_btw n).elim (fun h ↦ (min_le_left _ _).trans h.1.le)
            (fun h ↦ (min_le_right _ _).trans h.1.le))
          (fun n ↦ (hs'_btw n).elim (fun h ↦ h.2.le.trans (le_max_right _ _))
            (fun h ↦ h.2.le.trans (le_max_left _ _)))
      refine ⟨s', hs'_in, hs'_mono, hs'_lim, fun n ↦ ?_⟩
      set c₀ := rescaledCoeffC sys J x a i (s' n)
      set c₁ := rescaledCoeffC sys J x a i (s' (n + 1))
      set v₀ := nextCoord N sys.η y i.val (s' n)
      set v₁ := nextCoord N sys.η y i.val (s' (n + 1))
      have hd_neg : (c₀ * v₀) * (c₁ * v₁) < 0 := by
        rcases hs_mono with hsm | hsa
        · have hs0 := (hs'_sign n).resolve_right
            (fun h ↦ not_lt_of_gt (hsm (Nat.lt_add_one n)) h.1)
          have hs1 := (hs'_sign (n + 1)).resolve_right
            (fun h ↦ not_lt_of_gt (hsm (Nat.lt_add_one (n + 1))) h.1)
          have h12 := mul_neg_of_mul_pos_of_mul_neg hs0.2 (hs_sign (n + 1))
          have h' := mul_neg_of_mul_pos_of_mul_neg hs1.2 (show y i (s (n + 2)) * (c₀ * v₀) < 0 by
            linarith [mul_comm (c₀ * v₀) (y i (s (n + 2)))])
          linarith [mul_comm (c₀ * v₀) (c₁ * v₁)]
        · have hs0 := (hs'_sign n).resolve_left
            (fun h ↦ not_lt_of_gt (hsa (Nat.lt_add_one n)) h.1)
          have hs1 := (hs'_sign (n + 1)).resolve_left
            (fun h ↦ not_lt_of_gt (hsa (Nat.lt_add_one (n + 1))) h.1)
          have h12 := mul_neg_of_mul_pos_of_mul_neg hs0.2 (hs_sign n)
          have h' := mul_neg_of_mul_pos_of_mul_neg hs1.2 (show y i (s (n + 1)) * (c₀ * v₀) < 0 by
            linarith [mul_comm (c₀ * v₀) (y i (s (n + 1)))])
          linarith [mul_comm (c₀ * v₀) (c₁ * v₁)]
      have hc_same_sign : 0 < c₀ * c₁ := by
        by_cases hi : i.val < N
        · exact mul_pos (rescaledCoeffC_pos sys J hf1 hf2 x a hi _)
            (rescaledCoeffC_pos sys J hf1 hf2 x a hi _)
        · have hi_eq : i = Fin.last N := by ext; dsimp; omega
          subst hi_eq
          have hpos := mul_pos (delta_mul_rescaledCoeffC_pos sys J hf1 hf2 x a (s' n))
            (delta_mul_rescaledCoeffC_pos sys J hf1 hf2 x a (s' (n + 1)))
          have hδsq : sys.δ ^ 2 = 1 := by rcases hf2.1 with h | h <;> simp [h]
          have heq : (sys.δ * c₀) * (sys.δ * c₁) = sys.δ ^ 2 * (c₀ * c₁) := by ring
          rw [heq, hδsq, one_mul] at hpos; exact hpos
      have hprod := mul_neg_of_neg_of_pos hd_neg hc_same_sign
      have heq : ((c₀ * v₀) * (c₁ * v₁)) * (c₀ * c₁) = (c₀ * c₁) ^ 2 * (v₀ * v₁) := by ring
      rw [heq] at hprod
      by_contra hnonneg; push Not at hnonneg
      exact not_lt_of_ge (mul_nonneg (sq_nonneg _) hnonneg) hprod
  have hind : ∀ k : ℕ, ∀ hk : k ≤ N,
      ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo a b) ∧ (StrictMono s ∨ StrictAnti s) ∧
        Tendsto s atTop (𝓝 σ) ∧
        ∀ n, y ⟨k, Nat.lt_succ_of_le hk⟩ (s n) *
          y ⟨k, Nat.lt_succ_of_le hk⟩ (s (n + 1)) < 0 := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨t₀, ht₀_in, ht₀_mono, ht₀_lim,
        fun n ↦ (hy_sign_eq 0 (t₀ n) (t₀ (n + 1))).mpr (ht₀_sign n)⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, hs_in, hs_mono, hs_lim, hs_sign⟩ := ih (by omega)
      obtain ⟨_, s', hs'_in, hs'_mono, hs'_lim, hs'_next⟩ :=
        hmvt_step ⟨k, by omega⟩ s hs_in hs_mono hs_lim hs_sign
      refine ⟨s', hs'_in, hs'_mono, hs'_lim, fun n ↦ ?_⟩
      have hnext := hs'_next n
      rw [nextCoord_of_lt _ _ (by omega : k < N), nextCoord_of_lt _ _ (by omega : k < N),
        coord_of_le _ hk, coord_of_le _ hk] at hnext
      exact hnext
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨s, hs_in, hs_mono, hs_lim, hs_sign⟩ := hind i.val (Nat.le_of_lt_succ i.isLt)
    exact (hy_zero_iff i σ).mp (hmvt_step i s hs_in hs_mono hs_lim hs_sign).1
  · obtain ⟨s, hs_in, hs_mono, hs_lim, hs_sign⟩ := hind N le_rfl
    obtain ⟨_, w, hw_in, hw_mono, hw_lim, hw_next⟩ :=
      hmvt_step (Fin.last N) s hs_in hs_mono hs_lim hs_sign
    refine ⟨w, hw_in, hw_mono, hw_lim, fun n ↦ ?_⟩
    have hnext := hw_next n
    simp only [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)] at hnext
    exact (hy_sign_eq 0 (sys.η (w n)) (sys.η (w (n + 1)))).mp hnext

/-- Helper extracting an interior subinterval $(a, b) \subseteq I$ and shifted sequence for
`IsInfiniteOscillationPoint r I x σ` with $\sigma > \inf I$. -/
private lemma exists_iop_subinterval {N : ℕ} {r : ℝ} {I : Set ℝ} {x : Fin (N + 1) → ℝ → ℝ}
    {σ : ℝ} (hI_ord : I.OrdConnected) (hiop : IsInfiniteOscillationPoint r I x σ)
    (hσ_gt : ∃ s ∈ I, s < σ) :
    ∃ (a b : ℝ) (t' : ℕ → ℝ), a < b ∧ Icc a b ⊆ I ∧ σ ∈ Icc a b ∧
      (∀ n, t' n ∈ Ioo a b) ∧ (StrictMono t' ∨ StrictAnti t') ∧
      Tendsto t' atTop (𝓝 σ) ∧ ∀ n, x 0 (t' n) * x 0 (t' (n + 1)) < 0 := by
  obtain ⟨s₀, hs₀I, hs₀_lt⟩ := hσ_gt
  obtain ⟨hσI, t, htI, ht_mono, ht_lim, ht_sign⟩ := hiop
  rcases ht_mono with htm | hta
  · have hlt_σ : ∀ n, t n < σ := fun n ↦ (htm (Nat.lt_add_one n)).trans_le
      (ge_of_tendsto ht_lim (eventually_atTop.mpr ⟨n + 1, fun m hm ↦ htm.monotone hm⟩))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht_lim.eventually (Ioi_mem_nhds hs₀_lt))
    have hshift : StrictMono (fun n : ℕ ↦ n + K) := strictMono_nat_of_lt_succ fun n ↦ by omega
    refine ⟨s₀, σ, fun n ↦ t (n + K), hs₀_lt, ?_, right_mem_Icc.mpr hs₀_lt.le,
      fun n ↦ ⟨hK (n + K) (Nat.le_add_left K n), hlt_σ (n + K)⟩, Or.inl (htm.comp hshift),
      ht_lim.comp (tendsto_add_atTop_nat K),
      fun n ↦ by simpa [Nat.add_right_comm] using ht_sign (n + K)⟩
    have := hI_ord.uIcc_subset hs₀I hσI; rwa [uIcc_of_le hs₀_lt.le] at this
  · have hgt_σ : ∀ n, σ < t n := fun n ↦
      (le_of_tendsto ht_lim (eventually_atTop.mpr ⟨n + 1, fun m hm ↦ hta.antitone hm⟩)).trans_lt
        (hta (Nat.lt_add_one n))
    obtain ⟨u₀, hu₀I, hu₀_mem⟩ := htI 0
    have ht0I : t 0 ∈ I := by
      have hsub := hI_ord.uIcc_subset hσI hu₀I
      rw [uIcc_of_le ((hgt_σ 0).le.trans hu₀_mem.2)] at hsub
      exact hsub ⟨(hgt_σ 0).le, hu₀_mem.2⟩
    have hshift : StrictMono (fun n : ℕ ↦ n + 1) := strictMono_nat_of_lt_succ fun n ↦ by omega
    refine ⟨s₀, t 0, fun n ↦ t (n + 1), hs₀_lt.trans (hgt_σ 0), ?_, ⟨hs₀_lt.le, (hgt_σ 0).le⟩,
      fun n ↦ ⟨hs₀_lt.trans (hgt_σ (n + 1)), hta (Nat.succ_pos n)⟩,
      Or.inr (fun _ _ h ↦ hta (hshift h)),
      ht_lim.comp (tendsto_add_atTop_nat 1),
      fun n ↦ by simpa [Nat.add_right_comm] using ht_sign (n + 1)⟩
    have := hI_ord.uIcc_subset hs₀I ht0I; rwa [uIcc_of_le (hs₀_lt.trans (hgt_σ 0)).le] at this

/-- Lemma 3.7(i): if $\sigma$ is an infinite oscillation point of a solution
$x$ on $I$ with $\sigma > \inf I$, then $x(\sigma) = 0 \in \mathbb{R}^{N+1}$. -/
theorem eq_zero_of_isInfiniteOscillationPoint {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x) {σ : ℝ}
    (hiop : IsInfiniteOscillationPoint sys.r I x σ) (hσ_gt : ∃ s ∈ I, s < σ) :
    ∀ i : Fin (N + 1), x i σ = 0 := by
  obtain ⟨a, b, t', hab, hsub, hσ_mem, ht'_in, ht'_mono, ht'_lim, ht'_sign⟩ :=
    exists_iop_subinterval hx.interval_ordConnected hiop hσ_gt
  exact (iop_linear_step hf1 hf2 hdelay hx hab hsub hσ_mem ht'_in ht'_mono ht'_lim ht'_sign).1

/-- Lemma 3.7(ii): if $\sigma$ is an infinite oscillation point of a solution
$x$ on $I$ and $\eta(\sigma) \in I$, then $\eta(\sigma)$ is also an infinite oscillation point
of $x$ on $I$. -/
theorem isInfiniteOscillationPoint_eta {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x) {σ : ℝ}
    (hiop : IsInfiniteOscillationPoint sys.r I x σ) (hησ : sys.η σ ∈ I) :
    IsInfiniteOscillationPoint sys.r I x (sys.η σ) := by
  have hη_lt : sys.η σ < σ := by
    have hd := (hdelay.2.2.2 σ).1; rw [CyclicDDE.delay_def] at hd; linarith
  obtain ⟨a, b, t', hab, hsub, hσ_mem, ht'_in, ht'_mono, ht'_lim, ht'_sign⟩ :=
    exists_iop_subinterval hx.interval_ordConnected hiop ⟨sys.η σ, hησ, hη_lt⟩
  obtain ⟨_, w, hw_in, hw_mono, hw_lim, hw_sign⟩ :=
    iop_linear_step hf1 hf2 hdelay hx hab hsub hσ_mem ht'_in ht'_mono ht'_lim ht'_sign
  refine ⟨hησ, fun n ↦ sys.η (w n), fun n ↦ ?_, ?_,
    hdelay.2.1.continuousAt.tendsto.comp hw_lim, hw_sign⟩
  · refine ⟨w n, hsub (Ioo_subset_Icc_self (hw_in n)), ?_⟩
    have hd := hdelay.2.2.2 (w n)
    rw [CyclicDDE.delay_def] at hd
    exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  · rcases hw_mono with hwm | hwa
    · exact Or.inl (hdelay.2.2.1.comp hwm)
    · exact Or.inr (hdelay.2.2.1.comp_strictAnti hwa)

end InfiniteOscillationPoints

/-! ### Linear boundedness in the autonomous case (Remark 3.8) -/

section AutonomousLinearBound

/-- Remark 3.8: if `sys` is autonomous ($f^i(t_1, u, v) = f^i(t_2, u, v)$ for all $t_1, t_2$),
then standing hypotheses `(H_1)` and `(H_2)` imply `(H_4)` (`CyclicDDE.IsLinearlyBounded`). -/
theorem isLinearlyBounded_of_autonomous {N : ℕ} {sys : CyclicDDE N}
    (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (haut : ∀ (i : Fin (N + 1)) (t₁ t₂ u v : ℝ), sys.f i t₁ u v = sys.f i t₂ u v) :
    sys.IsLinearlyBounded := by
  intro M hM
  let K : Set (ℝ × ℝ) := Icc (-M) M ×ˢ Icc (-M) M
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hex_Ci : ∀ i : Fin (N + 1), ∃ Ci > 0, ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M,
      |deriv (fun u' ↦ sys.f i 0 u' v) u| ≤ Ci ∧
      |deriv (fun v' ↦ sys.f i 0 u v') v| ≤ Ci := by
    intro i
    obtain ⟨p₁, _, hp₁⟩ := hK_comp.exists_isMaxOn hK_ne
      (continuous_abs.comp ((hf1 i).2.2.2.1.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))).continuousOn
    obtain ⟨p₂, _, hp₂⟩ := hK_comp.exists_isMaxOn hK_ne
      (continuous_abs.comp ((hf1 i).2.2.2.2.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))).continuousOn
    let M₁ := |deriv (fun u' ↦ sys.f i 0 u' p₁.2) p₁.1|
    let M₂ := |deriv (fun v' ↦ sys.f i 0 p₂.1 v') p₂.2|
    refine ⟨1 + max M₁ M₂, by positivity, fun u hu v hv ↦ ⟨?_, ?_⟩⟩
    · have h1 : |deriv (fun u' ↦ sys.f i 0 u' v) u| ≤ M₁ := hp₁ (show (u, v) ∈ K from ⟨hu, hv⟩)
      linarith [le_max_left M₁ M₂]
    · have h2 : |deriv (fun v' ↦ sys.f i 0 u v') v| ≤ M₂ := hp₂ (show (u, v) ∈ K from ⟨hu, hv⟩)
      linarith [le_max_right M₁ M₂]
  choose Ci hCi_pos hCi_bound using hex_Ci
  let C : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty Ci
  have hCi_le : ∀ i, Ci i ≤ C := fun i ↦ by
    have := Finset.le_sup' Ci (Finset.mem_univ i); dsimp only [C]; linarith
  refine ⟨C, lt_of_lt_of_le (hCi_pos 0) (hCi_le 0), fun i t u v hu hv ↦ ?_⟩
  have hu_mem : u ∈ Icc (-M) M := abs_le.mp hu
  have hv_mem : v ∈ Icc (-M) M := abs_le.mp hv
  have h0_mem : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, by linarith⟩
  have hbound_u : |sys.f i 0 u v - sys.f i 0 0 v| ≤ Ci i * |u| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u' ↦ sys.f i 0 u' v) (f' := fun u' ↦ deriv (fun u'' ↦ sys.f i 0 u'' v) u')
      (s := Icc (-M) M) (C := Ci i)
      (fun u' _ ↦ ((hf1 i).2.1 0 u' v).hasDerivAt.hasDerivWithinAt)
      (fun u' hu' ↦ by rw [Real.norm_eq_abs]; exact (hCi_bound i u' hu' v hv_mem).1)
      (convex_Icc (-M) M) h0_mem hu_mem
  have hbound_v : |sys.f i 0 0 v - sys.f i 0 0 0| ≤ Ci i * |v| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v' ↦ sys.f i 0 0 v') (f' := fun v' ↦ deriv (fun v'' ↦ sys.f i 0 0 v'') v')
      (s := Icc (-M) M) (C := Ci i)
      (fun v' _ ↦ ((hf1 i).2.2.1 0 0 v').hasDerivAt.hasDerivWithinAt)
      (fun v' hv' ↦ by rw [Real.norm_eq_abs]; exact (hCi_bound i 0 h0_mem v' hv').2)
      (convex_Icc (-M) M) h0_mem hv_mem
  rw [haut i t 0 u v]
  calc |sys.f i 0 u v|
      = |(sys.f i 0 u v - sys.f i 0 0 v) + (sys.f i 0 0 v - sys.f i 0 0 0)| := by
        rw [f_zero_zero hf1 hf2 i 0, sub_zero, sub_add_cancel]
    _ ≤ |sys.f i 0 u v - sys.f i 0 0 v| + |sys.f i 0 0 v - sys.f i 0 0 0| := abs_add_le _ _
    _ ≤ Ci i * |u| + Ci i * |v| := add_le_add hbound_u hbound_v
    _ = Ci i * (|u| + |v|) := by ring
    _ ≤ C * (|u| + |v|) := mul_le_mul_of_nonneg_right (hCi_le i) (by positivity)

end AutonomousLinearBound

/-! ### Backwards boundedness and backward delay orbit divergence -/

section BackwardsBounded

/-- A trajectory $x : \{0, \dots, N\} \to \mathbb{R} \to \mathbb{R}$ is *backwards-bounded* if
there exist $T \in \mathbb{R}$ and $M > 0$ such that $|x^i(t)| \le M$ for all $t \le T$ and all
$i \in \{0, \dots, N\}$. -/
def IsBackwardsBounded {N : ℕ} (x : Fin (N + 1) → ℝ → ℝ) : Prop :=
  ∃ T : ℝ, ∃ M > 0, ∀ (i : Fin (N + 1)) (t : ℝ), t ≤ T → |x i t| ≤ M

/-- Characterization of `IsBackwardsBounded`. -/
lemma isBackwardsBounded_iff {N : ℕ} {x : Fin (N + 1) → ℝ → ℝ} :
    IsBackwardsBounded x ↔
      ∃ T : ℝ, ∃ M > 0, ∀ (i : Fin (N + 1)) (t : ℝ), t ≤ T → |x i t| ≤ M := Iff.rfl

/-- A continuous backwards-bounded trajectory is bounded on $(-\infty, T']$ for every
$T' \in \mathbb{R}$. -/
lemma IsBackwardsBounded.exists_bound_le {N : ℕ} {x : Fin (N + 1) → ℝ → ℝ}
    (hcont : ∀ i : Fin (N + 1), Continuous (x i))
    (hbdd : IsBackwardsBounded x) (T' : ℝ) :
    ∃ M > 0, ∀ (i : Fin (N + 1)) (t : ℝ), t ≤ T' → |x i t| ≤ M := by
  obtain ⟨T, M₀, hM₀_pos, hM₀⟩ := hbdd
  have hex_i : ∀ i : Fin (N + 1), ∃ Mi > 0, ∀ t ∈ Icc T (max T T'), |x i t| ≤ Mi := by
    intro i
    obtain ⟨w, _, hw⟩ := isCompact_Icc.exists_isMaxOn
      ⟨T, left_mem_Icc.mpr (le_max_left T T')⟩ (continuous_abs.comp (hcont i)).continuousOn
    refine ⟨1 + |x i w|, by positivity, fun t ht ↦ ?_⟩
    have hwt : |x i t| ≤ |x i w| := hw ht; linarith
  choose Mi hMi_pos hMi using hex_i
  let S := Finset.univ.sup' Finset.univ_nonempty Mi
  have hS_pos : 0 < S := (hMi_pos 0).trans_le (Finset.le_sup' Mi (Finset.mem_univ 0))
  refine ⟨M₀ + S, by positivity, fun i t ht ↦ ?_⟩
  rcases le_or_gt t T with htT | hTt
  · linarith [hM₀ i t htT]
  · have hle : Mi i ≤ S := Finset.le_sup' Mi (Finset.mem_univ i)
    linarith [hMi i t ⟨hTt.le, ht.trans (le_max_right T T')⟩]

/-- Under `(H_3)`, the backward delay orbit $\eta^k(\sigma)$ diverges to $-\infty$ as
$k \to \infty$. -/
lemma tendsto_eta_iterate_atBot {N : ℕ} {sys : CyclicDDE N}
    (hdelay : sys.IsValidDelay) (σ : ℝ) :
    Tendsto (fun k ↦ sys.η^[k] σ) atTop atBot := by
  have hη_lt : ∀ s : ℝ, sys.η s < s := fun s ↦ by
    have hd := (hdelay.2.2.2 s).1; rw [CyclicDDE.delay_def] at hd; linarith
  have hanti : Antitone (fun k ↦ sys.η^[k] σ) :=
    antitone_nat_of_succ_le fun k ↦ by rw [Function.iterate_succ_apply']; exact (hη_lt _).le
  by_contra hnot
  rw [tendsto_atTop_atBot] at hnot; push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  have hbdd : BddBelow (range fun k ↦ sys.η^[k] σ) := ⟨B, by
    rintro _ ⟨k, rfl⟩; obtain ⟨m, hkm, hBm⟩ := hB k; exact hBm.le.trans (hanti hkm)⟩
  set L := ⨅ k, sys.η^[k] σ
  have hlim : Tendsto (fun k ↦ sys.η^[k] σ) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hlim_succ : Tendsto (fun k ↦ sys.η^[k + 1] σ) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hlim_eta : Tendsto (fun k ↦ sys.η (sys.η^[k] σ)) atTop (𝓝 (sys.η L)) :=
    hdelay.2.1.continuousAt.tendsto.comp hlim
  simp_rw [← Function.iterate_succ_apply'] at hlim_eta
  have heq : sys.η L = L := tendsto_nhds_unique hlim_eta hlim_succ
  have hltL : sys.η L < L := hη_lt L
  rw [heq] at hltL; exact lt_irrefl L hltL

end BackwardsBounded

end Papers.arxiv_2502_03648
