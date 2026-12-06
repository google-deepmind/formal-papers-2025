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
public import Papers.arxiv_2502_03648.LinearReduction

import Papers.arxiv_2502_03648.RegularityFiniteness
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Linear Dynamics and Sign-Change Helpers

Supporting lemmas for monotonicity, strict dropping, and regularization of the discrete Lyapunov
functional along solutions of unidirectional cyclic DDEs: interval restriction, parity of
sign-change counts from boundary signs, MVT forward/backward sign propagation, greedy
right-to-left discrete alternating sequences (`\eqref{eq:theta-choice}`), and continuity of the
solution segment map $t \mapsto x_t$.

## Main declarations

- `isSolOn_Icc_of_ordConnected`: restriction of a solution on an order-connected interval $I$
  to any closed subinterval $[a, b] \subseteq I$ ($a < b$).
- `signChanges_eq_zero_of_nonneg_or_nonpos`: $\mathrm{sc}(\varphi, A) = 0$ when $\varphi$ has
  constant weak sign on $A$.
- `odd_or_even_of_boundary_sign`, `lyapunovV_lt_of_succ_le_and_parity`: boundary sign parity and
  strict jump of $V$.
- `sign_backwards_of_end_zero`, `sign_forwards_of_start_zero`: MVT sign propagation along the
  linearized cyclic ODE system.
- `exists_greedy_discrete_altSeq`: greedy discrete alternating sequence (`\eqref{eq:theta-choice}`).
- `continuousOn_segment_Icc`, `continuousOn_segment_of_isSolOn`: continuity of $t \mapsto x_t$.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section Helpers

/-- Restriction of a solution on an order-connected set $I$ to a closed subinterval $[a, b]
\subseteq I$ with $a < b$. -/
lemma isSolOn_Icc_of_ordConnected {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSolOn sys I x) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    IsSolOn sys (Icc a b) x := by
  have hsub : Icc a b ⊆ I := hx.interval_ordConnected.out ha hb
  refine ⟨ordConnected_Icc, ?_, ?_, ?_, ?_⟩
  · rw [interior_Icc]
    exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  · exact hx.continuousOn_coord0.mono fun s ⟨t, ht, hs⟩ ↦ ⟨t, hsub ht, hs⟩
  · exact fun i ↦ (hx.contDiffOn_coord i).mono hsub
  · exact fun i t ht ↦ (hx.hasDerivWithinAt i t (hsub ht)).mono hsub

/-- If $\varphi$ has constant weak sign ($\varphi \ge 0$ or $\varphi \le 0$) on $A$, then
$\mathrm{sc}(\varphi, A) = 0$. -/
lemma signChanges_eq_zero_of_nonneg_or_nonpos {φ : ℝ → ℝ} {A : Set ℝ}
    (h : (∀ x ∈ A, 0 ≤ φ x) ∨ (∀ x ∈ A, φ x ≤ 0)) :
    signChanges φ A = 0 := by
  rw [signChanges_eq_zero_iff]
  intro x hx y hy _
  rcases h with hpos | hneg
  · exact mul_nonneg (hpos x hx) (hpos y hy)
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg x hx) (hneg y hy)

/-- Sign relation between endpoints of a finite alternating sequence `IsAltSeq φ A m θ` of
length $m \ge 1$: the product $\varphi(\theta_m)\varphi(\theta_0)$ is strictly negative when
`Odd m` and strictly positive when `Even m`. -/
lemma altSeq_endpoint_sign {φ : ℝ → ℝ} {A : Set ℝ} :
    ∀ {m : ℕ} (_ : 1 ≤ m) {θ : Fin (m + 1) → ℝ}, IsAltSeq φ A m θ →
      (Even m → 0 < φ (θ (Fin.last m)) * φ (θ 0)) ∧
      (Odd m → φ (θ (Fin.last m)) * φ (θ 0) < 0)
  | 0, hm, _, _ => by omega
  | 1, _, θ, halt => by
    refine ⟨fun heven ↦ absurd heven (by decide), fun _ ↦ ?_⟩
    simpa [Fin.last] using halt.2.2 0
  | m + 2, _, θ, halt => by
    let θ' : Fin (m + 2) → ℝ := fun i ↦ θ i.castSucc
    have halt' : IsAltSeq φ A (m + 1) θ' :=
      ⟨fun i ↦ halt.1 i.castSucc, fun i ↦ halt.2.1 i.castSucc, fun i ↦ halt.2.2 i.castSucc⟩
    have ih := altSeq_endpoint_sign (by omega : 1 ≤ m + 1) halt'
    have hstep : φ (θ (Fin.last (m + 2))) * φ (θ' (Fin.last (m + 1))) < 0 := by
      simpa [θ', Fin.succ_last] using halt.2.2 (Fin.last (m + 1))
    have hmid_ne : φ (θ' (Fin.last (m + 1))) ≠ 0 :=
      halt'.ne_zero (by omega : 1 ≤ m + 1) (Fin.last (m + 1))
    have hsq : 0 < φ (θ' (Fin.last (m + 1))) ^ 2 := sq_pos_of_ne_zero hmid_ne
    have hid : (φ (θ (Fin.last (m + 2))) * φ (θ' (Fin.last (m + 1)))) *
        (φ (θ' (Fin.last (m + 1))) * φ (θ' 0)) =
        φ (θ' (Fin.last (m + 1))) ^ 2 * (φ (θ (Fin.last (m + 2))) * φ (θ 0)) := by
      dsimp [θ']; ring
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · have hodd_m : Odd (m + 1) := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hm := mul_pos_of_neg_of_neg hstep (ih.2 hodd_m)
      rw [hid] at hm
      exact pos_of_mul_pos_right hm hsq.le
    · have heven_m : Even (m + 1) := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hm := mul_neg_of_neg_of_pos hstep (ih.1 heven_m)
      rw [hid] at hm
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg hsq.le hge) hm

/-- Boundary parity lemma: if $a \le x \le b$ for all $x \in A$, $\varphi(a) \ne 0$,
$\varphi(b) \ne 0$, $\mathrm{sc}(\varphi, A) = m$, and $\delta \in \{1, -1\}$ satisfies
$\delta \varphi(b)\varphi(a) < 0$, then $(\delta = 1 \wedge \mathrm{Odd}\,m) \vee
(\delta = -1 \wedge \mathrm{Even}\,m)$. -/
lemma odd_or_even_of_boundary_sign {δ a b : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {φ : ℝ → ℝ} {A : Set ℝ} (haA : a ∈ A) (hbA : b ∈ A)
    (hA_bounds : ∀ x ∈ A, a ≤ x ∧ x ≤ b)
    (hbound : δ * φ b * φ a < 0) {m : ℕ} (hm : signChanges φ A = m) :
    (δ = 1 ∧ Odd m) ∨ (δ = -1 ∧ Even m) := by
  have ha_ne : φ a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hbound; exact lt_irrefl 0 hbound
  have hb_ne : φ b ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hbound; exact lt_irrefl 0 hbound
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero, signChanges_eq_zero_iff] at hm
    have hba_nonneg : 0 ≤ φ b * φ a := by
      rcases eq_or_lt_of_le (hA_bounds b hbA).1 with rfl | hab
      · exact mul_self_nonneg _
      · rw [mul_comm]; exact hm a haA b hbA hab
    rcases hδ with rfl | rfl
    · linarith
    · exact Or.inr ⟨rfl, Even.zero⟩
  · obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges (k := m) hm_pos
      (by rw [hm])
    have hθ0_le : θ 0 ≤ b := (hA_bounds (θ 0) (halt.1 0)).2
    have ha_le_θm : a ≤ θ (Fin.last m) := (hA_bounds (θ (Fin.last m)) (halt.1 (Fin.last m))).1
    have hsame_top : 0 < φ (θ 0) * φ b := by
      rcases eq_or_lt_of_le hθ0_le with heq | hlt
      · rw [heq]; exact mul_self_pos.mpr hb_ne
      · by_contra hle; push Not at hle
        have hneg : φ (θ 0) * φ b < 0 :=
          lt_of_le_of_ne hle (mul_ne_zero (halt.ne_zero hm_pos 0) hb_ne)
        let θ' : Fin (m + 2) → ℝ := Fin.cons b θ
        have halt' : IsAltSeq φ A (m + 1) θ' := by
          refine ⟨fun i ↦ Fin.cases hbA halt.1 i, fun i ↦ ?_, fun i ↦ ?_⟩
          · refine Fin.cases ?_ (fun j ↦ halt.2.1 j) i
            simpa [θ'] using hlt
          · refine Fin.cases ?_ (fun j ↦ halt.2.2 j) i
            simpa [θ'] using hneg
        have hle_top : ((m + 1 : ℕ) : ℕ∞) ≤ signChanges φ A :=
          natCast_le_signChanges_of_isAltSeq halt'
        rw [hm] at hle_top
        exact not_lt_of_ge (Nat.cast_le.mp hle_top) (Nat.lt_succ_self m)
    have hsame_bot : 0 < φ a * φ (θ (Fin.last m)) := by
      rcases eq_or_lt_of_le ha_le_θm with heq | hlt
      · rw [← heq]; exact mul_self_pos.mpr ha_ne
      · by_contra hle; push Not at hle
        have hneg : φ a * φ (θ (Fin.last m)) < 0 :=
          lt_of_le_of_ne hle (mul_ne_zero ha_ne (halt.ne_zero hm_pos (Fin.last m)))
        let θ' : Fin (m + 2) → ℝ := Fin.snoc θ a
        have halt' : IsAltSeq φ A (m + 1) θ' := by
          refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [θ'] using haA
            · simpa [θ'] using halt.1 j
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [θ'] using hlt
            · simp only [θ', Fin.succ_castSucc, Fin.snoc_castSucc]
              exact halt.2.1 j
          · refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [θ'] using hneg
            · simp only [θ', Fin.succ_castSucc, Fin.snoc_castSucc]
              exact halt.2.2 j
        have hle_top : ((m + 1 : ℕ) : ℕ∞) ≤ signChanges φ A :=
          natCast_le_signChanges_of_isAltSeq halt'
        rw [hm] at hle_top
        exact not_lt_of_ge (Nat.cast_le.mp hle_top) (Nat.lt_succ_self m)
    have hpos_ends : 0 < (φ (θ 0) * φ b) * (φ a * φ (θ (Fin.last m))) :=
      mul_pos hsame_top hsame_bot
    have hsq0 : 0 < φ (θ 0) ^ 2 := sq_pos_of_ne_zero (halt.ne_zero hm_pos 0)
    have hsqm : 0 < φ (θ (Fin.last m)) ^ 2 :=
      sq_pos_of_ne_zero (halt.ne_zero hm_pos (Fin.last m))
    have hend := altSeq_endpoint_sign hm_pos halt
    rcases Nat.even_or_odd m with heven | hodd
    · have hm_pos' := hend.1 heven
      have hprod : 0 < (φ (θ (Fin.last m)) * φ (θ 0)) *
          ((φ (θ 0) * φ b) * (φ a * φ (θ (Fin.last m)))) :=
        mul_pos hm_pos' hpos_ends
      have hid : (φ (θ (Fin.last m)) * φ (θ 0)) *
          ((φ (θ 0) * φ b) * (φ a * φ (θ (Fin.last m)))) =
          (φ (θ 0) ^ 2 * φ (θ (Fin.last m)) ^ 2) * (φ b * φ a) := by ring
      rw [hid] at hprod
      have hba_pos : 0 < φ b * φ a := pos_of_mul_pos_right hprod (mul_pos hsq0 hsqm).le
      rcases hδ with rfl | rfl
      · linarith
      · exact Or.inr ⟨rfl, heven⟩
    · have hm_neg := hend.2 hodd
      have hprod : (φ (θ (Fin.last m)) * φ (θ 0)) *
          ((φ (θ 0) * φ b) * (φ a * φ (θ (Fin.last m)))) < 0 :=
        mul_neg_of_neg_of_pos hm_neg hpos_ends
      have hid : (φ (θ (Fin.last m)) * φ (θ 0)) *
          ((φ (θ 0) * φ b) * (φ a * φ (θ (Fin.last m)))) =
          (φ (θ 0) ^ 2 * φ (θ (Fin.last m)) ^ 2) * (φ b * φ a) := by ring
      rw [hid] at hprod
      have hba_neg : φ b * φ a < 0 := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (mul_nonneg (mul_pos hsq0 hsqm).le hge) hprod
      rcases hδ with rfl | rfl
      · exact Or.inl ⟨rfl, hodd⟩
      · linarith

/-- Strict monotonicity of $V$ from $k$ to $m \ge k + 1$ when $m$ has the favored parity
($\mathrm{Odd}\,m$ for $\delta = 1$, $\mathrm{Even}\,m$ for $\delta = -1$). -/
lemma lyapunovV_lt_of_succ_le_and_parity {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {φ ψ : ℝ → ℝ} {A B : Set ℝ} {k m : ℕ}
    (hk : signChanges φ A = k) (hm : signChanges ψ B = m)
    (hkm : k + 1 ≤ m)
    (hpar : (δ = 1 ∧ Odd m) ∨ (δ = -1 ∧ Even m)) :
    lyapunovV δ φ A < lyapunovV δ ψ B := by
  rcases hpar with ⟨rfl, hodd_m⟩ | ⟨rfl, heven_m⟩
  · simp only [lyapunovV_def, ↓reduceIte, hk, hm, vPlus_coe,
      ite_eq_right (Nat.not_even_iff_odd.mpr hodd_m)]
    rcases Nat.even_or_odd k with heven_k | hodd_k
    · simp only [heven_k, ↓reduceIte]
      exact Nat.cast_lt.mpr (by omega)
    · simp only [Nat.not_even_iff_odd.mpr hodd_k, ↓reduceIte]
      have hne : k + 1 ≠ m := fun h ↦
        (Nat.not_even_iff_odd.mpr hodd_m) (h ▸ Odd.add_one hodd_k)
      exact Nat.cast_lt.mpr (by omega)
  · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [lyapunovV_def, ite_eq_right hne1, hk, hm, vMinus_coe,
      ite_eq_right (Nat.not_odd_iff_even.mpr heven_m)]
    rcases Nat.even_or_odd k with heven_k | hodd_k
    · simp only [Nat.not_odd_iff_even.mpr heven_k, ↓reduceIte]
      have hne : k + 1 ≠ m := fun h ↦
        (Nat.not_odd_iff_even.mpr heven_m) (h ▸ Even.add_one heven_k)
      exact Nat.cast_lt.mpr (by omega)
    · simp only [hodd_k, ↓reduceIte]
      exact Nat.cast_lt.mpr (by omega)

/-- Splitting of $\mathrm{sc}(\varphi, \mathrm{truncKSet}\,a\,N)$ at a point $p \in [a, 0]$ with
$\varphi(p) \ne 0$: $\mathrm{sc}(\varphi, \mathrm{truncKSet}\,a\,N) =
\mathrm{sc}(\varphi, [a, p]) + \mathrm{sc}(\varphi, \mathrm{truncKSet}\,p\,N)$. -/
lemma signChanges_truncKSet_split_Icc {r : ℝ} (N : ℕ) (φ : PhaseSpace r N)
    {a p : ℝ} (hap : a ≤ p) (hp0 : p ≤ 0) (hp_ne : extendByZero r N φ p ≠ 0) :
    signChanges (extendByZero r N φ) (truncKSet a N) =
      signChanges (extendByZero r N φ) (Icc a p) +
        signChanges (extendByZero r N φ) (truncKSet p N) := by
  have hp_mem : p ∈ truncKSet a N := Or.inl ⟨hap, hp0⟩
  have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ) hp_mem hp_ne
  have hL : truncKSet a N ∩ Iic p = Icc a p := by
    ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
    constructor
    · rintro ⟨hx | ⟨k, hk, rfl⟩, hxp⟩
      · exact ⟨hx.1, hxp⟩
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
        linarith
    · intro hx; exact ⟨Or.inl ⟨hx.1, hx.2.trans hp0⟩, hx.2⟩
  have hR : truncKSet a N ∩ Ici p = truncKSet p N := by
    ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici]
    constructor
    · rintro ⟨hx | ⟨k, hk, rfl⟩, hpx⟩
      · exact Or.inl ⟨hpx, hx.2⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro (hx | ⟨k, hk, rfl⟩)
      · exact ⟨Or.inl ⟨hap.trans hx.1, hx.2⟩, hx.1⟩
      · exact ⟨Or.inr ⟨k, hk, rfl⟩, hp0.trans (Nat.cast_nonneg k)⟩
  rw [hL, hR] at hsp
  exact hsp

/-- Splitting of $\mathrm{sc}(\varphi, \mathrm{truncKSet}\,a\,N)$ at an integer node
$m \in \{1, \dots, N\}$ with $\varphi(m) \ne 0$:
$\mathrm{sc}(\varphi, \mathrm{truncKSet}\,a\,N) =
\mathrm{sc}(\varphi, \mathrm{truncKSet}\,a\,m) +
\mathrm{sc}(\varphi, (\text{Nat.cast}) '' [m, N])$. -/
lemma signChanges_truncKSet_split_nat {r a : ℝ} {N m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (φ : PhaseSpace r N)
    (hm_ne : extendByZero r N φ (m : ℝ) ≠ 0) :
    signChanges (extendByZero r N φ) (truncKSet a N) =
      signChanges (extendByZero r N φ) (truncKSet a m) +
        signChanges (extendByZero r N φ) ((fun k : ℕ ↦ (k : ℝ)) '' Icc m N) := by
  have hm_mem : (m : ℝ) ∈ truncKSet a N := Or.inr ⟨m, ⟨hm1, hmN⟩, rfl⟩
  have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ) hm_mem hm_ne
  have hL : truncKSet a N ∩ Iic (m : ℝ) = truncKSet a m := by
    ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
    constructor
    · rintro ⟨hx | ⟨k, hk, rfl⟩, hxm⟩
      · exact Or.inl hx
      · exact Or.inr ⟨k, ⟨hk.1, Nat.cast_le.mp hxm⟩, rfl⟩
    · rintro (hx | ⟨k, hk, rfl⟩)
      · exact ⟨Or.inl hx, hx.2.trans (Nat.cast_nonneg m)⟩
      · exact ⟨Or.inr ⟨k, ⟨hk.1, hk.2.trans hmN⟩, rfl⟩, Nat.cast_le.mpr hk.2⟩
  have hR : truncKSet a N ∩ Ici (m : ℝ) = (fun k : ℕ ↦ (k : ℝ)) '' Icc m N := by
    ext x; simp only [truncKSet_def, mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici]
    constructor
    · rintro ⟨hx | ⟨k, hk, rfl⟩, hmx⟩
      · have hm0 : (m : ℝ) ≤ 0 := hmx.trans hx.2
        have hm_eq0 : m = 0 := Nat.cast_nonpos.mp hm0
        omega
      · exact ⟨k, ⟨Nat.cast_le.mp hmx, hk.2⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Or.inr ⟨k, ⟨hm1.trans hk.1, hk.2⟩, rfl⟩, Nat.cast_le.mpr hk.1⟩
  rw [hL, hR] at hsp
  exact hsp

/-- Backward MVT sign propagation along the linearized cyclic system on $[s_1, s_2)$:
if $y^i(s_2) = 0$ and $y^{i+1}(u)$ has strict sign $\sigma$ on $[s_1, s_2)$, then $y^i(w)$ has
strict sign $-\sigma$ on $[s_1, s_2)$ (for $i < N$) or $-\delta \sigma$ (for $i = N$). -/
lemma sign_backwards_of_end_zero {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hy : IsSolOn (linearizedCyclicDDE sys I x t₀) I y)
    {s₁ s₂ : ℝ} (hsub : Icc s₁ s₂ ⊆ I) (i : Fin (N + 1)) (hyi_end : y i s₂ = 0)
    {σ : ℝ} (hnext : ∀ u ∈ Ico s₁ s₂, 0 < σ * nextCoord N sys.η y i.val u) :
    ∀ w ∈ Ico s₁ s₂,
      0 < (-(if i.val < N then (1 : ℝ) else sys.δ) * σ) * y i w := by
  intro w hw
  have hw2 : w < s₂ := hw.2
  have hsub_w : Icc w s₂ ⊆ I := (Icc_subset_Icc_left hw.1).trans hsub
  let f' : ℝ → ℝ := fun u ↦ rescaledCoeffC sys I x t₀ i u * nextCoord N sys.η y i.val u
  obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (y i) f' hw2
    ((hy.contDiffOn_coord i).continuousOn.mono hsub_w)
    (fun u hu ↦ ((hy.hasDerivWithinAt i u (hsub_w (Ioo_subset_Icc_self hu))).mono
      hsub_w).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  rw [hyi_end, zero_sub] at hξ_eq
  have hξ_Ico : ξ ∈ Ico s₁ s₂ := ⟨hw.1.trans hξ_Ioo.1.le, hξ_Ioo.2⟩
  have hnext_ξ : 0 < σ * nextCoord N sys.η y i.val ξ := hnext ξ hξ_Ico
  have hc_pos : 0 < (if i.val < N then (1 : ℝ) else sys.δ) * rescaledCoeffC sys I x t₀ i ξ := by
    split_ifs with hiN
    · rw [one_mul]
      exact rescaledCoeffC_pos sys I hf1 hf2 x t₀ hiN ξ
    · have hi_eq : i = Fin.last N := Fin.ext (by simp [Fin.last]; omega)
      subst hi_eq
      exact delta_mul_rescaledCoeffC_pos sys I hf1 hf2 x t₀ ξ
  have hsw : 0 < s₂ - w := sub_pos.mpr hw2
  have hprod : 0 < ((if i.val < N then (1 : ℝ) else sys.δ) * rescaledCoeffC sys I x t₀ i ξ) *
      ((σ * nextCoord N sys.η y i.val ξ) * (s₂ - w)) :=
    mul_pos hc_pos (mul_pos hnext_ξ hsw)
  have hneg_y : -y i w = f' ξ * (s₂ - w) := by
    have := congrArg (· * (s₂ - w)) hξ_eq
    field_simp at this ⊢
    linarith
  have hid : ((if i.val < N then (1 : ℝ) else sys.δ) * rescaledCoeffC sys I x t₀ i ξ) *
      ((σ * nextCoord N sys.η y i.val ξ) * (s₂ - w)) =
      (-(if i.val < N then (1 : ℝ) else sys.δ) * σ) * y i w := by
    calc ((if i.val < N then (1 : ℝ) else sys.δ) * rescaledCoeffC sys I x t₀ i ξ) *
          ((σ * nextCoord N sys.η y i.val ξ) * (s₂ - w))
      _ = ((if i.val < N then (1 : ℝ) else sys.δ) * σ) * (f' ξ * (s₂ - w)) := by
          dsimp [f']; ring
      _ = ((if i.val < N then (1 : ℝ) else sys.δ) * σ) * (-y i w) := by rw [← hneg_y]
      _ = (-(if i.val < N then (1 : ℝ) else sys.δ) * σ) * y i w := by ring
  rwa [hid] at hprod

/-- Forward MVT sign propagation along the linearized cyclic system on $(s_1, s_2]$:
if $y^i(s_1) = 0$ and $y^{i+1}(u)$ has strict sign $\sigma$ on $(s_1, s_2]$, then $y^i(w)$ has
strict sign $\sigma$ on $(s_1, s_2]$ (for $i < N$) or $\delta \sigma$ (for $i = N$). -/
lemma sign_forwards_of_start_zero {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ} (hf1 : sys.IsContinuousC1) (hf2 : sys.HasFeedback)
    (hy : IsSolOn (linearizedCyclicDDE sys I x t₀) I y)
    {s₁ s₂ : ℝ} (hsub : Icc s₁ s₂ ⊆ I) (i : Fin (N + 1)) (hyi_start : y i s₁ = 0)
    {σ : ℝ} (hnext : ∀ u ∈ Ioc s₁ s₂, 0 < σ * nextCoord N sys.η y i.val u) :
    ∀ w ∈ Ioc s₁ s₂,
      0 < ((if i.val < N then (1 : ℝ) else sys.δ) * σ) * y i w := by
  intro w hw
  have hw1 : s₁ < w := hw.1
  have hsub_w : Icc s₁ w ⊆ I := (Icc_subset_Icc_right hw.2).trans hsub
  let f' : ℝ → ℝ := fun u ↦ rescaledCoeffC sys I x t₀ i u * nextCoord N sys.η y i.val u
  obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (y i) f' hw1
    ((hy.contDiffOn_coord i).continuousOn.mono hsub_w)
    (fun u hu ↦ ((hy.hasDerivWithinAt i u (hsub_w (Ioo_subset_Icc_self hu))).mono
      hsub_w).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  rw [hyi_start, sub_zero] at hξ_eq
  have hξ_Ioc : ξ ∈ Ioc s₁ s₂ := ⟨hξ_Ioo.1, hξ_Ioo.2.le.trans hw.2⟩
  have hnext_ξ : 0 < σ * nextCoord N sys.η y i.val ξ := hnext ξ hξ_Ioc
  have hc_pos : 0 < (if i.val < N then (1 : ℝ) else sys.δ) * rescaledCoeffC sys I x t₀ i ξ := by
    split_ifs with hiN
    · rw [one_mul]
      exact rescaledCoeffC_pos sys I hf1 hf2 x t₀ hiN ξ
    · have hi_eq : i = Fin.last N := Fin.ext (by simp [Fin.last]; omega)
      subst hi_eq
      exact delta_mul_rescaledCoeffC_pos sys I hf1 hf2 x t₀ ξ
  have hws : 0 < w - s₁ := sub_pos.mpr hw1
  have hprod : 0 < ((if i.val < N then (1 : ℝ) else sys.δ) * rescaledCoeffC sys I x t₀ i ξ) *
      ((σ * nextCoord N sys.η y i.val ξ) * (w - s₁)) :=
    mul_pos hc_pos (mul_pos hnext_ξ hws)
  have hy_eq : y i w = f' ξ * (w - s₁) := by
    have := congrArg (· * (w - s₁)) hξ_eq
    field_simp at this ⊢
    linarith
  have hid : ((if i.val < N then (1 : ℝ) else sys.δ) * rescaledCoeffC sys I x t₀ i ξ) *
      ((σ * nextCoord N sys.η y i.val ξ) * (w - s₁)) =
      ((if i.val < N then (1 : ℝ) else sys.δ) * σ) * y i w := by
    calc ((if i.val < N then (1 : ℝ) else sys.δ) * rescaledCoeffC sys I x t₀ i ξ) *
          ((σ * nextCoord N sys.η y i.val ξ) * (w - s₁))
      _ = ((if i.val < N then (1 : ℝ) else sys.δ) * σ) * (f' ξ * (w - s₁)) := by
          dsimp [f']; ring
      _ = ((if i.val < N then (1 : ℝ) else sys.δ) * σ) * y i w := by rw [← hy_eq]
  rwa [hid] at hprod

/-- If $y^i(s_1) = 0$ and $y^{i+1}(u) = 0$ for all $u \in [s_1, s_2]$, then $y^i(w) = 0$ for
all $w \in [s_1, s_2]$. -/
lemma eq_zero_of_start_zero_and_nextCoord_eq_zero {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hy : IsSolOn (linearizedCyclicDDE sys I x t₀) I y)
    {s₁ s₂ : ℝ} (hs12 : s₁ < s₂) (hsub : Icc s₁ s₂ ⊆ I)
    (i : Fin (N + 1)) (hyi_start : y i s₁ = 0)
    (hnext : ∀ u ∈ Icc s₁ s₂, nextCoord N sys.η y i.val u = 0) :
    ∀ w ∈ Icc s₁ s₂, y i w = 0 := by
  intro w hw
  have hd0 : ∀ u ∈ Icc s₁ s₂, HasDerivWithinAt (y i) 0 (Icc s₁ s₂) u := by
    intro u hu
    have hd := (hy.hasDerivWithinAt i u (hsub hu)).mono hsub
    change HasDerivWithinAt (y i)
      (rescaledCoeffC sys I x t₀ i u * nextCoord N sys.η y i.val u) (Icc s₁ s₂) u at hd
    rw [hnext u hu, mul_zero] at hd
    exact hd
  have hconst := (convex_Icc s₁ s₂).is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hd0 u hu).differentiableWithinAt)
    (fun u hu ↦ by
      ext
      rw [HasFDerivWithinAt.fderivWithin (hd0 u hu) ((uniqueDiffOn_Icc hs12) u hu)]
      simp)
    (left_mem_Icc.mpr hs12.le) hw
  exact hconst.symm.trans hyi_start

/-- Continuity of the solution segment map $t \mapsto x_t \in \mathcal{C}_{\mathbb{K}}$ along
any solution on a closed interval $[a, b]$ ($a < b$). -/
lemma continuousOn_segment_Icc {N : ℕ} {sys : CyclicDDE N} {a b : ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hx : IsSolOn sys (Icc a b) x) :
    ContinuousOn (segment sys.r N x) (Icc a b) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-sys.r) 0
  have hC_compact : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ p.1 + p.2) C
      {w : ℝ | ∃ u ∈ Icc a b, w ∈ Icc (u - sys.r) u} :=
    fun p hp ↦ ⟨p.1, hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ coord N x 0 (p.1 + p.2)) C :=
    hx.continuousOn_coord0.comp (continuous_fst.add continuous_snd).continuousOn hmap
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ coord N x 0 (p.1 + p.2)) C :=
    hC_compact.uniformContinuousOn_of_continuous hcomp_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := hunif (ε / 2) (half_pos hε)
  by_cases hN0 : N = 0
  · refine ⟨δ₀, hδ₀_pos, fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro ⟨θ, hθK⟩
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply]
    have hval_t : (segment sys.r N x t) ⟨θ, hθK⟩ =
        extendByZero sys.r N (segment sys.r N x t) θ :=
      (extendByZero_of_mem _ hθK).symm
    have hval_s : (segment sys.r N x s) ⟨θ, hθK⟩ =
        extendByZero sys.r N (segment sys.r N x s) θ :=
      (extendByZero_of_mem _ hθK).symm
    rw [hval_t, hval_s]
    rcases hθK with hθIcc | ⟨k, hk, rfl⟩
    · rw [segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hθIcc,
        segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc hs) hθIcc]
      have hp_dist : dist (t, θ) (s, θ) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
        exact hdist
      have hlt := hδ₀_spec (t, θ) ⟨ht, hθIcc⟩ (s, θ) ⟨hs, hθIcc⟩ hp_dist
      rw [Real.dist_eq, abs_sub_comm] at hlt
      linarith
    · have hk1 := hk.1
      have hk2 := hk.2
      omega
  · have hex_δk : ∀ k : Finset.Icc 1 N, ∃ δk > 0, ∀ s ∈ Icc a b, dist s t < δk →
        |coord N x k.1 t - coord N x k.1 s| < ε / 2 := by
      intro ⟨k, hk⟩
      have hk_mem : k ∈ Icc 1 N := Finset.mem_Icc.mp hk
      have hcont_k : ContinuousWithinAt (x ⟨k, Nat.lt_succ_of_le hk_mem.2⟩) (Icc a b) t :=
        (hx.contDiffOn_coord ⟨k, Nat.lt_succ_of_le hk_mem.2⟩).continuousOn t ht
      obtain ⟨δk, hδk_pos, hδk_spec⟩ :=
        Metric.continuousWithinAt_iff.mp hcont_k (ε / 2) (half_pos hε)
      refine ⟨δk, hδk_pos, fun s hs hdist ↦ ?_⟩
      rw [coord_of_le _ hk_mem.2, coord_of_le _ hk_mem.2, abs_sub_comm]
      simpa [Real.dist_eq] using hδk_spec hs hdist
    choose δk hδk_pos hδk_spec using hex_δk
    have h_att_ne : (Finset.Icc 1 N).attach.Nonempty :=
      Finset.attach_nonempty_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let δ_disc := (Finset.Icc 1 N).attach.inf' h_att_ne δk
    have hδ_disc_pos : 0 < δ_disc := by
      dsimp [δ_disc]; rw [Finset.lt_inf'_iff]; intro k _; exact hδk_pos k
    refine ⟨min δ₀ δ_disc, lt_min hδ₀_pos hδ_disc_pos, fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro ⟨θ, hθK⟩
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply]
    have hval_t : (segment sys.r N x t) ⟨θ, hθK⟩ =
        extendByZero sys.r N (segment sys.r N x t) θ :=
      (extendByZero_of_mem _ hθK).symm
    have hval_s : (segment sys.r N x s) ⟨θ, hθK⟩ =
        extendByZero sys.r N (segment sys.r N x s) θ :=
      (extendByZero_of_mem _ hθK).symm
    rw [hval_t, hval_s]
    rcases hθK with hθIcc | ⟨k, hk, rfl⟩
    · rw [segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc ht) hθIcc,
        segment_apply_Icc hdelay.1 N (hx.continuousOn_Icc hs) hθIcc]
      have hp_dist : dist (t, θ) (s, θ) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
        exact lt_of_lt_of_le hdist (min_le_left _ _)
      have hlt := hδ₀_spec (t, θ) ⟨ht, hθIcc⟩ (s, θ) ⟨hs, hθIcc⟩ hp_dist
      rw [Real.dist_eq, abs_sub_comm] at hlt
      linarith
    · have hk_fin : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr hk
      rw [segment_apply_nat hdelay.1 N (hx.continuousOn_Icc ht) hk,
        segment_apply_nat hdelay.1 N (hx.continuousOn_Icc hs) hk]
      have hlt := hδk_spec ⟨k, hk_fin⟩ s hs
        (lt_of_lt_of_le hdist
          ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_attach _ _))))
      rw [abs_sub_comm] at hlt
      linarith

/-- Greedy right-to-left alternating sequence `\eqref{eq:theta-choice}` on the discrete
indices $\{0, \dots, M\}$ ($M \le N$) when at least one discrete coordinate in $\{0, \dots, M\}$
is nonzero. -/
lemma exists_greedy_discrete_altSeq {r : ℝ} {N : ℕ} (M : ℕ) (φ : PhaseSpace r N)
    (hne : ∃ i ∈ Icc 0 M, extendByZero r N φ (i : ℝ) ≠ 0) :
    ∃ (n : ℕ) (idx : Fin (n + 1) → ℕ),
      (∀ j : Fin (n + 1), idx j ≤ M) ∧
      extendByZero r N φ ((idx 0 : ℕ) : ℝ) ≠ 0 ∧
      (∀ l ∈ Ioc (idx 0) M, extendByZero r N φ (l : ℝ) = 0) ∧
      (∀ j : Fin n, idx j.succ < idx j.castSucc) ∧
      (∀ j : Fin n,
        extendByZero r N φ ((idx j.succ : ℕ) : ℝ) *
          extendByZero r N φ ((idx j.castSucc : ℕ) : ℝ) < 0) ∧
      (∀ j : Fin n, ∀ l ∈ Ioc (idx j.succ) (idx j.castSucc),
        0 ≤ extendByZero r N φ (l : ℝ) * extendByZero r N φ ((idx j.castSucc : ℕ) : ℝ)) ∧
      (∀ l ∈ Icc 0 (idx (Fin.last n)),
        0 ≤ extendByZero r N φ (l : ℝ) * extendByZero r N φ ((idx (Fin.last n) : ℕ) : ℝ)) ∧
      signChanges (extendByZero r N φ) ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M) = (n : ℕ∞) := by
  let S₀ : Finset ℕ := (Finset.Icc 0 M).filter (fun i ↦ extendByZero r N φ (i : ℝ) ≠ 0)
  have hS₀ : S₀.Nonempty := by
    obtain ⟨i, hi, hne_i⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hi, hne_i⟩⟩
  let i₀ : ℕ := S₀.max' hS₀
  have hi₀_mem : i₀ ∈ S₀ := Finset.max'_mem S₀ hS₀
  have hi₀_le : i₀ ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₀_mem).1).2
  have hi₀_ne : extendByZero r N φ (i₀ : ℝ) ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_top : ∀ l ∈ Ioc i₀ M, extendByZero r N φ (l : ℝ) = 0 := by
    intro l hl
    have hl1 := hl.1
    have hl2 := hl.2
    by_contra hne_l
    have hl_mem : l ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le l, hl2⟩, hne_l⟩
    exact not_lt_of_ge (Finset.le_max' S₀ l hl_mem) hl1
  have hchain : ∀ (B m : ℕ), m ≤ B → m ≤ M → extendByZero r N φ (m : ℝ) ≠ 0 →
      ∃ (n : ℕ) (idx : Fin (n + 1) → ℕ),
        idx 0 = m ∧
        (∀ j : Fin (n + 1), idx j ≤ M) ∧
        (∀ j : Fin n, idx j.succ < idx j.castSucc) ∧
        (∀ j : Fin n,
          extendByZero r N φ ((idx j.succ : ℕ) : ℝ) *
            extendByZero r N φ ((idx j.castSucc : ℕ) : ℝ) < 0) ∧
        (∀ j : Fin n, ∀ l ∈ Ioc (idx j.succ) (idx j.castSucc),
          0 ≤ extendByZero r N φ (l : ℝ) * extendByZero r N φ ((idx j.castSucc : ℕ) : ℝ)) ∧
        (∀ l ∈ Icc 0 (idx (Fin.last n)),
          0 ≤ extendByZero r N φ (l : ℝ) * extendByZero r N φ ((idx (Fin.last n) : ℕ) : ℝ)) := by
    intro B
    induction B with
    | zero =>
      intro m hm0 hmM hm_ne
      have hm0' : m = 0 := Nat.eq_zero_of_le_zero hm0
      subst hm0'
      refine ⟨0, fun _ ↦ 0, rfl, fun _ ↦ hmM, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun l hl ↦ ?_⟩
      have hl2 : l ≤ 0 := hl.2
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl2
      subst hl0
      exact mul_self_nonneg _
    | succ B ih =>
      intro m hmB hmM hm_ne
      let P : Finset ℕ := (Finset.range m).filter
        (fun i ↦ extendByZero r N φ (i : ℝ) * extendByZero r N φ (m : ℝ) < 0)
      by_cases hP : P.Nonempty
      · let m₁ : ℕ := P.max' hP
        have hm₁_mem : m₁ ∈ P := Finset.max'_mem P hP
        have hm₁_lt : m₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hm₁_mem).1
        have hm₁_neg : extendByZero r N φ (m₁ : ℝ) * extendByZero r N φ (m : ℝ) < 0 :=
          (Finset.mem_filter.mp hm₁_mem).2
        have hm₁_ne : extendByZero r N φ (m₁ : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hm₁_neg; exact lt_irrefl 0 hm₁_neg
        obtain ⟨n', idx', h0', hle', hlt', hneg', hblk', hbot'⟩ :=
          ih m₁ (by omega) (by omega) hm₁_ne
        refine ⟨n' + 1, Fin.cons m idx', rfl,
          fun j ↦ Fin.cases hmM hle' j,
          fun j ↦ Fin.cases (by simpa [h0'] using hm₁_lt) hlt' j,
          fun j ↦ Fin.cases (by simpa [h0'] using hm₁_neg) hneg' j,
          fun j ↦ Fin.cases (fun l hl ↦ ?_) hblk' j,
          by simpa using hbot'⟩
        simp only [Fin.cons_succ, h0'] at hl ⊢
        rcases eq_or_lt_of_le hl.2 with rfl | hlm
        · exact mul_self_nonneg _
        · by_contra hlt0; push Not at hlt0
          have hlP : l ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlm, hlt0⟩
          exact not_lt_of_ge (Finset.le_max' P l hlP) hl.1
      · rw [Finset.not_nonempty_iff_eq_empty] at hP
        refine ⟨0, fun _ ↦ m, rfl, fun _ ↦ hmM, fun j ↦ Fin.elim0 j,
          fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun l hl ↦ ?_⟩
        rcases eq_or_lt_of_le hl.2 with rfl | hlm
        · exact mul_self_nonneg _
        · by_contra hlt0; push Not at hlt0
          have hlP : l ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlm, hlt0⟩
          rw [hP] at hlP
          exact Finset.notMem_empty l hlP
  obtain ⟨n, idx, h0_eq, hle_M, hlt_idx, hneg_idx, hblk_idx, hbot_idx⟩ :=
    hchain M i₀ hi₀_le hi₀_le hi₀_ne
  refine ⟨n, idx, hle_M, h0_eq ▸ hi₀_ne, by simpa [h0_eq] using hi₀_top,
    hlt_idx, hneg_idx, hblk_idx, hbot_idx, ?_⟩
  apply le_antisymm
  · have hupper : ∀ (k M' : ℕ) (f : Fin (k + 1) → ℕ),
        (∀ j : Fin (k + 1), f j ≤ M') →
        extendByZero r N φ ((f 0 : ℕ) : ℝ) ≠ 0 →
        (∀ l ∈ Ioc (f 0) M', extendByZero r N φ (l : ℝ) = 0) →
        (∀ j : Fin k, f j.succ < f j.castSucc) →
        (∀ j : Fin k,
          extendByZero r N φ ((f j.succ : ℕ) : ℝ) *
            extendByZero r N φ ((f j.castSucc : ℕ) : ℝ) < 0) →
        (∀ j : Fin k, ∀ l ∈ Ioc (f j.succ) (f j.castSucc),
          0 ≤ extendByZero r N φ (l : ℝ) * extendByZero r N φ ((f j.castSucc : ℕ) : ℝ)) →
        (∀ l ∈ Icc 0 (f (Fin.last k)),
          0 ≤ extendByZero r N φ (l : ℝ) * extendByZero r N φ ((f (Fin.last k) : ℕ) : ℝ)) →
        signChanges (extendByZero r N φ) ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M') ≤ (k : ℕ∞) := by
      intro k
      induction k with
      | zero =>
        intro M' f hfM hf0_ne htop _ _ _ hbot
        rw [Nat.cast_zero, nonpos_iff_eq_zero, signChanges_eq_zero_iff]
        intro x hx y hy _
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        have hweak : ∀ l ∈ Icc 0 M',
            0 ≤ extendByZero r N φ (l : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ) := by
          intro l hl
          rcases le_or_gt l (f 0) with hle | hgt
          · exact hbot l ⟨hl.1, hle⟩
          · rw [htop l ⟨hgt, hl.2⟩, zero_mul]
        have ha_w := hweak a ha
        have hb_w := hweak b hb
        have hsq : 0 < extendByZero r N φ ((f 0 : ℕ) : ℝ) ^ 2 := sq_pos_of_ne_zero hf0_ne
        have hm := mul_nonneg ha_w hb_w
        have hid : (extendByZero r N φ (a : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ)) *
            (extendByZero r N φ (b : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ)) =
            extendByZero r N φ ((f 0 : ℕ) : ℝ) ^ 2 *
              (extendByZero r N φ (a : ℝ) * extendByZero r N φ (b : ℝ)) := by ring
        rw [hid] at hm
        exact nonneg_of_mul_nonneg_right hm hsq
      | succ k ih =>
        intro M' f hfM hf0_ne htop hlt hneg hblk hbot
        have hf1_lt : f 1 < f 0 := by simpa using hlt 0
        have hf1_le : f 1 ≤ M' := hfM 1
        have hf1_ne : extendByZero r N φ ((f 1 : ℕ) : ℝ) ≠ 0 := by
          intro h0
          have h1 := hneg 0
          simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at h1
          rw [h0, zero_mul] at h1
          exact lt_irrefl 0 h1
        have hmem1 : ((f 1 : ℕ) : ℝ) ∈ (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M' :=
          ⟨f 1, ⟨Nat.zero_le _, hf1_le⟩, rfl⟩
        have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ) hmem1 hf1_ne
        have hL : ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M') ∩ Iic ((f 1 : ℕ) : ℝ) =
            (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 (f 1) := by
          ext x; simp only [mem_inter_iff, mem_image, mem_Icc, mem_Iic]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, haf⟩
            exact ⟨a, ⟨ha.1, Nat.cast_le.mp haf⟩, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨⟨a, ⟨ha.1, ha.2.trans hf1_le⟩, rfl⟩, Nat.cast_le.mpr ha.2⟩
        have hR : ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M') ∩ Ici ((f 1 : ℕ) : ℝ) =
            (fun i : ℕ ↦ (i : ℝ)) '' Icc (f 1) M' := by
          ext x; simp only [mem_inter_iff, mem_image, mem_Icc, mem_Ici]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, hfa⟩
            exact ⟨a, ⟨Nat.cast_le.mp hfa, ha.2⟩, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨⟨a, ⟨(Nat.zero_le _).trans ha.1, ha.2⟩, rfl⟩, Nat.cast_le.mpr ha.1⟩
        rw [hL, hR] at hsp
        let f' : Fin (k + 1) → ℕ := fun j ↦ f j.succ
        have hf_anti : ∀ a b : Fin (k + 2), a ≤ b → f b ≤ f a := by
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          have hsub : ∀ d : ℕ, ∀ (ha' : a + d < k + 2), f ⟨a + d, ha'⟩ ≤ f ⟨a, ha⟩ := by
            intro d
            induction d with
            | zero => intro _; exact le_rfl
            | succ d ihd =>
              intro ha'
              exact (hlt ⟨a + d, by omega⟩).le.trans (ihd (by omega))
          have hba : a + (b - a) = b := Nat.add_sub_of_le hab
          have := hsub (b - a) (by omega)
          simpa [hba] using this
        have hleft_le : signChanges (extendByZero r N φ)
            ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 (f 1)) ≤ (k : ℕ∞) :=
          ih (f 1) f' (fun j ↦ hf_anti 1 j.succ (Nat.succ_le_succ (Nat.zero_le _)))
            hf1_ne
            (fun l hl ↦ by
              have hl1 : f 1 < l := by simpa [f'] using hl.1
              have hl2 := hl.2
              omega)
            (fun j ↦ hlt j.succ)
            (fun j ↦ hneg j.succ)
            (fun j l hl ↦ hblk j.succ l hl)
            (by simp only [f', Fin.succ_last]; exact hbot)
        have hright_le : signChanges (extendByZero r N φ)
            ((fun i : ℕ ↦ (i : ℝ)) '' Icc (f 1) M') ≤ 1 := by
          refine signChanges_le_natCast_of_not_isAltSeq fun θ halt ↦ ?_
          rcases halt.1 0 with ⟨a0, ha0, h0_eq⟩
          rcases halt.1 1 with ⟨a1, ha1, h1_eq⟩
          rcases halt.1 2 with ⟨a2, ha2, h2_eq⟩
          dsimp at h0_eq h1_eq h2_eq
          have hlt10 : a1 < a0 := Nat.cast_lt.mp (by rw [h1_eq, h0_eq]; exact halt.2.1 0)
          have hlt21 : a2 < a1 := Nat.cast_lt.mp (by rw [h2_eq, h1_eq]; exact halt.2.1 1)
          have ha2_1 := ha2.1
          have ha0_2 := ha0.2
          have ha1_2 := ha1.2
          have hw0 : 0 ≤ extendByZero r N φ (a0 : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ) := by
            rcases le_or_gt a0 (f 0) with hle0 | hgt0
            · have hb := hblk 0 a0 ⟨by simp only [Fin.succ_zero_eq_one]; omega, hle0⟩
              simpa using hb
            · rw [htop a0 ⟨hgt0, ha0_2⟩, zero_mul]
          have hw1 : 0 ≤ extendByZero r N φ (a1 : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ) := by
            rcases le_or_gt a1 (f 0) with hle0 | hgt0
            · have hb := hblk 0 a1 ⟨by simp only [Fin.succ_zero_eq_one]; omega, hle0⟩
              simpa using hb
            · rw [htop a1 ⟨hgt0, ha1_2⟩, zero_mul]
          have hsq : 0 < extendByZero r N φ ((f 0 : ℕ) : ℝ) ^ 2 := sq_pos_of_ne_zero hf0_ne
          have hs01 := halt.2.2 0
          simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, ← h1_eq, ← h0_eq] at hs01
          have hw_prod : 0 ≤ (extendByZero r N φ (a1 : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ)) *
              (extendByZero r N φ (a0 : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ)) :=
            mul_nonneg hw1 hw0
          rcases eq_or_lt_of_le hw_prod with hzero | hpos
          · rcases mul_eq_zero.mp hzero.symm with h_a1 | h_a0
            · rcases mul_eq_zero.mp h_a1 with h0 | h0
              · rw [h0, zero_mul] at hs01; exact lt_irrefl 0 hs01
              · exact hf0_ne h0
            · rcases mul_eq_zero.mp h_a0 with h0 | h0
              · rw [h0, mul_zero] at hs01; exact lt_irrefl 0 hs01
              · exact hf0_ne h0
          · have hm := mul_neg_of_pos_of_neg hpos hs01
            have hid : ((extendByZero r N φ (a1 : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ)) *
                (extendByZero r N φ (a0 : ℝ) * extendByZero r N φ ((f 0 : ℕ) : ℝ))) *
                (extendByZero r N φ (a1 : ℝ) * extendByZero r N φ (a0 : ℝ)) =
                extendByZero r N φ ((f 0 : ℕ) : ℝ) ^ 2 *
                  (extendByZero r N φ (a1 : ℝ) * extendByZero r N φ (a0 : ℝ)) ^ 2 := by ring
            rw [hid] at hm
            exact not_lt_of_ge (mul_nonneg hsq.le (sq_nonneg _)) hm
        rw [hsp]
        calc signChanges (extendByZero r N φ) ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 (f 1)) +
              signChanges (extendByZero r N φ) ((fun i : ℕ ↦ (i : ℝ)) '' Icc (f 1) M')
          _ ≤ (k : ℕ∞) + 1 := add_le_add hleft_le hright_le
          _ = ((k + 1 : ℕ) : ℕ∞) := by simp
    exact hupper n M idx hle_M (h0_eq ▸ hi₀_ne) (by simpa [h0_eq] using hi₀_top)
      hlt_idx hneg_idx hblk_idx hbot_idx
  · let θ : Fin (n + 1) → ℝ := fun j ↦ (idx j : ℝ)
    have halt : IsAltSeq (extendByZero r N φ) ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M) n θ :=
      ⟨fun j ↦ ⟨idx j, ⟨Nat.zero_le _, hle_M j⟩, rfl⟩,
       fun j ↦ Nat.cast_lt.mpr (hlt_idx j),
       fun j ↦ hneg_idx j⟩
    exact natCast_le_signChanges_of_isAltSeq halt

/-- Continuity of the solution segment map $t \mapsto x_t \in \mathcal{C}_{\mathbb{K}}$ along
any solution on an interval $I$. -/
lemma continuousOn_segment_of_isSolOn {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hdelay : sys.IsValidDelay) (hx : IsSolOn sys I x) :
    ContinuousOn (segment sys.r N x) I := by
  intro t ht
  by_cases hsingle : ∀ s ∈ I, s = t
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    rw [hsingle s hs, dist_self]
    exact hε
  · push Not at hsingle
    obtain ⟨s₀, hs₀, hs₀_ne⟩ := hsingle
    rcases lt_or_gt_of_ne hs₀_ne with hlt | hgt
    · have hcont := continuousOn_segment_Icc hdelay (isSolOn_Icc_of_ordConnected hx hs₀ ht hlt)
      by_cases hright : ∃ s₁ ∈ I, t < s₁
      · obtain ⟨s₁, hs₁, hts₁⟩ := hright
        have hcont2 := continuousOn_segment_Icc hdelay
          (isSolOn_Icc_of_ordConnected hx hs₀ hs₁ (lt_trans hlt hts₁))
        exact ((hcont2 t ⟨hlt.le, hts₁.le⟩).continuousAt
          (Icc_mem_nhds hlt hts₁)).continuousWithinAt
      · push Not at hright
        have hI_eq : I ∩ Iic t = I := inter_eq_left.mpr fun u hu ↦ hright u hu
        have hsub_nhds : Icc s₀ t ∈ 𝓝[I] t := by
          rw [← hI_eq]
          exact Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hlt)))
            fun u hu ↦ ⟨hu.2, hu.1.2⟩
        exact (hcont t (right_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_le_of_mem hsub_nhds)
    · have hcont := continuousOn_segment_Icc hdelay (isSolOn_Icc_of_ordConnected hx ht hs₀ hgt)
      by_cases hleft : ∃ s₁ ∈ I, s₁ < t
      · obtain ⟨s₁, hs₁, hs₁t⟩ := hleft
        have hcont2 := continuousOn_segment_Icc hdelay
          (isSolOn_Icc_of_ordConnected hx hs₁ hs₀ (lt_trans hs₁t hgt))
        exact ((hcont2 t ⟨hs₁t.le, hgt.le⟩).continuousAt
          (Icc_mem_nhds hs₁t hgt)).continuousWithinAt
      · push Not at hleft
        have hI_eq : I ∩ Ici t = I := inter_eq_left.mpr fun u hu ↦ hleft u hu
        have hsub_nhds : Icc t s₀ ∈ 𝓝[I] t := by
          rw [← hI_eq]
          exact Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hgt)))
            fun u hu ↦ ⟨hu.1.2, hu.2⟩
        exact (hcont t (left_mem_Icc.mpr hgt.le)).mono_left (nhdsWithin_le_of_mem hsub_nhds)

end Helpers


end Papers.arxiv_2502_03648
