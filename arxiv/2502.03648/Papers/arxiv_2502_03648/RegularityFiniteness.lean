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

public import Papers.arxiv_2502_03648.SignChanges

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finiteness of $V$ on $\mathcal{R}_a$, Boundary Parity, and Counterexample for $N = 0$

$\mathcal{C}_{\mathbb{K}}^1$-norm and derivative bounds, finiteness of the zero set and of
$V(\varphi, a)$ on the regularity subset $\mathcal{R}_a$, monotonicity and boundary-parity
lemmas for `lyapunovV`, and an explicit counterexample showing why $\mathcal{S}^0$ requires the
feedback sign factor $\delta \in \{\pm 1\}$ when $N = 0$.

## Main declarations

- `norm_le_c1Norm`, `abs_segDeriv_le_c1Norm`, `segDeriv_sub`, `IsC1Segment.sub`: basic norm and
  derivative bounds for $\mathcal{C}_{\mathbb{K}}^1$.
- `finite_zeroSet_of_mem_regularSet`, `lyapunovVAt_lt_top_of_mem_regularSet`: finiteness of the
  zero set and of $V(\varphi, a)$ for $\varphi \in \mathcal{R}_a$.
- `strictMonoOn_of_segDeriv_pos`, `strictAntiOn_of_segDeriv_neg`,
  `lyapunovV_succ_eq_of_boundary_sign`, `signChanges_truncKSet_shift_left`,
  `signChanges_truncKSet_shift_right`: monotonicity and boundary-shift invariance for $V$.
- `counterexample_unadjusted_SZero_N_zero`: counterexample demonstrating why $\mathcal{S}^0$
  requires the feedback sign factor $\delta$ when $N = 0$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 2.2 ( (ii)): `lyapunovVAt_lt_top_of_mem_regularSet`,
    `lyapunovV_succ_eq_of_boundary_sign`.

## Formalization Notes

- In Section 2.2 (`Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex`, line 243), the
  definition of $\mathcal{S}^0$ for $N = 0$ is stated as replacing $\varphi(1)$ by $\varphi(a)$
  without inserting the feedback sign factor $\delta \in \{\pm 1\}$ (i.e.\ requiring
  $\dot\varphi(0)\varphi(a) > 0$ rather than $\delta \dot\varphi(0)\varphi(a) > 0$). For
  $N = 0$ and $\delta = -1$, $r = 1$, $a = -1$, the function $\varphi(s) = s(s + 1/2)$ satisfies
  $\dot\varphi(0)\varphi(-1) = 1/4 > 0$ and $V^-(\varphi, -1) = 1$, whereas $\varphi_n(s) =
  s(s + 1/2) + 1/(16(n+2))$ satisfies $\|\varphi_n - \varphi\|_1 \to 0$ and $V^-(\varphi_n, -1) = 3$
  (`counterexample_unadjusted_SZero_N_zero`). Including the factor $\delta$ in `SZero` when $N = 0$
  restores Lemma 2.1(ii) and Theorem 3.5 for all $N \ge 0$ and $\delta \in \{\pm 1\}$.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

/-! ### $\mathcal{C}_{\mathbb{K}}^1$-norm and derivative bounds -/

section C1Bounds

/-- The supremum norm $\|\varphi\|$ is bounded by $\|\varphi\|_1$ when $0 < r$. -/
lemma norm_le_c1Norm {r : ℝ} (hr : 0 < r) (N : ℕ) (φ : PhaseSpace r N) :
    ‖φ‖ ≤ c1Norm r N φ := by
  have hne : ((fun s ↦ |segDeriv r N φ s|) '' Icc (-r) 0).Nonempty :=
    ⟨|segDeriv r N φ 0|, 0, ⟨by linarith, le_rfl⟩, rfl⟩
  have hnonneg : 0 ≤ sSup ((fun s ↦ |segDeriv r N φ s|) '' Icc (-r) 0) :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
  rw [c1Norm_def]
  linarith

/-- Continuity of `segDeriv r N φ` on $[-r, 0]$ for $\varphi \in \mathcal{C}_{\mathbb{K}}^1$. -/
lemma continuousOn_segDeriv {r : ℝ} (hr : 0 < r) (N : ℕ) {φ : PhaseSpace r N}
    (hφ : IsC1Segment r N φ) :
    ContinuousOn (segDeriv r N φ) (Icc (-r) 0) :=
  hφ.continuousOn_derivWithin (uniqueDiffOn_Icc (neg_lt_zero.mpr hr)) le_rfl

/-- `HasDerivWithinAt` for `extendByZero r N φ` on $[-r, 0]$ with derivative `segDeriv r N φ`. -/
lemma hasDerivWithinAt_extendByZero {r : ℝ} (N : ℕ) {φ : PhaseSpace r N}
    (hφ : IsC1Segment r N φ) {s : ℝ} (hs : s ∈ Icc (-r) 0) :
    HasDerivWithinAt (extendByZero r N φ) (segDeriv r N φ s) (Icc (-r) 0) s :=
  (hφ.differentiableOn (by decide) s hs).hasDerivWithinAt

/-- Pointwise derivative bound $|\dot\varphi(s)| \le \|\varphi\|_1$ on $[-r, 0]$. -/
lemma abs_segDeriv_le_c1Norm {r : ℝ} (hr : 0 < r) (N : ℕ) {φ : PhaseSpace r N}
    (hφ : IsC1Segment r N φ) {s : ℝ} (hs : s ∈ Icc (-r) 0) :
    |segDeriv r N φ s| ≤ c1Norm r N φ := by
  have hbdd : BddAbove ((fun u ↦ |segDeriv r N φ u|) '' Icc (-r) 0) :=
    isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn (continuousOn_segDeriv hr N hφ))
  have hle : |segDeriv r N φ s| ≤ sSup ((fun u ↦ |segDeriv r N φ u|) '' Icc (-r) 0) :=
    le_csSup hbdd ⟨s, hs, rfl⟩
  rw [c1Norm_def]
  linarith [norm_nonneg φ]

/-- Linearity of `segDeriv` under subtraction on $[-r, 0]$ for $0 < r$. -/
lemma segDeriv_sub {r : ℝ} (hr : 0 < r) (N : ℕ) {φ ψ : PhaseSpace r N}
    (hφ : IsC1Segment r N φ) (hψ : IsC1Segment r N ψ) {s : ℝ} (hs : s ∈ Icc (-r) 0) :
    segDeriv r N (φ - ψ) s = segDeriv r N φ s - segDeriv r N ψ s := by
  have hd1 := hasDerivWithinAt_extendByZero N hφ hs
  have hd2 := hasDerivWithinAt_extendByZero N hψ hs
  have hdsub : HasDerivWithinAt (extendByZero r N (φ - ψ))
      (segDeriv r N φ s - segDeriv r N ψ s) (Icc (-r) 0) s := by
    refine (hd1.sub hd2).congr (fun u _ ↦ extendByZero_sub φ ψ u) (extendByZero_sub φ ψ s)
  exact hdsub.derivWithin (uniqueDiffOn_Icc (neg_lt_zero.mpr hr) s hs)

/-- `IsC1Segment` is closed under subtraction for $0 < r$. -/
lemma IsC1Segment.sub {r : ℝ} (hr : 0 < r) (N : ℕ) {φ ψ : PhaseSpace r N}
    (hφ : IsC1Segment r N φ) (hψ : IsC1Segment r N ψ) :
    IsC1Segment r N (φ - ψ) := by
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (neg_lt_zero.mpr hr))).mpr ⟨?_, ?_⟩
  · intro s hs
    have hd1 := (hasDerivWithinAt_extendByZero N hφ hs).differentiableWithinAt
    have hd2 := (hasDerivWithinAt_extendByZero N hψ hs).differentiableWithinAt
    exact (hd1.sub hd2).congr (fun u _ ↦ extendByZero_sub φ ψ u) (extendByZero_sub φ ψ s)
  · exact ((continuousOn_segDeriv hr N hφ).sub (continuousOn_segDeriv hr N hψ)).congr
      fun s hs ↦ segDeriv_sub hr N hφ hψ hs

end C1Bounds

/-! ### Finiteness of zeros and of $V(\varphi, a)$ on $\mathcal{R}_a$ -/

section FinitenessOnRegularSet

/-- Simple zeros of a $C^1$ function on $[-r, 0]$ are isolated in $[-r, 0]$. -/
lemma eventually_ne_zero_of_segDeriv_ne_zero {r : ℝ} (_hr : 0 < r) (N : ℕ)
    {φ : PhaseSpace r N} (hφ : IsC1Segment r N φ) {z : ℝ} (hz : z ∈ Icc (-r) 0)
    (hz0 : extendByZero r N φ z = 0) (hderiv : segDeriv r N φ z ≠ 0) :
    ∀ᶠ s in 𝓝[Icc (-r) 0] z, s ≠ z → extendByZero r N φ s ≠ 0 := by
  have hd := hasDerivWithinAt_extendByZero N hφ hz
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hd
  obtain ⟨δ, hδ_pos, hball⟩ := hd (|segDeriv r N φ z| / 2) (half_pos (abs_pos.mpr hderiv))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun s hdist hs hne hsz ↦ ?_⟩
  have hlt := hball ⟨hs, hne⟩ hdist
  rw [slope_def_field, hz0, sub_zero, hsz, zero_div, Real.dist_eq, zero_sub, abs_neg] at hlt
  linarith [abs_pos.mpr hderiv]

/-- For $\varphi \in \mathcal{R}_a$ ($a \in [-r, 0)$), the zero set of $\varphi$ in
$[a, 0] \cup \{1, \dots, N\}$ is finite. -/
theorem finite_zeroSet_of_mem_regularSet {δ r a : ℝ} (hr : 0 < r) (ha : a ∈ Ico (-r) 0)
    {N : ℕ} {φ : PhaseSpace r N} (hφ : φ ∈ RegularSet δ r N a) :
    {s ∈ truncKSet a N | extendByZero r N φ s = 0}.Finite := by
  have hSStar := hφ.1.2
  have hc1 : IsC1Segment r N φ := hSStar.1
  have hcont : ContinuousOn (extendByZero r N φ) (Icc a 0) :=
    hc1.continuousOn.mono (Icc_subset_Icc_left ha.1)
  have hsub1 : {s ∈ Icc a 0 | extendByZero r N φ s = 0}.Finite := by
    have hcl : IsClosed {s ∈ Icc a 0 | extendByZero r N φ s = 0} :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hcomp : IsCompact {s ∈ Icc a 0 | extendByZero r N φ s = 0} :=
      isCompact_Icc.of_isClosed_subset hcl (fun _ h ↦ h.1)
    have hdisc : IsDiscrete {s ∈ Icc a 0 | extendByZero r N φ s = 0} := by
      rw [isDiscrete_iff_nhdsWithin]
      rintro z ⟨hza, hz0⟩
      have hzIcc : z ∈ Icc (-r) 0 := Icc_subset_Icc_left ha.1 hza
      have hderiv := hSStar.2 z hza hz0
      have hev := eventually_ne_zero_of_segDeriv_ne_zero hr N hc1 hzIcc hz0 hderiv
      have hsub_nhds : 𝓝[{s ∈ Icc a 0 | extendByZero r N φ s = 0}] z ≤ 𝓝[Icc (-r) 0] z :=
        nhdsWithin_mono z (fun _ h ↦ Icc_subset_Icc_left ha.1 h.1)
      refine le_antisymm (le_pure_iff.mpr ?_) (pure_le_nhdsWithin ⟨hza, hz0⟩)
      filter_upwards [hsub_nhds hev, self_mem_nhdsWithin] with s hs1 hs2
      by_contra hne
      exact hs1 hne hs2.2
    exact hcomp.finite hdisc
  have hsub2 : {s ∈ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N | extendByZero r N φ s = 0}.Finite :=
    ((Set.finite_Icc 1 N).image _).subset (fun _ h ↦ h.1)
  refine (hsub1.union hsub2).subset ?_
  rintro s ⟨hs_union, hs0⟩
  rcases hs_union with hsIcc | hsNat
  · exact Or.inl ⟨hsIcc, hs0⟩
  · exact Or.inr ⟨hsNat, hs0⟩

/-- Upper bound on `signChanges` from a finite zero set on `[a, 0]` and `{1, ..., N}`. -/
lemma signChangesAt_le_of_finite_zeros {r a : ℝ} (ha : a ∈ Ico (-r) 0) {N : ℕ}
    {φ : PhaseSpace r N} (hφ : IsC1Segment r N φ)
    (hfin : {s ∈ Icc a 0 | extendByZero r N φ s = 0}.Finite) :
    signChangesAt r N φ a ≤ ((hfin.toFinset.card + 2 * N : ℕ) : ℕ∞) := by
  classical
  refine signChanges_le_natCast_of_not_isAltSeq fun θ halt ↦ ?_
  let k := hfin.toFinset.card + 2 * N
  have hcont : ContinuousOn (extendByZero r N φ) (Icc a 0) :=
    hφ.continuousOn.mono (Icc_subset_Icc_left ha.1)
  let Jint := Finset.univ.filter fun i : Fin (k + 1) ↦
    θ i.succ ∈ Icc a 0 ∧ θ i.castSucc ∈ Icc a 0
  let Jext := Finset.univ.filter fun i : Fin (k + 1) ↦
    ¬ (θ i.succ ∈ Icc a 0 ∧ θ i.castSucc ∈ Icc a 0)
  have hcard_sum : Jint.card + Jext.card = k + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hex_zero : ∀ i ∈ Jint, ∃ z ∈ hfin.toFinset, z ∈ Ioo (θ i.succ) (θ i.castSucc) := by
    intro i hi
    simp only [Jint, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlt := halt.2.1 i
    have hneg := halt.2.2 i
    have hsub : Icc (θ i.succ) (θ i.castSucc) ⊆ Icc a 0 :=
      Icc_subset_Icc hi.1.1 hi.2.2
    have hcont_i : ContinuousOn (extendByZero r N φ) (Icc (θ i.succ) (θ i.castSucc)) :=
      hcont.mono hsub
    have hne_end : extendByZero r N φ (θ i.succ) ≠ 0 ∧
        extendByZero r N φ (θ i.castSucc) ≠ 0 :=
      ⟨halt.ne_zero (by omega) i.succ, halt.ne_zero (by omega) i.castSucc⟩
    rcases lt_or_gt_of_ne hne_end.1 with h1_neg | h1_pos
    · have h2_pos : 0 < extendByZero r N φ (θ i.castSucc) := by
        by_contra h2_le; push Not at h2_le
        exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h1_neg.le h2_le) hneg
      have h0mem : (0 : ℝ) ∈ Icc (extendByZero r N φ (θ i.succ))
          (extendByZero r N φ (θ i.castSucc)) := ⟨h1_neg.le, h2_pos.le⟩
      obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc hlt.le hcont_i h0mem
      have hz_ne1 : z ≠ θ i.succ := fun h ↦ by rw [← h, hz0] at h1_neg; exact lt_irrefl 0 h1_neg
      have hz_ne2 : z ≠ θ i.castSucc := fun h ↦ by rw [← h, hz0] at h2_pos; exact lt_irrefl 0 h2_pos
      refine ⟨z, hfin.mem_toFinset.mpr ⟨hsub hzIcc, hz0⟩,
        lt_of_le_of_ne hzIcc.1 hz_ne1.symm, lt_of_le_of_ne hzIcc.2 hz_ne2⟩
    · have h2_neg : extendByZero r N φ (θ i.castSucc) < 0 := by
        by_contra h2_ge; push Not at h2_ge
        exact not_lt_of_ge (mul_nonneg h1_pos.le h2_ge) hneg
      have h0mem : (0 : ℝ) ∈ Icc (extendByZero r N φ (θ i.castSucc))
          (extendByZero r N φ (θ i.succ)) := ⟨h2_neg.le, h1_pos.le⟩
      obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc' hlt.le hcont_i h0mem
      have hz_ne1 : z ≠ θ i.succ := fun h ↦ by rw [← h, hz0] at h1_pos; exact lt_irrefl 0 h1_pos
      have hz_ne2 : z ≠ θ i.castSucc := fun h ↦ by rw [← h, hz0] at h2_neg; exact lt_irrefl 0 h2_neg
      refine ⟨z, hfin.mem_toFinset.mpr ⟨hsub hzIcc, hz0⟩,
        lt_of_le_of_ne hzIcc.1 hz_ne1.symm, lt_of_le_of_ne hzIcc.2 hz_ne2⟩
  choose z_fn hz_mem hz_Ioo using hex_zero
  have hint_le : Jint.card ≤ hfin.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ if hi : i ∈ Jint then z_fn i hi else 0)
      (fun i hi ↦ by dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hi)]; exact hz_mem i hi) ?_
    intro i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    rw [dite_eq_left (Finset.mem_coe.mp hi₁), dite_eq_left (Finset.mem_coe.mp hi₂)] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_i | hgt_i
    · have hle_idx : i₁.succ ≤ i₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt_i
      have h1 := (hz_Ioo i₁ hi₁).1
      have h2 := (hz_Ioo i₂ hi₂).2
      have h3 := halt.strictAnti.antitone hle_idx
      linarith
    · have hle_idx : i₂.succ ≤ i₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt_i
      have h1 := (hz_Ioo i₂ hi₂).1
      have h2 := (hz_Ioo i₁ hi₁).2
      have h3 := halt.strictAnti.antitone hle_idx
      linarith
  have hext_le : Jext.card ≤ 2 * N := by
    let D := Finset.Icc 1 N
    let pairs := D ×ˢ ({false, true} : Finset Bool)
    have hpairs_card : pairs.card ≤ 2 * N := by
      rw [Finset.card_product, Nat.card_Icc]
      have : ({false, true} : Finset Bool).card = 2 := by decide
      rw [this]
      omega
    have hex_pair : ∀ i ∈ Jext, ∃ p ∈ pairs,
        (if p.2 then θ i.castSucc else θ i.succ) = (p.1 : ℝ) := by
      intro i hi
      simp only [Jext, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hi
      rcases hi with h1 | h2
      · rcases halt.1 i.succ with hIcc | ⟨m, hm, hmeq⟩
        · exact absurd hIcc h1
        · refine ⟨(m, false), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm, by simp⟩, ?_⟩
          simpa using hmeq.symm
      · rcases halt.1 i.castSucc with hIcc | ⟨m, hm, hmeq⟩
        · exact absurd hIcc h2
        · refine ⟨(m, true), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm, by simp⟩, ?_⟩
          simpa using hmeq.symm
    choose p_fn hp_mem hp_eq using hex_pair
    refine (Finset.card_le_card_of_injOn (fun i ↦ if hi : i ∈ Jext then p_fn i hi else (0, false))
      (fun i hi ↦ by
        dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hi)]; exact hp_mem i hi) ?_).trans
      hpairs_card
    intro i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    rw [dite_eq_left (Finset.mem_coe.mp hi₁), dite_eq_left (Finset.mem_coe.mp hi₂)] at heq
    have hval1 := hp_eq i₁ hi₁
    have hval2 := hp_eq i₂ hi₂
    have hsame_val : (if (p_fn i₁ hi₁).2 then θ i₁.castSucc else θ i₁.succ) =
        (if (p_fn i₂ hi₂).2 then θ i₂.castSucc else θ i₂.succ) := by
      rw [hval1, hval2, heq]
    have hbool : (p_fn i₁ hi₁).2 = (p_fn i₂ hi₂).2 := congrArg Prod.snd heq
    cases hb : (p_fn i₁ hi₁).2 with
    | false =>
      have hb2 : (p_fn i₂ hi₂).2 = false := hbool.symm.trans hb
      simp only [hb, hb2, Bool.false_eq_true, ↓reduceIte] at hsame_val
      exact Fin.succ_injective _ (halt.strictAnti.injective hsame_val)
    | true =>
      have hb2 : (p_fn i₂ hi₂).2 = true := hbool.symm.trans hb
      simp only [hb, hb2, ↓reduceIte] at hsame_val
      exact Fin.castSucc_injective _ (halt.strictAnti.injective hsame_val)
  omega

/-- For every $\varphi \in \mathcal{R}_a$, $V(\varphi, a) < \infty$. -/
theorem lyapunovVAt_lt_top_of_mem_regularSet {δ r a : ℝ} (hr : 0 < r) (ha : a ∈ Ico (-r) 0)
    {N : ℕ} {φ : PhaseSpace r N} (hφ : φ ∈ RegularSet δ r N a) :
    lyapunovVAt δ r N φ a < ⊤ := by
  rw [lyapunovVAt_def, lyapunovV_lt_top_iff]
  have hfin : {s ∈ Icc a 0 | extendByZero r N φ s = 0}.Finite :=
    (finite_zeroSet_of_mem_regularSet hr ha hφ).subset fun s ⟨hsIcc, hs0⟩ ↦ ⟨Or.inl hsIcc, hs0⟩
  exact lt_of_le_of_lt (signChangesAt_le_of_finite_zeros ha hφ.1.2.1 hfin) (ENat.natCast_lt_top _)

end FinitenessOnRegularSet

/-! ### Monotonicity, boundary parity, and endpoint shifts for $V$ -/

section BoundaryParity

/-- Strict monotonicity on $[u, v] \subseteq [-r, 0]$ from positive derivative. -/
lemma strictMonoOn_of_segDeriv_pos {r : ℝ} (N : ℕ)
    {ψ : PhaseSpace r N} (hψ : IsC1Segment r N ψ) {u v : ℝ} (huv : Icc u v ⊆ Icc (-r) 0)
    (hpos : ∀ s ∈ Icc u v, 0 < segDeriv r N ψ s) :
    StrictMonoOn (extendByZero r N ψ) (Icc u v) := by
  intro x hx y hy hxy
  have hxy_sub : Icc x y ⊆ Icc u v := Icc_subset_Icc hx.1 hy.2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (extendByZero r N ψ) (segDeriv r N ψ) hxy
    (hψ.continuousOn.mono (hxy_sub.trans huv)) fun s hs ↦
      ((hasDerivWithinAt_extendByZero N hψ (huv (hxy_sub (Ioo_subset_Icc_self hs)))).mono
        (hxy_sub.trans huv)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hξ_pos : 0 < segDeriv r N ψ ξ := hpos ξ (hxy_sub (Ioo_subset_Icc_self hξ))
  have hmul_pos : 0 < segDeriv r N ψ ξ * (y - x) := mul_pos hξ_pos (sub_pos.mpr hxy)
  have hdiff : extendByZero r N ψ y - extendByZero r N ψ x = segDeriv r N ψ ξ * (y - x) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
  linarith

/-- Strict antitonicity on $[u, v] \subseteq [-r, 0]$ from negative derivative. -/
lemma strictAntiOn_of_segDeriv_neg {r : ℝ} (N : ℕ)
    {ψ : PhaseSpace r N} (hψ : IsC1Segment r N ψ) {u v : ℝ} (huv : Icc u v ⊆ Icc (-r) 0)
    (hneg : ∀ s ∈ Icc u v, segDeriv r N ψ s < 0) :
    StrictAntiOn (extendByZero r N ψ) (Icc u v) := by
  intro x hx y hy hxy
  have hxy_sub : Icc x y ⊆ Icc u v := Icc_subset_Icc hx.1 hy.2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (extendByZero r N ψ) (segDeriv r N ψ) hxy
    (hψ.continuousOn.mono (hxy_sub.trans huv)) fun s hs ↦
      ((hasDerivWithinAt_extendByZero N hψ (huv (hxy_sub (Ioo_subset_Icc_self hs)))).mono
        (hxy_sub.trans huv)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hξ_neg : segDeriv r N ψ ξ < 0 := hneg ξ (hxy_sub (Ioo_subset_Icc_self hξ))
  have hmul_neg : segDeriv r N ψ ξ * (y - x) < 0 := mul_neg_of_neg_of_pos hξ_neg (sub_pos.mpr hxy)
  have hdiff : extendByZero r N ψ y - extendByZero r N ψ x = segDeriv r N ψ ξ * (y - x) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
  linarith

/-- Parity relation for `lyapunovV`: if $\delta \in \{1, -1\}$, $\varphi(u) \ne 0$,
$\varphi(v) \ne 0$, and $\delta \varphi(u) \varphi(v) < 0$ where $u \le x \le v$ for all
$x \in A$, then $V(\delta, \varphi, A)$ is invariant under incrementing $\mathrm{sc}(\varphi, A)$
by $1$. -/
lemma lyapunovV_succ_eq_of_boundary_sign {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {φ : ℝ → ℝ}
    {A : Set ℝ} {u v : ℝ} (hu : u ∈ A) (hv : v ∈ A) (huv : ∀ x ∈ A, u ≤ x ∧ x ≤ v)
    (hsign : δ * φ u * φ v < 0) {k : ℕ} (hsc : signChanges φ A = (k : ℕ∞)) :
    (if δ = 1 then vPlus ((k + 1 : ℕ) : ℕ∞) else vMinus ((k + 1 : ℕ) : ℕ∞)) =
      lyapunovV δ φ A := by
  have hφu : φ u ≠ 0 := fun h ↦ by simp [h] at hsign
  have hφv : φ v ≠ 0 := fun h ↦ by simp [h] at hsign
  have hparity : (δ = 1 → Odd k) ∧ (δ = -1 → Even k) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rcases hδ with rfl | rfl
      · have h0 : signChanges φ A = 0 := by simpa using hsc
        have hnonneg := signChanges_eq_zero_iff.mp h0
        have huv_lt : u < v := lt_of_le_of_ne (huv v hv).1 fun heq ↦ by
          rw [← heq] at hsign
          have hsq : 0 ≤ φ u * φ u := mul_self_nonneg (φ u)
          linarith
        have hprod_nonneg : 0 ≤ φ u * φ v := hnonneg u hu v hv huv_lt
        linarith
      · exact ⟨fun h ↦ by norm_num at h, fun _ ↦ Even.zero⟩
    · obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges
        (Nat.one_le_iff_ne_zero.mpr hk0) hsc.symm.le
      have hind : ∀ (i : ℕ) (hi : i ≤ k),
          0 < (-1 : ℝ) ^ i * (φ (θ ⟨i, Nat.lt_succ_of_le hi⟩) * φ (θ 0)) := by
        intro i
        induction i with
        | zero =>
          intro _
          simp [mul_self_pos.mpr (halt.ne_zero (Nat.one_le_iff_ne_zero.mpr hk0) 0)]
        | succ m ih =>
          intro hm
          have hprev := ih (Nat.le_of_succ_le hm)
          have hstep : φ (θ ⟨m + 1, Nat.lt_succ_of_le hm⟩) *
              φ (θ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) < 0 := halt.2.2 ⟨m, hm⟩
          have hne_m := halt.ne_zero (Nat.one_le_iff_ne_zero.mpr hk0)
            ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
          have hpow : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by ring
          rw [hpow]
          have hsq : 0 < φ (θ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) ^ 2 :=
            sq_pos_of_ne_zero hne_m
          have hid : (-((-1 : ℝ) ^ m) * (φ (θ ⟨m + 1, Nat.lt_succ_of_le hm⟩) * φ (θ 0))) *
              φ (θ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) ^ 2 =
              -((-1 : ℝ) ^ m * (φ (θ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) * φ (θ 0)) *
                (φ (θ ⟨m + 1, Nat.lt_succ_of_le hm⟩) *
                  φ (θ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩))) := by
            ring
          have hpos_prod : 0 < (-((-1 : ℝ) ^ m) *
              (φ (θ ⟨m + 1, Nat.lt_succ_of_le hm⟩) * φ (θ 0))) *
              φ (θ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) ^ 2 := by
            rw [hid]
            have hneg_m := mul_neg_of_pos_of_neg hprev hstep
            linarith
          by_contra hle; push Not at hle
          exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle hsq.le) hpos_prod
      have hv_same : 0 < φ (θ 0) * φ v := by
        rcases eq_or_lt_of_le (huv (θ 0) (halt.1 0)).2 with heq | hlt
        · rw [heq]; exact mul_self_pos.mpr hφv
        · by_contra hle; push Not at hle
          have hlt0 : φ (θ 0) * φ v < 0 :=
            lt_of_le_of_ne hle (mul_ne_zero (halt.ne_zero (Nat.one_le_iff_ne_zero.mpr hk0) 0) hφv)
          let θ' : Fin (k + 2) → ℝ := fun idx ↦
            if idx.val = 0 then v else θ ⟨idx.val - 1, by omega⟩
          have halt' : IsAltSeq φ A (k + 1) θ' := by
            refine ⟨fun idx ↦ ?_, fun idx ↦ ?_, fun idx ↦ ?_⟩
            · dsimp only [θ']; split_ifs
              · exact hv
              · exact halt.1 _
            · dsimp only [θ']; simp only [Fin.val_succ, Fin.val_castSucc]
              by_cases h0 : idx.val = 0
              · rw [ite_eq_right (by omega), ite_eq_left h0]
                have hzero : (⟨idx.val + 1 - 1, by omega⟩ : Fin (k + 1)) = 0 := by ext; dsimp; omega
                rw [hzero]; exact hlt
              · rw [ite_eq_right (by omega), ite_eq_right h0]
                have hsub : idx.val - 1 < k := by omega
                have heq1 : (⟨idx.val + 1 - 1, by omega⟩ : Fin (k + 1)) =
                    (⟨idx.val - 1, hsub⟩ : Fin k).succ := by ext; dsimp; omega
                have heq0 : (⟨idx.val - 1, by omega⟩ : Fin (k + 1)) =
                    (⟨idx.val - 1, hsub⟩ : Fin k).castSucc := rfl
                rw [heq1, heq0]; exact halt.2.1 _
            · dsimp only [θ']; simp only [Fin.val_succ, Fin.val_castSucc]
              by_cases h0 : idx.val = 0
              · rw [ite_eq_right (by omega), ite_eq_left h0]
                have hzero : (⟨idx.val + 1 - 1, by omega⟩ : Fin (k + 1)) = 0 := by ext; dsimp; omega
                rw [hzero]; exact hlt0
              · rw [ite_eq_right (by omega), ite_eq_right h0]
                have hsub : idx.val - 1 < k := by omega
                have heq1 : (⟨idx.val + 1 - 1, by omega⟩ : Fin (k + 1)) =
                    (⟨idx.val - 1, hsub⟩ : Fin k).succ := by ext; dsimp; omega
                have heq0 : (⟨idx.val - 1, by omega⟩ : Fin (k + 1)) =
                    (⟨idx.val - 1, hsub⟩ : Fin k).castSucc := rfl
                rw [heq1, heq0]; exact halt.2.2 _
          have hge := natCast_le_signChanges_of_isAltSeq halt'
          rw [hsc] at hge
          exact not_lt_of_ge (Nat.cast_le.mp hge) (Nat.lt_succ_self k)
      have hu_same : 0 < φ u * φ (θ (Fin.last k)) := by
        rcases eq_or_lt_of_le (huv (θ (Fin.last k)) (halt.1 (Fin.last k))).1 with heq | hlt
        · rw [← heq]; exact mul_self_pos.mpr hφu
        · by_contra hle; push Not at hle
          have hlt0 : φ u * φ (θ (Fin.last k)) < 0 :=
            lt_of_le_of_ne hle (mul_ne_zero hφu
              (halt.ne_zero (Nat.one_le_iff_ne_zero.mpr hk0) (Fin.last k)))
          let θ' : Fin (k + 2) → ℝ := fun idx ↦
            if h : idx.val ≤ k then θ ⟨idx.val, Nat.lt_succ_of_le h⟩ else u
          have halt' : IsAltSeq φ A (k + 1) θ' := by
            refine ⟨fun idx ↦ ?_, fun idx ↦ ?_, fun idx ↦ ?_⟩
            · dsimp only [θ']; split_ifs
              · exact halt.1 _
              · exact hu
            · dsimp only [θ']; simp only [Fin.val_succ, Fin.val_castSucc]
              by_cases h1 : idx.val + 1 ≤ k
              · have h0 : idx.val ≤ k := by omega
                rw [dite_eq_left h1, dite_eq_left h0]
                exact halt.2.1 ⟨idx.val, h1⟩
              · have h0 : idx.val ≤ k := by omega
                rw [dite_eq_right h1, dite_eq_left h0]
                have hlast : (⟨idx.val, Nat.lt_succ_of_le h0⟩ : Fin (k + 1)) = Fin.last k := by
                  ext; dsimp; omega
                rw [hlast]; exact hlt
            · dsimp only [θ']; simp only [Fin.val_succ, Fin.val_castSucc]
              by_cases h1 : idx.val + 1 ≤ k
              · have h0 : idx.val ≤ k := by omega
                rw [dite_eq_left h1, dite_eq_left h0]
                exact halt.2.2 ⟨idx.val, h1⟩
              · have h0 : idx.val ≤ k := by omega
                rw [dite_eq_right h1, dite_eq_left h0]
                have hlast : (⟨idx.val, Nat.lt_succ_of_le h0⟩ : Fin (k + 1)) = Fin.last k := by
                  ext; dsimp; omega
                rw [hlast]; exact hlt0
          have hge := natCast_le_signChanges_of_isAltSeq halt'
          rw [hsc] at hge
          exact not_lt_of_ge (Nat.cast_le.mp hge) (Nat.lt_succ_self k)
      have hlast_pos := hind k le_rfl
      have hcombined : δ * (-1 : ℝ) ^ k < 0 := by
        have hpos_all : 0 < (φ u * φ (θ (Fin.last k))) * (φ (θ 0) * φ v) *
            ((-1 : ℝ) ^ k * (φ (θ (Fin.last k)) * φ (θ 0))) :=
          mul_pos (mul_pos hu_same hv_same) hlast_pos
        have hneg_all := mul_neg_of_neg_of_pos hsign hpos_all
        have hsq1 : 0 < φ (θ (Fin.last k)) ^ 2 :=
          sq_pos_of_ne_zero (halt.ne_zero (Nat.one_le_iff_ne_zero.mpr hk0) (Fin.last k))
        have hsq2 : 0 < φ (θ 0) ^ 2 :=
          sq_pos_of_ne_zero (halt.ne_zero (Nat.one_le_iff_ne_zero.mpr hk0) 0)
        have hid : (δ * φ u * φ v) * ((φ u * φ (θ (Fin.last k))) * (φ (θ 0) * φ v) *
            ((-1 : ℝ) ^ k * (φ (θ (Fin.last k)) * φ (θ 0)))) =
            (φ u ^ 2 * φ v ^ 2 * φ (θ (Fin.last k)) ^ 2 * φ (θ 0) ^ 2) *
            (δ * (-1 : ℝ) ^ k) := by ring
        rw [hid] at hneg_all
        have hpos_sq : 0 < φ u ^ 2 * φ v ^ 2 * φ (θ (Fin.last k)) ^ 2 * φ (θ 0) ^ 2 :=
          mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hφu) (sq_pos_of_ne_zero hφv)) hsq1) hsq2
        by_contra hge; push Not at hge
        exact not_lt_of_ge (mul_nonneg hpos_sq.le hge) hneg_all
      constructor
      · intro h1; subst h1
        rw [one_mul] at hcombined
        rcases Nat.even_or_odd k with hev | hodd
        · rw [hev.neg_one_pow] at hcombined; norm_num at hcombined
        · exact hodd
      · intro hm1; subst hm1
        rcases Nat.even_or_odd k with hev | hodd
        · exact hev
        · rw [hodd.neg_one_pow] at hcombined; norm_num at hcombined
  rw [lyapunovV_def, hsc]
  rcases hδ with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    exact vPlus_succ_eq_of_odd (hparity.1 rfl)
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    rw [ite_eq_right hne, ite_eq_right hne]
    exact vMinus_succ_eq_of_even (hparity.2 rfl)

/-- Shifting the left endpoint `a` to `a + ε` does not change `signChanges` when `φ a = 0` and
`φ` has no zeros on `(a, a + ε]`. -/
lemma signChanges_truncKSet_shift_left {r a ε : ℝ} (ha : a ∈ Ico (-r) 0) (hε : 0 < ε)
    (haε : a + ε < 0) {N : ℕ} {φ : PhaseSpace r N} (hφ : IsC1Segment r N φ)
    (ha0 : extendByZero r N φ a = 0)
    (hno_z : ∀ s ∈ Ioc a (a + ε), extendByZero r N φ s ≠ 0) :
    signChanges (extendByZero r N φ) (truncKSet (a + ε) N) = signChangesAt r N φ a := by
  have hφ_cont : ContinuousOn (extendByZero r N φ) (Icc (-r) 0) := hφ.continuousOn
  refine le_antisymm ?_ ?_
  · refine signChanges_mono_set ?_
    rintro s (hIcc | hNat)
    · exact Or.inl ⟨by linarith [hIcc.1], hIcc.2⟩
    · exact Or.inr hNat
  · refine sSup_le ?_
    rintro n' ⟨k', θ', rfl, halt''⟩
    rcases eq_or_ne k' 0 with rfl | hk'0
    · exact bot_le
    · let θ_sh : Fin (k' + 1) → ℝ := fun j ↦
        if j = Fin.last k' then max (θ' (Fin.last k')) (a + ε) else θ' j
      have hbot_gt_a : a < θ' (Fin.last k') := by
        rcases halt''.1 (Fin.last k') with hIcc | ⟨p, hp, hpeq⟩
        · exact lt_of_le_of_ne hIcc.1 fun h ↦
            halt''.ne_zero (Nat.one_le_iff_ne_zero.mpr hk'0) (Fin.last k') (h ▸ ha0)
        · dsimp only at hpeq; rw [← hpeq]
          have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1; linarith [ha.2]
      have halt_sh : IsAltSeq (extendByZero r N φ) (truncKSet (a + ε) N) k' θ_sh := by
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
        · dsimp only [θ_sh]; split_ifs with hlast
          · rcases halt''.1 (Fin.last k') with h | ⟨p, hp, hpeq⟩
            · exact Or.inl ⟨le_max_right _ _, max_le h.2 (by linarith)⟩
            · have hgt : a + ε < θ' (Fin.last k') := by
                dsimp only at hpeq; rw [← hpeq]
                have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.1; linarith
              rw [max_eq_left hgt.le]
              exact Or.inr ⟨p, hp, hpeq⟩
          · rcases halt''.1 j with hIcc | hNat
            · refine Or.inl ⟨?_, hIcc.2⟩
              have hle_j : θ' (Fin.last k') < θ' j :=
                halt''.strictAnti (Fin.lt_def.mpr (by
                  have hne_v : j.val ≠ k' := fun h ↦ hlast (Fin.ext h)
                  simp only [Fin.val_last]; omega))
              by_contra hlt_ap; push Not at hlt_ap
              have hbot_in : θ' (Fin.last k') ∈ Ioc a (a + ε) :=
                ⟨hbot_gt_a, (hle_j.trans hlt_ap).le⟩
              have hidx_last : (⟨k' - 1, by omega⟩ : Fin k').succ = Fin.last k' := by
                ext; dsimp; omega
              have hmid_in : θ' (⟨k' - 1, by omega⟩ : Fin k').castSucc ∈ Ioc a (a + ε) := by
                have hle1 : θ' (⟨k' - 1, by omega⟩ : Fin k').castSucc ≤ θ' j :=
                  halt''.strictAnti.antitone (Fin.le_def.mpr (by
                    have hne_v : j.val ≠ k' := fun h ↦ hlast (Fin.ext h)
                    dsimp; omega))
                have hgt1 : θ' (Fin.last k') < θ' (⟨k' - 1, by omega⟩ : Fin k').castSucc :=
                  hidx_last ▸ halt''.2.1 ⟨k' - 1, by omega⟩
                exact ⟨hbot_gt_a.trans hgt1, hle1.trans hlt_ap.le⟩
              have hneg1 := halt''.2.2 ⟨k' - 1, by omega⟩
              rw [hidx_last] at hneg1
              have hsub1 : Icc (θ' (Fin.last k'))
                  (θ' (⟨k' - 1, by omega⟩ : Fin k').castSucc) ⊆ Icc (-r) 0 :=
                Icc_subset_Icc (ha.1.trans hbot_in.1.le) (hmid_in.2.trans (by linarith))
              rcases lt_or_gt_of_ne (hno_z _ hbot_in) with hb_neg | hb_pos
              · have hm_pos : 0 < extendByZero r N φ
                    (θ' (⟨k' - 1, by omega⟩ : Fin k').castSucc) := by
                  by_contra h2; push Not at h2
                  exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hb_neg.le h2) hneg1
                obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc
                  (hidx_last ▸ halt''.2.1 ⟨k' - 1, by omega⟩).le
                  (hφ_cont.mono hsub1) ⟨hb_neg.le, hm_pos.le⟩
                exact hno_z z₀ ⟨hbot_in.1.trans_le hz₀.1, hz₀.2.trans hmid_in.2⟩ hz₀_eq
              · have hm_neg : extendByZero r N φ
                    (θ' (⟨k' - 1, by omega⟩ : Fin k').castSucc) < 0 := by
                  by_contra h2; push Not at h2
                  exact not_lt_of_ge (mul_nonneg hb_pos.le h2) hneg1
                obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc'
                  (hidx_last ▸ halt''.2.1 ⟨k' - 1, by omega⟩).le
                  (hφ_cont.mono hsub1) ⟨hm_neg.le, hb_pos.le⟩
                exact hno_z z₀ ⟨hbot_in.1.trans_le hz₀.1, hz₀.2.trans hmid_in.2⟩ hz₀_eq
            · exact Or.inr hNat
        · dsimp only [θ_sh]
          have hne_c : j.castSucc ≠ Fin.last k' := Fin.ne_of_lt (Fin.castSucc_lt_last j)
          rw [ite_eq_right hne_c]
          by_cases hs_last : j.succ = Fin.last k'
          · rw [ite_eq_left hs_last, max_lt_iff]
            refine ⟨hs_last ▸ halt''.2.1 j, ?_⟩
            by_contra hle_ap; push Not at hle_ap
            have hbot_in : θ' (Fin.last k') ∈ Ioc a (a + ε) :=
              ⟨hbot_gt_a, (hs_last ▸ halt''.2.1 j).le.trans hle_ap⟩
            have hc_in : θ' j.castSucc ∈ Ioc a (a + ε) :=
              ⟨hbot_gt_a.trans (hs_last ▸ halt''.2.1 j), hle_ap⟩
            have hneg1 := halt''.2.2 j
            rw [hs_last] at hneg1
            have hsub1 : Icc (θ' (Fin.last k')) (θ' j.castSucc) ⊆ Icc (-r) 0 :=
              Icc_subset_Icc (ha.1.trans hbot_in.1.le) (hc_in.2.trans (by linarith))
            rcases lt_or_gt_of_ne (hno_z _ hbot_in) with hb_neg | hb_pos
            · have hc_pos : 0 < extendByZero r N φ (θ' j.castSucc) := by
                by_contra h2; push Not at h2
                exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hb_neg.le h2) hneg1
              obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc
                (hs_last ▸ halt''.2.1 j).le (hφ_cont.mono hsub1) ⟨hb_neg.le, hc_pos.le⟩
              exact hno_z z₀ ⟨hbot_in.1.trans_le hz₀.1, hz₀.2.trans hc_in.2⟩ hz₀_eq
            · have hc_neg : extendByZero r N φ (θ' j.castSucc) < 0 := by
                by_contra h2; push Not at h2
                exact not_lt_of_ge (mul_nonneg hb_pos.le h2) hneg1
              obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc'
                (hs_last ▸ halt''.2.1 j).le (hφ_cont.mono hsub1) ⟨hc_neg.le, hb_pos.le⟩
              exact hno_z z₀ ⟨hbot_in.1.trans_le hz₀.1, hz₀.2.trans hc_in.2⟩ hz₀_eq
          · rw [ite_eq_right hs_last]; exact halt''.2.1 j
        · dsimp only [θ_sh]
          have hne_c : j.castSucc ≠ Fin.last k' := Fin.ne_of_lt (Fin.castSucc_lt_last j)
          rw [ite_eq_right hne_c]
          by_cases hs_last : j.succ = Fin.last k'
          · rw [ite_eq_left hs_last]
            rcases le_total (θ' (Fin.last k')) (a + ε) with hle_ap | hge_ap
            · rw [max_eq_right hle_ap]
              have hbot_in : θ' (Fin.last k') ∈ Ioc a (a + ε) := ⟨hbot_gt_a, hle_ap⟩
              have hap_in : a + ε ∈ Ioc a (a + ε) := ⟨by linarith, le_rfl⟩
              have hsame_ap : 0 < extendByZero r N φ (θ' (Fin.last k')) *
                  extendByZero r N φ (a + ε) := by
                by_contra hle0; push Not at hle0
                have hlt0 : extendByZero r N φ (θ' (Fin.last k')) *
                    extendByZero r N φ (a + ε) < 0 :=
                  lt_of_le_of_ne hle0 (mul_ne_zero (hno_z _ hbot_in) (hno_z _ hap_in))
                have hsub1 : Icc (θ' (Fin.last k')) (a + ε) ⊆ Icc (-r) 0 :=
                  Icc_subset_Icc (ha.1.trans hbot_in.1.le) (by linarith)
                rcases lt_or_gt_of_ne (hno_z _ hbot_in) with hb_neg | hb_pos
                · have hap_pos : 0 < extendByZero r N φ (a + ε) := by
                    by_contra h2; push Not at h2
                    exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hb_neg.le h2) hlt0
                  obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc hle_ap
                    (hφ_cont.mono hsub1) ⟨hb_neg.le, hap_pos.le⟩
                  exact hno_z z₀ ⟨hbot_in.1.trans_le hz₀.1, hz₀.2⟩ hz₀_eq
                · have hap_neg : extendByZero r N φ (a + ε) < 0 := by
                    by_contra h2; push Not at h2
                    exact not_lt_of_ge (mul_nonneg hb_pos.le h2) hlt0
                  obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc' hle_ap
                    (hφ_cont.mono hsub1) ⟨hap_neg.le, hb_pos.le⟩
                  exact hno_z z₀ ⟨hbot_in.1.trans_le hz₀.1, hz₀.2⟩ hz₀_eq
              have hneg1 := halt''.2.2 j
              rw [hs_last] at hneg1
              have hm2 := mul_neg_of_pos_of_neg hsame_ap hneg1
              have hsq : 0 < extendByZero r N φ (θ' (Fin.last k')) ^ 2 :=
                sq_pos_of_ne_zero (hno_z _ hbot_in)
              have hid : (extendByZero r N φ (θ' (Fin.last k')) *
                  extendByZero r N φ (a + ε)) *
                  (extendByZero r N φ (θ' (Fin.last k')) *
                  extendByZero r N φ (θ' j.castSucc)) =
                  extendByZero r N φ (θ' (Fin.last k')) ^ 2 *
                  (extendByZero r N φ (a + ε) *
                  extendByZero r N φ (θ' j.castSucc)) := by ring
              rw [hid] at hm2
              by_contra hge0; push Not at hge0
              exact not_lt_of_ge (mul_nonneg hsq.le hge0) hm2
            · rw [max_eq_left hge_ap]; exact hs_last ▸ halt''.2.2 j
          · rw [ite_eq_right hs_last]; exact halt''.2.2 j
      exact natCast_le_signChanges_of_isAltSeq halt_sh

/-- When $N = 0$, shifting the right endpoint `0` to `-ε` does not change `signChanges` when
`φ 0 = 0` and `φ` has no zeros on `[-ε, 0)`. -/
lemma signChanges_truncKSet_shift_right {r a ε : ℝ} (ha : a ∈ Ico (-r) 0) (hε : 0 < ε)
    (haε : a < -ε) {φ : PhaseSpace r 0} (hφ : IsC1Segment r 0 φ)
    (h0_eq : extendByZero r 0 φ 0 = 0)
    (hno_z : ∀ s ∈ Ico (-ε) 0, extendByZero r 0 φ s ≠ 0) :
    signChanges (extendByZero r 0 φ) (Icc a (-ε)) = signChangesAt r 0 φ a := by
  have hφ_cont : ContinuousOn (extendByZero r 0 φ) (Icc (-r) 0) := hφ.continuousOn
  refine le_antisymm ?_ ?_
  · refine signChanges_mono_set ?_
    intro s hs; exact Or.inl ⟨hs.1, hs.2.trans (by linarith)⟩
  · refine sSup_le ?_
    rintro n' ⟨k', θ', rfl, halt''⟩
    rcases eq_or_ne k' 0 with rfl | hk'0
    · exact bot_le
    · have htop_lt_0 : θ' 0 < 0 := by
        rcases halt''.1 0 with hIcc | ⟨p, hp, _⟩
        · exact lt_of_le_of_ne hIcc.2 fun h ↦
            halt''.ne_zero (Nat.one_le_iff_ne_zero.mpr hk'0) 0 (h ▸ h0_eq)
        · exact absurd (hp.1.trans hp.2) (by decide)
      let θ_sh : Fin (k' + 1) → ℝ := fun j ↦
        if j = 0 then min (θ' 0) (-ε) else θ' j
      have halt_sh : IsAltSeq (extendByZero r 0 φ) (Icc a (-ε)) k' θ_sh := by
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
        · dsimp only [θ_sh]; split_ifs with h0
          · refine ⟨le_min ?_ (by linarith), min_le_right _ _⟩
            rcases halt''.1 0 with h | ⟨_, hp, _⟩
            · exact h.1
            · exact absurd (hp.1.trans hp.2) (by decide)
          · rcases halt''.1 j with hIcc | ⟨_, hp, _⟩
            · refine ⟨hIcc.1, ?_⟩
              have hlt_j : θ' j < θ' 0 :=
                halt''.strictAnti (Fin.lt_def.mpr (by
                  have hne_v : j.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
                  simp only [Fin.val_zero]; omega))
              by_contra hgt_me; push Not at hgt_me
              have htop_in : θ' 0 ∈ Ico (-ε) 0 := ⟨(hgt_me.trans hlt_j).le, htop_lt_0⟩
              have hmid_in : θ' (⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩ : Fin k').succ ∈
                  Ico (-ε) 0 := by
                have hge1 : θ' j ≤ θ' (⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩ : Fin k').succ :=
                  halt''.strictAnti.antitone (Fin.le_def.mpr (by
                    have hne_v : j.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
                    dsimp; omega))
                have hlt1 : θ' (⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩ : Fin k').succ < θ' 0 :=
                  halt''.2.1 ⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩
                exact ⟨hgt_me.le.trans hge1, hlt1.trans htop_lt_0⟩
              have hneg1 := halt''.2.2 ⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩
              have hsub1 : Icc (θ' (⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩ : Fin k').succ)
                  (θ' 0) ⊆ Icc (-r) 0 :=
                Icc_subset_Icc (ha.1.trans (by linarith [hmid_in.1])) htop_lt_0.le
              rcases lt_or_gt_of_ne (hno_z _ htop_in) with ht_neg | ht_pos
              · have hm_pos : 0 < extendByZero r 0 φ
                    (θ' (⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩ : Fin k').succ) := by
                  by_contra h2; push Not at h2
                  exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h2 ht_neg.le) hneg1
                obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc'
                  (halt''.2.1 ⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩).le
                  (hφ_cont.mono hsub1) ⟨ht_neg.le, hm_pos.le⟩
                exact hno_z z₀ ⟨hmid_in.1.trans hz₀.1, hz₀.2.trans_lt htop_lt_0⟩ hz₀_eq
              · have hm_neg : extendByZero r 0 φ
                    (θ' (⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩ : Fin k').succ) < 0 := by
                  by_contra h2; push Not at h2
                  exact not_lt_of_ge (mul_nonneg h2 ht_pos.le) hneg1
                obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc
                  (halt''.2.1 ⟨0, Nat.one_le_iff_ne_zero.mpr hk'0⟩).le
                  (hφ_cont.mono hsub1) ⟨hm_neg.le, ht_pos.le⟩
                exact hno_z z₀ ⟨hmid_in.1.trans hz₀.1, hz₀.2.trans_lt htop_lt_0⟩ hz₀_eq
            · exact absurd (hp.1.trans hp.2) (by decide)
        · dsimp only [θ_sh]
          have hne_s : j.succ ≠ 0 := Fin.succ_ne_zero j
          rw [ite_eq_right hne_s]
          by_cases hc0 : j.castSucc = 0
          · rw [ite_eq_left hc0, lt_min_iff]
            refine ⟨hc0 ▸ halt''.2.1 j, ?_⟩
            by_contra hge_me; push Not at hge_me
            have htop_in : θ' 0 ∈ Ico (-ε) 0 :=
              ⟨hge_me.trans (hc0 ▸ halt''.2.1 j).le, htop_lt_0⟩
            have hs_in : θ' j.succ ∈ Ico (-ε) 0 :=
              ⟨hge_me, (hc0 ▸ halt''.2.1 j).trans htop_lt_0⟩
            have hneg1 := halt''.2.2 j
            rw [hc0] at hneg1
            have hsub1 : Icc (θ' j.succ) (θ' 0) ⊆ Icc (-r) 0 :=
              Icc_subset_Icc (ha.1.trans (by linarith [hs_in.1])) htop_lt_0.le
            rcases lt_or_gt_of_ne (hno_z _ htop_in) with ht_neg | ht_pos
            · have hs_pos : 0 < extendByZero r 0 φ (θ' j.succ) := by
                by_contra h2; push Not at h2
                exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h2 ht_neg.le) hneg1
              obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc'
                (hc0 ▸ halt''.2.1 j).le (hφ_cont.mono hsub1) ⟨ht_neg.le, hs_pos.le⟩
              exact hno_z z₀ ⟨hs_in.1.trans hz₀.1, hz₀.2.trans_lt htop_lt_0⟩ hz₀_eq
            · have hs_neg : extendByZero r 0 φ (θ' j.succ) < 0 := by
                by_contra h2; push Not at h2
                exact not_lt_of_ge (mul_nonneg h2 ht_pos.le) hneg1
              obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc
                (hc0 ▸ halt''.2.1 j).le (hφ_cont.mono hsub1) ⟨hs_neg.le, ht_pos.le⟩
              exact hno_z z₀ ⟨hs_in.1.trans hz₀.1, hz₀.2.trans_lt htop_lt_0⟩ hz₀_eq
          · rw [ite_eq_right hc0]; exact halt''.2.1 j
        · dsimp only [θ_sh]
          have hne_s : j.succ ≠ 0 := Fin.succ_ne_zero j
          rw [ite_eq_right hne_s]
          by_cases hc0 : j.castSucc = 0
          · rw [ite_eq_left hc0]
            rcases le_total (-ε) (θ' 0) with hge_me | hle_me
            · rw [min_eq_right hge_me]
              have htop_in : θ' 0 ∈ Ico (-ε) 0 := ⟨hge_me, htop_lt_0⟩
              have hme_in : -ε ∈ Ico (-ε) 0 := ⟨le_rfl, neg_lt_zero.mpr hε⟩
              have hsame_me : 0 < extendByZero r 0 φ (-ε) * extendByZero r 0 φ (θ' 0) := by
                by_contra hle0; push Not at hle0
                have hlt0 : extendByZero r 0 φ (-ε) * extendByZero r 0 φ (θ' 0) < 0 :=
                  lt_of_le_of_ne hle0 (mul_ne_zero (hno_z _ hme_in) (hno_z _ htop_in))
                have hsub1 : Icc (-ε) (θ' 0) ⊆ Icc (-r) 0 :=
                  Icc_subset_Icc (by linarith [ha.1]) htop_lt_0.le
                rcases lt_or_gt_of_ne (hno_z _ htop_in) with ht_neg | ht_pos
                · have hme_pos : 0 < extendByZero r 0 φ (-ε) := by
                    by_contra h2; push Not at h2
                    exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h2 ht_neg.le) hlt0
                  obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc' hge_me
                    (hφ_cont.mono hsub1) ⟨ht_neg.le, hme_pos.le⟩
                  exact hno_z z₀ ⟨hz₀.1, hz₀.2.trans_lt htop_lt_0⟩ hz₀_eq
                · have hme_neg : extendByZero r 0 φ (-ε) < 0 := by
                    by_contra h2; push Not at h2
                    exact not_lt_of_ge (mul_nonneg h2 ht_pos.le) hlt0
                  obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_Icc hge_me
                    (hφ_cont.mono hsub1) ⟨hme_neg.le, ht_pos.le⟩
                  exact hno_z z₀ ⟨hz₀.1, hz₀.2.trans_lt htop_lt_0⟩ hz₀_eq
              have hneg1 := halt''.2.2 j
              rw [hc0] at hneg1
              have hm2 := mul_neg_of_pos_of_neg hsame_me hneg1
              have hsq : 0 < extendByZero r 0 φ (θ' 0) ^ 2 :=
                sq_pos_of_ne_zero (hno_z _ htop_in)
              have hid : (extendByZero r 0 φ (-ε) * extendByZero r 0 φ (θ' 0)) *
                  (extendByZero r 0 φ (θ' j.succ) * extendByZero r 0 φ (θ' 0)) =
                  extendByZero r 0 φ (θ' 0) ^ 2 *
                  (extendByZero r 0 φ (θ' j.succ) * extendByZero r 0 φ (-ε)) := by ring
              rw [hid] at hm2
              by_contra hge0; push Not at hge0
              exact not_lt_of_ge (mul_nonneg hsq.le hge0) hm2
            · rw [min_eq_left hle_me]; exact hc0 ▸ halt''.2.2 j
          · rw [ite_eq_right hc0]; exact halt''.2.2 j
      exact natCast_le_signChanges_of_isAltSeq halt_sh

end BoundaryParity

/-! ### Explicit counterexample for the $N = 0, \delta = -1$ sign factor in $\mathcal{S}^0$ -/

section Counterexample

/-- Counterexample (`README.md#formalization-notes`, Section 2.2, line 243): when $N = 0$,
$\delta = -1$, $r = 1$, and
$a = -1$, the quadratic segment $\varphi(s) = s(s + 1/2)$ on $[-1, 0]$ satisfies $\varphi \in
\mathcal{S}_a \cap \mathcal{S}^*_a$ and the unadjusted condition $\dot\varphi(0)\varphi(a) =
1/4 > 0$, with $V^-(\varphi, -1) = 1$, whereas $\varphi_n(s) = s(s + 1/2) + \frac{1}{16(n + 2)}$
converges to $\varphi$ in $\mathcal{C}_{\mathbb{K}}^1$ and has $V^-(\varphi_n, -1) = 3$ for all
$n \in \mathbb{N}$. -/
theorem counterexample_unadjusted_SZero_N_zero :
    ∃ (φ : PhaseSpace 1 0) (φn : ℕ → PhaseSpace 1 0),
      IsC1Segment 1 0 φ ∧
      (∀ n, IsC1Segment 1 0 (φn n)) ∧
      (extendByZero 1 0 φ (-1) ≠ 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 0, extendByZero 1 0 φ s = 0 → segDeriv 1 0 φ s ≠ 0) ∧
      0 < segDeriv 1 0 φ 0 * extendByZero 1 0 φ (-1) ∧
      Tendsto (fun n ↦ c1Norm 1 0 (φn n - φ)) atTop (𝓝 0) ∧
      lyapunovVAt (-1) 1 0 φ (-1) = 1 ∧
      ∀ n : ℕ, lyapunovVAt (-1) 1 0 (φn n) (-1) = 3 := by
  let φ : PhaseSpace 1 0 :=
    ⟨fun s ↦ s.1 * (s.1 + 1 / 2),
      (continuous_subtype_val.mul (continuous_subtype_val.add continuous_const))⟩
  let φn : ℕ → PhaseSpace 1 0 := fun n ↦
    ⟨fun s ↦ s.1 * (s.1 + 1 / 2) + 1 / (16 * ((n : ℝ) + 2)),
      ((continuous_subtype_val.mul (continuous_subtype_val.add continuous_const)).add
        continuous_const)⟩
  have hφ_ext : ∀ s ∈ Icc (-1 : ℝ) 0, extendByZero 1 0 φ s = s * (s + 1 / 2) := by
    intro s hs
    rw [extendByZero_of_mem _ (mem_KSet_of_mem_Icc (by simpa using hs))]
    rfl
  have hφn_ext : ∀ (n : ℕ), ∀ s ∈ Icc (-1 : ℝ) 0,
      extendByZero 1 0 (φn n) s = s * (s + 1 / 2) + 1 / (16 * ((n : ℝ) + 2)) := by
    intro n s hs
    rw [extendByZero_of_mem _ (mem_KSet_of_mem_Icc (by simpa using hs))]
    rfl
  have hφ_c1 : IsC1Segment 1 0 φ := by
    have hpoly : ContDiffOn ℝ 1 (fun s : ℝ ↦ s * (s + 1 / 2)) (Icc (-1 : ℝ) 0) := by
      refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0))).mpr
        ⟨?_, ?_⟩
      · intro s hs
        have hd := (hasDerivAt_id' s).mul ((hasDerivAt_id' s).add_const (1 / 2 : ℝ))
        exact hd.differentiableAt.differentiableWithinAt
      · have hder_eq : EqOn (derivWithin (fun s : ℝ ↦ s * (s + 1 / 2)) (Icc (-1 : ℝ) 0))
            (fun s : ℝ ↦ 2 * s + 1 / 2) (Icc (-1 : ℝ) 0) := by
          intro s hs
          have hd : HasDerivAt (fun u : ℝ ↦ u * (u + 1 / 2)) (2 * s + 1 / 2) s := by
            convert (hasDerivAt_id' s).mul ((hasDerivAt_id' s).add_const (1 / 2 : ℝ)) using 1
            ring
          exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) s hs)
        exact ((continuous_const.mul continuous_id').add
          continuous_const).continuousOn.congr hder_eq
    exact hpoly.congr (by simpa using hφ_ext)
  have hφn_c1 : ∀ n : ℕ, IsC1Segment 1 0 (φn n) := by
    intro n
    have hpoly : ContDiffOn ℝ 1 (fun s : ℝ ↦ s * (s + 1 / 2) + 1 / (16 * ((n : ℝ) + 2)))
        (Icc (-1 : ℝ) 0) := by
      refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0))).mpr
        ⟨?_, ?_⟩
      · intro s hs
        have hd := ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).add_const (1 / 2 : ℝ))).add_const
          (1 / (16 * ((n : ℝ) + 2)))
        exact hd.differentiableAt.differentiableWithinAt
      · have hder_eq : EqOn
            (derivWithin (fun s : ℝ ↦ s * (s + 1 / 2) + 1 / (16 * ((n : ℝ) + 2))) (Icc (-1 : ℝ) 0))
            (fun s : ℝ ↦ 2 * s + 1 / 2) (Icc (-1 : ℝ) 0) := by
          intro s hs
          have hd : HasDerivAt (fun u : ℝ ↦ u * (u + 1 / 2) + 1 / (16 * ((n : ℝ) + 2)))
              (2 * s + 1 / 2) s := by
            convert ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).add_const (1 / 2 : ℝ))).add_const
              (1 / (16 * ((n : ℝ) + 2))) using 1
            ring
          exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) s hs)
        exact ((continuous_const.mul continuous_id').add
          continuous_const).continuousOn.congr hder_eq
    exact hpoly.congr (by simpa using hφn_ext n)
  have hφ_deriv : ∀ s ∈ Icc (-1 : ℝ) 0, segDeriv 1 0 φ s = 2 * s + 1 / 2 := by
    intro s hs
    have hd1 : HasDerivAt (fun u : ℝ ↦ u * (u + 1 / 2)) (2 * s + 1 / 2) s := by
      have hd := (hasDerivAt_id' s).mul ((hasDerivAt_id' s).add_const (1 / 2 : ℝ))
      convert hd using 1
      ring
    have hd2 : HasDerivWithinAt (extendByZero 1 0 φ) (2 * s + 1 / 2) (Icc (-1 : ℝ) 0) s :=
      hd1.hasDerivWithinAt.congr (by simpa using hφ_ext)
        (by simpa using hφ_ext s hs)
    simpa [segDeriv_def] using hd2.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) s hs)
  have hφn_deriv : ∀ (n : ℕ), ∀ s ∈ Icc (-1 : ℝ) 0, segDeriv 1 0 (φn n) s = 2 * s + 1 / 2 := by
    intro n s hs
    have hd1 : HasDerivAt (fun u : ℝ ↦ u * (u + 1 / 2) + 1 / (16 * ((n : ℝ) + 2)))
        (2 * s + 1 / 2) s := by
      have hd := ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).add_const (1 / 2 : ℝ))).add_const
        (1 / (16 * ((n : ℝ) + 2)))
      convert hd using 1
      ring
    have hd2 : HasDerivWithinAt (extendByZero 1 0 (φn n)) (2 * s + 1 / 2) (Icc (-1 : ℝ) 0) s :=
      hd1.hasDerivWithinAt.congr (by simpa using hφn_ext n)
        (by simpa using hφn_ext n s hs)
    simpa [segDeriv_def] using hd2.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) s hs)
  refine ⟨φ, φn, hφ_c1, hφn_c1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ_ext (-1) ⟨le_rfl, by norm_num⟩]
    norm_num
  · intro s hs hs0
    rw [hφ_ext s hs, mul_eq_zero] at hs0
    rw [hφ_deriv s hs]
    rcases hs0 with rfl | hhalf
    · norm_num
    · linarith
  · rw [hφ_deriv 0 ⟨by norm_num, le_rfl⟩, hφ_ext (-1) ⟨le_rfl, by norm_num⟩]
    norm_num
  · have hc1_eq : ∀ n : ℕ, c1Norm 1 0 (φn n - φ) = 1 / (16 * ((n : ℝ) + 2)) := by
      intro n
      have hpos_c : 0 < 1 / (16 * ((n : ℝ) + 2)) := by positivity
      have hnorm : ‖φn n - φ‖ = 1 / (16 * ((n : ℝ) + 2)) := by
        apply le_antisymm
        · rw [ContinuousMap.norm_le _ hpos_c.le]
          intro x
          have hsub : (φn n - φ) x = 1 / (16 * ((n : ℝ) + 2)) := by
            dsimp [φn, φ]; ring
          rw [hsub, Real.norm_eq_abs, abs_of_pos hpos_c]
        · have hle := ContinuousMap.norm_coe_le_norm (φn n - φ) ⟨0, by simp [KSet_def]⟩
          have hsub : (φn n - φ) ⟨0, by simp [KSet_def]⟩ = 1 / (16 * ((n : ℝ) + 2)) := by
            dsimp [φn, φ]; ring
          rw [hsub, Real.norm_eq_abs, abs_of_pos hpos_c] at hle
          exact hle
      have hsup0 : sSup ((fun s ↦ |segDeriv 1 0 (φn n - φ) s|) '' Icc (-1 : ℝ) 0) = 0 := by
        have himg : ((fun s ↦ |segDeriv 1 0 (φn n - φ) s|) '' Icc (-1 : ℝ) 0) = {0} := by
          ext y; simp only [mem_image, mem_singleton_iff]
          constructor
          · rintro ⟨s, hs, rfl⟩
            have hs' : s ∈ Icc (-1 : ℝ) 0 := by simpa using hs
            rw [segDeriv_sub zero_lt_one 0 (hφn_c1 n) hφ_c1 hs, hφn_deriv n s hs',
              hφ_deriv s hs', sub_self, abs_zero]
          · rintro rfl
            refine ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
            rw [segDeriv_sub zero_lt_one 0 (hφn_c1 n) hφ_c1 ⟨by norm_num, le_rfl⟩,
              hφn_deriv n 0 ⟨by norm_num, le_rfl⟩, hφ_deriv 0 ⟨by norm_num, le_rfl⟩,
              sub_self, abs_zero]
        rw [himg, csSup_singleton]
      rw [c1Norm_def, hnorm, hsup0, add_zero]
    simp_rw [hc1_eq]
    have ht : Tendsto (fun n : ℕ ↦ (16 : ℝ) * ((n : ℝ) + 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop ht
  · have htr : truncKSet (-1 : ℝ) 0 = Icc (-1 : ℝ) 0 := by simp [truncKSet_def]
    have hsc_ge : (1 : ℕ∞) ≤ signChangesAt 1 0 φ (-1) := by
      let θ : Fin 2 → ℝ := ![-1 / 4, -3 / 4]
      have halt : IsAltSeq (extendByZero 1 0 φ) (truncKSet (-1) 0) 1 θ := by
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i <;> rw [htr] <;> dsimp [θ] <;> constructor <;> norm_num
        · fin_cases i; dsimp [θ]; norm_num
        · fin_cases i; dsimp [θ]
          rw [hφ_ext (-3 / 4) ⟨by norm_num, by norm_num⟩,
            hφ_ext (-1 / 4) ⟨by norm_num, by norm_num⟩]
          norm_num
      exact natCast_le_signChanges_of_isAltSeq halt
    have hsc_le : signChangesAt 1 0 φ (-1) ≤ 1 := by
      refine signChanges_le_natCast_of_not_isAltSeq fun θ halt ↦ ?_
      have h0 := halt.1 0; have h1 := halt.1 1; have h2 := halt.1 2
      rw [htr] at h0 h1 h2
      have hlt1 : θ 1 < θ 0 := halt.2.1 0
      have hlt2 : θ 2 < θ 1 := halt.2.1 1
      have hs1 := halt.2.2 0
      have hs2 := halt.2.2 1
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hs1
      change extendByZero 1 0 φ (θ 2) * extendByZero 1 0 φ (θ 1) < 0 at hs2
      rw [hφ_ext (θ 0) h0] at hs1
      rw [hφ_ext (θ 1) h1] at hs1 hs2
      rw [hφ_ext (θ 2) h2] at hs2
      have h1_ne : extendByZero 1 0 φ (θ 1) ≠ 0 := halt.ne_zero (by omega) 1
      rw [hφ_ext (θ 1) h1] at h1_ne
      have h1_zero : θ 1 ≠ 0 := fun h ↦ h1_ne (by simp [h])
      have h1_half : θ 1 ≠ -1 / 2 := fun h ↦ h1_ne (by norm_num [h])
      rcases lt_or_gt_of_ne h1_half with hlt_half | hgt_half
      · have hp1 : 0 < θ 1 * (θ 1 + 1 / 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have hp2 : 0 < θ 2 * (θ 2 + 1 / 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        nlinarith
      · have h1_neg0 : θ 1 < 0 := lt_of_le_of_ne h1.2 h1_zero
        have hn1 : θ 1 * (θ 1 + 1 / 2) < 0 := mul_neg_of_neg_of_pos h1_neg0 (by linarith)
        have hn0 : θ 0 * (θ 0 + 1 / 2) < 0 := by
          have h0_zero : θ 0 ≠ 0 := fun h ↦ by rw [h] at hs1; simp at hs1
          have h0_neg0 : θ 0 < 0 := lt_of_le_of_ne h0.2 h0_zero
          exact mul_neg_of_neg_of_pos h0_neg0 (by linarith)
        nlinarith
    have hsc_eq : signChangesAt 1 0 φ (-1) = 1 := le_antisymm hsc_le hsc_ge
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    rw [signChangesAt_def] at hsc_eq
    rw [lyapunovVAt_def, lyapunovV_def, hsc_eq, ite_eq_right hne1]
    rfl
  · intro n
    have htr : truncKSet (-1 : ℝ) 0 = Icc (-1 : ℝ) 0 := by simp [truncKSet_def]
    have hpos_c : 0 < 1 / (16 * ((n : ℝ) + 2)) := by positivity
    have hlt_c : 1 / (16 * ((n : ℝ) + 2)) < 1 / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hsc_ge : (2 : ℕ∞) ≤ signChangesAt 1 0 (φn n) (-1) := by
      let θ : Fin 3 → ℝ := ![0, -1 / 4, -1]
      have halt : IsAltSeq (extendByZero 1 0 (φn n)) (truncKSet (-1) 0) 2 θ := by
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i <;> rw [htr] <;> dsimp [θ] <;> constructor <;> norm_num
        · fin_cases i <;> dsimp [θ] <;> norm_num
        · fin_cases i <;> dsimp [θ]
          · rw [hφn_ext n (-1 / 4) ⟨by norm_num, by norm_num⟩,
              hφn_ext n 0 ⟨by norm_num, le_rfl⟩]
            nlinarith
          · rw [hφn_ext n (-1) ⟨le_rfl, by norm_num⟩,
              hφn_ext n (-1 / 4) ⟨by norm_num, by norm_num⟩]
            nlinarith
      exact natCast_le_signChanges_of_isAltSeq halt
    have hsc_le : signChangesAt 1 0 (φn n) (-1) ≤ 2 := by
      refine signChanges_le_natCast_of_not_isAltSeq fun θ halt ↦ ?_
      have h0 := halt.1 0; have h1 := halt.1 1; have h2 := halt.1 2; have h3 := halt.1 3
      rw [htr] at h0 h1 h2 h3
      have hlt1 : θ 1 < θ 0 := halt.2.1 0
      have hlt2 : θ 2 < θ 1 := halt.2.1 1
      have hlt3 : θ 3 < θ 2 := halt.2.1 2
      have hs1 := halt.2.2 0
      have hs2 := halt.2.2 1
      have hs3 := halt.2.2 2
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hs1
      change extendByZero 1 0 (φn n) (θ 2) * extendByZero 1 0 (φn n) (θ 1) < 0 at hs2
      change extendByZero 1 0 (φn n) (θ 3) * extendByZero 1 0 (φn n) (θ 2) < 0 at hs3
      rw [hφn_ext n (θ 0) h0] at hs1
      rw [hφn_ext n (θ 1) h1] at hs1 hs2
      rw [hφn_ext n (θ 2) h2] at hs2 hs3
      rw [hφn_ext n (θ 3) h3] at hs3
      set c := 1 / (16 * ((n : ℝ) + 2))
      have hq_anti : ∀ x y : ℝ, x < y → y ≤ -1 / 4 →
          y * (y + 1 / 2) + c < x * (x + 1 / 2) + c := by
        intro x y hxy hy
        have hp : 0 < (y - x) * -(x + y + 1 / 2) := mul_pos (by linarith) (by linarith)
        linarith [show (x * (x + 1 / 2) + c) - (y * (y + 1 / 2) + c) =
          (y - x) * -(x + y + 1 / 2) by ring]
      have hq_mono : ∀ x y : ℝ, -1 / 4 ≤ x → x < y →
          x * (x + 1 / 2) + c < y * (y + 1 / 2) + c := by
        intro x y hx hxy
        have hp : 0 < (y - x) * (x + y + 1 / 2) := mul_pos (by linarith) (by linarith)
        linarith [show (y * (y + 1 / 2) + c) - (x * (x + 1 / 2) + c) =
          (y - x) * (x + y + 1 / 2) by ring]
      have hneg_pos_of_lt : ∀ a b : ℝ, a * b < 0 → a < b → a < 0 ∧ 0 < b :=
        fun a b hab hlt ↦ ⟨by nlinarith, by nlinarith⟩
      rcases le_or_gt (-1 / 4 : ℝ) (θ 2) with hge2 | hlt2_quarter
      · have hq21 := hq_mono (θ 2) (θ 1) hge2 hlt2
        have hq10 := hq_mono (θ 1) (θ 0) (by linarith) hlt1
        obtain ⟨_, hp1⟩ := hneg_pos_of_lt _ _ hs2 hq21
        exact not_lt_of_ge (mul_pos hp1 (hp1.trans hq10)).le hs1
      · have hq32 := hq_anti (θ 3) (θ 2) hlt3 hlt2_quarter.le
        rcases le_or_gt (θ 1) (-1 / 4 : ℝ) with hle1 | hgt1
        · have hq21 := hq_anti (θ 2) (θ 1) hlt2 hle1
          have hs3' : (θ 2 * (θ 2 + 1 / 2) + c) * (θ 3 * (θ 3 + 1 / 2) + c) < 0 := by
            linarith [show (θ 2 * (θ 2 + 1 / 2) + c) * (θ 3 * (θ 3 + 1 / 2) + c) =
              (θ 3 * (θ 3 + 1 / 2) + c) * (θ 2 * (θ 2 + 1 / 2) + c) by ring]
          have hs2' : (θ 1 * (θ 1 + 1 / 2) + c) * (θ 2 * (θ 2 + 1 / 2) + c) < 0 := by
            linarith [show (θ 1 * (θ 1 + 1 / 2) + c) * (θ 2 * (θ 2 + 1 / 2) + c) =
              (θ 2 * (θ 2 + 1 / 2) + c) * (θ 1 * (θ 1 + 1 / 2) + c) by ring]
          obtain ⟨hn2, _⟩ := hneg_pos_of_lt _ _ hs3' hq32
          obtain ⟨hn1, _⟩ := hneg_pos_of_lt _ _ hs2' hq21
          exact not_lt_of_ge (mul_pos_of_neg_of_neg hn1 hn2).le hs2'
        · have hq10 := hq_mono (θ 1) (θ 0) hgt1.le hlt1
          obtain ⟨hn1, _⟩ := hneg_pos_of_lt _ _ hs1 hq10
          have hp2 : 0 < θ 2 * (θ 2 + 1 / 2) + c := by nlinarith
          have hp3 : 0 < θ 3 * (θ 3 + 1 / 2) + c := hp2.trans hq32
          exact not_lt_of_ge (mul_pos hp3 hp2).le hs3
    have hsc_eq : signChangesAt 1 0 (φn n) (-1) = 2 := le_antisymm hsc_le hsc_ge
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    rw [signChangesAt_def] at hsc_eq
    rw [lyapunovVAt_def, lyapunovV_def, hsc_eq, ite_eq_right hne1]
    rfl

end Counterexample

end Papers.arxiv_2502_03648
