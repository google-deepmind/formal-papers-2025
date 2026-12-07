module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09091.Laminar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic Fixed-Point Chain Breaking and Boundary-Closure Exactness (`arXiv:2501.09091`)

This module develops the repaired structural backbone for the Section 2 recursive algorithm of
Syamantak Das and Andreas Wiese, *"A simpler QPTAS for scheduling jobs with precedence
constraints"* (`arXiv:2501.09091`).

Because the literal Section 3.2 construction (`J_guess`, `J_top`) fails uniqueness (Proposition 1)
and fails to control short chains at intermediate dyadic scales (Lemmas 7–8), we construct an
`OPT`-consistent fixed-point guessed set `G*` simultaneously across all binary dyadic levels of
`[0, 2^t)` and augment each recursive call's candidate guess with the boundary jobs of `G*`
adjacent to the child subinterval boundaries.

## Main definitions

* `dyadicSeg`: the `idx`-th binary dyadic subinterval `[idx · 2^(t - h), (idx + 1) · 2^(t - h))`
  of `[0, 2^t)` at binary level `h`.
* `FixedPointG`: certificate for a fixed-point guessed set `G*` with chronological birth
  timestamps, per-interval size bound `≤ 4 * m * F`, and absence of flexible chains of length
  `≥ 2^(t - h) / F` at every active binary level `h`.
* `deepestLevel`, `deepestIdx`, `superLevel`, `superLevelSet`: unique deepest forced dyadic
  interval and superlevel decomposition of `univ \ G*` (Repaired Proposition 1).
* `boundaryClosureAdd`: candidate additional guesses `G_add ⊆ J_bottom` at a recursive call
  from binary level `H₀` to `H₁`.

## Main results

* `exists_fixedPointG`: existence of a `FixedPointG` for any feasible schedule on `[0, 2^t)`.
* `repaired_prop_unique`: every `j ∉ G*` belongs to a unique `superLevelSet ρ fp s`.
* `card_boundaryClosureAdd_le`: `#G_add ≤ (4 * F + 2) * m * 2 ^ (H₁ - H₀)`.
* `forcedBy_boundaryClosure_iff`: **Boundary-Closure Exactness** — for every `j ∈ J_bottom \ G`
  and every level-`H₁` child segment `Ĩ_s`, forcing by `G = G_in ∪ G_add` on `Ī` is equivalent to
  forcing by the full global set `G*` on `[0, 2^t)`.
* `topJobs_disjoint_fpG`, `chain_in_topJobs_length_le`: every job in `topJobs` lies outside `G*`
  with `deepestLevel ∈ [H₀, H₁)`, and every precedence chain in `topJobs` has length at most
  `(H₁ - H₀) * (2 ^ (t - H₀) / F)`.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset

/-! ### Dyadic binary intervals on `[0, 2^t)` -/

section Dyadic

/-- The `idx`-th binary dyadic subinterval of `[0, 2^t)` at level `h`:
`[idx * 2^(t - h), (idx + 1) * 2^(t - h))`. -/
@[expose] def dyadicSeg (t h idx : ℕ) : TimeInterval :=
  ⟨idx * 2 ^ (t - h), (idx + 1) * 2 ^ (t - h)⟩

/-- Length of `dyadicSeg t h idx` is `2 ^ (t - h)`. -/
theorem dyadicSeg_len (t h idx : ℕ) : (dyadicSeg t h idx).len = 2 ^ (t - h) := by
  rw [dyadicSeg, TimeInterval.len_mk, Nat.add_mul, Nat.one_mul]
  exact Nat.add_sub_cancel_left _ _

/-- At level `0`, `dyadicSeg t 0 0 = ⟨0, 2 ^ t⟩`. -/
theorem dyadicSeg_zero (t : ℕ) : dyadicSeg t 0 0 = ⟨0, 2 ^ t⟩ := by
  simp [dyadicSeg]

/-- Bounds of `dyadicSeg t h idx` inside `[0, 2^t)` when `h ≤ t` and `idx < 2^h`. -/
theorem dyadicSeg_bounds {t h idx : ℕ} (hht : h ≤ t) (hidx : idx < 2 ^ h) :
    (dyadicSeg t h idx).lo < (dyadicSeg t h idx).hi ∧ (dyadicSeg t h idx).hi ≤ 2 ^ t := by
  simp only [dyadicSeg]
  have hpos : 0 < 2 ^ (t - h) := Nat.two_pow_pos _
  constructor
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · calc (idx + 1) * 2 ^ (t - h) ≤ 2 ^ h * 2 ^ (t - h) := Nat.mul_le_mul_right _ hidx
      _ = 2 ^ (h + (t - h)) := (pow_add 2 h (t - h)).symm
      _ = 2 ^ t := by rw [Nat.add_sub_cancel' hht]

/-- Every slot `τ < 2^t` belongs to `dyadicSeg t h (τ / 2^(t - h))` with `τ / 2^(t - h) < 2^h`. -/
theorem dyadicSeg_contains_div {t h τ : ℕ} (hht : h ≤ t) (hτ : τ < 2 ^ t) :
    τ / 2 ^ (t - h) < 2 ^ h ∧ (dyadicSeg t h (τ / 2 ^ (t - h))).contains τ := by
  have hpos : 0 < 2 ^ (t - h) := Nat.two_pow_pos _
  have hpow : 2 ^ h * 2 ^ (t - h) = 2 ^ t := by
    rw [← pow_add, Nat.add_sub_cancel' hht]
  refine ⟨(Nat.div_lt_iff_lt_mul hpos).mpr (hpow.symm ▸ hτ), ?_⟩
  simp only [dyadicSeg, TimeInterval.contains_iff]
  have h1 := Nat.div_mul_le_self τ (2 ^ (t - h))
  have h2 := Nat.div_add_mod τ (2 ^ (t - h))
  have h3 := Nat.mod_lt τ hpos
  rw [Nat.mul_comm] at h2
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- If `(dyadicSeg t h idx).contains τ`, then `idx = τ / 2^(t - h)`. -/
theorem dyadicSeg_idx_eq_div {t h idx τ : ℕ} (hcont : (dyadicSeg t h idx).contains τ) :
    idx = τ / 2 ^ (t - h) := by
  simp only [dyadicSeg, TimeInterval.contains_iff] at hcont
  have hpos : 0 < 2 ^ (t - h) := Nat.two_pow_pos _
  have h1 : idx ≤ τ / 2 ^ (t - h) := (Nat.le_div_iff_mul_le hpos).mpr hcont.1
  have h2 : τ / 2 ^ (t - h) < idx + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hcont.2
  omega

/-- Nesting of dyadic intervals: for `h₁ ≤ h₂ ≤ t`, `dyadicSeg t h₂ idx₂` is contained in
`dyadicSeg t h₁ (idx₂ / 2^(h₂ - h₁))`. -/
theorem dyadicSeg_sub_ancestor {t h₁ h₂ idx₂ : ℕ} (h12 : h₁ ≤ h₂) (h2t : h₂ ≤ t) :
    (dyadicSeg t h₁ (idx₂ / 2 ^ (h₂ - h₁))).lo ≤ (dyadicSeg t h₂ idx₂).lo ∧
    (dyadicSeg t h₂ idx₂).hi ≤ (dyadicSeg t h₁ (idx₂ / 2 ^ (h₂ - h₁))).hi := by
  simp only [dyadicSeg]
  have hpow : 2 ^ (t - h₁) = 2 ^ (h₂ - h₁) * 2 ^ (t - h₂) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (h₂ - h₁) := Nat.two_pow_pos _
  have hlo : (idx₂ / 2 ^ (h₂ - h₁)) * 2 ^ (h₂ - h₁) ≤ idx₂ :=
    Nat.div_mul_le_self idx₂ (2 ^ (h₂ - h₁))
  have hhi : idx₂ + 1 ≤ (idx₂ / 2 ^ (h₂ - h₁) + 1) * 2 ^ (h₂ - h₁) := by
    have hdm := Nat.div_add_mod idx₂ (2 ^ (h₂ - h₁))
    have hml := Nat.mod_lt idx₂ hpos
    rw [Nat.mul_comm] at hdm
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hpow]
  constructor
  · calc (idx₂ / 2 ^ (h₂ - h₁)) * (2 ^ (h₂ - h₁) * 2 ^ (t - h₂))
        = ((idx₂ / 2 ^ (h₂ - h₁)) * 2 ^ (h₂ - h₁)) * 2 ^ (t - h₂) := by ring
      _ ≤ idx₂ * 2 ^ (t - h₂) := Nat.mul_le_mul_right _ hlo
  · calc (idx₂ + 1) * 2 ^ (t - h₂)
        ≤ ((idx₂ / 2 ^ (h₂ - h₁) + 1) * 2 ^ (h₂ - h₁)) * 2 ^ (t - h₂) :=
          Nat.mul_le_mul_right _ hhi
      _ = (idx₂ / 2 ^ (h₂ - h₁) + 1) * (2 ^ (h₂ - h₁) * 2 ^ (t - h₂)) := by ring

/-- If `dyadicSeg t h₂ idx₂` and `dyadicSeg t h₁ idx₁` (`h₁ ≤ h₂ ≤ t`) share a slot `τ`, then
`dyadicSeg t h₂ idx₂ ⊆ dyadicSeg t h₁ idx₁` and `idx₁ = idx₂ / 2^(h₂ - h₁)`. -/
theorem dyadicSeg_sub_of_share {t h₁ h₂ idx₁ idx₂ τ : ℕ} (h12 : h₁ ≤ h₂) (h2t : h₂ ≤ t)
    (hc₁ : (dyadicSeg t h₁ idx₁).contains τ) (hc₂ : (dyadicSeg t h₂ idx₂).contains τ) :
    idx₁ = idx₂ / 2 ^ (h₂ - h₁) ∧
    (dyadicSeg t h₁ idx₁).lo ≤ (dyadicSeg t h₂ idx₂).lo ∧
    (dyadicSeg t h₂ idx₂).hi ≤ (dyadicSeg t h₁ idx₁).hi := by
  have hsub := dyadicSeg_sub_ancestor (idx₂ := idx₂) h12 h2t
  have hc_anc : (dyadicSeg t h₁ (idx₂ / 2 ^ (h₂ - h₁))).contains τ :=
    ⟨hsub.1.trans hc₂.1, lt_of_lt_of_le hc₂.2 hsub.2⟩
  have heq : idx₁ = idx₂ / 2 ^ (h₂ - h₁) :=
    (dyadicSeg_idx_eq_div hc₁).trans (dyadicSeg_idx_eq_div hc_anc).symm
  exact ⟨heq, heq ▸ hsub.1, heq ▸ hsub.2⟩

/-- Children of `dyadicSeg t h idx` (`h < t`): left child `[lo, mid)` and right child `[mid, hi)`
partition `dyadicSeg t h idx`. -/
theorem dyadicSeg_children {t h idx : ℕ} (hlt : h < t) :
    (dyadicSeg t (h + 1) (2 * idx)).lo = (dyadicSeg t h idx).lo ∧
    (dyadicSeg t (h + 1) (2 * idx)).hi = (dyadicSeg t (h + 1) (2 * idx + 1)).lo ∧
    (dyadicSeg t (h + 1) (2 * idx + 1)).hi = (dyadicSeg t h idx).hi := by
  have hpow : 2 ^ (t - h) = 2 * 2 ^ (t - (h + 1)) := by
    have : t - h = (t - (h + 1)) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  simp only [dyadicSeg, hpow]
  refine ⟨by ring, trivial, by ring⟩

/-- Level-`H₁` subsegment `s < 2^(H₁ - H₀)` of `dyadicSeg t H₀ idx₀` equals
`dyadicSeg t H₁ (idx₀ * 2^(H₁ - H₀) + s)` and matches `IntervalPartition.uniform`. -/
theorem dyadicSeg_uniform_eq {t H₀ H₁ idx₀ s : ℕ} (h01 : H₀ ≤ H₁) (h1t : H₁ ≤ t) :
    (⟨(dyadicSeg t H₀ idx₀).lo + s * 2 ^ (t - H₁),
      (dyadicSeg t H₀ idx₀).lo + (s + 1) * 2 ^ (t - H₁)⟩ : TimeInterval) =
      dyadicSeg t H₁ (idx₀ * 2 ^ (H₁ - H₀) + s) := by
  have hpow : 2 ^ (t - H₀) = 2 ^ (H₁ - H₀) * 2 ^ (t - H₁) := by
    rw [← pow_add]; congr 1; omega
  ext <;> simp only [dyadicSeg, hpow] <;> ring

/-- Endpoint equality matching `IntervalPartition.uniform` on `dyadicSeg t H₀ idx₀`. -/
theorem dyadicSeg_hi_eq_uniform {t H₀ H₁ idx₀ : ℕ} (h01 : H₀ ≤ H₁) (h1t : H₁ ≤ t) :
    (dyadicSeg t H₀ idx₀).hi =
      (dyadicSeg t H₀ idx₀).lo + 2 ^ (H₁ - H₀) * 2 ^ (t - H₁) := by
  have hpow : 2 ^ (t - H₀) = 2 ^ (H₁ - H₀) * 2 ^ (t - H₁) := by
    rw [← pow_add]; congr 1; omega
  simp only [dyadicSeg, hpow]
  ring

end Dyadic

/-! ### Fixed-point binary-tree chain breaking (`G*`) -/

section FixedPoint

variable {J : Type*}

/-- Monotonicity of `earliestSlot`, `latestSlot`, and `isForcedInto` under enlarging `G`. -/
theorem isForcedInto_mono_guess {prec : J → J → Prop} [DecidableRel prec]
    {I seg : TimeInterval} {G₁ G₂ : Finset J} {σ : J → ℕ} (hsub : G₁ ⊆ G₂) {j : J}
    (hf : isForcedInto prec I G₁ σ j seg) :
    isForcedInto prec I G₂ σ j seg := by
  have h1 : earliestSlot prec I G₁ σ j ≤ earliestSlot prec I G₂ σ j := by
    rw [earliestSlot_le_iff]
    refine ⟨le_earliestSlot_iff.mpr (Or.inl le_rfl), fun g hg hgj => ?_⟩
    exact le_earliestSlot_iff.mpr (Or.inr ⟨g, hsub hg, hgj, le_rfl⟩)
  have h2 : latestSlot prec I G₂ σ j ≤ latestSlot prec I G₁ σ j := by
    rw [le_latestSlot_iff]
    refine ⟨(le_latestSlot_iff (prec := prec)).mp le_rfl |>.1, fun g hg hjg => ?_⟩
    exact latestSlot_le_iff.mpr (Or.inr ⟨g, hsub hg, hjg, le_rfl⟩)
  exact ⟨hf.1, hf.2.1.trans h1, h2.trans hf.2.2⟩

/-- Enlarging `seg` preserves `isForcedInto`. -/
theorem isForcedInto_mono_seg {prec : J → J → Prop} [DecidableRel prec]
    {I seg₁ seg₂ : TimeInterval} {G : Finset J} {σ : J → ℕ} {j : J}
    (hlo : seg₂.lo ≤ seg₁.lo) (hhi : seg₁.hi ≤ seg₂.hi)
    (hf : isForcedInto prec I G σ j seg₁) :
    isForcedInto prec I G σ j seg₂ :=
  ⟨by have := hf.1; omega, hlo.trans hf.2.1, hf.2.2.trans hhi⟩

/-- A job `j ∉ G` is `(h, idx)`-flexible relative to `(G, sOpt)` on `[0, 2^t)` if it is forced
into `dyadicSeg t h idx` and NOT forced into either of its two level-`(h + 1)` children. -/
@[expose] def isDyadicFlex (prec : J → J → Prop) [DecidableRel prec] (t : ℕ)
    (G : Finset J) (sOpt : J → ℕ) (h idx : ℕ) (j : J) : Prop :=
  j ∉ G ∧
  isForcedInto prec ⟨0, 2 ^ t⟩ G sOpt j (dyadicSeg t h idx) ∧
  ¬ isForcedInto prec ⟨0, 2 ^ t⟩ G sOpt j (dyadicSeg t (h + 1) (2 * idx)) ∧
  ¬ isForcedInto prec ⟨0, 2 ^ t⟩ G sOpt j (dyadicSeg t (h + 1) (2 * idx + 1))

/-- Certificate for a fixed-point guessed set `G*` across all binary dyadic levels of `[0, 2^t)`
with chain threshold parameter `F`. -/
structure FixedPointG (m : ℕ) (prec : J → J → Prop) [DecidableRel prec] (t F : ℕ) (sOpt : J → ℕ)
    where
  /-- Global guessed job set `G*`. -/
  G : Finset J
  /-- Chronological insertion step when each `g ∈ G` was added. -/
  birth : J → ℕ
  /-- Binary level `h < t` at which each `g ∈ G` was added. -/
  birthLevel : J → ℕ
  /-- Binary interval index `idx < 2^h` at which each `g ∈ G` was added. -/
  birthIdx : J → ℕ
  /-- Every `g ∈ G` was added at an active level (`2 * F ≤ 2^(t - birthLevel g)`) and was forced
  into its creation dyadic interval by strictly earlier jobs of `G`. -/
  birth_forced : ∀ g ∈ G,
    birthLevel g < t ∧ 2 * F ≤ 2 ^ (t - birthLevel g) ∧ birthIdx g < 2 ^ birthLevel g ∧
    (dyadicSeg t (birthLevel g) (birthIdx g)).contains (sOpt g) ∧
    isForcedInto prec ⟨0, 2 ^ t⟩ (G.filter fun u => birth u < birth g) sOpt g
      (dyadicSeg t (birthLevel g) (birthIdx g))
  /-- Every binary dyadic interval `(h, idx)` contributes at most `4 * m * F` jobs to `G`. -/
  card_tag_le : ∀ h < t, ∀ idx < 2 ^ h,
    #(G.filter fun g => birthLevel g = h ∧ birthIdx g = idx) ≤ 4 * m * F
  /-- Fixed-point property: at every active binary level `h < t` with `2 * F ≤ 2^(t - h)` and
  every `idx < 2^h`, every precedence chain of `(h, idx)`-flexible jobs has length
  `< 2^(t - h) / F`. -/
  no_long_chain : ∀ h < t, 2 * F ≤ 2 ^ (t - h) → ∀ idx < 2 ^ h, ∀ c : List J,
    c.IsChain prec → (∀ z ∈ c, isDyadicFlex prec t G sOpt h idx z) →
    c.length < 2 ^ (t - h) / F

/-- Deepest binary level `h ≤ t` at which `j` is forced by `G` into some dyadic interval. -/
def maxForcedLevel (prec : J → J → Prop) [DecidableRel prec] (t : ℕ)
    (G : Finset J) (sOpt : J → ℕ) (j : J) : ℕ :=
  ((Finset.range (t + 1)).filter fun h =>
    ∃ idx < 2 ^ h, isForcedInto prec ⟨0, 2 ^ t⟩ G sOpt j (dyadicSeg t h idx)).sup id

private theorem maxForcedLevel_le_t (prec : J → J → Prop) [DecidableRel prec] (t : ℕ)
    (G : Finset J) (sOpt : J → ℕ) (j : J) :
    maxForcedLevel prec t G sOpt j ≤ t := by
  unfold maxForcedLevel
  rw [Finset.sup_le_iff]
  intro h hh
  have := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
  dsimp only [id]
  omega

private theorem le_maxForcedLevel_of_forced {prec : J → J → Prop} [DecidableRel prec] {t h idx : ℕ}
    {G : Finset J} {sOpt : J → ℕ} {j : J} (hht : h ≤ t) (hidx : idx < 2 ^ h)
    (hf : isForcedInto prec ⟨0, 2 ^ t⟩ G sOpt j (dyadicSeg t h idx)) :
    h ≤ maxForcedLevel prec t G sOpt j := by
  unfold maxForcedLevel
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), idx, hidx, hf⟩)

private theorem maxForcedLevel_mono_guess {prec : J → J → Prop} [DecidableRel prec] {t : ℕ}
    {G₁ G₂ : Finset J} {sOpt : J → ℕ} (hsub : G₁ ⊆ G₂) (j : J) :
    maxForcedLevel prec t G₁ sOpt j ≤ maxForcedLevel prec t G₂ sOpt j := by
  unfold maxForcedLevel
  refine Finset.sup_mono ?_
  intro h hh
  rw [Finset.mem_filter] at hh ⊢
  obtain ⟨idx, hidx, hf⟩ := hh.2
  exact ⟨hh.1, idx, hidx, isForcedInto_mono_guess hsub hf⟩

private theorem maxForcedLevel_eq_of_flex [Fintype J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {t h idx : ℕ} {G : Finset J} {sOpt : J → ℕ}
    (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt)
    (hlt : h < t) (hidx : idx < 2 ^ h) {j : J}
    (hflex : isDyadicFlex prec t G sOpt h idx j) :
    maxForcedLevel prec t G sOpt j = h := by
  apply le_antisymm
  · unfold maxForcedLevel
    rw [Finset.sup_le_iff]
    intro h' hh'
    rw [Finset.mem_filter, Finset.mem_range] at hh'
    obtain ⟨idx', hidx', hf'⟩ := hh'.2
    dsimp only [id]
    by_contra hgt
    push Not at hgt
    have hj_win := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ G)
      (fun _ _ => rfl) (Finset.mem_univ j)
    have hcont_h : (dyadicSeg t h idx).contains (sOpt j) :=
      ⟨hflex.2.1.2.1.trans hj_win.1, lt_of_lt_of_le hj_win.2 hflex.2.1.2.2⟩
    have hcont_h' : (dyadicSeg t h' idx').contains (sOpt j) :=
      ⟨hf'.2.1.trans hj_win.1, lt_of_lt_of_le hj_win.2 hf'.2.2⟩
    have h1 : h + 1 ≤ h' := by omega
    have hsub1 := dyadicSeg_sub_ancestor (idx₂ := idx') h1 (by omega : h' ≤ t)
    set cidx := idx' / 2 ^ (h' - (h + 1))
    have hc_cont : (dyadicSeg t (h + 1) cidx).contains (sOpt j) :=
      ⟨hsub1.1.trans hcont_h'.1, lt_of_lt_of_le hcont_h'.2 hsub1.2⟩
    have hshare := dyadicSeg_sub_of_share (Nat.le_succ h) (by omega : h + 1 ≤ t) hcont_h hc_cont
    have hdiv2 : idx = cidx / 2 := by simpa using hshare.1
    have hfc : isForcedInto prec ⟨0, 2 ^ t⟩ G sOpt j (dyadicSeg t (h + 1) cidx) :=
      isForcedInto_mono_seg hsub1.1 hsub1.2 hf'
    have hcases : cidx = 2 * idx ∨ cidx = 2 * idx + 1 := by omega
    rcases hcases with heq | heq
    · rw [heq] at hfc; exact hflex.2.2.1 hfc
    · rw [heq] at hfc; exact hflex.2.2.2 hfc
  · exact le_maxForcedLevel_of_forced hlt.le hidx hflex.2.1

/-- Potential of a job `j` relative to `G`: `0` if `j ∈ G`, else `t + 1 - maxForcedLevel G j`. -/
private def jobPotential [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec] (t : ℕ)
    (G : Finset J) (sOpt : J → ℕ) (j : J) : ℕ :=
  if j ∈ G then 0 else t + 1 - maxForcedLevel prec t G sOpt j

private theorem jobPotential_mono [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {t : ℕ} {G₁ G₂ : Finset J} {sOpt : J → ℕ} (hsub : G₁ ⊆ G₂) (j : J) :
    jobPotential prec t G₂ sOpt j ≤ jobPotential prec t G₁ sOpt j := by
  unfold jobPotential
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact Nat.zero_le _
  · exact False.elim (h2 (hsub h1))
  · exact Nat.sub_le_sub_left (maxForcedLevel_mono_guess hsub j) _

/-- Existence of a fixed-point `FixedPointG` for any feasible schedule `sOpt` on `[0, 2^t)` and
any positive threshold parameter `F > 0`. -/
theorem exists_fixedPointG [Fintype J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    (hord : IsStrictOrder J prec) {t F : ℕ} (hF : 0 < F) {sOpt : J → ℕ}
    (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt) :
    Nonempty (FixedPointG m prec t F sOpt) := by
  classical
  -- Strong induction on total potential `∑ j : J, jobPotential G j`.
  suffices hrec : ∀ (pot : ℕ) (G : Finset J) (birth birthLevel birthIdx : J → ℕ)
      (stepCount : ℕ) (done : ℕ → ℕ → Finset J),
      ∑ j : J, jobPotential prec t G sOpt j ≤ pot →
      (∀ g ∈ G, birth g < stepCount) →
      (∀ g ∈ G,
        birthLevel g < t ∧ 2 * F ≤ 2 ^ (t - birthLevel g) ∧ birthIdx g < 2 ^ birthLevel g ∧
        (dyadicSeg t (birthLevel g) (birthIdx g)).contains (sOpt g) ∧
        isForcedInto prec ⟨0, 2 ^ t⟩ (G.filter fun u => birth u < birth g) sOpt g
          (dyadicSeg t (birthLevel g) (birthIdx g))) →
      (∀ h < t, ∀ idx < 2 ^ h,
        done h idx ⊆ Finset.univ.filter (fun j => (dyadicSeg t h idx).contains (sOpt j)) ∧
        (∀ j ∈ done h idx, j ∈ G ∨
          isForcedInto prec ⟨0, 2 ^ t⟩ G sOpt j (dyadicSeg t (h + 1) (2 * idx)) ∨
          isForcedInto prec ⟨0, 2 ^ t⟩ G sOpt j (dyadicSeg t (h + 1) (2 * idx + 1))) ∧
        (2 ^ (t - h) / F) * #(G.filter fun g => birthLevel g = h ∧ birthIdx g = idx) ≤
          2 * #(done h idx)) →
      Nonempty (FixedPointG m prec t F sOpt) by
    refine hrec (∑ j : J, jobPotential prec t ∅ sOpt j) ∅ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      0 (fun _ _ => ∅) le_rfl (by simp) (by simp) ?_
    intro h _ idx _
    exact ⟨Finset.empty_subset _, by simp, by simp⟩
  intro pot
  induction pot using Nat.strong_induction_on with
  | ind pot ih =>
    intro G birth birthLevel birthIdx stepCount done hpot hstep hbf hdone
    by_cases hbreak : ∃ h < t, 2 * F ≤ 2 ^ (t - h) ∧ ∃ idx < 2 ^ h, ∃ c : List J,
        c.IsChain prec ∧ (∀ z ∈ c, isDyadicFlex prec t G sOpt h idx z) ∧
        2 ^ (t - h) / F ≤ c.length
    · obtain ⟨h, hht, h2F, idx, hidx, c, hcChain, hcFlex, hcLen⟩ := hbreak
      have hLh_ge2 : 2 ≤ 2 ^ (t - h) / F := (Nat.le_div_iff_mul_le hF).mpr (by linarith)
      have hcNe : c ≠ [] := by intro hnil; subst hnil; simp at hcLen; omega
      -- Along a precedence chain `c`, `sOpt` is strictly increasing, so `c.Nodup`.
      have hcSopt_lt : ∀ i j (hi : i < c.length) (hj : j < c.length), i < j →
          prec c[i] c[j] ∧ sOpt c[i] < sOpt c[j] := by
        have hrel := List.isChain_iff_getElem.mp hcChain
        intro i j hi hj hij
        have hp : prec c[i] c[j] := by
          induction j with
          | zero => omega
          | succ j ihj =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
            · exact hrel i (by omega)
            · exact hord.trans _ _ _ (ihj (by omega) hlt) (hrel j (by omega))
        have hlt_opt := hOpt.prec_le _ (Finset.mem_univ _) _ (Finset.mem_univ _) hp
        exact ⟨hp, by omega⟩
      have hcNodup : c.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        dsimp only at heq
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := (hcSopt_lt i j hi hj hlt).2; rw [heq] at this; omega
        · have := (hcSopt_lt j i hj hi hgt).2; rw [heq] at this; omega
      -- Split `c` at midpoint `mid = (dyadicSeg t (h + 1) (2 * idx)).hi`.
      obtain ⟨hLlo, hmid_eq, hRhi⟩ := dyadicSeg_children (idx := idx) hht
      set mid := (dyadicSeg t (h + 1) (2 * idx)).hi
      set cL := c.filter fun z => decide (sOpt z < mid)
      set cR := c.filter fun z => decide (mid ≤ sOpt z)
      let addSet : Finset J :=
        (match cL.getLast? with | some g => {g} | none => ∅) ∪
        (match cR.head? with | some g => {g} | none => ∅)
      have hadd_sub_c : addSet ⊆ c.toFinset := by
        intro g hg
        simp only [addSet, Finset.mem_union] at hg
        rcases hg with hL | hR
        · cases hget : cL.getLast? with
          | none => simp [hget] at hL
          | some gL =>
            simp only [hget, Finset.mem_singleton] at hL
            have hmemL : gL ∈ cL := List.mem_of_getLast? hget
            rw [hL]
            exact List.mem_toFinset.mpr (List.mem_filter.mp hmemL).1
        · cases hget : cR.head? with
          | none => simp [hget] at hR
          | some gR =>
            simp only [hget, Finset.mem_singleton] at hR
            have hmemR : gR ∈ cR := List.mem_of_head? hget
            rw [hR]
            exact List.mem_toFinset.mpr (List.mem_filter.mp hmemR).1
      have hadd_card : #addSet ≤ 2 := by
        have h1 : #(match cL.getLast? with | some g => ({g} : Finset J) | none => ∅) ≤ 1 := by
          cases cL.getLast? <;> simp
        have h2 : #(match cR.head? with | some g => ({g} : Finset J) | none => ∅) ≤ 1 := by
          cases cR.head? <;> simp
        exact (Finset.card_union_le _ _).trans (by omega)
      have hadd_disj : Disjoint G addSet := by
        rw [Finset.disjoint_right]
        intro g hg
        exact (hcFlex g (List.mem_toFinset.mp (hadd_sub_c hg))).1
      -- Every `z ∈ c` either enters `addSet` or is forced by `G ∪ addSet` into a child interval.
      set G' := G ∪ addSet
      have hz_resolved : ∀ z ∈ c, z ∈ G' ∨
          isForcedInto prec ⟨0, 2 ^ t⟩ G' sOpt z (dyadicSeg t (h + 1) (2 * idx)) ∨
          isForcedInto prec ⟨0, 2 ^ t⟩ G' sOpt z (dyadicSeg t (h + 1) (2 * idx + 1)) := by
        intro z hz
        have hzf := hcFlex z hz
        have hzf' : isForcedInto prec ⟨0, 2 ^ t⟩ G' sOpt z (dyadicSeg t h idx) :=
          isForcedInto_mono_guess Finset.subset_union_left hzf.2.1
        by_cases hzm : sOpt z < mid
        · have hzL : z ∈ cL := List.mem_filter.mpr ⟨hz, by simp [hzm]⟩
          have hcLne : cL ≠ [] := List.ne_nil_of_mem hzL
          obtain ⟨gL, hgL⟩ : ∃ gL, cL.getLast? = some gL := Option.isSome_iff_exists.mp
            (by rw [List.getLast?_eq_some_getLast hcLne]; rfl)
          have hgL_add : gL ∈ addSet := by
            dsimp only [addSet]
            rw [hgL]
            exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          by_cases hzg : z = gL
          · exact Or.inl (Finset.mem_union_right _ (hzg ▸ hgL_add))
          · -- Since `gL` is the last element of `cL`, `sOpt z < sOpt gL` and `prec z gL`.
            have hgL_in : gL ∈ cL := List.mem_of_getLast? hgL
            have hgL_c : gL ∈ c := (List.mem_filter.mp hgL_in).1
            have hgL_lt : sOpt gL < mid := of_decide_eq_true (List.mem_filter.mp hgL_in).2
            obtain ⟨iz, hiz, hgetz⟩ := List.getElem_of_mem hz
            obtain ⟨ig, hig, hgetg⟩ := List.getElem_of_mem hgL_c
            have hiz_lt_ig : iz < ig := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with heq | hgt
              · subst heq; exact hzg (hgetz.symm.trans hgetg)
              · have hsg_lt_sz := (hcSopt_lt ig iz hig hiz hgt).2
                rw [hgetg, hgetz] at hsg_lt_sz
                have hcL_ord : cL.Pairwise fun a b => sOpt a < sOpt b := by
                  have hc_ord : c.Pairwise fun a b => sOpt a < sOpt b := by
                    rw [List.pairwise_iff_getElem]
                    intro a b ha hb hab; exact (hcSopt_lt a b ha hb hab).2
                  exact hc_ord.filter _
                have hlast_max : ∀ y ∈ cL, y ≠ gL → sOpt y < sOpt gL := by
                  have hsnoc := List.dropLast_append_getLast hcLne
                  have hgl_eq : cL.getLast hcLne = gL := by
                    have := List.getLast?_eq_some_getLast hcLne
                    rw [hgL] at this; cases this; rfl
                  rw [hgl_eq] at hsnoc
                  rw [← hsnoc, List.pairwise_append] at hcL_ord
                  intro y hy hne
                  rw [← hsnoc, List.mem_append, List.mem_singleton] at hy
                  rcases hy with hyD | rfl
                  · exact hcL_ord.2.2 y hyD gL List.mem_cons_self
                  · exact absurd rfl hne
                have := hlast_max z hzL hzg
                omega
            have hpzg : prec z gL := by
              rw [← hgetz, ← hgetg]; exact (hcSopt_lt iz ig hiz hig hiz_lt_ig).1
            refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
            · have := dyadicSeg_bounds (t := t) (h := h + 1) (idx := 2 * idx) (by omega)
                (by rw [pow_succ]; omega)
              exact this.1
            · rw [hLlo]; exact hzf'.2.1
            · exact (latestSlot_le_iff.mpr (Or.inr ⟨gL, Finset.mem_union_right _ hgL_add, hpzg,
                le_rfl⟩)).trans hgL_lt.le
        · push Not at hzm
          have hzR : z ∈ cR := List.mem_filter.mpr ⟨hz, by simp [hzm]⟩
          have hcRne : cR ≠ [] := List.ne_nil_of_mem hzR
          obtain ⟨gR, hgR⟩ : ∃ gR, cR.head? = some gR := Option.isSome_iff_exists.mp
            (by rw [List.head?_eq_some_head hcRne]; rfl)
          have hgR_add : gR ∈ addSet := by
            dsimp only [addSet]
            rw [hgR]
            exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          by_cases hzg : z = gR
          · exact Or.inl (Finset.mem_union_right _ (hzg ▸ hgR_add))
          · have hgR_in : gR ∈ cR := List.mem_of_head? hgR
            have hgR_c : gR ∈ c := (List.mem_filter.mp hgR_in).1
            have hgR_ge : mid ≤ sOpt gR := of_decide_eq_true (List.mem_filter.mp hgR_in).2
            obtain ⟨iz, hiz, hgetz⟩ := List.getElem_of_mem hz
            obtain ⟨ig, hig, hgetg⟩ := List.getElem_of_mem hgR_c
            have hig_lt_iz : ig < iz := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with heq | hgt
              · subst heq; exact hzg (hgetz.symm.trans hgetg)
              · have hsz_lt_sg := (hcSopt_lt iz ig hiz hig hgt).2
                rw [hgetz, hgetg] at hsz_lt_sg
                have hcR_ord : cR.Pairwise fun a b => sOpt a < sOpt b := by
                  have hc_ord : c.Pairwise fun a b => sOpt a < sOpt b := by
                    rw [List.pairwise_iff_getElem]
                    intro a b ha hb hab; exact (hcSopt_lt a b ha hb hab).2
                  exact hc_ord.filter _
                have hhead_min : ∀ y ∈ cR, y ≠ gR → sOpt gR < sOpt y := by
                  have hcons := List.cons_head_tail hcRne
                  have hgr_eq : cR.head hcRne = gR := by
                    have := List.head?_eq_some_head hcRne
                    rw [hgR] at this; cases this; rfl
                  rw [hgr_eq] at hcons
                  rw [← hcons, List.pairwise_cons] at hcR_ord
                  intro y hy hne
                  rw [← hcons, List.mem_cons] at hy
                  rcases hy with rfl | hyT
                  · exact absurd rfl hne
                  · exact hcR_ord.1 y hyT
                have := hhead_min z hzR hzg
                omega
            have hpgz : prec gR z := by
              rw [← hgetg, ← hgetz]; exact (hcSopt_lt ig iz hig hiz hig_lt_iz).1
            refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
            · have := dyadicSeg_bounds (t := t) (h := h + 1) (idx := 2 * idx + 1) (by omega)
                (by rw [pow_succ]; omega)
              exact this.1
            · rw [← hmid_eq]
              exact hgR_ge.trans (Nat.le_succ _ |>.trans (le_earliestSlot_iff.mpr
                (Or.inr ⟨gR, Finset.mem_union_right _ hgR_add, hpgz, le_rfl⟩)))
            · rw [hRhi]; exact hzf'.2.2
      -- Potential strictly drops for every `z ∈ c` (and `c` is nonempty!).
      have hpot_drop : ∑ j : J, jobPotential prec t G' sOpt j < pot := by
        obtain ⟨z₀, hz₀⟩ := List.exists_mem_of_ne_nil c hcNe
        have hz₀_lt : jobPotential prec t G' sOpt z₀ < jobPotential prec t G sOpt z₀ := by
          have hzf := hcFlex z₀ hz₀
          have hml := maxForcedLevel_eq_of_flex hOpt hht hidx hzf
          have hpot0 : jobPotential prec t G sOpt z₀ = t + 1 - h := by
            simp [jobPotential, hzf.1, hml]
          rw [hpot0]
          rcases hz_resolved z₀ hz₀ with hzG' | hfL | hfR
          · simp only [jobPotential, hzG', ↓reduceIte]; omega
          · by_cases hzG' : z₀ ∈ G'
            · simp only [jobPotential, hzG', ↓reduceIte]; omega
            · have hge : h + 1 ≤ maxForcedLevel prec t G' sOpt z₀ :=
                le_maxForcedLevel_of_forced (by omega) (by rw [pow_succ]; omega) hfL
              simp only [jobPotential, hzG', ↓reduceIte]; omega
          · by_cases hzG' : z₀ ∈ G'
            · simp only [jobPotential, hzG', ↓reduceIte]; omega
            · have hge : h + 1 ≤ maxForcedLevel prec t G' sOpt z₀ :=
                le_maxForcedLevel_of_forced (by omega) (by rw [pow_succ]; omega) hfR
              simp only [jobPotential, hzG', ↓reduceIte]; omega
        have hlt_sum : ∑ j : J, jobPotential prec t G' sOpt j <
            ∑ j : J, jobPotential prec t G sOpt j :=
          Finset.sum_lt_sum (fun j _ => jobPotential_mono Finset.subset_union_left j)
            ⟨z₀, Finset.mem_univ z₀, hz₀_lt⟩
        omega
      -- Update state and apply IH!
      let birth' := fun j => if j ∈ addSet then stepCount else birth j
      let birthLevel' := fun j => if j ∈ addSet then h else birthLevel j
      let birthIdx' := fun j => if j ∈ addSet then idx else birthIdx j
      let done' := fun h' idx' =>
        if h' = h ∧ idx' = idx then done h idx ∪ c.toFinset else done h' idx'
      refine ih (∑ j : J, jobPotential prec t G' sOpt j) hpot_drop
        G' birth' birthLevel' birthIdx' (stepCount + 1) done' le_rfl ?_ ?_ ?_
      · intro g hg
        rcases Finset.mem_union.mp hg with hgG | hgA
        · have hnotA : g ∉ addSet := Finset.disjoint_left.mp hadd_disj hgG
          have := hstep g hgG
          simp only [birth', hnotA, ↓reduceIte]; omega
        · simp only [birth', hgA, ↓reduceIte]; omega
      · intro g hg
        rcases Finset.mem_union.mp hg with hgG | hgA
        · have hnotA : g ∉ addSet := Finset.disjoint_left.mp hadd_disj hgG
          have hfilt : (G'.filter fun u => birth' u < birth' g) =
              G.filter fun u => birth u < birth g := by
            ext u
            simp only [Finset.mem_filter, G', Finset.mem_union, birth', hnotA, ↓reduceIte]
            constructor
            · rintro ⟨huG | huA, hlt⟩
              · have huNotA : u ∉ addSet := Finset.disjoint_left.mp hadd_disj huG
                simp only [huNotA, ↓reduceIte] at hlt
                exact ⟨huG, hlt⟩
              · simp only [huA, ↓reduceIte] at hlt
                have := hstep g hgG; omega
            · rintro ⟨huG, hlt⟩
              have huNotA : u ∉ addSet := Finset.disjoint_left.mp hadd_disj huG
              exact ⟨Or.inl huG, by simp [huNotA, hlt]⟩
          simp only [birthLevel', birthIdx', hnotA, ↓reduceIte, hfilt]
          exact hbf g hgG
        · have hfilt : (G'.filter fun u => birth' u < birth' g) = G := by
            ext u
            simp only [Finset.mem_filter, G', Finset.mem_union, birth', hgA, ↓reduceIte]
            constructor
            · rintro ⟨huG | huA, hlt⟩
              · exact huG
              · simp [huA] at hlt
            · intro huG
              have huNotA : u ∉ addSet := Finset.disjoint_left.mp hadd_disj huG
              exact ⟨Or.inl huG, by simp [huNotA, hstep u huG]⟩
          have hgf := hcFlex g (List.mem_toFinset.mp (hadd_sub_c hgA))
          have hg_win := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ G)
            (fun _ _ => rfl) (Finset.mem_univ g)
          have hg_cont : (dyadicSeg t h idx).contains (sOpt g) :=
            ⟨hgf.2.1.2.1.trans hg_win.1, lt_of_lt_of_le hg_win.2 hgf.2.1.2.2⟩
          simp only [birthLevel', birthIdx', hgA, ↓reduceIte, hfilt]
          exact ⟨hht, h2F, hidx, hg_cont, hgf.2.1⟩
      · intro h' hh' idx' hidx'
        obtain ⟨hd_sub, hd_res, hd_card⟩ := hdone h' hh' idx' hidx'
        have hres_mono : ∀ z ∈ done h' idx', z ∈ G' ∨
            isForcedInto prec ⟨0, 2 ^ t⟩ G' sOpt z (dyadicSeg t (h' + 1) (2 * idx')) ∨
            isForcedInto prec ⟨0, 2 ^ t⟩ G' sOpt z (dyadicSeg t (h' + 1) (2 * idx' + 1)) := by
          intro z hz
          rcases hd_res z hz with h1 | h2 | h3
          · exact Or.inl (Finset.mem_union_left _ h1)
          · exact Or.inr (Or.inl (isForcedInto_mono_guess Finset.subset_union_left h2))
          · exact Or.inr (Or.inr (isForcedInto_mono_guess Finset.subset_union_left h3))
        by_cases heq : h = h' ∧ idx = idx'
        · rcases heq with ⟨rfl, rfl⟩
          simp only [done', and_self, ↓reduceIte]
          have hc_sub_seg : c.toFinset ⊆
              Finset.univ.filter (fun j => (dyadicSeg t h idx).contains (sOpt j)) := by
            intro z hz
            have hzf := hcFlex z (List.mem_toFinset.mp hz)
            have hz_win := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ G)
              (fun _ _ => rfl) (Finset.mem_univ z)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
              hzf.2.1.2.1.trans hz_win.1, lt_of_lt_of_le hz_win.2 hzf.2.1.2.2⟩
          have hdisj_dc : Disjoint (done h idx) c.toFinset := by
            rw [Finset.disjoint_left]
            intro z hzd hzc
            have hzf := hcFlex z (List.mem_toFinset.mp hzc)
            rcases hd_res z hzd with h1 | h2 | h3
            · exact hzf.1 h1
            · exact hzf.2.2.1 h2
            · exact hzf.2.2.2 h3
          refine ⟨Finset.union_subset hd_sub hc_sub_seg, ?_, ?_⟩
          · intro z hz
            rcases Finset.mem_union.mp hz with hzd | hzc
            · exact hres_mono z hzd
            · exact hz_resolved z (List.mem_toFinset.mp hzc)
          · have htag_sub : (G'.filter fun g => birthLevel' g = h ∧ birthIdx' g = idx) ⊆
                (G.filter fun g => birthLevel g = h ∧ birthIdx g = idx) ∪ addSet := by
              intro g hg
              rw [Finset.mem_filter] at hg
              rcases Finset.mem_union.mp hg.1 with hgG | hgA
              · have hnotA : g ∉ addSet := Finset.disjoint_left.mp hadd_disj hgG
                simp only [birthLevel', birthIdx', hnotA, ↓reduceIte] at hg
                exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgG, hg.2⟩)
              · exact Finset.mem_union_right _ hgA
            have htag_card : #(G'.filter fun g => birthLevel' g = h ∧ birthIdx' g = idx) ≤
                #(G.filter fun g => birthLevel g = h ∧ birthIdx g = idx) + 2 :=
              (Finset.card_le_card htag_sub).trans
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hadd_card _))
            rw [Finset.card_union_of_disjoint hdisj_dc, List.toFinset_card_of_nodup hcNodup]
            calc (2 ^ (t - h) / F) * #(G'.filter fun g => birthLevel' g = h ∧ birthIdx' g = idx)
                ≤ (2 ^ (t - h) / F) *
                    (#(G.filter fun g => birthLevel g = h ∧ birthIdx g = idx) + 2) :=
                  Nat.mul_le_mul_left _ htag_card
              _ = (2 ^ (t - h) / F) * #(G.filter fun g => birthLevel g = h ∧ birthIdx g = idx) +
                    2 * (2 ^ (t - h) / F) := by ring
              _ ≤ 2 * #(done h idx) + 2 * c.length := Nat.add_le_add hd_card (by omega)
              _ = 2 * (#(done h idx) + c.length) := by ring
        · have heq' : ¬ (h' = h ∧ idx' = idx) := fun ⟨h1, h2⟩ => heq ⟨h1.symm, h2.symm⟩
          simp only [done', heq', ↓reduceIte]
          have htag_eq : (G'.filter fun g => birthLevel' g = h' ∧ birthIdx' g = idx') =
              G.filter fun g => birthLevel g = h' ∧ birthIdx g = idx' := by
            ext g
            simp only [Finset.mem_filter, G', Finset.mem_union, birthLevel', birthIdx']
            constructor
            · rintro ⟨hgG | hgA, h1, h2⟩
              · have hnotA : g ∉ addSet := Finset.disjoint_left.mp hadd_disj hgG
                simp only [hnotA, ↓reduceIte] at h1 h2
                exact ⟨hgG, h1, h2⟩
              · simp only [hgA, ↓reduceIte] at h1 h2
                exact absurd ⟨h1, h2⟩ heq
            · rintro ⟨hgG, h1, h2⟩
              have hnotA : g ∉ addSet := Finset.disjoint_left.mp hadd_disj hgG
              exact ⟨Or.inl hgG, by simp [hnotA, h1], by simp [hnotA, h2]⟩
          rw [htag_eq]
          exact ⟨hd_sub, hres_mono, hd_card⟩
    · -- Fixed point reached!
      push Not at hbreak
      refine ⟨⟨G, birth, birthLevel, birthIdx, hbf, ?_, hbreak⟩⟩
      intro h hht idx hidx
      obtain ⟨hd_sub, _, hd_card⟩ := hdone h hht idx hidx
      by_cases h2F : 2 * F ≤ 2 ^ (t - h)
      · have hLh_pos : 0 < 2 ^ (t - h) / F := by
          have : 2 ≤ 2 ^ (t - h) / F := (Nat.le_div_iff_mul_le hF).mpr (by linarith)
          omega
        have hdone_le : #(done h idx) ≤ m * 2 ^ (t - h) := by
          have hf_sub : IsFeasibleOn m prec (dyadicSeg t h idx)
              (Finset.univ.filter fun j => (dyadicSeg t h idx).contains (sOpt j)) sOpt :=
            ⟨fun j hj => (Finset.mem_filter.mp hj).2,
             fun u _ v _ huv => hOpt.prec_le u (Finset.mem_univ u) v (Finset.mem_univ v) huv,
             fun τ => (Finset.card_le_card (Finset.filter_subset_filter _
               (Finset.filter_subset _ _))).trans (hOpt.card_le τ)⟩
          exact (Finset.card_le_card hd_sub).trans
            (by simpa only [dyadicSeg_len] using hf_sub.card_le_mul_len)
        have hlen_le : 2 ^ (t - h) ≤ 2 * F * (2 ^ (t - h) / F) := by
          have hdm := Nat.div_add_mod (2 ^ (t - h)) F
          have hml := Nat.mod_lt (2 ^ (t - h)) hF
          have hdiv_ge : 1 ≤ 2 ^ (t - h) / F := by omega
          nlinarith
        have hmul : (2 ^ (t - h) / F) *
            #(G.filter fun g => birthLevel g = h ∧ birthIdx g = idx) ≤
            (2 ^ (t - h) / F) * (4 * m * F) := by
          calc (2 ^ (t - h) / F) * #(G.filter fun g => birthLevel g = h ∧ birthIdx g = idx)
              ≤ 2 * #(done h idx) := hd_card
            _ ≤ 2 * (m * 2 ^ (t - h)) := Nat.mul_le_mul_left 2 hdone_le
            _ ≤ 2 * (m * (2 * F * (2 ^ (t - h) / F))) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left m hlen_le)
            _ = (2 ^ (t - h) / F) * (4 * m * F) := by ring
        exact Nat.le_of_mul_le_mul_left hmul hLh_pos
      · have hemp : (G.filter fun g => birthLevel g = h ∧ birthIdx g = idx) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g hg ⟨h1, _⟩
          have := (hbf g hg).2.1
          rw [h1] at this
          exact h2F this
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _

end FixedPoint

/-! ### Repaired Proposition 1 (`repaired_prop_unique`) and Boundary-Closure Exactness -/

section RepairedPropAndBoundaryClosure

variable {J : Type*}

/-- Unique deepest forced binary level `h*(j) ≤ t` of `j` relative to `fp.G`. -/
def deepestLevel {m : ℕ} {prec : J → J → Prop} [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ}
    (fp : FixedPointG m prec t F sOpt) (j : J) : ℕ :=
  maxForcedLevel prec t fp.G sOpt j

/-- Unique deepest forced binary interval index `idx*(j) = sOpt j / 2^(t - h*(j))`. -/
def deepestIdx {m : ℕ} {prec : J → J → Prop} [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ}
    (fp : FixedPointG m prec t F sOpt) (j : J) : ℕ :=
  sOpt j / 2 ^ (t - deepestLevel fp j)

/-- Unique superlevel `s*(j) = h*(j) / ρ` of `j ∈ univ \ fp.G` for superlevel block width `ρ`. -/
@[expose] def superLevel {m : ℕ} {prec : J → J → Prop} [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ}
    (ρ : ℕ) (fp : FixedPointG m prec t F sOpt) (j : J) : ℕ :=
  deepestLevel fp j / ρ

/-- Characterization of `superLevel ρ fp j < k` via `deepestLevel fp j < k * ρ` when `0 < ρ`. -/
theorem superLevel_lt_iff {m : ℕ} {prec : J → J → Prop} [DecidableRel prec] {t F : ℕ}
    {sOpt : J → ℕ} {ρ : ℕ} (hρ : 0 < ρ) (fp : FixedPointG m prec t F sOpt) (j : J) (k : ℕ) :
    superLevel ρ fp j < k ↔ deepestLevel fp j < k * ρ := by
  cases fp
  exact Nat.div_lt_iff_lt_mul hρ

/-- Set of non-guessed jobs belonging to superlevel `s`. -/
@[expose] def superLevelSet [Fintype J] [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ} (ρ : ℕ) (fp : FixedPointG m prec t F sOpt)
    (s : ℕ) : Finset J :=
  Finset.univ.filter fun j => j ∉ fp.G ∧ superLevel ρ fp j = s

/-- Every job `j` is forced by `fp.G` into `dyadicSeg t (deepestLevel fp j) (deepestIdx fp j)`,
with `deepestLevel fp j ≤ t` and `deepestIdx fp j < 2^(deepestLevel fp j)`. -/
theorem isForcedInto_deepest [Fintype J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {t F : ℕ} {sOpt : J → ℕ} (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt)
    (fp : FixedPointG m prec t F sOpt) (j : J) :
    deepestLevel fp j ≤ t ∧ deepestIdx fp j < 2 ^ deepestLevel fp j ∧
    isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j
      (dyadicSeg t (deepestLevel fp j) (deepestIdx fp j)) := by
  have hle_t : deepestLevel fp j ≤ t := maxForcedLevel_le_t prec t fp.G sOpt j
  have h0_forced : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j (dyadicSeg t 0 0) := by
    have hseg0 : dyadicSeg t 0 0 = ⟨0, 2 ^ t⟩ := by simp [dyadicSeg]
    rw [hseg0]
    exact ⟨Nat.two_pow_pos t, Nat.zero_le _, (le_latestSlot_iff (prec := prec)).mp le_rfl |>.1⟩
  have hne : ((Finset.range (t + 1)).filter fun h =>
      ∃ idx < 2 ^ h, isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j (dyadicSeg t h idx)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), 0, by simp, h0_forced⟩⟩
  obtain ⟨h, hh, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
  have hh_eq : deepestLevel fp j = h := hmax
  rw [Finset.mem_filter] at hh
  obtain ⟨idx, hidx, hf⟩ := hh.2
  have hj_win := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ fp.G)
    (fun _ _ => rfl) (Finset.mem_univ j)
  have hcont : (dyadicSeg t h idx).contains (sOpt j) :=
    ⟨hf.2.1.trans hj_win.1, lt_of_lt_of_le hj_win.2 hf.2.2⟩
  have hidx_eq : idx = deepestIdx fp j := by
    unfold deepestIdx
    rw [hh_eq]
    exact dyadicSeg_idx_eq_div hcont
  rw [hh_eq, ← hidx_eq]
  exact ⟨by have := Finset.mem_range.mp hh.1; omega, hidx, hf⟩

/-- No job `j` is forced by `fp.G` into any dyadic interval strictly deeper than
`deepestLevel fp j`. -/
theorem not_isForcedInto_gt_deepest {m : ℕ} {prec : J → J → Prop} [DecidableRel prec] {t F : ℕ}
    {sOpt : J → ℕ} (fp : FixedPointG m prec t F sOpt) {j : J} {h idx : ℕ}
    (hgt : deepestLevel fp j < h) (hht : h ≤ t) (hidx : idx < 2 ^ h) :
    ¬ isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j (dyadicSeg t h idx) := by
  intro hf
  have := le_maxForcedLevel_of_forced hht hidx hf
  change h ≤ deepestLevel fp j at this
  omega

/-- Every `j ∉ fp.G` with `deepestLevel fp j < t` is
`(deepestLevel fp j, deepestIdx fp j)`-flexible. -/
theorem isDyadicFlex_deepest [Fintype J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {t F : ℕ} {sOpt : J → ℕ} (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt)
    (fp : FixedPointG m prec t F sOpt) {j : J} (hjG : j ∉ fp.G)
    (hlt : deepestLevel fp j < t) :
    isDyadicFlex prec t fp.G sOpt (deepestLevel fp j) (deepestIdx fp j) j := by
  obtain ⟨_, hidx, hf⟩ := isForcedInto_deepest hOpt fp j
  refine ⟨hjG, hf, ?_, ?_⟩
  · exact not_isForcedInto_gt_deepest fp (Nat.lt_succ_self _) hlt
      (by rw [pow_succ]; omega)
  · exact not_isForcedInto_gt_deepest fp (Nat.lt_succ_self _) hlt
      (by rw [pow_succ]; omega)

/-- **Repaired Proposition 1 (`repaired_prop_unique`)**: The superlevel sets `superLevelSet ρ fp s`
are pairwise disjoint and every job `j ∈ univ \ fp.G` belongs to a unique `superLevelSet ρ fp s`. -/
theorem repaired_prop_unique [Fintype J] [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ} (ρ : ℕ) (fp : FixedPointG m prec t F sOpt) :
    (Pairwise fun s₁ s₂ => Disjoint (superLevelSet ρ fp s₁) (superLevelSet ρ fp s₂)) ∧
    ∀ j, j ∉ fp.G → ∃! s, j ∈ superLevelSet ρ fp s := by
  constructor
  · intro s₁ s₂ hne
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    simp only [superLevelSet, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.2.symm.trans h₂.2.2)
  · intro j hj
    refine ⟨superLevel ρ fp j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, rfl⟩, ?_⟩
    intro s hs
    exact (Finset.mem_filter.mp hs).2.2.symm

/-- Predicate characterizing interior boundary slots adjacent to the level-`H₁` subinterval
boundaries inside `dyadicSeg t H₀ idx₀`. -/
@[expose] def isBoundarySlot (t H₀ H₁ idx₀ τ : ℕ) : Prop :=
  ∃ s < 2 ^ (H₁ - H₀), 0 < s ∧
    (τ + 1 = (dyadicSeg t H₀ idx₀).lo + s * 2 ^ (t - H₁) ∨
     τ = (dyadicSeg t H₀ idx₀).lo + s * 2 ^ (t - H₁))

instance (t H₀ H₁ idx₀ τ : ℕ) : Decidable (isBoundarySlot t H₀ H₁ idx₀ τ) := by
  unfold isBoundarySlot
  infer_instance

/-- Candidate additional guesses `G_add ⊆ J_bottom` at a recursive call on `dyadicSeg t H₀ idx₀`
partitioned down to level `H₁`: all jobs of `J_bottom ∩ fp.G` born at level `< H₁` OR placed by
`sOpt` at an interior level-`H₁` boundary slot. -/
def boundaryClosureAdd [DecidableEq J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {t F : ℕ} {sOpt : J → ℕ}
    (fp : FixedPointG m prec t F sOpt) (H₀ H₁ idx₀ : ℕ) (J_bottom : Finset J) : Finset J :=
  J_bottom.filter fun g =>
    g ∈ fp.G ∧ (fp.birthLevel g < H₁ ∨ isBoundarySlot t H₀ H₁ idx₀ (sOpt g))

/-- Every job added by `boundaryClosureAdd` lies in `J_bottom`. -/
theorem boundaryClosureAdd_subset [DecidableEq J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {t F : ℕ} {sOpt : J → ℕ}
    (fp : FixedPointG m prec t F sOpt) (H₀ H₁ idx₀ : ℕ) (J_bottom : Finset J) :
    boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom ⊆ J_bottom := by
  cases fp
  exact Finset.filter_subset _ _

/-- Every job added by `boundaryClosureAdd` belongs to the global fixed-point guess set `fp.G`. -/
theorem boundaryClosureAdd_subset_fpG [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ}
    (fp : FixedPointG m prec t F sOpt) (H₀ H₁ idx₀ : ℕ) (J_bottom : Finset J) :
    boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom ⊆ fp.G := by
  intro g hg
  cases fp
  unfold boundaryClosureAdd at hg
  exact (Finset.mem_filter.mp hg).2.1

/-- Membership characterization for `boundaryClosureAdd`. -/
theorem mem_boundaryClosureAdd [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ}
    {fp : FixedPointG m prec t F sOpt} {H₀ H₁ idx₀ : ℕ} {J_bottom : Finset J} {g : J} :
    g ∈ boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom ↔
      g ∈ J_bottom ∧ g ∈ fp.G ∧
        (fp.birthLevel g < H₁ ∨ isBoundarySlot t H₀ H₁ idx₀ (sOpt g)) := by
  simp [boundaryClosureAdd]

/-- Size bound on `boundaryClosureAdd`: `#G_add ≤ (4 * F + 2) * m * 2 ^ (H₁ - H₀)` whenever
`G_in` already contains all `g ∈ fp.G` in `Ī` with `birthLevel g < H₀` and
`Disjoint G_in J_bottom`. -/
theorem card_boundaryClosureAdd_le [Fintype J] [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {t F : ℕ} {sOpt : J → ℕ}
    (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt)
    (fp : FixedPointG m prec t F sOpt) {H₀ H₁ idx₀ : ℕ}
    (h01 : H₀ ≤ H₁) (h1t : H₁ ≤ t) (hidx₀ : idx₀ < 2 ^ H₀)
    {G_in J_bottom : Finset J}
    (hdisj : Disjoint G_in J_bottom)
    (hGin_cov : ∀ g ∈ fp.G, (dyadicSeg t H₀ idx₀).contains (sOpt g) →
      fp.birthLevel g < H₀ → g ∈ G_in)
    (hJbot_in : ∀ j ∈ J_bottom, (dyadicSeg t H₀ idx₀).contains (sOpt j)) :
    #(boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom) ≤ (4 * F + 2) * m * 2 ^ (H₁ - H₀) := by
  set Ī := dyadicSeg t H₀ idx₀
  set A_lev := J_bottom.filter fun g => g ∈ fp.G ∧ fp.birthLevel g < H₁
  set A_bnd := J_bottom.filter fun g => g ∈ fp.G ∧ isBoundarySlot t H₀ H₁ idx₀ (sOpt g)
  have hsub_u : boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom ⊆ A_lev ∪ A_bnd := by
    intro g hg
    unfold boundaryClosureAdd at hg
    rw [Finset.mem_filter] at hg
    rcases hg.2.2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg.1, hg.2.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg.1, hg.2.1, h2⟩)
  -- Bound `#A_lev`: every `g ∈ A_lev` has `H₀ ≤ birthLevel g < H₁` and `birthIdx g` inside `Ī`.
  have hAlev_le : #A_lev ≤ 4 * F * m * 2 ^ (H₁ - H₀) := by
    have hcov : A_lev ⊆ (Finset.range (H₁ - H₀)).biUnion fun d =>
        (Finset.range (2 ^ d)).biUnion fun off =>
          fp.G.filter fun g => fp.birthLevel g = H₀ + d ∧ fp.birthIdx g = idx₀ * 2 ^ d + off := by
      intro g hg
      rw [Finset.mem_filter] at hg
      have hgeH₀ : H₀ ≤ fp.birthLevel g := by
        by_contra hlt; push Not at hlt
        have hgIn := hGin_cov g hg.2.1 (hJbot_in g hg.1) hlt
        exact Finset.disjoint_left.mp hdisj hgIn hg.1
      have hbf := fp.birth_forced g hg.2.1
      have hshare := dyadicSeg_sub_of_share hgeH₀ hbf.1.le (hJbot_in g hg.1) hbf.2.2.2.1
      set d := fp.birthLevel g - H₀
      have hd_lt : d < H₁ - H₀ := by omega
      have hlev_eq : fp.birthLevel g = H₀ + d := by omega
      have hdiv_eq : idx₀ = fp.birthIdx g / 2 ^ d := by
        simpa [d] using hshare.1
      set off := fp.birthIdx g % 2 ^ d
      have hoff_lt : off < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have hidx_eq : fp.birthIdx g = idx₀ * 2 ^ d + off := by
        have hdm := Nat.div_add_mod (fp.birthIdx g) (2 ^ d)
        rw [Nat.mul_comm, ← hdiv_eq] at hdm
        exact hdm.symm
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hd_lt,
        Finset.mem_biUnion.mpr ⟨off, Finset.mem_range.mpr hoff_lt,
          Finset.mem_filter.mpr ⟨hg.2.1, hlev_eq, hidx_eq⟩⟩⟩
    have hgeo : ∑ d ∈ Finset.range (H₁ - H₀), 2 ^ d * (4 * m * F) ≤
        2 ^ (H₁ - H₀) * (4 * m * F) := by
      rw [← Finset.sum_mul]
      refine Nat.mul_le_mul_right _ ?_
      clear hcov A_lev A_bnd hsub_u
      induction (H₁ - H₀) with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, pow_succ]; omega
    calc #A_lev
        ≤ #((Finset.range (H₁ - H₀)).biUnion fun d =>
            (Finset.range (2 ^ d)).biUnion fun off =>
              fp.G.filter fun g =>
                fp.birthLevel g = H₀ + d ∧ fp.birthIdx g = idx₀ * 2 ^ d + off) :=
          Finset.card_le_card hcov
      _ ≤ ∑ d ∈ Finset.range (H₁ - H₀),
            #((Finset.range (2 ^ d)).biUnion fun off =>
              fp.G.filter fun g =>
                fp.birthLevel g = H₀ + d ∧ fp.birthIdx g = idx₀ * 2 ^ d + off) :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.range (H₁ - H₀),
            ∑ off ∈ Finset.range (2 ^ d),
              #(fp.G.filter fun g =>
                fp.birthLevel g = H₀ + d ∧ fp.birthIdx g = idx₀ * 2 ^ d + off) :=
          Finset.sum_le_sum fun d _ => Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.range (H₁ - H₀), ∑ _off ∈ Finset.range (2 ^ d), (4 * m * F) := by
          refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun off hoff => ?_
          have hd' := Finset.mem_range.mp hd
          have hoff' := Finset.mem_range.mp hoff
          refine fp.card_tag_le (H₀ + d) (by omega) (idx₀ * 2 ^ d + off) ?_
          rw [pow_add]
          have h1 : (idx₀ + 1) * 2 ^ d ≤ 2 ^ H₀ * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
      _ = ∑ d ∈ Finset.range (H₁ - H₀), 2 ^ d * (4 * m * F) := by simp
      _ ≤ 2 ^ (H₁ - H₀) * (4 * m * F) := hgeo
      _ = 4 * F * m * 2 ^ (H₁ - H₀) := by ring
  -- Bound `#A_bnd`: at most `2 * 2^(H₁ - H₀)` boundary slots, each with `≤ m` jobs in `sOpt`.
  have hAbnd_le : #A_bnd ≤ 2 * m * 2 ^ (H₁ - H₀) := by
    have hcov : A_bnd ⊆ (Finset.range (2 ^ (H₁ - H₀))).biUnion fun s =>
        (Finset.univ.filter fun g => sOpt g = Ī.lo + s * 2 ^ (t - H₁) - 1) ∪
        (Finset.univ.filter fun g => sOpt g = Ī.lo + s * 2 ^ (t - H₁)) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨s, hslt, _, hslot⟩ := hg.2.2
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hslt, ?_⟩
      rcases hslot with h1 | h2
      · change sOpt g + 1 = Ī.lo + s * 2 ^ (t - H₁) at h1
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ g, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h2⟩)
    calc #A_bnd
        ≤ #((Finset.range (2 ^ (H₁ - H₀))).biUnion fun s =>
            (Finset.univ.filter fun g => sOpt g = Ī.lo + s * 2 ^ (t - H₁) - 1) ∪
            (Finset.univ.filter fun g => sOpt g = Ī.lo + s * 2 ^ (t - H₁))) :=
          Finset.card_le_card hcov
      _ ≤ ∑ s ∈ Finset.range (2 ^ (H₁ - H₀)),
            #((Finset.univ.filter fun g => sOpt g = Ī.lo + s * 2 ^ (t - H₁) - 1) ∪
              (Finset.univ.filter fun g => sOpt g = Ī.lo + s * 2 ^ (t - H₁))) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.range (2 ^ (H₁ - H₀)), (m + m) :=
          Finset.sum_le_sum fun s _ =>
            (Finset.card_union_le _ _).trans (Nat.add_le_add (hOpt.card_le _) (hOpt.card_le _))
      _ = 2 ^ (H₁ - H₀) * (m + m) := by simp
      _ = 2 * m * 2 ^ (H₁ - H₀) := by ring
  calc #(boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom)
      ≤ #(A_lev ∪ A_bnd) := Finset.card_le_card hsub_u
    _ ≤ #A_lev + #A_bnd := Finset.card_union_le A_lev A_bnd
    _ ≤ 4 * F * m * 2 ^ (H₁ - H₀) + 2 * m * 2 ^ (H₁ - H₀) := Nat.add_le_add hAlev_le hAbnd_le
    _ = (4 * F + 2) * m * 2 ^ (H₁ - H₀) := by ring

/-- **Boundary-Closure Exactness**: Under the recursive invariant at `(H₀, idx₀)`
(`Ī = dyadicSeg t H₀ idx₀`,
`G_in ⊆ fp.G` containing all jobs of `fp.G` in `Ī` with `birthLevel < H₀`, and
`J_bottom = {j ∈ univ \ G_in | isForcedInto ⟨0, 2^t⟩ fp.G sOpt j Ī}`), setting
`G := G_in ∪ boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom` yields exact forcing equivalence on
every level-`H₁` child segment `Ĩ_s = dyadicSeg t H₁ (idx₀ * 2^(H₁ - H₀) + s)`:
`isForcedInto prec Ī G sOpt j Ĩ_s ↔ isForcedInto prec ⟨0, 2^t⟩ fp.G sOpt j Ĩ_s`! -/
theorem forcedBy_boundaryClosure_iff [Fintype J] [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (htrans : IsTrans J prec) {t F : ℕ} {sOpt : J → ℕ}
    (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt)
    (fp : FixedPointG m prec t F sOpt) {H₀ H₁ idx₀ : ℕ}
    (h01 : H₀ ≤ H₁) (h1t : H₁ ≤ t) (hidx₀ : idx₀ < 2 ^ H₀)
    {G_in J_bottom : Finset J}
    (hGin_sub : G_in ⊆ fp.G)
    (hGin_cov : ∀ g ∈ fp.G, (dyadicSeg t H₀ idx₀).contains (sOpt g) →
      fp.birthLevel g < H₀ → g ∈ G_in)
    (hJbot_eq : J_bottom = (Finset.univ \ G_in).filter fun j =>
      isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j (dyadicSeg t H₀ idx₀))
    {s : ℕ} (hs : s < 2 ^ (H₁ - H₀))
    {j : J} (hj_forced_Ī : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j (dyadicSeg t H₀ idx₀)) :
    let Ī := dyadicSeg t H₀ idx₀
    let G := G_in ∪ boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom
    let Ĩ := dyadicSeg t H₁ (idx₀ * 2 ^ (H₁ - H₀) + s)
    isForcedInto prec Ī G sOpt j Ĩ ↔ isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j Ĩ := by
  intro Ī G Ĩ
  have hG_sub_fp : G ⊆ fp.G := Finset.union_subset hGin_sub fun g hg => by
    unfold boundaryClosureAdd at hg; exact (Finset.mem_filter.mp hg).2.1
  have hĨ_eq : Ĩ = ⟨Ī.lo + s * 2 ^ (t - H₁), Ī.lo + (s + 1) * 2 ^ (t - H₁)⟩ :=
    (dyadicSeg_uniform_eq h01 h1t).symm
  have hĨ_lo_eq : Ĩ.lo = Ī.lo + s * 2 ^ (t - H₁) := congrArg TimeInterval.lo hĨ_eq
  have hĨ_hi_eq : Ĩ.hi = Ī.lo + (s + 1) * 2 ^ (t - H₁) := congrArg TimeInterval.hi hĨ_eq
  have hĪ_hi : Ī.hi = Ī.lo + 2 ^ (H₁ - H₀) * 2 ^ (t - H₁) := dyadicSeg_hi_eq_uniform h01 h1t
  have hĨ_sub_Ī : Ī.lo ≤ Ĩ.lo ∧ Ĩ.hi ≤ Ī.hi := by
    rw [hĨ_lo_eq, hĨ_hi_eq, hĪ_hi]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _⟩
  have hG_has : ∀ g ∈ fp.G, Ī.contains (sOpt g) →
      (fp.birthLevel g < H₁ ∨ isBoundarySlot t H₀ H₁ idx₀ (sOpt g)) → g ∈ G := by
    intro g hg hgIn hcond
    by_cases hgInG : g ∈ G_in
    · exact Finset.mem_union_left _ hgInG
    · refine Finset.mem_union_right _ ?_
      unfold boundaryClosureAdd
      refine Finset.mem_filter.mpr ⟨?_, hg, hcond⟩
      rw [hJbot_eq, Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgInG⟩, ?_⟩
      have hgeH₀ : H₀ ≤ fp.birthLevel g := by
        by_contra hlt; push Not at hlt
        exact hgInG (hGin_cov g hg hgIn hlt)
      have hbf := fp.birth_forced g hg
      have hshare := dyadicSeg_sub_of_share hgeH₀ hbf.1.le hgIn hbf.2.2.2.1
      exact isForcedInto_mono_guess (Finset.filter_subset _ _)
        (isForcedInto_mono_seg hshare.2.1 hshare.2.2 hbf.2.2.2.2)
  constructor
  · intro hf
    have h1 : earliestSlot prec Ī G sOpt j ≤ earliestSlot prec ⟨0, 2 ^ t⟩ fp.G sOpt j := by
      rw [earliestSlot_le_iff]
      refine ⟨hj_forced_Ī.2.1, fun g hg hgj => ?_⟩
      exact le_earliestSlot_iff.mpr (Or.inr ⟨g, hG_sub_fp hg, hgj, le_rfl⟩)
    have h2 : latestSlot prec ⟨0, 2 ^ t⟩ fp.G sOpt j ≤ latestSlot prec Ī G sOpt j := by
      rw [le_latestSlot_iff]
      refine ⟨hj_forced_Ī.2.2, fun g hg hjg => ?_⟩
      exact latestSlot_le_iff.mpr (Or.inr ⟨g, hG_sub_fp hg, hjg, le_rfl⟩)
    exact ⟨hf.1, hf.2.1.trans h1, h2.trans hf.2.2⟩
  · intro hf
    have hj_win := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ fp.G)
      (fun _ _ => rfl) (Finset.mem_univ j)
    have hj_in_Ĩ : Ĩ.contains (sOpt j) :=
      ⟨hf.2.1.trans hj_win.1, lt_of_lt_of_le hj_win.2 hf.2.2⟩
    refine ⟨hf.1, ?_, ?_⟩
    · by_cases hs0 : s = 0
      · have hlo_eq : Ĩ.lo = Ī.lo := by rw [hĨ_lo_eq, hs0]; simp
        rw [hlo_eq]
        exact le_earliestSlot_iff.mpr (Or.inl le_rfl)
      · have hĨ_lo_gt : Ī.lo < Ĩ.lo := by
          rw [hĨ_lo_eq]
          have : 0 < s * 2 ^ (t - H₁) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
          omega
        have hex : ∃ g ∈ fp.G, prec g j ∧ Ĩ.lo ≤ sOpt g + 1 := by
          rcases le_earliestSlot_iff.mp hf.2.1 with hle0 | ⟨g, hg, hgj, hslot⟩
          · dsimp only at hle0; omega
          · exact ⟨g, hg, hgj, hslot⟩
        have hindL : ∀ (b : ℕ) (g : J), g ∈ fp.G → fp.birth g = b →
            prec g j → Ĩ.lo ≤ sOpt g + 1 → ∃ g₀ ∈ G, prec g₀ j ∧ Ĩ.lo ≤ sOpt g₀ + 1 := by
          intro b
          induction b using Nat.strong_induction_on with
          | ind b ihb =>
            intro g hg hb hgj hge
            have hsg_lt_sj := hOpt.prec_le g (Finset.mem_univ g) j (Finset.mem_univ j) hgj
            have h1 : sOpt j < Ĩ.hi := hj_in_Ĩ.2
            have hg_in_Ī : Ī.contains (sOpt g) :=
              ⟨by omega, lt_of_lt_of_le (by omega : sOpt g < Ĩ.hi) hĨ_sub_Ī.2⟩
            by_cases hcond : fp.birthLevel g < H₁ ∨ isBoundarySlot t H₀ H₁ idx₀ (sOpt g)
            · exact ⟨g, hG_has g hg hg_in_Ī hcond, hgj, hge⟩
            · push Not at hcond
              have hsg_ne : sOpt g + 1 ≠ Ĩ.lo := fun heq => hcond.2 ⟨s, hs, by omega, Or.inl (by
                rw [hĨ_lo_eq] at heq; exact heq)⟩
              have hg_in_Ĩ : Ĩ.contains (sOpt g) := ⟨by omega, by omega⟩
              have hbf := fp.birth_forced g hg
              have hshare := dyadicSeg_sub_of_share hcond.1 hbf.1.le hg_in_Ĩ hbf.2.2.2.1
              have hg_forced_Ĩ : isForcedInto prec ⟨0, 2 ^ t⟩
                  (fp.G.filter fun u => fp.birth u < fp.birth g) sOpt g Ĩ :=
                isForcedInto_mono_seg hshare.2.1 hshare.2.2 hbf.2.2.2.2
              rcases le_earliestSlot_iff.mp hg_forced_Ĩ.2.1 with hle0 | ⟨g', hg', hgg', hslot'⟩
              · dsimp only at hle0; omega
              · rw [Finset.mem_filter] at hg'
                exact ihb (fp.birth g') (hb ▸ hg'.2) g' hg'.1 rfl
                  (htrans.trans g' g j hgg' hgj) hslot'
        obtain ⟨g, hg, hgj, hslot⟩ := hex
        obtain ⟨g₀, hg₀, hg₀j, hslot₀⟩ := hindL (fp.birth g) g hg rfl hgj hslot
        exact le_earliestSlot_iff.mpr (Or.inr ⟨g₀, hg₀, hg₀j, hslot₀⟩)
    · by_cases hslast : s + 1 = 2 ^ (H₁ - H₀)
      · have hhi_eq : Ĩ.hi = Ī.hi := by rw [hĨ_hi_eq, hslast, hĪ_hi]
        rw [hhi_eq]
        exact (le_latestSlot_iff (prec := prec)).mp le_rfl |>.1
      · have hĨ_hi_lt_Ī : Ĩ.hi < Ī.hi := by
          rw [hĨ_hi_eq, hĪ_hi]
          have : (s + 1) * 2 ^ (t - H₁) < 2 ^ (H₁ - H₀) * 2 ^ (t - H₁) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
          omega
        have hĨ_hi_lt_T : Ĩ.hi < 2 ^ t :=
          lt_of_lt_of_le hĨ_hi_lt_Ī (dyadicSeg_bounds (h01.trans h1t) hidx₀).2
        have hex : ∃ g ∈ fp.G, prec j g ∧ sOpt g ≤ Ĩ.hi := by
          rcases latestSlot_le_iff.mp hf.2.2 with hgeT | ⟨g, hg, hjg, hslot⟩
          · dsimp only at hgeT; omega
          · exact ⟨g, hg, hjg, hslot⟩
        have hindR : ∀ (b : ℕ) (g : J), g ∈ fp.G → fp.birth g = b →
            prec j g → sOpt g ≤ Ĩ.hi → ∃ g₀ ∈ G, prec j g₀ ∧ sOpt g₀ ≤ Ĩ.hi := by
          intro b
          induction b using Nat.strong_induction_on with
          | ind b ihb =>
            intro g hg hb hjg hle
            have hsj_lt_sg := hOpt.prec_le j (Finset.mem_univ j) g (Finset.mem_univ g) hjg
            have h1 : Ĩ.lo ≤ sOpt j := hj_in_Ĩ.1
            have hg_in_Ī : Ī.contains (sOpt g) :=
              ⟨hĨ_sub_Ī.1.trans (by omega), lt_of_le_of_lt hle hĨ_hi_lt_Ī⟩
            by_cases hcond : fp.birthLevel g < H₁ ∨ isBoundarySlot t H₀ H₁ idx₀ (sOpt g)
            · exact ⟨g, hG_has g hg hg_in_Ī hcond, hjg, hle⟩
            · push Not at hcond
              have hsg_ne : sOpt g ≠ Ĩ.hi := fun heq => hcond.2 ⟨s + 1, by omega, Nat.succ_pos s,
                Or.inr (by rw [hĨ_hi_eq] at heq; exact heq)⟩
              have hg_in_Ĩ : Ĩ.contains (sOpt g) :=
                ⟨by omega, lt_of_le_of_ne hle hsg_ne⟩
              have hbf := fp.birth_forced g hg
              have hshare := dyadicSeg_sub_of_share hcond.1 hbf.1.le hg_in_Ĩ hbf.2.2.2.1
              have hg_forced_Ĩ : isForcedInto prec ⟨0, 2 ^ t⟩
                  (fp.G.filter fun u => fp.birth u < fp.birth g) sOpt g Ĩ :=
                isForcedInto_mono_seg hshare.2.1 hshare.2.2 hbf.2.2.2.2
              rcases latestSlot_le_iff.mp hg_forced_Ĩ.2.2 with hgeT | ⟨g', hg', hgg', hslot'⟩
              · dsimp only at hgeT; omega
              · rw [Finset.mem_filter] at hg'
                exact ihb (fp.birth g') (hb ▸ hg'.2) g' hg'.1 rfl
                  (htrans.trans j g g' hjg hgg') hslot'
        obtain ⟨g, hg, hjg, hslot⟩ := hex
        obtain ⟨g₀, hg₀, hjg₀, hslot₀⟩ := hindR (fp.birth g) g hg rfl hjg hslot
        exact latestSlot_le_iff.mpr (Or.inr ⟨g₀, hg₀, hjg₀, hslot₀⟩)

/-- Every job in `topJobs` under the boundary-closure guess lies outside `fp.G` and has
`H₀ ≤ deepestLevel fp j < H₁`. -/
theorem topJobs_disjoint_fpG_and_level [Fintype J] [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (htrans : IsTrans J prec) {t F : ℕ} {sOpt : J → ℕ}
    (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt)
    (fp : FixedPointG m prec t F sOpt) {H₀ H₁ idx₀ : ℕ}
    (h01 : H₀ ≤ H₁) (h1t : H₁ ≤ t) (hidx₀ : idx₀ < 2 ^ H₀)
    {G_in J_bottom : Finset J}
    (hGin_sub : G_in ⊆ fp.G)
    (hGin_cov : ∀ g ∈ fp.G, (dyadicSeg t H₀ idx₀).contains (sOpt g) →
      fp.birthLevel g < H₀ → g ∈ G_in)
    (hJbot_eq : J_bottom = (Finset.univ \ G_in).filter fun j =>
      isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j (dyadicSeg t H₀ idx₀)) :
    let G := G_in ∪ boundaryClosureAdd fp H₀ H₁ idx₀ J_bottom
    let P := IntervalPartition.uniform (dyadicSeg t H₀ idx₀).lo (2 ^ (H₁ - H₀)) (2 ^ (t - H₁))
      (Nat.two_pow_pos _)
    let Jtop := topJobs prec P G sOpt (G_in ∪ J_bottom)
    ∀ j ∈ Jtop, j ∉ fp.G ∧ H₀ ≤ deepestLevel fp j ∧ deepestLevel fp j < H₁ := by
  intro G P Jtop j hj
  have hP_hi : (dyadicSeg t H₀ idx₀).hi =
      (dyadicSeg t H₀ idx₀).lo + 2 ^ (H₁ - H₀) * 2 ^ (t - H₁) :=
    dyadicSeg_hi_eq_uniform h01 h1t
  have hĪ_eq : (⟨(dyadicSeg t H₀ idx₀).lo,
      (dyadicSeg t H₀ idx₀).lo + 2 ^ (H₁ - H₀) * 2 ^ (t - H₁)⟩ : TimeInterval) =
      dyadicSeg t H₀ idx₀ := by
    ext
    · rfl
    · exact hP_hi.symm
  obtain ⟨hj_sdiff, hj_notB⟩ := mem_topJobs.mp hj
  rw [Finset.mem_sdiff] at hj_sdiff
  have hj_notG : j ∉ G := hj_sdiff.2
  have hj_bot : j ∈ J_bottom := by
    rcases Finset.mem_union.mp hj_sdiff.1 with hIn | hBot
    · exact absurd (Finset.mem_union_left _ hIn) hj_notG
    · exact hBot
  have hj_forced_Ī : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j (dyadicSeg t H₀ idx₀) := by
    rw [hJbot_eq, Finset.mem_filter] at hj_bot
    exact hj_bot.2
  have hj_win := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ fp.G)
    (fun _ _ => rfl) (Finset.mem_univ j)
  have hj_in_Ī : (dyadicSeg t H₀ idx₀).contains (sOpt j) :=
    ⟨hj_forced_Ī.2.1.trans hj_win.1, lt_of_lt_of_le hj_win.2 hj_forced_Ī.2.2⟩
  -- For every child segment `s < 2^(H₁ - H₀)`, `j` is NOT forced into `Ĩ_s` by `fp.G`.
  have hnot_child : ∀ s < 2 ^ (H₁ - H₀),
      ¬ isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j
          (dyadicSeg t H₁ (idx₀ * 2 ^ (H₁ - H₀) + s)) := by
    intro s hs hf_fp
    have hf_G := (forcedBy_boundaryClosure_iff htrans hOpt fp h01 h1t hidx₀
      hGin_sub hGin_cov hJbot_eq hs hj_forced_Ī).mpr hf_fp
    have hseg_eq : P.seg ⟨s, by rw [IntervalPartition.numSegs_uniform]; exact hs⟩ =
        dyadicSeg t H₁ (idx₀ * 2 ^ (H₁ - H₀) + s) := by
      rw [IntervalPartition.seg_uniform]
      exact dyadicSeg_uniform_eq h01 h1t
    refine hj_notB (mem_bottomJobs.mpr ⟨Finset.mem_sdiff.mpr ⟨hj_sdiff.1, hj_notG⟩,
      ⟨s, by rw [IntervalPartition.numSegs_uniform]; exact hs⟩, ?_⟩)
    rw [hseg_eq, hĪ_eq]
    exact hf_G
  -- 1. `j ∉ fp.G`: if `j ∈ fp.G`, either `birthLevel j < H₁` (so `j ∈ G`, contradiction) or
  -- `H₁ ≤ birthLevel j` (so `j` is forced by `fp.G` into a level-`H₁` child `Ĩ_s`, contradiction).
  have hj_not_fp : j ∉ fp.G := by
    intro hjfp
    by_cases hlt : fp.birthLevel j < H₁
    · exact hj_notG (Finset.mem_union_right _ (by
        unfold boundaryClosureAdd
        exact Finset.mem_filter.mpr ⟨hj_bot, hjfp, Or.inl hlt⟩))
    · push Not at hlt
      have hbf := fp.birth_forced j hjfp
      have hdiv_in := dyadicSeg_contains_div h1t
        (lt_of_lt_of_le hj_in_Ī.2 (dyadicSeg_bounds (h01.trans h1t) hidx₀).2)
      set idx₁ := sOpt j / 2 ^ (t - H₁)
      have hshare0 := dyadicSeg_sub_of_share h01 h1t hj_in_Ī hdiv_in.2
      have hshare1 := dyadicSeg_sub_of_share hlt hbf.1.le hdiv_in.2 hbf.2.2.2.1
      set s := idx₁ % 2 ^ (H₁ - H₀)
      have hs_lt : s < 2 ^ (H₁ - H₀) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hidx₁_eq : idx₁ = idx₀ * 2 ^ (H₁ - H₀) + s := by
        have hdm := Nat.div_add_mod idx₁ (2 ^ (H₁ - H₀))
        rw [Nat.mul_comm, ← hshare0.1] at hdm
        exact hdm.symm
      have hf_child : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j
          (dyadicSeg t H₁ (idx₀ * 2 ^ (H₁ - H₀) + s)) := by
        rw [← hidx₁_eq]
        exact isForcedInto_mono_guess (Finset.filter_subset _ _)
          (isForcedInto_mono_seg hshare1.2.1 hshare1.2.2 hbf.2.2.2.2)
      exact hnot_child s hs_lt hf_child
  -- 2. `H₀ ≤ deepestLevel fp j`: immediate from `hj_forced_Ī`.
  have hge_H₀ : H₀ ≤ deepestLevel fp j :=
    le_maxForcedLevel_of_forced (h01.trans h1t) hidx₀ hj_forced_Ī
  -- 3. `deepestLevel fp j < H₁`: otherwise `j` is forced into an ancestor at level `H₁` inside `Ī`.
  have hlt_H₁ : deepestLevel fp j < H₁ := by
    by_contra hge; push Not at hge
    obtain ⟨hd_le_t, _, hfd⟩ := isForcedInto_deepest hOpt fp j
    have hd_cont : (dyadicSeg t (deepestLevel fp j) (deepestIdx fp j)).contains (sOpt j) :=
      ⟨hfd.2.1.trans hj_win.1, lt_of_lt_of_le hj_win.2 hfd.2.2⟩
    have hdiv_in := dyadicSeg_contains_div h1t
      (lt_of_lt_of_le hj_in_Ī.2 (dyadicSeg_bounds (h01.trans h1t) hidx₀).2)
    set idx₁ := sOpt j / 2 ^ (t - H₁)
    have hshare0 := dyadicSeg_sub_of_share h01 h1t hj_in_Ī hdiv_in.2
    have hshare1 := dyadicSeg_sub_of_share hge hd_le_t hdiv_in.2 hd_cont
    set s := idx₁ % 2 ^ (H₁ - H₀)
    have hs_lt : s < 2 ^ (H₁ - H₀) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hidx₁_eq : idx₁ = idx₀ * 2 ^ (H₁ - H₀) + s := by
      have hdm := Nat.div_add_mod idx₁ (2 ^ (H₁ - H₀))
      rw [Nat.mul_comm, ← hshare0.1] at hdm
      exact hdm.symm
    have hf_child : isForcedInto prec ⟨0, 2 ^ t⟩ fp.G sOpt j
        (dyadicSeg t H₁ (idx₀ * 2 ^ (H₁ - H₀) + s)) := by
      rw [← hidx₁_eq]
      exact isForcedInto_mono_seg hshare1.2.1 hshare1.2.2 hfd
    exact hnot_child s hs_lt hf_child
  exact ⟨hj_not_fp, hge_H₀, hlt_H₁⟩

/-- Chain-length bound for `topJobs`: whenever `2 * F ≤ 2 ^ (t - H₁)`, every precedence chain `c`
of jobs in `Jtop` (whose jobs satisfy `j ∉ fp.G`, `Ī.contains (sOpt j)`, and
`H₀ ≤ deepestLevel fp j < H₁`) has length at most `(H₁ - H₀) * (2 ^ (t - H₀) / F)`. -/
theorem chain_in_topJobs_length_le [Fintype J] {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    (hord : IsStrictOrder J prec) {t F : ℕ} (hF : 0 < F) {sOpt : J → ℕ}
    (hOpt : IsFeasibleOn m prec ⟨0, 2 ^ t⟩ Finset.univ sOpt)
    (fp : FixedPointG m prec t F sOpt) {H₀ H₁ idx₀ : ℕ}
    (h01 : H₀ ≤ H₁) (h1t : H₁ ≤ t) (hidx₀ : idx₀ < 2 ^ H₀)
    (h2F : 2 * F ≤ 2 ^ (t - H₁))
    {c : List J} (hcChain : c.IsChain prec)
    (hcMem : ∀ z ∈ c, z ∉ fp.G ∧ (dyadicSeg t H₀ idx₀).contains (sOpt z) ∧
      H₀ ≤ deepestLevel fp z ∧ deepestLevel fp z < H₁) :
    c.length ≤ (H₁ - H₀) * (2 ^ (t - H₀) / F) := by
  classical
  have hcSopt_lt : ∀ i j (hi : i < c.length) (hj : j < c.length), i < j →
      prec c[i] c[j] ∧ sOpt c[i] < sOpt c[j] := by
    have hrel := List.isChain_iff_getElem.mp hcChain
    intro i j hi hj hij
    have hp : prec c[i] c[j] := by
      induction j with
      | zero => omega
      | succ j ihj =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
        · exact hrel i (by omega)
        · exact hord.trans _ _ _ (ihj (by omega) hlt) (hrel j (by omega))
    have hlt_opt := hOpt.prec_le _ (Finset.mem_univ _) _ (Finset.mem_univ _) hp
    exact ⟨hp, by omega⟩
  have hcNodup : c.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hcSopt_lt i j hi hj hlt).2; rw [heq] at this; omega
    · have := (hcSopt_lt j i hj hi hgt).2; rw [heq] at this; omega
  have hfilter_chain : ∀ (p : J → Bool), (c.filter p).IsChain prec := by
    intro p
    have hpw : (c.filter p).Pairwise prec := by
      have hpw0 : c.Pairwise prec := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        exact (hcSopt_lt i j hi hj hij).1
      exact hpw0.filter p
    exact hpw.isChain
  -- Partition `c.toFinset` by `(d, off)` where `deepestLevel fp z = H₀ + d` and
  -- `deepestIdx fp z = idx₀ * 2^d + off`.
  have hcov : c.toFinset ⊆ (Finset.range (H₁ - H₀)).biUnion fun d =>
      (Finset.range (2 ^ d)).biUnion fun off =>
        (c.filter fun z => decide (deepestLevel fp z = H₀ + d ∧
          deepestIdx fp z = idx₀ * 2 ^ d + off)).toFinset := by
    intro z hz
    have hzc : z ∈ c := List.mem_toFinset.mp hz
    obtain ⟨_, hzIn, hge, hlt⟩ := hcMem z hzc
    set d := deepestLevel fp z - H₀
    have hd_lt : d < H₁ - H₀ := by omega
    have hlev_eq : deepestLevel fp z = H₀ + d := by omega
    obtain ⟨hd_le_t, _, hfd⟩ := isForcedInto_deepest hOpt fp z
    have hj_win := earliestSlot_le_and_lt_latestSlot hOpt (Finset.subset_univ fp.G)
      (fun _ _ => rfl) (Finset.mem_univ z)
    have hcont_d : (dyadicSeg t (deepestLevel fp z) (deepestIdx fp z)).contains (sOpt z) :=
      ⟨hfd.2.1.trans hj_win.1, lt_of_lt_of_le hj_win.2 hfd.2.2⟩
    have hshare := dyadicSeg_sub_of_share hge hd_le_t hzIn hcont_d
    have hdiv_eq : idx₀ = deepestIdx fp z / 2 ^ d := by simpa [d] using hshare.1
    set off := deepestIdx fp z % 2 ^ d
    have hoff_lt : off < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    have hidx_eq : deepestIdx fp z = idx₀ * 2 ^ d + off := by
      have hdm := Nat.div_add_mod (deepestIdx fp z) (2 ^ d)
      rw [Nat.mul_comm, ← hdiv_eq] at hdm
      exact hdm.symm
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hd_lt,
      Finset.mem_biUnion.mpr ⟨off, Finset.mem_range.mpr hoff_lt,
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hzc, by simp [hlev_eq, hidx_eq]⟩)⟩⟩
  rw [← List.toFinset_card_of_nodup hcNodup]
  calc #c.toFinset
      ≤ #((Finset.range (H₁ - H₀)).biUnion fun d =>
          (Finset.range (2 ^ d)).biUnion fun off =>
            (c.filter fun z => decide (deepestLevel fp z = H₀ + d ∧
              deepestIdx fp z = idx₀ * 2 ^ d + off)).toFinset) := Finset.card_le_card hcov
    _ ≤ ∑ d ∈ Finset.range (H₁ - H₀),
          #((Finset.range (2 ^ d)).biUnion fun off =>
            (c.filter fun z => decide (deepestLevel fp z = H₀ + d ∧
              deepestIdx fp z = idx₀ * 2 ^ d + off)).toFinset) := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range (H₁ - H₀),
          ∑ off ∈ Finset.range (2 ^ d),
            #(c.filter fun z => decide (deepestLevel fp z = H₀ + d ∧
              deepestIdx fp z = idx₀ * 2 ^ d + off)).toFinset :=
        Finset.sum_le_sum fun d _ => Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range (H₁ - H₀), ∑ _off ∈ Finset.range (2 ^ d), (2 ^ (t - (H₀ + d)) / F) := by
        refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun off hoff => ?_
        have hd' := Finset.mem_range.mp hd
        have hoff' := Finset.mem_range.mp hoff
        set sub := c.filter fun z => decide (deepestLevel fp z = H₀ + d ∧
          deepestIdx fp z = idx₀ * 2 ^ d + off)
        have hsub_card : #sub.toFinset ≤ sub.length := List.toFinset_card_le sub
        have h2F_d : 2 * F ≤ 2 ^ (t - (H₀ + d)) :=
          h2F.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hidx_lt : idx₀ * 2 ^ d + off < 2 ^ (H₀ + d) := by
          rw [pow_add]
          have h1 : (idx₀ + 1) * 2 ^ d ≤ 2 ^ H₀ * 2 ^ d := Nat.mul_le_mul_right _ hidx₀
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hflex_sub : ∀ z ∈ sub,
            isDyadicFlex prec t fp.G sOpt (H₀ + d) (idx₀ * 2 ^ d + off) z := by
          intro z hz
          obtain ⟨hzc, hcond⟩ := List.mem_filter.mp hz
          obtain ⟨hlev, hidx⟩ := of_decide_eq_true hcond
          have hfl := isDyadicFlex_deepest hOpt fp (hcMem z hzc).1 (by omega)
          rwa [hlev, hidx] at hfl
        have hlt_len := fp.no_long_chain (H₀ + d) (by omega) h2F_d (idx₀ * 2 ^ d + off)
          hidx_lt sub (hfilter_chain _) hflex_sub
        exact hsub_card.trans hlt_len.le
    _ = ∑ d ∈ Finset.range (H₁ - H₀), 2 ^ d * (2 ^ (t - (H₀ + d)) / F) := by simp
    _ ≤ ∑ _d ∈ Finset.range (H₁ - H₀), (2 ^ (t - H₀) / F) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd' := Finset.mem_range.mp hd
        have hpow : 2 ^ d * 2 ^ (t - (H₀ + d)) = 2 ^ (t - H₀) := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.le_div_iff_mul_le hF]
        calc 2 ^ d * (2 ^ (t - (H₀ + d)) / F) * F
            = 2 ^ d * ((2 ^ (t - (H₀ + d)) / F) * F) := by ring
          _ ≤ 2 ^ d * 2 ^ (t - (H₀ + d)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ F)
          _ = 2 ^ (t - H₀) := hpow
    _ = (H₁ - H₀) * (2 ^ (t - H₀) / F) := by simp

end RepairedPropAndBoundaryClosure

end Papers.arxiv_2501_09091

