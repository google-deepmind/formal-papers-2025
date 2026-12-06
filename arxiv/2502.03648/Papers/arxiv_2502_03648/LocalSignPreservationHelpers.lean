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
import Papers.arxiv_2502_03648.LinearDynamicsHelpers

/-!
# Truncated-Domain Sign-Change Helpers for Local Sign Preservation

Helper lemmas supporting `LocalSignPreservation.lean`: splitting identities on $\mathbb{K}_a^M$
($M \le N$), unit sign changes between consecutive nodes of a maximal alternating sequence, and
construction of a full greedy-plus-continuous alternating sequence on $\mathbb{K}_{-\tau(t)}^M$
with bottom node strictly above $-\tau(t)$.

## Main declarations

- `signChanges_truncKSet_split_Icc_le`, `signChanges_truncKSet_split_nat_le`: splitting
  identities on $\mathbb{K}_a^M$ for $M \le N$.
- `signChanges_Icc_eq_one_of_isAltSeq`: consecutive interval sign changes equal $1$ along a
  maximal alternating sequence.
- `opp_sign_of_same_sign`, `same_sign_of_same_sign`: sign-product transitivity helpers.
- `exists_strict_altSeq_with_greedy_discrete`: construction of the maximal alternating sequence
  $\theta_0 > \dots > \theta_k > -\tau(t)$ agreeing on $\{0, \dots, n\}$ with the greedy discrete
  nodes (`\eqref{eq:theta-choice}`).
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section TruncatedSplitting

/-- Splitting of $\mathrm{sc}(\varphi, \mathrm{truncKSet}\,a\,M)$ ($M \le N$) at a point
$p \in [a, 0]$ with $\varphi(p) \ne 0$. -/
lemma signChanges_truncKSet_split_Icc_le {r : ℝ} {N M : ℕ} (φ : PhaseSpace r N)
    {a p : ℝ} (hap : a ≤ p) (hp0 : p ≤ 0) (hp_ne : extendByZero r N φ p ≠ 0) :
    signChanges (extendByZero r N φ) (truncKSet a M) =
      signChanges (extendByZero r N φ) (Icc a p) +
        signChanges (extendByZero r N φ) (truncKSet p M) := by
  have hp_mem : p ∈ truncKSet a M := Or.inl ⟨hap, hp0⟩
  have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ) hp_mem hp_ne
  have hL : truncKSet a M ∩ Iic p = Icc a p := by
    ext x; rw [truncKSet_def]; simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
    constructor
    · rintro ⟨hx | ⟨k, hk, rfl⟩, hxp⟩
      · exact ⟨hx.1, hxp⟩
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
        linarith
    · intro hx; exact ⟨Or.inl ⟨hx.1, hx.2.trans hp0⟩, hx.2⟩
  have hR : truncKSet a M ∩ Ici p = truncKSet p M := by
    ext x; rw [truncKSet_def, truncKSet_def]
    simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici]
    constructor
    · rintro ⟨hx | ⟨k, hk, rfl⟩, hpx⟩
      · exact Or.inl ⟨hpx, hx.2⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro (hx | ⟨k, hk, rfl⟩)
      · exact ⟨Or.inl ⟨hap.trans hx.1, hx.2⟩, hx.1⟩
      · exact ⟨Or.inr ⟨k, hk, rfl⟩, hp0.trans (Nat.cast_nonneg k)⟩
  rw [hL, hR] at hsp
  exact hsp

/-- Splitting of $\mathrm{sc}(\varphi, \mathrm{truncKSet}\,a\,M)$ ($M \le N$) at an integer node
$m \in \{1, \dots, M\}$ with $\varphi(m) \ne 0$. -/
lemma signChanges_truncKSet_split_nat_le {r a : ℝ} {N M m : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ M) (φ : PhaseSpace r N)
    (hm_ne : extendByZero r N φ (m : ℝ) ≠ 0) :
    signChanges (extendByZero r N φ) (truncKSet a M) =
      signChanges (extendByZero r N φ) (truncKSet a m) +
        signChanges (extendByZero r N φ) ((fun k : ℕ ↦ (k : ℝ)) '' Icc m M) := by
  have hm_mem : (m : ℝ) ∈ truncKSet a M := Or.inr ⟨m, ⟨hm1, hmM⟩, rfl⟩
  have hsp := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ) hm_mem hm_ne
  have hL : truncKSet a M ∩ Iic (m : ℝ) = truncKSet a m := by
    ext x; rw [truncKSet_def, truncKSet_def]
    simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Iic]
    constructor
    · rintro ⟨hx | ⟨k, hk, rfl⟩, hxm⟩
      · exact Or.inl hx
      · exact Or.inr ⟨k, ⟨hk.1, Nat.cast_le.mp hxm⟩, rfl⟩
    · rintro (hx | ⟨k, hk, rfl⟩)
      · exact ⟨Or.inl hx, hx.2.trans (Nat.cast_nonneg m)⟩
      · exact ⟨Or.inr ⟨k, ⟨hk.1, hk.2.trans hmM⟩, rfl⟩, Nat.cast_le.mpr hk.2⟩
  have hR : truncKSet a M ∩ Ici (m : ℝ) = (fun k : ℕ ↦ (k : ℝ)) '' Icc m M := by
    ext x; rw [truncKSet_def]; simp only [mem_inter_iff, mem_union, mem_Icc, mem_image, mem_Ici]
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

/-- On any maximal alternating sequence `θ` of length `k` in `A`, each sub-interval
`A ∩ Icc (θ j.succ) (θ j.castSucc)` has `signChanges φ ... = 1`. -/
lemma signChanges_Icc_eq_one_of_isAltSeq {φ : ℝ → ℝ} {A : Set ℝ} {k : ℕ}
    (hk : signChanges φ A = (k : ℕ∞)) {θ : Fin (k + 1) → ℝ} (halt : IsAltSeq φ A k θ)
    (j : Fin k) :
    signChanges φ (A ∩ Icc (θ j.succ) (θ j.castSucc)) = 1 := by
  have hk_pos : 0 < k := Nat.zero_lt_of_lt j.isLt
  have h1_le : (1 : ℕ∞) ≤ signChanges φ (A ∩ Icc (θ j.succ) (θ j.castSucc)) := by
    let ψ : Fin 2 → ℝ := ![θ j.castSucc, θ j.succ]
    refine natCast_le_signChanges_of_isAltSeq (θ := ψ) ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨halt.1 j.castSucc, (halt.2.1 j).le, le_rfl⟩
      · exact ⟨halt.1 j.succ, le_rfl, (halt.2.1 j).le⟩
    · fin_cases i; exact halt.2.1 j
    · fin_cases i; exact halt.2.2 j
  refine le_antisymm ?_ h1_le
  by_contra hgt; push Not at hgt
  have h2_le : (2 : ℕ∞) ≤ signChanges φ (A ∩ Icc (θ j.succ) (θ j.castSucc)) :=
    Order.add_one_le_of_lt hgt
  obtain ⟨ψ, hψ⟩ := exists_isAltSeq_of_natCast_le_signChanges (k := 2) (by decide) h2_le
  have hψ0_le : ψ 0 ≤ θ j.castSucc := (hψ.1 0).2.2
  have hψ2_ge : θ j.succ ≤ ψ 2 := (hψ.1 2).2.1
  have hne0 : φ (θ j.castSucc) ≠ 0 := halt.ne_zero hk_pos j.castSucc
  have hne1 : φ (θ j.succ) ≠ 0 := halt.ne_zero hk_pos j.succ
  have hψ0_ne : φ (ψ 0) ≠ 0 := hψ.ne_zero (by decide) 0
  have hψ2_ne : φ (ψ 2) ≠ 0 := hψ.ne_zero (by decide) 2
  have hhi : ∃ u ∈ A ∩ Icc (θ j.succ) (θ j.castSucc),
      u < θ j.castSucc ∧ φ u * φ (θ j.castSucc) < 0 ∧
      ∃ v ∈ A ∩ Icc (θ j.succ) (θ j.castSucc), v < u ∧ φ v * φ u < 0 := by
    by_cases h0_opp : φ (ψ 0) * φ (θ j.castSucc) < 0
    · have h0_lt : ψ 0 < θ j.castSucc := lt_of_le_of_ne hψ0_le fun heq ↦ by
        rw [heq] at h0_opp; exact not_lt_of_ge (mul_self_nonneg _) h0_opp
      exact ⟨ψ 0, hψ.1 0, h0_lt, h0_opp, ψ 1, hψ.1 1, hψ.2.1 0, by simpa using hψ.2.2 0⟩
    · have h0_same : 0 < φ (ψ 0) * φ (θ j.castSucc) :=
        lt_of_le_of_ne (not_lt.mp h0_opp) (mul_ne_zero hψ0_ne hne0).symm
      have h1_opp : φ (ψ 1) * φ (θ j.castSucc) < 0 := by
        have hm := mul_neg_of_neg_of_pos (by simpa using hψ.2.2 0 : φ (ψ 1) * φ (ψ 0) < 0) h0_same
        have hsq : 0 < φ (ψ 0) ^ 2 := sq_pos_of_ne_zero hψ0_ne
        have hid : (φ (ψ 1) * φ (ψ 0)) * (φ (ψ 0) * φ (θ j.castSucc)) =
            φ (ψ 0) ^ 2 * (φ (ψ 1) * φ (θ j.castSucc)) := by ring
        rw [hid] at hm
        by_contra hge; push Not at hge
        exact not_lt_of_ge (mul_nonneg hsq.le hge) hm
      exact ⟨ψ 1, hψ.1 1, (hψ.2.1 0).trans_le hψ0_le, h1_opp,
        ψ 2, hψ.1 2, hψ.2.1 1, by simpa using hψ.2.2 1⟩
  obtain ⟨u, hu_mem, hu_lt, hu_opp, v, hv_mem, hv_lt, hv_opp⟩ := hhi
  have htwo : ∃ w ∈ A, θ j.succ < w ∧ w < θ j.castSucc ∧
      φ w * φ (θ j.castSucc) < 0 ∧ φ (θ j.succ) * φ w < 0 := by
    rcases eq_or_lt_of_le hv_mem.2.1 with hv_eq | hv_gt
    · rw [hv_eq]
      exact ⟨u, hu_mem.1, hv_lt, hu_lt, hu_opp, hv_opp⟩
    · by_cases hv_succ : φ (θ j.succ) * φ v < 0
      · exfalso
        let θ' : Fin (k + 3) → ℝ := fun i ↦
          if h : i.val ≤ j.val then θ ⟨i.val, by omega⟩
          else if i.val = j.val + 1 then u
          else if i.val = j.val + 2 then v
          else θ ⟨i.val - 2, by omega⟩
        have halt' : IsAltSeq φ A (k + 2) θ' := by
          refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
          · dsimp only [θ']; split_ifs <;> first | exact halt.1 _ | exact hu_mem.1 | exact hv_mem.1
          · dsimp only [θ']; simp only [Fin.val_succ, Fin.val_castSucc]
            by_cases h1 : i.val + 1 ≤ j.val
            · have h0 : i.val ≤ j.val := by omega
              rw [dite_eq_left h1, dite_eq_left h0]
              exact halt.2.1 ⟨i.val, by omega⟩
            · by_cases h0 : i.val ≤ j.val
              · rw [dite_eq_right h1, ite_eq_left (by omega : i.val + 1 = j.val + 1),
                  dite_eq_left h0]
                have heq : (⟨i.val, by omega⟩ : Fin (k + 1)) = j.castSucc :=
                  Fin.ext (by dsimp; omega)
                rw [heq]; exact hu_lt
              · by_cases h2 : i.val = j.val + 1
                · rw [dite_eq_right h1, ite_eq_right (by omega), ite_eq_left (by omega),
                    dite_eq_right h0, ite_eq_left h2]
                  exact hv_lt
                · by_cases h3 : i.val = j.val + 2
                  · rw [dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega),
                      dite_eq_right h0, ite_eq_right h2, ite_eq_left h3]
                    have heq : (⟨i.val + 1 - 2, by omega⟩ : Fin (k + 1)) = j.succ :=
                      Fin.ext (by dsimp; omega)
                    rw [heq]; exact hv_gt
                  · rw [dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega),
                      dite_eq_right h0, ite_eq_right h2, ite_eq_right h3]
                    have hs : (⟨i.val - 2, by omega⟩ : Fin k).succ = ⟨i.val + 1 - 2, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have hc : (⟨i.val - 2, by omega⟩ : Fin k).castSucc =
                        ⟨i.val - 2, by omega⟩ := rfl
                    rw [← hs, ← hc]; exact halt.2.1 ⟨i.val - 2, by omega⟩
          · dsimp only [θ']; simp only [Fin.val_succ, Fin.val_castSucc]
            by_cases h1 : i.val + 1 ≤ j.val
            · have h0 : i.val ≤ j.val := by omega
              rw [dite_eq_left h1, dite_eq_left h0]
              exact halt.2.2 ⟨i.val, by omega⟩
            · by_cases h0 : i.val ≤ j.val
              · rw [dite_eq_right h1, ite_eq_left (by omega : i.val + 1 = j.val + 1),
                  dite_eq_left h0]
                have heq : (⟨i.val, by omega⟩ : Fin (k + 1)) = j.castSucc :=
                  Fin.ext (by dsimp; omega)
                rw [heq]; exact hu_opp
              · by_cases h2 : i.val = j.val + 1
                · rw [dite_eq_right h1, ite_eq_right (by omega), ite_eq_left (by omega),
                    dite_eq_right h0, ite_eq_left h2]
                  exact hv_opp
                · by_cases h3 : i.val = j.val + 2
                  · rw [dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega),
                      dite_eq_right h0, ite_eq_right h2, ite_eq_left h3]
                    have heq : (⟨i.val + 1 - 2, by omega⟩ : Fin (k + 1)) = j.succ :=
                      Fin.ext (by dsimp; omega)
                    rw [heq]; exact hv_succ
                  · rw [dite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega),
                      dite_eq_right h0, ite_eq_right h2, ite_eq_right h3]
                    have hs : (⟨i.val - 2, by omega⟩ : Fin k).succ = ⟨i.val + 1 - 2, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have hc : (⟨i.val - 2, by omega⟩ : Fin k).castSucc =
                        ⟨i.val - 2, by omega⟩ := rfl
                    rw [← hs, ← hc]; exact halt.2.2 ⟨i.val - 2, by omega⟩
        have hle := natCast_le_signChanges_of_isAltSeq halt'
        rw [hk] at hle
        exact not_lt_of_ge (Nat.cast_le.mp hle) (by omega)
      · have hv_ne : φ v ≠ 0 := fun hv0 ↦ by rw [hv0, zero_mul] at hv_opp; exact lt_irrefl 0 hv_opp
        have hv_same : 0 < φ (θ j.succ) * φ v :=
          lt_of_le_of_ne (not_lt.mp hv_succ) (mul_ne_zero hne1 hv_ne).symm
        have hu_succ : φ (θ j.succ) * φ u < 0 := by
          have hm := mul_neg_of_pos_of_neg hv_same hv_opp
          have hsq : 0 < φ v ^ 2 := sq_pos_of_ne_zero hv_ne
          have hid : (φ (θ j.succ) * φ v) * (φ v * φ u) =
              φ v ^ 2 * (φ (θ j.succ) * φ u) := by ring
          rw [hid] at hm
          by_contra hge; push Not at hge
          exact not_lt_of_ge (mul_nonneg hsq.le hge) hm
        exact ⟨u, hu_mem.1, hv_gt.trans hv_lt, hu_lt, hu_opp, hu_succ⟩
  obtain ⟨w, hwA, hw_gt, hw_lt, hw_opp1, hw_opp2⟩ := htwo
  let θ' : Fin (k + 2) → ℝ := fun i ↦
    if h : i.val ≤ j.val then θ ⟨i.val, by omega⟩
    else if i.val = j.val + 1 then w
    else θ ⟨i.val - 1, by omega⟩
  have halt' : IsAltSeq φ A (k + 1) θ' := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [θ']; split_ifs <;> first | exact halt.1 _ | exact hwA
    · dsimp only [θ']; simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : i.val + 1 ≤ j.val
      · have h0 : i.val ≤ j.val := by omega
        rw [dite_eq_left h1, dite_eq_left h0]
        exact halt.2.1 ⟨i.val, by omega⟩
      · by_cases h0 : i.val ≤ j.val
        · rw [dite_eq_right h1, ite_eq_left (by omega : i.val + 1 = j.val + 1), dite_eq_left h0]
          have heq : (⟨i.val, by omega⟩ : Fin (k + 1)) = j.castSucc := Fin.ext (by dsimp; omega)
          rw [heq]; exact hw_lt
        · by_cases h2 : i.val = j.val + 1
          · rw [dite_eq_right h1, ite_eq_right (by omega), dite_eq_right h0, ite_eq_left h2]
            have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = j.succ :=
              Fin.ext (by dsimp; omega)
            rw [heq]; exact hw_gt
          · rw [dite_eq_right h1, ite_eq_right (by omega), dite_eq_right h0, ite_eq_right h2]
            have hs : (⟨i.val - 1, by omega⟩ : Fin k).succ = ⟨i.val + 1 - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hc : (⟨i.val - 1, by omega⟩ : Fin k).castSucc = ⟨i.val - 1, by omega⟩ := rfl
            rw [← hs, ← hc]; exact halt.2.1 ⟨i.val - 1, by omega⟩
    · dsimp only [θ']; simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : i.val + 1 ≤ j.val
      · have h0 : i.val ≤ j.val := by omega
        rw [dite_eq_left h1, dite_eq_left h0]
        exact halt.2.2 ⟨i.val, by omega⟩
      · by_cases h0 : i.val ≤ j.val
        · rw [dite_eq_right h1, ite_eq_left (by omega : i.val + 1 = j.val + 1), dite_eq_left h0]
          have heq : (⟨i.val, by omega⟩ : Fin (k + 1)) = j.castSucc := Fin.ext (by dsimp; omega)
          rw [heq]; exact hw_opp1
        · by_cases h2 : i.val = j.val + 1
          · rw [dite_eq_right h1, ite_eq_right (by omega), dite_eq_right h0, ite_eq_left h2]
            have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = j.succ :=
              Fin.ext (by dsimp; omega)
            rw [heq]; exact hw_opp2
          · rw [dite_eq_right h1, ite_eq_right (by omega), dite_eq_right h0, ite_eq_right h2]
            have hs : (⟨i.val - 1, by omega⟩ : Fin k).succ = ⟨i.val + 1 - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hc : (⟨i.val - 1, by omega⟩ : Fin k).castSucc = ⟨i.val - 1, by omega⟩ := rfl
            rw [← hs, ← hc]; exact halt.2.2 ⟨i.val - 1, by omega⟩
  have hle := natCast_le_signChanges_of_isAltSeq halt'
  rw [hk] at hle
  exact not_lt_of_ge (Nat.cast_le.mp hle) (Nat.lt_succ_self k)

/-- If $a$ has the same nonzero sign as $c$, $b$ has the same nonzero sign as $d$, and $cd < 0$,
then $ab < 0$. -/
lemma opp_sign_of_same_sign {a b c d : ℝ}
    (h1 : 0 < a * c) (h2 : 0 < b * d) (hcd : c * d < 0) : a * b < 0 := by
  have hm := mul_neg_of_pos_of_neg (mul_pos h1 h2) hcd
  have hid : (a * c) * (b * d) * (c * d) = (a * b) * (c * d) ^ 2 := by ring
  rw [hid] at hm
  by_contra hge; push Not at hge
  exact not_lt_of_ge (mul_nonneg hge (sq_nonneg (c * d))) hm

/-- If $a$ has the same nonzero sign as $c$, $b$ has the same nonzero sign as $d$, and $cd > 0$,
then $ab > 0$. -/
lemma same_sign_of_same_sign {a b c d : ℝ}
    (h1 : 0 < a * c) (h2 : 0 < b * d) (hcd : 0 < c * d) : 0 < a * b := by
  have hm := mul_pos (mul_pos h1 h2) hcd
  have hid : (a * c) * (b * d) * (c * d) = (a * b) * (c * d) ^ 2 := by ring
  rw [hid] at hm
  by_contra hle; push Not at hle
  exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg (c * d))) hm

/-- Given the greedy discrete alternating sequence `idx` on $\{0, \dots, M\}$ for $y_t$ with
$y_t(M) \ne 0$ and $\mathrm{sc}(y_t, \mathbb{K}_{-\tau(t)}^M) = k$, there exists a maximal
alternating sequence $\theta : \mathrm{Fin}\,(k + 1) \to \mathbb{R}$ on $\mathbb{K}_{-\tau(t)}^M$
agreeing on $\{0, \dots, n\}$ with `idx` and satisfying $-\tau(t) < \theta_k$. -/
lemma exists_strict_altSeq_with_greedy_discrete {N : ℕ} {sys : CyclicDDE N}
    (hdelay : sys.IsValidDelay) {a b : ℝ} {x y : Fin (N + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hy : IsSolOn (linearizedCyclicDDE sys (Icc a b) x t₀) (Icc a b) y)
    {t : ℝ} (ht : t ∈ Icc a b) {M : ℕ}
    {k n : ℕ} (hk : signChanges (extendByZero sys.r N (segment sys.r N y t))
      (truncKSet (-sys.delay t) M) = (k : ℕ∞))
    {idx : Fin (n + 1) → ℕ}
    (hle_M : ∀ j : Fin (n + 1), idx j ≤ M)
    (hlt_idx : ∀ j : Fin n, idx j.succ < idx j.castSucc)
    (hneg_idx : ∀ j : Fin n,
      extendByZero sys.r N (segment sys.r N y t) (idx j.succ : ℝ) *
        extendByZero sys.r N (segment sys.r N y t) (idx j.castSucc : ℝ) < 0)
    (hbot_idx : ∀ l ∈ Icc 0 (idx (Fin.last n)),
      0 ≤ extendByZero sys.r N (segment sys.r N y t) (l : ℝ) *
        extendByZero sys.r N (segment sys.r N y t) (idx (Fin.last n) : ℝ))
    (hsc_disc : signChanges (extendByZero sys.r N (segment sys.r N y t))
      ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M) = (n : ℕ∞))
    (hl₀_ne : extendByZero sys.r N (segment sys.r N y t) (idx (Fin.last n) : ℝ) ≠ 0) :
    n ≤ k ∧ ∃ θ : Fin (k + 1) → ℝ,
      IsAltSeq (extendByZero sys.r N (segment sys.r N y t)) (truncKSet (-sys.delay t) M) k θ ∧
      (∀ (j : Fin (n + 1)) (hj : j.val < k + 1), θ ⟨j.val, hj⟩ = (idx j : ℝ)) ∧
      -sys.delay t < θ (Fin.last k) := by
  let y_t := segment sys.r N y t
  let a_t := -sys.delay t
  have ha_t_Ico : a_t ∈ Ico (-sys.r) 0 := by
    have hd := hdelay.2.2.2 t
    exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have ha_t_le : -sys.r ≤ a_t := ha_t_Ico.1
  have ha_t_lt0 : a_t < 0 := ha_t_Ico.2
  let l₀ := idx (Fin.last n)
  have hl₀_le : l₀ ≤ M := hle_M (Fin.last n)
  have hsc_bot_nat : signChanges (extendByZero sys.r N y_t)
      ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 l₀) = 0 := by
    apply signChanges_eq_zero_of_nonneg_or_nonpos
    rcases lt_or_gt_of_ne hl₀_ne with hneg | hpos
    · right; intro z hz; rcases hz with ⟨i, hi, rfl⟩
      have hb := hbot_idx i hi
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge hb (mul_neg_of_pos_of_neg hgt hneg)
    · left; intro z hz; rcases hz with ⟨i, hi, rfl⟩
      have hb := hbot_idx i hi
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hb (mul_neg_of_neg_of_pos hlt hpos)
  have hsc_tail :
      signChanges (extendByZero sys.r N y_t) (truncKSet a_t l₀) + (n : ℕ∞) = (k : ℕ∞) := by
    rcases Nat.eq_zero_or_pos l₀ with hl₀_0 | hl₀_pos
    · have h0_ne : extendByZero sys.r N y_t 0 ≠ 0 := by simpa [y_t, l₀, hl₀_0] using hl₀_ne
      have hsp := signChanges_truncKSet_split_Icc_le (M := M) y_t (a := a_t) (p := (0 : ℝ))
        ha_t_lt0.le le_rfl h0_ne
      have htr0 : truncKSet 0 M = (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M := by
        ext z; rw [truncKSet_def]
        simp only [Icc_self, mem_union, mem_singleton_iff, mem_image, mem_Icc]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, ⟨le_rfl, Nat.zero_le M⟩, by simp⟩
          · exact ⟨i, ⟨Nat.zero_le i, hi.2⟩, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · left; simp
          · right; exact ⟨i, ⟨hip, hi.2⟩, rfl⟩
      rw [htr0, hsc_disc] at hsp
      have htr_l : truncKSet a_t l₀ = Icc a_t 0 := by
        rw [truncKSet_def]; simp [hl₀_0]
      rw [htr_l, ← hsp, hk]
    · have hsp := signChanges_truncKSet_split_nat_le (a := a_t) hl₀_pos hl₀_le y_t hl₀_ne
      have hl₀_mem_d : (l₀ : ℝ) ∈ (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M :=
        ⟨l₀, ⟨Nat.zero_le l₀, hl₀_le⟩, rfl⟩
      have hsp_disc := signChanges_eq_add_of_ne_zero (φ := extendByZero sys.r N y_t)
        hl₀_mem_d hl₀_ne
      have hL_d : ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M) ∩ Iic (l₀ : ℝ) =
          (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 l₀ := by
        ext z; simp only [mem_inter_iff, mem_image, mem_Icc, mem_Iic]; constructor
        · rintro ⟨⟨i, hi, rfl⟩, hil⟩; exact ⟨i, ⟨hi.1, Nat.cast_le.mp hil⟩, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, ⟨hi.1, hi.2.trans hl₀_le⟩, rfl⟩, Nat.cast_le.mpr hi.2⟩
      have hR_d : ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 M) ∩ Ici (l₀ : ℝ) =
          (fun i : ℕ ↦ (i : ℝ)) '' Icc l₀ M := by
        ext z; simp only [mem_inter_iff, mem_image, mem_Icc, mem_Ici]; constructor
        · rintro ⟨⟨i, hi, rfl⟩, hli⟩; exact ⟨i, ⟨Nat.cast_le.mp hli, hi.2⟩, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, ⟨(Nat.zero_le _).trans hi.1, hi.2⟩, rfl⟩, Nat.cast_le.mpr hi.1⟩
      rw [hL_d, hR_d, hsc_bot_nat, zero_add] at hsp_disc
      rw [← hsp_disc, hsc_disc] at hsp
      rw [← hsp, hk]
  have hn_le_k : n ≤ k := Nat.cast_le.mp (le_add_self.trans hsc_tail.le)
  refine ⟨hn_le_k, ?_⟩
  let m := k - n
  have hnm : n + m = k := Nat.add_sub_of_le hn_le_k
  have hm_eq : signChanges (extendByZero sys.r N y_t) (truncKSet a_t l₀) = (m : ℕ∞) := by
    cases hsc : signChanges (extendByZero sys.r N y_t) (truncKSet a_t l₀) with
    | top =>
      rw [hsc, top_add] at hsc_tail
      exact absurd hsc_tail (ENat.top_ne_natCast k)
    | coe s =>
      rw [hsc, ← Nat.cast_add, Nat.cast_inj] at hsc_tail
      exact congrArg Nat.cast (by omega)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hkn : n = k := by omega
    subst hkn
    refine ⟨fun j ↦ (idx j : ℝ),
      ⟨fun j ↦ by
        rcases Nat.eq_zero_or_pos (idx j) with h0 | hpos
        · exact Or.inl ⟨by dsimp only; rw [h0, Nat.cast_zero]; exact ha_t_lt0.le, by simp [h0]⟩
        · exact Or.inr ⟨idx j, ⟨hpos, hle_M j⟩, rfl⟩,
       fun j ↦ Nat.cast_lt.mpr (hlt_idx j),
       fun j ↦ hneg_idx j⟩,
      fun _ _ ↦ rfl, lt_of_lt_of_le ha_t_lt0 (Nat.cast_nonneg _)⟩
  · have hex_ψ_strict : ∃ ψ : Fin (m + 1) → ℝ,
        IsAltSeq (extendByZero sys.r N y_t) (truncKSet a_t l₀) m ψ ∧
        a_t < ψ (Fin.last m) := by
      obtain ⟨ψ₀, hψ₀⟩ := exists_isAltSeq_of_natCast_le_signChanges (k := m) hm_pos hm_eq.ge
      have ha_le_last : a_t ≤ ψ₀ (Fin.last m) := by
        rcases hψ₀.1 (Fin.last m) with hIcc | ⟨r', _, hr'_eq⟩
        · exact hIcc.1
        · have hr0 : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
          have hr'_eq' : (r' : ℝ) = ψ₀ (Fin.last m) := hr'_eq
          linarith [ha_t_lt0]
      rcases lt_or_eq_of_le ha_le_last with hgt | heq
      · exact ⟨ψ₀, hψ₀, hgt⟩
      · have hprev_lt : a_t < ψ₀ ⟨m - 1, by omega⟩ := by
          have hlt_m := hψ₀.2.1 ⟨m - 1, by omega⟩
          have hsucc_m : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
            Fin.ext (by dsimp [Fin.last]; omega)
          have hcast_m : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := rfl
          rw [hsucc_m, hcast_m, ← heq] at hlt_m
          exact hlt_m
        have hlast_ne : extendByZero sys.r N y_t a_t ≠ 0 := by
          rw [heq]; exact hψ₀.ne_zero hm_pos (Fin.last m)
        have hlast_val : extendByZero sys.r N y_t a_t = y 0 (t + a_t) := by
          rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht)
            ⟨ha_t_le, ha_t_lt0.le⟩, coord_of_le _ (Nat.zero_le N)]
          rfl
        have hy_ne : y 0 (t + a_t) ≠ 0 := by rwa [← hlast_val]
        let D := {w : ℝ | ∃ u ∈ Icc a b, w ∈ Icc (u - sys.r) u}
        have hmem_D : t + a_t ∈ D :=
          ⟨t, ht, ⟨by linarith [ha_t_le], by linarith [ha_t_lt0]⟩⟩
        obtain ⟨δ', hδ', hball⟩ := Metric.continuousWithinAt_iff.mp
          (hy.continuousOn_coord0 (t + a_t) hmem_D) (|y 0 (t + a_t)| / 2)
          (half_pos (abs_pos.mpr hy_ne))
        let b_ub := min 0 (ψ₀ ⟨m - 1, by omega⟩)
        have ha_lt_bub : a_t < b_ub := lt_min ha_t_lt0 hprev_lt
        let c := a_t + min ((b_ub - a_t) / 2) (δ' / 2)
        have hca : a_t < c := by
          have hmin := lt_min (half_pos (sub_pos.mpr ha_lt_bub)) (half_pos hδ')
          dsimp [c]; linarith
        have hcb : c < b_ub := by
          have h1 : min ((b_ub - a_t) / 2) (δ' / 2) ≤ (b_ub - a_t) / 2 := min_le_left _ _
          have h2 := half_lt_self (sub_pos.mpr ha_lt_bub)
          dsimp [c]; linarith
        have hc_Icc : c ∈ Icc (-sys.r) 0 :=
          ⟨by linarith [ha_t_le, hca], hcb.le.trans (min_le_left _ _)⟩
        have hc_D : t + c ∈ D :=
          ⟨t, ht, ⟨by linarith [hc_Icc.1], by linarith [hc_Icc.2]⟩⟩
        have hcdist : dist (t + c) (t + a_t) < δ' := by
          rw [Real.dist_eq, show t + c - (t + a_t) = c - a_t by ring,
            abs_of_pos (sub_pos.mpr hca)]
          have h1 : min ((b_ub - a_t) / 2) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
          have h2 := half_lt_self hδ'
          dsimp [c]; linarith
        have hc_lt := hball hc_D hcdist
        have h0_fin : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
        rw [Real.dist_eq, coord_of_le _ (Nat.zero_le N), coord_of_le _ (Nat.zero_le N),
          h0_fin, abs_lt] at hc_lt
        have hc_val : extendByZero sys.r N y_t c = y 0 (t + c) := by
          rw [segment_apply_Icc hdelay.1 N (hy.continuousOn_Icc ht) hc_Icc,
            coord_of_le _ (Nat.zero_le N)]
          rfl
        have hc_same : 0 < extendByZero sys.r N y_t c * extendByZero sys.r N y_t a_t := by
          rw [hc_val, hlast_val]
          rcases lt_or_gt_of_ne hy_ne with hneg | hpos
          · rw [abs_of_neg hneg] at hc_lt
            exact mul_pos_of_neg_of_neg (by linarith [hc_lt.2]) hneg
          · rw [abs_of_pos hpos] at hc_lt
            exact mul_pos (by linarith [hc_lt.1]) hpos
        have hprev_neg : extendByZero sys.r N y_t a_t *
            extendByZero sys.r N y_t (ψ₀ ⟨m - 1, by omega⟩) < 0 := by
          have hlt_m := hψ₀.2.2 ⟨m - 1, by omega⟩
          have hsucc_m : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
            Fin.ext (by dsimp [Fin.last]; omega)
          have hcast_m : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := rfl
          rw [hsucc_m, hcast_m, ← heq] at hlt_m
          exact hlt_m
        have hc_neg : extendByZero sys.r N y_t c *
            extendByZero sys.r N y_t (ψ₀ ⟨m - 1, by omega⟩) < 0 := by
          have hm := mul_neg_of_pos_of_neg hc_same hprev_neg
          have hsq : 0 < extendByZero sys.r N y_t a_t ^ 2 := sq_pos_of_ne_zero hlast_ne
          have hid : (extendByZero sys.r N y_t c * extendByZero sys.r N y_t a_t) *
              (extendByZero sys.r N y_t a_t *
                extendByZero sys.r N y_t (ψ₀ ⟨m - 1, by omega⟩)) =
              extendByZero sys.r N y_t a_t ^ 2 *
                (extendByZero sys.r N y_t c *
                  extendByZero sys.r N y_t (ψ₀ ⟨m - 1, by omega⟩)) := by ring
          rw [hid] at hm
          by_contra hge; push Not at hge
          exact not_lt_of_ge (mul_nonneg hsq.le hge) hm
        let ψ' : Fin (m + 1) → ℝ := Function.update ψ₀ (Fin.last m) c
        refine ⟨ψ', ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
        · dsimp only [ψ']
          by_cases hi : i = Fin.last m
          · subst hi; rw [Function.update_self]
            exact Or.inl ⟨hca.le, hcb.le.trans (min_le_left _ _)⟩
          · rw [Function.update_of_ne hi]; exact hψ₀.1 i
        · dsimp only [ψ']
          by_cases hi : i.succ = Fin.last m
          · have hi_cast : i.castSucc ≠ Fin.last m := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hi_eq : i.castSucc = ⟨m - 1, by omega⟩ := by
              have := congrArg Fin.val hi; ext; dsimp [Fin.last] at this ⊢; omega
            rw [hi, Function.update_self, Function.update_of_ne hi_cast, hi_eq]
            exact hcb.trans_le (min_le_right _ _)
          · have hi_cast : i.castSucc ≠ Fin.last m := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hi, Function.update_of_ne hi_cast]
            exact hψ₀.2.1 i
        · dsimp only [ψ']
          by_cases hi : i.succ = Fin.last m
          · have hi_cast : i.castSucc ≠ Fin.last m := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hi_eq : i.castSucc = ⟨m - 1, by omega⟩ := by
              have := congrArg Fin.val hi; ext; dsimp [Fin.last] at this ⊢; omega
            rw [hi, Function.update_self, Function.update_of_ne hi_cast, hi_eq]
            exact hc_neg
          · have hi_cast : i.castSucc ≠ Fin.last m := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hi, Function.update_of_ne hi_cast]
            exact hψ₀.2.2 i
        · dsimp [ψ']; rw [Function.update_self]; exact hca
    obtain ⟨ψ, hψ_alt, hψ_gt⟩ := hex_ψ_strict
    have hsucc0 : (⟨0, hm_pos⟩ : Fin m).succ = 1 :=
      Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm)
    have hcast0 : (⟨0, hm_pos⟩ : Fin m).castSucc = 0 := rfl
    have hψ1_neg : ψ 1 < 0 := by
      by_contra hge; push Not at hge
      have hlt10 : ψ 1 < ψ 0 := by
        have h := hψ_alt.2.1 ⟨0, hm_pos⟩
        rwa [hsucc0, hcast0] at h
      have hψ0_gt : 0 < ψ 0 := hge.trans_lt hlt10
      have hmem0 : ψ 0 ∈ (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 l₀ := by
        rcases hψ_alt.1 0 with hIcc | ⟨r', hr', hr'_eq⟩
        · linarith [hIcc.2]
        · exact ⟨r', ⟨Nat.zero_le r', hr'.2⟩, hr'_eq⟩
      have hmem1 : ψ 1 ∈ (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 l₀ := by
        rcases hψ_alt.1 1 with hIcc | ⟨r', hr', hr'_eq⟩
        · rcases eq_or_lt_of_le hge with h0 | hgt0
          · exact ⟨0, ⟨le_rfl, Nat.zero_le l₀⟩, by simp [h0]⟩
          · linarith [hIcc.2]
        · exact ⟨r', ⟨Nat.zero_le r', hr'.2⟩, hr'_eq⟩
      have hle1 : (1 : ℕ∞) ≤ signChanges (extendByZero sys.r N y_t)
          ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 l₀) :=
        natCast_le_signChanges_of_isAltSeq
          (⟨fun i ↦ by fin_cases i <;> assumption,
            fun j ↦ by fin_cases j; exact hlt10,
            fun j ↦ by
              fin_cases j
              have h := hψ_alt.2.2 ⟨0, hm_pos⟩
              rwa [hsucc0, hcast0] at h⟩ :
            IsAltSeq (extendByZero sys.r N y_t) ((fun i : ℕ ↦ (i : ℝ)) '' Icc 0 l₀) 1
              ![ψ 0, ψ 1])
      rw [hsc_bot_nat] at hle1; exact absurd hle1 (by decide)
    have hsame_join : 0 < extendByZero sys.r N y_t (ψ 0) * extendByZero sys.r N y_t (l₀ : ℝ) := by
      rcases le_or_gt 0 (ψ 0) with hge0 | hlt0
      · have hmem0 : ψ 0 ∈ (fun i : ℕ ↦ (i : ℝ)) '' Icc 0 l₀ := by
          rcases hψ_alt.1 0 with hIcc | ⟨r', hr', hr'_eq⟩
          · exact ⟨0, ⟨le_rfl, Nat.zero_le l₀⟩, by simp [le_antisymm hIcc.2 hge0]⟩
          · exact ⟨r', ⟨Nat.zero_le r', hr'.2⟩, hr'_eq⟩
        rcases hmem0 with ⟨i0, hi0, hi0_eq⟩
        rw [← hi0_eq]
        exact lt_of_le_of_ne (hbot_idx i0 hi0)
          (mul_ne_zero (hi0_eq ▸ hψ_alt.ne_zero hm_pos 0) hl₀_ne).symm
      · by_contra hle_j; push Not at hle_j
        have hneg_j : extendByZero sys.r N y_t (ψ 0) * extendByZero sys.r N y_t (l₀ : ℝ) < 0 :=
          lt_of_le_of_ne hle_j (mul_ne_zero (hψ_alt.ne_zero hm_pos 0) hl₀_ne)
        have hl₀_mem : (l₀ : ℝ) ∈ truncKSet a_t l₀ := by
          rcases Nat.eq_zero_or_pos l₀ with h0 | hpos
          · exact Or.inl ⟨by linarith [ha_t_le, ha_t_lt0], by simp [h0]⟩
          · exact Or.inr ⟨l₀, ⟨hpos, le_rfl⟩, rfl⟩
        let ψ' : Fin (m + 2) → ℝ := Fin.cons (l₀ : ℝ) ψ
        have halt' : IsAltSeq (extendByZero sys.r N y_t) (truncKSet a_t l₀) (m + 1) ψ' := by
          refine ⟨fun i ↦ Fin.cases hl₀_mem hψ_alt.1 i, fun i ↦ ?_, fun i ↦ ?_⟩
          · refine Fin.cases ?_ (fun j ↦ hψ_alt.2.1 j) i
            simpa [ψ'] using hlt0.trans_le (Nat.cast_nonneg l₀)
          · refine Fin.cases ?_ (fun j ↦ hψ_alt.2.2 j) i
            simpa [ψ'] using hneg_j
        have hle_m : ((m + 1 : ℕ) : ℕ∞) ≤
            signChanges (extendByZero sys.r N y_t) (truncKSet a_t l₀) :=
          natCast_le_signChanges_of_isAltSeq halt'
        rw [hm_eq] at hle_m
        exact not_lt_of_ge (Nat.cast_le.mp hle_m) (Nat.lt_succ_self m)
    have hneg_l₀_ψ1 : extendByZero sys.r N y_t (ψ 1) * extendByZero sys.r N y_t (l₀ : ℝ) < 0 := by
      have h10 := hψ_alt.2.2 ⟨0, hm_pos⟩
      rw [hsucc0, hcast0] at h10
      have hm := mul_neg_of_neg_of_pos h10 hsame_join
      have hsq : 0 < extendByZero sys.r N y_t (ψ 0) ^ 2 :=
        sq_pos_of_ne_zero (hψ_alt.ne_zero hm_pos 0)
      have hid : (extendByZero sys.r N y_t (ψ 1) * extendByZero sys.r N y_t (ψ 0)) *
          (extendByZero sys.r N y_t (ψ 0) * extendByZero sys.r N y_t (l₀ : ℝ)) =
          extendByZero sys.r N y_t (ψ 0) ^ 2 *
            (extendByZero sys.r N y_t (ψ 1) * extendByZero sys.r N y_t (l₀ : ℝ)) := by ring
      rw [hid] at hm
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg hsq.le hge) hm
    let θ : Fin (k + 1) → ℝ := fun j ↦
      if hj : j.val ≤ n then (idx ⟨j.val, Nat.lt_succ_of_le hj⟩ : ℝ)
      else ψ ⟨j.val - n, by omega⟩
    refine ⟨θ, ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun j _ ↦ ?_, ?_⟩
    · dsimp only [θ]
      split_ifs with hj
      · rcases Nat.eq_zero_or_pos (idx ⟨j.val, Nat.lt_succ_of_le hj⟩) with h0 | hpos
        · exact Or.inl ⟨by linarith [ha_t_le, ha_t_lt0], by simp [h0]⟩
        · exact Or.inr ⟨idx ⟨j.val, Nat.lt_succ_of_le hj⟩, ⟨hpos, hle_M _⟩, rfl⟩
      · rcases hψ_alt.1 ⟨j.val - n, by omega⟩ with hIcc | ⟨r', hr', hr'_eq⟩
        · exact Or.inl hIcc
        · exact Or.inr ⟨r', ⟨hr'.1, hr'.2.trans hl₀_le⟩, hr'_eq⟩
    · dsimp only [θ]
      by_cases hj1 : j.val + 1 ≤ n
      · have hj0 : j.val ≤ n := by omega
        simp only [Fin.val_succ, hj1, ↓reduceDIte, Fin.val_castSucc, hj0]
        exact Nat.cast_lt.mpr (hlt_idx ⟨j.val, by omega⟩)
      · by_cases hj0 : j.val ≤ n
        · have hjn : j.val = n := by omega
          simp only [Fin.val_succ, hj1, ↓reduceDIte, Fin.val_castSucc, hj0]
          have hidx_last : (⟨j.val, Nat.lt_succ_of_le hj0⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext hjn
          have hψ_one : (⟨j.val + 1 - n, by omega⟩ : Fin (m + 1)) = 1 :=
            Fin.ext (by dsimp; rw [hjn, Nat.add_sub_cancel_left,
              Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
          rw [hidx_last, hψ_one]
          exact hψ1_neg.trans_le (Nat.cast_nonneg l₀)
        · simp only [Fin.val_succ, hj1, ↓reduceDIte, Fin.val_castSucc, hj0]
          have hlt_sub : (⟨j.val - n, by omega⟩ : Fin m).succ = ⟨j.val + 1 - n, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hcast_sub : (⟨j.val - n, by omega⟩ : Fin m).castSucc = ⟨j.val - n, by omega⟩ := rfl
          rw [← hlt_sub, ← hcast_sub]
          exact hψ_alt.2.1 ⟨j.val - n, by omega⟩
    · dsimp only [θ]
      by_cases hj1 : j.val + 1 ≤ n
      · have hj0 : j.val ≤ n := by omega
        simp only [Fin.val_succ, hj1, ↓reduceDIte, Fin.val_castSucc, hj0]
        exact hneg_idx ⟨j.val, by omega⟩
      · by_cases hj0 : j.val ≤ n
        · have hjn : j.val = n := by omega
          simp only [Fin.val_succ, hj1, ↓reduceDIte, Fin.val_castSucc, hj0]
          have hidx_last : (⟨j.val, Nat.lt_succ_of_le hj0⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext hjn
          have hψ_one : (⟨j.val + 1 - n, by omega⟩ : Fin (m + 1)) = 1 :=
            Fin.ext (by dsimp; rw [hjn, Nat.add_sub_cancel_left,
              Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
          rw [hidx_last, hψ_one]
          exact hneg_l₀_ψ1
        · simp only [Fin.val_succ, hj1, ↓reduceDIte, Fin.val_castSucc, hj0]
          have hlt_sub : (⟨j.val - n, by omega⟩ : Fin m).succ = ⟨j.val + 1 - n, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hcast_sub : (⟨j.val - n, by omega⟩ : Fin m).castSucc = ⟨j.val - n, by omega⟩ := rfl
          rw [← hlt_sub, ← hcast_sub]
          exact hψ_alt.2.2 ⟨j.val - n, by omega⟩
    · have hle_n : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      simp [θ, hle_n]
    · dsimp only [θ]
      have hnot_le : ¬ ((Fin.last k).val ≤ n) := by dsimp [Fin.last]; omega
      simp only [hnot_le, ↓reduceDIte]
      have hlast_eq : (⟨(Fin.last k).val - n, by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext rfl
      rw [hlast_eq]
      exact hψ_gt

end TruncatedSplitting

end Papers.arxiv_2502_03648
