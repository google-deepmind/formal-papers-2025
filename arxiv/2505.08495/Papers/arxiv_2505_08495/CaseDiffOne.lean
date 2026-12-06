module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08495.CaseDiffOneBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Non-Existence of Lattice Tilings by `𝓑(n, 2, k, k - 1)`

This module completes the Section 4 (`L541–616`) case analysis of `arXiv:2505.08495v1` for
`k₁ = k ≥ 2` and `k₂ = k - 1`, building on Lemma 4.1 (`\label{lemma19}`, `L554–564`) and the
counting bounds in `CaseDiffOneBounds` to eliminate `|T| ≥ 4`, `|T| = 3` with `k = 2` (over
`ZMod 37`), and `|T| = 3` with `k ≥ 3`. It proves under standard Lean axioms Equation `(4)`
(`\label{eq10}`, `L594–595`) and Theorem 1.2 (`\label{mainthm5}`, `L85–87`): no lattice tiling of
`ℤⁿ` by `𝓑(n, 2, k, k - 1)` exists for `n ≥ 3` and `k ≥ 2`.

## Main declarations

* `Papers.arxiv_2505_08495.IsBallTilingSet.not_three_le_ncard`: non-existence of any
  `IsBallTilingSet k (k - 1) T` with `k ≥ 2` and `|T| ≥ 3`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.eq10_diff_one`: Equation `(4)` (`\label{eq10}`,
  `L594–595`) for `k₁ = k ≥ 2` and `k₂ = k - 1`.
* `Papers.arxiv_2505_08495.not_hasLatticeTiling_errorBall_succ`: Theorem 1.2 (`\label{mainthm5}`,
  `L85–87`), non-existence of lattice tilings of `ℤⁿ` by `𝓑(n, 2, k, k - 1)` for all `n ≥ 3` and
  `k ≥ 2`.

## Source correspondence

* Section 4 (`L541–616`), Lemma 4.1 (`\label{lemma19}`, `L554–564`): upstream block bounds from
  `CaseDiffOneBounds`.
* Section 4, Eq `(4)` (`\label{eq10}`, `L594–595`): `IsBallTilingSet.eq10_diff_one` (using the
  internal counting helper `eq10_diff_one_repaired`).
* Section 4 (`L596–599`): elimination of `|T| ≥ 4` (`not_isBallTilingSet_four`,
  `not_isBallTilingSet_five_of_psiOne_eq_two`, `not_isBallTilingSet_of_four_le`).
* Section 4 (`L599–600`): elimination of `𝓑(3, 2, 2, 1)` (`not_isBallTilingSet_three_two`).
* Section 4 (`L602–616`), Theorem 1.2 (`\label{mainthm5}`, `L85–87`): elimination of
  `|T| = 3, k ≥ 3` (`psiPow_two_k_succ_le_two_of_three`, `two_le_psi_succ_diag_of_three`,
  `not_isBallTilingSet_three_of_three_le`), `IsBallTilingSet.not_three_le_ncard`, and
  `not_hasLatticeTiling_errorBall_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Private set and arithmetic helpers -/

private theorem mem_upperIcc_self {k : ℕ} (hk : 2 ≤ k) :
    (k : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) := by rw [mem_puncturedIcc]; omega

private theorem one_mem_lowerIcc {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) := by rw [mem_puncturedIcc]; omega

private theorem neg_one_mem_lowerIcc {k : ℕ} (hk : 2 ≤ k) :
    (-1 : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) := by
  rw [mem_puncturedIcc]; omega

private theorem ncard_biUnion_finset_eq {α β : Type*} [Finite β]
    (s : Finset α) (f : α → Set β) (hdisj : (s : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (f a) (⋃ x ∈ s, f x) := Set.disjoint_left.mpr fun y hya hyu ↦ by
      simp only [Set.mem_iUnion] at hyu; obtain ⟨b, hbs, hyb⟩ := hyu
      exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbs)) (fun hEq ↦ ha (hEq ▸ hbs))) hya hyb
    rw [show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext y; simp,
      Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Finset.sum_insert ha,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private theorem exists_two_mul_choose_two (n : ℕ) :
    ∃ v, n * (n - 1) = 2 * v ∧ n.choose 2 = v := by
  rcases Nat.even_mul_pred_self n |>.two_dvd with ⟨v, hv⟩
  exact ⟨v, hv, by rw [Nat.choose_two_right, hv, Nat.mul_div_cancel_left _ (by decide)]⟩

private theorem set_eq_triple_of_ncard_three {α : Type*} {T : Set α} (hT : T.Finite)
    (hm : T.ncard = 3) {a b c : α} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : T = {a, b, c} := by
  refine (Set.eq_of_subset_of_ncard_le (by rintro x (rfl | rfl | rfl) <;> assumption) ?_ hT).symm
  rw [hm, Set.ncard_insert_of_notMem (by simp [hab, hac]),
    Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]

private theorem exists_three_elems_of_ncard_eq_three {α : Type*} {T : Set α}
    (hT : T.Finite) (hm : T.ncard = 3) :
    ∃ g₁ g₂ g₃, g₁ ∈ T ∧ g₂ ∈ T ∧ g₃ ∈ T ∧ g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧ T = {g₁, g₂, g₃} := by
  obtain ⟨g₁, hg₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T.ncard ≠ 0)
  have hsub1 : (T \ {g₁}).ncard = 2 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hg₁), Set.ncard_singleton, hm]
  obtain ⟨g₂, hg₂', g₃, hg₃', hg23⟩ :=
    (Set.one_lt_ncard hT.sdiff).mp (by omega : 1 < (T \ {g₁}).ncard)
  rw [Set.mem_sdiff, Set.mem_singleton_iff] at hg₂' hg₃'
  exact ⟨g₁, g₂, g₃, hg₁, hg₂'.1, hg₃'.1, Ne.symm hg₂'.2, Ne.symm hg₃'.2, hg23,
    set_eq_triple_of_ncard_three hT hm hg₁ hg₂'.1 hg₃'.1 (Ne.symm hg₂'.2) (Ne.symm hg₃'.2) hg23⟩

/-! ### 2. Eliminating `|T| ≥ 4` -/

namespace IsBallTilingSet

variable {k : ℕ} {G : Type*} [CommGroup G] {T : Set G}

private theorem eq10_diff_one_repaired (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    (hm : 2 ≤ T.ncard) :
    3 * T.ncard.choose 2 ≤
      (2 + 2 * psiOne T (2 * (k : ℤ))) * T.ncard - 4 * psiOne T (2 * (k : ℤ)) +
        2 * psi T (-(k : ℤ)) k k + psiPow T (2 * (k : ℤ)) (-(k : ℤ)) := by
  have hm1_lo := neg_one_mem_lowerIcc hk
  have hkm1_mem : ((k - 1 : ℕ) : ℤ) ∈
      (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase (-1) := by
    rw [Finset.mem_erase, mem_puncturedIcc]; omega
  have hlo := h.ncard_inter_pair_lower_bound hk hm1_lo (by omega)
  have hup := h.ncard_inter_pair_sum_le hk hm hm1_lo (by omega) hkm1_mem fun j hj hjk ↦ by
    obtain ⟨hj1, hjI⟩ := Finset.mem_erase.mp hj
    have := mem_puncturedIcc.mp hjI; rw [mem_puncturedIcc]; omega
  rw [show (-1 : ℤ) - ((k - 1 : ℕ) : ℤ) = -(k : ℤ) by omega] at hup
  have hrew : (2 + 2 * psiOne T (2 * (k : ℤ))) * T.ncard - 4 * psiOne T (2 * (k : ℤ)) =
      2 * T.ncard + 2 * (T.ncard - 2) * psiOne T (2 * (k : ℤ)) := by
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hm
    set p := psiOne T (2 * (k : ℤ))
    rw [hm_eq, show 2 + m - 2 = m by omega,
      show (2 + 2 * p) * (2 + m) = 4 * p + (2 * (2 + m) + 2 * m * p) by ring,
      Nat.add_sub_cancel_left]
  omega

private theorem not_isBallTilingSet_four (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    (hm4 : T.ncard = 4) : False := by
  have := h.finite_group; have hkI := mem_upperIcc_self hk
  have hch4 : Nat.choose 4 2 = 6 := by decide
  have hcard_odd : Nat.card G % 2 = 1 := by
    have hc := h.card_group; rw [hm4, hch4] at hc
    have : (k + (k - 1)) ^ 2 % 2 = 1 := by simp [Nat.pow_mod, show (k + (k - 1)) % 2 = 1 by omega]
    omega
  have hpsi0 := h.psiOne_eq_zero_of_odd_card hk hcard_odd
  let A := {x ∈ T | x ^ (-(k : ℤ)) ∈ pairPowerSet T k k}
  let B := {t ∈ T | t ^ (2 * (k : ℤ)) ∈ powerSet T (-(k : ℤ))}
  let C := {t ∈ T | t ^ (2 * (k : ℤ)) ∈ pairPowerSet T k k}
  have hA_le : A.ncard ≤ 4 := by
    have hp := h.psi_neg_k_add_psiOne_le hk; rwa [psi_def, hpsi0, hm4] at hp
  have hB_le : B.ncard ≤ 4 := by
    have hp := h.psiPow_neg_k_add_psiOne_le hk; rwa [psiPow_def, hpsi0, hm4] at hp
  have hsum_ineq : 18 + 2 * C.ncard ≤ 8 + 2 * A.ncard + B.ncard := by
    have hm1_lo := neg_one_mem_lowerIcc hk
    have hkm1_mem : ((k - 1 : ℕ) : ℤ) ∈
        (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase (-1) := by
      rw [Finset.mem_erase, mem_puncturedIcc]; omega
    have h3v := h.ncard_inter_pair_lower_bound hk hm1_lo (by decide)
    have hup := h.ncard_inter_pair_sum_le hk (hm4 ▸ by decide) hm1_lo (by decide) hkm1_mem
      fun j hj hjk ↦ by
        obtain ⟨hj1, hjI⟩ := Finset.mem_erase.mp hj
        have := mem_puncturedIcc.mp hjI; rw [mem_puncturedIcc]; omega
    rw [show (-1 : ℤ) - ((k - 1 : ℕ) : ℤ) = -(k : ℤ) by omega, hpsi0,
      psi_def, psi_def, psiPow_def] at hup
    rw [hm4, hch4] at h3v; rw [hm4] at hup; simp only [Nat.reduceSub, mul_zero, add_zero] at hup
    dsimp only [A, B, C]; linarith only [h3v, hup]
  have h2k_inj := h.injOn_zpow_two_k_of_odd_card hk hcard_odd
  by_cases hA4 : A.ncard = 4
  · have hAT : A = T := Set.eq_of_subset_of_ncard_le (fun _ hx ↦ hx.1) (by omega) h.finite_set
    have hBC : B ⊆ C := fun t ⟨ht, c, hc, htc⟩ ↦ ⟨ht, htc.symm ▸ (hAT.symm ▸ hc : c ∈ A).2⟩
    have := Set.ncard_le_ncard hBC (h.finite_set.subset fun _ hx ↦ hx.1); omega
  · have hB4 : B.ncard = 4 := by omega
    have hC0 : C.ncard = 0 := by omega
    have hBT : B = T := Set.eq_of_subset_of_ncard_le (fun _ hx ↦ hx.1) (by omega) h.finite_set
    have hnk_inj : Set.InjOn (fun x : G ↦ x ^ (-(k : ℤ))) T := fun x₁ hx₁ x₂ hx₂ heq ↦
      h.injOn_zpow hkI hx₁ hx₂ (inv_injective (by simpa only [zpow_neg] using heq))
    have himg_eq : (fun t : G ↦ t ^ (2 * (k : ℤ))) '' T = (fun x : G ↦ x ^ (-(k : ℤ))) '' T := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (h.finite_set.image _)
      · rintro _ ⟨t, ht, rfl⟩; obtain ⟨c, hc, htc⟩ := (hBT.symm ▸ ht : t ∈ B).2; exact ⟨c, hc, htc⟩
      · rw [h2k_inj.ncard_image, hnk_inj.ncard_image]
    obtain ⟨c, hcA⟩ := Set.nonempty_of_ncard_ne_zero
      (fun hA0 ↦ by linarith only [hsum_ineq, hB_le, hA0, Nat.zero_le C.ncard] : A.ncard ≠ 0)
    obtain ⟨t, ht, htc⟩ : c ^ (-(k : ℤ)) ∈ (fun t : G ↦ t ^ (2 * (k : ℤ))) '' T :=
      himg_eq.symm ▸ ⟨c, hcA.1, rfl⟩
    dsimp only at htc; have htC : t ∈ C := ⟨ht, by rw [htc]; exact hcA.2⟩
    rw [(Set.ncard_eq_zero (h.finite_set.subset fun _ (hx : _ ∈ C) ↦ hx.1)).mp hC0] at htC
    exact htC

private theorem five_psiOne_two_no_pow_pair (h : IsBallTilingSet k (k - 1) T) (hk : 3 ≤ k) :
    (∀ i ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ), i ≠ k →
      ∀ t ∈ T, t ^ (2 * (k : ℤ)) ∈ powerSet T (-(k : ℤ)) → t ^ (2 * (k : ℤ)) ∉ powerSet T i) ∧
    (∀ j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ), ∀ u ∈ ({1, 2, -1} : Finset ℤ),
      ∀ t ∈ T, t ^ (2 * (k : ℤ)) ∈ powerSet T (-(k : ℤ)) →
        t ^ (2 * (k : ℤ)) ∉ pairPowerSet T (-j) u) := by
  have hkI := mem_upperIcc_self (by omega : 2 ≤ k); refine ⟨?_, ?_⟩
  · rintro i hi hik t _ ⟨c, hc, htc⟩ ⟨d, hd, htd⟩; dsimp only at htc htd
    have heq_ck : c ^ (k : ℤ) = d ^ (-i) := mul_left_cancel (a := c ^ (-(k : ℤ)) * d ^ i) (by
      calc c ^ (-(k : ℤ)) * d ^ i * c ^ (k : ℤ) = d ^ i := by
            rw [mul_right_comm, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        _ = c ^ (-(k : ℤ)) := htd.trans htc.symm
        _ = c ^ (-(k : ℤ)) * d ^ i * d ^ (-i) := by
            rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one])
    have hi' := mem_puncturedIcc.mp hi
    exact Set.disjoint_left.mp (h.disjoint_powerSet hkI
      (mem_puncturedIcc.mpr (by omega)) (by omega)) ⟨c, hc, rfl⟩ ⟨d, hd, heq_ck.symm⟩
  · rintro j hj u hu t _ ⟨c, hc, htc⟩ ⟨a, ha, b, hb, hab, htab⟩; dsimp only at htc htab
    have hj' := mem_puncturedIcc.mp hj
    have hu' : u = 1 ∨ u = 2 ∨ u = -1 := by simpa using hu
    have hnuI : -u ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) := by
      rcases hu' with rfl | rfl | rfl <;> (rw [mem_puncturedIcc]; omega)
    by_cases hac : a = c
    · subst hac
      have ha_eq_b : a ^ ((k : ℤ) - j) = b ^ (-u) :=
        mul_left_cancel (a := a ^ (-(k : ℤ)) * b ^ u) (by
          calc a ^ (-(k : ℤ)) * b ^ u * a ^ ((k : ℤ) - j) = a ^ (-j) * b ^ u := by
                rw [mul_right_comm, ← zpow_add, show -(k : ℤ) + ((k : ℤ) - j) = -j by omega]
            _ = a ^ (-(k : ℤ)) := htab.trans htc.symm
            _ = a ^ (-(k : ℤ)) * b ^ u * b ^ (-u) := by
                rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one])
      exact hab (h.eq_of_zpow_eq_zpow (by omega) (by omega) hnuI ha hb ha_eq_b)
    · have hmul : b ^ (-u) = a ^ (-j) * c ^ (k : ℤ) :=
        mul_left_cancel (a := c ^ (-(k : ℤ)) * b ^ u) (by
          calc c ^ (-(k : ℤ)) * b ^ u * b ^ (-u) = c ^ (-(k : ℤ)) := by
                rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
            _ = a ^ (-j) * b ^ u := htc.trans htab.symm
            _ = (c ^ (-(k : ℤ)) * c ^ (k : ℤ)) * (a ^ (-j) * b ^ u) := by
                rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul]
            _ = c ^ (-(k : ℤ)) * b ^ u * (a ^ (-j) * c ^ (k : ℤ)) := by ac_rfl)
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hnuI
        (mem_puncturedIcc.mpr (by omega)) hkI) ⟨b, hb, rfl⟩ ⟨a, ha, c, hc, hac, hmul.symm⟩

private theorem five_psiOne_two_sum_inter_lt (h : IsBallTilingSet k (k - 1) T) (hk3 : 3 ≤ k)
    (hm5 : T.ncard = 5) (hp2 : psiOne T (2 * (k : ℤ)) = 2) :
    (pairPowerSet T (-(k : ℤ)) 1 ∩ diffOneUpperBlock T k).ncard +
      (pairPowerSet T (-(k : ℤ)) (-1) ∩ diffOneUpperBlock T k).ncard +
      (pairPowerSet T (-(k : ℤ)) 2 ∩ diffOneUpperBlock T k).ncard < 50 := by
  have := h.finite_group; have hk : 2 ≤ k := by omega
  have hkI := mem_upperIcc_self hk
  obtain ⟨hB_no_pow, hB_no_pair⟩ := five_psiOne_two_no_pow_pair h hk3
  have hpsi_le := h.psi_neg_k_add_psiOne_le hk; have hpow_le := h.psiPow_neg_k_add_psiOne_le hk
  have hpow_ge2 : 2 ≤ psiPow T (2 * (k : ℤ)) (-(k : ℤ)) := by
    have heq := eq10_diff_one_repaired h hk (by omega)
    rw [hm5, hp2, show Nat.choose 5 2 = 10 by decide] at heq
    have hp_a := hpsi_le; have hp_b := hpow_le; rw [hm5, hp2] at hp_a hp_b; omega
  let F₀ := {t ∈ T | t ^ (2 * (k : ℤ)) = 1}
  let B := {t ∈ T | t ^ (2 * (k : ℤ)) ∈ powerSet T (-(k : ℤ))}
  let R := T \ (F₀ ∪ B); let I := puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)
  let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
  let B_k := {t ∈ B | t ^ (2 * (k : ℤ)) ∈ powerSet T k}
  let R_pow := {t ∈ R | ∃ i ∈ I, t ^ (2 * (k : ℤ)) ∈ powerSet T i}; let R_pair := R \ R_pow
  have h1I : (1 : ℤ) ∈ I := mem_puncturedIcc.mpr (by omega)
  have h2I : (2 : ℤ) ∈ I := mem_puncturedIcc.mpr (by omega)
  have hm1I : (-1 : ℤ) ∈ I := mem_puncturedIcc.mpr (by omega)
  have hF0_card : F₀.ncard = 2 := (psiOne_def T (2 * (k : ℤ))).symm.trans hp2
  have hB_card : B.ncard = psiPow T (2 * (k : ℤ)) (-(k : ℤ)) := (psiPow_def _ _ _).symm
  have hF0B_disj : Disjoint F₀ B := Set.disjoint_left.mpr fun t ⟨_, h1⟩ ⟨_, c, hc, htc⟩ ↦ by
    dsimp only at htc; exact h.one_notMem_powerSet hkI ⟨c, hc, mul_left_cancel (a := c ^ (-(k : ℤ)))
      (by rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one, htc, h1])⟩
  have hBR_eq : B.ncard + R.ncard = 3 := by
    have hsub : F₀ ∪ B ⊆ T := Set.union_subset (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)
    have hsdiff := Set.ncard_sdiff hsub; have hle := Set.ncard_le_ncard hsub h.finite_set
    rw [Set.ncard_union_eq hF0B_disj (Set.toFinite _) (Set.toFinite _), hm5, hF0_card] at hsdiff hle
    dsimp only [R]; omega
  have hR_split : R_pow.ncard + R_pair.ncard = R.ncard := by
    have hsub : R_pow ⊆ R := fun _ hx ↦ hx.1
    have hsdiff := Set.ncard_sdiff hsub; have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    dsimp only [R_pair]; omega
  have hBk_le : B_k.ncard ≤ B.ncard :=
    Set.ncard_le_ncard (s := B_k) (t := B) (fun _ hx ↦ hx.1) (Set.toFinite _)
  have hBkRpow_card : (B_k ∪ R_pow).ncard = B_k.ncard + R_pow.ncard :=
    Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hxB hxR ↦ hxR.1.2 (Or.inr hxB.1))
      (Set.toFinite _) (Set.toFinite _)
  have hpow_map : ∀ (u : ℤ) (E : Finset ℤ) (U : Set G), u ∈ I →
      (∀ j ∈ E, u - j ∈ I ∧ u - j ≠ u) →
      (∀ i ∈ insert u (E.image (fun j ↦ u - j)),
        ∀ t ∈ T, t ^ (2 * (k : ℤ)) ∈ powerSet T i → t ∈ U) →
      psiPow T (2 * (k : ℤ)) u + ∑ j ∈ E, psiPow T (2 * (k : ℤ)) (u - j) ≤ U.ncard := by
    intro u E U hu hE hU; have hnot_u : u ∉ E.image (fun j ↦ u - j) := by
      simp only [Finset.mem_image, not_exists, not_and]; exact fun j hj h' ↦ (hE j hj).2 h'
    rw [(Finset.sum_image (fun _ _ _ _ h' ↦ by omega)).symm, ← Finset.sum_insert hnot_u]
    set J := insert u (E.image (fun j ↦ u - j))
    have hJ : ∀ i ∈ J, i ∈ I := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with hi_eq | hi'
      exacts [hi_eq ▸ hu, let ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hi'; hj_eq ▸ (hE j hj).1]
    have hle := Set.ncard_le_ncard
      (s := ⋃ i ∈ J, {t ∈ T | t ^ (2 * (k : ℤ)) ∈ powerSet T i}) (t := U)
      (by rintro t ht; simp only [Set.mem_iUnion, Set.mem_sep_iff] at ht
          obtain ⟨i, hiJ, htT, hti⟩ := ht; exact hU i hiJ t htT hti) (Set.toFinite U)
    rwa [ncard_biUnion_finset_eq J (fun i ↦ {t ∈ T | t ^ (2 * (k : ℤ)) ∈ powerSet T i})
      (fun i hi j hj hij ↦ Set.disjoint_left.mpr fun t ⟨_, hti⟩ ⟨_, htj⟩ ↦
        Set.disjoint_left.mp (h.disjoint_powerSet (hJ i hi) (hJ j hj) hij) hti htj)] at hle
  have hpair_R : ∀ u ∈ ({1, 2, -1} : Finset ℤ), psi T (2 * (k : ℤ)) (-u) u +
      ∑ j ∈ I_lo.erase u, (if -j = u then 2 else 1) * psi T (2 * (k : ℤ)) (-j) u ≤
      2 * R_pair.ncard := by
    intro u hu; have hu' : u = 1 ∨ u = 2 ∨ u = -1 := by simpa using hu
    have huI : u ∈ I := by rcases hu' with rfl | rfl | rfl <;> (rw [mem_puncturedIcc]; omega)
    have hdisj : (I_lo : Set ℤ).PairwiseDisjoint
        (fun j ↦ {t ∈ T | t ^ (2 * (k : ℤ)) ∈ pairPowerSet T (-j) u}) := by
      intro j₁ hj₁ j₂ hj₂ hj12; refine Set.disjoint_left.mpr fun t ⟨_, ht1⟩ ⟨_, ht2⟩ ↦ ?_
      have hj₁' := mem_puncturedIcc.mp hj₁; have hj₂' := mem_puncturedIcc.mp hj₂
      have hdisj_unord : ∀ a₁ b₁ a₂ b₂ : ℤ, a₁ ∈ I → b₁ ∈ I → a₂ ∈ I → b₂ ∈ I →
          ({a₁, b₁} : Set ℤ) ≠ {a₂, b₂} →
          Disjoint (pairPowerSet T a₁ b₁) (pairPowerSet T a₂ b₂) := by
        intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hne
        rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
        · exact h.disjoint_pairPowerSet ha₁ hb₁ h1 ha₂ hb₂ h2 fun heq ↦ hne (by
            have := congr_arg Prod.fst heq; have := congr_arg Prod.snd heq; subst_vars; rfl)
        · rw [pairPowerSet_comm (i := a₂)]; exact h.disjoint_pairPowerSet ha₁ hb₁ h1 hb₂ ha₂ h2
            fun heq ↦ hne (by have := congr_arg Prod.fst heq; have := congr_arg Prod.snd heq
                              subst_vars; exact Set.pair_comm _ _)
        · rw [pairPowerSet_comm (i := a₁)]; exact h.disjoint_pairPowerSet hb₁ ha₁ h1 ha₂ hb₂ h2
            fun heq ↦ hne (by have := congr_arg Prod.fst heq; have := congr_arg Prod.snd heq
                              subst_vars; exact Set.pair_comm _ _)
        · rw [pairPowerSet_comm (i := a₁), pairPowerSet_comm (i := a₂)]
          exact h.disjoint_pairPowerSet hb₁ ha₁ h1 hb₂ ha₂ h2 fun heq ↦ hne (by
            have := congr_arg Prod.fst heq; have := congr_arg Prod.snd heq; subst_vars; rfl)
      exact Set.disjoint_left.mp (hdisj_unord (-j₁) u (-j₂) u
        (mem_puncturedIcc.mpr (by omega)) huI (mem_puncturedIcc.mpr (by omega)) huI
        (fun hset ↦ hj12 (by
          have hm1 : -j₁ ∈ ({-j₂, u} : Set ℤ) := hset ▸ Set.mem_insert (-j₁) {u}
          have hm2 : -j₂ ∈ ({-j₁, u} : Set ℤ) := hset.symm ▸ Set.mem_insert (-j₂) {u}
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2; omega))) ht1 ht2
    have hsub : (⋃ j ∈ I_lo, {t ∈ T | t ^ (2 * (k : ℤ)) ∈ pairPowerSet T (-j) u}) ⊆ R_pair := by
      rintro t ht; simp only [Set.mem_iUnion, Set.mem_sep_iff] at ht
      obtain ⟨j, hjI, htT, htj⟩ := ht; have hj' := mem_puncturedIcc.mp hjI
      have hnjI : -j ∈ I := mem_puncturedIcc.mpr (by omega)
      refine ⟨⟨htT, fun hmem ↦ ?_⟩, fun ⟨_, i, hiI, hti⟩ ↦
        Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hiI hnjI huI) hti htj⟩
      rcases hmem with ⟨_, h1⟩ | hB
      exacts [h.one_notMem_pairPowerSet hnjI huI (h1 ▸ htj), hB_no_pair j hjI u hu t hB.1 hB.2 htj]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [ncard_biUnion_finset_eq I_lo _ hdisj] at hle
    have hu_lo : u ∈ I_lo := by rcases hu' with rfl | rfl | rfl <;> (rw [mem_puncturedIcc]; omega)
    rw [← Finset.add_sum_erase _ _ hu_lo] at hle; simp only [← psi_def] at hle
    have h2le : ∑ j ∈ I_lo.erase u, (if -j = u then 2 else 1) * psi T (2 * (k : ℤ)) (-j) u ≤
        2 * ∑ j ∈ I_lo.erase u, psi T (2 * (k : ℤ)) (-j) u := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs <;> omega
    linarith only [hle, h2le]
  have hb_m1 := h.ncard_pairPowerSet_neg_k_inter_upperBlock_le hk (neg_one_mem_lowerIcc hk)
  have hb_p1 := h.ncard_pairPowerSet_neg_k_inter_upperBlock_le hk (one_mem_lowerIcc hk)
  have hb_p2 := h.ncard_pairPowerSet_neg_k_inter_upperBlock_le hk
    (mem_puncturedIcc.mpr (by omega) : (2 : ℤ) ∈ _)
  have hkm1_mem : ((k - 1 : ℕ) : ℤ) ∈ I_lo.erase (-1) := by
    rw [Finset.mem_erase, mem_puncturedIcc]; omega
  have hneg_mem : (-((k - 1 : ℕ) : ℤ)) ∈ I_lo.erase 2 := by
    rw [Finset.mem_erase, mem_puncturedIcc]; omega
  rw [← Finset.add_sum_erase _ _ hkm1_mem] at hb_m1
  rw [← Finset.add_sum_erase _ _ hneg_mem] at hb_p2
  simp only [Finset.sum_add_distrib] at hb_m1 hb_p1 hb_p2
  have hz_sum : ∀ E : Finset ℤ, ∀ u : ℤ, (∀ j ∈ E, u - j ∈ I) →
      ∑ j ∈ E, 2 * psi T (u - j) k k = 0 := fun E u hE ↦
    Finset.sum_eq_zero fun j hj ↦ by
      rw [h.psi_eq_zero_of_mem_puncturedIcc (hE j hj) hkI hkI, mul_zero]
  rw [hz_sum _ (-1) fun j hj ↦ by
      obtain ⟨_, hj_rest⟩ := Finset.mem_erase.mp hj; obtain ⟨_, hjI⟩ := Finset.mem_erase.mp hj_rest
      have := mem_puncturedIcc.mp hjI; rw [mem_puncturedIcc]; omega] at hb_m1
  rw [hz_sum _ 2 fun j hj ↦ by
      obtain ⟨_, hj_rest⟩ := Finset.mem_erase.mp hj; obtain ⟨_, hjI⟩ := Finset.mem_erase.mp hj_rest
      have := mem_puncturedIcc.mp hjI; rw [mem_puncturedIcc]; omega] at hb_p2
  rw [hz_sum _ 1 fun j hj ↦ by
      obtain ⟨_, hjI⟩ := Finset.mem_erase.mp hj
      have := mem_puncturedIcc.mp hjI; rw [mem_puncturedIcc]; omega] at hb_p1
  have h_in_BkRpow : ∀ i ∈ I, ∀ t ∈ T, t ^ (2 * (k : ℤ)) ∈ powerSet T i → t ∈ B_k ∪ R_pow :=
    fun i hi t htT hti ↦ by
      by_cases htB : t ∈ B
      · by_cases hik : i = k
        · exact Or.inl ⟨htB, hik ▸ hti⟩
        · exact absurd hti (hB_no_pow i hi hik t htB.1 htB.2)
      · exact Or.inr ⟨⟨htT, fun hmem ↦ by
          rcases hmem with ⟨_, h1⟩ | hB'
          exacts [h.one_notMem_powerSet hi (h1 ▸ hti), htB hB']⟩, i, hi, hti⟩
  have hp_m1_all := hpow_map (-1) ((I_lo.erase (-1)).erase ((k - 1 : ℕ) : ℤ)) R_pow hm1I
    (fun j hj ↦ by
      obtain ⟨hj_km1, hj_rest⟩ := Finset.mem_erase.mp hj
      obtain ⟨hj_m1, hjI⟩ := Finset.mem_erase.mp hj_rest
      have := mem_puncturedIcc.mp hjI; exact ⟨mem_puncturedIcc.mpr (by omega), by omega⟩)
    (fun i hi t htT hti ↦ by
      have hi_prop : i ∈ I ∧ i ≠ k := by
        rcases Finset.mem_insert.mp hi with hi_eq | hi'
        · exact ⟨hi_eq ▸ hm1I, by omega⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
          obtain ⟨hj_km1, hj_rest⟩ := Finset.mem_erase.mp hj
          obtain ⟨_, hjI⟩ := Finset.mem_erase.mp hj_rest
          have := mem_puncturedIcc.mp hjI; exact ⟨mem_puncturedIcc.mpr (by omega), by omega⟩
      exact ⟨⟨htT, fun hmem ↦ by
        rcases hmem with ⟨_, h1⟩ | hB'
        exacts [h.one_notMem_powerSet hi_prop.1 (h1 ▸ hti),
          hB_no_pow i hi_prop.1 hi_prop.2 t hB'.1 hB'.2 hti]⟩, i, hi_prop.1, hti⟩)
  have hp_p2_all := hpow_map 2 ((I_lo.erase 2).erase (-((k - 1 : ℕ) : ℤ))) (B_k ∪ R_pow)
    h2I (fun j hj ↦ by
      obtain ⟨_, hj_rest⟩ := Finset.mem_erase.mp hj
      obtain ⟨hj_2, hjI⟩ := Finset.mem_erase.mp hj_rest
      have := mem_puncturedIcc.mp hjI; exact ⟨mem_puncturedIcc.mpr (by omega), by omega⟩)
    (fun i hi t htT hti ↦ h_in_BkRpow i (by
      rcases Finset.mem_insert.mp hi with hi_eq | hi'
      · exact hi_eq ▸ h2I
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
        obtain ⟨_, hj_rest⟩ := Finset.mem_erase.mp hj
        obtain ⟨_, hjI⟩ := Finset.mem_erase.mp hj_rest
        have := mem_puncturedIcc.mp hjI; exact mem_puncturedIcc.mpr (by omega)) t htT hti)
  have hp_p1_all := hpow_map 1 (I_lo.erase 1) (B_k ∪ R_pow) h1I (fun j hj ↦ by
      obtain ⟨_, hjI⟩ := Finset.mem_erase.mp hj
      have := mem_puncturedIcc.mp hjI; exact ⟨mem_puncturedIcc.mpr (by omega), by omega⟩)
    (fun i hi t htT hti ↦ h_in_BkRpow i (by
      rcases Finset.mem_insert.mp hi with hi_eq | hi'
      · exact hi_eq ▸ h1I
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'; obtain ⟨_, hjI⟩ := Finset.mem_erase.mp hj
        have := mem_puncturedIcc.mp hjI; exact mem_puncturedIcc.mpr (by omega)) t htT hti)
  have hp1_pair := hpair_R 1 (by decide); have hm1_pair := hpair_R (-1) (by decide)
  have hp2_pair := hpair_R 2 (by decide)
  have hp_last1 : psi T (-1 - ((k - 1 : ℕ) : ℤ)) k k ≤ 3 := by
    rw [show (-1 : ℤ) - ((k - 1 : ℕ) : ℤ) = -(k : ℤ) by omega]
    have := hpsi_le; rw [hm5, hp2] at this; omega
  have hp_last2 : psiPow T (2 * (k : ℤ)) (-1 - ((k - 1 : ℕ) : ℤ)) = B.ncard := by
    rw [show (-1 : ℤ) - ((k - 1 : ℕ) : ℤ) = -(k : ℤ) by omega, hB_card]
  have hp_last3 : psi T ((2 : ℤ) - -((k - 1 : ℕ) : ℤ)) k k ≤ 3 := by
    have hd_fk : Disjoint {t ∈ T | t ^ ((2 : ℤ) - -((k - 1 : ℕ) : ℤ)) ∈ pairPowerSet T k k}
        F₀ := Set.disjoint_left.mpr fun t ⟨ht, hmem⟩ ⟨_, ht2k⟩ ↦ by
      have heq_neg : t ^ ((2 : ℤ) - -((k - 1 : ℕ) : ℤ)) = t ^ (-((k - 1 : ℕ) : ℤ)) :=
        mul_left_cancel (a := t ^ (((k - 1 : ℕ) : ℤ))) (by
          rw [← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero,
            show ((k - 1 : ℕ) : ℤ) + ((2 : ℤ) - -((k - 1 : ℕ) : ℤ)) = 2 * (k : ℤ) by omega, ht2k])
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet
        (mem_puncturedIcc.mpr (by omega)) hkI hkI) ⟨t, ht, heq_neg.symm⟩ hmem
    have hle := Set.ncard_le_ncard
      (Set.union_subset (s := {t ∈ T | t ^ ((2 : ℤ) - -((k - 1 : ℕ) : ℤ)) ∈ pairPowerSet T k k})
        (t := F₀) (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)) h.finite_set
    rw [Set.ncard_union_eq hd_fk (Set.toFinite _) (Set.toFinite _),
      ← psi_def, hm5, hF0_card] at hle; omega
  have hp_last4 : psiPow T (2 * (k : ℤ)) ((2 : ℤ) - -((k - 1 : ℕ) : ℤ)) + B_k.ncard ≤ 3 := by
    let S_last := {t ∈ T | t ^ (2 * (k : ℤ)) ∈ powerSet T ((2 : ℤ) - -((k - 1 : ℕ) : ℤ))}
    have hd_s_f0 : Disjoint S_last F₀ := Set.disjoint_left.mpr fun t ⟨_, hmem⟩ ⟨_, ht2k⟩ ↦
      h.one_notMem_powerSet_of_mem_puncturedIcc_sum (mem_puncturedIcc.mpr (by omega)) (ht2k ▸ hmem)
    have hd_sb_f0 : Disjoint (S_last ∪ B_k) F₀ := Set.disjoint_union_left.mpr ⟨hd_s_f0,
      Set.disjoint_left.mpr fun t hxBk hxF0 ↦ Set.disjoint_left.mp hF0B_disj hxF0 hxBk.1⟩
    have hd_s_bk : Disjoint S_last B_k :=
      Set.disjoint_left.mpr fun t ⟨_, e, he, hte⟩ ⟨_, d, hd, htd⟩ ↦ by
        dsimp only at hte htd
        have hed_eq : e ^ ((2 : ℤ) - -((k - 1 : ℕ) : ℤ)) = d ^ (k : ℤ) := hte.trans htd.symm
        have hed : e = d := h.eq_of_zpow_eq_zpow (by omega) (by omega) hkI he hd hed_eq
        subst hed; exact h.one_notMem_powerSet h1I ⟨e, he, mul_left_cancel (a := e ^ (k : ℤ)) (by
          rw [← zpow_add, mul_one, show (k : ℤ) + 1 = (2 : ℤ) - -((k - 1 : ℕ) : ℤ) by omega,
            hed_eq])⟩
    have hsub3 : S_last ∪ B_k ∪ F₀ ⊆ T := Set.union_subset
      (Set.union_subset (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1.1)) (fun _ hx ↦ hx.1)
    have hle := Set.ncard_le_ncard hsub3 h.finite_set
    rw [Set.ncard_union_eq hd_sb_f0 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd_s_bk (Set.toFinite _) (Set.toFinite _), hm5, hF0_card] at hle
    dsimp only [S_last] at hle; rw [← psiPow_def] at hle; omega
  have hp_m1_split := Finset.add_sum_erase (I_lo.erase (-1))
    (fun j ↦ (if -j = -1 then 2 else 1) * psi T (2 * (k : ℤ)) (-j) (-1)) hkm1_mem
  have hp_p2_split := Finset.add_sum_erase (I_lo.erase 2)
    (fun j ↦ (if -j = 2 then 2 else 1) * psi T (2 * (k : ℤ)) (-j) 2) hneg_mem
  rw [hm5, hp2] at hb_m1 hb_p1 hb_p2; rw [hBkRpow_card] at hp_p1_all hp_p2_all
  simp only [add_zero, Nat.reduceSub, Nat.reduceMul] at hb_m1 hb_p1 hb_p2
  linarith only [hb_m1, hb_p1, hb_p2, hp_m1_all, hp_p2_all, hp_p1_all,
    hp1_pair, hm1_pair, hp2_pair, hp_last1, hp_last2, hp_last3, hp_last4,
    hp_m1_split, hp_p2_split, hBR_eq, hR_split, hBk_le, hB_card, hpow_ge2,
    Nat.zero_le R_pow.ncard]

private theorem not_isBallTilingSet_five_of_psiOne_eq_two (h : IsBallTilingSet k (k - 1) T)
    (hk3 : 3 ≤ k) (hm5 : T.ncard = 5) (hp2 : psiOne T (2 * (k : ℤ)) = 2) : False := by
  have := h.finite_group; have hk : 2 ≤ k := by omega
  have hlt50 := five_psiOne_two_sum_inter_lt h hk3 hm5 hp2
  obtain ⟨hd12, _, _⟩ := h.disjoint_neg_k_one_lowerBlock hk
  obtain ⟨hd31, hd32, _⟩ := h.disjoint_neg_k_two_lowerBlock hk3
  obtain ⟨hc1, hc2, hc3⟩ := h.ncard_pairPowerSet_neg_k_one hk
  let W := pairPowerSet T (-(k : ℤ)) 1 ∪ pairPowerSet T (-(k : ℤ)) (-1) ∪
    pairPowerSet T (-(k : ℤ)) 2
  have hW_card : W.ncard = 60 := by
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hd31.symm, hd32.symm⟩)
      (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _), hc1, hc2, hc3 hk3, hm5]; decide
  have hU_card : (diffOneUpperBlock T k).ncard + 10 = Nat.card G := by
    have hc := h.card_group; have hU := h.ncard_diffOneUpperBlock hk
    rw [hm5, show Nat.choose 5 2 = 10 by decide] at hc hU
    have hk_ge5 : 5 ≤ k + (k - 1) := by omega
    have hcard_ge : 50 ≤ Nat.card G := by nlinarith only [hc, hk_ge5]
    omega
  have huniv_le : (W ∪ diffOneUpperBlock T k).ncard ≤ Nat.card G :=
    Set.ncard_univ (α := G) ▸ Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hwu := Set.ncard_union_add_ncard_inter W (diffOneUpperBlock T k)
    (Set.toFinite _) (Set.toFinite _)
  have hinter_le : (W ∩ diffOneUpperBlock T k).ncard ≤
      (pairPowerSet T (-(k : ℤ)) 1 ∩ diffOneUpperBlock T k).ncard +
      (pairPowerSet T (-(k : ℤ)) (-1) ∩ diffOneUpperBlock T k).ncard +
      (pairPowerSet T (-(k : ℤ)) 2 ∩ diffOneUpperBlock T k).ncard := by
    dsimp only [W]; rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  linarith only [hlt50, hW_card, hU_card, huniv_le, hwu, hinter_le]

private theorem not_isBallTilingSet_of_four_le (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    (hm : 4 ≤ T.ncard) : False := by
  by_cases hm4 : T.ncard = 4
  · exact not_isBallTilingSet_four h hk hm4
  · obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two T.ncard
    have heq10 := eq10_diff_one_repaired h hk (by omega)
    have hpsi_le := h.psi_neg_k_add_psiOne_le hk; have hpow_le := h.psiPow_neg_k_add_psiOne_le hk
    obtain ⟨hpsiOne3, hpsiOne2⟩ := h.psiOne_two_k_le_three hk
    have hquad : 3 * T.ncard * (T.ncard - 1) ≤
        10 * T.ncard + (4 * T.ncard - 14) * psiOne T (2 * (k : ℤ)) := by
      have h1 : 3 * (T.ncard * (T.ncard - 1)) ≤
          2 * ((2 + 2 * psiOne T (2 * (k : ℤ))) * T.ncard - 4 * psiOne T (2 * (k : ℤ)) +
            2 * psi T (-(k : ℤ)) k k + psiPow T (2 * (k : ℤ)) (-(k : ℤ))) := by
        have h' := Nat.mul_le_mul_left 2 heq10; rw [hv2] at h'; linarith only [h', hv1]
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hm; set p := psiOne T (2 * (k : ℤ))
      have hsub_eq :
          2 * ((2 + 2 * p) * T.ncard - 4 * p) = 4 * T.ncard + (4 * T.ncard - 8) * p := by
        rw [hm_eq, show 4 * (4 + m) - 8 = 8 + 4 * m by omega,
          show (2 + 2 * p) * (4 + m) = 4 * p + (8 + 2 * m + 4 * p + 2 * p * m) by ring,
          Nat.add_sub_cancel_left]; ring
      have h4m : 4 * T.ncard - 8 = (4 * T.ncard - 14) + 6 := by omega
      rw [mul_add, mul_add, hsub_eq, h4m, add_mul] at h1
      nlinarith only [h1, hpsi_le, hpow_le, hm]
    by_cases hm5 : T.ncard = 5
    · by_cases h4 : ¬ 4 ∣ Nat.card G
      · have hpsi1 := h.psiOne_le_one_of_not_four_dvd hk h4; rw [hm5] at hquad
        nlinarith only [hquad, hpsi1]
      · push Not at h4; have hk3 : 3 ≤ k := by
          by_contra hklt; have hk2 : k = 2 := by omega
          rw [h.card_group, hm5, hk2] at h4; revert h4; decide
        have hp_le2 := hpsiOne2 hk3
        by_cases hp1 : psiOne T (2 * (k : ℤ)) ≤ 1
        · rw [hm5] at hquad; nlinarith only [hquad, hp1]
        · exact not_isBallTilingSet_five_of_psiOne_eq_two h hk3 hm5 (by omega)
    · by_cases hm6 : T.ncard = 6
      · have hnot4 : ¬ 4 ∣ Nat.card G := by
          intro h4'; have hz : ((Nat.card G : ℕ) : ZMod 4) = 0 :=
            (ZMod.natCast_eq_zero_iff (Nat.card G) 4).mpr h4'
          rw [h.card_group, hm6, show Nat.choose 6 2 = 15 by decide] at hz; push_cast at hz
          have hk1 : ((k - 1 : ℕ) : ZMod 4) = (k : ZMod 4) - 1 := by cases k <;> simp at hk ⊢
          rw [hk1] at hz
          exact (by decide : ∀ x : ZMod 4, 1 + 6 * (x + (x - 1)) + 15 * (x + (x - 1)) ^ 2 ≠ 0)
            (k : ZMod 4) hz
        have hpsi1 := h.psiOne_le_one_of_not_four_dvd hk hnot4
        rw [hm6] at hquad; nlinarith only [hquad, hpsi1]
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le (show 7 ≤ T.ncard by omega)
        rw [hm_eq, show 7 + m - 1 = 6 + m by omega, show 4 * (7 + m) - 14 = 14 + 4 * m by omega]
          at hquad; nlinarith only [hquad, hpsiOne3]

/-! ### 3. Eliminating `|T| = 3, k = 2` via `ZMod 37` -/

private def fin37Exps : List (Fin 37) := [36, 1, 2]

private def fin37BallList (a b : Fin 37) : List (Fin 37) :=
  0 :: ((fin37Exps.flatMap fun i ↦ [1, a, b].map fun x ↦ i * x) ++
    (fin37Exps.flatMap fun i ↦ fin37Exps.flatMap fun j ↦
      [(1, a), (1, b), (a, b)].map fun p ↦ i * p.1 + j * p.2))

private theorem fin37BallList_length (a b : Fin 37) : (fin37BallList a b).length = 37 := by rfl

private theorem nodup_of_length_le_toFinset_card {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.length ≤ l.toFinset.card → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    by_cases hx : x ∈ xs
    · have heq : (x :: xs).toFinset = xs.toFinset := by ext y; simp [hx]
      have hle := (heq ▸ h).trans (List.toFinset_card_le xs); simp at hle
    · rw [List.toFinset_cons, Finset.card_insert_of_notMem (List.mem_toFinset.not.mpr hx),
        List.length_cons] at h
      exact List.nodup_cons.mpr ⟨hx, nodup_of_length_le_toFinset_card xs (by omega)⟩

private theorem fin37_no_tiling_lt :
    ∀ a ∈ (List.finRange 37).filter (fun x : Fin 37 ↦ x ≠ 1),
    ∀ b ∈ (List.finRange 37).filter (fun x : Fin 37 ↦ x ≠ 1 ∧ a < x),
      ¬ (fin37BallList a b).Nodup := by decide

private theorem not_isBallTilingSet_three_two (h : IsBallTilingSet 2 1 T) (hm : T.ncard = 3) :
    False := by
  classical
  have := h.finite_group; let fG : Fintype G := Fintype.ofFinite G
  have hcardG : Fintype.card G = 37 := by rw [← Nat.card_eq_fintype_card, h.card_group, hm]; decide
  obtain ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, hg12, hg13, hg23, hT_eq⟩ :=
    exists_three_elems_of_ncard_eq_three h.finite_set hm
  have hg₁_ne1 : g₁ ≠ 1 := fun h1 ↦ h.one_notMem (by omega : 0 < 2 + 1) (h1 ▸ hg₁)
  have hord : orderOf g₁ = 37 := ((Nat.dvd_prime (by decide : Nat.Prime 37)).mp
    (hcardG ▸ orderOf_dvd_card (x := g₁))).resolve_left
    (fun h1 ↦ hg₁_ne1 (orderOf_eq_one_iff.mp h1))
  have hg₁_pow37 : g₁ ^ (37 : ℕ) = 1 := hord ▸ pow_orderOf_eq_one g₁
  let e : Fin 37 → G := fun x ↦ g₁ ^ x.val; have he0 : e 0 = 1 := by simp [e]
  have he1 : e 1 = g₁ := by simp [e]
  have he_add : ∀ x y : Fin 37, e (x + y) = e x * e y := fun x y ↦ by
    dsimp [e]; rw [Fin.val_add, ← pow_add]
    conv_rhs =>
      rw [← Nat.div_add_mod (x.val + y.val) 37, pow_add, pow_mul, hg₁_pow37, one_pow, one_mul]
  have he_neg : ∀ x : Fin 37, e (-x) = (e x)⁻¹ := fun x ↦
    eq_inv_of_mul_eq_one_left (by rw [← he_add, neg_add_cancel, he0])
  have he_mul_exp : ∀ (i x : Fin 37), i ∈ fin37Exps →
        e (i * x) = (e x) ^ (if i = 36 then (-1 : ℤ) else if i = 1 then 1 else 2) := fun i x hi ↦ by
    simp only [fin37Exps, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · have h36 : (36 : Fin 37) = -1 := by decide
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), h36, neg_one_mul, he_neg, zpow_neg_one]
    · rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
        one_mul, zpow_one]
    · rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
        show (2 : Fin 37) = 1 + 1 by decide, add_mul, one_mul, he_add]
      exact (zpow_two (e x)).symm
  have he_inj : Function.Injective e := by
    have h1 : ∀ u v : Fin 37, u.val ≤ v.val → g₁ ^ u.val = g₁ ^ v.val → u = v :=
      fun u v huv heq ↦ by
        have hdiff : g₁ ^ (v.val - u.val) = 1 :=
          mul_left_cancel (by rw [← pow_add, Nat.add_sub_of_le huv, mul_one, heq])
        have hdvd : 37 ∣ v.val - u.val := by
          convert orderOf_dvd_of_pow_eq_one hdiff; exact hord.symm
        exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)
    intro x y hxy; rcases le_total x.val y.val with hle | hge
    exacts [h1 x y hle hxy, (h1 y x hge hxy.symm).symm]
  have he_surj : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by rw [Fintype.card_fin, hcardG]⟩).2
  obtain ⟨a₀, ha₀⟩ := he_surj g₂; obtain ⟨b₀, hb₀⟩ := he_surj g₃
  have ha₀1 : a₀ ≠ 1 := fun h1 ↦ hg12 (by rw [← ha₀, h1, he1])
  have hb₀1 : b₀ ≠ 1 := fun h1 ↦ hg13 (by rw [← hb₀, h1, he1])
  have hab₀ : a₀ ≠ b₀ := fun h1 ↦ hg23 (by rw [← ha₀, ← hb₀, h1])
  let a := min a₀ b₀; let b := max a₀ b₀; have hab_lt : a < b := min_lt_max.mpr hab₀
  have ha1 : a ≠ 1 := by dsimp [a]; rw [min_def]; split_ifs <;> assumption
  have hb1 : b ≠ 1 := by dsimp [b]; rw [max_def]; split_ifs <;> assumption
  have hT_ab : T = {e 1, e a, e b} := by
    rw [hT_eq, ← he1, ← ha₀, ← hb₀]; dsimp [a, b]; rcases le_total a₀ b₀ with hle | hge
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hge, max_eq_left hge, Set.pair_comm (e a₀) (e b₀)]
  let L_G := (fin37BallList a b).map e
  have hcov : ∀ y : G, y ∈ L_G := fun y ↦ by
    have hexp_mem : ∀ i ∈ puncturedIcc (-((1 : ℕ) : ℤ)) (2 : ℤ),
        ∃ c ∈ fin37Exps, (if c = 36 then (-1 : ℤ) else if c = 1 then 1 else 2) = i := fun i hi ↦ by
      rw [mem_puncturedIcc] at hi
      rcases (show i = -1 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        [exact ⟨36, by decide, rfl⟩; exact ⟨1, by decide, rfl⟩; exact ⟨2, by decide, rfl⟩]
    have hT_mem : ∀ x ∈ T, x = e 1 ∨ x = e a ∨ x = e b := fun x hx ↦ by
      rw [hT_ab] at hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; exact hx
    simp only [L_G, fin37BallList, List.map_cons, List.map_append, List.map_flatMap,
      List.map_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_flatMap]
    rcases h.mem_partition y with
      rfl | ⟨i, hi, x, hx, rfl⟩ | ⟨i, hi, j, hj, _, x, hx, z, hz, hxz, rfl⟩
    · exact Or.inl he0.symm
    · obtain ⟨ci, hci, rfl⟩ := hexp_mem i hi; rcases hT_mem x hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨ci, hci, Or.inl (he_mul_exp ci 1 hci).symm⟩)
      · exact Or.inr (Or.inl ⟨ci, hci, Or.inr (Or.inl (he_mul_exp ci a hci).symm)⟩)
      · exact Or.inr (Or.inl ⟨ci, hci, Or.inr (Or.inr (he_mul_exp ci b hci).symm)⟩)
    · obtain ⟨ci, hci, rfl⟩ := hexp_mem i hi; obtain ⟨cj, hcj, rfl⟩ := hexp_mem j hj
      rcases hT_mem x hx with rfl | rfl | rfl <;> rcases hT_mem z hz with rfl | rfl | rfl <;>
        try exact absurd rfl hxz
      · exact Or.inr (Or.inr
          ⟨ci, hci, cj, hcj, Or.inl (by rw [he_add, he_mul_exp ci 1 hci, he_mul_exp cj a hcj])⟩)
      · exact Or.inr (Or.inr ⟨ci, hci, cj, hcj,
          Or.inr (Or.inl (by rw [he_add, he_mul_exp ci 1 hci, he_mul_exp cj b hcj]))⟩)
      · exact Or.inr (Or.inr ⟨cj, hcj, ci, hci,
          Or.inl (by rw [he_add, he_mul_exp cj 1 hcj, he_mul_exp ci a hci, mul_comm (e a ^ _)])⟩)
      · exact Or.inr (Or.inr ⟨ci, hci, cj, hcj,
          Or.inr (Or.inr (by rw [he_add, he_mul_exp ci a hci, he_mul_exp cj b hcj]))⟩)
      · exact Or.inr (Or.inr ⟨cj, hcj, ci, hci, Or.inr
          (Or.inl (by rw [he_add, he_mul_exp cj 1 hcj, he_mul_exp ci b hci, mul_comm (e b ^ _)]))⟩)
      · exact Or.inr (Or.inr ⟨cj, hcj, ci, hci, Or.inr
          (Or.inr (by rw [he_add, he_mul_exp cj a hcj, he_mul_exp ci b hci, mul_comm (e b ^ _)]))⟩)
  have hnodup_G : L_G.Nodup := by
    have hsub : (Finset.univ : Finset G) ⊆ L_G.toFinset := fun y _ ↦ List.mem_toFinset.mpr (hcov y)
    have hcard_le := Finset.card_le_card hsub; rw [Finset.card_univ, hcardG] at hcard_le
    exact nodup_of_length_le_toFinset_card L_G (by simpa [L_G, fin37BallList_length] using hcard_le)
  exact fin37_no_tiling_lt a (List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ha1⟩)
    b (List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true ⟨hb1, hab_lt⟩⟩)
    (hnodup_G.of_map e)

/-! ### 4. Eliminating `|T| = 3, k ≥ 3` -/

private theorem not_five_dvd_card_three_formula (k : ℕ) : ¬ 5 ∣ 12 * k ^ 2 - 6 * k + 1 := by
  intro h5; have hsub : 6 * k ≤ 12 * k ^ 2 := by rcases k with _ | k <;> [simp; nlinarith]
  have hz : (5 : ℤ) ∣ 12 * (k : ℤ) ^ 2 - 6 * (k : ℤ) + 1 := by
    have h5' := Int.ofNat_dvd.mpr h5; zify [hsub] at h5'; exact h5'
  have h0 : ((12 * (k : ℤ) ^ 2 - 6 * (k : ℤ) + 1 : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hz
  push_cast at h0; exact (by decide : ∀ x : ZMod 5, 12 * x ^ 2 - 6 * x + 1 ≠ 0) (k : ZMod 5) h0

private theorem three_cycle_orderOf_dvd (h : IsBallTilingSet k (k - 1) T) (hk : 3 ≤ k)
    (hm : T.ncard = 3) {a b c : G}
    (hab_eq : a ^ (2 * (k : ℤ)) = b ^ ((k : ℤ) + 1))
    (hbc_eq : b ^ (2 * (k : ℤ)) = c ^ ((k : ℤ) + 1))
    (hca_eq : c ^ (2 * (k : ℤ)) = a ^ ((k : ℤ) + 1)) :
    orderOf a ∣ 16 * k + 5 ∧ orderOf a ∣ 7 * 37 := by
  have := h.finite_group; have hM_le : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by nlinarith [sq_nonneg k]
  have hcard_eq : Nat.card G = 12 * k ^ 2 - 6 * k + 1 := by
    have hc := h.card_group; rw [hm, show Nat.choose 3 2 = 3 by decide] at hc
    zify [show 1 ≤ k by omega, show 6 * k ≤ 12 * k ^ 2 by nlinarith] at hc ⊢; linarith only [hc]
  let M : ℕ := 8 * k ^ 3 - (k + 1) ^ 3
  have hpowM : a ^ M = 1 := by
    have h1 : a ^ (8 * (k : ℤ) ^ 3) = a ^ (((k : ℤ) + 1) ^ 3) := by
      calc a ^ (8 * (k : ℤ) ^ 3) = ((a ^ (2 * (k : ℤ))) ^ (2 * (k : ℤ))) ^ (2 * (k : ℤ)) := by
            rw [← zpow_mul, ← zpow_mul]; congr 1; ring
        _ = ((b ^ (2 * (k : ℤ))) ^ ((k : ℤ) + 1)) ^ (2 * (k : ℤ)) := by
            rw [hab_eq]; congr 1; rw [← zpow_mul, ← zpow_mul]; congr 1; ring
        _ = ((c ^ (2 * (k : ℤ))) ^ ((k : ℤ) + 1)) ^ ((k : ℤ) + 1) := by
            rw [hbc_eq, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]; congr 1; ring
        _ = a ^ (((k : ℤ) + 1) ^ 3) := by rw [hca_eq, ← zpow_mul, ← zpow_mul]; congr 1; ring
    exact_mod_cast (mul_left_cancel (by
      rw [← zpow_add, show ((k : ℤ) + 1) ^ 3 + (M : ℤ) = 8 * (k : ℤ) ^ 3 by
        dsimp [M]; zify [hM_le]; ring, mul_one, h1.symm]) : a ^ (M : ℤ) = 1)
  have hlin1 : 24 * M + 5 * (16 * k + 5) = (14 * k + 1) * Nat.card G := by
    rw [hcard_eq]; dsimp [M]; zify [hM_le, show 6 * k ≤ 12 * k ^ 2 by nlinarith]; ring
  have hlin2 : (16 * k + 5) * (48 * k - 39) + 259 = 64 * Nat.card G := by
    rw [hcard_eq]; zify [show 39 ≤ 48 * k by omega, show 6 * k ≤ 12 * k ^ 2 by nlinarith]; ring
  have hdM := orderOf_dvd_of_pow_eq_one hpowM; have hdN := orderOf_dvd_natCard a
  have hd_5 : orderOf a ∣ 5 * (16 * k + 5) := (Nat.dvd_add_right
    (dvd_mul_of_dvd_right hdM 24)).mp (hlin1 ▸ dvd_mul_of_dvd_right hdN (14 * k + 1))
  have hd_16 : orderOf a ∣ 16 * k + 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr fun h5 ↦
    not_five_dvd_card_three_formula k (hcard_eq ▸ h5.trans hdN)).symm.dvd_of_dvd_mul_left hd_5
  exact ⟨hd_16, (Nat.dvd_add_right (dvd_mul_of_dvd_left hd_16 (48 * k - 39))).mp
    (hlin2.symm ▸ dvd_mul_of_dvd_right hdN 64)⟩

private theorem psiPow_two_k_succ_le_two_of_three (h : IsBallTilingSet k (k - 1) T) (hk : 3 ≤ k)
    (hm : T.ncard = 3) (hcard_odd : Nat.card G % 2 = 1) :
    psiPow T (2 * (k : ℤ)) ((k : ℤ) + 1) ≤ 2 := by
  have := h.finite_group
  have hkm1I : ((k - 1 : ℕ) : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) :=
    mem_puncturedIcc.mpr (by omega)
  by_contra hgt; have hle3 := psiPow_le_ncard h.finite_set (2 * (k : ℤ)) ((k : ℤ) + 1)
  have h3 : psiPow T (2 * (k : ℤ)) ((k : ℤ) + 1) = 3 := by omega
  have hall : ∀ x ∈ T, ∃ y ∈ T, x ^ (2 * (k : ℤ)) = y ^ ((k : ℤ) + 1) := by
    have heq_set : {x ∈ T | x ^ (2 * (k : ℤ)) ∈ powerSet T ((k : ℤ) + 1)} = T :=
      Set.eq_of_subset_of_ncard_le (fun _ hx ↦ hx.1) (by rw [← psiPow_def, h3, hm]) h.finite_set
    intro x hx; rw [← heq_set] at hx; obtain ⟨y, hy, heq⟩ := hx.2; exact ⟨y, hy, heq.symm⟩
  have h2k_inj := h.injOn_zpow_two_k_of_odd_card (by omega) hcard_odd
  have hnofix : ∀ x ∈ T, x ^ (2 * (k : ℤ)) ≠ x ^ ((k : ℤ) + 1) := fun x hx heq ↦
    h.one_notMem_powerSet hkm1I ⟨x, hx, mul_left_cancel (by
      rw [← zpow_add, show (k : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) by omega,
        mul_one, heq.symm])⟩
  obtain ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, hg12, hg13, hg23, hT_eq⟩ :=
    exists_three_elems_of_ncard_eq_three h.finite_set hm
  have hT_mem_iff : ∀ y ∈ T, y = g₁ ∨ y = g₂ ∨ y = g₃ := fun y hy ↦ by
    rw [hT_eq] at hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy; exact hy
  obtain ⟨y₁, hy₁, heq₁⟩ := hall g₁ hg₁; obtain ⟨y₂, hy₂, heq₂⟩ := hall g₂ hg₂
  obtain ⟨y₃, hy₃, heq₃⟩ := hall g₃ hg₃
  have hcyc : (g₁ ^ (2 * (k : ℤ)) = g₂ ^ ((k : ℤ) + 1) ∧
      g₂ ^ (2 * (k : ℤ)) = g₃ ^ ((k : ℤ) + 1) ∧ g₃ ^ (2 * (k : ℤ)) = g₁ ^ ((k : ℤ) + 1)) ∨
      (g₁ ^ (2 * (k : ℤ)) = g₃ ^ ((k : ℤ) + 1) ∧
      g₃ ^ (2 * (k : ℤ)) = g₂ ^ ((k : ℤ) + 1) ∧ g₂ ^ (2 * (k : ℤ)) = g₁ ^ ((k : ℤ) + 1)) := by
    rcases hT_mem_iff y₁ hy₁ with rfl | rfl | rfl <;>
      rcases hT_mem_iff y₂ hy₂ with rfl | rfl | rfl <;>
      rcases hT_mem_iff y₃ hy₃ with rfl | rfl | rfl <;> try first
      | exact absurd heq₁ (hnofix _ hg₁) | exact absurd heq₂ (hnofix _ hg₂)
      | exact absurd heq₃ (hnofix _ hg₃)
      | exact absurd (h2k_inj hg₁ hg₂ (heq₁.trans heq₂.symm)) (by assumption)
      | exact absurd (h2k_inj hg₁ hg₃ (heq₁.trans heq₃.symm)) (by assumption)
      | exact absurd (h2k_inj hg₂ hg₃ (heq₂.trans heq₃.symm)) (by assumption)
    exacts [Or.inl ⟨heq₁, heq₂, heq₃⟩, Or.inr ⟨heq₁, heq₃, heq₂⟩]
  have hcyc_absurd : ∀ a b c : G, a ∈ T → b ∈ T → a ≠ b →
      a ^ (2 * (k : ℤ)) = b ^ ((k : ℤ) + 1) → b ^ (2 * (k : ℤ)) = c ^ ((k : ℤ) + 1) →
      c ^ (2 * (k : ℤ)) = a ^ ((k : ℤ) + 1) → False := by
    intro a b c ha hb hab hab_eq hbc_eq hca_eq
    have ha1 : a ≠ 1 := fun h1 ↦ h.one_notMem (by omega : 0 < k + (k - 1)) (h1 ▸ ha)
    obtain ⟨hd_16, hd_259⟩ := three_cycle_orderOf_dvd h hk hm hab_eq hbc_eq hca_eq
    obtain ⟨_, hdb_259⟩ := three_cycle_orderOf_dvd h hk hm hbc_eq hca_eq hab_eq
    set d := orderOf a; have hd_ne1 : d ≠ 1 := fun h1 ↦ ha1 (orderOf_eq_one_iff.mp h1)
    have hprime_absurd : ∀ p : ℕ, Nat.Prime p → d = p → p ≤ k → False := fun p hp hdp hpk ↦ by
      have hap : a ^ (p : ℕ) = 1 := hdp ▸ pow_orderOf_eq_one a; have hp_pos := hp.pos
      exact h.one_notMem_powerSet (mem_puncturedIcc.mpr (by omega) : (p : ℤ) ∈ _)
        ⟨a, ha, by exact_mod_cast hap⟩
    by_cases h7d : 7 ∣ d
    · by_cases h37d : 37 ∣ d
      · have hd259 : d = 259 := Nat.dvd_antisymm hd_259
          ((by decide : Nat.Coprime 7 37).mul_dvd_of_dvd_of_dvd h7d h37d)
        obtain ⟨q, hq⟩ := (hd259 ▸ hd_16 : 259 ∣ 16 * k + 5); have hk16 : 16 ≤ k := by omega
        have ha259 : a ^ (259 : ℤ) = 1 :=
          by exact_mod_cast (hd259 ▸ pow_orderOf_eq_one a : a ^ (259 : ℕ) = 1)
        have hb259 : b ^ (259 : ℤ) = 1 := by
          obtain ⟨m, hm259⟩ := hdb_259; rw [show 7 * 37 = 259 by decide] at hm259
          exact_mod_cast
            (show b ^ (259 : ℕ) = 1 by rw [hm259, pow_mul, pow_orderOf_eq_one, one_pow])
        have ha_16k : a ^ (16 * (k : ℤ)) = a ^ (-5 : ℤ) := mul_left_cancel (a := a ^ (5 : ℤ)) (by
          rw [← zpow_add, show (5 : ℤ) + 16 * (k : ℤ) = (259 : ℤ) * (q : ℤ) by zify at hq; omega,
            zpow_mul, ha259, one_zpow, ← zpow_add, add_neg_cancel, zpow_zero])
        have hb_16k : b ^ (16 * (k : ℤ) + 16) = b ^ (11 : ℤ) := by
          have hb5 : b ^ (16 * (k : ℤ) + 5) = 1 := by
            rw [show 16 * (k : ℤ) + 5 = (259 : ℤ) * (q : ℤ) by zify at hq; omega,
              zpow_mul, hb259, one_zpow]
          rw [show 16 * (k : ℤ) + 16 = (16 * (k : ℤ) + 5) + 11 by omega, zpow_add, hb5, one_mul]
        have h10_11 : a ^ (10 : ℤ) * b ^ (11 : ℤ) = 1 := by
          have hpow16 : a ^ (32 * (k : ℤ)) = b ^ (16 * (k : ℤ) + 16) := by
            rw [show 32 * (k : ℤ) = (2 * (k : ℤ)) * 16 by ring, zpow_mul, hab_eq, ← zpow_mul]
            congr 1; ring
          have ha32 : a ^ (32 * (k : ℤ)) = a ^ (-10 : ℤ) := by
            rw [show 32 * (k : ℤ) = (16 * (k : ℤ)) * 2 by ring, zpow_mul, ha_16k, ← zpow_mul]
            norm_num
          rw [ha32, hb_16k] at hpow16; rw [← hpow16, ← zpow_add, add_neg_cancel, zpow_zero]
        exact h.one_notMem_pairPowerSet (mem_puncturedIcc.mpr (by omega) : (10 : ℤ) ∈ _)
          (mem_puncturedIcc.mpr (by omega) : (11 : ℤ) ∈ _) ⟨a, ha, b, hb, hab, h10_11⟩
      · have hd7 : d = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp
          (((by decide : Nat.Prime 37).coprime_iff_not_dvd.mpr h37d).symm.dvd_of_dvd_mul_right
            hd_259)).resolve_left hd_ne1
        obtain ⟨q, hq⟩ := (hd7 ▸ hd_16 : 7 ∣ 16 * k + 5)
        exact hprime_absurd 7 (by decide) hd7 (by omega)
    · have hd37 : d = 37 := ((Nat.dvd_prime (by decide : Nat.Prime 37)).mp
        (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7d).symm.dvd_of_dvd_mul_left
          hd_259)).resolve_left hd_ne1
      obtain ⟨q, hq⟩ := (hd37 ▸ hd_16 : 37 ∣ 16 * k + 5)
      exact hprime_absurd 37 (by decide) hd37 (by omega)
  rcases hcyc with ⟨h12, h23, h31⟩ | ⟨h13, h32, h21⟩
  exacts [hcyc_absurd g₁ g₂ g₃ hg₁ hg₂ hg12 h12 h23 h31,
    hcyc_absurd g₁ g₃ g₂ hg₁ hg₃ hg13 h13 h32 h21]

private theorem psi_succ_diag_ineq_of_three (h : IsBallTilingSet k (k - 1) T) (hk : 3 ≤ k)
    (hm : T.ncard = 3) (hcard_odd : Nat.card G % 2 = 1) {i₀ j₀ : ℤ}
    (hi₀ : i₀ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ))
    (hj₀' : j₀ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)) (hij₀ : i₀ ≤ j₀)
    (hne1 : (i₀, j₀) ≠ (1, 1)) (hne2 : (i₀, j₀) ≠ (2, 2)) (hne12 : (i₀, j₀) ≠ (1, 2)) :
    9 + psi T (2 * (k : ℤ)) i₀ j₀ ≤
      6 + 2 * psi T ((k : ℤ) + 1) k k + psiPow T (2 * (k : ℤ)) ((k : ℤ) + 1) := by
  have := h.finite_group; have hpsi0 := h.psiOne_eq_zero_of_odd_card (by omega) hcard_odd
  have h2_lo : (2 : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) :=
    mem_puncturedIcc.mpr (by omega)
  have hneg_mem : (-((k - 1 : ℕ) : ℤ)) ∈
      (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase 2 := by
    rw [Finset.mem_erase, mem_puncturedIcc]; omega
  have h3v := h.ncard_inter_pair_lower_bound (by omega) h2_lo (by decide)
  have hup := h.ncard_inter_pair_sum_add_psi_le (by omega) (hm ▸ by decide) h2_lo (by decide)
    hneg_mem (fun j hj hj_neg ↦ by
      obtain ⟨hj2, hjI⟩ := Finset.mem_erase.mp hj
      have := mem_puncturedIcc.mp hjI; rw [mem_puncturedIcc]; omega)
    hi₀ hj₀' hij₀ hne1 hne2 (by simpa using hne12)
  rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega,
    show (2 : ℤ) - -((k : ℤ) - 1) = (k : ℤ) + 1 by ring] at hup
  rw [hm, show Nat.choose 3 2 = 3 by decide] at h3v; rw [hm, hpsi0] at hup
  simp only [Nat.reduceSub, mul_zero, add_zero] at hup; linarith only [h3v, hup]

private theorem eq_mul_zpow_of_mem_pairPowerSet_diag_three (h : IsBallTilingSet k (k - 1) T)
    (hk : 3 ≤ k) (hm : T.ncard = 3) {x y z : G} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (hmem : x ^ ((k : ℤ) + 1) ∈ pairPowerSet T k k) :
    x ^ ((k : ℤ) + 1) = y ^ (k : ℤ) * z ^ (k : ℤ) := by
  have hkI := mem_upperIcc_self (by omega : 2 ≤ k); obtain ⟨a, ha, b, hb, hab, heq⟩ := hmem
  have hnot_x : ∀ w ∈ T, x ≠ w → x ^ ((k : ℤ) + 1) ≠ x ^ (k : ℤ) * w ^ (k : ℤ) := by
    intro w hw hxw heq'; rw [zpow_add, zpow_one] at heq'
    exact hxw (h.eq_of_zpow_eq_zpow (i := 1) (by omega) (by omega) hkI hx hw
      (by rw [zpow_one]; exact mul_left_cancel heq'))
  have hT_xyz := set_eq_triple_of_ncard_three
    (a := x) (b := y) (c := z) h.finite_set hm hx hy hz hxy hzx.symm hyz
  have h_elt : ∀ q ∈ T, q = x ∨ q = y ∨ q = z := fun q hq ↦ by rw [hT_xyz] at hq; simpa using hq
  rcases h_elt a ha with ha_eq | ha_eq | ha_eq <;>
    rcases h_elt b hb with hb_eq | hb_eq | hb_eq <;> rw [ha_eq, hb_eq] at hab heq
  exacts [absurd rfl hab, absurd heq.symm (hnot_x y hy hxy), absurd heq.symm (hnot_x z hz hzx.symm),
    absurd (heq.symm.trans (mul_comm _ _)) (hnot_x y hy hxy), absurd rfl hab, heq.symm,
    absurd (heq.symm.trans (mul_comm _ _)) (hnot_x z hz hzx.symm),
    heq.symm.trans (mul_comm _ _), absurd rfl hab]

private theorem two_le_psi_succ_diag_of_three (h : IsBallTilingSet k (k - 1) T) (hk : 3 ≤ k)
    (hm : T.ncard = 3) (hcard_odd : Nat.card G % 2 = 1) : 2 ≤ psi T ((k : ℤ) + 1) k k := by
  have := h.finite_group; have hkI := mem_upperIcc_self (by omega : 2 ≤ k)
  have hkm1I : ((k - 1 : ℕ) : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) :=
    mem_puncturedIcc.mpr (by omega)
  have h1I : (1 : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) := mem_puncturedIcc.mpr (by omega)
  have hpsi0 := h.psiOne_eq_zero_of_odd_card (by omega) hcard_odd
  have hemp0 : {t ∈ T | t ^ (2 * (k : ℤ)) = 1} = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (psiOne_def T (2 * (k : ℤ)) ▸ hpsi0)
  have hineq_kk := psi_succ_diag_ineq_of_three h hk hm hcard_odd hkI hkI le_rfl
    (fun heq ↦ by have := congr_arg Prod.fst heq; omega)
    (fun heq ↦ by have := congr_arg Prod.fst heq; omega)
    (fun heq ↦ by have := congr_arg Prod.fst heq; omega)
  have hpow_le2 := psiPow_two_k_succ_le_two_of_three h hk hm hcard_odd
  by_contra hlt2; have hpsi1 : psi T ((k : ℤ) + 1) k k = 1 := by omega
  have hpow_ge1 : 1 ≤ psiPow T (2 * (k : ℤ)) ((k : ℤ) + 1) := by omega
  obtain ⟨a, ha, ha_mem⟩ := Set.nonempty_of_ncard_ne_zero
    (by rw [← psi_def, hpsi1]; decide : {t ∈ T | t ^ ((k : ℤ) + 1) ∈ pairPowerSet T k k}.ncard ≠ 0)
  have hTa_card : (T \ {a}).ncard = 2 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha), Set.ncard_singleton, hm]
  obtain ⟨b, hb', c, hc', hbc⟩ :=
    (Set.one_lt_ncard h.finite_set.sdiff).mp (by omega : 1 < (T \ {a}).ncard)
  rw [Set.mem_sdiff, Set.mem_singleton_iff] at hb' hc'
  have hab : a ≠ b := Ne.symm hb'.2; have hca : c ≠ a := hc'.2
  have ha_eq := eq_mul_zpow_of_mem_pairPowerSet_diag_three h hk hm ha hb'.1 hc'.1 hab hbc hca ha_mem
  have hT_abc := set_eq_triple_of_ncard_three h.finite_set hm ha hb'.1 hc'.1 hab hca.symm hbc
  have hT_elt : ∀ q ∈ T, q = a ∨ q = b ∨ q = c := fun q hq ↦ by rw [hT_abc] at hq; simpa using hq
  have hnofix : ∀ x ∈ T, x ^ (2 * (k : ℤ)) ≠ x ^ ((k : ℤ) + 1) := fun x hx heq ↦
    h.one_notMem_powerSet hkm1I ⟨x, hx, mul_left_cancel (by
      rw [← zpow_add, show (k : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) by omega,
        mul_one, heq.symm])⟩
  have ha_not : ∀ u v : G, u ∈ T → v ∈ T → a ≠ v → u ^ ((k : ℤ) + 1) = a ^ (2 * (k : ℤ)) →
      a ^ ((k : ℤ) + 1) = u ^ (k : ℤ) * v ^ (k : ℤ) → False := fun u v hu hv hav hu_eq ha_uv ↦ by
    have huv1 : u ^ (1 : ℤ) = a ^ (((k - 1 : ℕ) : ℤ)) * v ^ (k : ℤ) :=
      mul_left_cancel (a := u ^ (k : ℤ)) (by
        calc u ^ (k : ℤ) * u ^ (1 : ℤ) = u ^ ((k : ℤ) + 1) := (zpow_add u _ _).symm
          _ = a ^ (2 * (k : ℤ)) := hu_eq
          _ = a ^ (((k - 1 : ℕ) : ℤ)) * a ^ ((k : ℤ) + 1) := by rw [← zpow_add]; congr 1; omega
          _ = a ^ (((k - 1 : ℕ) : ℤ)) * (u ^ (k : ℤ) * v ^ (k : ℤ)) := by rw [ha_uv]
          _ = u ^ (k : ℤ) * (a ^ (((k - 1 : ℕ) : ℤ)) * v ^ (k : ℤ)) := by ac_rfl)
    exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet h1I hkm1I hkI)
      ⟨u, hu, rfl⟩ ⟨a, ha, v, hv, hav, huv1.symm⟩
  let P := {t ∈ T | t ^ (2 * (k : ℤ)) ∈ powerSet T ((k : ℤ) + 1)}
  have hP_sub : P ⊆ {b, c} := fun x ⟨hx, y, hy, hyx⟩ ↦ by
    dsimp only at hyx; rcases hT_elt x hx with hx_a | hx_b | hx_c
    · rw [hx_a] at hyx; rcases hT_elt y hy with hy_a | hy_b | hy_c
      · rw [hy_a] at hyx; exact absurd hyx.symm (hnofix a ha)
      · rw [hy_b] at hyx; exact absurd hyx (fun h' ↦ ha_not b c hb'.1 hc'.1 hca.symm h' ha_eq)
      · rw [hy_c] at hyx
        exact absurd hyx (fun h' ↦ ha_not c b hc'.1 hb'.1 hab h' (ha_eq.trans (mul_comm _ _)))
    · rw [hx_b]; exact Set.mem_insert b {c}
    · rw [hx_c]; exact Set.mem_insert_of_mem b (Set.mem_singleton c)
  have h_other : ∀ u v : G, u ∈ T → v ∈ T → u ≠ v → u ∈ P → T = {a, u, v} →
      a ^ ((k : ℤ) + 1) = u ^ (k : ℤ) * v ^ (k : ℤ) → u ^ (2 * (k : ℤ)) = v ^ ((k : ℤ) + 1) :=
    fun u v hu hv huv huP hTauv ha_uv ↦ by
      obtain ⟨y, hy, hyu⟩ := huP.2; dsimp only at hyu
      rcases (by rw [hTauv] at hy; simpa using hy : y = a ∨ y = u ∨ y = v) with hy_a | hy_u | hy_v
      · exfalso; rw [hy_a] at hyu
        have hku : u ^ (k : ℤ) = v ^ (k : ℤ) := mul_left_cancel (a := u ^ (k : ℤ)) (by
          rw [← zpow_add, show (k : ℤ) + (k : ℤ) = 2 * (k : ℤ) by omega, ← hyu, ha_uv])
        exact huv (h.injOn_zpow hkI hu hv hku)
      · rw [hy_u] at hyu; exact absurd hyu.symm (hnofix u hu)
      · rw [hy_v] at hyu; exact hyu.symm
  have hpow2 : psiPow T (2 * (k : ℤ)) ((k : ℤ) + 1) = 2 := by
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero
      (by dsimp only [P]; rw [← psiPow_def]; omega : P.ncard ≠ 0)
    have huv_ex : ∃ u v : G, u ∈ T ∧ v ∈ T ∧ u ≠ v ∧ T = {a, u, v} ∧
        u ^ (2 * (k : ℤ)) = v ^ ((k : ℤ) + 1) := by
      rcases hP_sub hx₀ with rfl | hx₀c
      · exact ⟨x₀, c, hb'.1, hc'.1, hbc, hT_abc, h_other x₀ c hb'.1 hc'.1 hbc hx₀ hT_abc ha_eq⟩
      · have hx_eq : x₀ = c := Set.mem_singleton_iff.mp hx₀c; rw [hx_eq] at hx₀
        have hT_acb : T = {a, c, b} := by rw [hT_abc, Set.pair_comm b c]
        exact ⟨c, b, hc'.1, hb'.1, hbc.symm, hT_acb,
          h_other c b hc'.1 hb'.1 hbc.symm hx₀ hT_acb (ha_eq.trans (mul_comm _ _))⟩
    obtain ⟨u, v, hu, hv, huv, hTauv, huv_eq⟩ := huv_ex
    rcases h.mem_partition (u ^ (2 * (k : ℤ))) with hu1 | ⟨i, hi, z, hz, hzi⟩ |
        ⟨i₀, hi₀, j₀, hj₀', hij₀, hpair⟩
    · have hmem : u ∈ ({t ∈ T | t ^ (2 * (k : ℤ)) = 1} : Set G) := ⟨hu, hu1⟩
      rw [hemp0] at hmem; exact absurd hmem id
    · dsimp only at hzi; have hvz_eq : v ^ ((k : ℤ) + 1) = z ^ i := huv_eq.symm.trans hzi.symm
      have hvz : v = z := h.eq_of_zpow_eq_zpow (by omega) (by omega) hi hv hz hvz_eq
      rw [← hvz] at hvz_eq
      have hdiff1 : v ^ ((k : ℤ) + 1 - i) = 1 := by rw [zpow_sub, hvz_eq, mul_inv_cancel]
      have hi' := mem_puncturedIcc.mp hi; by_cases him : i = -((k - 1 : ℕ) : ℤ)
      · rw [him, show (k : ℤ) + 1 - -((k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) by omega] at hdiff1
        have hmem : v ∈ ({t ∈ T | t ^ (2 * (k : ℤ)) = 1} : Set G) := ⟨hv, hdiff1⟩
        rw [hemp0] at hmem; exact absurd hmem id
      · exact absurd ⟨v, hv, hdiff1⟩
          (h.one_notMem_powerSet_of_mem_puncturedIcc_sum (mem_puncturedIcc.mpr (by omega)))
    · have hnot_small : ∀ p q : ℤ, 1 ≤ p → p ≤ 2 → 1 ≤ q → q ≤ 2 → (i₀, j₀) ≠ (p, q) :=
        fun p q hp1 hp2 hq1 hq2 heq ↦ by
          rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2] at hpair
          obtain ⟨w₁, hw₁, w₂, hw₂, hw12, hwpq⟩ := hpair
          let I := puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)
          have hpI : p ∈ I := mem_puncturedIcc.mpr (by omega)
          have hqI : q ∈ I := mem_puncturedIcc.mpr (by omega)
          have hw₁_cases : w₁ = a ∨ w₁ = u ∨ w₁ = v := by rw [hTauv] at hw₁; simpa using hw₁
          have hw₂_cases : w₂ = a ∨ w₂ = u ∨ w₂ = v := by rw [hTauv] at hw₂; simpa using hw₂
          by_cases hw₁v : w₁ = v
          · rw [hw₁v, huv_eq] at hwpq
            have hv_sub : v ^ ((k : ℤ) + 1 - p) = w₂ ^ q :=
              mul_left_cancel (a := v ^ p) (by rw [← zpow_add, add_sub_cancel, hwpq.symm])
            exact hw12 (hw₁v.trans (h.eq_of_zpow_eq_zpow (by omega) (by omega) hqI hv hw₂ hv_sub))
          · by_cases hw₂v : w₂ = v
            · rw [hw₂v, huv_eq] at hwpq
              have hv_sub : v ^ ((k : ℤ) + 1 - q) = w₁ ^ p := mul_left_cancel (a := v ^ q) (by
                rw [← zpow_add, add_sub_cancel, ← hwpq, mul_comm])
              exact hw12 ((h.eq_of_zpow_eq_zpow (by omega) (by omega) hpI hv hw₁ hv_sub).symm.trans
                hw₂v.symm)
            · rcases hw₁_cases with hw₁a | hw₁u | hw₁v'
              · have hw₂u : w₂ = u := by
                  rcases hw₂_cases with hw₂a | hw₂u | hw₂v'
                  exacts [absurd (hw₁a.trans hw₂a.symm) hw12, hw₂u, absurd hw₂v' hw₂v]
                rw [hw₁a, hw₂u] at hwpq hw12
                have hu_sub : u ^ (2 * (k : ℤ) - q) = a ^ p := mul_left_cancel (a := u ^ q) (by
                  rw [← zpow_add, add_sub_cancel, ← hwpq, mul_comm])
                exact hw12 (h.eq_of_zpow_eq_zpow (by omega) (by omega) hpI hu ha hu_sub).symm
              · have hw₂a : w₂ = a := by
                  rcases hw₂_cases with hw₂a | hw₂u | hw₂v'
                  exacts [hw₂a, absurd (hw₁u.trans hw₂u.symm) hw12, absurd hw₂v' hw₂v]
                rw [hw₁u, hw₂a] at hwpq hw12
                have hu_sub : u ^ (2 * (k : ℤ) - p) = a ^ q := mul_left_cancel (a := u ^ p) (by
                  rw [← zpow_add, add_sub_cancel, ← hwpq])
                exact hw12 (h.eq_of_zpow_eq_zpow (by omega) (by omega) hqI hu ha hu_sub)
              · exact absurd hw₁v' hw₁v
      have hpsi_pos : 1 ≤ psi T (2 * (k : ℤ)) i₀ j₀ := by
        rw [psi_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu, hpair⟩
      have hineq' := psi_succ_diag_ineq_of_three h hk hm hcard_odd hi₀ hj₀' hij₀
        (hnot_small 1 1 le_rfl (by decide) le_rfl (by decide))
        (hnot_small 2 2 (by decide) le_rfl (by decide) le_rfl)
        (hnot_small 1 2 le_rfl (by decide) (by decide) le_rfl)
      omega
  have hP_eq : P = {b, c} := Set.eq_of_subset_of_ncard_le hP_sub
    (by rw [Set.ncard_pair hbc, ← psiPow_def, hpow2]) (Set.toFinite _)
  have hbc_eq : b ^ (2 * (k : ℤ)) = c ^ ((k : ℤ) + 1) :=
    h_other b c hb'.1 hc'.1 hbc (hP_eq ▸ Set.mem_insert b {c}) hT_abc ha_eq
  have hcb_eq : c ^ (2 * (k : ℤ)) = b ^ ((k : ℤ) + 1) :=
    h_other c b hc'.1 hb'.1 hbc.symm (hP_eq ▸ Set.mem_insert_of_mem b (Set.mem_singleton c))
      (by rw [hT_abc, Set.pair_comm b c]) (ha_eq.trans (mul_comm _ _))
  have hbc_km1 : (b * c) ^ (((k - 1 : ℕ) : ℤ)) = 1 := mul_left_cancel
    (a := (b * c) ^ ((k : ℤ) + 1)) (by
      rw [← zpow_add, show (k : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) by omega, mul_one,
        mul_zpow, hbc_eq, hcb_eq, mul_comm, ← mul_zpow])
  have h11_kk : b ^ (1 : ℤ) * c ^ (1 : ℤ) = b ^ (k : ℤ) * c ^ (k : ℤ) := by
    rw [zpow_one, zpow_one, ← mul_zpow, show (k : ℤ) = 1 + ((k - 1 : ℕ) : ℤ) by omega,
      zpow_add, zpow_one, hbc_km1, mul_one]
  exact Set.disjoint_left.mp (h.disjoint_pairPowerSet h1I h1I le_rfl hkI hkI le_rfl
    (fun heq ↦ by have := congr_arg Prod.fst heq; omega))
    ⟨b, hb'.1, c, hc'.1, hbc, rfl⟩ ⟨b, hb'.1, c, hc'.1, hbc, h11_kk.symm⟩

private theorem not_isBallTilingSet_three_of_three_le
    (h : IsBallTilingSet k (k - 1) T) (hk : 3 ≤ k) (hm : T.ncard = 3) : False := by
  have := h.finite_group
  have hkm1I : ((k - 1 : ℕ) : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) :=
    mem_puncturedIcc.mpr (by omega)
  have h1I : (1 : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) := mem_puncturedIcc.mpr (by omega)
  have hcard_odd : Nat.card G % 2 = 1 := by
    have hc := h.card_group; rw [hm, show Nat.choose 3 2 = 3 by decide] at hc
    have : (k + (k - 1)) ^ 2 % 2 = 1 := by simp [Nat.pow_mod, show (k + (k - 1)) % 2 = 1 by omega]
    omega
  have hpsi0 := h.psiOne_eq_zero_of_odd_card (by omega) hcard_odd
  have hpsi2 := two_le_psi_succ_diag_of_three h hk hm hcard_odd
  have htwo_eq : ∃ a b c : G, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      a ^ ((k : ℤ) + 1) = b ^ (k : ℤ) * c ^ (k : ℤ) ∧
      b ^ ((k : ℤ) + 1) = a ^ (k : ℤ) * c ^ (k : ℤ) := by
    obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp
      (by rw [← psi_def]; omega : 1 < {t ∈ T | t ^ ((k : ℤ) + 1) ∈ pairPowerSet T k k}.ncard)
    have hsub3 : (T \ {u, v}).ncard = 1 := by
      have hsub_uv : ({u, v} : Set G) ⊆ T := by rintro x (rfl | rfl) <;> [exact hu.1; exact hv.1]
      rw [Set.ncard_sdiff hsub_uv, Set.ncard_pair huv, hm]
    obtain ⟨w, hw, hwuv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (T \ {u, v}).ncard ≠ 0)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwuv
    exact ⟨u, v, w, hu.1, hv.1, hw, huv, Ne.symm hwuv.2, hwuv.1,
      eq_mul_zpow_of_mem_pairPowerSet_diag_three h hk hm hu.1 hv.1 hw huv (Ne.symm hwuv.2)
        hwuv.1 hu.2,
      eq_mul_zpow_of_mem_pairPowerSet_diag_three h hk hm hv.1 hu.1 hw huv.symm (Ne.symm hwuv.1)
        hwuv.2 hv.2⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hca, ha_eq, hb_eq⟩ := htwo_eq
  have hab_c2k : a * b = c ^ (2 * (k : ℤ)) := mul_left_cancel (by
    calc (a ^ (k : ℤ) * b ^ (k : ℤ)) * (a * b) = a ^ ((k : ℤ) + 1) * b ^ ((k : ℤ) + 1) := by
          rw [zpow_add_one, zpow_add_one]; exact mul_mul_mul_comm _ _ _ _
      _ = (b ^ (k : ℤ) * c ^ (k : ℤ)) * (a ^ (k : ℤ) * c ^ (k : ℤ)) := by rw [ha_eq, hb_eq]
      _ = (a ^ (k : ℤ) * b ^ (k : ℤ)) * c ^ (2 * (k : ℤ)) := by
          rw [mul_mul_mul_comm, mul_comm (b ^ (k : ℤ)) (a ^ (k : ℤ)),
            show 2 * (k : ℤ) = (k : ℤ) + (k : ℤ) by omega, zpow_add])
  have hT_abc := set_eq_triple_of_ncard_three h.finite_set hm ha hb hc hab hca.symm hbc
  rcases h.mem_partition (c ^ ((k : ℤ) + 1)) with hc1_eq | ⟨i, hi, x, hx, hxi⟩ |
      ⟨i, hi, j, hj, _, x, hx, y, hy, hxy, hxij⟩
  · have hckm1 : c ^ ((k - 1 : ℕ) : ℤ) = a ^ (1 : ℤ) * b ^ (1 : ℤ) := by
      rw [zpow_one, zpow_one, hab_c2k, ← mul_one (c ^ ((k - 1 : ℕ) : ℤ)), ← hc1_eq, ← zpow_add]
      congr 1; omega
    exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hkm1I h1I h1I)
      ⟨c, hc, rfl⟩ ⟨a, ha, b, hb, hab, hckm1.symm⟩
  · dsimp only at hxi
    have hcx : c = x := h.eq_of_zpow_eq_zpow (by omega) (by omega) hi hc hx hxi.symm; subst hcx
    have hdiff1 : c ^ ((k : ℤ) + 1 - i) = 1 := by rw [zpow_sub, hxi, mul_inv_cancel]
    have hi' := mem_puncturedIcc.mp hi; by_cases him : i = -((k - 1 : ℕ) : ℤ)
    · rw [him, show (k : ℤ) + 1 - -((k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) by omega] at hdiff1
      have hemp : {t ∈ T | t ^ (2 * (k : ℤ)) = 1} = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp (psiOne_def T (2 * (k : ℤ)) ▸ hpsi0)
      have hmem : c ∈ ({t ∈ T | t ^ (2 * (k : ℤ)) = 1} : Set G) := ⟨hc, hdiff1⟩
      rw [hemp] at hmem; exact hmem
    · exact h.one_notMem_powerSet_of_mem_puncturedIcc_sum
        (mem_puncturedIcc.mpr (by omega)) ⟨c, hc, hdiff1⟩
  · have hi' := mem_puncturedIcc.mp hi; have hj' := mem_puncturedIcc.mp hj
    have hx_cases : x = a ∨ x = b ∨ x = c := by rw [hT_abc] at hx; simpa using hx
    have hy_cases : y = a ∨ y = b ∨ y = c := by rw [hT_abc] at hy; simpa using hy
    have hcase_ab : ∀ (p q : ℤ), p ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) →
        q ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) →
        a ^ p * b ^ q = c ^ ((k : ℤ) + 1) → False := fun p q hp hq habpq ↦ by
      have hp' := mem_puncturedIcc.mp hp; have hq' := mem_puncturedIcc.mp hq
      have hckm1 : c ^ ((k - 1 : ℕ) : ℤ) = a ^ (1 - p) * b ^ (1 - q) :=
        mul_left_cancel (a := a ^ p * b ^ q) (by
          calc (a ^ p * b ^ q) * c ^ ((k - 1 : ℕ) : ℤ)
              = c ^ ((k : ℤ) + 1) * c ^ ((k - 1 : ℕ) : ℤ) := by rw [habpq]
            _ = c ^ (2 * (k : ℤ)) := by rw [← zpow_add]; congr 1; omega
            _ = a * b := hab_c2k.symm
            _ = (a ^ p * a ^ (1 - p)) * (b ^ q * b ^ (1 - q)) := by
                rw [← zpow_add, ← zpow_add, show p + (1 - p) = 1 by omega,
                  show q + (1 - q) = 1 by omega, zpow_one, zpow_one]
            _ = (a ^ p * b ^ q) * (a ^ (1 - p) * b ^ (1 - q)) := mul_mul_mul_comm _ _ _ _)
      have hsingle : ∀ (w : G), w ∈ T → c ≠ w → ∀ r : ℤ,
          r ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) →
          c ^ ((k - 1 : ℕ) : ℤ) = w ^ (1 - r) → False := fun w hw hcw r hr heq ↦ by
        have hr' := mem_puncturedIcc.mp hr; by_cases hr1 : r = 1
        · subst hr1; rw [sub_self, zpow_zero] at heq; exact h.one_notMem_powerSet hkm1I ⟨c, hc, heq⟩
        · by_cases hkeq : ((k - 1 : ℕ) : ℤ) = 1 - r
          · rw [← hkeq] at heq; exact hcw (h.injOn_zpow hkm1I hc hw heq)
          · exact Set.disjoint_left.mp
              (h.disjoint_powerSet hkm1I (mem_puncturedIcc.mpr (by omega)) hkeq)
              ⟨c, hc, rfl⟩ ⟨w, hw, heq.symm⟩
      by_cases hp1 : p = 1
      · subst hp1; rw [sub_self, zpow_zero, one_mul] at hckm1
        exact hsingle b hb hbc.symm q hq hckm1
      · by_cases hq1 : q = 1
        · subst hq1; rw [sub_self, zpow_zero, mul_one] at hckm1
          exact hsingle a ha hca p hp hckm1
        · exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hkm1I
            (mem_puncturedIcc.mpr (by omega)) (mem_puncturedIcc.mpr (by omega)))
            ⟨c, hc, rfl⟩ ⟨a, ha, b, hb, hab, hckm1.symm⟩
    have hcase_c : ∀ (z : G), z ∈ T → c ≠ z → ∀ (p q : ℤ),
        p ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) →
        q ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) →
        c ^ p * z ^ q = c ^ ((k : ℤ) + 1) → False := fun z hz hcz p q hp hq hcpq ↦ by
      have hp' := mem_puncturedIcc.mp hp
      have hpow : c ^ ((k : ℤ) + 1 - p) = z ^ q :=
        mul_left_cancel (by rw [← zpow_add, add_sub_cancel, hcpq])
      by_cases hpm : p = -((k - 1 : ℕ) : ℤ)
      · rw [hpm, show (k : ℤ) + 1 - -((k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) by omega, ← hab_c2k,
          ← zpow_one a, ← zpow_one b] at hpow
        exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hq h1I h1I)
          ⟨z, hz, rfl⟩ ⟨a, ha, b, hb, hab, hpow⟩
      · exact hcz (h.eq_of_zpow_eq_zpow (by omega) (by omega) hq hc hz hpow)
    rcases hx_cases with hx_eq | hx_eq | hx_eq <;> rcases hy_cases with hy_eq | hy_eq | hy_eq <;>
      try exact absurd (hx_eq.trans hy_eq.symm) hxy
    · rw [hx_eq, hy_eq] at hxij; exact hcase_ab i j hi hj hxij
    · rw [hx_eq, hy_eq] at hxij; exact hcase_c a ha hca j i hj hi (mul_comm (a ^ i) (c ^ j) ▸ hxij)
    · rw [hx_eq, hy_eq] at hxij; exact hcase_ab j i hj hi (mul_comm (b ^ i) (a ^ j) ▸ hxij)
    · rw [hx_eq, hy_eq] at hxij
      exact hcase_c b hb hbc.symm j i hj hi (mul_comm (b ^ i) (c ^ j) ▸ hxij)
    · rw [hx_eq, hy_eq] at hxij; exact hcase_c a ha hca i j hi hj hxij
    · rw [hx_eq, hy_eq] at hxij; exact hcase_c b hb hbc.symm i j hi hj hxij

/-- For `k ≥ 2`, no `IsBallTilingSet k (k - 1) T` exists with `|T| ≥ 3`. -/
theorem not_three_le_ncard (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) (hm : 3 ≤ T.ncard) :
    False := by
  by_cases hm3 : T.ncard = 3
  · rcases eq_or_ne k 2 with rfl | hk2
    exacts [not_isBallTilingSet_three_two h hm3,
      not_isBallTilingSet_three_of_three_le h (by omega) hm3]
  · exact not_isBallTilingSet_of_four_le h hk (by omega)

/-- Equation (4) (`\label{eq10}`, `L594–595`): for `2 ≤ k`,
`3 * |T|.choose 2 + 4 * ψ(2k, 0) ≤ (2 + 2 * ψ(2k, 0)) * |T| + ψ(-k, k, k)`. -/
theorem eq10_diff_one (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    3 * T.ncard.choose 2 + 4 * psiOne T (2 * (k : ℤ)) ≤
      (2 + 2 * psiOne T (2 * (k : ℤ))) * T.ncard + psi T (-(k : ℤ)) k k := by
  have hpsi := h.psi_neg_k_add_psiOne_le hk
  rcases (show T.ncard = 0 ∨ T.ncard = 1 ∨ T.ncard = 2 ∨ 3 ≤ T.ncard by omega) with
    hm0 | hm1 | hm2 | hm3
  · rw [hm0] at hpsi ⊢; rw [show Nat.choose 0 2 = 0 by decide]; omega
  · rw [hm1] at hpsi ⊢; rw [show Nat.choose 1 2 = 0 by decide]; omega
  · rw [hm2, show Nat.choose 2 2 = 1 by decide]; omega
  · exact False.elim (h.not_three_le_ncard hk hm3)

end IsBallTilingSet

/-! ### 5. Main Theorem for `𝓑(n, 2, k, k - 1)` -/

/-- For any integers `n ≥ 3` and `k ≥ 2`, there does not exist a lattice tiling of `ℤⁿ` by the
limited-magnitude error ball `𝓑(n, 2, k, k - 1)`. -/
theorem not_hasLatticeTiling_errorBall_succ {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) :
    ¬ HasLatticeTiling (errorBall n 2 k (k - 1)) := by
  intro htil; obtain ⟨_, _, _, T, hTcard, hT⟩ :=
    (hasLatticeTiling_errorBall_two_iff_isBallTilingSet (by omega)).mp htil
  exact hT.not_three_le_ncard hk (by omega)

end Papers.arxiv_2505_08495
