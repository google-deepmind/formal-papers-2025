module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Jinzenji, Ken Kuwata, "Elliptic
   Virtual Structure Constants and Gromov-Witten Invariants for Complete Intersections in
   Weighted Projective Space", arXiv:2504.14273v5, https://arxiv.org/abs/2504.14273, DOI:
   https://doi.org/10.3842/SIGMA.2026.023. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14273.DegreeTwoResidueReductions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Degree-1 and Degree-2 Mirror Inversion & Gromov–Witten Extraction

General formal power-series theorems extracting degree-$1$ and degree-$2$ inverse mirror-map
coefficients and A-model genus-$0$ / genus-$1$ Gromov–Witten invariants for weighted complete
intersections $P(a_1, \dots, a_N \mid k_1, \dots, k_m)$ (re-exporting `DegreeTwoResidueReductions`),
proved under standard Lean axioms.

## Main declarations

- `subst_mirrorInvSubstMap_coeff_eq_of_le_one`, `subst_mirrorInvSubstMap_coeff_eq_of_two_le`:
  Novikov-order invariance of `subst mirrorInvSubstMap` at $e(\mathrm{none}) \le 1$ and
  $e(\mathrm{none}) \le 2$.
- `coeff_mirrorInvSubstMap_some_of_none_eq_one`, `coeff_mirrorCoordSeries_one_eq`,
  `mirrorCoordSeries_coeff_of_genusZero`: forward and inverse mirror coordinate coefficients.
- `mirrorGWOne_one_eq`, `mirrorGWZero_one_eq`, `mirrorGWZero_one_eq_of_gt`,
  `mirrorGWZero_one_eq_of_le`: general degree-$1$ A-model Gromov–Witten formulas.
- `calabiYau_small_mirror_d2`: unified degree-$2$ inverse mirror map and genus-$0$ / genus-$1$
  Gromov–Witten extraction for arbitrary Calabi–Yau weighted complete intersections ($m + 2 \le N$).

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):
- Section 3, lines 215–250: mirror maps $t^p(x^*)$, inverse mirror maps $x^p(t^*)$, and two-point
  Gromov–Witten extraction.
- Section 4, lines 305–325 & Section 5, lines 400–990: $F_1^A = F_1^B(x(t))$ and explicit degree-$1$
  and degree-$2$ mirror computations.
-/

public section

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

private lemma one_le_weightedOrder_mirrorInv_none {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    1 ≤ (mirrorInvSubstMap a k hmN none).weightedOrder (novikovWeight N m) := by
  refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
  rw [novikovWeight_eq_none, Nat.lt_one_iff] at he
  rw [← mirrorInvSubstMap_coeff_eq_approx a k hmN ha hk none e (by omega : e none ≤ 0)]
  change MvPowerSeries.coeff e (MvPowerSeries.X none) = 0
  rw [MvPowerSeries.coeff_X, ite_eq_right]; intro h; rw [h] at he; simp at he

private lemma two_le_weightedOrder_mirrorInv_none_sub_X {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    (2 : ℕ∞) ≤ (mirrorInvSubstMap a k hmN none - MvPowerSeries.X none).weightedOrder
      (novikovWeight N m) := by
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hsub := approxMirrorInv_weightedOrder_subst_of_novikov 2 hhas_inv
    (one_le_weightedOrder_mirrorInv_none hmN ha hk)
    (two_le_weightedOrder_mirrorNovikov_sub_X a k hmN ha hk)
  rw [show mirrorNovikovSeries a k hmN = mirrorSubstMap a k hmN none from rfl,
    MvPowerSeries.subst_sub hhas_inv, subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk none,
    MvPowerSeries.subst_X hhas_inv, show MvPowerSeries.X none - mirrorInvSubstMap a k hmN none =
      -(mirrorInvSubstMap a k hmN none - MvPowerSeries.X none) by ring,
    MvPowerSeries.weightedOrder_neg] at hsub
  exact hsub

private lemma one_le_weightedOrder_mirrorInv_some_sub_X {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (p : Fin (N - m)) :
    (1 : ℕ∞) ≤ (mirrorInvSubstMap a k hmN (some p) - MvPowerSeries.X (some p)).weightedOrder
      (novikovWeight N m) := by
  refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e' he' ↦ ?_
  rw [novikovWeight_eq_none, Nat.lt_one_iff] at he'
  rw [map_sub, mirrorInvSubstMap_coeff_eq_of_mod_novikov a k hmN ha hk p he', sub_self]

/-- If `1 ≤ H.weightedOrder (novikovWeight N m)`, substituting `mirrorInvSubstMap` preserves all
coefficients at `e none ≤ 1`. -/
theorem subst_mirrorInvSubstMap_coeff_eq_of_le_one {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    {H : MvPowerSeries (MirrorVar N m) ℂ} (hH : 1 ≤ H.weightedOrder (novikovWeight N m))
    {e : MirrorVar N m →₀ ℕ} (he : e none ≤ 1) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H) =
      MvPowerSeries.coeff e H := by
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  let g_mid : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ := fun
    | none => MvPowerSeries.X none
    | some p => mirrorInvSubstMap a k hmN (some p)
  have hhas_mid : MvPowerSeries.HasSubst g_mid :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun
      | none => by simp [g_mid]
      | some p => isNilpotent_iff_eq_zero.mp (hhas_inv.const_coeff (some p))
  have hd1 : (2 : ℕ∞) ≤ (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H -
      MvPowerSeries.subst g_mid H).weightedOrder (novikovWeight N m) :=
    weightedOrder_sub_subst_of_agree 2 hhas_inv hhas_mid
      (fun v ↦ match v with
        | none => two_le_weightedOrder_mirrorInv_none_sub_X hmN ha hk
        | some p => by simp [g_mid]) H
  have hd2 := weightedOrder_sub_subst_of_novikov_gt 1 hhas_mid MvPowerSeries.HasSubst.X
    one_le_weightedOrder_X_none one_le_weightedOrder_X_none rfl
    (one_le_weightedOrder_mirrorInv_some_sub_X hmN ha hk) hH
  rw [MvPowerSeries.subst_self, id_eq] at hd2
  refine (approxMirrorInv_le_weightedOrder_sub_iff 1).mp ?_ e he
  rw [show MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H - H =
    (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H - MvPowerSeries.subst g_mid H) +
      (MvPowerSeries.subst g_mid H - H) by ring]
  exact (le_min hd1 hd2).trans (MvPowerSeries.min_weightedOrder_le_add _)

/-- If `2 ≤ H.weightedOrder (novikovWeight N m)`, substituting `mirrorInvSubstMap` preserves all
coefficients at `e none ≤ 2`. -/
theorem subst_mirrorInvSubstMap_coeff_eq_of_two_le {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    {H : MvPowerSeries (MirrorVar N m) ℂ} (hH : 2 ≤ H.weightedOrder (novikovWeight N m))
    {e : MirrorVar N m →₀ ℕ} (he : e none ≤ 2) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H) =
      MvPowerSeries.coeff e H := by
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  let g_mid : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ := fun
    | none => MvPowerSeries.X none
    | some p => mirrorInvSubstMap a k hmN (some p)
  have hhas_mid : MvPowerSeries.HasSubst g_mid :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun
      | none => by simp [g_mid]
      | some p => isNilpotent_iff_eq_zero.mp (hhas_inv.const_coeff (some p))
  have hd1 : (3 : ℕ∞) ≤ (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H -
      MvPowerSeries.subst g_mid H).weightedOrder (novikovWeight N m) :=
    weightedOrder_sub_subst_none_tail 2 hhas_inv hhas_mid
      (one_le_weightedOrder_mirrorInv_none hmN ha hk) one_le_weightedOrder_X_none
      (two_le_weightedOrder_mirrorInv_none_sub_X hmN ha hk) (fun _ ↦ rfl) hH
  have hd2 : (3 : ℕ∞) ≤ (MvPowerSeries.subst g_mid H - H).weightedOrder (novikovWeight N m) := by
    have hX := MvPowerSeries.HasSubst.X (σ := MirrorVar N m) (S := ℂ)
    rw [show MvPowerSeries.subst g_mid H - H =
      MvPowerSeries.subst g_mid H - MvPowerSeries.subst MvPowerSeries.X H by
        rw [MvPowerSeries.subst_self, id_eq]]
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e' he' ↦ ?_
    rw [novikovWeight_eq_none] at he'
    rw [map_sub, MvPowerSeries.coeff_subst hhas_mid, MvPowerSeries.coeff_subst hX]
    have hfin₁ := MvPowerSeries.coeff_subst_finite hhas_mid H e'
    have hfin₂ := MvPowerSeries.coeff_subst_finite hX H e'
    rw [finsum_eq_sum_of_support_subset _ (fun d hd ↦ Finset.mem_union_left _
          (hfin₁.mem_toFinset.mpr hd)),
      finsum_eq_sum_of_support_subset _ (fun d hd ↦ Finset.mem_union_right _
          (hfin₂.mem_toFinset.mpr hd)),
      ← Finset.sum_sub_distrib, Finset.sum_eq_zero]
    intro d _
    by_cases hdH : MvPowerSeries.coeff d H = 0
    · simp [hdH]
    rw [← smul_sub, ← map_sub]
    suffices hprod : (3 : ℕ∞) ≤ ((d.prod fun s r ↦ g_mid s ^ r) -
        (d.prod fun s r ↦ MvPowerSeries.X s ^ r)).weightedOrder (novikovWeight N m) by
      rw [coeff_eq_zero_of_novikov_lt hprod he', smul_zero]
    have hd_ge2 : 2 ≤ d none := by
      by_contra! hlt; exact hdH (coeff_eq_zero_of_novikov_lt hH (by omega : d none < 2))
    have hsplit : ∀ g : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ,
        d.prod (fun s r ↦ g s ^ r) =
          g none ^ d none * ∏ p : Fin (N - m), g (some p) ^ d (some p) := fun g ↦ by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (none : MirrorVar N m)),
        prod_erase_none_eq_fin]
    rw [hsplit g_mid, hsplit MvPowerSeries.X, show g_mid none = MvPowerSeries.X none from rfl,
      ← mul_sub]
    have hXpow2 : (2 : ℕ∞) ≤ ((MvPowerSeries.X none : MvPowerSeries (MirrorVar N m) ℂ) ^
        d none).weightedOrder (novikovWeight N m) := by
      calc (2 : ℕ∞) ≤ (d none : ℕ∞) := by exact_mod_cast hd_ge2
        _ = d none • (1 : ℕ∞) := by simp
        _ ≤ d none • (MvPowerSeries.X (none : MirrorVar N m) :
              MvPowerSeries (MirrorVar N m) ℂ).weightedOrder (novikovWeight N m) :=
          nsmul_le_nsmul_right one_le_weightedOrder_X_none _
        _ ≤ _ := MvPowerSeries.le_weightedOrder_pow _ _
    have hsome_sub : (1 : ℕ∞) ≤
        ((∏ p : Fin (N - m), g_mid (some p) ^ d (some p)) -
          ∏ p : Fin (N - m), (MvPowerSeries.X (some p)) ^ d (some p)).weightedOrder
          (novikovWeight N m) := by
      have hp_pow : ∀ p : Fin (N - m), (1 : ℕ∞) ≤
          (g_mid (some p) ^ d (some p) -
            (MvPowerSeries.X (some p)) ^ d (some p)).weightedOrder (novikovWeight N m) := fun p ↦ by
        have hp1 := one_le_weightedOrder_mirrorInv_some_sub_X hmN ha hk p
        induction d (some p) with
        | zero => simp
        | succ r ih =>
          rw [pow_succ, pow_succ, show g_mid (some p) ^ r * g_mid (some p) -
              MvPowerSeries.X (some p) ^ r * MvPowerSeries.X (some p) =
            (g_mid (some p) ^ r - MvPowerSeries.X (some p) ^ r) * g_mid (some p) +
              MvPowerSeries.X (some p) ^ r * (g_mid (some p) - MvPowerSeries.X (some p)) by ring]
          exact (le_min ((ih.trans le_self_add).trans (MvPowerSeries.le_weightedOrder_mul _))
            ((hp1.trans le_add_self).trans (MvPowerSeries.le_weightedOrder_mul _))).trans
            (MvPowerSeries.min_weightedOrder_le_add _)
      have hfin : ∀ s : Finset (Fin (N - m)), (1 : ℕ∞) ≤
          ((∏ p ∈ s, g_mid (some p) ^ d (some p)) -
            ∏ p ∈ s, (MvPowerSeries.X (some p)) ^ d (some p)).weightedOrder
            (novikovWeight N m) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert q s hq ih =>
          rw [Finset.prod_insert hq, Finset.prod_insert hq, show
            g_mid (some q) ^ d (some q) * (∏ p ∈ s, g_mid (some p) ^ d (some p)) -
              MvPowerSeries.X (some q) ^ d (some q) *
                (∏ p ∈ s, MvPowerSeries.X (some p) ^ d (some p)) =
            (g_mid (some q) ^ d (some q) - MvPowerSeries.X (some q) ^ d (some q)) *
                (∏ p ∈ s, g_mid (some p) ^ d (some p)) +
              MvPowerSeries.X (some q) ^ d (some q) *
                ((∏ p ∈ s, g_mid (some p) ^ d (some p)) -
                  ∏ p ∈ s, MvPowerSeries.X (some p) ^ d (some p)) by ring]
          exact (le_min (((hp_pow q).trans le_self_add).trans
              (MvPowerSeries.le_weightedOrder_mul _))
            ((ih.trans le_add_self).trans (MvPowerSeries.le_weightedOrder_mul _))).trans
            (MvPowerSeries.min_weightedOrder_le_add _)
      exact hfin Finset.univ
    exact ((show (3 : ℕ∞) = 2 + 1 by decide).trans_le (add_le_add hXpow2 hsome_sub)).trans
      (MvPowerSeries.le_weightedOrder_mul _)
  refine (approxMirrorInv_le_weightedOrder_sub_iff 2).mp ?_ e he
  rw [show MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H - H =
    (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H - MvPowerSeries.subst g_mid H) +
      (MvPowerSeries.subst g_mid H - H) by ring]
  exact (le_min hd1 hd2).trans (MvPowerSeries.min_weightedOrder_le_add _)

/-- **Degree-$1$ inverse mirror coordinate identity**: every $Q^1$ coefficient of
`mirrorInvSubstMap a k hmN (some p)` is the negation of the corresponding $q^1$ coefficient of
`mirrorCoordSeries a k _ p`. -/
theorem coeff_mirrorInvSubstMap_some_of_none_eq_one {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (p : Fin (N - m))
    {e : MirrorVar N m →₀ ℕ} (he1 : e none = 1) :
    MvPowerSeries.coeff e (mirrorInvSubstMap a k hmN (some p)) =
      -MvPowerSeries.coeff e (mirrorCoordSeries a k (by omega) p) := by
  have hid := congrArg (MvPowerSeries.coeff e)
    (subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk (some p))
  have hhas := hasSubst_mirrorInvSubstMap a k hmN ha hk
  rw [show mirrorSubstMap a k hmN (some p) =
      MvPowerSeries.X (some p) + mirrorCoordTail a k (by omega) p by
      rw [mirrorSubstMap_some, mirrorCoordTail_def]; ring,
    MvPowerSeries.subst_add hhas, MvPowerSeries.subst_X hhas, map_add,
    subst_mirrorInvSubstMap_coeff_eq_of_le_one hmN ha hk
      (one_le_weightedOrder_mirrorCoordTail a k (by omega) ha hk p) (by omega)] at hid
  have hXp : (MvPowerSeries.coeff e : MvPowerSeries (MirrorVar N m) ℂ → ℂ)
      (MvPowerSeries.X (some p)) = 0 := by
    rw [MvPowerSeries.coeff_X, ite_eq_right]; intro h; rw [h] at he1; simp at he1
  simp only [mirrorCoordTail_def, map_sub] at hid
  linear_combination hid + 2 * hXp

private lemma mirrorExponent_one_some_lt_two_eq_zero {N m : ℕ} (hmN : m + 2 ≤ N)
    {n : Fin (N - m) → ℕ} (hn0 : n ⟨0, by omega⟩ = 0) (hn1 : n ⟨1, by omega⟩ = 0) :
    ∀ p : Fin (N - m), p.val < 2 → (mirrorExponent 1 n) (some p) = 0 := fun p hp2 ↦ by
  rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
  · rw [show p = ⟨0, by omega⟩ from Fin.ext hp0, mirrorExponent_some, hn0]
  · rw [show p = ⟨1, by omega⟩ from Fin.ext (show p.val = 1 by omega), mirrorExponent_some, hn1]

/-- **Degree-$1$ forward mirror coordinate coefficient formula**. -/
theorem coeff_mirrorCoordSeries_one_eq {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) {n : Fin (N - m) → ℕ} (hn0 : n ⟨0, by omega⟩ = 0)
    (hn1 : n ⟨1, by omega⟩ = 0) (p : Fin (N - m)) :
    MvPowerSeries.coeff (mirrorExponent 1 n) (mirrorCoordSeries a k (by omega) p) =
      (((∏ i : Fin N, (a i : ℂ)) / (∏ l : Fin m, (k l : ℂ))) *
        genusZeroVirtualConst a k (N - m - 1 - p.val) 0 1 n) / ((multiFactorial n : ℕ) : ℂ) := by
  rw [mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
    ite_eq_left (Or.inr (mirrorExponent_one_some_lt_two_eq_zero hmN hn0 hn1)),
    mirrorExponent_none, funext (mirrorExponent_some 1 n), mul_div_assoc]

/-- General degree-$d$ coefficient extraction for `mirrorCoordSeries` from a genus-$0$ virtual
structure constant value `w`. -/
theorem mirrorCoordSeries_coeff_of_genusZero {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hmN : m + 1 ≤ N) (p : Fin (N - m)) {d : ℕ} {n : Fin (N - m) → ℕ}
    (hn : ∀ q : Fin (N - m), q.val < 2 → n q = 0) {w val : ℂ}
    (hw : genusZeroVirtualConst a k (N - m - 1 - p.val) 0 d n = w)
    (hval : ((∏ i : Fin N, (a i : ℂ)) / (∏ l : Fin m, (k l : ℂ))) *
      (w / ((multiFactorial n : ℕ) : ℂ)) = val) :
    MvPowerSeries.coeff (mirrorExponent d n) (mirrorCoordSeries a k hmN p) = val := by
  have hfn : (fun q ↦ (mirrorExponent d n) (some q)) = n := funext (mirrorExponent_some d n)
  have hlt2 : ∀ q : Fin (N - m), q.val < 2 → (mirrorExponent d n) (some q) = 0 := fun q hq ↦ by
    rw [mirrorExponent_some]; exact hn q hq
  rw [mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
    ite_eq_left (Or.inr hlt2), mirrorExponent_none, hfn, hw, hval]

/-- **General degree-$1$ formula for `mirrorGWOne`**. -/
theorem mirrorGWOne_one_eq {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) {n : Fin (N - m) → ℕ}
    (hn0 : n ⟨0, by omega⟩ = 0) (hn1 : n ⟨1, by omega⟩ = 0) :
    mirrorGWOne a k hmN 1 n = ellipticVirtualConst a k 1 n -
      (genusOneDegreeZeroConst a k : ℂ) * (((∏ i : Fin N, (a i : ℂ)) / (∏ l : Fin m, (k l : ℂ))) *
        genusZeroVirtualConst a k (N - m - 2) 0 1 n) := by
  let p₁ : Fin (N - m) := ⟨1, by omega⟩
  let c₀ : ℂ := (genusOneDegreeZeroConst a k : ℂ)
  let H : MvPowerSeries (MirrorVar N m) ℂ :=
    ellipticBSeries a k hmN - c₀ • MvPowerSeries.X (some p₁)
  have hH_ord : 1 ≤ H.weightedOrder (novikovWeight N m) := by
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
    rw [novikovWeight_eq_none, Nat.lt_one_iff] at he
    simp only [H, map_sub, MvPowerSeries.coeff_smul, coeff_ellipticBSeries, ite_eq_left he, c₀, p₁,
      MvPowerSeries.coeff_X]
    split_ifs <;> ring
  have hhas := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hsub : MvPowerSeries.coeff (mirrorExponent 1 n) (mirrorEllipticASeries a k hmN) =
      c₀ * MvPowerSeries.coeff (mirrorExponent 1 n) (mirrorInvSubstMap a k hmN (some p₁)) +
        MvPowerSeries.coeff (mirrorExponent 1 n) H := by
    rw [mirrorEllipticASeries_def,
      show ellipticBSeries a k hmN = c₀ • MvPowerSeries.X (some p₁) + H by dsimp [H]; ring,
      MvPowerSeries.subst_add hhas, MvPowerSeries.subst_smul hhas, MvPowerSeries.subst_X hhas,
      map_add, MvPowerSeries.coeff_smul,
      subst_mirrorInvSubstMap_coeff_eq_of_le_one hmN ha hk hH_ord (by simp)]
  have hXp : (MvPowerSeries.coeff (mirrorExponent 1 n) : MvPowerSeries (MirrorVar N m) ℂ → ℂ)
      (MvPowerSeries.X (some p₁)) = 0 := by
    rw [MvPowerSeries.coeff_X, ite_eq_right]; intro h; have := congrArg (· none) h; simp at this
  have hsn : stripZeroOne n = n := by
    ext p; rw [stripZeroOne_apply]; split_ifs with hp
    · rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
      · exact (show p = ⟨0, by omega⟩ from Fin.ext hp0) ▸ hn0.symm
      · exact (show p = ⟨1, by omega⟩ from Fin.ext (show p.val = 1 by omega)) ▸ hn1.symm
    · rfl
  have hH_val : MvPowerSeries.coeff (mirrorExponent 1 n) H =
      ellipticVirtualConst a k 1 n / ((multiFactorial n : ℕ) : ℂ) := by
    have hfn : (fun p ↦ (mirrorExponent 1 n) (some p)) = n := funext (mirrorExponent_some 1 n)
    rw [show MvPowerSeries.coeff (mirrorExponent 1 n) H =
      MvPowerSeries.coeff (mirrorExponent 1 n) (ellipticBSeries a k hmN) -
        c₀ * MvPowerSeries.coeff (mirrorExponent 1 n) (MvPowerSeries.X (some p₁)) by
        dsimp [H]; rw [map_sub, MvPowerSeries.coeff_smul],
      hXp, mul_zero, sub_zero, coeff_ellipticBSeries, mirrorExponent_none,
      ite_eq_right one_ne_zero, mirrorExponent_some, mirrorExponent_some,
      ite_eq_left ⟨hn0, hn1⟩, hfn, hsn]
  have hfac : ((multiFactorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_pos n).ne'
  rw [mirrorGWOne_def, hsub, coeff_mirrorInvSubstMap_some_of_none_eq_one a k hmN ha hk p₁ (by simp),
    coeff_mirrorCoordSeries_one_eq a k hmN hn0 hn1 p₁,
    show N - m - 1 - p₁.val = N - m - 2 by dsimp [p₁]; omega, hH_val]
  field_simp [hfac]; ring

/-- **Unified degree-$1$ formula for `mirrorGWZero`**. -/
theorem mirrorGWZero_one_eq {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (α β : ℕ)
    {n : Fin (N - m) → ℕ} (hn0 : n ⟨0, by omega⟩ = 0) (hn1 : n ⟨1, by omega⟩ = 0) :
    mirrorGWZero a k hmN α β 1 n =
      genusZeroVirtualConst a k α β 1 n -
        if α + β ≤ N - m - 1 then genusZeroVirtualConst a k (α + β) 0 1 n else 0 := by
  let κ : ℂ := (∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))
  let P₀ : MvPowerSeries (MirrorVar N m) ℂ :=
    if hle : α + β ≤ N - m - 1 then
      κ • MvPowerSeries.X (some ⟨N - m - 1 - (α + β), by omega⟩)
    else 0
  let H : MvPowerSeries (MirrorVar N m) ℂ := perturbedTwoPointB a k α β - P₀
  have hH_ord : 1 ≤ H.weightedOrder (novikovWeight N m) := by
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
    rw [novikovWeight_eq_none, Nat.lt_one_iff] at he
    simp only [H, map_sub, perturbedTwoPointB_classical_sum a k α β e he, P₀]
    by_cases hle : α + β ≤ N - m - 1
    · rw [dite_eq_left hle, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X]
      let c₀ : Fin (N - m) := ⟨N - m - 1 - (α + β), by omega⟩
      by_cases hec : e = Finsupp.single (some c₀) 1
      · have hex : ∃ c : Fin (N - m), (fun p ↦ e (some p)) = Pi.single c 1 ∧
            α + β + c.val = N - m - 1 :=
          ⟨c₀, by ext p; rw [hec]; by_cases hp : p = c₀ <;> simp [hp], by dsimp [c₀]; omega⟩
        rw [ite_eq_left hex, ite_eq_left hec]; dsimp [κ]; ring
      · rw [ite_eq_right hec, mul_zero, sub_zero, ite_eq_right]
        rintro ⟨c, hc, hsum⟩; apply hec
        have hc_eq : c = c₀ := Fin.ext (by dsimp [c₀]; omega)
        subst hc_eq; ext (_ | p); · simp [he]
        · rw [congr_fun hc p]; by_cases hp : p = c₀ <;> simp [hp]
    · rw [dite_eq_right hle, map_zero, sub_zero, ite_eq_right]; rintro ⟨c, _, hsum⟩; omega
  have hhas := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hlt2 := mirrorExponent_one_some_lt_two_eq_zero hmN hn0 hn1
  have hfn : (fun p ↦ (mirrorExponent 1 n) (some p)) = n := funext (mirrorExponent_some 1 n)
  have hP0_0 : MvPowerSeries.coeff (mirrorExponent 1 n) P₀ = 0 := by
    dsimp only [P₀]; split_ifs with hle
    · rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X, ite_eq_right, mul_zero]
      intro h; have := congrArg (· none) h; simp at this
    · rfl
  have hH_val : MvPowerSeries.coeff (mirrorExponent 1 n) H =
      genusZeroVirtualConst a k α β 1 n / ((multiFactorial n : ℕ) : ℂ) := by
    rw [show MvPowerSeries.coeff (mirrorExponent 1 n) H = _ - _ from map_sub _ _ _, hP0_0, sub_zero,
      coeff_perturbedTwoPointB, ite_eq_left (Or.inr hlt2), mirrorExponent_none, hfn]
  have hfac : ((multiFactorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_pos n).ne'
  have hpa : (∏ i : Fin N, (a i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by have := ha i; omega)
  have hpk : (∏ l : Fin m, (k l : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (by have := hk l; omega)
  rw [mirrorGWZero_def, mirrorGenusZeroTwoPointSeries_def,
    show perturbedTwoPointB a k α β = P₀ + H by dsimp [H]; ring, MvPowerSeries.subst_add hhas,
    map_add, subst_mirrorInvSubstMap_coeff_eq_of_le_one hmN ha hk hH_ord (by simp), hH_val]
  by_cases hle : α + β ≤ N - m - 1
  · let c₀ : Fin (N - m) := ⟨N - m - 1 - (α + β), by omega⟩
    rw [ite_eq_left hle, show P₀ = κ • MvPowerSeries.X (some c₀) from dite_eq_left hle,
      MvPowerSeries.subst_smul hhas, MvPowerSeries.subst_X hhas, MvPowerSeries.coeff_smul,
      coeff_mirrorInvSubstMap_some_of_none_eq_one a k hmN ha hk c₀ (by simp),
      mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
      ite_eq_left (Or.inr hlt2), mirrorExponent_none, hfn,
      show N - m - 1 - c₀.val = α + β by dsimp [c₀]; omega]
    dsimp [κ]; field_simp [hfac, hpa, hpk]; ring
  · rw [ite_eq_right hle, show P₀ = 0 from dite_eq_right hle,
      show MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (0 : MvPowerSeries (MirrorVar N m) ℂ) = 0
        from by rw [← MvPowerSeries.substAlgHom_apply hhas, map_zero],
      map_zero, zero_add, sub_zero]
    field_simp [hfac]

/-- Degree-$1$ `mirrorGWZero` formula above the classical range ($N - m - 1 < \alpha + \beta$). -/
theorem mirrorGWZero_one_eq_of_gt {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) {α β : ℕ} (hgt : N - m - 1 < α + β)
    {n : Fin (N - m) → ℕ} (hn0 : n ⟨0, by omega⟩ = 0) (hn1 : n ⟨1, by omega⟩ = 0) :
    mirrorGWZero a k hmN α β 1 n = genusZeroVirtualConst a k α β 1 n := by
  rw [mirrorGWZero_one_eq a k hmN ha hk α β hn0 hn1, ite_eq_right (by omega), sub_zero]

/-- Degree-$1$ `mirrorGWZero` formula inside the classical range
($\alpha + \beta \le N - m - 1$). -/
theorem mirrorGWZero_one_eq_of_le {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) {α β : ℕ} (hle : α + β ≤ N - m - 1)
    {n : Fin (N - m) → ℕ} (hn0 : n ⟨0, by omega⟩ = 0) (hn1 : n ⟨1, by omega⟩ = 0) :
    mirrorGWZero a k hmN α β 1 n =
      genusZeroVirtualConst a k α β 1 n - genusZeroVirtualConst a k (α + β) 0 1 n := by
  rw [mirrorGWZero_one_eq a k hmN ha hk α β hn0 hn1, ite_eq_left hle]

/-- **General Calabi–Yau degree-$2$ mirror inversion and Gromov–Witten extraction** for any
Calabi–Yau weighted complete intersection ($m + 2 \le N$, covering both K3 surfaces $N - m = 3$ and
Calabi–Yau threefolds $N - m = 4$). -/
theorem calabiYau_small_mirror_d2 {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hmN : m + 2 ≤ N) (hcy : IsCalabiYauWCI a k) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    {c₁ c₂ w₁ w₂ : ℂ}
    (hc₁ : MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorCoordSeries a k (by omega) ⟨1, by omega⟩) = c₁)
    (hc₂ : MvPowerSeries.coeff (mirrorExponent 2 0)
        (mirrorCoordSeries a k (by omega) ⟨1, by omega⟩) = c₂)
    (hw₁ : ellipticVirtualConst a k 1 0 = w₁) (hw₂ : ellipticVirtualConst a k 2 0 = w₂) :
    let p₁ : Fin (N - m) := ⟨1, by omega⟩
    let c₀ : ℂ := (genusOneDegreeZeroConst a k : ℂ)
    MvPowerSeries.coeff (mirrorExponent 2 0) (mirrorInvSubstMap a k hmN none) = -c₁ ∧
    MvPowerSeries.coeff (mirrorExponent 2 0) (mirrorInvSubstMap a k hmN (some p₁)) = c₁ ^ 2 - c₂ ∧
    mirrorGWOne a k hmN 2 0 = w₂ - c₁ * w₁ + c₀ * (c₁ ^ 2 - c₂) ∧
    (N - m = 4 → mirrorGWZero a k hmN 1 1 2 0 = genusZeroVirtualConst a k 1 1 2 0 -
      c₁ * genusZeroVirtualConst a k 1 1 1 0 +
      ((∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))) * (c₁ ^ 2 - c₂)) := by
  intro p₁ c₀
  have hfc0 : firstChernCoeff a k = 0 := (firstChernCoeff_eq_zero_iff a k).mpr hcy
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hinv_none1 := one_le_weightedOrder_mirrorInv_none hmN ha hk
  have hmon1 : (MvPolynomial.X (none : MirrorVar N m) : MvPolynomial (MirrorVar N m) ℂ) =
      MvPolynomial.monomial (mirrorExponent 1 0) 1 := by
    rw [MvPolynomial.X]
    refine congrArg (fun u ↦ MvPolynomial.monomial u (1 : ℂ)) ?_
    ext v; cases v with
    | none => simp [mirrorExponent_none]
    | some _ => simp [mirrorExponent_some]
  have hmon2 : (MvPolynomial.X (none : MirrorVar N m) : MvPolynomial (MirrorVar N m) ℂ) ^ 2 =
      MvPolynomial.monomial (mirrorExponent 2 0) 1 := by
    rw [pow_two, hmon1, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun u ↦ MvPolynomial.monomial u (1 : ℂ)) ?_
    ext v; cases v with
    | none => simp [mirrorExponent_none]
    | some _ => simp [mirrorExponent_some]
  have hne12 : mirrorExponent (N := N) (m := m) 1 0 ≠ mirrorExponent 2 0 :=
    fun h ↦ by have := congrArg (· none) h; simp at this
  have hpoly_coeff : ∀ (a₀ b₁ b₂ : ℂ) (e : MirrorVar N m →₀ ℕ),
      (MvPolynomial.C a₀ * MvPolynomial.X (some p₁) + MvPolynomial.C b₁ * MvPolynomial.X none +
        MvPolynomial.C b₂ * MvPolynomial.X none ^ 2).coeff e =
      (if Finsupp.single (some p₁) 1 = e then a₀ else 0) +
        (if mirrorExponent 1 0 = e then b₁ else 0) +
        (if mirrorExponent 2 0 = e then b₂ else 0) := fun a₀ b₁ b₂ e ↦ by
    rw [hmon2, hmon1, MvPolynomial.X]
    simp [MvPolynomial.coeff_C_mul]
  have hcy_zero_exp : ∀ {e : MirrorVar N m →₀ ℕ}, e ≠ mirrorExponent (e none) 0 →
      (∀ p : Fin (N - m), p.val < 2 → e (some p) = 0) →
      ∑ p : Fin (N - m), (e (some p) : ℤ) * ((p.val : ℤ) - 1) ≠ 0 := by
    intro e hez hlt2 hsum0
    have hnn : ∀ p : Fin (N - m), 0 ≤ (e (some p) : ℤ) * ((p.val : ℤ) - 1) := fun p ↦ by
      rcases lt_or_ge p.val 2 with hp | hp
      · rw [hlt2 p hp]; simp
      · exact mul_nonneg (Nat.cast_nonneg _) (by omega)
    apply hez; conv_lhs => rw [eq_mirrorExponent e]
    congr 1; funext p
    rcases lt_or_ge p.val 2 with hp | hp
    · exact hlt2 p hp
    · have := Finset.single_le_sum (fun q _ ↦ hnn q) (Finset.mem_univ p); have := hnn p
      rcases mul_eq_zero.mp (by omega : (e (some p) : ℤ) * ((p.val : ℤ) - 1) = 0) with hep | _
      · exact_mod_cast hep
      · omega
  let P_tail : MvPolynomial (MirrorVar N m) ℂ :=
    MvPolynomial.C c₁ * MvPolynomial.X none + MvPolynomial.C c₂ * MvPolynomial.X none ^ 2
  have htail_coeff : ∀ e : MirrorVar N m →₀ ℕ, e none ≤ 2 →
      MvPowerSeries.coeff e (mirrorCoordTail a k (by omega) p₁) = P_tail.coeff e := by
    intro e he
    have hPt : P_tail.coeff e = (if mirrorExponent 1 0 = e then c₁ else 0) +
        (if mirrorExponent 2 0 = e then c₂ else 0) := by
      dsimp only [P_tail]; rw [hmon2, hmon1]; simp [MvPolynomial.coeff_C_mul]
    rw [hPt]
    rcases eq_or_ne (e none) 0 with he0 | he_pos
    · rw [coeff_eq_zero_of_novikov_lt (one_le_weightedOrder_mirrorCoordTail a k (by omega) ha hk p₁)
        (by omega : e none < 1),
        ite_eq_right (fun h ↦ by have := congrArg (· none) h; simp [he0] at this),
        ite_eq_right (fun h ↦ by have := congrArg (· none) h; simp [he0] at this), add_zero]
    · have hXp : (MvPowerSeries.coeff e : MvPowerSeries (MirrorVar N m) ℂ → ℂ)
          (MvPowerSeries.X (some p₁)) = 0 := by
        rw [MvPowerSeries.coeff_X, ite_eq_right]; intro h; rw [h] at he_pos; simp at he_pos
      rw [mirrorCoordTail_def, map_sub, hXp, sub_zero]
      by_cases hez : e = mirrorExponent (e none) 0
      · rcases (by omega : e none = 1 ∨ e none = 2) with hd1 | hd2
        · rw [hez, hd1, hc₁, ite_eq_left rfl, ite_eq_right hne12.symm, add_zero]
        · rw [hez, hd2, hc₂, ite_eq_right hne12, ite_eq_left rfl, zero_add]
      · rw [ite_eq_right (fun h ↦ hez (by rw [← h]; simp)),
          ite_eq_right (fun h ↦ hez (by rw [← h]; simp)), add_zero, mirrorCoordSeries_def,
          MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB]
        by_cases hlt2 : ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0
        · rw [ite_eq_left (Or.inr hlt2), genusZeroVirtualConst_eq_zero_of_not_sel ha (by omega),
            zero_div, mul_zero]
          rw [hfc0]; intro hs; exact hcy_zero_exp hez hlt2 (by dsimp [p₁] at hs; omega)
        · rw [ite_eq_right (fun h ↦ h.elim he_pos hlt2), mul_zero]
  let q_inv := mirrorInvSubstMap a k hmN none
  let x1_inv := mirrorInvSubstMap a k hmN (some p₁)
  have hnov_ord2 := approxMirrorInv_mirrorNovikov_trunc a k hmN ha hk 2 P_tail
    (fun e he ↦ htail_coeff e (by omega))
  let P_nov : MvPolynomial (MirrorVar N m) ℂ :=
    MvPolynomial.X none + MvPolynomial.C c₁ * MvPolynomial.X none ^ 2
  have hnov_diff : (3 : ℕ∞) ≤ (mirrorSubstMap a k hmN none -
      (P_nov : MvPowerSeries (MirrorVar N m) ℂ)).weightedOrder (novikovWeight N m) := by
    let Q_exp : MvPolynomial (MirrorVar N m) ℂ :=
      MvPolynomial.X none * ∑ r ∈ Finset.range 2, MvPolynomial.C ((r.factorial : ℂ)⁻¹) * P_tail ^ r
    have hrem : Q_exp - P_nov = MvPolynomial.X none ^ 3 * MvPolynomial.C c₂ := by
      simp [Q_exp, Finset.sum_range_succ, P_tail, P_nov]; ring
    have hrem_ord : (3 : ℕ∞) ≤ ((Q_exp : MvPowerSeries (MirrorVar N m) ℂ) -
        (P_nov : MvPowerSeries (MirrorVar N m) ℂ)).weightedOrder (novikovWeight N m) :=
      (approxMirrorInv_le_weightedOrder_sub_iff 2).mpr fun e he ↦ by
        rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, ← sub_eq_zero, ← MvPolynomial.coeff_sub]
        exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow hrem (by omega)
    rw [show mirrorSubstMap a k hmN none - (P_nov : MvPowerSeries (MirrorVar N m) ℂ) =
      (mirrorSubstMap a k hmN none - (Q_exp : MvPowerSeries (MirrorVar N m) ℂ)) +
        ((Q_exp : MvPowerSeries (MirrorVar N m) ℂ) - (P_nov : MvPowerSeries (MirrorVar N m) ℂ))
        by ring]
    exact (le_min hnov_ord2 hrem_ord).trans (MvPowerSeries.min_weightedOrder_le_add _)
  have hq_eq : (3 : ℕ∞) ≤
      ((q_inv + c₁ • q_inv ^ 2) - MvPowerSeries.X none).weightedOrder (novikovWeight N m) := by
    have hsub := approxMirrorInv_weightedOrder_subst_of_novikov 3 hhas_inv hinv_none1 hnov_diff
    rw [MvPowerSeries.subst_sub hhas_inv, subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk none]
      at hsub
    have hP : MvPowerSeries.subst (mirrorInvSubstMap a k hmN)
        (P_nov : MvPowerSeries (MirrorVar N m) ℂ) = q_inv + c₁ • q_inv ^ 2 := by
      simp [P_nov, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
        MvPolynomial.coe_X, MvPolynomial.coe_C, MvPowerSeries.subst_add hhas_inv,
        MvPowerSeries.subst_mul hhas_inv, MvPowerSeries.subst_pow hhas_inv,
        MvPowerSeries.subst_X hhas_inv, MvPowerSeries.smul_eq_C_mul, q_inv]
    rw [hP, show MvPowerSeries.X none - (q_inv + c₁ • q_inv ^ 2) =
      -((q_inv + c₁ • q_inv ^ 2) - MvPowerSeries.X none) by ring,
      MvPowerSeries.weightedOrder_neg] at hsub
    exact hsub
  have hq_sq_mod3 : (3 : ℕ∞) ≤
      (q_inv ^ 2 - MvPowerSeries.X none ^ 2).weightedOrder (novikovWeight N m) := by
    rw [show q_inv ^ 2 - MvPowerSeries.X none ^ 2 =
      (q_inv - MvPowerSeries.X none) * (q_inv + MvPowerSeries.X none) by ring]
    exact (add_le_add (two_le_weightedOrder_mirrorInv_none_sub_X hmN ha hk)
      ((le_min hinv_none1 one_le_weightedOrder_X_none).trans
        (MvPowerSeries.min_weightedOrder_le_add _))).trans (MvPowerSeries.le_weightedOrder_mul _)
  have hq2_c2 : MvPowerSeries.coeff (mirrorExponent 2 0) (q_inv ^ 2) = 1 := by
    rw [(approxMirrorInv_le_weightedOrder_sub_iff 2).mp hq_sq_mod3 (mirrorExponent 2 0) (by simp),
      ← MvPolynomial.coe_X, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe, hmon2,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have hq_c2 : MvPowerSeries.coeff (mirrorExponent 2 0) q_inv = -c₁ := by
    have h0 := coeff_eq_zero_of_novikov_lt hq_eq (by simp : (mirrorExponent 2 0) none < 3)
    have hXn : MvPowerSeries.coeff (mirrorExponent 2 0)
        (MvPowerSeries.X none : MvPowerSeries (MirrorVar N m) ℂ) = 0 := by
      rw [MvPowerSeries.coeff_X, ite_eq_right]; intro h; have := congrArg (· none) h; simp at this
    simp only [map_sub, map_add, MvPowerSeries.coeff_smul, hq2_c2, hXn] at h0
    linear_combination h0
  have hx1_c2 : MvPowerSeries.coeff (mirrorExponent 2 0) x1_inv = c₁ ^ 2 - c₂ := by
    have hp1_fwd : (3 : ℕ∞) ≤ (mirrorSubstMap a k hmN (some p₁) -
        (MvPowerSeries.X (some p₁) + (P_tail : MvPowerSeries (MirrorVar N m) ℂ))).weightedOrder
        (novikovWeight N m) := by
      rw [mirrorSubstMap_some, show mirrorCoordSeries a k (by omega) p₁ - _ =
        mirrorCoordTail a k (by omega) p₁ - (P_tail : MvPowerSeries (MirrorVar N m) ℂ) by
          rw [mirrorCoordTail_def]; ring]
      exact (approxMirrorInv_le_weightedOrder_sub_iff 2).mpr fun e he ↦ by
        rw [MvPolynomial.coeff_coe]; exact htail_coeff e he
    have hsub := approxMirrorInv_weightedOrder_subst_of_novikov 3 hhas_inv hinv_none1 hp1_fwd
    rw [MvPowerSeries.subst_sub hhas_inv,
      subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk (some p₁)] at hsub
    have hPt : MvPowerSeries.subst (mirrorInvSubstMap a k hmN)
        (MvPowerSeries.X (some p₁) + (P_tail : MvPowerSeries (MirrorVar N m) ℂ)) =
        x1_inv + c₁ • q_inv + c₂ • q_inv ^ 2 := by
      simp [P_tail, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
        MvPolynomial.coe_X, MvPolynomial.coe_C, MvPowerSeries.subst_add hhas_inv,
        MvPowerSeries.subst_mul hhas_inv, MvPowerSeries.subst_pow hhas_inv,
        MvPowerSeries.subst_X hhas_inv, MvPowerSeries.smul_eq_C_mul, x1_inv, q_inv, add_assoc]
    rw [hPt] at hsub
    have h0 := coeff_eq_zero_of_novikov_lt hsub (by simp : (mirrorExponent 2 0) none < 3)
    have hXp : (MvPowerSeries.coeff (mirrorExponent 2 0) : MvPowerSeries (MirrorVar N m) ℂ → ℂ)
        (MvPowerSeries.X (some p₁)) = 0 := by
      rw [MvPowerSeries.coeff_X, ite_eq_right]; intro h; have := congrArg (· none) h; simp at this
    rw [map_sub, map_add, map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul, hXp,
      hq_c2, hq2_c2] at h0
    linear_combination -h0
  have heval_lin : ∀ {G : MvPowerSeries (MirrorVar N m) ℂ} {a₀ b₁ b₂ : ℂ},
      (∀ e : MirrorVar N m →₀ ℕ, e none ≤ 2 → MvPowerSeries.coeff e G =
        (MvPolynomial.C a₀ * MvPolynomial.X (some p₁) + MvPolynomial.C b₁ * MvPolynomial.X none +
          MvPolynomial.C b₂ * MvPolynomial.X none ^ 2).coeff e) →
      MvPowerSeries.coeff (mirrorExponent 2 0)
        (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G) =
        b₂ - c₁ * b₁ + a₀ * (c₁ ^ 2 - c₂) := by
    intro G a₀ b₁ b₂ hG
    let P_G : MvPolynomial (MirrorVar N m) ℂ :=
      MvPolynomial.C a₀ * MvPolynomial.X (some p₁) + MvPolynomial.C b₁ * MvPolynomial.X none +
        MvPolynomial.C b₂ * MvPolynomial.X none ^ 2
    have hsub := approxMirrorInv_weightedOrder_subst_of_novikov 3 hhas_inv hinv_none1
      ((approxMirrorInv_le_weightedOrder_sub_iff 2).mpr fun e he ↦
        (hG e he).trans (MvPolynomial.coeff_coe P_G e).symm)
    rw [MvPowerSeries.subst_sub hhas_inv] at hsub
    have hPG : MvPowerSeries.subst (mirrorInvSubstMap a k hmN)
        (P_G : MvPowerSeries (MirrorVar N m) ℂ) = a₀ • x1_inv + b₁ • q_inv + b₂ • q_inv ^ 2 := by
      simp [P_G, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
        MvPolynomial.coe_X, MvPolynomial.coe_C, MvPowerSeries.subst_add hhas_inv,
        MvPowerSeries.subst_mul hhas_inv, MvPowerSeries.subst_pow hhas_inv,
        MvPowerSeries.subst_X hhas_inv, MvPowerSeries.smul_eq_C_mul, x1_inv, q_inv]
    rw [hPG] at hsub
    rw [(approxMirrorInv_le_weightedOrder_sub_iff 2).mp hsub (mirrorExponent 2 0) (by simp)]
    rw [map_add, map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_smul, hx1_c2, hq_c2, hq2_c2]; ring
  have hs0 : stripZeroOne (0 : Fin (N - m) → ℕ) = 0 := by ext p; simp [stripZeroOne_apply]
  have hfn0 : ∀ d : ℕ, (fun p : Fin (N - m) ↦ (mirrorExponent d 0) (some p)) = 0 := fun d ↦
    funext fun p ↦ mirrorExponent_some d 0 p
  have hgw1 : mirrorGWOne a k hmN 2 0 = w₂ - c₁ * w₁ + c₀ * (c₁ ^ 2 - c₂) := by
    rw [mirrorGWOne_def, mirrorEllipticASeries_def, multiFactorial_zero, Nat.cast_one, one_mul]
    refine heval_lin fun e he ↦ ?_
    rw [coeff_ellipticBSeries, hpoly_coeff]
    rcases eq_or_ne (e none) 0 with he0 | he_pos
    · have hne1 : mirrorExponent 1 0 ≠ e := fun h ↦ by
        have := congrArg (· none) h; simp [he0] at this
      have hne2 : mirrorExponent 2 0 ≠ e := fun h ↦ by
        have := congrArg (· none) h; simp [he0] at this
      rw [ite_eq_left he0, ite_eq_right hne1, ite_eq_right hne2, add_zero, add_zero]
      by_cases hep : e = Finsupp.single (some p₁) 1
      · subst hep; simp [c₀, p₁]
      · rw [ite_eq_right hep, ite_eq_right (Ne.symm hep)]
    · have hnep : Finsupp.single (some p₁) 1 ≠ e := fun h ↦ he_pos (by rw [← h]; simp)
      rw [ite_eq_right he_pos, ite_eq_right hnep, zero_add]
      by_cases hez : e = mirrorExponent (e none) 0
      · rcases (by omega : e none = 1 ∨ e none = 2) with hd1 | hd2
        · rw [hez, hd1, mirrorExponent_none, hfn0 1, mirrorExponent_some, mirrorExponent_some,
            ite_eq_left ⟨rfl, rfl⟩, hs0, multiFactorial_zero, Nat.cast_one, div_one, hw₁,
            ite_eq_left rfl, ite_eq_right hne12.symm, add_zero]
        · rw [hez, hd2, mirrorExponent_none, hfn0 2, mirrorExponent_some, mirrorExponent_some,
            ite_eq_left ⟨rfl, rfl⟩, hs0, multiFactorial_zero, Nat.cast_one, div_one, hw₂,
            ite_eq_right hne12, ite_eq_left rfl, zero_add]
      · have hne1 : mirrorExponent 1 0 ≠ e := fun h ↦ hez (by rw [← h]; simp)
        have hne2 : mirrorExponent 2 0 ≠ e := fun h ↦ hez (by rw [← h]; simp)
        rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
        by_cases h01 : e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0
        · rw [ite_eq_left h01, ellipticVirtualConst_eq_zero_of_not_sel (by omega) (by omega) ha hk,
            zero_div]
          intro hsel
          have hn2 := eq_zero_of_satisfiesGWSelectionRule_one_isCalabiYau hcy (by omega)
            (by simp [stripZeroOne_apply]) hsel
          apply hez; conv_lhs => rw [eq_mirrorExponent e]
          congr 1; funext p
          rcases lt_or_ge p.val 2 with hp | hp
          · rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
            · exact (show p = ⟨0, by omega⟩ from Fin.ext hp0) ▸ h01.1
            · exact (show p = ⟨1, by omega⟩ from Fin.ext (show p.val = 1 by omega)) ▸ h01.2
          · simpa [stripZeroOne_apply, show ¬ p.val < 2 by omega] using hn2 p hp
        · rw [ite_eq_right h01]
  refine ⟨hq_c2, hx1_c2, hgw1, fun hNm4 ↦ ?_⟩
  rw [mirrorGWZero_def, mirrorGenusZeroTwoPointSeries_def, multiFactorial_zero, Nat.cast_one,
    one_mul]
  refine heval_lin fun e he ↦ ?_
  rw [hpoly_coeff]
  rcases eq_or_ne (e none) 0 with he0 | he_pos
  · have hne1 : mirrorExponent 1 0 ≠ e := fun h ↦ by
      have := congrArg (· none) h; simp [he0] at this
    have hne2 : mirrorExponent 2 0 ≠ e := fun h ↦ by
      have := congrArg (· none) h; simp [he0] at this
    rw [perturbedTwoPointB_classical_sum a k 1 1 e he0, ite_eq_right hne1, ite_eq_right hne2,
      add_zero, add_zero]
    by_cases hep : e = Finsupp.single (some p₁) 1
    · have hex : ∃ c : Fin (N - m), (fun p ↦ e (some p)) = Pi.single c 1 ∧
          1 + 1 + c.val = N - m - 1 :=
        ⟨p₁, by ext p; rw [hep]; by_cases hp : p = p₁ <;> simp [hp], by dsimp [p₁]; omega⟩
      rw [ite_eq_left hex, ite_eq_left hep.symm]
    · rw [ite_eq_right (Ne.symm hep), ite_eq_right]
      rintro ⟨c, hc, hsum⟩; apply hep
      have hc1' : c = p₁ := Fin.ext (by dsimp [p₁]; omega)
      subst hc1'; ext (_ | p); · simp [he0]
      · rw [congr_fun hc p]; by_cases hp : p = p₁ <;> simp [hp]
  · have hnep : Finsupp.single (some p₁) 1 ≠ e := fun h ↦ he_pos (by rw [← h]; simp)
    rw [coeff_perturbedTwoPointB, ite_eq_right hnep, zero_add]
    by_cases hez : e = mirrorExponent (e none) 0
    · rcases (by omega : e none = 1 ∨ e none = 2) with hd1 | hd2
      · have hor1 : 1 = 0 ∨ ∀ p : Fin (N - m), p.val < 2 → (mirrorExponent 1 0) (some p) = 0 :=
          Or.inr fun p _ ↦ mirrorExponent_some 1 0 p
        rw [hez, hd1, mirrorExponent_none, hfn0 1, ite_eq_left hor1, multiFactorial_zero,
          Nat.cast_one, div_one, ite_eq_left rfl, ite_eq_right hne12.symm, add_zero]
      · have hor2 : 2 = 0 ∨ ∀ p : Fin (N - m), p.val < 2 → (mirrorExponent 2 0) (some p) = 0 :=
          Or.inr fun p _ ↦ mirrorExponent_some 2 0 p
        rw [hez, hd2, mirrorExponent_none, hfn0 2, ite_eq_left hor2, multiFactorial_zero,
          Nat.cast_one, div_one, ite_eq_right hne12, ite_eq_left rfl, zero_add]
    · have hne1 : mirrorExponent 1 0 ≠ e := fun h ↦ hez (by rw [← h]; simp)
      have hne2 : mirrorExponent 2 0 ≠ e := fun h ↦ hez (by rw [← h]; simp)
      rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
      by_cases hlt2 : ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0
      · rw [ite_eq_left (Or.inr hlt2), genusZeroVirtualConst_eq_zero_of_not_sel ha (by omega),
          zero_div]
        rw [hfc0]; intro hs; exact hcy_zero_exp hez hlt2 (by omega)
      · rw [ite_eq_right (fun h ↦ h.elim he_pos hlt2)]

end

end Papers.arxiv_2504_14273
