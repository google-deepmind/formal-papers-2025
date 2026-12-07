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


public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Yukawa
public import Papers.arxiv_2504_14273.GenusZeroMirrorSeries

import Mathlib.Tactic.FieldSimp

/-!
# Constructive Mirror-Map Inversion, Conjecture 3.1, and Rational Curve Counts

This module formalizes under standard Lean axioms the constructive two-sided formal power-series
inverse `mirrorInvSubstMap` of the mirror substitution `mirrorSubstMap`, Conjecture 3.1 (genus-$0$
mirror identity) together with its two-way equivalence and unconditional satisfiability by
`mirrorGWZero`, and the Calabi–Yau rational curve divisor-sum identity via
`AlgebraicGeometry.gwToGopakumarVafa`.

## Main declarations

- **Constructive mirror-map inversion**: `mirrorInvStepNone`, `mirrorInvApprox`,
  `mirrorInvSubstMap`, `mirrorInvSubstMap_coeff_eq_approx`, `hasSubst_mirrorInvSubstMap`,
  `subst_mirrorInvSubstMap_mirrorSubstMap`, `subst_mirrorSubstMap_mirrorInvSubstMap`,
  `mirrorInvSubstMap_coeff_eq_of_mod_novikov`, `coeff_mirrorInvSubstMap_none_eq_zero_of_lt_two`,
  `coeff_mirrorInvSubstMap_some_sub_X_eq_zero_of_lt_two`.
- **Genus-$0$ mirror identity and rational curve counts**: `mirrorGenusZeroTwoPointSeries`,
  `mirrorGWZero`, `perturbedTwoPointA`, `GenusZeroMirrorIdentity`, `genusZeroMirrorIdentity_def`,
  `gwZero_stripZeroOne_eq_mirrorGWZero_of_mirrorIdentity`, `perturbedTwoPointA_mirrorGWZero`,
  `genusZeroMirrorIdentity_mirrorGWZero`, `genusZeroMirrorIdentity_iff`,
  `mirrorRationalCurveCount`, `mul_mirrorGWZero_one_one_eq_sum_divisors`,
  `mirrorRationalCurveCount_one`, `mirrorRationalCurveCount_two`.

## Source correspondence

Source file: `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22
(2026), 023).

- Section 3, lines 220–250 (Conjecture 3.1): `mirrorInvSubstMap`, `perturbedTwoPointA`,
  `GenusZeroMirrorIdentity`, `gwZero_stripZeroOne_eq_mirrorGWZero_of_mirrorIdentity`,
  `genusZeroMirrorIdentity_mirrorGWZero`, `genusZeroMirrorIdentity_iff`.
- Section 5.2, lines 636–643: `mirrorRationalCurveCount`,
  `mul_mirrorGWZero_one_one_eq_sum_divisors`, `mirrorRationalCurveCount_one`,
  `mirrorRationalCurveCount_two`.

## Formalization Notes

- **Classical term exponent in `perturbedTwoPointA` (Section 3, line 222)**: Line 222 prints
  $(t^1)^{N - m - 1 - a - b}$, whereas `\label{wch2}` (line 206) and the mirror-map expansion
  (line 236) show that the variable index is the superscript $t^{N - m - 1 - a - b}$ to degree $1$.
-/

@[expose] public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

section MirrorMapInversion

noncomputable section

/-- Step-`1` intermediate update correcting only the Novikov coordinate `none` at degree `d + 1`.
-/
def mirrorInvStepNone {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (d : ℕ) (G : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ) :
    MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ
  | none => G none - MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 1)
      (MvPowerSeries.subst G (mirrorSubstMap a k hmN none) - MvPowerSeries.X none)
  | some p => G (some p)

/-- Recursive degree-`d` approximation `mirrorInvApprox a k hmN d` of the formal inverse mirror
map, constructed without choice by two-stage triangular recursion (correcting `none` first, then
all `some p`) at each Novikov degree `d`. -/
noncomputable def mirrorInvApprox {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) :
    ℕ → MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ
  | 0, v => MvPowerSeries.X v
  | d + 1, none => mirrorInvStepNone a k hmN d (mirrorInvApprox a k hmN d) none
  | d + 1, some p =>
    let G' := mirrorInvStepNone a k hmN d (mirrorInvApprox a k hmN d)
    G' (some p) - MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 1)
      (MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) - MvPowerSeries.X (some p))

/-- Constructive formal inverse mirror map `(q(t; e^{t_1}), x_0(t; e^{t_1}), ...,
x_{N-m-1}(t; e^{t_1}))`: for each exponent `e`, its coefficient equals the stabilized coefficient
from `mirrorInvApprox a k hmN (e none)`. -/
def mirrorInvSubstMap {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (v : MirrorVar N m) : MvPowerSeries (MirrorVar N m) ℂ :=
  fun e ↦ MvPowerSeries.coeff e (mirrorInvApprox a k hmN (e none) v)

private lemma mirrorInvApprox_invariants {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (d : ℕ) :
    (∀ v, MvPowerSeries.constantCoeff (mirrorInvApprox a k hmN d v) = 0) ∧
    (1 ≤ (mirrorInvApprox a k hmN d none).weightedOrder (novikovWeight N m)) ∧
    (MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 1
        (mirrorInvApprox a k hmN d none) = MvPowerSeries.X none) ∧
    (∀ p, MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 0
        (mirrorInvApprox a k hmN d (some p)) = MvPowerSeries.X (some p)) ∧
    (∀ v, ((d + 1 : ℕ) : ℕ∞) ≤
        (MvPowerSeries.subst (mirrorInvApprox a k hmN d) (mirrorSubstMap a k hmN v) -
          MvPowerSeries.X v).weightedOrder (novikovWeight N m)) ∧
    (∀ v, ((d + 1 : ℕ) : ℕ∞) ≤
        (mirrorInvApprox a k hmN (d + 1) v -
          mirrorInvApprox a k hmN d v).weightedOrder (novikovWeight N m)) := by
  have hzero_comp : ∀ (r : ℕ) (_h1r : 1 ≤ r) (f : MvPowerSeries (MirrorVar N m) ℂ),
      MvPowerSeries.constantCoeff
        (MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) r f) = 0 := by
    intro r h1r f
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff,
      MvPowerSeries.coeff_weightedHomogeneousComponent, ite_eq_right]
    simp; omega
  have hord_comp : ∀ (r : ℕ) (f : MvPowerSeries (MirrorVar N m) ℂ),
      (r : ℕ∞) ≤ (MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) r f).weightedOrder
        (novikovWeight N m) := by
    intro r f
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
    rw [MvPowerSeries.coeff_weightedHomogeneousComponent, ite_eq_right]
    omega
  induction d with
  | zero =>
    have hconst0 : ∀ v : MirrorVar N m,
        MvPowerSeries.constantCoeff (mirrorInvApprox a k hmN 0 v) = 0 := fun v ↦ by
      simp [mirrorInvApprox]
    have hsub0 : ∀ v : MirrorVar N m,
        1 ≤ (MvPowerSeries.subst (mirrorInvApprox a k hmN 0) (mirrorSubstMap a k hmN v) -
          MvPowerSeries.X v).weightedOrder (novikovWeight N m) := by
      intro v
      have hself : MvPowerSeries.subst (mirrorInvApprox a k hmN 0) (mirrorSubstMap a k hmN v) =
          mirrorSubstMap a k hmN v := by
        change MvPowerSeries.subst MvPowerSeries.X (mirrorSubstMap a k hmN v) = _
        rw [MvPowerSeries.subst_self, id_eq]
      rw [hself]
      cases v with
      | none =>
        exact le_trans (by decide : (1 : ℕ∞) ≤ 2)
          (two_le_weightedOrder_mirrorNovikov_sub_X a k hmN ha hk)
      | some p =>
        exact one_le_weightedOrder_mirrorCoordTail a k (by omega) ha hk p
    have hH1_0 : MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 1
        (mirrorInvApprox a k hmN 0 none) = MvPowerSeries.X none := by
      ext e
      rw [MvPowerSeries.coeff_weightedHomogeneousComponent]
      by_cases he : Finsupp.weight (novikovWeight N m) e = 1
      · rw [ite_eq_left he]
        change MvPowerSeries.coeff e (MvPowerSeries.X none) = _
        rfl
      · rw [ite_eq_right he]
        symm
        change MvPowerSeries.coeff e (MvPowerSeries.X none) = 0
        rw [MvPowerSeries.coeff_X]
        by_cases hen : e = Finsupp.single none 1
        · subst hen; simp [novikovWeight_eq_none] at he
        · rw [ite_eq_right hen]
    have hH0_0 : ∀ p, MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 0
        (mirrorInvApprox a k hmN 0 (some p)) = MvPowerSeries.X (some p) := fun p ↦ by
      ext e
      rw [MvPowerSeries.coeff_weightedHomogeneousComponent]
      by_cases he : Finsupp.weight (novikovWeight N m) e = 0
      · rw [ite_eq_left he]
        rfl
      · rw [ite_eq_right he]
        symm
        change MvPowerSeries.coeff e (MvPowerSeries.X (some p)) = 0
        rw [MvPowerSeries.coeff_X]
        by_cases hep : e = Finsupp.single (some p) 1
        · subst hep; simp [novikovWeight_eq_none] at he
        · rw [ite_eq_right hep]
    have hstep0 : ∀ v : MirrorVar N m,
        1 ≤ (mirrorInvApprox a k hmN 1 v - mirrorInvApprox a k hmN 0 v).weightedOrder
          (novikovWeight N m) := by
      intro v
      cases v with
      | none =>
        have hdiff : mirrorInvApprox a k hmN 1 none - mirrorInvApprox a k hmN 0 none =
            -MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 1
              (MvPowerSeries.subst (mirrorInvApprox a k hmN 0) (mirrorSubstMap a k hmN none) -
                MvPowerSeries.X none) := by
          simp only [mirrorInvApprox, mirrorInvStepNone, Nat.zero_add]; ring
        rw [hdiff, MvPowerSeries.weightedOrder_neg]
        exact hord_comp 1 _
      | some p =>
        have hdiff : mirrorInvApprox a k hmN 1 (some p) - mirrorInvApprox a k hmN 0 (some p) =
            -MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 1
              (MvPowerSeries.subst (mirrorInvStepNone a k hmN 0 (mirrorInvApprox a k hmN 0))
                (mirrorSubstMap a k hmN (some p)) - MvPowerSeries.X (some p)) := by
          simp only [mirrorInvApprox, mirrorInvStepNone, Nat.zero_add]; ring
        rw [hdiff, MvPowerSeries.weightedOrder_neg]
        exact hord_comp 1 _
    exact ⟨hconst0, one_le_weightedOrder_X_none, hH1_0, hH0_0, hsub0, hstep0⟩
  | succ d ih =>
    rcases ih with ⟨ih_const, ih_ord, ih_H1, ih_H0, ih_sub, _⟩
    let G := mirrorInvApprox a k hmN d
    let G' := mirrorInvStepNone a k hmN d G
    let G₁ := mirrorInvApprox a k hmN (d + 1)
    have hG1_none : G₁ none = G' none := rfl
    have hG1_some : ∀ p, G₁ (some p) = G' (some p) -
        MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 1)
          (MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) -
            MvPowerSeries.X (some p)) := fun _ ↦ rfl
    have hG'_some : ∀ p, G' (some p) = G (some p) := fun _ ↦ rfl
    have hhasG : MvPowerSeries.HasSubst G := MvPowerSeries.hasSubst_of_constantCoeff_zero ih_const
    have hG'_const : ∀ v, MvPowerSeries.constantCoeff (G' v) = 0 := fun v ↦ by
      cases v with
      | none =>
        simp only [G', mirrorInvStepNone, map_sub,
          hzero_comp (d + 1) (by omega), sub_zero]
        exact ih_const none
      | some p => exact ih_const (some p)
    have hhasG' : MvPowerSeries.HasSubst G' :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero hG'_const
    have hG'_diff : ((d + 1 : ℕ) : ℕ∞) ≤
        (G' none - G none).weightedOrder (novikovWeight N m) := by
      have hdiff : G' none - G none =
          -MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 1)
            (MvPowerSeries.subst G (mirrorSubstMap a k hmN none) - MvPowerSeries.X none) := by
        simp only [G', mirrorInvStepNone]; ring
      rw [hdiff, MvPowerSeries.weightedOrder_neg]
      exact hord_comp (d + 1) _
    have hG'_diff_all : ∀ v,
        ((d + 1 : ℕ) : ℕ∞) ≤ (G' v - G v).weightedOrder (novikovWeight N m) := fun v ↦ by
      cases v with
      | none => exact hG'_diff
      | some p => simp [hG'_some p]
    have hG'_ord : 1 ≤ (G' none).weightedOrder (novikovWeight N m) := by
      have hsplit : G' none = G none + (G' none - G none) := by ring
      rw [hsplit]
      refine le_trans (le_min ih_ord (le_trans (by exact_mod_cast Nat.succ_pos d) hG'_diff))
        (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
    have hG1_const : ∀ v, MvPowerSeries.constantCoeff (G₁ v) = 0 := fun v ↦ by
      cases v with
      | none => rw [hG1_none]; exact hG'_const none
      | some p =>
        rw [hG1_some p, map_sub, hG'_const (some p),
          hzero_comp (d + 1) (by omega), sub_zero]
    have hhasG1 : MvPowerSeries.HasSubst G₁ :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero hG1_const
    have hG1_ord : 1 ≤ (G₁ none).weightedOrder (novikovWeight N m) := by
      rw [hG1_none]; exact hG'_ord
    have hG1_diff_G' : ∀ p, ((d + 1 : ℕ) : ℕ∞) ≤
        (G₁ (some p) - G' (some p)).weightedOrder (novikovWeight N m) := fun p ↦ by
      have hdiff : G₁ (some p) - G' (some p) =
          -MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 1)
            (MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) -
              MvPowerSeries.X (some p)) := by
        rw [hG1_some p]; ring
      rw [hdiff, MvPowerSeries.weightedOrder_neg]
      exact hord_comp (d + 1) _
    have hG1_H1 : MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 1 (G₁ none) =
        MvPowerSeries.X none := by
      rw [hG1_none, ← ih_H1]
      ext e
      simp only [MvPowerSeries.coeff_weightedHomogeneousComponent]
      split_ifs with he1
      · by_cases hd0 : d = 0
        · subst hd0
          have h2 : 2 ≤ MvPowerSeries.weightedOrder (novikovWeight N m)
              (MvPowerSeries.subst G (mirrorSubstMap a k hmN none) - MvPowerSeries.X none) := by
            have hGX : G = MvPowerSeries.X := rfl
            rw [hGX, MvPowerSeries.subst_self, id_eq]
            exact two_le_weightedOrder_mirrorNovikov_sub_X a k hmN ha hk
          have h0c : MvPowerSeries.coeff e
              (MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 1
                (MvPowerSeries.subst G (mirrorSubstMap a k hmN none) -
                  MvPowerSeries.X none)) = 0 := by
            rw [MvPowerSeries.coeff_weightedHomogeneousComponent, ite_eq_left he1]
            exact coeff_eq_zero_of_novikov_lt h2 (by rw [← novikovWeight_eq_none, he1]; decide)
          simp only [G', mirrorInvStepNone, Nat.zero_add]
          rw [MvPowerSeries.coeff_weightedHomogeneousComponent, ite_eq_left he1] at h0c
          rw [map_sub, MvPowerSeries.coeff_weightedHomogeneousComponent, ite_eq_left he1, h0c,
            sub_zero]
        · have heq : MvPowerSeries.coeff e (G' none - G none) = 0 :=
            coeff_eq_zero_of_novikov_lt hG'_diff (by
              rw [← novikovWeight_eq_none, he1]; omega)
          rw [map_sub, sub_eq_zero] at heq
          exact heq
      · rfl
    have hG1_H0 : ∀ p, MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 0
        (G₁ (some p)) = MvPowerSeries.X (some p) := fun p ↦ by
      rw [← ih_H0 p]
      ext e
      simp only [MvPowerSeries.coeff_weightedHomogeneousComponent]
      split_ifs with he0
      · have heq : MvPowerSeries.coeff e (G₁ (some p) - G (some p)) = 0 := by
          rw [← hG'_some p]
          exact coeff_eq_zero_of_novikov_lt (hG1_diff_G' p) (by
            rw [← novikovWeight_eq_none, he0]; omega)
        rw [map_sub, sub_eq_zero] at heq
        exact heq
      · rfl
    let Rnone : MvPowerSeries (MirrorVar N m) ℂ :=
      mirrorNovikovSeries a k hmN - MvPowerSeries.X none
    have hRnone2 : 2 ≤ Rnone.weightedOrder (novikovWeight N m) :=
      two_le_weightedOrder_mirrorNovikov_sub_X a k hmN ha hk
    have hRnone_split : mirrorSubstMap a k hmN none = MvPowerSeries.X none + Rnone := by
      rw [mirrorSubstMap_none]; dsimp only [Rnone]; ring
    have hG'_none_ord : ((d + 2 : ℕ) : ℕ∞) ≤
        (MvPowerSeries.subst G' (mirrorSubstMap a k hmN none) -
          MvPowerSeries.X none).weightedOrder (novikovWeight N m) := by
      have htail_diff : ((d + 2 : ℕ) : ℕ∞) ≤
          (MvPowerSeries.subst G' Rnone - MvPowerSeries.subst G Rnone).weightedOrder
            (novikovWeight N m) :=
        weightedOrder_sub_subst_none_tail (d + 1) hhasG' hhasG hG'_ord ih_ord hG'_diff
          (fun _ ↦ rfl) hRnone2
      have hG'_none_def : G' none = G none -
          MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 1)
            (MvPowerSeries.subst G (mirrorSubstMap a k hmN none) - MvPowerSeries.X none) := rfl
      have hmain_eq : MvPowerSeries.subst G' (mirrorSubstMap a k hmN none) - MvPowerSeries.X none =
          ((MvPowerSeries.subst G (mirrorSubstMap a k hmN none) - MvPowerSeries.X none) -
            MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 1)
              (MvPowerSeries.subst G (mirrorSubstMap a k hmN none) - MvPowerSeries.X none)) +
          (MvPowerSeries.subst G' Rnone - MvPowerSeries.subst G Rnone) := by
        have hL : MvPowerSeries.subst G' (mirrorSubstMap a k hmN none) =
            G' none + MvPowerSeries.subst G' Rnone := by
          rw [hRnone_split, MvPowerSeries.subst_add hhasG', MvPowerSeries.subst_X hhasG']
        have hR : MvPowerSeries.subst G (mirrorSubstMap a k hmN none) =
            G none + MvPowerSeries.subst G Rnone := by
          rw [hRnone_split, MvPowerSeries.subst_add hhasG, MvPowerSeries.subst_X hhasG]
        rw [hL, hG'_none_def, hR]
        ring
      rw [hmain_eq]
      refine le_trans (le_min ?_ htail_diff)
        (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
      refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
      rw [novikovWeight_eq_none] at he
      rw [map_sub, MvPowerSeries.coeff_weightedHomogeneousComponent, novikovWeight_eq_none]
      by_cases hed : e none = d + 1
      · simp [hed]
      · rw [ite_eq_right hed, sub_zero]
        exact coeff_eq_zero_of_novikov_lt (ih_sub none) (by omega)
    have hG1_sub : ∀ v, ((d + 2 : ℕ) : ℕ∞) ≤
        (MvPowerSeries.subst G₁ (mirrorSubstMap a k hmN v) -
          MvPowerSeries.X v).weightedOrder (novikovWeight N m) := by
      intro v
      cases v with
      | none =>
        have htail_diff : ((d + 2 : ℕ) : ℕ∞) ≤
            (MvPowerSeries.subst G₁ Rnone - MvPowerSeries.subst G' Rnone).weightedOrder
              (novikovWeight N m) :=
          weightedOrder_sub_subst_of_novikov_gt (d + 1) hhasG1 hhasG' hG1_ord hG'_ord hG1_none
            hG1_diff_G' (le_trans (by decide : (1 : ℕ∞) ≤ 2) hRnone2)
        have hmain_eq : MvPowerSeries.subst G₁ (mirrorSubstMap a k hmN none) -
            MvPowerSeries.X none =
            (MvPowerSeries.subst G' (mirrorSubstMap a k hmN none) - MvPowerSeries.X none) +
            (MvPowerSeries.subst G₁ Rnone - MvPowerSeries.subst G' Rnone) := by
          rw [hRnone_split, MvPowerSeries.subst_add hhasG1, MvPowerSeries.subst_add hhasG',
            MvPowerSeries.subst_X hhasG1, MvPowerSeries.subst_X hhasG', hG1_none]
          ring
        rw [hmain_eq]
        exact le_trans (le_min hG'_none_ord htail_diff)
          (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
      | some p =>
        let tailp := mirrorCoordTail a k (by omega) p
        have htailp1 : 1 ≤ tailp.weightedOrder (novikovWeight N m) :=
          one_le_weightedOrder_mirrorCoordTail a k (by omega) ha hk p
        have htailp_split : mirrorSubstMap a k hmN (some p) =
            MvPowerSeries.X (some p) + tailp := by
          rw [mirrorSubstMap_some]; dsimp only [tailp]; rw [mirrorCoordTail_def]; ring
        have htail_diff : ((d + 2 : ℕ) : ℕ∞) ≤
            (MvPowerSeries.subst G₁ tailp - MvPowerSeries.subst G' tailp).weightedOrder
              (novikovWeight N m) :=
          weightedOrder_sub_subst_of_novikov_gt (d + 1) hhasG1 hhasG' hG1_ord hG'_ord hG1_none
            hG1_diff_G' htailp1
        have hG'_agree : ((d + 1 : ℕ) : ℕ∞) ≤
            (MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) -
              MvPowerSeries.X (some p)).weightedOrder (novikovWeight N m) := by
          have heq : MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) -
              MvPowerSeries.X (some p) =
              (MvPowerSeries.subst G (mirrorSubstMap a k hmN (some p)) -
                MvPowerSeries.X (some p)) +
              (MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) -
                MvPowerSeries.subst G (mirrorSubstMap a k hmN (some p))) := by ring
          rw [heq]
          refine le_trans (le_min (ih_sub (some p)) ?_)
            (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
          exact weightedOrder_sub_subst_of_agree (d + 1) hhasG' hhasG hG'_diff_all _
        have hmain_eq : MvPowerSeries.subst G₁ (mirrorSubstMap a k hmN (some p)) -
            MvPowerSeries.X (some p) =
            ((MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) -
                MvPowerSeries.X (some p)) -
              MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 1)
                (MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) -
                  MvPowerSeries.X (some p))) +
            (MvPowerSeries.subst G₁ tailp - MvPowerSeries.subst G' tailp) := by
          have hL : MvPowerSeries.subst G₁ (mirrorSubstMap a k hmN (some p)) =
              G₁ (some p) + MvPowerSeries.subst G₁ tailp := by
            rw [htailp_split, MvPowerSeries.subst_add hhasG1, MvPowerSeries.subst_X hhasG1]
          have hR : MvPowerSeries.subst G' (mirrorSubstMap a k hmN (some p)) =
              G' (some p) + MvPowerSeries.subst G' tailp := by
            rw [htailp_split, MvPowerSeries.subst_add hhasG', MvPowerSeries.subst_X hhasG']
          rw [hL, hG1_some p, hR]
          ring
        rw [hmain_eq]
        refine le_trans (le_min ?_ htail_diff)
          (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
        refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
        rw [novikovWeight_eq_none] at he
        rw [map_sub, MvPowerSeries.coeff_weightedHomogeneousComponent, novikovWeight_eq_none]
        by_cases hed : e none = d + 1
        · simp [hed]
        · rw [ite_eq_right hed, sub_zero]
          exact coeff_eq_zero_of_novikov_lt hG'_agree (by omega)
    have hstep_next : ∀ v, ((d + 2 : ℕ) : ℕ∞) ≤
        (mirrorInvApprox a k hmN (d + 2) v - G₁ v).weightedOrder (novikovWeight N m) := by
      let G₁' := mirrorInvStepNone a k hmN (d + 1) G₁
      have hG₁'_diff_all : ∀ v, ((d + 2 : ℕ) : ℕ∞) ≤
          (G₁' v - G₁ v).weightedOrder (novikovWeight N m) := fun v ↦ by
        cases v with
        | none =>
          have hdiff : G₁' none - G₁ none =
              -MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 2)
                (MvPowerSeries.subst G₁ (mirrorSubstMap a k hmN none) - MvPowerSeries.X none) := by
            simp only [G₁', mirrorInvStepNone]; ring
          rw [hdiff, MvPowerSeries.weightedOrder_neg]
          exact hord_comp (d + 2) _
        | some p =>
          have hG1'p : G₁' (some p) = G₁ (some p) := rfl
          simp [hG1'p]
      intro v
      cases v with
      | none =>
        have hnone_eq : mirrorInvApprox a k hmN (d + 2) none = G₁' none := rfl
        rw [hnone_eq]
        exact hG₁'_diff_all none
      | some p =>
        have hsome_eq : mirrorInvApprox a k hmN (d + 2) (some p) = G₁' (some p) -
            MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 2)
              (MvPowerSeries.subst G₁' (mirrorSubstMap a k hmN (some p)) -
                MvPowerSeries.X (some p)) := rfl
        have hG1'p : G₁' (some p) = G₁ (some p) := rfl
        have hdiff : mirrorInvApprox a k hmN (d + 2) (some p) - G₁ (some p) =
            -MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) (d + 2)
              (MvPowerSeries.subst G₁' (mirrorSubstMap a k hmN (some p)) -
                MvPowerSeries.X (some p)) := by
          rw [hsome_eq, hG1'p]; ring
        rw [hdiff, MvPowerSeries.weightedOrder_neg]
        exact hord_comp (d + 2) _
    exact ⟨hG1_const, hG1_ord, hG1_H1, hG1_H0, hG1_sub, hstep_next⟩

/-- Stability of coefficients of `mirrorInvApprox`: for any `d ≥ e none`, the `e`-th coefficient
of `mirrorInvApprox a k hmN d v` equals that of `mirrorInvSubstMap a k hmN v`. -/
theorem mirrorInvSubstMap_coeff_eq_approx {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    (v : MirrorVar N m) (e : MirrorVar N m →₀ ℕ) {d : ℕ} (hd : e none ≤ d) :
    MvPowerSeries.coeff e (mirrorInvApprox a k hmN d v) =
      MvPowerSeries.coeff e (mirrorInvSubstMap a k hmN v) := by
  change MvPowerSeries.coeff e (mirrorInvApprox a k hmN d v) =
    MvPowerSeries.coeff e (mirrorInvApprox a k hmN (e none) v)
  obtain ⟨r, rfl⟩ : ∃ r, d = e none + r := ⟨d - e none, by omega⟩
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← ih (by omega)]
    have hstep := (mirrorInvApprox_invariants a k hmN ha hk (e none + r)).2.2.2.2.2 v
    have h0 := coeff_eq_zero_of_novikov_lt hstep (by omega : e none < e none + r + 1)
    rw [map_sub, sub_eq_zero] at h0
    exact h0

theorem hasSubst_mirrorInvSubstMap {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    MvPowerSeries.HasSubst (mirrorInvSubstMap a k hmN) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff,
    ← mirrorInvSubstMap_coeff_eq_approx a k hmN ha hk v 0 (Nat.zero_le 0)]
  exact (mirrorInvApprox_invariants a k hmN ha hk 0).1 v

private lemma mirrorInvSubstMap_weightedOrder_none {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    1 ≤ (mirrorInvSubstMap a k hmN none).weightedOrder (novikovWeight N m) := by
  refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
  rw [novikovWeight_eq_none, Nat.lt_one_iff] at he
  rw [← mirrorInvSubstMap_coeff_eq_approx a k hmN ha hk none e (le_refl _)]
  exact coeff_eq_zero_of_novikov_lt (mirrorInvApprox_invariants a k hmN ha hk (e none)).2.1
    (by omega)

private lemma mirrorInvSubstMap_H1_none {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 1
        (mirrorInvSubstMap a k hmN none) = MvPowerSeries.X none := by
  ext e
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent]
  split_ifs with he
  · rw [novikovWeight_eq_none] at he
    rw [← mirrorInvSubstMap_coeff_eq_approx a k hmN ha hk none e (le_refl _)]
    have h1 := (mirrorInvApprox_invariants a k hmN ha hk 1).2.2.1
    have hcoeff := congrArg (MvPowerSeries.coeff e) h1
    rw [MvPowerSeries.coeff_weightedHomogeneousComponent, novikovWeight_eq_none,
      ite_eq_left he] at hcoeff
    rw [he]
    exact hcoeff
  · symm
    change MvPowerSeries.coeff e (MvPowerSeries.X none) = 0
    rw [MvPowerSeries.coeff_X]
    by_cases hen : e = Finsupp.single none 1
    · subst hen; simp [novikovWeight_eq_none] at he
    · rw [ite_eq_right hen]

private lemma mirrorInvSubstMap_H0_some {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (p : Fin (N - m)) :
    MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 0
        (mirrorInvSubstMap a k hmN (some p)) = MvPowerSeries.X (some p) := by
  ext e
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent]
  split_ifs with he
  · rw [novikovWeight_eq_none] at he
    rw [← mirrorInvSubstMap_coeff_eq_approx a k hmN ha hk (some p) e (le_refl _)]
    have h0 := (mirrorInvApprox_invariants a k hmN ha hk 0).2.2.2.1 p
    have hcoeff := congrArg (MvPowerSeries.coeff e) h0
    rw [MvPowerSeries.coeff_weightedHomogeneousComponent, novikovWeight_eq_none,
      ite_eq_left he] at hcoeff
    rw [he]
    exact hcoeff
  · symm
    change MvPowerSeries.coeff e (MvPowerSeries.X (some p)) = 0
    rw [MvPowerSeries.coeff_X]
    by_cases hep : e = Finsupp.single (some p) 1
    · subst hep; simp [novikovWeight_eq_none] at he
    · rw [ite_eq_right hep]

/-- **Left-inverse mirror identity**: substituting the constructive inverse mirror map into
`mirrorSubstMap` recovers the coordinate functions `(q, x₀, ..., x_{N-m-1})`. -/
theorem subst_mirrorInvSubstMap_mirrorSubstMap {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (v : MirrorVar N m) :
    MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (mirrorSubstMap a k hmN v) =
      MvPowerSeries.X v := by
  ext e
  set d := e none
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hhas_app := MvPowerSeries.hasSubst_of_constantCoeff_zero
    (mirrorInvApprox_invariants a k hmN ha hk d).1
  have hagree : ∀ w, ((d + 1 : ℕ) : ℕ∞) ≤
      (mirrorInvSubstMap a k hmN w - mirrorInvApprox a k hmN d w).weightedOrder
        (novikovWeight N m) := fun w ↦ by
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e' he' ↦ ?_
    rw [novikovWeight_eq_none] at he'
    rw [map_sub, mirrorInvSubstMap_coeff_eq_approx a k hmN ha hk w e' (by omega), sub_self]
  have hsub := weightedOrder_sub_subst_of_agree (d + 1) hhas_inv hhas_app hagree
    (mirrorSubstMap a k hmN v)
  have hcoeff0 := coeff_eq_zero_of_novikov_lt hsub (by omega : e none < d + 1)
  rw [map_sub, sub_eq_zero] at hcoeff0
  rw [hcoeff0]
  have hsub_app := (mirrorInvApprox_invariants a k hmN ha hk d).2.2.2.2.1 v
  have hcoeff1 := coeff_eq_zero_of_novikov_lt hsub_app (by omega : e none < d + 1)
  rw [map_sub, sub_eq_zero] at hcoeff1
  exact hcoeff1

private lemma mirrorInvSubstMap_prod_coeff_self {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    (d₀ : ℕ) (d e : MirrorVar N m →₀ ℕ) (hd : d none = d₀) (he : e none = d₀) :
    MvPowerSeries.coeff e (d.prod fun s n ↦ mirrorInvSubstMap a k hmN s ^ n) =
      if d = e then 1 else 0 := by
  have hord_none : (d₀ : ℕ∞) ≤
      (mirrorInvSubstMap a k hmN none ^ d none).weightedOrder (novikovWeight N m) := by
    calc (d₀ : ℕ∞) = (d none : ℕ∞) := by rw [hd]
      _ = d none • (1 : ℕ∞) := by simp
      _ ≤ d none • (mirrorInvSubstMap a k hmN none).weightedOrder (novikovWeight N m) :=
          nsmul_le_nsmul_right (mirrorInvSubstMap_weightedOrder_none a k hmN ha hk) _
      _ ≤ _ := MvPowerSeries.le_weightedOrder_pow _ _
  have hord_rest : (0 : ℕ∞) ≤
      (∏ p : Fin (N - m), mirrorInvSubstMap a k hmN (some p) ^ d (some p)).weightedOrder
        (novikovWeight N m) := bot_le
  have hprod_eq : d.prod (fun s n ↦ mirrorInvSubstMap a k hmN s ^ n) =
      mirrorInvSubstMap a k hmN none ^ d none *
        ∏ p : Fin (N - m), mirrorInvSubstMap a k hmN (some p) ^ d (some p) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · have hmem : (none : MirrorVar N m) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hmem, prod_erase_none_eq_fin]
    · intro; simp
  have hH_1 : MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 0
      (1 : MvPowerSeries (MirrorVar N m) ℂ) = 1 := by
    ext e'
    rw [MvPowerSeries.coeff_weightedHomogeneousComponent, MvPowerSeries.coeff_one]
    by_cases he' : e' = 0
    · subst he'; simp [novikovWeight_eq_none]
    · simp [he']
  have hH_prod : MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) d₀
      (d.prod fun s n ↦ mirrorInvSubstMap a k hmN s ^ n) =
      MvPowerSeries.monomial d (1 : ℂ) := by
    rw [hprod_eq, ← add_zero d₀,
      MvPowerSeries.weightedHomogeneousComponent_mul_of_le_weightedOrder hord_none hord_rest]
    have hpow_none : MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) d₀
        (mirrorInvSubstMap a k hmN none ^ d none) =
        MvPowerSeries.X none ^ d none := by
      have hpow_gen : ∀ n : ℕ,
          MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) n
            (mirrorInvSubstMap a k hmN none ^ n) = MvPowerSeries.X none ^ n := fun n ↦ by
        induction n with
        | zero => simp [hH_1]
        | succ n ihn =>
          rw [pow_succ, pow_succ]
          have hn1 : (n : ℕ∞) ≤ (mirrorInvSubstMap a k hmN none ^ n).weightedOrder
              (novikovWeight N m) := by
            calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp
              _ ≤ n • (mirrorInvSubstMap a k hmN none).weightedOrder (novikovWeight N m) :=
                  nsmul_le_nsmul_right (mirrorInvSubstMap_weightedOrder_none a k hmN ha hk) n
              _ ≤ _ := MvPowerSeries.le_weightedOrder_pow _ _
          have hmuln := MvPowerSeries.weightedHomogeneousComponent_mul_of_le_weightedOrder
            (p := n) (q := 1) hn1 (mirrorInvSubstMap_weightedOrder_none a k hmN ha hk)
          rw [hmuln, ihn, mirrorInvSubstMap_H1_none a k hmN ha hk]
      rw [← hd]
      exact hpow_gen (d none)
    have hpow_some : MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 0
        (∏ p : Fin (N - m), mirrorInvSubstMap a k hmN (some p) ^ d (some p)) =
        ∏ p : Fin (N - m), MvPowerSeries.X (some p) ^ d (some p) := by
      have hprod_H0 : ∀ s : Finset (Fin (N - m)),
          MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 0
            (∏ p ∈ s, mirrorInvSubstMap a k hmN (some p) ^ d (some p)) =
          ∏ p ∈ s, MvPowerSeries.X (some p) ^ d (some p) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hH_1]
        | insert p s hp ihs =>
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          have hmul0 := MvPowerSeries.weightedHomogeneousComponent_mul_of_le_weightedOrder
            (w := novikovWeight N m) (p := 0) (q := 0)
            (f := mirrorInvSubstMap a k hmN (some p) ^ d (some p))
            (g := ∏ p ∈ s, mirrorInvSubstMap a k hmN (some p) ^ d (some p))
            (bot_le : (0 : ℕ∞) ≤ _) (bot_le : (0 : ℕ∞) ≤ _)
          rw [Nat.zero_add] at hmul0
          rw [hmul0, ihs]
          congr 1
          have hpow0 : ∀ n : ℕ,
              MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) 0
                (mirrorInvSubstMap a k hmN (some p) ^ n) =
                MvPowerSeries.X (some p) ^ n := fun n ↦ by
            induction n with
            | zero => simp [hH_1]
            | succ n ihn =>
              rw [pow_succ, pow_succ]
              have hm0 := MvPowerSeries.weightedHomogeneousComponent_mul_of_le_weightedOrder
                (w := novikovWeight N m) (p := 0) (q := 0)
                (f := mirrorInvSubstMap a k hmN (some p) ^ n)
                (g := mirrorInvSubstMap a k hmN (some p))
                (bot_le : (0 : ℕ∞) ≤ _) (bot_le : (0 : ℕ∞) ≤ _)
              rw [Nat.zero_add] at hm0
              rw [hm0, ihn, mirrorInvSubstMap_H0_some a k hmN ha hk p]
          exact hpow0 (d (some p))
      exact hprod_H0 Finset.univ
    rw [hpow_none, hpow_some]
    have hmon_prod : (MvPowerSeries.X (none : MirrorVar N m) :
        MvPowerSeries (MirrorVar N m) ℂ) ^ d none *
        ∏ p : Fin (N - m),
          (MvPowerSeries.X (some p) : MvPowerSeries (MirrorVar N m) ℂ) ^ d (some p) =
        d.prod (fun s n ↦ (MvPowerSeries.X s : MvPowerSeries (MirrorVar N m) ℂ) ^ n) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · have hmem : (none : MirrorVar N m) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ hmem, prod_erase_none_eq_fin]
      · intro; simp
    rw [hmon_prod]
    have hsub := MvPowerSeries.subst_monomial
      (MvPowerSeries.HasSubst.X (σ := MirrorVar N m) (S := ℂ)) d (1 : ℂ)
    rw [MvPowerSeries.subst_self, id_eq,
      (algebraMap ℂ (MvPowerSeries (MirrorVar N m) ℂ)).map_one, one_mul] at hsub
    exact hsub.symm
  have hce := congrArg (MvPowerSeries.coeff e) hH_prod
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent, novikovWeight_eq_none, ite_eq_left he,
    MvPowerSeries.coeff_monomial] at hce
  rw [hce]
  by_cases hde : d = e <;> simp [hde, eq_comm]

/-- For any formal power series `f`, substituting `mirrorInvSubstMap` preserves the minimal
Novikov-weighted homogeneous component of `f`, hence `MvPowerSeries.subst (mirrorInvSubstMap ...)`
is injective. -/
private theorem subst_mirrorInvSubstMap_injective {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    Function.Injective (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) :
      MvPowerSeries (MirrorVar N m) ℂ → MvPowerSeries (MirrorVar N m) ℂ) := by
  have hhas := hasSubst_mirrorInvSubstMap a k hmN ha hk
  rw [← MvPowerSeries.coe_substAlgHom hhas]
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hfn0
  have hfin : (f.weightedOrder (novikovWeight N m)) ≠ ⊤ := by
    rw [← (MvPowerSeries.ne_zero_iff_weightedOrder_finite (novikovWeight N m)).mp hfn0]
    exact WithTop.coe_ne_top
  obtain ⟨d₀, hd₀⟩ := ENat.ne_top_iff_exists.mp hfin
  have hcomp_ne : MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) d₀ f ≠ 0 :=
    MvPowerSeries.weightedHomogeneousComponent_of_weightedOrder hd₀
  have hH_eq : MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) d₀
      (MvPowerSeries.substAlgHom hhas f) =
      MvPowerSeries.weightedHomogeneousComponent (novikovWeight N m) d₀ f := by
    ext e
    rw [MvPowerSeries.coeff_weightedHomogeneousComponent,
      MvPowerSeries.coeff_weightedHomogeneousComponent]
    split_ifs with he
    · rw [novikovWeight_eq_none] at he
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hhas]
      have hfin_supp := MvPowerSeries.coeff_subst_finite hhas f e
      rw [finsum_eq_sum _ hfin_supp]
      have he_mem : ∀ d ∈ hfin_supp.toFinset, d ≠ e →
          MvPowerSeries.coeff d f •
            MvPowerSeries.coeff e (d.prod fun s n ↦ mirrorInvSubstMap a k hmN s ^ n) = 0 := by
        intro d _ hde
        by_cases hdf : MvPowerSeries.coeff d f = 0
        · simp [hdf]
        have hd_ge : d₀ ≤ d none := by
          by_contra! hdlt
          exact hdf (coeff_eq_zero_of_novikov_lt hd₀.le hdlt)
        rcases eq_or_lt_of_le hd_ge with hd_eq | hd_gt
        · rw [mirrorInvSubstMap_prod_coeff_self a k hmN ha hk d₀ d e hd_eq.symm he,
            ite_eq_right hde, smul_zero]
        · have hord_prod : (d none : ℕ∞) ≤
              (d.prod fun s n ↦ mirrorInvSubstMap a k hmN s ^ n).weightedOrder
                (novikovWeight N m) := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
            · have hmem : (none : MirrorVar N m) ∈ Finset.univ := Finset.mem_univ _
              rw [← Finset.mul_prod_erase _ _ hmem]
              refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
              refine le_trans ?_ le_self_add
              calc (d none : ℕ∞) = d none • (1 : ℕ∞) := by simp
                _ ≤ d none • (mirrorInvSubstMap a k hmN none).weightedOrder
                      (novikovWeight N m) :=
                    nsmul_le_nsmul_right (mirrorInvSubstMap_weightedOrder_none a k hmN ha hk) _
                _ ≤ (mirrorInvSubstMap a k hmN none ^ d none).weightedOrder
                      (novikovWeight N m) :=
                    MvPowerSeries.le_weightedOrder_pow _ _
            · intro; simp
          rw [coeff_eq_zero_of_novikov_lt hord_prod (by omega : e none < d none), smul_zero]
      by_cases he_mem_fin : e ∈ hfin_supp.toFinset
      · rw [Finset.sum_eq_single e (fun d hd hde ↦ he_mem d hd hde) (fun h ↦ absurd he_mem_fin h),
          mirrorInvSubstMap_prod_coeff_self a k hmN ha hk d₀ e e he he, ite_eq_left rfl,
          smul_eq_mul, mul_one]
      · rw [Finset.sum_eq_zero (fun d hd ↦ he_mem d hd (fun h ↦ he_mem_fin (h ▸ hd)))]
        by_contra hfe0
        have he_prod := mirrorInvSubstMap_prod_coeff_self a k hmN ha hk d₀ e e he he
        rw [ite_eq_left rfl] at he_prod
        apply he_mem_fin
        rw [hfin_supp.mem_toFinset, Function.mem_support]
        change MvPowerSeries.coeff e f •
            MvPowerSeries.coeff e (e.prod fun s n ↦ mirrorInvSubstMap a k hmN s ^ n) ≠ 0
        rw [he_prod, smul_eq_mul, mul_one]
        exact fun h ↦ hfe0 h.symm
    · rfl
  rw [hf, map_zero] at hH_eq
  exact hcomp_ne hH_eq.symm

/-- **Right-inverse mirror identity**: substituting `mirrorSubstMap` into the constructive inverse
`mirrorInvSubstMap` also recovers the coordinate functions `(e^{t_1}, t_0, ..., t_{N-m-1})`. -/
theorem subst_mirrorSubstMap_mirrorInvSubstMap {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (v : MirrorVar N m) :
    MvPowerSeries.subst (mirrorSubstMap a k hmN) (mirrorInvSubstMap a k hmN v) =
      MvPowerSeries.X v := by
  have hhas_sub := hasSubst_mirrorSubstMap a k hmN
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  apply subst_mirrorInvSubstMap_injective a k hmN ha hk
  rw [MvPowerSeries.subst_comp_subst_apply hhas_sub hhas_inv]
  have hcomp : (fun s ↦ MvPowerSeries.subst (mirrorInvSubstMap a k hmN)
        (mirrorSubstMap a k hmN s)) = MvPowerSeries.X :=
    funext fun s ↦ subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk s
  rw [hcomp, MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X hhas_inv]

/-- Modulo `q`, the constructive inverse `mirrorInvSubstMap` agrees with `X` at `q^0`. -/
theorem mirrorInvSubstMap_coeff_eq_of_mod_novikov {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (p : Fin (N - m))
    {e : MirrorVar N m →₀ ℕ} (he0 : e none = 0) :
    MvPowerSeries.coeff e (mirrorInvSubstMap a k hmN (some p)) =
      MvPowerSeries.coeff e (MvPowerSeries.X (some p)) := by
  have h0 := mirrorInvSubstMap_H0_some a k hmN ha hk p
  have hc := congrArg (MvPowerSeries.coeff e) h0
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent, novikovWeight_eq_none,
    ite_eq_left he0] at hc
  exact hc

private def killZeroOneSubst {N m : ℕ} : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ
  | none => MvPowerSeries.X none
  | some p => if p.val < 2 then 0 else MvPowerSeries.X (some p)

private lemma hasSubst_killZeroOneSubst {N m : ℕ} :
    MvPowerSeries.HasSubst (killZeroOneSubst (N := N) (m := m)) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
  cases v with
  | none => simp [killZeroOneSubst]
  | some p => dsimp [killZeroOneSubst]; split_ifs <;> simp

private lemma prod_killZeroOneSubst {N m : ℕ} (d : MirrorVar N m →₀ ℕ) :
    (d.prod fun s r ↦ (killZeroOneSubst (N := N) (m := m) s) ^ r) =
      if ∀ p : Fin (N - m), p.val < 2 → d (some p) = 0 then
        MvPowerSeries.monomial d 1
      else 0 := by
  by_cases h : ∀ p : Fin (N - m), p.val < 2 → d (some p) = 0
  · rw [ite_eq_left h]
    have hX : (d.prod fun s r ↦ (killZeroOneSubst (N := N) (m := m) s) ^ r) =
        d.prod fun s r ↦ (MvPowerSeries.X s : MvPowerSeries (MirrorVar N m) ℂ) ^ r := by
      rw [Finsupp.prod, Finsupp.prod]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hds : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
      cases s with
      | none => rfl
      | some p =>
        have hp2 : ¬ p.val < 2 := fun hlt ↦ hds (h p hlt)
        simp [killZeroOneSubst, hp2]
    have hmon := MvPowerSeries.subst_monomial (R := ℂ) (S := ℂ)
      (MvPowerSeries.HasSubst.X (S := ℂ)) d (1 : ℂ)
    rw [MvPowerSeries.subst_self, id_eq, map_one (algebraMap ℂ _), one_mul] at hmon
    exact hX.trans hmon.symm
  · rw [ite_eq_right h]
    obtain ⟨p, hp⟩ := not_forall.mp h
    obtain ⟨hp2, hdp⟩ := not_imp.mp hp
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdp) ?_
    simp [killZeroOneSubst, hp2, zero_pow hdp]

private lemma coeff_subst_killZeroOneSubst {N m : ℕ}
    (F : MvPowerSeries (MirrorVar N m) ℂ) (e : MirrorVar N m →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.subst killZeroOneSubst F) =
      if ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0 then
        MvPowerSeries.coeff e F
      else 0 := by
  rw [MvPowerSeries.coeff_subst hasSubst_killZeroOneSubst]
  by_cases he : ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0
  · rw [ite_eq_left he, finsum_eq_single _ e]
    · rw [prod_killZeroOneSubst, ite_eq_left he, MvPowerSeries.coeff_monomial_same,
        smul_eq_mul, mul_one]
    · intro d hde
      rw [prod_killZeroOneSubst]
      split_ifs with hd
      · rw [MvPowerSeries.coeff_monomial_ne hde.symm, smul_zero]
      · rw [map_zero, smul_zero]
  · rw [ite_eq_right he, finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [prod_killZeroOneSubst]
    split_ifs with hd
    · have hne : e ≠ d := fun hed ↦ he (hed ▸ hd)
      rw [MvPowerSeries.coeff_monomial_ne hne, smul_zero]
    · rw [map_zero, smul_zero]

private lemma subst_killZeroOneSubst_eq_self {N m : ℕ}
    {F : MvPowerSeries (MirrorVar N m) ℂ}
    (hF : ∀ e : MirrorVar N m →₀ ℕ,
      (¬ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0) → MvPowerSeries.coeff e F = 0) :
    MvPowerSeries.subst killZeroOneSubst F = F := by
  ext e
  rw [coeff_subst_killZeroOneSubst]
  by_cases he : ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0
  · exact ite_eq_left he
  · rw [ite_eq_right he, hF e he]

private lemma subst_killZeroOneSubst_mirrorCoordTail {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 1 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (p : Fin (N - m)) :
    MvPowerSeries.subst killZeroOneSubst (mirrorCoordTail a k hmN p) =
      mirrorCoordTail a k hmN p := by
  refine subst_killZeroOneSubst_eq_self fun e he ↦ ?_
  rcases Nat.eq_zero_or_pos (e none) with he0 | hepos
  · exact coeff_eq_zero_of_novikov_lt (one_le_weightedOrder_mirrorCoordTail a k hmN ha hk p)
      (by omega)
  · have hXp : MvPowerSeries.coeff e
        (MvPowerSeries.X (some p) : MvPowerSeries (MirrorVar N m) ℂ) = 0 := by
      rw [MvPowerSeries.coeff_X, ite_eq_right]
      intro h; subst h; simp at hepos
    rw [mirrorCoordTail_def, map_sub, hXp, sub_zero, mirrorCoordSeries_def,
      MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
      ite_eq_right (fun h ↦ h.elim (by omega) he), mul_zero]

private lemma subst_killZeroOneSubst_mirrorNovikov {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    MvPowerSeries.subst killZeroOneSubst (mirrorNovikovSeries a k hmN) =
      mirrorNovikovSeries a k hmN := by
  let T := mirrorCoordTail a k (by omega) ⟨1, by omega⟩
  have hT := subst_killZeroOneSubst_mirrorCoordTail a k (by omega) ha hk ⟨1, by omega⟩
  have h0 : MvPowerSeries.constantCoeff T = 0 :=
    constantCoeff_mirrorCoordTail a k (by omega) ha hk ⟨1, by omega⟩
  have hexp : MvPowerSeries.subst killZeroOneSubst (mvExp T) = mvExp T := by
    refine subst_killZeroOneSubst_eq_self fun e he ↦ ?_
    rw [mvExp_def, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0),
      finsum_eq_zero_of_forall_eq_zero]
    intro d
    have hTd : MvPowerSeries.subst killZeroOneSubst (T ^ d) = T ^ d := by
      rw [MvPowerSeries.subst_pow hasSubst_killZeroOneSubst, hT]
    have hc0 : MvPowerSeries.coeff e (T ^ d) = 0 := by
      rw [← hTd, coeff_subst_killZeroOneSubst, ite_eq_right he]
    rw [hc0, smul_zero]
  rw [mirrorNovikovSeries_def, MvPowerSeries.subst_mul hasSubst_killZeroOneSubst,
    MvPowerSeries.subst_X hasSubst_killZeroOneSubst, hexp]
  rfl

private lemma hasSubst_subst_killZeroOne {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    MvPowerSeries.HasSubst
      (fun v ↦ MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (killZeroOneSubst v)) := by
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
  cases v with
  | none =>
    simp only [killZeroOneSubst, MvPowerSeries.subst_X hhas_inv]
    exact isNilpotent_iff_eq_zero.mp (hhas_inv.const_coeff none)
  | some p =>
    dsimp [killZeroOneSubst]; split_ifs with hp2
    · rw [← MvPowerSeries.substAlgHom_apply hhas_inv, map_zero, map_zero]
    · rw [MvPowerSeries.subst_X hhas_inv]
      exact isNilpotent_iff_eq_zero.mp (hhas_inv.const_coeff (some p))

private lemma mirrorInvSubstMap_eq_killZeroOne_form {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    (MvPowerSeries.subst killZeroOneSubst (mirrorInvSubstMap a k hmN none) =
      mirrorInvSubstMap a k hmN none) ∧
    (∀ p : Fin (N - m),
      MvPowerSeries.subst killZeroOneSubst
          (mirrorInvSubstMap a k hmN (some p) - MvPowerSeries.X (some p)) =
        mirrorInvSubstMap a k hmN (some p) - MvPowerSeries.X (some p)) := by
  have hhas_sub := hasSubst_mirrorSubstMap a k hmN
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hhas_k := hasSubst_killZeroOneSubst (N := N) (m := m)
  have hhas_ik := hasSubst_subst_killZeroOne a k hmN ha hk
  let G : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ := fun
    | none => MvPowerSeries.subst killZeroOneSubst (mirrorInvSubstMap a k hmN none)
    | some p => MvPowerSeries.X (some p) +
        MvPowerSeries.subst killZeroOneSubst
          (mirrorInvSubstMap a k hmN (some p) - MvPowerSeries.X (some p))
  have hhas_G : MvPowerSeries.HasSubst G := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
    cases v with
    | none =>
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      change MvPowerSeries.coeff 0
        (MvPowerSeries.subst killZeroOneSubst (mirrorInvSubstMap a k hmN none)) = 0
      rw [coeff_subst_killZeroOneSubst, ite_eq_left (fun _ _ ↦ by simp),
        MvPowerSeries.coeff_zero_eq_constantCoeff]
      exact isNilpotent_iff_eq_zero.mp (hhas_inv.const_coeff none)
    | some p =>
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      change MvPowerSeries.coeff 0 (MvPowerSeries.X (some p) +
        MvPowerSeries.subst killZeroOneSubst
          (mirrorInvSubstMap a k hmN (some p) - MvPowerSeries.X (some p))) = 0
      have h0ne : (0 : MirrorVar N m →₀ ℕ) ≠ Finsupp.single (some p) 1 := fun h ↦ by
        have := congrArg (· (some p)) h; simp at this
      rw [map_add, coeff_subst_killZeroOneSubst, ite_eq_left (fun _ _ ↦ by simp), map_sub,
        MvPowerSeries.coeff_X, ite_eq_right h0ne, zero_add, sub_zero,
        MvPowerSeries.coeff_zero_eq_constantCoeff]
      exact isNilpotent_iff_eq_zero.mp (hhas_inv.const_coeff (some p))
  have hGk : (fun v ↦ MvPowerSeries.subst G (killZeroOneSubst v)) =
      (fun v ↦ MvPowerSeries.subst killZeroOneSubst
        (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (killZeroOneSubst v))) := by
    funext v; cases v with
    | none =>
      simp [killZeroOneSubst, MvPowerSeries.subst_X hhas_G, MvPowerSeries.subst_X hhas_inv, G]
    | some p =>
      dsimp [killZeroOneSubst]; split_ifs with hp2
      · rw [← MvPowerSeries.substAlgHom_apply hhas_G, map_zero,
          ← MvPowerSeries.substAlgHom_apply hhas_inv, map_zero,
          ← MvPowerSeries.substAlgHom_apply hhas_k, map_zero]
      · rw [MvPowerSeries.subst_X hhas_G, MvPowerSeries.subst_X hhas_inv]
        dsimp [G]; rw [MvPowerSeries.subst_sub hhas_k, MvPowerSeries.subst_X hhas_k]
        dsimp [killZeroOneSubst]; rw [ite_eq_right hp2]; ring
  have hG_on_clean : ∀ H : MvPowerSeries (MirrorVar N m) ℂ,
      MvPowerSeries.subst killZeroOneSubst H = H →
      MvPowerSeries.subst G H =
        MvPowerSeries.subst killZeroOneSubst
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H) := by
    intro H hH
    have hlhs : MvPowerSeries.subst G H =
        MvPowerSeries.subst (fun v ↦ MvPowerSeries.subst killZeroOneSubst
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (killZeroOneSubst v))) H := by
      conv_lhs => rw [← hH]
      rw [MvPowerSeries.subst_comp_subst_apply hhas_k hhas_G, hGk]
    have hrhs : MvPowerSeries.subst killZeroOneSubst
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H) =
        MvPowerSeries.subst (fun v ↦ MvPowerSeries.subst killZeroOneSubst
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (killZeroOneSubst v))) H := by
      conv_lhs => rw [← hH]
      rw [MvPowerSeries.subst_comp_subst_apply hhas_k hhas_inv,
        MvPowerSeries.subst_comp_subst_apply hhas_ik hhas_k]
    exact hlhs.trans hrhs.symm
  have hG_left : ∀ v : MirrorVar N m,
      MvPowerSeries.subst G (mirrorSubstMap a k hmN v) = MvPowerSeries.X v := by
    intro v; cases v with
    | none =>
      rw [mirrorSubstMap_none, hG_on_clean _ (subst_killZeroOneSubst_mirrorNovikov a k hmN ha hk),
        ← mirrorSubstMap_none, subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk none,
        MvPowerSeries.subst_X hhas_k]; rfl
    | some p =>
      let T := mirrorCoordTail a k (by omega) p
      have hsplit : mirrorSubstMap a k hmN (some p) = MvPowerSeries.X (some p) + T := by
        rw [mirrorSubstMap_some]
        change mirrorCoordSeries a k _ p =
          MvPowerSeries.X (some p) + (mirrorCoordSeries a k _ p - MvPowerSeries.X (some p)); ring
      rw [hsplit, MvPowerSeries.subst_add hhas_G, MvPowerSeries.subst_X hhas_G,
        hG_on_clean T (subst_killZeroOneSubst_mirrorCoordTail a k (by omega) ha hk p)]
      dsimp [G]; rw [add_assoc, ← MvPowerSeries.subst_add hhas_k]
      have hsum : (mirrorInvSubstMap a k hmN (some p) - MvPowerSeries.X (some p)) +
          MvPowerSeries.subst (mirrorInvSubstMap a k hmN) T =
          MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (mirrorSubstMap a k hmN (some p)) -
            MvPowerSeries.X (some p) := by
        rw [hsplit, MvPowerSeries.subst_add hhas_inv, MvPowerSeries.subst_X hhas_inv]; ring
      rw [hsum, subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk (some p), sub_self,
        ← MvPowerSeries.substAlgHom_apply hhas_k, map_zero, add_zero]
  have hG_eq : G = mirrorInvSubstMap a k hmN := by
    funext v
    have hid := congrArg (MvPowerSeries.subst G)
      (subst_mirrorSubstMap_mirrorInvSubstMap a k hmN ha hk v)
    rw [MvPowerSeries.subst_comp_subst_apply hhas_sub hhas_G, funext hG_left,
      MvPowerSeries.subst_self, id_eq, MvPowerSeries.subst_X hhas_G] at hid
    exact hid.symm
  refine ⟨congr_fun hG_eq none, fun p ↦ ?_⟩
  have hp := congr_fun hG_eq (some p); dsimp [G] at hp; linear_combination hp

/-- `mirrorInvSubstMap a k hmN none` has zero coefficient whenever $t_0$ or $t_1$ appears with
nonzero exponent (`∃ p < 2, e (some p) ≠ 0`). -/
theorem coeff_mirrorInvSubstMap_none_eq_zero_of_lt_two {N m : ℕ} {a : Fin N → ℕ}
    {k : Fin m → ℕ} {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    {e : MirrorVar N m →₀ ℕ} (he : ¬ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0) :
    MvPowerSeries.coeff e (mirrorInvSubstMap a k hmN none) = 0 := by
  rw [← (mirrorInvSubstMap_eq_killZeroOne_form a k hmN ha hk).1,
    coeff_subst_killZeroOneSubst, ite_eq_right he]

/-- `mirrorInvSubstMap a k hmN (some p) - X (some p)` has zero coefficient whenever $t_0$ or
$t_1$ appears with nonzero exponent (`∃ q < 2, e (some q) ≠ 0`). -/
theorem coeff_mirrorInvSubstMap_some_sub_X_eq_zero_of_lt_two {N m : ℕ} {a : Fin N → ℕ}
    {k : Fin m → ℕ} {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    (p : Fin (N - m)) {e : MirrorVar N m →₀ ℕ}
    (he : ¬ ∀ q : Fin (N - m), q.val < 2 → e (some q) = 0) :
    MvPowerSeries.coeff e
      (mirrorInvSubstMap a k hmN (some p) - MvPowerSeries.X (some p)) = 0 := by
  rw [← (mirrorInvSubstMap_eq_killZeroOne_form a k hmN ha hk).2 p,
    coeff_subst_killZeroOneSubst, ite_eq_right he]

/-- Substituting `mirrorInvSubstMap` into a series `H` that vanishes at `q^0` and is independent
of $x_0, x_1$ preserves both vanishing at `Q^0` and independence of $t_0, t_1$. -/
theorem subst_mirrorInvSubstMap_vanishes_zero_and_lt_two {N m : ℕ} {a : Fin N → ℕ}
    {k : Fin m → ℕ} {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    {H : MvPowerSeries (MirrorVar N m) ℂ}
    (hH0 : ∀ e : MirrorVar N m →₀ ℕ, e none = 0 → MvPowerSeries.coeff e H = 0)
    (hH2 : ∀ e : MirrorVar N m →₀ ℕ,
      (¬ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0) → MvPowerSeries.coeff e H = 0) :
    (∀ e : MirrorVar N m →₀ ℕ, e none = 0 →
      MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H) = 0) ∧
    (∀ e : MirrorVar N m →₀ ℕ,
      (¬ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0) →
      MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H) = 0) := by
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hhas_k := hasSubst_killZeroOneSubst (N := N) (m := m)
  have hhas_ik := hasSubst_subst_killZeroOne a k hmN ha hk
  have hinv0_none : ∀ e : MirrorVar N m →₀ ℕ, e none = 0 →
      MvPowerSeries.coeff e (mirrorInvSubstMap a k hmN none) = 0 := by
    intro e he0
    rw [← mirrorInvSubstMap_coeff_eq_approx a k hmN ha hk none e (by omega : e none ≤ 0)]
    change MvPowerSeries.coeff e (MvPowerSeries.X none) = 0
    rw [MvPowerSeries.coeff_X, ite_eq_right]
    intro h; subst h; simp at he0
  refine ⟨fun e he0 ↦ ?_, fun e he2 ↦ ?_⟩
  · rw [MvPowerSeries.coeff_subst hhas_inv, finsum_eq_zero_of_forall_eq_zero]
    intro d
    rcases Nat.eq_zero_or_pos (d none) with hd0 | hdpos
    · rw [hH0 d hd0, zero_smul]
    · have hprod0 : MvPowerSeries.coeff e
          (d.prod fun s r ↦ (mirrorInvSubstMap a k hmN s) ^ r) = 0 := by
        have hord_none : 1 ≤ (mirrorInvSubstMap a k hmN none).weightedOrder
            (novikovWeight N m) := by
          refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e' he' ↦ ?_
          rw [novikovWeight_eq_none, Nat.lt_one_iff] at he'
          exact hinv0_none e' he'
        have hmem : (none : MirrorVar N m) ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
        rw [Finsupp.prod, ← Finset.mul_prod_erase d.support _ hmem]
        apply coeff_eq_zero_of_novikov_lt (d := 1) _ (by omega)
        refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
        refine le_trans ?_ le_self_add
        calc (1 : ℕ∞) ≤ (d none : ℕ∞) := by exact_mod_cast hdpos
          _ = d none • (1 : ℕ∞) := by simp
          _ ≤ d none • (mirrorInvSubstMap a k hmN none).weightedOrder (novikovWeight N m) :=
            nsmul_le_nsmul_right hord_none (d none)
          _ ≤ (mirrorInvSubstMap a k hmN none ^ d none).weightedOrder (novikovWeight N m) :=
            MvPowerSeries.le_weightedOrder_pow (novikovWeight N m) (d none)
      rw [hprod0, smul_zero]
  · have hHk : MvPowerSeries.subst killZeroOneSubst H = H := subst_killZeroOneSubst_eq_self hH2
    have hinv_k := mirrorInvSubstMap_eq_killZeroOne_form a k hmN ha hk
    have hcomp : (fun v ↦ MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (killZeroOneSubst v)) =
        (fun v ↦ MvPowerSeries.subst killZeroOneSubst
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (killZeroOneSubst v))) := by
      funext v
      cases v with
      | none =>
        simp [killZeroOneSubst, MvPowerSeries.subst_X hhas_inv, hinv_k.1]
      | some p =>
        dsimp [killZeroOneSubst]
        split_ifs with hp2
        · rw [← MvPowerSeries.substAlgHom_apply hhas_inv, map_zero,
            ← MvPowerSeries.substAlgHom_apply hhas_k, map_zero]
        · rw [MvPowerSeries.subst_X hhas_inv]
          have hp := hinv_k.2 p
          rw [MvPowerSeries.subst_sub hhas_k, MvPowerSeries.subst_X hhas_k] at hp
          dsimp [killZeroOneSubst] at hp
          rw [ite_eq_right hp2] at hp
          linear_combination -hp
    have hlhs : MvPowerSeries.subst killZeroOneSubst
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H) =
        MvPowerSeries.subst (fun v ↦ MvPowerSeries.subst killZeroOneSubst
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (killZeroOneSubst v))) H := by
      conv_lhs => rw [← hHk]
      rw [MvPowerSeries.subst_comp_subst_apply hhas_k hhas_inv,
        MvPowerSeries.subst_comp_subst_apply hhas_ik hhas_k]
    have hrhs : MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H =
        MvPowerSeries.subst (fun v ↦ MvPowerSeries.subst killZeroOneSubst
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (killZeroOneSubst v))) H := by
      conv_lhs => rw [← hHk]
      rw [MvPowerSeries.subst_comp_subst_apply hhas_k hhas_inv, hcomp]
    have hfixed := hlhs.trans hrhs.symm
    rw [← hfixed, coeff_subst_killZeroOneSubst, ite_eq_right he2]

end

end MirrorMapInversion

/-! ### 2. Genus-0 Mirror Identity (Conjecture 3.1) and Rational Curve Divisor Counts -/

section GenusZeroMirrorConjecture

noncomputable section

/-- Mirror-inverted genus-$0$ two-point series
`subst (mirrorInvSubstMap a k hmN) (perturbedTwoPointB a k α β)`. -/
def mirrorGenusZeroTwoPointSeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (α β : ℕ) : MvPowerSeries (MirrorVar N m) ℂ :=
  MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (perturbedTwoPointB a k α β)

theorem mirrorGenusZeroTwoPointSeries_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (α β : ℕ) :
    mirrorGenusZeroTwoPointSeries a k hmN α β =
      MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (perturbedTwoPointB a k α β) := rfl

/-- Mirror-predicted genus-$0$ Gromov–Witten invariant
$\langle \mathcal{O}_{h^\alpha} \mathcal{O}_{h^\beta} \prod_p (\mathcal{O}_{h^p})^{n_p}
\rangle_{0, d}$ extracted from `mirrorGenusZeroTwoPointSeries` with factorial normalization. -/
def mirrorGWZero {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) (α β d : ℕ)
    (n : Fin (N - m) → ℕ) : ℂ :=
  ((multiFactorial n : ℕ) : ℂ) *
    MvPowerSeries.coeff (mirrorExponent d n) (mirrorGenusZeroTwoPointSeries a k hmN α β)

theorem mirrorGWZero_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) (α β d : ℕ)
    (n : Fin (N - m) → ℕ) :
    mirrorGWZero a k hmN α β d n =
      ((multiFactorial n : ℕ) : ℂ) *
        MvPowerSeries.coeff (mirrorExponent d n) (mirrorGenusZeroTwoPointSeries a k hmN α β) := rfl

/-- A-model perturbed two-point generating series formed from genus-$0$ Gromov–Witten invariants
`gwZero : ℕ → (Fin (N - m) → ℕ) → ℂ` (with `Q = e^{t_1}` as the `none` variable and `t_p` as
`some p`, so $d \ge 1$ terms carry $n_0 = n_1 = 0$ matching Section 3, line 222). -/
def perturbedTwoPointA {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) (α β : ℕ)
    (gwZero : ℕ → (Fin (N - m) → ℕ) → ℂ) : MvPowerSeries (MirrorVar N m) ℂ :=
  fun e ↦
    if _he0 : e none = 0 then
      if ∃ c : Fin (N - m),
          (fun p ↦ e (some p)) = Pi.single c 1 ∧ α + β + c.val = N - m - 1 then
        (∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))
      else 0
    else if e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0 then
      gwZero (e none) (stripZeroOne (fun p ↦ e (some p))) /
        ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ)
    else 0

/-- **Genus-0 Mirror Identity** for `a, k` and `gwZero : ℕ → ℕ → ℕ → (Fin (N - m) → ℕ) → ℂ`:
under `mirrorSubstMap a k hmN`, the B-model perturbed two-point series equals the A-model series
`perturbedTwoPointA a k hmN α β (gwZero α β)`. -/
def GenusZeroMirrorIdentity {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (gwZero : ℕ → ℕ → ℕ → (Fin (N - m) → ℕ) → ℂ) : Prop :=
  ∀ α β : ℕ,
    perturbedTwoPointB a k α β =
      MvPowerSeries.subst (mirrorSubstMap a k hmN)
        (perturbedTwoPointA a k hmN α β (gwZero α β))

/-- Unfolding lemma for `GenusZeroMirrorIdentity`. -/
theorem genusZeroMirrorIdentity_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (gwZero : ℕ → ℕ → ℕ → (Fin (N - m) → ℕ) → ℂ) :
    GenusZeroMirrorIdentity a k hmN gwZero ↔
      ∀ α β : ℕ,
        perturbedTwoPointB a k α β =
          MvPowerSeries.subst (mirrorSubstMap a k hmN)
            (perturbedTwoPointA a k hmN α β (gwZero α β)) :=
  Iff.rfl

/-- **Exact extraction of genus-$0$ Gromov–Witten invariants from the genus-$0$ mirror identity**:
if `GenusZeroMirrorIdentity a k hmN gwZero` holds (and `a, k ≥ 1`), then for every `d ≥ 1` and
every stripped multiplicity `n` (`n 0 = 0`, `n 1 = 0`), `gwZero α β d (stripZeroOne n)` equals
`mirrorGWZero a k hmN α β d (stripZeroOne n)`. -/
theorem gwZero_stripZeroOne_eq_mirrorGWZero_of_mirrorIdentity {N m : ℕ} {a : Fin N → ℕ}
    {k : Fin m → ℕ} {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    {gwZero : ℕ → ℕ → ℕ → (Fin (N - m) → ℕ) → ℂ}
    (hconj : GenusZeroMirrorIdentity a k hmN gwZero) (α β : ℕ) {d : ℕ} (_hd : 1 ≤ d)
    (n : Fin (N - m) → ℕ) :
    gwZero α β d (stripZeroOne n) = mirrorGWZero a k hmN α β d (stripZeroOne n) := by
  have hhas_sub := hasSubst_mirrorSubstMap a k hmN
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hid := congrArg (MvPowerSeries.subst (mirrorInvSubstMap a k hmN)) (hconj α β)
  rw [MvPowerSeries.subst_comp_subst_apply hhas_sub hhas_inv] at hid
  have hcomp : (fun s ↦ MvPowerSeries.subst (mirrorInvSubstMap a k hmN)
        (mirrorSubstMap a k hmN s)) = MvPowerSeries.X :=
    funext fun s ↦ subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk s
  rw [hcomp, MvPowerSeries.subst_self, id_eq] at hid
  have hcoeff := congrArg (MvPowerSeries.coeff (mirrorExponent d (stripZeroOne n))) hid
  change MvPowerSeries.coeff (mirrorExponent d (stripZeroOne n))
      (mirrorGenusZeroTwoPointSeries a k hmN α β) =
      MvPowerSeries.coeff (mirrorExponent d (stripZeroOne n))
        (perturbedTwoPointA a k hmN α β (gwZero α β)) at hcoeff
  have hpos : (mirrorExponent d (stripZeroOne n)) none ≠ 0 := by
    rw [mirrorExponent_none]; omega
  rw [mirrorGWZero, hcoeff]
  have hA : MvPowerSeries.coeff (mirrorExponent d (stripZeroOne n))
      (perturbedTwoPointA a k hmN α β (gwZero α β)) =
      if (mirrorExponent d (stripZeroOne n)) (some ⟨0, by omega⟩) = 0 ∧
          (mirrorExponent d (stripZeroOne n)) (some ⟨1, by omega⟩) = 0 then
        gwZero α β ((mirrorExponent d (stripZeroOne n)) none)
          (stripZeroOne (fun p ↦ (mirrorExponent d (stripZeroOne n)) (some p))) /
          ((multiFactorial (fun p ↦ (mirrorExponent d (stripZeroOne n)) (some p)) : ℕ) : ℂ)
      else 0 :=
    dite_eq_right hpos
  rw [hA, mirrorExponent_none]
  have hs0 : (mirrorExponent d (stripZeroOne n)) (some ⟨0, by omega⟩) = 0 := by
    rw [mirrorExponent_some, stripZeroOne_apply]; simp
  have hs1 : (mirrorExponent d (stripZeroOne n)) (some ⟨1, by omega⟩) = 0 := by
    rw [mirrorExponent_some, stripZeroOne_apply]; simp
  have hsn : (fun p ↦ (mirrorExponent d (stripZeroOne n)) (some p)) = stripZeroOne n := by
    ext p; exact mirrorExponent_some d (stripZeroOne n) p
  rw [ite_eq_left ⟨hs0, hs1⟩, hsn, stripZeroOne_idempotent]
  have hfac : ((multiFactorial (stripZeroOne n) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_pos (stripZeroOne n)).ne'
  field_simp [hfac]

/-- Assembling `perturbedTwoPointA` from `mirrorGWZero` reproduces the mirror-inverted series
`mirrorGenusZeroTwoPointSeries` identically. -/
theorem perturbedTwoPointA_mirrorGWZero {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (α β : ℕ) :
    perturbedTwoPointA a k hmN α β (mirrorGWZero a k hmN α β) =
      mirrorGenusZeroTwoPointSeries a k hmN α β := by
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  let κ : ℂ := (∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))
  let P₀ : MvPowerSeries (MirrorVar N m) ℂ :=
    if hle : α + β ≤ N - m - 1 then
      κ • MvPowerSeries.X (some ⟨N - m - 1 - (α + β), by omega⟩)
    else 0
  let H : MvPowerSeries (MirrorVar N m) ℂ := perturbedTwoPointB a k α β - P₀
  have hP₀_coeff0 : ∀ e : MirrorVar N m →₀ ℕ, e none = 0 →
      MvPowerSeries.coeff e P₀ = MvPowerSeries.coeff e (perturbedTwoPointB a k α β) := by
    intro e he0
    rw [perturbedTwoPointB_classical_sum a k α β e he0]
    dsimp only [P₀]
    by_cases hle : α + β ≤ N - m - 1
    · rw [dite_eq_left hle, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X]
      let c₀ : Fin (N - m) := ⟨N - m - 1 - (α + β), by omega⟩
      by_cases hec : e = Finsupp.single (some c₀) 1
      · have hex : ∃ c : Fin (N - m), (fun p ↦ e (some p)) = Pi.single c 1 ∧
            α + β + c.val = N - m - 1 :=
          ⟨c₀, by ext p; rw [hec]; by_cases hp : p = c₀ <;> simp [hp], by dsimp [c₀]; omega⟩
        rw [ite_eq_left hec, ite_eq_left hex]; simp [κ]
      · rw [ite_eq_right hec, mul_zero, ite_eq_right]
        rintro ⟨c, hc, hsum⟩; apply hec
        have hc_eq : c = c₀ := Fin.ext (by dsimp [c₀]; omega)
        subst hc_eq; ext (_ | p)
        · simp [he0]
        · rw [congr_fun hc p]; by_cases hp : p = c₀ <;> simp [hp]
    · rw [dite_eq_right hle, map_zero, ite_eq_right]
      rintro ⟨c, _, hsum⟩; omega
  have hH0 : ∀ e : MirrorVar N m →₀ ℕ, e none = 0 → MvPowerSeries.coeff e H = 0 := by
    intro e he0; dsimp [H]; rw [map_sub, hP₀_coeff0 e he0, sub_self]
  have hH2 : ∀ e : MirrorVar N m →₀ ℕ,
      (¬ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0) → MvPowerSeries.coeff e H = 0 := by
    intro e he2
    rcases Nat.eq_zero_or_pos (e none) with he0 | hepos
    · exact hH0 e he0
    · have hP0 : MvPowerSeries.coeff e P₀ = 0 := by
        dsimp only [P₀]; split_ifs with hle
        · rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X, ite_eq_right, mul_zero]
          intro h; subst h; simp at hepos
        · rfl
      dsimp [H]; rw [map_sub, hP0, sub_zero, coeff_perturbedTwoPointB,
        ite_eq_right (fun h ↦ h.elim (by omega) he2)]
  obtain ⟨hSH0, hSH2⟩ := subst_mirrorInvSubstMap_vanishes_zero_and_lt_two ha hk hH0 hH2
  have hsplit : mirrorGenusZeroTwoPointSeries a k hmN α β =
      MvPowerSeries.subst (mirrorInvSubstMap a k hmN) P₀ +
        MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H := by
    rw [mirrorGenusZeroTwoPointSeries_def, ← MvPowerSeries.subst_add hhas_inv]
    congr 1; dsimp [H]; ring
  ext e
  by_cases he0 : e none = 0
  · have hA0 : MvPowerSeries.coeff e (perturbedTwoPointA a k hmN α β (mirrorGWZero a k hmN α β)) =
        MvPowerSeries.coeff e (perturbedTwoPointB a k α β) := by
      rw [perturbedTwoPointB_classical_sum a k α β e he0]
      exact dite_eq_left he0
    have hSP0 : MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) P₀) =
        MvPowerSeries.coeff e P₀ := by
      dsimp only [P₀]; split_ifs with hle
      · rw [MvPowerSeries.subst_smul hhas_inv, MvPowerSeries.subst_X hhas_inv,
          MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul,
          mirrorInvSubstMap_coeff_eq_of_mod_novikov a k hmN ha hk _ he0]
      · rw [← MvPowerSeries.substAlgHom_apply hhas_inv, map_zero]
    rw [hA0, hsplit, map_add, hSP0, hSH0 e he0, add_zero, hP₀_coeff0 e he0]
  · have hApos : MvPowerSeries.coeff e (perturbedTwoPointA a k hmN α β
          (mirrorGWZero a k hmN α β)) =
        if e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0 then
          mirrorGWZero a k hmN α β (e none) (stripZeroOne (fun p ↦ e (some p))) /
            ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ)
        else 0 := dite_eq_right he0
    rw [hApos]
    by_cases h01 : e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0
    · rw [ite_eq_left h01]
      have hstrip : stripZeroOne (fun p ↦ e (some p)) = fun p ↦ e (some p) := by
        ext p; rw [stripZeroOne_apply]; split_ifs with hp2
        · rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
          · exact (Fin.ext hp0 : p = ⟨0, by omega⟩) ▸ h01.1.symm
          · exact (Fin.ext (show p.val = 1 by omega) : p = ⟨1, by omega⟩) ▸ h01.2.symm
        · rfl
      rw [hstrip, mirrorGWZero_def, ← eq_mirrorExponent e]
      have hfac : ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (multiFactorial_pos _).ne'
      field_simp [hfac]
    · rw [ite_eq_right h01, hsplit, map_add]
      have hlt2 : ¬ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0 := fun hall ↦
        h01 ⟨hall ⟨0, by omega⟩ (by simp), hall ⟨1, by omega⟩ (by simp)⟩
      have hSP0 : MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) P₀) =
          0 := by
        dsimp only [P₀]; split_ifs with hle
        · let c₀ : Fin (N - m) := ⟨N - m - 1 - (α + β), by omega⟩
          rw [MvPowerSeries.subst_smul hhas_inv, MvPowerSeries.subst_X hhas_inv,
            MvPowerSeries.coeff_smul]
          have hsub := coeff_mirrorInvSubstMap_some_sub_X_eq_zero_of_lt_two (a := a) (k := k)
            (hmN := hmN) ha hk c₀ hlt2
          have hX0 : MvPowerSeries.coeff e
              (MvPowerSeries.X (some c₀) : MvPowerSeries (MirrorVar N m) ℂ) = 0 := by
            rw [MvPowerSeries.coeff_X, ite_eq_right]
            intro h; subst h; simp at he0
          rw [map_sub, hX0, sub_zero] at hsub
          rw [hsub, mul_zero]
        · rw [← MvPowerSeries.substAlgHom_apply hhas_inv, map_zero, map_zero]
      rw [hSP0, hSH2 e hlt2, add_zero]

/-- **Unconditional satisfiability (non-vacuity) of Conjecture 3.1 (`GenusZeroMirrorIdentity`)**:
for any weights `a ≥ 1` and degrees `k ≥ 1`, `mirrorGWZero a k hmN` satisfies
`GenusZeroMirrorIdentity a k hmN (mirrorGWZero a k hmN)`. -/
theorem genusZeroMirrorIdentity_mirrorGWZero {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    GenusZeroMirrorIdentity a k hmN (mirrorGWZero a k hmN) := by
  intro α β
  rw [perturbedTwoPointA_mirrorGWZero ha hk α β, mirrorGenusZeroTwoPointSeries_def,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_mirrorInvSubstMap a k hmN ha hk)
      (hasSubst_mirrorSubstMap a k hmN),
    funext (subst_mirrorSubstMap_mirrorInvSubstMap a k hmN ha hk),
    MvPowerSeries.subst_self, id_eq]

/-- **Two-way characterization of Conjecture 3.1 (`GenusZeroMirrorIdentity`)**:
`GenusZeroMirrorIdentity a k hmN gwZero` holds if and only if for every `α, β`, every `d ≥ 1`,
and every multiplicity tuple `n`, `gwZero α β d (stripZeroOne n)` equals
`mirrorGWZero a k hmN α β d (stripZeroOne n)`. -/
theorem genusZeroMirrorIdentity_iff {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    (gwZero : ℕ → ℕ → ℕ → (Fin (N - m) → ℕ) → ℂ) :
    GenusZeroMirrorIdentity a k hmN gwZero ↔
      ∀ α β : ℕ, ∀ {d : ℕ}, 1 ≤ d → ∀ n : Fin (N - m) → ℕ,
        gwZero α β d (stripZeroOne n) = mirrorGWZero a k hmN α β d (stripZeroOne n) := by
  refine ⟨fun h α β _ hd n ↦ gwZero_stripZeroOne_eq_mirrorGWZero_of_mirrorIdentity ha hk h α β hd n,
    fun h ↦ ?_⟩
  have hbase := genusZeroMirrorIdentity_mirrorGWZero (hmN := hmN) ha hk
  intro α β
  rw [hbase α β]
  congr 1
  ext e
  by_cases he0 : e none = 0
  · rw [show MvPowerSeries.coeff e (perturbedTwoPointA a k hmN α β
          (mirrorGWZero a k hmN α β)) = _ from dite_eq_left he0,
      show MvPowerSeries.coeff e (perturbedTwoPointA a k hmN α β (gwZero α β)) = _
        from dite_eq_left he0]
  · rw [show MvPowerSeries.coeff e (perturbedTwoPointA a k hmN α β
          (mirrorGWZero a k hmN α β)) = _ from dite_eq_right he0,
      show MvPowerSeries.coeff e (perturbedTwoPointA a k hmN α β (gwZero α β)) = _
        from dite_eq_right he0]
    split_ifs with h01
    · rw [h α β (Nat.one_le_iff_ne_zero.mpr he0)]
    · rfl

/-- Mirror-predicted rational curve count $n_d$ (Gopakumar–Vafa BPS invariant at genus $0$,
Equation (5.4)) on a Calabi–Yau complete intersection, extracted via Möbius inversion
(`AlgebraicGeometry.gwToGopakumarVafa`) from the divisor-normalized two-point invariant
`m' ↦ mirrorGWZero a k hmN 1 1 m' 0 / (m' : ℂ) ^ 2`. -/
def mirrorRationalCurveCount {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (d : ℕ) : ℂ :=
  AlgebraicGeometry.gwToGopakumarVafa
    (fun m' ↦ mirrorGWZero a k hmN 1 1 m' 0 / (m' : ℂ) ^ 2) d

theorem mirrorRationalCurveCount_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (d : ℕ) :
    mirrorRationalCurveCount a k hmN d =
      AlgebraicGeometry.gwToGopakumarVafa
        (fun m' ↦ mirrorGWZero a k hmN 1 1 m' 0 / (m' : ℂ) ^ 2) d := rfl

/-- **Calabi–Yau rational curve divisor-sum identity (Equation (5.4))**: for every $d \ge 1$,
`d * mirrorGWZero a k hmN 1 1 d 0 = ∑ r ∈ d.divisors, r^3 * mirrorRationalCurveCount a k hmN r`. -/
theorem mul_mirrorGWZero_one_one_eq_sum_divisors {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) {d : ℕ} (hd : d ≠ 0) :
    (d : ℂ) * mirrorGWZero a k hmN 1 1 d 0 =
      ∑ r ∈ d.divisors, (r : ℂ) ^ 3 * mirrorRationalCurveCount a k hmN r := by
  let gwPos : ℕ → ℂ :=
    fun m' ↦ if m' = 0 then 0 else mirrorGWZero a k hmN 1 1 m' 0 / (m' : ℂ) ^ 2
  have hinv := congrFun (AlgebraicGeometry.gopakumarVafaToGW_gwToGopakumarVafa (N := gwPos) rfl) d
  have hgwPos_d : gwPos d = mirrorGWZero a k hmN 1 1 d 0 / (d : ℂ) ^ 2 := ite_eq_right hd
  have hgw_inv_eq : AlgebraicGeometry.gwToGopakumarVafa gwPos =
      mirrorRationalCurveCount a k hmN := by
    ext r
    simp only [AlgebraicGeometry.gwToGopakumarVafa_def, mirrorRationalCurveCount]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk'dvd : k' ∣ r := (Nat.mem_divisors.mp hk').1
    have hr0 : r ≠ 0 := (Nat.mem_divisors.mp hk').2
    have hq_ne : r / k' ≠ 0 := by
      have hk'_le : k' ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hk'dvd
      have hk'_pos : 0 < k' := Nat.pos_of_dvd_of_pos hk'dvd (Nat.pos_of_ne_zero hr0)
      exact (Nat.div_pos hk'_le hk'_pos).ne'
    simp [gwPos, hq_ne]
  rw [hgw_inv_eq, hgwPos_d] at hinv
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hmul_d3 : (d : ℂ) * mirrorGWZero a k hmN 1 1 d 0 =
      (d : ℂ) ^ 3 * (mirrorGWZero a k hmN 1 1 d 0 / (d : ℂ) ^ 2) := by
    field_simp [hd_ne]
  rw [hmul_d3, ← hinv, AlgebraicGeometry.gopakumarVafaToGW_def, Finset.mul_sum]
  refine Finset.sum_bij (fun k' _ ↦ d / k') ?_ ?_ ?_ ?_
  · intro k' hk'
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk').1, hd⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hd1 : k₁ ∣ d := (Nat.mem_divisors.mp hk₁).1
    have hd2 : k₂ ∣ d := (Nat.mem_divisors.mp hk₂).1
    have hmul : k₁ * (d / k₁) = k₂ * (d / k₂) := by
      rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    rw [heq] at hmul
    have hpos : 0 < d / k₂ := by
      have hk2_pos : 0 < k₂ := Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hd)
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hd2) hk2_pos
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · intro r hr
    refine ⟨d / r, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hr).1, hd⟩, ?_⟩
    exact Nat.div_div_self (Nat.mem_divisors.mp hr).1 hd
  · intro k' hk'
    have hkd : k' ∣ d := (Nat.mem_divisors.mp hk').1
    have hk'0 : (k' : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hkd (Nat.pos_of_ne_zero hd)).ne'
    have hmul_eq : (d : ℂ) = (k' : ℂ) * ((d / k' : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hkd).symm
    have hrat : algebraMap ℚ ℂ (1 / (k' : ℚ) ^ 3) = 1 / (k' : ℂ) ^ 3 := by
      simp [Rat.cast_def]
    rw [hrat, hmul_eq, mul_pow]
    field_simp [hk'0]

/-- Degree-$1$ rational curve count formula $n_1 = \langle \mathcal{O}_h^2 \rangle_{0, 1}$. -/
theorem mirrorRationalCurveCount_one {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) :
    mirrorRationalCurveCount a k hmN 1 = mirrorGWZero a k hmN 1 1 1 0 := by
  have h1 := mul_mirrorGWZero_one_one_eq_sum_divisors a k hmN one_ne_zero
  rw [Nat.divisors_one, Finset.sum_singleton] at h1
  norm_num at h1
  exact h1.symm

/-- Degree-$2$ rational curve count formula
$n_2 = \frac{1}{8}(2 \langle \mathcal{O}_h^2 \rangle_{0, 2} -
\langle \mathcal{O}_h^2 \rangle_{0, 1})$. -/
theorem mirrorRationalCurveCount_two {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) :
    mirrorRationalCurveCount a k hmN 2 =
      (2 * mirrorGWZero a k hmN 1 1 2 0 - mirrorGWZero a k hmN 1 1 1 0) / 8 := by
  have h2 := mul_mirrorGWZero_one_one_eq_sum_divisors a k hmN (by decide : (2 : ℕ) ≠ 0)
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hdiv2, Finset.sum_pair (by decide), mirrorRationalCurveCount_one] at h2
  push_cast at h2
  linear_combination -h2 / 8

end

end GenusZeroMirrorConjecture

end Papers.arxiv_2504_14273

end
