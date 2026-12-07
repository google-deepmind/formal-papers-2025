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

public import Papers.arxiv_2504_14273.EllipticVirtualConstants
public import Papers.arxiv_2504_14273.GenusZeroMirrorMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Elliptic Selection Rules, String/Divisor Laws, and Appendix A Vanishing

This module formalizes under standard Lean axioms the structural properties of the genus-$1$
elliptic virtual structure constants $w(\prod_{p=0}^{N-m-1} (\mathcal{O}_{h^p})^{n_p})_{1, d}$:
the genus-$1$ topological selection rule, string and divisor reductions, the degree-$1$ univariate
reduction, and the complete Appendix A proof of vanishing of Type (iii) star-graph residues on
Calabi–Yau complete intersections.

## Main declarations

- **Genus-$1$ selection rules**: `resTypeI_eq_zero_of_not_sel`, `resTypeII_eq_zero_of_not_sel`,
  `resTypeIII_eq_zero_of_not_sel`, `ellipticVirtualConst_eq_zero_of_not_sel`,
  `ellipticVirtualConst_selectionRule`.
- **Genus-$1$ string, divisor, and degree-$1$ reduction**: `ellipticVirtualConst_string_divisor`,
  `ellipticVirtualConst_one_eq_of_sel`.
- **Calabi–Yau Type (iii) vanishing**:
  `eq_zero_of_satisfiesGWSelectionRule_one_isCalabiYau`,
  `residue_w_integrandTypeIII_eq_zero_of_isCalabiYau`, `resTypeIII_eq_zero_of_isCalabiYau`,
  `ellipticVirtualConst_of_isCalabiYau`.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):

- Section 3, lines 262–275: `ellipticVirtualConst_selectionRule`,
  `ellipticVirtualConst_string_divisor`.
- Section 4, lines 383–395: `ellipticVirtualConst_one_eq_of_sel`.
- Section 5.2, lines 594–597 & Appendix A, lines 993–1040:
  `residue_w_integrandTypeIII_eq_zero_of_isCalabiYau`, `resTypeIII_eq_zero_of_isCalabiYau`,
  `ellipticVirtualConst_of_isCalabiYau`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Genus-1 Topological Selection Rule -/

section SelectionRule

private lemma prod_zpow_eq_zpow_sum_loc {ι : Type*} (s : Finset ι) {c : ℂ} (hc : c ≠ 0)
    (e : ι → ℤ) :
    (∏ i ∈ s, c ^ (e i)) = c ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hc]

private lemma sum_fin_list_get_loc (dims : List ℕ) :
    ∑ i : Fin dims.length, dims.get i = dims.sum := by
  induction dims with
  | nil => simp
  | cons d ds ih =>
    rw [List.sum_cons]
    have h := Fin.sum_univ_succ (fun i : Fin (d :: ds).length ↦ (d :: ds).get i)
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ] at h ih ⊢
    rw [h, ih]

private lemma armChainFactor_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (dims : List ℕ)
    (z₀ : ℂ) (zs : ArmVars dims) :
    armChainFactor a k dims z₀ zs =
      (∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / (zs i j) ^ N) *
        (∏ i : Fin dims.length,
          if h0 : 0 < dims.get i then
            (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
              (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀))
          else 1) *
        (∏ i : Fin dims.length,
          ∏ j : Fin (dims.get i - 1),
            (∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)) /
              (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
                (2 * zs i ⟨j.val, by omega⟩ -
                  armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
                ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)) :=
  rfl

private lemma prod_polyE_div_polyQ_smul_loc {N m : ℕ} (a : Fin N → ℕ) (ha : ∀ i, 0 < a i)
    (k : Fin m → ℕ) {c : ℂ} (hc : c ≠ 0) (x y : ℂ) :
    ((∏ l : Fin m, polyE (k l) (c * x) (c * y)) / polyQ a (c * x) (c * y)) =
      c ^ ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (m : ℤ) + (N : ℤ)) *
        ((∏ l : Fin m, polyE (k l) x y) / polyQ a x y) := by
  have hE : (∏ l : Fin m, polyE (k l) (c * x) (c * y)) =
      c ^ (∑ l : Fin m, (k l + 1)) * ∏ l : Fin m, polyE (k l) x y := by
    simp_rw [polyE_smul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hEexp : ((∑ l : Fin m, (k l + 1) : ℕ) : ℤ) = (∑ l : Fin m, (k l : ℤ)) + (m : ℤ) := by
    push_cast [Finset.sum_add_distrib]; simp
  have hQexp : ((∑ i : Fin N, (a i - 1) : ℕ) : ℤ) = (∑ i : Fin N, (a i : ℤ)) - (N : ℤ) := by
    have hpt : ∀ i : Fin N, ((a i - 1 : ℕ) : ℤ) = (a i : ℤ) - 1 := fun i ↦ by
      have := ha i; omega
    push_cast; simp_rw [hpt, Finset.sum_sub_distrib]; simp
  rw [hE, polyQ_smul, ← zpow_natCast c (∑ l, (k l + 1)), ← zpow_natCast c (∑ i, (a i - 1)),
    hEexp, hQexp]
  have hexp : ((∑ l : Fin m, (k l : ℤ)) + (m : ℤ)) - ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ)) =
      (∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (m : ℤ) + (N : ℤ) := by ring
  have hz : c ^ ((∑ l : Fin m, (k l : ℤ)) + (m : ℤ)) / c ^ ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ)) =
      c ^ ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (m : ℤ) + (N : ℤ)) := by
    rw [← zpow_sub₀ hc, hexp]
  rw [← hz, mul_div_mul_comm]

private lemma armChainFactor_smul_dims {N m : ℕ} (a : Fin N → ℕ) (ha : ∀ i, 0 < a i)
    (k : Fin m → ℕ) (dims : List ℕ) (hpos : ∀ d ∈ dims, 0 < d) {c : ℂ} (hc : c ≠ 0)
    (z₀ : ℂ) (zs : ArmVars dims) :
    armChainFactor a k dims (c * z₀) (fun i j ↦ c * zs i j) =
      c ^ (((dims.sum : ℤ) * ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)))) +
        (m : ℤ) * (dims.length : ℤ) - (dims.sum : ℤ)) *
        armChainFactor a k dims z₀ zs := by
  let D : ℤ := (∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ))
  have h1 : (∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / (c * zs i j) ^ N) =
      c ^ (-(N : ℤ) * (dims.sum : ℤ)) *
        ∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / (zs i j) ^ N := by
    have hpt : ∀ i : Fin dims.length, ∀ j : Fin (dims.get i),
        1 / (c * zs i j) ^ N = c ^ (-(N : ℤ)) * (1 / (zs i j) ^ N) := fun i j ↦ by
      rw [mul_pow, zpow_neg, zpow_natCast]; field_simp [pow_ne_zero N hc]
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hexp : ∀ i : Fin dims.length,
        (c ^ (-(N : ℤ))) ^ (dims.get i) = c ^ (-(N : ℤ) * (dims.get i : ℤ)) :=
      fun i ↦ by rw [← zpow_natCast, ← zpow_mul]
    simp_rw [hexp, prod_zpow_eq_zpow_sum_loc _ hc, ← Finset.mul_sum]
    congr 3; exact_mod_cast sum_fin_list_get_loc dims
  have h2 : (∏ i : Fin dims.length,
        if h0 : 0 < dims.get i then
          (∏ l : Fin m, polyE (k l) (c * z₀) (c * zs i ⟨0, h0⟩)) /
            (polyQ a (c * z₀) (c * zs i ⟨0, h0⟩) * (c * zs i ⟨0, h0⟩ - c * z₀))
        else 1) =
      c ^ ((dims.length : ℤ) * (D + (m : ℤ) + (N : ℤ) - 1)) *
        (∏ i : Fin dims.length,
          if h0 : 0 < dims.get i then
            (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
              (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀))
          else 1) := by
    have hpt : ∀ i : Fin dims.length,
        (if h0 : 0 < dims.get i then
          (∏ l : Fin m, polyE (k l) (c * z₀) (c * zs i ⟨0, h0⟩)) /
            (polyQ a (c * z₀) (c * zs i ⟨0, h0⟩) * (c * zs i ⟨0, h0⟩ - c * z₀))
        else 1) =
        c ^ (D + (m : ℤ) + (N : ℤ) - 1) *
          (if h0 : 0 < dims.get i then
            (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
              (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀))
          else 1) := fun i ↦ by
      have h0 : 0 < dims.get i := hpos _ (List.get_mem _ _)
      rw [dite_eq_left h0, dite_eq_left h0]
      have hsub : c * zs i ⟨0, h0⟩ - c * z₀ = c * (zs i ⟨0, h0⟩ - z₀) := by ring
      rw [hsub, ← div_div, ← div_div (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)),
        prod_polyE_div_polyQ_smul_loc a ha k hc, zpow_sub_one₀ hc]
      dsimp [D]
      set E₁ := ∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)
      set Q₁ := polyQ a z₀ (zs i ⟨0, h0⟩)
      set S₁ := zs i ⟨0, h0⟩ - z₀
      simp only [div_eq_mul_inv, mul_inv]; ring
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← zpow_natCast, ← zpow_mul, mul_comm (D + (m : ℤ) + (N : ℤ) - 1)]
  have h3 : (∏ i : Fin dims.length,
        ∏ j : Fin (dims.get i - 1),
          (∏ l : Fin m, polyE (k l) (c * zs i ⟨j.val, by omega⟩)
              (c * zs i ⟨j.val + 1, by omega⟩)) /
            (polyQ a (c * zs i ⟨j.val, by omega⟩) (c * zs i ⟨j.val + 1, by omega⟩) *
              (2 * (c * zs i ⟨j.val, by omega⟩) -
                armPrevVar (c * z₀) (fun i' j' ↦ c * zs i' j') i ⟨j.val, by omega⟩ -
                c * zs i ⟨j.val + 1, by omega⟩) *
              ∏ l : Fin m, (k l : ℂ) * (c * zs i ⟨j.val, by omega⟩))) =
      c ^ ((D + (N : ℤ) - 1) * ((dims.sum : ℤ) - (dims.length : ℤ))) *
        (∏ i : Fin dims.length,
          ∏ j : Fin (dims.get i - 1),
            (∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩)
                (zs i ⟨j.val + 1, by omega⟩)) /
              (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
                (2 * zs i ⟨j.val, by omega⟩ -
                  armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
                ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)) := by
    have hpt : ∀ (i : Fin dims.length) (j : Fin (dims.get i - 1)),
        ((∏ l : Fin m, polyE (k l) (c * zs i ⟨j.val, by omega⟩)
            (c * zs i ⟨j.val + 1, by omega⟩)) /
          (polyQ a (c * zs i ⟨j.val, by omega⟩) (c * zs i ⟨j.val + 1, by omega⟩) *
            (2 * (c * zs i ⟨j.val, by omega⟩) -
              armPrevVar (c * z₀) (fun i' j' ↦ c * zs i' j') i ⟨j.val, by omega⟩ -
              c * zs i ⟨j.val + 1, by omega⟩) *
            ∏ l : Fin m, (k l : ℂ) * (c * zs i ⟨j.val, by omega⟩))) =
        c ^ (D + (N : ℤ) - 1) *
          ((∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩)
              (zs i ⟨j.val + 1, by omega⟩)) /
            (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
              (2 * zs i ⟨j.val, by omega⟩ -
                armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
              ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)) := fun i j ↦ by
      have hprop : 2 * (c * zs i ⟨j.val, by omega⟩) -
          armPrevVar (c * z₀) (fun i' j' ↦ c * zs i' j') i ⟨j.val, by omega⟩ -
          c * zs i ⟨j.val + 1, by omega⟩ =
          c * (2 * zs i ⟨j.val, by omega⟩ -
            armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) := by
        rw [armPrevVar_smul]; ring
      have hkprod : (∏ l : Fin m, (k l : ℂ) * (c * zs i ⟨j.val, by omega⟩)) =
          c ^ (m : ℤ) * ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩ := by
        have hptk : ∀ l : Fin m,
            (k l : ℂ) * (c * zs i ⟨j.val, by omega⟩) =
              c * ((k l : ℂ) * zs i ⟨j.val, by omega⟩) := fun _ ↦ by ring
        simp_rw [hptk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, zpow_natCast]
      rw [hprop, hkprod, mul_assoc (polyQ _ _ _)]
      rw [← div_div (∏ l : Fin m, polyE (k l) (c * _) (c * _))]
      rw [← div_div (∏ l : Fin m, polyE (k l) (zs i _) (zs i _))]
      rw [prod_polyE_div_polyQ_smul_loc a ha k hc]
      have hsub1 : c ^ (D + (N : ℤ) - 1) = c ^ (D + (m : ℤ) + (N : ℤ)) / (c * c ^ (m : ℤ)) := by
        rw [← zpow_one_add₀ hc, ← zpow_sub₀ hc]; congr 1; ring
      rw [hsub1]
      set P := 2 * zs i ⟨j.val, by omega⟩ -
        armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩
      set K := ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩
      have hcm : (c * P) * (c ^ (m : ℤ) * K) = (c * c ^ (m : ℤ)) * (P * K) := by ring
      rw [hcm, mul_div_mul_comm, div_div, div_div, mul_assoc (polyQ _ _ _) P K]
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle : ∀ i : Fin dims.length, 1 ≤ dims.get i := fun i ↦ hpos _ (List.get_mem _ _)
    have hsub_sum : (∑ i : Fin dims.length, ((dims.get i - 1 : ℕ) : ℤ)) =
        (dims.sum : ℤ) - (dims.length : ℤ) := by
      have hnat : (∑ i : Fin dims.length, (dims.get i - 1)) + dims.length = dims.sum := by
        calc
          (∑ i : Fin dims.length, (dims.get i - 1)) + dims.length
              = ∑ i : Fin dims.length, ((dims.get i - 1) + 1) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul, mul_one]
          _ = ∑ i : Fin dims.length, dims.get i :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
          _ = dims.sum := sum_fin_list_get_loc dims
      have hz : ((∑ i : Fin dims.length, (dims.get i - 1) : ℕ) : ℤ) + (dims.length : ℤ) =
          (dims.sum : ℤ) := by exact_mod_cast hnat
      rw [Nat.cast_sum] at hz; omega
    have hexp : ∀ i : Fin dims.length,
        (c ^ (D + (N : ℤ) - 1)) ^ (dims.get i - 1) =
          c ^ ((D + (N : ℤ) - 1) * ((dims.get i - 1 : ℕ) : ℤ)) :=
      fun i ↦ by rw [← zpow_natCast, ← zpow_mul]
    simp_rw [hexp, prod_zpow_eq_zpow_sum_loc _ hc, ← Finset.mul_sum, hsub_sum]
  change _ = _
  have hL := armChainFactor_def_loc a k dims (c * z₀) (fun i j ↦ c * zs i j)
  have hR := armChainFactor_def_loc a k dims z₀ zs
  rw [hL, hR, h1, h2, h3]
  have hexp : -(N : ℤ) * (dims.sum : ℤ) + (dims.length : ℤ) * (D + (m : ℤ) + (N : ℤ) - 1) +
      (D + (N : ℤ) - 1) * ((dims.sum : ℤ) - (dims.length : ℤ)) =
      (dims.sum : ℤ) * D + (m : ℤ) * (dims.length : ℤ) - (dims.sum : ℤ) := by ring
  set A1 := ∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / zs i j ^ N
  set A2 := ∏ i : Fin dims.length, if h0 : 0 < dims.get i then
    (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
      (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀)) else 1
  set A3 := ∏ i : Fin dims.length, ∏ j : Fin (dims.get i - 1),
    (∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)) /
      (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
        (2 * zs i ⟨j.val, by omega⟩ -
          armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
        ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)
  calc
    (c ^ (-(N : ℤ) * (dims.sum : ℤ)) * A1) *
        (c ^ ((dims.length : ℤ) * (D + (m : ℤ) + (N : ℤ) - 1)) * A2) *
        (c ^ ((D + (N : ℤ) - 1) * ((dims.sum : ℤ) - (dims.length : ℤ))) * A3)
        = (c ^ (-(N : ℤ) * (dims.sum : ℤ)) *
            c ^ ((dims.length : ℤ) * (D + (m : ℤ) + (N : ℤ) - 1)) *
            c ^ ((D + (N : ℤ) - 1) * ((dims.sum : ℤ) - (dims.length : ℤ)))) *
            (A1 * A2 * A3) := by ring
    _ = c ^ ((dims.sum : ℤ) * D + (m : ℤ) * (dims.length : ℤ) - (dims.sum : ℤ)) *
          (A1 * A2 * A3) := by rw [← zpow_add₀ hc, ← zpow_add₀ hc, hexp]

private lemma prod_polyW_armEdge_smul {N m : ℕ} {dims : List ℕ} (n : Fin (N - m) → ℕ)
    {c : ℂ} (hc : c ≠ 0) (z₀ : ℂ) (zs : ArmVars dims) :
    (∏ p : Fin (N - m), (armEdgePolyWSum p.val (c * z₀) (fun i j ↦ c * zs i j)) ^ (n p)) =
      c ^ (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) *
        ∏ p : Fin (N - m), (armEdgePolyWSum p.val z₀ zs) ^ (n p) := by
  have hpt : ∀ p : Fin (N - m),
      (armEdgePolyWSum p.val (c * z₀) (fun i j ↦ c * zs i j)) ^ (n p) =
        c ^ ((n p : ℤ) * ((p.val : ℤ) - 1)) * (armEdgePolyWSum p.val z₀ zs) ^ (n p) := fun p ↦ by
    rw [armEdgePolyWSum_smul, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm ((p.val : ℤ) - 1)]
  simp_rw [hpt, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum_loc _ hc]

private lemma eq_zero_of_smul_zpow_self_loc {K : ℤ} {v : ℂ} (hK : K ≠ 0)
    (hv : v = (2 : ℂ) ^ K * v) : v = 0 := by
  have hnorm : (2 : ℂ) ^ K ≠ 1 := by
    intro h1
    have hn : ‖(2 : ℂ) ^ K‖ = 1 := by rw [h1, norm_one]
    rw [norm_zpow, Complex.norm_ofNat] at hn
    rcases lt_trichotomy K 0 with hlt | rfl | hgt
    · linarith [zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) hlt]
    · exact hK rfl
    · linarith [one_lt_zpow₀ (by norm_num : (1 : ℝ) < 2) hgt]
  exact (mul_eq_zero.mp (by linear_combination -hv : ((2 : ℂ) ^ K - 1) * v = 0)).resolve_left
    (sub_ne_zero.mpr hnorm)

private lemma integrandTypeI_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (σ : Nat.Partition d) (z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) :
    integrandTypeI a k d n σ z₀ zs =
      ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ N)) *
        (topChernPoly a k z₀ / (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1))) *
        armChainFactor a k (partitionParts σ) z₀ zs *
        ∏ p : Fin (N - m), (armEdgePolyWSum p.val z₀ zs) ^ (n p) := rfl

private lemma resTypeI_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (σ : Nat.Partition d) :
    resTypeI a k d n σ = seqArmsResidue (partitionParts σ)
      (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ integrandTypeI a k d n σ z₀ zs) 0) := rfl

private lemma resTypeII_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) :
    resTypeII a k d n = seqLoopResidue d (integrandTypeII a k d n) := rfl

private lemma resTypeIII_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (f : ℕ) (σ : Nat.Partition (d - f)) :
    resTypeIII a k d n f σ = seqArmsResidue (partitionParts σ)
      (fun zs ↦ TauCeti.Contour.residue
        (fun z₀ ↦ TauCeti.Contour.residue
          (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) 0) := rfl

private lemma resTypeIV_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) :
    resTypeIV a k d n = TauCeti.Contour.residue (integrandTypeIV a k d n) 0 := rfl

private lemma integrandTypeII_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (zs : Fin d → ℂ) :
    integrandTypeII a k d n zs =
      (1 / (2 * (d : ℂ) * (∏ i : Fin N, (a i : ℂ)) ^ d)) *
        (∏ i : Fin d,
          (∏ l : Fin m, polyE (k l) (zs i) (zs (cyclicNext i))) /
            (polyQ a (zs i) (zs (cyclicNext i)) *
              (2 * zs i - zs (cyclicPrev i) - zs (cyclicNext i)) *
              ∏ l : Fin m, (k l : ℂ) * zs i)) *
        (∏ i : Fin d, 1 / (zs i) ^ N) *
        ∏ p : Fin (N - m), (∑ i : Fin d, polyW p.val (zs i) (zs (cyclicNext i))) ^ (n p) := rfl

private lemma integrandTypeIII_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (f : ℕ) (σ : Nat.Partition (d - f)) (w z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) :
    integrandTypeIII a k d n f σ w z₀ zs =
      ((partitionSym σ : ℂ) /
          (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * z₀ ^ (N * (f - 1)))) *
        (-(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N) *
        (1 / ((w - z₀) ^ 2 * polyQ a w z₀ * (polyQ a z₀ z₀) ^ (f - 1))) *
        (∏ l : Fin m,
          (1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
            (polyE (k l) w z₀ * (polyE (k l) z₀ z₀) ^ (f - 1)) /
            (((k l : ℂ) * w) * ((k l : ℂ) * z₀) ^ f)) *
        armChainFactor a k (partitionParts σ) z₀ zs *
        ∏ p : Fin (N - m),
          (polyW p.val w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p.val z₀ z₀ +
            armEdgePolyWSum p.val z₀ zs) ^ (n p) := rfl

private lemma integrandTypeIV_def_loc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (z₀ : ℂ) :
    integrandTypeIV a k d n z₀ =
      ((symmetricFactorR a k d : ℂ) /
          (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ (N * d + 1) * (polyQ a z₀ z₀) ^ d)) *
        (∏ l : Fin m, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀)) ^ d) *
        ∏ p : Fin (N - m), ((d : ℂ) * polyW p.val z₀ z₀) ^ (n p) := rfl

private lemma integrandTypeI_smul {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (hd : 1 ≤ d) (hm : m + 1 ≤ N) (ha : ∀ i, 0 < a i) (n : Fin (N - m) → ℕ)
    (σ : Nat.Partition d) {c : ℂ} (hc : c ≠ 0)
    (z₀ : ℂ) (zs : ArmVars (partitionParts σ)) :
    integrandTypeI a k d n σ (c * z₀) (fun i j ↦ c * zs i j) =
      c ^ (((∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (d : ℤ) - (d : ℤ) - 1)) *
        integrandTypeI a k d n σ z₀ zs := by
  have hpos : ∀ x ∈ partitionParts σ, 0 < x := fun x hx ↦ pos_of_mem_partitionParts σ hx
  have hlen : 0 < partitionLen σ := partitionLen_pos hd σ
  have hk_prod : (∏ l : Fin m, ((k l : ℂ) * (c * z₀)) ^ (partitionLen σ - 1)) =
      c ^ ((m : ℤ) * ((partitionLen σ : ℤ) - 1)) *
        ∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1) := by
    have hpt : ∀ l : Fin m,
        ((k l : ℂ) * (c * z₀)) ^ (partitionLen σ - 1) =
          c ^ (partitionLen σ - 1) * ((k l : ℂ) * z₀) ^ (partitionLen σ - 1) := fun l ↦ by
      rw [mul_left_comm, mul_pow]
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, ← zpow_natCast, Nat.cast_mul]
    have hsub : ((partitionLen σ - 1 : ℕ) : ℤ) = (partitionLen σ : ℤ) - 1 := by omega
    rw [hsub, mul_comm _ (m : ℤ)]
  have hpre : ((partitionSym σ : ℂ) /
        (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * (c * z₀) ^ N)) *
      (topChernPoly a k (c * z₀) /
        (∏ l : Fin m, ((k l : ℂ) * (c * z₀)) ^ (partitionLen σ - 1))) =
      c ^ (-(m : ℤ) * (partitionLen σ : ℤ) - 1) *
        (((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ N)) *
          (topChernPoly a k z₀ /
            (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)))) := by
    rw [mul_pow, topChernPoly_smul, hk_prod]
    have hNpow : ((N - m - 1 : ℕ) : ℤ) - ((N : ℤ) + (m : ℤ) * ((partitionLen σ : ℤ) - 1)) =
        -(m : ℤ) * (partitionLen σ : ℤ) - 1 := by
      have hlen1 : 1 ≤ partitionLen σ := hlen
      have hNm : ((N - m - 1 : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) - 1 := by omega
      rw [hNm]; ring
    have hz1 : c ^ (N - m - 1) / (c ^ N * c ^ ((m : ℤ) * ((partitionLen σ : ℤ) - 1))) =
        c ^ (-(m : ℤ) * (partitionLen σ : ℤ) - 1) := by
      rw [← zpow_natCast c (N - m - 1), ← zpow_natCast c N, ← zpow_add₀ hc, ← zpow_sub₀ hc, hNpow]
    rw [← hz1]
    set P₁ := (partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ N)
    set T₁ := topChernPoly a k z₀
    set K₁ := ∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)
    have hpart1 : (partitionSym σ : ℂ) /
        (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * (c ^ N * z₀ ^ N)) = P₁ / c ^ N := by
      dsimp [P₁]; rw [div_div]; congr 1; ring
    have hpart2 : (c ^ (N - m - 1) * T₁) / (c ^ ((m : ℤ) * ((partitionLen σ : ℤ) - 1)) * K₁) =
        (c ^ (N - m - 1) / c ^ ((m : ℤ) * ((partitionLen σ : ℤ) - 1))) * (T₁ / K₁) := by
      rw [mul_div_mul_comm]
    rw [hpart1, hpart2]; ring
  have hchain := armChainFactor_smul_dims a ha k (partitionParts σ) hpos hc z₀ zs
  have hchain' : armChainFactor a k (partitionParts σ) (c * z₀) (fun i j ↦ c * zs i j) =
      c ^ (((d : ℤ) * ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)))) +
        (m : ℤ) * (partitionLen σ : ℤ) - (d : ℤ)) *
        armChainFactor a k (partitionParts σ) z₀ zs := by
    rw [hchain, sum_partitionParts, length_partitionParts]
  have hW := prod_polyW_armEdge_smul n hc z₀ zs
  have hL := integrandTypeI_def_loc a k d n σ (c * z₀) (fun i j ↦ c * zs i j)
  have hR := integrandTypeI_def_loc a k d n σ z₀ zs
  rw [hL, hR, hpre, hchain', hW]
  have hD : (∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) = -firstChernCoeff a k := by
    rw [firstChernCoeff_def]; ring
  rw [hD]
  have hexp : (-(m : ℤ) * (partitionLen σ : ℤ) - 1) +
      ((d : ℤ) * -firstChernCoeff a k + (m : ℤ) * (partitionLen σ : ℤ) - (d : ℤ)) +
      ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) =
      (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (d : ℤ) - (d : ℤ) - 1 := by ring
  set A₁ := ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ N)) *
    (topChernPoly a k z₀ / (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)))
  set A₂ := armChainFactor a k (partitionParts σ) z₀ zs
  set A₃ := ∏ p : Fin (N - m), (armEdgePolyWSum p.val z₀ zs) ^ (n p)
  calc
    c ^ (-(m : ℤ) * (partitionLen σ : ℤ) - 1) * A₁ *
        (c ^ ((d : ℤ) * -firstChernCoeff a k + (m : ℤ) * (partitionLen σ : ℤ) - (d : ℤ)) * A₂) *
        (c ^ (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) * A₃)
        = (c ^ (-(m : ℤ) * (partitionLen σ : ℤ) - 1) *
            c ^ ((d : ℤ) * -firstChernCoeff a k + (m : ℤ) * (partitionLen σ : ℤ) - (d : ℤ)) *
            c ^ (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1))) *
            (A₁ * A₂ * A₃) := by ring
    _ = c ^ ((∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
          firstChernCoeff a k * (d : ℤ) - (d : ℤ) - 1) * (A₁ * A₂ * A₃) := by
        rw [← zpow_add₀ hc, ← zpow_add₀ hc, hexp]

/-- **Type (i) genus-$1$ selection-rule vanishing**: if `SatisfiesGWSelectionRule a k 1 d n` fails,
every Type (i) star-graph residue vanishes. -/
theorem resTypeI_eq_zero_of_not_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ} {d : ℕ}
    (hd : 1 ≤ d) (hm : m + 1 ≤ N) (ha : ∀ i, 0 < a i) (_hk : ∀ l, 0 < k l)
    {n : Fin (N - m) → ℕ} (hsel : ¬ SatisfiesGWSelectionRule a k 1 d n)
    (σ : Nat.Partition d) :
    resTypeI a k d n σ = 0 := by
  let Δ : ℤ := (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
    firstChernCoeff a k * (d : ℤ) - (d : ℤ) - 1
  let F : Unit → ArmVars (partitionParts σ) → ℂ := fun _ zs ↦
    TauCeti.Contour.residue (fun z₀ ↦ integrandTypeI a k d n σ z₀ zs) 0
  have hF : ∀ c : ℂ, c ≠ 0 → ∀ (u : Unit) (zs : ArmVars (partitionParts σ)),
      F () (fun i j ↦ c * zs i j) = c ^ (Δ + 1) * F u zs := by
    intro c hc _ zs
    dsimp only [F]
    have h0 : (0 : ℂ) = c * 0 := by ring
    have hcomp := TauCeti.Contour.residue_comp_const_mul
      (fun z₀ ↦ integrandTypeI a k d n σ z₀ (fun i j ↦ c * zs i j)) c 0
    rw [← h0] at hcomp
    have hmul : c * TauCeti.Contour.residue
        (fun z₀ ↦ integrandTypeI a k d n σ (c * z₀) (fun i j ↦ c * zs i j)) 0 =
        TauCeti.Contour.residue
          (fun z₀ ↦ integrandTypeI a k d n σ z₀ (fun i j ↦ c * zs i j)) 0 := by
      rw [hcomp]; exact mul_inv_cancel_left₀ hc _
    have hfun : (fun z₀ ↦ integrandTypeI a k d n σ (c * z₀) (fun i j ↦ c * zs i j)) =
        fun z₀ ↦ c ^ Δ * integrandTypeI a k d n σ z₀ zs :=
      funext fun z₀ ↦ integrandTypeI_smul a k d hd hm ha n σ hc z₀ zs
    rw [← hmul, hfun, TauCeti.Contour.residue_const_mul, ← mul_assoc, mul_comm c (c ^ Δ),
      ← zpow_add_one₀ hc]
  have hsmul := seqArmsResidue_smul_param (fun _ (_ : Unit) ↦ ()) (partitionParts σ)
    (Δ := Δ + 1) F hF 2 two_ne_zero ()
  rw [sum_partitionParts] at hsmul
  have hK : (Δ + 1) + (d : ℤ) ≠ 0 := by
    intro h0; apply hsel; rw [satisfiesGWSelectionRule_one_iff]; dsimp only [Δ] at h0; omega
  exact eq_zero_of_smul_zpow_self_loc hK hsmul

private lemma integrandTypeII_homog {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (ha : ∀ i, 0 < a i) (n : Fin (N - m) → ℕ) :
    IsComplexHomogeneous
      ((∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (d : ℤ) - (d : ℤ))
      (integrandTypeII a k d n) := by
  intro c hc zs
  have h1 : IsComplexHomogeneous
      ((d : ℤ) * ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (N : ℤ) - 1))
      (fun zs : Fin d → ℂ ↦
        ∏ i : Fin d,
          (∏ l : Fin m, polyE (k l) (zs i) (zs (cyclicNext i))) /
            (polyQ a (zs i) (zs (cyclicNext i)) *
              (2 * zs i - zs (cyclicPrev i) - zs (cyclicNext i)) *
              ∏ l : Fin m, (k l : ℂ) * zs i)) := by
    have hfac : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        IsComplexHomogeneous
          ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (N : ℤ) - 1)
          (fun zs : Fin d → ℂ ↦
            (∏ l : Fin m, polyE (k l) (zs i) (zs (cyclicNext i))) /
              (polyQ a (zs i) (zs (cyclicNext i)) *
                (2 * zs i - zs (cyclicPrev i) - zs (cyclicNext i)) *
                ∏ l : Fin m, (k l : ℂ) * zs i)) := fun i _ c' hc' z ↦ by
      dsimp only
      have hprop : 2 * (c' * z i) - c' * z (cyclicPrev i) - c' * z (cyclicNext i) =
          c' * (2 * z i - z (cyclicPrev i) - z (cyclicNext i)) := by ring
      have hK : (∏ l : Fin m, (k l : ℂ) * (c' * z i)) =
          c' ^ (m : ℤ) * ∏ l : Fin m, (k l : ℂ) * z i := by
        have hpt : ∀ l : Fin m, (k l : ℂ) * (c' * z i) = c' * ((k l : ℂ) * z i) :=
          fun _ ↦ by ring
        simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, zpow_natCast]
      rw [hprop, hK, mul_assoc (polyQ _ _ _)]
      rw [← div_div (∏ l : Fin m, polyE (k l) (c' * _) (c' * _))]
      rw [← div_div (∏ l : Fin m, polyE (k l) (z i) (z _))]
      rw [prod_polyE_div_polyQ_smul_loc a ha k hc']
      have hpow : c' ^ ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (N : ℤ) - 1) =
          c' ^ ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (m : ℤ) + (N : ℤ)) /
            (c' * c' ^ (m : ℤ)) := by
        rw [← zpow_one_add₀ hc', ← zpow_sub₀ hc']; congr 1; ring
      rw [hpow]
      set P := 2 * z i - z (cyclicPrev i) - z (cyclicNext i)
      set K := ∏ l : Fin m, (k l : ℂ) * z i
      have hden : (c' * P) * (c' ^ (m : ℤ) * K) = (c' * c' ^ (m : ℤ)) * (P * K) := by ring
      rw [hden, mul_div_mul_comm, div_div, div_div, mul_assoc (polyQ _ _ _) P K]
    have hp := IsComplexHomogeneous.prod Finset.univ hfac
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hp
  have h2 : IsComplexHomogeneous (-(N : ℤ) * (d : ℤ))
      (fun zs : Fin d → ℂ ↦ ∏ i : Fin d, 1 / (zs i) ^ N) := by
    have hfac : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        IsComplexHomogeneous (-(N : ℤ)) (fun zs : Fin d → ℂ ↦ 1 / (zs i) ^ N) :=
      fun i _ c' hc' z ↦ by
        dsimp only
        rw [mul_pow, zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero N hc']
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm (d : ℤ)] using
      IsComplexHomogeneous.prod Finset.univ hfac
  have h3 : IsComplexHomogeneous (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1))
      (fun zs : Fin d → ℂ ↦
        ∏ p : Fin (N - m), (∑ i : Fin d, polyW p.val (zs i) (zs (cyclicNext i))) ^ (n p)) := by
    refine IsComplexHomogeneous.prod Finset.univ fun p _ ↦ ?_
    refine IsComplexHomogeneous.pow (IsComplexHomogeneous.sum Finset.univ fun i _ ↦ ?_) (n p)
    exact (IsComplexHomogeneous.coord i).polyW p.val (IsComplexHomogeneous.coord (cyclicNext i))
  have hfull := ((IsComplexHomogeneous.const (n := d)
    (1 / (2 * (d : ℂ) * (∏ i : Fin N, (a i : ℂ)) ^ d))).mul h1).mul (h2.mul h3)
  have hfn : integrandTypeII a k d n = fun zs ↦
      (1 / (2 * (d : ℂ) * (∏ i : Fin N, (a i : ℂ)) ^ d)) *
        (∏ i : Fin d,
          (∏ l : Fin m, polyE (k l) (zs i) (zs (cyclicNext i))) /
            (polyQ a (zs i) (zs (cyclicNext i)) *
              (2 * zs i - zs (cyclicPrev i) - zs (cyclicNext i)) *
              ∏ l : Fin m, (k l : ℂ) * zs i)) *
        ((∏ i : Fin d, 1 / (zs i) ^ N) *
          ∏ p : Fin (N - m), (∑ i : Fin d, polyW p.val (zs i) (zs (cyclicNext i))) ^ (n p)) := by
    funext zs; rw [integrandTypeII_def_loc]; ring
  have hdeg : 0 + (d : ℤ) * ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (N : ℤ) - 1) +
      (-(N : ℤ) * (d : ℤ) + ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) =
      (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (d : ℤ) - (d : ℤ) := by
    rw [firstChernCoeff_def]; ring
  have hres := hfull c hc zs
  rwa [← hfn, hdeg] at hres

/-- **Type (ii) genus-$1$ selection-rule vanishing**: if `SatisfiesGWSelectionRule a k 1 d n` fails,
the Type (ii) cyclic loop residue vanishes. -/
theorem resTypeII_eq_zero_of_not_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ} {d : ℕ}
    (ha : ∀ i, 0 < a i) (_hk : ∀ l, 0 < k l) {n : Fin (N - m) → ℕ}
    (hsel : ¬ SatisfiesGWSelectionRule a k 1 d n) :
    resTypeII a k d n = 0 := by
  rw [resTypeII_def_loc]
  refine (integrandTypeII_homog a k d ha n).seqLoopResidue_eq_zero ?_
  intro h0; apply hsel; rw [satisfiesGWSelectionRule_one_iff]; omega

private lemma integrandTypeIII_smul {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (ha : ∀ i, 0 < a i) (n : Fin (N - m) → ℕ) {f : ℕ} (hf1 : 1 ≤ f)
    (hfd : f < d) (σ : Nat.Partition (d - f)) {c : ℂ} (hc : c ≠ 0) (w z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) :
    integrandTypeIII a k d n f σ (c * w) (c * z₀) (fun i j ↦ c * zs i j) =
      c ^ ((∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (d : ℤ) - ((d - f : ℕ) : ℤ) - 2) *
        integrandTypeIII a k d n f σ w z₀ zs := by
  have hpos : ∀ x ∈ partitionParts σ, 0 < x := fun x hx ↦ pos_of_mem_partitionParts σ hx
  let D : ℤ := (∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ))
  have hD : D = -firstChernCoeff a k := by dsimp [D]; rw [firstChernCoeff_def]; ring
  have hQ_exp : ((∑ i : Fin N, (a i - 1) : ℕ) : ℤ) = (∑ i : Fin N, (a i : ℤ)) - (N : ℤ) := by
    have hpt : ∀ i : Fin N, ((a i - 1 : ℕ) : ℤ) = (a i : ℤ) - 1 := fun i ↦ by
      have := ha i; omega
    push_cast; simp_rw [hpt, Finset.sum_sub_distrib]; simp
  have hf1_int : ((f - 1 : ℕ) : ℤ) = (f : ℤ) - 1 := by omega
  have hpre1 : ((partitionSym σ : ℂ) /
        (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * (c * z₀) ^ (N * (f - 1)))) *
      (-(((N : ℂ) - m) / (N : ℂ)) / (c * w) ^ N -
        (((N : ℂ) + m) / (N : ℂ)) / (c * z₀) ^ N) =
      c ^ (-(N : ℤ) * (f : ℤ)) *
        (((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * z₀ ^ (N * (f - 1)))) *
          (-(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N)) := by
    rw [mul_pow, mul_pow, mul_pow]
    have h1 : (partitionSym σ : ℂ) /
        (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * (c ^ (N * (f - 1)) * z₀ ^ (N * (f - 1)))) =
        c ^ (-(N : ℤ) * ((f : ℤ) - 1)) *
          ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * z₀ ^ (N * (f - 1)))) := by
      have hcz : c ^ (-(N : ℤ) * ((f : ℤ) - 1)) = (c ^ (N * (f - 1)))⁻¹ := by
        rw [← zpow_natCast, Nat.cast_mul, hf1_int, ← zpow_neg]; congr 1; ring
      rw [hcz, inv_mul_eq_div, div_div, mul_comm (24 * _ * z₀ ^ (N * (f - 1)))]
      congr 1; ring
    have h2 : (-(((N : ℂ) - m) / (N : ℂ)) / (c ^ N * w ^ N) -
          (((N : ℂ) + m) / (N : ℂ)) / (c ^ N * z₀ ^ N)) =
        c ^ (-(N : ℤ)) *
          (-(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N) := by
      have hcz : c ^ (-(N : ℤ)) = (c ^ N)⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [hcz, mul_sub, ← div_div, ← div_div]; ring
    rw [h1, h2]
    have hexp : -(N : ℤ) * ((f : ℤ) - 1) + -(N : ℤ) = -(N : ℤ) * (f : ℤ) := by ring
    set X := (partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * z₀ ^ (N * (f - 1)))
    set Y := -(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N
    calc
      c ^ (-(N : ℤ) * ((f : ℤ) - 1)) * X * (c ^ (-(N : ℤ)) * Y)
          = (c ^ (-(N : ℤ) * ((f : ℤ) - 1)) * c ^ (-(N : ℤ))) * (X * Y) := by ring
      _ = c ^ (-(N : ℤ) * (f : ℤ)) * (X * Y) := by rw [← zpow_add₀ hc, hexp]
  have hQ_part : (1 / ((c * w - c * z₀) ^ 2 * polyQ a (c * w) (c * z₀) *
        (polyQ a (c * z₀) (c * z₀)) ^ (f - 1))) =
      c ^ (-2 - (f : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) *
        (1 / ((w - z₀) ^ 2 * polyQ a w z₀ * (polyQ a z₀ z₀) ^ (f - 1))) := by
    have hsub : (c * w - c * z₀) ^ 2 = c ^ 2 * (w - z₀) ^ 2 := by rw [← mul_sub, mul_pow]
    rw [hsub, polyQ_smul, polyQ_smul, mul_pow, ← pow_mul]
    have hexp1 : c ^ 2 * (c ^ (∑ i : Fin N, (a i - 1)) *
          (c ^ ((∑ i : Fin N, (a i - 1)) * (f - 1)))) =
        c ^ (2 + (f : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) := by
      rw [← zpow_natCast c 2, ← zpow_natCast c (∑ i : Fin N, (a i - 1)),
        ← zpow_natCast c ((∑ i : Fin N, (a i - 1)) * (f - 1)), Nat.cast_mul, hQ_exp, hf1_int,
        ← zpow_add₀ hc, ← zpow_add₀ hc]
      congr 1; ring
    have hpow : (c ^ (2 + (f : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))))⁻¹ =
        c ^ (-2 - (f : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) := by
      rw [← zpow_neg]; congr 1; ring
    rw [← hpow, ← hexp1]
    set A := (w - z₀) ^ 2; set B := polyQ a w z₀; set C := (polyQ a z₀ z₀) ^ (f - 1)
    set p1 := c ^ (∑ i : Fin N, (a i - 1)); set p2 := c ^ ((∑ i : Fin N, (a i - 1)) * (f - 1))
    have hden : c ^ 2 * A * (p1 * B) * (p2 * C) = (c ^ 2 * (p1 * p2)) * (A * B * C) := by ring
    rw [hden, one_div, one_div, mul_inv]
  have hE_part : (∏ l : Fin m,
        (1 / ((k l : ℂ) * (c * z₀)) ^ (partitionLen σ - 1)) *
          (polyE (k l) (c * w) (c * z₀) * (polyE (k l) (c * z₀) (c * z₀)) ^ (f - 1)) /
          (((k l : ℂ) * (c * w)) * ((k l : ℂ) * (c * z₀)) ^ f)) =
      c ^ ((f : ℤ) * (∑ l : Fin m, (k l : ℤ)) - (m : ℤ) * (partitionLen σ : ℤ)) *
        (∏ l : Fin m,
          (1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
            (polyE (k l) w z₀ * (polyE (k l) z₀ z₀) ^ (f - 1)) /
            (((k l : ℂ) * w) * ((k l : ℂ) * z₀) ^ f)) := by
    have hpt : ∀ l : Fin m,
        ((1 / ((k l : ℂ) * (c * z₀)) ^ (partitionLen σ - 1)) *
            (polyE (k l) (c * w) (c * z₀) * (polyE (k l) (c * z₀) (c * z₀)) ^ (f - 1)) /
            (((k l : ℂ) * (c * w)) * ((k l : ℂ) * (c * z₀)) ^ f)) =
          c ^ ((f : ℤ) * (k l : ℤ) - (partitionLen σ : ℤ)) *
            ((1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
              (polyE (k l) w z₀ * (polyE (k l) z₀ z₀) ^ (f - 1)) /
              (((k l : ℂ) * w) * ((k l : ℂ) * z₀) ^ f)) := fun l ↦ by
      rw [polyE_smul, polyE_smul]
      have hkc1 : ((k l : ℂ) * (c * z₀)) ^ (partitionLen σ - 1) =
          c ^ (partitionLen σ - 1) * ((k l : ℂ) * z₀) ^ (partitionLen σ - 1) := by
        rw [mul_left_comm, mul_pow]
      have hkc2 : ((k l : ℂ) * (c * z₀)) ^ f = c ^ f * ((k l : ℂ) * z₀) ^ f := by
        rw [mul_left_comm, mul_pow]
      have hcE : (c ^ (k l + 1) * polyE (k l) z₀ z₀) ^ (f - 1) =
          c ^ ((k l + 1) * (f - 1)) * (polyE (k l) z₀ z₀) ^ (f - 1) := by
        rw [mul_pow, ← pow_mul]
      rw [hkc1, hkc2, hcE]
      have hcpow : (c ^ (k l + 1) * c ^ ((k l + 1) * (f - 1))) /
          (c ^ (partitionLen σ - 1) * (c * c ^ f)) =
          c ^ ((f : ℤ) * (k l : ℤ) - (partitionLen σ : ℤ)) := by
        have hfadd : k l + 1 + (k l + 1) * (f - 1) = (k l + 1) * f := by
          have : 1 + (f - 1) = f := by omega
          calc
            k l + 1 + (k l + 1) * (f - 1) = (k l + 1) * (1 + (f - 1)) := by ring
            _ = (k l + 1) * f := by rw [this]
        have hlen1 : 1 ≤ partitionLen σ := by
          have hpos_len : 0 < (partitionParts σ).length := by
            by_contra h0
            have hnil : partitionParts σ = [] := List.length_eq_zero_iff.mp (by omega)
            have hsum0 := sum_partitionParts σ
            rw [hnil, List.sum_nil] at hsum0
            omega
          rwa [← length_partitionParts]
        have hsub : ((partitionLen σ - 1 : ℕ) : ℤ) = (partitionLen σ : ℤ) - 1 := by omega
        rw [← pow_add, hfadd, ← zpow_natCast c ((k l + 1) * f),
          ← zpow_natCast c (partitionLen σ - 1), ← zpow_natCast c f,
          ← zpow_one_add₀ hc, ← zpow_add₀ hc, ← zpow_sub₀ hc, hsub]
        congr 1; push_cast; ring
      rw [← hcpow]
      set K₁ := ((k l : ℂ) * z₀) ^ (partitionLen σ - 1); set E₁ := polyE (k l) w z₀
      set E₂ := (polyE (k l) z₀ z₀) ^ (f - 1); set K₂ := (k l : ℂ) * w
      set K₃ := ((k l : ℂ) * z₀) ^ f
      have hleft : 1 / (c ^ (partitionLen σ - 1) * K₁) *
          (c ^ (k l + 1) * E₁ * (c ^ ((k l + 1) * (f - 1)) * E₂)) /
          ((k l : ℂ) * (c * w) * (c ^ f * K₃)) =
          ((c ^ (k l + 1) * c ^ ((k l + 1) * (f - 1))) * (E₁ * E₂)) /
            ((c ^ (partitionLen σ - 1) * (c * c ^ f)) * (K₁ * (K₂ * K₃))) := by
        dsimp [K₂]; rw [one_div_mul_eq_div, div_div]; congr 1 <;> ring
      have hright : ((c ^ (k l + 1) * c ^ ((k l + 1) * (f - 1))) /
          (c ^ (partitionLen σ - 1) * (c * c ^ f))) *
          (1 / K₁ * (E₁ * E₂) / (K₂ * K₃)) =
          ((c ^ (k l + 1) * c ^ ((k l + 1) * (f - 1))) * (E₁ * E₂)) /
            ((c ^ (partitionLen σ - 1) * (c * c ^ f)) * (K₁ * (K₂ * K₃))) := by
        rw [one_div_mul_eq_div, div_div, div_mul_div_comm]
      rw [hleft, hright]
    simp_rw [hpt, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum_loc _ hc]
    congr 2; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hchain := armChainFactor_smul_dims a ha k (partitionParts σ) hpos hc z₀ zs
  have hchain' : armChainFactor a k (partitionParts σ) (c * z₀) (fun i j ↦ c * zs i j) =
      c ^ ((((d - f : ℕ) : ℤ) * ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)))) +
        (m : ℤ) * (partitionLen σ : ℤ) - ((d - f : ℕ) : ℤ)) *
        armChainFactor a k (partitionParts σ) z₀ zs := by
    rw [hchain, sum_partitionParts, length_partitionParts]
  have hW : (∏ p : Fin (N - m),
        (polyW p.val (c * w) (c * z₀) + ((f - 1 : ℕ) : ℂ) * polyW p.val (c * z₀) (c * z₀) +
          armEdgePolyWSum p.val (c * z₀) (fun i j ↦ c * zs i j)) ^ (n p)) =
      c ^ (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) *
        ∏ p : Fin (N - m),
          (polyW p.val w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p.val z₀ z₀ +
            armEdgePolyWSum p.val z₀ zs) ^ (n p) := by
    have hpt : ∀ p : Fin (N - m),
        (polyW p.val (c * w) (c * z₀) + ((f - 1 : ℕ) : ℂ) * polyW p.val (c * z₀) (c * z₀) +
          armEdgePolyWSum p.val (c * z₀) (fun i j ↦ c * zs i j)) ^ (n p) =
          c ^ ((n p : ℤ) * ((p.val : ℤ) - 1)) *
            (polyW p.val w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p.val z₀ z₀ +
              armEdgePolyWSum p.val z₀ zs) ^ (n p) := fun p ↦ by
      rw [polyW_smul_zpow, polyW_smul_zpow, armEdgePolyWSum_smul]
      have hfac : c ^ ((p.val : ℤ) - 1) * polyW p.val w z₀ +
          ((f - 1 : ℕ) : ℂ) * (c ^ ((p.val : ℤ) - 1) * polyW p.val z₀ z₀) +
          c ^ ((p.val : ℤ) - 1) * armEdgePolyWSum p.val z₀ zs =
          c ^ ((p.val : ℤ) - 1) *
            (polyW p.val w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p.val z₀ z₀ +
              armEdgePolyWSum p.val z₀ zs) := by ring
      rw [hfac, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm ((p.val : ℤ) - 1)]
    simp_rw [hpt, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum_loc _ hc]
  have hL := integrandTypeIII_def_loc a k d n f σ (c * w) (c * z₀) (fun i j ↦ c * zs i j)
  have hR := integrandTypeIII_def_loc a k d n f σ w z₀ zs
  rw [hL, hR, hpre1, hQ_part, hE_part, hchain', hW]
  have hdf_int : ((d - f : ℕ) : ℤ) = (d : ℤ) - (f : ℤ) := by omega
  have hexp : -(N : ℤ) * (f : ℤ) + (-2 - (f : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) +
      ((f : ℤ) * (∑ l : Fin m, (k l : ℤ)) - (m : ℤ) * (partitionLen σ : ℤ)) +
      (((d - f : ℕ) : ℤ) * D + (m : ℤ) * (partitionLen σ : ℤ) - ((d - f : ℕ) : ℤ)) +
      ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) =
      (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (d : ℤ) - ((d - f : ℕ) : ℤ) - 2 := by
    rw [hD, hdf_int, firstChernCoeff_def]; ring
  set A1 := ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * z₀ ^ (N * (f - 1)))) *
    (-(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N)
  set A2 := 1 / ((w - z₀) ^ 2 * polyQ a w z₀ * (polyQ a z₀ z₀) ^ (f - 1))
  set A3 := ∏ l : Fin m, (1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
    (polyE (k l) w z₀ * (polyE (k l) z₀ z₀) ^ (f - 1)) / (((k l : ℂ) * w) * ((k l : ℂ) * z₀) ^ f)
  set A4 := armChainFactor a k (partitionParts σ) z₀ zs
  set A5 := ∏ p : Fin (N - m), (polyW p.val w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p.val z₀ z₀ +
    armEdgePolyWSum p.val z₀ zs) ^ (n p)
  calc
    c ^ (-(N : ℤ) * (f : ℤ)) * A1 *
        (c ^ (-2 - (f : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) * A2) *
        (c ^ ((f : ℤ) * (∑ l : Fin m, (k l : ℤ)) - (m : ℤ) * (partitionLen σ : ℤ)) * A3) *
        (c ^ (((d - f : ℕ) : ℤ) * D + (m : ℤ) * (partitionLen σ : ℤ) - ((d - f : ℕ) : ℤ)) * A4) *
        (c ^ (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) * A5)
        = (c ^ (-(N : ℤ) * (f : ℤ)) *
            c ^ (-2 - (f : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) *
            c ^ ((f : ℤ) * (∑ l : Fin m, (k l : ℤ)) - (m : ℤ) * (partitionLen σ : ℤ)) *
            c ^ (((d - f : ℕ) : ℤ) * D + (m : ℤ) * (partitionLen σ : ℤ) - ((d - f : ℕ) : ℤ)) *
            c ^ (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1))) *
            (A1 * A2 * A3 * A4 * A5) := by ring
    _ = c ^ ((∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
          firstChernCoeff a k * (d : ℤ) - ((d - f : ℕ) : ℤ) - 2) *
          (A1 * A2 * A3 * A4 * A5) := by
        rw [← zpow_add₀ hc, ← zpow_add₀ hc, ← zpow_add₀ hc, ← zpow_add₀ hc, hexp]

/-- **Type (iii) genus-$1$ selection-rule vanishing**: if `SatisfiesGWSelectionRule a k 1 d n`
fails, every Type (iii) star-graph residue vanishes. -/
theorem resTypeIII_eq_zero_of_not_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ} {d : ℕ}
    (ha : ∀ i, 0 < a i) (_hk : ∀ l, 0 < k l) {n : Fin (N - m) → ℕ}
    (hsel : ¬ SatisfiesGWSelectionRule a k 1 d n) :
    ∀ f ∈ Finset.Ico 1 d, ∀ σ : Nat.Partition (d - f), resTypeIII a k d n f σ = 0 := by
  intro f hf σ
  rw [Finset.mem_Ico] at hf
  let Δ : ℤ := (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
    firstChernCoeff a k * (d : ℤ) - ((d - f : ℕ) : ℤ) - 2
  let F : Unit → ArmVars (partitionParts σ) → ℂ := fun _ zs ↦
    TauCeti.Contour.residue
      (fun z₀ ↦ TauCeti.Contour.residue
        (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) 0
  have hF : ∀ c : ℂ, c ≠ 0 → ∀ (u : Unit) (zs : ArmVars (partitionParts σ)),
      F () (fun i j ↦ c * zs i j) = c ^ (Δ + 2) * F u zs := by
    intro c hc _ zs
    dsimp only [F]
    have hw : ∀ z₀ : ℂ,
        TauCeti.Contour.residue
          (fun w ↦ integrandTypeIII a k d n f σ w (c * z₀) (fun i j ↦ c * zs i j))
          (c * z₀) =
        c ^ (Δ + 1) *
          TauCeti.Contour.residue (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀ := by
      intro z₀
      have hcomp := TauCeti.Contour.residue_comp_const_mul
        (fun w ↦ integrandTypeIII a k d n f σ w (c * z₀) (fun i j ↦ c * zs i j)) c z₀
      have hmul : c * TauCeti.Contour.residue
          (fun w ↦ integrandTypeIII a k d n f σ (c * w) (c * z₀) (fun i j ↦ c * zs i j)) z₀ =
          TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w (c * z₀) (fun i j ↦ c * zs i j))
            (c * z₀) := by
        rw [hcomp]; exact mul_inv_cancel_left₀ hc _
      have hfun : (fun w ↦ integrandTypeIII a k d n f σ (c * w) (c * z₀) (fun i j ↦ c * zs i j)) =
          fun w ↦ c ^ Δ * integrandTypeIII a k d n f σ w z₀ zs :=
        funext fun w ↦ integrandTypeIII_smul a k d ha n hf.1 hf.2 σ hc w z₀ zs
      rw [← hmul, hfun, TauCeti.Contour.residue_const_mul, ← mul_assoc, mul_comm c (c ^ Δ),
        ← zpow_add_one₀ hc]
    have h0 : (0 : ℂ) = c * 0 := by ring
    have hcomp0 := TauCeti.Contour.residue_comp_const_mul
      (fun z₀ ↦ TauCeti.Contour.residue
        (fun w ↦ integrandTypeIII a k d n f σ w z₀ (fun i j ↦ c * zs i j)) z₀) c 0
    rw [← h0] at hcomp0
    have hmul0 : c * TauCeti.Contour.residue
        (fun z₀ ↦ TauCeti.Contour.residue
          (fun w ↦ integrandTypeIII a k d n f σ w (c * z₀) (fun i j ↦ c * zs i j)) (c * z₀)) 0 =
        TauCeti.Contour.residue
          (fun z₀ ↦ TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w z₀ (fun i j ↦ c * zs i j)) z₀) 0 := by
      rw [hcomp0]; exact mul_inv_cancel_left₀ hc _
    have hfun0 : (fun z₀ ↦ TauCeti.Contour.residue
          (fun w ↦ integrandTypeIII a k d n f σ w (c * z₀) (fun i j ↦ c * zs i j)) (c * z₀)) =
        fun z₀ ↦ c ^ (Δ + 1) *
          TauCeti.Contour.residue (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀ :=
      funext hw
    rw [← hmul0, hfun0, TauCeti.Contour.residue_const_mul, ← mul_assoc, mul_comm c (c ^ (Δ + 1)),
      ← zpow_add_one₀ hc, add_assoc]
    norm_num
  have hsmul := seqArmsResidue_smul_param (fun _ (_ : Unit) ↦ ()) (partitionParts σ)
    (Δ := Δ + 2) F hF 2 two_ne_zero ()
  rw [sum_partitionParts] at hsmul
  have hK : (Δ + 2) + ((d - f : ℕ) : ℤ) ≠ 0 := by
    intro h0; apply hsel; rw [satisfiesGWSelectionRule_one_iff]; dsimp only [Δ] at h0; omega
  rw [resTypeIII_def_loc]
  exact eq_zero_of_smul_zpow_self_loc hK hsmul

/-- **Genus-$1$ topological selection rule (vanishing form)**: for $1 \le d$, $m + 1 \le N$,
positive weights $a_i > 0$ and degrees $k_l > 0$, if `SatisfiesGWSelectionRule a k 1 d n` fails,
then `ellipticVirtualConst a k d n = 0`. -/
theorem ellipticVirtualConst_eq_zero_of_not_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {d : ℕ} (hd : 1 ≤ d) (hm : m + 1 ≤ N) (ha : ∀ i, 0 < a i) (hk : ∀ l, 0 < k l)
    {n : Fin (N - m) → ℕ} (hsel : ¬ SatisfiesGWSelectionRule a k 1 d n) :
    ellipticVirtualConst a k d n = 0 := by
  rw [ellipticVirtualConst_of_pos a k hd n]
  have hI : (∑ σ : Nat.Partition d, resTypeI a k d n σ) = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ resTypeI_eq_zero_of_not_sel hd hm ha hk hsel σ
  have hII : resTypeII a k d n = 0 := resTypeII_eq_zero_of_not_sel ha hk hsel
  have hIII : (∑ f ∈ Finset.Ico 1 d, ∑ σ : Nat.Partition (d - f), resTypeIII a k d n f σ) = 0 :=
    Finset.sum_eq_zero fun f hf ↦ Finset.sum_eq_zero fun σ _ ↦
      resTypeIII_eq_zero_of_not_sel ha hk hsel f hf σ
  have hIV : resTypeIV a k d n = 0 := by rw [resTypeIV_eq a k hd ha hk n, ite_eq_right hsel]
  rw [hI, hII, hIII, hIV]; simp

/-- **Genus-$1$ topological selection rule**: if `ellipticVirtualConst a k d n ≠ 0` ($1 \le d$),
then $c_1 d = \sum_{p=0}^{N-m-1} n_p (p - 1)$. -/
theorem ellipticVirtualConst_selectionRule {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ} {d : ℕ}
    (hd : 1 ≤ d) (hm : m + 1 ≤ N) (ha : ∀ i, 0 < a i) (hk : ∀ l, 0 < k l)
    {n : Fin (N - m) → ℕ} (hne : ellipticVirtualConst a k d n ≠ 0) :
    SatisfiesGWSelectionRule a k 1 d n :=
  Classical.byContradiction fun h ↦ hne (ellipticVirtualConst_eq_zero_of_not_sel hd hm ha hk h)

end SelectionRule

/-! ### 2. Genus-1 String & Divisor Reduction and Degree-1 Formula -/

section StringDivisorAndDegreeOne

private lemma prod_insertions_string_divisor {N m : ℕ} (hmN : m + 2 ≤ N) (d : ℕ)
    (n : Fin (N - m) → ℕ) (w : ℕ → ℂ) (hw0 : w 0 = 0) (hw1 : w 1 = (d : ℂ)) :
    (∏ p : Fin (N - m), (w p.val) ^ (n p)) =
      ((if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0) * (d : ℂ) ^ (n ⟨1, by omega⟩)) *
        ∏ p : Fin (N - m), (w p.val) ^ (stripZeroOne n p) := by
  have hsplit : ∀ f : Fin (N - m) → ℂ, (∏ p : Fin (N - m), f p) =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
        ∏ p ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, f p := fun f ↦ by
    have h1mem : (⟨1, by omega⟩ : Fin (N - m)) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [← Finset.mul_prod_erase _ f (Finset.mem_univ _), ← Finset.mul_prod_erase _ f h1mem]; ring
  have hpow0 : (w (0 : ℕ)) ^ (n ⟨0, by omega⟩) = if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0 := by
    rw [hw0, zero_pow_eq]
  have hpow1 : (w (1 : ℕ)) ^ (n ⟨1, by omega⟩) = (d : ℂ) ^ (n ⟨1, by omega⟩) := by rw [hw1]
  have hpow0s : (w (0 : ℕ)) ^ (stripZeroOne n ⟨0, by omega⟩) = 1 := by
    rw [stripZeroOne_apply]; simp
  have hpow1s : (w (1 : ℕ)) ^ (stripZeroOne n ⟨1, by omega⟩) = 1 := by
    rw [stripZeroOne_apply]; simp
  have hrest :
      (∏ p ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, (w p.val) ^ (n p)) =
      (∏ p ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
        (w p.val) ^ (stripZeroOne n p)) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hp
    have hp2 : ¬ p.val < 2 := by
      have hne0 : p.val ≠ 0 := fun h ↦ hp.2.1 (Fin.ext h)
      have hne1 : p.val ≠ 1 := fun h ↦ hp.1 (Fin.ext h)
      omega
    rw [stripZeroOne_apply, ite_eq_right hp2]
  rw [hsplit (fun p ↦ (w p.val) ^ (n p)), hsplit (fun p ↦ (w p.val) ^ (stripZeroOne n p)),
    hpow0, hpow1, hpow0s, hpow1s, one_mul, one_mul, hrest]

private lemma typeIII_polyW_sum_one {d f : ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (σ : Nat.Partition (d - f)) (w z₀ : ℂ) (zs : ArmVars (partitionParts σ)) :
    polyW 1 w z₀ + ((f - 1 : ℕ) : ℂ) * polyW 1 z₀ z₀ + armEdgePolyWSum 1 z₀ zs = (d : ℂ) := by
  rw [polyW_one, polyW_one, armEdgePolyWSum_one, sum_partitionParts]
  have hf_cast : ((f - 1 : ℕ) : ℂ) = (f : ℂ) - 1 := by
    rw [Nat.cast_sub hf1, Nat.cast_one]
  have hdf_cast : ((d - f : ℕ) : ℂ) = (d : ℂ) - (f : ℂ) := by
    rw [Nat.cast_sub hfd]
  rw [hf_cast, hdf_cast]; ring

/-- **Genus-$1$ String and Divisor Reduction**: for `2 ≤ N - m` and `1 ≤ d`, inserting
$\mathcal{O}_1$ forces $n_0 = 0$ and inserting $\mathcal{O}_h$ multiplies by $d^{n_1}$. -/
theorem ellipticVirtualConst_string_divisor {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    {d : ℕ} (hd : 1 ≤ d) (hmN : m + 2 ≤ N) (n : Fin (N - m) → ℕ) :
    ellipticVirtualConst a k d n =
      (if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0) * (d : ℂ) ^ (n ⟨1, by omega⟩) *
        ellipticVirtualConst a k d (stripZeroOne n) := by
  let K : ℂ := (if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0) * (d : ℂ) ^ (n ⟨1, by omega⟩)
  have hI : ∀ σ : Nat.Partition d, resTypeI a k d n σ = K * resTypeI a k d (stripZeroOne n) σ := by
    intro σ; rw [resTypeI_def_loc, resTypeI_def_loc]
    have hfun : (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ integrandTypeI a k d n σ z₀ zs) 0) =
        fun zs ↦ K * TauCeti.Contour.residue
          (fun z₀ ↦ integrandTypeI a k d (stripZeroOne n) σ z₀ zs) 0 := by
      funext zs
      have h0 : (fun z₀ ↦ integrandTypeI a k d n σ z₀ zs) =
          fun z₀ ↦ K * integrandTypeI a k d (stripZeroOne n) σ z₀ zs := funext fun z₀ ↦ by
        rw [integrandTypeI_def_loc, integrandTypeI_def_loc]
        have h1 : armEdgePolyWSum 1 z₀ zs = (d : ℂ) := by
          rw [armEdgePolyWSum_one, sum_partitionParts]
        rw [prod_insertions_string_divisor hmN d n (fun p ↦ armEdgePolyWSum p z₀ zs)
          (armEdgePolyWSum_zero z₀ zs) h1]
        dsimp [K]; ring
      rw [h0, TauCeti.Contour.residue_const_mul]
    rw [hfun, seqArmsResidue_const_mul]
  have hII : resTypeII a k d n = K * resTypeII a k d (stripZeroOne n) := by
    rw [resTypeII_def_loc, resTypeII_def_loc]
    have hfun : integrandTypeII a k d n =
        fun zs ↦ K * integrandTypeII a k d (stripZeroOne n) zs := funext fun zs ↦ by
      rw [integrandTypeII_def_loc, integrandTypeII_def_loc]
      rw [prod_insertions_string_divisor hmN d n
        (fun p ↦ ∑ i : Fin d, polyW p (zs i) (zs (cyclicNext i))) (by simp) (by simp)]
      dsimp [K]; ring
    rw [hfun, seqLoopResidue_const_mul]
  have hIII : ∀ f ∈ Finset.Ico 1 d, ∀ σ : Nat.Partition (d - f),
      resTypeIII a k d n f σ = K * resTypeIII a k d (stripZeroOne n) f σ := by
    intro f hf σ; rw [Finset.mem_Ico] at hf; rw [resTypeIII_def_loc, resTypeIII_def_loc]
    have hfun : (fun zs ↦ TauCeti.Contour.residue
          (fun z₀ ↦ TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) 0) =
        fun zs ↦ K * TauCeti.Contour.residue (fun z₀ ↦ TauCeti.Contour.residue
          (fun w ↦ integrandTypeIII a k d (stripZeroOne n) f σ w z₀ zs) z₀) 0 := by
      funext zs
      have h1 : (fun z₀ ↦ TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) =
          fun z₀ ↦ K * TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d (stripZeroOne n) f σ w z₀ zs) z₀ := by
        funext z₀
        have h0 : (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) =
            fun w ↦ K * integrandTypeIII a k d (stripZeroOne n) f σ w z₀ zs := funext fun w ↦ by
          rw [integrandTypeIII_def_loc, integrandTypeIII_def_loc]
          rw [prod_insertions_string_divisor hmN d n
            (fun p ↦ polyW p w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p z₀ z₀ +
              armEdgePolyWSum p z₀ zs) (by simp) (typeIII_polyW_sum_one hf.1 hf.2.le σ w z₀ zs)]
          dsimp [K]; ring
        rw [h0, TauCeti.Contour.residue_const_mul]
      rw [h1, TauCeti.Contour.residue_const_mul]
    rw [hfun, seqArmsResidue_const_mul]
  have hIV : resTypeIV a k d n = K * resTypeIV a k d (stripZeroOne n) := by
    rw [resTypeIV_def_loc, resTypeIV_def_loc]
    have hfun : integrandTypeIV a k d n =
        fun z₀ ↦ K * integrandTypeIV a k d (stripZeroOne n) z₀ := funext fun z₀ ↦ by
      rw [integrandTypeIV_def_loc, integrandTypeIV_def_loc]
      rw [prod_insertions_string_divisor hmN d n (fun p ↦ (d : ℂ) * polyW p z₀ z₀)
        (by simp) (by simp)]
      dsimp [K]; ring
    rw [hfun, TauCeti.Contour.residue_const_mul]
  rw [ellipticVirtualConst_of_pos a k hd n, ellipticVirtualConst_of_pos a k hd (stripZeroOne n)]
  have hsumI : (∑ σ : Nat.Partition d, resTypeI a k d n σ) =
      K * ∑ σ : Nat.Partition d, resTypeI a k d (stripZeroOne n) σ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ hI σ
  have hsumIII : (∑ f ∈ Finset.Ico 1 d, ∑ σ : Nat.Partition (d - f), resTypeIII a k d n f σ) =
      K * ∑ f ∈ Finset.Ico 1 d, ∑ σ : Nat.Partition (d - f),
        resTypeIII a k d (stripZeroOne n) f σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ hIII f hf σ
  rw [hsumI, hII, hsumIII, hIV]; dsimp [K]; ring

/-- **Degree-$1$ elliptic virtual structure constant reduction**: at $d = 1$ (under the genus-$1$
selection rule), Type (ii) and Type (iii) contributions vanish and Type (i) reduces to a single
univariate residue at $z_0 = 0$ with arm variable $z_1 = 1$, added to `resTypeIV a k 1 n`. -/
theorem ellipticVirtualConst_one_eq_of_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hm : m + 1 ≤ N) (ha : ∀ i, 0 < a i) (_hk : ∀ l, 0 < k l) {n : Fin (N - m) → ℕ}
    (hsel : SatisfiesGWSelectionRule a k 1 1 n) :
    ellipticVirtualConst a k 1 n =
      TauCeti.Contour.residue (fun z₀ ↦
        (topChernPoly a k z₀ / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 * z₀ ^ N)) *
          ((∏ l : Fin m, polyE (k l) z₀ 1) / (polyQ a z₀ 1 * (1 - z₀))) *
          (∏ p : Fin (N - m), (polyW p.val z₀ 1) ^ (n p))) 0 +
        resTypeIV a k 1 n := by
  rw [ellipticVirtualConst_of_pos a k le_rfl n]
  have hII : resTypeII a k 1 n = 0 := rfl
  have hIII : (∑ f ∈ Finset.Ico 1 1, ∑ σ : Nat.Partition (1 - f),
      resTypeIII a k 1 n f σ) = 0 := by simp
  have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {Nat.Partition.indiscrete 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim σ (Nat.Partition.indiscrete 1)
  have hpart : partitionParts (Nat.Partition.indiscrete 1) = [1] := by
    rw [partitionParts_def]; simp
  have hsym : partitionSym (Nat.Partition.indiscrete 1) = 1 := partitionSym_indiscrete le_rfl
  have hlen : partitionLen (Nat.Partition.indiscrete 1) = 1 := by rw [partitionLen_def]; simp
  let G : ℂ → ℂ := fun z₁ ↦
    TauCeti.Contour.residue (fun z₀ ↦
      integrandTypeI a k 1 n (Nat.Partition.indiscrete 1) z₀
        (cast (congrArg ArmVars hpart.symm) (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) 0
  have hI_seq : resTypeI a k 1 n (Nat.Partition.indiscrete 1) = TauCeti.Contour.residue G 0 := by
    rw [resTypeI_def_loc]
    have hgen : ∀ (l : List ℕ) (hl : l = [1]) (F : ArmVars l → ℂ),
        seqArmsResidue l F =
          TauCeti.Contour.residue (fun z₁ : ℂ ↦
            F (cast (congrArg ArmVars hl.symm)
              (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) 0 := by
      intro l hl F; subst hl; rw [seqArmsResidue_cons, seqArmsResidue_nil]
      simp [seqChainResidue_one]
    exact hgen _ hpart _
  have hG_homog : ∀ c : ℂ, c ≠ 0 → G c = c⁻¹ * G 1 := by
    intro c hc; dsimp only [G]
    have h0 : (0 : ℂ) = c * 0 := by ring
    have hcomp := TauCeti.Contour.residue_comp_const_mul
      (fun z₀ ↦ integrandTypeI a k 1 n (Nat.Partition.indiscrete 1) z₀
        (cast (congrArg ArmVars hpart.symm)
          (armVarsCons (fun _ : Fin 1 ↦ c * (1 : ℂ)) armVarsNil))) c 0
    rw [← h0] at hcomp
    have hmul : c * TauCeti.Contour.residue
        (fun z₀ ↦ integrandTypeI a k 1 n (Nat.Partition.indiscrete 1) (c * z₀)
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ c * (1 : ℂ)) armVarsNil))) 0 =
        TauCeti.Contour.residue
          (fun z₀ ↦ integrandTypeI a k 1 n (Nat.Partition.indiscrete 1) z₀
            (cast (congrArg ArmVars hpart.symm)
              (armVarsCons (fun _ : Fin 1 ↦ c * (1 : ℂ)) armVarsNil))) 0 := by
      rw [hcomp, mul_inv_cancel_left₀ hc]
    have hcast_smul : ∀ z₁ : ℂ,
        (cast (congrArg ArmVars hpart.symm)
          (armVarsCons (fun _ : Fin 1 ↦ c * z₁) armVarsNil) :
          ArmVars (partitionParts (Nat.Partition.indiscrete 1))) =
        fun i j ↦ c * (cast (congrArg ArmVars hpart.symm)
          (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil) i j) := by
      intro z₁
      have hgen : ∀ (l : List ℕ) (hl : l = [1]),
          (cast (congrArg ArmVars hl.symm)
            (armVarsCons (fun _ : Fin 1 ↦ c * z₁) armVarsNil) : ArmVars l) =
          fun i j ↦ c * (cast (congrArg ArmVars hl.symm)
            (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil) i j) := by
        intro l hl; subst hl; funext i j; fin_cases i; fin_cases j; rfl
      exact hgen _ hpart
    have hdeg : (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (1 : ℕ) - (1 : ℕ) - 1 = -2 := by
      rw [satisfiesGWSelectionRule_one_iff] at hsel
      simp only [Nat.cast_one, mul_one] at hsel ⊢; omega
    have hfun : (fun z₀ ↦ integrandTypeI a k 1 n (Nat.Partition.indiscrete 1) (c * z₀)
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ c * (1 : ℂ)) armVarsNil))) =
        fun z₀ ↦ c ^ (-2 : ℤ) * integrandTypeI a k 1 n (Nat.Partition.indiscrete 1) z₀
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ (1 : ℂ)) armVarsNil)) := by
      funext z₀; rw [hcast_smul 1, integrandTypeI_smul a k 1 le_rfl hm ha n _ hc, hdeg]
    simp only [mul_one] at hmul hfun ⊢
    rw [← hmul, hfun, TauCeti.Contour.residue_const_mul, ← mul_assoc, ← zpow_one_add₀ hc]
    norm_num [zpow_neg_one]
  have hG1 : G 1 =
      TauCeti.Contour.residue (fun z₀ ↦
        (topChernPoly a k z₀ / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 * z₀ ^ N)) *
          ((∏ l : Fin m, polyE (k l) z₀ 1) / (polyQ a z₀ 1 * (1 - z₀))) *
          (∏ p : Fin (N - m), (polyW p.val z₀ 1) ^ (n p))) 0 := by
    dsimp only [G]; congr 1; funext z₀; rw [integrandTypeI_def_loc]
    have hchain_simp : ∀ (l : List ℕ) (hl : l = [1]),
        armChainFactor a k l z₀
          (cast (congrArg ArmVars hl.symm) (armVarsCons (fun _ : Fin 1 ↦ (1 : ℂ)) armVarsNil)) =
          (∏ l' : Fin m, polyE (k l') z₀ 1) / (polyQ a z₀ 1 * (1 - z₀)) := by
      intro l hl; subst hl; rw [armChainFactor_def_loc]; simp [one_div]
    have hW_simp : ∀ (l : List ℕ) (hl : l = [1]) (p : ℕ),
        armEdgePolyWSum p z₀
          (cast (congrArg ArmVars hl.symm) (armVarsCons (fun _ : Fin 1 ↦ (1 : ℂ)) armVarsNil)) =
          polyW p z₀ 1 := by
      intro l hl p; subst hl
      have h0 : 0 < ([1] : List ℕ).get (0 : Fin 1) := by simp
      have har : armPrevVar z₀ (armVarsCons (fun _ : Fin 1 ↦ (1 : ℂ)) armVarsNil)
          (0 : Fin 1) ⟨0, h0⟩ = z₀ := armPrevVar_zero _ _ _ h0
      change ∑ i : Fin ([1] : List ℕ).length, ∑ j : Fin (([1] : List ℕ).get i),
        polyW p (armPrevVar z₀ (armVarsCons (fun _ : Fin 1 ↦ (1 : ℂ)) armVarsNil) i j)
          (armVarsCons (fun _ : Fin 1 ↦ (1 : ℂ)) armVarsNil i j) = polyW p z₀ 1
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, List.get_eq_getElem,
        armVarsCons_zero]
      have hfin1 : (Finset.univ : Finset (Fin ([1][0]'(by simp)))) = {⟨0, h0⟩} := by
        ext ⟨j, hj⟩; simp only [List.getElem_cons_zero] at hj; simp [Fin.ext_iff]
      rw [hfin1, Finset.sum_singleton, har]
    rw [hsym, hlen, hchain_simp _ hpart]; simp_rw [hW_simp _ hpart]
    have hden1 : (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (1 - 1)) = 1 := by simp
    rw [hden1, div_one]; push_cast; ring
  rw [huniv, Finset.sum_singleton, hII, hIII, hI_seq, residue_zero_of_homog_neg_one hG_homog, hG1]
  ring

end StringDivisorAndDegreeOne

/-! ### 3. Proposition 5.1 and Appendix A: Calabi–Yau Type (iii) Vanishing -/

section CalabiYauAppendixA

/-- On a Calabi–Yau complete intersection ($c_1 = 0$), the genus-$1$ selection rule with $n_0 = 0$
forces $n_p = 0$ for every $p \ge 2$. -/
theorem eq_zero_of_satisfiesGWSelectionRule_one_isCalabiYau {N m d : ℕ} {a : Fin N → ℕ}
    {k : Fin m → ℕ} (hcy : IsCalabiYauWCI a k) (hm : m + 1 ≤ N)
    {n : Fin (N - m) → ℕ} (hn0 : n ⟨0, by omega⟩ = 0)
    (hsel : SatisfiesGWSelectionRule a k 1 d n) :
    ∀ p : Fin (N - m), 2 ≤ p.val → n p = 0 := by
  rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff a k).mpr hcy, zero_mul] at hsel
  have hnonneg : ∀ p : Fin (N - m), 0 ≤ (n p : ℤ) * ((p.val : ℤ) - 1) := by
    intro p; rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
    · have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
      rw [hp_eq, hn0]; simp
    · exact mul_nonneg (Nat.cast_nonneg _) (by omega)
  intro p hp2
  have hterm0 : (n p : ℤ) * ((p.val : ℤ) - 1) = 0 := by
    have hle := Finset.single_le_sum (fun q _ ↦ hnonneg q) (Finset.mem_univ p)
    have hge := hnonneg p; omega
  rcases mul_eq_zero.mp hterm0 with hnp | hp1
  · exact_mod_cast hnp
  · exfalso; omega

/-- **Appendix A key diagonal residue vanishing**: on any Calabi–Yau weighted complete
intersection (`IsCalabiYauWCI a k`) with `0 < N`, `0 < m`, `∀ i, 0 < a i`, `∀ l, 0 < k l`,
`1 ≤ f`, and `∀ p : Fin (N - m), 2 ≤ p.val → n p = 0`, the inner $w$-residue of
`integrandTypeIII` at $w = z_0$ vanishes for every `z₀` and `zs`. -/
theorem residue_w_integrandTypeIII_eq_zero_of_isCalabiYau {N m d f : ℕ} {a : Fin N → ℕ}
    {k : Fin m → ℕ} (hcy : IsCalabiYauWCI a k) (hN : 0 < N) (hm : 0 < m)
    (ha : ∀ i, 0 < a i) (hk : ∀ l, 0 < k l) (hf : 1 ≤ f) (hfd : f ≤ d)
    {n : Fin (N - m) → ℕ} (hn2 : ∀ p : Fin (N - m), 2 ≤ p.val → n p = 0)
    (σ : Nat.Partition (d - f)) (z₀ : ℂ) (zs : ArmVars (partitionParts σ)) :
    TauCeti.Contour.residue (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀ = 0 := by
  by_cases hz0 : z₀ = 0
  · subst hz0
    have hfn0 : ∀ w : ℂ, integrandTypeIII a k d n f σ w 0 zs = 0 := fun w ↦ by
      rw [integrandTypeIII_def_loc]
      obtain ⟨l₀⟩ := Fin.pos_iff_nonempty.mp hm
      have hterm0 : ((1 / ((k l₀ : ℂ) * (0 : ℂ)) ^ (partitionLen σ - 1)) *
            (polyE (k l₀) w 0 * (polyE (k l₀) 0 0) ^ (f - 1)) /
            (((k l₀ : ℂ) * w) * ((k l₀ : ℂ) * (0 : ℂ)) ^ f)) = 0 := by
        simp [zero_pow (by omega : f ≠ 0)]
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀) hterm0, mul_zero, zero_mul, zero_mul]
    simp_rw [hfn0]; exact TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const
  · by_cases hn0 : ∃ h0 : 0 < N - m, n ⟨0, h0⟩ ≠ 0
    · obtain ⟨h0, hn0_ne⟩ := hn0
      have hzero : ∀ w : ℂ, integrandTypeIII a k d n f σ w z₀ zs = 0 := fun w ↦ by
        rw [integrandTypeIII_def_loc]
        have hfac0 : (polyW (⟨0, h0⟩ : Fin (N - m)).val w z₀ +
              ((f - 1 : ℕ) : ℂ) * polyW (⟨0, h0⟩ : Fin (N - m)).val z₀ z₀ +
              armEdgePolyWSum (⟨0, h0⟩ : Fin (N - m)).val z₀ zs) ^ (n ⟨0, h0⟩) = 0 := by
          simp [zero_pow hn0_ne]
        rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, h0⟩ : Fin (N - m))) hfac0, mul_zero]
      simp_rw [hzero]; exact TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const
    · have hW_const : ∀ w : ℂ,
          (∏ p : Fin (N - m),
            (polyW p.val w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p.val z₀ z₀ +
              armEdgePolyWSum p.val z₀ zs) ^ (n p)) =
            ∏ p : Fin (N - m), if p.val = 1 then (d : ℂ) ^ (n p) else 1 := by
        intro w; refine Finset.prod_congr rfl fun p _ ↦ ?_
        rcases lt_or_ge p.val 2 with hp2 | hp2
        · rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
          · have h0 : 0 < N - m := p.isLt.trans_le' (Nat.zero_le _)
            have hnp : n p = 0 := by
              by_contra hne
              have hp_eq : p = ⟨0, h0⟩ := Fin.ext hp0
              exact hn0 ⟨h0, hp_eq ▸ hne⟩
            rw [hnp, pow_zero, ite_eq_right (by omega)]
          · have hp1' : p.val = 1 := by omega
            rw [ite_eq_left hp1', hp1', typeIII_polyW_sum_one hf hfd σ w z₀ zs]
        · rw [ite_eq_right (by omega), hn2 p hp2, pow_zero]
      let gRest : ℂ :=
        ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * z₀ ^ (N * (f - 1)))) *
          (1 / (polyQ a z₀ z₀) ^ (f - 1)) *
          (∏ l : Fin m, (1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
            ((polyE (k l) z₀ z₀) ^ (f - 1) / ((k l : ℂ) * z₀) ^ f)) *
          armChainFactor a k (partitionParts σ) z₀ zs *
          ∏ p : Fin (N - m), if p.val = 1 then (d : ℂ) ^ (n p) else 1
      let P : ℂ → ℂ := fun w ↦
        (-(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N) *
          (1 / polyQ a w z₀) * ∏ l : Fin m, (polyE (k l) w z₀ / ((k l : ℂ) * w))
      have hfactor : ∀ w : ℂ,
          integrandTypeIII a k d n f σ w z₀ zs = gRest * (P w / (w - z₀) ^ 2) := by
        intro w; rw [integrandTypeIII_def_loc, hW_const w]
        have hEprod : (∏ l : Fin m, (1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
              (polyE (k l) w z₀ * (polyE (k l) z₀ z₀) ^ (f - 1)) /
              (((k l : ℂ) * w) * ((k l : ℂ) * z₀) ^ f)) =
            (∏ l : Fin m, (1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
              ((polyE (k l) z₀ z₀) ^ (f - 1) / ((k l : ℂ) * z₀) ^ f)) *
              (∏ l : Fin m, (polyE (k l) w z₀ / ((k l : ℂ) * w))) := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_; ring
        rw [hEprod]; dsimp only [gRest, P]
        have hQsplit : (1 / ((w - z₀) ^ 2 * polyQ a w z₀ * (polyQ a z₀ z₀) ^ (f - 1))) =
            (1 / (w - z₀) ^ 2) * (1 / polyQ a w z₀) * (1 / (polyQ a z₀ z₀) ^ (f - 1)) := by
          rw [one_div_mul_one_div, one_div_mul_one_div]
        rw [hQsplit]; ring
      rw [show (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) =
          fun w ↦ gRest * (P w / (w - z₀) ^ 2) from funext hfactor,
        TauCeti.Contour.residue_const_mul]
      suffices hderiv0 : TauCeti.Contour.residue (fun w ↦ P w / (w - z₀) ^ 2) z₀ = 0 by
        rw [hderiv0, mul_zero]
      let f₁ : ℂ → ℂ := fun w ↦
        -(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N
      let f₂ : ℂ → ℂ := fun w ↦ (polyQ a w z₀)⁻¹
      let f₃ : ℂ → ℂ := fun w ↦ ∏ l : Fin m, (polyE (k l) w z₀ / ((k l : ℂ) * w))
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hzN_ne : z₀ ^ N ≠ 0 := pow_ne_zero N hz0
      have hQ0 : polyQ a z₀ z₀ ≠ 0 := polyQ_diag_ne_zero ha hz0
      have hf1 : HasDerivAt f₁ (((N : ℂ) - m) / z₀ ^ (N + 1)) z₀ := by
        have hpow : HasDerivAt (fun w : ℂ ↦ (w ^ N)⁻¹)
            (-((N : ℂ) * z₀ ^ (N - 1)) / (z₀ ^ N) ^ 2) z₀ := (hasDerivAt_pow N z₀).inv hzN_ne
        have hf1' : HasDerivAt f₁
            (-(((N : ℂ) - m) / (N : ℂ)) * (-((N : ℂ) * z₀ ^ (N - 1)) / (z₀ ^ N) ^ 2)) z₀ := by
          simpa only [f₁, div_eq_mul_inv] using
            (hpow.const_mul (-(((N : ℂ) - m) / (N : ℂ)))).sub_const
              ((((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N)
        convert hf1' using 1
        have hN1 : N - 1 + 1 = N := by omega
        have hpow_z : z₀ ^ N * z₀ ^ N = (z₀ ^ N * z₀) * z₀ ^ (N - 1) := by
          have : z₀ ^ N = z₀ * z₀ ^ (N - 1) := by
            nth_rw 1 [← hN1, pow_succ']
          conv_lhs => rhs; rw [this]
          ring
        field_simp [hN_ne, hz0]; rw [pow_succ z₀ N, pow_two (z₀ ^ N), hpow_z]; ring
      have hf2 : HasDerivAt f₂ (-(deriv (fun w ↦ polyQ a w z₀) z₀ / polyQ a z₀ z₀ ^ 2)) z₀ :=
        (hasDerivAt_polyQ_diag a z₀).inv hQ0 |>.congr_deriv (by rw [deriv_polyQ_diag]; ring)
      have hf3 : HasDerivAt f₃
          (∑ i : Fin m, (∏ l ∈ Finset.univ.erase i, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀))) *
            (((k i : ℂ) * z₀) ^ (k i) * (((k i : ℂ) - 1) / (2 * z₀)))) z₀ := by
        simpa only [f₃, smul_eq_mul] using HasDerivAt.fun_finsetProd fun l _ ↦
          hasDerivAt_polyE_div_diag (hk l) hz0
      have hP_eq : P = fun w ↦ f₁ w * f₂ w * f₃ w := by
        funext w; simp only [P, f₁, f₂, f₃, one_div]
      have hP_deriv : HasDerivAt P
          (((((N : ℂ) - m) / z₀ ^ (N + 1)) * f₂ z₀ +
              f₁ z₀ * (-(deriv (fun w ↦ polyQ a w z₀) z₀ / polyQ a z₀ z₀ ^ 2))) * f₃ z₀ +
            (f₁ z₀ * f₂ z₀) *
              (∑ i : Fin m,
                (∏ l ∈ Finset.univ.erase i, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀))) *
                  (((k i : ℂ) * z₀) ^ (k i) * (((k i : ℂ) - 1) / (2 * z₀))))) z₀ := by
        simpa only [hP_eq] using (hf1.fun_mul hf2).fun_mul hf3
      have hP_an : AnalyticAt ℂ P z₀ := by
        have h1 : AnalyticAt ℂ f₁ z₀ :=
          (analyticAt_const.div (analyticAt_id.pow N) hzN_ne).sub analyticAt_const
        have h2 : AnalyticAt ℂ f₂ z₀ := (analyticAt_polyQ_left a z₀ z₀).inv hQ0
        have h3 : AnalyticAt ℂ f₃ z₀ := Finset.analyticAt_fun_prod Finset.univ fun l _ ↦
          (analyticAt_polyE_left (k l) z₀ z₀).div (analyticAt_const.mul analyticAt_id)
            (mul_ne_zero (Nat.cast_ne_zero.mpr (hk l).ne') hz0)
        rw [hP_eq]; exact (h1.mul h2).mul h3
      rw [residue_double_pole_at_diag hP_an, hP_deriv.deriv]
      have hf1_val : f₁ z₀ = -2 / z₀ ^ N := by
        dsimp only [f₁]; field_simp [hN_ne, hzN_ne]; ring
      have hf3_fac : ∀ l : Fin m, polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀) = ((k l : ℂ) * z₀) ^ (k l) :=
        fun l ↦ by
          rw [polyE_diag (k l) z₀, pow_succ]
          exact mul_div_cancel_right₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr (hk l).ne') hz0)
      have hf3_val : f₃ z₀ = ∏ l : Fin m, ((k l : ℂ) * z₀) ^ (k l) :=
        Finset.prod_congr rfl fun l _ ↦ hf3_fac l
      have hE_sum : (∑ i : Fin m,
            (∏ l ∈ Finset.univ.erase i, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀))) *
              (((k i : ℂ) * z₀) ^ (k i) * (((k i : ℂ) - 1) / (2 * z₀)))) =
          f₃ z₀ * ∑ i : Fin m, ((k i : ℂ) - 1) / (2 * z₀) := by
        rw [Finset.mul_sum, hf3_val]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have herase : (∏ l ∈ Finset.univ.erase i, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀))) =
            ∏ l ∈ Finset.univ.erase i, ((k l : ℂ) * z₀) ^ (k l) :=
          Finset.prod_congr rfl fun l _ ↦ hf3_fac l
        have hsplit : (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (k l)) =
            ((k i : ℂ) * z₀) ^ (k i) * ∏ l ∈ Finset.univ.erase i, ((k l : ℂ) * z₀) ^ (k l) :=
          (Finset.mul_prod_erase Finset.univ (fun l ↦ ((k l : ℂ) * z₀) ^ (k l))
            (Finset.mem_univ i)).symm
        rw [herase, hsplit]; ring
      have hQ_term : deriv (fun w ↦ polyQ a w z₀) z₀ / polyQ a z₀ z₀ ^ 2 =
          (∑ i : Fin N, ((a i - 1 : ℕ) : ℂ) / (2 * z₀)) * f₂ z₀ := by
        rw [← deriv_polyQ_diag_div a ha hz0]; dsimp only [f₂]; ring
      rw [hE_sum, hQ_term, hf1_val]
      have hcy_c : ((N : ℂ) - m) + (∑ i : Fin N, ((a i - 1 : ℕ) : ℂ)) -
          ∑ i : Fin m, ((k i : ℂ) - 1) = 0 := by
        have hpt : ∀ i : Fin N, ((a i - 1 : ℕ) : ℂ) = (a i : ℂ) - 1 := fun i ↦ by
          exact_mod_cast Nat.cast_sub (ha i)
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        have hcy' : (∑ i : Fin N, (a i : ℂ)) = ∑ i : Fin m, (k i : ℂ) := by exact_mod_cast hcy
        rw [hcy']; ring
      have hsum_comb : ((N : ℂ) - m) / (2 * z₀) +
          (∑ i : Fin N, ((a i - 1 : ℕ) : ℂ) / (2 * z₀)) -
          (∑ i : Fin m, ((k i : ℂ) - 1) / (2 * z₀)) = 0 := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← sub_div, hcy_c, zero_div]
      calc
        ((((N : ℂ) - m) / z₀ ^ (N + 1)) * f₂ z₀ +
            (-2 / z₀ ^ N) * -((∑ i : Fin N, ((a i - 1 : ℕ) : ℂ) / (2 * z₀)) * f₂ z₀)) * f₃ z₀ +
          ((-2 / z₀ ^ N) * f₂ z₀) * (f₃ z₀ * ∑ i : Fin m, ((k i : ℂ) - 1) / (2 * z₀))
            = (2 / z₀ ^ N) * f₂ z₀ * f₃ z₀ *
                (((N : ℂ) - m) / (2 * z₀) +
                  (∑ i : Fin N, ((a i - 1 : ℕ) : ℂ) / (2 * z₀)) -
                  ∑ i : Fin m, ((k i : ℂ) - 1) / (2 * z₀)) := by
              rw [pow_succ z₀ N]; ring
        _ = 0 := by rw [hsum_comb, mul_zero]

/-- **Proposition 5.1 (Calabi–Yau Type (iii) vanishing)**: on any Calabi–Yau complete
intersection with `0 < m`, `m + 1 ≤ N`, `∀ i, 0 < a i`, `∀ l, 0 < k l`, and `1 ≤ d`, every
Type (iii) star-graph residue `resTypeIII a k d n f σ` vanishes for arbitrary insertion tuple
`n : Fin (N - m) → ℕ`. -/
theorem resTypeIII_eq_zero_of_isCalabiYau {N m d : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hcy : IsCalabiYauWCI a k) (hm0 : 0 < m) (hmN : m + 1 ≤ N) (ha : ∀ i, 0 < a i)
    (hk : ∀ l, 0 < k l) (_hd : 1 ≤ d) (n : Fin (N - m) → ℕ)
    {f : ℕ} (hf : f ∈ Finset.Ico 1 d) (σ : Nat.Partition (d - f)) :
    resTypeIII a k d n f σ = 0 := by
  by_cases hsel : SatisfiesGWSelectionRule a k 1 d n
  · have hN : 0 < N := by omega
    rw [Finset.mem_Ico] at hf; rw [resTypeIII_def_loc]
    by_cases hn0 : n ⟨0, by omega⟩ = 0
    · have hn2 := eq_zero_of_satisfiesGWSelectionRule_one_isCalabiYau hcy hmN hn0 hsel
      have hinner : (fun zs ↦ TauCeti.Contour.residue
          (fun z₀ ↦ TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) 0) = 0 := by
        funext zs
        have hw : (fun z₀ ↦ TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) = 0 := funext fun z₀ ↦
          residue_w_integrandTypeIII_eq_zero_of_isCalabiYau hcy hN hm0 ha hk hf.1 hf.2.le
            hn2 σ z₀ zs
        rw [hw]; exact TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const
      rw [hinner, show (0 : ArmVars (partitionParts σ) → ℂ) = fun _ ↦ (0 : ℂ) * 0 by funext _; simp,
        seqArmsResidue_const_mul]; simp
    · have hinner : (fun zs ↦ TauCeti.Contour.residue
          (fun z₀ ↦ TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) 0) = 0 := by
        funext zs
        have hzero : ∀ w z₀ : ℂ, integrandTypeIII a k d n f σ w z₀ zs = 0 := fun w z₀ ↦ by
          rw [integrandTypeIII_def_loc]
          have hfac0 : (polyW (⟨0, by omega⟩ : Fin (N - m)).val w z₀ +
                ((f - 1 : ℕ) : ℂ) * polyW (⟨0, by omega⟩ : Fin (N - m)).val z₀ z₀ +
                armEdgePolyWSum (⟨0, by omega⟩ : Fin (N - m)).val z₀ zs) ^
                (n ⟨0, by omega⟩) = 0 := by simp [zero_pow hn0]
          rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (N - m))) hfac0, mul_zero]
        have hw : (fun z₀ ↦ TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) = 0 := funext fun z₀ ↦ by
          simp_rw [hzero]; exact TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const
        rw [hw]; exact TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const
      rw [hinner, show (0 : ArmVars (partitionParts σ) → ℂ) = fun _ ↦ (0 : ℂ) * 0 by funext _; simp,
        seqArmsResidue_const_mul]; simp
  · exact resTypeIII_eq_zero_of_not_sel ha hk hsel f hf σ

/-- **Calabi–Yau simplification of `ellipticVirtualConst`**: for any Calabi–Yau complete
intersection (`0 < m`, `m + 1 ≤ N`, `∀ i, 0 < a i`, `∀ l, 0 < k l`) and any `1 ≤ d`,
`ellipticVirtualConst a k d n` equals the sum of Type (i), Type (ii), and Type (iv) terms only.
-/
theorem ellipticVirtualConst_of_isCalabiYau {N m d : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hcy : IsCalabiYauWCI a k) (hm0 : 0 < m) (hmN : m + 1 ≤ N) (ha : ∀ i, 0 < a i)
    (hk : ∀ l, 0 < k l) (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) :
    ellipticVirtualConst a k d n =
      (∑ σ : Nat.Partition d, resTypeI a k d n σ) +
        resTypeII a k d n +
        resTypeIV a k d n := by
  rw [ellipticVirtualConst_of_pos a k hd n]
  have hIII : (∑ f ∈ Finset.Ico 1 d, ∑ σ : Nat.Partition (d - f), resTypeIII a k d n f σ) = 0 :=
    Finset.sum_eq_zero fun f hf ↦ Finset.sum_eq_zero fun σ _ ↦
      resTypeIII_eq_zero_of_isCalabiYau hcy hm0 hmN ha hk hd n hf σ
  rw [hIII, add_zero]

end CalabiYauAppendixA

end

end Papers.arxiv_2504_14273
