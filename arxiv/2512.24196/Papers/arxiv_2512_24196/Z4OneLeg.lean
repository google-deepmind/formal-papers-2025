module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.MacMahonRatios
public import Papers.arxiv_2512_24196.OrbifoldZnNotations
public import Papers.arxiv_2512_24196.OrbifoldZnVertex
public import Papers.arxiv_2512_24196.StaircaseTransfer

/-!
# 1-Leg DT $\mathbb{Z}_4$-Vertex on Staircases (Lemma 4.34)

Formalization of Lemma 4.34 (`\label{Z4-1-leg}`, lines 2780–2873) of Yijie Lin, *"On the 1-leg
Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under
standard Lean axioms:

- Closed-form evaluation of the $1$-leg $\mathbb{Z}_4$-vertex
  $V_{\emptyset\emptyset\nu}^{\mathbb{Z}_4}(q_0, q_b, q_c, q_a)$ on staircases
  $\nu = (m, m - 1, \dots, 1)$ for all $m \in \mathbb{N}$ (`lemma4_34_z4_one_leg`).
- $q_a \leftrightarrow q_b$ symmetry (`lemma4_34_z4_one_leg_swap_ab`) and formal-series variable
  renaming lemmas for MacMahon ratios and zero-leg $\mathbb{Z}_4$-vertex formulas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Lemma 4.34 (`\label{Z4-1-leg}`, lines 2780–2873) -/

section Lemma434

private lemma macMahonAux2_nat_succ {σ : Type*} {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hq0 : q ≠ 0) (hne : ∀ k : ℕ, x * q ^ k ≠ 1) (n : ℕ) :
    macMahonAux2 x q ((n + 1 : ℕ) : ℤ) =
      macMahonAux2 x q (n : ℤ) * ∏ j ∈ Finset.range (n + 1), (1 - x * q ^ j)⁻¹ := by
  have hxpow : IsFormalQPair (x * q ^ n) q := by
    simpa [zpow_natCast] using isFormalQPair_mul_zpow hx (n : ℤ)
  have hshift := macMahon_mul_qPochhammerInf_shift hxpow hq0 (fun k hk ↦ by
    rw [mul_assoc, ← pow_add]; exact hne (n + k))
  have hpoch := qPochhammerInf_eq_prod_mul_shift hx (n + 1)
  have hqp_shift_ne : qPochhammerInf (x * q ^ (n + 1)) q ≠ 0 := by
    have hx1 : IsFormalQPair (x * q ^ (n + 1)) q := by
      rw [← zpow_natCast]; exact isFormalQPair_mul_zpow hx (n + 1)
    exact qPochhammerInf_ne_zero hx1 (fun k ↦ by rw [mul_assoc, ← pow_add]; exact hne (n + 1 + k))
  have hqp_ne : qPochhammerInf x q ≠ 0 := qPochhammerInf_ne_zero hx hne
  have hmx_ne : macMahon x q ≠ 0 := macMahon_ne_zero hx (fun k _ ↦ hne k)
  have hprod_ne : (∏ j ∈ Finset.range (n + 1), (1 - x * q ^ j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hne j).symm
  rw [show x * q ^ n * q = x * q ^ (n + 1) by rw [pow_succ]; ring] at hshift
  rw [macMahonAux2_def, macMahonAux2_def, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
    hshift, Finset.prod_inv_distrib, pow_succ, hpoch]
  field_simp [hqp_shift_ne, hqp_ne, hmx_ne, hprod_ne]
  ring_nf

private lemma z2z2_macMahonAux2_nat_succ (e1 e2 e3 e4 : ℤ)
    (hne : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (n : ℕ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahonAux2 x qProd ((n + 1 : ℕ) : ℤ) =
      macMahonAux2 x qProd (n : ℤ) * ∏ j ∈ Finset.range (n + 1), (1 - x * qProd ^ j)⁻¹ :=
  macMahonAux2_nat_succ (isFormalQPair_z2z2_monomial e1 e2 e3 e4) qProd_ne_zero
    (fun k ↦ by
      simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq hne (k : ℤ)) n

private lemma mem_bcyCells_staircase {m : ℕ} {p : ℕ × ℕ} :
    p ∈ (YoungDiagram.staircase m).bcyCells ↔ p.1 + p.2 < m := by
  rw [YoungDiagram.mem_bcyCells, YoungDiagram.memBCY_iff, YoungDiagram.rowLen_staircase]; omega

private lemma bcyCells_staircase_add_two (m : ℕ) :
    (YoungDiagram.staircase (m + 2)).bcyCells =
      ((YoungDiagram.staircase m).bcyCells.image (fun p ↦ (p.1 + 1, p.2 + 1))) ∪
        (((Finset.range (m + 2)).image (fun j ↦ (0, j))) ∪
          ((Finset.Ico 1 (m + 2)).image (fun i ↦ (i, 0)))) := by
  ext ⟨i, j⟩
  simp only [mem_bcyCells_staircase, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · intro hij
    rcases i with _ | i
    · exact Or.inr (Or.inl ⟨j, by omega, rfl, rfl⟩)
    · rcases j with _ | j
      · exact Or.inr (Or.inr ⟨i + 1, ⟨by omega, by omega⟩, rfl, rfl⟩)
      · exact Or.inl ⟨(i, j), by omega, rfl, rfl⟩
  · rintro (⟨⟨a, b⟩, hab, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩ | ⟨a, ⟨_, ha⟩, rfl, rfl⟩) <;> omega

private lemma bcyCells_staircase_add_two_disjoint (m : ℕ) :
    Disjoint ((YoungDiagram.staircase m).bcyCells.image (fun p ↦ (p.1 + 1, p.2 + 1)))
      (((Finset.range (m + 2)).image (fun j ↦ (0, j))) ∪
        ((Finset.Ico 1 (m + 2)).image (fun i ↦ (i, 0)))) ∧
    Disjoint ((Finset.range (m + 2)).image (fun j ↦ (0, j)))
      ((Finset.Ico 1 (m + 2)).image (fun i ↦ (i, 0))) := by
  refine ⟨Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_, Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_⟩
  · rcases Finset.mem_image.mp hp1 with ⟨⟨a, b⟩, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hp2
    rcases hp2 with ⟨_, _, h0, _⟩ | ⟨_, _, _, h0⟩ <;> omega
  · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨i, hi, heq⟩
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have h0 : i = 0 := congrArg Prod.fst heq
    omega

private lemma znDiagColorCount_four_staircase_add_two (m : ℕ) (k : ZMod 4) :
    znDiagColorCount 4 (YoungDiagram.staircase (m + 2)) k =
      znDiagColorCount 4 (YoungDiagram.staircase m) k +
        ((Finset.range (m + 2)).filter fun j : ℕ ↦ -(j : ZMod 4) = k).card +
        ((Finset.Ico 1 (m + 2)).filter fun i : ℕ ↦ (i : ZMod 4) = k).card := by
  obtain ⟨hd1, hd2⟩ := bcyCells_staircase_add_two_disjoint m
  rw [znDiagColorCount_def, znDiagColorCount_def, bcyCells_staircase_add_two,
    Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (hd1.mono (Finset.filter_subset _ _)
      (Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_left)
        ((Finset.filter_subset _ _).trans Finset.subset_union_right))),
    Finset.card_union_of_disjoint (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h1 : (((YoungDiagram.staircase m).bcyCells.image (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2 + 1))).filter
      fun p : ℕ × ℕ ↦ (p.1 : ZMod 4) - (p.2 : ZMod 4) = k).card =
      ((YoungDiagram.staircase m).bcyCells.filter
        fun p : ℕ × ℕ ↦ (p.1 : ZMod 4) - (p.2 : ZMod 4) = k).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h ↦ by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega))]
    congr 1; ext p
    simp only [Finset.mem_filter, Nat.cast_add, Nat.cast_one]
    constructor <;> rintro ⟨hp, hk⟩ <;> refine ⟨hp, ?_⟩ <;> linear_combination hk
  have h2 : (((Finset.range (m + 2)).image (fun j : ℕ ↦ (0, j))).filter
      fun p : ℕ × ℕ ↦ (p.1 : ZMod 4) - (p.2 : ZMod 4) = k).card =
      ((Finset.range (m + 2)).filter fun j : ℕ ↦ -(j : ZMod 4) = k).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
    simp only [Nat.cast_zero, zero_sub]
  have h3 : (((Finset.Ico 1 (m + 2)).image (fun i : ℕ ↦ (i, 0))).filter
      fun p : ℕ × ℕ ↦ (p.1 : ZMod 4) - (p.2 : ZMod 4) = k).card =
      ((Finset.Ico 1 (m + 2)).filter fun i : ℕ ↦ (i : ZMod 4) = k).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
    simp only [Nat.cast_zero, sub_zero]
  rw [h1, h2, h3, add_assoc]

private lemma card_filter_zmod4_range_add_four (n : ℕ) (k : ZMod 4) :
    ((Finset.range (n + 4)).filter fun j : ℕ ↦ (j : ZMod 4) = k).card =
      ((Finset.range n).filter fun j : ℕ ↦ (j : ZMod 4) = k).card + 1 := by
  have hsplit : Finset.range (n + 4) = Finset.range n ∪ Finset.Ico n (n + 4) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n (n + 4)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  have himg : Finset.Ico n (n + 4) = (Finset.range 4).image (fun r ↦ n + r) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - n, by omega, by omega⟩, fun ⟨r, hr, hx⟩ ↦ by omega⟩
  rw [himg, Finset.filter_image, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
  have hfin : ((Finset.range 4).filter fun r : ℕ ↦ ((n + r : ℕ) : ZMod 4) = k).card =
      ((Finset.univ : Finset (ZMod 4)).filter fun r : ZMod 4 ↦ (n : ZMod 4) + r = k).card := by
    refine Finset.card_bij (fun r _ ↦ (r : ZMod 4)) (fun r hr ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun r hr ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
        Nat.cast_add] at hr ⊢
      exact hr.2
    · simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv; exact hv
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
      simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_add, ZMod.natCast_zmod_val]
      exact ⟨r.val_lt, hr⟩
  rw [hfin]
  have hsing : ((Finset.univ : Finset (ZMod 4)).filter fun r : ZMod 4 ↦ (n : ZMod 4) + r = k) =
      {k - (n : ZMod 4)} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]; ring⟩
  rw [hsing, Finset.card_singleton]

private lemma card_filter_neg_zmod4_range_add_four (n : ℕ) (k : ZMod 4) :
    ((Finset.range (n + 4)).filter fun j : ℕ ↦ -(j : ZMod 4) = k).card =
      ((Finset.range n).filter fun j : ℕ ↦ -(j : ZMod 4) = k).card + 1 := by
  have heq (m : ℕ) : ((Finset.range m).filter fun j : ℕ ↦ -(j : ZMod 4) = k) =
      ((Finset.range m).filter fun j : ℕ ↦ (j : ZMod 4) = -k) := by
    ext j; simp only [Finset.mem_filter, neg_eq_iff_eq_neg]
  rw [heq, heq, card_filter_zmod4_range_add_four]

private lemma card_filter_zmod4_Ico_add_four (n : ℕ) (k : ZMod 4) :
    ((Finset.Ico 1 (n + 5)).filter fun i : ℕ ↦ (i : ZMod 4) = k).card =
      ((Finset.Ico 1 (n + 1)).filter fun i : ℕ ↦ (i : ZMod 4) = k).card + 1 := by
  have h0 (m : ℕ) : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h1 := card_filter_zmod4_range_add_four (n + 1) k
  rw [show n + 1 + 4 = n + 4 + 1 by omega, h0 (n + 4), h0 n,
    show n + 4 + 1 = n + 5 by omega, Finset.filter_insert, Finset.filter_insert] at h1
  have hnot (m : ℕ) :
      (0 : ℕ) ∉ (Finset.Ico 1 (m + 1)).filter (fun i : ℕ ↦ (i : ZMod 4) = k) := by
    simp
  split_ifs at h1 with h
  · rw [Finset.card_insert_of_notMem (hnot (n + 4)),
      Finset.card_insert_of_notMem (hnot n), show n + 4 + 1 = n + 5 by omega] at h1
    omega
  · rw [show n + 4 + 1 = n + 5 by omega] at h1
    exact h1

/-- Exact closed form for the discrete Laplacian exponent in
`znFactorO 4 (YoungDiagram.staircase m)` across all four residue classes $m \bmod 4$. -/
private lemma znFactorO_four_staircase_exponents (m : ℕ) :
    let e (k : ZMod 4) : ℤ :=
      -2 * (znDiagColorCount 4 (YoungDiagram.staircase m) k : ℤ) +
        (znDiagColorCount 4 (YoungDiagram.staircase m) (k + 1) : ℤ) +
        (znDiagColorCount 4 (YoungDiagram.staircase m) (k - 1) : ℤ)
    (m % 4 = 0 → e 0 = (m / 2 : ℕ) ∧ e 1 = -((m / 2 : ℕ) : ℤ) ∧
      e 2 = (m / 2 : ℕ) ∧ e 3 = -((m / 2 : ℕ) : ℤ)) ∧
    (m % 4 = 1 → e 0 = -(((m + 1) / 2 : ℕ) : ℤ) - 1 ∧ e 1 = ((m + 1) / 2 : ℕ) ∧
      e 2 = -(((m + 1) / 2 : ℕ) : ℤ) + 1 ∧ e 3 = ((m + 1) / 2 : ℕ)) ∧
    (m % 4 = 2 → e 0 = ((m / 2 : ℕ) : ℤ) - 1 ∧ e 1 = -((m / 2 : ℕ) : ℤ) ∧
      e 2 = ((m / 2 : ℕ) : ℤ) + 1 ∧ e 3 = -((m / 2 : ℕ) : ℤ)) ∧
    (m % 4 = 3 → e 0 = -(((m + 1) / 2 : ℕ) : ℤ) ∧ e 1 = ((m + 1) / 2 : ℕ) ∧
      e 2 = -(((m + 1) / 2 : ℕ) : ℤ) ∧ e 3 = ((m + 1) / 2 : ℕ)) := by
  have hstep : ∀ n : ℕ, ∀ k : ZMod 4,
      znDiagColorCount 4 (YoungDiagram.staircase (n + 4)) k =
        znDiagColorCount 4 (YoungDiagram.staircase n) k +
          ((Finset.range (n + 2)).filter fun j : ℕ ↦ -(j : ZMod 4) = k).card +
          ((Finset.Ico 1 (n + 2)).filter fun i : ℕ ↦ (i : ZMod 4) = k).card +
          ((Finset.range (n + 4)).filter fun j : ℕ ↦ -(j : ZMod 4) = k).card +
          ((Finset.Ico 1 (n + 4)).filter fun i : ℕ ↦ (i : ZMod 4) = k).card := fun n k ↦ by
    rw [show n + 4 = (n + 2) + 2 by omega, znDiagColorCount_four_staircase_add_two,
      znDiagColorCount_four_staircase_add_two]
  -- Prove the step for the Laplacian directly: `e(n + 4, k) = e(n, k) + (-1)^n * 2 * (-1)^k`
  have hlap_step : ∀ n : ℕ,
      let d (r : ℕ) (k : ZMod 4) : ℤ :=
        -2 * (znDiagColorCount 4 (YoungDiagram.staircase r) k : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase r) (k + 1) : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase r) (k - 1) : ℤ)
      (n % 2 = 0 →
        d (n + 4) 0 = d n 0 + 2 ∧ d (n + 4) 1 = d n 1 - 2 ∧
        d (n + 4) 2 = d n 2 + 2 ∧ d (n + 4) 3 = d n 3 - 2) ∧
      (n % 2 = 1 →
        d (n + 4) 0 = d n 0 - 2 ∧ d (n + 4) 1 = d n 1 + 2 ∧
        d (n + 4) 2 = d n 2 - 2 ∧ d (n + 4) 3 = d n 3 + 2) := by
    intro n d
    -- Reduce the added sum of 4 filter counts modulo 4
    let g (r : ℕ) (k : ZMod 4) : ℤ :=
      (((Finset.range (r + 2)).filter fun j : ℕ ↦ -(j : ZMod 4) = k).card : ℤ) +
        (((Finset.Ico 1 (r + 2)).filter fun i : ℕ ↦ (i : ZMod 4) = k).card : ℤ) +
        (((Finset.range (r + 4)).filter fun j : ℕ ↦ -(j : ZMod 4) = k).card : ℤ) +
        (((Finset.Ico 1 (r + 4)).filter fun i : ℕ ↦ (i : ZMod 4) = k).card : ℤ)
    have hdg (k : ZMod 4) : d (n + 4) k = d n k + (-2 * g n k + g n (k + 1) + g n (k - 1)) := by
      dsimp only [d, g]; simp only [hstep, Nat.cast_add]; ring
    have hg_step (r : ℕ) (k : ZMod 4) : g (r + 4) k = g r k + 4 := by
      dsimp only [g]
      rw [show r + 4 + 2 = (r + 2) + 4 by omega, show r + 4 + 4 = (r + 4) + 4 by omega,
        card_filter_neg_zmod4_range_add_four, card_filter_neg_zmod4_range_add_four,
        show r + 2 + 4 = (r + 1) + 5 by omega, show r + 4 + 4 = (r + 3) + 5 by omega,
        card_filter_zmod4_Ico_add_four (r + 1), card_filter_zmod4_Ico_add_four (r + 3)]
      push_cast; ring
    have hg_lap_period : ∀ r : ℕ, ∀ k : ZMod 4,
        -2 * g (r + 4) k + g (r + 4) (k + 1) + g (r + 4) (k - 1) =
          -2 * g r k + g r (k + 1) + g r (k - 1) := fun r k ↦ by
      simp only [hg_step]; ring
    have hg_lap_mod : ∀ r : ℕ, ∀ k : ZMod 4,
        -2 * g r k + g r (k + 1) + g r (k - 1) =
          -2 * g (r % 4) k + g (r % 4) (k + 1) + g (r % 4) (k - 1) := by
      intro r k
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        by_cases hr : r < 4
        · rw [Nat.mod_eq_of_lt hr]
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 4 := ⟨r - 4, by omega⟩
          rw [hg_lap_period, ih r' (by omega), Nat.add_mod_right]
    have hg0 : (-2 * g 0 0 + g 0 (0 + 1) + g 0 (0 - 1) = 2) ∧
        (-2 * g 0 1 + g 0 (1 + 1) + g 0 (1 - 1) = -2) ∧
        (-2 * g 0 2 + g 0 (2 + 1) + g 0 (2 - 1) = 2) ∧
        (-2 * g 0 3 + g 0 (3 + 1) + g 0 (3 - 1) = -2) := by decide
    have hg1 : (-2 * g 1 0 + g 1 (0 + 1) + g 1 (0 - 1) = -2) ∧
        (-2 * g 1 1 + g 1 (1 + 1) + g 1 (1 - 1) = 2) ∧
        (-2 * g 1 2 + g 1 (2 + 1) + g 1 (2 - 1) = -2) ∧
        (-2 * g 1 3 + g 1 (3 + 1) + g 1 (3 - 1) = 2) := by decide
    have hg2 : (-2 * g 2 0 + g 2 (0 + 1) + g 2 (0 - 1) = 2) ∧
        (-2 * g 2 1 + g 2 (1 + 1) + g 2 (1 - 1) = -2) ∧
        (-2 * g 2 2 + g 2 (2 + 1) + g 2 (2 - 1) = 2) ∧
        (-2 * g 2 3 + g 2 (3 + 1) + g 2 (3 - 1) = -2) := by decide
    have hg3 : (-2 * g 3 0 + g 3 (0 + 1) + g 3 (0 - 1) = -2) ∧
        (-2 * g 3 1 + g 3 (1 + 1) + g 3 (1 - 1) = 2) ∧
        (-2 * g 3 2 + g 3 (2 + 1) + g 3 (2 - 1) = -2) ∧
        (-2 * g 3 3 + g 3 (3 + 1) + g 3 (3 - 1) = 2) := by decide
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have hm4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
      rcases hm4 with hm4 | hm4
      · refine ⟨by rw [hdg, hg_lap_mod, hm4, hg0.1],
          by rw [hdg, hg_lap_mod, hm4, hg0.2.1]; ring,
          by rw [hdg, hg_lap_mod, hm4, hg0.2.2.1],
          by rw [hdg, hg_lap_mod, hm4, hg0.2.2.2]; ring⟩
      · refine ⟨by rw [hdg, hg_lap_mod, hm4, hg2.1],
          by rw [hdg, hg_lap_mod, hm4, hg2.2.1]; ring,
          by rw [hdg, hg_lap_mod, hm4, hg2.2.2.1],
          by rw [hdg, hg_lap_mod, hm4, hg2.2.2.2]; ring⟩
    · have hm4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases hm4 with hm4 | hm4
      · refine ⟨by rw [hdg, hg_lap_mod, hm4, hg1.1]; ring,
          by rw [hdg, hg_lap_mod, hm4, hg1.2.1],
          by rw [hdg, hg_lap_mod, hm4, hg1.2.2.1]; ring,
          by rw [hdg, hg_lap_mod, hm4, hg1.2.2.2]⟩
      · refine ⟨by rw [hdg, hg_lap_mod, hm4, hg3.1]; ring,
          by rw [hdg, hg_lap_mod, hm4, hg3.2.1],
          by rw [hdg, hg_lap_mod, hm4, hg3.2.2.1]; ring,
          by rw [hdg, hg_lap_mod, hm4, hg3.2.2.2]⟩
  have hbcy0 : (YoungDiagram.staircase 0).bcyCells = ∅ := by
    ext ⟨i, j⟩; simp
  have hbcy1 : (YoungDiagram.staircase 1).bcyCells = {(0, 0)} := by
    ext ⟨i, j⟩; simp only [mem_bcyCells_staircase, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hbcy2 : (YoungDiagram.staircase 2).bcyCells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [mem_bcyCells_staircase, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hbcy3 : (YoungDiagram.staircase 3).bcyCells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by
    ext ⟨i, j⟩
    simp only [mem_bcyCells_staircase, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm4 : m < 4
    · interval_cases m <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        first | omega | (simp only [znDiagColorCount_def, hbcy0, hbcy1, hbcy2, hbcy3]; decide)
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih n (by omega)
      obtain ⟨hs0, hs1⟩ := hlap_step n
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨a0, a1, a2, a3⟩ := ih0 (by omega)
        obtain ⟨b0, b1, b2, b3⟩ := hs0 (by omega)
        dsimp only at a0 a1 a2 a3 b0 b1 b2 b3 ⊢
        rw [show (n + 4) / 2 = n / 2 + 2 by omega]; push_cast; omega
      · obtain ⟨a0, a1, a2, a3⟩ := ih1 (by omega)
        obtain ⟨b0, b1, b2, b3⟩ := hs1 (by omega)
        dsimp only at a0 a1 a2 a3 b0 b1 b2 b3 ⊢
        rw [show (n + 4 + 1) / 2 = (n + 1) / 2 + 2 by omega]; push_cast; omega
      · obtain ⟨a0, a1, a2, a3⟩ := ih2 (by omega)
        obtain ⟨b0, b1, b2, b3⟩ := hs0 (by omega)
        dsimp only at a0 a1 a2 a3 b0 b1 b2 b3 ⊢
        rw [show (n + 4) / 2 = n / 2 + 2 by omega]; push_cast; omega
      · obtain ⟨a0, a1, a2, a3⟩ := ih3 (by omega)
        obtain ⟨b0, b1, b2, b3⟩ := hs1 (by omega)
        dsimp only at a0 a1 a2 a3 b0 b1 b2 b3 ⊢
        rw [show (n + 4 + 1) / 2 = (n + 1) / 2 + 2 by omega]; push_cast; omega

private lemma rename_z4ToZ2Z2_z4ZeroLegFormula_shift (k : ZMod 4) :
    let f := renameFormalSeriesFieldEquiv z4ToZ2Z2Equiv
    f (znShiftEquiv 4 k (znZeroLegFormula 4)) =
      if k = 0 then z4ZeroLegFormula q0 qb qc qa
      else if k = 1 then z4ZeroLegFormula qb qc qa q0
      else if k = 2 then z4ZeroLegFormula qc qa q0 qb
      else z4ZeroLegFormula qa q0 qb qc := by
  intro f
  rw [znZeroLegFormula_four_eq_z4ZeroLegFormula]
  let eComp : ZMod 4 ≃ Z2Z2 := (Equiv.addLeft k).trans z4ToZ2Z2Equiv
  let g := renameFormalSeriesFieldEquiv eComp
  have hcomp : ∀ x, f (znShiftEquiv 4 k x) = g x := by
    have hhom : f.toRingHom.comp (znShiftEquiv 4 k).toRingHom = g.toRingHom :=
      IsLocalization.ringHom_ext (nonZeroDivisors (MvPowerSeries (ZMod 4) ℚ)) <|
        RingHom.ext fun p ↦ by
          simp only [f, g, eComp, znShiftEquiv_def, RingEquiv.toRingHom_eq_coe, RingHom.comp_apply,
            RingHom.coe_coe, renameFormalSeriesFieldEquiv_algebraMap]
          congr 1; exact MvPowerSeries.rename_rename (Equiv.addLeft k) z4ToZ2Z2Equiv p
    exact fun x ↦ RingHom.congr_fun hhom x
  have hg_mac : IsMacMahonHom g.toRingHom := isMacMahonHom_renameFormalSeriesFieldEquiv eComp
  rw [hcomp]
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hq0 : znQ 4 0 * znQ 4 1 * znQ 4 2 * znQ 4 3 = znTotalQ 4 := by
    rw [znTotalQ_def, huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]; ring
  have hpair (e0 e1 e2 e3 : ℤ) :
      IsFormalQPair (znQ 4 0 ^ e0 * znQ 4 1 ^ e1 * znQ 4 2 ^ e2 * znQ 4 3 ^ e3)
        (znTotalQ 4) := by
    let ev : ZMod 4 → ℤ :=
      fun i ↦ if i = 0 then e0 else if i = 1 then e1 else if i = 2 then e2 else e3
    have heq1 : znQ 4 0 ^ e0 * znQ 4 1 ^ e1 * znQ 4 2 ^ e2 * znQ 4 3 ^ e3 =
        ∏ i : ZMod 4, qVar i ^ ev i := by
      rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      simp only [znQ_def, ev, ite_true, show (1 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide, ite_false]; ring
    have heq2 : znTotalQ 4 = ∏ i : ZMod 4, qVar i := by
      rw [znTotalQ_def]; simp only [znQ_def]
    rw [heq1, heq2]; exact isFormalQPair_qVar_zpow_prod ev
  have htot_f : f (znTotalQ 4) = qProd := by
    rw [← hq0, qProd_def]
    simp [f, znQ_def, map_mul, ← q0_def, ← qa_def, ← qb_def, ← qc_def]; ring
  have hnp (e0 e1 e2 e3 : ℤ) (h : ¬ (e0 = e1 ∧ e1 = e2 ∧ e2 = e3)) :
      NonPole (znQ 4 0 ^ e0 * znQ 4 1 ^ e1 * znQ 4 2 ^ e2 * znQ 4 3 ^ e3) (znTotalQ 4) := by
    intro m _ h1
    have h1' := congrArg f h1
    simp only [f, map_mul, map_pow, map_zpow₀, map_one, htot_f, znQ_def,
      renameFormalSeriesFieldEquiv_qVar, z4ToZ2Z2Equiv_zero, z4ToZ2Z2Equiv_one,
      z4ToZ2Z2Equiv_two, z4ToZ2Z2Equiv_three, ← q0_def, ← qa_def, ← qb_def, ← qc_def] at h1'
    have h1'' : qa ^ e3 * qb ^ e1 * qc ^ e2 * q0 ^ e0 * qProd ^ (m : ℤ) = 1 := by
      rw [zpow_natCast]; linear_combination h1'
    exact z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq (by omega) (m : ℤ) h1''
  have hnp1 : NonPole (1 : FormalSeriesField (ZMod 4)) (znTotalQ 4) := by
    intro m hm h1
    have h1' := congrArg f h1
    simp only [map_pow, map_one, one_mul, htot_f] at h1'
    exact qProd_zpow_ne_one (n := (m : ℤ)) (by exact_mod_cast (by omega : m ≠ 0))
      (by simpa [zpow_natCast] using h1')
  have hmt (e0 e1 e2 e3 : ℤ) (x : FormalSeriesField (ZMod 4))
      (hx : x = znQ 4 0 ^ e0 * znQ 4 1 ^ e1 * znQ 4 2 ^ e2 * znQ 4 3 ^ e3)
      (h : ¬ (e0 = e1 ∧ e1 = e2 ∧ e2 = e3)) :
      g (macMahonTilde x (znTotalQ 4)) = macMahonTilde (g x) (g (znTotalQ 4)) := by
    subst hx
    have hinv : (znQ 4 0 ^ e0 * znQ 4 1 ^ e1 * znQ 4 2 ^ e2 * znQ 4 3 ^ e3)⁻¹ =
        znQ 4 0 ^ (-e0) * znQ 4 1 ^ (-e1) * znQ 4 2 ^ (-e2) * znQ 4 3 ^ (-e3) := by
      simp only [mul_inv_rev, zpow_neg]; ring
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using
      hg_mac.map_macMahonTilde (hpair e0 e1 e2 e3) (hinv ▸ hpair (-e0) (-e1) (-e2) (-e3))
        (hnp e0 e1 e2 e3 h) (hinv ▸ hnp (-e0) (-e1) (-e2) (-e3) (by omega))
  have hm1 : g (macMahon 1 (znTotalQ 4)) = macMahon 1 (g (znTotalQ 4)) := by
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_one] using
      hg_mac.map_macMahon (by simpa using hpair 0 0 0 0) hnp1
  have hg_q (r : ZMod 4) : g (znQ 4 r) = qVar (z4ToZ2Z2Equiv (k + r)) := by
    simp [g, eComp, znQ_def]
  simp only [z4ZeroLegFormula_def, hq0, map_mul, map_pow]
  rw [hm1, hmt 0 1 0 0 (znQ 4 1) (by simp) (by omega),
    hmt 0 0 1 0 (znQ 4 2) (by simp) (by omega),
    hmt 0 0 0 1 (znQ 4 3) (by simp) (by omega),
    hmt 0 1 1 0 (znQ 4 1 * znQ 4 2) (by simp) (by omega),
    hmt 0 0 1 1 (znQ 4 2 * znQ 4 3) (by simp) (by omega),
    hmt 0 1 1 1 (znQ 4 1 * znQ 4 2 * znQ 4 3) (by simp) (by omega), ← hq0]
  simp only [map_mul, hg_q]
  have hk_cases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases hk_cases k with rfl | rfl | rfl | rfl
  · simp only [zero_add, z4ToZ2Z2Equiv_zero, z4ToZ2Z2Equiv_one, z4ToZ2Z2Equiv_two,
      z4ToZ2Z2Equiv_three, ← q0_def, ← qa_def, ← qb_def, ← qc_def, ite_true]
  · rw [show (1 : ZMod 4) + 0 = 1 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
      show (1 : ZMod 4) + 2 = 3 by decide, show (1 : ZMod 4) + 3 = 0 by decide]
    simp only [z4ToZ2Z2Equiv_zero, z4ToZ2Z2Equiv_one, z4ToZ2Z2Equiv_two, z4ToZ2Z2Equiv_three,
      ← q0_def, ← qa_def, ← qb_def, ← qc_def, show (1 : ZMod 4) ≠ 0 by decide, ite_true, ite_false]
  · rw [show (2 : ZMod 4) + 0 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
      show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide]
    simp only [z4ToZ2Z2Equiv_zero, z4ToZ2Z2Equiv_one, z4ToZ2Z2Equiv_two, z4ToZ2Z2Equiv_three,
      ← q0_def, ← qa_def, ← qb_def, ← qc_def, show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide, ite_true, ite_false]
  · rw [show (3 : ZMod 4) + 0 = 3 by decide, show (3 : ZMod 4) + 1 = 0 by decide,
      show (3 : ZMod 4) + 2 = 1 by decide, show (3 : ZMod 4) + 3 = 2 by decide]
    simp only [z4ToZ2Z2Equiv_zero, z4ToZ2Z2Equiv_one, z4ToZ2Z2Equiv_two, z4ToZ2Z2Equiv_three,
      ← q0_def, ← qa_def, ← qb_def, ← qc_def, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, ite_false]

/-- Nonvanishing of the four cyclic shifts of `z4ZeroLegFormula` in `FormalSeriesField Z2Z2`. -/
lemma z4ZeroLegFormula_z2z2_ne_zero :
    z4ZeroLegFormula q0 qb qc qa ≠ 0 ∧ z4ZeroLegFormula qb qc qa q0 ≠ 0 ∧
      z4ZeroLegFormula qc qa q0 qb ≠ 0 ∧ z4ZeroLegFormula qa q0 qb qc ≠ 0 := by
  have h1 : macMahon 1 qProd ≠ 0 :=
    macMahon_ne_zero (by simpa using isFormalQPair_z2z2_monomial 0 0 0 0) (fun k hk ↦ by
      rw [one_mul, ← zpow_natCast]; exact qProd_zpow_ne_one (by exact_mod_cast (by omega : k ≠ 0)))
  have ht (e1 e2 e3 e4 : ℤ) (x : FormalSeriesField Z2Z2)
      (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) : macMahonTilde x qProd ≠ 0 := by
    subst hx
    have hinv : (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
        qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
      simp only [mul_inv_rev, zpow_neg]; ring
    exact macMahonTilde_ne_zero (isFormalQPair_z2z2_monomial e1 e2 e3 e4)
      (hinv ▸ isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4))
      (fun k _ ↦ by
        simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h (k : ℤ))
      (fun k _ ↦ by
        rw [hinv]; simpa [zpow_natCast] using
          @z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq (-e1) (-e2) (-e3) (-e4)
            (by omega) (k : ℤ))
  have hq0 : q0 * qb * qc * qa = qProd := by rw [qProd_def]; ring
  have hq1 : qb * qc * qa * q0 = qProd := by rw [qProd_def]; ring
  have hq2 : qc * qa * q0 * qb = qProd := by rw [qProd_def]; ring
  have hq3 : qa * q0 * qb * qc = qProd := by rw [qProd_def]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [z4ZeroLegFormula_def, hq0, hq1, hq2, hq3]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 4 h1) (ht 0 1 0 0 qb (by simp) (by omega)))
      (ht 0 0 1 0 qc (by simp) (by omega)))
      (ht 1 0 0 0 qa (by simp) (by omega)))
      (ht 0 1 1 0 (qb * qc) (by simp) (by omega)))
      (ht 1 0 1 0 (qc * qa) (by simp [mul_comm]) (by omega)))
      (ht 1 1 1 0 (qb * qc * qa) (by simp; ring) (by omega))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 4 h1) (ht 0 0 1 0 qc (by simp) (by omega)))
      (ht 1 0 0 0 qa (by simp) (by omega)))
      (ht 0 0 0 1 q0 (by simp) (by omega)))
      (ht 1 0 1 0 (qc * qa) (by simp [mul_comm]) (by omega)))
      (ht 1 0 0 1 (qa * q0) (by simp) (by omega)))
      (ht 1 0 1 1 (qc * qa * q0) (by simp only [zpow_one, zpow_zero, mul_one]; ring)
        (by omega))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 4 h1) (ht 1 0 0 0 qa (by simp) (by omega)))
      (ht 0 0 0 1 q0 (by simp) (by omega)))
      (ht 0 1 0 0 qb (by simp) (by omega)))
      (ht 1 0 0 1 (qa * q0) (by simp) (by omega)))
      (ht 0 1 0 1 (q0 * qb) (by simp [mul_comm]) (by omega)))
      (ht 1 1 0 1 (qa * q0 * qb) (by simp; ring) (by omega))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 4 h1) (ht 0 0 0 1 q0 (by simp) (by omega)))
      (ht 0 1 0 0 qb (by simp) (by omega)))
      (ht 0 0 1 0 qc (by simp) (by omega)))
      (ht 0 1 0 1 (q0 * qb) (by simp [mul_comm]) (by omega)))
      (ht 0 1 1 0 (qb * qc) (by simp) (by omega)))
      (ht 0 1 1 1 (q0 * qb * qc) (by simp; ring) (by omega))

private lemma rename_z4ToZ2Z2_znFactorO_staircase (m : ℕ) :
    let f := renameFormalSeriesFieldEquiv z4ToZ2Z2Equiv
    let V0 := z4ZeroLegFormula q0 qb qc qa
    let V1 := z4ZeroLegFormula qb qc qa q0
    let V2 := z4ZeroLegFormula qc qa q0 qb
    let V3 := z4ZeroLegFormula qa q0 qb qc
    let R := (V0 * V2) / (V1 * V3)
    (m % 4 = 0 → f (znFactorO 4 (YoungDiagram.staircase m)) = R ^ ((m / 2 : ℕ) : ℤ)) ∧
    (m % 4 = 1 → f (znFactorO 4 (YoungDiagram.staircase m)) =
      R⁻¹ ^ (((m + 1) / 2 : ℕ) : ℤ) * (V2 / V0)) ∧
    (m % 4 = 2 → f (znFactorO 4 (YoungDiagram.staircase m)) =
      R ^ ((m / 2 : ℕ) : ℤ) * (V2 / V0)) ∧
    (m % 4 = 3 → f (znFactorO 4 (YoungDiagram.staircase m)) =
      R⁻¹ ^ (((m + 1) / 2 : ℕ) : ℤ)) := by
  intro f V0 V1 V2 V3 R
  obtain ⟨hV0, hV1, hV2, hV3⟩ := z4ZeroLegFormula_z2z2_ne_zero
  obtain ⟨he0, he1, he2, he3⟩ := znFactorO_four_staircase_exponents m
  have hnorm :
      ((0 : ZMod 4) + 1 = 1) ∧ ((0 : ZMod 4) - 1 = 3) ∧
      ((1 : ZMod 4) + 1 = 2) ∧ ((1 : ZMod 4) - 1 = 0) ∧
      ((2 : ZMod 4) + 1 = 3) ∧ ((2 : ZMod 4) - 1 = 1) ∧
      ((3 : ZMod 4) + 1 = 0) ∧ ((3 : ZMod 4) - 1 = 2) := by decide
  have hexp : f (znFactorO 4 (YoungDiagram.staircase m)) =
      V0 ^ (-2 * (znDiagColorCount 4 (YoungDiagram.staircase m) 0 : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase m) 1 : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase m) 3 : ℤ)) *
        V1 ^ (-2 * (znDiagColorCount 4 (YoungDiagram.staircase m) 1 : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase m) 2 : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase m) 0 : ℤ)) *
        V2 ^ (-2 * (znDiagColorCount 4 (YoungDiagram.staircase m) 2 : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase m) 3 : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase m) 1 : ℤ)) *
        V3 ^ (-2 * (znDiagColorCount 4 (YoungDiagram.staircase m) 3 : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase m) 0 : ℤ) +
          (znDiagColorCount 4 (YoungDiagram.staircase m) 2 : ℤ)) := by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have h0 := rename_z4ToZ2Z2_z4ZeroLegFormula_shift 0
    have h1 := rename_z4ToZ2Z2_z4ZeroLegFormula_shift 1
    have h2 := rename_z4ToZ2Z2_z4ZeroLegFormula_shift 2
    have h3 := rename_z4ToZ2Z2_z4ZeroLegFormula_shift 3
    simp only [ite_true, show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, ite_false]
      at h0 h1 h2 h3
    rw [znFactorO_def, map_prod, huniv, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [map_zpow₀, hnorm]
    dsimp only [f]
    rw [h0, h1, h2, h3]; ring
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨a0, a1, a2, a3⟩ := he0 hm
    dsimp only at a0 a1 a2 a3; simp only [hnorm] at a0 a1 a2 a3
    rw [hexp, a0, a1, a2, a3]; dsimp only [R]
    rw [div_zpow, mul_zpow, mul_zpow, zpow_neg, zpow_neg]; field_simp
  · obtain ⟨a0, a1, a2, a3⟩ := he1 hm
    dsimp only at a0 a1 a2 a3; simp only [hnorm] at a0 a1 a2 a3
    rw [hexp, a0, a1, a2, a3]; dsimp only [R]
    rw [inv_div, div_zpow, mul_zpow, mul_zpow, zpow_sub₀ hV0, zpow_add₀ hV2, zpow_neg, zpow_neg,
      zpow_one]; dsimp only [V0, V1, V2, V3] at *; field_simp [hV0, hV1, hV2, hV3]
  · obtain ⟨a0, a1, a2, a3⟩ := he2 hm
    dsimp only at a0 a1 a2 a3; simp only [hnorm] at a0 a1 a2 a3
    rw [hexp, a0, a1, a2, a3]; dsimp only [R]
    rw [div_zpow, mul_zpow, mul_zpow, zpow_sub₀ hV0, zpow_add₀ hV2, zpow_neg, zpow_one]
    dsimp only [V0, V1, V2, V3] at *
    field_simp [hV0, hV1, hV2, hV3]
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hV3)]
  · obtain ⟨a0, a1, a2, a3⟩ := he3 hm
    dsimp only at a0 a1 a2 a3; simp only [hnorm] at a0 a1 a2 a3
    rw [hexp, a0, a1, a2, a3]; dsimp only [R]
    rw [inv_div, div_zpow, mul_zpow, mul_zpow, zpow_neg, zpow_neg]; field_simp

private lemma znBoldQ_four_add_four (t : ℤ) :
    znBoldQ 4 (t + 4) = znTotalQ 4 * znBoldQ 4 t := by
  have h := znBoldQ_div_znBoldQ_of_le 4 (a := t) (b := t + 4) (by omega)
  have hne := znBoldQ_ne_zero 4 t
  have hprod : ∏ s ∈ Finset.Icc (t + 1) (t + 4), znQ 4 (s : ZMod 4) = znTotalQ 4 := by
    have hIcc : Finset.Icc (t + 1) (t + 4) = {t + 1, t + 2, t + 3, t + 4} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp), Finset.prod_singleton, znTotalQ_def, huniv,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    have hmod : (t : ZMod 4) = 0 ∨ (t : ZMod 4) = 1 ∨ (t : ZMod 4) = 2 ∨ (t : ZMod 4) = 3 := by
      generalize (t : ZMod 4) = x; revert x; decide
    push_cast
    rcases hmod with ht | ht | ht | ht <;> rw [ht]
    · rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide,
        show (0 : ZMod 4) + 3 = 3 by decide, show (0 : ZMod 4) + 4 = 0 by decide]; ring
    · rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
        show (1 : ZMod 4) + 3 = 0 by decide, show (1 : ZMod 4) + 4 = 1 by decide]; ring
    · rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
        show (2 : ZMod 4) + 3 = 1 by decide, show (2 : ZMod 4) + 4 = 2 by decide]; ring
    · rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
        show (3 : ZMod 4) + 3 = 2 by decide, show (3 : ZMod 4) + 4 = 3 by decide]
  rw [hprod] at h; exact (div_eq_iff hne).mp h

private lemma znBoldQ_four_div_even (a : ℤ) (t : ℕ) :
    znBoldQ 4 (a + 4 * (t : ℤ)) / znBoldQ 4 (a - 1) = znQ 4 (a : ZMod 4) * znTotalQ 4 ^ t := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one]
    have h := znBoldQ_eq_mul_sub_one 4 a
    rw [h, mul_div_cancel_right₀ _ (znBoldQ_ne_zero 4 (a - 1))]
  | succ t ih =>
    rw [show a + 4 * ((t + 1 : ℕ) : ℤ) = (a + 4 * (t : ℤ)) + 4 by push_cast; ring,
      znBoldQ_four_add_four, mul_div_assoc, ih, pow_succ]; ring

private lemma znBoldQ_four_div_odd (a : ℤ) (t : ℕ) :
    znBoldQ 4 (a + 4 * (t : ℤ) + 2) / znBoldQ 4 (a - 1) =
      (znTotalQ 4 * (znQ 4 ((a + 3 : ℤ) : ZMod 4))⁻¹) * znTotalQ 4 ^ t := by
  have h3 : znBoldQ 4 (a + 4 * (t : ℤ) - 1) / znBoldQ 4 (a - 1) = znTotalQ 4 ^ t := by
    induction t with
    | zero => simp [div_self (znBoldQ_ne_zero 4 (a - 1))]
    | succ t ih =>
      rw [show a + 4 * ((t + 1 : ℕ) : ℤ) - 1 = (a + 4 * (t : ℤ) - 1) + 4 by push_cast; ring,
        znBoldQ_four_add_four, mul_div_assoc, ih, pow_succ]; ring
  have h1 := znBoldQ_eq_mul_sub_one 4 (a + 4 * (t : ℤ) + 3)
  have h2 := znBoldQ_four_add_four (a + 4 * (t : ℤ) - 1)
  rw [show a + 4 * (t : ℤ) + 3 - 1 = a + 4 * (t : ℤ) + 2 by ring,
    show ((a + 4 * (t : ℤ) + 3 : ℤ) : ZMod 4) = ((a + 3 : ℤ) : ZMod 4) by
      push_cast; simp [show (4 : ZMod 4) = 0 from rfl]] at h1
  rw [show (a + 4 * (t : ℤ) - 1) + 4 = a + 4 * (t : ℤ) + 3 by ring] at h2
  have hq_ne : znQ 4 ((a + 3 : ℤ) : ZMod 4) ≠ 0 := znQ_ne_zero 4 _
  have hden_ne : znBoldQ 4 (a - 1) ≠ 0 := znBoldQ_ne_zero 4 _
  have hmid : znBoldQ 4 (a + 4 * (t : ℤ) + 2) =
      (znQ 4 ((a + 3 : ℤ) : ZMod 4))⁻¹ * (znTotalQ 4 * znBoldQ 4 (a + 4 * (t : ℤ) - 1)) := by
    rw [← h2, h1, inv_mul_cancel_left₀ hq_ne]
  rw [hmid, mul_div_assoc, mul_div_assoc, h3]; ring

private lemma znFactorH_four_staircase_add_two (m : ℕ) :
    znFactorH 4 (YoungDiagram.staircase (m + 2)) =
      znFactorH 4 (YoungDiagram.staircase m) *
        (∏ t ∈ Finset.range ((m + 3) / 2),
          (1 - znQ 4 (-(m : ℤ) - 1 : ZMod 4) * znTotalQ 4 ^ t)⁻¹) *
        (∏ t ∈ Finset.range ((m + 2) / 2),
          (1 - (znTotalQ 4 * (znQ 4 (-(m : ℤ) + 2 : ZMod 4))⁻¹) * znTotalQ 4 ^ t)⁻¹) *
        (∏ t ∈ Finset.range (m / 2 + 1),
          (1 - znQ 4 ((m + 1 : ℤ) : ZMod 4) * znTotalQ 4 ^ t)⁻¹) *
        (∏ t ∈ Finset.range ((m + 1) / 2),
          (1 - (znTotalQ 4 * (znQ 4 ((m + 2 : ℤ) : ZMod 4))⁻¹) * znTotalQ 4 ^ t)⁻¹) := by
  have hhook (n : ℕ) {p : ℕ × ℕ} (hp : p ∈ (YoungDiagram.staircase n).bcyCells) :
      (∏ k : ZMod 4, znQ 4 k ^ znHookColorCount 4 (YoungDiagram.staircase n) p k) =
        znBoldQ 4 ((n : ℤ) - 1 - 2 * (p.2 : ℤ)) / znBoldQ 4 (2 * (p.1 : ℤ) - (n : ℤ)) := by
    rw [znHookProduct_eq_znBoldQ_div 4 hp]
    have hp' := mem_bcyCells_staircase.mp hp
    have hrow : (YoungDiagram.staircase n).rowLen p.2 = n - p.2 := by
      rw [YoungDiagram.rowLen_staircase]
    have hcol : (YoungDiagram.staircase n).colLen p.1 = n - p.1 := by
      rw [← YoungDiagram.rowLen_transpose, YoungDiagram.staircase_transpose,
        YoungDiagram.rowLen_staircase]
    rw [hrow, hcol]; congr 2 <;> omega
  obtain ⟨hd1, hd2⟩ := bcyCells_staircase_add_two_disjoint m
  rw [znFactorH_def, znFactorH_def, bcyCells_staircase_add_two,
    Finset.prod_union hd1, Finset.prod_union hd2]
  have hinner : ∏ p ∈ (YoungDiagram.staircase m).bcyCells.image (fun p ↦ (p.1 + 1, p.2 + 1)),
      (1 - ∏ k : ZMod 4, znQ 4 k ^ znHookColorCount 4 (YoungDiagram.staircase (m + 2)) p k)⁻¹ =
      ∏ p ∈ (YoungDiagram.staircase m).bcyCells,
        (1 - ∏ k : ZMod 4, znQ 4 k ^ znHookColorCount 4 (YoungDiagram.staircase m) p k)⁻¹ := by
    rw [Finset.prod_image (fun a _ b _ h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      exact Prod.ext h.1 h.2)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (p.1 + 1, p.2 + 1) ∈ (YoungDiagram.staircase (m + 2)).bcyCells := by
      rw [mem_bcyCells_staircase] at hp ⊢; dsimp only; omega
    rw [hhook (m + 2) hp2, hhook m hp]
    congr 3
    · congr 1; dsimp only; push_cast; ring
    · congr 1; dsimp only; push_cast; ring
  -- Helper splitting `∏ u ∈ range N, F u` into even `u = 2t` and odd `u = 2t + 1`
  have hsplit_eo : ∀ (N : ℕ) (F : ℕ → FormalSeriesField (ZMod 4)),
      ∏ u ∈ Finset.range N, F u =
        (∏ t ∈ Finset.range ((N + 1) / 2), F (2 * t)) *
          (∏ t ∈ Finset.range (N / 2), F (2 * t + 1)) := by
    intro N F
    have hu : Finset.range N =
        (Finset.range ((N + 1) / 2)).image (2 * ·) ∪
          (Finset.range (N / 2)).image (fun t ↦ 2 * t + 1) := by
      ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hu
        by_cases hpar : u % 2 = 0
        · exact Or.inl ⟨u / 2, by omega, by omega⟩
        · exact Or.inr ⟨u / 2, by omega, by omega⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range ((N + 1) / 2)).image (2 * ·))
        ((Finset.range (N / 2)).image (fun t ↦ 2 * t + 1)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨b, _, heq⟩; omega
    rw [hu, Finset.prod_union hdisj,
      Finset.prod_image (fun a _ b _ h ↦ by omega),
      Finset.prod_image (fun a _ b _ h ↦ by omega)]
  have hrow_prod : ∏ p ∈ (Finset.range (m + 2)).image (fun j ↦ (0, j)),
      (1 - ∏ k : ZMod 4, znQ 4 k ^ znHookColorCount 4 (YoungDiagram.staircase (m + 2)) p k)⁻¹ =
      (∏ t ∈ Finset.range ((m + 3) / 2),
        (1 - znQ 4 (-(m : ℤ) - 1 : ZMod 4) * znTotalQ 4 ^ t)⁻¹) *
      (∏ t ∈ Finset.range ((m + 2) / 2),
        (1 - (znTotalQ 4 * (znQ 4 (-(m : ℤ) + 2 : ZMod 4))⁻¹) * znTotalQ 4 ^ t)⁻¹) := by
    rw [Finset.prod_image (fun a _ b _ h ↦ by simpa using h)]
    have hrev : ∏ j ∈ Finset.range (m + 2),
        (1 - ∏ k : ZMod 4, znQ 4 k ^ znHookColorCount 4 (YoungDiagram.staircase (m + 2)) (0, j) k)⁻¹
        = ∏ u ∈ Finset.range (m + 2),
          (1 - znBoldQ 4 (-(m : ℤ) - 1 + 2 * (u : ℤ)) / znBoldQ 4 (-(m : ℤ) - 1 - 1))⁻¹ := by
      refine Finset.prod_bij (fun j _ ↦ m + 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun a ha b hb h ↦ by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun u hu ↦ ⟨m + 1 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega),
          by have := Finset.mem_range.mp hu; omega⟩)
        (fun j hj ↦ ?_)
      have hj' := Finset.mem_range.mp hj
      rw [hhook (m + 2) (mem_bcyCells_staircase.mpr (by dsimp only; omega))]
      have ha : ((m + 2 : ℕ) : ℤ) - 1 - 2 * (j : ℤ) = -(m : ℤ) - 1 + 2 * ((m + 1 - j : ℕ) : ℤ) := by
        have hle : j ≤ m + 1 := by omega
        rw [Nat.cast_sub hle]; push_cast; ring
      have hb : 2 * ((0 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) = -(m : ℤ) - 1 - 1 := by push_cast; ring
      rw [ha, hb]
    rw [hrev, hsplit_eo (m + 2)]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [show -(m : ℤ) - 1 + 2 * ((2 * t : ℕ) : ℤ) = (-(m : ℤ) - 1) + 4 * (t : ℤ) by
          push_cast; ring,
        znBoldQ_four_div_even (-(m : ℤ) - 1) t]; push_cast; rfl
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [show -(m : ℤ) - 1 + 2 * ((2 * t + 1 : ℕ) : ℤ) = (-(m : ℤ) - 1) + 4 * (t : ℤ) + 2 by
          push_cast; ring,
        znBoldQ_four_div_odd (-(m : ℤ) - 1) t,
        show ((-(m : ℤ) - 1 + 3 : ℤ) : ZMod 4) = (-(m : ℤ) + 2 : ZMod 4) by push_cast; ring]
  have hcol_prod : ∏ p ∈ (Finset.Ico 1 (m + 2)).image (fun i ↦ (i, 0)),
      (1 - ∏ k : ZMod 4, znQ 4 k ^ znHookColorCount 4 (YoungDiagram.staircase (m + 2)) p k)⁻¹ =
      (∏ t ∈ Finset.range (m / 2 + 1),
        (1 - znQ 4 ((m + 1 : ℤ) : ZMod 4) * znTotalQ 4 ^ t)⁻¹) *
      (∏ t ∈ Finset.range ((m + 1) / 2),
        (1 - (znTotalQ 4 * (znQ 4 ((m + 2 : ℤ) : ZMod 4))⁻¹) * znTotalQ 4 ^ t)⁻¹) := by
    rw [Finset.prod_image (fun a _ b _ h ↦ by simpa using h)]
    have hrev : ∏ i ∈ Finset.Ico 1 (m + 2),
        (1 - ∏ k : ZMod 4, znQ 4 k ^ znHookColorCount 4 (YoungDiagram.staircase (m + 2)) (i, 0) k)⁻¹
        = ∏ u ∈ Finset.range (m + 1),
          (1 - znBoldQ 4 ((m : ℤ) + 1) / znBoldQ 4 ((m : ℤ) - 2 * (u : ℤ)))⁻¹ := by
      refine Finset.prod_bij (fun i _ ↦ m + 1 - i)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
        (fun a ha b hb h ↦ by
          have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
        (fun u hu ↦ ⟨m + 1 - u, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hu; omega),
          by have := Finset.mem_range.mp hu; omega⟩)
        (fun i hi ↦ ?_)
      have hi' := Finset.mem_Ico.mp hi
      rw [hhook (m + 2) (mem_bcyCells_staircase.mpr (by dsimp only; omega))]
      have ha : ((m + 2 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hb : 2 * (i : ℤ) - ((m + 2 : ℕ) : ℤ) = (m : ℤ) - 2 * ((m + 1 - i : ℕ) : ℤ) := by
        have hle : i ≤ m + 1 := by omega
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [ha, hb]
    rw [hrev, hsplit_eo (m + 1), show (m + 1 + 1) / 2 = m / 2 + 1 by omega]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have ha : (m : ℤ) + 1 = ((m : ℤ) + 1 - 4 * (t : ℤ)) + 4 * (t : ℤ) := by ring
      have hb : (m : ℤ) - 2 * ((2 * t : ℕ) : ℤ) = ((m : ℤ) + 1 - 4 * (t : ℤ)) - 1 := by
        push_cast; ring
      rw [ha, hb, znBoldQ_four_div_even ((m : ℤ) + 1 - 4 * (t : ℤ)) t]
      congr 3; push_cast; simp [show (4 : ZMod 4) = 0 from rfl]
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have ha : (m : ℤ) + 1 = ((m : ℤ) - 1 - 4 * (t : ℤ)) + 4 * (t : ℤ) + 2 := by ring
      have hb : (m : ℤ) - 2 * ((2 * t + 1 : ℕ) : ℤ) = ((m : ℤ) - 1 - 4 * (t : ℤ)) - 1 := by
        push_cast; ring
      rw [ha, hb, znBoldQ_four_div_odd ((m : ℤ) - 1 - 4 * (t : ℤ)) t]
      congr 6; push_cast; simp [show (4 : ZMod 4) = 0 from rfl]; ring
  rw [hinner, hrow_prod, hcol_prod]; ring

private lemma rename_z4ToZ2Z2_znFactorH_staircase (m : ℕ) :
    let f := renameFormalSeriesFieldEquiv z4ToZ2Z2Equiv
    (m % 4 = 0 → f (znFactorH 4 (YoungDiagram.staircase m)) =
      macMahonAux2 qa qProd ((m / 2 : ℕ) : ℤ) * macMahonAux2 qb qProd ((m / 2 : ℕ) : ℤ) *
        macMahonAux2 (qa * qb * qc) qProd ((m / 2 : ℕ) : ℤ) *
        macMahonAux2 (qProd * qc⁻¹) qProd (((m / 2 : ℕ) : ℤ) - 1)) ∧
    (m % 4 = 1 → f (znFactorH 4 (YoungDiagram.staircase m)) =
      macMahonAux2 q0 qProd (((m + 1) / 2 : ℕ) : ℤ) *
        macMahonAux2 (qProd * qa⁻¹) qProd (((m - 1) / 2 : ℕ) : ℤ) *
        macMahonAux2 (qProd * qb⁻¹) qProd (((m - 1) / 2 : ℕ) : ℤ) *
        macMahonAux2 qc qProd (((m - 1) / 2 : ℕ) : ℤ)) ∧
    (m % 4 = 2 → f (znFactorH 4 (YoungDiagram.staircase m)) =
      macMahonAux2 qa qProd ((m / 2 : ℕ) : ℤ) * macMahonAux2 qb qProd ((m / 2 : ℕ) : ℤ) *
        macMahonAux2 (qa * qb * qc) qProd (((m / 2 : ℕ) : ℤ) - 1) *
        macMahonAux2 (qProd * qc⁻¹) qProd ((m / 2 : ℕ) : ℤ)) ∧
    (m % 4 = 3 → f (znFactorH 4 (YoungDiagram.staircase m)) =
      macMahonAux2 q0 qProd (((m - 1) / 2 : ℕ) : ℤ) *
        macMahonAux2 (qProd * qa⁻¹) qProd (((m - 1) / 2 : ℕ) : ℤ) *
        macMahonAux2 (qProd * qb⁻¹) qProd (((m - 1) / 2 : ℕ) : ℤ) *
        macMahonAux2 qc qProd (((m + 1) / 2 : ℕ) : ℤ)) := by
  intro f
  have htot : f (znTotalQ 4) = qProd := by
    rw [znTotalQ_def, map_prod]
    have h4 : (∏ x : ZMod 4, f (znQ 4 x)) =
        f (znQ 4 0) * f (znQ 4 1) * f (znQ 4 2) * f (znQ 4 3) := by
      have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]; ring
    rw [h4, qProd_def]
    simp [f, znQ_def, ← q0_def, ← qa_def, ← qb_def, ← qc_def]; ring
  have hq_ne0 : qProd * q0⁻¹ = qa * qb * qc := by
    rw [qProd_def]; field_simp [q0_ne_zero]
  have hmon (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (n : ℕ) :
      macMahonAux2 x qProd ((n + 1 : ℕ) : ℤ) =
        macMahonAux2 x qProd (n : ℤ) * ∏ j ∈ Finset.range (n + 1), (1 - x * qProd ^ j)⁻¹ := by
    subst hx; exact z2z2_macMahonAux2_nat_succ e1 e2 e3 e4 h n
  have hzero (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) : macMahonAux2 x qProd 0 = 1 := by
    subst hx
    exact macMahonAux2_zero (macMahon_ne_zero (isFormalQPair_z2z2_monomial e1 e2 e3 e4)
      (fun k _ ↦ by
        simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h (k : ℤ)))
  have hneg1 (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) : macMahonAux2 x qProd (-1) = 1 := by
    subst hx
    exact macMahonAux2_neg_one (isFormalQPair_z2z2_monomial e1 e2 e3 e4) qProd_ne_zero
      (fun k ↦ by simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h k)
  have hqa_inv : qProd * qa⁻¹ = qa ^ (0 : ℤ) * qb ^ (1 : ℤ) * qc ^ (1 : ℤ) * q0 ^ (1 : ℤ) := by
    rw [qProd_def]; field_simp [qa_ne_zero]
  have hqb_inv : qProd * qb⁻¹ = qa ^ (1 : ℤ) * qb ^ (0 : ℤ) * qc ^ (1 : ℤ) * q0 ^ (1 : ℤ) := by
    rw [qProd_def]; field_simp [qb_ne_zero]
  have hqc_inv : qProd * qc⁻¹ = qa ^ (1 : ℤ) * qb ^ (1 : ℤ) * qc ^ (0 : ℤ) * q0 ^ (1 : ℤ) := by
    rw [qProd_def]; field_simp [qc_ne_zero]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm2 : m < 2
    · interval_cases m
      · refine ⟨fun _ ↦ ?_, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        rw [staircase_zero_eq_bot, znFactorH_bot, map_one]
        simp only [Nat.zero_div, Nat.cast_zero, zero_sub]
        rw [hzero 1 0 0 0 qa (by simp) (by omega), hzero 0 1 0 0 qb (by simp) (by omega),
          hzero 1 1 1 0 (qa * qb * qc) (by simp) (by omega), hneg1 1 1 0 1 (qProd * qc⁻¹) hqc_inv
            (by omega)]; ring
      · refine ⟨fun h ↦ by omega, fun _ ↦ ?_, fun h ↦ by omega, fun h ↦ by omega⟩
        have hcells : (YoungDiagram.staircase 1).bcyCells = {(0, 0)} := by
          ext ⟨i, j⟩; simp only [mem_bcyCells_staircase, Finset.mem_singleton, Prod.mk.injEq]
          omega
        have h1 : znFactorH 4 (YoungDiagram.staircase 1) = (1 - znQ 4 0)⁻¹ := by
          rw [znFactorH_def, hcells, Finset.prod_singleton,
            znHookProduct_eq_znBoldQ_div 4 (by rw [hcells]; simp)]
          have hrow : (YoungDiagram.staircase 1).rowLen 0 = 1 := by
            rw [YoungDiagram.rowLen_staircase]
          have hcol : (YoungDiagram.staircase 1).colLen 0 = 1 := by
            rw [← YoungDiagram.rowLen_transpose, YoungDiagram.staircase_transpose,
              YoungDiagram.rowLen_staircase]
          rw [hrow, hcol]
          rw [show ((1 : ℕ) : ℤ) - ((0, 0).2 : ℕ) - 1 = 0 by norm_num,
            show ((0, 0).1 : ℕ) - ((1 : ℕ) : ℤ) = -1 by norm_num, znBoldQ_zero]
          have hz := znBoldQ_eq_mul_sub_one 4 0
          rw [znBoldQ_zero, zero_sub, Int.cast_zero] at hz
          have hb_ne := znBoldQ_ne_zero 4 (-1)
          have hdiv : (1 : FormalSeriesField (ZMod 4)) / znBoldQ 4 (-1) = znQ 4 0 :=
            (div_eq_iff hb_ne).mpr hz
          rw [hdiv]
        rw [h1, map_inv₀, map_sub, map_one]
        have hf0 : f (znQ 4 0) = q0 := by simp [f, znQ_def, q0_def]
        rw [hf0]
        simp only [show (1 + 1) / 2 = 1 by omega, show (1 - 1) / 2 = 0 by omega, Nat.cast_zero]
        rw [hzero 0 1 1 1 (qProd * qa⁻¹) hqa_inv (by omega),
          hzero 1 0 1 1 (qProd * qb⁻¹) hqb_inv (by omega),
          hzero 0 0 1 0 qc (by simp) (by omega),
          hmon 0 0 0 1 q0 (by simp) (by omega) 0, Nat.cast_zero,
          hzero 0 0 0 1 q0 (by simp) (by omega)]
        simp
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      have hstep := congrArg f (znFactorH_four_staircase_add_two n)
      simp only [map_mul, map_prod, map_inv₀, map_sub, map_one, map_pow, htot] at hstep
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih n (by omega)
      have h4z : (4 : ZMod 4) = 0 := rfl
      refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
      · -- n + 2 ≡ 0 (mod 4), so n ≡ 2 (mod 4)
        obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
        have hprev := ih2 (by omega)
        rw [hprev] at hstep
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast, Int.cast_one, h4z, zero_mul, zero_add] at hstep
        rw [show (-(2 : ZMod 4) - 1 : ZMod 4) = 1 by decide,
          show (-(2 : ZMod 4) + 2 : ZMod 4) = 0 by decide,
          show ((2 : ZMod 4) + 1 : ZMod 4) = 3 by decide,
          show ((2 : ZMod 4) + 2 : ZMod 4) = 0 by decide] at hstep
        simp only [f, znQ_def, renameFormalSeriesFieldEquiv_qVar, z4ToZ2Z2Equiv_zero,
          z4ToZ2Z2Equiv_one, z4ToZ2Z2Equiv_three, ← q0_def, ← qa_def, ← qb_def, hq_ne0] at hstep
        rw [hstep, show (4 * k + 2 + 2) / 2 = 2 * k + 2 by omega,
          show (4 * k + 2) / 2 = 2 * k + 1 by omega,
          show (4 * k + 2 + 3) / 2 = 2 * k + 2 by omega,
          show (4 * k + 2 + 1) / 2 = 2 * k + 1 by omega,
          show (((2 * k + 1 : ℕ) : ℤ) - 1) = (2 * k : ℕ) by omega,
          show (((2 * k + 2 : ℕ) : ℤ) - 1) = (2 * k + 1 : ℕ) by omega,
          hmon 1 0 0 0 qa (by simp) (by omega) (2 * k + 1),
          hmon 0 1 0 0 qb (by simp) (by omega) (2 * k + 1),
          hmon 1 1 1 0 (qa * qb * qc) (by simp) (by omega) (2 * k + 1),
          hmon 1 1 1 0 (qa * qb * qc) (by simp) (by omega) (2 * k)]
        ring
      · -- n + 2 ≡ 1 (mod 4), so n ≡ 3 (mod 4)
        obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
        have hprev := ih3 (by omega)
        rw [hprev] at hstep
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast, Int.cast_one, h4z, zero_mul, zero_add] at hstep
        rw [show (-(3 : ZMod 4) - 1 : ZMod 4) = 0 by decide,
          show (-(3 : ZMod 4) + 2 : ZMod 4) = 3 by decide,
          show ((3 : ZMod 4) + 1 : ZMod 4) = 0 by decide,
          show ((3 : ZMod 4) + 2 : ZMod 4) = 1 by decide] at hstep
        simp only [f, znQ_def, renameFormalSeriesFieldEquiv_qVar, z4ToZ2Z2Equiv_zero,
          z4ToZ2Z2Equiv_one, z4ToZ2Z2Equiv_three, ← q0_def, ← qa_def, ← qb_def] at hstep
        rw [hstep, show (4 * k + 3 + 2 + 1) / 2 = 2 * k + 3 by omega,
          show (4 * k + 3 + 2 - 1) / 2 = 2 * k + 2 by omega,
          show (4 * k + 3 - 1) / 2 = 2 * k + 1 by omega,
          show (4 * k + 3 + 1) / 2 = 2 * k + 2 by omega,
          show (4 * k + 3 + 2) / 2 = 2 * k + 2 by omega,
          show (4 * k + 3) / 2 + 1 = 2 * k + 2 by omega,
          hmon 0 0 0 1 q0 (by simp) (by omega) (2 * k + 2),
          hmon 0 0 0 1 q0 (by simp) (by omega) (2 * k + 1),
          hmon 0 1 1 1 (qProd * qa⁻¹) hqa_inv (by omega) (2 * k + 1),
          hmon 1 0 1 1 (qProd * qb⁻¹) hqb_inv (by omega) (2 * k + 1)]
        ring
      · -- n + 2 ≡ 2 (mod 4), so n ≡ 0 (mod 4)
        obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
        have hprev := ih0 (by omega)
        rw [hprev] at hstep
        simp only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast, Int.cast_one, h4z, zero_mul, zero_add, neg_zero,
          zero_sub] at hstep
        rw [show (-(1 : ZMod 4) : ZMod 4) = 3 by decide] at hstep
        simp only [f, znQ_def, renameFormalSeriesFieldEquiv_qVar, z4ToZ2Z2Equiv_one,
          z4ToZ2Z2Equiv_two, z4ToZ2Z2Equiv_three, ← qa_def, ← qb_def, ← qc_def] at hstep
        rw [hstep, show (4 * k + 2) / 2 = 2 * k + 1 by omega,
          show (4 * k) / 2 = 2 * k by omega,
          show (4 * k + 3) / 2 = 2 * k + 1 by omega,
          show (4 * k + 1) / 2 = 2 * k by omega,
          show (((2 * k + 1 : ℕ) : ℤ) - 1) = (2 * k : ℕ) by omega,
          hmon 1 0 0 0 qa (by simp) (by omega) (2 * k),
          hmon 0 1 0 0 qb (by simp) (by omega) (2 * k)]
        rcases k with _ | k
        · simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_zero, zero_sub, Finset.range_zero,
            Finset.prod_empty, mul_one]
          rw [hneg1 1 1 0 1 (qProd * qc⁻¹) hqc_inv (by omega),
            hmon 1 1 0 1 (qProd * qc⁻¹) hqc_inv (by omega) 0, Nat.cast_zero,
            hzero 1 1 0 1 (qProd * qc⁻¹) hqc_inv (by omega)]; ring
        · rw [show (2 * (k + 1) : ℕ) = (2 * k + 1) + 1 by omega,
            show (((2 * k + 1 + 1 : ℕ) : ℤ) - 1) = (2 * k + 1 : ℕ) by omega,
            hmon 1 1 0 1 (qProd * qc⁻¹) hqc_inv (by omega) (2 * k + 2),
            hmon 1 1 0 1 (qProd * qc⁻¹) hqc_inv (by omega) (2 * k + 1)]; ring
      · -- n + 2 ≡ 3 (mod 4), so n ≡ 1 (mod 4)
        obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
        have hprev := ih1 (by omega)
        rw [hprev] at hstep
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Int.cast_add,
          Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one, h4z, zero_mul,
          zero_add] at hstep
        rw [show (-(1 : ZMod 4) - 1 : ZMod 4) = 2 by decide,
          show (-(1 : ZMod 4) + 2 : ZMod 4) = 1 by decide,
          show ((1 : ZMod 4) + 1 : ZMod 4) = 2 by decide,
          show ((1 : ZMod 4) + 2 : ZMod 4) = 3 by decide] at hstep
        simp only [f, znQ_def, renameFormalSeriesFieldEquiv_qVar, z4ToZ2Z2Equiv_one,
          z4ToZ2Z2Equiv_two, z4ToZ2Z2Equiv_three, ← qa_def, ← qb_def, ← qc_def] at hstep
        rw [hstep, show (4 * k + 1 + 2 - 1) / 2 = 2 * k + 1 by omega,
          show (4 * k + 1 + 2 + 1) / 2 = 2 * k + 2 by omega,
          show (4 * k + 1 + 1) / 2 = 2 * k + 1 by omega,
          show (4 * k + 1 - 1) / 2 = 2 * k by omega,
          show (4 * k + 1 + 2) / 2 = 2 * k + 1 by omega,
          show (4 * k + 1) / 2 + 1 = 2 * k + 1 by omega,
          hmon 0 1 1 1 (qProd * qa⁻¹) hqa_inv (by omega) (2 * k),
          hmon 1 0 1 1 (qProd * qb⁻¹) hqb_inv (by omega) (2 * k),
          hmon 0 0 1 0 qc (by simp) (by omega) (2 * k + 1),
          hmon 0 0 1 0 qc (by simp) (by omega) (2 * k)]
        ring

/-- **Lemma 4.34 (`\label{Z4-1-leg}`, lines 2780–2873)**: closed-form evaluation of the $1$-leg
DT $\mathbb{Z}_4$-vertex $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}(q_0, q_b, q_c, q_a)$ on every
staircase partition $\nu = (m, m - 1, \dots, 1)$ ($m \in \mathbb{N}$), with
$l = \lfloor (m + 1) / 2 \rfloor$. -/
theorem lemma4_34_z4_one_leg (m : ℕ) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    ((m % 4 = 0 ∨ m % 4 = 3) →
      z4InZ2Z2 (YoungDiagram.staircase m) =
        z4ZeroLegFormula q0 qb qc qa *
          macMahonTildeSub (m + 1) qc qProd l * macMahonTildeSub m qa qProd l *
          macMahonTildeSub m qb qProd l * macMahonTildeSub m (qa * qb * qc) qProd l) ∧
    ((m % 4 = 1 ∨ m % 4 = 2) →
      z4InZ2Z2 (YoungDiagram.staircase m) =
        z4ZeroLegFormula qc qa q0 qb *
          macMahonTildeSub (m + 1) q0 qProd l * macMahonTildeSub m qa qProd l *
          macMahonTildeSub m qb qProd l * macMahonTildeSub m (qa * qb * q0) qProd l) := by
  intro l
  have hbase : z4InZ2Z2 (YoungDiagram.staircase m) =
      z4ZeroLegFormula q0 qb qc qa *
        renameFormalSeriesFieldEquiv z4ToZ2Z2Equiv (znFactorO 4 (YoungDiagram.staircase m)) *
        renameFormalSeriesFieldEquiv z4ToZ2Z2Equiv (znFactorH 4 (YoungDiagram.staircase m)) := by
    rw [z4InZ2Z2_def, dtZnVertex_bot_bot 4, map_mul, map_mul]
    have h0 := rename_z4ToZ2Z2_z4ZeroLegFormula_shift 0
    simp only [ite_true] at h0
    have hs0 : znShiftEquiv 4 0 (znZeroLegFormula 4) = znZeroLegFormula 4 := by
      rw [znShiftEquiv_def]
      have hid : (renameFormalSeriesFieldEquiv (Equiv.addLeft (0 : ZMod 4))).toRingHom =
          RingHom.id _ :=
        IsLocalization.ringHom_ext (nonZeroDivisors (MvPowerSeries (ZMod 4) ℚ)) <|
          RingHom.ext fun g ↦ by
            simp only [RingEquiv.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
              renameFormalSeriesFieldEquiv_algebraMap, RingHom.id_apply]
            simp
      exact RingHom.congr_fun hid _
    rw [hs0] at h0
    rw [h0]
  obtain ⟨hO0, hO1, hO2, hO3⟩ := rename_z4ToZ2Z2_znFactorO_staircase m
  obtain ⟨hH0, hH1, hH2, hH3⟩ := rename_z4ToZ2Z2_znFactorH_staircase m
  obtain ⟨hV0, hV1, hV2, hV3⟩ := z4ZeroLegFormula_z2z2_ne_zero
  have hrat := z4ZeroLegFormula_orbifold_ratio
  have hqp (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) : qPochhammerInf x qProd ≠ 0 := by
    subst hx
    exact qPochhammerInf_ne_zero (isFormalQPair_z2z2_monomial e1 e2 e3 e4) (fun k ↦ by
      simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h (k : ℤ))
  have hsub0 (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (n : ℤ) :
      (qPochhammerInf x qProd / qPochhammerInf (qProd * x⁻¹) qProd) ^ n * macMahonAux2 x qProd n =
        macMahonTildeSub0 x qProd n :=
    orbifold_hook_to_tildeSub0 n (hqp e1 e2 e3 e4 x hx h)
  have hsub1 (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (n : ℤ) :
      (qPochhammerInf (qProd * x⁻¹) qProd / qPochhammerInf x qProd) ^ n *
          macMahonAux2 (qProd * x⁻¹) qProd (n - 1) =
        macMahonTildeSub1 x qProd n := by
    subst hx
    have hinv : (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
        qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
      simp only [mul_inv_rev, zpow_neg]; ring
    have hqx : qProd * (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
        qa ^ (1 - e1) * qb ^ (1 - e2) * qc ^ (1 - e3) * q0 ^ (1 - e4) := by
      rw [hinv, qProd_def, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero, zpow_add₀ qc_ne_zero, zpow_add₀ q0_ne_zero,
        zpow_one, zpow_one, zpow_one, zpow_one]; ring
    exact orbifold_hook_to_tildeSub1 n (hinv ▸ isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4))
      qProd_ne_zero (fun k ↦ by
        rw [hqx]; simpa [zpow_natCast] using
          z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq (by omega) (k : ℤ))
  have hq0_eq : qProd * (qa * qb * qc)⁻¹ = q0 := by
    rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero]
  have hab0_eq : qProd * qc⁻¹ = qa * qb * q0 := by
    rw [qProd_def]; field_simp [qc_ne_zero]
  have hqc_eq : qProd * (qa * qb * q0)⁻¹ = qc := by
    rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, q0_ne_zero]
  have hinv_rat : ((z4ZeroLegFormula q0 qb qc qa * z4ZeroLegFormula qc qa q0 qb) /
        (z4ZeroLegFormula qb qc qa q0 * z4ZeroLegFormula qa q0 qb qc))⁻¹ =
      (qPochhammerInf (qProd * qa⁻¹) qProd / qPochhammerInf qa qProd) *
        (qPochhammerInf (qProd * qb⁻¹) qProd / qPochhammerInf qb qProd) *
        (qPochhammerInf qc qProd / qPochhammerInf (qProd * qc⁻¹) qProd) *
        (qPochhammerInf q0 qProd / qPochhammerInf (qa * qb * qc) qProd) := by
    rw [hrat, hq0_eq]; simp only [mul_inv_rev, inv_div]; ring
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rcases hm with hm | hm
    · -- m ≡ 0 (mod 4)
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
      have hl : l = (r : ℤ) := by dsimp only [l]; omega
      rw [hbase, hO0 hm, hH0 hm, hrat, show 2 * r / 2 = r by omega, hl]
      simp only [macMahonTildeSub_two_mul, macMahonTildeSub_two_mul_add_one, mul_zpow]
      calc _ = z4ZeroLegFormula q0 qb qc qa *
            ((qPochhammerInf (qProd * qc⁻¹) qProd / qPochhammerInf qc qProd) ^ (r : ℤ) *
              macMahonAux2 (qProd * qc⁻¹) qProd ((r : ℤ) - 1)) *
            ((qPochhammerInf qa qProd / qPochhammerInf (qProd * qa⁻¹) qProd) ^ (r : ℤ) *
              macMahonAux2 qa qProd (r : ℤ)) *
            ((qPochhammerInf qb qProd / qPochhammerInf (qProd * qb⁻¹) qProd) ^ (r : ℤ) *
              macMahonAux2 qb qProd (r : ℤ)) *
            ((qPochhammerInf (qa * qb * qc) qProd /
              qPochhammerInf (qProd * (qa * qb * qc)⁻¹) qProd) ^ (r : ℤ) *
              macMahonAux2 (qa * qb * qc) qProd (r : ℤ)) := by ring
        _ = _ := by
          rw [hsub1 0 0 1 0 qc (by simp) (by omega), hsub0 1 0 0 0 qa (by simp) (by omega),
            hsub0 0 1 0 0 qb (by simp) (by omega),
            hsub0 1 1 1 0 (qa * qb * qc) (by simp) (by omega)]
    · -- m ≡ 3 (mod 4)
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
      have hl : l = (r + 1 : ℤ) := by dsimp only [l]; omega
      rw [hbase, hO3 hm, hH3 hm, hinv_rat, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
        show (2 * r + 1 - 1) / 2 = r by omega, hl,
        show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
      simp only [macMahonTildeSub_two_mul, macMahonTildeSub_two_mul_add_one,
        Nat.cast_add, Nat.cast_one, mul_zpow]
      calc _ = z4ZeroLegFormula q0 qb qc qa *
            ((qPochhammerInf qc qProd / qPochhammerInf (qProd * qc⁻¹) qProd) ^ ((r : ℤ) + 1) *
              macMahonAux2 qc qProd ((r : ℤ) + 1)) *
            ((qPochhammerInf (qProd * qa⁻¹) qProd / qPochhammerInf qa qProd) ^ ((r : ℤ) + 1) *
              macMahonAux2 (qProd * qa⁻¹) qProd (((r : ℤ) + 1) - 1)) *
            ((qPochhammerInf (qProd * qb⁻¹) qProd / qPochhammerInf qb qProd) ^ ((r : ℤ) + 1) *
              macMahonAux2 (qProd * qb⁻¹) qProd (((r : ℤ) + 1) - 1)) *
            ((qPochhammerInf (qProd * (qa * qb * qc)⁻¹) qProd /
              qPochhammerInf (qa * qb * qc) qProd) ^ ((r : ℤ) + 1) *
              macMahonAux2 (qProd * (qa * qb * qc)⁻¹) qProd (((r : ℤ) + 1) - 1)) := by
            rw [hq0_eq, add_sub_cancel_right]; ring
        _ = _ := by
          rw [hsub0 0 0 1 0 qc (by simp) (by omega), hsub1 1 0 0 0 qa (by simp) (by omega),
            hsub1 0 1 0 0 qb (by simp) (by omega),
            hsub1 1 1 1 0 (qa * qb * qc) (by simp) (by omega)]
  · rcases hm with hm | hm
    · -- m ≡ 1 (mod 4)
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
      have hl : l = (r + 1 : ℤ) := by dsimp only [l]; omega
      rw [hbase, hO1 hm, hH1 hm, hinv_rat, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
        show (2 * r + 1 - 1) / 2 = r by omega, hl,
        show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
      simp only [macMahonTildeSub_two_mul, macMahonTildeSub_two_mul_add_one,
        Nat.cast_add, Nat.cast_one, mul_zpow]
      have hcancel : z4ZeroLegFormula q0 qb qc qa * (z4ZeroLegFormula qc qa q0 qb /
          z4ZeroLegFormula q0 qb qc qa) = z4ZeroLegFormula qc qa q0 qb := mul_div_cancel₀ _ hV0
      calc _ = (z4ZeroLegFormula q0 qb qc qa * (z4ZeroLegFormula qc qa q0 qb /
              z4ZeroLegFormula q0 qb qc qa)) *
            ((qPochhammerInf q0 qProd / qPochhammerInf (qProd * q0⁻¹) qProd) ^ ((r : ℤ) + 1) *
              macMahonAux2 q0 qProd ((r : ℤ) + 1)) *
            ((qPochhammerInf (qProd * qa⁻¹) qProd / qPochhammerInf qa qProd) ^ ((r : ℤ) + 1) *
              macMahonAux2 (qProd * qa⁻¹) qProd (((r : ℤ) + 1) - 1)) *
            ((qPochhammerInf (qProd * qb⁻¹) qProd / qPochhammerInf qb qProd) ^ ((r : ℤ) + 1) *
              macMahonAux2 (qProd * qb⁻¹) qProd (((r : ℤ) + 1) - 1)) *
            ((qPochhammerInf (qProd * (qa * qb * q0)⁻¹) qProd /
              qPochhammerInf (qa * qb * q0) qProd) ^ ((r : ℤ) + 1) *
              macMahonAux2 (qProd * (qa * qb * q0)⁻¹) qProd (((r : ℤ) + 1) - 1)) := by
            rw [show qProd * q0⁻¹ = qa * qb * qc by rw [qProd_def]; field_simp [q0_ne_zero],
              hqc_eq, ← hab0_eq, add_sub_cancel_right]; ring
        _ = _ := by
          rw [hcancel, hsub0 0 0 0 1 q0 (by simp) (by omega),
            hsub1 1 0 0 0 qa (by simp) (by omega), hsub1 0 1 0 0 qb (by simp) (by omega),
            hsub1 1 1 0 1 (qa * qb * q0) (by simp) (by omega)]
    · -- m ≡ 2 (mod 4)
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
      have hl : l = (r : ℤ) := by dsimp only [l]; omega
      rw [hbase, hO2 hm, hH2 hm, hrat, show 2 * r / 2 = r by omega, hl]
      simp only [macMahonTildeSub_two_mul, macMahonTildeSub_two_mul_add_one, mul_zpow]
      have hcancel : z4ZeroLegFormula q0 qb qc qa * (z4ZeroLegFormula qc qa q0 qb /
          z4ZeroLegFormula q0 qb qc qa) = z4ZeroLegFormula qc qa q0 qb := mul_div_cancel₀ _ hV0
      calc _ = (z4ZeroLegFormula q0 qb qc qa * (z4ZeroLegFormula qc qa q0 qb /
              z4ZeroLegFormula q0 qb qc qa)) *
            ((qPochhammerInf (qProd * q0⁻¹) qProd / qPochhammerInf q0 qProd) ^ (r : ℤ) *
              macMahonAux2 (qProd * q0⁻¹) qProd ((r : ℤ) - 1)) *
            ((qPochhammerInf qa qProd / qPochhammerInf (qProd * qa⁻¹) qProd) ^ (r : ℤ) *
              macMahonAux2 qa qProd (r : ℤ)) *
            ((qPochhammerInf qb qProd / qPochhammerInf (qProd * qb⁻¹) qProd) ^ (r : ℤ) *
              macMahonAux2 qb qProd (r : ℤ)) *
            ((qPochhammerInf (qa * qb * q0) qProd /
              qPochhammerInf (qProd * (qa * qb * q0)⁻¹) qProd) ^ (r : ℤ) *
              macMahonAux2 (qa * qb * q0) qProd (r : ℤ)) := by
            rw [show qProd * q0⁻¹ = qa * qb * qc by rw [qProd_def]; field_simp [q0_ne_zero],
              hq0_eq, hqc_eq, ← hab0_eq]; ring
        _ = _ := by
          rw [hcancel, hsub1 0 0 0 1 q0 (by simp) (by omega),
            hsub0 1 0 0 0 qa (by simp) (by omega), hsub0 0 1 0 0 qb (by simp) (by omega),
            hsub0 1 1 0 1 (qa * qb * q0) (by simp) (by omega)]

/-- Variable renaming commutes with `macMahonTildeSub` on non-diagonal monomials. -/
lemma rename_z2z2_macMahonTildeSub (e : Z2Z2 ≃ Z2Z2) (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (l : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    let f := renameFormalSeriesFieldEquiv e
    f qProd = qProd →
    f (macMahonTildeSub idx x qProd l) = macMahonTildeSub idx (f x) qProd l := by
  intro x f hfq
  have hf := isMacMahonHom_renameFormalSeriesFieldEquiv e
  have hx : IsFormalQPair x qProd := isFormalQPair_z2z2_monomial e1 e2 e3 e4
  have hxinv : IsFormalQPair x⁻¹ qProd := by
    rw [show x⁻¹ = qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) by
      dsimp only [x]; simp only [mul_inv_rev, zpow_neg]; ring]
    exact isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4)
  have hnp (a1 a2 a3 a4 : ℤ) (ha : ¬ (a1 = a2 ∧ a2 = a3 ∧ a3 = a4)) :
      NonPole (qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4) qProd := fun k _ ↦ by
    simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq ha (k : ℤ)
  have hmul (a1 a2 a3 a4 n : ℤ) :
      (qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4) * qProd ^ n =
        qa ^ (a1 + n) * qb ^ (a2 + n) * qc ^ (a3 + n) * q0 ^ (a4 + n) := by
    rw [qProd_def, mul_zpow, mul_zpow, mul_zpow, zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero,
      zpow_add₀ qc_ne_zero, zpow_add₀ q0_ne_zero]; ring
  rw [macMahonTildeSub_def, macMahonTildeSub_def]; split_ifs
  · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq] using
      hf.map_macMahonTildeSub0 l hx hxinv (hnp e1 e2 e3 e4 h)
        (by dsimp only [x]; rw [hmul]; exact hnp _ _ _ _ (by omega))
  · have hinv_eq : x⁻¹ = qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
      dsimp only [x]; simp only [mul_inv_rev, zpow_neg]; ring
    simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq] using
      hf.map_macMahonTildeSub1 l hx hxinv (hinv_eq ▸ hnp (-e1) (-e2) (-e3) (-e4) (by omega))
        (by rw [hinv_eq, hmul]; exact hnp _ _ _ _ (by omega))

/-- Variable renaming commutes with `macMahonTilde` on non-diagonal $\mathbb{Z}_2^2$-monomials. -/
lemma rename_z2z2_macMahonTilde (e : Z2Z2 ≃ Z2Z2) (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    let f := renameFormalSeriesFieldEquiv e
    f qProd = qProd →
    f (macMahonTilde x qProd) = macMahonTilde (f x) qProd ∧
    f (macMahonTilde (-x) qProd) = macMahonTilde (-f x) qProd := by
  intro x f hfq
  have hf := isMacMahonHom_renameFormalSeriesFieldEquiv e
  have hx : IsFormalQPair x qProd := isFormalQPair_z2z2_monomial e1 e2 e3 e4
  have hinv_eq : x⁻¹ = qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
    dsimp only [x]; simp only [mul_inv_rev, zpow_neg]; ring
  have hxinv : IsFormalQPair x⁻¹ qProd :=
    hinv_eq ▸ isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4)
  have hnp (a1 a2 a3 a4 : ℤ) (ha : ¬ (a1 = a2 ∧ a2 = a3 ∧ a3 = a4)) :
      NonPole (qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4) qProd := fun k _ ↦ by
    simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq ha (k : ℤ)
  have hnp_neg (a1 a2 a3 a4 : ℤ) :
      NonPole (-(qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4)) qProd := fun k _ ↦ by
    simpa [zpow_natCast] using neg_z2z2_monomial_mul_qProd_zpow_ne_one a1 a2 a3 a4 (k : ℤ)
  refine ⟨?_, ?_⟩
  · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq] using
      hf.map_macMahonTilde hx hxinv (hnp e1 e2 e3 e4 h)
        (hinv_eq ▸ hnp (-e1) (-e2) (-e3) (-e4) (by omega))
  · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq, map_neg] using
      hf.map_macMahonTilde (isFormalQPair_neg hx) (by rw [inv_neg]; exact isFormalQPair_neg hxinv)
        (hnp_neg e1 e2 e3 e4) (by rw [inv_neg, hinv_eq]; exact hnp_neg (-e1) (-e2) (-e3) (-e4))

/-- Variable renaming commutes with `macMahonHat` and `macMahonHatSub` on non-diagonal monomials. -/
lemma rename_z2z2_macMahonHat_and_subs (e : Z2Z2 ≃ Z2Z2) (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (l : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    let f := renameFormalSeriesFieldEquiv e
    f qProd = qProd →
    f (macMahonHat x qProd) = macMahonHat (f x) qProd ∧
    f (macMahonHatSub idx x qProd l) = macMahonHatSub idx (f x) qProd l := by
  intro x f hfq
  have hf := isMacMahonHom_renameFormalSeriesFieldEquiv e
  have hx : IsFormalQPair x qProd := isFormalQPair_z2z2_monomial e1 e2 e3 e4
  have hinv_eq : x⁻¹ = qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
    dsimp only [x]; simp only [mul_inv_rev, zpow_neg]; ring
  have hxinv : IsFormalQPair x⁻¹ qProd :=
    hinv_eq ▸ isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4)
  have hnp (a1 a2 a3 a4 : ℤ) (ha : ¬ (a1 = a2 ∧ a2 = a3 ∧ a3 = a4)) :
      NonPole (qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4) qProd := fun k _ ↦ by
    simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq ha (k : ℤ)
  have hnp_neg (a1 a2 a3 a4 : ℤ) :
      NonPole (-(qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4)) qProd := fun k _ ↦ by
    simpa [zpow_natCast] using neg_z2z2_monomial_mul_qProd_zpow_ne_one a1 a2 a3 a4 (k : ℤ)
  have hmul (a1 a2 a3 a4 n : ℤ) :
      (qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4) * qProd ^ n =
        qa ^ (a1 + n) * qb ^ (a2 + n) * qc ^ (a3 + n) * q0 ^ (a4 + n) := by
    rw [qProd_def, mul_zpow, mul_zpow, mul_zpow, zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero,
      zpow_add₀ qc_ne_zero, zpow_add₀ q0_ne_zero]; ring
  refine ⟨?_, ?_⟩
  · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq] using
      hf.map_macMahonHat hx hxinv (hnp e1 e2 e3 e4 h)
        (hinv_eq ▸ hnp (-e1) (-e2) (-e3) (-e4) (by omega))
        (hnp_neg e1 e2 e3 e4) (by rw [inv_neg, hinv_eq]; exact hnp_neg (-e1) (-e2) (-e3) (-e4))
  · rw [macMahonHatSub_def, macMahonHatSub_def]; split_ifs
    · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq] using
        hf.map_macMahonHatSub0 l hx hxinv (hnp e1 e2 e3 e4 h)
          (by dsimp only [x]; rw [hmul]; exact hnp _ _ _ _ (by omega))
          (hnp_neg e1 e2 e3 e4)
          (by dsimp only [x]; rw [neg_mul, hmul]; exact hnp_neg _ _ _ _)
    · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq] using
        hf.map_macMahonHatSub1 l hx hxinv (hinv_eq ▸ hnp (-e1) (-e2) (-e3) (-e4) (by omega))
          (by rw [hinv_eq, hmul]; exact hnp _ _ _ _ (by omega))
          (by rw [inv_neg, hinv_eq]; exact hnp_neg (-e1) (-e2) (-e3) (-e4))
          (by rw [inv_neg, neg_mul, hinv_eq, hmul]; exact hnp_neg _ _ _ _)

/-- Variable renaming commutes with `z4ZeroLegFormula` when `qProd` is preserved. -/
lemma rename_z2z2_z4ZeroLegFormula (e : Z2Z2 ≃ Z2Z2)
    (hfq : renameFormalSeriesFieldEquiv e qProd = qProd) :
    let f := renameFormalSeriesFieldEquiv e
    f (z4ZeroLegFormula q0 qb qc qa) = z4ZeroLegFormula (f q0) (f qb) (f qc) (f qa) ∧
    f (z4ZeroLegFormula qc qa q0 qb) = z4ZeroLegFormula (f qc) (f qa) (f q0) (f qb) := by
  intro f
  have hf := isMacMahonHom_renameFormalSeriesFieldEquiv e
  have h1 : f (macMahon 1 qProd) = macMahon 1 qProd := by
    have hnp1 : NonPole (1 : FormalSeriesField Z2Z2) qProd := fun k hk ↦ by
      rw [one_mul, ← zpow_natCast]; exact qProd_zpow_ne_one (by omega)
    simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_one, hfq] using
      hf.map_macMahon (by simpa using isFormalQPair_z2z2_monomial 0 0 0 0) hnp1
  have hmt (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
      f (macMahonTilde x qProd) = macMahonTilde (f x) qProd := by
    subst hx; exact (rename_z2z2_macMahonTilde e e1 e2 e3 e4 h hfq).1
  have hq1 : q0 * qb * qc * qa = qProd := by rw [qProd_def]; ring
  have hq2 : qc * qa * q0 * qb = qProd := by rw [qProd_def]; ring
  have hfq1 : f q0 * f qb * f qc * f qa = qProd := by
    dsimp only [f]; rw [← hfq, ← hq1]; simp only [map_mul]
  have hfq2 : f qc * f qa * f q0 * f qb = qProd := by
    dsimp only [f]; rw [← hfq, ← hq2]; simp only [map_mul]
  refine ⟨?_, ?_⟩ <;> simp only [z4ZeroLegFormula_def, hq1, hq2, hfq1, hfq2, map_mul, map_pow, h1]
  · rw [hmt 0 1 0 0 qb (by simp) (by omega), hmt 0 0 1 0 qc (by simp) (by omega),
      hmt 1 0 0 0 qa (by simp) (by omega), hmt 0 1 1 0 (qb * qc) (by simp) (by omega),
      hmt 1 0 1 0 (qc * qa) (by simp [mul_comm]) (by omega),
      hmt 1 1 1 0 (qb * qc * qa) (by simp; ring) (by omega)]; simp only [map_mul]
  · rw [hmt 1 0 0 0 qa (by simp) (by omega), hmt 0 0 0 1 q0 (by simp) (by omega),
      hmt 0 1 0 0 qb (by simp) (by omega), hmt 1 0 0 1 (qa * q0) (by simp) (by omega),
      hmt 0 1 0 1 (q0 * qb) (by simp [mul_comm]) (by omega),
      hmt 1 1 0 1 (qa * q0 * qb) (by simp; ring) (by omega)]; simp only [map_mul]

/-- Symmetry of $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}(q_0, q_b, q_c, q_a)$ under exchanging
$q_a \leftrightarrow q_b$ for every staircase $\nu = (m, m - 1, \dots, 1)$ (used in the proof of
Theorem 4.32, line 2766). -/
theorem lemma4_34_z4_one_leg_swap_ab (m : ℕ) :
    renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) (z4InZ2Z2 (YoungDiagram.staircase m)) =
      z4InZ2Z2 (YoungDiagram.staircase m) := by
  let f := renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2)
  have hfq : f qProd = qProd := swapAB_qProd
  have hts (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (l : ℤ) :
      f (macMahonTildeSub idx x qProd l) = macMahonTildeSub idx (f x) qProd l := by
    subst hx; exact rename_z2z2_macMahonTildeSub swapABEquiv e1 e2 e3 e4 h idx l hfq
  obtain ⟨hz1, hz2⟩ := rename_z2z2_z4ZeroLegFormula swapABEquiv hfq
  have hmod : (m % 4 = 0 ∨ m % 4 = 3) ∨ (m % 4 = 1 ∨ m % 4 = 2) := by omega
  rcases hmod with hm | hm
  · rw [(lemma4_34_z4_one_leg m).1 hm]
    simp only [map_mul]
    rw [hz1, hts 0 0 1 0 qc (by simp) (by omega), hts 1 0 0 0 qa (by simp) (by omega),
      hts 0 1 0 0 qb (by simp) (by omega), hts 1 1 1 0 (qa * qb * qc) (by simp) (by omega)]
    simp only [f, map_mul, swapAB_q0, swapAB_qa, swapAB_qb, swapAB_qc,
      z4ZeroLegFormula_swap_ab, show qb * qa * qc = qa * qb * qc by ring]; ring
  · rw [(lemma4_34_z4_one_leg m).2 hm]
    simp only [map_mul]
    rw [hz2, hts 0 0 0 1 q0 (by simp) (by omega), hts 1 0 0 0 qa (by simp) (by omega),
      hts 0 1 0 0 qb (by simp) (by omega), hts 1 1 0 1 (qa * qb * q0) (by simp) (by omega)]
    simp only [f, map_mul, swapAB_q0, swapAB_qa, swapAB_qb, swapAB_qc,
      z4ZeroLegFormula_swap_ab, show qb * qa * q0 = qa * qb * q0 by ring]; ring

end Lemma434


end Papers.arxiv_2512_24196
