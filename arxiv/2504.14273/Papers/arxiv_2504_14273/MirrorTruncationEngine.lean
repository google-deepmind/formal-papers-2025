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

import Mathlib.Tactic.FieldSimp

/-!
# Mirror Truncation Engine and Low-Degree Residue Reductions

Reusable algebraic truncation and sequential contour-residue reduction infrastructure for
explicit genus-$0$ and genus-$1$ mirror-map and Gromov–Witten computations up to degree $d = 3$
on weighted complete intersections $P(a_1, \dots, a_N \mid k_1, \dots, k_m)$, proved under
standard Lean axioms.

## Main declarations

- **Finite Novikov-order mirror inversion and polynomial witnesses**:
  `approxMirrorInv_le_weightedOrder_sub_iff`, `approxMirrorInv_weightedOrder_subst_of_novikov`,
  `approxMirrorInv_agrees_up_to_novikov`, `approxMirrorInv_agrees_up_to_novikov_of_trunc`,
  `approxMirrorInv_coeff_eq`, `approxMirrorInv_coeff_eq_of_trunc`,
  `approxMirrorInv_subst_coe_eq_coe_aeval`,
  `approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow`,
  `approxMirrorInv_mirrorNovikov_trunc`, `approxMirrorInv_coeff_eq_of_mvPoly_approx`,
  `subst_mirrorInvSubstMap_coeff_eq_of_cand_agree`, `subst_mirrorInvSubstMap_coeff_eq_of_approx`,
  `subst_mirrorInvSubstMap_coeff_eq_of_trunc_approx`,
  `subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_approx`,
  `subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_dvd`.
- **Complete partition catalogs for $d = 1, 2, 3$**:
  `part11`, `part12`, `part111`, `partitionParts_indiscrete`, `partitionLen_indiscrete`,
  `part11_partitionParts`, `part11_partitionLen`, `part11_partitionSym`,
  `part12_partitionParts`, `part12_partitionLen`, `part12_partitionSym`,
  `part111_partitionParts`, `part111_partitionLen`, `part111_partitionSym`,
  `univ_partition_one`, `sum_partition_one`, `univ_partition_two`, `sum_partition_two`,
  `univ_partition_three`, `sum_partition_three`.
- **Star-arm cast elimination and terminal-variable residue reductions for $d = 1, 2, 3$**:
  `seqArmsResidue_singleton`, `seqArmsResidue_singleton_one`,
  `seqArmsResidue_singleton_one_homog_neg_one`,
  `seqArmsResidue_pair_one_one`, `seqArmsResidue_pair_one_one_homog_neg_two`,
  `seqArmsResidue_pair_one_two`, `seqArmsResidue_pair_one_two_homog_neg_three`,
  `seqArmsResidue_triple_one_one_one`, `seqArmsResidue_triple_one_one_one_homog_neg_three`,
  `seqChainResidue_two_homog_neg_two`, `seqChainResidue_three_homog_neg_three`,
  `seqLoopResidue_two_homog_neg_two`, `seqLoopResidue_three_homog_neg_three`.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):

- Section 3, lines 230–250: finite Novikov-order inversion of the mirror map $t^p(x^*)$ and
  substitution of $x^p(t^*)$ into B-model generating series (`approxMirrorInv_agrees_up_to_novikov`,
  `subst_mirrorInvSubstMap_coeff_eq_of_approx`,
  `subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_approx`).
- Section 3.1, lines 299–312: integer partitions $P_d$, lengths $l(\sigma)$, and symmetry factors
  $\mathrm{Sym}(\sigma)$ at $d = 1, 2, 3$ (`part11`, `part12`, `part111`, `univ_partition_one`,
  `univ_partition_two`, `univ_partition_three`).
- Section 3.2, lines 384–395 & Section 5, lines 400–990: sequential chain, star-arm, and cyclic
  loop contour-residue reductions eliminating the terminal complex scaling variable at
  $z_{\mathrm{last}} = 1$ (`seqChainResidue_two_homog_neg_two`,
  `seqChainResidue_three_homog_neg_three`, `seqLoopResidue_two_homog_neg_two`,
  `seqLoopResidue_three_homog_neg_three`).
-/

@[expose] public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

/-! ### 1. Finite Novikov-Order Mirror Inversion and Polynomial Witness Theorems -/

section MirrorTruncation

noncomputable section

private lemma one_le_weightedOrder_mirrorInvSubstMap_none {N m : ℕ} (a : Fin N → ℕ)
    (k : Fin m → ℕ) (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    1 ≤ (mirrorInvSubstMap a k hmN none).weightedOrder (novikovWeight N m) := by
  refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
  rw [novikovWeight_eq_none, Nat.lt_one_iff] at he
  rw [← mirrorInvSubstMap_coeff_eq_approx a k hmN ha hk none e (by omega : e none ≤ 0)]
  change MvPowerSeries.coeff e (MvPowerSeries.X none) = 0
  rw [MvPowerSeries.coeff_X]
  by_cases hen : e = Finsupp.single none 1
  · subst hen; simp at he
  · rw [ite_eq_right hen]

private lemma weightedOrder_sub_pow_of_agree {N m : ℕ} (K : ℕ)
    {u₁ u₂ : MvPowerSeries (MirrorVar N m) ℂ}
    (hu : (K : ℕ∞) ≤ (u₁ - u₂).weightedOrder (novikovWeight N m)) (r : ℕ) :
    (K : ℕ∞) ≤ (u₁ ^ r - u₂ ^ r).weightedOrder (novikovWeight N m) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show u₁ ^ (r + 1) - u₂ ^ (r + 1) =
      (u₁ ^ r - u₂ ^ r) * u₁ + u₂ ^ r * (u₁ - u₂) by rw [pow_succ, pow_succ]; ring]
    exact (le_min ((ih.trans le_self_add).trans (MvPowerSeries.le_weightedOrder_mul _))
      ((hu.trans le_add_self).trans (MvPowerSeries.le_weightedOrder_mul _))).trans
      (MvPowerSeries.min_weightedOrder_le_add _)

/-- Agreement of two formal power series to Novikov weighted order at least $D + 1$ is equivalent
to equality of all coefficients at exponents $e$ with $e(\mathrm{none}) \le D$. -/
theorem approxMirrorInv_le_weightedOrder_sub_iff {N m : ℕ}
    {f g : MvPowerSeries (MirrorVar N m) ℂ} (D : ℕ) :
    ((D + 1 : ℕ) : ℕ∞) ≤ (f - g).weightedOrder (novikovWeight N m) ↔
      ∀ e : MirrorVar N m →₀ ℕ, e none ≤ D →
        MvPowerSeries.coeff e f = MvPowerSeries.coeff e g := by
  refine ⟨fun hord e he ↦ ?_, fun hcoeff ↦ ?_⟩
  · have h0 := coeff_eq_zero_of_novikov_lt hord (by omega : e none < D + 1)
    rwa [map_sub, sub_eq_zero] at h0
  · refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
    rw [novikovWeight_eq_none] at he; rw [map_sub, hcoeff e (by omega), sub_self]

/-- Substituting any substitutable tuple `cand` with positive Novikov order on `none` preserves
every Novikov weighted-order lower bound `K`. -/
theorem approxMirrorInv_weightedOrder_subst_of_novikov {N m : ℕ} (K : ℕ)
    {cand : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hcand : MvPowerSeries.HasSubst cand)
    (hcand_none : 1 ≤ (cand none).weightedOrder (novikovWeight N m))
    {H : MvPowerSeries (MirrorVar N m) ℂ}
    (hH : (K : ℕ∞) ≤ H.weightedOrder (novikovWeight N m)) :
    (K : ℕ∞) ≤ (MvPowerSeries.subst cand H).weightedOrder (novikovWeight N m) := by
  refine (MvPowerSeries.le_weightedOrder_subst (novikovWeight N m) hcand H).trans' ?_
  refine le_iInf₂ fun d hdH ↦ ?_
  have hd_ge : K ≤ d none := by
    by_contra! hd_lt; exact hdH (coeff_eq_zero_of_novikov_lt hH hd_lt)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hle := Finset.single_le_sum
    (f := fun v : MirrorVar N m ↦ d v • (cand v).weightedOrder (novikovWeight N m))
    (fun _ _ ↦ bot_le) (Finset.mem_univ (none : MirrorVar N m))
  calc
    (K : ℕ∞) ≤ (d none : ℕ∞) * 1 := by simp [hd_ge]
    _ ≤ (d none : ℕ∞) * (cand none).weightedOrder (novikovWeight N m) :=
      mul_le_mul' le_rfl hcand_none
    _ = d none • (cand none).weightedOrder (novikovWeight N m) := by simp [nsmul_eq_mul]
    _ ≤ ∑ v : MirrorVar N m, d v • (cand v).weightedOrder (novikovWeight N m) := hle

/-- **Finite Novikov-order left-inverse witness theorem**: any substitutable tuple `cand` that
left-inverts `mirrorSubstMap a k hmN` modulo Novikov degree $D + 1$ agrees with
`mirrorInvSubstMap a k hmN` to Novikov weighted order at least $D + 1$. -/
theorem approxMirrorInv_agrees_up_to_novikov {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    {cand : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hcand : MvPowerSeries.HasSubst cand)
    (hinv : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst cand (mirrorSubstMap a k hmN v) -
        MvPowerSeries.X v).weightedOrder (novikovWeight N m)) :
    ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorInvSubstMap a k hmN v - cand v).weightedOrder (novikovWeight N m) := by
  have hhas_fwd := hasSubst_mirrorSubstMap a k hmN
  have hhas_comp : MvPowerSeries.HasSubst
      (fun s ↦ MvPowerSeries.subst cand (mirrorSubstMap a k hmN s)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦
      MvPowerSeries.constantCoeff_subst_eq_zero hcand (fun i ↦ (hcand.const_coeff i).eq_zero)
        (hhas_fwd.const_coeff s).eq_zero
  have hagree : ∀ s : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.X s -
        MvPowerSeries.subst cand (mirrorSubstMap a k hmN s)).weightedOrder
        (novikovWeight N m) := fun s ↦ by
    rw [show MvPowerSeries.X s - MvPowerSeries.subst cand (mirrorSubstMap a k hmN s) =
      -(MvPowerSeries.subst cand (mirrorSubstMap a k hmN s) - MvPowerSeries.X s) by ring,
      MvPowerSeries.weightedOrder_neg]
    exact hinv s
  intro v
  rw [show mirrorInvSubstMap a k hmN v - cand v =
      MvPowerSeries.subst MvPowerSeries.X (mirrorInvSubstMap a k hmN v) -
        MvPowerSeries.subst (fun s ↦ MvPowerSeries.subst cand (mirrorSubstMap a k hmN s))
          (mirrorInvSubstMap a k hmN v) by
    rw [MvPowerSeries.subst_self, id_eq, ← MvPowerSeries.subst_comp_subst_apply hhas_fwd hcand,
      subst_mirrorSubstMap_mirrorInvSubstMap a k hmN ha hk v, MvPowerSeries.subst_X hcand]]
  exact weightedOrder_sub_subst_of_agree (D + 1) MvPowerSeries.HasSubst.X hhas_comp hagree _

/-- **Truncated forward-map witness theorem**: if `F_trunc` agrees with `mirrorSubstMap a k hmN`
and `cand` (with positive Novikov order on `none`) left-inverts `F_trunc` to Novikov weighted order
$D + 1$, then `cand` agrees with `mirrorInvSubstMap a k hmN` to Novikov weighted order $D + 1$. -/
theorem approxMirrorInv_agrees_up_to_novikov_of_trunc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    {F_trunc cand : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hcand : MvPowerSeries.HasSubst cand)
    (hcand_none : 1 ≤ (cand none).weightedOrder (novikovWeight N m))
    (hF_trunc : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorSubstMap a k hmN v - F_trunc v).weightedOrder (novikovWeight N m))
    (hinv_trunc : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst cand (F_trunc v) -
        MvPowerSeries.X v).weightedOrder (novikovWeight N m)) :
    ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorInvSubstMap a k hmN v - cand v).weightedOrder (novikovWeight N m) := by
  refine approxMirrorInv_agrees_up_to_novikov a k hmN ha hk D hcand fun v ↦ ?_
  rw [show MvPowerSeries.subst cand (mirrorSubstMap a k hmN v) - MvPowerSeries.X v =
      MvPowerSeries.subst cand (mirrorSubstMap a k hmN v - F_trunc v) +
        (MvPowerSeries.subst cand (F_trunc v) - MvPowerSeries.X v) by
    rw [MvPowerSeries.subst_sub hcand]; ring]
  exact (le_min (approxMirrorInv_weightedOrder_subst_of_novikov (D + 1) hcand hcand_none
      (hF_trunc v)) (hinv_trunc v)).trans (MvPowerSeries.min_weightedOrder_le_add _)

/-- Coefficient extraction from a finite Novikov-order inverse witness `cand` at `e none ≤ D`. -/
theorem approxMirrorInv_coeff_eq {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    {cand : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hcand : MvPowerSeries.HasSubst cand)
    (hinv : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst cand (mirrorSubstMap a k hmN v) -
        MvPowerSeries.X v).weightedOrder (novikovWeight N m))
    (v : MirrorVar N m) {e : MirrorVar N m →₀ ℕ} (he : e none ≤ D) :
    MvPowerSeries.coeff e (mirrorInvSubstMap a k hmN v) = MvPowerSeries.coeff e (cand v) :=
  (approxMirrorInv_le_weightedOrder_sub_iff D).mp
    (approxMirrorInv_agrees_up_to_novikov a k hmN ha hk D hcand hinv v) e he

/-- Coefficient extraction from a truncated forward-map inverse witness `(F_trunc, cand)` at
`e none ≤ D`. -/
theorem approxMirrorInv_coeff_eq_of_trunc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    {F_trunc cand : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hcand : MvPowerSeries.HasSubst cand)
    (hcand_none : 1 ≤ (cand none).weightedOrder (novikovWeight N m))
    (hF_trunc : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorSubstMap a k hmN v - F_trunc v).weightedOrder (novikovWeight N m))
    (hinv_trunc : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst cand (F_trunc v) -
        MvPowerSeries.X v).weightedOrder (novikovWeight N m))
    (v : MirrorVar N m) {e : MirrorVar N m →₀ ℕ} (he : e none ≤ D) :
    MvPowerSeries.coeff e (mirrorInvSubstMap a k hmN v) = MvPowerSeries.coeff e (cand v) :=
  (approxMirrorInv_le_weightedOrder_sub_iff D).mp
    (approxMirrorInv_agrees_up_to_novikov_of_trunc a k hmN ha hk D hcand hcand_none hF_trunc
      hinv_trunc v) e he

/-- If `cand` agrees with `mirrorInvSubstMap` and `G_trunc` agrees with `G` to Novikov weighted
order $D + 1$, then `subst mirrorInvSubstMap G` and `subst cand G_trunc` agree at `e none ≤ D`. -/
theorem subst_mirrorInvSubstMap_coeff_eq_of_cand_agree {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    {cand : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hcand : MvPowerSeries.HasSubst cand)
    (hagree : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorInvSubstMap a k hmN v - cand v).weightedOrder (novikovWeight N m))
    {G G_trunc : MvPowerSeries (MirrorVar N m) ℂ}
    (hG : ((D + 1 : ℕ) : ℕ∞) ≤ (G - G_trunc).weightedOrder (novikovWeight N m))
    {e : MirrorVar N m →₀ ℕ} (he : e none ≤ D) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G) =
      MvPowerSeries.coeff e (MvPowerSeries.subst cand G_trunc) := by
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hinv_none := one_le_weightedOrder_mirrorInvSubstMap_none a k hmN ha hk
  have hord : ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G -
        MvPowerSeries.subst cand G_trunc).weightedOrder (novikovWeight N m) := by
    rw [show MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G -
          MvPowerSeries.subst cand G_trunc =
        MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (G - G_trunc) +
          (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G_trunc -
            MvPowerSeries.subst cand G_trunc) by rw [MvPowerSeries.subst_sub hhas_inv]; ring]
    exact (le_min (approxMirrorInv_weightedOrder_subst_of_novikov (D + 1) hhas_inv hinv_none hG)
      (weightedOrder_sub_subst_of_agree (D + 1) hhas_inv hcand hagree G_trunc)).trans
      (MvPowerSeries.min_weightedOrder_le_add _)
  exact (approxMirrorInv_le_weightedOrder_sub_iff D).mp hord e he

/-- **B-to-A generating series truncation theorem**: if `cand` left-inverts `mirrorSubstMap` and
`G_trunc` agrees with `G` to Novikov order $D + 1$, then `subst mirrorInvSubstMap G` and
`subst cand G_trunc` agree on all coefficients with `e none ≤ D`. -/
theorem subst_mirrorInvSubstMap_coeff_eq_of_approx {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    {cand : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hcand : MvPowerSeries.HasSubst cand)
    (hinv : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst cand (mirrorSubstMap a k hmN v) -
        MvPowerSeries.X v).weightedOrder (novikovWeight N m))
    {G G_trunc : MvPowerSeries (MirrorVar N m) ℂ}
    (hG : ((D + 1 : ℕ) : ℕ∞) ≤ (G - G_trunc).weightedOrder (novikovWeight N m))
    {e : MirrorVar N m →₀ ℕ} (he : e none ≤ D) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G) =
      MvPowerSeries.coeff e (MvPowerSeries.subst cand G_trunc) :=
  subst_mirrorInvSubstMap_coeff_eq_of_cand_agree a k hmN ha hk D hcand
    (approxMirrorInv_agrees_up_to_novikov a k hmN ha hk D hcand hinv) hG he

/-- **Truncated forward-and-generating-series mirror substitution theorem**: combines a truncated
forward map `F_trunc`, an approximate inverse `cand`, and a truncated B-series `G_trunc`. -/
theorem subst_mirrorInvSubstMap_coeff_eq_of_trunc_approx {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    {F_trunc cand : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hcand : MvPowerSeries.HasSubst cand)
    (hcand_none : 1 ≤ (cand none).weightedOrder (novikovWeight N m))
    (hF_trunc : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorSubstMap a k hmN v - F_trunc v).weightedOrder (novikovWeight N m))
    (hinv_trunc : ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst cand (F_trunc v) -
        MvPowerSeries.X v).weightedOrder (novikovWeight N m))
    {G G_trunc : MvPowerSeries (MirrorVar N m) ℂ}
    (hG : ((D + 1 : ℕ) : ℕ∞) ≤ (G - G_trunc).weightedOrder (novikovWeight N m))
    {e : MirrorVar N m →₀ ℕ} (he : e none ≤ D) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G) =
      MvPowerSeries.coeff e (MvPowerSeries.subst cand G_trunc) :=
  subst_mirrorInvSubstMap_coeff_eq_of_cand_agree a k hmN ha hk D hcand
    (approxMirrorInv_agrees_up_to_novikov_of_trunc a k hmN ha hk D hcand hcand_none hF_trunc
      hinv_trunc) hG he

/-- Substituting coerced multivariate polynomials `(P_cand v : MvPowerSeries σ ℂ)` into a coerced
polynomial `(Q : MvPowerSeries σ ℂ)` coincides with coercing `MvPolynomial.aeval P_cand Q`. -/
theorem approxMirrorInv_subst_coe_eq_coe_aeval {σ : Type*}
    (P_cand : σ → MvPolynomial σ ℂ) (Q : MvPolynomial σ ℂ) :
    MvPowerSeries.subst (fun v ↦ (P_cand v : MvPowerSeries σ ℂ)) (Q : MvPowerSeries σ ℂ) =
      ((MvPolynomial.aeval P_cand Q : MvPolynomial σ ℂ) : MvPowerSeries σ ℂ) := by
  rw [MvPowerSeries.subst_coe]
  induction Q using MvPolynomial.induction_on with
  | C r => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

/-- Any polynomial `Q` factoring as `X none ^ K * R` has vanishing `e`-coefficient for all `e`
with `e none < K`. -/
theorem approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow {N m : ℕ} {K : ℕ}
    {Q R : MvPolynomial (MirrorVar N m) ℂ} (hQR : Q = MvPolynomial.X none ^ K * R)
    {e : MirrorVar N m →₀ ℕ} (he : e none < K) :
    Q.coeff e = 0 := by
  rw [← MvPolynomial.coeff_coe]
  apply coeff_eq_zero_of_novikov_lt (d := K) _ he
  rw [hQR, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X]
  refine le_trans (le_trans ?_ le_self_add) (MvPowerSeries.le_weightedOrder_mul _)
  calc
    (K : ℕ∞) = K • (1 : ℕ∞) := by simp
    _ ≤ K • (MvPowerSeries.X (none : MirrorVar N m) :
          MvPowerSeries (MirrorVar N m) ℂ).weightedOrder (novikovWeight N m) :=
      nsmul_le_nsmul_right one_le_weightedOrder_X_none K
    _ ≤ ((MvPowerSeries.X (none : MirrorVar N m) :
          MvPowerSeries (MirrorVar N m) ℂ) ^ K).weightedOrder (novikovWeight N m) :=
      MvPowerSeries.le_weightedOrder_pow (novikovWeight N m) K

/-- **Finite Taylor truncation of `mirrorNovikovSeries`**: if `P_tail` agrees with
`mirrorCoordTail a k _ ⟨1, _⟩` at all `e` with `e none < D`, then
`X none * ∑ r ∈ range D, (r!⁻¹) • P_tail ^ r` agrees with `mirrorSubstMap a k hmN none` to Novikov
weighted order at least $D + 1$. -/
theorem approxMirrorInv_mirrorNovikov_trunc {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    (P_tail : MvPolynomial (MirrorVar N m) ℂ)
    (htail_agree : ∀ e : MirrorVar N m →₀ ℕ, e none < D →
      MvPowerSeries.coeff e (mirrorCoordTail a k (by omega) ⟨1, by omega⟩) = P_tail.coeff e) :
    ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorSubstMap a k hmN none -
        ((MvPolynomial.X none *
            ∑ r ∈ Finset.range D, MvPolynomial.C ((r.factorial : ℂ)⁻¹) * P_tail ^ r :
              MvPolynomial (MirrorVar N m) ℂ) :
          MvPowerSeries (MirrorVar N m) ℂ)).weightedOrder (novikovWeight N m) := by
  let tail := mirrorCoordTail a k (by omega) ⟨1, by omega⟩
  have htail1 : 1 ≤ tail.weightedOrder (novikovWeight N m) :=
    one_le_weightedOrder_mirrorCoordTail a k (by omega) ha hk ⟨1, by omega⟩
  have hhas_tail : PowerSeries.HasSubst tail :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_mirrorCoordTail a k (by omega) ha hk ⟨1, by omega⟩)
  have hexp_trunc : (D : ℕ∞) ≤
      (mvExp tail - ∑ r ∈ Finset.range D, ((r.factorial : ℂ)⁻¹) • tail ^ r).weightedOrder
        (novikovWeight N m) := by
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
    rw [novikovWeight_eq_none] at he
    change MvPowerSeries.coeff e
      (PowerSeries.subst tail (PowerSeries.exp ℂ) -
        ∑ r ∈ Finset.range D, ((r.factorial : ℂ)⁻¹) • tail ^ r) = 0
    rw [map_sub, PowerSeries.coeff_subst hhas_tail]
    have hsupp : Function.support
        (fun r : ℕ ↦ PowerSeries.coeff r (PowerSeries.exp ℂ) • MvPowerSeries.coeff e (tail ^ r)) ⊆
        ↑(Finset.range D) := by
      intro r hr; rw [Function.mem_support] at hr; rw [Finset.mem_coe, Finset.mem_range]
      by_contra! hge
      have h0 : MvPowerSeries.coeff e (tail ^ r) = 0 := by
        apply coeff_eq_zero_of_novikov_lt (d := r) _ (by omega)
        exact (show (r : ℕ∞) = r • (1 : ℕ∞) by simp).trans_le
          ((nsmul_le_nsmul_right htail1 r).trans (MvPowerSeries.le_weightedOrder_pow _ r))
      rw [h0, smul_zero] at hr; exact hr rfl
    have hcongr : ∀ r ∈ Finset.range D,
        PowerSeries.coeff r (PowerSeries.exp ℂ) • MvPowerSeries.coeff e (tail ^ r) =
          MvPowerSeries.coeff e (((r.factorial : ℂ)⁻¹) • tail ^ r) := fun r _ ↦ by
      simp [PowerSeries.coeff_exp]
    rw [finsum_eq_sum_of_support_subset _ hsupp, map_sum, Finset.sum_congr rfl hcongr, sub_self]
  have htail_ord : (D : ℕ∞) ≤
      (tail - (P_tail : MvPowerSeries (MirrorVar N m) ℂ)).weightedOrder (novikovWeight N m) := by
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
    rw [novikovWeight_eq_none] at he
    rw [map_sub, MvPolynomial.coeff_coe, htail_agree e he, sub_self]
  have hsum_diff : (D : ℕ∞) ≤
      ((∑ r ∈ Finset.range D, ((r.factorial : ℂ)⁻¹) • tail ^ r) -
        (∑ r ∈ Finset.range D,
          ((r.factorial : ℂ)⁻¹) • (P_tail : MvPowerSeries (MirrorVar N m) ℂ) ^ r)).weightedOrder
        (novikovWeight N m) := by
    rw [← Finset.sum_sub_distrib]
    have hsum_ord : ∀ s : Finset ℕ, (D : ℕ∞) ≤
        (∑ r ∈ s, (((r.factorial : ℂ)⁻¹) • tail ^ r -
          ((r.factorial : ℂ)⁻¹) • (P_tail : MvPowerSeries (MirrorVar N m) ℂ) ^ r)).weightedOrder
        (novikovWeight N m) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        rw [Finset.sum_insert hr, ← smul_sub]
        exact (le_min ((weightedOrder_sub_pow_of_agree D htail_ord r).trans
            (MvPowerSeries.le_weightedOrder_smul (novikovWeight N m))) ih).trans
          (MvPowerSeries.min_weightedOrder_le_add _)
    exact hsum_ord (Finset.range D)
  have hcoe_poly :
      ((MvPolynomial.X none *
          ∑ r ∈ Finset.range D, MvPolynomial.C ((r.factorial : ℂ)⁻¹) * P_tail ^ r :
            MvPolynomial (MirrorVar N m) ℂ) : MvPowerSeries (MirrorVar N m) ℂ) =
        MvPowerSeries.X none *
          ∑ r ∈ Finset.range D,
            ((r.factorial : ℂ)⁻¹) • (P_tail : MvPowerSeries (MirrorVar N m) ℂ) ^ r := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_mul,
      MvPolynomial.coe_C, MvPolynomial.coe_pow, MvPowerSeries.smul_eq_C_mul]
  have hnov : mirrorSubstMap a k hmN none = MvPowerSeries.X none * mvExp tail := rfl
  rw [hnov, hcoe_poly, ← mul_sub]
  have hexp_all : (D : ℕ∞) ≤
      (mvExp tail - ∑ r ∈ Finset.range D,
        ((r.factorial : ℂ)⁻¹) • (P_tail : MvPowerSeries (MirrorVar N m) ℂ) ^ r).weightedOrder
        (novikovWeight N m) := by
    rw [show mvExp tail - ∑ r ∈ Finset.range D,
          ((r.factorial : ℂ)⁻¹) • (P_tail : MvPowerSeries (MirrorVar N m) ℂ) ^ r =
        (mvExp tail - ∑ r ∈ Finset.range D, ((r.factorial : ℂ)⁻¹) • tail ^ r) +
          ((∑ r ∈ Finset.range D, ((r.factorial : ℂ)⁻¹) • tail ^ r) -
            ∑ r ∈ Finset.range D,
              ((r.factorial : ℂ)⁻¹) • (P_tail : MvPowerSeries (MirrorVar N m) ℂ) ^ r) by ring]
    exact (le_min hexp_trunc hsum_diff).trans (MvPowerSeries.min_weightedOrder_le_add _)
  refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul _)
  rw [show ((D + 1 : ℕ) : ℕ∞) = 1 + (D : ℕ∞) by push_cast; ring]
  exact add_le_add one_le_weightedOrder_X_none hexp_all

private lemma hasSubst_coe_mvPoly_of_constantCoeff_zero {N m : ℕ}
    {P_cand : MirrorVar N m → MvPolynomial (MirrorVar N m) ℂ}
    (hconst : ∀ v, MvPolynomial.constantCoeff (P_cand v) = 0) :
    MvPowerSeries.HasSubst (fun v ↦ (P_cand v : MvPowerSeries (MirrorVar N m) ℂ)) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, hconst v]

private lemma approxMirrorInv_agrees_of_mvPoly_approx {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    (P_fwd P_cand : MirrorVar N m → MvPolynomial (MirrorVar N m) ℂ)
    (hconst : ∀ v, MvPolynomial.constantCoeff (P_cand v) = 0)
    (hnone : ∀ e : MirrorVar N m →₀ ℕ, e none = 0 → (P_cand none).coeff e = 0)
    (hP_fwd : ∀ (v : MirrorVar N m) (e : MirrorVar N m →₀ ℕ), e none ≤ D →
      MvPowerSeries.coeff e (mirrorSubstMap a k hmN v) = (P_fwd v).coeff e)
    (hinv_poly : ∀ (v : MirrorVar N m) (e : MirrorVar N m →₀ ℕ), e none ≤ D →
      (MvPolynomial.aeval P_cand (P_fwd v) - MvPolynomial.X v).coeff e = 0) :
    ∀ v : MirrorVar N m, ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorInvSubstMap a k hmN v -
        (P_cand v : MvPowerSeries (MirrorVar N m) ℂ)).weightedOrder (novikovWeight N m) := by
  have hcand := hasSubst_coe_mvPoly_of_constantCoeff_zero hconst
  have hcand_none : 1 ≤ (P_cand none : MvPowerSeries (MirrorVar N m) ℂ).weightedOrder
      (novikovWeight N m) := by
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
    rw [novikovWeight_eq_none, Nat.lt_one_iff] at he
    rw [MvPolynomial.coeff_coe, hnone e he]
  have hF_trunc : ∀ w, ((D + 1 : ℕ) : ℕ∞) ≤
      (mirrorSubstMap a k hmN w -
        (P_fwd w : MvPowerSeries (MirrorVar N m) ℂ)).weightedOrder (novikovWeight N m) := fun w ↦ by
    rw [approxMirrorInv_le_weightedOrder_sub_iff]
    intro e' he'; rw [MvPolynomial.coeff_coe]; exact hP_fwd w e' he'
  have hinv_trunc : ∀ w, ((D + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst (fun s ↦ (P_cand s : MvPowerSeries (MirrorVar N m) ℂ))
          (P_fwd w : MvPowerSeries (MirrorVar N m) ℂ) -
        MvPowerSeries.X w).weightedOrder (novikovWeight N m) := fun w ↦ by
    rw [approxMirrorInv_subst_coe_eq_coe_aeval]
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e' he' ↦ ?_
    rw [novikovWeight_eq_none] at he'
    have hsub : ((MvPolynomial.aeval P_cand (P_fwd w) : MvPolynomial (MirrorVar N m) ℂ) :
          MvPowerSeries (MirrorVar N m) ℂ) - MvPowerSeries.X w =
        ((MvPolynomial.aeval P_cand (P_fwd w) - MvPolynomial.X w :
          MvPolynomial (MirrorVar N m) ℂ) : MvPowerSeries (MirrorVar N m) ℂ) := by
      rw [← MvPolynomial.coe_X]
      exact (map_sub MvPolynomial.coeToMvPowerSeries.ringHom _ _).symm
    rw [hsub, MvPolynomial.coeff_coe]
    exact hinv_poly w e' (by omega)
  exact approxMirrorInv_agrees_up_to_novikov_of_trunc a k hmN ha hk D hcand hcand_none
    hF_trunc hinv_trunc

/-- **Polynomial inverse-mirror coefficient theorem**: if `P_fwd` agrees with `mirrorSubstMap` at
`e none ≤ D` and `P_cand` satisfies `(aeval P_cand (P_fwd v) - X v).coeff e = 0` at `e none ≤ D`,
then `mirrorInvSubstMap` has coefficients equal to `P_cand` at all `e none ≤ D`. -/
theorem approxMirrorInv_coeff_eq_of_mvPoly_approx {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    (P_fwd P_cand : MirrorVar N m → MvPolynomial (MirrorVar N m) ℂ)
    (hconst : ∀ v, MvPolynomial.constantCoeff (P_cand v) = 0)
    (hnone : ∀ e : MirrorVar N m →₀ ℕ, e none = 0 → (P_cand none).coeff e = 0)
    (hP_fwd : ∀ (v : MirrorVar N m) (e : MirrorVar N m →₀ ℕ), e none ≤ D →
      MvPowerSeries.coeff e (mirrorSubstMap a k hmN v) = (P_fwd v).coeff e)
    (hinv_poly : ∀ (v : MirrorVar N m) (e : MirrorVar N m →₀ ℕ), e none ≤ D →
      (MvPolynomial.aeval P_cand (P_fwd v) - MvPolynomial.X v).coeff e = 0)
    (v : MirrorVar N m) {e : MirrorVar N m →₀ ℕ} (he : e none ≤ D) :
    MvPowerSeries.coeff e (mirrorInvSubstMap a k hmN v) = (P_cand v).coeff e := by
  rw [← MvPolynomial.coeff_coe]
  exact (approxMirrorInv_le_weightedOrder_sub_iff D).mp
    (approxMirrorInv_agrees_of_mvPoly_approx a k hmN ha hk D P_fwd P_cand hconst hnone
      hP_fwd hinv_poly v) e he

/-- **Polynomial witness theorem for B-to-A mirror substitution**: reduces
`coeff e (subst (mirrorInvSubstMap a k hmN) G)` for `e none ≤ D` directly to
`(MvPolynomial.aeval P_cand P_B).coeff e` whenever `P_fwd`, `P_cand`, and `P_B` satisfy the finite
Novikov-order polynomial truncation conditions. -/
theorem subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_approx {N m : ℕ} (a : Fin N → ℕ)
    (k : Fin m → ℕ) (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    (P_fwd P_cand : MirrorVar N m → MvPolynomial (MirrorVar N m) ℂ)
    {G : MvPowerSeries (MirrorVar N m) ℂ} (P_B : MvPolynomial (MirrorVar N m) ℂ)
    (hconst : ∀ v, MvPolynomial.constantCoeff (P_cand v) = 0)
    (hnone : ∀ e : MirrorVar N m →₀ ℕ, e none = 0 → (P_cand none).coeff e = 0)
    (hP_fwd : ∀ (v : MirrorVar N m) (e : MirrorVar N m →₀ ℕ), e none ≤ D →
      MvPowerSeries.coeff e (mirrorSubstMap a k hmN v) = (P_fwd v).coeff e)
    (hinv_poly : ∀ (v : MirrorVar N m) (e : MirrorVar N m →₀ ℕ), e none ≤ D →
      (MvPolynomial.aeval P_cand (P_fwd v) - MvPolynomial.X v).coeff e = 0)
    (hP_B : ∀ e : MirrorVar N m →₀ ℕ, e none ≤ D → MvPowerSeries.coeff e G = P_B.coeff e)
    {e : MirrorVar N m →₀ ℕ} (he : e none ≤ D) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G) =
      (MvPolynomial.aeval P_cand P_B).coeff e := by
  have hcand := hasSubst_coe_mvPoly_of_constantCoeff_zero hconst
  have hagree := approxMirrorInv_agrees_of_mvPoly_approx a k hmN ha hk D P_fwd P_cand
    hconst hnone hP_fwd hinv_poly
  have hG_trunc : ((D + 1 : ℕ) : ℕ∞) ≤
      (G - (P_B : MvPowerSeries (MirrorVar N m) ℂ)).weightedOrder (novikovWeight N m) := by
    rw [approxMirrorInv_le_weightedOrder_sub_iff]
    intro e' he'; rw [MvPolynomial.coeff_coe]; exact hP_B e' he'
  rw [subst_mirrorInvSubstMap_coeff_eq_of_cand_agree a k hmN ha hk D hcand hagree hG_trunc he,
    approxMirrorInv_subst_coe_eq_coe_aeval, MvPolynomial.coeff_coe]

/-- **Factorization witness theorem for B-to-A mirror substitution**: reduces
`coeff e (subst (mirrorInvSubstMap a k hmN) G)` to `(aeval P_cand P_B).coeff e` via explicit
`X none ^ (D + 1) * R v` polynomial remainders. -/
theorem subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_dvd {N m : ℕ} (a : Fin N → ℕ)
    (k : Fin m → ℕ) (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (D : ℕ)
    (P_fwd P_cand : MirrorVar N m → MvPolynomial (MirrorVar N m) ℂ)
    (P_q : MvPolynomial (MirrorVar N m) ℂ)
    (R : MirrorVar N m → MvPolynomial (MirrorVar N m) ℂ)
    {G : MvPowerSeries (MirrorVar N m) ℂ} (P_B : MvPolynomial (MirrorVar N m) ℂ)
    (hPq : P_cand none = MvPolynomial.X none * P_q)
    (hconst_some : ∀ p : Fin (N - m), MvPolynomial.constantCoeff (P_cand (some p)) = 0)
    (hP_fwd : ∀ (v : MirrorVar N m) (e : MirrorVar N m →₀ ℕ), e none ≤ D →
      MvPowerSeries.coeff e (mirrorSubstMap a k hmN v) = (P_fwd v).coeff e)
    (hR : ∀ v : MirrorVar N m,
      MvPolynomial.aeval P_cand (P_fwd v) - MvPolynomial.X v =
        MvPolynomial.X none ^ (D + 1) * R v)
    (hP_B : ∀ e : MirrorVar N m →₀ ℕ, e none ≤ D → MvPowerSeries.coeff e G = P_B.coeff e)
    {e : MirrorVar N m →₀ ℕ} (he : e none ≤ D) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) G) =
      (MvPolynomial.aeval P_cand P_B).coeff e := by
  refine subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_approx a k hmN ha hk D P_fwd P_cand P_B
    ?_ ?_ hP_fwd ?_ hP_B he
  · rintro (_ | p)
    · simp [hPq]
    · exact hconst_some p
  · intro e' he'
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow
      (show P_cand none = MvPolynomial.X none ^ 1 * P_q by rw [pow_one, hPq]) (by omega)
  · intro w e' he'
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow (hR w) (by omega)

end

end MirrorTruncation

/-! ### 2. Complete Partition Catalogs for Degrees $d = 1, 2, 3$ -/

section LowDegreePartitions

private lemma list_eq_of_coe_eq_of_pairwise_le :
    ∀ {l₁ l₂ : List ℕ},
      (↑l₁ : Multiset ℕ) = (↑l₂ : Multiset ℕ) →
      l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => absurd h.symm (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp)
  | a :: l₁, b :: l₂, h, h₁, h₂ => by
      rw [List.pairwise_cons] at h₁ h₂
      have ha_mem : a ∈ b :: l₂ := by rw [← Multiset.mem_coe, ← h]; simp
      have hb_mem : b ∈ a :: l₁ := by rw [← Multiset.mem_coe, h]; simp
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha₂
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb₁
          · rfl
          · exact le_antisymm (h₁.1 b hb₁) (h₂.1 a ha₂)
      subst hab
      exact congrArg (a :: ·)
        (list_eq_of_coe_eq_of_pairwise_le ((Multiset.cons_inj_right a).mp h) h₁.2 h₂.2)

private lemma partitionParts_eq_of_coe {d : ℕ} (σ : Nat.Partition d) {l : List ℕ}
    (hcoe : (↑l : Multiset ℕ) = σ.parts) (hsort : l.Pairwise (· ≤ ·)) :
    partitionParts σ = l :=
  list_eq_of_coe_eq_of_pairwise_le ((coe_partitionParts σ).trans hcoe.symm)
    (partitionParts_pairwise_le σ) hsort

private lemma partition_eq_of_partitionParts_eq {d : ℕ} {σ τ : Nat.Partition d}
    (h : partitionParts σ = partitionParts τ) : σ = τ := by
  ext1; rw [← coe_partitionParts σ, ← coe_partitionParts τ, h]

/-- Two-part partition $(1, 1) \in P_2$. -/
def part11 : Nat.Partition 2 := Nat.Partition.ofSums 2 {1, 1} rfl

theorem part11_def : part11 = Nat.Partition.ofSums 2 {1, 1} rfl := rfl

/-- Two-part partition $(1, 2) \in P_3$. -/
def part12 : Nat.Partition 3 := Nat.Partition.ofSums 3 {1, 2} rfl

theorem part12_def : part12 = Nat.Partition.ofSums 3 {1, 2} rfl := rfl

/-- Three-part partition $(1, 1, 1) \in P_3$. -/
def part111 : Nat.Partition 3 := Nat.Partition.ofSums 3 {1, 1, 1} rfl

theorem part111_def : part111 = Nat.Partition.ofSums 3 {1, 1, 1} rfl := rfl

/-- Sorted part list of `Nat.Partition.indiscrete d` ($d \ge 1$) equals `[d]`. -/
@[simp, grind =]
theorem partitionParts_indiscrete {d : ℕ} (hd : 1 ≤ d) :
    partitionParts (Nat.Partition.indiscrete d) = [d] :=
  partitionParts_eq_of_coe _ (by simp [Nat.Partition.indiscrete_parts (by omega : d ≠ 0)])
    (by simp)

/-- Length of `Nat.Partition.indiscrete d` ($d \ge 1$) equals $1$. -/
@[simp, grind =]
theorem partitionLen_indiscrete {d : ℕ} (hd : 1 ≤ d) :
    partitionLen (Nat.Partition.indiscrete d) = 1 := by
  rw [partitionLen_def]; simp [Nat.Partition.indiscrete_parts (by omega : d ≠ 0)]

@[simp, grind =]
theorem part11_parts : part11.parts = {1, 1} := by simp [part11]

@[simp, grind =]
theorem part11_partitionParts : partitionParts part11 = [1, 1] :=
  partitionParts_eq_of_coe part11 (by rw [part11_parts]; rfl) (by simp)

@[simp, grind =]
theorem part11_partitionLen : partitionLen part11 = 2 := by
  rw [← length_partitionParts, part11_partitionParts]; rfl

@[simp, grind =]
theorem part11_partitionSym : partitionSym part11 = 1 / 2 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [partitionSym_def, part11_partitionLen, hIcc]
  simp [partitionMul_def, part11_parts]

theorem part11_ne_indiscrete : part11 ≠ Nat.Partition.indiscrete 2 := by
  intro h; have hp := congrArg partitionParts h
  rw [part11_partitionParts, partitionParts_indiscrete (by decide)] at hp; simp at hp

theorem univ_partition_indiscrete_ne_part11 : Nat.Partition.indiscrete 2 ≠ part11 :=
  part11_ne_indiscrete.symm

@[simp, grind =]
theorem part12_parts : part12.parts = {1, 2} := by simp [part12]

@[simp, grind =]
theorem part12_partitionParts : partitionParts part12 = [1, 2] :=
  partitionParts_eq_of_coe part12 (by rw [part12_parts]; rfl) (by simp)

@[simp, grind =]
theorem part12_partitionLen : partitionLen part12 = 2 := by
  rw [← length_partitionParts, part12_partitionParts]; rfl

@[simp, grind =]
theorem part12_partitionSym : partitionSym part12 = 1 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [partitionSym_def, part12_partitionLen, hIcc]
  simp [partitionMul_def, part12_parts]

theorem part12_ne_indiscrete : part12 ≠ Nat.Partition.indiscrete 3 := by
  intro h; have hp := congrArg partitionParts h
  rw [part12_partitionParts, partitionParts_indiscrete (by decide)] at hp; simp at hp

theorem univ_partition_indiscrete_ne_part12 : Nat.Partition.indiscrete 3 ≠ part12 :=
  part12_ne_indiscrete.symm

@[simp, grind =]
theorem part111_parts : part111.parts = {1, 1, 1} := by simp [part111]

@[simp, grind =]
theorem part111_partitionParts : partitionParts part111 = [1, 1, 1] :=
  partitionParts_eq_of_coe part111 (by rw [part111_parts]; rfl) (by simp)

@[simp, grind =]
theorem part111_partitionLen : partitionLen part111 = 3 := by
  rw [← length_partitionParts, part111_partitionParts]; rfl

@[simp, grind =]
theorem part111_partitionSym : partitionSym part111 = 1 / 3 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [partitionSym_def, part111_partitionLen, hIcc]
  simp [partitionMul_def, part111_parts]; norm_num

theorem part111_ne_indiscrete : part111 ≠ Nat.Partition.indiscrete 3 := by
  intro h; have hp := congrArg partitionParts h
  rw [part111_partitionParts, partitionParts_indiscrete (by decide)] at hp; simp at hp

theorem univ_partition_indiscrete_ne_part111 : Nat.Partition.indiscrete 3 ≠ part111 :=
  part111_ne_indiscrete.symm

theorem part12_ne_part111 : part12 ≠ part111 := by
  intro h; have hp := congrArg partitionParts h
  rw [part12_partitionParts, part111_partitionParts] at hp; simp at hp

theorem part111_ne_part12 : part111 ≠ part12 := part12_ne_part111.symm

/-- Exhaustive enumeration of `Nat.Partition 1`: the unique partition of $1$ is `(1)`. -/
theorem univ_partition_one :
    (Finset.univ : Finset (Nat.Partition 1)) = {Nat.Partition.indiscrete 1} := by
  ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Subsingleton.elim σ (Nat.Partition.indiscrete 1)

/-- Finite sum over `Nat.Partition 1` evaluates at `Nat.Partition.indiscrete 1`. -/
theorem sum_partition_one {M : Type*} [AddCommMonoid M] (f : Nat.Partition 1 → M) :
    (∑ σ : Nat.Partition 1, f σ) = f (Nat.Partition.indiscrete 1) := by
  rw [univ_partition_one, Finset.sum_singleton]

/-- Exhaustive enumeration of `Nat.Partition 2`: the partitions of $2$ are `(2)` and `(1, 1)`. -/
theorem univ_partition_two :
    (Finset.univ : Finset (Nat.Partition 2)) = {Nat.Partition.indiscrete 2, part11} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum := sum_partitionParts σ
  rcases h : partitionParts σ with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · rw [h] at hsum; simp at hsum
  · left; apply partition_eq_of_partitionParts_eq
    rw [h, partitionParts_indiscrete (by decide)]; rw [h] at hsum; simp at hsum; simp [hsum]
  · right; apply partition_eq_of_partitionParts_eq
    have hx : 0 < x := pos_of_mem_partitionParts σ (by simp [h])
    have hy : 0 < y := pos_of_mem_partitionParts σ (by simp [h])
    rw [h] at hsum; simp at hsum
    rw [h, part11_partitionParts, show x = 1 by omega, show y = 1 by omega]
  · exfalso
    have hx : 0 < x := pos_of_mem_partitionParts σ (by simp [h])
    have hy : 0 < y := pos_of_mem_partitionParts σ (by simp [h])
    have hz : 0 < z := pos_of_mem_partitionParts σ (by simp [h])
    rw [h] at hsum; simp at hsum; omega

/-- Finite sum over `Nat.Partition 2` unfolds into `f (indiscrete 2) + f part11`. -/
theorem sum_partition_two {M : Type*} [AddCommMonoid M] (f : Nat.Partition 2 → M) :
    (∑ σ : Nat.Partition 2, f σ) = f (Nat.Partition.indiscrete 2) + f part11 := by
  rw [univ_partition_two, Finset.sum_pair univ_partition_indiscrete_ne_part11]

/-- Exhaustive enumeration of `Nat.Partition 3`: the partitions of $3$ are `(3)`, `(1, 2)`, and
`(1, 1, 1)`. -/
theorem univ_partition_three :
    (Finset.univ : Finset (Nat.Partition 3)) = {Nat.Partition.indiscrete 3, part12, part111} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum := sum_partitionParts σ
  have hpair := partitionParts_pairwise_le σ
  rcases h : partitionParts σ with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩
  · rw [h] at hsum; simp at hsum
  · left; apply partition_eq_of_partitionParts_eq
    rw [h, partitionParts_indiscrete (by decide)]; rw [h] at hsum; simp at hsum; simp [hsum]
  · right; left; apply partition_eq_of_partitionParts_eq
    have hx : 0 < x := pos_of_mem_partitionParts σ (by simp [h])
    have hy : 0 < y := pos_of_mem_partitionParts σ (by simp [h])
    rw [h] at hsum hpair
    simp only [List.sum_cons, List.sum_nil, add_zero, List.pairwise_cons, List.mem_singleton,
      forall_eq, List.Pairwise.nil, and_true] at hsum hpair
    rw [h, part12_partitionParts, show x = 1 by omega, show y = 2 by omega]
  · right; right; apply partition_eq_of_partitionParts_eq
    have hx : 0 < x := pos_of_mem_partitionParts σ (by simp [h])
    have hy : 0 < y := pos_of_mem_partitionParts σ (by simp [h])
    have hz : 0 < z := pos_of_mem_partitionParts σ (by simp [h])
    rw [h] at hsum; simp at hsum
    rw [h, part111_partitionParts, show x = 1 by omega, show y = 1 by omega, show z = 1 by omega]
  · exfalso
    have hx : 0 < x := pos_of_mem_partitionParts σ (by simp [h])
    have hy : 0 < y := pos_of_mem_partitionParts σ (by simp [h])
    have hz : 0 < z := pos_of_mem_partitionParts σ (by simp [h])
    have hw : 0 < w := pos_of_mem_partitionParts σ (by simp [h])
    rw [h] at hsum; simp at hsum; omega

/-- Finite sum over `Nat.Partition 3` unfolds into `f (indiscrete 3) + f part12 + f part111`. -/
theorem sum_partition_three {M : Type*} [AddCommMonoid M] (f : Nat.Partition 3 → M) :
    (∑ σ : Nat.Partition 3, f σ) =
      f (Nat.Partition.indiscrete 3) + f part12 + f part111 := by
  rw [univ_partition_three]
  have h1 : Nat.Partition.indiscrete 3 ∉ ({part12, part111} : Finset (Nat.Partition 3)) := by
    simp [univ_partition_indiscrete_ne_part12, univ_partition_indiscrete_ne_part111]
  rw [Finset.sum_insert h1, Finset.sum_pair part12_ne_part111, add_assoc]

end LowDegreePartitions

/-! ### 3. Star-Arm Cast Elimination and Homogeneity Terminal-Variable Residue Reductions -/

section LowDegreeResidueReductions

noncomputable section

private lemma fin_cons_vec1 (z₀ z₁ : ℂ) :
    Fin.cons z₀ (fun _ : Fin 1 ↦ z₁) = ![z₀, z₁] := by
  funext i; fin_cases i <;> rfl

private lemma fin_cons_vec2 (z₀ z₁ z₂ : ℂ) :
    Fin.cons z₀ ![z₁, z₂] = ![z₀, z₁, z₂] := by
  funext i; fin_cases i <;> rfl

private lemma residue_fin1_homog_neg_one {G : (Fin 1 → ℂ) → ℂ}
    (hG : IsComplexHomogeneous (-1) G) :
    TauCeti.Contour.residue (fun z : ℂ ↦ G (fun _ ↦ z)) 0 = G (fun _ ↦ 1) :=
  residue_zero_of_homog_neg_one fun c hc ↦ by simpa [zpow_neg_one] using hG c hc (fun _ ↦ 1)

/-- Transport identity eliminating `cast (congrArg ArmVars hdims.symm)` inside `armChainFactor`. -/
theorem seqArmsResidue_singleton_cast_armChainFactor {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    {dims dims' : List ℕ} (hdims : dims = dims') (z₀ : ℂ) (zs : ArmVars dims') :
    armChainFactor a k dims z₀ (cast (congrArg ArmVars hdims.symm) zs) =
      armChainFactor a k dims' z₀ zs := by subst hdims; rfl

/-- Transport identity eliminating `cast (congrArg ArmVars hdims.symm)` inside
`armEdgePolyWSum`. -/
theorem seqArmsResidue_singleton_cast_armEdgePolyWSum (p : ℕ)
    {dims dims' : List ℕ} (hdims : dims = dims') (z₀ : ℂ) (zs : ArmVars dims') :
    armEdgePolyWSum p z₀ (cast (congrArg ArmVars hdims.symm) zs) =
      armEdgePolyWSum p z₀ zs := by subst hdims; rfl

/-- Cast-free reduction of `seqArmsResidue dims F` for any single-arm list `dims = [d]` to
`seqChainResidue d 0`. -/
theorem seqArmsResidue_singleton {dims : List ℕ} {d : ℕ} (hdims : dims = [d])
    (F : ArmVars dims → ℂ) :
    seqArmsResidue dims F =
      seqChainResidue d 0 (fun z : Fin d → ℂ ↦
        F (cast (congrArg ArmVars hdims.symm) (armVarsCons z armVarsNil))) := by
  subst hdims; rw [seqArmsResidue_cons, seqArmsResidue_nil]; rfl

/-- Cast-free reduction of `seqArmsResidue dims F` for `dims = [1]` to a single contour residue at
`0` over `ℂ`. -/
theorem seqArmsResidue_singleton_one {dims : List ℕ} (hdims : dims = [1])
    (F : ArmVars dims → ℂ) :
    seqArmsResidue dims F =
      TauCeti.Contour.residue (fun z : ℂ ↦
        F (cast (congrArg ArmVars hdims.symm) (armVarsCons (fun _ ↦ z) armVarsNil))) 0 := by
  rw [seqArmsResidue_singleton hdims, seqChainResidue_one]

/-- Homogeneity reduction of `seqArmsResidue dims F` for `dims = [1]`: if `F` has complex scaling
degree `-1`, the single arm residue evaluates directly at `z = 1`. -/
theorem seqArmsResidue_singleton_one_homog_neg_one {dims : List ℕ} (hdims : dims = [1])
    {F : ArmVars dims → ℂ}
    (hF : ∀ c : ℂ, c ≠ 0 → ∀ zs : ArmVars dims, F (fun i j ↦ c * zs i j) = c ^ (-1 : ℤ) * F zs) :
    seqArmsResidue dims F =
      F (cast (congrArg ArmVars hdims.symm) (armVarsCons (fun _ ↦ 1) armVarsNil)) := by
  subst hdims
  rw [seqArmsResidue_singleton_one rfl]
  dsimp only [cast_eq]
  refine residue_fin1_homog_neg_one (G := fun z : Fin 1 → ℂ ↦ F (armVarsCons z armVarsNil))
    fun c hc z ↦ ?_
  have hcons : armVarsCons (fun j : Fin 1 ↦ c * z j) armVarsNil =
      fun i j ↦ c * (armVarsCons z armVarsNil) i j := by funext i j; fin_cases i; rfl
  dsimp only; rw [hcons, hF c hc]

private lemma armChainFactor_eq {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (dims : List ℕ)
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
            (∏ l : Fin m,
              polyE (k l) (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)) /
              (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
                (2 * zs i ⟨j.val, by omega⟩ -
                  armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
                ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)) := rfl

/-- Flat evaluation of `armChainFactor` on `dims = [1]`. -/
theorem seqArmsResidue_singleton_armChainFactor_one {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    {dims : List ℕ} (hdims : dims = [1]) (z₀ z₁ : ℂ) :
    armChainFactor a k dims z₀
        (cast (congrArg ArmVars hdims.symm) (armVarsCons (fun _ ↦ z₁) armVarsNil)) =
      (1 / z₁ ^ N) * ((∏ l : Fin m, polyE (k l) z₀ z₁) / (polyQ a z₀ z₁ * (z₁ - z₀))) := by
  subst hdims; dsimp only [cast_eq]; rw [armChainFactor_eq]; simp

/-- Flat evaluation of `armChainFactor` on a single arm `dims = [2]`. -/
theorem seqArmsResidue_singleton_armChainFactor_two {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    {dims : List ℕ} (hdims : dims = [2]) (z₀ : ℂ) (z : Fin 2 → ℂ) :
    armChainFactor a k dims z₀
        (cast (congrArg ArmVars hdims.symm) (armVarsCons z armVarsNil)) =
      ((1 / (z 0) ^ N) * (1 / (z 1) ^ N)) *
        ((∏ l : Fin m, polyE (k l) z₀ (z 0)) / (polyQ a z₀ (z 0) * (z 0 - z₀))) *
        ((∏ l : Fin m, polyE (k l) (z 0) (z 1)) /
          (polyQ a (z 0) (z 1) * (2 * z 0 - z₀ - z 1) * ∏ l : Fin m, (k l : ℂ) * z 0)) := by
  subst hdims; dsimp only [cast_eq]; rw [armChainFactor_eq]
  simp only [List.length_singleton, Fin.prod_univ_one]
  dsimp only [Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero, Nat.reduceSub]
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Nat.zero_lt_succ, ↓reduceDIte]
  rfl

/-- Cast-free reduction of `seqArmsResidue dims F` for `dims = [1, 1]` (partition `part11`) to two
iterated univariate contour residues at `0`. -/
theorem seqArmsResidue_pair_one_one {dims : List ℕ} (hdims : dims = [1, 1])
    (F : ArmVars dims → ℂ) :
    seqArmsResidue dims F =
      TauCeti.Contour.residue (fun z₂ : ℂ ↦
        TauCeti.Contour.residue (fun z₁ : ℂ ↦
          F (cast (congrArg ArmVars hdims.symm)
            (armVarsCons (fun _ ↦ z₁) (armVarsCons (fun _ ↦ z₂) armVarsNil)))) 0) 0 := by
  subst hdims; rw [seqArmsResidue_cons, seqArmsResidue_cons, seqArmsResidue_nil]
  simp only [seqChainResidue_one]; rfl

/-- Homogeneity reduction of `seqArmsResidue dims F` for `dims = [1, 1]`: if `F` has complex
scaling degree `-2`, the outer arm variable `z₂` is eliminated at `z₂ = 1`. -/
theorem seqArmsResidue_pair_one_one_homog_neg_two {dims : List ℕ} (hdims : dims = [1, 1])
    {F : ArmVars dims → ℂ}
    (hF : ∀ c : ℂ, c ≠ 0 → ∀ zs : ArmVars dims, F (fun i j ↦ c * zs i j) = c ^ (-2 : ℤ) * F zs) :
    seqArmsResidue dims F =
      TauCeti.Contour.residue (fun z₁ : ℂ ↦
        F (cast (congrArg ArmVars hdims.symm)
          (armVarsCons (fun _ ↦ z₁) (armVarsCons (fun _ ↦ 1) armVarsNil)))) 0 := by
  subst hdims; rw [seqArmsResidue_pair_one_one rfl]; dsimp only [cast_eq]
  let F₂ : (Fin 2 → ℂ) → ℂ := fun v ↦
    F (armVarsCons (fun _ ↦ v 0) (armVarsCons (fun _ ↦ v 1) armVarsNil))
  have hF₂ : IsComplexHomogeneous (-2) F₂ := fun c hc v ↦ by
    have hcons : armVarsCons (fun _ : Fin 1 ↦ c * v 0)
          (armVarsCons (fun _ : Fin 1 ↦ c * v 1) armVarsNil) =
        fun i j ↦ c * (armVarsCons (fun _ ↦ v 0)
          (armVarsCons (fun _ ↦ v 1) armVarsNil)) i j := by funext i j; fin_cases i <;> rfl
    dsimp only [F₂]; rw [hcons, hF c hc]
  exact residue_fin1_homog_neg_one (hF₂.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring)

/-- Cast-free reduction of `seqArmsResidue dims F` for `dims = [1, 2]` (partition `part12`) to
`seqChainResidue 2 0` composed with a univariate residue at `0`. -/
theorem seqArmsResidue_pair_one_two {dims : List ℕ} (hdims : dims = [1, 2])
    (F : ArmVars dims → ℂ) :
    seqArmsResidue dims F =
      seqChainResidue 2 0 (fun z₂ : Fin 2 → ℂ ↦
        TauCeti.Contour.residue (fun z₁ : ℂ ↦
          F (cast (congrArg ArmVars hdims.symm)
            (armVarsCons (fun _ ↦ z₁) (armVarsCons z₂ armVarsNil)))) 0) := by
  subst hdims; rw [seqArmsResidue_cons, seqArmsResidue_cons, seqArmsResidue_nil]
  simp only [seqChainResidue_one]; rfl

/-- Cast-free reduction of `seqArmsResidue dims F` for `dims = [1, 1, 1]` (partition `part111`) to
three iterated univariate contour residues at `0`. -/
theorem seqArmsResidue_triple_one_one_one {dims : List ℕ} (hdims : dims = [1, 1, 1])
    (F : ArmVars dims → ℂ) :
    seqArmsResidue dims F =
      TauCeti.Contour.residue (fun z₃ : ℂ ↦
        TauCeti.Contour.residue (fun z₂ : ℂ ↦
          TauCeti.Contour.residue (fun z₁ : ℂ ↦
            F (cast (congrArg ArmVars hdims.symm)
              (armVarsCons (fun _ ↦ z₁)
                (armVarsCons (fun _ ↦ z₂) (armVarsCons (fun _ ↦ z₃) armVarsNil))))) 0) 0) 0 := by
  subst hdims
  rw [seqArmsResidue_cons, seqArmsResidue_cons, seqArmsResidue_cons, seqArmsResidue_nil]
  simp only [seqChainResidue_one]; rfl

/-- Homogeneity reduction of `seqArmsResidue dims F` for `dims = [1, 1, 1]`: if `F` has complex
scaling degree `-3`, the terminal arm variable `z₃` is eliminated at `z₃ = 1`. -/
theorem seqArmsResidue_triple_one_one_one_homog_neg_three {dims : List ℕ}
    (hdims : dims = [1, 1, 1]) {F : ArmVars dims → ℂ}
    (hF : ∀ c : ℂ, c ≠ 0 → ∀ zs : ArmVars dims, F (fun i j ↦ c * zs i j) = c ^ (-3 : ℤ) * F zs) :
    seqArmsResidue dims F =
      TauCeti.Contour.residue (fun z₂ : ℂ ↦
        TauCeti.Contour.residue (fun z₁ : ℂ ↦
          F (cast (congrArg ArmVars hdims.symm)
            (armVarsCons (fun _ ↦ z₁)
              (armVarsCons (fun _ ↦ z₂) (armVarsCons (fun _ ↦ 1) armVarsNil))))) 0) 0 := by
  subst hdims; rw [seqArmsResidue_triple_one_one_one rfl]; dsimp only [cast_eq]
  let F₃ : (Fin 3 → ℂ) → ℂ := fun v ↦
    F (armVarsCons (fun _ ↦ v 0)
      (armVarsCons (fun _ ↦ v 1) (armVarsCons (fun _ ↦ v 2) armVarsNil)))
  have hF₃ : IsComplexHomogeneous (-3) F₃ := fun c hc v ↦ by
    have hcons : armVarsCons (fun _ : Fin 1 ↦ c * v 0)
          (armVarsCons (fun _ : Fin 1 ↦ c * v 1)
            (armVarsCons (fun _ : Fin 1 ↦ c * v 2) armVarsNil)) =
        fun i j ↦ c * (armVarsCons (fun _ ↦ v 0)
          (armVarsCons (fun _ ↦ v 1) (armVarsCons (fun _ ↦ v 2) armVarsNil))) i j := by
      funext i j; fin_cases i <;> rfl
    dsimp only [F₃]; rw [hcons, hF c hc]
  have hG₂ := hF₃.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
  exact residue_fin1_homog_neg_one (hG₂.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring)

/-- **Degree-$2$ chain residue reduction with general offset $r$**: if `F` on `Fin 2 → ℂ` has
complex scaling degree `-2`, then `seqChainResidue 2 r F` reduces to univariate residues at `0`
and `(r + 1) / (r + 2)` with the terminal variable specialized to `1`. -/
theorem seqChainResidue_two_r_homog_neg_two (r : ℕ) {F : (Fin 2 → ℂ) → ℂ}
    (hF : IsComplexHomogeneous (-2) F) :
    seqChainResidue 2 r F =
      TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, 1]) 0 +
        TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, 1]) (((r : ℂ) + 1) / ((r : ℂ) + 2)) := by
  rw [seqChainResidue_add_two, seqChainResidue_one, seqChainResidue_one]
  have hG₁ := hF.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
  have hG₂ := hF.residue_linearPole
    (L := fun zs ↦ (((r : ℂ) + 1) / ((r : ℂ) + 2)) * zs 0) fun _ _ ↦ by ring
  rw [residue_fin1_homog_neg_one hG₁, residue_fin1_homog_neg_one hG₂]
  simp only [fin_cons_vec1, mul_one]

/-- **Degree-$2$ chain residue reduction (`r = 0`)**: if `F` on `Fin 2 → ℂ` has complex scaling
degree `-2`, then `seqChainResidue 2 0 F` equals the sum of univariate residues of `z₀ ↦ F ![z₀, 1]`
at `z₀ = 0` and `z₀ = 1 / 2`. -/
theorem seqChainResidue_two_homog_neg_two {F : (Fin 2 → ℂ) → ℂ}
    (hF : IsComplexHomogeneous (-2) F) :
    seqChainResidue 2 0 F =
      TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, 1]) 0 +
        TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, 1]) (1 / 2) := by
  rw [seqChainResidue_two_r_homog_neg_two 0 hF]; norm_num

/-- Homogeneity reduction of `seqArmsResidue dims F` for `dims = [1, 2]` (partition `part12`):
if `F` has complex scaling degree `-3`, the terminal variable on the length-$2$ arm is eliminated
at `1`, leaving two two-step univariate residue branches (`u = 0` and `u = 1 / 2`). -/
theorem seqArmsResidue_pair_one_two_homog_neg_three {dims : List ℕ} (hdims : dims = [1, 2])
    {F : ArmVars dims → ℂ}
    (hF : ∀ c : ℂ, c ≠ 0 → ∀ zs : ArmVars dims, F (fun i j ↦ c * zs i j) = c ^ (-3 : ℤ) * F zs) :
    seqArmsResidue dims F =
      TauCeti.Contour.residue (fun u : ℂ ↦
        TauCeti.Contour.residue (fun z₁ : ℂ ↦
          F (cast (congrArg ArmVars hdims.symm)
            (armVarsCons (fun _ ↦ z₁) (armVarsCons ![u, 1] armVarsNil)))) 0) 0 +
      TauCeti.Contour.residue (fun u : ℂ ↦
        TauCeti.Contour.residue (fun z₁ : ℂ ↦
          F (cast (congrArg ArmVars hdims.symm)
            (armVarsCons (fun _ ↦ z₁) (armVarsCons ![u, 1] armVarsNil)))) 0) (1 / 2) := by
  subst hdims; rw [seqArmsResidue_pair_one_two rfl]; dsimp only [cast_eq]
  let F₃ : (Fin 3 → ℂ) → ℂ := fun v ↦
    F (armVarsCons (fun _ ↦ v 0) (armVarsCons (fun j ↦ v j.succ) armVarsNil))
  have hF₃ : IsComplexHomogeneous (-3) F₃ := fun c hc v ↦ by
    have hcons : armVarsCons (fun _ : Fin 1 ↦ c * v 0)
          (armVarsCons (fun j : Fin 2 ↦ c * v j.succ) armVarsNil) =
        fun i j ↦ c * (armVarsCons (fun _ ↦ v 0)
          (armVarsCons (fun j ↦ v j.succ) armVarsNil)) i j := by funext i j; fin_cases i <;> rfl
    dsimp only [F₃]; rw [hcons, hF c hc]
  exact seqChainResidue_two_homog_neg_two
    (hF₃.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring)

/-- **Degree-$3$ chain residue reduction (`r = 0`)**: if `F` on `Fin 3 → ℂ` has complex scaling
degree `-3`, then `seqChainResidue 3 0 F` eliminates `z₂ = 1` across all four propagator-pole
branches (`(0, 0)`, `(0, 1/2)`, `(z₁/2, 0)`, and `(z₁/2, 2/3)`). -/
theorem seqChainResidue_three_homog_neg_three {F : (Fin 3 → ℂ) → ℂ}
    (hF : IsComplexHomogeneous (-3) F) :
    seqChainResidue 3 0 F =
      TauCeti.Contour.residue
        (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, z₁, 1]) 0) 0 +
      TauCeti.Contour.residue
        (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, z₁, 1]) 0) (1 / 2) +
      TauCeti.Contour.residue
        (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, z₁, 1]) (z₁ / 2)) 0 +
      TauCeti.Contour.residue
        (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, z₁, 1]) (z₁ / 2)) (2 / 3) := by
  rw [seqChainResidue_add_two]
  simp only [Nat.reduceAdd, Nat.cast_zero]
  have hH₁ : IsComplexHomogeneous (-2)
      (fun zs : Fin 2 → ℂ ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) :=
    hF.residue_linearPole (L := fun _ ↦ 0) (fun _ _ ↦ by ring)
  have hH₂ : IsComplexHomogeneous (-2)
      (fun zs : Fin 2 → ℂ ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs))
        ((((0 : ℂ) + 1) / ((0 : ℂ) + 2)) * zs 0)) :=
    hF.residue_linearPole (L := fun zs ↦ (((0 : ℂ) + 1) / ((0 : ℂ) + 2)) * zs 0)
      (fun _ _ ↦ by ring)
  rw [seqChainResidue_two_r_homog_neg_two 0 hH₁, seqChainResidue_two_r_homog_neg_two 1 hH₂]
  have hp0 : ((0 : ℂ) + 1) / ((0 : ℂ) + 2) = 1 / 2 := by norm_num
  have hp1 : (((0 : ℕ) : ℂ) + 1) / (((0 : ℕ) : ℂ) + 2) = 1 / 2 := by norm_num
  have hp2 : (((1 : ℕ) : ℂ) + 1) / (((1 : ℕ) : ℂ) + 2) = 2 / 3 := by norm_num
  have hpz : ∀ z₁ : ℂ, (1 / 2 : ℂ) * (![z₁, (1 : ℂ)] 0) = z₁ / 2 := fun z₁ ↦ by simp; ring
  simp only [fin_cons_vec2, hp0, hp1, hp2, hpz, add_assoc]

/-- **Degree-$2$ cyclic loop residue reduction**: if `F` on `Fin 2 → ℂ` has complex scaling degree
`-2`, then `seqLoopResidue 2 F` equals the sum of univariate residues of `z₀ ↦ F ![z₀, 1]` at
`z₀ = 0` and `z₀ = 1`. -/
theorem seqLoopResidue_two_homog_neg_two {F : (Fin 2 → ℂ) → ℂ}
    (hF : IsComplexHomogeneous (-2) F) :
    seqLoopResidue 2 F =
      TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, 1]) 0 +
        TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, 1]) 1 := by
  rw [seqLoopResidue_add_two, seqLoopStep_succ_false, seqLoopStep_zero, seqLoopStep_zero]
  have hG₁ := hF.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
  have hG₂ := hF.residue_linearPole
    (L := fun zs ↦ (zs (Fin.last 0) + ((0 + 1 : ℕ) : ℂ) * zs 0) / ((0 + 2 : ℕ) : ℂ))
    fun _ _ ↦ by ring
  rw [residue_fin1_homog_neg_one hG₁, residue_fin1_homog_neg_one hG₂]
  have hp : ((1 : ℂ) + ((0 + 1 : ℕ) : ℂ) * 1) / ((0 + 2 : ℕ) : ℂ) = 1 := by norm_num
  simp only [fin_cons_vec1, hp]

/-- **Degree-$3$ cyclic loop residue reduction**: if `F` on `Fin 3 → ℂ` has complex scaling degree
`-3`, then `seqLoopResidue 3 F` eliminates `z₂ = 1` across all four cyclic propagator branches
(`(0, 0)`, `(0, 1/2)`, `((1 + z₁)/2, 0)`, and `((1 + z₁)/2, 1)`). -/
theorem seqLoopResidue_three_homog_neg_three {F : (Fin 3 → ℂ) → ℂ}
    (hF : IsComplexHomogeneous (-3) F) :
    seqLoopResidue 3 F =
      TauCeti.Contour.residue
        (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, z₁, 1]) 0) 0 +
      TauCeti.Contour.residue
        (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, z₁, 1]) 0) (1 / 2) +
      TauCeti.Contour.residue
        (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, z₁, 1]) ((1 + z₁) / 2)) 0 +
      TauCeti.Contour.residue
        (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦ F ![z₀, z₁, 1]) ((1 + z₁) / 2)) 1 := by
  rw [seqLoopResidue_add_two, seqLoopStep_succ_false, seqLoopStep_succ_true,
    seqLoopStep_succ_false, seqLoopStep_zero, seqLoopStep_zero, seqLoopStep_zero, seqLoopStep_zero]
  let H₁ : (Fin 2 → ℂ) → ℂ :=
    fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0
  let H₂ : (Fin 2 → ℂ) → ℂ :=
    fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs))
      ((zs (Fin.last 1) + ((0 + 1 : ℕ) : ℂ) * zs 0) / ((0 + 2 : ℕ) : ℂ))
  have hH₁ : IsComplexHomogeneous (-2) H₁ :=
    hF.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
  have hH₂ : IsComplexHomogeneous (-2) H₂ :=
    hF.residue_linearPole
      (L := fun zs ↦ (zs (Fin.last 1) + ((0 + 1 : ℕ) : ℂ) * zs 0) / ((0 + 2 : ℕ) : ℂ))
      fun _ _ ↦ by ring
  have hB₁ := hH₁.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
  have hB₂ := hH₁.residue_linearPole
    (L := fun ws ↦ (((0 + 1 : ℕ) : ℂ) / ((0 + 2 : ℕ) : ℂ)) * ws 0) fun _ _ ↦ by ring
  have hB₃ := hH₂.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
  have hB₄ := hH₂.residue_linearPole
    (L := fun ws ↦ (ws (Fin.last 0) + ((1 + 1 : ℕ) : ℂ) * ws 0) / ((1 + 2 : ℕ) : ℂ))
    fun _ _ ↦ by ring
  rw [residue_fin1_homog_neg_one hB₁, residue_fin1_homog_neg_one hB₂,
    residue_fin1_homog_neg_one hB₃, residue_fin1_homog_neg_one hB₄]
  have hp12 : (((0 + 1 : ℕ) : ℂ) / ((0 + 2 : ℕ) : ℂ)) * (1 : ℂ) = 1 / 2 := by norm_num
  have hp1 : ((1 : ℂ) + ((1 + 1 : ℕ) : ℂ) * 1) / ((1 + 2 : ℕ) : ℂ) = 1 := by norm_num
  have hpz : ∀ z₁ : ℂ,
      ((![z₁, (1 : ℂ)] (Fin.last 1)) + ((0 + 1 : ℕ) : ℂ) * (![z₁, (1 : ℂ)] 0)) /
        ((0 + 2 : ℕ) : ℂ) = (1 + z₁) / 2 := fun z₁ ↦ by
    change ((1 : ℂ) + ((0 + 1 : ℕ) : ℂ) * z₁) / ((0 + 2 : ℕ) : ℂ) = (1 + z₁) / 2; norm_num
  dsimp only [H₁, H₂]
  simp only [fin_cons_vec1, fin_cons_vec2, hp12, hp1, hpz, add_assoc]

/-- Flat evaluation of `genusZeroIntegrand` at degree $d = 2$ on `![z₁, z₂]`. -/
theorem seqChainResidue_two_genusZeroIntegrand_apply {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (α β : ℕ) (hd : 1 ≤ 2) (n : Fin (N - m) → ℕ) (z₀ z₁ z₂ : ℂ) :
    genusZeroIntegrand a k α β 2 hd n z₀ ![z₁, z₂] =
      ((z₀ ^ α * z₂ ^ β) /
          (((∏ i : Fin N, (a i : ℂ)) ^ 3) * (z₀ ^ N * (z₁ ^ N * z₂ ^ N)))) *
        (((∏ l : Fin m, polyE (k l) z₀ z₁) / polyQ a z₀ z₁) *
          ((∏ l : Fin m, polyE (k l) z₁ z₂) / polyQ a z₁ z₂)) *
        (1 / ((∏ l : Fin m, (k l : ℂ) * z₁) * (2 * z₁ - z₀ - z₂))) *
        ∏ p : Fin (N - m), (polyW p.val z₀ z₁ + polyW p.val z₁ z₂) ^ (n p) := by
  rw [genusZeroIntegrand_def]
  dsimp only [Nat.reduceSub, Nat.reduceAdd]
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.sum_univ_two]
  rfl

/-- Flat evaluation of `genusZeroIntegrand` at degree $d = 3$ on `![z₁, z₂, z₃]`. -/
theorem seqChainResidue_three_genusZeroIntegrand_apply {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (α β : ℕ) (hd : 1 ≤ 3) (n : Fin (N - m) → ℕ) (z₀ z₁ z₂ z₃ : ℂ) :
    genusZeroIntegrand a k α β 3 hd n z₀ ![z₁, z₂, z₃] =
      ((z₀ ^ α * z₃ ^ β) /
          (((∏ i : Fin N, (a i : ℂ)) ^ 4) * (z₀ ^ N * (z₁ ^ N * z₂ ^ N * z₃ ^ N)))) *
        (((∏ l : Fin m, polyE (k l) z₀ z₁) / polyQ a z₀ z₁) *
          ((∏ l : Fin m, polyE (k l) z₁ z₂) / polyQ a z₁ z₂) *
          ((∏ l : Fin m, polyE (k l) z₂ z₃) / polyQ a z₂ z₃)) *
        ((1 / ((∏ l : Fin m, (k l : ℂ) * z₁) * (2 * z₁ - z₀ - z₂))) *
          (1 / ((∏ l : Fin m, (k l : ℂ) * z₂) * (2 * z₂ - z₁ - z₃)))) *
        ∏ p : Fin (N - m),
          (polyW p.val z₀ z₁ + polyW p.val z₁ z₂ + polyW p.val z₂ z₃) ^ (n p) := by
  rw [genusZeroIntegrand_def]
  dsimp only [Nat.reduceSub, Nat.reduceAdd]
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, Fin.sum_univ_three]
  rfl

private lemma integrandTypeII_eq {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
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

/-- Flat evaluation of the Type (ii) cyclic loop integrand `integrandTypeII` at degree $d = 2$ on
`![z₀, z₁]`. -/
theorem seqLoopResidue_two_integrandTypeII_apply {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (n : Fin (N - m) → ℕ) (z₀ z₁ : ℂ) :
    integrandTypeII a k 2 n ![z₀, z₁] =
      (1 / (4 * (∏ i : Fin N, (a i : ℂ)) ^ 2)) *
        (((∏ l : Fin m, polyE (k l) z₀ z₁) /
            (polyQ a z₀ z₁ * (2 * z₀ - z₁ - z₁) * ∏ l : Fin m, (k l : ℂ) * z₀)) *
          ((∏ l : Fin m, polyE (k l) z₁ z₀) /
            (polyQ a z₁ z₀ * (2 * z₁ - z₀ - z₀) * ∏ l : Fin m, (k l : ℂ) * z₁))) *
        ((1 / z₀ ^ N) * (1 / z₁ ^ N)) *
        ∏ p : Fin (N - m), (polyW p.val z₀ z₁ + polyW p.val z₁ z₀) ^ (n p) := by
  rw [integrandTypeII_eq]
  have hc0p : cyclicPrev (0 : Fin 2) = 1 := by decide
  have hc0n : cyclicNext (0 : Fin 2) = 1 := by decide
  have hc1p : cyclicPrev (1 : Fin 2) = 0 := by decide
  have hc1n : cyclicNext (1 : Fin 2) = 0 := by decide
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, hc0p, hc0n, hc1p, hc1n,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Flat evaluation of the Type (ii) cyclic loop integrand `integrandTypeII` at degree $d = 3$ on
`![z₀, z₁, z₂]`. -/
theorem seqLoopResidue_three_integrandTypeII_apply {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (n : Fin (N - m) → ℕ) (z₀ z₁ z₂ : ℂ) :
    integrandTypeII a k 3 n ![z₀, z₁, z₂] =
      (1 / (6 * (∏ i : Fin N, (a i : ℂ)) ^ 3)) *
        (((∏ l : Fin m, polyE (k l) z₀ z₁) /
            (polyQ a z₀ z₁ * (2 * z₀ - z₂ - z₁) * ∏ l : Fin m, (k l : ℂ) * z₀)) *
          ((∏ l : Fin m, polyE (k l) z₁ z₂) /
            (polyQ a z₁ z₂ * (2 * z₁ - z₀ - z₂) * ∏ l : Fin m, (k l : ℂ) * z₁)) *
          ((∏ l : Fin m, polyE (k l) z₂ z₀) /
            (polyQ a z₂ z₀ * (2 * z₂ - z₁ - z₀) * ∏ l : Fin m, (k l : ℂ) * z₂))) *
        ((1 / z₀ ^ N) * (1 / z₁ ^ N) * (1 / z₂ ^ N)) *
        ∏ p : Fin (N - m),
          (polyW p.val z₀ z₁ + polyW p.val z₁ z₂ + polyW p.val z₂ z₀) ^ (n p) := by
  rw [integrandTypeII_eq]
  have hc0p : cyclicPrev (0 : Fin 3) = 2 := by decide
  have hc0n : cyclicNext (0 : Fin 3) = 1 := by decide
  have hc1p : cyclicPrev (1 : Fin 3) = 0 := by decide
  have hc1n : cyclicNext (1 : Fin 3) = 2 := by decide
  have hc2p : cyclicPrev (2 : Fin 3) = 1 := by decide
  have hc2n : cyclicNext (2 : Fin 3) = 0 := by decide
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, hc0p, hc0n, hc1p, hc1n, hc2p, hc2n]
  have hv0 : (![z₀, z₁, z₂] : Fin 3 → ℂ) 0 = z₀ := rfl
  have hv1 : (![z₀, z₁, z₂] : Fin 3 → ℂ) 1 = z₁ := rfl
  have hv2 : (![z₀, z₁, z₂] : Fin 3 → ℂ) 2 = z₂ := rfl
  rw [hv0, hv1, hv2]
  norm_num

end

end LowDegreeResidueReductions

end Papers.arxiv_2504_14273
