module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import PaperLib.Combinatorics.Enumerative.Partition
public import Papers.arxiv_2510_12723.Combinatorics
public import Papers.arxiv_2510_12723.OEISEnumeration
public import TauCeti.RingTheory.PowerSeries.Expand
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Equiv
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Generating Series and Divisor Identities for OEIS Sequences (Sections 7.6–7.7)

This module formalizes the infinite-product generating functions, uniqueness, and divisor
recurrences from Sections 7.6–7.7 of `arXiv:2510.12723v1`:

- **Section 7.6 (OEIS A092119)**: `IsDyadic` types and the infinite product generating function
  `dyadicTypeSeries` (`card_polyType_isDyadic_eq_sum_binary`, `hasProd_dyadicTypeSeries`,
  `dyadicTypeSeries_eq_tprod`).
- **Section 7.7 (OEIS A305841)**: `IsDyadicStar` counts `dyadicStarCount`, their generating
  function product identity, uniqueness via formal logarithms, and the divisor recurrence
  (`dyadicStarCount_eq_sum`, `dyadicStarCount_two_mul`, `dyadicStarCount_odd`,
  `tprod_oneAddXPow_dyadicStarCount_eq`, `dyadicStarCount_eq_of_tprod_zpow_eq`,
  `sum_divisors_card_partition_add_negOnePow_mul_dyadicStarCount`).

## Source correspondence

Source file: `psymTM_draft7.tex` (Sections 7.6–7.7,
lines 3176–3303).
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

private def twoPowPNat (k : ℕ) : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
private def partCast {a b : ℕ} (h : a = b) (p : Nat.Partition a) : Nat.Partition b :=
  ⟨p.parts, p.parts_pos, h ▸ p.parts_sum⟩
private theorem part_heq {a b : ℕ} {p : Nat.Partition a} {q : Nat.Partition b}
    (h : a = b) (hp : p.parts = q.parts) : HEq p q := by
  subst h; exact heq_of_eq (Nat.Partition.ext hp)
private def partToComp {m : ℕ} (p : Nat.Partition m) : Composition m :=
  ⟨p.parts.sort (· ≥ ·), fun h ↦ p.parts_pos ((Multiset.mem_sort _).mp h),
    by rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]⟩
private theorem list_sum_map_mul_right (l : List ℕ) (c : ℕ) :
    (l.map (· * c)).sum = l.sum * c := by
  induction l with | nil => simp | cons d ds ih => simp [ih, add_mul]
private theorem layer_adams_ofComp {m : ℕ} (α : Composition m) (r s : ℕ+) :
    (((PolyComp.ofComposition α).adams r).layerList s) = if r = s then α.blocks else [] := by
  rw [PolyComp.layerList_def]; split_ifs with hrs
  · subst hrs
    have hflt : ((PolyComp.ofComposition α).adams r).blocks.filter (·.mult == r) =
        ((PolyComp.ofComposition α).adams r).blocks := List.filter_eq_self.mpr fun b hb ↦ by
      rw [PolyComp.adams_blocks, List.mem_map] at hb; rcases hb with ⟨b', hb', rfl⟩
      simp [PolyComp.ofComposition_isSquarefree α b' hb']
    rw [hflt]; apply List.ext_getElem <;> simp [PolyComp.ofComposition_blocks]
  · have hflt : ((PolyComp.ofComposition α).adams r).blocks.filter (·.mult == s) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb ↦ by
        rw [PolyComp.adams_blocks, List.mem_map] at hb; rcases hb with ⟨b', hb', rfl⟩
        simp [PolyComp.ofComposition_isSquarefree α b' hb', hrs]
    rw [hflt, List.map_nil]

/-! ### Section 7.6: $E^+$-expansion of $E$ and OEIS A092119 -/

private theorem binaryPartition_toFinset_subset {n : ℕ} {lam : Nat.Partition n}
    (hbin : IsBinaryPartition lam) :
    lam.parts.toFinset ⊆ (Finset.range (n + 1)).image (2 ^ ·) := fun r hr ↦ by
  have hmem := Multiset.mem_toFinset.mp hr
  rcases (isBinaryPartition_def lam).mp hbin r hmem with ⟨k, rfl⟩
  have hle : 2 ^ k ≤ n := lam.parts_sum ▸ Multiset.le_sum_of_mem hmem
  have hk : k < 2 ^ k := Nat.lt_pow_self (by decide : 1 < 2)
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩

/-- **Section 7.6 (OEIS A092119)**: the number of `IsDyadic` polytypes of `n` equals
$\sum_{\lambda \text{ binary}} \prod_{k = 0}^n p(m_{2^k}(\lambda))$. -/
theorem card_polyType_isDyadic_eq_sum_binary (n : ℕ) :
    Fintype.card {τ : PolyType n // τ.toPolyComp.IsDyadic} =
      ∑ lam : {lam : Nat.Partition n // IsBinaryPartition lam},
        ∏ k ∈ Finset.range (n + 1), Fintype.card (Nat.Partition (lam.1.parts.count (2 ^ k))) := by
  let proj : {τ : PolyType n // τ.toPolyComp.IsDyadic} →
      {lam : Nat.Partition n // IsBinaryPartition lam} :=
    fun τ ↦
      ⟨polyCompToPartition τ.1.toPolyComp, (isDyadic_iff_isBinaryPartition τ.1.toPolyComp).mp τ.2⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hfib : {τ : {τ : PolyType n // τ.toPolyComp.IsDyadic} // proj τ = lam} ≃
      {τ : PolyType n // polyCompToPartition τ.toPolyComp = lam.1} :=
    ⟨fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩,
      fun x ↦ ⟨⟨x.1, (isDyadic_iff_isBinaryPartition x.1.toPolyComp).mpr (x.2.symm ▸ lam.2)⟩,
        Subtype.ext x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr (hfib.trans (polyTypeFiberEquiv lam.1)), Fintype.card_pi,
    Finset.prod_coe_sort lam.1.parts.toFinset
      (fun r ↦ Fintype.card (Nat.Partition (lam.1.parts.count r))),
    Finset.prod_subset (binaryPartition_toFinset_subset lam.2) fun r _ hr ↦ by
      rw [Multiset.count_eq_zero.mpr (fun h ↦ hr (Multiset.mem_toFinset.mpr h))]
      exact Fintype.card_unique]
  exact Finset.prod_image fun a _ b _ h ↦ Nat.pow_right_injective (by decide : 1 < 2) h

/-- The formal power series $\sum_{n \ge 0} T^E(n) X^n$ enumerating dyadic polytypes
(OEIS A092119). -/
noncomputable def dyadicTypeSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Fintype.card {τ : PolyType n // τ.toPolyComp.IsDyadic} : R)

/-- Definitional unfolding of `dyadicTypeSeries`. -/
theorem dyadicTypeSeries_def (R : Type*) [Semiring R] :
    dyadicTypeSeries R =
      PowerSeries.mk fun n ↦ (Fintype.card {τ : PolyType n // τ.toPolyComp.IsDyadic} : R) := by
  rw [dyadicTypeSeries]

/-- Coefficient formula for `dyadicTypeSeries`. -/
@[simp]
theorem coeff_dyadicTypeSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (dyadicTypeSeries R) =
      (Fintype.card {τ : PolyType n // τ.toPolyComp.IsDyadic} : R) := by
  rw [dyadicTypeSeries_def, PowerSeries.coeff_mk]

private noncomputable def binaryPartitionEquivAntidiag (n : ℕ) :
    {lam : Nat.Partition n // IsBinaryPartition lam} ≃
      (Finset.range (n + 1)).weightedFinsuppAntidiag twoPowPNat n where
  toFun lam :=
    ⟨Finsupp.onFinset (Finset.range (n + 1)) (fun k ↦ lam.1.parts.count (2 ^ k)) (fun k hk ↦ by
      have hmem : 2 ^ k ∈ lam.1.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hk)
      have hle : 2 ^ k ≤ n := lam.1.parts_sum ▸ Multiset.le_sum_of_mem hmem
      have hklt : k < 2 ^ k := Nat.lt_pow_self (by decide : 1 < 2)
      exact Finset.mem_range.mpr (by omega)),
      Finset.mem_weightedFinsuppAntidiag.mpr ⟨Finsupp.support_onFinset_subset, by
        have himg : ∑ r ∈ (Finset.range (n + 1)).image (2 ^ ·), r * lam.1.parts.count r =
            ∑ k ∈ Finset.range (n + 1), 2 ^ k * lam.1.parts.count (2 ^ k) :=
          Finset.sum_image (f := fun r ↦ r * lam.1.parts.count r) fun a _ b _ h ↦
            Nat.pow_right_injective (by decide : 1 < 2) h
        calc ∑ k ∈ Finset.range (n + 1), (twoPowPNat k : ℕ) * lam.1.parts.count (2 ^ k)
            = ∑ r ∈ lam.1.parts.toFinset, r * lam.1.parts.count r := himg.symm.trans
                (Finset.sum_subset (binaryPartition_toFinset_subset lam.2) fun r _ hr ↦ by
                  simp [Multiset.count_eq_zero.mpr
                    (fun h ↦ hr (Multiset.mem_toFinset.mpr h))]).symm
          _ = n := by
              simpa [smul_eq_mul, mul_comm] using
                (Finset.sum_multiset_count lam.1.parts).symm.trans lam.1.parts_sum⟩⟩
  invFun l :=
    let parts : Multiset ℕ := ∑ k ∈ Finset.range (n + 1), Multiset.replicate (l.1 k) (2 ^ k)
    have hcount : ∀ x, parts.count x =
        ∑ k ∈ Finset.range (n + 1), if 2 ^ k = x then l.1 k else 0 :=
      fun x ↦ by simp [parts, Multiset.count_sum', Multiset.count_replicate]
    have hmem_pow : ∀ {x}, x ∈ parts → ∃ k, 2 ^ k = x := fun {x} hx ↦ by
      have hc := Multiset.count_pos.mpr hx; rw [hcount] at hc
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.ne'
      split_ifs at hk with hkx <;> [exact ⟨k, hkx⟩; exact absurd rfl hk]
    ⟨⟨parts, fun hx ↦ by obtain ⟨k, rfl⟩ := hmem_pow hx; exact Nat.two_pow_pos k, by
      simpa [parts, twoPowPNat, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul,
        mul_comm] using (Finset.mem_weightedFinsuppAntidiag.mp l.2).2⟩,
      (isBinaryPartition_def _).mpr fun x hx ↦ let ⟨k, hk⟩ := hmem_pow hx; ⟨k, hk.symm⟩⟩
  left_inv lam := by
    ext1; ext1; refine Multiset.ext.mpr fun x ↦ ?_
    simp only [Multiset.count_sum', Multiset.count_replicate, Finsupp.onFinset_apply]
    by_cases hx : x ∈ lam.1.parts
    · rcases (isBinaryPartition_def lam.1).mp lam.2 x hx with ⟨k, rfl⟩
      have hle : 2 ^ k ≤ n := lam.1.parts_sum ▸ Multiset.le_sum_of_mem hx
      have hk : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_trans (Nat.lt_pow_self (by decide : 1 < 2)).le hle))
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Nat.pow_right_injective (by decide : 1 < 2) h) hjk) (fun h ↦ absurd hk h)]; simp
    · have h0 : lam.1.parts.count x = 0 := Multiset.count_eq_zero.mpr hx
      rw [h0]; exact Finset.sum_eq_zero fun k _ ↦ by split_ifs with hk <;> [exact hk ▸ h0; rfl]
  right_inv l := by
    ext1; ext k; dsimp only [Finsupp.onFinset_apply]
    simp only [Multiset.count_sum', Multiset.count_replicate]
    by_cases hk : k ∈ Finset.range (n + 1)
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Nat.pow_right_injective (by decide : 1 < 2) h) hjk) (fun h ↦ absurd hk h)]; simp
    · have hl0 : l.1 k = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ hk ((Finset.mem_weightedFinsuppAntidiag.mp l.2).1 h)
      rw [hl0]; exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Nat.pow_right_injective (by decide : 1 < 2) h ▸ hj) hk

section
open scoped PowerSeries.WithPiTopology

/-- **Section 7.6 (OEIS A092119, `HasProd` form)**: over any topological commutative ring `R`,
$\sum_{n \ge 0} T^E(n) X^n = \prod_{k \ge 0} \pi(X^{2^k})$ where $\pi(X)$ is the partition
generating series `Nat.Partition.partitionSeries R`. -/
theorem hasProd_dyadicTypeSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦
      PowerSeries.expand (2 ^ k) (Nat.two_pow_pos k).ne' (Nat.Partition.partitionSeries R))
      (dyadicTypeSeries R) := by
  have hm : ∀ n : ℕ, {k | (twoPowPNat k : ℕ) ≤ n}.Finite := fun n ↦
    (Set.finite_Iio (n + 1)).subset fun k hk ↦
      Nat.lt_succ_of_le (le_trans (Nat.lt_pow_self (by decide : 1 < 2)).le hk)
  have hprod := PowerSeries.hasProd_expand (R := R) hm
    (f := fun _ ↦ Nat.Partition.partitionSeries R)
    (fun _ ↦ Nat.Partition.constantCoeff_partitionSeries R)
  have heq : (PowerSeries.mk fun n ↦ PowerSeries.coeff n
      (∏ k ∈ (hm n).toFinset, PowerSeries.expand (twoPowPNat k : ℕ) (twoPowPNat k).ne_zero
        (Nat.Partition.partitionSeries R))) = dyadicTypeSeries R := by
    ext n; rw [PowerSeries.coeff_mk, coeff_dyadicTypeSeries, card_polyType_isDyadic_eq_sum_binary]
    have hsub : (hm n).toFinset ⊆ Finset.range (n + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (le_trans (Nat.lt_pow_self (by decide : 1 < 2)).le ((Set.Finite.mem_toFinset _).mp hk)))
    have hcut := (PowerSeries.coeff_prod_expand_of_subset hsub (m := twoPowPNat)
      (f := fun _ ↦ Nat.Partition.partitionSeries R) (n := n)
      (fun k _ hk ↦ Nat.lt_of_not_ge fun h ↦ hk ((Set.Finite.mem_toFinset _).mpr h))
      (fun _ _ _ ↦ Nat.Partition.constantCoeff_partitionSeries R)).symm
    rw [hcut, PowerSeries.coeff_prod_expand]; simp_rw [Nat.Partition.coeff_partitionSeries]
    rw [Nat.cast_sum,
      ← Finset.sum_coe_sort ((Finset.range (n + 1)).weightedFinsuppAntidiag twoPowPNat n)]
    refine (Fintype.sum_equiv (binaryPartitionEquivAntidiag n) _ _ fun lam ↦ ?_).symm
    rw [Nat.cast_prod]; rfl
  rwa [heq] at hprod

/-- **Section 7.6 (OEIS A092119, `tprod` form)**: over any Hausdorff topological commutative ring
`R`, `dyadicTypeSeries R = ∏' k : ℕ, expand (2 ^ k) _ (partitionSeries R)`. -/
theorem dyadicTypeSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    dyadicTypeSeries R =
      ∏' k : ℕ, PowerSeries.expand (2 ^ k) (Nat.two_pow_pos k).ne'
        (Nat.Partition.partitionSeries R) :=
  (hasProd_dyadicTypeSeries R).tprod_eq.symm

end

/-! ### Section 7.7: $E^+$-expansion of $P$ and OEIS A305841 -/

/-- The count $A(d) = T^P(d)$ of `IsDyadicStar` polytypes of `d` (OEIS A305841). -/
def dyadicStarCount (d : ℕ) : ℕ :=
  Fintype.card {τ : PolyType d // τ.toPolyComp.IsDyadicStar}

/-- Definitional unfolding of `dyadicStarCount`. -/
theorem dyadicStarCount_def (d : ℕ) :
    dyadicStarCount d = Fintype.card {τ : PolyType d // τ.toPolyComp.IsDyadicStar} := by
  rw [dyadicStarCount]

/-- `dyadicStarCount 0 = 0`, since `IsDyadicStar` requires nonempty blocks. -/
@[simp]
theorem dyadicStarCount_zero : dyadicStarCount 0 = 0 := by
  rw [dyadicStarCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun τ ↦ τ.2.1 (by rw [Unique.uniq _ τ.1]; rfl)⟩

private def dyadicStarExp {d : ℕ} (τ : {τ : PolyType d // τ.toPolyComp.IsDyadicStar}) : ℕ :=
  Nat.find (PolyComp.isDyadicStar_iff_exists_pow.mp τ.2).2
private theorem dyadicStarExp_spec {d : ℕ} (τ : {τ : PolyType d // τ.toPolyComp.IsDyadicStar})
    {b : PolyBlock} (hb : b ∈ τ.1.toPolyComp.blocks) : (b.mult : ℕ) = 2 ^ dyadicStarExp τ :=
  Nat.find_spec (PolyComp.isDyadicStar_iff_exists_pow.mp τ.2).2 b hb
private def dyadicStarToPair {d : ℕ} (hd : 0 < d)
    (τ : {τ : PolyType d // τ.toPolyComp.IsDyadicStar}) :
    Σ k : {k ∈ Finset.range (d + 1) | 2 ^ k ∣ d}, Nat.Partition (d / 2 ^ k.1) :=
  let k := dyadicStarExp τ
  let r := twoPowPNat k
  have hflt : τ.1.toPolyComp.blocks.filter (·.mult == r) = τ.1.toPolyComp.blocks :=
    List.filter_eq_self.mpr fun b hb ↦ beq_iff_eq.mpr (PNat.eq (dyadicStarExp_spec τ hb))
  have hmul : 2 ^ k * τ.1.toPolyComp.layerSum r = d := by
    have hmap : τ.1.toPolyComp.blocks.map PolyBlock.size =
        (τ.1.toPolyComp.blocks.map fun b ↦ (b.deg : ℕ)).map (· * 2 ^ k) := by
      rw [List.map_map]
      exact List.map_congr_left fun b hb ↦ by
        rw [Function.comp_apply, PolyBlock.size_def, dyadicStarExp_spec τ hb]
    rw [PolyComp.layerSum_def, PolyComp.layerList_def, hflt, mul_comm, ← list_sum_map_mul_right,
      ← hmap, τ.1.toPolyComp.sum_size]
  have hdiv : 2 ^ k ∣ d := ⟨τ.1.toPolyComp.layerSum r, hmul.symm⟩
  have hkle : k < d + 1 := by
    have hle : 2 ^ k ≤ d := Nat.le_of_dvd hd hdiv
    have hklt : k < 2 ^ k := Nat.lt_pow_self (by decide : 1 < 2)
    omega
  have hdiv_eq : τ.1.toPolyComp.layerSum r = d / 2 ^ k :=
    (Nat.mul_div_right _ (Nat.two_pow_pos k)).symm.trans (congrArg (· / 2 ^ k) hmul)
  ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkle, hdiv⟩⟩,
    partCast hdiv_eq (τ.1.layerPartition r)⟩
private theorem mul_div_twoPowPNat {d k : ℕ} (h : 2 ^ k ∣ d) :
    (twoPowPNat k : ℕ) * (d / 2 ^ k) = d := Nat.mul_div_cancel' h
private def pairToDyadicStar {d : ℕ} (hd : 0 < d)
    (p : Σ k : {k ∈ Finset.range (d + 1) | 2 ^ k ∣ d}, Nat.Partition (d / 2 ^ k.1)) :
    {τ : PolyType d // τ.toPolyComp.IsDyadicStar} :=
  ⟨psort (((PolyComp.ofComposition (partToComp p.2)).adams (twoPowPNat p.1.1)).cast
      (mul_div_twoPowPNat (Finset.mem_filter.mp p.1.2).2)), by
    rw [psort_isDyadicStar_iff, PolyComp.isDyadicStar_iff_exists_adams hd]
    exact ⟨twoPowPNat p.1.1, ⟨p.1.1, rfl⟩, d / 2 ^ p.1.1,
      mul_div_twoPowPNat (Finset.mem_filter.mp p.1.2).2, partToComp p.2, rfl⟩⟩
private theorem pairToDyadicStar_parts {d : ℕ} (hd : 0 < d)
    (p : Σ k : {k ∈ Finset.range (d + 1) | 2 ^ k ∣ d}, Nat.Partition (d / 2 ^ k.1)) (s : ℕ+) :
    ((pairToDyadicStar hd p).1.layerPartition s).parts =
      if twoPowPNat p.1.1 = s then p.2.parts else 0 := by
  dsimp only [pairToDyadicStar]
  rw [psort_layer_parts, Nat.Partition.ofComposition_parts, PolyComp.layer_blocks,
    PolyComp.layerList_def, PolyComp.cast_blocks, ← PolyComp.layerList_def, layer_adams_ofComp]
  split_ifs <;> simp [partToComp]
private theorem pairToDyadicStar_exp {d : ℕ} (hd : 0 < d)
    (p : Σ k : {k ∈ Finset.range (d + 1) | 2 ^ k ∣ d}, Nat.Partition (d / 2 ^ k.1)) :
    dyadicStarExp (pairToDyadicStar hd p) = p.1.1 := by
  have hmem_all : ∀ b ∈ (pairToDyadicStar hd p).1.toPolyComp.blocks,
      (b.mult : ℕ) = 2 ^ p.1.1 := fun b hb ↦ by
    have hb' := (psort_perm _).subset hb
    rw [PolyComp.cast_blocks, PolyComp.adams_blocks, List.mem_map] at hb'
    rcases hb' with ⟨b', hb', rfl⟩
    rw [PolyComp.ofComposition_isSquarefree _ b' hb', mul_one]; rfl
  obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _
    (PolyComp.blocks_nonempty_of_pos hd (pairToDyadicStar hd p).1.toPolyComp)
  exact Nat.pow_right_injective (by decide : 1 < 2)
    ((dyadicStarExp_spec _ hb0).symm.trans (hmem_all b0 hb0))

/-- Bijection between `IsDyadicStar` polytypes of `d > 0` and pairs `(k, p)` with `2 ^ k ∣ d` and
`p : Nat.Partition (d / 2 ^ k)`. -/
def polyTypeIsDyadicStarEquiv {d : ℕ} (hd : 0 < d) :
    {τ : PolyType d // τ.toPolyComp.IsDyadicStar} ≃
      Σ k : {k ∈ Finset.range (d + 1) | 2 ^ k ∣ d}, Nat.Partition (d / 2 ^ k.1) where
  toFun := dyadicStarToPair hd
  invFun := pairToDyadicStar hd
  left_inv τ := by
    ext1; rw [polyType_eq_iff_layerParts]; intro s
    change ((pairToDyadicStar hd (dyadicStarToPair hd τ)).1.layerPartition s).parts =
      (τ.1.layerPartition s).parts
    rw [pairToDyadicStar_parts]
    change (if twoPowPNat (dyadicStarExp τ) = s then
      (τ.1.layerPartition (twoPowPNat (dyadicStarExp τ))).parts else 0) =
      (τ.1.layerPartition s).parts
    split_ifs with hrs
    · subst hrs; rfl
    · have hnil : τ.1.toPolyComp.blocks.filter (·.mult == s) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb ↦ by
          have hbr : b.mult = twoPowPNat (dyadicStarExp τ) := PNat.eq (dyadicStarExp_spec τ hb)
          simp [hbr, hrs]
      simp [PolyType.layerPartition_parts, PolyComp.layerList_def, hnil]
  right_inv p := by
    have hk := pairToDyadicStar_exp hd p
    have hfst : (dyadicStarToPair hd (pairToDyadicStar hd p)).1.1 = p.1.1 := hk
    refine Sigma.ext (Subtype.ext hfst) (part_heq (by rw [hfst]) ?_)
    change ((pairToDyadicStar hd p).1.layerPartition
      (twoPowPNat (dyadicStarExp (pairToDyadicStar hd p)))).parts = p.2.parts
    rw [hk, pairToDyadicStar_parts]; simp

/-- **Section 7.7 (OEIS A305841)**: for `d > 0`,
$A(d) = \sum_{2^k \mid d} p(d / 2^k)$. -/
theorem dyadicStarCount_eq_sum {d : ℕ} (hd : 0 < d) :
    dyadicStarCount d =
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k ↦ 2 ^ k ∣ d),
        Fintype.card (Nat.Partition (d / 2 ^ k)) := by
  rw [dyadicStarCount_def, Fintype.card_congr (polyTypeIsDyadicStarEquiv hd), Fintype.card_sigma]
  exact Finset.sum_coe_sort ((Finset.range (d + 1)).filter (fun k ↦ 2 ^ k ∣ d))
    (fun k ↦ Fintype.card (Nat.Partition (d / 2 ^ k)))

/-- **Section 7.7**: for odd `n`, `dyadicStarCount n = Fintype.card (Nat.Partition n)`. -/
theorem dyadicStarCount_odd {n : ℕ} (hn : Odd n) :
    dyadicStarCount n = Fintype.card (Nat.Partition n) := by
  rw [dyadicStarCount_eq_sum hn.pos]
  have hflt : (Finset.range (n + 1)).filter (fun k ↦ 2 ^ k ∣ n) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨_, hdiv⟩ ↦ ?_, fun hk ↦ by subst hk; exact ⟨Nat.succ_pos n, one_dvd n⟩⟩
    cases k with
    | zero => rfl
    | succ k' => exact absurd (even_iff_two_dvd.mpr
        (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k')) hdiv)) (Nat.not_even_iff_odd.mpr hn)
  rw [hflt, Finset.sum_singleton, pow_zero, Nat.div_one]

/-- **Section 7.7**: for `k > 0`, `dyadicStarCount (2 * k) = p(2 * k) + dyadicStarCount k`. -/
theorem dyadicStarCount_two_mul {k : ℕ} (hk : 0 < k) :
    dyadicStarCount (2 * k) = Fintype.card (Nat.Partition (2 * k)) + dyadicStarCount k := by
  rw [dyadicStarCount_eq_sum (by omega : 0 < 2 * k), dyadicStarCount_eq_sum hk]
  have hsplit : (Finset.range (2 * k + 1)).filter (fun j ↦ 2 ^ j ∣ 2 * k) =
      insert 0 (((Finset.range (k + 1)).filter (fun j ↦ 2 ^ j ∣ k)).image (· + 1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.succ_ne_zero, false_or]
      refine ⟨fun ⟨_, hdiv⟩ ↦ ⟨j', ⟨⟨?_, ?_⟩, rfl⟩⟩, fun ⟨m, ⟨⟨_, hdiv⟩, hm⟩⟩ ↦ ?_⟩
      · have hdiv' : 2 ^ j' ∣ k := by
          rw [pow_succ'] at hdiv; exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdiv
        have hle := Nat.le_of_dvd hk hdiv'
        have hjlt := Nat.lt_pow_self (by decide : 1 < 2) (n := j'); omega
      · rw [pow_succ'] at hdiv; exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdiv
      · have hmj : m = j' := by omega
        subst hmj; have hdiv2 : 2 ^ (m + 1) ∣ 2 * k := by
          rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 hdiv
        have hle := Nat.le_of_dvd (by omega) hdiv2
        have hmlt := Nat.lt_pow_self (by decide : 1 < 2) (n := m + 1); exact ⟨by omega, hdiv2⟩
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, Nat.div_one,
    Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
    rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)])

/-- The principal unit $1 + X^m \in R\llbracket X \rrbracket^\times$ ($m \ge 1$). -/
noncomputable def oneAddXPowUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (PowerSeries R)ˣ where
  val := 1 + PowerSeries.X ^ m
  inv := PowerSeries.invOfUnit (1 + PowerSeries.X ^ m) 1
  val_inv := PowerSeries.mul_invOfUnit _ 1 (by simp [hm])
  inv_val := PowerSeries.invOfUnit_mul _ 1 (by simp [hm])

/-- Underlying formal power series of `oneAddXPowUnit R m hm`. -/
@[simp]
theorem val_oneAddXPowUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    ((oneAddXPowUnit R m hm : (PowerSeries R)ˣ) : PowerSeries R) = 1 + PowerSeries.X ^ m := by
  rw [oneAddXPowUnit]

private def pnatRange (N : ℕ) : Finset ℕ+ :=
  (Finset.range N).map ⟨Nat.succPNat, fun _ _ h ↦ Nat.succ.inj (congrArg PNat.val h)⟩
private theorem mem_pnatRange {N : ℕ} {n : ℕ+} : n ∈ pnatRange N ↔ (n : ℕ) ≤ N := by
  simp only [pnatRange, Finset.mem_map, Finset.mem_range]
  refine ⟨fun ⟨k, hk, hkn⟩ ↦ by rw [← hkn]; exact hk,
    fun hn ↦ ⟨n.natPred, ?_, PNat.succPNat_natPred n⟩⟩
  have h1 := PNat.natPred_add_one n; omega
private theorem oneAddXPowUnit_eq_oneSub_mul_inv (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    oneAddXPowUnit R m hm =
      PowerSeries.oneSubXPowUnit R (2 * m) (mul_ne_zero (by decide) hm) *
        (PowerSeries.oneSubXPowUnit R m hm)⁻¹ := by
  apply Units.ext
  have h1 : (1 - (PowerSeries.X : PowerSeries R) ^ (2 * m)) =
      (1 + PowerSeries.X ^ m) * (1 - PowerSeries.X ^ m) := by rw [pow_mul']; ring
  have h2 := congrArg (· * (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ : (PowerSeries R)ˣ) :
      PowerSeries R)) h1
  simp only [Units.val_mul, val_oneAddXPowUnit, PowerSeries.val_oneSubXPowUnit] at h2 ⊢
  rw [mul_assoc, show (1 - (PowerSeries.X : PowerSeries R) ^ m) *
      (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1 from
      (PowerSeries.oneSubXPowUnit R m hm).mul_inv, mul_one] at h2
  exact h2.symm
private noncomputable def oneSubInvPow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0)
    (c : ℕ) : PowerSeries R :=
  (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ ^ c : (PowerSeries R)ˣ) : PowerSeries R)
private noncomputable def oneSubPow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0)
    (c : ℕ) : PowerSeries R :=
  (((PowerSeries.oneSubXPowUnit R m hm) ^ c : (PowerSeries R)ˣ) : PowerSeries R)
private noncomputable def oneSubInvZPow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0)
    (c : ℤ) : PowerSeries R :=
  (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ ^ c : (PowerSeries R)ˣ) : PowerSeries R)
private noncomputable def oneAddZPow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0)
    (c : ℤ) : PowerSeries R :=
  (((oneAddXPowUnit R m hm) ^ c : (PowerSeries R)ˣ) : PowerSeries R)
private theorem X_pow_dvd_oneSubInvPow_sub_one (R : Type*) [CommRing R]
    (m : ℕ) (hm : m ≠ 0) (c : ℕ) : PowerSeries.X ^ m ∣ oneSubInvPow R m hm c - 1 := by
  simpa [oneSubInvPow, zpow_natCast] using
    PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) m hm (c : ℤ)
private theorem X_pow_dvd_oneSubPow_sub_one (R : Type*) [CommRing R]
    (m : ℕ) (hm : m ≠ 0) (c : ℕ) : PowerSeries.X ^ m ∣ oneSubPow R m hm c - 1 := by
  have hd := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) m hm (-(c : ℤ))
  rw [inv_zpow', neg_neg, zpow_natCast] at hd; exact hd
private theorem X_pow_dvd_oneAddZPow_sub_one (R : Type*) [CommRing R]
    (m : ℕ) (hm : m ≠ 0) (c : ℤ) : PowerSeries.X ^ m ∣ oneAddZPow R m hm c - 1 := by
  rw [oneAddZPow, oneAddXPowUnit_eq_oneSub_mul_inv, mul_zpow, Units.val_mul]
  have h1 : PowerSeries.X ^ m ∣
      (((PowerSeries.oneSubXPowUnit R (2 * m) (mul_ne_zero (by decide) hm) ^ c :
        (PowerSeries R)ˣ) : PowerSeries R) - 1) := by
    have hd := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) (2 * m)
      (mul_ne_zero (by decide) hm) (-c)
    rw [inv_zpow', neg_neg] at hd
    exact (pow_dvd_pow (PowerSeries.X : PowerSeries R) (by omega : m ≤ 2 * m)).trans hd
  have h2 := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) m hm c
  have hsplit : ∀ a b : PowerSeries R, a * b - 1 = (a - 1) * b + (b - 1) := fun a b ↦ by ring
  rw [hsplit]; exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
private theorem oneAddXPow_eq_oneSubPow_mul_oneSubInvPow (R : Type*) [CommRing R]
    (m : ℕ) (hm : m ≠ 0) (c : ℕ) :
    (1 + (PowerSeries.X : PowerSeries R) ^ m) ^ c =
      oneSubPow R (2 * m) (mul_ne_zero (by decide) hm) c * oneSubInvPow R m hm c := by
  have h := congrArg (fun u : (PowerSeries R)ˣ ↦ ((u ^ c : (PowerSeries R)ˣ) : PowerSeries R))
    (oneAddXPowUnit_eq_oneSub_mul_inv R m hm)
  rwa [Units.val_pow_eq_pow_val, val_oneAddXPowUnit, mul_pow, Units.val_mul] at h
private theorem oneSubPow_two_mul_oneSubInvPow_eq (R : Type*) [CommRing R] (k : ℕ+)
    (a b c : ℕ) (h : a = b + c) :
    oneSubPow R (2 * (k : ℕ)) (mul_ne_zero (by decide) k.ne_zero) c *
      oneSubInvPow R (2 * (k : ℕ)) (2 * k).ne_zero a =
      oneSubInvPow R (2 * (k : ℕ)) (2 * k).ne_zero b := by
  dsimp only [oneSubPow, oneSubInvPow]
  rw [h, pow_add, ← Units.val_mul,
    show PowerSeries.oneSubXPowUnit R (2 * (k : ℕ)) (mul_ne_zero (by decide) k.ne_zero) =
      PowerSeries.oneSubXPowUnit R (2 * (k : ℕ)) (2 * k).ne_zero from rfl,
    mul_comm (_ ^ b), ← mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, one_mul]

section
open scoped PowerSeries.WithPiTopology

private theorem multipliable_subtype_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ+ → PowerSeries R} (hX : ∀ n : ℕ+, PowerSeries.X ^ (n : ℕ) ∣ f n - 1) (T : Set ℕ+) :
    Multipliable (f ∘ Subtype.val : T → PowerSeries R) := by
  classical
  refine (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun N ↦ (pnatRange N).subtype (· ∈ T)) fun N x hx ↦ ?_).multipliable
  have hx' : x.1 ∉ pnatRange N := fun hm ↦ hx (Finset.mem_subtype.mpr hm)
  have hle : N + 1 ≤ (x.1 : ℕ) :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge (mt mem_pnatRange.mpr hx'))
  exact (pow_dvd_pow (PowerSeries.X : PowerSeries R) hle).trans (hX x.1)
private theorem tprod_split_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (f : ℕ+ → PowerSeries R)
    (hf : ∀ n : ℕ+, PowerSeries.X ^ (n : ℕ) ∣ f n - 1) (S : Set ℕ+) :
    (∏' n : ℕ+, f n) = (∏' n : S, f n.1) * ∏' n : (Sᶜ : Set ℕ+), f n.1 :=
  (Multipliable.tprod_mul_tprod_compl (multipliable_subtype_of_X_pow_dvd hf S)
    (multipliable_subtype_of_X_pow_dvd hf Sᶜ)).symm
private theorem tprod_compl_odd_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ+ → PowerSeries R) :
    (∏' n : ({n : ℕ+ | Odd (n : ℕ)}ᶜ : Set ℕ+), f n.1) = ∏' k : ℕ+, f (2 * k) := by
  let S : Set ℕ+ := {n : ℕ+ | Odd (n : ℕ)}
  let eEven : ℕ+ ≃ (Sᶜ : Set ℕ+) :=
    ⟨fun k ↦ ⟨2 * k, by simp [S, PNat.mul_coe, Nat.not_odd_iff_even]⟩,
      fun n ↦ ⟨(n.1 : ℕ) / 2, by
        obtain ⟨j, _⟩ := Nat.not_odd_iff_even.mp n.2; have := n.1.pos; omega⟩,
      fun k ↦ PNat.eq (by simp [PNat.mul_coe]),
      fun n ↦ Subtype.ext (PNat.eq (Nat.mul_div_cancel'
        (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp n.2))))⟩
  exact (Equiv.tprod_eq eEven (fun n : (Sᶜ : Set ℕ+) ↦ f n.1)).symm
private theorem multipliable_two_mul_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ+ → PowerSeries R) (hf : ∀ n : ℕ+, PowerSeries.X ^ (n : ℕ) ∣ f n - 1) :
    Multipliable (fun k : ℕ+ ↦ f (2 * k)) := by
  refine (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one pnatRange
    fun N k hk ↦ ?_).multipliable
  have hle : N + 1 ≤ ((2 * k : ℕ+) : ℕ) := by
    have hkN := Nat.succ_le_of_lt (Nat.lt_of_not_ge (mt mem_pnatRange.mpr hk))
    rw [PNat.mul_coe]; change N + 1 ≤ 2 * (k : ℕ); omega
  exact (pow_dvd_pow (PowerSeries.X : PowerSeries R) hle).trans (hf (2 * k))
private theorem multipliable_oneSubInvPow (R : Type*) [CommRing R] [TopologicalSpace R]
    (c : ℕ → ℕ) : Multipliable fun n : ℕ+ ↦ oneSubInvPow R (n : ℕ) n.ne_zero (c n) := by
  refine (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one pnatRange
    fun N n hn ↦ ?_).multipliable
  have hle : N + 1 ≤ (n : ℕ) := Nat.succ_le_of_lt (Nat.lt_of_not_ge (mt mem_pnatRange.mpr hn))
  exact (pow_dvd_pow (PowerSeries.X : PowerSeries R) hle).trans
    (X_pow_dvd_oneSubInvPow_sub_one R (n : ℕ) n.ne_zero (c n))
private theorem multipliable_oneSubPow_two_mul (R : Type*) [CommRing R] [TopologicalSpace R]
    (c : ℕ → ℕ) :
    Multipliable fun n : ℕ+ ↦
      oneSubPow R (2 * (n : ℕ)) (mul_ne_zero (by decide) n.ne_zero) (c n) := by
  refine (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one pnatRange
    fun N n hn ↦ ?_).multipliable
  have hle : N + 1 ≤ 2 * (n : ℕ) := by
    have := Nat.succ_le_of_lt (Nat.lt_of_not_ge (mt mem_pnatRange.mpr hn)); omega
  exact (pow_dvd_pow (PowerSeries.X : PowerSeries R) hle).trans
    (X_pow_dvd_oneSubPow_sub_one R (2 * (n : ℕ)) (mul_ne_zero (by decide) n.ne_zero) (c n))
private theorem tprod_oneAddXPow_eq_of_rec (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (A P : ℕ → ℕ)
    (hodd : ∀ n, Odd n → A n = P n) (htwo : ∀ k, 0 < k → A (2 * k) = P (2 * k) + A k) :
    (∏' n : ℕ+, (1 + (PowerSeries.X : PowerSeries R) ^ (n : ℕ)) ^ A n) =
      ∏' n : ℕ+, oneSubInvPow R (n : ℕ) n.ne_zero (P n) := by
  let gA : ℕ+ → PowerSeries R := fun n ↦ oneSubInvPow R (n : ℕ) n.ne_zero (A n)
  let hA : ℕ+ → PowerSeries R := fun n ↦
    oneSubPow R (2 * (n : ℕ)) (mul_ne_zero (by decide) n.ne_zero) (A n)
  let gp : ℕ+ → PowerSeries R := fun n ↦ oneSubInvPow R (n : ℕ) n.ne_zero (P n)
  have hgA : Multipliable gA := multipliable_oneSubInvPow R A
  have hhA : Multipliable hA := multipliable_oneSubPow_two_mul R A
  have hfac : ∀ n : ℕ+, (1 + (PowerSeries.X : PowerSeries R) ^ (n : ℕ)) ^ A n =
      hA n * gA n := fun n ↦ oneAddXPow_eq_oneSubPow_mul_oneSubInvPow R n n.ne_zero _
  simp_rw [hfac]; rw [hhA.tprod_mul hgA]
  let S : Set ℕ+ := {n : ℕ+ | Odd (n : ℕ)}
  have hgA_X : ∀ n : ℕ+, PowerSeries.X ^ (n : ℕ) ∣ gA n - 1 := fun n ↦
    X_pow_dvd_oneSubInvPow_sub_one R (n : ℕ) n.ne_zero (A n)
  have hgp_X : ∀ n : ℕ+, PowerSeries.X ^ (n : ℕ) ∣ gp n - 1 := fun n ↦
    X_pow_dvd_oneSubInvPow_sub_one R (n : ℕ) n.ne_zero (P n)
  have hodd_eq : (∏' n : S, gA n.1) = ∏' n : S, gp n.1 := by
    congr 1; funext n; simp only [gA, gp, hodd (n.1 : ℕ) n.2]
  have hcancel : (∏' k : ℕ+, hA k) * (∏' k : ℕ+, gA (2 * k)) = ∏' k : ℕ+, gp (2 * k) := by
    rw [← hhA.tprod_mul (multipliable_two_mul_of_X_pow_dvd gA hgA_X)]
    congr 1; funext k; exact oneSubPow_two_mul_oneSubInvPow_eq R k _ _ _ (htwo k.1 k.pos)
  rw [tprod_split_of_X_pow_dvd gA hgA_X S, tprod_split_of_X_pow_dvd gp hgp_X S, hodd_eq,
    tprod_compl_odd_eq gA, tprod_compl_odd_eq gp, mul_left_comm, hcancel]

/-- **Section 7.7, Proposition (OEIS A305841, unit form)**: over any Hausdorff topological
commutative ring `R`,
$\prod_{n \ge 1} (1 + X^n)^{A(n)} = \prod_{n \ge 1} (1 - X^n)^{-p(n)}$. -/
theorem tprod_oneAddXPow_dyadicStarCount_eq (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∏' n : ℕ+, (1 + (PowerSeries.X : PowerSeries R) ^ (n : ℕ)) ^ dyadicStarCount n) =
      ∏' n : ℕ+, (((PowerSeries.oneSubXPowUnit R (n : ℕ) n.ne_zero)⁻¹ ^
        Fintype.card (Nat.Partition n) : (PowerSeries R)ˣ) : PowerSeries R) :=
  tprod_oneAddXPow_eq_of_rec R dyadicStarCount (fun n ↦ Fintype.card (Nat.Partition n))
    (fun _ hn ↦ dyadicStarCount_odd hn) (fun _ hk ↦ dyadicStarCount_two_mul hk)

/-- **Section 7.7, Proposition (OEIS A305841, field form)**: over any Hausdorff topological
field `k`, $\prod_{n \ge 1} (1 + X^n)^{A(n)} = \prod_{n \ge 1} ((1 - X^n)^{-1})^{p(n)}$. -/
theorem tprod_oneAddXPow_dyadicStarCount_eq_inv (k : Type*) [Field k] [TopologicalSpace k]
    [T2Space k] [IsTopologicalRing k] :
    (∏' n : ℕ+, (1 + (PowerSeries.X : PowerSeries k) ^ (n : ℕ)) ^ dyadicStarCount n) =
      ∏' n : ℕ+, ((1 - (PowerSeries.X : PowerSeries k) ^ (n : ℕ))⁻¹) ^
        Fintype.card (Nat.Partition n) := by
  rw [tprod_oneAddXPow_dyadicStarCount_eq k]; congr 1; funext n
  have hinv : (((PowerSeries.oneSubXPowUnit k (n : ℕ) n.ne_zero)⁻¹ : (PowerSeries k)ˣ) :
      PowerSeries k) = (1 - (PowerSeries.X : PowerSeries k) ^ (n : ℕ))⁻¹ := by
    have hmul : (1 - (PowerSeries.X : PowerSeries k) ^ (n : ℕ)) *
        (((PowerSeries.oneSubXPowUnit k (n : ℕ) n.ne_zero)⁻¹ : (PowerSeries k)ˣ) :
          PowerSeries k) = 1 := (PowerSeries.oneSubXPowUnit k (n : ℕ) n.ne_zero).mul_inv
    have hne : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries k) ^ (n : ℕ)) ≠ 0 := by
      simp [n.ne_zero]
    calc (((PowerSeries.oneSubXPowUnit k (n : ℕ) n.ne_zero)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
        = (1 - PowerSeries.X ^ (n : ℕ))⁻¹ *
            ((1 - PowerSeries.X ^ (n : ℕ)) *
              (((PowerSeries.oneSubXPowUnit k (n : ℕ) n.ne_zero)⁻¹ : (PowerSeries k)ˣ) :
                PowerSeries k)) := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hne, one_mul]
      _ = (1 - PowerSeries.X ^ (n : ℕ))⁻¹ := by rw [hmul, mul_one]
  rw [Units.val_pow_eq_pow_val, hinv]

private theorem constantCoeff_eq_one_of_X_pow_dvd {A : Type*} [CommRing A] {f : PowerSeries A}
    {m : ℕ} (hm : 0 < m) (hdvd : PowerSeries.X ^ m ∣ f - 1) :
    PowerSeries.constantCoeff f = 1 := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd 0 hm
  rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_one] at h0; exact sub_eq_zero.mp h0
private theorem coeff_logOf_eq_zero_of_X_pow_dvd {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : PowerSeries A} {m : ℕ} (hdvd : PowerSeries.X ^ (m + 1) ∣ f - 1) :
    PowerSeries.coeff m (PowerSeries.logOf f) = 0 := by
  have hf0 := constantCoeff_eq_one_of_X_pow_dvd (Nat.succ_pos m) hdvd
  suffices h : ∀ j ≤ m, PowerSeries.coeff j (PowerSeries.logOf f) = 0 from h m le_rfl
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm; cases j with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_logOf hf0]
    | succ k =>
      have hd := congrArg (PowerSeries.coeff k) (PowerSeries.logDeriv_mul f hf0)
      have hrhs : PowerSeries.coeff k (PowerSeries.derivative f) = 0 := by
        rw [PowerSeries.coeff_derivative]
        have hfk := PowerSeries.X_pow_dvd_iff.mp hdvd (k + 1) (by omega)
        rw [map_sub, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), sub_zero] at hfk
        rw [hfk, zero_mul]
      rw [hrhs, PowerSeries.coeff_mul] at hd
      have hsum : (∑ pq ∈ Finset.antidiagonal k,
          PowerSeries.coeff pq.1 (PowerSeries.logDeriv f) * PowerSeries.coeff pq.2 f) =
          PowerSeries.coeff k (PowerSeries.logDeriv f) * PowerSeries.coeff 0 f := by
        refine Finset.sum_eq_single (k, 0) (fun pq hpq hne ↦ ?_)
          (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero k)) h)
        have hadd := Finset.mem_antidiagonal.mp hpq
        have hpq1 : pq.1 < k := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [PowerSeries.coeff_logDeriv, ih (pq.1 + 1) (by omega) (by omega), zero_mul, zero_mul]
      rw [hsum, PowerSeries.coeff_zero_eq_constantCoeff, hf0, mul_one,
        PowerSeries.coeff_logDeriv] at hd
      have hmul := congrArg (((k + 1 : ℕ) : ℚ)⁻¹ • ·) hd
      have hk1 : (k : A) + 1 = algebraMap ℚ A ((k + 1 : ℕ) : ℚ) := by push_cast; rfl
      rwa [smul_zero, mul_comm, hk1, ← Algebra.smul_def, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_smul] at hmul
private theorem logOf_oneSubXPowUnit_zpow {A : Type*} [CommRing A] [Algebra ℚ A]
    (k : ℕ) (hk : k ≠ 0) (c : ℤ) :
    PowerSeries.logOf (oneSubInvZPow A k hk (-c)) =
      PowerSeries.mk fun m ↦ if k ∣ m then ((m / k : ℕ) : ℚ)⁻¹ • (-(c : A)) else 0 := by
  have h2 : oneSubInvZPow A k hk (-c) =
      PowerSeries.plethysticExp ((-c) • (PowerSeries.X ^ k : PowerSeries A)) := by
    rw [oneSubInvZPow, inv_zpow', neg_neg, PowerSeries.plethysticExp_zsmul_X_pow (A := A) hk (-c),
      inv_zpow', neg_neg]
  rw [h2, PowerSeries.plethysticExp_def,
    PowerSeries.logOf_subst_exp (PowerSeries.constantCoeff_divisorTransform _)]
  ext m; rw [PowerSeries.coeff_divisorTransform, PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    by_cases hkm : k ∣ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h, Finset.sum_eq_single (m / k)]
      · rw [Nat.div_div_self hkm hm, map_zsmul, PowerSeries.coeff_X_pow_self, zsmul_eq_mul,
          mul_one, one_div, ← Algebra.smul_def, Int.cast_neg]
      · intro d hd hne
        have hmd : m / d ≠ k := fun heq ↦ hne <| by
          have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
          rw [heq] at h1
          exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hk)
            (by rw [mul_comm, h1, Nat.div_mul_cancel hkm])
        rw [map_zsmul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmd, smul_zero, mul_zero]
      · exact fun h ↦ absurd (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hkm, hm⟩) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
      exact Finset.sum_eq_zero fun d hd ↦ by
        have hmd : m / d ≠ k := fun heq ↦
          hkm (heq ▸ Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
        rw [map_zsmul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmd, smul_zero, mul_zero]
private theorem logOf_oneAddZPow {A : Type*} [CommRing A] [Algebra ℚ A]
    (k : ℕ) (hk : k ≠ 0) (c : ℤ) :
    PowerSeries.logOf (oneAddZPow A k hk c) =
      PowerSeries.mk fun m ↦
        if k ∣ m then ((m / k : ℕ) : ℚ)⁻¹ • ((-1 : A) ^ (m / k - 1) * (c : A)) else 0 := by
  rw [oneAddZPow, oneAddXPowUnit_eq_oneSub_mul_inv, mul_zpow, Units.val_mul,
    PowerSeries.logOf_mul (PowerSeries.constantCoeff_oneSubXPowUnit_zpow _ _ _)
      (PowerSeries.constantCoeff_oneSubXPowUnit_inv_zpow _ _ _)]
  have h1 := logOf_oneSubXPowUnit_zpow (A := A) (2 * k) (mul_ne_zero (by decide) hk) c
  have h2 := logOf_oneSubXPowUnit_zpow (A := A) k hk (-c)
  simp only [oneSubInvZPow, inv_zpow', neg_neg] at h1 h2
  rw [show (((PowerSeries.oneSubXPowUnit A (2 * k) _ ^ c : (PowerSeries A)ˣ) : PowerSeries A)) =
      (((PowerSeries.oneSubXPowUnit A (2 * k) _ : (PowerSeries A)ˣ) ^ c : (PowerSeries A)ˣ) :
        PowerSeries A) from rfl, h1]
  rw [show (((PowerSeries.oneSubXPowUnit A k hk)⁻¹ ^ c : (PowerSeries A)ˣ) : PowerSeries A) =
      (((PowerSeries.oneSubXPowUnit A k hk) ^ (-c) : (PowerSeries A)ˣ) : PowerSeries A) from by
        rw [inv_zpow'], h2]
  ext m; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · by_cases hkm : k ∣ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
      obtain ⟨q, rfl⟩ := hkm; have hq0 : q ≠ 0 := fun h ↦ hm (by simp [h])
      rw [Nat.mul_div_right q (Nat.pos_of_ne_zero hk),
        ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right k q) h]
      by_cases h2q : Even q
      · obtain ⟨t, rfl⟩ := h2q
        have h2k : 2 * k ∣ k * (t + t) := ⟨t, by ring⟩
        have hdiv2k : k * (t + t) / (2 * k) = t := by
          rw [show k * (t + t) = 2 * k * t by ring,
            Nat.mul_div_right t (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hk))]
        have hodd : Odd (t + t - 1) := ⟨t - 1, by omega⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2k h, hdiv2k, Int.cast_neg, neg_neg,
          hodd.neg_one_pow, neg_one_mul, smul_neg, smul_neg, ← neg_smul, ← add_smul]
        have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show -(t : ℚ)⁻¹ + ((t + t : ℕ) : ℚ)⁻¹ = -((t + t : ℕ) : ℚ)⁻¹ by
          push_cast; field_simp; ring, neg_smul]
      · have hnot2k : ¬ 2 * k ∣ k * q := fun ⟨t, ht⟩ ↦ h2q ⟨t, by
          have := Nat.mul_left_cancel (Nat.pos_of_ne_zero hk)
            (show k * q = k * (2 * t) by linarith); omega⟩
        have heven : Even (q - 1) := by
          obtain ⟨t, _⟩ := Nat.not_even_iff_odd.mp h2q; exact ⟨t, by omega⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot2k, zero_add, Int.cast_neg, neg_neg,
          heven.neg_one_pow, one_mul]
    · have hnot2k : ¬ 2 * k ∣ m := fun ⟨t, ht⟩ ↦ hkm ⟨2 * t, by linarith⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot2k,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkm, add_zero]
private theorem logOf_finset_prod {A ι : Type*} [CommRing A] [Algebra ℚ A]
    {f : ι → PowerSeries A} (t : Finset ι)
    (hf : ∀ x ∈ t, PowerSeries.constantCoeff (f x) = 1) :
    PowerSeries.logOf (∏ x ∈ t, f x) = ∑ x ∈ t, PowerSeries.logOf (f x) := by
  classical induction t using Finset.induction with
  | empty => simp [PowerSeries.logOf_one]
  | insert a s has ih =>
    have hf_s : ∀ x ∈ s, PowerSeries.constantCoeff (f x) = 1 :=
      fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hcc_s : PowerSeries.constantCoeff (∏ x ∈ s, f x) = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one hf_s
    rw [Finset.prod_insert has, Finset.sum_insert has,
      PowerSeries.logOf_mul (hf a (Finset.mem_insert_self a s)) hcc_s, ih hf_s]
private theorem tail_tprod_X_pow_dvd {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f : ℕ+ → PowerSeries A} (hf : ∀ n : ℕ+, PowerSeries.X ^ (n : ℕ) ∣ f n - 1) (m : ℕ) :
    PowerSeries.X ^ (m + 1) ∣ (∏' x : {x : ℕ+ // x ∉ pnatRange m}, f x) - 1 := by
  have hprod_tail := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun x : {x : ℕ+ // x ∉ pnatRange m} ↦ f x)
    (fun N ↦ (pnatRange N).subtype (· ∉ pnatRange m)) fun N x hx ↦ by
      have hx' : x.1 ∉ pnatRange N := fun hm ↦ hx (Finset.mem_subtype.mpr hm)
      have hle : N + 1 ≤ (x.1 : ℕ) :=
        Nat.succ_le_of_lt (Nat.lt_of_not_ge (mt mem_pnatRange.mpr hx'))
      exact (pow_dvd_pow (PowerSeries.X : PowerSeries A) hle).trans (hf x.1)
  rw [hprod_tail.tprod_eq, PowerSeries.X_pow_dvd_iff]; intro j hj
  rw [map_sub, PowerSeries.coeff_mk]
  have hempty : ((pnatRange j).subtype (· ∉ pnatRange m)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx ↦ x.2
      (mem_pnatRange.mpr (le_trans (mem_pnatRange.mp (Finset.mem_subtype.mp hx)) (by omega)))
  rw [hempty, Finset.prod_empty, sub_self]
private theorem coeff_logOf_tprod_eq_sum {A : Type*} [CommRing A] [Algebra ℚ A]
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A] (f : ℕ+ → PowerSeries A)
    (hf : ∀ n : ℕ+, PowerSeries.X ^ (n : ℕ) ∣ f n - 1) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.logOf (∏' n : ℕ+, f n)) =
      ∑ x ∈ pnatRange m, PowerSeries.coeff m (PowerSeries.logOf (f x)) := by
  have hf_cc : ∀ n : ℕ+, PowerSeries.constantCoeff (f n) = 1 :=
    fun n ↦ constantCoeff_eq_one_of_X_pow_dvd n.pos (hf n)
  have hsplit := tprod_split_of_X_pow_dvd f hf (pnatRange m : Set ℕ+)
  rw [Finset.tprod_subtype' (pnatRange m) f] at hsplit
  change (∏' n : ℕ+, f n) = (∏ x ∈ pnatRange m, f x) *
      ∏' x : {x : ℕ+ // x ∉ pnatRange m}, f x.1 at hsplit
  have htail := tail_tprod_X_pow_dvd hf m
  have hcc_prod : PowerSeries.constantCoeff (∏ x ∈ pnatRange m, f x) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun x _ ↦ hf_cc x
  have hcc_tail := constantCoeff_eq_one_of_X_pow_dvd (Nat.succ_pos m) htail
  rw [hsplit, PowerSeries.logOf_mul hcc_prod hcc_tail, map_add,
    coeff_logOf_eq_zero_of_X_pow_dvd htail, add_zero,
    logOf_finset_prod (pnatRange m) fun x _ ↦ hf_cc x, map_sum]
private theorem coeff_logOf_tprod_oneAdd_zpow {A : Type*} [CommRing A] [Algebra ℚ A]
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A] (c : ℕ → ℤ) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.coeff m (PowerSeries.logOf
        (∏' n : ℕ+, oneAddZPow A (n : ℕ) n.ne_zero (c n))) =
      ((m : ℚ)⁻¹ : ℚ) • ∑ k ∈ m.divisors, (-1 : A) ^ (m / k - 1) * (k : A) * (c k : A) := by
  have hf_X : ∀ n : ℕ+, PowerSeries.X ^ (n : ℕ) ∣ oneAddZPow A (n : ℕ) n.ne_zero (c n) - 1 :=
    fun n ↦ X_pow_dvd_oneAddZPow_sub_one A (n : ℕ) n.ne_zero (c n)
  rw [coeff_logOf_tprod_eq_sum _ hf_X m, Finset.smul_sum]
  have hs_bij : (∑ x ∈ pnatRange m,
      PowerSeries.coeff m (PowerSeries.logOf (oneAddZPow A (x : ℕ) x.ne_zero (c x)))) =
      ∑ k ∈ Finset.Icc 1 m,
        if k ∣ m then ((m / k : ℕ) : ℚ)⁻¹ • ((-1 : A) ^ (m / k - 1) * (c k : A)) else 0 :=
    Finset.sum_bij (fun x _ ↦ (x : ℕ))
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨x.pos, mem_pnatRange.mp hx⟩) (fun _ _ _ _ h ↦ PNat.eq h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Icc.mp hk).1⟩,
        mem_pnatRange.mpr (Finset.mem_Icc.mp hk).2, rfl⟩)
      fun x _ ↦ by rw [logOf_oneAddZPow, PowerSeries.coeff_mk]
  rw [hs_bij, ← Finset.sum_filter, show (Finset.Icc 1 m).filter (· ∣ m) = m.divisors from by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨_, hdiv⟩ ↦ ⟨hdiv, hm⟩, fun ⟨hdiv, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdiv
      (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdiv⟩, hdiv⟩⟩]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd := Nat.dvd_of_mem_divisors hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hk).ne'
  have hq0 : ((m / k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦
    hm (by rw [← Nat.div_mul_cancel hkd, h0, zero_mul])
  have hm_eq : (m : ℚ) = ((m / k : ℕ) : ℚ) * (k : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hkd).symm
  rw [show (-1 : A) ^ (m / k - 1) * (k : A) * (c k : A) =
      (k : ℚ) • ((-1 : A) ^ (m / k - 1) * (c k : A)) by
    rw [Algebra.smul_def, map_natCast]; ring, smul_smul, hm_eq]
  congr 1; field_simp
private theorem coeff_logOf_tprod_oneSub_inv_zpow {A : Type*} [CommRing A] [Algebra ℚ A]
    [TopologicalSpace A] [T2Space A] (c : ℕ → ℤ) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.coeff m (PowerSeries.logOf
        (∏' n : ℕ+, oneSubInvZPow A (n : ℕ) n.ne_zero (c n))) =
      ((m : ℚ)⁻¹ : ℚ) • ∑ k ∈ m.divisors, (k : A) * (c k : A) := by
  have heq : (∏' n : ℕ+, oneSubInvZPow A (n : ℕ) n.ne_zero (c n)) =
      PowerSeries.plethysticExp
        (PowerSeries.mk fun k ↦ if k = 0 then (0 : A) else (c k : A)) := by
    rw [← (PowerSeries.hasProd_plethysticExp_euler_product (A := A) c).tprod_eq]
    exact (Equiv.tprod_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ ↦
      oneSubInvZPow A (n : ℕ) n.ne_zero (c n))).symm
  rw [heq, PowerSeries.plethysticExp_def,
    PowerSeries.logOf_subst_exp (PowerSeries.constantCoeff_divisorTransform _),
    PowerSeries.coeff_divisorTransform, ite_eq_right_iff.mpr fun h ↦ absurd h hm, Finset.smul_sum,
    ← Nat.sum_div_divisors m (fun k ↦ ((m : ℚ)⁻¹ : ℚ) • ((k : A) * (c k : A)))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd := Nat.dvd_of_mem_divisors hd
  have hmd0 : m / d ≠ 0 := fun h0 ↦ hm (by rw [← Nat.div_mul_cancel hd_dvd, h0, zero_mul])
  rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h hmd0]
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hmdq : ((m / d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmd0
  have hm_eq : (m : ℚ) = ((m / d : ℕ) : ℚ) * (d : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
  rw [show ((m / d : ℕ) : A) * (c (m / d) : A) = ((m / d : ℕ) : ℚ) • (c (m / d) : A) by
    rw [Algebra.smul_def, map_natCast], smul_smul, ← Algebra.smul_def, hm_eq]
  congr 1; field_simp
private theorem eq_zero_of_sum_divisors_negOnePow {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ n.divisors, (-1 : ℤ) ^ (n / k - 1) * g k = 0) :
    ∀ n : ℕ, 1 ≤ n → g n = 0 := by
  suffices h : ∀ l n : ℕ, 1 ≤ n → (n.factorization.sum fun _ e ↦ e) = l → g n = 0 from
    fun n hn ↦ h _ n hn rfl
  intro l; induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro n hn hl; have hn0 : n ≠ 0 := by omega
    have hsum := hg n hn
    rw [← Nat.insert_self_properDivisors hn0, Finset.sum_insert Nat.self_notMem_properDivisors,
      Nat.div_self hn, Nat.sub_self, pow_zero, one_mul] at hsum
    have hprop : ∑ k ∈ n.properDivisors, (-1 : ℤ) ^ (n / k - 1) * g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_dvd := (Nat.mem_properDivisors.mp hk).1
      have hk_lt := (Nat.mem_properDivisors.mp hk).2
      have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_dvd hn
      have hk0 : k ≠ 0 := by omega
      have hfac_lt : (k.factorization.sum fun _ e ↦ e) < l := by
        rw [← hl]; have hle := (Nat.factorization_le_iff_dvd hk0 hn0).mpr hk_dvd
        have hne : k.factorization ≠ n.factorization := fun heq ↦
          hk_lt.ne (Nat.factorization_inj hk0 hn0 heq)
        have hlt_supp : ∃ p ∈ n.factorization.support, k.factorization p < n.factorization p := by
          by_contra hall; push Not at hall; apply hne; ext p
          by_cases hp : p ∈ n.factorization.support
          · exact le_antisymm (hle p) (hall p hp)
          · have hnp : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
            have hkp := hnp ▸ hle p; omega
        obtain ⟨p, hp, hplt⟩ := hlt_supp
        rw [Finsupp.sum_of_support_subset _ (Finsupp.support_mono hle) _ fun _ _ ↦ rfl]
        exact Finset.sum_lt_sum (fun q _ ↦ hle q) ⟨p, hp, hplt⟩
      rw [ih _ hfac_lt k hk_pos rfl, mul_zero]
    rw [hprop, add_zero] at hsum; exact hsum
private theorem int_cast_eq_zero_of_rat_alg {A : Type*} [CommRing A] [Algebra ℚ A] [Nontrivial A]
    {z : ℤ} (h : (z : A) = 0) : z = 0 := by
  have hcz : CharZero A := ⟨fun i j hij ↦ Nat.cast_injective ((algebraMap ℚ A).injective
    (by simpa only [map_natCast] using hij))⟩
  exact @Int.cast_injective A _ hcz _ _ (h.trans Int.cast_zero.symm)

/-- **Section 7.7, Proposition (OEIS A305841, uniqueness)**: if `a : ℕ → ℤ` satisfies
$\prod_{n \ge 1} (1 + X^n)^{a(n)} = \prod_{n \ge 1} (1 - X^n)^{-p(n)}$ over a Hausdorff
topological commutative $\mathbb{Q}$-algebra `A`, then `a(n) = A(n)` for every `n ≥ 1`. -/
theorem dyadicStarCount_eq_of_tprod_zpow_eq (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A]
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A] (a : ℕ → ℤ)
    (ha : (∏' n : ℕ+, (((oneAddXPowUnit A (n : ℕ) n.ne_zero) ^ a n : (PowerSeries A)ˣ) :
        PowerSeries A)) =
      ∏' n : ℕ+, (((PowerSeries.oneSubXPowUnit A (n : ℕ) n.ne_zero)⁻¹ ^
        Fintype.card (Nat.Partition n) : (PowerSeries A)ˣ) : PowerSeries A)) :
    ∀ n : ℕ, 1 ≤ n → (dyadicStarCount n : ℤ) = a n := by
  have hA : (∏' n : ℕ+, oneAddZPow A (n : ℕ) n.ne_zero (dyadicStarCount n : ℤ)) =
      ∏' n : ℕ+, oneAddZPow A (n : ℕ) n.ne_zero (a n) := by
    have h1 := tprod_oneAddXPow_dyadicStarCount_eq A
    have hL : (fun n : ℕ+ ↦ (1 + (PowerSeries.X : PowerSeries A) ^ (n : ℕ)) ^ dyadicStarCount n) =
        fun n : ℕ+ ↦ oneAddZPow A (n : ℕ) n.ne_zero (dyadicStarCount n : ℤ) :=
      funext fun n ↦ by simp [oneAddZPow, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hL] at h1; exact h1.trans ha.symm
  have hdiv : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ m.divisors, (-1 : ℤ) ^ (m / k - 1) * ((k : ℤ) * ((dyadicStarCount k : ℤ) - a k)) =
        0 := by
    intro m hm; have hm0 : m ≠ 0 := by omega
    have hlog := congrArg (fun f ↦ PowerSeries.coeff m (PowerSeries.logOf f)) hA
    rw [coeff_logOf_tprod_oneAdd_zpow (A := A) (fun n ↦ (dyadicStarCount n : ℤ)) hm0,
      coeff_logOf_tprod_oneAdd_zpow (A := A) a hm0] at hlog
    have hmul := congrArg ((m : ℚ) • ·) hlog
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0), one_smul, one_smul]
      at hmul
    push_cast at hmul
    refine int_cast_eq_zero_of_rat_alg (A := A) ?_
    push_cast
    have hterm : ∀ k ∈ m.divisors,
        (-1 : A) ^ (m / k - 1) * ((k : A) * ((dyadicStarCount k : A) - (a k : A))) =
        (-1 : A) ^ (m / k - 1) * (k : A) * (dyadicStarCount k : A) -
          (-1 : A) ^ (m / k - 1) * (k : A) * (a k : A) := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_eq_zero]; exact hmul
  intro n hn
  have hgn := eq_zero_of_sum_divisors_negOnePow hdiv n hn
  have hdiff : (dyadicStarCount n : ℤ) - a n = 0 := (mul_eq_zero.mp hgn).resolve_left (by omega)
  omega

private theorem sum_divisors_eq_zero_of_ring (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A]
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A] {m : ℕ} (hm : m ≠ 0) :
    ∑ k ∈ m.divisors, (k : ℤ) *
      ((Fintype.card (Nat.Partition k) : ℤ) + (-1 : ℤ) ^ (m / k) * (dyadicStarCount k : ℤ)) =
        0 := by
  have hprod' : (∏' n : ℕ+, oneAddZPow A (n : ℕ) n.ne_zero (dyadicStarCount n : ℤ)) =
      ∏' n : ℕ+, oneSubInvZPow A (n : ℕ) n.ne_zero (Fintype.card (Nat.Partition n) : ℤ) := by
    have h0 := tprod_oneAddXPow_dyadicStarCount_eq A
    have hL : (fun n : ℕ+ ↦ (1 + (PowerSeries.X : PowerSeries A) ^ (n : ℕ)) ^ dyadicStarCount n) =
        fun n : ℕ+ ↦ oneAddZPow A (n : ℕ) n.ne_zero (dyadicStarCount n : ℤ) :=
      funext fun n ↦ by simp [oneAddZPow, zpow_natCast, Units.val_pow_eq_pow_val]
    have hR : (fun n : ℕ+ ↦ (((PowerSeries.oneSubXPowUnit A (n : ℕ) n.ne_zero)⁻¹ ^
          Fintype.card (Nat.Partition n) : (PowerSeries A)ˣ) : PowerSeries A)) =
        fun n : ℕ+ ↦ oneSubInvZPow A (n : ℕ) n.ne_zero (Fintype.card (Nat.Partition n) : ℤ) :=
      funext fun n ↦ by simp [oneSubInvZPow, zpow_natCast]
    rwa [hL, hR] at h0
  have hlog := congrArg (fun f ↦ PowerSeries.coeff m (PowerSeries.logOf f)) hprod'
  rw [coeff_logOf_tprod_oneAdd_zpow (A := A) (fun n ↦ (dyadicStarCount n : ℤ)) hm,
    coeff_logOf_tprod_oneSub_inv_zpow (A := A) (fun n ↦ (Fintype.card (Nat.Partition n) : ℤ)) hm]
    at hlog
  have hmul := congrArg ((m : ℚ) • ·) hlog
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul, one_smul] at hmul
  push_cast at hmul
  refine int_cast_eq_zero_of_rat_alg (A := A) ?_
  push_cast
  have hterm : ∀ k ∈ m.divisors, (k : A) * ((Fintype.card (Nat.Partition k) : A) +
      (-1 : A) ^ (m / k) * (dyadicStarCount k : A)) =
      (k : A) * (Fintype.card (Nat.Partition k) : A) -
      (-1 : A) ^ (m / k - 1) * (k : A) * (dyadicStarCount k : A) := fun k hk ↦ by
    have hq : 1 ≤ m / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
      (Nat.dvd_of_mem_divisors hk)) (Nat.pos_of_mem_divisors hk)
    have hpow : (-1 : A) ^ (m / k) = -((-1 : A) ^ (m / k - 1)) := by
      conv_lhs => rw [show m / k = (m / k - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_eq_zero]; exact hmul.symm

end

/-- **Section 7.7, Proposition (OEIS A305841, divisor identity)**: for every `m : ℕ`,
$\sum_{k \mid m} k \bigl(p(k) + (-1)^{m/k} A(k)\bigr) = 0$. -/
theorem sum_divisors_card_partition_add_negOnePow_mul_dyadicStarCount (m : ℕ) :
    ∑ k ∈ m.divisors, (k : ℤ) *
      ((Fintype.card (Nat.Partition k) : ℤ) + (-1 : ℤ) ^ (m / k) * (dyadicStarCount k : ℤ)) =
        0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · let _ : TopologicalSpace ℚ := ⊥; have _ : DiscreteTopology ℚ := ⟨rfl⟩
    exact sum_divisors_eq_zero_of_ring ℚ hm

end Papers.arxiv_2510_12723
