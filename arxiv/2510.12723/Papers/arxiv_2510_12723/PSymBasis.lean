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

public import Papers.arxiv_2510_12723.PSymAlgebra
public import PaperLib.Combinatorics.SymmetricFunction.Omega
import Mathlib.Data.Finsupp.Multiset

/-!
# Power-Sum Basis, Polynomial Freedom, and the Omega Involution on `PSym`

Proves row-by-row generation of `PSym R` by row embeddings `rowEmbed`, and over `[Algebra ℚ R]`
the power-sum basis `basisP` of `PSymDeg R n`, polynomial freedom `algEquivMvPolynomialP`, and
the involution `omegaPSym` (`Ω`) together with its row restriction to the Hopf antipode.

## Source (`psymTM_draft7.tex`)
Sec 1.3 (222-251): `basisP`, `algEquivMvPolynomialP`.
Sec 3.2 (575-580): `omegaPSym`, `omegaPSym_evalType_P`, `omegaPSym_rowEmbed`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset MvPowerSeries

/-! ### Row-by-row peeling and `rowEmbed` generation of `PSym R` -/

private def extendFinFun {N : ℕ} (σ : Fin N → Fin N) (j : ℕ+) : ℕ+ :=
  if h : (j : ℕ) - 1 < N then ⟨(σ ⟨(j : ℕ) - 1, h⟩).1 + 1, Nat.succ_pos _⟩ else j
private theorem extendFinFun_inv {N : ℕ} (σ τ : Fin N → Fin N) (hστ : ∀ x, σ (τ x) = x) (j : ℕ+) :
    extendFinFun σ (extendFinFun τ j) = j := by
  by_cases h : (j : ℕ) - 1 < N
  · simp only [extendFinFun, h, ↓reduceDIte, PNat.mk_coe, Nat.add_sub_cancel, Fin.isLt, Fin.eta,
      hστ]; exact PNat.eq (Nat.sub_add_cancel j.pos)
  · simp only [extendFinFun, h, ↓reduceDIte]
private def extendFinPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) : Equiv.Perm ℕ+ :=
  ⟨extendFinFun σ, extendFinFun σ.symm, extendFinFun_inv σ.symm σ σ.symm_apply_apply,
    extendFinFun_inv σ σ.symm σ.apply_symm_apply⟩
private theorem mapDomain_rowPerm_embDomain (r : ℕ+) {N : ℕ} (σ : Equiv.Perm (Fin N))
    (v : Fin N →₀ ℕ) :
    Finsupp.mapDomain (rowPerm r (extendFinPerm σ)) (Finsupp.embDomain (rowFinEmb r N) v) =
      Finsupp.embDomain (rowFinEmb r N) (Finsupp.mapDomain σ v) := by
  rw [← Equiv.coe_toEmbedding (rowPerm r (extendFinPerm σ)), ← Finsupp.embDomain_eq_mapDomain,
    ← Finsupp.embDomain_trans_apply, ← Equiv.coe_toEmbedding σ, ← Finsupp.embDomain_eq_mapDomain,
    ← Finsupp.embDomain_trans_apply]
  congr 1; ext k; exacts [by simp,
    PNat.eq (by simp [extendFinPerm, extendFinFun, k.isLt])]
private noncomputable def rowPart (r₀ : ℕ+) {m : ℕ} (μ : m.Partition) : (ℕ+ × ℕ+) →₀ ℕ :=
  Finsupp.embDomain (rowFinEmb r₀ m) (TauCeti.partWeight (Fin m) μ)
private theorem rowPart_row (r₀ : ℕ+) {m : ℕ} (μ : m.Partition) :
    ∀ p ∈ (rowPart r₀ μ).support, p.1 = r₀ := fun p hp ↦ by
  rw [rowPart, Finsupp.support_embDomain, mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl
private theorem coeff_row_eq_of_partWeight {R : Type*} [CommRing R] {f : PSym R} {r₀ : ℕ+}
    {e₁ e₂ : (ℕ+ × ℕ+) →₀ ℕ} (h1 : ∀ p ∈ e₁.support, p.1 ≠ r₀) (h2 : ∀ p ∈ e₂.support, p.1 = r₀)
    {m : ℕ} (hm : e₂.degree = m) :
    f.1.coeff (e₁ + rowPart r₀ (TauCeti.weightPartition (rowComap r₀ (colSup e₂) e₂)
      ((rowComap_deg_card h2 le_rfl).1.trans hm))) = f.1.coeff (e₁ + e₂) := by
  classical
  let μ := TauCeti.weightPartition (rowComap r₀ (colSup e₂) e₂)
    ((rowComap_deg_card h2 le_rfl).1.trans hm)
  let u₀ := rowPart r₀ μ; let N := max (colSup e₂) m; have hu0_row := rowPart_row r₀ μ
  have hu0_col : colSup u₀ ≤ m := Finset.sup_le fun p hp ↦ by
    dsimp only [u₀] at hp; rw [rowPart, Finsupp.support_embDomain, mem_map] at hp
    rcases hp with ⟨k, _, rfl⟩; exact k.isLt
  let v₁ := rowComap r₀ N e₂; let v₂ := rowComap r₀ N u₀
  have hdeg1 : v₁.degree = m := (rowComap_deg_card h2 (le_max_left _ _)).1.trans hm
  have hparts : Multiset.map v₂ v₂.support.val = μ.parts := by
    rw [multiset_rowComap_eq hu0_row (hu0_col.trans (le_max_right _ _)),
      ← multiset_rowComap_eq hu0_row hu0_col, show rowComap r₀ m u₀ = TauCeti.partWeight (Fin m) μ
        from Finsupp.ext fun k ↦ Finsupp.embDomain_apply_self _ _ _]
    have hcard : μ.parts.card ≤ Fintype.card (Fin m) := by simpa using μ.card_parts_le
    rw [← TauCeti.weightPartition_parts _ (TauCeti.degree_partWeight μ hcard),
      TauCeti.weightPartition_partWeight μ (TauCeti.degree_partWeight μ hcard)]
  have hdeg2 : v₂.degree = m :=
    (Finsupp.degree_apply _).trans ((congrArg Multiset.sum hparts).trans μ.parts_sum)
  have hwp : TauCeti.weightPartition v₁ hdeg1 = TauCeti.weightPartition v₂ hdeg2 :=
    Nat.Partition.ext <| by rw [TauCeti.weightPartition_parts, TauCeti.weightPartition_parts,
      hparts, TauCeti.weightPartition_parts, multiset_rowComap_eq h2 (le_max_left _ _),
      multiset_rowComap_eq h2 le_rfl]
  obtain ⟨σ₁, hσ₁⟩ := TauCeti.exists_perm_mapDomain_eq_partWeight v₁ hdeg1
  obtain ⟨σ₂, hσ₂⟩ := TauCeti.exists_perm_mapDomain_eq_partWeight v₂ hdeg2
  have hmap : Finsupp.mapDomain (σ₂.symm * σ₁) v₁ = v₂ := by
    rw [Equiv.Perm.coe_mul, Finsupp.mapDomain_comp, hσ₁, hwp, ← hσ₂, ← Finsupp.mapDomain_comp]; simp
  rw [← (mem_PSym_iff.mp f.2).2 r₀ (extendFinPerm (σ₂.symm * σ₁)) (e₁ + e₂), Finsupp.mapDomain_add,
    (Finsupp.mapDomain_congr fun p hp ↦ by simp [h1 p hp]).trans Finsupp.mapDomain_id]
  conv_rhs =>
    rw [← embDomain_rowComap h2 (le_max_left _ _), mapDomain_rowPerm_embDomain, hmap,
      embDomain_rowComap hu0_row (hu0_col.trans (le_max_right _ _))]
private theorem rowFilter_add_eq {K : ℕ} {r₀ : ℕ+} (hr₀ : (r₀ : ℕ) = K + 1)
    {e : (ℕ+ × ℕ+) →₀ ℕ} (hle : ∀ p ∈ e.support, (p.1 : ℕ) ≤ r₀) :
    (e.filter fun p ↦ (p.1 : ℕ) ≤ K) + (e.filter fun p ↦ p.1 = r₀) = e := by
  ext p; simp only [Finsupp.add_apply, Finsupp.filter_apply]; by_cases hp : p ∈ e.support
  · have := hle p hp; by_cases hpk : (p.1 : ℕ) ≤ K
    · rw [ite_eq_left hpk, ite_eq_right fun h ↦ by rw [h, hr₀] at hpk; omega, add_zero]
    · rw [ite_eq_right hpk, ite_eq_left (PNat.eq (by omega) : p.1 = r₀), zero_add]
  · simp [Finsupp.notMem_support_iff.mp hp]
private theorem coeff_mul_rowSupported {R : Type*} [CommRing R] {K : ℕ} {r₀ : ℕ+} {a b : PSym R}
    (hr₀ : (r₀ : ℕ) = K + 1) (ha : ∀ e, a.1.coeff e ≠ 0 → ∀ p ∈ e.support, (p.1 : ℕ) ≤ K)
    (hb : ∀ e, b.1.coeff e ≠ 0 → ∀ p ∈ e.support, p.1 = r₀) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (a * b).1.coeff e = if ∀ p ∈ e.support, (p.1 : ℕ) ≤ r₀ then
      a.1.coeff (e.filter fun p ↦ (p.1 : ℕ) ≤ K) * b.1.coeff (e.filter fun p ↦ p.1 = r₀)
      else 0 := by
  classical
  rw [Subalgebra.coe_mul, coeff_mul]; split_ifs with hle
  · refine sum_eq_single (f := fun x ↦ a.1.coeff x.1 * b.1.coeff x.2)
      (e.filter fun p ↦ (p.1 : ℕ) ≤ K, e.filter fun p ↦ p.1 = r₀)
      (fun ⟨u, v⟩ hmem hne ↦ by_contra fun hprod ↦ hne ?_)
      fun hnm ↦ absurd (mem_antidiagonal.mpr (rowFilter_add_eq hr₀ hle)) hnm
    have hu := left_ne_zero_of_mul hprod; have hv := right_ne_zero_of_mul hprod
    have hpt (p : ℕ+ × ℕ+) : u p = (e.filter fun q ↦ (q.1 : ℕ) ≤ K) p ∧
        v p = (e.filter fun q ↦ q.1 = r₀) p := by
      have huv : u p + v p = e p := by rw [← Finsupp.add_apply, mem_antidiagonal.mp hmem]
      rw [Finsupp.filter_apply, Finsupp.filter_apply]; by_cases hpk : (p.1 : ℕ) ≤ K
      · have hne_r : p.1 ≠ r₀ := fun h ↦ by rw [h, hr₀] at hpk; omega
        have hv0 : v p = 0 := by_contra fun h ↦
          hne_r (hb v hv p (Finsupp.mem_support_iff.mpr h))
        exact ⟨by rw [← huv, hv0, add_zero, ite_eq_left hpk], by rw [hv0, ite_eq_right hne_r]⟩
      · have hu0 : u p = 0 := by_contra fun h ↦ hpk (ha u hu p (Finsupp.mem_support_iff.mpr h))
        by_cases hpr : p.1 = r₀
        · exact ⟨by rw [hu0, ite_eq_right hpk], by rw [← huv, hu0, zero_add, ite_eq_left hpr]⟩
        · have hv0 : v p = 0 := by_contra fun h ↦ hpr (hb v hv p (Finsupp.mem_support_iff.mpr h))
          exact ⟨by rw [hu0, ite_eq_right hpk], by rw [hv0, ite_eq_right hpr]⟩
    exact Prod.ext (Finsupp.ext fun p ↦ (hpt p).1) (Finsupp.ext fun p ↦ (hpt p).2)
  · refine sum_eq_zero fun ⟨u, v⟩ hmem ↦ by_contra fun hprod ↦ hle fun p hp ↦ ?_
    rw [← mem_antidiagonal.mp hmem] at hp
    rcases mem_union.mp (Finsupp.support_add hp) with hpu | hpv
    exacts [(ha u (left_ne_zero_of_mul hprod) p hpu).trans (by omega),
      by rw [hb v (right_ne_zero_of_mul hprod) p hpv]]
private noncomputable def peelSlice {R : Type*} [CommRing R] (f : PSym R) (D K m : ℕ)
    (r₀ : ℕ+) (hr₀ : (r₀ : ℕ) = K + 1) (μ : m.Partition)
    (hD : ∀ e, f.1.coeff e ≠ 0 → monoDeg e ≤ D) : PSym R :=
  ⟨fun e ↦ if ∀ p ∈ e.support, (p.1 : ℕ) ≤ K then f.1.coeff (e + rowPart r₀ μ) else 0, by
    classical
    refine mem_PSym_iff.mpr ⟨⟨D, fun e he ↦ ?_⟩, fun a σ e ↦ ?_⟩
    · change (if _ then _ else (0 : R)) ≠ 0 at he; by_cases hk : ∀ p ∈ e.support, (p.1 : ℕ) ≤ K
      exacts [by rw [ite_eq_left hk] at he; exact le_trans (by simp [monoDeg_add]) (hD _ he),
        absurd rfl (ite_eq_right hk ▸ he)]
    · change (if _ then _ else _) = (if _ then _ else _)
      have hiff := forall_support_mapDomain_rowPerm (fun x ↦ (x : ℕ) ≤ K) a σ e
      by_cases hk : ∀ p ∈ e.support, (p.1 : ℕ) ≤ K
      · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]; by_cases ha : (a : ℕ) ≤ K
        · have har : a ≠ r₀ := fun h ↦ by rw [h, hr₀] at ha; omega
          have hu_fix : Finsupp.mapDomain (rowPerm a σ) (rowPart r₀ μ) = rowPart r₀ μ :=
            (Finsupp.mapDomain_congr fun p hp ↦ by
              simp [(rowPart_row r₀ μ p hp).symm ▸ har.symm]).trans Finsupp.mapDomain_id
          rw [← (mem_PSym_iff.mp f.2).2 a σ (e + rowPart r₀ μ), Finsupp.mapDomain_add, hu_fix]
        · rw [(Finsupp.mapDomain_congr fun p hp ↦ by
            have hle := hk p hp; simp [show p.1 ≠ a from fun h ↦ ha (h ▸ hle)]).trans
              Finsupp.mapDomain_id]
      · rw [ite_eq_right (fun h ↦ hk (hiff.mp h)), ite_eq_right hk]⟩
private theorem rowBounded_mem_adjoin_rowEmbed {R : Type*} [CommRing R] :
    ∀ (K : ℕ) (f : PSym R), (∀ e, f.1.coeff e ≠ 0 → ∀ p ∈ e.support, (p.1 : ℕ) ≤ K) →
      f ∈ Algebra.adjoin R (Set.range fun x : ℕ+ × Σ m : ℕ, TauCeti.stableSymmetricSubmodule R m ↦
        rowEmbed R x.1 (DirectSum.of _ x.2.1 x.2.2)) := by
  classical
  intro K; induction K with
  | zero =>
    intro f hf; suffices f = algebraMap R (PSym R) (f.1.coeff 0) from
      this ▸ Subalgebra.algebraMap_mem _ _
    ext e; rcases eq_or_ne e 0 with rfl | he
    · simp [MvPowerSeries.algebraMap_apply]
    · rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, coeff_C_of_ne_zero he]
      by_contra hne; obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr he
      have := hf e hne p hp; have := p.1.pos; omega
  | succ K ih =>
    intro f hf; let r₀ : ℕ+ := ⟨K + 1, Nat.succ_pos K⟩; obtain ⟨D, hD⟩ := (mem_PSym_iff.mp f.2).1
    let g (m : ℕ) (μ : m.Partition) : PSym R := peelSlice f D K m r₀ rfl μ hD
    have hgK (m : ℕ) (μ : m.Partition) :
        ∀ e, (g m μ).1.coeff e ≠ 0 → ∀ p ∈ e.support, (p.1 : ℕ) ≤ K := fun e he p hp ↦ by
      change (if _ then _ else (0 : R)) ≠ 0 at he
      exact by_contra fun hgt ↦ he (ite_eq_right fun h ↦ hgt (h p hp))
    have hm_row (m : ℕ) (μ : m.Partition) :
        ∀ e, (rowEmbed R r₀ (DirectSum.of _ m (TauCeti.stableMsymm R μ))).1.coeff e ≠ 0 →
          ∀ p ∈ e.support, p.1 = r₀ := fun e he p hp ↦
      by_contra fun hne ↦ he (coeff_rowEmbed_of_ne_row r₀ _ ⟨p, hp, hne⟩)
    have hsum : f = ∑ m ∈ range (D + 1), ∑ μ : m.Partition,
        g m μ * rowEmbed R r₀ (DirectSum.of _ m (TauCeti.stableMsymm R μ)) := by
      ext e; change f.1.coeff e = ((PSym R).val (∑ m ∈ range (D + 1), _)).coeff e
      rw [map_sum, map_sum]; simp_rw [map_sum,
        show ∀ y : PSym R, coeff e ((PSym R).val y) = y.1.coeff e from fun _ ↦ rfl,
        coeff_mul_rowSupported (rfl : (r₀ : ℕ) = K + 1) (hgK _ _) (hm_row _ _)]
      by_cases hk1 : ∀ p ∈ e.support, (p.1 : ℕ) ≤ r₀
      · simp_rw [ite_eq_left hk1]
        let e₁ := e.filter fun p ↦ (p.1 : ℕ) ≤ K; let e₂ := e.filter fun p ↦ p.1 = r₀
        have he_split := rowFilter_add_eq (rfl : (r₀ : ℕ) = K + 1) hk1
        have h1 : ∀ p ∈ e₁.support, (p.1 : ℕ) ≤ K := fun p hp ↦ (mem_filter.mp hp).2
        have h2 : ∀ p ∈ e₂.support, p.1 = r₀ := fun p hp ↦ (mem_filter.mp hp).2
        let m₀ := e₂.degree
        let μ₀ : m₀.Partition :=
          TauCeti.weightPartition (rowComap r₀ (colSup e₂) e₂) (rowComap_deg_card h2 le_rfl).1
        by_cases hmD : m₀ ≤ D
        · symm; refine (sum_eq_single m₀ (fun m _ hne ↦ sum_eq_zero fun μ _ ↦ by
              rw [coeff_rowEmbed_of_stableMsymm, dite_eq_right fun hc ↦ hne hc.2.symm, mul_zero])
            fun hnm ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hmD)) hnm).trans ?_
          refine (sum_eq_single μ₀ (fun μ _ hne ↦ by
              rw [coeff_rowEmbed_of_stableMsymm, dite_eq_left ⟨h2, rfl⟩, ite_eq_right hne.symm,
                mul_zero]) fun hnm ↦ absurd (mem_univ μ₀) hnm).trans ?_
          rw [coeff_rowEmbed_of_stableMsymm, dite_eq_left ⟨h2, rfl⟩, ite_eq_left rfl, mul_one]
          change (if _ then f.1.coeff (e₁ + rowPart r₀ μ₀) else 0) = f.1.coeff e
          rw [ite_eq_left h1, coeff_row_eq_of_partWeight (fun p hp h ↦ by
            have := h1 p hp; rw [h] at this; dsimp [r₀] at this; omega) h2 rfl, he_split]
        · have hf0 : f.1.coeff e = 0 := by_contra fun hne ↦ hmD <|
            (le_trans (Nat.le_mul_of_pos_left _ r₀.pos) (by
              rw [← he_split, monoDeg_add, monoDeg_of_row h2]
              exact Nat.le_add_left _ _)).trans (hD e hne)
          rw [hf0]; symm; refine sum_eq_zero fun m hm ↦ sum_eq_zero fun μ _ ↦ ?_
          rw [coeff_rowEmbed_of_stableMsymm,
            dite_eq_right fun hc ↦ absurd hc.2.symm (by
              have := mem_range.mp hm; dsimp only [m₀, e₂] at hmD; omega), mul_zero]
      · simp_rw [ite_eq_right hk1, sum_const_zero]
        exact by_contra fun hne ↦ hk1 fun p hp ↦ hf e hne p hp
    rw [hsum]; refine Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.sum_mem _ fun μ _ ↦
      Subalgebra.mul_mem _ (ih (g m μ) (hgK m μ)) (Algebra.subset_adjoin ⟨⟨r₀, ⟨m, _⟩⟩, rfl⟩)

/-! ### Block-exponent conversions for `PolyType` and `MvPolynomial (ℕ+ × ℕ+) R` -/

/-- Build a canonical `PolyType` from a multiset of blocks. -/
def typeOfMultiset (M : Multiset PolyBlock) : PolyType ((M.map PolyBlock.size).sum) where
  toPolyComp :=
    { blocks := M.sort (· ≤ ·)
      mult_sorted := List.pairwise_map.mpr
        ((Multiset.pairwise_sort M (· ≤ ·)).imp fun h ↦ PolyBlock.mult_le_of_le h)
      sum_size := by rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq] }
  sorted := Multiset.pairwise_sort M (· ≤ ·)
/-- Weighted degree `∑_{(d, r)} d * r * e (d, r)` on block-exponent vectors. -/
def blockWeight (e : (ℕ+ × ℕ+) →₀ ℕ) : ℕ := e.sum fun p k ↦ (p.1 : ℕ) * (p.2 : ℕ) * k
theorem finsuppToPolyType_sum_size (e : (ℕ+ × ℕ+) →₀ ℕ) :
    ((e.toMultiset.map fun p ↦ (⟨p.1, p.2⟩ : PolyBlock)).map PolyBlock.size).sum =
      blockWeight e := by
  refine Finsupp.induction e (by simp [blockWeight]) fun p k e _ _ ih ↦ ?_
  rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.map_add, Multiset.map_add,
    Multiset.sum_add, ih, Multiset.map_nsmul, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.map_singleton, Multiset.sum_singleton, polyBlock_size_eq,
    smul_eq_mul, blockWeight, blockWeight,
    Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _)]
  dsimp only; ring
/-- Convert a block-exponent vector `e : (ℕ+ × ℕ+) →₀ ℕ` into a canonical `PolyType`. -/
def finsuppToPolyType (e : (ℕ+ × ℕ+) →₀ ℕ) : PolyType (blockWeight e) :=
  (finsuppToPolyType_sum_size e) ▸ typeOfMultiset (e.toMultiset.map fun p ↦ ⟨p.1, p.2⟩)
/-- Convert a `PolyType n` into its block-exponent vector `(ℕ+ × ℕ+) →₀ ℕ`. -/
def polyTypeToFinsupp {n : ℕ} (τ : PolyType n) : (ℕ+ × ℕ+) →₀ ℕ :=
  Multiset.toFinsupp ((τ.toPolyComp.blocks : Multiset PolyBlock).map fun b ↦ (b.deg, b.mult))
private theorem polyTypeToFinsupp_cast {a b : ℕ} (h : a = b) (τ : PolyType a) :
    polyTypeToFinsupp (h ▸ τ) = polyTypeToFinsupp τ := by subst h; rfl
theorem polyTypeToFinsupp_finsuppToPolyType (e : (ℕ+ × ℕ+) →₀ ℕ) :
    polyTypeToFinsupp (finsuppToPolyType e) = e := by
  let M : Multiset PolyBlock := e.toMultiset.map fun p ↦ ⟨p.1, p.2⟩
  rw [finsuppToPolyType, polyTypeToFinsupp_cast, polyTypeToFinsupp,
    show ((typeOfMultiset M).toPolyComp.blocks : Multiset PolyBlock) = M from
      Multiset.sort_eq M (· ≤ ·), Multiset.map_map]; simp [Finsupp.toMultiset_toFinsupp]
private theorem evalType_cast {R : Type*} [CommRing R] (F : ℕ → PSym R) {m n : ℕ} (h : m = n)
    (τ : PolyType m) : evalType F (h ▸ τ) = evalType F τ := by subst h; rfl
theorem aeval_P_monomial {R : Type*} [CommRing R] (e : (ℕ+ × ℕ+) →₀ ℕ) :
    MvPolynomial.aeval (fun p : ℕ+ × ℕ+ ↦ evalBlock (PGen R) ⟨p.1, p.2⟩)
        (MvPolynomial.monomial e (1 : R)) = evalType (PGen R) (finsuppToPolyType e) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul]
  let g : ℕ+ × ℕ+ → PSym R := fun p ↦ evalBlock (PGen R) ⟨p.1, p.2⟩
  have hprod : (e.prod fun p k ↦ g p ^ k) = (e.toMultiset.map g).prod := by
    refine Finsupp.induction e (by simp) fun p k e' _ hk0 ih ↦ ?_
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod, Finsupp.support_single _ hk0, prod_singleton, Finsupp.single_eq_same, ih,
      Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.map_add, Multiset.prod_add,
      Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton, Multiset.prod_singleton]
  let M : Multiset PolyBlock := e.toMultiset.map fun p ↦ ⟨p.1, p.2⟩
  rw [hprod, finsuppToPolyType, evalType_cast, evalType_def, evalComp_def, ← Multiset.prod_coe,
    ← Multiset.map_coe, show ((typeOfMultiset M).toPolyComp.blocks : Multiset PolyBlock) = M from
      Multiset.sort_eq M (· ≤ ·), Multiset.map_map]; rfl
private theorem exists_evalType_of_mem_closure (R : Type*) [CommRing R] {g : PSym R}
    (hg : g ∈ Submonoid.closure (Set.range (evalBlock (PGen R)))) :
    ∃ (k : ℕ) (τ : PolyType k), g = evalType (PGen R) τ := by
  induction hg using Submonoid.closure_induction with
  | mem _ hx => rcases hx with ⟨b, rfl⟩; exact ⟨_, psort (PolyComp.single b.deg b.mult),
      by rw [← evalComp_eq_evalType_psort, evalComp_single]⟩
  | one => exact ⟨0, PolyType.empty, rfl⟩
  | mul _ _ _ _ hx hy =>
    rcases hx with ⟨k₁, τ₁, rfl⟩; rcases hy with ⟨k₂, τ₂, rfl⟩
    let M : Multiset PolyBlock := (τ₁.toPolyComp.blocks ++ τ₂.toPolyComp.blocks : List PolyBlock)
    refine ⟨k₁ + k₂, (by simp [M, τ₁.toPolyComp.sum_size, τ₂.toPolyComp.sum_size] :
        (M.map PolyBlock.size).sum = k₁ + k₂) ▸ typeOfMultiset M, ?_⟩
    rw [evalType_cast, evalType_def, evalComp_def, evalType_def, evalComp_def, evalType_def,
      evalComp_def, ← List.prod_append, ← List.map_append]
    exact ((Multiset.coe_eq_coe.mp (Multiset.sort_eq M (· ≤ ·))).map _).prod_eq.symm
private theorem val_evalType {R : Type*} [CommRing R] (F : ℕ → PSym R) {n : ℕ} (τ : PolyType n) :
    (evalType F τ).1 =
      ∏ i : Fin τ.toPolyComp.blocks.length, (evalBlock F τ.toPolyComp.blocks[i]).1 := by
  change (PSym R).val (evalComp F τ.toPolyComp) = _
  rw [evalComp_def, map_list_prod, List.map_map,
    ← List.ofFn_getElem_eq_map _ (⇑(PSym R).val ∘ evalBlock F), List.prod_ofFn]; rfl
private def diagCoord {n : ℕ} (τ : PolyType n) (i : Fin τ.toPolyComp.blocks.length) : ℕ+ × ℕ+ :=
  (τ.toPolyComp.blocks[i].deg, ⟨i.1 + 1, Nat.succ_pos _⟩)
private theorem diagCoord_inj {n : ℕ} (τ : PolyType n) : Function.Injective (diagCoord τ) :=
  fun _ _ hij ↦ Fin.ext (Nat.succ.inj (congrArg (fun p : ℕ+ × ℕ+ ↦ (p.2 : ℕ)) hij))
private noncomputable def diagExp {n : ℕ} (τ : PolyType n) : (ℕ+ × ℕ+) →₀ ℕ :=
  ∑ i : Fin τ.toPolyComp.blocks.length,
    Finsupp.single (diagCoord τ i) (τ.toPolyComp.blocks[i].mult : ℕ)
private theorem diagExp_apply {n : ℕ} (τ : PolyType n) (i : Fin τ.toPolyComp.blocks.length) :
    diagExp τ (diagCoord τ i) = (τ.toPolyComp.blocks[i].mult : ℕ) := by
  classical
  dsimp only [diagExp]; rw [Finsupp.finsetSum_apply, sum_eq_single i (fun _ _ hji ↦
    Finsupp.single_eq_of_ne fun h ↦ hji (diagCoord_inj τ h).symm) (fun hm ↦ absurd (mem_univ i) hm)]
  simp
private theorem diagExp_support {n : ℕ} (τ : PolyType n) :
    (diagExp τ).support = Finset.univ.map ⟨diagCoord τ, diagCoord_inj τ⟩ := by
  classical
  ext x; rw [Finsupp.mem_support_iff, mem_map]; refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [diagExp, Finsupp.finsetSum_apply] at hx
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact ⟨i, mem_univ _, by_contra fun hne ↦ hi (Finsupp.single_eq_of_ne (Ne.symm hne))⟩
  · rintro ⟨i, _, rfl⟩; dsimp only [Function.Embedding.coeFn_mk]
    rw [diagExp_apply]; exact τ.toPolyComp.blocks[i].mult.ne_zero
private theorem coeff_evalType_P_ne_of_max (R : Type*) [CommRing R] {n : ℕ} {τ₀ τ : PolyType n}
    (hne₀ : τ ≠ τ₀) (hlen : τ.toPolyComp.blocks.length ≤ τ₀.toPolyComp.blocks.length)
    (hmaxD : τ.toPolyComp.blocks.length = τ₀.toPolyComp.blocks.length →
      (τ.toPolyComp.blocks.map fun b ↦ (b.deg : ℕ)).sum ≤
        (τ₀.toPolyComp.blocks.map fun b ↦ (b.deg : ℕ)).sum) :
    (evalType (PGen R) τ).1.coeff (diagExp τ₀) = 0 := by
  classical
  rw [val_evalType, coeff_prod]; refine sum_eq_zero fun l hl ↦ by_contra fun hprod ↦ hne₀ ?_
  have hl_sum := (mem_finsuppAntidiag.mp hl).1
  let m := τ.toPolyComp.blocks.length; let m₀ := τ₀.toPolyComp.blocks.length
  let b := fun i : Fin m ↦ τ.toPolyComp.blocks[i]
  choose p hp_eq hp_dvd using fun i : Fin m ↦ pgenCoeffNat_ne_zero_iff.mp fun h0 ↦
    hprod (prod_eq_zero (mem_univ i) (by rw [coeff_evalBlock_PGen_eq, h0, Nat.cast_zero]))
  let v := fun i ↦ (b i).mult * ((b i).deg / ((p i).1 : ℕ))
  have hv_pos (i : Fin m) : 0 < v i :=
    Nat.mul_pos (b i).mult.pos (Nat.div_pos (Nat.le_of_dvd (b i).deg.pos (hp_dvd i)) (p i).1.pos)
  have hsub : (diagExp τ₀).support ⊆ Finset.univ.image p := fun x hx ↦ by
    rw [Finsupp.mem_support_iff, ← hl_sum, Finsupp.finsetSum_apply] at hx
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact mem_image.mpr ⟨i, mem_univ _, by_contra fun h ↦
      hi (by rw [hp_eq i]; exact Finsupp.single_eq_of_ne (Ne.symm h))⟩
  have hp_mem (i : Fin m) : p i ∈ (diagExp τ₀).support := Finsupp.mem_support_iff.mpr <| by
    rw [← hl_sum, Finsupp.finsetSum_apply]
    exact ne_of_gt ((hv_pos i).trans_le (le_trans (by rw [hp_eq i, Finsupp.single_eq_same])
      (single_le_sum (f := fun j ↦ l j (p i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))))
  have hcard₀ : (diagExp τ₀).support.card = m₀ := by rw [diagExp_support, card_map, card_fin]
  have hm_eq : m = m₀ :=
    le_antisymm hlen (hcard₀ ▸ (card_le_card hsub).trans (card_image_le.trans (by simp)))
  have hp_inj : Function.Injective p := fun i j hij ↦ card_image_iff.mp (le_antisymm card_image_le
    ((card_fin m).symm ▸ (hm_eq.trans hcard₀.symm).le.trans (card_le_card hsub)))
    (mem_univ i) (mem_univ j) hij
  have hσ_ex (i : Fin m) : ∃ j : Fin m₀, diagCoord τ₀ j = p i := by
    obtain ⟨j, _, hj⟩ := mem_map.mp (diagExp_support τ₀ ▸ hp_mem i); exact ⟨j, hj⟩
  choose σ hσ_eq using hσ_ex
  let eσ : Fin m ≃ Fin m₀ := Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨fun i j hij ↦ hp_inj (by rw [← hσ_eq i, ← hσ_eq j, hij]), by simp [hm_eq]⟩)
  have hdeg_le (i : Fin m) : (τ₀.toPolyComp.blocks[σ i].deg : ℕ) ≤ (b i).deg :=
    (show ((p i).1 : ℕ) = τ₀.toPolyComp.blocks[σ i].deg from by rw [← hσ_eq i]; rfl) ▸
      Nat.le_of_dvd (b i).deg.pos (hp_dvd i)
  have hsum_fn : ∀ {k : ℕ} (t : PolyType k), (t.toPolyComp.blocks.map fun x ↦ (x.deg : ℕ)).sum =
      ∑ j : Fin t.toPolyComp.blocks.length, (t.toPolyComp.blocks[j].deg : ℕ) := fun t ↦ by
    rw [← List.ofFn_getElem_eq_map t.toPolyComp.blocks fun x ↦ (x.deg : ℕ), List.sum_ofFn]; rfl
  have hdeg_sum_eq :
      ∑ i : Fin m, (τ₀.toPolyComp.blocks[σ i].deg : ℕ) = ∑ i : Fin m, ((b i).deg : ℕ) :=
    le_antisymm (sum_le_sum fun i _ ↦ hdeg_le i) (by
      rw [← hsum_fn τ, Fintype.sum_equiv eσ (fun i ↦ (τ₀.toPolyComp.blocks[σ i].deg : ℕ))
        (fun j ↦ (τ₀.toPolyComp.blocks[j].deg : ℕ)) fun _ ↦ rfl, ← hsum_fn τ₀]
      exact hmaxD hm_eq)
  have hdeg_eq (i : Fin m) : (b i).deg = τ₀.toPolyComp.blocks[σ i].deg := PNat.eq
    ((sum_eq_sum_iff_of_le (fun i _ ↦ hdeg_le i)).mp hdeg_sum_eq i (mem_univ i)).symm
  have hmult_eq (i : Fin m) : (b i).mult = τ₀.toPolyComp.blocks[σ i].mult := by
    have he0_pi : diagExp τ₀ (p i) = v i := by
      rw [← hl_sum, Finsupp.finsetSum_apply, sum_eq_single i (fun j _ hji ↦ by
        rw [hp_eq j, Finsupp.single_eq_of_ne fun h ↦ hji (hp_inj h.symm)])
        (fun hm ↦ absurd (mem_univ i) hm), hp_eq i, Finsupp.single_eq_same]
    have hvi : v i = (b i).mult := by
      dsimp only [v]; rw [show ((p i).1 : ℕ) = (b i).deg by rw [← hσ_eq i, hdeg_eq i]; rfl,
        Nat.div_self (b i).deg.pos, mul_one]
    exact PNat.eq (hvi.symm.trans (he0_pi.symm.trans (by rw [← hσ_eq i, diagExp_apply])))
  have hl {k : ℕ} (t : PolyType k) : (t.toPolyComp.blocks : Multiset PolyBlock) =
      (univ : Finset (Fin t.toPolyComp.blocks.length)).val.map fun i ↦ t.toPolyComp.blocks[i] := by
    rw [val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map]
    exact congrArg _ (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
  refine PolyType.blocks_eq_of_perm (Multiset.coe_eq_coe.mp ?_)
  rw [hl τ, hl τ₀, Multiset.map_congr rfl fun i _ ↦ PolyBlock.ext (hdeg_eq i) (hmult_eq i),
    ← show (univ.map eσ.toEmbedding : Finset (Fin m₀)) = univ from Finset.ext fun _ ↦ by simp,
    Finset.map_val, Multiset.map_map]; rfl
private theorem coeff_evalType_P_diag (R : Type*) [CommRing R] {n : ℕ} (τ₀ : PolyType n) :
    ∃ K : ℕ, 0 < K ∧ (evalType (PGen R) τ₀).1.coeff (diagExp τ₀) = (K : R) := by
  classical
  let f₀ : Fin τ₀.toPolyComp.blocks.length → (ℕ+ × ℕ+) →₀ ℕ := fun i ↦
    Finsupp.single (diagCoord τ₀ i) (τ₀.toPolyComp.blocks[i].mult : ℕ)
  let l₀ : Fin τ₀.toPolyComp.blocks.length →₀ ((ℕ+ × ℕ+) →₀ ℕ) :=
    Finsupp.equivFunOnFinite.symm f₀
  have hl₀_apply (i : Fin τ₀.toPolyComp.blocks.length) : l₀ i = f₀ i :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f₀) i
  have hl₀_mem : l₀ ∈ Finset.univ.finsuppAntidiag (diagExp τ₀) :=
    mem_finsuppAntidiag.mpr ⟨sum_congr rfl fun i _ ↦ hl₀_apply i, subset_univ _⟩
  refine ⟨∑ l ∈ Finset.univ.finsuppAntidiag (diagExp τ₀),
      ∏ i : Fin τ₀.toPolyComp.blocks.length, pgenCoeffNat τ₀.toPolyComp.blocks[i] (l i), ?_, ?_⟩
  · have hpos : 0 < ∏ i : Fin τ₀.toPolyComp.blocks.length,
        pgenCoeffNat τ₀.toPolyComp.blocks[i] (l₀ i) := prod_pos fun i _ ↦ by
      rw [hl₀_apply]
      have hs := pgenCoeffNat_single_dvd (b := τ₀.toPolyComp.blocks[i]) (p := diagCoord τ₀ i)
        dvd_rfl
      dsimp only [diagCoord, f₀] at hs ⊢
      rw [Nat.div_self τ₀.toPolyComp.blocks[i].deg.pos, mul_one] at hs
      rw [hs]; exact τ₀.toPolyComp.blocks[i].deg.pos
    exact hpos.trans_le (Finset.single_le_sum
      (f := fun l ↦
        ∏ i : Fin τ₀.toPolyComp.blocks.length, pgenCoeffNat τ₀.toPolyComp.blocks[i] (l i))
      (fun _ _ ↦ Nat.zero_le _) hl₀_mem)
  · rw [val_evalType, coeff_prod, Nat.cast_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_prod]
    exact prod_congr rfl fun i _ ↦ coeff_evalBlock_PGen_eq _ _

/-! ### Power-sum basis, polynomial freedom, and the involution `Ω` over `ℚ`-algebras -/

private noncomputable def rowPsum (R : Type*) [CommRing R] (k m : ℕ) : PSym R :=
  if h : 0 < k ∧ 0 < m then rowEmbed R ⟨k, h.1⟩ (DirectSum.of _ m (TauCeti.stablePsum R h.2.ne'))
  else 0
private theorem rowPsum_eq {R : Type*} [CommRing R] (k : ℕ+) (m : ℕ) (hm : m ≠ 0) :
    rowPsum R k m = rowEmbed R k (DirectSum.of _ m (TauCeti.stablePsum R hm)) := by
  simp [rowPsum, k.pos, Nat.pos_of_ne_zero hm, (PNat.eq rfl : (⟨(k : ℕ), k.pos⟩ : ℕ+) = k)]
private theorem evalBlock_PGen_eq_rowPsum {R : Type*} [CommRing R] (b : PolyBlock) :
    evalBlock (PGen R) b =
      ∑ k ∈ (b.deg : ℕ).divisors, (k : R) • rowPsum R k ((b.mult : ℕ) * (b.deg : ℕ) / k) := by
  rw [evalBlock_PGen_eq_sum_divisors, ← sum_attach (b.deg : ℕ).divisors]
  exact sum_congr rfl fun k _ ↦ congrArg ((k.1 : R) • ·) (rowPsum_eq ⟨k.1, _⟩ _ _).symm

section QAlgebra
variable (R : Type*) [CommRing R] [Algebra ℚ R]

private theorem rowPsum_rec {i r : ℕ} (hi : 0 < i) (hr : 0 < r) :
    rowPsum R i r = algebraMap ℚ R (i : ℚ)⁻¹ • (evalBlock (PGen R) ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ -
        ∑ k ∈ i.properDivisors, (k : R) • rowPsum R k (r * i / k)) := by
  have htri := evalBlock_PGen_eq_rowPsum (R := R) ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
  change _ = ∑ k ∈ i.divisors, (k : R) • rowPsum R k (r * i / k) at htri
  rw [← Nat.insert_self_properDivisors hi.ne', sum_insert Nat.self_notMem_properDivisors,
    Nat.mul_div_cancel _ hi] at htri
  rw [← eq_sub_of_add_eq htri.symm, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℚ)).mpr hi.ne'), map_one, one_smul]
private theorem rowPsum_mem_adjoin_P : ∀ (i r : ℕ), 0 < i → 0 < r →
    rowPsum R i r ∈ Algebra.adjoin R (Set.range (evalBlock (PGen R))) := by
  intro i; induction i using Nat.strong_induction_on with | _ i ih =>
  intro r hi hr; rw [rowPsum_rec R hi hr]
  refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_range_self _))
    (Subalgebra.sum_mem _ fun k hk ↦ Subalgebra.smul_mem _ ?_ _)) _
  have hd := Nat.properDivisors_subset_divisors hk
  have hkd := Nat.dvd_of_mem_divisors hd; have hk_pos := Nat.pos_of_mem_divisors hd
  exact ih k (Nat.mem_properDivisors.mp hk).2 _ hk_pos
    (by rw [Nat.mul_div_assoc _ hkd]
        exact Nat.mul_pos hr (Nat.div_pos (Nat.le_of_dvd hi hkd) hk_pos))
/-- Every row-embedded `p_r(x_{i*})` lies in the `R`-subalgebra generated by `{P_{d^r}}`. -/
theorem rowEmbed_stablePsum_mem_adjoin_P (i r : ℕ+) :
    rowEmbed R i (DirectSum.of _ (r : ℕ) (TauCeti.stablePsum R r.ne_zero)) ∈
      Algebra.adjoin R (Set.range (evalBlock (PGen R))) := by
  rw [← rowPsum_eq i r r.ne_zero]; exact rowPsum_mem_adjoin_P R i r i.pos r.pos
/-- Over a `ℚ`-algebra `R`, the blocks `{P_{d^r}}` generate `PSym R` as an `R`-algebra. -/
theorem adjoin_evalBlock_P_eq_top : Algebra.adjoin R (Set.range (evalBlock (PGen R))) = ⊤ := by
  rw [eq_top_iff]; intro f _
  have hrow : ∀ (i : ℕ+) (m : ℕ) (g : TauCeti.stableSymmetricSubmodule R m),
      rowEmbed R i (DirectSum.of _ m g) ∈ Algebra.adjoin R (Set.range (evalBlock (PGen R))) := by
    intro i m g; rw [← (TauCeti.stablePsumBasis R m).sum_repr g, map_sum, map_sum]
    refine Subalgebra.sum_mem _ fun μ _ ↦ ?_
    rw [DirectSum.of_smul, map_smul]; refine Subalgebra.smul_mem _ ?_ _
    rw [TauCeti.stablePsumBasis_apply, TauCeti.SymmetricFunction.of_stablePsumPart_bases,
      map_multiset_prod, Multiset.map_pmap]
    refine Subalgebra.multiset_prod_mem _ fun x hx ↦ ?_
    rcases Multiset.mem_pmap.mp hx with ⟨k, hk, rfl⟩
    exact rowEmbed_stablePsum_mem_adjoin_P R i ⟨k, μ.parts_pos hk⟩
  obtain ⟨N, hN⟩ := sum_homPart f; rw [hN]; refine Subalgebra.sum_mem _ fun n _ ↦ ?_
  refine Algebra.adjoin_le (by rintro _ ⟨⟨i, ⟨m, g⟩⟩, rfl⟩; exact hrow i m g)
    (rowBounded_mem_adjoin_rowEmbed n _ fun e he p hp ↦ (Nat.le_mul_of_pos_right _
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))).trans ((single_le_sum
        (f := fun q ↦ (q.1 : ℕ) * e q) (fun _ _ ↦ Nat.zero_le _) hp).trans_eq ((homPart n f).2 he)))
/-- Over a `ℚ`-algebra `R`, `{P_τ : τ ∈ PolyType n}` spans `PSymDeg R n`. -/
theorem span_evalType_P (n : ℕ) :
    Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType (PGen R) τ)) = PSymDeg R n := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨τ, h⟩ ↦
    h ▸ evalType_mem_PSymDeg PGen_mem_PSymDeg τ) fun f hf ↦ ?_
  have hadj : f ∈ Subalgebra.toSubmodule (Algebra.adjoin R (Set.range (evalBlock (PGen R)))) := by
    rw [Subalgebra.mem_toSubmodule, adjoin_evalBlock_P_eq_top]; exact Algebra.mem_top
  rw [Algebra.adjoin_eq_span] at hadj
  have himg : (homPart n f : PSym R) ∈
      Submodule.span R (Set.range (fun τ : PolyType n ↦ evalType (PGen R) τ)) := by
    clear hf; induction hadj using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, Submodule.coe_add]; exact add_mem hx hy
    | smul c _ _ hx => rw [map_smul, Submodule.coe_smul_of_tower]; exact Submodule.smul_mem _ c hx
    | mem g hg =>
      obtain ⟨k, τ, rfl⟩ := exists_evalType_of_mem_closure R hg
      rw [homPart_of_mem_PSymDeg (evalType_mem_PSymDeg PGen_mem_PSymDeg τ)]
      split_ifs with hk; exacts [by subst hk; exact Submodule.subset_span ⟨τ, rfl⟩, zero_mem _]
  rwa [homPart_of_mem_PSymDeg hf, ite_eq_left rfl] at himg
/-- Over a `ℚ`-algebra `R`, `{P_τ : τ ∈ PolyType n}` is `R`-linearly independent. -/
theorem linearIndependent_evalType_P (n : ℕ) :
    LinearIndependent R (fun τ : PolyType n ↦ evalType (PGen R) τ) := by
  classical
  rw [linearIndependent_iff']; intro s c hc; by_contra hne; push Not at hne
  let S := s.filter fun τ ↦ c τ ≠ 0; obtain ⟨τ, hτ, hcτ⟩ := hne
  obtain ⟨τ₁, hτ₁, hmaxL⟩ := exists_max_image S (·.toPolyComp.blocks.length)
    ⟨τ, mem_filter.mpr ⟨hτ, hcτ⟩⟩
  obtain ⟨τ₀, hτ₀, hmaxD⟩ := exists_max_image
    (S.filter fun τ ↦ τ.toPolyComp.blocks.length = τ₁.toPolyComp.blocks.length)
    (fun τ ↦ (τ.toPolyComp.blocks.map fun b ↦ (b.deg : ℕ)).sum) ⟨τ₁, mem_filter.mpr ⟨hτ₁, rfl⟩⟩
  have hτ₀S := (mem_filter.mp hτ₀).1; have hτ₀len := (mem_filter.mp hτ₀).2
  obtain ⟨K, hK_pos, hdiag⟩ := coeff_evalType_P_diag R τ₀
  have hzero : ∀ τ ∈ s, τ ≠ τ₀ → c τ * (evalType (PGen R) τ).1.coeff (diagExp τ₀) = 0 := by
    intro τ hτ hne₀; by_cases hτS : τ ∈ S
    · rw [coeff_evalType_P_ne_of_max R hne₀ ((hmaxL τ hτS).trans_eq hτ₀len.symm)
        fun h ↦ hmaxD τ (mem_filter.mpr ⟨hτS, h.trans hτ₀len⟩), mul_zero]
    · rw [by_contra fun h ↦ hτS (mem_filter.mpr ⟨hτ, h⟩), zero_mul]
  have hcoeff := congrArg (fun f : PSym R ↦ f.1.coeff (diagExp τ₀)) hc
  change ((PSym R).val (∑ τ ∈ s, c τ • evalType (PGen R) τ)).coeff (diagExp τ₀) = 0 at hcoeff
  rw [map_sum, map_sum] at hcoeff; simp only [map_smul, smul_eq_mul] at hcoeff
  change (∑ τ ∈ s, c τ * (evalType (PGen R) τ).1.coeff (diagExp τ₀)) = 0 at hcoeff
  rw [sum_eq_single τ₀ hzero (fun hnm ↦ absurd (mem_filter.mp hτ₀S).1 hnm), hdiag] at hcoeff
  have hinv : (K : R) * algebraMap ℚ R (K : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℚ)).mpr hK_pos.ne'), map_one]
  exact (mem_filter.mp hτ₀S).2 <| by
    simpa [mul_assoc, hinv] using congrArg (· * algebraMap ℚ R (K : ℚ)⁻¹) hcoeff
/-- The power-sum basis `(P_τ)_{τ ∈ PolyType n}` of `PSymDeg R n` over any `ℚ`-algebra `R`. -/
noncomputable def basisP (n : ℕ) : Module.Basis (PolyType n) R (PSymDeg R n) :=
  Module.Basis.mk
    (v := fun τ : PolyType n ↦ ⟨evalType (PGen R) τ, evalType_mem_PSymDeg PGen_mem_PSymDeg τ⟩)
    ((linearIndependent_evalType_P R n).of_comp (PSymDeg R n).subtype)
    ((Submodule.span_range_subtype_eq_top_iff (PSymDeg R n)
      (fun τ ↦ evalType_mem_PSymDeg PGen_mem_PSymDeg τ)).mpr (span_evalType_P R n)).ge
@[simp] theorem basisP_apply {n : ℕ} (τ : PolyType n) :
    (basisP R n τ : PSym R) = evalType (PGen R) τ := by simp [basisP]
/-- Over a `ℚ`-algebra `R`, evaluation `X (d, r) ↦ P_{d^r}` is bijective onto `PSym R`. -/
theorem algEquivMvPolynomialP_bijective : Function.Bijective
    (MvPolynomial.aeval (R := R) fun p : ℕ+ × ℕ+ ↦ evalBlock (PGen R) ⟨p.1, p.2⟩) := by
  let φ : MvPolynomial (ℕ+ × ℕ+) R →ₐ[R] PSym R :=
    MvPolynomial.aeval fun p : ℕ+ × ℕ+ ↦ evalBlock (PGen R) ⟨p.1, p.2⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr fun p hp ↦ MvPolynomial.ext _ _ fun e₀ ↦ ?_, ?_⟩
  · by_cases he₀ : e₀ ∈ p.support
    · let n := blockWeight e₀; let S := p.support.filter (blockWeight · = n)
      have hφ : (homPart n (φ p) : PSym R) = ∑ e ∈ S.attach, p.coeff e.1 •
          evalType (PGen R) ((mem_filter.mp e.2).2 ▸ finsuppToPolyType e.1) := by
        conv_lhs => rw [p.as_sum, map_sum, map_sum, Submodule.coe_sum]
        simp_rw [show ∀ e, ((homPart n (φ (MvPolynomial.monomial e (p.coeff e))) : PSymDeg R n) :
            PSym R) = if blockWeight e = n then p.coeff e • evalType (PGen R) (finsuppToPolyType e)
            else 0 from fun e ↦ by
          rw [show MvPolynomial.monomial e (p.coeff e) = p.coeff e • MvPolynomial.monomial e 1 by
              simp [MvPolynomial.smul_monomial], map_smul, aeval_P_monomial, map_smul,
            Submodule.coe_smul_of_tower,
            homPart_of_mem_PSymDeg (evalType_mem_PSymDeg PGen_mem_PSymDeg _)]
          by_cases h : blockWeight e = n <;> simp [h, Ne.symm]]
        rw [← sum_filter, ← sum_attach S]
        exact sum_congr rfl fun e _ ↦ congrArg (p.coeff e.1 • ·)
          (evalType_cast (PGen R) (mem_filter.mp e.2).2 _).symm
      rw [hp, map_zero, ZeroMemClass.coe_zero] at hφ
      let g (e : {x // x ∈ S}) : PolyType n := (mem_filter.mp e.2).2 ▸ finsuppToPolyType e.1
      have hg : Function.Injective g := fun e₁ e₂ h ↦ Subtype.ext <| by
        have h1 := congrArg polyTypeToFinsupp h; dsimp [g] at h1
        rwa [polyTypeToFinsupp_cast, polyTypeToFinsupp_cast,
          polyTypeToFinsupp_finsuppToPolyType, polyTypeToFinsupp_finsuppToPolyType] at h1
      exact linearIndependent_iff'.mp ((linearIndependent_evalType_P R n).comp g hg)
        univ (fun e ↦ p.coeff e.1) (by simpa [g, S] using hφ.symm)
        ⟨e₀, mem_filter.mpr ⟨he₀, rfl⟩⟩ (mem_univ _)
    · exact MvPolynomial.notMem_support_iff.mp he₀
  · rw [← AlgHom.range_eq_top, show MvPolynomial.aeval (R := R)
        (fun p : ℕ+ × ℕ+ ↦ evalBlock (PGen R) ⟨p.1, p.2⟩) = φ from rfl,
      ← Algebra.adjoin_range_eq_range_aeval, show Set.range (fun p : ℕ+ × ℕ+ ↦
        evalBlock (PGen R) ⟨p.1, p.2⟩) = Set.range (evalBlock (PGen R)) from Set.ext fun _ ↦
          ⟨fun ⟨⟨d, r⟩, h⟩ ↦ ⟨⟨d, r⟩, h⟩, fun ⟨⟨d, r⟩, h⟩ ↦ ⟨(d, r), h⟩⟩, adjoin_evalBlock_P_eq_top]
/-- Polynomial freedom of `PSym R`: `MvPolynomial (ℕ+ × ℕ+) R ≃ₐ[R] PSym R`. -/
noncomputable def algEquivMvPolynomialP : MvPolynomial (ℕ+ × ℕ+) R ≃ₐ[R] PSym R :=
  AlgEquiv.ofBijective (MvPolynomial.aeval fun p : ℕ+ × ℕ+ ↦ evalBlock (PGen R) ⟨p.1, p.2⟩)
    (algEquivMvPolynomialP_bijective R)
@[simp] theorem algEquivMvPolynomialP_X (d r : ℕ+) :
    algEquivMvPolynomialP R (MvPolynomial.X (d, r)) = evalBlock (PGen R) ⟨d, r⟩ :=
  MvPolynomial.aeval_X _ (d, r)
/-- Fundamental involution `Ω` on `PSym R` over a `ℚ`-algebra `R` (`P_{d^r} ↦ -P_{d^r}`). -/
noncomputable def omegaPSym : PSym R ≃ₐ[R] PSym R :=
  (algEquivMvPolynomialP R).symm.trans ((AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun p : ℕ+ × ℕ+ ↦ -MvPolynomial.X p)
    (MvPolynomial.aeval fun p : ℕ+ × ℕ+ ↦ -MvPolynomial.X p)
    (MvPolynomial.algHom_ext fun _ ↦ by simp)
    (MvPolynomial.algHom_ext fun _ ↦ by simp)).trans (algEquivMvPolynomialP R))
@[simp] theorem omegaPSym_involutive (f : PSym R) : omegaPSym R (omegaPSym R f) = f := by
  dsimp only [omegaPSym]; simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.ofAlgHom_apply]
  have hsq : (MvPolynomial.aeval fun p : ℕ+ × ℕ+ ↦ -MvPolynomial.X (R := R) p).comp
      (MvPolynomial.aeval fun p : ℕ+ × ℕ+ ↦ -MvPolynomial.X (R := R) p) = AlgHom.id R _ :=
    MvPolynomial.algHom_ext fun _ ↦ by simp
  rw [← AlgHom.comp_apply, hsq, AlgHom.id_apply, AlgEquiv.apply_symm_apply]
@[simp] theorem omegaPSym_symm : (omegaPSym R).symm = omegaPSym R :=
  AlgEquiv.ext fun f ↦ (omegaPSym R).injective (by simp)
@[simp] theorem omegaPSym_evalBlock_P (b : PolyBlock) :
    omegaPSym R (evalBlock (PGen R) b) = -evalBlock (PGen R) b := by
  rw [(algEquivMvPolynomialP_X R b.deg b.mult).symm]; dsimp only [omegaPSym]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, map_neg, algEquivMvPolynomialP_X]
@[simp] theorem omegaPSym_PGen (d : ℕ) :
    omegaPSym R (PGen R d) = if d = 0 then 1 else -PGen R d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [ite_eq_right hd, show PGen R d = evalBlock (PGen R) ⟨⟨d, Nat.pos_of_ne_zero hd⟩, 1⟩ by
      simp [evalBlock_def], omegaPSym_evalBlock_P]
/-- Action of `Ω` on power-sum evaluations `P_δ`: `Ω(P_δ) = (-1)^{ℓ(δ)} P_δ`. -/
theorem omegaPSym_evalComp_P {n : ℕ} (δ : PolyComp n) :
    omegaPSym R (evalComp (PGen R) δ) = (-1 : R) ^ δ.length • evalComp (PGen R) δ := by
  have hneg : ∀ (l : List PolyBlock), (l.map fun b ↦ -evalBlock (PGen R) b).prod =
      (-1 : PSym R) ^ l.length * (l.map (evalBlock (PGen R))).prod := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]; ring
  rw [evalComp_def, map_list_prod, List.map_map]
  simp only [Function.comp_def, omegaPSym_evalBlock_P]
  rw [hneg, ← polyComp_length_eq, ← evalComp_def, Algebra.smul_def, map_pow, map_neg, map_one]
/-- Action of `Ω` on power-sum basis elements `P_τ`: `Ω(P_τ) = (-1)^{ℓ(τ)} P_τ`. -/
theorem omegaPSym_evalType_P {n : ℕ} (τ : PolyType n) :
    omegaPSym R (evalType (PGen R) τ) = (-1 : R) ^ τ.toPolyComp.length • evalType (PGen R) τ :=
  omegaPSym_evalComp_P R τ.toPolyComp
private theorem algHom_ext_psum {A : Type*} [CommSemiring A] [Algebra R A]
    {φ ψ : TauCeti.SymmetricFunction R →ₐ[R] A}
    (h : ∀ r : ℕ+, φ (DirectSum.of _ (r : ℕ) (TauCeti.stablePsum R r.ne_zero)) =
      ψ (DirectSum.of _ (r : ℕ) (TauCeti.stablePsum R r.ne_zero))) : φ = ψ := by
  refine AlgHom.ext fun x ↦ ?_; induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | of m f =>
    rw [← (TauCeti.stablePsumBasis R m).sum_repr f, map_sum, map_sum, map_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [DirectSum.of_smul, map_smul, map_smul, TauCeti.stablePsumBasis_apply,
      TauCeti.SymmetricFunction.of_stablePsumPart_bases, map_multiset_prod, map_multiset_prod,
      Multiset.map_pmap, Multiset.map_pmap]
    congr 2; exact Multiset.pmap_congr μ.parts fun k _ hk₁ _ ↦ h ⟨k, hk₁⟩
/-- The involution `Ω` on `PSym R` restricts on each row to the Hopf antipode `S` on `Λ_R`. -/
theorem omegaPSym_rowEmbed (i : ℕ+) (f : TauCeti.SymmetricFunction R) :
    omegaPSym R (rowEmbed R i f) =
      rowEmbed R i (TauCeti.SymmetricFunction.antipodeAlgEquiv R f) := by
  have hp : ∀ (k r : ℕ), 0 < k → 0 < r → omegaPSym R (rowPsum R k r) = -rowPsum R k r := by
    intro k; induction k using Nat.strong_induction_on with | _ k ih =>
    intro r hk hr; nth_rw 1 [rowPsum_rec R hk hr]
    rw [map_smul, map_sub, omegaPSym_evalBlock_P, map_sum]
    have hsum : (∑ d ∈ k.properDivisors, omegaPSym R ((d : R) • rowPsum R d (r * k / d))) =
        -∑ d ∈ k.properDivisors, (d : R) • rowPsum R d (r * k / d) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun d hd ↦ ?_
      have hs := Nat.properDivisors_subset_divisors hd
      have hd_pos := Nat.pos_of_mem_divisors hs; have hkd := Nat.dvd_of_mem_divisors hs
      rw [map_smul, ih d (Nat.mem_properDivisors.mp hd).2 _ hd_pos (by
        rw [Nat.mul_div_assoc _ hkd]
        exact Nat.mul_pos hr (Nat.div_pos (Nat.le_of_dvd hk hkd) hd_pos)), smul_neg]
    rw [hsum, sub_neg_eq_add]; conv_rhs => rw [rowPsum_rec R hk hr]
    rw [← smul_neg]; congr 1; ring
  refine AlgHom.congr_fun (algHom_ext_psum R
    (φ := (omegaPSym R).toAlgHom.comp (rowEmbed R i))
    (ψ := (rowEmbed R i).comp (TauCeti.SymmetricFunction.antipodeAlgEquiv R).toAlgHom)
    fun r ↦ ?_) f
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [← rowPsum_eq i r r.ne_zero, hp i r i.pos r.pos, rowPsum_eq i r r.ne_zero,
    ← TauCeti.SymmetricFunction.antipode_eq_antipodeAlgEquiv,
    TauCeti.SymmetricFunction.antipode_of_stablePsum, map_neg]

end QAlgebra

end Papers.arxiv_2510_12723
