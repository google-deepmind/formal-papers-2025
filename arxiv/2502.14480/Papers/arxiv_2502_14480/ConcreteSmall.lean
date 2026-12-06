module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki, "Groups with 5 nontrivial
   conjugacy classes of non self-normalizing subgroups are solvable", arXiv:2502.14480,
   https://arxiv.org/abs/2502.14480, DOI: https://doi.org/10.1007/s00025-025-02560-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import PaperLib.GroupTheory.Finite.BurnsideTransfer
import PaperLib.GroupTheory.LatticeNormalReflection.ClassCountBounds
import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Concrete Small Groups and Three-Prime Simple Groups

Formalizes the concrete non-self-normalizing subgroup class counts and lower bounds used in
Loukaki (2025), proved under standard Lean axioms: the Sylow lower-bound estimate for finite
nonabelian simple groups, $\mathcal{D}(A_5) = 4$, $\mathcal{D}(\mathrm{SL}(2,3)) = 4$,
$\mathcal{D}(C_{64}) = 5$, and $6 \le \mathcal{D}(G)$ for $\mathrm{PSL}(2,8)$, $S_5$, $A_6$,
and simple groups of orders $2448, 5616, 6048, 25920$.

## Main declarations

- `isNonabelianSimple_exists_finset_sylow_bounds`,
  `isNonabelianSimple_sum_sylow_bounds_le_nonSelfNormalizingClassCount`,
  `six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem`: Sylow lower-bound
  estimates on `Group.nonSelfNormalizingClassCount` for nonabelian simple groups.
- `isNonabelianSimple_psl2_gf8`, `six_le_nonSelfNormalizingClassCount_psl2_gf8`: `PSL(2, GF 8)`.
- `alternatingGroup_fin_five_exists_nonSelfNormalizing_three_and_five`,
  `alternatingGroup_fin_five_nonSelfNormalizingClassCount`: exact count `D(A_5) = 4`.
- `sl2_zmod3_properties`: `D(SL(2, ZMod 3)) = 4`, solvable, `derivedLength = 3`.
- `multiplicative_zmod_64_nonSelfNormalizingClassCount`: `D(C_64) = 5` witness.
- `perm_fin_five_six_le_nonSelfNormalizingClassCount`,
  `alternatingGroup_fin_six_six_le_nonSelfNormalizingClassCount`: lower bounds `6 ≤ D(S_5), D(A_6)`.

## Source correspondence

- `main.tex` (lines 95, 127–128, 177, 180, 198–202):
  `Prop:D_{0-4}` (`A_5`, `SL_2(3)`), `Lem:N.nonsolv` (`S_5`), `Lem:Simple` (`PSL(2,8)`, `A_6`,
  and three-prime simple orders `{2448, 5616, 6048, 25920}`), and `C_64` as a `D_5` witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped MatrixGroups Pointwise

/-! ### 0. Shared Arithmetic and Subgroup Helpers -/

private lemma fact_eq_padic {p n : ℕ} (hp : p.Prime) : n.factorization p = padicValNat p n := by
  rw [← Nat.multiplicity_eq_factorization hp, Nat.padicValNat_def]

private lemma exists_mem_ord_prime {G : Type*} [Group G] [Finite G] (H : Subgroup G) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ Nat.card H) : ∃ g ∈ H, orderOf g = p :=
  have : Fact p.Prime := ⟨hp⟩; let ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  ⟨x, x.2, by simpa [Subgroup.orderOf_coe] using hx⟩

private lemma prime_eq_of_dvd_pow {p q a b m : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : 1 < m)
    (hmp : m ∣ p ^ a) (hmq : m ∣ q ^ b) : p = q :=
  let ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hm.ne'
  let f {t e} (ht : t.Prime) (hd : r ∣ t ^ e) :=
    ((Nat.dvd_prime ht).mp (hr.dvd_of_dvd_pow hd)).resolve_left hr.ne_one
  (f hp (hrd.trans hmp)).symm.trans (f hq (hrd.trans hmq))

private lemma padic_of_pow_mul {p k l n : ℕ} (hn : n ≠ 0) (h : p ^ k * l = n) (hl : ¬ p ∣ l) :
    padicValNat p n = k := by
  rw [Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv, Nat.maxPowDvdDiv_of_pow_mul_eq hn h hl]

private lemma normal_nsn_of_card_lt {G : Type*} [Group G] {K : Subgroup G}
    (hK : K.Normal) (hlt : Nat.card K < Nat.card G) : ¬ K.IsSelfNormalizing :=
  Subgroup.normal_not_isSelfNormalizing_of_ne_top fun ht ↦ hlt.ne (ht ▸ Subgroup.card_top)

private lemma sum_sylow_three (p₁ p₂ p₃ a₁ a₂ a₃ : ℕ) (h : p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0) (f : ℕ → ℕ) :
    ∑ p ∈ (p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃).primeFactors,
      f (padicValNat p (p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃)) = f a₁ + f a₂ + f a₃ := by
  rcases h with ⟨hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃, ha₁, ha₂, ha₃⟩
  have nz {t e : ℕ} (ht : t.Prime) := pow_ne_zero e ht.ne_zero
  rw [Nat.primeFactors_mul (mul_ne_zero (nz hp₁) (nz hp₂)) (nz hp₃),
    Nat.primeFactors_mul (nz hp₁) (nz hp₂), Nat.primeFactors_prime_pow ha₁ hp₁,
    Nat.primeFactors_prime_pow ha₂ hp₂, Nat.primeFactors_prime_pow ha₃ hp₃, show ({p₁} ∪ {p₂} ∪
      {p₃} : Finset ℕ) = {p₁, p₂, p₃} by ext; simp, Finset.sum_insert (by simp [h₁₂, h₁₃]),
    Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton, ← fact_eq_padic hp₁,
    ← fact_eq_padic hp₂, ← fact_eq_padic hp₃, Nat.factorization_mul (mul_ne_zero (nz hp₁)
      (nz hp₂)) (nz hp₃), Nat.factorization_mul (nz hp₁) (nz hp₂), hp₁.factorization_pow,
    hp₂.factorization_pow, hp₃.factorization_pow]
  simp [h₁₂, h₁₃, h₂₃, h₁₂.symm, h₁₃.symm, h₂₃.symm, add_assoc]

private lemma card_eq_of_orbit {G : Type*} [Group G] {H K : Subgroup G}
    (h : K ∈ MulAction.orbit (ConjAct G) H) : Nat.card K = Nat.card H :=
  let ⟨c, hc⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp h
  hc ▸ Subgroup.card_map_of_injective (MulAut.conj c).injective

private lemma sylow_orbit_of_card {G : Type*} [Group G] [Finite G] {p k l : ℕ} (hp : p.Prime)
    (hg : p ^ k * l = Nat.card G) (hl : ¬ p ∣ l) {H K : Subgroup G}
    (hH : Nat.card H = p ^ k) (hK : Nat.card K = p ^ k) : K ∈ MulAction.orbit (ConjAct G) H := by
  have : Fact p.Prime := ⟨hp⟩
  have hv := fact_eq_padic hp (n := Nat.card G) ▸ padic_of_pow_mul Nat.card_pos.ne' hg hl
  rw [← hv] at hH hK
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G (Sylow.ofCard H hH) (Sylow.ofCard K hK)
  exact ⟨ConjAct.toConjAct c, congrArg Sylow.toSubgroup hc⟩

private lemma nsnClassCount_le_of_card_mem {G : Type*} [Group G] (S : Finset ℕ)
    (hm : ∀ H : Subgroup G, H ≠ ⊥ → ¬ H.IsSelfNormalizing → Nat.card H ∈ S)
    (ho : ∀ H K : Subgroup G, H ≠ ⊥ → ¬ H.IsSelfNormalizing →
      Nat.card H = Nat.card K → K ∈ MulAction.orbit (ConjAct G) H) :
    Group.nonSelfNormalizingClassCount G ≤ S.card := by
  classical
  rw [Group.nonSelfNormalizingClassCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hs (C : Group.nonSelfNormalizingConjClasses G) :=
    Classical.choose_spec (Group.mem_nonSelfNormalizingConjClasses_iff.mp C.2)
  have hm' (C) := Group.mem_nonSelfNormalizingSubgroups_iff.mp (hs C).1
  exact Nat.card_le_card_of_injective (fun C ↦ (⟨_, hm _ (hm' C).1 (hm' C).2⟩ : S)) fun C₁ C₂ h ↦
    Subtype.ext ((hs C₁).2.symm.trans ((MulAction.orbit_eq_iff.mpr
      (ho _ _ (hm' C₁).1 (hm' C₁).2 (congrArg Subtype.val h))).symm.trans (hs C₂).2))

private lemma card_le_nsn_of_fin_family {G : Type*} [Group G] [Finite G] {k : ℕ}
    (f : Fin k → Subgroup G) (c : Fin k → ℕ)
    (hf : ∀ i, f i ≠ ⊥ ∧ ¬ (f i).IsSelfNormalizing ∧ Nat.card (f i) = c i)
    (hc : Function.Injective c) : k ≤ Group.nonSelfNormalizingClassCount G := by
  classical
  have hinj : Function.Injective f := fun i j h ↦ hc (by rw [← (hf i).2.2, ← (hf j).2.2, h])
  rw [← Finset.card_fin k, ← Finset.card_image_of_injective Finset.univ hinj]
  refine Group.card_le_nonSelfNormalizingClassCount_of_injOn_natCard _ (fun _ hH ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp hH
    hi ▸ Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨(hf i).1, (hf i).2.1⟩)
    fun H hH K hK e ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
      exact congrArg f (hc ((hf i).2.2.symm.trans (e.trans (hf j).2.2)))

private lemma insert_nsn_le {G : Type*} [Group G] [Finite G] (U : Finset (Subgroup G))
    (K : Subgroup G) (hU : ∀ H ∈ U, H ≠ ⊥ ∧ ¬ H.IsSelfNormalizing)
    (hUi : (U : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H) (hKb : K ≠ ⊥)
    (hKn : ¬ K.IsSelfNormalizing) (hKo : ∀ H ∈ U, K ∉ MulAction.orbit (ConjAct G) H) :
    U.card + 1 ≤ Group.nonSelfNormalizingClassCount G := by
  classical
  rw [← Finset.card_insert_of_notMem fun hm ↦ hKo K hm (MulAction.mem_orbit_self K)]
  refine Group.card_le_nonSelfNormalizingClassCount_of_pairwise_not_mem_orbit (insert K U)
    (fun H hH ↦ Group.mem_nonSelfNormalizingSubgroups_iff.mpr ((Finset.mem_insert.mp hH).elim
      (· ▸ ⟨hKb, hKn⟩) (hU H))) fun H hH L hL hne horb ↦ ?_
  rcases Finset.mem_insert.mp hH with rfl | hH' <;> rcases Finset.mem_insert.mp hL with rfl | hL'
  exacts [hne rfl,
    hKo L hL' ((MulAction.orbit_eq_iff.mpr horb).symm ▸ MulAction.mem_orbit_self _),
    hKo H hH' horb, hne (hUi hH' hL' (card_eq_of_orbit horb).symm)]

private lemma zpow_mem_of_pow {G : Type*} [Group G] {g : G} {n : ℕ} (hn : 0 < n)
    (hgn : g ^ n = 1) (k : ℤ) : ∃ m < n, g ^ k = g ^ m :=
  ⟨(k % n).toNat, by have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn); omega, by
    nth_rw 1 [← Int.mul_ediv_add_emod k n]; rw [zpow_add, zpow_mul, zpow_natCast, hgn, one_zpow,
      one_mul, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))]⟩

private lemma zpowers_nsn_of_conj_pow {G : Type*} [Group G] (g z : G) {n : ℕ} (k l : ℤ)
    (hn : 0 < n) (hgn : g ^ n = 1) (hg1 : g ≠ 1) (hz : ∀ m ∈ Finset.range n, g ^ m ≠ z)
    (hc : z * g * z⁻¹ = g ^ k) (hc' : z⁻¹ * g * z = g ^ l) :
    Subgroup.zpowers g ≠ ⊥ ∧ ¬ (Subgroup.zpowers g).IsSelfNormalizing := by
  refine ⟨fun h ↦ hg1 (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers g)), fun hsn ↦ ?_⟩
  obtain ⟨c, hc0⟩ : z ∈ Subgroup.zpowers g := (Subgroup.isSelfNormalizing_iff.mp hsn) ▸
    Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨k * m, by
      simpa [← hm, MulAut.conj_apply, hc, zpow_mul] using (map_zpow (MulAut.conj z) g m).symm⟩,
    fun ⟨m, hm⟩ ↦ ⟨l * m, by
      have hx : x = z⁻¹ * g ^ m * z := by simpa [mul_assoc] using congrArg (z⁻¹ * · * z) hm.symm
      simpa [MulAut.conj_apply, hc', zpow_mul, ← hx] using (map_zpow (MulAut.conj z⁻¹) g m).symm⟩⟩
  obtain ⟨m, hm, hcm⟩ := zpow_mem_of_pow hn hgn c
  exact hz m (Finset.mem_range.mpr hm) (by simpa [← hcm] using hc0)

private lemma zpowers_nsn_card {G : Type*} [Group G] (g z : G) (n : ℕ) (k l : ℤ)
    (h : 0 < n ∧ g ^ n = 1 ∧ g ≠ 1 ∧ (∀ m ∈ Finset.Ioo 0 n, g ^ m ≠ 1) ∧
      (∀ m ∈ Finset.range n, g ^ m ≠ z) ∧ z * g * z⁻¹ = g ^ k ∧ z⁻¹ * g * z = g ^ l) :
    Subgroup.zpowers g ≠ ⊥ ∧ ¬ (Subgroup.zpowers g).IsSelfNormalizing ∧
      Nat.card (Subgroup.zpowers g) = n :=
  let hz := zpowers_nsn_of_conj_pow g z k l h.1 h.2.1 h.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2
  ⟨hz.1, hz.2, Nat.card_zpowers g ▸ (orderOf_eq_iff h.1).mpr ⟨h.2.1, fun m hmn hm0 ↦
    h.2.2.2.1 m (Finset.mem_Ioo.mpr ⟨hm0, hmn⟩)⟩⟩

/-! ### 1. Sylow Bounds for Finite Nonabelian Simple Groups -/

private lemma exists_finset_nsn_of_prime_factor {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] {p : ℕ} (hp_mem : p ∈ (Nat.card G).primeFactors) :
    ∃ S : Finset (Subgroup G), S.card = (if padicValNat p (Nat.card G) ≤ 2 then
        padicValNat p (Nat.card G) else padicValNat p (Nat.card G) - 1) ∧
      (∀ H ∈ S, H ≠ ⊥ ∧ ¬ H.IsSelfNormalizing ∧ Nat.card H ∣ p ^ padicValNat p (Nat.card G) ∧
        (3 ≤ padicValNat p (Nat.card G) → Nat.card H < p ^ padicValNat p (Nat.card G))) ∧
      (S : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H := by
  classical
  have hp := Nat.prime_of_mem_primeFactors hp_mem; have : Fact p.Prime := ⟨hp⟩
  have hpdvd := Nat.dvd_of_mem_primeFactors hp_mem
  set a := padicValNat p (Nat.card G); let P : Sylow p G := default
  have ha1 : 1 ≤ a := by
    dsimp [a]; rw [← fact_eq_padic hp]; exact hp.factorization_pos_of_dvd Nat.card_pos.ne' hpdvd
  have hPc : Nat.card P = p ^ a := by rw [P.card_eq_multiplicity, fact_eq_padic hp]
  obtain ⟨S, hSc, hSp, hSi⟩ := P.isPGroup.exists_finset_nonSelfNormalizing_lt ha1 hPc
  have hSm {H : Subgroup G} (hH : H ∈ S) : H ≠ ⊥ ∧ ¬ H.IsSelfNormalizing ∧
      Nat.card H ∣ p ^ a ∧ (3 ≤ a → Nat.card H < p ^ a) := let h := hSp H hH; ⟨h.1, h.2.2.2.1,
    (Subgroup.card_dvd_of_le h.2.1.le).trans (by simpa using hPc.dvd), fun _ ↦ hPc ▸ h.2.2.2.2⟩
  by_cases ha2 : a ≤ 2
  · have : IsMulCommutative P := (by omega : a = 1 ∨ a = 2).elim
      (fun h ↦ @IsCyclic.isMulCommutative _ _ (isCyclic_of_prime_card (by simpa [h] using hPc)))
      (fun h ↦ IsPGroup.isMulCommutative_of_card_eq_prime_sq (hPc.trans (by rw [h])))
    refine ⟨insert (P : Subgroup G) S, by rw [Finset.card_insert_of_notMem fun hm ↦
        (hSp P hm).2.2.2.2.ne rfl, hSc, ite_eq_left_iff.mpr fun h ↦ absurd ha2 h]; omega,
      fun H hH ↦ (Finset.mem_insert.mp hH).elim (· ▸ ⟨(Subgroup.one_lt_card_iff_ne_bot _).mp
        (hPc ▸ one_lt_pow₀ hp.one_lt (by omega)), Subgroup.isSelfNormalizing_iff.not.mpr
          (PaperLib.Group.IsNonabelianSimple.normalizer_ne_self_of_isMulCommutative_sylow hp P
            hpdvd),
        by simpa using hPc.dvd, fun _ ↦ absurd ha2 (by omega)⟩) hSm, fun H hH K hK e ↦ ?_⟩
    rcases Finset.mem_insert.mp hH with rfl | hH <;> rcases Finset.mem_insert.mp hK with rfl | hK
    exacts [rfl, absurd e.symm (hSp K hK).2.2.2.2.ne, absurd e (hSp H hH).2.2.2.2.ne, hSi hH hK e]
  · exact ⟨S, by rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha2, hSc], fun _ ↦ hSm, hSi⟩

/-- Every finite nonabelian simple group `G` admits a `Finset` of nontrivial
non-self-normalizing subgroups of prime-power orders with pairwise distinct cardinalities and
total size equal to the Sylow lower-bound sum over `(Nat.card G).primeFactors`. -/
theorem isNonabelianSimple_exists_finset_sylow_bounds {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] :
    ∃ U : Finset (Subgroup G),
      U.card = ∑ p ∈ (Nat.card G).primeFactors,
        (if padicValNat p (Nat.card G) ≤ 2 then padicValNat p (Nat.card G)
          else padicValNat p (Nat.card G) - 1) ∧
      (∀ H ∈ U, H ≠ ⊥ ∧ ¬ H.IsSelfNormalizing ∧ IsPrimePow (Nat.card H) ∧
        ∀ q, q.Prime → 3 ≤ padicValNat q (Nat.card G) →
          Nat.card H ≠ q ^ padicValNat q (Nat.card G)) ∧
      (U : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H := by
  classical
  choose S hSc hSp hSi using fun p (hp : p ∈ (Nat.card G).primeFactors) ↦
    exists_finset_nsn_of_prime_factor hp
  have hpeq {p q hp hq H K} (hH : H ∈ S p hp) (hK : K ∈ S q hq) (e : Nat.card H = Nat.card K) :=
    prime_eq_of_dvd_pow (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)
      ((Subgroup.one_lt_card_iff_ne_bot _).mpr (hSp p hp H hH).1) (hSp p hp H hH).2.2.1
      (e.dvd.trans (hSp q hq K hK).2.2.1)
  refine ⟨(Nat.card G).primeFactors.attach.biUnion fun p ↦ S p.1 p.2, ?_, fun H hH ↦ ?_,
    fun H hH K hK e ↦ ?_⟩
  · rw [Finset.card_biUnion fun p _ q _ hpq ↦ Finset.disjoint_left.mpr fun H hHp hHq ↦
      hpq (Subtype.ext (hpeq hHp hHq rfl))]
    simpa only [hSc] using Finset.sum_attach (Nat.card G).primeFactors fun p ↦
      if padicValNat p (Nat.card G) ≤ 2 then padicValNat p (Nat.card G)
      else padicValNat p (Nat.card G) - 1
  · obtain ⟨⟨p, hp⟩, _, hHp⟩ := Finset.mem_biUnion.mp hH
    have hp_p := Nat.prime_of_mem_primeFactors hp; have hHS := hSp p hp H hHp
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp_p).mp hHS.2.2.1
    refine ⟨hHS.1, hHS.2.1, hk ▸ hp_p.isPrimePow.pow fun h0 ↦
        ((Subgroup.one_lt_card_iff_ne_bot H).mpr hHS.1).ne' (by rw [hk, h0, pow_zero]),
      fun q hq hq3 heq ↦ if hpq : p = q then (hHS.2.2.2 (hpq ▸ hq3)).ne (hpq ▸ heq) else
        hpq (prime_eq_of_dvd_pow hp_p hq ((Subgroup.one_lt_card_iff_ne_bot _).mpr hHS.1)
          hHS.2.2.1 heq.dvd)⟩
  · obtain ⟨⟨p, hp⟩, _, hHp⟩ := Finset.mem_biUnion.mp hH
    obtain ⟨⟨q, hq⟩, _, hKq⟩ := Finset.mem_biUnion.mp hK
    if hpq : p = q then subst hpq; exact hSi p hp hHp hKq e else exact absurd (hpeq hHp hKq e) hpq

/-- Sylow lower bound on `Group.nonSelfNormalizingClassCount G` for a finite nonabelian simple
group `G`. -/
theorem isNonabelianSimple_sum_sylow_bounds_le_nonSelfNormalizingClassCount
    {G : Type*} [Group G] [Finite G] [Group.IsNonabelianSimple G] :
    ∑ p ∈ (Nat.card G).primeFactors,
        (if padicValNat p (Nat.card G) ≤ 2 then padicValNat p (Nat.card G)
         else padicValNat p (Nat.card G) - 1) ≤
      Group.nonSelfNormalizingClassCount G :=
  let ⟨U, hUc, hUp, hUi⟩ := isNonabelianSimple_exists_finset_sylow_bounds (G := G)
  hUc ▸ Group.card_le_nonSelfNormalizingClassCount_of_injOn_natCard U (fun H hH ↦
    Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨(hUp H hH).1, (hUp H hH).2.1⟩) hUi

/-- Any finite nonabelian simple group of order `2448`, `5616`, `6048`, or `25920` satisfies
`6 ≤ Group.nonSelfNormalizingClassCount G`. -/
theorem six_le_nonSelfNormalizingClassCount_of_isNonabelianSimple_of_natCard_mem
    {G : Type*} [Group G] [Group.IsNonabelianSimple G]
    (hcard : Nat.card G ∈ ({2448, 5616, 6048, 25920} : Set ℕ)) :
    6 ≤ Group.nonSelfNormalizingClassCount G := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
  have : Finite G := Nat.finite_of_card_ne_zero (by rcases hcard with h | h | h | h <;> simp [h])
  have hle := isNonabelianSimple_sum_sylow_bounds_le_nonSelfNormalizingClassCount (G := G)
  have go (p₃ a₁ a₂ : ℕ) (h : p₃.Prime ∧ 2 ≠ p₃ ∧ 3 ≠ p₃ ∧ a₁ ≠ 0 ∧ a₂ ≠ 0)
      (e : Nat.card G = 2 ^ a₁ * 3 ^ a₂ * p₃ ^ 1)
      (hs : 6 ≤ (if a₁ ≤ 2 then a₁ else a₁ - 1) + (if a₂ ≤ 2 then a₂ else a₂ - 1) + 1) :
      6 ≤ Group.nonSelfNormalizingClassCount G := by
    rw [e, sum_sylow_three 2 3 p₃ a₁ a₂ 1 ⟨by decide, by decide, h.1, by decide, h.2.1, h.2.2.1,
      h.2.2.2.1, h.2.2.2.2, by decide⟩ (fun a ↦ if a ≤ 2 then a else a - 1)] at hle
    rw [show (if (1 : ℕ) ≤ 2 then 1 else 1 - 1) = 1 by decide] at hle; omega
  rcases hcard with h | h | h | h
  exacts [go 17 4 2 (by decide) (h.trans (by norm_num)) (by decide),
    go 13 4 3 (by decide) (h.trans (by norm_num)) (by decide),
    go 7 5 3 (by decide) (h.trans (by norm_num)) (by decide),
    go 5 6 4 (by decide) (h.trans (by norm_num)) (by decide)]

/-! ### 2. Concrete Simple Group `PSL(2, 8)` -/

private lemma natCard_psl2_gf8 :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) = 504 := by
  have hc1 : Nat.card (Subgroup.center SL(2, GaloisField 2 3)) = 1 := by
    rw [(Subgroup.eq_bot_iff_forall _).mpr fun M hM ↦
      (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hM).elim id fun h ↦
        h.trans (Subtype.ext (by ext i j; exact CharTwo.neg_eq _)), Subgroup.card_bot]
  have hlag := Subgroup.card_mul_index (Subgroup.center SL(2, GaloisField 2 3))
  rw [hc1, one_mul, Subgroup.index_eq_card, Matrix.SpecialLinearGroup.natCard_fin_two,
    GaloisField.card 2 3 (by decide)] at hlag; exact hlag.trans (by norm_num)

/-- The projective special linear group `PSL(2, GF 8)` is nonabelian simple. -/
theorem isNonabelianSimple_psl2_gf8 :
    Group.IsNonabelianSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) :=
  have := Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard (ι := Fin 2)
    (by rw [GaloisField.card 2 3 (by decide)]; decide)
  (IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple _).resolve_left fun hc ↦
    absurd ((natCard_psl2_gf8 ▸ hc.prime_natCard).eq_one_or_self_of_dvd 2 (by decide)) (by decide)

open Matrix.ProjectiveSpecialLinearGroup
  (upperUnipotent mem_upperUnipotent_iff natCard_upperUnipotent) in
/-- `PSL(2, GF 8)` has at least `6` conjugacy classes of nontrivial non-self-normalizing
subgroups. -/
theorem six_le_nonSelfNormalizingClassCount_psl2_gf8 :
    6 ≤ Group.nonSelfNormalizingClassCount
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 3)) := by
  classical
  let G := PSL(2, GaloisField 2 3)
  have : Group.IsNonabelianSimple G := isNonabelianSimple_psl2_gf8
  have h2v : padicValNat 2 (Nat.card G) = 3 :=
    natCard_psl2_gf8 ▸ padic_of_pow_mul (p := 2) (k := 3) (l := 63) (by decide) rfl (by decide)
  obtain ⟨U, hUc, hUp, hUi⟩ := isNonabelianSimple_exists_finset_sylow_bounds (G := G)
  have hU5 : U.card = 5 := by
    rw [natCard_psl2_gf8.trans (by norm_num : 504 = 2 ^ 3 * 3 ^ 2 * 7 ^ 1), sum_sylow_three
      2 3 7 3 2 1 (by decide) (fun a ↦ if a ≤ 2 then a else a - 1)] at hUc
    norm_num at hUc; exact hUc
  let Usub := upperUnipotent (GaloisField 2 3)
  have hUcard : Nat.card Usub = 2 ^ 3 :=
    (natCard_upperUnipotent (GaloisField 2 3)).trans (GaloisField.card 2 3 (by decide))
  have hUc' : IsMulCommutative Usub := .of_comm fun a b ↦
    let ⟨x, hx⟩ := mem_upperUnipotent_iff.mp a.2; let ⟨y, hy⟩ := mem_upperUnipotent_iff.mp b.2
    Subtype.ext (by change (a : G) * b = b * a; rw [← hx, ← hy, ← AddChar.map_add_eq_mul,
      add_comm, AddChar.map_add_eq_mul])
  obtain ⟨P2, hUP2⟩ := (IsPGroup.of_card hUcard).exists_le_sylow
  have hUP : Usub = P2 := Subgroup.eq_of_le_of_card_ge hUP2
    (by rw [hUcard, P2.card_eq_multiplicity, fact_eq_padic Nat.prime_two, h2v])
  have hUnsn : ¬ Usub.IsSelfNormalizing := by
    have : IsMulCommutative P2 := hUP ▸ hUc'
    exact hUP ▸ Subgroup.isSelfNormalizing_iff.not.mpr
      (PaperLib.Group.IsNonabelianSimple.normalizer_ne_self_of_isMulCommutative_sylow
        Nat.prime_two P2 (by rw [natCard_psl2_gf8]; decide))
  exact (by rw [hU5] : (6 : ℕ) = U.card + 1) ▸ insert_nsn_le U Usub
    (fun H hH ↦ ⟨(hUp H hH).1, (hUp H hH).2.1⟩) hUi
    ((Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [hUcard]; decide)) hUnsn fun H hm ho ↦
    (hUp H hm).2.2.2 2 Nat.prime_two h2v.ge ((card_eq_of_orbit ho).symm.trans (hUcard.trans
      (by rw [h2v])))

/-! ### 3. Exact Count for `A_5` -/

private lemma natCard_a5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

/-- `alternatingGroup (Fin 5)` has non-self-normalizing subgroups of orders `3` and `5`. -/
theorem alternatingGroup_fin_five_exists_nonSelfNormalizing_three_and_five :
    ∃ H₃ H₅ : Subgroup (alternatingGroup (Fin 5)),
      Nat.card H₃ = 3 ∧ ¬ H₃.IsSelfNormalizing ∧ Nat.card H₅ = 5 ∧ ¬ H₅.IsSelfNormalizing :=
  let mk (p : Equiv.Perm (Fin 5)) (hp : p.sign = 1 := by decide) :
      alternatingGroup (Fin 5) := ⟨p, Equiv.Perm.mem_alternatingGroup.mpr hp⟩
  let h3 := zpowers_nsn_card (mk c[0, 1, 2]) (mk (c[0, 1] * c[3, 4])) 3 2 2 (by decide)
  let h5 := zpowers_nsn_card (mk c[0, 1, 2, 3, 4]) (mk (c[1, 4] * c[2, 3])) 5 4 4 (by decide)
  ⟨_, _, h3.2.2, h3.2.1, h5.2.2, h5.2.1⟩

private lemma a5_nsn_card_mem {H : Subgroup (alternatingGroup (Fin 5))}
    (hbot : H ≠ ⊥) (hnsn : ¬ H.IsSelfNormalizing) : Nat.card H ∈ ({2, 3, 4, 5} : Set ℕ) := by
  let A₅ := alternatingGroup (Fin 5); let M := Subgroup.normalizer (H : Set A₅)
  have hHM := Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mp hnsn
  have hMtop : M ≠ ⊤ := fun ht ↦ have := Subgroup.normalizer_eq_top_iff.mp ht
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal H).elim hbot
      (hnsn <| · ▸ Subgroup.isSelfNormalizing_top)
  have hMle : Nat.card M ≤ 12 := by
    let φ := MulAction.toPermHom A₅ (A₅ ⧸ M)
    have hk : φ.ker = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right
      fun ht ↦ hMtop ((Subgroup.eq_top_iff' M).mpr fun g ↦ by
        have hq := DFunLike.congr_fun
          (MonoidHom.mem_ker.mp (ht ▸ Subgroup.mem_top g)) (QuotientGroup.mk (1 : A₅))
        change QuotientGroup.mk (g * 1 : A₅) = QuotientGroup.mk 1 at hq
        rwa [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff] at hq)
    have hd := Subgroup.card_dvd_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp hk)
    rw [natCard_a5, Nat.card_perm, ← Subgroup.index_eq_card] at hd
    by_contra!; have : M.index ≤ 4 := by have := natCard_a5 ▸ M.index_mul_card; nlinarith
    interval_cases M.index <;> exact absurd hd (by decide)
  have hlt : Nat.card H < Nat.card M := Subgroup.card_lt_of_lt hHM
  have h1 := (Subgroup.one_lt_card_iff_ne_bot H).mpr hbot
  have hle : H ≤ M := hHM.le; obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hle
  have hH2 : 2 * Nat.card H ≤ Nat.card M := by
    rcases k with _ | _ | k
    · rw [mul_zero] at hk; exact absurd hk Nat.card_pos.ne'
    · rw [zero_add, mul_one] at hk; exact absurd hk hlt.ne'
    · rw [hk, mul_comm]; exact Nat.mul_le_mul_left (Nat.card H) (by omega)
  by_cases hH6 : Nat.card H = 6
  · exfalso; have hM12 : Nat.card M = 12 := by omega
    obtain ⟨σ₀, hσH, hσo⟩ := exists_mem_ord_prime H Nat.prime_three (by rw [hH6]; decide)
    let Q₀ := Subgroup.zpowers (⟨σ₀, hσH⟩ : H); let Q := Subgroup.zpowers σ₀
    have hQc : Nat.card Q = 3 := by rw [Nat.card_zpowers, hσo]
    have hQ₀i : Q₀.index = 2 := by
      have := Q₀.index_mul_card
      rw [Nat.card_zpowers, ← Subgroup.orderOf_coe ⟨σ₀, hσH⟩, hσo, hH6] at this; omega
    have : Q₀.Normal := Subgroup.normal_of_index_eq_two hQ₀i
    have hc {u} (hu : u ∈ M) {g} (hg : g ∈ Q) : u * g * u⁻¹ ∈ Q := by
      obtain ⟨k, rfl⟩ := hg; rw [← MulAut.conj_apply u, map_zpow]; refine Q.zpow_mem ?_ k
      let σ' : H := ⟨u * σ₀ * u⁻¹, (Subgroup.mem_normalizer_iff.mp hu σ₀).mp hσH⟩
      have : Fintype (H ⧸ Q₀) := Fintype.ofFinite _; let q := QuotientGroup.mk' Q₀ σ'
      have hq2 : q ^ 2 = 1 :=
        (Fintype.card_eq_nat_card.trans (Q₀.index_eq_card ▸ hQ₀i)) ▸ pow_card_eq_one
      have hq3 : q ^ 3 = 1 := by
        rw [← map_pow]; convert map_one (QuotientGroup.mk' Q₀)
        exact Subtype.ext (by change (u * σ₀ * u⁻¹) ^ 3 = 1; rw [← MulAut.conj_apply u,
          ← map_pow, ← hσo, pow_orderOf_eq_one σ₀, map_one])
      obtain ⟨m, hm'⟩ := (QuotientGroup.ker_mk' Q₀ ▸ MonoidHom.mem_ker.mpr (show q = 1 from
        by simpa [← pow_succ', hq3] using (congrArg (q * ·) hq2).symm) : σ' ∈ Q₀)
      exact ⟨m, by simpa [σ'] using congrArg Subtype.val hm'⟩
    have hMN : M ≤ Subgroup.normalizer (Q : Set A₅) := fun m hm g ↦
      ⟨hc hm, fun hg ↦ by simpa [mul_assoc] using hc (M.inv_mem hm) hg⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hQ3 : Nat.card Q = 3 ^ (Nat.card A₅).factorization 3 := hQc.trans (by
      rw [fact_eq_padic Nat.prime_three, natCard_a5, padic_of_pow_mul (p := 3) (k := 1) (l := 20)
        (n := 60) (by decide) rfl (by decide), pow_one])
    have hNmod : (Subgroup.normalizer (Q : Set A₅)).index ≡ 1 [MOD 3] := by
      have h := card_sylow_modEq_one 3 A₅
      rwa [Sylow.card_eq_index_normalizer (Sylow.ofCard Q hQ3), show ((Sylow.ofCard Q hQ3 :
        Sylow 3 A₅) : Set A₅) = Q from congrArg SetLike.coe (Sylow.coe_ofCard Q hQ3)] at h
    have hM5 : M.index = 5 := by have := M.index_mul_card; rw [natCard_a5, hM12] at this; omega
    have : Q.Normal := Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp
      (((Nat.dvd_prime Nat.prime_five).mp (Nat.dvd_trans (Subgroup.index_dvd_of_le hMN)
        hM5.dvd)).resolve_right fun h5 ↦ absurd (h5 ▸ hNmod) (by decide)))
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Q with h | h <;> rw [h] at hQc
    exacts [by simp at hQc, by rw [Subgroup.card_top, natCard_a5] at hQc; omega]
  · simp; omega

private lemma a5_isConj_of_orderOf_eq_two {g h : alternatingGroup (Fin 5)}
    (hg : orderOf g = 2) (hh : orderOf h = 2) : IsConj g h := by
  have hct (u : alternatingGroup (Fin 5)) (hu : orderOf u = 2) : u.1.cycleType = {2, 2} := by
    have hσ : orderOf u.1 = 2 := by simpa [Subgroup.orderOf_coe] using hu
    have hrep := Multiset.eq_replicate.mpr ⟨rfl, fun n hn ↦ le_antisymm
      (Nat.le_of_dvd (by decide) ((Equiv.Perm.dvd_of_mem_cycleType hn).trans hσ.dvd))
      (Equiv.Perm.two_le_of_mem_cycleType hn)⟩
    have hsum := (Equiv.Perm.sum_cycleType u.1) ▸ u.1.support.card_le_univ
    have hsign := Equiv.Perm.mem_alternatingGroup.mp u.2
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] at hsum
    rw [Equiv.Perm.sign_of_cycleType, hrep, Multiset.sum_replicate, Multiset.card_replicate,
      smul_eq_mul] at hsign
    have : u.1.cycleType.card ≤ 2 := by omega
    interval_cases hc : u.1.cycleType.card
    exacts [by rw [Equiv.Perm.card_cycleType_eq_zero.mp hc, orderOf_one] at hσ; omega,
      absurd hsign (by decide), by simpa [hc] using hrep]
  obtain ⟨π, hπ⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr ((hct g hg).trans (hct h hh).symm))
  rcases Int.units_eq_one_or π.sign with hsign | hsign
  · exact isConj_iff.mpr ⟨⟨π, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, Subtype.ext hπ⟩
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (Equiv.Perm.support_eq_empty_iff.not.mpr
      fun (h1 : g.1 = 1) ↦ by rw [show g = 1 from Subtype.ext h1, orderOf_one] at hg; omega)
    have hg2 : g.1 ^ 2 = 1 := by rw [← Subgroup.coe_pow, ← hg, pow_orderOf_eq_one]; rfl
    have hgga : g.1 (g.1 a) = a := by simpa [pow_two] using DFunLike.congr_fun hg2 a
    have hc1 : Equiv.swap a (g.1 a) * g.1 * (Equiv.swap a (g.1 a))⁻¹ = g.1 := by
      ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_inv]
      by_cases hxa : x = a; · subst hxa; simp [hgga]
      by_cases hxga : x = g.1 a; · subst hxga; simp [hgga]
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxga, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hxga (g.1.injective (h.trans hgga.symm))) (fun h ↦ hxa (g.1.injective h))]
    exact isConj_iff.mpr ⟨⟨π * Equiv.swap a (g.1 a), Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [map_mul, hsign, Equiv.Perm.sign_swap (Equiv.Perm.mem_support.mp ha).symm,
        Int.units_mul_self])⟩, Subtype.ext (by simpa [mul_assoc, Subgroup.coe_mul,
      Subgroup.coe_inv] using (congrArg (π * · * π⁻¹) hc1).trans hπ)⟩

/-- The alternating group `A_5` has exact non-self-normalizing subgroup class count `4`. -/
theorem alternatingGroup_fin_five_nonSelfNormalizingClassCount :
    Group.nonSelfNormalizingClassCount (alternatingGroup (Fin 5)) = 4 := by
  refine le_antisymm ((nsnClassCount_le_of_card_mem {2, 3, 4, 5}
      (fun H hb hn ↦ by simpa using a5_nsn_card_mem hb hn) fun H K hb hn hc ↦ by
      rcases a5_nsn_card_mem hb hn with h2 | h3 | h4 | h5
      · obtain ⟨x, hxH, hxo⟩ := exists_mem_ord_prime H Nat.prime_two (by rw [h2])
        obtain ⟨y, hyK, hyo⟩ := exists_mem_ord_prime K Nat.prime_two (by rw [← hc, h2])
        obtain ⟨c, hc'⟩ := isConj_iff.mp (a5_isConj_of_orderOf_eq_two hxo hyo)
        have eqz {L : Subgroup (alternatingGroup (Fin 5))} (hL : Nat.card L = 2) {z}
            (hzL : z ∈ L) (hzo : orderOf z = 2) := Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr hzL) (by rw [Nat.card_zpowers, hzo, hL])
        refine Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mpr ⟨c, by
          rw [← eqz h2 hxH hxo, ← eqz (hc ▸ h2) hyK hyo]
          change (Subgroup.zpowers x).map (MulAut.conj c).toMonoidHom = Subgroup.zpowers y
          simp only [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hc']⟩
      exacts [sylow_orbit_of_card Nat.prime_three (k := 1) (l := 20) natCard_a5.symm (by decide)
          (by simpa using h3) (by simpa [hc] using h3),
        sylow_orbit_of_card Nat.prime_two (k := 2) (l := 15) natCard_a5.symm (by decide)
          (by simpa using h4) (by simpa [hc] using h4),
        sylow_orbit_of_card Nat.prime_five (k := 1) (l := 12) natCard_a5.symm (by decide)
          (by simpa using h5) (by simpa [hc] using h5)]) |>.trans (by decide)) ?_
  have hle := isNonabelianSimple_sum_sylow_bounds_le_nonSelfNormalizingClassCount
    (G := alternatingGroup (Fin 5))
  rw [natCard_a5.trans (by norm_num : 60 = 2 ^ 2 * 3 ^ 1 * 5 ^ 1), sum_sylow_three 2 3 5 2 1 1
    (by decide) (fun a ↦ if a ≤ 2 then a else a - 1)] at hle; simpa using hle

/-! ### 4. Exact Count and Derived Length for `SL(2, 3)` -/

section SpecialLinearTwoThree
open scoped commutatorElement

private def sl3_m (a b c d : ZMod 3) (h : a * d - b * c = 1) : SL(2, ZMod 3) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; exact h⟩
private def sl3_i : SL(2, ZMod 3) := sl3_m 0 2 1 0 (by decide)
private def sl3_j : SL(2, ZMod 3) := sl3_m 1 1 1 2 (by decide)
private def sl3_k : SL(2, ZMod 3) := sl3_i * sl3_j
private def sl3_u : SL(2, ZMod 3) := sl3_m 1 1 0 1 (by decide)
private def sl3_Q8L : Finset SL(2, ZMod 3) :=
  {1, -1, sl3_i, -sl3_i, sl3_j, -sl3_j, sl3_k, -sl3_k}

private lemma sl3_forall {P : SL(2, ZMod 3) → Bool} (h : ∀ a b c d : ZMod 3,
    (if h : a * d - b * c = 1 then some (sl3_m a b c d h) else none).all P = true)
    (M : SL(2, ZMod 3)) : P M = true := by
  have hof : (if h : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 then
      some (sl3_m (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1) h) else none) = some M := by
    simp only [(Matrix.det_fin_two M.1).symm.trans M.det_coe, ↓reduceDIte]
    exact congrArg some (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
  have hM := h (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1); rwa [hof, Option.all_some] at hM

private lemma sl3_pow_eight_iff (M : SL(2, ZMod 3)) : M ^ 8 = 1 ↔ M ∈ sl3_Q8L :=
  of_decide_eq_true (sl3_forall (P := fun M ↦ decide (M ^ 8 = 1 ↔ M ∈ sl3_Q8L)) (by decide) M)

private def sl3_Q8 : Subgroup SL(2, ZMod 3) where
  carrier := (sl3_Q8L : Set SL(2, ZMod 3)); one_mem' := by decide
  mul_mem' ha hb := (by decide : ∀ x y : sl3_Q8L, x.1 * y.1 ∈ sl3_Q8L) ⟨_, ha⟩ ⟨_, hb⟩
  inv_mem' hx := (by decide : ∀ a : sl3_Q8L, a.1⁻¹ ∈ sl3_Q8L) ⟨_, hx⟩

private lemma natCard_sl3_Q8 : Nat.card sl3_Q8 = 8 := by
  change Nat.card sl3_Q8L = 8; rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
private lemma natCard_sl3 : Nat.card SL(2, ZMod 3) = 24 := by
  rw [Matrix.SpecialLinearGroup.natCard_fin_two (ZMod 3), Nat.card_zmod]; decide
private lemma sl3_Q8_normal : sl3_Q8.Normal := ⟨fun x hx g ↦ (sl3_pow_eight_iff _).mp
  (by rw [← MulAut.conj_apply, ← map_pow, (sl3_pow_eight_iff x).mpr hx, map_one])⟩

private lemma sl3_commutator_eq_Q8 : _root_.commutator SL(2, ZMod 3) = sl3_Q8 := by
  have : sl3_Q8.Normal := sl3_Q8_normal; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine le_antisymm (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
    (@IsCyclic.isMulCommutative _ _ (isCyclic_of_prime_card (p := 3) (by
      have := sl3_Q8.index_mul_card; rw [natCard_sl3_Q8, natCard_sl3] at this
      rw [← Subgroup.index_eq_card]; omega)))) fun x (hx : x ∈ sl3_Q8L) ↦ ?_
  obtain ⟨a, _, b, _, rfl⟩ := (by decide : ∀ x : sl3_Q8L, ∃ a ∈ ({1, sl3_u, sl3_i, sl3_j,
    sl3_k} : Finset SL(2, ZMod 3)), ∃ b ∈ ({1, sl3_u, sl3_i, sl3_j, sl3_k} :
      Finset SL(2, ZMod 3)), ⁅a, b⁆ = x.1) ⟨x, hx⟩
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma sl3_derivedSeries_two :
    Subgroup.derivedSeries SL(2, ZMod 3) 2 = Subgroup.zpowers (-1 : SL(2, ZMod 3)) := by
  change Subgroup.derivedSeries SL(2, ZMod 3) (1 + 1) = _
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, sl3_commutator_eq_Q8]
  refine le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb ↦ ?_) (Subgroup.zpowers_le.mpr
    ((by decide : ⁅sl3_i, sl3_j⁆ = -1) ▸ Subgroup.commutator_mem_commutator
      (show sl3_i ∈ sl3_Q8L by decide) (show sl3_j ∈ sl3_Q8L by decide)))
  rcases (by decide : ∀ x y : sl3_Q8L, ⁅x.1, y.1⁆ = 1 ∨ ⁅x.1, y.1⁆ = -1) ⟨a, ha⟩ ⟨b, hb⟩ with
    h | h <;> rw [h]
  exacts [Subgroup.one_mem _, Subgroup.mem_zpowers _]

private lemma sl3_no_normal_six_twelve (L : Subgroup SL(2, ZMod 3))
    (hL : Nat.card L = 6 ∨ Nat.card L = 12) (hN : L.Normal) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq := L.index_mul_card; rw [Subgroup.index_eq_card, natCard_sl3] at hq
  have hc : IsMulCommutative (SL(2, ZMod 3) ⧸ L) := hL.elim
    (fun h ↦ IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [h] at hq; omega))
    (fun h ↦ @IsCyclic.isMulCommutative _ _ (isCyclic_of_prime_card (p := 2)
      (by rw [h] at hq; omega)))
  have hd := natCard_sl3_Q8 ▸ Subgroup.card_dvd_of_le
    (sl3_commutator_eq_Q8 ▸ Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hc)
  rcases hL with h | h <;> rw [h] at hd <;> exact absurd hd (by decide)

private lemma sl3_nsn_card_mem (H : Subgroup SL(2, ZMod 3)) (hbot : H ≠ ⊥)
    (hnsn : ¬ H.IsSelfNormalizing) : Nat.card H ∈ ({2, 3, 4, 8} : Finset ℕ) := by
  let M := Subgroup.normalizer (H : Set SL(2, ZMod 3))
  have hHM := Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mp hnsn
  have hMd := natCard_sl3 ▸ Subgroup.card_subgroup_dvd_card M
  have hH24 := natCard_sl3 ▸ Subgroup.card_subgroup_dvd_card H
  have hM24 := Nat.le_of_dvd (by decide) hMd; have hlt := Subgroup.card_lt_of_lt hHM
  have n12 (L : Subgroup SL(2, ZMod 3)) (h12 : Nat.card L = 12) : L.Normal :=
    Subgroup.normal_of_index_eq_two
      (by have := L.index_mul_card; rw [h12, natCard_sl3] at this; omega)
  have h6 : Nat.card H ≠ 6 := fun h ↦ by
    rcases (by decide : ∀ d ∈ Nat.divisors 24, 6 < d → 6 ∣ d → d = 12 ∨ d = 24) _
      (Nat.mem_divisors.mpr ⟨hMd, by decide⟩) (h ▸ hlt) (h ▸ Subgroup.card_dvd_of_le hHM.le)
      with hM12 | hM24'
    exacts [sl3_no_normal_six_twelve M (.inr hM12) (n12 M hM12), sl3_no_normal_six_twelve H
      (.inl h) (Subgroup.normalizer_eq_top_iff.mp (Subgroup.eq_top_of_card_eq M (hM24'.trans
        natCard_sl3.symm)))]
  exact (by decide : ∀ d ∈ Nat.divisors 24, 1 < d → d < 24 → d ≠ 6 → d ≠ 12 →
    d ∈ ({2, 3, 4, 8} : Finset ℕ)) _ (Nat.mem_divisors.mpr ⟨hH24, by decide⟩)
    ((Subgroup.one_lt_card_iff_ne_bot H).mpr hbot) (hlt.trans_le hM24) h6
    fun h ↦ sl3_no_normal_six_twelve H (.inr h) (n12 H h)

/-- `SL(2, ZMod 3)` has non-self-normalizing class count `4`, is solvable, and has exact
derived length `3`. -/
theorem sl2_zmod3_properties :
    Group.nonSelfNormalizingClassCount SL(2, ZMod 3) = 4 ∧
      Group.IsSolvable SL(2, ZMod 3) ∧ Group.derivedLength SL(2, ZMod 3) = 3 := by
  have hZ := zpowers_nsn_card (-1 : SL(2, ZMod 3)) sl3_u 2 1 1 (by decide)
  have hI := zpowers_nsn_card sl3_i sl3_j 4 (-1) (-1) (by decide)
  have hds3 : Subgroup.derivedSeries SL(2, ZMod 3) 3 = ⊥ := by
    rw [Subgroup.derivedSeries_succ, sl3_derivedSeries_two,
      Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.zpowers_le]
    exact Subgroup.mem_centralizer_iff.mpr fun x _ ↦ by rw [mul_neg_one, neg_one_mul]
  have : Group.IsSolvable SL(2, ZMod 3) := ⟨⟨3, hds3⟩⟩
  have hdl_gt : 2 < Group.derivedLength SL(2, ZMod 3) := Group.lt_derivedLength_iff.mpr
    (sl3_derivedSeries_two ▸ (Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [hZ.2.2]; decide))
  have hlow : 4 ≤ Group.nonSelfNormalizingClassCount SL(2, ZMod 3) :=
    card_le_nsn_of_fin_family ![Subgroup.zpowers (-1 : SL(2, ZMod 3)), Subgroup.zpowers sl3_u,
      Subgroup.zpowers sl3_i, sl3_Q8] ![2, 3, 4, 8] (fun i ↦ by
        fin_cases i <;> dsimp
        exacts [hZ, zpowers_nsn_card sl3_u (-1 : SL(2, ZMod 3)) 3 1 1 (by decide), hI,
          ⟨(Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [natCard_sl3_Q8]; decide),
            normal_nsn_of_card_lt sl3_Q8_normal (by rw [natCard_sl3_Q8, natCard_sl3]; decide),
            natCard_sl3_Q8⟩]) (by decide)
  have hc4 (L : Subgroup SL(2, ZMod 3)) (hL : Nat.card L = 4) :
      L ∈ MulAction.orbit (ConjAct SL(2, ZMod 3)) (Subgroup.zpowers sl3_i) := by
    obtain ⟨x, hxL, hx1, hxm1⟩ : ∃ x ∈ L, x ≠ 1 ∧ x ≠ -1 := by
      by_contra! hs
      have := (Subgroup.card_le_of_le fun y hy ↦ (eq_or_ne y 1).elim
        (fun h ↦ by subst h; exact Subgroup.one_mem _)
        fun h1 ↦ hs y hy h1 ▸ Subgroup.mem_zpowers _).trans hZ.2.2.le; omega
    have hx4 : orderOf x ∣ 4 := by simpa [hL] using orderOf_dvd_natCard (⟨x, hxL⟩ : L)
    obtain ⟨c, _, hcy⟩ := (by decide : ∀ x : sl3_Q8L, x.1 ≠ 1 → x.1 ≠ -1 →
      ∃ c ∈ ({1, sl3_u, sl3_u ^ 2} : Finset SL(2, ZMod 3)), c * sl3_i * c⁻¹ = x.1 ∨
        c * sl3_i * c⁻¹ = x.1⁻¹) ⟨x, (sl3_pow_eight_iff x).mp
      (orderOf_dvd_iff_pow_eq_one.mp (hx4.trans (by decide)))⟩ hx1 hxm1
    refine Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mpr ⟨c, ?_⟩
    change (Subgroup.zpowers sl3_i).map (MulAut.conj c).toMonoidHom = L
    refine Subgroup.eq_of_le_of_card_ge
      (Subgroup.map_le_iff_le_comap.mpr (Subgroup.zpowers_le.mpr ?_))
      (by rw [Subgroup.card_map_of_injective (MulAut.conj c).injective, hI.2.2, hL])
    exact hcy.elim (fun h ↦ by simpa [MulAut.conj_apply, h] using hxL)
      (fun h ↦ by simpa [MulAut.conj_apply, h] using L.inv_mem hxL)
  have hup : Group.nonSelfNormalizingClassCount SL(2, ZMod 3) ≤ 4 := by
    refine (nsnClassCount_le_of_card_mem {2, 3, 4, 8} sl3_nsn_card_mem fun H K hb hn hc ↦ ?_)
      |>.trans (by decide)
    have u2 (L : Subgroup SL(2, ZMod 3)) (hL : Nat.card L = 2) :=
      let ⟨x, hxL, hxo⟩ := exists_mem_ord_prime L Nat.prime_two (by rw [hL])
      let hx := (of_decide_eq_true (sl3_forall (P := fun M ↦ decide (M ^ 2 = 1 → M = 1 ∨
        M = -1)) (by decide) x) (by simpa [hxo] using pow_orderOf_eq_one x)).resolve_left
        fun h ↦ by rw [h, orderOf_one] at hxo; omega
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hx ▸ hxL))
        (by rw [hZ.2.2, hL])).symm
    rcases by simpa using sl3_nsn_card_mem H hb hn with h2 | h3 | h4 | h8
    exacts [by rw [u2 H h2, u2 K (hc ▸ h2)]; exact MulAction.mem_orbit_self _,
      sylow_orbit_of_card Nat.prime_three (k := 1) (l := 8) natCard_sl3.symm (by decide)
        (by simpa using h3) (by simpa [hc] using h3),
      ((MulAction.orbit_eq_iff.mpr (hc4 K (hc ▸ h4))).trans
        (MulAction.orbit_eq_iff.mpr (hc4 H h4)).symm) ▸ MulAction.mem_orbit_self K,
      sylow_orbit_of_card Nat.prime_two (k := 3) (l := 3) natCard_sl3.symm (by decide)
        (by simpa using h8) (by simpa [hc] using h8)]
  exact ⟨le_antisymm hup hlow, inferInstance, by
    have hdl_le := Group.derivedLength_le_iff.mpr hds3; omega⟩

end SpecialLinearTwoThree

/-! ### 5. Exact Count for `C_64` -/

/-- The cyclic group `Multiplicative (ZMod 64)` has exact non-self-normalizing subgroup class
count `5`, is solvable, and has derived length at most `3`. -/
theorem multiplicative_zmod_64_nonSelfNormalizingClassCount :
    Group.nonSelfNormalizingClassCount (Multiplicative (ZMod 64)) = 5 ∧
      Group.IsSolvable (Multiplicative (ZMod 64)) ∧
      Group.derivedLength (Multiplicative (ZMod 64)) ≤ 3 := by
  let G := Multiplicative (ZMod 64); have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : Nat.card G = 2 ^ 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  have hc : Nat.card (⊤ : Subgroup G) = 2 ^ 6 := Subgroup.card_top.trans hG
  have hc64 : Nat.card (⊤ : Subgroup G) = 64 := hc.trans (by decide)
  refine ⟨le_antisymm ((nsnClassCount_le_of_card_mem {2, 4, 8, 16, 32} (fun H hb hn ↦
      (by decide : ∀ d ∈ Nat.divisors 64, 1 < d → d < 64 →
          d ∈ ({2, 4, 8, 16, 32} : Finset ℕ)) _
        (Nat.mem_divisors.mpr ⟨(Subgroup.card_subgroup_dvd_card H).trans
          (hG.trans (by decide)).dvd, by decide⟩)
        ((Subgroup.one_lt_card_iff_ne_bot H).mpr hb)
        (lt_of_lt_of_eq (Subgroup.card_lt_of_lt (Ne.lt_top (a := H) fun ht ↦
          hn (ht ▸ Subgroup.isSelfNormalizing_top))) hc64)) fun H K _ _ h ↦
      IsCyclic.subgroup_eq_iff_card_eq.mpr h ▸ MulAction.mem_orbit_self _).trans (by decide))
    ((IsPGroup.of_card hc).card_sub_one_le_nonSelfNormalizingClassCount_of_le (by decide) hc),
    inferInstance, (Group.derivedLength_le_one_iff_isMulCommutative.mpr inferInstance).trans
      (by decide)⟩

/-! ### 6. Lower Bound for `S_5` -/

/-- The symmetric group `Equiv.Perm (Fin 5)` has at least `6` conjugacy classes of nontrivial
non-self-normalizing subgroups (of orders `2, 3, 4, 5, 6, 60`). -/
theorem perm_fin_five_six_le_nonSelfNormalizingClassCount :
    6 ≤ Group.nonSelfNormalizingClassCount (Equiv.Perm (Fin 5)) := by
  let G := Equiv.Perm (Fin 5)
  have hS5 : Nat.card G = 120 := by rw [Nat.card_perm, Nat.card_fin]; decide
  exact card_le_nsn_of_fin_family ![Subgroup.zpowers (c[0, 1] : G),
    Subgroup.zpowers (c[0, 1, 2] : G), Subgroup.zpowers (c[0, 1, 2, 3] : G),
    Subgroup.zpowers (c[0, 1, 2, 3, 4] : G), Subgroup.zpowers (c[0, 1] * c[2, 3, 4] : G),
    alternatingGroup (Fin 5)] ![2, 3, 4, 5, 6, 60] (fun i ↦ by
      fin_cases i <;> dsimp; exacts [zpowers_nsn_card _ c[2, 3] 2 1 1 (by decide),
        zpowers_nsn_card _ c[3, 4] 3 1 1 (by decide),
        zpowers_nsn_card _ (c[0, 3] * c[1, 2]) 4 3 3 (by decide),
        zpowers_nsn_card _ c[1, 2, 4, 3] 5 2 3 (by decide),
        zpowers_nsn_card _ c[3, 4] 6 5 5 (by decide),
        ⟨(Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [natCard_a5]; decide),
          normal_nsn_of_card_lt inferInstance (by rw [natCard_a5, hS5]; decide),
          natCard_a5⟩]) (by decide)

/-! ### 7. Lower Bound for `A_6` -/

/-- The alternating group `alternatingGroup (Fin 6)` has at least `6` conjugacy classes of
nontrivial non-self-normalizing subgroups. -/
theorem alternatingGroup_fin_six_six_le_nonSelfNormalizingClassCount :
    6 ≤ Group.nonSelfNormalizingClassCount (alternatingGroup (Fin 6)) := by
  classical
  let A₆ := alternatingGroup (Fin 6)
  let mk (p : Equiv.Perm (Fin 6)) (hp : p.sign = 1 := by decide) : A₆ :=
    ⟨p, Equiv.Perm.mem_alternatingGroup.mpr hp⟩
  let x := mk c[0, 1, 2]; let y := mk (c[0, 1, 2] * c[3, 4, 5]); let z := mk (c[0, 1] * c[3, 4])
  have hcard : Nat.card A₆ = 360 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have : IsSimpleGroup A₆ := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; decide)
  have : Group.IsNonabelianSimple A₆ := (IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple
    A₆).resolve_left fun hc ↦ absurd ((hcard ▸ hc.prime_natCard).eq_one_or_self_of_dvd 2
      (by decide)) (by decide)
  obtain ⟨U, hUc, hUp, hUi⟩ := isNonabelianSimple_exists_finset_sylow_bounds (G := A₆)
  have hU5 : U.card = 5 := by
    rw [hcard.trans (by norm_num : 360 = 2 ^ 3 * 3 ^ 2 * 5 ^ 1), sum_sylow_three 2 3 5 3 2 1
      (by decide) (fun a ↦ if a ≤ 2 then a else a - 1)] at hUc; norm_num at hUc; exact hUc
  let K₁ := Subgroup.zpowers x; let K₂ := Subgroup.zpowers y
  have hK₁ := zpowers_nsn_card x z 3 2 2 (by decide)
  have hK₂ := zpowers_nsn_card y z 3 2 2 (by decide)
  have hK₁₂ : K₂ ∉ MulAction.orbit (ConjAct A₆) K₁ := fun horb ↦ by
    obtain ⟨c, hc⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp horb
    obtain ⟨k, hk⟩ : c * x * c⁻¹ ∈ K₂ := hc ▸ Subgroup.mem_map_of_mem _
      (Subgroup.mem_zpowers x)
    obtain ⟨m, _, hkm⟩ := zpow_mem_of_pow (by decide) (Subtype.ext (by decide) : y ^ 3 = 1) k
    have heq : y ^ m = c * x * c⁻¹ := hkm.symm.trans hk
    have hfix : (y ^ m).1 (c.1 3) = c.1 3 := by
      rw [heq]; change c.1 (x.1 (c.1⁻¹ (c.1 3))) = c.1 3
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, show x.1 3 = 3 by decide]
    interval_cases m; exacts [(by decide : x.1 ≠ 1) (congrArg Subtype.val
        (by simpa [mul_assoc] using congrArg (c⁻¹ * · * c) heq.symm)),
      absurd hfix ((by decide : ∀ i : Fin 6, y.1 i ≠ i) _),
      absurd hfix ((by decide : ∀ i : Fin 6, (y ^ 2).1 i ≠ i) _)]
  have go {K} (hK : K ≠ ⊥ ∧ ¬ K.IsSelfNormalizing) (hKo : ∀ H ∈ U, K ∉ MulAction.orbit _ H) :=
    hU5 ▸ insert_nsn_le U K (fun H hH ↦ ⟨(hUp H hH).1, (hUp H hH).2.1⟩) hUi hK.1 hK.2 hKo
  by_cases h1 : ∀ H ∈ U, K₁ ∉ MulAction.orbit (ConjAct A₆) H
  · exact go ⟨hK₁.1, hK₁.2.1⟩ h1
  · push Not at h1; obtain ⟨H₁, hH₁, horb₁⟩ := h1
    refine go ⟨hK₂.1, hK₂.2.1⟩ fun H₂ hH₂ horb₂ ↦ hK₁₂ ?_
    obtain rfl := hUi hH₁ hH₂ ((card_eq_of_orbit horb₁).symm.trans
      ((hK₁.2.2.trans hK₂.2.2.symm).trans (card_eq_of_orbit horb₂)))
    exact (MulAction.orbit_eq_iff.mpr horb₁).symm ▸ horb₂

end Papers.arxiv_2502_14480
