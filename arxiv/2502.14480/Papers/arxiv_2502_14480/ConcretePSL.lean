module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki, "Groups with 5 nontrivial
   conjugacy classes of non self-normalizing subgroups are solvable", arXiv:2502.14480v2,
   https://arxiv.org/abs/2502.14480v2, DOI: https://doi.org/10.1007/s00025-025-02560-w. Original
   paper copyright (c) 2025 Maria Loukaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2502_14480.ConcreteSmall
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Concrete `PSL(2, p)` Simple Group Lower Bounds

Formalizes the simplicity and non-self-normalizing subgroup class count lower bounds
$6 \le \mathcal{D}(\mathrm{PSL}(2, p))$ for $p \in \{7, 11, 13, 23\}$ used in Loukaki (2025),
proved under standard Lean axioms.

## Main declarations

- `isNonabelianSimple_psl2_zmod`: simplicity of `PSL(2, ZMod p)` for prime `p ≥ 5`.
- `six_le_nonSelfNormalizingClassCount_psl2_zmod_seven`,
  `six_le_nonSelfNormalizingClassCount_psl2_zmod_eleven`,
  `six_le_nonSelfNormalizingClassCount_psl2_zmod_twentythree`,
  `six_le_nonSelfNormalizingClassCount_psl2_zmod_thirteen`: `6 ≤ D(PSL(2, p))` bounds.

## Source correspondence

- `main.tex` (lines 198–202, 215, 220, 228): Proposition 2
  (`PSL(2, 7)`, `PSL(2, 11)`, `PSL(2, 13)`, `PSL(2, 23)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped MatrixGroups Pointwise

/-! ### 0. Arithmetic, Orbit, and Projection Helpers -/

private lemma neZero_two_zmod {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) : NeZero (2 : ZMod p) :=
  ⟨fun h ↦ by
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hd; omega⟩

/-- For every prime `p ≥ 5`, `PSL(2, ZMod p)` is a finite nonabelian simple group. -/
theorem isNonabelianSimple_psl2_zmod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    Group.IsNonabelianSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  have : NeZero (2 : ZMod p) := neZero_two_zmod (by omega)
  have : IsSimpleGroup PSL(2, ZMod p) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard (ι := Fin 2)
      (by rw [Nat.card_zmod]; omega)
  refine (IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple _).resolve_left fun hc ↦ ?_
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hsq : p ^ 2 - 1 = 2 * (2 * k * (k + 1)) := by rw [hk]; ring_nf; omega
  have hcard : Nat.card PSL(2, ZMod p) = p * (2 * k * (k + 1)) := by
    rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero (ZMod p),
      Nat.card_zmod, hsq, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _
        (by decide)]
  have hpr := hc.prime_natCard; rw [hcard] at hpr
  rcases hpr.eq_one_or_self_of_dvd p (dvd_mul_right _ _) with h1 | hs
  · omega
  · have : 12 ≤ 2 * k * (k + 1) := by nlinarith
    nlinarith

private lemma padic_of_pow_mul {p k l n : ℕ} (hn : n ≠ 0) (h : p ^ k * l = n) (hl : ¬ p ∣ l) :
    padicValNat p n = k := by
  rw [Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv, Nat.maxPowDvdDiv_of_pow_mul_eq hn h hl]

private lemma sum_sylow_cons {p a m : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hm : m ≠ 0)
    (hnd : ¬ p ∣ m) (f : ℕ → ℕ → ℕ) :
    ∑ q ∈ (p ^ a * m).primeFactors, f q (padicValNat q (p ^ a * m)) =
      f p a + ∑ q ∈ m.primeFactors, f q (padicValNat q m) := by
  have hpa : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have hpf : (p ^ a * m).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hpa hm, Nat.primeFactors_prime_pow ha hp]; ext; simp
  have hpnot : p ∉ m.primeFactors := fun h ↦ hnd (Nat.dvd_of_mem_primeFactors h)
  rw [hpf, Finset.sum_insert hpnot, padic_of_pow_mul (mul_ne_zero hpa hm) rfl hnd]
  refine congrArg (f p a + ·) (Finset.sum_congr rfl fun q hqm ↦ ?_)
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hqp : q ≠ p := fun e ↦ hpnot (e ▸ hqm)
  have hfac : (p ^ a * m).factorization q = m.factorization q := by
    rw [Nat.factorization_mul hpa hm, Finsupp.coe_add, Pi.add_apply, hp.factorization_pow,
      Finsupp.single_eq_of_ne hqp, zero_add]
  simpa only [← Nat.multiplicity_eq_factorization hq, Nat.padicValNat_def] using
    congrArg (f q) hfac

private lemma sum_sylow_four_eq_five {n : ℕ} (p₁ p₂ p₃ p₄ a₁ a₂ a₃ a₄ : ℕ)
    (hcard : n = p₁ ^ a₁ * (p₂ ^ a₂ * (p₃ ^ a₃ * (p₄ ^ a₄ * 1))))
    (h : p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧ a₄ ≠ 0 ∧
      ¬ p₁ ∣ p₂ ^ a₂ * (p₃ ^ a₃ * (p₄ ^ a₄ * 1)) ∧ ¬ p₂ ∣ p₃ ^ a₃ * (p₄ ^ a₄ * 1) ∧
      ¬ p₃ ∣ p₄ ^ a₄ * 1 ∧ ¬ p₄ ∣ 1 ∧
      (if a₁ ≤ 2 then a₁ else a₁ - 1) + (if a₂ ≤ 2 then a₂ else a₂ - 1) +
        (if a₃ ≤ 2 then a₃ else a₃ - 1) + (if a₄ ≤ 2 then a₄ else a₄ - 1) = 5) :
    ∑ q ∈ n.primeFactors,
      (if padicValNat q n ≤ 2 then padicValNat q n else padicValNat q n - 1) = 5 := by
  rcases h with ⟨hp₁, hp₂, hp₃, hp₄, ha₁, ha₂, ha₃, ha₄, hd₁, hd₂, hd₃, hd₄, hs⟩
  have nz {t e : ℕ} (ht : t.Prime) := pow_ne_zero e ht.ne_zero
  let f := fun _ a : ℕ ↦ if a ≤ 2 then a else a - 1
  rw [hcard,
    sum_sylow_cons hp₁ ha₁ (mul_ne_zero (nz hp₂) (mul_ne_zero (nz hp₃)
      (mul_ne_zero (nz hp₄) one_ne_zero))) hd₁ f,
    sum_sylow_cons hp₂ ha₂ (mul_ne_zero (nz hp₃) (mul_ne_zero (nz hp₄) one_ne_zero)) hd₂ f,
    sum_sylow_cons hp₃ ha₃ (mul_ne_zero (nz hp₄) one_ne_zero) hd₃ f,
    sum_sylow_cons hp₄ ha₄ one_ne_zero hd₄ f, Nat.primeFactors_one, Finset.sum_empty]
  dsimp only [f]; omega

private lemma card_eq_of_orbit {G : Type*} [Group G] {H K : Subgroup G}
    (h : K ∈ MulAction.orbit (ConjAct G) H) : Nat.card K = Nat.card H := by
  obtain ⟨c, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp h
  exact Subgroup.card_map_of_injective (MulAut.conj c).injective

private lemma insert_nsn_le {G : Type*} [Group G] [Finite G] (U : Finset (Subgroup G))
    (K : Subgroup G) (hU : ∀ H ∈ U, H ≠ ⊥ ∧ ¬ H.IsSelfNormalizing)
    (hUi : (U : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H)
    (hKb : K ≠ ⊥) (hKn : ¬ K.IsSelfNormalizing)
    (hKo : ∀ H ∈ U, K ∉ MulAction.orbit (ConjAct G) H) :
    U.card + 1 ≤ Group.nonSelfNormalizingClassCount G := by
  classical
  rw [← Finset.card_insert_of_notMem fun hm ↦ hKo K hm (MulAction.mem_orbit_self K)]
  refine Group.card_le_nonSelfNormalizingClassCount_of_pairwise_not_mem_orbit (insert K U)
    (fun H hH ↦ (Finset.mem_insert.mp hH).elim
      (fun h ↦ h ▸ Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨hKb, hKn⟩)
      fun h ↦ Group.mem_nonSelfNormalizingSubgroups_iff.mpr (hU H h))
    fun H hH L hL hne horb ↦ by
      rcases Finset.mem_insert.mp hH with rfl | hHU <;> rcases Finset.mem_insert.mp hL with
        rfl | hLU
      exacts [hne rfl, hKo L hLU ((MulAction.orbit_eq_iff.mpr horb).symm ▸
        MulAction.mem_orbit_self _), hKo H hHU horb,
        hne (hUi hHU hLU (card_eq_of_orbit horb).symm)]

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

private lemma natCard_map_center {R : Type*} [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]
    (K : Subgroup SL(2, R)) (hm1 : (-1 : SL(2, R)) ∈ K) :
    Nat.card (K.map (QuotientGroup.mk' (Subgroup.center SL(2, R)))) * 2 = Nat.card K := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center SL(2, R))
  let φ : K →* K.map π := π.subgroupMap K
  have hsurj : Function.Surjective φ := π.subgroupMap_surjective K
  have hker : Nat.card φ.ker = 2 := by
    have hset : (φ.ker : Set K) = {1, ⟨-1, hm1⟩} := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, SetLike.mem_coe, Set.mem_insert_iff,
        Set.mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one]
      change π x = 1 ↔ x = 1 ∨ x = -1
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk',
        Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    have hne : (1 : K) ≠ ⟨-1, hm1⟩ := fun h ↦ by
      have h00 := congrArg (fun M : K ↦ (M.1 : Matrix (Fin 2) (Fin 2) R) 0 0) h
      simp only [OneMemClass.coe_one, Matrix.SpecialLinearGroup.coe_one,
        Matrix.SpecialLinearGroup.coe_neg, Matrix.one_apply_eq, Matrix.neg_apply] at h00
      exact NeZero.ne (2 : R) (by
        rw [← one_add_one_eq_two]; nth_rw 2 [h00]; exact add_neg_cancel 1)
    change Nat.card (φ.ker : Set K) = 2
    rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hne]
  have heq : Nat.card (K.map π) = φ.ker.index := by
    rw [Subgroup.index_eq_card]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv).symm
  calc Nat.card (K.map π) * 2 = φ.ker.index * Nat.card φ.ker := by rw [heq, hker]
    _ = Nat.card K := φ.ker.index_mul_card

private lemma map_center_nsn_of_conj {R : Type*} [CommRing R] [NoZeroDivisors R]
    (K : Subgroup SL(2, R)) (hm1 : (-1 : SL(2, R)) ∈ K) (W : SL(2, R)) (hW : W ∉ K)
    (hc1 : ∀ M ∈ K, W * M * W⁻¹ ∈ K) (hc2 : ∀ M ∈ K, W⁻¹ * M * W ∈ K) :
    ¬ (K.map (QuotientGroup.mk' (Subgroup.center SL(2, R)))).IsSelfNormalizing := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, R))
  intro hsn
  have hnorm : π W ∈ Subgroup.normalizer (K.map π : Set PSL(2, R)) := by
    rw [Subgroup.mem_normalizer_iff]; intro g; constructor
    · rintro ⟨M, hMK, rfl⟩
      exact ⟨W * M * W⁻¹, hc1 M hMK, by simp [map_mul, map_inv]⟩
    · intro ⟨M, hMK, hM⟩
      have hWg : g = π W⁻¹ * π M * π W := by
        simpa [mul_assoc] using congrArg (π W⁻¹ * · * π W) hM.symm
      rw [hWg]; exact ⟨W⁻¹ * M * W, hc2 M hMK, by simp [map_mul, map_inv]⟩
  have hmem : π W ∈ K.map π := (Subgroup.isSelfNormalizing_iff.mp hsn) ▸ hnorm
  obtain ⟨M, hMK, hMW⟩ := Subgroup.mem_map.mp hmem
  have hcent : M⁻¹ * W ∈ Subgroup.center SL(2, R) := by
    rw [← QuotientGroup.ker_mk' (Subgroup.center SL(2, R))]
    exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hMW, inv_mul_cancel])
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hcent with h | h
  · have : W = M := by simpa using congrArg (M * ·) h
    exact hW (this ▸ hMK)
  · have : W = -M := by simpa using congrArg (M * ·) h
    exact hW (this ▸ neg_one_mul M ▸ K.mul_mem hm1 hMK)

private lemma six_le_of_sylow_and_non_primePow {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hsum : ∑ q ∈ (Nat.card PSL(2, ZMod p)).primeFactors,
      (if padicValNat q (Nat.card PSL(2, ZMod p)) ≤ 2
        then padicValNat q (Nat.card PSL(2, ZMod p))
        else padicValNat q (Nat.card PSL(2, ZMod p)) - 1) = 5)
    (K : Subgroup PSL(2, ZMod p)) (hKb : K ≠ ⊥) (hKn : ¬ K.IsSelfNormalizing)
    (hKnp : ¬ IsPrimePow (Nat.card K)) :
    6 ≤ Group.nonSelfNormalizingClassCount PSL(2, ZMod p) := by
  have : Group.IsNonabelianSimple PSL(2, ZMod p) := isNonabelianSimple_psl2_zmod hp
  obtain ⟨U, hUc, hUp, hUi⟩ :=
    isNonabelianSimple_exists_finset_sylow_bounds (G := PSL(2, ZMod p))
  have hU5 : U.card = 5 := hUc.trans hsum
  have h := insert_nsn_le U K (fun H hH ↦ ⟨(hUp H hH).1, (hUp H hH).2.1⟩) hUi hKb hKn
    fun H hH horb ↦ hKnp ((card_eq_of_orbit horb).symm ▸ (hUp H hH).2.2.1)
  omega

/-! ### 1. Lower Bound for `PSL(2, 7)` -/

section PSL2Seven

private def sl7_m (a b c d : ZMod 7) (h : a * d - b * c = 1) : SL(2, ZMod 7) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; exact h⟩

private def sl7_X : SL(2, ZMod 7) := sl7_m 0 6 1 0 (by decide)
private def sl7_Y : SL(2, ZMod 7) := sl7_m 2 3 3 5 (by decide)
private def sl7_Z : SL(2, ZMod 7) := sl7_m 0 2 3 1 (by decide)
private def sl7_W : SL(2, ZMod 7) := sl7_m 1 1 1 2 (by decide)
private def sl7_A : SL(2, ZMod 7) := sl7_m 3 1 6 0 (by decide)
private def sl7_B : SL(2, ZMod 7) := sl7_m 1 1 5 6 (by decide)

private def sl7_V8L : Finset SL(2, ZMod 7) :=
  {1, -1, sl7_X, -sl7_X, sl7_Y, -sl7_Y, sl7_X * sl7_Y, -(sl7_X * sl7_Y)}

private def sl7_K12L : Finset SL(2, ZMod 7) :=
  {1, sl7_X, sl7_Y, sl7_X * sl7_Y, sl7_Z, sl7_X * sl7_Z, sl7_Y * sl7_Z, sl7_X * sl7_Y * sl7_Z,
    sl7_Z ^ 2, sl7_X * sl7_Z ^ 2, sl7_Y * sl7_Z ^ 2, sl7_X * sl7_Y * sl7_Z ^ 2}

private def sl7_K24L : Finset SL(2, ZMod 7) := sl7_K12L ∪ sl7_K12L.image (-·)

private def sl7_V8 : Subgroup SL(2, ZMod 7) where
  carrier := (sl7_V8L : Set SL(2, ZMod 7))
  one_mem' := by decide
  mul_mem' ha hb := (by decide : ∀ x y : sl7_V8L, x.1 * y.1 ∈ sl7_V8L) ⟨_, ha⟩ ⟨_, hb⟩
  inv_mem' hx := (by decide : ∀ a : sl7_V8L, a.1⁻¹ ∈ sl7_V8L) ⟨_, hx⟩

private lemma sl7_k24_split {x : SL(2, ZMod 7)} (hx : x ∈ sl7_K24L) :
    x ∈ sl7_K12L ∨ -x ∈ sl7_K12L := by
  rcases Finset.mem_union.mp hx with h | h
  · exact Or.inl h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr (by simpa using ha)

private lemma sl7_k24_neg {x : SL(2, ZMod 7)} (hx : x ∈ sl7_K24L) : -x ∈ sl7_K24L :=
  (sl7_k24_split hx).elim (fun h ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, h, rfl⟩))
    fun h ↦ Finset.mem_union_left _ h

private def sl7_K24 : Subgroup SL(2, ZMod 7) where
  carrier := (sl7_K24L : Set SL(2, ZMod 7))
  one_mem' := by decide
  mul_mem' {x y} hx hy := by
    have hk12 : ∀ a b : sl7_K12L, a.1 * b.1 ∈ sl7_K24L := by decide
    rcases sl7_k24_split hx with hx' | hx' <;> rcases sl7_k24_split hy with hy' | hy'
    · exact hk12 ⟨x, hx'⟩ ⟨y, hy'⟩
    · exact neg_neg (x * y) ▸ sl7_k24_neg (mul_neg x y ▸ hk12 ⟨x, hx'⟩ ⟨-y, hy'⟩)
    · exact neg_neg (x * y) ▸ sl7_k24_neg (neg_mul x y ▸ hk12 ⟨-x, hx'⟩ ⟨y, hy'⟩)
    · exact neg_mul_neg x y ▸ hk12 ⟨-x, hx'⟩ ⟨-y, hy'⟩
  inv_mem' hx := (by decide : ∀ a : sl7_K24L, a.1⁻¹ ∈ sl7_K24L) ⟨_, hx⟩

/-- `PSL(2, ZMod 7)` has at least `6` conjugacy classes of nontrivial non-self-normalizing
subgroups. -/
theorem six_le_nonSelfNormalizingClassCount_psl2_zmod_seven :
    6 ≤ Group.nonSelfNormalizingClassCount
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  classical
  let G := PSL(2, ZMod 7)
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ZMod 7))
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : NeZero (2 : ZMod 7) := neZero_two_zmod (by decide)
  have : Group.IsNonabelianSimple G := isNonabelianSimple_psl2_zmod (p := 7) (by decide)
  have hGcard : Nat.card G = 168 := by
    rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero (ZMod 7),
      Nat.card_zmod]; decide
  obtain ⟨U, hUc, hUp, hUi⟩ := isNonabelianSimple_exists_finset_sylow_bounds (G := G)
  have hU4 : U.card = 4 := by
    let f := fun _ a : ℕ ↦ if a ≤ 2 then a else a - 1
    rw [hGcard, show (168 : ℕ) = 2 ^ 3 * (3 ^ 1 * (7 ^ 1 * 1)) by decide,
      sum_sylow_cons (by decide) (by decide) (by decide) (by decide) f,
      sum_sylow_cons (by decide) (by decide) (by decide) (by decide) f,
      sum_sylow_cons (by decide) (by decide) (by decide) (by decide) f,
      Nat.primeFactors_one, Finset.sum_empty] at hUc
    norm_num [f] at hUc; exact hUc
  let C4 := Subgroup.zpowers (π sl7_A)
  have hA4 : (π sl7_A) ^ 4 = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, ← QuotientGroup.mk_one,
      Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
    exact Or.inr (by decide)
  have hA2 : (π sl7_A) ^ 2 ≠ 1 := by
    intro h
    rw [← map_pow, QuotientGroup.mk'_apply, ← QuotientGroup.mk_one,
      Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
    rcases h with h | h <;> exact absurd h (by decide)
  have hA1 : π sl7_A ≠ 1 := fun h ↦ hA2 (by rw [h, one_pow])
  have hC4card : Nat.card C4 = 4 := by
    rw [Nat.card_zpowers, (orderOf_eq_iff (by decide)).mpr ⟨hA4, fun m hm0 hm4 h ↦ by
      rw [← map_pow, QuotientGroup.mk'_apply, ← QuotientGroup.mk_one,
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
      interval_cases m <;> rcases h with h | h <;> exact absurd h (by decide)⟩]
  have hC4nsn := zpowers_nsn_of_conj_pow (π sl7_A) (π sl7_B) (-1) (-1) (by decide) hA4 hA1
    (fun m hm h ↦ by
      rw [Finset.mem_range] at hm
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
      exact (by decide : ∀ m ∈ Finset.range 4, sl7_B = sl7_A ^ m ∨ sl7_B = -(sl7_A ^ m) →
        False) m (Finset.mem_range.mpr hm) h)
    (by rw [← map_inv, ← map_mul, ← map_mul, (by decide : sl7_B * sl7_A * sl7_B⁻¹ = sl7_A⁻¹),
      zpow_neg_one, map_inv])
    (by rw [← map_inv, ← map_mul, ← map_mul, (by decide : sl7_B⁻¹ * sl7_A * sl7_B = sl7_A⁻¹),
      zpow_neg_one, map_inv])
  let V4 := sl7_V8.map π
  have hV8card : Nat.card sl7_V8 = 8 := by
    change Nat.card sl7_V8L = 8; rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
  have hV4card : Nat.card V4 = 4 := by
    have h : Nat.card V4 * 2 = Nat.card sl7_V8 :=
      natCard_map_center sl7_V8 (by decide : (-1 : SL(2, ZMod 7)) ∈ sl7_V8L)
    rw [hV8card] at h; omega
  have hV4bot : V4 ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot _).mp (by omega)
  have hV4nsn : ¬ V4.IsSelfNormalizing := map_center_nsn_of_conj sl7_V8
    (by decide : (-1 : SL(2, ZMod 7)) ∈ sl7_V8L) sl7_Z (by decide : sl7_Z ∉ sl7_V8L)
    (fun M hM ↦ (by decide : ∀ M : sl7_V8L, sl7_Z * M.1 * sl7_Z⁻¹ ∈ sl7_V8L) ⟨M, hM⟩)
    (fun M hM ↦ (by decide : ∀ M : sl7_V8L, sl7_Z⁻¹ * M.1 * sl7_Z ∈ sl7_V8L) ⟨M, hM⟩)
  have hV4sq : ∀ g ∈ V4, g ^ 2 = 1 := by
    rintro g ⟨M, hM, rfl⟩
    rcases (by decide : ∀ M : sl7_V8L, M.1 ^ 2 = 1 ∨ M.1 ^ 2 = -1) ⟨M, hM⟩ with h | h
    · rw [← map_pow, h, map_one]
    · rw [← map_pow, QuotientGroup.mk'_apply, ← QuotientGroup.mk_one,
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
      exact Or.inr (by rw [h, neg_neg])
  have hCV : V4 ∉ MulAction.orbit (ConjAct G) C4 := by
    intro horb
    obtain ⟨c, hc⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp horb
    have hmem : c * π sl7_A * c⁻¹ ∈ V4 := by
      rw [← hc]; exact ⟨π sl7_A, Subgroup.mem_zpowers _, rfl⟩
    have hsq := hV4sq _ hmem
    rw [← MulAut.conj_apply c, ← map_pow, MulAut.conj_apply] at hsq
    have : c * (π sl7_A) ^ 2 * c⁻¹ = 1 := hsq
    exact hA2 (by simpa [mul_assoc] using congrArg (c⁻¹ * · * c) this)
  let K12 := sl7_K24.map π
  have hK24card : Nat.card sl7_K24 = 24 := by
    change Nat.card sl7_K24L = 24; rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
  have hK12card : Nat.card K12 = 12 := by
    have h : Nat.card K12 * 2 = Nat.card sl7_K24 :=
      natCard_map_center sl7_K24 (by decide : (-1 : SL(2, ZMod 7)) ∈ sl7_K24L)
    rw [hK24card] at h; omega
  have hK12bot : K12 ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot _).mp (by omega)
  have hK12nsn : ¬ K12.IsSelfNormalizing := map_center_nsn_of_conj sl7_K24
    (by decide : (-1 : SL(2, ZMod 7)) ∈ sl7_K24L) sl7_W (by decide : sl7_W ∉ sl7_K24L)
    (fun M hM ↦ (by decide : ∀ M : sl7_K24L, sl7_W * M.1 * sl7_W⁻¹ ∈ sl7_K24L) ⟨M, hM⟩)
    (fun M hM ↦ (by decide : ∀ M : sl7_K24L, sl7_W⁻¹ * M.1 * sl7_W ∈ sl7_K24L) ⟨M, hM⟩)
  have hK12np : ¬ IsPrimePow (Nat.card K12) := by rw [hK12card]; decide
  obtain ⟨K, hKb, hKn, hKc4, hKo⟩ :
      ∃ K : Subgroup G, K ≠ ⊥ ∧ ¬ K.IsSelfNormalizing ∧ Nat.card K = 4 ∧
        ∀ H ∈ U, K ∉ MulAction.orbit (ConjAct G) H := by
    by_cases h1 : ∀ H ∈ U, C4 ∉ MulAction.orbit (ConjAct G) H
    · exact ⟨C4, hC4nsn.1, hC4nsn.2, hC4card, h1⟩
    · push Not at h1; obtain ⟨H1, hH1, horb1⟩ := h1
      refine ⟨V4, hV4bot, hV4nsn, hV4card, fun H2 hH2 horb2 ↦ hCV ?_⟩
      obtain rfl := hUi hH1 hH2 ((card_eq_of_orbit horb1).symm.trans
        ((hC4card.trans hV4card.symm).trans (card_eq_of_orbit horb2)))
      exact (MulAction.orbit_eq_iff.mpr horb1).symm ▸ horb2
  have hKU : K ∉ U := fun hm ↦ hKo K hm (MulAction.mem_orbit_self K)
  have hK12U : K12 ∉ insert K U := fun hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hK12np (by rw [hKc4]; decide)
    · exact hK12np (hUp K12 hm).2.2.1
  have hle := Group.card_le_nonSelfNormalizingClassCount_of_pairwise_not_mem_orbit
    (insert K12 (insert K U)) (fun H hH ↦ by
      rcases Finset.mem_insert.mp hH with rfl | hH
      · exact Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨hK12bot, hK12nsn⟩
      · rcases Finset.mem_insert.mp hH with rfl | hH
        · exact Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨hKb, hKn⟩
        · exact Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨(hUp H hH).1, (hUp H hH).2.1⟩)
    fun H hH L hL hne horb ↦ by
      have hnp : ∀ M ∈ insert K U, IsPrimePow (Nat.card M) := fun M hM ↦
        (Finset.mem_insert.mp hM).elim (fun h ↦ by rw [h, hKc4]; decide) fun h ↦ (hUp M h).2.2.1
      rcases Finset.mem_insert.mp hH with rfl | hH <;>
        rcases Finset.mem_insert.mp hL with rfl | hL
      · exact hne rfl
      · exact hK12np ((card_eq_of_orbit horb) ▸ hnp L hL)
      · exact hK12np ((card_eq_of_orbit horb).symm ▸ hnp H hH)
      · rcases Finset.mem_insert.mp hH with rfl | hHU <;>
          rcases Finset.mem_insert.mp hL with rfl | hLU
        exacts [hne rfl, hKo L hLU ((MulAction.orbit_eq_iff.mpr horb).symm ▸
          MulAction.mem_orbit_self _), hKo H hHU horb,
          hne (hUi hHU hLU (card_eq_of_orbit horb).symm)]
  rw [Finset.card_insert_of_notMem hK12U, Finset.card_insert_of_notMem hKU, hU4] at hle
  exact hle

end PSL2Seven

/-! ### 2. Lower Bounds for `PSL(2, 11)` and `PSL(2, 23)` via Non-Split Cartan Tori -/

private lemma sl2_cartan_map_nsn {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (u v : ZMod p) (huv : u ^ 2 + v ^ 2 = -1) :
    let K := (Matrix.SpecialLinearGroup.nonSplitCartanZMod p).map
      (QuotientGroup.mk' (Subgroup.center SL(2, ZMod p)))
    Nat.card K = (p + 1) / 2 ∧ K ≠ ⊥ ∧ ¬ K.IsSelfNormalizing := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  have : NeZero (2 : ZMod p) := neZero_two_zmod hp3
  have : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
  let C := Matrix.SpecialLinearGroup.nonSplitCartanZMod p
  have hm1 : (-1 : SL(2, ZMod p)) ∈ C := by simp [C]
  have hCc : Nat.card C = p + 1 := Matrix.SpecialLinearGroup.natCard_nonSplitCartanZMod p hp4
  have hKc :
      Nat.card (C.map (QuotientGroup.mk' (Subgroup.center SL(2, ZMod p)))) = (p + 1) / 2 := by
    have := natCard_map_center C hm1; omega
  have hKb : C.map (QuotientGroup.mk' (Subgroup.center SL(2, ZMod p))) ≠ ⊥ :=
    (Subgroup.one_lt_card_iff_ne_bot _).mp (by omega)
  let W : SL(2, ZMod p) := ⟨Matrix.of ![![u, v], ![v, -u]], by
    rw [Matrix.det_fin_two]; simp; linear_combination -huv⟩
  have hW2 : W * W = -1 := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [W]
    · linear_combination huv
    · ring
    · ring
    · linear_combination huv
  have hWinv : W⁻¹ = -W := inv_eq_of_mul_eq_one_right (by rw [mul_neg, hW2, neg_neg])
  have hWnot : W ∉ C := by
    intro hW
    rw [Matrix.SpecialLinearGroup.mem_nonSplitCartanZMod_iff] at hW
    obtain ⟨h0, h1⟩ := hW
    change u = -u at h0; change v = -v at h1
    have h2u : (2 : ZMod p) * u = 0 := by linear_combination h0
    have h2v : (2 : ZMod p) * v = 0 := by linear_combination h1
    have hu0 : u = 0 := (mul_eq_zero.mp h2u).resolve_left (NeZero.ne 2)
    have hv0 : v = 0 := (mul_eq_zero.mp h2v).resolve_left (NeZero.ne 2)
    rw [hu0, hv0] at huv
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by rw [← neg_inj, neg_zero, ← huv]; ring)
  have hc1 : ∀ M ∈ C, W * M * W⁻¹ ∈ C := by
    intro M hM
    rw [Matrix.SpecialLinearGroup.mem_nonSplitCartanZMod_iff] at hM ⊢
    rw [hWinv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_neg]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
    have hW00 : (W : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = u := rfl
    have hW01 : (W : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = v := rfl
    have hW10 : (W : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = v := rfl
    have hW11 : (W : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = -u := rfl
    rw [hW00, hW01, hW10, hW11, hM.1, hM.2]
    constructor <;> ring
  have hc2 : ∀ M ∈ C, W⁻¹ * M * W ∈ C := by
    intro M hM
    have hWeq : W = -W⁻¹ := by rw [hWinv, neg_neg]
    have heq : W⁻¹ * M * W = W * M * W⁻¹ := by rw [hWinv, hWeq]; simp [mul_assoc]
    exact heq ▸ hc1 M hM
  exact ⟨hKc, hKb, map_center_nsn_of_conj C hm1 W hWnot hc1 hc2⟩

/-- `PSL(2, ZMod 11)` has at least `6` conjugacy classes of nontrivial non-self-normalizing
subgroups. -/
theorem six_le_nonSelfNormalizingClassCount_psl2_zmod_eleven :
    6 ≤ Group.nonSelfNormalizingClassCount
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : NeZero (2 : ZMod 11) := neZero_two_zmod (by decide)
  have hGcard : Nat.card PSL(2, ZMod 11) = 660 := by
    rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero (ZMod 11),
      Nat.card_zmod]; decide
  have hsum := sum_sylow_four_eq_five 2 3 5 11 2 1 1 1
    (hGcard.trans (by decide)) (by decide)
  obtain ⟨hKc, hKb, hKn⟩ := sl2_cartan_map_nsn (p := 11) (by decide) 1 3
    (by rw [eq_neg_iff_add_eq_zero]; norm_cast)
  exact six_le_of_sylow_and_non_primePow (p := 11) (by decide) hsum _ hKb hKn
    (by rw [hKc]; decide)

/-- `PSL(2, ZMod 23)` has at least `6` conjugacy classes of nontrivial non-self-normalizing
subgroups. -/
theorem six_le_nonSelfNormalizingClassCount_psl2_zmod_twentythree :
    6 ≤ Group.nonSelfNormalizingClassCount
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 23)) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have : NeZero (2 : ZMod 23) := neZero_two_zmod (by decide)
  have hGcard : Nat.card PSL(2, ZMod 23) = 6072 := by
    rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero (ZMod 23),
      Nat.card_zmod]; decide
  have hsum := sum_sylow_four_eq_five 2 3 11 23 3 1 1 1
    (hGcard.trans (by decide)) (by decide)
  obtain ⟨hKc, hKb, hKn⟩ := sl2_cartan_map_nsn (p := 23) (by decide) 3 6
    (by rw [eq_neg_iff_add_eq_zero]; norm_cast)
  exact six_le_of_sylow_and_non_primePow (p := 23) (by decide) hsum _ hKb hKn
    (by rw [hKc]; decide)

/-! ### 3. Lower Bound for `PSL(2, 13)` -/

private def sl13_A : SL(2, ZMod 13) :=
  ⟨Matrix.of ![![2, 0], ![0, 7]], by rw [Matrix.det_fin_two]; decide⟩
private def sl13_Z : SL(2, ZMod 13) :=
  ⟨Matrix.of ![![0, 1], ![12, 0]], by rw [Matrix.det_fin_two]; decide⟩

/-- `PSL(2, ZMod 13)` has at least `6` conjugacy classes of nontrivial non-self-normalizing
subgroups. -/
theorem six_le_nonSelfNormalizingClassCount_psl2_zmod_thirteen :
    6 ≤ Group.nonSelfNormalizingClassCount
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 13)) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : NeZero (2 : ZMod 13) := neZero_two_zmod (by decide)
  have hGcard : Nat.card PSL(2, ZMod 13) = 1092 := by
    rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero (ZMod 13),
      Nat.card_zmod]; decide
  have hsum := sum_sylow_four_eq_five 2 3 7 13 2 1 1 1
    (hGcard.trans (by decide)) (by decide)
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ZMod 13))
  have hA6 : (π sl13_A) ^ 6 = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, ← QuotientGroup.mk_one,
      Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
    exact Or.inr (by decide)
  have hA1 : π sl13_A ≠ 1 := by
    intro h
    rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_one,
      Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
    rcases h with h | h <;> exact absurd h (by decide)
  have hKcard : Nat.card (Subgroup.zpowers (π sl13_A)) = 6 := by
    rw [Nat.card_zpowers, (orderOf_eq_iff (by decide)).mpr ⟨hA6, fun m hm0 hm6 h ↦ by
      rw [← map_pow, QuotientGroup.mk'_apply, ← QuotientGroup.mk_one,
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
      interval_cases m <;> rcases h with h | h <;> exact absurd h (by decide)⟩]
  have hKnsn := zpowers_nsn_of_conj_pow (π sl13_A) (π sl13_Z) (-1) (-1) (by decide) hA6 hA1
    (fun m hm h ↦ by
      rw [Finset.mem_range] at hm
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
      exact (by decide : ∀ m ∈ Finset.range 6, sl13_Z = sl13_A ^ m ∨ sl13_Z = -(sl13_A ^ m) →
        False) m (Finset.mem_range.mpr hm) h)
    (by rw [← map_inv, ← map_mul, ← map_mul, (by decide : sl13_Z * sl13_A * sl13_Z⁻¹ = sl13_A⁻¹),
      zpow_neg_one, map_inv])
    (by rw [← map_inv, ← map_mul, ← map_mul, (by decide : sl13_Z⁻¹ * sl13_A * sl13_Z = sl13_A⁻¹),
      zpow_neg_one, map_inv])
  exact six_le_of_sylow_and_non_primePow (p := 13) (by decide) hsum _ hKnsn.1 hKnsn.2
    (by rw [hKcard]; decide)

end Papers.arxiv_2502_14480
