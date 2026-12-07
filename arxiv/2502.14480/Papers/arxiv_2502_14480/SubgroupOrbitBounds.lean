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

public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Tactic.FinCases
import Papers.arxiv_2502_14480.Basic

/-!
# Subgroup, Conjugacy-Orbit, and Class-Count Bounds

Reusable internal subgroup, conjugacy-orbit, normalizer, and class-count infrastructure for the
$\mathcal{D}_4$ solvable classification (`SmallD4MultiPrime.lean` and `SmallD4Solvable.lean`),
under standard Lean axioms.

## Main declarations

- **Membership & orbit disjointness**: `mem_nsn`, `mem_nsnIn`, `mem_nsn_of_in`, `not_orb_card`,
  `not_orb_norm`, `not_orb_cyc`, `nsnIn_of_nilp_card`, `nsnIn_map_of_nilp`, `nsnIn_zpowers`.
- **Class-count lower bounds**: `le_nsnIn_of_fin`, `le_nsn_of_fin`, `four_in_normal_of_pairs`,
  `quot_prime_of_three_in_normal`.
- **Normalizer, commutator, and $p$-group bounds**: `conj_smul_le_normal`, `sylow_card_pow_mul`,
  `pow_mod_cancel`, `ncard_orbit_mul_normalizer`, `ncard_orbit_dvd_quot`, `exists_pgroup_sub_card`,
  `normalizer_map_subtype_of_normal`, `normal_of_characteristic_map`, `center_map_normal`,
  `le_center_of_isCyclic_map_normal`, `isZGroup_quot_commutator_isMulCommutative`,
  `isMulCommutative_of_sup_top_comm`, `card_subgroups_prime_of_prime_sq_not_isCyclic`.

## Source correspondence

Internal subgroup-lattice, conjugacy-orbit, and class-count infrastructure supporting
Proposition 1 (bullet 4) in `main.tex` (line 128).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped Pointwise

/-- Membership criterion for `Group.nonSelfNormalizingSubgroups`. -/
theorem mem_nsn {G : Type*} [Group G] {H : Subgroup G} (hb : H ≠ ⊥)
    (hn : ¬ H.IsSelfNormalizing) : H ∈ Group.nonSelfNormalizingSubgroups G :=
  Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨hb, hn⟩

/-- Membership criterion for `Group.nonSelfNormalizingSubgroupsIn`. -/
theorem mem_nsnIn {G : Type*} [Group G] [Finite G] {N H : Subgroup G} (hHN : H ≤ N)
    (h1 : 1 < Nat.card H) (hlt : Nat.card H < Nat.card N) (hnsn : ¬ H.IsSelfNormalizing) :
    H ∈ Group.nonSelfNormalizingSubgroupsIn N :=
  Group.mem_nonSelfNormalizingSubgroupsIn_iff.mpr
    ⟨(Subgroup.one_lt_card_iff_ne_bot _).mp h1,
      lt_of_le_of_ne hHN fun e ↦ hlt.ne (congrArg (fun K : Subgroup G ↦ Nat.card K) e), hnsn⟩

/-- Any member of `nonSelfNormalizingSubgroupsIn N` belongs to `nonSelfNormalizingSubgroups G`. -/
theorem mem_nsn_of_in {G : Type*} [Group G] {N H : Subgroup G}
    (h : H ∈ Group.nonSelfNormalizingSubgroupsIn N) : H ∈ Group.nonSelfNormalizingSubgroups G :=
  let h' := Group.mem_nonSelfNormalizingSubgroupsIn_iff.mp h; mem_nsn h'.1 h'.2.2

/-- Subgroups of unequal cardinalities cannot lie in the same `ConjAct G`-orbit. -/
theorem not_orb_card {G : Type*} [Group G] {A B : Subgroup G}
    (hne : Nat.card A ≠ Nat.card B) : B ∉ MulAction.orbit (ConjAct G) A :=
  fun h ↦ hne (Group.natCard_eq_of_mem_orbit h).symm

/-- Conjugating a subgroup contained in a normal subgroup `N` stays inside `N`. -/
theorem conj_smul_le_normal {G : Type*} [Group G] {N H : Subgroup G} [hN : N.Normal]
    (hH : H ≤ N) (g : G) : MulAut.conj g • H ≤ N := fun _ hx ↦ by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
  simpa [MulAut.smul_def, mul_assoc] using hN.conj_mem _ (hH hx) g

/-- A subgroup distinct from a normal subgroup `A` is not in the `ConjAct G`-orbit of `A`. -/
theorem not_orb_norm {G : Type*} [Group G] [Finite G] {A B : Subgroup G} [A.Normal]
    (hne : B ≠ A) : B ∉ MulAction.orbit (ConjAct G) A := fun ho ↦ hne <| by
  obtain ⟨g, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp ho
  exact Subgroup.eq_of_le_of_card_ge (conj_smul_le_normal le_rfl g)
    (show Nat.card (MulAut.conj g • A : Subgroup G) = Nat.card A from
      Subgroup.card_map_of_injective (MulAut.conj g).injective).ge

/-- A noncyclic subgroup is not conjugate to a cyclic subgroup. -/
theorem not_orb_cyc {G : Type*} [Group G] {A B : Subgroup G} (hA : IsCyclic A)
    (hB : ¬ IsCyclic B) : B ∉ MulAction.orbit (ConjAct G) A := fun h ↦ hB <| by
  obtain ⟨g, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp h
  exact isCyclic_of_surjective _
    (Subgroup.equivMapOfInjective A _ (MulAut.conj g).injective).surjective

/-- Cardinality of a `p`-Sylow subgroup when `Nat.card N = p ^ a * q ^ b` with `p ≠ q`. -/
theorem sylow_card_pow_mul {N : Type*} [Group N] [Finite N] {p q a b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hN : Nat.card N = p ^ a * q ^ b) :
    let _ : Fact p.Prime := ⟨hp⟩; ∀ P : Sylow p N, Nat.card (P : Subgroup N) = p ^ a := fun P ↦ by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [P.card_eq_multiplicity, hN, Nat.factorization_mul (pow_ne_zero a hp.ne_zero)
    (pow_ne_zero b hq.ne_zero)]
  simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
    fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)]

/-- Modular inverse exponent trick: if `A ^ q = 1` and `q ∤ m`, some `A ^ (m * t) = A`. -/
theorem pow_mod_cancel {M : Type*} [Monoid M] {A : M} {m q : ℕ} (hq : q.Prime)
    (hm : ¬ q ∣ m) (hAq : A ^ q = 1) : ∃ t : ℕ, A ^ (m * t) = A := by
  have _ : Fact q.Prime := ⟨hq⟩; let inv := ((m : ZMod q)⁻¹).val
  have ht : (m * inv) % q = 1 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id,
      mul_inv_cancel₀ (mt (ZMod.natCast_eq_zero_iff m q).mp hm), ZMod.val_one]
  exact ⟨inv, by rw [← Nat.div_add_mod (m * inv) q, ht, pow_add, pow_mul, hAq]; simp⟩

/-- Orbit-stabilizer cardinality identity for `ConjAct G` acting on subgroups. -/
theorem ncard_orbit_mul_normalizer {G : Type*} [Group G] [Finite G] (M : Subgroup G) :
    Nat.card (MulAction.orbit (ConjAct G) M) * Nat.card (Subgroup.normalizer (M : Set G)) =
      Nat.card G := by
  classical
  have _ := Fintype.ofFinite G; have _ := Fintype.ofFinite (ConjAct G)
  have _ := Fintype.ofFinite (MulAction.orbit (ConjAct G) M)
  have _ := Fintype.ofFinite (MulAction.stabilizer (ConjAct G) M)
  have hiff (g : G) : ConjAct.toConjAct g ∈ MulAction.stabilizer (ConjAct G) M ↔
      g ∈ Subgroup.normalizer (M : Set G) := by
    simp only [MulAction.mem_stabilizer_iff, SetLike.ext_iff, ← map_inv, ConjAct.toConjAct_smul,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, Subgroup.mem_normalizer_iff]
    exact ⟨fun h x ↦ by simpa [mul_assoc] using h (g * x * g⁻¹),
      fun h x ↦ by simpa [mul_assoc] using h (g⁻¹ * x * g)⟩
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) M
  simp only [← Nat.card_eq_fintype_card, Nat.card_congr ConjAct.ofConjAct.toEquiv] at hos
  rwa [← Nat.card_congr (⟨fun g ↦ ⟨ConjAct.toConjAct g.1, (hiff g.1).mpr g.2⟩,
    fun x ↦ ⟨ConjAct.ofConjAct x.1, (hiff _).mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    ↥(Subgroup.normalizer (M : Set G)) ≃ ↥(MulAction.stabilizer (ConjAct G) M))] at hos

/-- The size of the `G`-conjugacy class of `M` divides `|G / N|` whenever `N ≤ N_G(M)`. -/
theorem ncard_orbit_dvd_quot {G : Type*} [Group G] [Finite G] {N M : Subgroup G}
    (hN : N ≤ Subgroup.normalizer (M : Set G)) :
    Nat.card (MulAction.orbit (ConjAct G) M) ∣ Nat.card (G ⧸ N) := by
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hN
  refine ⟨k, (Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N)) ?_).symm⟩
  rw [mul_assoc, mul_comm k, ← hk, ncard_orbit_mul_normalizer]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup N

private lemma finset_card_of_not_orb {G : Type*} [Group G] [DecidableEq (Subgroup G)] {k : ℕ}
    (f : Fin k → Subgroup G)
    (hp : ∀ i j : Fin k, i < j → f j ∉ MulAction.orbit (ConjAct G) (f i)) :
    (Finset.univ.image f).card = k ∧ (Finset.univ.image f : Set (Subgroup G)).Pairwise
      fun X Y ↦ Y ∉ MulAction.orbit (ConjAct G) X := by
  have hinj : Function.Injective f := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [absurd (hij ▸ MulAction.mem_orbit_self _) (hp i j h), rfl,
      absurd (hij ▸ MulAction.mem_orbit_self _) (hp j i h)]
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], fun X hX Y hY hXY ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
  rcases lt_trichotomy i j with h | rfl | h
  exacts [hp i j h, fun _ ↦ hXY rfl,
    fun ho ↦ hp j i h (MulAction.orbit_eq_iff.mp (MulAction.orbit_eq_iff.mpr ho).symm)]

/-- Lower bound `k ≤ D_G(N)` from `k` pairwise non-conjugate members of
`Group.nonSelfNormalizingSubgroupsIn N`. -/
theorem le_nsnIn_of_fin {G : Type*} [Group G] [Finite G] {N : Subgroup G} {k : ℕ}
    (f : Fin k → Subgroup G) (hf : ∀ i, f i ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hp : ∀ i j : Fin k, i < j → f j ∉ MulAction.orbit (ConjAct G) (f i)) :
    k ≤ Group.nonSelfNormalizingClassCountIn N := by
  have _ := Classical.decEq (Subgroup G); obtain ⟨hc, hpw⟩ := finset_card_of_not_orb f hp
  exact hc ▸ Group.card_le_nonSelfNormalizingClassCountIn_of_pairwise_not_mem_orbit _
    (fun _ h ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact hf i) hpw

/-- Lower bound `k ≤ D(G)` from `k` pairwise non-conjugate members of
`Group.nonSelfNormalizingSubgroups G`. -/
theorem le_nsn_of_fin {G : Type*} [Group G] [Finite G] {k : ℕ} (f : Fin k → Subgroup G)
    (hf : ∀ i, f i ∈ Group.nonSelfNormalizingSubgroups G)
    (hp : ∀ i j : Fin k, i < j → f j ∉ MulAction.orbit (ConjAct G) (f i)) :
    k ≤ Group.nonSelfNormalizingClassCount G := by
  have _ := Classical.decEq (Subgroup G); obtain ⟨hc, hpw⟩ := finset_card_of_not_orb f hp
  exact hc ▸ Group.card_le_nonSelfNormalizingClassCount_of_pairwise_not_mem_orbit _
    (fun _ h ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact hf i) hpw

/-- Contradiction from two non-conjugate pairs `(A, B)` and `(C, D)` inside `N` of distinct
cross-cardinalities when `D_G(N) ≤ 3`. -/
theorem four_in_normal_of_pairs {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    (hIn : Group.nonSelfNormalizingClassCountIn N ≤ 3) {A B C D : Subgroup G}
    (hA : A ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hB : B ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hC : C ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hD : D ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hAB : B ∉ MulAction.orbit (ConjAct G) A) (hCD : D ∉ MulAction.orbit (ConjAct G) C)
    (hAC : Nat.card A ≠ Nat.card C) (hAD : Nat.card A ≠ Nat.card D)
    (hBC : Nat.card B ≠ Nat.card C) (hBD : Nat.card B ≠ Nat.card D) : False :=
  absurd (le_nsnIn_of_fin ![A, B, C, D] (fun i ↦ by fin_cases i <;> assumption) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
      | exact absurd hij (by decide) | exact hAB | exact not_orb_card hAC | exact not_orb_card hAD
      | exact not_orb_card hBC | exact not_orb_card hBD | exact hCD)) (by omega)

/-- When `D(G) = 4` and a proper nontrivial normal subgroup `N` already contains `3`
non-conjugate classes in `D_G(N)`, `|G / N|` is prime. -/
theorem quot_prime_of_three_in_normal {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 4) {N : Subgroup G} [N.Normal] (hbot : N ≠ ⊥)
    (htop : N ≠ ⊤) {A B C : Subgroup G} (hA : A ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hB : B ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hC : C ∈ Group.nonSelfNormalizingSubgroupsIn N) (hAB : B ∉ MulAction.orbit (ConjAct G) A)
    (hAC : C ∉ MulAction.orbit (ConjAct G) A) (hBC : C ∉ MulAction.orbit (ConjAct G) B) :
    (Nat.card (G ⧸ N)).Prime :=
  have _ : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr htop
  prop_D0_iff.mp <| by
    have := le_nsnIn_of_fin ![A, B, C] (fun i ↦ by fin_cases i <;> assumption) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
        (first | exact absurd hij (by decide) | assumption)
    have := lemma_D_quotient_add (N := N) hbot htop; omega

/-- Any nontrivial proper subgroup of a nilpotent normal subgroup `N` lies in
`nonSelfNormalizingSubgroupsIn N`. -/
theorem nsnIn_of_nilp_card {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [Group.IsNilpotent N] {H : Subgroup G} (hHN : H ≤ N) (h1 : 1 < Nat.card H)
    (hlt : Nat.card H < Nat.card N) : H ∈ Group.nonSelfNormalizingSubgroupsIn N := by
  have htop : H.subgroupOf N < ⊤ := lt_top_iff_ne_top.mpr fun ht ↦ hlt.ne <|
    congrArg (fun K : Subgroup G ↦ Nat.card K) <| le_antisymm hHN fun x hx ↦
      Subgroup.mem_subgroupOf.mp (ht ▸ Subgroup.mem_top (⟨x, hx⟩ : N))
  obtain ⟨⟨n, hn⟩, hnorm, hnmem⟩ :=
    IsConcreteLE.exists_of_lt (Group.normalizerCondition_of_isNilpotent (H.subgroupOf N) htop)
  have hm := Subgroup.mem_normalizer_iff.mp hnorm
  exact mem_nsnIn hHN h1 hlt <| Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mpr <|
    lt_of_le_of_ne Subgroup.le_normalizer fun e ↦ hnmem <| e ▸ Subgroup.mem_normalizer_iff.mpr
      fun g ↦ ⟨fun hg ↦ (hm ⟨g, hHN hg⟩).mp hg, fun hg ↦ (hm ⟨g, by
        simpa [mul_assoc] using N.mul_mem (N.mul_mem (N.inv_mem hn) (hHN hg)) hn⟩).mpr hg⟩

/-- Image in `G` of a nontrivial proper subgroup of a nilpotent subgroup `N` belongs to
`nonSelfNormalizingSubgroupsIn N`. -/
theorem nsnIn_map_of_nilp {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [Group.IsNilpotent N] (H₀ : Subgroup N) (h1 : 1 < Nat.card H₀)
    (hlt : Nat.card H₀ < Nat.card N) :
    H₀.map N.subtype ∈ Group.nonSelfNormalizingSubgroupsIn N :=
  nsnIn_of_nilp_card (Subgroup.map_subtype_le _)
    (by rwa [Subgroup.card_subtype]) (by rwa [Subgroup.card_subtype])

/-- Image in `G` of `Subgroup.zpowers x` inside nilpotent `N` belongs to
`nonSelfNormalizingSubgroupsIn N`. -/
theorem nsnIn_zpowers {G : Type*} [Group G] [Finite G] {N : Subgroup G} [Group.IsNilpotent N]
    {x : N} (h1 : 1 < orderOf x) (hlt : orderOf x < Nat.card N) :
    (Subgroup.zpowers x).map N.subtype ∈ Group.nonSelfNormalizingSubgroupsIn N :=
  nsnIn_map_of_nilp _ (by rwa [Nat.card_zpowers]) (by rwa [Nat.card_zpowers])

/-- Existence of a normal subgroup of order `p ^ k` in a `p`-group of order `p ^ a` (`k ≤ a`). -/
theorem exists_pgroup_sub_card {H : Type*} [Group H] [Finite H] {p a k : ℕ} [Fact p.Prime]
    (hH : Nat.card H = p ^ a) (hk : k ≤ a) : ∃ K : Subgroup H, K.Normal ∧ Nat.card K = p ^ k :=
  let ⟨K, hKn, _, _, hK⟩ := (IsPGroup.of_card hH).exists_normal_between_card_eq_pow
    (M := ⊥) (N := ⊤) bot_le (by simp) (by simpa using hH) (Nat.zero_le k) hk
  ⟨K, hKn, hK⟩

/-- A normal subgroup `M₀ ⊴ N` embeds into `G` with `N` inside its normalizer. -/
theorem normalizer_map_subtype_of_normal {G : Type*} [Group G] {N : Subgroup G}
    {M₀ : Subgroup N} [hM₀ : M₀.Normal] :
    N ≤ Subgroup.normalizer ((M₀.map N.subtype : Subgroup G) : Set G) := fun n hn ↦
  Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨fun ⟨x, hx, h⟩ ↦
    ⟨⟨n, hn⟩ * x * ⟨n, hn⟩⁻¹, hM₀.conj_mem x hx _, by simp [← h, mul_assoc]⟩, fun ⟨y, hy, h⟩ ↦
    have h' : n⁻¹ * (y : G) * n = g := by rw [show (y : G) = n * g * n⁻¹ from h]; group
    have hgN : g ∈ N := by simpa [h'] using N.mul_mem (N.mul_mem (N.inv_mem hn) y.2) hn
    ⟨⟨g, hgN⟩, (Subtype.ext (by simp [← h']) :
      (⟨n, hn⟩⁻¹ : N) * y * (⟨n, hn⟩⁻¹)⁻¹ = ⟨g, hgN⟩) ▸ hM₀.conj_mem y hy _, rfl⟩⟩

/-- A characteristic subgroup of a normal subgroup `N ⊴ G` is normal in `G`. -/
theorem normal_of_characteristic_map {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {K₀ : Subgroup N} (hK : K₀.Characteristic) : (K₀.map N.subtype).Normal :=
  ⟨fun _ ⟨x, hx, h⟩ g ↦ ⟨MulAut.conjNormal g x,
    Subgroup.mem_comap.mp ((hK.fixed (MulAut.conjNormal (H := N) g)).symm ▸ hx),
    by simp [← h, mul_assoc]⟩⟩

/-- The image of `Subgroup.center N` in `G` is normal in `G` when `N ⊴ G`. -/
theorem center_map_normal {G : Type*} [Group G] {N : Subgroup G} [N.Normal] :
    ((Subgroup.center N).map N.subtype).Normal :=
  normal_of_characteristic_map (Subgroup.characteristic_iff_le_comap.mpr fun φ _ hx ↦
    Subgroup.mem_center_iff.mpr fun y ↦ by
      simpa using congrArg φ (Subgroup.mem_center_iff.mp hx (φ.symm y)))

/-- A cyclic subgroup of `[G, G]` that is normal in `G` lies in `center [G, G]`. -/
theorem le_center_of_isCyclic_map_normal {G : Type*} [Group G]
    {K₀ : Subgroup (_root_.commutator G)}
    (hKnorm : (K₀.map (_root_.commutator G).subtype).Normal) (hcyc : IsCyclic K₀) :
    K₀ ≤ Subgroup.center (_root_.commutator G) := fun x hx ↦ Subgroup.mem_center_iff.mpr fun y ↦ by
  let K := K₀.map (_root_.commutator G).subtype
  have _ := isCyclic_of_surjective _
    (K₀.equivMapOfInjective _ (_root_.commutator G).subtype_injective).surjective
  exact Subtype.ext ((MulAut.ker_conjNormal K ▸ MonoidHom.mem_ker.mpr
    ((IsCyclic.mulAutMulEquiv K).injective ((Group.Abelianization.commutator_le_ker
      ((IsCyclic.mulAutMulEquiv K).toMonoidHom.comp (MulAut.conjNormal (H := K))) y.2).trans
      (map_one _).symm))) x (Subgroup.mem_map_of_mem _ hx)).symm

/-- If `[N, N] ≤ Z(N)` and `|N / [N, N]|` is squarefree, then `N` is commutative. -/
theorem isZGroup_quot_commutator_isMulCommutative {N : Type*} [Group N] [Finite N]
    (hZ : _root_.commutator N ≤ Subgroup.center N)
    (hsq : Squarefree (Nat.card (N ⧸ _root_.commutator N))) : IsMulCommutative N :=
  have _ : IsZGroup (N ⧸ _root_.commutator N) := IsZGroup.of_squarefree hsq
  have _ : IsCyclic (N ⧸ Subgroup.center N) := isCyclic_of_surjective
    (QuotientGroup.map _ _ (MonoidHom.id N) hZ) fun q ↦ Quotient.inductionOn' q fun x ↦ ⟨x, rfl⟩
  isMulCommutative_of_isCyclic_quotient_center_self N

/-- A group spanned by two elementwise-commuting commutative subgroups is commutative. -/
theorem isMulCommutative_of_sup_top_comm {N : Type*} [Group N] {A B : Subgroup N}
    (htop : A ⊔ B = ⊤) [IsMulCommutative A] [IsMulCommutative B]
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) : IsMulCommutative N :=
  have h := Subgroup.isMulCommutative_sup_of_commute (A := A) (H := B) hcomm
  ⟨⟨fun x y ↦ congrArg Subtype.val <|
    h.is_comm.comm ⟨x, htop ▸ Subgroup.mem_top x⟩ ⟨y, htop ▸ Subgroup.mem_top y⟩⟩⟩

/-- A noncyclic group of order `p ^ 2` has exactly `p + 1` subgroups of order `p`. -/
theorem card_subgroups_prime_of_prime_sq_not_isCyclic {E : Type*} [Group E] [Finite E]
    {p : ℕ} (hp : p.Prime) (hEc : Nat.card E = p ^ 2) (hnc : ¬ IsCyclic E) :
    Nat.card {C : Subgroup E // Nat.card C = p} = p + 1 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩; have _ := Fintype.ofFinite E
  let 𝒮 := Finset.univ.filter fun C : Subgroup E ↦ Nat.card C = p
  have hpow (k : E) : k ^ p = 1 :=
    (not_isCyclic_iff_exponent_eq_prime hp hEc).mp hnc ▸ Monoid.pow_exponent_eq_one k
  have hceq {C} (hC : C ∈ 𝒮) {x : E} (hx : x ∈ C) (hx1 : x ≠ 1) :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx)
      (by rw [Nat.card_zpowers, orderOf_eq_prime (hpow x) hx1, (Finset.mem_filter.mp hC).2])
  have hc := congrArg Finset.card (show Finset.univ.erase (1 : E) =
      𝒮.biUnion fun C ↦ (Finset.univ.filter (· ∈ C)).erase (1 : E) by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_biUnion,
      Finset.mem_filter, true_and, 𝒮]
    exact ⟨fun hx ↦ ⟨Subgroup.zpowers x, by rw [Nat.card_zpowers, orderOf_eq_prime (hpow x) hx],
      hx, Subgroup.mem_zpowers x⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, ← Nat.card_eq_fintype_card,
    hEc, Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne ↦ Finset.disjoint_left.mpr fun q h₁q h₂q ↦ by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at h₁q h₂q
      exact hne ((hceq h₁ h₁q.2 h₁q.1).symm.trans (hceq h₂ h₂q.2 h₁q.1)),
    Finset.sum_congr rfl fun C hC ↦ by rw [Finset.card_erase_of_mem (by simp),
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, (Finset.mem_filter.mp hC).2],
    Finset.sum_const, smul_eq_mul, show p ^ 2 - 1 = (p + 1) * (p - 1) by
      zify [hp.pos, Nat.one_le_pow 2 p hp.pos]; ring] at hc
  rw [Nat.card_congr (⟨fun C ↦ ⟨C.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩⟩,
      fun C ↦ ⟨C.1, (Finset.mem_filter.mp C.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {C : Subgroup E // Nat.card C = p} ≃ 𝒮), Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.mul_right_cancel (Nat.sub_pos_of_lt hp.one_lt) hc.symm]

end Papers.arxiv_2502_14480
