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
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.GroupTheory.Finite.BurnsideTransfer
import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import PaperLib.GroupTheory.LatticeNormalReflection.ClassCountBounds
import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.PGroup.LowExponentDerived
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2502_14480.Basic
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Solvability and Derived Length Bounds for $\mathcal{D}_{\le 3}$

Proves solvability and derived length `≤ 2` for finite groups with `D(G) ≤ 3`, plus reusable
structural lemmas for `D(G) = 4`, under standard Lean axioms together with the registered
`PaperLib` Classification of Finite Simple Groups megatheorem (via
`PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`).

## Main declarations

- `prop_D_le_three_isSolvable`, `prop_D_le_three_derivedLength_le_two`,
  `prop_D_le_three_isSolvable_and_derivedLength_le_two`: solvability and derived length `≤ 2`
  for finite groups with `Group.nonSelfNormalizingClassCount G ≤ 3`.
- `isMulCommutative_commutator_of_natCard_eq_mul_prime`: commutativity of `[G, G]` of order
  `p * q`.
- `isCyclic_of_odd_isPGroup_of_unique_orderOf_eq_prime`,
  `exists_two_not_mem_orbit_index_prime_of_natCard_eq_cube`: structural $p$-group helpers.

## Source correspondence

- `main.tex` (lines 123, 126): Proposition 1, bullet 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped Pointwise

/-! ### 1. Arithmetic, Normalizer, and Orbit Helpers -/

private lemma mem_nsn {G : Type*} [Group G] {H : Subgroup G} (hb : H ≠ ⊥)
    (hn : ¬ H.IsSelfNormalizing) : H ∈ Group.nonSelfNormalizingSubgroups G :=
  Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨hb, hn⟩

private lemma lt_norm_nsn {G : Type*} [Group G] {H N : Subgroup G} (hb : H ≠ ⊥) (hlt : H < N)
    (hn : N ≤ Subgroup.normalizer (H : Set G)) : H ∈ Group.nonSelfNormalizingSubgroups G :=
  mem_nsn hb (Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mpr (hlt.trans_le hn))

private lemma card_ne {G : Type*} [Group G] {A B : Subgroup G} (h : Nat.card A ≠ Nat.card B) :
    A ≠ B := fun e ↦ h (congrArg (fun K : Subgroup G ↦ Nat.card K) e)

private lemma isSolvable_of_card_primeFactors_le_two {H : Type*} [Group H] [Finite H]
    (h : (Nat.card H).primeFactors.card ≤ 2) : Group.IsSolvable H := by
  have hp := Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := H)).ne'
  interval_cases hc : (Nat.card H).primeFactors.card
  · have _ : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp
      (by simpa [Finset.card_eq_zero.mp hc] using hp.le); infer_instance
  · obtain ⟨p, e⟩ := Finset.card_eq_one.mp hc; rw [e, Finset.prod_singleton] at hp
    have hp' := Nat.prime_of_mem_primeFactors (e ▸ Finset.mem_singleton_self p)
    exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp' hp' (b := 0) (by simpa using hp)
  · obtain ⟨p, q, hpq, e⟩ := Finset.card_eq_two.mp hc; rw [e, Finset.prod_pair hpq] at hp
    exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow
      (Nat.prime_of_mem_primeFactors (e ▸ Finset.mem_insert_self p {q}))
      (Nat.prime_of_mem_primeFactors (by rw [e]; simp)) hp

private lemma normalizer_map_subtype_of_normal {G : Type*} [Group G] {N : Subgroup G}
    [hN : N.Normal] {M₀ : Subgroup N} [hM₀ : M₀.Normal] :
    N ≤ Subgroup.normalizer ((M₀.map N.subtype : Subgroup G) : Set G) := fun n hn ↦
  Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨fun ⟨x, hx, h⟩ ↦
    ⟨⟨n, hn⟩ * x * ⟨n, hn⟩⁻¹, hM₀.conj_mem x hx _, by simp [← h, mul_assoc]⟩,
    fun ⟨y, hy, h⟩ ↦ have h' : n⁻¹ * (y : G) * n = g :=
      (by rw [show (y : G) = n * g * n⁻¹ from h]; group)
    have hgN : g ∈ N := by simpa [h'] using hN.conj_mem (y : G) y.2 n⁻¹
    ⟨⟨g, hgN⟩, (Subtype.ext (by simp [← h']) :
      (⟨n, hn⟩⁻¹ : N) * y * (⟨n, hn⟩⁻¹)⁻¹ = ⟨g, hgN⟩) ▸ hM₀.conj_mem y hy _, rfl⟩⟩

private lemma card_mulAut_conj {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Nat.card (MulAut.conj g • H : Subgroup G) = Nat.card H := Nat.card_congr
  (Subgroup.equivMapOfInjective H _ (MulAut.conj g).injective).toEquiv.symm

private lemma not_mem_orbit_of_card_ne {G : Type*} [Group G] {A B : Subgroup G}
    (hne : Nat.card A ≠ Nat.card B) : B ∉ MulAction.orbit (ConjAct G) A := fun h ↦ hne <| by
  rw [← (Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp h).choose_spec, card_mulAut_conj]

private lemma conj_smul_le_normal {G : Type*} [Group G] {N H : Subgroup G} [hN : N.Normal]
    (hH : H ≤ N) (g : G) : MulAut.conj g • H ≤ N := fun _ hx ↦ by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
  simpa [MulAut.smul_def, mul_assoc] using hN.conj_mem _ (hH hx) g

private lemma ncard_orbit_dvd_quot {G : Type*} [Group G] [Finite G] {N M : Subgroup G}
    (hN : N ≤ Subgroup.normalizer (M : Set G)) :
    Nat.card (MulAction.orbit (ConjAct G) M) ∣ Nat.card (G ⧸ N) := by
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
  simp only [← Nat.card_eq_fintype_card] at hos
  rw [Nat.card_congr ConjAct.ofConjAct.toEquiv, ← Nat.card_congr (show
    ↥(Subgroup.normalizer (M : Set G)) ≃ ↥(MulAction.stabilizer (ConjAct G) M) from
      ⟨fun g ↦ ⟨ConjAct.toConjAct g.1, (hiff g.1).mpr g.2⟩,
        fun x ↦ ⟨ConjAct.ofConjAct x.1, (hiff _).mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)] at hos
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hN
  refine ⟨k, (Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N)) <| by
    rw [mul_assoc, mul_comm k, ← hk, hos]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm⟩

/-! ### 2. Solvability for $|\mathcal{D}(G)| \le 3$ -/

private lemma sylow_mem_nsn_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (P : Sylow p G) [IsMulCommutative P] :
    (P : Subgroup G) ∈ Group.nonSelfNormalizingSubgroups G ∧ 1 < Nat.card (P : Subgroup G) ∧
      Nat.card (P : Subgroup G) ∣ p ^ (Nat.card G).factorization p :=
  have _ : Fact p.Prime := ⟨hp⟩; have hbot := P.ne_bot_of_dvd_card hdvd
  ⟨mem_nsn hbot (Subgroup.isSelfNormalizing_iff.not.mpr
    (PaperLib.Group.IsNonabelianSimple.normalizer_ne_self_of_isMulCommutative_sylow hp P hdvd)),
    (Subgroup.one_lt_card_iff_ne_bot _).mpr hbot, P.card_eq_multiplicity.dvd⟩

private lemma exists_one_nsn_of_prime_factor_simple {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] {p : ℕ} (hp_mem : p ∈ (Nat.card G).primeFactors) :
    ∃ H ∈ Group.nonSelfNormalizingSubgroups G,
      1 < Nat.card H ∧ Nat.card H ∣ p ^ (Nat.card G).factorization p := by
  classical
  have hp := Nat.prime_of_mem_primeFactors hp_mem; have _ : Fact p.Prime := ⟨hp⟩
  have hdvd := Nat.dvd_of_mem_primeFactors hp_mem; set a := (Nat.card G).factorization p
  have ha := hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hPc : Nat.card P = p ^ a := P.card_eq_multiplicity
  by_cases ha1 : a = 1
  · have _ := isCyclic_of_prime_card (by simpa [ha1] using hPc)
    exact ⟨P, sylow_mem_nsn_of_isMulCommutative hp hdvd P⟩
  · obtain ⟨S, hSc, hSp, -⟩ := P.isPGroup.exists_finset_nonSelfNormalizing_lt ha hPc
    obtain ⟨H, hHS⟩ := Finset.card_pos.mp (by rw [hSc]; omega : 0 < S.card); have hH := hSp H hHS
    exact ⟨H, mem_nsn hH.1 hH.2.2.2.1, (Subgroup.one_lt_card_iff_ne_bot _).mpr hH.1,
      (Subgroup.card_dvd_of_le hH.2.1.le).trans hPc.dvd⟩

private lemma exists_two_nsn_of_two_simple {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] (h2mem : 2 ∈ (Nat.card G).primeFactors) :
    ∃ H₁ H₂ : Subgroup G, H₁ ∈ Group.nonSelfNormalizingSubgroups G ∧
      H₂ ∈ Group.nonSelfNormalizingSubgroups G ∧ 1 < Nat.card H₁ ∧ 1 < Nat.card H₂ ∧
      Nat.card H₁ ∣ 2 ^ (Nat.card G).factorization 2 ∧
      Nat.card H₂ ∣ 2 ^ (Nat.card G).factorization 2 ∧ Nat.card H₁ ≠ Nat.card H₂ := by
  classical
  have h2d := Nat.dvd_of_mem_primeFactors h2mem; set a := (Nat.card G).factorization 2
  have ha := Nat.prime_two.factorization_pos_of_dvd Nat.card_pos.ne' h2d
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hPc : Nat.card P = 2 ^ a := P.card_eq_multiplicity
  have ha2 : 2 ≤ a := by
    by_contra hlt; have hP2 : Nat.card P = 2 := by rw [hPc, show a = 1 by omega, pow_one]
    obtain ⟨K, _, hKpi, hKc⟩ := (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow
      Nat.prime_two).mp (Group.isPNilpotent_two_of_isCyclic_sylow ⟨P, isCyclic_of_prime_card hP2⟩)
    rcases ((isSimpleGroup_iff G).mp inferInstance).2 K with rfl | rfl
    · have hm := (hKc P).card_mul_card; rw [Subgroup.card_bot, one_mul, hP2] at hm
      exact Group.IsNonabelianSimple.not_isMulCommutative
        (isCyclic_of_prime_card hm.symm).isMulCommutative
    · exact (isPiGroup_iff_prime_dvd_card.mp hKpi) 2 Nat.prime_two (by simpa using h2d) rfl
  obtain ⟨S, hSc, hSp, hSi⟩ := P.isPGroup.exists_finset_nonSelfNormalizing_lt ha hPc
  have hmem {H} (hH : H ∈ S) : H ∈ Group.nonSelfNormalizingSubgroups G ∧ 1 < Nat.card H ∧
      Nat.card H ∣ 2 ^ a := let h := hSp H hH; ⟨mem_nsn h.1 h.2.2.2.1,
    (Subgroup.one_lt_card_iff_ne_bot _).mpr h.1, (Subgroup.card_dvd_of_le h.2.1.le).trans hPc.dvd⟩
  by_cases ha_eq : a = 2
  · have _ := IsPGroup.isMulCommutative_of_card_eq_prime_sq (hPc.trans (by rw [ha_eq]))
    obtain ⟨Hm, Hg, Hd⟩ := sylow_mem_nsn_of_isMulCommutative Nat.prime_two h2d P
    obtain ⟨H₁, hH₁⟩ := Finset.card_pos.mp (by rw [hSc]; omega : 0 < S.card)
    exact ⟨H₁, P, (hmem hH₁).1, Hm, (hmem hH₁).2.1, Hg, (hmem hH₁).2.2, Hd,
      (hSp H₁ hH₁).2.2.2.2.ne⟩
  · obtain ⟨H₁, hH₁, H₂, hH₂, hne⟩ := Finset.one_lt_card.mp (by rw [hSc]; omega : 1 < S.card)
    exact ⟨H₁, H₂, (hmem hH₁).1, (hmem hH₂).1, (hmem hH₁).2.1, (hmem hH₂).2.1,
      (hmem hH₁).2.2, (hmem hH₂).2.2, fun h ↦ hne (hSi hH₁ hH₂ h)⟩

private lemma four_le_nonSelfNormalizingClassCount_of_isNonabelianSimple {G : Type*}
    [Group G] [Finite G] [Group.IsNonabelianSimple G] :
    4 ≤ Group.nonSelfNormalizingClassCount G := by
  classical
  have h3pf : 3 ≤ (Nat.card G).primeFactors.card := by_contra fun hlt ↦
    Group.IsNonabelianSimple.not_isSolvable
      (isSolvable_of_card_primeFactors_le_two (H := G) (by omega))
  have h2mem : 2 ∈ (Nat.card G).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Group.IsNonabelianSimple.two_dvd_natCard G, Nat.card_pos.ne'⟩
  obtain ⟨q₁, hq₁e, q₂, hq₂e, hq₁₂⟩ := Finset.one_lt_card.mp (by
    rw [Finset.card_erase_of_mem h2mem]; omega : 1 < ((Nat.card G).primeFactors.erase 2).card)
  have hq₁m := Finset.mem_of_mem_erase hq₁e; have hq₂m := Finset.mem_of_mem_erase hq₂e
  obtain ⟨H₁, H₂, hH₁m, hH₂m, hH₁g, hH₂g, hH₁d, hH₂d, hH₁₂⟩ := exists_two_nsn_of_two_simple h2mem
  obtain ⟨K₁, hK₁m, hK₁g, hK₁d⟩ := exists_one_nsn_of_prime_factor_simple hq₁m
  obtain ⟨K₂, hK₂m, hK₂g, hK₂d⟩ := exists_one_nsn_of_prime_factor_simple hq₂m
  have hne {p q : ℕ} (hpm : p ∈ (Nat.card G).primeFactors) (hqm : q ∈ (Nat.card G).primeFactors)
      (hpq : p ≠ q) {A B : Subgroup G} (hAg : 1 < Nat.card A)
      (hAd : Nat.card A ∣ p ^ (Nat.card G).factorization p)
      (hBd : Nat.card B ∣ q ^ (Nat.card G).factorization q) : Nat.card A ≠ Nat.card B := by
    intro hEq; obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hAg.ne'
    exact hpq (((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hpm)).mp
      (hr.dvd_of_dvd_pow (hrd.trans hAd))).symm.trans ((Nat.prime_dvd_prime_iff_eq hr
      (Nat.prime_of_mem_primeFactors hqm)).mp (hr.dvd_of_dvd_pow (hrd.trans (hEq ▸ hBd)))))
  have e₁ := (Finset.ne_of_mem_erase hq₁e).symm; have e₂ := (Finset.ne_of_mem_erase hq₂e).symm
  have h13 := hne h2mem hq₁m e₁ hH₁g hH₁d hK₁d; have h14 := hne h2mem hq₂m e₂ hH₁g hH₁d hK₂d
  have h23 := hne h2mem hq₁m e₁ hH₂g hH₂d hK₁d; have h24 := hne h2mem hq₂m e₂ hH₂g hH₂d hK₂d
  have h34 := hne hq₁m hq₂m hq₁₂ hK₁g hK₁d hK₂d
  let S : Finset (Subgroup G) := {H₁, H₂, K₁, K₂}
  refine (Finset.card_eq_four.mpr ⟨H₁, H₂, K₁, K₂, card_ne hH₁₂, card_ne h13, card_ne h14,
      card_ne h23, card_ne h24, card_ne h34, rfl⟩ : S.card = 4) ▸
    Group.card_le_nonSelfNormalizingClassCount_of_injOn_natCard S
      (fun H hH ↦ by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hH
                     rcases hH with rfl | rfl | rfl | rfl <;> assumption)
      fun A hA B hB hEq ↦ by
        simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;> (first
          | rfl | exact absurd hEq (by assumption) | exact absurd hEq.symm (by assumption))

/-- Every finite group with `Group.nonSelfNormalizingClassCount G ≤ 3` is solvable. -/
theorem prop_D_le_three_isSolvable {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G ≤ 3) : Group.IsSolvable G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hcomm : IsMulCommutative G; · infer_instance
    have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦ hcomm inferInstance
    by_cases hsimp : IsSimpleGroup G
    · have _ := Group.isNonabelianSimple_iff.mpr ⟨hsimp, hcomm⟩
      have := four_le_nonSelfNormalizingClassCount_of_isNonabelianSimple (G := G); omega
    obtain ⟨N, _, hNbot, hNtop⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra h; push Not at h
      exact hsimp ((isSimpleGroup_iff G).mpr ⟨hnt, fun N hN ↦ or_iff_not_imp_left.mpr (h N hN)⟩)
    have hadd := lemma_D_quotient_add hNbot hNtop
    have hQ_lt : Nat.card (G ⧸ N) < n := hn ▸ Subgroup.card_eq_card_quotient_mul_card_subgroup N ▸
      lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hNbot)
    refine (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨?_, ih _ hQ_lt (by omega) rfl⟩
    by_cases hpf : (Nat.card N).primeFactors.card ≤ 2
    · exact isSolvable_of_card_primeFactors_le_two hpf
    · have := Subgroup.card_primeFactors_le_nonSelfNormalizingClassCountIn_of_normal hNtop
        (by omega); omega

/-! ### 3. Commutator of Order $pq$ and Derived Length $\le 2$ for $\mathcal{D}_{\le 3}$ -/

/-- If the commutator subgroup `[G, G]` of a finite group `G` has order `p * q` for distinct
primes `p ≠ q`, then `[G, G]` is commutative. -/
theorem isMulCommutative_commutator_of_natCard_eq_mul_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcard : Nat.card (_root_.commutator G) = p * q) :
    IsMulCommutative (_root_.commutator G) := by
  wlog hqlt : q < p generalizing p q
  · exact this hq hp hpq.symm (by rwa [mul_comm]) (lt_of_le_of_ne (not_lt.mp hqlt) hpq)
  let N := _root_.commutator G; have _ : Fact p.Prime := ⟨hp⟩; have _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ : Nonempty (Sylow p N) := inferInstance
  have hPc : Nat.card (P : Subgroup N) = p := by
    rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
      fun h ↦ hqlt.ne' ((Nat.prime_dvd_prime_iff_eq hp hq).mp h), add_zero, pow_one]
  have hPidx : (P : Subgroup N).index = q := Nat.eq_of_mul_eq_mul_right hp.pos
    (by have hm := (P : Subgroup N).index_mul_card; rwa [hPc, hcard, mul_comm p q] at hm)
  have hmin : (Nat.card N).minFac = q := by
    have hm := Nat.minFac_prime (by nlinarith [hp.one_lt, hq.one_lt] : p * q ≠ 1)
    have := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left q p)
    rw [hcard]; exact (hm.dvd_mul.mp (Nat.minFac_dvd _)).elim
      (fun h ↦ absurd ((Nat.prime_dvd_prime_iff_eq hm hp).mp h) (by omega))
      (Nat.prime_dvd_prime_iff_eq hm hq).mp
  have _ : (P : Subgroup N).Characteristic :=
    P.characteristic_of_normal (Subgroup.normal_of_index_eq_minFac_card (hPidx.trans hmin.symm))
  let PG := (P : Subgroup N).map N.subtype
  have hPG : Nat.card PG = p := by rw [Subgroup.card_subtype, hPc]
  have _ := isCyclic_of_prime_card hPG
  have hP_le_Z : (P : Subgroup N) ≤ Subgroup.center N := fun x hx ↦ Subgroup.mem_center_iff.mpr
    fun y ↦ Subtype.ext ((MulAut.ker_conjNormal PG ▸ MonoidHom.mem_ker.mpr
      ((IsCyclic.mulAutMulEquiv PG).injective ((Group.Abelianization.commutator_le_ker
        ((IsCyclic.mulAutMulEquiv PG).toMonoidHom.comp (MulAut.conjNormal (H := PG))) y.2).trans
        (map_one _).symm))) (x : G) (Subgroup.mem_map_of_mem _ hx)).symm
  have _ := isCyclic_of_card_dvd_prime (α := N ⧸ Subgroup.center N) (p := q)
    (by rw [← Subgroup.index_eq_card, ← hPidx]; exact Subgroup.index_dvd_of_le hP_le_Z)
  exact isMulCommutative_of_isCyclic_quotient_center_self N

private lemma natCard_center_of_natCard_eq_cube_noncomm {N : Type*} [Group N] [Finite N]
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p ^ 3) (hnonab : ¬ IsMulCommutative N) :
    Nat.card (Subgroup.center N) = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, _, hc_c⟩ := IsPGroup.card_center_eq_prime_pow hN (by decide)
  have hc_le : c ≤ 3 :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hc_c ▸ hN ▸ Subgroup.card_subgroup_dvd_card _)
  rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
  · simpa using hc_c
  · have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center N)
    have _ := isCyclic_of_prime_card (α := N ⧸ Subgroup.center N) (p := p) <|
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by rw [← hc_c, ← hm, hN, hc_c]; ring)
    exact absurd (isMulCommutative_of_isCyclic_quotient_center_self N) hnonab
  · exact absurd (Subgroup.center_eq_top_iff.mp
      (Subgroup.eq_top_of_card_eq _ (hc_c.trans hN.symm))) hnonab

private lemma quaternion_two_order_four :
    ∃ K : Fin 3 → Subgroup (QuaternionGroup 2), (∀ i, Nat.card (K i) = 4) ∧
      Function.Injective K ∧
      ∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 4 → ∃ i, H = K i := by
  let K : Fin 3 → Subgroup (QuaternionGroup 2) :=
    ![Subgroup.zpowers (.a 1), Subgroup.zpowers (.xa 0), Subgroup.zpowers (.xa 1)]
  have hord (y : QuaternionGroup 2) (hy2 : y ^ 2 ≠ 1) : orderOf y = 4 := by
    obtain ⟨k, hk, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (show y ^ 2 ^ 2 = 1 by revert y; decide))
    by_cases hk2 : k = 2; · subst hk2; exact ho
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mp
        (ho ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : k ≤ 1))) hy2
  have hncomm {x y : QuaternionGroup 2} (h : x * y ≠ y * x) :
      Subgroup.zpowers x ≠ Subgroup.zpowers y := fun e ↦ h <| by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (e ▸ Subgroup.mem_zpowers x)
    exact hk ▸ ((Commute.refl y).zpow_left k).eq
  refine ⟨K, fun i ↦ by fin_cases i <;> dsimp [K] <;> rw [Nat.card_zpowers, hord _ (by decide)],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp [K] at hij <;>
      (first | rfl | exact absurd hij (hncomm (by decide))), fun H hH ↦ ?_⟩
  obtain ⟨x, hxH, hx2⟩ : ∃ x ∈ H, x ^ 2 ≠ 1 := by_contra fun h ↦ by
    push Not at h; have hle := Nat.card_le_card_of_injective (fun x : H ↦ (⟨x.1, h x.1 x.2⟩ :
      {g : QuaternionGroup 2 // g ^ 2 = 1})) fun _ _ e ↦ Subtype.ext (Subtype.mk.inj e)
    rw [hH, QuaternionGroup.natCard_sq_eq_one (n := 2) (by decide)] at hle; omega
  have hHeq := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH)
    (by rw [Nat.card_zpowers, hord x hx2, hH])
  rcases (by decide : ∀ y : QuaternionGroup 2, y ^ 2 ≠ 1 → y = .a 1 ∨ y = (.a 1)⁻¹ ∨
    y = .xa 0 ∨ y = (.xa 0)⁻¹ ∨ y = .xa 1 ∨ y = (.xa 1)⁻¹) x hx2 with
    rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [Subgroup.zpowers_inv] at hHeq) <;>
    (first | exact ⟨0, hHeq.symm⟩ | exact ⟨1, hHeq.symm⟩ | exact ⟨2, hHeq.symm⟩)

private lemma normal_of_card_eq_two_le_center {G : Type*} [Group G] {Z : Subgroup G}
    [Z.Normal] (hcard : Nat.card Z = 2) : Z ≤ Subgroup.center G := fun z hz ↦
  Subgroup.mem_center_iff.mpr fun g ↦ by
    have _ : Finite Z := Nat.finite_of_card_ne_zero (by omega)
    have _ : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩; have _ := isCyclic_of_prime_card hcard
    have _ : Subsingleton (MulAut Z) := Finite.card_le_one_iff_subsingleton.mp
      (by rw [IsCyclic.card_mulAut, hcard]; decide)
    exact mul_inv_eq_iff_eq_mul.mp (congrArg (fun φ : MulAut Z ↦ (φ ⟨z, hz⟩).1)
      (Subsingleton.elim (MulAut.conjNormal g) 1))

private lemma four_classes_contradiction {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G ≤ 3) {Z A B C : Subgroup G}
    (hZnorm : Z.Normal) (hZ : Z ∈ Group.nonSelfNormalizingSubgroups G)
    (hA : A ∈ Group.nonSelfNormalizingSubgroups G) (hB : B ∈ Group.nonSelfNormalizingSubgroups G)
    (hC : C ∈ Group.nonSelfNormalizingSubgroups G) (hZA : Z ≠ A)
    (hAB : B ∉ MulAction.orbit (ConjAct G) A) (hAC : Nat.card A < Nat.card C)
    (hBC : Nat.card B < Nat.card C) (hZAB : Nat.card Z < Nat.card B) : False := by
  classical
  let S : Finset (Subgroup G) := {Z, A, B, C}
  have hSc : S.card = 4 := Finset.card_eq_four.mpr ⟨Z, A, B, C, hZA, card_ne hZAB.ne,
    card_ne (lt_trans hZAB hBC).ne, fun h ↦ hAB (h ▸ MulAction.mem_orbit_self A),
    card_ne hAC.ne, card_ne hBC.ne, rfl⟩
  have horbZ {K : Subgroup G} (hK : K ∈ MulAction.orbit (ConjAct G) Z) : K = Z := by
    obtain ⟨g, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp hK; ext y
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply]
    exact ⟨fun h ↦ by simpa [mul_assoc] using hZnorm.conj_mem _ h g,
      fun h ↦ hZnorm.conj_mem _ h g⁻¹⟩
  linarith [hD, hSc, Group.card_le_nonSelfNormalizingClassCount_of_pairwise_not_mem_orbit S
    (fun H hH ↦ by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hH
                   rcases hH with rfl | rfl | rfl | rfl <;> assumption)
    fun X hX Y hY hXY horb ↦ by
      obtain ⟨g, hg⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp horb
      have hceq : Nat.card X = Nat.card Y := by rw [← hg, card_mulAut_conj g X]
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;> (first
        | exact hXY rfl | exact hXY (horbZ horb).symm | exact hAB horb | omega
        | exact hXY (horbZ (MulAction.orbit_eq_iff.mp (MulAction.orbit_eq_iff.mpr horb).symm))
        | exact hAB (MulAction.orbit_eq_iff.mp (MulAction.orbit_eq_iff.mpr horb).symm))]

private lemma not_isQuaternion_two_of_D_le_three {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G ≤ 3) {N : Subgroup G} [N.Normal]
    (h8 : Nat.card N = 8) {ZG : Subgroup G} (hZG_norm : ZG.Normal) (hZG_c : Nat.card ZG = 2)
    (hZmem : ZG ∈ Group.nonSelfNormalizingSubgroups G)
    (hNmem : N ∈ Group.nonSelfNormalizingSubgroups G) (e : QuaternionGroup 2 ≃* N) : False := by
  classical
  let f := N.subtype.comp e.toMonoidHom; have hf_inj := N.subtype_injective.comp e.injective
  obtain ⟨K, hKc, hKinj, hKclass⟩ := quaternion_two_order_four
  let M (i : Fin 3) := (K i).map f; have hMle i : M i ≤ N := fun _ ⟨a, _, h⟩ ↦ h ▸ (e a).2
  have hMc i : Nat.card (M i) = 4 := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ f hf_inj).toEquiv, hKc i]
  have hM_prop i : M i ∈ Group.nonSelfNormalizingSubgroups G ∧
      N ≤ Subgroup.normalizer (M i : Set G) := by
    have _ : ((M i).subgroupOf N).Normal := Subgroup.normal_of_index_eq_two <| by
      have hm := ((M i).subgroupOf N).index_mul_card
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hMle i)).toEquiv, hMc i, h8] at hm; omega
    have hNn := Subgroup.map_subgroupOf_eq_of_le (hMle i) ▸
      normalizer_map_subtype_of_normal (M₀ := (M i).subgroupOf N)
    exact ⟨lt_norm_nsn ((Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [hMc i]; decide))
      (lt_of_le_of_ne (hMle i) (card_ne (by rw [hMc i, h8]; decide))) hNn, hNn⟩
  have hM_orb i : M i ∈ MulAction.orbit (ConjAct G) (M 0) := by
    by_cases hi0 : i = 0; · exact hi0 ▸ MulAction.mem_orbit_self _
    by_contra hnot; exact four_classes_contradiction hD hZG_norm hZmem (hM_prop 0).1
      (hM_prop i).1 hNmem (card_ne (by rw [hZG_c, hMc 0]; decide)) hnot
      (by rw [hMc 0, h8]; decide) (by rw [hMc i, h8]; decide) (by rw [hZG_c, hMc i]; decide)
  have horb_eq : MulAction.orbit (ConjAct G) (M 0) = Set.range M := Set.ext fun X ↦ ⟨fun hX ↦ by
    obtain ⟨g, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp hX
    have hK'm : ((MulAut.conj g • M 0).comap f).map f = MulAut.conj g • M 0 :=
      Subgroup.map_comap_eq_self fun x hx ↦ ⟨e.symm ⟨x, conj_smul_le_normal (hMle 0) g hx⟩,
        congrArg Subtype.val (e.apply_symm_apply _)⟩
    obtain ⟨i, hi⟩ := hKclass ((MulAut.conj g • M 0).comap f) (by rw [Nat.card_congr
      (Subgroup.equivMapOfInjective _ f hf_inj).toEquiv, hK'm, card_mulAut_conj, hMc 0])
    exact ⟨i, by rw [← hK'm, hi]⟩, fun ⟨i, hi⟩ ↦ hi ▸ hM_orb i⟩
  have horb_c : Nat.card (MulAction.orbit (ConjAct G) (M 0)) = 3 := by
    rw [horb_eq, ← Nat.card_congr (Equiv.ofInjective M fun i j h ↦
      hKinj (Subgroup.map_injective hf_inj h))]; simp
  have h3_dvd : 3 ∣ Nat.card G := (horb_c ▸ ncard_orbit_dvd_quot (hM_prop 0).2).trans
    ⟨Nat.card N, Subgroup.card_eq_card_quotient_mul_card_subgroup N⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 h3_dvd
  let Q := Subgroup.zpowers q; have hQ_c : Nat.card Q = 3 := by rw [Nat.card_zpowers, hq_ord]
  exact four_classes_contradiction hD hZG_norm hZmem (hM_prop 0).1
    (mem_nsn ((Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [hQ_c]; decide)) fun hsn ↦ by
      have hd := Subgroup.card_dvd_of_le (hsn.normalizer_eq ▸ (le_trans (fun z hz _ _ ↦
        Subgroup.mem_center_iff.mp (normal_of_card_eq_two_le_center hZG_c hz) _)
        (Subgroup.centralizer_le_normalizer _) : ZG ≤ Subgroup.normalizer (Q : Set G)))
      rw [hZG_c, hQ_c] at hd; omega) hNmem (card_ne (by rw [hZG_c, hMc 0]; decide))
    (not_mem_orbit_of_card_ne (by rw [hMc 0, hQ_c]; decide)) (by rw [hMc 0, h8]; decide)
    (by rw [hQ_c, h8]; decide) (by rw [hZG_c, hQ_c]; decide)

private lemma isMulCommutative_commutator_of_D_le_three_prime_pow {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G ≤ 3) {p : ℕ} (hp : p.Prime)
    (hNbot : _root_.commutator G ≠ ⊥) (hNtop : _root_.commutator G ≠ ⊤)
    (hN_cube : Nat.card (_root_.commutator G) = p ^ 3) :
    IsMulCommutative (_root_.commutator G) := by
  classical
  let N := _root_.commutator G; change Nat.card N = p ^ 3 at hN_cube
  by_contra hnonab; have _ : Fact p.Prime := ⟨hp⟩
  let ZG := (Subgroup.center N).map N.subtype
  have hZG_c : Nat.card ZG = p := by
    rw [Subgroup.card_subtype, natCard_center_of_natCard_eq_cube_noncomm hp hN_cube hnonab]
  have hZmem := mem_nsn ((Subgroup.one_lt_card_iff_ne_bot ZG).mp (hZG_c ▸ hp.one_lt))
    (Subgroup.normal_not_isSelfNormalizing_of_ne_top
      ((Subgroup.map_subtype_le _).trans_lt (lt_top_iff_ne_top.mpr hNtop)).ne)
  have hNmem := mem_nsn hNbot (Subgroup.normal_not_isSelfNormalizing_of_ne_top hNtop)
  have hsub : (∃ x : N, x ∉ Subgroup.center N ∧ orderOf x = p) → False := fun ⟨x, hxn, hxo⟩ ↦ by
    let XG := (Subgroup.zpowers x).map N.subtype
    have hXG_c : Nat.card XG = p := by rw [Subgroup.card_subtype, Nat.card_zpowers, hxo]
    have hXG_ne : XG ≠ ZG := fun heq ↦ hxn <| by
      have hm : N.subtype x ∈ ZG := heq ▸ (Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers x) :
        N.subtype x ∈ XG)
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hm; obtain rfl := N.subtype_injective hyx; exact hy
    have hXG_nsn : ¬ XG.IsSelfNormalizing := fun hsn ↦ hXG_ne (Subgroup.eq_of_le_of_card_ge
      (hsn.normalizer_eq ▸ (show ZG ≤ Subgroup.centralizer (XG : Set G) from fun _ ⟨z, hz, hzx⟩
        _ ⟨k, _, hkx⟩ ↦ hzx ▸ hkx ▸ congrArg N.subtype (Subgroup.mem_center_iff.mp hz k)).trans
        (Subgroup.centralizer_le_normalizer _)) (by rw [hZG_c, hXG_c])).symm
    obtain ⟨M₀, _, _, _, hM₀c⟩ := (IsPGroup.of_card hN_cube).exists_normal_between_card_eq_pow
      (M := ⊥) (N := ⊤) bot_le (by simp) (by simpa using hN_cube) (a := 0) (b := 3) (k := 2)
      (by decide) (by decide)
    let M := M₀.map N.subtype; have hM_c : Nat.card M = p ^ 2 := by rw [Subgroup.card_subtype, hM₀c]
    have hMN_lt : M < N := lt_of_le_of_ne (Subgroup.map_subtype_le M₀)
      (card_ne (by rw [hM_c, hN_cube]; exact (Nat.pow_lt_pow_right hp.one_lt (by decide)).ne))
    exact four_classes_contradiction hD inferInstance hZmem
      (mem_nsn ((Subgroup.one_lt_card_iff_ne_bot _).mp (hXG_c ▸ hp.one_lt)) hXG_nsn)
      (lt_norm_nsn (card_ne (by rw [hM_c, Subgroup.card_bot]; exact (one_lt_pow₀ hp.one_lt
        (by decide)).ne')) hMN_lt normalizer_map_subtype_of_normal) hNmem hXG_ne.symm
      (not_mem_orbit_of_card_ne (by rw [hXG_c, hM_c]; exact (lt_self_pow₀ hp.one_lt
        (by decide)).ne)) (by rw [hXG_c, hN_cube]; exact lt_self_pow₀ hp.one_lt (by decide))
      (by rw [hM_c, hN_cube]; exact Nat.pow_lt_pow_right hp.one_lt (by decide))
      (by rw [hZG_c, hM_c]; exact lt_self_pow₀ hp.one_lt (by decide))
  by_cases hp2 : p = 2
  · subst hp2; have h8 : Nat.card N = 8 := by rw [hN_cube]; decide
    exact (IsPGroup.exists_noncentral_orderOf_eq_two_or_quaternion_of_natCard_eq_eight
      h8 hnonab).elim hsub fun ⟨e⟩ ↦
      not_isQuaternion_two_of_D_le_three hD h8 inferInstance hZG_c hZmem hNmem e
  · exact hsub
      (IsPGroup.exists_noncentral_orderOf_eq_prime_of_natCard_eq_cube hp hp2 hN_cube hnonab)

private lemma isMulCommutative_commutator_of_D_le_three {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G ≤ 3) :
    IsMulCommutative (_root_.commutator G) := by
  classical
  have _ := prop_D_le_three_isSolvable hD; let N := _root_.commutator G
  by_cases hNbot : N = ⊥
  · have _ : Subsingleton N := ⟨fun a b ↦ Subtype.ext
      ((Subgroup.mem_bot.mp (hNbot ▸ a.2)).trans (Subgroup.mem_bot.mp (hNbot ▸ b.2)).symm)⟩
    infer_instance
  · have hnt : Nontrivial G :=
      not_subsingleton_iff_nontrivial.mp fun _ ↦ hNbot (Subgroup.eq_bot_of_subsingleton N)
    have hNtop : N ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
    by_cases hmulti : 2 ≤ (Nat.card N).primeFactors.card
    · have hsum : ∑ p ∈ (Nat.card N).primeFactors, (Nat.card N).factorization p ≤ 2 := by
        have h1 := (Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCountIn_of_normal hNtop
          hmulti).trans (by have := lemma_D_quotient_add hNbot hNtop; omega :
          Group.nonSelfNormalizingClassCountIn N ≤ 2)
        rwa [Finset.sum_congr rfl fun r hr ↦ by rw [Nat.padicValNat_def,
          ← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hr)]] at h1
      have hone p (hp : p ∈ (Nat.card N).primeFactors) : 1 ≤ (Nat.card N).factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd Nat.card_pos.ne'
          (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp
        (le_antisymm (by simpa using (Finset.sum_le_sum hone).trans hsum) hmulti)
      have ⟨hpm, hqm⟩ := he ▸ (by simp : p ∈ ({p, q} : Finset ℕ) ∧ q ∈ {p, q})
      have _ := hone p hpm; have _ := hone q hqm; rw [he, Finset.sum_pair hpq] at hsum
      exact isMulCommutative_commutator_of_natCard_eq_mul_prime
        (Nat.prime_of_mem_primeFactors hpm) (Nat.prime_of_mem_primeFactors hqm) hpq <| by
          simpa [he, Finset.prod_pair hpq, show (Nat.card N).factorization p = 1 by omega,
            show (Nat.card N).factorization q = 1 by omega] using
            Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := N)).ne'
    · have _ := (Nat.nonempty_primeFactors.mpr
        ((Subgroup.one_lt_card_iff_ne_bot N).mpr hNbot)).card_pos
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp (by omega : (Nat.card N).primeFactors.card = 1)
      have hp := Nat.prime_of_mem_primeFactors (hp_eq ▸ Finset.mem_singleton_self p)
      have hsum := Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCount_of_normal hNbot hNtop
      rw [hp_eq, Finset.sum_singleton, Nat.padicValNat_def, ← Nat.factorization_def _ hp] at hsum
      have hN_eq : Nat.card N = p ^ (Nat.card N).factorization p := by
        simpa [hp_eq] using Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := N)).ne'
      by_cases ha2 : (Nat.card N).factorization p ≤ 2
      · exact Group.derivedLength_le_one_iff_isMulCommutative.mp
          (IsPGroup.derivedLength_le_one_of_natCard_dvd_sq hp (hN_eq ▸ pow_dvd_pow p ha2))
      · exact isMulCommutative_commutator_of_D_le_three_prime_pow hD hp hNbot hNtop
          (by rw [hN_eq, show (Nat.card N).factorization p = 3 by omega])

/-- A finite group with `Group.nonSelfNormalizingClassCount G ≤ 3` has derived length `≤ 2`. -/
theorem prop_D_le_three_derivedLength_le_two {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G ≤ 3) : Group.derivedLength G ≤ 2 :=
  have _ := prop_D_le_three_isSolvable hD
  Group.derivedLength_le_two_iff_isMetabelian.mpr
    (Group.isMetabelian_iff_isMulCommutative_commutator.mpr
      (isMulCommutative_commutator_of_D_le_three hD))

/-- Solvability and derived length `≤ 2` for `Group.nonSelfNormalizingClassCount G ≤ 3`. -/
theorem prop_D_le_three_isSolvable_and_derivedLength_le_two {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G ≤ 3) :
    Group.IsSolvable G ∧ Group.derivedLength G ≤ 2 :=
  ⟨prop_D_le_three_isSolvable hD, prop_D_le_three_derivedLength_le_two hD⟩

/-! ### 4. Reusable Structural Lemmas for $\mathcal{D}_4$ -/

/-- A finite $p$-group `P` ($p$ an odd prime) having a unique subgroup of order $p$ is cyclic. -/
theorem isCyclic_of_odd_isPGroup_of_unique_orderOf_eq_prime {P : Type*} [Group P] [Finite P]
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hP : IsPGroup p P)
    (huniq : ∀ x y : P, orderOf x = p → orderOf y = p →
      Subgroup.zpowers x = Subgroup.zpowers y) : IsCyclic P := by
  rcases subsingleton_or_nontrivial P with _ | hnt; · infer_instance
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, _, hx₀⟩ := hP.exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
  have hun : ∃! H : Subgroup P, Nat.card H = p := ⟨Subgroup.zpowers x₀,
    by dsimp only; rw [Nat.card_zpowers, hx₀], fun H hH ↦ by
      have _ := (Subgroup.nontrivial_iff_ne_bot H).mpr
        ((Subgroup.one_lt_card_iff_ne_bot H).mp (hH ▸ hp.one_lt))
      obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (1 : H)
      have hord : orderOf x = p := orderOf_eq_prime (by
        have h := (Subgroup.orderOf_coe (⟨x, hx⟩ : H)).symm ▸ orderOf_dvd_natCard (⟨x, hx⟩ : H)
        rw [hH] at h; exact orderOf_dvd_iff_pow_eq_one.mp h) fun h1 ↦ hne (Subtype.ext h1)
      exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx)
        (by rw [Nat.card_zpowers, hord, hH])).symm.trans (huniq x x₀ hord hx₀)⟩
  exact ((IsPGroup.existsUnique_subgroup_card_eq_prime_iff hP).mp hun).resolve_right
    fun ⟨hp2, _⟩ ↦ (Nat.not_odd_iff_even.mpr (hp2 ▸ even_two)) hodd

private lemma natCard_comap_mk' {N : Type*} [Group N] [Finite N] (Z : Subgroup N) [Z.Normal]
    (C : Subgroup (N ⧸ Z)) :
    Nat.card (C.comap (QuotientGroup.mk' Z)) = Nat.card C * Nat.card Z := by
  have h1 := (C.comap (QuotientGroup.mk' Z)).card_mul_index
  rw [Subgroup.index_comap_of_surjective C (QuotientGroup.mk'_surjective Z)] at h1
  have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  rw [← C.card_mul_index, ← h1] at hm; exact Nat.eq_of_mul_eq_mul_right C.index_pos (by nlinarith)

/-- A nonabelian normal subgroup `N` of order `p ^ 3` ($p$ odd) and prime index in `G` contains
two non-self-normalizing subgroups of order `p ^ 2` in distinct `G`-conjugacy classes. -/
theorem exists_two_not_mem_orbit_index_prime_of_natCard_eq_cube
    {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal] {p r : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (hr : r.Prime) (hN : Nat.card N = p ^ 3)
    (hnonab : ¬ IsMulCommutative N) (hQ : Nat.card (G ⧸ N) = r) :
    ∃ M₁ M₂ : Subgroup G, M₁ ≤ N ∧ M₂ ≤ N ∧ Nat.card M₁ = p ^ 2 ∧
      Nat.card M₂ = p ^ 2 ∧ ¬ M₁.IsSelfNormalizing ∧ ¬ M₂.IsSelfNormalizing ∧
      M₂ ∉ MulAction.orbit (ConjAct G) M₁ := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hZ_c := natCard_center_of_natCard_eq_cube_noncomm hp hN hnonab
  let Q := N ⧸ Subgroup.center N; let π := QuotientGroup.mk' (Subgroup.center N)
  have hQ_c : Nat.card Q = p ^ 2 := Nat.eq_of_mul_eq_mul_right hp.pos <| by
    simpa [hN, hZ_c, show p ^ 3 = p ^ 2 * p by ring] using
      (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center N)).symm
  have hQ_comm : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ_c
  have hQ_pow (q : Q) : q ^ p = 1 := by
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (hQ_c ▸ orderOf_dvd_natCard q)
    have hm2 : m ≠ 2 := fun h ↦ hnonab <| by
      have _ := isCyclic_of_orderOf_eq_card q (by rw [hm, h, hQ_c])
      exact isMulCommutative_of_isCyclic_quotient_center_self N
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hm]; simpa using pow_dvd_pow p (by omega : m ≤ 1))
  have _ := Fintype.ofFinite Q
  let 𝒮 : Finset (Subgroup Q) := Finset.univ.filter fun C : Subgroup Q ↦ Nat.card C = p
  have h𝒮_c : 𝒮.card = p + 1 := by
    have hceq {C} (hC : C ∈ 𝒮) {q : Q} (hq : q ∈ C) (hq1 : q ≠ 1) :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hq)
        (by rw [Nat.card_zpowers, orderOf_eq_prime (hQ_pow q) hq1, (Finset.mem_filter.mp hC).2])
    have hc := congrArg Finset.card (show Finset.univ.erase (1 : Q) =
        𝒮.biUnion fun C ↦ (Finset.univ.filter (· ∈ C)).erase (1 : Q) by
      ext q; simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_biUnion,
        Finset.mem_filter, true_and, 𝒮]
      exact ⟨fun hq ↦ ⟨Subgroup.zpowers q, by rw [Nat.card_zpowers,
        orderOf_eq_prime (hQ_pow q) hq], hq, Subgroup.mem_zpowers q⟩, fun ⟨_, _, hq, _⟩ ↦ hq⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, ← Nat.card_eq_fintype_card,
      hQ_c, Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne ↦ Finset.disjoint_left.mpr fun q h₁q h₂q ↦ by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at h₁q h₂q
        exact hne ((hceq h₁ h₁q.2 h₁q.1).symm.trans (hceq h₂ h₂q.2 h₁q.1)),
      Finset.sum_congr rfl fun C hC ↦ by rw [Finset.card_erase_of_mem (by simp),
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, (Finset.mem_filter.mp hC).2],
      Finset.sum_const, smul_eq_mul, show p ^ 2 - 1 = (p + 1) * (p - 1) by
        zify [hp.pos, Nat.one_le_pow 2 p hp.pos]; ring] at hc
    exact Nat.mul_right_cancel (Nat.sub_pos_of_lt hp.one_lt) hc.symm
  let f : Subgroup Q → Subgroup G := fun C ↦ (C.comap π).map N.subtype
  have hf_inj : Function.Injective f := (Subgroup.map_injective N.subtype_injective).comp
    (Subgroup.comap_injective (QuotientGroup.mk'_surjective (Subgroup.center N)))
  let 𝒯 := 𝒮.image f; let ZG := (Subgroup.center N).map N.subtype
  have h𝒯_prop M (hM : M ∈ 𝒯) : M ≤ N ∧ ZG ≤ M ∧ Nat.card M = p ^ 2 ∧
      N ≤ Subgroup.normalizer (M : Set G) ∧ ¬ M.IsSelfNormalizing := by
    rcases Finset.mem_image.mp hM with ⟨C, hC, rfl⟩
    have _ : C.Normal := ⟨fun q hq y ↦ by simpa [hQ_comm.is_comm.comm y q] using hq⟩
    have _ := Subgroup.Normal.comap (f := π) ‹_›
    have hMc : Nat.card (f C) = p ^ 2 := by
      rw [Subgroup.card_subtype, natCard_comap_mk', (Finset.mem_filter.mp hC).2, hZ_c, sq]
    exact ⟨Subgroup.map_subtype_le _, Subgroup.map_mono fun x hx ↦ by
      change (x : Q) ∈ C; rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact C.one_mem, hMc,
      normalizer_map_subtype_of_normal, Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mpr
        ((lt_of_le_of_ne (Subgroup.map_subtype_le _) (card_ne <| by
          rw [hMc, hN]; exact (Nat.pow_lt_pow_right hp.one_lt (by decide : 2 < 3)).ne)).trans_le
          normalizer_map_subtype_of_normal)⟩
  obtain ⟨M₁, hM₁⟩ := Finset.card_pos.mp
    (by rw [Finset.card_image_of_injective 𝒮 hf_inj, h𝒮_c]; omega)
  obtain ⟨hM₁_le, hZG_M₁, hM₁_c, hM₁_norm, hM₁_nsn⟩ := h𝒯_prop M₁ hM₁
  by_contra hcon; push Not at hcon
  have horb_eq : MulAction.orbit (ConjAct G) M₁ = (𝒯 : Set (Subgroup G)) := Set.ext fun M' ↦
    ⟨fun hM' ↦ by
      obtain ⟨g, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp hM'
      have hM'le := conj_smul_le_normal hM₁_le g
      have hker : π.ker ≤ (MulAut.conj g • M₁).subgroupOf N := fun x hx ↦
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr <| hZG_M₁ <| by
          simpa [MulAut.smul_def] using (inferInstance : ZG.Normal).conj_mem _
            (Subgroup.mem_map_of_mem _ ((QuotientGroup.ker_mk' _).le hx)) g⁻¹
      let C' := ((MulAut.conj g • M₁).subgroupOf N).map π
      have hC'_c : Nat.card C' = p := Nat.eq_of_mul_eq_mul_right (hZ_c ▸ hp.pos) <|
        (natCard_comap_mk' (Subgroup.center N) C').symm.trans <| by
          rw [Subgroup.comap_map_eq_self hker, Nat.card_congr
            (Subgroup.subgroupOfEquivOfLe hM'le).toEquiv, card_mulAut_conj, hM₁_c, hZ_c, sq]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨C', Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hC'_c⟩, (congrArg (Subgroup.map N.subtype)
          (Subgroup.comap_map_eq_self hker)).trans (Subgroup.map_subgroupOf_eq_of_le hM'le)⟩),
    fun hM' ↦ have hp' := h𝒯_prop M' (Finset.mem_coe.mp hM')
      hcon M₁ M' hM₁_le hp'.1 hM₁_c hp'.2.2.1 hM₁_nsn hp'.2.2.2.2⟩
  have horb_c : Nat.card (MulAction.orbit (ConjAct G) M₁) = p + 1 := by
    rw [horb_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_image_of_injective 𝒮 hf_inj, h𝒮_c]
  have := hp.two_le; obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
  have := ((hr.dvd_iff_eq (by omega)).mp (horb_c ▸ hQ ▸ ncard_orbit_dvd_quot hM₁_norm)).symm
  have _ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp ⟨t + 1, by omega⟩; omega

end Papers.arxiv_2502_14480
