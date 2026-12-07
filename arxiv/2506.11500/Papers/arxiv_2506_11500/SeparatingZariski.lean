module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Bardyla, L. Elliott, J. D. Mitchell, Y.
   Péresse, "A note on intrinsic topologies of groups", arXiv:2506.11500v2,
   https://arxiv.org/abs/2506.11500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.IntrinsicTopology.Shelah
public import PaperLib.Topology.Algebra.IntrinsicTopology.Zariski
public import Papers.arxiv_2506_11500.MarkovTopologies
public import Mathlib.Data.DFinsupp.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Group

/-!
# Separating Zariski Topologies on Groups (Section 2)

This module formalizes Section 2 of S. Bardyla, L. Elliott, J. D. Mitchell, and Y. Péresse,
*A note on intrinsic topologies of groups* (`arXiv:2506.11500v2`), proving:

1. **Theorem 1.6 (`exists_countable_commGroup_strict_zariski_chain`)**: Construction of a countable
   commutative group $G = \bigoplus_{k \in \mathbb{N}} G_k$, where $G_k = F / N_k$ is the quotient
   of the free commutative group $F = \bigoplus_{n \in \mathbb{N}} \mathbb{Z} x_n$ by
   $N_k = \langle x_{2n}^k : n \in \mathbb{N} \rangle$, such that
   $\mathfrak{Z}_n(G) \subsetneq \mathfrak{Z}_m(G)$ for all $0 \le n < m$, and hence
   $\mathfrak{Z}(G) = \mathfrak{Z}^{\pm}(G) \neq \mathfrak{Z}_n^{\pm}(G) = \mathfrak{Z}_n(G)$ for
   all $n \in \mathbb{N}$ (answering Question 2.4 of Dikranjan and Toller).
2. **Remark 2.2 (`componentGroupMulEquiv`)**: Explicit isomorphism
   $G_k \simeq \bigoplus_{n \in \mathbb{N}} (\mathbb{Z} \times \mathbb{Z}/k\mathbb{Z})$.
3. **Theorem 1.19 (`exists_shelah_group_discrete_frechetMarkov_non_discrete_zariski`)**: Using
   Poór and Rinot's ZFC Shelah-group theorem (`Group.exists_poor_rinot_shelah_group`), there
   exists a group $G$ of cardinality $\aleph_1$ whose semigroup Fréchet–Markov topology
   $\mathcal{FM}(G)$ is discrete while its group Zariski topology $\mathfrak{Z}^{\pm}(G)$ is
   non-discrete (settling Question 2.7 of Elliott et al.).

## Main declarations

* `Papers.arxiv_2506_11500.SeparatingAbelianGroup`: the countable commutative group
  $G = \bigoplus_{k \in \mathbb{N}} G_k$ of Theorem 1.6.
* `Papers.arxiv_2506_11500.boundedSemigroupZariskiTopology_separatingAbelianGroup_ne`: strict
  separation $\mathfrak{Z}_n(G) \neq \mathfrak{Z}_m(G)$ for all $n < m$.
* `Papers.arxiv_2506_11500.exists_countable_commGroup_strict_zariski_chain`: Theorem 1.6.
* `Papers.arxiv_2506_11500.componentGroupMulEquiv`: Remark 2.2.
* `Papers.arxiv_2506_11500.exists_shelah_group_discrete_frechetMarkov_non_discrete_zariski`:
  Theorem 1.19.

## Source correspondence

* `Group_paper__Serhii_version___1_.tex`:
  Section 2 (Theorem 1.6 at lines 205–209 and 340–368, Remark 2.2 at lines 372–375, and
  Theorem 1.19 at lines 312–314 and 382–395).

## Formalization notes

None.
-/

public section

open Cardinal Set Topology

namespace Papers.arxiv_2506_11500

/-! ### Theorem 1.6 and Remark 2.2: Countable commutative group with strict Zariski chain -/

section SeparatingAbelian

/-- The free commutative group $F = \bigoplus_{r \in \mathbb{N}} \mathbb{Z} x_r$ written
multiplicatively. -/
abbrev FreeCountableAbGroup : Type :=
  Multiplicative (ℕ →₀ ℤ)

/-- The $r$-th free generator $x_r$ of `FreeCountableAbGroup`. -/
@[expose] noncomputable def freeGen (r : ℕ) : FreeCountableAbGroup :=
  Multiplicative.ofAdd (Finsupp.single r 1)

/-- Predicate characterizing elements of $N_k = \langle x_{2n}^k : n \in \mathbb{N} \rangle$:
even coordinates are divisible by `k` and odd coordinates vanish. -/
@[expose] def IsRelator (k : ℕ) (h : FreeCountableAbGroup) : Prop :=
  ∀ r : ℕ, (Even r → (k : ℤ) ∣ Multiplicative.toAdd h r) ∧ (Odd r → Multiplicative.toAdd h r = 0)

/-- The subgroup $N_k = \langle x_{2n}^k : n \in \mathbb{N} \rangle \le F$. -/
@[expose] noncomputable def relSubgroup (k : ℕ) : Subgroup FreeCountableAbGroup :=
  Subgroup.closure {x : FreeCountableAbGroup | ∃ n : ℕ, x = (freeGen (2 * n)) ^ k}

private lemma toAdd_freeGen_zpow (r : ℕ) (m : ℤ) (s : ℕ) :
    Multiplicative.toAdd ((freeGen r) ^ m) s = if r = s then m else 0 := by
  simp [freeGen, toAdd_zpow, Finsupp.single_apply]

private lemma toAdd_freeGen_pow (r k s : ℕ) :
    Multiplicative.toAdd ((freeGen r) ^ k) s = if r = s then (k : ℤ) else 0 := by
  simpa using toAdd_freeGen_zpow r (k : ℤ) s

private lemma even_iff_exists_two_mul {r : ℕ} : Even r ↔ ∃ n : ℕ, r = 2 * n :=
  ⟨fun ⟨n, hn⟩ => ⟨n, by omega⟩, fun ⟨n, hn⟩ => ⟨n, by omega⟩⟩

/-- Exact coordinate characterization of membership in `relSubgroup k`. -/
theorem mem_relSubgroup_iff (k : ℕ) (h : FreeCountableAbGroup) :
    h ∈ relSubgroup k ↔ IsRelator k h := by
  constructor
  · intro hh
    let H : Subgroup FreeCountableAbGroup :=
      { carrier := {x | IsRelator k x}
        one_mem' := fun r => ⟨fun _ => by simp, fun _ => by simp⟩
        mul_mem' := by
          intro a b ha hb r
          refine ⟨fun he => ?_, fun ho => ?_⟩
          · simp only [toAdd_mul, Finsupp.add_apply]
            exact dvd_add ((ha r).1 he) ((hb r).1 he)
          · simp only [toAdd_mul, Finsupp.add_apply, (ha r).2 ho, (hb r).2 ho, add_zero]
        inv_mem' := by
          intro a ha r
          refine ⟨fun he => ?_, fun ho => ?_⟩
          · simp only [toAdd_inv, Finsupp.neg_apply]
            exact dvd_neg.mpr ((ha r).1 he)
          · simp only [toAdd_inv, Finsupp.neg_apply, (ha r).2 ho, neg_zero] }
    have hle : relSubgroup k ≤ H := by
      dsimp only [relSubgroup]
      rw [Subgroup.closure_le]
      rintro _ ⟨n, rfl⟩ r
      rw [toAdd_freeGen_pow]
      refine ⟨fun _ => ?_, fun ho => ?_⟩
      · split_ifs
        · exact dvd_rfl
        · exact dvd_zero _
      · split_ifs with hnr
        · exfalso
          subst hnr
          exact (Nat.not_odd_iff_even.mpr (even_two_mul n)) ho
        · rfl
    exact hle hh
  · intro hrel
    have hsum : Multiplicative.toAdd h =
        ∑ r ∈ (Multiplicative.toAdd h).support, Finsupp.single r (Multiplicative.toAdd h r) :=
      (Finsupp.sum_single (Multiplicative.toAdd h)).symm
    have hprod : h = ∏ r ∈ (Multiplicative.toAdd h).support,
        Multiplicative.ofAdd (Finsupp.single r (Multiplicative.toAdd h r)) := by
      calc h = Multiplicative.ofAdd (Multiplicative.toAdd h) := rfl
        _ = Multiplicative.ofAdd
              (∑ r ∈ (Multiplicative.toAdd h).support,
                Finsupp.single r (Multiplicative.toAdd h r)) := congrArg Multiplicative.ofAdd hsum
        _ = ∏ r ∈ (Multiplicative.toAdd h).support,
              Multiplicative.ofAdd (Finsupp.single r (Multiplicative.toAdd h r)) := by
            rw [ofAdd_sum]
    rw [hprod]
    refine Subgroup.prod_mem (relSubgroup k) fun r _ => ?_
    rcases Nat.even_or_odd r with he | ho
    · obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp he
      obtain ⟨m, hm⟩ := (hrel (2 * n)).1 (even_two_mul n)
      have hterm : Multiplicative.ofAdd (Finsupp.single (2 * n) (Multiplicative.toAdd h (2 * n))) =
          ((freeGen (2 * n)) ^ k) ^ m := by
        apply Multiplicative.toAdd.injective
        ext s
        simp only [toAdd_ofAdd, toAdd_zpow, Finsupp.smul_apply, smul_eq_mul,
          toAdd_freeGen_pow, Finsupp.single_apply, hm]
        split_ifs <;> ring
      rw [hterm]
      exact Subgroup.zpow_mem (relSubgroup k)
        (Subgroup.subset_closure ⟨n, rfl⟩) m
    · have hz : Multiplicative.toAdd h r = 0 := (hrel r).2 ho
      simp [hz]

/-- The quotient component group $G_k = F / N_k$. -/
abbrev ComponentGroup (k : ℕ) : Type :=
  FreeCountableAbGroup ⧸ relSubgroup k

/-- The countable commutative group $G = \bigoplus_{k \in \mathbb{N}} G_k$ of Theorem 1.6. -/
abbrev SeparatingAbelianGroup : Type :=
  Multiplicative (Π₀ k : ℕ, Additive (ComponentGroup k))

/-- Canonical embedding of the $m$-th summand $G_m$ into `SeparatingAbelianGroup`. -/
@[expose]
noncomputable def embedComponent (m : ℕ) : ComponentGroup m →* SeparatingAbelianGroup where
  toFun x := Multiplicative.ofAdd (DFinsupp.single m (Additive.ofMul x))
  map_one' := by simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    ext k
    simp only [toAdd_ofAdd, toAdd_mul, DFinsupp.add_apply, DFinsupp.single_apply]
    split_ifs with h
    · subst h; simp
    · simp

/-- The $r$-th test element $x_r N_m$ placed in the $m$-th coordinate of
`SeparatingAbelianGroup`. -/
@[expose] noncomputable def testElem (m r : ℕ) : SeparatingAbelianGroup :=
  embedComponent m (QuotientGroup.mk (freeGen r))

private lemma embedComponent_injective (m : ℕ) : Function.Injective (embedComponent m) := by
  intro a b hab
  have h1 : DFinsupp.single (β := fun k => Additive (ComponentGroup k)) m (Additive.ofMul a) =
      DFinsupp.single (β := fun k => Additive (ComponentGroup k)) m (Additive.ofMul b) :=
    Multiplicative.ofAdd.injective hab
  have h2 := DFunLike.congr_fun h1 m
  simpa using h2

private lemma toAdd_embedComponent_same (m : ℕ) (x : ComponentGroup m) :
    Additive.toMul (Multiplicative.toAdd (embedComponent m x) m) = x := by
  simp [embedComponent]

private lemma testElem_pow_eq_one_iff {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (testElem m r) ^ m = 1 ↔ Even r := by
  have h1 : (testElem m r) ^ m = embedComponent m (QuotientGroup.mk ((freeGen r) ^ m)) := by
    simp [testElem, map_pow]
  rw [h1, ← map_one (embedComponent m), (embedComponent_injective m).eq_iff,
    QuotientGroup.eq_one_iff, mem_relSubgroup_iff]
  constructor
  · intro hrel
    rcases Nat.even_or_odd r with he | ho
    · exact he
    · exfalso
      have h0 := (hrel r).2 ho
      simp only [toAdd_freeGen_pow, ↓reduceIte] at h0
      omega
  · intro he s
    rw [toAdd_freeGen_pow]
    refine ⟨fun _ => ?_, fun ho => ?_⟩
    · split_ifs
      · exact dvd_rfl
      · exact dvd_zero _
    · split_ifs with hrs
      · subst hrs
        exact False.elim ((Nat.not_odd_iff_even.mpr he) ho)
      · rfl

private lemma claim_poly_eq_univ_or_finite {n m : ℕ} (hnm : n < m)
    (p q : SemigroupPolynomial SeparatingAbelianGroup) (hp : p.degree ≤ n) (hq : q.degree ≤ n) :
    {r : ℕ | p.eval (testElem m r : WithOne SeparatingAbelianGroup) =
      q.eval (testElem m r : WithOne SeparatingAbelianGroup)} = Set.univ ∨
      {r : ℕ | p.eval (testElem m r : WithOne SeparatingAbelianGroup) =
        q.eval (testElem m r : WithOne SeparatingAbelianGroup)}.Finite := by
  let c₁ : WithOne SeparatingAbelianGroup := p.factors.prod * p.last
  let c₂ : WithOne SeparatingAbelianGroup := q.factors.prod * q.last
  let d₁ : ℕ := p.degree
  let d₂ : ℕ := q.degree
  have hform : ∀ r : ℕ,
      p.eval (testElem m r : WithOne SeparatingAbelianGroup) =
        q.eval (testElem m r : WithOne SeparatingAbelianGroup) ↔
      c₁ * ((testElem m r) ^ d₁ : WithOne SeparatingAbelianGroup) =
        c₂ * ((testElem m r) ^ d₂ : WithOne SeparatingAbelianGroup) := by
    intro r
    rw [p.eval_commMonoid (testElem m r : WithOne SeparatingAbelianGroup),
      q.eval_commMonoid (testElem m r : WithOne SeparatingAbelianGroup)]
  let liftG : WithOne SeparatingAbelianGroup → SeparatingAbelianGroup := WithOne.recOneCoe 1 id
  let a₁ : SeparatingAbelianGroup := liftG c₁
  let a₂ : SeparatingAbelianGroup := liftG c₂
  let k : ℤ := (d₂ : ℤ) - (d₁ : ℤ)
  have hcoe_pow : ∀ (x : SeparatingAbelianGroup) {d : ℕ}, 1 ≤ d →
      ((x : WithOne SeparatingAbelianGroup) ^ d) =
        ((x ^ d : SeparatingAbelianGroup) : WithOne SeparatingAbelianGroup) := by
    intro x d hd
    induction d, hd using Nat.le_induction with
    | base => simp
    | succ d _ ih => simp [pow_succ, ih, ← WithOne.coe_mul]
  have hevalTerm_eq : ∀ (c : WithOne SeparatingAbelianGroup) (d : ℕ) (x : SeparatingAbelianGroup),
      ¬ (c = 1 ∧ d = 0) →
      c * ((x : WithOne SeparatingAbelianGroup) ^ d) =
        ((liftG c * x ^ d : SeparatingAbelianGroup) : WithOne SeparatingAbelianGroup) := by
    intro c d x hnot
    rcases eq_or_ne d 0 with rfl | hd
    · have hc : c ≠ 1 := fun h1 => hnot ⟨h1, rfl⟩
      cases c with
      | one => exact False.elim (hc rfl)
      | coe g => simp [liftG]
    · rw [hcoe_pow x (Nat.one_le_iff_ne_zero.mpr hd)]
      cases c <;> simp [liftG, ← WithOne.coe_mul]
  by_cases h1_one : c₁ = 1 ∧ d₁ = 0
  · by_cases h2_one : c₂ = 1 ∧ d₂ = 0
    · left
      ext r
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [hform r, h1_one.1, h1_one.2, h2_one.1, h2_one.2]
    · right
      have hemp : {r : ℕ | p.eval (testElem m r : WithOne SeparatingAbelianGroup) =
          q.eval (testElem m r : WithOne SeparatingAbelianGroup)} = ∅ := by
        ext r
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rw [hform r, h1_one.1, h1_one.2, pow_zero, mul_one,
          hevalTerm_eq c₂ d₂ (testElem m r) h2_one]
        exact WithOne.one_ne_coe
      rw [hemp]
      exact Set.finite_empty
  · by_cases h2_one : c₂ = 1 ∧ d₂ = 0
    · right
      have hemp : {r : ℕ | p.eval (testElem m r : WithOne SeparatingAbelianGroup) =
          q.eval (testElem m r : WithOne SeparatingAbelianGroup)} = ∅ := by
        ext r
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rw [hform r, h2_one.1, h2_one.2, pow_zero, mul_one,
          hevalTerm_eq c₁ d₁ (testElem m r) h1_one]
        exact WithOne.coe_ne_one
      rw [hemp]
      exact Set.finite_empty
    · have heval : ∀ r : ℕ,
          p.eval (testElem m r : WithOne SeparatingAbelianGroup) =
            q.eval (testElem m r : WithOne SeparatingAbelianGroup) ↔
          a₁ * a₂⁻¹ = (testElem m r) ^ k := by
        intro r
        rw [hform r, hevalTerm_eq c₁ d₁ (testElem m r) h1_one,
          hevalTerm_eq c₂ d₂ (testElem m r) h2_one, WithOne.coe_inj,
          ← zpow_natCast (testElem m r) d₁, ← zpow_natCast (testElem m r) d₂]
        dsimp only [a₁, a₂, k]
        rw [sub_eq_add_neg, zpow_add, zpow_neg]
        constructor
        · intro h
          have h' : (liftG c₁ * (testElem m r) ^ (d₁ : ℤ)) *
              ((testElem m r) ^ (d₁ : ℤ))⁻¹ * (liftG c₂)⁻¹ =
              (liftG c₂ * (testElem m r) ^ (d₂ : ℤ)) *
              ((testElem m r) ^ (d₁ : ℤ))⁻¹ * (liftG c₂)⁻¹ := by rw [h]
          simpa [mul_assoc, mul_left_comm, mul_comm] using h'
        · intro h
          have h' : (liftG c₁ * (liftG c₂)⁻¹) * (liftG c₂ * (testElem m r) ^ (d₁ : ℤ)) =
              ((testElem m r) ^ (d₂ : ℤ) * ((testElem m r) ^ (d₁ : ℤ))⁻¹) *
                (liftG c₂ * (testElem m r) ^ (d₁ : ℤ)) := by rw [h]
          simpa [mul_assoc, mul_left_comm, mul_comm] using h'
      by_cases hk0 : k = 0
      · by_cases ha : a₁ * a₂⁻¹ = 1
        · left
          ext r
          simp [heval r, hk0, ha]
        · right
          have hemp : {r : ℕ | p.eval (testElem m r : WithOne SeparatingAbelianGroup) =
              q.eval (testElem m r : WithOne SeparatingAbelianGroup)} = ∅ := by
            ext r
            simp [heval r, hk0, ha]
          rw [hemp]
          exact Set.finite_empty
      · right
        have hkbound : k.natAbs < m := by
          have hd1 : d₁ ≤ n := hp
          have hd2 : d₂ ≤ n := hq
          omega
        have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
        let cm : ComponentGroup m := Additive.toMul (Multiplicative.toAdd (a₁ * a₂⁻¹) m)
        obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective cm
        refine ((Multiplicative.toAdd h).support.finite_toSet).subset ?_
        intro r hr
        rw [mem_ofPred_eq, heval r] at hr
        have hcoord := congrArg (fun z : SeparatingAbelianGroup =>
          Additive.toMul (Multiplicative.toAdd z m)) hr
        have hrhs : Additive.toMul (Multiplicative.toAdd ((testElem m r) ^ k) m) =
            (QuotientGroup.mk (freeGen r)) ^ k := by
          have hpow : (testElem m r) ^ k =
              embedComponent m ((QuotientGroup.mk (freeGen r)) ^ k) := by
            simp [testElem, map_zpow]
          rw [hpow, toAdd_embedComponent_same]
        change cm = Additive.toMul (Multiplicative.toAdd ((testElem m r) ^ k) m) at hcoord
        rw [hrhs, ← hh, ← QuotientGroup.mk_zpow, QuotientGroup.eq, mem_relSubgroup_iff] at hcoord
        have hval := hcoord r
        simp only [toAdd_mul, toAdd_inv, toAdd_freeGen_zpow, ↓reduceIte,
          Finsupp.add_apply, Finsupp.neg_apply] at hval
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        intro hzero
        rw [hzero, neg_zero, zero_add] at hval
        rcases Nat.even_or_odd r with he | ho
        · have hdvd : (m : ℤ).natAbs ∣ k.natAbs := Int.natAbs_dvd_natAbs.mpr (hval.1 he)
          simp only [Int.natAbs_natCast] at hdvd
          have hle := Nat.le_of_dvd hkpos hdvd
          omega
        · exact hk0 (hval.2 ho)

private lemma isOpen_boundedSemigroupZariski_zero {S : Type*} [Semigroup S] {U : Set S}
    (hU : @IsOpen S (boundedSemigroupZariskiTopology S 0) U) :
    U = ∅ ∨ U = Set.univ := by
  rw [boundedSemigroupZariskiTopology_def] at hU
  induction hU with
  | basic V hV =>
    rcases hV with ⟨p, q, hp, hq, rfl⟩
    by_cases heq : p.eval (1 : WithOne S) = q.eval (1 : WithOne S)
    · left
      ext x
      have hp0 : p.factors = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
      have hq0 : q.factors = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hq)
      simp only [MonoidPolynomial.eval_def, hp0, hq0, MonoidPolynomial.evalFactors_nil,
        one_mul] at heq ⊢
      simp [heq]
    · right
      ext x
      have hp0 : p.factors = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
      have hq0 : q.factors = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hq)
      simp only [MonoidPolynomial.eval_def, hp0, hq0, MonoidPolynomial.evalFactors_nil,
        one_mul] at heq ⊢
      simp [heq]
  | univ => exact Or.inr rfl
  | inter A B _ _ ihA ihB =>
    rcases ihA with rfl | rfl <;> rcases ihB with rfl | rfl <;> simp
  | sUnion 𝒮 _ ih =>
    by_cases hall : ∀ V ∈ 𝒮, V = ∅
    · left
      ext x
      simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro V hV hx
      rw [hall V hV] at hx
      exact hx
    · push Not at hall
      obtain ⟨V₀, hV₀, hne⟩ := hall
      have huniv : V₀ = Set.univ := (ih V₀ hV₀).resolve_left (Set.nonempty_iff_ne_empty.mp hne)
      right
      exact Subset.antisymm (subset_univ _) (huniv ▸ subset_sUnion_of_mem hV₀)

/-- For every $0 \le n < m$, the bounded Zariski topologies $\mathfrak{Z}_n(G)$ and
$\mathfrak{Z}_m(G)$ on `SeparatingAbelianGroup` are distinct. -/
theorem boundedSemigroupZariskiTopology_separatingAbelianGroup_ne {n m : ℕ} (hnm : n < m) :
    boundedSemigroupZariskiTopology SeparatingAbelianGroup n ≠
      boundedSemigroupZariskiTopology SeparatingAbelianGroup m := by
  intro heq
  have hm : 0 < m := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hopen_m : @IsOpen SeparatingAbelianGroup
        (boundedSemigroupZariskiTopology SeparatingAbelianGroup m)
        {y : SeparatingAbelianGroup | y ^ m ≠ 1} := by
      have hset : {y : SeparatingAbelianGroup | y ^ m ≠ 1} =
          {y : SeparatingAbelianGroup |
            (MonoidPolynomial.monomial (1 : SeparatingAbelianGroup) m).eval y ≠
              (MonoidPolynomial.const (1 : SeparatingAbelianGroup)).eval y} := by
        ext y
        simp
      rw [hset]
      exact isOpen_ne_monoidPolynomial_boundedSemigroupZariski (by simp) (by simp)
    rw [← heq] at hopen_m
    rcases isOpen_boundedSemigroupZariski_zero hopen_m with hemp | huniv
    · have hodd : testElem m 1 ∈ ({y : SeparatingAbelianGroup | y ^ m ≠ 1} : Set _) := by
        rw [mem_ofPred_eq, ne_eq, testElem_pow_eq_one_iff hm 1]
        decide
      rw [hemp] at hodd
      exact hodd
    · have heven : testElem m 0 ∈ ({y : SeparatingAbelianGroup | y ^ m ≠ 1} : Set _) :=
        huniv.symm ▸ mem_univ _
      rw [mem_ofPred_eq, ne_eq, testElem_pow_eq_one_iff hm 0] at heven
      exact heven (by simp)
  · let cof : TopologicalSpace ℕ :=
      { IsOpen := fun S => S = ∅ ∨ Sᶜ.Finite
        isOpen_univ := Or.inr (by simp)
        isOpen_inter := by
          rintro S T (rfl | hS) (rfl | hT)
          · exact Or.inl (empty_inter _)
          · exact Or.inl (empty_inter _)
          · exact Or.inl (inter_empty _)
          · right
            rw [compl_inter]
            exact hS.union hT
        isOpen_sUnion := by
          intro 𝒮 h𝒮
          by_cases hemp : ∀ S ∈ 𝒮, S = ∅
          · left
            ext x
            simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
            intro S hS hx
            rw [hemp S hS] at hx
            exact hx
          · push Not at hemp
            obtain ⟨S₀, hS₀𝒮, hS₀ne⟩ := hemp
            have hS₀fin : S₀ᶜ.Finite :=
              (h𝒮 S₀ hS₀𝒮).resolve_left (Set.nonempty_iff_ne_empty.mp hS₀ne)
            right
            refine hS₀fin.subset ?_
            exact compl_subset_compl.mpr (subset_sUnion_of_mem hS₀𝒮) }
    have hcof_le :
        cof ≤ TopologicalSpace.induced (testElem m)
          (boundedSemigroupZariskiTopology SeparatingAbelianGroup n) := by
      rw [boundedSemigroupZariskiTopology_def, induced_generateFrom_eq,
        TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro U ⟨_, ⟨p, q, hp, hq, rfl⟩, rfl⟩
      change cof.IsOpen {r : ℕ | p.eval ↑(testElem m r) ≠ q.eval ↑(testElem m r)}
      have hcompl : ({r : ℕ | p.eval ↑(testElem m r) ≠ q.eval ↑(testElem m r)})ᶜ =
          {r : ℕ | p.eval ↑(testElem m r) = q.eval ↑(testElem m r)} := by
        ext r
        simp
      rcases claim_poly_eq_univ_or_finite hnm p q hp hq with huniv | hfin
      · left
        rw [← compl_compl {r : ℕ | p.eval ↑(testElem m r) ≠ q.eval ↑(testElem m r)},
          hcompl, huniv, compl_univ]
      · right
        rw [hcompl]
        exact hfin
    have hopen_odd : cof.IsOpen {r : ℕ | Odd r} := by
      apply hcof_le
      rw [heq]
      have hset : {r : ℕ | Odd r} =
          (testElem m) ⁻¹' {y : SeparatingAbelianGroup |
            (MonoidPolynomial.monomial (1 : SeparatingAbelianGroup) m).eval y ≠
              (MonoidPolynomial.const (1 : SeparatingAbelianGroup)).eval y} := by
        ext r
        simp [testElem_pow_eq_one_iff hm r, Nat.not_even_iff_odd]
      rw [hset]
      exact @isOpen_induced ℕ SeparatingAbelianGroup
        (boundedSemigroupZariskiTopology SeparatingAbelianGroup m) (testElem m) _
        (isOpen_ne_monoidPolynomial_boundedSemigroupZariski (by simp) (by simp))
    rcases hopen_odd with hemp | hfin
    · have h1 : (1 : ℕ) ∈ ({r : ℕ | Odd r} : Set ℕ) := by decide
      rw [hemp] at h1
      exact h1
    · have heven_sub : Set.range (fun k : ℕ => 2 * k) ⊆ ({r : ℕ | Odd r} : Set ℕ)ᶜ := by
        rintro _ ⟨k, rfl⟩
        simp [Nat.not_odd_iff_even.mpr (even_two_mul k)]
      have hinf : (Set.range (fun k : ℕ => 2 * k)).Infinite :=
        Set.infinite_range_of_injective (fun a b hab => by omega)
      exact hinf (hfin.subset heven_sub)

/-- **Theorem 1.6**: There exists a countable commutative group $G$ such that
$\mathfrak{Z}_n(G)$ is properly contained in $\mathfrak{Z}_m(G)$ for all non-negative integers
$n < m$. In particular, for all $n \in \mathbb{N}$,
$\mathfrak{Z}(G) = \mathfrak{Z}^{\pm}(G) \neq \mathfrak{Z}_n^{\pm}(G) = \mathfrak{Z}_n(G)$. -/
theorem exists_countable_commGroup_strict_zariski_chain :
    ∃ (G : Type) (_ : CommGroup G),
      Countable G ∧
      (∀ n m : ℕ, n < m →
        boundedSemigroupZariskiTopology G m < boundedSemigroupZariskiTopology G n) ∧
      (∀ n : ℕ,
        groupZariskiTopology G = semigroupZariskiTopology G ∧
        semigroupZariskiTopology G ≠ boundedGroupZariskiTopology G n ∧
        boundedGroupZariskiTopology G n = boundedSemigroupZariskiTopology G n) := by
  have : Countable FreeCountableAbGroup :=
    Function.Injective.countable (f := Multiplicative.toAdd) Multiplicative.toAdd.injective
  have : ∀ k : ℕ, Countable (ComponentGroup k) := fun _ => Quotient.countable
  have : ∀ k : ℕ, Countable (Additive (ComponentGroup k)) := fun _ =>
    Function.Injective.countable (f := Additive.toMul) Additive.toMul.injective
  have hcnt : Countable SeparatingAbelianGroup :=
    Function.Injective.countable (f := Multiplicative.toAdd) Multiplicative.toAdd.injective
  refine ⟨SeparatingAbelianGroup, inferInstance, hcnt, ?_, ?_⟩
  · intro n m hnm
    exact lt_of_le_of_ne (boundedSemigroupZariskiTopology_antitone hnm.le)
      (boundedSemigroupZariskiTopology_separatingAbelianGroup_ne hnm).symm
  · intro n
    refine ⟨groupZariskiTopology_eq_semigroupZariskiTopology, ?_,
      boundedGroupZariskiTopology_eq_boundedSemigroupZariskiTopology n⟩
    rw [boundedGroupZariskiTopology_eq_boundedSemigroupZariskiTopology n]
    intro heq
    have hlt := lt_of_le_of_ne (boundedSemigroupZariskiTopology_antitone (Nat.le_succ n))
      (boundedSemigroupZariskiTopology_separatingAbelianGroup_ne (Nat.lt_succ_self n)).symm
    rw [← heq] at hlt
    exact not_lt_of_ge (semigroupZariskiTopology_le_bounded (n + 1)) hlt

/-- **Remark 2.2**: Each quotient component group $G_k = F / N_k$ is isomorphic to the direct sum
of countably infinitely many copies of $\mathbb{Z} \times \mathbb{Z}/k\mathbb{Z}$. -/
@[expose] noncomputable def componentGroupMulEquiv (k : ℕ) :
    ComponentGroup k ≃* Multiplicative ((ℕ →₀ ℤ) × (ℕ →₀ ZMod k)) := by
  let injOdd : ℕ ↪ ℕ := ⟨fun n => 2 * n + 1, fun a b hab => by dsimp only at hab; omega⟩
  let injEven : ℕ ↪ ℕ := ⟨fun n => 2 * n, fun a b hab => by dsimp only at hab; omega⟩
  let φ : FreeCountableAbGroup →* Multiplicative ((ℕ →₀ ℤ) × (ℕ →₀ ZMod k)) :=
    { toFun := fun h =>
        Multiplicative.ofAdd
          ( (Multiplicative.toAdd h).comapDomain injOdd injOdd.injective.injOn,
            ((Multiplicative.toAdd h).comapDomain injEven injEven.injective.injOn).mapRange
              (fun z : ℤ => (z : ZMod k)) (by simp) )
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext <;> simp
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        ext n <;> simp [toAdd_mul] }
  have hker : φ.ker = relSubgroup k := by
    ext h
    rw [MonoidHom.mem_ker, mem_relSubgroup_iff]
    constructor
    · intro h0 r
      have hpair := congrArg Multiplicative.toAdd h0
      rw [toAdd_one] at hpair
      rcases Nat.even_or_odd r with he | ho
      · obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp he
        refine ⟨fun _ => ?_, fun hodd =>
          False.elim ((Nat.not_odd_iff_even.mpr (even_two_mul n)) hodd)⟩
        have hn := DFunLike.congr_fun (congrArg Prod.snd hpair) n
        simp only [φ, injEven, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Finsupp.mapRange_apply,
          Finsupp.comapDomain_apply, Prod.snd_zero, Finsupp.coe_zero, Pi.zero_apply] at hn
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hn
      · obtain ⟨n, rfl⟩ := ho
        refine ⟨fun heven => False.elim ((Nat.not_odd_iff_even.mpr heven) ⟨n, rfl⟩), fun _ => ?_⟩
        have hn := DFunLike.congr_fun (congrArg Prod.fst hpair) n
        simp only [φ, injOdd, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          Finsupp.comapDomain_apply, Prod.fst_zero, Finsupp.coe_zero, Pi.zero_apply] at hn
        exact hn
    · intro hrel
      apply Multiplicative.toAdd.injective
      ext n
      · simp only [φ, injOdd, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          Finsupp.comapDomain_apply]
        exact (hrel (2 * n + 1)).2 ⟨n, rfl⟩
      · simp only [φ, injEven, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Finsupp.mapRange_apply,
          Finsupp.comapDomain_apply]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr ((hrel (2 * n)).1 (even_two_mul n))
  have hsurj : Function.Surjective φ := by
    intro y
    rcases htoAdd : Multiplicative.toAdd y with ⟨f, g⟩
    let gm : ℕ →₀ ℤ := g.mapRange (fun z : ZMod k => ZMod.cast z) (by simp)
    let u : ℕ →₀ ℤ := f.embDomain injOdd + gm.embDomain injEven
    refine ⟨Multiplicative.ofAdd u, ?_⟩
    apply Multiplicative.toAdd.injective
    ext n
    · simp only [φ, u, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Finsupp.comapDomain_apply,
        Finsupp.add_apply, htoAdd]
      have h1 : injOdd n ∉ Set.range injEven := by
        rintro ⟨m, hm⟩
        change 2 * m = 2 * n + 1 at hm
        omega
      rw [Finsupp.embDomain_of_notMem_range injEven gm (injOdd n) h1, add_zero]
      simp
    · simp only [φ, u, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Finsupp.mapRange_apply,
        Finsupp.comapDomain_apply, Finsupp.add_apply, htoAdd]
      have h1 : injEven n ∉ Set.range injOdd := by
        rintro ⟨m, hm⟩
        change 2 * m + 1 = 2 * n at hm
        omega
      rw [Finsupp.embDomain_of_notMem_range injOdd f (injEven n) h1, zero_add]
      simp [gm, ZMod.intCast_cast]
  have hbi : Function.Bijective (QuotientGroup.kerLift φ) :=
    ⟨QuotientGroup.kerLift_injective φ, fun y => by
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨QuotientGroup.mk x, rfl⟩⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker).symm.trans (MulEquiv.ofBijective _ hbi)

end SeparatingAbelian

/-! ### Theorem 1.19: ZFC Shelah group separating $\mathcal{FM}(G)$ and $\mathfrak{Z}^{\pm}(G)$ -/

section ShelahSeparation

private lemma exists_nhds_one_setPow_subset {G : Type*} [Group G] [t : TopologicalSpace G]
    [ContinuousMul G] {U : Set G} (hU : @IsOpen G t U) (h1U : (1 : G) ∈ U) :
    ∀ k : ℕ, ∃ V : Set G, @IsOpen G t V ∧ (1 : G) ∈ V ∧ Group.setPow V k ⊆ U
  | 0 => ⟨Set.univ, isOpen_univ, mem_univ _, by
      rintro z hz
      rw [Group.setPow_zero, mem_singleton_iff] at hz
      exact hz ▸ h1U⟩
  | k + 1 => by
    have hcont : Continuous (fun p : G × G => p.1 * p.2) := continuous_mul
    have hpre : @IsOpen (G × G) instTopologicalSpaceProd
        ((fun p : G × G => p.1 * p.2) ⁻¹' U) :=
      hU.preimage hcont
    have h11 : ((1 : G), (1 : G)) ∈ (fun p : G × G => p.1 * p.2) ⁻¹' U := by
      simpa using h1U
    rw [isOpen_prod_iff] at hpre
    obtain ⟨A, B, hA, hB, h1A, h1B, hAB⟩ := hpre 1 1 h11
    obtain ⟨V', hV', h1V', hV'A⟩ := exists_nhds_one_setPow_subset hA h1A k
    refine ⟨V' ∩ B, hV'.inter hB, ⟨h1V', h1B⟩, ?_⟩
    intro z hz
    rcases hz with ⟨x, hx, b, hb, rfl⟩
    have hsub : V' ∩ B ⊆ V' := inter_subset_left
    exact hAB (Set.mk_mem_prod (hV'A (Group.setPow_mono hsub k hx)) hb.2)

private lemma countable_subgroup_closure {G : Type*} [Group G] {U : Set G} (hU : U.Countable) :
    Countable (Subgroup.closure U) := by
  have : Countable U := hU.to_subtype
  let evalWord : List (U ⊕ U) → G := fun l =>
    (l.map fun s => match s with | .inl u => (u : G) | .inr u => (u : G)⁻¹).prod
  have hmem : ∀ l : List (U ⊕ U), evalWord l ∈ Subgroup.closure U := by
    intro l
    induction l with
    | nil => exact (Subgroup.closure U).one_mem
    | cons s rest ih =>
      simp only [evalWord, List.map_cons, List.prod_cons]
      refine (Subgroup.closure U).mul_mem ?_ ih
      cases s with
      | inl u => exact Subgroup.subset_closure u.2
      | inr u => exact (Subgroup.closure U).inv_mem (Subgroup.subset_closure u.2)
  let f : List (U ⊕ U) → Subgroup.closure U := fun l => ⟨evalWord l, hmem l⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      exact ⟨[.inl ⟨y, hy⟩], Subtype.ext (by simp [f, evalWord])⟩
    | one =>
      exact ⟨[], Subtype.ext (by simp [f, evalWord])⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨la, hla⟩ := iha
      obtain ⟨lb, hlb⟩ := ihb
      have hla' : evalWord la = a := congrArg Subtype.val hla
      have hlb' : evalWord lb = b := congrArg Subtype.val hlb
      refine ⟨la ++ lb, Subtype.ext ?_⟩
      have hmul_eval : evalWord (la ++ lb) = evalWord la * evalWord lb := by
        simp [evalWord, List.map_append, List.prod_append]
      change evalWord (la ++ lb) = a * b
      rw [hmul_eval, hla', hlb']
    | inv a _ iha =>
      obtain ⟨la, hla⟩ := iha
      have hla' : evalWord la = a := congrArg Subtype.val hla
      refine ⟨la.reverse.map Sum.swap, Subtype.ext ?_⟩
      have hrev : ∀ l : List (U ⊕ U), evalWord (l.reverse.map Sum.swap) = (evalWord l)⁻¹ := by
        intro l
        induction l with
        | nil => simp [evalWord]
        | cons s rest ih =>
          simp only [evalWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
          rw [ih]
          cases s <;> simp
      change evalWord (la.reverse.map Sum.swap) = a⁻¹
      rw [hrev, hla']
  exact hsurj.countable

private lemma exists_finset_groupPolynomial_subset_singleton_one {G : Type*} [Group G]
    (h1 : @IsOpen G (groupZariskiTopology G) ({1} : Set G)) :
    ∃ S : Finset (GroupPolynomial G),
      (∀ p ∈ S, p.eval 1 ≠ 1) ∧
      (⋂ p ∈ S, {x : G | p.eval x ≠ 1}) ⊆ ({1} : Set G) := by
  classical
  have hgen : ∀ U : Set G, TopologicalSpace.GenerateOpen (groupZariskiSubbasis G) U →
      1 ∈ U → ∃ (T : Set (Set G)), T.Finite ∧ T ⊆ groupZariskiSubbasis G ∧
        1 ∈ ⋂₀ T ∧ ⋂₀ T ⊆ U := by
    intro U hU
    induction hU with
    | basic V hV =>
      intro h1V
      exact ⟨{V}, Set.finite_singleton V, Set.singleton_subset_iff.mpr hV,
        by simpa using h1V, by simp⟩
    | univ =>
      intro _
      exact ⟨∅, Set.finite_empty, Set.empty_subset _, by simp, by simp⟩
    | inter A B _ _ ihA ihB =>
      rintro ⟨h1A, h1B⟩
      obtain ⟨TA, hTAfin, hTAsub, h1TA, hTA_A⟩ := ihA h1A
      obtain ⟨TB, hTBfin, hTBsub, h1TB, hTB_B⟩ := ihB h1B
      refine ⟨TA ∪ TB, hTAfin.union hTBfin, Set.union_subset hTAsub hTBsub, ?_, ?_⟩
      · rw [Set.sInter_union]
        exact ⟨h1TA, h1TB⟩
      · rw [Set.sInter_union]
        exact Set.inter_subset_inter hTA_A hTB_B
    | sUnion 𝒮 _ ih =>
      rintro ⟨V, hV𝒮, h1V⟩
      obtain ⟨T, hTfin, hTsub, h1T, hTV⟩ := ih V hV𝒮 h1V
      exact ⟨T, hTfin, hTsub, h1T, hTV.trans (Set.subset_sUnion_of_mem hV𝒮)⟩
  obtain ⟨T, hTfin, hTsub, h1T, hTsub1⟩ := hgen ({1} : Set G) h1 rfl
  choose P hP using fun V : T => hTsub V.2
  let : Fintype T := hTfin.fintype
  let S : Finset (GroupPolynomial G) := Finset.univ.image P
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨V, _, rfl⟩
    have h1V : (1 : G) ∈ V.1 := h1T V.1 V.2
    rw [hP V] at h1V
    exact h1V
  · intro x hx
    apply hTsub1
    intro V hVT
    have hV := hP ⟨V, hVT⟩
    change x ∈ (⟨V, hVT⟩ : T).1
    rw [hV]
    simp only [mem_iInter, mem_ofPred_eq] at hx
    exact hx (P ⟨V, hVT⟩) (Finset.mem_image_of_mem P (Finset.mem_univ _))

/-- **Theorem 1.19**: By Poór and Rinot's ZFC Shelah-group theorem
(`Group.exists_poor_rinot_shelah_group`), there exists a group $G$ of cardinality $\aleph_1$ such
that the semigroup Fréchet–Markov topology $\mathcal{FM}(G)$ is discrete, whereas the group Zariski
topology $\mathfrak{Z}^{\pm}(G)$ is not discrete. -/
theorem exists_shelah_group_discrete_frechetMarkov_non_discrete_zariski :
    ∃ (G : Type) (_ : Group G),
      #G = Cardinal.aleph 1 ∧
      @DiscreteTopology G (semigroupFrechetMarkovTopology G) ∧
      ¬ @DiscreteTopology G (groupZariskiTopology G) := by
  obtain ⟨G, _, hcard, hshelah, hconj, hzar⟩ := Group.exists_poor_rinot_shelah_group.{0}
  refine ⟨G, inferInstance, hcard, ?_, ?_⟩
  · rw [discreteTopology_semigroupFrechetMarkov_iff]
    intro τ hmul ht1
    let : TopologicalSpace G := τ
    have : ContinuousMul G := hmul
    have : T1Space G := ht1
    by_cases hcnt : ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ U.Countable
    · obtain ⟨U, hU, h1U, hUcnt⟩ := hcnt
      let H : Subgroup G := Subgroup.closure U
      have hHcnt : Countable H := countable_subgroup_closure hUcnt
      obtain ⟨g, hdisj⟩ := hconj H hHcnt
      have hconj_open : IsOpen ((fun x : G => g * x * g⁻¹) '' U) := by
        have hcont : Continuous (fun x : G => g⁻¹ * x * g) :=
          (continuous_const.mul continuous_id).mul continuous_const
        have heq : (fun x : G => g * x * g⁻¹) '' U =
            (fun x : G => g⁻¹ * x * g) ⁻¹' U := by
          ext x
          simp only [mem_image, mem_preimage]
          constructor
          · rintro ⟨u, hu, rfl⟩
            simpa [mul_assoc] using hu
          · intro hx
            exact ⟨g⁻¹ * x * g, hx, by group⟩
        rw [heq]
        exact hU.preimage hcont
      have h1conj : (1 : G) ∈ (fun x : G => g * x * g⁻¹) '' U :=
        ⟨1, h1U, by simp⟩
      have hinter_eq : U ∩ ((fun x : G => g * x * g⁻¹) '' U) = ({1} : Set G) := by
        ext z
        simp only [mem_inter_iff, mem_image, mem_singleton_iff]
        constructor
        · rintro ⟨hzU, u, huU, rfl⟩
          have hzH : g * u * g⁻¹ ∈ H := Subgroup.subset_closure hzU
          have hzMap : g * u * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom H :=
            ⟨u, Subgroup.subset_closure huU, rfl⟩
          have hmem : g * u * g⁻¹ ∈ H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H :=
            ⟨hzH, hzMap⟩
          rw [hdisj, Subgroup.mem_bot] at hmem
          exact hmem
        · rintro rfl
          exact ⟨h1U, h1conj⟩
      have h1open : IsOpen ({1} : Set G) :=
        hinter_eq ▸ hU.inter hconj_open
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have hcontL : Continuous (fun y : G => x⁻¹ * y) :=
        continuous_const.mul continuous_id
      have hpre : (fun y : G => x⁻¹ * y) ⁻¹' ({1} : Set G) = {x} := by
        ext y
        simp [eq_comm]
      rw [← hpre]
      exact h1open.preimage hcontL
    · push Not at hcnt
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      by_cases hx1 : x = 1
      · subst hx1
        exfalso
        have hne1 : ∃ g : G, g ≠ 1 := by
          by_contra hall
          push Not at hall
          have hsub : Subsingleton G := ⟨fun a b => (hall a).trans (hall b).symm⟩
          have hle : #G ≤ 1 := by
            simpa using
              (Cardinal.mk_le_one_iff_set_subsingleton (s := (Set.univ : Set G))).mpr
                (fun a _ b _ => Subsingleton.elim a b)
          rw [hcard] at hle
          exact not_le_of_gt (Cardinal.one_lt_aleph0.trans (Cardinal.aleph0_lt_aleph_one)) hle
        obtain ⟨g, hg1⟩ := hne1
        have hUopen : IsOpen ({g}ᶜ : Set G) := isOpen_compl_singleton
        have h1U : (1 : G) ∈ ({g}ᶜ : Set G) := by simp [Ne.symm hg1]
        obtain ⟨V, hVopen, h1V, hVpow⟩ := exists_nhds_one_setPow_subset hUopen h1U 10120
        have hVunc : ¬ V.Countable := hcnt V hVopen h1V
        have hVcard : #V = #G := by
          apply le_antisymm (Cardinal.mk_set_le V)
          rw [hcard]
          exact Cardinal.aleph_one_le_iff.mpr
            (Cardinal.aleph0_lt_mk_iff.mpr ⟨fun hcntV => hVunc (Set.countable_coe_iff.mp hcntV)⟩)
        have hfull := hshelah.setPow_eq_univ hVcard
        have hgV : g ∈ Group.setPow V 10120 := hfull ▸ mem_univ g
        exact hVpow hgV rfl
      · exfalso
        have hUopen : IsOpen ({x}ᶜ : Set G) := isOpen_compl_singleton
        have h1U : (1 : G) ∈ ({x}ᶜ : Set G) := by simp [Ne.symm hx1]
        obtain ⟨V, hVopen, h1V, hVpow⟩ := exists_nhds_one_setPow_subset hUopen h1U 10120
        have hVunc : ¬ V.Countable := hcnt V hVopen h1V
        have hVcard : #V = #G := by
          apply le_antisymm (Cardinal.mk_set_le V)
          rw [hcard]
          exact Cardinal.aleph_one_le_iff.mpr
            (Cardinal.aleph0_lt_mk_iff.mpr ⟨fun hcntV => hVunc (Set.countable_coe_iff.mp hcntV)⟩)
        have hfull := hshelah.setPow_eq_univ hVcard
        have hxV : x ∈ Group.setPow V 10120 := hfull ▸ mem_univ x
        exact hVpow hxV rfl
  · intro hdisc
    have h1open : @IsOpen G (groupZariskiTopology G) ({1} : Set G) :=
      @isOpen_discrete G (groupZariskiTopology G) hdisc {1}
    obtain ⟨S, h1S, hSsub⟩ := exists_finset_groupPolynomial_subset_singleton_one h1open
    let n : ℕ := S.card
    let e : Fin n ≃ S := S.equivFin.symm
    obtain ⟨x, hx1, hxall⟩ := hzar n (fun i => (e i).1) fun i => h1S (e i).1 (e i).2
    have hxS : x ∈ ⋂ p ∈ S, {y : G | p.eval y ≠ 1} := by
      simp only [mem_iInter, mem_ofPred_eq]
      intro p hp
      have := hxall (S.equivFin ⟨p, hp⟩)
      simpa [e] using this
    exact hx1 (mem_singleton_iff.mp (hSsub hxS))

end ShelahSeparation

end Papers.arxiv_2506_11500
