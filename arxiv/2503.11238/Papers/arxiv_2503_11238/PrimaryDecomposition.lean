module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lakshmanan, "Computational Complexity of
   Finding Subgroups of a Given Order", arXiv:2503.11238 (v2), https://arxiv.org/abs/2503.11238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Torsion

import Mathlib.GroupTheory.Nilpotent
import TauCeti.Algebra.Group.Primary.Decomposition

/-!
# Basic Group-Theoretic Results, Primary Decomposition, and Coprime Cyclic Removal

This module formalizes Section 1.2 (Basic Results), Section 3.1 (Structural Preliminaries), and
Section 3.2 (Justification of the Removal Step) of K. Lakshmanan, *Computational Complexity of
Finding Subgroups of a Given Order* (`arXiv:2503.11238v2`).

## Main declarations

- `Papers.arxiv_2503_11238.card_eq_index_mul_card`,
  `Papers.arxiv_2503_11238.card_subgroup_dvd_card`: Lagrange's index--order identity
  $|G| = |G : H| \cdot |H|$ and divisibility $|H| \mid |G|$.
- `Papers.arxiv_2503_11238.exists_subgroup_card_eq_of_dvd_order`,
  `Papers.arxiv_2503_11238.exists_subgroup_card_eq_of_dvd`: converse of Lagrange's theorem for
  finite abelian groups (Section 1.2, Theorem 1.1 and Section 3.4, Theorem 3.2).
- `Papers.arxiv_2503_11238.orderOf_pow_of_dvd_orderOf`,
  `Papers.arxiv_2503_11238.orderOf_pow_div_of_dvd_orderOf`,
  `card_zpowers_pow_div_of_dvd_orderOf`: Proposition 1.1 establishing $|a^m| = k / m$ for $a \in
  G$ of finite order $k > 0$ and any
  positive divisor $m \mid k$, together with the cyclic-subgroup cardinality corollary
  $|\langle a^{|a|/m} \rangle| = m$.
- `Papers.arxiv_2503_11238.card_primaryComponent`,
  `Papers.arxiv_2503_11238.sylow_eq_primaryComponent`,
  `Papers.arxiv_2503_11238.primaryDecomposition`,
  `Papers.arxiv_2503_11238.existsUnique_primaryComponent_prod`,
  `Papers.arxiv_2503_11238.iSup_primaryComponent_primeFactors_eq_top`: Section 3.1, Theorem 3.1
  (Primary Decomposition of a finite abelian group into its Sylow $p$-subgroups $G_p$).
- `Papers.arxiv_2503_11238.mPrimarySubgroup`,
  `Papers.arxiv_2503_11238.mem_mPrimarySubgroup_iff`,
  `Papers.arxiv_2503_11238.le_mPrimarySubgroup_of_card_eq`,
  `Papers.arxiv_2503_11238.card_mPrimarySubgroup`,
  `Papers.arxiv_2503_11238.dvd_card_mPrimarySubgroup`,
  `Papers.arxiv_2503_11238.mPrimaryProjection`: the $m$-primary direct sum
  $G_m = \bigoplus_{p \mid m} G_p$, Corollary 3.1 showing $H \le G_m$ for
  every subgroup $H \le G$ of order $m$, the divisibility $m \mid |G_m|$ when $m \mid |G|$, and
  the canonical $m$-primary projection homomorphism $\pi_m : G \to^* G$ onto $G_m$.
- `Papers.arxiv_2503_11238.card_zpowers_inf_eq_one_of_coprime`,
  `Papers.arxiv_2503_11238.zpowers_inf_eq_bot_of_coprime`,
  `eq_one_of_mem_zpowers_of_mem_of_coprime`: Section 3.2, Lemma 3.1 showing that if $\gcd(|a|,
  m) = 1$, no subgroup of $G$ of order $m$
  contains any nontrivial element of $\langle a \rangle$.

## Source correspondence

- `recnew.tex` (`arXiv:2503.11238v2`):
  - Section 1.2, lines 83--87 (Lagrange's identity): `card_eq_index_mul_card`,
    `card_subgroup_dvd_card`.
  - Section 1.2, lines 89--91 (Theorem 1.1): `exists_subgroup_card_eq_of_dvd_order`.
  - Section 1.2, lines 95--100 (`\label{ordthm}`, Proposition 1.1): `orderOf_pow_of_dvd_orderOf`,
    `orderOf_pow_div_of_dvd_orderOf`, `card_zpowers_pow_div_of_dvd_orderOf`.
  - Section 3.1, lines 161--167 (Theorem 3.1, Primary Decomposition):
    `card_primaryComponent`, `sylow_eq_primaryComponent`, `primaryDecomposition`,
    `primaryDecomposition_apply`, `existsUnique_primaryComponent_prod`,
    `iSup_primaryComponent_primeFactors_eq_top`.
  - Section 3.1, lines 169--178 (`\label{primarycor}`, Corollary 3.1):
    `mPrimarySubgroup`, `mem_mPrimarySubgroup_iff`, `orderOf_dvd_of_mem_of_card_eq`,
    `le_mPrimarySubgroup_of_card_eq`.
  - Section 3.2, lines 182--188 (`\label{coprimelemma}`, Lemma 3.1):
    `card_zpowers_inf_eq_one_of_coprime`, `zpowers_inf_eq_bot_of_coprime`,
    `eq_one_of_mem_zpowers_of_mem_of_coprime`.
  - Section 3.4, lines 218--222 (Theorem 3.2 and $m \mid |G_m|$):
    `exists_subgroup_card_eq_of_dvd`, `card_mPrimarySubgroup`,
    `dvd_card_mPrimarySubgroup`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2503_11238

/-! ### 1. Section 1.2: Basic Results -/

section BasicResults

variable {G : Type*} [Group G]

/-- Lagrange's index--order identity $|G| = |G : H| \cdot |H|$ for a subgroup $H \le G$. -/
theorem card_eq_index_mul_card (H : Subgroup G) :
    Nat.card G = H.index * Nat.card H := by
  rw [mul_comm, Subgroup.card_mul_index]

/-- The order of any subgroup $H \le G$ divides the order of $G$. -/
theorem card_subgroup_dvd_card (H : Subgroup G) :
    Nat.card H ∣ Nat.card G :=
  Subgroup.card_subgroup_dvd_card H

/-- **Proposition 1.1**: if $a \in G$ has finite order $k > 0$, then for every
positive divisor $m$ of $k$, the order of $a^m$ is $|a^m| = k / m$. -/
theorem orderOf_pow_of_dvd_orderOf (a : G) {k m : ℕ} (hk : orderOf a = k) (hk_pos : 0 < k)
    (hm_dvd : m ∣ k) :
    orderOf (a ^ m) = k / m := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hk_pos
  subst hk
  exact orderOf_pow_of_dvd hm_pos.ne' hm_dvd

/-- If $a \in G$ has finite order $|a| > 0$ and $m$ divides $|a|$, then $a^{|a|/m}$ has exact
order $m$. -/
theorem orderOf_pow_div_of_dvd_orderOf (a : G) {m : ℕ} (ha : 0 < orderOf a)
    (hm_dvd : m ∣ orderOf a) :
    orderOf (a ^ (orderOf a / m)) = m :=
  orderOf_pow_orderOf_div ha.ne' hm_dvd

/-- If $a \in G$ has finite order $|a| > 0$ and $m$ divides $|a|$, then the cyclic subgroup
$\langle a^{|a|/m} \rangle$ has exact order $m$. -/
theorem card_zpowers_pow_div_of_dvd_orderOf (a : G) {m : ℕ} (ha : 0 < orderOf a)
    (hm_dvd : m ∣ orderOf a) :
    Nat.card (Subgroup.zpowers (a ^ (orderOf a / m))) = m := by
  rw [Nat.card_zpowers, orderOf_pow_div_of_dvd_orderOf a ha hm_dvd]

end BasicResults

section ConverseLagrange

variable {G : Type*} [CommGroup G] [Finite G]

/-- **Theorem 1.1** (Section 1.2): if $G$ is a finite abelian group of order $k$, then for every
divisor $m$ of $k$, there exists a subgroup $H \le G$ of order $m$. -/
theorem exists_subgroup_card_eq_of_dvd_order {k m : ℕ} (hk : Nat.card G = k)
    (hm_dvd : m ∣ k) :
    ∃ H : Subgroup G, Nat.card H = m := by
  subst hk
  obtain ⟨H, hH, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hm_dvd
  exact ⟨H, hH⟩

/-- **Theorem 3.2** (Section 3.4, Existence of Subgroups of Prescribed Order): if $G$ is a finite
abelian group and $m \mid |G|$, then $G$ contains a subgroup of order $m$. -/
theorem exists_subgroup_card_eq_of_dvd {m : ℕ} (hm_dvd : m ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = m := by
  obtain ⟨H, hH, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hm_dvd
  exact ⟨H, hH⟩

end ConverseLagrange

/-! ### 2. Section 3.1: Structural Preliminaries (Primary Decomposition and $G_m$) -/

section PrimaryDecomposition

variable {G : Type*} [CommGroup G]

private lemma mem_primaryComponent_additive_iff {p : ℕ} {x : G} :
    Additive.ofMul x ∈ AddCommGroup.primaryComponent (Additive G) p ↔
      x ∈ CommGroup.primaryComponent G p := by
  simp only [AddCommGroup.mem_primaryComponent, CommGroup.mem_primaryComponent, ← ofMul_pow,
    ofMul_eq_zero]

private def primaryComponentEquivAdditive (p : ℕ) :
    CommGroup.primaryComponent G p ≃
      AddCommGroup.primaryComponent (Additive G) p where
  toFun x := ⟨Additive.ofMul x.1, mem_primaryComponent_additive_iff.mpr x.2⟩
  invFun x := ⟨Additive.toMul x.1, mem_primaryComponent_additive_iff.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end PrimaryDecomposition

section PrimaryDecompositionFinite

/-- In a finite abelian group $G$, the $p$-primary component `CommGroup.primaryComponent G p` has
order $p^{v_p(|G|)}$ for every prime $p$. -/
theorem card_primaryComponent (G : Type*) [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Nat.card (CommGroup.primaryComponent G p) = p ^ (Nat.card G).factorization p := by
  have hcard : Nat.card (Additive G) = Nat.card G :=
    Nat.card_congr Additive.ofMul.symm
  calc
    Nat.card (CommGroup.primaryComponent G p)
      = Nat.card (AddCommGroup.primaryComponent (Additive G) p) :=
        Nat.card_congr (primaryComponentEquivAdditive (G := G) p)
    _ = p ^ (Nat.card (Additive G)).factorization p :=
        TauCeti.AddCommGroup.natCard_primaryComponent (Additive G) hp
    _ = p ^ (Nat.card G).factorization p := by rw [hcard]

/-- If a prime $p$ does not divide $|G|$, then $G_p = \bot$. -/
theorem primaryComponent_eq_bot_of_not_dvd {G : Type*} [CommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hnd : ¬ p ∣ Nat.card G) :
    CommGroup.primaryComponent G p = ⊥ := by
  refine Subgroup.card_eq_one.mp ?_
  rw [card_primaryComponent G hp, Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]

/-- In a finite abelian group $G$, for every prime $p$, the unique Sylow $p$-subgroup $G_p$
coincides with the $p$-primary component `CommGroup.primaryComponent G p`. -/
theorem sylow_eq_primaryComponent {G : Type*} [CommGroup G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) :
    (P : Subgroup G) = CommGroup.primaryComponent G p := by
  have hle : (P : Subgroup G) ≤ CommGroup.primaryComponent G p := by
    intro g hg
    obtain ⟨k, hk⟩ := P.isPGroup ⟨g, hg⟩
    rw [CommGroup.mem_primaryComponent]
    exact ⟨k, congrArg Subtype.val hk⟩
  exact Subgroup.eq_of_le_of_card_ge hle
    (by rw [P.card_eq_multiplicity, card_primaryComponent G Fact.out])

private lemma primaryComponents_pairwise_commute (G : Type*) [CommGroup G] :
    Pairwise fun p q : (Nat.card G).primeFactors ↦
      ∀ x y : G, x ∈ CommGroup.primaryComponent G p.1 →
        y ∈ CommGroup.primaryComponent G q.1 → Commute x y :=
  fun _ _ _ x y _ _ ↦ Commute.all x y

private noncomputable def primaryDecompositionHom (G : Type*) [CommGroup G] :
    (∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) →* G :=
  Subgroup.noncommPiCoprod (primaryComponents_pairwise_commute G)

/-- **Theorem 3.1 (Primary Decomposition)**: a finite abelian group $G$ is canonically isomorphic
to the direct product $\bigoplus_{p \mid |G|} G_p$ of its Sylow $p$-subgroups
`CommGroup.primaryComponent G p`. -/
noncomputable def primaryDecomposition (G : Type*) [CommGroup G] [Finite G] :
    (∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) ≃* G :=
  MulEquiv.ofBijective (primaryDecompositionHom G) (by
    classical
    let _ := Fintype.ofFinite G
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rw [primaryDecompositionHom]
      apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
      apply Subgroup.independent_of_coprime_order (primaryComponents_pairwise_commute G)
      rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hq' := Nat.prime_of_mem_primeFactors hq
      rw [← Nat.card_eq_fintype_card, card_primaryComponent G hp',
        ← Nat.card_eq_fintype_card, card_primaryComponent G hq']
      exact ((Nat.coprime_primes hp' hq').mpr (by simpa using hpq)).pow _ _
    · simp only [← Nat.card_eq_fintype_card]
      calc
        Nat.card (∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1)
          = ∏ p : (Nat.card G).primeFactors, Nat.card (CommGroup.primaryComponent G p.1) :=
            Nat.card_pi
        _ = ∏ p : (Nat.card G).primeFactors, p.1 ^ (Nat.card G).factorization p.1 := by
            congr 1 with p
            exact card_primaryComponent G (Nat.prime_of_mem_primeFactors p.2)
        _ = ∏ p ∈ (Nat.card G).primeFactors, p ^ (Nat.card G).factorization p :=
            Finset.prod_finset_coe (fun p ↦ p ^ (Nat.card G).factorization p) _
        _ = (Nat.card G).factorization.prod (· ^ ·) := rfl
        _ = Nat.card G := Nat.prod_factorization_pow_eq_self Nat.card_pos.ne')

/-- The canonical primary decomposition maps a tuple of $p$-components to their product in $G$. -/
@[simp]
theorem primaryDecomposition_apply {G : Type*} [CommGroup G] [Finite G]
    (x : ∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) :
    primaryDecomposition G x = ∏ p : (Nat.card G).primeFactors, (x p : G) := by
  rw [primaryDecomposition, MulEquiv.ofBijective_apply, primaryDecompositionHom,
    Subgroup.noncommPiCoprod_apply, Finset.noncommProd_eq_prod]

/-- Evaluating `primaryDecomposition G` on a single primary-component coordinate `MulSingle p x`
yields `(x : G)`. -/
theorem primaryDecomposition_mulSingle {G : Type*} [CommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) (x : CommGroup.primaryComponent G p.1) :
    primaryDecomposition G (Pi.mulSingle p x) = (x : G) := by
  rw [primaryDecomposition_apply, Finset.prod_eq_single p]
  · simp
  · intro q _ hqp
    simp [Pi.mulSingle_eq_of_ne hqp]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- Inverse evaluation of `primaryDecomposition G` on a primary element `(x : G)` yields
`Pi.mulSingle p x`. -/
@[simp]
theorem primaryDecomposition_symm_coe {G : Type*} [CommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) (x : CommGroup.primaryComponent G p.1) :
    (primaryDecomposition G).symm (x : G) = Pi.mulSingle p x :=
  (primaryDecomposition G).symm_apply_eq.mpr (primaryDecomposition_mulSingle p x).symm

/-- **Theorem 3.1 (Unique Element Decomposition)**: every element $g \in G$ of a finite abelian
group decomposes uniquely as the product $\prod_{p \mid |G|} x_p$ of its $p$-primary components
$x_p \in G_p$. -/
theorem existsUnique_primaryComponent_prod {G : Type*} [CommGroup G] [Finite G] (g : G) :
    ∃! x : ∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1,
      (∏ p : (Nat.card G).primeFactors, (x p : G)) = g := by
  refine ⟨(primaryDecomposition G).symm g, ?_, fun x hx ↦ ?_⟩
  · dsimp only
    rw [← primaryDecomposition_apply, MulEquiv.apply_symm_apply]
  · apply (primaryDecomposition G).injective
    rw [primaryDecomposition_apply, hx, MulEquiv.apply_symm_apply]

/-- The internal join of the Sylow $p$-subgroups $G_p$ over all prime factors $p \mid |G|$ is the
entire finite abelian group $G$. -/
theorem iSup_primaryComponent_primeFactors_eq_top (G : Type*) [CommGroup G] [Finite G] :
    (⨆ p ∈ (Nat.card G).primeFactors, CommGroup.primaryComponent G p) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨x, hx, -⟩ := existsUnique_primaryComponent_prod g
  rw [← hx]
  refine Subgroup.prod_mem _ fun p _ ↦ ?_
  exact Subgroup.mem_iSup_of_mem p.1 (Subgroup.mem_iSup_of_mem p.2 (x p).2)

/-- The $m$-primary subgroup $G_m = \bigoplus_{p \mid m} G_p$ of an abelian group $G$, defined as
the internal direct sum (join) of the primary components $G_p$ over all prime divisors $p$ of
$m$. -/
def mPrimarySubgroup (G : Type*) [CommGroup G] (m : ℕ) : Subgroup G :=
  ⨆ p ∈ m.primeFactors, CommGroup.primaryComponent G p

/-- Definitional unfolding of `mPrimarySubgroup`. -/
theorem mPrimarySubgroup_def (G : Type*) [CommGroup G] (m : ℕ) :
    mPrimarySubgroup G m = ⨆ p ∈ m.primeFactors, CommGroup.primaryComponent G p := (rfl)

/-- For any prime factor $p \in m.\mathrm{primeFactors}$, the $p$-primary component $G_p$ is
contained in $G_m$. -/
theorem primaryComponent_le_mPrimarySubgroup {G : Type*} [CommGroup G] {m p : ℕ}
    (hp : p ∈ m.primeFactors) :
    CommGroup.primaryComponent G p ≤ mPrimarySubgroup G m :=
  le_iSup₂_of_le p hp le_rfl

/-- An element $g \in G$ of a finite abelian group lies in $G_m = \bigoplus_{p \mid m} G_p$ if and
only if every prime divisor of $\mathrm{orderOf}(g)$ belongs to $m.\mathrm{primeFactors}$. -/
theorem mem_mPrimarySubgroup_iff {G : Type*} [CommGroup G] [Finite G] {m : ℕ} {g : G} :
    g ∈ mPrimarySubgroup G m ↔ (orderOf g).primeFactors ⊆ m.primeFactors := by
  let S : Subgroup G :=
    { carrier := {x : G | (orderOf x).primeFactors ⊆ m.primeFactors}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        have hpow : (x * y) ^ (orderOf x * orderOf y) = 1 := by
          rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
            mul_comm (orderOf x), pow_mul, pow_orderOf_eq_one, one_pow]
        have hdvd : orderOf (x * y) ∣ orderOf x * orderOf y :=
          orderOf_dvd_of_pow_eq_one hpow
        have hpos : orderOf x * orderOf y ≠ 0 :=
          mul_ne_zero (orderOf_pos x).ne' (orderOf_pos y).ne'
        intro p hp
        have hp' := Nat.primeFactors_mono hdvd hpos hp
        rw [Nat.primeFactors_mul (orderOf_pos x).ne' (orderOf_pos y).ne', Finset.mem_union] at hp'
        exact hp'.elim (fun h ↦ hx h) (fun h ↦ hy h)
      inv_mem' := by
        intro x hx
        simpa [orderOf_inv] using hx }
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hle : mPrimarySubgroup G m ≤ S := by
      refine iSup₂_le fun p hp x hx ↦ ?_
      obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hx
      have hdvd : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
      intro q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hqp : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq_prime (Nat.prime_of_mem_primeFactors hp)).mp
          (hq_prime.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hq).trans hdvd))
      rwa [hqp]
    exact hle hg
  · have hdecomp : g ∈ ⨆ p ∈ (orderOf g).primeFactors, CommGroup.primaryComponent G p := by
      let H := Subgroup.zpowers g
      have hH_card : Nat.card H = orderOf g := Nat.card_zpowers g
      have hgH : (⟨g, Subgroup.mem_zpowers g⟩ : H) ∈ (⊤ : Subgroup H) := Subgroup.mem_top _
      rw [← iSup_primaryComponent_primeFactors_eq_top H, hH_card] at hgH
      have hmap :
          Subgroup.map H.subtype
            (⨆ p ∈ (orderOf g).primeFactors, CommGroup.primaryComponent H p) ≤
            ⨆ p ∈ (orderOf g).primeFactors, CommGroup.primaryComponent G p := by
        rw [Subgroup.map_iSup]
        refine iSup_le fun p ↦ ?_
        rw [Subgroup.map_iSup]
        refine iSup_le fun hp ↦ le_iSup₂_of_le p hp ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hy
        exact CommGroup.mem_primaryComponent.mpr ⟨k, congrArg Subtype.val hk⟩
      exact hmap ⟨⟨g, Subgroup.mem_zpowers g⟩, hgH, rfl⟩
    have hmono :
        (⨆ p ∈ (orderOf g).primeFactors, CommGroup.primaryComponent G p) ≤
          mPrimarySubgroup G m :=
      iSup₂_le fun p hp ↦ primaryComponent_le_mPrimarySubgroup (hg hp)
    exact hmono hdecomp

/-- In a subgroup $H \le G$ of finite order $m$, the order of every element $x \in H$ divides
$m$. -/
theorem orderOf_dvd_of_mem_of_card_eq {G : Type*} [CommGroup G] {H : Subgroup G} {m : ℕ}
    (hH : Nat.card H = m) {x : G} (hx : x ∈ H) :
    orderOf x ∣ m := by
  rw [← hH]
  exact Subgroup.orderOf_dvd_natCard H hx

/-- **Corollary 3.1**: let $H \le G$ be a subgroup of order $m$ in a finite
abelian group $G$. Then $H \subseteq G_m = \bigoplus_{p \mid m} G_p$. -/
theorem le_mPrimarySubgroup_of_card_eq {G : Type*} [CommGroup G] [Finite G] {H : Subgroup G}
    {m : ℕ} (hH : Nat.card H = m) :
    H ≤ mPrimarySubgroup G m := by
  have hm_ne : m ≠ 0 := by
    rw [← hH]
    exact Nat.card_pos.ne'
  intro x hx
  rw [mem_mPrimarySubgroup_iff]
  exact Nat.primeFactors_mono (orderOf_dvd_of_mem_of_card_eq hH hx) hm_ne

/-- The order of $G_m = \bigoplus_{p \mid m} G_p$ in a finite abelian group $G$ is
$\prod_{p \in m.\mathrm{primeFactors}} p^{v_p(|G|)}$. -/
theorem card_mPrimarySubgroup (G : Type*) [CommGroup G] [Finite G] (m : ℕ) :
    Nat.card (mPrimarySubgroup G m) =
      ∏ p ∈ m.primeFactors, p ^ (Nat.card G).factorization p := by
  classical
  let _ := Fintype.ofFinite G
  have hcomm : Pairwise fun p q : m.primeFactors ↦
      ∀ x y : G, x ∈ CommGroup.primaryComponent G p.1 →
        y ∈ CommGroup.primaryComponent G q.1 → Commute x y :=
    fun _ _ _ x y _ _ ↦ Commute.all x y
  let φ : (∀ p : m.primeFactors, CommGroup.primaryComponent G p.1) →* G :=
    Subgroup.noncommPiCoprod hcomm
  have hφ_inj : Function.Injective φ := by
    apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
    apply Subgroup.independent_of_coprime_order hcomm
    rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    rw [← Nat.card_eq_fintype_card, card_primaryComponent G hp',
      ← Nat.card_eq_fintype_card, card_primaryComponent G hq']
    exact ((Nat.coprime_primes hp' hq').mpr (by simpa using hpq)).pow _ _
  have hφ_range : φ.range = mPrimarySubgroup G m := by
    dsimp only [φ]
    rw [Subgroup.noncommPiCoprod_range, mPrimarySubgroup, iSup_subtype]
  have e : (∀ p : m.primeFactors, CommGroup.primaryComponent G p.1) ≃* mPrimarySubgroup G m :=
    (MulEquiv.ofBijective φ.rangeRestrict
      ⟨φ.rangeRestrict_injective_iff.mpr hφ_inj, φ.rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hφ_range)
  calc
    Nat.card (mPrimarySubgroup G m)
      = Nat.card (∀ p : m.primeFactors, CommGroup.primaryComponent G p.1) :=
        Nat.card_congr e.symm.toEquiv
    _ = ∏ p : m.primeFactors, Nat.card (CommGroup.primaryComponent G p.1) :=
        Nat.card_pi
    _ = ∏ p : m.primeFactors, p.1 ^ (Nat.card G).factorization p.1 := by
        congr 1 with p
        exact card_primaryComponent G (Nat.prime_of_mem_primeFactors p.2)
    _ = ∏ p ∈ m.primeFactors, p ^ (Nat.card G).factorization p :=
        Finset.prod_finset_coe (fun p ↦ p ^ (Nat.card G).factorization p) _

/-- When $m$ divides $|G|$, $m$ divides $|G_m|$. -/
theorem dvd_card_mPrimarySubgroup {G : Type*} [CommGroup G] [Finite G] {m : ℕ}
    (hm_dvd : m ∣ Nat.card G) :
    m ∣ Nat.card (mPrimarySubgroup G m) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd Nat.card_pos
  rw [card_mPrimarySubgroup G m]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
  change (∏ p ∈ m.primeFactors, p ^ m.factorization p) ∣
    ∏ p ∈ m.primeFactors, p ^ (Nat.card G).factorization p
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p ?_
  exact (Nat.factorization_le_iff_dvd hm_pos.ne' Nat.card_pos.ne').mpr hm_dvd p

private noncomputable def filterMPrimary (G : Type*) [CommGroup G] (m : ℕ) :
    (∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) →*
      (∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) where
  toFun x p := by
    classical
    exact if p.1 ∈ m.primeFactors then x p else 1
  map_one' := by
    classical
    funext p
    split_ifs <;> rfl
  map_mul' x y := by
    classical
    funext p
    by_cases hp : p.1 ∈ m.primeFactors <;>
      simp only [hp, ↓reduceIte, Pi.mul_apply, mul_one]

/-- Canonical $m$-primary projection endomorphism $\pi_m : G \to^* G$ of a finite abelian group $G$
onto $G_m = \bigoplus_{p \mid m} G_p$, obtained by retaining all $p$-primary components of $g \in G$
for primes $p \mid m$ and projecting $p$-primary components for $p \nmid m$ to $1$. -/
noncomputable def mPrimaryProjection (G : Type*) [CommGroup G] [Finite G] (m : ℕ) : G →* G :=
  (primaryDecomposition G).toMonoidHom.comp
    ((filterMPrimary G m).comp (primaryDecomposition G).symm.toMonoidHom)

variable {G : Type*} [CommGroup G] [Finite G]

/-- For every $g \in G$, $\pi_m(g)$ lies in $G_m$. -/
theorem mPrimaryProjection_mem (m : ℕ) (g : G) :
    mPrimaryProjection G m g ∈ mPrimarySubgroup G m := by
  classical
  change primaryDecomposition G (filterMPrimary G m ((primaryDecomposition G).symm g)) ∈
    mPrimarySubgroup G m
  rw [primaryDecomposition_apply]
  refine Subgroup.prod_mem _ fun p _ ↦ ?_
  dsimp only [filterMPrimary, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with hp
  · exact primaryComponent_le_mPrimarySubgroup hp (((primaryDecomposition G).symm g) p).2
  · exact Subgroup.one_mem _

/-- The $m$-primary projection $\pi_m$ fixes every element of $G_m$. -/
theorem mPrimaryProjection_eq_self_of_mem {m : ℕ} {g : G} (hg : g ∈ mPrimarySubgroup G m) :
    mPrimaryProjection G m g = g := by
  have hle : mPrimarySubgroup G m ≤ (mPrimaryProjection G m).eqLocus (MonoidHom.id G) := by
    refine iSup₂_le fun p hp x hx ↦ ?_
    change mPrimaryProjection G m x = x
    by_cases hpd : p ∣ Nat.card G
    · classical
      have hpG : p ∈ (Nat.card G).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, Nat.card_pos.ne'⟩
      let p' : (Nat.card G).primeFactors := ⟨p, hpG⟩
      have hsymm := primaryDecomposition_symm_coe (G := G) p' ⟨x, hx⟩
      have hfilt : filterMPrimary G m (Pi.mulSingle p' ⟨x, hx⟩) = Pi.mulSingle p' ⟨x, hx⟩ := by
        ext q
        dsimp only [filterMPrimary, MonoidHom.coe_mk, OneHom.coe_mk]
        by_cases hqp : q = p'
        · subst hqp
          simp [p', hp]
        · simp [Pi.mulSingle_eq_of_ne hqp]
      change primaryDecomposition G (filterMPrimary G m ((primaryDecomposition G).symm x)) = x
      rw [hsymm, hfilt, primaryDecomposition_mulSingle]
    · have hbot := primaryComponent_eq_bot_of_not_dvd (G := G)
        (Nat.prime_of_mem_primeFactors hp) hpd
      rw [hbot, Subgroup.mem_bot] at hx
      rw [hx, map_one]
  exact hle hg

/-- For every $g \in G$, its $m$-primary projection $\pi_m(g)$ lies in the cyclic subgroup
$\langle g \rangle$ generated by $g$. -/
theorem mPrimaryProjection_mem_zpowers (m : ℕ) (g : G) :
    mPrimaryProjection G m g ∈ Subgroup.zpowers g := by
  classical
  let H := Subgroup.zpowers g
  have hcomm : ∀ x : H, (mPrimaryProjection H m x : G) = mPrimaryProjection G m (x : G) := by
    intro x
    have hx_top : x ∈ (⊤ : Subgroup H) := Subgroup.mem_top _
    rw [← iSup_primaryComponent_primeFactors_eq_top H] at hx_top
    let K : Subgroup H :=
      (H.subtype.comp (mPrimaryProjection H m)).eqLocus ((mPrimaryProjection G m).comp H.subtype)
    have hKle : (⨆ p ∈ (Nat.card H).primeFactors, CommGroup.primaryComponent H p) ≤ K := by
      refine iSup₂_le fun p hp y hy ↦ ?_
      change (mPrimaryProjection H m y : G) = mPrimaryProjection G m (y : G)
      have hyG : (y : G) ∈ CommGroup.primaryComponent G p := by
        obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hy
        exact CommGroup.mem_primaryComponent.mpr ⟨k, congrArg Subtype.val hk⟩
      by_cases hpm : p ∈ m.primeFactors
      · have hyH_m : y ∈ mPrimarySubgroup H m := primaryComponent_le_mPrimarySubgroup hpm hy
        have hyG_m : (y : G) ∈ mPrimarySubgroup G m := primaryComponent_le_mPrimarySubgroup hpm hyG
        rw [mPrimaryProjection_eq_self_of_mem hyH_m, mPrimaryProjection_eq_self_of_mem hyG_m]
      · have hzeroH : mPrimaryProjection H m y = 1 := by
          let p' : (Nat.card H).primeFactors := ⟨p, hp⟩
          have hsymm := primaryDecomposition_symm_coe (G := H) p' ⟨y, hy⟩
          have hfilt : filterMPrimary H m (Pi.mulSingle p' ⟨y, hy⟩) = 1 := by
            ext q
            dsimp only [filterMPrimary, MonoidHom.coe_mk, OneHom.coe_mk]
            by_cases hqp : q = p'
            · subst hqp
              simp [p', hpm]
            · simp [Pi.mulSingle_eq_of_ne hqp]
          change primaryDecomposition H (filterMPrimary H m ((primaryDecomposition H).symm y)) = 1
          rw [hsymm, hfilt, map_one]
        have hzeroG : mPrimaryProjection G m (y : G) = 1 := by
          by_cases hpd : p ∣ Nat.card G
          · have hpG : p ∈ (Nat.card G).primeFactors :=
              Nat.mem_primeFactors.mpr
                ⟨Nat.prime_of_mem_primeFactors hp, hpd, Nat.card_pos.ne'⟩
            let p' : (Nat.card G).primeFactors := ⟨p, hpG⟩
            have hsymm := primaryDecomposition_symm_coe (G := G) p' ⟨(y : G), hyG⟩
            have hfilt : filterMPrimary G m (Pi.mulSingle p' ⟨(y : G), hyG⟩) = 1 := by
              ext q
              dsimp only [filterMPrimary, MonoidHom.coe_mk, OneHom.coe_mk]
              by_cases hqp : q = p'
              · subst hqp
                simp [p', hpm]
              · simp [Pi.mulSingle_eq_of_ne hqp]
            change primaryDecomposition G
              (filterMPrimary G m ((primaryDecomposition G).symm (y : G))) = 1
            rw [hsymm, hfilt, map_one]
          · have hbot := primaryComponent_eq_bot_of_not_dvd (G := G)
              (Nat.prime_of_mem_primeFactors hp) hpd
            rw [hbot, Subgroup.mem_bot] at hyG
            rw [hyG, map_one]
        rw [hzeroH, hzeroG, Subgroup.coe_one]
    exact hKle hx_top
  rw [← hcomm ⟨g, Subgroup.mem_zpowers g⟩]
  exact (mPrimaryProjection H m ⟨g, Subgroup.mem_zpowers g⟩).2

end PrimaryDecompositionFinite

/-! ### 3. Section 3.2: Justification of the Removal Step -/

section RemovalStep

variable {G : Type*} [Group G]

/-- **Lemma 3.1** (`\label{coprimelemma}`, cardinality form): if $a \in G$ satisfies
$\gcd(|a|, m) = 1$, then for every subgroup $H \le G$ of order $m$, the intersection
$\langle a \rangle \cap H$ has order $1$. -/
theorem card_zpowers_inf_eq_one_of_coprime {a : G} {H : Subgroup G} {m : ℕ}
    (hH : Nat.card H = m) (hcop : Nat.Coprime (orderOf a) m) :
    Nat.card ↥(Subgroup.zpowers a ⊓ H) = 1 := by
  have hdvd_a : Nat.card ↥(Subgroup.zpowers a ⊓ H) ∣ orderOf a := by
    rw [← Nat.card_zpowers a]
    exact Subgroup.card_dvd_of_le inf_le_left
  have hdvd_m : Nat.card ↥(Subgroup.zpowers a ⊓ H) ∣ m := by
    rw [← hH]
    exact Subgroup.card_dvd_of_le inf_le_right
  exact Nat.eq_one_of_dvd_coprimes hcop hdvd_a hdvd_m

/-- **Lemma 3.1** (`\label{coprimelemma}`, subgroup intersection form): if $a \in G$ satisfies
$\gcd(|a|, m) = 1$, then for every subgroup $H \le G$ of order $m$,
$\langle a \rangle \cap H = \{e\}$. -/
theorem zpowers_inf_eq_bot_of_coprime {a : G} {H : Subgroup G} {m : ℕ}
    (hH : Nat.card H = m) (hcop : Nat.Coprime (orderOf a) m) :
    Subgroup.zpowers a ⊓ H = ⊥ :=
  Subgroup.card_eq_one.mp (card_zpowers_inf_eq_one_of_coprime hH hcop)

/-- **Lemma 3.1** (`\label{coprimelemma}`, elementwise form): if $a \in G$ satisfies
$\gcd(|a|, m) = 1$, then no subgroup $H \le G$ of order $m$ contains any nontrivial element of
$\langle a \rangle$. -/
theorem eq_one_of_mem_zpowers_of_mem_of_coprime {a x : G} {H : Subgroup G} {m : ℕ}
    (hH : Nat.card H = m) (hcop : Nat.Coprime (orderOf a) m)
    (hxa : x ∈ Subgroup.zpowers a) (hxH : x ∈ H) :
    x = 1 := by
  have hmem : x ∈ (⊥ : Subgroup G) := by
    rw [← zpowers_inf_eq_bot_of_coprime hH hcop]
    exact ⟨hxa, hxH⟩
  rwa [Subgroup.mem_bot] at hmem

end RemovalStep

end Papers.arxiv_2503_11238

end
