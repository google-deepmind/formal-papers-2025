module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   many normalizers", arXiv:2503.22966, https://arxiv.org/abs/2503.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Dense Normalizers, ZM-Groups, and Calhoun's Subgroup Lattice Bijection

This module formalizes the foundational definitions and structural results from Section 1 of
Marius Tărnăuceanu's *"Finite groups with many normalizers"* (`arXiv:2503.22966`):

1. **Dense subgroups and dense normalizers**:
   - `HasDenseSubgroups G X`: every non-maximal strict inclusion `H < K` of subgroups admits an
     intermediate subgroup `S` satisfying `X S`.
   - `normalizerSet G`: the set $N_G = \{N_G(H) \mid H \in L(G)\}$ of subgroup normalizers in $G$,
     together with `top_mem_normalizerSet`, `one_le_natCard_normalizerSet`, and the strict
     inequality $|N_G| < |L(G)|$ for nontrivial finite groups
     (`natCard_normalizerSet_lt_natCard_subgroup_of_nontrivial`,
     `natCard_normalizerSet_eq_natCard_subgroup_iff`).
   - `HasDenseNormalizers G`: density of `normalizerSet G` in the subgroup lattice of $G$, and
     invariance across group isomorphisms (`MulEquiv.hasDenseNormalizers_iff`).
2. **ZM-groups and split metacyclic presentation $\mathrm{ZM}(m, n, r)$**:
   - `IsZMGroup G`: finite non-abelian Z-groups, with isomorphism invariance
     (`IsZMGroup.of_mulEquiv`, `MulEquiv.isZMGroup_iff`).
   - `ZMGroup m n r hn hr`: concrete realization of
     $\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1,\, b^{-1} a b = a^r \rangle$ on
     `SplitMetacyclicGroup`, with generators `ZMGroup.a` and `ZMGroup.b`, order formulas
     `ZMGroup.nat_card`, `ZMGroup.orderOf_a`, `ZMGroup.orderOf_b`, conjugation relation
     `ZMGroup.b_inv_mul_a_mul_b`, and center formula `ZMGroup.center_eq_zpowers`.
3. **Calhoun's subgroup lattice bijection**:
   - `CalhounTriple m n r`: admissible triples $(m_1, n_1, s)$ with $m_1 \mid m$, $n_1 \mid n$,
     $s < m_1$, and $m_1 \mid s \frac{r^n - 1}{r^{n_1} - 1}$.
   - `ZMGroup.subgroupOfTriple`, `ZMGroup.mem_subgroupOfTriple_iff`,
     `ZMGroup.subgroupOfTriple_eq_biUnion`, `ZMGroup.natCard_subgroupOfTriple`, and
     `ZMGroup.calhounSubgroupEquiv`: explicit bijection between `CalhounTriple m n r` and
     `Subgroup (ZMGroup m n r hn hr)`.
4. **Classification of ZM-groups**:
   - `IsZMGroup.exists_mulEquiv_zmGroup`: every ZM-group is isomorphic to $\mathrm{ZM}(m, n, r)$
     for parameters satisfying $1 < m$, $1 < n$, $r \not\equiv 1 \pmod m$, $\gcd(m, n) = 1$,
     $\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$.

## Main declarations

* `HasDenseSubgroups`, `normalizerSet`, `HasDenseNormalizers`,
  `natCard_normalizerSet_lt_natCard_subgroup_of_nontrivial`,
  `natCard_normalizerSet_eq_natCard_subgroup_iff`: subgroup density and normalizer-set
  cardinality bounds.
* `IsZMGroup`, `zmUnit`, `ZMGroup`, `ZMGroup.a`, `ZMGroup.b`, `ZMGroup.nat_card`,
  `ZMGroup.orderOf_a`, `ZMGroup.orderOf_b`, `ZMGroup.b_inv_mul_a_mul_b`,
  `ZMGroup.center_eq_zpowers`: ZM-groups and their metacyclic presentations.
* `CalhounTriple`, `ZMGroup.subgroupOfTriple`, `ZMGroup.mem_subgroupOfTriple_iff`,
  `ZMGroup.subgroupOfTriple_eq_biUnion`, `ZMGroup.natCard_subgroupOfTriple`,
  `ZMGroup.calhounSubgroupEquiv`: Calhoun's classification of subgroups of $\mathrm{ZM}(m, n, r)$.
* `IsZMGroup.exists_mulEquiv_zmGroup`: structural classification of ZM-groups.

## Source correspondence

* `main.tex`, Section 1 (`Introduction`):
  - Dense $\mathcal{X}$-subgroups and dense normalizers: `HasDenseSubgroups`, `normalizerSet`,
    `HasDenseNormalizers`.
  - Remark on $|N_G| = |L(G)| \iff |G| = 1$:
    `natCard_normalizerSet_lt_natCard_subgroup_of_nontrivial`,
    `natCard_normalizerSet_eq_natCard_subgroup_iff`.
  - ZM-groups and presentation $\mathrm{ZM}(m, n, r)$: `IsZMGroup`, `ZMGroup`, `ZMGroup.a`,
    `ZMGroup.b`, `ZMGroup.nat_card`, `ZMGroup.center_eq_zpowers`.
  - Calhoun's subgroup bijection and subgroup order formula: `CalhounTriple`,
    `ZMGroup.subgroupOfTriple`, `ZMGroup.subgroupOfTriple_eq_biUnion`,
    `ZMGroup.natCard_subgroupOfTriple`, `ZMGroup.calhounSubgroupEquiv`.
  - Classification of ZM-groups: `IsZMGroup.exists_mulEquiv_zmGroup`.

## Formalization notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2503_22966

/-! ### 1. Dense Subgroups and Dense Normalizers -/

section DenseNormalizers

/-- A group `G` has **dense `X`-subgroups** if every non-maximal strict inclusion `H < K` of
subgroups admits an intermediate subgroup `S` satisfying `X S`. -/
@[expose] def HasDenseSubgroups (G : Type*) [Group G] (X : Subgroup G → Prop) : Prop :=
  ∀ H K : Subgroup G, H < K → ¬ CovBy H K → ∃ S : Subgroup G, X S ∧ H < S ∧ S < K

/-- Unfolding equation for `HasDenseSubgroups`. -/
theorem hasDenseSubgroups_def (G : Type*) [Group G] (X : Subgroup G → Prop) :
    HasDenseSubgroups G X =
      ∀ H K : Subgroup G, H < K → ¬ CovBy H K → ∃ S : Subgroup G, X S ∧ H < S ∧ S < K :=
  rfl

/-- Logical equivalence unfolding `HasDenseSubgroups`. -/
@[grind =]
theorem hasDenseSubgroups_iff (G : Type*) [Group G] (X : Subgroup G → Prop) :
    HasDenseSubgroups G X ↔
      ∀ H K : Subgroup G, H < K → ¬ CovBy H K → ∃ S : Subgroup G, X S ∧ H < S ∧ S < K :=
  Iff.rfl

/-- Equivalence between non-maximality (`H < K ∧ ¬ CovBy H K`) and existence of a strictly
intermediate subgroup in `HasDenseSubgroups`. -/
theorem hasDenseSubgroups_iff_exists_lt_lt (G : Type*) [Group G] (X : Subgroup G → Prop) :
    HasDenseSubgroups G X ↔
      ∀ H K : Subgroup G, (∃ M : Subgroup G, H < M ∧ M < K) →
        ∃ S : Subgroup G, X S ∧ H < S ∧ S < K := by
  rw [hasDenseSubgroups_iff]
  constructor
  · intro h H K ⟨M, hHM, hMK⟩
    exact h H K (hHM.trans hMK) (fun hcov ↦ hcov.2 hHM hMK)
  · intro h H K hHK hncov
    exact h H K ((not_covBy_iff hHK).mp hncov)

/-- The set $N_G = \{N_G(H) \mid H \le G\}$ of subgroup normalizers in `G`. -/
@[expose] def normalizerSet (G : Type*) [Group G] : Set (Subgroup G) :=
  Set.range (fun H : Subgroup G ↦ Subgroup.normalizer (H : Set G))

/-- Unfolding equation for `normalizerSet`. -/
theorem normalizerSet_def (G : Type*) [Group G] :
    normalizerSet G = Set.range (fun H : Subgroup G ↦ Subgroup.normalizer (H : Set G)) :=
  rfl

/-- Membership characterization for `normalizerSet`. -/
@[simp, grind =]
theorem mem_normalizerSet_iff (G : Type*) [Group G] (K : Subgroup G) :
    K ∈ normalizerSet G ↔ ∃ H : Subgroup G, Subgroup.normalizer (H : Set G) = K :=
  Iff.rfl

/-- The top subgroup `⊤` always belongs to `normalizerSet G` (as `N_G(⊤) = ⊤`). -/
theorem top_mem_normalizerSet (G : Type*) [Group G] : (⊤ : Subgroup G) ∈ normalizerSet G :=
  ⟨⊤, Subgroup.normalizer_eq_top_iff.mpr inferInstance⟩

/-- In a nontrivial group `G`, the trivial subgroup `⊥` is never a normalizer. -/
theorem bot_notMem_normalizerSet (G : Type*) [Group G] [Nontrivial G] :
    (⊥ : Subgroup G) ∉ normalizerSet G := by
  rintro ⟨H, hH⟩
  have hle : H ≤ ⊥ := hH ▸ Subgroup.le_normalizer
  obtain rfl : H = ⊥ := le_bot_iff.mp hle
  have htop : Subgroup.normalizer ((⊥ : Subgroup G) : Set G) = ⊤ :=
    Subgroup.normalizer_eq_top_iff.mpr inferInstance
  exact top_ne_bot (htop.symm.trans hH)

/-- Every finite group has at least one subgroup normalizer (`⊤ ∈ normalizerSet G`). -/
theorem one_le_natCard_normalizerSet (G : Type*) [Group G] [Finite G] :
    1 ≤ Nat.card (normalizerSet G) := by
  have : Nonempty (normalizerSet G) := ⟨⟨⊤, top_mem_normalizerSet G⟩⟩
  exact Nat.card_pos

/-- A group `G` has **dense normalizers** if every non-maximal strict inclusion `H < K` of
subgroups contains the normalizer of some subgroup of `G`. -/
@[expose] def HasDenseNormalizers (G : Type*) [Group G] : Prop :=
  HasDenseSubgroups G (· ∈ normalizerSet G)

/-- Unfolding equation for `HasDenseNormalizers`. -/
theorem hasDenseNormalizers_def (G : Type*) [Group G] :
    HasDenseNormalizers G = HasDenseSubgroups G (· ∈ normalizerSet G) :=
  rfl

/-- Logical equivalence unfolding `HasDenseNormalizers`. -/
@[grind =]
theorem hasDenseNormalizers_iff (G : Type*) [Group G] :
    HasDenseNormalizers G ↔
      ∀ H K : Subgroup G, H < K → ¬ CovBy H K →
        ∃ S : Subgroup G, S ∈ normalizerSet G ∧ H < S ∧ S < K :=
  Iff.rfl

/-- Characterization of `HasDenseNormalizers` in terms of intermediate subgroups and explicit
normalizers `Subgroup.normalizer (L : Set G)`. -/
theorem hasDenseNormalizers_iff_exists_normalizer (G : Type*) [Group G] :
    HasDenseNormalizers G ↔
      ∀ H K : Subgroup G, (∃ M : Subgroup G, H < M ∧ M < K) →
        ∃ L : Subgroup G,
          H < Subgroup.normalizer (L : Set G) ∧ Subgroup.normalizer (L : Set G) < K := by
  rw [hasDenseNormalizers_def, hasDenseSubgroups_iff_exists_lt_lt]
  constructor
  · intro h H K hM
    obtain ⟨S, ⟨L, rfl⟩, hHS, hSK⟩ := h H K hM
    exact ⟨L, hHS, hSK⟩
  · intro h H K hM
    obtain ⟨L, hHL, hLK⟩ := h H K hM
    exact ⟨Subgroup.normalizer (L : Set G), ⟨L, rfl⟩, hHL, hLK⟩

private lemma normalizer_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (L : Subgroup G) :
    Subgroup.normalizer (L.map e.toMonoidHom : Set H) =
      (Subgroup.normalizer (L : Set G)).map e.toMonoidHom := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨x, Subgroup.mem_normalizer_iff.mpr fun g ↦ ?_, rfl⟩
    have h := hx (e g)
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, ← map_inv, ← map_mul] at h
    exact h
  · rintro ⟨x', hx', hxx'⟩ h
    obtain ⟨g, rfl⟩ := e.surjective h
    have hx'' : x' = x := e.injective hxx'
    subst hx''
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, ← map_inv, ← map_mul]
    exact Subgroup.mem_normalizer_iff.mp hx' g

private lemma subgroup_map_lt_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (A B : Subgroup G) : A.map e.toMonoidHom < B.map e.toMonoidHom ↔ A < B := by
  simp only [lt_iff_le_not_ge, Subgroup.map_le_iff_le_comap]
  have hle : ∀ X Y : Subgroup G, X ≤ (Y.map e.toMonoidHom).comap e.toMonoidHom ↔ X ≤ Y := by
    intro X Y
    constructor <;> intro h x hx
    · obtain ⟨y, hy, hyx⟩ := h hx
      exact e.injective hyx ▸ hy
    · exact ⟨x, h hx, rfl⟩
  rw [hle A B, hle B A]

/-- Group isomorphisms preserve `HasDenseNormalizers`. -/
theorem MulEquiv.hasDenseNormalizers_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasDenseNormalizers G ↔ HasDenseNormalizers H := by
  rw [hasDenseNormalizers_iff_exists_normalizer, hasDenseNormalizers_iff_exists_normalizer]
  have hmap₁ : ∀ K : Subgroup G, (K.map e.toMonoidHom).map e.symm.toMonoidHom = K :=
    fun K ↦ by ext x; simp
  have hmap₂ : ∀ K : Subgroup H, (K.map e.symm.toMonoidHom).map e.toMonoidHom = K :=
    fun K ↦ by ext y; simp
  constructor
  · intro hG A B ⟨M, hAM, hMB⟩
    obtain ⟨L, hAL, hLB⟩ := hG (A.map e.symm.toMonoidHom) (B.map e.symm.toMonoidHom)
      ⟨M.map e.symm.toMonoidHom, (subgroup_map_lt_iff e.symm A M).mpr hAM,
        (subgroup_map_lt_iff e.symm M B).mpr hMB⟩
    refine ⟨L.map e.toMonoidHom, ?_, ?_⟩
    · rw [normalizer_map_mulEquiv, ← subgroup_map_lt_iff e.symm, hmap₁]
      exact hAL
    · rw [normalizer_map_mulEquiv, ← subgroup_map_lt_iff e.symm, hmap₁]
      exact hLB
  · intro hH A B ⟨M, hAM, hMB⟩
    obtain ⟨L, hAL, hLB⟩ := hH (A.map e.toMonoidHom) (B.map e.toMonoidHom)
      ⟨M.map e.toMonoidHom, (subgroup_map_lt_iff e A M).mpr hAM,
        (subgroup_map_lt_iff e M B).mpr hMB⟩
    refine ⟨L.map e.symm.toMonoidHom, ?_, ?_⟩
    · rw [normalizer_map_mulEquiv, ← subgroup_map_lt_iff e, hmap₂]
      exact hAL
    · rw [normalizer_map_mulEquiv, ← subgroup_map_lt_iff e, hmap₂]
      exact hLB

/-- For a nontrivial finite group `G`, strictly fewer than all subgroups are normalizers. -/
theorem natCard_normalizerSet_lt_natCard_subgroup_of_nontrivial
    (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    Nat.card (normalizerSet G) < Nat.card (Subgroup G) := by
  classical
  have : Finite (Subgroup G) := inferInstance
  let _ := Fintype.ofFinite (Subgroup G)
  let _ := Fintype.ofFinite (normalizerSet G)
  have hnotMem : (⊥ : Subgroup G) ∉ Set.range (Subtype.val : normalizerSet G → Subgroup G) := by
    rintro ⟨⟨S, hS⟩, rfl⟩
    exact bot_notMem_normalizerSet G hS
  have h1 : Fintype.card (normalizerSet G) < Fintype.card (Subgroup G) :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective hnotMem
  simpa only [Nat.card_eq_fintype_card] using h1

/-- A finite group `G` has $|N_G| = |L(G)|$ if and only if `G` is trivial (`Subsingleton G`). -/
theorem natCard_normalizerSet_eq_natCard_subgroup_iff
    (G : Type*) [Group G] [Finite G] :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) ↔ Subsingleton G := by
  constructor
  · intro heq
    by_contra hns
    have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hns
    exact (natCard_normalizerSet_lt_natCard_subgroup_of_nontrivial G).ne heq
  · intro hsub
    have hbij : Function.Bijective (Subtype.val : normalizerSet G → Subgroup G) := by
      refine ⟨Subtype.val_injective, fun H ↦ ?_⟩
      obtain rfl : H = ⊤ := Subsingleton.elim H ⊤
      exact ⟨⟨⊤, top_mem_normalizerSet G⟩, rfl⟩
    exact Nat.card_eq_of_bijective Subtype.val hbij

end DenseNormalizers

/-! ### 2. ZM-Groups and $\mathrm{ZM}(m, n, r)$ -/

section ZMGroupDef

/-- A **ZM-group** is a finite non-abelian group whose Sylow subgroups are all cyclic. -/
@[expose] def IsZMGroup (G : Type*) [Group G] : Prop :=
  Finite G ∧ ¬ IsMulCommutative G ∧ IsZGroup G

/-- Unfolding equation for `IsZMGroup`. -/
theorem isZMGroup_def (G : Type*) [Group G] :
    IsZMGroup G = (Finite G ∧ ¬ IsMulCommutative G ∧ IsZGroup G) :=
  rfl

/-- Logical equivalence unfolding `IsZMGroup`. -/
@[grind =]
theorem isZMGroup_iff (G : Type*) [Group G] :
    IsZMGroup G ↔ Finite G ∧ ¬ IsMulCommutative G ∧ IsZGroup G :=
  Iff.rfl

/-- A ZM-group is finite. -/
theorem IsZMGroup.finite {G : Type*} [Group G] (hG : IsZMGroup G) : Finite G :=
  hG.1

/-- A ZM-group is non-commutative. -/
theorem IsZMGroup.not_isMulCommutative {G : Type*} [Group G] (hG : IsZMGroup G) :
    ¬ IsMulCommutative G :=
  hG.2.1

/-- A ZM-group is a Z-group. -/
theorem IsZMGroup.isZGroup {G : Type*} [Group G] (hG : IsZMGroup G) : IsZGroup G :=
  hG.2.2

/-- Being a ZM-group is preserved under multiplicative equivalences. -/
theorem IsZMGroup.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsZMGroup G) (e : G ≃* H) : IsZMGroup H := by
  have : Finite G := hG.finite
  refine ⟨Finite.of_equiv G e.toEquiv, ?_,
    @IsZGroup.of_injective H G _ _ e.symm.toMonoidHom hG.isZGroup e.symm.injective⟩
  intro hcomm
  rw [isMulCommutative_iff] at hcomm
  exact hG.not_isMulCommutative (isMulCommutative_iff.mpr fun x y ↦
    e.injective (by rw [map_mul, map_mul, hcomm (e x) (e y)]))

/-- Multiplicative equivalences preserve `IsZMGroup`. -/
theorem MulEquiv.isZMGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsZMGroup G ↔ IsZMGroup H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Unit $r \in (\mathbb{Z}/m\mathbb{Z})^\times$ associated with $r^n \equiv 1 \pmod m$
($0 < n$). -/
@[expose] def zmUnit (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) : (ZMod m)ˣ where
  val := (r : ZMod m)
  inv := (r : ZMod m) ^ (n - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel hn, ← Nat.cast_pow, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel hn, ← Nat.cast_pow, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr

/-- Unfolding equation for `zmUnit`. -/
theorem zmUnit_def (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    zmUnit m n r hn hr =
      ⟨(r : ZMod m), (r : ZMod m) ^ (n - 1),
        by
          rw [← pow_succ', Nat.sub_add_cancel hn, ← Nat.cast_pow, ← Nat.cast_one]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr,
        by
          rw [← pow_succ, Nat.sub_add_cancel hn, ← Nat.cast_pow, ← Nat.cast_one]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr⟩ :=
  rfl

/-- Underlying residue class of `zmUnit m n r hn hr` in `ZMod m`. -/
@[simp, grind =]
theorem val_zmUnit (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    ((zmUnit m n r hn hr : (ZMod m)ˣ) : ZMod m) = (r : ZMod m) :=
  rfl

/-- Underlying inverse residue class of `zmUnit m n r hn hr` in `ZMod m`. -/
@[simp, grind =]
theorem val_inv_zmUnit (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    (((zmUnit m n r hn hr)⁻¹ : (ZMod m)ˣ) : ZMod m) = (r : ZMod m) ^ (n - 1) :=
  rfl

/-- The `n`-th power of `zmUnit m n r hn hr` equals `1`. -/
@[simp]
theorem zmUnit_pow (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    zmUnit m n r hn hr ^ n = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, val_zmUnit, Units.val_one, ← Nat.cast_pow, ← Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr

/-- Split metacyclic presentation
$\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1,\, b^{-1} a b = a^r \rangle$. -/
abbrev ZMGroup (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) : Type :=
  SplitMetacyclicGroup m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr)

namespace ZMGroup

/-- Canonical generator $a$ of order $m$ in `ZMGroup m n r hn hr`. -/
@[expose] def a (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) : ZMGroup m n r hn hr :=
  SplitMetacyclicGroup.a m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr)

/-- Unfolding equation for `ZMGroup.a`. -/
theorem a_def (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    a m n r hn hr = SplitMetacyclicGroup.a m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr) :=
  rfl

/-- Left coordinate of `ZMGroup.a`. -/
@[simp, grind =]
theorem left_a (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    (a m n r hn hr).left = Multiplicative.ofAdd (1 : ZMod m) :=
  rfl

/-- Right coordinate of `ZMGroup.a`. -/
@[simp, grind =]
theorem right_a (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    (a m n r hn hr).right = 1 :=
  rfl

/-- Canonical generator $b$ of order $n$ in `ZMGroup m n r hn hr`, satisfying $b^{-1} a b = a^r$. -/
@[expose] def b (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) : ZMGroup m n r hn hr :=
  (SplitMetacyclicGroup.s m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr))⁻¹

/-- Unfolding equation for `ZMGroup.b`. -/
theorem b_def (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    b m n r hn hr =
      (SplitMetacyclicGroup.s m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr))⁻¹ :=
  rfl

/-- Left coordinate of `ZMGroup.b`. -/
@[simp, grind =]
theorem left_b (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    (b m n r hn hr).left = 1 := by
  rw [b_def, SemidirectProduct.inv_left, SplitMetacyclicGroup.left_s, inv_one, map_one]

/-- Right coordinate of `ZMGroup.b`. -/
@[simp, grind =]
theorem right_b (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    (b m n r hn hr).right = Multiplicative.ofAdd (-1 : ZMod n) := by
  rw [b_def, SemidirectProduct.inv_right, SplitMetacyclicGroup.right_s, ← ofAdd_neg]

/-- Cardinality formula $|\mathrm{ZM}(m, n, r)| = m n$. -/
theorem nat_card (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    Nat.card (ZMGroup m n r hn hr) = m * n :=
  SplitMetacyclicGroup.nat_card m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr)

/-- Order of the generator `a` in `ZMGroup m n r hn hr` is `m`. -/
@[simp, grind =]
theorem orderOf_a (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    orderOf (a m n r hn hr) = m := by
  rw [a_def, SplitMetacyclicGroup.a_def,
    orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  change addOrderOf (1 : ZMod m) = m
  exact ZMod.addOrderOf_one m

/-- Order of the generator `b` in `ZMGroup m n r hn hr` is `n`. -/
@[simp, grind =]
theorem orderOf_b (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    orderOf (b m n r hn hr) = n := by
  rw [b_def, orderOf_inv, SplitMetacyclicGroup.s_def,
    orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  change addOrderOf (1 : ZMod n) = n
  exact ZMod.addOrderOf_one n

/-- Defining relation $a^m = 1$ in `ZMGroup m n r hn hr`. -/
@[simp]
theorem a_pow_m (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    a m n r hn hr ^ m = 1 := by
  have h := pow_orderOf_eq_one (a m n r hn hr)
  rwa [orderOf_a m n r hn hr] at h

/-- Defining relation $b^n = 1$ in `ZMGroup m n r hn hr`. -/
@[simp]
theorem b_pow_n (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    b m n r hn hr ^ n = 1 := by
  have h := pow_orderOf_eq_one (b m n r hn hr)
  rwa [orderOf_b m n r hn hr] at h

private lemma a_pow_nat (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) (y : ℕ) :
    a m n r hn hr ^ y = SemidirectProduct.inl (Multiplicative.ofAdd (y : ZMod m)) := by
  rw [a_def, SplitMetacyclicGroup.a_def, ← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

private lemma b_pow_nat (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) (x : ℕ) :
    b m n r hn hr ^ x = SemidirectProduct.inr (Multiplicative.ofAdd (-(x : ZMod n))) := by
  rw [b_def, inv_pow, SplitMetacyclicGroup.s_def, ← map_pow, ← map_inv]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

/-- Defining conjugation relation $b^{-1} a b = a^r$ in `ZMGroup m n r hn hr`. -/
theorem b_inv_mul_a_mul_b (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    (b m n r hn hr)⁻¹ * a m n r hn hr * b m n r hn hr = a m n r hn hr ^ r := by
  rw [a_pow_nat]
  rw [b_def, inv_inv, a_def, SplitMetacyclicGroup.a_def,
    SplitMetacyclicGroup.conj_s_inl, val_zmUnit, mul_one]

private lemma a_mul_b (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    a m n r hn hr * b m n r hn hr = b m n r hn hr * a m n r hn hr ^ r := by
  calc a m n r hn hr * b m n r hn hr
      = b m n r hn hr * ((b m n r hn hr)⁻¹ * a m n r hn hr * b m n r hn hr) := by group
    _ = b m n r hn hr * a m n r hn hr ^ r := by rw [b_inv_mul_a_mul_b]

private lemma a_pow_mul_b (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) (y : ℕ) :
    a m n r hn hr ^ y * b m n r hn hr = b m n r hn hr * a m n r hn hr ^ (y * r) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [pow_succ, mul_assoc, a_mul_b, ← mul_assoc, ih, mul_assoc, ← pow_add, add_mul, one_mul]

private lemma a_pow_mul_b_pow (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) (y x : ℕ) :
    a m n r hn hr ^ y * b m n r hn hr ^ x = b m n r hn hr ^ x * a m n r hn hr ^ (y * r ^ x) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, a_pow_mul_b, ← mul_assoc, ← pow_succ, mul_assoc,
      ← pow_succ]

private lemma b_pow_a_pow_mul (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (x₁ y₁ x₂ y₂ : ℕ) :
    (b m n r hn hr ^ x₁ * a m n r hn hr ^ y₁) * (b m n r hn hr ^ x₂ * a m n r hn hr ^ y₂) =
      b m n r hn hr ^ (x₁ + x₂) * a m n r hn hr ^ (y₁ * r ^ x₂ + y₂) := by
  have h1 : b m n r hn hr ^ x₁ * (b m n r hn hr ^ x₂ * a m n r hn hr ^ (y₁ * r ^ x₂)) =
      b m n r hn hr ^ (x₁ + x₂) * a m n r hn hr ^ (y₁ * r ^ x₂) := by
    rw [← mul_assoc, ← pow_add]
  rw [mul_assoc (b m n r hn hr ^ x₁), ← mul_assoc (a m n r hn hr ^ y₁), a_pow_mul_b_pow,
    ← mul_assoc (b m n r hn hr ^ x₁), h1, mul_assoc, ← pow_add]

private lemma b_pow_mul_a_pow_right (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (x y : ℕ) :
    (b m n r hn hr ^ x * a m n r hn hr ^ y).right = Multiplicative.ofAdd (-(x : ZMod n)) := by
  rw [SemidirectProduct.mul_right, b_pow_nat, a_pow_nat, SemidirectProduct.right_inr,
    SemidirectProduct.right_inl, mul_one]

private lemma exists_eq_b_pow_mul_a_pow {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (g : ZMGroup m n r hn hr) :
    ∃ x < n, ∃ y < m, g = b m n r hn hr ^ x * a m n r hn hr ^ y := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let x : ℕ := (-Multiplicative.toAdd g.right).val
  have hx : x < n := ZMod.val_lt _
  have hbx : (b m n r hn hr ^ x).right = g.right := by
    rw [b_pow_nat, SemidirectProduct.right_inr, ZMod.natCast_zmod_val, neg_neg, ofAdd_toAdd]
  let h : ZMGroup m n r hn hr := (b m n r hn hr ^ x)⁻¹ * g
  have hh_right : h.right = 1 := by
    rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hbx, inv_mul_cancel]
  let y : ℕ := (Multiplicative.toAdd h.left).val
  have hy : y < m := ZMod.val_lt _
  have hay : a m n r hn hr ^ y = h := by
    refine SemidirectProduct.ext ?_ ?_
    · rw [a_pow_nat, SemidirectProduct.left_inl, ZMod.natCast_zmod_val, ofAdd_toAdd]
    · rw [a_pow_nat, SemidirectProduct.right_inl, hh_right]
  refine ⟨x, hx, y, hy, ?_⟩
  rw [hay]
  dsimp only [h]
  group

private lemma isUnit_r_sub_one {m r : ℕ} (hm : 0 < m) (hmr : Nat.Coprime m (r - 1)) :
    IsUnit ((r : ZMod m) - 1) := by
  have : NeZero m := ⟨hm.ne'⟩
  rcases eq_or_ne m 1 with rfl | hm1
  · have h1 : (r : ZMod 1) - 1 = 1 := Subsingleton.elim _ _
    rw [h1]
    exact isUnit_one
  · have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_zero : r = 0 := by omega
      rw [hr_zero, Nat.zero_sub, Nat.coprime_zero_right] at hmr
      exact hm1 hmr
    rw [← Nat.cast_one, ← Nat.cast_sub hr_pos]
    exact (ZMod.isUnit_iff_coprime (r - 1) m).mpr hmr.symm

/-- Center of `ZMGroup m n r hn hr`:
$Z(\mathrm{ZM}(m, n, r)) = \langle b^d \rangle$ where $d = o_m(r)$ is the multiplicative order
of $r$ modulo $m$. -/
theorem center_eq_zpowers {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (hmr : Nat.Coprime m (r - 1)) :
    Subgroup.center (ZMGroup m n r hn hr) =
      Subgroup.zpowers (b m n r hn hr ^ orderOf (r : ZMod m)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hu : IsUnit ((r : ZMod m) - 1) := isUnit_r_sub_one hm hmr
  ext g
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hg
    obtain ⟨x, _, y, hy, rfl⟩ := exists_eq_b_pow_mul_a_pow hm hn hr g
    have hgb : (b m n r hn hr ^ x * a m n r hn hr ^ y) * b m n r hn hr =
        b m n r hn hr * (b m n r hn hr ^ x * a m n r hn hr ^ y) := (hg (b m n r hn hr)).symm
    rw [mul_assoc, a_pow_mul_b, ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ'] at hgb
    have hay : a m n r hn hr ^ (y * r) = a m n r hn hr ^ y := mul_left_cancel hgb
    have hay_left := congrArg (fun z : ZMGroup m n r hn hr ↦ Multiplicative.toAdd z.left) hay
    simp only [a_pow_nat, SemidirectProduct.left_inl, toAdd_ofAdd, Nat.cast_mul] at hay_left
    have hy_zero_mod : (y : ZMod m) * ((r : ZMod m) - 1) = 0 := by
      linear_combination hay_left
    have hy_zmod : (y : ZMod m) = 0 := hu.mul_left_eq_zero.mp hy_zero_mod
    have hy0 : y = 0 := by
      have hv := congrArg ZMod.val hy_zmod
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hy, ZMod.val_zero] at hv
    rw [hy0, pow_zero, mul_one]
    have hga : a m n r hn hr * b m n r hn hr ^ x = b m n r hn hr ^ x * a m n r hn hr := by
      simpa [hy0] using hg (a m n r hn hr)
    have hax : a m n r hn hr * b m n r hn hr ^ x = b m n r hn hr ^ x * a m n r hn hr ^ (r ^ x) := by
      simpa using a_pow_mul_b_pow m n r hn hr 1 x
    rw [hax] at hga
    have harx : a m n r hn hr ^ (r ^ x) = a m n r hn hr ^ 1 := by
      simpa using mul_left_cancel hga
    have harx_left := congrArg (fun z : ZMGroup m n r hn hr ↦ Multiplicative.toAdd z.left) harx
    simp only [a_pow_nat, SemidirectProduct.left_inl, toAdd_ofAdd, Nat.cast_pow,
      Nat.cast_one] at harx_left
    obtain ⟨q, rfl⟩ := orderOf_dvd_iff_pow_eq_one.mpr harx_left
    rw [pow_mul]
    exact Subgroup.zpow_mem_zpowers _ (q : ℤ)
  · intro hg h
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    suffices hcomm : b m n r hn hr ^ orderOf (r : ZMod m) * h =
        h * b m n r hn hr ^ orderOf (r : ZMod m) by
      exact (Commute.zpow_left hcomm k).symm
    obtain ⟨x, _, y, _, rfl⟩ := exists_eq_b_pow_mul_a_pow hm hn hr h
    set d := orderOf (r : ZMod m)
    calc b m n r hn hr ^ d * (b m n r hn hr ^ x * a m n r hn hr ^ y)
        = b m n r hn hr ^ (x + d) * a m n r hn hr ^ y := by
            rw [← mul_assoc, ← pow_add, add_comm d x]
      _ = b m n r hn hr ^ (x + d) * a m n r hn hr ^ (y * r ^ d) := by
            congr 1
            apply SemidirectProduct.ext
            · simp only [a_pow_nat, SemidirectProduct.left_inl, Nat.cast_mul, Nat.cast_pow]
              rw [pow_orderOf_eq_one, mul_one]
            · simp [a_pow_nat]
      _ = (b m n r hn hr ^ x * a m n r hn hr ^ y) * b m n r hn hr ^ d := by
            rw [mul_assoc, a_pow_mul_b_pow, ← mul_assoc, ← pow_add]

end ZMGroup

end ZMGroupDef

/-! ### 3. Calhoun's Subgroup Lattice Bijection -/

section CalhounBijection

/-- Admissible triple `(m₁, n₁, s)` parametrizing a subgroup of `ZMGroup m n r hn hr`:
$m_1 \mid m$, $n_1 \mid n$, $s < m_1$, and $m_1 \mid s \frac{r^n - 1}{r^{n_1} - 1}$. -/
@[ext]
structure CalhounTriple (m n r : ℕ) : Type where
  /-- Divisor $m_1 \mid m$ controlling $H \cap \langle a \rangle = \langle a^{m_1} \rangle$. -/
  m₁ : ℕ
  /-- Divisor $n_1 \mid n$ controlling the quotient image in $\langle b \rangle$. -/
  n₁ : ℕ
  /-- Residue $s < m_1$ in the second generator $b^{n_1} a^s$. -/
  s : ℕ
  /-- Divisibility $m_1 \mid m$. -/
  hm₁ : m₁ ∣ m
  /-- Divisibility $n_1 \mid n$. -/
  hn₁ : n₁ ∣ n
  /-- Canonical remainder bound $s < m_1$. -/
  hs : s < m₁
  /-- Consistency divisibility $m_1 \mid s \frac{r^n - 1}{r^{n_1} - 1}$. -/
  hdvd : m₁ ∣ s * ((r ^ n - 1) / (r ^ n₁ - 1))

namespace ZMGroup

private def geomSumNat (q k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, q ^ i

private lemma geomSumNat_zero (q : ℕ) : geomSumNat q 0 = 0 := by
  simp [geomSumNat]

private lemma geomSumNat_succ (q k : ℕ) : geomSumNat q (k + 1) = geomSumNat q k * q + 1 := by
  simp only [geomSumNat, Finset.sum_range_succ', pow_zero, Finset.sum_mul, pow_succ]

private lemma geomSumNat_mul_sub_one (q k : ℕ) (hq : 1 ≤ q) :
    geomSumNat q k * (q - 1) = q ^ k - 1 := by
  induction k with
  | zero => simp [geomSumNat_zero]
  | succ k ih =>
    rw [geomSumNat_succ, add_mul, one_mul, mul_right_comm, ih]
    have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q hq
    have hqk1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq
    zify [hq, hqk, hqk1]
    ring

private lemma geomSumNat_eq_div (q k : ℕ) (hq : 2 ≤ q) :
    geomSumNat q k = (q ^ k - 1) / (q - 1) :=
  (Nat.div_eq_of_eq_mul_left (by omega) (geomSumNat_mul_sub_one q k (by omega)).symm).symm

private lemma b_pow_a_pow_pow (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (x y k : ℕ) :
    (b m n r hn hr ^ x * a m n r hn hr ^ y) ^ k =
      b m n r hn hr ^ (k * x) * a m n r hn hr ^ (y * geomSumNat (r ^ x) k) := by
  induction k with
  | zero => simp [geomSumNat_zero]
  | succ k ih =>
    rw [pow_succ, ih, b_pow_a_pow_mul, add_mul, one_mul, geomSumNat_succ, mul_add, mul_one,
      ← mul_assoc]

private lemma m₁_dvd_s_mul_geomSumNat {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r) :
    t.m₁ ∣ t.s * geomSumNat (r ^ t.n₁) (n / t.n₁) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · have hm1_eq : t.m₁ = 1 := Nat.eq_one_of_dvd_one t.hm₁
    rw [hm1_eq]
    exact one_dvd _
  · have hr2 : 2 ≤ r := by
      by_contra hr_lt
      have hr_sub : r - 1 = 0 := by omega
      rw [hr_sub, Nat.coprime_zero_right] at hmr
      exact hm1 hmr
    have hn₁_pos : 0 < t.n₁ := Nat.pos_of_dvd_of_pos t.hn₁ hn
    have hq2 : 2 ≤ r ^ t.n₁ := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ t.n₁ := Nat.pow_le_pow_right (by decide) hn₁_pos
        _ ≤ r ^ t.n₁ := Nat.pow_le_pow_left hr2 t.n₁
    rw [geomSumNat_eq_div (r ^ t.n₁) (n / t.n₁) hq2, ← pow_mul, Nat.mul_div_cancel' t.hn₁]
    exact t.hdvd

/-- Subgroup $H_{(m_1, n_1, s)} = \langle a^{m_1}, b^{n_1} a^s \rangle$ of `ZMGroup m n r hn hr`
associated with a `CalhounTriple m n r`. -/
@[expose] def subgroupOfTriple {m n r : ℕ} (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (t : CalhounTriple m n r) : Subgroup (ZMGroup m n r hn hr) :=
  Subgroup.closure
    {a m n r hn hr ^ t.m₁, b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s}

/-- Unfolding equation for `ZMGroup.subgroupOfTriple`. -/
theorem subgroupOfTriple_def {m n r : ℕ} (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (t : CalhounTriple m n r) :
    subgroupOfTriple hn hr t =
      Subgroup.closure
        {a m n r hn hr ^ t.m₁, b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s} :=
  rfl

private lemma a_pow_m₁_pow_mul_gen {m n r : ℕ} (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (t : CalhounTriple m n r) (j : ℕ) :
    (a m n r hn hr ^ t.m₁) ^ j * (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) =
      (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) *
        (a m n r hn hr ^ t.m₁) ^ (j * r ^ t.n₁) := by
  rw [← pow_mul, ← pow_mul, ← mul_assoc, a_pow_mul_b_pow, mul_assoc, ← pow_add,
    mul_assoc (b m n r hn hr ^ t.n₁), ← pow_add]
  congr 2
  ring

private lemma a_pow_m₁_pow_mul_gen_pow {m n r : ℕ} (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (t : CalhounTriple m n r) (j k : ℕ) :
    (a m n r hn hr ^ t.m₁) ^ j * (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k =
      (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k *
        (a m n r hn hr ^ t.m₁) ^ (j * (r ^ t.n₁) ^ k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, a_pow_m₁_pow_mul_gen, mul_assoc, ih (j * r ^ t.n₁), ← mul_assoc,
      ← pow_succ', mul_assoc, ← pow_succ']

private lemma gen_pow_div_eq {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r) :
    ∃ c : ℕ,
      (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ (n / t.n₁) =
        (a m n r hn hr ^ t.m₁) ^ c := by
  obtain ⟨c, hc⟩ := m₁_dvd_s_mul_geomSumNat hm hn hmr t
  refine ⟨c, ?_⟩
  rw [b_pow_a_pow_pow, Nat.div_mul_cancel t.hn₁, b_pow_n, one_mul, hc, ← pow_mul, mul_comm]

private lemma a_pow_m₁_pow_mod {m n r : ℕ} (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (t : CalhounTriple m n r) (j : ℕ) :
    (a m n r hn hr ^ t.m₁) ^ j = (a m n r hn hr ^ t.m₁) ^ (j % (m / t.m₁)) := by
  conv_lhs => rw [← Nat.div_add_mod j (m / t.m₁)]
  rw [pow_add, ← pow_mul, ← pow_mul]
  conv_lhs =>
    lhs
    rw [← mul_assoc, Nat.mul_div_cancel' t.hm₁, pow_mul, a_pow_m, one_pow]
  rw [one_mul]

private lemma gen_pow_mod {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r) (k : ℕ) :
    ∃ c : ℕ,
      (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k =
        (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ (k % (n / t.n₁)) *
          (a m n r hn hr ^ t.m₁) ^ c := by
  obtain ⟨c₀, hc₀⟩ := gen_pow_div_eq hm hn hr hmr t
  refine ⟨c₀ * (k / (n / t.n₁)), ?_⟩
  conv_lhs => rw [← Nat.div_add_mod k (n / t.n₁), add_comm]
  rw [pow_add, pow_mul, hc₀, ← pow_mul]

private lemma triple_normalForm_mul {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r)
    {x y : ZMGroup m n r hn hr}
    (hx : ∃ k < n / t.n₁, ∃ j < m / t.m₁,
      x = (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k * (a m n r hn hr ^ t.m₁) ^ j)
    (hy : ∃ k < n / t.n₁, ∃ j < m / t.m₁,
      y = (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k * (a m n r hn hr ^ t.m₁) ^ j) :
    ∃ k < n / t.n₁, ∃ j < m / t.m₁,
      x * y = (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k * (a m n r hn hr ^ t.m₁) ^ j := by
  rcases hx with ⟨k₁, _, j₁, _, rfl⟩
  rcases hy with ⟨k₂, _, j₂, _, rfl⟩
  have hn_div : 0 < n / t.n₁ :=
    Nat.div_pos (Nat.le_of_dvd hn t.hn₁) (Nat.pos_of_dvd_of_pos t.hn₁ hn)
  have hm_div : 0 < m / t.m₁ :=
    Nat.div_pos (Nat.le_of_dvd hm t.hm₁) (Nat.pos_of_dvd_of_pos t.hm₁ hm)
  obtain ⟨c, hc⟩ := gen_pow_mod hm hn hr hmr t (k₁ + k₂)
  refine ⟨(k₁ + k₂) % (n / t.n₁), Nat.mod_lt _ hn_div,
    (c + j₁ * (r ^ t.n₁) ^ k₂ + j₂) % (m / t.m₁), Nat.mod_lt _ hm_div, ?_⟩
  have h1 : (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k₁ *
      ((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k₂ *
        (a m n r hn hr ^ t.m₁) ^ (j₁ * (r ^ t.n₁) ^ k₂)) =
      (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ (k₁ + k₂) *
        (a m n r hn hr ^ t.m₁) ^ (j₁ * (r ^ t.n₁) ^ k₂) := by
    rw [← mul_assoc, ← pow_add]
  rw [mul_assoc ((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k₁),
    ← mul_assoc ((a m n r hn hr ^ t.m₁) ^ j₁), a_pow_m₁_pow_mul_gen_pow,
    ← mul_assoc ((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k₁), h1,
    mul_assoc ((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ (k₁ + k₂)), ← pow_add, hc,
    mul_assoc, ← pow_add, add_assoc, ← a_pow_m₁_pow_mod hn hr t]

private def subgroupOfTripleCarrier {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r) :
    Subgroup (ZMGroup m n r hn hr) where
  carrier := {g | ∃ k < n / t.n₁, ∃ j < m / t.m₁,
    g = (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k * (a m n r hn hr ^ t.m₁) ^ j}
  one_mem' := ⟨0, Nat.div_pos (Nat.le_of_dvd hn t.hn₁) (Nat.pos_of_dvd_of_pos t.hn₁ hn),
    0, Nat.div_pos (Nat.le_of_dvd hm t.hm₁) (Nat.pos_of_dvd_of_pos t.hm₁ hm), by simp⟩
  mul_mem' hx hy := triple_normalForm_mul hm hn hr hmr t hx hy
  inv_mem' := by
    have : Finite (ZMGroup m n r hn hr) :=
      Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero hm.ne' hn.ne')
    intro x hx
    have hpow : ∀ p : ℕ, x ^ p ∈ {g : ZMGroup m n r hn hr |
        ∃ k < n / t.n₁, ∃ j < m / t.m₁,
          g = (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k * (a m n r hn hr ^ t.m₁) ^ j} := by
      intro p
      induction p with
      | zero => exact ⟨0, Nat.div_pos (Nat.le_of_dvd hn t.hn₁) (Nat.pos_of_dvd_of_pos t.hn₁ hn),
          0, Nat.div_pos (Nat.le_of_dvd hm t.hm₁) (Nat.pos_of_dvd_of_pos t.hm₁ hm), by simp⟩
      | succ p ih =>
        rw [pow_succ]
        exact triple_normalForm_mul hm hn hr hmr t ih hx
    have hord := orderOf_pos x
    have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
      calc x⁻¹ = x⁻¹ * 1 := (mul_one x⁻¹).symm
        _ = x⁻¹ * (x * x ^ (orderOf x - 1)) := by
            rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
        _ = x ^ (orderOf x - 1) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hinv]
    exact hpow (orderOf x - 1)

private lemma subgroupOfTriple_eq_carrier {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r) :
    subgroupOfTriple hn hr t = subgroupOfTripleCarrier hm hn hr hmr t := by
  refine le_antisymm ?_ ?_
  · rw [subgroupOfTriple_def, Subgroup.closure_le]
    have hn_div : 0 < n / t.n₁ :=
      Nat.div_pos (Nat.le_of_dvd hn t.hn₁) (Nat.pos_of_dvd_of_pos t.hn₁ hn)
    have hm_div : 0 < m / t.m₁ :=
      Nat.div_pos (Nat.le_of_dvd hm t.hm₁) (Nat.pos_of_dvd_of_pos t.hm₁ hm)
    rintro g (rfl | rfl)
    · refine ⟨0, hn_div, 1 % (m / t.m₁), Nat.mod_lt _ hm_div, ?_⟩
      rw [pow_zero, one_mul, ← a_pow_m₁_pow_mod hn hr t 1, pow_one]
    · obtain ⟨c, hc⟩ := gen_pow_mod hm hn hr hmr t 1
      refine ⟨1 % (n / t.n₁), Nat.mod_lt _ hn_div, c % (m / t.m₁), Nat.mod_lt _ hm_div, ?_⟩
      conv_lhs =>
        rw [← pow_one (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s), hc]
        rhs
        rw [a_pow_m₁_pow_mod hn hr t c]
  · rintro g ⟨k, _, j, _, rfl⟩
    have ha : a m n r hn hr ^ t.m₁ ∈ subgroupOfTriple hn hr t :=
      Subgroup.subset_closure (by simp)
    have hb : b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s ∈ subgroupOfTriple hn hr t :=
      Subgroup.subset_closure (by simp)
    exact (subgroupOfTriple hn hr t).mul_mem
      ((subgroupOfTriple hn hr t).pow_mem hb k)
      ((subgroupOfTriple hn hr t).pow_mem ha j)

/-- Normal-form membership characterization for `ZMGroup.subgroupOfTriple`. -/
theorem mem_subgroupOfTriple_iff {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r)
    (g : ZMGroup m n r hn hr) :
    g ∈ subgroupOfTriple hn hr t ↔
      ∃ k < n / t.n₁, ∃ j < m / t.m₁,
        g = (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k * (a m n r hn hr ^ t.m₁) ^ j := by
  rw [subgroupOfTriple_eq_carrier hm hn hr hmr t]
  rfl

/-- Coset union decomposition of $H_{(m_1, n_1, s)}$:
$H_{(m_1, n_1, s)} = \bigcup_{k=1}^{n/n_1} (b^{n_1} a^s)^k \langle a^{m_1} \rangle$. -/
theorem subgroupOfTriple_eq_biUnion {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r) :
    (subgroupOfTriple hn hr t : Set (ZMGroup m n r hn hr)) =
      ⋃ k ∈ Finset.Icc 1 (n / t.n₁),
        ((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k •
          (Subgroup.zpowers (a m n r hn hr ^ t.m₁) : Set (ZMGroup m n r hn hr))) := by
  ext g
  simp only [SetLike.mem_coe, Set.mem_iUnion, Finset.mem_Icc, Set.mem_smul_set,
    smul_eq_mul, exists_prop]
  rw [mem_subgroupOfTriple_iff hm hn hr hmr t]
  constructor
  · rintro ⟨k, hk, j, _, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨c, hc⟩ := gen_pow_div_eq hm hn hr hmr t
      have hdiv_pos : 0 < n / t.n₁ :=
        Nat.div_pos (Nat.le_of_dvd hn t.hn₁) (Nat.pos_of_dvd_of_pos t.hn₁ hn)
      refine ⟨n / t.n₁, ⟨hdiv_pos, le_rfl⟩, (a m n r hn hr ^ t.m₁) ^ ((j : ℤ) - (c : ℤ)),
        Subgroup.zpow_mem_zpowers _ _, ?_⟩
      rw [pow_zero, one_mul, hc, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      have hexp : (c : ℤ) + ((j : ℤ) - (c : ℤ)) = (j : ℤ) := by ring
      rw [hexp, zpow_natCast]
    · refine ⟨k, ⟨Nat.pos_of_ne_zero hk0, hk.le⟩, (a m n r hn hr ^ t.m₁) ^ j,
        ⟨j, by simp⟩, rfl⟩
  · rintro ⟨k, _, z, hz, rfl⟩
    have ha : a m n r hn hr ^ t.m₁ ∈ subgroupOfTriple hn hr t :=
      Subgroup.subset_closure (by simp)
    have hb : b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s ∈ subgroupOfTriple hn hr t :=
      Subgroup.subset_closure (by simp)
    rw [← mem_subgroupOfTriple_iff hm hn hr hmr t]
    exact (subgroupOfTriple hn hr t).mul_mem
      ((subgroupOfTriple hn hr t).pow_mem hb k)
      (Subgroup.zpowers_le.mpr ha hz)

/-- Cardinality formula $|H_{(m_1, n_1, s)}| = \frac{m n}{m_1 n_1}$. -/
theorem natCard_subgroupOfTriple {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r) :
    Nat.card (subgroupOfTriple hn hr t) = m * n / (t.m₁ * t.n₁) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hm₁_pos : 0 < t.m₁ := Nat.pos_of_dvd_of_pos t.hm₁ hm
  have hn₁_pos : 0 < t.n₁ := Nat.pos_of_dvd_of_pos t.hn₁ hn
  let f : Fin (n / t.n₁) × Fin (m / t.m₁) → subgroupOfTriple hn hr t :=
    fun p ↦ ⟨(b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ p.1.1 *
        (a m n r hn hr ^ t.m₁) ^ p.2.1,
      (mem_subgroupOfTriple_iff hm hn hr hmr t _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨k₁, hk₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨j₂, hj₂⟩⟩ h
      have heq := congrArg Subtype.val h
      change (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k₁ * (a m n r hn hr ^ t.m₁) ^ j₁ =
        (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k₂ * (a m n r hn hr ^ t.m₁) ^ j₂ at heq
      rw [b_pow_a_pow_pow, b_pow_a_pow_pow, ← pow_mul, ← pow_mul, mul_assoc, mul_assoc,
        ← pow_add, ← pow_add] at heq
      have hright := congrArg (fun z : ZMGroup m n r hn hr ↦ Multiplicative.toAdd z.right) heq
      rw [b_pow_mul_a_pow_right, b_pow_mul_a_pow_right, toAdd_ofAdd, toAdd_ofAdd,
        neg_inj] at hright
      have hk₁n : k₁ * t.n₁ < n :=
        (Nat.mul_lt_mul_of_pos_right hk₁ hn₁_pos).trans_eq (Nat.div_mul_cancel t.hn₁)
      have hk₂n : k₂ * t.n₁ < n :=
        (Nat.mul_lt_mul_of_pos_right hk₂ hn₁_pos).trans_eq (Nat.div_mul_cancel t.hn₁)
      have hkn_eq : k₁ * t.n₁ = k₂ * t.n₁ := by
        have hv := congrArg ZMod.val hright
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk₁n, ZMod.val_natCast,
          Nat.mod_eq_of_lt hk₂n] at hv
      obtain rfl : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hn₁_pos hkn_eq
      have heq' := congrArg Subtype.val h
      change (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k₁ * (a m n r hn hr ^ t.m₁) ^ j₁ =
        (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k₁ * (a m n r hn hr ^ t.m₁) ^ j₂ at heq'
      have haj : a m n r hn hr ^ (j₁ * t.m₁) = a m n r hn hr ^ (j₂ * t.m₁) := by
        rw [mul_comm j₁ t.m₁, mul_comm j₂ t.m₁, pow_mul, pow_mul]
        exact mul_left_cancel heq'
      have hj₁m : j₁ * t.m₁ < m :=
        (Nat.mul_lt_mul_of_pos_right hj₁ hm₁_pos).trans_eq (Nat.div_mul_cancel t.hm₁)
      have hj₂m : j₂ * t.m₁ < m :=
        (Nat.mul_lt_mul_of_pos_right hj₂ hm₁_pos).trans_eq (Nat.div_mul_cancel t.hm₁)
      have haj_left := congrArg (fun z : ZMGroup m n r hn hr ↦ Multiplicative.toAdd z.left) haj
      simp only [a_pow_nat, SemidirectProduct.left_inl, toAdd_ofAdd] at haj_left
      have hjm_eq : j₁ * t.m₁ = j₂ * t.m₁ := by
        have hv := congrArg ZMod.val haj_left
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hj₁m, ZMod.val_natCast,
          Nat.mod_eq_of_lt hj₂m] at hv
      obtain rfl : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hm₁_pos hjm_eq
      rfl
    · rintro ⟨g, hg⟩
      obtain ⟨k, hk, j, hj, rfl⟩ := (mem_subgroupOfTriple_iff hm hn hr hmr t g).mp hg
      exact ⟨(⟨k, hk⟩, ⟨j, hj⟩), rfl⟩
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm,
    Nat.div_mul_div_comm t.hm₁ t.hn₁]

private lemma a_zpow_int (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) (z : ℤ) :
    a m n r hn hr ^ z = SemidirectProduct.inl (Multiplicative.ofAdd (z : ZMod m)) := by
  rw [a_def, SplitMetacyclicGroup.a_def, ← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [zsmul_eq_mul]

private lemma zpowers_a_eq_range_inl (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    Subgroup.zpowers (a m n r hn hr) = SemidirectProduct.inl.range := by
  ext g
  rw [Subgroup.mem_zpowers_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(Multiplicative.ofAdd (1 : ZMod m)) ^ k, by rw [a_def, SplitMetacyclicGroup.a_def,
      map_zpow]⟩
  · rintro ⟨y, rfl⟩
    refine ⟨ZMod.cast (Multiplicative.toAdd y : ZMod m), ?_⟩
    rw [a_zpow_int, ZMod.intCast_zmod_cast, ofAdd_toAdd]

private lemma mem_zpowers_a_pow_iff {m n r d : ℕ} (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hd : d ∣ m) (z : ℤ) :
    a m n r hn hr ^ z ∈ Subgroup.zpowers (a m n r hn hr ^ d) ↔ (d : ℤ) ∣ z := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨q, hq⟩
    rw [← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq, orderOf_a] at hq
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hq.symm
    obtain ⟨m', hm_eq⟩ := hd
    rw [hm_eq, Nat.cast_mul] at hk
    exact ⟨q - m' * k, by linear_combination -hk⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, by rw [← zpow_natCast, ← zpow_mul]⟩

private lemma subgroup_zpowers_inl_of_comap {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (H : Subgroup (ZMGroup m n r hn hr)) :
    let m₁ := m / Nat.card (H.comap SemidirectProduct.inl)
    m₁ ∣ m ∧ 0 < m₁ ∧
      H ⊓ Subgroup.zpowers (a m n r hn hr) = Subgroup.zpowers (a m n r hn hr ^ m₁) := by
  have : NeZero m := ⟨hm.ne'⟩
  intro m₁
  set K := H.comap SemidirectProduct.inl
  have hcardK_dvd : Nat.card K ∣ m := by
    have h := K.card_subgroup_dvd_card
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  have hcardK_pos : 0 < Nat.card K := Nat.card_pos
  have hm₁_dvd : m₁ ∣ m := Nat.div_dvd_of_dvd hcardK_dvd
  have hm₁_pos : 0 < m₁ := Nat.div_pos (Nat.le_of_dvd hm hcardK_dvd) hcardK_pos
  have hK_eq : K = Subgroup.zpowers (Multiplicative.ofAdd (m₁ : ZMod m)) := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_zpowers]
    change Nat.card K = addOrderOf (m₁ : ZMod m)
    rw [ZMod.addOrderOf_coe m₁ hm.ne', Nat.gcd_eq_right hm₁_dvd,
      Nat.div_div_self hcardK_dvd hm.ne']
  refine ⟨hm₁_dvd, hm₁_pos, ?_⟩
  have hmap : K.map SemidirectProduct.inl = H ⊓ Subgroup.zpowers (a m n r hn hr) := by
    rw [Subgroup.map_comap_eq, zpowers_a_eq_range_inl, inf_comm]
  rw [← hmap, hK_eq, MonoidHom.map_zpowers, a_pow_nat]

private lemma subgroup_rightHom_map {m n r : ℕ} (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (H : Subgroup (ZMGroup m n r hn hr)) :
    let n₁ := n / Nat.card (H.map SemidirectProduct.rightHom)
    n₁ ∣ n ∧ 0 < n₁ ∧
      H.map SemidirectProduct.rightHom =
        Subgroup.zpowers (SemidirectProduct.rightHom (b m n r hn hr ^ n₁)) := by
  have : NeZero n := ⟨hn.ne'⟩
  intro n₁
  set Q := H.map SemidirectProduct.rightHom
  have hcardQ_dvd : Nat.card Q ∣ n := by
    have h := Q.card_subgroup_dvd_card
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  have hcardQ_pos : 0 < Nat.card Q := Nat.card_pos
  have hn₁_dvd : n₁ ∣ n := Nat.div_dvd_of_dvd hcardQ_dvd
  have hn₁_pos : 0 < n₁ := Nat.div_pos (Nat.le_of_dvd hn hcardQ_dvd) hcardQ_pos
  have hQ_eq : Q = Subgroup.zpowers (SemidirectProduct.rightHom (b m n r hn hr ^ n₁)) := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_zpowers, map_pow, orderOf_pow]
    have hord : orderOf (SemidirectProduct.rightHom (b m n r hn hr)) = n := by
      rw [b_def, map_inv, orderOf_inv, SplitMetacyclicGroup.s_def,
        SemidirectProduct.rightHom_inr]
      exact ZMod.addOrderOf_one n
    rw [hord, Nat.gcd_eq_right hn₁_dvd, Nat.div_div_self hcardQ_dvd hn.ne']
  exact ⟨hn₁_dvd, hn₁_pos, hQ_eq⟩

private lemma exists_b_pow_mul_a_pow_mem {m n r n₁ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) {H : Subgroup (ZMGroup m n r hn hr)} (hn₁ : n₁ ∣ n)
    (hmem : SemidirectProduct.rightHom (b m n r hn hr ^ n₁) ∈ H.map SemidirectProduct.rightHom) :
    ∃ y < m, b m n r hn hr ^ n₁ * a m n r hn hr ^ y ∈ H := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h, hhH, hh_eq⟩ := Subgroup.mem_map.mp hmem
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_b_pow_mul_a_pow hm hn hr h
  change (b m n r hn hr ^ x * a m n r hn hr ^ y).right = (b m n r hn hr ^ n₁).right at hh_eq
  rw [b_pow_mul_a_pow_right, b_pow_nat, SemidirectProduct.right_inr,
    Multiplicative.ofAdd.injective.eq_iff, neg_inj] at hh_eq
  refine ⟨y, hy, ?_⟩
  rcases eq_or_lt_of_le (Nat.le_of_dvd hn hn₁) with hn₁_eq | hn₁_lt
  · have hx0 : x = 0 := by
      have h0 : (x : ZMod n) = 0 := by simpa [hn₁_eq] using hh_eq
      have hv := congrArg ZMod.val h0
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hx, ZMod.val_zero] at hv
    rw [hx0, pow_zero, one_mul] at hhH
    simpa [hn₁_eq] using hhH
  · have hxn₁ : x = n₁ := by
      have hv := congrArg ZMod.val hh_eq
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hx, ZMod.val_natCast,
        Nat.mod_eq_of_lt hn₁_lt] at hv
    rwa [hxn₁] at hhH

private lemma exists_b_pow_mul_a_pow_of_subgroup {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (H : Subgroup (ZMGroup m n r hn hr)) :
    ∃ y < m,
      b m n r hn hr ^ (n / Nat.card (H.map SemidirectProduct.rightHom)) * a m n r hn hr ^ y ∈
        H := by
  have hn₁_spec := subgroup_rightHom_map hn hr H
  have hsub := hn₁_spec.2.2
  have hmem : SemidirectProduct.rightHom
      (b m n r hn hr ^ (n / Nat.card (H.map SemidirectProduct.rightHom))) ∈
      H.map SemidirectProduct.rightHom := by
    conv_lhs => rw [hsub]
    exact Subgroup.mem_zpowers (SemidirectProduct.rightHom
      (b m n r hn hr ^ (n / Nat.card (H.map SemidirectProduct.rightHom))))
  exact exists_b_pow_mul_a_pow_mem hm hn hr hn₁_spec.1 hmem

private lemma a_pow_mod_eq_mul_inv (m n r d : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (y : ℕ) :
    a m n r hn hr ^ (y % d) = a m n r hn hr ^ y * ((a m n r hn hr ^ d) ^ (y / d))⁻¹ := by
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
  congr 1
  have hdiv : y % d + d * (y / d) = y := Nat.mod_add_div y d
  omega

private lemma b_pow_mul_a_pow_mod_mem {m n r n₁ m₁ : ℕ} (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    {H : Subgroup (ZMGroup m n r hn hr)} (y : ℕ)
    (hyH : b m n r hn hr ^ n₁ * a m n r hn hr ^ y ∈ H) (ham₁ : a m n r hn hr ^ m₁ ∈ H) :
    b m n r hn hr ^ n₁ * a m n r hn hr ^ (y % m₁) ∈ H := by
  rw [a_pow_mod_eq_mul_inv m n r m₁ hn hr y, ← mul_assoc]
  exact H.mul_mem hyH (H.inv_mem (H.pow_mem ham₁ _))

private lemma mem_zpowers_a_iff_right_eq_one (m n r : ℕ) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (g : ZMGroup m n r hn hr) :
    g ∈ Subgroup.zpowers (a m n r hn hr) ↔ g.right = 1 := by
  rw [zpowers_a_eq_range_inl, MonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro hy
    exact ⟨g.left, SemidirectProduct.ext rfl hy.symm⟩

private noncomputable def tripleOfSubgroup {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1))
    (H : Subgroup (ZMGroup m n r hn hr)) : CalhounTriple m n r :=
  let hm₁_spec := subgroup_zpowers_inl_of_comap hm hn hr H
  let hn₁_spec := subgroup_rightHom_map hn hr H
  let m₁ := m / Nat.card (H.comap SemidirectProduct.inl)
  let n₁ := n / Nat.card (H.map SemidirectProduct.rightHom)
  let y := (exists_b_pow_mul_a_pow_of_subgroup hm hn hr H).choose
  { m₁ := m₁
    n₁ := n₁
    s := y % m₁
    hm₁ := hm₁_spec.1
    hn₁ := hn₁_spec.1
    hs := Nat.mod_lt y hm₁_spec.2.1
    hdvd := by
      have ham₁ : a m n r hn hr ^ m₁ ∈ H :=
        (hm₁_spec.2.2 ▸ Subgroup.mem_zpowers (a m n r hn hr ^ m₁)).1
      have hsH := b_pow_mul_a_pow_mod_mem hn hr y
        (exists_b_pow_mul_a_pow_of_subgroup hm hn hr H).choose_spec.2 ham₁
      have hpowH : (b m n r hn hr ^ n₁ * a m n r hn hr ^ (y % m₁)) ^ (n / n₁) ∈ H :=
        H.pow_mem hsH _
      rw [b_pow_a_pow_pow, Nat.div_mul_cancel hn₁_spec.1, b_pow_n, one_mul] at hpowH
      have hpowA : a m n r hn hr ^ ((y % m₁) * geomSumNat (r ^ n₁) (n / n₁)) ∈
          H ⊓ Subgroup.zpowers (a m n r hn hr) :=
        ⟨hpowH, Subgroup.mem_zpowers_iff.mpr ⟨_, zpow_natCast _ _⟩⟩
      have hmem_zpow : a m n r hn hr ^ ((y % m₁) * geomSumNat (r ^ n₁) (n / n₁)) ∈
          Subgroup.zpowers (a m n r hn hr ^ m₁) :=
        hm₁_spec.2.2 ▸ hpowA
      have hm₁_dvd : m / Nat.card (H.comap SemidirectProduct.inl) ∣ m := hm₁_spec.1
      dsimp only [m₁] at hmem_zpow ⊢
      conv_rhs at hmem_zpow => rw [← zpow_natCast]
      rw [mem_zpowers_a_pow_iff hn hr hm₁_dvd] at hmem_zpow
      have hdvd_sum : m / Nat.card (H.comap SemidirectProduct.inl) ∣
          (y % (m / Nat.card (H.comap SemidirectProduct.inl))) *
            geomSumNat (r ^ n₁) (n / n₁) :=
        Int.natCast_dvd_natCast.mp hmem_zpow
      rcases eq_or_ne m 1 with hm_one | hm1
      · have hm_eq : m / Nat.card (H.comap SemidirectProduct.inl) = 1 :=
          Nat.eq_one_of_dvd_one (hm_one ▸ hm₁_dvd)
        rw [hm_eq]
        exact one_dvd _
      · have hr2 : 2 ≤ r := by
          by_contra hr_lt
          have hr_sub : r - 1 = 0 := by omega
          rw [hr_sub, Nat.coprime_zero_right] at hmr
          exact hm1 hmr
        have hq2 : 2 ≤ r ^ n₁ :=
          (pow_one 2).symm.trans_le
            ((Nat.pow_le_pow_right (by decide) hn₁_spec.2.1).trans
              (Nat.pow_le_pow_left hr2 n₁))
        rwa [geomSumNat_eq_div (r ^ n₁) (n / n₁) hq2, ← pow_mul,
          Nat.mul_div_cancel' hn₁_spec.1] at hdvd_sum }

private lemma subgroupOfTriple_tripleOfSubgroup {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1))
    (H : Subgroup (ZMGroup m n r hn hr)) :
    subgroupOfTriple hn hr (tripleOfSubgroup hm hn hr hmr H) = H := by
  set t := tripleOfSubgroup hm hn hr hmr H
  have hm₁_spec := subgroup_zpowers_inl_of_comap hm hn hr H
  have hn₁_spec := subgroup_rightHom_map hn hr H
  have ham₁ : a m n r hn hr ^ t.m₁ ∈ H :=
    (hm₁_spec.2.2 ▸ Subgroup.mem_zpowers (a m n r hn hr ^ t.m₁)).1
  have hsH := b_pow_mul_a_pow_mod_mem hn hr
    (exists_b_pow_mul_a_pow_of_subgroup hm hn hr H).choose
    (exists_b_pow_mul_a_pow_of_subgroup hm hn hr H).choose_spec.2 ham₁
  refine le_antisymm ?_ ?_
  · rw [subgroupOfTriple_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ham₁
    · exact hsH
  · intro g hg
    have hπ : SemidirectProduct.rightHom g ∈
        Subgroup.zpowers (SemidirectProduct.rightHom (b m n r hn hr ^ t.n₁)) :=
      hn₁_spec.2.2 ▸ Subgroup.mem_map_of_mem _ hg
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hπ
    have hπ_gen : SemidirectProduct.rightHom (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) =
        SemidirectProduct.rightHom (b m n r hn hr ^ t.n₁) := by
      rw [map_mul]
      change (b m n r hn hr ^ t.n₁).right * (a m n r hn hr ^ t.s).right =
        (b m n r hn hr ^ t.n₁).right
      rw [a_pow_nat, SemidirectProduct.right_inl, mul_one]
    have hker : ((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k)⁻¹ * g ∈
        Subgroup.zpowers (a m n r hn hr) := by
      rw [mem_zpowers_a_iff_right_eq_one]
      change SemidirectProduct.rightHom
        (((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k)⁻¹ * g) = 1
      rw [map_mul, map_inv, map_zpow, hπ_gen, hk, inv_mul_cancel]
    have hmem_inf : ((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k)⁻¹ * g ∈
        H ⊓ Subgroup.zpowers (a m n r hn hr) :=
      ⟨H.mul_mem (H.inv_mem (H.zpow_mem hsH k)) hg, hker⟩
    rw [hm₁_spec.2.2] at hmem_inf
    have hgen_mem : b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s ∈ subgroupOfTriple hn hr t :=
      Subgroup.subset_closure (by simp)
    have ha_mem : a m n r hn hr ^ t.m₁ ∈ subgroupOfTriple hn hr t :=
      Subgroup.subset_closure (by simp)
    have hrem_mem : ((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k)⁻¹ * g ∈
        subgroupOfTriple hn hr t :=
      Subgroup.zpowers_le.mpr ha_mem hmem_inf
    have hmul_eq : (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k *
        (((b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s) ^ k)⁻¹ * g) = g := by
      group
    rw [← hmul_eq]
    exact (subgroupOfTriple hn hr t).mul_mem
      ((subgroupOfTriple hn hr t).zpow_mem hgen_mem k) hrem_mem

private lemma tripleOfSubgroup_subgroupOfTriple {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1)) (t : CalhounTriple m n r) :
    tripleOfSubgroup hm hn hr hmr (subgroupOfTriple hn hr t) = t := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (ZMGroup m n r hn hr) :=
    Nat.finite_of_card_ne_zero (by rw [nat_card]; exact mul_ne_zero hm.ne' hn.ne')
  set H := subgroupOfTriple hn hr t
  set t' := tripleOfSubgroup hm hn hr hmr H
  have hH_eq : subgroupOfTriple hn hr t' = H := subgroupOfTriple_tripleOfSubgroup hm hn hr hmr H
  have hm₁_pos : 0 < t.m₁ := Nat.pos_of_dvd_of_pos t.hm₁ hm
  have hn₁_pos : 0 < t.n₁ := Nat.pos_of_dvd_of_pos t.hn₁ hn
  have hinf_eq : ∀ u : CalhounTriple m n r,
      subgroupOfTriple hn hr u ⊓ Subgroup.zpowers (a m n r hn hr) =
        Subgroup.zpowers (a m n r hn hr ^ u.m₁) := by
    intro u
    refine le_antisymm ?_ ?_
    · intro g ⟨hgH, hgA⟩
      obtain ⟨k, hk, j, _, rfl⟩ := (mem_subgroupOfTriple_iff hm hn hr hmr u g).mp hgH
      have hk0 : k = 0 := by
        change (b m n r hn hr ^ u.n₁ * a m n r hn hr ^ u.s) ^ k * (a m n r hn hr ^ u.m₁) ^ j ∈
          Subgroup.zpowers (a m n r hn hr) at hgA
        rw [mem_zpowers_a_iff_right_eq_one, b_pow_a_pow_pow, ← pow_mul, mul_assoc, ← pow_add,
          b_pow_mul_a_pow_right, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
          neg_eq_zero] at hgA
        have hu_pos : 0 < u.n₁ := Nat.pos_of_dvd_of_pos u.hn₁ hn
        have hkn : k * u.n₁ < n :=
          (Nat.mul_lt_mul_of_pos_right hk hu_pos).trans_eq (Nat.div_mul_cancel u.hn₁)
        have hk_mul : k * u.n₁ = 0 := by
          have hv := congrArg ZMod.val hgA
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hkn, ZMod.val_zero] at hv
        exact (mul_eq_zero.mp hk_mul).resolve_right hu_pos.ne'
      rw [hk0, pow_zero, one_mul]
      exact Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩
    · refine le_inf (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) ?_
      rw [Subgroup.zpowers_le]
      exact Subgroup.mem_zpowers_iff.mpr ⟨u.m₁, rfl⟩
  have hm₁_eq : t'.m₁ = t.m₁ := by
    have hz : Nat.card ↥(subgroupOfTriple hn hr t' ⊓ Subgroup.zpowers (a m n r hn hr)) =
        Nat.card ↥(H ⊓ Subgroup.zpowers (a m n r hn hr)) :=
      congrArg (fun K : Subgroup (ZMGroup m n r hn hr) ↦
        Nat.card ↥(K ⊓ Subgroup.zpowers (a m n r hn hr))) hH_eq
    change Nat.card ↥(subgroupOfTriple hn hr t' ⊓ Subgroup.zpowers (a m n r hn hr)) =
      Nat.card ↥(subgroupOfTriple hn hr t ⊓ Subgroup.zpowers (a m n r hn hr)) at hz
    rw [hinf_eq t', hinf_eq t, Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, orderOf_pow,
      orderOf_a, Nat.gcd_eq_right t'.hm₁, Nat.gcd_eq_right t.hm₁] at hz
    have hmul := congrArg (· * t'.m₁) hz
    rw [Nat.div_mul_cancel t'.hm₁] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hm t.hm₁) hm₁_pos)
      (hmul.symm.trans (Nat.div_mul_cancel t.hm₁).symm)
  have hn₁_eq : t'.n₁ = t.n₁ := by
    have hcard : Nat.card (subgroupOfTriple hn hr t') = Nat.card H :=
      congrArg (fun K : Subgroup (ZMGroup m n r hn hr) ↦ Nat.card K) hH_eq
    change Nat.card (subgroupOfTriple hn hr t') = Nat.card (subgroupOfTriple hn hr t) at hcard
    rw [natCard_subgroupOfTriple hm hn hr hmr t', natCard_subgroupOfTriple hm hn hr hmr t,
      hm₁_eq] at hcard
    have hprod₁ : t.m₁ * t'.n₁ ∣ m * n := mul_dvd_mul t.hm₁ t'.hn₁
    have hprod₂ : t.m₁ * t.n₁ ∣ m * n := mul_dvd_mul t.hm₁ t.hn₁
    have hmul := congrArg (· * (t.m₁ * t'.n₁)) hcard
    rw [Nat.div_mul_cancel hprod₁] at hmul
    have hdiv_pos : 0 < (m * n) / (t.m₁ * t.n₁) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm hn) hprod₂) (Nat.mul_pos hm₁_pos hn₁_pos)
    exact Nat.eq_of_mul_eq_mul_left hm₁_pos
      (Nat.eq_of_mul_eq_mul_left hdiv_pos (hmul.symm.trans (Nat.div_mul_cancel hprod₂).symm))
  have hs_eq : t'.s = t.s := by
    have hmem₁ : b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s ∈ H :=
      Subgroup.subset_closure (by simp)
    have hmem₂ : b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t'.s ∈ H := by
      rw [← hH_eq, ← hn₁_eq]; exact Subgroup.subset_closure (by simp)
    have hdiff_mem := H.mul_mem (H.inv_mem hmem₁) hmem₂
    have hdiff_eq : (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t.s)⁻¹ *
        (b m n r hn hr ^ t.n₁ * a m n r hn hr ^ t'.s) =
        a m n r hn hr ^ ((t'.s : ℤ) - (t.s : ℤ)) := by
      rw [mul_inv_rev, mul_assoc, ← mul_assoc (b m n r hn hr ^ t.n₁)⁻¹, inv_mul_cancel, one_mul,
        ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, add_comm, sub_eq_add_neg]
    rw [hdiff_eq] at hdiff_mem
    have hdiff_inf : a m n r hn hr ^ ((t'.s : ℤ) - (t.s : ℤ)) ∈
        H ⊓ Subgroup.zpowers (a m n r hn hr) :=
      ⟨hdiff_mem, Subgroup.zpow_mem_zpowers _ _⟩
    rw [hinf_eq t, mem_zpowers_a_pow_iff hn hr t.hm₁] at hdiff_inf
    obtain ⟨q, hq⟩ := hdiff_inf
    have hs1 : t'.s < t.m₁ := hm₁_eq ▸ t'.hs
    have hs2 : t.s < t.m₁ := t.hs
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  exact CalhounTriple.ext hm₁_eq hn₁_eq hs_eq

/-- Calhoun's bijection between admissible triples `CalhounTriple m n r` and subgroups of
`ZMGroup m n r hn hr` when $0 < m$ and $\gcd(m, r - 1) = 1$. -/
noncomputable def calhounSubgroupEquiv {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1)) :
    CalhounTriple m n r ≃ Subgroup (ZMGroup m n r hn hr) where
  toFun := subgroupOfTriple hn hr
  invFun := tripleOfSubgroup hm hn hr hmr
  left_inv := tripleOfSubgroup_subgroupOfTriple hm hn hr hmr
  right_inv := subgroupOfTriple_tripleOfSubgroup hm hn hr hmr

/-- Evaluation of `ZMGroup.calhounSubgroupEquiv` on a `CalhounTriple`. -/
@[simp, grind =]
theorem calhounSubgroupEquiv_apply {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1))
    (t : CalhounTriple m n r) :
    calhounSubgroupEquiv hm hn hr hmr t = subgroupOfTriple hn hr t := by
  unfold calhounSubgroupEquiv
  rfl

/-- Applying `ZMGroup.subgroupOfTriple` to the inverse image under `ZMGroup.calhounSubgroupEquiv`
recovers the original subgroup. -/
@[simp, grind =]
theorem subgroupOfTriple_calhounSubgroupEquiv_symm {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hmr : Nat.Coprime m (r - 1))
    (H : Subgroup (ZMGroup m n r hn hr)) :
    subgroupOfTriple hn hr ((calhounSubgroupEquiv hm hn hr hmr).symm H) = H := by
  rw [← calhounSubgroupEquiv_apply hm hn hr hmr]
  exact (calhounSubgroupEquiv hm hn hr hmr).apply_symm_apply H

end ZMGroup

end CalhounBijection

/-! ### 4. Classification of ZM-Groups -/

section Classification

/-- **Classification of ZM-groups**: every ZM-group `G` is isomorphic to `ZMGroup m n r hn hr`
for parameters $m, n, r \in \mathbb{N}$ satisfying $1 < m$, $1 < n$, $r \not\equiv 1 \pmod m$,
$\gcd(m, n) = 1$, $\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$. -/
theorem IsZMGroup.exists_mulEquiv_zmGroup {G : Type*} [Group G] (hG : IsZMGroup G) :
    ∃ (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]),
      1 < m ∧ 1 < n ∧ ¬ r ≡ 1 [MOD m] ∧ Nat.Coprime m n ∧ Nat.Coprime m (r - 1) ∧
        Nonempty (G ≃* ZMGroup m n r hn hr) := by
  have : Finite G := hG.finite
  have hnc : ¬ IsMulCommutative G := hG.not_isMulCommutative
  have hz : IsZGroup G := hG.isZGroup
  have hcop_comm : (Nat.card (commutator G)).Coprime (commutator G).index :=
    hz.coprime_commutator_index
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop_comm
  have h1 : Group.Abelianization G ≃* H := hH.symm.QuotientMulEquiv
  have hcycN : IsCyclic (commutator G) := hz.isCyclic_commutator
  have hcycH : IsCyclic H := isCyclic_of_surjective _ h1.surjective
  set m : ℕ := Nat.card (commutator G)
  set n : ℕ := Nat.card H
  have hm_pos : 0 < m := Nat.card_pos
  have hn_pos : 0 < n := Nat.card_pos
  have hcop_mn : Nat.Coprime m n := by
    have hcard : Nat.card (Group.Abelianization G) = n := Nat.card_congr h1.toEquiv
    change Nat.Coprime m (Nat.card (Group.Abelianization G)) at hcop_comm
    rwa [hcard] at hcop_comm
  have hm_lt : 1 < m := by
    by_contra hm1
    have hm_eq : m = 1 := by omega
    have hsub : Subsingleton (commutator G) := (Nat.card_eq_one_iff_unique.mp hm_eq).1
    exact hnc ((commutator_eq_bot_iff G).mp (Subgroup.eq_bot_of_subsingleton _))
  have hn_lt : 1 < n := by
    by_contra hn1
    have hn_eq : n = 1 := by omega
    have hsub : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hn_eq).1
    have htop : commutator G = ⊤ := by
      have hsup := hH.sup_eq_top
      rwa [Subgroup.eq_bot_of_subsingleton H, sup_bot_eq] at hsup
    have eTop : commutator G ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    have hcycG : IsCyclic G := isCyclic_of_surjective eTop.toMonoidHom eTop.surjective
    exact hnc inferInstance
  let eN : Multiplicative (ZMod m) ≃* commutator G := zmodCyclicMulEquiv hcycN
  let eH : Multiplicative (ZMod n) ≃* H := zmodCyclicMulEquiv hcycH
  let φ : H →* MulAut (commutator G) :=
    (commutator G).normalizerMonoidHom.comp
      (Subgroup.inclusion ((commutator G).normalizer_eq_top ▸ le_top))
  let χ : Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod m)) :=
    (MulAut.congr eN.symm).toMonoidHom.comp (φ.comp eH.toMonoidHom)
  let σ : MulAut (Multiplicative (ZMod m)) := χ (Multiplicative.ofAdd (1 : ZMod n))
  have hσ_mul : ∀ i : ZMod m,
      σ (Multiplicative.ofAdd i) =
        Multiplicative.ofAdd (Multiplicative.toAdd (σ (Multiplicative.ofAdd 1)) * i) := by
    intro i
    have hi : Multiplicative.ofAdd i = (Multiplicative.ofAdd (1 : ZMod m)) ^ i.val := by
      apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
    rw [hi, map_pow]
    apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul, mul_comm]
  let r : ℕ := (Multiplicative.toAdd (σ (Multiplicative.ofAdd 1))).val
  have hr_cast : (r : ZMod m) = Multiplicative.toAdd (σ (Multiplicative.ofAdd 1)) :=
    ZMod.natCast_zmod_val _
  have hσ_pow_n : σ ^ n = 1 := by
    rw [← map_pow]
    have h1n : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
      apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
    rw [h1n, map_one]
  have hr_mod : r ^ n ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, hr_cast]
    have hpow_eval : (σ ^ n) (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
      rw [hσ_pow_n, MulAut.one_apply]
    have hpow_formula : ∀ k : ℕ,
        (σ ^ k) (Multiplicative.ofAdd 1) =
          Multiplicative.ofAdd ((Multiplicative.toAdd (σ (Multiplicative.ofAdd 1))) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hσ_mul, ← pow_succ']
    rw [hpow_formula n] at hpow_eval
    exact Multiplicative.ofAdd.injective hpow_eval
  have hχ_eq : χ =
      SplitMetacyclicGroup.action m n (zmUnit m n r hn_pos hr_mod)
        (zmUnit_pow m n r hn_pos hr_mod) := by
    refine DFunLike.ext χ _ fun y ↦ ?_
    have hy : y = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd y).val := by
      apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
    rw [hy, map_pow, map_pow]
    congr 1
    ext x
    obtain ⟨j, hj⟩ : ∃ j : ZMod m, x = Multiplicative.ofAdd j := ⟨Multiplicative.toAdd x, rfl⟩
    rw [hj, SplitMetacyclicGroup.action_ofAdd_one (zmUnit_pow m n r hn_pos hr_mod) j,
      val_zmUnit, hr_cast]
    exact hσ_mul j
  have hcongr_cond : ∀ y : Multiplicative (ZMod n),
      (SplitMetacyclicGroup.action m n (zmUnit m n r hn_pos hr_mod)
        (zmUnit_pow m n r hn_pos hr_mod) y).trans eN = eN.trans (φ (eH y)) := by
    intro y; rw [← hχ_eq]; ext x; simp [χ]
  let e2 : ZMGroup m n r hn_pos hr_mod ≃* commutator G ⋊[φ] H :=
    SemidirectProduct.congr eN eH hcongr_cond
  let e : G ≃* ZMGroup m n r hn_pos hr_mod :=
    (SemidirectProduct.mulEquivSubgroup hH).symm.trans e2.symm
  have hcard_comm : Nat.card (commutator (ZMGroup m n r hn_pos hr_mod)) = m := by
    have hmap : (commutator G).map e.toMonoidHom = commutator (ZMGroup m n r hn_pos hr_mod) := by
      rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective,
        ← commutator_def]
    rw [← hmap]
    exact (Nat.card_congr (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).toEquiv).symm
  rw [SplitMetacyclicGroup.commutator_eq_zpowers] at hcard_comm
  have hord_comm : orderOf (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action m n
      (zmUnit m n r hn_pos hr_mod) (zmUnit_pow m n r hn_pos hr_mod))
      (Multiplicative.ofAdd ((zmUnit m n r hn_pos hr_mod : ZMod m) - 1))) = m := by
    rwa [Nat.card_zpowers] at hcard_comm
  rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective] at hord_comm
  change addOrderOf ((zmUnit m n r hn_pos hr_mod : ZMod m) - 1) = m at hord_comm
  rw [val_zmUnit] at hord_comm
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_zero : r = 0 := by omega
    have hσ1 : σ (Multiplicative.ofAdd 1) = 1 := by
      apply Multiplicative.toAdd.injective; rw [← hr_cast, hr_zero, Nat.cast_zero, toAdd_one]
    have h1eq : Multiplicative.ofAdd (1 : ZMod m) = 1 := σ.injective (hσ1.trans (map_one σ).symm)
    have hval1 := congrArg ZMod.val (Multiplicative.ofAdd.injective h1eq)
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm_lt, ZMod.val_zero] at hval1
    omega
  have hcop_mr : Nat.Coprime m (r - 1) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hr_pos, ZMod.addOrderOf_coe (r - 1) hm_pos.ne'] at hord_comm
    have hmul := congrArg (· * Nat.gcd m (r - 1)) hord_comm
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left m (r - 1))] at hmul
    exact (Nat.mul_right_inj hm_pos.ne').mp (hmul.symm.trans (mul_one m).symm)
  have hr_not_mod : ¬ r ≡ 1 [MOD m] := by
    intro hmod
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hr_pos] at hmod
    have hgcd : Nat.gcd m (r - 1) = m := Nat.gcd_eq_left hmod
    rw [hcop_mr] at hgcd
    omega
  exact ⟨m, n, r, hn_pos, hr_mod, hm_lt, hn_lt, hr_not_mod, hcop_mn, hcop_mr, ⟨e⟩⟩

end Classification

end Papers.arxiv_2503_22966

end
