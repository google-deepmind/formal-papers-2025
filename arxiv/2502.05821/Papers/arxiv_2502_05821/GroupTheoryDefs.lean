module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Order.Atoms.Finite

/-!
# Core Group-Theoretic Definitions for Extremal $p$-Groups

This module formalizes the core group-theoretic predicates and basic quotient, rank, commutator,
and Frattini subgroup lemmas from Sections 1–3 of Eberhard and Sabatini's *"Probabilistic
construction of some extremal p-groups"* (`arXiv:2502.05821v2`).

## Main declarations

- **Ab-maximality**:
  - `IsAbMaximal`, `isAbMaximal_def`, `isAbMaximal_iff`, `IsAbMaximal.finite`,
    `IsAbMaximal.index_commutator_lt`, `IsAbMaximal.natCard_quotient_commutator_lt`,
    `IsAbMaximal.of_mulEquiv`, `isAbMaximal_congr`, `IsAbMaximal.quotient`.
  - `index_commutator_quotient_eq_of_le_commutator`,
    `index_commutator_subgroup_quotient_dvd`, `index_commutator_subgroup_quotient_le`.
- **$d$-maximality**:
  - `IsDMaximal`, `isDMaximal_def`, `isDMaximal_iff`, `isDMaximal_iff_of_finite`,
    `IsDMaximal.finite`, `IsDMaximal.rank_lt`, `IsDMaximal.of_mulEquiv`, `isDMaximal_congr`,
    `IsDMaximal.lt_index_frattini_of_isPGroup`, `isDMaximal_iff_index_frattini_lt`,
    `IsDMaximal.quotient`.
- **Extremal ab-maximal and $d$-maximal $p$-groups**:
  - `IsExtremalAbMaximal`, `isExtremalAbMaximal_def`, `isExtremalAbMaximal_iff`,
    `IsExtremalAbMaximal.isPGroup`, `IsExtremalAbMaximal.not_isMulCommutative`,
    `IsExtremalAbMaximal.isAbMaximal`, `IsExtremalAbMaximal.finite`,
    `IsExtremalAbMaximal.index_commutator_eq`, `IsExtremalAbMaximal.natCard_eq`,
    `IsExtremalAbMaximal.of_mulEquiv`, `isExtremalAbMaximal_congr`.
  - `IsExtremalDMaximal`, `isExtremalDMaximal_def`, `isExtremalDMaximal_iff`,
    `IsExtremalDMaximal.isPGroup`, `IsExtremalDMaximal.not_isMulCommutative`,
    `IsExtremalDMaximal.isDMaximal`, `IsExtremalDMaximal.finite`,
    `IsExtremalDMaximal.index_commutator_eq`, `IsExtremalDMaximal.natCard_eq`,
    `IsExtremalDMaximal.of_mulEquiv`, `isExtremalDMaximal_congr`.
- **Higman class $\mathcal{H}_p(n, m)$**:
  - `HigmanClass`, `higmanClass_def`, `higmanClass_iff`, `HigmanClass.isPGroup`,
    `HigmanClass.finite`, `HigmanClass.frattini_le_center`,
    `HigmanClass.isElemAbelian_frattini`, `HigmanClass.index_frattini_eq`,
    `HigmanClass.natCard_frattini_eq`, `HigmanClass.natCard_eq`, `HigmanClass.rank_eq`,
    `HigmanClass.of_mulEquiv`, `higmanClass_congr`.
- **Cross-concept lemmas and intended-domain checks**:
  - `frattini_eq_commutator_of_forall_pow_eq_one`, `isAbMaximal_iff_isDMaximal_of_pow_eq_one`,
    `isAbMaximal_iff_isDMaximal_of_exponent_dvd`, `frattini_lt_top_of_isPGroup_of_nontrivial`,
    `commutator_lt_top_of_isPGroup_of_nontrivial`, `isAbMaximal_of_isMulCommutative`.
  - `isPGroup_multiplicative_fin_two_zmod`, `isAbMaximal_multiplicative_fin_two_zmod`,
    `isDMaximal_multiplicative_fin_two_zmod`, `higmanClass_multiplicative_fin_two_zmod`,
    `isAbMaximal_multiplicative_zmod_sq`, `not_isDMaximal_multiplicative_zmod_sq`,
    `higmanClass_dihedralGroup_four`, `not_isAbMaximal_dihedralGroup_four`,
    `not_isDMaximal_dihedralGroup_four`.

## Source correspondence

- `main.tex` (`arXiv:2502.05821v2`):
  - Section 1 (ll. 157–173): `IsDMaximal`, `IsDMaximal.lt_index_frattini_of_isPGroup`,
    `isDMaximal_iff_index_frattini_lt`, `IsAbMaximal`,
    `isAbMaximal_iff_isDMaximal_of_pow_eq_one`, `isAbMaximal_iff_isDMaximal_of_exponent_dvd`.
  - Section 2.1 (ll. 215–218, 255–260): `IsAbMaximal`, `IsExtremalAbMaximal`,
    `IsExtremalAbMaximal.natCard_eq`.
  - Section 2.2 (ll. 331–333): `IsExtremalDMaximal`, `IsExtremalDMaximal.natCard_eq`.
  - Section 3 (ll. 340–341): `HigmanClass`, `HigmanClass.natCard_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

section PrivateHelpers

private lemma comap_lt_top_of_surjective {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) {K : Subgroup G'} (hK : K < ⊤) : K.comap f < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ hK.ne (eq_top_iff.mpr fun y _ ↦ ?_)
  obtain ⟨x, rfl⟩ := hf y
  exact Subgroup.mem_comap.mp (htop ▸ Subgroup.mem_top x)

private def subgroupComapMulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (K : Subgroup G') : ↥(K.comap (e : G →* G')) ≃* ↥K where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by simp [Subgroup.mem_comap]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (e.map_mul x.1 y.1)

private lemma map_frattini_eq_of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    (frattini G).map (e : G →* G') = frattini G' := by
  refine le_antisymm ?_ fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  · exact Subgroup.map_le_iff_le_comap.mpr
      (frattini_le_comap_frattini_of_surjective (φ := (e : G →* G')) e.surjective)
  · exact frattini_le_comap_frattini_of_surjective (φ := (e.symm : G' →* G)) e.symm.surjective hy

private lemma map_center_le_of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    (Subgroup.center G).map (e : G →* G') ≤ Subgroup.center G' := by
  rintro _ ⟨x, hx, rfl⟩
  refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
  calc y * e x = e (e.symm y * x) := by simp
    _ = e (x * e.symm y) := by rw [Subgroup.mem_center_iff.mp hx]
    _ = e x * y := by simp

private lemma not_isMulCommutative_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (h : ¬ IsMulCommutative G) : ¬ IsMulCommutative G' := fun hcomm ↦
  h ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

private lemma index_commutator_eq_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : (commutator G').index = (commutator G).index := by
  rw [← map_commutator_of_surjective (f := (e : G →* G')) e.surjective,
    Subgroup.index_map_equiv]

private lemma natCard_commutator_eq_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : Nat.card (commutator G') = Nat.card (commutator G) := by
  let eComm : ↥(commutator G) ≃* ↥(commutator G') :=
    (e.subgroupMap (commutator G)).trans
      (MulEquiv.subgroupCongr (map_commutator_of_surjective (f := (e : G →* G')) e.surjective))
  exact (Nat.card_congr eComm.toEquiv).symm

private lemma natCard_frattini_eq_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : Nat.card (frattini G') = Nat.card (frattini G) := by
  let eFrat : ↥(frattini G) ≃* ↥(frattini G') :=
    (e.subgroupMap (frattini G)).trans
      (MulEquiv.subgroupCongr (map_frattini_eq_of_mulEquiv e))
  exact (Nat.card_congr eFrat.toEquiv).symm

end PrivateHelpers

/-! ### Quotient commutator lemmas and ab-maximality -/

section AbMaximal

/-- If $N \trianglelefteq G$ satisfies $N \le [G, G]$, then $[G / N : (G / N)'] = [G : G']$. -/
theorem index_commutator_quotient_eq_of_le_commutator {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (hN : N ≤ commutator G) :
    (commutator (G ⧸ N)).index = (commutator G).index := by
  rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
  exact (commutator G).index_map_eq (QuotientGroup.mk'_surjective N)
    (by rwa [QuotientGroup.ker_mk'])

/-- For any normal subgroup $N \trianglelefteq G$ and subgroup $K \le G / N$ with preimage
$H = \pi^{-1}(K) \le G$, the index $[K : K']$ divides $[H : H']$. -/
theorem index_commutator_subgroup_quotient_dvd {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (K : Subgroup (G ⧸ N)) :
    (commutator ↥K).index ∣ (commutator ↥(K.comap (QuotientGroup.mk' N))).index := by
  let φ := (QuotientGroup.mk' N).subgroupComap K
  have hφ : Function.Surjective φ :=
    MonoidHom.subgroupComap_surjective (QuotientGroup.mk' N) K (QuotientGroup.mk'_surjective N)
  rw [← map_commutator_of_surjective hφ]
  exact (commutator _).index_map_dvd hφ

/-- For a finite group $G$, normal subgroup $N \trianglelefteq G$, and subgroup $K \le G / N$ with
preimage $H = \pi^{-1}(K) \le G$, $[K : K'] \le [H : H']$. -/
theorem index_commutator_subgroup_quotient_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (K : Subgroup (G ⧸ N)) :
    (commutator ↥K).index ≤ (commutator ↥(K.comap (QuotientGroup.mk' N))).index := by
  have hpos : 0 < (commutator ↥(K.comap (QuotientGroup.mk' N))).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  exact Nat.le_of_dvd hpos (index_commutator_subgroup_quotient_dvd N K)

/-- A finite group $G$ is *ab-maximal* if $[H : H'] < [G : G']$ for every proper subgroup
$H < G$. -/
def IsAbMaximal (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∀ H : Subgroup G, H < ⊤ → (commutator ↥H).index < (commutator G).index

/-- Definitional unfolding of `IsAbMaximal`. -/
lemma isAbMaximal_def (G : Type*) [Group G] :
    IsAbMaximal G =
      (Finite G ∧ ∀ H : Subgroup G, H < ⊤ → (commutator ↥H).index < (commutator G).index) :=
  rfl

/-- Equivalence characterization of `IsAbMaximal`. -/
@[simp, grind =]
lemma isAbMaximal_iff {G : Type*} [Group G] :
    IsAbMaximal G ↔
      Finite G ∧ ∀ H : Subgroup G, H < ⊤ → (commutator ↥H).index < (commutator G).index :=
  Iff.rfl

/-- An ab-maximal group is finite. -/
theorem IsAbMaximal.finite {G : Type*} [Group G] (hG : IsAbMaximal G) : Finite G :=
  hG.1

/-- Every proper subgroup $H < G$ of an ab-maximal group satisfies $[H : H'] < [G : G']$. -/
theorem IsAbMaximal.index_commutator_lt {G : Type*} [Group G] (hG : IsAbMaximal G)
    {H : Subgroup G} (hH : H < ⊤) : (commutator ↥H).index < (commutator G).index :=
  hG.2 H hH

/-- Cardinality form of `IsAbMaximal.index_commutator_lt`: $|H / H'| < |G / G'|$ for every
proper subgroup $H < G$ of an ab-maximal group. -/
theorem IsAbMaximal.natCard_quotient_commutator_lt {G : Type*} [Group G] (hG : IsAbMaximal G)
    {H : Subgroup G} (hH : H < ⊤) :
    Nat.card (↥H ⧸ commutator ↥H) < Nat.card (G ⧸ commutator G) := by
  simpa only [← Subgroup.index_eq_card] using hG.index_commutator_lt hH

/-- Ab-maximality transfers along group isomorphisms. -/
theorem IsAbMaximal.of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (hG : IsAbMaximal G) : IsAbMaximal G' := by
  have : Finite G := hG.finite
  refine ⟨Finite.of_equiv G e.toEquiv, fun H' hH' ↦ ?_⟩
  have hH : H'.comap (e : G →* G') < ⊤ := comap_lt_top_of_surjective e.surjective hH'
  have hlt := hG.index_commutator_lt hH
  rw [← index_commutator_eq_of_mulEquiv (subgroupComapMulEquiv e H'),
    ← index_commutator_eq_of_mulEquiv e] at hlt
  exact hlt

/-- Ab-maximality is invariant under group isomorphism. -/
theorem isAbMaximal_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    IsAbMaximal G ↔ IsAbMaximal G' :=
  ⟨IsAbMaximal.of_mulEquiv e, IsAbMaximal.of_mulEquiv e.symm⟩

/-- Any quotient of an ab-maximal group $G$ by a normal subgroup $N \le [G, G]$ is ab-maximal. -/
theorem IsAbMaximal.quotient {G : Type*} [Group G] (hG : IsAbMaximal G)
    {N : Subgroup G} [N.Normal] (hN : N ≤ commutator G) : IsAbMaximal (G ⧸ N) := by
  have : Finite G := hG.finite
  refine ⟨inferInstance, fun K hK ↦ ?_⟩
  have hH : K.comap (QuotientGroup.mk' N) < ⊤ :=
    comap_lt_top_of_surjective (QuotientGroup.mk'_surjective N) hK
  calc (commutator ↥K).index
      ≤ (commutator ↥(K.comap (QuotientGroup.mk' N))).index :=
        index_commutator_subgroup_quotient_le N K
    _ < (commutator G).index := hG.index_commutator_lt hH
    _ = (commutator (G ⧸ N)).index := (index_commutator_quotient_eq_of_le_commutator hN).symm

end AbMaximal

/-! ### $d$-maximality and Frattini-index characterization -/

section DMaximal

/-- A finite group $G$ is *$d$-maximal* if $d(H) < d(G)$ for every proper subgroup $H < G$, where
$d(\cdot)$ (`Group.rank`) is the minimal size of a generating set. -/
def IsDMaximal (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∀ [Finite G] (H : Subgroup G), H < ⊤ → Group.rank ↥H < Group.rank G

/-- Definitional unfolding of `IsDMaximal`. -/
lemma isDMaximal_def (G : Type*) [Group G] :
    IsDMaximal G =
      (Finite G ∧ ∀ [Finite G] (H : Subgroup G), H < ⊤ → Group.rank ↥H < Group.rank G) :=
  rfl

/-- Equivalence characterization of `IsDMaximal`. -/
@[simp, grind =]
lemma isDMaximal_iff {G : Type*} [Group G] :
    IsDMaximal G ↔
      Finite G ∧ ∀ [Finite G] (H : Subgroup G), H < ⊤ → Group.rank ↥H < Group.rank G :=
  Iff.rfl

/-- For a finite group $G$, `IsDMaximal G` holds if and only if every proper subgroup $H < G$ has
strictly smaller generator rank than $G$. -/
lemma isDMaximal_iff_of_finite {G : Type*} [Group G] [Finite G] :
    IsDMaximal G ↔ ∀ H : Subgroup G, H < ⊤ → Group.rank ↥H < Group.rank G :=
  ⟨fun h H hH ↦ h.2 H hH, fun h ↦ ⟨‹Finite G›, fun {_} H hH ↦ h H hH⟩⟩

/-- A $d$-maximal group is finite. -/
theorem IsDMaximal.finite {G : Type*} [Group G] (hG : IsDMaximal G) : Finite G :=
  hG.1

/-- Every proper subgroup $H < G$ of a finite $d$-maximal group satisfies $d(H) < d(G)$. -/
theorem IsDMaximal.rank_lt {G : Type*} [Group G] [Finite G] (hG : IsDMaximal G)
    {H : Subgroup G} (hH : H < ⊤) : Group.rank ↥H < Group.rank G :=
  hG.2 H hH

/-- $d$-maximality transfers along group isomorphisms. -/
theorem IsDMaximal.of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (hG : IsDMaximal G) : IsDMaximal G' := by
  have : Finite G := hG.finite
  have : Finite G' := Finite.of_equiv G e.toEquiv
  refine isDMaximal_iff_of_finite.mpr fun H' hH' ↦ ?_
  have hH : H'.comap (e : G →* G') < ⊤ := comap_lt_top_of_surjective e.surjective hH'
  calc Group.rank ↥H'
      = Group.rank ↥(H'.comap (e : G →* G')) :=
        (Group.rank_congr (subgroupComapMulEquiv e H')).symm
    _ < Group.rank G := hG.rank_lt hH
    _ = Group.rank G' := Group.rank_congr e

/-- $d$-maximality is invariant under group isomorphism. -/
theorem isDMaximal_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    IsDMaximal G ↔ IsDMaximal G' :=
  ⟨IsDMaximal.of_mulEquiv e, IsDMaximal.of_mulEquiv e.symm⟩

/-- In a $d$-maximal finite $p$-group $G$ ($p$ prime), every proper subgroup $H < G$ satisfies
$[H : \Phi(H)] < [G : \Phi(G)]$. -/
theorem IsDMaximal.lt_index_frattini_of_isPGroup {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) (hD : IsDMaximal G) {H : Subgroup G} (hH : H < ⊤) :
    (frattini ↥H).index < (frattini G).index := by
  have : Finite G := hD.finite
  have : Fact p.Prime := ⟨hp⟩
  rw [(hP.to_subgroup H).index_frattini_eq_pow_rank, hP.index_frattini_eq_pow_rank]
  exact Nat.pow_lt_pow_right hp.one_lt (hD.rank_lt hH)

/-- In a finite $p$-group $G$ ($p$ prime), $G$ is $d$-maximal if and only if
$[H : \Phi(H)] < [G : \Phi(G)]$ for every proper subgroup $H < G$. -/
theorem isDMaximal_iff_index_frattini_lt {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) [Finite G] :
    IsDMaximal G ↔ ∀ H : Subgroup G, H < ⊤ → (frattini ↥H).index < (frattini G).index := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isDMaximal_iff_of_finite]
  refine forall₂_congr fun H _ ↦ ?_
  rw [(hP.to_subgroup H).index_frattini_eq_pow_rank, hP.index_frattini_eq_pow_rank]
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).symm

/-- Any quotient of a $d$-maximal group $G$ by a normal subgroup $N \le \Phi(G)$ is $d$-maximal. -/
theorem IsDMaximal.quotient {G : Type*} [Group G] (hG : IsDMaximal G)
    {N : Subgroup G} [N.Normal] (hN : N ≤ frattini G) : IsDMaximal (G ⧸ N) := by
  have : Finite G := hG.finite
  let qFactor : G ⧸ N →* G ⧸ frattini G :=
    QuotientGroup.lift N (QuotientGroup.mk' (frattini G)) (by rwa [QuotientGroup.ker_mk'])
  have hqFactor : Function.Surjective qFactor :=
    QuotientGroup.lift_surjective_of_surjective N _ (QuotientGroup.mk'_surjective _)
      (by rwa [QuotientGroup.ker_mk'])
  have hrank : Group.rank (G ⧸ N) = Group.rank G := by
    apply le_antisymm
    · exact Group.rank_le_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    · rw [← Group.rank_quotient_frattini]
      exact Group.rank_le_of_surjective qFactor hqFactor
  refine isDMaximal_iff_of_finite.mpr fun K hK ↦ ?_
  have hH : K.comap (QuotientGroup.mk' N) < ⊤ :=
    comap_lt_top_of_surjective (QuotientGroup.mk'_surjective N) hK
  have hle : Group.rank ↥K ≤ Group.rank ↥(K.comap (QuotientGroup.mk' N)) :=
    Group.rank_le_of_surjective ((QuotientGroup.mk' N).subgroupComap K)
      (MonoidHom.subgroupComap_surjective (QuotientGroup.mk' N) K
        (QuotientGroup.mk'_surjective N))
  exact hle.trans_lt (hrank ▸ hG.rank_lt hH)

end DMaximal

/-! ### Extremal ab-maximal and $d$-maximal $p$-groups -/

section Extremal

/-- A group $G$ is an *extremal ab-maximal $p$-group* if it is a nonabelian ab-maximal $p$-group
satisfying $[G : G'] = |G'| p^3$. -/
def IsExtremalAbMaximal (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧ ¬ IsMulCommutative G ∧ IsAbMaximal G ∧
    (commutator G).index = Nat.card ↥(commutator G) * p ^ 3

/-- Definitional unfolding of `IsExtremalAbMaximal`. -/
lemma isExtremalAbMaximal_def (p : ℕ) (G : Type*) [Group G] :
    IsExtremalAbMaximal p G =
      (IsPGroup p G ∧ ¬ IsMulCommutative G ∧ IsAbMaximal G ∧
        (commutator G).index = Nat.card ↥(commutator G) * p ^ 3) :=
  rfl

/-- Equivalence characterization of `IsExtremalAbMaximal`. -/
@[simp, grind =]
lemma isExtremalAbMaximal_iff {p : ℕ} {G : Type*} [Group G] :
    IsExtremalAbMaximal p G ↔
      IsPGroup p G ∧ ¬ IsMulCommutative G ∧ IsAbMaximal G ∧
        (commutator G).index = Nat.card ↥(commutator G) * p ^ 3 :=
  Iff.rfl

/-- An extremal ab-maximal $p$-group is a $p$-group. -/
theorem IsExtremalAbMaximal.isPGroup {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalAbMaximal p G) : IsPGroup p G :=
  hG.1

/-- An extremal ab-maximal $p$-group is nonabelian. -/
theorem IsExtremalAbMaximal.not_isMulCommutative {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalAbMaximal p G) : ¬ IsMulCommutative G :=
  hG.2.1

/-- An extremal ab-maximal $p$-group is ab-maximal. -/
theorem IsExtremalAbMaximal.isAbMaximal {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalAbMaximal p G) : IsAbMaximal G :=
  hG.2.2.1

/-- An extremal ab-maximal $p$-group is finite. -/
theorem IsExtremalAbMaximal.finite {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalAbMaximal p G) : Finite G :=
  hG.isAbMaximal.finite

/-- An extremal ab-maximal $p$-group satisfies $[G : G'] = |G'| p^3$. -/
theorem IsExtremalAbMaximal.index_commutator_eq {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalAbMaximal p G) :
    (commutator G).index = Nat.card ↥(commutator G) * p ^ 3 :=
  hG.2.2.2

/-- An extremal ab-maximal $p$-group satisfies $|G| = |G'|^2 p^3$. -/
theorem IsExtremalAbMaximal.natCard_eq {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalAbMaximal p G) : Nat.card G = Nat.card ↥(commutator G) ^ 2 * p ^ 3 := by
  rw [← (commutator G).card_mul_index, hG.index_commutator_eq, sq]
  ring

/-- Extremal ab-maximality transfers along group isomorphisms. -/
theorem IsExtremalAbMaximal.of_mulEquiv {p : ℕ} {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (hG : IsExtremalAbMaximal p G) : IsExtremalAbMaximal p G' := by
  refine ⟨hG.isPGroup.of_equiv e, not_isMulCommutative_of_mulEquiv e hG.not_isMulCommutative,
    hG.isAbMaximal.of_mulEquiv e, ?_⟩
  rw [index_commutator_eq_of_mulEquiv e, natCard_commutator_eq_of_mulEquiv e]
  exact hG.index_commutator_eq

/-- Extremal ab-maximality is invariant under group isomorphism. -/
theorem isExtremalAbMaximal_congr {p : ℕ} {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : IsExtremalAbMaximal p G ↔ IsExtremalAbMaximal p G' :=
  ⟨IsExtremalAbMaximal.of_mulEquiv e, IsExtremalAbMaximal.of_mulEquiv e.symm⟩

/-- A group $G$ is an *extremal $d$-maximal $p$-group* if it is a nonabelian $d$-maximal
$p$-group satisfying $[G : G'] = |G'| p^2$. -/
def IsExtremalDMaximal (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧ ¬ IsMulCommutative G ∧ IsDMaximal G ∧
    (commutator G).index = Nat.card ↥(commutator G) * p ^ 2

/-- Definitional unfolding of `IsExtremalDMaximal`. -/
lemma isExtremalDMaximal_def (p : ℕ) (G : Type*) [Group G] :
    IsExtremalDMaximal p G =
      (IsPGroup p G ∧ ¬ IsMulCommutative G ∧ IsDMaximal G ∧
        (commutator G).index = Nat.card ↥(commutator G) * p ^ 2) :=
  rfl

/-- Equivalence characterization of `IsExtremalDMaximal`. -/
@[simp, grind =]
lemma isExtremalDMaximal_iff {p : ℕ} {G : Type*} [Group G] :
    IsExtremalDMaximal p G ↔
      IsPGroup p G ∧ ¬ IsMulCommutative G ∧ IsDMaximal G ∧
        (commutator G).index = Nat.card ↥(commutator G) * p ^ 2 :=
  Iff.rfl

/-- An extremal $d$-maximal $p$-group is a $p$-group. -/
theorem IsExtremalDMaximal.isPGroup {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalDMaximal p G) : IsPGroup p G :=
  hG.1

/-- An extremal $d$-maximal $p$-group is nonabelian. -/
theorem IsExtremalDMaximal.not_isMulCommutative {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalDMaximal p G) : ¬ IsMulCommutative G :=
  hG.2.1

/-- An extremal $d$-maximal $p$-group is $d$-maximal. -/
theorem IsExtremalDMaximal.isDMaximal {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalDMaximal p G) : IsDMaximal G :=
  hG.2.2.1

/-- An extremal $d$-maximal $p$-group is finite. -/
theorem IsExtremalDMaximal.finite {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalDMaximal p G) : Finite G :=
  hG.isDMaximal.finite

/-- An extremal $d$-maximal $p$-group satisfies $[G : G'] = |G'| p^2$. -/
theorem IsExtremalDMaximal.index_commutator_eq {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalDMaximal p G) :
    (commutator G).index = Nat.card ↥(commutator G) * p ^ 2 :=
  hG.2.2.2

/-- An extremal $d$-maximal $p$-group satisfies $|G| = |G'|^2 p^2$. -/
theorem IsExtremalDMaximal.natCard_eq {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtremalDMaximal p G) : Nat.card G = Nat.card ↥(commutator G) ^ 2 * p ^ 2 := by
  rw [← (commutator G).card_mul_index, hG.index_commutator_eq, sq]
  ring

/-- Extremal $d$-maximality transfers along group isomorphisms. -/
theorem IsExtremalDMaximal.of_mulEquiv {p : ℕ} {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (hG : IsExtremalDMaximal p G) : IsExtremalDMaximal p G' := by
  refine ⟨hG.isPGroup.of_equiv e, not_isMulCommutative_of_mulEquiv e hG.not_isMulCommutative,
    hG.isDMaximal.of_mulEquiv e, ?_⟩
  rw [index_commutator_eq_of_mulEquiv e, natCard_commutator_eq_of_mulEquiv e]
  exact hG.index_commutator_eq

/-- Extremal $d$-maximality is invariant under group isomorphism. -/
theorem isExtremalDMaximal_congr {p : ℕ} {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : IsExtremalDMaximal p G ↔ IsExtremalDMaximal p G' :=
  ⟨IsExtremalDMaximal.of_mulEquiv e, IsExtremalDMaximal.of_mulEquiv e.symm⟩

end Extremal

/-! ### Higman class $\mathcal{H}_p(n, m)$ -/

section HigmanClass

/-- The Higman class $\mathcal{H}_p(n, m)$ of finite $p$-groups $G$ such that $\Phi(G)$ is
central and elementary abelian with $[G : \Phi(G)] = p^n$ and $|\Phi(G)| = p^m$. -/
def HigmanClass (p n m : ℕ) (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧ Finite G ∧ frattini G ≤ Subgroup.center G ∧
    (frattini G).IsElemAbelian p ∧ (frattini G).index = p ^ n ∧ Nat.card ↥(frattini G) = p ^ m

/-- Definitional unfolding of `HigmanClass`. -/
lemma higmanClass_def (p n m : ℕ) (G : Type*) [Group G] :
    HigmanClass p n m G =
      (IsPGroup p G ∧ Finite G ∧ frattini G ≤ Subgroup.center G ∧
        (frattini G).IsElemAbelian p ∧ (frattini G).index = p ^ n ∧
        Nat.card ↥(frattini G) = p ^ m) :=
  rfl

/-- Equivalence characterization of `HigmanClass`. -/
@[simp, grind =]
lemma higmanClass_iff {p n m : ℕ} {G : Type*} [Group G] :
    HigmanClass p n m G ↔
      IsPGroup p G ∧ Finite G ∧ frattini G ≤ Subgroup.center G ∧
        (frattini G).IsElemAbelian p ∧ (frattini G).index = p ^ n ∧
        Nat.card ↥(frattini G) = p ^ m :=
  Iff.rfl

/-- A group in `HigmanClass p n m` is a $p$-group. -/
theorem HigmanClass.isPGroup {p n m : ℕ} {G : Type*} [Group G] (hG : HigmanClass p n m G) :
    IsPGroup p G :=
  hG.1

/-- A group in `HigmanClass p n m` is finite. -/
theorem HigmanClass.finite {p n m : ℕ} {G : Type*} [Group G] (hG : HigmanClass p n m G) :
    Finite G :=
  hG.2.1

/-- A group in `HigmanClass p n m` has central Frattini subgroup $\Phi(G) \le Z(G)$. -/
theorem HigmanClass.frattini_le_center {p n m : ℕ} {G : Type*} [Group G]
    (hG : HigmanClass p n m G) : frattini G ≤ Subgroup.center G :=
  hG.2.2.1

/-- A group in `HigmanClass p n m` has elementary abelian Frattini subgroup. -/
theorem HigmanClass.isElemAbelian_frattini {p n m : ℕ} {G : Type*} [Group G]
    (hG : HigmanClass p n m G) : (frattini G).IsElemAbelian p :=
  hG.2.2.2.1

/-- A group in `HigmanClass p n m` satisfies $[G : \Phi(G)] = p^n$. -/
theorem HigmanClass.index_frattini_eq {p n m : ℕ} {G : Type*} [Group G]
    (hG : HigmanClass p n m G) : (frattini G).index = p ^ n :=
  hG.2.2.2.2.1

/-- A group in `HigmanClass p n m` satisfies $|\Phi(G)| = p^m$. -/
theorem HigmanClass.natCard_frattini_eq {p n m : ℕ} {G : Type*} [Group G]
    (hG : HigmanClass p n m G) : Nat.card ↥(frattini G) = p ^ m :=
  hG.2.2.2.2.2

/-- A group in `HigmanClass p n m` has order $|G| = p^{n + m}$. -/
theorem HigmanClass.natCard_eq {p n m : ℕ} {G : Type*} [Group G]
    (hG : HigmanClass p n m G) : Nat.card G = p ^ (n + m) := by
  rw [← (frattini G).card_mul_index, hG.natCard_frattini_eq, hG.index_frattini_eq,
    ← pow_add, add_comm]

/-- For prime $p$, a group in `HigmanClass p n m` has generator rank $d(G) = n$. -/
theorem HigmanClass.rank_eq {p n m : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : HigmanClass p n m G) :
    have : Finite G := hG.finite
    Group.rank G = n := by
  have : Finite G := hG.finite
  have : Fact p.Prime := ⟨hp⟩
  have hpow : p ^ Group.rank G = p ^ n := by
    rw [← hG.isPGroup.index_frattini_eq_pow_rank, hG.index_frattini_eq]
  exact Nat.pow_right_injective hp.two_le hpow

/-- Membership in `HigmanClass p n m` transfers along group isomorphisms. -/
theorem HigmanClass.of_mulEquiv {p n m : ℕ} {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (hG : HigmanClass p n m G) : HigmanClass p n m G' := by
  have : Finite G := hG.finite
  refine ⟨hG.isPGroup.of_equiv e, Finite.of_equiv G e.toEquiv, ?_, ?_, ?_, ?_⟩
  · calc frattini G' = (frattini G).map (e : G →* G') := (map_frattini_eq_of_mulEquiv e).symm
      _ ≤ (Subgroup.center G).map (e : G →* G') := Subgroup.map_mono hG.frattini_le_center
      _ ≤ Subgroup.center G' := map_center_le_of_mulEquiv e
  · rw [← map_frattini_eq_of_mulEquiv e]
    exact hG.isElemAbelian_frattini.map (e : G →* G')
  · rw [← map_frattini_eq_of_mulEquiv e, Subgroup.index_map_equiv]
    exact hG.index_frattini_eq
  · rw [natCard_frattini_eq_of_mulEquiv e]
    exact hG.natCard_frattini_eq

/-- Membership in `HigmanClass p n m` is invariant under group isomorphism. -/
theorem higmanClass_congr {p n m : ℕ} {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    HigmanClass p n m G ↔ HigmanClass p n m G' :=
  ⟨HigmanClass.of_mulEquiv e, HigmanClass.of_mulEquiv e.symm⟩

end HigmanClass

/-! ### Cross-concept lemmas and intended-domain checks -/

section CrossConcept

/-- In a finite $p$-group $G$ ($p$ prime) satisfying $g^p = 1$ for all $g \in G$, the Frattini
subgroup coincides with the derived subgroup: $\Phi(G) = [G, G]$. -/
theorem frattini_eq_commutator_of_forall_pow_eq_one {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) [Finite G] (hpow : ∀ g : G, g ^ p = 1) :
    frattini G = commutator G := by
  have : Fact p.Prime := ⟨hp⟩
  have hagemo : (⊤ : Subgroup G).agemo p 1 = ⊥ :=
    le_bot_iff.mp (Subgroup.agemo_le_iff.mpr fun g _ ↦ by
      rw [pow_one, Subgroup.mem_bot]
      exact hpow g)
  rw [hP.frattini_eq_top_agemo_sup_commutator, hagemo, bot_sup_eq]

/-- For a finite $p$-group $G$ ($p$ prime) satisfying $g^p = 1$ for all $g \in G$, ab-maximality
and $d$-maximality are equivalent. -/
theorem isAbMaximal_iff_isDMaximal_of_pow_eq_one {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) [Finite G] (hpow : ∀ g : G, g ^ p = 1) :
    IsAbMaximal G ↔ IsDMaximal G := by
  have hfratG : frattini G = commutator G :=
    frattini_eq_commutator_of_forall_pow_eq_one hp hP hpow
  have hfratH : ∀ H : Subgroup G, frattini ↥H = commutator ↥H := fun H ↦
    frattini_eq_commutator_of_forall_pow_eq_one hp (hP.to_subgroup H)
      fun x ↦ Subtype.ext (hpow x.1)
  rw [isAbMaximal_iff, isDMaximal_iff_index_frattini_lt hp hP]
  refine ⟨fun ⟨_, h⟩ H hH ↦ ?_, fun h ↦ ⟨‹Finite G›, fun H hH ↦ ?_⟩⟩
  · rw [hfratH H, hfratG]
    exact h H hH
  · rw [← hfratH H, ← hfratG]
    exact h H hH

/-- For a finite $p$-group $G$ ($p$ prime) whose exponent divides $p$, ab-maximality and
$d$-maximality are equivalent. -/
theorem isAbMaximal_iff_isDMaximal_of_exponent_dvd {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) [Finite G] (hexp : Monoid.exponent G ∣ p) :
    IsAbMaximal G ↔ IsDMaximal G :=
  isAbMaximal_iff_isDMaximal_of_pow_eq_one hp hP
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp)

/-- Every nontrivial finite $p$-group $G$ ($p$ prime) has proper Frattini subgroup
$\Phi(G) < G$. -/
theorem frattini_lt_top_of_isPGroup_of_nontrivial {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) [Finite G] [Nontrivial G] :
    frattini G < ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hidx : (frattini G).index = 1 := htop ▸ Subgroup.index_top
  rw [hP.index_frattini_eq_pow_rank] at hidx
  have hgt : 1 < p ^ Group.rank G := one_lt_pow₀ hp.one_lt (Group.rank_pos G).ne'
  omega

/-- Every nontrivial finite $p$-group $G$ ($p$ prime) has proper derived subgroup $[G, G] < G$. -/
theorem commutator_lt_top_of_isPGroup_of_nontrivial {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) [Finite G] [Nontrivial G] :
    commutator G < ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  exact lt_of_le_of_lt hP.commutator_le_frattini
    (frattini_lt_top_of_isPGroup_of_nontrivial hp hP)

/-- Every finite commutative group is ab-maximal. -/
theorem isAbMaximal_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] : IsAbMaximal G := by
  refine ⟨‹Finite G›, fun H hH ↦ ?_⟩
  have hHcomm : IsMulCommutative ↥H := inferInstance
  rw [commutator_eq_bot (G := ↥H), commutator_eq_bot (G := G),
    Subgroup.index_bot, Subgroup.index_bot]
  calc Nat.card ↥H = Nat.card ↥H * 1 := (mul_one _).symm
    _ < Nat.card ↥H * H.index :=
      Nat.mul_lt_mul_of_pos_left (Subgroup.one_lt_index_of_ne_top hH.ne) Nat.card_pos
    _ = Nat.card G := H.card_mul_index

end CrossConcept

section Witnesses

private lemma card_multiplicative_fin_two_zmod {p : ℕ} (hp : p.Prime) :
    Nat.card (Multiplicative (Fin 2 → ZMod p)) = p ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private lemma pow_prime_multiplicative_fin_two_zmod (p : ℕ)
    (g : Multiplicative (Fin 2 → ZMod p)) : g ^ p = 1 := by
  rw [← ofAdd_toAdd g, ← ofAdd_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod p) p (Multiplicative.toAdd g),
    ZMod.natCast_self p, zero_smul, ofAdd_zero]

/-- For every prime $p$, the elementary abelian group $C_p^2$ is a $p$-group. -/
theorem isPGroup_multiplicative_fin_two_zmod {p : ℕ} (hp : p.Prime) :
    IsPGroup p (Multiplicative (Fin 2 → ZMod p)) :=
  IsPGroup.of_card (n := 2) (card_multiplicative_fin_two_zmod hp)

/-- For every prime $p$, the elementary abelian group $C_p^2$ is ab-maximal. -/
theorem isAbMaximal_multiplicative_fin_two_zmod {p : ℕ} (hp : p.Prime) :
    IsAbMaximal (Multiplicative (Fin 2 → ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact isAbMaximal_of_isMulCommutative

/-- For every prime $p$, the elementary abelian group $C_p^2$ is $d$-maximal. -/
theorem isDMaximal_multiplicative_fin_two_zmod {p : ℕ} (hp : p.Prime) :
    IsDMaximal (Multiplicative (Fin 2 → ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact (isAbMaximal_iff_isDMaximal_of_pow_eq_one hp
    (isPGroup_multiplicative_fin_two_zmod hp)
    (pow_prime_multiplicative_fin_two_zmod p)).mp
    (isAbMaximal_multiplicative_fin_two_zmod hp)

/-- For every prime $p$, $C_p^2$ belongs to the Higman class $\mathcal{H}_p(2, 0)$. -/
theorem higmanClass_multiplicative_fin_two_zmod {p : ℕ} (hp : p.Prime) :
    HigmanClass p 2 0 (Multiplicative (Fin 2 → ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hP := isPGroup_multiplicative_fin_two_zmod hp
  have hfrat : frattini (Multiplicative (Fin 2 → ZMod p)) = ⊥ :=
    hP.frattini_eq_bot_iff.mpr ⟨inferInstance, pow_prime_multiplicative_fin_two_zmod p⟩
  refine ⟨hP, inferInstance, hfrat ▸ bot_le,
    hfrat ▸ Subgroup.isElemAbelian_bot p _, ?_, ?_⟩
  · rw [hfrat, Subgroup.index_bot, card_multiplicative_fin_two_zmod hp]
  · rw [hfrat, Subgroup.card_bot, pow_zero]

/-- For every prime $p$, the cyclic group $C_{p^2}$ is ab-maximal. -/
theorem isAbMaximal_multiplicative_zmod_sq {p : ℕ} (hp : p.Prime) :
    IsAbMaximal (Multiplicative (ZMod (p ^ 2))) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  exact isAbMaximal_of_isMulCommutative

/-- For every prime $p$, the cyclic group $C_{p^2}$ is not $d$-maximal (witnessed by its
subgroup of order $p$, which also has rank $1$), separating ab-maximality from $d$-maximality. -/
theorem not_isDMaximal_multiplicative_zmod_sq {p : ℕ} (hp : p.Prime) :
    ¬ IsDMaximal (Multiplicative (ZMod (p ^ 2))) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let G := Multiplicative (ZMod (p ^ 2))
  let x : G := Multiplicative.ofAdd (p : ZMod (p ^ 2))
  let H : Subgroup G := Subgroup.zpowers x
  have hxpow : x ^ p = 1 := by
    change Multiplicative.ofAdd (p • (p : ZMod (p ^ 2))) = 1
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self, ofAdd_zero]
  have hxne : x ≠ 1 := fun h ↦ by
    have hz : (p : ZMod (p ^ 2)) = 0 := congrArg Multiplicative.toAdd h
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hz
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  have hord : orderOf x = p := orderOf_eq_prime hxpow hxne
  have hcardH : Nat.card ↥H = p := (Nat.card_zpowers x).trans hord
  have hcardG : Nat.card G = p ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hHlt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have heq : Nat.card ↥H = Nat.card G := by rw [htop, Subgroup.card_top]
    rw [hcardH, hcardG] at heq
    nlinarith [hp.two_le]
  have hHnt : Nontrivial ↥H :=
    ⟨⟨⟨x, Subgroup.mem_zpowers x⟩, 1, fun h ↦ hxne (congrArg Subtype.val h)⟩⟩
  have hHcyc : IsCyclic ↥H := inferInstance
  have hrankH : Group.rank ↥H = 1 := Group.isCyclic_iff_rank_eq_one.mp hHcyc
  have hGnt : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardG]; nlinarith [hp.two_le])
  have hGcyc : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨Multiplicative.ofAdd (1 : ZMod (p ^ 2)), (Subgroup.eq_top_iff' _).mpr fun y ↦ by
      refine ⟨(y.toAdd.val : ℤ), ?_⟩
      change Multiplicative.ofAdd ((y.toAdd.val : ℤ) • (1 : ZMod (p ^ 2))) = y
      rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
  have hrankG : Group.rank G = 1 := Group.isCyclic_iff_rank_eq_one.mp hGcyc
  intro hD
  have hlt := hD.rank_lt hHlt
  dsimp [G] at hrankG
  rw [hrankH, hrankG] at hlt
  exact Nat.lt_irrefl 1 hlt

private lemma isPGroup_two_dihedralGroup_four : IsPGroup 2 (DihedralGroup 4) :=
  IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)

/-- The dihedral group $D_8$ (`DihedralGroup 4`) lies in the Higman class
$\mathcal{H}_2(2, 1)$. -/
theorem higmanClass_dihedralGroup_four : HigmanClass 2 2 1 (DihedralGroup 4) := by
  refine ⟨isPGroup_two_dihedralGroup_four, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [frattini_dihedralGroup_four, Subgroup.zpowers_le, Subgroup.mem_center_iff]
    intro g
    rcases g with i | i <;> fin_cases i <;> decide
  · rw [frattini_dihedralGroup_four]
    refine ⟨inferInstance, fun x hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      show (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 by decide, one_zpow]
  · have hmul := (frattini (DihedralGroup 4)).card_mul_index
    rw [natCard_frattini_dihedralGroup_four, DihedralGroup.nat_card] at hmul
    omega
  · rw [natCard_frattini_dihedralGroup_four, pow_one]

/-- The dihedral group $D_8$ (`DihedralGroup 4`) is not ab-maximal (witnessed by its cyclic
rotation subgroup of order $4$). -/
theorem not_isAbMaximal_dihedralGroup_four : ¬ IsAbMaximal (DihedralGroup 4) := by
  let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r 1)
  have hord : orderOf (DihedralGroup.r (1 : ZMod 4)) = 4 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos ↦ ?_⟩
    interval_cases m <;> decide
  have hcardH : Nat.card ↥H = 4 := (Nat.card_zpowers _).trans hord
  have hHlt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have heq : Nat.card ↥H = Nat.card (DihedralGroup 4) := by rw [htop, Subgroup.card_top]
    rw [hcardH, DihedralGroup.nat_card] at heq
    contradiction
  have hcommH : IsMulCommutative ↥H := inferInstance
  have hidxH : (commutator ↥H).index = 4 := by
    rw [commutator_eq_bot (G := ↥H), Subgroup.index_bot, hcardH]
  have hle : frattini (DihedralGroup 4) ≤ commutator (DihedralGroup 4) := by
    rw [frattini_dihedralGroup_four, Subgroup.zpowers_le]
    have hcomm :
        DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr (0 : ZMod 4) *
          (DihedralGroup.r (1 : ZMod 4))⁻¹ * (DihedralGroup.sr (0 : ZMod 4))⁻¹ =
          DihedralGroup.r 2 := by
      decide
    exact hcomm ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hdvd : (commutator (DihedralGroup 4)).index ∣ (frattini (DihedralGroup 4)).index :=
    Subgroup.index_dvd_of_le hle
  rw [higmanClass_dihedralGroup_four.index_frattini_eq] at hdvd
  have hleG : (commutator (DihedralGroup 4)).index ≤ 4 :=
    Nat.le_of_dvd (by decide) hdvd
  intro hAb
  have hlt := hAb.index_commutator_lt hHlt
  omega

private lemma mem_klein_dihedralGroup_four {x : DihedralGroup 4}
    (hx : x ∈ Subgroup.closure
      ({DihedralGroup.r (2 : ZMod 4), DihedralGroup.sr 0} : Set (DihedralGroup 4))) :
    x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact Or.inr (Or.inl rfl)
    · rw [Set.mem_singleton_iff] at hy
      exact Or.inr (Or.inr (Or.inl hy))
  | one => exact Or.inl rfl
  | mul a b _ _ ha hb =>
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> decide
  | inv a _ ha =>
    rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- The dihedral group $D_8$ (`DihedralGroup 4`) is not $d$-maximal (witnessed by its Klein
four-subgroup $\langle r^2, s \rangle$ of rank $2 = d(D_8)$). -/
theorem not_isDMaximal_dihedralGroup_four : ¬ IsDMaximal (DihedralGroup 4) := by
  let H : Subgroup (DihedralGroup 4) :=
    Subgroup.closure {DihedralGroup.r (2 : ZMod 4), DihedralGroup.sr 0}
  have hr2 : DihedralGroup.r (2 : ZMod 4) ∈ H :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hHlt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem : DihedralGroup.r (1 : ZMod 4) ∈ H := htop ▸ Subgroup.mem_top _
    rcases mem_klein_dihedralGroup_four hmem with h | h | h | h <;> revert h <;> decide
  have hsq : ∀ x : ↥H, x ^ 2 = 1 := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    simp only [Subgroup.coe_pow, OneMemClass.coe_one]
    rcases mem_klein_dihedralGroup_four hx with rfl | rfl | rfl | rfl <;> decide
  have hnotCyc : ¬ IsCyclic ↥H := fun hcyc ↦ by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ↥H)
    have hpow2 : g ^ (2 : ℤ) = 1 := by exact_mod_cast hsq g
    have htwo : ∀ y : ↥H, y = 1 ∨ y = g := fun y ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
      rw [← hk]
      rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · left; rw [← two_mul, zpow_mul, hpow2, one_zpow]
      · right; rw [zpow_add, zpow_mul, zpow_one, hpow2, one_zpow, one_mul]
    have hy1 : (⟨DihedralGroup.r 2, hr2⟩ : ↥H) = g :=
      (htwo ⟨DihedralGroup.r 2, hr2⟩).resolve_left fun h ↦
        (by decide : DihedralGroup.r (2 : ZMod 4) ≠ 1) (congrArg Subtype.val h)
    have hy2 : (⟨DihedralGroup.sr 0, hsr0⟩ : ↥H) = g :=
      (htwo ⟨DihedralGroup.sr 0, hsr0⟩).resolve_left fun h ↦
        (by decide : DihedralGroup.sr (0 : ZMod 4) ≠ 1) (congrArg Subtype.val h)
    have heq : DihedralGroup.r (2 : ZMod 4) = DihedralGroup.sr 0 :=
      congrArg Subtype.val (hy1.trans hy2.symm)
    revert heq; decide
  have hrankH : 2 ≤ Group.rank ↥H := by
    by_contra hle
    exact hnotCyc (Group.isCyclic_iff_rank_le_one.mpr (by omega))
  intro hD
  have hlt := hD.rank_lt hHlt
  rw [rank_dihedralGroup_four] at hlt
  omega

end Witnesses

end Papers.arxiv_2502_05821

end
