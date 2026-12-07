module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strongly Irreducible Subshifts and Exponential Language Growth

This module formalizes Section 2.3 (strongly irreducible subshifts, finiteness of the shift kernel,
maximal separated subsets, and exponential language growth) of Barbieri, Carrasco-Vargas, and
Rivera-Burgos, *"The automorphism group of a strongly irreducible subshift on a group"*
(`arXiv:2501.14463`), under standard Lean axioms.

## Main declarations

* `IsKDisjoint`, `IsStronglyIrreducibleWith`, `IsStronglyIrreducible`, and
  `one_mem_of_isStronglyIrreducibleWith`.
* `lem_k_irreducible_main`: simultaneous extension of
  admissible patterns on any `K`-disjoint family of finite supports.
* `lem_fix_subset_const`,
  `finite_fixSubgroup_of_isStronglyIrreducible`, and `isFaithful_of_trivial_finite_normal`.
* `lem_separated_subset` and the finite-group counterexample
  `not_lem_separated_subset_without_one_mem` when `1 ∉ K`.
* `prop_lang_exponential` and
  `prop_lang_two_pow`.

## Source correspondence

* `main.tex` (`arXiv:2501.14463v2`, lines 348–422).

## Formalization Notes

* Lemma 2.10 (`main.tex:395-399`) omits the hypothesis `1 ∈ K` (used in the greedy covering step
  `F ⊆ U * K`); `not_lem_separated_subset_without_one_mem` exhibits a counterexample on
  `Multiplicative (ZMod 2)` with `K = {ofAdd 1}` and `F = univ`. Proposition 2.11
  (`prop_lang_exponential`) holds without assuming `1 ∈ K`, since `1 ∈ K` is automatic for
  non-trivial subshifts (`one_mem_of_isStronglyIrreducibleWith`) and singleton subshifts satisfy
  `1 ^ e = 1 ≤ |L_F(X)|`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_14463

open Set SymbolicDynamics.FullShift
open scoped Pointwise

section StronglyIrreducible

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- A family `(U i)_{i ∈ I}` of finite subsets of `G` is **`K`-disjoint** if `(U i) K ∩ U j = ∅`
whenever `i ≠ j`. -/
@[nolint defsWithUnderscore]
def IsKDisjoint (K : Finset G) {I : Type*} (U : I → Finset G) : Prop :=
  ∀ i j : I, i ≠ j → ∀ a ∈ U i, ∀ k ∈ K, a * k ∉ U j

/-- Definitional expansion of `IsKDisjoint`. -/
theorem isKDisjoint_def (K : Finset G) {I : Type*} (U : I → Finset G) :
    IsKDisjoint K U = ∀ i j : I, i ≠ j → ∀ a ∈ U i, ∀ k ∈ K, a * k ∉ U j := (rfl)

/-- Logical characterization of `IsKDisjoint`. -/
@[simp]
theorem isKDisjoint_iff {K : Finset G} {I : Type*} {U : I → Finset G} :
    IsKDisjoint K U ↔ ∀ i j : I, i ≠ j → ∀ a ∈ U i, ∀ k ∈ K, a * k ∉ U j := Iff.rfl

/-- A `G`-subshift `X` is **strongly irreducible with constant `K : Finset G`** if for all
`S, T : Finset G` with `S K ∩ T = ∅` and all `p ∈ lang X S`, `q ∈ lang X T`, there exists `x ∈ X`
extending both `p` and `q`. -/
@[nolint defsWithUnderscore]
def IsStronglyIrreducibleWith (X : MulSubshift A G) (K : Finset G) : Prop :=
  ∀ (S T : Finset G), (∀ s ∈ S, ∀ k ∈ K, s * k ∉ T) →
    ∀ p ∈ lang X S, ∀ q ∈ lang X T, ∃ x ∈ X, res S x = p ∧ res T x = q

/-- Definitional expansion of `IsStronglyIrreducibleWith`. -/
theorem isStronglyIrreducibleWith_def (X : MulSubshift A G) (K : Finset G) :
    IsStronglyIrreducibleWith X K = ∀ (S T : Finset G), (∀ s ∈ S, ∀ k ∈ K, s * k ∉ T) →
      ∀ p ∈ lang X S, ∀ q ∈ lang X T, ∃ x ∈ X, res S x = p ∧ res T x = q := (rfl)

/-- Logical characterization of `IsStronglyIrreducibleWith`. -/
@[simp]
theorem isStronglyIrreducibleWith_iff {X : MulSubshift A G} {K : Finset G} :
    IsStronglyIrreducibleWith X K ↔ ∀ (S T : Finset G), (∀ s ∈ S, ∀ k ∈ K, s * k ∉ T) →
      ∀ p ∈ lang X S, ∀ q ∈ lang X T, ∃ x ∈ X, res S x = p ∧ res T x = q := Iff.rfl

/-- Monotonicity of `IsStronglyIrreducibleWith` when enlarging the constant `K`. -/
theorem IsStronglyIrreducibleWith.mono {X : MulSubshift A G} {K₁ K₂ : Finset G}
    (h : IsStronglyIrreducibleWith X K₁) (hK : K₁ ⊆ K₂) : IsStronglyIrreducibleWith X K₂ :=
  fun S T hdisj ↦ h S T fun s hs k hk ↦ hdisj s hs k (hK hk)

/-- A `G`-subshift `X` is **strongly irreducible** if it admits some strong irreducibility
constant `K : Finset G`. -/
@[nolint defsWithUnderscore]
def IsStronglyIrreducible (X : MulSubshift A G) : Prop :=
  ∃ K : Finset G, IsStronglyIrreducibleWith X K

/-- Definitional expansion of `IsStronglyIrreducible`. -/
theorem isStronglyIrreducible_def (X : MulSubshift A G) :
    IsStronglyIrreducible X = ∃ K : Finset G, IsStronglyIrreducibleWith X K := (rfl)

/-- Logical characterization of `IsStronglyIrreducible`. -/
@[simp]
theorem isStronglyIrreducible_iff {X : MulSubshift A G} :
    IsStronglyIrreducible X ↔ ∃ K : Finset G, IsStronglyIrreducibleWith X K := Iff.rfl

/-- Every strong irreducibility constant `K` of a non-trivial subshift contains `1 : G`. -/
theorem one_mem_of_isStronglyIrreducibleWith {X : MulSubshift A G} {K : Finset G}
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K) : (1 : G) ∈ K := by
  by_contra h1
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := exists_ne_mem_lang_singleton_of_isNonTrivialSubshift hnt
  obtain ⟨x, _, hx₁, hx₂⟩ := hSI {1} {1}
    (fun s hs k hk hm ↦ h1 (by
      rw [Finset.mem_singleton.mp hs, one_mul] at hm
      exact (Finset.mem_singleton.mp hm) ▸ hk))
    p₁ hp₁ p₂ hp₂
  exact hne (by rw [← hx₁, ← hx₂])

/-- In a nonempty strongly irreducible subshift `X` with constant `K` over a `T2` compact
alphabet, any family of admissible patterns on a `K`-disjoint family of finite supports extends
simultaneously to a configuration `x ∈ X`. -/
theorem lem_k_irreducible_main [T2Space A] [CompactSpace A] {X : MulSubshift A G} {K : Finset G}
    (hSI : IsStronglyIrreducibleWith X K) (hne : (X : Set (G → A)).Nonempty)
    {I : Type*} {U : I → Finset G} (hdisj : IsKDisjoint K U)
    (p : ∀ i : I, U i → A) (hp : ∀ i : I, p i ∈ lang X (U i)) :
    ∃ x ∈ X, ∀ i : I, res (U i) x = p i := by
  classical
  have hfin : ∀ J : Finset I, ((X : Set (G → A)) ∩ ⋂ j ∈ J, cyl (U j) (p j)).Nonempty := by
    intro J
    induction J using Finset.induction with
    | empty =>
      rcases hne with ⟨x₀, hx₀⟩
      exact ⟨x₀, hx₀, by simp⟩
    | @insert i₀ J hi₀ ih =>
      rcases J.eq_empty_or_nonempty with rfl | hJne
      · obtain ⟨x, hx, hres⟩ := mem_lang_iff.mp (hp i₀)
        exact ⟨x, hx, by simp [hres]⟩
      · obtain ⟨y, hyX, hyJ⟩ := ih
        let T : Finset G := J.biUnion U
        have hST : ∀ s ∈ U i₀, ∀ k ∈ K, s * k ∉ T := by
          intro s hs k hk hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hmj⟩
          exact hdisj i₀ j (fun heq ↦ hi₀ (heq ▸ hj)) s hs k hk hmj
        obtain ⟨x, hxX, hxU, hxT⟩ :=
          hSI (U i₀) T hST (p i₀) (hp i₀) (res T y) (res_mem_lang hyX T)
        refine ⟨x, hxX, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjJ
        · exact mem_cyl_iff.mpr hxU
        · have hjy : y ∈ cyl (U j) (p j) := (Set.mem_iInter₂.mp hyJ) j hjJ
          rw [mem_cyl_iff] at hjy ⊢
          funext u
          have huT : u.1 ∈ T := Finset.mem_biUnion.mpr ⟨j, hjJ, u.2⟩
          have h1 := congrFun hxT ⟨u.1, huT⟩
          have h2 := congrFun hjy u
          simp only [res_apply] at h1 h2 ⊢
          exact h1.trans h2
  obtain ⟨x, hxX, hxI⟩ := X.isClosed.isCompact.inter_iInter_nonempty
    (fun i : I ↦ cyl (U i) (p i)) (fun i ↦ isClosed_cyl (U i) (p i)) hfin
  exact ⟨x, hxX, fun i ↦ mem_cyl_iff.mp (Set.mem_iInter.mp hxI i)⟩

/-- For any non-trivial strongly irreducible subshift `X` with constant `K`, the shift kernel
`fixSubgroup X` is contained in `K`. -/
theorem lem_fix_subset_const {X : MulSubshift A G} {K : Finset G}
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K) :
    (fixSubgroup X : Set G) ⊆ (K : Set G) := by
  intro g hg
  by_contra hgK
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := exists_ne_mem_lang_singleton_of_isNonTrivialSubshift hnt
  have hdisj : ∀ s ∈ ({1} : Finset G), ∀ k ∈ K, s * k ∉ ({g} : Finset G) := by
    intro s hs k hk hm
    rw [Finset.mem_singleton.mp hs, one_mul, Finset.mem_singleton] at hm
    exact hgK (hm ▸ hk)
  let q₂ : ({g} : Finset G) → A := fun _ ↦ p₂ ⟨1, Finset.mem_singleton_self 1⟩
  have hq₂ : q₂ ∈ lang X {g} := by
    obtain ⟨y, hy, hyres⟩ := mem_lang_iff.mp hp₂
    refine mem_lang_iff.mpr ⟨leftShift g y, mem_mulSubshift_leftShift_iff.mpr hy, funext fun t ↦ ?_⟩
    obtain ht : t.1 = g := Finset.mem_singleton.mp t.2
    have hval := congrFun hyres ⟨1, Finset.mem_singleton_self 1⟩
    simp [q₂, ht, ← hval]
  obtain ⟨x, hxX, hx1, hxg⟩ := hSI {1} {g} hdisj p₁ hp₁ q₂ hq₂
  have hfix : leftShift g⁻¹ x = x := mem_fixSubgroup_iff.mp ((fixSubgroup X).inv_mem hg) x hxX
  have hx1' : x 1 = p₁ ⟨1, Finset.mem_singleton_self 1⟩ := by
    simpa using congrFun hx1 ⟨1, by simp⟩
  have hxg' : x g = p₂ ⟨1, Finset.mem_singleton_self 1⟩ := by
    simpa [q₂] using congrFun hxg ⟨g, by simp⟩
  have heq : x g = x 1 := by simpa using congrFun hfix 1
  exact hne (hx1'.symm.trans (heq.symm.trans hxg'))

/-- `fixSubgroup X` is finite whenever `X` is non-trivial and strongly irreducible. -/
theorem finite_fixSubgroup_of_isStronglyIrreducible {X : MulSubshift A G}
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X) :
    (fixSubgroup X : Set G).Finite := by
  obtain ⟨K, hK⟩ := hSI
  exact K.finite_toSet.subset (lem_fix_subset_const hnt hK)

/-- If `G` has no non-trivial finite normal subgroups (for instance when `G` is torsion-free),
every non-trivial strongly irreducible `G`-subshift is faithful. -/
theorem isFaithful_of_trivial_finite_normal {X : MulSubshift A G}
    (hG : ∀ N : Subgroup G, N.Normal → (N : Set G).Finite → N = ⊥)
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducible X) : IsFaithful X := by
  rw [isFaithful_def]
  exact hG (fixSubgroup X) inferInstance (finite_fixSubgroup_of_isStronglyIrreducible hnt hSI)

/-- Maximal `K`-separated subset extraction: for finite sets `K, F ⊆ G` with `K` symmetric
(`(K : Set G)⁻¹ = (K : Set G)`) and `1 ∈ K`, there exists `U ⊆ F` with
`F.card ≤ U.card * K.card` whose singletons are `K`-disjoint. -/
theorem lem_separated_subset {K F : Finset G} (hKs : ∀ k ∈ K, k⁻¹ ∈ K) (h1K : (1 : G) ∈ K) :
    ∃ U ⊆ F, F.card ≤ U.card * K.card ∧ IsKDisjoint K (fun u : U ↦ ({u.1} : Finset G)) := by
  classical
  let P : Finset G → Prop := fun U ↦ U ⊆ F ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ k ∈ K, u * k ≠ v
  have hne : {U ∈ F.powerset | P U}.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset F, Finset.empty_subset F, by simp⟩⟩
  obtain ⟨U, hUmem, hUmax⟩ :=
    Finset.exists_maximalFor Finset.card {U ∈ F.powerset | P U} hne
  obtain ⟨_, hUF, hUdisj⟩ := Finset.mem_filter.mp hUmem
  have hsub : F ⊆ U * K := by
    intro h hhF
    by_contra hhUK
    have hhU : h ∉ U := fun hh ↦ hhUK (Finset.mem_mul.mpr ⟨h, hh, 1, h1K, mul_one h⟩)
    have hP' : P (insert h U) := by
      refine ⟨Finset.insert_subset hhF hUF, fun u hu v hv huv k hk huvk ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huU <;>
        rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact huv rfl
      · exact hhUK (Finset.mem_mul.mpr
          ⟨v, hvU, k⁻¹, hKs k hk, by rw [← huvk, mul_inv_cancel_right]⟩)
      · exact hhUK (Finset.mem_mul.mpr ⟨u, huU, k, hk, huvk⟩)
      · exact hUdisj u huU v hvU huv k hk huvk
    have hmem' : insert h U ∈ {W ∈ F.powerset | P W} :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP'.1, hP'⟩
    have hlt : U.card < (insert h U).card := by simp [hhU]
    exact Nat.lt_irrefl _ (hlt.trans_le (hUmax hmem' hlt.le))
  refine ⟨U, hUF, (Finset.card_le_card hsub).trans Finset.card_mul_le, ?_⟩
  intro i j hij a ha k hk hmem
  rw [Finset.mem_singleton.mp ha] at hmem
  exact hUdisj i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hij) k hk (Finset.mem_singleton.mp hmem)

/-- Counterexample when `1 ∉ K` in `lem_separated_subset`: on the cyclic group of order two
`Multiplicative (ZMod 2)`, `K = {ofAdd 1}` is nonempty and symmetric (`K⁻¹ = K`), yet for
`F = univ` (`F.card = 2`, `K.card = 1`) no `K`-disjoint subset `U ⊆ F` satisfies
`F.card ≤ U.card * K.card`. -/
theorem not_lem_separated_subset_without_one_mem :
    ∃ (K F : Finset (Multiplicative (ZMod 2))),
      K.Nonempty ∧ F.Nonempty ∧ (∀ k ∈ K, k⁻¹ ∈ K) ∧
      ¬ ∃ U ⊆ F, F.card ≤ U.card * K.card ∧
        IsKDisjoint K (fun u : U ↦ ({u.1} : Finset (Multiplicative (ZMod 2)))) := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg2 : g * g = 1 := Multiplicative.toAdd.injective (by decide)
  have hg_ne : g ≠ 1 := by decide
  refine ⟨{g}, Finset.univ, Finset.singleton_nonempty g, Finset.univ_nonempty, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_singleton.mp hk, inv_eq_of_mul_eq_one_right hg2]
    exact Finset.mem_singleton_self g
  · rintro ⟨U, _, hcard, hdisj⟩
    have hFcard : (Finset.univ : Finset (Multiplicative (ZMod 2))).card = 2 := by decide
    have hKcard : ({g} : Finset (Multiplicative (ZMod 2))).card = 1 := Finset.card_singleton g
    rw [hFcard, hKcard, mul_one] at hcard
    have hUeq : U = Finset.univ :=
      Finset.eq_univ_of_card U (le_antisymm (Finset.card_le_univ U) hcard)
    have h1U : (1 : Multiplicative (ZMod 2)) ∈ U := hUeq ▸ Finset.mem_univ _
    have hgU : g ∈ U := hUeq ▸ Finset.mem_univ _
    have hne : (⟨1, h1U⟩ : U) ≠ ⟨g, hgU⟩ := fun h ↦ hg_ne (Subtype.mk.inj h).symm
    exact hdisj ⟨1, h1U⟩ ⟨g, hgU⟩ hne 1 (Finset.mem_singleton_self 1) g
      (Finset.mem_singleton_self g) (by simp)

/-- Exponential language lower bound: for any nonempty strongly irreducible `G`-subshift `X` with
nonempty constant `K` over a finite discrete alphabet and any `F : Finset G`,
`|L_F(X)| ≥ |L_{{1}}(X)| ^ (|F| / (2 |K|))`. -/
theorem prop_lang_exponential [DiscreteTopology A] [Finite A]
    {X : MulSubshift A G} {K : Finset G} (hne : (X : Set (G → A)).Nonempty)
    (hSI : IsStronglyIrreducibleWith X K) (hK : K.Nonempty) (F : Finset G) :
    ((lang X ({1} : Finset G)).ncard : ℝ) ^ ((F.card : ℝ) / (2 * (K.card : ℝ))) ≤
      ((lang X F).ncard : ℝ) := by
  classical
  have hKpos : (0 : ℝ) < 2 * (K.card : ℝ) := by
    have : 0 < K.card := hK.card_pos
    positivity
  have hLF_pos : 1 ≤ (lang X F).ncard :=
    Set.Nonempty.ncard_pos (finite_lang X F) (lang_nonempty_iff.mpr hne)
  by_cases hnt : IsNonTrivialSubshift X
  · have h1K : (1 : G) ∈ K := one_mem_of_isStronglyIrreducibleWith hnt hSI
    let K' : Finset G := K ∪ K⁻¹
    have h1K' : (1 : G) ∈ K' := Finset.mem_union_left _ h1K
    have hK's : ∀ k ∈ K', k⁻¹ ∈ K' := by
      intro k hk
      rcases Finset.mem_union.mp hk with hkK | hkinv
      · exact Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa using hkK))
      · rcases Finset.mem_inv.mp hkinv with ⟨y, hyK, rfl⟩
        exact Finset.mem_union_left _ (by simpa using hyK)
    have hSI' : IsStronglyIrreducibleWith X K' := hSI.mono Finset.subset_union_left
    obtain ⟨U, hUF, hUcard, hUdisj⟩ := lem_separated_subset (F := F) hK's h1K'
    have hK'card : K'.card ≤ 2 * K.card := by
      calc K'.card ≤ K.card + (K⁻¹).card := Finset.card_union_le K K⁻¹
        _ = 2 * K.card := by rw [Finset.card_inv, two_mul]
    have hdiv : (F.card : ℝ) / (2 * (K.card : ℝ)) ≤ (U.card : ℝ) := by
      rw [div_le_iff₀ hKpos]
      have hnat : F.card ≤ U.card * (2 * K.card) :=
        hUcard.trans (Nat.mul_le_mul_left U.card hK'card)
      exact_mod_cast hnat
    have hL1 : 1 ≤ ((lang X ({1} : Finset G)).ncard : ℝ) := by
      have := two_le_ncard_lang_singleton hnt
      exact_mod_cast (by omega : 1 ≤ (lang X ({1} : Finset G)).ncard)
    have hrpow : ((lang X ({1} : Finset G)).ncard : ℝ) ^ ((F.card : ℝ) / (2 * (K.card : ℝ))) ≤
        ((lang X ({1} : Finset G)).ncard : ℝ) ^ (U.card : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hdiv
    have hUlang : (lang X ({1} : Finset G)).ncard ^ U.card ≤ (lang X U).ncard := by
      let _ : Fintype A := Fintype.ofFinite A
      let L₁ := (lang X ({1} : Finset G)).toFinite.toFinset
      let LU := (lang X U).toFinite.toFinset
      have hsurj_inj : ∃ φ : (U → L₁) → LU, Function.Injective φ := by
        have hex : ∀ σ : U → L₁, ∃ x ∈ X, ∀ u : U,
            x u.1 = (σ u).1 ⟨1, Finset.mem_singleton_self 1⟩ := by
          intro σ
          let pat : ∀ u : U, ({u.1} : Finset G) → A :=
            fun u _ ↦ (σ u).1 ⟨1, Finset.mem_singleton_self 1⟩
          have hpat : ∀ u : U, pat u ∈ lang X {u.1} := by
            intro u
            obtain ⟨y, hy, hyres⟩ := mem_lang_iff.mp ((Set.Finite.mem_toFinset _).mp (σ u).2)
            refine mem_lang_iff.mpr
              ⟨leftShift u.1 y, mem_mulSubshift_leftShift_iff.mpr hy, funext fun t ↦ ?_⟩
            obtain ht : t.1 = u.1 := Finset.mem_singleton.mp t.2
            have hv := congrFun hyres ⟨1, Finset.mem_singleton_self 1⟩
            simp [pat, ht, ← hv]
          obtain ⟨x, hxX, hxres⟩ := lem_k_irreducible_main hSI' hne hUdisj pat hpat
          refine ⟨x, hxX, fun u ↦ ?_⟩
          simpa [pat] using congrFun (hxres u) ⟨u.1, Finset.mem_singleton_self u.1⟩
        refine ⟨fun σ ↦ ⟨res U (hex σ).choose,
          (Set.Finite.mem_toFinset _).mpr (res_mem_lang (hex σ).choose_spec.1 U)⟩, ?_⟩
        intro σ₁ σ₂ hφ
        funext u
        apply Subtype.ext
        funext t
        obtain ht : t = ⟨1, Finset.mem_singleton_self 1⟩ :=
          Subtype.ext (Finset.mem_singleton.mp t.2)
        subst ht
        have heval := congrFun (Subtype.mk.inj hφ) u
        rw [res_apply, res_apply, (hex σ₁).choose_spec.2 u, (hex σ₂).choose_spec.2 u] at heval
        exact heval
      obtain ⟨φ, hφ⟩ := hsurj_inj
      have hcard_le : Fintype.card (U → L₁) ≤ Fintype.card LU := Fintype.card_le_of_injective φ hφ
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcard_le
      simpa [L₁, LU, Set.ncard_eq_toFinset_card'] using hcard_le
    have hUF_lang : (lang X U).ncard ≤ (lang X F).ncard := by
      have himg : lang X U = patSub hUF '' lang X F := by
        ext p
        constructor
        · intro hpU
          obtain ⟨x, hx, rfl⟩ := mem_lang_iff.mp hpU
          exact ⟨res F x, res_mem_lang hx F, patSub_res hUF x⟩
        · rintro ⟨q, hq, rfl⟩
          exact patSub_mem_lang hUF hq
      rw [himg]
      exact Set.ncard_image_le (finite_lang X F)
    have hcomb : ((lang X ({1} : Finset G)).ncard : ℝ) ^ (U.card : ℝ) ≤ ((lang X F).ncard : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hUlang.trans hUF_lang
    exact hrpow.trans hcomb
  · rw [isNonTrivialSubshift_def] at hnt
    have hsub : (X : Set (G → A)).Subsingleton := Set.not_nontrivial_iff.mp hnt
    have hL1_eq : (lang X ({1} : Finset G)).ncard = 1 := by
      let s := (finite_lang X ({1} : Finset G)).toFinset
      have hle : s.card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_lang_iff.mp ((Set.Finite.mem_toFinset _).mp hp₁)
        obtain ⟨y, hy, rfl⟩ := mem_lang_iff.mp ((Set.Finite.mem_toFinset _).mp hp₂)
        rw [hsub hx hy]
      have hncard : (lang X ({1} : Finset G)).ncard = s.card :=
        Set.ncard_eq_toFinset_card _ (finite_lang X {1})
      have hpos : 1 ≤ (lang X ({1} : Finset G)).ncard :=
        Set.Nonempty.ncard_pos (finite_lang X {1}) (lang_nonempty_iff.mpr hne)
      omega
    rw [hL1_eq, Nat.cast_one, Real.one_rpow]
    exact_mod_cast hLF_pos

/-- Binary exponential language lower bound: for any non-trivial strongly irreducible `G`-subshift
`X` with constant `K` over a finite discrete alphabet and any `F : Finset G`,
`2 ^ (|F| / (2 |K|)) ≤ |L_F(X)|`. -/
theorem prop_lang_two_pow [DiscreteTopology A] [Finite A]
    {X : MulSubshift A G} {K : Finset G} (hnt : IsNonTrivialSubshift X)
    (hSI : IsStronglyIrreducibleWith X K) (F : Finset G) :
    (2 : ℝ) ^ ((F.card : ℝ) / (2 * (K.card : ℝ))) ≤ ((lang X F).ncard : ℝ) := by
  have hK : K.Nonempty := ⟨1, one_mem_of_isStronglyIrreducibleWith hnt hSI⟩
  have h2 : (2 : ℝ) ≤ ((lang X ({1} : Finset G)).ncard : ℝ) := by
    exact_mod_cast two_le_ncard_lang_singleton hnt
  have hexp_nonneg : (0 : ℝ) ≤ (F.card : ℝ) / (2 * (K.card : ℝ)) := by positivity
  exact (Real.rpow_le_rpow (by norm_num) h2 hexp_nonneg).trans
    (prop_lang_exponential hnt.nonempty hSI hK F)

end StronglyIrreducible

end Papers.arxiv_2501_14463
