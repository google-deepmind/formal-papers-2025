module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.AssociationScheme.JordanAut
public import PaperLib.Combinatorics.AssociationScheme.JordanBipartition
public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.Rainbow
public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 2: Background Material on Rainbow Algebras, Jordan Configurations, and Fusions

Formalizes the Section 2 background claims of Muzychuk–Pech–Woldar (*Classification of thin Jordan
schemes*, arXiv:2509.04068) on top of the canonical `AssociationScheme` carriers in `PaperLib`:

* Section 2.1–2.2: relational Jordan product `relJordanComp`, rank bounds for rank-1 and trivial
  rainbows, discrete rainbow rank, and Proposition (L169) characterizing symmetric, homogeneous,
  and regular rainbow algebras (with the sharp field-characteristic repair on `(c)`).
* Section 2.3–2.4: `J`-configurations, Jordan schemes, and `J(S) ⊑ WL(S)`.
* Section 2.5: Proposition (L216) on `relTransposePerm ∈ center (algJAutGroup hS)`, symmetry or
  antisymmetry of fused relations, and algebraic fusions as `J`-configurations and `J`-schemes.
* Section 2.6: `AAut = TAut = JAut` in the commutative case (L263), `[TAut : AAut] = 2` and
  direct-product splitting `TAut ≃* AAut × ZMod 2` in the noncommutative case, Scott's
  `JAut = TAut` for thin association schemes, proper vs. improper Jordan schemes (L271), and the
  2-point nonregular thin Jordan scheme of rank 3 (Example L285).
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2509_04068

/-! ### Section 2.1–2.2: Binary Relations, Rainbows, and Proposition (L169) -/

section Rainbows

/-- The relational Jordan product $a \star b = (a \cdot b) \cup (b \cdot a)$ of binary relations.
-/
def relJordanComp {X : Type*} (a b : Set (X × X)) : Set (X × X) :=
  relComp a b ∪ relComp b a

@[simp] lemma mem_relJordanComp_iff {X : Type*} {a b : Set (X × X)} {x y : X} :
    (x, y) ∈ relJordanComp a b ↔ (x, y) ∈ relComp a b ∨ (x, y) ∈ relComp b a := Iff.rfl

/-- A rainbow on a finite nonempty set has rank $1$ if and only if the ground set has cardinality
$1$. -/
theorem rainbowRank_eq_one_iff_card_eq_one {X : Type*} [Finite X] [Nonempty X]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    rainbowRank S = 1 ↔ Nat.card X = 1 := by
  have hfin := hS.finite
  rw [rainbowRank_def, Set.ncard_eq_one, Nat.card_eq_one_iff_unique]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨⟨fun x y ↦ ?_⟩, ‹Nonempty X›⟩, fun ⟨hsub, _⟩ ↦ ?_⟩
  · have hx := hS.mem_relAt x x
    have hy := hS.mem_relAt x y
    have hax : relAt S x x = s := by
      have hm : relAt S x x ∈ ({s} : Set (Set (X × X))) := hs ▸ hS.relAt_mem x x
      exact Set.mem_singleton_iff.mp hm
    have hay : relAt S x y = s := by
      have hm : relAt S x y ∈ ({s} : Set (Set (X × X))) := hs ▸ hS.relAt_mem x y
      exact Set.mem_singleton_iff.mp hm
    rw [hay] at hy
    rw [hax] at hx
    rcases hS.diag_subset_or_disjoint (hax ▸ hS.relAt_mem x x) with hsub_d | hdisj
    · exact mem_fullDiagRel_iff.mp (hsub_d hy)
    · exfalso
      exact Set.disjoint_left.mp hdisj hx (mem_fullDiagRel_iff.mpr rfl)
  · refine ⟨fullDiagRel X, ?_⟩
    ext s
    refine ⟨fun hsS ↦ ?_, fun hs ↦ ?_⟩
    · obtain ⟨⟨x, y⟩, hxy⟩ := hS.nonempty hsS
      obtain rfl : x = y := Subsingleton.elim x y
      rcases hS.diag_subset_or_disjoint hsS with hsub_d | hdisj
      · refine subset_antisymm hsub_d fun ⟨a, b⟩ hab ↦ ?_
        have ha : a = x := Subsingleton.elim a x
        have hb : b = x := Subsingleton.elim b x
        simpa [ha, hb] using hxy
      · exfalso
        exact Set.disjoint_left.mp hdisj hxy (mem_fullDiagRel_iff.mpr rfl)
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      obtain ⟨x⟩ := ‹Nonempty X›
      have hdiag : relAt S x x = fullDiagRel X := by
        refine subset_antisymm ?_ fun ⟨a, b⟩ hab ↦ ?_
        · exact (hS.diag_subset_or_disjoint (hS.relAt_mem x x)).resolve_right fun hdisj ↦
            Set.disjoint_left.mp hdisj (hS.mem_relAt x x) (mem_fullDiagRel_iff.mpr rfl)
        · have ha : a = x := Subsingleton.elim a x
          have hb : b = x := Subsingleton.elim b x
          simpa [ha, hb] using hS.mem_relAt x x
      exact hdiag ▸ hS.relAt_mem x x

/-- Every rainbow on a nontrivial finite set has rank at least $2$, with equality if and only if
it is the trivial rainbow. -/
theorem two_le_rainbowRank_of_nontrivial {X : Type*} [Finite X] [Nontrivial X]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    2 ≤ rainbowRank S := by
  by_contra! hlt
  have hne : S.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨relAt S x x, hS.relAt_mem x x⟩
  have hpos : 0 < rainbowRank S := by
    rw [rainbowRank_def]
    exact hne.ncard_pos hS.finite
  have h1 : rainbowRank S = 1 := by omega
  have hc1 := (rainbowRank_eq_one_iff_card_eq_one hS).mp h1
  have hsub := (Nat.card_eq_one_iff_unique.mp hc1).1
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (Subsingleton.elim x y)

/-- On a nontrivial finite set, a rainbow has rank $2$ if and only if it is trivial. -/
theorem rainbowRank_eq_two_iff_isTrivialRelRainbow {X : Type*} [Finite X] [Nontrivial X]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    rainbowRank S = 2 ↔ IsTrivialRelRainbow S := by
  refine ⟨fun hrank ↦ ?_, fun htriv ↦ ?_⟩
  · rw [isTrivialRelRainbow_iff]
    have hfus := isFusion_trivialRelRainbow hS
    have hsub : ∀ s ∈ trivialRelRainbow X, ∃ t ∈ S, s = t := by
      intro s hs
      obtain ⟨T, hTS, hsT⟩ := hfus s hs
      have hne_s : s.Nonempty := (isRelRainbow_trivialRelRainbow X).nonempty hs
      have hT_ne : T.Nonempty := by
        by_contra hTe
        rw [Set.not_nonempty_iff_eq_empty.mp hTe, Set.sUnion_empty] at hsT
        exact hne_s.ne_empty hsT
      obtain ⟨t, htT⟩ := hT_ne
      by_cases hother : ∃ t' ∈ T, t' ≠ t
      · exfalso
        obtain ⟨t', ht'T, hne⟩ := hother
        have hS_sub : S ⊆ T := by
          have hcard2 : S.ncard = 2 := hrank
          have hpair : ({t, t'} : Set (Set (X × X))) ⊆ T := by
            intro u hu
            rcases hu with rfl | rfl <;> assumption
          have hT2 : 2 ≤ T.ncard := by
            have hp : ({t, t'} : Set (Set (X × X))).ncard = 2 := Set.ncard_pair hne.symm
            exact hp ▸ Set.ncard_le_ncard hpair (hS.finite.subset hTS)
          have hTeq : T = S := by
            refine Set.eq_of_subset_of_ncard_le hTS ?_ hS.finite
            omega
          exact hTeq.symm.subset
        have huniv : ⋃₀ T = Set.univ := by
          ext ⟨x, y⟩
          refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
          exact Set.mem_sUnion.mpr ⟨relAt S x y, hS_sub (hS.relAt_mem x y), hS.mem_relAt x y⟩
        rw [← hsT] at huniv
        rcases mem_trivialRelRainbow_iff.mp hs with ⟨_, rfl | rfl⟩
        · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
          have hmem : (x, y) ∈ fullDiagRel X := huniv ▸ Set.mem_univ _
          exact hxy (mem_fullDiagRel_iff.mp hmem)
        · obtain ⟨x⟩ := (inferInstance : Nonempty X)
          have hmem : (x, x) ∈ (fullDiagRel X)ᶜ := huniv ▸ Set.mem_univ _
          exact hmem (mem_fullDiagRel_iff.mpr rfl)
      · push Not at hother
        refine ⟨t, hTS htT, ?_⟩
        rw [hsT]
        ext p
        simp only [Set.mem_sUnion]
        exact ⟨fun ⟨u, huT, hpu⟩ ↦ (hother u huT) ▸ hpu, fun hp ↦ ⟨t, htT, hp⟩⟩
    have htriv_sub : trivialRelRainbow X ⊆ S := by
      intro s hs
      obtain ⟨t, htS, rfl⟩ := hsub s hs
      exact htS
    exact (Set.eq_of_subset_of_ncard_le htriv_sub (by
      rw [← rainbowRank_def, ← rainbowRank_def, hrank, rainbowRank_trivialRelRainbow])
      hS.finite).symm
  · rw [isTrivialRelRainbow_iff.mp htriv]
    exact rainbowRank_trivialRelRainbow X

/-- Each basic relation of a discrete rainbow is a singleton `{p}`. -/
lemma isDiscreteRelRainbow_singleton {X : Type*} {S : Set (Set (X × X))}
    (hd : IsDiscreteRelRainbow S) {s : Set (X × X)} (hs : s ∈ S) :
    ∃ p : X × X, s = {p} := by
  rw [isDiscreteRelRainbow_iff] at hd
  subst hd
  obtain ⟨p, hp⟩ := mem_discreteRelRainbow_iff.mp hs
  exact ⟨p, hp.symm⟩

/-- **Proposition (L169(a))**: A rainbow algebra is symmetric if and only if all basic relations
of the underlying rainbow are symmetric. -/
theorem prop_L169_symm {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    (rainbowAlgebra F hS).IsSymmetric ↔ IsSymmetricRelRainbow S :=
  isSymmetric_rainbowAlgebra_iff hS

/-- **Proposition (L169(b))**: On a nonempty finite set, a rainbow algebra is homogeneous if and
only if the full diagonal relation is a basic relation of the rainbow. -/
theorem prop_L169_hom {X F : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Field F]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    (rainbowAlgebra F hS).IsHomogeneous ↔ IsHomogeneousRelRainbow S :=
  isHomogeneous_rainbowAlgebra_iff hS

/-- **Proposition (L169(c), sufficient direction)**: If all basic relations of a rainbow are
regular, then its rainbow algebra over any field is regular. -/
theorem prop_L169_reg_of_isRegular {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) (hreg : IsRegularRelRainbow S) :
    (rainbowAlgebra F hS).IsRegular :=
  isRegular_rainbowAlgebra_of_isRegular hS hreg

/-- **Proposition (L169(c), sharp characteristic repair)**: When $|X| \le \mathrm{char}(F) + 1$ or
$\mathrm{char}(F) = 0$, a rainbow algebra is regular if and only if all basic relations of the
rainbow are regular. Over `ZMod 3` on `Fin 5` (where $|X| = \mathrm{char}(F) + 2$), this
equivalence fails; see `ErrataWitnesses`. -/
theorem prop_L169_reg_of_char {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    (hchar : Fintype.card X ≤ ringChar F + 1 ∨ ringChar F = 0)
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    (rainbowAlgebra F hS).IsRegular ↔ IsRegularRelRainbow S := by
  by_cases hlt : Fintype.card X < ringChar F ∨ ringChar F = 0
  · exact isRegular_rainbowAlgebra_iff_of_char hlt hS
  refine ⟨fun hreg s hs ↦ ?_, isRegular_rainbowAlgebra_of_isRegular hS⟩
  by_cases hne : Nonempty X
  · classical
    have hp_ne : ringChar F ≠ 0 := fun hz ↦ hlt (Or.inr hz)
    have hcard_ge : ringChar F ≤ Fintype.card X := by
      by_contra! hlt'
      exact hlt (Or.inl hlt')
    have hcard_le : Fintype.card X ≤ ringChar F + 1 := hchar.resolve_right hp_ne
    have hp_prime : Nat.Prime (ringChar F) :=
      (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp_ne
    have hp_ge2 : 2 ≤ ringChar F := hp_prime.two_le
    have hmod_lt : ∀ {a b : ℕ}, a < ringChar F → b < ringChar F → (a : F) = (b : F) → a = b := by
      intro a b ha hb heq
      rcases le_total a b with hab | hba
      · have hdvd := ringChar.dvd (by rw [Nat.cast_sub hab, heq, sub_self] :
            ((b - a : ℕ) : F) = 0)
        rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
        · omega
        · exact False.elim ((Nat.le_of_dvd hpos hdvd).not_gt (by omega))
      · have hdvd := ringChar.dvd (by rw [Nat.cast_sub hba, heq, sub_self] :
            ((a - b : ℕ) : F) = 0)
        rcases Nat.eq_zero_or_pos (a - b) with h0 | hpos
        · omega
        · exact False.elim ((Nat.le_of_dvd hpos hdvd).not_gt (by omega))
    obtain ⟨c, hc⟩ := (RainbowAlgebra.isRegular_iff_const_row_sum.mp hreg)
      (relAdjMatrix F s) (relAdjMatrix_mem_rainbowAlgebra F hS hs)
    obtain ⟨d, hd⟩ := (RainbowAlgebra.isRegular_iff_const_col_sum.mp hreg)
      (relAdjMatrix F s) (relAdjMatrix_mem_rainbowAlgebra F hS hs)
    let k : X → ℕ := fun x ↦ (Finset.univ.filter fun y ↦ (x, y) ∈ s).card
    let l : X → ℕ := fun y ↦ (Finset.univ.filter fun x ↦ (x, y) ∈ s).card
    have hk_cast : ∀ x : X, (k x : F) = c := fun x ↦ by
      have hterm : ∀ y : X, relAdjMatrix F s x y = if (x, y) ∈ s then (1 : F) else 0 :=
        fun y ↦ by by_cases hy : (x, y) ∈ s <;> simp [hy]
      simpa [k, hterm, Finset.sum_boole] using hc x
    have hl_cast : ∀ y : X, (l y : F) = d := fun y ↦ by
      have hterm : ∀ x : X, relAdjMatrix F s x y = if (x, y) ∈ s then (1 : F) else 0 :=
        fun x ↦ by by_cases hx : (x, y) ∈ s <;> simp [hx]
      simpa [l, hterm, Finset.sum_boole] using hd y
    rw [isRegularRel_iff_finset_card]
    rcases hS.diag_subset_or_disjoint hs with hsub_diag | hdisj_diag
    · obtain ⟨x₀⟩ := hne
      refine ⟨k x₀, fun x ↦ ?_⟩
      have hk_le : ∀ u : X, k u ≤ 1 := fun u ↦ by
        have hsub : (Finset.univ.filter fun y ↦ (u, y) ∈ s) ⊆ ({u} : Finset X) := fun y hy ↦ by
          rw [Finset.mem_filter] at hy
          exact Finset.mem_singleton.mpr (mem_fullDiagRel_iff.mp (hsub_diag hy.2)).symm
        exact (Finset.card_le_card hsub).trans (by simp)
      exact hmod_lt ((hk_le x).trans_lt hp_ge2) ((hk_le x₀).trans_lt hp_ge2)
        ((hk_cast x).trans (hk_cast x₀).symm)
    · have hdiag_notMem : ∀ u : X, (u, u) ∉ s := fun u hu ↦
        Set.disjoint_left.mp hdisj_diag hu (mem_fullDiagRel_iff.mpr rfl)
      have hk_le : ∀ u : X, k u ≤ Fintype.card X - 1 := fun u ↦ by
        have hsub : (Finset.univ.filter fun y ↦ (u, y) ∈ s) ⊆ Finset.univ.erase u := by
          intro y hy
          rw [Finset.mem_filter] at hy
          exact Finset.mem_erase.mpr ⟨fun h ↦ hdiag_notMem u (h ▸ hy.2), Finset.mem_univ y⟩
        simpa [Finset.card_erase_of_mem (Finset.mem_univ u)] using Finset.card_le_card hsub
      have hl_le : ∀ v : X, l v ≤ Fintype.card X - 1 := fun v ↦ by
        have hsub : (Finset.univ.filter fun x ↦ (x, v) ∈ s) ⊆ Finset.univ.erase v := by
          intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_erase.mpr ⟨fun h ↦ hdiag_notMem v (h ▸ hx.2), Finset.mem_univ x⟩
        simpa [Finset.card_erase_of_mem (Finset.mem_univ v)] using Finset.card_le_card hsub
      rcases Nat.eq_or_lt_of_le hcard_ge with hcard_eq | hcard_gt
      · obtain ⟨x₀⟩ := hne
        refine ⟨k x₀, fun x ↦ ?_⟩
        exact hmod_lt ((hk_le x).trans_lt (by omega)) ((hk_le x₀).trans_lt (by omega))
          ((hk_cast x).trans (hk_cast x₀).symm)
      · have hcard_succ : Fintype.card X = ringChar F + 1 := by omega
        have hp_cast : (ringChar F : F) = 0 := (ringChar.spec F (ringChar F)).mpr dvd_rfl
        by_cases hc0 : c = 0
        · refine ⟨ringChar F, fun x₀ ↦ ?_⟩
          have hk_cases : ∀ u : X, k u = 0 ∨ k u = ringChar F := fun u ↦ by
            have hdvd := ringChar.dvd ((hk_cast u).trans hc0)
            rcases Nat.eq_zero_or_pos (k u) with h0 | hpos
            · exact Or.inl h0
            · have hle : k u ≤ ringChar F := (hk_le u).trans (by omega)
              exact Or.inr (le_antisymm hle (Nat.le_of_dvd hpos hdvd))
          have hsum_nat : ∑ x : X, k x = ∑ y : X, l y := by
            simp only [k, l, Finset.card_filter]
            exact Finset.sum_comm
          have hd0 : d = 0 := by
            have hsum_F : (∑ x : X, (k x : F)) = ∑ y : X, (l y : F) := by
              have hcast := congrArg (Nat.cast (R := F)) hsum_nat
              simpa [Nat.cast_sum] using hcast
            have hleft : (∑ x : X, (k x : F)) = 0 := by
              simp [hk_cast, hc0]
            have hright : (∑ y : X, (l y : F)) = d := by
              simp only [hl_cast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_succ,
                Nat.cast_add, Nat.cast_one, hp_cast, zero_add, one_mul]
            exact hright.symm.trans (hsum_F.symm.trans hleft)
          have hl_cases : ∀ v : X, l v = 0 ∨ l v = ringChar F := fun v ↦ by
            have hdvd := ringChar.dvd ((hl_cast v).trans hd0)
            rcases Nat.eq_zero_or_pos (l v) with h0 | hpos
            · exact Or.inl h0
            · have hle : l v ≤ ringChar F := (hl_le v).trans (by omega)
              exact Or.inr (le_antisymm hle (Nat.le_of_dvd hpos hdvd))
          by_contra hx₀_ne
          have hx₀_zero : k x₀ = 0 := (hk_cases x₀).resolve_right hx₀_ne
          obtain ⟨⟨x₁, y₁⟩, hx₁y₁⟩ := hS.nonempty hs
          have hx₁_pos : 0 < k x₁ := Finset.card_pos.mpr
            ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, hx₁y₁⟩⟩
          have hx₁_full : k x₁ = ringChar F := (hk_cases x₁).resolve_left hx₁_pos.ne'
          have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by subst h; omega
          have hx₁_all : ∀ y : X, y ≠ x₁ → (x₁, y) ∈ s := by
            have hsub : (Finset.univ.filter fun y ↦ (x₁, y) ∈ s) ⊆ Finset.univ.erase x₁ := by
              intro y hy
              rw [Finset.mem_filter] at hy
              exact Finset.mem_erase.mpr ⟨fun h ↦ hdiag_notMem x₁ (h ▸ hy.2), Finset.mem_univ y⟩
            have heq := Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hcard_succ]
              exact hx₁_full.symm.le)
            intro y hy
            have hy' : y ∈ Finset.univ.filter fun y ↦ (x₁, y) ∈ s :=
              heq ▸ Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
            exact (Finset.mem_filter.mp hy').2
          have hlx₀_pos : 0 < l x₀ := Finset.card_pos.mpr
            ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁_all x₀ hx₀₁⟩⟩
          have hlx₀_full : l x₀ = ringChar F := (hl_cases x₀).resolve_left hlx₀_pos.ne'
          have hlx₀_all : ∀ x : X, x ≠ x₀ → (x, x₀) ∈ s := by
            have hsub : (Finset.univ.filter fun x ↦ (x, x₀) ∈ s) ⊆ Finset.univ.erase x₀ := by
              intro x hx
              rw [Finset.mem_filter] at hx
              exact Finset.mem_erase.mpr ⟨fun h ↦ hdiag_notMem x₀ (h ▸ hx.2), Finset.mem_univ x⟩
            have heq := Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hcard_succ]
              exact hlx₀_full.symm.le)
            intro x hx
            have hx' : x ∈ Finset.univ.filter fun x ↦ (x, x₀) ∈ s :=
              heq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
            exact (Finset.mem_filter.mp hx').2
          have hx₀_notMem : ∀ y : X, (x₀, y) ∉ s := fun y hy ↦ by
            have hpos : 0 < k x₀ := Finset.card_pos.mpr
              ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
            omega
          have hlx₁_le : l x₁ ≤ ringChar F - 1 := by
            have hsub : (Finset.univ.filter fun x ↦ (x, x₁) ∈ s) ⊆
                (Finset.univ.erase x₁).erase x₀ := by
              intro x hx
              rw [Finset.mem_filter] at hx
              exact Finset.mem_erase.mpr ⟨fun h ↦ hx₀_notMem x₁ (h ▸ hx.2),
                Finset.mem_erase.mpr ⟨fun h ↦ hdiag_notMem x₁ (h ▸ hx.2), Finset.mem_univ x⟩⟩
            have hcard_er : ((Finset.univ.erase x₁).erase x₀).card = ringChar F - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₀₁, Finset.mem_univ x₀⟩),
                Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hcard_succ]
              omega
            exact hcard_er ▸ Finset.card_le_card hsub
          have hlx₁_zero : l x₁ = 0 := (hl_cases x₁).resolve_right (by omega)
          have hlx₁_notMem : ∀ x : X, (x, x₁) ∉ s := fun x hx ↦ by
            have hpos : 0 < l x₁ := Finset.card_pos.mpr
              ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
            omega
          have hcard_z : 0 < ((Finset.univ.erase x₁).erase x₀).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₀₁, Finset.mem_univ x₀⟩),
              Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hcard_succ]
            omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_z
          have hzx₀ : z ≠ x₀ := (Finset.mem_erase.mp hz).1
          have hzx₁ : z ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have hkz_le : k z ≤ ringChar F - 1 := by
            have hsub : (Finset.univ.filter fun y ↦ (z, y) ∈ s) ⊆
                (Finset.univ.erase z).erase x₁ := by
              intro y hy
              rw [Finset.mem_filter] at hy
              exact Finset.mem_erase.mpr ⟨fun h ↦ hlx₁_notMem z (h ▸ hy.2),
                Finset.mem_erase.mpr ⟨fun h ↦ hdiag_notMem z (h ▸ hy.2), Finset.mem_univ y⟩⟩
            have hcard_er : ((Finset.univ.erase z).erase x₁).card = ringChar F - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzx₁.symm, Finset.mem_univ x₁⟩),
                Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard_succ]
              omega
            exact hcard_er ▸ Finset.card_le_card hsub
          have hkz_zero : k z = 0 := (hk_cases z).resolve_right (by omega)
          have hpos_z : 0 < k z := Finset.card_pos.mpr
            ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hlx₀_all z hzx₀⟩⟩
          omega
        · obtain ⟨x₀⟩ := hne
          refine ⟨k x₀, fun x ↦ ?_⟩
          have hk_lt : ∀ u : X, k u < ringChar F := fun u ↦ by
            have hle : k u ≤ ringChar F := (hk_le u).trans (by omega)
            have hne_p : k u ≠ ringChar F := fun h ↦ by
              apply hc0
              calc c = (k u : F) := (hk_cast u).symm
                _ = (ringChar F : F) := by rw [h]
                _ = 0 := hp_cast
            omega
          exact hmod_lt (hk_lt x) (hk_lt x₀) ((hk_cast x).trans (hk_cast x₀).symm)
  · exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- **Proposition (L169(c), characteristic-zero form)**: Over any field of characteristic $0$,
a rainbow algebra is regular if and only if all basic relations of the rainbow are regular. -/
theorem prop_L169_reg_charZero {X F : Type*} [Fintype X] [DecidableEq X] [Field F] [CharZero F]
    {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    (rainbowAlgebra F hS).IsRegular ↔ IsRegularRelRainbow S :=
  isRegular_rainbowAlgebra_iff hS

end Rainbows

/-! ### Section 2.3–2.5: Jordan Closures and Proposition (L216) -/

section JordanAndFusions

/-- For any set of binary relations $S$ on a finite set, the coherent J-closure $J(S)$ is a
fusion of the coherent WL-closure $\mathrm{WL}(S)$ (Section 2.4). -/
theorem sec2_4_jordanClosure_fusion_wlClosure {X : Type*} [Finite X] (S : Set (Set (X × X))) :
    IsFusion (relJordanClosure S) (relCoherentClosure S) :=
  isFusion_relJordanClosure_relCoherentClosure S

/-- **Proposition (L216(a))**: The transpose permutation $\tau$ belongs to the center of
$\mathsf{JAut}(\mathfrak{S})$. -/
theorem prop_L216_a {X : Type*} [Finite X] {S : Set (Set (X × X))} (hS : IsRelJordanConfig S) :
    (⟨relTransposePerm hS.isRelRainbow, relTransposePerm_mem_algJAutGroup hS⟩ :
      algJAutGroup hS) ∈ Subgroup.center (algJAutGroup hS) :=
  relTransposePerm_mem_center_algJAutGroup hS

/-- **Proposition (L216(b))**: For any subgroup $\Phi \le \mathsf{JAut}(\mathfrak{S})$ and
basic relation $s \in S$, the fused relation $\Phi(s)$ is either symmetric or antisymmetric. -/
theorem prop_L216_b {X : Type*} [Finite X] {S : Set (Set (X × X))} (hS : IsRelJordanConfig S)
    (Φ : Subgroup (algJAutGroup hS)) (s : S) :
    relTranspose (algFusionRel Φ s) = algFusionRel Φ s ∨
      Disjoint (relTranspose (algFusionRel Φ s)) (algFusionRel Φ s) :=
  algFusionRel_symm_or_disjoint Φ s

/-- **Proposition (L216(c))**: For any subgroup $\Phi \le \mathsf{JAut}(\mathfrak{S})$, the
algebraic fusion ${}^\Phi \mathfrak{S}$ is a coherent J-configuration. -/
theorem prop_L216_c {X : Type*} [Finite X] {S : Set (Set (X × X))} (hS : IsRelJordanConfig S)
    (Φ : Subgroup (algJAutGroup hS)) :
    IsRelJordanConfig (algFusion Φ) :=
  isRelJordanConfig_algFusion Φ

/-- If $\mathfrak{S}$ is a Jordan scheme, then every algebraic fusion ${}^\Phi \mathfrak{S}$
along $\Phi \le \mathsf{JAut}(\mathfrak{S})$ is also a Jordan scheme. -/
theorem prop_L216_c_scheme {X : Type*} [Finite X] {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) (Φ : Subgroup (algJAutGroup hS.isRelJordanConfig)) :
    IsRelJordanScheme (algFusion Φ) :=
  isRelJordanScheme_algFusion hS Φ

end JordanAndFusions

/-! ### Section 2.6: `AAut`, `TAut`, `JAut`, Improper Schemes, and Example (L285) -/

section AutomorphismSubgroups

/-- If $\mathfrak{C}$ is a commutative coherent configuration, then
$\mathsf{AAut}(\mathfrak{C}) = \mathsf{TAut}(\mathfrak{C}) = \mathsf{JAut}(\mathfrak{C})$
(Section 2.6, L263). -/
theorem algJAutGroup_eq_algAutGroup_of_isCommutative {X : Type*} {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (hcomm : hC.IsCommutative) :
    algJAutGroup hC.isRelJordanConfig = algAutGroup hC := by
  refine le_antisymm ?_ (algAutGroup_le_algJAutGroup hC)
  intro φ hφ u v w
  have hj := (mem_algJAutGroup_iff hC.isRelJordanConfig).mp hφ u v w
  rw [← hC.relIntersectionNumber_add_swap (φ u).2 (φ v).2 (φ w).2,
    ← hC.relIntersectionNumber_add_swap u.2 v.2 w.2,
    hcomm (φ v) (φ u) (φ w), hcomm v u w] at hj
  omega

/-- For a commutative finite coherent configuration $\mathfrak{C}$,
$\mathsf{TAut}(\mathfrak{C}) = \mathsf{JAut}(\mathfrak{C}) = \mathsf{AAut}(\mathfrak{C})$. -/
theorem algTotalAutGroup_eq_algJAutGroup_of_isCommutative {X : Type*} [Finite X]
    {S : Set (Set (X × X))} (hC : IsRelCoherentConfig S) (hcomm : hC.IsCommutative) :
    algTotalAutGroup hC = algJAutGroup hC.isRelJordanConfig := by
  rw [← algAutGroup_eq_algTotalAutGroup_of_isCommutative hC hcomm,
    algJAutGroup_eq_algAutGroup_of_isCommutative hC hcomm]

/-- For a noncommutative finite coherent configuration $\mathfrak{C}$,
$\mathsf{AAut}(\mathfrak{C})$ has index $2$ in $\mathsf{TAut}(\mathfrak{C})$ and $\tau \notin
\mathsf{AAut}(\mathfrak{C})$, giving a direct-product splitting
$\mathsf{TAut}(\mathfrak{C}) \simeq^* \mathsf{AAut}(\mathfrak{C}) \times \mathbb{Z}_2$. -/
noncomputable def algTotalAutGroupMulEquivProdZMod2 {X : Type*} [Finite X]
    {S : Set (Set (X × X))} (hC : IsRelCoherentConfig S) (hnc : ¬ hC.IsCommutative) :
    algAutGroup hC × Multiplicative (ZMod 2) ≃* algTotalAutGroup hC :=
  let _ := Classical.decPred (· ∈ algAutGroup hC)
  let τ := relTransposePerm hC.isRelRainbow
  let hτ_not : τ ∉ algAutGroup hC := fun hmem ↦
    hnc ((relTransposePerm_mem_algAutGroup_iff_isCommutative hC).mp hmem)
  have hττ : τ * τ = 1 := relTransposePerm_mul_self hC.isRelRainbow
  let toF : algAutGroup hC × Multiplicative (ZMod 2) → algTotalAutGroup hC := fun p ↦
    ⟨p.1.1 * if Multiplicative.toAdd p.2 = 0 then 1 else τ, by
      rw [mem_algTotalAutGroup_iff]
      by_cases hb : Multiplicative.toAdd p.2 = 0
      · left; simp [hb, p.1.2]
      · right
        have hc := congrArg (fun x : algJAutGroup hC.isRelJordanConfig ↦ (x : Equiv.Perm S))
          (Subgroup.mem_center_iff.mp
            (relTransposePerm_mem_center_algJAutGroup hC.isRelJordanConfig)
            ⟨p.1.1, algAutGroup_le_algJAutGroup hC p.1.2⟩)
        dsimp at hc
        have h1 : τ * (p.1.1 * τ) = (p.1.1 * τ) * τ := by
          calc τ * (p.1.1 * τ) = (τ * p.1.1) * τ := (mul_assoc _ _ _).symm
            _ = (p.1.1 * τ) * τ := by rw [← hc]
        simp only [hb, ↓reduceIte]
        change τ * (p.1.1 * τ) ∈ algAutGroup hC
        rw [h1, mul_assoc, hττ, mul_one]
        exact p.1.2⟩
  let invF : algTotalAutGroup hC → algAutGroup hC × Multiplicative (ZMod 2) := fun φ ↦
    ⟨⟨if φ.1 ∈ algAutGroup hC then φ.1 else φ.1 * τ, by
      split_ifs with hφ
      · exact hφ
      · have hτφ : τ * φ.1 ∈ algAutGroup hC :=
          ((mem_algTotalAutGroup_iff hC).mp φ.2).resolve_left hφ
        have hc := congrArg (fun x : algJAutGroup hC.isRelJordanConfig ↦ (x : Equiv.Perm S))
          (Subgroup.mem_center_iff.mp
            (relTransposePerm_mem_center_algJAutGroup hC.isRelJordanConfig)
            ⟨τ * φ.1, algAutGroup_le_algJAutGroup hC hτφ⟩)
        dsimp at hc
        rw [← mul_assoc, hττ, one_mul] at hc
        have hmul : φ.1 * τ = τ * φ.1 := by
          change (τ * φ.1) * τ = φ.1 at hc
          simpa [mul_assoc, hττ] using congrArg (· * τ) hc.symm
        rwa [hmul]⟩,
    if φ.1 ∈ algAutGroup hC then 1 else Multiplicative.ofAdd (1 : ZMod 2)⟩
  { toFun := toF
    invFun := invF
    left_inv := fun ⟨⟨φ, hφ⟩, b⟩ ↦ by
      obtain ⟨c, rfl⟩ : ∃ c : ZMod 2, Multiplicative.ofAdd c = b :=
        ⟨Multiplicative.toAdd b, rfl⟩
      have h01_eq : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01_eq c with rfl | rfl
      · have hto : (toF (⟨φ, hφ⟩, Multiplicative.ofAdd (0 : ZMod 2))).1 = φ := by
          change φ * (if Multiplicative.toAdd (Multiplicative.ofAdd (0 : ZMod 2)) = 0
            then 1 else τ) = φ
          simp
        apply Prod.ext
        · apply Subtype.ext; change (if (toF _).1 ∈ algAutGroup hC then _ else _) = φ
          rw [hto]; simp [hφ]
        · change (if (toF _).1 ∈ algAutGroup hC then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = _
          rw [hto]; simp [hφ]
      · have h1 : (1 : ZMod 2) ≠ 0 := by decide
        have hto : (toF (⟨φ, hφ⟩, Multiplicative.ofAdd (1 : ZMod 2))).1 = φ * τ := by
          change φ * (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0
            then 1 else τ) = φ * τ
          simp [h1]
        have hnot : φ * τ ∉ algAutGroup hC := fun hmem ↦
          hτ_not (by
            simpa [mul_assoc] using (algAutGroup hC).mul_mem ((algAutGroup hC).inv_mem hφ) hmem)
        apply Prod.ext
        · apply Subtype.ext; change (if (toF _).1 ∈ algAutGroup hC then _ else _) = φ
          rw [hto]; simp [hnot, mul_assoc, hττ]
        · change (if (toF _).1 ∈ algAutGroup hC then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = _
          rw [hto]; simp [hnot]
    right_inv := fun φ ↦ by
      apply Subtype.ext
      change (if φ.1 ∈ algAutGroup hC then φ.1 else φ.1 * τ) *
        (if Multiplicative.toAdd
            (if φ.1 ∈ algAutGroup hC then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = 0
          then 1 else τ) = φ.1
      have h1 : (1 : ZMod 2) ≠ 0 := by decide
      by_cases hφ : φ.1 ∈ algAutGroup hC
      · simp [hφ]
      · simp [hφ, h1, mul_assoc, hττ]
    map_mul' := fun ⟨⟨φ₁, hφ₁⟩, b₁⟩ ⟨⟨φ₂, hφ₂⟩, b₂⟩ ↦ by
      have hcomm2 : τ * φ₂ = φ₂ * τ := by
        have hc := congrArg (fun x : algJAutGroup hC.isRelJordanConfig ↦ (x : Equiv.Perm S))
          (Subgroup.mem_center_iff.mp
            (relTransposePerm_mem_center_algJAutGroup hC.isRelJordanConfig)
            ⟨φ₂, algAutGroup_le_algJAutGroup hC hφ₂⟩)
        exact hc.symm
      obtain ⟨c₁, rfl⟩ : ∃ c : ZMod 2, Multiplicative.ofAdd c = b₁ :=
        ⟨Multiplicative.toAdd b₁, rfl⟩
      obtain ⟨c₂, rfl⟩ : ∃ c : ZMod 2, Multiplicative.ofAdd c = b₂ :=
        ⟨Multiplicative.toAdd b₂, rfl⟩
      have h01_eq : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      rcases h01_eq c₁ with rfl | rfl <;> rcases h01_eq c₂ with rfl | rfl <;>
        apply Subtype.ext <;>
        change (φ₁ * φ₂) * (if _ = 0 then 1 else τ) =
          (φ₁ * if _ = 0 then 1 else τ) * (φ₂ * if _ = 0 then 1 else τ)
      · simp
      · simp [hne, mul_assoc]
      · simp [hne, mul_assoc, hcomm2]
      · have h11 : Multiplicative.toAdd
            (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 0 := by
          decide
        have h10 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by decide
        dsimp only [Prod.snd_mul]
        simp only [h11, h10, ↓reduceIte, mul_one, hne]
        calc φ₁ * φ₂ = φ₁ * (φ₂ * (τ * τ)) := by rw [hττ, mul_one]
          _ = φ₁ * ((φ₂ * τ) * τ) := by rw [mul_assoc]
          _ = φ₁ * ((τ * φ₂) * τ) := by rw [hcomm2]
          _ = (φ₁ * τ) * (φ₂ * τ) := by simp [mul_assoc] }

/-- For a thin association scheme $\mathfrak{S}$, $\mathsf{JAut}(\mathfrak{S}) =
\mathsf{TAut}(\mathfrak{S})$ (Section 2.6, L267 via Scott 1957). -/
theorem thinAS_algJAutGroup_eq_algTotalAutGroup {X : Type*} [Finite X] {S : Set (Set (X × X))}
    (hC : IsRelCoherentConfig S) (hhom : IsHomogeneousRelRainbow S) (hthin : IsThinRelRainbow S) :
    algJAutGroup hC.isRelJordanConfig = algTotalAutGroup hC :=
  algJAutGroup_eq_algTotalAutGroup_of_isThin hC hhom hthin

/-- A Jordan scheme is *improper* (Section 2.6, L271) if it is the symmetrization of an
association scheme, i.e., its algebraic fusion by `{1, τ}`. -/
def IsImproperJordanScheme {X : Type*} (S : Set (Set (X × X))) : Prop :=
  IsRelJordanScheme S ∧ ∃ (C : Set (Set (X × X))) (hC : IsRelCoherentConfig C),
    IsHomogeneousRelRainbow C ∧
      S = algFusion (Subgroup.closure ({⟨relTransposePerm hC.isRelRainbow,
        relTransposePerm_mem_algJAutGroup hC.isRelJordanConfig⟩} :
          Set (algJAutGroup hC.isRelJordanConfig)))

/-- A Jordan scheme is *proper* (Section 2.6, L271) if it is not improper. -/
def IsProperJordanScheme {X : Type*} (S : Set (Set (X × X))) : Prop :=
  IsRelJordanScheme S ∧ ¬ IsImproperJordanScheme S

/-- Every nonsymmetric Jordan scheme is automatically proper (Section 2.6, L271). -/
theorem IsProperJordanScheme.of_not_isSymmetric {X : Type*} {S : Set (Set (X × X))}
    (hS : IsRelJordanScheme S) (hns : ¬ IsSymmetricRelRainbow S) :
    IsProperJordanScheme S := by
  refine ⟨hS, fun ⟨_, C, hC, _, hEq⟩ ↦ hns fun s hs ↦ ?_⟩
  rw [hEq] at hs
  obtain ⟨⟨c, hcC⟩, hfc⟩ := hs
  subst hfc
  let τ : algJAutGroup hC.isRelJordanConfig :=
    ⟨relTransposePerm hC.isRelRainbow, relTransposePerm_mem_algJAutGroup hC.isRelJordanConfig⟩
  have hτ_mem : τ ∈ Subgroup.closure ({τ} : Set (algJAutGroup hC.isRelJordanConfig)) :=
    Subgroup.subset_closure rfl
  ext ⟨x, y⟩
  simp only [mem_relTranspose_iff, mem_algFusionRel_iff]
  refine ⟨fun ⟨φ, hφ, hxy⟩ ↦ ?_, fun ⟨φ, hφ, hxy⟩ ↦ ?_⟩
  · refine ⟨τ * φ, (Subgroup.closure _).mul_mem hτ_mem hφ, ?_⟩
    change (x, y) ∈ (relTransposePerm hC.isRelRainbow (φ.1 ⟨c, hcC⟩)).1
    rwa [relTransposePerm_apply, mem_relTranspose_iff]
  · refine ⟨τ * φ, (Subgroup.closure _).mul_mem hτ_mem hφ, ?_⟩
    change (y, x) ∈ (relTransposePerm hC.isRelRainbow (φ.1 ⟨c, hcC⟩)).1
    rw [relTransposePerm_apply, mem_relTranspose_iff]
    exact hxy

end AutomorphismSubgroups

/-! ### Example (L285): Nonregular Thin Jordan Scheme of Order 2 and Rank 3 -/

section ExampleL285

/-- The swap permutation matrix $S = \begin{bsmallmatrix} 0 & 1 \\ 1 & 0 \end{bsmallmatrix}$ on
`Fin 2`. -/
def finTwoSwapMatrix (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 2) F :=
  (Equiv.swap (0 : Fin 2) 1).permMatrix F

/-- The anti-automorphism $\varphi(M) = S M^{\mathsf{T}} S$ of $M_2(F)$ sending
$\begin{bsmallmatrix} a & b \\ c & d \end{bsmallmatrix} \mapsto
\begin{bsmallmatrix} d & b \\ c & a \end{bsmallmatrix}$ (Example L285). -/
def exampleL285Phi {F : Type*} [Semiring F] (M : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  finTwoSwapMatrix F * Mᵀ * finTwoSwapMatrix F

lemma exampleL285Phi_apply {F : Type*} [Semiring F] (M : Matrix (Fin 2) (Fin 2) F) :
    exampleL285Phi M 0 0 = M 1 1 ∧ exampleL285Phi M 0 1 = M 0 1 ∧
      exampleL285Phi M 1 0 = M 1 0 ∧ exampleL285Phi M 1 1 = M 0 0 := by
  simp [exampleL285Phi, finTwoSwapMatrix, Matrix.mul_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Fin.sum_univ_two]

lemma exampleL285Phi_mul {F : Type*} [CommSemiring F] (A B : Matrix (Fin 2) (Fin 2) F) :
    exampleL285Phi (A * B) = exampleL285Phi B * exampleL285Phi A := by
  ext i j
  have h := exampleL285Phi_apply (A * B)
  have hA := exampleL285Phi_apply A
  have hB := exampleL285Phi_apply B
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h, hA, hB] <;> ring

lemma exampleL285Phi_jordanMul {F : Type*} [Field F] (A B : Matrix (Fin 2) (Fin 2) F) :
    exampleL285Phi (jordanMul A B) = jordanMul (exampleL285Phi A) (exampleL285Phi B) := by
  ext i j
  have hA := exampleL285Phi_apply A
  have hB := exampleL285Phi_apply B
  fin_cases i <;> fin_cases j <;>
    simp [jordanMul_def, exampleL285Phi, finTwoSwapMatrix, Matrix.mul_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Fin.sum_univ_two] <;>
    ring

lemma exampleL285Phi_fixed_iff {F : Type*} [Semiring F] (M : Matrix (Fin 2) (Fin 2) F) :
    exampleL285Phi M = M ↔ M 0 0 = M 1 1 := by
  have h := exampleL285Phi_apply M
  refine ⟨fun heq ↦ ?_, fun hdiag ↦ ?_⟩
  · have h00 := congr_fun (congr_fun heq 0) 0
    rw [h.1] at h00
    exact h00.symm
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h, hdiag]

private lemma finTwoNonregular_diag_mem :
    fullDiagRel (Fin 2) ∈ finTwoNonregularRainbow :=
  isHomogeneousRelRainbow_iff.mp isThinRelJordanScheme_finTwoNonregularRainbow.1.isHomogeneous

private lemma finTwoNonregular_pair01_mem :
    ({((0 : Fin 2), (1 : Fin 2))} : Set (Fin 2 × Fin 2)) ∈ finTwoNonregularRainbow := by
  have hS := isRelRainbow_finTwoNonregularRainbow
  have h1 := hS.relAt_mem 0 1
  have h01 : (0, 1) ∈ relAt finTwoNonregularRainbow 0 1 := hS.mem_relAt 0 1
  have hns : ¬ IsSymmetricRelRainbow finTwoNonregularRainbow := fun hsym ↦
    not_isRegularRelRainbow_finTwoNonregularRainbow
      (IsRelJordanScheme.isRegular_of_isSymmetric
        isThinRelJordanScheme_finTwoNonregularRainbow.1 hsym)
  have hneq : relAt finTwoNonregularRainbow 0 1 ≠ relAt finTwoNonregularRainbow 1 0 := by
    intro heq
    apply hns
    intro s hs
    obtain ⟨⟨x, y⟩, hxy⟩ := hS.nonempty hs
    fin_cases x <;> fin_cases y
    · obtain rfl : s = fullDiagRel (Fin 2) :=
        hS.eq_of_mem hs finTwoNonregular_diag_mem hxy (mem_fullDiagRel_iff.mpr rfl)
      exact relTranspose_fullDiagRel (Fin 2)
    · obtain rfl : s = relAt finTwoNonregularRainbow 0 1 := hS.relAt_unique hs hxy
      rw [← hS.relAt_swap 0 1, heq]
    · obtain rfl : s = relAt finTwoNonregularRainbow 1 0 := hS.relAt_unique hs hxy
      rw [← hS.relAt_swap 1 0, ← heq]
    · obtain rfl : s = fullDiagRel (Fin 2) :=
        hS.eq_of_mem hs finTwoNonregular_diag_mem hxy (mem_fullDiagRel_iff.mpr rfl)
      exact relTranspose_fullDiagRel (Fin 2)
  have hsub : relAt finTwoNonregularRainbow 0 1 = {((0 : Fin 2), (1 : Fin 2))} := by
    ext ⟨a, b⟩
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · fin_cases a <;> fin_cases b
      · exfalso
        have heq := hS.eq_of_mem h1 finTwoNonregular_diag_mem hab (mem_fullDiagRel_iff.mpr rfl)
        have hdiag := heq ▸ h01
        exact (by decide : (0 : Fin 2) ≠ 1) (mem_fullDiagRel_iff.mp hdiag)
      · rfl
      · exfalso
        exact hneq (hS.eq_of_mem h1 (hS.relAt_mem 1 0) hab (hS.mem_relAt 1 0))
      · exfalso
        have heq := hS.eq_of_mem h1 finTwoNonregular_diag_mem hab (mem_fullDiagRel_iff.mpr rfl)
        have hdiag := heq ▸ h01
        exact (by decide : (0 : Fin 2) ≠ 1) (mem_fullDiagRel_iff.mp hdiag)
    · rcases Set.mem_singleton_iff.mp hab with ⟨rfl, rfl⟩
      exact h01
  exact hsub ▸ h1

private lemma finTwoNonregular_pair10_mem :
    ({((1 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2)) ∈ finTwoNonregularRainbow := by
  have ht := isRelRainbow_finTwoNonregularRainbow.relTranspose_mem finTwoNonregular_pair01_mem
  have heq : relTranspose ({((0 : Fin 2), (1 : Fin 2))} : Set (Fin 2 × Fin 2)) =
      ({((1 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2)) := by
    ext ⟨a, b⟩
    simp only [mem_relTranspose_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  exact heq ▸ ht

private lemma mem_finTwoNonregular_rainbowAlgebra_iff (F : Type*) [Field F]
    (M : Matrix (Fin 2) (Fin 2) F) :
    M ∈ rainbowAlgebra F isRelRainbow_finTwoNonregularRainbow ↔ M 0 0 = M 1 1 := by
  rw [mem_rainbowAlgebra_iff]
  refine ⟨fun hM ↦ ?_, fun hdiag ↦ ?_⟩
  · exact pairSetoid_span_relAdj F isRelRainbow_finTwoNonregularRainbow (p := (0, 0))
      (q := (1, 1)) (by
        have hmem1 : (0, 0) ∈ fullDiagRel (Fin 2) := mem_fullDiagRel_iff.mpr rfl
        have hmem2 : (1, 1) ∈ fullDiagRel (Fin 2) := mem_fullDiagRel_iff.mpr rfl
        rw [← isRelRainbow_finTwoNonregularRainbow.relAt_unique finTwoNonregular_diag_mem hmem1,
          ← isRelRainbow_finTwoNonregularRainbow.relAt_unique finTwoNonregular_diag_mem hmem2])
      M hM
  · have hlin : M = M 0 0 • relAdjMatrix F (fullDiagRel (Fin 2)) +
        M 0 1 • relAdjMatrix F ({((0 : Fin 2), (1 : Fin 2))} : Set (Fin 2 × Fin 2)) +
        M 1 0 • relAdjMatrix F ({((1 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hdiag, relAdjMatrix_def]
    rw [hlin]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, finTwoNonregular_diag_mem, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, finTwoNonregular_pair01_mem, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, finTwoNonregular_pair10_mem, rfl⟩))

/-- **Example (L285)**: Over any field $F$ with $\mathrm{char}(F) \neq 2$, the fixed-point space
of the anti-automorphism $\varphi$ on $M_2(F)$ equals the homogeneous coherent Jordan algebra of
`finTwoNonregularRainbow`, which has order $2$, rank $3$, is thin and nonregular, and attains
rank-to-order ratio $3 / 2$. -/
theorem example_L285_jordanScheme (F : Type*) [Field F] [NeZero (2 : F)] :
    IsThinRelJordanScheme finTwoNonregularRainbow ∧
      ¬ IsRegularRelRainbow finTwoNonregularRainbow ∧
      rainbowRank finTwoNonregularRainbow = 3 ∧
      (rainbowRank finTwoNonregularRainbow : ℚ) / Fintype.card (Fin 2) = 3 / 2 ∧
      (∀ M : Matrix (Fin 2) (Fin 2) F,
        M ∈ coherentJordanAlgebra F
          isThinRelJordanScheme_finTwoNonregularRainbow.1.isRelJordanConfig ↔
          exampleL285Phi M = M) := by
  have hrank : rainbowRank finTwoNonregularRainbow = 3 := by
    let b : Fin 3 → Matrix (Fin 2) (Fin 2) F := ![
      relAdjMatrix F (fullDiagRel (Fin 2)),
      relAdjMatrix F ({((0 : Fin 2), (1 : Fin 2))} : Set (Fin 2 × Fin 2)),
      relAdjMatrix F ({((1 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2))]
    have hb_indep : LinearIndependent F b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h00 := congr_fun (congr_fun hc 0) 0
      have h01 := congr_fun (congr_fun hc 0) 1
      have h10 := congr_fun (congr_fun hc 1) 0
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Fin.sum_univ_three, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        relAdjMatrix_def] at h00 h01 h10
      norm_num at h00 h01 h10
      fin_cases i <;> first | exact h00 | exact h01 | exact h10
    have hb_span : Submodule.span F (Set.range b) =
        (rainbowAlgebra F isRelRainbow_finTwoNonregularRainbow).toSubmodule := by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun M hM ↦ ?_
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact relAdjMatrix_mem_rainbowAlgebra F _ finTwoNonregular_diag_mem
        · exact relAdjMatrix_mem_rainbowAlgebra F _ finTwoNonregular_pair01_mem
        · exact relAdjMatrix_mem_rainbowAlgebra F _ finTwoNonregular_pair10_mem
      · have hdiag := (mem_finTwoNonregular_rainbowAlgebra_iff F M).mp
          (RainbowAlgebra.mem_toSubmodule.mp hM)
        have hlin : M = M 0 0 • b 0 + M 0 1 • b 1 + M 1 0 • b 2 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [b, hdiag, relAdjMatrix_def]
        rw [hlin]
        refine Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    have hcard : Module.finrank F
        (rainbowAlgebra F isRelRainbow_finTwoNonregularRainbow).toSubmodule = 3 := by
      rw [← hb_span, finrank_span_eq_card hb_indep, Fintype.card_fin]
    exact (finrank_rainbowAlgebra F isRelRainbow_finTwoNonregularRainbow).symm.trans hcard
  refine ⟨isThinRelJordanScheme_finTwoNonregularRainbow,
    not_isRegularRelRainbow_finTwoNonregularRainbow, hrank, ?_, fun M ↦ ?_⟩
  · rw [hrank, Fintype.card_fin]
    norm_num
  · rw [← CoherentJordanAlgebra.mem_toRainbowAlgebra, toRainbowAlgebra_coherentJordanAlgebra,
      exampleL285Phi_fixed_iff]
    exact mem_finTwoNonregular_rainbowAlgebra_iff F M

end ExampleL285

end Papers.arxiv_2509_04068
