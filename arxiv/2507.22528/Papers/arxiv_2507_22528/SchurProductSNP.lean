module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.PolymatroidIntegrality
public import Papers.arxiv_2507_22528.HookSupport
public import Papers.arxiv_2507_22528.MainTheorem

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.SkewTableau
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-!
# Saturated Newton Polytopes for Skew Schur Polynomials and Schur-Product Summands

This module proves the claim at L109 of `SuperSchur.tex`
(`arXiv:2507.22528v2`): every skew Schur polynomial `skewSchurPoly ℓ R κ ν` and every summand
`s_μ(x) * s_{(λ / μ)'}(y)` in `\eqref{SchurExpansion}` has a saturated Newton polytope over any
characteristic-zero commutative semiring `R`.

## Main declarations

* `skewCapacity`, `skewCapacity_def`, `isSubmodular_skewCapacity`, `isPolymatroidFn_skewCapacity`:
  the integer-valued polymatroid rank function `J ↦ ∑ c, min |J| (ν'_c - κ'_c)` on `Fin ℓ`.
* `mem_support_skewSchurPoly_iff_forall_subset`: full support characterization of
  `skewSchurPoly ℓ R κ ν` (when `κ ≤ ν` and `∀ c, ν.colLen c - κ.colLen c ≤ ℓ`) via
  `Tuple.sortDesc` reduction and submodular corner peeling.
* `newtonPolytope_skewSchurPoly_eq_basePolyhedron`: exact identification of the Newton polytope of
  `skewSchurPoly ℓ R κ ν` with the polymatroid base polyhedron of `skewCapacity ℓ κ ν`.
* `hasSaturatedNewtonPolytope_skewSchurPoly`: unconditional SNP property for every skew Schur
  polynomial `skewSchurPoly ℓ R κ ν`.
* `hasSaturatedNewtonPolytope_schur_mul_skewSchur`: SNP property for every Schur-product summand
  `rename Sum.inl (diagramSchurPoly k R μ) * rename Sum.inr (skewSchurPoly ℓ R μ^t lam^t)` in
  `\eqref{SchurExpansion}`.

## Source correspondence

Formalization of L109 of `SuperSchur.tex` (`arXiv:2507.22528v2`)
under standard Lean axioms:

* Support and SNP of skew Schur polynomials: `skewCapacity`, `isSubmodular_skewCapacity`,
  `mem_support_skewSchurPoly_iff_forall_subset`, `newtonPolytope_skewSchurPoly_eq_basePolyhedron`,
  `hasSaturatedNewtonPolytope_skewSchurPoly`.
* SNP of every summand in `\eqref{SchurExpansion}` (L109):
  `hasSaturatedNewtonPolytope_schur_mul_skewSchur`.
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial Optimization TauCeti

/-! ### Skew-Schur Capacity Polymatroid -/

section SkewCapacity

/-- The skew-Schur polymatroid capacity
`J ↦ ∑ c < ν.rowLen 0, min |J| (ν.colLen c - κ.colLen c)` on `Finset (Fin ℓ)`. -/
def skewCapacity (ℓ : ℕ) (κ ν : YoungDiagram) (J : Finset (Fin ℓ)) : ℤ :=
  ∑ c ∈ Finset.range (ν.rowLen 0), min (J.card : ℤ) ((ν.colLen c - κ.colLen c : ℕ) : ℤ)

/-- Definitional unfolding of `skewCapacity`. -/
theorem skewCapacity_def (ℓ : ℕ) (κ ν : YoungDiagram) (J : Finset (Fin ℓ)) :
    skewCapacity ℓ κ ν J =
      ∑ c ∈ Finset.range (ν.rowLen 0),
        min (J.card : ℤ) ((ν.colLen c - κ.colLen c : ℕ) : ℤ) := by
  rfl

private def skewCap (κ ν : YoungDiagram) (s : ℕ) : ℕ :=
  ∑ c ∈ Finset.range (ν.rowLen 0), min s (ν.colLen c - κ.colLen c)

private lemma skewCapacity_eq_skewCap (ℓ : ℕ) (κ ν : YoungDiagram) (J : Finset (Fin ℓ)) :
    skewCapacity ℓ κ ν J = (skewCap κ ν J.card : ℤ) := by
  rw [skewCapacity_def, skewCap, Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Nat.cast_min]

private lemma skewCapacity_empty (ℓ : ℕ) (κ ν : YoungDiagram) : skewCapacity ℓ κ ν ∅ = 0 := by
  rw [skewCapacity_def]
  exact Finset.sum_eq_zero fun c _ ↦ by
    simp only [Finset.card_empty, Nat.cast_zero]; exact min_eq_left (Int.natCast_nonneg _)

private lemma monotone_skewCapacity (ℓ : ℕ) (κ ν : YoungDiagram) :
    Monotone (skewCapacity ℓ κ ν) := fun _ _ hST ↦ by
  rw [skewCapacity_def, skewCapacity_def]
  exact Finset.sum_le_sum fun c _ ↦ min_le_min_right _ (Int.ofNat_le.mpr (Finset.card_le_card hST))

/-- `skewCapacity ℓ κ ν` is submodular on `Finset (Fin ℓ)`. -/
theorem isSubmodular_skewCapacity (ℓ : ℕ) (κ ν : YoungDiagram) :
    TauCeti.IsSubmodular (skewCapacity ℓ κ ν) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e he
  have hm : ∀ (J : Finset (Fin ℓ)), e ∉ J → marginalReturn (skewCapacity ℓ κ ν) e J =
      ∑ c ∈ Finset.range (ν.rowLen 0), if J.card < ν.colLen c - κ.colLen c then 1 else 0 := by
    intro J heJ
    rw [marginalReturn_def, skewCapacity_def, skewCapacity_def,
      Finset.card_insert_of_notMem heJ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> omega
  rw [hm T he, hm S (fun h ↦ he (hST h))]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have := Finset.card_le_card hST; split_ifs <;> omega

/-- `skewCapacity ℓ κ ν` is an integer-valued polymatroid rank function on `Fin ℓ`. -/
theorem isPolymatroidFn_skewCapacity (ℓ : ℕ) (κ ν : YoungDiagram) :
    IsPolymatroidFn (skewCapacity ℓ κ ν) :=
  ⟨skewCapacity_empty ℓ κ ν, monotone_skewCapacity ℓ κ ν, isSubmodular_skewCapacity ℓ κ ν⟩

private lemma skewCap_eq_sum_range_of_le (κ : YoungDiagram) {η : YoungDiagram} (s N : ℕ)
    (hN : η.rowLen 0 ≤ N) :
    skewCap κ η s = ∑ c ∈ Finset.range N, min s (η.colLen c - κ.colLen c) := by
  rw [skewCap, ← Finset.sum_subset (Finset.range_mono hN)]
  intro c _ hc_not
  have hge : η.rowLen 0 ≤ c := by simpa only [Finset.mem_range, not_lt] using hc_not
  have hnot : (0, c) ∉ η := by rw [YoungDiagram.mem_iff_lt_rowLen]; omega
  have hcol0 : η.colLen c = 0 := by
    by_contra hne; exact hnot (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
  simp [hcol0]

private lemma card_sdiff_eq_sum_colLen {κ ν : YoungDiagram} (hκν : κ ≤ ν) {N : ℕ}
    (hN : ν.rowLen 0 ≤ N) :
    ν.card - κ.card = ∑ c ∈ Finset.range N, (ν.colLen c - κ.colLen c) := by
  have hν_col0 : ν.transpose.colLen 0 ≤ N := by simpa [YoungDiagram.colLen_transpose] using hN
  have hκ_col0 : κ.transpose.colLen 0 ≤ N := by
    rw [YoungDiagram.colLen_transpose]; exact (YoungDiagram.rowLen_le_of_le hκν 0).trans hN
  have hν_card : ν.card = ∑ c ∈ Finset.range N, ν.colLen c := by
    rw [← YoungDiagram.card_transpose, YoungDiagram.card_eq_sum_range_rowLen ν.transpose hν_col0]
    simp_rw [YoungDiagram.rowLen_transpose]
  have hκ_card : κ.card = ∑ c ∈ Finset.range N, κ.colLen c := by
    rw [← YoungDiagram.card_transpose, YoungDiagram.card_eq_sum_range_rowLen κ.transpose hκ_col0]
    simp_rw [YoungDiagram.rowLen_transpose]
  have hsum : ∑ c ∈ Finset.range N, (ν.colLen c - κ.colLen c) + ∑ c ∈ Finset.range N, κ.colLen c =
      ∑ c ∈ Finset.range N, ν.colLen c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ Nat.sub_add_cancel (YoungDiagram.colLen_le_of_le hκν c)
  rw [hν_card, hκ_card]; omega

private lemma skewCapacity_univ_of_le {ℓ : ℕ} {κ ν : YoungDiagram} (hκν : κ ≤ ν)
    (hcol : ∀ c, ν.colLen c - κ.colLen c ≤ ℓ) :
    skewCapacity ℓ κ ν Finset.univ = ((ν.card - κ.card : ℕ) : ℤ) := by
  rw [skewCapacity_eq_skewCap, Finset.card_univ, Fintype.card_fin]
  have heq : skewCap κ ν ℓ = ν.card - κ.card := by
    rw [skewCap, card_sdiff_eq_sum_colLen hκν (le_refl _)]
    exact Finset.sum_congr rfl fun c _ ↦ min_eq_right (hcol c)
  rw [heq]

end SkewCapacity

/-! ### Support Characterization of Skew Schur Polynomials -/

section SkewSchurSupport

private lemma mem_support_skewSchurPoly_iff {ℓ : ℕ} {R : Type*} [CommSemiring R] [CharZero R]
    {κ ν : YoungDiagram} {d : Fin ℓ →₀ ℕ} :
    d ∈ (skewSchurPoly ℓ R κ ν).support ↔ ∃ T : BoundedSkewSSYT ℓ κ ν, T.weight = d := by
  rw [MvPolynomial.mem_support_iff, coeff_skewSchurPoly, Nat.cast_ne_zero, Nat.card_ne_zero]
  exact ⟨fun ⟨⟨T, hT⟩, _⟩ ↦ ⟨T, hT⟩, fun ⟨T, hT⟩ ↦ ⟨⟨⟨T, hT⟩⟩, Subtype.finite⟩⟩

private lemma exists_boundedSkewSSYT_comp_perm {ℓ : ℕ} {κ ν : YoungDiagram}
    (T : BoundedSkewSSYT ℓ κ ν) (σ : Equiv.Perm (Fin ℓ)) :
    ∃ T' : BoundedSkewSSYT ℓ κ ν, ∀ j : Fin ℓ, T'.weight j = T.weight (σ j) := by
  have hcoeff' : (skewSchurPoly ℓ ℕ κ ν).coeff (Finsupp.mapDomain σ.symm T.weight) ≠ 0 := by
    rw [← rename_skewSchurPoly (R := ℕ) κ ν σ.symm,
      MvPolynomial.coeff_rename_mapDomain σ.symm σ.symm.injective]
    exact MvPolynomial.mem_support_iff.mp (mem_support_skewSchurPoly_iff.mpr ⟨T, rfl⟩)
  obtain ⟨T', hT'⟩ :=
    mem_support_skewSchurPoly_iff.mp (MvPolynomial.mem_support_iff.mpr hcoeff')
  refine ⟨T', fun j ↦ ?_⟩
  rw [congrArg (fun f : Fin ℓ →₀ ℕ ↦ f j) hT']
  conv_lhs => rw [← σ.symm_apply_apply j]
  rw [Finsupp.mapDomain_apply_of_injective σ.symm.injective]

private lemma sum_le_skewCap_of_boundedSkewSSYT {ℓ : ℕ} {κ ν : YoungDiagram}
    (T : BoundedSkewSSYT ℓ κ ν) (J : Finset (Fin ℓ)) :
    ∑ j ∈ J, T.weight j ≤ skewCap κ ν J.card := by
  let S : Finset (ℕ × ℕ) :=
    (ν.cells \ κ.cells).filter fun cell ↦ ∃ j ∈ J, T.1 cell.1 cell.2 = j.1
  let f : Fin ℓ → Finset (ℕ × ℕ) :=
    fun j ↦ (ν.cells \ κ.cells).filter fun cell ↦ T.1 cell.1 cell.2 = j.1
  have hdisj : (J : Set (Fin ℓ)).PairwiseDisjoint f := fun j₁ _ j₂ _ hne ↦ by
    change Disjoint (f j₁) (f j₂); rw [Finset.disjoint_left]
    intro cell h₁ h₂; rw [Finset.mem_filter] at h₁ h₂
    exact hne (Fin.ext (h₁.2.symm.trans h₂.2))
  have hbi : J.biUnion f = S := by
    ext cell; simp only [Finset.mem_biUnion, Finset.mem_filter, f, S]
    exact ⟨fun ⟨j, hj, hc, hT⟩ ↦ ⟨hc, j, hj, hT⟩, fun ⟨hc, j, hj, hT⟩ ↦ ⟨j, hj, hc, hT⟩⟩
  have hsum_eq : ∑ j ∈ J, T.weight j = S.card := by
    simp_rw [BoundedSkewSSYT.weight_apply, SkewSemistandardYoungTableau.content_apply]
    change ∑ j ∈ J, (f j).card = S.card; rw [← Finset.card_biUnion hdisj, hbi]
  have hfib : S.card = ∑ c ∈ Finset.range (ν.rowLen 0), (S.filter fun cell ↦ cell.2 = c).card := by
    refine Finset.card_eq_sum_card_fiberwise fun cell hcell ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hcell
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp
      (ν.up_left_mem (Nat.zero_le cell.1) le_rfl ((YoungDiagram.mem_cells _).mp hcell.1.1)))
  rw [hsum_eq, hfib, skewCap]
  refine Finset.sum_le_sum fun c _ ↦ le_min ?_ ?_
  · let Sc : Finset (ℕ × ℕ) := S.filter fun cell ↦ cell.2 = c
    have hinj : Set.InjOn (fun cell : ℕ × ℕ ↦ T.1 cell.1 cell.2) (Sc : Set (ℕ × ℕ)) := by
      intro a ha b hb heq; dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff] at ha hb
      rcases ha with ⟨⟨⟨haν, haκ⟩, _⟩, rfl⟩; rcases hb with ⟨⟨⟨hbν, hbκ⟩, _⟩, hbc⟩
      have haκ' : (a.1, a.2) ∉ κ := fun h ↦ haκ ((YoungDiagram.mem_cells _).mpr h)
      have hbκ' : (b.1, a.2) ∉ κ :=
        fun h ↦ hbκ ((YoungDiagram.mem_cells _).mpr (by rw [← hbc] at h; exact h))
      have haν' : (a.1, a.2) ∈ ν := (YoungDiagram.mem_cells _).mp haν
      have hbν' : (b.1, a.2) ∈ ν := by simpa [← hbc] using (YoungDiagram.mem_cells _).mp hbν
      rcases lt_trichotomy a.1 b.1 with hlt | heq1 | hgt
      · have := T.1.col_strict hlt haκ' hbν'; rw [hbc] at heq; omega
      · exact Prod.ext heq1 hbc.symm
      · have := T.1.col_strict hgt hbκ' haν'; rw [hbc] at heq; omega
    have hmaps : Set.MapsTo (fun cell : ℕ × ℕ ↦ T.1 cell.1 cell.2) (Sc : Set (ℕ × ℕ))
        (J.image Fin.val : Set ℕ) := fun cell hcell ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hcell
      obtain ⟨j, hj, hT⟩ := hcell.1.2
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, hT.symm⟩)
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans Finset.card_image_le
  · let Sc : Finset (ℕ × ℕ) := S.filter fun cell ↦ cell.2 = c
    have hinj : Set.InjOn (fun cell : ℕ × ℕ ↦ cell.1) (Sc : Set (ℕ × ℕ)) := fun a ha b hb heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb; exact Prod.ext heq (ha.2.trans hb.2.symm)
    have hmaps : Set.MapsTo (fun cell : ℕ × ℕ ↦ cell.1) (Sc : Set (ℕ × ℕ))
        (Finset.Ico (κ.colLen c) (ν.colLen c) : Set ℕ) := fun cell hcell ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff] at hcell
      rcases hcell with ⟨⟨⟨hν, hκ⟩, _⟩, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Ico]
      refine ⟨?_, YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hν)⟩
      by_contra hnot
      exact hκ ((YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_not_ge hnot)))
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Nat.card_Ico _ _)

private lemma peel_skewCap {ℓ : ℕ} {κ ν : YoungDiagram}
    {D : ℕ → ℕ} {m : ℕ} (hD0 : D 0 = 0)
    (hD_lam : ∀ s ≤ ℓ, D s + m ≤ skewCap κ ν (s + 1))
    (hcard_ν : ν.card - κ.card = D ℓ + m) (m' : ℕ) :
    ∀ η : YoungDiagram, κ ≤ η → η ≤ ν →
      (∀ c, ν.colLen c - η.colLen c ≤ 1) → (∀ c, η.colLen c - κ.colLen c ≤ ℓ) →
      (∀ s ≤ ℓ, D s ≤ skewCap κ η s) → η.card - κ.card = D ℓ + m' →
      ∃ lam' : YoungDiagram, κ ≤ lam' ∧ lam' ≤ ν ∧
        (∀ c, ν.colLen c - lam'.colLen c ≤ 1) ∧ (∀ c, lam'.colLen c - κ.colLen c ≤ ℓ) ∧
        (∀ s ≤ ℓ, D s ≤ skewCap κ lam' s) ∧ lam'.card - κ.card = D ℓ := by
  induction m' with
  | zero =>
    intro η hκη hην hcol1 hcolℓ hD hcard
    exact ⟨η, hκη, hην, hcol1, hcolℓ, hD, by simpa using hcard⟩
  | succ m'' ih =>
    intro η hκη hην hcol1 hcolℓ hD hcard
    have hη_le_ν_card : η.card ≤ ν.card := Finset.card_le_card hην
    have hκ_le_η_card : κ.card ≤ η.card := Finset.card_le_card hκη
    let T : Finset ℕ := (Finset.range (ℓ + 1)).filter fun s ↦ D s = skewCap κ η s
    have h0_mem : 0 ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos ℓ), by simp [hD0, skewCap]⟩
    obtain ⟨sstar, hsstar_mem, hsstar_max⟩ : ∃ sstar ∈ T, ∀ s ∈ T, s ≤ sstar :=
      ⟨T.max' ⟨0, h0_mem⟩, Finset.max'_mem T ⟨0, h0_mem⟩, fun s hs ↦ Finset.le_max' T s hs⟩
    have hsstar_f := Finset.mem_filter.mp hsstar_mem
    have hsstar_le : sstar ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsstar_f.1)
    have hsstar_eq : D sstar = skewCap κ η sstar := hsstar_f.2
    let U : Finset ℕ := (Finset.range (ν.rowLen 0)).filter
      fun c ↦ η.colLen c = ν.colLen c ∧ κ.colLen c + sstar < η.colLen c
    have hU : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hU_empty
      have hcap_eq : skewCap κ ν (sstar + 1) = skewCap κ η sstar + (ν.card - η.card) := by
        rw [skewCap, skewCap_eq_sum_range_of_le κ sstar (ν.rowLen 0)
            (YoungDiagram.rowLen_le_of_le hην 0),
          card_sdiff_eq_sum_colLen hην (le_refl _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hκ_c := YoungDiagram.colLen_le_of_le hκη c
        have hη_c := YoungDiagram.colLen_le_of_le hην c
        have h1_c := hcol1 c
        by_cases heq : η.colLen c = ν.colLen c
        · have hc_not : c ∉ U := by rw [hU_empty]; simp
          have hle_c : η.colLen c ≤ κ.colLen c + sstar := by
            by_contra hlt; exact hc_not (Finset.mem_filter.mpr ⟨hc, heq, lt_of_not_ge hlt⟩)
          have h1 : min (sstar + 1) (ν.colLen c - κ.colLen c) = ν.colLen c - κ.colLen c :=
            min_eq_right (by omega)
          have h2 : min sstar (η.colLen c - κ.colLen c) = η.colLen c - κ.colLen c :=
            min_eq_right (by omega)
          omega
        · have hsucc : ν.colLen c = η.colLen c + 1 := by omega
          have hdiff : ν.colLen c - κ.colLen c = (η.colLen c - κ.colLen c) + 1 := by omega
          rw [hdiff, hsucc]; omega
      have := hD_lam sstar hsstar_le; omega
    obtain ⟨c0, hc0_mem, hc0_max⟩ : ∃ c0 ∈ U, ∀ c ∈ U, c ≤ c0 :=
      ⟨U.max' hU, Finset.max'_mem U hU, fun c hc ↦ Finset.le_max' U c hc⟩
    have hc0_f := Finset.mem_filter.mp hc0_mem
    have hc0_row0 : c0 < ν.rowLen 0 := Finset.mem_range.mp hc0_f.1
    rcases hc0_f.2 with ⟨hc0_eq, hc0_gt⟩
    have hcell_corner : η.IsCorner (η.colLen c0 - 1, c0) := by
      rw [YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_colLen,
        YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
      dsimp
      refine ⟨by omega, ?_, by omega⟩
      intro hlt
      have hcol_succ : η.colLen (c0 + 1) = η.colLen c0 :=
        le_antisymm (η.colLen_anti c0 (c0 + 1) (Nat.le_succ c0)) (by omega)
      have hsucc_eq : η.colLen (c0 + 1) = ν.colLen (c0 + 1) :=
        le_antisymm (YoungDiagram.colLen_le_of_le hην (c0 + 1))
          (by have := ν.colLen_anti c0 (c0 + 1) (Nat.le_succ c0); omega)
      have hrow_succ : c0 + 1 < ν.rowLen 0 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      have hanti_κ := κ.colLen_anti c0 (c0 + 1) (Nat.le_succ c0)
      have hle := hc0_max (c0 + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrow_succ, hsucc_eq, by omega⟩)
      omega
    let η' : YoungDiagram := η.erase (η.colLen c0 - 1, c0)
    have hκη' : κ ≤ η' := fun x hx ↦ (hcell_corner.mem_erase_iff).mpr ⟨hκη hx, by
      rintro rfl; have := YoungDiagram.mem_iff_lt_colLen.mp hx; omega⟩
    have hη'ν : η' ≤ ν := le_trans (η.erase_le _) hην
    have hcol1' : ∀ c, ν.colLen c - η'.colLen c ≤ 1 := fun c ↦ by
      rw [hcell_corner.colLen_erase]; dsimp; split_ifs with hc
      · rw [← hc]; omega
      · exact hcol1 c
    have hcolℓ' : ∀ c, η'.colLen c - κ.colLen c ≤ ℓ := fun c ↦ by
      have hle : η'.colLen c ≤ η.colLen c := YoungDiagram.colLen_le_of_le (η.erase_le _) c
      have := hcolℓ c; omega
    have hcard' : η'.card - κ.card = D ℓ + m'' := by
      have hce : η'.card + 1 = η.card := hcell_corner.card_erase
      have hκle : κ.card ≤ η'.card := Finset.card_le_card hκη'; omega
    have hD' : ∀ s ≤ ℓ, D s ≤ skewCap κ η' s := fun s hs ↦ by
      have hη_r0 := YoungDiagram.rowLen_le_of_le hην 0
      have hη'_r0 := YoungDiagram.rowLen_le_of_le hη'ν 0
      by_cases hs_le : s ≤ sstar
      · have heq : skewCap κ η' s = skewCap κ η s := by
          rw [skewCap_eq_sum_range_of_le κ s (ν.rowLen 0) hη'_r0,
            skewCap_eq_sum_range_of_le κ s (ν.rowLen 0) hη_r0]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hcell_corner.colLen_erase]; dsimp; split_ifs with hc
          · rw [← hc, min_eq_left (by omega), min_eq_left (by omega)]
          · rfl
        rw [heq]; exact hD s hs
      · have hnot_mem : s ∉ T := fun hm ↦ Nat.lt_irrefl sstar
          (lt_of_lt_of_le (lt_of_not_ge hs_le) (hsstar_max s hm))
        have hDs_lt : D s + 1 ≤ skewCap κ η s := lt_of_le_of_ne (hD s hs) fun heq ↦
          hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs), heq⟩)
        have hdiff_le : skewCap κ η s ≤ skewCap κ η' s + 1 := by
          rw [skewCap_eq_sum_range_of_le κ s (ν.rowLen 0) hη_r0,
            skewCap_eq_sum_range_of_le κ s (ν.rowLen 0) hη'_r0]
          have hsum_le : ∑ c ∈ Finset.range (ν.rowLen 0), min s (η.colLen c - κ.colLen c) ≤
              ∑ c ∈ Finset.range (ν.rowLen 0),
                (min s (η'.colLen c - κ.colLen c) + if c0 = c then 1 else 0) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            rw [hcell_corner.colLen_erase]; dsimp; split_ifs <;> omega
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at hsum_le
          simpa [hc0_row0] using hsum_le
        omega
    exact ih η' hκη' hη'ν hcol1' hcolℓ' hD' hcard'

private lemma exists_boundedSkewSSYT_of_antitone :
    ∀ {ℓ : ℕ} {κ ν : YoungDiagram}, κ ≤ ν → (∀ c, ν.colLen c - κ.colLen c ≤ ℓ) →
      ∀ {d : Fin ℓ → ℕ}, Antitone d →
        (∀ s ≤ ℓ, ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℕ) < s), d j ≤
          skewCap κ ν s) →
        ∑ j : Fin ℓ, d j = ν.card - κ.card →
        ∃ T : BoundedSkewSSYT ℓ κ ν, ∀ j : Fin ℓ, T.weight j = d j := by
  intro ℓ; induction ℓ with
  | zero =>
    intro κ ν hκν hcol _ _ _ _
    have heq : κ = ν := by
      ext ⟨r, c⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
        YoungDiagram.mem_iff_lt_colLen]
      have := YoungDiagram.colLen_le_of_le hκν c; have := hcol c; omega
    subst heq; exact ⟨default, fun j ↦ j.elim0⟩
  | succ ℓ ih =>
    intro κ ν hκν hcol d hd hpre hsum
    let m : ℕ := d (Fin.last ℓ)
    let d' : Fin ℓ → ℕ := Fin.init d
    have hd' : Antitone d' := fun _ _ hj ↦ hd (Fin.castSucc_le_castSucc_iff.mpr hj)
    let D : ℕ → ℕ := fun s ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℕ) < s), d' j
    have hD0 : D 0 = 0 := by simp [D]
    have hDℓ : D ℓ = ∑ j : Fin ℓ, d' j := by simp [D]
    have hsum_d : ∑ j : Fin (ℓ + 1), d j = ∑ j : Fin ℓ, d' j + m := Fin.sum_univ_castSucc d
    have hcard_ν : ν.card - κ.card = D ℓ + m := by omega
    have hD_eq : ∀ s ≤ ℓ,
        D s = ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s), d j := by
      intro s hs; symm
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hs⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j hj ↦ ⟨j.castSucc, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩)
        (fun _ _ ↦ rfl)
    have hD_lam : ∀ s ≤ ℓ, D s + m ≤ skewCap κ ν (s + 1) := fun s hs ↦ by
      by_cases hsℓ : s < ℓ
      · let js : Fin (ℓ + 1) := ⟨s, lt_trans hsℓ (Nat.lt_succ_self ℓ)⟩
        have hm_le : m ≤ d js := hd (Fin.mk_le_mk.mpr (Nat.le_of_lt hsℓ))
        have hfilt : Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s + 1) =
            insert js (Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, js]; omega
        have hnot : js ∉ Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ (j : ℕ) < s) := by simp [js]
        have hstep := hpre (s + 1) (Nat.succ_le_succ hs)
        rw [hfilt, Finset.sum_insert hnot, ← hD_eq s hs] at hstep; omega
      · have hs_eq : s = ℓ := by omega
        rw [hs_eq]
        have hstep := hpre (ℓ + 1) le_rfl
        have huniv : Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ (j : ℕ) < ℓ + 1) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ ↦ j.isLt
        rw [huniv, hsum_d, ← hDℓ] at hstep; exact hstep
    let μ₀ : YoungDiagram :=
      { cells := ν.cells.filter fun cell ↦ cell.1 < κ.colLen cell.2 + ℓ
        isLowerSet := fun _ _ hc hc₂ ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hc₂ ⊢
          have := κ.colLen_anti _ _ hc.2; have := hc.1
          exact ⟨ν.isLowerSet hc hc₂.1, by omega⟩ }
    have hκμ₀ : κ ≤ μ₀ := fun cell hcell ↦
      Finset.mem_filter.mpr ⟨hκν hcell, by have := YoungDiagram.mem_iff_lt_colLen.mp hcell; omega⟩
    have hμ₀ν : μ₀ ≤ ν := fun _ hcell ↦ (Finset.mem_filter.mp hcell).1
    have hμ₀_colLen : ∀ c, μ₀.colLen c = min (ν.colLen c) (κ.colLen c + ℓ) := fun c ↦ by
      have hiff : ∀ i, i < μ₀.colLen c ↔ i < min (ν.colLen c) (κ.colLen c + ℓ) := fun i ↦ by
        rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_cells]
        change (i, c) ∈ ν.cells.filter _ ↔ _
        rw [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, lt_min_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
      · exact absurd ((hiff _).mp hgt) (lt_irrefl _)
    have hcol1_μ₀ : ∀ c, ν.colLen c - μ₀.colLen c ≤ 1 := fun c ↦ by
      rw [hμ₀_colLen]; have := hcol c; omega
    have hcolℓ_μ₀ : ∀ c, μ₀.colLen c - κ.colLen c ≤ ℓ := fun c ↦ by rw [hμ₀_colLen]; omega
    have hD_μ₀ : ∀ s ≤ ℓ, D s ≤ skewCap κ μ₀ s := fun s hs ↦ by
      have hcap_eq : skewCap κ μ₀ s = skewCap κ ν s := by
        rw [skewCap_eq_sum_range_of_le κ s (ν.rowLen 0) (YoungDiagram.rowLen_le_of_le hμ₀ν 0),
          skewCap]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hμ₀_colLen]; have := YoungDiagram.colLen_le_of_le hκν c; omega
      rw [hcap_eq, hD_eq s hs]; exact hpre s (Nat.le_succ_of_le hs)
    have hDℓ_le : D ℓ ≤ μ₀.card - κ.card := by
      have heq : skewCap κ μ₀ ℓ = μ₀.card - κ.card := by
        rw [skewCap, card_sdiff_eq_sum_colLen hκμ₀ (le_refl _)]
        exact Finset.sum_congr rfl fun c _ ↦ min_eq_right (hcolℓ_μ₀ c)
      rw [← heq]; exact hD_μ₀ ℓ le_rfl
    obtain ⟨lam', hκlam', hlam'ν, hcol1', hcolℓ', hlam'_cap, hlam'_card⟩ :=
      peel_skewCap hD0 hD_lam hcard_ν ((μ₀.card - κ.card) - D ℓ)
        μ₀ hκμ₀ hμ₀ν hcol1_μ₀ hcolℓ_μ₀ hD_μ₀ (by omega)
    obtain ⟨T', hT'⟩ := ih hκlam' hcolℓ' hd' hlam'_cap (by rw [← hDℓ, hlam'_card])
    let entry : ℕ → ℕ → ℕ :=
      fun i j ↦ if (i, j) ∈ lam' then T'.1 i j else if (i, j) ∈ ν then ℓ else 0
    let S : SkewSemistandardYoungTableau κ ν :=
      { entry := entry, le := hκν
        row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
          dsimp [entry]
          by_cases h2' : (i, j₂) ∈ lam'
          · rw [ite_eq_left (lam'.up_left_mem le_rfl hj.le h2'), ite_eq_left h2']
            exact T'.1.row_weak hj h2'
          · rw [ite_eq_right h2', ite_eq_left h₂]
            by_cases h1' : (i, j₁) ∈ lam'
            · rw [ite_eq_left h1']; exact le_of_lt (T'.entry_lt (Finset.mem_sdiff.mpr ⟨h1', h₁⟩))
            · rw [ite_eq_right h1', ite_eq_left (ν.up_left_mem le_rfl hj.le h₂)]
        col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
          dsimp [entry]
          by_cases h2' : (i₂, j) ∈ lam'
          · rw [ite_eq_left (lam'.up_left_mem hi.le le_rfl h2'), ite_eq_left h2']
            exact T'.1.col_strict hi h₁ h2'
          · rw [ite_eq_right h2', ite_eq_left h₂]
            by_cases h1' : (i₁, j) ∈ lam'
            · rw [ite_eq_left h1']; exact T'.entry_lt (Finset.mem_sdiff.mpr ⟨h1', h₁⟩)
            · exfalso
              have hlt₂ : i₂ < ν.colLen j := YoungDiagram.mem_iff_lt_colLen.mp h₂
              have hle₁ : lam'.colLen j ≤ i₁ := by
                by_contra hnot; exact h1' (YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_not_ge hnot))
              have hc1 := hcol1' j; omega
        zeros_inner' := fun {i j} hc ↦ by simp [entry, hκlam' hc, T'.1.zeros_of_mem_inner hc]
        zeros' := fun {i j} hc ↦ by
          have hnot : (i, j) ∉ lam' := fun h ↦ hc (hlam'ν h); simp [entry, hnot, hc] }
    let T : BoundedSkewSSYT (ℓ + 1) κ ν :=
      ⟨S, fun i j hc ↦ by
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
        change entry i j < ℓ + 1; dsimp [entry]
        by_cases h' : (i, j) ∈ lam'
        · rw [ite_eq_left h']
          exact Nat.lt_succ_of_lt (T'.entry_lt (Finset.mem_sdiff.mpr ⟨h', hc.2⟩))
        · rw [ite_eq_right h', ite_eq_left hc.1]; exact Nat.lt_succ_self ℓ⟩
    refine ⟨T, fun j ↦ Fin.lastCases ?_ ?_ j⟩
    · rw [BoundedSkewSSYT.weight_apply, SkewSemistandardYoungTableau.content_apply]
      have hfilt : ((ν.cells \ κ.cells).filter
          fun cell ↦ T.1 cell.1 cell.2 = (Fin.last ℓ : Fin (ℓ + 1)).1) = ν.cells \ lam'.cells := by
        ext cell; simp only [Finset.mem_filter, Finset.mem_sdiff, Fin.val_last]
        constructor
        · rintro ⟨⟨hcν, hcκ⟩, hT⟩
          refine ⟨hcν, fun hc' ↦ ?_⟩
          have hlt := T'.entry_lt (Finset.mem_sdiff.mpr ⟨hc', hcκ⟩)
          have hc'' : (cell.1, cell.2) ∈ lam' := hc'
          change entry cell.1 cell.2 = ℓ at hT; simp only [entry, hc'', ↓reduceIte] at hT; omega
        · rintro ⟨hcν, hnot⟩
          have hnot' : (cell.1, cell.2) ∉ lam' := hnot
          have hcν' : (cell.1, cell.2) ∈ ν := hcν
          refine ⟨⟨hcν, fun h ↦ hnot' (hκlam' h)⟩, ?_⟩
          change entry _ _ = ℓ; simp [entry, hnot', hcν']
      rw [hfilt, Finset.card_sdiff_of_subset hlam'ν]
      have h1 : κ.card ≤ lam'.card := Finset.card_le_card hκlam'
      have h2 : lam'.card ≤ ν.card := Finset.card_le_card hlam'ν
      change ν.card - lam'.card = d (Fin.last ℓ); omega
    · intro j'
      change T.weight j'.castSucc = d' j'
      rw [← hT' j', BoundedSkewSSYT.weight_apply, BoundedSkewSSYT.weight_apply,
        SkewSemistandardYoungTableau.content_apply, SkewSemistandardYoungTableau.content_apply]
      congr 1; ext cell
      simp only [Finset.mem_filter, Finset.mem_sdiff, Fin.val_castSucc]
      constructor
      · rintro ⟨⟨hcν, hcκ⟩, hT⟩
        have hcν' : (cell.1, cell.2) ∈ ν := hcν
        change entry cell.1 cell.2 = j'.1 at hT; dsimp [entry] at hT
        by_cases h1 : (cell.1, cell.2) ∈ lam'
        · simp only [h1, ↓reduceIte] at hT; exact ⟨⟨h1, hcκ⟩, hT⟩
        · simp only [h1, hcν', ↓reduceIte] at hT; exfalso; have := j'.2; omega
      · rintro ⟨⟨hc', hcκ⟩, hT'⟩
        have hc'' : (cell.1, cell.2) ∈ lam' := hc'
        exact ⟨⟨hlam'ν hc', hcκ⟩, by change entry _ _ = j'.1; simp [entry, hc'', hT']⟩

/-- Characterization of the monomial support of `skewSchurPoly ℓ R κ ν` (when `κ ≤ ν` and every
column of `ν / κ` has height at most `ℓ`) by polymatroid subset inequalities for
`skewCapacity ℓ κ ν` and total weight `ν.card - κ.card`. -/
theorem mem_support_skewSchurPoly_iff_forall_subset {ℓ : ℕ} {R : Type*} [CommSemiring R]
    [CharZero R] {κ ν : YoungDiagram} (hκν : κ ≤ ν)
    (hcol : ∀ c, ν.colLen c - κ.colLen c ≤ ℓ) {d : Fin ℓ →₀ ℕ} :
    d ∈ (skewSchurPoly ℓ R κ ν).support ↔
      (∀ J : Finset (Fin ℓ), ∑ j ∈ J, (d j : ℤ) ≤ skewCapacity ℓ κ ν J) ∧
        ∑ j : Fin ℓ, d j = ν.card - κ.card := by
  rw [mem_support_skewSchurPoly_iff]
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨fun J ↦ ?_, T.sum_weight⟩
    rw [skewCapacity_eq_skewCap]; exact_mod_cast sum_le_skewCap_of_boundedSkewSSYT T J
  · rintro ⟨hsub, hsum⟩
    let σ : Equiv.Perm (Fin ℓ) := Tuple.sortDesc (d : Fin ℓ → ℕ)
    have hpre : ∀ s ≤ ℓ,
        ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ (j : ℕ) < s), d (σ j) ≤ skewCap κ ν s := by
      intro s hs
      let J₀ : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦ (j : ℕ) < s
      let J : Finset (Fin ℓ) := J₀.image σ
      have hJ₀_card : J₀.card = s := by
        have hbij : J₀.card = (Finset.range s).card :=
          Finset.card_bij (fun j _ ↦ (j : ℕ))
            (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ heq ↦ Fin.ext heq)
            (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hs⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        simpa using hbij
      have hJ_card : J.card = s := by rw [Finset.card_image_of_injective _ σ.injective, hJ₀_card]
      have hsum_eq : ∑ j ∈ J₀, d (σ j) = ∑ j ∈ J, d j :=
        (Finset.sum_image fun _ _ _ _ heq ↦ σ.injective heq).symm
      have hle := hsub J; rw [skewCapacity_eq_skewCap, hJ_card] at hle
      rw [hsum_eq]; exact_mod_cast hle
    have hsum' : ∑ j : Fin ℓ, d (σ j) = ν.card - κ.card := by rwa [Equiv.sum_comp σ d]
    obtain ⟨T', hT'⟩ :=
      exists_boundedSkewSSYT_of_antitone hκν hcol (Tuple.antitone_sortDesc (d : Fin ℓ → ℕ))
        hpre hsum'
    obtain ⟨T, hT⟩ := exists_boundedSkewSSYT_comp_perm T' σ.symm
    exact ⟨T, by ext j; rw [hT, hT']; exact congrArg d (σ.apply_symm_apply j)⟩

end SkewSchurSupport

/-! ### SNP of Skew Schur Polynomials and Schur-Product Summands -/

section SkewSchurSNP

private lemma exponentSupport_skewSchurPoly_eq_basePolyhedron_inter_intPoints (ℓ : ℕ) (R : Type*)
    [CommSemiring R] [CharZero R] {κ ν : YoungDiagram} (hκν : κ ≤ ν)
    (hcol : ∀ c, ν.colLen c - κ.colLen c ≤ ℓ) :
    (skewSchurPoly ℓ R κ ν).exponentSupport =
      basePolyhedron (fun J ↦ (skewCapacity ℓ κ ν J : ℝ)) ∩ intPoints (Fin ℓ) := by
  let f : Finset (Fin ℓ) → ℝ := fun J ↦ (skewCapacity ℓ κ ν J : ℝ)
  have hf_mono : Monotone f := fun _ _ hST ↦ Int.cast_le.mpr (monotone_skewCapacity ℓ κ ν hST)
  ext x; rw [MvPolynomial.mem_exponentSupport_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [mem_support_skewSchurPoly_iff_forall_subset hκν hcol] at hd
    refine ⟨?_, ⟨fun j ↦ (d j : ℤ), rfl⟩⟩
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun J ↦ ?_, ?_⟩
    · simp only [exponentCast_apply]; exact_mod_cast hd.1 J
    · simp only [exponentCast_apply, skewCapacity_univ_of_le hκν hcol]; exact_mod_cast hd.2
  · rintro ⟨hxB, hxZ⟩
    have hx_nonneg : ∀ j : Fin ℓ, 0 ≤ x j :=
      (basePolyhedron_subset_polymatroid_of_monotone hf_mono hxB).1
    obtain ⟨z, rfl⟩ := hxZ
    have hz_nonneg : ∀ j : Fin ℓ, 0 ≤ z j := fun j ↦ by simpa using hx_nonneg j
    let d : Fin ℓ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ (z j).toNat
    have hd_cast : exponentCast d = fun j ↦ (z j : ℝ) := by
      ext j; change (((z j).toNat : ℕ) : ℝ) = (z j : ℝ)
      exact_mod_cast Int.toNat_of_nonneg (hz_nonneg j)
    refine ⟨d, ?_, hd_cast⟩
    rw [mem_support_skewSchurPoly_iff_forall_subset hκν hcol,
      mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at *
    have hz_eq : ∀ j : Fin ℓ, ((Pi.intCastAddMonoidHom (Fin ℓ) z j : ℝ)) = (d j : ℝ) :=
      fun j ↦ by simpa using (congrFun hd_cast j).symm
    exact ⟨fun J ↦ by have hle := hxB.1 J; simp only [hz_eq] at hle; exact_mod_cast hle,
      by have htot := hxB.2; simp only [hz_eq, skewCapacity_univ_of_le hκν hcol] at htot
         exact_mod_cast htot⟩

/-- Exact identification of the Newton polytope of `skewSchurPoly ℓ R κ ν` (when `κ ≤ ν` and
`∀ c, ν.colLen c - κ.colLen c ≤ ℓ`) with the polymatroid base polyhedron of
`skewCapacity ℓ κ ν`. -/
theorem newtonPolytope_skewSchurPoly_eq_basePolyhedron (ℓ : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] {κ ν : YoungDiagram} (hκν : κ ≤ ν)
    (hcol : ∀ c, ν.colLen c - κ.colLen c ≤ ℓ) :
    (skewSchurPoly ℓ R κ ν).newtonPolytope =
      basePolyhedron (fun J ↦ (skewCapacity ℓ κ ν J : ℝ)) := by
  rw [MvPolynomial.newtonPolytope_def,
    exponentSupport_skewSchurPoly_eq_basePolyhedron_inter_intPoints ℓ R hκν hcol,
    ← integerHull_def]
  exact integerHull_basePolyhedron_eq (isSubmodular_skewCapacity ℓ κ ν)

/-- Every skew Schur polynomial `skewSchurPoly ℓ R κ ν` over a characteristic-zero commutative
semiring `R` has a saturated Newton polytope. -/
theorem hasSaturatedNewtonPolytope_skewSchurPoly (ℓ : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] (κ ν : YoungDiagram) :
    HasSaturatedNewtonPolytope (skewSchurPoly ℓ R κ ν) := by
  by_cases hκν : κ ≤ ν
  · by_cases hcol : ∀ c, ν.colLen c - κ.colLen c ≤ ℓ
    · rw [hasSaturatedNewtonPolytope_iff,
        newtonPolytope_skewSchurPoly_eq_basePolyhedron ℓ R hκν hcol,
        exponentSupport_skewSchurPoly_eq_basePolyhedron_inter_intPoints ℓ R hκν hcol]
    · push Not at hcol; obtain ⟨c, hc⟩ := hcol
      have hempty : IsEmpty (BoundedSkewSSYT ℓ κ ν) := ⟨fun T ↦ by
        have hle : ∀ i ≤ ℓ, i ≤ T.1 (κ.colLen c + i) c := fun i ↦ by
          induction i with
          | zero => intro _; exact Nat.zero_le _
          | succ i ih =>
            intro hi
            have hnotκ : (κ.colLen c + i, c) ∉ κ := by
              rw [YoungDiagram.mem_iff_lt_colLen]; omega
            have hmemν : (κ.colLen c + (i + 1), c) ∈ ν :=
              YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
            have hlt := T.1.col_strict (show κ.colLen c + i < κ.colLen c + (i + 1) by omega)
              hnotκ hmemν
            have := ih (Nat.le_of_succ_le hi); omega
        have hℓ_le := hle ℓ le_rfl
        have hmem : (κ.colLen c + ℓ, c) ∈ ν.cells \ κ.cells := Finset.mem_sdiff.mpr
          ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega)),
            fun h ↦ by rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at h; omega⟩
        have hlt_ℓ := T.entry_lt hmem
        omega⟩
      have hzero : skewSchurPoly ℓ R κ ν = 0 := by rw [skewSchurPoly_eq_sum, Fintype.sum_empty]
      rw [hzero, hasSaturatedNewtonPolytope_iff]; simp
  · rw [skewSchurPoly_eq_zero_of_not_le hκν, hasSaturatedNewtonPolytope_iff]; simp

private lemma coeff_rename_inl_mul_inr {σ τ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) (g : MvPolynomial τ R) (u : σ →₀ ℕ) (v : τ →₀ ℕ) :
    (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g).coeff
        (Finsupp.mapDomain Sum.inl u + Finsupp.mapDomain Sum.inr v) =
      f.coeff u * g.coeff v := by
  classical
  let w : σ ⊕ τ →₀ ℕ := Finsupp.mapDomain Sum.inl u + Finsupp.mapDomain Sum.inr v
  have hprod : MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g =
      ∑ a ∈ f.support, ∑ b ∈ g.support, MvPolynomial.monomial
        (Finsupp.mapDomain Sum.inl a + Finsupp.mapDomain Sum.inr b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial]
  rw [hprod, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have heq_iff : ∀ (a : σ →₀ ℕ) (b : τ →₀ ℕ),
      (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) a + Finsupp.mapDomain Sum.inr b = w) ↔
        a = u ∧ b = v := fun a b ↦ by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
    · ext x
      have hx := congrArg (fun φ : σ ⊕ τ →₀ ℕ ↦ φ (Sum.inl x)) h
      simp only [w, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hx
      rwa [Finsupp.mapDomain_of_notMem_range, Finsupp.mapDomain_of_notMem_range, add_zero,
        add_zero] at hx
      · rintro ⟨y, hy⟩; cases hy
      · rintro ⟨y, hy⟩; cases hy
    · ext y
      have hy := congrArg (fun φ : σ ⊕ τ →₀ ℕ ↦ φ (Sum.inr y)) h
      simp only [w, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hy
      rwa [Finsupp.mapDomain_of_notMem_range, Finsupp.mapDomain_of_notMem_range, zero_add,
        zero_add] at hy
      · rintro ⟨x, hx⟩; cases hx
      · rintro ⟨x, hx⟩; cases hx
  rw [Finset.sum_eq_single u (fun a _ hau ↦ Finset.sum_eq_zero fun b _ ↦
      ite_eq_right fun h ↦ absurd ((heq_iff a b).mp h).1 hau)
    (fun hu ↦ by simp [w, MvPolynomial.notMem_support_iff.mp hu])]
  rw [Finset.sum_eq_single v (fun b _ hbv ↦
      ite_eq_right fun h ↦ absurd ((heq_iff u b).mp h).2 hbv)
    (fun hv ↦ by simp [w, MvPolynomial.notMem_support_iff.mp hv])]
  simp [w]

private lemma newtonPolytope_rename_subset {σ ι R : Type*} [CommSemiring R]
    (e : σ → ι) (L : (σ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hL : ∀ u : σ →₀ ℕ, exponentCast (Finsupp.mapDomain e u) = L (exponentCast u))
    (f : MvPolynomial σ R) :
    (MvPolynomial.rename e f).newtonPolytope ⊆ L '' f.newtonPolytope := by
  classical
  have hexp : (MvPolynomial.rename e f).exponentSupport ⊆ L '' f.exponentSupport := by
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hz
    have hcoeff_ne : (MvPolynomial.rename e f).coeff w ≠ 0 := MvPolynomial.mem_support_iff.mp hw
    have hex : ∃ u ∈ f.support, Finsupp.mapDomain e u = w := by
      by_contra hnot; push Not at hnot
      refine hcoeff_ne ?_
      conv_lhs => rw [f.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun u hu ↦ by
        rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
        exact ite_eq_right (hnot u hu)
    obtain ⟨u, hu, rfl⟩ := hex
    exact ⟨exponentCast u, MvPolynomial.mem_exponentSupport_iff.mpr ⟨u, hu, rfl⟩, (hL u).symm⟩
  rw [MvPolynomial.newtonPolytope_def, MvPolynomial.newtonPolytope_def, LinearMap.image_convexHull]
  exact convexHull_mono hexp

private lemma hasSaturatedNewtonPolytope_rename_inl_mul_inr {σ τ R : Type*}
    [CommSemiring R] [CharZero R] {f : MvPolynomial σ R} {g : MvPolynomial τ R}
    (hf : HasSaturatedNewtonPolytope f) (hg : HasSaturatedNewtonPolytope g)
    (hf_nat : ∀ u, ∃ n : ℕ, f.coeff u = (n : R))
    (hg_nat : ∀ v, ∃ m : ℕ, g.coeff v = (m : R)) :
    HasSaturatedNewtonPolytope (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) := by
  rw [hasSaturatedNewtonPolytope_iff_subset]
  let inlMap : (σ → ℝ) →ₗ[ℝ] (σ ⊕ τ → ℝ) :=
    { toFun := fun x ↦ Sum.elim x 0
      map_add' := fun x y ↦ by ext (i | j) <;> simp
      map_smul' := fun c x ↦ by ext (i | j) <;> simp }
  let inrMap : (τ → ℝ) →ₗ[ℝ] (σ ⊕ τ → ℝ) :=
    { toFun := fun y ↦ Sum.elim 0 y
      map_add' := fun x y ↦ by ext (i | j) <;> simp
      map_smul' := fun c x ↦ by ext (i | j) <;> simp }
  have hnewt_inl := newtonPolytope_rename_subset Sum.inl inlMap (fun u ↦ by
    ext (i | j)
    · simp [inlMap, exponentCast_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    · rw [exponentCast_apply, Finsupp.mapDomain_of_notMem_range]
      · simp [inlMap]
      · rintro ⟨x, hx⟩; cases hx) f
  have hnewt_inr := newtonPolytope_rename_subset Sum.inr inrMap (fun v ↦ by
    ext (i | j)
    · rw [exponentCast_apply, Finsupp.mapDomain_of_notMem_range]
      · simp [inrMap]
      · rintro ⟨y, hy⟩; cases hy
    · simp [inrMap, exponentCast_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]) g
  rintro z ⟨hzN, hzInt⟩
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Set.mem_add.mp (MvPolynomial.newtonPolytope_mul_subset _ _ hzN)
  obtain ⟨x, hxN, rfl⟩ := hnewt_inl hz₁
  obtain ⟨y, hyN, rfl⟩ := hnewt_inr hz₂
  have hxInt : x ∈ intPoints σ := by
    rw [mem_intPoints_iff] at hzInt ⊢; intro i; simpa [inlMap, inrMap] using hzInt (Sum.inl i)
  have hyInt : y ∈ intPoints τ := by
    rw [mem_intPoints_iff] at hzInt ⊢; intro j; simpa [inlMap, inrMap] using hzInt (Sum.inr j)
  have hx_exp : x ∈ f.exponentSupport := by
    rw [← hasSaturatedNewtonPolytope_iff.mp hf]; exact ⟨hxN, hxInt⟩
  have hy_exp : y ∈ g.exponentSupport := by
    rw [← hasSaturatedNewtonPolytope_iff.mp hg]; exact ⟨hyN, hyInt⟩
  obtain ⟨u, hu, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hx_exp
  obtain ⟨v, hv, rfl⟩ := MvPolynomial.mem_exponentSupport_iff.mp hy_exp
  let w : σ ⊕ τ →₀ ℕ := Finsupp.mapDomain Sum.inl u + Finsupp.mapDomain Sum.inr v
  refine MvPolynomial.mem_exponentSupport_iff.mpr ⟨w, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_rename_inl_mul_inr]
    obtain ⟨a, ha⟩ := hf_nat u; obtain ⟨b, hb⟩ := hg_nat v
    have ha0 : a ≠ 0 := fun h0 ↦
      (MvPolynomial.mem_support_iff.mp hu) (by rw [ha, h0, Nat.cast_zero])
    have hb0 : b ≠ 0 := fun h0 ↦
      (MvPolynomial.mem_support_iff.mp hv) (by rw [hb, h0, Nat.cast_zero])
    rw [ha, hb, ← Nat.cast_mul, Nat.cast_ne_zero]; exact Nat.mul_ne_zero ha0 hb0
  · ext (i | j)
    · simp only [w, inlMap, inrMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
        Sum.elim_inl, exponentCast_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      rw [Finsupp.mapDomain_of_notMem_range]
      · simp
      · rintro ⟨y, hy⟩; cases hy
    · simp only [w, inlMap, inrMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
        Sum.elim_inr, exponentCast_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      rw [Finsupp.mapDomain_of_notMem_range]
      · simp
      · rintro ⟨x, hx⟩; cases hx

/-- **L109 (`SuperSchur.tex`)**: every summand
`rename Sum.inl (diagramSchurPoly k R μ) * rename Sum.inr (skewSchurPoly ℓ R μ^t lam^t)` in
`\eqref{SchurExpansion}` has a saturated Newton polytope over any characteristic-zero
commutative semiring `R`. -/
theorem hasSaturatedNewtonPolytope_schur_mul_skewSchur (k ℓ : ℕ) (R : Type*) [CommSemiring R]
    [CharZero R] (μ lam : YoungDiagram) :
    HasSaturatedNewtonPolytope
      (MvPolynomial.rename Sum.inl (diagramSchurPoly k R μ) *
        MvPolynomial.rename Sum.inr (skewSchurPoly ℓ R μ.transpose lam.transpose)) :=
  hasSaturatedNewtonPolytope_rename_inl_mul_inr
    (hasSaturatedNewtonPolytope_diagramSchurPoly k R μ)
    (hasSaturatedNewtonPolytope_skewSchurPoly ℓ R μ.transpose lam.transpose)
    (fun d ↦ ⟨_, coeff_diagramSchurPoly d⟩)
    (fun d ↦ ⟨_, coeff_skewSchurPoly d⟩)

end SkewSchurSNP

end Papers.arxiv_2507_22528
