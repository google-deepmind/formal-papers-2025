module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2507_22386.MurphyBases
public import Papers.arxiv_2507_22386.SpechtIdeals
import Papers.arxiv_2507_22386.SchenstedAvoidance
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty

/-!
# The Mixed Quotient `k[S_n] ⧸ (I_k + T_sign(J_l))`

This module formalizes Section 2.9.3 (`thm.A/I+J`) of Darij Grinberg, *Rook sums in the symmetric
group algebra* (`arXiv:2507.22386`), proving over any commutative ring `k` that the quotient
`k[S_n] ⧸ (I_k + T_sign(J_l))` is a free `k`-module with basis
`(\overline{w})_{w ∈ Av'_n(l + 1) \ Av_n(k + 1)}`.

## Main declarations

* `Papers.arxiv_2507_22386.mkQ_mixedIdeal_span_eq_top`: lexicographic spanning of
  `k[S_n] ⧸ (I_{k₀} + T_sign(J_l))` by `Av'_n(l + 1) \ Av_n(k₀ + 1)`.
* `Papers.arxiv_2507_22386.card_avDec_sdiff_avInc`,
  `Papers.arxiv_2507_22386.card_avDec_sdiff_avInc_eq_card_stdBitableau`: enumeration of
  `Av'_n(l + 1) \ Av_n(k₀ + 1)` via `thm.num-avoid2` and `cor.num-avoid`, matching the complement
  of `I_{k₀} + T_sign(J_l)` in the standard row Murphy basis.
* `Papers.arxiv_2507_22386.quotientMixedIdealBasis`,
  `Papers.arxiv_2507_22386.quotientMixedIdealBasis_apply`,
  `Papers.arxiv_2507_22386.quotientMixedIdeal_free`,
  `Papers.arxiv_2507_22386.finrank_quotientMixedIdeal`: Theorem `thm.A/I+J`.

## Source correspondence

* `rooksn.tex`:
  - Section 2.9.3 (`lines 6275–6499`): `thm.A/I+J` (over an arbitrary commutative ring
    `k`, via `OrzechProperty` and the row Murphy cellular basis).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators MonoidAlgebra

section MixedQuotient

private lemma exists_rowNabla_lex_lead {k : Type*} [CommRing k] {n k₀ : ℕ}
    {v : Equiv.Perm (Fin n)} (hv : v ∈ avInc n (k₀ + 1)) :
    ∃ x ∈ idealI k n k₀,
      x.coeff v = 1 ∧ ∀ w : Equiv.Perm (Fin n), permLexLT v w → x.coeff w = 0 := by
  obtain ⟨A, hA⟩ := exists_setDecomp_strictAntiOn_of_mem_avInc hv
  let B : SetDecomp n k₀ := v • A
  refine ⟨rowNabla k B A, rowNabla_mem_idealI_self A B, ?_, ?_⟩
  · rw [coeff_rowNabla]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · intro w hvw
    rw [coeff_rowNabla]
    split_ifs with hsmul
    · have hle : permLexLE w v :=
        lex_le_of_image_blocks_eq_of_strictAntiOn A hA fun i ↦ by
          have := congrArg (fun S : SetDecomp n k₀ ↦ S.blocks i) hsmul
          simpa [B, SetDecomp.blocks_smul] using this
      exact absurd hvw (not_lt_of_ge hle)
    · rfl

private lemma coeff_single_mul_antisymmetrizerOn {k : Type*} [CommRing k] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (w : Equiv.Perm (Fin n)) :
    (MonoidAlgebra.single v (1 : k) * TauCeti.antisymmetrizerOn k U).coeff w =
      if ∀ i ∉ U, w i = v i then ((Equiv.Perm.sign (v⁻¹ * w) : ℤ) : k) else 0 := by
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, TauCeti.antisymmetrizerOn_coeff]
  have hiff : (∀ i ∉ U, (v⁻¹ * w) i = i) ↔ (∀ i ∉ U, w i = v i) :=
    forall₂_congr fun i _ ↦ by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  simp only [hiff]

private lemma exists_antisymmetrizer_lex_lead {k : Type*} [CommRing k] {n k₀ : ℕ}
    {v : Equiv.Perm (Fin n)} (hv : v ∉ avInc n (k₀ + 1)) :
    ∃ x ∈ idealJ k n k₀,
      x.coeff v = 1 ∧ ∀ w : Equiv.Perm (Fin n), permLexLT w v → x.coeff w = 0 := by
  rw [mem_avInc, not_not] at hv
  obtain ⟨U, hUcard, hUmono⟩ := hv
  let x := MonoidAlgebra.single v (1 : k) * TauCeti.antisymmetrizerOn k U
  refine ⟨x, mul_mem_idealJ_left _ (antisymmetrizerOn_mem_idealJ hUcard), ?_, ?_⟩
  · dsimp [x]
    rw [coeff_single_mul_antisymmetrizerOn]
    simp
  · intro w hwv
    dsimp [x]
    rw [coeff_single_mul_antisymmetrizerOn]
    split_ifs with hfix
    · exact absurd hwv (not_lt_of_ge (le_lex_of_eq_outside hUmono hfix))
    · rfl

private lemma single_eq_sub_sum_permLexLT {k : Type*} [CommRing k] {n : ℕ}
    (v : Equiv.Perm (Fin n)) [DecidablePred fun w : Equiv.Perm (Fin n) ↦ permLexLT w v]
    (z : MonoidAlgebra k (Equiv.Perm (Fin n)))
    (hzv : z.coeff v = 1) (hzgt : ∀ u : Equiv.Perm (Fin n), permLexLT v u → z.coeff u = 0) :
    MonoidAlgebra.single v (1 : k) =
      z - ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ permLexLT w v),
        z.coeff w • MonoidAlgebra.single w (1 : k) := by
  classical
  ext u
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rcases permLexLT_trichotomy u v with huv | rfl | hvu
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv.ne.symm), Finset.sum_eq_single_of_mem u
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩)
      (fun w _ hwu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hwu),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_self]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_zero (fun w hw ↦
      ite_eq_right_iff.mpr fun h ↦
        absurd h (permLexLT.ne (Finset.mem_filter.mp hw).2)),
      sub_zero, hzv]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvu.ne), Finset.sum_eq_zero (fun w hw ↦
      ite_eq_right_iff.mpr fun h ↦
        absurd h (permLexLT.ne (permLexLT_trans (Finset.mem_filter.mp hw).2 hvu))),
      sub_zero, hzgt u hvu]

/-- Spanning step (a) of `thm.A/I+J`: the classes `(\overline{w})` for
`w ∈ Av'_n(l + 1) \ Av_n(k₀ + 1)` span `k[S_n] ⧸ (I_{k₀} + T_sign(J_l))`. -/
theorem mkQ_mixedIdeal_span_eq_top (k : Type*) [CommRing k] (n k₀ l : ℕ) :
    Submodule.span k
      (Set.range fun w : { w : Equiv.Perm (Fin n) // w ∈ avDec n (l + 1) \ avInc n (k₀ + 1) } ↦
        (idealI k n k₀ ⊔ Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
          (idealJ k n l)).mkQ (MonoidAlgebra.single w.1 (1 : k))) = ⊤ := by
  classical
  let M := idealI k n k₀ ⊔ Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n l)
  let S := Submodule.span k
    (Set.range fun w : { w : Equiv.Perm (Fin n) // w ∈ avDec n (l + 1) \ avInc n (k₀ + 1) } ↦
      M.mkQ (MonoidAlgebra.single w.1 (1 : k)))
  have hperm : ∀ v : Equiv.Perm (Fin n), M.mkQ (MonoidAlgebra.single v (1 : k)) ∈ S := by
    intro v
    induction v using (wellFounded_permLexLT n).induction with
    | h v ih =>
      by_cases hvDec : v ∈ avDec n (l + 1)
      · by_cases hvInc : v ∈ avInc n (k₀ + 1)
        · obtain ⟨x, hxI, hxv, hxgt⟩ := exists_rowNabla_lex_lead (k := k) hvInc
          have hxM : x ∈ M := Submodule.mem_sup_left hxI
          have hx0 : M.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hxM
          rw [single_eq_sub_sum_permLexLT v x hxv hxgt, map_sub, hx0, zero_sub, map_sum]
          refine neg_mem (Submodule.sum_mem _ fun w hw ↦ ?_)
          rw [map_smul]
          exact S.smul_mem _ (ih w (Finset.mem_filter.mp hw).2)
        · exact Submodule.subset_span ⟨⟨v, Finset.mem_sdiff.mpr ⟨hvDec, hvInc⟩⟩, rfl⟩
      · let v' : Equiv.Perm (Fin n) := revPerm n * v
        have hv' : v' ∉ avInc n (l + 1) := fun h ↦ hvDec (mem_avDec_iff_revPerm_mul_mem_avInc.mpr h)
        obtain ⟨x, hxJ, hxv', hxlt⟩ := exists_antisymmetrizer_lex_lead (k := k) hv'
        let s : k := ((Equiv.Perm.sign v : ℤ) : k)
        let y : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
          s • TauCeti.signTwist k (Fin n) (MonoidAlgebra.single (revPerm n) (1 : k) * x)
        have hyM : y ∈ M := by
          refine Submodule.mem_sup_right (Submodule.smul_mem _ s ?_)
          exact Submodule.mem_map_of_mem (mul_mem_idealJ_left _ hxJ)
        have hy0 : M.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hyM
        have hycoeff : ∀ u : Equiv.Perm (Fin n),
            y.coeff u = s * ((Equiv.Perm.sign u : ℤ) : k) * x.coeff (revPerm n * u) := by
          intro u
          simp only [y, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, TauCeti.coeff_signTwist,
            MonoidAlgebra.coeff_single_mul_apply, revPerm_inv, one_mul]
          ring
        have hyv : y.coeff v = 1 := by
          rw [hycoeff v, show revPerm n * v = v' from rfl, hxv', mul_one]
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
        have hygt : ∀ u : Equiv.Perm (Fin n), permLexLT v u → y.coeff u = 0 := by
          intro u hvu
          rw [hycoeff u]
          have hlt' : permLexLT (revPerm n * u) v' := by
            dsimp only [v']
            exact permLexLT_revPerm_mul_iff.mpr hvu
          rw [hxlt (revPerm n * u) hlt', mul_zero]
        rw [single_eq_sub_sum_permLexLT v y hyv hygt, map_sub, hy0, zero_sub, map_sum]
        refine neg_mem (Submodule.sum_mem _ fun w hw ↦ ?_)
        rw [map_smul]
        exact S.smul_mem _ (ih w (Finset.mem_filter.mp hw).2)
  rw [eq_top_iff]
  rintro q -
  obtain ⟨a, rfl⟩ := M.mkQ_surjective q
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | single w r =>
    rw [show MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : k) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul]
    exact S.smul_mem r (hperm w)

/-- Combinatorial rank identity in step (b) of `thm.A/I+J`:
`|Av'_n(l + 1) \ Av_n(k₀ + 1)| = ∑_{λ ⊢ n, ℓ(λ) > k₀, λ₁ ≤ l} (f^λ)^2`. -/
theorem card_avDec_sdiff_avInc (n k₀ l : ℕ) :
    (avDec n (l + 1) \ avInc n (k₀ + 1)).card =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦
          k₀ < (YoungDiagram.ofPartition μ).colLen 0 ∧
            (YoungDiagram.ofPartition μ).rowLen 0 ≤ l),
        TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  classical
  let S_all := Finset.univ.filter fun μ : n.Partition ↦
    (YoungDiagram.ofPartition μ).rowLen 0 ≤ l
  let S_le := Finset.univ.filter fun μ : n.Partition ↦
    (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ l
  let S_gt := Finset.univ.filter fun μ : n.Partition ↦
    k₀ < (YoungDiagram.ofPartition μ).colLen 0 ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ l
  have hdisj : Disjoint S_le S_gt := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
  have hunion : S_le ∪ S_gt = S_all := by
    ext μ
    simp only [S_le, S_gt, S_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hpart :
      (∑ μ ∈ S_le, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2) +
        (∑ μ ∈ S_gt, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2) =
      ∑ μ ∈ S_all, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsdiff :
      (avDec n (l + 1) \ avInc n (k₀ + 1)).card +
        (avInc n (k₀ + 1) ∩ avDec n (l + 1)).card =
      (avDec n (l + 1)).card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter (avDec n (l + 1)) (avInc n (k₀ + 1))
  rw [card_avInc_inter_avDec n k₀ l, ← card_avInc_eq_card_avDec n (l + 1),
    card_avInc_eq_sum_sq_rowLen_le n l] at hsdiff
  change (avDec n (l + 1) \ avInc n (k₀ + 1)).card +
      (∑ μ ∈ S_le, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2) =
    ∑ μ ∈ S_all, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 at hsdiff
  change (avDec n (l + 1) \ avInc n (k₀ + 1)).card =
    ∑ μ ∈ S_gt, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2
  omega

/-- Equicardinality between `Av'_n(l + 1) \ Av_n(k₀ + 1)` and standard `n`-bitableaux outside
`ℓ(μ) ≤ k₀ ∨ μ₁ > l`. -/
theorem card_avDec_sdiff_avInc_eq_card_stdBitableau (n k₀ l : ℕ) :
    Fintype.card { w : Equiv.Perm (Fin n) // w ∈ avDec n (l + 1) \ avInc n (k₀ + 1) } =
      Fintype.card { p : StdBitableau n //
        ¬ ((YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∨
          l < (YoungDiagram.ofPartition p.1).rowLen 0) } := by
  classical
  have h1 : Fintype.card { w : Equiv.Perm (Fin n) // w ∈ avDec n (l + 1) \ avInc n (k₀ + 1) } =
      (avDec n (l + 1) \ avInc n (k₀ + 1)).card := by
    rw [Fintype.card_coe]
  have h2 : Fintype.card { p : StdBitableau n //
        ¬ ((YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∨
          l < (YoungDiagram.ofPartition p.1).rowLen 0) } =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦
          k₀ < (YoungDiagram.ofPartition μ).colLen 0 ∧
            (YoungDiagram.ofPartition μ).rowLen 0 ≤ l),
        TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
    let P : n.Partition → Prop := fun μ ↦
      k₀ < (YoungDiagram.ofPartition μ).colLen 0 ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ l
    let e : { p : StdBitableau n //
        ¬ ((YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∨
          l < (YoungDiagram.ofPartition p.1).rowLen 0) } ≃
        Σ μ : { μ : n.Partition // P μ },
          TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ.1) ×
            TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ.1) :=
      { toFun := fun p ↦ ⟨⟨p.1.1, by have hp := p.2; dsimp only [P]; omega⟩, p.1.2⟩
        invFun := fun q ↦ ⟨⟨q.1.1, q.2⟩, by
          have hq := q.1.2
          dsimp only [P] at hq
          change ¬ ((YoungDiagram.ofPartition q.1.1).colLen 0 ≤ k₀ ∨
            l < (YoungDiagram.ofPartition q.1.1).rowLen 0)
          omega⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [Fintype.card_prod, ← TauCeti.standardCount_def, ← sq]
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun μ : n.Partition ↦
      k₀ < (YoungDiagram.ofPartition μ).colLen 0 ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ l)]
    refine Fintype.sum_equiv
      { toFun := fun μ ↦ ⟨μ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ.2⟩⟩
        invFun := fun μ ↦ ⟨μ.1, (Finset.mem_filter.mp μ.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
  rw [h1, h2, card_avDec_sdiff_avInc]

/-- **Theorem `thm.A/I+J`** (`rooksn.tex` lines 6275–6499): over any commutative ring `k`, the
mixed quotient `k[S_n] ⧸ (I_{k₀} + T_sign(J_l))` is a free `k`-module with basis
`(\overline{w})_{w ∈ Av'_n(l + 1) \ Av_n(k₀ + 1)}`. -/
noncomputable def quotientMixedIdealBasis (k : Type*) [CommRing k] (n k₀ l : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∈ avDec n (l + 1) \ avInc n (k₀ + 1) } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸
        (idealI k n k₀ ⊔
          Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n l))) := by
  classical
  let M := idealI k n k₀ ⊔ Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n l)
  let Q := MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ M
  let P : StdBitableau n → Prop := fun p ↦
    (YoungDiagram.ofPartition p.1).colLen 0 ≤ k₀ ∨
      l < (YoungDiagram.ofPartition p.1).rowLen 0
  let bM : Module.Basis { p : StdBitableau n // ¬ P p } k Q :=
    murphyRowQuotientBasis k P M (idealI_sup_map_signTwist_idealJ k n k₀ l)
  have : Module.Finite k Q := Module.Finite.of_basis bM
  let e : { w : Equiv.Perm (Fin n) // w ∈ avDec n (l + 1) \ avInc n (k₀ + 1) } ≃
      { p : StdBitableau n // ¬ P p } :=
    Fintype.equivOfCardEq (by
      convert card_avDec_sdiff_avInc_eq_card_stdBitableau n k₀ l)
  let φ : Q →ₗ[k] Q := bM.constr k fun p ↦ M.mkQ (MonoidAlgebra.single (e.symm p).1 (1 : k))
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← mkQ_mixedIdeal_span_eq_top k n k₀ l,
      Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    refine ⟨bM (e w), ?_⟩
    dsimp only [φ]
    rw [Module.Basis.constr_basis, Equiv.symm_apply_apply]
  have hbij : Function.Bijective φ :=
    OrzechProperty.bijective_of_surjective_endomorphism φ hsurj
  exact (bM.map (LinearEquiv.ofBijective φ hbij)).reindex e.symm

@[simp]
theorem quotientMixedIdealBasis_apply (k : Type*) [CommRing k] (n k₀ l : ℕ)
    (w : { w : Equiv.Perm (Fin n) // w ∈ avDec n (l + 1) \ avInc n (k₀ + 1) }) :
    quotientMixedIdealBasis k n k₀ l w =
      (idealI k n k₀ ⊔
        Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n l)).mkQ
          (MonoidAlgebra.single w.1 (1 : k)) := by
  dsimp only [quotientMixedIdealBasis]
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply,
    LinearEquiv.ofBijective_apply, Module.Basis.constr_basis, Equiv.symm_apply_apply]

theorem quotientMixedIdeal_free (k : Type*) [CommRing k] (n k₀ l : ℕ) :
    Module.Free k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸
        (idealI k n k₀ ⊔
          Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n l))) :=
  Module.Free.of_basis (quotientMixedIdealBasis k n k₀ l)

theorem finrank_quotientMixedIdeal (k : Type*) [CommRing k] [StrongRankCondition k]
    (n k₀ l : ℕ) :
    Module.finrank k
        (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸
          (idealI k n k₀ ⊔
            Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n l))) =
      (avDec n (l + 1) \ avInc n (k₀ + 1)).card := by
  rw [Module.finrank_eq_card_basis (quotientMixedIdealBasis k n k₀ l), Fintype.card_coe]

end MixedQuotient

end Papers.arxiv_2507_22386
