module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.PiLex
public import Papers.arxiv_2507_22386.IdealsAndAvoidance

/-!
# Lexicographic Reduction, Quotient Bases, and Annihilator Duality in `k[S_n]`

This module formalizes the lexicographic reduction lemmas, the free quotient bases of
`k[S_n] ⧸ I_k` and `k[S_n] ⧸ J_k`, and the orthogonal / annihilator duality `I_k = J_k^⊥` and
`J_k = I_k^⊥` from Section 2.6 of Darij Grinberg, *Rook sums in the symmetric group algebra*
(`arXiv:2507.22386`), covering parts (a), (b), (e), and (f) of `thm.row.main`.

## Main declarations

* **Lexicographic order on `S_n`**: `permLexLT`, `permLexLE`, `wellFounded_permLexLT`,
  `wellFounded_permLexGT`, `permLexLT_revPerm_mul_iff`,
  `lex_le_of_image_blocks_eq_of_strictAntiOn`, `le_lex_of_eq_outside`.
* **Quotient spanning, orthogonality vanishing, and bases**: `mkQ_idealI_span_eq_top`,
  `mkQ_idealJ_span_eq_top`, `eq_zero_of_sum_avInc_mem_ortho_idealI`,
  `eq_zero_of_sum_not_avInc_mem_ortho_idealJ`, `quotientIdealIBasis`, `quotientIdealJBasis`.
* **Annihilator and orthogonal duality (`thm.row.main` (a)–(b))**: `idealI_eq_ortho_idealJ`,
  `idealI_eq_lAnn_idealJ`, `idealI_eq_rAnn_idealJ`, `idealJ_eq_ortho_idealI`,
  `idealJ_eq_lAnn_idealI`, `idealJ_eq_rAnn_idealI`.

## Source correspondence

* `rooksn.tex`:
  - `lem.lex-less-1` (`lines 3921–3977`), `lem.row.A/I-span` (`lines 3979–4064`),
    `lem.lex-less-2` (`lines 4066–4130`), `lem.row.A/J-span` (`lines 4132–4195`).
  - `lem.row.I-c1` (`lines 4197–4268`), `lem.row.J-c1` (`lines 4270–4338`),
    `lem.row.I-basis` (`lines 4340–4382`), `lem.row.J-basis` (`lines 4384–4394`).
  - `lem.row.Ikperp` (`lines 4396–4447`), `lem.row.Jkperp` (`lines 4449–4462`).
  - `thm.row.main` parts (a), (b), (e), (f) (`lines 3093–3117`, `4645–4671`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators MonoidAlgebra

section LexicographicOrder

/-- Strict lexicographic order on `Equiv.Perm (Fin n)` comparing one-line values
`(w 0, ..., w (n - 1))`. -/
@[expose]
def permLexLT {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop :=
  toLex (⇑u : Fin n → Fin n) < toLex (⇑v : Fin n → Fin n)

/-- Weak lexicographic order on `Equiv.Perm (Fin n)`. -/
@[expose]
def permLexLE {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop :=
  toLex (⇑u : Fin n → Fin n) ≤ toLex (⇑v : Fin n → Fin n)

theorem permLexLT_iff {n : ℕ} {u v : Equiv.Perm (Fin n)} :
    permLexLT u v ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → u j = v j) ∧ u i < v i :=
  Iff.rfl

theorem permLexLE_iff {n : ℕ} {u v : Equiv.Perm (Fin n)} :
    permLexLE u v ↔ u = v ∨ permLexLT u v := by
  rw [permLexLE, permLexLT, le_iff_eq_or_lt]
  exact or_congr ⟨fun h ↦ DFunLike.coe_injective (ofLex_inj.mpr h), fun h ↦ by subst h; rfl⟩
    Iff.rfl

theorem permLexLT_irrefl {n : ℕ} (u : Equiv.Perm (Fin n)) : ¬ permLexLT u u :=
  lt_irrefl _

theorem permLexLT_trans {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (huv : permLexLT u v) (hvw : permLexLT v w) : permLexLT u w :=
  lt_trans huv hvw

theorem permLexLT_asymm {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (huv : permLexLT u v) : ¬ permLexLT v u :=
  lt_asymm huv

theorem permLexLT_of_le_of_ne {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (hle : permLexLE u v) (hne : u ≠ v) : permLexLT u v :=
  (permLexLE_iff.mp hle).resolve_left hne

theorem permLexLT.ne {n : ℕ} {u v : Equiv.Perm (Fin n)} (h : permLexLT u v) : u ≠ v :=
  fun heq ↦ permLexLT_irrefl v (heq ▸ h)

theorem permLexLT_trichotomy {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    permLexLT u v ∨ u = v ∨ permLexLT v u := by
  rcases lt_trichotomy (toLex (⇑u : Fin n → Fin n)) (toLex (⇑v : Fin n → Fin n)) with
    h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (DFunLike.coe_injective (ofLex_inj.mpr h)))
  · exact Or.inr (Or.inr h)

theorem wellFounded_permLexLT (n : ℕ) : WellFounded (permLexLT (n := n)) :=
  InvImage.wf (fun u : Equiv.Perm (Fin n) ↦ toLex (⇑u : Fin n → Fin n)) wellFounded_lt

theorem wellFounded_permLexGT (n : ℕ) :
    WellFounded (fun u v : Equiv.Perm (Fin n) ↦ permLexLT v u) :=
  InvImage.wf (fun u : Equiv.Perm (Fin n) ↦ toLex (⇑u : Fin n → Fin n)) wellFounded_gt

theorem permLexLT_revPerm_mul_iff {n : ℕ} {u v : Equiv.Perm (Fin n)} :
    permLexLT (revPerm n * u) (revPerm n * v) ↔ permLexLT v u := by
  simp only [permLexLT_iff, Equiv.Perm.coe_mul, Function.comp_apply, revPerm_apply]
  refine exists_congr fun i ↦ and_congr ?_ Fin.rev_lt_rev
  exact forall₂_congr fun j _ ↦
    ⟨fun h ↦ (Fin.rev_inj.mp h).symm, fun h ↦ congrArg Fin.rev h.symm⟩

private lemma exists_min_ne_of_ne {n : ℕ} {w v : Equiv.Perm (Fin n)} (hne : w ≠ v) :
    ∃ p : Fin n, (∀ r : Fin n, r < p → w r = v r) ∧ w p ≠ v p := by
  classical
  have hneS : (Finset.univ.filter fun i : Fin n ↦ w i ≠ v i).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    refine DFunLike.ext w v fun i ↦ ?_
    by_contra hwi
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ w j ≠ v j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  let p := (Finset.univ.filter fun i : Fin n ↦ w i ≠ v i).min' hneS
  have hp := Finset.mem_filter.mp (Finset.min'_mem _ hneS)
  refine ⟨p, fun r hr ↦ ?_, hp.2⟩
  by_contra hrne
  exact absurd (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne⟩))
    (not_le_of_gt hr)

/-- Lemma `lem.lex-less-1`: if `v` is strictly decreasing on each block of a set decomposition `A`
and `w` maps every block of `A` onto the same image set as `v`, then `w ≤ v` lexicographically. -/
theorem lex_le_of_image_blocks_eq_of_strictAntiOn {n m : ℕ} (A : SetDecomp n m)
    {v w : Equiv.Perm (Fin n)} (hv : ∀ i : Fin m, StrictAntiOn v (A.blocks i))
    (hw : ∀ i : Fin m, (A.blocks i).image w = (A.blocks i).image v) :
    permLexLE w v := by
  rw [permLexLE_iff]
  by_cases heq : w = v
  · exact Or.inl heq
  · right
    rw [permLexLT_iff]
    obtain ⟨p, hmin, hpne⟩ := exists_min_ne_of_ne heq
    refine ⟨p, hmin, ?_⟩
    let i := A.blockOf p
    have hpA : p ∈ A.blocks i := A.mem_blocks_blockOf p
    have hmem : w p ∈ (A.blocks i).image v := by
      rw [← hw i]
      exact Finset.mem_image_of_mem w hpA
    obtain ⟨r, hrA, hrw⟩ := Finset.mem_image.mp hmem
    have hnotlt : ¬ r < p := fun hlt ↦ by
      have heqr := hmin r hlt
      rw [hrw] at heqr
      exact hlt.ne (w.injective heqr)
    have hnepr : r ≠ p := fun heqr ↦ hpne (by rw [← hrw, heqr])
    have hltpr : p < r := lt_of_le_of_ne (not_lt.mp hnotlt) hnepr.symm
    rw [← hrw]
    exact hv i hpA hrA hltpr

/-- Lemma `lem.lex-less-2`: if `v` is strictly increasing on `U` and `w` agrees with `v` outside
`U`, then `v ≤ w` lexicographically. -/
theorem le_lex_of_eq_outside {n : ℕ} {v w : Equiv.Perm (Fin n)} {U : Finset (Fin n)}
    (hv : StrictMonoOn v U) (hw : ∀ i ∉ U, w i = v i) :
    permLexLE v w := by
  rw [permLexLE_iff]
  by_cases heq : v = w
  · exact Or.inl heq
  · right
    rw [permLexLT_iff]
    obtain ⟨p, hmin, hpne⟩ := exists_min_ne_of_ne heq
    refine ⟨p, hmin, ?_⟩
    have hpU : p ∈ U := by
      by_contra hpnot
      exact hpne (hw p hpnot).symm
    have hcompl : (Uᶜ).image w = (Uᶜ).image v := by
      ext y
      simp only [Finset.mem_image, Finset.mem_compl]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hw x hx).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hw x hx⟩
    have himg : U.image w = U.image v := by
      ext y
      have hmemw : y ∈ U.image w ↔ y ∉ (Uᶜ).image w := by
        simp only [Finset.mem_image, Finset.mem_compl, not_exists, not_and]
        refine ⟨fun ⟨x, hx, hxy⟩ z hz hzy ↦ hz (w.injective (hxy.trans hzy.symm) ▸ hx),
          fun hy ↦ ⟨w⁻¹ y, ?_, by simp⟩⟩
        by_contra hnot
        exact hy (w⁻¹ y) hnot (by simp)
      have hmemv : y ∈ U.image v ↔ y ∉ (Uᶜ).image v := by
        simp only [Finset.mem_image, Finset.mem_compl, not_exists, not_and]
        refine ⟨fun ⟨x, hx, hxy⟩ z hz hzy ↦ hz (v.injective (hxy.trans hzy.symm) ▸ hx),
          fun hy ↦ ⟨v⁻¹ y, ?_, by simp⟩⟩
        by_contra hnot
        exact hy (v⁻¹ y) hnot (by simp)
      rw [hmemw, hmemv, hcompl]
    have hmem : w p ∈ U.image v := by
      rw [← himg]
      exact Finset.mem_image_of_mem w hpU
    obtain ⟨r, hrU, hrw⟩ := Finset.mem_image.mp hmem
    have hnotlt : ¬ r < p := fun hlt ↦ by
      have heqr := hmin r hlt
      rw [hrw] at heqr
      exact hlt.ne (w.injective heqr.symm)
    have hnepr : r ≠ p := fun heqr ↦ hpne (by rw [← hrw, heqr])
    have hltpr : p < r := lt_of_le_of_ne (not_lt.mp hnotlt) hnepr.symm
    rw [← hrw]
    exact hv hpU hrU hltpr

end LexicographicOrder

section QuotientBasesAndDuality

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

/-- Lemma `lem.row.A/I-span`: `(mkQ (single w 1))_{w ∉ Av_n(k₀ + 1)}` spans `k[S_n] ⧸ I_{k₀}`. -/
theorem mkQ_idealI_span_eq_top (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Submodule.span k
      (Set.range fun w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) } ↦
        (idealI k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k))) = ⊤ := by
  classical
  let S := Submodule.span k
    (Set.range fun w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) } ↦
      (idealI k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)))
  have hperm : ∀ v : Equiv.Perm (Fin n),
      (idealI k n k₀).mkQ (MonoidAlgebra.single v (1 : k)) ∈ S := by
    intro v
    induction v using (wellFounded_permLexLT n).induction with
    | h v ih =>
      by_cases hv : v ∈ avInc n (k₀ + 1)
      · obtain ⟨x, hxI, hxv, hxgt⟩ := exists_rowNabla_lex_lead (k := k) hv
        have hx0 : (idealI k n k₀).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hxI
        have hdecomp : MonoidAlgebra.single v (1 : k) =
            x - ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ permLexLT w v),
              x.coeff w • MonoidAlgebra.single w (1 : k) := by
          ext u
          rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, mul_ite, mul_one, mul_zero]
          rcases permLexLT_trichotomy u v with huv | rfl | hvu
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv.ne.symm), Finset.sum_eq_single_of_mem u
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩)
              (fun w _ hwu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hwu),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_zero (fun w hw ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hw).2.ne),
              sub_zero, hxv]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvu.ne), Finset.sum_eq_zero (fun w hw ↦
              ite_eq_right_iff.mpr fun h ↦
                absurd h (permLexLT_trans (Finset.mem_filter.mp hw).2 hvu).ne),
              sub_zero, hxgt u hvu]
        rw [hdecomp, map_sub, hx0, zero_sub, map_sum]
        refine neg_mem (Submodule.sum_mem _ fun w hw ↦ ?_)
        rw [map_smul]
        exact S.smul_mem _ (ih w (Finset.mem_filter.mp hw).2)
      · exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
  rw [eq_top_iff]
  rintro q -
  obtain ⟨a, rfl⟩ := (idealI k n k₀).mkQ_surjective q
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | single w r =>
    rw [show MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : k) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul]
    exact S.smul_mem r (hperm w)

/-- Lemma `lem.row.A/J-span`: `(mkQ (single w 1))_{w ∈ Av_n(k₀ + 1)}` spans `k[S_n] ⧸ J_{k₀}`. -/
theorem mkQ_idealJ_span_eq_top (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Submodule.span k
      (Set.range fun w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) } ↦
        (idealJ k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k))) = ⊤ := by
  classical
  let S := Submodule.span k
    (Set.range fun w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) } ↦
      (idealJ k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)))
  have hperm : ∀ v : Equiv.Perm (Fin n),
      (idealJ k n k₀).mkQ (MonoidAlgebra.single v (1 : k)) ∈ S := by
    intro v
    induction v using (wellFounded_permLexGT n).induction with
    | h v ih =>
      by_cases hv : v ∈ avInc n (k₀ + 1)
      · exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
      · obtain ⟨x, hxJ, hxv, hxlt⟩ := exists_antisymmetrizer_lex_lead (k := k) hv
        have hx0 : (idealJ k n k₀).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hxJ
        have hdecomp : MonoidAlgebra.single v (1 : k) =
            x - ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ permLexLT v w),
              x.coeff w • MonoidAlgebra.single w (1 : k) := by
          ext u
          rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, mul_ite, mul_one, mul_zero]
          rcases permLexLT_trichotomy u v with huv | rfl | hvu
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv.ne.symm), Finset.sum_eq_zero (fun w hw ↦
              ite_eq_right_iff.mpr fun h ↦
                absurd h (permLexLT_trans huv (Finset.mem_filter.mp hw).2).ne.symm),
              sub_zero, hxlt u huv]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_zero (fun w hw ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hw).2.ne.symm),
              sub_zero, hxv]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvu.ne), Finset.sum_eq_single_of_mem u
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩)
              (fun w _ hwu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hwu),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self]
        rw [hdecomp, map_sub, hx0, zero_sub, map_sum]
        refine neg_mem (Submodule.sum_mem _ fun w hw ↦ ?_)
        rw [map_smul]
        exact S.smul_mem _ (ih w (Finset.mem_filter.mp hw).2)
  rw [eq_top_iff]
  rintro q -
  obtain ⟨a, rfl⟩ := (idealJ k n k₀).mkQ_surjective q
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | single w r =>
    rw [show MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : k) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul]
    exact S.smul_mem r (hperm w)

/-- Lemma `lem.row.I-c1`: any linear combination of permutations in `Av_n(k₀ + 1)` orthogonal to
`I_{k₀}` has all coefficients zero. -/
theorem eq_zero_of_sum_avInc_mem_ortho_idealI {k : Type*} [CommRing k] {n k₀ : ℕ}
    (α : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) } → k)
    (hmem : (∑ w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) },
      α w • MonoidAlgebra.single w.1 (1 : k)) ∈
        ortho k (idealI k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n))))) :
    ∀ w, α w = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨w₀, hw₀⟩ := hne
  have hneSet : Set.Nonempty
      { v : Equiv.Perm (Fin n) | ∃ h : v ∈ avInc n (k₀ + 1), α ⟨v, h⟩ ≠ 0 } :=
    ⟨w₀.1, w₀.2, hw₀⟩
  obtain ⟨v, ⟨hv, hαv⟩, hvmin⟩ := (wellFounded_permLexLT n).has_min _ hneSet
  obtain ⟨x, hxI, hxv, hxgt⟩ := exists_rowNabla_lex_lead (k := k) hv
  have hdot : dotForm k n
      (∑ w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) },
        α w • MonoidAlgebra.single w.1 (1 : k)) x = 0 :=
    (mem_ortho.mp hmem) x hxI
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    dotForm_single_left, one_mul] at hdot
  have hsum :
      (∑ w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) }, α w * x.coeff w.1) =
        α ⟨v, hv⟩ * x.coeff v := by
    refine Finset.sum_eq_single (⟨v, hv⟩ : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) })
      (fun w _ hwne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hne' : w.1 ≠ v := fun h ↦ hwne (Subtype.ext h)
    rcases permLexLT_trichotomy w.1 v with hwv | hweq | hvw
    · have hzero : α w = 0 := by
        by_contra hnz
        exact hvmin w.1 ⟨w.2, hnz⟩ hwv
      simp [hzero]
    · exact absurd hweq hne'
    · simp [hxgt w.1 hvw]
  rw [hsum, hxv, mul_one] at hdot
  exact hαv hdot

/-- Lemma `lem.row.J-c1`: any linear combination of permutations outside `Av_n(k₀ + 1)` orthogonal
to `J_{k₀}` has all coefficients zero. -/
theorem eq_zero_of_sum_not_avInc_mem_ortho_idealJ {k : Type*} [CommRing k] {n k₀ : ℕ}
    (α : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) } → k)
    (hmem : (∑ w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) },
      α w • MonoidAlgebra.single w.1 (1 : k)) ∈
        ortho k (idealJ k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n))))) :
    ∀ w, α w = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨w₀, hw₀⟩ := hne
  have hneSet : Set.Nonempty
      { v : Equiv.Perm (Fin n) | ∃ h : v ∉ avInc n (k₀ + 1), α ⟨v, h⟩ ≠ 0 } :=
    ⟨w₀.1, w₀.2, hw₀⟩
  obtain ⟨v, ⟨hv, hαv⟩, hvmax⟩ := (wellFounded_permLexGT n).has_min _ hneSet
  obtain ⟨x, hxJ, hxv, hxlt⟩ := exists_antisymmetrizer_lex_lead (k := k) hv
  have hdot : dotForm k n
      (∑ w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) },
        α w • MonoidAlgebra.single w.1 (1 : k)) x = 0 :=
    (mem_ortho.mp hmem) x hxJ
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    dotForm_single_left, one_mul] at hdot
  have hsum :
      (∑ w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) }, α w * x.coeff w.1) =
        α ⟨v, hv⟩ * x.coeff v := by
    refine Finset.sum_eq_single (⟨v, hv⟩ : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) })
      (fun w _ hwne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hne' : w.1 ≠ v := fun h ↦ hwne (Subtype.ext h)
    rcases permLexLT_trichotomy w.1 v with hwv | hweq | hvw
    · simp [hxlt w.1 hwv]
    · exact absurd hweq hne'
    · have hzero : α w = 0 := by
        by_contra hnz
        exact hvmax w.1 ⟨w.2, hnz⟩ hvw
      simp [hzero]
  rw [hsum, hxv, mul_one] at hdot
  exact hαv hdot

private lemma idealI_le_ortho_idealJ (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealI k n k₀ ≤ ortho k (idealJ k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  have hLR := ortho_eq_lAnn_and_rAnn (idealJ k n k₀)
    (fun w _ hb ↦ mul_mem_idealJ_left w hb) (image_antipode_idealJ k n k₀)
  rw [hLR.1]
  intro a ha
  rw [mem_lAnn]
  intro b hb
  rw [← Submodule.mem_bot (R := k), ← idealI_mul_idealJ k n k₀]
  exact Submodule.mul_mem_mul ha hb

private lemma idealJ_le_ortho_idealI (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealJ k n k₀ ≤ ortho k (idealI k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  have hLR := ortho_eq_lAnn_and_rAnn (idealI k n k₀)
    (fun w _ hb ↦ mul_mem_idealI_left w hb) (image_antipode_idealI k n k₀)
  rw [hLR.1]
  intro a ha
  rw [mem_lAnn]
  intro b hb
  rw [← Submodule.mem_bot (R := k), ← idealJ_mul_idealI k n k₀]
  exact Submodule.mul_mem_mul ha hb

/-- Lemma `lem.row.I-basis` and `thm.row.main` part (e): `k[S_n] ⧸ I_{k₀}` is free with basis
`(\overline{w})_{w ∉ Av_n(k₀ + 1)}`. -/
noncomputable def quotientIdealIBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealI k n k₀) :=
  Module.Basis.mk
    (v := fun w ↦ (idealI k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)))
    (by
      rw [linearIndependent_iff']
      intro s g hg i hi
      let g' : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) } → k :=
        fun w ↦ if w ∈ s then g w else 0
      have hgsum :
          (∑ w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) },
            g' w • MonoidAlgebra.single w.1 (1 : k)) ∈ idealI k n k₀ := by
        rw [← Submodule.ker_mkQ (idealI k n k₀), LinearMap.mem_ker, map_sum]
        have heq :
            (∑ w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) },
              (idealI k n k₀).mkQ (g' w • MonoidAlgebra.single w.1 (1 : k))) =
            ∑ w ∈ s, g w • (idealI k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)) := by
          rw [← Finset.sum_subset (Finset.subset_univ s) (fun w _ hw ↦ by simp [g', hw])]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hgw : g' w = g w := ite_eq_left_iff.mpr fun hn ↦ absurd hw hn
          rw [hgw, LinearMap.map_smul]
        rw [heq, hg]
      have h0 := eq_zero_of_sum_not_avInc_mem_ortho_idealJ g'
        (idealI_le_ortho_idealJ k n k₀ hgsum) i
      simpa [g', hi] using h0)
    (le_of_eq (mkQ_idealI_span_eq_top k n k₀).symm)

@[simp]
theorem quotientIdealIBasis_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) }) :
    quotientIdealIBasis k n k₀ w = (idealI k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)) := by
  simp [quotientIdealIBasis]

/-- Lemma `lem.row.J-basis` and `thm.row.main` part (f): `k[S_n] ⧸ J_{k₀}` is free with basis
`(\overline{w})_{w ∈ Av_n(k₀ + 1)}`. -/
noncomputable def quotientIdealJBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealJ k n k₀) :=
  Module.Basis.mk
    (v := fun w ↦ (idealJ k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)))
    (by
      rw [linearIndependent_iff']
      intro s g hg i hi
      let g' : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) } → k :=
        fun w ↦ if w ∈ s then g w else 0
      have hgsum :
          (∑ w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) },
            g' w • MonoidAlgebra.single w.1 (1 : k)) ∈ idealJ k n k₀ := by
        rw [← Submodule.ker_mkQ (idealJ k n k₀), LinearMap.mem_ker, map_sum]
        have heq :
            (∑ w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) },
              (idealJ k n k₀).mkQ (g' w • MonoidAlgebra.single w.1 (1 : k))) =
            ∑ w ∈ s, g w • (idealJ k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)) := by
          rw [← Finset.sum_subset (Finset.subset_univ s) (fun w _ hw ↦ by simp [g', hw])]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hgw : g' w = g w := ite_eq_left_iff.mpr fun hn ↦ absurd hw hn
          rw [hgw, LinearMap.map_smul]
        rw [heq, hg]
      have h0 := eq_zero_of_sum_avInc_mem_ortho_idealI g'
        (idealJ_le_ortho_idealI k n k₀ hgsum) i
      simpa [g', hi] using h0)
    (le_of_eq (mkQ_idealJ_span_eq_top k n k₀).symm)

@[simp]
theorem quotientIdealJBasis_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) }) :
    quotientIdealJBasis k n k₀ w = (idealJ k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)) := by
  simp [quotientIdealJBasis]

/-- Lemma `lem.row.Ikperp` / `thm.row.main` part (a): `I_{k₀} = J_{k₀}^⊥`. -/
theorem idealI_eq_ortho_idealJ (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealI k n k₀ = ortho k (idealJ k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  refine le_antisymm (idealI_le_ortho_idealJ k n k₀) fun a ha ↦ ?_
  let b := quotientIdealIBasis k n k₀
  let α : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) } → k :=
    fun w ↦ b.repr ((idealI k n k₀).mkQ a) w
  let lift : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    ∑ w : { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) },
      α w • MonoidAlgebra.single w.1 (1 : k)
  have hdiff : a - lift ∈ idealI k n k₀ := by
    rw [← Submodule.ker_mkQ (idealI k n k₀), LinearMap.mem_ker, map_sub, sub_eq_zero,
      map_sum]
    have hsum : (∑ w, (idealI k n k₀).mkQ (α w • MonoidAlgebra.single w.1 (1 : k))) =
        ∑ w, α w • b w := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, quotientIdealIBasis_apply]
    rw [hsum]
    exact (b.sum_repr ((idealI k n k₀).mkQ a)).symm
  have hdiffOrtho :
      a - lift ∈ ortho k (idealJ k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) :=
    idealI_le_ortho_idealJ k n k₀ hdiff
  have hliftOrtho :
      lift ∈ ortho k (idealJ k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
    have := (ortho k (idealJ k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n))))).sub_mem ha
      hdiffOrtho
    simpa [sub_sub_cancel] using this
  have hα0 := eq_zero_of_sum_not_avInc_mem_ortho_idealJ α hliftOrtho
  have hlift0 : lift = 0 := Finset.sum_eq_zero fun w _ ↦ by simp [hα0 w]
  simpa [hlift0] using hdiff

/-- Lemma `lem.row.Ikperp` / `thm.row.main` part (a): `I_{k₀} = LAnn(J_{k₀})`. -/
theorem idealI_eq_lAnn_idealJ (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealI k n k₀ = lAnn k (idealJ k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  have hLR := ortho_eq_lAnn_and_rAnn (idealJ k n k₀)
    (fun w _ hb ↦ mul_mem_idealJ_left w hb) (image_antipode_idealJ k n k₀)
  rw [idealI_eq_ortho_idealJ, hLR.1]

/-- Lemma `lem.row.Ikperp` / `thm.row.main` part (a): `I_{k₀} = RAnn(J_{k₀})`. -/
theorem idealI_eq_rAnn_idealJ (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealI k n k₀ = rAnn k (idealJ k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  have hLR := ortho_eq_lAnn_and_rAnn (idealJ k n k₀)
    (fun w _ hb ↦ mul_mem_idealJ_left w hb) (image_antipode_idealJ k n k₀)
  rw [idealI_eq_lAnn_idealJ, hLR.2]

/-- Lemma `lem.row.Jkperp` / `thm.row.main` part (b): `J_{k₀} = I_{k₀}^⊥`. -/
theorem idealJ_eq_ortho_idealI (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealJ k n k₀ = ortho k (idealI k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  refine le_antisymm (idealJ_le_ortho_idealI k n k₀) fun a ha ↦ ?_
  let b := quotientIdealJBasis k n k₀
  let α : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) } → k :=
    fun w ↦ b.repr ((idealJ k n k₀).mkQ a) w
  let lift : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    ∑ w : { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) },
      α w • MonoidAlgebra.single w.1 (1 : k)
  have hdiff : a - lift ∈ idealJ k n k₀ := by
    rw [← Submodule.ker_mkQ (idealJ k n k₀), LinearMap.mem_ker, map_sub, sub_eq_zero,
      map_sum]
    have hsum : (∑ w, (idealJ k n k₀).mkQ (α w • MonoidAlgebra.single w.1 (1 : k))) =
        ∑ w, α w • b w := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, quotientIdealJBasis_apply]
    rw [hsum]
    exact (b.sum_repr ((idealJ k n k₀).mkQ a)).symm
  have hdiffOrtho :
      a - lift ∈ ortho k (idealI k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) :=
    idealJ_le_ortho_idealI k n k₀ hdiff
  have hliftOrtho :
      lift ∈ ortho k (idealI k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
    have := (ortho k (idealI k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n))))).sub_mem ha
      hdiffOrtho
    simpa [sub_sub_cancel] using this
  have hα0 := eq_zero_of_sum_avInc_mem_ortho_idealI α hliftOrtho
  have hlift0 : lift = 0 := Finset.sum_eq_zero fun w _ ↦ by simp [hα0 w]
  simpa [hlift0] using hdiff

/-- Lemma `lem.row.Jkperp` / `thm.row.main` part (b): `J_{k₀} = LAnn(I_{k₀})`. -/
theorem idealJ_eq_lAnn_idealI (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealJ k n k₀ = lAnn k (idealI k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  have hLR := ortho_eq_lAnn_and_rAnn (idealI k n k₀)
    (fun w _ hb ↦ mul_mem_idealI_left w hb) (image_antipode_idealI k n k₀)
  rw [idealJ_eq_ortho_idealI, hLR.1]

/-- Lemma `lem.row.Jkperp` / `thm.row.main` part (b): `J_{k₀} = RAnn(I_{k₀})`. -/
theorem idealJ_eq_rAnn_idealI (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealJ k n k₀ = rAnn k (idealI k n k₀ : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  have hLR := ortho_eq_lAnn_and_rAnn (idealI k n k₀)
    (fun w _ hb ↦ mul_mem_idealI_left w hb) (image_antipode_idealI k n k₀)
  rw [idealJ_eq_lAnn_idealI, hLR.2]

end QuotientBasesAndDuality

end Papers.arxiv_2507_22386
