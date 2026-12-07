module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Fanjie Xu, Na Li, "On an
   extension of Shlyk's theorem", arXiv:2506.02885, https://arxiv.org/abs/2506.02885v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2506_02885.Defs

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Counterexamples and Separation Witnesses for Maximal-Subgroup Intersections

This module formalizes the explicit finite-group examples and separation witnesses discussed in the
introduction of Jiangtao Shi, Fanjie Xu, and Na Li, *"On an extension of Shlyk's theorem"*
(`arXiv:2506.02885`), in Lean with standard axioms:

1. **Solvable counterexample $G = D_{12}$ (`DihedralGroup 6`)**: `DihedralGroup 6` is a solvable
   group of order $12$ whose non-nilpotent maximal-subgroup intersection equals
   $\langle r_2 \rangle$ of order $3$, strictly larger than its trivial Frattini subgroup $\Phi(G)$.
2. **Non-solvable counterexample $G = A_5 \times Z_7$
   (`alternatingGroup (Fin 5) × Multiplicative (ZMod 7)`)**: a non-solvable finite group whose
   non-normal maximal-subgroup intersection, Shlyk intersection, and Sylow-normalizer
   maximal-subgroup intersection all equal $\{1\} \times Z_7$ (nontrivial nilpotent of order $7$),
   whereas $\Phi(G) = \bot$. Moreover, neither $A_5$ nor $A_5 \times Z_7$ admits any nilpotent
   maximal subgroup at all, refuting the unconditional existential claims in Section 2 lines 162
   and 173–175.
3. **Maximal-subgroup separation witness on $G = A_5 \times A_5$**: the diagonal subgroup of
   `alternatingGroup (Fin 5) × alternatingGroup (Fin 5)` is a non-normal, non-nilpotent maximal
   subgroup of a non-solvable finite group that does not contain the normalizer of any Sylow
   subgroup.

## Main declarations

* `Papers.arxiv_2506_02885.isSolvable_dihedralGroup_six`,
  `Papers.arxiv_2506_02885.natCard_dihedralGroup_six`,
  `Papers.arxiv_2506_02885.nonNilpotentMaximalInf_dihedralGroup_six`,
  `Papers.arxiv_2506_02885.frattini_dihedralGroup_six`,
  `Papers.arxiv_2506_02885.nonNilpotentMaximalInf_ne_frattini_dihedralGroup_six`: the solvable
  dihedral counterexample of order $12$.
* `Papers.arxiv_2506_02885.not_isSolvable_alternatingGroup_fin_five_prod_zmod_seven`,
  `Papers.arxiv_2506_02885.nonNormalMaximalInf_alternatingGroup_fin_five_prod_zmod_seven`,
  `Papers.arxiv_2506_02885.shlykInf_alternatingGroup_fin_five_prod_zmod_seven`,
  `Papers.arxiv_2506_02885.sylowNormalizerMaximalInf_alternatingGroup_fin_five_prod_zmod_seven`,
  `Papers.arxiv_2506_02885.frattini_alternatingGroup_fin_five_prod_zmod_seven`,
  `Papers.arxiv_2506_02885.shlykInf_ne_frattini_alternatingGroup_fin_five_prod_zmod_seven`: the
  non-solvable direct-product counterexample $A_5 \times Z_7$.
* `Papers.arxiv_2506_02885.no_isNilpotent_isCoatom_alternatingGroup_fin_five`,
  `Papers.arxiv_2506_02885.no_isNilpotent_isCoatom_alternatingGroup_fin_five_prod_zmod_seven`,
  `Papers.arxiv_2506_02885.sylowNormalizerMaximalInf_ne_bot_and_no_nilpotent_coatom_a5_prod_z7`
  — proof that $A_5$ and $A_5 \times Z_7$ have no nilpotent maximal subgroups, giving an explicit
  counterexample to the unconditional existential steps in Section 2 lines 162 and 173–175.
* `Papers.arxiv_2506_02885.diagonalAlternatingFinFive`,
  `Papers.arxiv_2506_02885.exists_isCoatom_not_normal_not_sylow_normalizer_le`: the diagonal
  maximal subgroup of $A_5 \times A_5$ separating non-normal non-nilpotent maximal subgroups from
  those containing a Sylow normalizer.

## Source correspondence

* `On_an_extension_of_Shlyk__theorem.tex`:
  - Section 1, lines 107–108: solvable counterexample $D_{12}$ (`DihedralGroup 6`).
  - Section 1, lines 121–122: non-solvable counterexample $A_5 \times Z_7$ and nontrivial witness
    for `\label{th2}`.
  - Section 1, lines 124–125: separation between non-normal maximal subgroups and maximal subgroups
    containing a Sylow normalizer.
  - Section 2, lines 162 and 173–175: counterexample on $A_5 \times Z_7$ showing zero nilpotent
    maximal subgroups despite nontrivial `sylowNormalizerMaximalInf`.

## Formalization Notes

* `On_an_extension_of_Shlyk__theorem.tex` (`arXiv:2506.02885v2`),
  Section 2, lines 162 and 173–175: Case (1) (lines 156–157) assumes an arbitrary nilpotent
  maximal subgroup $T$ of $G$ without establishing existence, and line 162 then concludes
  unconditionally that every Sylow subgroup of $N$ is contained in some nilpotent maximal subgroup
  of $G$; lines 173–175 similarly assert the existence of a nilpotent maximal subgroup $R$
  containing Sylow subgroups $P_{i0}$ of $N$. For $G = A_5 \times Z_7$, $G$ is non-solvable with
  nontrivial $N = \{1\} \times Z_7$ of order $7$, yet $G$ has no nilpotent maximal subgroups at
  all, as shown by
  `Papers.arxiv_2506_02885.sylowNormalizerMaximalInf_ne_bot_and_no_nilpotent_coatom_a5_prod_z7`
  above.
-/

public section

namespace Papers.arxiv_2506_02885

private lemma factorization_prime_pow_mul {p k m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0)
    (hpm : ¬ p ∣ m) : (p ^ k * m).factorization p = k := by
  rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.coe_add, Pi.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm,
    add_zero]

/-! ### Solvable counterexample $G = D_{12}$ (`DihedralGroup 6`) -/

section DihedralSix

/-- The dihedral group `DihedralGroup 6` has cardinality $12$. -/
theorem natCard_dihedralGroup_six : Nat.card (DihedralGroup 6) = 12 :=
  DihedralGroup.nat_card

/-- The dihedral group `DihedralGroup 6` of order $12$ is solvable. -/
theorem isSolvable_dihedralGroup_six : Group.IsSolvable (DihedralGroup 6) := by
  let R : Subgroup (DihedralGroup 6) := Subgroup.zpowers (.r 1)
  have hR_card : Nat.card R = 6 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hR_index : R.index = 2 := by
    have hmul := R.index_mul_card; rw [hR_card, natCard_dihedralGroup_six] at hmul; omega
  have _ : R.Normal := Subgroup.normal_of_index_eq_two hR_index
  have hq_card : Nat.card (DihedralGroup 6 ⧸ R) = 2 := by rw [← R.index_eq_card, hR_index]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclic (DihedralGroup 6 ⧸ R) := isCyclic_of_prime_card hq_card
  have _ : IsMulCommutative (DihedralGroup 6 ⧸ R) := inferInstance
  exact Group.isSolvable_of_subgroup_quotient R

private def modTwoSix : ZMod 6 →+ ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)

private lemma zmod_two_sub_eq_add (a b : ZMod 2) : b - a = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private def dihedralSixSign₀ : DihedralGroup 6 →* Multiplicative (ZMod 2) where
  toFun
    | .r i => Multiplicative.ofAdd (modTwoSix i)
    | .sr i => Multiplicative.ofAdd (modTwoSix i)
  map_one' := by change Multiplicative.ofAdd (modTwoSix 0) = 1; simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, map_add, map_sub, zmod_two_sub_eq_add, ofAdd_add]

private lemma zmod_two_sub_add_one (a b : ZMod 2) : b - a + 1 = a + (b + 1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod_two_sub_eq_add_ones (a b : ZMod 2) : b - a = a + 1 + (b + 1) := by
  fin_cases a <;> fin_cases b <;> decide

private def dihedralSixSign₁ : DihedralGroup 6 →* Multiplicative (ZMod 2) where
  toFun
    | .r i => Multiplicative.ofAdd (modTwoSix i)
    | .sr i => Multiplicative.ofAdd (modTwoSix i + 1)
  map_one' := by change Multiplicative.ofAdd (modTwoSix 0) = 1; simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · simp [map_add, ofAdd_add]
    · simp [map_sub, zmod_two_sub_add_one, ofAdd_add]
    · simp [map_add, add_right_comm, ofAdd_add]
    · simp [map_sub, zmod_two_sub_eq_add_ones, ofAdd_add]

private lemma isCoatom_ker_of_surjective_zmod_two {f : DihedralGroup 6 →* Multiplicative (ZMod 2)}
    (h0 : f (.r 0) = Multiplicative.ofAdd 0) (h1 : f (.r 1) = Multiplicative.ofAdd 1) :
    IsCoatom f.ker := by
  apply Subgroup.isCoatom_of_index_prime
  have hrange : f.range = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro y; rw [← ofAdd_toAdd y]; generalize Multiplicative.toAdd y = z
    fin_cases z
    · exact ⟨.r 0, h0⟩
    · exact ⟨.r 1, h1⟩
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [Subgroup.index_ker, hrange, Subgroup.card_top, hcard]
  exact Nat.prime_two

private lemma orderOf_r_two_dihedralSix : orderOf (DihedralGroup.r 2 : DihedralGroup 6) = 3 := by
  rw [DihedralGroup.orderOf_r]; decide

private lemma not_isNilpotent_of_r_two_sr_mem {H : Subgroup (DihedralGroup 6)}
    (hr : DihedralGroup.r 2 ∈ H) {i : ZMod 6} (hsr : DihedralGroup.sr i ∈ H)
    (hnc : (DihedralGroup.r 2 : DihedralGroup 6) * .sr i ≠ .sr i * .r 2) :
    ¬ Group.IsNilpotent H := by
  intro hnil
  let a : H := ⟨.r 2, hr⟩
  let b : H := ⟨.sr i, hsr⟩
  have ha : orderOf a = 3 := by rw [Subgroup.orderOf_mk, orderOf_r_two_dihedralSix]
  have hb : orderOf b = 2 := by rw [Subgroup.orderOf_mk, DihedralGroup.orderOf_sr]
  have hcomm : Commute a b :=
    Group.IsNilpotent.commute_of_orderOf_coprime (by rw [ha, hb]; decide)
  exact hnc (congrArg Subtype.val hcomm.eq)

/-- In `DihedralGroup 6`, the intersection of all non-nilpotent maximal subgroups is the subgroup
of order $3$ generated by `DihedralGroup.r 2`. -/
theorem nonNilpotentMaximalInf_dihedralGroup_six :
    nonNilpotentMaximalInf (DihedralGroup 6) = Subgroup.zpowers (.r 2) := by
  refine le_antisymm ?_ ?_
  · have h₀ : nonNilpotentMaximalInf (DihedralGroup 6) ≤ dihedralSixSign₀.ker :=
      nonNilpotentMaximalInf_le
        (isCoatom_ker_of_surjective_zmod_two (by decide) (by decide))
        (not_isNilpotent_of_r_two_sr_mem (i := 0) (by decide) (by decide) (by decide))
    have h₁ : nonNilpotentMaximalInf (DihedralGroup 6) ≤ dihedralSixSign₁.ker :=
      nonNilpotentMaximalInf_le
        (isCoatom_ker_of_surjective_zmod_two (by decide) (by decide))
        (not_isNilpotent_of_r_two_sr_mem (i := 1) (by decide) (by decide) (by decide))
    refine (le_inf h₀ h₁).trans fun x hx ↦ ?_
    have hx₀ : dihedralSixSign₀ x = 1 := hx.1
    have hx₁ : dihedralSixSign₁ x = 1 := hx.2
    rw [Subgroup.mem_zpowers_iff]
    rcases x with i | i
    · fin_cases i
      · exact ⟨0, by decide⟩
      · exact absurd hx₀ (by decide)
      · exact ⟨1, by decide⟩
      · exact absurd hx₀ (by decide)
      · exact ⟨2, by decide⟩
      · exact absurd hx₀ (by decide)
    · fin_cases i <;> first | exact absurd hx₀ (by decide) | exact absurd hx₁ (by decide)
  · rw [le_nonNilpotentMaximalInf_iff]
    intro M hM hnil
    rw [Subgroup.zpowers_le]
    have hc_pos : 0 < Nat.card M := Nat.card_pos
    have hc_dvd : Nat.card M ∣ 12 := natCard_dihedralGroup_six ▸ M.card_subgroup_dvd_card
    have hc_le : Nat.card M ≤ 12 := Nat.le_of_dvd (by decide) hc_dvd
    have hc_ne12 : Nat.card M ≠ 12 := by
      intro hc12; apply hM.1; rw [← Subgroup.index_eq_one]
      have hmul := M.index_mul_card; rw [hc12, natCard_dihedralGroup_six] at hmul; omega
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    interval_cases hc : Nat.card M <;> try exact absurd hc_dvd (by decide)
    · exact (hnil (IsPGroup.of_card (p := 2) (n := 0) hc).isNilpotent).elim
    · exact (hnil (IsPGroup.of_card (p := 2) (n := 1) hc).isNilpotent).elim
    · exact (hnil (IsPGroup.of_card (p := 3) (n := 1) hc).isNilpotent).elim
    · exact (hnil (IsPGroup.of_card (p := 2) (n := 2) hc).isNilpotent).elim
    · have hM_index : M.index = 2 := by
        have hmul := M.index_mul_card; rw [hc, natCard_dihedralGroup_six] at hmul; omega
      have _ : M.Normal := Subgroup.normal_of_index_eq_two hM_index
      have hq_card : Nat.card (DihedralGroup 6 ⧸ M) = 2 := by rw [← M.index_eq_card, hM_index]
      have hpow : (QuotientGroup.mk' M (.r 1)) ^ 2 = 1 := by rw [← hq_card]; exact pow_card_eq_one'
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hpow
      simpa [DihedralGroup.r_one_pow] using hpow
    · exact (hc_ne12 rfl).elim

/-- The Frattini subgroup of `DihedralGroup 6` is trivial. -/
theorem frattini_dihedralGroup_six : frattini (DihedralGroup 6) = ⊥ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (DihedralGroup 6)))
  have hP_card : Nat.card (P : Subgroup (DihedralGroup 6)) = 4 := by
    rw [Sylow.card_eq_multiplicity, natCard_dihedralGroup_six]
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by decide
    rw [h12, factorization_prime_pow_mul Nat.prime_two (by decide) (by decide)]
    decide
  have hP_index : (P : Subgroup (DihedralGroup 6)).index = 3 := by
    have hmul := (P : Subgroup (DihedralGroup 6)).index_mul_card
    rw [hP_card, natCard_dihedralGroup_six] at hmul; omega
  have hP_coatom : IsCoatom (P : Subgroup (DihedralGroup 6)) :=
    Subgroup.isCoatom_of_index_prime (hP_index ▸ Nat.prime_three)
  have hle₁ : frattini (DihedralGroup 6) ≤ Subgroup.zpowers (.r 2) :=
    frattini_le_nonNilpotentMaximalInf.trans nonNilpotentMaximalInf_dihedralGroup_six.le
  have hle₂ : frattini (DihedralGroup 6) ≤ (P : Subgroup (DihedralGroup 6)) :=
    frattini_le_coatom hP_coatom
  have hdvd₃ : Nat.card (frattini (DihedralGroup 6)) ∣ 3 := by
    have h := Subgroup.card_dvd_of_le hle₁
    rwa [Nat.card_zpowers, orderOf_r_two_dihedralSix] at h
  have hdvd₄ : Nat.card (frattini (DihedralGroup 6)) ∣ 4 :=
    hP_card ▸ Subgroup.card_dvd_of_le hle₂
  rw [Subgroup.eq_bot_iff_card]
  exact Nat.eq_one_of_dvd_one (Nat.dvd_gcd hdvd₃ hdvd₄)

/-- In the solvable group `DihedralGroup 6`, `nonNilpotentMaximalInf` does not equal the Frattini
subgroup. -/
theorem nonNilpotentMaximalInf_ne_frattini_dihedralGroup_six :
    nonNilpotentMaximalInf (DihedralGroup 6) ≠ frattini (DihedralGroup 6) := by
  rw [nonNilpotentMaximalInf_dihedralGroup_six, frattini_dihedralGroup_six]
  intro h
  have hr : (DihedralGroup.r 2 : DihedralGroup 6) = 1 := Subgroup.zpowers_eq_bot.mp h
  revert hr; decide

end DihedralSix

/-! ### Non-solvable counterexample $G = A_5 \times Z_7$ -/

section AlternatingFiveProdZModSeven

private lemma natCard_alternatingGroup_fin_five :
    Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private lemma not_isSolvable_alternatingGroup_fin_five :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have _ : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hcomm : IsMulCommutative (alternatingGroup (Fin 5)) :=
    ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsolv⟩⟩
  have hle := alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm
  simp at hle

/-- The direct product `alternatingGroup (Fin 5) × Multiplicative (ZMod 7)` is not solvable. -/
theorem not_isSolvable_alternatingGroup_fin_five_prod_zmod_seven :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) := by
  intro hsolv
  have hinj : Function.Injective
      (MonoidHom.inl (alternatingGroup (Fin 5)) (Multiplicative (ZMod 7))) :=
    fun _ _ h ↦ congrArg Prod.fst h
  exact not_isSolvable_alternatingGroup_fin_five (Group.isSolvable_of_isSolvable_injective hinj)

private lemma bot_prod_top_le_nonNormalMaximalInf :
    (⊥ : Subgroup (alternatingGroup (Fin 5))).prod (⊤ : Subgroup (Multiplicative (ZMod 7))) ≤
      nonNormalMaximalInf (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) := by
  let Z : Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) :=
    (⊥ : Subgroup (alternatingGroup (Fin 5))).prod ⊤
  have hZ_norm : ∀ M : Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)),
      Z ≤ Subgroup.normalizer (M : Set _) := by
    intro M
    rw [Subgroup.le_normalizer_iff]
    rintro ⟨z₁, z₂⟩ hz ⟨m₁, m₂⟩ hm
    have hz₁ : z₁ = 1 := Subgroup.mem_bot.mp hz.1
    subst hz₁
    have heq : ((1 : alternatingGroup (Fin 5)), z₂) * (m₁, m₂) * ((1, z₂))⁻¹ = (m₁, m₂) := by
      ext
      · simp
      · simp [mul_comm z₂ m₂]
    rwa [heq]
  rw [le_nonNormalMaximalInf_iff]
  intro M hM hn
  by_contra hnotle
  have hlt : M < M ⊔ Z :=
    lt_of_le_not_ge le_sup_left fun h ↦ hnotle (le_sup_right.trans h)
  have htop : M ⊔ Z = ⊤ := hM.2 _ hlt
  have hle : M ⊔ Z ≤ Subgroup.normalizer (M : Set _) :=
    sup_le Subgroup.le_normalizer (hZ_norm M)
  rw [htop] at hle
  exact hn (Subgroup.normalizer_eq_top_iff.mp (top_unique hle))

private lemma sylowNormalizerMaximalInf_le_bot_prod_top :
    sylowNormalizerMaximalInf (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ≤
      (⊥ : Subgroup (alternatingGroup (Fin 5))).prod ⊤ := by
  let A₅ := alternatingGroup (Fin 5)
  let Z₇ := Multiplicative (ZMod 7)
  let G := A₅ × Z₇
  let s : Finset (Fin 5) := {0, 1, 2, 3}
  have hs_card : Nat.card s = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
  let ι : alternatingGroup s →* A₅ := alternatingGroup.ofSubtype s
  have hι_inj : Function.Injective ι := alternatingGroup.ofSubtype_injective
  let H₀ : Subgroup A₅ := ι.range
  have hH₀_card : Nat.card H₀ = 12 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hι_inj).symm.toEquiv,
      alternatingGroup.card_of_card_eq_four hs_card]
  have hH₀_index : H₀.index = 5 := by
    have hmul := H₀.index_mul_card
    rw [hH₀_card, natCard_alternatingGroup_fin_five] at hmul
    omega
  let M₀ : Subgroup G := H₀.prod ⊤
  have hM₀_index : M₀.index = 5 := by
    rw [Subgroup.index_prod, hH₀_index, Subgroup.index_top, mul_one]
  have hM₀_coatom : IsCoatom M₀ :=
    Subgroup.isCoatom_of_index_prime (by rw [hM₀_index]; decide)
  have hM₀_not_nilp : ¬ Group.IsNilpotent M₀ := by
    intro hnil
    let p₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
    let p₃ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hp₂_sq : p₂ ^ 2 = 1 := by decide
    have hp₃_cu : p₃ ^ 3 = 1 := by decide
    let σ₂ : A₅ := ⟨p₂, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let σ₃ : A₅ := ⟨p₃, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hσ₂_sq : σ₂ ^ 2 = 1 := Subtype.ext (by simpa [Subgroup.coe_pow] using hp₂_sq)
    have hσ₃_cu : σ₃ ^ 3 = 1 := Subtype.ext (by simpa [Subgroup.coe_pow] using hp₃_cu)
    have hσ₂ : σ₂ ∈ H₀ := (alternatingGroup.mem_range_ofSubtype_iff s σ₂).mpr (by decide)
    have hσ₃ : σ₃ ∈ H₀ := (alternatingGroup.mem_range_ofSubtype_iff s σ₃).mpr (by decide)
    let x₂ : M₀ := ⟨(σ₂, 1), ⟨hσ₂, trivial⟩⟩
    let x₃ : M₀ := ⟨(σ₃, 1), ⟨hσ₃, trivial⟩⟩
    have hx₂_ord : orderOf x₂ = 2 := by
      refine orderOf_eq_prime ?_ ?_
      · exact Subtype.ext (by rw [Subgroup.coe_pow]; exact Prod.ext hσ₂_sq (one_pow 2))
      · intro h1
        have h0 : p₂ 0 = 0 := congrArg (fun u : M₀ ↦ ((u.1.1 : Equiv.Perm (Fin 5)) 0)) h1
        revert h0; decide
    have hx₃_ord : orderOf x₃ = 3 := by
      have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine orderOf_eq_prime ?_ ?_
      · exact Subtype.ext (by rw [Subgroup.coe_pow]; exact Prod.ext hσ₃_cu (one_pow 3))
      · intro h1
        have h0 : p₃ 0 = 0 := congrArg (fun u : M₀ ↦ ((u.1.1 : Equiv.Perm (Fin 5)) 0)) h1
        revert h0; decide
    have hcomm : Commute x₂ x₃ :=
      Group.IsNilpotent.commute_of_orderOf_coprime (by rw [hx₂_ord, hx₃_ord]; decide)
    have h0 : (p₂ * p₃) 0 = (p₃ * p₂) 0 :=
      congrArg (fun u : M₀ ↦ ((u.1.1 : Equiv.Perm (Fin 5)) 0)) hcomm.eq
    revert h0; decide
  let V : Subgroup (alternatingGroup s) := alternatingGroup.kleinFour s
  have hV_norm : V.Normal := alternatingGroup.normal_kleinFour hs_card
  have hV_card : Nat.card V = 4 := alternatingGroup.kleinFour_card_of_card_eq_four hs_card
  let V₀ : Subgroup A₅ := V.map ι
  have hV₀_card : Nat.card V₀ = 4 := by
    rw [← Nat.card_congr (V.equivMapOfInjective ι hι_inj).toEquiv, hV_card]
  have hH₀_norm_V₀ : H₀ ≤ Subgroup.normalizer (V₀ : Set A₅) := by
    rw [Subgroup.le_normalizer_iff]
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹, hV_norm.conj_mem b hb a, by simp⟩
  let P₀ : Subgroup G := V₀.prod ⊥
  have hP₀_card : Nat.card P₀ = 4 := by
    rw [Nat.card_congr (V₀.prodEquiv (⊥ : Subgroup Z₇)).toEquiv, Nat.card_prod, hV₀_card,
      Subgroup.card_bot, mul_one]
  have hG_card : Nat.card G = 420 := by
    rw [Nat.card_prod, natCard_alternatingGroup_fin_five]
    have hZ₇ : Nat.card Z₇ = 7 := by rw [Nat.card_eq_fintype_card]; decide
    rw [hZ₇]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP₀_sylow : Nat.card P₀ = 2 ^ (Nat.card G).factorization 2 := by
    rw [hP₀_card, hG_card]
    have h420 : (420 : ℕ) = 2 ^ 2 * 105 := by decide
    rw [h420, factorization_prime_pow_mul Nat.prime_two (by decide) (by decide)]; decide
  let P : Sylow 2 G := Sylow.ofCard P₀ hP₀_sylow
  have hM₀_le_normP : M₀ ≤ Subgroup.normalizer (P : Set G) := by
    change M₀ ≤ Subgroup.normalizer (P₀ : Set G)
    rw [Subgroup.le_normalizer_iff]
    rintro ⟨h, c⟩ ⟨hh, _⟩ ⟨v, d⟩ ⟨hv, hd⟩
    have hd1 : d = 1 := Subgroup.mem_bot.mp hd
    subst hd1
    refine ⟨(Subgroup.le_normalizer_iff.mp hH₀_norm_V₀) h hh v hv, ?_⟩
    change c * 1 * c⁻¹ ∈ (⊥ : Subgroup Z₇)
    simp
  have hSimple : IsSimpleGroup A₅ := alternatingGroup.isSimpleGroup (by simp)
  have hP₀_not_norm : ¬ P₀.Normal := by
    intro hP₀_norm
    have hcomap : P₀.comap (MonoidHom.inl A₅ Z₇) = V₀ := by
      ext x; simp [P₀, Subgroup.mem_prod]
    have _ : V₀.Normal := hcomap ▸ Subgroup.normal_comap (MonoidHom.inl A₅ Z₇)
    rcases hSimple.eq_bot_or_eq_top_of_normal V₀ with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hV₀_card; omega
    · rw [htop, Subgroup.card_top, natCard_alternatingGroup_fin_five] at hV₀_card; omega
  have hnormP_le_M₀ : Subgroup.normalizer (P : Set G) ≤ M₀ := by
    by_contra hnotle
    have hlt : M₀ < Subgroup.normalizer (P : Set G) := lt_of_le_not_ge hM₀_le_normP hnotle
    have htop : Subgroup.normalizer (P₀ : Set G) = ⊤ := hM₀_coatom.2 _ hlt
    exact hP₀_not_norm (Subgroup.normalizer_eq_top_iff.mp htop)
  have hS_le_M₀ : sylowNormalizerMaximalInf G ≤ M₀ :=
    sylowNormalizerMaximalInf_le hM₀_coatom hM₀_not_nilp P hnormP_le_M₀
  let K : Subgroup A₅ := (sylowNormalizerMaximalInf G).comap (MonoidHom.inl A₅ Z₇)
  have _ : K.Normal := Subgroup.normal_comap (MonoidHom.inl A₅ Z₇)
  have hK_bot : K = ⊥ := by
    rcases hSimple.eq_bot_or_eq_top_of_normal K with hbot | htop
    · exact hbot
    · exfalso
      have hH₀_top : H₀ = ⊤ := by
        rw [Subgroup.eq_top_iff']
        intro σ
        have hmemK : σ ∈ K := htop ▸ Subgroup.mem_top σ
        exact (hS_le_M₀ hmemK).1
      rw [hH₀_top, Subgroup.index_top] at hH₀_index
      omega
  have hZ_le_S : ((⊥ : Subgroup A₅).prod (⊤ : Subgroup Z₇)) ≤ sylowNormalizerMaximalInf G :=
    bot_prod_top_le_nonNormalMaximalInf.trans
      (nonNormalMaximalInf_le_shlykInf.trans shlykInf_le_sylowNormalizerMaximalInf)
  rintro ⟨σ, c⟩ hmem
  have h1c : ((1 : A₅), c) ∈ sylowNormalizerMaximalInf G :=
    hZ_le_S ⟨Subgroup.one_mem _, trivial⟩
  have hσ1 : (σ, (1 : Z₇)) ∈ sylowNormalizerMaximalInf G := by
    have heq : (σ, c) * ((1 : A₅), c)⁻¹ = (σ, 1) := by ext <;> simp
    rw [← heq]
    exact (sylowNormalizerMaximalInf G).mul_mem hmem ((sylowNormalizerMaximalInf G).inv_mem h1c)
  have hσK : σ ∈ K := hσ1
  rw [hK_bot] at hσK
  exact ⟨hσK, trivial⟩

/-- For $G = A_5 \times Z_7$, the intersection of all non-normal maximal subgroups equals
$\{1\} \times Z_7$. -/
theorem nonNormalMaximalInf_alternatingGroup_fin_five_prod_zmod_seven :
    nonNormalMaximalInf (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) =
      (⊥ : Subgroup (alternatingGroup (Fin 5))).prod ⊤ :=
  le_antisymm
    ((nonNormalMaximalInf_le_shlykInf.trans shlykInf_le_sylowNormalizerMaximalInf).trans
      sylowNormalizerMaximalInf_le_bot_prod_top)
    bot_prod_top_le_nonNormalMaximalInf

/-- For $G = A_5 \times Z_7$, the intersection of all non-normal non-nilpotent maximal subgroups
equals $\{1\} \times Z_7$. -/
theorem shlykInf_alternatingGroup_fin_five_prod_zmod_seven :
    shlykInf (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) =
      (⊥ : Subgroup (alternatingGroup (Fin 5))).prod ⊤ :=
  le_antisymm
    (shlykInf_le_sylowNormalizerMaximalInf.trans sylowNormalizerMaximalInf_le_bot_prod_top)
    (bot_prod_top_le_nonNormalMaximalInf.trans nonNormalMaximalInf_le_shlykInf)

/-- For $G = A_5 \times Z_7$, the intersection of all non-nilpotent maximal subgroups containing
some Sylow normalizer equals $\{1\} \times Z_7$. -/
theorem sylowNormalizerMaximalInf_alternatingGroup_fin_five_prod_zmod_seven :
    sylowNormalizerMaximalInf (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) =
      (⊥ : Subgroup (alternatingGroup (Fin 5))).prod ⊤ :=
  le_antisymm
    sylowNormalizerMaximalInf_le_bot_prod_top
    (bot_prod_top_le_nonNormalMaximalInf.trans
      (nonNormalMaximalInf_le_shlykInf.trans shlykInf_le_sylowNormalizerMaximalInf))

/-- The Frattini subgroup of `alternatingGroup (Fin 5) × Multiplicative (ZMod 7)` is trivial. -/
theorem frattini_alternatingGroup_fin_five_prod_zmod_seven :
    frattini (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) = ⊥ := by
  let M₁ : Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) :=
    (⊤ : Subgroup (alternatingGroup (Fin 5))).prod ⊥
  have hM₁_index : M₁.index = 7 := by
    rw [Subgroup.index_prod, Subgroup.index_top, one_mul, Subgroup.index_bot,
      Nat.card_eq_fintype_card]
    decide
  have hM₁_coatom : IsCoatom M₁ :=
    Subgroup.isCoatom_of_index_prime (by rw [hM₁_index]; decide)
  have hle₁ : frattini (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ≤
      (⊥ : Subgroup (alternatingGroup (Fin 5))).prod ⊤ :=
    frattini_le_shlykInf.trans shlykInf_alternatingGroup_fin_five_prod_zmod_seven.le
  have hle₂ : frattini (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ≤ M₁ :=
    frattini_le_coatom hM₁_coatom
  rw [eq_bot_iff]
  rintro ⟨a, b⟩ hab
  have ha : a ∈ (⊥ : Subgroup (alternatingGroup (Fin 5))) := (hle₁ hab).1
  have hb : b ∈ (⊥ : Subgroup (Multiplicative (ZMod 7))) := (hle₂ hab).2
  rw [Subgroup.mem_bot] at ha hb ⊢
  exact Prod.ext ha hb

/-- For the non-solvable group `alternatingGroup (Fin 5) × Multiplicative (ZMod 7)`, `shlykInf`
does not equal the Frattini subgroup. -/
theorem shlykInf_ne_frattini_alternatingGroup_fin_five_prod_zmod_seven :
    shlykInf (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ≠
      frattini (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) := by
  rw [shlykInf_alternatingGroup_fin_five_prod_zmod_seven,
    frattini_alternatingGroup_fin_five_prod_zmod_seven]
  intro h
  have hmem : ((1 : alternatingGroup (Fin 5)), Multiplicative.ofAdd (1 : ZMod 7)) ∈
      (⊥ : Subgroup (alternatingGroup (Fin 5))).prod (⊤ : Subgroup (Multiplicative (ZMod 7))) :=
    ⟨Subgroup.one_mem _, trivial⟩
  rw [h, Subgroup.mem_bot, Prod.ext_iff] at hmem
  have h1 : Multiplicative.ofAdd (1 : ZMod 7) = 1 := hmem.2
  revert h1; decide

private lemma perm_fin_five_fixed_point_pow_24 {g : Equiv.Perm (Fin 5)} {a : Fin 5}
    (hg : g a = a) : g ^ 24 = 1 := by
  let g' : Equiv.Perm {b : Fin 5 // b ≠ a} :=
    { toFun := fun b ↦ ⟨g b.1, fun h ↦ b.2 (g.injective (h.trans hg.symm))⟩
      invFun := fun b ↦
        ⟨g⁻¹ b.1, fun h ↦ b.2 (g⁻¹.injective (h.trans (g.inv_eq_iff_eq.mpr hg.symm).symm))⟩
      left_inv := fun b ↦ Subtype.ext (g.left_inv b.1)
      right_inv := fun b ↦ Subtype.ext (g.right_inv b.1) }
  have hpow : ∀ (n : ℕ) (b : {b : Fin 5 // b ≠ a}), ((g' ^ n) b).1 = (g ^ n) b.1 := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih =>
      intro b
      rw [pow_succ' g', Equiv.Perm.mul_apply]
      change g ((g' ^ n) b).1 = (g ^ (n + 1)) b.1
      rw [ih b, pow_succ' g, Equiv.Perm.mul_apply]
  have hcard : Fintype.card (Equiv.Perm {b : Fin 5 // b ≠ a}) = 24 := by
    rw [Fintype.card_perm, Fintype.card_subtype_compl]
    have h1 : Fintype.card {x : Fin 5 // x = a} = 1 := Fintype.card_unique
    rw [h1, Fintype.card_fin]
    decide
  have h24 : g' ^ 24 = 1 := by rw [← hcard]; exact pow_card_eq_one
  have hfix : ∀ n : ℕ, (g ^ n) a = a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hg]
  refine Equiv.Perm.ext fun b ↦ ?_
  by_cases hb : b = a
  · subst hb; exact hfix 24
  · simpa [h24] using (hpow 24 ⟨b, hb⟩).symm

private lemma not_commute_of_orderOf_five_fin_five {a b : alternatingGroup (Fin 5)}
    (ha : orderOf a = 5) (hb : orderOf b = 2 ∨ orderOf b = 3) : ¬ Commute a b := by
  intro hcomm
  let pa : Equiv.Perm (Fin 5) := a.1
  let pb : Equiv.Perm (Fin 5) := b.1
  have hpa : orderOf pa = 5 := by rwa [Subgroup.orderOf_coe]
  have hpb : orderOf pb = 2 ∨ orderOf pb = 3 := by rwa [Subgroup.orderOf_coe]
  have hpc : Commute pa pb := congrArg Subtype.val hcomm.eq
  have hinj : Function.Injective fun k : Fin 5 ↦ (pa ^ k.1) 0 := by
    intro i j hij
    dsimp only at hij
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have hfix : (pa ^ (j.1 - i.1)) 0 = 0 := by
      have hsub : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hle
      have heq : (pa ^ i.1) ((pa ^ (j.1 - i.1)) 0) = (pa ^ i.1) 0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, hsub, hij]
      exact (pa ^ i.1).injective heq
    have h24 : (pa ^ (j.1 - i.1)) ^ 24 = 1 := perm_fin_five_fixed_point_pow_24 hfix
    rw [← pow_mul] at h24
    have hdvd : 5 ∣ (j.1 - i.1) * 24 := by
      have h := orderOf_dvd_of_pow_eq_one h24
      rwa [hpa] at h
    have h5 : 5 ∣ j.1 - i.1 :=
      ((by decide : Nat.Prime 5).dvd_mul.mp hdvd).resolve_right (by decide)
    ext; omega
  have hsurj : Function.Surjective fun k : Fin 5 ↦ (pa ^ k.1) 0 :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨k, hk⟩ := hsurj (pb 0)
  dsimp only at hk
  have hpb_eq : pb = pa ^ k.1 := by
    refine Equiv.Perm.ext fun x ↦ ?_
    obtain ⟨m, hm⟩ := hsurj x
    dsimp only at hm
    rw [← hm]
    have hcm : Commute (pa ^ m.1) pb := hpc.pow_left m.1
    calc pb ((pa ^ m.1) 0) = (pb * pa ^ m.1) 0 := rfl
      _ = (pa ^ m.1 * pb) 0 := by rw [← hcm.eq]
      _ = (pa ^ m.1) (pb 0) := rfl
      _ = (pa ^ m.1) ((pa ^ k.1) 0) := by rw [← hk]
      _ = (pa ^ (m.1 + k.1)) 0 := by rw [← Equiv.Perm.mul_apply, pow_add]
      _ = (pa ^ (k.1 + m.1)) 0 := by rw [add_comm]
      _ = (pa ^ k.1) ((pa ^ m.1) 0) := by rw [pow_add, Equiv.Perm.mul_apply]
  have hpa5 : pa ^ 5 = 1 := by
    have h := pow_orderOf_eq_one pa
    rwa [hpa] at h
  have hpb5 : pb ^ 5 = 1 := by
    rw [hpb_eq, ← pow_mul, mul_comm, pow_mul, hpa5, one_pow]
  have hdvd : orderOf pb ∣ 5 := orderOf_dvd_of_pow_eq_one hpb5
  rcases hpb with h2 | h3
  · rw [h2] at hdvd; exact absurd hdvd (by decide)
  · rw [h3] at hdvd; exact absurd hdvd (by decide)

private lemma not_commute_of_orderOf_two_three_fin_five {a b : alternatingGroup (Fin 5)}
    (ha : orderOf a = 2) (hb : orderOf b = 3) : ¬ Commute a b := by
  intro hcomm
  let pa : Equiv.Perm (Fin 5) := a.1
  let pb : Equiv.Perm (Fin 5) := b.1
  have hpa_ord : orderOf pa = 2 := by rwa [Subgroup.orderOf_coe]
  have hpb_ord : orderOf pb = 3 := by rwa [Subgroup.orderOf_coe]
  have hpa_sq : pa ^ 2 = 1 := by rw [← hpa_ord]; exact pow_orderOf_eq_one pa
  have hpb_cu : pb ^ 3 = 1 := by rw [← hpb_ord]; exact pow_orderOf_eq_one pb
  have hpa_ne : pa ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hpa_ord; omega
  have hpb_ne : pb ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hpb_ord; omega
  have hpc : pa * pb = pb * pa := congrArg Subtype.val hcomm.eq
  have hpb_step : ∀ x, pb (pb (pb x)) = x := fun x ↦ by
    calc pb (pb (pb x)) = (pb ^ 3) x := by simp [pow_succ']
      _ = x := by rw [hpb_cu]; rfl
  have hpa_step : ∀ x, pa (pa x) = x := fun x ↦ by
    calc pa (pa x) = (pa ^ 2) x := by simp [pow_two]
      _ = x := by rw [hpa_sq]; rfl
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, pb j ≠ j := by
    by_contra h
    push Not at h
    exact hpb_ne (Equiv.ext h)
  let j₁ : Fin 5 := pb j
  let j₂ : Fin 5 := pb j₁
  have hj10 : j₁ ≠ j := hj
  have hj21 : j₂ ≠ j₁ := fun h ↦ hj10 (pb.injective h)
  have hj20 : j₂ ≠ j := fun h ↦ hj10 (by simpa [j₁, j₂, h] using hpb_step j)
  let S : Finset (Fin 5) := {j, j₁, j₂}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hj21.symm]
    · simp [hj10.symm, hj20.symm]
  have hpb_S : ∀ x ∈ S, pb x ∈ S := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · right; left; rfl
    · right; right; rfl
    · left; exact hpb_step j
  have hpb_Sc : ∀ x ∈ Sᶜ, pb x ∈ Sᶜ := by
    intro x hx
    rw [Finset.mem_compl] at hx ⊢
    intro hmem
    have h1 : pb (pb x) ∈ S := hpb_S _ hmem
    have h2 : pb (pb (pb x)) ∈ S := hpb_S _ h1
    rw [hpb_step x] at h2
    exact hx h2
  have hSc_card : Sᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hS_card]
  let pb' : Equiv.Perm {x : Fin 5 // x ∈ Sᶜ} :=
    { toFun := fun x ↦ ⟨pb x.1, hpb_Sc x.1 x.2⟩
      invFun := fun x ↦ ⟨pb (pb x.1), hpb_Sc _ (hpb_Sc x.1 x.2)⟩
      left_inv := fun x ↦ Subtype.ext (hpb_step x.1)
      right_inv := fun x ↦ Subtype.ext (hpb_step x.1) }
  have hpb'_card : Fintype.card (Equiv.Perm {x : Fin 5 // x ∈ Sᶜ}) = 2 := by
    rw [Fintype.card_perm, Fintype.card_coe, hSc_card]; decide
  have hpb'_sq : pb' ^ 2 = 1 := by rw [← hpb'_card]; exact pow_card_eq_one
  have hpb_fix_Sc : ∀ x ∈ Sᶜ, pb x = x := by
    intro x hx
    have h2 : pb (pb x) = x := by
      have hsq :=
        congrArg (fun f : Equiv.Perm {y : Fin 5 // y ∈ Sᶜ} ↦ (f ⟨x, hx⟩).1) hpb'_sq
      simpa [pb', pow_two] using hsq
    calc pb x = pb (pb (pb x)) := by rw [h2]
      _ = x := hpb_step x
  have hpb_ne_S : ∀ x ∈ S, pb x ≠ x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hj10
    · exact hj21
    · rw [show pb j₂ = j from hpb_step j]; exact hj20.symm
  have hmem_S_iff : ∀ x, x ∈ S ↔ pb x ≠ x := by
    intro x
    refine ⟨hpb_ne_S x, fun hne ↦ ?_⟩
    by_contra hx
    exact hne (hpb_fix_Sc x (Finset.mem_compl.mpr hx))
  have hpa_pb : ∀ x, pa (pb x) = pb (pa x) := fun x ↦ by
    calc pa (pb x) = (pa * pb) x := rfl
      _ = (pb * pa) x := by rw [hpc]
      _ = pb (pa x) := rfl
  have hpa_S_iff : ∀ x, pa x ∈ S ↔ x ∈ S := by
    intro x
    rw [hmem_S_iff, hmem_S_iff, ← hpa_pb x]
    exact ⟨fun h hbx ↦ h (by rw [hbx]), fun h hbx ↦ h (pa.injective hbx)⟩
  have hpa_j : pa j = j := by
    have hjS : pa j ∈ S := (hpa_S_iff j).mpr (by simp [S])
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hjS
    rcases hjS with h0 | h1 | h2
    · exact h0
    · exfalso
      have h2' : pa (pa j) = j₂ := by rw [h1]; exact hpa_pb j ▸ congrArg pb h1
      rw [hpa_step j] at h2'
      exact hj20 h2'.symm
    · exfalso
      have h1' : pa (pa j) = j₁ := by
        rw [h2, show j₂ = pb (pb j) from rfl, hpa_pb, hpa_pb, h2, hpb_step]
      rw [hpa_step j] at h1'
      exact hj10 h1'.symm
  have hpa_fix_S : ∀ x ∈ S, pa x = x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hpa_j
    · calc pa j₁ = pa (pb j) := rfl
        _ = pb (pa j) := hpa_pb j
        _ = j₁ := by rw [hpa_j]
    · calc pa j₂ = pa (pb j₁) := rfl
        _ = pb (pa j₁) := hpa_pb j₁
        _ = j₂ := by
          have hpa_j1 : pa j₁ = j₁ := by rw [show j₁ = pb j from rfl, hpa_pb j, hpa_j]
          rw [hpa_j1]
  obtain ⟨u, hu⟩ : ∃ u : Fin 5, pa u ≠ u := by
    by_contra h
    push Not at h
    exact hpa_ne (Equiv.ext h)
  have huS : u ∉ S := fun hu' ↦ hu (hpa_fix_S u hu')
  let v : Fin 5 := pa u
  have huv : v ≠ u := hu
  have hvS : v ∉ S := fun hv' ↦ huS ((hpa_S_iff u).mp hv')
  have hSc_eq : Sᶜ = {u, v} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_compl]
      rcases hw with rfl | rfl <;> assumption
    · rw [hSc_card, Finset.card_pair huv.symm]
  have hpa_swap : pa = Equiv.swap u v := by
    ext w
    by_cases hwu : w = u
    · subst hwu; simp [v]
    · by_cases hwv : w = v
      · subst hwv; simp [v, hpa_step u]
      · have hwS : w ∈ S := by
          by_contra hwS'
          have hwSc : w ∈ Sᶜ := Finset.mem_compl.mpr hwS'
          rw [hSc_eq, Finset.mem_insert, Finset.mem_singleton] at hwSc
          rcases hwSc with rfl | rfl
          · exact hwu rfl
          · exact hwv rfl
        rw [hpa_fix_S w hwS, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  have hsign1 : Equiv.Perm.sign pa = 1 := Equiv.Perm.mem_alternatingGroup.mp a.2
  have hsign2 : Equiv.Perm.sign pa = -1 := by
    rw [hpa_swap, Equiv.Perm.sign_swap huv.symm]
  rw [hsign1] at hsign2
  exact absurd hsign2 (by decide)

private lemma not_isCoatom_of_isPGroup_of_exists_lt_lt_top {p : ℕ} [Fact p.Prime]
    {H : Subgroup (alternatingGroup (Fin 5))} (hH : IsCoatom H) (hp : IsPGroup p H)
    (P₀ : Sylow p (alternatingGroup (Fin 5))) (K₀ : Subgroup (alternatingGroup (Fin 5)))
    (hPK : (P₀ : Subgroup (alternatingGroup (Fin 5))) < K₀) (hKtop : K₀ < ⊤) : False := by
  obtain ⟨P, hHP⟩ := IsPGroup.exists_le_sylow hp
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin 5)) P₀ P
  let e := (MulAut.conj g).mapSubgroup
  have hP_eq : ((g • P₀ : Sylow p (alternatingGroup (Fin 5))) :
      Subgroup (alternatingGroup (Fin 5))) = e (P₀ : Subgroup (alternatingGroup (Fin 5))) := by
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    rfl
  have hlt₁ : H < e K₀ := lt_of_le_of_lt (hP_eq ▸ hHP) (e.lt_iff_lt.mpr hPK)
  have hlt₂ : e K₀ < ⊤ := by
    have htop : e ⊤ = ⊤ := e.map_top
    exact htop ▸ e.lt_iff_lt.mpr hKtop
  exact hlt₂.ne (hH.2 (e K₀) hlt₁)

/-- No maximal subgroup of `alternatingGroup (Fin 5)` is nilpotent. -/
theorem no_isNilpotent_isCoatom_alternatingGroup_fin_five :
    ∀ H : Subgroup (alternatingGroup (Fin 5)), IsCoatom H → ¬ Group.IsNilpotent H := by
  classical
  let A₅ := alternatingGroup (Fin 5)
  let s : Finset (Fin 5) := {0, 1, 2, 3}
  have hs_card : Nat.card s = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
  let ι : alternatingGroup s →* A₅ := alternatingGroup.ofSubtype s
  have hι_inj : Function.Injective ι := alternatingGroup.ofSubtype_injective
  let H₀ : Subgroup A₅ := ι.range
  have hH₀_card : Nat.card H₀ = 12 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hι_inj).symm.toEquiv,
      alternatingGroup.card_of_card_eq_four hs_card]
  have hH₀_lt : H₀ < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ by
    rw [h, Subgroup.card_top, natCard_alternatingGroup_fin_five] at hH₀_card
    omega
  let V₀ : Subgroup A₅ := (alternatingGroup.kleinFour s).map ι
  have hV₀_card : Nat.card V₀ = 4 := by
    rw [← Nat.card_congr ((alternatingGroup.kleinFour s).equivMapOfInjective ι hι_inj).toEquiv,
      alternatingGroup.kleinFour_card_of_card_eq_four hs_card]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP₂_card : Nat.card V₀ = 2 ^ (Nat.card A₅).factorization 2 := by
    rw [hV₀_card, natCard_alternatingGroup_fin_five]
    have h60 : (60 : ℕ) = 2 ^ 2 * 15 := by decide
    rw [h60, factorization_prime_pow_mul Nat.prime_two (by decide) (by decide)]; decide
  let P₂ : Sylow 2 A₅ := Sylow.ofCard V₀ hP₂_card
  have hP₂_lt : (P₂ : Subgroup A₅) < H₀ := by
    rw [Sylow.coe_ofCard]
    refine lt_of_le_of_ne (fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩) fun h ↦ ?_
    rw [h, hH₀_card] at hV₀_card; omega
  let σ₃ : A₅ :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hσ₃_ord : orderOf σ₃ = 3 := by
    refine orderOf_eq_prime (Subtype.ext (by decide)) fun h ↦ ?_
    have hv : (σ₃ : Equiv.Perm (Fin 5)) = 1 := congrArg Subtype.val h
    revert hv; decide
  let P₃_sub : Subgroup A₅ := Subgroup.zpowers σ₃
  have hP₃_sub_card : Nat.card P₃_sub = 3 := by rw [Nat.card_zpowers, hσ₃_ord]
  have hP₃_card : Nat.card P₃_sub = 3 ^ (Nat.card A₅).factorization 3 := by
    rw [hP₃_sub_card, natCard_alternatingGroup_fin_five]
    have h60 : (60 : ℕ) = 3 ^ 1 * 20 := by decide
    rw [h60, factorization_prime_pow_mul Nat.prime_three (by decide) (by decide)]; decide
  let P₃ : Sylow 3 A₅ := Sylow.ofCard P₃_sub hP₃_card
  have hP₃_lt : (P₃ : Subgroup A₅) < H₀ := by
    rw [Sylow.coe_ofCard]
    have hle : P₃_sub ≤ H₀ :=
      Subgroup.zpowers_le.mpr ((alternatingGroup.mem_range_ofSubtype_iff s σ₃).mpr (by decide))
    refine lt_of_le_of_ne hle fun h ↦ ?_
    rw [h, hH₀_card] at hP₃_sub_card; omega
  let p₅ : Equiv.Perm (Fin 5) :=
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  let t₅ : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
  let σ₅ : A₅ := ⟨p₅, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let τ₅ : A₅ := ⟨t₅, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hσ₅_ord : orderOf σ₅ = 5 := by
    refine orderOf_eq_prime (Subtype.ext (by decide)) fun h ↦ ?_
    have hv : (σ₅ : Equiv.Perm (Fin 5)) = 1 := congrArg Subtype.val h
    revert hv; decide
  let P₅_sub : Subgroup A₅ := Subgroup.zpowers σ₅
  have hP₅_sub_card : Nat.card P₅_sub = 5 := by rw [Nat.card_zpowers, hσ₅_ord]
  have hP₅_card : Nat.card P₅_sub = 5 ^ (Nat.card A₅).factorization 5 := by
    rw [hP₅_sub_card, natCard_alternatingGroup_fin_five]
    have h60 : (60 : ℕ) = 5 ^ 1 * 12 := by decide
    rw [h60, factorization_prime_pow_mul (by decide) (by decide) (by decide)]; decide
  let P₅ : Sylow 5 A₅ := Sylow.ofCard P₅_sub hP₅_card
  let K₅ : Subgroup A₅ := Subgroup.normalizer (P₅_sub : Set A₅)
  have hτ_conj₁ : τ₅ * σ₅ * τ₅⁻¹ = σ₅⁻¹ := Subtype.ext (by decide)
  have hτ_conj₂ : τ₅⁻¹ * σ₅ * τ₅ = σ₅⁻¹ := Subtype.ext (by decide)
  have hτ_mem : τ₅ ∈ K₅ := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      refine ⟨-k, ?_⟩
      change σ₅ ^ (-k) = MulAut.conj τ₅ (σ₅ ^ k)
      rw [map_zpow, MulAut.conj_apply, hτ_conj₁, inv_zpow, zpow_neg]
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      have hconj : τ₅⁻¹ * (τ₅ * h * τ₅⁻¹) * τ₅ = h := by group
      rw [← hconj, ← hk]
      change σ₅ ^ (-k) = MulAut.conj τ₅⁻¹ (σ₅ ^ k)
      rw [map_zpow, MulAut.conj_apply, inv_inv, hτ_conj₂, inv_zpow, zpow_neg]
  have hτ_not_mem : τ₅ ∉ P₅_sub := by
    rintro ⟨k, hk⟩
    have hpow : τ₅ ^ 5 = 1 := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      have h5 : σ₅ ^ 5 = 1 := by
        have h := pow_orderOf_eq_one σ₅
        rwa [hσ₅_ord] at h
      rw [h5, one_zpow]
    have hv : (τ₅ ^ 5 : A₅).1 = 1 := congrArg Subtype.val hpow
    revert hv; decide
  have hP₅_lt : (P₅ : Subgroup A₅) < K₅ := by
    rw [Sylow.coe_ofCard]
    exact lt_of_le_of_ne Subgroup.le_normalizer fun h ↦ hτ_not_mem (h ▸ hτ_mem)
  have hK₅_lt : K₅ < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h ↦ ?_
    have _ : P₅_sub.Normal := Subgroup.normalizer_eq_top_iff.mp h
    have hSimple : IsSimpleGroup A₅ := alternatingGroup.isSimpleGroup (by simp)
    rcases hSimple.eq_bot_or_eq_top_of_normal P₅_sub with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hP₅_sub_card; omega
    · rw [htop, Subgroup.card_top, natCard_alternatingGroup_fin_five] at hP₅_sub_card; omega
  intro H hH hnil
  have hc_pos : 0 < Nat.card H := Nat.card_pos
  have hc_dvd : Nat.card H ∣ 60 := natCard_alternatingGroup_fin_five ▸ H.card_subgroup_dvd_card
  have hc_le : Nat.card H ≤ 60 := Nat.le_of_dvd (by decide) hc_dvd
  have hc_ne60 : Nat.card H ≠ 60 := by
    intro hc60; apply hH.1; rw [← Subgroup.index_eq_one]
    have hmul := H.index_mul_card; rw [hc60, natCard_alternatingGroup_fin_five] at hmul; omega
  have has_el : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card H → ∃ x : H, orderOf x = p := by
    intro p _ hp
    rw [Nat.card_eq_fintype_card] at hp
    exact exists_prime_orderOf_dvd_card p hp
  have kill_23 : 2 ∣ Nat.card H → 3 ∣ Nat.card H → False := by
    intro h2 h3
    obtain ⟨a, ha⟩ := has_el 2 h2
    obtain ⟨b, hb⟩ := has_el 3 h3
    have hcomm : Commute (a : A₅) (b : A₅) :=
      (Group.IsNilpotent.commute_of_orderOf_coprime (by rw [ha, hb]; decide)).map H.subtype
    exact not_commute_of_orderOf_two_three_fin_five
      (by rwa [Subgroup.orderOf_coe]) (by rwa [Subgroup.orderOf_coe]) hcomm
  have kill_25 : 2 ∣ Nat.card H → 5 ∣ Nat.card H → False := by
    intro h2 h5
    obtain ⟨a, ha⟩ := has_el 2 h2
    obtain ⟨b, hb⟩ := has_el 5 h5
    have hcomm : Commute (b : A₅) (a : A₅) :=
      (Group.IsNilpotent.commute_of_orderOf_coprime (by rw [hb, ha]; decide)).map H.subtype
    exact not_commute_of_orderOf_five_fin_five
      (by rwa [Subgroup.orderOf_coe]) (Or.inl (by rwa [Subgroup.orderOf_coe])) hcomm
  have kill_35 : 3 ∣ Nat.card H → 5 ∣ Nat.card H → False := by
    intro h3 h5
    obtain ⟨a, ha⟩ := has_el 3 h3
    obtain ⟨b, hb⟩ := has_el 5 h5
    have hcomm : Commute (b : A₅) (a : A₅) :=
      (Group.IsNilpotent.commute_of_orderOf_coprime (by rw [hb, ha]; decide)).map H.subtype
    exact not_commute_of_orderOf_five_fin_five
      (by rwa [Subgroup.orderOf_coe]) (Or.inr (by rwa [Subgroup.orderOf_coe])) hcomm
  interval_cases hc : Nat.card H <;> try exact absurd hc_dvd (by decide)
  · exact not_isCoatom_of_isPGroup_of_exists_lt_lt_top
      hH (IsPGroup.of_card (p := 2) (n := 0) hc) P₂ H₀ hP₂_lt hH₀_lt
  · exact not_isCoatom_of_isPGroup_of_exists_lt_lt_top
      hH (IsPGroup.of_card (p := 2) (n := 1) hc) P₂ H₀ hP₂_lt hH₀_lt
  · exact not_isCoatom_of_isPGroup_of_exists_lt_lt_top
      hH (IsPGroup.of_card (p := 3) (n := 1) hc) P₃ H₀ hP₃_lt hH₀_lt
  · exact not_isCoatom_of_isPGroup_of_exists_lt_lt_top
      hH (IsPGroup.of_card (p := 2) (n := 2) hc) P₂ H₀ hP₂_lt hH₀_lt
  · exact not_isCoatom_of_isPGroup_of_exists_lt_lt_top
      hH (IsPGroup.of_card (p := 5) (n := 1) hc) P₅ K₅ hP₅_lt hK₅_lt
  · exact kill_23 (by decide) (by decide)
  · exact kill_25 (by decide) (by decide)
  · exact kill_23 (by decide) (by decide)
  · exact kill_35 (by decide) (by decide)
  · exact kill_25 (by decide) (by decide)
  · exact kill_35 (by decide) (by decide)
  · exact (hc_ne60 rfl).elim

/-- No maximal subgroup of `alternatingGroup (Fin 5) × Multiplicative (ZMod 7)` is nilpotent. -/
theorem no_isNilpotent_isCoatom_alternatingGroup_fin_five_prod_zmod_seven :
    ∀ M : Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)),
      IsCoatom M → ¬ Group.IsNilpotent M := by
  let A₅ := alternatingGroup (Fin 5)
  let Z₇ := Multiplicative (ZMod 7)
  let Z : Subgroup (A₅ × Z₇) := (⊥ : Subgroup A₅).prod ⊤
  have _ : Z.Normal := by
    constructor
    rintro ⟨z₁, z₂⟩ hz ⟨g₁, g₂⟩
    have hz₁ : z₁ = 1 := Subgroup.mem_bot.mp hz.1
    subst hz₁
    refine ⟨?_, trivial⟩
    change g₁ * 1 * g₁⁻¹ ∈ (⊥ : Subgroup A₅)
    simp
  intro M hM hnil
  let f : M →* A₅ := (MonoidHom.fst A₅ Z₇).comp M.subtype
  let H : Subgroup A₅ := f.range
  have hH_nil : Group.IsNilpotent H :=
    Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  by_cases hZM : Z ≤ M
  · have hM_eq : M = H.prod ⊤ := by
      ext ⟨a, b⟩
      refine ⟨fun hab ↦ ⟨⟨⟨(a, b), hab⟩, rfl⟩, trivial⟩, ?_⟩
      rintro ⟨⟨⟨⟨x, y⟩, hxy⟩, hxa⟩, _⟩
      change x = a at hxa
      subst hxa
      have h1 : ((1 : A₅), y⁻¹ * b) ∈ M := hZM ⟨Subgroup.one_mem _, trivial⟩
      have heq : (x, y) * ((1 : A₅), y⁻¹ * b) = (x, b) := by
        ext <;> simp
      rw [← heq]
      exact M.mul_mem hxy h1
    have hH_coatom : IsCoatom H := by
      refine ⟨?_, fun K hHK ↦ ?_⟩
      · intro htop
        apply hM.1
        rw [hM_eq, htop]
        ext ⟨a, b⟩
        simp
      · have hMK : M < K.prod ⊤ := by
          rw [hM_eq]
          refine lt_of_le_of_ne (Subgroup.prod_mono hHK.le le_rfl) ?_
          intro heq
          obtain ⟨k, hkK, hkH⟩ := IsConcreteLE.exists_of_lt hHK
          have hmem : (k, (1 : Z₇)) ∈ K.prod (⊤ : Subgroup Z₇) := ⟨hkK, trivial⟩
          rw [← heq] at hmem
          exact hkH hmem.1
        have htop : K.prod (⊤ : Subgroup Z₇) = ⊤ := hM.2 _ hMK
        rw [Subgroup.eq_top_iff']
        intro a
        have hmem : (a, (1 : Z₇)) ∈ K.prod (⊤ : Subgroup Z₇) := htop ▸ Subgroup.mem_top _
        exact hmem.1
    exact no_isNilpotent_isCoatom_alternatingGroup_fin_five H hH_coatom hH_nil
  · have hlt : M < M ⊔ Z :=
      lt_of_le_not_ge le_sup_left fun h ↦ hZM (le_sup_right.trans h)
    have htop : M ⊔ Z = ⊤ := hM.2 _ hlt
    have hH_top : H = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro a
      have ha : (a, (1 : Z₇)) ∈ M ⊔ Z := htop ▸ Subgroup.mem_top _
      rw [Subgroup.mem_sup_of_normal_right] at ha
      obtain ⟨⟨m₁, m₂⟩, hm, ⟨z₁, z₂⟩, hz, heq⟩ := ha
      have hz₁ : z₁ = 1 := Subgroup.mem_bot.mp hz.1
      have ha₁ : m₁ = a := by
        have := congrArg Prod.fst heq
        simpa [hz₁] using this
      exact ⟨⟨(m₁, m₂), hm⟩, ha₁⟩
    have _ : Group.IsNilpotent (⊤ : Subgroup A₅) := hH_top ▸ hH_nil
    have _ : Group.IsNilpotent A₅ := Group.isNilpotent_top.mp inferInstance
    exact not_isSolvable_alternatingGroup_fin_five inferInstance

/-- Combined Section 2 counterexample on `alternatingGroup (Fin 5) × Multiplicative (ZMod 7)`:
the group is non-solvable with nontrivial `sylowNormalizerMaximalInf` of order $7$, yet it has
no nilpotent maximal subgroups at all, so no Sylow subgroup of `sylowNormalizerMaximalInf` lies in
any nilpotent maximal subgroup. -/
theorem sylowNormalizerMaximalInf_ne_bot_and_no_nilpotent_coatom_a5_prod_z7 :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ∧
      sylowNormalizerMaximalInf (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ≠ ⊥ ∧
      Nat.card ↥(sylowNormalizerMaximalInf
        (alternatingGroup (Fin 5) × Multiplicative (ZMod 7))) = 7 ∧
      (∃ P : Sylow 7 ↥(sylowNormalizerMaximalInf
        (alternatingGroup (Fin 5) × Multiplicative (ZMod 7))),
        Nat.card ↥(P : Subgroup ↥(sylowNormalizerMaximalInf
          (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)))) = 7 ∧
        ¬ ∃ M : Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)),
          IsCoatom M ∧ Group.IsNilpotent M ∧
            (P : Subgroup ↥(sylowNormalizerMaximalInf
              (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)))).map
              (sylowNormalizerMaximalInf
                (alternatingGroup (Fin 5) × Multiplicative (ZMod 7))).subtype ≤ M) ∧
      ∀ M : Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)),
        IsCoatom M → ¬ Group.IsNilpotent M := by
  let A₅ := alternatingGroup (Fin 5)
  let Z₇ := Multiplicative (ZMod 7)
  let N := sylowNormalizerMaximalInf (A₅ × Z₇)
  have hN_card : Nat.card ↥N = 7 := by
    have hN_eq : N = (⊥ : Subgroup A₅).prod (⊤ : Subgroup Z₇) :=
      sylowNormalizerMaximalInf_alternatingGroup_fin_five_prod_zmod_seven
    rw [hN_eq,
      Nat.card_congr ((⊥ : Subgroup A₅).prodEquiv (⊤ : Subgroup Z₇)).toEquiv,
      Nat.card_prod, Subgroup.card_bot, Subgroup.card_top, one_mul,
      Nat.card_eq_fintype_card]
    decide
  have hN_ne_bot : N ≠ ⊥ := fun h ↦ by
    rw [h, Subgroup.card_bot] at hN_card
    omega
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 7 ↥N))
  have hP_card : Nat.card ↥(P : Subgroup ↥N) = 7 := by
    rw [Sylow.card_eq_multiplicity, hN_card,
      Nat.Prime.factorization_self (by decide), pow_one]
  refine ⟨not_isSolvable_alternatingGroup_fin_five_prod_zmod_seven, hN_ne_bot, hN_card,
    ⟨P, hP_card, ?_⟩, no_isNilpotent_isCoatom_alternatingGroup_fin_five_prod_zmod_seven⟩
  rintro ⟨M, hM, hnil, _⟩
  exact no_isNilpotent_isCoatom_alternatingGroup_fin_five_prod_zmod_seven M hM hnil

end AlternatingFiveProdZModSeven

/-! ### Separation witness on $G = A_5 \times A_5$ -/

section DiagonalAlternatingFive

/-- The diagonal subgroup $\{(g, g) \mid g \in A_5\}$ of
`alternatingGroup (Fin 5) × alternatingGroup (Fin 5)`. -/
def diagonalAlternatingFinFive :
    Subgroup (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :=
  ((MonoidHom.id (alternatingGroup (Fin 5))).prod
    (MonoidHom.id (alternatingGroup (Fin 5)))).range

/-- Definitional expansion of `diagonalAlternatingFinFive`. -/
theorem diagonalAlternatingFinFive_def :
    diagonalAlternatingFinFive =
      ((MonoidHom.id (alternatingGroup (Fin 5))).prod
        (MonoidHom.id (alternatingGroup (Fin 5)))).range := by
  rfl

/-- An element of $A_5 \times A_5$ lies in `diagonalAlternatingFinFive` if and only if its two
components are equal. -/
@[simp, grind =]
theorem mem_diagonalAlternatingFinFive_iff
    {x : alternatingGroup (Fin 5) × alternatingGroup (Fin 5)} :
    x ∈ diagonalAlternatingFinFive ↔ x.1 = x.2 := by
  rw [diagonalAlternatingFinFive_def, MonoidHom.mem_range]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hx ↦ ⟨x.1, Prod.ext rfl hx⟩⟩
  rw [← hg]; rfl

/-- The direct product `alternatingGroup (Fin 5) × alternatingGroup (Fin 5)` is not solvable. -/
theorem not_isSolvable_alternatingGroup_fin_five_prod_self :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) := by
  intro hsolv
  have hinj : Function.Injective
      (MonoidHom.inl (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5))) :=
    fun _ _ h ↦ congrArg Prod.fst h
  exact not_isSolvable_alternatingGroup_fin_five (Group.isSolvable_of_isSolvable_injective hinj)

private lemma natCard_diagonalAlternatingFinFive :
    Nat.card diagonalAlternatingFinFive = 60 := by
  let diagHom := (MonoidHom.id (alternatingGroup (Fin 5))).prod
    (MonoidHom.id (alternatingGroup (Fin 5)))
  have hinj : Function.Injective diagHom := fun _ _ h ↦ congrArg Prod.fst h
  rw [diagonalAlternatingFinFive_def,
    Nat.card_congr (MonoidHom.ofInjective hinj).symm.toEquiv,
    natCard_alternatingGroup_fin_five]

private lemma natCard_alternatingGroup_fin_five_prod_self :
    Nat.card (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) = 3600 := by
  rw [Nat.card_prod, natCard_alternatingGroup_fin_five]

/-- `diagonalAlternatingFinFive` is a maximal subgroup of
`alternatingGroup (Fin 5) × alternatingGroup (Fin 5)`. -/
theorem isCoatom_diagonalAlternatingFinFive :
    IsCoatom diagonalAlternatingFinFive := by
  refine ⟨?_, fun K hMK ↦ ?_⟩
  · intro htop
    have hcard := natCard_diagonalAlternatingFinFive
    rw [htop, Subgroup.card_top, natCard_alternatingGroup_fin_five_prod_self] at hcard
    omega
  · obtain ⟨⟨a, b⟩, habK, habM⟩ := IsConcreteLE.exists_of_lt hMK
    rw [mem_diagonalAlternatingFinFive_iff] at habM
    have hbbK : (b, b) ∈ K := hMK.le (mem_diagonalAlternatingFinFive_iff.mpr rfl)
    have hab1K : (a * b⁻¹, (1 : alternatingGroup (Fin 5))) ∈ K := by
      have heq : (a, b) * (b, b)⁻¹ = (a * b⁻¹, 1) := by ext <;> simp
      rw [← heq]
      exact K.mul_mem habK (K.inv_mem hbbK)
    let L : Subgroup (alternatingGroup (Fin 5)) :=
      K.comap (MonoidHom.inl (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5)))
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have hmem : a * b⁻¹ ∈ L := hab1K
      rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at hmem
      exact habM hmem
    have _ : L.Normal := by
      constructor
      intro u hu g
      have hggK : (g, g) ∈ K := hMK.le (mem_diagonalAlternatingFinFive_iff.mpr rfl)
      have heq : (g, g) * (u, (1 : alternatingGroup (Fin 5))) * (g, g)⁻¹ = (g * u * g⁻¹, 1) := by
        ext <;> simp
      change (g * u * g⁻¹, (1 : alternatingGroup (Fin 5))) ∈ K
      rw [← heq]
      exact K.mul_mem (K.mul_mem hggK hu) (K.inv_mem hggK)
    have hSimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp)
    have hL_top : L = ⊤ :=
      (hSimple.eq_bot_or_eq_top_of_normal L).resolve_left hL_ne_bot
    rw [Subgroup.eq_top_iff']
    rintro ⟨u, v⟩
    have huvL : u * v⁻¹ ∈ L := hL_top ▸ Subgroup.mem_top (u * v⁻¹)
    have hvvK : (v, v) ∈ K := hMK.le (mem_diagonalAlternatingFinFive_iff.mpr rfl)
    have heq : (u * v⁻¹, (1 : alternatingGroup (Fin 5))) * (v, v) = (u, v) := by ext <;> simp
    rw [← heq]
    exact K.mul_mem huvL hvvK

/-- `diagonalAlternatingFinFive` is not normal in
`alternatingGroup (Fin 5) × alternatingGroup (Fin 5)`. -/
theorem not_normal_diagonalAlternatingFinFive :
    ¬ diagonalAlternatingFinFive.Normal := by
  intro hnorm
  have hnotcomm : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
    rw [alternatingGroup.isMulCommutative_iff_card_le_three]; simp
  apply hnotcomm
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have hbb : (b, b) ∈ diagonalAlternatingFinFive := mem_diagonalAlternatingFinFive_iff.mpr rfl
  have hconj : (a, (1 : alternatingGroup (Fin 5))) * (b, b) * (a, 1)⁻¹ ∈
      diagonalAlternatingFinFive :=
    hnorm.conj_mem (b, b) hbb (a, 1)
  rw [mem_diagonalAlternatingFinFive_iff] at hconj
  have hab : a * b * a⁻¹ = b := by simpa using hconj
  exact mul_inv_eq_iff_eq_mul.mp hab

/-- `diagonalAlternatingFinFive` is not nilpotent. -/
theorem not_isNilpotent_diagonalAlternatingFinFive :
    ¬ Group.IsNilpotent diagonalAlternatingFinFive := by
  intro hnil
  let diagHom := (MonoidHom.id (alternatingGroup (Fin 5))).prod
    (MonoidHom.id (alternatingGroup (Fin 5)))
  have hinj : Function.Injective diagHom := fun _ _ h ↦ congrArg Prod.fst h
  have e : alternatingGroup (Fin 5) ≃* diagonalAlternatingFinFive :=
    MonoidHom.ofInjective hinj
  have _ : Group.IsNilpotent (alternatingGroup (Fin 5)) :=
    (Group.isNilpotent_congr e).mpr hnil
  exact not_isSolvable_alternatingGroup_fin_five inferInstance

/-- `diagonalAlternatingFinFive` does not contain the normalizer of any Sylow subgroup of
`alternatingGroup (Fin 5) × alternatingGroup (Fin 5)`. -/
theorem not_exists_sylow_normalizer_le_diagonalAlternatingFinFive :
    ¬ ∃ (p : ℕ) (_ : Fact p.Prime)
      (P : Sylow p (alternatingGroup (Fin 5) × alternatingGroup (Fin 5))),
      Subgroup.normalizer
        (P : Set (alternatingGroup (Fin 5) × alternatingGroup (Fin 5))) ≤
        diagonalAlternatingFinFive := by
  rintro ⟨p, _, P, hPM⟩
  have hP_le_M : P.toSubgroup ≤ diagonalAlternatingFinFive :=
    Subgroup.le_normalizer.trans hPM
  have hM_index : diagonalAlternatingFinFive.index = 60 := by
    have hmul := diagonalAlternatingFinFive.index_mul_card
    rw [natCard_diagonalAlternatingFinFive, natCard_alternatingGroup_fin_five_prod_self] at hmul
    omega
  have hcard_dvd_60 : Nat.card P.toSubgroup ∣ 60 := by
    have hdvd := Subgroup.card_dvd_of_le hP_le_M
    rwa [natCard_diagonalAlternatingFinFive] at hdvd
  have h60_dvd_idx : 60 ∣ P.toSubgroup.index := by
    have hdvd := Subgroup.index_dvd_of_le hP_le_M
    rwa [hM_index] at hdvd
  have hcard_eq_one : Nat.card P.toSubgroup = 1 :=
    Nat.eq_one_of_dvd_coprimes P.card_coprime_index dvd_rfl (hcard_dvd_60.trans h60_dvd_idx)
  have hP_bot : P.toSubgroup = ⊥ :=
    (Subgroup.eq_bot_iff_card P.toSubgroup).mpr hcard_eq_one
  have hnorm_top : Subgroup.normalizer
      (P : Set (alternatingGroup (Fin 5) × alternatingGroup (Fin 5))) = ⊤ := by
    rw [← P.coe_coe, hP_bot]
    exact Subgroup.normalizer_eq_top_iff.mpr inferInstance
  rw [hnorm_top] at hPM
  exact isCoatom_diagonalAlternatingFinFive.1 (top_unique hPM)

/-- In the non-solvable finite group `alternatingGroup (Fin 5) × alternatingGroup (Fin 5)`, there
exists a non-normal, non-nilpotent maximal subgroup (`diagonalAlternatingFinFive`) that does not
contain the normalizer of any Sylow subgroup. -/
theorem exists_isCoatom_not_normal_not_sylow_normalizer_le :
    ∃ M : Subgroup (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)),
      IsCoatom M ∧ ¬ M.Normal ∧ ¬ Group.IsNilpotent M ∧
        ¬ ∃ (p : ℕ) (_ : Fact p.Prime)
          (P : Sylow p (alternatingGroup (Fin 5) × alternatingGroup (Fin 5))),
          Subgroup.normalizer
            (P : Set (alternatingGroup (Fin 5) × alternatingGroup (Fin 5))) ≤ M :=
  ⟨diagonalAlternatingFinFive, isCoatom_diagonalAlternatingFinFive,
    not_normal_diagonalAlternatingFinFive, not_isNilpotent_diagonalAlternatingFinFive,
    not_exists_sylow_normalizer_le_diagonalAlternatingFinFive⟩

end DiagonalAlternatingFive

end Papers.arxiv_2506_02885
