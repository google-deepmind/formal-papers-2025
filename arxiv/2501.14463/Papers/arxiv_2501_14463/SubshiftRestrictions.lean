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

public import Papers.arxiv_2501_14463.Automorphisms
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Restrictions of Strongly Irreducible Subshifts to Subgroups

This module formalizes the second part of Section 2.4 (Proposition 2.19, lines
625–655) of Barbieri, Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly
irreducible subshift on a group"* (`arXiv:2501.14463`), under standard Lean axioms.

## Main declarations

* Subgroup restriction `resH`, `restrictSubshift X H` (`X|_H`), `resHSub`, `liftFinsetSubgroup`,
  and `spliceH` (`x|_{G \ H} ∨ y`).
* `prop_basic_SI_one`: `X|_H` is strongly irreducible with constant `liftFinsetSubgroup H K` when
  `K ⊆ H`.
* `fixSubgroup_eq_normalCore_restrictSubshift`,
  `map_fixSubgroup_restrictSubshift_eq_iff_normal`, `fixWitnessFinset`,
  `map_fixSubgroup_restrictSubshift_eq_of_witness`, and `not_prop_basic_SI_two_perm3`.
* `mem_iff_forall_resH_leftShift`, `prop_basic_SI_three`, `prop_basic_SI_four`,
  `prop_basic_SI_five`, `extendAutHom`, and `prop_basic_SI_six`.

## Source correspondence

* `main.tex` (`arXiv:2501.14463v1`,
  lines 625–655).

## Formalization Notes

* Proposition 2.19(2) (`main.tex:630,638`) states
  `Fix(X|_H) = Fix(X)` for every subgroup `H ≤ G` with `K ⊆ H`; in line 638 the proof sets
  `y = g⁻¹ x` and evaluates `(h y)(1_G) = x(g h⁻¹)`, conflating `g h⁻¹` with `h⁻¹ g` when `G` is
  non-abelian and `H` is non-normal. `not_prop_basic_SI_two_perm3` exhibits an explicit
  counterexample on `G = Equiv.Perm (Fin 3)` and `H = Subgroup.zpowers (Equiv.swap 0 1)` with
  `K = H`. In general, `Fix_G(X)` is the normal core of `Fix_H(X|_H)` in `G`
  (`fixSubgroup_eq_normalCore_restrictSubshift`), so equality holds if and only if `Fix_H(X|_H)` is
  normal in `G` (`map_fixSubgroup_restrictSubshift_eq_iff_normal`), and in particular whenever `H`
  contains the finite witness set `fixWitnessFinset X K`
  (`map_fixSubgroup_restrictSubshift_eq_of_witness`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

section PureSubgroupOps

variable {A G : Type*} [Group G]

/-- Restriction of `x : G → A` to a subgroup `H : Subgroup G`. -/
@[nolint defsWithUnderscore]
def resH (H : Subgroup G) (x : G → A) : H → A := fun h ↦ x h.1

/-- Definitional expansion of `resH`. -/
theorem resH_def (H : Subgroup G) (x : G → A) : resH H x = fun h ↦ x h.1 := (rfl)

/-- Pointwise evaluation of `resH H x`. -/
@[simp]
theorem resH_apply (H : Subgroup G) (x : G → A) (h : H) : resH H x h = x h.1 := (rfl)

/-- Equivariance of `resH H` with respect to `leftShift h.1` for `h : H`. -/
@[simp]
theorem resH_leftShift_coe (H : Subgroup G) (h : H) (x : G → A) :
    resH H (leftShift h.1 x) = leftShift h (resH H x) := by
  funext t; simp

/-- Preimage of a finite subset `K ⊆ G` under `H.subtype` as a `Finset H`. -/
@[nolint defsWithUnderscore]
noncomputable def liftFinsetSubgroup (H : Subgroup G) (K : Finset G) : Finset H :=
  K.preimage H.subtype H.subtype_injective.injOn

/-- Membership in `liftFinsetSubgroup H K`. -/
@[simp]
theorem mem_liftFinsetSubgroup_iff {H : Subgroup G} {K : Finset G} {h : H} :
    h ∈ liftFinsetSubgroup H K ↔ h.1 ∈ K :=
  Finset.mem_preimage

/-- Splicing `y : H → A` on `H` with `x : G → A` on `G \ H` (`x|_{G \ H} ∨ y`). -/
@[nolint defsWithUnderscore]
noncomputable def spliceH (H : Subgroup G) (x : G → A) (y : H → A) : G → A :=
  fun g ↦ @dite _ (g ∈ H) (Classical.propDecidable _) (fun hg ↦ y ⟨g, hg⟩) (fun _ ↦ x g)

/-- Evaluation of `spliceH H x y` on `g ∈ H`. -/
@[simp]
theorem spliceH_apply_of_mem {H : Subgroup G} (x : G → A) (y : H → A) {g : G} (hg : g ∈ H) :
    spliceH H x y g = y ⟨g, hg⟩ := by
  simp [spliceH, hg]

/-- Evaluation of `spliceH H x y` on `g ∉ H`. -/
@[simp]
theorem spliceH_apply_of_notMem {H : Subgroup G} (x : G → A) (y : H → A) {g : G} (hg : g ∉ H) :
    spliceH H x y g = x g := by
  simp [spliceH, hg]

/-- Restricting `spliceH H x y` to `H` recovers `y`. -/
@[simp]
theorem resH_spliceH (H : Subgroup G) (x : G → A) (y : H → A) :
    resH H (spliceH H x y) = y := by
  funext h; simp [h.2]

end PureSubgroupOps

section SubshiftRestriction

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- Continuity of `resH H`. -/
@[fun_prop]
theorem continuous_resH (H : Subgroup G) : Continuous (resH H : (G → A) → (H → A)) :=
  continuous_pi fun h ↦ continuous_apply h.1

/-- Restricted `H`-subshift `X|_H = {x|_H | x ∈ X}` for compact `T2` alphabet `A`. -/
@[nolint defsWithUnderscore]
def restrictSubshift [CompactSpace A] [T2Space A] (X : MulSubshift A G) (H : Subgroup G) :
    MulSubshift A H where
  carrier := resH H '' (X : Set (G → A))
  isClosed := (X.isClosed.isCompact.image (continuous_resH H)).isClosed
  mapsTo h := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mulShift h.1 x, X.mapsTo h.1 hx, rfl⟩

/-- Membership in `restrictSubshift X H`. -/
@[simp]
theorem mem_restrictSubshift_iff [CompactSpace A] [T2Space A] {X : MulSubshift A G}
    {H : Subgroup G} {y : H → A} :
    y ∈ restrictSubshift X H ↔ ∃ x ∈ X, resH H x = y := Iff.rfl

/-- Canonical continuous restriction map `X → restrictSubshift X H`. -/
@[nolint defsWithUnderscore]
def resHSub [CompactSpace A] [T2Space A] (X : MulSubshift A G) (H : Subgroup G) (x : X) :
    restrictSubshift X H :=
  ⟨resH H x.1, mem_restrictSubshift_iff.mpr ⟨x.1, x.2, rfl⟩⟩

/-- Coercion of `resHSub X H x`. -/
@[simp]
theorem coe_resHSub [CompactSpace A] [T2Space A] (X : MulSubshift A G) (H : Subgroup G) (x : X) :
    ((resHSub X H x : restrictSubshift X H) : H → A) = resH H x.1 := (rfl)

/-- Continuity of `resHSub X H`. -/
@[fun_prop]
theorem continuous_resHSub [CompactSpace A] [T2Space A] (X : MulSubshift A G) (H : Subgroup G) :
    Continuous (resHSub X H) :=
  ((continuous_resH H).comp continuous_subtype_val).subtype_mk _

/-- `restrictSubshift X H` is non-trivial whenever `X` is non-trivial. -/
theorem isNonTrivialSubshift_restrictSubshift [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} (hnt : IsNonTrivialSubshift X) (H : Subgroup G) :
    IsNonTrivialSubshift (restrictSubshift X H) := by
  rw [isNonTrivialSubshift_iff]
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := exists_ne_mem_lang_singleton_of_isNonTrivialSubshift hnt
  obtain ⟨x₁, hx₁, hr₁⟩ := mem_lang_iff.mp hp₁
  obtain ⟨x₂, hx₂, hr₂⟩ := mem_lang_iff.mp hp₂
  refine ⟨resH H x₁, mem_restrictSubshift_iff.mpr ⟨x₁, hx₁, rfl⟩,
    resH H x₂, mem_restrictSubshift_iff.mpr ⟨x₂, hx₂, rfl⟩, fun heq ↦ hne ?_⟩
  have hv₁ : x₁ 1 = p₁ ⟨1, by simp⟩ := by simpa using congrFun hr₁ ⟨1, by simp⟩
  have hv₂ : x₂ 1 = p₂ ⟨1, by simp⟩ := by simpa using congrFun hr₂ ⟨1, by simp⟩
  have h1 : x₁ 1 = x₂ 1 := congrFun heq (1 : H)
  exact hv₁.symm.trans (h1.trans hv₂)

/-- First property of restricted strongly irreducible subshifts: if `X` is strongly irreducible
with constant `K ⊆ H`, then `X|_H` is strongly irreducible with constant `liftFinsetSubgroup H K`.
-/
theorem prop_basic_SI_one [CompactSpace A] [T2Space A] {X : MulSubshift A G} {K : Finset G}
    {H : Subgroup G} (hSI : IsStronglyIrreducibleWith X K) (hKH : (K : Set G) ⊆ H) :
    IsStronglyIrreducibleWith (restrictSubshift X H) (liftFinsetSubgroup H K) := by
  rw [isStronglyIrreducibleWith_iff]
  intro S T hdisj p hp q hq
  let emb : H ↪ G := ⟨H.subtype, H.subtype_injective⟩
  let SG : Finset G := S.map emb
  let TG : Finset G := T.map emb
  have hSTG : ∀ s ∈ SG, ∀ k ∈ K, s * k ∉ TG := by
    intro s hs k hk hm
    rcases Finset.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    rcases Finset.mem_map.mp hm with ⟨t₀, ht₀, hst⟩
    have hkH : k ∈ H := hKH hk
    have heqH : s₀ * ⟨k, hkH⟩ = t₀ := Subtype.ext hst.symm
    exact hdisj s₀ hs₀ ⟨k, hkH⟩ (mem_liftFinsetSubgroup_iff.mpr hk) (heqH ▸ ht₀)
  obtain ⟨y₁, hy₁, rfl⟩ := mem_lang_iff.mp hp
  obtain ⟨x₁, hx₁, rfl⟩ := mem_restrictSubshift_iff.mp hy₁
  obtain ⟨y₂, hy₂, rfl⟩ := mem_lang_iff.mp hq
  obtain ⟨x₂, hx₂, rfl⟩ := mem_restrictSubshift_iff.mp hy₂
  obtain ⟨x, hxX, hxS, hxT⟩ := isStronglyIrreducibleWith_iff.mp hSI SG TG hSTG
    (res SG x₁) (res_mem_lang hx₁ SG) (res TG x₂) (res_mem_lang hx₂ TG)
  refine ⟨resH H x, mem_restrictSubshift_iff.mpr ⟨x, hxX, rfl⟩, funext fun s ↦ ?_,
    funext fun t ↦ ?_⟩
  · simpa [emb] using congrFun hxS ⟨s.1.1, Finset.mem_map_of_mem emb s.2⟩
  · simpa [emb] using congrFun hxT ⟨t.1.1, Finset.mem_map_of_mem emb t.2⟩

/-- `fixSubgroup X` is always contained in `(fixSubgroup (restrictSubshift X H)).map H.subtype`
when `(fixSubgroup X : Set G) ⊆ H`. -/
theorem fixSubgroup_le_map_restrictSubshift [CompactSpace A] [T2Space A] {X : MulSubshift A G}
    {H : Subgroup G} (hfixH : (fixSubgroup X : Set G) ⊆ H) :
    fixSubgroup X ≤ (fixSubgroup (restrictSubshift X H)).map H.subtype := by
  intro g hg
  refine Subgroup.mem_map.mpr ⟨⟨g, hfixH hg⟩, mem_fixSubgroup_iff.mpr ?_, rfl⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_restrictSubshift_iff.mp hy
  rw [← resH_leftShift_coe, mem_fixSubgroup_iff.mp hg x hx]

/-- Normal-core characterization of `fixSubgroup X` via `restrictSubshift X H`: whenever
`(fixSubgroup X : Set G) ⊆ H`, an element `g : G` belongs to `fixSubgroup X` if and only if every
`G`-conjugate of `g` belongs to `(fixSubgroup (restrictSubshift X H)).map H.subtype`. -/
theorem fixSubgroup_eq_normalCore_restrictSubshift [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} {H : Subgroup G} (hfixH : (fixSubgroup X : Set G) ⊆ H) (g : G) :
    g ∈ fixSubgroup X ↔
      ∀ s : G, s * g * s⁻¹ ∈ (fixSubgroup (restrictSubshift X H)).map H.subtype := by
  constructor
  · intro hg s
    have hnorm : (fixSubgroup X).Normal := inferInstance
    exact fixSubgroup_le_map_restrictSubshift hfixH (hnorm.conj_mem g hg s)
  · intro hconj
    rw [mem_fixSubgroup_iff]
    intro x hx
    funext u
    obtain ⟨h, hhfix, hheq⟩ := Subgroup.mem_map.mp (hconj u⁻¹)
    have hux : leftShift u⁻¹ x ∈ X := mem_mulSubshift_leftShift_iff.mpr hx
    have hev := congrFun (mem_fixSubgroup_iff.mp hhfix (resH H (leftShift u⁻¹ x))
      (mem_restrictSubshift_iff.mpr ⟨leftShift u⁻¹ x, hux, rfl⟩)) 1
    simp only [leftShift_apply, resH_apply, OneMemClass.coe_one, mul_one] at hev
    have hinv : (h : G)⁻¹ = u⁻¹ * g⁻¹ * u := by
      have hh' : (h : G) = u⁻¹ * g * u := by simpa using hheq
      rw [hh']
      simp [mul_assoc]
    rw [Subgroup.coe_inv, hinv] at hev
    simpa [mul_assoc] using hev

/-- For a non-trivial strongly irreducible subshift `X` with constant `K ⊆ H`,
`(fixSubgroup (restrictSubshift X H)).map H.subtype = fixSubgroup X` if and only if
`(fixSubgroup (restrictSubshift X H)).map H.subtype` is normal in `G`. -/
theorem map_fixSubgroup_restrictSubshift_eq_iff_normal [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} {K : Finset G} {H : Subgroup G}
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K) (hKH : (K : Set G) ⊆ H) :
    (fixSubgroup (restrictSubshift X H)).map H.subtype = fixSubgroup X ↔
      ((fixSubgroup (restrictSubshift X H)).map H.subtype).Normal := by
  have hfixH : (fixSubgroup X : Set G) ⊆ H := (lem_fix_subset_const hnt hSI).trans hKH
  constructor
  · intro heq
    rw [heq]
    infer_instance
  · intro hnorm
    apply le_antisymm
    · intro g hg
      exact (fixSubgroup_eq_normalCore_restrictSubshift hfixH g).mpr fun s ↦ hnorm.conj_mem g hg s
    · exact fixSubgroup_le_map_restrictSubshift hfixH

/-- Finite witness set separating every element of `K \ fixSubgroup X` from `fixSubgroup X`: for
each `k ∈ K` not in `fixSubgroup X`, picks one group element `g_k` at which `leftShift k` fails to
fix some configuration of `X`. -/
@[nolint defsWithUnderscore]
noncomputable def fixWitnessFinset (X : MulSubshift A G) (K : Finset G) : Finset G := by
  classical
  let bad := K.filter fun k ↦ k ∉ fixSubgroup X
  have hex : ∀ k ∈ bad, ∃ g : G, ∃ x ∈ X, x (k⁻¹ * g) ≠ x g := by
    intro k hk
    have hnot : ¬ ∀ x ∈ X, leftShift k x = x := by
      simpa [mem_fixSubgroup_iff] using (Finset.mem_filter.mp hk).2
    push Not at hnot
    obtain ⟨x, hx, hne⟩ := hnot
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hne
    rw [leftShift_apply] at hg
    exact ⟨g, x, hx, hg⟩
  exact bad.attach.image fun k ↦ (hex k.1 k.2).choose

/-- Whenever `H ≤ G` contains both `K` and the finite witness set `fixWitnessFinset X K`,
`(fixSubgroup (restrictSubshift X H)).map H.subtype = fixSubgroup X` holds unconditionally. -/
theorem map_fixSubgroup_restrictSubshift_eq_of_witness [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} {K : Finset G} {H : Subgroup G}
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K)
    (hKH : (K : Set G) ⊆ H) (hwit : (fixWitnessFinset X K : Set G) ⊆ H) :
    (fixSubgroup (restrictSubshift X H)).map H.subtype = fixSubgroup X := by
  classical
  have hfixH : (fixSubgroup X : Set G) ⊆ H := (lem_fix_subset_const hnt hSI).trans hKH
  apply le_antisymm _ (fixSubgroup_le_map_restrictSubshift hfixH)
  rintro _ ⟨h, hhfix, rfl⟩
  have hntH := isNonTrivialSubshift_restrictSubshift hnt H
  have hSIH := prop_basic_SI_one hSI hKH
  have hhK : h.1 ∈ K :=
    mem_liftFinsetSubgroup_iff.mp (lem_fix_subset_const hntH hSIH hhfix)
  by_contra hhnot
  let bad := K.filter fun k ↦ k ∉ fixSubgroup X
  have hbad : h.1 ∈ bad := Finset.mem_filter.mpr ⟨hhK, hhnot⟩
  have hex : ∀ k ∈ bad, ∃ g : G, ∃ x ∈ X, x (k⁻¹ * g) ≠ x g := by
    intro k hk
    have hnot : ¬ ∀ x ∈ X, leftShift k x = x := by
      simpa [mem_fixSubgroup_iff] using (Finset.mem_filter.mp hk).2
    push Not at hnot
    obtain ⟨x, hx, hne⟩ := hnot
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hne
    rw [leftShift_apply] at hg
    exact ⟨g, x, hx, hg⟩
  let g₀ := (hex h.1 hbad).choose
  obtain ⟨x₀, hx₀, hne₀⟩ := (hex h.1 hbad).choose_spec
  have hg₀_mem : g₀ ∈ fixWitnessFinset X K := by
    dsimp [fixWitnessFinset]
    exact Finset.mem_image.mpr ⟨⟨h.1, hbad⟩, Finset.mem_attach _ _, rfl⟩
  have hg₀H : g₀ ∈ H := hwit hg₀_mem
  have heq := congrFun (mem_fixSubgroup_iff.mp hhfix (resH H x₀)
    (mem_restrictSubshift_iff.mpr ⟨x₀, hx₀, rfl⟩)) ⟨g₀, hg₀H⟩
  simp only [leftShift_apply, resH_apply] at heq
  exact hne₀ heq

/-- Non-abelian counterexample to unqualified equality `Fix(X|_H) = Fix(X)`: on
`G = Equiv.Perm (Fin 3)` with `H = Subgroup.zpowers (Equiv.swap 0 1)` and `K = H`, the subshift of
configurations constant on left cosets of `H` is non-trivial and strongly irreducible with constant
`K ⊆ H`, yet `Fix_H(X|_H) = H` while `Fix_G(X) = ⊥`. -/
theorem not_prop_basic_SI_two_perm3 :
    ∃ (X : MulSubshift Bool (Equiv.Perm (Fin 3))) (K : Finset (Equiv.Perm (Fin 3)))
      (H : Subgroup (Equiv.Perm (Fin 3))),
      IsNonTrivialSubshift X ∧ IsStronglyIrreducibleWith X K ∧
      (K : Set (Equiv.Perm (Fin 3))) ⊆ H ∧
      (fixSubgroup (restrictSubshift X H)).map H.subtype ≠ fixSubgroup X := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers τ
  let K : Finset (Equiv.Perm (Fin 3)) := {1, τ}
  have hτ2 : τ * τ = 1 := Equiv.swap_mul_self 0 1
  have hnpow : ∀ m : ℕ, τ ^ m = 1 ∨ τ ^ m = τ := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rcases ih with hm | hm
      · exact Or.inr (by rw [pow_succ, hm, one_mul])
      · exact Or.inl (by rw [pow_succ, hm, hτ2])
  have hH_mem : ∀ g : Equiv.Perm (Fin 3), g ∈ H ↔ g = 1 ∨ g = τ := by
    intro g
    constructor
    · rintro ⟨n, rfl⟩
      change τ ^ n = 1 ∨ τ ^ n = τ
      cases n with
      | ofNat m => exact hnpow m
      | negSucc m =>
        rw [zpow_negSucc]
        rcases hnpow (m + 1) with hm | hm
        · rw [hm, inv_one]; exact Or.inl rfl
        · rw [hm, inv_eq_of_mul_eq_one_right hτ2]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact H.one_mem
      · exact Subgroup.mem_zpowers τ
  let X : MulSubshift Bool (Equiv.Perm (Fin 3)) :=
    { carrier := {x | ∀ (g : Equiv.Perm (Fin 3)) (h : Equiv.Perm (Fin 3)), h ∈ H → x (g * h) = x g}
      isClosed := by
        have heq : {x : Equiv.Perm (Fin 3) → Bool |
            ∀ g h, h ∈ H → x (g * h) = x g} =
            ⋂ (g : Equiv.Perm (Fin 3)) (h : H), {x | x (g * h.1) = x g} := by
          ext x; simp
        rw [heq]
        exact isClosed_iInter fun g ↦ isClosed_iInter fun h ↦
          isClosed_eq (continuous_apply _) (continuous_apply _)
      mapsTo := fun s x hx g h hh ↦ by
        simp only [Set.mem_ofPred_eq, mulShift_apply] at hx ⊢
        rw [← mul_assoc]
        exact hx (s * g) h hh }
  have hnt : IsNonTrivialSubshift X :=
    isNonTrivialSubshift_iff.mpr
      ⟨fun _ ↦ false, fun _ _ _ ↦ rfl, fun _ ↦ true, fun _ _ _ ↦ rfl,
        fun h ↦ Bool.false_ne_true (congrFun h 1)⟩
  have hKH : (K : Set (Equiv.Perm (Fin 3))) ⊆ H := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact H.one_mem
    · rw [Finset.mem_singleton.mp hg']; exact Subgroup.mem_zpowers τ
  have hKeq : ∀ g : Equiv.Perm (Fin 3), g ∈ K ↔ g ∈ H := fun g ↦ by
    simp [K, hH_mem g]
  have hSI : IsStronglyIrreducibleWith X K := by
    rw [isStronglyIrreducibleWith_iff]
    intro S T hdisj p hp q hq
    obtain ⟨x₁, hx₁, rfl⟩ := mem_lang_iff.mp hp
    obtain ⟨x₂, hx₂, rfl⟩ := mem_lang_iff.mp hq
    let z : Equiv.Perm (Fin 3) → Bool :=
      fun g ↦ if ∃ s ∈ S, s⁻¹ * g ∈ H then x₁ g else x₂ g
    have hzX : z ∈ X := by
      intro g h hh
      dsimp [z]
      have hiff : (∃ s ∈ S, s⁻¹ * (g * h) ∈ H) ↔ (∃ s ∈ S, s⁻¹ * g ∈ H) :=
        ⟨fun ⟨s, hs, hm⟩ ↦ ⟨s, hs, by simpa [mul_assoc] using H.mul_mem hm (H.inv_mem hh)⟩,
         fun ⟨s, hs, hm⟩ ↦ ⟨s, hs, by simpa [mul_assoc] using H.mul_mem hm hh⟩⟩
      by_cases hex : ∃ s ∈ S, s⁻¹ * g ∈ H
      · rw [ite_eq_left (hiff.mpr hex), ite_eq_left hex]; exact hx₁ g h hh
      · rw [ite_eq_right (mt hiff.mp hex), ite_eq_right hex]; exact hx₂ g h hh
    refine ⟨z, hzX, funext fun s ↦ ?_, funext fun t ↦ ?_⟩
    · simp only [res_apply, z]
      exact ite_eq_left ⟨s.1, s.2, by simp [H.one_mem]⟩
    · simp only [res_apply, z]
      refine ite_eq_right ?_
      rintro ⟨s, hs, hmem⟩
      have hk : s⁻¹ * t.1 ∈ K := (hKeq _).mpr hmem
      exact hdisj s hs (s⁻¹ * t.1) hk (by simp [t.2])
  refine ⟨X, K, H, hnt, hSI, hKH, fun heq ↦ ?_⟩
  have hτ_in_map : τ ∈ (fixSubgroup (restrictSubshift X H)).map H.subtype := by
    refine Subgroup.mem_map.mpr ⟨⟨τ, Subgroup.mem_zpowers τ⟩, mem_fixSubgroup_iff.mpr ?_, rfl⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_restrictSubshift_iff.mp hy
    funext t
    simp only [leftShift_apply, resH_apply]
    have h1 := hx 1 (τ⁻¹ * t.1) (H.mul_mem (H.inv_mem (Subgroup.mem_zpowers τ)) t.2)
    have h2 := hx 1 t.1 t.2
    simpa using h1.trans h2.symm
  have hτ_not_fix : τ ∉ fixSubgroup X := by
    intro hτfix
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let x₀ : Equiv.Perm (Fin 3) → Bool := fun g ↦ decide (g⁻¹ * σ ∈ H)
    have hx₀ : x₀ ∈ X := fun g h hh ↦ by
      simp only [x₀, mul_inv_rev, mul_assoc]
      congr 1; apply propext
      exact ⟨fun hm ↦ by simpa [mul_assoc] using H.mul_mem hh hm,
             fun hm ↦ by simpa [mul_assoc] using H.mul_mem (H.inv_mem hh) hm⟩
    have hev := congrFun (mem_fixSubgroup_iff.mp hτfix x₀ hx₀) σ
    simp only [leftShift_apply, x₀, mul_inv_rev, inv_inv] at hev
    have h_rhs : σ⁻¹ * σ ∈ H := by simp [H.one_mem]
    have h_lhs : ¬ (σ⁻¹ * τ * σ ∈ H) := by
      rw [hH_mem]
      decide
    rw [decide_eq_true h_rhs, decide_eq_false h_lhs] at hev
    exact Bool.false_ne_true hev
  exact hτ_not_fix (heq ▸ hτ_in_map)

/-- Coset-local membership characterization for strongly irreducible subshifts with `K ⊆ H`:
`x ∈ X` if and only if `resH H (leftShift g⁻¹ x) ∈ restrictSubshift X H` for every `g : G`. -/
theorem mem_iff_forall_resH_leftShift [CompactSpace A] [T2Space A] {X : MulSubshift A G}
    {K : Finset G} {H : Subgroup G} (hne : (X : Set (G → A)).Nonempty)
    (hSI : IsStronglyIrreducibleWith X K) (hKH : (K : Set G) ⊆ H) {x : G → A} :
    x ∈ X ↔ ∀ g : G, resH H (leftShift g⁻¹ x) ∈ restrictSubshift X H := by
  classical
  refine ⟨fun hx g ↦ mem_restrictSubshift_iff.mpr
    ⟨leftShift g⁻¹ x, mem_mulSubshift_leftShift_iff.mpr hx, rfl⟩, fun hall ↦ ?_⟩
  have hcl : x ∈ closure (X : Set (G → A)) := by
    rw [mem_closure_iff]
    intro W hW hxW
    obtain ⟨F, u, hu, hpi⟩ := isOpen_pi_iff.mp hW x hxW
    let Q : Finset (G ⧸ H) := F.image QuotientGroup.mk
    let U : Q → Finset G := fun q ↦ F.filter fun f ↦ QuotientGroup.mk f = q.1
    have hdisj : IsKDisjoint K U := by
      rw [isKDisjoint_iff]
      intro q₁ q₂ hneQ a ha k hk hmem
      have hq₁ : (a : G ⧸ H) = q₁.1 := (Finset.mem_filter.mp ha).2
      have hq₂ : ((a * k : G) : G ⧸ H) = q₂.1 := (Finset.mem_filter.mp hmem).2
      have hmk : ((a * k : G) : G ⧸ H) = (a : G ⧸ H) :=
        QuotientGroup.eq.mpr (by simpa using hKH hk)
      exact hneQ (Subtype.ext (hq₁.symm.trans (hmk.symm.trans hq₂)))
    have hp : ∀ q : Q, res (U q) x ∈ lang X (U q) := by
      intro q
      let g := Quotient.out q.1
      obtain ⟨y, hyX, hyH⟩ := mem_restrictSubshift_iff.mp (hall g)
      refine mem_lang_iff.mpr
        ⟨leftShift g y, mem_mulSubshift_leftShift_iff.mpr hyX, funext fun a ↦ ?_⟩
      have haq : (a.1 : G ⧸ H) = (g : G ⧸ H) :=
        (Finset.mem_filter.mp a.2).2.trans (Quotient.out_eq q.1).symm
      have hmemH : g⁻¹ * a.1 ∈ H := QuotientGroup.eq.mp haq.symm
      have hv := congrFun hyH ⟨g⁻¹ * a.1, hmemH⟩
      simpa using hv
    obtain ⟨z, hzX, hzU⟩ := lem_k_irreducible_main hSI hne hdisj (fun q ↦ res (U q) x) hp
    refine ⟨z, hpi fun f hf ↦ ?_, hzX⟩
    have hf' : f ∈ F := Finset.mem_coe.mp hf
    let q : Q := ⟨QuotientGroup.mk f, Finset.mem_image_of_mem _ hf'⟩
    have hfU : f ∈ U q := Finset.mem_filter.mpr ⟨hf', rfl⟩
    have hv : z f = x f := by simpa using congrFun (hzU q) ⟨f, hfU⟩
    rw [hv]
    exact (hu f hf).2
  have hclX : closure (X : Set (G → A)) = (X : Set (G → A)) := X.isClosed.closure_eq
  exact SetLike.mem_coe.mp (hclX ▸ hcl)

/-- Third property of restricted strongly irreducible subshifts: `X` is defined by a set of
forbidden patterns whose supports are contained in `H`. -/
theorem prop_basic_SI_three [DiscreteTopology A] [CompactSpace A] [Inhabited A]
    {X : MulSubshift A G} {K : Finset G} {H : Subgroup G}
    (hne : (X : Set (G → A)).Nonempty) (hSI : IsStronglyIrreducibleWith X K)
    (hKH : (K : Set G) ⊆ H) :
    ∃ F₀ : Set (Pattern A G), (∀ p ∈ F₀, (p.support : Set G) ⊆ H) ∧
      X = MulSubshift.ofForbidden F₀ := by
  classical
  let F₀ : Set (Pattern A G) :=
    {p | (p.support : Set G) ⊆ H ∧ ∀ x ∈ X, ¬ p.mulOccursInAt x 1}
  refine ⟨F₀, fun p hp ↦ hp.1, SetLike.coe_injective (Subset.antisymm ?_ ?_)⟩
  · intro x hx
    refine MulSubshift.mem_ofForbidden_iff.mpr fun p hp g hoc ↦ hp.2 (leftShift g⁻¹ x)
      (mem_mulSubshift_leftShift_iff.mpr hx) (Pattern.mulOccursInAt_iff.mpr fun w hw ↦ ?_)
    simpa using Pattern.mulOccursInAt_iff.mp hoc w hw
  · intro x hx
    refine (mem_iff_forall_resH_leftShift hne hSI hKH).mpr fun g ↦ ?_
    have hcl : resH H (leftShift g⁻¹ x) ∈ closure (restrictSubshift X H : Set (H → A)) := by
      rw [mem_closure_iff]
      intro W hW hxW
      obtain ⟨S, u, hu, hpi⟩ := isOpen_pi_iff.mp hW _ hxW
      let emb : H ↪ G := ⟨H.subtype, H.subtype_injective⟩
      let SG : Finset G := S.map emb
      let pat : Pattern A G := Pattern.fromConfig (leftShift g⁻¹ x) SG
      have hsupp : (pat.support : Set G) ⊆ H := by
        rw [Pattern.fromConfig_support]
        intro s hs
        rcases Finset.mem_map.mp hs with ⟨h, _, rfl⟩
        exact h.2
      have hoc : pat.mulOccursInAt x g := Pattern.mulOccursInAt_iff.mpr fun s hs ↦ by
        rw [Pattern.fromConfig_support] at hs
        rw [Pattern.fromConfig_config_of_mem _ _ hs]
        simp
      have hnotF₀ : pat ∉ F₀ := fun hp ↦ MulSubshift.mem_ofForbidden_iff.mp hx pat hp g hoc
      have hexX : ∃ z ∈ X, pat.mulOccursInAt z 1 := by
        by_contra hno
        push Not at hno
        exact hnotF₀ ⟨hsupp, hno⟩
      obtain ⟨z, hzX, hzoc⟩ := hexX
      refine ⟨resH H z, hpi fun s hs ↦ ?_, mem_restrictSubshift_iff.mpr ⟨z, hzX, rfl⟩⟩
      have hsS : s ∈ S := Finset.mem_coe.mp hs
      have hsSG : s.1 ∈ SG := Finset.mem_map_of_mem emb hsS
      have hsSup : s.1 ∈ pat.support := by rwa [Pattern.fromConfig_support]
      have hv := Pattern.mulOccursInAt_iff.mp hzoc s.1 hsSup
      rw [one_mul, Pattern.fromConfig_config_of_mem _ _ hsSG] at hv
      have hu' : resH H (leftShift g⁻¹ x) s ∈ u s := (hu s hs).2
      simp only [resH_apply] at hu' ⊢
      rwa [hv]
    have hclH : closure (restrictSubshift X H : Set (H → A)) =
        (restrictSubshift X H : Set (H → A)) := (restrictSubshift X H).isClosed.closure_eq
    exact SetLike.mem_coe.mp (hclH ▸ hcl)

/-- Fourth property of restricted strongly irreducible subshifts: for any `x ∈ X` and
`y ∈ restrictSubshift X H`, splicing `y` on `H` into `x` on `G \ H` stays in `X`. -/
theorem prop_basic_SI_four [CompactSpace A] [T2Space A] {X : MulSubshift A G} {K : Finset G}
    {H : Subgroup G} (hSI : IsStronglyIrreducibleWith X K) (hKH : (K : Set G) ⊆ H)
    {x : G → A} (hx : x ∈ X) {y : H → A} (hy : y ∈ restrictSubshift X H) :
    spliceH H x y ∈ X := by
  refine (mem_iff_forall_resH_leftShift ⟨x, hx⟩ hSI hKH).mpr fun g ↦ ?_
  by_cases hg : g ∈ H
  · have hgy : leftShift ⟨g, hg⟩⁻¹ y ∈ restrictSubshift X H :=
      mem_mulSubshift_leftShift_iff.mpr hy
    have heq : resH H (leftShift g⁻¹ (spliceH H x y)) = leftShift ⟨g, hg⟩⁻¹ y := by
      funext h
      have hgh : g * h.1 ∈ H := H.mul_mem hg h.2
      simp only [resH_apply, leftShift_apply, inv_inv, spliceH_apply_of_mem x y hgh]
      rfl
    exact heq ▸ hgy
  · have hgx : resH H (leftShift g⁻¹ x) ∈ restrictSubshift X H :=
      mem_restrictSubshift_iff.mpr ⟨leftShift g⁻¹ x, mem_mulSubshift_leftShift_iff.mpr hx, rfl⟩
    have heq : resH H (leftShift g⁻¹ (spliceH H x y)) = resH H (leftShift g⁻¹ x) := by
      funext h
      have hnot : g * h.1 ∉ H := fun hm ↦ hg (by simpa using H.mul_mem hm (H.inv_mem h.2))
      simp [hnot]
    exact heq ▸ hgx

/-- Fifth property of restricted strongly irreducible subshifts: `X` satisfies the strong TMP if
and only if `restrictSubshift X H` satisfies the strong TMP. -/
theorem prop_basic_SI_five [CompactSpace A] [T2Space A] {X : MulSubshift A G} {K : Finset G}
    {H : Subgroup G} (hne : (X : Set (G → A)).Nonempty)
    (hSI : IsStronglyIrreducibleWith X K) (hKH : (K : Set G) ⊆ H) :
    HasStrongTMP X ↔ HasStrongTMP (restrictSubshift X H) := by
  classical
  let emb : H ↪ G := ⟨H.subtype, H.subtype_injective⟩
  rw [hasStrongTMP_iff, hasStrongTMP_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨liftFinsetSubgroup H M, ?_⟩
    rw [hasStrongTMPWith_def]
    intro F y₁ y₂ hy₁ hy₂ hpt
    obtain ⟨w, hw⟩ := hne
    have hx₁ : spliceH H w y₁ ∈ X := prop_basic_SI_four hSI hKH hw hy₁
    have hx₂ : spliceH H w y₂ ∈ X := prop_basic_SI_four hSI hKH hw hy₂
    let FG : Finset G := F.map emb
    have hsp : splice FG (spliceH H w y₁) (spliceH H w y₂) ∈ X := by
      rw [hasStrongTMPWith_def] at hM
      refine hM FG hx₁ hx₂ fun g ⟨f, hf, m, hm, hfm⟩ hgnot ↦ ?_
      by_cases hgH : g ∈ H
      · rcases Finset.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
        have hmH : m ∈ H := by
          have : f₀.1⁻¹ * g ∈ H := H.mul_mem (H.inv_mem f₀.2) hgH
          simpa [emb, ← hfm] using this
        have hgnotF : (⟨g, hgH⟩ : H) ∉ F := fun hmem ↦ hgnot (Finset.mem_map_of_mem emb hmem)
        have heq := hpt ⟨g, hgH⟩ ⟨f₀, hf₀, ⟨m, hmH⟩, mem_liftFinsetSubgroup_iff.mpr hm,
          Subtype.ext hfm⟩ hgnotF
        simp [hgH, heq]
      · simp [hgH]
    have hres : resH H (splice FG (spliceH H w y₁) (spliceH H w y₂)) = splice F y₁ y₂ := by
      funext h
      by_cases hh : h ∈ F
      · have hhG : h.1 ∈ FG := Finset.mem_map_of_mem emb hh
        simp [hh, hhG, h.2]
      · have hhG : h.1 ∉ FG := fun hm ↦ by
          rcases Finset.mem_map.mp hm with ⟨h', hh', heq⟩
          exact hh (Subtype.ext heq ▸ hh')
        simp [hh, hhG, h.2]
    exact hres ▸ mem_restrictSubshift_iff.mpr ⟨_, hsp, rfl⟩
  · rintro ⟨M, hM⟩
    refine ⟨M.map emb, ?_⟩
    rw [hasStrongTMPWith_def]
    intro F x y hx hy hpt
    refine (mem_iff_forall_resH_leftShift hne hSI hKH).mpr fun g ↦ ?_
    let Fg : Finset H := liftFinsetSubgroup H ((g⁻¹ : G) • F)
    have hmem_Fg : ∀ h : H, h ∈ Fg ↔ g * h.1 ∈ F := fun h ↦ by
      rw [mem_liftFinsetSubgroup_iff]
      constructor
      · intro hm
        rcases Finset.mem_smul_finset.mp hm with ⟨f, hf, hgf⟩
        rw [smul_eq_mul] at hgf
        have heq : g * h.1 = f := by simp [← hgf]
        exact heq ▸ hf
      · intro hf
        exact Finset.mem_smul_finset.mpr ⟨g * h.1, hf, by simp [smul_eq_mul]⟩
    have hxg : resH H (leftShift g⁻¹ x) ∈ restrictSubshift X H :=
      mem_restrictSubshift_iff.mpr ⟨_, mem_mulSubshift_leftShift_iff.mpr hx, rfl⟩
    have hyg : resH H (leftShift g⁻¹ y) ∈ restrictSubshift X H :=
      mem_restrictSubshift_iff.mpr ⟨_, mem_mulSubshift_leftShift_iff.mpr hy, rfl⟩
    have hspH : splice Fg (resH H (leftShift g⁻¹ x)) (resH H (leftShift g⁻¹ y)) ∈
        restrictSubshift X H := by
      rw [hasStrongTMPWith_def] at hM
      refine hM Fg hxg hyg fun h ⟨f₀, hf₀, m, hm, hfm⟩ hhnot ↦ ?_
      have hfF : g * f₀.1 ∈ F := (hmem_Fg f₀).mp hf₀
      have hmM : m.1 ∈ M.map emb := Finset.mem_map_of_mem emb hm
      have hgnot : g * h.1 ∉ F := mt (hmem_Fg h).mpr hhnot
      have hmul : (g * f₀.1) * m.1 = g * h.1 := by
        have := congrArg Subtype.val hfm
        simpa [mul_assoc] using congrArg (g * ·) this
      simpa using hpt (g * h.1) ⟨g * f₀.1, hfF, m.1, hmM, hmul⟩ hgnot
    have heq : resH H (leftShift g⁻¹ (splice F x y)) =
        splice Fg (resH H (leftShift g⁻¹ x)) (resH H (leftShift g⁻¹ y)) := by
      funext h
      by_cases hh : h ∈ Fg
      · have hhF : g * h.1 ∈ F := (hmem_Fg h).mp hh
        simp [hh, hhF]
      · have hhF : g * h.1 ∉ F := mt (hmem_Fg h).mpr hh
        simp [hh, hhF]
    exact heq ▸ hspH

private def extendAutRaw [CompactSpace A] [T2Space A] (X : MulSubshift A G) (H : Subgroup G)
    (φ : AutSubshift (restrictSubshift X H)) (x : X) : G → A :=
  fun g ↦ (φ.1 (resHSub X H (restrictLeftShift X g⁻¹ x))).1 1

private theorem extendAutRaw_one [CompactSpace A] [T2Space A] (X : MulSubshift A G)
    (H : Subgroup G) (x : X) : extendAutRaw X H 1 x = x.1 := by
  funext g
  simp [extendAutRaw]

private theorem resH_leftShift_extendAutRaw [CompactSpace A] [T2Space A] (X : MulSubshift A G)
    (H : Subgroup G) (φ : AutSubshift (restrictSubshift X H)) (x : X) (g : G) :
    resH H (leftShift g⁻¹ (extendAutRaw X H φ x)) =
      (φ.1 (resHSub X H (restrictLeftShift X g⁻¹ x))).1 := by
  funext h
  simp only [resH_apply, leftShift_apply, inv_inv, extendAutRaw]
  have hsub : resHSub X H (restrictLeftShift X (g * h.1)⁻¹ x) =
      restrictLeftShift (restrictSubshift X H) h⁻¹ (resHSub X H (restrictLeftShift X g⁻¹ x)) := by
    apply Subtype.ext; funext t
    simp [mul_assoc]
  rw [hsub, φ.map_restrictLeftShift]
  simp

private theorem extendAutRaw_comp [CompactSpace A] [T2Space A] (X : MulSubshift A G)
    (H : Subgroup G) (ψ₁ ψ₂ : AutSubshift (restrictSubshift X H)) (x : X)
    (hx₂ : extendAutRaw X H ψ₂ x ∈ X) :
    extendAutRaw X H ψ₁ ⟨extendAutRaw X H ψ₂ x, hx₂⟩ = extendAutRaw X H (ψ₁ * ψ₂) x := by
  funext g
  dsimp [extendAutRaw]
  have hres : resHSub X H (restrictLeftShift X g⁻¹ ⟨extendAutRaw X H ψ₂ x, hx₂⟩) =
      ψ₂.1 (resHSub X H (restrictLeftShift X g⁻¹ x)) := by
    apply Subtype.ext
    rw [coe_resHSub, coe_restrictLeftShift]
    exact resH_leftShift_extendAutRaw X H ψ₂ x g
  rw [hres]

/-- Canonical injective group homomorphism extending automorphisms of `restrictSubshift X H` to
automorphisms of `X` when `X` is strongly irreducible with constant `K ⊆ H`. -/
@[nolint defsWithUnderscore]
def extendAutHom [CompactSpace A] [T2Space A] {X : MulSubshift A G} {K : Finset G}
    {H : Subgroup G} (hne : (X : Set (G → A)).Nonempty)
    (hSI : IsStronglyIrreducibleWith X K) (hKH : (K : Set G) ⊆ H) :
    AutSubshift (restrictSubshift X H) →* AutSubshift X where
  toFun φ :=
    let toX : X → X := fun x ↦
      ⟨extendAutRaw X H φ x, (mem_iff_forall_resH_leftShift hne hSI hKH).mpr fun g ↦ by
        rw [resH_leftShift_extendAutRaw]
        exact (φ.1 (resHSub X H (restrictLeftShift X g⁻¹ x))).2⟩
    let invX : X → X := fun x ↦
      ⟨extendAutRaw X H φ⁻¹ x, (mem_iff_forall_resH_leftShift hne hSI hKH).mpr fun g ↦ by
        rw [resH_leftShift_extendAutRaw]
        exact ((φ⁻¹).1 (resHSub X H (restrictLeftShift X g⁻¹ x))).2⟩
    have hcont : ∀ ψ : AutSubshift (restrictSubshift X H),
        Continuous (fun x : X ↦ extendAutRaw X H ψ x) := fun ψ ↦
      continuous_pi fun g ↦
        (continuous_apply (1 : H)).comp
          (continuous_subtype_val.comp
            (ψ.1.continuous.comp ((continuous_resHSub X H).comp
              (continuous_restrictLeftShift X g⁻¹))))
    AutSubshift.mkOfHomeomorph
      { toFun := toX
        invFun := invX
        left_inv := fun x ↦ Subtype.ext (by
          dsimp [toX, invX]
          rw [extendAutRaw_comp X H φ⁻¹ φ x (toX x).2, inv_mul_cancel, extendAutRaw_one])
        right_inv := fun x ↦ Subtype.ext (by
          dsimp [toX, invX]
          rw [extendAutRaw_comp X H φ φ⁻¹ x (invX x).2, mul_inv_cancel, extendAutRaw_one])
        continuous_toFun := (hcont φ).subtype_mk _
        continuous_invFun := (hcont φ⁻¹).subtype_mk _ }
      (fun s x ↦ Subtype.ext (by
        change extendAutRaw X H φ (restrictLeftShift X s x) =
          (restrictLeftShift X s (toX x) : G → A)
        rw [coe_restrictLeftShift]
        funext g
        simp only [leftShift_apply, toX, extendAutRaw]
        rw [← restrictLeftShift_mul, mul_inv_rev, inv_inv]))
  map_one' := AutSubshift.ext fun x ↦ Subtype.ext (by simp [extendAutRaw_one])
  map_mul' φ₁ φ₂ := AutSubshift.ext fun x ↦ Subtype.ext (by
    simp only [AutSubshift.mul_apply, AutSubshift.coe_mkOfHomeomorph]
    exact (extendAutRaw_comp X H φ₁ φ₂ x _).symm)

/-- Sixth property of restricted strongly irreducible subshifts: `Aut(X|_H)` embeds into `Aut(X)`
via `extendAutHom`. -/
theorem prop_basic_SI_six [CompactSpace A] [T2Space A] {X : MulSubshift A G} {K : Finset G}
    {H : Subgroup G} (hne : (X : Set (G → A)).Nonempty)
    (hSI : IsStronglyIrreducibleWith X K) (hKH : (K : Set G) ⊆ H) :
    Function.Injective (extendAutHom hne hSI hKH) := by
  intro φ₁ φ₂ heq
  ext y h
  obtain ⟨x, hx, hyx⟩ := mem_restrictSubshift_iff.mp y.2
  have hy_eq : y = resHSub X H ⟨x, hx⟩ := Subtype.ext hyx.symm
  subst hy_eq
  have hgx : ((extendAutHom hne hSI hKH φ₁).1 ⟨x, hx⟩ : G → A) =
      ((extendAutHom hne hSI hKH φ₂).1 ⟨x, hx⟩ : G → A) := by
    rw [heq]
  simp only [extendAutHom, MonoidHom.coe_mk, OneHom.coe_mk,
    AutSubshift.coe_mkOfHomeomorph] at hgx
  have hres := congrArg (fun z ↦ resH H (leftShift (1 : G)⁻¹ z)) hgx
  dsimp at hres
  rw [resH_leftShift_extendAutRaw X H φ₁ ⟨x, hx⟩ 1,
    resH_leftShift_extendAutRaw X H φ₂ ⟨x, hx⟩ 1] at hres
  have hres' : (φ₁.1 (resHSub X H ⟨x, hx⟩)).1 = (φ₂.1 (resHSub X H ⟨x, hx⟩)).1 := by
    simpa using hres
  exact congrFun hres' h

end SubshiftRestriction

end Papers.arxiv_2501_14463
