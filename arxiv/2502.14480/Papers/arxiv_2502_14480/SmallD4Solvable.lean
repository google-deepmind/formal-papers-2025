module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki, "Groups with 5 nontrivial
   conjugacy classes of non self-normalizing subgroups are solvable", arXiv:2502.14480,
   https://arxiv.org/abs/2502.14480, DOI: https://doi.org/10.1007/s00025-025-02560-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.FiniteSimpleGroup.ZStarQuaternion
import PaperLib.GroupTheory.LatticeNormalReflection.ClassCountBounds
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.PGroup.LowExponentDerived
import PaperLib.GroupTheory.PGroup.MaximalClass
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2502_14480.Basic
import Papers.arxiv_2502_14480.SubgroupOrbitBounds
import Papers.arxiv_2502_14480.SmallD4MultiPrime
import Papers.arxiv_2502_14480.SmallSolvable

/-!
# Classification of Solvable Groups in $\mathcal{D}_4$

Formalizes Bullet 4 of Proposition `Prop:D_{0-4}` (`main.tex`,
line 128) directly under standard Lean axioms.

## Main declarations

- `prop_D_eq_four_isSolvable_derivedLength_or_sl2`: every finite solvable group $G$ with
  $|\mathcal{D}(G)| = 4$ satisfies $\mathrm{dl}(G) \le 2$ or $G \cong \mathrm{SL}_2(\mathbb{F}_3)$.

## Source correspondence

- `main.tex`, line 128 (`Prop:D_{0-4}`, bullet 4):
  `prop_D_eq_four_isSolvable_derivedLength_or_sl2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14480

open scoped MatrixGroups Pointwise

private lemma card_ne {G : Type*} [Group G] {A B : Subgroup G} (h : Nat.card A ≠ Nat.card B) :
    A ≠ B := fun e ↦ h (congrArg (fun K : Subgroup G ↦ Nat.card K) e)

private lemma pow_ne_pow {p a b : ℕ} (hp : p.Prime) (hab : a ≠ b) : p ^ a ≠ p ^ b :=
  (Nat.pow_right_injective hp.one_lt).ne hab

private lemma card_conj {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Nat.card (MulAut.conj g • H : Subgroup G) = Nat.card H :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

/-! ### 1. Identification of $Q_8 \rtimes C_3$ with $\mathrm{SL}_2(\mathbb{F}_3)$ -/

private noncomputable def q8Hom : QuaternionGroup 2 →* QuaternionGroup 2 :=
  QuaternionGroup.liftHom (c := .xa 0) (x := .a 1 * .xa 0) (by decide) (by decide) (by decide)

private lemma q8Hom_cube : ∀ q : QuaternionGroup 2, q8Hom (q8Hom (q8Hom q)) = q :=
  DFunLike.congr_fun <| QuaternionGroup.hom_ext (φ := q8Hom.comp (q8Hom.comp q8Hom))
    (ψ := MonoidHom.id _)
    (by change q8Hom (q8Hom (q8Hom (.a 1))) = .a 1; dsimp only [q8Hom]
        simp only [QuaternionGroup.liftHom_a_one, QuaternionGroup.liftHom_xa_zero, map_mul]; decide)
    (by change q8Hom (q8Hom (q8Hom (.xa 0))) = .xa 0; dsimp only [q8Hom]
        simp only [QuaternionGroup.liftHom_xa_zero, map_mul, QuaternionGroup.liftHom_a_one]; decide)

private noncomputable def zmod3Hom {M : Type*} [Monoid M] (x : M) (hx : x ^ 3 = 1) :
    Multiplicative (ZMod 3) →* M where
  toFun g := x ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hm (m : ℕ) : x ^ (m % 3) = x ^ m := by
      conv_rhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, hx, one_pow, one_mul]
    change x ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val =
      x ^ (Multiplicative.toAdd g₁).val * x ^ (Multiplicative.toAdd g₂).val
    rw [ZMod.val_add, hm, pow_add]

private noncomputable def q8Action : Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2) :=
  zmod3Hom ⟨⟨q8Hom, fun q ↦ q8Hom (q8Hom q), q8Hom_cube, q8Hom_cube⟩, q8Hom.map_mul⟩ <|
    MulEquiv.ext fun q ↦ by
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]; exact q8Hom_cube q

private lemma mulEquiv_semidirect_of_quaternion {H : Type*} [Group H] [Finite H]
    (hH24 : Nat.card H = 24) (u : H) (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) {i₀ j₀ : H}
    (hi4 : orderOf i₀ = 4) (hj2 : j₀ ^ 2 = i₀ ^ 2) (hji : j₀ * i₀ * j₀⁻¹ = i₀⁻¹)
    (hj_not : j₀ ∉ Subgroup.zpowers i₀) (hui : u * i₀ * u⁻¹ = j₀) (huj : u * j₀ * u⁻¹ = i₀ * j₀) :
    Nonempty (QuaternionGroup 2 ⋊[q8Action] Multiplicative (ZMod 3) ≃* H) := by
  have hc4 : i₀ ^ (2 * 2) = 1 := by simpa [hi4] using pow_orderOf_eq_one i₀
  let φN := QuaternionGroup.liftHom hc4 hj2 hji
  have hφN_inj := QuaternionGroup.liftHom_injective hi4 hj2 hji hj_not; let fg := zmod3Hom u hu3
  have hφa : φN (.a 1) = i₀ := QuaternionGroup.liftHom_a_one hc4 hj2 hji
  have hφxa : φN (.xa 0) = j₀ := QuaternionGroup.liftHom_xa_zero hc4 hj2 hji
  have hstep : ∀ q : QuaternionGroup 2, φN (q8Hom q) = u * φN q * u⁻¹ :=
    DFunLike.congr_fun <| QuaternionGroup.hom_ext (φ := φN.comp q8Hom)
      (ψ := (MulAut.conj u).toMonoidHom.comp φN)
      (by change φN (q8Hom (.a 1)) = u * φN (.a 1) * u⁻¹; dsimp only [q8Hom]
          rw [QuaternionGroup.liftHom_a_one, hφa, hφxa, hui])
      (by change φN (q8Hom (.xa 0)) = u * φN (.xa 0) * u⁻¹; dsimp only [q8Hom]
          rw [QuaternionGroup.liftHom_xa_zero, map_mul, hφa, hφxa, huj])
  have hcompat (g : Multiplicative (ZMod 3)) :
      φN.comp (q8Action g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp φN := by
    obtain ⟨k, rfl⟩ : ∃ k : ZMod 3, Multiplicative.ofAdd k = g := ⟨Multiplicative.toAdd g, rfl⟩
    ext q; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change φN (((q8Action (Multiplicative.ofAdd 1)) ^ k.val) q) = u ^ k.val * φN q * (u ^ k.val)⁻¹
    induction k.val with
    | zero => simp
    | succ n ih => rw [pow_succ', MulAut.mul_apply]; change φN (q8Hom _) = _; rw [hstep, ih]; group
  let ψ := SemidirectProduct.lift φN fg hcompat
  have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_one ψ).mpr fun ⟨q, g⟩ hqg ↦ by
    obtain ⟨k, rfl⟩ : ∃ k : ZMod 3, Multiplicative.ofAdd k = g := ⟨Multiplicative.toAdd g, rfl⟩
    have h1 : φN q * u ^ k.val = 1 := hqg
    have hq4 : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide
    have hum4 : (u ^ k.val) ^ 4 = 1 := by
      rw [eq_inv_of_mul_eq_one_right h1, ← map_inv, ← map_pow, hq4 q⁻¹, map_one]
    have hum1 : u ^ k.val = 1 := by
      rw [show u ^ k.val = (u ^ k.val) ^ 4 * ((u ^ k.val) ^ 3)⁻¹ by group, hum4, ← pow_mul,
        mul_comm k.val 3, pow_mul, hu3, one_pow, inv_one, mul_one]
    have hk0 : k = 0 := by
      rcases Nat.lt_trichotomy k.val 1 with h | h | h
      · exact (ZMod.val_eq_zero k).mp (Nat.lt_one_iff.mp h)
      · exact absurd (by simpa [h] using hum1) hu1
      · have h2 : k.val = 2 := by have := ZMod.val_lt k; omega
        exact absurd (by rw [show u = u ^ 3 * (u ^ 2)⁻¹ by group, hu3, ← h2, hum1]; simp) hu1
    subst hk0; exact SemidirectProduct.ext
      (hφN_inj ((by simpa using h1 : φN q = 1).trans (map_one φN).symm)) rfl
  have _ : Finite (QuaternionGroup 2 ⋊[q8Action] Multiplicative (ZMod 3)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have _ := Fintype.ofFinite (QuaternionGroup 2 ⋊[q8Action] Multiplicative (ZMod 3))
  have _ := Fintype.ofFinite H
  exact ⟨MulEquiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr
    ⟨hψ_inj, by simp only [← Nat.card_eq_fintype_card, Nat.card_congr SemidirectProduct.equivProd,
      Nat.card_prod, QuaternionGroup.nat_card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, hH24]⟩)⟩

private lemma sl3_iso_semidirect :
    Nonempty (QuaternionGroup 2 ⋊[q8Action] Multiplicative (ZMod 3) ≃* SL(2, ZMod 3)) := by
  let i₀ : SL(2, ZMod 3) :=
    ⟨Matrix.of ![![0, 2], ![1, 0]], by rw [Matrix.det_fin_two]; decide⟩
  let j₀ : SL(2, ZMod 3) :=
    ⟨Matrix.of ![![1, 1], ![1, 2]], by rw [Matrix.det_fin_two]; decide⟩
  let u : SL(2, ZMod 3) :=
    ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; decide⟩
  have h24 : Nat.card SL(2, ZMod 3) = 24 := by
    rw [Matrix.SpecialLinearGroup.natCard_fin_two (ZMod 3), Nat.card_zmod]; decide
  have hi4 : orderOf i₀ = 4 := (orderOf_eq_iff (by decide)).mpr ⟨Subtype.ext (by decide),
    fun m _ _ ↦ by interval_cases m <;> exact fun e ↦ absurd (congrArg Subtype.val e) (by decide)⟩
  have hconj {x y z : SL(2, ZMod 3)} (h : x * y = z * x) : x * y * x⁻¹ = z :=
    mul_inv_eq_iff_eq_mul.mpr h
  have hi3 : i₀⁻¹ = i₀ * i₀ * i₀ := inv_eq_of_mul_eq_one_right (Subtype.ext (by decide))
  refine mulEquiv_semidirect_of_quaternion (i₀ := i₀) (j₀ := j₀) h24 u (Subtype.ext (by decide))
    (fun e ↦ (by decide : Matrix.of ![![(1 : ZMod 3), 1], ![0, 1]] ≠ 1)
      (congrArg Subtype.val e))
    hi4 (Subtype.ext (by decide)) (hconj (Subtype.ext (by rw [hi3]; decide)))
    (fun ⟨k, hk⟩ ↦ (by decide : Matrix.of ![![(1 : ZMod 3), 1], ![1, 2]] *
        Matrix.of ![![0, 2], ![1, 0]] ≠
        Matrix.of ![![0, 2], ![1, 0]] * Matrix.of ![![1, 1], ![1, 2]]) <| by
      dsimp only at hk; have hc := (Commute.zpow_left (Commute.refl i₀) k).eq
      rw [hk] at hc; exact congrArg Subtype.val hc)
    (hconj (Subtype.ext (by decide))) (hconj (Subtype.ext (by decide)))

/-! ### 2. Prime-Power Commutator Subgroup -/

private lemma p4_two_same_card_contradiction {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    (hIn : Group.nonSelfNormalizingClassCountIn N ≤ 3) {p : ℕ} (k : ℕ) (hp : p.Prime)
    (hNp4 : Nat.card N = p ^ 4) {A B : Subgroup G}
    (hA : A ∈ Group.nonSelfNormalizingSubgroupsIn N)
    (hB : B ∈ Group.nonSelfNormalizingSubgroupsIn N) (hAc : Nat.card A = p ^ k)
    (hBc : Nat.card B = p ^ k) (hAB : B ∉ MulAction.orbit (ConjAct G) A) : False := by
  have _ : Fact p.Prime := ⟨hp⟩; have _ := (IsPGroup.of_card hNp4).isNilpotent
  have hget (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
      ∃ F ∈ Group.nonSelfNormalizingSubgroupsIn N, Nat.card F = p ^ j :=
    let ⟨F₀, _, hFc⟩ := exists_pgroup_sub_card hNp4 (by omega : j ≤ 4)
    ⟨F₀.map N.subtype, nsnIn_map_of_nilp F₀ (hFc ▸ one_lt_pow₀ hp.one_lt (by omega))
      (hFc ▸ hNp4 ▸ Nat.pow_lt_pow_right hp.one_lt (by omega)), by rwa [Subgroup.card_subtype]⟩
  set a := if k = 1 then 2 else 1; set b := if k = 3 then 2 else 3
  have ha : 1 ≤ a ∧ a ≤ 3 ∧ a ≠ k := by dsimp [a]; split_ifs <;> omega
  have hb : 1 ≤ b ∧ b ≤ 3 ∧ b ≠ k ∧ a ≠ b := by dsimp [a, b]; split_ifs <;> omega
  obtain ⟨C, hC, hCc⟩ := hget a ha.1 ha.2.1; obtain ⟨D, hD', hDc⟩ := hget b hb.1 hb.2.1
  exact four_in_normal_of_pairs hIn hA hB hC hD' hAB
    (not_orb_card (by rw [hCc, hDc]; exact pow_ne_pow hp hb.2.2.2))
    (by rw [hAc, hCc]; exact pow_ne_pow hp ha.2.2.symm)
    (by rw [hAc, hDc]; exact pow_ne_pow hp hb.2.2.1.symm)
    (by rw [hBc, hCc]; exact pow_ne_pow hp ha.2.2.symm)
    (by rw [hBc, hDc]; exact pow_ne_pow hp hb.2.2.1.symm)

private lemma prime_pow_four {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 4)
    (hIn : Group.nonSelfNormalizingClassCountIn (_root_.commutator G) ≤ 3)
    (hbot : _root_.commutator G ≠ ⊥) (htop : _root_.commutator G ≠ ⊤)
    (hnonab : ¬ IsMulCommutative (_root_.commutator G))
    {p : ℕ} (hp : p.Prime) (hp4 : Nat.card (_root_.commutator G) = p ^ 4) : False := by
  classical
  let N := _root_.commutator G; change Nat.card N = p ^ 4 at hp4
  change Group.nonSelfNormalizingClassCountIn N ≤ 3 at hIn
  have _ : Fact p.Prime := ⟨hp⟩; have h1lt : 1 < p := hp.one_lt
  have _ : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (hp4 ▸ one_lt_pow₀ h1lt (by decide))
  have hP := IsPGroup.of_card hp4; have _ := hP.isNilpotent
  let Z := Subgroup.center N; let ZG := Z.map N.subtype
  have hZ_norm : ZG.Normal := center_map_normal
  have hp_lt4 : p < p ^ 4 := by simpa using Nat.pow_lt_pow_right h1lt (by decide : 1 < 4)
  by_cases hZ_cyc : IsCyclic Z
  · obtain ⟨Z₀, hZ₀_le, _, hZ₀_c⟩ := hP.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
    have _ : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (hZ₀_c ▸ h1lt)
      (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (hZ₀_le.trans inf_le_right))))
    obtain ⟨Z₁₀, hZ₁₀_c, hZ₁₀_u⟩ :=
      (IsPGroup.existsUnique_subgroup_card_eq_prime_iff (hP.to_subgroup Z)).mpr (Or.inl hZ_cyc)
    let fZ := N.subtype.comp Z.subtype; let Z₁ := Z₁₀.map fZ
    have hfZ : Function.Injective fZ := N.subtype_injective.comp Z.subtype_injective
    have hZ₁_leZ : Z₁ ≤ ZG := by
      change Z₁₀.map (N.subtype.comp Z.subtype) ≤ Z.map N.subtype
      rw [← Subgroup.map_map]; exact Subgroup.map_mono (Subgroup.map_subtype_le _)
    have hZ₁_c : Nat.card Z₁ = p := (Subgroup.card_map_of_injective hfZ).trans hZ₁₀_c
    have hZ₁_norm : Z₁.Normal := ⟨fun z hz g ↦ by
      let C := (MulAut.conj g • Z₁).comap fZ
      have hCm : C.map fZ = MulAut.conj g • Z₁ := Subgroup.map_comap_eq_self fun w hw ↦
        let ⟨a, ha, hae⟩ := Subgroup.mem_map.mp (conj_smul_le_normal hZ₁_leZ g hw); ⟨⟨a, ha⟩, hae⟩
      have hCc : Nat.card C = p := by
        rw [← Subgroup.card_map_of_injective (f := fZ) hfZ, hCm, card_conj, hZ₁_c]
      exact (hCm ▸ hZ₁₀_u C hCc ▸ rfl : MulAut.conj g • Z₁ = Z₁) ▸
        Subgroup.smul_mem_pointwise_smul z (ConjAct.toConjAct g) Z₁ hz⟩
    by_cases huniq : ∀ X₀ : Subgroup N, Nat.card X₀ = p → X₀.map N.subtype = Z₁
    · by_cases hp2 : p = 2
      · subst hp2; have h16 : Nat.card N = 16 := by rw [hp4]; decide
        have h2u (x y : N) (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y :=
          Group.eq_of_mem_zpowers_orderOf_two hy ((Subgroup.map_injective N.subtype_injective
            ((huniq _ (by rw [Nat.card_zpowers, hx])).trans
              (huniq _ (by rw [Nat.card_zpowers, hy])).symm)) ▸ Subgroup.mem_zpowers x)
            fun h1 ↦ by rw [h1, orderOf_one] at hx; omega
        rcases PraegerSocle.isCyclic_or_quaternion_of_unique_involution hP h2u with
          hcyc | ⟨m, _, ⟨e⟩⟩
        · exact hnonab hcyc.isMulCommutative
        · have hm3 : m = 3 := by
            have hc : 4 * 2 ^ (m - 1) = 16 := by
              rw [← QuaternionGroup.nat_card, Nat.card_congr e.toEquiv, h16]
            have := Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ (m - 1) = 2 ^ 2)
            omega
          subst hm3
          let K₁ := Subgroup.zpowers (.a 1 : QuaternionGroup 4)
          let K₂ := QuaternionGroup.dicyclicSubgroup 4 2 0
          have hK₁_c : Nat.card K₁ = 8 := by
            dsimp only [K₁]
            rw [← QuaternionGroup.quaternionRotations_eq_zpowers_a_one,
              QuaternionGroup.card_quaternionRotations]
          have hK₂_c : Nat.card K₂ = 8 :=
            QuaternionGroup.natCard_dicyclicSubgroup (by decide) (by decide) 0
          have hK₂_nc : ¬ IsCyclic K₂ := fun _ ↦ by
            have := (QuaternionGroup.isCyclic_iff (n := 2)).mp (isCyclic_of_surjective _
              (QuaternionGroup.dicyclicSubgroupMulEquiv (n := 4) (d := 2)
                (by decide) (by decide) 0).surjective)
            omega
          let f := N.subtype.comp e.toMonoidHom; have hf := N.subtype_injective.comp e.injective
          have hM₁_c : Nat.card (K₁.map f) = 8 := (Subgroup.card_map_of_injective hf).trans hK₁_c
          have hM₂_c : Nat.card (K₂.map f) = 8 := (Subgroup.card_map_of_injective hf).trans hK₂_c
          exact p4_two_same_card_contradiction hIn 3 Nat.prime_two h16
            (nsnIn_of_nilp_card (H := K₁.map f) (fun _ ⟨a, _, ha⟩ ↦ ha ▸ (e a).2)
              (by rw [hM₁_c]; decide) (by rw [hM₁_c, h16]; decide))
            (nsnIn_of_nilp_card (H := K₂.map f) (fun _ ⟨a, _, ha⟩ ↦ ha ▸ (e a).2)
              (by rw [hM₂_c]; decide) (by rw [hM₂_c, h16]; decide))
            (hM₁_c.trans (by decide)) (hM₂_c.trans (by decide))
            (not_orb_cyc (isCyclic_of_surjective _ (K₁.equivMapOfInjective f hf).surjective)
              fun h ↦ hK₂_nc (isCyclic_of_surjective _
                (K₂.equivMapOfInjective f hf).symm.surjective))
      · exact hnonab (isCyclic_of_odd_isPGroup_of_unique_orderOf_eq_prime hp (hp.odd_of_ne_two hp2)
          hP fun x y hx hy ↦ Subgroup.map_injective N.subtype_injective
            ((huniq _ (by rw [Nat.card_zpowers, hx])).trans
              (huniq _ (by rw [Nat.card_zpowers, hy])).symm)).isMulCommutative
    · push Not at huniq; obtain ⟨X₀, hX₀_c, hX₀_ne⟩ := huniq
      exact p4_two_same_card_contradiction hIn 1 hp hp4
        (nsnIn_of_nilp_card (hZ₁_leZ.trans (Subgroup.map_subtype_le _))
          (hZ₁_c ▸ h1lt) (hZ₁_c ▸ hp4 ▸ hp_lt4))
        (nsnIn_map_of_nilp X₀ (hX₀_c ▸ h1lt) (hX₀_c ▸ hp4 ▸ hp_lt4))
        (hZ₁_c.trans (pow_one p).symm) (by rw [Subgroup.card_subtype, hX₀_c, pow_one])
        (not_orb_norm hX₀_ne)
  · obtain ⟨c, _, hZc⟩ := IsPGroup.card_center_eq_prime_pow hp4 (by decide)
    have hZ_c : Nat.card Z = p ^ 2 := by
      have hc4 : c ≤ 4 := (Nat.pow_dvd_pow_iff_le_right h1lt).mp
        (hZc ▸ hp4 ▸ Subgroup.card_subgroup_dvd_card Z)
      have hc2 : c = 2 := by
        interval_cases c
        · exact absurd (isCyclic_of_prime_card (by simpa using hZc)) hZ_cyc
        · rfl
        · have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
          rw [hZc, hp4, show p ^ 4 = p * p ^ 3 by ring] at hm
          have _ := isCyclic_of_prime_card (α := N ⧸ Z) (p := p)
            (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) hm.symm)
          exact absurd (isMulCommutative_of_isCyclic_quotient_center_self N) hnonab
        · exact absurd (Subgroup.center_eq_top_iff.mp
            (Subgroup.eq_top_of_card_eq Z (hZc.trans hp4.symm))) hnonab
      rw [hZc, hc2]
    by_cases hp2 : p = 2
    · subst hp2; have h16 : Nat.card N = 16 := by rw [hp4]; decide
      have hZ4 : Nat.card Z = 4 := by rw [hZ_c]; decide
      by_cases hex : ∃ x : N, x ∉ Z ∧ orderOf x = 2
      · obtain ⟨x, hxZ, hxo⟩ := hex
        obtain ⟨z, ⟨_, hzZ⟩, hzo⟩ := hP.exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
        have hX_nZ : ¬ (Subgroup.zpowers x).map N.subtype ≤ ZG := fun h ↦ hxZ
          ((Subgroup.mem_map_iff_mem N.subtype_injective).mp
            (h (Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers x))))
        exact p4_two_same_card_contradiction hIn 1 Nat.prime_two h16
          (nsnIn_zpowers (x := z) (by rw [hzo]; decide) (by rw [hzo, h16]; decide))
          (nsnIn_zpowers (x := x) (by rw [hxo]; decide) (by rw [hxo, h16]; decide))
          (by rw [Subgroup.card_subtype, Nat.card_zpowers, hzo]; decide)
          (by rw [Subgroup.card_subtype, Nat.card_zpowers, hxo]; decide) fun ho ↦ hX_nZ <| by
            obtain ⟨g, hg⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp ho
            exact hg ▸ conj_smul_le_normal (Subgroup.map_mono (Subgroup.zpowers_le.mpr hzZ)) g
      · have hNZ_c : Nat.card (N ⧸ Z) = 4 := by
          have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup Z; rw [h16, hZ4] at hm; omega
        have hNZ_nc : ¬ IsCyclic (N ⧸ Z) :=
          fun _ ↦ hnonab (isMulCommutative_of_isCyclic_quotient_center_self N)
        obtain ⟨y, hyZ⟩ : ∃ y : N, y ∉ Z := by_contra fun h ↦ by
          push Not at h
          exact hnonab (Subgroup.center_eq_top_iff.mp ((Subgroup.eq_top_iff' Z).mpr h))
        have hy2Z : y ^ 2 ∈ Z := (QuotientGroup.eq_one_iff (y ^ 2)).mp <| by
          rw [QuotientGroup.mk_pow, ← ((not_isCyclic_iff_exponent_eq_prime Nat.prime_two
            hNZ_c).mp hNZ_nc)]; exact Monoid.pow_exponent_eq_one _
        have hy2_ne1 : y ^ 2 ≠ 1 := fun h ↦
          hyZ (by_contra fun hn ↦ hex ⟨y, hn, orderOf_eq_prime h fun h1 ↦ hyZ (h1 ▸ Z.one_mem)⟩)
        have hy4 : y ^ 2 ^ 2 = 1 := by
          have hz2 : (⟨y ^ 2, hy2Z⟩ : Z) ^ 2 = 1 := by
            nth_rw 2 [← (not_isCyclic_iff_exponent_eq_prime Nat.prime_two hZ4).mp hZ_cyc]
            exact Monoid.pow_exponent_eq_one _
          rw [show 2 ^ 2 = 2 * 2 by decide, pow_mul]; simpa using Subtype.ext_iff.mp hz2
        have hy_ord : orderOf y = 4 := by
          obtain ⟨k, _, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
            (orderOf_dvd_iff_pow_eq_one.mpr hy4)
          interval_cases k
          · exact absurd (orderOf_eq_one_iff.mp (ho.trans (by decide))) fun h ↦ hyZ (h ▸ Z.one_mem)
          · exact absurd (by
              rw [← show orderOf y = 2 by simpa using ho]; exact pow_orderOf_eq_one y) hy2_ne1
          · exact ho.trans (by decide)
        exact p4_two_same_card_contradiction hIn 2 Nat.prime_two h16
          (nsnIn_zpowers (x := y) (by rw [hy_ord]; decide) (by rw [hy_ord, h16]; decide))
          (nsnIn_map_of_nilp Z (by rw [hZ4]; decide) (by rw [hZ4, h16]; decide))
          (by rw [Subgroup.card_subtype, Nat.card_zpowers, hy_ord]; decide)
          (by rw [Subgroup.card_subtype, hZ4]; decide) (not_orb_cyc (isCyclic_of_surjective _
            ((Subgroup.zpowers y).equivMapOfInjective _ N.subtype_injective).surjective)
            fun _ ↦ hZ_cyc (isCyclic_of_surjective _
              (Z.equivMapOfInjective _ N.subtype_injective).symm.surjective))
    · have h3_le := Subgroup.sub_one_le_nonSelfNormalizingClassCountIn_of_natCard_eq_pow hp
        (by decide) hp4
      have hr : (Nat.card (G ⧸ N)).Prime := by
        have _ : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr htop
        exact prop_D0_iff.mp (by have := lemma_D_quotient_add (N := N) hbot htop; omega)
      let fZ := N.subtype.comp Z.subtype
      have hfZ : Function.Injective fZ := N.subtype_injective.comp Z.subtype_injective
      let f (C : Subgroup Z) : Subgroup G := C.map fZ
      have hf_inj : Function.Injective f := Subgroup.map_injective hfZ
      obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := Z) p
        (hZ_c ▸ dvd_pow_self p (by decide : 2 ≠ 0))
      let C₀ := Subgroup.zpowers z₀
      have hC₀_c : Nat.card C₀ = p := by rw [Nat.card_zpowers, hz₀_ord]
      have h_exists : ∃ C₁ : Subgroup Z, Nat.card C₁ = p ∧
          f C₁ ∉ MulAction.orbit (ConjAct G) (f C₀) := by
        by_contra hall; push Not at hall
        have horb_eq : MulAction.orbit (ConjAct G) (f C₀) =
            Set.range (fun C : {C : Subgroup Z // Nat.card C = p} ↦ f C.1) := Set.ext fun X ↦
          ⟨fun hX ↦ by
            obtain ⟨g, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp hX
            have hX_le := conj_smul_le_normal (show f C₀ ≤ ZG from
              fun _ ⟨c, _, hc⟩ ↦ hc ▸ ⟨c.1, c.2, rfl⟩) g
            let C := (MulAut.conj g • f C₀).comap fZ
            have hCm : f C = MulAut.conj g • f C₀ := Subgroup.map_comap_eq_self fun w hw ↦
              let ⟨a, ha, hae⟩ := Subgroup.mem_map.mp (hX_le hw); ⟨⟨a, ha⟩, hae⟩
            exact Set.mem_range.mpr ⟨⟨C, by
              dsimp only [f] at hCm; rw [← Subgroup.card_map_of_injective hfZ, hCm, card_conj,
                Subgroup.card_map_of_injective hfZ, hC₀_c]⟩, hCm⟩, fun ⟨C, hC⟩ ↦ hC ▸ hall C.1 C.2⟩
        have horb_c : Nat.card (MulAction.orbit (ConjAct G) (f C₀)) = p + 1 := by
          rw [horb_eq, ← Nat.card_congr (Equiv.ofInjective (fun C :
            {C : Subgroup Z // Nat.card C = p} ↦ f C.1) fun _ _ h ↦ Subtype.ext (hf_inj h)),
            card_subgroups_prime_of_prime_sq_not_isCyclic hp hZ_c hZ_cyc]
        have hN_norm : N ≤ Subgroup.normalizer (f C₀ : Set G) :=
          (show N ≤ Subgroup.centralizer (f C₀ : Set G) from fun n hn _ ⟨z, _, hz⟩ ↦
            hz ▸ (congrArg N.subtype (Subgroup.mem_center_iff.mp z.2 ⟨n, hn⟩)).symm).trans
            (Subgroup.centralizer_le_normalizer _)
        have hdvd := horb_c ▸ ncard_orbit_dvd_quot hN_norm
        obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
        have hr2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp
          (dvd_trans ⟨t + 1, by omega⟩ hdvd)).symm
        have hle := Nat.le_of_dvd hr.pos hdvd; have := hp.two_le; omega
      obtain ⟨C₁, hC₁_c, hno⟩ := h_exists
      have hsub (C : Subgroup Z) (hCc : Nat.card C = p) :
          f C ∈ Group.nonSelfNormalizingSubgroupsIn N ∧ Nat.card (f C) = p ^ 1 :=
        ⟨nsnIn_of_nilp_card (fun _ ⟨c, _, hc⟩ ↦ hc ▸ c.1.2)
          (by rw [Subgroup.card_map_of_injective hfZ, hCc]; exact h1lt)
          (by rw [Subgroup.card_map_of_injective hfZ, hCc, hp4]; exact hp_lt4),
          by rw [Subgroup.card_map_of_injective hfZ, hCc, pow_one]⟩
      exact p4_two_same_card_contradiction hIn 1 hp hp4 (hsub C₀ hC₀_c).1 (hsub C₁ hC₁_c).1
        (hsub C₀ hC₀_c).2 (hsub C₁ hC₁_c).2 hno

private lemma prime_pow_three_odd {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 4)
    (hIn : Group.nonSelfNormalizingClassCountIn (_root_.commutator G) ≤ 3)
    (hbot : _root_.commutator G ≠ ⊥) (htop : _root_.commutator G ≠ ⊤)
    (hnonab : ¬ IsMulCommutative (_root_.commutator G))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : Nat.card (_root_.commutator G) = p ^ 3) : False := by
  let N := _root_.commutator G; change Nat.card N = p ^ 3 at hp3
  have _ : Fact p.Prime := ⟨hp⟩; have _ := (IsPGroup.of_card hp3).isNilpotent
  have hmax := (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    hp3).mpr hnonab
  let ZG := (Subgroup.center N).map N.subtype; have hZ_norm : ZG.Normal := center_map_normal
  have hZG_c : Nat.card ZG = p := by rw [Subgroup.card_subtype, hmax.natCard_center]
  obtain ⟨x, hxZ, hxo⟩ :=
    IsPGroup.exists_noncentral_orderOf_eq_prime_of_natCard_eq_cube hp hp2 hp3 hnonab
  let X := (Subgroup.zpowers x).map N.subtype
  have hX_c : Nat.card X = p := by rw [Subgroup.card_subtype, Nat.card_zpowers, hxo]
  have hX_ne : X ≠ ZG := fun h ↦ hxZ <| (Subgroup.mem_map_iff_mem N.subtype_injective).mp
    (h ▸ Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers x) : N.subtype x ∈ ZG)
  obtain ⟨M₀, _, hM₀_c⟩ := exists_pgroup_sub_card hp3 (by decide : 2 ≤ 3)
  let M := M₀.map N.subtype; have hM_c : Nat.card M = p ^ 2 := by rw [Subgroup.card_subtype, hM₀_c]
  have hn_in {H : Subgroup G} (hH_le : H ≤ N) (hH1 : 1 < Nat.card H) (hHp3 : Nat.card H < p ^ 3) :=
    nsnIn_of_nilp_card hH_le hH1 (hp3.symm ▸ hHp3)
  have h1p3 : p < p ^ 3 := by simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 3)
  have h2p3 : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide : 2 < 3)
  have h12 : p ≠ p ^ 2 := by simpa using pow_ne_pow hp (by decide : 1 ≠ 2)
  have hZG_in := hn_in (Subgroup.map_subtype_le _) (hZG_c ▸ hp.one_lt) (hZG_c ▸ h1p3)
  have hX_in :=
    nsnIn_zpowers (x := x) (by rw [hxo]; exact hp.one_lt) (by rw [hxo, hp3]; exact h1p3)
  have hM_in := nsnIn_map_of_nilp M₀ (hM₀_c ▸ one_lt_pow₀ hp.one_lt (by decide))
    (hp3.symm ▸ hM₀_c ▸ h2p3)
  have hr := quot_prime_of_three_in_normal hD hbot htop hZG_in hX_in hM_in (not_orb_norm hX_ne)
    (not_orb_card (by rw [hZG_c, hM_c]; exact h12)) (not_orb_card (by rw [hX_c, hM_c]; exact h12))
  obtain ⟨M₁, M₂, hM₁_le, hM₂_le, hM₁_c, hM₂_c, _, _, hM₁₂⟩ :=
    exists_two_not_mem_orbit_index_prime_of_natCard_eq_cube hp hp2 hr hp3 hnonab rfl
  exact four_in_normal_of_pairs hIn hZG_in hX_in
    (hn_in hM₁_le (hM₁_c ▸ one_lt_pow₀ hp.one_lt (by decide)) (hM₁_c ▸ h2p3))
    (hn_in hM₂_le (hM₂_c ▸ one_lt_pow₀ hp.one_lt (by decide)) (hM₂_c ▸ h2p3))
    (not_orb_norm hX_ne) hM₁₂ (by rw [hZG_c, hM₁_c]; exact h12) (by rw [hZG_c, hM₂_c]; exact h12)
    (by rw [hX_c, hM₁_c]; exact h12) (by rw [hX_c, hM₂_c]; exact h12)

private def q8K : Fin 3 → Subgroup (QuaternionGroup 2) :=
  ![Subgroup.zpowers (.a 1), Subgroup.zpowers (.xa 0), Subgroup.zpowers (.xa 1)]

private lemma quaternion_two_order_four :
    (∀ i, Nat.card (q8K i) = 4) ∧ Function.Injective q8K ∧
      ∀ H : Subgroup (QuaternionGroup 2), Nat.card H = 4 → ∃ i, H = q8K i := by
  have hord (y : QuaternionGroup 2) (hy2 : y ^ 2 ≠ 1) : orderOf y = 4 := by
    obtain ⟨k, _, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (show y ^ 2 ^ 2 = 1 by revert y; decide))
    by_cases hk2 : k = 2; · subst hk2; exact ho
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mp
        (ho ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : k ≤ 1))) hy2
  have hncomm {x y : QuaternionGroup 2} (h : x * y ≠ y * x) :
      Subgroup.zpowers x ≠ Subgroup.zpowers y := fun e ↦ h <| by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (e ▸ Subgroup.mem_zpowers x)
    exact hk ▸ ((Commute.refl y).zpow_left k).eq
  refine ⟨fun i ↦ by fin_cases i <;> dsimp [q8K] <;> rw [Nat.card_zpowers, hord _ (by decide)],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp [q8K] at hij <;>
      (first | rfl | exact absurd hij (hncomm (by decide))), fun H hH ↦ ?_⟩
  obtain ⟨x, hxH, hx2⟩ : ∃ x ∈ H, x ^ 2 ≠ 1 := by_contra fun h ↦ by
    push Not at h; have hle := Nat.card_le_card_of_injective (fun x : H ↦ (⟨x.1, h x.1 x.2⟩ :
      {g : QuaternionGroup 2 // g ^ 2 = 1})) fun _ _ e ↦ Subtype.ext (Subtype.mk.inj e)
    rw [hH, QuaternionGroup.natCard_sq_eq_one (n := 2) (by decide)] at hle; omega
  have hHeq := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH)
    (by rw [Nat.card_zpowers, hord x hx2, hH])
  rcases (by decide : ∀ y : QuaternionGroup 2, y ^ 2 ≠ 1 → y = .a 1 ∨ y = (.a 1)⁻¹ ∨
    y = .xa 0 ∨ y = (.xa 0)⁻¹ ∨ y = .xa 1 ∨ y = (.xa 1)⁻¹) x hx2 with
    rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [Subgroup.zpowers_inv] at hHeq) <;>
    (first | exact ⟨0, hHeq.symm⟩ | exact ⟨1, hHeq.symm⟩ | exact ⟨2, hHeq.symm⟩)

private lemma prime_pow_eight {G : Type*} [Group G] [Finite G]
    (hD : Group.nonSelfNormalizingClassCount G = 4)
    (hIn : Group.nonSelfNormalizingClassCountIn (_root_.commutator G) ≤ 3)
    (hbot : _root_.commutator G ≠ ⊥) (htop : _root_.commutator G ≠ ⊤)
    (hnonab : ¬ IsMulCommutative (_root_.commutator G))
    (hdl_gt : ¬ Group.derivedLength G ≤ 2) (h8 : Nat.card (_root_.commutator G) = 8) :
    Nonempty (G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  classical
  let N := _root_.commutator G; change Nat.card N = 8 at h8
  change Group.nonSelfNormalizingClassCountIn N ≤ 3 at hIn
  have hNn : N.Normal := inferInstance; have _ : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have _ := (IsPGroup.of_card (by rw [h8]; decide : Nat.card N = 2 ^ 3)).isNilpotent
  have hmax := (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    (by rw [h8]; decide : Nat.card N = 2 ^ 3)).mpr hnonab
  let Z := Subgroup.center N; let ZG := Z.map N.subtype
  have hZ_norm : ZG.Normal := center_map_normal
  have hZG_c : Nat.card ZG = 2 := by rw [Subgroup.card_subtype, hmax.natCard_center]
  have hZG_in := nsnIn_map_of_nilp Z (hmax.natCard_center.symm ▸ by decide)
    (hmax.natCard_center.symm ▸ h8 ▸ by decide)
  rcases IsPGroup.exists_noncentral_orderOf_eq_two_or_quaternion_of_natCard_eq_eight h8 hnonab with
    ⟨x, hxZ, hxo⟩ | ⟨⟨e⟩⟩
  · exfalso; let X := (Subgroup.zpowers x).map N.subtype
    have hX_c : Nat.card X = 2 := by rw [Subgroup.card_subtype, Nat.card_zpowers, hxo]
    have hX_ne : X ≠ ZG := fun h ↦ hxZ <| (Subgroup.mem_map_iff_mem N.subtype_injective).mp
      (h ▸ Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers x) : N.subtype x ∈ ZG)
    obtain ⟨y, hy2⟩ : ∃ y : N, y ^ 2 ≠ 1 := by_contra fun h ↦ hnonab ⟨⟨fun a b ↦ by
      push Not at h
      have hsq (w : N) : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by simpa [sq] using h w)
      rw [← hsq (a * b), mul_inv_rev, hsq b, hsq a]⟩⟩
    have hy_ord : orderOf y = 4 := by
      have hd := h8 ▸ orderOf_dvd_natCard y; have hle := Nat.le_of_dvd (by decide) hd
      interval_cases ho : orderOf y <;> try exact absurd hd (by decide)
      · exact absurd (by simpa [ho] using pow_orderOf_eq_one y : y = 1) fun h ↦ hy2 (by simp [h])
      · exact absurd (ho ▸ pow_orderOf_eq_one y) hy2
      · rfl
      · exact absurd (isCyclic_of_orderOf_eq_card y (by rw [ho, h8])).isMulCommutative hnonab
    let M₂ := (Subgroup.zpowers y).map N.subtype; let M₁₀ := Z ⊔ Subgroup.zpowers x
    let M₁ := M₁₀.map N.subtype
    have hM₂_c : Nat.card M₂ = 4 := by rw [Subgroup.card_subtype, Nat.card_zpowers, hy_ord]
    have hZx_inf : Z ⊓ Subgroup.zpowers x = ⊥ := eq_bot_iff.mpr fun w ⟨hwZ, hwx⟩ ↦
      Subgroup.mem_bot.mpr <| by_contra fun hw1 ↦
        hxZ (Group.eq_of_mem_zpowers_orderOf_two hxo hwx hw1 ▸ hwZ)
    have hM₁₀_c : Nat.card M₁₀ = 4 := by
      have hm := Group.card_sup_mul_card_inf_of_normal Z (Subgroup.zpowers x)
      rwa [hZx_inf, Subgroup.card_bot, mul_one, hmax.natCard_center, Nat.card_zpowers, hxo] at hm
    have hM₁_c : Nat.card M₁ = 4 := by rw [Subgroup.card_subtype, hM₁₀_c]
    have hM₁_nc : ¬ IsCyclic M₁ := fun _ ↦ by
      obtain ⟨g, hg⟩ := (isCyclic_of_surjective _
        (M₁₀.equivMapOfInjective _ N.subtype_injective).symm.surjective).exists_generator
      obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp g.2
      have ha2 : a ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hmax.natCard_center ▸
        Subgroup.orderOf_coe (⟨a, ha⟩ : Z) ▸ orderOf_dvd_natCard (⟨a, ha⟩ : Z))
      have hb2 : b ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp <| by
        have hd := orderOf_dvd_natCard (⟨b, hb⟩ : Subgroup.zpowers x)
        rwa [← Subgroup.orderOf_coe ⟨b, hb⟩, Nat.card_zpowers, hxo] at hd
      have hg2 : (g : M₁₀) ^ 2 = 1 := Subtype.ext <| by
        change (g.1 : N) ^ 2 = 1
        rw [← hab, Commute.mul_pow (Subgroup.mem_center_iff.mp ha b).symm, ha2, hb2, one_mul]
      have := orderOf_dvd_iff_pow_eq_one.mpr hg2
      rw [show orderOf g = 4 by simpa [hM₁₀_c] using orderOf_eq_card_of_forall_mem_zpowers hg]
        at this; omega
    exact four_in_normal_of_pairs hIn hZG_in
      (nsnIn_zpowers (x := x) (by rw [hxo]; decide) (by rw [hxo, h8]; decide))
      (nsnIn_zpowers (x := y) (by rw [hy_ord]; decide) (by rw [hy_ord, h8]; decide))
      (nsnIn_map_of_nilp M₁₀ (hM₁₀_c ▸ by decide) (hM₁₀_c ▸ h8 ▸ by decide)) (not_orb_norm hX_ne)
      (not_orb_cyc (isCyclic_of_surjective _
        ((Subgroup.zpowers y).equivMapOfInjective _ N.subtype_injective).surjective) hM₁_nc)
      (by rw [hZG_c, hM₂_c]; decide) (by rw [hZG_c, hM₁_c]; decide)
      (by rw [hX_c, hM₂_c]; decide) (by rw [hX_c, hM₁_c]; decide)
  · let f := N.subtype.comp e.toMonoidHom; have hf_inj := N.subtype_injective.comp e.injective
    obtain ⟨hKc, hKinj, hKclass⟩ := quaternion_two_order_four
    let M (i : Fin 3) := (q8K i).map f
    have hM_le i : M i ≤ N := fun _ ⟨a, _, e'⟩ ↦ e' ▸ (e a).2
    have hMc i : Nat.card (M i) = 4 := (Subgroup.card_map_of_injective hf_inj).trans (hKc i)
    have hM_in i := nsnIn_of_nilp_card (hM_le i) (by rw [hMc i]; decide) (by rw [hMc i, h8]; decide)
    have hM_norm i : N ≤ Subgroup.normalizer (M i : Set G) := by
      have _ : ((M i).subgroupOf N).Normal := Subgroup.normal_of_index_eq_two <| by
        have hm := ((M i).subgroupOf N).index_mul_card
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hM_le i)).toEquiv, hMc i, h8] at hm; omega
      exact Subgroup.map_subgroupOf_eq_of_le (hM_le i) ▸
        normalizer_map_subtype_of_normal (M₀ := (M i).subgroupOf N)
    have hM_inj : Function.Injective M := fun i j h ↦ hKinj (Subgroup.map_injective hf_inj h)
    have hconj_range (a : Fin 3) {X : Subgroup G} (hX : X ∈ MulAction.orbit (ConjAct G) (M a)) :
        X ∈ Set.range M := by
      obtain ⟨g, rfl⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp hX
      have hKm : ((MulAut.conj g • M a).comap f).map f = MulAut.conj g • M a :=
        Subgroup.map_comap_eq_self fun w hw ↦ ⟨e.symm ⟨w, conj_smul_le_normal (hM_le a) g hw⟩,
          congrArg Subtype.val (e.apply_symm_apply _)⟩
      obtain ⟨i, hi⟩ := hKclass ((MulAut.conj g • M a).comap f)
        (by rw [← Subgroup.card_map_of_injective (f := f) hf_inj, hKm, card_conj, hMc a])
      exact ⟨i, by rw [← hKm, hi]⟩
    have horb_all : ∀ i : Fin 3, M i ∈ MulAction.orbit (ConjAct G) (M 0) := by
      by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
      have hr := quot_prime_of_three_in_normal hD hbot htop hZG_in (hM_in 0) (hM_in i₀)
        (not_orb_card (by rw [hZG_c, hMc 0]; decide))
        (not_orb_card (by rw [hZG_c, hMc i₀]; decide)) hi₀
      obtain ⟨a, b, hab, hba⟩ : ∃ a b : Fin 3, a ≠ b ∧ M b ∈ MulAction.orbit (ConjAct G) (M a) :=
        by_contra fun hdisj ↦ absurd (le_nsnIn_of_fin ![ZG, M 0, M 1, M 2]
          (fun i ↦ by fin_cases i <;> [exact hZG_in; exact hM_in 0; exact hM_in 1; exact hM_in 2])
          fun i j hij ↦ by
            push Not at hdisj; fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
              | exact absurd hij (by decide)
              | exact not_orb_card (by rw [hZG_c, hMc _]; decide) | exact hdisj _ _ (by decide)))
          (by omega)
      obtain ⟨c, hc⟩ : ∃ c : Fin 3, M c ∉ MulAction.orbit (ConjAct G) (M a) := by_contra fun hall ↦
        by push Not at hall; exact hi₀ ((MulAction.orbit_eq_iff.mpr (hall 0)).symm ▸ hall i₀)
      have horb_eq : MulAction.orbit (ConjAct G) (M a) = ({M a, M b} : Set (Subgroup G)) := by
        ext X; refine ⟨fun hX ↦ ?_, fun hX ↦ hX.elim (· ▸ MulAction.mem_orbit_self _) (· ▸ hba)⟩
        obtain ⟨j, rfl⟩ := hconj_range a hX
        exact ((by decide : ∀ a b c j : Fin 3, a ≠ b → c ≠ a → c ≠ b → j ≠ c → j = a ∨ j = b)
          a b c j hab (fun h ↦ hc (h ▸ MulAction.mem_orbit_self _)) (fun h ↦ hc (h ▸ hba))
          fun h ↦ hc (h ▸ hX)).elim (fun h ↦ Or.inl (congrArg M h)) (fun h ↦ Or.inr (congrArg M h))
      have hd2 := (by rw [horb_eq, Nat.card_coe_set_eq, Set.ncard_pair (hM_inj.ne hab)] :
        Nat.card (MulAction.orbit (ConjAct G) (M a)) = 2) ▸ ncard_orbit_dvd_quot (hM_norm a)
      have hr2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd2).symm
      have hG16 : Nat.card G = 2 ^ 4 := by
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup N; rw [hr2, h8] at hm; omega
      exact hdl_gt (IsPGroup.derivedLength_le_two_of_natCard_eq_pow_le_five Nat.prime_two hG16
        (by decide))
    have horb3 : Nat.card (MulAction.orbit (ConjAct G) (M 0)) = 3 := by
      rw [show MulAction.orbit (ConjAct G) (M 0) = Set.range M from
        Set.ext fun X ↦ ⟨hconj_range 0, fun ⟨i, hi⟩ ↦ hi ▸ horb_all i⟩,
        ← Nat.card_congr (Equiv.ofInjective M hM_inj)]; simp
    have h3q : 3 ∣ Nat.card (G ⧸ N) := horb3 ▸ ncard_orbit_dvd_quot (hM_norm 0)
    have hQ_D : Group.nonSelfNormalizingClassCount (G ⧸ N) ≤ 1 := by
      have := le_nsnIn_of_fin ![ZG, M 0] (fun i ↦ by fin_cases i <;> [exact hZG_in; exact hM_in 0])
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
          | exact absurd hij (by decide) | exact not_orb_card (by rw [hZG_c, hMc 0]; decide))
      have := lemma_D_quotient_add (N := N) hbot htop; omega
    have hQ_comm : IsMulCommutative (G ⧸ N) := ⟨⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, ← mul_inv_eq_one,
        ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff,
        mul_inv_rev, ← mul_assoc, show N = _root_.commutator G from rfl, commutator_def G]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩⟩
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hq3 : Nat.card (G ⧸ N) = 3 := by
      by_contra hne3
      have hQ_norm (A : Subgroup (G ⧸ N)) : A.Normal :=
        ⟨fun a ha g ↦ by simpa [hQ_comm.is_comm.comm g a] using ha⟩
      have hQ_nsn {A : Subgroup (G ⧸ N)} (h1 : 1 < Nat.card A)
          (ht : Nat.card A < Nat.card (G ⧸ N)) :=
        mem_nsn ((Subgroup.one_lt_card_iff_ne_bot _).mp h1)
          (Subgroup.normal_not_isSelfNormalizing_of_ne_top
            (card_ne (by rw [Subgroup.card_top]; exact ht.ne)))
      obtain ⟨x₃, hx₃⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ N) 3 h3q
      let A₃ := Subgroup.zpowers x₃; have hA3_c : Nat.card A₃ = 3 := by rw [Nat.card_zpowers, hx₃]
      have h3_lt : 3 < Nat.card (G ⧸ N) :=
        lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos h3q) (Ne.symm hne3)
      have hQ_uniq (B : Subgroup (G ⧸ N)) (hB1 : 1 < Nat.card B)
          (hBtop : Nat.card B < Nat.card (G ⧸ N)) : B = A₃ := by_contra fun hne ↦
        absurd (le_nsn_of_fin ![A₃, B] (fun i ↦ by
          fin_cases i <;>
            [exact hQ_nsn (hA3_c ▸ by decide) (hA3_c ▸ h3_lt); exact hQ_nsn hB1 hBtop])
          fun i j hij ↦ by fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> (first
            | exact absurd hij (by decide) | exact not_orb_norm hne)) (by omega)
      let m := Nat.card (G ⧸ N) / 3
      have hm_eq : 3 * m = Nat.card (G ⧸ N) := Nat.mul_div_cancel' h3q
      have hm1 : 1 < m := by omega
      let q := m.minFac; have hq := Nat.minFac_prime hm1.ne'; have _ : Fact q.Prime := ⟨hq⟩
      have hqd : q ∣ Nat.card (G ⧸ N) := (Nat.minFac_dvd m).trans ⟨3, by rw [← hm_eq, mul_comm]⟩
      have hq_lt : q < Nat.card (G ⧸ N) :=
        (Nat.le_of_dvd (by omega : 0 < m) (Nat.minFac_dvd m)).trans_lt (by omega)
      obtain ⟨xq, hxq⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ N) q hqd
      have hqc : Nat.card (Subgroup.zpowers xq) = q := by rw [Nat.card_zpowers, hxq]
      have hq3' : q = 3 := by
        simpa [hqc, hA3_c] using congrArg (fun K : Subgroup (G ⧸ N) ↦ Nat.card K)
          (hQ_uniq (Subgroup.zpowers xq) (hqc ▸ hq.one_lt) (hqc ▸ hq_lt))
      have h9q : 9 ∣ Nat.card (G ⧸ N) := by
        obtain ⟨k, hk⟩ := show 3 ∣ m by rw [← hq3']; exact Nat.minFac_dvd m
        exact ⟨k, by linarith⟩
      have hG_eq : Nat.card G = Nat.card (G ⧸ N) * 8 :=
        h8 ▸ Subgroup.card_eq_card_quotient_mul_card_subgroup N
      let H := Subgroup.normalizer (M 0 : Set G)
      have h3H : 3 ∣ Nat.card H := by
        obtain ⟨t, ht⟩ := h9q; have hos := ncard_orbit_mul_normalizer (M 0)
        rw [horb3, hG_eq, ht] at hos; exact ⟨t * 8, by dsimp only [H]; linarith⟩
      obtain ⟨c₀, hc₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 h3H
      let C := Subgroup.zpowers (c₀ : G)
      have hC_c : Nat.card C = 3 := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hc₀_ord]
      have _ : IsCyclic (M 0) := isCyclic_of_surjective _
        ((Subgroup.zpowers (.a 1 : QuaternionGroup 2)).equivMapOfInjective _ hf_inj).surjective
      have hC_cent : C ≤ Subgroup.centralizer (M 0 : Set G) :=
        Subgroup.le_centralizer_of_isPGroup_two_isCyclic_of_odd_card
          (IsPGroup.of_card (p := 2) (hMc 0 ▸ (by decide : 4 = 2 ^ 2))) (by rw [hC_c]; decide)
          (Subgroup.zpowers_le.mpr c₀.2)
      have hC_nsn : ¬ C.IsSelfNormalizing := Subgroup.not_isSelfNormalizing_iff_lt_normalizer.mpr <|
        lt_of_le_of_ne Subgroup.le_normalizer fun e ↦ by
          have hMC : M 0 ≤ Subgroup.normalizer (C : Set G) :=
            (show M 0 ≤ Subgroup.centralizer (C : Set G) from fun a ha x hx ↦
              (hC_cent hx a ha).symm).trans (Subgroup.centralizer_le_normalizer _)
          have hd := Subgroup.card_dvd_of_le (hMC.trans e.symm.le); rw [hMc 0, hC_c] at hd; omega
      let A := A₃.comap (QuotientGroup.mk' N)
      have hA_c : Nat.card A = 24 := by
        have h1 := A.card_mul_index; have h2 := A₃.card_mul_index
        rw [Subgroup.index_comap_of_surjective A₃ (QuotientGroup.mk'_surjective N), hG_eq] at h1
        rw [hA3_c] at h2; exact Nat.eq_of_mul_eq_mul_right A₃.index_pos (by nlinarith)
      have hA_ne_top : A ≠ ⊤ := card_ne <| by
        have h9le : 9 ≤ Nat.card (G ⧸ N) := Nat.le_of_dvd Nat.card_pos h9q
        rw [Subgroup.card_top, hA_c, hG_eq]; omega
      let S5 : Fin 5 → Subgroup G := ![ZG, M 0, N, C, A]
      have hS5_c : ∀ i, Nat.card (S5 i) = ![2, 4, 8, 3, 24] i := fun i ↦ by
        fin_cases i <;> [exact hZG_c; exact hMc 0; exact h8; exact hC_c; exact hA_c]
      have hle5 := le_nsn_of_fin S5 (fun i ↦ by
        fin_cases i <;> dsimp [S5]
        · exact mem_nsn_of_in hZG_in
        · exact mem_nsn_of_in (hM_in 0)
        · exact mem_nsn hbot (Subgroup.normal_not_isSelfNormalizing_of_ne_top htop)
        · exact mem_nsn ((Subgroup.one_lt_card_iff_ne_bot _).mp (hC_c ▸ by decide)) hC_nsn
        · exact mem_nsn ((Subgroup.one_lt_card_iff_ne_bot _).mp (hA_c ▸ by decide))
            (Subgroup.normal_not_isSelfNormalizing_of_ne_top hA_ne_top))
        fun i j hij ↦ not_orb_card <| by rw [hS5_c i, hS5_c j]; revert i j hij; decide
      omega
    have h24 : Nat.card G = 24 := by
      simpa [hq3, h8] using Subgroup.card_eq_card_quotient_mul_card_subgroup N
    obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (h24 ▸ by decide)
    have hu3 : u ^ 3 = 1 := hu_ord ▸ pow_orderOf_eq_one u
    have hu_nM0 : u ∉ Subgroup.normalizer (M 0 : Set G) := fun hu_norm ↦ by
      have hNu_inf : N ⊓ Subgroup.zpowers u = ⊥ := (Subgroup.disjoint_of_coprime_natCard <| by
        rw [h8, Nat.card_zpowers, hu_ord]; decide).eq_bot
      have hNu_top : N ⊔ Subgroup.zpowers u = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
        have hm := Group.card_sup_mul_card_inf_of_normal N (Subgroup.zpowers u)
        rw [hNu_inf, Subgroup.card_bot, mul_one, h8, Nat.card_zpowers, hu_ord] at hm
        exact hm.trans h24.symm
      have hM0_norm : (M 0).Normal := Subgroup.normalizer_eq_top_iff.mp <| eq_top_iff.mpr <|
        hNu_top ▸ sup_le (hM_norm 0) (Subgroup.zpowers_le.mpr hu_norm)
      obtain ⟨g, hg⟩ := Subgroup.mem_conjAct_orbit_iff_exists_mulAut_conj.mp (horb_all 1)
      exact (by decide : (1 : Fin 3) ≠ 0) (hM_inj <|
        hg ▸ Subgroup.eq_of_le_of_card_ge (conj_smul_le_normal le_rfl g) (by rw [card_conj]))
    let i₀ : G := (e (.a 1) : G); let j₀ : G := u * i₀ * u⁻¹; let k₀ : G := u * j₀ * u⁻¹
    have hj₀_N : j₀ ∈ N := hNn.conj_mem i₀ (e (.a 1)).2 u
    have hk₀_N : k₀ ∈ N := hNn.conj_mem j₀ hj₀_N u
    have ha1_ord : orderOf (.a 1 : QuaternionGroup 2) = 4 := (orderOf_eq_iff (by decide)).mpr
      ⟨by decide, fun m _ _ ↦ by interval_cases m <;> decide⟩
    have hi4 : orderOf i₀ = 4 := by simp [i₀, e.orderOf_eq, ha1_ord]
    have hM0_eq : M 0 = Subgroup.zpowers i₀ := (Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (show i₀ ∈ (q8K 0).map f from ⟨.a 1, Subgroup.mem_zpowers _, rfl⟩))
      (by rw [Nat.card_zpowers, hi4, hMc 0])).symm
    have hnorm {g : G} (hg : g * i₀ * g⁻¹ ∈ M 0) : g ∈ Subgroup.normalizer (M 0 : Set G) :=
      have hm : (M 0).map (MulAut.conj g).toMonoidHom = M 0 := Subgroup.eq_of_le_of_card_ge
        (Subgroup.map_le_iff_le_comap.mpr fun y hy ↦ by
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hM0_eq ▸ hy)
          simpa [map_zpow] using (M 0).zpow_mem hg m)
        (by rw [Subgroup.card_map_of_injective (f := (MulAut.conj g).toMonoidHom)
          (MulAut.conj g).injective])
      Subgroup.mem_normalizer_iff.mpr fun a ↦ by
        conv_rhs => rw [← hm]
        exact (Subgroup.mem_map_iff_mem (f := (MulAut.conj g).toMonoidHom)
          (MulAut.conj g).injective).symm
    have hj₀_not : j₀ ∉ Subgroup.zpowers i₀ := fun hj ↦ hu_nM0 (hnorm (hM0_eq ▸ hj))
    have hk₀_not_i : k₀ ∉ Subgroup.zpowers i₀ := fun hk ↦ hu_nM0 <| by
      have h := (Subgroup.normalizer (M 0 : Set G)).pow_mem (hnorm (show u ^ 2 * i₀ * (u ^ 2)⁻¹ ∈
        M 0 by rw [hM0_eq]; simpa [k₀, j₀, sq, mul_assoc] using hk)) 2
      rwa [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, hu3, one_mul] at h
    have hk₀_not_j : k₀ ∉ Subgroup.zpowers j₀ := fun hk ↦ hj₀_not <| by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hk
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, ((MulAut.conj u).injective <| by
        simpa [MulAut.conj_apply, map_zpow, j₀, k₀] using hm.symm).symm⟩
    have hj4 : orderOf j₀ = 4 := ((MulAut.conj u).orderOf_eq i₀).trans hi4
    have hk4 : orderOf k₀ = 4 := ((MulAut.conj u).orderOf_eq j₀).trans hj4
    let b := e.symm ⟨j₀, hj₀_N⟩; let c := e.symm ⟨k₀, hk₀_N⟩
    have hb_eq : (e b : G) = j₀ := congrArg Subtype.val (e.apply_symm_apply _)
    have hc_eq : (e c : G) = k₀ := congrArg Subtype.val (e.apply_symm_apply _)
    have hsq {w : G} (hw4 : orderOf w = 4) {q : QuaternionGroup 2} (hqw : (e q : G) = w) :
        q ^ 2 ≠ 1 := fun h ↦ by
      have hw2 : w ^ 2 = 1 :=
        hqw ▸ congrArg Subtype.val (by rw [← map_pow, h, map_one] : e q ^ 2 = 1)
      have := orderOf_dvd_iff_pow_eq_one.mpr hw2; rw [hw4] at this; omega
    have hne {w z : G} (hn : w ∉ Subgroup.zpowers z) {q₁ q₂ : QuaternionGroup 2}
        (h1 : (e q₁ : G) = w) (h2 : (e q₂ : G) = z) : q₁ ≠ q₂ ∧ q₁ ≠ q₂⁻¹ :=
      ⟨fun h ↦ hn (h1 ▸ h ▸ h2 ▸ Subgroup.mem_zpowers z), fun h ↦ hn (h1 ▸ h ▸ by
        simp only [map_inv, Subgroup.coe_inv, h2]
        exact Subgroup.inv_mem _ (Subgroup.mem_zpowers z))⟩
    have hgo (i₁ j₁ : QuaternionGroup 2) (hi₁ : orderOf i₁ = 4) (hj₂ : j₁ ^ 2 = i₁ ^ 2)
        (hji : j₁ * i₁ * j₁⁻¹ = i₁⁻¹) (hjn : (e j₁ : G) ∉ Subgroup.zpowers (e i₁ : G))
        (hui : u * (e i₁ : G) * u⁻¹ = (e j₁ : G))
        (huj : u * (e j₁ : G) * u⁻¹ = (e (i₁ * j₁) : G)) : Nonempty (G ≃* SL(2, ZMod 3)) :=
      let ⟨e1⟩ := mulEquiv_semidirect_of_quaternion h24 u hu3
        (fun h1 ↦ by rw [h1, orderOf_one] at hu_ord; omega) (i₀ := (e i₁ : G)) (j₀ := (e j₁ : G))
        (by simp [e.orderOf_eq, hi₁])
        (congrArg (fun q : N ↦ (q : G)) (by simpa [map_pow] using congrArg e hj₂))
        (congrArg (fun q : N ↦ (q : G)) (by simpa [map_mul, map_inv] using congrArg e hji))
        hjn hui (by simpa using huj)
      let ⟨e2⟩ := sl3_iso_semidirect; ⟨e1.symm.trans e2⟩
    have hqdec := (by decide : ∀ b c : QuaternionGroup 2, b ^ 2 ≠ 1 → c ^ 2 ≠ 1 → b ≠ .a 1 →
      b ≠ (.a 1)⁻¹ → c ≠ .a 1 → c ≠ (.a 1)⁻¹ → c ≠ b → c ≠ b⁻¹ →
      (b ^ 2 = (.a 1) ^ 2 ∧ b * .a 1 * b⁻¹ = (.a 1)⁻¹ ∧ c = .a 1 * b) ∨
      ((b⁻¹) ^ 2 = ((.a 1)⁻¹) ^ 2 ∧ b⁻¹ * (.a 1)⁻¹ * (b⁻¹)⁻¹ = ((.a 1)⁻¹)⁻¹ ∧
        c⁻¹ = (.a 1)⁻¹ * b⁻¹)) b c (hsq hj4 hb_eq) (hsq hk4 hc_eq)
      (hne hj₀_not hb_eq rfl).1 (hne hj₀_not hb_eq rfl).2 (hne hk₀_not_i hc_eq rfl).1
      (hne hk₀_not_i hc_eq rfl).2 (hne hk₀_not_j hc_eq hb_eq).1 (hne hk₀_not_j hc_eq hb_eq).2
    rcases hqdec with ⟨hb2, hba, hcab⟩ | ⟨hb2', hba', hcab'⟩
    · exact hgo (.a 1) b ha1_ord hb2 hba (hb_eq ▸ hj₀_not) hb_eq.symm
        (by rw [hb_eq]; exact hc_eq.symm.trans (congrArg (fun q : N ↦ (q : G)) (congrArg e hcab)))
    · exact hgo ((.a 1)⁻¹) (b⁻¹) ((orderOf_inv _).trans ha1_ord) hb2' hba'
        (fun ⟨m, hm⟩ ↦ hj₀_not ⟨m, by
          have h' := congrArg Inv.inv hm
          simp only [map_inv, Subgroup.coe_inv, inv_zpow, inv_inv, hb_eq] at h'; exact h'⟩)
        (by simp [j₀, i₀, hb_eq]; group) (by
          have h := congrArg (fun q : N ↦ (q : G)) (congrArg e hcab')
          simp only [map_inv, Subgroup.coe_inv, hc_eq] at h
          rw [← h]; simp [k₀, j₀, hb_eq]; group)

/-! ### 3. Main Classification Theorem for Solvable Groups in $\mathcal{D}_4$ -/

/-- If `G` is a finite solvable group with $|\mathcal{D}(G)| = 4$, then either the derived
length of `G` is at most `2` or `G` is isomorphic to $\mathrm{SL}_2(\mathbb{F}_3)$. -/
theorem prop_D_eq_four_isSolvable_derivedLength_or_sl2 {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hD : Group.nonSelfNormalizingClassCount G = 4) :
    Group.derivedLength G ≤ 2 ∨ Nonempty (G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  by_cases hdl : Group.derivedLength G ≤ 2; · exact Or.inl hdl
  right; let N := _root_.commutator G
  have hnonab : ¬ IsMulCommutative N := fun h ↦ hdl <|
    Group.derivedLength_le_two_iff_isMetabelian.mpr
      (Group.isMetabelian_iff_isMulCommutative_commutator.mpr h)
  have hbot : N ≠ ⊥ := fun hb ↦ hnonab <|
    have _ : Subsingleton N := ⟨fun a b ↦ Subtype.ext
      ((Subgroup.mem_bot.mp (hb ▸ a.2)).trans (Subgroup.mem_bot.mp (hb ▸ b.2)).symm)⟩
    inferInstance
  have _ : Nontrivial G :=
    not_subsingleton_iff_nontrivial.mp fun _ ↦ hbot (Subgroup.eq_bot_of_subsingleton _)
  have htop : N ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have hIn : Group.nonSelfNormalizingClassCountIn N ≤ 3 := by
    have := lemma_D_quotient_add hbot htop; omega
  by_cases hm : 2 ≤ (Nat.card N).primeFactors.card
  · exact False.elim (d4_multi_prime_contradiction hD hnonab hbot htop hIn hm)
  · have _ :=
      (Nat.nonempty_primeFactors.mpr ((Subgroup.one_lt_card_iff_ne_bot N).mpr hbot)).card_pos
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp (by omega : (Nat.card N).primeFactors.card = 1)
    have hp := Nat.prime_of_mem_primeFactors (hp_eq ▸ Finset.mem_singleton_self p)
    have hsum := Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCount_of_normal hbot htop
    change ∑ q ∈ (Nat.card N).primeFactors, padicValNat q (Nat.card N) ≤ _ at hsum
    rw [hp_eq, Finset.sum_singleton, hD, Nat.padicValNat_def,
      Nat.multiplicity_eq_factorization hp] at hsum
    have hN_eq : Nat.card N = p ^ (Nat.card N).factorization p := by
      simpa [hp_eq] using Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := N)).ne'
    have hgt2 : 2 < (Nat.card N).factorization p := by_contra fun hle ↦ hnonab
      (Group.derivedLength_le_one_iff_isMulCommutative.mp
        (IsPGroup.derivedLength_le_one_of_natCard_dvd_sq hp (hN_eq ▸ pow_dvd_pow p (by omega))))
    rcases (by omega : (Nat.card N).factorization p = 3 ∨
        (Nat.card N).factorization p = 4) with ha3 | ha4
    · by_cases hp2 : p = 2
      · subst hp2; exact prime_pow_eight hD hIn hbot htop hnonab hdl (by rw [hN_eq, ha3]; decide)
      · exact False.elim
          (prime_pow_three_odd hD hIn hbot htop hnonab hp hp2 (hN_eq.trans (by rw [ha3])))
    · exact False.elim (prime_pow_four hD hIn hbot htop hnonab hp (hN_eq.trans (by rw [ha4])))

end Papers.arxiv_2502_14480
