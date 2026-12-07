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

public import Papers.arxiv_2502_05821.GroupTheoryDefs

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.FieldTheory.Finiteness

/-!
# Thompson's and Laffey's Theorems and Extremal Bounds

This module formalizes Section 2 of Eberhard and Sabatini's *"Probabilistic construction of some
extremal p-groups"* (`arXiv:2502.05821v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 2.1 (ab-maximal $p$-groups)**:
  - `IsAbMaximal.commutator_le_center` (Theorem 2.1, Thompson): $G' \le Z(G)$ for any ab-maximal
    $p$-group $G$.
  - `IsAbMaximal.natCard_center_mul_cube_le_index_commutator` (Lemma 2.2):
    $|G : G'| \ge |Z(G)| p^3$ for any nonabelian ab-maximal $p$-group $G$.
  - `IsExtremalAbMaximal.commutator_eq_center`,
    `IsExtremalAbMaximal.isElemAbelian_quotient_commutator`,
    `IsExtremalAbMaximal.isElemAbelian_commutator`, `IsExtremalAbMaximal.pow_prime_sq_eq_one`,
    `IsExtremalAbMaximal.exponent_eq_prime_or_prime_sq` (Lemma 2.5).
- **Section 2.2 ($d$-maximal odd $p$-groups)**:
  - `IsDMaximal.commutator_le_center_of_odd`, `IsDMaximal.commutator_eq_frattini_of_odd`,
    `IsDMaximal.isElemAbelian_quotient_commutator_of_odd`,
    `IsDMaximal.isElemAbelian_commutator_of_odd`, `IsDMaximal.exponent_dvd_prime_sq_of_odd`
    (Theorem 2.7, Laffey).
  - `IsDMaximal.natCard_commutator_mul_sq_le_index_commutator_of_odd` (Lemma 2.8):
    $|G : G'| \ge |G'| p^2$ for any nonabelian $d$-maximal $p$-group $G$ with $p$ odd.
  - `IsExtremalDMaximal.exponent_eq_prime_sq_of_odd` (Section 2.2 Remark): any extremal
    $d$-maximal $p$-group ($p$ odd) has exponent $p^2$.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

open scoped commutatorElement

section PrivateHelpers

private lemma sup_eq_closure_union {G : Type*} [Group G] (H K : Subgroup G) :
    H ⊔ K = Subgroup.closure ((H : Set G) ∪ (K : Set G)) := by
  refine le_antisymm (sup_le (fun _ h ↦ Subgroup.subset_closure (Or.inl h))
    (fun _ h ↦ Subgroup.subset_closure (Or.inr h))) ?_
  rw [Subgroup.closure_le]
  exact Set.union_subset (fun _ h ↦ Subgroup.mem_sup_left h) (fun _ h ↦ Subgroup.mem_sup_right h)

private lemma commute_commutator_of_commute_comm {G : Type*} [Group G] {x y z : G}
    (hx1 : Commute x ⁅y, z⁆) (hy1 : Commute y ⁅x, z⁆)
    (hx2 : Commute y ⁅y, z⁆) (hy2 : Commute x ⁅x, z⁆)
    (hc12 : Commute ⁅x, z⁆ ⁅y, z⁆) : Commute ⁅x, y⁆ z := by
  have hx_pos : x * z = ⁅x, z⁆ * z * x := by rw [commutatorElement_def]; group
  have hy_pos : y * z = ⁅y, z⁆ * z * y := by rw [commutatorElement_def]; group
  have hx_inv : x⁻¹ * z = ⁅x, z⁆⁻¹ * z * x⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul]
    calc z = ⁅x, z⁆⁻¹ * (⁅x, z⁆ * z) := by group
      _ = (⁅x, z⁆⁻¹ * x) * z * x⁻¹ := by rw [commutatorElement_def]; group
      _ = x * (⁅x, z⁆⁻¹ * z * x⁻¹) := by rw [← hy2.inv_right.eq]; group
  have hy_inv : y⁻¹ * z = ⁅y, z⁆⁻¹ * z * y⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul]
    calc z = ⁅y, z⁆⁻¹ * (⁅y, z⁆ * z) := by group
      _ = (⁅y, z⁆⁻¹ * y) * z * y⁻¹ := by rw [commutatorElement_def]; group
      _ = y * (⁅y, z⁆⁻¹ * z * y⁻¹) := by rw [← hx2.inv_right.eq]; group
  calc ⁅x, y⁆ * z = x * y * x⁻¹ * (y⁻¹ * z) := by rw [commutatorElement_def]; group
    _ = x * y * (x⁻¹ * ⁅y, z⁆⁻¹) * z * y⁻¹ := by rw [hy_inv]; group
    _ = x * (y * ⁅y, z⁆⁻¹) * (x⁻¹ * z) * y⁻¹ := by rw [hx1.inv_left.inv_right.eq]; group
    _ = x * (y * ⁅y, z⁆⁻¹) * ⁅x, z⁆⁻¹ * z * x⁻¹ * y⁻¹ := by rw [hx_inv]; group
    _ = x * ⁅y, z⁆⁻¹ * (y * ⁅x, z⁆⁻¹) * z * x⁻¹ * y⁻¹ := by rw [hx2.inv_right.eq]; group
    _ = x * (⁅y, z⁆⁻¹ * ⁅x, z⁆⁻¹) * (y * z) * x⁻¹ * y⁻¹ := by rw [hy1.inv_right.eq]; group
    _ = x * (⁅x, z⁆⁻¹ * ⁅y, z⁆⁻¹) * (⁅y, z⁆ * z * y) * x⁻¹ * y⁻¹ := by
        rw [hc12.inv_left.inv_right.eq, hy_pos]
    _ = (x * ⁅x, z⁆⁻¹) * (⁅y, z⁆⁻¹ * ⁅y, z⁆) * z * y * x⁻¹ * y⁻¹ := by group
    _ = (⁅x, z⁆⁻¹ * x) * z * y * x⁻¹ * y⁻¹ := by rw [inv_mul_cancel, mul_one, hy2.inv_right.eq]
    _ = ⁅x, z⁆⁻¹ * (⁅x, z⁆ * z * x) * y * x⁻¹ * y⁻¹ := by rw [← hx_pos]; group
    _ = z * ⁅x, y⁆ := by rw [commutatorElement_def]; group

private lemma commutator_top_le_of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (h : commutator (G ⧸ N) ≤ Subgroup.center (G ⧸ N)) :
    ⁅commutator G, (⊤ : Subgroup G)⁆ ≤ N := by
  rw [Subgroup.commutator_le]
  intro u hu g _
  have huq : (u : G ⧸ N) ∈ commutator (G ⧸ N) := by
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
    exact Subgroup.mem_map_of_mem _ hu
  have hcomm : Commute (g : G ⧸ N) (u : G ⧸ N) := Subgroup.mem_center_iff.mp (h huq) g
  rw [← QuotientGroup.eq_one_iff, commutatorElement_def, QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv]
  calc (u : G ⧸ N) * (g : G ⧸ N) * (u : G ⧸ N)⁻¹ * (g : G ⧸ N)⁻¹
      = (g : G ⧸ N) * (u : G ⧸ N) * (u : G ⧸ N)⁻¹ * (g : G ⧸ N)⁻¹ := by rw [hcomm.symm.eq]
    _ = 1 := by group

private lemma isMulCommutative_commutator_of_commutator_top_le_center {G : Type*} [Group G]
    (h : ⁅commutator G, (⊤ : Subgroup G)⁆ ≤ Subgroup.center G) :
    IsMulCommutative ↥(commutator G) := by
  have hmem : ∀ z ∈ commutator G, ∀ x y : G, Commute ⁅x, y⁆ z := by
    intro z hz x y
    have hxz : ⁅x, z⁆ ∈ Subgroup.center G := by
      have h1 : ⁅z, x⁆⁻¹ ∈ Subgroup.center G :=
        Subgroup.inv_mem _ (h (Subgroup.commutator_mem_commutator hz (Subgroup.mem_top x)))
      rwa [commutatorElement_inv] at h1
    have hyz : ⁅y, z⁆ ∈ Subgroup.center G := by
      have h1 : ⁅z, y⁆⁻¹ ∈ Subgroup.center G :=
        Subgroup.inv_mem _ (h (Subgroup.commutator_mem_commutator hz (Subgroup.mem_top y)))
      rwa [commutatorElement_inv] at h1
    exact commute_commutator_of_commute_comm (Subgroup.mem_center_iff.mp hyz x)
      (Subgroup.mem_center_iff.mp hxz y) (Subgroup.mem_center_iff.mp hyz y)
      (Subgroup.mem_center_iff.mp hxz x) (Subgroup.mem_center_iff.mp hyz ⁅x, z⁆)
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  have hcomm :
      ∀ x ∈ Subgroup.closure {g | ∃ g₁ ∈ (⊤ : Subgroup G), ∃ g₂ ∈ (⊤ : Subgroup G), ⁅g₁, g₂⁆ = g},
        x * b.1 = b.1 * x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem _ hxy => obtain ⟨u, _, v, _, rfl⟩ := hxy; exact (hmem b.1 b.2 u v).eq
    | one => simp
    | mul u v _ _ hu hv => rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    | inv u _ hu => calc u⁻¹ * b.1 = u⁻¹ * (b.1 * u) * u⁻¹ := by group
        _ = b.1 * u⁻¹ := by rw [← hu]; group
  exact hcomm a.1 (by rw [← Subgroup.commutator_def]; exact a.2)

private lemma map_commutator_centralizer_le_center {G : Type*} [Group G]
    (h : ⁅commutator G, (⊤ : Subgroup G)⁆ ≤ Subgroup.center G) :
    (commutator ↥(Subgroup.centralizer (commutator G : Set G))).map
        (Subgroup.centralizer (commutator G : Set G)).subtype ≤
      commutator G ⊓ Subgroup.center G := by
  let H := Subgroup.centralizer (commutator G : Set G)
  have hcommG' : IsMulCommutative ↥(commutator G) :=
    isMulCommutative_commutator_of_commutator_top_le_center h
  refine le_inf ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]; change ⁅(⊤ : Subgroup ↥H), (⊤ : Subgroup ↥H)⁆ ≤ _
    rw [Subgroup.commutator_le]
    exact fun h₁ _ h₂ _ ↦
      Subgroup.commutator_mem_commutator (Subgroup.mem_top h₁.1) (Subgroup.mem_top h₂.1)
  · rw [Subgroup.map_le_iff_le_comap]; change ⁅(⊤ : Subgroup ↥H), (⊤ : Subgroup ↥H)⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro h₁ _ h₂ _
    rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
    intro g
    have hc1 : ⁅h₁.1, g⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top h₁.1) (Subgroup.mem_top g)
    have hc2 : ⁅h₂.1, g⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top h₂.1) (Subgroup.mem_top g)
    have hc12 : Commute ⁅h₁.1, g⁆ ⁅h₂.1, g⁆ := congrArg Subtype.val
      (@mul_comm' ↥(commutator G) _ hcommG' ⟨⁅h₁.1, g⁆, hc1⟩ ⟨⁅h₂.1, g⁆, hc2⟩)
    exact (commute_commutator_of_commute_comm (h₁.2 ⁅h₂.1, g⁆ hc2).symm
      (h₂.2 ⁅h₁.1, g⁆ hc1).symm (h₂.2 ⁅h₂.1, g⁆ hc2).symm
      (h₁.2 ⁅h₁.1, g⁆ hc1).symm hc12).symm.eq

private lemma index_centralizer_commutator_le {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hC : ⁅commutator G, (⊤ : Subgroup G)⁆ ≤ Subgroup.center G)
    (hCcard : Nat.card ↥⁅commutator G, (⊤ : Subgroup G)⁆ = p) :
    (Subgroup.centralizer (commutator G : Set G)).index ≤
      ((Subgroup.center G).subgroupOf (commutator G)).index := by
  have : Fact p.Prime := ⟨hp⟩
  let C := ⁅commutator G, (⊤ : Subgroup G)⁆
  let H := Subgroup.centralizer (commutator G : Set G)
  let Z' : Subgroup ↥(commutator G) := (Subgroup.center G).subgroupOf (commutator G)
  have hCpow : ∀ c : ↥C, c ^ p = 1 := fun c ↦ hCcard ▸ pow_card_eq_one' (x := c)
  have hmemC : ∀ (g : G) (u : ↥(commutator G)), ⁅g, u.1⁆ ∈ C := fun g u ↦ by
    have h1 : ⁅u.1, g⁆⁻¹ ∈ C :=
      Subgroup.inv_mem C (Subgroup.commutator_mem_commutator u.2 (Subgroup.mem_top g))
    rwa [commutatorElement_inv] at h1
  let pairRight (g : G) : ↥(commutator G) →* ↥C :=
    { toFun := fun u ↦ ⟨⁅g, u.1⁆, hmemC g u⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun u v ↦ Subtype.ext <| by
        have hgv : Commute u.1 ⁅g, v.1⁆ := Subgroup.mem_center_iff.mp (hC (hmemC g v)) u.1
        calc ⁅g, u.1 * v.1⁆ = ⁅g, u.1⁆ * (u.1 * ⁅g, v.1⁆ * u.1⁻¹) := by
              rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]; group
          _ = ⁅g, u.1⁆ * ⁅g, v.1⁆ := by rw [hgv.eq, mul_inv_cancel_right] }
  let pairQuotRight (g : G) : (↥(commutator G) ⧸ Z') →* ↥C :=
    QuotientGroup.lift Z' (pairRight g) fun u hu ↦ Subtype.ext <| by
      change ⁅g, u.1⁆ = 1
      rw [commutatorElement_def,
        Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hu) g]; group
  have hpair_eq : ∀ g₁ g₂ : G, pairQuotRight g₁ = pairQuotRight g₂ ↔
      (g₁ : G ⧸ H) = (g₂ : G ⧸ H) := by
    intro g₁ g₂
    rw [QuotientGroup.eq]
    simp only [MonoidHom.ext_iff, QuotientGroup.forall_mk, Subtype.ext_iff, H,
      Subgroup.mem_centralizer_iff]
    refine ⟨fun h u hu ↦ ?_, fun h ⟨u, hu⟩ ↦ ?_⟩
    · have h1 : ⁅g₁, u⁆ = ⁅g₂, u⁆ := h ⟨u, hu⟩
      rw [commutatorElement_def, commutatorElement_def] at h1
      calc u * (g₁⁻¹ * g₂) = g₁⁻¹ * (g₁ * u * g₁⁻¹ * u⁻¹) * u * g₂ := by group
        _ = g₁⁻¹ * (g₂ * u * g₂⁻¹ * u⁻¹) * u * g₂ := by rw [h1]
        _ = g₁⁻¹ * g₂ * u := by group
    · change ⁅g₁, u⁆ = ⁅g₂, u⁆
      rw [commutatorElement_def, commutatorElement_def]
      calc g₁ * u * g₁⁻¹ * u⁻¹ = g₁ * (u * (g₁⁻¹ * g₂)) * g₂⁻¹ * u⁻¹ := by group
        _ = g₂ * u * g₂⁻¹ * u⁻¹ := by rw [h u hu]; group
  let pairQuot : G ⧸ H → (↥(commutator G) ⧸ Z') →* ↥C :=
    Quotient.lift pairQuotRight fun _ _ hab ↦ (hpair_eq _ _).mpr (Quotient.sound hab)
  have hinj : Function.Injective pairQuot := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ h ↦ (hpair_eq g₁ g₂).mp h) hq
  have : Finite ((↥(commutator G) ⧸ Z') →* ↥C) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hcard1 : H.index ≤ Nat.card ((↥(commutator G) ⧸ Z') →* ↥C) := by
    rw [H.index_eq_card]; exact Nat.card_le_card_of_injective pairQuot hinj
  let Q := ↥(commutator G) ⧸ Z'
  have hcommG' : IsMulCommutative ↥(commutator G) :=
    isMulCommutative_commutator_of_commutator_top_le_center hC
  let commC : CommGroup ↥C :=
    { __ := Subgroup.toGroup C
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hC b.2) a.1) }
  let commQ : CommGroup Q :=
    { __ := QuotientGroup.Quotient.group Z'
      mul_comm := fun a b ↦ Quotient.inductionOn₂ a b fun u v ↦ by
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
          @mul_comm' ↥(commutator G) _ hcommG' u v] }
  have hQpow : ∀ q : Q, q ^ p = 1 := fun q ↦ QuotientGroup.induction_on q fun u ↦ by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
    have hp2 : ⁅g, (u ^ p).1⁆ = 1 :=
      congrArg Subtype.val (by rw [map_pow, hCpow] : pairRight g (u ^ p) = 1)
    rw [commutatorElement_def] at hp2
    calc g * (u ^ p).1 = (g * (u ^ p).1 * g⁻¹ * ((u ^ p).1)⁻¹) * (u ^ p).1 * g := by group
      _ = (u ^ p).1 * g := by rw [hp2]; simp
  have : Module (ZMod p) (Additive Q) :=
    AddCommGroup.zmodModule fun x ↦ by rw [← ofMul_toMul x, ← ofMul_pow, hQpow, ofMul_one]
  have : Module (ZMod p) (Additive ↥C) :=
    AddCommGroup.zmodModule fun x ↦ by rw [← ofMul_toMul x, ← ofMul_pow, hCpow, ofMul_one]
  have hfinC : Module.finrank (ZMod p) (Additive ↥C) = 1 := by
    have hcardAdd : Nat.card (Additive ↥C) = p ^ 1 := by
      rw [Nat.card_congr Additive.toMul, hCcard, pow_one]
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hcardAdd
    exact Nat.pow_right_injective hp.two_le hcardAdd
  let e : (Q →* ↥C) ≃ (Additive Q →ₗ[ZMod p] Additive ↥C) :=
    (@zmodLinearMapEquivMonoidHom p (Additive Q) ↥C _ _ commC _).symm
  have : Finite (Additive Q →ₗ[ZMod p] Additive ↥C) := Finite.of_equiv (Q →* ↥C) e
  have hcardHom : Nat.card (Q →* ↥C) = Z'.index := by
    rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p),
      Module.finrank_linearMap (R := ZMod p) (S := ZMod p) (M := Additive Q) (N := Additive ↥C),
      hfinC, mul_one, ← Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_congr Additive.toMul, Z'.index_eq_card]
  exact hcard1.trans_eq hcardHom

private lemma index_commutator_le_of_centralizer_subgroup {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hC : ⁅commutator G, (⊤ : Subgroup G)⁆ ≤ Subgroup.center G)
    (hCcard : Nat.card ↥⁅commutator G, (⊤ : Subgroup G)⁆ = p)
    (L : Subgroup ↥(Subgroup.centralizer (commutator G : Set G)))
    (hL : L.map (Subgroup.centralizer (commutator G : Set G)).subtype ≤
      commutator G ⊓ Subgroup.center G) :
    (commutator G).index ≤ L.index := by
  let H := Subgroup.centralizer (commutator G : Set G)
  have hcommG' : IsMulCommutative ↥(commutator G) :=
    isMulCommutative_commutator_of_commutator_top_le_center hC
  have hG'_le_H : commutator G ≤ H := fun u hu v hv ↦
    (congrArg Subtype.val (@mul_comm' ↥(commutator G) _ hcommG' ⟨u, hu⟩ ⟨v, hv⟩)).symm
  have hidx_pair : H.index ≤ ((Subgroup.center G).subgroupOf (commutator G)).index :=
    index_centralizer_commutator_le hp hC hCcard
  let L_G := L.map H.subtype
  have hZ'_le_L : ((Subgroup.center G).subgroupOf (commutator G)).index ≤
      (L_G.subgroupOf (commutator G)).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le fun u hu ↦ (hL hu).2)
  have hidx_mul : (commutator G).index = ((commutator G).subgroupOf H).index * H.index := by
    change (commutator G).index = (commutator G).relIndex H * H.index
    exact (Subgroup.relIndex_mul_index hG'_le_H).symm
  have hidx_L : L.index =
      (L_G.subgroupOf (commutator G)).index * ((commutator G).subgroupOf H).index := by
    have hsub : L_G.subgroupOf H = L :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
    rw [← hsub]
    change L_G.relIndex H = L_G.relIndex (commutator G) * (commutator G).relIndex H
    exact (Subgroup.relIndex_mul_relIndex L_G (commutator G) H
      (hL.trans inf_le_left) hG'_le_H).symm
  rw [hidx_mul, hidx_L, mul_comm (L_G.subgroupOf (commutator G)).index]
  exact Nat.mul_le_mul_left _ (hidx_pair.trans hZ'_le_L)

private lemma sup_isMulCommutative_of_commute {G : Type*} [Group G] {H K : Subgroup G}
    (hH : IsMulCommutative ↥H) (hK : IsMulCommutative ↥K)
    (hHK : ∀ a ∈ H, ∀ b ∈ K, Commute a b) :
    IsMulCommutative ↥(H ⊔ K) := by
  have hsup := sup_eq_closure_union H K
  have hset : ∀ a ∈ (H : Set G) ∪ (K : Set G), ∀ b ∈ (H : Set G) ∪ (K : Set G), Commute a b := by
    rintro a (ha | ha) b (hb | hb)
    · exact congrArg Subtype.val (@mul_comm' ↥H _ hH ⟨a, ha⟩ ⟨b, hb⟩)
    · exact hHK a ha b hb
    · exact (hHK b hb a ha).symm
    · exact congrArg Subtype.val (@mul_comm' ↥K _ hK ⟨a, ha⟩ ⟨b, hb⟩)
  have hcl1 : ∀ a ∈ (H : Set G) ∪ (K : Set G),
      ∀ b ∈ Subgroup.closure ((H : Set G) ∪ (K : Set G)), Commute a b := by
    intro a ha b hb
    induction hb using Subgroup.closure_induction with
    | mem y hy => exact hset a ha y hy
    | one => exact Commute.one_right a
    | mul u v _ _ hu hv => exact hu.mul_right hv
    | inv u _ hu => exact hu.inv_right
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  have hb : b.1 ∈ Subgroup.closure ((H : Set G) ∪ (K : Set G)) := by rw [← hsup]; exact b.2
  have hall : ∀ u ∈ Subgroup.closure ((H : Set G) ∪ (K : Set G)), u * b.1 = b.1 * u := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem y hy => exact (hcl1 y hy b.1 hb).eq
    | one => simp
    | mul w₁ w₂ _ _ hw₁ hw₂ => rw [mul_assoc, hw₂, ← mul_assoc, hw₁, mul_assoc]
    | inv w _ hw => calc w⁻¹ * b.1 = w⁻¹ * (b.1 * w) * w⁻¹ := by group
        _ = b.1 * w⁻¹ := by rw [← hw]; group
  exact hall a.1 (by rw [← hsup]; exact a.2)

private lemma odd_prime_dvd_choose_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ p.choose 2 := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  rw [Nat.choose_two_right, show p - 1 = 2 * m by omega, mul_comm 2 m, ← mul_assoc,
    Nat.mul_div_cancel _ (by omega)]
  exact dvd_mul_right p m

private lemma mul_pow_eq_commutator_choose_mul {G : Type*} [Group G] {x y : G}
    (hc : ⁅y, x⁆ ∈ Subgroup.center G) (k : ℕ) :
    (x * y) ^ k = ⁅y, x⁆ ^ k.choose 2 * x ^ k * y ^ k := by
  have hyx : ∀ m : ℕ, y ^ m * x = ⁅y, x⁆ ^ m * x * y ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hcomm : Commute ⁅y, x⁆ (y ^ m) := (Subgroup.mem_center_iff.mp hc (y ^ m)).symm
      calc y ^ (m + 1) * x = (y ^ m * ⁅y, x⁆) * x * y := by
            rw [pow_succ, mul_assoc, commutatorElement_def]; group
        _ = (⁅y, x⁆ * y ^ m) * x * y := by rw [← hcomm.eq]
        _ = ⁅y, x⁆ * (⁅y, x⁆ ^ m * x * y ^ m) * y := by rw [← ih]; group
        _ = ⁅y, x⁆ ^ (m + 1) * x * y ^ (m + 1) := by rw [pow_succ', pow_succ]; group
  induction k with
  | zero => simp
  | succ k ih =>
    have hcomm : Commute (⁅y, x⁆ ^ k) (x ^ k) :=
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc k) (x ^ k)).symm
    calc (x * y) ^ (k + 1) = ⁅y, x⁆ ^ k.choose 2 * x ^ k * (y ^ k * x) * y := by
          rw [pow_succ, ih]; group
      _ = ⁅y, x⁆ ^ k.choose 2 * (x ^ k * ⁅y, x⁆ ^ k) * x * (y ^ k * y) := by rw [hyx k]; group
      _ = ⁅y, x⁆ ^ (k.choose 2 + k) * (x ^ k * x) * y ^ (k + 1) := by
          rw [hcomm.symm.eq, ← pow_succ, pow_add]; group
      _ = ⁅y, x⁆ ^ (k + 1).choose 2 * x ^ (k + 1) * y ^ (k + 1) := by
          rw [← pow_succ, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma mul_pow_prime_eq_of_commutator_center_pow {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hp2 : p ≠ 2) {x y : G}
    (hc : ⁅y, x⁆ ∈ Subgroup.center G) (hcp : ⁅y, x⁆ ^ p = 1) :
    (x * y) ^ p = x ^ p * y ^ p := by
  rw [mul_pow_eq_commutator_choose_mul hc p]
  obtain ⟨m, hm⟩ := odd_prime_dvd_choose_two hp hp2
  rw [hm, pow_mul, hcp, one_pow, one_mul]

private lemma isElemAbelian_of_isDMaximal_of_isMulCommutative {p : ℕ} {Q : Type*} [Group Q]
    (hp : p.Prime) (hP : IsPGroup p Q) (hD : IsDMaximal Q) [IsMulCommutative Q] :
    (⊤ : Subgroup Q).IsElemAbelian p := by
  have : Finite Q := hD.finite
  have : Fact p.Prime := ⟨hp⟩
  let Ω := (⊤ : Subgroup Q).ohm p 1
  have hΩ_eq : Ω = ⊤ := by
    by_contra hne
    have hlt : Ω < ⊤ := lt_top_iff_ne_top.mpr hne
    have hΩel : Ω.IsElemAbelian p :=
      ⟨inferInstance, fun x hx ↦ pow_one p ▸ (Subgroup.mem_ohm_iff_pow_eq_one.mp hx).2⟩
    have hfratΩ : frattini ↥Ω = ⊥ := (hP.to_subgroup Ω).frattini_eq_bot_iff.mpr
      ⟨inferInstance, fun x ↦ Subtype.ext (hΩel.2 x.1 x.2)⟩
    have hfratQ : frattini Q = (⊤ : Subgroup Q).agemo p 1 := hP.frattini_eq_top_agemo_one
    have hidx_eq : (frattini ↥Ω).index = (frattini Q).index := by
      rw [hfratΩ, Subgroup.index_bot, hfratQ]
      have hmul := Subgroup.natCard_top_ohm_mul_natCard_top_agemo (G := Q) p 1
      rw [← ((⊤ : Subgroup Q).agemo p 1).card_mul_index, mul_comm] at hmul
      exact mul_left_cancel₀ (Nat.ne_of_gt Nat.card_pos) hmul
    exact Nat.ne_of_lt (hD.lt_index_frattini_of_isPGroup hp hP hlt) hidx_eq
  refine ⟨inferInstance, fun q _ ↦ ?_⟩
  have hq : q ∈ Ω := hΩ_eq ▸ Subgroup.mem_top q
  simpa using (Subgroup.mem_ohm_iff_pow_eq_one.mp hq).2

end PrivateHelpers

/-! ### Section 2.1: Thompson's theorem and extremal ab-maximal $p$-groups -/

section AbMaximalSection

universe u

/-- **Theorem 2.1 (Thompson)**: If $G$ is an ab-maximal $p$-group ($p$ prime), then
$G' \le Z(G)$. -/
theorem IsAbMaximal.commutator_le_center {p : ℕ} {G : Type u} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) (hG : IsAbMaximal G) :
    commutator G ≤ Subgroup.center G := by
  have hmain : ∀ (n : ℕ) (G : Type u) [Group G],
      Nat.card G = n → IsPGroup p G → IsAbMaximal G → commutator G ≤ Subgroup.center G := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G _ hcard hP hG
      have : Finite G := hG.finite
      have : Fact p.Prime := ⟨hp⟩
      by_contra hnot
      have : (commutator G).Normal := Subgroup.commutator_normal ⊤ ⊤
      let C : Subgroup G := ⁅commutator G, (⊤ : Subgroup G)⁆
      have hC_le_comm : C ≤ commutator G := Subgroup.commutator_le_left (commutator G) ⊤
      have hC_norm : C.Normal := Subgroup.commutator_normal (commutator G) ⊤
      have hC_ne : C ≠ ⊥ := fun hbot ↦ hnot fun u hu ↦ Subgroup.mem_center_iff.mpr fun g ↦ by
        have h1 : ⁅u, g⁆ = 1 := by
          rw [← Subgroup.mem_bot, ← hbot]
          exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top g)
        rw [commutatorElement_def] at h1
        calc g * u = (u * g * u⁻¹ * g⁻¹)⁻¹ * u * g := by group
          _ = u * g := by rw [h1]; simp
      have hC_le_center : C ≤ Subgroup.center G := by
        by_contra hCnot
        obtain ⟨K, hK_le, _, hK_card⟩ := hP.exists_le_inf_center_card_eq_prime hC_ne
        have hlt_card : Nat.card (G ⧸ K) < n := by
          rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup K, hK_card]
          have : 0 < Nat.card (G ⧸ K) := Nat.card_pos
          nlinarith [hp.two_le]
        have hIH := ih (Nat.card (G ⧸ K)) hlt_card (G ⧸ K) rfl
          (hP.to_quotient K) (hG.quotient (hK_le.trans (inf_le_left.trans hC_le_comm)))
        exact hCnot ((commutator_top_le_of_quotient K hIH).trans (hK_le.trans inf_le_right))
      obtain ⟨b, hb⟩ := (hP.to_subgroup C).exists_card_eq
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
        rw [hb0, pow_zero] at hb
        have : Subsingleton ↥C := Finite.card_le_one_iff_subsingleton.mp hb.le
        exact hC_ne (Subgroup.ext fun x ↦
          ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥C) 1),
           fun hx ↦ hx ▸ C.one_mem⟩)
      obtain ⟨N, _, _, hN_le_C, hN_card⟩ :=
        hP.exists_normal_between_card_eq_pow (M := ⊥) (N := C) bot_le
          (a := 0) (b := b) (k := b - 1) (by simp) hb (Nat.zero_le _) (Nat.sub_le b 1)
      have hC_eq_mul : Nat.card ↥C = p * Nat.card ↥N := by
        rw [hb, hN_card, ← pow_succ', Nat.sub_add_cancel hb_pos]
      have hN_bot : N = ⊥ := by
        by_contra hN_ne
        have : Nontrivial ↥N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN_ne
        have hlt_card : Nat.card (G ⧸ N) < n := by
          rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
          have : 0 < Nat.card (G ⧸ N) := Nat.card_pos
          have : 1 < Nat.card ↥N := Finite.one_lt_card
          nlinarith
        have hIH := ih (Nat.card (G ⧸ N)) hlt_card (G ⧸ N) rfl
          (hP.to_quotient N) (hG.quotient (hN_le_C.trans hC_le_comm))
        have hle_card : Nat.card ↥C ≤ Nat.card ↥N :=
          Subgroup.card_le_of_le (commutator_top_le_of_quotient N hIH)
        have : 0 < Nat.card ↥N := Nat.card_pos
        nlinarith [hp.two_le]
      have hC_card : Nat.card ↥C = p := by
        rw [hC_eq_mul, hN_bot, Subgroup.card_bot, mul_one]
      let H := Subgroup.centralizer (commutator G : Set G)
      have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hnot fun u hu ↦
        Subgroup.mem_center_iff.mpr fun g ↦ ((htop ▸ Subgroup.mem_top g : g ∈ H) u hu).symm
      have hge := index_commutator_le_of_centralizer_subgroup hp hC_le_center hC_card
        (commutator ↥H) (map_commutator_centralizer_le_center hC_le_center)
      exact Nat.not_lt_of_ge hge (hG.index_commutator_lt hH_lt)
  exact hmain (Nat.card G) G rfl hP hG

/-- **Lemma 2.2**: For any nonabelian ab-maximal $p$-group $G$ ($p$ prime),
$|G : G'| \ge |Z(G)| p^3$. -/
theorem IsAbMaximal.natCard_center_mul_cube_le_index_commutator {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hP : IsPGroup p G) (hnoncomm : ¬ IsMulCommutative G) (hG : IsAbMaximal G) :
    Nat.card (Subgroup.center G) * p ^ 3 ≤ (commutator G).index := by
  have : Finite G := hG.finite
  have : Fact p.Prime := ⟨hp⟩
  let S : Set (Subgroup G) := {K | IsMulCommutative ↥K}
  obtain ⟨A, hAcomm, hAmax⟩ := S.toFinite.exists_maximal ⟨⊥, inferInstance⟩
  have : IsMulCommutative ↥A := hAcomm
  have hZ_le_A : Subgroup.center G ≤ A := fun z hz ↦ by
    have hcomm : IsMulCommutative ↥(A ⊔ Subgroup.zpowers z) :=
      sup_isMulCommutative_of_commute hAcomm inferInstance fun a _ b hb ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
        exact Commute.zpow_right (Subgroup.mem_center_iff.mp hz a) k
    rw [← le_antisymm (hAmax hcomm le_sup_left) le_sup_left]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
  have hcent_A : Subgroup.centralizer (A : Set G) = A := by
    refine le_antisymm (fun x hx ↦ ?_) fun a ha b hb ↦
      congrArg Subtype.val (@mul_comm' ↥A _ hAcomm ⟨b, hb⟩ ⟨a, ha⟩)
    have hcomm : IsMulCommutative ↥(A ⊔ Subgroup.zpowers x) :=
      sup_isMulCommutative_of_commute hAcomm inferInstance fun a ha b hb ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
        exact Commute.zpow_right (hx a ha) k
    rw [← le_antisymm (hAmax hcomm le_sup_left) le_sup_left]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
  have hA_lt : A < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hnoncomm
    ⟨⟨fun a b ↦ congrArg Subtype.val
      (@mul_comm' ↥A _ hAcomm ⟨a, htop ▸ Subgroup.mem_top a⟩ ⟨b, htop ▸ Subgroup.mem_top b⟩)⟩⟩
  let Z_A : Subgroup ↥A := (Subgroup.center G).subgroupOf A
  let Q_A := ↥A ⧸ Z_A
  have hnotCyc : ¬ IsCyclic Q_A := by
    intro hcyc
    obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Q_A)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have hcent_a : Subgroup.centralizer ({a.1} : Set G) = A := by
      refine le_antisymm (fun x hx ↦ ?_) fun b hb y hy ↦ by
        rw [Set.mem_singleton_iff] at hy; subst hy
        exact congrArg Subtype.val (@mul_comm' ↥A _ hAcomm a ⟨b, hb⟩)
      rw [← hcent_A, Subgroup.mem_centralizer_iff]
      intro b hb
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hq (⟨b, hb⟩ : ↥A))
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hk
      have hb_eq : b = a.1 ^ k * ((a ^ k)⁻¹ * ⟨b, hb⟩).1 := by simp
      rw [hb_eq]
      have hxa : Commute x a.1 := (hx a.1 (Set.mem_singleton a.1)).symm
      exact ((hxa.zpow_right k).mul_right (Subgroup.mem_center_iff.mp hk x)).symm
    let f : G → ↥(commutator G) := fun g ↦
      ⟨⁅g, a.1⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top a.1)⟩
    have hfeq : ∀ g₁ g₂ : G, f g₁ = f g₂ ↔ (g₁ : G ⧸ A) = (g₂ : G ⧸ A) := by
      intro g₁ g₂
      rw [QuotientGroup.eq, ← hcent_a, Subtype.ext_iff, Subgroup.mem_centralizer_iff]
      refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
      · rw [Set.mem_singleton_iff] at hy; subst hy
        change ⁅g₁, a.1⁆ = ⁅g₂, a.1⁆ at h
        rw [commutatorElement_def, commutatorElement_def] at h
        calc a.1 * (g₁⁻¹ * g₂) = g₁⁻¹ * (g₁ * a.1 * g₁⁻¹ * a.1⁻¹) * a.1 * g₂ := by group
          _ = g₁⁻¹ * (g₂ * a.1 * g₂⁻¹ * a.1⁻¹) * a.1 * g₂ := by rw [h]
          _ = g₁⁻¹ * g₂ * a.1 := by group
      · change ⁅g₁, a.1⁆ = ⁅g₂, a.1⁆
        rw [commutatorElement_def, commutatorElement_def]
        have h2 : a.1 * (g₁⁻¹ * g₂) = g₁⁻¹ * g₂ * a.1 := h a.1 (Set.mem_singleton a.1)
        calc g₁ * a.1 * g₁⁻¹ * a.1⁻¹ = g₁ * (a.1 * (g₁⁻¹ * g₂)) * g₂⁻¹ * a.1⁻¹ := by group
          _ = g₁ * (g₁⁻¹ * g₂ * a.1) * g₂⁻¹ * a.1⁻¹ := by rw [h2]
          _ = g₂ * a.1 * g₂⁻¹ * a.1⁻¹ := by group
    let fq : G ⧸ A → ↥(commutator G) :=
      Quotient.lift f fun _ _ hab ↦ (hfeq _ _).mpr (Quotient.sound hab)
    have hfinj : Function.Injective fq := fun q₁ q₂ hq ↦
      Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ h ↦ (hfeq g₁ g₂).mp h) hq
    have hidxA : A.index ≤ Nat.card ↥(commutator G) := by
      rw [A.index_eq_card]; exact Nat.card_le_card_of_injective fq hfinj
    have hGcard1 : Nat.card G ≤ Nat.card ↥A * Nat.card ↥(commutator G) := by
      rw [← A.card_mul_index]; exact Nat.mul_le_mul_left _ hidxA
    rw [← (commutator G).card_mul_index] at hGcard1
    have hidx_ge : (commutator G).index ≤ (commutator ↥A).index := by
      rw [commutator_eq_bot (G := ↥A), Subgroup.index_bot]
      have : 0 < Nat.card ↥(commutator G) := Nat.card_pos
      nlinarith
    exact Nat.not_lt_of_ge hidx_ge (hG.index_commutator_lt hA_lt)
  have hrankQ : 2 ≤ Group.rank Q_A := by
    by_contra hlt; exact hnotCyc (Group.isCyclic_iff_rank_le_one.mpr (by omega))
  have hPQ : IsPGroup p Q_A := (hP.to_subgroup A).to_quotient Z_A
  have hcardQ : p ^ 2 ≤ Nat.card Q_A := by
    calc p ^ 2 ≤ p ^ Group.rank Q_A := Nat.pow_le_pow_right hp.pos hrankQ
      _ = (frattini Q_A).index := hPQ.index_frattini_eq_pow_rank.symm
      _ ≤ Nat.card Q_A := by
        rw [← (frattini Q_A).card_mul_index]; exact Nat.le_mul_of_pos_left _ Nat.card_pos
  have hAcard : Nat.card ↥(Subgroup.center G) * p ^ 2 ≤ Nat.card ↥A := by
    have hrel_mul := Subgroup.relIndex_mul_card (H := Subgroup.center G) (K := A)
    rw [inf_of_le_left hZ_le_A] at hrel_mul
    change Z_A.index * Nat.card ↥(Subgroup.center G) = Nat.card ↥A at hrel_mul
    rw [← hrel_mul, Z_A.index_eq_card, mul_comm]
    exact Nat.mul_le_mul_right _ hcardQ
  have hlt_idx : Nat.card ↥(Subgroup.center G) * p ^ 2 < (commutator G).index := by
    calc Nat.card ↥(Subgroup.center G) * p ^ 2 ≤ Nat.card ↥A := hAcard
      _ = (commutator ↥A).index := by rw [commutator_eq_bot (G := ↥A), Subgroup.index_bot]
      _ < (commutator G).index := hG.index_commutator_lt hA_lt
  obtain ⟨a, ha⟩ := (hP.to_subgroup (Subgroup.center G)).exists_card_eq
  obtain ⟨b, hb⟩ := (hP.to_quotient (commutator G)).exists_card_eq
  rw [(commutator G).index_eq_card, hb] at hlt_idx ⊢
  rw [ha, ← pow_add] at hlt_idx ⊢
  exact Nat.pow_le_pow_right hp.pos
    (by have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_idx; omega)

/-- **Lemma 2.4 (1)**: In an extremal ab-maximal $p$-group $G$ ($p$ prime), $G' = Z(G)$. -/
theorem IsExtremalAbMaximal.commutator_eq_center {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : IsExtremalAbMaximal p G) :
    commutator G = Subgroup.center G := by
  have : Finite G := hG.finite
  refine Subgroup.eq_of_le_of_card_ge
    (hG.isAbMaximal.commutator_le_center hp hG.isPGroup) ?_
  have hle := IsAbMaximal.natCard_center_mul_cube_le_index_commutator
    hp hG.isPGroup hG.not_isMulCommutative hG.isAbMaximal
  rw [hG.index_commutator_eq] at hle
  exact Nat.le_of_mul_le_mul_right hle (pow_pos hp.pos 3)

/-- **Lemma 2.4 (2a)**: In an extremal ab-maximal $p$-group $G$ ($p$ prime), $G / G'$ is
elementary abelian. -/
theorem IsExtremalAbMaximal.isElemAbelian_quotient_commutator {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : IsExtremalAbMaximal p G) :
    (⊤ : Subgroup (G ⧸ commutator G)).IsElemAbelian p := by
  have : Finite G := hG.finite
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨inferInstance, fun q _ ↦ ?_⟩
  by_contra hqpow
  have hPQ : IsPGroup p (G ⧸ commutator G) := hG.isPGroup.to_quotient (commutator G)
  obtain ⟨m, hm⟩ := hPQ q
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hm)
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hkgt
    · have hk0' : k = 0 := by omega
      rw [hk0', pow_zero] at hk
      rw [orderOf_eq_one_iff.mp hk, one_pow] at hqpow
      exact absurd rfl hqpow
    · rw [pow_one] at hk; rw [← hk, pow_orderOf_eq_one] at hqpow; exact absurd rfl hqpow
    · omega
  let x₀ : G ⧸ commutator G := q ^ (p ^ (k - 2))
  have hx₀_ord : orderOf x₀ = p ^ 2 := by
    rw [orderOf_pow' q (pow_ne_zero _ hp.ne_zero), hk,
      Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega : k - 2 ≤ k)),
      Nat.pow_div (by omega : k - 2 ≤ k) hp.pos]
    congr 1; omega
  obtain ⟨x, hx_mk⟩ := QuotientGroup.mk_surjective x₀
  have hZeq : commutator G = Subgroup.center G := hG.commutator_eq_center hp
  let φ : G →* ↥(commutator G) :=
    { toFun := fun y ↦
        ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun y₁ y₂ ↦ Subtype.ext <| by
        have hmemZ : ⁅x, y₂⁆ ∈ Subgroup.center G := hZeq ▸
          Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y₂)
        have hcomm : Commute y₁ ⁅x, y₂⁆ := Subgroup.mem_center_iff.mp hmemZ y₁
        calc ⁅x, y₁ * y₂⁆ = ⁅x, y₁⁆ * (y₁ * ⁅x, y₂⁆ * y₁⁻¹) := by
              rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]; group
          _ = ⁅x, y₁⁆ * ⁅x, y₂⁆ := by rw [hcomm.eq, mul_inv_cancel_right] }
  let ψ : (G ⧸ commutator G) →* ↥(commutator G) :=
    QuotientGroup.lift (commutator G) φ fun y hy ↦ Subtype.ext <| by
      change ⁅x, y⁆ = 1
      rw [commutatorElement_def, Subgroup.mem_center_iff.mp (hZeq ▸ hy) x]; group
  have hcard_ψ : Nat.card ↥ψ.ker * Nat.card ↥ψ.range =
      Nat.card ↥(commutator G) * p ^ 3 := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv,
      ← ψ.ker.index_eq_card, ψ.ker.card_mul_index, ← (commutator G).index_eq_card,
      hG.index_commutator_eq]
  have hrange_le : Nat.card ↥ψ.range ≤ Nat.card ↥(commutator G) := Finite.card_subtype_le _
  have hker_ge : p ^ 3 ≤ Nat.card ↥ψ.ker := by
    have : 0 < Nat.card ↥(commutator G) := Nat.card_pos
    have : 0 < Nat.card ↥ψ.range := Nat.card_pos
    nlinarith
  have hx₀_mem : x₀ ∈ ψ.ker := by
    rw [← hx_mk, MonoidHom.mem_ker]; exact Subtype.ext (by change ⁅x, x⁆ = 1; simp)
  have hzpow_card : Nat.card ↥(Subgroup.zpowers x₀) = p ^ 2 :=
    (Nat.card_zpowers x₀).trans hx₀_ord
  have hzpow_lt : Subgroup.zpowers x₀ < ψ.ker :=
    lt_of_le_of_ne (Subgroup.zpowers_le.mpr hx₀_mem) fun heq ↦ by
      rw [← heq, hzpow_card] at hker_ge; nlinarith [hp.two_le]
  obtain ⟨y₀, hy₀_ker, hy₀_not⟩ := IsConcreteLE.exists_of_lt hzpow_lt
  obtain ⟨y, hy_mk⟩ := QuotientGroup.mk_surjective y₀
  let L : Subgroup (G ⧸ commutator G) := Subgroup.zpowers x₀ ⊔ Subgroup.zpowers y₀
  let K : Subgroup G := L.comap (QuotientGroup.mk' (commutator G))
  have hKcomm : IsMulCommutative ↥K := by
    have hL_eq : L = Subgroup.closure {(x₀ : G ⧸ commutator G), y₀} := by
      refine le_antisymm
        (sup_le (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert _ _)))
          (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)))) ?_
      rw [Subgroup.closure_le]
      rintro z (rfl | hz)
      · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers x₀)
      · rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact Subgroup.mem_sup_right (Subgroup.mem_zpowers y₀)
    have hmap :
        (Subgroup.closure ({x, y} : Set G)).map (QuotientGroup.mk' (commutator G)) = L := by
      rw [MonoidHom.map_closure, hL_eq]; congr 1; ext z; simp [hx_mk, hy_mk, eq_comm]
    have hK_eq : K = commutator G ⊔ Subgroup.closure {x, y} := by
      have hcomap := congrArg (Subgroup.comap (QuotientGroup.mk' (commutator G))) hmap
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm] at hcomap; exact hcomap.symm
    have hcl_comm : IsMulCommutative ↥(Subgroup.closure ({x, y} : Set G)) := by
      have hxy : Commute x y := by
        have h1 : ⁅x, y⁆ = 1 := congrArg Subtype.val (hy_mk ▸ hy₀_ker)
        rw [commutatorElement_def] at h1
        calc x * y = (x * y * x⁻¹ * y⁻¹) * y * x := by group
          _ = y * x := by rw [h1]; simp
      refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
      have h1 : ∀ u ∈ ({x, y} : Set G), ∀ v ∈ ({x, y} : Set G), Commute u v := by
        rintro u (rfl | hu) v (rfl | hv)
        · rfl
        · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact hxy
        · rw [Set.mem_singleton_iff] at hu; rw [hu]; exact hxy.symm
        · rw [Set.mem_singleton_iff] at hu hv; rw [hu, hv]
      have h2 : ∀ u ∈ ({x, y} : Set G), ∀ v ∈ Subgroup.closure ({x, y} : Set G), Commute u v := by
        intro u hu v hv
        induction hv using Subgroup.closure_induction with
        | mem z hz => exact h1 u hu z hz
        | one => exact Commute.one_right u
        | mul w₁ w₂ _ _ hw₁ hw₂ => exact hw₁.mul_right hw₂
        | inv w _ hw => exact hw.inv_right
      have hall : ∀ u ∈ Subgroup.closure ({x, y} : Set G), u * b.1 = b.1 * u := by
        intro u hu
        induction hu using Subgroup.closure_induction with
        | mem z hz => exact (h2 z hz b.1 b.2).eq
        | one => simp
        | mul w₁ w₂ _ _ hw₁ hw₂ => rw [mul_assoc, hw₂, ← mul_assoc, hw₁, mul_assoc]
        | inv w _ hw => calc w⁻¹ * b.1 = w⁻¹ * (b.1 * w) * w⁻¹ := by group
            _ = b.1 * w⁻¹ := by rw [← hw]; group
      exact hall a.1 a.2
    have hcommG' : IsMulCommutative ↥(commutator G) := by
      rw [hZeq]; exact ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1)⟩⟩
    rw [hK_eq]
    exact sup_isMulCommutative_of_commute hcommG' hcl_comm fun z hz c _ ↦
      (Subgroup.mem_center_iff.mp (hZeq ▸ hz) c).symm
  have hL_lt : Subgroup.zpowers x₀ < L := lt_of_le_of_ne le_sup_left fun heq ↦
    hy₀_not (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers y₀))
  obtain ⟨cL, hcL⟩ := (hPQ.to_subgroup L).exists_card_eq
  have hcL_ge : 3 ≤ cL := by
    have hlt_pow : p ^ 2 < p ^ cL := by
      rw [← hzpow_card, ← hcL]
      exact Nat.lt_of_le_of_ne (Subgroup.card_le_of_le hL_lt.le) fun heq ↦
        hL_lt.ne (Subgroup.eq_of_le_of_card_ge hL_lt.le heq.ge)
    have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_pow; omega
  have hK_card : Nat.card ↥(commutator G) * p ^ 3 ≤ Nat.card ↥K := by
    have hrel := Subgroup.relIndex_ker (QuotientGroup.mk' (commutator G)) (K := K)
    rw [QuotientGroup.ker_mk', Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective (commutator G))] at hrel
    have hmul := Subgroup.relIndex_mul_card (H := commutator G) (K := K)
    rw [inf_of_le_left (QuotientGroup.le_comap_mk' (commutator G) L), hrel, mul_comm] at hmul
    rw [← hmul, hcL]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hcL_ge)
  have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hG.not_isMulCommutative
    ⟨⟨fun a b ↦ congrArg Subtype.val
      (@mul_comm' ↥K _ hKcomm ⟨a, htop ▸ Subgroup.mem_top a⟩ ⟨b, htop ▸ Subgroup.mem_top b⟩)⟩⟩
  have hidxK : (commutator G).index ≤ (commutator ↥K).index := by
    rw [commutator_eq_bot (G := ↥K), Subgroup.index_bot, hG.index_commutator_eq]; exact hK_card
  exact Nat.not_lt_of_ge hidxK (hG.isAbMaximal.index_commutator_lt hK_lt)

/-- **Lemma 2.4 (2b)**: In an extremal ab-maximal $p$-group $G$ ($p$ prime), $G'$ is
elementary abelian. -/
theorem IsExtremalAbMaximal.isElemAbelian_commutator {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : IsExtremalAbMaximal p G) :
    (commutator G).IsElemAbelian p := by
  have hZeq : commutator G = Subgroup.center G := hG.commutator_eq_center hp
  have hquot := hG.isElemAbelian_quotient_commutator hp
  have hcommG' : IsMulCommutative ↥(commutator G) := by
    rw [hZeq]; exact ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1)⟩⟩
  refine ⟨hcommG', fun z hz ↦ ?_⟩
  have hpow_cl :
      ∀ w ∈ Subgroup.closure {g | ∃ g₁ ∈ (⊤ : Subgroup G), ∃ g₂ ∈ (⊤ : Subgroup G), ⁅g₁, g₂⁆ = g},
        w ^ p = 1 := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem _ hxy =>
      obtain ⟨x, _, y, _, rfl⟩ := hxy
      have hxpZ : x ^ p ∈ Subgroup.center G := hZeq ▸
        (QuotientGroup.eq_one_iff (x ^ p)).mp
          (by rw [QuotientGroup.mk_pow]; exact hquot.2 _ (Subgroup.mem_top _))
      have hcZ : ⁅x, y⁆ ∈ Subgroup.center G := hZeq ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      have hpow_comm : ∀ k : ℕ, ⁅x, y⁆ ^ k * y = x ^ k * y * (x ^ k)⁻¹ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hcomm : Commute ⁅x, y⁆ (x ^ k) := (Subgroup.mem_center_iff.mp hcZ (x ^ k)).symm
          calc ⁅x, y⁆ ^ (k + 1) * y = (⁅x, y⁆ * x ^ k) * y * (x ^ k)⁻¹ := by
                rw [pow_succ', mul_assoc, ih]; group
            _ = x ^ k * (⁅x, y⁆ * y) * (x ^ k)⁻¹ := by rw [hcomm.eq]; group
            _ = x ^ (k + 1) * y * (x ^ (k + 1))⁻¹ := by
                rw [commutatorElement_def, pow_succ', mul_inv_rev]; group
      have h1 := hpow_comm p
      rw [(Subgroup.mem_center_iff.mp hxpZ y).symm] at h1
      calc ⁅x, y⁆ ^ p = (⁅x, y⁆ ^ p * y) * y⁻¹ := by group
        _ = (y * x ^ p * (x ^ p)⁻¹) * y⁻¹ := by rw [h1]
        _ = 1 := by group
    | one => exact one_pow p
    | mul u v hu hv hpu hpv =>
      have huG' : u ∈ commutator G := by
        rw [_root_.commutator_def, Subgroup.commutator_def]; exact hu
      have hvG' : v ∈ commutator G := by
        rw [_root_.commutator_def, Subgroup.commutator_def]; exact hv
      have huv : Commute u v :=
        congrArg Subtype.val (@mul_comm' ↥(commutator G) _ hcommG' ⟨u, huG'⟩ ⟨v, hvG'⟩)
      rw [huv.mul_pow, hpu, hpv, mul_one]
    | inv u _ hpu => rw [inv_pow, hpu, inv_one]
  exact hpow_cl z (by rw [← Subgroup.commutator_def]; exact hz)

/-- Every element $g$ of an extremal ab-maximal $p$-group $G$ satisfies $g^{p^2} = 1$. -/
theorem IsExtremalAbMaximal.pow_prime_sq_eq_one {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : IsExtremalAbMaximal p G) (g : G) :
    g ^ (p ^ 2) = 1 := by
  have hgp : g ^ p ∈ commutator G := (QuotientGroup.eq_one_iff _).mp
    (by rw [QuotientGroup.mk_pow]
        exact (hG.isElemAbelian_quotient_commutator hp).2 _ (Subgroup.mem_top _))
  rw [sq, pow_mul]
  exact (hG.isElemAbelian_commutator hp).2 (g ^ p) hgp

/-- **Lemma 2.4 (3)**: An extremal ab-maximal $p$-group $G$ ($p$ prime) has exponent $p$ or
$p^2$. -/
theorem IsExtremalAbMaximal.exponent_eq_prime_or_prime_sq {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : IsExtremalAbMaximal p G) :
    Monoid.exponent G = p ∨ Monoid.exponent G = p ^ 2 := by
  obtain ⟨k, hk2, hkeq⟩ := (Nat.dvd_prime_pow hp).mp
    (Monoid.exponent_dvd_of_forall_pow_eq_one (hG.pow_prime_sq_eq_one hp))
  interval_cases k
  · rw [pow_zero] at hkeq
    exfalso
    refine hG.not_isMulCommutative ⟨⟨fun a b ↦ ?_⟩⟩
    have ha : a = 1 := by have h1 := Monoid.pow_exponent_eq_one a; rwa [hkeq, pow_one] at h1
    have hb : b = 1 := by have h1 := Monoid.pow_exponent_eq_one b; rwa [hkeq, pow_one] at h1
    rw [ha, hb]
  · left; simpa using hkeq
  · right; exact hkeq

end AbMaximalSection

/-! ### Section 2.2: Laffey's theorem and extremal $d$-maximal odd $p$-groups -/

section DMaximalSection

universe v

private lemma laffey_inductive_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ (n : ℕ) (G : Type v) [Group G],
      Nat.card G = n → IsPGroup p G → IsDMaximal G →
        commutator G ≤ Subgroup.center G ∧ (commutator G).agemo p 1 = ⊥ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hcard hP hD
    have : Finite G := hD.finite
    have : Fact p.Prime := ⟨hp⟩
    by_contra hnot
    have hG'_norm : (commutator G).Normal := Subgroup.commutator_normal ⊤ ⊤
    let C : Subgroup G := ⁅commutator G, (⊤ : Subgroup G)⁆
    let A₁ : Subgroup G := (commutator G).agemo p 1
    let M : Subgroup G := C ⊔ A₁
    have hC_le_G' : C ≤ commutator G := Subgroup.commutator_le_left (commutator G) ⊤
    have hA₁_le_G' : A₁ ≤ commutator G := Subgroup.agemo_le_self
    have hA₁_le_frat : A₁ ≤ frattini G := hA₁_le_G'.trans hP.commutator_le_frattini
    have hM_le_frat : M ≤ frattini G := (sup_le hC_le_G' hA₁_le_G').trans hP.commutator_le_frattini
    have hC_norm : C.Normal := Subgroup.commutator_normal (commutator G) ⊤
    have hA₁_norm : A₁.Normal := inferInstance
    have hM_norm : M.Normal := Subgroup.sup_normal C A₁
    have hquot_le : ∀ N : Subgroup G, [N.Normal] → N ≠ ⊥ → N ≤ frattini G → M ≤ N := by
      intro N _ hN_ne hN_frat
      have : Nontrivial ↥N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN_ne
      have hlt_card : Nat.card (G ⧸ N) < n := by
        rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        have : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        have : 1 < Nat.card ↥N := Finite.one_lt_card
        nlinarith
      obtain ⟨hIH_cent, hIH_ag⟩ := ih (Nat.card (G ⧸ N)) hlt_card (G ⧸ N) rfl
        (hP.to_quotient N) (hD.quotient hN_frat)
      refine sup_le (commutator_top_le_of_quotient N hIH_cent) ?_
      rw [Subgroup.agemo_le_iff]
      intro u hu
      rw [pow_one, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      have huq : (u : G ⧸ N) ∈ commutator (G ⧸ N) := by
        rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
        exact Subgroup.mem_map_of_mem _ hu
      have hmem_ag : (u : G ⧸ N) ^ p ∈ (commutator (G ⧸ N)).agemo p 1 := by
        simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) huq
      rwa [hIH_ag, Subgroup.mem_bot] at hmem_ag
    have hM_ne : M ≠ ⊥ := by
      intro hM_bot
      have hC_bot : C = ⊥ := le_bot_iff.mp ((le_sup_left : C ≤ M).trans hM_bot.le)
      have hA₁_bot : A₁ = ⊥ := le_bot_iff.mp ((le_sup_right : A₁ ≤ M).trans hM_bot.le)
      refine hnot ⟨fun u hu ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_, hA₁_bot⟩
      have h1 : ⁅u, g⁆ = 1 := by
        rw [← Subgroup.mem_bot, ← hC_bot]
        exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top g)
      rw [commutatorElement_def] at h1
      calc g * u = (u * g * u⁻¹ * g⁻¹)⁻¹ * u * g := by group
        _ = u * g := by rw [h1]; simp
    obtain ⟨K, hK_le, hK_norm, hK_card⟩ := hP.exists_le_inf_center_card_eq_prime hM_ne
    have hK_ne : K ≠ ⊥ := by
      intro hbot; rw [hbot, Subgroup.card_bot] at hK_card; exact hp.ne_one hK_card.symm
    have hM_eq_K : M = K :=
      le_antisymm (hquot_le K hK_ne (hK_le.trans (inf_le_left.trans hM_le_frat)))
        (hK_le.trans inf_le_left)
    have hM_le_center : M ≤ Subgroup.center G := hM_eq_K ▸ (hK_le.trans inf_le_right)
    have hM_card : Nat.card ↥M = p := hM_eq_K ▸ hK_card
    have hM_pow : ∀ m ∈ M, m ^ p = 1 := fun m hm ↦ by
      have hm1 : (⟨m, hm⟩ : ↥M) ^ p = 1 := hM_card ▸ pow_card_eq_one' (x := (⟨m, hm⟩ : ↥M))
      exact congrArg Subtype.val hm1
    have hC_le_center : C ≤ Subgroup.center G := (le_sup_left : C ≤ M).trans hM_le_center
    have hA₁_le_center : A₁ ≤ Subgroup.center G := (le_sup_right : A₁ ≤ M).trans hM_le_center
    have hG'_pow_hom : ∀ u v : G, u ∈ commutator G → v ∈ commutator G →
        (u * v) ^ p = u ^ p * v ^ p := by
      intro u v hu hv
      have hc : ⁅v, u⁆ ∈ C := Subgroup.commutator_mem_commutator hv (Subgroup.mem_top u)
      exact mul_pow_prime_eq_of_commutator_center_pow hp hp2
        (hC_le_center hc) (hM_pow _ ((le_sup_left : C ≤ M) hc))
    have hA₁_mem_iff : ∀ w : G, w ∈ A₁ ↔ ∃ u ∈ commutator G, u ^ p = w := by
      let S : Subgroup G :=
        { carrier := {w | ∃ u ∈ commutator G, u ^ p = w}
          mul_mem' := by
            rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
            exact ⟨u₁ * u₂, (commutator G).mul_mem hu₁ hu₂, hG'_pow_hom u₁ u₂ hu₁ hu₂⟩
          one_mem' := ⟨1, (commutator G).one_mem, one_pow p⟩
          inv_mem' := by
            rintro _ ⟨u, hu, rfl⟩
            refine ⟨u⁻¹, (commutator G).inv_mem hu, ?_⟩
            have h1 := hG'_pow_hom u u⁻¹ hu ((commutator G).inv_mem hu)
            rw [mul_inv_cancel, one_pow] at h1
            exact eq_inv_of_mul_eq_one_right h1.symm }
      have hA₁_eq : A₁ = S := le_antisymm
        (Subgroup.agemo_le_iff.mpr fun u hu ↦ ⟨u, hu, by simp⟩)
        fun _ ⟨u, hu, h⟩ ↦ h ▸ (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) hu)
      intro w; exact SetLike.ext_iff.mp hA₁_eq w
    have hquot_el := isElemAbelian_of_isDMaximal_of_isMulCommutative hp
      (hP.to_quotient (commutator G)) (hD.quotient hP.commutator_le_frattini)
    have hfratG : frattini G = commutator G := le_antisymm
      ((hP.frattini_le_iff (N := commutator G)).mpr
        ⟨inferInstance, fun q ↦ hquot_el.2 q (Subgroup.mem_top q)⟩)
      hP.commutator_le_frattini
    by_cases hA₁_bot : A₁ = ⊥
    · have hC_eq_M : C = M := by simp [M, hA₁_bot]
      have hC_card : Nat.card ↥C = p := hC_eq_M ▸ hM_card
      have hG'_pow_one : ∀ u ∈ commutator G, u ^ p = 1 := fun u hu ↦ by
        rw [← Subgroup.mem_bot, ← hA₁_bot]
        simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) hu
      have hAgemo_le_Z : (⊤ : Subgroup G).agemo p 1 ≤ Subgroup.center G := by
        rw [Subgroup.agemo_le_iff]
        intro x _
        rw [pow_one, Subgroup.mem_center_iff]
        intro g
        have hgx : ⁅g, x⁆ ∈ commutator G :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x)
        have hcc : ⁅x, ⁅g, x⁆⁆ ∈ C := by
          have h1 : ⁅⁅g, x⁆, x⁆⁻¹ ∈ C :=
            Subgroup.inv_mem C (Subgroup.commutator_mem_commutator hgx (Subgroup.mem_top x))
          rwa [commutatorElement_inv] at h1
        have hmul_p := mul_pow_prime_eq_of_commutator_center_pow hp hp2
          (hC_le_center hcc) (hM_pow _ ((le_sup_left : C ≤ M) hcc))
        calc g * x ^ p = (g * x * g⁻¹) ^ p * g := by rw [conj_pow]; group
          _ = (⁅g, x⁆ * x) ^ p * g := by rw [commutatorElement_def]; group
          _ = (⁅g, x⁆ ^ p * x ^ p) * g := by rw [hmul_p]
          _ = x ^ p * g := by rw [hG'_pow_one _ hgx, one_mul]
      let H := Subgroup.centralizer (commutator G : Set G)
      have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
        have hG'_Z : commutator G ≤ Subgroup.center G := fun u hu ↦
          Subgroup.mem_center_iff.mpr fun g ↦ ((htop ▸ Subgroup.mem_top g : g ∈ H) u hu).symm
        exact hnot ⟨hG'_Z, hA₁_bot⟩
      have hfratH_le : (frattini ↥H).map H.subtype ≤ commutator G ⊓ Subgroup.center G := by
        rw [(hP.to_subgroup H).frattini_eq_top_agemo_sup_commutator, Subgroup.map_sup]
        refine sup_le (le_inf ?_ ?_) (map_commutator_centralizer_le_center hC_le_center)
        · rw [Subgroup.map_le_iff_le_comap, Subgroup.agemo_le_iff]
          intro h _; rw [pow_one, Subgroup.mem_comap, ← hfratG]
          exact hP.top_agemo_one_le_frattini
            (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top h.1))
        · rw [Subgroup.map_le_iff_le_comap, Subgroup.agemo_le_iff]
          intro h _; rw [pow_one, Subgroup.mem_comap]
          exact hAgemo_le_Z
            (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top h.1))
      have hge := index_commutator_le_of_centralizer_subgroup hp hC_le_center hC_card
        (frattini ↥H) hfratH_le
      exact Nat.not_lt_of_ge (hfratG.symm ▸ hge) (hD.lt_index_frattini_of_isPGroup hp hP hH_lt)
    · have hA₁_eq_M : A₁ = M := le_antisymm le_sup_right (hquot_le A₁ hA₁_bot hA₁_le_frat)
      have hA₁_card : Nat.card ↥A₁ = p := hA₁_eq_M ▸ hM_card
      have hgp_G' : ∀ g : G, g ^ p ∈ commutator G := fun g ↦
        (QuotientGroup.eq_one_iff _).mp
          (by rw [QuotientGroup.mk_pow]; exact hquot_el.2 _ (Subgroup.mem_top _))
      by_cases hC_bot : C = ⊥
      · have hG'_Z : commutator G ≤ Subgroup.center G := fun u hu ↦
          Subgroup.mem_center_iff.mpr fun g ↦ by
            have h1 : ⁅u, g⁆ = 1 := by
              rw [← Subgroup.mem_bot, ← hC_bot]
              exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top g)
            rw [commutatorElement_def] at h1
            calc g * u = (u * g * u⁻¹ * g⁻¹)⁻¹ * u * g := by group
              _ = u * g := by rw [h1]; simp
        let W : Subgroup G := (commutator G).ohm p 1
        have hW_mem_iff : ∀ u : G, u ∈ W ↔ u ∈ commutator G ∧ u ^ p = 1 := by
          let S : Subgroup G :=
            { carrier := {u ∈ (commutator G : Set G) | u ^ p = 1}
              mul_mem' := by
                rintro a b ⟨ha, hap⟩ ⟨hb, hbp⟩
                exact ⟨(commutator G).mul_mem ha hb,
                  by rw [hG'_pow_hom a b ha hb, hap, hbp, mul_one]⟩
              one_mem' := ⟨(commutator G).one_mem, one_pow p⟩
              inv_mem' := by
                rintro a ⟨ha, hap⟩
                exact ⟨(commutator G).inv_mem ha, by rw [inv_pow, hap, inv_one]⟩ }
          have hW_eq : W = S := le_antisymm
            (Subgroup.ohm_le_iff.mpr fun u hu hpow ↦ ⟨hu, pow_one p ▸ hpow⟩)
            fun u hu ↦ Subgroup.mem_ohm_of_pow_eq_one hu.1 (by simpa using hu.2)
          intro u; exact SetLike.ext_iff.mp hW_eq u
        let powG' : ↥(commutator G) →* ↥A₁ :=
          { toFun := fun u ↦ ⟨u.1 ^ p, (hA₁_mem_iff _).mpr ⟨u.1, u.2, rfl⟩⟩
            map_one' := Subtype.ext (one_pow p)
            map_mul' := fun u v ↦ Subtype.ext (hG'_pow_hom u.1 v.1 u.2 v.2) }
        have hpowG'_surj : Function.Surjective powG' := by
          rintro ⟨w, hw⟩
          obtain ⟨u, hu, rfl⟩ := (hA₁_mem_iff w).mp hw
          exact ⟨⟨u, hu⟩, rfl⟩
        have hpowG'_ker : powG'.ker = W.subgroupOf (commutator G) := by
          ext ⟨u, hu⟩
          rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hW_mem_iff u]
          exact ⟨fun h ↦ ⟨hu, congrArg Subtype.val h⟩, fun h ↦ Subtype.ext h.2⟩
        have hW_idx : (W.subgroupOf (commutator G)).index = p := by
          calc (W.subgroupOf (commutator G)).index = powG'.ker.index := by rw [hpowG'_ker]
            _ = Nat.card (↥(commutator G) ⧸ powG'.ker) := powG'.ker.index_eq_card
            _ = Nat.card ↥A₁ := Nat.card_congr
                (QuotientGroup.quotientKerEquivOfSurjective powG' hpowG'_surj).toEquiv
            _ = p := hA₁_card
        let θ : G →* (↥(commutator G) ⧸ W.subgroupOf (commutator G)) :=
          { toFun := fun g ↦ (⟨g ^ p, hgp_G' g⟩ : ↥(commutator G))
            map_one' := by
              change ((⟨(1 : G) ^ p, hgp_G' 1⟩ : ↥(commutator G)) :
                ↥(commutator G) ⧸ W.subgroupOf (commutator G)) = 1
              rw [QuotientGroup.eq_one_iff]
              simp [Subgroup.mem_subgroupOf, hW_mem_iff]
            map_mul' := fun x y ↦ by
              rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
              simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv,
                hW_mem_iff]
              have hmul_mem : ((⟨(x * y) ^ p, hgp_G' (x * y)⟩ : ↥(commutator G))⁻¹ *
                  (⟨x ^ p, hgp_G' x⟩ * ⟨y ^ p, hgp_G' y⟩)).1 ∈ commutator G :=
                ((⟨(x * y) ^ p, hgp_G' (x * y)⟩ : ↥(commutator G))⁻¹ *
                  (⟨x ^ p, hgp_G' x⟩ * ⟨y ^ p, hgp_G' y⟩)).2
              refine ⟨hmul_mem, ?_⟩
              have hyx : ⁅y, x⁆ ∈ commutator G :=
                Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
              have hxy_p : (x * y) ^ p = ⁅y, x⁆ ^ (p.choose 2) * (x ^ p * y ^ p) := by
                rw [mul_pow_eq_commutator_choose_mul (hG'_Z hyx) p, mul_assoc]
              have hcomm_c : Commute (⁅y, x⁆ ^ (p.choose 2))⁻¹ (x ^ p * y ^ p) :=
                (Subgroup.mem_center_iff.mp
                  (Subgroup.inv_mem _ (Subgroup.pow_mem _ (hG'_Z hyx) _)) (x ^ p * y ^ p)).symm
              have hinv_eq : ((x * y) ^ p)⁻¹ * (x ^ p * y ^ p) = (⁅y, x⁆ ^ (p.choose 2))⁻¹ := by
                rw [hxy_p, mul_inv_rev, mul_assoc, hcomm_c.eq, ← mul_assoc, inv_mul_cancel, one_mul]
              have hcyxp : (⁅y, x⁆ ^ p) ^ p = 1 := hM_pow (⁅y, x⁆ ^ p)
                ((le_sup_right : A₁ ≤ M) ((hA₁_mem_iff _).mpr ⟨⁅y, x⁆, hyx, rfl⟩))
              obtain ⟨m, hm⟩ := odd_prime_dvd_choose_two hp hp2
              change (((x * y) ^ p)⁻¹ * (x ^ p * y ^ p)) ^ p = 1
              rw [hinv_eq, inv_pow, ← pow_mul, hm, show p * m * p = (p * p) * m by ring,
                pow_mul, pow_mul, hcyxp, one_pow, inv_one] }
        let K₀ := θ.ker
        have hG'_le_K₀ : commutator G ≤ K₀ := fun u hu ↦ by
          rw [MonoidHom.mem_ker]
          change ((⟨u ^ p, hgp_G' u⟩ : ↥(commutator G)) :
            ↥(commutator G) ⧸ W.subgroupOf (commutator G)) = 1
          rw [QuotientGroup.eq_one_iff]
          simp only [Subgroup.mem_subgroupOf, hW_mem_iff]
          exact ⟨hgp_G' u, hM_pow _ ((le_sup_right : A₁ ≤ M) ((hA₁_mem_iff _).mpr ⟨u, hu, rfl⟩))⟩
        have hK₀_idx : K₀.index ≤ p := by
          calc K₀.index = Nat.card (G ⧸ K₀) := K₀.index_eq_card
            _ = Nat.card ↥θ.range := Nat.card_congr (QuotientGroup.quotientKerEquivRange θ).toEquiv
            _ ≤ Nat.card (↥(commutator G) ⧸ W.subgroupOf (commutator G)) := Finite.card_subtype_le _
            _ = p := hW_idx
        have hK₀_pow : ∀ k ∈ K₀, k ^ p ∈ W := fun k hk ↦ by
          rw [MonoidHom.mem_ker] at hk
          change ((⟨k ^ p, hgp_G' k⟩ : ↥(commutator G)) :
            ↥(commutator G) ⧸ W.subgroupOf (commutator G)) = 1 at hk
          rw [QuotientGroup.eq_one_iff] at hk
          exact hk
        have hK₀_comm : commutator ↥K₀ ≤ W.subgroupOf K₀ := by
          change ⁅(⊤ : Subgroup ↥K₀), (⊤ : Subgroup ↥K₀)⁆ ≤ _
          rw [Subgroup.commutator_le]
          intro a _ b _
          rw [Subgroup.mem_subgroupOf, hW_mem_iff]
          have hab : ⁅a.1, b.1⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top b.1)
          refine ⟨hab, ?_⟩
          have hbpZ : b.1 ^ p ∈ Subgroup.center G := hG'_Z ((hW_mem_iff _).mp (hK₀_pow b.1 b.2)).1
          have hconj : a.1 * b.1 ^ p * a.1⁻¹ = b.1 ^ p := by
            have hcomm_ab : Commute a.1 (b.1 ^ p) := Subgroup.mem_center_iff.mp hbpZ a.1
            rw [hcomm_ab.eq]; group
          have hconj2 : (a.1 * b.1 * a.1⁻¹) ^ p = ⁅a.1, b.1⁆ ^ p * b.1 ^ p := by
            have hcomm_cb : Commute ⁅a.1, b.1⁆ b.1 :=
              (Subgroup.mem_center_iff.mp (hG'_Z hab) b.1).symm
            rw [show a.1 * b.1 * a.1⁻¹ = ⁅a.1, b.1⁆ * b.1 by rw [commutatorElement_def]; group,
              hcomm_cb.mul_pow]
          rw [conj_pow, hconj] at hconj2
          exact mul_right_cancel (hconj2.symm.trans (one_mul _).symm)
        have hK₀_lt : K₀ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hA₁_bot <| le_bot_iff.mp <| by
          rw [Subgroup.agemo_le_iff]
          intro u hu
          rw [pow_one, Subgroup.mem_bot]
          have hcl : ∀ w ∈ Subgroup.closure
              {g | ∃ g₁ ∈ (⊤ : Subgroup G), ∃ g₂ ∈ (⊤ : Subgroup G), ⁅g₁, g₂⁆ = g},
              w ^ p = 1 := by
            intro w hw
            induction hw using Subgroup.closure_induction with
            | mem _ hxy =>
              obtain ⟨x, _, y, _, rfl⟩ := hxy
              have hxK : x ∈ K₀ := htop ▸ Subgroup.mem_top x
              have hyK : y ∈ K₀ := htop ▸ Subgroup.mem_top y
              have hmem : (⟨⁅x, y⁆, htop ▸ Subgroup.mem_top ⁅x, y⁆⟩ : ↥K₀) ∈ commutator ↥K₀ :=
                Subgroup.commutator_mem_commutator (Subgroup.mem_top (⟨x, hxK⟩ : ↥K₀))
                  (Subgroup.mem_top (⟨y, hyK⟩ : ↥K₀))
              exact ((hW_mem_iff _).mp (hK₀_comm hmem)).2
            | one => exact one_pow p
            | mul a b ha hb hpa hpb =>
              have haG' : a ∈ commutator G := by
                rw [_root_.commutator_def, Subgroup.commutator_def]; exact ha
              have hbG' : b ∈ commutator G := by
                rw [_root_.commutator_def, Subgroup.commutator_def]; exact hb
              rw [hG'_pow_hom a b haG' hbG', hpa, hpb, mul_one]
            | inv a _ hpa => rw [inv_pow, hpa, inv_one]
          exact hcl u (by rw [← Subgroup.commutator_def]; exact hu)
        have hfratK₀_le : frattini ↥K₀ ≤ W.subgroupOf K₀ := by
          rw [(hP.to_subgroup K₀).frattini_eq_top_agemo_sup_commutator]
          refine sup_le ?_ hK₀_comm
          rw [Subgroup.agemo_le_iff]
          intro k _; rw [pow_one, Subgroup.mem_subgroupOf]; exact hK₀_pow k.1 k.2
        have hidx_W_K₀ : (W.subgroupOf K₀).index = p * ((commutator G).subgroupOf K₀).index := by
          change W.relIndex K₀ = p * (commutator G).relIndex K₀
          rw [← Subgroup.relIndex_mul_relIndex W (commutator G) K₀
            (fun u hu ↦ ((hW_mem_iff u).mp hu).1) hG'_le_K₀]
          exact congrArg (· * _) hW_idx
        have hidx_G : (frattini G).index = ((commutator G).subgroupOf K₀).index * K₀.index := by
          rw [hfratG]
          change (commutator G).index = (commutator G).relIndex K₀ * K₀.index
          exact (Subgroup.relIndex_mul_index hG'_le_K₀).symm
        have hidx_ge : (frattini G).index ≤ (frattini ↥K₀).index := by
          have hle1 : (W.subgroupOf K₀).index ≤ (frattini ↥K₀).index :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
              (Subgroup.index_dvd_of_le hfratK₀_le)
          calc (frattini G).index = ((commutator G).subgroupOf K₀).index * K₀.index := hidx_G
            _ ≤ ((commutator G).subgroupOf K₀).index * p := Nat.mul_le_mul_left _ hK₀_idx
            _ = (W.subgroupOf K₀).index := by rw [hidx_W_K₀, mul_comm]
            _ ≤ (frattini ↥K₀).index := hle1
        exact Nat.not_lt_of_ge hidx_ge (hD.lt_index_frattini_of_isPGroup hp hP hK₀_lt)
      · have hC_eq_M : C = M :=
          le_antisymm le_sup_left (hquot_le C hC_bot (hC_le_G'.trans hP.commutator_le_frattini))
        have hC_card : Nat.card ↥C = p := hC_eq_M ▸ hM_card
        let H := Subgroup.centralizer (commutator G : Set G)
        have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hC_bot <| le_bot_iff.mp <| by
          rw [Subgroup.commutator_le]
          intro u hu g _
          rw [Subgroup.mem_bot, commutatorElement_def,
            (htop ▸ Subgroup.mem_top g : g ∈ H) u hu]; group
        have hHp_le_Z : ∀ h : ↥H, h.1 ^ p ∈ Subgroup.center G := by
          intro h
          refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
          have hhg : ⁅h.1, g⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top h.1) (Subgroup.mem_top g)
          have hgh : ⁅g, h.1⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h.1)
          have hghg : ⁅g, ⁅h.1, g⁆⁆ ∈ C := by
            have h1 : ⁅⁅h.1, g⁆, g⁆⁻¹ ∈ C :=
              Subgroup.inv_mem C (Subgroup.commutator_mem_commutator hhg (Subgroup.mem_top g))
            rwa [commutatorElement_inv] at h1
          have hmul_hg := mul_pow_prime_eq_of_commutator_center_pow hp hp2
            (hC_le_center hghg) (hM_pow _ ((le_sup_left : C ≤ M) hghg))
          have hcomm_hgp : h.1 * g ^ p * h.1⁻¹ = g ^ p := by
            rw [← (h.2 (g ^ p) (hgp_G' g))]; group
          have hconj_hg : (⁅h.1, g⁆ * g) ^ p = g ^ p := by
            calc (⁅h.1, g⁆ * g) ^ p = (h.1 * g * h.1⁻¹) ^ p := by rw [commutatorElement_def]; group
              _ = h.1 * g ^ p * h.1⁻¹ := conj_pow
              _ = g ^ p := hcomm_hgp
          rw [hmul_hg] at hconj_hg
          have hhg_p : ⁅h.1, g⁆ ^ p = 1 := by simpa using hconj_hg
          have hgh_p : ⁅g, h.1⁆ ^ p = 1 := by
            rw [← commutatorElement_inv, inv_pow, hhg_p, inv_one]
          have hcomm_gh : Commute ⁅g, h.1⁆ h.1 := h.2 ⁅g, h.1⁆ hgh
          calc g * h.1 ^ p = (g * h.1 * g⁻¹) ^ p * g := by rw [conj_pow]; group
            _ = (⁅g, h.1⁆ * h.1) ^ p * g := by rw [commutatorElement_def]; group
            _ = (⁅g, h.1⁆ ^ p * h.1 ^ p) * g := by rw [hcomm_gh.mul_pow]
            _ = h.1 ^ p * g := by rw [hgh_p, one_mul]
        have hfratH_le : (frattini ↥H).map H.subtype ≤ commutator G ⊓ Subgroup.center G := by
          rw [(hP.to_subgroup H).frattini_eq_top_agemo_sup_commutator, Subgroup.map_sup]
          refine sup_le (le_inf ?_ ?_) (map_commutator_centralizer_le_center hC_le_center)
          · rw [Subgroup.map_le_iff_le_comap, Subgroup.agemo_le_iff]
            intro h _; rw [pow_one, Subgroup.mem_comap, ← hfratG]
            exact hP.top_agemo_one_le_frattini
              (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top h.1))
          · rw [Subgroup.map_le_iff_le_comap, Subgroup.agemo_le_iff]
            intro h _; rw [pow_one, Subgroup.mem_comap]; exact hHp_le_Z h
        have hge := index_commutator_le_of_centralizer_subgroup hp hC_le_center hC_card
          (frattini ↥H) hfratH_le
        exact Nat.not_lt_of_ge (hfratG.symm ▸ hge) (hD.lt_index_frattini_of_isPGroup hp hP hH_lt)

/-- **Theorem 2.5 (Laffey, part 1)**: If $G$ is a $d$-maximal $p$-group with $p$ odd, then
$G' \le Z(G)$. -/
theorem IsDMaximal.commutator_le_center_of_odd {p : ℕ} {G : Type v} [Group G]
    (hp : p.Prime) (hp2 : p ≠ 2) (hP : IsPGroup p G) (hD : IsDMaximal G) :
    commutator G ≤ Subgroup.center G :=
  (laffey_inductive_step hp hp2 (Nat.card G) G rfl hP hD).1

/-- **Theorem 2.5 (Laffey, part 2)**: If $G$ is a $d$-maximal $p$-group with $p$ odd, then
$G' = \Phi(G)$. -/
theorem IsDMaximal.commutator_eq_frattini_of_odd {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (_hp2 : p ≠ 2) (hP : IsPGroup p G) (hD : IsDMaximal G) :
    commutator G = frattini G := by
  have : Finite G := hD.finite
  have : Fact p.Prime := ⟨hp⟩
  have hquot_el := isElemAbelian_of_isDMaximal_of_isMulCommutative hp
    (hP.to_quotient (commutator G)) (hD.quotient hP.commutator_le_frattini)
  exact le_antisymm hP.commutator_le_frattini
    ((hP.frattini_le_iff (N := commutator G)).mpr
      ⟨inferInstance, fun q ↦ hquot_el.2 q (Subgroup.mem_top q)⟩)

/-- **Theorem 2.5 (Laffey, corollary 1)**: If $G$ is a $d$-maximal $p$-group with $p$ odd, then
$G / G'$ is elementary abelian. -/
theorem IsDMaximal.isElemAbelian_quotient_commutator_of_odd {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (_hp2 : p ≠ 2) (hP : IsPGroup p G) (hD : IsDMaximal G) :
    (⊤ : Subgroup (G ⧸ commutator G)).IsElemAbelian p := by
  have : Finite G := hD.finite
  have : Fact p.Prime := ⟨hp⟩
  exact isElemAbelian_of_isDMaximal_of_isMulCommutative hp
    (hP.to_quotient (commutator G)) (hD.quotient hP.commutator_le_frattini)

/-- **Theorem 2.5 (Laffey, corollary 2)**: If $G$ is a $d$-maximal $p$-group with $p$ odd, then
$G'$ is elementary abelian. -/
theorem IsDMaximal.isElemAbelian_commutator_of_odd {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hp2 : p ≠ 2) (hP : IsPGroup p G) (hD : IsDMaximal G) :
    (commutator G).IsElemAbelian p := by
  have : Finite G := hD.finite
  have hcent := hD.commutator_le_center_of_odd hp hp2 hP
  have hag := (laffey_inductive_step hp hp2 (Nat.card G) G rfl hP hD).2
  refine ⟨⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hcent b.2) a.1)⟩⟩, fun u hu ↦ ?_⟩
  rw [← Subgroup.mem_bot, ← hag]
  simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) hu

/-- **Theorem 2.5 (Laffey, corollary 3)**: If $G$ is a $d$-maximal $p$-group with $p$ odd, then
$\exp(G) \mid p^2$. -/
theorem IsDMaximal.exponent_dvd_prime_sq_of_odd {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hp2 : p ≠ 2) (hP : IsPGroup p G) (hD : IsDMaximal G) :
    Monoid.exponent G ∣ p ^ 2 := by
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
  have hgp : g ^ p ∈ commutator G := (QuotientGroup.eq_one_iff _).mp
    (by rw [QuotientGroup.mk_pow]
        exact (hD.isElemAbelian_quotient_commutator_of_odd hp hp2 hP).2 _ (Subgroup.mem_top _))
  rw [sq, pow_mul]
  exact (hD.isElemAbelian_commutator_of_odd hp hp2 hP).2 (g ^ p) hgp

/-- **Lemma 2.6**: For any nonabelian $d$-maximal $p$-group $G$ with $p$ odd,
$|G : G'| \ge |G'| p^2$. -/
theorem IsDMaximal.natCard_commutator_mul_sq_le_index_commutator_of_odd {p : ℕ} {G : Type*}
    [Group G] (hp : p.Prime) (hp2 : p ≠ 2) (hP : IsPGroup p G)
    (hnoncomm : ¬ IsMulCommutative G) (hD : IsDMaximal G) :
    Nat.card ↥(commutator G) * p ^ 2 ≤ (commutator G).index := by
  have : Finite G := hD.finite
  have : Fact p.Prime := ⟨hp⟩
  have hcent := hD.commutator_le_center_of_odd hp hp2 hP
  have hfrat := hD.commutator_eq_frattini_of_odd hp hp2 hP
  have hquot_el := hD.isElemAbelian_quotient_commutator_of_odd hp hp2 hP
  have hcomm_el := hD.isElemAbelian_commutator_of_odd hp hp2 hP
  let n : ℕ := Group.rank G
  let m : ℕ := Subgroup.elemAbelianRank p (commutator G) hcomm_el
  have hidx_eq : (commutator G).index = p ^ n := by
    rw [hfrat, hP.index_frattini_eq_pow_rank]
  have hcard_eq : Nat.card ↥(commutator G) = p ^ m :=
    Subgroup.IsElemAbelian.natCard_eq_pow_elemAbelianRank hcomm_el
  have hG'_ne : commutator G ≠ ⊥ := fun hbot ↦ hnoncomm ⟨⟨fun a b ↦ by
    have h1 : ⁅a, b⁆ = 1 := by
      rw [← Subgroup.mem_bot, ← hbot]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [commutatorElement_def] at h1
    calc a * b = (a * b * a⁻¹ * b⁻¹) * b * a := by group
      _ = b * a := by rw [h1]; simp⟩⟩
  have hG'_lt : commutator G < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hnoncomm
    ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (hcent (htop ▸ Subgroup.mem_top b)) a⟩⟩
  have hsup_comm : ∀ g : G, IsMulCommutative ↥(Subgroup.zpowers g ⊔ commutator G) := fun g ↦
    sup_isMulCommutative_of_commute inferInstance hcomm_el.isMulCommutative fun a ha u hu ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      exact Commute.zpow_left (Subgroup.mem_center_iff.mp (hcent hu) g) k
  have hsub_bound : ∀ g : G, g ∉ commutator G →
      p ^ m ≤ (frattini ↥(Subgroup.zpowers g ⊔ commutator G)).index ∧
        (g ^ p = 1 → p ^ (m + 1) ≤ (frattini ↥(Subgroup.zpowers g ⊔ commutator G)).index) := by
    intro g hg
    let H := Subgroup.zpowers g ⊔ commutator G
    have hHcomm : IsMulCommutative ↥H := hsup_comm g
    have hgp : g ^ p ∈ commutator G := (QuotientGroup.eq_one_iff _).mp
      (by rw [QuotientGroup.mk_pow]; exact hquot_el.2 _ (Subgroup.mem_top _))
    have hH_card : Nat.card ↥H = p ^ (m + 1) := by
      let π := QuotientGroup.mk' (commutator G)
      have hmap : H.map π = Subgroup.zpowers (g : G ⧸ commutator G) := by
        have hker : (commutator G).map π = ⊥ :=
          le_bot_iff.mp (Subgroup.map_le_iff_le_comap.mpr fun _ hu ↦
            (QuotientGroup.eq_one_iff _).mpr hu)
        rw [Subgroup.map_sup, MonoidHom.map_zpowers, hker, sup_bot_eq]
        rfl
      have hrel := Subgroup.relIndex_ker π (K := H)
      rw [QuotientGroup.ker_mk', hmap] at hrel
      have hmul := Subgroup.relIndex_mul_card (H := commutator G) (K := H)
      rw [inf_of_le_left le_sup_right, hrel] at hmul
      have hord : orderOf (g : G ⧸ commutator G) = p := orderOf_eq_prime
        (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hgp)
        (mt (QuotientGroup.eq_one_iff g).mp hg)
      rw [Nat.card_zpowers, hord, hcard_eq, ← pow_succ'] at hmul
      exact hmul.symm
    have hfratH : frattini ↥H = (⊤ : Subgroup ↥H).agemo p 1 :=
      (hP.to_subgroup H).frattini_eq_top_agemo_one
    have hsup_eq := sup_eq_closure_union (Subgroup.zpowers g) (commutator G)
    have hfratH_le : (frattini ↥H).map H.subtype ≤ Subgroup.zpowers (g ^ p) := by
      rw [hfratH, Subgroup.map_agemo, Subgroup.map_top, Subgroup.agemo_le_iff]
      intro x hx
      rw [pow_one]
      have hcl :
          ∀ w ∈ Subgroup.closure ((Subgroup.zpowers g : Set G) ∪ (commutator G : Set G)),
            w ^ p ∈ Subgroup.zpowers (g ^ p) := by
        intro w hw
        induction hw using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with hy | hy
          · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
            rw [← zpow_natCast (g ^ k) p, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
            exact Subgroup.zpow_mem_zpowers (g ^ p) k
          · rw [hcomm_el.2 y hy]; exact Subgroup.one_mem _
        | one => rw [one_pow]; exact Subgroup.one_mem _
        | mul a b ha hb hpa hpb =>
          have hab : Commute a b := congrArg Subtype.val
            (@mul_comm' ↥H _ hHcomm ⟨a, by dsimp [H]; rw [hsup_eq]; exact ha⟩
              ⟨b, by dsimp [H]; rw [hsup_eq]; exact hb⟩)
          rw [hab.mul_pow]; exact Subgroup.mul_mem _ hpa hpb
        | inv a _ hpa => rw [inv_pow]; exact Subgroup.inv_mem _ hpa
      obtain ⟨y, rfl⟩ := hx
      exact hcl y.1 (by dsimp [H] at y; rw [← hsup_eq]; exact y.2)
    have hfratH_card : Nat.card ↥(frattini ↥H) ≤ p := by
      have hcard1 : Nat.card ↥(frattini ↥H) = Nat.card ↥((frattini ↥H).map H.subtype) :=
        Nat.card_congr
          (Subgroup.equivMapOfInjective (frattini ↥H) H.subtype H.subtype_injective).toEquiv
      rw [hcard1]
      calc Nat.card ↥((frattini ↥H).map H.subtype) ≤ Nat.card ↥(Subgroup.zpowers (g ^ p)) :=
            Subgroup.card_le_of_le hfratH_le
        _ = orderOf (g ^ p) := Nat.card_zpowers (g ^ p)
        _ ≤ p := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (hcomm_el.2 (g ^ p) hgp))
    have hmulH := (frattini ↥H).card_mul_index
    rw [hH_card] at hmulH
    refine ⟨?_, fun hgp1 ↦ ?_⟩
    · rw [pow_succ'] at hmulH
      have hpos : 0 < (frattini ↥H).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hmul_le : p * p ^ m ≤ p * (frattini ↥H).index := by nlinarith
      exact Nat.le_of_mul_le_mul_left hmul_le hp.pos
    · have hbot : frattini ↥H = ⊥ := le_bot_iff.mp fun x hx ↦ Subtype.ext <| by
        have hmem := hfratH_le (Subgroup.mem_map_of_mem H.subtype hx)
        rw [hgp1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hmem
        exact hmem
      rw [hbot, Subgroup.index_bot, hH_card]
  obtain ⟨g₀, _, hg₀⟩ := IsConcreteLE.exists_of_lt hG'_lt
  have hH₀_lt : Subgroup.zpowers g₀ ⊔ commutator G < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hnoncomm ⟨⟨fun a b ↦ congrArg Subtype.val
      (@mul_comm' _ _ (hsup_comm g₀)
        ⟨a, htop ▸ Subgroup.mem_top a⟩ ⟨b, htop ▸ Subgroup.mem_top b⟩)⟩⟩
  have hlt1 : p ^ m < p ^ n := by
    calc p ^ m ≤ (frattini ↥(Subgroup.zpowers g₀ ⊔ commutator G)).index := (hsub_bound g₀ hg₀).1
      _ < (frattini G).index := hD.lt_index_frattini_of_isPGroup hp hP hH₀_lt
      _ = p ^ n := hP.index_frattini_eq_pow_rank
  have hm_lt_n : m < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt1
  have hn_ne : n ≠ m + 1 := by
    intro hneq
    have hgp_ne : ∀ g : G, g ∉ commutator G → g ^ p ≠ 1 := by
      intro g hg hgp1
      have hH_lt : Subgroup.zpowers g ⊔ commutator G < ⊤ :=
        lt_top_iff_ne_top.mpr fun htop ↦ hnoncomm ⟨⟨fun a b ↦ congrArg Subtype.val
          (@mul_comm' _ _ (hsup_comm g)
            ⟨a, htop ▸ Subgroup.mem_top a⟩ ⟨b, htop ▸ Subgroup.mem_top b⟩)⟩⟩
      have hlt2 : p ^ (m + 1) < p ^ n := by
        calc p ^ (m + 1) ≤ (frattini ↥(Subgroup.zpowers g ⊔ commutator G)).index :=
              (hsub_bound g hg).2 hgp1
          _ < (frattini G).index := hD.lt_index_frattini_of_isPGroup hp hP hH_lt
          _ = p ^ n := hP.index_frattini_eq_pow_rank
      rw [hneq] at hlt2
      exact Nat.lt_irrefl _ hlt2
    let φ : G →* ↥(commutator G) :=
      { toFun := fun g ↦ ⟨g ^ p, (QuotientGroup.eq_one_iff _).mp
          (by rw [QuotientGroup.mk_pow]; exact hquot_el.2 _ (Subgroup.mem_top _))⟩
        map_one' := Subtype.ext (one_pow p)
        map_mul' := fun x y ↦ Subtype.ext <| by
          have hyx : ⁅y, x⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
          exact mul_pow_prime_eq_of_commutator_center_pow hp hp2
            (hcent hyx) (hcomm_el.2 _ hyx) }
    let ψ : (G ⧸ commutator G) →* ↥(commutator G) :=
      QuotientGroup.lift (commutator G) φ fun u hu ↦ Subtype.ext (hcomm_el.2 u hu)
    have hψ_inj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hq' : g ^ p = 1 := congrArg Subtype.val hq
      by_contra hg_ne
      exact hgp_ne g (mt (QuotientGroup.eq_one_iff g).mpr hg_ne) hq'
    have hcard_le : p ^ (m + 1) ≤ p ^ m := by
      rw [← hneq, ← hidx_eq, (commutator G).index_eq_card, ← hcard_eq]
      exact Nat.card_le_card_of_injective ψ hψ_inj
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
    omega
  rw [hidx_eq, hcard_eq, ← pow_add]
  exact Nat.pow_le_pow_right hp.pos (by omega)

/-- **Section 2.2 Remark**: Every extremal $d$-maximal $p$-group $G$ with $p$ odd has exponent
$p^2$. -/
theorem IsExtremalDMaximal.exponent_eq_prime_sq_of_odd {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hp2 : p ≠ 2) (hG : IsExtremalDMaximal p G) :
    Monoid.exponent G = p ^ 2 := by
  have : Finite G := hG.finite
  obtain ⟨k, hk2, hkeq⟩ := (Nat.dvd_prime_pow hp).mp
    (hG.isDMaximal.exponent_dvd_prime_sq_of_odd hp hp2 hG.isPGroup)
  interval_cases k
  · rw [pow_zero] at hkeq
    exfalso
    refine hG.not_isMulCommutative ⟨⟨fun a b ↦ ?_⟩⟩
    have ha : a = 1 := by have h1 := Monoid.pow_exponent_eq_one a; rwa [hkeq, pow_one] at h1
    have hb : b = 1 := by have h1 := Monoid.pow_exponent_eq_one b; rwa [hkeq, pow_one] at h1
    rw [ha, hb]
  · exfalso
    have hexp_dvd : Monoid.exponent G ∣ p := by rw [hkeq, pow_one]
    have hAb : IsAbMaximal G :=
      (isAbMaximal_iff_isDMaximal_of_exponent_dvd hp hG.isPGroup hexp_dvd).mpr hG.isDMaximal
    have hle := hAb.natCard_center_mul_cube_le_index_commutator
      hp hG.isPGroup hG.not_isMulCommutative
    have hcent_card : Nat.card ↥(commutator G) ≤ Nat.card (Subgroup.center G) :=
      Subgroup.card_le_of_le (hG.isDMaximal.commutator_le_center_of_odd hp hp2 hG.isPGroup)
    rw [hG.index_commutator_eq] at hle
    have hpos : 0 < Nat.card ↥(commutator G) := Nat.card_pos
    have h1 : Nat.card ↥(commutator G) * p ^ 3 ≤ Nat.card ↥(commutator G) * p ^ 2 :=
      le_trans (Nat.mul_le_mul_right _ hcent_card) hle
    have h2 : p ^ 3 ≤ p ^ 2 := Nat.le_of_mul_le_mul_left h1 hpos
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp h2
    omega
  · exact hkeq

end DMaximalSection

end Papers.arxiv_2502_05821

end
