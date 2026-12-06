module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   many normalizers", arXiv:2503.22966, https://arxiv.org/abs/2503.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22966.Basic
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# Classification of Finite Groups with Dense Normalizers (Theorem 1.1)

This module formalizes Theorem 1.1 of Marius Tărnăuceanu's
*"Finite groups with many normalizers"* (`arXiv:2503.22966`):

A nontrivial finite group $G$ has dense normalizers (`HasDenseNormalizers G`, meaning every
non-maximal strict inclusion $H < K$ in the subgroup lattice $L(G)$ contains $N_G(L)$ for some
$L \le G$) if and only if $G$ is either cyclic of prime order or non-abelian of order $pq$ for
some (necessarily distinct) primes $p$ and $q$.

## Main declarations

- `Papers.arxiv_2503_22966.hasDenseNormalizers_of_prime_card`: every finite group of prime
  order has dense normalizers.
- `Papers.arxiv_2503_22966.hasDenseNormalizers_of_not_isMulCommutative_of_card_prime_mul`:
  every finite non-abelian group of order $pq$ ($p, q$ primes) has dense normalizers.
- `Papers.arxiv_2503_22966.not_hasDenseNormalizers_of_prime_sq_dvd`: no finite group of order
  divisible by $p^2$ ($p$ prime) has dense normalizers.
- `Papers.arxiv_2503_22966.not_hasDenseNormalizers_of_three_primes`: no finite group of
  square-free order divisible by three distinct primes has dense normalizers.
- `Papers.arxiv_2503_22966.hasDenseNormalizers_iff_of_nontrivial`: Theorem 1.1 for nontrivial
  finite groups.
- `Papers.arxiv_2503_22966.hasDenseNormalizers_iff_classification`: complete unrestricted
  classification for all finite groups (including `Subsingleton G`, witnessed by
  `hasDenseNormalizers_multiplicative_zmod_one`).

## Source correspondence

- `main.tex`:
  - Section 1 & Section 2 (`\begin{theorem}` / `Proof of Theorem 1.1`):
    `hasDenseNormalizers_iff_of_nontrivial`, `hasDenseNormalizers_iff_classification`.

## Formalization notes

None.
-/

@[expose] public section

open scoped IsMulCommutative Pointwise

namespace Papers.arxiv_2503_22966

section Helpers

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H < K) : Nat.card H < Nat.card K :=
  Nat.lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hHK.le))
    fun heq ↦ hHK.ne (Subgroup.eq_of_le_of_card_ge hHK.le heq.symm.le)

private lemma mul_left_eq_one_of_mul_eq {u v w : ℕ} (hu : 0 < u) (h : u * (v * w) = u) :
    v = 1 :=
  Nat.eq_one_of_dvd_one ⟨w, (mul_left_cancel₀ hu.ne' (h.trans (mul_one u).symm)).symm⟩

private lemma prime_of_dvd_prime_mul {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : 1 < r) (hlt : r < p * q) (hdvd : r ∣ p * q) : r.Prime := by
  obtain ⟨a, ha⟩ := hdvd
  rcases hp.dvd_mul.mp (ha ▸ dvd_mul_right p q) with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hq_eq : b * a = q :=
      mul_left_cancel₀ hp.ne_zero (by calc p * (b * a) = (p * b) * a := by ring
        _ = r * a := by rw [hb]
        _ = p * q := ha.symm)
    rcases (Nat.dvd_prime hq).mp ⟨a, hq_eq.symm⟩ with hb1 | hbq
    · rw [hb, hb1, mul_one]; exact hp
    · rw [hbq] at hq_eq
      have ha1 : a = 1 := mul_left_eq_one_of_mul_eq hq.pos (by rw [mul_one]; exact hq_eq)
      rw [hb, ha1, mul_one] at ha
      omega
  · have hq_eq : r * b = q :=
      mul_left_cancel₀ hp.ne_zero (by calc p * (r * b) = r * (p * b) := by ring
        _ = r * a := by rw [hb]
        _ = p * q := ha.symm)
    rcases (Nat.dvd_prime hq).mp ⟨b, hq_eq.symm⟩ with hr1 | hrq
    · omega
    · rw [hrq]; exact hq

private lemma isMulCommutative_of_card_eq_prime_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 2) : IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have hnt : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0))
  by_contra hnc
  have hZ_lt : Subgroup.center G < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hnc (Subgroup.center_eq_top_iff.mp htop)
  have hZ_nt : Nontrivial (Subgroup.center G) := hP.center_nontrivial
  have hZ_ne : Subgroup.center G ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot _).mp Finite.one_lt_card
  have hZ_dvd : Nat.card (Subgroup.center G) ∣ p ^ 2 :=
    hcard ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  have hZ_lt_card : Nat.card (Subgroup.center G) < p ^ 2 := by
    have h1 := subgroup_card_lt_of_lt hZ_lt
    rwa [Subgroup.card_top, hcard] at h1
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hZ_dvd
  have hk1 : k = 1 := by
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have hk_zero : k = 0 := by omega
      rw [hk_zero, pow_zero] at hk_eq
      exact absurd (Subgroup.card_eq_one.mp hk_eq) hZ_ne
    · rfl
    · have hle : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      omega
  have hZ_card : Nat.card (Subgroup.center G) = p := by rw [hk_eq, hk1, pow_one]
  have hquot_card : Nat.card (G ⧸ Subgroup.center G) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rw [hcard, hZ_card, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
  have hquot_cyc : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hquot_card
  exact hnc (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
    (QuotientGroup.mk' (Subgroup.center G)) (by rw [QuotientGroup.ker_mk']))

private lemma eq_one_of_mul_mul_dvd_prime_mul {p q x y z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hdvd : x * y * z ∣ p * q) : z = 1 := by
  obtain ⟨c, hc⟩ := hdvd
  have hprod : x * y * z * c = p * q := hc.symm
  rcases hp.dvd_mul.mp (hprod ▸ dvd_mul_right p q) with hpxyz | ⟨d, hd⟩
  · rcases hp.dvd_mul.mp hpxyz with hpxy | ⟨d, hd⟩
    · rcases hp.dvd_mul.mp hpxy with ⟨d, hd⟩ | ⟨d, hd⟩
      · have hq_eq : d * y * z * c = q :=
          mul_left_cancel₀ hp.ne_zero (by calc p * (d * y * z * c) = (p * d) * y * z * c := by ring
            _ = x * y * z * c := by rw [hd]
            _ = p * q := hprod)
        rcases (Nat.dvd_prime hq).mp ⟨d * y * c, by calc q = d * y * z * c := hq_eq.symm
          _ = z * (d * y * c) := by ring⟩ with hz1 | hzq
        · exact hz1
        · rw [hzq] at hq_eq
          have hy1 : y = 1 :=
            mul_left_eq_one_of_mul_eq hq.pos (by calc q * (y * (d * c)) = d * y * q * c := by ring
              _ = q := hq_eq)
          omega
      · have hq_eq : x * d * z * c = q :=
          mul_left_cancel₀ hp.ne_zero (by calc p * (x * d * z * c) = x * (p * d) * z * c := by ring
            _ = x * y * z * c := by rw [hd]
            _ = p * q := hprod)
        rcases (Nat.dvd_prime hq).mp ⟨x * d * c, by calc q = x * d * z * c := hq_eq.symm
          _ = z * (x * d * c) := by ring⟩ with hz1 | hzq
        · exact hz1
        · rw [hzq] at hq_eq
          have hx1 : x = 1 :=
            mul_left_eq_one_of_mul_eq hq.pos (by calc q * (x * (d * c)) = x * d * q * c := by ring
              _ = q := hq_eq)
          omega
    · have hq_eq : x * y * d * c = q :=
        mul_left_cancel₀ hp.ne_zero (by calc p * (x * y * d * c) = x * y * (p * d) * c := by ring
          _ = x * y * z * c := by rw [hd]
          _ = p * q := hprod)
      rcases (Nat.dvd_prime hq).mp ⟨x * d * c, by calc q = x * y * d * c := hq_eq.symm
        _ = y * (x * d * c) := by ring⟩ with hy1 | hyq
      · omega
      · rw [hyq] at hq_eq
        have hx1 : x = 1 :=
          mul_left_eq_one_of_mul_eq hq.pos (by calc q * (x * (d * c)) = x * q * d * c := by ring
            _ = q := hq_eq)
        omega
  · have hq_eq : x * y * z * d = q :=
      mul_left_cancel₀ hp.ne_zero (by calc p * (x * y * z * d) = x * y * z * (p * d) := by ring
        _ = x * y * z * c := by rw [hd]
        _ = p * q := hprod)
    rcases (Nat.dvd_prime hq).mp ⟨z * d, by calc q = x * y * z * d := hq_eq.symm
      _ = x * y * (z * d) := by ring⟩ with hxy1 | hxyq
    · have hx1 : x = 1 := Nat.eq_one_of_dvd_one ⟨y, hxy1.symm⟩
      omega
    · rw [hxyq] at hq_eq
      exact mul_left_eq_one_of_mul_eq hq.pos (by calc q * (z * d) = q * z * d := by ring
        _ = q := hq_eq)

private lemma exists_prime_order_subgroup_of_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    ∃ P : Subgroup G, Nat.card P = p := by
  let _ := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card p (Nat.card_eq_fintype_card (α := G) ▸ hdvd)
  exact ⟨Subgroup.zpowers x, by rw [Nat.card_zpowers, hx_ord]⟩

private lemma orderOf_pow_div_eq {G : Type*} [Group G] [Finite G] (g : G) {k : ℕ}
    (hk : k ∣ orderOf g) (hk0 : 0 < k) : orderOf (g ^ (orderOf g / k)) = k := by
  have hord : 0 < orderOf g := orderOf_pos g
  rw [orderOf_pow' g (Nat.div_pos (Nat.le_of_dvd hord hk) hk0).ne',
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk), Nat.div_div_self hk hord.ne']

private lemma card_mul_eq_of_disjoint {G : Type*} [Group G]
    (A B : Subgroup G) (hinf : A ⊓ B = ⊥) :
    Nat.card ((A : Set G) * (B : Set G)) = Nat.card A * Nat.card B := by
  let f : A × B → G := fun p ↦ (p.1 : G) * (p.2 : G)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    change a₁ * b₁ = a₂ * b₂ at heq
    have hmem : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
      calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
        _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [heq]
        _ = b₂ * b₁⁻¹ := by group
    have ha_mem : a₂⁻¹ * a₁ ∈ A := A.mul_mem (A.inv_mem ha₂) ha₁
    have hb_mem : a₂⁻¹ * a₁ ∈ B := hmem ▸ B.mul_mem hb₂ (B.inv_mem hb₁)
    have h1 : a₂⁻¹ * a₁ = 1 := Subgroup.mem_bot.mp (hinf ▸ Subgroup.mem_inf.mpr ⟨ha_mem, hb_mem⟩)
    have ha_eq : a₁ = a₂ := (eq_of_inv_mul_eq_one h1).symm
    have hb_eq : b₁ = b₂ := (eq_of_mul_inv_eq_one (hmem.symm.trans h1)).symm
    ext <;> simp [ha_eq, hb_eq]
  have hrange : Set.range f = (A : Set G) * (B : Set G) := by
    ext g
    simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_mul, SetLike.mem_coe, f]
    tauto
  rw [← hrange, Nat.card_range_of_injective hf_inj, Nat.card_prod]

private lemma normal_of_prime_card_lt {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hq : q.Prime) (hpq : p < q) (hcard : Nat.card G = p * q)
    (Q : Subgroup G) (hQ_card : Nat.card Q = q) : Q.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  let Q' : Subgroup G := Q.map (MulAut.conj g).toMonoidHom
  have hQ'_card : Nat.card Q' = q := by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hQ_card]
  have hmem : g * n * g⁻¹ ∈ Q' := ⟨n, hn, rfl⟩
  by_cases hQQ' : Q' = Q
  · exact hQQ' ▸ hmem
  · exfalso
    have hinf : Q ⊓ Q' = ⊥ := by
      have hdvd1 : Nat.card (Q ⊓ Q' : Subgroup G) ∣ q :=
        hQ_card ▸ Subgroup.card_dvd_of_le (inf_le_left : Q ⊓ Q' ≤ Q)
      rcases (Nat.dvd_prime hq).mp hdvd1 with h1 | hq'
      · exact Subgroup.card_eq_one.mp h1
      · have hle1 : Q ⊓ Q' = Q := Subgroup.eq_of_le_of_card_ge inf_le_left (hQ_card ▸ hq'.ge)
        have hle2 : Q ⊓ Q' = Q' := Subgroup.eq_of_le_of_card_ge inf_le_right (hQ'_card ▸ hq'.ge)
        exact absurd (hle2.symm.trans hle1) hQQ'
    have hmul_le : Nat.card ((Q : Set G) * (Q' : Set G)) ≤ Nat.card G :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [card_mul_eq_of_disjoint Q Q' hinf, hQ_card, hQ'_card, hcard] at hmul_le
    nlinarith [hq.pos]

private lemma isMulCommutative_of_normal_prime_subgroups {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hcard : Nat.card G = p * q)
    (P Q : Subgroup G) (hP_card : Nat.card P = p) (hQ_card : Nat.card Q = q)
    (hP_norm : P.Normal) (hQ_norm : Q.Normal) : IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hinf : P ⊓ Q = ⊥ := by
    have h1 : Nat.card (P ⊓ Q : Subgroup G) ∣ p :=
      hP_card ▸ Subgroup.card_dvd_of_le (inf_le_left : P ⊓ Q ≤ P)
    have h2 : Nat.card (P ⊓ Q : Subgroup G) ∣ q :=
      hQ_card ▸ Subgroup.card_dvd_of_le (inf_le_right : P ⊓ Q ≤ Q)
    have hgcd := Nat.dvd_gcd h1 h2
    rw [(Nat.coprime_primes hp hq).mpr hpq] at hgcd
    exact Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_one hgcd)
  have hsup : P ⊔ Q = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hcoe : ((P ⊔ Q : Subgroup G) : Set G) = (P : Set G) * (Q : Set G) :=
      Subgroup.normal_mul P Q
    rw [← SetLike.coe_sort_coe, hcoe, card_mul_eq_of_disjoint P Q hinf, hP_card, hQ_card, hcard]
  have hP_comm : IsMulCommutative P :=
    @IsCyclic.isMulCommutative _ _ (isCyclic_of_prime_card hP_card)
  have hQ_comm : IsMulCommutative Q :=
    @IsCyclic.isMulCommutative _ _ (isCyclic_of_prime_card hQ_card)
  have hPQ_comm : ∀ x ∈ P, ∀ y ∈ Q, x * y = y * x := by
    intro x hx y hy
    have hmemP : x * y * x⁻¹ * y⁻¹ ∈ P := by
      have h1 : x * (y * x⁻¹ * y⁻¹) ∈ P := P.mul_mem hx (hP_norm.conj_mem x⁻¹ (P.inv_mem hx) y)
      rwa [← mul_assoc, ← mul_assoc] at h1
    have hmemQ : x * y * x⁻¹ * y⁻¹ ∈ Q :=
      Q.mul_mem (hQ_norm.conj_mem y hy x) (Q.inv_mem hy)
    have h1 : x * y * x⁻¹ * y⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hinf ▸ Subgroup.mem_inf.mpr ⟨hmemP, hmemQ⟩)
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [h1, one_mul]
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have ha : a ∈ P ⊔ Q := hsup ▸ Subgroup.mem_top a
  have hb : b ∈ P ⊔ Q := hsup ▸ Subgroup.mem_top b
  rw [← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul] at ha hb
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := ha
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := hb
  have hx12 : x₁ * x₂ = x₂ * x₁ :=
    congrArg Subtype.val (@IsMulCommutative.is_comm P _ hP_comm |>.comm ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)
  have hy12 : y₁ * y₂ = y₂ * y₁ :=
    congrArg Subtype.val (@IsMulCommutative.is_comm Q _ hQ_comm |>.comm ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩)
  have hxy1 : y₁ * x₂ = x₂ * y₁ := (hPQ_comm x₂ hx₂ y₁ hy₁).symm
  have hxy2 : y₂ * x₁ = x₁ * y₂ := (hPQ_comm x₁ hx₁ y₂ hy₂).symm
  calc (x₁ * y₁) * (x₂ * y₂) = x₁ * (y₁ * x₂) * y₂ := by group
    _ = x₁ * (x₂ * y₁) * y₂ := by rw [hxy1]
    _ = (x₁ * x₂) * (y₁ * y₂) := by group
    _ = (x₂ * x₁) * (y₂ * y₁) := by rw [hx12, hy12]
    _ = x₂ * (x₁ * y₂) * y₁ := by group
    _ = x₂ * (y₂ * x₁) * y₁ := by rw [← hxy2]
    _ = (x₂ * y₂) * (x₁ * y₁) := by group

end Helpers

/-! ### Converse Directions of Theorem 1.1 -/

section Converse

/-- A finite group of prime order has dense normalizers (vacuously, as its subgroup lattice
has length $1$). -/
theorem hasDenseNormalizers_of_prime_card {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) : HasDenseNormalizers G := by
  rw [hasDenseNormalizers_iff]
  intro H K hHK hnot
  exfalso
  apply hnot
  have hHK_lt : Nat.card H < Nat.card K := subgroup_card_lt_of_lt hHK
  have hK_dvd : Nat.card K ∣ p := hcard ▸ Subgroup.card_subgroup_dvd_card K
  have hH_dvd : Nat.card H ∣ p := hcard ▸ Subgroup.card_subgroup_dvd_card H
  have hK_eq : Nat.card K = p := by
    rcases (Nat.dvd_prime hp).mp hK_dvd with hK1 | hKp
    · have : 0 < Nat.card H := Nat.card_pos
      omega
    · exact hKp
  have hH_eq : Nat.card H = 1 := by
    rcases (Nat.dvd_prime hp).mp hH_dvd with hH1 | hHp
    · exact hH1
    · omega
  have hH_bot : H = ⊥ := Subgroup.card_eq_one.mp hH_eq
  have hK_top : K = ⊤ := Subgroup.eq_top_of_card_eq K (hK_eq.trans hcard.symm)
  subst hH_bot hK_top
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  refine ⟨bot_lt_top, fun M hbotM hMtop ↦ ?_⟩
  have hM_dvd : Nat.card M ∣ p := hcard ▸ Subgroup.card_subgroup_dvd_card M
  rcases (Nat.dvd_prime hp).mp hM_dvd with hM1 | hMp
  · exact hbotM.ne (Subgroup.card_eq_one.mp hM1).symm
  · exact hMtop.ne (Subgroup.eq_top_of_card_eq M (hMp.trans hcard.symm))

private lemma hasDenseNormalizers_of_not_isMulCommutative_of_card_prime_mul_lt
    {G : Type*} [Group G] [Finite G] (hnc : ¬ IsMulCommutative G)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hcard : Nat.card G = p * q) :
    HasDenseNormalizers G := by
  obtain ⟨P, hP_card⟩ :=
    exists_prime_order_subgroup_of_dvd hp (hcard ▸ dvd_mul_right p q)
  obtain ⟨Q, hQ_card⟩ :=
    exists_prime_order_subgroup_of_dvd hq (hcard ▸ dvd_mul_left q p)
  have hQ_norm : Q.Normal := normal_of_prime_card_lt hq hpq hcard Q hQ_card
  have hP_not_norm : ¬ P.Normal := fun hP_norm ↦
    hnc (isMulCommutative_of_normal_prime_subgroups hp hq hpq.ne hcard P Q hP_card hQ_card
      hP_norm hQ_norm)
  have hNP_eq : Subgroup.normalizer (P : Set G) = P := by
    apply le_antisymm _ Subgroup.le_normalizer
    have hNP_lt : Subgroup.normalizer (P : Set G) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦
        hP_not_norm ((Subgroup.normalizer_eq_top_iff).mp htop)
    have hP_dvd : p ∣ Nat.card (Subgroup.normalizer (P : Set G)) :=
      hP_card ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
    have hNP_dvd : Nat.card (Subgroup.normalizer (P : Set G)) ∣ p * q :=
      hcard ▸ Subgroup.card_subgroup_dvd_card _
    have hNP_lt_card : Nat.card (Subgroup.normalizer (P : Set G)) < p * q := by
      have h1 := subgroup_card_lt_of_lt hNP_lt
      rwa [Subgroup.card_top, hcard] at h1
    obtain ⟨m, hm⟩ := hP_dvd
    rw [hm] at hNP_dvd hNP_lt_card
    have hm_dvd : m ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hNP_dvd
    have hm_eq : m = 1 := by
      rcases (Nat.dvd_prime hq).mp hm_dvd with rfl | rfl
      · rfl
      · omega
    exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
      (by rw [hm, hm_eq, mul_one, hP_card])).ge
  rw [hasDenseNormalizers_iff_exists_normalizer]
  intro H K ⟨M, hHM, hMK⟩
  have hHM_lt : Nat.card H < Nat.card M := subgroup_card_lt_of_lt hHM
  have hMK_lt : Nat.card M < Nat.card K := subgroup_card_lt_of_lt hMK
  obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hHM.le
  obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hMK.le
  have hK_dvd : Nat.card K ∣ p * q := hcard ▸ Subgroup.card_subgroup_dvd_card K
  obtain ⟨c, hc⟩ := hK_dvd
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hM_pos : 0 < Nat.card M := Nat.card_pos
  have ha2 : 2 ≤ a := by nlinarith
  have hb2 : 2 ≤ b := by nlinarith
  have hH_eq_one : Nat.card H = 1 :=
    eq_one_of_mul_mul_dvd_prime_mul hp hq ha2 hb2
      ⟨c, by linear_combination hc + c * hb + c * b * ha⟩
  have hc_eq_one : c = 1 :=
    eq_one_of_mul_mul_dvd_prime_mul hp hq ha2 hb2
      ⟨Nat.card H, by linear_combination hc + c * hb + c * b * ha⟩
  have hH_bot : H = ⊥ := Subgroup.card_eq_one.mp hH_eq_one
  have hK_top : K = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [hcard, hc, hc_eq_one, mul_one]
  refine ⟨P, ?_, ?_⟩
  · rw [hH_bot, hNP_eq, bot_lt_iff_ne_bot]
    intro hbot
    rw [hbot, Subgroup.card_bot] at hP_card
    exact hp.ne_one hP_card.symm
  · rw [hK_top, hNP_eq, lt_top_iff_ne_top]
    intro htop
    have : Nat.card P = Nat.card G := by rw [htop, Subgroup.card_top]
    rw [hP_card, hcard] at this
    have hq1 : q = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (this.symm.trans (mul_one p).symm)
    exact hq.ne_one hq1

/-- A finite non-abelian group of order $pq$ ($p, q$ primes) has dense normalizers. -/
theorem hasDenseNormalizers_of_not_isMulCommutative_of_card_prime_mul
    {G : Type*} [Group G] [Finite G] (hnc : ¬ IsMulCommutative G)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q) :
    HasDenseNormalizers G := by
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact hasDenseNormalizers_of_not_isMulCommutative_of_card_prime_mul_lt hnc hp hq hpq hcard
  · exfalso
    rw [← sq] at hcard
    exact hnc (isMulCommutative_of_card_eq_prime_sq hp hcard)
  · exact hasDenseNormalizers_of_not_isMulCommutative_of_card_prime_mul_lt hnc hq hp hpq
      (mul_comm p q ▸ hcard)

end Converse

/-! ### Forward Directions and Main Theorem 1.1 -/

section Forward

/-- No finite group whose order is divisible by $p^2$ ($p$ prime) has dense normalizers. -/
theorem not_hasDenseNormalizers_of_prime_sq_dvd {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ Nat.card G) : ¬ HasDenseNormalizers G := by
  intro hdense
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₁, hP₁_card⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
  obtain ⟨Q₀, hQ₀_card⟩ := exists_prime_order_subgroup_of_dvd hp
    (hP₁_card ▸ dvd_pow_self p (by decide : 2 ≠ 0))
  let Q₁ : Subgroup G := Q₀.map P₁.subtype
  have hQ₁_card : Nat.card Q₁ = p := by
    rw [Subgroup.card_map_of_injective P₁.subtype_injective, hQ₀_card]
  have hQ₁_le : Q₁ ≤ P₁ := Subgroup.map_subtype_le Q₀
  have hbot_Q₁ : ⊥ < Q₁ :=
    bot_lt_iff_ne_bot.mpr ((Subgroup.one_lt_card_iff_ne_bot Q₁).mp (hQ₁_card ▸ hp.one_lt))
  have hQ₁_P₁ : Q₁ < P₁ := lt_of_le_of_ne hQ₁_le fun heq ↦ by
    have hcard_eq : Nat.card Q₁ = Nat.card P₁ := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
    rw [hQ₁_card, hP₁_card, sq] at hcard_eq
    exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (hcard_eq.symm.trans (mul_one p).symm))
  rw [hasDenseNormalizers_iff_exists_normalizer] at hdense
  obtain ⟨H, hbot_NH, hNH_P₁⟩ := hdense ⊥ P₁ ⟨Q₁, hbot_Q₁, hQ₁_P₁⟩
  have hNH_gt : 1 < Nat.card (Subgroup.normalizer (H : Set G)) :=
    (Subgroup.one_lt_card_iff_ne_bot _).mpr hbot_NH.ne'
  have hNH_lt : Nat.card (Subgroup.normalizer (H : Set G)) < p ^ 2 :=
    hP₁_card ▸ subgroup_card_lt_of_lt hNH_P₁
  have hNH_dvd : Nat.card (Subgroup.normalizer (H : Set G)) ∣ p ^ 2 :=
    hP₁_card ▸ Subgroup.card_dvd_of_le hNH_P₁.le
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hNH_dvd
  have hk1 : k = 1 := by
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have hk0' : k = 0 := by omega
      rw [hk0', pow_zero] at hk
      omega
    · rfl
    · have hle : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      omega
  have hNH_card : Nat.card (Subgroup.normalizer (H : Set G)) = p := by rw [hk, hk1, pow_one]
  have hH_dvd : Nat.card H ∣ p :=
    hNH_card ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
  rcases (Nat.dvd_prime hp).mp hH_dvd with hH1 | _
  · have hH_bot : H = ⊥ := Subgroup.card_eq_one.mp hH1
    have hNH_top : Subgroup.normalizer (H : Set G) = ⊤ := by
      rw [hH_bot]
      exact Subgroup.normalizer_eq_top_iff.mpr ⟨fun x hx g ↦ by simp [Subgroup.mem_bot.mp hx]⟩
    have htop_lt : Nat.card (⊤ : Subgroup G) < p ^ 2 := hNH_top ▸ hNH_lt
    rw [Subgroup.card_top] at htop_lt
    have hle : p ^ 2 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hdvd
    omega
  · have hP₁_comm : IsMulCommutative P₁ := isMulCommutative_of_card_eq_prime_sq hp hP₁_card
    have hH_le_P₁ : H ≤ P₁ := le_trans Subgroup.le_normalizer hNH_P₁.le
    have hP₁_le_NH : P₁ ≤ Subgroup.normalizer (H : Set G) := by
      intro x hx
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have hcomm : (⟨x, hx⟩ : P₁) * ⟨h, hH_le_P₁ hh⟩ = ⟨h, hH_le_P₁ hh⟩ * ⟨x, hx⟩ :=
          @IsMulCommutative.is_comm P₁ _ hP₁_comm |>.comm _ _
        have hval : x * h = h * x := congrArg Subtype.val hcomm
        rw [hval, mul_inv_cancel_right]
        exact hh
      · intro hconj
        have hcomm : (⟨x, hx⟩ : P₁)⁻¹ * ⟨x * h * x⁻¹, hH_le_P₁ hconj⟩ =
            ⟨x * h * x⁻¹, hH_le_P₁ hconj⟩ * (⟨x, hx⟩ : P₁)⁻¹ :=
          @IsMulCommutative.is_comm P₁ _ hP₁_comm |>.comm _ _
        have hval : x⁻¹ * (x * h * x⁻¹) = (x * h * x⁻¹) * x⁻¹ := congrArg Subtype.val hcomm
        have hheq : h = x * h * x⁻¹ := by
          calc h = x⁻¹ * (x * h * x⁻¹) * x := by group
            _ = (x * h * x⁻¹) * x⁻¹ * x := by rw [hval]
            _ = x * h * x⁻¹ := by group
        exact hheq ▸ hconj
    have hle_card : p ^ 2 ≤ p := by
      calc p ^ 2 = Nat.card P₁ := hP₁_card.symm
        _ ≤ Nat.card (Subgroup.normalizer (H : Set G)) :=
          Nat.le_of_dvd (hNH_card ▸ hp.pos) (Subgroup.card_dvd_of_le hP₁_le_NH)
        _ = p := hNH_card
    nlinarith [hp.two_le]

private lemma exists_two_distinct_prime_dvd {n p : ℕ} (hsq : Squarefree n)
    (hp : p.Prime) (hp_dvd : p ∣ n) (hnp : n ≠ p) :
    ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ q ∣ n := by
  obtain ⟨m, hm⟩ := hp_dvd
  have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hm; exact hsq.ne_zero hm
  have hm_ne1 : m ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hm; exact hnp hm
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm_ne1
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hpq : p ≠ q := by
    intro hpq_eq
    obtain ⟨k, hk⟩ := hqm
    have hdvd_sq : p * p ∣ n := ⟨k, by rw [hm, hk, ← hpq_eq]; ring⟩
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd_sq))
  exact ⟨q, hq, hpq, dvd_trans hqm ⟨p, by rw [hm, mul_comm]⟩⟩

private lemma exists_cyclic_subgroup_card_prime_mul_of_three_primes
    {G : Type*} [Group G] [Finite G] (hsq : Squarefree (Nat.card G))
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp_dvd : p ∣ Nat.card G) (hq_dvd : q ∣ Nat.card G) (hr_dvd : r ∣ Nat.card G) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ ∃ K : Subgroup G, IsCyclic K ∧ Nat.card K = a * b := by
  by_cases hcomm : IsMulCommutative G
  · let _ := Fintype.ofFinite G
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx_ord⟩ :=
      exists_prime_orderOf_dvd_card p (Nat.card_eq_fintype_card (α := G) ▸ hp_dvd)
    obtain ⟨y, hy_ord⟩ :=
      exists_prime_orderOf_dvd_card q (Nat.card_eq_fintype_card (α := G) ▸ hq_dvd)
    have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
      rw [hx_ord, hy_ord]
      exact (Nat.coprime_primes hp hq).mpr hpq
    have hxy_ord : orderOf (x * y) = p * q := by
      rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx_ord, hy_ord]
    exact ⟨p, q, hp, hq, hpq, Subgroup.zpowers (x * y), inferInstance,
      by rw [Nat.card_zpowers, hxy_ord]⟩
  · have hZ : IsZGroup G := IsZGroup.of_squarefree hsq
    have hZM : IsZMGroup G := ⟨‹Finite G›, hcomm, hZ⟩
    obtain ⟨m, n, s, hn, hs, hm_lt, hn_lt, _, _, _, ⟨e⟩⟩ := hZM.exists_mulEquiv_zmGroup
    have hfin_zm : Finite (ZMGroup m n s hn hs) := Finite.of_equiv G e.toEquiv
    have hcard_eq : Nat.card G = m * n :=
      (Nat.card_congr e.toEquiv).trans (ZMGroup.nat_card m n s hn hs)
    have helper_m : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b → a ∣ m → b ∣ m →
        ∃ K : Subgroup G, IsCyclic K ∧ Nat.card K = a * b := by
      intro a b ha hb hab ham hbm
      have hab_dvd : a * b ∣ m := ((Nat.coprime_primes ha hb).mpr hab).mul_dvd_of_dvd_of_dvd ham hbm
      let a₀ := ZMGroup.a m n s hn hs
      have ha₀_ord : orderOf a₀ = m := ZMGroup.orderOf_a m n s hn hs
      have hpow_ord : orderOf (a₀ ^ (orderOf a₀ / (a * b))) = a * b :=
        orderOf_pow_div_eq a₀ (by rw [ha₀_ord]; exact hab_dvd) (mul_pos ha.pos hb.pos)
      let K0 := Subgroup.zpowers (a₀ ^ (orderOf a₀ / (a * b)))
      let K := K0.map e.symm.toMonoidHom
      have hK_cyc : IsCyclic K :=
        isCyclic_of_surjective _ (Subgroup.equivMapOfInjective K0 e.symm.toMonoidHom
          e.symm.injective).surjective
      have hK_card : Nat.card K = a * b := by
        rw [Subgroup.card_map_of_injective e.symm.injective, Nat.card_zpowers, hpow_ord]
      exact ⟨K, hK_cyc, hK_card⟩
    have helper_n : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b → a ∣ n → b ∣ n →
        ∃ K : Subgroup G, IsCyclic K ∧ Nat.card K = a * b := by
      intro a b ha hb hab han hbn
      have hab_dvd : a * b ∣ n := ((Nat.coprime_primes ha hb).mpr hab).mul_dvd_of_dvd_of_dvd han hbn
      let b₀ := ZMGroup.b m n s hn hs
      have hb₀_ord : orderOf b₀ = n := ZMGroup.orderOf_b m n s hn hs
      have hpow_ord : orderOf (b₀ ^ (orderOf b₀ / (a * b))) = a * b :=
        orderOf_pow_div_eq b₀ (by rw [hb₀_ord]; exact hab_dvd) (mul_pos ha.pos hb.pos)
      let K0 := Subgroup.zpowers (b₀ ^ (orderOf b₀ / (a * b)))
      let K := K0.map e.symm.toMonoidHom
      have hK_cyc : IsCyclic K :=
        isCyclic_of_surjective _ (Subgroup.equivMapOfInjective K0 e.symm.toMonoidHom
          e.symm.injective).surjective
      have hK_card : Nat.card K = a * b := by
        rw [Subgroup.card_map_of_injective e.symm.injective, Nat.card_zpowers, hpow_ord]
      exact ⟨K, hK_cyc, hK_card⟩
    rw [hcard_eq] at hp_dvd hq_dvd hr_dvd
    rcases hp.dvd_mul.mp hp_dvd with hpm | hpn <;>
      rcases hq.dvd_mul.mp hq_dvd with hqm | hqn <;>
      rcases hr.dvd_mul.mp hr_dvd with hrm | hrn
    · obtain ⟨K, hK_cyc, hK_card⟩ := helper_m hp hq hpq hpm hqm
      exact ⟨p, q, hp, hq, hpq, K, hK_cyc, hK_card⟩
    · obtain ⟨K, hK_cyc, hK_card⟩ := helper_m hp hq hpq hpm hqm
      exact ⟨p, q, hp, hq, hpq, K, hK_cyc, hK_card⟩
    · obtain ⟨K, hK_cyc, hK_card⟩ := helper_m hp hr hpr hpm hrm
      exact ⟨p, r, hp, hr, hpr, K, hK_cyc, hK_card⟩
    · obtain ⟨K, hK_cyc, hK_card⟩ := helper_n hq hr hqr hqn hrn
      exact ⟨q, r, hq, hr, hqr, K, hK_cyc, hK_card⟩
    · obtain ⟨K, hK_cyc, hK_card⟩ := helper_m hq hr hqr hqm hrm
      exact ⟨q, r, hq, hr, hqr, K, hK_cyc, hK_card⟩
    · obtain ⟨K, hK_cyc, hK_card⟩ := helper_n hp hr hpr hpn hrn
      exact ⟨p, r, hp, hr, hpr, K, hK_cyc, hK_card⟩
    · obtain ⟨K, hK_cyc, hK_card⟩ := helper_n hp hq hpq hpn hqn
      exact ⟨p, q, hp, hq, hpq, K, hK_cyc, hK_card⟩
    · obtain ⟨K, hK_cyc, hK_card⟩ := helper_n hp hq hpq hpn hqn
      exact ⟨p, q, hp, hq, hpq, K, hK_cyc, hK_card⟩

/-- No finite group of square-free order divisible by three distinct primes has dense
normalizers. -/
theorem not_hasDenseNormalizers_of_three_primes {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp_dvd : p ∣ Nat.card G) (hq_dvd : q ∣ Nat.card G) (hr_dvd : r ∣ Nat.card G) :
    ¬ HasDenseNormalizers G := by
  intro hdense
  obtain ⟨a, b, ha, hb, _, K, hK_cyc, hK_card⟩ :=
    exists_cyclic_subgroup_card_prime_mul_of_three_primes hsq hp hq hr hpq hpr hqr
      hp_dvd hq_dvd hr_dvd
  obtain ⟨M0, hM0_card⟩ :=
    exists_prime_order_subgroup_of_dvd ha (hK_card ▸ dvd_mul_right a b)
  let M : Subgroup G := M0.map K.subtype
  have hM_card : Nat.card M = a := by
    rw [Subgroup.card_map_of_injective K.subtype_injective, hM0_card]
  have hM_le : M ≤ K := Subgroup.map_subtype_le M0
  have hbot_M : ⊥ < M :=
    bot_lt_iff_ne_bot.mpr ((Subgroup.one_lt_card_iff_ne_bot M).mp (hM_card ▸ ha.one_lt))
  have hM_K : M < K := lt_of_le_of_ne hM_le fun heq ↦ by
    have hcard_eq : Nat.card M = Nat.card K := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
    rw [hM_card, hK_card] at hcard_eq
    exact hb.ne_one (Nat.eq_of_mul_eq_mul_left ha.pos (hcard_eq.symm.trans (mul_one a).symm))
  rw [hasDenseNormalizers_iff_exists_normalizer] at hdense
  obtain ⟨H, hbot_NH, hNH_K⟩ := hdense ⊥ K ⟨M, hbot_M, hM_K⟩
  have hNH_gt : 1 < Nat.card (Subgroup.normalizer (H : Set G)) :=
    (Subgroup.one_lt_card_iff_ne_bot _).mpr hbot_NH.ne'
  have hNH_lt : Nat.card (Subgroup.normalizer (H : Set G)) < a * b :=
    hK_card ▸ subgroup_card_lt_of_lt hNH_K
  have hNH_dvd : Nat.card (Subgroup.normalizer (H : Set G)) ∣ a * b :=
    hK_card ▸ Subgroup.card_dvd_of_le hNH_K.le
  have hNH_prime : (Nat.card (Subgroup.normalizer (H : Set G))).Prime :=
    prime_of_dvd_prime_mul ha hb hNH_gt hNH_lt hNH_dvd
  have hH_dvd : Nat.card H ∣ Nat.card (Subgroup.normalizer (H : Set G)) :=
    Subgroup.card_dvd_of_le Subgroup.le_normalizer
  rcases (Nat.dvd_prime hNH_prime).mp hH_dvd with hH1 | _
  · have hH_bot : H = ⊥ := Subgroup.card_eq_one.mp hH1
    have hNH_top : Subgroup.normalizer (H : Set G) = ⊤ := by
      rw [hH_bot]
      exact Subgroup.normalizer_eq_top_iff.mpr ⟨fun x hx g ↦ by simp [Subgroup.mem_bot.mp hx]⟩
    have hG_eq : Nat.card G = a * b := by
      have h1 : Nat.card G ≤ Nat.card K := by
        simpa [hNH_top] using Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hNH_K.le)
      have h2 : Nat.card K ≤ Nat.card G :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card K)
      omega
    have hp_ab : p ∣ a * b := hG_eq ▸ hp_dvd
    have hq_ab : q ∣ a * b := hG_eq ▸ hq_dvd
    have hr_ab : r ∣ a * b := hG_eq ▸ hr_dvd
    rcases hp.dvd_mul.mp hp_ab with hpa | hpb <;>
      rcases hq.dvd_mul.mp hq_ab with hqa | hqb <;>
      rcases hr.dvd_mul.mp hr_ab with hra | hrb
    · exact hpq (((Nat.dvd_prime ha).mp hpa).resolve_left hp.ne_one |>.trans
        (((Nat.dvd_prime ha).mp hqa).resolve_left hq.ne_one).symm)
    · exact hpq (((Nat.dvd_prime ha).mp hpa).resolve_left hp.ne_one |>.trans
        (((Nat.dvd_prime ha).mp hqa).resolve_left hq.ne_one).symm)
    · exact hpr (((Nat.dvd_prime ha).mp hpa).resolve_left hp.ne_one |>.trans
        (((Nat.dvd_prime ha).mp hra).resolve_left hr.ne_one).symm)
    · exact hqr (((Nat.dvd_prime hb).mp hqb).resolve_left hq.ne_one |>.trans
        (((Nat.dvd_prime hb).mp hrb).resolve_left hr.ne_one).symm)
    · exact hqr (((Nat.dvd_prime ha).mp hqa).resolve_left hq.ne_one |>.trans
        (((Nat.dvd_prime ha).mp hra).resolve_left hr.ne_one).symm)
    · exact hpr (((Nat.dvd_prime hb).mp hpb).resolve_left hp.ne_one |>.trans
        (((Nat.dvd_prime hb).mp hrb).resolve_left hr.ne_one).symm)
    · exact hpq (((Nat.dvd_prime hb).mp hpb).resolve_left hp.ne_one |>.trans
        (((Nat.dvd_prime hb).mp hqb).resolve_left hq.ne_one).symm)
    · exact hpq (((Nat.dvd_prime hb).mp hpb).resolve_left hp.ne_one |>.trans
        (((Nat.dvd_prime hb).mp hqb).resolve_left hq.ne_one).symm)
  · have hK_comm : IsMulCommutative K := inferInstance
    have hH_le_K : H ≤ K := le_trans Subgroup.le_normalizer hNH_K.le
    have hK_le_NH : K ≤ Subgroup.normalizer (H : Set G) := by
      intro x hx
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have hcomm : (⟨x, hx⟩ : K) * ⟨h, hH_le_K hh⟩ = ⟨h, hH_le_K hh⟩ * ⟨x, hx⟩ :=
          @IsMulCommutative.is_comm K _ hK_comm |>.comm _ _
        have hval : x * h = h * x := congrArg Subtype.val hcomm
        rw [hval, mul_inv_cancel_right]
        exact hh
      · intro hconj
        have hcomm : (⟨x, hx⟩ : K)⁻¹ * ⟨x * h * x⁻¹, hH_le_K hconj⟩ =
            ⟨x * h * x⁻¹, hH_le_K hconj⟩ * (⟨x, hx⟩ : K)⁻¹ :=
          @IsMulCommutative.is_comm K _ hK_comm |>.comm _ _
        have hval : x⁻¹ * (x * h * x⁻¹) = (x * h * x⁻¹) * x⁻¹ := congrArg Subtype.val hcomm
        have hheq : h = x * h * x⁻¹ := by
          calc h = x⁻¹ * (x * h * x⁻¹) * x := by group
            _ = (x * h * x⁻¹) * x⁻¹ * x := by rw [hval]
            _ = x * h * x⁻¹ := by group
        exact hheq ▸ hconj
    exact hNH_K.not_ge hK_le_NH

private lemma not_hasDenseNormalizers_of_isMulCommutative_of_card_prime_mul
    {G : Type*} [Group G] [Finite G] (hcomm : IsMulCommutative G)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q) :
    ¬ HasDenseNormalizers G := by
  intro hdense
  obtain ⟨M, hM_card⟩ :=
    exists_prime_order_subgroup_of_dvd hp (hcard ▸ dvd_mul_right p q)
  have hbot_M : ⊥ < M :=
    bot_lt_iff_ne_bot.mpr ((Subgroup.one_lt_card_iff_ne_bot M).mp (hM_card ▸ hp.one_lt))
  have hM_top : M < ⊤ := lt_of_le_of_ne le_top fun heq ↦ by
    have hcard_eq : Nat.card M = Nat.card (⊤ : Subgroup G) :=
      congrArg (fun H : Subgroup G ↦ Nat.card H) heq
    rw [Subgroup.card_top, hM_card, hcard] at hcard_eq
    exact hq.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (hcard_eq.symm.trans (mul_one p).symm))
  rw [hasDenseNormalizers_iff_exists_normalizer] at hdense
  obtain ⟨H, _, hNH_top⟩ := hdense ⊥ ⊤ ⟨M, hbot_M, hM_top⟩
  have hH_norm : H.Normal := Subgroup.normal_of_isMulCommutative H
  exact hNH_top.ne (Subgroup.normalizer_eq_top_iff.mpr hH_norm)

/-- Classification of nontrivial finite groups with dense normalizers: a nontrivial
finite group $G$ has dense normalizers if and only if $G$ is either cyclic of prime order or
non-abelian of order $pq$ for some primes $p$ and $q$. -/
theorem hasDenseNormalizers_iff_of_nontrivial {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    HasDenseNormalizers G ↔
      (∃ p : ℕ, p.Prime ∧ Nat.card G = p) ∨
        (¬ IsMulCommutative G ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.card G = p * q) := by
  constructor
  · intro hdense
    have hsq : Squarefree (Nat.card G) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp ⟨k, hk⟩
      exact not_hasDenseNormalizers_of_prime_sq_dvd hp ⟨k, by rw [hk, sq]⟩ hdense
    have h1_lt : 1 < Nat.card G := Finite.one_lt_card
    let p := (Nat.card G).minFac
    have hp : p.Prime := Nat.minFac_prime h1_lt.ne'
    have hp_dvd : p ∣ Nat.card G := Nat.minFac_dvd (Nat.card G)
    by_cases hGp : Nat.card G = p
    · exact Or.inl ⟨p, hp, hGp⟩
    · obtain ⟨q, hq, hpq, hq_dvd⟩ := exists_two_distinct_prime_dvd hsq hp hp_dvd hGp
      have hpq_dvd : p * q ∣ Nat.card G :=
        ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
      obtain ⟨k, hk⟩ := hpq_dvd
      have hk0 : k ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hk
        exact Nat.card_pos.ne' hk
      have hk1 : k = 1 := by
        by_contra hk_ne1
        let r := k.minFac
        have hr : r.Prime := Nat.minFac_prime hk_ne1
        have hrk : r ∣ k := Nat.minFac_dvd k
        have hpr : p ≠ r := by
          intro hpr_eq
          obtain ⟨t, ht⟩ := hrk
          have hsq' : p * p ∣ Nat.card G := ⟨q * t, by rw [hk, ht, ← hpr_eq]; ring⟩
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hsq'))
        have hqr : q ≠ r := by
          intro hqr_eq
          obtain ⟨t, ht⟩ := hrk
          have hsq' : q * q ∣ Nat.card G := ⟨p * t, by rw [hk, ht, ← hqr_eq]; ring⟩
          exact hq.ne_one (Nat.isUnit_iff.mp (hsq q hsq'))
        have hr_dvd : r ∣ Nat.card G := dvd_trans hrk ⟨p * q, by rw [hk, mul_comm]⟩
        exact not_hasDenseNormalizers_of_three_primes hsq hp hq hr hpq hpr hqr
          hp_dvd hq_dvd hr_dvd hdense
      have hG_eq : Nat.card G = p * q := by rw [hk, hk1, mul_one]
      refine Or.inr ⟨fun hcomm ↦
        not_hasDenseNormalizers_of_isMulCommutative_of_card_prime_mul hcomm hp hq hG_eq hdense,
        p, q, hp, hq, hG_eq⟩
  · rintro (⟨p, hp, hcard⟩ | ⟨hnc, p, q, hp, hq, hcard⟩)
    · exact hasDenseNormalizers_of_prime_card hp hcard
    · exact hasDenseNormalizers_of_not_isMulCommutative_of_card_prime_mul hnc hp hq hcard

/-- Unrestricted classification of finite groups with dense normalizers (including the trivial
group `Subsingleton G`, which vacuously has dense normalizers since its subgroup lattice has no
strict inclusions). -/
theorem hasDenseNormalizers_iff_classification {G : Type*} [Group G] [Finite G] :
    HasDenseNormalizers G ↔
      Subsingleton G ∨
        (∃ p : ℕ, p.Prime ∧ Nat.card G = p) ∨
        (¬ IsMulCommutative G ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.card G = p * q) := by
  by_cases hnt : Nontrivial G
  · rw [hasDenseNormalizers_iff_of_nontrivial]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (not_subsingleton_iff_nontrivial.mpr hnt)⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨fun _ ↦ Or.inl hnt, fun _ ↦ ?_⟩
    rw [hasDenseNormalizers_iff]
    intro H K hHK
    exact absurd (Subsingleton.elim H K) hHK.ne

/-- Witness: the trivial cyclic group `Multiplicative (ZMod 1)` vacuously satisfies
`HasDenseNormalizers`. -/
theorem hasDenseNormalizers_multiplicative_zmod_one :
    HasDenseNormalizers (Multiplicative (ZMod 1)) :=
  hasDenseNormalizers_iff_classification.mpr (Or.inl inferInstance)

end Forward

end Papers.arxiv_2503_22966

end
