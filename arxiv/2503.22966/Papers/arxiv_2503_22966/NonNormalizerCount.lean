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

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2503_22966.Basic
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Non-Normalizer Sets, Subgroup-Lattice Obstructions, and Cyclicity of Sylow Subgroups

This module develops the non-normalizer set $L(G) \setminus N_G$ and the general structural
obstructions used in the proofs of Lemma 2.1 and Theorem 1.2 of Marius Tărnăuceanu's
*"Finite groups with many normalizers"* (`arXiv:2503.22966`):

- `nonNormalizerSet G`: the set $L(G) \setminus N_G$ of subgroups not occurring as normalizers,
  with partition identity $|L(G) \setminus N_G| + |N_G| = |L(G)|$ and isomorphism invariance.
- **General normalizer-set obstructions**:
  - Every proper subgroup $H < A$ of an abelian subgroup $A \le G$ lies in $L(G) \setminus N_G$.
  - Every proper subgroup $H \le A$ of a normal cyclic subgroup $A \trianglelefteq G$ ($H \ne \top$)
    lies in $L(G) \setminus N_G$.
  - For any finite subgroup $K \le G$ satisfying $K \le N_G(M)$ for all $M \le K$,
    $|L(K)| - 1 \le |L(G) \setminus N_G|$.
- **Exact counts and lower bounds**:
  - $|L(G)| = \tau(|G|)$ and $|L(G) \setminus N_G| = \tau(|G|) - 1$ for finite cyclic groups $G$.
  - $|L(\mathbb{Z}_p^2)| = p + 3$, $p + 2 \le |L(G) \setminus N_G|$ whenever $G$ contains
    $\mathbb{Z}_p^2$, and $|L(\mathbb{Z}_2^2) \setminus N_{\mathbb{Z}_2^2}| = 4$.
  - Every subgroup of $Q_8$ is normal in $Q_8$, so $5 \le |L(G) \setminus N_G|$ whenever $G$
    contains $Q_{2^{k+2}}$ ($k \ge 1$).
  - Every finite group $G$ with $|L(G) \setminus N_G| \le 3$ has cyclic Sylow subgroups (hence is
    either cyclic or a ZM-group).
  - $\tau(m) + \tau(n) - 2 \le |L(\mathrm{ZM}(m, n, r)) \setminus N_{\mathrm{ZM}(m, n, r)}|$.

## Main declarations

- `Papers.arxiv_2503_22966.nonNormalizerSet`, `nonNormalizerSet_def`, `mem_nonNormalizerSet_iff`,
  `natCard_nonNormalizerSet_add_natCard_normalizerSet`, `natCard_normalizerSet_eq_sub_iff`,
  `subgroupEquivOfMulEquiv`, `normalizerSetEquivOfMulEquiv`, `nonNormalizerSetEquivOfMulEquiv`.
- `Papers.arxiv_2503_22966.not_mem_normalizerSet_of_lt_isMulCommutative`,
  `not_mem_normalizerSet_of_le_normal_isCyclic`,
  `not_mem_normalizerSet_of_forall_le_normalizer`,
  `natCard_subgroup_sub_one_le_nonNormalizerSet`.
- `Papers.arxiv_2503_22966.natCard_subgroup_of_isCyclic`,
  `natCard_normalizerSet_of_isMulCommutative`, `natCard_nonNormalizerSet_of_isCyclic`,
  `natCard_subgroup_elemAbelian_sq`, `prime_add_two_le_natCard_nonNormalizerSet_of_elemAbelian_sq`,
  `natCard_nonNormalizerSet_kleinFour`, `quaternionGroup_two_normal`,
  `five_le_natCard_nonNormalizerSet_of_quaternionGroup_two`,
  `five_le_natCard_nonNormalizerSet_of_quaternionGroup_two_pow`.
- `Papers.arxiv_2503_22966.isCyclic_sylow_of_natCard_nonNormalizerSet_le_three`,
  `isCyclic_or_isZMGroup_of_natCard_nonNormalizerSet_le_three`,
  `zmGroup_divisors_card_sub_two_le_nonNormalizerSet`.

## Source correspondence

- `main.tex`:
  - Section 1 & Section 2 (`Lemma 2.1` and `Theorem 1.2` setup).

## Formalization notes

None.
-/

public section

open scoped IsMulCommutative Pointwise

namespace Papers.arxiv_2503_22966

/-! ### 1. The Non-Normalizer Set `L(G) \ N_G` and General Obstructions -/

section NonNormalizerSetAPI

/-- The set $L(G) \setminus N_G$ of subgroups of $G$ that do not occur as the normalizer
$N_G(H)$ of any subgroup $H \le G$. -/
@[expose] def nonNormalizerSet (G : Type*) [Group G] : Set (Subgroup G) :=
  {H | H ∉ normalizerSet G}

/-- Definitional unfolding of `nonNormalizerSet`. -/
theorem nonNormalizerSet_def (G : Type*) [Group G] :
    nonNormalizerSet G = {H | H ∉ normalizerSet G} :=
  rfl

/-- Membership characterization for `nonNormalizerSet G`. -/
@[grind =]
theorem mem_nonNormalizerSet_iff {G : Type*} [Group G] {H : Subgroup G} :
    H ∈ nonNormalizerSet G ↔ ∀ L : Subgroup G, Subgroup.normalizer (L : Set G) ≠ H := by
  rw [nonNormalizerSet_def, normalizerSet_def]
  simp

/-- Partition identity $|L(G) \setminus N_G| + |N_G| = |L(G)|$ for every finite group $G$. -/
theorem natCard_nonNormalizerSet_add_natCard_normalizerSet {G : Type*} [Group G] [Finite G] :
    Nat.card (nonNormalizerSet G) + Nat.card (normalizerSet G) = Nat.card (Subgroup G) := by
  have hcompl : (normalizerSet G)ᶜ = nonNormalizerSet G := rfl
  have h1 := Set.ncard_add_ncard_compl (normalizerSet G)
  rw [hcompl, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, add_comm] at h1
  exact h1

/-- Subtraction equivalence: $|N_G| = |L(G)| - k$ if and only if $k \le |L(G)|$ and
$|L(G) \setminus N_G| = k$. -/
theorem natCard_normalizerSet_eq_sub_iff {G : Type*} [Group G] [Finite G] (k : ℕ) :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) - k ↔
      k ≤ Nat.card (Subgroup G) ∧ Nat.card (nonNormalizerSet G) = k := by
  have hadd := natCard_nonNormalizerSet_add_natCard_normalizerSet (G := G)
  have h1 := one_le_natCard_normalizerSet G
  omega

private lemma normalizer_map_mulEquiv' {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (L : Subgroup G) :
    Subgroup.normalizer (L.map e.toMonoidHom : Set H) =
      (Subgroup.normalizer (L : Set G)).map e.toMonoidHom := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨x, Subgroup.mem_normalizer_iff.mpr fun g ↦ ?_, rfl⟩
    have h := hx (e g)
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, ← map_inv, ← map_mul] at h
    exact h
  · rintro ⟨x', hx', hxx'⟩ h
    obtain ⟨g, rfl⟩ := e.surjective h
    have hx'' : x' = x := e.injective hxx'
    subst hx''
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, ← map_inv, ← map_mul]
    exact Subgroup.mem_normalizer_iff.mp hx' g

/-- Bijection between subgroup lattices induced by a group isomorphism. -/
def subgroupEquivOfMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup G ≃ Subgroup H where
  toFun K := K.map e.toMonoidHom
  invFun K := K.map e.symm.toMonoidHom
  left_inv K := by ext x; simp
  right_inv K := by ext x; simp

/-- Forward evaluation of `subgroupEquivOfMulEquiv`. -/
@[simp]
theorem subgroupEquivOfMulEquiv_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) : subgroupEquivOfMulEquiv e K = K.map e.toMonoidHom := by
  unfold subgroupEquivOfMulEquiv
  rfl

/-- Inverse evaluation of `subgroupEquivOfMulEquiv`. -/
@[simp]
theorem subgroupEquivOfMulEquiv_symm_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup H) : (subgroupEquivOfMulEquiv e).symm K = K.map e.symm.toMonoidHom := by
  unfold subgroupEquivOfMulEquiv
  rfl

/-- Bijection between normalizer sets induced by a group isomorphism. -/
def normalizerSetEquivOfMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    normalizerSet G ≃ normalizerSet H where
  toFun S := ⟨S.1.map e.toMonoidHom, by
    rcases S.2 with ⟨L, hL⟩
    exact ⟨L.map e.toMonoidHom, hL ▸ normalizer_map_mulEquiv' e L⟩⟩
  invFun T := ⟨T.1.map e.symm.toMonoidHom, by
    rcases T.2 with ⟨L, hL⟩
    exact ⟨L.map e.symm.toMonoidHom, hL ▸ normalizer_map_mulEquiv' e.symm L⟩⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv T := Subtype.ext (by ext x; simp)

/-- Underlying subgroup of `normalizerSetEquivOfMulEquiv e S`. -/
@[simp]
theorem normalizerSetEquivOfMulEquiv_apply_coe {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (S : normalizerSet G) :
    (normalizerSetEquivOfMulEquiv e S : Subgroup H) = S.1.map e.toMonoidHom := by
  unfold normalizerSetEquivOfMulEquiv
  rfl

/-- Underlying subgroup of `(normalizerSetEquivOfMulEquiv e).symm T`. -/
@[simp]
theorem normalizerSetEquivOfMulEquiv_symm_apply_coe {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (T : normalizerSet H) :
    ((normalizerSetEquivOfMulEquiv e).symm T : Subgroup G) = T.1.map e.symm.toMonoidHom := by
  unfold normalizerSetEquivOfMulEquiv
  rfl

/-- Transport of `nonNormalizerSet` across a group isomorphism. -/
def nonNormalizerSetEquivOfMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    nonNormalizerSet G ≃ nonNormalizerSet H where
  toFun S := ⟨S.1.map e.toMonoidHom, fun hmem ↦ by
    have hback := ((normalizerSetEquivOfMulEquiv e).symm ⟨S.1.map e.toMonoidHom, hmem⟩).2
    have hmap : (S.1.map e.toMonoidHom).map e.symm.toMonoidHom = S.1 := by ext x; simp
    change (S.1.map e.toMonoidHom).map e.symm.toMonoidHom ∈ normalizerSet G at hback
    rw [hmap] at hback
    exact S.2 hback⟩
  invFun T := ⟨T.1.map e.symm.toMonoidHom, fun hmem ↦ by
    have hfwd := (normalizerSetEquivOfMulEquiv e ⟨T.1.map e.symm.toMonoidHom, hmem⟩).2
    have hmap : (T.1.map e.symm.toMonoidHom).map e.toMonoidHom = T.1 := by ext x; simp
    change (T.1.map e.symm.toMonoidHom).map e.toMonoidHom ∈ normalizerSet H at hfwd
    rw [hmap] at hfwd
    exact T.2 hfwd⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv T := Subtype.ext (by ext x; simp)

/-- Underlying subgroup of `nonNormalizerSetEquivOfMulEquiv e S`. -/
@[simp]
theorem nonNormalizerSetEquivOfMulEquiv_apply_coe {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (S : nonNormalizerSet G) :
    (nonNormalizerSetEquivOfMulEquiv e S : Subgroup H) = S.1.map e.toMonoidHom := by
  unfold nonNormalizerSetEquivOfMulEquiv
  rfl

/-- Underlying subgroup of `(nonNormalizerSetEquivOfMulEquiv e).symm T`. -/
@[simp]
theorem nonNormalizerSetEquivOfMulEquiv_symm_apply_coe {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (T : nonNormalizerSet H) :
    ((nonNormalizerSetEquivOfMulEquiv e).symm T : Subgroup G) = T.1.map e.symm.toMonoidHom := by
  unfold nonNormalizerSetEquivOfMulEquiv
  rfl

/-- Isomorphic groups have equal numbers of subgroups. -/
theorem natCard_subgroup_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (Subgroup G) = Nat.card (Subgroup H) :=
  Nat.card_congr (subgroupEquivOfMulEquiv e)

/-- Isomorphic groups have equal numbers of normalizers. -/
theorem natCard_normalizerSet_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (normalizerSet G) = Nat.card (normalizerSet H) :=
  Nat.card_congr (normalizerSetEquivOfMulEquiv e)

/-- Isomorphic groups have equal numbers of non-normalizer subgroups. -/
theorem natCard_nonNormalizerSet_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (nonNormalizerSet G) = Nat.card (nonNormalizerSet H) :=
  Nat.card_congr (nonNormalizerSetEquivOfMulEquiv e)

/-- Invariance of $|N_G| = |L(G)| - k$ across group isomorphisms. -/
theorem natCard_normalizerSet_eq_sub_iff_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (k : ℕ) :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) - k ↔
      Nat.card (normalizerSet H) = Nat.card (Subgroup H) - k := by
  rw [natCard_normalizerSet_eq_of_mulEquiv e, natCard_subgroup_eq_of_mulEquiv e]

/-- Every proper subgroup of an abelian subgroup $A \le G$ belongs to $L(G) \setminus N_G$. -/
theorem not_mem_normalizerSet_of_lt_isMulCommutative {G : Type*} [Group G]
    {A H : Subgroup G} (hA : IsMulCommutative A) (hHA : H < A) :
    H ∈ nonNormalizerSet G := by
  rw [mem_nonNormalizerSet_iff]
  intro L hLH
  have hNA : Subgroup.normalizer (L : Set G) < A := hLH ▸ hHA
  have hLA : L < A := lt_of_le_of_lt Subgroup.le_normalizer hNA
  have hA_le : A ≤ Subgroup.normalizer (L : Set G) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro l
    have hcomm_fn : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u := fun u hu v hv ↦
      congrArg Subtype.val (@IsMulCommutative.is_comm A _ hA |>.comm ⟨u, hu⟩ ⟨v, hv⟩)
    constructor
    · intro hl
      rw [hcomm_fn x hx l (hLA.le hl), mul_inv_cancel_right]
      exact hl
    · intro hconj
      have h1 : x⁻¹ * (x * l * x⁻¹) = (x * l * x⁻¹) * x⁻¹ :=
        hcomm_fn x⁻¹ (A.inv_mem hx) (x * l * x⁻¹) (hLA.le hconj)
      have heq : l = x * l * x⁻¹ := by
        calc l = x⁻¹ * (x * l * x⁻¹) * x := by group
          _ = (x * l * x⁻¹) * x⁻¹ * x := by rw [h1]
          _ = x * l * x⁻¹ := by group
      exact heq ▸ hconj
  exact hNA.not_ge hA_le

/-- Every subgroup contained in a finite normal cyclic subgroup $A \trianglelefteq G$ (with
$H \ne \top$) belongs to $L(G) \setminus N_G$. -/
theorem not_mem_normalizerSet_of_le_normal_isCyclic {G : Type*} [Group G]
    {A H : Subgroup G} [Finite A] [IsCyclic A] (hA_norm : A.Normal)
    (hHA : H ≤ A) (hH_top : H ≠ ⊤) : H ∈ nonNormalizerSet G := by
  rw [mem_nonNormalizerSet_iff]
  intro L hLH
  have hLA : L ≤ A := le_trans Subgroup.le_normalizer (hLH ▸ hHA)
  have hL_norm_G : L.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    let xA : A := ⟨x, hLA hx⟩
    let gxA : A := ⟨g * x * g⁻¹, hA_norm.conj_mem x (hLA hx) g⟩
    have hxpow_G : (x : G) ^ orderOf xA = 1 := Subtype.ext_iff.mp (pow_orderOf_eq_one xA)
    have hgxpow_G : (g * x * g⁻¹) ^ orderOf gxA = 1 := Subtype.ext_iff.mp (pow_orderOf_eq_one gxA)
    have h1 : gxA ^ orderOf xA = 1 := by
      ext
      rw [Subgroup.coe_pow, Subgroup.coe_one, conj_pow, hxpow_G]
      group
    have h2 : xA ^ orderOf gxA = 1 := by
      ext
      rw [conj_pow] at hgxpow_G
      rw [Subgroup.coe_pow, Subgroup.coe_one]
      calc x ^ orderOf gxA = g⁻¹ * (g * x ^ orderOf gxA * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [hgxpow_G]
        _ = 1 := by group
    have hord_eq : orderOf gxA = orderOf xA :=
      Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    have hzp_eq : Subgroup.zpowers xA = Subgroup.zpowers gxA :=
      (IsCyclic.subgroup_eq_iff_card_eq).mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_eq])
    have hmem_zp : gxA ∈ Subgroup.zpowers xA := hzp_eq ▸ Subgroup.mem_zpowers gxA
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem_zp
    have hval : x ^ k = g * x * g⁻¹ := congrArg Subtype.val hk
    rw [← hval]
    exact L.zpow_mem hx k
  exact hH_top (hLH ▸ Subgroup.normalizer_eq_top_iff.mpr hL_norm_G)

/-- If $K \le G$ satisfies $K \le N_G(M)$ for every $M \le K$ (for example, when $K$ is abelian or
Hamiltonian), then every proper subgroup $H < K$ belongs to $L(G) \setminus N_G$. -/
theorem not_mem_normalizerSet_of_forall_le_normalizer {G : Type*} [Group G]
    {K H : Subgroup G} (hK : ∀ M : Subgroup G, M ≤ K → K ≤ Subgroup.normalizer (M : Set G))
    (hHK : H < K) : H ∈ nonNormalizerSet G := by
  rw [mem_nonNormalizerSet_iff]
  intro L hLH
  have hLK : L ≤ K := le_trans Subgroup.le_normalizer (hLH ▸ hHK.le)
  exact (hLH ▸ hHK).not_ge (hK L hLK)

private lemma natCard_lt_top_eq_sub_one (α : Type*) [Group α] [Finite α] :
    Nat.card {H : Subgroup α // H < ⊤} = Nat.card (Subgroup α) - 1 := by
  classical
  let _ := Fintype.ofFinite (Subgroup α)
  let _ := Fintype.ofFinite {H : Subgroup α // H < ⊤}
  let f : Subgroup α → Option {H : Subgroup α // H < ⊤} :=
    fun H ↦ if h : H < ⊤ then some ⟨H, h⟩ else none
  have hf_inj : Function.Injective f := by
    intro H₁ H₂ heq
    by_cases h1 : H₁ < ⊤ <;> by_cases h2 : H₂ < ⊤
    · simp only [f, h1, ↓reduceDIte, h2, Option.some.injEq] at heq
      exact congrArg Subtype.val heq
    · simp only [f, h1, ↓reduceDIte, h2, reduceCtorEq] at heq
    · simp only [f, h1, ↓reduceDIte, h2, reduceCtorEq] at heq
    · have ht1 : H₁ = ⊤ := not_ne_iff.mp (lt_top_iff_ne_top.not.mp h1)
      have ht2 : H₂ = ⊤ := not_ne_iff.mp (lt_top_iff_ne_top.not.mp h2)
      exact ht1.trans ht2.symm
  have hf_surj : Function.Surjective f := by
    intro x
    rcases x with _ | ⟨H, h⟩
    · exact ⟨⊤, by simp [f]⟩
    · exact ⟨H, by simp [f, h]⟩
  have hcard : Fintype.card (Subgroup α) = Fintype.card (Option {H : Subgroup α // H < ⊤}) :=
    Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
  rw [Fintype.card_option] at hcard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]
  omega

/-- Cardinality lower bound: if $K \le G$ satisfies $K \le N_G(M)$ for all $M \le K$, then
$|L(K)| - 1 \le |L(G) \setminus N_G|$. -/
theorem natCard_subgroup_sub_one_le_nonNormalizerSet {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (hK : ∀ M : Subgroup G, M ≤ K → K ≤ Subgroup.normalizer (M : Set G)) :
    Nat.card (Subgroup K) - 1 ≤ Nat.card (nonNormalizerSet G) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let _ := Fintype.ofFinite (Subgroup K)
  let f : {H : Subgroup K // H < ⊤} → nonNormalizerSet G := fun H ↦
    ⟨H.1.map K.subtype, not_mem_normalizerSet_of_forall_le_normalizer hK
      (lt_of_le_of_ne (Subgroup.map_subtype_le H.1) fun heq ↦ H.2.ne
        (top_unique fun x _ ↦ by
          have hx_mem : (x : G) ∈ H.1.map K.subtype := by rw [heq]; exact x.2
          obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx_mem
          exact K.subtype_injective hyx ▸ hy))⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨H₁, _⟩ ⟨H₂, _⟩ heq
    exact Subtype.ext (Subgroup.map_subtype_inj.mp (congrArg Subtype.val heq))
  have hle := Nat.card_le_card_of_injective f hf_inj
  rwa [natCard_lt_top_eq_sub_one K] at hle

end NonNormalizerSetAPI

/-! ### 2. Subgroup and Non-Normalizer Counts for Cyclic, $\mathbb{Z}_p^2$, $Q_8$, and ZM-Groups -/

section ConcreteCounts

private lemma orderOf_pow_div_eq' {G : Type*} [Group G] [Finite G] (g : G) {k : ℕ}
    (hk : k ∣ orderOf g) (hk0 : 0 < k) : orderOf (g ^ (orderOf g / k)) = k := by
  have hord : 0 < orderOf g := orderOf_pos g
  rw [orderOf_pow' g (Nat.div_pos (Nat.le_of_dvd hord hk) hk0).ne',
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk), Nat.div_div_self hk hord.ne']

/-- For any finite cyclic group $G$, $|L(G)| = \tau(|G|)$ (the number of divisors of $|G|$). -/
theorem natCard_subgroup_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hzp_top : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hg_ord : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, hzp_top]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  let φ : (Nat.card G).divisors → Subgroup G :=
    fun d ↦ Subgroup.zpowers (g ^ (Nat.card G / d.1))
  have hφ_card : ∀ d : (Nat.card G).divisors, Nat.card (φ d) = d.1 := by
    rintro ⟨d, hd⟩
    have hd_dvd : d ∣ Nat.card G := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    change Nat.card (Subgroup.zpowers (g ^ (Nat.card G / d))) = d
    rw [Nat.card_zpowers, ← hg_ord]
    exact orderOf_pow_div_eq' g (hg_ord ▸ hd_dvd) hd_pos
  have hφ_inj : Function.Injective φ := by
    intro d₁ d₂ heq
    have h1 : Nat.card (φ d₁) = Nat.card (φ d₂) :=
      congrArg (fun H : Subgroup G ↦ Nat.card H) heq
    rw [hφ_card d₁, hφ_card d₂] at h1
    exact Subtype.ext h1
  have hφ_surj : Function.Surjective φ := by
    intro H
    have hH_dvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
    have hmem : Nat.card H ∈ (Nat.card G).divisors :=
      Nat.mem_divisors.mpr ⟨hH_dvd, Nat.card_pos.ne'⟩
    refine ⟨⟨Nat.card H, hmem⟩, ?_⟩
    exact (IsCyclic.subgroup_eq_iff_card_eq).mpr (hφ_card ⟨Nat.card H, hmem⟩)
  have e : (Nat.card G).divisors ≃ Subgroup G := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  exact (Nat.card_congr e.symm).trans
    ((Nat.card_coe_set_eq ((Nat.card G).divisors : Set ℕ)).trans (Set.ncard_coe_finset _))

/-- In any abelian group $G$, $N_G = \{\top\}$ has cardinality $1$. -/
theorem natCard_normalizerSet_of_isMulCommutative (G : Type*) [Group G] [IsMulCommutative G] :
    Nat.card (normalizerSet G) = 1 := by
  have heq : normalizerSet G = {⊤} := by
    ext H
    simp only [mem_normalizerSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L, rfl⟩
      exact Subgroup.normalizer_eq_top_iff.mpr (Subgroup.normal_of_isMulCommutative L)
    · rintro rfl
      exact ⟨⊥, Subgroup.normalizer_eq_top_iff.mpr ⟨fun x hx g ↦ by simp [Subgroup.mem_bot.mp hx]⟩⟩
  rw [heq]
  exact Nat.card_unique

/-- For any finite cyclic group $G$, $|L(G) \setminus N_G| = \tau(|G|) - 1$. -/
theorem natCard_nonNormalizerSet_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (nonNormalizerSet G) = (Nat.card G).divisors.card - 1 := by
  have hadd := natCard_nonNormalizerSet_add_natCard_normalizerSet (G := G)
  rw [natCard_normalizerSet_of_isMulCommutative, natCard_subgroup_of_isCyclic] at hadd
  omega

/-- Exact subgroup count of $\mathbb{Z}_p \times \mathbb{Z}_p$ ($p$ prime):
$|L(\mathbb{Z}_p^2)| = p + 3$. -/
theorem natCard_subgroup_elemAbelian_sq {p : ℕ} (hp : p.Prime) :
    Nat.card (Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p))) = p + 3 := by
  classical
  let A := Multiplicative (ZMod p) × Multiplicative (ZMod p)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard_A : Nat.card A = p ^ 2 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, sq]
  have hpow_zpow : ∀ (a : ZMod p) (n : ℕ),
      (Multiplicative.ofAdd a) ^ (n : ℤ) = Multiplicative.ofAdd ((n : ZMod p) * a) := by
    intro a n
    rw [zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul]
  let g_inf : A := (1, Multiplicative.ofAdd (1 : ZMod p))
  let gline : ZMod p → A := fun c ↦ (Multiplicative.ofAdd (1 : ZMod p), Multiplicative.ofAdd c)
  have hg_inf_ord : orderOf g_inf = p := by
    rw [Prod.orderOf, orderOf_one, Nat.lcm_one_left]
    exact ZMod.addOrderOf_one p
  have hgline_ord : ∀ c : ZMod p, orderOf (gline c) = p := by
    intro c
    rw [Prod.orderOf]
    have h1 : orderOf (Multiplicative.ofAdd (1 : ZMod p)) = p := ZMod.addOrderOf_one p
    have h2 : orderOf (Multiplicative.ofAdd c) ∣ p := by
      simpa [ZMod.card] using (orderOf_dvd_card (x := Multiplicative.ofAdd c))
    rw [h1]
    exact Nat.lcm_eq_left h2
  let S : Finset (Subgroup A) :=
    insert ⊥ (insert ⊤ (insert (Subgroup.zpowers g_inf)
      (Finset.univ.image fun c : ZMod p ↦ Subgroup.zpowers (gline c))))
  have hline_inj : Function.Injective (fun c : ZMod p ↦ Subgroup.zpowers (gline c)) := by
    intro c₁ c₂ heq
    dsimp only at heq
    have hmem : gline c₁ ∈ Subgroup.zpowers (gline c₂) :=
      heq ▸ Subgroup.mem_zpowers (gline c₁)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk1 : (Multiplicative.ofAdd (1 : ZMod p)) ^ k = Multiplicative.ofAdd (1 : ZMod p) :=
      congrArg Prod.fst hk
    have hk2 : (Multiplicative.ofAdd c₂) ^ k = Multiplicative.ofAdd c₁ :=
      congrArg Prod.snd hk
    have hk_add1 : (k : ZMod p) = 1 := by
      have := Multiplicative.ofAdd.injective hk1
      simpa [nsmul_eq_mul] using this
    have hk_add2 : (k : ZMod p) * c₂ = c₁ := by
      have := Multiplicative.ofAdd.injective hk2
      simpa [nsmul_eq_mul] using this
    rw [hk_add1, one_mul] at hk_add2
    exact hk_add2.symm
  have hg_inf_not_mem : Subgroup.zpowers g_inf ∉
      Finset.univ.image (fun c : ZMod p ↦ Subgroup.zpowers (gline c)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro c heq
    have hmem : g_inf ∈ Subgroup.zpowers (gline c) :=
      heq.symm ▸ Subgroup.mem_zpowers g_inf
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk1 : (Multiplicative.ofAdd (1 : ZMod p)) ^ k = 1 := congrArg Prod.fst hk
    have hk2 : (Multiplicative.ofAdd c) ^ k = Multiplicative.ofAdd (1 : ZMod p) :=
      congrArg Prod.snd hk
    have hk_zero : (k : ZMod p) = 0 := by
      have := Multiplicative.ofAdd.injective hk1
      simpa [nsmul_eq_mul] using this
    have hk_one : (k : ZMod p) * c = 1 := by
      have := Multiplicative.ofAdd.injective hk2
      simpa [nsmul_eq_mul] using this
    rw [hk_zero, zero_mul] at hk_one
    have : Fact p.Prime := ⟨hp⟩
    exact absurd hk_one zero_ne_one
  have htop_not_mem : (⊤ : Subgroup A) ∉
      insert (Subgroup.zpowers g_inf)
        (Finset.univ.image fun c : ZMod p ↦ Subgroup.zpowers (gline c)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun heq ↦ ?_, fun c heq ↦ ?_⟩
    · have h1 := congrArg (fun H : Subgroup A ↦ Nat.card H) heq
      rw [Subgroup.card_top, hcard_A, Nat.card_zpowers, hg_inf_ord, sq] at h1
      nlinarith [hp.two_le]
    · have h1 := congrArg (fun H : Subgroup A ↦ Nat.card H) heq
      rw [Subgroup.card_top, hcard_A, Nat.card_zpowers, hgline_ord c, sq] at h1
      nlinarith [hp.two_le]
  have hbot_not_mem : (⊥ : Subgroup A) ∉
      insert (⊤ : Subgroup A) (insert (Subgroup.zpowers g_inf)
        (Finset.univ.image fun c : ZMod p ↦ Subgroup.zpowers (gline c))) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun c heq ↦ ?_⟩
    · have h1 := congrArg (fun H : Subgroup A ↦ Nat.card H) heq
      rw [Subgroup.card_bot, Subgroup.card_top, hcard_A, sq] at h1
      nlinarith [hp.two_le]
    · have h1 := congrArg (fun H : Subgroup A ↦ Nat.card H) heq
      rw [Subgroup.card_bot, Nat.card_zpowers, hg_inf_ord] at h1
      exact absurd h1.symm hp.ne_one
    · have h1 := congrArg (fun H : Subgroup A ↦ Nat.card H) heq
      rw [Subgroup.card_bot, Nat.card_zpowers, hgline_ord c] at h1
      exact absurd h1 hp.ne_one
  have hS_card : S.card = p + 3 := by
    rw [Finset.card_insert_of_notMem hbot_not_mem, Finset.card_insert_of_notMem htop_not_mem,
      Finset.card_insert_of_notMem hg_inf_not_mem, Finset.card_image_of_injective _ hline_inj,
      Finset.card_univ, ZMod.card]
  have hS_univ : S = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro H
    have hdvd : Nat.card H ∣ p ^ 2 := by
      have h0 := Subgroup.card_subgroup_dvd_card H
      rwa [hcard_A] at h0
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have hk0' : k = 0 := by omega
      rw [hk0', pow_zero] at hk
      rw [Subgroup.card_eq_one.mp hk]
      exact Finset.mem_insert_self _ _
    · rw [pow_one] at hk
      have hlt_H : 1 < Nat.card H := by rw [hk]; exact hp.one_lt
      obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
        ((Subgroup.one_lt_card_iff_ne_bot H).mp hlt_H)
      have hx_ne : (x : A) ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
      have hx_ord : orderOf (x : A) = p := by
        have h1 : orderOf (x : A) ∣ Nat.card H := by
          simpa using (orderOf_dvd_natCard (x := x))
        rw [hk] at h1
        rcases (Nat.dvd_prime hp).mp h1 with ho1 | hop
        · exact absurd (orderOf_eq_one_iff.mp ho1) hx_ne
        · exact hop
      have hH_eq_zp : H = Subgroup.zpowers (x : A) :=
        (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.2)
          (by rw [Nat.card_zpowers, hx_ord, hk])).symm
      rw [hH_eq_zp]
      let u : ZMod p := Multiplicative.toAdd (x : A).1
      let v : ZMod p := Multiplicative.toAdd (x : A).2
      by_cases hu : u = 0
      · have hx1_eq : (x : A).1 = 1 :=
          Multiplicative.toAdd.injective (by simpa [u] using hu)
        have hzp : Subgroup.zpowers (x : A) = Subgroup.zpowers g_inf := by
          have : Fact p.Prime := ⟨hp⟩
          apply Subgroup.eq_of_le_of_card_ge
          · rw [Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
            refine ⟨(v.val : ℤ), ?_⟩
            apply Prod.ext
            · change (1 : Multiplicative (ZMod p)) ^ (v.val : ℤ) = (x : A).1
              rw [one_zpow, hx1_eq]
            · change (Multiplicative.ofAdd (1 : ZMod p)) ^ (v.val : ℤ) = (x : A).2
              rw [hpow_zpow, ZMod.natCast_zmod_val, mul_one]
              rfl
          · rw [Nat.card_zpowers, Nat.card_zpowers, hx_ord, hg_inf_ord]
        rw [hzp]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · have : Fact p.Prime := ⟨hp⟩
        let c : ZMod p := u⁻¹ * v
        have hzp : Subgroup.zpowers (x : A) = Subgroup.zpowers (gline c) := by
          apply Subgroup.eq_of_le_of_card_ge
          · rw [Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
            refine ⟨(u.val : ℤ), ?_⟩
            apply Prod.ext
            · change (Multiplicative.ofAdd (1 : ZMod p)) ^ (u.val : ℤ) = (x : A).1
              rw [hpow_zpow, ZMod.natCast_zmod_val, mul_one]
              rfl
            · change (Multiplicative.ofAdd c) ^ (u.val : ℤ) = (x : A).2
              rw [hpow_zpow, ZMod.natCast_zmod_val]
              have huv : u * c = v := mul_inv_cancel_left₀ hu v
              rw [huv]
              rfl
          · rw [Nat.card_zpowers, Nat.card_zpowers, hx_ord, hgline_ord c]
        rw [hzp]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
    · have hk2' : k = 2 := by omega
      have htop_eq : Nat.card H = Nat.card A := by rw [hk, hk2', hcard_A]
      rw [Subgroup.eq_top_of_card_eq H htop_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard_univ : Nat.card (Subgroup A) = S.card := by
    rw [← Set.ncard_coe_finset, hS_univ, Finset.coe_univ, Set.ncard_univ]
  rw [hcard_univ, hS_card]

/-- Every finite group containing a subgroup isomorphic to $\mathbb{Z}_p \times \mathbb{Z}_p$
($p$ prime) has at least $p + 2$ non-normalizer subgroups. -/
theorem prime_add_two_le_natCard_nonNormalizerSet_of_elemAbelian_sq
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (K : Subgroup G) (e : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃* K) :
    p + 2 ≤ Nat.card (nonNormalizerSet G) := by
  have hK_comm : IsMulCommutative K := ⟨⟨fun x y ↦ by
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have hK_norm : ∀ M : Subgroup G, M ≤ K → K ≤ Subgroup.normalizer (M : Set G) := by
    intro M hMK x hx
    rw [Subgroup.mem_normalizer_iff]
    intro m
    have hcomm : ∀ u ∈ K, ∀ v ∈ K, u * v = v * u := fun u hu v hv ↦
      congrArg Subtype.val (@IsMulCommutative.is_comm K _ hK_comm |>.comm ⟨u, hu⟩ ⟨v, hv⟩)
    constructor
    · intro hm
      rw [hcomm x hx m (hMK hm), mul_inv_cancel_right]
      exact hm
    · intro hconj
      have h1 : x⁻¹ * (x * m * x⁻¹) = (x * m * x⁻¹) * x⁻¹ :=
        hcomm x⁻¹ (K.inv_mem hx) (x * m * x⁻¹) (hMK hconj)
      have heq : m = x * m * x⁻¹ := by
        calc m = x⁻¹ * (x * m * x⁻¹) * x := by group
          _ = (x * m * x⁻¹) * x⁻¹ * x := by rw [h1]
          _ = x * m * x⁻¹ := by group
      exact heq ▸ hconj
  have hle := natCard_subgroup_sub_one_le_nonNormalizerSet K hK_norm
  rw [natCard_subgroup_eq_of_mulEquiv e.symm, natCard_subgroup_elemAbelian_sq hp] at hle
  omega

/-- Exact non-normalizer count of $\mathbb{Z}_2 \times \mathbb{Z}_2$ (`4` non-normalizers). -/
theorem natCard_nonNormalizerSet_kleinFour :
    Nat.card (nonNormalizerSet (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 4 := by
  have hadd := natCard_nonNormalizerSet_add_natCard_normalizerSet
    (G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
  rw [natCard_normalizerSet_of_isMulCommutative,
    natCard_subgroup_elemAbelian_sq Nat.prime_two] at hadd
  omega

/-- Every subgroup of `QuaternionGroup 2` ($Q_8$) is normal in `QuaternionGroup 2`. -/
theorem quaternionGroup_two_normal (M : Subgroup (QuaternionGroup 2)) : M.Normal := by
  have hcard : Nat.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.nat_card]
  have hdvd : Nat.card M ∣ 8 := hcard ▸ Subgroup.card_subgroup_dvd_card M
  rcases Nat.lt_trichotomy (Nat.card M) 2 with hM1 | hM2 | hM4
  · have hM_pos : 0 < Nat.card M := Nat.card_pos
    have hM_eq1 : Nat.card M = 1 := by omega
    rw [Subgroup.card_eq_one.mp hM_eq1]
    exact ⟨fun x hx g ↦ by simp [Subgroup.mem_bot.mp hx]⟩
  · rw [QuaternionGroup.natCard_subgroup_eq_two_iff (by decide)] at hM2
    rw [hM2, ← QuaternionGroup.center_eq_zpowers_a (n := 2) (by decide)]
    exact inferInstance
  · have hle : Nat.card M ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_le : k ≤ 2 := by nlinarith
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have hM8 : Nat.card M = 8 := by nlinarith
      have htop : M = ⊤ := Subgroup.eq_top_of_card_eq M (hM8.trans hcard.symm)
      subst htop
      exact ⟨fun _ _ _ ↦ Subgroup.mem_top _⟩
    · have hM4' : Nat.card M = 4 := by omega
      have hidx : M.index = 2 := by
        have hmul := M.card_mul_index
        rw [hM4', hcard] at hmul
        omega
      exact Subgroup.normal_of_index_eq_two hidx

/-- Any finite group containing a subgroup isomorphic to `QuaternionGroup 2` ($Q_8$) has at least
$5$ non-normalizer subgroups. -/
theorem five_le_natCard_nonNormalizerSet_of_quaternionGroup_two
    {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (e : QuaternionGroup 2 ≃* K) :
    5 ≤ Nat.card (nonNormalizerSet G) := by
  have hK_norm : ∀ M : Subgroup G, M ≤ K → K ≤ Subgroup.normalizer (M : Set G) := by
    intro M hMK
    let M0 : Subgroup (QuaternionGroup 2) := (M.subgroupOf K).map e.symm.toMonoidHom
    have hM0_norm : M0.Normal := quaternionGroup_two_normal M0
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro m
    have hmem_iff : ∀ u : G, u ∈ M ↔ ∃ hu : u ∈ K, e.symm ⟨u, hu⟩ ∈ M0 := by
      intro u
      simp only [M0, Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
      constructor
      · intro hu
        exact ⟨hMK hu, ⟨u, hMK hu⟩, hu, rfl⟩
      · rintro ⟨hu, ⟨v, hvK⟩, hvM, hveq⟩
        have huv : (⟨v, hvK⟩ : K) = ⟨u, hu⟩ := e.symm.injective hveq
        have huv' : v = u := congrArg Subtype.val huv
        exact huv' ▸ hvM
    have hconj_mem : ∀ u v : G, u ∈ K → v ∈ M → u * v * u⁻¹ ∈ M := by
      intro u v hu hv
      obtain ⟨hvK, hvM0⟩ := (hmem_iff v).mp hv
      have h1 : e.symm ⟨u * v * u⁻¹, K.mul_mem (K.mul_mem hu hvK) (K.inv_mem hu)⟩ =
          e.symm ⟨u, hu⟩ * e.symm ⟨v, hvK⟩ * (e.symm ⟨u, hu⟩)⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul]
        rfl
      refine (hmem_iff (u * v * u⁻¹)).mpr ⟨K.mul_mem (K.mul_mem hu hvK) (K.inv_mem hu), ?_⟩
      rw [h1]
      exact hM0_norm.conj_mem _ hvM0 _
    constructor
    · exact fun hm ↦ hconj_mem x m hx hm
    · intro hconj
      have h1 := hconj_mem x⁻¹ (x * m * x⁻¹) (K.inv_mem hx) hconj
      have heq : x⁻¹ * (x * m * x⁻¹) * (x⁻¹)⁻¹ = m := by group
      exact heq ▸ h1
  have hle := natCard_subgroup_sub_one_le_nonNormalizerSet K hK_norm
  rw [natCard_subgroup_eq_of_mulEquiv e.symm, QuaternionGroup.card_subgroups_two] at hle
  omega

/-- Any finite group containing a subgroup isomorphic to `QuaternionGroup (2 ^ k)` ($1 \le k$,
i.e. $Q_{2^{k+2}}$ of order $\ge 8$) has at least $5$ non-normalizer subgroups. -/
theorem five_le_natCard_nonNormalizerSet_of_quaternionGroup_two_pow
    {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k)
    (K : Subgroup G) (e : QuaternionGroup (2 ^ k) ≃* K) :
    5 ≤ Nat.card (nonNormalizerSet G) := by
  have h2_dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  let Q0 := QuaternionGroup.dicyclicSubgroup (2 ^ k) 2 0
  let e0 : QuaternionGroup 2 ≃* Q0 :=
    (QuaternionGroup.dicyclicSubgroupMulEquiv (by positivity) h2_dvd 0).symm
  let Q : Subgroup G := (Q0.map e.toMonoidHom).map K.subtype
  have eQ : QuaternionGroup 2 ≃* Q :=
    e0.trans ((Subgroup.equivMapOfInjective Q0 e.toMonoidHom e.injective).trans
      (Subgroup.equivMapOfInjective (Q0.map e.toMonoidHom) K.subtype K.subtype_injective))
  exact five_le_natCard_nonNormalizerSet_of_quaternionGroup_two Q eQ

private lemma isCyclic_of_isZGroup_of_isMulCommutative
    {G : Type*} [Group G] [Finite G] (hZ : IsZGroup G) (hcomm : IsMulCommutative G) :
    IsCyclic G := by
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hZ.coprime_commutator_index
  have h1 : Group.Abelianization G ≃* H := hH.symm.QuotientMulEquiv
  have hcomm_bot : commutator G = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _ y _
    exact ((@IsMulCommutative.is_comm G _ hcomm).comm x y).symm
  have hinj : Function.Injective (Group.Abelianization.of : G →* Group.Abelianization G) := by
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, hcomm_bot]
  have e : G ≃* H := (MulEquiv.ofBijective (Group.Abelianization.of : G →* Group.Abelianization G)
    ⟨hinj, QuotientGroup.mk_surjective⟩).trans h1
  exact isCyclic_of_surjective _ e.symm.surjective

/-- Every finite $p$-group Sylow subgroup of $G$ is cyclic whenever $|L(G) \setminus N_G| \le 3$. -/
theorem isCyclic_sylow_of_natCard_nonNormalizerSet_le_three
    {G : Type*} [Group G] [Finite G] (hle3 : Nat.card (nonNormalizerSet G) ≤ 3)
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) : IsCyclic (P : Subgroup G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hno : ∀ K : Subgroup (P : Subgroup G),
      ¬ Nonempty (K ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
    rintro K ⟨e⟩
    let K' : Subgroup G := K.map (P : Subgroup G).subtype
    have e' : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃* K' :=
      e.symm.trans (Subgroup.equivMapOfInjective K (P : Subgroup G).subtype
        (P : Subgroup G).subtype_injective)
    have hle := prime_add_two_le_natCard_nonNormalizerSet_of_elemAbelian_sq hp K' e'
    have hp2 := hp.two_le
    omega
  by_cases hp2 : p = 2
  · have hP2 : IsPGroup 2 (P : Subgroup G) := hp2 ▸ P.isPGroup
    have hno2 : ∀ K : Subgroup (P : Subgroup G),
        ¬ Nonempty (K ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := hp2 ▸ hno
    rcases IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hP2 hno2 with
      hcyc | ⟨k, hk, ⟨e⟩⟩
    · exact hcyc
    · exfalso
      have h5 := five_le_natCard_nonNormalizerSet_of_quaternionGroup_two_pow hk (P : Subgroup G)
        e.symm
      omega
  · exact IsPGroup.isCyclic_of_odd_of_no_elemAbelian_sq hp2 P.isPGroup hno

/-- Any finite group $G$ with $|L(G) \setminus N_G| \le 3$ is either cyclic or a ZM-group. -/
theorem isCyclic_or_isZMGroup_of_natCard_nonNormalizerSet_le_three
    {G : Type*} [Group G] [Finite G] (hle3 : Nat.card (nonNormalizerSet G) ≤ 3) :
    IsCyclic G ∨ IsZMGroup G := by
  by_cases hcomm : IsMulCommutative G
  · left
    exact isCyclic_of_isZGroup_of_isMulCommutative
      ⟨fun p hp P ↦ isCyclic_sylow_of_natCard_nonNormalizerSet_le_three hle3 hp P⟩ hcomm
  · right
    exact ⟨‹Finite G›, hcomm,
      ⟨fun p hp P ↦ isCyclic_sylow_of_natCard_nonNormalizerSet_le_three hle3 hp P⟩⟩

/-- Every ZM-group `ZMGroup m n r hn hr` ($1 < m$, $1 < n$) has at least
$\tau(m) + \tau(n) - 2$ non-normalizer subgroups. -/
theorem zmGroup_divisors_card_sub_two_le_nonNormalizerSet
    (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (hm_lt : 1 < m) (hn_lt : 1 < n) (hcop_mn : Nat.Coprime m n) :
    m.divisors.card + n.divisors.card - 2 ≤
      Nat.card (nonNormalizerSet (ZMGroup m n r hn hr)) := by
  classical
  let G := ZMGroup m n r hn hr
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : Finite G := Finite.of_equiv (Multiplicative (ZMod m) × Multiplicative (ZMod n))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let _ := Fintype.ofFinite (Subgroup G)
  let G₁ : Subgroup G := SplitMetacyclicGroup.baseSubgroup m n (zmUnit m n r hn hr)
    (zmUnit_pow m n r hn hr)
  let G₂ : Subgroup G := Subgroup.zpowers (ZMGroup.b m n r hn hr)
  have hG₁_norm : G₁.Normal :=
    SplitMetacyclicGroup.normal_baseSubgroup m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr)
  have hG₁_cyc : IsCyclic G₁ :=
    isCyclic_of_surjective _
      (SplitMetacyclicGroup.baseSubgroupMulEquiv m n (zmUnit m n r hn hr)
        (zmUnit_pow m n r hn hr)).symm.surjective
  have hG₁_card : Nat.card G₁ = m := by
    rw [Nat.card_congr
      (SplitMetacyclicGroup.baseSubgroupMulEquiv m n (zmUnit m n r hn hr)
        (zmUnit_pow m n r hn hr)).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hG₂_card : Nat.card G₂ = n := by
    rw [Nat.card_zpowers, ZMGroup.orderOf_b]
  have hG_card : Nat.card G = m * n := ZMGroup.nat_card m n r hn hr
  have hG₁_ne_top : G₁ ≠ ⊤ := by
    intro htop
    have h1 := congrArg (fun H : Subgroup G ↦ Nat.card H) htop
    rw [Subgroup.card_top, hG₁_card, hG_card] at h1
    have hn1 : n = 1 := mul_left_cancel₀ (by omega) (h1.symm.trans (mul_one m).symm)
    omega
  have hS₁ : ∀ H : Subgroup G, H ≤ G₁ → H ∈ nonNormalizerSet G := by
    intro H hH1
    refine not_mem_normalizerSet_of_le_normal_isCyclic hG₁_norm hH1 fun htop ↦
      hG₁_ne_top (top_unique (htop ▸ hH1))
  have hS₂ : ∀ H : Subgroup G, H < G₂ → H ∈ nonNormalizerSet G :=
    fun H hH2 ↦ not_mem_normalizerSet_of_lt_isMulCommutative inferInstance hH2
  let S₁ : Finset (Subgroup G) := Finset.univ.filter fun H : Subgroup G ↦ H ≤ G₁
  let S₂ : Finset (Subgroup G) := Finset.univ.filter fun H : Subgroup G ↦ H < G₂
  have hunion_sub : S₁ ∪ S₂ ⊆
      Finset.univ.filter fun H : Subgroup G ↦ H ∈ nonNormalizerSet G := by
    intro H hH
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ H, ?_⟩
    rcases Finset.mem_union.mp hH with h1 | h2
    · exact hS₁ H (Finset.mem_filter.mp h1).2
    · exact hS₂ H (Finset.mem_filter.mp h2).2
  have hcard_union_le : (S₁ ∪ S₂).card ≤ Nat.card (nonNormalizerSet G) := by
    rw [← Set.ncard_coe_finset, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard
      (fun H hH ↦ (Finset.mem_filter.mp (hunion_sub (Finset.mem_coe.mp hH))).2)
      (Set.toFinite _)
  have hS₁_card : S₁.card = m.divisors.card := by
    let e1 : Subgroup G₁ ≃ S₁ :=
      { toFun := fun H ↦ ⟨H.map G₁.subtype, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Subgroup.map_subtype_le H⟩⟩
        invFun := fun H ↦ H.1.subgroupOf G₁
        left_inv := fun H ↦ Subgroup.comap_map_eq_self_of_injective G₁.subtype_injective H
        right_inv := fun ⟨H, hH⟩ ↦ Subtype.ext
          (Subgroup.map_subgroupOf_eq_of_le (Finset.mem_filter.mp hH).2) }
    rw [← Fintype.card_coe S₁, ← Nat.card_eq_fintype_card, ← Nat.card_congr e1,
      natCard_subgroup_of_isCyclic G₁, hG₁_card]
  have hS₂_card : S₂.card = n.divisors.card - 1 := by
    let e2 : {H : Subgroup G₂ // H < ⊤} ≃ S₂ :=
      { toFun := fun H ↦ ⟨H.1.map G₂.subtype, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_ne (Subgroup.map_subtype_le H.1) fun heq ↦ H.2.ne
            (top_unique fun x _ ↦ by
              have hx_mem : (x : G) ∈ H.1.map G₂.subtype := by rw [heq]; exact x.2
              obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx_mem
              exact G₂.subtype_injective hyx ▸ hy)⟩⟩
        invFun := fun H ↦ ⟨H.1.subgroupOf G₂, lt_of_le_of_ne le_top fun htop ↦
          (Finset.mem_filter.mp H.2).2.ne (Subgroup.eq_of_le_of_card_ge
            (Finset.mem_filter.mp H.2).2.le (by
              have h1 := congrArg (fun K : Subgroup G₂ ↦ Nat.card K) htop
              rw [Subgroup.card_top] at h1
              have h2 : Nat.card ((H.1.subgroupOf G₂).map G₂.subtype) =
                  Nat.card (H.1.subgroupOf G₂) :=
                Subgroup.card_map_of_injective G₂.subtype_injective
              rw [Subgroup.map_subgroupOf_eq_of_le (Finset.mem_filter.mp H.2).2.le, h1] at h2
              exact h2.symm.le))⟩
        left_inv := fun H ↦ Subtype.ext
          (Subgroup.comap_map_eq_self_of_injective G₂.subtype_injective H.1)
        right_inv := fun ⟨H, hH⟩ ↦ Subtype.ext
          (Subgroup.map_subgroupOf_eq_of_le (Finset.mem_filter.mp hH).2.le) }
    rw [← Fintype.card_coe S₂, ← Nat.card_eq_fintype_card, ← Nat.card_congr e2,
      natCard_lt_top_eq_sub_one G₂, natCard_subgroup_of_isCyclic G₂, hG₂_card]
  have hinter : S₁ ∩ S₂ = {⊥} := by
    ext H
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hH1, hH2⟩
      have h1 : Nat.card H ∣ m := by
        have h0 := Subgroup.card_dvd_of_le hH1
        rwa [hG₁_card] at h0
      have h2 : Nat.card H ∣ n := by
        have h0 := Subgroup.card_dvd_of_le hH2.le
        rwa [hG₂_card] at h0
      have hgcd := Nat.dvd_gcd h1 h2
      rw [hcop_mn] at hgcd
      exact Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_one hgcd)
    · rintro rfl
      refine ⟨bot_le, lt_of_le_of_ne bot_le fun hbot ↦ ?_⟩
      have h1 := congrArg (fun K : Subgroup G ↦ Nat.card K) hbot
      rw [Subgroup.card_bot, hG₂_card] at h1
      omega
  have hu := Finset.card_union_add_card_inter S₁ S₂
  rw [hinter, Finset.card_singleton, hS₁_card, hS₂_card] at hu
  change m.divisors.card + n.divisors.card - 2 ≤ Nat.card (nonNormalizerSet G)
  omega

end ConcreteCounts

end Papers.arxiv_2503_22966

end
