module
/- Source paper attribution (adapted work):
Tatsuhiko Yagasaki, "Note on the induced metric on power sets of groups",
arXiv:2504.04184 (2025-04-05), https://arxiv.org/abs/2504.04184.
Original paper copyright (c) 2025 Tatsuhiko Yagasaki, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2504_04184.AsymmetricMetric
public import Papers.arxiv_2504_04184.GroupSubsets
public import Papers.arxiv_2504_04184.PowerSetMetric

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Induced Metrics on Power Sets of Semidirect and Direct Products
This module formalizes Section 4.3 ("Semidirect products", lines 1205–1433) of Tatsuhiko Yagasaki,
*Note on the induced metric on power sets of groups* (`arXiv:2504.04184v1`).
Given an internal semidirect product `G = H ⋊ K` (a subgroup `H : Subgroup G` and a normal
subgroup `K : Subgroup G` with `H.IsComplement' K`), every element `g : G` factors uniquely as
`g = p g * q g` with `p g ∈ H` and `q g ∈ K`. The projection `p : G →* H` is a surjective
group homomorphism with `p.ker = K` and `p h = h` for `h ∈ H`. Via `sdEmbH` and `sdEmbK` (images
under `H.subtype` and `K.subtype`), we study the maps `φ(T) = (p '' T, K.subtype ⁻¹' T)`,
`ψ_L(S, U) = S^L ∪ U`, and `ψ'_L(S, U) = S^L * U`, the induced metrics `μ` and `μ'` relative
to `ν_H^{H, K}`, preservation of subset families, the direct product specialization
`G = H × K`, and bridges to external `SemidirectProduct` and `H₀ × K₀`.
## Main declarations
- `Group.sdProjH`, `Group.sdProjK`, `Group.sdEmbH`, `Group.sdEmbK`: canonical projections and
  subset embeddings for an internal semidirect product `(H K : Subgroup G)` with `[K.Normal]` and
  `H.IsComplement' K`.
- `Group.sdPhi`, `Group.sdPsi`, `Group.sdPsiPrime`, `Group.prodNuH`, `Group.sdMu`,
  `Group.sdMuPrime`: splitting and reconstruction maps and product/pulled-back asymmetric metrics.
- `Group.sd_incl_chain`, `Group.sd_proj_and_inter_identities`, `Group.sd_coset_identities`,
  `Group.sd_isSymmConjSet`, `Group.sd_isGenSet_union_and_mul`, `Group.sd_isFGSet_union_and_mul`,
  `Group.sd_isNFGSet_union`: Fact 4.4.
- `Group.sdProjH_preserves_families`, `Group.sdInterK_preserves_families`: Fact 4.5.
- `Group.sdPsi_range_iff`, `Group.sdPsi_preserves_g_s_f_fg`,
  `Group.sdPsi_univ_preserves_c_ng_fc_nfg`, `Group.sdMu_eq_max`, `Group.sdPsiPrime_range_iff`,
  `Group.sdPsiPrime_preserves_g_f`, `Group.sdPsiPrime_isSymmSet_of_mul_subset`,
  `Group.sdPsiPrime_isFGSet_of_mul_subset`, `Group.sdPsiPrime_univ_preserves_c_ng`,
  `Group.sdMuPrime_bounds`: Proposition 4.2 for `ψ_L` and `ψ'_L`.
- `Group.sdPsiPrime_not_isSymm_counterexample`: explicit finite semidirect product
  counterexample (`(C₃ × C₃) ⋊ C₂`) showing that `ψ'_L` does not preserve symmetry (`s`) or
  finite symmetric generation (`fg`) without an extra commutation or `L * U ⊆ L` assumption.
- `Group.directProd_commutator_eq_bot`, `Group.directProdProjK`,
  `Group.directProd_identities`, `Group.directProd_family_equiv`,
  `Group.directProd_mu_eq_prodNuH`, `Group.directProd_psi_isAsymIsometric_symRho`,
  `Group.directProd_psi_and_psiPrime_preserves_all`: Fact 4.6 and Proposition 4.3 for `G = H × K`.
- `Group.semidirectProduct_isComplement'`, `Group.prod_isComplement'`: bridges to external
  `SemidirectProduct` and `H₀ × K₀`.
## Source correspondence
Corresponds to Section 4.3 (`\label{fact_S^KcupU}`, Fact 4.5, Notation 4.6, `\label{prop_sdprod}`,
`\label{fact_HtimesK}`, and `\label{prop_prod}`, lines 1205–1433) of `Metric_SG.tex`.
-/

@[expose] public section

open scoped Pointwise ENNReal NNReal

namespace Papers.arxiv_2504_04184

namespace Group

/-! ### Injective subgroup embeddings and subset transfer -/

section InjectiveTransfer

variable {H G : Type*} [Group H] [Group G]
private lemma setPowInf_mono' {S T : Set G} (h : S ⊆ T) : setPowInf S ⊆ setPowInf T := fun _ hx ↦
  let ⟨n, hn⟩ := mem_setPowInf.mp hx; mem_setPowInf.mpr ⟨n, Set.pow_subset_pow_left h hn⟩
private lemma image_subtype_pow (f : H →* G) (S : Set H) : ∀ n : ℕ, f '' (S ^ n) = (f '' S) ^ n
  | 0 => by simp [Set.singleton_one]
  | n + 1 => by rw [pow_succ, Set.image_mul f, image_subtype_pow f S n, pow_succ]
private lemma isSymmSet_preimage_of_injective (f : H →* G) (hf : Function.Injective f) {S : Set H}
    (hS : IsSymmSet (f '' S)) : IsSymmSet S := by
  rw [isSymmSet_iff] at hS ⊢; ext x
  have hx : f x⁻¹ ∈ f '' S ↔ f x⁻¹ ∈ (f '' S)⁻¹ := by rw [hS]
  rw [Set.mem_inv, ← map_inv, inv_inv, hf.mem_set_image, hf.mem_set_image] at hx
  simpa only [Set.mem_inv] using hx
lemma image_pow_eq_subgroup_subtype (H : Subgroup G) (S : Set H) (n : ℕ) :
    (H.subtype '' S) ^ n = H.subtype '' (S ^ n) := (image_subtype_pow H.subtype S n).symm
lemma image_mem_subsetsWithOne_iff (H : Subgroup G) (S : Set H) :
    H.subtype '' S ∈ subsetsWithOne G ↔ S ∈ subsetsWithOne H := by
  simp only [mem_subsetsWithOne, Set.mem_image, Subgroup.coe_subtype]
  exact ⟨fun ⟨_, hh, h1⟩ ↦ by rwa [← OneMemClass.coe_eq_one.mp h1], fun h1 ↦ ⟨1, h1, rfl⟩⟩
lemma image_isNonTrivSubset_iff (H : Subgroup G) (S : Set H) :
    IsNonTrivSubset (H.subtype '' S) ↔ IsNonTrivSubset S := by
  simp only [isNonTrivSubset_iff, ne_eq, Set.image_eq_empty]
  refine ⟨fun ⟨hne, h1⟩ ↦ ⟨hne, fun hS ↦ h1 ?_⟩, fun ⟨hne, h1⟩ ↦ ⟨hne, fun hS ↦ h1 ?_⟩⟩
  · rw [hS]; ext x; simp
  · ext x; have hx : (x : G) ∈ H.subtype '' S ↔ (x : G) ∈ ({1} : Set G) := by rw [hS]
    simpa [Subtype.coe_injective.mem_set_image] using hx
lemma image_isGenSet_subgroup_iff (H : Subgroup G) (S : Set H) :
    IsGenSet S ↔ setPowInf (H.subtype '' S) = (H : Set G) := by
  rw [isGenSet_iff, ← image_setPowInf]
  refine ⟨fun hS ↦ by rw [hS]; ext x; simp, fun hS ↦ ?_⟩
  ext x; have hx : (x : G) ∈ (H : Set G) := x.2
  rw [← hS] at hx; simpa [Subtype.coe_injective.mem_set_image] using hx
private lemma conjClosure_union' (A B : Set G) :
    conjClosure A ∪ conjClosure B = conjClosure (A ∪ B) := by
  ext g; simp only [Set.mem_union, mem_conjClosure]
  exact ⟨fun h ↦ h.elim (fun ⟨x, hx, a, ha⟩ ↦ ⟨x, Or.inl hx, a, ha⟩)
      (fun ⟨x, hx, a, ha⟩ ↦ ⟨x, Or.inr hx, a, ha⟩),
    fun ⟨x, hx, a, ha⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, a, ha⟩) (fun h ↦ Or.inr ⟨x, h, a, ha⟩)⟩
private lemma nuH_eq_max_of_le_nat_iff {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    {A B : Set G₁} {S₁ T₁ : Set G₂} {S₂ T₂ : Set G₃}
    (hiff : ∀ n : ℕ, nuH A B ≤ n ↔ max (nuH S₁ T₁) (nuH S₂ T₂) ≤ n) :
    nuH A B = max (nuH S₁ T₁) (nuH S₂ T₂) := by
  rcases nuH_values_nat A B with htop | ⟨m, hm⟩
  · have hm' : max (nuH S₁ T₁) (nuH S₂ T₂) = ⊤ := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mpr hne).ne
      have hle := (hiff n).mpr hn.le; rw [htop] at hle; exact ENNReal.not_top_le_coe hle
    rw [htop, hm']
  · have hle1 : max (nuH S₁ T₁) (nuH S₂ T₂) ≤ m := (hiff m).mp hm.le
    refine le_antisymm (hm ▸ ?_) (by rwa [hm])
    by_cases hm0 : m = 0
    · rw [hm0, Nat.cast_zero]; exact bot_le
    · have hgt : ((m - 1 : ℕ) : ℝ≥0∞) < max (nuH S₁ T₁) (nuH S₂ T₂) := lt_of_not_ge fun h ↦ by
        have := (hiff (m - 1)).mpr h; rw [hm, Nat.cast_le] at this; omega
      rcases nuH_values_nat S₁ T₁ with htop1 | ⟨m₁, hm₁⟩
      · simp [htop1] at hle1
      rcases nuH_values_nat S₂ T₂ with htop2 | ⟨m₂, hm₂⟩
      · simp [htop2] at hle1
      rw [hm₁, hm₂] at hgt hle1 ⊢
      have hm₁le : m₁ ≤ m := by exact_mod_cast ((le_max_left _ _).trans hle1)
      have hm₂le : m₂ ≤ m := by exact_mod_cast ((le_max_right _ _).trans hle1)
      rcases lt_max_iff.mp hgt with h1 | h2
      · have : m - 1 < m₁ := by exact_mod_cast h1
        exact le_max_iff.mpr (Or.inl (by exact_mod_cast (by omega : m ≤ m₁)))
      · have : m - 1 < m₂ := by exact_mod_cast h2
        exact le_max_iff.mpr (Or.inr (by exact_mod_cast (by omega : m ≤ m₂)))
end InjectiveTransfer

/-! ### Internal semidirect product decompositions and projections -/

section SemidirectSetup

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- The unique `(H, K)`-factorization map `g ↦ (h, k)` for `H.IsComplement' K`. -/
noncomputable def sdFactor (hHK : H.IsComplement' K) (g : G) : H × K :=
  (Equiv.ofBijective _ hHK).symm g

/-- The projection `p : G → H` of an internal semidirect product `G = H ⋊ K`. -/
noncomputable def sdProjHFun (hHK : H.IsComplement' K) (g : G) : H := (sdFactor H K hHK g).1

/-- The projection `q : G → K` of an internal semidirect product `G = H ⋊ K`. -/
noncomputable def sdProjK (hHK : H.IsComplement' K) (g : G) : K := (sdFactor H K hHK g).2
lemma sdFactor_def (hHK : H.IsComplement' K) (g : G) :
    sdFactor H K hHK g = (Equiv.ofBijective _ hHK).symm g := rfl
lemma sdProjK_def (hHK : H.IsComplement' K) (g : G) :
    sdProjK H K hHK g = (sdFactor H K hHK g).2 := rfl
lemma sdProjH_mul_sdProjK (hHK : H.IsComplement' K) (g : G) :
    (sdProjHFun H K hHK g : G) * (sdProjK H K hHK g : G) = g :=
  (Equiv.ofBijective _ hHK).apply_symm_apply g
lemma sdFactor_eq_iff (hHK : H.IsComplement' K) (g : G) (h : H) (k : K) :
    sdFactor H K hHK g = (h, k) ↔ (h : G) * (k : G) = g := by
  rw [sdFactor, Equiv.symm_apply_eq]; exact eq_comm
lemma sdProjH_eq_and_sdProjK_eq_of_mul (hHK : H.IsComplement' K) {g : G} {h : H} {k : K}
    (hmk : (h : G) * (k : G) = g) : sdProjHFun H K hHK g = h ∧ sdProjK H K hHK g = k :=
  let hfac := (sdFactor_eq_iff H K hHK g h k).mpr hmk
  ⟨congrArg Prod.fst hfac, congrArg Prod.snd hfac⟩

/-- The projection `p : G →* H` as a group homomorphism when `K` is normal and
`H.IsComplement' K`. -/
noncomputable def sdProjH [K.Normal] (hHK : H.IsComplement' K) : G →* H where
  toFun := sdProjHFun H K hHK
  map_one' := (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK
    (show ((1 : H) : G) * ((1 : K) : G) = 1 by simp)).1
  map_mul' x y := by
    obtain ⟨⟨h₁, k₁⟩, hx⟩ := hHK.2 x
    obtain ⟨⟨h₂, k₂⟩, hy⟩ := hHK.2 y
    have hpx : sdProjHFun H K hHK x = h₁ := (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK hx).1
    have hpy : sdProjHFun H K hHK y = h₂ := (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK hy).1
    have hkconj : (h₂ : G)⁻¹ * (k₁ : G) * (h₂ : G) ∈ K :=
      ‹K.Normal›.conj_mem' (k₁ : G) k₁.2 (h₂ : G)
    let k' : K := ⟨(h₂ : G)⁻¹ * (k₁ : G) * (h₂ : G), hkconj⟩ * k₂
    have hmul : ((h₁ * h₂ : H) : G) * (k' : G) = x * y := by
      have hx' : (h₁ : G) * (k₁ : G) = x := hx
      have hy' : (h₂ : G) * (k₂ : G) = y := hy
      calc ((h₁ * h₂ : H) : G) * (k' : G)
          = (h₁ : G) * (h₂ : G) * ((h₂ : G)⁻¹ * (k₁ : G) * (h₂ : G) * (k₂ : G)) := rfl
        _ = ((h₁ : G) * (k₁ : G)) * ((h₂ : G) * (k₂ : G)) := by group
        _ = x * y := by rw [hx', hy']
    rw [hpx, hpy]
    exact (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK hmul).1
lemma sdProjH_apply [K.Normal] (hHK : H.IsComplement' K) (g : G) :
    sdProjH H K hHK g = (sdFactor H K hHK g).1 := rfl
lemma sdProjH_mul_sdProjK' [K.Normal] (hHK : H.IsComplement' K) (g : G) :
    (sdProjH H K hHK g : G) * (sdProjK H K hHK g : G) = g := sdProjH_mul_sdProjK H K hHK g
@[simp, grind =] lemma sdProjH_subtype [K.Normal] (hHK : H.IsComplement' K) (h : H) :
    sdProjH H K hHK (h : G) = h :=
  (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK (h := h) (k := 1) (by simp)).1
lemma sdProjH_of_mem_K [K.Normal] (hHK : H.IsComplement' K) {k : G} (hk : k ∈ K) :
    sdProjH H K hHK k = 1 :=
  (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK (h := 1) (k := ⟨k, hk⟩) (by simp)).1
lemma sdProjH_surjective [K.Normal] (hHK : H.IsComplement' K) :
    Function.Surjective (sdProjH H K hHK) := fun h ↦ ⟨h, sdProjH_subtype H K hHK h⟩
lemma sdProjH_ker [K.Normal] (hHK : H.IsComplement' K) : (sdProjH H K hHK).ker = K := by
  ext g; rw [MonoidHom.mem_ker]
  refine ⟨fun hg ↦ ?_, sdProjH_of_mem_K H K hHK⟩
  have hmul := sdProjH_mul_sdProjK' H K hHK g
  rw [hg, Subgroup.coe_one, one_mul] at hmul; exact hmul ▸ (sdProjK H K hHK g).2
@[simp, grind =] lemma sdProjK_of_mem_K (hHK : H.IsComplement' K) (k : K) :
    sdProjK H K hHK (k : G) = k :=
  (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK (h := 1) (k := k) (by simp)).2
@[simp, grind =] lemma sdProjK_of_mem_H (hHK : H.IsComplement' K) (h : H) :
    sdProjK H K hHK (h : G) = 1 :=
  (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK (h := h) (k := 1) (by simp)).2

/-- Subset embedding `S ↦ H.subtype '' S` from `Set H` into `Set G`. -/
def sdEmbH (S : Set H) : Set G := H.subtype '' S

/-- Subset embedding `U ↦ K.subtype '' U` from `Set K` into `Set G`. -/
def sdEmbK (U : Set K) : Set G := K.subtype '' U
lemma sdEmbH_def (S : Set H) : sdEmbH H S = H.subtype '' S := rfl
lemma sdEmbK_def (U : Set K) : sdEmbK K U = K.subtype '' U := rfl
@[simp, grind =] lemma mem_sdEmbH {S : Set H} {g : G} : g ∈ sdEmbH H S ↔ ∃ h ∈ S, (h : G) = g :=
  Iff.rfl
@[simp, grind =] lemma mem_sdEmbK {U : Set K} {g : G} : g ∈ sdEmbK K U ↔ ∃ k ∈ U, (k : G) = g :=
  Iff.rfl
lemma sdEmbH_subset_coe (S : Set H) : sdEmbH H S ⊆ (H : Set G) := by rintro _ ⟨h, _, rfl⟩; exact h.2
lemma sdEmbK_subset_coe (U : Set K) : sdEmbK K U ⊆ (K : Set G) := by rintro _ ⟨k, _, rfl⟩; exact k.2
@[simp] lemma sdEmbH_univ : sdEmbH H (Set.univ : Set H) = (H : Set G) := by ext; simp [sdEmbH]
@[simp] lemma sdEmbK_univ : sdEmbK K (Set.univ : Set K) = (K : Set G) := by ext; simp [sdEmbK]
lemma sdEmbH_injective : Function.Injective (sdEmbH H) :=
  Set.image_injective.mpr Subtype.coe_injective
lemma sdEmbK_injective : Function.Injective (sdEmbK K) :=
  Set.image_injective.mpr Subtype.coe_injective
lemma sdEmbH_preimage_inter (T : Set G) : sdEmbH H (H.subtype ⁻¹' T) = T ∩ (H : Set G) := by
  ext g; simp [sdEmbH]
lemma sdEmbK_preimage_inter (T : Set G) : sdEmbK K (K.subtype ⁻¹' T) = T ∩ (K : Set G) := by
  ext g; simp [sdEmbK]
lemma sdProjH_image_sdEmbH [K.Normal] (hHK : H.IsComplement' K) (S : Set H) :
    sdProjH H K hHK '' sdEmbH H S = S := by
  ext h; simp only [Set.mem_image, mem_sdEmbH, exists_exists_and_eq_and, sdProjH_subtype,
    exists_eq_right]
lemma sdProjH_image_sdEmbK [K.Normal] (hHK : H.IsComplement' K) {U : Set K} (hU : U.Nonempty) :
    sdProjH H K hHK '' sdEmbK K U = {1} := by
  ext h; rcases hU with ⟨k₀, hk₀⟩
  simp only [Set.mem_image, mem_sdEmbK, exists_exists_and_eq_and, Set.mem_singleton_iff]
  exact ⟨fun ⟨k, _, hk⟩ ↦ hk ▸ (sdProjH_of_mem_K H K hHK k.2),
    fun h1 ↦ ⟨k₀, hk₀, h1 ▸ sdProjH_of_mem_K H K hHK k₀.2⟩⟩
end SemidirectSetup
/-! ### Fact 4.4 and Fact 4.5: Set identities and family preservation in `H ⋊ K` -/
section Fact4_4And4_5
variable {G : Type*} [Group G] (H K : Subgroup G)
/-- Inclusion chain `S ⊆ S^L ⊆ S^L ∪ U ⊆ S^L * U` in `G` when `1 ∈ S, U, L`. -/
theorem sd_incl_chain {S : Set H} {U L : Set K} (hS : S ∈ subsetsWithOne H)
    (hU : U ∈ subsetsWithOne K) (hL : L ∈ subsetsWithOne K) :
    sdEmbH H S ⊆ conjSet (sdEmbH H S) (sdEmbK K L) ∧
      conjSet (sdEmbH H S) (sdEmbK K L) ⊆ conjSet (sdEmbH H S) (sdEmbK K L) ∪ sdEmbK K U ∧
      conjSet (sdEmbH H S) (sdEmbK K L) ∪ sdEmbK K U ⊆
        conjSet (sdEmbH H S) (sdEmbK K L) * sdEmbK K U := by
  have h1S := (image_mem_subsetsWithOne_iff H S).mpr hS
  have h1U := (image_mem_subsetsWithOne_iff K U).mpr hU
  have h1L := (image_mem_subsetsWithOne_iff K L).mpr hL
  exact ⟨fun x hx ↦ ⟨x, hx, 1, h1L, by simp⟩, Set.subset_union_left,
    union_subset_mul_of_one_mem ⟨1, h1S, 1, h1L, by simp⟩ h1U⟩

/-- Projection and subgroup-intersection identities for `S^L`, `S^L ∪ U`, and `S^L * U`. -/
theorem sd_proj_and_inter_identities [K.Normal] (hHK : H.IsComplement' K) {S : Set H}
    {U L : Set K} (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K)
    (hL : L ∈ subsetsWithOne K) :
    let p := sdProjH H K hHK
    let SG := sdEmbH H S
    let UG := sdEmbK K U
    let LG := sdEmbK K L
    (p '' conjSet SG LG = S ∧ p '' (conjSet SG LG ∪ UG) = S ∧ p '' (conjSet SG LG * UG) = S) ∧
      ((conjSet SG LG ∪ UG) ∩ (K : Set G) = UG ∧ (conjSet SG LG * UG) ∩ (K : Set G) = UG) ∧
      (conjSet SG LG ∩ (H : Set G) = SG ∧ (conjSet SG LG ∪ UG) ∩ (H : Set G) = SG ∧
        (conjSet SG LG * UG) ∩ (H : Set G) = SG) := by
  intro p SG UG LG
  have h1L := (image_mem_subsetsWithOne_iff K L).mpr hL
  have h1U := (image_mem_subsetsWithOne_iff K U).mpr hU
  have h1S := (image_mem_subsetsWithOne_iff H S).mpr hS
  have hpL : p '' LG = {1} := sdProjH_image_sdEmbK H K hHK ⟨1, hL⟩
  have hpU : p '' UG = {1} := sdProjH_image_sdEmbK H K hHK ⟨1, hU⟩
  have hpSG : p '' SG = S := sdProjH_image_sdEmbH H K hHK S
  have hpSL : p '' conjSet SG LG = S := by
    rw [image_conjSet p SG LG, hpSG, hpL]; ext h; simp [mem_conjSet]
  have hpSLU_union : p '' (conjSet SG LG ∪ UG) = S := by
    rw [Set.image_union, hpSL, hpU, Set.union_eq_left]; exact Set.singleton_subset_iff.mpr hS
  have hpSLU_mul : p '' (conjSet SG LG * UG) = S := by
    rw [Set.image_mul p, hpSL, hpU]; ext h; simp
  have hconj_inter_K : conjSet SG LG ∩ (K : Set G) = {1} := by
    ext g; simp only [Set.mem_inter_iff, mem_conjSet, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨?_, fun hg ↦ hg ▸ ⟨⟨1, h1S, 1, h1L, by simp⟩, K.one_mem⟩⟩
    rintro ⟨⟨x, ⟨hxH, _, rfl⟩, l, ⟨hlK, _, rfl⟩, rfl⟩, hmemK⟩
    have hpx := sdProjH_of_mem_K H K hHK hmemK
    have hp_eq : p ((hlK : G)⁻¹ * (hxH : G) * hlK) = hxH := by
      simp [p, map_mul, map_inv, sdProjH_subtype, sdProjH_of_mem_K H K hHK hlK.2]
    have hx1 : hxH = 1 := hp_eq.symm.trans hpx; simp [hx1]
  have hunion_K : (conjSet SG LG ∪ UG) ∩ (K : Set G) = UG := by
    rw [Set.union_inter_distrib_right, hconj_inter_K, Set.inter_eq_left.mpr (sdEmbK_subset_coe K U)]
    exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr h1U)
  have hmul_K : (conjSet SG LG * UG) ∩ (K : Set G) = UG := by
    refine Set.Subset.antisymm ?_ fun u hu ↦
      ⟨⟨1, ⟨1, h1S, 1, h1L, by simp⟩, u, hu, one_mul u⟩, sdEmbK_subset_coe K U hu⟩
    rintro g ⟨⟨y, hy, u, hu, rfl⟩, hyuK⟩
    have hyK : y ∈ K := by simpa using K.mul_mem hyuK (K.inv_mem (sdEmbK_subset_coe K U hu))
    have hy1 : y = 1 := by
      have : y ∈ conjSet SG LG ∩ (K : Set G) := ⟨hy, hyK⟩
      rwa [hconj_inter_K, Set.mem_singleton_iff] at this
    simpa [hy1] using hu
  have hconj_H : conjSet SG LG ∩ (H : Set G) = SG := by
    refine Set.Subset.antisymm ?_ fun s hs ↦
      ⟨⟨s, hs, 1, h1L, by simp⟩, sdEmbH_subset_coe H S hs⟩
    rintro g ⟨⟨x, hx, l, hl, rfl⟩, hgH⟩
    have hx_mem : p (l⁻¹ * x * l) ∈ S := by rw [← hpSL]; exact ⟨_, ⟨x, hx, l, hl, rfl⟩, rfl⟩
    rw [sdProjH_subtype H K hHK ⟨l⁻¹ * x * l, hgH⟩] at hx_mem
    exact ⟨⟨l⁻¹ * x * l, hgH⟩, hx_mem, rfl⟩
  have hmul_H : (conjSet SG LG * UG) ∩ (H : Set G) = SG := by
    refine Set.Subset.antisymm ?_ fun s hs ↦
      ⟨⟨s, ⟨s, hs, 1, h1L, by simp⟩, 1, h1U, mul_one s⟩, sdEmbH_subset_coe H S hs⟩
    rintro g ⟨⟨y, hy, u, hu, rfl⟩, hgH⟩
    have hp_mem : p (y * u) ∈ S := by rw [← hpSLU_mul]; exact ⟨_, ⟨y, hy, u, hu, rfl⟩, rfl⟩
    rw [sdProjH_subtype H K hHK ⟨y * u, hgH⟩] at hp_mem
    exact ⟨⟨y * u, hgH⟩, hp_mem, rfl⟩
  have hunion_H : (conjSet SG LG ∪ UG) ∩ (H : Set G) = SG :=
    Set.Subset.antisymm (fun _ hg ↦ hmul_H ▸ ⟨(sd_incl_chain H K hS hU hL).2.2 hg.1, hg.2⟩)
      fun s hs ↦ ⟨Or.inl ⟨s, hs, 1, h1L, by simp⟩, sdEmbH_subset_coe H S hs⟩
  exact ⟨⟨hpSL, hpSLU_union, hpSLU_mul⟩, ⟨hunion_K, hmul_K⟩, ⟨hconj_H, hunion_H, hmul_H⟩⟩

/-- Commutation and normal-coset inclusions in an internal semidirect product `H ⋊ K`. -/
theorem sd_coset_identities [K.Normal] (hHK : H.IsComplement' K) (S : Set H) (U : Set K) :
    let SG := sdEmbH H S
    let UG := sdEmbK K U
    conjSet SG (K : Set G) * UG = UG * conjSet SG (K : Set G) ∧
      conjSet SG (K : Set G) ⊆ ((SG \ {1}) * (K : Set G)) ∪ {1} ∧
      (∀ (A B : Set H), (sdEmbH H A * (K : Set G)) ∩ (sdEmbH H B * (K : Set G)) =
        sdEmbH H (A ∩ B) * (K : Set G)) ∧
      ((({h : G | h ∈ H ∧ h ≠ 1}) * (K : Set G)) ∩ (K : Set G) = ∅) ∧
      (∀ (A : Set G), conjSet A (K : Set G) ⊆ conjSet A (K : Set G) * (K : Set G) ∧
        conjSet A (K : Set G) * (K : Set G) ⊆ A * (K : Set G)) := by
  intro SG UG
  have hcomm : conjSet SG (K : Set G) * UG = UG * conjSet SG (K : Set G) := by
    refine conjSet_mul_comm_of_mul_union_inv_subset ?_
    rintro z (⟨k, hk, u, hu, rfl⟩ | ⟨k, hk, u, hu, rfl⟩)
    · exact K.mul_mem hk (sdEmbK_subset_coe K U hu)
    · rcases hu with ⟨u₀, _, hinv⟩
      have hsub : u = (u₀ : G)⁻¹ := by calc u = u⁻¹⁻¹ := (inv_inv u).symm
        _ = (u₀ : G)⁻¹ := congrArg Inv.inv hinv.symm
      exact K.mul_mem hk (hsub ▸ K.inv_mem u₀.2)
  have hsub1 : conjSet SG (K : Set G) ⊆ ((SG \ {1}) * (K : Set G)) ∪ {1} := by
    rintro _ ⟨s, hs, k, hk, rfl⟩
    by_cases hs1 : s = 1
    · subst hs1; right; simp
    · exact Or.inl ⟨s, ⟨hs, hs1⟩, s⁻¹ * k⁻¹ * s * k,
        K.mul_mem (by simpa using ‹K.Normal›.conj_mem' k⁻¹ (K.inv_mem hk) s) hk, by group⟩
  have hcoset : ∀ A B : Set H,
      (sdEmbH H A * (K : Set G)) ∩ (sdEmbH H B * (K : Set G)) =
        sdEmbH H (A ∩ B) * (K : Set G) := fun A B ↦ by
    ext g; simp only [Set.mem_inter_iff, Set.mem_mul, mem_sdEmbH, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨_, ⟨a, ha, rfl⟩, k₁, hk₁, h1⟩, ⟨_, ⟨b, hb, rfl⟩, k₂, hk₂, h2⟩⟩
      have heq := (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK
          (h := a) (k := ⟨k₁, hk₁⟩) h1).1.symm.trans
        (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK (h := b) (k := ⟨k₂, hk₂⟩) h2).1
      subst heq; exact ⟨a, ⟨a, ⟨ha, hb⟩, rfl⟩, k₁, hk₁, h1⟩
    · rintro ⟨_, ⟨a, ⟨ha, hb⟩, rfl⟩, k, hk, rfl⟩
      exact ⟨⟨(a : G), ⟨a, ha, rfl⟩, k, hk, rfl⟩, ⟨(a : G), ⟨a, hb, rfl⟩, k, hk, rfl⟩⟩
  have hdisj : (({h : G | h ∈ H ∧ h ≠ 1}) * (K : Set G)) ∩ (K : Set G) = ∅ := by
    ext g; simp only [Set.mem_inter_iff, Set.mem_mul, Set.mem_ofPred_eq, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨h, ⟨hhH, hh1⟩, k, hkK, rfl⟩ hhkK
    exact hh1 ((Subgroup.disjoint_def.mp hHK.disjoint) hhH
      (by simpa using K.mul_mem hhkK (K.inv_mem hkK)))
  have hconjA : ∀ A : Set G, conjSet A (K : Set G) ⊆ conjSet A (K : Set G) * (K : Set G) ∧
      conjSet A (K : Set G) * (K : Set G) ⊆ A * (K : Set G) := fun A ↦
    ⟨fun x hx ↦ ⟨x, hx, 1, K.one_mem, mul_one x⟩, by
      rintro z ⟨_, ⟨a, ha, k₁, hk₁, rfl⟩, k₂, hk₂, rfl⟩
      refine ⟨a, ha, a⁻¹ * k₁⁻¹ * a * k₁ * k₂, ?_, by group⟩
      exact K.mul_mem (K.mul_mem (by simpa using ‹K.Normal›.conj_mem' k₁⁻¹ (K.inv_mem hk₁) a) hk₁)
        hk₂⟩
  exact ⟨hcomm, hsub1, hcoset, hdisj, hconjA⟩
lemma sd_conj_univ_of_conjInv_H (hHK : H.IsComplement' K) {S : Set H} (hS : IsConjInvSet S) :
    conjClosure (sdEmbH H S) = conjSet (sdEmbH H S) (K : Set G) := by
  have hconjH : conjSet (sdEmbH H S) (H : Set G) = sdEmbH H S := by
    ext g; simp only [mem_conjSet, mem_sdEmbH, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, a, ha, rfl⟩
      exact ⟨(⟨a, ha⟩ : H)⁻¹ * h * ⟨a, ha⟩, isConjInvSet_iff_forall_mem.mp hS h hh ⟨a, ha⟩, rfl⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨(h : G), ⟨h, hh, rfl⟩, 1, H.one_mem, by simp⟩
  rw [conjClosure_def, ← hHK.mul_eq, ← conjSet_conjSet, hconjH]
private lemma sdEmbH_conjClosure_eq (A : Set H) :
    sdEmbH H (conjClosure A) = conjSet (sdEmbH H A) (H : Set G) := by
  rw [sdEmbH_def, conjClosure_def, image_conjSet]; simp [sdEmbH]

/-- Preservation of `IsSymmConjSet` in `G` by `S^K`, `S^K ∪ U`, and `S^K * U`. -/
theorem sd_isSymmConjSet (hHK : H.IsComplement' K) {S : Set H} {U : Set K}
    (hS : IsSymmConjSet S) (hU : IsSymmSet (sdEmbK K U) ∧ IsConjInvSet (sdEmbK K U)) :
    IsSymmConjSet (conjSet (sdEmbH H S) (K : Set G)) ∧
      IsSymmConjSet (conjSet (sdEmbH H S) (K : Set G) ∪ sdEmbK K U) ∧
      IsSymmConjSet (conjSet (sdEmbH H S) (K : Set G) * sdEmbK K U) := by
  have hSK_c : IsConjInvSet (conjSet (sdEmbH H S) (K : Set G)) := by
    rw [← sd_conj_univ_of_conjInv_H H K hHK hS.2]; exact isConjInvSet_conjClosure _
  have hSK_s : IsSymmSet (conjSet (sdEmbH H S) (K : Set G)) := by
    rw [isSymmSet_iff, conjSet_inv]; congr 1; exact image_isSymmSet H.subtype hS.1
  have hSK : IsSymmConjSet (conjSet (sdEmbH H S) (K : Set G)) := ⟨hSK_s, hSK_c⟩
  exact ⟨hSK, hSK.union hU, hSK.mul hU⟩

/-- Generation of `G` by `S ∪ U` and `S * U` when `S` generates `H` and `U` generates `K`
(with `1 ∈ S, U` for `S * U`). -/
theorem sd_isGenSet_union_and_mul (hHK : H.IsComplement' K) {S : Set H} {U : Set K}
    (h1S : S ∈ subsetsWithOne H) (h1U : U ∈ subsetsWithOne K)
    (hS : IsGenSet S) (hU : IsGenSet U) :
    IsGenSet (sdEmbH H S ∪ sdEmbK K U) ∧ IsGenSet (sdEmbH H S * sdEmbK K U) := by
  have hgenU : IsGenSet (sdEmbH H S ∪ sdEmbK K U) := by
    rw [isGenSet_iff, Set.eq_univ_iff_forall]; intro g
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp hHK.mul_eq g
    have hh' : h ∈ setPowInf (sdEmbH H S) := by
      rw [sdEmbH_def, (image_isGenSet_subgroup_iff H S).mp hS]; exact hh
    have hk' : k ∈ setPowInf (sdEmbK K U) := by
      rw [sdEmbK_def, (image_isGenSet_subgroup_iff K U).mp hU]; exact hk
    rw [← setPowInf_mul_self]
    exact Set.mul_mem_mul (setPowInf_mono' Set.subset_union_left hh')
      (setPowInf_mono' Set.subset_union_right hk')
  have hsub : sdEmbH H S ∪ sdEmbK K U ⊆ sdEmbH H S * sdEmbK K U :=
    union_subset_mul_of_one_mem ((image_mem_subsetsWithOne_iff H S).mpr h1S)
      ((image_mem_subsetsWithOne_iff K U).mpr h1U)
  have hgenM : IsGenSet (sdEmbH H S * sdEmbK K U) := isGenSet_iff.mpr <|
    Set.eq_univ_of_subset (setPowInf_mono' hsub) (isGenSet_iff.mp hgenU)
  exact ⟨hgenU, hgenM⟩

/-- Preservation of finite symmetric generation (`IsFGSet`) for `S ∪ U` and finite generation for
`S * U`. -/
theorem sd_isFGSet_union_and_mul (hHK : H.IsComplement' K) {S : Set H} {U : Set K}
    (h1S : S ∈ subsetsWithOne H) (h1U : U ∈ subsetsWithOne K)
    (hS : IsFGSet S) (hU : IsFGSet U) :
    IsFGSet (sdEmbH H S ∪ sdEmbK K U) ∧
      (sdEmbH H S * sdEmbK K U).Finite ∧ IsGenSet (sdEmbH H S * sdEmbK K U) := by
  have hgen := sd_isGenSet_union_and_mul H K hHK h1S h1U hS.1 hU.1
  have hsymU : IsSymmSet (sdEmbH H S ∪ sdEmbK K U) :=
    (image_isSymmSet H.subtype hS.2.1).union (image_isSymmSet K.subtype hU.2.1)
  exact ⟨⟨hgen.1, hsymU, (hS.2.2.image _).union (hU.2.2.image _)⟩,
    (hS.2.2.image _).mul (hU.2.2.image _), hgen.2⟩

/-- Preservation of `IsNFGSet` for `S^K ∪ U`. -/
theorem sd_isNFGSet_union (hHK : H.IsComplement' K) {S : Set H} {U : Set K}
    (h1S : S ∈ subsetsWithOne H) (h1U : U ∈ subsetsWithOne K)
    (hS : IsNFGSet S) (hU : IsGenSet U)
    (hUB : ∃ B : Set K, B.Finite ∧ IsSymmSet B ∧ sdEmbK K U = conjClosure (sdEmbK K B)) :
    IsNFGSet (conjSet (sdEmbH H S) (K : Set G) ∪ sdEmbK K U) := by
  rcases hS with ⟨hSgen, hSsym, A, hAfin, hSA⟩
  rcases hUB with ⟨B, hBfin, hBsym, hUBeq⟩
  have hSKeq : conjSet (sdEmbH H S) (K : Set G) = conjClosure (sdEmbH H A) := by
    rw [hSA, sdEmbH_conjClosure_eq, conjSet_conjSet, hHK.mul_eq, conjClosure_def]
  have hT_eq : conjSet (sdEmbH H S) (K : Set G) ∪ sdEmbK K U =
      conjClosure (sdEmbH H A ∪ sdEmbK K B) := by rw [hSKeq, hUBeq, conjClosure_union']
  have hgen : IsGenSet (conjSet (sdEmbH H S) (K : Set G) ∪ sdEmbK K U) := by
    have huniv : (Set.univ : Set K) ∈ subsetsWithOne K := Set.mem_univ 1
    have hsub : sdEmbH H S ∪ sdEmbK K U ⊆ conjSet (sdEmbH H S) (K : Set G) ∪ sdEmbK K U := by
      refine Set.union_subset_union_left _ ?_
      simpa [sdEmbK_univ] using (sd_incl_chain H K h1S h1U huniv).1
    exact isGenSet_iff.mpr <| Set.eq_univ_of_subset (setPowInf_mono' hsub)
      (isGenSet_iff.mp (sd_isGenSet_union_and_mul H K hHK h1S h1U hSgen hU).1)
  have hsym : IsSymmSet (conjSet (sdEmbH H S) (K : Set G) ∪ sdEmbK K U) := by
    have hSKsym : IsSymmSet (conjSet (sdEmbH H S) (K : Set G)) := by
      rw [isSymmSet_iff, conjSet_inv]; congr 1; exact image_isSymmSet H.subtype hSsym
    have hUsym : IsSymmSet (sdEmbK K U) := by
      rw [hUBeq, isSymmSet_iff, conjClosure_def, conjSet_inv]; congr 1
      exact image_isSymmSet K.subtype hBsym
    exact hSKsym.union hUsym
  exact ⟨hgen, hsym, sdEmbH H A ∪ sdEmbK K B, (hAfin.image _).union (hBfin.image _), hT_eq⟩

/-- The projection `p : G →* H` preserves `subsetsWithOne` and all eight subset families
`f, g, s, c, fc, fg, ng, nfg`. -/
theorem sdProjH_preserves_families [K.Normal] (hHK : H.IsComplement' K) {T : Set G}
    (hT : T ∈ subsetsWithOne G) :
    let p := sdProjH H K hHK
    p '' T ∈ subsetsWithOne H ∧ (T.Finite → (p '' T).Finite) ∧
      (IsGenSet T → IsGenSet (p '' T)) ∧ (IsSymmSet T → IsSymmSet (p '' T)) ∧
      (IsConjInvSet T → IsConjInvSet (p '' T)) ∧ (IsFinConjSet T → IsFinConjSet (p '' T)) ∧
      (IsFGSet T → IsFGSet (p '' T)) ∧ (IsNGSet T → IsNGSet (p '' T)) ∧
      (IsNFGSet T → IsNFGSet (p '' T)) := by
  intro p; have hsurj := sdProjH_surjective H K hHK
  exact ⟨image_mem_subsetsWithOne hT, fun h ↦ h.image p, image_isGenSet_of_surjective hsurj,
    image_isSymmSet p, image_isConjInvSet_of_surjective hsurj,
    image_isFinConjSet_of_surjective hsurj, image_isFGSet_of_surjective hsurj,
    image_isNGSet_of_surjective hsurj, image_isNFGSet_of_surjective hsurj⟩

/-- Intersection `T ∩ K` preserves `subsetsWithOne` and finiteness, symmetry, and
conjugation-invariance (both in `G` and inside `K`). -/
theorem sdInterK_preserves_families [K.Normal] {T : Set G} (hT : T ∈ subsetsWithOne G) :
    K.subtype ⁻¹' T ∈ subsetsWithOne K ∧
      (T.Finite → (T ∩ (K : Set G)).Finite ∧ (K.subtype ⁻¹' T).Finite) ∧
      (IsSymmSet T → IsSymmSet (T ∩ (K : Set G)) ∧ IsSymmSet (K.subtype ⁻¹' T)) ∧
      (IsConjInvSet T → IsConjInvSet (T ∩ (K : Set G)) ∧ IsConjInvSet (K.subtype ⁻¹' T)) := by
  have hK_s : IsSymmSet (K : Set G) := by rw [isSymmSet_iff]; ext x; simp
  have hK_c : IsConjInvSet (K : Set G) := fun g ↦ by
    rintro _ ⟨x, hx, a, ha, rfl⟩; rw [Set.mem_singleton_iff] at ha; subst ha
    simpa using ‹K.Normal›.conj_mem' x hx a
  have hsym : IsSymmSet T → IsSymmSet (T ∩ (K : Set G)) ∧ IsSymmSet (K.subtype ⁻¹' T) := fun hs ↦ by
    have hGK := hs.inter hK_s
    refine ⟨hGK, isSymmSet_preimage_of_injective K.subtype Subtype.coe_injective ?_⟩
    rw [← sdEmbK_def, sdEmbK_preimage_inter]; exact hGK
  have hconj : IsConjInvSet T → IsConjInvSet (T ∩ (K : Set G)) ∧
      IsConjInvSet (K.subtype ⁻¹' T) := fun hc ↦ by
    have hGK := hc.inter hK_c
    refine ⟨hGK, ?_⟩; rw [isConjInvSet_iff_forall_mem]
    intro k hk a; exact (isConjInvSet_iff_forall_mem.mp hGK k ⟨hk, k.2⟩ a).1
  exact ⟨hT, fun hf ↦ ⟨hf.inter_of_left _, hf.preimage Subtype.coe_injective.injOn⟩, hsym, hconj⟩
end Fact4_4And4_5

/-! ### Notation 4.6: `φ`, `ψ_L`, `ψ'_L`, product metric, and pulled-back metrics -/

section Notation4_6

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- The splitting map `φ(T) = (p '' T, K.subtype ⁻¹' T)` from `Set G` to `Set H × Set K`. -/
noncomputable def sdPhi [K.Normal] (hHK : H.IsComplement' K) (T : Set G) : Set H × Set K :=
  (sdProjH H K hHK '' T, K.subtype ⁻¹' T)

/-- The union reconstruction map `ψ_L(S, U) = S^L ∪ U` embedded in `G`. -/
def sdPsi (L : Set K) (p : Set H × Set K) : Set G :=
  conjSet (sdEmbH H p.1) (sdEmbK K L) ∪ sdEmbK K p.2

/-- The product reconstruction map `ψ'_L(S, U) = S^L * U` embedded in `G`. -/
def sdPsiPrime (L : Set K) (p : Set H × Set K) : Set G :=
  conjSet (sdEmbH H p.1) (sdEmbK K L) * sdEmbK K p.2
lemma sdPhi_def [K.Normal] (hHK : H.IsComplement' K) (T : Set G) :
    sdPhi H K hHK T = (sdProjH H K hHK '' T, K.subtype ⁻¹' T) := rfl
lemma sdPsi_def (L : Set K) (p : Set H × Set K) :
    sdPsi H K L p = conjSet (sdEmbH H p.1) (sdEmbK K L) ∪ sdEmbK K p.2 := rfl
lemma sdPsiPrime_def (L : Set K) (p : Set H × Set K) :
    sdPsiPrime H K L p = conjSet (sdEmbH H p.1) (sdEmbK K L) * sdEmbK K p.2 := rfl

/-- Left-inverse identities `φ (ψ_L (S, U)) = (S, U)` and `φ (ψ'_L (S, U)) = (S, U)`. -/
theorem sdPhi_sdPsi [K.Normal] (hHK : H.IsComplement' K) {L : Set K} (hL : L ∈ subsetsWithOne K)
    {S : Set H} {U : Set K} (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K) :
    sdPhi H K hHK (sdPsi H K L (S, U)) = (S, U) := by
  have hid := sd_proj_and_inter_identities H K hHK hS hU hL
  refine Prod.ext hid.1.2.1 ?_
  apply sdEmbK_injective K; rw [sdPhi_def, sdEmbK_preimage_inter]; exact hid.2.1.1
theorem sdPhi_sdPsiPrime [K.Normal] (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) {S : Set H} {U : Set K}
    (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K) :
    sdPhi H K hHK (sdPsiPrime H K L (S, U)) = (S, U) := by
  have hid := sd_proj_and_inter_identities H K hHK hS hU hL
  refine Prod.ext hid.1.2.2 ?_
  apply sdEmbK_injective K; rw [sdPhi_def, sdEmbK_preimage_inter]; exact hid.2.1.2
lemma sdPsi_mem_subsetsWithOne_nonTriv {L : Set K} (hL : L ∈ subsetsWithOne K)
    {S : Set H} {U : Set K} (hS : 1 ∈ S ∧ IsNonTrivSubset S) (hU : 1 ∈ U ∧ IsNonTrivSubset U) :
    1 ∈ sdPsi H K L (S, U) ∧ IsNonTrivSubset (sdPsi H K L (S, U)) := by
  have h1U := (image_mem_subsetsWithOne_iff K U).mpr hU.1
  have hsub := (sd_incl_chain H K hS.1 hU.1 hL).1
  refine ⟨Or.inr h1U, ?_⟩
  rw [isNonTrivSubset_iff_not_subset_singleton_one]
  intro hle
  have hSsub : sdEmbH H S ⊆ ({1} : Set G) := (hsub.trans Set.subset_union_left).trans hle
  exact (isNonTrivSubset_iff_not_subset_singleton_one.mp
    ((image_isNonTrivSubset_iff H S).mpr hS.2)) hSsub
lemma sdPsiPrime_mem_subsetsWithOne_nonTriv {L : Set K} (hL : L ∈ subsetsWithOne K)
    {S : Set H} {U : Set K} (hS : 1 ∈ S ∧ IsNonTrivSubset S) (hU : 1 ∈ U ∧ IsNonTrivSubset U) :
    1 ∈ sdPsiPrime H K L (S, U) ∧ IsNonTrivSubset (sdPsiPrime H K L (S, U)) := by
  have hsub := (sd_incl_chain H K hS.1 hU.1 hL).2.2
  have hpsi := sdPsi_mem_subsetsWithOne_nonTriv H K hL hS hU
  refine ⟨hsub hpsi.1, ?_⟩
  rw [isNonTrivSubset_iff_not_subset_singleton_one]
  exact fun hle ↦ (isNonTrivSubset_iff_not_subset_singleton_one.mp hpsi.2) (hsub.trans hle)

/-- Bounded multiplicative Hausdorff distance between `ψ_L(S, U)` and `ψ'_L(S, U)`:
`ν_H(ψ_L(S, U), ψ'_L(S, U)) ≤ 2`, `ν_H(ψ'_L(S, U), ψ_L(S, U)) ≤ 1`, and
`ν̂_H(ψ_L(S, U), ψ'_L(S, U)) ≤ 2`. -/
theorem sd_nuH_psi_psiPrime_le {L : Set K} (hL : L ∈ subsetsWithOne K)
    {S : Set H} {U : Set K} (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K) :
    nuH (sdPsi H K L (S, U)) (sdPsiPrime H K L (S, U)) ≤ 2 ∧
      nuH (sdPsiPrime H K L (S, U)) (sdPsi H K L (S, U)) ≤ 1 ∧
      symNuH (sdPsi H K L (S, U)) (sdPsiPrime H K L (S, U)) ≤ 2 := by
  have h1SL : (1 : G) ∈ conjSet (sdEmbH H S) (sdEmbK K L) :=
    ⟨1, (image_mem_subsetsWithOne_iff H S).mpr hS, 1, (image_mem_subsetsWithOne_iff K L).mpr hL,
      by simp⟩
  have h1U := (image_mem_subsetsWithOne_iff K U).mpr hU
  have h12 := nuH_union_mul_le (T := sdEmbK K U) h1SL
  have h21 := nuH_mul_union_le (S := conjSet (sdEmbH H S) (sdEmbK K L)) (T := sdEmbK K U) h1SL h1U
  exact ⟨h12, h21, max_le h12 (h21.trans (by norm_num))⟩

/-- The product multiplicative asymmetric metric `ν_H^{H, K}((S, U), (S', U')) =
max (ν_H^H S S') (ν_H^K U U')`. -/
noncomputable def prodNuH (H K : Type*) [Group H] [Group K] :
    (Set H × Set K) → (Set H × Set K) → ℝ≥0∞ :=
  Metric.prodMulAsymMetric nuH nuH
lemma prodNuH_def (H K : Type*) [Group H] [Group K] (p q : Set H × Set K) :
    prodNuH H K p q = max (nuH p.1 q.1) (nuH p.2 q.2) := rfl

/-- The pulled-back multiplicative asymmetric metric `μ((S, U), (S', U')) =
ν_H^G(ψ_L(S, U), ψ_L(S', U'))`. -/
noncomputable def sdMu (L : Set K) (p q : Set H × Set K) : ℝ≥0∞ :=
  nuH (sdPsi H K L p) (sdPsi H K L q)

/-- The pulled-back multiplicative asymmetric metric `μ'((S, U), (S', U')) =
ν_H^G(ψ'_L(S, U), ψ'_L(S', U'))`. -/
noncomputable def sdMuPrime (L : Set K) (p q : Set H × Set K) : ℝ≥0∞ :=
  nuH (sdPsiPrime H K L p) (sdPsiPrime H K L q)
lemma sdMu_def (L : Set K) (p q : Set H × Set K) :
    sdMu H K L p q = nuH (sdPsi H K L p) (sdPsi H K L q) := rfl
lemma sdMuPrime_def (L : Set K) (p q : Set H × Set K) :
    sdMuPrime H K L p q = nuH (sdPsiPrime H K L p) (sdPsiPrime H K L q) := rfl

/-- Subtype `S''(H)* × S''(K)*` of pairs of nontrivial subsets containing `1`. -/
abbrev NonTrivPairWithOne (H K : Type*) [Group H] [Group K] :=
  {S : Set H // 1 ∈ S ∧ IsNonTrivSubset S} × {U : Set K // 1 ∈ U ∧ IsNonTrivSubset U}
theorem isNondegenerateMulAsymMetric_prodNuH :
    Metric.IsNondegenerateMulAsymMetric
      (fun p q : NonTrivPairWithOne H K ↦ prodNuH H K (p.1.1, p.2.1) (q.1.1, q.2.1)) :=
  (isNondegenerateMulAsymMetric_nuH_withOne (G := H)).prod
    (isNondegenerateMulAsymMetric_nuH_withOne (G := K))
theorem isNondegenerateMulAsymMetric_sdMu [K.Normal] (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) :
    Metric.IsNondegenerateMulAsymMetric
      (fun p q : NonTrivPairWithOne H K ↦ sdMu H K L (p.1.1, p.2.1) (q.1.1, q.2.1)) where
  one_le _ q := one_le_nuH (sdPsi_mem_subsetsWithOne_nonTriv H K hL q.1.2 q.2.2).2
  self p := nuH_self_of_isNonTrivSubset (sdPsi_mem_subsetsWithOne_nonTriv H K hL p.1.2 p.2.2).2
  triangle _ q _ := nuH_triangle (sdPsi_mem_subsetsWithOne_nonTriv H K hL q.1.2 q.2.2).2
  eq_of_one {p q} h1 h2 := by
    have hpsi : sdPsi H K L (p.1.1, p.2.1) = sdPsi H K L (q.1.1, q.2.1) := congrArg Subtype.val <|
      (isNondegenerateMulAsymMetric_nuH_withOne (G := G)).eq_of_one
        (x := ⟨_, sdPsi_mem_subsetsWithOne_nonTriv H K hL p.1.2 p.2.2⟩)
        (y := ⟨_, sdPsi_mem_subsetsWithOne_nonTriv H K hL q.1.2 q.2.2⟩) h1 h2
    have hphi := congrArg (sdPhi H K hHK) hpsi
    rw [sdPhi_sdPsi H K hHK hL p.1.2.1 p.2.2.1, sdPhi_sdPsi H K hHK hL q.1.2.1 q.2.2.1] at hphi
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hphi)) (Subtype.ext (congrArg Prod.snd hphi))
theorem isNondegenerateMulAsymMetric_sdMuPrime [K.Normal] (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) :
    Metric.IsNondegenerateMulAsymMetric
      (fun p q : NonTrivPairWithOne H K ↦ sdMuPrime H K L (p.1.1, p.2.1) (q.1.1, q.2.1)) where
  one_le _ q := one_le_nuH (sdPsiPrime_mem_subsetsWithOne_nonTriv H K hL q.1.2 q.2.2).2
  self p := nuH_self_of_isNonTrivSubset (sdPsiPrime_mem_subsetsWithOne_nonTriv H K hL p.1.2 p.2.2).2
  triangle _ q _ := nuH_triangle (sdPsiPrime_mem_subsetsWithOne_nonTriv H K hL q.1.2 q.2.2).2
  eq_of_one {p q} h1 h2 := by
    have hpsi : sdPsiPrime H K L (p.1.1, p.2.1) = sdPsiPrime H K L (q.1.1, q.2.1) :=
      congrArg Subtype.val <| (isNondegenerateMulAsymMetric_nuH_withOne (G := G)).eq_of_one
        (x := ⟨_, sdPsiPrime_mem_subsetsWithOne_nonTriv H K hL p.1.2 p.2.2⟩)
        (y := ⟨_, sdPsiPrime_mem_subsetsWithOne_nonTriv H K hL q.1.2 q.2.2⟩) h1 h2
    have hphi := congrArg (sdPhi H K hHK) hpsi
    rw [sdPhi_sdPsiPrime H K hHK hL p.1.2.1 p.2.2.1,
      sdPhi_sdPsiPrime H K hHK hL q.1.2.1 q.2.2.1] at hphi
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hphi)) (Subtype.ext (congrArg Prod.snd hphi))
end Notation4_6

/-! ### Properties of `ψ_L` -/

section Prop4_2PartI

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- Characterization of the image of `ψ_L` on nontrivial subsets containing `1`. -/
theorem sdPsi_range_iff [K.Normal] (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) {X : Set G} (hX : X ∈ subsetsWithOne G) :
    (∃ S : Set H, ∃ U : Set K, (1 ∈ S ∧ IsNonTrivSubset S) ∧ (1 ∈ U ∧ IsNonTrivSubset U) ∧
        sdPsi H K L (S, U) = X) ↔
      X = conjSet (X ∩ (H : Set G)) (sdEmbK K L) ∪ (X ∩ (K : Set G)) ∧
        IsNonTrivSubset (H.subtype ⁻¹' X) ∧ IsNonTrivSubset (K.subtype ⁻¹' X) := by
  constructor
  · rintro ⟨S, U, hS, hU, rfl⟩
    have hid := sd_proj_and_inter_identities H K hHK hS.1 hU.1 hL
    have hHpre : H.subtype ⁻¹' sdPsi H K L (S, U) = S := by
      apply sdEmbH_injective H; rw [sdEmbH_preimage_inter]; exact hid.2.2.2.1
    have hKpre : K.subtype ⁻¹' sdPsi H K L (S, U) = U := by
      apply sdEmbK_injective K; rw [sdEmbK_preimage_inter]; exact hid.2.1.1
    refine ⟨?_, ?_, ?_⟩
    · have hH : sdPsi H K L (S, U) ∩ (H : Set G) = sdEmbH H S := hid.2.2.2.1
      have hK : sdPsi H K L (S, U) ∩ (K : Set G) = sdEmbK K U := hid.2.1.1
      rw [hH, hK]; rfl
    · rw [hHpre]; exact hS.2
    · rw [hKpre]; exact hU.2
  · rintro ⟨hXeq, hHnt, hKnt⟩
    refine ⟨H.subtype ⁻¹' X, K.subtype ⁻¹' X, ⟨hX, hHnt⟩, ⟨hX, hKnt⟩, ?_⟩
    rw [sdPsi_def, sdEmbH_preimage_inter, sdEmbK_preimage_inter, ← hXeq]

/-- The map `ψ_L` preserves generation (`g`), symmetry (`s`), finiteness (`f`, for finite `L`),
and finite symmetric generation (`fg`, for finite `L`). -/
theorem sdPsi_preserves_g_s_f_fg (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) {S : Set H} {U : Set K}
    (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K) :
    (IsGenSet S → IsGenSet U → IsGenSet (sdPsi H K L (S, U))) ∧
      (IsSymmSet S → IsSymmSet U → IsSymmSet (sdPsi H K L (S, U))) ∧
      (L.Finite → S.Finite → U.Finite → (sdPsi H K L (S, U)).Finite) ∧
      (L.Finite → IsFGSet S → IsFGSet U → IsFGSet (sdPsi H K L (S, U))) := by
  have hg : IsGenSet S → IsGenSet U → IsGenSet (sdPsi H K L (S, U)) := fun hSg hUg ↦ by
    have hsub : sdEmbH H S ∪ sdEmbK K U ⊆ sdPsi H K L (S, U) :=
      Set.union_subset_union_left _ (sd_incl_chain H K hS hU hL).1
    exact isGenSet_iff.mpr <| Set.eq_univ_of_subset (setPowInf_mono' hsub)
      (isGenSet_iff.mp (sd_isGenSet_union_and_mul H K hHK hS hU hSg hUg).1)
  have hs : IsSymmSet S → IsSymmSet U → IsSymmSet (sdPsi H K L (S, U)) := fun hSs hUs ↦ by
    have h1 : IsSymmSet (conjSet (sdEmbH H S) (sdEmbK K L)) := by
      rw [isSymmSet_iff, conjSet_inv]; congr 1; exact image_isSymmSet H.subtype hSs
    exact h1.union (image_isSymmSet K.subtype hUs)
  have hf : L.Finite → S.Finite → U.Finite → (sdPsi H K L (S, U)).Finite := fun hLf hSf hUf ↦ by
    have hconj : (conjSet (sdEmbH H S) (sdEmbK K L)).Finite := by
      have hsub : conjSet (sdEmbH H S) (sdEmbK K L) ⊆
          (fun p : H × K ↦ (p.2 : G)⁻¹ * (p.1 : G) * (p.2 : G)) '' (S ×ˢ L) := by
        rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨(s, l), ⟨hs, hl⟩, rfl⟩
      exact ((hSf.prod hLf).image _).subset hsub
    exact hconj.union (hUf.image _)
  exact ⟨hg, hs, hf, fun hLf hSfg hUfg ↦
    ⟨hg hSfg.1 hUfg.1, hs hSfg.2.1 hUfg.2.1, hf hLf hSfg.2.2 hUfg.2.2⟩⟩

/-- When `L = Set.univ` (`S^K ∪ U`), `ψ_K` preserves conjugation-invariance (`c`), `ng`, `fc`,
and `nfg`. -/
theorem sdPsi_univ_preserves_c_ng_fc_nfg [K.Normal] (hHK : H.IsComplement' K) {S : Set H}
    {U : Set K} (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K) :
    (IsConjInvSet S → IsConjInvSet (sdEmbK K U) →
        IsConjInvSet (sdPsi H K Set.univ (S, U))) ∧
      (IsNGSet S → IsNGSet U → IsConjInvSet (sdEmbK K U) →
        IsNGSet (sdPsi H K Set.univ (S, U))) ∧
      (IsFinConjSet S → IsFinConjSet (sdEmbK K U) →
        IsFinConjSet (sdPsi H K Set.univ (S, U))) ∧
      (IsNFGSet S → IsSymmSet U → IsGenSet U → IsFinConjSet (sdEmbK K U) →
        IsNFGSet (sdPsi H K Set.univ (S, U)) ∧
          IsSymmSet (sdEmbK K (K.subtype ⁻¹' sdPsi H K Set.univ (S, U))) ∧
          IsGenSet (K.subtype ⁻¹' sdPsi H K Set.univ (S, U)) ∧
          IsFinConjSet (sdEmbK K (K.subtype ⁻¹' sdPsi H K Set.univ (S, U)))) := by
  have huniv : (Set.univ : Set K) ∈ subsetsWithOne K := Set.mem_univ 1
  have hc : IsConjInvSet S → IsConjInvSet (sdEmbK K U) →
      IsConjInvSet (sdPsi H K Set.univ (S, U)) := fun hSc hUc ↦ by
    rw [sdPsi_def, sdEmbK_univ, ← sd_conj_univ_of_conjInv_H H K hHK hSc]
    exact (isConjInvSet_conjClosure _).union hUc
  have hng : IsNGSet S → IsNGSet U → IsConjInvSet (sdEmbK K U) →
      IsNGSet (sdPsi H K Set.univ (S, U)) := fun hSng hUng hUc ↦
    ⟨(sdPsi_preserves_g_s_f_fg H K hHK huniv hS hU).1 hSng.1 hUng.1,
      (sdPsi_preserves_g_s_f_fg H K hHK huniv hS hU).2.1 hSng.2.1 hUng.2.1,
      hc hSng.2.2 hUc⟩
  have hfc : IsFinConjSet S → IsFinConjSet (sdEmbK K U) →
      IsFinConjSet (sdPsi H K Set.univ (S, U)) := by
    rintro ⟨A, hAfin, hSA⟩ ⟨B, hBfin, hUB⟩
    have hSKeq : conjSet (sdEmbH H S) (sdEmbK K Set.univ) = conjClosure (sdEmbH H A) := by
      rw [sdEmbK_univ, hSA, sdEmbH_conjClosure_eq, conjSet_conjSet, hHK.mul_eq, conjClosure_def]
    refine ⟨sdEmbH H A ∪ B, (hAfin.image _).union hBfin, ?_⟩
    rw [sdPsi_def, hSKeq, hUB, conjClosure_union']
  have hnfg : IsNFGSet S → IsSymmSet U → IsGenSet U → IsFinConjSet (sdEmbK K U) →
      IsNFGSet (sdPsi H K Set.univ (S, U)) ∧
        IsSymmSet (sdEmbK K (K.subtype ⁻¹' sdPsi H K Set.univ (S, U))) ∧
        IsGenSet (K.subtype ⁻¹' sdPsi H K Set.univ (S, U)) ∧
        IsFinConjSet (sdEmbK K (K.subtype ⁻¹' sdPsi H K Set.univ (S, U))) := by
    intro hSnfg hUs hUg ⟨B, hBfin, hUB⟩
    have hPsi_nfg : IsNFGSet (sdPsi H K Set.univ (S, U)) :=
      ⟨(sdPsi_preserves_g_s_f_fg H K hHK huniv hS hU).1 hSnfg.1 hUg,
        (sdPsi_preserves_g_s_f_fg H K hHK huniv hS hU).2.1 hSnfg.2.1 hUs,
        hfc hSnfg.2.2 ⟨B, hBfin, hUB⟩⟩
    have hKpre : K.subtype ⁻¹' sdPsi H K Set.univ (S, U) = U := by
      apply sdEmbK_injective K; rw [sdEmbK_preimage_inter]
      exact (sd_proj_and_inter_identities H K hHK hS hU huniv).2.1.1
    rw [hKpre]
    exact ⟨hPsi_nfg, image_isSymmSet K.subtype hUs, hUg, ⟨B, hBfin, hUB⟩⟩
  exact ⟨hc, hng, hfc, hnfg⟩

/-- Exact formula `μ((S, U), (S', U')) = max (ν_H^H(S, S')) (ν_H^G(ψ_L(S, U), U'))`. -/
theorem sdMu_eq_max [K.Normal] (hHK : H.IsComplement' K) {L : Set K} (hL : L ∈ subsetsWithOne K)
    {S S' : Set H} {U U' : Set K} (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K)
    (hS' : S' ∈ subsetsWithOne H) (hU' : U' ∈ subsetsWithOne K) :
    sdMu H K L (S, U) (S', U') =
      max (nuH S S') (nuH (sdPsi H K L (S, U)) (sdEmbK K U')) := by
  set T := sdPsi H K L (S, U)
  set T' := sdPsi H K L (S', U')
  refine nuH_eq_max_of_le_nat_iff fun n ↦ ?_
  rw [nuH_le_natCast_iff, max_le_iff, nuH_le_natCast_iff, nuH_le_natCast_iff]
  constructor
  · intro hsub
    have hU'sub : sdEmbK K U' ⊆ setPowLe T n := Set.subset_union_right.trans hsub
    have hpT : sdProjH H K hHK '' T = S :=
      (sd_proj_and_inter_identities H K hHK hS hU hL).1.2.1
    have hpT' : sdProjH H K hHK '' T' = S' :=
      (sd_proj_and_inter_identities H K hHK hS' hU' hL).1.2.1
    have hS'sub : S' ⊆ setPowLe S n := by
      rw [← hpT', ← hpT, ← image_setPowLe]; exact Set.image_mono hsub
    exact ⟨hS'sub, hU'sub⟩
  · rintro ⟨hS'sub, hU'sub⟩
    have hS'G : sdEmbH H S' ⊆ setPowLe (sdEmbH H S) n := by
      rw [sdEmbH_def, sdEmbH_def, ← image_setPowLe]; exact Set.image_mono hS'sub
    have hSLsub : conjSet (sdEmbH H S') (sdEmbK K L) ⊆ setPowLe T n :=
      (conjSet_subset_conjSet hS'G Set.Subset.rfl).trans
        ((conjSet_setPowLe_subset (sdEmbH H S) (sdEmbK K L) n).trans
          (setPowLe_mono_left Set.subset_union_left n))
    exact Set.union_subset hSLsub hU'sub
end Prop4_2PartI

/-! ### Properties of `ψ'_L`, Counterexample, and Repaired Symmetry Criteria -/

section Prop4_2PartII

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- Characterization of the image of `ψ'_L` on nontrivial subsets containing `1`. -/
theorem sdPsiPrime_range_iff [K.Normal] (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) {X : Set G} (hX : X ∈ subsetsWithOne G) :
    (∃ S : Set H, ∃ U : Set K, (1 ∈ S ∧ IsNonTrivSubset S) ∧ (1 ∈ U ∧ IsNonTrivSubset U) ∧
        sdPsiPrime H K L (S, U) = X) ↔
      X = conjSet (X ∩ (H : Set G)) (sdEmbK K L) * (X ∩ (K : Set G)) ∧
        IsNonTrivSubset (H.subtype ⁻¹' X) ∧ IsNonTrivSubset (K.subtype ⁻¹' X) := by
  constructor
  · rintro ⟨S, U, hS, hU, rfl⟩
    have hid := sd_proj_and_inter_identities H K hHK hS.1 hU.1 hL
    have hHpre : H.subtype ⁻¹' sdPsiPrime H K L (S, U) = S := by
      apply sdEmbH_injective H; rw [sdEmbH_preimage_inter]; exact hid.2.2.2.2
    have hKpre : K.subtype ⁻¹' sdPsiPrime H K L (S, U) = U := by
      apply sdEmbK_injective K; rw [sdEmbK_preimage_inter]; exact hid.2.1.2
    refine ⟨?_, ?_, ?_⟩
    · have hH : sdPsiPrime H K L (S, U) ∩ (H : Set G) = sdEmbH H S := hid.2.2.2.2
      have hK : sdPsiPrime H K L (S, U) ∩ (K : Set G) = sdEmbK K U := hid.2.1.2
      rw [hH, hK]; rfl
    · rw [hHpre]; exact hS.2
    · rw [hKpre]; exact hU.2
  · rintro ⟨hXeq, hHnt, hKnt⟩
    refine ⟨H.subtype ⁻¹' X, K.subtype ⁻¹' X, ⟨hX, hHnt⟩, ⟨hX, hKnt⟩, ?_⟩
    rw [sdPsiPrime_def, sdEmbH_preimage_inter, sdEmbK_preimage_inter, ← hXeq]

/-- The map `ψ'_L` preserves generation (`g`) and finiteness (`f`, for finite `L`)
unconditionally. -/
theorem sdPsiPrime_preserves_g_f (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) {S : Set H} {U : Set K}
    (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K) :
    (IsGenSet S → IsGenSet U → IsGenSet (sdPsiPrime H K L (S, U))) ∧
      (L.Finite → S.Finite → U.Finite → (sdPsiPrime H K L (S, U)).Finite) := by
  have hsub : sdPsi H K L (S, U) ⊆ sdPsiPrime H K L (S, U) :=
    (sd_incl_chain H K hS hU hL).2.2
  have hg : IsGenSet S → IsGenSet U → IsGenSet (sdPsiPrime H K L (S, U)) := fun hSg hUg ↦
    isGenSet_iff.mpr <| Set.eq_univ_of_subset (setPowInf_mono' hsub)
      (isGenSet_iff.mp ((sdPsi_preserves_g_s_f_fg H K hHK hL hS hU).1 hSg hUg))
  have hf : L.Finite → S.Finite → U.Finite → (sdPsiPrime H K L (S, U)).Finite :=
      fun hLf hSf hUf ↦ by
    have hconj : (conjSet (sdEmbH H S) (sdEmbK K L)).Finite := by
      have hsub' : conjSet (sdEmbH H S) (sdEmbK K L) ⊆
          (fun p : H × K ↦ (p.2 : G)⁻¹ * (p.1 : G) * (p.2 : G)) '' (S ×ˢ L) := by
        rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨(s, l), ⟨hs, hl⟩, rfl⟩
      exact ((hSf.prod hLf).image _).subset hsub'
    exact hconj.mul (hUf.image _)
  exact ⟨hg, hf⟩

/-- The map `ψ'_L` preserves symmetry (`s`) whenever `S_G^{L_G} * U_G = U_G * S_G^{L_G}`. -/
theorem sdPsiPrime_isSymmSet_of_conjSet_mul_comm {L : Set K} {S : Set H} {U : Set K}
    (hS : IsSymmSet S) (hU : IsSymmSet U)
    (hcomm : conjSet (sdEmbH H S) (sdEmbK K L) * sdEmbK K U =
      sdEmbK K U * conjSet (sdEmbH H S) (sdEmbK K L)) :
    IsSymmSet (sdPsiPrime H K L (S, U)) := by
  have h1 : IsSymmSet (conjSet (sdEmbH H S) (sdEmbK K L)) := by
    rw [isSymmSet_iff, conjSet_inv]; congr 1; exact image_isSymmSet H.subtype hS
  have h2 : IsSymmSet (sdEmbK K U) := image_isSymmSet K.subtype hU
  rw [sdPsiPrime_def, isSymmSet_iff, h1.mul_inv h2, hcomm]

/-- The map `ψ'_L` preserves symmetry (`s`) whenever `L * U ⊆ L`. -/
theorem sdPsiPrime_isSymmSet_of_mul_subset {L : Set K} {S : Set H} {U : Set K}
    (hS : IsSymmSet S) (hU : IsSymmSet U) (hLU : L * U ⊆ L) :
    IsSymmSet (sdPsiPrime H K L (S, U)) := by
  refine sdPsiPrime_isSymmSet_of_conjSet_mul_comm H K hS hU ?_
  refine conjSet_mul_comm_of_mul_union_inv_subset ?_
  have hU' : (sdEmbK K U)⁻¹ = sdEmbK K U := image_isSymmSet K.subtype hU
  rw [hU', Set.union_self]
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨l * u, hLU ⟨l, hl, u, hu, rfl⟩, rfl⟩

/-- The map `ψ'_L` preserves finite symmetric generation (`fg`) for finite `L` whenever
`L * U ⊆ L`. -/
theorem sdPsiPrime_isFGSet_of_mul_subset (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) (hLf : L.Finite) {S : Set H} {U : Set K}
    (hS1 : S ∈ subsetsWithOne H) (hU1 : U ∈ subsetsWithOne K)
    (hS : IsFGSet S) (hU : IsFGSet U) (hLU : L * U ⊆ L) :
    IsFGSet (sdPsiPrime H K L (S, U)) :=
  ⟨(sdPsiPrime_preserves_g_f H K hHK hL hS1 hU1).1 hS.1 hU.1,
    sdPsiPrime_isSymmSet_of_mul_subset H K hS.2.1 hU.2.1 hLU,
    (sdPsiPrime_preserves_g_f H K hHK hL hS1 hU1).2 hLf hS.2.2 hU.2.2⟩

/-- When `L = Set.univ` (`S^K * U`), `ψ'_K` preserves conjugation-invariance (`c`) and `ng`. -/
theorem sdPsiPrime_univ_preserves_c_ng (hHK : H.IsComplement' K) {S : Set H}
    {U : Set K} (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K) :
    (IsConjInvSet S → IsConjInvSet (sdEmbK K U) →
        IsConjInvSet (sdPsiPrime H K Set.univ (S, U))) ∧
      (IsNGSet S → IsNGSet U → IsConjInvSet (sdEmbK K U) →
        IsNGSet (sdPsiPrime H K Set.univ (S, U))) := by
  have huniv : (Set.univ : Set K) ∈ subsetsWithOne K := Set.mem_univ 1
  have hc : IsConjInvSet S → IsConjInvSet (sdEmbK K U) →
      IsConjInvSet (sdPsiPrime H K Set.univ (S, U)) := fun hSc hUc ↦ by
    rw [sdPsiPrime_def, sdEmbK_univ, ← sd_conj_univ_of_conjInv_H H K hHK hSc]
    exact (isConjInvSet_conjClosure _).mul hUc
  have hng : IsNGSet S → IsNGSet U → IsConjInvSet (sdEmbK K U) →
      IsNGSet (sdPsiPrime H K Set.univ (S, U)) := fun hSng hUng hUc ↦
    ⟨(sdPsiPrime_preserves_g_f H K hHK huniv hS hU).1 hSng.1 hUng.1,
      sdPsiPrime_isSymmSet_of_mul_subset H K hSng.2.1 hUng.2.1 (fun _ _ ↦ Set.mem_univ _),
      hc hSng.2.2 hUc⟩
  exact ⟨hc, hng⟩

/-- Two-sided factor-2 bounds for `μ'`:
`max (ν_H^H(S, S')) (ν_H^G(T, U')) ≤ ν_H^G(T, T') ≤ 2 * max (ν_H^H(S, S')) (ν_H^G(T, U'))`. -/
theorem sdMuPrime_bounds [K.Normal] (hHK : H.IsComplement' K) {L : Set K}
    (hL : L ∈ subsetsWithOne K) {S S' : Set H} {U U' : Set K}
    (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K)
    (hS' : S' ∈ subsetsWithOne H) (hU' : U' ∈ subsetsWithOne K) :
    let T := sdPsiPrime H K L (S, U)
    max (nuH S S') (nuH T (sdEmbK K U')) ≤ sdMuPrime H K L (S, U) (S', U') ∧
      sdMuPrime H K L (S, U) (S', U') ≤ 2 * max (nuH S S') (nuH T (sdEmbK K U')) := by
  intro T
  set T' := sdPsiPrime H K L (S', U')
  set M := max (nuH S S') (nuH T (sdEmbK K U'))
  have h1 : ∀ n : ℕ, T' ⊆ setPowLe T n → S' ⊆ setPowLe S n ∧ sdEmbK K U' ⊆ setPowLe T n := by
    intro n hsub
    have hU'sub : sdEmbK K U' ⊆ setPowLe T n :=
      (Set.subset_union_right.trans (sd_incl_chain H K hS' hU' hL).2.2).trans hsub
    have hpT : sdProjH H K hHK '' T = S :=
      (sd_proj_and_inter_identities H K hHK hS hU hL).1.2.2
    have hpT' : sdProjH H K hHK '' T' = S' :=
      (sd_proj_and_inter_identities H K hHK hS' hU' hL).1.2.2
    have hS'sub : S' ⊆ setPowLe S n := by
      rw [← hpT', ← hpT, ← image_setPowLe]; exact Set.image_mono hsub
    exact ⟨hS'sub, hU'sub⟩
  have h2 : ∀ n : ℕ, S' ⊆ setPowLe S n → sdEmbK K U' ⊆ setPowLe T n → T' ⊆ setPowLe T (2 * n) := by
    intro n hS'sub hU'sub
    have hS'G : sdEmbH H S' ⊆ setPowLe (sdEmbH H S) n := by
      rw [sdEmbH_def, sdEmbH_def, ← image_setPowLe]; exact Set.image_mono hS'sub
    have hSLsub : conjSet (sdEmbH H S') (sdEmbK K L) ⊆ setPowLe T n :=
      (conjSet_subset_conjSet hS'G Set.Subset.rfl).trans
        ((conjSet_setPowLe_subset (sdEmbH H S) (sdEmbK K L) n).trans
          (setPowLe_mono_left (Set.subset_mul_left _
            ((image_mem_subsetsWithOne_iff K U).mpr hU)) n))
    rw [show 2 * n = n + n by omega, ← setPowLe_mul]
    exact Set.mul_subset_mul hSLsub hU'sub
  have hlower : M ≤ sdMuPrime H K L (S, U) (S', U') := by
    rcases nuH_values_nat T T' with htop | ⟨n, hn⟩
    · rw [sdMuPrime_def, htop]; exact le_top
    · have ⟨hS'sub, hU'sub⟩ := h1 n (nuH_le_natCast_iff.mp hn.le)
      rw [sdMuPrime_def, hn]
      exact max_le (nuH_le_natCast_iff.mpr hS'sub) (nuH_le_natCast_iff.mpr hU'sub)
  have hupper : sdMuPrime H K L (S, U) (S', U') ≤ 2 * M := by
    by_cases htop : M = ⊤
    · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
    · rcases max_lt_iff.mp (lt_top_iff_ne_top.mpr htop) with ⟨hSfin, hUfin⟩
      rcases nuH_values_nat S S' with htopS | ⟨m₁, hm₁⟩
      · exact (htopS ▸ hSfin).false.elim
      rcases nuH_values_nat T (sdEmbK K U') with htopU | ⟨m₂, hm₂⟩
      · exact (htopU ▸ hUfin).false.elim
      have hle : nuH T T' ≤ ((2 * max m₁ m₂ : ℕ) : ℝ≥0∞) := nuH_le_natCast_iff.mpr <|
        h2 (max m₁ m₂)
          ((nuH_le_natCast_iff.mp hm₁.le).trans (setPowLe_mono_right S (le_max_left m₁ m₂)))
          ((nuH_le_natCast_iff.mp hm₂.le).trans (setPowLe_mono_right T (le_max_right m₁ m₂)))
      have hMeq : M = ((max m₁ m₂ : ℕ) : ℝ≥0∞) := by
        simp only [M, hm₁, hm₂]; exact (Monotone.map_max (fun _ _ h ↦ Nat.cast_le.mpr h)).symm
      rw [sdMuPrime_def, hMeq]; exact hle.trans (le_of_eq (by push_cast; rfl))
  exact ⟨hlower, hupper⟩
end Prop4_2PartII

/-! ### Counterexample to Proposition 4.2 [II](2)(i)(b),(d) on `(C₃ × C₃) ⋊ C₂` -/

section Counterexample
private def swapMulAut : MulAut (Multiplicative (ZMod 3 × ZMod 3)) where
  toFun x := Multiplicative.ofAdd ((Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1)
  invFun x := Multiplicative.ofAdd ((Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
private def swapC3Aut : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3 × ZMod 3)) where
  toFun a := if Multiplicative.toAdd a = 0 then 1 else swapMulAut
  map_one' := by ext x <;> rfl
  map_mul' a b := by
    obtain ⟨a', rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨b', rfl⟩ := Multiplicative.ofAdd.surjective b
    ext x <;> fin_cases a' <;> fin_cases b' <;> rfl
private abbrev SwapSD :=
  SemidirectProduct (Multiplicative (ZMod 3 × ZMod 3)) (Multiplicative (ZMod 2)) swapC3Aut
private def swapH : Subgroup SwapSD := (SemidirectProduct.inr).range
private def swapK : Subgroup SwapSD := (SemidirectProduct.inl).range
private lemma swapK_normal : swapK.Normal := by
  have heq : swapK = SemidirectProduct.rightHom.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  rw [heq]; exact inferInstance
private lemma swapHK_complement : swapH.IsComplement' swapK := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  constructor
  · rintro ⟨⟨_, h₁, rfl⟩, ⟨_, k₁, rfl⟩⟩ ⟨⟨_, h₂, rfl⟩, ⟨_, k₂, rfl⟩⟩ heq
    have hr : h₁ = h₂ := by simpa using congrArg SemidirectProduct.right heq
    subst hr; have hl := SemidirectProduct.inl_injective (mul_left_cancel heq); subst hl; rfl
  · intro x
    refine ⟨⟨⟨SemidirectProduct.inr x.right, x.right, rfl⟩,
      ⟨SemidirectProduct.inl ((swapC3Aut x.right⁻¹) x.left), _, rfl⟩⟩, ?_⟩
    change SemidirectProduct.inr x.right * SemidirectProduct.inl ((swapC3Aut x.right⁻¹) x.left) = x
    rw [SemidirectProduct.inl_aut]; ext <;> simp
private def swapS : Set swapH := Set.univ
private def swapU : Set swapK :=
  (fun k : Multiplicative (ZMod 3 × ZMod 3) ↦ (⟨SemidirectProduct.inl k, k, rfl⟩ : swapK)) ''
    {Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0),
      Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (2, 2)}
private lemma swapS_fg : (1 : swapH) ∈ swapS ∧ IsFGSet swapS := by
  have hfin : (Set.univ : Set swapH).Finite := by
    have : (Set.univ : Set swapH) ⊆ (fun a : Multiplicative (ZMod 2) ↦
        (⟨SemidirectProduct.inr a, a, rfl⟩ : swapH)) '' Set.univ := by
      rintro ⟨_, a, ha⟩ _; exact ⟨a, Set.mem_univ a, Subtype.ext ha⟩
    exact (Set.finite_univ.image _).subset this
  exact ⟨Set.mem_univ _, isGenSet_iff.mpr (Set.eq_univ_iff_forall.mpr fun _ ↦
    mem_setPowInf.mpr ⟨1, by simp [swapS]⟩), by rw [isSymmSet_iff]; ext; simp [swapS], hfin⟩
private lemma swapU_fg : (1 : swapK) ∈ swapU ∧ IsFGSet swapU := by
  let e : Multiplicative (ZMod 3 × ZMod 3) →* swapK :=
    SemidirectProduct.inl.codRestrict swapK fun k ↦ ⟨k, rfl⟩
  have he_surj : Function.Surjective e := fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
  let A : Set (Multiplicative (ZMod 3 × ZMod 3)) :=
    {Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0),
      Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (2, 2)}
  have h1A : (1 : Multiplicative (ZMod 3 × ZMod 3)) ∈ A := by
    left; change Multiplicative.ofAdd (0, 0) = Multiplicative.ofAdd (0, 0); rfl
  have hsymA : IsSymmSet A := by
    rw [isSymmSet_iff]; ext x
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    change Multiplicative.ofAdd (-a, -b) ∈ A ↔ Multiplicative.ofAdd (a, b) ∈ A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, A]
    fin_cases a <;> fin_cases b <;> decide
  have hgenA : IsGenSet A := by
    rw [isGenSet_iff, Set.eq_univ_iff_forall]; intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    have h11 : Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3)) ∈ setPowInf A :=
      mem_setPowInf.mpr ⟨1, by simp [A]⟩
    have h20 : Multiplicative.ofAdd ((2 : ZMod 3), (0 : ZMod 3)) ∈ setPowInf A :=
      mem_setPowInf.mpr ⟨1, by simp [A]⟩
    have h01 : Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) ∈ setPowInf A := by
      rw [show Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) =
        Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3)) *
        Multiplicative.ofAdd ((2 : ZMod 3), (0 : ZMod 3)) by rw [← ofAdd_add]; congr 1,
        ← setPowInf_mul_self]
      exact Set.mul_mem_mul h11 h20
    have h02 : Multiplicative.ofAdd ((0 : ZMod 3), (2 : ZMod 3)) ∈ setPowInf A := by
      rw [show Multiplicative.ofAdd ((0 : ZMod 3), (2 : ZMod 3)) =
        Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) *
        Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) by rw [← ofAdd_add]; congr 1,
        ← setPowInf_mul_self]
      exact Set.mul_mem_mul h01 h01
    have h10 : Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)) ∈ setPowInf A :=
      mem_setPowInf.mpr ⟨1, by simp [A]⟩
    have h00 : Multiplicative.ofAdd ((0 : ZMod 3), (0 : ZMod 3)) ∈ setPowInf A :=
      mem_setPowInf.mpr ⟨1, by simp [A]⟩
    rw [show Multiplicative.ofAdd (a, b) = Multiplicative.ofAdd (a, (0 : ZMod 3)) *
      Multiplicative.ofAdd ((0 : ZMod 3), b) by rw [← ofAdd_add]; congr 1; ext <;> simp,
      ← setPowInf_mul_self]
    refine Set.mul_mem_mul ?_ ?_ <;> [fin_cases a <;> assumption; fin_cases b <;> assumption]
  have hfinA : A.Finite := by simp [A]
  change (1 : swapK) ∈ e '' A ∧ IsFGSet (e '' A)
  exact ⟨⟨1, h1A, map_one e⟩, image_isGenSet_of_surjective he_surj hgenA,
    image_isSymmSet e hsymA, hfinA.image e⟩

/-- Explicit counterexample on `(C₃ × C₃) ⋊ C₂` with `L = {1}`, `S ∈ S''_{fg}(H)` and
`U ∈ S''_{fg}(K)`, where `ψ'_L(S, U) = S * U` is neither symmetric nor `fg`. -/
theorem sdPsiPrime_not_isSymm_counterexample :
    ∃ (G : Type) (_ : Group G) (H K : Subgroup G) (_ : K.Normal) (_ : H.IsComplement' K)
      (L : Set K) (S : Set H) (U : Set K),
      L ∈ subsetsWithOne K ∧ L.Finite ∧
      S ∈ subsetsWithOne H ∧ IsFGSet S ∧
      U ∈ subsetsWithOne K ∧ IsFGSet U ∧
      ¬ IsSymmSet (sdPsiPrime H K L (S, U)) ∧ ¬ IsFGSet (sdPsiPrime H K L (S, U)) := by
  have := swapK_normal
  have hnotSym : ¬ IsSymmSet (sdPsiPrime swapH swapK ({1} : Set swapK) (swapS, swapU)) := by
    intro hsym
    let h₁ : swapH := ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), Multiplicative.ofAdd 1, rfl⟩
    let k₁ : swapK := ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)),
      Multiplicative.ofAdd (1, 0), rfl⟩
    let x : SwapSD := (h₁ : SwapSD) * (k₁ : SwapSD)
    have hx_mem : x ∈ sdPsiPrime swapH swapK ({1} : Set swapK) (swapS, swapU) :=
      ⟨(h₁ : SwapSD), ⟨(h₁ : SwapSD), ⟨h₁, trivial, rfl⟩, (1 : SwapSD),
        (image_mem_subsetsWithOne_iff swapK ({1} : Set swapK)).mpr (Set.mem_singleton 1),
        by simp⟩,
        (k₁ : SwapSD), ⟨k₁, ⟨Multiplicative.ofAdd (1, 0), by simp, rfl⟩, rfl⟩, rfl⟩
    have hxinv_mem : x⁻¹ ∈ sdPsiPrime swapH swapK ({1} : Set swapK) (swapS, swapU) := by
      have hxinv : x⁻¹ ∈ (sdPsiPrime swapH swapK ({1} : Set swapK) (swapS, swapU))⁻¹ := by
        simpa using hx_mem
      rwa [hsym] at hxinv
    have hxinv_eq : x⁻¹ = (h₁ : SwapSD) *
        SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod 3), (2 : ZMod 3))) := by
      have hval : x = ⟨Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)),
          Multiplicative.ofAdd (1 : ZMod 2)⟩ := by
        apply SemidirectProduct.ext <;> [
          (simp only [x, SemidirectProduct.mul_left, SemidirectProduct.left_inr, one_mul,
            SemidirectProduct.right_inr, SemidirectProduct.left_inl, h₁, k₁]; decide);
          simp only [x, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
            SemidirectProduct.right_inl, mul_one, h₁, k₁]]
      have hrhs : (h₁ : SwapSD) *
          SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod 3), (2 : ZMod 3))) =
          ⟨Multiplicative.ofAdd ((2 : ZMod 3), (0 : ZMod 3)),
            Multiplicative.ofAdd (1 : ZMod 2)⟩ := by
        apply SemidirectProduct.ext <;> [
          (simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, one_mul,
            SemidirectProduct.right_inr, SemidirectProduct.left_inl, h₁]; decide);
          simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr,
            SemidirectProduct.right_inl, mul_one, h₁]]
      rw [hval, hrhs]
      apply SemidirectProduct.ext <;> [simp only [SemidirectProduct.inv_left];
        simp only [SemidirectProduct.inv_right]] <;> decide
    have hKmem : SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod 3), (2 : ZMod 3))) ∈
        sdEmbK swapK swapU := by
      have hconj_eq : conjSet (sdEmbH swapH swapS) (sdEmbK swapK ({1} : Set swapK)) =
          sdEmbH swapH swapS := by ext z; simp [mem_conjSet, sdEmbK]
      rw [sdPsiPrime_def, hconj_eq] at hxinv_mem
      rcases hxinv_mem with ⟨_, ⟨h₂, -, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, h2⟩
      have hfac := sdProjH_eq_and_sdProjK_eq_of_mul swapH swapK swapHK_complement h2
      have hfac' := sdProjH_eq_and_sdProjK_eq_of_mul swapH swapK swapHK_complement
        (h := h₁) (k := ⟨SemidirectProduct.inl (Multiplicative.ofAdd (0, 2)),
          Multiplicative.ofAdd (0, 2), rfl⟩) hxinv_eq.symm
      exact ⟨k₂, hk₂, congrArg Subtype.val (hfac.2.symm.trans hfac'.2)⟩
    rcases hKmem with ⟨⟨_, u, hu⟩, huU, hu_eq⟩
    simp only [swapU, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff] at huU
    rcases huU with ⟨v, hv, hveq⟩
    have hv' := SemidirectProduct.inl_injective ((congrArg Subtype.val hveq).trans hu_eq)
    subst hv'
    rcases hv with h | h | h | h | h <;>
      exact absurd (congrArg Multiplicative.toAdd h) (by decide)
  exact ⟨SwapSD, inferInstance, swapH, swapK, swapK_normal, swapHK_complement,
    ({1} : Set swapK), swapS, swapU, Set.mem_singleton 1, Set.finite_singleton 1,
    swapS_fg.1, swapS_fg.2, swapU_fg.1, swapU_fg.2, hnotSym, fun hfg ↦ hnotSym hfg.2.1⟩
end Counterexample

/-! ### Direct product specialization `G = H × K` -/

section DirectProduct

variable {G : Type*} [Group G] (H K : Subgroup G) [K.Normal]

/-- When `H` and `K` are both normal with `H.IsComplement' K` (internal direct product),
`⁅H, K⁆ = ⊥` and elements of `H` commute with elements of `K`. -/
theorem directProd_commutator_eq_bot [H.Normal] (hHK : H.IsComplement' K) :
    ⁅H, K⁆ = ⊥ ∧ ∀ h ∈ H, ∀ k ∈ K, Commute h k :=
  ⟨Subgroup.commutator_eq_bot_of_disjoint hHK.disjoint,
    fun h hh k hk ↦ Subgroup.commute_of_normal_of_disjoint H K inferInstance inferInstance
      hHK.disjoint h k hh hk⟩

/-- In an internal direct product, `q : G →* K` is a surjective group homomorphism with
`q|_K = id` and `ker q = H`. -/
noncomputable def directProdProjK [H.Normal] (hHK : H.IsComplement' K) : G →* K where
  toFun := sdProjK H K hHK
  map_one' := sdProjK_of_mem_K H K hHK 1
  map_mul' x y := by
    have hcomm := (directProd_commutator_eq_bot H K hHK).2
    obtain ⟨⟨h₁, k₁⟩, hx⟩ := hHK.2 x
    obtain ⟨⟨h₂, k₂⟩, hy⟩ := hHK.2 y
    have hqx : sdProjK H K hHK x = k₁ := (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK hx).2
    have hqy : sdProjK H K hHK y = k₂ := (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK hy).2
    have hmul : ((h₁ * h₂ : H) : G) * ((k₁ * k₂ : K) : G) = x * y := by
      have hx' : (h₁ : G) * (k₁ : G) = x := hx
      have hy' : (h₂ : G) * (k₂ : G) = y := hy
      have hc := (hcomm (h₂ : G) h₂.2 (k₁ : G) k₁.2).symm.eq
      calc ((h₁ * h₂ : H) : G) * ((k₁ * k₂ : K) : G)
          = (h₁ : G) * ((h₂ : G) * (k₁ : G)) * (k₂ : G) := by simp [mul_assoc]
        _ = (h₁ : G) * ((k₁ : G) * (h₂ : G)) * (k₂ : G) := by rw [hc]
        _ = ((h₁ : G) * (k₁ : G)) * ((h₂ : G) * (k₂ : G)) := by group
        _ = x * y := by rw [hx', hy']
    rw [hqx, hqy]; exact (sdProjH_eq_and_sdProjK_eq_of_mul H K hHK hmul).2
lemma directProdProjK_subtype [H.Normal] (hHK : H.IsComplement' K) (k : K) :
    directProdProjK H K hHK (k : G) = k := sdProjK_of_mem_K H K hHK k
lemma directProdProjK_of_mem_H [H.Normal] (hHK : H.IsComplement' K) {h : G} (hh : h ∈ H) :
    directProdProjK H K hHK h = 1 := sdProjK_of_mem_H H K hHK ⟨h, hh⟩
lemma directProdProjK_surjective [H.Normal] (hHK : H.IsComplement' K) :
    Function.Surjective (directProdProjK H K hHK) :=
  fun k ↦ ⟨k, directProdProjK_subtype H K hHK k⟩
lemma directProdProjK_ker [H.Normal] (hHK : H.IsComplement' K) :
    (directProdProjK H K hHK).ker = H := by
  ext g; rw [MonoidHom.mem_ker]
  refine ⟨fun hg ↦ ?_, directProdProjK_of_mem_H H K hHK⟩
  have hmul := sdProjH_mul_sdProjK' H K hHK g
  change (sdProjH H K hHK g : G) * (directProdProjK H K hHK g : G) = g at hmul
  rw [hg, Subgroup.coe_one, mul_one] at hmul; exact hmul ▸ (sdProjH H K hHK g).2
private lemma conj_eq_of_commute {a b : G} (h : Commute a b) : b⁻¹ * a * b = a := by
  calc b⁻¹ * a * b = b⁻¹ * (a * b) := by group
    _ = b⁻¹ * (b * a) := by rw [h.eq]
    _ = a := by group
lemma directProd_conjSet_H_K [H.Normal] (hHK : H.IsComplement' K) (S : Set H) (L : Set K)
    (hL : L.Nonempty) : conjSet (sdEmbH H S) (sdEmbK K L) = sdEmbH H S := by
  have hcomm := (directProd_commutator_eq_bot H K hHK).2
  ext g; simp only [mem_conjSet, mem_sdEmbH, mem_sdEmbK]; rcases hL with ⟨l₀, hl₀⟩
  refine ⟨?_, fun ⟨h, hh, heq⟩ ↦ ⟨h, ⟨h, hh, rfl⟩, l₀, ⟨l₀, hl₀, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨l, _, rfl⟩, rfl⟩
    exact ⟨h, hh, (conj_eq_of_commute (hcomm (h : G) h.2 (l : G) l.2)).symm⟩
  · rw [conj_eq_of_commute (hcomm (h : G) h.2 (l₀ : G) l₀.2), heq]
private lemma directProd_conjSet_comm_triv {A B : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (X : Set A) :
    conjSet (sdEmbH A X) (B : Set G) = sdEmbH A X := by
  ext g; simp only [mem_conjSet, mem_sdEmbH, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, (conj_eq_of_commute (hcomm (a : G) a.2 b hb)).symm⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨(a : G), ⟨a, ha, rfl⟩, 1, B.one_mem, by simp⟩
private lemma directProd_conj_mul_split [H.Normal] (hHK : H.IsComplement' K)
    (A : Set H) (B : Set K) :
    conjClosure (sdEmbH H A * sdEmbK K B) =
      conjSet (sdEmbH H A) (H : Set G) * conjSet (sdEmbK K B) (K : Set G) := by
  have hcomm := (directProd_commutator_eq_bot H K hHK).2
  have hstep : ∀ {x y h k : G}, x ∈ H → y ∈ K → h ∈ H → k ∈ K →
      (h * k)⁻¹ * (x * y) * (h * k) = (h⁻¹ * x * h) * (k⁻¹ * y * k) := by
    intro x y h k hxH hyK hh hk
    have hx_conj : h⁻¹ * x * h ∈ H := ‹H.Normal›.conj_mem' x hxH h
    have hk_comm := (hcomm (h⁻¹ * x * h) hx_conj k⁻¹ (K.inv_mem hk)).eq
    have hy_inv : h⁻¹ * y * h = y := conj_eq_of_commute (hcomm h hh y hyK).symm
    calc (h * k)⁻¹ * (x * y) * (h * k)
        = k⁻¹ * (h⁻¹ * x * h) * (h⁻¹ * y * h) * k := by group
      _ = k⁻¹ * (h⁻¹ * x * h) * y * k := by rw [hy_inv]
      _ = (h⁻¹ * x * h) * (k⁻¹ * y * k) := by rw [← hk_comm]; group
  ext g; simp only [mem_conjClosure, Set.mem_mul, mem_conjSet, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, a, rfl⟩
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp hHK.mul_eq a
    rw [hstep (sdEmbH_subset_coe H A hx) (sdEmbK_subset_coe K B hy) hh hk]
    exact ⟨h⁻¹ * x * h, ⟨x, hx, h, hh, rfl⟩, k⁻¹ * y * k, ⟨y, hy, k, hk, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, h, hh, rfl⟩, _, ⟨y, hy, k, hk, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, h * k,
      hstep (sdEmbH_subset_coe H A hx) (sdEmbK_subset_coe K B hy) hh hk⟩

/-- Direct product projection, conjugation, commutation, and power identities. -/
theorem directProd_identities [H.Normal] (hHK : H.IsComplement' K) {S : Set H} {U : Set K}
    (h1S : S ∈ subsetsWithOne H) (h1U : U ∈ subsetsWithOne K) :
    let q := directProdProjK H K hHK
    let SG := sdEmbH H S
    let UG := sdEmbK K U
    (q '' (SG ∪ UG) = U ∧ q '' (SG * UG) = U) ∧
      (∀ L : Set K, L.Nonempty → conjSet SG (sdEmbK K L) = SG) ∧
      (SG * UG = UG * SG) ∧
      (∀ n : ℕ, (SG * UG) ^ n = SG ^ n * UG ^ n ∧ SG ^ n ∪ UG ^ n ⊆ (SG ∪ UG) ^ n) ∧
      (conjSet SG (K : Set G) = SG ∧ conjClosure SG = conjSet SG (H : Set G)) ∧
      (conjSet UG (H : Set G) = UG ∧ conjClosure UG = conjSet UG (K : Set G)) ∧
      (conjClosure (SG * UG) = conjSet SG (H : Set G) * conjSet UG (K : Set G)) := by
  intro q SG UG
  have hcomm := (directProd_commutator_eq_bot H K hHK).2
  have hqU : q '' UG = U := by
    ext k; simp only [Set.mem_image, mem_sdEmbK, exists_exists_and_eq_and, UG]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (directProdProjK_subtype H K hHK u).symm ▸ hu,
      fun hk ↦ ⟨k, hk, directProdProjK_subtype H K hHK k⟩⟩
  have hqS : q '' SG = {1} := by
    ext k
    simp only [Set.mem_image, mem_sdEmbH, exists_exists_and_eq_and, Set.mem_singleton_iff, SG]
    exact ⟨fun ⟨h, _, heq⟩ ↦ heq ▸ directProdProjK_of_mem_H H K hHK h.2,
      fun hk ↦ ⟨1, h1S, hk ▸ directProdProjK_of_mem_H H K hHK H.one_mem⟩⟩
  have hqUnion : q '' (SG ∪ UG) = U := by
    rw [Set.image_union, hqS, hqU, Set.union_eq_right]; exact Set.singleton_subset_iff.mpr h1U
  have hqMul : q '' (SG * UG) = U := by rw [Set.image_mul q, hqS, hqU]; ext; simp
  have hSU : SG * UG = UG * SG := by
    ext g; simp only [Set.mem_mul, mem_sdEmbH, mem_sdEmbK, SG, UG]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨(u : G), ⟨u, hu, rfl⟩, (h : G), ⟨h, hh, rfl⟩,
        (hcomm (h : G) h.2 (u : G) u.2).symm.eq⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨(h : G), ⟨h, hh, rfl⟩, (u : G), ⟨u, hu, rfl⟩, (hcomm (h : G) h.2 (u : G) u.2).eq⟩
  have hpow : ∀ n : ℕ, (SG * UG) ^ n = SG ^ n * UG ^ n ∧ SG ^ n ∪ UG ^ n ⊆ (SG ∪ UG) ^ n :=
    fun n ↦ ⟨mul_pow_of_commute hSU n,
      Set.union_subset (Set.pow_subset_pow_left Set.subset_union_left)
        (Set.pow_subset_pow_left Set.subset_union_right)⟩
  have hSK : conjSet SG (K : Set G) = SG := by
    simpa [sdEmbK_univ] using directProd_conjSet_H_K H K hHK S Set.univ ⟨1, Set.mem_univ 1⟩
  have hSG : conjClosure SG = conjSet SG (H : Set G) := by
    rw [conjClosure_def, ← hHK.symm.mul_eq, ← conjSet_conjSet, hSK]
  have hUH : conjSet UG (H : Set G) = UG :=
    directProd_conjSet_comm_triv (fun k hk h hh ↦ (hcomm h hh k hk).symm) U
  have hUG : conjClosure UG = conjSet UG (K : Set G) := by
    rw [conjClosure_def, ← hHK.mul_eq, ← conjSet_conjSet, hUH]
  exact ⟨⟨hqUnion, hqMul⟩, fun L hL ↦ directProd_conjSet_H_K H K hHK S L hL, hSU, hpow,
    ⟨hSK, hSG⟩, ⟨hUH, hUG⟩, directProd_conj_mul_split H K hHK S U⟩

/-- In an internal direct product `G = H × K`, conjugation-invariance, `fc`, and `nfg` inside `H`
or `K` coincide with the corresponding properties in `G`. -/
theorem directProd_family_equiv [H.Normal] (hHK : H.IsComplement' K) (S : Set H) (U : Set K) :
    (IsConjInvSet S ↔ IsConjInvSet (sdEmbH H S)) ∧
      (IsConjInvSet U ↔ IsConjInvSet (sdEmbK K U)) ∧
      (IsFinConjSet U ↔ IsFinConjSet (sdEmbK K U)) ∧
      ((IsSymmSet U ∧ IsGenSet U ∧ IsFinConjSet (sdEmbK K U)) ↔ IsNFGSet U) := by
  have hconj_emb : ∀ {A B : Subgroup G} [A.Normal] [B.Normal],
      A.IsComplement' B → ∀ X : Set A, IsConjInvSet X ↔ IsConjInvSet (sdEmbH A X) := by
    intro A B _ _ hAB X
    rw [isConjInvSet_iff_conjClosure_eq, isConjInvSet_iff_conjClosure_eq]
    have hcomm := (directProd_commutator_eq_bot A B hAB).2
    have hG : conjClosure (sdEmbH A X) = conjSet (sdEmbH A X) (A : Set G) := by
      rw [conjClosure_def, ← hAB.symm.mul_eq, ← conjSet_conjSet,
        directProd_conjSet_comm_triv hcomm X]
    rw [hG, ← sdEmbH_conjClosure_eq A X]
    exact ⟨fun h ↦ congrArg (sdEmbH A) h, fun h ↦ sdEmbH_injective A h⟩
  have hfcU : IsFinConjSet U ↔ IsFinConjSet (sdEmbK K U) := by
    have hcomm := (directProd_commutator_eq_bot H K hHK).2
    constructor
    · rintro ⟨B, hBfin, hUB⟩
      refine ⟨sdEmbK K B, hBfin.image _, ?_⟩
      have hBH : conjSet (sdEmbK K B) (H : Set G) = sdEmbK K B :=
        directProd_conjSet_comm_triv (A := K) (B := H) (fun k hk h hh ↦ (hcomm h hh k hk).symm) B
      have hG : conjClosure (sdEmbK K B) = conjSet (sdEmbK K B) (K : Set G) := by
        rw [conjClosure_def, ← hHK.mul_eq, ← conjSet_conjSet, hBH]
      rw [hG, hUB]
      exact sdEmbH_conjClosure_eq K B
    · rintro ⟨C, hCfin, hUC⟩
      refine ⟨directProdProjK H K hHK '' C, hCfin.image _, ?_⟩
      have h1 := image_conjClosure_of_surjective (directProdProjK_surjective H K hHK) C
      rw [← hUC] at h1
      have hqU : directProdProjK H K hHK '' sdEmbK K U = U := by
        ext k; simp only [Set.mem_image, mem_sdEmbK, exists_exists_and_eq_and]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (directProdProjK_subtype H K hHK u).symm ▸ hu,
          fun hk ↦ ⟨k, hk, directProdProjK_subtype H K hHK k⟩⟩
      rw [hqU] at h1
      exact h1
  exact ⟨hconj_emb hHK S, hconj_emb hHK.symm U, hfcU,
    ⟨fun ⟨hs, hg, hfc⟩ ↦ ⟨hg, hs, hfcU.mpr hfc⟩, fun ⟨hg, hs, hfc⟩ ↦ ⟨hs, hg, hfcU.mp hfc⟩⟩⟩

/-- In an internal direct product `G = H × K`, `μ = μ' = ν_H^{H, K}`. -/
theorem directProd_mu_eq_prodNuH [H.Normal] (hHK : H.IsComplement' K) (L : Set K)
    (hL : L ∈ subsetsWithOne K) {S S' : Set H} {U U' : Set K}
    (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K)
    (hS' : S' ∈ subsetsWithOne H) (hU' : U' ∈ subsetsWithOne K) :
    sdMu H K L (S, U) (S', U') = prodNuH H K (S, U) (S', U') ∧
      sdMuPrime H K L (S, U) (S', U') = prodNuH H K (S, U) (S', U') := by
  have h1L : L.Nonempty := ⟨1, hL⟩
  have hpsi_eq : sdPsi H K L (S, U) = sdEmbH H S ∪ sdEmbK K U := by
    rw [sdPsi_def, directProd_conjSet_H_K H K hHK S L h1L]
  have hpsi'_eq : sdPsi H K L (S', U') = sdEmbH H S' ∪ sdEmbK K U' := by
    rw [sdPsi_def, directProd_conjSet_H_K H K hHK S' L h1L]
  have hpsiP_eq : sdPsiPrime H K L (S, U) = sdEmbH H S * sdEmbK K U := by
    rw [sdPsiPrime_def, directProd_conjSet_H_K H K hHK S L h1L]
  have hpsiP'_eq : sdPsiPrime H K L (S', U') = sdEmbH H S' * sdEmbK K U' := by
    rw [sdPsiPrime_def, directProd_conjSet_H_K H K hHK S' L h1L]
  have hcore : ∀ (op : Set G → Set G → Set G)
      (h1op : (1 : G) ∈ op (sdEmbH H S) (sdEmbK K U))
      (hp1 : sdProjH H K hHK '' op (sdEmbH H S) (sdEmbK K U) = S)
      (hp2 : sdProjH H K hHK '' op (sdEmbH H S') (sdEmbK K U') = S')
      (hq1 : directProdProjK H K hHK '' op (sdEmbH H S) (sdEmbK K U) = U)
      (hq2 : directProdProjK H K hHK '' op (sdEmbH H S') (sdEmbK K U') = U')
      (hpow_sub : ∀ n : ℕ, op (sdEmbH H S ^ n) (sdEmbK K U ^ n) ⊆
        (op (sdEmbH H S) (sdEmbK K U)) ^ n)
      (hmono : ∀ A₁ A₂ B₁ B₂ : Set G, A₁ ⊆ A₂ → B₁ ⊆ B₂ → op A₁ B₁ ⊆ op A₂ B₂),
      nuH (op (sdEmbH H S) (sdEmbK K U)) (op (sdEmbH H S') (sdEmbK K U')) =
        prodNuH H K (S, U) (S', U') := by
    intro op h1op hp1 hp2 hq1 hq2 hpow_sub hmono
    refine nuH_eq_max_of_le_nat_iff fun n ↦ ?_
    rw [nuH_le_natCast_iff, max_le_iff, nuH_le_natCast_iff, nuH_le_natCast_iff,
      setPowLe_eq_pow_of_one_mem h1op, setPowLe_eq_pow_of_one_mem hS,
      setPowLe_eq_pow_of_one_mem hU]
    refine ⟨fun hsub ↦ ⟨?_, ?_⟩, fun ⟨hS'sub, hU'sub⟩ ↦ ?_⟩
    · rw [← hp2, ← hp1, ← Set.image_pow]; exact Set.image_mono hsub
    · rw [← hq2, ← hq1, ← Set.image_pow]; exact Set.image_mono hsub
    · have hSG : sdEmbH H S' ⊆ sdEmbH H S ^ n := by
        rw [sdEmbH_def, sdEmbH_def, image_pow_eq_subgroup_subtype]; exact Set.image_mono hS'sub
      have hUG : sdEmbK K U' ⊆ sdEmbK K U ^ n := by
        rw [sdEmbK_def, sdEmbK_def, image_pow_eq_subgroup_subtype]; exact Set.image_mono hU'sub
      exact (hmono _ _ _ _ hSG hUG).trans (hpow_sub n)
  have hU_eq := hcore (· ∪ ·) (Or.inl ((image_mem_subsetsWithOne_iff H S).mpr hS))
    (by rw [← hpsi_eq]; exact (sd_proj_and_inter_identities H K hHK hS hU hL).1.2.1)
    (by rw [← hpsi'_eq]; exact (sd_proj_and_inter_identities H K hHK hS' hU' hL).1.2.1)
    (directProd_identities H K hHK hS hU).1.1 (directProd_identities H K hHK hS' hU').1.1
    (fun n ↦ ((directProd_identities H K hHK hS hU).2.2.2.1 n).2)
    (fun _ _ _ _ h1 h2 ↦ Set.union_subset_union h1 h2)
  have hM_eq := hcore (· * ·) ⟨1, (image_mem_subsetsWithOne_iff H S).mpr hS, 1,
      (image_mem_subsetsWithOne_iff K U).mpr hU, mul_one 1⟩
    (by rw [← hpsiP_eq]; exact (sd_proj_and_inter_identities H K hHK hS hU hL).1.2.2)
    (by rw [← hpsiP'_eq]; exact (sd_proj_and_inter_identities H K hHK hS' hU' hL).1.2.2)
    (directProd_identities H K hHK hS hU).1.2 (directProd_identities H K hHK hS' hU').1.2
    (fun n ↦ (((directProd_identities H K hHK hS hU).2.2.2.1 n).1).symm.subset)
    (fun _ _ _ _ h1 h2 ↦ Set.mul_subset_mul h1 h2)
  exact ⟨by rw [sdMu_def, hpsi_eq, hpsi'_eq]; exact hU_eq,
    by rw [sdMuPrime_def, hpsiP_eq, hpsiP'_eq]; exact hM_eq⟩

/-- In an internal direct product `G = H × K`, `ψ_L` and `ψ'_L` are isometric maps for
`ρ̂^{H, K}` and `ρ̂^G`. -/
theorem directProd_psi_isAsymIsometric_symRho [H.Normal] (hHK : H.IsComplement' K) (L : Set K)
    (hL : L ∈ subsetsWithOne K) :
    Metric.IsAsymIsometric (fun p q : NonTrivPairWithOne H K ↦ Metric.symmetrize
        (Metric.prodAsymMetric (rho (G := H)) (rho (G := K))) (p.1.1, p.2.1) (q.1.1, q.2.1))
      symRho (fun p : NonTrivPairWithOne H K ↦ sdPsi H K L (p.1.1, p.2.1)) ∧
    Metric.IsAsymIsometric (fun p q : NonTrivPairWithOne H K ↦ Metric.symmetrize
        (Metric.prodAsymMetric (rho (G := H)) (rho (G := K))) (p.1.1, p.2.1) (q.1.1, q.2.1))
      symRho (fun p : NonTrivPairWithOne H K ↦ sdPsiPrime H K L (p.1.1, p.2.1)) := by
  have heq : ∀ (f : Set H × Set K → Set G) (hmu : ∀ p q : NonTrivPairWithOne H K,
      nuH (f (p.1.1, p.2.1)) (f (q.1.1, q.2.1)) = prodNuH H K (p.1.1, p.2.1) (q.1.1, q.2.1)),
      Metric.IsAsymIsometric (fun p q : NonTrivPairWithOne H K ↦ Metric.symmetrize
          (Metric.prodAsymMetric (rho (G := H)) (rho (G := K))) (p.1.1, p.2.1) (q.1.1, q.2.1))
        symRho (fun p : NonTrivPairWithOne H K ↦ f (p.1.1, p.2.1)) := fun f hmu p q ↦ by
    simp only [symRho_def, Metric.symmetrize_apply, Metric.prodAsymMetric_apply, rho_def]
    rw [hmu p q, hmu q p, prodNuH_def, prodNuH_def]; dsimp only
    rw [Metric.asymLog_max, Metric.asymLog_max, max_comm (max _ _) (max _ _)]
  exact ⟨heq (sdPsi H K L) fun p q ↦ (directProd_mu_eq_prodNuH H K hHK L hL p.1.2.1 p.2.2.1
      q.1.2.1 q.2.2.1).1,
    heq (sdPsiPrime H K L) fun p q ↦ (directProd_mu_eq_prodNuH H K hHK L hL p.1.2.1 p.2.2.1
      q.1.2.1 q.2.2.1).2⟩

/-- In an internal direct product `G = H × K`, both `ψ_L` and `ψ'_L` preserve all eight conditions
`g, s, f, c, fc, fg, ng, nfg` (requiring `L.Finite` for `f, fg`). -/
theorem directProd_psi_and_psiPrime_preserves_all [H.Normal] (hHK : H.IsComplement' K) (L : Set K)
    (hL : L ∈ subsetsWithOne K) {S : Set H} {U : Set K}
    (hS : S ∈ subsetsWithOne H) (hU : U ∈ subsetsWithOne K) :
    (IsGenSet S → IsGenSet U →
        IsGenSet (sdPsi H K L (S, U)) ∧ IsGenSet (sdPsiPrime H K L (S, U))) ∧
      (IsSymmSet S → IsSymmSet U →
        IsSymmSet (sdPsi H K L (S, U)) ∧ IsSymmSet (sdPsiPrime H K L (S, U))) ∧
      (L.Finite → S.Finite → U.Finite →
        (sdPsi H K L (S, U)).Finite ∧ (sdPsiPrime H K L (S, U)).Finite) ∧
      (IsConjInvSet S → IsConjInvSet U →
        IsConjInvSet (sdPsi H K L (S, U)) ∧ IsConjInvSet (sdPsiPrime H K L (S, U))) ∧
      (IsFinConjSet S → IsFinConjSet U →
        IsFinConjSet (sdPsi H K L (S, U)) ∧ IsFinConjSet (sdPsiPrime H K L (S, U))) ∧
      (L.Finite → IsFGSet S → IsFGSet U →
        IsFGSet (sdPsi H K L (S, U)) ∧ IsFGSet (sdPsiPrime H K L (S, U))) ∧
      (IsNGSet S → IsNGSet U →
        IsNGSet (sdPsi H K L (S, U)) ∧ IsNGSet (sdPsiPrime H K L (S, U))) ∧
      (IsNFGSet S → IsNFGSet U →
        IsNFGSet (sdPsi H K L (S, U)) ∧ IsNFGSet (sdPsiPrime H K L (S, U))) := by
  have h1L : L.Nonempty := ⟨1, hL⟩
  have hpsi : sdPsi H K L (S, U) = sdEmbH H S ∪ sdEmbK K U := by
    rw [sdPsi_def, directProd_conjSet_H_K H K hHK S L h1L]
  have hpsi' : sdPsiPrime H K L (S, U) = sdEmbH H S * sdEmbK K U := by
    rw [sdPsiPrime_def, directProd_conjSet_H_K H K hHK S L h1L]
  have hg : IsGenSet S → IsGenSet U →
      IsGenSet (sdPsi H K L (S, U)) ∧ IsGenSet (sdPsiPrime H K L (S, U)) := fun hSg hUg ↦
    ⟨(sdPsi_preserves_g_s_f_fg H K hHK hL hS hU).1 hSg hUg,
      (sdPsiPrime_preserves_g_f H K hHK hL hS hU).1 hSg hUg⟩
  have hs : IsSymmSet S → IsSymmSet U →
      IsSymmSet (sdPsi H K L (S, U)) ∧ IsSymmSet (sdPsiPrime H K L (S, U)) := fun hSs hUs ↦
    ⟨(sdPsi_preserves_g_s_f_fg H K hHK hL hS hU).2.1 hSs hUs,
      sdPsiPrime_isSymmSet_of_conjSet_mul_comm H K hSs hUs (by
        rw [directProd_conjSet_H_K H K hHK S L h1L]
        exact (directProd_identities H K hHK hS hU).2.2.1)⟩
  have hf : L.Finite → S.Finite → U.Finite →
      (sdPsi H K L (S, U)).Finite ∧ (sdPsiPrime H K L (S, U)).Finite := fun hLf hSf hUf ↦
    ⟨(sdPsi_preserves_g_s_f_fg H K hHK hL hS hU).2.2.1 hLf hSf hUf,
      (sdPsiPrime_preserves_g_f H K hHK hL hS hU).2 hLf hSf hUf⟩
  have hc : IsConjInvSet S → IsConjInvSet U →
      IsConjInvSet (sdPsi H K L (S, U)) ∧ IsConjInvSet (sdPsiPrime H K L (S, U)) := fun hSc hUc ↦ by
    have hScG := (directProd_family_equiv H K hHK S U).1.mp hSc
    have hUcG := (directProd_family_equiv H K hHK S U).2.1.mp hUc
    rw [hpsi, hpsi']; exact ⟨hScG.union hUcG, hScG.mul hUcG⟩
  have hfc : IsFinConjSet S → IsFinConjSet U →
      IsFinConjSet (sdPsi H K L (S, U)) ∧ IsFinConjSet (sdPsiPrime H K L (S, U)) := by
    rintro ⟨A, hAfin, hSA⟩ ⟨B, hBfin, hUB⟩
    have hcomm' := (directProd_commutator_eq_bot H K hHK).2
    have hSG_conj : sdEmbH H S = conjSet (sdEmbH H A) (H : Set G) := by
      rw [hSA, sdEmbH_conjClosure_eq]
    have hUG_conj : sdEmbK K U = conjSet (sdEmbK K B) (K : Set G) := by
      rw [hUB]; exact sdEmbH_conjClosure_eq K B
    have hSK_triv : conjSet (sdEmbH H A) (K : Set G) = sdEmbH H A := by
      simpa [sdEmbK_univ] using directProd_conjSet_H_K H K hHK A Set.univ ⟨1, Set.mem_univ 1⟩
    have hUH_triv : conjSet (sdEmbK K B) (H : Set G) = sdEmbK K B :=
      directProd_conjSet_comm_triv (fun k hk h hh ↦ (hcomm' h hh k hk).symm) B
    have hSG_G : sdEmbH H S = conjClosure (sdEmbH H A) := by
      rw [hSG_conj, conjClosure_def, ← hHK.symm.mul_eq, ← conjSet_conjSet, hSK_triv]
    have hUG_G : sdEmbK K U = conjClosure (sdEmbK K B) := by
      rw [hUG_conj, conjClosure_def, ← hHK.mul_eq, ← conjSet_conjSet, hUH_triv]
    rw [hpsi, hpsi']
    exact ⟨⟨sdEmbH H A ∪ sdEmbK K B, (hAfin.image _).union (hBfin.image _),
        by rw [hSG_G, hUG_G, conjClosure_union']⟩,
      ⟨sdEmbH H A * sdEmbK K B, (hAfin.image _).mul (hBfin.image _),
        by rw [hSG_conj, hUG_conj, directProd_conj_mul_split H K hHK A B]⟩⟩
  exact ⟨hg, hs, hf, hc, hfc,
    fun hLf hSfg hUfg ↦
      ⟨⟨(hg hSfg.1 hUfg.1).1, (hs hSfg.2.1 hUfg.2.1).1, (hf hLf hSfg.2.2 hUfg.2.2).1⟩,
       ⟨(hg hSfg.1 hUfg.1).2, (hs hSfg.2.1 hUfg.2.1).2, (hf hLf hSfg.2.2 hUfg.2.2).2⟩⟩,
    fun hSng hUng ↦
      ⟨⟨(hg hSng.1 hUng.1).1, (hs hSng.2.1 hUng.2.1).1, (hc hSng.2.2 hUng.2.2).1⟩,
       ⟨(hg hSng.1 hUng.1).2, (hs hSng.2.1 hUng.2.1).2, (hc hSng.2.2 hUng.2.2).2⟩⟩,
    fun hSnfg hUnfg ↦
      ⟨⟨(hg hSnfg.1 hUnfg.1).1, (hs hSnfg.2.1 hUnfg.2.1).1, (hfc hSnfg.2.2 hUnfg.2.2).1⟩,
       ⟨(hg hSnfg.1 hUnfg.1).2, (hs hSnfg.2.1 hUnfg.2.1).2, (hfc hSnfg.2.2 hUnfg.2.2).2⟩⟩⟩
end DirectProduct
/-! ### Bridges to Mathlib's external `SemidirectProduct` and `H₀ × K₀` -/
section ExternalBridges

/-- In Mathlib's external semidirect product `K₀ ⋊[φ] H₀`, the ranges of `inr` and `inl` form an
internal semidirect product with `inl.range` normal. -/
theorem semidirectProduct_isComplement' {K₀ H₀ : Type*} [Group K₀] [Group H₀]
    (φ : H₀ →* MulAut K₀) :
    (SemidirectProduct.inl : K₀ →* K₀ ⋊[φ] H₀).range.Normal ∧
      (SemidirectProduct.inr : H₀ →* K₀ ⋊[φ] H₀).range.IsComplement'
        (SemidirectProduct.inl : K₀ →* K₀ ⋊[φ] H₀).range := by
  have hnorm : (SemidirectProduct.inl : K₀ →* K₀ ⋊[φ] H₀).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]; exact inferInstance
  refine ⟨hnorm, ?_⟩; rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨?_, fun x ↦ ⟨⟨⟨_, x.right, rfl⟩, ⟨_, (φ x.right⁻¹) x.left, rfl⟩⟩, ?_⟩⟩
  · rintro ⟨⟨_, h₁, rfl⟩, ⟨_, k₁, rfl⟩⟩ ⟨⟨_, h₂, rfl⟩, ⟨_, k₂, rfl⟩⟩ heq
    have hr : h₁ = h₂ := by simpa using congrArg SemidirectProduct.right heq
    subst hr; have hl := SemidirectProduct.inl_injective (mul_left_cancel heq); subst hl; rfl
  · change SemidirectProduct.inr x.right * SemidirectProduct.inl ((φ x.right⁻¹) x.left) = x
    rw [SemidirectProduct.inl_aut]; ext <;> simp

/-- In Mathlib's external direct product `H₀ × K₀`, the ranges of `inl` and `inr` are normal
complementary subgroups. -/
theorem prod_isComplement' (H₀ K₀ : Type*) [Group H₀] [Group K₀] :
    (MonoidHom.inl H₀ K₀).range.Normal ∧ (MonoidHom.inr H₀ K₀).range.Normal ∧
      (MonoidHom.inl H₀ K₀).range.IsComplement' (MonoidHom.inr H₀ K₀).range := by
  have h1 : (MonoidHom.inl H₀ K₀).range.Normal :=
    ⟨fun x ⟨h, hx⟩ g ↦ ⟨g.1 * h * g.1⁻¹, by ext <;> simp [← hx]⟩⟩
  have h2 : (MonoidHom.inr H₀ K₀).range.Normal :=
    ⟨fun x ⟨k, hx⟩ g ↦ ⟨g.2 * k * g.2⁻¹, by ext <;> simp [← hx]⟩⟩
  refine ⟨h1, h2, ?_⟩; rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨?_, fun x ↦ ⟨⟨⟨(x.1, 1), x.1, rfl⟩, ⟨(1, x.2), x.2, rfl⟩⟩, by ext <;> simp⟩⟩
  rintro ⟨⟨_, h₁, rfl⟩, ⟨_, k₁, rfl⟩⟩ ⟨⟨_, h₂, rfl⟩, ⟨_, k₂, rfl⟩⟩ heq
  have hf : h₁ = h₂ := by simpa using congrArg Prod.fst heq
  have hs : k₁ = k₂ := by simpa using congrArg Prod.snd heq
  subst hf; subst hs; rfl
end ExternalBridges
end Group

end Papers.arxiv_2504_04184
