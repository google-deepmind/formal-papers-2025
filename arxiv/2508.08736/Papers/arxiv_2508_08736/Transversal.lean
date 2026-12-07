module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "Optimum 1-Step
   Majority-Logic Decoding of Binary Reed-Muller Codes", arXiv:2508.08736 (v3),
   https://arxiv.org/abs/2508.08736. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.BlockingSet

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection

/-!
# Optimal Transversals for Truncated $r$-Subspaces

Formalization of the optimal transversal theorem for complements `F \ S` of a subspace `S ≤ V`
in all `r`-subspaces `F ≥ S` (Section 5, Theorem 8 and Remark 3(i)–(iii)) from Hoang Ly and
Emina Soljanin, *"Optimum 1-Step Majority-Logic Decoding of Binary Reed-Muller Codes"*
(`arXiv:2508.08736v3`).

## Main declarations

* `truncatedSubspaces`, `IsTransversal`, `IsMinimalTransversal`, `transversalNumber`: truncated
  `r`-subspaces `F \ S` and transversal number $\tau(\mathcal{C})$.
* `truncatedSubmoduleEquivQuotient`, `isTransversal_truncatedSubspaces_iff_quotient`: Step 1
  quotient reduction to `V ⧸ S`.
* `transversalProjSet`, `ncard_transversalProjSet_le`,
  `isTransversal_truncatedSubspaces_iff_isBlockingSet`: Step 2 projectivization to blocking sets.
* `qSum_le_ncard_of_isTransversal`, `pow_sub_one_le_ncard_of_isTransversal`: Step 3 Bose–Burton
  lower bound.
* `lift_quotient_subspace_to_transversal`, `exists_optimal_transversal`,
  `transversalNumber_truncatedSubspaces`, `optimal_transversal`, `optimal_transversal_fin`:
  Step 4 lifting, Remark 3(i)–(iii), and `Fin m → ZMod 2` specializations.

## Source correspondence

* `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`, Section 5):
  * Theorem 8: `truncatedSubspaces`, `IsTransversal`, `IsMinimalTransversal`,
    `transversalNumber`, `truncatedSubmoduleEquivQuotient`, `transversalProjSet`,
    `isTransversal_truncatedSubspaces_iff_isBlockingSet`, `pow_sub_one_le_ncard_of_isTransversal`,
    `isTransversal_sdiff_singleton_of_finrank_eq_of_inf_eq_bot`, `optimal_transversal`,
    `optimal_transversal_fin`.
  * Remark 3(i)–(iii): `transversalNumber_truncatedSubspaces_eq_of_lt`, `truncatedSubspaces_bot`,
    `transversalNumber_truncatedSubspaces_bot`,
    `isTransversal_truncatedSubspaces_bot_iff_isBlockingSet`, `qSum_le_ncard_of_isTransversal`,
    `transversalNumber_truncatedSubspaces`, `sInf_ncard_isTransversal_truncatedSubspaces`,
    `lift_quotient_subspace_to_transversal`.
-/

public section

namespace Papers.arxiv_2508_08736

open scoped LinearAlgebra.Projectivization

/-! ### Truncated $r$-Subspaces and Transversal Families -/

section TruncatedSubspaces

/-- The family of truncated `r`-subspaces relative to `S`: sets `(F : Set V) \ (S : Set V)`
where `F : Submodule K V` satisfies `Module.finrank K F = r` and `S ≤ F`. -/
def truncatedSubspaces (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (S : Submodule K V) (r : ℕ) : Set (Set V) :=
  {C : Set V |
    ∃ F : Submodule K V, Module.finrank K F = r ∧ S ≤ F ∧ C = (F : Set V) \ (S : Set V)}

/-- Definitional unfolding of `truncatedSubspaces`. -/
theorem truncatedSubspaces_def (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (S : Submodule K V) (r : ℕ) :
    truncatedSubspaces K S r = {C : Set V |
      ∃ F : Submodule K V, Module.finrank K F = r ∧ S ≤ F ∧ C = (F : Set V) \ (S : Set V)} :=
  by rfl

/-- At `S = ⊥`, `truncatedSubspaces K ⊥ r` consists of all punctured `r`-subspaces `F \ {0}`. -/
theorem truncatedSubspaces_bot (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (r : ℕ) :
    truncatedSubspaces K (⊥ : Submodule K V) r =
      {C : Set V | ∃ F : Submodule K V, Module.finrank K F = r ∧ C = (F : Set V) \ {0}} := by
  have hbot : ((⊥ : Submodule K V) : Set V) = {0} := by ext x; simp
  ext C; simp only [truncatedSubspaces, Set.mem_ofPred_eq, bot_le, true_and, hbot]

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Membership criterion for `truncatedSubspaces`. -/
@[simp, grind =]
theorem mem_truncatedSubspaces_iff {S : Submodule K V} {r : ℕ} {C : Set V} :
    C ∈ truncatedSubspaces K S r ↔
      ∃ F : Submodule K V, Module.finrank K F = r ∧ S ≤ F ∧ C = (F : Set V) \ (S : Set V) :=
  Iff.rfl

/-- When `S < F₁` and `S ≤ F₂`, the complement `F₁ \ S` determines `F₁` uniquely. -/
theorem submodule_eq_of_sdiff_eq {S F₁ F₂ : Submodule K V} (hSF₁ : S < F₁) (hSF₂ : S ≤ F₂)
    (heq : (F₁ : Set V) \ (S : Set V) = (F₂ : Set V) \ (S : Set V)) : F₁ = F₂ := by
  have hmem : ∀ {A B : Submodule K V}, S ≤ B →
      (A : Set V) \ (S : Set V) = (B : Set V) \ (S : Set V) → A ≤ B := by
    intro A B hSB hAB v hvA
    by_cases hvS : v ∈ S
    · exact hSB hvS
    · have hvB : v ∈ (B : Set V) \ (S : Set V) := by rw [← hAB]; exact ⟨hvA, hvS⟩
      exact hvB.1
  have hSF₂_lt : S < F₂ := by
    obtain ⟨v, hv₁, hvS⟩ := IsConcreteLE.exists_of_lt hSF₁
    have hv₂ : v ∈ (F₂ : Set V) \ (S : Set V) := heq ▸ ⟨hv₁, hvS⟩
    exact lt_of_le_of_ne hSF₂ fun h ↦ hv₂.2 (h ▸ hv₂.1)
  exact le_antisymm (hmem hSF₂ heq) (hmem hSF₁.le heq.symm)

private lemma ncard_submodule_eq_pow [Finite K] [FiniteDimensional K V] (A : Submodule K V) :
    (A : Set V).ncard = Nat.card K ^ Module.finrank K A := by
  have : Finite V := Module.finite_of_finite K
  rw [Set.ncard_def]; exact Module.natCard_eq_pow_finrank (K := K) (V := A)

/-- Over a finite division ring `K` and finite-dimensional `V`, every member of
`truncatedSubspaces K S r` has cardinality `Nat.card K ^ r - Nat.card K ^ Module.finrank K S`. -/
theorem ncard_mem_truncatedSubspaces [Finite K] [FiniteDimensional K V] {S : Submodule K V}
    {r : ℕ} {C : Set V} (hC : C ∈ truncatedSubspaces K S r) :
    C.ncard = Nat.card K ^ r - Nat.card K ^ Module.finrank K S := by
  have : Finite V := Module.finite_of_finite K
  obtain ⟨F, hFr, hSF, rfl⟩ := hC
  rw [Set.ncard_sdiff hSF (Set.toFinite _), ncard_submodule_eq_pow, ncard_submodule_eq_pow, hFr]

end TruncatedSubspaces

section TruncatedSubspacesBinary

/-- Binary specialization: over `ZMod 2`, every member of `truncatedSubspaces (ZMod 2) S r` has
cardinality `2 ^ r - 2 ^ Module.finrank (ZMod 2) S`. -/
theorem ncard_mem_truncatedSubspaces_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {S : Submodule (ZMod 2) V} {r : ℕ} {C : Set V}
    (hC : C ∈ truncatedSubspaces (ZMod 2) S r) :
    C.ncard = 2 ^ r - 2 ^ Module.finrank (ZMod 2) S := by
  simpa [Nat.card_zmod] using ncard_mem_truncatedSubspaces hC

end TruncatedSubspacesBinary

section TransversalDefs

variable {V : Type*}

/-- A subset `T : Set V` is a transversal for `𝒞 : Set (Set V)` if `T` meets every `C ∈ 𝒞`. -/
def IsTransversal (𝒞 : Set (Set V)) (T : Set V) : Prop := ∀ C ∈ 𝒞, (T ∩ C).Nonempty

/-- Definitional unfolding of `IsTransversal`. -/
theorem isTransversal_def (𝒞 : Set (Set V)) (T : Set V) :
    IsTransversal 𝒞 T ↔ ∀ C ∈ 𝒞, (T ∩ C).Nonempty := Iff.rfl

/-- Characterization of `IsTransversal` by elementwise intersection. -/
@[simp, grind =]
theorem isTransversal_iff {𝒞 : Set (Set V)} {T : Set V} :
    IsTransversal 𝒞 T ↔ ∀ C ∈ 𝒞, ∃ v ∈ T, v ∈ C := by
  simp [IsTransversal, Set.Nonempty]

/-- Supersets of a transversal remain transversals. -/
theorem IsTransversal.mono {𝒞 : Set (Set V)} {T T' : Set V} (hsub : T ⊆ T')
    (hT : IsTransversal 𝒞 T) : IsTransversal 𝒞 T' := fun C hC ↦
  let ⟨v, hvT, hvC⟩ := isTransversal_iff.mp hT C hC; ⟨v, hsub hvT, hvC⟩

/-- Transversals for a larger family remain transversals for any subfamily. -/
theorem IsTransversal.antitone {𝒞 𝒞' : Set (Set V)} {T : Set V} (hsub : 𝒞' ⊆ 𝒞)
    (hT : IsTransversal 𝒞 T) : IsTransversal 𝒞' T := fun C hC ↦ hT C (hsub hC)

/-- A transversal `T` for `𝒞` is minimal if no proper subset of `T` is a transversal for `𝒞`. -/
def IsMinimalTransversal (𝒞 : Set (Set V)) (T : Set V) : Prop :=
  IsTransversal 𝒞 T ∧ ∀ T' ⊂ T, ¬ IsTransversal 𝒞 T'

/-- Definitional unfolding of `IsMinimalTransversal`. -/
theorem isMinimalTransversal_def (𝒞 : Set (Set V)) (T : Set V) :
    IsMinimalTransversal 𝒞 T ↔ IsTransversal 𝒞 T ∧ ∀ T' ⊂ T, ¬ IsTransversal 𝒞 T' := Iff.rfl

/-- Characterization of `IsMinimalTransversal`. -/
@[simp, grind =]
theorem isMinimalTransversal_iff {𝒞 : Set (Set V)} {T : Set V} :
    IsMinimalTransversal 𝒞 T ↔ IsTransversal 𝒞 T ∧ ∀ T' ⊂ T, ¬ IsTransversal 𝒞 T' := Iff.rfl

/-- Equivalence between proper-subset minimality and equality for transversal subsets. -/
theorem isMinimalTransversal_iff_forall_subset {𝒞 : Set (Set V)} {T : Set V} :
    IsMinimalTransversal 𝒞 T ↔ IsTransversal 𝒞 T ∧ ∀ T' ⊆ T, IsTransversal 𝒞 T' → T' = T := by
  refine ⟨fun ⟨hT, hmin⟩ ↦ ⟨hT, fun T' hsub hT' ↦ ?_⟩, fun ⟨hT, heq⟩ ↦ ⟨hT, fun T' hss hT' ↦ ?_⟩⟩
  · by_contra hne; exact hmin T' (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hT'
  · exact hss.ne (heq T' hss.subset hT')

/-- Any minimum-cardinality finite transversal is minimal. -/
theorem isMinimalTransversal_of_ncard_le {𝒞 : Set (Set V)} {T : Set V} (hTf : T.Finite)
    (hT : IsTransversal 𝒞 T)
    (hmin : ∀ T' : Set V, T'.Finite → IsTransversal 𝒞 T' → T.ncard ≤ T'.ncard) :
    IsMinimalTransversal 𝒞 T := by
  refine ⟨hT, fun T' hss hT' ↦ ?_⟩
  have hlt := Set.ncard_lt_ncard hss hTf
  have hle := hmin T' (hTf.subset hss.subset) hT'
  omega

/-- Minimum cardinality $\tau(\mathcal{C})$ of a finite transversal (guarding `Set.ncard`). -/
noncomputable def transversalNumber (𝒞 : Set (Set V)) : ℕ :=
  sInf {n : ℕ | ∃ T : Set V, T.Finite ∧ IsTransversal 𝒞 T ∧ T.ncard = n}

/-- Definitional unfolding of `transversalNumber`. -/
theorem transversalNumber_def (𝒞 : Set (Set V)) :
    transversalNumber 𝒞 =
      sInf {n : ℕ | ∃ T : Set V, T.Finite ∧ IsTransversal 𝒞 T ∧ T.ncard = n} := by rfl

/-- On a finite type `V`, `transversalNumber 𝒞` equals `sInf` over all transversals. -/
theorem transversalNumber_eq_sInf_of_finite [Finite V] (𝒞 : Set (Set V)) :
    transversalNumber 𝒞 = sInf {n : ℕ | ∃ T : Set V, IsTransversal 𝒞 T ∧ T.ncard = n} := by
  rw [transversalNumber_def]; congr 1; ext n
  exact ⟨fun ⟨T, _, hT, hn⟩ ↦ ⟨T, hT, hn⟩, fun ⟨T, hT, hn⟩ ↦ ⟨T, Set.toFinite T, hT, hn⟩⟩

/-- Any finite transversal yields an upper bound on `transversalNumber`. -/
theorem transversalNumber_le_ncard {𝒞 : Set (Set V)} {T : Set V} (hTf : T.Finite)
    (hT : IsTransversal 𝒞 T) : transversalNumber 𝒞 ≤ T.ncard :=
  Nat.sInf_le ⟨T, hTf, hT, rfl⟩

/-- Lower bound on `transversalNumber` when a finite transversal exists. -/
theorem le_transversalNumber {𝒞 : Set (Set V)} {m : ℕ}
    (hne : ∃ T : Set V, T.Finite ∧ IsTransversal 𝒞 T)
    (hlb : ∀ T : Set V, T.Finite → IsTransversal 𝒞 T → m ≤ T.ncard) :
    m ≤ transversalNumber 𝒞 := by
  rcases hne with ⟨T₀, hT₀f, hT₀⟩
  exact le_csInf ⟨T₀.ncard, T₀, hT₀f, hT₀, rfl⟩ fun _ ⟨T, hTf, hT, hn⟩ ↦ hn ▸ hlb T hTf hT

end TransversalDefs

/-! ### Step 1: Quotient Reduction to `V ⧸ S` -/

section QuotientReduction

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For `S ≤ F` in finite-dimensional `V`, `finrank K (F.map S.mkQ) + finrank K S =
finrank K F`. -/
theorem finrank_map_mkQ_add [FiniteDimensional K V] {S F : Submodule K V} (hSF : S ≤ F) :
    Module.finrank K (F.map S.mkQ) + Module.finrank K S = Module.finrank K F := by
  let f : F →ₗ[K] V ⧸ S := S.mkQ.comp F.subtype
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K S := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact (Submodule.comapSubtypeEquivOfLe hSF).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [LinearMap.range_comp, Submodule.range_subtype, hker] at hrn

/-- For `S ≤ F` in finite-dimensional `V`, `finrank K (F.map S.mkQ) = finrank K F -
finrank K S`. -/
theorem finrank_map_mkQ [FiniteDimensional K V] {S F : Submodule K V} (hSF : S ≤ F) :
    Module.finrank K (F.map S.mkQ) = Module.finrank K F - Module.finrank K S := by
  have h := finrank_map_mkQ_add hSF; omega

/-- Pulling back `Fbar ≤ V ⧸ S` gives `finrank K (Fbar.comap S.mkQ) = finrank K Fbar +
finrank K S`. -/
theorem finrank_comap_mkQ [FiniteDimensional K V] (S : Submodule K V)
    (Fbar : Submodule K (V ⧸ S)) :
    Module.finrank K (Fbar.comap S.mkQ) = Module.finrank K Fbar + Module.finrank K S := by
  have h := finrank_map_mkQ_add (Submodule.le_comap_mkQ S Fbar)
  rw [Submodule.map_comap_eq_self (by simp)] at h; exact h.symm

/-- Bijection between `r`-subspaces `F ≥ S` of `V` and `(r - finrank K S)`-subspaces of `V ⧸ S`
when `Module.finrank K S ≤ r`. -/
noncomputable def truncatedSubmoduleEquivQuotient [FiniteDimensional K V] (S : Submodule K V)
    {r : ℕ} (hr : Module.finrank K S ≤ r) :
    {F : Submodule K V // Module.finrank K F = r ∧ S ≤ F} ≃
      {Fbar : Submodule K (V ⧸ S) // Module.finrank K Fbar = r - Module.finrank K S} where
  toFun F := ⟨F.1.map S.mkQ, by rw [finrank_map_mkQ F.2.2, F.2.1]⟩
  invFun Fbar := ⟨Fbar.1.comap S.mkQ,
    by rw [finrank_comap_mkQ, Fbar.2, Nat.sub_add_cancel hr], Submodule.le_comap_mkQ S Fbar.1⟩
  left_inv F := Subtype.ext <| by dsimp only; rw [Submodule.comap_map_mkQ, sup_of_le_right F.2.2]
  right_inv Fbar := Subtype.ext <| by dsimp only; exact Submodule.map_comap_eq_self (by simp)

/-- Forward evaluation of `truncatedSubmoduleEquivQuotient`. -/
@[simp]
theorem truncatedSubmoduleEquivQuotient_apply [FiniteDimensional K V] (S : Submodule K V)
    {r : ℕ} (hr : Module.finrank K S ≤ r)
    (F : {F : Submodule K V // Module.finrank K F = r ∧ S ≤ F}) :
    (truncatedSubmoduleEquivQuotient S hr F : Submodule K (V ⧸ S)) = F.1.map S.mkQ := by rfl

/-- Inverse evaluation of `truncatedSubmoduleEquivQuotient`. -/
@[simp]
theorem truncatedSubmoduleEquivQuotient_symm_apply [FiniteDimensional K V] (S : Submodule K V)
    {r : ℕ} (hr : Module.finrank K S ≤ r)
    (Fbar : {Fbar : Submodule K (V ⧸ S) // Module.finrank K Fbar = r - Module.finrank K S}) :
    ((truncatedSubmoduleEquivQuotient S hr).symm Fbar : Submodule K V) = Fbar.1.comap S.mkQ :=
  by rfl

/-- The quotient projection maps `F \ S` onto `(F.map S.mkQ) \ {0}`. -/
theorem image_mkQ_sdiff (F S : Submodule K V) :
    S.mkQ '' ((F : Set V) \ (S : Set V)) =
      ((F.map S.mkQ : Submodule K (V ⧸ S)) : Set (V ⧸ S)) \ {0} := by
  ext w; simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, ⟨hvF, hvS⟩, rfl⟩
    exact ⟨Submodule.mem_map_of_mem hvF,
      fun h0 ↦ hvS (by rwa [S.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0)⟩
  · rintro ⟨hwF, hw0⟩; obtain ⟨v, hvF, rfl⟩ := Submodule.mem_map.mp hwF
    exact ⟨v, ⟨hvF, fun hvS ↦ hw0 (by rwa [S.mkQ_apply, Submodule.Quotient.mk_eq_zero])⟩, rfl⟩

private lemma mem_sdiff_iff_mkQ_mem_sdiff {S F : Submodule K V} (hSF : S ≤ F) (v : V) :
    v ∈ (F : Set V) \ (S : Set V) ↔
      S.mkQ v ∈ ((F.map S.mkQ : Submodule K (V ⧸ S)) : Set (V ⧸ S)) \ {0} := by
  simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨hvF, hvS⟩ ↦ ⟨Submodule.mem_map_of_mem hvF, fun h0 ↦ ?_⟩, fun ⟨hvmap, hv0⟩ ↦ ?_⟩
  · exact hvS ((Submodule.Quotient.mk_eq_zero S).mp h0)
  · have hvsup : v ∈ S ⊔ F := by rw [← Submodule.comap_map_mkQ]; exact hvmap
    rw [sup_of_le_right hSF] at hvsup
    exact ⟨hvsup, fun hvS ↦ hv0 ((Submodule.Quotient.mk_eq_zero S).mpr hvS)⟩

/-- Step 1 (Quotient reduction): for `Module.finrank K S ≤ r`, `T` is a transversal of
`truncatedSubspaces K S r` iff `S.mkQ '' (T \ S)` meets every `(r - finrank K S)`-subspace
`Fbar \ {0}` of `V ⧸ S`. -/
theorem isTransversal_truncatedSubspaces_iff_quotient [FiniteDimensional K V]
    {S : Submodule K V} {r : ℕ} (hr : Module.finrank K S ≤ r) (T : Set V) :
    IsTransversal (truncatedSubspaces K S r) T ↔
      ∀ Fbar : Submodule K (V ⧸ S),
        Module.finrank K Fbar = r - Module.finrank K S →
          ((S.mkQ '' (T \ (S : Set V))) ∩ ((Fbar : Set (V ⧸ S)) \ {0})).Nonempty := by
  rw [isTransversal_iff]; constructor
  · intro hT Fbar hFbar
    let F := (truncatedSubmoduleEquivQuotient S hr).symm ⟨Fbar, hFbar⟩
    obtain ⟨v, hvT, hvFS⟩ := hT ((F.1 : Set V) \ (S : Set V)) ⟨F.1, F.2.1, F.2.2, rfl⟩
    have hv_quot := (mem_sdiff_iff_mkQ_mem_sdiff F.2.2 v).mp hvFS
    rw [show F.1.map S.mkQ = Fbar from Submodule.map_comap_eq_self (by simp)] at hv_quot
    exact ⟨S.mkQ v, ⟨v, ⟨hvT, hvFS.2⟩, rfl⟩, hv_quot⟩
  · intro hQ C ⟨F, hFr, hSF, hC⟩
    obtain ⟨w, ⟨v, ⟨hvT, _⟩, rfl⟩, hwF⟩ :=
      hQ (F.map S.mkQ) (by rw [finrank_map_mkQ hSF, hFr])
    exact hC ▸ ⟨v, hvT, (mem_sdiff_iff_mkQ_mem_sdiff hSF v).mpr hwF⟩

/-- Quotient reduction phrased via `truncatedSubspaces` at `⊥ ≤ V ⧸ S`. -/
theorem isTransversal_truncatedSubspaces_iff_quotient_bot [FiniteDimensional K V]
    {S : Submodule K V} {r : ℕ} (hr : Module.finrank K S ≤ r) (T : Set V) :
    IsTransversal (truncatedSubspaces K S r) T ↔
      IsTransversal (truncatedSubspaces K (⊥ : Submodule K (V ⧸ S)) (r - Module.finrank K S))
        (S.mkQ '' (T \ (S : Set V))) := by
  rw [isTransversal_truncatedSubspaces_iff_quotient hr, truncatedSubspaces_bot, isTransversal_iff]
  exact ⟨fun h _ ⟨Fbar, hFbar, hC⟩ ↦ hC ▸ h Fbar hFbar,
    fun h Fbar hFbar ↦ h ((Fbar : Set (V ⧸ S)) \ {0}) ⟨Fbar, hFbar, rfl⟩⟩

end QuotientReduction

/-! ### Step 2: Projectivization and Reduction to Blocking Sets -/

section ProjectivizationStep

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The projective point set in `ℙ K (V ⧸ S)` induced by `{v ∈ T | S.mkQ v ≠ 0}`. -/
def transversalProjSet (S : Submodule K V) (T : Set V) : Set (ℙ K (V ⧸ S)) :=
  {p : ℙ K (V ⧸ S) | ∃ v ∈ T, ∃ hv : S.mkQ v ≠ 0, Projectivization.mk K (S.mkQ v) hv = p}

/-- Definitional unfolding of `transversalProjSet`. -/
theorem transversalProjSet_def (S : Submodule K V) (T : Set V) :
    transversalProjSet S T = {p : ℙ K (V ⧸ S) |
      ∃ v ∈ T, ∃ hv : S.mkQ v ≠ 0, Projectivization.mk K (S.mkQ v) hv = p} := by rfl

/-- Membership criterion for `transversalProjSet`. -/
@[simp, grind =]
theorem mem_transversalProjSet_iff {S : Submodule K V} {T : Set V} {p : ℙ K (V ⧸ S)} :
    p ∈ transversalProjSet S T ↔
      ∃ v ∈ T, ∃ hv : S.mkQ v ≠ 0, Projectivization.mk K (S.mkQ v) hv = p := Iff.rfl

/-- Any vector `v ∈ T` with `S.mkQ v ≠ 0` maps into `transversalProjSet S T`. -/
theorem mk_mkQ_mem_transversalProjSet {S : Submodule K V} {T : Set V} {v : V} (hvT : v ∈ T)
    (hv0 : S.mkQ v ≠ 0) : Projectivization.mk K (S.mkQ v) hv0 ∈ transversalProjSet S T :=
  ⟨v, hvT, hv0, rfl⟩

/-- Monotonicity of `transversalProjSet` in `T`. -/
theorem transversalProjSet_mono (S : Submodule K V) {T₁ T₂ : Set V} (h : T₁ ⊆ T₂) :
    transversalProjSet S T₁ ⊆ transversalProjSet S T₂ :=
  fun _ ⟨v, hvT, hv0, hp⟩ ↦ ⟨v, h hvT, hv0, hp⟩

/-- For any finite set `T : Set V`, `(transversalProjSet S T).ncard ≤ T.ncard`. -/
theorem ncard_transversalProjSet_le (S : Submodule K V) {T : Set V} (hT : T.Finite) :
    (transversalProjSet S T).ncard ≤ T.ncard := by
  let Aset : Set V := {v : V | v ∈ T ∧ S.mkQ v ≠ 0}
  have hAsub : Aset ⊆ T := fun _ hv ↦ hv.1
  have hAf : Finite Aset := (hT.subset hAsub).to_subtype
  have hTf : Finite T := hT.to_subtype
  let f : Aset → transversalProjSet S T :=
    fun x ↦ ⟨Projectivization.mk K (S.mkQ x.1) x.2.2, ⟨x.1, x.2.1, x.2.2, rfl⟩⟩
  let ι : Aset → T := fun x ↦ ⟨x.1, x.2.1⟩
  have hf : Function.Surjective f := by rintro ⟨p, v, hvT, hv0, rfl⟩; exact ⟨⟨v, hvT, hv0⟩, rfl⟩
  have hι : Function.Injective ι := fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : T ↦ (z : V)) hxy)
  rw [Set.ncard_def, Set.ncard_def]
  exact (Nat.card_le_card_of_surjective f hf).trans (Nat.card_le_card_of_injective ι hι)

/-- Over a finite division ring `K` and finite-dimensional `V`, every `T : Set V` satisfies
`(transversalProjSet S T).ncard ≤ T.ncard`. -/
theorem ncard_transversalProjSet_le_of_finite [Finite K] [FiniteDimensional K V]
    (S : Submodule K V) (T : Set V) : (transversalProjSet S T).ncard ≤ T.ncard := by
  have : Finite V := Module.finite_of_finite K
  exact ncard_transversalProjSet_le S (Set.toFinite T)

/-- Step 2 (Projectivization): for `Module.finrank K S < r` in finite-dimensional `V`, `T` is a
transversal of `truncatedSubspaces K S r` iff `transversalProjSet S T` is a projective
`(r - Module.finrank K S)`-blocking set in `ℙ K (V ⧸ S)`. -/
theorem isTransversal_truncatedSubspaces_iff_isBlockingSet [FiniteDimensional K V]
    {S : Submodule K V} {r : ℕ} (hr : Module.finrank K S < r) (T : Set V) :
    IsTransversal (truncatedSubspaces K S r) T ↔
      Projectivization.IsBlockingSet (r - Module.finrank K S) (transversalProjSet S T) := by
  rw [isTransversal_truncatedSubspaces_iff_quotient hr.le, Projectivization.isBlockingSet_iff]
  constructor
  · intro h P hPdim
    obtain ⟨w, ⟨v, ⟨hvT, _⟩, rfl⟩, hwP, hw0⟩ := h P.submodule hPdim
    have hv0 : S.mkQ v ≠ 0 := by simpa only [Set.mem_singleton_iff] using hw0
    exact ⟨Projectivization.mk K (S.mkQ v) hv0,
      (Projectivization.Subspace.mem_submodule_iff P hv0).mp hwP,
      mk_mkQ_mem_transversalProjSet hvT hv0⟩
  · intro h Fbar hFbar
    obtain ⟨p, hpF, hpT⟩ := h Fbar.projectivization
      (by rwa [Projectivization.Subspace.submodule.apply_symm_apply])
    obtain ⟨v, hvT, hv0, rfl⟩ := mem_transversalProjSet_iff.mp hpT
    exact ⟨S.mkQ v, ⟨v, ⟨hvT, fun hvS ↦ hv0 ((Submodule.Quotient.mk_eq_zero S).mpr hvS)⟩, rfl⟩,
      (Submodule.mk_mem_projectivization_iff Fbar hv0).mp hpF, hv0⟩

end ProjectivizationStep

/-! ### Step 3: Bose–Burton Lower Bound -/

section BoseBurtonStep

-- Explicit evaluation `Projectivization.qSum 2 k = 2 ^ k - 1`.
private lemma qSum_two (k : ℕ) : Projectivization.qSum 2 k = 2 ^ k - 1 := by
  simpa using Projectivization.mul_sub_one_qSum 2 k (by decide)

/-- Step 3 (Bose–Burton application over finite fields): for `Module.finrank K S < r ≤
Module.finrank K V`, every transversal `T` of `truncatedSubspaces K S r` satisfies
`Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) ≤ T.ncard`. -/
theorem qSum_le_ncard_of_isTransversal {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {S : Submodule K V} {r : ℕ}
    (hSr : Module.finrank K S < r) (hrV : r ≤ Module.finrank K V) {T : Set V}
    (hT : IsTransversal (truncatedSubspaces K S r) T) :
    Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) ≤ T.ncard := by
  have hB := (isTransversal_truncatedSubspaces_iff_isBlockingSet hSr T).mp hT
  have hquot := Submodule.finrank_quotient_add_finrank S
  have hbb := Projectivization.bose_burton_card_le (by omega) (by omega) hB
  rw [show Module.finrank K (V ⧸ S) - (r - Module.finrank K S) + 1 =
    Module.finrank K V - r + 1 by omega] at hbb
  exact hbb.trans (ncard_transversalProjSet_le_of_finite S T)

/-- Step 3 binary specialization (`K = ZMod 2`): every transversal `T` of
`truncatedSubspaces (ZMod 2) S r` satisfies `2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 ≤
T.ncard`. -/
theorem pow_sub_one_le_ncard_of_isTransversal {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {S : Submodule (ZMod 2) V} {r : ℕ}
    (hSr : Module.finrank (ZMod 2) S < r) (hrV : r ≤ Module.finrank (ZMod 2) V) {T : Set V}
    (hT : IsTransversal (truncatedSubspaces (ZMod 2) S r) T) :
    2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 ≤ T.ncard := by
  have h := qSum_le_ncard_of_isTransversal hSr hrV hT; rwa [Nat.card_zmod, qSum_two] at h

end BoseBurtonStep

/-! ### Step 4: Lifting to `V`, Optimal Transversals, and Remark 3 -/

section LiftingGeneral

private lemma exists_submodule_finrank_eq {K W : Type*} [DivisionRing K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {d : ℕ} (hd : d ≤ Module.finrank K W) :
    ∃ U : Submodule K W, Module.finrank K U = d := by
  let b := Module.finBasis K W
  have hli : LinearIndependent K (fun i : Fin d ↦ b (Fin.castLE hd i)) :=
    b.linearIndependent.comp _ (Fin.castLE_injective hd)
  exact ⟨Submodule.span K (Set.range fun i : Fin d ↦ b (Fin.castLE hd i)),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Every quotient subspace `U' : Submodule K (V ⧸ S)` lifts to `U ≤ V` disjoint from `S` with
`U.map S.mkQ = U'` and `Module.finrank K U = Module.finrank K U'`. -/
theorem exists_submodule_map_mkQ_eq_and_inf_eq_bot (S : Submodule K V)
    (U' : Submodule K (V ⧸ S)) :
    ∃ U : Submodule K V,
      U.map S.mkQ = U' ∧ U ⊓ S = ⊥ ∧ Module.finrank K U = Module.finrank K U' := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  let e : (V ⧸ S) ≃ₗ[K] C := S.quotientEquivOfIsCompl C hC
  let U : Submodule K V := (U'.map (e : (V ⧸ S) →ₗ[K] C)).map C.subtype
  refine ⟨U, ?_, ?_, ?_⟩
  · have he : S.mkQ.comp C.subtype = (e.symm : C →ₗ[K] V ⧸ S) :=
      (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hC).symm
    have hid : (e.symm : C →ₗ[K] V ⧸ S).comp (e : (V ⧸ S) →ₗ[K] C) = LinearMap.id := by
      ext x; simp
    dsimp only [U]; rw [← Submodule.map_comp, he, ← Submodule.map_comp, hid, Submodule.map_id]
  · rw [eq_bot_iff]
    exact (inf_le_inf_right S (Submodule.map_subtype_le C _)).trans hC.disjoint.symm.le_bot
  · dsimp only [U]; rw [Submodule.finrank_map_subtype_eq, e.finrank_map_eq]

/-- For `d ≤ Module.finrank K V - Module.finrank K S`, there exists a `d`-dimensional subspace
`U ≤ V` with `U ⊓ S = ⊥`. -/
theorem exists_submodule_finrank_eq_and_inf_eq_bot [FiniteDimensional K V] (S : Submodule K V)
    {d : ℕ} (hd : d ≤ Module.finrank K V - Module.finrank K S) :
    ∃ U : Submodule K V, Module.finrank K U = d ∧ U ⊓ S = ⊥ := by
  have hquot := Submodule.finrank_quotient_add_finrank S
  obtain ⟨U', hU'⟩ := exists_submodule_finrank_eq (K := K) (W := V ⧸ S) (d := d) (by omega)
  obtain ⟨U, _, hUS, hUdim⟩ := exists_submodule_map_mkQ_eq_and_inf_eq_bot S U'
  exact ⟨U, hUdim.trans hU', hUS⟩

/-- When `U ⊓ S = ⊥`, `S.mkQ` preserves the dimension of `U`. -/
theorem finrank_map_mkQ_of_inf_eq_bot {S U : Submodule K V} (hUS : U ⊓ S = ⊥) :
    Module.finrank K (U.map S.mkQ) = Module.finrank K U := by
  let f : U →ₗ[K] V ⧸ S := S.mkQ.comp U.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨u, huU⟩ hu0
    have hubot : u ∈ U ⊓ S :=
      ⟨huU, by simpa [f, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hu0⟩
    rw [hUS, Submodule.mem_bot] at hubot; exact Subtype.ext hubot
  rw [← (by rw [LinearMap.range_comp, Submodule.range_subtype] : LinearMap.range f = U.map S.mkQ)]
  exact LinearMap.finrank_range_of_inj hinj

/-- For any `U ≤ V`, `transversalProjSet S ((U : Set V) \ {0})` equals
`(U.map S.mkQ).projectivization`. -/
theorem transversalProjSet_sdiff_singleton (S U : Submodule K V) :
    transversalProjSet S ((U : Set V) \ {0}) =
      ((U.map S.mkQ).projectivization : Set (ℙ K (V ⧸ S))) := by
  ext p
  simp only [mem_transversalProjSet_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨v, ⟨hvU, _⟩, hv0, hv⟩ ↦
    hv ▸ (Submodule.mk_mem_projectivization_iff (U.map S.mkQ) hv0).mpr
      (Submodule.mem_map_of_mem hvU), fun hp ↦ ?_⟩
  induction p using Projectivization.ind with | h w hw0 =>
  obtain ⟨u, huU, rfl⟩ := Submodule.mem_map.mp
    ((Submodule.mk_mem_projectivization_iff (U.map S.mkQ) hw0).mp hp)
  exact ⟨u, ⟨huU, by rintro rfl; exact hw0 (map_zero S.mkQ)⟩, hw0, rfl⟩

private lemma isTransversal_of_transversalProjSet_eq_subspace [FiniteDimensional K V]
    {S : Submodule K V} {r : ℕ} (hSr : Module.finrank K S < r) (hrV : r ≤ Module.finrank K V)
    {U' : Submodule K (V ⧸ S)} (hU' : Module.finrank K U' = Module.finrank K V - r + 1)
    {T : Set V}
    (hproj : transversalProjSet S T = (U'.projectivization : Set (ℙ K (V ⧸ S)))) :
    IsTransversal (truncatedSubspaces K S r) T := by
  have hquot := Submodule.finrank_quotient_add_finrank S
  have hblock : Projectivization.IsBlockingSet (r - Module.finrank K S)
      (U'.projectivization : Set (ℙ K (V ⧸ S))) := by
    apply Projectivization.isBlockingSet_subspace_of_le
    rw [Projectivization.Subspace.submodule.apply_symm_apply, hU']; omega
  rwa [isTransversal_truncatedSubspaces_iff_isBlockingSet hSr, hproj]

end LiftingGeneral

section LiftingFiniteField

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a general finite field `K`, any subspace `U' ≤ V ⧸ S` of dimension `m - r + 1` lifts via
any section choosing one representative per projective point of `U'` to a minimal transversal of
`truncatedSubspaces K S r` of size `Projectivization.qSum (Nat.card K) (m - r + 1)`. -/
theorem lift_quotient_subspace_to_transversal {S : Submodule K V} {r : ℕ}
    (hSr : Module.finrank K S < r) (hrV : r ≤ Module.finrank K V)
    {U' : Submodule K (V ⧸ S)} (hU' : Module.finrank K U' = Module.finrank K V - r + 1)
    (σ : U'.projectivization → V)
    (hσ : ∀ p, ∃ hv : S.mkQ (σ p) ≠ 0, Projectivization.mk K (S.mkQ (σ p)) hv = p.1) :
    IsTransversal (truncatedSubspaces K S r) (Set.range σ) ∧
      IsMinimalTransversal (truncatedSubspaces K S r) (Set.range σ) ∧
      (Set.range σ).ncard = Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) := by
  have : Finite V := Module.finite_of_finite K
  have : Finite (V ⧸ S) := Module.finite_of_finite K
  have hproj :
      transversalProjSet S (Set.range σ) = (U'.projectivization : Set (ℙ K (V ⧸ S))) := by
    ext q; simp only [mem_transversalProjSet_iff, Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨v, ⟨p, rfl⟩, hv, rfl⟩; obtain ⟨_, hmk⟩ := hσ p
      exact (show Projectivization.mk K (S.mkQ (σ p)) hv = p.1 from hmk) ▸ p.2
    · intro hq; obtain ⟨hv, hmk⟩ := hσ ⟨q, hq⟩; exact ⟨σ ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, hv, hmk⟩
  have hT := isTransversal_of_transversalProjSet_eq_subspace hSr hrV hU' hproj
  have hinj : Function.Injective σ := fun p₁ p₂ heq ↦ by
    obtain ⟨hv₁, hmk₁⟩ := hσ p₁; obtain ⟨hv₂, hmk₂⟩ := hσ p₂
    apply Subtype.ext; rw [← hmk₁, ← hmk₂]
    exact (Projectivization.mk_eq_mk_iff' K _ _ hv₁ hv₂).mpr
      ⟨1, by rw [one_smul, congrArg S.mkQ heq]⟩
  have hcard :
      (Set.range σ).ncard = Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) := by
    have : Finite U'.projectivization := Subtype.finite
    have hUcard : Nat.card U'.projectivization =
        (U'.projectivization : Set (ℙ K (V ⧸ S))).ncard := (Set.ncard_def _).symm
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, hUcard,
      Projectivization.ncard_subspace_eq_qSum, Projectivization.Subspace.submodule.apply_symm_apply,
      hU']
  exact ⟨hT, isMinimalTransversal_of_ncard_le (Set.toFinite _) hT fun T' _ hT' ↦
    hcard ▸ qSum_le_ncard_of_isTransversal hSr hrV hT', hcard⟩

/-- Given `U ≤ V` with `Module.finrank K U = Module.finrank K V - r + 1` and `U ⊓ S = ⊥`,
picking one representative per projective point of `U` yields a minimal transversal
`T ⊆ (U : Set V) \ {0}` of cardinality `Projectivization.qSum (Nat.card K) (m - r + 1)`. -/
theorem exists_subset_subspace_optimal_transversal {S U : Submodule K V} {r : ℕ}
    (hSr : Module.finrank K S < r) (hrV : r ≤ Module.finrank K V)
    (hUdim : Module.finrank K U = Module.finrank K V - r + 1) (hUS : U ⊓ S = ⊥) :
    ∃ T : Set V, T ⊆ (U : Set V) \ {0} ∧ IsTransversal (truncatedSubspaces K S r) T ∧
      IsMinimalTransversal (truncatedSubspaces K S r) T ∧
      T.ncard = Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) := by
  have : Finite V := Module.finite_of_finite K
  let T : Set V := Set.range (fun p : ℙ K U ↦ (p.rep : V))
  have hsub : T ⊆ (U : Set V) \ {0} := by
    rintro v ⟨p, rfl⟩; exact ⟨p.rep.2, fun h0 ↦ p.rep_ne_zero (Subtype.ext h0)⟩
  have hproj :
      transversalProjSet S T = ((U.map S.mkQ).projectivization : Set (ℙ K (V ⧸ S))) := by
    ext q; simp only [mem_transversalProjSet_iff, Set.mem_range, SetLike.mem_coe, T]
    constructor
    · rintro ⟨v, ⟨p, rfl⟩, hv0, rfl⟩
      exact (Submodule.mk_mem_projectivization_iff (U.map S.mkQ) hv0).mpr
        (Submodule.mem_map_of_mem p.rep.2)
    · intro hq; induction q using Projectivization.ind with | h w hw0 =>
      obtain ⟨u, huU, rfl⟩ := Submodule.mem_map.mp
        ((Submodule.mk_mem_projectivization_iff (U.map S.mkQ) hw0).mp hq)
      have hu0 : (⟨u, huU⟩ : U) ≠ 0 :=
        fun h ↦ hw0 (by rw [show u = 0 from congrArg Subtype.val h, map_zero])
      let p : ℙ K U := Projectivization.mk K ⟨u, huU⟩ hu0
      have hpv : S.mkQ (p.rep : V) ≠ 0 := fun h0 ↦ p.rep_ne_zero <| Subtype.ext <| by
        have hbot : (p.rep : V) ∈ U ⊓ S := ⟨p.rep.2, (Submodule.Quotient.mk_eq_zero S).mp h0⟩
        rwa [hUS, Submodule.mem_bot] at hbot
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ p.rep_ne_zero hu0).mp p.mk_rep
      exact ⟨(p.rep : V), ⟨p, rfl⟩, hpv, (Projectivization.mk_eq_mk_iff' K _ _ hpv hw0).mpr
        ⟨c, by rw [← map_smul]; exact congrArg (fun x : U ↦ S.mkQ (x : V)) hc⟩⟩
  have hT := isTransversal_of_transversalProjSet_eq_subspace hSr hrV
    (by rw [finrank_map_mkQ_of_inf_eq_bot hUS, hUdim]) hproj
  have hinj : Function.Injective (fun p : ℙ K U ↦ (p.rep : V)) := fun p₁ p₂ heq ↦ by
    rw [← p₁.mk_rep, ← p₂.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by rw [one_smul, Subtype.ext heq]⟩
  have hcard : T.ncard = Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) := by
    have : Finite (ℙ K U) := inferInstance
    rw [show T = (fun p : ℙ K U ↦ (p.rep : V)) '' Set.univ from Set.image_univ.symm,
      Set.ncard_image_of_injective _ hinj, Projectivization.ncard_univ_eq_qSum, hUdim]
  exact ⟨T, hsub, hT, isMinimalTransversal_of_ncard_le (Set.toFinite T) hT fun T' _ hT' ↦
    hcard ▸ qSum_le_ncard_of_isTransversal hSr hrV hT', hcard⟩

/-- Remark 3(iii) existence of optimal transversals over finite fields: there exists a minimal
transversal of `truncatedSubspaces K S r` of size
`Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1)`. -/
theorem exists_optimal_transversal {S : Submodule K V} {r : ℕ}
    (hSr : Module.finrank K S < r) (hrV : r ≤ Module.finrank K V) :
    ∃ T : Set V, IsTransversal (truncatedSubspaces K S r) T ∧
      IsMinimalTransversal (truncatedSubspaces K S r) T ∧
      T.ncard = Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) := by
  obtain ⟨U, hUdim, hUS⟩ :=
    exists_submodule_finrank_eq_and_inf_eq_bot S (d := Module.finrank K V - r + 1) (by omega)
  obtain ⟨T, _, hT, hmin, hcard⟩ := exists_subset_subspace_optimal_transversal hSr hrV hUdim hUS
  exact ⟨T, hT, hmin, hcard⟩

/-- Exact `transversalNumber` over any finite field `K`:
`transversalNumber (truncatedSubspaces K S r) =
Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1)`. -/
theorem transversalNumber_truncatedSubspaces {S : Submodule K V} {r : ℕ}
    (hSr : Module.finrank K S < r) (hrV : r ≤ Module.finrank K V) :
    transversalNumber (truncatedSubspaces K S r) =
      Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) := by
  have : Finite V := Module.finite_of_finite K
  obtain ⟨T₀, hT₀, _, hcard⟩ := exists_optimal_transversal hSr hrV
  exact le_antisymm (hcard ▸ transversalNumber_le_ncard (Set.toFinite T₀) hT₀)
    (le_transversalNumber ⟨T₀, Set.toFinite T₀, hT₀⟩ fun T _ hT ↦
      qSum_le_ncard_of_isTransversal hSr hrV hT)

/-- Exact `sInf` transversal number over any finite field `K` (Remark 3(iii)). -/
theorem sInf_ncard_isTransversal_truncatedSubspaces {S : Submodule K V} {r : ℕ}
    (hSr : Module.finrank K S < r) (hrV : r ≤ Module.finrank K V) :
    sInf {n : ℕ | ∃ T : Set V, IsTransversal (truncatedSubspaces K S r) T ∧ T.ncard = n} =
      Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) := by
  have : Finite V := Module.finite_of_finite K
  rw [← transversalNumber_eq_sInf_of_finite]; exact transversalNumber_truncatedSubspaces hSr hrV

end LiftingFiniteField

section BinaryOptimalTransversal

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

private lemma mk_eq_mk_iff_eq_zmod_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {x y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    Projectivization.mk (ZMod 2) x hx = Projectivization.mk (ZMod 2) y hy ↔ x = y := by
  rw [Projectivization.mk_eq_mk_iff' (ZMod 2) x y hx hy]
  have hc01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by rw [one_smul, h]⟩⟩
  rcases hc01 c with rfl | rfl
  · exfalso; rw [zero_smul] at hc; exact hx hc.symm
  · simpa using hc.symm

/-- Over `ZMod 2`, every subspace `U ≤ V` with `Module.finrank (ZMod 2) U = Module.finrank
(ZMod 2) V - r + 1` and `U ⊓ S = ⊥` yields a minimal transversal `(U : Set V) \ {0}` of size
`2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1`. -/
theorem isTransversal_sdiff_singleton_of_finrank_eq_of_inf_eq_bot {S U : Submodule (ZMod 2) V}
    {r : ℕ} (hSr : Module.finrank (ZMod 2) S < r) (hrV : r ≤ Module.finrank (ZMod 2) V)
    (hUdim : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V - r + 1) (hUS : U ⊓ S = ⊥) :
    IsTransversal (truncatedSubspaces (ZMod 2) S r) ((U : Set V) \ {0}) ∧
      IsMinimalTransversal (truncatedSubspaces (ZMod 2) S r) ((U : Set V) \ {0}) ∧
      ((U : Set V) \ {0}).ncard = 2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 := by
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have hT := isTransversal_of_transversalProjSet_eq_subspace hSr hrV
    (by rw [finrank_map_mkQ_of_inf_eq_bot hUS, hUdim]) (transversalProjSet_sdiff_singleton S U)
  have hcard : ((U : Set V) \ {0}).ncard = 2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr U.zero_mem) (Set.toFinite _),
      Set.ncard_singleton, ncard_submodule_eq_pow, Nat.card_zmod, hUdim]
  exact ⟨hT, isMinimalTransversal_of_ncard_le (Set.toFinite _) hT fun T' _ hT' ↦
    hcard ▸ pow_sub_one_le_ncard_of_isTransversal hSr hrV hT', hcard⟩

/-- Over `ZMod 2`, any `(m - r + 1)`-dimensional quotient subspace `U' ≤ V ⧸ S` and any section
`σ` picking one representative in `V` per nonzero coset in `U'` yields a minimal transversal
`Set.range σ` of cardinality `2 ^ (m - r + 1) - 1`. -/
theorem lift_quotient_subspace_coset_reps_zmod_two {S : Submodule (ZMod 2) V} {r : ℕ}
    (hSr : Module.finrank (ZMod 2) S < r) (hrV : r ≤ Module.finrank (ZMod 2) V)
    {U' : Submodule (ZMod 2) (V ⧸ S)}
    (hU' : Module.finrank (ZMod 2) U' = Module.finrank (ZMod 2) V - r + 1)
    (σ : {w : V ⧸ S // w ∈ U' ∧ w ≠ 0} → V) (hσ : ∀ w, S.mkQ (σ w) = w.1) :
    IsTransversal (truncatedSubspaces (ZMod 2) S r) (Set.range σ) ∧
      IsMinimalTransversal (truncatedSubspaces (ZMod 2) S r) (Set.range σ) ∧
      (Set.range σ).ncard = 2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 := by
  let e : U'.projectivization → {w : V ⧸ S // w ∈ U' ∧ w ≠ 0} := fun p ↦ ⟨p.1.rep,
    (Submodule.mk_mem_projectivization_iff U' p.1.rep_ne_zero).mp (p.1.mk_rep.symm ▸ p.2),
    p.1.rep_ne_zero⟩
  have he_surj : Function.Surjective e := fun ⟨w, hwU, hw0⟩ ↦
    ⟨⟨Projectivization.mk (ZMod 2) w hw0,
      (Submodule.mk_mem_projectivization_iff U' hw0).mpr hwU⟩,
      Subtype.ext ((mk_eq_mk_iff_eq_zmod_two _ hw0).mp (Projectivization.mk_rep _))⟩
  let σ' : U'.projectivization → V := σ ∘ e
  have hσ' : ∀ p, ∃ hv : S.mkQ (σ' p) ≠ 0, Projectivization.mk (ZMod 2) (S.mkQ (σ' p)) hv = p.1 :=
    fun p ↦ ⟨(hσ (e p)).symm ▸ (e p).2.2, by
      rw [← p.1.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' (ZMod 2) _ _ _ p.1.rep_ne_zero).mpr
        ⟨1, by rw [one_smul]; exact (hσ (e p)).symm⟩⟩
  obtain ⟨hT, hmin, hcard⟩ := lift_quotient_subspace_to_transversal hSr hrV hU' σ' hσ'
  rw [show Set.range σ' = Set.range σ by rw [Set.range_comp, he_surj.range_eq, Set.image_univ]]
    at hT hmin hcard
  rw [Nat.card_zmod, qSum_two] at hcard; exact ⟨hT, hmin, hcard⟩

/-- Existence of a complementary subspace `U` realizing an optimal transversal `(U : Set V) \ {0}`
over `ZMod 2`. -/
theorem exists_subspace_optimal_transversal_zmod_two {S : Submodule (ZMod 2) V} {r : ℕ}
    (hSr : Module.finrank (ZMod 2) S < r) (hrV : r ≤ Module.finrank (ZMod 2) V) :
    ∃ U : Submodule (ZMod 2) V,
      Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V - r + 1 ∧ U ⊓ S = ⊥ ∧
      IsMinimalTransversal (truncatedSubspaces (ZMod 2) S r) ((U : Set V) \ {0}) ∧
      ((U : Set V) \ {0}).ncard = 2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 := by
  obtain ⟨U, hUdim, hUS⟩ :=
    exists_submodule_finrank_eq_and_inf_eq_bot S (d := Module.finrank (ZMod 2) V - r + 1) (by omega)
  obtain ⟨_, hmin, hcard⟩ :=
    isTransversal_sdiff_singleton_of_finrank_eq_of_inf_eq_bot hSr hrV hUdim hUS
  exact ⟨U, hUdim, hUS, hmin, hcard⟩

/-- Exact `transversalNumber` over `ZMod 2`. -/
theorem transversalNumber_truncatedSubspaces_zmod_two {S : Submodule (ZMod 2) V} {r : ℕ}
    (hSr : Module.finrank (ZMod 2) S < r) (hrV : r ≤ Module.finrank (ZMod 2) V) :
    transversalNumber (truncatedSubspaces (ZMod 2) S r) =
      2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 := by
  have h := transversalNumber_truncatedSubspaces hSr hrV; rwa [Nat.card_zmod, qSum_two] at h

/-- Exact `sInf` transversal number over `ZMod 2`. -/
theorem sInf_ncard_isTransversal_truncatedSubspaces_zmod_two {S : Submodule (ZMod 2) V} {r : ℕ}
    (hSr : Module.finrank (ZMod 2) S < r) (hrV : r ≤ Module.finrank (ZMod 2) V) :
    sInf {n : ℕ |
        ∃ T : Set V, IsTransversal (truncatedSubspaces (ZMod 2) S r) T ∧ T.ncard = n} =
      2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 := by
  have h := sInf_ncard_isTransversal_truncatedSubspaces hSr hrV; rwa [Nat.card_zmod, qSum_two] at h

/-- **Theorem 8 (Optimal Transversal / Blocking Set for Truncated `r`-Flats)**: for
`S : Submodule (ZMod 2) V`
with `Module.finrank (ZMod 2) S < r ≤ Module.finrank (ZMod 2) V`, the transversal number of
`truncatedSubspaces (ZMod 2) S r` equals `2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1`, attained
by `(U : Set V) \ {0}` for an existing `(Module.finrank (ZMod 2) V - r + 1)`-subspace `U`
disjoint from `S`. -/
theorem optimal_transversal {S : Submodule (ZMod 2) V} {r : ℕ}
    (hSr : Module.finrank (ZMod 2) S < r) (hrV : r ≤ Module.finrank (ZMod 2) V) :
    transversalNumber (truncatedSubspaces (ZMod 2) S r) =
        2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 ∧
      sInf {n : ℕ |
          ∃ T : Set V, IsTransversal (truncatedSubspaces (ZMod 2) S r) T ∧ T.ncard = n} =
        2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 ∧
      ∃ U : Submodule (ZMod 2) V,
        Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V - r + 1 ∧ U ⊓ S = ⊥ ∧
        IsMinimalTransversal (truncatedSubspaces (ZMod 2) S r) ((U : Set V) \ {0}) ∧
        ((U : Set V) \ {0}).ncard = 2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 :=
  ⟨transversalNumber_truncatedSubspaces_zmod_two hSr hrV,
    sInf_ncard_isTransversal_truncatedSubspaces_zmod_two hSr hrV,
    exists_subspace_optimal_transversal_zmod_two hSr hrV⟩

end BinaryOptimalTransversal

section Remarks

/-- Remark 3(i) over finite fields: the transversal number of `truncatedSubspaces K S r` is
independent of `S` and its dimension provided `Module.finrank K S < r`. -/
theorem transversalNumber_truncatedSubspaces_eq_of_lt {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {S₁ S₂ : Submodule K V} {r : ℕ}
    (hS₁ : Module.finrank K S₁ < r) (hS₂ : Module.finrank K S₂ < r)
    (hrV : r ≤ Module.finrank K V) :
    transversalNumber (truncatedSubspaces K S₁ r) =
      transversalNumber (truncatedSubspaces K S₂ r) := by
  rw [transversalNumber_truncatedSubspaces hS₁ hrV, transversalNumber_truncatedSubspaces hS₂ hrV]

/-- Remark 3(i) comparison with `S = ⊥`. -/
theorem transversalNumber_truncatedSubspaces_eq_bot {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {S : Submodule K V} {r : ℕ}
    (hSr : Module.finrank K S < r) (hrV : r ≤ Module.finrank K V) :
    transversalNumber (truncatedSubspaces K S r) =
      transversalNumber (truncatedSubspaces K (⊥ : Submodule K V) r) :=
  transversalNumber_truncatedSubspaces_eq_of_lt hSr (by rw [finrank_bot]; omega) hrV

/-- Remark 3(ii) over finite fields: at `S = ⊥`, the transversal number of punctured `r`-subspaces
equals `Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1)`. -/
theorem transversalNumber_truncatedSubspaces_bot {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {r : ℕ} (hr : 1 ≤ r)
    (hrV : r ≤ Module.finrank K V) :
    transversalNumber (truncatedSubspaces K (⊥ : Submodule K V) r) =
      Projectivization.qSum (Nat.card K) (Module.finrank K V - r + 1) :=
  transversalNumber_truncatedSubspaces (by rw [finrank_bot]; exact hr) hrV

/-- Remark 3(ii) blocking-set equivalence at `S = ⊥`: `T` meets every punctured `r`-subspace
`F \ {0}` iff `transversalProjSet ⊥ T` is a projective `r`-blocking set in `ℙ K (V ⧸ ⊥)`. -/
theorem isTransversal_truncatedSubspaces_bot_iff_isBlockingSet {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {r : ℕ} (hr : 1 ≤ r) (T : Set V) :
    IsTransversal (truncatedSubspaces K (⊥ : Submodule K V) r) T ↔
      Projectivization.IsBlockingSet r (transversalProjSet (⊥ : Submodule K V) T) := by
  have h := isTransversal_truncatedSubspaces_iff_isBlockingSet
    (S := (⊥ : Submodule K V)) (by rw [finrank_bot]; exact hr) T
  simpa [finrank_bot] using h

/-- Remark 3(i) over `ZMod 2`: the transversal number of `truncatedSubspaces (ZMod 2) S r` is
independent of `S` and its dimension `ℓ = Module.finrank (ZMod 2) S < r`. -/
theorem transversalNumber_truncatedSubspaces_zmod_two_eq_of_lt {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {S₁ S₂ : Submodule (ZMod 2) V} {r : ℕ}
    (hS₁ : Module.finrank (ZMod 2) S₁ < r) (hS₂ : Module.finrank (ZMod 2) S₂ < r)
    (hrV : r ≤ Module.finrank (ZMod 2) V) :
    transversalNumber (truncatedSubspaces (ZMod 2) S₁ r) =
      transversalNumber (truncatedSubspaces (ZMod 2) S₂ r) :=
  transversalNumber_truncatedSubspaces_eq_of_lt hS₁ hS₂ hrV

/-- Remark 3(ii) over `ZMod 2`: at `S = ⊥`, the transversal number for blocking all punctured
`r`-subspaces `F \ {0}` equals `2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1`. -/
theorem transversalNumber_truncatedSubspaces_bot_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {r : ℕ} (hr : 1 ≤ r)
    (hrV : r ≤ Module.finrank (ZMod 2) V) :
    transversalNumber (truncatedSubspaces (ZMod 2) (⊥ : Submodule (ZMod 2) V) r) =
      2 ^ (Module.finrank (ZMod 2) V - r + 1) - 1 :=
  transversalNumber_truncatedSubspaces_zmod_two (by rw [finrank_bot]; exact hr) hrV

end Remarks

/-! ### Binary Vector Space Specialization (`Fin m → ZMod 2`) -/

section FinZModTwo

/-- Lower bound on `Fin m → ZMod 2` for `Module.finrank (ZMod 2) S < r ≤ m`. -/
theorem pow_sub_one_le_ncard_of_isTransversal_fin {m r : ℕ}
    {S : Submodule (ZMod 2) (Fin m → ZMod 2)} (hSr : Module.finrank (ZMod 2) S < r)
    (hrm : r ≤ m) {T : Set (Fin m → ZMod 2)}
    (hT : IsTransversal (truncatedSubspaces (ZMod 2) S r) T) : 2 ^ (m - r + 1) - 1 ≤ T.ncard := by
  simpa [Module.finrank_fin_fun] using
    pow_sub_one_le_ncard_of_isTransversal hSr (by simpa [Module.finrank_fin_fun] using hrm) hT

/-- Complementary-subspace minimal transversal on `Fin m → ZMod 2`. -/
theorem isTransversal_sdiff_singleton_of_finrank_eq_of_inf_eq_bot_fin {m r : ℕ}
    {S U : Submodule (ZMod 2) (Fin m → ZMod 2)} (hSr : Module.finrank (ZMod 2) S < r)
    (hrm : r ≤ m) (hUdim : Module.finrank (ZMod 2) U = m - r + 1) (hUS : U ⊓ S = ⊥) :
    IsTransversal (truncatedSubspaces (ZMod 2) S r) ((U : Set (Fin m → ZMod 2)) \ {0}) ∧
      IsMinimalTransversal (truncatedSubspaces (ZMod 2) S r)
        ((U : Set (Fin m → ZMod 2)) \ {0}) ∧
      ((U : Set (Fin m → ZMod 2)) \ {0}).ncard = 2 ^ (m - r + 1) - 1 := by
  simpa [Module.finrank_fin_fun] using isTransversal_sdiff_singleton_of_finrank_eq_of_inf_eq_bot
    hSr (by simpa [Module.finrank_fin_fun] using hrm)
    (by simpa [Module.finrank_fin_fun] using hUdim) hUS

/-- Exact `transversalNumber` on `Fin m → ZMod 2`. -/
theorem transversalNumber_truncatedSubspaces_fin {m r : ℕ}
    (S : Submodule (ZMod 2) (Fin m → ZMod 2)) (hSr : Module.finrank (ZMod 2) S < r)
    (hrm : r ≤ m) : transversalNumber (truncatedSubspaces (ZMod 2) S r) = 2 ^ (m - r + 1) - 1 := by
  simpa [Module.finrank_fin_fun] using
    transversalNumber_truncatedSubspaces_zmod_two hSr (by simpa [Module.finrank_fin_fun] using hrm)

/-- Exact `sInf` transversal number on `Fin m → ZMod 2`. -/
theorem sInf_ncard_isTransversal_truncatedSubspaces_fin {m r : ℕ}
    (S : Submodule (ZMod 2) (Fin m → ZMod 2)) (hSr : Module.finrank (ZMod 2) S < r)
    (hrm : r ≤ m) :
    sInf {n : ℕ | ∃ T : Set (Fin m → ZMod 2),
        IsTransversal (truncatedSubspaces (ZMod 2) S r) T ∧ T.ncard = n} =
      2 ^ (m - r + 1) - 1 := by
  simpa [Module.finrank_fin_fun] using sInf_ncard_isTransversal_truncatedSubspaces_zmod_two hSr
    (by simpa [Module.finrank_fin_fun] using hrm)

/-- **Theorem 8 on `Fin m → ZMod 2`**. -/
theorem optimal_transversal_fin {m r : ℕ} (S : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hSr : Module.finrank (ZMod 2) S < r) (hrm : r ≤ m) :
    transversalNumber (truncatedSubspaces (ZMod 2) S r) = 2 ^ (m - r + 1) - 1 ∧
      sInf {n : ℕ | ∃ T : Set (Fin m → ZMod 2),
          IsTransversal (truncatedSubspaces (ZMod 2) S r) T ∧ T.ncard = n} =
        2 ^ (m - r + 1) - 1 ∧
      ∃ U : Submodule (ZMod 2) (Fin m → ZMod 2),
        Module.finrank (ZMod 2) U = m - r + 1 ∧ U ⊓ S = ⊥ ∧
        IsMinimalTransversal (truncatedSubspaces (ZMod 2) S r)
          ((U : Set (Fin m → ZMod 2)) \ {0}) ∧
        ((U : Set (Fin m → ZMod 2)) \ {0}).ncard = 2 ^ (m - r + 1) - 1 := by
  simpa [Module.finrank_fin_fun] using
    optimal_transversal hSr (by simpa [Module.finrank_fin_fun] using hrm)

end FinZModTwo

end Papers.arxiv_2508_08736
