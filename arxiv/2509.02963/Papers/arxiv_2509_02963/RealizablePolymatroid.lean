module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Pokidkin,
   "Combinatorics behind discriminants of polynomial systems", arXiv:2509.02963,
   https://arxiv.org/abs/2509.02963.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02963.BKPartition
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import PaperLib.Topology.Sets.Constructible

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas
import PaperLib.AlgebraicGeometry.Variety.Constructible

/-!
# Realizable Polymatroids, Vector-Space Partitions, Quotients, and Discriminant Remarks

Formalization of Sections 6.1, 6.2, and 7 (`260213.tex`, ll. 1005–1164) of Vladislav Pokidkin,
*Combinatorics behind discriminants of polynomial systems* (`arXiv:2509.02963v2`, `260213.tex`
revision dated 2026-02-14), together with a joint intended-domain non-vacuity witness on
`Fin 3 → ℚ`.

## Main declarations

- **Section 6.1 — Partition of a vector space by a realizable polymatroid**:
  `isIndep_ofSubspaces_iff_exists_linearIndependent`,
  `ofDualSubspaces_eq_ofSubspaces_dualAnnihilator`,
  `ofSubspaces_eq_ofDualSubspaces_dualAnnihilator`, `ofDualSubspaces_isFlat_pointSet`,
  `dualSubspaceStratum`, `dualSubspaceStratum_def`, `mem_dualSubspaceStratum_iff`,
  `dualSubspaceStratum_pairwiseDisjoint`, `iUnion_dualSubspaceStratum_eq_univ`,
  `dualSubspaceStratum_nonempty_of_infinite`, `existsUnique_flat_mem_dualSubspaceStratum`,
  `eq_dualSubspaceStratum_of_partition`, `dualSubspaceStratum_isLocallyClosed`,
  `dualSubspaceStratum_isTopConstructible`, `dualSubspaceStratum_isConstructible`,
  `closure_dualSubspaceStratum_eq`, `dualSubspaceStratum_zariski_partition`.
- **Section 6.2 — Quotients and realizable contractions**:
  `ofSubspaces_restrict_contract_quotient`, `ofSubspaces_restrict_contract_quotient_general`,
  `ofSubspaces_contract_eq_quotient`, `ofSubspaces_contract_rk_eq_quotient`.
- **Section 7 — Discriminants of polynomial systems (recursive quotient steps)**:
  `BKPartition.step_ofSubspaces_eq_quotient`,
  `BKPartition.quotientSubspaces_step_isIrreducible`, `BKPartition.quotientSubspaces_step_isBK`.
- **Non-vacuity witness**:
  `joint_intended_domain_witness`.

## Source correspondence

Corresponds to `260213.tex` (ll. 1005–1164):
- Theorem 6.1 & dual-annihilator equivalence (`260213.tex`, ll. 1012–1031):
  `isIndep_ofSubspaces_iff_exists_linearIndependent`,
  `ofDualSubspaces_eq_ofSubspaces_dualAnnihilator`,
  `ofSubspaces_eq_ofDualSubspaces_dualAnnihilator`.
- Lemma 6.2 (`260213.tex`, l. 1035), Lemma 6.3 (`260213.tex`, l. 1046), and
  Proposition 6.4 (`260213.tex`, l. 1066):
  `ofDualSubspaces_isFlat_pointSet`, `dualSubspaceStratum`, `mem_dualSubspaceStratum_iff`,
  `dualSubspaceStratum_pairwiseDisjoint`, `iUnion_dualSubspaceStratum_eq_univ`,
  `dualSubspaceStratum_nonempty_of_infinite`, `existsUnique_flat_mem_dualSubspaceStratum`,
  `eq_dualSubspaceStratum_of_partition`, `dualSubspaceStratum_isLocallyClosed`,
  `dualSubspaceStratum_isTopConstructible`, `dualSubspaceStratum_isConstructible`,
  `closure_dualSubspaceStratum_eq`, `dualSubspaceStratum_zariski_partition`.
- Definition 6.5 & Proposition 6.6 (`260213.tex`, ll. 1089–1112):
  `ofSubspaces_restrict_contract_quotient`, `ofSubspaces_restrict_contract_quotient_general`,
  `ofSubspaces_contract_eq_quotient`, `ofSubspaces_contract_rk_eq_quotient`.
- Section 7 (`260213.tex`, ll. 1130–1164):
  prose remarks interpreting Theorem 1.12, Theorem 5.7 (`BKPartition`), Proposition 6.4
  (`dualSubspaceStratum`), and Proposition 6.6 for BK-tuples of Newton polytopes; the recursive
  Birkhoff-poset subsystem substitution step (`ll. 1151–1156`) is formalized at the subspace
  level by `BKPartition.step_ofSubspaces_eq_quotient`,
  `BKPartition.quotientSubspaces_step_isIrreducible`, and `BKPartition.quotientSubspaces_step_isBK`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2509_02963

public section

open Set Function Polymatroid
open scoped Matroid

/-! ### 1. Section 6.1: Partition of a Vector Space by a Realizable Polymatroid -/

section Section6_1

/-- **Theorem 6.1**: over any division ring `K`, a subspace family `L : α → Submodule K V`
indexed by a finite set `E` realizes an independent polymatroid iff there exists a `K`-linearly
independent transversal `v : E → V` with `v i ∈ L i.1` for all `i : E`. -/
theorem isIndep_ofSubspaces_iff_exists_linearIndependent {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i)) :
    IsIndep (Polymatroid.ofSubspaces E hE L hL) ↔
      ∃ v : E → V, (∀ i : E, v i ∈ L i.1) ∧ LinearIndependent K v := by
  rw [isIndep_iff, isIndepSet_iff_inducedMatroid_indep, ofSubspaces_ground]
  exact ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent hE L hL Subset.rfl

/-- Dual subspace realizations coincide with primal subspace realizations of dual annihilators in
`Module.Dual K V`. -/
theorem ofDualSubspaces_eq_ofSubspaces_dualAnnihilator
    {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    (hL' : ∀ i ∈ E, FiniteDimensional K (L i).dualAnnihilator :=
      fun i hi ↦ Polymatroid.finiteDimensional_dualAnnihilator_of_quotient (hL i hi)) :
    Polymatroid.ofDualSubspaces E hE L hL =
      Polymatroid.ofSubspaces E hE (fun i ↦ (L i).dualAnnihilator) hL' :=
  Polymatroid.ofDualSubspaces_eq_ofSubspaces_dualAnnihilator_of_finiteDimensional hE L hL

/-- Primal subspace realizations coincide with dual subspace realizations of dual annihilators in
`Module.Dual K V`. -/
theorem ofSubspaces_eq_ofDualSubspaces_dualAnnihilator
    {K V α : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (E : Set α) (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i) := fun _ _ ↦ inferInstance)
    (hL' : ∀ i ∈ E, FiniteDimensional K (Module.Dual K V ⧸ (L i).dualAnnihilator) :=
      fun _ _ ↦ inferInstance) :
    Polymatroid.ofSubspaces E hE L hL =
      Polymatroid.ofDualSubspaces E hE (fun i ↦ (L i).dualAnnihilator) hL' := by
  rw [ofDualSubspaces_eq_ofSubspaces_dualAnnihilator E hE (fun i ↦ (L i).dualAnnihilator) hL']
  refine Polymatroid.ext rfl fun X hXE ↦ ?_
  rw [ofSubspaces_ground] at hXE
  rw [ofSubspaces_rk_of_subset hE L hL hXE,
    ofSubspaces_rk_of_subset hE (fun i ↦ (L i).dualAnnihilator.dualAnnihilator) _ hXE]
  have hann : (⨆ i ∈ X, (L i).dualAnnihilator.dualAnnihilator) =
      (⨆ i ∈ X, L i).map (Module.evalEquiv K V).toLinearMap := by
    simp only [Subspace.dualAnnihilator_dualAnnihilator_eq, Module.mapEvalEquiv_apply,
      ← Submodule.map_iSup]
    rfl
  rw [hann, ((Module.evalEquiv K V).submoduleMap (⨆ i ∈ X, L i)).finrank_eq]

private lemma finiteDimensional_quotient_biInf {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : Set α} (hS : S.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ S, FiniteDimensional K (V ⧸ L i)) :
    FiniteDimensional K (V ⧸ (⨅ i ∈ S, L i)) := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Set α), L i) = ⊤ := by simp
    rw [htop]
    have : Subsingleton (V ⧸ (⊤ : Submodule K V)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | @insert a s _ _ ih =>
    rw [iInf_insert]
    have hfin_a : FiniteDimensional K (V ⧸ L a) := hL a (mem_insert a s)
    have hfin_s : FiniteDimensional K (V ⧸ (⨅ i ∈ s, L i)) :=
      ih fun i hi ↦ hL i (mem_insert_of_mem a hi)
    let f : V →ₗ[K] (V ⧸ L a) × (V ⧸ (⨅ i ∈ s, L i)) := (L a).mkQ.prod (⨅ i ∈ s, L i).mkQ
    have hle : L a ⊓ (⨅ i ∈ s, L i) ≤ LinearMap.ker f := by simp [f, LinearMap.ker_prod]
    have hker : LinearMap.ker f ≤ L a ⊓ (⨅ i ∈ s, L i) := by simp [f, LinearMap.ker_prod]
    exact Module.Finite.of_injective ((L a ⊓ (⨅ i ∈ s, L i)).liftQ f hle)
      (LinearMap.ker_eq_bot.mp ((L a ⊓ (⨅ i ∈ s, L i)).ker_liftQ_eq_bot f hle hker))

/-- **Lemma 6.2**: for a dual subspace realization `P = Polymatroid.ofDualSubspaces E hE L hL`
over a field `K` and any point `x : V`, the incidence set `{i ∈ E | x ∈ L i}` is a flat of `P`. -/
theorem ofDualSubspaces_isFlat_pointSet {K V α : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) (x : V) :
    (Polymatroid.ofDualSubspaces E hE L hL).IsFlat {i ∈ E | x ∈ L i} := by
  let P := Polymatroid.ofDualSubspaces E hE L hL
  let I : Set α := {i ∈ E | x ∈ L i}
  have hIE : I ⊆ P.E := fun _ hi ↦ hi.1
  refine ⟨hIE, Subset.antisymm (fun j hj ↦ ?_) (P.subset_closure_of_subset hIE)⟩
  have hjE : j ∈ E := P.closure_subset_ground I hj
  have hinsE : insert j I ⊆ E := insert_subset hjE hIE
  have hrk : P.rk (insert j I) = P.rk I := le_antisymm
    ((P.rk_mono (insert_subset hj (P.subset_closure_of_subset hIE))).trans_eq (P.rk_closure I))
    (P.rk_mono (subset_insert j I))
  rw [ofDualSubspaces_rk_of_subset hE L hL hinsE, ofDualSubspaces_rk_of_subset hE L hL hIE] at hrk
  let W : Submodule K V := ⨅ i ∈ I, L i
  let W' : Submodule K V := ⨅ i ∈ insert j I, L i
  have hW'eq : W' = L j ⊓ W := by
    dsimp only [W', W]
    rw [iInf_insert]
  have hW'le : W' ≤ W := hW'eq ▸ inf_le_right
  have _ : FiniteDimensional K (V ⧸ W') :=
    finiteDimensional_quotient_biInf (hE.subset hinsE) L fun i hi ↦ hL i (hinsE hi)
  have hquot := Submodule.finrank_quotient_add_finrank (W.map W'.mkQ)
  change Module.finrank K (V ⧸ W') = Module.finrank K (V ⧸ W) at hrk
  rw [(Submodule.quotientQuotientEquivQuotient W' W hW'le).finrank_eq, hrk] at hquot
  have hmap0 : W.map W'.mkQ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hWleLj : W ≤ L j := by
    intro w hw
    have hw0 : W'.mkQ w = 0 := by
      have hmem : W'.mkQ w ∈ W.map W'.mkQ := Submodule.mem_map_of_mem hw
      rwa [hmap0, Submodule.mem_bot] at hmem
    have hwW' : w ∈ W' := (Submodule.Quotient.mk_eq_zero W').mp hw0
    rw [hW'eq] at hwW'
    exact hwW'.1
  have hxW : x ∈ W := (Submodule.mem_iInf _).mpr fun i ↦ (Submodule.mem_iInf _).mpr fun hi ↦ hi.2
  exact ⟨hjE, hWleLj hxW⟩

/-- For a dual subspace realization `P = Polymatroid.ofDualSubspaces E hE L hL` and a flat
`F : P.Flat`, `dualSubspaceStratum E L F` is `{x : V | {i ∈ E | x ∈ L i} = (F : Set α)}`. -/
@[expose] def dualSubspaceStratum {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (E : Set α) (L : α → Submodule K V)
    {hE : E.Finite} {hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)}
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) : Set V :=
  {x : V | {i ∈ E | x ∈ L i} = (F : Set α)}

/-- Unfolded definition of `dualSubspaceStratum`. -/
lemma dualSubspaceStratum_def {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (E : Set α) (L : α → Submodule K V)
    {hE : E.Finite} {hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)}
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) :
    dualSubspaceStratum E L F = {x : V | {i ∈ E | x ∈ L i} = (F : Set α)} := rfl

/-- **Lemma 6.3**: a point `x : V` lies in `dualSubspaceStratum E L F` iff
`x ∈ ⋂ i ∈ (F : Set α), L i` and `x ∉ ⋂ i ∈ (F' : Set α), L i` for every flat `F'` not
contained in `F`. -/
theorem mem_dualSubspaceStratum_iff {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) (x : V) :
    x ∈ dualSubspaceStratum E L F ↔
      x ∈ (⋂ i ∈ (F : Set α), (L i : Set V)) \
        ⋃ (F' : (Polymatroid.ofDualSubspaces E hE L hL).Flat) (_ : ¬ F' ≤ F),
          (⋂ i ∈ (F' : Set α), (L i : Set V)) := by
  let P := Polymatroid.ofDualSubspaces E hE L hL
  let Fx : P.Flat := ⟨{i ∈ E | x ∈ L i}, ofDualSubspaces_isFlat_pointSet hE L hL x⟩
  have hmem_iff : ∀ G : P.Flat, x ∈ (⋂ i ∈ (G : Set α), (L i : Set V)) ↔ G ≤ Fx := by
    intro G
    simp only [mem_iInter, SetLike.mem_coe]
    exact ⟨fun h i hiG ↦ ⟨G.subset_ground hiG, h i hiG⟩, fun h i hiG ↦ (h hiG).2⟩
  rw [dualSubspaceStratum_def, mem_ofPred_eq, mem_sdiff, mem_iUnion]
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro hEq
    have hFxF : Fx = F := SetLike.coe_injective hEq
    refine ⟨(hmem_iff F).mpr hFxF.ge, ?_⟩
    rintro ⟨F', hnotle, hxF'⟩
    exact hnotle (((hmem_iff F').mp hxF').trans hFxF.le)
  · rintro ⟨hxF, hnot⟩
    have hle₁ : F ≤ Fx := (hmem_iff F).mp hxF
    have hle₂ : Fx ≤ F := by
      by_contra hnotle
      exact hnot ⟨Fx, hnotle, (hmem_iff Fx).mpr le_rfl⟩
    exact congrArg SetLike.coe (le_antisymm hle₂ hle₁)

/-- Distinct flats define pairwise disjoint strata in `V`. -/
theorem dualSubspaceStratum_pairwiseDisjoint {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) :
    Pairwise (Disjoint on (dualSubspaceStratum E L (hE := hE) (hL := hL))) := by
  intro F₁ F₂ hne
  change Disjoint (dualSubspaceStratum E L F₁) (dualSubspaceStratum E L F₂)
  rw [disjoint_left]
  intro x hx₁ hx₂
  exact hne (SetLike.coe_injective (hx₁.symm.trans hx₂))

/-- The dual subspace strata cover the entire vector space `V`. -/
theorem iUnion_dualSubspaceStratum_eq_univ {K V α : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) :
    (⋃ F : (Polymatroid.ofDualSubspaces E hE L hL).Flat, dualSubspaceStratum E L F) =
      Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨⟨{i ∈ E | x ∈ L i}, ofDualSubspaces_isFlat_pointSet hE L hL x⟩, rfl⟩

private lemma exists_notMem_biUnion_of_finite_lt_top {K M : Type*}
    [Field K] [Infinite K] [AddCommGroup M] [Module K M]
    {S : Set (Submodule K M)} (hS : S.Finite) (hlt : ∀ U ∈ S, U < ⊤) :
    ∃ x : M, ∀ U ∈ S, x ∉ U := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ h ↦ h.elim⟩
  | @insert U₀ S _ hS' ih =>
    obtain ⟨x₀, hx₀⟩ := ih fun U hU ↦ hlt U (mem_insert_of_mem U₀ hU)
    obtain ⟨y, hy⟩ : ∃ y : M, y ∉ U₀ := by
      by_contra hall
      push Not at hall
      exact (hlt U₀ (mem_insert U₀ S)).ne (eq_top_iff.mpr fun z _ ↦ hall z)
    let f : K → M := fun c ↦ x₀ + c • y
    have hsub : ∀ U ∈ insert U₀ S, ({c : K | f c ∈ U} : Set K).Subsingleton := by
      intro U hU c₁ hc₁ c₂ hc₂
      by_contra hne
      have hdiff : (c₁ - c₂) • y ∈ U := by
        have h1 : (x₀ + c₁ • y) - (x₀ + c₂ • y) ∈ U := U.sub_mem hc₁ hc₂
        rwa [add_sub_add_left_eq_sub, ← sub_smul] at h1
      have hyU : y ∈ U := by
        have h2 := U.smul_mem (c₁ - c₂)⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h2
      rcases mem_insert_iff.mp hU with rfl | hUS
      · exact hy hyU
      · have hx₀U : x₀ ∈ U := by
          have h3 : (x₀ + c₁ • y) - c₁ • y ∈ U := U.sub_mem hc₁ (U.smul_mem c₁ hyU)
          rwa [add_sub_cancel_right] at h3
        exact hx₀ U hUS hx₀U
    have hfin : (⋃ U ∈ insert U₀ S, ({c : K | f c ∈ U} : Set K)).Finite :=
      (hS'.insert U₀).biUnion fun U hU ↦ (hsub U hU).finite
    obtain ⟨c, _, hc⟩ := Set.infinite_univ.exists_notMem_finite hfin
    exact ⟨f c, fun U hU hmem ↦ hc (mem_iUnion₂.mpr ⟨U, hU, hmem⟩)⟩

/-- **Proposition 6.4**: over an infinite field `K`, every flat stratum
`dualSubspaceStratum E L F` is nonempty. -/
theorem dualSubspaceStratum_nonempty_of_infinite {K V α : Type*}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) :
    (dualSubspaceStratum E L F).Nonempty := by
  let P := Polymatroid.ofDualSubspaces E hE L hL
  let W : Submodule K V := ⨅ i ∈ (F : Set α), L i
  let S : Set (Submodule K W) :=
    (fun F' : P.Flat ↦ (⨅ i ∈ (F' : Set α), L i).comap W.subtype) '' {F' : P.Flat | ¬ F' ≤ F}
  have hSfin : S.Finite := Set.toFinite S
  have hSlt : ∀ U ∈ S, U < ⊤ := by
    rintro _ ⟨F', hnotle, rfl⟩
    rw [lt_top_iff_ne_top]
    intro htop
    obtain ⟨j, hjF', hjF⟩ := not_subset.mp hnotle
    have hWle : W ≤ L j := by
      intro w hw
      have hwtop : (⟨w, hw⟩ : W) ∈ (⊤ : Submodule K W) := trivial
      rw [← htop, Submodule.mem_comap] at hwtop
      exact ((Submodule.mem_iInf _).mp (((Submodule.mem_iInf _).mp hwtop) j)) hjF'
    have hW'eq : (⨅ i ∈ insert j (F : Set α), L i) = W := by
      rw [iInf_insert]
      exact inf_eq_right.mpr hWle
    have hjE : j ∈ E := F'.subset_ground hjF'
    have hinsE : insert j (F : Set α) ⊆ E := insert_subset hjE F.subset_ground
    have hrk : P.rk (insert j (F : Set α)) = P.rk (F : Set α) := by
      rw [ofDualSubspaces_rk_of_subset hE L hL hinsE,
        ofDualSubspaces_rk_of_subset hE L hL F.subset_ground, hW'eq]
    have hjcl : j ∈ P.closure (F : Set α) :=
      (isGreatest_closure P F.subset_ground).2 ⟨subset_insert j _, hinsE, hrk⟩ (mem_insert j _)
    rw [F.closure_coe] at hjcl
    exact hjF hjcl
  obtain ⟨w, hw⟩ := exists_notMem_biUnion_of_finite_lt_top hSfin hSlt
  refine ⟨w.1, (mem_dualSubspaceStratum_iff hE L hL F w.1).mpr ⟨?_, ?_⟩⟩
  · simp only [mem_iInter, SetLike.mem_coe]
    exact fun i hiF ↦ ((Submodule.mem_iInf _).mp (((Submodule.mem_iInf _).mp w.2) i)) hiF
  · simp only [mem_iUnion, mem_iInter, SetLike.mem_coe, exists_prop, not_exists, not_and]
    intro F' hnotle hall
    exact hw _ ⟨F', hnotle, rfl⟩
      ((Submodule.mem_iInf _).mpr fun i ↦ (Submodule.mem_iInf _).mpr (hall i))

/-- **Proposition 6.4** (pointwise uniqueness): every point `x : V` belongs to
`dualSubspaceStratum E L F` for a unique flat `F` of `Polymatroid.ofDualSubspaces E hE L hL`. -/
theorem existsUnique_flat_mem_dualSubspaceStratum {K V α : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) (x : V) :
    ∃! F : (Polymatroid.ofDualSubspaces E hE L hL).Flat, x ∈ dualSubspaceStratum E L F :=
  ⟨⟨{i ∈ E | x ∈ L i}, ofDualSubspaces_isFlat_pointSet hE L hL x⟩, rfl,
    fun _ hF ↦ SetLike.coe_injective hF.symm⟩

/-- **Proposition 6.4** (partition uniqueness): any family `S` of subsets covering `V` and
refining `dualSubspaceStratum E L` coincides with `dualSubspaceStratum E L`. -/
theorem eq_dualSubspaceStratum_of_partition {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    {S : (Polymatroid.ofDualSubspaces E hE L hL).Flat → Set V}
    (hSub : ∀ F, S F ⊆ dualSubspaceStratum E L F)
    (hUnion : (⋃ F, S F) = Set.univ) :
    S = dualSubspaceStratum E L (hE := hE) (hL := hL) := by
  funext F
  ext x
  refine ⟨fun hx ↦ hSub F hx, fun hx ↦ ?_⟩
  have hxU : x ∈ ⋃ G, S G := hUnion ▸ mem_univ x
  obtain ⟨G, hxG⟩ := mem_iUnion.mp hxU
  have hGF : G = F := by
    by_contra hne
    exact (dualSubspaceStratum_pairwiseDisjoint hE L hL hne).le_bot ⟨hSub G hxG, hx⟩
  exact hGF ▸ hxG

private lemma noetherianSpace_zariski {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    @TopologicalSpace.NoetherianSpace V (Module.zariskiTopology K V) := by
  let _ : TopologicalSpace V := Module.zariskiTopology K V
  let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))
  exact (Module.zariskiHomeomorph (Module.finBasis K V).equivFun).isInducing.noetherianSpace

private lemma isClosed_zariski_submodule {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) :
    @IsClosed V (Module.zariskiTopology K V) (W : Set V) := by
  let _ : TopologicalSpace V := Module.zariskiTopology K V
  let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))
  let e := Module.finBasis K V
  let h := Module.zariskiHomeomorph e.equivFun
  have hpre : (W : Set V) = h ⁻¹' ((W.map e.equivFun.toLinearMap : Submodule K _) : Set _) := by
    ext x
    change x ∈ W ↔ e.equivFun x ∈ W.map e.equivFun.toLinearMap
    exact ⟨fun hx ↦ Submodule.mem_map_of_mem hx, fun ⟨y, hy, hyx⟩ ↦ by
      have : y = x := e.equivFun.injective hyx
      exact this ▸ hy⟩
  rw [hpre]
  exact (AlgebraicGeometry.isClosed_affineZariski_submodule _).preimage h.continuous

private lemma isIrreducible_zariski_submodule {K V : Type*}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) :
    @_root_.IsIrreducible V (Module.zariskiTopology K V) (W : Set V) := by
  let _ : TopologicalSpace V := Module.zariskiTopology K V
  let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))
  let e := Module.finBasis K V
  let h := Module.zariskiHomeomorph e.equivFun
  have hsymm : ∀ y, h.symm y = e.equivFun.symm y := fun _ ↦ rfl
  have himg : (W : Set V) =
      h.symm '' ((W.map e.equivFun.toLinearMap : Submodule K _) : Set _) := by
    ext x
    simp only [mem_image, SetLike.mem_coe]
    constructor
    · intro hx
      exact ⟨e.equivFun x, Submodule.mem_map_of_mem hx,
        (hsymm (e.equivFun x)).trans (e.equivFun.symm_apply_apply x)⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rw [hsymm]
      change e.equivFun.symm (e.equivFun z) ∈ W
      rwa [e.equivFun.symm_apply_apply]
  rw [himg]
  exact (AlgebraicGeometry.isIrreducible_affineZariski_submodule _).image h.symm
    h.symm.continuous.continuousOn

private lemma dualSubspaceStratum_eq_sdiff_iUnion {K V α : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) :
    dualSubspaceStratum E L F =
      ((⨅ i ∈ (F : Set α), L i : Submodule K V) : Set V) \
        ⋃ (F' : {G : (Polymatroid.ofDualSubspaces E hE L hL).Flat // ¬ G ≤ F}),
          ((⨅ i ∈ (F'.1 : Set α), L i : Submodule K V) : Set V) := by
  have hbi : ∀ G : (Polymatroid.ofDualSubspaces E hE L hL).Flat,
      ((⨅ i ∈ (G : Set α), L i : Submodule K V) : Set V) =
        ⋂ i ∈ (G : Set α), (L i : Set V) := by
    intro G; ext x; simp
  ext x
  rw [mem_dualSubspaceStratum_iff hE L hL F x, mem_sdiff, mem_sdiff, hbi F]
  simp only [mem_iUnion, Subtype.exists, exists_prop, hbi]

/-- **Proposition 6.4** (Zariski local closedness): for a finite-dimensional vector space `V`
over a field `K`, every stratum `dualSubspaceStratum E L F` is locally closed in
`Module.zariskiTopology K V` (specifically, a difference of two Zariski-closed sets). -/
theorem dualSubspaceStratum_isLocallyClosed {K V α : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) :
    @IsLocallyClosed V (Module.zariskiTopology K V) (dualSubspaceStratum E L F) := by
  let _ : TopologicalSpace V := Module.zariskiTopology K V
  rw [dualSubspaceStratum_eq_sdiff_iUnion hE L hL F,
    ← Topology.isClosedDiff_iff_isLocallyClosed, Topology.isClosedDiff_iff]
  exact ⟨_, _, isClosed_zariski_submodule _,
    isClosed_iUnion_of_finite fun _ ↦ isClosed_zariski_submodule _, rfl⟩

/-- **Proposition 6.4** (topological constructibility): in `Module.zariskiTopology K V`, every
stratum `dualSubspaceStratum E L F` belongs to `Topology.constructibleSubalgebra V`. -/
theorem dualSubspaceStratum_isTopConstructible {K V α : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) :
    @Topology.IsTopConstructible V (Module.zariskiTopology K V) (dualSubspaceStratum E L F) :=
  let _ : TopologicalSpace V := Module.zariskiTopology K V
  (dualSubspaceStratum_isLocallyClosed hE L hL F).isTopConstructible

/-- **Proposition 6.4** (Zariski constructibility): in the Noetherian space
`(V, Module.zariskiTopology K V)`, every stratum `dualSubspaceStratum E L F` is Zariski
constructible (`Topology.IsConstructible`). -/
theorem dualSubspaceStratum_isConstructible {K V α : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) :
    @Topology.IsConstructible V (Module.zariskiTopology K V) (dualSubspaceStratum E L F) := by
  let _ : TopologicalSpace V := Module.zariskiTopology K V
  have : TopologicalSpace.NoetherianSpace V := noetherianSpace_zariski
  exact Topology.isTopConstructible_iff_isConstructible.mp
    (dualSubspaceStratum_isTopConstructible hE L hL F)

/-- **Proposition 6.4** (Zariski closure): over an infinite field `K` and a finite-dimensional
vector space `V`, the Zariski closure of `dualSubspaceStratum E L F` in
`Module.zariskiTopology K V` equals `⋂ i ∈ (F : Set α), (L i : Set V)`. -/
theorem closure_dualSubspaceStratum_eq {K V α : Type*}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i))
    (F : (Polymatroid.ofDualSubspaces E hE L hL).Flat) :
    @closure V (Module.zariskiTopology K V) (dualSubspaceStratum E L F) =
      ⋂ i ∈ (F : Set α), (L i : Set V) := by
  let _ : TopologicalSpace V := Module.zariskiTopology K V
  let W : Submodule K V := ⨅ i ∈ (F : Set α), L i
  let Z : Set V := ⋃ (F' : {G : (Polymatroid.ofDualSubspaces E hE L hL).Flat // ¬ G ≤ F}),
    ((⨅ i ∈ (F'.1 : Set α), L i : Submodule K V) : Set V)
  have hWeq : (W : Set V) = ⋂ i ∈ (F : Set α), (L i : Set V) := by ext x; simp [W]
  have hStrat : dualSubspaceStratum E L F = (W : Set V) ∩ Zᶜ := by
    rw [dualSubspaceStratum_eq_sdiff_iUnion hE L hL F, sdiff_eq]
  have hWclosed : IsClosed (W : Set V) := isClosed_zariski_submodule W
  have hWirr : _root_.IsIrreducible (W : Set V) := isIrreducible_zariski_submodule W
  have hZcopen : IsOpen Zᶜ :=
    isOpen_compl_iff.mpr (isClosed_iUnion_of_finite fun _ ↦ isClosed_zariski_submodule _)
  have hne : ((W : Set V) ∩ Zᶜ).Nonempty := by
    rw [← hStrat]
    exact dualSubspaceStratum_nonempty_of_infinite hE L hL F
  rw [← hWeq, hStrat]
  refine Subset.antisymm (closure_minimal inter_subset_left hWclosed) fun x hxW ↦ ?_
  rw [_root_.mem_closure_iff]
  intro U hUopen hxU
  have hInter : ((W : Set V) ∩ (U ∩ Zᶜ)).Nonempty :=
    hWirr.isPreirreducible U Zᶜ hUopen hZcopen ⟨x, hxW, hxU⟩ hne
  simpa [inter_left_comm, inter_assoc] using hInter

/-- **Proposition 6.4** (full Zariski partition): over an infinite field `K` and a
finite-dimensional vector space `V`, the strata `dualSubspaceStratum E L F` form the unique
partition of `V` into nonempty Zariski-constructible subsets indexed by the flats `F` of
`Polymatroid.ofDualSubspaces E hE L hL`, with Zariski closure
`closure (dualSubspaceStratum E L F) = ⋂ i ∈ (F : Set α), (L i : Set V)`. -/
theorem dualSubspaceStratum_zariski_partition {K V α : Type*}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (V ⧸ L i)) :
    let _ : TopologicalSpace V := Module.zariskiTopology K V
    let P := Polymatroid.ofDualSubspaces E hE L hL
    Pairwise (Disjoint on (dualSubspaceStratum E L (hE := hE) (hL := hL))) ∧
      (⋃ F : P.Flat, dualSubspaceStratum E L F) = Set.univ ∧
      (∀ F : P.Flat, (dualSubspaceStratum E L F).Nonempty) ∧
      (∀ F : P.Flat, Topology.IsConstructible (dualSubspaceStratum E L F)) ∧
      (∀ F : P.Flat,
        closure (dualSubspaceStratum E L F) = ⋂ i ∈ (F : Set α), (L i : Set V)) ∧
      (∀ S : P.Flat → Set V, (∀ F, S F ⊆ dualSubspaceStratum E L F) →
        (⋃ F, S F) = Set.univ → S = dualSubspaceStratum E L (hE := hE) (hL := hL)) :=
  ⟨dualSubspaceStratum_pairwiseDisjoint hE L hL,
    iUnion_dualSubspaceStratum_eq_univ hE L hL,
    fun F ↦ dualSubspaceStratum_nonempty_of_infinite hE L hL F,
    fun F ↦ dualSubspaceStratum_isConstructible hE L hL F,
    fun F ↦ closure_dualSubspaceStratum_eq hE L hL F,
    fun _ hSub hUnion ↦ eq_dualSubspaceStratum_of_partition hE L hL hSub hUnion⟩

end Section6_1

/-! ### 2. Section 6.2: Quotients and Realizable Contractions -/

section Section6_2

/-- **Proposition 6.6** (restricted minor form): for `I ⊆ E` and `J ⊆ E \ I`, the contraction
`((Polymatroid.ofSubspaces E hE L hL).restrict (I ∪ J)).contract I` is realized by the quotient
subspace family `Polymatroid.quotientSubspaces I L` on `J`. -/
theorem ofSubspaces_restrict_contract_quotient {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E I J : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i))
    (hI : I ⊆ E) (hJ : J ⊆ E \ I) :
    ((Polymatroid.ofSubspaces E hE L hL).restrict (I ∪ J)).contract I =
      Polymatroid.ofSubspaces J (hE.subset (hJ.trans sdiff_subset))
        (Polymatroid.quotientSubspaces I L)
        (fun j hj ↦ finiteDimensional_quotientSubspaces I L (hL j (hJ hj).1)) := by
  have hIJE : I ∪ J ⊆ E := union_subset hI (hJ.trans sdiff_subset)
  have hres : (Polymatroid.ofSubspaces E hE L hL).restrict (I ∪ J) =
      Polymatroid.ofSubspaces (I ∪ J) (hE.subset hIJE) L (fun i hi ↦ hL i (hIJE hi)) := by
    refine Polymatroid.ext (by simp [inter_eq_self_of_subset_right hIJE]) fun X hX ↦ ?_
    rw [restrict_ground, ofSubspaces_ground, inter_eq_self_of_subset_right hIJE] at hX
    have hX' : X ⊆ ((Polymatroid.ofSubspaces E hE L hL).restrict (I ∪ J)).E := by
      rw [restrict_ground, ofSubspaces_ground, inter_eq_self_of_subset_right hIJE]
      exact hX
    rw [restrict_rk_of_subset _ hX', ofSubspaces_rk_of_subset hE L hL (hX.trans hIJE),
      ofSubspaces_rk_of_subset (hE.subset hIJE) L _ hX]
  have hdisj : Disjoint J I := disjoint_sdiff_left.mono_left hJ
  have hsdiff : (I ∪ J) \ I = J := by
    rw [union_sdiff_left, hdisj.sdiff_eq_left]
  rw [hres, ofSubspaces_contract (hE.subset hIJE) L _ subset_union_left]
  refine Polymatroid.ext (by simp [hsdiff]) fun X _ ↦ ?_
  simp only [ofSubspaces_rk, hsdiff]

/-- **Proposition 6.6** (general restricted minor form): for arbitrary `I ⊆ E` and `J ⊆ E` (not
necessarily disjoint), `((Polymatroid.ofSubspaces E hE L hL).restrict (I ∪ J)).contract I` is
realized by the quotient family `Polymatroid.quotientSubspaces I L` on `J \ I`. -/
theorem ofSubspaces_restrict_contract_quotient_general {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E I J : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i))
    (hI : I ⊆ E) (hJ : J ⊆ E) :
    ((Polymatroid.ofSubspaces E hE L hL).restrict (I ∪ J)).contract I =
      Polymatroid.ofSubspaces (J \ I) (hE.subset (sdiff_subset.trans hJ))
        (Polymatroid.quotientSubspaces I L)
        (fun j hj ↦ finiteDimensional_quotientSubspaces I L (hL j (hJ hj.1))) := by
  have hIJ : I ∪ J = I ∪ (J \ I) := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  rw [hIJ]
  exact ofSubspaces_restrict_contract_quotient hE L hL hI (sdiff_subset_sdiff_left hJ)

/-- **Proposition 6.6** (full contraction form): for `I ⊆ E`, contracting
`Polymatroid.ofSubspaces E hE L hL` by `I` equals `Polymatroid.ofSubspaces (E \ I)` for the
quotient family `Polymatroid.quotientSubspaces I L`. -/
theorem ofSubspaces_contract_eq_quotient {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E I : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i)) (hI : I ⊆ E) :
    (Polymatroid.ofSubspaces E hE L hL).contract I =
      Polymatroid.ofSubspaces (E \ I) hE.sdiff (Polymatroid.quotientSubspaces I L)
        (fun j hj ↦ finiteDimensional_quotientSubspaces I L (hL j hj.1)) :=
  ofSubspaces_contract hE L hL hI

/-- **Definition 6.5 & Proposition 6.6** (quotient rank formula): for arbitrary `I ⊆ E` and
`J ⊆ E`, the rank of `J \ I` in `(Polymatroid.ofSubspaces E hE L hL).contract I` equals the
dimension of `⨆ j ∈ J \ I, Polymatroid.quotientSubspaces I L j`. -/
theorem ofSubspaces_contract_rk_eq_quotient {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E I J : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i))
    (hI : I ⊆ E) (hJ : J ⊆ E) :
    ((Polymatroid.ofSubspaces E hE L hL).contract I).rk (J \ I) =
      Module.finrank K ↥(⨆ j ∈ J \ I, Polymatroid.quotientSubspaces I L j) := by
  rw [ofSubspaces_contract_eq_quotient hE L hL hI,
    ofSubspaces_rk_of_subset hE.sdiff (Polymatroid.quotientSubspaces I L) _
      (sdiff_subset_sdiff_left hJ)]

end Section6_2

/-! ### 3. Section 7: Recursive Quotient Steps on a BK-Partition -/

section Section7

/-- **Section 7** (recursive subsystem substitution step, `260213.tex`, ll. 1151–1156): for a
subspace realization `P = Polymatroid.ofSubspaces E hE L hL` with `IsIndep P` and a BK-partition
`π : BKPartition P`, each step `(P.restrict (⋃ j ≤ a, π.parts j)).contract (⋃ j < a, π.parts j)`
is realized on the block `π.parts a` by `Polymatroid.quotientSubspaces (⋃ j < a, π.parts j) L`. -/
theorem BKPartition.step_ofSubspaces_eq_quotient {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i))
    [IsIndep (Polymatroid.ofSubspaces E hE L hL)]
    (π : BKPartition (Polymatroid.ofSubspaces E hE L hL))
    (a : {J : BKSet (Polymatroid.ofSubspaces E hE L hL) // SupIrred J}) :
    ((Polymatroid.ofSubspaces E hE L hL).restrict (⋃ j ≤ a, π.parts j)).contract
        (⋃ j < a, π.parts j) =
      Polymatroid.ofSubspaces (π.parts a)
        (hE.subset fun _ hx ↦ by
          rw [← ofSubspaces_ground E hE L hL, ← π.iUnion_eq]
          exact mem_iUnion.mpr ⟨a, hx⟩)
        (Polymatroid.quotientSubspaces (⋃ j < a, π.parts j) L)
        (fun j hj ↦ finiteDimensional_quotientSubspaces _ L (hL j (by
          rw [← ofSubspaces_ground E hE L hL, ← π.iUnion_eq]
          exact mem_iUnion.mpr ⟨a, hj⟩))) := by
  have hI_sub : (⋃ j < a, π.parts j) ⊆ E := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨j, _, hxj⟩ := hx
    rw [← ofSubspaces_ground E hE L hL, ← π.iUnion_eq]
    exact mem_iUnion.mpr ⟨j, hxj⟩
  have hJ_sub : π.parts a ⊆ E \ (⋃ j < a, π.parts j) := by
    intro x hxa
    refine ⟨?_, ?_⟩
    · rw [← ofSubspaces_ground E hE L hL, ← π.iUnion_eq]
      exact mem_iUnion.mpr ⟨a, hxa⟩
    · simp only [mem_iUnion, exists_prop]
      rintro ⟨j, hja, hxj⟩
      exact (π.pairwiseDisjoint hja.ne).le_bot ⟨hxj, hxa⟩
  have hIJ_eq : (⋃ j ≤ a, π.parts j) = (⋃ j < a, π.parts j) ∪ π.parts a := by
    ext x
    simp only [mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hja, hxj⟩
      rcases lt_or_eq_of_le hja with hlt | rfl
      · exact Or.inl ⟨j, hlt, hxj⟩
      · exact Or.inr hxj
    · rintro (⟨j, hja, hxj⟩ | hxa)
      · exact ⟨j, hja.le, hxj⟩
      · exact ⟨a, le_rfl, hxa⟩
  rw [hIJ_eq]
  exact ofSubspaces_restrict_contract_quotient hE L hL hI_sub hJ_sub

/-- **Section 7**: each quotient subspace step on a BK-partition block `π.parts a` is
irreducible. -/
theorem BKPartition.quotientSubspaces_step_isIrreducible {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i))
    [IsIndep (Polymatroid.ofSubspaces E hE L hL)]
    (π : BKPartition (Polymatroid.ofSubspaces E hE L hL))
    (a : {J : BKSet (Polymatroid.ofSubspaces E hE L hL) // SupIrred J}) :
    IsIrreducible (Polymatroid.ofSubspaces (π.parts a)
      (hE.subset fun _ hx ↦ by
        rw [← ofSubspaces_ground E hE L hL, ← π.iUnion_eq]
        exact mem_iUnion.mpr ⟨a, hx⟩)
      (Polymatroid.quotientSubspaces (⋃ j < a, π.parts j) L)
      (fun j hj ↦ finiteDimensional_quotientSubspaces _ L (hL j (by
        rw [← ofSubspaces_ground E hE L hL, ← π.iUnion_eq]
        exact mem_iUnion.mpr ⟨a, hj⟩)))) := by
  rw [← BKPartition.step_ofSubspaces_eq_quotient hE L hL π a]
  exact π.step_isIrreducible a

/-- **Section 7**: for a realizable BK-polymatroid, each quotient subspace step on a
BK-partition block `π.parts a` is a BK-polymatroid. -/
theorem BKPartition.quotientSubspaces_step_isBK {K V α : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V]
    {E : Set α} (hE : E.Finite) (L : α → Submodule K V)
    (hL : ∀ i ∈ E, FiniteDimensional K (L i))
    [IsBK (Polymatroid.ofSubspaces E hE L hL)]
    (π : BKPartition (Polymatroid.ofSubspaces E hE L hL))
    (a : {J : BKSet (Polymatroid.ofSubspaces E hE L hL) // SupIrred J}) :
    IsBK (Polymatroid.ofSubspaces (π.parts a)
      (hE.subset fun _ hx ↦ by
        rw [← ofSubspaces_ground E hE L hL, ← π.iUnion_eq]
        exact mem_iUnion.mpr ⟨a, hx⟩)
      (Polymatroid.quotientSubspaces (⋃ j < a, π.parts j) L)
      (fun j hj ↦ finiteDimensional_quotientSubspaces _ L (hL j (by
        rw [← ofSubspaces_ground E hE L hL, ← π.iUnion_eq]
        exact mem_iUnion.mpr ⟨a, hj⟩)))) := by
  rw [← BKPartition.step_ofSubspaces_eq_quotient hE L hL π a]
  exact π.step_isBK a

end Section7

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private inductive VPoset3 : Type
  | bot
  | left
  | right
  deriving DecidableEq

private def vPoset3EquivFin3 : VPoset3 ≃ Fin 3 where
  toFun | .bot => 0 | .left => 1 | .right => 2
  invFun | 0 => .bot | 1 => .left | 2 => .right
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype VPoset3 := Fintype.ofEquiv (Fin 3) vPoset3EquivFin3.symm

private instance : PartialOrder VPoset3 where
  le a b := match a, b with
    | .bot, _ => True
    | .left, .left => True
    | .right, .right => True
    | _, _ => False
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all

private def vPoset3SubspacesFin3 : Fin 3 → Submodule ℚ (Fin 3 → ℚ)
  | 0 => Submodule.span ℚ {Pi.single (0 : Fin 3) (1 : ℚ)}
  | 1 => Submodule.span ℚ {Pi.single (0 : Fin 3) (1 : ℚ), Pi.single (1 : Fin 3) (1 : ℚ)}
  | 2 => Submodule.span ℚ {Pi.single (0 : Fin 3) (1 : ℚ), Pi.single (2 : Fin 3) (1 : ℚ)}

private lemma vPoset3Subspaces_transport (i : Fin 3) :
    vPoset3SubspacesFin3 i =
      (posetRealizationSubspaces ℚ VPoset3 (vPoset3EquivFin3.symm i)).map
        (LinearEquiv.piCongrLeft' ℚ (fun _ : VPoset3 ↦ ℚ) vPoset3EquivFin3).toLinearMap := by
  let e := LinearEquiv.piCongrLeft' ℚ (fun _ : VPoset3 ↦ ℚ) vPoset3EquivFin3
  have he_single : ∀ a : VPoset3,
      e (Pi.single a (1 : ℚ)) = Pi.single (vPoset3EquivFin3 a) (1 : ℚ) := by
    intro a; ext j
    simp only [e, LinearEquiv.piCongrLeft'_apply, Pi.single_apply]
    by_cases h : vPoset3EquivFin3.symm j = a
    · subst h; simp
    · have h' : j ≠ vPoset3EquivFin3 a := fun hj ↦ h (by simp [hj])
      simp [h, h']
  have hbot : e (Pi.single VPoset3.bot (1 : ℚ)) = Pi.single 0 1 := he_single .bot
  have hleft : e (Pi.single VPoset3.left (1 : ℚ)) = Pi.single 1 1 := he_single .left
  have hright : e (Pi.single VPoset3.right (1 : ℚ)) = Pi.single 2 1 := he_single .right
  dsimp only [e] at hbot hleft hright
  fin_cases i
  · dsimp only [vPoset3SubspacesFin3]
    rw [posetRealizationSubspaces_apply, Submodule.map_span]
    congr 1; ext v
    simp only [mem_singleton_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨Pi.single .bot 1, ⟨.bot, trivial, rfl⟩, hbot⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      dsimp only [vPoset3EquivFin3] at ha; (cases a <;> cases ha); exact hbot
  · dsimp only [vPoset3SubspacesFin3]
    rw [posetRealizationSubspaces_apply, Submodule.map_span]
    congr 1; ext v
    simp only [mem_insert_iff, mem_singleton_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Pi.single .bot 1, ⟨.bot, trivial, rfl⟩, hbot⟩
      · exact ⟨Pi.single .left 1, ⟨.left, trivial, rfl⟩, hleft⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      dsimp only [vPoset3EquivFin3] at ha
      cases a <;> cases ha <;> [exact Or.inl hbot; exact Or.inr hleft]
  · dsimp only [vPoset3SubspacesFin3]
    rw [posetRealizationSubspaces_apply, Submodule.map_span]
    congr 1; ext v
    simp only [mem_insert_iff, mem_singleton_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Pi.single .bot 1, ⟨.bot, trivial, rfl⟩, hbot⟩
      · exact ⟨Pi.single .right 1, ⟨.right, trivial, rfl⟩, hright⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      dsimp only [vPoset3EquivFin3] at ha
      cases a <;> cases ha <;> [exact Or.inl hbot; exact Or.inr hright]

/-- **Joint intended-domain non-vacuity witness**: on `Fin 3 → ℚ`, the 3-element V-poset
`0 < 1, 0 < 2` (`1, 2` incomparable) defines a realizable BK-polymatroid `P` that is independent,
has Birkhoff poset of cardinality `3` (strictly between `1` and `2^3`), admits a maximal
BK-filtration and a unique `BKPartition`, and has nonempty dual subspace strata for every flat. -/
theorem joint_intended_domain_witness :
    ∃ (L : Fin 3 → Submodule ℚ (Fin 3 → ℚ))
      (hL : ∀ i ∈ (Set.univ : Set (Fin 3)), FiniteDimensional ℚ (L i))
      (hLDual : ∀ i ∈ (Set.univ : Set (Fin 3)), FiniteDimensional ℚ ((Fin 3 → ℚ) ⧸ L i)),
      let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ L hL
      let Q := Polymatroid.ofDualSubspaces Set.univ Set.finite_univ L hLDual
      ∃ (_ : IsBK P) (_ : IsIndep P), Nat.card {J : BKSet P // SupIrred J} = 3 ∧
        (∃ F : BKFiltration P, F.IsMaximal) ∧
        Nonempty (BKPartition P) ∧ ∀ F : Q.Flat, (dualSubspaceStratum Set.univ L F).Nonempty := by
  refine ⟨vPoset3SubspacesFin3, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, ?_⟩
  dsimp only
  let P₀ := posetRealizationPolymatroid ℚ VPoset3
  let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ vPoset3SubspacesFin3
    (fun _ _ ↦ inferInstance)
  let Q := Polymatroid.ofDualSubspaces Set.univ Set.finite_univ vPoset3SubspacesFin3
    (fun _ _ ↦ inferInstance)
  let eLin := LinearEquiv.piCongrLeft' ℚ (fun _ : VPoset3 ↦ ℚ) vPoset3EquivFin3
  let eIso : P₀.E ≃ P.E :=
    { toFun := fun ⟨a, _⟩ ↦ ⟨vPoset3EquivFin3 a, trivial⟩
      invFun := fun ⟨i, _⟩ ↦ ⟨vPoset3EquivFin3.symm i, trivial⟩
      left_inv := fun ⟨a, _⟩ ↦ by simp
      right_inv := fun ⟨i, _⟩ ↦ by simp }
  have hIso : P₀.Iso P := by
    refine { toEquiv := eIso, rk_image' := fun X _ ↦ ?_ }
    have himg : Subtype.val '' (eIso '' (Subtype.val ⁻¹' X)) = vPoset3EquivFin3 '' X := by
      ext i
      refine ⟨?_, fun ⟨a, haX, hai⟩ ↦
        ⟨eIso ⟨a, trivial⟩, ⟨⟨a, trivial⟩, haX, rfl⟩, hai⟩⟩
      rintro ⟨_, ⟨⟨a, _⟩, haX, rfl⟩, rfl⟩
      exact ⟨a, haX, rfl⟩
    have hmap : (⨆ i ∈ vPoset3EquivFin3 '' X, vPoset3SubspacesFin3 i) =
        (⨆ a ∈ X, posetRealizationSubspaces ℚ VPoset3 a).map eLin.toLinearMap := by
      refine le_antisymm (iSup₂_le fun i ⟨a, haX, hai⟩ ↦ ?_)
        (Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun a haX ↦ ?_))
      · subst hai
        rw [vPoset3Subspaces_transport, vPoset3EquivFin3.symm_apply_apply]
        exact Submodule.map_mono (le_iSup₂_of_le a haX le_rfl)
      · rw [← Submodule.map_le_iff_le_comap]
        refine le_trans ?_ (le_iSup₂_of_le (vPoset3EquivFin3 a) (mem_image_of_mem _ haX) le_rfl)
        rw [vPoset3Subspaces_transport, vPoset3EquivFin3.symm_apply_apply]
    change Module.finrank ℚ ↥(⨆ i ∈ (Subtype.val '' (eIso '' (Subtype.val ⁻¹' X))) ∩ Set.univ,
        vPoset3SubspacesFin3 i) =
      Module.finrank ℚ ↥(⨆ a ∈ X ∩ Set.univ, posetRealizationSubspaces ℚ VPoset3 a)
    rw [inter_univ, inter_univ, himg, hmap,
      (eLin.submoduleMap (⨆ a ∈ X, posetRealizationSubspaces ℚ VPoset3 a)).finrank_eq]
  have hP₀BK : IsBK P₀ := by
    rw [isBK_iff, posetRealizationPolymatroid_ground]
    exact isBKSet_posetRealizationPolymatroid_iff.mpr isLowerSet_univ
  have : IsIndep P₀ := hP₀BK.toIsIndep
  have hPBK : IsBK P := by
    rw [isBK_iff, isBKSet_def, isIndepSet_def]
    refine ⟨⟨Subset.rfl, fun J _ ↦ ?_⟩, ?_⟩
    · rw [← hIso.image_symm_image (subset_univ J), hIso.defect_image]
      exact hP₀BK.toIsIndep.defect_nonneg (hIso.symm.image J)
    · have hEeq : hIso.image P₀.E = P.E := hIso.image_ground
      rw [← hEeq, hIso.defect_image]
      exact hP₀BK.defect_ground
  have : IsIndep P := hPBK.toIsIndep
  have : IsBK P := hPBK
  have hBK_iso : BKSet P₀ ≃o BKSet P :=
    { toFun := fun K ↦ ⟨hIso.image (K : Set VPoset3), by
        rw [isBKSet_def, isIndepSet_def]
        refine ⟨⟨hIso.image_subset_ground _, fun J hJ ↦ ?_⟩, ?_⟩
        · rw [← hIso.image_symm_image (hJ.trans (hIso.image_subset_ground _)), hIso.defect_image]
          exact hP₀BK.toIsIndep.defect_nonneg _
        · rw [hIso.defect_image]; exact K.defect_coe⟩
      invFun := fun K ↦ ⟨hIso.symm.image (K : Set (Fin 3)), by
        rw [isBKSet_def, isIndepSet_def]
        refine ⟨⟨hIso.symm.image_subset_ground _, fun J hJ ↦ ?_⟩, ?_⟩
        · rw [← hIso.symm.image_symm_image (hJ.trans (hIso.symm.image_subset_ground _)),
            hIso.symm.defect_image]
          exact hPBK.toIsIndep.defect_nonneg _
        · rw [hIso.symm.defect_image]; exact K.defect_coe⟩
      left_inv := fun K ↦ SetLike.coe_injective (hIso.symm_image_image K.subset_ground)
      right_inv := fun K ↦ SetLike.coe_injective (hIso.image_symm_image K.subset_ground)
      map_rel_iff' {K₁ K₂} := by
        change (hIso.image (K₁ : Set VPoset3)) ⊆ hIso.image (K₂ : Set VPoset3) ↔
          (K₁ : Set VPoset3) ⊆ K₂
        refine ⟨fun h ↦ ?_, fun h ↦ hIso.image_mono h⟩
        rw [← hIso.symm_image_image K₁.subset_ground, ← hIso.symm_image_image K₂.subset_ground]
        exact hIso.symm.image_mono h }
  let eL₀ : BKSet P₀ ≃o LowerSet VPoset3 := bkSetOrderIsoLowerSet ℚ VPoset3
  have hcard : Nat.card {J : BKSet P // SupIrred J} = 3 := by
    have h1 : {J : BKSet P₀ // SupIrred J} ≃o {J : BKSet P // SupIrred J} :=
      { toFun := fun J ↦ ⟨hBK_iso J.1, (hBK_iso.supIrred_iff (x := J.1)).mpr J.2⟩
        invFun := fun J ↦ ⟨hBK_iso.symm J.1, (hBK_iso.symm.supIrred_iff (x := J.1)).mpr J.2⟩
        left_inv := fun J ↦ by ext1; exact hBK_iso.left_inv J.1
        right_inv := fun J ↦ by ext1; exact hBK_iso.right_inv J.1
        map_rel_iff' := hBK_iso.map_rel_iff' }
    have h2 : {J : BKSet P₀ // SupIrred J} ≃o VPoset3 :=
      { toFun := fun J ↦ ((supIrred_lowerSet_iff (eL₀ J.1)).mp
          ((eL₀.supIrred_iff (x := J.1)).mpr J.2)).choose
        invFun := fun a ↦ ⟨eL₀.symm (LowerSet.Iic a),
          (eL₀.symm.supIrred_iff (x := LowerSet.Iic a)).mpr (supIrred_lowerSet_Iic a)⟩
        left_inv := fun J ↦ by
          ext1
          have h := ((supIrred_lowerSet_iff (eL₀ J.1)).mp
            ((eL₀.supIrred_iff (x := J.1)).mpr J.2)).choose_spec
          exact eL₀.injective h.symm
        right_inv := fun a ↦
          (supIrredLowerSetOrderIso VPoset3).right_inv a
        map_rel_iff' := by
          intro J₁ J₂
          exact (supIrredLowerSetOrderIso VPoset3).map_rel_iff'
            (a := ⟨eL₀ J₁.1, (eL₀.supIrred_iff (x := J₁.1)).mpr J₁.2⟩)
            (b := ⟨eL₀ J₂.1, (eL₀.supIrred_iff (x := J₂.1)).mpr J₂.2⟩) }
    rw [← Nat.card_congr h1.toEquiv, Nat.card_congr h2.toEquiv, Nat.card_eq_fintype_card]
    rfl
  obtain ⟨π, _, _⟩ := existsUnique_bkPartition P
  exact ⟨hPBK, hPBK.toIsIndep, hcard, exists_maximal_bkFiltration P, ⟨π⟩,
    fun F ↦ dualSubspaceStratum_nonempty_of_infinite Set.finite_univ vPoset3SubspacesFin3 _ F⟩

private example :
    let _ : TopologicalSpace (Fin 3 → ℚ) := Module.zariskiTopology ℚ (Fin 3 → ℚ)
    let Q := Polymatroid.ofDualSubspaces Set.univ Set.finite_univ vPoset3SubspacesFin3
      (fun _ _ ↦ inferInstance)
    Pairwise (Disjoint on (dualSubspaceStratum Set.univ vPoset3SubspacesFin3
      (hE := Set.finite_univ) (hL := fun _ _ ↦ inferInstance))) ∧
      (⋃ F : Q.Flat, dualSubspaceStratum Set.univ vPoset3SubspacesFin3 F) = Set.univ ∧
      (∀ F : Q.Flat, (dualSubspaceStratum Set.univ vPoset3SubspacesFin3 F).Nonempty) ∧
      (∀ F : Q.Flat,
        Topology.IsConstructible (dualSubspaceStratum Set.univ vPoset3SubspacesFin3 F)) ∧
      (∀ F : Q.Flat,
        _root_.closure (dualSubspaceStratum Set.univ vPoset3SubspacesFin3 F) =
          ⋂ i ∈ (F : Set (Fin 3)), (vPoset3SubspacesFin3 i : Set (Fin 3 → ℚ))) := by
  have h := dualSubspaceStratum_zariski_partition Set.finite_univ vPoset3SubspacesFin3
    (fun _ _ ↦ inferInstance)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end NonVacuity

end

end Papers.arxiv_2509_02963
