module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09471.AlgebraicProps
public import Papers.arxiv_2504_09471.ReflexiveSemigroup
import Mathlib.Tactic.NormNum

/-!
# CSA Embedding, Orbital Completion Bijection, and Cayley Table Correspondence

This module formalizes:
1. The embedding `Φ` (`phiOfAtoms`) of Complete Sequential Addition (CSA) over a non-void
   pairwise atom-disjoint `OIE` basis (`IsCSABasis`) into `DisjointUnionSemigroup n`, Cayley
   table Properties 1–4, Full CSA Diagram counts (`n = 5`, `n = 7`), and the self-referential
   absorption witness (`oieDrA`).
2. The direct Section 8.1.2–8.1.3 orbital-completion construction: abstract special `OIES`
   assumptions (`IsSpecialOIES`), the `2 ^ n`-element quotient orbital-completion set
   `P_{⊕}(oieS_special)` (`orbitalCompletionSet`, `orbitalCompletionFinset`, `OrbitalCompletion`),
   the bijection `Ψ : DisjointUnionSemigroup n → OrbitalCompletion oies α β` (`psiMap`,
   `psiMap_bijective`), the repaired induced binary operation (`orbitalMul`, `orbitalSemigroup`,
   `psiMap_mul`), the bridge from `IsCSABasis` (`isSpecialOIES_of_isCSABasis`, `phiOfAtoms_psiMap`),
   and a counterexample (`erratum4_literalInducedOp_not_associative_and_not_hom`) to the literal
   set-union `eq:induced_op` on overlapping subsets.

## Main declarations

- `IsCSABasis`, `IsGeneratedOIE`, `phiOfAtoms`, `csaSubset`, `phiOfAtoms_hom`,
  `phiOfAtoms_csaSubset_bijective`, `csa_cayley_table_correspondence`.
- `IsSpecialOIES`, `orbitalRep`, `orbitalClass`, `orbitalCompletionFinset`,
  `orbitalCompletionSet`, `orbitalCompletionSet_eq`, `orbitalCompletionFinset_card`.
- `OrbitalCompletion`, `psiMap`, `psiMap_bijective`, `oieConstituents`, `orbitalZero`,
  `orbitalMul`, `orbitalSemigroup`, `psiMap_zero`, `psiMap_mul`, `isSpecialOIES_of_isCSABasis`,
  `threeDoctors_isSpecialOIES`, `phiOfAtoms_psiMap`, `literalInducedOp`,
  `erratum4_literalInducedOp_not_associative_and_not_hom`.
- `fullCSADiagram5_counts`, `fullCSADiagram7_counts`, `oieDrA_self_add_eq_void`.

## Source correspondence

- `sections/8fullCsaDiagram/8_1_2specialOIES.tex` & `sections/8fullCsaDiagram/8_1_3bijection.tex`
  (arXiv:2504.09471v8): `IsSpecialOIES`, `P_{⊕}(oieS_special)` (`eq:orbital_P`), `Ψ`
  (`eq:bijection_Psi`), induced operation `*` (`eq:induced_op` and disjoint-constituent repair),
  Cayley table Properties 1–4, and Full CSA Diagram counts (`n = 5`, `n = 7`).
- `sections/8fullCsaDiagram/8_2apps.tex` (arXiv:2504.09471v8): referential distinctness (`"Dr.A"`).
-/

public section

namespace Papers.arxiv_2504_09471

universe u v

section CSABasisAndEmbedding

/-- Basis assumptions for embedding CSA over `oies : Fin n → OIE T A` on common natural domain
`[α, β]` into `DisjointUnionSemigroup n`. -/
def IsCSABasis {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) : Prop :=
  0 < n ∧ (∀ i : Fin n, HasNaturalBounds (oies i) α β) ∧
    (∀ i : Fin n, (oies i).atoms.Nonempty) ∧
    Set.univ.PairwiseDisjoint (fun i ↦ (oies i).atoms)

/-- Any `(α, β) ∈ o.intervals` with all intervals in `[α, β]` yields `HasNaturalBounds`. -/
lemma hasNaturalBounds_of_mem_intervals {T : Type u} [LinearOrder T] {A : Type v}
    {o : OIE T A} {α β : T} (hne : o ≠ OIE.oieVoid) (hmem : (α, β) ∈ o.intervals)
    (hbd : ∀ p ∈ o.intervals, α ≤ p.1 ∧ p.2 ≤ β) : HasNaturalBounds o α β :=
  ⟨hne, ⟨⟨(α, β), hmem, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact (hbd p hp).1⟩,
    ⟨⟨(α, β), hmem, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact (hbd p hp).2⟩⟩

/-- Positive-length pairwise atom-disjoint families on `[α, β]` yield non-void `completeSeqAdd`
results preserving `HasNaturalBounds _ α β` with union of operand atoms. -/
theorem completeSeqAdd_of_hasNaturalBounds {T : Type u} [LinearOrder T] {A : Type v}
    {m : ℕ} (hm : 0 < m) {f : Fin m → OIE T A} {α β : T}
    (hnb : ∀ k : Fin m, HasNaturalBounds (f k) α β)
    (hdisj : Set.univ.PairwiseDisjoint (fun k ↦ (f k).atoms)) (π : IdxTuple m) :
    completeSeqAdd f ∅ π α β ≠ OIE.oieVoid ∧
      HasNaturalBounds (completeSeqAdd f ∅ π α β) α β ∧
      (completeSeqAdd f ∅ π α β).atoms = ⋃ k : Fin m, (f k).atoms := by
  have h1 : ¬ (HasAtomConflict f ∨ HasVoidOperand f) :=
    not_or.mpr ⟨fun h ↦ h hdisj, fun ⟨k, hk⟩ ↦ (hnb k).1 hk⟩
  have hbd : ∀ k : Fin m, ∀ p ∈ (f k).intervals, α ≤ p.1 ∧ p.2 ≤ β := fun k p hp ↦
    ⟨(hnb k).2.1.2 ⟨p, hp, rfl⟩, (hnb k).2.2.2 ⟨p, hp, rfl⟩⟩
  let pFun : Fin m → T × T := fun k ↦ Classical.choose (hnb (π k)).2.1.1
  let qFun : Fin m → T × T := fun k ↦ Classical.choose (hnb (π k)).2.2.1
  let lMin := List.ofFn pFun
  let lMax := List.ofFn qFun
  have hpMem : ∀ k, pFun k ∈ (f (π k)).intervals :=
    fun k ↦ (Classical.choose_spec (hnb (π k)).2.1.1).1
  have hpFst : ∀ k, (pFun k).1 = α := fun k ↦ (Classical.choose_spec (hnb (π k)).2.1.1).2
  have hqMem : ∀ k, qFun k ∈ (f (π k)).intervals :=
    fun k ↦ (Classical.choose_spec (hnb (π k)).2.2.1).1
  have hqSnd : ∀ k, (qFun k).2 = β := fun k ↦ (Classical.choose_spec (hnb (π k)).2.2.1).2
  have hMkFs : ∀ s : Fin m → T × T, (∀ k, s k ∈ (f (π k)).intervals) →
      List.ofFn s ∈ feasibleTuples f ∅ π ∧ ∀ p ∈ List.ofFn s, α ≤ p.1 ∧ p.2 ≤ β :=
    fun s hs ↦ ⟨⟨(natIsoCP_mem_iff _ _ _).mpr ⟨hm, List.length_ofFn, fun k ↦ by simp [hs k]⟩,
      fun ⟨_, _, h⟩ ↦ h⟩, fun p hp ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp; exact hbd (π k) (s k) (hs k)⟩
  have hlMin := hMkFs pFun hpMem
  have hlMax := hMkFs qFun hqMem
  have hwMin : ∀ k : Fin m, ∃ l ∈ { l ∈ feasibleTuples f ∅ π |
      l.length = m ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β },
      ∃ h : l.length = m, (l[k.1]'(h ▸ k.2)).1 = α := fun k ↦
    ⟨lMin, ⟨hlMin.1, List.length_ofFn, hlMin.2⟩, List.length_ofFn, by simp [lMin, hpFst k]⟩
  have hwMax : ∀ k : Fin m, ∃ l ∈ { l ∈ feasibleTuples f ∅ π |
      l.length = m ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β },
      ∃ h : l.length = m, (l[k.1]'(h ▸ k.2)).2 = β := fun k ↦
    ⟨lMax, ⟨hlMax.1, List.length_ofFn, hlMax.2⟩, List.length_ofFn, by simp [lMax, hqSnd k]⟩
  have hlMin_flt : lMin ∈ domainFilteredSubset m α β (feasibleTuples f ∅ π) :=
    domainFilteredSubset_mem_iff.mpr ⟨hm, hlMin.1, List.length_ofFn, hlMin.2, hwMin, hwMax⟩
  have hlMax_flt : lMax ∈ domainFilteredSubset m α β (feasibleTuples f ∅ π) :=
    domainFilteredSubset_mem_iff.mpr ⟨hm, hlMax.1, List.length_ofFn, hlMax.2, hwMin, hwMax⟩
  have h2 : ¬ (feasibleTuples f ∅ π = ∅ ∨
      domainFilteredSubset m α β (feasibleTuples f ∅ π) = ∅) := by
    rintro (h | h)
    · rw [h] at hlMin; exact hlMin.1
    · rw [h] at hlMin_flt; exact hlMin_flt
  have hmk := completeSeqAdd_eq_mk f ∅ π α β hm h1 h2
  have hne : completeSeqAdd f ∅ π α β ≠ OIE.oieVoid := fun heq ↦ by
    have hlen := congrArg (fun o : OIE T A ↦ o.components.length) heq
    rw [hmk] at hlen; simp at hlen; omega
  have hlMin_ne : lMin ≠ [] := List.ne_nil_of_length_pos (by simp [lMin, hm])
  have hlMax_ne : lMax ≠ [] := List.ne_nil_of_length_pos (by simp [lMax, hm])
  refine ⟨hne, ⟨hne, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · refine ⟨bound2tuple lMin hlMin_ne, hmk ▸ ⟨lMin, hlMin_flt, hlMin_ne, rfl⟩, ?_⟩
    obtain ⟨_, hp_mem, hp_eq⟩ := exists_mem_fst_eq_listMinFirst lMin hlMin_ne
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp_mem; exact hp_eq.symm.trans (hpFst k)
  · rintro _ ⟨p, hp_int, rfl⟩; rw [hmk] at hp_int
    obtain ⟨l, hl_flt, hl_ne, rfl⟩ := hp_int
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_fst_eq_listMinFirst l hl_ne
    rw [bound2tuple_def, ← hq_eq]
    exact ((domainFilteredSubset_mem_iff.mp hl_flt).2.2.2.1 q hq_mem).1
  · refine ⟨bound2tuple lMax hlMax_ne, hmk ▸ ⟨lMax, hlMax_flt, hlMax_ne, rfl⟩, ?_⟩
    obtain ⟨_, hq_mem, hq_eq⟩ := exists_mem_snd_eq_listMaxSecond lMax hlMax_ne
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq_mem; exact hq_eq.symm.trans (hqSnd k)
  · rintro _ ⟨p, hp_int, rfl⟩; rw [hmk] at hp_int
    obtain ⟨l, hl_flt, hl_ne, rfl⟩ := hp_int
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_snd_eq_listMaxSecond l hl_ne
    rw [bound2tuple_def, ← hq_eq]
    exact ((domainFilteredSubset_mem_iff.mp hl_flt).2.2.2.1 q hq_mem).2
  · rw [hmk]; simp only [OIE.atoms_mk]; ext a; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨π k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨π.symm k, by simpa using hk⟩⟩

private lemma ne_void_of_atom_mem {T : Type u} {A : Type v} {o : OIE T A} {a : A}
    (ha : a ∈ o.atoms) : o ≠ OIE.oieVoid := fun h ↦ by simp [h] at ha

/-- Non-vacuity witness: the Three Doctors family `![oieDrA, oieDrB, oieDrC]` forms a CSA basis
on `[0, 22]`. -/
theorem threeDoctors_isCSABasis : IsCSABasis ![oieDrA, oieDrB, oieDrC] 0 22 := by
  refine ⟨by decide, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · refine ⟨ne_void_of_atom_mem (a := "Dr_A") (Set.mem_singleton _),
        ⟨⟨(0, 1), Or.inl rfl, rfl⟩, ?_⟩, ⟨⟨(21, 22), Or.inr rfl, rfl⟩, ?_⟩⟩ <;>
        · rintro _ ⟨p, (rfl | rfl), rfl⟩ <;> norm_num
    · refine ⟨ne_void_of_atom_mem (a := "Dr_B") (Set.mem_singleton _),
        ⟨⟨(0, 1), Or.inl rfl, rfl⟩, ?_⟩, ⟨⟨(20, 22), Or.inr (Or.inr rfl), rfl⟩, ?_⟩⟩ <;>
        · rintro _ ⟨p, (rfl | rfl | rfl), rfl⟩ <;> norm_num
    · refine ⟨ne_void_of_atom_mem (a := "Dr_C") (Set.mem_singleton _),
        ⟨⟨(0, 1), Or.inl rfl, rfl⟩, ?_⟩, ⟨⟨(19, 22), Or.inr rfl, rfl⟩, ?_⟩⟩ <;>
        · rintro _ ⟨p, (rfl | rfl), rfl⟩ <;> norm_num
  · fin_cases i <;> exact ⟨_, Set.mem_singleton _⟩
  · intro i _ j _ hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact Set.disjoint_singleton.mpr (by decide)

/-- Injectivity of indexed atom unions over nonempty pairwise-disjoint atom sets. -/
theorem iUnion_atoms_injective {T : Type u} {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    (hne : ∀ i : Fin n, (oies i).atoms.Nonempty)
    (hdisj : Set.univ.PairwiseDisjoint (fun i ↦ (oies i).atoms))
    {S₁ S₂ : Finset (Fin n)} (h : (⋃ i ∈ S₁, (oies i).atoms) = ⋃ i ∈ S₂, (oies i).atoms) :
    S₁ = S₂ := by
  have sub : ∀ A₁ A₂ : Finset (Fin n),
      (⋃ i ∈ A₁, (oies i).atoms) ⊆ ⋃ i ∈ A₂, (oies i).atoms → A₁ ⊆ A₂ := fun A₁ A₂ hsub i hi ↦ by
    obtain ⟨a, ha⟩ := hne i
    have ha₂ := hsub (Set.mem_biUnion hi ha); rw [Set.mem_iUnion₂] at ha₂
    obtain ⟨j, hj, haj⟩ := ha₂
    by_cases hij : i = j; · rwa [hij]
    · exact False.elim (Set.disjoint_left.mp (hdisj trivial trivial hij) ha haj)
  exact Finset.Subset.antisymm (sub S₁ S₂ (le_of_eq h)) (sub S₂ S₁ (le_of_eq h.symm))

/-- Canonical mapping `Φ` sending `OIE.oieVoid` to `0` and any non-void `OIE` with atom set
`⋃ i ∈ S, (oies i).atoms` (`S.Nonempty`) to `.elem S hS` in `DisjointUnionSemigroup n`. -/
noncomputable def phiOfAtoms {T : Type u} {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (o : OIE T A) : DisjointUnionSemigroup n := by
  classical
  exact if o = OIE.oieVoid then 0
    else if h : ∃ S : Finset (Fin n), S.Nonempty ∧ o.atoms = ⋃ i ∈ S, (oies i).atoms then
      .elem h.choose h.choose_spec.1
    else 0

/-- `Φ` sends `OIE.oieVoid` to `0` (`v_abs`). -/
@[simp]
theorem phiOfAtoms_void {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A) :
    phiOfAtoms oies OIE.oieVoid = 0 := by
  classical
  unfold phiOfAtoms; simp

/-- Evaluation of `phiOfAtoms` on a non-void `OIE` representing nonempty `S` over a basis. -/
theorem phiOfAtoms_eq_elem {T : Type u} {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    (hne_at : ∀ i : Fin n, (oies i).atoms.Nonempty)
    (hdisj : Set.univ.PairwiseDisjoint (fun i ↦ (oies i).atoms))
    {o : OIE T A} (hvoid : o ≠ OIE.oieVoid) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hat : o.atoms = ⋃ i ∈ S, (oies i).atoms) :
    phiOfAtoms oies o = .elem S hS := by
  classical
  have hex : ∃ S' : Finset (Fin n), S'.Nonempty ∧ o.atoms = ⋃ i ∈ S', (oies i).atoms :=
    ⟨S, hS, hat⟩
  unfold phiOfAtoms; simp only [hvoid, ↓reduceIte, hex, ↓reduceDIte]
  rw [DisjointUnionSemigroup.elem_inj]
  exact iUnion_atoms_injective hne_at hdisj (hex.choose_spec.2.symm.trans hat)

/-- `Φ` maps each basis element `oies i` to the canonical generator `duGen n i`. -/
theorem phiOfAtoms_basis_elem {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) (i : Fin n) :
    phiOfAtoms oies (oies i) = duGen n i :=
  phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 (hbasis.2.1 i).1 (Finset.singleton_nonempty i)
    (by simp)

/-- `phiOfAtoms` is invariant under permutational equivalence `PermEquiv`. -/
theorem phiOfAtoms_permEquiv {T : Type u} {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) {o₁ o₂ : OIE T A} (hp : PermEquiv o₁ o₂) :
    phiOfAtoms oies o₁ = phiOfAtoms oies o₂ := by
  classical
  obtain ⟨hv, _, _, hat⟩ := permEquiv_invariants hp
  by_cases h1 : o₁ = OIE.oieVoid
  · rw [h1, hv.mp h1]
  · have h2 : o₂ ≠ OIE.oieVoid := fun h ↦ h1 (hv.mpr h)
    unfold phiOfAtoms; simp only [h1, h2, ↓reduceIte, hat]

/-- Predicate for an `OIE` in the CSA closure generated by basis `oies` on `[α, β]`. -/
def IsGeneratedOIE {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (o : OIE T A) : Prop :=
  o = OIE.oieVoid ∨
    (HasNaturalBounds o α β ∧
      ∃ S : Finset (Fin n), S.Nonempty ∧ o.atoms = ⋃ i ∈ S, (oies i).atoms)

theorem isGeneratedOIE_basis {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) (i : Fin n) :
    IsGeneratedOIE oies α β (oies i) :=
  Or.inr ⟨hbasis.2.1 i, {i}, Finset.singleton_nonempty i, by simp⟩

/-- Applying `completeSeqAdd` to any nonempty subset `S` of a CSA basis produces a generated `OIE`
whose `phiOfAtoms` image equals `subsetProd (duGen n) S`. -/
theorem phiOfAtoms_subset_add {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {S : Finset (Fin n)} (hS : S.Nonempty) (e : Fin S.card ≃ S) (π : IdxTuple S.card) :
    IsGeneratedOIE oies α β (completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β) ∧
      phiOfAtoms oies (completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β) =
        subsetProd (duGen n) S := by
  have hm : 0 < S.card := Finset.card_pos.mpr hS
  have hdisj : Set.univ.PairwiseDisjoint (fun k : Fin S.card ↦ (oies (e k).1).atoms) :=
    fun k₁ _ k₂ _ hk ↦ hbasis.2.2.2 trivial trivial fun heq ↦ hk (e.injective (Subtype.ext heq))
  obtain ⟨hne, hnb_res, hat_res⟩ :=
    completeSeqAdd_of_hasNaturalBounds hm (fun k ↦ hbasis.2.1 (e k).1) hdisj π
  have hat_eq : (completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β).atoms =
      ⋃ i ∈ S, (oies i).atoms := by
    rw [hat_res]; ext a; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e k).1, (e k).2, hk⟩,
      fun ⟨i, hi, ha⟩ ↦ ⟨e.symm ⟨i, hi⟩, by simpa using ha⟩⟩
  refine ⟨Or.inr ⟨hnb_res, S, hS, hat_eq⟩, ?_⟩
  rw [phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 hne hS hat_eq, du_subsetProd_of_nonempty hS]

/-- Canonical CSA subset realization over `S : Finset (Fin n)` (`OIE.oieVoid` when `S = ∅`). -/
noncomputable def csaSubset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (S : Finset (Fin n)) : OIE T A := by
  classical
  exact if S.Nonempty then
    completeSeqAdd (fun k ↦ oies (((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1))
      ∅ 1 α β
  else OIE.oieVoid

theorem isGeneratedOIE_csaSubset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) (S : Finset (Fin n)) :
    IsGeneratedOIE oies α β (csaSubset oies α β S) := by
  classical
  unfold csaSubset; by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte]
    exact (phiOfAtoms_subset_add hbasis hS
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm 1).1
  · simp only [hS, ↓reduceIte]; exact Or.inl rfl

theorem phiOfAtoms_csaSubset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) (S : Finset (Fin n)) :
    phiOfAtoms oies (csaSubset oies α β S) = subsetProd (duGen n) S := by
  classical
  unfold csaSubset; by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte]
    exact (phiOfAtoms_subset_add hbasis hS
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm 1).2
  · simp only [hS, ↓reduceIte, phiOfAtoms_void]
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, subsetProd_empty]

private theorem binary_disjoint_add_spec {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {o₁ o₂ : OIE T A} (hnb₁ : HasNaturalBounds o₁ α β) (hnb₂ : HasNaturalBounds o₂ α β)
    {S₁ S₂ : Finset (Fin n)} (hat₁ : o₁.atoms = ⋃ i ∈ S₁, (oies i).atoms)
    (hat₂ : o₂.atoms = ⋃ i ∈ S₂, (oies i).atoms) (hdisj : Disjoint S₁ S₂) (π : IdxTuple 2) :
    completeSeqAdd ![o₁, o₂] ∅ π α β ≠ OIE.oieVoid ∧
      HasNaturalBounds (completeSeqAdd ![o₁, o₂] ∅ π α β) α β ∧
      (completeSeqAdd ![o₁, o₂] ∅ π α β).atoms = ⋃ i ∈ S₁ ∪ S₂, (oies i).atoms := by
  have hat_disj : Disjoint o₁.atoms o₂.atoms := by
    rw [Set.disjoint_left]; intro a ha₁ ha₂
    rw [hat₁, Set.mem_iUnion₂] at ha₁; rw [hat₂, Set.mem_iUnion₂] at ha₂
    obtain ⟨i, hi, hai⟩ := ha₁; obtain ⟨j, hj, haj⟩ := ha₂
    exact Set.disjoint_left.mp
      (hbasis.2.2.2 trivial trivial fun h : i = j ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj))
      hai haj
  have hnb2 : ∀ k : Fin 2, HasNaturalBounds (![o₁, o₂] k) α β := fun k ↦ by
    fin_cases k <;> assumption
  have hdisj2 : Set.univ.PairwiseDisjoint (fun k : Fin 2 ↦ (![o₁, o₂] k).atoms) := by
    intro i _ j _ hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hat_disj | exact hat_disj.symm
  obtain ⟨hne, hnb_res, hat_res⟩ := completeSeqAdd_of_hasNaturalBounds (by decide) hnb2 hdisj2 π
  refine ⟨hne, hnb_res, ?_⟩
  rw [hat_res]; ext a
  simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hat₁, hat₂, Finset.mem_union]
  exact ⟨by rintro (⟨i, hi, ha⟩ | ⟨j, hj, ha⟩) <;> exact ⟨_, by simp [*], ha⟩,
    fun ⟨i, hi, ha⟩ ↦ by rcases hi with hi | hi <;> [left; right] <;> exact ⟨i, hi, ha⟩⟩

private theorem binary_nonDisjoint_add_void {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {o₁ o₂ : OIE T A} {S₁ S₂ : Finset (Fin n)} (hat₁ : o₁.atoms = ⋃ i ∈ S₁, (oies i).atoms)
    (hat₂ : o₂.atoms = ⋃ i ∈ S₂, (oies i).atoms) (hnd : ¬ Disjoint S₁ S₂) (π : IdxTuple 2) :
    completeSeqAdd ![o₁, o₂] ∅ π α β = OIE.oieVoid := by
  rw [Finset.disjoint_left] at hnd; push Not at hnd
  obtain ⟨k, hk₁, hk₂⟩ := hnd; obtain ⟨a, ha⟩ := hbasis.2.2.1 k
  refine completeSeqAdd_eq_void_of_conflict ![o₁, o₂] ∅ π α β ((hasAtomConflict_iff _).mpr ?_)
  refine ⟨0, 1, by decide, Set.not_disjoint_iff.mpr ⟨a, ?_, ?_⟩⟩
  · rw [Matrix.cons_val_zero, hat₁]; exact Set.mem_biUnion hk₁ ha
  · rw [Matrix.cons_val_one, Matrix.cons_val_zero, hat₂]; exact Set.mem_biUnion hk₂ ha

/-- Binary `completeSeqAdd` preserves `IsGeneratedOIE`. -/
theorem isGeneratedOIE_completeSeqAdd {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {o₁ o₂ : OIE T A} (ho₁ : IsGeneratedOIE oies α β o₁) (ho₂ : IsGeneratedOIE oies α β o₂)
    (π : IdxTuple 2) :
    IsGeneratedOIE oies α β (completeSeqAdd ![o₁, o₂] ∅ π α β) := by
  rcases ho₁ with rfl | ⟨hnb₁, S₁, hS₁, hat₁⟩
  · rw [completeSeqAdd_eq_void_of_void_mem ![OIE.oieVoid, o₂] ∅ π α β ⟨0, rfl⟩]; exact Or.inl rfl
  · rcases ho₂ with rfl | ⟨hnb₂, S₂, _, hat₂⟩
    · rw [completeSeqAdd_eq_void_of_void_mem ![o₁, OIE.oieVoid] ∅ π α β ⟨1, rfl⟩]; exact Or.inl rfl
    · by_cases hdisj : Disjoint S₁ S₂
      · obtain ⟨_, hnb_res, hat_union⟩ :=
          binary_disjoint_add_spec hbasis hnb₁ hnb₂ hat₁ hat₂ hdisj π
        exact Or.inr ⟨hnb_res, S₁ ∪ S₂, Finset.Nonempty.inl hS₁, hat_union⟩
      · rw [binary_nonDisjoint_add_void hbasis hat₁ hat₂ hdisj π]; exact Or.inl rfl

/-- Operation preservation (`Φ(a ⊕ b) = Φ(a) ⊘ Φ(b)`) on generated `OIE`s
(`sections/8fullCsaDiagram/8_1_3bijection.tex`). -/
theorem phiOfAtoms_hom {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {o₁ o₂ : OIE T A} (ho₁ : IsGeneratedOIE oies α β o₁) (ho₂ : IsGeneratedOIE oies α β o₂)
    (π : IdxTuple 2) :
    phiOfAtoms oies (completeSeqAdd ![o₁, o₂] ∅ π α β) =
      phiOfAtoms oies o₁ * phiOfAtoms oies o₂ := by
  rcases ho₁ with rfl | ⟨hnb₁, S₁, hS₁, hat₁⟩
  · rw [completeSeqAdd_eq_void_of_void_mem ![OIE.oieVoid, o₂] ∅ π α β ⟨0, rfl⟩,
      phiOfAtoms_void, zero_mul]
  · rcases ho₂ with rfl | ⟨hnb₂, S₂, hS₂, hat₂⟩
    · rw [completeSeqAdd_eq_void_of_void_mem ![o₁, OIE.oieVoid] ∅ π α β ⟨1, rfl⟩,
        phiOfAtoms_void, mul_zero]
    · rw [phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 hnb₁.1 hS₁ hat₁,
        phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 hnb₂.1 hS₂ hat₂,
        DisjointUnionSemigroup.elem_mul_elem]
      by_cases hdisj : Disjoint S₁ S₂
      · simp only [hdisj, ↓reduceIte]
        obtain ⟨hne, _, hat_union⟩ :=
          binary_disjoint_add_spec hbasis hnb₁ hnb₂ hat₁ hat₂ hdisj π
        exact phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 hne (Finset.Nonempty.inl hS₁) hat_union
      · simp only [hdisj, ↓reduceIte]
        rw [binary_nonDisjoint_add_void hbasis hat₁ hat₂ hdisj π, phiOfAtoms_void]; rfl

/-- Binary CSA of basis elements `oies i`, `oies j` maps to `duGen n i * duGen n j` and yields
`OIE.oieVoid` iff `i = j`. -/
theorem phiOfAtoms_basis_pair_mul {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    (i j : Fin n) (π : IdxTuple 2) :
    phiOfAtoms oies (completeSeqAdd ![oies i, oies j] ∅ π α β) = duGen n i * duGen n j ∧
      (completeSeqAdd ![oies i, oies j] ∅ π α β = OIE.oieVoid ↔ i = j) := by
  refine ⟨?_, ?_⟩
  · rw [phiOfAtoms_hom hbasis (isGeneratedOIE_basis hbasis i) (isGeneratedOIE_basis hbasis j) π,
      phiOfAtoms_basis_elem hbasis i, phiOfAtoms_basis_elem hbasis j]
  · constructor
    · intro hvoid; by_contra hij
      have hmul : duGen n i * duGen n j = 0 := by
        rw [← phiOfAtoms_basis_elem hbasis i, ← phiOfAtoms_basis_elem hbasis j,
          ← phiOfAtoms_hom hbasis (isGeneratedOIE_basis hbasis i)
            (isGeneratedOIE_basis hbasis j) π, hvoid, phiOfAtoms_void]
      exact hij ((singletonTableEntry_eq_zero_iff n (i, j)).mp hmul)
    · rintro rfl
      exact completeSeqAdd_sameOIE_eq_void ![oies i, oies i] ∅ π α β (i := 0) (j := 1)
        (by decide) rfl (Or.inr (hbasis.2.2.1 i))

end CSABasisAndEmbedding

section CayleyCorrespondenceAndDiagrams

/-- Property 1 (left absorption): `OIE.oieVoid` in column 0 yields `OIE.oieVoid` and maps to `0`. -/
theorem void_absorb_left_add {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (o : OIE T A) (infeas : Set (Fin 2 → T × T))
    (π : IdxTuple 2) (α β : T) :
    completeSeqAdd ![OIE.oieVoid, o] infeas π α β = OIE.oieVoid ∧
      phiOfAtoms oies (completeSeqAdd ![OIE.oieVoid, o] infeas π α β) = 0 := by
  have h := completeSeqAdd_eq_void_of_void_mem ![OIE.oieVoid, o] infeas π α β ⟨0, rfl⟩
  exact ⟨h, by rw [h, phiOfAtoms_void]⟩

/-- Property 1 (right absorption): `OIE.oieVoid` in row 0 yields `OIE.oieVoid` and maps to `0`. -/
theorem void_absorb_right_add {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (o : OIE T A) (infeas : Set (Fin 2 → T × T))
    (π : IdxTuple 2) (α β : T) :
    completeSeqAdd ![o, OIE.oieVoid] infeas π α β = OIE.oieVoid ∧
      phiOfAtoms oies (completeSeqAdd ![o, OIE.oieVoid] infeas π α β) = 0 := by
  have h := completeSeqAdd_eq_void_of_void_mem ![o, OIE.oieVoid] infeas π α β ⟨1, rfl⟩
  exact ⟨h, by rw [h, phiOfAtoms_void]⟩

/-- Property 2 (diagonal reflexive absorption): `a ⊕ a = oieVoid` matching `Φ(a) ⊘ Φ(a) = 0`. -/
theorem binary_self_add_eq_void {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) {o : OIE T A} (ho : o = OIE.oieVoid ∨ o.atoms.Nonempty)
    (infeas : Set (Fin 2 → T × T)) (π : IdxTuple 2) (α β : T) :
    completeSeqAdd ![o, o] infeas π α β = OIE.oieVoid ∧
      phiOfAtoms oies (completeSeqAdd ![o, o] infeas π α β) = 0 ∧
      phiOfAtoms oies o * phiOfAtoms oies o = 0 := by
  have hvoid : completeSeqAdd ![o, o] infeas π α β = OIE.oieVoid :=
    completeSeqAdd_sameOIE_eq_void ![o, o] infeas π α β (i := 0) (j := 1) (by decide) rfl ho
  exact ⟨hvoid, by rw [hvoid, phiOfAtoms_void], ReflexiveAbsorbingSemigroup.mul_self _⟩

/-- Property 3 (symmetry): swapping binary operands produces permutationally equivalent CSA
results and identical semigroup products (`sections/8fullCsaDiagram/8_1_3bijection.tex`). -/
theorem binary_add_symm_permEquiv {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (o₁ o₂ : OIE T A) (α β : T) :
    PermEquiv (completeSeqAdd ![o₁, o₂] ∅ 1 α β) (completeSeqAdd ![o₂, o₁] ∅ 1 α β) ∧
      phiOfAtoms oies (completeSeqAdd ![o₁, o₂] ∅ 1 α β) =
        phiOfAtoms oies (completeSeqAdd ![o₂, o₁] ∅ 1 α β) ∧
      phiOfAtoms oies o₁ * phiOfAtoms oies o₂ = phiOfAtoms oies o₂ * phiOfAtoms oies o₁ := by
  have hswap : completeSeqAdd ![o₁, o₂] ∅ (Equiv.swap 0 1) α β =
      completeSeqAdd ![o₂, o₁] ∅ 1 α β := by
    have hconf_imp : ∀ x y : OIE T A, HasAtomConflict ![x, y] → HasAtomConflict ![y, x] := by
      intro x y h; rw [hasAtomConflict_iff] at h ⊢; obtain ⟨i, j, hij, hnd⟩ := h
      refine ⟨Equiv.swap 0 1 i, Equiv.swap 0 1 j,
        fun heq ↦ hij ((Equiv.swap 0 1).injective heq), ?_⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa [disjoint_comm] using hnd
    have hvoid_imp : ∀ x y : OIE T A, HasVoidOperand ![x, y] → HasVoidOperand ![y, x] :=
      fun x y ⟨k, hk⟩ ↦ ⟨Equiv.swap 0 1 k, by fin_cases k <;> simpa using hk⟩
    have hfs : feasibleTuples ![o₁, o₂] ∅ (Equiv.swap 0 1) = feasibleTuples ![o₂, o₁] ∅ 1 := by
      ext l; constructor <;> rintro ⟨hl, _⟩ <;> refine ⟨?_, fun ⟨_, _, h⟩ ↦ h⟩ <;>
        rw [natIsoCP_mem_iff] at hl ⊢ <;>
        exact ⟨hl.1, hl.2.1, fun k ↦ by have hk := hl.2.2 k; fin_cases k <;> simpa using hk⟩
    by_cases hc : HasAtomConflict ![o₁, o₂] ∨ HasVoidOperand ![o₁, o₂]
    · have hc' := Or.imp (hconf_imp o₁ o₂) (hvoid_imp o₁ o₂) hc
      rcases hc with hc₁ | hv₁ <;> rcases hc' with hc₂ | hv₂
      · rw [completeSeqAdd_eq_void_of_conflict ![o₁, o₂] ∅ _ α β hc₁,
          completeSeqAdd_eq_void_of_conflict ![o₂, o₁] ∅ _ α β hc₂]
      · rw [completeSeqAdd_eq_void_of_conflict ![o₁, o₂] ∅ _ α β hc₁,
          completeSeqAdd_eq_void_of_void_mem ![o₂, o₁] ∅ _ α β hv₂]
      · rw [completeSeqAdd_eq_void_of_void_mem ![o₁, o₂] ∅ _ α β hv₁,
          completeSeqAdd_eq_void_of_conflict ![o₂, o₁] ∅ _ α β hc₂]
      · rw [completeSeqAdd_eq_void_of_void_mem ![o₁, o₂] ∅ _ α β hv₁,
          completeSeqAdd_eq_void_of_void_mem ![o₂, o₁] ∅ _ α β hv₂]
    · have hnc : ¬ (HasAtomConflict ![o₂, o₁] ∨ HasVoidOperand ![o₂, o₁]) :=
        fun h ↦ hc (Or.imp (hconf_imp o₂ o₁) (hvoid_imp o₂ o₁) h)
      by_cases h2 : feasibleTuples ![o₁, o₂] ∅ (Equiv.swap 0 1) = ∅ ∨
          domainFilteredSubset 2 α β (feasibleTuples ![o₁, o₂] ∅ (Equiv.swap 0 1)) = ∅
      · have h2' : feasibleTuples ![o₂, o₁] ∅ 1 = ∅ ∨
            domainFilteredSubset 2 α β (feasibleTuples ![o₂, o₁] ∅ 1) = ∅ := by rwa [← hfs]
        rw [completeSeqAdd_eq_void_of_empty ![o₁, o₂] ∅ _ α β h2,
          completeSeqAdd_eq_void_of_empty ![o₂, o₁] ∅ _ α β h2']
      · have h2' : ¬ (feasibleTuples ![o₂, o₁] ∅ 1 = ∅ ∨
            domainFilteredSubset 2 α β (feasibleTuples ![o₂, o₁] ∅ 1) = ∅) := by rwa [← hfs]
        rw [completeSeqAdd_eq_mk ![o₁, o₂] ∅ _ α β (by decide) hc h2,
          completeSeqAdd_eq_mk ![o₂, o₁] ∅ _ α β (by decide) hnc h2']
        apply OIE.ext
        · simp only [OIE.components_mk]
          exact congrArg List.ofFn (funext fun k ↦ by fin_cases k <;> rfl)
        · simp only [OIE.details_mk, hfs]
        · simp only [OIE.intervals_mk, hfs]
        · simp only [OIE.atoms_mk]; ext a; simp only [Set.mem_iUnion]
          constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by fin_cases k <;> simpa using hk⟩
  have hpe : PermEquiv (completeSeqAdd ![o₁, o₂] ∅ 1 α β) (completeSeqAdd ![o₂, o₁] ∅ 1 α β) := by
    rw [← hswap]; exact completeSeqAdd_permEquiv ![o₁, o₂] ∅ 1 (Equiv.swap 0 1) α β
  exact ⟨hpe, phiOfAtoms_permEquiv oies hpe, mul_comm _ _⟩

/-- `S ↦ phiOfAtoms oies (csaSubset oies α β S)` is a bijection `Finset (Fin n) →
DisjointUnionSemigroup n`. -/
theorem phiOfAtoms_csaSubset_bijective {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) :
    Function.Bijective (fun S : Finset (Fin n) ↦ phiOfAtoms oies (csaSubset oies α β S)) := by
  have hfun : (fun S : Finset (Fin n) ↦ phiOfAtoms oies (csaSubset oies α β S)) =
      subsetProd (duGen n) := funext fun S ↦ phiOfAtoms_csaSubset hbasis S
  rw [hfun]
  refine ⟨fun A B hab ↦ ?_, fun x ↦ ?_⟩
  · by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · exact du_hasSubsetUniqueness n hA hB hab
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, subsetProd_empty] at hab
      exact False.elim (du_hasNonzeroSubsetProds n A hA hab)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, subsetProd_empty] at hab
      exact False.elim (du_hasNonzeroSubsetProds n B hB hab.symm)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.not_nonempty_iff_eq_empty.mp hB]
  · rcases du_isGeneratedBy n x with rfl | ⟨S, _, hS⟩
    · exact ⟨∅, subsetProd_empty (duGen n)⟩
    · exact ⟨S, hS⟩

/-- Binary CSA on `csaSubset` computes `disjointUnionTable n`. -/
theorem phiOfAtoms_csaSubset_table {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    (S₁ S₂ : Finset (Fin n)) :
    phiOfAtoms oies (completeSeqAdd ![csaSubset oies α β S₁, csaSubset oies α β S₂] ∅ 1 α β) =
      disjointUnionTable n S₁ S₂ := by
  rw [phiOfAtoms_hom hbasis (isGeneratedOIE_csaSubset hbasis S₁)
      (isGeneratedOIE_csaSubset hbasis S₂) 1,
    phiOfAtoms_csaSubset hbasis S₁, phiOfAtoms_csaSubset hbasis S₂]
  rfl

/-- Combined Cayley table correspondence (Properties 1–4 of
`sections/8fullCsaDiagram/8_1_3bijection.tex`) along `headers`. -/
theorem csa_cayley_table_correspondence {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    (headers : List (OIE T A)) (hn : 0 < headers.length)
    (h0 : headers[0] = OIE.oieVoid) (hgen : ∀ o ∈ headers, IsGeneratedOIE oies α β o) :
    let phiHeaders := headers.map (phiOfAtoms oies)
    (∀ i j : Fin headers.length,
      phiOfAtoms oies (completeSeqAdd ![headers[i], headers[j]] ∅ 1 α β) =
        cayleyTableEntry phiHeaders ⟨i.1, by simp [phiHeaders]⟩ ⟨j.1, by simp [phiHeaders]⟩) ∧
    (∀ j : Fin headers.length,
      completeSeqAdd ![headers[0], headers[j]] ∅ 1 α β = OIE.oieVoid ∧
      cayleyTableEntry phiHeaders ⟨0, by simp [phiHeaders, hn]⟩ ⟨j.1, by simp [phiHeaders]⟩ = 0) ∧
    (∀ i : Fin headers.length,
      completeSeqAdd ![headers[i], headers[0]] ∅ 1 α β = OIE.oieVoid ∧
      cayleyTableEntry phiHeaders ⟨i.1, by simp [phiHeaders]⟩ ⟨0, by simp [phiHeaders, hn]⟩ = 0) ∧
    (∀ i : Fin headers.length,
      completeSeqAdd ![headers[i], headers[i]] ∅ 1 α β = OIE.oieVoid ∧
      cayleyTableEntry phiHeaders ⟨i.1, by simp [phiHeaders]⟩ ⟨i.1, by simp [phiHeaders]⟩ = 0) ∧
    (∀ i j : Fin headers.length,
      PermEquiv (completeSeqAdd ![headers[i], headers[j]] ∅ 1 α β)
        (completeSeqAdd ![headers[j], headers[i]] ∅ 1 α β) ∧
      cayleyTableEntry phiHeaders ⟨i.1, by simp [phiHeaders]⟩ ⟨j.1, by simp [phiHeaders]⟩ =
        cayleyTableEntry phiHeaders ⟨j.1, by simp [phiHeaders]⟩ ⟨i.1, by simp [phiHeaders]⟩) ∧
    (∀ i j : Fin headers.length,
      IsGeneratedOIE oies α β (completeSeqAdd ![headers[i], headers[j]] ∅ 1 α β)) ∧
    (∀ s : DisjointUnionSemigroup n,
      ∃ o : OIE T A, IsGeneratedOIE oies α β o ∧ phiOfAtoms oies o = s) := by
  have hphi0 : (headers.map (phiOfAtoms oies))[0]'(by simp [hn]) = 0 := by simp [h0]
  have hmem : ∀ k : Fin headers.length, headers[k] ∈ headers := fun k ↦ List.getElem_mem k.isLt
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun s ↦ ?_⟩
  · change phiOfAtoms oies (completeSeqAdd ![headers[i], headers[j]] ∅ 1 α β) =
      (headers.map (phiOfAtoms oies))[i.1] * (headers.map (phiOfAtoms oies))[j.1]
    simp only [List.getElem_map]
    exact phiOfAtoms_hom hbasis (hgen _ (hmem i)) (hgen _ (hmem j)) 1
  · exact ⟨by simpa [h0] using (void_absorb_left_add oies headers[j] ∅ 1 α β).1,
      cayleyTable_first_row _ (by simp [hn]) hphi0 ⟨j.1, by simp⟩⟩
  · exact ⟨by simpa [h0] using (void_absorb_right_add oies headers[i] ∅ 1 α β).1,
      cayleyTable_first_col _ (by simp [hn]) hphi0 ⟨i.1, by simp⟩⟩
  · have hself : headers[i] = OIE.oieVoid ∨ headers[i].atoms.Nonempty := by
      rcases hgen _ (hmem i) with heq | ⟨_, _, ⟨k, hk⟩, hat⟩
      · exact Or.inl heq
      · obtain ⟨a, ha⟩ := hbasis.2.2.1 k; exact Or.inr ⟨a, hat ▸ Set.mem_biUnion hk ha⟩
    exact ⟨(binary_self_add_eq_void oies hself ∅ 1 α β).1, cayleyTable_diag _ ⟨i.1, by simp⟩⟩
  · exact ⟨(binary_add_symm_permEquiv oies headers[i] headers[j] α β).1,
      cayleyTable_symm _ ⟨i.1, by simp⟩ ⟨j.1, by simp⟩⟩
  · exact isGeneratedOIE_completeSeqAdd hbasis (hgen _ (hmem i)) (hgen _ (hmem j)) 1
  · obtain ⟨S, hS⟩ := (phiOfAtoms_csaSubset_bijective hbasis).2 s
    exact ⟨csaSubset oies α β S, isGeneratedOIE_csaSubset hbasis S, hS⟩

/-- Dimensions of the 5-dimensional Full CSA Diagram (`fig:5`, `pics/5.png`). -/
theorem fullCSADiagram5_counts :
    Fintype.card (DisjointUnionSemigroup 5) = 32 ∧
      Fintype.card (DisjointUnionSemigroup 5 × DisjointUnionSemigroup 5) = 1024 ∧
      (∑ k ∈ Finset.range 6, (layerFinsets 5 k).card) = 32 ∧
      (List.range 6).map (fun k ↦ (layerFinsets 5 k).card) = [1, 5, 10, 10, 5, 1] ∧
      (Finset.univ : Finset (Fin 5 × Fin 5)).card = 25 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun p ↦ singletonTableEntry 5 p = .zero)).card = 5 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun p ↦ singletonTableEntry 5 p ≠ .zero)).card = 20 ∧
      (((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun p ↦ singletonTableEntry 5 p ≠ .zero)).image
        (singletonTableEntry 5)).card = 10 := by
  refine ⟨?_, ?_, ?_, ?_, card_singletonTable_total 5, card_singletonTable_zero 5, ?_, ?_⟩
  · rw [DisjointUnionSemigroup.card_eq 5]; norm_num
  · rw [Fintype.card_prod, DisjointUnionSemigroup.card_eq 5]; norm_num
  · rw [sum_card_layerFinsets 5]; norm_num
  · simp_rw [card_layerFinsets]; decide
  · rw [card_singletonTable_nonzero 5]
  · rw [card_singletonTable_distinct_results 5]; decide

/-- Dimensions of the 7-dimensional Full CSA Diagram (`fig:7`, `pics/7.png`). -/
theorem fullCSADiagram7_counts :
    Fintype.card (DisjointUnionSemigroup 7) = 128 ∧
      Fintype.card (DisjointUnionSemigroup 7 × DisjointUnionSemigroup 7) = 16384 ∧
      (∑ k ∈ Finset.range 8, (layerFinsets 7 k).card) = 128 ∧
      (List.range 8).map (fun k ↦ (layerFinsets 7 k).card) = [1, 7, 21, 35, 35, 21, 7, 1] ∧
      (Finset.univ : Finset (Fin 7 × Fin 7)).card = 49 ∧
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun p ↦ singletonTableEntry 7 p = .zero)).card = 7 ∧
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun p ↦ singletonTableEntry 7 p ≠ .zero)).card = 42 ∧
      (((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun p ↦ singletonTableEntry 7 p ≠ .zero)).image
        (singletonTableEntry 7)).card = 21 := by
  refine ⟨?_, ?_, ?_, ?_, card_singletonTable_total 7, card_singletonTable_zero 7, ?_, ?_⟩
  · rw [DisjointUnionSemigroup.card_eq 7]; norm_num
  · rw [Fintype.card_prod, DisjointUnionSemigroup.card_eq 7]; norm_num
  · rw [sum_card_layerFinsets 7]; norm_num
  · simp_rw [card_layerFinsets]; decide
  · rw [card_singletonTable_nonzero 7]
  · rw [card_singletonTable_distinct_results 7]; decide

/-- Self-referential absorption witness (`"Dr.A and Dr.A"`, `sections/8fullCsaDiagram/8_2apps.tex`):
`completeSeqAdd ![oieDrA, oieDrA] ∅ 1 0 22 = OIE.oieVoid ≠ oieDrA`. -/
theorem oieDrA_self_add_eq_void :
    completeSeqAdd ![oieDrA, oieDrA] ∅ 1 0 22 = OIE.oieVoid ∧
      (OIE.oieVoid : OIE ℝ String) ≠ oieDrA ∧
      phiOfAtoms ![oieDrA, oieDrB, oieDrC] (completeSeqAdd ![oieDrA, oieDrA] ∅ 1 0 22) = 0 ∧
      phiOfAtoms ![oieDrA, oieDrB, oieDrC] (completeSeqAdd ![oieDrA, oieDrB] ∅ 1 0 22) =
        duGen 3 0 * duGen 3 1 ∧
      duGen 3 0 * duGen 3 1 ≠ 0 := by
  have hself : completeSeqAdd ![oieDrA, oieDrA] ∅ 1 0 22 = OIE.oieVoid :=
    completeSeqAdd_sameOIE_eq_void ![oieDrA, oieDrA] ∅ 1 0 22 (i := 0) (j := 1)
      (by decide) rfl (Or.inr ⟨"Dr_A", Set.mem_singleton _⟩)
  refine ⟨hself, (ne_void_of_atom_mem (a := "Dr_A") (Set.mem_singleton _)).symm,
    by rw [hself, phiOfAtoms_void], ?_, ?_⟩
  · simpa using (phiOfAtoms_basis_pair_mul threeDoctors_isCSABasis 0 1 1).1
  · intro hzero
    exact (by decide : (0 : Fin 3) ≠ 1) ((singletonTableEntry_eq_zero_iff 3 (0, 1)).mp hzero)

end CayleyCorrespondenceAndDiagrams

section OrbitalCompletionBijection

private lemma hasAtomConflict_comp_perm {T : Type u} {A : Type v} {m : ℕ}
    (f : Fin m → OIE T A) (σ : Equiv.Perm (Fin m)) :
    HasAtomConflict (fun k ↦ f (σ k)) ↔ HasAtomConflict f := by
  simp only [hasAtomConflict_iff]
  constructor
  · rintro ⟨i, j, hij, hnd⟩
    exact ⟨σ i, σ j, fun h ↦ hij (σ.injective h), hnd⟩
  · rintro ⟨i, j, hij, hnd⟩
    refine ⟨σ.symm i, σ.symm j, fun h ↦ hij (σ.symm.injective h), ?_⟩
    simpa using hnd

private lemma hasVoidOperand_comp_perm {T : Type u} {A : Type v} {m : ℕ}
    (f : Fin m → OIE T A) (σ : Equiv.Perm (Fin m)) :
    HasVoidOperand (fun k ↦ f (σ k)) ↔ HasVoidOperand f := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨σ k, hk⟩
  · rintro ⟨k, hk⟩; exact ⟨σ.symm k, by simpa using hk⟩

private lemma feasibleTuples_comp_perm {T : Type u} {A : Type v} {m : ℕ}
    (f : Fin m → OIE T A) (σ : Equiv.Perm (Fin m)) (π : IdxTuple m) :
    feasibleTuples (fun k ↦ f (σ k)) ∅ π = feasibleTuples f ∅ (σ * π) := by
  ext l
  constructor <;> rintro ⟨hcp, hinf⟩ <;> refine ⟨?_, fun ⟨_, _, h⟩ ↦ h⟩ <;>
    rw [natIsoCP_mem_iff] at hcp ⊢ <;>
    simpa [intervalSets_apply, Equiv.Perm.mul_apply] using hcp

private lemma completeSeqAdd_comp_perm {T : Type u} [LinearOrder T] {A : Type v} {m : ℕ}
    (f : Fin m → OIE T A) (σ : Equiv.Perm (Fin m)) (π : IdxTuple m) (α β : T) :
    completeSeqAdd (fun k ↦ f (σ k)) ∅ π α β = completeSeqAdd f ∅ (σ * π) α β := by
  classical
  by_cases hm : 0 < m
  · by_cases hc : HasAtomConflict f
    · have hc' : HasAtomConflict (fun k ↦ f (σ k)) := (hasAtomConflict_comp_perm f σ).mpr hc
      rw [completeSeqAdd_eq_void_of_conflict _ _ _ _ _ hc',
        completeSeqAdd_eq_void_of_conflict _ _ _ _ _ hc]
    · by_cases hv : HasVoidOperand f
      · have hv' : HasVoidOperand (fun k ↦ f (σ k)) := (hasVoidOperand_comp_perm f σ).mpr hv
        rw [completeSeqAdd_eq_void_of_void_mem _ _ _ _ _ hv',
          completeSeqAdd_eq_void_of_void_mem _ _ _ _ _ hv]
      · have h1 : ¬ (HasAtomConflict f ∨ HasVoidOperand f) := not_or.mpr ⟨hc, hv⟩
        have h1' : ¬ (HasAtomConflict (fun k ↦ f (σ k)) ∨ HasVoidOperand (fun k ↦ f (σ k))) := by
          rw [hasAtomConflict_comp_perm, hasVoidOperand_comp_perm]
          exact h1
        by_cases he : feasibleTuples f ∅ (σ * π) = ∅ ∨
            domainFilteredSubset m α β (feasibleTuples f ∅ (σ * π)) = ∅
        · have he' : feasibleTuples (fun k ↦ f (σ k)) ∅ π = ∅ ∨
              domainFilteredSubset m α β (feasibleTuples (fun k ↦ f (σ k)) ∅ π) = ∅ := by
            simpa [feasibleTuples_comp_perm] using he
          rw [completeSeqAdd_eq_void_of_empty _ _ _ _ _ he',
            completeSeqAdd_eq_void_of_empty _ _ _ _ _ he]
        · have he' : ¬ (feasibleTuples (fun k ↦ f (σ k)) ∅ π = ∅ ∨
              domainFilteredSubset m α β (feasibleTuples (fun k ↦ f (σ k)) ∅ π) = ∅) := by
            simpa [feasibleTuples_comp_perm] using he
          rw [completeSeqAdd_eq_mk _ _ _ _ _ hm h1' he', completeSeqAdd_eq_mk _ _ _ _ _ hm h1 he]
          simp [feasibleTuples_comp_perm, Equiv.Perm.mul_apply]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    simp

/-- Complete sequential addition over a subset `S : Finset (Fin n)` is invariant up to `PermEquiv`
under both the choice of enumeration `e : Fin S.card ≃ S` and the index permutation `π`. -/
theorem subsetAdd_permEquiv {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (S : Finset (Fin n))
    (e₁ e₂ : Fin S.card ≃ S) (π₁ π₂ : IdxTuple S.card) :
    PermEquiv (completeSeqAdd (fun k ↦ oies (e₁ k).1) ∅ π₁ α β)
      (completeSeqAdd (fun k ↦ oies (e₂ k).1) ∅ π₂ α β) := by
  let σ : Equiv.Perm (Fin S.card) := e₂.trans e₁.symm
  have hfn : (fun k ↦ oies (e₂ k).1) = (fun k ↦ oies (e₁ (σ k)).1) := by
    funext k
    exact congrArg (fun x : S ↦ oies x.1) (by simp [σ])
  rw [hfn, completeSeqAdd_comp_perm (fun k ↦ oies (e₁ k).1) σ π₂ α β]
  exact completeSeqAdd_permEquiv (fun k ↦ oies (e₁ k).1) ∅ π₁ (σ * π₂) α β

/-- Canonical representative in `OIE T A` for a subset `S : Finset (Fin n)` matching
`eq:orbital_P` (`8_1_2specialOIES.tex`): `OIE.oieVoid` for `∅`, `oies i` for `{i}`, and
`completeSeqAdd` over `S` when `2 ≤ S.card`. -/
noncomputable def orbitalRep {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (S : Finset (Fin n)) : OIE T A := by
  classical
  exact if h0 : S = ∅ then OIE.oieVoid
    else if h1 : S.card = 1 then
      oies (Finset.card_eq_one.mp h1).choose
    else
      completeSeqAdd
        (fun k : Fin S.card ↦
          oies (((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1))
        ∅ 1 α β

@[simp] theorem orbitalRep_empty {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) :
    orbitalRep oies α β ∅ = OIE.oieVoid := by
  classical
  unfold orbitalRep; simp

@[simp] theorem orbitalRep_singleton {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (i : Fin n) :
    orbitalRep oies α β {i} = oies i := by
  classical
  have hne : ({i} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i
  have h1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  unfold orbitalRep
  simp only [hne, ↓reduceDIte, h1]
  have hspec := (Finset.card_eq_one.mp h1).choose_spec
  have heq : (Finset.card_eq_one.mp h1).choose = i :=
    Finset.singleton_injective hspec.symm
  rw [heq]

theorem orbitalRep_of_two_le {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) {S : Finset (Fin n)} (h2 : 2 ≤ S.card) :
    orbitalRep oies α β S =
      completeSeqAdd
        (fun k : Fin S.card ↦
          oies (((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1))
        ∅ 1 α β := by
  classical
  have hne : S ≠ ∅ := fun h ↦ by simp [h] at h2
  have hne1 : S.card ≠ 1 := by omega
  unfold orbitalRep
  simp [hne, hne1]

/-- Equivalence class in `OIEPermQuot T A` corresponding to subset `S : Finset (Fin n)`. -/
noncomputable def orbitalClass {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (S : Finset (Fin n)) : OIEPermQuot T A :=
  Quotient.mk (oiePermSetoid T A) (orbitalRep oies α β S)

@[simp] theorem orbitalClass_empty {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) :
    orbitalClass oies α β ∅ = Quotient.mk (oiePermSetoid T A) OIE.oieVoid := by
  simp [orbitalClass]

@[simp] theorem orbitalClass_singleton {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (i : Fin n) :
    orbitalClass oies α β {i} = Quotient.mk (oiePermSetoid T A) (oies i) := by
  simp [orbitalClass]

theorem orbitalClass_of_two_le {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) {S : Finset (Fin n)} (h2 : 2 ≤ S.card)
    (e : Fin S.card ≃ S) (π : IdxTuple S.card) :
    orbitalClass oies α β S =
      Quotient.mk (oiePermSetoid T A) (completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β) := by
  unfold orbitalClass
  rw [orbitalRep_of_two_le oies α β h2, oiePermQuot_eq_iff]
  exact subsetAdd_permEquiv oies α β S
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm e 1 π

/-- The orbital completion set `P_{⊕}(oieS_special)` (`eq:orbital_P` of
`sections/8fullCsaDiagram/8_1_2specialOIES.tex`), as a `Finset (OIEPermQuot T A)`. -/
noncomputable def orbitalCompletionFinset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) : Finset (OIEPermQuot T A) := by
  classical
  exact Finset.univ.image (orbitalClass oies α β)

/-- Set view of `orbitalCompletionFinset`. -/
noncomputable def orbitalCompletionSet {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) : Set (OIEPermQuot T A) :=
  (orbitalCompletionFinset oies α β : Set (OIEPermQuot T A))

/-- Exact characterization of `orbitalCompletionSet` matching `eq:orbital_P`
(`sections/8fullCsaDiagram/8_1_2specialOIES.tex:40-50`). -/
theorem orbitalCompletionSet_eq {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) :
    orbitalCompletionSet oies α β =
      {Quotient.mk (oiePermSetoid T A) OIE.oieVoid} ∪
      {q | ∃ i : Fin n, q = Quotient.mk (oiePermSetoid T A) (oies i)} ∪
      {q | ∃ (S : Finset (Fin n)) (_ : 2 ≤ S.card) (e : Fin S.card ≃ S)
        (π : IdxTuple S.card),
        q = Quotient.mk (oiePermSetoid T A)
          (completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β)} := by
  classical
  ext q
  simp only [orbitalCompletionSet, orbitalCompletionFinset, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, rfl⟩
    by_cases h0 : S = ∅
    · subst h0; left; left; exact orbitalClass_empty oies α β
    · by_cases h1 : S.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        left; right; exact ⟨i, orbitalClass_singleton oies α β i⟩
      · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        have h2 : 2 ≤ S.card := by omega
        right
        exact ⟨S, h2, (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm, 1, by
          unfold orbitalClass; rw [orbitalRep_of_two_le oies α β h2]⟩
  · rintro ((rfl | ⟨i, rfl⟩) | ⟨S, h2, e, π, rfl⟩)
    · exact ⟨∅, orbitalClass_empty oies α β⟩
    · exact ⟨{i}, orbitalClass_singleton oies α β i⟩
    · exact ⟨S, orbitalClass_of_two_le oies α β h2 e π⟩

/-- Abstract special `OIES` assumptions (`sections/8fullCsaDiagram/8_1_2specialOIES.tex`):
positive cardinality `0 < n`, distinct non-void operands `oies`, non-degeneracy
(`eq:oies_non_void`), and uniqueness across distinct subsets at both the `OIE` and quotient-class
levels. -/
def IsSpecialOIES {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) : Prop :=
  0 < n ∧
    Function.Injective oies ∧
    (∀ i : Fin n, oies i ≠ OIE.oieVoid) ∧
    (∀ (S : Finset (Fin n)), S.Nonempty → ∀ (e : Fin S.card ≃ S) (π : IdxTuple S.card),
      completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β ≠ OIE.oieVoid) ∧
    (∀ (S₁ S₂ : Finset (Fin n)), S₁ ≠ S₂ →
      (∀ (_h₁ : S₁.Nonempty) (_h₂ : S₂.Nonempty)
         (e₁ : Fin S₁.card ≃ S₁) (e₂ : Fin S₂.card ≃ S₂)
         (π₁ : IdxTuple S₁.card) (π₂ : IdxTuple S₂.card),
         completeSeqAdd (fun k ↦ oies (e₁ k).1) ∅ π₁ α β ≠
           completeSeqAdd (fun k ↦ oies (e₂ k).1) ∅ π₂ α β) ∧
      ¬ PermEquiv (orbitalRep oies α β S₁) (orbitalRep oies α β S₂))

/-- Under `IsSpecialOIES`, distinct subsets yield distinct permutational equivalence classes. -/
theorem orbitalClass_injective {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β) :
    Function.Injective (orbitalClass oies α β) := by
  intro S₁ S₂ h
  by_contra hne
  rw [orbitalClass, orbitalClass, oiePermQuot_eq_iff] at h
  exact (hspec.2.2.2.2 S₁ S₂ hne).2 h

/-- Cardinality of the orbital completion set (`|P_{⊕}(oieS_special)| = 2 ^ n`,
`sections/8fullCsaDiagram/8_1_2specialOIES.tex:59-60`). -/
theorem orbitalCompletionFinset_card {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β) :
    (orbitalCompletionFinset oies α β).card = 2 ^ n := by
  classical
  unfold orbitalCompletionFinset
  rw [Finset.card_image_of_injective Finset.univ (orbitalClass_injective hspec),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Every CSA basis `IsCSABasis oies α β` satisfies `IsSpecialOIES oies α β`. -/
theorem isSpecialOIES_of_isCSABasis {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) :
    IsSpecialOIES oies α β := by
  have hinj : Function.Injective oies := fun i j hij ↦ by
    by_contra hne
    obtain ⟨a, ha⟩ := hbasis.2.2.1 i
    have haj : a ∈ (oies j).atoms := by rw [← hij]; exact ha
    exact Set.disjoint_left.mp (hbasis.2.2.2 trivial trivial hne) ha haj
  have hnonvoid : ∀ (S : Finset (Fin n)), S.Nonempty →
      ∀ (e : Fin S.card ≃ S) (π : IdxTuple S.card),
      completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β ≠ OIE.oieVoid := by
    intro S hS e π
    have hm : 0 < S.card := Finset.card_pos.mpr hS
    have hdisj : Set.univ.PairwiseDisjoint (fun k : Fin S.card ↦ (oies (e k).1).atoms) :=
      fun k₁ _ k₂ _ hk ↦ hbasis.2.2.2 trivial trivial fun heq ↦ hk (e.injective (Subtype.ext heq))
    exact (completeSeqAdd_of_hasNaturalBounds hm (fun k ↦ hbasis.2.1 (e k).1) hdisj π).1
  have hrep_props : ∀ S : Finset (Fin n),
      (S = ∅ → orbitalRep oies α β S = OIE.oieVoid) ∧
      (S.Nonempty → orbitalRep oies α β S ≠ OIE.oieVoid ∧
        (orbitalRep oies α β S).atoms = ⋃ i ∈ S, (oies i).atoms) := by
    intro S
    refine ⟨fun h0 ↦ h0 ▸ orbitalRep_empty oies α β, fun hS ↦ ?_⟩
    by_cases h1 : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [orbitalRep_singleton]
      exact ⟨(hbasis.2.1 i).1, by simp⟩
    · have h2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hS; omega
      rw [orbitalRep_of_two_le oies α β h2]
      let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      have hm : 0 < S.card := Finset.card_pos.mpr hS
      have hdisj : Set.univ.PairwiseDisjoint (fun k : Fin S.card ↦ (oies (e k).1).atoms) :=
        fun k₁ _ k₂ _ hk ↦ hbasis.2.2.2 trivial trivial fun heq ↦
          hk (e.injective (Subtype.ext heq))
      obtain ⟨hne, _, hat⟩ :=
        completeSeqAdd_of_hasNaturalBounds hm (fun k ↦ hbasis.2.1 (e k).1) hdisj 1
      refine ⟨hne, ?_⟩
      rw [hat]; ext a; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e k).1, (e k).2, hk⟩,
        fun ⟨i, hi, ha⟩ ↦ ⟨e.symm ⟨i, hi⟩, by simpa using ha⟩⟩
  refine ⟨hbasis.1, hinj, fun i ↦ (hbasis.2.1 i).1, hnonvoid, fun S₁ S₂ hne ↦ ⟨?_, ?_⟩⟩
  · intro hS₁ hS₂ e₁ e₂ π₁ π₂ heq
    have hm₁ : 0 < S₁.card := Finset.card_pos.mpr hS₁
    have hm₂ : 0 < S₂.card := Finset.card_pos.mpr hS₂
    have hdisj₁ : Set.univ.PairwiseDisjoint (fun k : Fin S₁.card ↦ (oies (e₁ k).1).atoms) :=
      fun k₁ _ k₂ _ hk ↦ hbasis.2.2.2 trivial trivial fun h ↦ hk (e₁.injective (Subtype.ext h))
    have hdisj₂ : Set.univ.PairwiseDisjoint (fun k : Fin S₂.card ↦ (oies (e₂ k).1).atoms) :=
      fun k₁ _ k₂ _ hk ↦ hbasis.2.2.2 trivial trivial fun h ↦ hk (e₂.injective (Subtype.ext h))
    have hat₁ :=
      (completeSeqAdd_of_hasNaturalBounds hm₁ (fun k ↦ hbasis.2.1 (e₁ k).1) hdisj₁ π₁).2.2
    have hat₂ :=
      (completeSeqAdd_of_hasNaturalBounds hm₂ (fun k ↦ hbasis.2.1 (e₂ k).1) hdisj₂ π₂).2.2
    have hat_eq : (⋃ i ∈ S₁, (oies i).atoms) = ⋃ i ∈ S₂, (oies i).atoms := by
      have h1' : (completeSeqAdd (fun k ↦ oies (e₁ k).1) ∅ π₁ α β).atoms =
          ⋃ i ∈ S₁, (oies i).atoms := by
        rw [hat₁]; ext a; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e₁ k).1, (e₁ k).2, hk⟩,
          fun ⟨i, hi, ha⟩ ↦ ⟨e₁.symm ⟨i, hi⟩, by simpa using ha⟩⟩
      have h2' : (completeSeqAdd (fun k ↦ oies (e₂ k).1) ∅ π₂ α β).atoms =
          ⋃ i ∈ S₂, (oies i).atoms := by
        rw [hat₂]; ext a; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e₂ k).1, (e₂ k).2, hk⟩,
          fun ⟨i, hi, ha⟩ ↦ ⟨e₂.symm ⟨i, hi⟩, by simpa using ha⟩⟩
      rw [← h1', ← h2', heq]
    exact hne (iUnion_atoms_injective hbasis.2.2.1 hbasis.2.2.2 hat_eq)
  · intro hp
    obtain ⟨hv, _, _, hat⟩ := permEquiv_invariants hp
    rcases S₁.eq_empty_or_nonempty with rfl | hS₁ <;>
      rcases S₂.eq_empty_or_nonempty with rfl | hS₂
    · exact hne rfl
    · exact (hrep_props S₂).2 hS₂ |>.1 (hv.mp (orbitalRep_empty oies α β))
    · exact (hrep_props S₁).2 hS₁ |>.1 (hv.mpr (orbitalRep_empty oies α β))
    · have hat_eq : (⋃ i ∈ S₁, (oies i).atoms) = ⋃ i ∈ S₂, (oies i).atoms := by
        rw [← ((hrep_props S₁).2 hS₁).2, ← ((hrep_props S₂).2 hS₂).2, hat]
      exact hne (iUnion_atoms_injective hbasis.2.2.1 hbasis.2.2.2 hat_eq)

/-- The Three Doctors family `![oieDrA, oieDrB, oieDrC]` on `[0, 22]` is a special `OIES`
(`n = 3 > 2`). -/
theorem threeDoctors_isSpecialOIES : IsSpecialOIES ![oieDrA, oieDrB, oieDrC] 0 22 :=
  isSpecialOIES_of_isCSABasis threeDoctors_isCSABasis

/-- The orbital completion set `P_{⊕}(oieS_special)` packaged as a type. -/
@[ext]
structure OrbitalCompletion {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) : Type (max u v) where
  /-- Underlying permutational equivalence class in `OIEPermQuot T A`. -/
  val : OIEPermQuot T A
  /-- Membership in `orbitalCompletionFinset oies α β`. -/
  mem : val ∈ orbitalCompletionFinset oies α β

/-- Equivalence between `OrbitalCompletion oies α β` and the subtype of
`orbitalCompletionFinset oies α β`. -/
def orbitalCompletionEquiv {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) :
    OrbitalCompletion oies α β ≃
      { q : OIEPermQuot T A // q ∈ orbitalCompletionFinset oies α β } where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeOrbitalCompletion {T : Type u} [LinearOrder T] {A : Type v}
    {n : ℕ} (oies : Fin n → OIE T A) (α β : T) :
    Fintype (OrbitalCompletion oies α β) :=
  Fintype.ofEquiv _ (orbitalCompletionEquiv oies α β).symm

/-- Cardinality of `OrbitalCompletion oies α β` equals `2 ^ n` (`8_1_2specialOIES.tex:59-60`,
`8_1_3bijection.tex:20`). -/
theorem orbitalCompletion_card {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β) :
    Fintype.card (OrbitalCompletion oies α β) = 2 ^ n := by
  rw [Fintype.card_congr (orbitalCompletionEquiv oies α β), Fintype.card_coe,
    orbitalCompletionFinset_card hspec]

/-- Every subset `S : Finset (Fin n)` maps into `orbitalCompletionFinset oies α β`. -/
lemma orbitalClass_mem_finset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (S : Finset (Fin n)) :
    orbitalClass oies α β S ∈ orbitalCompletionFinset oies α β := by
  classical
  exact Finset.mem_image_of_mem (orbitalClass oies α β) (Finset.mem_univ S)

/-- Direct bijection `Ψ : DisjointUnionSemigroup n → OrbitalCompletion oies α β`
(`eq:bijection_Psi` of `sections/8fullCsaDiagram/8_1_3bijection.tex:9-16`): sends `0` (`v₀`) to
`[oieVoid]_~` and `.elem S hS` to `orbitalClass oies α β S`. -/
noncomputable def psiMap {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) :
    DisjointUnionSemigroup n → OrbitalCompletion oies α β
  | .zero => ⟨Quotient.mk (oiePermSetoid T A) OIE.oieVoid, by
      simpa [orbitalClass_empty] using orbitalClass_mem_finset oies α β ∅⟩
  | .elem S _ => ⟨orbitalClass oies α β S, orbitalClass_mem_finset oies α β S⟩

/-- `psiMap` is a bijection from `DisjointUnionSemigroup n` onto `OrbitalCompletion oies α β`
(`sections/8fullCsaDiagram/8_1_3bijection.tex:44`). -/
theorem psiMap_bijective {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β) :
    Function.Bijective (psiMap oies α β) := by
  have hinj : Function.Injective (psiMap oies α β) := by
    intro x y hxy
    have hval : (psiMap oies α β x).val = (psiMap oies α β y).val :=
      congrArg OrbitalCompletion.val hxy
    cases x with
    | zero =>
      cases y with
      | zero => rfl
      | elem S₂ hS₂ =>
        simp only [psiMap, ← orbitalClass_empty oies α β] at hval
        exact False.elim (hS₂.ne_empty (orbitalClass_injective hspec hval).symm)
    | elem S₁ hS₁ =>
      cases y with
      | zero =>
        simp only [psiMap, ← orbitalClass_empty oies α β] at hval
        exact False.elim (hS₁.ne_empty (orbitalClass_injective hspec hval))
      | elem S₂ hS₂ =>
        simp only [psiMap] at hval
        have hS : S₁ = S₂ := orbitalClass_injective hspec hval
        subst hS; rfl
  refine ⟨hinj, fun y ↦ ?_⟩
  classical
  have hy : y.val ∈ Finset.univ.image (orbitalClass oies α β) := y.mem
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
  obtain ⟨S, hS⟩ := hy
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨.zero, OrbitalCompletion.ext ?_⟩
    simpa [psiMap] using hS
  · refine ⟨.elem S hne, OrbitalCompletion.ext ?_⟩
    simpa [psiMap] using hS

/-- Subset of `Fin n` recovered from an element of `OrbitalCompletion oies α β`. -/
noncomputable def orbitalSubset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (q : OrbitalCompletion oies α β) : Finset (Fin n) := by
  classical
  have hmem : q.val ∈ Finset.univ.image (orbitalClass oies α β) := q.mem
  exact (Finset.mem_image.mp hmem).choose

private lemma orbitalClass_orbitalSubset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (q : OrbitalCompletion oies α β) :
    orbitalClass oies α β (orbitalSubset q) = q.val := by
  classical
  have hmem : q.val ∈ Finset.univ.image (orbitalClass oies α β) := q.mem
  exact (Finset.mem_image.mp hmem).choose_spec.2

private lemma orbitalSubset_orbitalClass {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (S : Finset (Fin n)) (hm : orbitalClass oies α β S ∈ orbitalCompletionFinset oies α β) :
    orbitalSubset (⟨orbitalClass oies α β S, hm⟩ : OrbitalCompletion oies α β) = S :=
  orbitalClass_injective hspec (orbitalClass_orbitalSubset _)

/-- Absorbing zero element `[oieVoid]_~` of `OrbitalCompletion oies α β`. -/
noncomputable def orbitalZero {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) : OrbitalCompletion oies α β :=
  ⟨Quotient.mk (oiePermSetoid T A) OIE.oieVoid, by
    simpa [orbitalClass_empty] using orbitalClass_mem_finset oies α β ∅⟩

/-- Repaired induced binary operation `*` on `OrbitalCompletion oies α β`
(`sections/8fullCsaDiagram/8_1_3bijection.tex:25-33`): returns `orbitalZero` whenever either
operand is `[oieVoid]_~` or their generator subsets overlap (`¬ Disjoint`), and returns
`[⊕(S₁ ∪ S₂)]_~` when both are non-void and disjoint. -/
noncomputable def orbitalMul {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T)
    (q₁ q₂ : OrbitalCompletion oies α β) : OrbitalCompletion oies α β := by
  classical
  let S₁ := orbitalSubset q₁
  let S₂ := orbitalSubset q₂
  exact if S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ then
    ⟨orbitalClass oies α β (S₁ ∪ S₂), orbitalClass_mem_finset oies α β (S₁ ∪ S₂)⟩
  else orbitalZero oies α β

/-- Constituents of an `OIE` (`sections/8fullCsaDiagram/8_1_3bijection.tex:36-40`): `∅` for
`OIE.oieVoid`, `{o}` for `IsAtomOIE o`, and `{ x | x ∈ o.components }` otherwise. -/
noncomputable def oieConstituents {T : Type u} {A : Type v} (o : OIE T A) : Set (OIE T A) := by
  classical
  exact if o = OIE.oieVoid then ∅
    else if IsAtomOIE o then {o}
    else { x | x ∈ o.components }

/-- When generators `oies` are atomic (`∀ i, IsAtomOIE (oies i)`), `oieConstituents (orbitalRep S)`
coincides with `oies '' (S : Set (Fin n))`, so `Disjoint S₁ S₂` matches disjointness of
constituent sets. -/
theorem oieConstituents_orbitalRep {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (hatom : ∀ i : Fin n, IsAtomOIE (oies i)) (S : Finset (Fin n)) :
    oieConstituents (orbitalRep oies α β S) = oies '' (S : Set (Fin n)) := by
  classical
  by_cases h0 : S = ∅
  · subst h0; simp [oieConstituents]
  · by_cases h1 : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [orbitalRep_singleton]
      unfold oieConstituents
      simp [hspec.2.2.1 i, hatom i]
    · have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      have h2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hS; omega
      rw [orbitalRep_of_two_le oies α β h2]
      let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      have hnv := hspec.2.2.2.1 S hS e 1
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      have hne_iff := (completeSeqAdd_eq_void_iff (fun k ↦ oies (e k).1) ∅ 1 α β).not.mp hnv
      rw [not_or, not_or, not_or] at hne_iff
      have h1' : ¬ (HasAtomConflict (fun k ↦ oies (e k).1) ∨
          HasVoidOperand (fun k ↦ oies (e k).1)) :=
        not_or.mpr ⟨hne_iff.2.1, hne_iff.2.2.1⟩
      have h2' : ¬ (feasibleTuples (fun k ↦ oies (e k).1) ∅ 1 = ∅ ∨
          domainFilteredSubset S.card α β (feasibleTuples (fun k ↦ oies (e k).1) ∅ 1) = ∅) :=
        hne_iff.2.2.2
      have hmk := completeSeqAdd_eq_mk (fun k ↦ oies (e k).1) ∅ 1 α β hpos h1' h2'
      have hnotatom : ¬ IsAtomOIE (completeSeqAdd (fun k ↦ oies (e k).1) ∅ 1 α β) := by
        intro ha
        have hlen : (completeSeqAdd (fun k ↦ oies (e k).1) ∅ 1 α β).components.length = 0 :=
          (isAtomOIE_lengths ha).1
        rw [hmk] at hlen
        simp only [OIE.components_mk, List.length_ofFn] at hlen
        omega
      have hcomp_mem : ∀ x,
          x ∈ (completeSeqAdd (fun k ↦ oies (e k).1) ∅ 1 α β).components ↔
            ∃ i ∈ S, oies i = x := by
        rw [hmk, OIE.components_mk]
        intro x
        simp only [List.mem_ofFn, Equiv.Perm.coe_one, id_eq]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e k).1, (e k).2, hk⟩,
          fun ⟨i, hi, hx⟩ ↦ ⟨e.symm ⟨i, hi⟩, by simpa using hx⟩⟩
      unfold oieConstituents
      split_ifs <;> try contradiction
      ext x
      exact hcomp_mem x

private lemma orbitalMul_val {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (q₁ q₂ : OrbitalCompletion oies α β) :
    (orbitalMul oies α β q₁ q₂).val =
      @ite (OIEPermQuot T A)
        ((orbitalSubset q₁).Nonempty ∧ (orbitalSubset q₂).Nonempty ∧
          Disjoint (orbitalSubset q₁) (orbitalSubset q₂))
        (Classical.propDecidable _)
        (orbitalClass oies α β (orbitalSubset q₁ ∪ orbitalSubset q₂))
        (orbitalZero oies α β).val := by
  classical
  unfold orbitalMul
  split_ifs with h
  · simp [h]
  · simp [h]

theorem orbitalMul_eq_disjoint_constituents {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (hatom : ∀ i : Fin n, IsAtomOIE (oies i)) (S₁ S₂ : Finset (Fin n)) :
    let q₁ := psiMap oies α β (if h₁ : S₁.Nonempty then .elem S₁ h₁ else .zero)
    let q₂ := psiMap oies α β (if h₂ : S₂.Nonempty then .elem S₂ h₂ else .zero)
    let r₁ := orbitalRep oies α β S₁
    let r₂ := orbitalRep oies α β S₂
    ((q₁.val = Quotient.mk (oiePermSetoid T A) OIE.oieVoid ∨
        q₂.val = Quotient.mk (oiePermSetoid T A) OIE.oieVoid ∨
        ¬ Disjoint (oieConstituents r₁) (oieConstituents r₂)) →
      orbitalMul oies α β q₁ q₂ = orbitalZero oies α β) ∧
    (q₁.val ≠ Quotient.mk (oiePermSetoid T A) OIE.oieVoid →
      q₂.val ≠ Quotient.mk (oiePermSetoid T A) OIE.oieVoid →
      Disjoint (oieConstituents r₁) (oieConstituents r₂) →
      orbitalMul oies α β q₁ q₂ =
        ⟨orbitalClass oies α β (S₁ ∪ S₂), orbitalClass_mem_finset oies α β (S₁ ∪ S₂)⟩) := by
  classical
  have hq : ∀ S : Finset (Fin n),
      orbitalSubset (psiMap oies α β (if h : S.Nonempty then .elem S h else .zero)) = S := by
    intro S
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte, psiMap]
      exact orbitalSubset_orbitalClass hspec S _
    · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst h0
      simp only [Finset.not_nonempty_empty, ↓reduceDIte, psiMap]
      exact orbitalClass_injective hspec
        ((orbitalClass_orbitalSubset _).trans (orbitalClass_empty oies α β).symm)
  have hval : ∀ S : Finset (Fin n),
      (psiMap oies α β (if h : S.Nonempty then .elem S h else .zero)).val =
        orbitalClass oies α β S := by
    intro S
    by_cases hS : S.Nonempty
    · simp [hS, psiMap]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS, psiMap]
  have hvoid_iff : ∀ S : Finset (Fin n),
      orbitalClass oies α β S = Quotient.mk (oiePermSetoid T A) OIE.oieVoid ↔ S = ∅ := by
    intro S
    rw [← orbitalClass_empty oies α β]
    exact (orbitalClass_injective hspec).eq_iff
  have hdisj_iff :
      Disjoint (oieConstituents (orbitalRep oies α β S₁))
          (oieConstituents (orbitalRep oies α β S₂)) ↔
        Disjoint S₁ S₂ := by
    rw [oieConstituents_orbitalRep hspec hatom S₁, oieConstituents_orbitalRep hspec hatom S₂,
      Set.disjoint_image_iff hspec.2.1, Finset.disjoint_coe]
  dsimp only
  constructor
  · intro hcond
    have hcond' : S₁ = ∅ ∨ S₂ = ∅ ∨ ¬ Disjoint S₁ S₂ := by
      simpa only [hval S₁, hval S₂, hvoid_iff S₁, hvoid_iff S₂, hdisj_iff] using hcond
    apply OrbitalCompletion.ext
    rw [orbitalMul_val, hq S₁, hq S₂]
    rcases hcond' with rfl | rfl | hnd <;> simp [*]
  · intro h1 h2 hD
    have h1' : S₁ ≠ ∅ := fun h ↦ h1 (by rw [hval S₁, hvoid_iff S₁]; exact h)
    have h2' : S₂ ≠ ∅ := fun h ↦ h2 (by rw [hval S₂, hvoid_iff S₂]; exact h)
    have hD' : Disjoint S₁ S₂ := hdisj_iff.mp hD
    apply OrbitalCompletion.ext
    rw [orbitalMul_val, hq S₁, hq S₂]
    simp [Finset.nonempty_iff_ne_empty.mpr h1', Finset.nonempty_iff_ne_empty.mpr h2', hD']

theorem psiMap_zero {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) :
    psiMap oies α β 0 = orbitalZero oies α β := by rfl

/-- `psiMap` preserves multiplication: `Ψ(x * y) = Ψ(x) * Ψ(y)`
(`sections/8fullCsaDiagram/8_1_3bijection.tex:46`). -/
theorem psiMap_mul {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (x y : DisjointUnionSemigroup n) :
    psiMap oies α β (x * y) =
      orbitalMul oies α β (psiMap oies α β x) (psiMap oies α β y) := by
  classical
  have hsub0 : orbitalSubset (orbitalZero oies α β) = ∅ :=
    orbitalClass_injective hspec
      ((orbitalClass_orbitalSubset _).trans (orbitalClass_empty oies α β).symm)
  cases x with
  | zero =>
    change psiMap oies α β (0 * y) =
      orbitalMul oies α β (orbitalZero oies α β) (psiMap oies α β y)
    rw [zero_mul, psiMap_zero]
    apply OrbitalCompletion.ext
    rw [orbitalMul_val, hsub0]
    simp
  | elem S₁ hS₁ =>
    cases y with
    | zero =>
      change psiMap oies α β (DisjointUnionSemigroup.elem S₁ hS₁ * 0) =
        orbitalMul oies α β (psiMap oies α β (.elem S₁ hS₁)) (orbitalZero oies α β)
      rw [mul_zero, psiMap_zero]
      apply OrbitalCompletion.ext
      rw [orbitalMul_val, hsub0]
      simp
    | elem S₂ hS₂ =>
      have hsub₁ : orbitalSubset (psiMap oies α β (.elem S₁ hS₁)) = S₁ :=
        orbitalSubset_orbitalClass hspec S₁ _
      have hsub₂ : orbitalSubset (psiMap oies α β (.elem S₂ hS₂)) = S₂ :=
        orbitalSubset_orbitalClass hspec S₂ _
      apply OrbitalCompletion.ext
      rw [orbitalMul_val, hsub₁, hsub₂, DisjointUnionSemigroup.elem_mul_elem]
      by_cases hD : Disjoint S₁ S₂
      · simp [hS₁, hS₂, hD, psiMap]
      · simp [hS₁, hS₂, hD, psiMap, orbitalZero]

theorem orbitalMul_assoc {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (a b c : OrbitalCompletion oies α β) :
    orbitalMul oies α β (orbitalMul oies α β a b) c =
      orbitalMul oies α β a (orbitalMul oies α β b c) := by
  obtain ⟨x, rfl⟩ := (psiMap_bijective hspec).2 a
  obtain ⟨y, rfl⟩ := (psiMap_bijective hspec).2 b
  obtain ⟨z, rfl⟩ := (psiMap_bijective hspec).2 c
  simp only [← psiMap_mul hspec, mul_assoc]

theorem orbitalMul_comm {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (a b : OrbitalCompletion oies α β) :
    orbitalMul oies α β a b = orbitalMul oies α β b a := by
  obtain ⟨x, rfl⟩ := (psiMap_bijective hspec).2 a
  obtain ⟨y, rfl⟩ := (psiMap_bijective hspec).2 b
  simp only [← psiMap_mul hspec, mul_comm]

theorem orbitalZero_mul {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (a : OrbitalCompletion oies α β) :
    orbitalMul oies α β (orbitalZero oies α β) a = orbitalZero oies α β := by
  obtain ⟨x, rfl⟩ := (psiMap_bijective hspec).2 a
  rw [← psiMap_zero oies α β, ← psiMap_mul hspec, zero_mul]

theorem orbitalMul_zero {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (a : OrbitalCompletion oies α β) :
    orbitalMul oies α β a (orbitalZero oies α β) = orbitalZero oies α β := by
  obtain ⟨x, rfl⟩ := (psiMap_bijective hspec).2 a
  rw [← psiMap_zero oies α β, ← psiMap_mul hspec, mul_zero]

theorem orbitalMul_self {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β)
    (a : OrbitalCompletion oies α β) :
    orbitalMul oies α β a a = orbitalZero oies α β := by
  obtain ⟨x, rfl⟩ := (psiMap_bijective hspec).2 a
  rw [← psiMap_mul hspec, ReflexiveAbsorbingSemigroup.mul_self, psiMap_zero]

/-- `OrbitalCompletion oies α β` equipped with `orbitalZero` and `orbitalMul` forms a finite
commutative semigroup with absorbing element `[oieVoid]_~` and reflexive absorption
(`sections/8fullCsaDiagram/8_1_3bijection.tex:43`). -/
@[instance_reducible]
noncomputable def orbitalSemigroup {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hspec : IsSpecialOIES oies α β) :
    ReflexiveAbsorbingSemigroup (OrbitalCompletion oies α β) where
  mul := orbitalMul oies α β
  zero := orbitalZero oies α β
  mul_assoc := orbitalMul_assoc hspec
  mul_comm := orbitalMul_comm hspec
  zero_mul := orbitalZero_mul hspec
  mul_zero := orbitalMul_zero hspec
  mul_self := orbitalMul_self hspec

/-- Compatibility between `phiOfAtoms` and `psiMap` on any `IsCSABasis oies α β`. -/
theorem phiOfAtoms_psiMap {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    (x : DisjointUnionSemigroup n) :
    Quotient.lift (phiOfAtoms oies) (fun _ _ h ↦ phiOfAtoms_permEquiv oies h)
        (psiMap oies α β x).val = x := by
  have hrep : ∀ S : Finset (Fin n),
      phiOfAtoms oies (orbitalRep oies α β S) = subsetProd (duGen n) S := by
    intro S
    by_cases h0 : S = ∅
    · subst h0; simp
    · by_cases h1 : S.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        rw [orbitalRep_singleton, phiOfAtoms_basis_elem hbasis i, subsetProd_singleton]
      · have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
        have h2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hS; omega
        rw [orbitalRep_of_two_le oies α β h2]
        exact (phiOfAtoms_subset_add hbasis hS
          (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm 1).2
  cases x with
  | zero =>
    simp [psiMap]
  | elem S hS =>
    simp only [psiMap, orbitalClass, Quotient.lift_mk]
    rw [hrep S, du_subsetProd_of_nonempty hS]

/-- Literal `eq:induced_op` (`sections/8fullCsaDiagram/8_1_3bijection.tex:25-33`) using set union
`∪` without checking disjointness of constituents whenever `[oie_A]_~ ≠ [oie_B]_~`. -/
noncomputable def literalInducedOp {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T)
    (q₁ q₂ : OrbitalCompletion oies α β) : OrbitalCompletion oies α β := by
  classical
  let S₁ := orbitalSubset q₁
  let S₂ := orbitalSubset q₂
  exact if q₁.val = Quotient.mk (oiePermSetoid T A) OIE.oieVoid ∨
      q₂.val = Quotient.mk (oiePermSetoid T A) OIE.oieVoid ∨
      q₁ = q₂
    then orbitalZero oies α β
    else ⟨orbitalClass oies α β (S₁ ∪ S₂), orbitalClass_mem_finset oies α β (S₁ ∪ S₂)⟩

/-- Counterexample showing that literal `eq:induced_op` (`literalInducedOp`) fails associativity
and fails the homomorphism law on overlapping subsets for `n = 3` (`![oieDrA, oieDrB, oieDrC]`). -/
theorem erratum4_literalInducedOp_not_associative_and_not_hom :
    let oies := ![oieDrA, oieDrB, oieDrC]
    let qA := psiMap oies 0 22 (.elem {0} (Finset.singleton_nonempty 0))
    let qB := psiMap oies 0 22 (.elem {1} (Finset.singleton_nonempty 1))
    let qAB := psiMap oies 0 22 (.elem {0, 1} ⟨0, by simp⟩)
    let qBC := psiMap oies 0 22 (.elem {1, 2} ⟨1, by simp⟩)
    literalInducedOp oies 0 22 (literalInducedOp oies 0 22 qB qA) qA ≠
      literalInducedOp oies 0 22 qB (literalInducedOp oies 0 22 qA qA) ∧
    literalInducedOp oies 0 22 qAB qBC ≠
      psiMap oies 0 22 (.elem {0, 1} ⟨0, by simp⟩ * .elem {1, 2} ⟨1, by simp⟩) := by
  classical
  have hspec := threeDoctors_isSpecialOIES
  have hinj := orbitalClass_injective hspec
  have hsub : ∀ {S : Finset (Fin 3)} (hS : S.Nonempty),
      orbitalSubset (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem S hS)) = S :=
    fun hS ↦ orbitalSubset_orbitalClass hspec _ _
  have hlit_ne : ∀ {S₁ S₂ : Finset (Fin 3)} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty),
      S₁ ≠ S₂ →
      (literalInducedOp ![oieDrA, oieDrB, oieDrC] 0 22
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem S₁ hS₁))
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem S₂ hS₂))).val =
        orbitalClass ![oieDrA, oieDrB, oieDrC] 0 22 (S₁ ∪ S₂) := by
    intro S₁ S₂ hS₁ hS₂ hne
    have h1e : orbitalClass ![oieDrA, oieDrB, oieDrC] 0 22 S₁ ≠
        Quotient.mk (oiePermSetoid ℝ String) OIE.oieVoid := by
      rw [← orbitalClass_empty ![oieDrA, oieDrB, oieDrC] 0 22]
      exact fun h ↦ hS₁.ne_empty (hinj h)
    have h2e : orbitalClass ![oieDrA, oieDrB, oieDrC] 0 22 S₂ ≠
        Quotient.mk (oiePermSetoid ℝ String) OIE.oieVoid := by
      rw [← orbitalClass_empty ![oieDrA, oieDrB, oieDrC] 0 22]
      exact fun h ↦ hS₂.ne_empty (hinj h)
    have hqne : (⟨orbitalClass ![oieDrA, oieDrB, oieDrC] 0 22 S₁,
          orbitalClass_mem_finset _ _ _ S₁⟩ : OrbitalCompletion _ _ _) ≠
        ⟨orbitalClass ![oieDrA, oieDrB, oieDrC] 0 22 S₂,
          orbitalClass_mem_finset _ _ _ S₂⟩ := fun h ↦
      hne (hinj (congrArg OrbitalCompletion.val h))
    have hval_op :
        (literalInducedOp ![oieDrA, oieDrB, oieDrC] 0 22
          (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem S₁ hS₁))
          (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem S₂ hS₂))).val =
          orbitalClass ![oieDrA, oieDrB, oieDrC] 0 22
            (orbitalSubset (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem S₁ hS₁)) ∪
              orbitalSubset (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem S₂ hS₂))) := by
      unfold literalInducedOp
      dsimp only
      split_ifs with h
      · simp only [psiMap] at h
        rcases h with h | h | h
        · exact False.elim (h1e h)
        · exact False.elim (h2e h)
        · exact False.elim (hqne h)
      · rfl
    rw [hval_op, hsub hS₁, hsub hS₂]
  dsimp only
  constructor
  · have hqAA : literalInducedOp ![oieDrA, oieDrB, oieDrC] 0 22
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem {0} (Finset.singleton_nonempty 0)))
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem {0} (Finset.singleton_nonempty 0))) =
        orbitalZero ![oieDrA, oieDrB, oieDrC] 0 22 := by
      apply OrbitalCompletion.ext; simp [literalInducedOp, orbitalZero]
    have hqBAA : literalInducedOp ![oieDrA, oieDrB, oieDrC] 0 22
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem {1} (Finset.singleton_nonempty 1)))
        (orbitalZero ![oieDrA, oieDrB, oieDrC] 0 22) =
        orbitalZero ![oieDrA, oieDrB, oieDrC] 0 22 := by
      apply OrbitalCompletion.ext; simp [literalInducedOp, orbitalZero]
    have hqBA : literalInducedOp ![oieDrA, oieDrB, oieDrC] 0 22
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem {1} (Finset.singleton_nonempty 1)))
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem {0} (Finset.singleton_nonempty 0))) =
        psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem ({1} ∪ {0}) ⟨1, by simp⟩) := by
      apply OrbitalCompletion.ext
      exact hlit_ne (Finset.singleton_nonempty 1) (Finset.singleton_nonempty 0) (by decide)
    have hqBAA_lhs : literalInducedOp ![oieDrA, oieDrB, oieDrC] 0 22
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem ({1} ∪ {0}) ⟨1, by simp⟩))
        (psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem {0} (Finset.singleton_nonempty 0))) =
        psiMap ![oieDrA, oieDrB, oieDrC] 0 22 (.elem ({1} ∪ {0}) ⟨1, by simp⟩) := by
      apply OrbitalCompletion.ext
      have hne10 : ({1} ∪ {0} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
      have h := hlit_ne hne10 (Finset.singleton_nonempty 0) (by decide)
      have hunion : ({1} ∪ {0} : Finset (Fin 3)) ∪ {0} = {1} ∪ {0} := by decide
      rw [h, hunion]; rfl
    rw [hqAA, hqBAA, hqBA, hqBAA_lhs]
    intro heq
    have hval' := congrArg OrbitalCompletion.val heq
    simp only [psiMap, orbitalZero, ← orbitalClass_empty ![oieDrA, oieDrB, oieDrC] 0 22] at hval'
    exact (by decide : ({1} ∪ {0} : Finset (Fin 3)) ≠ ∅) (hinj hval')
  · have hA : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
    have hB : ({1, 2} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
    have hmul_zero : DisjointUnionSemigroup.elem {0, 1} hA *
        DisjointUnionSemigroup.elem {1, 2} hB = 0 := by
      rw [DisjointUnionSemigroup.elem_mul_elem]
      have hnd : ¬ Disjoint ({0, 1} : Finset (Fin 3)) {1, 2} := by decide
      simp [hnd]
    rw [hmul_zero, psiMap_zero]
    intro heq
    have hval' := congrArg OrbitalCompletion.val heq
    rw [hlit_ne ⟨0, by simp⟩ ⟨1, by simp⟩ (by decide)] at hval'
    simp only [orbitalZero, ← orbitalClass_empty ![oieDrA, oieDrB, oieDrC] 0 22] at hval'
    exact (by decide : ({0, 1} ∪ {1, 2} : Finset (Fin 3)) ≠ ∅) (hinj hval')

end OrbitalCompletionBijection

end Papers.arxiv_2504_09471
