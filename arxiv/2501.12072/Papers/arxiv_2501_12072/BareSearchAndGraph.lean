module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Gupta, Mainak Bhattacharyya, Ritik
   Jain, Ankur Raina, "Bare-ancilla fault-tolerant syndrome extraction: General extensions of
   distance-three codes and structural criteria for graph codes", arXiv:2501.12072 (v4),
   https://arxiv.org/abs/2501.12072v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12072.Defs
public import Papers.arxiv_2501_12072.MBQCEncoding

/-!
# Bare-Ancilla Search Algorithms and Graph-Theoretic Criteria

Formalization of Section 3.3 (`revised4_arxiv.tex:678-821`) and Section 6
(`revised4_arxiv.tex:1341-1833`) of `arXiv:2501.12072v4` under standard Lean axioms:
1. Algorithm 1 (`localOrderSearch`, `mem_localOrderSearch_iff`, `localOrderSearch_length_le`) and
   the factorial permutation bound (`card_validOrderings_le_factorial`).
2. Algorithm 2 (`globalBasisOrderingSearchAux`, `globalBasisOrderingSearch`), with soundness
   (`globalBasisOrderingSearch_sound`), completeness (`globalBasisOrderingSearch_complete`), and
   the Eq. (7) branch-and-bound cardinality estimate (`globalSearchCandidates`,
   `global_search_branch_bound`).
3. Section 6.1 pivot-independence lemma (`pivotBasisVec`, `graphCodeStabilizerSet`,
   `mem_checkRowSpace_encodeSingleMessage_iff`,
   `checkRowSpace_encodeSingleMessage_eq_graphCodeStabilizerSet`,
   `checkStabilizerSubgroup_encodeSingleMessage_eq`).
4. Section 6.2 graph error coordinates (`graphStabilizerSupport`, `graphLocalPauli`,
   `sum_graphLocalPauli_eq`, `graphCoordVec`, `graphCoordVec_graphLocalPauli`,
   `symplecticPairing_graphGen_eq_dotProduct_graphCoordVec`,
   `checkPairSyndrome_encodeSingleMessage_eq_iff_graphCoordVec`, `graphHookError`,
   `graphPauliSeq`, `graphHookError_eq_correlatedHookErrorPrefix`).
5. Section 6.3 combinatorial identities (`card_msgVec_weight_ge_three`,
   `card_msgVec_weight_ge_three_seven`, `seven_qubit_candidate_count`,
   `card_msgVec_weight_ge_three_eight`, `eight_qubit_candidate_count`) for the seven- and
   eight-qubit graph-message enumerations.
-/

public section

namespace Papers.arxiv_2501_12072

open QuantumCode _root_.Matrix

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)

/-! ## Section 1: Local Interaction-Order Search and Factorial Bound -/

section LocalOrderSearch

variable {r ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local interaction-order search filtering candidate Pauli sequences for a stabilizer `g`
to those valid sequences realizing `g` whose hook errors are jointly valid with single-qubit
errors. -/
@[nolint defsWithUnderscore]
noncomputable def localOrderSearch (HX HZ : Matrix r ι (ZMod 2))
    (g : (ι → ZMod 2) × (ι → ZMod 2)) (ord : List (PauliSeq ι))
    (hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    List (PauliSeq ι × Set ((ι → ZMod 2) × (ι → ZMod 2))) := by
  classical
  exact (ord.filter fun seq ↦
    decide (IsValidPauliSeq seq ∧ seqPair seq = g ∧
      ValidErrorSet HX HZ (e1ErrorSet ι ∪ hookSet seq))).map fun seq ↦ (seq, hookSet seq)

@[simp]
theorem mem_localOrderSearch_iff {HX HZ : Matrix r ι (ZMod 2)}
    {g : (ι → ZMod 2) × (ι → ZMod 2)} {ord : List (PauliSeq ι)}
    {hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))}
    {seq : PauliSeq ι} {H : Set ((ι → ZMod 2) × (ι → ZMod 2))} :
    (seq, H) ∈ localOrderSearch HX HZ g ord hookSet ↔
      seq ∈ ord ∧ IsValidPauliSeq seq ∧ seqPair seq = g ∧ H = hookSet seq ∧
        ValidErrorSet HX HZ (e1ErrorSet ι ∪ hookSet seq) := by
  classical
  simp only [localOrderSearch, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨seq', ⟨hmem, hv, hp, hval⟩, rfl, rfl⟩
    exact ⟨hmem, hv, hp, rfl, hval⟩
  · rintro ⟨hmem, hv, hp, rfl, hval⟩
    exact ⟨seq, ⟨hmem, hv, hp, hval⟩, rfl, rfl⟩

theorem localOrderSearch_length_le (HX HZ : Matrix r ι (ZMod 2))
    (g : (ι → ZMod 2) × (ι → ZMod 2)) (ord : List (PauliSeq ι))
    (hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    (localOrderSearch HX HZ g ord hookSet).length ≤ ord.length := by
  classical
  simpa [localOrderSearch] using List.length_filter_le _ ord

private lemma seq_eq_map_label {α : Type*} (label : α → PauliLabel) :
    ∀ s : PauliSeq α, (∀ qp ∈ s, qp.2 = label qp.1) →
      s = (s.map Prod.fst).map fun q ↦ (q, label q)
  | [], _ => rfl
  | (q, p) :: t, h => by
    have hp : p = label q := h (q, p) (List.mem_cons_self ..)
    have ht := seq_eq_map_label label t fun qp hqp ↦ h qp (List.mem_cons_of_mem _ hqp)
    simp [hp, ← ht]

/-- Any finset of Pauli sequences permuting a fixed support `supp` with fixed per-site Pauli labels
has cardinality at most `(supp.card)!`. -/
theorem card_validOrderings_le_factorial {α : Type*}
    (supp : Finset α) (label : α → PauliLabel) (S : Finset (PauliSeq α))
    (hS : ∀ seq ∈ S, (seq.map Prod.fst).Perm supp.toList ∧ ∀ qp ∈ seq, qp.2 = label qp.1) :
    S.card ≤ supp.card.factorial := by
  classical
  have hinj : Set.InjOn (List.map Prod.fst : PauliSeq α → List α) (S : Set (PauliSeq α)) := by
    intro s₁ h1 s₂ h2 heq
    rw [seq_eq_map_label label s₁ (hS s₁ h1).2, seq_eq_map_label label s₂ (hS s₂ h2).2, heq]
  have hsub : S.image (List.map Prod.fst) ⊆ supp.toList.permutations.toFinset := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨s, hs, rfl⟩
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hS s hs).1)
  calc S.card = (S.image (List.map Prod.fst)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ supp.toList.permutations.toFinset.card := Finset.card_le_card hsub
    _ ≤ supp.toList.permutations.length := List.toFinset_card_le _
    _ = supp.toList.length.factorial := List.length_permutations _
    _ = supp.card.factorial := by rw [Finset.length_toList]

end LocalOrderSearch

/-! ## Section 2: Global Generators-and-Ordering Search -/

section GlobalSearch

variable {r ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Recursive backtracking procedure for global generator-and-ordering search. -/
@[nolint defsWithUnderscore]
noncomputable def globalBasisOrderingSearchAux (HX HZ : Matrix r ι (ZMod 2))
    (targetRank : ℕ) (ordMap : ((ι → ZMod 2) × (ι → ZMod 2)) → List (PauliSeq ι))
    (hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2)))
    (rest B : List ((ι → ZMod 2) × (ι → ZMod 2))) (P : List (PauliSeq ι))
    (F : Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    Option (List ((ι → ZMod 2) × (ι → ZMod 2)) × List (PauliSeq ι) ×
      Set ((ι → ZMod 2) × (ι → ZMod 2))) := by
  classical
  exact
    if B.length = targetRank then
      if ValidErrorSet HX HZ F then some (B, P, F) else none
    else match rest with
      | [] => none
      | g :: gs =>
        if g ∈ Submodule.span (ZMod 2) (B.toFinset : Set ((ι → ZMod 2) × (ι → ZMod 2))) then
          globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet gs B P F
        else
          match (localOrderSearch HX HZ g (ordMap g) hookSet).findSome? fun p ↦
              if ValidErrorSet HX HZ (F ∪ p.2) then
                globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet gs
                  (B ++ [g]) (P ++ [p.1]) (F ∪ p.2)
              else none with
          | some res => some res
          | none => globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet gs B P F
termination_by rest.length

/-- Top-level global generators-and-ordering search initialized at empty basis and `E_1`. -/
@[nolint defsWithUnderscore]
noncomputable def globalBasisOrderingSearch (HX HZ : Matrix r ι (ZMod 2))
    (targetRank : ℕ) (cand : List ((ι → ZMod 2) × (ι → ZMod 2)))
    (ordMap : ((ι → ZMod 2) × (ι → ZMod 2)) → List (PauliSeq ι))
    (hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    Option (List ((ι → ZMod 2) × (ι → ZMod 2)) × List (PauliSeq ι) ×
      Set ((ι → ZMod 2) × (ι → ZMod 2))) :=
  globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet cand [] [] (e1ErrorSet ι)

theorem globalBasisOrderingSearch_def (HX HZ : Matrix r ι (ZMod 2))
    (targetRank : ℕ) (cand : List ((ι → ZMod 2) × (ι → ZMod 2)))
    (ordMap : ((ι → ZMod 2) × (ι → ZMod 2)) → List (PauliSeq ι))
    (hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    globalBasisOrderingSearch HX HZ targetRank cand ordMap hookSet =
      globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet cand [] [] (e1ErrorSet ι) := by
  rfl

private lemma linearIndependent_append_singleton
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    {B : List V} {g : V}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin B.length ↦ B[i]))
    (hg : g ∉ Submodule.span (ZMod 2) (B.toFinset : Set V)) :
    LinearIndependent (ZMod 2) (fun i : Fin (B ++ [g]).length ↦ (B ++ [g])[i]) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hlen : (B ++ [g]).length = B.length + 1 := by simp
  let e : Fin (B.length + 1) ≃ Fin (B ++ [g]).length := finCongr hlen.symm
  have hsum : ∑ i : Fin (B.length + 1), c (e i) • (B ++ [g])[e i] = 0 := by
    rw [Equiv.sum_comp e (fun i ↦ c i • (B ++ [g])[i])]; exact hc
  rw [Fin.sum_univ_castSucc] at hsum
  have hcast : ∀ i : Fin B.length, (B ++ [g])[e i.castSucc] = B[i] := fun i ↦ by
    simp [e, List.getElem_append_left i.isLt]
  have hlast : (B ++ [g])[e (Fin.last B.length)] = g := by
    simp [e, List.getElem_append_right (le_refl B.length)]
  simp_rw [hcast, hlast] at hsum
  have hclast : c (e (Fin.last B.length)) = 0 := by
    rcases zmod2_eq_zero_or_one (c (e (Fin.last B.length))) with h0 | h1
    · exact h0
    · exfalso
      rw [h1, one_smul] at hsum
      have hg_eq : g = ∑ i : Fin B.length, c (e i.castSucc) • B[i] := by
        have hadd := congrArg (· + g) hsum
        simp only [zero_add, add_assoc] at hadd
        have h2 : g + g = 0 := by
          have := add_smul (1 : ZMod 2) 1 g
          rw [one_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] at this
          exact this.symm
        rw [h2, add_zero] at hadd
        exact hadd.symm
      apply hg
      rw [hg_eq]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (by simp)
  rw [hclast, zero_smul, add_zero] at hsum
  have hrest := Fintype.linearIndependent_iff.mp hli (fun i ↦ c (e i.castSucc)) hsum
  intro j
  obtain ⟨k, rfl⟩ := e.surjective j
  exact Fin.lastCases hclast hrest k

private lemma notMem_span_prefix_of_linearIndependent
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    {B bs : List V} {g : V}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin (B ++ g :: bs).length ↦ (B ++ g :: bs)[i])) :
    g ∉ Submodule.span (ZMod 2) (B.toFinset : Set V) := by
  intro hg
  have hsub : (B.toFinset : Set V) ⊆
      (fun i : Fin (B ++ g :: bs).length ↦ (B ++ g :: bs)[i]) ''
        {i | i.val < B.length} := by
    intro v hv
    have hv' : v ∈ B := by simpa using hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv'
    refine ⟨⟨k, by simp; omega⟩, hk, ?_⟩
    simp [List.getElem_append_left hk]
  have hg' : g ∈ Submodule.span (ZMod 2)
      ((fun i : Fin (B ++ g :: bs).length ↦ (B ++ g :: bs)[i]) ''
        {i | i.val < B.length}) := Submodule.span_mono hsub hg
  let idx : Fin (B ++ g :: bs).length := ⟨B.length, by simp⟩
  have hidx : (B ++ g :: bs)[idx] = g := by simp [idx]
  have hnotspan := linearIndependent_iff_notMem_span.mp hli idx
  have hmono : Submodule.span (ZMod 2)
      ((fun i : Fin (B ++ g :: bs).length ↦ (B ++ g :: bs)[i]) ''
        {i | i.val < B.length}) ≤
      Submodule.span (ZMod 2)
        ((fun i : Fin (B ++ g :: bs).length ↦ (B ++ g :: bs)[i]) '' (Set.univ \ {idx})) := by
    refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
    refine ⟨Set.mem_univ _, ?_⟩
    intro heq
    have hlt : i.val < B.length := hi
    have heq' : i.val = B.length := congrArg Fin.val heq
    omega
  have hmem : (B ++ g :: bs)[idx] ∈ Submodule.span (ZMod 2)
      ((fun i : Fin (B ++ g :: bs).length ↦ (B ++ g :: bs)[i]) '' (Set.univ \ {idx})) := by
    rw [hidx]; exact hmono hg'
  exact hnotspan hmem

omit [Fintype ι] [DecidableEq ι] in
private lemma iUnion_append_singleton {α : Type*}
    (hookSet : PauliSeq ι → Set α) (P : List (PauliSeq ι)) (seq : PauliSeq ι) :
    (⋃ i : Fin (P ++ [seq]).length, hookSet (P ++ [seq])[i]) =
      (⋃ i : Fin P.length, hookSet P[i]) ∪ hookSet seq := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨⟨k, hk⟩, hx⟩
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < P.length
    · left
      refine ⟨⟨k, hlt⟩, ?_⟩
      simpa [List.getElem_append_left hlt] using hx
    · right
      have hk_eq : k = P.length := by omega
      subst hk_eq
      simpa using hx
  · rintro (⟨⟨k, hk⟩, hx⟩ | hx)
    · refine ⟨⟨k, by simp; omega⟩, ?_⟩
      simpa [List.getElem_append_left hk] using hx
    · refine ⟨⟨P.length, by simp⟩, ?_⟩
      simpa using hx

omit [Fintype ι] [DecidableEq ι] in
private lemma iUnion_cons {α : Type*}
    (hookSet : PauliSeq ι → Set α) (seq : PauliSeq ι) (ps : List (PauliSeq ι)) :
    (⋃ i : Fin (seq :: ps).length, hookSet (seq :: ps)[i]) =
      hookSet seq ∪ ⋃ i : Fin ps.length, hookSet ps[i] := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨⟨k, hk⟩, hx⟩
    cases k with
    | zero => exact Or.inl (by simpa using hx)
    | succ k' =>
      right
      exact ⟨⟨k', Nat.lt_of_succ_lt_succ hk⟩, by simpa using hx⟩
  · rintro (hx | ⟨⟨k, hk⟩, hx⟩)
    · exact ⟨⟨0, by simp⟩, by simpa using hx⟩
    · exact ⟨⟨k + 1, by simp; omega⟩, by simpa using hx⟩

private lemma globalBasisOrderingSearchAux_sound
    {HX HZ : Matrix r ι (ZMod 2)} {targetRank : ℕ}
    {ordMap : ((ι → ZMod 2) × (ι → ZMod 2)) → List (PauliSeq ι)}
    {hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (rest : List ((ι → ZMod 2) × (ι → ZMod 2)))
    {B : List ((ι → ZMod 2) × (ι → ZMod 2))} {P : List (PauliSeq ι)}
    {F : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    {B' : List ((ι → ZMod 2) × (ι → ZMod 2))} {P' : List (PauliSeq ι)}
    {F' : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (hrest : ∀ g ∈ rest, g ∈ checkRowSpace HX HZ)
    (hB_mem : ∀ g ∈ B, g ∈ checkRowSpace HX HZ)
    (hB_li : LinearIndependent (ZMod 2) (fun i : Fin B.length ↦ B[i]))
    (hlen : P.length = B.length)
    (hpair : ∀ (i : ℕ) (hi : i < B.length),
      IsValidPauliSeq (P[i]'(hlen.symm ▸ hi)) ∧ seqPair (P[i]'(hlen.symm ▸ hi)) = B[i])
    (hF : F = e1ErrorSet ι ∪ ⋃ i : Fin P.length, hookSet P[i])
    (hout : globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet rest B P F =
      some (B', P', F')) :
    B'.length = targetRank ∧ P'.length = targetRank ∧
      B'.Nodup ∧ LinearIndependent (ZMod 2) (fun i : Fin B'.length ↦ B'[i]) ∧
      (∀ g ∈ B', g ∈ checkRowSpace HX HZ) ∧
      (∀ (i : ℕ) (hi : i < B'.length) (hpi : i < P'.length),
        IsValidPauliSeq (P'[i]'hpi) ∧ seqPair (P'[i]'hpi) = B'[i]'hi) ∧
      F' = e1ErrorSet ι ∪ ⋃ i : Fin P'.length, hookSet P'[i] ∧
      IsBACFaultTolerant HX HZ F' := by
  classical
  induction rest generalizing B P F with
  | nil =>
    rw [globalBasisOrderingSearchAux] at hout
    by_cases hlenB : B.length = targetRank
    · simp only [hlenB, ↓reduceIte] at hout
      split_ifs at hout with hvalF
      cases hout
      refine ⟨hlenB, hlen.trans hlenB, List.nodup_iff_injective_getElem.mpr hB_li.injective,
        hB_li, hB_mem, fun i hi _ ↦ hpair i hi, hF,
        (isBACFaultTolerant_def _ _ _).mpr ⟨hF ▸ Or.inl zero_mem_e1ErrorSet, hvalF⟩⟩
    · simp [hlenB] at hout
  | cons g gs ih =>
    rw [globalBasisOrderingSearchAux] at hout
    by_cases hlenB : B.length = targetRank
    · simp only [hlenB, ↓reduceIte] at hout
      split_ifs at hout with hvalF
      cases hout
      refine ⟨hlenB, hlen.trans hlenB, List.nodup_iff_injective_getElem.mpr hB_li.injective,
        hB_li, hB_mem, fun i hi _ ↦ hpair i hi, hF,
        (isBACFaultTolerant_def _ _ _).mpr ⟨hF ▸ Or.inl zero_mem_e1ErrorSet, hvalF⟩⟩
    · simp only [hlenB, ↓reduceIte] at hout
      by_cases hspan : g ∈ Submodule.span (ZMod 2)
          (B.toFinset : Set ((ι → ZMod 2) × (ι → ZMod 2)))
      · simp only [hspan, ↓reduceIte] at hout
        exact ih (fun x hx ↦ hrest x (List.mem_cons_of_mem _ hx))
          hB_mem hB_li hlen hpair hF hout
      · simp only [hspan, ↓reduceIte] at hout
        split at hout
        · rename_i res hfind
          cases hout
          obtain ⟨⟨seq, H⟩, hmem, hcall⟩ := List.exists_of_findSome?_eq_some hfind
          have hloc := (mem_localOrderSearch_iff).mp hmem
          by_cases hval' : ValidErrorSet HX HZ (F ∪ H)
          · simp only [hval', ↓reduceIte] at hcall
            have hB_mem' : ∀ x ∈ B ++ [g], x ∈ checkRowSpace HX HZ := by
              intro x hx
              rcases List.mem_append.mp hx with hxB | hxg
              · exact hB_mem x hxB
              · have hxeq : x = g := List.mem_singleton.mp hxg
                exact hxeq ▸ hrest g (List.mem_cons_self ..)
            have hB_li' := linearIndependent_append_singleton hB_li hspan
            have hlen' : (P ++ [seq]).length = (B ++ [g]).length := by simp [hlen]
            have hpair' : ∀ (i : ℕ) (hi : i < (B ++ [g]).length),
                IsValidPauliSeq ((P ++ [seq])[i]'(hlen'.symm ▸ hi)) ∧
                  seqPair ((P ++ [seq])[i]'(hlen'.symm ▸ hi)) = (B ++ [g])[i] := by
              intro i hi
              by_cases hlt : i < B.length
              · have hltP : i < P.length := hlen.symm ▸ hlt
                simpa [List.getElem_append_left hlt, List.getElem_append_left hltP] using
                  hpair i hlt
              · have hi_eq : i = B.length := by simp at hi; omega
                subst hi_eq
                have hlenB_eq : B.length = P.length := hlen.symm
                simpa [hlenB_eq] using And.intro hloc.2.1 hloc.2.2.1
            have hF' : F ∪ H = e1ErrorSet ι ∪ ⋃ i : Fin (P ++ [seq]).length,
                hookSet (P ++ [seq])[i] := by
              rw [hF, hloc.2.2.2.1, iUnion_append_singleton, Set.union_assoc]
            exact ih (fun x hx ↦ hrest x (List.mem_cons_of_mem _ hx))
              hB_mem' hB_li' hlen' hpair' hF' hcall
          · simp [hval'] at hcall
        · exact ih (fun x hx ↦ hrest x (List.mem_cons_of_mem _ hx))
            hB_mem hB_li hlen hpair hF hout

/-- Soundness of the global search: any returned triple `(B, P, F)` consists of `targetRank`
linearly independent stabilizers from `checkRowSpace HX HZ`, valid matching Pauli sequences `P`,
and a bare-ancilla fault-tolerant error set `F = E_1 ∪ ⋃_i hookSet (P i)`. -/
theorem globalBasisOrderingSearch_sound
    {HX HZ : Matrix r ι (ZMod 2)} {targetRank : ℕ}
    {cand : List ((ι → ZMod 2) × (ι → ZMod 2))}
    {ordMap : ((ι → ZMod 2) × (ι → ZMod 2)) → List (PauliSeq ι)}
    {hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))}
    {B : List ((ι → ZMod 2) × (ι → ZMod 2))} {P : List (PauliSeq ι)}
    {F : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (hcand : ∀ g ∈ cand, g ∈ checkRowSpace HX HZ)
    (hout : globalBasisOrderingSearch HX HZ targetRank cand ordMap hookSet = some (B, P, F)) :
    B.length = targetRank ∧ P.length = targetRank ∧
      B.Nodup ∧ LinearIndependent (ZMod 2) (fun i : Fin B.length ↦ B[i]) ∧
      (∀ g ∈ B, g ∈ checkRowSpace HX HZ) ∧
      (∀ (i : ℕ) (hi : i < B.length) (hpi : i < P.length),
        IsValidPauliSeq (P[i]'hpi) ∧ seqPair (P[i]'hpi) = B[i]'hi) ∧
      F = e1ErrorSet ι ∪ ⋃ i : Fin P.length, hookSet P[i] ∧
      IsBACFaultTolerant HX HZ F := by
  have hF0 : e1ErrorSet ι = e1ErrorSet ι ∪ ⋃ i : Fin ([] : List (PauliSeq ι)).length,
      hookSet ([] : List (PauliSeq ι))[i] := by simp
  have hli0 : LinearIndependent (ZMod 2)
      (fun i : Fin ([] : List ((ι → ZMod 2) × (ι → ZMod 2))).length ↦
        ([] : List ((ι → ZMod 2) × (ι → ZMod 2)))[i]) := by
    rw [Fintype.linearIndependent_iff]
    intro c _ i
    exact Fin.elim0 i
  exact globalBasisOrderingSearchAux_sound cand hcand (by simp)
    hli0 rfl (fun _ hi ↦ absurd hi (by simp)) hF0 hout

private lemma globalBasisOrderingSearchAux_complete
    {HX HZ : Matrix r ι (ZMod 2)} {targetRank : ℕ}
    {ordMap : ((ι → ZMod 2) × (ι → ZMod 2)) → List (PauliSeq ι)}
    {hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (rest : List ((ι → ZMod 2) × (ι → ZMod 2)))
    {B B₁ : List ((ι → ZMod 2) × (ι → ZMod 2))} {P P₁ : List (PauliSeq ι)}
    {F : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (hsub : B₁.Sublist rest)
    (hlen : B.length + B₁.length = targetRank)
    (hPlen : P₁.length = B₁.length)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin (B ++ B₁).length ↦ (B ++ B₁)[i]))
    (hord : ∀ (k : ℕ) (hk : k < B₁.length),
      P₁[k]'(hPlen.symm ▸ hk) ∈ ordMap B₁[k] ∧
        IsValidPauliSeq (P₁[k]'(hPlen.symm ▸ hk)) ∧
        seqPair (P₁[k]'(hPlen.symm ▸ hk)) = B₁[k])
    (he1 : e1ErrorSet ι ⊆ F)
    (hval : ValidErrorSet HX HZ (F ∪ ⋃ i : Fin P₁.length, hookSet P₁[i])) :
    (globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet rest B P F).isSome := by
  classical
  induction rest generalizing B B₁ P P₁ F with
  | nil =>
    have hB1 : B₁ = [] := List.sublist_nil.mp hsub
    subst hB1
    have hBlen : B.length = targetRank := by simpa using hlen
    have hFval : ValidErrorSet HX HZ F :=
      ValidErrorSet.mono Set.subset_union_left hval
    rw [globalBasisOrderingSearchAux]
    simp [hBlen, hFval]
  | cons g gs ih =>
    by_cases hBlen : B.length = targetRank
    · have hFval : ValidErrorSet HX HZ F :=
        ValidErrorSet.mono Set.subset_union_left hval
      rw [globalBasisOrderingSearchAux]
      simp [hBlen, hFval]
    · rw [globalBasisOrderingSearchAux]
      simp only [hBlen, ↓reduceIte]
      cases hsub with
      | cons _ hsub' =>
        have hrec := ih (P := P) hsub' hlen hPlen hli hord he1 hval
        split_ifs with hspan
        · exact hrec
        · cases hfind : (localOrderSearch HX HZ g (ordMap g) hookSet).findSome? fun p ↦
              if ValidErrorSet HX HZ (F ∪ p.2) then
                globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet gs
                  (B ++ [g]) (P ++ [p.1]) (F ∪ p.2)
              else none with
          | some res => simp
          | none => exact hrec
      | cons_cons _ hsub' =>
        rename_i bs
        cases P₁ with
        | nil => simp at hPlen
        | cons seq ps =>
          have hpslen : ps.length = bs.length := by simpa using hPlen
          have hgnot : g ∉ Submodule.span (ZMod 2)
              (B.toFinset : Set ((ι → ZMod 2) × (ι → ZMod 2))) :=
            notMem_span_prefix_of_linearIndependent hli
          simp only [hgnot, ↓reduceIte]
          have h0 := hord 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          have hFsub : F ∪ hookSet seq ⊆
              F ∪ ⋃ i : Fin (seq :: ps).length, hookSet (seq :: ps)[i] := by
            rw [iUnion_cons]
            exact Set.union_subset_union_right F Set.subset_union_left
          have hval_step : ValidErrorSet HX HZ (F ∪ hookSet seq) :=
            ValidErrorSet.mono hFsub hval
          have hval_loc : ValidErrorSet HX HZ (e1ErrorSet ι ∪ hookSet seq) :=
            ValidErrorSet.mono (Set.union_subset_union_left _ he1) hval_step
          have hmem_loc : (seq, hookSet seq) ∈ localOrderSearch HX HZ g (ordMap g) hookSet :=
            mem_localOrderSearch_iff.mpr ⟨h0.1, h0.2.1, h0.2.2, rfl, hval_loc⟩
          have hlist_eq : (B ++ [g]) ++ bs = B ++ g :: bs := by simp
          let e : Fin ((B ++ [g]) ++ bs).length ≃ Fin (B ++ g :: bs).length :=
            finCongr (congrArg List.length hlist_eq)
          have hli' : LinearIndependent (ZMod 2)
              (fun i : Fin ((B ++ [g]) ++ bs).length ↦ ((B ++ [g]) ++ bs)[i]) := by
            have hcomp := hli.comp e e.injective
            have hfun : ((fun i : Fin (B ++ g :: bs).length ↦ (B ++ g :: bs)[i]) ∘ e) =
                (fun i : Fin ((B ++ [g]) ++ bs).length ↦ ((B ++ [g]) ++ bs)[i]) := by
              funext i
              simp [e, List.append_assoc]
            rwa [hfun] at hcomp
          have hord' : ∀ (k : ℕ) (hk : k < bs.length),
              ps[k]'(hpslen.symm ▸ hk) ∈ ordMap bs[k] ∧
                IsValidPauliSeq (ps[k]'(hpslen.symm ▸ hk)) ∧
                seqPair (ps[k]'(hpslen.symm ▸ hk)) = bs[k] := by
            intro k hk
            simpa using hord (k + 1) (Nat.succ_lt_succ hk)
          have hval' : ValidErrorSet HX HZ
              ((F ∪ hookSet seq) ∪ ⋃ i : Fin ps.length, hookSet ps[i]) := by
            rwa [Set.union_assoc, ← iUnion_cons]
          have hrec := ih (P := P ++ [seq]) hsub' (by simp at hlen ⊢; omega) hpslen hli' hord'
            (he1.trans Set.subset_union_left) hval'
          have hfind_isSome : ((localOrderSearch HX HZ g (ordMap g) hookSet).findSome? fun p ↦
              if ValidErrorSet HX HZ (F ∪ p.2) then
                globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet gs
                  (B ++ [g]) (P ++ [p.1]) (F ∪ p.2)
              else none).isSome := by
            rw [Option.isSome_iff_ne_none]
            intro hnone
            have hall := List.findSome?_eq_none_iff.mp hnone (seq, hookSet seq) hmem_loc
            simp only [hval_step, ↓reduceIte] at hall
            exact Option.isSome_iff_ne_none.mp hrec hall
          cases hfind : (localOrderSearch HX HZ g (ordMap g) hookSet).findSome? fun p ↦
              if ValidErrorSet HX HZ (F ∪ p.2) then
                globalBasisOrderingSearchAux HX HZ targetRank ordMap hookSet gs
                  (B ++ [g]) (P ++ [p.1]) (F ∪ p.2)
              else none with
          | some res => simp
          | none => simp [hfind] at hfind_isSome

/-- Completeness of the global search: if the candidate pool contains a linearly independent
sublist `B₀` of length `targetRank` with valid orderings `P₀` whose combined hook errors and
single-qubit errors form a valid error set, the search succeeds. -/
theorem globalBasisOrderingSearch_complete
    {HX HZ : Matrix r ι (ZMod 2)} {targetRank : ℕ}
    {cand B₀ : List ((ι → ZMod 2) × (ι → ZMod 2))}
    {ordMap : ((ι → ZMod 2) × (ι → ZMod 2)) → List (PauliSeq ι)}
    {hookSet : PauliSeq ι → Set ((ι → ZMod 2) × (ι → ZMod 2))}
    {P₀ : List (PauliSeq ι)}
    (hsub : B₀.Sublist cand)
    (hlen : B₀.length = targetRank)
    (hPlen : P₀.length = B₀.length)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin B₀.length ↦ B₀[i]))
    (hord : ∀ (k : ℕ) (hk : k < B₀.length),
      P₀[k]'(hPlen.symm ▸ hk) ∈ ordMap B₀[k] ∧
        IsValidPauliSeq (P₀[k]'(hPlen.symm ▸ hk)) ∧
        seqPair (P₀[k]'(hPlen.symm ▸ hk)) = B₀[k])
    (hval : ValidErrorSet HX HZ (e1ErrorSet ι ∪ ⋃ i : Fin P₀.length, hookSet P₀[i])) :
    (globalBasisOrderingSearch HX HZ targetRank cand ordMap hookSet).isSome := by
  exact globalBasisOrderingSearchAux_complete cand hsub (by simpa using hlen) hPlen
    (by simpa using hli) hord Set.Subset.rfl hval

/-- Finset of all `(B, P)` pairs explored by the global branch-and-bound search: `B` is an
`m`-element ordered sublist of `cand` indexed by strictly increasing indices, and `P` chooses one
candidate ordering from `ordMap g` for each selected stabilizer `g`. -/
@[nolint defsWithUnderscore]
def globalSearchCandidates {α : Type*} [Fintype α] [DecidableEq α]
    (cand : List ((α → ZMod 2) × (α → ZMod 2))) (m : ℕ)
    (ordMap : ((α → ZMod 2) × (α → ZMod 2)) → List (PauliSeq α)) :
    Finset (List ((α → ZMod 2) × (α → ZMod 2)) × List (PauliSeq α)) :=
  (Finset.powersetCard m (Finset.univ : Finset (Fin cand.length))).attach.biUnion fun ⟨I, hI⟩ ↦
    let hcard : I.card = m := (Finset.mem_powersetCard.mp hI).2
    let e := I.orderEmbOfFin hcard
    let B : List ((α → ZMod 2) × (α → ZMod 2)) :=
      List.ofFn fun j : Fin m ↦ cand[(e j).1]'(e j).2
    (Fintype.piFinset fun j : Fin m ↦ (ordMap (cand[(e j).1]'(e j).2)).toFinset).image
      fun f ↦ (B, List.ofFn f)

/-- Worst-case branch-and-bound cardinality upper bound for global generator-and-ordering search. -/
theorem global_search_branch_bound {α : Type*} [Fintype α] [DecidableEq α]
    (cand : List ((α → ZMod 2) × (α → ZMod 2))) (m wMax : ℕ)
    (ordMap : ((α → ZMod 2) × (α → ZMod 2)) → List (PauliSeq α))
    (hord : ∀ g ∈ cand, (ordMap g).length ≤ wMax.factorial) :
    (globalSearchCandidates cand m ordMap).card ≤
      Nat.choose cand.length m * wMax.factorial ^ m := by
  classical
  unfold globalSearchCandidates
  calc ((Finset.powersetCard m (Finset.univ : Finset (Fin cand.length))).attach.biUnion _).card
      ≤ ∑ x ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin cand.length))).attach,
          ((Fintype.piFinset fun j : Fin m ↦
            (ordMap (cand[(x.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2).2 j).1]'(
              x.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2).2 j).2)).toFinset).image
            fun f ↦ (List.ofFn fun j : Fin m ↦
              cand[(x.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2).2 j).1]'(
                x.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.2).2 j).2,
              List.ofFn f)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin cand.length))).attach,
          wMax.factorial ^ m := by
        refine Finset.sum_le_sum fun ⟨I, hI⟩ _ ↦ ?_
        have hcard : I.card = m := (Finset.mem_powersetCard.mp hI).2
        let e := I.orderEmbOfFin hcard
        calc ((Fintype.piFinset fun j : Fin m ↦
                (ordMap (cand[(e j).1]'(e j).2)).toFinset).image _).card
            ≤ (Fintype.piFinset fun j : Fin m ↦
                (ordMap (cand[(e j).1]'(e j).2)).toFinset).card := Finset.card_image_le
          _ = ∏ j : Fin m, (ordMap (cand[(e j).1]'(e j).2)).toFinset.card :=
              Fintype.card_piFinset _
          _ ≤ ∏ _j : Fin m, wMax.factorial := by
              refine Finset.prod_le_prod fun j _ ↦ ?_
              exact (List.toFinset_card_le _).trans (hord _ (List.getElem_mem _))
          _ = wMax.factorial ^ m := by simp
    _ = Nat.choose cand.length m * wMax.factorial ^ m := by
        simp [Finset.card_attach, Finset.card_powersetCard]

end GlobalSearch

/-! ## Section 3: Pivot Independence of the Graph-Code Stabilizer Group -/

section PivotIndependence

variable {n : ℕ}

private lemma skipPivot_injective (piv : Fin n) : Function.Injective (skipPivot piv) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  rw [skipPivot_val, skipPivot_val] at hv
  ext
  split_ifs at hv <;> omega

private lemma exists_skipPivot_of_ne (piv j : Fin n) (h : j ≠ piv) :
    ∃ i : Fin (n - 1), skipPivot piv i = j := by
  have hjne : j.val ≠ piv.val := fun hv ↦ h (Fin.ext hv)
  by_cases hlt : j.val < piv.val
  · refine ⟨⟨j.val, by have := piv.isLt; omega⟩, ?_⟩
    ext; rw [skipPivot_val]; simp [hlt]
  · refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_⟩
    ext; rw [skipPivot_val]; dsimp only; split_ifs <;> omega

private lemma sum_fin_eq_add_skipPivot {α : Type*} [AddCommMonoid α]
    (piv : Fin n) (f : Fin n → α) :
    ∑ j : Fin n, f j = f piv + ∑ i : Fin (n - 1), f (skipPivot piv i) := by
  cases n with
  | zero => exact Fin.elim0 piv
  | succ m =>
    simp only [skipPivot_succ]
    exact Fin.sum_univ_succAbove f piv

/-- Canonical pivot basis vector `t_i^(p) = e_i + b_i e_p` in `b^⊥`. -/
@[nolint defsWithUnderscore]
def pivotBasisVec (b : Fin n → ZMod 2) (piv : Fin n) (i : Fin (n - 1)) : Fin n → ZMod 2 :=
  Pi.single (skipPivot piv i) 1 + b (skipPivot piv i) • Pi.single piv 1

theorem pivotBasisVec_def (b : Fin n → ZMod 2) (piv : Fin n) (i : Fin (n - 1)) :
    pivotBasisVec b piv i =
      Pi.single (skipPivot piv i) 1 + b (skipPivot piv i) • Pi.single piv 1 := by rfl

@[simp]
theorem pivotBasisVec_apply (b : Fin n → ZMod 2) (piv : Fin n) (i : Fin (n - 1)) (j : Fin n) :
    pivotBasisVec b piv i j =
      (if j = skipPivot piv i then (1 : ZMod 2) else 0) +
        b (skipPivot piv i) * (if j = piv then (1 : ZMod 2) else 0) := by
  simp [pivotBasisVec, Pi.single_apply]

theorem encodeSingleMessageHX_row_eq_pivotBasisVec (b : Fin n → ZMod 2) (piv : Fin n)
    (i : Fin (n - 1)) :
    (encodeSingleMessageHX b piv).row i = pivotBasisVec b piv i := by
  ext j
  simp only [Matrix.row_apply, encodeSingleMessageHX_apply, pivotBasisVec_apply, eq_comm]

theorem encodeSingleMessageHZ_row_eq_mulVec_pivotBasisVec (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (b : Fin n → ZMod 2) (piv : Fin n) (i : Fin (n - 1)) :
    (encodeSingleMessageHZ G b piv).row i = G.adjMatrix (ZMod 2) *ᵥ pivotBasisVec b piv i := by
  ext j
  rw [pivotBasisVec_def, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Matrix.row_apply, encodeSingleMessageHZ_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : G.adjMatrix (ZMod 2) j (skipPivot piv i) =
      G.adjMatrix (ZMod 2) (skipPivot piv i) j := by
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  have h2 : G.adjMatrix (ZMod 2) j piv = G.adjMatrix (ZMod 2) piv j := by
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [h1, h2]

theorem dotProduct_pivotBasisVec (b : Fin n → ZMod 2) {piv : Fin n} (hpiv : b piv = 1)
    (i : Fin (n - 1)) :
    b ⬝ᵥ pivotBasisVec b piv i = 0 := by
  rw [pivotBasisVec_def, dotProduct_add, dotProduct_smul]
  simp only [smul_eq_mul, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hpiv, mul_one]
  exact zmod2_add_self _

theorem linearIndependent_pivotBasisVec (b : Fin n → ZMod 2) (piv : Fin n) :
    LinearIndependent (ZMod 2) (pivotBasisVec b piv) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have heval := congrArg (fun f : Fin n → ZMod 2 ↦ f (skipPivot piv j)) hc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    pivotBasisVec_apply, skipPivot_ne piv j, ↓reduceIte, mul_zero, add_zero] at heval
  have hsum : ∑ i : Fin (n - 1), c i * (if skipPivot piv j = skipPivot piv i then 1 else 0) =
      c j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : skipPivot piv j ≠ skipPivot piv i :=
        fun h ↦ hij (skipPivot_injective piv h).symm
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rwa [hsum] at heval

theorem eq_sum_pivotBasisVec_of_dotProduct_eq_zero {b u : Fin n → ZMod 2} {piv : Fin n}
    (hpiv : b piv = 1) (hbu : b ⬝ᵥ u = 0) :
    u = ∑ i : Fin (n - 1), u (skipPivot piv i) • pivotBasisVec b piv i := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pivotBasisVec_apply]
  by_cases hj : j = piv
  · subst j
    simp only [↓reduceIte, mul_one]
    have hneq : ∀ i : Fin (n - 1), (if piv = skipPivot piv i then (1 : ZMod 2) else 0) = 0 :=
      fun i ↦ by simp [(skipPivot_ne piv i).symm]
    simp_rw [hneq, zero_add]
    have hdot := hbu
    rw [dotProduct, sum_fin_eq_add_skipPivot piv, hpiv, one_mul] at hdot
    have heq := zmod2_eq_of_add_eq_zero hdot
    rw [heq]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · obtain ⟨i₀, hi₀⟩ := exists_skipPivot_of_ne piv j hj
    simp only [hj, ↓reduceIte, mul_zero, add_zero]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hii₀
      have hne : j ≠ skipPivot piv i := by
        rw [← hi₀]; exact fun h ↦ hii₀ (skipPivot_injective piv h).symm
      simp [hne]
    · intro hi₀'; exact absurd (Finset.mem_univ i₀) hi₀'

theorem mem_span_pivotBasisVec_iff (b : Fin n → ZMod 2) {piv : Fin n} (hpiv : b piv = 1)
    (u : Fin n → ZMod 2) :
    u ∈ Submodule.span (ZMod 2) (Set.range (pivotBasisVec b piv)) ↔ b ⬝ᵥ u = 0 := by
  constructor
  · intro hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by simp [dotProduct_add, hx, hy])
      (fun a x _ hx ↦ by simp [dotProduct_smul, hx]) hu
    rintro _ ⟨i, rfl⟩
    exact dotProduct_pivotBasisVec b hpiv i
  · intro hbu
    rw [eq_sum_pivotBasisVec_of_dotProduct_eq_zero hpiv hbu]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Pivot-independent binary stabilizer set `S(A, b) = {(u, A u) | b · u = 0}`. -/
@[nolint defsWithUnderscore]
def graphCodeStabilizerSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → ZMod 2) : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  { v | ∃ u : Fin n → ZMod 2, b ⬝ᵥ u = 0 ∧ v = (u, G.adjMatrix (ZMod 2) *ᵥ u) }

theorem graphCodeStabilizerSet_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → ZMod 2) :
    graphCodeStabilizerSet G b =
      { v | ∃ u : Fin n → ZMod 2, b ⬝ᵥ u = 0 ∧ v = (u, G.adjMatrix (ZMod 2) *ᵥ u) } := by rfl

@[simp]
theorem mem_graphCodeStabilizerSet_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → ZMod 2) (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    v ∈ graphCodeStabilizerSet G b ↔
      ∃ u : Fin n → ZMod 2, b ⬝ᵥ u = 0 ∧ v = (u, G.adjMatrix (ZMod 2) *ᵥ u) := Iff.rfl

theorem mem_checkRowSpace_encodeSingleMessage_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → ZMod 2) {piv : Fin n} (hpiv : b piv = 1)
    (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    v ∈ checkRowSpace (encodeSingleMessageHX b piv) (encodeSingleMessageHZ G b piv) ↔
      v ∈ graphCodeStabilizerSet G b := by
  have hrowX : ∀ i : Fin (n - 1), encodeSingleMessageHX b piv i = pivotBasisVec b piv i :=
    fun i ↦ encodeSingleMessageHX_row_eq_pivotBasisVec b piv i
  have hrowZ : ∀ i : Fin (n - 1),
      encodeSingleMessageHZ G b piv i = G.adjMatrix (ZMod 2) *ᵥ pivotBasisVec b piv i :=
    fun i ↦ encodeSingleMessageHZ_row_eq_mulVec_pivotBasisVec G b piv i
  rw [mem_checkRowSpace_iff, mem_graphCodeStabilizerSet_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c ᵥ* encodeSingleMessageHX b piv, ?_, ?_⟩
    · rw [Matrix.vecMul_eq_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [dotProduct_smul, hrowX i, dotProduct_pivotBasisVec b hpiv i, smul_zero]
    · apply Prod.ext
      · rfl
      · dsimp only
        rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_smul, hrowX i, hrowZ i]
  · rintro ⟨u, hbu, rfl⟩
    let c : Fin (n - 1) → ZMod 2 := fun i ↦ u (skipPivot piv i)
    refine ⟨c, ?_⟩
    have hu : c ᵥ* encodeSingleMessageHX b piv = u := by
      rw [Matrix.vecMul_eq_sum]
      simp_rw [hrowX]
      exact (eq_sum_pivotBasisVec_of_dotProduct_eq_zero hpiv hbu).symm
    have hZ : c ᵥ* encodeSingleMessageHZ G b piv = G.adjMatrix (ZMod 2) *ᵥ u := by
      rw [← hu, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hrowX i, hrowZ i]
    exact Prod.ext hu.symm hZ.symm

theorem checkRowSpace_encodeSingleMessage_eq_graphCodeStabilizerSet (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (b : Fin n → ZMod 2) {piv : Fin n} (hpiv : b piv = 1) :
    (checkRowSpace (encodeSingleMessageHX b piv) (encodeSingleMessageHZ G b piv) : Set _) =
      graphCodeStabilizerSet G b :=
  Set.ext fun v ↦ mem_checkRowSpace_encodeSingleMessage_iff G b hpiv v

private lemma pauliHermUnitary_graphGen_mul (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (hij : i ≠ j) :
    pauliHermUnitary (Pi.single i 1) (G.adjMatrix (ZMod 2) *ᵥ Pi.single i 1) *
      pauliHermUnitary (Pi.single j 1) (G.adjMatrix (ZMod 2) *ᵥ Pi.single j 1) =
    pauliHermUnitary (Pi.single i 1 + Pi.single j 1)
      (G.adjMatrix (ZMod 2) *ᵥ (Pi.single i 1 + Pi.single j 1)) := by
  let A := G.adjMatrix (ZMod 2)
  have hAxx : ∀ k : Fin n, A k k = 0 := fun k ↦ by
    simp [A, SimpleGraph.adjMatrix_apply]
  have hdiag : ∀ k : Fin n, (A *ᵥ Pi.single k 1) k = 0 := fun k ↦ by
    simp [A, Matrix.mulVec, dotProduct, Pi.single_apply, SimpleGraph.adjMatrix_apply]
  have hsym : ∀ k l : Fin n, (A *ᵥ Pi.single k 1) l = A l k := fun k l ↦ by
    simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum_single : ∀ k : Fin n,
      (∑ x : Fin n,
        ((Pi.single k (1 : ZMod 2) : Fin n → ZMod 2) x * (A *ᵥ Pi.single k 1) x).val) = 0 :=
    fun k ↦ by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxk : x = k
      · subst x; simp [hdiag]
      · simp [hxk]
  have hdot : (A *ᵥ Pi.single i 1) ⬝ᵥ Pi.single j 1 = A j i := by
    simp [dotProduct, Pi.single_apply, hsym]
  have hsum_pair :
      (∑ x : Fin n,
        ((((Pi.single i (1 : ZMod 2) + Pi.single j 1) : Fin n → ZMod 2) x) *
          (A *ᵥ (Pi.single i 1 + Pi.single j 1)) x).val) = 2 * (A j i).val := by
    have hterms : ∀ x : Fin n,
        ((((Pi.single i (1 : ZMod 2) + Pi.single j 1) : Fin n → ZMod 2) x) *
          (A *ᵥ (Pi.single i 1 + Pi.single j 1)) x).val =
          if x = i ∨ x = j then (A j i).val else 0 := fun x ↦ by
      by_cases hxi : x = i
      · subst x
        have hji : A i j = A j i := by simp [A, SimpleGraph.adjMatrix_apply, G.adj_comm]
        simp [hij, Matrix.mulVec_add, hAxx, hji]
      · by_cases hxj : x = j
        · subst x
          simp [hij.symm, Matrix.mulVec_add, hAxx]
        · simp [hxi, hxj]
    simp_rw [hterms]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hfilt : (Finset.univ.filter fun x : Fin n ↦ x = i ∨ x = j) = {i, j} := by
      ext x; simp
    rw [hfilt, Finset.card_pair hij, smul_eq_mul]
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_pauliHermUnitary, coe_pauliHermUnitary, coe_pauliHermUnitary]
  rw [pauliHermOp_eq_smul_pauliOp, pauliHermOp_eq_smul_pauliOp, pauliHermOp_eq_smul_pauliOp,
    hsum_single i, hsum_single j, hsum_pair, pow_zero, one_smul, one_smul,
    Matrix.pauliOp_mul, hdot, Matrix.mulVec_add, pow_mul, Complex.I_sq]

private lemma pauliHermUnitary_encodeSingleMessage_row (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (b : Fin n → ZMod 2) (piv : Fin n) (k : Fin (n - 1)) :
    pauliHermUnitary ((encodeSingleMessageHX b piv).row k)
      ((encodeSingleMessageHZ G b piv).row k) =
      if b (skipPivot piv k) = 0 then
        pauliHermUnitary (Pi.single (skipPivot piv k) 1)
          (G.adjMatrix (ZMod 2) *ᵥ Pi.single (skipPivot piv k) 1)
      else
        pauliHermUnitary (Pi.single (skipPivot piv k) 1)
          (G.adjMatrix (ZMod 2) *ᵥ Pi.single (skipPivot piv k) 1) *
        pauliHermUnitary (Pi.single piv 1)
          (G.adjMatrix (ZMod 2) *ᵥ Pi.single piv 1) := by
  rw [encodeSingleMessageHX_row_eq_pivotBasisVec,
    encodeSingleMessageHZ_row_eq_mulVec_pivotBasisVec, pivotBasisVec_def]
  rcases zmod2_eq_zero_or_one (b (skipPivot piv k)) with h0 | h1
  · simp [h0]
  · simp only [h1, one_ne_zero, ↓reduceIte, one_smul]
    exact (pauliHermUnitary_graphGen_mul G (skipPivot_ne piv k)).symm

private lemma checkStabilizerSubgroup_encodeSingleMessage_le (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (b : Fin n → ZMod 2) {p₁ p₂ : Fin n}
    (hp₁ : b p₁ = 1) (hp₂ : b p₂ = 1) :
    checkStabilizerSubgroup (encodeSingleMessageHX b p₁) (encodeSingleMessageHZ G b p₁) ≤
      checkStabilizerSubgroup (encodeSingleMessageHX b p₂) (encodeSingleMessageHZ G b p₂) := by
  let g : Fin n → unitaryGroup (Fin n → ZMod 2) ℂ := fun v ↦
    pauliHermUnitary (Pi.single v 1) (G.adjMatrix (ZMod 2) *ᵥ Pi.single v 1)
  have hg_comm : ∀ u v : Fin n, Commute (g u) (g v) := fun u v ↦ by
    rw [pauliHermUnitary_comm_iff, symplecticPairing_def]
    have hdot : ∀ a c : Fin n,
        Pi.single a (1 : ZMod 2) ⬝ᵥ (G.adjMatrix (ZMod 2) *ᵥ Pi.single c 1) =
          G.adjMatrix (ZMod 2) a c := fun a c ↦ by
      rw [dotProduct]
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.mem_univ, ite_true,
        Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    have hsym : G.adjMatrix (ZMod 2) u v = G.adjMatrix (ZMod 2) v u := by
      simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
    rw [hdot u v, dotProduct_comm, hdot v u, hsym]
    exact zmod2_add_self _
  have hg_sq : ∀ v : Fin n, g v * g v = 1 := fun v ↦ by
    rw [← sq]
    exact pauliHermUnitary_sq_eq_one (Pi.single v 1) (G.adjMatrix (ZMod 2) *ᵥ Pi.single v 1)
  have hmem_zero : ∀ v : Fin n, b v = 0 →
      g v ∈ checkStabilizerSubgroup (encodeSingleMessageHX b p₂)
        (encodeSingleMessageHZ G b p₂) := by
    intro v hv
    have hvne : v ≠ p₂ := fun h ↦ by rw [h, hp₂] at hv; exact one_ne_zero hv
    obtain ⟨k, hk⟩ := exists_skipPivot_of_ne p₂ v hvne
    have hrow := pauliHermUnitary_row_mem_checkStabilizerSubgroup
      (encodeSingleMessageHX b p₂) (encodeSingleMessageHZ G b p₂) k
    rw [pauliHermUnitary_encodeSingleMessage_row] at hrow
    simp only [hk, hv, ↓reduceIte] at hrow
    exact hrow
  have hmem_pair : ∀ v : Fin n, b v = 1 → v ≠ p₂ →
      g v * g p₂ ∈ checkStabilizerSubgroup (encodeSingleMessageHX b p₂)
        (encodeSingleMessageHZ G b p₂) := by
    intro v hv hvne
    obtain ⟨k, hk⟩ := exists_skipPivot_of_ne p₂ v hvne
    have hrow := pauliHermUnitary_row_mem_checkStabilizerSubgroup
      (encodeSingleMessageHX b p₂) (encodeSingleMessageHZ G b p₂) k
    rw [pauliHermUnitary_encodeSingleMessage_row] at hrow
    simp only [hk, hv, one_ne_zero, ↓reduceIte] at hrow
    exact hrow
  let HX₁ := encodeSingleMessageHX b p₁
  let HZ₁ := encodeSingleMessageHZ G b p₁
  let S₁ := checkStabilizerSubgroup HX₁ HZ₁
  let S₂ := checkStabilizerSubgroup (encodeSingleMessageHX b p₂) (encodeSingleMessageHZ G b p₂)
  let gen : Fin (n - 1) → unitaryGroup (Fin n → ZMod 2) ℂ := fun k ↦
    pauliHermUnitary (HX₁.row k) (HZ₁.row k)
  let G₁ : Subgroup (unitaryGroup (Fin n → ZMod 2) ℂ) := Subgroup.closure (Set.range gen)
  have hG₁_le_S₁ : G₁ ≤ S₁ := by
    rw [Subgroup.closure_le]
    rintro U ⟨k, rfl⟩
    exact pauliHermUnitary_row_mem_checkStabilizerSubgroup HX₁ HZ₁ k
  have hG₁_le_S₂ : G₁ ≤ S₂ := by
    rw [Subgroup.closure_le]
    rintro U ⟨k, rfl⟩
    change pauliHermUnitary ((encodeSingleMessageHX b p₁).row k)
      ((encodeSingleMessageHZ G b p₁).row k) ∈ S₂
    rw [pauliHermUnitary_encodeSingleMessage_row]
    set v := skipPivot p₁ k
    have hvne : v ≠ p₁ := skipPivot_ne p₁ k
    rcases zmod2_eq_zero_or_one (b v) with hv0 | hv1
    · simp only [hv0, ↓reduceIte]
      exact hmem_zero v hv0
    · simp only [hv1, one_ne_zero, ↓reduceIte]
      change g v * g p₁ ∈ S₂
      by_cases hp : p₁ = p₂
      · subst hp; exact hmem_pair v hv1 hvne
      · by_cases hvp₂ : v = p₂
        · rw [hvp₂, (hg_comm p₂ p₁).eq]
          exact hmem_pair p₁ hp₁ hp
        · have h1 := hmem_pair v hv1 hvp₂
          have h2 := hmem_pair p₁ hp₁ hp
          have hmul := Subgroup.mul_mem _ h1 h2
          have heq : (g v * g p₂) * (g p₁ * g p₂) = g v * g p₁ := by
            calc (g v * g p₂) * (g p₁ * g p₂)
                = g v * (g p₂ * g p₁) * g p₂ := by simp [mul_assoc]
              _ = g v * (g p₁ * g p₂) * g p₂ := by rw [(hg_comm p₂ p₁).eq]
              _ = g v * g p₁ * (g p₂ * g p₂) := by simp [mul_assoc]
              _ = g v * g p₁ := by rw [hg_sq p₂, mul_one]
          rwa [heq] at hmul
  let wordAux : List (Fin (n - 1)) → (Fin (n - 1) → ZMod 2) → G₁ :=
    fun l c ↦ l.foldr
      (fun k acc ↦ (if c k = 1 then ⟨gen k, Subgroup.subset_closure ⟨k, rfl⟩⟩ else 1) * acc) 1
  have hword_repr : ∀ (l : List (Fin (n - 1))) (c : Fin (n - 1) → ZMod 2),
      pauliSymplecticRepr
        ⟨(wordAux l c).1,
          checkStabilizerSubgroup_le_pauliGroup HX₁ HZ₁ (hG₁_le_S₁ (wordAux l c).2)⟩ =
        (l.map fun k ↦ c k • (HX₁.row k, HZ₁.row k)).sum := by
    intro l c
    induction l with
    | nil =>
      change pauliSymplecticRepr (1 : pauliGroup (Fin n)) = 0
      exact pauliSymplecticRepr_one
    | cons k ks ih =>
      let head : pauliGroup (Fin n) :=
        ⟨(if c k = 1 then gen k else 1), by
          split_ifs
          · exact pauliHermUnitary_mem_pauliGroup _ _
          · exact Subgroup.one_mem _⟩
      let tail : pauliGroup (Fin n) :=
        ⟨(wordAux ks c).1,
          checkStabilizerSubgroup_le_pauliGroup HX₁ HZ₁ (hG₁_le_S₁ (wordAux ks c).2)⟩
      have hmul_eq :
          (⟨(wordAux (k :: ks) c).1,
              checkStabilizerSubgroup_le_pauliGroup HX₁ HZ₁ (hG₁_le_S₁ (wordAux (k :: ks) c).2)⟩ :
            pauliGroup (Fin n)) = head * tail := by
        apply Subtype.ext
        simp only [wordAux, List.foldr_cons, head, tail, Subgroup.coe_mul]
        split_ifs <;> rfl
      rw [hmul_eq, pauliSymplecticRepr_mul, ih, List.map_cons, List.sum_cons]
      congr 1
      rcases zmod2_eq_zero_or_one (c k) with h0 | h1
      · have hhead : head = 1 := by
          apply Subtype.ext; simp [head, h0]
        rw [hhead, pauliSymplecticRepr_one, h0, zero_smul]; rfl
      · have hhead : head = ⟨gen k, pauliHermUnitary_mem_pauliGroup _ _⟩ := by
          apply Subtype.ext; simp [head, h1]
        rw [hhead, pauliSymplecticRepr_pauliHermUnitary, h1, one_smul]
  let word : (Fin (n - 1) → ZMod 2) → G₁ := wordAux (List.finRange (n - 1))
  have hword_inj : Function.Injective word := by
    intro c₁ c₂ hEq
    have hrepr : pauliSymplecticRepr
        ⟨(word c₁).1, checkStabilizerSubgroup_le_pauliGroup HX₁ HZ₁ (hG₁_le_S₁ (word c₁).2)⟩ =
      pauliSymplecticRepr
        ⟨(word c₂).1, checkStabilizerSubgroup_le_pauliGroup HX₁ HZ₁ (hG₁_le_S₁ (word c₂).2)⟩ := by
      congr 1
      exact Subtype.ext (congrArg (fun x : G₁ ↦ x.1) hEq)
    rw [hword_repr, hword_repr] at hrepr
    have hsum_eq : ∀ c : Fin (n - 1) → ZMod 2,
        ((List.finRange (n - 1)).map fun k ↦ c k • (HX₁.row k, HZ₁.row k)).sum =
          ∑ k : Fin (n - 1), c k • (HX₁.row k, HZ₁.row k) := fun c ↦ by
      rw [Fin.sum_univ_def]
    rw [hsum_eq, hsum_eq] at hrepr
    have hdiff : ∑ k : Fin (n - 1), (c₁ k + c₂ k) • (HX₁.row k, HZ₁.row k) = 0 := by
      have hadd : ∑ k : Fin (n - 1), c₁ k • (HX₁.row k, HZ₁.row k) +
          ∑ k : Fin (n - 1), c₂ k • (HX₁.row k, HZ₁.row k) = 0 := by
        rw [hrepr, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [← add_smul, zmod2_add_self, zero_smul]
      simpa [← Finset.sum_add_distrib, ← add_smul] using hadd
    have hli := linearIndependent_encodeSingleMessage G b hp₁
    have hzero := Fintype.linearIndependent_iff.mp hli (fun k ↦ c₁ k + c₂ k) hdiff
    ext k
    exact zmod2_eq_of_add_eq_zero (hzero k)
  have hcardS₁ : Nat.card S₁ = 2 ^ (n - 1) := by
    simpa [S₁, HX₁, HZ₁] using natCard_checkStabilizerSubgroup
      (isSymplecticCheckPair_encodeSingleMessage G b hp₁)
      (linearIndependent_encodeSingleMessage G b hp₁)
  have : Finite S₁ := Nat.finite_of_card_ne_zero (by rw [hcardS₁]; positivity)
  have : Finite G₁ := Finite.of_injective (Subgroup.inclusion hG₁_le_S₁)
    (Subgroup.inclusion_injective hG₁_le_S₁)
  have hle_card : 2 ^ (n - 1) ≤ Nat.card G₁ := by
    have := Nat.card_le_card_of_injective word hword_inj
    simpa [Nat.card_fun, ZMod.card] using this
  have hcard_eq : Nat.card G₁ = Nat.card S₁ :=
    le_antisymm
      (Nat.card_le_card_of_injective (Subgroup.inclusion hG₁_le_S₁)
        (Subgroup.inclusion_injective hG₁_le_S₁))
      (hcardS₁.symm ▸ hle_card)
  have hS₁_le_G₁ : S₁ ≤ G₁ := by
    intro U hU
    classical
    let _ : Fintype S₁ := Fintype.ofFinite S₁
    let _ : Fintype G₁ := Fintype.ofFinite G₁
    have hcard_fin : Fintype.card G₁ = Fintype.card S₁ := by
      simpa [Nat.card_eq_fintype_card] using hcard_eq
    have hbij : Function.Bijective (Subgroup.inclusion hG₁_le_S₁) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨Subgroup.inclusion_injective hG₁_le_S₁, hcard_fin⟩
    obtain ⟨V, hVU⟩ := hbij.2 ⟨U, hU⟩
    have hveq : V.1 = U := congrArg Subtype.val hVU
    exact hveq ▸ V.2
  exact hS₁_le_G₁.trans hG₁_le_S₂

/-- Pivot independence of the full unitary stabilizer subgroup of a single-message graph code. -/
theorem checkStabilizerSubgroup_encodeSingleMessage_eq (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (b : Fin n → ZMod 2) {p₁ p₂ : Fin n}
    (hp₁ : b p₁ = 1) (hp₂ : b p₂ = 1) :
    checkStabilizerSubgroup (encodeSingleMessageHX b p₁) (encodeSingleMessageHZ G b p₁) =
      checkStabilizerSubgroup (encodeSingleMessageHX b p₂) (encodeSingleMessageHZ G b p₂) :=
  le_antisymm
    (checkStabilizerSubgroup_encodeSingleMessage_le G b hp₁ hp₂)
    (checkStabilizerSubgroup_encodeSingleMessage_le G b hp₂ hp₁)

end PivotIndependence

/-! ## Section 4: Graph Error Coordinates and Hook-Error Decomposition -/

section GraphErrorCoordinates

variable {n : ℕ}

/-- Support `W(u) = supp(u) ∪ supp(A u)` of the graph-code stabilizer element `(u, A u)`. -/
@[nolint defsWithUnderscore]
def graphStabilizerSupport (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ u v ≠ 0 ∨ (G.adjMatrix (ZMod 2) *ᵥ u) v ≠ 0

theorem graphStabilizerSupport_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) :
    graphStabilizerSupport G u =
      Finset.univ.filter fun v ↦ u v ≠ 0 ∨ (G.adjMatrix (ZMod 2) *ᵥ u) v ≠ 0 := by rfl

@[simp]
theorem mem_graphStabilizerSupport_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (v : Fin n) :
    v ∈ graphStabilizerSupport G u ↔ u v ≠ 0 ∨ (G.adjMatrix (ZMod 2) *ᵥ u) v ≠ 0 := by
  simp [graphStabilizerSupport]

/-- Local single-qubit Pauli factor `μ_v(u) = (u_v e_v, (A u)_v e_v)` at vertex `v`. -/
@[nolint defsWithUnderscore]
def graphLocalPauli (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (v : Fin n) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (u v • Pi.single v 1, (G.adjMatrix (ZMod 2) *ᵥ u) v • Pi.single v 1)

theorem graphLocalPauli_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (v : Fin n) :
    graphLocalPauli G u v =
      (u v • Pi.single v 1, (G.adjMatrix (ZMod 2) *ᵥ u) v • Pi.single v 1) := by rfl

@[simp]
theorem graphLocalPauli_fst (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (v : Fin n) :
    (graphLocalPauli G u v).1 = u v • Pi.single v 1 := by rfl

@[simp]
theorem graphLocalPauli_snd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (v : Fin n) :
    (graphLocalPauli G u v).2 = (G.adjMatrix (ZMod 2) *ᵥ u) v • Pi.single v 1 := by rfl

theorem sum_graphLocalPauli_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) :
    (u, G.adjMatrix (ZMod 2) *ᵥ u) =
      ∑ v ∈ graphStabilizerSupport G u, graphLocalPauli G u v := by
  have hsum_univ : ∑ v ∈ graphStabilizerSupport G u, graphLocalPauli G u v =
      ∑ v : Fin n, graphLocalPauli G u v := by
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    simp only [mem_graphStabilizerSupport_iff, not_or, not_not] at hv
    simp [graphLocalPauli, hv.1, hv.2]
  rw [hsum_univ]
  apply Prod.ext
  · ext w
    simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · ext w
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Graph-coordinate vector `q_A(E) = z + A x` reducing a Pauli error `E = (x, z)` modulo the
parent graph-state stabilizers. -/
@[nolint defsWithUnderscore]
def graphCoordVec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin n → ZMod 2 :=
  e.2 + G.adjMatrix (ZMod 2) *ᵥ e.1

theorem graphCoordVec_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    graphCoordVec G e = e.2 + G.adjMatrix (ZMod 2) *ᵥ e.1 := by rfl

@[simp]
theorem graphCoordVec_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphCoordVec G 0 = 0 := by
  simp [graphCoordVec]

@[simp]
theorem graphCoordVec_add (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    graphCoordVec G (e₁ + e₂) = graphCoordVec G e₁ + graphCoordVec G e₂ := by
  simp only [graphCoordVec, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]
  abel

theorem graphCoordVec_graphLocalPauli (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (v : Fin n) :
    graphCoordVec G (graphLocalPauli G u v) =
      (G.adjMatrix (ZMod 2) *ᵥ u) v • Pi.single v 1 +
        u v • (G.adjMatrix (ZMod 2) *ᵥ Pi.single v 1) := by
  simp [graphCoordVec, graphLocalPauli, Matrix.mulVec_smul]

theorem symplecticPairing_graphGen_eq_dotProduct_graphCoordVec (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : Fin n → ZMod 2) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticPairing u (G.adjMatrix (ZMod 2) *ᵥ u) e.1 e.2 = u ⬝ᵥ graphCoordVec G e := by
  rw [symplecticPairing_def, graphCoordVec_def, dotProduct_add]
  congr 1
  rw [dotProduct_comm, Matrix.dotProduct_mulVec]
  have hsym : (G.adjMatrix (ZMod 2))ᵀ = G.adjMatrix (ZMod 2) :=
    (SimpleGraph.isSymm_adjMatrix G).eq
  rw [dotProduct_comm, ← Matrix.mulVec_transpose, hsym]

/-- Two Pauli errors produce the same syndrome under the single-message graph code `S(A, b)` if
and only if the sum of their graph-coordinate vectors lies in `{0, b}`. -/
theorem checkPairSyndrome_encodeSingleMessage_eq_iff_graphCoordVec (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (b : Fin n → ZMod 2) {piv : Fin n} (hpiv : b piv = 1)
    (e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    checkPairSyndrome (encodeSingleMessageHX b piv) (encodeSingleMessageHZ G b piv) e₁.1 e₁.2 =
      checkPairSyndrome (encodeSingleMessageHX b piv) (encodeSingleMessageHZ G b piv) e₂.1 e₂.2 ↔
      graphCoordVec G e₁ + graphCoordVec G e₂ = 0 ∨
        graphCoordVec G e₁ + graphCoordVec G e₂ = b := by
  let q := graphCoordVec G e₁ + graphCoordVec G e₂
  have hiff : checkPairSyndrome (encodeSingleMessageHX b piv)
        (encodeSingleMessageHZ G b piv) e₁.1 e₁.2 =
      checkPairSyndrome (encodeSingleMessageHX b piv)
        (encodeSingleMessageHZ G b piv) e₂.1 e₂.2 ↔
      ∀ i : Fin (n - 1), pivotBasisVec b piv i ⬝ᵥ q = 0 := by
    constructor
    · intro h i
      have hi := congrFun h i
      have h0 : checkPairSyndrome (encodeSingleMessageHX b piv)
          (encodeSingleMessageHZ G b piv) (e₁.1 + e₂.1) (e₁.2 + e₂.2) i = 0 := by
        rw [checkPairSyndrome_add, Pi.add_apply, hi]
        exact zmod2_add_self _
      rw [checkPairSyndrome_apply_eq_symplecticPairing,
        encodeSingleMessageHX_row_eq_pivotBasisVec,
        encodeSingleMessageHZ_row_eq_mulVec_pivotBasisVec] at h0
      have hsp := symplecticPairing_graphGen_eq_dotProduct_graphCoordVec G
        (pivotBasisVec b piv i) (e₁ + e₂)
      simpa [q, graphCoordVec_add] using hsp.symm.trans h0
    · intro h
      ext i
      apply zmod2_eq_of_add_eq_zero
      have hadd : checkPairSyndrome (encodeSingleMessageHX b piv)
          (encodeSingleMessageHZ G b piv) e₁.1 e₁.2 i +
          checkPairSyndrome (encodeSingleMessageHX b piv)
          (encodeSingleMessageHZ G b piv) e₂.1 e₂.2 i =
          checkPairSyndrome (encodeSingleMessageHX b piv)
          (encodeSingleMessageHZ G b piv) (e₁.1 + e₂.1) (e₁.2 + e₂.2) i := by
        rw [checkPairSyndrome_add, Pi.add_apply]
      rw [hadd, checkPairSyndrome_apply_eq_symplecticPairing,
        encodeSingleMessageHX_row_eq_pivotBasisVec,
        encodeSingleMessageHZ_row_eq_mulVec_pivotBasisVec]
      have hsp := symplecticPairing_graphGen_eq_dotProduct_graphCoordVec G
        (pivotBasisVec b piv i) (e₁ + e₂)
      rw [graphCoordVec_add] at hsp
      exact hsp.trans (h i)
  rw [hiff]
  constructor
  · intro h
    have hq_eq : q = q piv • b := by
      ext j
      by_cases hj : j = piv
      · subst j; simp [hpiv]
      · obtain ⟨i, hi⟩ := exists_skipPivot_of_ne piv j hj
        have hdot := h i
        rw [pivotBasisVec_def, add_dotProduct, smul_dotProduct, hi] at hdot
        simp only [smul_eq_mul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul] at hdot
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hdot
        have heq := zmod2_eq_of_add_eq_zero hdot
        simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using heq
    rcases zmod2_eq_zero_or_one (q piv) with h0 | h1
    · left; change q = 0; rw [hq_eq, h0, zero_smul]
    · right; change q = b; rw [hq_eq, h1, one_smul]
  · rintro (hq0 | hqb) i
    · simp [q, hq0]
    · rw [show q = b from hqb, dotProduct_comm]
      exact dotProduct_pivotBasisVec b hpiv i

/-- Non-identity Pauli label assigned to a vertex `v` in the support of `(u, A u)`. -/
@[nolint defsWithUnderscore]
def graphSitePauliLabel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (v : Fin n) : PauliLabel :=
  if u v = 1 then
    if (G.adjMatrix (ZMod 2) *ᵥ u) v = 1 then .Y else .X
  else .Z

theorem pauliLabelPair_graphSitePauliLabel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) {v : Fin n} (hv : v ∈ graphStabilizerSupport G u) :
    pauliLabelPair v (graphSitePauliLabel G u v) = graphLocalPauli G u v := by
  rw [mem_graphStabilizerSupport_iff] at hv
  rcases zmod2_eq_zero_or_one (u v) with hu0 | hu1 <;>
    rcases zmod2_eq_zero_or_one ((G.adjMatrix (ZMod 2) *ᵥ u) v) with ha0 | ha1
  · simp [hu0, ha0] at hv
  · apply Prod.ext <;> simp [graphSitePauliLabel, graphLocalPauli, hu0, ha1]
  · apply Prod.ext <;> simp [graphSitePauliLabel, graphLocalPauli, hu1, ha0]
  · apply Prod.ext <;> simp [graphSitePauliLabel, graphLocalPauli, hu1, ha1]

/-- Ordered Pauli sequence induced by an interaction order `pi` on the support of `(u, A u)`. -/
@[nolint defsWithUnderscore]
def graphPauliSeq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (pi : List (Fin n)) : PauliSeq (Fin n) :=
  pi.map fun v ↦ (v, graphSitePauliLabel G u v)

theorem graphPauliSeq_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (pi : List (Fin n)) :
    graphPauliSeq G u pi = pi.map fun v ↦ (v, graphSitePauliLabel G u v) := by rfl

theorem seqPair_graphPauliSeq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (pi : List (Fin n))
    (hpi : ∀ v ∈ pi, v ∈ graphStabilizerSupport G u) :
    seqPair (graphPauliSeq G u pi) = (pi.map (graphLocalPauli G u)).sum := by
  induction pi with
  | nil => simp [graphPauliSeq]
  | cons v vs ih =>
    have hv : v ∈ graphStabilizerSupport G u := hpi v (List.mem_cons_self ..)
    have hvs : ∀ w ∈ vs, w ∈ graphStabilizerSupport G u :=
      fun w hw ↦ hpi w (List.mem_cons_of_mem _ hw)
    simp only [graphPauliSeq, List.map_cons, seqPair_cons, List.sum_cons,
      pauliLabelPair_graphSitePauliLabel G u hv]
    congr 1
    exact ih hvs

/-- Graph-code prefix hook error `E_{t, R}^{(u, π)} = (∑_{j < t} μ_{v_j}(u)) + R_{v_t}` for
1-indexed fault location `t` and data Pauli `R`. -/
@[nolint defsWithUnderscore]
def graphHookError (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (pi : List (Fin n)) (t : ℕ) (R : PauliLabel) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  ((pi.take (t - 1)).map (graphLocalPauli G u)).sum +
    match pi[t - 1]? with
    | none => 0
    | some v => pauliLabelPair v R

theorem graphHookError_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (pi : List (Fin n)) (t : ℕ) (R : PauliLabel) :
    graphHookError G u pi t R =
      ((pi.take (t - 1)).map (graphLocalPauli G u)).sum +
        match pi[t - 1]? with
        | none => 0
        | some v => pauliLabelPair v R := by rfl

theorem graphHookError_eq_correlatedHookErrorPrefix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → ZMod 2) (pi : List (Fin n))
    (hpi : ∀ v ∈ pi, v ∈ graphStabilizerSupport G u) (t : ℕ) (R : PauliLabel) :
    graphHookError G u pi t R = correlatedHookErrorPrefix (graphPauliSeq G u pi) t R := by
  rw [graphHookError_def, correlatedHookErrorPrefix_def, graphPauliSeq_def, ← List.map_take,
    ← graphPauliSeq_def]
  have htake : ∀ v ∈ pi.take (t - 1), v ∈ graphStabilizerSupport G u :=
    fun v hv ↦ hpi v (List.mem_of_mem_take hv)
  rw [seqPair_graphPauliSeq G u (pi.take (t - 1)) htake]
  congr 1
  rw [List.getElem?_map]
  cases pi[t - 1]? <;> rfl

end GraphErrorCoordinates

/-! ## Section 5: Combinatorial Counts for Seven- and Eight-Qubit Datasets -/

section DatasetCombinatorics

/-- The number of binary message-neighborhood vectors of weight at least `3` equals
`∑_{w=3}^n C(n, w)`. -/
theorem card_msgVec_weight_ge_three (n : ℕ) :
    (Finset.univ.filter fun b : Fin n → ZMod 2 ↦ 3 ≤ msgDegree b).card =
      ∑ w ∈ Finset.Icc 3 n, Nat.choose n w := by
  let supp : (Fin n → ZMod 2) → Finset (Fin n) := fun b ↦ Finset.univ.filter fun i ↦ b i ≠ 0
  have hbij :
      (Finset.univ.filter fun b : Fin n → ZMod 2 ↦ 3 ≤ msgDegree b).card =
        (Finset.univ.filter fun S : Finset (Fin n) ↦ 3 ≤ S.card).card := by
    refine Finset.card_bij (fun b _ ↦ supp b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, msgDegree_def] at hb ⊢
      exact hb
    · intro b₁ _ b₂ _ heq
      ext i
      have hi : (i ∈ supp b₁) ↔ (i ∈ supp b₂) := by rw [heq]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases zmod2_eq_zero_or_one (b₁ i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (b₂ i) with h2 | h2 <;> simp_all
    · intro S hS
      refine ⟨fun i ↦ if i ∈ S then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, msgDegree_def] at hS ⊢
        have hfilt : (Finset.univ.filter fun i : Fin n ↦
            (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
          ext i; simp
        rwa [hfilt]
      · ext i; simp [supp]
  rw [hbij]
  have hpart : (Finset.univ.filter fun S : Finset (Fin n) ↦ 3 ≤ S.card) =
      (Finset.Icc 3 n).biUnion fun w ↦ Finset.powersetCard w (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h3
      exact ⟨S.card, ⟨h3, S.card_le_univ.trans (by simp)⟩, rfl⟩
    · rintro ⟨w, ⟨hw3, _⟩, hcard⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Finset.card_powersetCard]
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

theorem card_msgVec_weight_ge_three_seven :
    (Finset.univ.filter fun b : Fin 7 → ZMod 2 ↦ 3 ≤ msgDegree b).card = 99 := by
  rw [card_msgVec_weight_ge_three]
  decide

theorem seven_qubit_candidate_count (S : Finset (SimpleGraph (Fin 7))) (hS : S.card = 853) :
    (S ×ˢ (Finset.univ.filter fun b : Fin 7 → ZMod 2 ↦ 3 ≤ msgDegree b)).card = 84447 := by
  rw [Finset.card_product, hS, card_msgVec_weight_ge_three_seven]

theorem card_msgVec_weight_ge_three_eight :
    (Finset.univ.filter fun b : Fin 8 → ZMod 2 ↦ 3 ≤ msgDegree b).card = 219 := by
  rw [card_msgVec_weight_ge_three]
  decide

theorem eight_qubit_candidate_count (S : Finset (SimpleGraph (Fin 8))) (hS : S.card = 11117) :
    (S ×ˢ (Finset.univ.filter fun b : Fin 8 → ZMod 2 ↦ 3 ≤ msgDegree b)).card = 2434623 := by
  rw [Finset.card_product, hS, card_msgVec_weight_ge_three_eight]

end DatasetCombinatorics

end Papers.arxiv_2501_12072
