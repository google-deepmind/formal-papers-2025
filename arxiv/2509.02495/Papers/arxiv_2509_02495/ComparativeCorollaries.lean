module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Mierzewski, "Probabilistically
   stable revision and comparative probability: a representation theorem and applications",
   arXiv:2509.02495 (v1), https://arxiv.org/abs/2509.02495. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02495.ComparativeProb

/-!
# Comparative Probability Corollaries: Almost, Partial, Strong, and Scott Representations

This module formalizes Section 4.2 and Scott's representation theorem from Section 3.6 of
Krzysztof Mierzewski, *Probabilistically stable revision and comparative probability: a
representation theorem and applications* (`arXiv:2509.02495v1`), deriving classical and new
comparative probability representation theorems as corollaries of the joint weak representation
theorem.

## Main declarations

- `Papers.arxiv_2509_02495.SatisfiesAR`, `Papers.arxiv_2509_02495.SatisfiesUnivDomCancel`,
  `Papers.arxiv_2509_02495.SatisfiesUnbalancedUnivCancel`,
  `Papers.arxiv_2509_02495.satisfiesAR_tfae`,
  `Papers.arxiv_2509_02495.almostRepresentable_iff_satisfiesAR`: equivalence between the
  Kraft-Pratt-Seidenberg axiom `(AR)`, universal dominance cancellation, existence of a nonempty
  strict companion satisfying `(GS)`, and almost representability.
- `Papers.arxiv_2509_02495.SatisfiesFishburn`,
  `Papers.arxiv_2509_02495.partiallyRepresentable_iff_satisfiesFishburn`: Fishburn's axiom `(F)`
  and characterization of partial representability.
- `Papers.arxiv_2509_02495.strictPart`, `Papers.arxiv_2509_02495.StronglyAgrees`,
  `Papers.arxiv_2509_02495.StronglyRepresentable`,
  `Papers.arxiv_2509_02495.SatisfiesDomScott`,
  `Papers.arxiv_2509_02495.stronglyRepresentable_iff`,
  `Papers.arxiv_2509_02495.stronglyRepresentable_iff_satisfiesGS`,
  `Papers.arxiv_2509_02495.stronglyRepresentable_iff_satisfiesDomScott`: strong agreement,
  strong representability without auxiliary non-triviality or non-negativity assumptions, and the
  dominance-strengthened Scott cancellation equivalence.
- `Papers.arxiv_2509_02495.StronglyRepresentsTotal`,
  `Papers.arxiv_2509_02495.stronglyRepresentsTotal_iff_total_and_stronglyAgrees`,
  `Papers.arxiv_2509_02495.ScottQ1`, `Papers.arxiv_2509_02495.ScottQ2`,
  `Papers.arxiv_2509_02495.ScottQ3`, `Papers.arxiv_2509_02495.ScottQ4`,
  `Papers.arxiv_2509_02495.scott_representation_theorem`: probabilistic representation of total
  comparative probability orders and Scott's representation theorem.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 3.6 (`main.tex:693-708`), Theorem 3.2: `StronglyRepresentsTotal`,
  `stronglyRepresentsTotal_iff_total_and_stronglyAgrees`, `ScottQ1`, `ScottQ2`, `ScottQ3`,
  `ScottQ4`, `scott_representation_theorem`.
- Section 4.1 (`main.tex:769-775`), Eq. (EQ): `strictPart`, `StronglyAgrees`,
  `StronglyRepresentable`.
- Section 4.2 (`main.tex:954-981`): `SatisfiesAR`, `SatisfiesUnivDomCancel`,
  `SatisfiesUnbalancedUnivCancel`, `satisfiesAR_iff_satisfiesUnivDomCancel`,
  `satisfiesUnivDomCancel_iff_satisfiesUnbalancedUnivCancel`,
  `satisfiesUnivDomCancel_iff_exists_satisfiesGS`, `satisfiesAR_tfae`,
  `almostRepresentable_iff_satisfiesAR`.
- Section 4.2 (`main.tex:985-996`), Theorem 4.3: `SatisfiesFishburn`,
  `SatisfiesGS.satisfiesFishburn`, `partiallyRepresentable_iff_satisfiesFishburn`.
- Section 4.2 (`main.tex:998-1024`): `SatisfiesDomScott`,
  `satisfiesSPlusDom_strictPart_iff_satisfiesDomScott`,
  `satisfiesSPlus_strictPart_iff_satisfiesJointScott`, `stronglyRepresentable_iff`,
  `stronglyRepresentable_iff_satisfiesGS`, `stronglyRepresentable_iff_satisfiesDomScott`,
  `stronglyRepresentable_of_not_symm_iff_satisfiesDomScott`,
  `stronglyRepresentable_iff_satisfiesJointScott`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory
open scoped BigOperators Matrix

variable {Ω : Type*}

/-! ### Almost Representability and Kraft-Pratt-Seidenberg Equivalence -/

private lemma occCount_zero (A : Fin 0 → Set Ω) (ω : Ω) : occCount A ω = 0 := by
  classical simp [occCount_def]

private lemma occCount_cons_univ {m : ℕ} (A : Fin m → Set Ω) (ω : Ω) :
    occCount (Fin.cons Set.univ A) ω = 1 + occCount A ω := by
  classical
  rw [occCount_def, Fin.sum_univ_succ, occCount_def]
  simp

private lemma occCount_cons_empty {m : ℕ} (A : Fin m → Set Ω) (ω : Ω) :
    occCount (Fin.cons ∅ A) ω = occCount A ω := by
  classical
  rw [occCount_def, Fin.sum_univ_succ, occCount_def]
  simp

private lemma occCount_comp_equiv {n : ℕ} (A : Fin n → Set Ω) (e : Fin n ≃ Fin n) (ω : Ω) :
    occCount (A ∘ e) ω = occCount A ω := by
  classical
  rw [occCount_def, occCount_def]
  exact Equiv.sum_comp e fun i ↦ if ω ∈ A i then 1 else 0

private lemma seqDomLe_comp_equiv {n : ℕ} {A B : Fin n → Set Ω} (h : SeqDomLe A B)
    (e : Fin n ≃ Fin n) : SeqDomLe (A ∘ e) (B ∘ e) :=
  seqDomLe_iff.mpr fun ω ↦ by
    simpa only [occCount_comp_equiv] using seqDomLe_iff.mp h ω

private lemma isBalancedSeq_comp_equiv {n : ℕ} {A B : Fin n → Set Ω} (h : IsBalancedSeq A B)
    (e : Fin n ≃ Fin n) : IsBalancedSeq (A ∘ e) (B ∘ e) :=
  isBalancedSeq_iff.mpr fun ω ↦ by
    simpa only [occCount_comp_equiv] using isBalancedSeq_iff.mp h ω

/-- The Kraft-Pratt-Seidenberg almost-representability axiom `(AR)`: if every state occurs
strictly more times in $B$ than in $A$ (`SeqDomStrict A B`) and $B_i \leqslant A_i$ for all
$i < m$, then $\neg (B_m \leqslant A_m)$. -/
def SatisfiesAR (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    SeqDomStrict A B →
    (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i)) →
    ¬ leRel (B (Fin.last m)) (A (Fin.last m))

lemma satisfiesAR_iff {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesAR leRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
        SeqDomStrict A B →
        (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i)) →
        ¬ leRel (B (Fin.last m)) (A (Fin.last m)) :=
  Iff.rfl

/-- Universal-event dominance cancellation: for any sequences $A, B : \mathrm{Fin}\,(m + 1) \to
\mathrm{Set}\,\Omega$ satisfying $(\Omega, A_0, \dots, A_m) \le_0 (\emptyset, B_0, \dots, B_m)$
and $B_i \leqslant A_i$ for all $i < m$, we have $\neg (B_m \leqslant A_m)$. -/
def SatisfiesUnivDomCancel (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    SeqDomLe (Fin.cons Set.univ A) (Fin.cons ∅ B) →
    (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i)) →
    ¬ leRel (B (Fin.last m)) (A (Fin.last m))

lemma satisfiesUnivDomCancel_iff {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesUnivDomCancel leRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
        SeqDomLe (Fin.cons Set.univ A) (Fin.cons ∅ B) →
        (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i)) →
        ¬ leRel (B (Fin.last m)) (A (Fin.last m)) :=
  Iff.rfl

/-- Unbalanced universal cancellation: no finite sequence of event pairs $(A_i, B_i)_{i < m}$
satisfies $1 + \eta_A(\omega) \le \eta_B(\omega)$ for all $\omega \in \Omega$ together with
$B_i \leqslant A_i$ for all $i < m$. -/
def SatisfiesUnbalancedUnivCancel (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin m → Set Ω),
    (∀ ω : Ω, 1 + occCount A ω ≤ occCount B ω) →
    ¬ ∀ i : Fin m, leRel (B i) (A i)

lemma satisfiesUnbalancedUnivCancel_iff {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesUnbalancedUnivCancel leRel ↔
      ∀ (m : ℕ) (A B : Fin m → Set Ω),
        (∀ ω : Ω, 1 + occCount A ω ≤ occCount B ω) →
        ¬ ∀ i : Fin m, leRel (B i) (A i) :=
  Iff.rfl

/-- `SatisfiesAR` is unconditionally equivalent to `SatisfiesUnivDomCancel`. -/
theorem satisfiesAR_iff_satisfiesUnivDomCancel {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesAR leRel ↔ SatisfiesUnivDomCancel leRel := by
  rw [satisfiesAR_iff, satisfiesUnivDomCancel_iff]
  refine forall₃_congr fun m A B ↦ ?_
  have hdom : SeqDomStrict A B ↔ SeqDomLe (Fin.cons Set.univ A) (Fin.cons ∅ B) := by
    simp only [seqDomStrict_iff, seqDomLe_iff, occCount_cons_univ, occCount_cons_empty]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hdom]

/-- On a nonempty state space, `SatisfiesUnivDomCancel` is equivalent to
`SatisfiesUnbalancedUnivCancel`. -/
theorem satisfiesUnivDomCancel_iff_satisfiesUnbalancedUnivCancel [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesUnivDomCancel leRel ↔ SatisfiesUnbalancedUnivCancel leRel := by
  rw [satisfiesUnivDomCancel_iff, satisfiesUnbalancedUnivCancel_iff]
  constructor
  · intro hUniv m A B hdom hall
    rcases m with _ | m
    · obtain ⟨ω₀⟩ := ‹Nonempty Ω›
      have h0 := hdom ω₀
      simp only [occCount_zero, add_zero] at h0
      omega
    · refine hUniv m A B (seqDomLe_iff.mpr fun ω ↦ ?_) (fun i _ ↦ hall i) (hall (Fin.last m))
      simpa only [occCount_cons_univ, occCount_cons_empty] using hdom ω
  · intro hCancel m A B hdom hinit hlast
    refine hCancel (m + 1) A B (fun ω ↦ ?_) (fun i ↦ ?_)
    · simpa only [occCount_cons_univ, occCount_cons_empty] using seqDomLe_iff.mp hdom ω
    · rcases eq_or_ne i (Fin.last m) with rfl | hne
      · exact hlast
      · exact hinit i (Fin.lt_last_iff_ne_last.mpr hne)

/-- On a nonempty state space, `SatisfiesAR` is equivalent to `SatisfiesUnbalancedUnivCancel`. -/
theorem satisfiesAR_iff_satisfiesUnbalancedUnivCancel [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesAR leRel ↔ SatisfiesUnbalancedUnivCancel leRel :=
  satisfiesAR_iff_satisfiesUnivDomCancel.trans
    satisfiesUnivDomCancel_iff_satisfiesUnbalancedUnivCancel

private lemma satisfiesAR_of_exists_satisfiesGS {leRel : Set Ω → Set Ω → Prop}
    (hex : ∃ ltRel : Set Ω → Set Ω → Prop, (∃ A B, ltRel A B) ∧ SatisfiesGS ltRel leRel) :
    SatisfiesAR leRel := by
  rcases hex with ⟨ltRel, ⟨D, C, hDC⟩, hGS⟩
  rw [satisfiesAR_iff]
  intro m A B hstrict hinit hlast
  let A' : Fin (m + 2) → Set Ω := Fin.lastCases C A
  let B' : Fin (m + 2) → Set Ω := Fin.lastCases D B
  have hdom' : SeqDomLe A' B' := seqDomLe_iff.mpr fun ω ↦ by
    classical
    rw [occCount_lastCases, occCount_lastCases]
    have hω := seqDomStrict_iff.mp hstrict ω
    split_ifs <;> omega
  have hrel' : ∀ i : Fin (m + 2), i < Fin.last (m + 1) →
      leRel (B' i) (A' i) ∨ ltRel (B' i) (A' i) := by
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
    simp only [A', B', Fin.lastCases_castSucc]
    rcases eq_or_ne j (Fin.last m) with rfl | hne
    · exact Or.inl hlast
    · exact Or.inl (hinit j (Fin.lt_last_iff_ne_last.mpr hne))
  have hlast' : ltRel (B' (Fin.last (m + 1))) (A' (Fin.last (m + 1))) := by
    simpa [A', B'] using hDC
  exact satisfiesGS_iff.mp hGS (m + 1) A' B' hdom' hrel' hlast'

/-- On a nonempty state space, `SatisfiesUnivDomCancel leRel` holds if and only if there exists a
nonempty strict relation `ltRel` such that `(ltRel, leRel)` satisfies `SatisfiesGS`. -/
theorem satisfiesUnivDomCancel_iff_exists_satisfiesGS [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesUnivDomCancel leRel ↔
      ∃ ltRel : Set Ω → Set Ω → Prop, (∃ A B, ltRel A B) ∧ SatisfiesGS ltRel leRel := by
  refine ⟨fun hUniv ↦ ?_, fun hex ↦
    satisfiesAR_iff_satisfiesUnivDomCancel.mp (satisfiesAR_of_exists_satisfiesGS hex)⟩
  have hCancel := satisfiesUnivDomCancel_iff_satisfiesUnbalancedUnivCancel.mp hUniv
  let ltRel : Set Ω → Set Ω → Prop := fun D C ↦ D = ∅ ∧ C = Set.univ
  refine ⟨ltRel, ⟨∅, Set.univ, rfl, rfl⟩, satisfiesGS_iff.mpr fun m A B hdom hrel hlast ↦ ?_⟩
  classical
  let Q : Fin m → Prop := fun j ↦ ¬ ltRel (B j.castSucc) (A j.castSucc)
  let S : Finset (Fin m) := Finset.univ.filter Q
  let L : List (Fin m) := S.toList
  let A' : Fin L.length → Set Ω := fun k ↦ A (L.get k).castSucc
  let B' : Fin L.length → Set Ω := fun k ↦ B (L.get k).castSucc
  have hocc_sub (C : Fin (m + 1) → Set Ω) (ω : Ω) :
      occCount (fun k : Fin L.length ↦ C (L.get k).castSucc) ω =
        ∑ j ∈ S, if ω ∈ C j.castSucc then 1 else 0 := by
    rw [occCount_def, ← List.sum_ofFn,
      ← Finset.sum_map_toList S (fun j : Fin m ↦ if ω ∈ C j.castSucc then 1 else 0)]
    exact congrArg List.sum (List.ext_getElem (by simp [L]) (by simp [L]))
  have hdom' (ω : Ω) : 1 + occCount A' ω ≤ occCount B' ω := by
    have hA : 1 + occCount A' ω ≤ occCount A ω := by
      rw [occCount_def A ω, Fin.sum_univ_castSucc, hlast.2]
      simp only [Set.mem_univ, ↓reduceIte]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Q, ← hocc_sub A ω]
      dsimp only [A']
      omega
    have hB : occCount B ω = occCount B' ω := by
      rw [occCount_def B ω, Fin.sum_univ_castSucc, hlast.1]
      simp only [Set.mem_empty_iff_false, ↓reduceIte, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Q, ← hocc_sub B ω]
      have hzero : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ Q j),
          if ω ∈ B j.castSucc then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt_j : ltRel (B j.castSucc) (A j.castSucc) :=
          not_not.mp (Finset.mem_filter.mp hj).2
        simp [hlt_j.1]
      dsimp only [B']
      omega
    exact hA.trans ((seqDomLe_iff.mp hdom ω).trans hB.le)
  have hall' : ∀ k : Fin L.length, leRel (B' k) (A' k) := fun k ↦ by
    have hjS : L.get k ∈ S := Finset.mem_toList.mp (List.get_mem L k)
    have hQj : ¬ ltRel (B (L.get k).castSucc) (A (L.get k).castSucc) :=
      (Finset.mem_filter.mp hjS).2
    rcases hrel (L.get k).castSucc (Fin.castSucc_lt_last (L.get k)) with hle | hlt
    · exact hle
    · exact False.elim (hQj hlt)
  exact satisfiesUnbalancedUnivCancel_iff.mp hCancel L.length A' B' hdom' hall'

/-- On a nonempty state space, `SatisfiesUnbalancedUnivCancel leRel` holds if and only if there
exists a nonempty strict relation `ltRel` such that `(ltRel, leRel)` satisfies `SatisfiesGS`. -/
theorem satisfiesUnbalancedUnivCancel_iff_exists_satisfiesGS [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesUnbalancedUnivCancel leRel ↔
      ∃ ltRel : Set Ω → Set Ω → Prop, (∃ A B, ltRel A B) ∧ SatisfiesGS ltRel leRel :=
  satisfiesUnivDomCancel_iff_satisfiesUnbalancedUnivCancel.symm.trans
    satisfiesUnivDomCancel_iff_exists_satisfiesGS

/-- Equivalence of `(AR)`, universal dominance cancellation, and existence of a nonempty strict
relation jointly satisfying `(GS)` on a nonempty state space. -/
theorem satisfiesAR_tfae [Nonempty Ω] (leRel : Set Ω → Set Ω → Prop) :
    List.TFAE
      [ SatisfiesAR leRel,
        SatisfiesUnivDomCancel leRel,
        ∃ ltRel : Set Ω → Set Ω → Prop, (∃ A B, ltRel A B) ∧ SatisfiesGS ltRel leRel ] := by
  tfae_have 1 → 2 := satisfiesAR_iff_satisfiesUnivDomCancel.mp
  tfae_have 2 → 3 := satisfiesUnivDomCancel_iff_exists_satisfiesGS.mp
  tfae_have 3 → 1 := satisfiesAR_of_exists_satisfiesGS
  tfae_finish

/-- **Kraft-Pratt-Seidenberg almost-representation theorem.** On a finite nonempty state space
$\Omega$, a binary relation $\leqslant$ on $\mathcal{P}(\Omega)$ is almost representable by a
probability distribution if and only if it satisfies `SatisfiesAR`. -/
theorem almostRepresentable_iff_satisfiesAR [Fintype Ω] [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    AlmostRepresentable leRel ↔ SatisfiesAR leRel := by
  constructor
  · rintro ⟨μ, hμ, hle⟩
    rw [satisfiesAR_iff]
    intro m A B hstrict hinit hlast
    have hlt := sum_eventProb_lt_of_seqDomStrict hμ hstrict
    have hge : (∑ i : Fin (m + 1), eventProb μ (B i)) ≤
        ∑ i : Fin (m + 1), eventProb μ (A i) := by
      refine Finset.sum_le_sum fun i _ ↦ almostRepresents_iff.mp hle _ _ ?_
      rcases eq_or_ne i (Fin.last m) with rfl | hne
      · exact hlast
      · exact hinit i (Fin.lt_last_iff_ne_last.mpr hne)
    linarith
  · intro hAR
    obtain ⟨ltRel, hne, hGS⟩ :=
      satisfiesUnivDomCancel_iff_exists_satisfiesGS.mp
        (satisfiesAR_iff_satisfiesUnivDomCancel.mp hAR)
    obtain ⟨μ, hμ, hrep⟩ := (jointlyWeaklyRepresentable_iff_satisfiesGS hne).mpr hGS
    exact almostRepresentable_iff.mpr ⟨μ, hμ, (jointlyWeaklyRepresents_iff.mp hrep).2⟩

/-! ### Fishburn's Partial Representation Theorem -/

/-- Fishburn's partial-representability axiom `(F)`: if $A \le_0 B$ and $B_i < A_i$ for all
$i < m$, then $\neg (B_m < A_m)$. -/
def SatisfiesFishburn (ltRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    SeqDomLe A B →
    (∀ i : Fin (m + 1), i < Fin.last m → ltRel (B i) (A i)) →
    ¬ ltRel (B (Fin.last m)) (A (Fin.last m))

lemma satisfiesFishburn_iff {ltRel : Set Ω → Set Ω → Prop} :
    SatisfiesFishburn ltRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
        SeqDomLe A B →
        (∀ i : Fin (m + 1), i < Fin.last m → ltRel (B i) (A i)) →
        ¬ ltRel (B (Fin.last m)) (A (Fin.last m)) :=
  Iff.rfl

/-- General cancellation `(GS)` for $(<, \leqslant)$ immediately entails Fishburn's axiom `(F)`
for $<$. -/
lemma SatisfiesGS.satisfiesFishburn {ltRel leRel : Set Ω → Set Ω → Prop}
    (hGS : SatisfiesGS ltRel leRel) : SatisfiesFishburn ltRel :=
  satisfiesFishburn_iff.mpr fun m A B hdom hrel ↦
    satisfiesGS_iff.mp hGS m A B hdom (fun i hi ↦ Or.inr (hrel i hi))

lemma satisfiesGS_false_right_iff {ltRel : Set Ω → Set Ω → Prop} :
    SatisfiesGS ltRel (fun _ _ ↦ False) ↔ SatisfiesFishburn ltRel := by
  refine ⟨SatisfiesGS.satisfiesFishburn, fun hF ↦ satisfiesGS_iff.mpr fun m A B hdom hrel ↦ ?_⟩
  exact satisfiesFishburn_iff.mp hF m A B hdom fun i hi ↦ (hrel i hi).resolve_left False.elim

/-- **Fishburn's partial representation theorem.** On a finite nonempty state space $\Omega$, a
binary relation $<$ on $\mathcal{P}(\Omega)$ is partially representable by a probability
distribution if and only if it satisfies `SatisfiesFishburn`. -/
theorem partiallyRepresentable_iff_satisfiesFishburn [Fintype Ω] [Nonempty Ω]
    {ltRel : Set Ω → Set Ω → Prop} :
    PartiallyRepresentable ltRel ↔ SatisfiesFishburn ltRel := by
  constructor
  · rintro ⟨μ, hμ, hlt⟩
    rw [satisfiesFishburn_iff]
    intro m A B hdom hinit hlast
    have hsum_le := sum_eventProb_le_of_seqDomLe hμ.nonneg hdom
    have hinit_le : (∑ i : Fin m, eventProb μ (B i.castSucc)) ≤
        ∑ i : Fin m, eventProb μ (A i.castSucc) :=
      Finset.sum_le_sum fun i _ ↦
        (partiallyRepresents_iff.mp hlt _ _ (hinit i.castSucc (Fin.castSucc_lt_last i))).le
    have hlast_lt := partiallyRepresents_iff.mp hlt _ _ hlast
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_le
    linarith
  · intro hF
    by_cases hne : ∃ A B : Set Ω, ltRel A B
    · have hGS : SatisfiesGS ltRel (fun _ _ ↦ False) := satisfiesGS_false_right_iff.mpr hF
      obtain ⟨μ, hμ, hrep⟩ := (jointlyWeaklyRepresentable_iff_satisfiesGS hne).mpr hGS
      exact partiallyRepresentable_iff.mpr ⟨μ, hμ, (jointlyWeaklyRepresents_iff.mp hrep).1⟩
    · push Not at hne
      classical
      obtain ⟨ω₀⟩ := ‹Nonempty Ω›
      exact partiallyRepresentable_iff.mpr
        ⟨fun ω ↦ if ω = ω₀ then 1 else 0, isProbDist_ite_eq ω₀,
          partiallyRepresents_iff.mpr fun A B hAB ↦ False.elim (hne A B hAB)⟩

/-! ### Strong Agreement and Strong Representability -/

/-- The asymmetric strict part $A < B \iff (A \leqslant B \wedge \neg (B \leqslant A))$ induced
by a binary relation $\leqslant$ on events. -/
def strictPart (leRel : Set Ω → Set Ω → Prop) (A B : Set Ω) : Prop :=
  leRel A B ∧ ¬ leRel B A

lemma strictPart_iff {leRel : Set Ω → Set Ω → Prop} {A B : Set Ω} :
    strictPart leRel A B ↔ leRel A B ∧ ¬ leRel B A :=
  Iff.rfl

lemma exists_strictPart_iff_not_symm {leRel : Set Ω → Set Ω → Prop} :
    (∃ A B : Set Ω, strictPart leRel A B) ↔ ¬ Std.Symm leRel := by
  constructor
  · rintro ⟨A, B, hAB, hnBA⟩ hsym
    exact hnBA (hsym.symm A B hAB)
  · intro hnsym
    by_contra! hall
    exact hnsym ⟨fun A B hAB ↦ by_contra fun hnBA ↦ hall A B ⟨hAB, hnBA⟩⟩

/-- A weight function $\mu$ strongly agrees with $\leqslant$ if $\mu$ jointly weakly represents
$(\mathrm{strictPart}(\leqslant), \leqslant)$. -/
def StronglyAgrees [Fintype Ω] (μ : Ω → ℝ) (leRel : Set Ω → Set Ω → Prop) : Prop :=
  JointlyWeaklyRepresents μ (strictPart leRel) leRel

lemma stronglyAgrees_iff [Fintype Ω] {μ : Ω → ℝ} {leRel : Set Ω → Set Ω → Prop} :
    StronglyAgrees μ leRel ↔
      PartiallyRepresents μ (strictPart leRel) ∧ AlmostRepresents μ leRel :=
  jointlyWeaklyRepresents_iff

/-- A binary relation $\leqslant$ on $\mathcal{P}(\Omega)$ is strongly representable if some
probability distribution $\mu$ on $\Omega$ strongly agrees with $\leqslant$. -/
def StronglyRepresentable [Fintype Ω] (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∃ μ : Ω → ℝ, IsProbDist μ ∧ StronglyAgrees μ leRel

lemma stronglyRepresentable_def [Fintype Ω] (leRel : Set Ω → Set Ω → Prop) :
    StronglyRepresentable leRel = (∃ μ : Ω → ℝ, IsProbDist μ ∧ StronglyAgrees μ leRel) := by
  rfl

lemma stronglyRepresentable_iff_jointlyWeaklyRepresentable [Fintype Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    StronglyRepresentable leRel ↔ JointlyWeaklyRepresentable (strictPart leRel) leRel := by
  rfl

/-- Dominance-strengthened Scott cancellation: if $A \le_0 B$ and $B_i \leqslant A_i$ for all
$i \le m$, then $A_i \leqslant B_i$ for all $i \le m$. -/
def SatisfiesDomScott (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    SeqDomLe A B →
    (∀ i : Fin (m + 1), leRel (B i) (A i)) →
    ∀ i : Fin (m + 1), leRel (A i) (B i)

lemma satisfiesDomScott_iff {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesDomScott leRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
        SeqDomLe A B →
        (∀ i : Fin (m + 1), leRel (B i) (A i)) →
        ∀ i : Fin (m + 1), leRel (A i) (B i) :=
  Iff.rfl

/-- For the induced strict relation `strictPart leRel`, dominance `(S+)` is equivalent to
dominance-strengthened Scott cancellation `SatisfiesDomScott`. -/
theorem satisfiesSPlusDom_strictPart_iff_satisfiesDomScott {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesSPlusDom (strictPart leRel) leRel ↔ SatisfiesDomScott leRel := by
  rw [satisfiesSPlusDom_iff, satisfiesDomScott_iff]
  constructor
  · intro hSPlus m A B hdom hall i
    classical
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i (Fin.last m)
    have hnot := hSPlus m (A ∘ e) (B ∘ e) (seqDomLe_comp_equiv hdom e) (fun k _ ↦ hall (e k))
    have hlast : (B ∘ e) (Fin.last m) = B i ∧ (A ∘ e) (Fin.last m) = A i := by
      simp [e]
    rw [hlast.1, hlast.2, strictPart_iff] at hnot
    exact by_contra fun hnAB ↦ hnot ⟨hall i, hnAB⟩
  · intro hDom m A B hdom hinit ⟨hlast_le, hlast_not⟩
    have hall : ∀ i : Fin (m + 1), leRel (B i) (A i) := fun i ↦ by
      rcases eq_or_ne i (Fin.last m) with rfl | hne
      · exact hlast_le
      · exact hinit i (Fin.lt_last_iff_ne_last.mpr hne)
    exact hlast_not (hDom m A B hdom hall (Fin.last m))

/-- For the induced strict relation `strictPart leRel`, balanced `(S+)` is equivalent to
`SatisfiesJointScott`. -/
theorem satisfiesSPlus_strictPart_iff_satisfiesJointScott {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesSPlus (strictPart leRel) leRel ↔ SatisfiesJointScott leRel := by
  rw [satisfiesSPlus_iff, satisfiesJointScott_iff]
  constructor
  · intro hSPlus m A B hbal hall i
    classical
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i (Fin.last m)
    have hnot := hSPlus m (A ∘ e) (B ∘ e) (isBalancedSeq_comp_equiv hbal e) (fun k _ ↦ hall (e k))
    have hlast : (B ∘ e) (Fin.last m) = B i ∧ (A ∘ e) (Fin.last m) = A i := by
      simp [e]
    rw [hlast.1, hlast.2, strictPart_iff] at hnot
    exact by_contra fun hnAB ↦ hnot ⟨hall i, hnAB⟩
  · intro hScott m A B hbal hinit ⟨hlast_le, hlast_not⟩
    have hall : ∀ i : Fin (m + 1), leRel (B i) (A i) := fun i ↦ by
      rcases eq_or_ne i (Fin.last m) with rfl | hne
      · exact hlast_le
      · exact hinit i (Fin.lt_last_iff_ne_last.mpr hne)
    exact hlast_not (hScott m A B hbal hall (Fin.last m))

/-- **Characterization of strong representability (`(S+)` form).** On a finite nonempty state
space $\Omega$, a binary relation $\leqslant$ on $\mathcal{P}(\Omega)$ is strongly representable
if and only if either $\leqslant$ is symmetric and satisfies `SatisfiesAR`, or $\leqslant$ is not
symmetric and $(\mathrm{strictPart}(\leqslant), \leqslant)$ satisfies `SatisfiesSPlusDom`. -/
theorem stronglyRepresentable_iff [Fintype Ω] [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    StronglyRepresentable leRel ↔
      (Std.Symm leRel ∧ SatisfiesAR leRel) ∨
        (¬ Std.Symm leRel ∧ SatisfiesSPlusDom (strictPart leRel) leRel) := by
  by_cases hsym : Std.Symm leRel
  · have hsame : StronglyRepresentable leRel ↔ AlmostRepresentable leRel := by
      rw [stronglyRepresentable_def, almostRepresentable_iff]
      refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
      rw [stronglyAgrees_iff]
      exact and_iff_right (partiallyRepresents_iff.mpr fun A B ⟨hAB, hnBA⟩ ↦
        False.elim (hnBA (hsym.symm A B hAB)))
    simp [hsym, hsame, almostRepresentable_iff_satisfiesAR]
  · have hne : ∃ A B : Set Ω, strictPart leRel A B :=
      exists_strictPart_iff_not_symm.mpr hsym
    have hsub : ∀ A B : Set Ω, strictPart leRel A B → leRel A B := fun _ _ h ↦ h.1
    simp [hsym, stronglyRepresentable_iff_jointlyWeaklyRepresentable,
      jointlyWeaklyRepresentable_iff_satisfiesSPlusDom hne hsub]

/-- **Characterization of strong representability (`(GS)` form).** On a finite nonempty state
space $\Omega$, $\leqslant$ is strongly representable if and only if either $\leqslant$ is
symmetric and satisfies `SatisfiesAR`, or $\leqslant$ is not symmetric and
$(\mathrm{strictPart}(\leqslant), \leqslant)$ satisfies `SatisfiesGS`. -/
theorem stronglyRepresentable_iff_satisfiesGS [Fintype Ω] [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    StronglyRepresentable leRel ↔
      (Std.Symm leRel ∧ SatisfiesAR leRel) ∨
        (¬ Std.Symm leRel ∧ SatisfiesGS (strictPart leRel) leRel) := by
  rw [stronglyRepresentable_iff,
    satisfiesGS_iff_satisfiesSPlusDom (fun _ _ h ↦ h.1)]

/-- **Characterization of strong representability (dominance-Scott form).** On a finite nonempty
state space $\Omega$, $\leqslant$ is strongly representable if and only if either $\leqslant$ is
symmetric and satisfies `SatisfiesAR`, or $\leqslant$ is not symmetric and satisfies
`SatisfiesDomScott`. -/
theorem stronglyRepresentable_iff_satisfiesDomScott [Fintype Ω] [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} :
    StronglyRepresentable leRel ↔
      (Std.Symm leRel ∧ SatisfiesAR leRel) ∨
        (¬ Std.Symm leRel ∧ SatisfiesDomScott leRel) := by
  rw [stronglyRepresentable_iff, satisfiesSPlusDom_strictPart_iff_satisfiesDomScott]

/-- For an asymmetric/non-symmetric binary relation $\leqslant$ on $\mathcal{P}(\Omega)$, strong
representability is equivalent to dominance-strengthened Scott cancellation `SatisfiesDomScott`. -/
theorem stronglyRepresentable_of_not_symm_iff_satisfiesDomScott [Fintype Ω] [Nonempty Ω]
    {leRel : Set Ω → Set Ω → Prop} (hnsym : ¬ Std.Symm leRel) :
    StronglyRepresentable leRel ↔ SatisfiesDomScott leRel := by
  simp [stronglyRepresentable_iff_satisfiesDomScott, hnsym]

/-- Under non-triviality ($\emptyset < \Omega$) and singleton non-negativity
($\emptyset \leqslant \{\omega\}$), strong representability of $\leqslant$ is equivalent to
Scott's balanced cancellation axiom `SatisfiesJointScott`. -/
theorem stronglyRepresentable_iff_satisfiesJointScott [Fintype Ω]
    {leRel : Set Ω → Set Ω → Prop} (hNontriv : strictPart leRel ∅ Set.univ)
    (hSing : ∀ ω : Ω, leRel ∅ {ω}) :
    StronglyRepresentable leRel ↔ SatisfiesJointScott leRel := by
  rw [stronglyRepresentable_iff_jointlyWeaklyRepresentable,
    jointlyWeaklyRepresentable_iff_satisfiesSPlus ⟨∅, Set.univ, hNontriv⟩ (fun _ _ h ↦ h.1) hSing,
    satisfiesSPlus_strictPart_iff_satisfiesJointScott]

/-! ### Total Comparative Probability Orders and Scott's Representation Theorem -/

/-- A weight function $\mu : \Omega \to \mathbb{R}$ represents a comparative probability relation
$\preceq$ in the classical bilateral sense if $A \preceq B \iff \mu(A) \le \mu(B)$ for all
$A, B \subseteq \Omega$. -/
def StronglyRepresentsTotal [Fintype Ω] (μ : Ω → ℝ) (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ A B : Set Ω, leRel A B ↔ eventProb μ A ≤ eventProb μ B

lemma stronglyRepresentsTotal_iff [Fintype Ω] {μ : Ω → ℝ} {leRel : Set Ω → Set Ω → Prop} :
    StronglyRepresentsTotal μ leRel ↔
      ∀ A B : Set Ω, leRel A B ↔ eventProb μ A ≤ eventProb μ B :=
  Iff.rfl

/-- Bilateral probabilistic representation `StronglyRepresentsTotal μ leRel` holds if and only if
`leRel` is total and `μ` strongly agrees with `leRel`. -/
theorem stronglyRepresentsTotal_iff_total_and_stronglyAgrees [Fintype Ω] {μ : Ω → ℝ}
    {leRel : Set Ω → Set Ω → Prop} :
    StronglyRepresentsTotal μ leRel ↔
      (∀ A B : Set Ω, leRel A B ∨ leRel B A) ∧ StronglyAgrees μ leRel := by
  rw [stronglyRepresentsTotal_iff, stronglyAgrees_iff, partiallyRepresents_iff,
    almostRepresents_iff]
  constructor
  · intro h
    refine ⟨fun A B ↦ ?_, ⟨fun A B ⟨hAB, hnBA⟩ ↦ ?_, fun A B ↦ (h A B).mp⟩⟩
    · rcases le_total (eventProb μ A) (eventProb μ B) with hle | hge
      · exact Or.inl ((h A B).mpr hle)
      · exact Or.inr ((h B A).mpr hge)
    · exact lt_of_le_not_ge ((h A B).mp hAB) ((h B A).not.mp hnBA)
  · rintro ⟨htot, hlt, hle⟩ A B
    refine ⟨hle A B, fun hμAB ↦ by_contra fun hnAB ↦ ?_⟩
    have hBA : leRel B A := (htot A B).resolve_left hnAB
    exact not_lt_of_ge hμAB (hlt B A ⟨hBA, hnAB⟩)

/-- Scott's non-triviality axiom `(Q1)`: $\Omega \not\preceq \emptyset$. -/
def ScottQ1 (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ¬ leRel Set.univ ∅

lemma scottQ1_iff {leRel : Set Ω → Set Ω → Prop} :
    ScottQ1 leRel ↔ ¬ leRel Set.univ ∅ :=
  Iff.rfl

/-- Scott's non-negativity axiom `(Q2)`: $\emptyset \preceq A$ for all $A \subseteq \Omega$. -/
def ScottQ2 (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ A : Set Ω, leRel ∅ A

lemma scottQ2_iff {leRel : Set Ω → Set Ω → Prop} :
    ScottQ2 leRel ↔ ∀ A : Set Ω, leRel ∅ A :=
  Iff.rfl

/-- Scott's qualitative additivity axiom `(Q3)`: if $(A \cup B) \cap C = \emptyset$, then
$A \preceq B \iff A \cup C \preceq B \cup C$. -/
def ScottQ3 (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ A B C : Set Ω, (A ∪ B) ∩ C = ∅ → (leRel A B ↔ leRel (A ∪ C) (B ∪ C))

lemma scottQ3_iff {leRel : Set Ω → Set Ω → Prop} :
    ScottQ3 leRel ↔
      ∀ A B C : Set Ω, (A ∪ B) ∩ C = ∅ → (leRel A B ↔ leRel (A ∪ C) (B ∪ C)) :=
  Iff.rfl

/-- Scott's finite cancellation axiom `(Q4)`: for any balanced sequences
$A, B : \mathrm{Fin}\,(m + 1) \to \mathrm{Set}\,\Omega$, if $A_i \preceq B_i$ for all $i < m$,
then $B_m \preceq A_m$. -/
def ScottQ4 (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    IsBalancedSeq A B →
    (∀ i : Fin (m + 1), i < Fin.last m → leRel (A i) (B i)) →
    leRel (B (Fin.last m)) (A (Fin.last m))

lemma scottQ4_iff {leRel : Set Ω → Set Ω → Prop} :
    ScottQ4 leRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
        IsBalancedSeq A B →
        (∀ i : Fin (m + 1), i < Fin.last m → leRel (A i) (B i)) →
        leRel (B (Fin.last m)) (A (Fin.last m)) :=
  Iff.rfl

/-- **Scott's representation theorem.** On a finite state space $\Omega$, a total binary relation
$\preceq$ on $\mathcal{P}(\Omega)$ is bilaterally represented by some probability distribution
$\mu$ (`StronglyRepresentsTotal μ leRel`) if and only if $\preceq$ satisfies `ScottQ1`, `ScottQ2`,
`ScottQ3`, and `ScottQ4`. -/
theorem scott_representation_theorem [Fintype Ω] {leRel : Set Ω → Set Ω → Prop}
    (htot : ∀ A B : Set Ω, leRel A B ∨ leRel B A) :
    (∃ μ : Ω → ℝ, IsProbDist μ ∧ StronglyRepresentsTotal μ leRel) ↔
      ScottQ1 leRel ∧ ScottQ2 leRel ∧ ScottQ3 leRel ∧ ScottQ4 leRel := by
  constructor
  · rintro ⟨μ, hμ, hrep⟩
    have hiff := stronglyRepresentsTotal_iff.mp hrep
    refine ⟨scottQ1_iff.mpr ?_, scottQ2_iff.mpr fun A ↦ ?_, scottQ3_iff.mpr fun A B C hdisj ↦ ?_,
      scottQ4_iff.mpr fun m A B hbal hinit ↦ ?_⟩
    · rw [hiff, eventProb_univ hμ, eventProb_empty]
      norm_num
    · rw [hiff, eventProb_empty]
      exact eventProb_nonneg hμ.nonneg A
    · have hAC : Disjoint A C :=
        Set.disjoint_iff_inter_eq_empty.mpr
          (Set.eq_empty_of_subset_empty
            (hdisj ▸ Set.inter_subset_inter_left C Set.subset_union_left))
      have hBC : Disjoint B C :=
        Set.disjoint_iff_inter_eq_empty.mpr
          (Set.eq_empty_of_subset_empty
            (hdisj ▸ Set.inter_subset_inter_left C Set.subset_union_right))
      rw [hiff, hiff, eventProb_union_disjoint μ hAC, eventProb_union_disjoint μ hBC]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · have hsum_eq := sum_eventProb_eq_of_isBalancedSeq μ hbal
      have hinit_le : (∑ i : Fin m, eventProb μ (A i.castSucc)) ≤
          ∑ i : Fin m, eventProb μ (B i.castSucc) :=
        Finset.sum_le_sum fun i _ ↦
          (hiff _ _).mp (hinit i.castSucc (Fin.castSucc_lt_last i))
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_eq
      exact (hiff _ _).mpr (by linarith)
  · rintro ⟨hQ1, hQ2, _, hQ4⟩
    have hNontriv : strictPart leRel ∅ Set.univ :=
      ⟨scottQ2_iff.mp hQ2 Set.univ, scottQ1_iff.mp hQ1⟩
    have hSPlus : SatisfiesSPlus (strictPart leRel) leRel :=
      satisfiesSPlus_iff.mpr fun m A B hbal hinit ⟨_, hnAB⟩ ↦
        hnAB (scottQ4_iff.mp hQ4 m B A hbal.symm hinit)
    obtain ⟨μ, hμ, hSA⟩ :=
      (jointlyWeaklyRepresentable_iff_satisfiesSPlus ⟨∅, Set.univ, hNontriv⟩
        (fun _ _ h ↦ h.1) (fun ω ↦ scottQ2_iff.mp hQ2 {ω})).mpr hSPlus
    exact ⟨μ, hμ, stronglyRepresentsTotal_iff_total_and_stronglyAgrees.mpr ⟨htot, hSA⟩⟩

end Papers.arxiv_2509_02495
