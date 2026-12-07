module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, M. C. Sharma, Amit
   Ujlayan, "H*-Normal Spaces and Some Related Functions", arXiv:2506.16075,
   https://arxiv.org/abs/2506.16075. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16075.HStarFunctions
public import Papers.arxiv_2506_16075.HStarClosedMaps

/-!
# Counterexample to Theorem 2.5 on $H^*$-Normal Preservation

This module formalizes a finite counterexample refuting Theorem 2.5 of Neeraj Kumar Tomar,
M. C. Sharma, and Amit Ujlayan, *H\*-Normal Spaces and Some Related Functions*
(`arXiv:2506.16075v2`, Section 2, `main.tex` lines 411–439):

1. **Domain space (`fin4TwoSierpinskiTopology`)**: the four-point topology on `Fin 4` consisting
   of two disjoint Sierpiński components `{0, 1}` (with `{0}` open) and `{2, 3}` (with `{2}` open),
   which is normal (`normalSpace_fin4TwoSierpinski`) and hence $H^*$-normal
   (`isHStarNormalSpace_fin4TwoSierpinski`).
2. **Surjection onto `(Fin 3, fin3VeeTopology)` (`phiTwoSierpinskiToVee`)**: the map sending
   `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 0`, `3 ↦ 2` is surjective (`surjective_phiTwoSierpinskiToVee`),
   continuous (`continuous_phiTwoSierpinskiToVee`), strongly $H^*$-open
   (`isStronglyHStarOpen_phiTwoSierpinskiToVee`), almost $H^*$-irresolute
   (`isAlmostHStarIrresolute_phiTwoSierpinskiToVee`), and even $H^*$-irresolute
   (`isHStarIrresolute_phiTwoSierpinskiToVee`), whereas `(Fin 3, fin3VeeTopology)` is not
   $H^*$-normal (`not_isHStarNormalSpace_fin3Vee`).
3. **Refutation and non-vacuity (`theorem25_hypotheses_nonvacuous`,
   `not_isHStarNormalSpace_of_continuous_stronglyHStarOpen_almostHStarIrresolute`)**: proves both
   that all five standing hypotheses of Theorem 2.5 are jointly satisfiable and that their
   conjunction does not imply $H^*$-normality of the codomain.

## Main declarations

- `Papers.arxiv_2506_16075.fin4TwoSierpinskiTopology`,
  `Papers.arxiv_2506_16075.fin4TwoSierpinskiTopology_def`,
  `Papers.arxiv_2506_16075.isOpen_fin4TwoSierpinskiTopology_iff`
- `Papers.arxiv_2506_16075.normalSpace_fin4TwoSierpinski`,
  `Papers.arxiv_2506_16075.isHStarNormalSpace_fin4TwoSierpinski`
- `Papers.arxiv_2506_16075.phiTwoSierpinskiToVee`,
  `Papers.arxiv_2506_16075.surjective_phiTwoSierpinskiToVee`,
  `Papers.arxiv_2506_16075.continuous_phiTwoSierpinskiToVee`,
  `Papers.arxiv_2506_16075.isStronglyHStarOpen_phiTwoSierpinskiToVee`,
  `Papers.arxiv_2506_16075.isAlmostHStarIrresolute_phiTwoSierpinskiToVee`,
  `Papers.arxiv_2506_16075.isHStarIrresolute_phiTwoSierpinskiToVee`
- `Papers.arxiv_2506_16075.`
  `not_isHStarNormalSpace_of_continuous_stronglyHStarOpen_almostHStarIrresolute`
- `Papers.arxiv_2506_16075.theorem25_hypotheses_nonvacuous`

## Source correspondence

- `arXiv:2506.16075v2`, Section 2, Theorem 2.5 (`main.tex` lines 411–439):
  refuted via `fin4TwoSierpinskiTopology`, `phiTwoSierpinskiToVee`,
  `not_isHStarNormalSpace_of_continuous_stronglyHStarOpen_almostHStarIrresolute`, and
  `theorem25_hypotheses_nonvacuous`.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section Counterexample

/-- A four-point topology on `Fin 4` consisting of two disjoint Sierpiński components `{0, 1}`
(with `{0}` open) and `{2, 3}` (with `{2}` open). -/
@[expose, instance_reducible]
def fin4TwoSierpinskiTopology : TopologicalSpace (Fin 4) where
  IsOpen U := ((1 : Fin 4) ∈ U → (0 : Fin 4) ∈ U) ∧ ((3 : Fin 4) ∈ U → (2 : Fin 4) ∈ U)
  isOpen_univ := ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_univ _⟩
  isOpen_inter _ _ hU hV :=
    ⟨fun ⟨h1U, h1V⟩ ↦ ⟨hU.1 h1U, hV.1 h1V⟩, fun ⟨h3U, h3V⟩ ↦ ⟨hU.2 h3U, hV.2 h3V⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hUS, h1U⟩ ↦ ⟨U, hUS, (hS U hUS).1 h1U⟩,
     fun ⟨U, hUS, h3U⟩ ↦ ⟨U, hUS, (hS U hUS).2 h3U⟩⟩

lemma fin4TwoSierpinskiTopology_def (U : Set (Fin 4)) :
    fin4TwoSierpinskiTopology.IsOpen U =
      (((1 : Fin 4) ∈ U → (0 : Fin 4) ∈ U) ∧ ((3 : Fin 4) ∈ U → (2 : Fin 4) ∈ U)) := rfl

@[grind =] lemma isOpen_fin4TwoSierpinskiTopology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4TwoSierpinskiTopology U ↔
      ((1 : Fin 4) ∈ U → (0 : Fin 4) ∈ U) ∧ ((3 : Fin 4) ∈ U → (2 : Fin 4) ∈ U) := Iff.rfl

private lemma isClosed_fin4TwoSierpinski_iff {F : Set (Fin 4)} :
    @IsClosed (Fin 4) fin4TwoSierpinskiTopology F ↔
      ((0 : Fin 4) ∈ F → (1 : Fin 4) ∈ F) ∧ ((2 : Fin 4) ∈ F → (3 : Fin 4) ∈ F) := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  rw [← isOpen_compl_iff, isOpen_fin4TwoSierpinskiTopology_iff]
  simp only [mem_compl_iff]
  exact ⟨fun ⟨h1, h3⟩ ↦ ⟨fun h0 ↦ by by_contra h1F; exact h1 h1F h0,
      fun h2 ↦ by by_contra h3F; exact h3 h3F h2⟩,
    fun ⟨h0, h2⟩ ↦ ⟨fun h1F h0F ↦ h1F (h0 h0F), fun h3F h2F ↦ h3F (h2 h2F)⟩⟩

/-- `(Fin 4, fin4TwoSierpinskiTopology)` is a normal topological space. -/
theorem normalSpace_fin4TwoSierpinski : @NormalSpace (Fin 4) fin4TwoSierpinskiTopology := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  refine ⟨fun A B hA hB hAB ↦ ?_⟩
  obtain ⟨h0A, h2A⟩ := isClosed_fin4TwoSierpinski_iff.mp hA
  obtain ⟨h0B, h2B⟩ := isClosed_fin4TwoSierpinski_iff.mp hB
  let U : Set (Fin 4) := {x | x ∈ A ∨ (x = 0 ∧ (1 : Fin 4) ∈ A) ∨ (x = 2 ∧ (3 : Fin 4) ∈ A)}
  let V : Set (Fin 4) := {x | x ∈ B ∨ (x = 0 ∧ (1 : Fin 4) ∈ B) ∨ (x = 2 ∧ (3 : Fin 4) ∈ B)}
  have hU : IsOpen U := isOpen_fin4TwoSierpinskiTopology_iff.mpr
    ⟨by rintro (h1A | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inr (Or.inl ⟨rfl, h1A⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide),
     by rintro (h3A | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inr (Or.inr ⟨rfl, h3A⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide)⟩
  have hV : IsOpen V := isOpen_fin4TwoSierpinskiTopology_iff.mpr
    ⟨by rintro (h1B | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inr (Or.inl ⟨rfl, h1B⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide),
     by rintro (h3B | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inr (Or.inr ⟨rfl, h3B⟩)
        · exact absurd h (by decide)
        · exact absurd h (by decide)⟩
  refine ⟨U, V, hU, hV, fun x hx ↦ Or.inl hx, fun x hx ↦ Or.inl hx, ?_⟩
  refine disjoint_left.mpr fun x hxU hxV ↦ ?_
  have hx1 : x = 1 → (1 : Fin 4) ∈ A ∧ (1 : Fin 4) ∈ B := by
    rintro rfl
    rcases hxU with h1A | ⟨h, _⟩ | ⟨h, _⟩ <;> rcases hxV with h1B | ⟨h', _⟩ | ⟨h', _⟩ <;>
      first | exact ⟨h1A, h1B⟩ | exact absurd h (by decide) | exact absurd h' (by decide)
  have hx3 : x = 3 → (3 : Fin 4) ∈ A ∧ (3 : Fin 4) ∈ B := by
    rintro rfl
    rcases hxU with h3A | ⟨h, _⟩ | ⟨h, _⟩ <;> rcases hxV with h3B | ⟨h', _⟩ | ⟨h', _⟩ <;>
      first | exact ⟨h3A, h3B⟩ | exact absurd h (by decide) | exact absurd h' (by decide)
  fin_cases x
  · have h1A : (1 : Fin 4) ∈ A := by
      rcases hxU with h0 | ⟨_, h1⟩ | ⟨h, _⟩
      · exact h0A h0
      · exact h1
      · exact absurd h (by decide)
    have h1B : (1 : Fin 4) ∈ B := by
      rcases hxV with h0 | ⟨_, h1⟩ | ⟨h, _⟩
      · exact h0B h0
      · exact h1
      · exact absurd h (by decide)
    exact hAB.le_bot ⟨h1A, h1B⟩
  · exact hAB.le_bot (hx1 rfl)
  · have h3A : (3 : Fin 4) ∈ A := by
      rcases hxU with h2 | ⟨h, _⟩ | ⟨_, h3⟩
      · exact h2A h2
      · exact absurd h (by decide)
      · exact h3
    have h3B : (3 : Fin 4) ∈ B := by
      rcases hxV with h2 | ⟨h, _⟩ | ⟨_, h3⟩
      · exact h2B h2
      · exact absurd h (by decide)
      · exact h3
    exact hAB.le_bot ⟨h3A, h3B⟩
  · exact hAB.le_bot (hx3 rfl)

/-- `(Fin 4, fin4TwoSierpinskiTopology)` is $H^*$-normal. -/
theorem isHStarNormalSpace_fin4TwoSierpinski :
    @IsHStarNormalSpace (Fin 4) fin4TwoSierpinskiTopology := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  have : NormalSpace (Fin 4) := normalSpace_fin4TwoSierpinski
  exact NormalSpace.toIsHStarNormalSpace

/-- Surjection from `(Fin 4, fin4TwoSierpinskiTopology)` onto `(Fin 3, fin3VeeTopology)`
collapsing the two open singletons `0, 2` to `0` while separating `1` and `3`. -/
def phiTwoSierpinskiToVee : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 2

lemma phiTwoSierpinskiToVee_zero : phiTwoSierpinskiToVee 0 = 0 := by rfl
lemma phiTwoSierpinskiToVee_one : phiTwoSierpinskiToVee 1 = 1 := by rfl
lemma phiTwoSierpinskiToVee_two : phiTwoSierpinskiToVee 2 = 0 := by rfl
lemma phiTwoSierpinskiToVee_three : phiTwoSierpinskiToVee 3 = 2 := by rfl

/-- `phiTwoSierpinskiToVee` is surjective. -/
theorem surjective_phiTwoSierpinskiToVee : Function.Surjective phiTwoSierpinskiToVee := by
  intro y
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩

private lemma fin3Vee_mem_zero_of_isOpen {V : Set (Fin 3)}
    (hV : @IsOpen (Fin 3) fin3VeeTopology V) {y : Fin 3} (hyV : y ∈ V) : (0 : Fin 3) ∈ V := by
  rcases isOpen_fin3VeeTopology_iff.mp hV with rfl | rfl | rfl | rfl | rfl
  · exact False.elim hyV
  · exact rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact mem_univ _

/-- `phiTwoSierpinskiToVee` is continuous from `fin4TwoSierpinskiTopology` to
`fin3VeeTopology`. -/
theorem continuous_phiTwoSierpinskiToVee :
    @Continuous (Fin 4) (Fin 3) fin4TwoSierpinskiTopology fin3VeeTopology
      phiTwoSierpinskiToVee := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  refine continuous_def.mpr fun V hV ↦ isOpen_fin4TwoSierpinskiTopology_iff.mpr ?_
  exact ⟨fun h1 ↦ fin3Vee_mem_zero_of_isOpen hV h1, fun h3 ↦ fin3Vee_mem_zero_of_isOpen hV h3⟩

private lemma not_mem_hClosure_of_open_pair_fin4 {W : Set (Fin 4)} {a b : Fin 4}
    (hW : @IsHStarClosed (Fin 4) fin4TwoSierpinskiTopology W)
    (haW : a ∈ W) (hbW : b ∉ W)
    (hab_open : @IsOpen (Fin 4) fin4TwoSierpinskiTopology {a, b})
    (hb_closed : @IsClosed (Fin 4) fin4TwoSierpinskiTopology {b})
    (hba : ∀ O : Set (Fin 4),
      @IsOpen (Fin 4) fin4TwoSierpinskiTopology O → b ∈ O → a ∈ O) : False := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  have hcl_sub : ({a, b} : Set (Fin 4)) ⊆ closure W := by
    rintro z (rfl | rfl)
    · exact subset_closure haW
    · exact mem_closure_iff.mpr fun O hO hbO ↦ ⟨a, hba O hO hbO, haW⟩
  have hb_semi : b ∈ semiClosure W := by
    rw [semiClosure_eq_union_interior_closure]
    exact Or.inr (interior_maximal hcl_sub hab_open (Or.inr rfl))
  have hb_hcl : b ∈ hClosure W := by
    rw [hClosure_def]
    refine mem_sInter.mpr fun F ⟨hF, hWF⟩ ↦ ?_
    by_contra hbF
    have hF_sub : F ⊆ ({b} : Set (Fin 4))ᶜ := fun z hzF hzb ↦ hbF (hzb ▸ hzF)
    have hsemi_sub : semiClosure F ⊆ ({b} : Set (Fin 4))ᶜ :=
      isHClosed_iff.mp hF ({b} : Set (Fin 4))ᶜ hF_sub (IsOpen.isWOpen hb_closed.isOpen_compl)
    exact hsemi_sub (semiClosure_mono hWF hb_semi) rfl
  exact isHStarClosed_iff_forall_isClosed_singleton.mp hW b hb_closed hbW hb_hcl

private lemma isOpen_of_isHStarOpen_fin4TwoSierpinski {U : Set (Fin 4)}
    (hU : @IsHStarOpen (Fin 4) fin4TwoSierpinskiTopology U) :
    @IsOpen (Fin 4) fin4TwoSierpinskiTopology U := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  rw [isOpen_fin4TwoSierpinskiTopology_iff]
  refine ⟨fun h1U ↦ ?_, fun h3U ↦ ?_⟩
  · by_contra h0U
    refine not_mem_hClosure_of_open_pair_fin4 (isHStarOpen_iff.mp hU) h0U (fun h ↦ h h1U)
      (isOpen_fin4TwoSierpinskiTopology_iff.mpr ⟨fun _ ↦ Or.inl rfl, fun h ↦ by
        rcases h with h30 | h31
        · exact absurd h30 (by decide)
        · exact absurd h31 (by decide)⟩)
      (isClosed_fin4TwoSierpinski_iff.mpr ⟨fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide)⟩)
      (fun O hO h1O ↦ (isOpen_fin4TwoSierpinskiTopology_iff.mp hO).1 h1O)
  · by_contra h2U
    refine not_mem_hClosure_of_open_pair_fin4 (isHStarOpen_iff.mp hU) h2U (fun h ↦ h h3U)
      (isOpen_fin4TwoSierpinskiTopology_iff.mpr ⟨fun h ↦ by
        rcases h with h12 | h13
        · exact absurd h12 (by decide)
        · exact absurd h13 (by decide),
       fun _ ↦ Or.inl rfl⟩)
      (isClosed_fin4TwoSierpinski_iff.mpr ⟨fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (by decide)⟩)
      (fun O hO h3O ↦ (isOpen_fin4TwoSierpinskiTopology_iff.mp hO).2 h3O)

/-- `phiTwoSierpinskiToVee` is strongly $H^*$-open from `fin4TwoSierpinskiTopology` to
`fin3VeeTopology`. -/
theorem isStronglyHStarOpen_phiTwoSierpinskiToVee :
    @IsStronglyHStarOpen (Fin 4) (Fin 3) fin4TwoSierpinskiTopology fin3VeeTopology
      phiTwoSierpinskiToVee := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  refine isStronglyHStarOpen_iff.mpr fun U hU ↦ ?_
  have hU_open := isOpen_of_isHStarOpen_fin4TwoSierpinski hU
  obtain ⟨h10, h32⟩ := isOpen_fin4TwoSierpinskiTopology_iff.mp hU_open
  have him_open : @IsOpen (Fin 3) fin3VeeTopology (phiTwoSierpinskiToVee '' U) := by
    rw [isOpen_fin3VeeTopology_iff]
    by_cases hne : (phiTwoSierpinskiToVee '' U).Nonempty
    · obtain ⟨_, ⟨x, hxU, rfl⟩⟩ := hne
      have h0_mem : (0 : Fin 3) ∈ phiTwoSierpinskiToVee '' U := by
        fin_cases x
        · exact ⟨0, hxU, rfl⟩
        · exact ⟨0, h10 hxU, rfl⟩
        · exact ⟨2, hxU, rfl⟩
        · exact ⟨2, h32 hxU, rfl⟩
      by_cases h1_mem : (1 : Fin 3) ∈ phiTwoSierpinskiToVee '' U <;>
        by_cases h2_mem : (2 : Fin 3) ∈ phiTwoSierpinskiToVee '' U
      · refine Or.inr (Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.mpr fun y ↦ ?_))))
        fin_cases y <;> assumption
      · refine Or.inr (Or.inr (Or.inl ?_))
        ext y; fin_cases y <;> simp [h0_mem, h1_mem, h2_mem]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        ext y; fin_cases y <;> simp [h0_mem, h1_mem, h2_mem]
      · refine Or.inr (Or.inl ?_)
        ext y; fin_cases y <;> simp [h0_mem, h1_mem, h2_mem]
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  exact IsOpen.isHStarOpen him_open

private lemma closure_zero_fin3Vee :
    @closure (Fin 3) fin3VeeTopology {0} = Set.univ := by
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  refine eq_univ_iff_forall.mpr fun z ↦ mem_closure_iff.mpr fun O hO hzO ↦ ?_
  rcases isOpen_fin3VeeTopology_iff.mp hO with rfl | rfl | rfl | rfl | rfl
  · exact False.elim hzO
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨0, mem_univ _, rfl⟩

private lemma not_isHStarClosed_zero_fin3Vee :
    ¬ @IsHStarClosed (Fin 3) fin3VeeTopology {0} := by
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  intro h0c
  have h02_open : IsOpen ({0, 2} : Set (Fin 3)) :=
    isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h1_hcl : (1 : Fin 3) ∈ hClosure ({0} : Set (Fin 3)) := by
    rw [hClosure_def]
    refine mem_sInter.mpr fun F ⟨hF, h0F⟩ ↦ ?_
    by_contra h1F
    have hF_sub : F ⊆ {0, 2} := fun z hzF ↦ by fin_cases z <;> simp_all
    have hsemi_sub : semiClosure F ⊆ {0, 2} :=
      isHClosed_iff.mp hF {0, 2} hF_sub (IsOpen.isWOpen h02_open)
    have hsemi0 : semiClosure ({0} : Set (Fin 3)) = Set.univ := by
      rw [semiClosure_eq_union_interior_closure, closure_zero_fin3Vee, interior_univ, union_univ]
    have h1_mem : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
      (hsemi0 ▸ (semiClosure_mono h0F).trans hsemi_sub) (mem_univ _)
    simp at h1_mem
  have h1_open : IsOpen ({1} : Set (Fin 3))ᶜ := by
    have hEq : ({1} : Set (Fin 3))ᶜ = {0, 2} := by ext z; fin_cases z <;> simp
    rw [hEq]; exact h02_open
  exact isHStarClosed_iff_forall_isClosed_singleton.mp h0c 1 (isOpen_compl_iff.mp h1_open)
    (by decide) h1_hcl

private lemma not_isHStarClosed_pair_fin3Vee {b : Fin 3} (hb : b = 1 ∨ b = 2) :
    ¬ @IsHStarClosed (Fin 3) fin3VeeTopology {0, b} := by
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  intro hbc
  have h0b_open : IsOpen ({0, b} : Set (Fin 3)) := by
    rcases hb with rfl | rfl
    · exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hcl_sub : ({0} : Set (Fin 3)) ⊆ {0, b} := singleton_subset_iff.mpr (Or.inl rfl)
  have hcl0b : closure ({0, b} : Set (Fin 3)) = Set.univ :=
    eq_univ_of_univ_subset (closure_zero_fin3Vee ▸ closure_mono hcl_sub)
  have hsemi0b : semiClosure ({0, b} : Set (Fin 3)) = Set.univ := by
    rw [semiClosure_eq_union_interior_closure, hcl0b, interior_univ, union_univ]
  rcases hb with rfl | rfl
  · have h2_hcl : (2 : Fin 3) ∈ hClosure ({0, 1} : Set (Fin 3)) := by
      rw [hClosure_def]
      refine mem_sInter.mpr fun F ⟨hF, h01F⟩ ↦ ?_
      by_contra h2F
      have hF_sub : F ⊆ {0, 1} := fun z hzF ↦ by fin_cases z <;> simp_all
      have hsemi_sub : semiClosure F ⊆ {0, 1} :=
        isHClosed_iff.mp hF {0, 1} hF_sub (IsOpen.isWOpen h0b_open)
      have h2_mem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
        (hsemi0b ▸ (semiClosure_mono h01F).trans hsemi_sub) (mem_univ _)
      simp at h2_mem
    have h2_open : IsOpen ({2} : Set (Fin 3))ᶜ := by
      have hEq : ({2} : Set (Fin 3))ᶜ = {0, 1} := by ext z; fin_cases z <;> simp
      rw [hEq]; exact h0b_open
    exact isHStarClosed_iff_forall_isClosed_singleton.mp hbc 2 (isOpen_compl_iff.mp h2_open)
      (by decide) h2_hcl
  · have h1_hcl : (1 : Fin 3) ∈ hClosure ({0, 2} : Set (Fin 3)) := by
      rw [hClosure_def]
      refine mem_sInter.mpr fun F ⟨hF, h02F⟩ ↦ ?_
      by_contra h1F
      have hF_sub : F ⊆ {0, 2} := fun z hzF ↦ by fin_cases z <;> simp_all
      have hsemi_sub : semiClosure F ⊆ {0, 2} :=
        isHClosed_iff.mp hF {0, 2} hF_sub (IsOpen.isWOpen h0b_open)
      have h1_mem : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
        (hsemi0b ▸ (semiClosure_mono h02F).trans hsemi_sub) (mem_univ _)
      simp at h1_mem
    have h1_open : IsOpen ({1} : Set (Fin 3))ᶜ := by
      have hEq : ({1} : Set (Fin 3))ᶜ = {0, 2} := by ext z; fin_cases z <;> simp
      rw [hEq]; exact h0b_open
    exact isHStarClosed_iff_forall_isClosed_singleton.mp hbc 1 (isOpen_compl_iff.mp h1_open)
      (by decide) h1_hcl

private lemma isOpen_of_isHStarOpen_fin3Vee {S : Set (Fin 3)}
    (hS : @IsHStarOpen (Fin 3) fin3VeeTopology S) :
    @IsOpen (Fin 3) fin3VeeTopology S := by
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  rw [isOpen_fin3VeeTopology_iff]
  by_cases h0S : (0 : Fin 3) ∈ S
  · by_cases h1S : (1 : Fin 3) ∈ S <;> by_cases h2S : (2 : Fin 3) ∈ S
    · refine Or.inr (Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.mpr fun z ↦ ?_))))
      fin_cases z <;> assumption
    · refine Or.inr (Or.inr (Or.inl ?_))
      ext z; fin_cases z <;> simp [h0S, h1S, h2S]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      ext z; fin_cases z <;> simp [h0S, h1S, h2S]
    · refine Or.inr (Or.inl ?_)
      ext z; fin_cases z <;> simp [h0S, h1S, h2S]
  · have hSc : IsHStarClosed Sᶜ := isHStarOpen_iff.mp hS
    by_cases h1S : (1 : Fin 3) ∈ S <;> by_cases h2S : (2 : Fin 3) ∈ S
    · have hEq : Sᶜ = {0} := by ext z; fin_cases z <;> simp [h0S, h1S, h2S]
      exact False.elim (not_isHStarClosed_zero_fin3Vee (hEq ▸ hSc))
    · have hEq : Sᶜ = {0, 2} := by ext z; fin_cases z <;> simp [h0S, h1S, h2S]
      exact False.elim (not_isHStarClosed_pair_fin3Vee (Or.inr rfl) (hEq ▸ hSc))
    · have hEq : Sᶜ = {0, 1} := by ext z; fin_cases z <;> simp [h0S, h1S, h2S]
      exact False.elim (not_isHStarClosed_pair_fin3Vee (Or.inl rfl) (hEq ▸ hSc))
    · refine Or.inl ?_
      ext z; fin_cases z <;> simp [h0S, h1S, h2S]

/-- `phiTwoSierpinskiToVee` is almost $H^*$-irresolute from `fin4TwoSierpinskiTopology` to
`fin3VeeTopology`. -/
theorem isAlmostHStarIrresolute_phiTwoSierpinskiToVee :
    @IsAlmostHStarIrresolute (Fin 4) (Fin 3) fin4TwoSierpinskiTopology fin3VeeTopology
      phiTwoSierpinskiToVee := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  rw [isAlmostHStarIrresolute_iff_subset_hStarInterior_hStarClosure]
  intro S hS
  have hpre_open : @IsOpen (Fin 4) fin4TwoSierpinskiTopology (phiTwoSierpinskiToVee ⁻¹' S) :=
    continuous_def.mp continuous_phiTwoSierpinskiToVee S (isOpen_of_isHStarOpen_fin3Vee hS)
  exact (IsOpen.isHStarOpen hpre_open).hStarInterior_eq.symm.subset.trans
    (hStarInterior_mono subset_hStarClosure)

/-- `phiTwoSierpinskiToVee` is $H^*$-irresolute from `fin4TwoSierpinskiTopology` to
`fin3VeeTopology`, confirming that almost $H^*$-irresoluteness cannot simply be upgraded to
$H^*$-irresoluteness to rescue preservation of $H^*$-normality. -/
theorem isHStarIrresolute_phiTwoSierpinskiToVee :
    @IsHStarIrresolute (Fin 4) (Fin 3) fin4TwoSierpinskiTopology fin3VeeTopology
      phiTwoSierpinskiToVee := by
  let _ : TopologicalSpace (Fin 4) := fin4TwoSierpinskiTopology
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  refine isHStarIrresolute_iff.mpr fun V hV ↦ ?_
  exact IsOpen.isHStarOpen
    (continuous_def.mp continuous_phiTwoSierpinskiToVee V (isOpen_of_isHStarOpen_fin3Vee hV))

/-- Counterexample refuting preservation of $H^*$-normality under surjective continuous strongly
$H^*$-open almost $H^*$-irresolute maps: there exist an $H^*$-normal space $X$, a
non-$H^*$-normal space $Y$, and a surjective, continuous, strongly $H^*$-open, almost
$H^*$-irresolute map $\phi : X \to Y$. -/
theorem not_isHStarNormalSpace_of_continuous_stronglyHStarOpen_almostHStarIrresolute :
    ∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (φ : X → Y),
      @IsHStarNormalSpace X tX ∧ @Continuous X Y tX tY φ ∧
      @IsStronglyHStarOpen X Y tX tY φ ∧ @IsAlmostHStarIrresolute X Y tX tY φ ∧
      Function.Surjective φ ∧ ¬ @IsHStarNormalSpace Y tY :=
  ⟨Fin 4, Fin 3, fin4TwoSierpinskiTopology, fin3VeeTopology, phiTwoSierpinskiToVee,
    isHStarNormalSpace_fin4TwoSierpinski, continuous_phiTwoSierpinskiToVee,
    isStronglyHStarOpen_phiTwoSierpinskiToVee, isAlmostHStarIrresolute_phiTwoSierpinskiToVee,
    surjective_phiTwoSierpinskiToVee, not_isHStarNormalSpace_fin3Vee⟩

/-- Non-vacuity witness showing that all standing hypotheses of the refuted preservation claim
are jointly satisfiable. -/
theorem theorem25_hypotheses_nonvacuous :
    ∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (φ : X → Y),
      @IsHStarNormalSpace X tX ∧ @Continuous X Y tX tY φ ∧
      @IsStronglyHStarOpen X Y tX tY φ ∧ @IsAlmostHStarIrresolute X Y tX tY φ ∧
      Function.Surjective φ :=
  let ⟨X, Y, tX, tY, φ, h1, h2, h3, h4, h5, _⟩ :=
    not_isHStarNormalSpace_of_continuous_stronglyHStarOpen_almostHStarIrresolute
  ⟨X, Y, tX, tY, φ, h1, h2, h3, h4, h5⟩

end Counterexample

end Papers.arxiv_2506_16075
