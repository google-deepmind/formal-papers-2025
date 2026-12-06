module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón H. Ruiz-Medina, Victor M. Lara-Gómez,
   "Green relations over finite monoids of $G$-equivariant functions", arXiv:2503.14511v1,
   https://arxiv.org/abs/2503.14511v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_14511.ElementaryCollapsing

/-!
# Concrete Examples and Statement Discrepancies for Equivariant Endomorphism Monoids

This module formalizes the concrete $\mathbb{Z}_2$-set examples and compiles counterexamples on
finite $G$-sets for the statement discrepancies in $\mathrm{End}_G(X)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_14511.Z2Fin4`, `Papers.arxiv_2503_14511.card_equivariantEnd_z2Fin4`,
  `Papers.arxiv_2503_14511.example2_same_range_not_greenR`,
  `Papers.arxiv_2503_14511.example14_nonfixing_isElementaryCollapsing`, and
  `Papers.arxiv_2503_14511.example3_same_type_not_greenL`: the four-point $\mathbb{Z}_2$-set
  with two fixed points and one free orbit, verifying that $\mathrm{End}_G(X)$ has cardinality
  $16$, admits equal-range elements that are not $\mathcal{R}$-related, admits a non-fixing
  elementary collapsing `(3000)` of type $(\bot, [\top]_{N_\bot})$, and admits fixing
  elementary collapsings of the same type $(\bot, [\top]_{N_\bot})$ that are not
  $\mathcal{L}$-related.
- `Papers.arxiv_2503_14511.Z2Fin5`, `Papers.arxiv_2503_14511.example4_not_greenH_fixing`,
  `Papers.arxiv_2503_14511.example4_32444_not_greenH_fixing`,
  `Papers.arxiv_2503_14511.example4_44014_not_greenH_fixing`, and
  `Papers.arxiv_2503_14511.example4_44104_not_greenH_fixing`: the five-point $\mathbb{Z}_2$-set
  with two free orbits and one fixed point, verifying that `(23444)`, `(32444)`, `(44014)`, and
  `(44104)` are elementary collapsings not $\mathcal{H}$-related to any fixing elementary
  collapsing.
- `Papers.arxiv_2503_14511.counterexample_resulto_importante_free_y`,
  `Papers.arxiv_2503_14511.counterexample_resulto_importante_existential_y`,
  `Papers.arxiv_2503_14511.counterexample_elemTrans_mul_elemTrans`,
  `Papers.arxiv_2503_14511.counterexample_elemTrans_mul_symm`,
  `Papers.arxiv_2503_14511.counterexample_mul_elemTrans_type`,
  `Papers.arxiv_2503_14511.counterexample_greenR_elemTrans`,
  `Papers.arxiv_2503_14511.counterexample_el_chido`, and
  `Papers.arxiv_2503_14511.counterexample_el_chido_proof_choice`: counterexamples on finite
  $G$-sets for all unguarded statements and proof steps in the source preprint.

## Source correspondence

- `main.tex` (`arXiv:2503.14511v1`):
  - Section 1, Example 3: `Z2Fin4` and `card_equivariantEnd_z2Fin4`.
  - Section 2, Example 11: `example2_same_range_not_greenR`.
  - Section 3, Example 14: `example14_nonfixing_isElementaryCollapsing`.
  - Section 3, Proposition 15:
    `counterexample_resulto_importante_free_y` and
    `counterexample_resulto_importante_existential_y`.
  - Section 3, Propositions 20–22:
    `counterexample_elemTrans_mul_elemTrans`, `counterexample_elemTrans_mul_symm`, and
    `counterexample_mul_elemTrans_type`.
  - Section 4, Proposition 25:
    `counterexample_greenR_elemTrans`.
  - Section 4, Example 28: `example3_same_type_not_greenL`.
  - Section 4, Lemma 30: `counterexample_el_chido` and
    `counterexample_el_chido_proof_choice`.
  - Section 4, Example 36: `Z2Fin5`, `example4_not_greenH_fixing`,
    `example4_32444_not_greenH_fixing`, `example4_44014_not_greenH_fixing`, and
    `example4_44104_not_greenH_fixing`.

## Formalization notes

- Section 3, Proposition 15: the parameters `y` (and `x`, when `y` is
  existentially quantified) are free on the left-hand side (`IsElementaryCollapsing`) without
  constraining which orbit collapses, refuted in `counterexample_resulto_importante_free_y` and
  `counterexample_resulto_importante_existential_y`.
- Section 3, Propositions 20–22: `[x ↦ y'] * [x ↦ y] = [x ↦ y]` and
  `[x ↦ y] * [y ↦ x] = [x ↦ y]` require `Gx ≠ Gy` (`counterexample_elemTrans_mul_elemTrans` and
  `counterexample_elemTrans_mul_symm`), and `η * [x ↦ y] = η` fails when `η` merely shares the
  type `(G_x, [G_y]_{N_{G_x}})` (`counterexample_mul_elemTrans_type`).
- Section 4, Proposition 25 and Lemma 30: `[x ↦ y] ~_R [x ↦ y']` requires `Gx ≠ Gy` or `Gy = Gy'`
  (`counterexample_greenR_elemTrans`), and Lemma 30 leaves `(x, y)` free on the
  left-hand side (`counterexample_el_chido`) while its proof sets `y' = y` even when the missed
  orbit `Gz` equals `Gy` (`counterexample_el_chido_proof_choice`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14511

section Z2Helpers

/-- `Fintype` instance on `Multiplicative (ZMod 2)` via `Multiplicative.toAdd`. -/
scoped instance instFintypeMultiplicativeZMod2 : Fintype (Multiplicative (ZMod 2)) :=
  Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd.symm

private abbrev z2Gen : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (1 : ZMod 2)

private lemma z2_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = z2Gen := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (Multiplicative.toAdd g) with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective h0)
  · exact Or.inr (Multiplicative.toAdd.injective h1)

private lemma z2_bot_ne_top : (⊥ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊤ := by
  intro h
  have hmem : z2Gen ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
    rw [h]
    exact Subgroup.mem_top z2Gen
  rw [Subgroup.mem_bot] at hmem
  exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

private lemma z2_conjSubgroup (n : Multiplicative (ZMod 2))
    (K : Subgroup (Multiplicative (ZMod 2))) :
    conjSubgroup n K = K := by
  ext x
  rw [mem_conjSubgroup_iff, mul_inv_cancel_comm]

private lemma z2_nConj_eq_iff (N : Set (Multiplicative (ZMod 2)))
    (hn : (1 : Multiplicative (ZMod 2)) ∈ N)
    (H K : Subgroup (Multiplicative (ZMod 2))) :
    nConjugacyClass N H = nConjugacyClass N K ↔ H = K := by
  constructor
  · intro h
    have hmem : H ∈ nConjugacyClass N K := by
      rw [← h]
      exact ⟨1, hn, (conjSubgroup_one H).symm⟩
    obtain ⟨n, _, hnK⟩ := (mem_nConjugacyClass_iff N K H).mp hmem
    rwa [z2_conjSubgroup] at hnK
  · rintro rfl
    rfl

end Z2Helpers

section Z2Fin4AndExamples

/-- Four-element `Multiplicative (ZMod 2)`-set with fixed points `0`, `3` and swapped orbit
`{1, 2}`. -/
structure Z2Fin4 where
  /-- Underlying coordinate in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

/-- Extensionality for `Z2Fin4`. -/
@[ext]
theorem Z2Fin4.ext {x y : Z2Fin4} (h : x.val = y.val) : x = y :=
  congrArg Z2Fin4.mk h

/-- Equivalence between `Z2Fin4` and `Fin 4`. -/
def z2Fin4EquivFin4 : Z2Fin4 ≃ Fin 4 where
  toFun := Z2Fin4.val
  invFun := Z2Fin4.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `Z2Fin4`. -/
instance : Fintype Z2Fin4 :=
  Fintype.ofEquiv (Fin 4) z2Fin4EquivFin4.symm

/-- Scalar action of `Multiplicative (ZMod 2)` on `Z2Fin4` fixing `0`, `3` and swapping `1`, `2`. -/
instance : SMul (Multiplicative (ZMod 2)) Z2Fin4 where
  smul g x :=
    ⟨if (Multiplicative.toAdd g).val = 0 then x.val
      else if x.val = 1 then 2 else if x.val = 2 then 1 else x.val⟩

/-- `MulAction (Multiplicative (ZMod 2)) Z2Fin4` fixing `0`, `3` and swapping `1` with `2`. -/
instance : MulAction (Multiplicative (ZMod 2)) Z2Fin4 where
  one_smul x := by
    rcases x with ⟨v⟩
    fin_cases v <;> rfl
  mul_smul g h x := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
      rcases x with ⟨v⟩ <;> fin_cases v <;> decide

private lemma z2Fin4_cases (x : Z2Fin4) :
    x = ⟨0⟩ ∨ x = ⟨1⟩ ∨ x = ⟨2⟩ ∨ x = ⟨3⟩ := by
  have h : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h x.val with h0 | h1 | h2 | h3
  · exact Or.inl (Z2Fin4.ext h0)
  · exact Or.inr (Or.inl (Z2Fin4.ext h1))
  · exact Or.inr (Or.inr (Or.inl (Z2Fin4.ext h2)))
  · exact Or.inr (Or.inr (Or.inr (Z2Fin4.ext h3)))

private lemma z2Fin4_smul_gen_0 : z2Gen • (⟨0⟩ : Z2Fin4) = ⟨0⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (0 : Fin 4)
    else if (0 : Fin 4).val = 1 then 2 else if (0 : Fin 4).val = 2 then 1 else 0⟩ : Z2Fin4) =
    ⟨0⟩
  decide

private lemma z2Fin4_smul_gen_1 : z2Gen • (⟨1⟩ : Z2Fin4) = ⟨2⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (1 : Fin 4)
    else if (1 : Fin 4).val = 1 then 2 else if (1 : Fin 4).val = 2 then 1 else 1⟩ : Z2Fin4) =
    ⟨2⟩
  decide

private lemma z2Fin4_smul_gen_2 : z2Gen • (⟨2⟩ : Z2Fin4) = ⟨1⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (2 : Fin 4)
    else if (2 : Fin 4).val = 1 then 2 else if (2 : Fin 4).val = 2 then 1 else 2⟩ : Z2Fin4) =
    ⟨1⟩
  decide

private lemma z2Fin4_smul_gen_3 : z2Gen • (⟨3⟩ : Z2Fin4) = ⟨3⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (3 : Fin 4)
    else if (3 : Fin 4).val = 1 then 2 else if (3 : Fin 4).val = 2 then 1 else 3⟩ : Z2Fin4) =
    ⟨3⟩
  decide

private lemma z2Fin4_stab_0 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin4) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  rw [MulAction.mem_stabilizer_iff]
  rcases z2_cases g with rfl | rfl
  · exact one_smul _ _
  · exact z2Fin4_smul_gen_0

private lemma z2Fin4_stab_3 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨3⟩ : Z2Fin4) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  rw [MulAction.mem_stabilizer_iff]
  rcases z2_cases g with rfl | rfl
  · exact one_smul _ _
  · exact z2Fin4_smul_gen_3

private lemma z2Fin4_stab_1 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  rcases z2_cases g with rfl | rfl
  · rfl
  · rw [z2Fin4_smul_gen_1] at hg
    exact absurd (congrArg Z2Fin4.val hg) (by decide)

private lemma z2Fin4_stab_2 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin4) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  rcases z2_cases g with rfl | rfl
  · rfl
  · rw [z2Fin4_smul_gen_2] at hg
    exact absurd (congrArg Z2Fin4.val hg) (by decide)

private lemma z2Fin4_orbit_1_ne_0 :
    MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≠
      MulAction.orbit (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin4) := by
  intro h
  have hmem : (⟨0⟩ : Z2Fin4) ∈ MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) := by
    rw [h]
    exact MulAction.mem_orbit_self _
  obtain ⟨g, hg⟩ := hmem
  dsimp only at hg
  rcases z2_cases g with rfl | rfl
  · rw [one_smul] at hg
    exact absurd (congrArg Z2Fin4.val hg) (by decide)
  · rw [z2Fin4_smul_gen_1] at hg
    exact absurd (congrArg Z2Fin4.val hg) (by decide)

private lemma z2Fin4_orbit_1_ne_3 :
    MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≠
      MulAction.orbit (Multiplicative (ZMod 2)) (⟨3⟩ : Z2Fin4) := by
  intro h
  have hmem : (⟨3⟩ : Z2Fin4) ∈ MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) := by
    rw [h]
    exact MulAction.mem_orbit_self _
  obtain ⟨g, hg⟩ := hmem
  dsimp only at hg
  rcases z2_cases g with rfl | rfl
  · rw [one_smul] at hg
    exact absurd (congrArg Z2Fin4.val hg) (by decide)
  · rw [z2Fin4_smul_gen_1] at hg
    exact absurd (congrArg Z2Fin4.val hg) (by decide)

private lemma z2Fin4_orbit_1_eq_2 :
    MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) =
      MulAction.orbit (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin4) :=
  (MulAction.orbit_eq_iff.mpr ⟨z2Gen, z2Fin4_smul_gen_1⟩).symm

private def z2Fin4EndEquiv :
    EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4 ≃ Bool × Z2Fin4 × Bool where
  toFun f := (decide (f ⟨0⟩ = ⟨3⟩), f ⟨1⟩, decide (f ⟨3⟩ = ⟨3⟩))
  invFun p :=
    EquivariantEnd.mk
      (fun x ↦ match x.val with
        | 0 => if p.1 then ⟨3⟩ else ⟨0⟩
        | 1 => p.2.1
        | 2 => z2Gen • p.2.1
        | 3 => if p.2.2 then ⟨3⟩ else ⟨0⟩)
      (fun g x ↦ by
        rcases z2_cases g with rfl | rfl
        · rw [one_smul, one_smul]
        · have hgen2 : z2Gen • (z2Gen • p.2.1) = p.2.1 := by
            rw [← mul_smul]
            exact one_smul _ _
          rcases z2Fin4_cases x with rfl | rfl | rfl | rfl
          · rw [z2Fin4_smul_gen_0]
            cases p.1
            · exact z2Fin4_smul_gen_0.symm
            · exact z2Fin4_smul_gen_3.symm
          · rw [z2Fin4_smul_gen_1]
          · rw [z2Fin4_smul_gen_2]
            exact hgen2.symm
          · rw [z2Fin4_smul_gen_3]
            cases p.2.2
            · exact z2Fin4_smul_gen_0.symm
            · exact z2Fin4_smul_gen_3.symm)
  left_inv f := by
    apply EquivariantEnd.ext
    intro x
    have hfix0 : z2Gen • f ⟨0⟩ = f ⟨0⟩ := by
      rw [← f.map_smul, z2Fin4_smul_gen_0]
    have hfix3 : z2Gen • f ⟨3⟩ = f ⟨3⟩ := by
      rw [← f.map_smul, z2Fin4_smul_gen_3]
    rcases z2Fin4_cases x with rfl | rfl | rfl | rfl
    · dsimp only
      rw [EquivariantEnd.mk_apply]
      rcases z2Fin4_cases (f ⟨0⟩) with h0 | h0 | h0 | h0
      · rw [h0]
        rfl
      · rw [h0, z2Fin4_smul_gen_1] at hfix0
        exact absurd (congrArg Z2Fin4.val hfix0) (by decide)
      · rw [h0, z2Fin4_smul_gen_2] at hfix0
        exact absurd (congrArg Z2Fin4.val hfix0) (by decide)
      · rw [h0]
        rfl
    · rfl
    · dsimp only
      rw [EquivariantEnd.mk_apply]
      change z2Gen • f ⟨1⟩ = f ⟨2⟩
      rw [← f.map_smul, z2Fin4_smul_gen_1]
    · dsimp only
      rw [EquivariantEnd.mk_apply]
      rcases z2Fin4_cases (f ⟨3⟩) with h3 | h3 | h3 | h3
      · rw [h3]
        rfl
      · rw [h3, z2Fin4_smul_gen_1] at hfix3
        exact absurd (congrArg Z2Fin4.val hfix3) (by decide)
      · rw [h3, z2Fin4_smul_gen_2] at hfix3
        exact absurd (congrArg Z2Fin4.val hfix3) (by decide)
      · rw [h3]
        rfl
  right_inv p := by
    rcases p with ⟨b0, y1, b3⟩
    ext1
    · cases b0 <;> rfl
    · ext1
      · rfl
      · cases b3 <;> rfl

/-- The monoid of `Multiplicative (ZMod 2)`-equivariant endomorphisms of `Z2Fin4` has
cardinality `16`. -/
theorem card_equivariantEnd_z2Fin4 :
    Fintype.card (EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4) = 16 := by
  rw [Fintype.card_congr z2Fin4EndEquiv]
  decide

/-- Explicit `Multiplicative (ZMod 2)`-equivariant endomorphisms on `Z2Fin4` with equal ranges
that are not `Semigroup.GreenR`-related. -/
theorem example2_same_range_not_greenR :
    ∃ f g : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4,
      Set.range f = Set.range g ∧ ¬ Semigroup.GreenR f g := by
  let f : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4 :=
    EquivariantEnd.mk (fun x ↦ if x.val = 3 then ⟨3⟩ else ⟨0⟩) (fun k x ↦ by
      rcases z2_cases k with rfl | rfl
      · rw [one_smul, one_smul]
      · rcases z2Fin4_cases x with rfl | rfl | rfl | rfl
        · rw [z2Fin4_smul_gen_0]
          exact z2Fin4_smul_gen_0.symm
        · rw [z2Fin4_smul_gen_1]
          exact z2Fin4_smul_gen_0.symm
        · rw [z2Fin4_smul_gen_2]
          exact z2Fin4_smul_gen_0.symm
        · rw [z2Fin4_smul_gen_3]
          exact z2Fin4_smul_gen_3.symm)
  let g : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4 :=
    EquivariantEnd.mk (fun x ↦ if x.val = 1 ∨ x.val = 2 then ⟨3⟩ else ⟨0⟩) (fun k x ↦ by
      rcases z2_cases k with rfl | rfl
      · rw [one_smul, one_smul]
      · rcases z2Fin4_cases x with rfl | rfl | rfl | rfl
        · rw [z2Fin4_smul_gen_0]
          exact z2Fin4_smul_gen_0.symm
        · rw [z2Fin4_smul_gen_1]
          exact z2Fin4_smul_gen_3.symm
        · rw [z2Fin4_smul_gen_2]
          exact z2Fin4_smul_gen_3.symm
        · rw [z2Fin4_smul_gen_3]
          exact z2Fin4_smul_gen_0.symm)
  refine ⟨f, g, ?_, ?_⟩
  · ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      rcases z2Fin4_cases x with rfl | rfl | rfl | rfl
      · exact ⟨⟨0⟩, rfl⟩
      · exact ⟨⟨0⟩, rfl⟩
      · exact ⟨⟨0⟩, rfl⟩
      · exact ⟨⟨1⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      rcases z2Fin4_cases x with rfl | rfl | rfl | rfl
      · exact ⟨⟨0⟩, rfl⟩
      · exact ⟨⟨3⟩, rfl⟩
      · exact ⟨⟨3⟩, rfl⟩
      · exact ⟨⟨0⟩, rfl⟩
  · intro hR
    obtain ⟨⟨u, hu⟩, _⟩ := EquivariantEnd.greenR_iff.mp hR
    have hgu : g (u ⟨3⟩) = ⟨3⟩ := by
      rw [← EquivariantEnd.mul_apply, hu]
      rfl
    have hfix : z2Gen • u ⟨3⟩ = u ⟨3⟩ := by
      rw [← u.map_smul, z2Fin4_smul_gen_3]
    rcases z2Fin4_cases (u ⟨3⟩) with h | h | h | h
    · rw [h] at hgu
      exact absurd (congrArg Z2Fin4.val hgu) (by decide)
    · rw [h, z2Fin4_smul_gen_1] at hfix
      exact absurd (congrArg Z2Fin4.val hfix) (by decide)
    · rw [h, z2Fin4_smul_gen_2] at hfix
      exact absurd (congrArg Z2Fin4.val hfix) (by decide)
    · rw [h] at hgu
      exact absurd (congrArg Z2Fin4.val hgu) (by decide)

/-- On `Z2Fin4`, the fixing elementary collapsings `[1 ↦ 0]` and `[1 ↦ 3]` have the same
collapsing type `(⊥, [⊤]_{N_⊥})` yet are not `Semigroup.GreenL`-related. -/
theorem example3_same_type_not_greenL :
    ∃ (h10 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin4))
      (h13 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨3⟩ : Z2Fin4)),
      IsFixingElementaryCollapsing (elemTrans h10) ∧
      IsFixingElementaryCollapsing (elemTrans h13) ∧
      IsElementaryCollapsing (elemTrans h10) ⊥ ⊤ ∧
      IsElementaryCollapsing (elemTrans h13) ⊥ ⊤ ∧
      ¬ Semigroup.GreenL (elemTrans h10) (elemTrans h13) := by
  have h10 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_1, z2Fin4_stab_0]
    exact bot_le
  have h13 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨3⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_1, z2Fin4_stab_3]
    exact bot_le
  refine ⟨h10, h13,
    isFixingElementaryCollapsing_elemTrans h10 z2Fin4_orbit_1_ne_0,
    isFixingElementaryCollapsing_elemTrans h13 z2Fin4_orbit_1_ne_3,
    ?_, ?_, ?_⟩
  · refine ⟨⟨1⟩, ⟨0⟩, ?_⟩
    have hw := isElementaryCollapsingWitness_elemTrans h10 z2Fin4_orbit_1_ne_0
    rw [z2Fin4_stab_1, z2Fin4_stab_0] at hw
    exact hw
  · refine ⟨⟨1⟩, ⟨3⟩, ?_⟩
    have hw := isElementaryCollapsingWitness_elemTrans h13 z2Fin4_orbit_1_ne_3
    rw [z2Fin4_stab_1, z2Fin4_stab_3] at hw
    exact hw
  · intro hL
    have hker := greenL_iff_mapKernel_eq.mp hL
    have h0_not : (⟨0⟩ : Z2Fin4) ∉
        MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) :=
      fun h ↦ z2Fin4_orbit_1_ne_0 (MulAction.orbit_eq_iff.mpr h).symm
    have hmem : ((⟨1⟩ : Z2Fin4), (⟨0⟩ : Z2Fin4)) ∈ mapKernel (elemTrans h10) := by
      rw [mem_mapKernel_iff, elemTrans_apply_self, elemTrans_apply_of_not_mem h10 h0_not]
    rw [hker, mem_mapKernel_iff, elemTrans_apply_self,
      elemTrans_apply_of_not_mem h13 h0_not] at hmem
    exact absurd (congrArg Z2Fin4.val hmem) (by decide)

/-- On `Z2Fin4`, the transformation `(3000)` is an elementary collapsing of type
`(⊥, [⊤]_{N_⊥})` that is not a fixing elementary collapsing. -/
theorem example14_nonfixing_isElementaryCollapsing :
    ∃ τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4,
      τ ⟨0⟩ = ⟨3⟩ ∧ τ ⟨1⟩ = ⟨0⟩ ∧ τ ⟨2⟩ = ⟨0⟩ ∧ τ ⟨3⟩ = ⟨0⟩ ∧
      IsElementaryCollapsing τ ⊥ ⊤ ∧ ¬ IsFixingElementaryCollapsing τ := by
  let τFun : Z2Fin4 → Z2Fin4 := fun x ↦ if x.val = 0 then ⟨3⟩ else ⟨0⟩
  let τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4 :=
    EquivariantEnd.mk τFun (fun g x ↦ by
      rcases z2_cases g with rfl | rfl
      · rw [one_smul, one_smul]
      · rcases z2Fin4_cases x with rfl | rfl | rfl | rfl
        · rw [z2Fin4_smul_gen_0]
          exact z2Fin4_smul_gen_3.symm
        · rw [z2Fin4_smul_gen_1]
          exact z2Fin4_smul_gen_0.symm
        · rw [z2Fin4_smul_gen_2]
          exact z2Fin4_smul_gen_0.symm
        · rw [z2Fin4_smul_gen_3]
          exact z2Fin4_smul_gen_0.symm)
  have hτ1 : τ ⟨1⟩ = ⟨0⟩ := rfl
  refine ⟨τ, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨⟨1⟩, ⟨3⟩,
      { orbit_ne := z2Fin4_orbit_1_ne_3
        stabilizer_eq := z2Fin4_stab_1
        nConj_target := by rw [hτ1, z2Fin4_stab_0, z2Fin4_stab_3]
        nConj_type := by rw [hτ1, z2Fin4_stab_0]
        ker_eq := ?_ }⟩
    ext ⟨a, b⟩
    rw [mem_mapKernel_iff, mem_collapsingKernel_iff]
    constructor
    · intro hab
      rcases z2Fin4_cases a with rfl | rfl | rfl | rfl <;>
        rcases z2Fin4_cases b with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨1, z2Gen, by rw [z2Fin4_stab_3]; trivial,
          Or.inl (Prod.ext (one_smul _ _).symm z2Fin4_smul_gen_1.symm)⟩
      · exact Or.inl (Or.inr ⟨1, Or.inl (Prod.ext (one_smul _ _).symm (one_smul _ _).symm)⟩)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact Or.inr ⟨z2Gen, 1, by rw [z2Fin4_stab_3]; trivial,
          Or.inl (Prod.ext z2Fin4_smul_gen_1.symm (one_smul _ _).symm)⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨z2Gen,
          Or.inl (Prod.ext z2Fin4_smul_gen_1.symm z2Fin4_smul_gen_3.symm)⟩)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact Or.inl (Or.inr ⟨1, Or.inr (Prod.ext (one_smul _ _).symm (one_smul _ _).symm)⟩)
      · exact Or.inl (Or.inr ⟨z2Gen,
          Or.inr (Prod.ext z2Fin4_smul_gen_3.symm z2Fin4_smul_gen_1.symm)⟩)
      · exact Or.inl (Or.inl rfl)
    · rintro ((hab | ⟨g, hab | hab⟩) | ⟨g, h, _, hab | hab⟩)
      · exact congrArg τ hab
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
        rcases z2_cases g with rfl | rfl <;> simp [τ, τFun, z2Fin4_smul_gen_1, z2Fin4_smul_gen_3]
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
        rcases z2_cases g with rfl | rfl <;> simp [τ, τFun, z2Fin4_smul_gen_1, z2Fin4_smul_gen_3]
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
        rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
          simp [τ, τFun, z2Fin4_smul_gen_1]
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
        rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
          simp [τ, τFun, z2Fin4_smul_gen_1]
  · rintro hfix
    obtain ⟨x', y', hxy', horb', heq⟩ := exists_eq_elemTrans_of_isFixingElementaryCollapsing hfix
    have hy' : τ y' = y' := by
      rw [heq, elemTrans_apply_of_not_mem hxy' (fun h ↦ horb' (MulAction.orbit_eq_iff.mpr h).symm)]
    rcases z2Fin4_cases y' with rfl | rfl | rfl | rfl <;>
      exact absurd (congrArg Z2Fin4.val hy') (by decide)

end Z2Fin4AndExamples

section Z2Fin5AndExample4

/-- Five-element `Multiplicative (ZMod 2)`-set with two swapped orbits `{0, 1}` and `{2, 3}`
and fixed point `4`. -/
structure Z2Fin5 where
  /-- Underlying coordinate in `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

/-- Extensionality for `Z2Fin5`. -/
@[ext]
theorem Z2Fin5.ext {x y : Z2Fin5} (h : x.val = y.val) : x = y :=
  congrArg Z2Fin5.mk h

/-- Equivalence between `Z2Fin5` and `Fin 5`. -/
def z2Fin5EquivFin5 : Z2Fin5 ≃ Fin 5 where
  toFun := Z2Fin5.val
  invFun := Z2Fin5.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `Z2Fin5`. -/
instance : Fintype Z2Fin5 :=
  Fintype.ofEquiv (Fin 5) z2Fin5EquivFin5.symm

/-- Scalar action of `Multiplicative (ZMod 2)` on `Z2Fin5` swapping `0 ↔ 1`, `2 ↔ 3`, and fixing
`4`. -/
instance : SMul (Multiplicative (ZMod 2)) Z2Fin5 where
  smul g x :=
    ⟨if (Multiplicative.toAdd g).val = 0 then x.val
      else if x.val = 0 then 1 else if x.val = 1 then 0
      else if x.val = 2 then 3 else if x.val = 3 then 2 else 4⟩

/-- `MulAction (Multiplicative (ZMod 2)) Z2Fin5` swapping `0 ↔ 1`, `2 ↔ 3`, and fixing `4`. -/
instance : MulAction (Multiplicative (ZMod 2)) Z2Fin5 where
  one_smul x := by
    rcases x with ⟨v⟩
    fin_cases v <;> rfl
  mul_smul g h x := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
      rcases x with ⟨v⟩ <;> fin_cases v <;> decide

private lemma z2Fin5_cases (x : Z2Fin5) :
    x = ⟨0⟩ ∨ x = ⟨1⟩ ∨ x = ⟨2⟩ ∨ x = ⟨3⟩ ∨ x = ⟨4⟩ := by
  have h : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases h x.val with h0 | h1 | h2 | h3 | h4
  · exact Or.inl (Z2Fin5.ext h0)
  · exact Or.inr (Or.inl (Z2Fin5.ext h1))
  · exact Or.inr (Or.inr (Or.inl (Z2Fin5.ext h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Z2Fin5.ext h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Z2Fin5.ext h4))))

private lemma z2Fin5_smul_gen_0 : z2Gen • (⟨0⟩ : Z2Fin5) = ⟨1⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (0 : Fin 5)
    else if (0 : Fin 5).val = 0 then 1 else if (0 : Fin 5).val = 1 then 0
    else if (0 : Fin 5).val = 2 then 3 else if (0 : Fin 5).val = 3 then 2 else 4⟩ : Z2Fin5) =
    ⟨1⟩
  decide

private lemma z2Fin5_smul_gen_1 : z2Gen • (⟨1⟩ : Z2Fin5) = ⟨0⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (1 : Fin 5)
    else if (1 : Fin 5).val = 0 then 1 else if (1 : Fin 5).val = 1 then 0
    else if (1 : Fin 5).val = 2 then 3 else if (1 : Fin 5).val = 3 then 2 else 4⟩ : Z2Fin5) =
    ⟨0⟩
  decide

private lemma z2Fin5_smul_gen_2 : z2Gen • (⟨2⟩ : Z2Fin5) = ⟨3⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (2 : Fin 5)
    else if (2 : Fin 5).val = 0 then 1 else if (2 : Fin 5).val = 1 then 0
    else if (2 : Fin 5).val = 2 then 3 else if (2 : Fin 5).val = 3 then 2 else 4⟩ : Z2Fin5) =
    ⟨3⟩
  decide

private lemma z2Fin5_smul_gen_3 : z2Gen • (⟨3⟩ : Z2Fin5) = ⟨2⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (3 : Fin 5)
    else if (3 : Fin 5).val = 0 then 1 else if (3 : Fin 5).val = 1 then 0
    else if (3 : Fin 5).val = 2 then 3 else if (3 : Fin 5).val = 3 then 2 else 4⟩ : Z2Fin5) =
    ⟨2⟩
  decide

private lemma z2Fin5_smul_gen_4 : z2Gen • (⟨4⟩ : Z2Fin5) = ⟨4⟩ := by
  change (⟨if (Multiplicative.toAdd z2Gen).val = 0 then (4 : Fin 5)
    else if (4 : Fin 5).val = 0 then 1 else if (4 : Fin 5).val = 1 then 0
    else if (4 : Fin 5).val = 2 then 3 else if (4 : Fin 5).val = 3 then 2 else 4⟩ : Z2Fin5) =
    ⟨4⟩
  decide

private lemma z2Fin5_stab_4 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨4⟩ : Z2Fin5) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  rw [MulAction.mem_stabilizer_iff]
  rcases z2_cases g with rfl | rfl
  · exact one_smul _ _
  · exact z2Fin5_smul_gen_4

private lemma z2Fin5_stab_0 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin5) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  rcases z2_cases g with rfl | rfl
  · rfl
  · rw [z2Fin5_smul_gen_0] at hg
    exact absurd (congrArg Z2Fin5.val hg) (by decide)

private lemma z2Fin5_stab_1 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin5) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  rcases z2_cases g with rfl | rfl
  · rfl
  · rw [z2Fin5_smul_gen_1] at hg
    exact absurd (congrArg Z2Fin5.val hg) (by decide)

private lemma z2Fin5_stab_2 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin5) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  rcases z2_cases g with rfl | rfl
  · rfl
  · rw [z2Fin5_smul_gen_2] at hg
    exact absurd (congrArg Z2Fin5.val hg) (by decide)

private lemma z2Fin5_stab_3 :
    MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨3⟩ : Z2Fin5) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  rcases z2_cases g with rfl | rfl
  · rfl
  · rw [z2Fin5_smul_gen_3] at hg
    exact absurd (congrArg Z2Fin5.val hg) (by decide)

private lemma z2Fin5_orbit_1_ne_4 :
    MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin5) ≠
      MulAction.orbit (Multiplicative (ZMod 2)) (⟨4⟩ : Z2Fin5) := by
  intro h
  have hmem : (⟨4⟩ : Z2Fin5) ∈ MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin5) := by
    rw [h]
    exact MulAction.mem_orbit_self _
  obtain ⟨g, hg⟩ := hmem
  dsimp only at hg
  rcases z2_cases g with rfl | rfl
  · rw [one_smul] at hg
    exact absurd (congrArg Z2Fin5.val hg) (by decide)
  · rw [z2Fin5_smul_gen_1] at hg
    exact absurd (congrArg Z2Fin5.val hg) (by decide)

private lemma z2Fin5_not_mem_orbit_0 {v : Fin 5} (hv : v = 2 ∨ v = 3 ∨ v = 4) :
    (⟨v⟩ : Z2Fin5) ∉ MulAction.orbit (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin5) := by
  rintro ⟨g, hg⟩
  dsimp only at hg
  rcases z2_cases g with rfl | rfl
  · rw [one_smul] at hg
    have hval := congrArg Z2Fin5.val hg
    rcases hv with rfl | rfl | rfl <;> cases hval
  · rw [z2Fin5_smul_gen_0] at hg
    have hval := congrArg Z2Fin5.val hg
    rcases hv with rfl | rfl | rfl <;> cases hval

private lemma z2Fin5_not_mem_orbit_2 {v : Fin 5} (hv : v = 0 ∨ v = 1 ∨ v = 4) :
    (⟨v⟩ : Z2Fin5) ∉ MulAction.orbit (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin5) := by
  rintro ⟨g, hg⟩
  dsimp only at hg
  rcases z2_cases g with rfl | rfl
  · rw [one_smul] at hg
    have hval := congrArg Z2Fin5.val hg
    rcases hv with rfl | rfl | rfl <;> cases hval
  · rw [z2Fin5_smul_gen_2] at hg
    have hval := congrArg Z2Fin5.val hg
    rcases hv with rfl | rfl | rfl <;> cases hval

private lemma z2Fin5_range_compl_0
    (τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5)
    (hvals : ∀ x : Z2Fin5, (τ x).val = 2 ∨ (τ x).val = 3 ∨ (τ x).val = 4)
    (h2 : (⟨2⟩ : Z2Fin5) ∈ Set.range τ)
    (h3 : (⟨3⟩ : Z2Fin5) ∈ Set.range τ)
    (h4 : (⟨4⟩ : Z2Fin5) ∈ Set.range τ) :
    Set.range τ = (MulAction.orbit (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin5))ᶜ := by
  ext y
  simp only [Set.mem_range, Set.mem_compl_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact z2Fin5_not_mem_orbit_0 (hvals x)
  · intro hy
    rcases z2Fin5_cases y with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hy ⟨1, one_smul _ _⟩)
    · exact False.elim (hy ⟨z2Gen, z2Fin5_smul_gen_0⟩)
    · exact h2
    · exact h3
    · exact h4

private lemma z2Fin5_range_compl_2
    (τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5)
    (hvals : ∀ x : Z2Fin5, (τ x).val = 0 ∨ (τ x).val = 1 ∨ (τ x).val = 4)
    (h0 : (⟨0⟩ : Z2Fin5) ∈ Set.range τ)
    (h1 : (⟨1⟩ : Z2Fin5) ∈ Set.range τ)
    (h4 : (⟨4⟩ : Z2Fin5) ∈ Set.range τ) :
    Set.range τ = (MulAction.orbit (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin5))ᶜ := by
  ext y
  simp only [Set.mem_range, Set.mem_compl_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact z2Fin5_not_mem_orbit_2 (hvals x)
  · intro hy
    rcases z2Fin5_cases y with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact False.elim (hy ⟨1, one_smul _ _⟩)
    · exact False.elim (hy ⟨z2Gen, z2Fin5_smul_gen_2⟩)
    · exact h4

private lemma z2Fin5_not_greenH_fixing
    (τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5)
    (miss c₁ c₂ : Z2Fin5)
    (hrange : Set.range τ = (MulAction.orbit (Multiplicative (ZMod 2)) miss)ᶜ)
    (hc₁ : c₁ ∉ MulAction.orbit (Multiplicative (ZMod 2)) miss)
    (hc₂ : c₂ ∉ MulAction.orbit (Multiplicative (ZMod 2)) miss)
    (hne : c₁ ≠ c₂) (heq : τ c₁ = τ c₂) :
    ∀ η : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
      IsFixingElementaryCollapsing η → ¬ Semigroup.GreenH τ η := by
  intro η hη hH
  obtain ⟨x, y, hxy, horb, rfl⟩ := exists_eq_elemTrans_of_isFixingElementaryCollapsing hη
  obtain ⟨hL, hR⟩ := EquivariantEnd.greenH_iff.mp hH
  have hrange_eq := range_eq_of_greenR hR
  rw [hrange, range_elemTrans_of_orbit_ne hxy horb] at hrange_eq
  have hx_mem : x ∈ MulAction.orbit (Multiplicative (ZMod 2)) miss := by
    by_contra hnot
    have hnot' : x ∉ (MulAction.orbit (Multiplicative (ZMod 2)) x)ᶜ :=
      fun h ↦ h (MulAction.mem_orbit_self x)
    rw [← hrange_eq] at hnot'
    exact hnot' hnot
  have horb_eq : MulAction.orbit (Multiplicative (ZMod 2)) x =
      MulAction.orbit (Multiplicative (ZMod 2)) miss := MulAction.orbit_eq_iff.mpr hx_mem
  have hc₁' : c₁ ∉ MulAction.orbit (Multiplicative (ZMod 2)) x := by rwa [horb_eq]
  have hc₂' : c₂ ∉ MulAction.orbit (Multiplicative (ZMod 2)) x := by rwa [horb_eq]
  have hker : (c₁, c₂) ∈ mapKernel (elemTrans hxy) := by
    rw [← greenL_iff_mapKernel_eq.mp hL, mem_mapKernel_iff]
    exact heq
  rw [mem_mapKernel_iff, elemTrans_apply_of_not_mem hxy hc₁',
    elemTrans_apply_of_not_mem hxy hc₂'] at hker
  exact hne hker

/-- On `Z2Fin5`, the transformation `(23444)` is an elementary collapsing that is not
`Semigroup.GreenH`-related to any fixing elementary collapsing. -/
theorem example4_not_greenH_fixing :
    ∃ τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
      τ ⟨0⟩ = ⟨2⟩ ∧ τ ⟨1⟩ = ⟨3⟩ ∧ τ ⟨2⟩ = ⟨4⟩ ∧ τ ⟨3⟩ = ⟨4⟩ ∧ τ ⟨4⟩ = ⟨4⟩ ∧
      IsSomeElementaryCollapsing τ ∧
      ∀ η : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
        IsFixingElementaryCollapsing η → ¬ Semigroup.GreenH τ η := by
  let τFun : Z2Fin5 → Z2Fin5 := fun x ↦ match x.val with
    | 0 => ⟨2⟩
    | 1 => ⟨3⟩
    | _ => ⟨4⟩
  let τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5 :=
    EquivariantEnd.mk τFun (fun g x ↦ by
      rcases z2_cases g with rfl | rfl
      · rw [one_smul, one_smul]
      · rcases z2Fin5_cases x with rfl | rfl | rfl | rfl | rfl
        · rw [z2Fin5_smul_gen_0]; exact z2Fin5_smul_gen_2.symm
        · rw [z2Fin5_smul_gen_1]; exact z2Fin5_smul_gen_3.symm
        · rw [z2Fin5_smul_gen_2]; exact z2Fin5_smul_gen_4.symm
        · rw [z2Fin5_smul_gen_3]; exact z2Fin5_smul_gen_4.symm
        · rw [z2Fin5_smul_gen_4]; exact z2Fin5_smul_gen_4.symm)
  have hrange : Set.range τ = (MulAction.orbit (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin5))ᶜ :=
    z2Fin5_range_compl_0 τ (fun x ↦ by
      rcases z2Fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> simp [τ, τFun])
      ⟨⟨0⟩, rfl⟩ ⟨⟨1⟩, rfl⟩ ⟨⟨2⟩, rfl⟩
  refine ⟨τ, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [isSomeElementaryCollapsing_iff]
    refine ⟨⟨2⟩, ⟨0⟩, ?_, hrange, ?_⟩
    · intro a ha b hb hab
      rcases z2Fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases z2Fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | rfl
        | exact False.elim (ha ⟨1, one_smul _ _⟩)
        | exact False.elim (ha ⟨z2Gen, z2Fin5_smul_gen_2⟩)
        | exact False.elim (hb ⟨1, one_smul _ _⟩)
        | exact False.elim (hb ⟨z2Gen, z2Fin5_smul_gen_2⟩)
        | (dsimp only [τ, τFun] at hab; exact absurd (congrArg Z2Fin5.val hab) (by decide))
    · rw [z2Fin5_stab_2, z2Fin5_stab_0]
  · exact z2Fin5_not_greenH_fixing τ ⟨0⟩ ⟨2⟩ ⟨4⟩ hrange
      (z2Fin5_not_mem_orbit_0 (Or.inl rfl)) (z2Fin5_not_mem_orbit_0 (Or.inr (Or.inr rfl)))
      (by decide) rfl

/-- On `Z2Fin5`, the transformation `(32444)` is an elementary collapsing that is not
`Semigroup.GreenH`-related to any fixing elementary collapsing. -/
theorem example4_32444_not_greenH_fixing :
    ∃ τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
      τ ⟨0⟩ = ⟨3⟩ ∧ τ ⟨1⟩ = ⟨2⟩ ∧ τ ⟨2⟩ = ⟨4⟩ ∧ τ ⟨3⟩ = ⟨4⟩ ∧ τ ⟨4⟩ = ⟨4⟩ ∧
      IsSomeElementaryCollapsing τ ∧
      ∀ η : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
        IsFixingElementaryCollapsing η → ¬ Semigroup.GreenH τ η := by
  let τFun : Z2Fin5 → Z2Fin5 := fun x ↦ match x.val with
    | 0 => ⟨3⟩
    | 1 => ⟨2⟩
    | _ => ⟨4⟩
  let τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5 :=
    EquivariantEnd.mk τFun (fun g x ↦ by
      rcases z2_cases g with rfl | rfl
      · rw [one_smul, one_smul]
      · rcases z2Fin5_cases x with rfl | rfl | rfl | rfl | rfl
        · rw [z2Fin5_smul_gen_0]; exact z2Fin5_smul_gen_3.symm
        · rw [z2Fin5_smul_gen_1]; exact z2Fin5_smul_gen_2.symm
        · rw [z2Fin5_smul_gen_2]; exact z2Fin5_smul_gen_4.symm
        · rw [z2Fin5_smul_gen_3]; exact z2Fin5_smul_gen_4.symm
        · rw [z2Fin5_smul_gen_4]; exact z2Fin5_smul_gen_4.symm)
  have hrange : Set.range τ = (MulAction.orbit (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin5))ᶜ :=
    z2Fin5_range_compl_0 τ (fun x ↦ by
      rcases z2Fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> simp [τ, τFun])
      ⟨⟨1⟩, rfl⟩ ⟨⟨0⟩, rfl⟩ ⟨⟨2⟩, rfl⟩
  refine ⟨τ, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [isSomeElementaryCollapsing_iff]
    refine ⟨⟨2⟩, ⟨0⟩, ?_, hrange, ?_⟩
    · intro a ha b hb hab
      rcases z2Fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases z2Fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | rfl
        | exact False.elim (ha ⟨1, one_smul _ _⟩)
        | exact False.elim (ha ⟨z2Gen, z2Fin5_smul_gen_2⟩)
        | exact False.elim (hb ⟨1, one_smul _ _⟩)
        | exact False.elim (hb ⟨z2Gen, z2Fin5_smul_gen_2⟩)
        | (dsimp only [τ, τFun] at hab; exact absurd (congrArg Z2Fin5.val hab) (by decide))
    · rw [z2Fin5_stab_2, z2Fin5_stab_0]
  · exact z2Fin5_not_greenH_fixing τ ⟨0⟩ ⟨2⟩ ⟨4⟩ hrange
      (z2Fin5_not_mem_orbit_0 (Or.inl rfl)) (z2Fin5_not_mem_orbit_0 (Or.inr (Or.inr rfl)))
      (by decide) rfl

/-- On `Z2Fin5`, the transformation `(44014)` is an elementary collapsing that is not
`Semigroup.GreenH`-related to any fixing elementary collapsing. -/
theorem example4_44014_not_greenH_fixing :
    ∃ τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
      τ ⟨0⟩ = ⟨4⟩ ∧ τ ⟨1⟩ = ⟨4⟩ ∧ τ ⟨2⟩ = ⟨0⟩ ∧ τ ⟨3⟩ = ⟨1⟩ ∧ τ ⟨4⟩ = ⟨4⟩ ∧
      IsSomeElementaryCollapsing τ ∧
      ∀ η : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
        IsFixingElementaryCollapsing η → ¬ Semigroup.GreenH τ η := by
  let τFun : Z2Fin5 → Z2Fin5 := fun x ↦ match x.val with
    | 2 => ⟨0⟩
    | 3 => ⟨1⟩
    | _ => ⟨4⟩
  let τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5 :=
    EquivariantEnd.mk τFun (fun g x ↦ by
      rcases z2_cases g with rfl | rfl
      · rw [one_smul, one_smul]
      · rcases z2Fin5_cases x with rfl | rfl | rfl | rfl | rfl
        · rw [z2Fin5_smul_gen_0]; exact z2Fin5_smul_gen_4.symm
        · rw [z2Fin5_smul_gen_1]; exact z2Fin5_smul_gen_4.symm
        · rw [z2Fin5_smul_gen_2]; exact z2Fin5_smul_gen_0.symm
        · rw [z2Fin5_smul_gen_3]; exact z2Fin5_smul_gen_1.symm
        · rw [z2Fin5_smul_gen_4]; exact z2Fin5_smul_gen_4.symm)
  have hrange : Set.range τ = (MulAction.orbit (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin5))ᶜ :=
    z2Fin5_range_compl_2 τ (fun x ↦ by
      rcases z2Fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> simp [τ, τFun])
      ⟨⟨2⟩, rfl⟩ ⟨⟨3⟩, rfl⟩ ⟨⟨0⟩, rfl⟩
  refine ⟨τ, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [isSomeElementaryCollapsing_iff]
    refine ⟨⟨0⟩, ⟨2⟩, ?_, hrange, ?_⟩
    · intro a ha b hb hab
      rcases z2Fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases z2Fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | rfl
        | exact False.elim (ha ⟨1, one_smul _ _⟩)
        | exact False.elim (ha ⟨z2Gen, z2Fin5_smul_gen_0⟩)
        | exact False.elim (hb ⟨1, one_smul _ _⟩)
        | exact False.elim (hb ⟨z2Gen, z2Fin5_smul_gen_0⟩)
        | (dsimp only [τ, τFun] at hab; exact absurd (congrArg Z2Fin5.val hab) (by decide))
    · rw [z2Fin5_stab_0, z2Fin5_stab_2]
  · exact z2Fin5_not_greenH_fixing τ ⟨2⟩ ⟨0⟩ ⟨4⟩ hrange
      (z2Fin5_not_mem_orbit_2 (Or.inl rfl)) (z2Fin5_not_mem_orbit_2 (Or.inr (Or.inr rfl)))
      (by decide) rfl

/-- On `Z2Fin5`, the transformation `(44104)` is an elementary collapsing that is not
`Semigroup.GreenH`-related to any fixing elementary collapsing. -/
theorem example4_44104_not_greenH_fixing :
    ∃ τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
      τ ⟨0⟩ = ⟨4⟩ ∧ τ ⟨1⟩ = ⟨4⟩ ∧ τ ⟨2⟩ = ⟨1⟩ ∧ τ ⟨3⟩ = ⟨0⟩ ∧ τ ⟨4⟩ = ⟨4⟩ ∧
      IsSomeElementaryCollapsing τ ∧
      ∀ η : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5,
        IsFixingElementaryCollapsing η → ¬ Semigroup.GreenH τ η := by
  let τFun : Z2Fin5 → Z2Fin5 := fun x ↦ match x.val with
    | 2 => ⟨1⟩
    | 3 => ⟨0⟩
    | _ => ⟨4⟩
  let τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5 :=
    EquivariantEnd.mk τFun (fun g x ↦ by
      rcases z2_cases g with rfl | rfl
      · rw [one_smul, one_smul]
      · rcases z2Fin5_cases x with rfl | rfl | rfl | rfl | rfl
        · rw [z2Fin5_smul_gen_0]; exact z2Fin5_smul_gen_4.symm
        · rw [z2Fin5_smul_gen_1]; exact z2Fin5_smul_gen_4.symm
        · rw [z2Fin5_smul_gen_2]; exact z2Fin5_smul_gen_1.symm
        · rw [z2Fin5_smul_gen_3]; exact z2Fin5_smul_gen_0.symm
        · rw [z2Fin5_smul_gen_4]; exact z2Fin5_smul_gen_4.symm)
  have hrange : Set.range τ = (MulAction.orbit (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin5))ᶜ :=
    z2Fin5_range_compl_2 τ (fun x ↦ by
      rcases z2Fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> simp [τ, τFun])
      ⟨⟨3⟩, rfl⟩ ⟨⟨2⟩, rfl⟩ ⟨⟨0⟩, rfl⟩
  refine ⟨τ, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [isSomeElementaryCollapsing_iff]
    refine ⟨⟨0⟩, ⟨2⟩, ?_, hrange, ?_⟩
    · intro a ha b hb hab
      rcases z2Fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases z2Fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | rfl
        | exact False.elim (ha ⟨1, one_smul _ _⟩)
        | exact False.elim (ha ⟨z2Gen, z2Fin5_smul_gen_0⟩)
        | exact False.elim (hb ⟨1, one_smul _ _⟩)
        | exact False.elim (hb ⟨z2Gen, z2Fin5_smul_gen_0⟩)
        | (dsimp only [τ, τFun] at hab; exact absurd (congrArg Z2Fin5.val hab) (by decide))
    · rw [z2Fin5_stab_0, z2Fin5_stab_2]
  · exact z2Fin5_not_greenH_fixing τ ⟨2⟩ ⟨0⟩ ⟨4⟩ hrange
      (z2Fin5_not_mem_orbit_2 (Or.inl rfl)) (z2Fin5_not_mem_orbit_2 (Or.inr (Or.inr rfl)))
      (by decide) rfl

end Z2Fin5AndExample4

section SourceErrataCounterexamples

/-- Trivial `Unit` action on `Fin 3`. -/
scoped instance instMulActionUnitFin3 : MulAction Unit (Fin 3) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  exact h x

private lemma unit_fin3_stab (x : Fin 3) : MulAction.stabilizer Unit x = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro ⟨⟩
  rfl

private lemma unit_fin3_orbit_ne {x y : Fin 3} (hne : x ≠ y) :
    MulAction.orbit Unit x ≠ MulAction.orbit Unit y := by
  intro h
  have hmem : y ∈ MulAction.orbit Unit x := by
    rw [h]
    exact MulAction.mem_orbit_self y
  obtain ⟨⟨⟩, hy⟩ := hmem
  dsimp only at hy
  exact hne hy

/-- Counterexample showing that complement injectivity and complement-orbit range at `x` do
not imply `IsElementaryCollapsing` or `IsElementaryCollapsingWitness` for arbitrary `y`. -/
theorem counterexample_resulto_importante_free_y :
    ∃ (τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin5) (x y : Z2Fin5),
      Set.InjOn τ (MulAction.orbit (Multiplicative (ZMod 2)) x)ᶜ ∧
      (∃ z : Z2Fin5,
        Set.range τ = (MulAction.orbit (Multiplicative (ZMod 2)) z)ᶜ ∧
        MulAction.stabilizer (Multiplicative (ZMod 2)) x =
          MulAction.stabilizer (Multiplicative (ZMod 2)) z) ∧
      ¬ IsElementaryCollapsing τ
        (MulAction.stabilizer (Multiplicative (ZMod 2)) x)
        (MulAction.stabilizer (Multiplicative (ZMod 2)) y) ∧
      ¬ IsElementaryCollapsingWitness τ
        (MulAction.stabilizer (Multiplicative (ZMod 2)) x)
        (MulAction.stabilizer (Multiplicative (ZMod 2)) y) x y := by
  have h14 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin5) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨4⟩ : Z2Fin5) := by
    rw [z2Fin5_stab_1, z2Fin5_stab_4]
    exact bot_le
  let τ := elemTrans h14
  have h2_not : (⟨2⟩ : Z2Fin5) ∉ MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin5) := by
    rintro ⟨g, hg⟩
    dsimp only at hg
    rcases z2_cases g with rfl | rfl
    · rw [one_smul] at hg
      exact absurd (congrArg Z2Fin5.val hg) (by decide)
    · rw [z2Fin5_smul_gen_1] at hg
      exact absurd (congrArg Z2Fin5.val hg) (by decide)
  have h3_not : (⟨3⟩ : Z2Fin5) ∉ MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin5) := by
    rintro ⟨g, hg⟩
    dsimp only at hg
    rcases z2_cases g with rfl | rfl
    · rw [one_smul] at hg
      exact absurd (congrArg Z2Fin5.val hg) (by decide)
    · rw [z2Fin5_smul_gen_1] at hg
      exact absurd (congrArg Z2Fin5.val hg) (by decide)
  have h4_not : (⟨4⟩ : Z2Fin5) ∉ MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin5) :=
    fun h ↦ z2Fin5_orbit_1_ne_4 (MulAction.orbit_eq_iff.mpr h).symm
  have hτ0 : τ ⟨0⟩ = ⟨4⟩ := by
    have hmem : (⟨0⟩ : Z2Fin5) = z2Gen • (⟨1⟩ : Z2Fin5) := z2Fin5_smul_gen_1.symm
    rw [hmem, elemTrans_apply_smul, z2Fin5_smul_gen_4]
  have hτ1 : τ ⟨1⟩ = ⟨4⟩ := elemTrans_apply_self h14
  have hτ2 : τ ⟨2⟩ = ⟨2⟩ := elemTrans_apply_of_not_mem h14 h2_not
  have hτ3 : τ ⟨3⟩ = ⟨3⟩ := elemTrans_apply_of_not_mem h14 h3_not
  have hτ4 : τ ⟨4⟩ = ⟨4⟩ := elemTrans_apply_of_not_mem h14 h4_not
  have hnot_ec : ¬ IsElementaryCollapsing τ
      (MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin5))
      (MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin5)) := by
    rintro ⟨x', y', hw⟩
    have htype := hw.nConj_type
    rw [z2Fin5_stab_2, z2Fin5_stab_1,
      z2_nConj_eq_iff _ (Subgroup.one_mem _)] at htype
    have happly := hw.apply_eq
    have horb := hw.orbit_ne
    rcases z2Fin5_cases x' with rfl | rfl | rfl | rfl | rfl
    · rw [hτ0, z2Fin5_stab_4] at htype
      exact z2_bot_ne_top htype.symm
    · rw [hτ1, z2Fin5_stab_4] at htype
      exact z2_bot_ne_top htype.symm
    · rw [hτ2] at happly
      rcases z2Fin5_cases y' with rfl | rfl | rfl | rfl | rfl
      · rw [hτ0] at happly
        exact absurd (congrArg Z2Fin5.val happly) (by decide)
      · rw [hτ1] at happly
        exact absurd (congrArg Z2Fin5.val happly) (by decide)
      · exact horb rfl
      · rw [hτ3] at happly
        exact absurd (congrArg Z2Fin5.val happly) (by decide)
      · rw [hτ4] at happly
        exact absurd (congrArg Z2Fin5.val happly) (by decide)
    · rw [hτ3] at happly
      rcases z2Fin5_cases y' with rfl | rfl | rfl | rfl | rfl
      · rw [hτ0] at happly
        exact absurd (congrArg Z2Fin5.val happly) (by decide)
      · rw [hτ1] at happly
        exact absurd (congrArg Z2Fin5.val happly) (by decide)
      · rw [hτ2] at happly
        exact absurd (congrArg Z2Fin5.val happly) (by decide)
      · exact horb rfl
      · rw [hτ4] at happly
        exact absurd (congrArg Z2Fin5.val happly) (by decide)
    · rw [hτ4, z2Fin5_stab_4] at htype
      exact z2_bot_ne_top htype.symm
  refine ⟨τ, ⟨1⟩, ⟨2⟩, ?_, ⟨⟨1⟩, range_elemTrans_of_orbit_ne h14 z2Fin5_orbit_1_ne_4, rfl⟩,
    hnot_ec, fun hw ↦ hnot_ec ⟨⟨1⟩, ⟨2⟩, hw⟩⟩
  intro a ha b hb hab
  rwa [elemTrans_apply_of_not_mem h14 ha, elemTrans_apply_of_not_mem h14 hb] at hab

/-- Counterexample on `Fin 3` with trivial `Unit` action showing that even with `y`
existentially quantified, `IsElementaryCollapsing τ (stabilizer G x) (stabilizer G y)` does not
imply `Set.InjOn τ (orbit G x)ᶜ` when `X` has another orbit with the same stabilizer. -/
theorem counterexample_resulto_importante_existential_y :
    ∃ (τ : EquivariantEnd Unit (Fin 3)) (x : Fin 3),
      (∃ y : Fin 3, IsElementaryCollapsing τ
        (MulAction.stabilizer Unit x) (MulAction.stabilizer Unit y)) ∧
      ¬ Set.InjOn τ (MulAction.orbit Unit x)ᶜ := by
  let τFun : Fin 3 → Fin 3 := fun i ↦ match i with
    | 0 => 2
    | 1 => 2
    | 2 => 0
  let τ : EquivariantEnd Unit (Fin 3) := EquivariantEnd.mk τFun (fun _ _ ↦ rfl)
  refine ⟨τ, (2 : Fin 3), ⟨(1 : Fin 3), (0 : Fin 3), (1 : Fin 3), ?_⟩, ?_⟩
  · refine ⟨unit_fin3_orbit_ne (by decide), ?_, ?_, ?_, ?_⟩
    · simp only [unit_fin3_stab]
    · simp only [unit_fin3_stab]
    · simp only [unit_fin3_stab]
    · ext ⟨a, b⟩
      rw [mem_mapKernel_iff, mem_collapsingKernel_iff]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl
      all_goals
        simp [τ, τFun]
  · intro hinj
    have h0 : (0 : Fin 3) ∈ (MulAction.orbit Unit (2 : Fin 3))ᶜ := by
      rintro ⟨⟨⟩, h⟩
      cases h
    have h1 : (1 : Fin 3) ∈ (MulAction.orbit Unit (2 : Fin 3))ᶜ := by
      rintro ⟨⟨⟩, h⟩
      cases h
    exact absurd (hinj h0 h1 rfl) (by decide)

/-- Counterexample on `Z2Fin4` showing `[x ↦ y'] * [x ↦ y] ≠ [x ↦ y]` when `x ≠ y` and
`orbit G x = orbit G y`. -/
theorem counterexample_elemTrans_mul_elemTrans :
    ∃ (x y y' : Z2Fin4)
      (hxy : MulAction.stabilizer (Multiplicative (ZMod 2)) x ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) y)
      (hxy' : MulAction.stabilizer (Multiplicative (ZMod 2)) x ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) y'),
      x ≠ y ∧
      MulAction.orbit (Multiplicative (ZMod 2)) x =
        MulAction.orbit (Multiplicative (ZMod 2)) y ∧
      elemTrans hxy' * elemTrans hxy ≠ elemTrans hxy := by
  have h12 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_1, z2Fin4_stab_2]
  have h10 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_1, z2Fin4_stab_0]
    exact bot_le
  refine ⟨⟨1⟩, ⟨2⟩, ⟨0⟩, h12, h10, by decide, z2Fin4_orbit_1_eq_2, ?_⟩
  intro heq
  have h1 := DFunLike.congr_fun heq (⟨1⟩ : Z2Fin4)
  rw [EquivariantEnd.mul_apply, elemTrans_apply_self] at h1
  have h2 : (⟨2⟩ : Z2Fin4) = z2Gen • (⟨1⟩ : Z2Fin4) := z2Fin4_smul_gen_1.symm
  rw [h2, elemTrans_apply_smul, z2Fin4_smul_gen_0] at h1
  exact absurd (congrArg Z2Fin4.val h1) (by decide)

/-- Counterexample on `Z2Fin4` showing `[x ↦ y] * [y ↦ x] ≠ [x ↦ y]` when `x ≠ y` and
`orbit G x = orbit G y`. -/
theorem counterexample_elemTrans_mul_symm :
    ∃ (x y : Z2Fin4)
      (hxy : MulAction.stabilizer (Multiplicative (ZMod 2)) x ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) y)
      (hyx : MulAction.stabilizer (Multiplicative (ZMod 2)) y ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) x),
      x ≠ y ∧
      MulAction.orbit (Multiplicative (ZMod 2)) x =
        MulAction.orbit (Multiplicative (ZMod 2)) y ∧
      elemTrans hxy * elemTrans hyx ≠ elemTrans hxy := by
  have h12 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_1, z2Fin4_stab_2]
  have h21 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_2, z2Fin4_stab_1]
  refine ⟨⟨1⟩, ⟨2⟩, h12, h21, by decide, z2Fin4_orbit_1_eq_2, ?_⟩
  intro heq
  have h1 := DFunLike.congr_fun heq (⟨1⟩ : Z2Fin4)
  rw [elemTrans_mul_symm_of_orbit_eq h12 h21 z2Fin4_orbit_1_eq_2,
    EquivariantEnd.one_apply, elemTrans_apply_self] at h1
  exact absurd (congrArg Z2Fin4.val h1) (by decide)

/-- Counterexample on `Fin 3` with trivial `Unit` action showing `η * [x ↦ y] ≠ η` even when
`η` is a fixing elementary collapsing of type
`(stabilizer G x, [stabilizer G y]_{N_{G_x}})`. -/
theorem counterexample_mul_elemTrans_type :
    ∃ (η : EquivariantEnd Unit (Fin 3)) (x y : Fin 3)
      (hxy : MulAction.stabilizer Unit x ≤ MulAction.stabilizer Unit y),
      IsFixingElementaryCollapsing η ∧
      IsElementaryCollapsing η (MulAction.stabilizer Unit x) (MulAction.stabilizer Unit y) ∧
      η * elemTrans hxy ≠ η := by
  have h02 : MulAction.stabilizer Unit (0 : Fin 3) ≤ MulAction.stabilizer Unit (2 : Fin 3) := by
    rw [unit_fin3_stab, unit_fin3_stab]
  have h01 : MulAction.stabilizer Unit (0 : Fin 3) ≤ MulAction.stabilizer Unit (1 : Fin 3) := by
    rw [unit_fin3_stab, unit_fin3_stab]
  let η : EquivariantEnd Unit (Fin 3) := elemTrans h02
  refine ⟨η, (0 : Fin 3), (1 : Fin 3), h01,
    isFixingElementaryCollapsing_elemTrans h02 (unit_fin3_orbit_ne (by decide)), ?_, ?_⟩
  · refine ⟨(0 : Fin 3), (2 : Fin 3), ?_⟩
    have hw := isElementaryCollapsingWitness_elemTrans h02 (unit_fin3_orbit_ne (by decide))
    rw [unit_fin3_stab, unit_fin3_stab] at hw ⊢
    exact hw
  · intro heq
    have h0 := DFunLike.congr_fun heq (0 : Fin 3)
    rw [EquivariantEnd.mul_apply, elemTrans_apply_self] at h0
    have h1_not : (1 : Fin 3) ∉ MulAction.orbit Unit (0 : Fin 3) := by
      rintro ⟨⟨⟩, h⟩
      cases h
    rw [elemTrans_apply_of_not_mem h02 h1_not, elemTrans_apply_self] at h0
    cases h0

/-- Counterexample on `Z2Fin4` showing `¬ Semigroup.GreenR [x ↦ y] [x ↦ y']` when
`orbit G x = orbit G y` and `orbit G x ≠ orbit G y'`. -/
theorem counterexample_greenR_elemTrans :
    ∃ (x y y' : Z2Fin4)
      (hxy : MulAction.stabilizer (Multiplicative (ZMod 2)) x ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) y)
      (hxy' : MulAction.stabilizer (Multiplicative (ZMod 2)) x ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) y'),
      MulAction.orbit (Multiplicative (ZMod 2)) x =
        MulAction.orbit (Multiplicative (ZMod 2)) y ∧
      MulAction.orbit (Multiplicative (ZMod 2)) x ≠
        MulAction.orbit (Multiplicative (ZMod 2)) y' ∧
      ¬ Semigroup.GreenR (elemTrans hxy) (elemTrans hxy') := by
  have h12 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨2⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_1, z2Fin4_stab_2]
  have h10 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_1, z2Fin4_stab_0]
    exact bot_le
  refine ⟨⟨1⟩, ⟨2⟩, ⟨0⟩, h12, h10, z2Fin4_orbit_1_eq_2, z2Fin4_orbit_1_ne_0, ?_⟩
  intro hR
  have hrange := range_eq_of_greenR hR
  have hmem : (⟨1⟩ : Z2Fin4) ∈ Set.range (elemTrans h12) := by
    refine ⟨⟨2⟩, ?_⟩
    have h2 : (⟨2⟩ : Z2Fin4) = z2Gen • (⟨1⟩ : Z2Fin4) := z2Fin4_smul_gen_1.symm
    calc
      elemTrans h12 ⟨2⟩ = elemTrans h12 (z2Gen • (⟨1⟩ : Z2Fin4)) := congrArg (elemTrans h12) h2
      _ = z2Gen • (⟨2⟩ : Z2Fin4) := elemTrans_apply_smul h12 z2Gen
      _ = ⟨1⟩ := z2Fin4_smul_gen_2
  rw [hrange, range_elemTrans_of_orbit_ne h10 z2Fin4_orbit_1_ne_0] at hmem
  exact hmem (MulAction.mem_orbit_self _)

/-- Counterexample on `Z2Fin4` showing that `τ` being `Semigroup.GreenR`-related to a fixing
elementary collapsing does not imply `τ` is an elementary collapsing of type
`(stabilizer G x, [stabilizer G y]_{N_{G_x}})` for arbitrary `x, y`. -/
theorem counterexample_el_chido :
    ∃ (τ : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4) (x y : Z2Fin4),
      (∃ η : EquivariantEnd (Multiplicative (ZMod 2)) Z2Fin4,
        IsFixingElementaryCollapsing η ∧ Semigroup.GreenR τ η) ∧
      ¬ (∃ y' : Z2Fin4, IsElementaryCollapsingWitness τ
        (MulAction.stabilizer (Multiplicative (ZMod 2)) x)
        (MulAction.stabilizer (Multiplicative (ZMod 2)) y') x y') ∧
      ¬ IsElementaryCollapsing τ
        (MulAction.stabilizer (Multiplicative (ZMod 2)) x)
        (MulAction.stabilizer (Multiplicative (ZMod 2)) y) := by
  have h10 : MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) ≤
      MulAction.stabilizer (Multiplicative (ZMod 2)) (⟨0⟩ : Z2Fin4) := by
    rw [z2Fin4_stab_1, z2Fin4_stab_0]
    exact bot_le
  let τ := elemTrans h10
  have h0_not : (⟨0⟩ : Z2Fin4) ∉ MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) :=
    fun h ↦ z2Fin4_orbit_1_ne_0 (MulAction.orbit_eq_iff.mpr h).symm
  have h3_not : (⟨3⟩ : Z2Fin4) ∉ MulAction.orbit (Multiplicative (ZMod 2)) (⟨1⟩ : Z2Fin4) :=
    fun h ↦ z2Fin4_orbit_1_ne_3 (MulAction.orbit_eq_iff.mpr h).symm
  have hτ0 : τ ⟨0⟩ = ⟨0⟩ := elemTrans_apply_of_not_mem h10 h0_not
  have hτ1 : τ ⟨1⟩ = ⟨0⟩ := elemTrans_apply_self h10
  have hτ2 : τ ⟨2⟩ = ⟨0⟩ := by
    rw [← z2Fin4_smul_gen_1, elemTrans_apply_smul, z2Fin4_smul_gen_0]
  have hτ3 : τ ⟨3⟩ = ⟨3⟩ := elemTrans_apply_of_not_mem h10 h3_not
  refine ⟨τ, ⟨0⟩, ⟨3⟩,
    ⟨τ, isFixingElementaryCollapsing_elemTrans h10 z2Fin4_orbit_1_ne_0, Semigroup.GreenR.refl τ⟩,
    ?_, ?_⟩
  · rintro ⟨y', hw⟩
    have htarg := hw.nConj_target
    rw [z2Fin4_stab_0, z2_nConj_eq_iff _ (Subgroup.one_mem _), hτ0, z2Fin4_stab_0] at htarg
    have happly := hw.apply_eq
    rw [hτ0] at happly
    rcases z2Fin4_cases y' with rfl | rfl | rfl | rfl
    · exact hw.orbit_ne rfl
    · rw [z2Fin4_stab_1] at htarg
      exact z2_bot_ne_top htarg
    · rw [z2Fin4_stab_2] at htarg
      exact z2_bot_ne_top htarg
    · rw [hτ3] at happly
      exact absurd (congrArg Z2Fin4.val happly) (by decide)
  · rintro ⟨x', y', hw⟩
    have hstx := hw.stabilizer_eq
    have hsty := hw.stabilizer_apply_eq.symm
    have htype := hw.nConj_type
    rw [z2Fin4_stab_0, z2Fin4_stab_3, z2_nConj_eq_iff _ (Subgroup.one_mem _)] at htype
    rw [z2Fin4_stab_0] at hstx
    rw [htype] at hsty
    have happly := hw.apply_eq
    have horb := hw.orbit_ne
    rcases z2Fin4_cases x' with rfl | rfl | rfl | rfl <;>
      rcases z2Fin4_cases y' with rfl | rfl | rfl | rfl
    all_goals
      try (rw [z2Fin4_stab_1] at hstx; exact z2_bot_ne_top hstx)
      try (rw [z2Fin4_stab_2] at hstx; exact z2_bot_ne_top hstx)
      try (rw [z2Fin4_stab_1] at hsty; exact z2_bot_ne_top hsty)
      try (rw [z2Fin4_stab_2] at hsty; exact z2_bot_ne_top hsty)
    · exact horb rfl
    · rw [hτ0, hτ3] at happly
      exact absurd (congrArg Z2Fin4.val happly) (by decide)
    · rw [hτ3, hτ0] at happly
      exact absurd (congrArg Z2Fin4.val happly) (by decide)
    · exact horb rfl

/-- Counterexample on `Fin 3` with trivial `Unit` action showing that for an elementary
collapsing `τ` with witness `(x, y)` and missed orbit `z`, one can have
`orbit G z = orbit G y` (so `[z ↦ y] = 1` is not a fixing elementary collapsing), whereas
`y' = τ x` satisfies `orbit G z ≠ orbit G (τ x)` and `[z ↦ τ x]` is a fixing elementary
collapsing `Semigroup.GreenR`-related to `τ`. -/
theorem counterexample_el_chido_proof_choice :
    ∃ (τ : EquivariantEnd Unit (Fin 3)) (x y z : Fin 3),
      IsElementaryCollapsingWitness τ
        (MulAction.stabilizer Unit x) (MulAction.stabilizer Unit y) x y ∧
      Set.range τ = (MulAction.orbit Unit z)ᶜ ∧
      MulAction.orbit Unit z = MulAction.orbit Unit y ∧
      (∀ hzy : MulAction.stabilizer Unit z ≤ MulAction.stabilizer Unit y,
        elemTrans hzy = 1 ∧ ¬ IsFixingElementaryCollapsing (elemTrans hzy)) ∧
      MulAction.orbit Unit z ≠ MulAction.orbit Unit (τ x) ∧
      ∃ hzτ : MulAction.stabilizer Unit z ≤ MulAction.stabilizer Unit (τ x),
        IsFixingElementaryCollapsing (elemTrans hzτ) ∧
        Semigroup.GreenR τ (elemTrans hzτ) := by
  let τFun : Fin 3 → Fin 3 := fun i ↦ match i with
    | 0 => 2
    | 1 => 2
    | 2 => 0
  let τ : EquivariantEnd Unit (Fin 3) := EquivariantEnd.mk τFun (fun _ _ ↦ rfl)
  have h0_not : (0 : Fin 3) ∉ MulAction.orbit Unit (1 : Fin 3) := by
    rintro ⟨⟨⟩, h⟩
    cases h
  have h2_not : (2 : Fin 3) ∉ MulAction.orbit Unit (1 : Fin 3) := by
    rintro ⟨⟨⟩, h⟩
    cases h
  refine ⟨τ, (0 : Fin 3), (1 : Fin 3), (1 : Fin 3), ?_, ?_, rfl, ?_,
    unit_fin3_orbit_ne (by decide), ?_⟩
  · refine ⟨unit_fin3_orbit_ne (by decide), ?_, ?_, ?_, ?_⟩
    · simp only [unit_fin3_stab]
    · simp only [unit_fin3_stab]
    · simp only [unit_fin3_stab]
    · ext ⟨a, b⟩
      rw [mem_mapKernel_iff, mem_collapsingKernel_iff]
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl
      all_goals
        simp [τ, τFun]
  · ext w
    simp only [Set.mem_range, Set.mem_compl_iff]
    constructor
    · rintro ⟨a, rfl⟩ ⟨⟨⟩, ha⟩
      rcases fin3_cases a with rfl | rfl | rfl <;> cases ha
    · intro hw
      rcases fin3_cases w with rfl | rfl | rfl
      · exact ⟨2, rfl⟩
      · exact False.elim (hw ⟨(), rfl⟩)
      · exact ⟨0, rfl⟩
  · intro hzy
    have heq1 : elemTrans hzy = 1 := by
      apply EquivariantEnd.ext
      intro a
      rw [EquivariantEnd.one_apply]
      rcases fin3_cases a with rfl | rfl | rfl
      · exact elemTrans_apply_of_not_mem hzy h0_not
      · exact elemTrans_apply_self hzy
      · exact elemTrans_apply_of_not_mem hzy h2_not
    refine ⟨heq1, ?_⟩
    rw [heq1]
    rintro ⟨H, K, x', y', hw, _⟩
    exact hw.orbit_ne (congrArg (MulAction.orbit Unit) hw.apply_eq)
  · have hzτ : MulAction.stabilizer Unit (1 : Fin 3) ≤
        MulAction.stabilizer Unit (τ (0 : Fin 3)) := by
      rw [unit_fin3_stab, unit_fin3_stab]
    refine ⟨hzτ, isFixingElementaryCollapsing_elemTrans hzτ (unit_fin3_orbit_ne (by decide)), ?_⟩
    rw [EquivariantEnd.greenR_iff]
    let m : EquivariantEnd Unit (Fin 3) :=
      EquivariantEnd.mk (fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 0) (fun _ _ ↦ rfl)
    refine ⟨⟨τ, ?_⟩, ⟨m, ?_⟩⟩
    · apply EquivariantEnd.ext
      intro a
      rw [EquivariantEnd.mul_apply]
      rcases fin3_cases a with rfl | rfl | rfl
      · exact elemTrans_apply_of_not_mem hzτ h2_not
      · exact elemTrans_apply_of_not_mem hzτ h2_not
      · exact elemTrans_apply_of_not_mem hzτ h0_not
    · apply EquivariantEnd.ext
      intro a
      rw [EquivariantEnd.mul_apply]
      rcases fin3_cases a with rfl | rfl | rfl
      · change τ (m 0) = elemTrans hzτ 0
        rw [elemTrans_apply_of_not_mem hzτ h0_not]
        rfl
      · change τ (m 1) = elemTrans hzτ 1
        rw [elemTrans_apply_self]
        rfl
      · change τ (m 2) = elemTrans hzτ 2
        rw [elemTrans_apply_of_not_mem hzτ h2_not]
        rfl

end SourceErrataCounterexamples

end Papers.arxiv_2503_14511
