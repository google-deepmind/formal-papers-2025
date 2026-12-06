module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Blom, Samuel A. Hokamp, Alejandro
   Jimenez, Jacob Laubacher, "Properties of reproducing kernel Hilbert spaces of a group
   action", arXiv:2504.10701, https://arxiv.org/abs/2504.10701. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10701.KernelProperties

/-!
# Relation Stabilizers and Their Normalizers

This module formalizes the second half of Section 3 (Definition 3.12 through Theorem 3.15) and
all of Section 4 (Proposition 4.1 through Theorem 4.8) of Blom, Hokamp, Jimenez, and Laubacher,
*Properties of reproducing kernel Hilbert spaces of a group action* (`arXiv:2504.10701`):

- Definition (`main.tex:369-375`): `relationStabilizer` (`ℰ(x) = {γ ∈ G | γ • x ~ x}`), shown to be
  a subgroup of `G` containing the classical stabilizer `MulAction.stabilizer G x`.
- Equivalence classes `kernelEquivClass` (`[x]`), repaired Lemma 3.13
  (`nontrivial_kernelEquivClass_iff_stabilizer_lt` and the free-action form
  `nontrivial_kernelEquivClass_iff_nontrivial_relationStabilizer`), Proposition 3.14
  (`nontrivial_kernelEquivClass_iff_forall`), and Theorem 3.15
  (`relationStabilizer_eq_of_kernelRel`).
- Proposition 4.1 (`conj_mem_relationStabilizer_of_le`,
  `commutator_left_mem_relationStabilizer_of_le`,
  `commutator_right_mem_relationStabilizer_of_le`): conjugation and commutators inherited from
  `ℰ(α • x) ≤ ℰ(x)`.
- Lemma 4.2 (`mem_relationStabilizer_iff_mem_smul`,
  `relationStabilizer_smul_eq`), Proposition 4.3 (`relationStabilizer_smul_le_iff`), Lemma 4.4
  (`mem_normalizer_relationStabilizer_iff_mem_smul`,
  `normalizer_relationStabilizer_smul_eq`), Proposition 4.5
  (`exists_conj_relationStabilizer`, `exists_conj_normalizer_relationStabilizer`), Corollary 4.6
  (`nonempty_mulEquiv_relationStabilizer`, `nonempty_mulEquiv_normalizer_relationStabilizer`),
  Lemma 4.7 (`relationStabilizer_smul_eq_iff_mem_normalizer`), and
  repaired Theorem 4.8 (`selfNormalizing_relationStabilizer_tfae`).

## Main declarations

- `Papers.arxiv_2504_10701.relationStabilizer`,
  `Papers.arxiv_2504_10701.stabilizer_le_relationStabilizer`: Section 3 relation stabilizer
  subgroup `ℰ(x) ≤ G`.
- `Papers.arxiv_2504_10701.kernelEquivClass`,
  `Papers.arxiv_2504_10701.nontrivial_kernelEquivClass_iff_stabilizer_lt`,
  `Papers.arxiv_2504_10701.nontrivial_kernelEquivClass_iff_nontrivial_relationStabilizer`:
  Section 3 Lemma 3.13.
- `Papers.arxiv_2504_10701.nontrivial_kernelEquivClass_iff_forall`: Section 3 Proposition 3.14.
- `Papers.arxiv_2504_10701.relationStabilizer_eq_of_kernelRel`: Section 3 Theorem 3.15.
- `Papers.arxiv_2504_10701.conj_mem_relationStabilizer_of_le`,
  `Papers.arxiv_2504_10701.commutator_left_mem_relationStabilizer_of_le`,
  `Papers.arxiv_2504_10701.commutator_right_mem_relationStabilizer_of_le`: Section 4
  Proposition 4.1.
- `Papers.arxiv_2504_10701.mem_relationStabilizer_iff_mem_smul`,
  `Papers.arxiv_2504_10701.relationStabilizer_smul_eq`: Section 4 Lemma 4.2.
- `Papers.arxiv_2504_10701.relationStabilizer_smul_le_iff`: Section 4 Proposition 4.3.
- `Papers.arxiv_2504_10701.mem_normalizer_relationStabilizer_iff_mem_smul`,
  `Papers.arxiv_2504_10701.normalizer_relationStabilizer_smul_eq`: Section 4 Lemma 4.4.
- `Papers.arxiv_2504_10701.exists_conj_relationStabilizer`,
  `Papers.arxiv_2504_10701.exists_conj_normalizer_relationStabilizer`: Section 4
  Proposition 4.5.
- `Papers.arxiv_2504_10701.nonempty_mulEquiv_relationStabilizer`,
  `Papers.arxiv_2504_10701.nonempty_mulEquiv_normalizer_relationStabilizer`: Section 4
  Corollary 4.6.
- `Papers.arxiv_2504_10701.relationStabilizer_smul_eq_iff_mem_normalizer`: Section 4 Lemma 4.7.
- `Papers.arxiv_2504_10701.selfNormalizing_relationStabilizer_tfae`: Section 4 Theorem 4.8.

## Source correspondence

`main.tex` (`arXiv:2504.10701`):
- Definition (`main.tex:369-375`): `relationStabilizer`, `mem_relationStabilizer_iff`,
  `stabilizer_le_relationStabilizer`.
- Lemma 3.13 (`main.tex:379-386`): `kernelEquivClass`,
  `nontrivial_kernelEquivClass_iff_stabilizer_lt`,
  `nontrivial_kernelEquivClass_iff_nontrivial_relationStabilizer`.
- Proposition 3.14 (`main.tex:388-403`):
  `nontrivial_kernelEquivClass_iff_forall`.
- Theorem 3.15 (`main.tex:409-418`): `relationStabilizer_eq_of_kernelRel`.
- Proposition 4.1 (`main.tex:430-452`): `conj_mem_relationStabilizer_of_le`,
  `commutator_left_mem_relationStabilizer_of_le`,
  `commutator_right_mem_relationStabilizer_of_le`.
- Lemma 4.2 (`main.tex:456-479`):
  `mem_relationStabilizer_iff_mem_smul`, `relationStabilizer_smul_eq`.
- Proposition 4.3 (`main.tex:483-493`): `relationStabilizer_smul_le_iff`.
- Lemma 4.4 (`main.tex:497-532`):
  `mem_normalizer_relationStabilizer_iff_mem_smul`, `normalizer_relationStabilizer_smul_eq`.
- Proposition 4.5 (`main.tex:536-555`):
  `exists_conj_relationStabilizer`, `exists_conj_normalizer_relationStabilizer`.
- Corollary 4.6 (`main.tex:557-566`): `nonempty_mulEquiv_relationStabilizer`,
  `nonempty_mulEquiv_normalizer_relationStabilizer`.
- Lemma 4.7 (`main.tex:570-577`):
  `relationStabilizer_smul_eq_iff_mem_normalizer`.
- Theorem 4.8 (`main.tex:581-595`):
  `selfNormalizing_relationStabilizer_tfae`.

## Formalization Notes

Two statements in `main.tex` omit or mis-scope hypotheses:
1. Lemma 3.13 (`main.tex:379-386`) states `|[x]| > 1 ↔ |ℰ(x)| > 1`, implicitly
   assuming in the converse proof (`α ≠ e → α • x ≠ x`) that the point stabilizer `Stab_G(x)` is
   trivial; without freeness, `|[x]| > 1` is equivalent to `Stab_G(x) < ℰ(x)` (proved in
   `nontrivial_kernelEquivClass_iff_stabilizer_lt`, with the original statement proved under
   `MulAction.stabilizer G x = ⊥` in
   `nontrivial_kernelEquivClass_iff_nontrivial_relationStabilizer`).
   Proposition 3.14 (`main.tex:388-403`) is proved unconditionally without
   freeness via `nontrivial_kernelEquivClass_iff_stabilizer_lt`.
2. Theorem 4.8 (`main.tex:581-595`) fixes `x, y ∈ X` outside the equivalence and
   writes `(a) If ℰ(x) = ℰ(y), then x ~ y`, while instantiating `(a)` at `(β • z, z)` in the proof
   of `(a) ⇒ (b)`. We formalise the repaired equivalence with universal quantification over
   `u, v` (or over `y` for fixed `x`) in `selfNormalizing_relationStabilizer_tfae`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2504_10701

open PaperLib.Analysis.ReproducingKernel

section RelationStabilizers

variable (G : Type*) (X : Type*)
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [TopologicalSpace X] [CompactSpace X] [Nonempty X]
variable [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
variable [MeasurableSpace X] [BorelSpace X]

/-- Section 3 Definition (`main.tex:369-375`): the relation stabilizer subgroup
`ℰ(x) = {γ ∈ G | γ • x ~ x}` of `x : X`. -/
@[nolint defsWithUnderscore]
def relationStabilizer (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) : Subgroup G where
  carrier := {γ : G | kernelRel G X H (γ • x) x}
  one_mem' := by
    change kernelRel G X H ((1 : G) • x) x
    rw [one_smul]
    exact (equivalence_kernelRel G X H).refl x
  mul_mem' {a b} ha hb := by
    change kernelRel G X H ((a * b) • x) x
    rw [mul_smul]
    have hab : kernelRel G X H (a • (b • x)) (a • x) :=
      (kernelRel_iff_forall_smul G X H hH (b • x) x).mp hb a
    exact (equivalence_kernelRel G X H).trans hab ha
  inv_mem' {a} ha := by
    change kernelRel G X H (a⁻¹ • x) x
    have hinv : kernelRel G X H (a⁻¹ • (a • x)) (a⁻¹ • x) :=
      (kernelRel_iff_forall_smul G X H hH (a • x) x).mp ha a⁻¹
    rw [inv_smul_smul] at hinv
    exact (equivalence_kernelRel G X H).symm hinv

@[simp]
theorem mem_relationStabilizer_iff (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) (γ : G) :
    γ ∈ relationStabilizer G X H hH x ↔ kernelRel G X H (γ • x) x :=
  Iff.rfl

/-- The classical point stabilizer `MulAction.stabilizer G x` is contained in `ℰ(x)`. -/
theorem stabilizer_le_relationStabilizer (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) :
    MulAction.stabilizer G x ≤ relationStabilizer G X H hH x := by
  intro γ hγ
  rw [mem_relationStabilizer_iff, MulAction.mem_stabilizer_iff.mp hγ]
  exact (equivalence_kernelRel G X H).refl x

/-- The equivalence class `[x] = {y ∈ X | x ~ y}` under `kernelRel` (`main.tex:377`). -/
@[nolint defsWithUnderscore]
def kernelEquivClass (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (x : X) : Set X :=
  {y : X | kernelRel G X H x y}

@[simp]
theorem mem_kernelEquivClass_iff (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (x y : X) :
    y ∈ kernelEquivClass G X H x ↔ kernelRel G X H x y :=
  Iff.rfl

theorem mem_kernelEquivClass_self (H : Submodule ℂ C(X, ℂ))
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (x : X) :
    x ∈ kernelEquivClass G X H x :=
  (equivalence_kernelRel G X H).refl x

/-- Repaired Section 3 Lemma 3.13 (`main.tex:379-386`):
`[x]` is nontrivial (`|[x]| > 1`) if and only if `Stab_G(x) < ℰ(x)`. -/
theorem nontrivial_kernelEquivClass_iff_stabilizer_lt (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) :
    (kernelEquivClass G X H x).Nontrivial ↔
      MulAction.stabilizer G x < relationStabilizer G X H hH x := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    have hex : ∃ y ∈ kernelEquivClass G X H x, y ≠ x := by
      by_cases hax : a = x
      · exact ⟨b, hb, fun hbx ↦ hab (hax.trans hbx.symm)⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨y, hy, hyx⟩ := hex
    obtain ⟨α, hαy⟩ := MulAction.exists_smul_eq G x y
    rw [lt_iff_le_and_ne]
    refine ⟨stabilizer_le_relationStabilizer G X H hH x, fun heq ↦ ?_⟩
    have hα_rel : α ∈ relationStabilizer G X H hH x := by
      rw [mem_relationStabilizer_iff, hαy]
      exact (equivalence_kernelRel G X H).symm hy
    rw [← heq, MulAction.mem_stabilizer_iff] at hα_rel
    exact hyx (hαy.symm.trans hα_rel)
  · intro hlt
    obtain ⟨α, hα_rel, hα_stab⟩ := IsConcreteLE.exists_of_lt hlt
    rw [MulAction.mem_stabilizer_iff] at hα_stab
    rw [mem_relationStabilizer_iff] at hα_rel
    refine ⟨x, mem_kernelEquivClass_self G X H x, α • x, ?_, Ne.symm hα_stab⟩
    exact (equivalence_kernelRel G X H).symm hα_rel

/-- Verbatim Section 3 Lemma 3.13 (`main.tex:379-386`) when `G` acts freely at
`x` (`MulAction.stabilizer G x = ⊥`): `|[x]| > 1 ↔ |ℰ(x)| > 1`. -/
theorem nontrivial_kernelEquivClass_iff_nontrivial_relationStabilizer (H : Submodule ℂ C(X, ℂ))
    [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X)
    (hfree : MulAction.stabilizer G x = ⊥) :
    (kernelEquivClass G X H x).Nontrivial ↔ Nontrivial (relationStabilizer G X H hH x) := by
  rw [nontrivial_kernelEquivClass_iff_stabilizer_lt G X H hH x, hfree, bot_lt_iff_ne_bot,
    Subgroup.nontrivial_iff_ne_bot]

/-- Section 3 Proposition 3.14 (`main.tex:388-403`):
`|[y]| > 1` if and only if `|[x]| > 1` for all `x ∈ X` (proved unconditionally without assuming
freeness). -/
theorem nontrivial_kernelEquivClass_iff_forall (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (y : X) :
    (kernelEquivClass G X H y).Nontrivial ↔
      ∀ x : X, (kernelEquivClass G X H x).Nontrivial := by
  constructor
  · intro hy x
    rw [nontrivial_kernelEquivClass_iff_stabilizer_lt G X H hH] at hy ⊢
    obtain ⟨β, hβ_rel, hβ_stab⟩ := IsConcreteLE.exists_of_lt hy
    rw [MulAction.mem_stabilizer_iff] at hβ_stab
    rw [mem_relationStabilizer_iff] at hβ_rel
    obtain ⟨α, hαx⟩ := MulAction.exists_smul_eq G x y
    have hαinv_y : α⁻¹ • y = x := by
      rw [← hαx, inv_smul_smul]
    rw [lt_iff_le_and_ne]
    refine ⟨stabilizer_le_relationStabilizer G X H hH x, fun heq ↦ ?_⟩
    have hconj_rel : α⁻¹ * β * α ∈ relationStabilizer G X H hH x := by
      rw [mem_relationStabilizer_iff, mul_smul, mul_smul, hαx]
      have h1 : kernelRel G X H (α⁻¹ • (β • y)) (α⁻¹ • y) :=
        (kernelRel_iff_forall_smul G X H hH (β • y) y).mp hβ_rel α⁻¹
      rwa [hαinv_y] at h1
    rw [← heq, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hαx] at hconj_rel
    have hfix : β • y = y := by
      calc
        β • y = α • (α⁻¹ • (β • y)) := (smul_inv_smul α (β • y)).symm
        _ = α • x := by rw [hconj_rel]
        _ = y := hαx
    exact hβ_stab hfix
  · intro hall
    exact hall y

/-- Section 3 Theorem 3.15 (`main.tex:409-418`):
if `x ~ y`, then `ℰ(x) = ℰ(y)`. -/
theorem relationStabilizer_eq_of_kernelRel (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) {x y : X} (hxy : kernelRel G X H x y) :
    relationStabilizer G X H hH x = relationStabilizer G X H hH y := by
  have hsub : ∀ u v : X, kernelRel G X H u v →
      relationStabilizer G X H hH u ≤ relationStabilizer G X H hH v := by
    intro u v huv β hβ
    rw [mem_relationStabilizer_iff] at hβ ⊢
    have hβuv : kernelRel G X H (β • v) (β • u) :=
      (equivalence_kernelRel G X H).symm ((kernelRel_iff_forall_smul G X H hH u v).mp huv β)
    exact (equivalence_kernelRel G X H).trans
      ((equivalence_kernelRel G X H).trans hβuv hβ) huv
  exact le_antisymm (hsub x y hxy) (hsub y x ((equivalence_kernelRel G X H).symm hxy))

/-- Section 4 Proposition 4.1(i) (`main.tex:430-443`):
if `ℰ(α • x) ≤ ℰ(x)` and `β ∈ ℰ(α • x)`, then `α * β * α⁻¹ ∈ ℰ(α • x)`. -/
theorem conj_mem_relationStabilizer_of_le (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) {x : X} {α β : G}
    (hle : relationStabilizer G X H hH (α • x) ≤ relationStabilizer G X H hH x)
    (hβ : β ∈ relationStabilizer G X H hH (α • x)) :
    α * β * α⁻¹ ∈ relationStabilizer G X H hH (α • x) := by
  have hβx : kernelRel G X H (β • x) x := hle hβ
  rw [mem_relationStabilizer_iff, mul_smul, mul_smul, inv_smul_smul]
  exact (kernelRel_iff_forall_smul G X H hH (β • x) x).mp hβx α

/-- Section 4 Proposition 4.1(ii) (`main.tex:430-446`):
if `ℰ(α • x) ≤ ℰ(x)` and `β ∈ ℰ(α • x)`, then `α * β * α⁻¹ * β⁻¹ ∈ ℰ(α • x)`. -/
theorem commutator_left_mem_relationStabilizer_of_le (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) {x : X} {α β : G}
    (hle : relationStabilizer G X H hH (α • x) ≤ relationStabilizer G X H hH x)
    (hβ : β ∈ relationStabilizer G X H hH (α • x)) :
    α * β * α⁻¹ * β⁻¹ ∈ relationStabilizer G X H hH (α • x) :=
  (relationStabilizer G X H hH (α • x)).mul_mem
    (conj_mem_relationStabilizer_of_le G X H hH hle hβ)
    ((relationStabilizer G X H hH (α • x)).inv_mem hβ)

/-- Section 4 Proposition 4.1(iii) (`main.tex:430-452`):
if `ℰ(α • x) ≤ ℰ(x)` and `β ∈ ℰ(α • x)`, then `β⁻¹ * α⁻¹ * β * α ∈ ℰ(x)`. -/
theorem commutator_right_mem_relationStabilizer_of_le (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) {x : X} {α β : G}
    (hle : relationStabilizer G X H hH (α • x) ≤ relationStabilizer G X H hH x)
    (hβ : β ∈ relationStabilizer G X H hH (α • x)) :
    β⁻¹ * α⁻¹ * β * α ∈ relationStabilizer G X H hH x := by
  have hβx : β ∈ relationStabilizer G X H hH x := hle hβ
  have hβinv_x : kernelRel G X H (β⁻¹ • x) x :=
    (relationStabilizer G X H hH x).inv_mem hβx
  rw [mem_relationStabilizer_iff] at hβ ⊢
  have h1 : kernelRel G X H ((β⁻¹ * α⁻¹) • (β • (α • x))) ((β⁻¹ * α⁻¹) • (α • x)) :=
    (kernelRel_iff_forall_smul G X H hH (β • (α • x)) (α • x)).mp hβ (β⁻¹ * α⁻¹)
  have h2 : ((β⁻¹ * α⁻¹) • (β • (α • x))) = (β⁻¹ * α⁻¹ * β * α) • x := by
    simp [mul_smul]
  have h3 : ((β⁻¹ * α⁻¹) • (α • x)) = β⁻¹ • x := by
    rw [mul_smul, inv_smul_smul]
  rw [h2, h3] at h1
  exact (equivalence_kernelRel G X H).trans h1 hβinv_x

/-- Section 4 Lemma 4.2(i) (`main.tex:456-467`):
`β ∈ ℰ(x)` if and only if `β ∈ ℰ(β • x)`. -/
theorem mem_relationStabilizer_iff_mem_smul (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) (β : G) :
    β ∈ relationStabilizer G X H hH x ↔ β ∈ relationStabilizer G X H hH (β • x) := by
  constructor
  · intro hβ
    rw [mem_relationStabilizer_iff] at hβ ⊢
    exact (kernelRel_iff_forall_smul G X H hH (β • x) x).mp hβ β
  · intro hβ
    rw [mem_relationStabilizer_iff] at hβ ⊢
    have h1 := (kernelRel_iff_forall_smul G X H hH (β • (β • x)) (β • x)).mp hβ β⁻¹
    rwa [inv_smul_smul, inv_smul_smul] at h1

/-- Membership characterization for `ℰ(β • x)`: `γ ∈ ℰ(β • x)` iff `β⁻¹ * γ * β ∈ ℰ(x)`. -/
theorem mem_relationStabilizer_smul_iff (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) (β γ : G) :
    γ ∈ relationStabilizer G X H hH (β • x) ↔
      β⁻¹ * γ * β ∈ relationStabilizer G X H hH x := by
  constructor
  · intro hγ
    rw [mem_relationStabilizer_iff] at hγ ⊢
    have h1 := (kernelRel_iff_forall_smul G X H hH (γ • (β • x)) (β • x)).mp hγ β⁻¹
    rwa [inv_smul_smul, ← mul_smul, ← mul_smul] at h1
  · intro hδ
    rw [mem_relationStabilizer_iff] at hδ ⊢
    have h1 := (kernelRel_iff_forall_smul G X H hH ((β⁻¹ * γ * β) • x) x).mp hδ β
    have h2 : β • ((β⁻¹ * γ * β) • x) = γ • (β • x) := by
      simp [mul_smul]
    rwa [h2] at h1

/-- Section 4 Lemma 4.2(ii) (`main.tex:460`):
`ℰ(β • x) = β ℰ(x) β⁻¹`. -/
theorem relationStabilizer_smul_eq (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) (β : G) :
    relationStabilizer G X H hH (β • x) =
      Subgroup.map (MulAut.conj β).toMonoidHom (relationStabilizer G X H hH x) := by
  ext γ
  rw [mem_relationStabilizer_smul_iff, Subgroup.mem_map]
  constructor
  · intro hδ
    refine ⟨β⁻¹ * γ * β, hδ, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨δ, hδ, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hδ

/-- Section 4 Proposition 4.3 (`main.tex:483-493`):
`ℰ(α • x) ≤ ℰ(x)` if and only if `ℰ(x) ≤ ℰ(α⁻¹ • x)`. -/
theorem relationStabilizer_smul_le_iff (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) (α : G) :
    relationStabilizer G X H hH (α • x) ≤ relationStabilizer G X H hH x ↔
      relationStabilizer G X H hH x ≤ relationStabilizer G X H hH (α⁻¹ • x) := by
  constructor
  · intro hle γ hγ
    rw [mem_relationStabilizer_smul_iff, inv_inv]
    have hconj : α * γ * α⁻¹ ∈ relationStabilizer G X H hH (α • x) := by
      rw [mem_relationStabilizer_smul_iff]
      simpa [mul_assoc] using hγ
    exact hle hconj
  · intro hle γ hγ
    rw [mem_relationStabilizer_smul_iff] at hγ
    have h1 := hle hγ
    rw [mem_relationStabilizer_smul_iff, inv_inv] at h1
    simpa [mul_assoc] using h1

/-- Membership characterization for `N_G(ℰ(x))`: `α ∈ N_G(ℰ(x))` iff `ℰ(α • x) = ℰ(x)`
(Section 4 Lemma 4.7, `main.tex:570-577`). -/
theorem relationStabilizer_smul_eq_iff_mem_normalizer (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) (α : G) :
    relationStabilizer G X H hH (α • x) = relationStabilizer G X H hH x ↔
      α ∈ Subgroup.normalizer (relationStabilizer G X H hH x) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro heq g
    have hmem : α * g * α⁻¹ ∈ relationStabilizer G X H hH (α • x) ↔
        g ∈ relationStabilizer G X H hH x := by
      rw [mem_relationStabilizer_smul_iff]
      simp [mul_assoc]
    rw [heq] at hmem
    exact hmem.symm
  · intro hnorm
    ext g
    rw [mem_relationStabilizer_smul_iff]
    constructor
    · intro h
      have h1 := (hnorm (α⁻¹ * g * α)).mp h
      simpa [mul_assoc] using h1
    · intro hg
      exact (hnorm (α⁻¹ * g * α)).mpr (by simpa [mul_assoc] using hg)

/-- Section 4 Lemma 4.4(i) (`main.tex:497-515`):
`β ∈ N_G(ℰ(x))` if and only if `β ∈ N_G(ℰ(β • x))`. -/
theorem mem_normalizer_relationStabilizer_iff_mem_smul (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) (β : G) :
    β ∈ Subgroup.normalizer (relationStabilizer G X H hH x) ↔
      β ∈ Subgroup.normalizer (relationStabilizer G X H hH (β • x)) := by
  rw [← relationStabilizer_smul_eq_iff_mem_normalizer G X H hH x β,
    ← relationStabilizer_smul_eq_iff_mem_normalizer G X H hH (β • x) β]
  constructor
  · intro h
    rw [relationStabilizer_smul_eq G X H hH (β • x) β, h,
      ← relationStabilizer_smul_eq G X H hH x β, h]
  · intro h
    have h1 := congr_arg (fun K : Subgroup G ↦
      Subgroup.map (MulAut.conj β⁻¹).toMonoidHom K) h
    have hmap : ∀ z : X,
        Subgroup.map (MulAut.conj β⁻¹).toMonoidHom (relationStabilizer G X H hH (β • z)) =
          relationStabilizer G X H hH z := by
      intro z
      ext g
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rw [mem_relationStabilizer_smul_iff] at hk
        simpa [MulAut.conj_apply] using hk
      · intro hg
        refine ⟨β * g * β⁻¹, ?_, by simp [mul_assoc]⟩
        rw [mem_relationStabilizer_smul_iff]
        simpa [mul_assoc] using hg
    rwa [hmap (β • x), hmap x] at h1

/-- Section 4 Lemma 4.4(ii) (`main.tex:501`):
`N_G(ℰ(β • x)) = β N_G(ℰ(x)) β⁻¹`. -/
theorem normalizer_relationStabilizer_smul_eq (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) (β : G) :
    Subgroup.normalizer (relationStabilizer G X H hH (β • x)) =
      Subgroup.map (MulAut.conj β).toMonoidHom
        (Subgroup.normalizer (relationStabilizer G X H hH x)) := by
  ext γ
  rw [← relationStabilizer_smul_eq_iff_mem_normalizer G X H hH (β • x) γ, Subgroup.mem_map]
  have hconj_eq : ∀ δ : G,
      relationStabilizer G X H hH ((β * δ * β⁻¹) • (β • x)) =
        Subgroup.map (MulAut.conj β).toMonoidHom (relationStabilizer G X H hH (δ • x)) := by
    intro δ
    have hsmul : (β * δ * β⁻¹) • (β • x) = β • (δ • x) := by
      simp [mul_smul]
    rw [hsmul, relationStabilizer_smul_eq G X H hH (δ • x) β]
  constructor
  · intro hγ
    refine ⟨β⁻¹ * γ * β, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    rw [← relationStabilizer_smul_eq_iff_mem_normalizer G X H hH x (β⁻¹ * γ * β)]
    have h1 := hconj_eq (β⁻¹ * γ * β)
    have hsimp : β * (β⁻¹ * γ * β) * β⁻¹ = γ := by simp [mul_assoc]
    rw [hsimp, hγ, relationStabilizer_smul_eq G X H hH x β] at h1
    exact Subgroup.map_injective (MulAut.conj β).injective h1.symm
  · rintro ⟨δ, hδ, rfl⟩
    rw [← relationStabilizer_smul_eq_iff_mem_normalizer G X H hH x δ] at hδ
    change relationStabilizer G X H hH ((β * δ * β⁻¹) • (β • x)) =
      relationStabilizer G X H hH (β • x)
    rw [hconj_eq δ, hδ, relationStabilizer_smul_eq G X H hH x β]

/-- Section 4 Proposition 4.5(i) (`main.tex:536-548`):
for any `x, y ∈ X`, `ℰ(x)` and `ℰ(y)` are conjugate subgroups of `G`. -/
theorem exists_conj_relationStabilizer (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    ∃ α : G,
      Subgroup.map (MulAut.conj α).toMonoidHom (relationStabilizer G X H hH x) =
        relationStabilizer G X H hH y := by
  obtain ⟨α, rfl⟩ := MulAction.exists_smul_eq G x y
  exact ⟨α, (relationStabilizer_smul_eq G X H hH x α).symm⟩

/-- Section 4 Proposition 4.5(ii) (`main.tex:536-555`):
for any `x, y ∈ X`, `N_G(ℰ(x))` and `N_G(ℰ(y))` are conjugate subgroups of `G`. -/
theorem exists_conj_normalizer_relationStabilizer (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    ∃ α : G,
      Subgroup.map (MulAut.conj α).toMonoidHom
        (Subgroup.normalizer (relationStabilizer G X H hH x)) =
        Subgroup.normalizer (relationStabilizer G X H hH y) := by
  obtain ⟨α, rfl⟩ := MulAction.exists_smul_eq G x y
  exact ⟨α, (normalizer_relationStabilizer_smul_eq G X H hH x α).symm⟩

/-- Section 4 Corollary 4.6(i) (`main.tex:557-566`): `ℰ(x) ≃* ℰ(y)` for all `x, y ∈ X`. -/
theorem nonempty_mulEquiv_relationStabilizer (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    Nonempty (relationStabilizer G X H hH x ≃* relationStabilizer G X H hH y) := by
  obtain ⟨α, hα⟩ := exists_conj_relationStabilizer G X H hH x y
  exact ⟨(Subgroup.equivMapOfInjective _ _ (MulAut.conj α).injective).trans
    (MulEquiv.subgroupCongr hα)⟩

/-- Section 4 Corollary 4.6(ii) (`main.tex:557-566`):
`N_G(ℰ(x)) ≃* N_G(ℰ(y))` for all `x, y ∈ X`. -/
theorem nonempty_mulEquiv_normalizer_relationStabilizer (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x y : X) :
    Nonempty (Subgroup.normalizer (relationStabilizer G X H hH x : Set G) ≃*
      Subgroup.normalizer (relationStabilizer G X H hH y : Set G)) := by
  obtain ⟨α, hα⟩ := exists_conj_normalizer_relationStabilizer G X H hH x y
  exact ⟨(Subgroup.equivMapOfInjective _ _ (MulAut.conj α).injective).trans
    (MulEquiv.subgroupCongr hα)⟩

/-- Repaired Section 4 Theorem 4.8 (`main.tex:581-595`):
equivalent characterizations of the converse of Theorem 3.15 (`ℰ(u) = ℰ(v) → u ~ v`) and
self-normalizing relation stabilizers (`N_G(ℰ(z)) = ℰ(z)`). -/
theorem selfNormalizing_relationStabilizer_tfae (H : Submodule ℂ C(X, ℂ)) [Nontrivial H]
    [IsClosed (H : Set C(X, ℂ))] [IsClosed (HSpace G X H : Set (Lp ℂ 2 (groupMeasure G X)))]
    (hH : IsActionInvariant G H) (x : X) :
    List.TFAE [
      ∀ u v : X, relationStabilizer G X H hH u = relationStabilizer G X H hH v →
        kernelRel G X H u v,
      ∀ y : X, relationStabilizer G X H hH x = relationStabilizer G X H hH y →
        kernelRel G X H x y,
      ∀ z : X, Subgroup.normalizer (relationStabilizer G X H hH z) =
        relationStabilizer G X H hH z,
      Subgroup.normalizer (relationStabilizer G X H hH x) =
        relationStabilizer G X H hH x
    ] := by
  tfae_have 1 → 2 := fun h y hy ↦ h x y hy
  tfae_have 2 → 4 := by
    intro h
    apply le_antisymm _ (fun _ hg ↦ Subgroup.le_normalizer hg)
    intro β hβ
    have heq : relationStabilizer G X H hH x = relationStabilizer G X H hH (β • x) :=
      ((relationStabilizer_smul_eq_iff_mem_normalizer G X H hH x β).mpr hβ).symm
    exact (equivalence_kernelRel G X H).symm (h (β • x) heq)
  tfae_have 4 → 3 := by
    intro hx z
    obtain ⟨αN, hαN⟩ := MulAction.exists_smul_eq G x z
    have hN : Subgroup.map (MulAut.conj αN).toMonoidHom
        (Subgroup.normalizer (relationStabilizer G X H hH x)) =
        Subgroup.normalizer (relationStabilizer G X H hH z) := by
      rw [← hαN, normalizer_relationStabilizer_smul_eq G X H hH x αN]
    have hE : Subgroup.map (MulAut.conj αN).toMonoidHom
        (relationStabilizer G X H hH x) =
        relationStabilizer G X H hH z := by
      rw [← hαN, relationStabilizer_smul_eq G X H hH x αN]
    rw [← hN, hx, hE]
  tfae_have 3 → 1 := by
    intro hz u v huv
    obtain ⟨α, rfl⟩ := MulAction.exists_smul_eq G u v
    have hα_norm : α ∈ Subgroup.normalizer (relationStabilizer G X H hH u) :=
      (relationStabilizer_smul_eq_iff_mem_normalizer G X H hH u α).mp huv.symm
    rw [hz u] at hα_norm
    exact (equivalence_kernelRel G X H).symm hα_norm
  tfae_finish

end RelationStabilizers

end Papers.arxiv_2504_10701
