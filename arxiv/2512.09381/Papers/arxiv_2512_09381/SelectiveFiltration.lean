module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames
public import Papers.arxiv_2512_09381.Semantics
public import Papers.arxiv_2512_09381.CanonicalModel
public import Papers.arxiv_2512_09381.SelectiveFiltrationSteps

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Selective Filtration Limit Frame, Truth Lemma, and Bounded Depth (`arXiv:2512.09381`)

Inner alternating `(LC)`/`(RC)` commutativity stages, outer stages, limit frame
`sfFrame A hA φ hφ`, Truth Lemma, skeleton poset and chain bounds, uniform depth bound $2^{2|S|+1}$,
and clean-cluster depth bound $2^{|S|+1}$ for $\mathbf{M}^+\mathbf{GrzB}$.

## Main declarations

- `sfInnerStageOf`, `sfInnerStage`, `sfStage`, `sfStageFrame`, `sfLimitStage`, `sfFrame`, `sfVal`:
  iterative selective filtration stages, limit 2-frame, and valuation.
- `sfStage_eq_lemma_lc`, `sfStage_eq_lemma_rc`, `sfStage_rmk`,
  `sfStage_isCountable_isMS4BFrame_antisymm`, `sfFrame_isCountable_isMS4BFrame_antisymm`,
  `sfFrame_truthLemma`, `sfFrame_not_validOnFrame`: stage/limit invariants and Truth Lemma.
- `sfFrame_skeleton_isPoset`, `sfFrame_skeleton_chain_le`, `sfFrame_cluster_chain_not_simS`,
  `sfFrame_cluster_chain_le`, `sfFrame_depthLe`, `sfFrame_isMGrzBFrame`,
  `sfFrame_isMGrzBFrame_depthLe`: skeleton poset, chain bounds, and depth $2^{2|S|+1}$.
- `sfFrame_hasCleanClusters_of_mplusgrzb`, `sfFrame_depthLe_mplusgrzb`,
  `sfFrame_isMPlusGrzBFrame_depthLe`: clean clusters and depth $2^{|S|+1}$ for
  $\mathbf{M}^+\mathbf{GrzB}$.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`
(`arXiv:2512.09381v4`):

- Section 4.2 (`\label{subsec2}`, lines 1178–2045):
  - Lemma 4.12: `sfStage_eq_lemma_lc`.
  - Lemma 4.15: `sfStage_eq_lemma_rc`.
  - Lemma 4.16: `sfStage_rmk`.
  - Lemma 4.17: `sfStage_isCountable_isMS4BFrame_antisymm`.
  - Lemma 4.18: `sfFrame_isCountable_isMS4BFrame_antisymm`.
  - Lemma 4.19: `sfFrame_truthLemma`, `sfFrame_not_validOnFrame`.
  - Skeleton poset (Definition 4.21, line 1918): `sfFrame_skeleton_isPoset`.
  - Lemma 4.22: `sfFrame_skeleton_chain_le`.
  - Lemma 4.23 (`\label{chain2}`, Claim 4.24 `\label{claim about sim}`):
    `sfFrame_cluster_chain_not_simS`, `sfFrame_cluster_chain_le`.
  - Theorem 4.25: `sfFrame_depthLe`, `sfFrame_isMGrzBFrame_depthLe`.
- Section 5 (`\label{fmp}`, line 2102): `sfFrame_hasCleanClusters_of_mplusgrzb`,
  `sfFrame_depthLe_mplusgrzb`, `sfFrame_isMPlusGrzBFrame_depthLe`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

/-! ### Inner Alternating Commutativity Stages, Outer Stages, Limit Frame, and Truth Lemma -/

section IterationAndTruthLemma

/-- Inner alternating `(LC)`/`(RC)` sequence starting from the $\exists$- and $\Diamond$-closure of
`base`: `j = 0` is $X^\Diamond$, odd `j` applies `(LC)`, and positive even `j` applies `(RC)`. -/
noncomputable def sfInnerStageOf (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (base : SFStage A) : ℕ → SFStage A
  | 0 => sfVertDiaStep A hA S (sfHorzDiaStep A S (sfExStep A hA S base))
  | j + 1 => if j % 2 = 0 then sfLCommStep A hA (sfInnerStageOf A hA S base j)
      else sfRCommStep A hA S (sfInnerStageOf A hA S base j)
/-- Definitional expansion of `sfInnerStageOf` at `0`. -/
lemma sfInnerStageOf_zero (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (base : SFStage A) : sfInnerStageOf A hA S base 0 =
      sfVertDiaStep A hA S (sfHorzDiaStep A S (sfExStep A hA S base)) := rfl
/-- Definitional expansion of `sfInnerStageOf` at `j + 1`. -/
lemma sfInnerStageOf_succ (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (S : Finset (Formula ℕ))
    (base : SFStage A) (j : ℕ) : sfInnerStageOf A hA S base (j + 1) =
      if j % 2 = 0 then sfLCommStep A hA (sfInnerStageOf A hA S base j)
      else sfRCommStep A hA S (sfInnerStageOf A hA S base j) := rfl

private lemma sfInnerStageOf_step_le (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (base : SFStage A) (j : ℕ) :
    (sfInnerStageOf A hA S base j).Le (sfInnerStageOf A hA S base (j + 1)) := by
  rw [sfInnerStageOf_succ]; split_ifs; exacts [sfLCommStep_le A hA _, sfRCommStep_le A hA S _]

private lemma base_le_sfInnerStageOf_zero (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (S : Finset (Formula ℕ)) (base : SFStage A) : base.Le (sfInnerStageOf A hA S base 0) :=
  SFStage.le_trans (sfExStep_le A hA S base)
    (SFStage.le_trans (sfHorzDiaStep_le A S _) (sfVertDiaStep_le A hA S _))

private lemma sfInnerStageOf_valid (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    {S : Finset (Formula ℕ)} (hS : Formula.IsSubformulaClosed S) {base : SFStage A}
    (hbase : base.Valid A S) : ∀ j : ℕ, (sfInnerStageOf A hA S base j).Valid A S
  | 0 => ((hbase.exStep hA hS).horzDiaStep hA hS).vertDiaStep hA hS
  | j + 1 => by
    rw [sfInnerStageOf_succ]; split_ifs
    · exact (sfInnerStageOf_valid A hA hS hbase j).lCommStep hA
    · exact (sfInnerStageOf_valid A hA hS hbase j).rCommStep hA

/-- Outer selective filtration stage `k`. -/
noncomputable def sfStage (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : ℕ → SFStage A
  | 0 => sfInitStage A hA φ hφ
  | k + 1 => SFStage.iUnion (sfInnerStageOf A hA φ.subformulas (sfStage A hA φ hφ k))
/-- Definitional expansion of `sfStage` at `0`. -/
lemma sfStage_zero (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : sfStage A hA φ hφ 0 = sfInitStage A hA φ hφ := rfl
/-- Definitional expansion of `sfStage` at `k + 1`. -/
lemma sfStage_succ (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) : sfStage A hA φ hφ (k + 1) =
      SFStage.iUnion (sfInnerStageOf A hA φ.subformulas (sfStage A hA φ hφ k)) := rfl

/-- Inner stage `j` during outer step `k + 1` of the selective filtration. -/
noncomputable def sfInnerStage (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k j : ℕ) : SFStage A :=
  sfInnerStageOf A hA φ.subformulas (sfStage A hA φ hφ k) j
/-- Definitional expansion of `sfInnerStage`. -/
lemma sfInnerStage_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k j : ℕ) :
    sfInnerStage A hA φ hφ k j = sfInnerStageOf A hA φ.subformulas (sfStage A hA φ hφ k) j := rfl

/-- Outer stage `k` embeds into outer stage `k + 1`. -/
theorem sfStage_step_le (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) : (sfStage A hA φ hφ k).Le (sfStage A hA φ hφ (k + 1)) :=
  SFStage.le_trans (base_le_sfInnerStageOf_zero A hA φ.subformulas _) (SFStage.le_iUnion _ 0)

/-- Every outer stage `sfStage ... k` is valid. -/
theorem sfStage_valid (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : ∀ k : ℕ, (sfStage A hA φ hφ k).Valid A φ.subformulas
  | 0 => sfInitStage_valid A hA φ hφ
  | k + 1 => SFStage.Valid.iUnion fun j ↦
      sfInnerStageOf_valid A hA (Formula.isSubformulaClosed_subformulas φ)
        (sfStage_valid A hA φ hφ k) j

/-- Every inner stage `sfInnerStage ... k j` is valid. -/
theorem sfInnerStage_valid (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k j : ℕ) : (sfInnerStage A hA φ hφ k j).Valid A φ.subformulas :=
  sfInnerStageOf_valid A hA (Formula.isSubformulaClosed_subformulas φ)
    (sfStage_valid A hA φ hφ k) j

/-- Equivalence and `Q`-soundness after any `(LC)` inner stage (`j = 2 * m + 1`). -/
theorem sfStage_eq_lemma_lc (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k m : ℕ) {u w : MaxConsistent A}
    (hu : u ∈ (sfInnerStage A hA φ hφ k (2 * m + 1)).pts)
    (hw : w ∈ (sfInnerStage A hA φ hφ k (2 * m + 1)).pts) :
    ((sfInnerStage A hA φ hφ k (2 * m + 1)).E u w ↔ canonicalE A u w) ∧
      ((sfInnerStage A hA φ hφ k (2 * m + 1)).R u w → canonicalQ A u w) :=
  ⟨⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hw, h⟩⟩,
   (sfInnerStage_valid A hA φ hφ k (2 * m + 1)).R_Q hA⟩

/-- Equivalence and `Q`-soundness after any `(RC)` inner stage (`j = 2 * m + 2`). -/
theorem sfStage_eq_lemma_rc (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k m : ℕ) {u w : MaxConsistent A}
    (hu : u ∈ (sfInnerStage A hA φ hφ k (2 * m + 2)).pts)
    (hw : w ∈ (sfInnerStage A hA φ hφ k (2 * m + 2)).pts) :
    ((sfInnerStage A hA φ hφ k (2 * m + 2)).E u w ↔ canonicalE A u w) ∧
      ((sfInnerStage A hA φ hφ k (2 * m + 2)).R u w → canonicalQ A u w) :=
  ⟨⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hw, h⟩⟩,
   (sfInnerStage_valid A hA φ hφ k (2 * m + 2)).R_Q hA⟩

/-- The 2-frame $\mathfrak{F}_k = (X_k, R_k, E_k)$ at outer stage `k`. -/
noncomputable def sfStageFrame (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) : TwoFrame.{0} :=
  (sfStage A hA φ hφ k).toTwoFrame (hS5_of_mgrzb hA)
/-- Definitional expansion of `sfStageFrame`. -/
lemma sfStageFrame_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) :
    sfStageFrame A hA φ hφ k = (sfStage A hA φ hφ k).toTwoFrame (hS5_of_mgrzb hA) := rfl

/-- Four-part relational characterization of the stage frame $\mathfrak{F}_k$. -/
theorem sfStage_rmk (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) (u w : (sfStageFrame A hA φ hφ k).World) :
    ((sfStageFrame A hA φ hφ k).E u w ↔ canonicalE A u.1 w.1) ∧
      ((sfStageFrame A hA φ hφ k).R u w → canonicalQ A u.1 w.1) ∧
      ((sfStageFrame A hA φ hφ k).R u w →
        (canonicalR A u.1 w.1 ∧ canonicalE A u.1 w.1) ∨
          (canonicalQ A u.1 w.1 ∧ ¬ canonicalE A u.1 w.1)) ∧
      (u.1 = w.1 ↔ u = w) :=
  let hval := sfStage_valid A hA φ hφ k
  ⟨Iff.rfl, hval.R_Q hA, hval.R_dichotomy hA, Subtype.ext_iff.symm⟩

private lemma sfStageFrame_leftComm (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) : (sfStageFrame A hA φ hφ k).LeftComm := by
  cases k with
  | zero =>
    intro a _ c _ _
    have ha : a.1 = sfInitPoint A hA φ hφ := a.2; have hc : c.1 = sfInitPoint A hA φ hφ := c.2
    exact ⟨c, ⟨a.2, c.2, (ha.trans hc.symm) ▸ Relation.ReflTransGen.refl⟩,
      (equivalence_canonicalE (hS5_of_mgrzb hA)).refl c.1⟩
  | succ k =>
    intro t u w htu huw; let f := sfInnerStageOf A hA φ.subformulas (sfStage A hA φ hφ k)
    have hmono := sfInnerStageOf_step_le A hA φ.subformulas (sfStage A hA φ hφ k)
    have hval := sfInnerStage_valid A hA φ hφ k
    obtain ⟨j₁, htj₁⟩ := Set.mem_iUnion.mp t.2
    obtain ⟨j₂, huwj₂⟩ := (SFStage.iUnion_R_iff hmono (fun j ↦ (hval j).rgen_mem)).mp huw
    let j := if max j₁ j₂ % 2 = 0 then max j₁ j₂ else max j₁ j₂ + 1
    have hj_even : j % 2 = 0 := by dsimp only [j]; split_ifs with h <;> omega
    have hj1 : j₁ ≤ j := le_trans (le_max_left j₁ j₂) (by dsimp only [j]; split_ifs <;> omega)
    have hj2 : j₂ ≤ j := le_trans (le_max_right j₁ j₂) (by dsimp only [j]; split_ifs <;> omega)
    have huwj := (SFStage.le_of_mono_nat hmono hj2).R_mono huwj₂
    obtain ⟨s, hs, hts, hsw⟩ := sfLCommStep_witness hA (hval j)
      ((SFStage.le_of_mono_nat hmono hj1).1 htj₁) huwj.1 huwj.2.1 htu huwj
    have hstep : f (j + 1) = sfLCommStep A hA (f j) := by
      simp only [f, sfInnerStageOf_succ, hj_even, ↓reduceIte]
    have hle := hstep ▸ SFStage.le_iUnion f (j + 1); exact ⟨⟨s, hle.1 hs⟩, hle.R_mono hts, hsw⟩

private lemma sfStageFrame_rightComm (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (k : ℕ) : (sfStageFrame A hA φ hφ k).RightComm := by
  cases k with
  | zero =>
    intro a _ c _ _
    have ha : a.1 = sfInitPoint A hA φ hφ := a.2; have hc : c.1 = sfInitPoint A hA φ hφ := c.2
    exact ⟨a, (equivalence_canonicalE (hS5_of_mgrzb hA)).refl a.1,
      ⟨a.2, c.2, (ha.trans hc.symm) ▸ Relation.ReflTransGen.refl⟩⟩
  | succ k =>
    intro t w u htw hwu; let f := sfInnerStageOf A hA φ.subformulas (sfStage A hA φ hφ k)
    have hmono := sfInnerStageOf_step_le A hA φ.subformulas (sfStage A hA φ hφ k)
    have hval := sfInnerStage_valid A hA φ hφ k
    obtain ⟨j₁, huj₁⟩ := Set.mem_iUnion.mp u.2
    obtain ⟨j₂, htwj₂⟩ := (SFStage.iUnion_R_iff hmono (fun j ↦ (hval j).rgen_mem)).mp htw
    let j := if max j₁ j₂ % 2 = 0 then max j₁ j₂ + 1 else max j₁ j₂
    have hj_odd : j % 2 ≠ 0 := by dsimp only [j]; split_ifs with h <;> omega
    have hj1 : j₁ ≤ j := le_trans (le_max_left j₁ j₂) (by dsimp only [j]; split_ifs <;> omega)
    have hj2 : j₂ ≤ j := le_trans (le_max_right j₁ j₂) (by dsimp only [j]; split_ifs <;> omega)
    have htwj := (SFStage.le_of_mono_nat hmono hj2).R_mono htwj₂
    obtain ⟨s, hs, hts, hsu⟩ := sfRCommStep_witness hA (hval j) htwj.1 htwj.2.1
      ((SFStage.le_of_mono_nat hmono hj1).1 huj₁) htwj hwu
    have hstep : f (j + 1) = sfRCommStep A hA φ.subformulas (f j) := by
      simp only [f, sfInnerStageOf_succ, hj_odd, ↓reduceIte]
    have hle := hstep ▸ SFStage.le_iUnion f (j + 1); exact ⟨⟨s, hle.1 hs⟩, hts, hle.R_mono hsu⟩

/-- Every outer stage frame $\mathfrak{F}_k$ is a countable partially ordered $\mathbf{MS4B}$-frame.
-/
theorem sfStage_isCountable_isMS4BFrame_antisymm (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (φ : Formula ℕ) (hφ : ¬ Derives A φ) (k : ℕ) :
    Countable (sfStageFrame A hA φ hφ k).World ∧
      (sfStageFrame A hA φ hφ k).IsMS4BFrame ∧
      (sfStageFrame A hA φ hφ k).toKripkeFrame.IsAntisymm := by
  have hval := sfStage_valid A hA φ hφ k
  exact ⟨hval.countable_world (hS5_of_mgrzb hA),
    ⟨⟨sfStageFrame_leftComm A hA φ hφ k, sfStageFrame_rightComm A hA φ hφ k⟩,
     SFStage.toTwoFrame_isRefl _ _, SFStage.toTwoFrame_isTrans _ _⟩,
    hval.toTwoFrame_isAntisymm hA⟩

/-- Limit selective filtration stage $\widehat{\mathfrak{F}} = \bigcup_k \mathfrak{F}_k$. -/
noncomputable def sfLimitStage (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : SFStage A := SFStage.iUnion (sfStage A hA φ hφ)
/-- Definitional expansion of `sfLimitStage`. -/
lemma sfLimitStage_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : sfLimitStage A hA φ hφ = SFStage.iUnion (sfStage A hA φ hφ) := rfl
/-- The limit stage `sfLimitStage` is valid. -/
theorem sfLimitStage_valid (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfLimitStage A hA φ hφ).Valid A φ.subformulas :=
  SFStage.Valid.iUnion (sfStage_valid A hA φ hφ)

/-- Limit 2-frame $\widehat{\mathfrak{F}} = (\widehat{X}, \widehat{R}, \widehat{E})$ produced by
selective filtration for `A ⊇ MGrzBAxioms` and non-theorem `φ`. -/
noncomputable def sfFrame (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : TwoFrame.{0} :=
  (sfLimitStage A hA φ hφ).toTwoFrame (hS5_of_mgrzb hA)
/-- Definitional expansion of `sfFrame`. -/
lemma sfFrame_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    sfFrame A hA φ hφ = (sfLimitStage A hA φ hφ).toTwoFrame (hS5_of_mgrzb hA) := rfl

/-- Valuation $\widehat{v}$ on `sfFrame A hA φ hφ`. -/
def sfVal (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ) (hφ : ¬ Derives A φ)
    (p : ℕ) : Set (sfFrame A hA φ hφ).World :=
  {t | Formula.var p ∈ φ.subformulas ∧ Formula.var p ∈ t.1.carrier}
/-- Definitional expansion of `sfVal`. -/
lemma sfVal_def (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ) (hφ : ¬ Derives A φ)
    (p : ℕ) :
    sfVal A hA φ hφ p = {t | Formula.var p ∈ φ.subformulas ∧ Formula.var p ∈ t.1.carrier} := rfl

/-- Left commutativity of the limit frame `sfFrame A hA φ hφ`. -/
theorem sfFrame_leftComm (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfFrame A hA φ hφ).LeftComm := by
  intro t u w htu huw; have hmono := sfStage_step_le A hA φ hφ
  have hval := sfStage_valid A hA φ hφ; obtain ⟨k₁, htk₁⟩ := Set.mem_iUnion.mp t.2
  obtain ⟨k₂, huwk₂⟩ := (SFStage.iUnion_R_iff hmono (fun k ↦ (hval k).rgen_mem)).mp huw
  have huwk := (SFStage.le_of_mono_nat hmono (le_max_right k₁ k₂)).R_mono huwk₂
  obtain ⟨s, hts, hsw⟩ := sfStageFrame_leftComm A hA φ hφ (max k₁ k₂)
    ⟨t.1, (SFStage.le_of_mono_nat hmono (le_max_left k₁ k₂)).1 htk₁⟩
    ⟨u.1, huwk.1⟩ ⟨w.1, huwk.2.1⟩ htu huwk
  have hle := SFStage.le_iUnion (sfStage A hA φ hφ) (max k₁ k₂)
  exact ⟨⟨s.1, hle.1 s.2⟩, hle.R_mono hts, hsw⟩

/-- Right commutativity of the limit frame `sfFrame A hA φ hφ`. -/
theorem sfFrame_rightComm (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfFrame A hA φ hφ).RightComm := by
  intro t w u htw hwu; have hmono := sfStage_step_le A hA φ hφ
  have hval := sfStage_valid A hA φ hφ; obtain ⟨k₁, huk₁⟩ := Set.mem_iUnion.mp u.2
  obtain ⟨k₂, htwk₂⟩ := (SFStage.iUnion_R_iff hmono (fun k ↦ (hval k).rgen_mem)).mp htw
  have htwk := (SFStage.le_of_mono_nat hmono (le_max_right k₁ k₂)).R_mono htwk₂
  obtain ⟨s, hts, hsu⟩ := sfStageFrame_rightComm A hA φ hφ (max k₁ k₂)
    ⟨t.1, htwk.1⟩ ⟨w.1, htwk.2.1⟩
    ⟨u.1, (SFStage.le_of_mono_nat hmono (le_max_left k₁ k₂)).1 huk₁⟩ htwk hwu
  have hle := SFStage.le_iUnion (sfStage A hA φ hφ) (max k₁ k₂)
  exact ⟨⟨s.1, hle.1 s.2⟩, hts, hle.R_mono hsu⟩

/-- The limit frame `sfFrame A hA φ hφ` is a countable partially ordered $\mathbf{MS4B}$-frame. -/
theorem sfFrame_isCountable_isMS4BFrame_antisymm (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (φ : Formula ℕ) (hφ : ¬ Derives A φ) :
    Countable (sfFrame A hA φ hφ).World ∧
      (sfFrame A hA φ hφ).IsMS4BFrame ∧
      (sfFrame A hA φ hφ).toKripkeFrame.IsAntisymm := by
  have hval := sfLimitStage_valid A hA φ hφ
  exact ⟨hval.countable_world (hS5_of_mgrzb hA),
    ⟨⟨sfFrame_leftComm A hA φ hφ, sfFrame_rightComm A hA φ hφ⟩,
     SFStage.toTwoFrame_isRefl _ _, SFStage.toTwoFrame_isTrans _ _⟩,
    hval.toTwoFrame_isAntisymm hA⟩

/-- Truth Lemma for selective filtration: for `ψ ∈ φ.subformulas`, `ψ.Satisfies ... t ↔ ψ ∈ t`.
-/
theorem sfFrame_truthLemma (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) (t : (sfFrame A hA φ hφ).World) {ψ : Formula ℕ}
    (hψ : ψ ∈ φ.subformulas) :
    ψ.Satisfies (sfFrame A hA φ hφ) (sfVal A hA φ hφ) t ↔ ψ ∈ t.1.carrier := by
  have hS := Formula.isSubformulaClosed_subformulas φ; induction ψ generalizing t with
  | var p => simp only [Formula.satisfies_var, sfVal_def, Set.mem_ofPred_eq, hψ, true_and]
  | bot => simp only [Formula.satisfies_bot, MaxConsistent.bot_mem_iff]
  | imp α β ihα ihβ =>
    simp only [Formula.satisfies_imp, MaxConsistent.imp_mem_iff]
    exact imp_congr (ihα t (hS.mem_left hψ)) (ihβ t (hS.mem_right hψ))
  | box χ ih =>
    simp only [Formula.satisfies_box]; have hχS := hS.mem_of_box hψ; constructor
    · intro hSat; by_contra hnot; by_cases hχt : χ ∈ t.1.carrier
      · obtain ⟨k, htk⟩ := Set.mem_iUnion.mp t.2
        have htk_ex : t.1 ∈ (sfExStep A hA φ.subformulas (sfStage A hA φ hφ k)).pts := Or.inl htk
        obtain ⟨w, hw0, htw0, hχw⟩ := sfDiaStep_witness hA htk_ex hψ hnot hχt
        have hle := SFStage.le_trans
          (SFStage.le_iUnion (sfInnerStageOf A hA φ.subformulas (sfStage A hA φ hφ k)) 0)
          (SFStage.le_iUnion (sfStage A hA φ hφ) (k + 1))
        exact hχw ((ih ⟨w, hle.1 hw0⟩ hχS).mp (hSat ⟨w, hle.1 hw0⟩ (hle.R_mono htw0)))
      · exact hχt ((ih t hχS).mp (hSat t (SFStage.R_refl t.2)))
    · intro hbox u htu
      exact (ih u hχS).mpr (u.1.mem_of_localDerives (.mp (.thm (Derives.box_imp_of_axT
        (hT_of_mgrzb hA) χ)) (.hyp ((sfLimitStage_valid A hA φ hφ).R_box_forth htu hψ hbox))))
  | all χ ih =>
    simp only [Formula.satisfies_all]; have hχS := hS.mem_of_all hψ; constructor
    · intro hSat; by_contra hnot; by_cases hχt : χ ∈ t.1.carrier
      · obtain ⟨k, htk⟩ := Set.mem_iUnion.mp t.2
        obtain ⟨w, hwEx, htwE, hχw⟩ :=
          sfExStep_witness hA (sfStage_valid A hA φ hφ k) htk hψ hnot hχt
        have hle := SFStage.le_trans (SFStage.le_trans (sfHorzDiaStep_le A φ.subformulas _)
            (sfVertDiaStep_le A hA φ.subformulas _))
          (SFStage.le_trans
            (SFStage.le_iUnion (sfInnerStageOf A hA φ.subformulas (sfStage A hA φ hφ k)) 0)
            (SFStage.le_iUnion (sfStage A hA φ hφ) (k + 1)))
        exact hχw ((ih ⟨w, hle.1 hwEx⟩ hχS).mp (hSat ⟨w, hle.1 hwEx⟩ htwE))
      · exact hχt ((ih t hχS).mp (hSat t ((equivalence_canonicalE (hS5_of_mgrzb hA)).refl t.1)))
    · intro hall u htu; exact (ih u hχS).mpr (htu χ hall)

/-- The limit frame `sfFrame A hA φ hφ` refutes `φ`. -/
theorem sfFrame_not_validOnFrame (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : ¬ φ.ValidOnFrame (sfFrame A hA φ hφ) := by
  intro hValid
  have hx0 : sfInitPoint A hA φ hφ ∈ (sfLimitStage A hA φ hφ).pts :=
    (SFStage.le_iUnion (sfStage A hA φ hφ) 0).1 (Set.mem_singleton _)
  exact not_mem_sfInitPoint A hA φ hφ ((sfFrame_truthLemma A hA φ hφ ⟨sfInitPoint A hA φ hφ, hx0⟩
    (Formula.self_mem_subformulas φ)).mp (hValid (sfVal A hA φ hφ) ⟨sfInitPoint A hA φ hφ, hx0⟩))

end IterationAndTruthLemma

/-! ### Skeleton Poset, Chain Bounds, Bounded Depth, and $\mathbf{M}^+\mathbf{GrzB}$ Clean Clusters
-/

section DepthAndCleanClusters

private lemma card_le_pow_of_pairwise_not_simS {A : Set (Formula ℕ)} {S : Finset (Formula ℕ)}
    {m : ℕ} {f : Fin m → MaxConsistent A}
    (h : ∀ i j : Fin m, i ≠ j → ¬ simS A S (f i) (f j)) : m ≤ 2 ^ S.card := by
  classical
  let g : Fin m → Finset (Formula ℕ) := fun i ↦ S.filter (fun ψ ↦ ψ ∈ (f i).carrier)
  have hmaps : Set.MapsTo g (Finset.univ : Finset (Fin m)) S.powerset := fun i _ ↦
    Finset.mem_powerset.mpr (Finset.filter_subset _ S)
  have hinj : Set.InjOn g (Finset.univ : Finset (Fin m)) := fun i _ j _ hEq ↦ by
    by_contra hne; refine h i j hne fun ψ hψS ↦ ?_
    have hmem : ψ ∈ g i ↔ ψ ∈ g j := by rw [hEq]
    simpa only [g, Finset.mem_filter, hψS, true_and] using hmem
  simpa only [Finset.card_univ, Fintype.card_fin, Finset.card_powerset] using
    Finset.card_le_card_of_injOn g hmaps hinj

private lemma sfFrame_Q_canonicalQ (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) {x y : (sfFrame A hA φ hφ).World} (h : (sfFrame A hA φ hφ).Q x y) :
    canonicalQ A x.1 y.1 :=
  let ⟨_, hxz, hzy⟩ := h
  canonicalQ_comp_E (hS5_of_mgrzb hA) ((sfLimitStage_valid A hA φ hφ).R_Q hA hxz) hzy

/-- The $\widehat{E}$-skeleton of `sfFrame A hA φ hφ` is a poset. -/
theorem sfFrame_skeleton_isPoset (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    let F₀ := (sfFrame A hA φ hφ).skeleton (sfFrame_leftComm A hA φ hφ)
    F₀.IsRefl ∧ F₀.IsTrans ∧ F₀.IsAntisymm := by
  have hLC := sfFrame_leftComm A hA φ hφ
  have hMS4B := (sfFrame_isCountable_isMS4BFrame_antisymm A hA φ hφ).2.1
  refine ⟨TwoFrame.skeleton_isRefl hLC hMS4B.2.1, TwoFrame.skeleton_isTrans hLC hMS4B.2.2, ?_⟩
  intro q₁ q₂ h12 h21
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  rw [TwoFrame.skeleton_rel_mk] at h12 h21
  obtain ⟨U, hU, hxU⟩ := (sfLimitStage_valid A hA φ hφ).pts_smax x.1 x.2
  exact Quotient.sound (canonicalE_of_canonicalQ_antisymm_of_mem_smaxSet
    (hS5_of_mgrzb hA) (hL_of_mgrzb hA) (hGrz_of_mgrzb hA) hU hxU
    (sfFrame_Q_canonicalQ A hA φ hφ h12) (sfFrame_Q_canonicalQ A hA φ hφ h21))

/-- Every strict chain in the $\widehat{E}$-skeleton of `sfFrame A hA φ hφ` has length at most
$2 \cdot 2^{|S|}$. -/
theorem sfFrame_skeleton_chain_le (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) :
    ((sfFrame A hA φ hφ).skeleton (sfFrame_leftComm A hA φ hφ)).DepthLe
      (2 * 2 ^ φ.subformulas.card) := by
  intro m c hc; by_contra hlt
  have hS5 := hS5_of_mgrzb hA; have hL := hL_of_mgrzb hA
  have hGrz := hGrz_of_mgrzb hA; have h4 := h4_of_mgrzb hA; have hE := equivalence_canonicalE hS5
  have hPoset := sfFrame_skeleton_isPoset A hA φ hφ; have hval := sfLimitStage_valid A hA φ hφ
  let rep : Fin m → (sfFrame A hA φ hφ).World := fun i ↦ (Quotient.exists_rep (c i)).choose
  have hrep : ∀ i : Fin m, Quotient.mk (sfFrame A hA φ hφ).setoid (rep i) = c i :=
    fun i ↦ (Quotient.exists_rep (c i)).choose_spec
  have hstep_vert : ∀ (i : ℕ) (hi : i + 1 < m),
      ∃ a b : MaxConsistent A, canonicalE A (rep ⟨i, Nat.lt_of_succ_lt hi⟩).1 a ∧
        IsVertEdge A φ.subformulas a b ∧ canonicalQ A b (rep ⟨i + 1, hi⟩).1 := by
    intro i hi
    have hrel : (sfFrame A hA φ hφ).Q (rep ⟨i, Nat.lt_of_succ_lt hi⟩) (rep ⟨i + 1, hi⟩) := by
      have h1 := (hc i hi).1
      rwa [← hrep ⟨i, Nat.lt_of_succ_lt hi⟩, ← hrep ⟨i + 1, hi⟩, TwoFrame.skeleton_rel_mk] at h1
    have hnE : ¬ canonicalE A (rep ⟨i, Nat.lt_of_succ_lt hi⟩).1 (rep ⟨i + 1, hi⟩).1 := by
      intro hEeq; have hEq : c ⟨i, Nat.lt_of_succ_lt hi⟩ = c ⟨i + 1, hi⟩ := by
        rw [← hrep, ← hrep]; exact Quotient.sound hEeq
      exact (hc i hi).2 (hEq ▸ hPoset.1 _)
    obtain ⟨z, hrz, hzy⟩ := hrel
    have hnEz : ¬ canonicalE A (rep ⟨i, Nat.lt_of_succ_lt hi⟩).1 z.1 := fun h ↦ hnE (hE.trans h hzy)
    have htg := transGen_vertCluster_of_E_right hS5 (hval.R_inter_vert hA hrz hnEz) hzy
    obtain ⟨w, ⟨a, b, hra, hwb, hve⟩, hrt⟩ := Relation.TransGen.head'_iff.mp htg
    exact ⟨a, b, hra, hve,
      E_comp_canonicalQ hS5 hL (hE.symm hwb) (reflTransGen_vertCluster_Q hA hrt)⟩
  let a : Fin m → MaxConsistent A := fun i ↦
    if h : i.1 + 1 < m then (hstep_vert i.1 h).choose else (rep i).1
  have haE : ∀ i : Fin m, canonicalE A (rep i).1 (a i) := fun i ↦ by
    dsimp [a]; split_ifs with h
    · exact (hstep_vert i.1 h).choose_spec.choose_spec.1
    · exact hE.refl _
  let q := 2 ^ φ.subformulas.card + 1
  have h2q : ∀ r : Fin q, 2 * r.1 < m := fun r ↦ by omega
  let ev : Fin q → MaxConsistent A := fun r ↦ a ⟨2 * r.1, h2q r⟩
  have hpair : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → ¬ simS A φ.subformulas (ev r₁) (ev r₂) := by
    have hlt_case : ∀ {r₁ r₂ : Fin q}, r₁ < r₂ → ¬ simS A φ.subformulas (ev r₁) (ev r₂) := by
      intro r₁ r₂ hr12 hsim; let i := 2 * r₁.1; let j := 2 * r₂.1
      have hi1 : i + 1 < m := by omega
      have hij : (⟨i + 1, hi1⟩ : Fin m) < ⟨j, h2q r₂⟩ := by change i + 1 < j; omega
      have hspec := (hstep_vert i hi1).choose_spec.choose_spec
      set b := (hstep_vert i hi1).choose_spec.choose
      have ha_eq : ev r₁ = (hstep_vert i hi1).choose := by simp only [ev, a, hi1, ↓reduceDIte, i]
      have h1j_Q : canonicalQ A (rep ⟨i + 1, hi1⟩).1 (rep ⟨j, h2q r₂⟩).1 := by
        have hrel := hc.rel_of_lt hPoset.2.1 hij
        rw [← hrep, ← hrep, TwoFrame.skeleton_rel_mk] at hrel
        exact sfFrame_Q_canonicalQ A hA φ hφ hrel
      have hbj_Q : canonicalQ A b (ev r₂) :=
        canonicalQ_comp_E hS5 (canonicalQ_trans hS5 hL h4 hspec.2.2 h1j_Q) (haE ⟨j, h2q r₂⟩)
      have hbj_nE : ¬ canonicalE A b (ev r₂) := by
        intro hbjE
        have hj1_Q : canonicalQ A (rep ⟨j, h2q r₂⟩).1 (rep ⟨i + 1, hi1⟩).1 :=
          E_comp_canonicalQ hS5 hL (hE.trans (haE ⟨j, h2q r₂⟩) (hE.symm hbjE)) hspec.2.2
        obtain ⟨U, hU, h1U⟩ := hval.pts_smax (rep ⟨i + 1, hi1⟩).1 (rep ⟨i + 1, hi1⟩).2
        have h1jE := canonicalE_of_canonicalQ_antisymm_of_mem_smaxSet
          hS5 hL hGrz hU h1U h1j_Q hj1_Q
        have hEq : c ⟨i + 1, hi1⟩ = c ⟨j, h2q r₂⟩ := by
          rw [← hrep, ← hrep]; exact Quotient.sound h1jE
        exact hc.not_rel_of_lt hPoset.2.1 hij (hEq ▸ hPoset.1 _)
      exact hspec.2.1.2.2 (ev r₂) hbj_Q hbj_nE (ha_eq ▸ simS_symm hsim)
    intro r₁ r₂ hne; rcases lt_trichotomy r₁ r₂ with hlt' | rfl | hgt'
    · exact hlt_case hlt'
    · exact False.elim (hne rfl)
    · exact fun hsim ↦ hlt_case hgt' (simS_symm hsim)
  have hle := card_le_pow_of_pairwise_not_simS hpair; omega

/-- Distinct elements of a strict $\widehat{R}$-chain within a single $\widehat{E}$-cluster of
`sfFrame A hA φ hφ` have distinct `φ.subformulas`-types. -/
theorem sfFrame_cluster_chain_not_simS (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (φ : Formula ℕ) (hφ : ¬ Derives A φ) {m : ℕ} {c : Fin m → (sfFrame A hA φ hφ).World}
    (hc : (sfFrame A hA φ hφ).IsStrictChain c)
    (hE : ∀ i j : Fin m, (sfFrame A hA φ hφ).E (c i) (c j)) {i j : Fin m} (hne : i ≠ j) :
    ¬ simS A φ.subformulas (c i).1 (c j).1 := by
  have hT := (sfFrame_isCountable_isMS4BFrame_antisymm A hA φ hφ).2.1.2.2
  have hval := sfLimitStage_valid A hA φ hφ
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hval.not_simS_of_R_ne_of_E hA (hc.rel_of_lt hT hij)
      (fun hEq ↦ hne (hc.injective hT (Subtype.ext hEq))) (hE i j)
  · exact False.elim (hne rfl)
  · exact fun hsim ↦ hval.not_simS_of_R_ne_of_E hA (hc.rel_of_lt hT hji)
      (fun hEq ↦ hne.symm (hc.injective hT (Subtype.ext hEq))) (hE j i) (simS_symm hsim)

/-- Every strict $\widehat{R}$-chain inside a single $\widehat{E}$-cluster of `sfFrame A hA φ hφ`
has length at most $2^{|S|}$. -/
theorem sfFrame_cluster_chain_le (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) {m : ℕ} {c : Fin m → (sfFrame A hA φ hφ).World}
    (hc : (sfFrame A hA φ hφ).IsStrictChain c)
    (hE : ∀ i j : Fin m, (sfFrame A hA φ hφ).E (c i) (c j)) : m ≤ 2 ^ φ.subformulas.card :=
  card_le_pow_of_pairwise_not_simS (f := fun i ↦ (c i).1) fun _ _ hne ↦
    sfFrame_cluster_chain_not_simS A hA φ hφ hc hE hne

/-- The selective filtration frame `sfFrame A hA φ hφ` has depth at most $2^{2|S|+1}$. -/
theorem sfFrame_depthLe (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfFrame A hA φ hφ).DepthLe (2 ^ (2 * φ.subformulas.card + 1)) := by
  classical
  intro k c hc
  let F := sfFrame A hA φ hφ; have hLC := sfFrame_leftComm A hA φ hφ
  have hT := (sfFrame_isCountable_isMS4BFrame_antisymm A hA φ hφ).2.1.2.2
  have hPoset := sfFrame_skeleton_isPoset A hA φ hφ
  let π : F.World → (F.skeleton hLC).World := F.skeletonProj
  let I : Finset (F.skeleton hLC).World := Finset.univ.image fun i : Fin k ↦ π (c i)
  let J : Finset (Fin k) := Finset.univ.filter fun i ↦ ∀ j : Fin k, π (c j) = π (c i) → i ≤ j
  have hIJ : I.card = J.card := by
    let fiber : (F.skeleton hLC).World → Finset (Fin k) := fun q ↦
      Finset.univ.filter fun i : Fin k ↦ π (c i) = q
    have hne : ∀ q ∈ I, (fiber q).Nonempty := fun q hq ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    refine Finset.card_bij (fun q hq ↦ (fiber q).min' (hne q hq)) ?_ ?_ ?_
    · intro q hq
      have hπ : π (c ((fiber q).min' (hne q hq))) = q :=
        (Finset.mem_filter.mp (Finset.min'_mem (fiber q) (hne q hq))).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦
        Finset.min'_le (fiber q) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.trans hπ⟩)⟩
    · intro q₁ hq₁ q₂ hq₂ hEq
      have h1 : π (c ((fiber q₁).min' (hne q₁ hq₁))) = q₁ :=
        (Finset.mem_filter.mp (Finset.min'_mem (fiber q₁) (hne q₁ hq₁))).2
      have h2 : π (c ((fiber q₂).min' (hne q₂ hq₂))) = q₂ :=
        (Finset.mem_filter.mp (Finset.min'_mem (fiber q₂) (hne q₂ hq₂))).2
      exact h1.symm.trans ((congrArg (fun x ↦ π (c x)) hEq).trans h2)
    · intro i hi; have hq : π (c i) ∈ I := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      refine ⟨π (c i), hq, le_antisymm ?_ ?_⟩
      · exact Finset.min'_le (fiber (π (c i))) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
      · exact (Finset.mem_filter.mp hi).2 _
          (Finset.mem_filter.mp (Finset.min'_mem (fiber (π (c i))) (hne (π (c i)) hq))).2
  have hI_le : I.card ≤ 2 * 2 ^ φ.subformulas.card := by
    rw [hIJ]; let e := J.orderEmbOfFin rfl
    let d : Fin J.card → (F.skeleton hLC).World := fun r ↦ π (c (e r))
    have hd : (F.skeleton hLC).IsStrictChain d := fun r hr ↦ by
      have hlt_e := e.strictMono (show (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin J.card) < ⟨r + 1, hr⟩
        from Nat.lt_succ_self r)
      have hfor : (F.skeleton hLC).rel (d ⟨r, Nat.lt_of_succ_lt hr⟩) (d ⟨r + 1, hr⟩) :=
        TwoFrame.Q_of_R (hc.rel_of_lt hT hlt_e)
      refine ⟨hfor, fun hback ↦ ?_⟩
      have hEq : d ⟨r, Nat.lt_of_succ_lt hr⟩ = d ⟨r + 1, hr⟩ := hPoset.2.2.antisymm hfor hback
      exact absurd ((Finset.mem_filter.mp (Finset.orderEmbOfFin_mem J rfl ⟨r + 1, hr⟩)).2 _ hEq)
        (not_le_of_gt hlt_e)
    exact sfFrame_skeleton_chain_le A hA φ hφ J.card d hd
  have hfiber_le : ∀ q ∈ I,
      (Finset.univ.filter (fun i : Fin k ↦ π (c i) = q)).card ≤ 2 ^ φ.subformulas.card := by
    intro q _; let Fq := Finset.univ.filter (fun i : Fin k ↦ π (c i) = q)
    let e := Fq.orderEmbOfFin rfl; let cq : Fin Fq.card → F.World := fun r ↦ c (e r)
    have hcq : F.IsStrictChain cq := fun r hr ↦ by
      have hlt_e := e.strictMono (show (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin Fq.card) < ⟨r + 1, hr⟩
        from Nat.lt_succ_self r)
      exact ⟨hc.rel_of_lt hT hlt_e, hc.not_rel_of_lt hT hlt_e⟩
    have hcqE : ∀ r₁ r₂ : Fin Fq.card, F.E (cq r₁) (cq r₂) := fun r₁ r₂ ↦ by
      have h1 : π (cq r₁) = q := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fq rfl r₁)).2
      have h2 : π (cq r₂) = q := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fq rfl r₂)).2
      exact Quotient.exact (h1.trans h2.symm)
    exact sfFrame_cluster_chain_le A hA φ hφ hcq hcqE
  have hmul : k ≤ 2 ^ φ.subformulas.card * I.card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_mul_card_image (f := fun i : Fin k ↦ π (c i)) Finset.univ
        (2 ^ φ.subformulas.card) hfiber_le
  have hpow : 2 ^ φ.subformulas.card * (2 * 2 ^ φ.subformulas.card) =
      2 ^ (2 * φ.subformulas.card + 1) := by
    rw [Nat.mul_left_comm, ← Nat.pow_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]
  exact hpow ▸ hmul.trans (Nat.mul_le_mul_left _ hI_le)

/-- `sfFrame A hA φ hφ` is an $\mathbf{MGrzB}$-frame. -/
theorem sfFrame_isMGrzBFrame (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfFrame A hA φ hφ).IsMGrzBFrame := by
  have hPart := sfFrame_isCountable_isMS4BFrame_antisymm A hA φ hφ
  exact ⟨hPart.2.1.1, KripkeFrame.isGrzFrame_of_poset_depthLe
    ⟨hPart.2.1.2.1, hPart.2.1.2.2, hPart.2.2, sfFrame_depthLe A hA φ hφ⟩⟩

/-- Combined $\mathbf{MGrzB}$ selective filtration theorem. -/
theorem sfFrame_isMGrzBFrame_depthLe (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A) (φ : Formula ℕ)
    (hφ : ¬ Derives A φ) : (sfFrame A hA φ hφ).IsMGrzBFrame ∧
      (sfFrame A hA φ hφ).DepthLe (2 ^ (2 * φ.subformulas.card + 1)) :=
  ⟨sfFrame_isMGrzBFrame A hA φ hφ, sfFrame_depthLe A hA φ hφ⟩

/-- When `MPlusGrzBAxioms ⊆ A`, `sfFrame A hA φ hφ` has clean $E$-clusters. -/
theorem sfFrame_hasCleanClusters_of_mplusgrzb (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (hPlus : MPlusGrzBAxioms ⊆ A) (φ : Formula ℕ) (hφ : ¬ Derives A φ) :
    (sfFrame A hA φ hφ).HasCleanClusters :=
  (sfLimitStage_valid A hA φ hφ).hasCleanClusters_of_mplusgrzb hA hPlus

/-- When `MPlusGrzBAxioms ⊆ A`, `sfFrame A hA φ hφ` has depth at most $2^{|S|+1}$. -/
theorem sfFrame_depthLe_mplusgrzb (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (hPlus : MPlusGrzBAxioms ⊆ A) (φ : Formula ℕ) (hφ : ¬ Derives A φ) :
    (sfFrame A hA φ hφ).DepthLe (2 ^ (φ.subformulas.card + 1)) := by
  intro k c hc; let F := sfFrame A hA φ hφ; have hLC := sfFrame_leftComm A hA φ hφ
  have hPoset := sfFrame_skeleton_isPoset A hA φ hφ
  have hClean := sfFrame_hasCleanClusters_of_mplusgrzb A hA hPlus φ hφ
  have hRefl := (sfFrame_isCountable_isMS4BFrame_antisymm A hA φ hφ).2.1.2.1
  let d : Fin k → (F.skeleton hLC).World := fun i ↦ F.skeletonProj (c i)
  have hd : (F.skeleton hLC).IsStrictChain d := fun i hi ↦ by
    have hfor : (F.skeleton hLC).rel (d ⟨i, Nat.lt_of_succ_lt hi⟩) (d ⟨i + 1, hi⟩) :=
      TwoFrame.Q_of_R (hc i hi).1
    refine ⟨hfor, fun hback ↦ ?_⟩
    have hEq : d ⟨i, Nat.lt_of_succ_lt hi⟩ = d ⟨i + 1, hi⟩ := hPoset.2.2.antisymm hfor hback
    have hE : F.E (c ⟨i, Nat.lt_of_succ_lt hi⟩) (c ⟨i + 1, hi⟩) := Quotient.exact hEq
    exact (hc i hi).2 ((hClean _ _ hE (hc i hi).1) ▸ hRefl _)
  have hpow : 2 * 2 ^ φ.subformulas.card = 2 ^ (φ.subformulas.card + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  exact hpow ▸ sfFrame_skeleton_chain_le A hA φ hφ k d hd

/-- Combined $\mathbf{M}^+\mathbf{GrzB}$ selective filtration theorem. -/
theorem sfFrame_isMPlusGrzBFrame_depthLe (A : Set (Formula ℕ)) (hA : MGrzBAxioms ⊆ A)
    (hPlus : MPlusGrzBAxioms ⊆ A) (φ : Formula ℕ) (hφ : ¬ Derives A φ) :
    (sfFrame A hA φ hφ).IsMPlusGrzBFrame ∧
      (sfFrame A hA φ hφ).DepthLe (2 ^ (φ.subformulas.card + 1)) :=
  ⟨⟨sfFrame_isMGrzBFrame A hA φ hφ, sfFrame_hasCleanClusters_of_mplusgrzb A hA hPlus φ hφ⟩,
   sfFrame_depthLe_mplusgrzb A hA hPlus φ hφ⟩

end DepthAndCleanClusters

end Papers.arxiv_2512_09381
