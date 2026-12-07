module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basit Auyoob Mir, Fouzul Atik, Priti
   Prasanna Mondal, "On the Spectral Analysis of Power Graph of Dihedral Groups",
   arXiv:2502.19914 (v2), https://arxiv.org/abs/2502.19914v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Power Graphs of Dihedral Groups, Prime-Power Adjacency Spectra, and Block Determinants

This module formalizes the foundational power-graph definitions, structural lemmas, and Sections 1–2
preliminary theorems for `DihedralGroup n`:

1. **Power graph and associated matrices (`dihedralPowerGraph`, `zmodPowerGraph`)**:
   Defines `dihedralPowerGraph n` as `Group.powerGraph (DihedralGroup n)` and `zmodPowerGraph n`
   as `Group.powerGraph (Multiplicative (ZMod n))`, together with adjacency, degree, Laplacian, and
   signless Laplacian matrices and their definitional/entrywise API.
2. **Structural properties of `dihedralPowerGraph n`**:
   Proves that every reflection `DihedralGroup.sr i` is a maximal involution adjacent only to `1`,
   and that the induced subgraph on `TauCeti.dihedralRotations n` is isomorphic to
   `zmodPowerGraph n`.
3. **Section 2 preliminaries & prime-power characterization**:
   - `powerGraph_eq_top_iff_cyclic_primePow`: Chakrabarty–Ghosh–Sen completeness criterion.
   - `charpoly_adjMatrix_dihedralPowerGraph_of_primePow` and
     `charpoly_adjMatrix_dihedralPowerGraph_eq_mehranian_iff_isPrimePow`: Mehranian et al.
     prime-power adjacency characteristic polynomial and exact `IsPrimePow n` equivalence (`3 ≤ n`).
   - `det_blockUpperTriangular`: determinant product formula for finite block upper triangular
     matrices (Horn & Johnson).

## Source correspondence

Formalizes Section 1 and Section 2 (Theorems 2.1, 2.2, and 2.4 / `\label{upperblockmat}`) of
`main.tex` (`arXiv:2502.19914v2`).

## Formalization Notes

None in these foundational definitions and Section 2 statements.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2502_19914

/-! ### 1. Power Graph and Associated Matrices of `DihedralGroup n` -/

section Definitions

/-- The undirected power graph of the dihedral group `DihedralGroup n` of order `2 * n`. -/
def dihedralPowerGraph (n : ℕ) : SimpleGraph (DihedralGroup n) :=
  Group.powerGraph (DihedralGroup n)

/-- Definitional expansion of `dihedralPowerGraph`. -/
theorem dihedralPowerGraph_def (n : ℕ) :
    dihedralPowerGraph n = Group.powerGraph (DihedralGroup n) := by
  unfold dihedralPowerGraph; rfl

/-- Adjacency characterization in `dihedralPowerGraph n`. -/
@[simp]
theorem dihedralPowerGraph_adj (n : ℕ) (u v : DihedralGroup n) :
    (dihedralPowerGraph n).Adj u v ↔ (Group.powerGraph (DihedralGroup n)).Adj u v := by
  unfold dihedralPowerGraph; exact Iff.rfl

/-- The adjacency matrix of `dihedralPowerGraph n` with entries in `R`. -/
noncomputable def dihedralPowerAdjMatrix (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (DihedralGroup n) (DihedralGroup n) R := by
  classical exact (dihedralPowerGraph n).adjMatrix R

/-- Definitional expansion of `dihedralPowerAdjMatrix` for any decidability instance on adjacency.
-/
theorem dihedralPowerAdjMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R]
    [DecidableRel (dihedralPowerGraph n).Adj] :
    dihedralPowerAdjMatrix n R = (dihedralPowerGraph n).adjMatrix R := by
  unfold dihedralPowerAdjMatrix
  have hd : Classical.decRel (dihedralPowerGraph n).Adj = ‹_› := Subsingleton.elim _ _
  subst hd
  rfl

/-- Entrywise evaluation of `dihedralPowerAdjMatrix`. -/
@[simp]
theorem dihedralPowerAdjMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R]
    [DecidableRel (dihedralPowerGraph n).Adj] (u v : DihedralGroup n) :
    dihedralPowerAdjMatrix n R u v = if (dihedralPowerGraph n).Adj u v then 1 else 0 := by
  rw [dihedralPowerAdjMatrix_def, SimpleGraph.adjMatrix_apply]

/-- The diagonal degree matrix of `dihedralPowerGraph n` with entries in `R`. -/
noncomputable def dihedralPowerDegMatrix (n : ℕ) [NeZero n] (R : Type*) [AddMonoidWithOne R] :
    Matrix (DihedralGroup n) (DihedralGroup n) R := by
  classical exact (dihedralPowerGraph n).degMatrix R

/-- Definitional expansion of `dihedralPowerDegMatrix` for any decidability instance on adjacency.
-/
theorem dihedralPowerDegMatrix_def (n : ℕ) [NeZero n] (R : Type*) [AddMonoidWithOne R]
    [DecidableRel (dihedralPowerGraph n).Adj] :
    dihedralPowerDegMatrix n R = (dihedralPowerGraph n).degMatrix R := by
  unfold dihedralPowerDegMatrix
  have hd : Classical.decRel (dihedralPowerGraph n).Adj = ‹_› := Subsingleton.elim _ _
  subst hd
  rfl

/-- The Laplacian matrix `D - A` of `dihedralPowerGraph n` with entries in `R`. -/
noncomputable def dihedralPowerLapMatrix (n : ℕ) [NeZero n] (R : Type*) [AddGroupWithOne R] :
    Matrix (DihedralGroup n) (DihedralGroup n) R := by
  classical exact (dihedralPowerGraph n).lapMatrix R

/-- Definitional expansion of `dihedralPowerLapMatrix` for any decidability instance on adjacency.
-/
theorem dihedralPowerLapMatrix_def (n : ℕ) [NeZero n] (R : Type*) [AddGroupWithOne R]
    [DecidableRel (dihedralPowerGraph n).Adj] :
    dihedralPowerLapMatrix n R = (dihedralPowerGraph n).lapMatrix R := by
  unfold dihedralPowerLapMatrix
  have hd : Classical.decRel (dihedralPowerGraph n).Adj = ‹_› := Subsingleton.elim _ _
  subst hd
  rfl

/-- The Laplacian matrix `dihedralPowerLapMatrix n R` equals `D - A`. -/
theorem dihedralPowerLapMatrix_eq_sub (n : ℕ) [NeZero n] (R : Type*) [AddGroupWithOne R] :
    dihedralPowerLapMatrix n R = dihedralPowerDegMatrix n R - dihedralPowerAdjMatrix n R := by
  classical
  rw [dihedralPowerLapMatrix_def, dihedralPowerDegMatrix_def, dihedralPowerAdjMatrix_def,
    SimpleGraph.lapMatrix]

/-- The signless Laplacian matrix `D + A` of `dihedralPowerGraph n` with entries in `R`. -/
noncomputable def dihedralPowerSignlessLapMatrix (n : ℕ) [NeZero n] (R : Type*)
    [AddMonoidWithOne R] :
    Matrix (DihedralGroup n) (DihedralGroup n) R := by
  classical exact (dihedralPowerGraph n).signlessLapMatrix R

/-- Definitional expansion of `dihedralPowerSignlessLapMatrix` for any decidability instance on
adjacency. -/
theorem dihedralPowerSignlessLapMatrix_def (n : ℕ) [NeZero n] (R : Type*) [AddMonoidWithOne R]
    [DecidableRel (dihedralPowerGraph n).Adj] :
    dihedralPowerSignlessLapMatrix n R = (dihedralPowerGraph n).signlessLapMatrix R := by
  unfold dihedralPowerSignlessLapMatrix
  have hd : Classical.decRel (dihedralPowerGraph n).Adj = ‹_› := Subsingleton.elim _ _
  subst hd
  rfl

/-- The signless Laplacian matrix `dihedralPowerSignlessLapMatrix n R` equals `D + A`. -/
theorem dihedralPowerSignlessLapMatrix_eq_add (n : ℕ) [NeZero n] (R : Type*)
    [AddMonoidWithOne R] :
    dihedralPowerSignlessLapMatrix n R =
      dihedralPowerDegMatrix n R + dihedralPowerAdjMatrix n R := by
  classical
  rw [dihedralPowerSignlessLapMatrix_def, dihedralPowerDegMatrix_def, dihedralPowerAdjMatrix_def,
    SimpleGraph.signlessLapMatrix_def]

/-- The undirected power graph of the multiplicative cyclic group `Multiplicative (ZMod n)`. -/
def zmodPowerGraph (n : ℕ) : SimpleGraph (Multiplicative (ZMod n)) :=
  Group.powerGraph (Multiplicative (ZMod n))

/-- Definitional expansion of `zmodPowerGraph`. -/
theorem zmodPowerGraph_def (n : ℕ) :
    zmodPowerGraph n = Group.powerGraph (Multiplicative (ZMod n)) := by
  unfold zmodPowerGraph; rfl

/-- Adjacency characterization in `zmodPowerGraph n`. -/
@[simp]
theorem zmodPowerGraph_adj (n : ℕ) (u v : Multiplicative (ZMod n)) :
    (zmodPowerGraph n).Adj u v ↔ (Group.powerGraph (Multiplicative (ZMod n))).Adj u v := by
  unfold zmodPowerGraph; exact Iff.rfl

/-- The Laplacian matrix `D - A` of `zmodPowerGraph n` with entries in `R`. -/
noncomputable def zmodPowerLapMatrix (n : ℕ) [NeZero n] (R : Type*) [AddGroupWithOne R] :
    Matrix (Multiplicative (ZMod n)) (Multiplicative (ZMod n)) R := by
  classical exact (zmodPowerGraph n).lapMatrix R

/-- Definitional expansion of `zmodPowerLapMatrix` for any decidability instance on adjacency. -/
theorem zmodPowerLapMatrix_def (n : ℕ) [NeZero n] (R : Type*) [AddGroupWithOne R]
    [DecidableRel (zmodPowerGraph n).Adj] :
    zmodPowerLapMatrix n R = (zmodPowerGraph n).lapMatrix R := by
  unfold zmodPowerLapMatrix
  have hd : Classical.decRel (zmodPowerGraph n).Adj = ‹_› := Subsingleton.elim _ _
  subst hd
  rfl

end Definitions

/-! ### 2. Structural Properties of `dihedralPowerGraph n` -/

section Structure

/-- Every reflection `DihedralGroup.sr i` is a maximal involution in `DihedralGroup n`. -/
theorem isMaximalInvolution_sr {n : ℕ} (i : ZMod n) :
    Group.IsMaximalInvolution (DihedralGroup.sr i) := by
  rw [Group.isMaximalInvolution_iff_forall_zpowers_eq]
  refine ⟨DihedralGroup.orderOf_sr i, fun y hy ↦ ?_⟩
  cases y with
  | r j =>
    have hle : Subgroup.zpowers (DihedralGroup.r j) ≤ TauCeti.dihedralRotations n :=
      Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations j)
    exact absurd (hle hy) (TauCeti.sr_notMem_dihedralRotations i)
  | sr j =>
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hy with h1 | heq
    · exact absurd h1 (TauCeti.dihedralSr_ne_one i)
    · rw [heq]

/-- In `dihedralPowerGraph n`, a reflection `DihedralGroup.sr i` is adjacent to `g` if and only if
`g = 1`. -/
theorem dihedralPowerGraph_adj_sr_iff {n : ℕ} (i : ZMod n) (g : DihedralGroup n) :
    (dihedralPowerGraph n).Adj (DihedralGroup.sr i) g ↔ g = 1 := by
  rw [dihedralPowerGraph_adj]
  exact Group.powerGraph_adj_iff_eq_one_of_isMaximalInvolution (isMaximalInvolution_sr i)

/-- Two reflections in `DihedralGroup n` are never adjacent in `dihedralPowerGraph n`. -/
theorem dihedralPowerGraph_not_adj_sr_sr {n : ℕ} (i j : ZMod n) :
    ¬ (dihedralPowerGraph n).Adj (DihedralGroup.sr i) (DihedralGroup.sr j) := by
  rw [dihedralPowerGraph_adj_sr_iff]
  exact TauCeti.dihedralSr_ne_one j

/-- A reflection `DihedralGroup.sr i` is adjacent to a rotation `DihedralGroup.r j` in
`dihedralPowerGraph n` if and only if `j = 0`. -/
theorem dihedralPowerGraph_adj_sr_r_iff {n : ℕ} (i j : ZMod n) :
    (dihedralPowerGraph n).Adj (DihedralGroup.sr i) (DihedralGroup.r j) ↔ j = 0 := by
  rw [dihedralPowerGraph_adj_sr_iff, DihedralGroup.one_def, DihedralGroup.r.injEq]

/-- For any subgroup `H ≤ G`, the subgraph of `Group.powerGraph G` induced on `H` coincides with
`Group.powerGraph H`. -/
private theorem induce_powerGraph_eq {G : Type*} [Group G] (H : Subgroup G) :
    (Group.powerGraph G).induce (H : Set G) = Group.powerGraph H := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, Group.powerGraph_adj,
    ne_eq, Subgroup.mem_zpowers_iff, Subtype.ext_iff, Subgroup.coe_zpow]

/-- The induced subgraph of `dihedralPowerGraph n` on the rotation subgroup
`TauCeti.dihedralRotations n` is isomorphic to `zmodPowerGraph n`. -/
def dihedralPowerGraphInduceRotationsIso (n : ℕ) :
    (dihedralPowerGraph n).induce (TauCeti.dihedralRotations n : Set (DihedralGroup n)) ≃g
      zmodPowerGraph n where
  toEquiv := (TauCeti.dihedralRotationsMulEquiv n).toEquiv
  map_rel_iff' := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    rw [zmodPowerGraph_adj]
    have h1 :
        ((dihedralPowerGraph n).induce (TauCeti.dihedralRotations n : Set (DihedralGroup n))).Adj
          ⟨x, hx⟩ ⟨y, hy⟩ ↔
        (Group.powerGraph (TauCeti.dihedralRotations n)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [dihedralPowerGraph_def, induce_powerGraph_eq]
    rw [h1]
    exact (TauCeti.dihedralRotationsMulEquiv n).powerGraphIso.map_rel_iff

/-- Two rotations `DihedralGroup.r i` and `DihedralGroup.r j` are adjacent in `dihedralPowerGraph n`
if and only if `Multiplicative.ofAdd i` and `Multiplicative.ofAdd j` are adjacent in
`zmodPowerGraph n`. -/
theorem dihedralPowerGraph_adj_r_iff (n : ℕ) (i j : ZMod n) :
    (dihedralPowerGraph n).Adj (DihedralGroup.r i) (DihedralGroup.r j) ↔
      (zmodPowerGraph n).Adj (Multiplicative.ofAdd i) (Multiplicative.ofAdd j) := by
  have h := (dihedralPowerGraphInduceRotationsIso n).map_rel_iff
    (a := ⟨DihedralGroup.r i, TauCeti.r_mem_dihedralRotations i⟩)
    (b := ⟨DihedralGroup.r j, TauCeti.r_mem_dihedralRotations j⟩)
  change (zmodPowerGraph n).Adj
      ((TauCeti.dihedralRotationsMulEquiv n) ⟨DihedralGroup.r i, TauCeti.r_mem_dihedralRotations i⟩)
      ((TauCeti.dihedralRotationsMulEquiv n) ⟨DihedralGroup.r j, TauCeti.r_mem_dihedralRotations j⟩)
      ↔ (dihedralPowerGraph n).Adj (DihedralGroup.r i) (DihedralGroup.r j) at h
  rw [TauCeti.dihedralRotationsMulEquiv_r, TauCeti.dihedralRotationsMulEquiv_r] at h
  exact h.symm

end Structure

/-! ### 3. Section 2 Preliminary Theorems -/

section PreliminaryTheorems

/-- **Chakrabarty–Ghosh–Sen completeness characterization**: for any finite group `G`, the power
graph `Group.powerGraph G` is complete if and only if `G` is cyclic and either `Nat.card G = 1`
or `Nat.card G = p ^ m` for some prime `p` and `m : ℕ`. -/
theorem powerGraph_eq_top_iff_cyclic_primePow {G : Type*} [Group G] [Finite G] :
    Group.powerGraph G = ⊤ ↔
      IsCyclic G ∧ (Nat.card G = 1 ∨ ∃ p m : ℕ, p.Prime ∧ Nat.card G = p ^ m) := by
  rw [Group.powerGraph_eq_top_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨?_, ?_⟩
  · rintro (hsub | hpp)
    · exact Or.inl ⟨hsub, ⟨1⟩⟩
    · obtain ⟨p, m, hp, -, hcard⟩ := (isPrimePow_nat_iff (Nat.card G)).mp hpp
      exact Or.inr ⟨p, m, hp, hcard.symm⟩
  · rintro (⟨hsub, _⟩ | ⟨p, m, hp, hcard⟩)
    · exact Or.inl hsub
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hcard1 : Nat.card G = 1 := by simpa using hcard
        exact Or.inl (Nat.card_eq_one_iff_unique.mp hcard1).1
      · exact Or.inr ((isPrimePow_nat_iff (Nat.card G)).mpr ⟨p, m, hp, hm, hcard.symm⟩)

/-- The Mehranian–Romdhini prime-power adjacency characteristic polynomial formula for `D_{2n}`:
`X ^ (n - 1) * (X + 1) ^ (n - 2) * (X ^ 3 - (n - 2) X ^ 2 - (2n - 1) X + (n ^ 2 - 2n))`. -/
noncomputable def mehranianAdjCharpoly (n : ℕ) : ℝ[X] :=
  Polynomial.X ^ (n - 1) * (Polynomial.X + 1) ^ (n - 2) *
    (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 2) * Polynomial.X ^ 2 -
      Polynomial.C (2 * (n : ℝ) - 1) * Polynomial.X +
      Polynomial.C ((n : ℝ) ^ 2 - 2 * (n : ℝ)))

/-- Definitional expansion of `mehranianAdjCharpoly`. -/
theorem mehranianAdjCharpoly_def (n : ℕ) :
    mehranianAdjCharpoly n =
      Polynomial.X ^ (n - 1) * (Polynomial.X + 1) ^ (n - 2) *
        (Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 2) * Polynomial.X ^ 2 -
          Polynomial.C (2 * (n : ℝ) - 1) * Polynomial.X +
          Polynomial.C ((n : ℝ) ^ 2 - 2 * (n : ℝ))) := by
  unfold mehranianAdjCharpoly; rfl

private def primePowBlockSize (n : ℕ) : Fin 3 → ℕ
  | 0 => 1
  | 1 => n - 1
  | 2 => n

private def primePowIntra : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0

private def primePowInter : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 => 1
    | _, _ => 0

private def primePowDihedralEquiv (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (Σ i : Fin 3, Fin (primePowBlockSize n i)) ≃ DihedralGroup n where
  toFun
    | ⟨0, _⟩ => DihedralGroup.r 0
    | ⟨1, k⟩ => DihedralGroup.r ((k.1 + 1 : ℕ) : ZMod n)
    | ⟨2, k⟩ => DihedralGroup.sr ((k.1 : ℕ) : ZMod n)
  invFun
    | DihedralGroup.r i =>
      if h : i.val = 0 then ⟨0, ⟨0, Nat.one_pos⟩⟩
      else ⟨1, ⟨i.val - 1, by have := i.val_lt; change i.val - 1 < n - 1; omega⟩⟩
    | DihedralGroup.sr i =>
      ⟨2, ⟨i.val, i.val_lt⟩⟩
  left_inv u := by
    rcases u with ⟨⟨_ | _ | _ | i, hi⟩, a⟩
    · have h0 : (0 : ZMod n).val = 0 := ZMod.val_zero
      have ha0 : a.1 = 0 := by
        have ha := a.2
        change a.1 < 1 at ha
        omega
      dsimp only
      simp only [h0, ↓reduceDIte]
      exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext ha0.symm))
    · have hlt : a.1 + 1 < n := by
        have ha : a.1 < n - 1 := a.2
        omega
      have hval : (((a.1 + 1 : ℕ) : ZMod n)).val = a.1 + 1 := ZMod.val_natCast_of_lt hlt
      have hne0 : (((a.1 + 1 : ℕ) : ZMod n)).val ≠ 0 := by omega
      dsimp only
      simp only [hne0, ↓reduceDIte]
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      simp only [hval, Nat.add_sub_cancel]
    · have hlt : a.1 < n := a.2
      have hval : ((a.1 : ℕ) : ZMod n).val = a.1 := ZMod.val_natCast_of_lt hlt
      dsimp only
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      exact hval
    · omega
  right_inv g := by
    cases g with
    | r i =>
      by_cases h : i.val = 0
      · have hi : i = 0 := (ZMod.val_eq_zero i).mp h
        subst hi
        dsimp only
        simp only [ZMod.val_zero, ↓reduceDIte]
      · have hsub : i.val - 1 + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
        dsimp only
        simp only [h, ↓reduceDIte, hsub, ZMod.natCast_zmod_val]
    | sr i =>
      dsimp only
      rw [ZMod.natCast_zmod_val]

private lemma primePowDihedralEquiv_one_ne_zero {n : ℕ} (a : Fin (primePowBlockSize n 1)) :
    ((a.1 + 1 : ℕ) : ZMod n) ≠ 0 := by
  intro h0
  have hlt : a.1 + 1 < n := by
    have ha : a.1 < n - 1 := a.2
    omega
  have hval := ZMod.val_natCast_of_lt hlt
  rw [h0, ZMod.val_zero] at hval
  omega

private lemma primePowDihedralEquiv_apply_zero (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Fin (primePowBlockSize n 0)) :
    primePowDihedralEquiv n hn ⟨0, a⟩ = DihedralGroup.r 0 := rfl

private lemma primePowDihedralEquiv_apply_one (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Fin (primePowBlockSize n 1)) :
    primePowDihedralEquiv n hn ⟨1, a⟩ = DihedralGroup.r ((a.1 + 1 : ℕ) : ZMod n) := rfl

private lemma primePowDihedralEquiv_apply_two (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (a : Fin (primePowBlockSize n 2)) :
    primePowDihedralEquiv n hn ⟨2, a⟩ = DihedralGroup.sr ((a.1 : ℕ) : ZMod n) := rfl

private lemma primePowDihedralEquiv_adj_iff (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (htop : Group.powerGraph (Multiplicative (ZMod n)) = ⊤)
    (u v : Σ i : Fin 3, Fin (primePowBlockSize n i)) :
    (dihedralPowerGraph n).Adj
        (primePowDihedralEquiv n hn u) (primePowDihedralEquiv n hn v) ↔
      u ≠ v ∧
        (if u.1 = v.1 then primePowIntra u.1 else primePowInter u.1 v.1) = 1 := by
  rcases u with ⟨⟨_ | _ | _ | i, hi⟩, a⟩ <;> rcases v with ⟨⟨_ | _ | _ | j, hj⟩, b⟩
  all_goals try omega
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨0, a⟩)
        (primePowDihedralEquiv n hn ⟨0, b⟩) ↔
      (⟨(0 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨0, b⟩ ∧
        primePowIntra 0 = 1
    have ha : a.1 = 0 := by have := a.2; change a.1 < 1 at this; omega
    have hb : b.1 = 0 := by have := b.2; change b.1 < 1 at this; omega
    have hab : a = b := Fin.ext (ha.trans hb.symm)
    subst hab
    simp [primePowIntra]
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨0, a⟩)
        (primePowDihedralEquiv n hn ⟨1, b⟩) ↔
      (⟨(0 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨1, b⟩ ∧
        primePowInter 0 1 = 1
    rw [primePowDihedralEquiv_apply_zero, primePowDihedralEquiv_apply_one,
      dihedralPowerGraph_adj_r_iff, zmodPowerGraph_adj, htop, SimpleGraph.top_adj,
      Multiplicative.ofAdd.injective.ne_iff]
    exact iff_of_true (primePowDihedralEquiv_one_ne_zero b).symm
      ⟨(fun h ↦ by cases h), rfl⟩
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨0, a⟩)
        (primePowDihedralEquiv n hn ⟨2, b⟩) ↔
      (⟨(0 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨2, b⟩ ∧
        primePowInter 0 2 = 1
    rw [primePowDihedralEquiv_apply_zero, primePowDihedralEquiv_apply_two,
      SimpleGraph.adj_comm, dihedralPowerGraph_adj_sr_r_iff]
    exact iff_of_true rfl ⟨(fun h ↦ by cases h), rfl⟩
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨1, a⟩)
        (primePowDihedralEquiv n hn ⟨0, b⟩) ↔
      (⟨(1 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨0, b⟩ ∧
        primePowInter 1 0 = 1
    rw [primePowDihedralEquiv_apply_one, primePowDihedralEquiv_apply_zero,
      dihedralPowerGraph_adj_r_iff, zmodPowerGraph_adj, htop, SimpleGraph.top_adj,
      Multiplicative.ofAdd.injective.ne_iff]
    exact iff_of_true (primePowDihedralEquiv_one_ne_zero a)
      ⟨(fun h ↦ by cases h), rfl⟩
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨1, a⟩)
        (primePowDihedralEquiv n hn ⟨1, b⟩) ↔
      (⟨(1 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨1, b⟩ ∧
        primePowIntra 1 = 1
    have hcast_iff :
        (((a.1 + 1 : ℕ) : ZMod n) ≠ ((b.1 + 1 : ℕ) : ZMod n)) ↔
          (⟨(1 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨1, b⟩ := by
      have hne_pair :
          primePowDihedralEquiv n hn ⟨1, a⟩ ≠ primePowDihedralEquiv n hn ⟨1, b⟩ ↔
            (⟨(1 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨1, b⟩ :=
        (primePowDihedralEquiv n hn).injective.ne_iff
      rw [primePowDihedralEquiv_apply_one, primePowDihedralEquiv_apply_one, ne_eq,
        DihedralGroup.r.injEq] at hne_pair
      exact hne_pair
    rw [primePowDihedralEquiv_apply_one, primePowDihedralEquiv_apply_one,
      dihedralPowerGraph_adj_r_iff, zmodPowerGraph_adj, htop, SimpleGraph.top_adj,
      Multiplicative.ofAdd.injective.ne_iff, hcast_iff]
    simp [primePowIntra]
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨1, a⟩)
        (primePowDihedralEquiv n hn ⟨2, b⟩) ↔
      (⟨(1 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨2, b⟩ ∧
        primePowInter 1 2 = 1
    rw [primePowDihedralEquiv_apply_one, primePowDihedralEquiv_apply_two,
      SimpleGraph.adj_comm, dihedralPowerGraph_adj_sr_r_iff]
    exact iff_of_false (primePowDihedralEquiv_one_ne_zero a) fun h ↦ by
      dsimp [primePowInter] at h; norm_num at h
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨2, a⟩)
        (primePowDihedralEquiv n hn ⟨0, b⟩) ↔
      (⟨(2 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨0, b⟩ ∧
        primePowInter 2 0 = 1
    rw [primePowDihedralEquiv_apply_two, primePowDihedralEquiv_apply_zero,
      dihedralPowerGraph_adj_sr_r_iff]
    exact iff_of_true rfl ⟨(fun h ↦ by cases h), rfl⟩
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨2, a⟩)
        (primePowDihedralEquiv n hn ⟨1, b⟩) ↔
      (⟨(2 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨1, b⟩ ∧
        primePowInter 2 1 = 1
    rw [primePowDihedralEquiv_apply_two, primePowDihedralEquiv_apply_one,
      dihedralPowerGraph_adj_sr_r_iff]
    exact iff_of_false (primePowDihedralEquiv_one_ne_zero b) fun h ↦ by
      dsimp [primePowInter] at h; norm_num at h
  · change (dihedralPowerGraph n).Adj (primePowDihedralEquiv n hn ⟨2, a⟩)
        (primePowDihedralEquiv n hn ⟨2, b⟩) ↔
      (⟨(2 : Fin 3), a⟩ : Σ r : Fin 3, Fin (primePowBlockSize n r)) ≠ ⟨2, b⟩ ∧
        primePowIntra 2 = 1
    rw [primePowDihedralEquiv_apply_two, primePowDihedralEquiv_apply_two]
    simp only [dihedralPowerGraph_not_adj_sr_sr, false_iff, not_and]
    intro _
    dsimp only [primePowIntra]
    norm_num

/-- **Mehranian et al. prime-power adjacency spectrum**: for a prime power `n = p ^ m` (`p` prime,
`1 ≤ m`), the adjacency characteristic polynomial of `dihedralPowerGraph n` equals
`mehranianAdjCharpoly n`. -/
theorem charpoly_adjMatrix_dihedralPowerGraph_of_primePow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    let n := p ^ m
    have : NeZero n := ⟨pow_ne_zero m hp.ne_zero⟩
    (dihedralPowerAdjMatrix n ℝ).charpoly = mehranianAdjCharpoly n := by
  intro n hn0
  have hn2 : 2 ≤ n := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  have hnt : Nontrivial (Multiplicative (ZMod n)) := by
    rw [← Finite.one_lt_card_iff_nontrivial, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
    omega
  have hpp : IsPrimePow (Nat.card (Multiplicative (ZMod n))) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact (isPrimePow_nat_iff n).mpr ⟨p, m, hp, hm, rfl⟩
  have htop : Group.powerGraph (Multiplicative (ZMod n)) = ⊤ :=
    Group.powerGraph_eq_top_iff_of_nontrivial.mpr ⟨inferInstance, hpp⟩
  let e := primePowDihedralEquiv n hn2
  have hre :
      Matrix.reindex e.symm e.symm (dihedralPowerAdjMatrix n ℝ) =
        Matrix.blockEquitableMatrix (primePowBlockSize n) primePowIntra primePowInter := by
    classical
    ext u v
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      dihedralPowerAdjMatrix_apply, Matrix.blockEquitableMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      rw [primePowDihedralEquiv_adj_iff n hn2 htop u v]
      simp only [huv, ne_eq, not_false_eq_true, true_and]
      by_cases h1 : u.1 = v.1
      · simp only [h1, ↓reduceIte]
        rw [← h1]
        rcases u with ⟨i, _⟩
        fin_cases i <;> simp [primePowIntra]
      · simp only [h1, ↓reduceIte]
        rcases u with ⟨i, _⟩
        rcases v with ⟨j, _⟩
        fin_cases i <;> fin_cases j <;> simp [primePowInter]
  have hbs : ∀ i : Fin 3, 1 ≤ primePowBlockSize n i := fun i ↦ by
    fin_cases i <;> simp [primePowBlockSize] <;> omega
  have hquot :
      (Matrix.blockEquitableQuotient (primePowBlockSize n) primePowIntra primePowInter).charpoly =
        Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 2) * Polynomial.X ^ 2 -
          Polynomial.C (2 * (n : ℝ) - 1) * Polynomial.X +
          Polynomial.C ((n : ℝ) ^ 2 - 2 * (n : ℝ)) := by
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hn2_cast : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    simp only [Matrix.charpoly, Matrix.det_fin_three, Matrix.diagonal_apply,
      Matrix.charmatrix_apply, Matrix.blockEquitableQuotient_apply, primePowBlockSize,
      primePowIntra, primePowInter, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      hn1_cast, hn2_cast]
    simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, sub_zero, mul_one,
      mul_zero, zero_sub, map_zero, map_sub, map_mul, map_one, map_pow, map_ofNat]
    ring
  rw [← Matrix.charpoly_reindex e.symm (dihedralPowerAdjMatrix n ℝ), hre,
    Matrix.charpoly_blockEquitableMatrix (primePowBlockSize n) hbs primePowIntra primePowInter,
    hquot, Fin.prod_univ_three, mehranianAdjCharpoly_def]
  simp only [primePowBlockSize, primePowIntra, Nat.sub_self, pow_zero, one_mul,
    map_zero, add_zero, map_one]
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  rw [hsub2]
  ring

private lemma coeff_2n_sub_2_mehranianAdjCharpoly {n : ℕ} (hn : 3 ≤ n) :
    (mehranianAdjCharpoly n).coeff (2 * n - 2) =
      -((n : ℝ) * ((n : ℝ) - 1) / 2 + (n : ℝ)) := by
  let Q : ℝ[X] := Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 2) * Polynomial.X ^ 2 -
    Polynomial.C (2 * (n : ℝ) - 1) * Polynomial.X + Polynomial.C ((n : ℝ) ^ 2 - 2 * (n : ℝ))
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (k : ℕ),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := fun s f k ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  have hdeg : (Polynomial.X + (1 : ℝ[X])) ^ (n - 2) =
      ∑ i ∈ Finset.range (n - 1),
        Polynomial.C ((Nat.choose (n - 2) i : ℕ) : ℝ) * Polynomial.X ^ i := by
    rw [add_pow, show n - 2 + 1 = n - 1 by omega]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, ← map_natCast Polynomial.C, mul_comm]
  have h2n : 2 * n - 2 = (n - 1) + (n - 1) := by omega
  rw [mehranianAdjCharpoly_def, mul_assoc, h2n, Polynomial.coeff_X_pow_mul']
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel]
  change ((Polynomial.X + 1) ^ (n - 2) * Q).coeff (n - 1) = _
  rw [hdeg, Finset.sum_mul, hsum_coeff]
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      (if k = 3 then (1 : ℝ) else 0) -
        ((n : ℝ) - 2) * (if k = 2 then 1 else 0) -
        (2 * (n : ℝ) - 1) * (if k = 1 then 1 else 0) +
        ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * (if k = 0 then 1 else 0) := by
    intro k
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs <;> ring
  have hQ1 : Q.coeff 1 = -(2 * (n : ℝ) - 1) := by rw [hQ_coeff 1]; norm_num
  have hQ2 : Q.coeff 2 = -((n : ℝ) - 2) := by rw [hQ_coeff 2]; norm_num
  have hQ3 : Q.coeff 3 = 1 := by rw [hQ_coeff 3]; norm_num
  have hQgt : ∀ k : ℕ, 4 ≤ k → Q.coeff k = 0 := fun k hk ↦ by
    rw [hQ_coeff k]
    split_ifs <;> first | omega | norm_num
  have hterm : ∀ i ∈ Finset.range (n - 1),
      (Polynomial.C ((Nat.choose (n - 2) i : ℕ) : ℝ) * Polynomial.X ^ i * Q).coeff (n - 1) =
        ((Nat.choose (n - 2) i : ℕ) : ℝ) * Q.coeff (n - 1 - i) := fun i hi ↦ by
    have hil : i ≤ n - 1 := (Finset.mem_range.mp hi).le
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp only [hil, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  rcases eq_or_lt_of_le hn with rfl | hn4
  · norm_num [Finset.sum_range_succ, hQ1, hQ2]
  · have hsplit :
        ∑ i ∈ Finset.range (n - 1), ((Nat.choose (n - 2) i : ℕ) : ℝ) * Q.coeff (n - 1 - i) =
          ((Nat.choose (n - 2) (n - 2) : ℕ) : ℝ) * Q.coeff 1 +
            ((Nat.choose (n - 2) (n - 3) : ℕ) : ℝ) * Q.coeff 2 +
            ((Nat.choose (n - 2) (n - 4) : ℕ) : ℝ) * Q.coeff 3 := by
      have hrange : Finset.range (n - 1) =
          insert (n - 2) (insert (n - 3) (insert (n - 4) (Finset.range (n - 4)))) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_range]
        omega
      rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp)]
      have hzero : ∑ i ∈ Finset.range (n - 4),
          ((Nat.choose (n - 2) i : ℕ) : ℝ) * Q.coeff (n - 1 - i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi4 : i < n - 4 := Finset.mem_range.mp hi
        rw [hQgt (n - 1 - i) (by omega), mul_zero]
      rw [hzero, add_zero, show n - 1 - (n - 2) = 1 by omega,
        show n - 1 - (n - 3) = 2 by omega, show n - 1 - (n - 4) = 3 by omega]
      ring
    have hch2 : Nat.choose (n - 2) (n - 4) = ((n - 2) * (n - 3)) / 2 := by
      rw [show n - 4 = (n - 2) - 2 by omega, Nat.choose_symm (by omega),
        Nat.choose_two_right, show n - 2 - 1 = n - 3 by omega]
    have hdiv2 : 2 ∣ (n - 2) * (n - 3) := by
      rcases Nat.even_or_odd (n - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n - 3), by rw [hk]; ring⟩
      · have hev : Even (n - 3) := by
          have : n - 3 = 2 * k := by omega
          exact ⟨k, by omega⟩
        rcases hev with ⟨m, hm⟩
        exact ⟨(n - 2) * m, by rw [hm]; ring⟩
    rw [hsplit, Nat.choose_self, hch2, Nat.cast_div hdiv2 (by norm_num),
      show n - 2 = (n - 3) + 1 by omega, Nat.choose_succ_self_right,
      show n - 3 + 1 = n - 2 by omega, hQ1, hQ2, hQ3]
    have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hn3_cast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    push_cast
    rw [hn2_cast, hn3_cast]
    ring

private lemma coeff_2n_sub_2_adjMatrix_dihedral {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    [DecidableRel (zmodPowerGraph n).Adj] :
    ((dihedralPowerAdjMatrix n ℝ).charpoly).coeff (2 * n - 2) =
      -((n : ℝ) + (((Finset.univ.powersetCard 2 : Finset (Finset (ZMod n))).filter
        (fun s ↦ ∃ i j : ZMod n, s = {i, j} ∧
          (zmodPowerGraph n).Adj (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))).card : ℝ)) :=
by
  classical
  have hcard : Fintype.card (DihedralGroup n) = 2 * n := DihedralGroup.card
  have hk : 2 ≤ Fintype.card (DihedralGroup n) := by omega
  rw [show 2 * n - 2 = Fintype.card (DihedralGroup n) - 2 by omega,
    Matrix.charpoly_coeff_eq_sum_minors _ 2 hk]
  have hpow : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hpow, one_mul]
  have hdet : ∀ s ∈ (Finset.univ : Finset (DihedralGroup n)).powersetCard 2,
      ((dihedralPowerAdjMatrix n ℝ).submatrix (Subtype.val : s → DihedralGroup n)
        (Subtype.val : s → DihedralGroup n)).det =
        if ∃ u v : DihedralGroup n, s = {u, v} ∧ (dihedralPowerGraph n).Adj u v
        then -1 else 0 := by
    intro s hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    let e : Fin 2 ≃ ({u, v} : Finset (DihedralGroup n)) :=
      { toFun := fun k ↦ if k = 0 then ⟨u, by simp⟩ else ⟨v, by simp⟩
        invFun := fun x ↦ if x.1 = u then 0 else 1
        left_inv := fun k ↦ by fin_cases k <;> simp [huv.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [huv.symm] }
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]
    have h00 : (Matrix.reindex e.symm e.symm ((dihedralPowerAdjMatrix n ℝ).submatrix
        (Subtype.val : ({u, v} : Finset (DihedralGroup n)) → DihedralGroup n)
        Subtype.val)) 0 0 = 0 := by
      simp [e]
    have h11 : (Matrix.reindex e.symm e.symm ((dihedralPowerAdjMatrix n ℝ).submatrix
        (Subtype.val : ({u, v} : Finset (DihedralGroup n)) → DihedralGroup n)
        Subtype.val)) 1 1 = 0 := by
      simp [e]
    have h01 : (Matrix.reindex e.symm e.symm ((dihedralPowerAdjMatrix n ℝ).submatrix
        (Subtype.val : ({u, v} : Finset (DihedralGroup n)) → DihedralGroup n) Subtype.val)) 0 1 =
        if (dihedralPowerGraph n).Adj u v then 1 else 0 := by
      simp [e]
    have h10 : (Matrix.reindex e.symm e.symm ((dihedralPowerAdjMatrix n ℝ).submatrix
        (Subtype.val : ({u, v} : Finset (DihedralGroup n)) → DihedralGroup n) Subtype.val)) 1 0 =
        if (dihedralPowerGraph n).Adj v u then 1 else 0 := by
      simp [e]
    rw [h00, h11, h01, h10, (dihedralPowerGraph n).adj_comm v u]
    by_cases hadj : (dihedralPowerGraph n).Adj u v
    · have hex : ∃ a b : DihedralGroup n, ({u, v} : Finset (DihedralGroup n)) = {a, b} ∧
          (dihedralPowerGraph n).Adj a b := ⟨u, v, rfl, hadj⟩
      simp only [hadj, ↓reduceIte, hex, mul_one]
      norm_num
    · have hnex : ¬ ∃ a b : DihedralGroup n, ({u, v} : Finset (DihedralGroup n)) = {a, b} ∧
          (dihedralPowerGraph n).Adj a b := by
        rintro ⟨a, b, heq, hab⟩
        have ha : a ∈ ({u, v} : Finset (DihedralGroup n)) := heq ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ ({u, v} : Finset (DihedralGroup n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab.ne rfl
        · exact hadj hab
        · exact hadj hab.symm
        · exact hab.ne rfl
      simp only [hadj, ↓reduceIte, hnex, mul_zero, sub_self]
  rw [Finset.sum_congr rfl hdet]
  let P := (Finset.univ : Finset (DihedralGroup n)).powersetCard 2
  let E := P.filter fun s ↦ ∃ u v : DihedralGroup n, s = {u, v} ∧ (dihedralPowerGraph n).Adj u v
  have hsum_card : ∑ s ∈ P, (if ∃ u v : DihedralGroup n, s = {u, v} ∧
      (dihedralPowerGraph n).Adj u v then (-1 : ℝ) else 0) = -(E.card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_neg_one]
  rw [hsum_card]
  let E₁ : Finset (Finset (DihedralGroup n)) :=
    Finset.univ.image fun k : ZMod n ↦ {DihedralGroup.r 0, DihedralGroup.sr k}
  let F : Finset (Finset (ZMod n)) :=
    (Finset.univ.powersetCard 2 : Finset (Finset (ZMod n))).filter
      (fun s ↦ ∃ i j : ZMod n, s = {i, j} ∧
        (zmodPowerGraph n).Adj (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  let E₂ : Finset (Finset (DihedralGroup n)) := F.image fun s ↦ s.image DihedralGroup.r
  have hE1_card : E₁.card = n := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
      have hk1 : DihedralGroup.sr k₁ ∈ ({DihedralGroup.r 0, DihedralGroup.sr k₂} :
          Finset (DihedralGroup n)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
      rcases hk1 with h0 | h1
      · cases h0
      · exact DihedralGroup.sr.inj h1), Finset.card_univ, ZMod.card]
  have hE2_card : E₂.card = F.card := by
    refine Finset.card_image_of_injective _ fun s₁ s₂ h ↦ ?_
    ext x
    have hx1 : DihedralGroup.r x ∈ s₁.image DihedralGroup.r ↔
        DihedralGroup.r x ∈ s₂.image DihedralGroup.r := by
      rw [h]
    simpa [Finset.mem_image, DihedralGroup.r.injEq] using hx1
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hs₂
    have hsr : DihedralGroup.sr k ∈ t.image DihedralGroup.r := by rw [ht]; simp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hsr
    cases hi
  have hE_eq : E = E₁ ∪ E₂ := by
    ext s
    simp only [E, P, F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_union, E₁, E₂, Finset.mem_image, Finset.mem_univ]
    constructor
    · rintro ⟨hs2, u, v, rfl, hadj⟩
      cases u with
      | r i =>
        cases v with
        | r j =>
          refine Or.inr ⟨{i, j}, ⟨?_, i, j, rfl, (dihedralPowerGraph_adj_r_iff n i j).mp hadj⟩, ?_⟩
          · rw [Finset.card_pair]; intro hij; subst hij; exact hadj.ne rfl
          · simp [Finset.image_insert, Finset.image_singleton]
        | sr k =>
          rw [SimpleGraph.adj_comm, dihedralPowerGraph_adj_sr_r_iff] at hadj
          subst hadj
          exact Or.inl ⟨k, rfl⟩
      | sr k =>
        cases v with
        | r j =>
          rw [dihedralPowerGraph_adj_sr_r_iff] at hadj
          subst hadj
          exact Or.inl ⟨k, by rw [Finset.pair_comm]⟩
        | sr l =>
          exact absurd hadj (dihedralPowerGraph_not_adj_sr_sr k l)
    · rintro (⟨k, rfl⟩ | ⟨t, ⟨⟨ht2, i, j, rfl, hadj⟩, rfl⟩⟩)
      · refine ⟨Finset.card_pair (by intro h; cases h), DihedralGroup.r 0, DihedralGroup.sr k,
          rfl, (dihedralPowerGraph n).adj_symm ((dihedralPowerGraph_adj_sr_r_iff k 0).mpr rfl)⟩
      · refine ⟨?_, DihedralGroup.r i, DihedralGroup.r j, ?_,
          (dihedralPowerGraph_adj_r_iff n i j).mpr hadj⟩
        · rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair]
          intro h; exact hadj.ne (by rw [DihedralGroup.r.inj h])
        · simp [Finset.image_insert, Finset.image_singleton]
  have hF_congr : F.card =
      ((Finset.univ.powersetCard 2 : Finset (Finset (ZMod n))).filter
        (fun s ↦ ∃ i j : ZMod n, s = {i, j} ∧
          (zmodPowerGraph n).Adj (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))).card := by
    congr 1
  rw [hE_eq, Finset.card_union_of_disjoint hdisj, hE1_card, hE2_card, hF_congr]
  push_cast
  ring

/-- **Prime-power equivalence for Mehranian–Romdhini adjacency formula (`3 ≤ n`)**: for `n ≥ 3`,
the adjacency characteristic polynomial of `dihedralPowerGraph n` equals `mehranianAdjCharpoly n`
if and only if `IsPrimePow n`. -/
theorem charpoly_adjMatrix_dihedralPowerGraph_eq_mehranian_iff_isPrimePow {n : ℕ} (hn : 3 ≤ n) :
    let : NeZero n := ⟨by omega⟩
    (dihedralPowerAdjMatrix n ℝ).charpoly = mehranianAdjCharpoly n ↔ IsPrimePow n := by
  intro hn0
  refine ⟨fun heq ↦ ?_, fun hpp ↦ ?_⟩
  · classical
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (2 * n - 2)) heq
    rw [coeff_2n_sub_2_adjMatrix_dihedral (by omega),
      coeff_2n_sub_2_mehranianAdjCharpoly hn] at hcoeff
    let S := (Finset.univ : Finset (ZMod n)).powersetCard 2
    let F := S.filter fun s ↦ ∃ i j : ZMod n, s = {i, j} ∧
      (zmodPowerGraph n).Adj (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)
    have hF_le : F.card ≤ S.card := Finset.card_filter_le _ _
    have hS_card : S.card = n * (n - 1) / 2 := by
      simp [S, Finset.card_powersetCard, Finset.card_univ, ZMod.card, Nat.choose_two_right]
    have hdiv2 : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n - 1), by rw [hk]; ring⟩
      · exact ⟨n * k, by rw [show n - 1 = 2 * k by omega]; ring⟩
    have hF_real : (F.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
    have hS_real : (S.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [hS_card, Nat.cast_div hdiv2 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_one, Nat.cast_ofNat]
    have hcard_eq : F.card = S.card := by exact_mod_cast hF_real.trans hS_real.symm
    have hFE : F = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_eq.ge
    have htop : Group.powerGraph (Multiplicative (ZMod n)) = ⊤ := by
      ext u v
      obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective u
      obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective v
      simp only [SimpleGraph.top_adj, ne_eq, Multiplicative.ofAdd.injective.ne_iff]
      refine ⟨fun h ↦ h.ne, fun hij ↦ ?_⟩
      have hmem : ({i, j} : Finset (ZMod n)) ∈ F := by
        rw [hFE]
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
      obtain ⟨_, a, b, heq, hab⟩ := Finset.mem_filter.mp hmem
      have ha : a ∈ ({i, j} : Finset (ZMod n)) := heq ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({i, j} : Finset (ZMod n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab.ne
      · exact (zmodPowerGraph_adj n _ _).mp hab
      · exact ((zmodPowerGraph_adj n _ _).mp hab).symm
      · exact absurd rfl hab.ne
    have hnt : Nontrivial (Multiplicative (ZMod n)) := by
      rw [← Finite.one_lt_card_iff_nontrivial, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card]
      omega
    have hppZ := (Group.powerGraph_eq_top_iff_of_nontrivial.mp htop).2
    rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hppZ
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    exact charpoly_adjMatrix_dihedralPowerGraph_of_primePow hp hm

private def sigmaFinSuccEquiv {k : ℕ} (m : Fin (k + 1) → ℕ) :
    (Σ i : Fin (k + 1), Fin (m i)) ≃ Fin (m 0) ⊕ (Σ j : Fin k, Fin (m j.succ)) where
  toFun u := Fin.cases (fun a ↦ Sum.inl a) (fun j a ↦ Sum.inr ⟨j, a⟩) u.1 u.2
  invFun
    | Sum.inl a => ⟨0, a⟩
    | Sum.inr ⟨j, a⟩ => ⟨j.succ, a⟩
  left_inv u := by
    rcases u with ⟨i, a⟩
    cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (a | ⟨j, a⟩) <;> rfl

/-- The determinant of a finite block upper triangular matrix over a commutative ring equals the
product of the determinants of its diagonal square blocks. -/
theorem det_blockUpperTriangular {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (m : Fin k → ℕ)
      (B : Matrix (Σ i : Fin k, Fin (m i)) (Σ i : Fin k, Fin (m i)) R),
      (∀ i j : Fin k, j < i → ∀ a b, B ⟨i, a⟩ ⟨j, b⟩ = 0) →
      B.det =
        ∏ i : Fin k,
          (B.submatrix (fun a : Fin (m i) ↦ (⟨i, a⟩ : Σ r, Fin (m r))) (fun b ↦ ⟨i, b⟩)).det
  | 0, _, _, _ => by
    simp
  | k + 1, m, B, hB => by
    let e := sigmaFinSuccEquiv m
    let B₀₀ : Matrix (Fin (m 0)) (Fin (m 0)) R :=
      B.submatrix (fun a ↦ (⟨0, a⟩ : Σ r, Fin (m r))) (fun b ↦ ⟨0, b⟩)
    let B₀₁ : Matrix (Fin (m 0)) (Σ j : Fin k, Fin (m j.succ)) R :=
      fun a v ↦ B ⟨0, a⟩ ⟨v.1.succ, v.2⟩
    let B₁₁ : Matrix (Σ j : Fin k, Fin (m j.succ)) (Σ j : Fin k, Fin (m j.succ)) R :=
      fun u v ↦ B ⟨u.1.succ, u.2⟩ ⟨v.1.succ, v.2⟩
    have hre : Matrix.reindex e e B = Matrix.fromBlocks B₀₀ B₀₁ 0 B₁₁ := by
      ext u v
      rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
      · rfl
      · rfl
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, e, sigmaFinSuccEquiv, Equiv.coe_fn_symm_mk]
        exact hB i.succ 0 (Fin.succ_pos i) a b
      · rfl
    have hB₁₁ : ∀ i j : Fin k, j < i → ∀ a b, B₁₁ ⟨i, a⟩ ⟨j, b⟩ = 0 :=
      fun i j hij a b ↦ hB i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) a b
    rw [← Matrix.det_reindex_self e B, hre, Matrix.det_fromBlocks_zero₂₁,
      det_blockUpperTriangular (fun j : Fin k ↦ m j.succ) B₁₁ hB₁₁, Fin.prod_univ_succ]
    rfl

end PreliminaryTheorems

end Papers.arxiv_2502_19914
