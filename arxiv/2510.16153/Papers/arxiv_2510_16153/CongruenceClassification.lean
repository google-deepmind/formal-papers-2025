module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Congruence Classification, Symmetry Reduction, and Orbit Counts

This module develops the symmetry-reduction and orbit-counting theory for grid cuts and Graham
matrices in Lean under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2510_16153.complementMatrix`,
  `Papers.arxiv_2510_16153.IsGrahamMatrix.complement`,
  `Papers.arxiv_2510_16153.grahamCut`, `Papers.arxiv_2510_16153.grahamCuts`,
  `Papers.arxiv_2510_16153.grahamCutCount`,
  `Papers.arxiv_2510_16153.grahamMatrixCount_eq_two_mul_grahamCutCount`: binary complement
  involution and the $2$-to-$1$ fiber over induced Graham cuts.
- `Papers.arxiv_2510_16153.actMatrixIso`, `Papers.arxiv_2510_16153.IsGrahamMatrix.actMatrixIso`,
  `Papers.arxiv_2510_16153.rectGridGraph_aut_classification`,
  `Papers.arxiv_2510_16153.mapCutIso_induced_eq`,
  `Papers.arxiv_2510_16153.not_disjoint_walks_interleaving_boundary`,
  `Papers.arxiv_2510_16153.exists_rectSym_stipulatedGrahamMatrix`: grid automorphism action,
  planar boundary-crossing lemma, and reduction to stipulated Graham matrices.
- `Papers.arxiv_2510_16153.grahamRectSymCutCount`,
  `Papers.arxiv_2510_16153.grahamGridAutCutCount`,
  `Papers.arxiv_2510_16153.grahamRectSymCutCount_le_stipulatedGrahamCount`,
  `Papers.arxiv_2510_16153.grahamGridAutCutCount_eq_grahamRectSymCutCount_of_ne_four`,
  `Papers.arxiv_2510_16153.eqOrComp`, `Papers.arxiv_2510_16153.rectSymRel`,
  `Papers.arxiv_2510_16153.grahamRectSymSetoid_iff`,
  `Papers.arxiv_2510_16153.gridAutRel4`, `Papers.arxiv_2510_16153.grahamGridAutSetoid4_iff`,
  `Papers.arxiv_2510_16153.natCard_quotient_sub_eq_card_orbitFinset`: symmetry quotients,
  orbit inequalities, and decidable orbit characterizations for $4 \times n$ Graham matrices.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Introduction (lines 213–273, Definition 1 of
  Graham matrices and `v2` OEIS term $c_4 = 6$) and Section "The grammar" (lines 331–358,
  symmetry-breaking stipulations on $4 \times n$ Graham matrices).

## Formalization notes
- `decoupage.tex` (`arXiv:2510.16153v2`, Section "The grammar",
  lines 331–358): for $n \ge 4$, the baseline stipulations 1 and 2 permit reflected pairs of
  distinct stipulated $4 \times n$ Graham matrices representing the same symmetry class of grid cuts
  (with exact equality for $n < 4$, while at $n = 4$ `stipulatedGrahamCount 4 = 14` exceeds
  `grahamRectSymCutCount 4 = 12` and `grahamGridAutCutCount 4 = 6`;
  `grahamGridAutCutCount n = grahamRectSymCutCount n` holds for all $n \ne 4$).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Sym2

section ComplementFiber

/-- Entrywise binary complement $M \mapsto 1 - M$ on $\{0, 1\}$-valued matrices. -/
@[expose] def complementMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    Matrix (Fin m) (Fin n) (Fin 2) := fun i j ↦ 1 - M i j
/-- Definitional unfolding of `complementMatrix`. -/
lemma complementMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    complementMatrix M = fun i j ↦ 1 - M i j := rfl
/-- Entry evaluation of `complementMatrix`. -/
@[simp, grind =] lemma complementMatrix_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (i : Fin m) (j : Fin n) : complementMatrix M i j = 1 - M i j := rfl
private lemma fin2_cases' (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
/-- `complementMatrix` is an involution. -/
@[simp, grind =] lemma complementMatrix_complementMatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (Fin 2)) : complementMatrix (complementMatrix M) = M := by
  ext i j; rcases fin2_cases' (M i j) with h | h <;> simp [h]
/-- On any nonempty grid ($m, n \ge 1$), `complementMatrix M` is distinct from `M`. -/
lemma complementMatrix_ne_self {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) (Fin 2)) : complementMatrix M ≠ M := by
  intro h; have h00 := congrFun (congrFun h ⟨0, hm⟩) ⟨0, hn⟩
  rcases fin2_cases' (M ⟨0, hm⟩ ⟨0, hn⟩) with h0 | h0 <;> simp [h0] at h00
/-- The $0$-cells of `complementMatrix M` are the $1$-cells of `M`. -/
@[simp, grind =] lemma zeroCells_complementMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    zeroCells (complementMatrix M) = oneCells M := by
  ext ⟨i, j⟩; simp only [mem_zeroCells, mem_oneCells, complementMatrix_apply]
  rcases fin2_cases' (M i j) with h | h <;> simp [h]
/-- The $1$-cells of `complementMatrix M` are the $0$-cells of `M`. -/
@[simp, grind =] lemma oneCells_complementMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    oneCells (complementMatrix M) = zeroCells M := by
  ext ⟨i, j⟩; simp only [mem_oneCells, mem_zeroCells, complementMatrix_apply]
  rcases fin2_cases' (M i j) with h | h <;> simp [h]
/-- `complementMatrix` preserves `IsComplementSymmetric`. -/
lemma isComplementSymmetric_complementMatrix_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsComplementSymmetric (complementMatrix M) ↔ IsComplementSymmetric M := by
  simp only [isComplementSymmetric_def, complementMatrix_apply]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ by rw [h i j]⟩; have hij := h i j
  rcases fin2_cases' (M i j) with h1 | h1 <;> rcases fin2_cases' (M i.rev j.rev) with h2 | h2 <;>
    simp_all

/-- `complementMatrix` preserves `IsGrahamMatrix`. -/
theorem IsGrahamMatrix.complement {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)} :
    IsGrahamMatrix (complementMatrix M) ↔ IsGrahamMatrix M := by
  rw [isGrahamMatrix_def, isGrahamMatrix_def, isComplementSymmetric_complementMatrix_iff,
    zeroCells_complementMatrix, oneCells_complementMatrix]; tauto

/-- Unordered grid cut $\{Z(M), O(M)\}$ induced by a $\{0, 1\}$-matrix $M$. -/
@[expose] def grahamCut {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    Sym2 (Finset (Fin m × Fin n)) :=
  s(zeroCells M, oneCells M)

/-- Definitional unfolding of `grahamCut`. -/
lemma grahamCut_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    grahamCut M = s(zeroCells M, oneCells M) := rfl

/-- `complementMatrix` induces the same unordered cut as `M`. -/
@[simp, grind =] lemma grahamCut_complementMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    grahamCut (complementMatrix M) = grahamCut M := by
  simp only [grahamCut_def, zeroCells_complementMatrix, oneCells_complementMatrix, Sym2.eq_swap]

/-- Two $\{0, 1\}$-matrices induce the same unordered cut if and only if they are equal or
complements of one another. -/
lemma grahamCut_eq_iff {m n : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin n) (Fin 2)} :
    grahamCut M₁ = grahamCut M₂ ↔ M₁ = M₂ ∨ M₁ = complementMatrix M₂ := by
  simp only [grahamCut_def, Sym2.eq_iff]; constructor
  · rintro (⟨h0, _⟩ | ⟨h0, _⟩)
    · left; ext i j; have hm := Finset.ext_iff.mp h0 (i, j); simp only [mem_zeroCells] at hm
      rcases fin2_cases' (M₁ i j) with h1 | h1 <;> rcases fin2_cases' (M₂ i j) with h2 | h2 <;>
        simp_all
    · right; ext i j; have hm := Finset.ext_iff.mp h0 (i, j)
      simp only [mem_zeroCells, mem_oneCells, complementMatrix_apply] at hm ⊢
      rcases fin2_cases' (M₁ i j) with h1 | h1 <;> rcases fin2_cases' (M₂ i j) with h2 | h2 <;>
        simp_all
  · rintro (rfl | rfl); · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨zeroCells_complementMatrix M₂, oneCells_complementMatrix M₂⟩

/-- Computable `Finset` of unordered grid cuts induced by $m \times n$ Graham matrices. -/
@[expose] def grahamCuts (m n : ℕ) : Finset (Sym2 (Finset (Fin m × Fin n))) :=
  (grahamMatrices m n).image grahamCut

/-- Membership characterization for `grahamCuts`. -/
@[simp, grind =] lemma mem_grahamCuts {m n : ℕ} {P : Sym2 (Finset (Fin m × Fin n))} :
    P ∈ grahamCuts m n ↔
      ∃ M : Matrix (Fin m) (Fin n) (Fin 2), IsGrahamMatrix M ∧ grahamCut M = P := by
  simp [grahamCuts]

/-- Number of unordered grid cuts induced by $m \times n$ Graham matrices. -/
@[expose] def grahamCutCount (m n : ℕ) : ℕ := #(grahamCuts m n)

/-- Definitional unfolding of `grahamCutCount`. -/
lemma grahamCutCount_def (m n : ℕ) : grahamCutCount m n = #(grahamCuts m n) := rfl

/-- For $m, n \ge 1$, the map $M \mapsto \{Z(M), O(M)\}$ from $m \times n$ Graham matrices to
Graham cuts has exact $2$-element fibers $\{M, 1 - M\}$, so
$\mathrm{grahamMatrixCount}(m, n) = 2 \cdot \mathrm{grahamCutCount}(m, n)$. -/
theorem grahamMatrixCount_eq_two_mul_grahamCutCount {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    grahamMatrixCount m n = 2 * grahamCutCount m n := by
  rw [grahamMatrixCount_def, grahamCutCount_def, grahamCuts, Finset.card_eq_sum_card_fiberwise
    (f := grahamCut) (t := (grahamMatrices m n).image grahamCut)
    (fun M hM ↦ Finset.mem_image_of_mem _ hM)]
  have hfib : ∀ P ∈ (grahamMatrices m n).image grahamCut,
      #(grahamMatrices m n |>.filter fun M ↦ grahamCut M = P) = 2 := by
    intro P hP; obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hP
    have hM' : IsGrahamMatrix M := mem_grahamMatrices.mp hM
    have hset : (grahamMatrices m n |>.filter fun M' ↦ grahamCut M' = grahamCut M) =
        {M, complementMatrix M} := by
      ext M'; simp only [Finset.mem_filter, mem_grahamMatrices, grahamCut_eq_iff, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim (fun e ↦ e ▸ hM')
        (fun e ↦ e ▸ IsGrahamMatrix.complement.mpr hM'), h⟩⟩
    rw [hset, Finset.card_pair (complementMatrix_ne_self hm hn M).symm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end ComplementFiber

section GridMatrixAction

/-- Left action of a grid graph automorphism $\sigma \in \mathrm{Aut}(\Gamma_{m, n})$ on
$m \times n$ $\{0, 1\}$-matrices via $(\sigma \cdot M)_{i, j} = M_{\sigma^{-1}(i, j)}$. -/
@[expose] def actMatrixIso {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (M : Matrix (Fin m) (Fin n) (Fin 2)) : Matrix (Fin m) (Fin n) (Fin 2) :=
  fun i j ↦ M (σ.symm (i, j)).1 (σ.symm (i, j)).2

/-- Definitional unfolding of `actMatrixIso`. -/
lemma actMatrixIso_def {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    actMatrixIso σ M = fun i j ↦ M (σ.symm (i, j)).1 (σ.symm (i, j)).2 := rfl

/-- Entry evaluation of `actMatrixIso`. -/
@[simp, grind =] lemma actMatrixIso_apply {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (M : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) (j : Fin n) :
    actMatrixIso σ M i j = M (σ.symm (i, j)).1 (σ.symm (i, j)).2 := rfl

/-- The identity grid automorphism acts trivially on matrices. -/
@[simp, grind =] lemma actMatrixIso_refl {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    actMatrixIso (RelIso.refl _) M = M := rfl

/-- Composition compatibility of `actMatrixIso` under `RelIso.trans`. -/
@[simp, grind =] lemma actMatrixIso_trans {m n : ℕ}
    (σ₁ σ₂ : rectGridGraph m n ≃g rectGridGraph m n) (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    actMatrixIso σ₂ (actMatrixIso σ₁ M) = actMatrixIso (σ₁.trans σ₂) M := rfl

/-- Inverse cancellation for `actMatrixIso`. -/
@[grind =] lemma actMatrixIso_symm_apply {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    actMatrixIso σ.symm (actMatrixIso σ M) = M := by ext i j; simp

/-- Forward-after-inverse cancellation for `actMatrixIso`. -/
@[grind =] lemma actMatrixIso_apply_symm {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    actMatrixIso σ (actMatrixIso σ.symm M) = M := by ext i j; simp

/-- `actMatrixIso` commutes with entrywise complement `complementMatrix`. -/
@[simp, grind =] lemma actMatrixIso_complementMatrix {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    actMatrixIso σ (complementMatrix M) = complementMatrix (actMatrixIso σ M) := rfl

/-- `actMatrixIso σ` transforms `zeroCells M` by the image under `σ`. -/
@[simp, grind =] lemma zeroCells_actMatrixIso {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    zeroCells (actMatrixIso σ M) = (zeroCells M).map σ.toEquiv.toEmbedding := by
  ext u; rw [Finset.mem_map_equiv, mem_zeroCells, mem_zeroCells, actMatrixIso_apply]; rfl

/-- `actMatrixIso σ` transforms `oneCells M` by the image under `σ`. -/
@[simp, grind =] lemma oneCells_actMatrixIso {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    oneCells (actMatrixIso σ M) = (oneCells M).map σ.toEquiv.toEmbedding := by
  ext u; rw [Finset.mem_map_equiv, mem_oneCells, mem_oneCells, actMatrixIso_apply]; rfl

/-- The unordered cut induced by `actMatrixIso σ M` equals `mapCutIso σ` applied to the cut
induced by `M`. -/
@[grind =] lemma mapCutIso_induced_eq {m n : ℕ}
    (σ : rectGridGraph m n ≃g rectGridGraph m n) (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    s(zeroCells (actMatrixIso σ M), oneCells (actMatrixIso σ M)) =
      mapCutIso σ s(zeroCells M, oneCells M) := by
  rw [zeroCells_actMatrixIso, oneCells_actMatrixIso, mapCutIso_mk]

private lemma rectGridDist_iso' {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (u v : Fin m × Fin n) : rectGridDist (σ u) (σ v) = rectGridDist u v := by
  have hle : ∀ (f : rectGridGraph m n ≃g rectGridGraph m n) (x y : Fin m × Fin n),
      rectGridDist (f x) (f y) ≤ rectGridDist x y := fun f x y ↦ by
    obtain ⟨w, hw⟩ := (reachable_rectGridGraph x y).exists_walk_length_eq_dist
    rw [rectGridGraph_dist] at hw
    exact (rectGridDist_le_walk_length (w.map ⟨f, fun h ↦ f.map_rel_iff.mpr h⟩)).trans_eq
      ((SimpleGraph.Walk.length_map _ _).trans hw)
  exact le_antisymm (hle σ u v) (by simpa using hle σ.symm (σ u) (σ v))

/-- Complete classification of graph automorphisms of `Combinatorics.Grid.rectGridGraph` $m$ $n$
for $m, n \ge 1$: the $4$-element rectangle dihedral group for any $m, n$, together with the
$4$ transpose reflections/rotations when $m = n$. -/
theorem rectGridGraph_aut_classification {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (σ : rectGridGraph m n ≃g rectGridGraph m n) :
    (σ = RelIso.refl _ ∨ σ = rectFlipHIso m n ∨ σ = rectFlipVIso m n ∨ σ = rectRot180Iso m n) ∨
      ∃ hmn : m = n, let σ' : rectGridGraph m m ≃g rectGridGraph m m := hmn ▸ σ
        σ' = rectGridSwapIso m m ∨ σ' = (rectGridSwapIso m m).trans (rectFlipHIso m m) ∨
          σ' = (rectGridSwapIso m m).trans (rectFlipVIso m m) ∨
          σ' = (rectGridSwapIso m m).trans (rectRot180Iso m m) := by
  let o : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
  let opp : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hd_opp : rectGridDist (σ o) (σ opp) = (m - 1) + (n - 1) := by
    rw [rectGridDist_iso', rectGridDist_def]; simp [o, opp]
  have hcorner : (((σ o).1 : ℕ) = 0 ∨ ((σ o).1 : ℕ) = m - 1) ∧
      (((σ o).2 : ℕ) = 0 ∨ ((σ o).2 : ℕ) = n - 1) := by
    rw [rectGridDist_def] at hd_opp
    have := (σ o).1.isLt; have := (σ opp).1.isLt; have := (σ o).2.isLt; have := (σ opp).2.isLt
    omega
  obtain ⟨ρ, hρ_mem, hτo⟩ : ∃ ρ : rectGridGraph m n ≃g rectGridGraph m n,
      (ρ = RelIso.refl _ ∨ ρ = rectFlipHIso m n ∨ ρ = rectFlipVIso m n ∨ ρ = rectRot180Iso m n) ∧
      (σ.trans ρ) o = o := by
    have hrev : ∀ {k : ℕ} (x : Fin k), (x : ℕ) = k - 1 → (x.rev : ℕ) = 0 :=
      fun x hx ↦ by rw [Fin.val_rev, hx]; omega
    rcases hcorner with ⟨hr0 | hrm, hc0 | hcn⟩
    · exact ⟨RelIso.refl _, Or.inl rfl, Prod.ext (Fin.ext hr0) (Fin.ext hc0)⟩
    · exact ⟨rectFlipHIso m n, Or.inr (Or.inl rfl),
        Prod.ext (Fin.ext hr0) (Fin.ext (hrev (σ o).2 hcn))⟩
    · exact ⟨rectFlipVIso m n, Or.inr (Or.inr (Or.inl rfl)),
        Prod.ext (Fin.ext (hrev (σ o).1 hrm)) (Fin.ext hc0)⟩
    · exact ⟨rectRot180Iso m n, Or.inr (Or.inr (Or.inr rfl)),
        Prod.ext (Fin.ext (hrev (σ o).1 hrm)) (Fin.ext (hrev (σ o).2 hcn))⟩
  have hρ_symm : ρ.symm = ρ := by
    rcases hρ_mem with rfl | rfl | rfl | rfl <;> exact RelIso.ext fun u ↦ by simp
  let τ : rectGridGraph m n ≃g rectGridGraph m n := σ.trans ρ
  let c₁ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨0, hn⟩)
  let c₂ : Fin m × Fin n := (⟨0, hm⟩, ⟨n - 1, by omega⟩)
  let z₁ := τ c₁; let z₂ := τ c₂
  have hdc₁c₂ : rectGridDist z₁ z₂ = (m - 1) + (n - 1) := by
    change rectGridDist (τ c₁) (τ c₂) = _; rw [rectGridDist_iso', rectGridDist_def]; simp [c₁, c₂]
  have hdc₁o : rectGridDist o z₁ = m - 1 := by
    rw [← hτo, rectGridDist_iso', rectGridDist_def]; simp [o, c₁]
  have hc₁_cases : τ c₁ = c₁ ∨ (m = n ∧ (z₁.1 : ℕ) = 0 ∧ (z₁.2 : ℕ) = n - 1) := by
    rw [rectGridDist_def] at hdc₁c₂ hdc₁o; simp only [o] at hdc₁o
    have := z₁.1.isLt; have := z₂.1.isLt; have := z₁.2.isLt; have := z₂.2.isLt
    have hnum : ((z₁.1 : ℕ) = m - 1 ∧ (z₁.2 : ℕ) = 0) ∨
        (m = n ∧ (z₁.1 : ℕ) = 0 ∧ (z₁.2 : ℕ) = n - 1) := by omega
    exact hnum.elim (fun ⟨h1, h2⟩ ↦ Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))) Or.inr
  have hid_of_c₁ : ∀ (f : rectGridGraph m n ≃g rectGridGraph m n),
      f o = o → f c₁ = c₁ → f = RelIso.refl _ := fun f hfo hfc₁ ↦ RelIso.ext fun u ↦ by
    have h1 := rectGridDist_iso' f o u; have h2 := rectGridDist_iso' f c₁ u
    rw [hfo] at h1; rw [hfc₁] at h2; rcases hfu : f u with ⟨vi, vj⟩; rcases u with ⟨ui, uj⟩
    rw [hfu, rectGridDist_def, rectGridDist_def] at h1 h2; dsimp only [o, c₁] at h1 h2
    simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast] at h1 h2
    have hle1 : (ui : ℕ) ≤ (m - 1 : ℕ) := by have := ui.isLt; omega
    have hle2 : (vi : ℕ) ≤ (m - 1 : ℕ) := by have := vi.isLt; omega
    rw [← Int.ofNat_sub hle1, Int.natAbs_natCast, ← Int.ofNat_sub hle2, Int.natAbs_natCast] at h2
    have h1' : (vi : ℕ) + (vj : ℕ) = (ui : ℕ) + (uj : ℕ) := by exact_mod_cast h1
    have h2' : (m - 1 - (vi : ℕ)) + (vj : ℕ) = (m - 1 - (ui : ℕ)) + (uj : ℕ) := by
      exact_mod_cast h2
    have hvj := vj.isLt; have huj := uj.isLt
    apply Prod.ext
    · exact Fin.ext (by simp; omega)
    · exact Fin.ext (by simp; omega)
  rcases hc₁_cases with hτc₁ | ⟨hmn, hc1_1, hc1_2⟩
  · left; have hτ_eq := hid_of_c₁ τ hτo hτc₁
    have hσ_eq : σ = ρ := (RelIso.ext fun u ↦ by
      have hu := congrArg (fun f : rectGridGraph m n ≃g rectGridGraph m n ↦ ρ.symm (f u)) hτ_eq
      simpa [τ] using hu).trans hρ_symm
    rwa [← hσ_eq] at hρ_mem
  · subst hmn; right; refine ⟨rfl, ?_⟩
    let τs : rectGridGraph m m ≃g rectGridGraph m m := τ.trans (rectGridSwapIso m m)
    have hτs_eq := hid_of_c₁ τs (by change (τ o).swap = o; rw [hτo]; rfl)
      (Prod.ext (Fin.ext hc1_2) (Fin.ext hc1_1))
    have hσ_eq : σ = (rectGridSwapIso m m).trans ρ := RelIso.ext fun u ↦ by
      have hu := congrArg (fun f : rectGridGraph m m ≃g rectGridGraph m m ↦
        ρ.symm (rectGridSwapIso m m (f u))) hτs_eq
      have hu' : σ u = ρ.symm (rectGridSwapIso m m u) := by simpa [τs, τ] using hu
      rw [hu', hρ_symm]; rfl
    rcases hρ_mem with rfl | rfl | rfl | rfl <;> simp [hσ_eq, RelIso.ext_iff]

/-- Central $180^\circ$ rotation commutes with every automorphism of
`Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
lemma rectGridGraph_iso_comm_rot180 {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (u : Fin m × Fin n) : σ (rectRot180Iso m n u) = rectRot180Iso m n (σ u) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · exact Fin.elim0 u.1
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Fin.elim0 u.2
  rcases rectGridGraph_aut_classification hm hn σ with hrect | ⟨rfl, hsq⟩ <;>
    (rcases ‹_› with rfl | rfl | rfl | rfl <;> simp)

private def induceMapIso' {m n k l : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph k l)
    (S : Finset (Fin m × Fin n)) :
    (rectGridGraph m n).induce (S : Set (Fin m × Fin n)) ≃g
      (rectGridGraph k l).induce ((S.map σ.toEquiv.toEmbedding : Finset _) : Set _) where
  toFun u := ⟨σ u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
  invFun v := ⟨σ.symm v.1, by
    rcases Finset.mem_map.mp v.2 with ⟨u, hu, hu_eq⟩
    change σ u = v.1 at hu_eq; rw [← hu_eq, σ.symm_apply_apply]; exact hu⟩
  left_inv u := Subtype.ext (σ.symm_apply_apply u.1)
  right_inv v := Subtype.ext (σ.apply_symm_apply v.1)
  map_rel_iff' := σ.map_rel_iff

/-- Every automorphism of `Combinatorics.Grid.rectGridGraph` $m$ $n$ preserves `IsGrahamMatrix`. -/
theorem IsGrahamMatrix.actMatrixIso {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    (hM : IsGrahamMatrix M) (σ : rectGridGraph m n ≃g rectGridGraph m n) :
    IsGrahamMatrix (Papers.arxiv_2510_16153.actMatrixIso σ M) := by
  obtain ⟨hcs, hconn0, hconn1⟩ := hM; refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · simp only [actMatrixIso_apply]; have hcomm := rectGridGraph_iso_comm_rot180 σ.symm (i, j)
    have h1 := congrArg Prod.fst hcomm; have h2 := congrArg Prod.snd hcomm
    simp only [rectRot180Iso_apply] at h1 h2
    rw [hcs (σ.symm (i, j)).1 (σ.symm (i, j)).2, ← h1, ← h2]
  · rw [zeroCells_actMatrixIso]; exact (induceMapIso' σ (zeroCells M)).connected_iff.mp hconn0
  · rw [oneCells_actMatrixIso]; exact (induceMapIso' σ (oneCells M)).connected_iff.mp hconn1

end GridMatrixAction

section PlanarBoundaryCrossing

private def crossDart {m n : ℕ} (c r : ℕ) (d : (rectGridGraph m n).Dart) : Bool :=
  decide ((d.toProd.1.1 : ℕ) = (d.toProd.2.1 : ℕ) ∧ r < (d.toProd.1.1 : ℕ) ∧
    min (d.toProd.1.2 : ℕ) (d.toProd.2.2 : ℕ) = c ∧
    max (d.toProd.1.2 : ℕ) (d.toProd.2.2 : ℕ) = c + 1)

private def rayCrossings {m n : ℕ} {a b : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk a b) (u : Fin m × Fin n) : Bool :=
  (p.darts.map (crossDart (u.2 : ℕ) (u.1 : ℕ))).foldl Bool.xor false

private def sideParity {m n : ℕ} (c₂ : ℕ) {a b : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk a b) (u : Fin m × Fin n) : Bool :=
  Bool.xor (rayCrossings p u) (decide (c₂ ≤ (u.2 : ℕ)))

private lemma foldl_xor_init (l : List Bool) (x : Bool) :
    l.foldl Bool.xor x = Bool.xor x (l.foldl Bool.xor false) := by
  induction l generalizing x with
  | nil => simp
  | cons b t ih => simp only [List.foldl_cons, Bool.false_xor]; rw [ih, ih b, Bool.xor_assoc]

private lemma foldl_xor_telescope {V : Type*} {G : SimpleGraph V} (f : V → Bool) :
    ∀ {a b : V} (p : G.Walk a b),
      (p.darts.map fun d ↦ Bool.xor (f d.toProd.1) (f d.toProd.2)).foldl Bool.xor false =
        Bool.xor (f a) (f b)
  | _, _, .nil => by simp
  | _, _, .cons _ q => by rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.foldl_cons,
      foldl_xor_init, foldl_xor_telescope f q]; simp

private lemma foldl_xor_map_xor {α : Type*} (l : List α) (g₁ g₂ : α → Bool) :
    (l.map fun d ↦ Bool.xor (g₁ d) (g₂ d)).foldl Bool.xor false =
      Bool.xor ((l.map g₁).foldl Bool.xor false) ((l.map g₂).foldl Bool.xor false) := by
  induction l with
  | nil => rfl
  | cons d t ih =>
    simp only [List.map_cons, List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init, foldl_xor_init (t.map g₁), foldl_xor_init (t.map g₂), ih]
    simp [Bool.xor_left_comm]

private lemma not_dart_coord_of_not_mem {m n : ℕ} {a b : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk a b) {r c : ℕ} (hr : r < m) (hc : c < n)
    (hv : (⟨r, hr⟩, ⟨c, hc⟩) ∉ p.support) {d : (rectGridGraph m n).Dart} (hd : d ∈ p.darts) :
    ((d.toProd.1.1 : ℕ) ≠ r ∨ (d.toProd.1.2 : ℕ) ≠ c) ∧
      ((d.toProd.2.1 : ℕ) ≠ r ∨ (d.toProd.2.2 : ℕ) ≠ c) :=
  ⟨if h1 : (d.toProd.1.1 : ℕ) = r then Or.inr fun h2 ↦ hv
      ((Prod.ext (Fin.ext h1) (Fin.ext h2) : d.toProd.1 = (⟨r, hr⟩, ⟨c, hc⟩)) ▸
        SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p hd) else Or.inl h1,
   if h1 : (d.toProd.2.1 : ℕ) = r then Or.inr fun h2 ↦ hv
      ((Prod.ext (Fin.ext h1) (Fin.ext h2) : d.toProd.2 = (⟨r, hr⟩, ⟨c, hc⟩)) ▸
        SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts p hd) else Or.inl h1⟩

private lemma sideParity_step_down {m n : ℕ} (c₂ : ℕ) {a b : Fin m × Fin n}
    (p : (rectGridGraph m n).Walk a b) {r : ℕ} (hr : r + 1 < m) (c : Fin n)
    (hv : (⟨r + 1, hr⟩, c) ∉ p.support) :
    sideParity c₂ p (⟨r, by omega⟩, c) = sideParity c₂ p (⟨r + 1, hr⟩, c) := by
  simp only [sideParity, rayCrossings]; congr 2; refine List.map_congr_left fun d hd ↦ ?_
  obtain ⟨hd1, hd2⟩ := not_dart_coord_of_not_mem p hr c.2 hv hd
  simp only [crossDart, decide_eq_decide]
  refine ⟨fun ⟨hrow, hlt, hmin, hmax⟩ ↦ ⟨hrow, ?_, hmin, hmax⟩,
    fun ⟨hrow, hlt, hmin, hmax⟩ ↦ ⟨hrow, by omega, hmin, hmax⟩⟩
  by_cases heq : (d.toProd.1.1 : ℕ) = r + 1
  · have := hd1.resolve_left (not_not.mpr heq)
    have := hd2.resolve_left (not_not.mpr (hrow.symm.trans heq)); omega
  · omega

private lemma min_max_eq_iff (a b c : ℕ) :
    (min a b = c ∧ max a b = c + 1) ↔ ((a = c ∧ b = c + 1) ∨ (a = c + 1 ∧ b = c)) := by omega

private lemma crossDart_xor_inBox {m n : ℕ} {r : Fin m} {c : ℕ} (hc : c + 1 < n)
    {x y : Fin m × Fin n} (hadj : (rectGridGraph m n).Adj x y)
    (hx : x ≠ (r, ⟨c + 1, hc⟩)) (hy : y ≠ (r, ⟨c + 1, hc⟩)) :
    Bool.xor (crossDart c (r : ℕ) { fst := x, snd := y, adj := hadj })
        (crossDart (c + 1) (r : ℕ) { fst := x, snd := y, adj := hadj }) =
      Bool.xor (decide ((r : ℕ) < (x.1 : ℕ) ∧ (x.2 : ℕ) = c + 1))
        (decide ((r : ℕ) < (y.1 : ℕ) ∧ (y.2 : ℕ) = c + 1)) := by
  have hx' : x.1 ≠ r ∨ (x.2 : ℕ) ≠ c + 1 :=
    if h1 : x.1 = r then Or.inr fun h2 ↦ hx (Prod.ext h1 (Fin.ext h2)) else Or.inl h1
  have hy' : y.1 ≠ r ∨ (y.2 : ℕ) ≠ c + 1 :=
    if h1 : y.1 = r then Or.inr fun h2 ↦ hy (Prod.ext h1 (Fin.ext h2)) else Or.inl h1
  let d : (rectGridGraph m n).Dart := { fst := x, snd := y, adj := hadj }
  change Bool.xor (crossDart c (r : ℕ) d) (crossDart (c + 1) (r : ℕ) d) = _
  rw [rectGridGraph_adj_iff] at hadj; rcases hadj with ⟨hrow, _⟩ | ⟨hcol, _⟩
  · have hrow' : (x.1 : ℕ) = (y.1 : ℕ) := congrArg Fin.val hrow
    have hm0 := min_max_eq_iff (x.2 : ℕ) (y.2 : ℕ) c
    have hm1 := min_max_eq_iff (x.2 : ℕ) (y.2 : ℕ) (c + 1)
    cases h1 : crossDart c (r : ℕ) d <;> cases h2 : crossDart (c + 1) (r : ℕ) d <;>
      cases h3 : decide ((r : ℕ) < (x.1 : ℕ) ∧ (x.2 : ℕ) = c + 1) <;>
      cases h4 : decide ((r : ℕ) < (y.1 : ℕ) ∧ (y.2 : ℕ) = c + 1) <;>
      simp only [crossDart, d, decide_eq_true_eq, decide_eq_false_iff_not, hm0, hm1]
        at h1 h2 h3 h4 <;> first | rfl | omega
  · have hcol' : (x.2 : ℕ) = (y.2 : ℕ) := congrArg Fin.val hcol
    have h1 : crossDart c (r : ℕ) d = false := by simp [crossDart, d]; omega
    have h2 : crossDart (c + 1) (r : ℕ) d = false := by simp [crossDart, d]; omega
    have heq : decide ((r : ℕ) < (x.1 : ℕ) ∧ (x.2 : ℕ) = c + 1) =
        decide ((r : ℕ) < (y.1 : ℕ) ∧ (y.2 : ℕ) = c + 1) := by
      simp only [decide_eq_decide]
      by_cases hxr : x.1 = r; · have := hx'.resolve_left (not_not.mpr hxr); omega
      · by_cases hyr : y.1 = r; · have := hy'.resolve_left (not_not.mpr hyr); omega
        · have := fun h ↦ hxr (Fin.ext h); have := fun h ↦ hyr (Fin.ext h); omega
    rw [h1, h2, Bool.false_xor, heq, Bool.xor_self]

private lemma sideParity_step_right {m n : ℕ} (hm : 2 ≤ m) {c₀ c₂ : ℕ}
    (hc₀ : c₀ < n) (hc₂ : c₂ < n)
    (p : (rectGridGraph m n).Walk (⟨0, by omega⟩, ⟨c₀, hc₀⟩) (⟨m - 1, by omega⟩, ⟨c₂, hc₂⟩))
    (r : Fin m) {c : ℕ} (hc : c + 1 < n) (hv : (r, ⟨c + 1, hc⟩) ∉ p.support) :
    sideParity c₂ p (r, ⟨c, by omega⟩) = sideParity c₂ p (r, ⟨c + 1, hc⟩) := by
  have hxor_darts : ∀ d ∈ p.darts,
      Bool.xor (crossDart c (r : ℕ) d) (crossDart (c + 1) (r : ℕ) d) =
        Bool.xor (decide ((r : ℕ) < (d.toProd.1.1 : ℕ) ∧ (d.toProd.1.2 : ℕ) = c + 1))
          (decide ((r : ℕ) < (d.toProd.2.1 : ℕ) ∧ (d.toProd.2.2 : ℕ) = c + 1)) := fun d hd ↦
    crossDart_xor_inBox hc d.adj
      (fun h ↦ hv (h ▸ SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p hd))
      (fun h ↦ hv (h ▸ SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts p hd))
  have hray : Bool.xor (rayCrossings p (r, ⟨c, by omega⟩)) (rayCrossings p (r, ⟨c + 1, hc⟩)) =
      decide ((r : ℕ) < m - 1 ∧ c + 1 = c₂) := by
    simp only [rayCrossings]; rw [← foldl_xor_map_xor, List.map_congr_left hxor_darts,
      foldl_xor_telescope (fun x ↦ decide ((r : ℕ) < (x.1 : ℕ) ∧ (x.2 : ℕ) = c + 1)) p]
    simp [eq_comm]
  have hcol : Bool.xor (decide (c₂ ≤ c)) (decide (c₂ ≤ c + 1)) = decide (c + 1 = c₂) := by
    by_cases heq : c + 1 = c₂; · subst heq; simp
    · have h1 : decide (c₂ ≤ c) = decide (c₂ ≤ c + 1) := by simp only [decide_eq_decide]; omega
      rw [h1, Bool.xor_self]; simp [heq]
  have hnot_end : ¬ ((r : ℕ) = m - 1 ∧ c + 1 = c₂) := fun ⟨hr_eq, hc_eq⟩ ↦ hv (by
    convert SimpleGraph.Walk.end_mem_support p using 1
    exact Prod.ext (Fin.ext hr_eq) (Fin.ext hc_eq))
  have hdec_eq : decide ((r : ℕ) < m - 1 ∧ c + 1 = c₂) = decide (c + 1 = c₂) := by
    have := r.isLt; simp only [decide_eq_decide]; omega
  rw [hdec_eq] at hray; simp only [sideParity]
  cases h1 : rayCrossings p (r, ⟨c, by omega⟩) <;> cases h2 : rayCrossings p (r, ⟨c + 1, hc⟩) <;>
    cases h3 : decide (c₂ ≤ c) <;> cases h4 : decide (c₂ ≤ c + 1) <;> simp_all

private lemma sideParity_adj {m n : ℕ} (hm : 2 ≤ m) {c₀ c₂ : ℕ} (hc₀ : c₀ < n) (hc₂ : c₂ < n)
    (p : (rectGridGraph m n).Walk (⟨0, by omega⟩, ⟨c₀, hc₀⟩) (⟨m - 1, by omega⟩, ⟨c₂, hc₂⟩))
    {u v : Fin m × Fin n} (hadj : (rectGridGraph m n).Adj u v)
    (hu : u ∉ p.support) (hv : v ∉ p.support) : sideParity c₂ p u = sideParity c₂ p v := by
  rcases u with ⟨ui, uj⟩; rcases v with ⟨vi, vj⟩
  have hui := ui.isLt; have hvi := vi.isLt; have huj := uj.isLt; have hvj := vj.isLt
  rw [rectGridGraph_adj_iff] at hadj; rcases hadj with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
  · dsimp only at hrow hcol; subst hrow
    have hvj_eq : vj = ⟨(uj : ℕ) + 1, by omega⟩ := Fin.ext hcol.symm; rw [hvj_eq] at hv ⊢
    exact sideParity_step_right hm hc₀ hc₂ p ui (by omega) hv
  · dsimp only at hrow hcol; subst hrow
    have huj_eq : uj = ⟨(vj : ℕ) + 1, by omega⟩ := Fin.ext hcol.symm; rw [huj_eq] at hu ⊢
    exact (sideParity_step_right hm hc₀ hc₂ p ui (by omega) hu).symm
  · dsimp only at hrow hcol; subst hcol
    have hvi_eq : vi = ⟨(ui : ℕ) + 1, by omega⟩ := Fin.ext hrow.symm; rw [hvi_eq] at hv ⊢
    exact sideParity_step_down c₂ p (by omega) uj hv
  · dsimp only at hrow hcol; subst hcol
    have hui_eq : ui = ⟨(vi : ℕ) + 1, by omega⟩ := Fin.ext hrow.symm; rw [hui_eq] at hu ⊢
    exact (sideParity_step_down c₂ p (by omega) uj hu).symm

private lemma sideParity_bottom {m n : ℕ} (hm : 2 ≤ m) {c₀ c₂ c : ℕ}
    (hc₀ : c₀ < n) (hc₂ : c₂ < n) (hc : c < n)
    (p : (rectGridGraph m n).Walk (⟨0, by omega⟩, ⟨c₀, hc₀⟩) (⟨m - 1, by omega⟩, ⟨c₂, hc₂⟩)) :
    sideParity c₂ p (⟨m - 1, by omega⟩, ⟨c, hc⟩) = decide (c₂ ≤ c) := by
  have hray : rayCrossings p (⟨m - 1, by omega⟩, ⟨c, hc⟩) = false := by
    simp only [rayCrossings]; rw [List.map_congr_left (g := fun _ ↦ false) fun d _ ↦ by
      have := d.toProd.1.1.isLt; simp [crossDart]; omega]
    induction p.darts with | nil => rfl | cons _ _ ih => simpa using ih
  simp only [sideParity, hray, Bool.false_xor]

private lemma sideParity_top_mid {m n : ℕ} (hm : 2 ≤ m) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < n) (hc₂ : c₂ < n)
    (p : (rectGridGraph m n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨m - 1, by omega⟩, ⟨c₂, hc₂⟩))
    (hu : (⟨0, by omega⟩, ⟨c₁, hc₁⟩) ∉ p.support) :
    sideParity c₂ p (⟨0, by omega⟩, ⟨c₁, hc₁⟩) = true := by
  have hdart : ∀ d ∈ p.darts, crossDart c₁ 0 d =
      Bool.xor (decide (c₁ + 1 ≤ (d.toProd.1.2 : ℕ)))
        (decide (c₁ + 1 ≤ (d.toProd.2.2 : ℕ))) := fun d hd ↦ by
    obtain ⟨hd1', hd2'⟩ := not_dart_coord_of_not_mem p (by omega) hc₁ hu hd
    have hadj := d.adj; rw [rectGridGraph_adj_iff] at hadj; rcases hadj with ⟨hrow, _⟩ | ⟨hcol, _⟩
    · have hrow' : (d.toProd.1.1 : ℕ) = (d.toProd.2.1 : ℕ) := congrArg Fin.val hrow
      have hm0 := min_max_eq_iff (d.toProd.1.2 : ℕ) (d.toProd.2.2 : ℕ) c₁
      cases h1 : crossDart c₁ 0 d <;> cases h2 : decide (c₁ + 1 ≤ (d.toProd.1.2 : ℕ)) <;>
        cases h3 : decide (c₁ + 1 ≤ (d.toProd.2.2 : ℕ)) <;>
        simp only [crossDart, decide_eq_true_eq, decide_eq_false_iff_not, hm0]
          at h1 h2 h3 <;> first | rfl | omega
    · have hcol' : (d.toProd.1.2 : ℕ) = (d.toProd.2.2 : ℕ) := congrArg Fin.val hcol
      have h1 : crossDart c₁ 0 d = false := by simp [crossDart]; omega
      rw [h1, hcol', Bool.xor_self]
  have hray : rayCrossings p (⟨0, by omega⟩, ⟨c₁, hc₁⟩) = decide (c₁ + 1 ≤ c₂) := by
    simp only [rayCrossings]; rw [List.map_congr_left hdart,
      foldl_xor_telescope (fun x ↦ decide (c₁ + 1 ≤ (x.2 : ℕ))) p]; simp
  simp only [sideParity, hray]; by_cases hlt : c₁ + 1 ≤ c₂
  · rw [decide_eq_true hlt, decide_eq_false (by omega : ¬ (c₂ ≤ c₁))]; rfl
  · rw [decide_eq_false hlt, decide_eq_true (by omega : c₂ ≤ c₁)]; rfl

private lemma sideParity_walk_eq {m n : ℕ} (hm : 2 ≤ m) {c₀ c₂ : ℕ} (hc₀ : c₀ < n) (hc₂ : c₂ < n)
    (p : (rectGridGraph m n).Walk (⟨0, by omega⟩, ⟨c₀, hc₀⟩) (⟨m - 1, by omega⟩, ⟨c₂, hc₂⟩))
    {x y : Fin m × Fin n} (q : (rectGridGraph m n).Walk x y)
    (hq : ∀ z ∈ q.support, z ∉ p.support) : sideParity c₂ p x = sideParity c₂ p y := by
  induction q with
  | nil => rfl
  | cons hadj q ih =>
    rw [SimpleGraph.Walk.support_cons] at hq
    exact (sideParity_adj hm hc₀ hc₂ p hadj (hq _ List.mem_cons_self)
      (hq _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)))).trans
      (ih fun u hu ↦ hq u (List.mem_cons_of_mem _ hu))

/-- **Planar Boundary-Crossing Lemma**: in `Combinatorics.Grid.rectGridGraph` $m$ $n$ ($m \ge 2$),
any walk from $(0, 0)$ to a bottom-interior cell $(m - 1, c_2)$ ($0 < c_2 < n - 1$) and any walk
from $(m - 1, 0)$ to a top-interior cell $(0, c_1)$ ($0 < c_1 < n - 1$) share a vertex. -/
theorem not_disjoint_walks_interleaving_boundary {m n : ℕ} (hm : 2 ≤ m) {c₁ c₂ : ℕ}
    (hc₁_pos : 0 < c₁) (hc₁ : c₁ + 1 < n) (hc₂_pos : 0 < c₂) (hc₂ : c₂ + 1 < n)
    (p : (rectGridGraph m n).Walk
      (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨m - 1, by omega⟩, ⟨c₂, by omega⟩))
    (w : (rectGridGraph m n).Walk
      (⟨m - 1, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨c₁, by omega⟩)) :
    ∃ u : Fin m × Fin n, u ∈ p.support ∧ u ∈ w.support := by
  let _ := hc₁_pos; by_contra hdisj; push Not at hdisj
  have heq := sideParity_walk_eq hm (by omega) (by omega) p w fun z hz hzp ↦ hdisj z hzp hz
  rw [sideParity_bottom hm (by omega) (by omega) (by omega) p,
    sideParity_top_mid hm (by omega) (by omega) p
      (fun h ↦ hdisj _ h (SimpleGraph.Walk.end_mem_support w))] at heq
  simp only [decide_eq_false (by omega : ¬ (c₂ ≤ 0))] at heq; exact Bool.false_ne_true heq

private lemma exists_walk_in_set {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (hconn : ((rectGridGraph m n).induce (S : Set (Fin m × Fin n))).Connected)
    {u v : Fin m × Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : (rectGridGraph m n).Walk u v, ∀ z ∈ p.support, z ∈ S := by
  obtain ⟨q⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨q.map ⟨Subtype.val, fun h ↦ h⟩, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨⟨w, hw⟩, _, rfl⟩ := hz; exact hw

/-- If both bottom corners of an $m \times n$ ($m \ge 2$) Graham matrix are $0$, then the entire
bottom row is $0$. -/
lemma grahamMatrix_bottom_row_zero_of_corners {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {M : Matrix (Fin m) (Fin n) (Fin 2)} (hM : IsGrahamMatrix M)
    (hbl : M ⟨m - 1, by omega⟩ ⟨0, hn⟩ = 0) (hbr : M ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0) :
    ∀ j : Fin n, M ⟨m - 1, by omega⟩ j = 0 := fun j ↦ by
  by_contra hj
  have hj1 : M ⟨m - 1, by omega⟩ j = 1 := (fin2_cases' (M ⟨m - 1, by omega⟩ j)).resolve_left hj
  have := j.isLt
  have hj_pos : 0 < (j : ℕ) := by
    by_contra h0; have : j = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    rw [this, hbl] at hj1; cases hj1
  have hj_lt : (j : ℕ) + 1 < n := by
    by_contra hge; have : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this, hbr] at hj1; cases hj1
  have hrev1 : (⟨0, by omega⟩ : Fin m).rev = ⟨m - 1, by omega⟩ := by ext; simp
  have hrev2 : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := by ext; simp
  have htop0 : M ⟨0, by omega⟩ j.rev = 0 := by
    have hcs := hM.1 ⟨0, by omega⟩ j.rev; rw [hrev1, Fin.rev_rev, hj1] at hcs; exact hcs
  have htl1 : M ⟨0, by omega⟩ ⟨0, hn⟩ = 1 := by
    have hcs := hM.1 ⟨0, by omega⟩ ⟨0, hn⟩; rw [hrev1, hrev2, hbr] at hcs; exact hcs
  have hj_eq : j = ⟨(j : ℕ), j.isLt⟩ := Fin.ext rfl
  have hjrev_eq : j.rev = ⟨n - 1 - (j : ℕ), by omega⟩ := by ext; simp; omega
  obtain ⟨p, hp⟩ := exists_walk_in_set hM.2.2
    ((mem_oneCells (u := (⟨0, by omega⟩, ⟨0, hn⟩))).mpr htl1)
    ((mem_oneCells (u := (⟨m - 1, by omega⟩, ⟨(j : ℕ), j.isLt⟩))).mpr (hj_eq ▸ hj1))
  obtain ⟨w, hw⟩ := exists_walk_in_set hM.2.1
    ((mem_zeroCells (u := (⟨m - 1, by omega⟩, ⟨0, hn⟩))).mpr hbl)
    ((mem_zeroCells (u := (⟨0, by omega⟩, ⟨n - 1 - (j : ℕ), by omega⟩))).mpr (hjrev_eq ▸ htop0))
  obtain ⟨u, hup, huw⟩ := not_disjoint_walks_interleaving_boundary hm
    (by omega) (by omega) hj_pos hj_lt p w
  exact Finset.disjoint_left.mp (disjoint_zeroCells_oneCells M) (hw u huw) (hp u hup)

private lemma IsGrahamMatrix.transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    (hM : IsGrahamMatrix M) : IsGrahamMatrix M.transpose := by
  obtain ⟨hcs, hconn0, hconn1⟩ := hM
  have h0 :
      zeroCells M.transpose = (zeroCells M).map (rectGridSwapIso m n).toEquiv.toEmbedding := by
    ext ⟨i, j⟩; rw [Finset.mem_map_equiv]
    change (i, j) ∈ zeroCells M.transpose ↔ (j, i) ∈ zeroCells M
    simp [mem_zeroCells]
  have h1 :
      oneCells M.transpose = (oneCells M).map (rectGridSwapIso m n).toEquiv.toEmbedding := by
    ext ⟨i, j⟩; rw [Finset.mem_map_equiv]
    change (i, j) ∈ oneCells M.transpose ↔ (j, i) ∈ oneCells M
    simp [mem_oneCells]
  exact ⟨fun i j ↦ hcs j i,
    h0 ▸ (induceMapIso' (rectGridSwapIso m n) (zeroCells M)).connected_iff.mp hconn0,
    h1 ▸ (induceMapIso' (rectGridSwapIso m n) (oneCells M)).connected_iff.mp hconn1⟩

private lemma grahamMatrix_first_col_zero_of_corners {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    {M : Matrix (Fin m) (Fin n) (Fin 2)} (hM : IsGrahamMatrix M)
    (htl : M ⟨0, hm⟩ ⟨0, by omega⟩ = 0) (hbl : M ⟨m - 1, by omega⟩ ⟨0, by omega⟩ = 0) :
    ∀ i : Fin m, M i ⟨0, by omega⟩ = 0 := by
  let N := actMatrixIso (rectRot180Iso n m) M.transpose
  have hrev_n : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := by ext; simp; omega
  have hrev_m0 : (⟨0, hm⟩ : Fin m).rev = ⟨m - 1, by omega⟩ := by ext; simp
  have hrev_m1 : (⟨m - 1, by omega⟩ : Fin m).rev = ⟨0, hm⟩ := by ext; simp; omega
  have hbot := grahamMatrix_bottom_row_zero_of_corners hn hm
    (hM.transpose.actMatrixIso (rectRot180Iso n m))
    (by simp [hrev_n, hrev_m0, hbl]) (by simp [hrev_n, hrev_m1, htl])
  exact fun i ↦ by simpa [N, actMatrixIso_apply, rectRot180Iso_symm_apply, hrev_n] using hbot i.rev
/-- If the bottom-left corner of an $m \times n$ ($m \ge 2$) Graham matrix is $0$ and the
bottom-right corner is $1$, then the bottom row is monotone ($0$'s followed by $1$'s). -/
lemma grahamMatrix_bottom_row_monotone_of_corners {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {M : Matrix (Fin m) (Fin n) (Fin 2)} (hM : IsGrahamMatrix M)
    (hbl : M ⟨m - 1, by omega⟩ ⟨0, hn⟩ = 0) (hbr : M ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ = 1) :
    ∀ j k : Fin n, (j : ℕ) ≤ (k : ℕ) → M ⟨m - 1, by omega⟩ j = 1 → M ⟨m - 1, by omega⟩ k = 1 := by
  have hrev1 : (⟨0, by omega⟩ : Fin m).rev = ⟨m - 1, by omega⟩ := by ext; simp
  have hrev2 : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, hn⟩ := by ext; simp; omega
  have htr1 : M ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 1 := by
    have hcs := hM.1 ⟨0, by omega⟩ ⟨n - 1, by omega⟩; rw [hrev1, hrev2, hbl] at hcs; exact hcs
  intro j k hjk hj1; by_contra hk0
  have hk : M ⟨m - 1, by omega⟩ k = 0 := (fin2_cases' (M ⟨m - 1, by omega⟩ k)).resolve_right hk0
  have := j.isLt; have := k.isLt
  have hj_pos : 0 < (j : ℕ) := by
    by_contra h0; have : j = ⟨0, hn⟩ := Fin.ext (by dsimp; omega); rw [this, hbl] at hj1; cases hj1
  have hk_lt : (k : ℕ) + 1 < n := by
    by_contra hge; have : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this, hbr] at hk; cases hk
  have hjk_lt : (j : ℕ) < (k : ℕ) := by
    rcases Nat.eq_or_lt_of_le hjk with heq | hlt
    · have : j = k := Fin.ext heq; rw [this, hk] at hj1; cases hj1
    · exact hlt
  obtain ⟨p, hp⟩ := exists_walk_in_set hM.2.2
    ((mem_oneCells (u := (⟨0, by omega⟩, ⟨n - 1, by omega⟩))).mpr htr1)
    ((mem_oneCells (u := (⟨m - 1, by omega⟩, j))).mpr hj1)
  obtain ⟨w, hw⟩ := exists_walk_in_set hM.2.1
    ((mem_zeroCells (u := (⟨m - 1, by omega⟩, ⟨0, hn⟩))).mpr hbl)
    ((mem_zeroCells (u := (⟨m - 1, by omega⟩, k))).mpr hk)
  have heq := sideParity_walk_eq hm (by omega) j.isLt p w fun z hzw hzp ↦
    Finset.disjoint_left.mp (disjoint_zeroCells_oneCells M) (hw z hzw) (hp z hzp)
  rw [sideParity_bottom hm (by omega) j.isLt hn p,
    sideParity_bottom hm (by omega) j.isLt k.isLt p] at heq
  simp only [decide_eq_false (by omega : ¬ ((j : ℕ) ≤ 0)),
    decide_eq_true (by omega : (j : ℕ) ≤ (k : ℕ))] at heq
  exact Bool.false_ne_true heq
end PlanarBoundaryCrossing
section StipulationAndOrbitCounts
private lemma card_col_filter_flipH {n : ℕ} (hn : 0 < n) {M : Matrix (Fin 4) (Fin n) (Fin 2)}
    (hcs : IsComplementSymmetric M) (c : Fin 2) :
    #(Finset.univ.filter fun i : Fin 4 ↦ actMatrixIso (rectFlipHIso 4 n) M i ⟨0, hn⟩ = c) =
      #(Finset.univ.filter fun i : Fin 4 ↦ M i ⟨0, hn⟩ = 1 - c) := by
  have hrev0 : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := by ext; simp
  have heq : (Finset.univ.filter fun i : Fin 4 ↦ actMatrixIso (rectFlipHIso 4 n) M i ⟨0, hn⟩ = c) =
      (Finset.univ.filter fun i : Fin 4 ↦ M i ⟨0, hn⟩ = 1 - c).map
        ⟨Fin.rev, Fin.rev_injective⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, actMatrixIso_apply, rectFlipHIso_symm_apply, hrev0]
    refine ⟨fun hi ↦ ⟨i.rev, ?_, Fin.rev_rev i⟩, fun ⟨k, hk, heq⟩ ↦ ?_⟩
    · have h := hcs i.rev ⟨0, hn⟩; rw [Fin.rev_rev, hrev0, hi] at h
      rcases fin2_cases' (M i.rev ⟨0, hn⟩) with h1 | h1 <;> rcases fin2_cases' c with hc | hc <;>
        simp_all
    · subst heq; have h := hcs k ⟨0, hn⟩; rw [hrev0, hk] at h
      rcases fin2_cases' (M k.rev ⟨n - 1, by omega⟩) with h1 | h1 <;>
        rcases fin2_cases' c with hc | hc <;> simp_all
  rw [heq, Finset.card_map]
/-- **Stipulation Reduction Theorem**: every $4 \times n$ Graham matrix can be brought into a
stipulated $4 \times n$ Graham matrix (`IsStipulatedGrahamMatrix`) by combining at most one
rectangle dihedral symmetry from $\{1, \mathrm{flipH}, \mathrm{flipV}, \mathrm{rot180}\}$ with
the binary complement involution. -/
theorem exists_rectSym_stipulatedGrahamMatrix {n : ℕ}
    (M : Matrix (Fin 4) (Fin n) (Fin 2)) (hM : IsGrahamMatrix M) :
    ∃ σ ∈ ({RelIso.refl _, rectFlipHIso 4 n, rectFlipVIso 4 n, rectRot180Iso 4 n} :
        Set (rectGridGraph 4 n ≃g rectGridGraph 4 n)),
      ∃ b : Bool, IsStipulatedGrahamMatrix
        (if b then complementMatrix (actMatrixIso σ M) else actMatrixIso σ M) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨RelIso.refl _, Set.mem_insert _ _, false, hM,
      fun j _ ↦ Fin.elim0 j, fun j _ ↦ Fin.elim0 j⟩
  let j₀ : Fin n := ⟨0, hn⟩; let j₁ : Fin n := ⟨n - 1, by omega⟩
  have hj₀_rev : j₀.rev = j₁ := by ext; simp [j₀, j₁]
  obtain ⟨b, M₁, hM₁_eq, hM₁_graham, hbl⟩ : ∃ (b : Bool) (M₁ : Matrix (Fin 4) (Fin n) (Fin 2)),
      M₁ = (if b then complementMatrix (actMatrixIso (RelIso.refl _) M)
        else actMatrixIso (RelIso.refl _) M) ∧ IsGrahamMatrix M₁ ∧ M₁ 3 j₀ = 0 := by
    rcases fin2_cases' (M 3 j₀) with h0 | h1
    · exact ⟨false, M, rfl, hM, h0⟩
    · exact ⟨true, complementMatrix M, rfl, IsGrahamMatrix.complement.mpr hM, by simp [h1]⟩
  rcases fin2_cases' (M₁ 3 j₁) with hbr0 | hbr1
  · have hbot := grahamMatrix_bottom_row_zero_of_corners (by decide) hn hM₁_graham hbl hbr0
    by_cases hcol : #(Finset.univ.filter fun i : Fin 4 ↦ M₁ i j₀ = 1) ≤
        #(Finset.univ.filter fun i : Fin 4 ↦ M₁ i j₀ = 0)
    · refine ⟨RelIso.refl _, by simp, b, ?_⟩
      rw [← hM₁_eq]; exact ⟨hM₁_graham, fun j _ ↦ hbot j, fun j hj ↦ (Fin.ext hj : j = j₀) ▸ hcol⟩
    · let M₂ := actMatrixIso (rectFlipHIso 4 n) M₁
      have hM₂_eq : M₂ = (if b then complementMatrix (actMatrixIso (rectFlipHIso 4 n) M)
          else actMatrixIso (rectFlipHIso 4 n) M) := by subst M₁; cases b <;> simp [M₂]
      refine ⟨rectFlipHIso 4 n, by simp, b, ?_⟩; rw [← hM₂_eq]
      refine ⟨hM₁_graham.actMatrixIso _, fun j _ ↦ hbot j.rev, fun j hj ↦ ?_⟩
      have : j = j₀ := Fin.ext hj; subst this
      rw [card_col_filter_flipH hn hM₁_graham.1 1, card_col_filter_flipH hn hM₁_graham.1 0]
      exact Nat.le_of_lt (Nat.not_le.mp hcol)
  · have htl0 : M₁ 0 j₀ = 0 := by
      have hcs := hM₁_graham.1 0 j₀; have hrev0 : (0 : Fin 4).rev = 3 := rfl
      rw [hrev0, hj₀_rev, hbr1] at hcs; exact hcs
    have hcol0 : ∀ i : Fin 4, M₁ i j₀ = 0 := by
      rcases (by omega : n = 1 ∨ 2 ≤ n) with hn1 | hn2
      · intro _; have : j₀ = j₁ := by ext; simp [j₀, j₁, hn1]
        rw [this] at hbl; rw [hbl] at hbr1; cases hbr1
      · exact grahamMatrix_first_col_zero_of_corners (by decide) hn2 hM₁_graham htl0 hbl
    have hcol_maj : ∀ (N : Matrix (Fin 4) (Fin n) (Fin 2)),
        (∀ i : Fin 4, N i j₀ = 0) → StipulationFirstColZeroMajority N := fun N hN j hj ↦ by
      have : j = j₀ := Fin.ext hj; subst this
      simp [hN]
    by_cases hbot : StipulationBottomLeftHalfZero M₁
    · refine ⟨RelIso.refl _, by simp, b, ?_⟩
      rw [← hM₁_eq]; exact ⟨hM₁_graham, hbot, hcol_maj M₁ hcol0⟩
    · rw [stipulationBottomLeftHalfZero_def, not_forall] at hbot
      obtain ⟨k, hk_not⟩ := hbot; rw [not_imp] at hk_not; obtain ⟨hk_lt, hk_ne⟩ := hk_not
      have hk1 : M₁ 3 k = 1 := (fin2_cases' (M₁ 3 k)).resolve_left hk_ne
      have hmono := grahamMatrix_bottom_row_monotone_of_corners (by decide) hn hM₁_graham hbl hbr1
      let M₂ := actMatrixIso (rectFlipVIso 4 n) M₁
      have hM₂_eq : M₂ = (if b then complementMatrix (actMatrixIso (rectFlipVIso 4 n) M)
          else actMatrixIso (rectFlipVIso 4 n) M) := by subst M₁; cases b <;> simp [M₂]
      refine ⟨rectFlipVIso 4 n, by simp, b, ?_⟩; rw [← hM₂_eq]
      refine ⟨hM₁_graham.actMatrixIso _, fun j hj ↦ ?_, hcol_maj M₂ fun i ↦ hcol0 i.rev⟩
      have hrev1 : M₁ 3 j.rev = 1 := hmono k j.rev (by simp; omega) hk1
      have hcs := hM₁_graham.1 0 j
      simp only [M₂, actMatrixIso_apply, rectFlipVIso_symm_apply, show (3 : Fin 4).rev = 0 from rfl]
      rw [show (0 : Fin 4).rev = 3 from rfl] at hcs; rw [hcs, hrev1]; decide
/-- Equivalence on $4 \times n$ Graham matrices induced by entrywise complement and the
$4$-element rectangle dihedral group $\{1, \mathrm{flipH}, \mathrm{flipV}, \mathrm{rot180}\}$. -/
@[expose] def GrahamRectSymEquiv {n : ℕ} (M₁ M₂ : grahamMatrices 4 n) : Prop :=
  ∃ σ ∈ ({RelIso.refl _, rectFlipHIso 4 n, rectFlipVIso 4 n, rectRot180Iso 4 n} :
      Set (rectGridGraph 4 n ≃g rectGridGraph 4 n)), ∃ b : Bool,
    M₂.1 = (if b then complementMatrix (actMatrixIso σ M₁.1) else actMatrixIso σ M₁.1)
/-- Setoid on `grahamMatrices 4 n` modulo complement and the $4$ rectangle symmetries. -/
@[expose] def grahamRectSymSetoid (n : ℕ) : Setoid (grahamMatrices 4 n) where
  r := GrahamRectSymEquiv
  iseqv :=
    { refl := fun _ ↦ ⟨RelIso.refl _, by simp, false, rfl⟩
      symm := by
        rintro M₁ M₂ ⟨σ, hσ, b, hM₂⟩
        have hσ_symm : σ.symm = σ := by
          rcases hσ with rfl | rfl | rfl | rfl <;> exact RelIso.ext fun u ↦ by simp
        refine ⟨σ, hσ, b, ?_⟩; rw [hM₂]
        have hact : actMatrixIso σ (actMatrixIso σ M₁.1) = M₁.1 := by
          nth_rw 1 [← hσ_symm]; exact actMatrixIso_symm_apply σ M₁.1
        cases b <;> simp [hact]
      trans := by
        rintro M₁ M₂ M₃ ⟨σ₁, hσ₁, b₁, hM₂⟩ ⟨σ₂, hσ₂, b₂, hM₃⟩
        have hcomp : σ₁.trans σ₂ ∈ ({RelIso.refl _, rectFlipHIso 4 n, rectFlipVIso 4 n,
            rectRot180Iso 4 n} : Set (rectGridGraph 4 n ≃g rectGridGraph 4 n)) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ₁ hσ₂ ⊢
          rcases hσ₁ with rfl | rfl | rfl | rfl <;> rcases hσ₂ with rfl | rfl | rfl | rfl <;>
            simp [RelIso.ext_iff]
        refine ⟨σ₁.trans σ₂, hcomp, Bool.xor b₁ b₂, ?_⟩
        rw [hM₃, hM₂]; cases b₁ <;> cases b₂ <;> simp }
/-- Number of $4 \times n$ Graham cuts modulo the $4$-element rectangle symmetry group. -/
noncomputable def grahamRectSymCutCount (n : ℕ) : ℕ := Nat.card (Quotient (grahamRectSymSetoid n))
/-- Definitional unfolding of `grahamRectSymCutCount`. -/
lemma grahamRectSymCutCount_def (n : ℕ) :
    grahamRectSymCutCount n = Nat.card (Quotient (grahamRectSymSetoid n)) := by rfl
/-- Equivalence on $4 \times n$ Graham matrices induced by entrywise complement and the full
graph automorphism group of `Combinatorics.Grid.rectGridGraph` $4$ $n$. -/
@[expose] def GrahamGridAutEquiv {n : ℕ} (M₁ M₂ : grahamMatrices 4 n) : Prop :=
  ∃ (σ : rectGridGraph 4 n ≃g rectGridGraph 4 n) (b : Bool),
    M₂.1 = (if b then complementMatrix (actMatrixIso σ M₁.1) else actMatrixIso σ M₁.1)
/-- Setoid on `grahamMatrices 4 n` modulo complement and full `rectGridGraph 4 n` automorphisms. -/
@[expose] def grahamGridAutSetoid (n : ℕ) : Setoid (grahamMatrices 4 n) where
  r := GrahamGridAutEquiv
  iseqv :=
    { refl := fun _ ↦ ⟨RelIso.refl _, false, rfl⟩
      symm := by rintro M₁ M₂ ⟨σ, b, hM₂⟩; refine ⟨σ.symm, b, ?_⟩; rw [hM₂]; cases b <;> simp
      trans := by
        rintro M₁ M₂ M₃ ⟨σ₁, b₁, hM₂⟩ ⟨σ₂, b₂, hM₃⟩
        refine ⟨σ₁.trans σ₂, Bool.xor b₁ b₂, ?_⟩; rw [hM₃, hM₂]; cases b₁ <;> cases b₂ <;> simp }
/-- Number of $4 \times n$ Graham cuts modulo the full automorphism group of
`Combinatorics.Grid.rectGridGraph` $4$ $n$. -/
noncomputable def grahamGridAutCutCount (n : ℕ) : ℕ := Nat.card (Quotient (grahamGridAutSetoid n))
/-- Definitional unfolding of `grahamGridAutCutCount`. -/
lemma grahamGridAutCutCount_def (n : ℕ) :
    grahamGridAutCutCount n = Nat.card (Quotient (grahamGridAutSetoid n)) := by rfl
/-- For every $n$, `grahamRectSymCutCount n ≤ stipulatedGrahamCount n` by the stipulation
reduction theorem. -/
theorem grahamRectSymCutCount_le_stipulatedGrahamCount (n : ℕ) :
    grahamRectSymCutCount n ≤ stipulatedGrahamCount n := by
  rw [grahamRectSymCutCount_def, stipulatedGrahamCount_def, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_surjective (fun M : stipulatedGrahamMatrices n ↦
    Quotient.mk (grahamRectSymSetoid n)
      ⟨M.1, mem_grahamMatrices.mpr (mem_stipulatedGrahamMatrices.mp M.2).1⟩) fun q ↦ ?_
  obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep q
  obtain ⟨σ, hσ, b, hstip⟩ := exists_rectSym_stipulatedGrahamMatrix M (mem_grahamMatrices.mp hM)
  exact ⟨⟨_, mem_stipulatedGrahamMatrices.mpr hstip⟩,
    (Quotient.sound (⟨σ, hσ, b, rfl⟩ : GrahamRectSymEquiv ⟨M, hM⟩ _)).symm⟩
/-- For every $n \ne 4$, the full automorphism group of `Combinatorics.Grid.rectGridGraph` $4$ $n$
coincides with the $4$-element rectangle symmetry group, so
`grahamGridAutCutCount n = grahamRectSymCutCount n`. -/
theorem grahamGridAutCutCount_eq_grahamRectSymCutCount_of_ne_four {n : ℕ} (hn : n ≠ 4) :
    grahamGridAutCutCount n = grahamRectSymCutCount n := by
  rw [grahamGridAutCutCount_def, grahamRectSymCutCount_def]
  have hrel : grahamGridAutSetoid n = grahamRectSymSetoid n := by
    ext M₁ M₂; refine ⟨fun ⟨σ, b, h⟩ ↦ ?_, fun ⟨σ, hσ, b, h⟩ ↦ ⟨σ, b, h⟩⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨RelIso.refl _, by simp, b, (RelIso.ext fun u ↦ Fin.elim0 u.2 : σ = RelIso.refl _) ▸ h⟩
    · refine ⟨σ, ?_, b, h⟩
      rcases rectGridGraph_aut_classification_of_ne (by decide) hpos hn.symm σ with
        rfl | rfl | rfl | rfl <;> simp
  rw [hrel]
/-- Equivalence modulo global binary complement $M \mapsto 1 - M$. -/
@[expose] def eqOrComp {n : ℕ} (M₂ M₁ : Matrix (Fin 4) (Fin n) (Fin 2)) : Prop :=
  M₂ = M₁ ∨ M₂ = complementMatrix M₁
/-- Definitional characterization of `eqOrComp`. -/
lemma eqOrComp_iff {n : ℕ} (M₂ M₁ : Matrix (Fin 4) (Fin n) (Fin 2)) :
    eqOrComp M₂ M₁ ↔ M₂ = M₁ ∨ M₂ = complementMatrix M₁ := Iff.rfl
/-- Orbit equivalence relation on $4 \times n$ matrices under rectangle symmetries and
complement. -/
@[expose] def rectSymRel (n : ℕ) (M₁ M₂ : Matrix (Fin 4) (Fin n) (Fin 2)) : Prop :=
  eqOrComp M₂ M₁ ∨ eqOrComp M₂ (actMatrixIso (rectFlipHIso 4 n) M₁) ∨
  eqOrComp M₂ (actMatrixIso (rectFlipVIso 4 n) M₁) ∨
  eqOrComp M₂ (actMatrixIso (rectRot180Iso 4 n) M₁)
/-- Definitional characterization of `rectSymRel`. -/
lemma rectSymRel_iff (n : ℕ) (M₁ M₂ : Matrix (Fin 4) (Fin n) (Fin 2)) :
    rectSymRel n M₁ M₂ ↔
      eqOrComp M₂ M₁ ∨ eqOrComp M₂ (actMatrixIso (rectFlipHIso 4 n) M₁) ∨
      eqOrComp M₂ (actMatrixIso (rectFlipVIso 4 n) M₁) ∨
      eqOrComp M₂ (actMatrixIso (rectRot180Iso 4 n) M₁) := Iff.rfl
private instance instDecidableRectSymRel (n : ℕ) : DecidableRel (rectSymRel n) :=
  fun _ _ ↦ by unfold rectSymRel eqOrComp; infer_instance
/-- Characterization of `grahamRectSymSetoid n` in terms of `rectSymRel n`. -/
theorem grahamRectSymSetoid_iff {n : ℕ} (M₁ M₂ : grahamMatrices 4 n) :
    (grahamRectSymSetoid n).r M₁ M₂ ↔ rectSymRel n M₁.1 M₂.1 := by
  change GrahamRectSymEquiv M₁ M₂ ↔ _
  simp only [GrahamRectSymEquiv, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, actMatrixIso_refl,
    rectSymRel, eqOrComp]
/-- Orbit equivalence relation on $4 \times 4$ matrices under full grid automorphisms and
complement. -/
@[expose] def gridAutRel4 (M₁ M₂ : Matrix (Fin 4) (Fin 4) (Fin 2)) : Prop :=
  rectSymRel 4 M₁ M₂ ∨ eqOrComp M₂ (actMatrixIso (rectGridSwapIso 4 4) M₁) ∨
  eqOrComp M₂ (actMatrixIso ((rectGridSwapIso 4 4).trans (rectFlipHIso 4 4)) M₁) ∨
  eqOrComp M₂ (actMatrixIso ((rectGridSwapIso 4 4).trans (rectFlipVIso 4 4)) M₁) ∨
  eqOrComp M₂ (actMatrixIso ((rectGridSwapIso 4 4).trans (rectRot180Iso 4 4)) M₁)
/-- Definitional characterization of `gridAutRel4`. -/
lemma gridAutRel4_iff (M₁ M₂ : Matrix (Fin 4) (Fin 4) (Fin 2)) :
    gridAutRel4 M₁ M₂ ↔
      rectSymRel 4 M₁ M₂ ∨ eqOrComp M₂ (actMatrixIso (rectGridSwapIso 4 4) M₁) ∨
      eqOrComp M₂ (actMatrixIso ((rectGridSwapIso 4 4).trans (rectFlipHIso 4 4)) M₁) ∨
      eqOrComp M₂ (actMatrixIso ((rectGridSwapIso 4 4).trans (rectFlipVIso 4 4)) M₁) ∨
      eqOrComp M₂ (actMatrixIso ((rectGridSwapIso 4 4).trans (rectRot180Iso 4 4)) M₁) := Iff.rfl
private instance instDecidableGridAutRel4 : DecidableRel gridAutRel4 :=
  fun _ _ ↦ by unfold gridAutRel4 rectSymRel eqOrComp; infer_instance
/-- Characterization of `grahamGridAutSetoid 4` in terms of `gridAutRel4`. -/
theorem grahamGridAutSetoid4_iff (M₁ M₂ : grahamMatrices 4 4) :
    (grahamGridAutSetoid 4).r M₁ M₂ ↔ gridAutRel4 M₁.1 M₂.1 := by
  change GrahamGridAutEquiv M₁ M₂ ↔ _
  simp only [GrahamGridAutEquiv, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, gridAutRel4,
    rectSymRel, eqOrComp]
  refine ⟨fun ⟨σ, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases rectGridGraph_aut_classification (by decide) (by decide) σ with hrect | ⟨_, hsq⟩
    · rcases hrect with rfl | rfl | rfl | rfl <;> simp_all
    · rcases hsq with rfl | rfl | rfl | rfl <;> simp_all
  · rcases h with ((h | h | h | h) | h | h | h | h) <;>
      first | exact ⟨RelIso.refl _, by simpa using h⟩ | exact ⟨_, h⟩
/-- Cardinality of a finite setoid quotient equals the number of distinct orbit finsets. -/
theorem natCard_quotient_sub_eq_card_orbitFinset {α : Type*} [DecidableEq α]
    (S : Finset α) (s : Setoid S) (r : α → α → Prop) [DecidableRel r]
    (hr : ∀ x y : S, s.r x y ↔ r x.1 y.1) :
    Nat.card (Quotient s) = #(S.image fun x ↦ S.filter fun y ↦ r x y) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  let orbitOf : α → Finset α := fun x ↦ S.filter fun y ↦ r x y
  have horb_eq : ∀ x y : S, orbitOf x.1 = orbitOf y.1 ↔ s.r x y := fun x y ↦ by
    rw [hr]; refine ⟨fun h ↦ ?_, fun hxy ↦ ?_⟩
    · have hx : x.1 ∈ orbitOf x.1 := Finset.mem_filter.mpr ⟨x.2, (hr x x).mp (s.iseqv.refl x)⟩
      rw [h] at hx; exact (hr x y).mp (s.iseqv.symm ((hr y x).mpr (Finset.mem_filter.mp hx).2))
    · ext z; simp only [orbitOf, Finset.mem_filter]
      exact ⟨fun ⟨hz, hxz⟩ ↦ ⟨hz, (hr y ⟨z, hz⟩).mp (s.iseqv.trans
          (s.iseqv.symm ((hr x y).mpr hxy)) ((hr x ⟨z, hz⟩).mpr hxz))⟩,
        fun ⟨hz, hyz⟩ ↦ ⟨hz, (hr x ⟨z, hz⟩).mp (s.iseqv.trans ((hr x y).mpr hxy)
          ((hr y ⟨z, hz⟩).mpr hyz))⟩⟩
  refine Fintype.card_of_bijective (f := Quotient.lift (fun x : S ↦
      (⟨orbitOf x.1, Finset.mem_image_of_mem _ x.2⟩ : S.image orbitOf))
    (fun x y h ↦ Subtype.ext ((horb_eq x y).mpr h))) ⟨fun q₁ q₂ h ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
      exact Quotient.sound ((horb_eq x y).mp (congrArg Subtype.val h))
  · obtain ⟨x, hx, hTx⟩ := Finset.mem_image.mp hT; exact ⟨Quotient.mk s ⟨x, hx⟩, Subtype.ext hTx⟩

end StipulationAndOrbitCounts
end Papers.arxiv_2510_16153
