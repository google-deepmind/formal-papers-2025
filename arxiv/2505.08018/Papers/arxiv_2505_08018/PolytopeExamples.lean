module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Sebastian Degen, "The
   polytope of all $q$-rank functions", arXiv:2505.08018 (v2), https://arxiv.org/abs/2505.08018v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Paving
public import PaperLib.Combinatorics.QMatroid.Polymatroid
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2505_08018.Polytope

import PaperLib.Combinatorics.QMatroid.Duality
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-Parameter Examples and Faces of $\mathcal{P}_q^n$ and $\bar{\mathcal{P}}_q^n$

Formalization of Examples 3.3, 3.6, and 3.7 of Gianira N. Alfarano and Sebastian Degen,
*The polytope of all $q$-rank functions* (`arXiv:2505.08018v2`).

## Main declarations

- `reducedQRankPolytope_finrank_zmod2_fin2`, `reducedQRankPolytope_finrank_zmod3_fin2`,
  `reducedQRankPolytope_finrank_zmod2_fin3`, `f2Line01`, `f2Line10`, `f2Line11`, `f2N01`, `f2N10`,
  `f2N11`, `f2NTop`, `f2SixQMatroids`, `qMatroid_zmod2_fin2_eq_six`,
  `loopSpace_f2SingleLoopQMatroid`, `mem_qRankPolytope_zmod2_fin2_iff_constraints`,
  `ex33MatrixA`, `ex33VectorB`, `mem_qRankPolytope_zmod2_fin2_iff_matrix_le`,
  `pointOfQMatroid_zmod2_fin2_coords`, `qMatroid_zmod2_fin2_card`,
  `reducedQRankPolytope_zmod2_fin2_int_eq_six_and_extreme`,
  `reducedQRankPolytope_zmod2_fin2_eq_convexHull`, `reducedQRankPolytope_zmod2_fin2_extremePoints`,
  `qRankPolytope_zmod2_fin2_extremePoints`, `reducedQRankPolytope_zmod2_fin2_face_F0`,
  `reducedQRankPolytope_zmod2_fin2_face_F0_alt`, `reducedQRankPolytope_zmod2_fin2_face_F1`,
  `reducedQRankPolytope_zmod2_fin2_face_F1_dim_and_int`,
  `reducedQRankPolytope_zmod2_fin2_face_F2_1`, `reducedQRankPolytope_zmod2_fin2_face_F2_2`,
  `reducedQRankPolytope_zmod2_fin2_face_F2_3`, `reducedQRankPolytope_zmod2_fin2_face_F3_1`,
  `reducedQRankPolytope_zmod2_fin2_face_F3_2`, `reducedQRankPolytope_zmod2_fin2_face_F3_3`,
  `reducedQRankPolytope_zmod3_fin2_int_card`,
  `reducedQRankPolytope_zmod3_fin2_interior_int_empty`,
  `reducedQRankPolytope_zmod2_fin3_int_card`,
  `reducedQRankPolytope_zmod2_fin3_interior_int_empty`.

## Formalization notes

In `main.tex` (L343, L356), Example 3.3 writes
$A \in \mathbb{R}^{10 \times 5}$ and $b \in \mathbb{R}^{10}$ for the $\mathcal{H}$-representation
$A v \le b$ of $\mathcal{P}_2^2$, whereas the displayed matrix and vector have `11` rows
(`ex33MatrixA`, `ex33VectorB`, `mem_qRankPolytope_zmod2_fin2_iff_matrix_le`). At L449, Example 3.6
states that $F_{2,2}$ contains the $q$-matroid with loop space $\langle 01 \rangle$ and $F_{2,3}$
contains the $q$-matroid with loop space $\langle 10 \rangle$. Under the paper's subspace order
$\langle 01 \rangle \preceq \langle 10 \rangle \preceq \langle 11 \rangle \prec E$ (L407),
$F_{2,2} = \bar{\mathcal{P}}_2^2 \cap \{v_1 + v_3 = 2\}$ contains the loop-space
$\langle 10 \rangle$ point $(1, 0, 1, 1)$ rather than $(0, 1, 1, 1)$, while
$F_{2,3} = \bar{\mathcal{P}}_2^2 \cap \{v_2 + v_3 = 2\}$ contains the loop-space
$\langle 01 \rangle$ point $(0, 1, 1, 1)$ rather than $(1, 0, 1, 1)$
(`reducedQRankPolytope_zmod2_fin2_face_F2_2`, `reducedQRankPolytope_zmod2_fin2_face_F2_3`).
-/

public section

namespace Papers.arxiv_2505_08018

open Combinatorics Submodule

/-! ### 5. Small Parameters and Faces of $\bar{\mathcal{P}}_2^2$ (Examples 3.3, 3.6, and 3.7) -/

section Examples
/-- Example 3.6 (L407): $|\mathcal{L}(\mathbb{F}_2^2)| = 5$ and
$\dim(\bar{\mathcal{P}}_2^2) = 4$. -/
theorem reducedQRankPolytope_finrank_zmod2_fin2 :
    Module.finrank ℝ (vectorSpan ℝ (reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2))) = 4 := by
  rw [reducedQRankPolytope_finrank_vectorSpan, card_nonzeroSubspace_eq_sub_one,
    card_submodule, ZMod.card, Module.finrank_fin_fun]; decide
/-- Example 3.7 (L468–469): $\dim(\bar{\mathcal{P}}_3^2) = 5$. -/
theorem reducedQRankPolytope_finrank_zmod3_fin2 :
    Module.finrank ℝ (vectorSpan ℝ (reducedQRankPolytope (ZMod 3) (Fin 2 → ZMod 3))) = 5 := by
  rw [reducedQRankPolytope_finrank_vectorSpan, card_nonzeroSubspace_eq_sub_one,
    card_submodule, ZMod.card, Module.finrank_fin_fun]; decide
/-- Example 3.7 (L468–469): $\dim(\bar{\mathcal{P}}_2^3) = 15$. -/
theorem reducedQRankPolytope_finrank_zmod2_fin3 :
    Module.finrank ℝ (vectorSpan ℝ (reducedQRankPolytope (ZMod 2) (Fin 3 → ZMod 2))) = 15 := by
  rw [reducedQRankPolytope_finrank_vectorSpan, card_nonzeroSubspace_eq_sub_one,
    card_submodule, ZMod.card, Module.finrank_fin_fun]; decide
/-- Line $\langle 01 \rangle$ in $\mathbb{F}_2^2$ (Examples 3.3 and 3.6). -/
def f2Line01 : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ (![0, 1] : Fin 2 → ZMod 2)
/-- Line $\langle 10 \rangle$ in $\mathbb{F}_2^2$ (Examples 3.3 and 3.6). -/
def f2Line10 : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ (![1, 0] : Fin 2 → ZMod 2)
/-- Line $\langle 11 \rangle$ in $\mathbb{F}_2^2$ (Examples 3.3 and 3.6). -/
def f2Line11 : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ (![1, 1] : Fin 2 → ZMod 2)
/-- Dimension of `f2Line01`. -/
theorem finrank_f2Line01 : Module.finrank (ZMod 2) f2Line01 = 1 :=
  finrank_span_singleton (by decide)
/-- Dimension of `f2Line10`. -/
theorem finrank_f2Line10 : Module.finrank (ZMod 2) f2Line10 = 1 :=
  finrank_span_singleton (by decide)
/-- Dimension of `f2Line11`. -/
theorem finrank_f2Line11 : Module.finrank (ZMod 2) f2Line11 = 1 :=
  finrank_span_singleton (by decide)
private lemma f2Line_ne {u v : Fin 2 → ZMod 2} (hu : u ≠ 0) (hne : u ≠ v) :
    ((ZMod 2) ∙ u) ≠ ((ZMod 2) ∙ v) := fun h ↦ by
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self u)
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl <;>
    first | exact hu (by simpa using hc.symm) | exact hne (by simpa using hc.symm)
private lemma eq_f2Line_of_finrank_one {X : Submodule (ZMod 2) (Fin 2 → ZMod 2)}
    (hX : Module.finrank (ZMod 2) X = 1) : X = f2Line01 ∨ X = f2Line10 ∨ X = f2Line11 := by
  obtain ⟨v, hvX, hv0⟩ : ∃ v ∈ X, v ≠ 0 := by
    by_contra! h; rw [show X = ⊥ from eq_bot_iff.mpr h, finrank_bot] at hX; omega
  have mk {w : Fin 2 → ZMod 2} (hw : w ≠ 0) (heq : v = w) : X = (ZMod 2) ∙ w :=
    (Submodule.eq_of_le_of_finrank_eq (span_le.mpr (Set.singleton_subset_iff.mpr (heq ▸ hvX)))
      ((finrank_span_singleton hw).trans hX.symm)).symm
  rcases (by decide : ∀ w : Fin 2 → ZMod 2,
      w = 0 ∨ w = ![0, 1] ∨ w = ![1, 0] ∨ w = ![1, 1]) v with rfl | rfl | rfl | rfl
  exacts [absurd rfl hv0, Or.inl (mk (by decide) rfl),
    Or.inr (Or.inl (mk (by decide) rfl)), Or.inr (Or.inr (mk (by decide) rfl))]
/-- Nonzero subspace entry for $\langle 01 \rangle$ in $\mathbb{F}_2^2$. -/
abbrev f2N01 : {X : Submodule (ZMod 2) (Fin 2 → ZMod 2) // X ≠ ⊥} :=
  ⟨f2Line01, fun h ↦ by have := finrank_f2Line01; rw [h, finrank_bot] at this; omega⟩
/-- Nonzero subspace entry for $\langle 10 \rangle$ in $\mathbb{F}_2^2$. -/
abbrev f2N10 : {X : Submodule (ZMod 2) (Fin 2 → ZMod 2) // X ≠ ⊥} :=
  ⟨f2Line10, fun h ↦ by have := finrank_f2Line10; rw [h, finrank_bot] at this; omega⟩
/-- Nonzero subspace entry for $\langle 11 \rangle$ in $\mathbb{F}_2^2$. -/
abbrev f2N11 : {X : Submodule (ZMod 2) (Fin 2 → ZMod 2) // X ≠ ⊥} :=
  ⟨f2Line11, fun h ↦ by have := finrank_f2Line11; rw [h, finrank_bot] at this; omega⟩
/-- Nonzero subspace entry for $\mathbb{F}_2^2$ (`⊤`). -/
abbrev f2NTop : {X : Submodule (ZMod 2) (Fin 2 → ZMod 2) // X ≠ ⊥} := ⟨⊤, top_ne_bot⟩
/-- Rank-`1` single-loop $q$-matroid on $\mathbb{F}_2^2$ with loop line `ℓ` (Example 3.3). -/
noncomputable def f2SingleLoopQMatroid (ℓ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
    (hℓ : Module.finrank (ZMod 2) ℓ = 1) : QMatroid (ZMod 2) (Fin 2 → ZMod 2) :=
  QMatroid.ofPavingCollection (le_rfl : 1 ≤ 1) (by rw [Module.finrank_fin_fun])
    ((QMatroid.isPavingCollection_singleton 1 ℓ).mpr hℓ)
/-- The six $q$-matroids on $\mathbb{F}_2^2$: $\mathcal{U}_{0,2}(2)$, $\mathcal{U}_{1,2}(2)$,
$\mathcal{U}_{2,2}(2)$, and the three rank-`1` single-loop $q$-matroids (Example 3.3, L360–365). -/
noncomputable def f2SixQMatroids : Set (QMatroid (ZMod 2) (Fin 2 → ZMod 2)) :=
  {QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 0, QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1,
   QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2, f2SingleLoopQMatroid f2Line11 finrank_f2Line11,
   f2SingleLoopQMatroid f2Line10 finrank_f2Line10, f2SingleLoopQMatroid f2Line01 finrank_f2Line01}
private abbrev S2 := Submodule (ZMod 2) (Fin 2 → ZMod 2)
private abbrev N2 := {X : Submodule (ZMod 2) (Fin 2 → ZMod 2) // X ≠ ⊥}
private abbrev P2 := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
private noncomputable abbrev u2 (k : ℕ) := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) k
private abbrev r2 := reducedPointOfQMatroid (F := ZMod 2) (E := Fin 2 → ZMod 2)
private lemma dim2_qMatroid_eq {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (hE : Module.finrank F E = 2) (M : QMatroid F E) :
    M = QMatroid.uniform F E 0 ∨ M = QMatroid.uniform F E 1 ∨ M = QMatroid.uniform F E 2 ∨
      ∃ (ℓ : Submodule F E) (hℓ : Module.finrank F ℓ = 1),
        M = QMatroid.ofPavingCollection (le_rfl : 1 ≤ 1) (by rw [hE])
          ((QMatroid.isPavingCollection_singleton 1 ℓ).mpr hℓ) := by
  have : M.rk ⊤ ≤ 2 := by simpa [hE] using M.rk_le_finrank ⊤
  have eq_of_line {N : QMatroid F E} (ht : M.rk ⊤ = N.rk ⊤)
      (hl : ∀ ℓ : Submodule F E, Module.finrank F ℓ = 1 → M.rk ℓ = N.rk ℓ) : M = N :=
    QMatroid.ext_rk fun X ↦ by
      have : Module.finrank F X ≤ 2 := by simpa [hE] using Submodule.finrank_le X
      interval_cases hd : Module.finrank F X
      exacts [by rw [finrank_eq_zero.mp hd, M.rk_bot, N.rk_bot], hl X hd,
        by rw [Submodule.eq_top_of_finrank_eq (S := X) (by rw [hd, hE])]; exact ht]
  interval_cases hr : M.rk ⊤
  · exact Or.inl <| eq_of_line (by simp) fun _ _ ↦ by
      simp [Nat.eq_zero_of_le_zero ((M.rk_mono le_top).trans_eq hr)]
  · by_cases hall : ∀ ℓ : Submodule F E, Module.finrank F ℓ = 1 → M.rk ℓ = 1
    · exact Or.inr <| Or.inl <| eq_of_line (by simp [hE]) fun ℓ hd ↦ by
        rw [hall ℓ hd, QMatroid.uniform_rk_apply, hd, min_self]
    · push Not at hall; obtain ⟨ℓ₀, hℓ₀, hne1⟩ := hall
      have hz0 : M.rk ℓ₀ = 0 := by have := hℓ₀ ▸ M.rk_le_finrank ℓ₀; omega
      refine Or.inr <| Or.inr <| Or.inr ⟨ℓ₀, hℓ₀, eq_of_line
        (by rw [QMatroid.rk_top, QMatroid.ofPavingCollection_rank]) fun ℓ hd ↦ ?_⟩
      by_cases heq : ℓ = ℓ₀; · subst heq; simp [hz0, QMatroid.ofPavingCollection_rk_of_mem]
      · have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left fun hle ↦ heq
          (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans hle) (hd.trans hℓ₀.symm)))
        have := Submodule.finrank_le (ℓ₀ ⊔ ℓ); have hsub := M.rk_submodular ℓ₀ ℓ
        have := hd ▸ M.rk_le_finrank ℓ
        rw [Submodule.eq_top_of_finrank_eq (S := ℓ₀ ⊔ ℓ) (by rw [hE]; omega), hr, hz0] at hsub
        rw [QMatroid.ofPavingCollection_rk_of_notMem _ _ _ heq, hd]; omega
  · refine Or.inr <| Or.inr <| Or.inl <| QMatroid.ext_rk fun X ↦ by
      have htop : M.IsIndep ⊤ := by rw [QMatroid.isIndep_def, hr, finrank_top, hE]
      rw [(htop.mono le_top).rk_eq_finrank, QMatroid.uniform_rk_apply, min_eq_right]
      simpa [hE] using Submodule.finrank_le X
private noncomputable def dim2_qMatroid_equiv {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (hE : Module.finrank F E = 2) :
    Fin 3 ⊕ {ℓ : Submodule F E // Module.finrank F ℓ = 1} ≃ QMatroid F E := by
  let g : Fin 3 ⊕ {ℓ : Submodule F E // Module.finrank F ℓ = 1} → QMatroid F E
    | Sum.inl i => QMatroid.uniform F E i.1
    | Sum.inr ℓ => QMatroid.ofPavingCollection (le_rfl : 1 ≤ 1) (by rw [hE])
        ((QMatroid.isPavingCollection_singleton 1 ℓ.1).mpr ℓ.2)
  refine Equiv.ofBijective g ⟨fun a b hij ↦ ?_, fun M ↦ ?_⟩
  · have hrk (ℓ : {ℓ : Submodule F E // Module.finrank F ℓ = 1}) : (g (Sum.inr ℓ)).rk ℓ.1 = 0 :=
      QMatroid.ofPavingCollection_rk_of_mem _ _ _ rfl
    have hne_lr (i : Fin 3) (ℓ : {ℓ : Submodule F E // Module.finrank F ℓ = 1}) :
        g (Sum.inl i) ≠ g (Sum.inr ℓ) := fun heq ↦ by
      have h := congrArg QMatroid.rank heq; fin_cases i
      · simp [g, QMatroid.uniform_rank, hE, QMatroid.ofPavingCollection_rank] at h
      · have h1 : (QMatroid.uniform F E 1).rk ℓ.1 = (g (Sum.inr ℓ)).rk ℓ.1 :=
          congrArg (fun N : QMatroid F E ↦ N.rk ℓ.1) heq
        rw [QMatroid.uniform_rk_apply, ℓ.2, hrk ℓ] at h1; omega
      · simp [g, QMatroid.uniform_rank, hE, QMatroid.ofPavingCollection_rank] at h
    rcases a with i | ℓ₁ <;> rcases b with j | ℓ₂
    · have h := congrArg QMatroid.rank hij
      simp only [g, QMatroid.uniform_rank, hE] at h; exact congrArg Sum.inl (Fin.ext (by omega))
    exacts [absurd hij (hne_lr i ℓ₂), absurd hij.symm (hne_lr j ℓ₁), by
      by_contra hne; have h1 := congrArg (fun N : QMatroid F E ↦ N.rk ℓ₁.1) hij
      have hne' : ℓ₁.1 ≠ ℓ₂.1 := Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg Sum.inr h)
      rw [hrk ℓ₁, show g (Sum.inr ℓ₂) = _ from rfl,
        QMatroid.ofPavingCollection_rk_of_notMem _ _ _ hne', ℓ₁.2, min_self] at h1; omega]
  · rcases dim2_qMatroid_eq hE M with rfl | rfl | rfl | ⟨ℓ, hℓ, rfl⟩
    exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inl 1, rfl⟩, ⟨Sum.inl 2, rfl⟩, ⟨Sum.inr ⟨ℓ, hℓ⟩, rfl⟩]
private lemma card_qMatroid_of_finrank_two {F E : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] (hE : Module.finrank F E = 2) :
    Nat.card (QMatroid F E) = 3 + qBinom (Fintype.card F) 2 1 := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  rw [← Nat.card_congr (dim2_qMatroid_equiv hE), Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_subtype, ← hE]; congr 1
  convert Submodule.card_finrank_eq (F := F) (V := E) 1
private lemma card_reducedQRankPolytope_int_eq_card_qMatroid {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] :
    Nat.card {w ∈ reducedQRankPolytope F E | ∀ X, ∃ k : ℤ, w X = k} = Nat.card (QMatroid F E) :=
  (Nat.card_congr <| Equiv.ofBijective (fun M : QMatroid F E ↦ (⟨reducedPointOfQMatroid M,
    mem_reducedQRankPolytope_int_iff_exists_qMatroid.mpr ⟨M, rfl⟩⟩ :
      {w ∈ reducedQRankPolytope F E | ∀ X, ∃ k : ℤ, w X = k}))
    ⟨fun _ _ h ↦ reducedPointOfQMatroid_injective (congrArg Subtype.val h), fun ⟨_, hw⟩ ↦
      let ⟨M, hM⟩ := mem_reducedQRankPolytope_int_iff_exists_qMatroid.mp hw
      ⟨M, Subtype.ext hM.symm⟩⟩).symm
/-- Every $q$-matroid on $\mathbb{F}_2^2$ belongs to `f2SixQMatroids` (Example 3.3, L360–365). -/
theorem qMatroid_zmod2_fin2_eq_six :
    (Set.univ : Set (QMatroid (ZMod 2) (Fin 2 → ZMod 2))) = f2SixQMatroids := by
  ext M; simp only [Set.mem_univ, true_iff, f2SixQMatroids, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases dim2_qMatroid_eq (by rw [Module.finrank_fin_fun]) M with rfl | rfl | rfl | ⟨ℓ, hℓ, rfl⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    by rcases eq_f2Line_of_finrank_one hℓ with rfl | rfl | rfl <;> tauto]
/-- There are precisely `6` $q$-matroids on $\mathbb{F}_2^2$ (Example 3.3, L360–364). -/
theorem qMatroid_zmod2_fin2_card : Nat.card (QMatroid (ZMod 2) (Fin 2 → ZMod 2)) = 6 := by
  rw [card_qMatroid_of_finrank_two (by rw [Module.finrank_fin_fun]), ZMod.card]; decide
/-- Example 3.3 (L360–365): the integer points of $\bar{\mathcal{P}}_2^2$ are precisely the six
points of `f2SixQMatroids`, and all six are extreme points of $\bar{\mathcal{P}}_2^2$. -/
theorem reducedQRankPolytope_zmod2_fin2_int_eq_six_and_extreme :
    {w ∈ reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2) | ∀ X, ∃ k : ℤ, w X = k} =
      reducedPointOfQMatroid '' f2SixQMatroids ∧
    reducedPointOfQMatroid '' f2SixQMatroids ⊆
      (reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)).extremePoints ℝ := by
  refine ⟨Set.ext fun w ↦ ?_, fun _ ⟨M, _, hM⟩ ↦ hM ▸ reducedPointOfQMatroid_mem_extremePoints M⟩
  rw [Set.mem_sep_iff, mem_reducedQRankPolytope_int_iff_exists_qMatroid,
    ← qMatroid_zmod2_fin2_eq_six, Set.image_univ, Set.mem_range]
  exact ⟨fun ⟨M, h⟩ ↦ ⟨M, h.symm⟩, fun ⟨M, h⟩ ↦ ⟨M, h.symm⟩⟩
private lemma f2Line01_ne_10 : f2Line01 ≠ f2Line10 := f2Line_ne (by decide) (by decide)
private lemma f2Line01_ne_11 : f2Line01 ≠ f2Line11 := f2Line_ne (by decide) (by decide)
private lemma f2Line10_ne_11 : f2Line10 ≠ f2Line11 := f2Line_ne (by decide) (by decide)
private lemma f2Submodule_cases (X : S2) :
    X = ⊥ ∨ X = f2Line01 ∨ X = f2Line10 ∨ X = f2Line11 ∨ X = ⊤ := by
  have : Module.finrank (ZMod 2) X ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le X
  interval_cases hd : Module.finrank (ZMod 2) X
  exacts [Or.inl (finrank_eq_zero.mp hd), by rcases eq_f2Line_of_finrank_one hd with h | h | h <;>
    tauto, Or.inr (Or.inr (Or.inr (Or.inr (Submodule.eq_top_of_finrank_eq
      (by rw [hd, Module.finrank_fin_fun])))))]
private lemma f2N_eq_cases (X : N2) : X = f2N01 ∨ X = f2N10 ∨ X = f2N11 ∨ X = f2NTop := by
  rcases f2Submodule_cases X.1 with h | h | h | h | h
  exacts [absurd h X.2, Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)),
    Or.inr (Or.inr (Or.inl (Subtype.ext h))), Or.inr (Or.inr (Or.inr (Subtype.ext h)))]
private lemma f2Lines_sup_eq_top {L₁ L₂ : S2} (h₁ : Module.finrank (ZMod 2) L₁ = 1)
    (h₂ : Module.finrank (ZMod 2) L₂ = 1) (hne : L₁ ≠ L₂) : L₁ ⊔ L₂ = ⊤ := by
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left fun hle ↦
    hne (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans hle) (h₂.trans h₁.symm)).symm)
  have := Submodule.finrank_le (L₁ ⊔ L₂)
  exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun] at *; omega)
private lemma f2Lines_inf_eq_bot {L₁ L₂ : S2} (h₁ : Module.finrank (ZMod 2) L₁ = 1)
    (h₂ : Module.finrank (ZMod 2) L₂ = 1) (hne : L₁ ≠ L₂) : L₁ ⊓ L₂ = ⊥ := by
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left fun hle ↦
    hne (Submodule.eq_of_le_of_finrank_eq (hle.trans inf_le_right) (h₁.trans h₂.symm)))
  exact finrank_eq_zero.mp (by omega)
/-- The loop space of `f2SingleLoopQMatroid ℓ hℓ` equals `ℓ` (Example 3.6, L437, L449). -/
theorem loopSpace_f2SingleLoopQMatroid (ℓ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
    (hℓ : Module.finrank (ZMod 2) ℓ = 1) : loopSpace (f2SingleLoopQMatroid ℓ hℓ) = ℓ := by
  let L := loopSpace (f2SingleLoopQMatroid ℓ hℓ)
  have hle : ℓ ≤ L :=
    (le_loopSpace_iff _ _).mpr (QMatroid.ofPavingCollection_rk_of_mem _ _ _ rfl)
  have hlt : Module.finrank (ZMod 2) L < 2 := lt_of_le_of_ne
    (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le L) fun heq ↦ by
    have h0 := rk_loopSpace (f2SingleLoopQMatroid ℓ hℓ)
    rw [show loopSpace (f2SingleLoopQMatroid ℓ hℓ) = ⊤ from Submodule.eq_top_of_finrank_eq
      (S := L) (by rw [heq, Module.finrank_fin_fun]), QMatroid.rk_top,
      f2SingleLoopQMatroid, QMatroid.ofPavingCollection_rank] at h0; omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)).symm
private lemma f2SingleLoop_rk_apply (ℓ ℓ' : S2) (hℓ : Module.finrank (ZMod 2) ℓ = 1)
    (hℓ' : Module.finrank (ZMod 2) ℓ' = 1) :
    (f2SingleLoopQMatroid ℓ hℓ).rk ℓ' = if ℓ' = ℓ then 0 else 1 := by
  by_cases h : ℓ' = ℓ
  · subst h; simp [f2SingleLoopQMatroid, QMatroid.ofPavingCollection_rk_of_mem]
  · simp [h, f2SingleLoopQMatroid,
      QMatroid.ofPavingCollection_rk_of_notMem _ _ _ (Set.mem_singleton_iff.not.mpr h), hℓ']
/-- The $11$-inequality + nonnegativity characterization of $\mathcal{P}_2^2$
(Example 3.3, L320–329). -/
theorem mem_qRankPolytope_zmod2_fin2_iff_constraints
    {v : Submodule (ZMod 2) (Fin 2 → ZMod 2) → ℝ} :
    v ∈ qRankPolytope (ZMod 2) (Fin 2 → ZMod 2) ↔
      v ⊥ = 0 ∧ 0 ≤ v f2Line01 ∧ 0 ≤ v f2Line10 ∧ 0 ≤ v f2Line11 ∧
      v f2Line01 ≤ 1 ∧ v f2Line10 ≤ 1 ∧ v f2Line11 ≤ 1 ∧
      v f2Line01 ≤ v ⊤ ∧ v f2Line10 ≤ v ⊤ ∧ v f2Line11 ≤ v ⊤ ∧ v ⊤ ≤ 2 ∧
      v ⊤ ≤ v f2Line01 + v f2Line10 ∧ v ⊤ ≤ v f2Line01 + v f2Line11 ∧
      v ⊤ ≤ v f2Line10 + v f2Line11 := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hbot := rk_bot_of_mem_qRankPolytope hv
    obtain ⟨h0, hd, hm, hs⟩ := mem_qRankPolytope_iff_constraints.mp hv
    have hsup {L₁ L₂ : S2} (h₁ : Module.finrank (ZMod 2) L₁ = 1)
        (h₂ : Module.finrank (ZMod 2) L₂ = 1) (hne : L₁ ≠ L₂) : v ⊤ ≤ v L₁ + v L₂ := by
      have := hs L₁ L₂
      rw [f2Lines_sup_eq_top h₁ h₂ hne, f2Lines_inf_eq_bot h₁ h₂ hne, hbot] at this; linarith
    exact ⟨hbot, h0 _, h0 _, h0 _, by simpa [finrank_f2Line01] using hd f2Line01,
      by simpa [finrank_f2Line10] using hd f2Line10, by simpa [finrank_f2Line11] using hd f2Line11,
      sub_nonpos.mp (hm le_top), sub_nonpos.mp (hm le_top), sub_nonpos.mp (hm le_top),
      by simpa [Module.finrank_fin_fun] using hd ⊤, hsup finrank_f2Line01 finrank_f2Line10
      f2Line01_ne_10, hsup finrank_f2Line01 finrank_f2Line11 f2Line01_ne_11,
      hsup finrank_f2Line10 finrank_f2Line11 f2Line10_ne_11⟩
  · rintro ⟨hbot, h0a, h0b, h0c, h1a, h1b, h1c, hta, htb, htc, ht2, hsab, hsac, hsbc⟩
    rw [mem_qRankPolytope_iff_irredundant_constraints]
    have fin1 (Z : S2) (hZ0 : Z ≠ ⊥) (hZt : Z ≠ ⊤) : Module.finrank (ZMod 2) Z = 1 := by
      rcases f2Submodule_cases Z with rfl | rfl | rfl | rfl | rfl
      exacts [absurd rfl hZ0, finrank_f2Line01, finrank_f2Line10, finrank_f2Line11, absurd rfl hZt]
    refine ⟨fun X ↦ by rcases f2Submodule_cases X with rfl | rfl | rfl | rfl | rfl <;> linarith,
      fun X ↦ by rcases f2Submodule_cases X with rfl | rfl | rfl | rfl | rfl <;>
        simp [finrank_f2Line01, finrank_f2Line10, finrank_f2Line11, hbot] <;> linarith,
      fun X Y hX _ hcov ↦ ?_, fun X Y hXY hYX ↦ ?_⟩
    · have := Submodule.finrank_le Y; have := Submodule.finrank_lt_finrank_of_lt hcov.lt
      have := Nat.pos_of_ne_zero fun h0' ↦ hX (finrank_eq_zero.mp h0')
      rw [Module.finrank_fin_fun] at *; have hX1 : Module.finrank (ZMod 2) X = 1 := by omega
      obtain rfl : Y = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
      rcases eq_f2Line_of_finrank_one hX1 with rfl | rfl | rfl <;> linarith
    · have hX1 := fin1 X (fun h ↦ hXY (h ▸ bot_le)) (fun h ↦ hYX (h ▸ le_top))
      have hY1 := fin1 Y (fun h ↦ hYX (h ▸ bot_le)) (fun h ↦ hXY (h ▸ le_top))
      have hne : X ≠ Y := fun heq ↦ hXY heq.le
      rw [f2Lines_sup_eq_top hX1 hY1 hne, f2Lines_inf_eq_bot hX1 hY1 hne, hbot]
      rcases eq_f2Line_of_finrank_one hX1 with rfl | rfl | rfl <;>
        rcases eq_f2Line_of_finrank_one hY1 with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | linarith
/-- Constraint matrix $A \in \mathbb{R}^{11 \times 5}$ in the $\mathcal{H}$-representation
$A v \le b$ of $\mathcal{P}_2^2 \subseteq \mathbb{R}^5$ (Example 3.3, L331–343; printed as
$10 \times 5$ in the paper). -/
def ex33MatrixA : Matrix (Fin 11) (Fin 5) ℝ :=
  ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1], ![0, 1, 0, 0, -1], ![0, 0, 1, 0, -1], ![0, 0, 0, 1, -1],
    ![0, -1, -1, 0, 1], ![0, -1, 0, -1, 1], ![0, 0, -1, -1, 1]]
/-- Unfolding lemma for `ex33MatrixA`. -/
theorem ex33MatrixA_def : ex33MatrixA =
    ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1], ![0, 1, 0, 0, -1], ![0, 0, 1, 0, -1], ![0, 0, 0, 1, -1],
      ![0, -1, -1, 0, 1], ![0, -1, 0, -1, 1], ![0, 0, -1, -1, 1]] := by rfl
/-- Right-hand side vector $b \in \mathbb{R}^{11}$ in the $\mathcal{H}$-representation
$A v \le b$ of $\mathcal{P}_2^2 \subseteq \mathbb{R}^5$ (Example 3.3, L344–356; printed in
$\mathbb{R}^{10}$ in the paper). -/
def ex33VectorB : Fin 11 → ℝ := ![0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0]
/-- Unfolding lemma for `ex33VectorB`. -/
theorem ex33VectorB_def : ex33VectorB = ![0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0] := by rfl
open scoped Matrix in
/-- Matrix $\mathcal{H}$-representation $v \ge 0,\ A v \le b$ of $\mathcal{P}_2^2 \subseteq
\mathbb{R}^5$ in the subspace order $\langle 0 \rangle \preceq \langle 01 \rangle \preceq
\langle 10 \rangle \preceq \langle 11 \rangle \preceq E$ (Example 3.3, L329–357). -/
theorem mem_qRankPolytope_zmod2_fin2_iff_matrix_le
    {v : Submodule (ZMod 2) (Fin 2 → ZMod 2) → ℝ} :
    v ∈ qRankPolytope (ZMod 2) (Fin 2 → ZMod 2) ↔
      (∀ X, 0 ≤ v X) ∧
      ∀ i : Fin 11,
        (ex33MatrixA *ᵥ ![v ⊥, v f2Line01, v f2Line10, v f2Line11, v ⊤]) i ≤ ex33VectorB i := by
  rw [mem_qRankPolytope_zmod2_fin2_iff_constraints]
  refine ⟨fun ⟨hbot, h0a, h0b, h0c, h1a, h1b, h1c, hta, htb, htc, ht2, hsab, hsac, hsbc⟩ ↦
    ⟨fun X ↦ by rcases f2Submodule_cases X with rfl | rfl | rfl | rfl | rfl <;> linarith,
      fun i ↦ by fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, ex33MatrixA, ex33VectorB] <;>
        linarith⟩,
    fun ⟨h0, hmat⟩ ↦ ?_⟩
  have hm (i : Fin 11) := hmat i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, ex33MatrixA, ex33VectorB] at hm
  exact ⟨by have := hm 0; have := h0 ⊥; simp at *; linarith, h0 f2Line01, h0 f2Line10, h0 f2Line11,
    by have := hm 1; simp at this; linarith,
    by have := hm 2; simp at this; linarith,
    by have := hm 3; simp at this; linarith,
    by have := hm 5; simp at this; linarith,
    by have := hm 6; simp at this; linarith,
    by have := hm 7; simp at this; linarith,
    by have := hm 4; simp at this; linarith,
    by have := hm 8; simp at this; linarith,
    by have := hm 9; simp at this; linarith,
    by have := hm 10; simp at this; linarith⟩
private lemma mem_reducedQRankPolytope_zmod2_fin2_iff {w : N2 → ℝ} : w ∈ P2 ↔
    0 ≤ w f2N01 ∧ 0 ≤ w f2N10 ∧ 0 ≤ w f2N11 ∧ w f2N01 ≤ 1 ∧ w f2N10 ≤ 1 ∧ w f2N11 ≤ 1 ∧
    w f2N01 ≤ w f2NTop ∧ w f2N10 ≤ w f2NTop ∧ w f2N11 ≤ w f2NTop ∧ w f2NTop ≤ 2 ∧
    w f2NTop ≤ w f2N01 + w f2N10 ∧ w f2NTop ≤ w f2N01 + w f2N11 ∧
    w f2NTop ≤ w f2N10 + w f2N11 := by
  classical
  refine ⟨fun hw ↦ ?_, fun h ↦ mem_reducedQRankPolytope_iff.mpr
    ⟨fun X ↦ if hX : X = ⊥ then 0 else w ⟨X, hX⟩, mem_qRankPolytope_zmod2_fin2_iff_constraints.mpr
      ⟨by simp, by simpa [f2N01.2, f2N10.2, f2N11.2, f2NTop.2] using h⟩,
      fun X ↦ by simp [X.2]⟩⟩
  obtain ⟨v, hv, hwv⟩ := mem_reducedQRankPolytope_iff.mp hw
  simpa only [hwv f2N01, hwv f2N10, hwv f2N11, hwv f2NTop] using
    (mem_qRankPolytope_zmod2_fin2_iff_constraints.mp hv).2
private lemma f2Six_reducedPoint_apply :
    let sl := f2SingleLoopQMatroid
    (r2 (u2 0) f2N01 = 0 ∧ r2 (u2 0) f2N10 = 0 ∧ r2 (u2 0) f2N11 = 0 ∧ r2 (u2 0) f2NTop = 0) ∧
    (r2 (u2 1) f2N01 = 1 ∧ r2 (u2 1) f2N10 = 1 ∧ r2 (u2 1) f2N11 = 1 ∧ r2 (u2 1) f2NTop = 1) ∧
    (r2 (u2 2) f2N01 = 1 ∧ r2 (u2 2) f2N10 = 1 ∧ r2 (u2 2) f2N11 = 1 ∧ r2 (u2 2) f2NTop = 2) ∧
    (r2 (sl f2Line11 finrank_f2Line11) f2N01 = 1 ∧ r2 (sl f2Line11 finrank_f2Line11) f2N10 = 1 ∧
      r2 (sl f2Line11 finrank_f2Line11) f2N11 = 0 ∧ r2 (sl f2Line11 finrank_f2Line11) f2NTop = 1) ∧
    (r2 (sl f2Line10 finrank_f2Line10) f2N01 = 1 ∧ r2 (sl f2Line10 finrank_f2Line10) f2N10 = 0 ∧
      r2 (sl f2Line10 finrank_f2Line10) f2N11 = 1 ∧ r2 (sl f2Line10 finrank_f2Line10) f2NTop = 1) ∧
    (r2 (sl f2Line01 finrank_f2Line01) f2N01 = 0 ∧ r2 (sl f2Line01 finrank_f2Line01) f2N10 = 1 ∧
      r2 (sl f2Line01 finrank_f2Line01) f2N11 = 1 ∧
      r2 (sl f2Line01 finrank_f2Line01) f2NTop = 1) := by
  simp only [reducedPointOfQMatroid_apply, QMatroid.uniform_rk_apply, f2SingleLoop_rk_apply,
    finrank_f2Line01, finrank_f2Line10, finrank_f2Line11, finrank_top, Module.finrank_fin_fun,
    f2Line01_ne_10, f2Line01_ne_11, f2Line10_ne_11, f2Line01_ne_10.symm,
    f2Line01_ne_11.symm, f2Line10_ne_11.symm, QMatroid.rk_top]
  simp [f2SingleLoopQMatroid, QMatroid.ofPavingCollection_rank]
/-- Explicit coordinate vectors of the six $q$-matroids on $\mathbb{F}_2^2$ in the order
$\langle 0 \rangle \preceq \langle 01 \rangle \preceq \langle 10 \rangle \preceq
\langle 11 \rangle \preceq E$ (Example 3.3, L360–364). -/
theorem pointOfQMatroid_zmod2_fin2_coords :
    let coord (M : QMatroid (ZMod 2) (Fin 2 → ZMod 2)) : Fin 5 → ℝ :=
      ![pointOfQMatroid M ⊥, pointOfQMatroid M f2Line01, pointOfQMatroid M f2Line10,
        pointOfQMatroid M f2Line11, pointOfQMatroid M ⊤]
    coord (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 0) = ![0, 0, 0, 0, 0] ∧
    coord (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1) = ![0, 1, 1, 1, 1] ∧
    coord (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2) = ![0, 1, 1, 1, 2] ∧
    coord (f2SingleLoopQMatroid f2Line11 finrank_f2Line11) = ![0, 1, 1, 0, 1] ∧
    coord (f2SingleLoopQMatroid f2Line10 finrank_f2Line10) = ![0, 1, 0, 1, 1] ∧
    coord (f2SingleLoopQMatroid f2Line01 finrank_f2Line01) = ![0, 0, 1, 1, 1] := by
  have h := f2Six_reducedPoint_apply; simp only [reducedPointOfQMatroid_apply] at h
  dsimp only; simp only [pointOfQMatroid_apply, QMatroid.rk_bot, Nat.cast_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp only [h]
/-- Example 3.3 (L365): $\bar{\mathcal{P}}_2^2$ equals the convex hull of the six $q$-matroid
points `reducedPointOfQMatroid '' f2SixQMatroids`. -/
theorem reducedQRankPolytope_zmod2_fin2_eq_convexHull :
    reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2) =
      convexHull ℝ (reducedPointOfQMatroid '' f2SixQMatroids) := by
  refine le_antisymm ?_ (convex_reducedQRankPolytope.convexHull_subset_iff.mpr
    fun _ ⟨M, _, hM⟩ ↦ hM ▸ reducedPointOfQMatroid_mem_reducedQRankPolytope M)
  intro w hw; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mem_reducedQRankPolytope_zmod2_fin2_iff.mp hw
  set v₁ := w f2N01; set v₂ := w f2N10; set v₃ := w f2N11; set v₄ := w f2NTop
  set c₀ := min (1 - v₁) (min (1 - v₂) (1 - v₃))
  set c₁ := c₀ + (v₁ + v₂ + v₃ - v₄) - 1; set c₂ := c₀ + v₄ - 1
  set d₁ := 1 - c₀ - v₁; set d₂ := 1 - c₀ - v₂; set d₃ := 1 - c₀ - v₃
  have hle x (h₁ : x ≤ 1 - v₁) (h₂ : x ≤ 1 - v₂) (h₃ : x ≤ 1 - v₃) := le_min h₁ (le_min h₂ h₃)
  have : 0 ≤ c₀ := hle 0 (by linarith) (by linarith) (by linarith)
  have : 1 - v₄ ≤ c₀ := hle (1 - v₄) (by linarith) (by linarith) (by linarith)
  have : 1 + v₄ - v₁ - v₂ - v₃ ≤ c₀ := hle _ (by linarith) (by linarith) (by linarith)
  have : c₀ ≤ 1 - v₁ ∧ c₀ ≤ 1 - v₂ ∧ c₀ ≤ 1 - v₃ := ⟨min_le_left _ _, (min_le_right _ _).trans
    (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let wt : Fin 6 → ℝ := ![c₀, c₁, c₂, d₃, d₂, d₁]; let sl := f2SingleLoopQMatroid
  let pts : Fin 6 → _ := ![r2 (u2 0), r2 (u2 1), r2 (u2 2), r2 (sl f2Line11 finrank_f2Line11),
    r2 (sl f2Line10 finrank_f2Line10), r2 (sl f2Line01 finrank_f2Line01)]
  have hsum : ∑ i : Fin 6, wt i = 1 := by simp [wt, Fin.sum_univ_six, c₁, c₂, d₁, d₂, d₃]; ring
  rw [← show (Finset.univ : Finset (Fin 6)).centerMass wt pts = w by
    rw [Finset.centerMass, hsum, inv_one, one_smul]; ext X
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six]
    rcases f2N_eq_cases X with rfl | rfl | rfl | rfl <;> dsimp [pts, wt, sl] <;>
      simp only [f2Six_reducedPoint_apply] <;> dsimp [c₁, c₂, d₁, d₂, d₃, v₁, v₂, v₃, v₄] <;> ring]
  exact (Finset.univ : Finset (Fin 6)).centerMass_mem_convexHull
    (fun i _ ↦ by fin_cases i <;> dsimp [wt, c₁, c₂, d₁, d₂, d₃] <;> linarith) (by linarith)
    (fun i _ ↦ by fin_cases i <;> exact ⟨_, by simp [f2SixQMatroids, sl], rfl⟩)
/-- Example 3.3 (L365): the vertex set (`extremePoints`) of $\bar{\mathcal{P}}_2^2$ consists
precisely of the six $q$-matroid points. -/
theorem reducedQRankPolytope_zmod2_fin2_extremePoints :
    (reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)).extremePoints ℝ =
      reducedPointOfQMatroid '' f2SixQMatroids := by
  refine Set.Subset.antisymm ?_ reducedQRankPolytope_zmod2_fin2_int_eq_six_and_extreme.2
  rw [reducedQRankPolytope_zmod2_fin2_eq_convexHull]; exact extremePoints_convexHull_subset
/-- Example 3.3 (L365): the vertex set (`extremePoints`) of $\mathcal{P}_2^2$ consists
precisely of the six $q$-matroid points. -/
theorem qRankPolytope_zmod2_fin2_extremePoints :
    (qRankPolytope (ZMod 2) (Fin 2 → ZMod 2)).extremePoints ℝ =
      pointOfQMatroid '' f2SixQMatroids := by
  refine Set.Subset.antisymm ?_ fun _ ⟨M, _, hM⟩ ↦ hM ▸ pointOfQMatroid_mem_extremePoints M
  intro v hv_ext; obtain ⟨hv, hext⟩ := mem_extremePoints.mp hv_ext
  let π : (Submodule (ZMod 2) (Fin 2 → ZMod 2) → ℝ) →L[ℝ] (N2 → ℝ) :=
    ContinuousLinearMap.pi fun X ↦ ContinuousLinearMap.proj X.1
  have hπ_ext : π v ∈ P2.extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨mem_reducedQRankPolytope_iff.mpr ⟨v, hv, fun _ ↦ rfl⟩,
      fun w₁ hw₁ w₂ hw₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
    obtain ⟨v₁, hv₁, h₁⟩ := mem_reducedQRankPolytope_iff.mp hw₁
    obtain ⟨v₂, hv₂, h₂⟩ := mem_reducedQRankPolytope_iff.mp hw₂
    obtain ⟨rfl, rfl⟩ := hext v₁ hv₁ v₂ hv₂ ⟨a, b, ha, hb, hab, funext fun X ↦
      if hX : X = ⊥ then by subst hX; simp [rk_bot_of_mem_qRankPolytope hv,
        rk_bot_of_mem_qRankPolytope hv₁, rk_bot_of_mem_qRankPolytope hv₂]
      else by simpa [π, h₁ ⟨X, hX⟩, h₂ ⟨X, hX⟩] using congrFun hc ⟨X, hX⟩⟩
    exact ⟨funext h₁, funext h₂⟩
  rw [reducedQRankPolytope_zmod2_fin2_extremePoints] at hπ_ext; obtain ⟨M, hM, hMeq⟩ := hπ_ext
  refine ⟨M, hM, funext fun X ↦ if hX : X = ⊥ then by simp [hX, rk_bot_of_mem_qRankPolytope hv]
    else by simpa [π] using congrFun hMeq ⟨X, hX⟩⟩
private lemma f2N_ne : f2N01 ≠ f2N10 ∧ f2N01 ≠ f2N11 ∧ f2N10 ≠ f2N11 ∧
    f2N01 ≠ f2NTop ∧ f2N10 ≠ f2NTop ∧ f2N11 ≠ f2NTop :=
  let fn {a : N2} (ha : Module.finrank (ZMod 2) a.1 = 1) : a ≠ f2NTop := fun h ↦ by
    rw [h, finrank_top, Module.finrank_fin_fun] at ha; omega
  ⟨fun h ↦ f2Line01_ne_10 (congrArg Subtype.val h), fun h ↦ f2Line01_ne_11 (congrArg Subtype.val h),
   fun h ↦ f2Line10_ne_11 (congrArg Subtype.val h),
   fn finrank_f2Line01, fn finrank_f2Line10, fn finrank_f2Line11⟩
private lemma f2_sum_nonzero_eq (f : N2 → ℝ) :
    (∑ X, f X) = f f2N01 + f f2N10 + f f2N11 + f f2NTop ∧
    (∑ X ∈ Finset.univ.filter (fun X ↦ Module.finrank (ZMod 2) X.1 = 1), f X) =
      f f2N01 + f f2N10 + f f2N11 := by
  have hne := f2N_ne; classical
  have hu : (Finset.univ : Finset N2) = {f2N01, f2N10, f2N11, f2NTop} :=
    Finset.ext fun X ↦ by simpa using f2N_eq_cases X
  have hf : Finset.univ.filter (fun X : N2 ↦ Module.finrank (ZMod 2) X.1 = 1) =
      {f2N01, f2N10, f2N11} := by
    ext X; rw [Finset.mem_filter, hu]; rcases f2N_eq_cases X with rfl | rfl | rfl | rfl <;>
      simp [finrank_f2Line01, finrank_f2Line10, finrank_f2Line11, finrank_top,
        hne.2.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]
  exact ⟨by rw [hu]; simp [hne]; ring, by rw [hf]; simp [hne]; ring⟩
private lemma f2_face_finrank_eq {S : Set (N2 → ℝ)} {k : ℕ} (cs : Fin k → N2) (s : Fin k → ℝ)
    (hs : ∀ i, s i ≠ 0) (hinj : Function.Injective cs)
    (hpts : ∀ i, r2 (u2 1) + Pi.single (cs i) (s i) ∈ S) (hmem1 : r2 (u2 1) ∈ S)
    (hsub : ∀ w ∈ S, ∀ X, X ∉ Set.range cs → w X = 1) :
    Module.finrank ℝ (vectorSpan ℝ S) = k := by
  let v : Fin k → N2 → ℝ := fun i ↦ Pi.single (cs i) (s i)
  have hspan : vectorSpan ℝ S = Submodule.span ℝ (Set.range v) := by
    rw [vectorSpan_def]; refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr <|
      Set.range_subset_iff.mpr fun i ↦ by
        simpa [v, vsub_eq_sub, vectorSpan_def] using vsub_mem_vectorSpan ℝ (hpts i) hmem1)
    rintro _ ⟨x, hx, y, hy, rfl⟩; change x -ᵥ y ∈ _
    rw [show x -ᵥ y = ∑ i, ((x (cs i) - y (cs i)) / s i) • v i by
      ext X; simp only [vsub_eq_sub, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hX : X ∈ Set.range cs
      · obtain ⟨j, rfl⟩ := hX; rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [v, hinj.ne h])
          (by simp)]; simp [v, hs j]
      · rw [hsub x hx X hX, hsub y hy X hX, sub_self]; exact (Finset.sum_eq_zero fun i _ ↦ by
          simp [v, show X ≠ cs i from fun h ↦ hX ⟨i, h.symm⟩]).symm]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h := congrFun hc (cs i); simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, v] at h; rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hinj.ne hji])
      (by simp)] at h; simpa [hs i] using h
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
private lemma f2_uniform1_apply (X : N2) : r2 (u2 1) X = 1 := by
  have : 1 ≤ Module.finrank (ZMod 2) X.1 := Nat.pos_of_ne_zero fun h ↦ X.2 (finrank_eq_zero.mp h)
  simp [reducedPointOfQMatroid_apply, QMatroid.uniform_rk_apply, min_eq_left this]
private lemma f2N_fin1 {X : N2} (hX : X ≠ f2NTop) : Module.finrank (ZMod 2) X.1 = 1 := by
  rcases f2N_eq_cases X with rfl | rfl | rfl | rfl
  exacts [finrank_f2Line01, finrank_f2Line10, finrank_f2Line11, absurd rfl hX]
private lemma f2_u1_add_single_top : r2 (u2 1) + Pi.single f2NTop 1 = r2 (u2 2) := by
  ext y; rw [Pi.add_apply, f2_uniform1_apply]; simp only [reducedPointOfQMatroid_apply]
  by_cases hy : y = f2NTop
  · subst hy; simp [QMatroid.uniform_rk_apply]; norm_num
  · simp [hy, QMatroid.uniform_rk_apply, f2N_fin1 hy]
private lemma f2_u1_add_single_ne {x : N2} (hx : x ≠ f2NTop) :
    r2 (u2 1) + Pi.single x (-1) = r2 (f2SingleLoopQMatroid x.1 (f2N_fin1 hx)) := by
  ext y; rw [Pi.add_apply, f2_uniform1_apply]; simp only [reducedPointOfQMatroid_apply]
  by_cases hy : y = f2NTop
  · subst hy; simp [hx.symm, f2SingleLoopQMatroid, QMatroid.ofPavingCollection_rank]
  · by_cases hyx : y = x
    · subst hyx; simp [f2SingleLoop_rk_apply _ _ (f2N_fin1 hx) (f2N_fin1 hx)]
    · simp [hyx, f2SingleLoop_rk_apply _ _ (f2N_fin1 hx) (f2N_fin1 hy), Subtype.coe_ne_coe.mpr hyx]
private lemma int_reducedPoint {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) :
    ∀ X, ∃ k : ℤ, reducedPointOfQMatroid M X = k := fun X ↦ ⟨M.rk X.1, by simp⟩
/-- Example 3.6 (L411–415): supporting inequality $\sum_{X \ne 0} v_X \le 5$ and $0$-face
$F_0 = \{\mathrm{reducedPointOfQMatroid}(\mathcal{U}_{2,2}(2))\}$ on $\bar{\mathcal{P}}_2^2$. -/
theorem reducedQRankPolytope_zmod2_fin2_face_F0
    (w : {X : Submodule (ZMod 2) (Fin 2 → ZMod 2) // X ≠ ⊥} → ℝ) :
    (w ∈ reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2) → (∑ X, w X) ≤ 5) ∧
    ((w ∈ reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2) ∧ (∑ X, w X) = 5) ↔
      w = reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2)) := by
  have := (f2_sum_nonzero_eq w).1
  refine ⟨fun hw ↦ by obtain ⟨_, _, _, h1, h2, h3, _, _, _, h4, _⟩ :=
      mem_reducedQRankPolytope_zmod2_fin2_iff.mp hw; linarith,
    ⟨fun ⟨hw, _⟩ ↦ by
      obtain ⟨_, _, _, h1, h2, h3, _, _, _, h4, _⟩ := mem_reducedQRankPolytope_zmod2_fin2_iff.mp hw
      ext X; rcases f2N_eq_cases X with rfl | rfl | rfl | rfl <;>
        simp only [f2Six_reducedPoint_apply] <;> linarith,
     fun h ↦ h ▸ ⟨reducedPointOfQMatroid_mem_reducedQRankPolytope _, by
        rw [(f2_sum_nonzero_eq _).1]; simp only [f2Six_reducedPoint_apply]; norm_num⟩⟩⟩
/-- Example 3.6 (L415–420): $F_0$ is $0$-dimensional and admits the alternative supporting
hyperplane descriptions $v_2 + v_3 + v_4 = 4$, $v_1 + v_3 + v_4 = 4$, $v_i + v_4 = 3$
($i = 1, 2, 3$), and $v_4 = 2$ on $\bar{\mathcal{P}}_2^2$. -/
theorem reducedQRankPolytope_zmod2_fin2_face_F0_alt :
    let P := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
    let F0 := {w ∈ P | (∑ X, w X) = 5}
    Module.finrank ℝ (vectorSpan ℝ F0) = 0 ∧
    (∀ w ∈ P, w f2N10 + w f2N11 + w f2NTop ≤ 4 ∧ w f2N01 + w f2N11 + w f2NTop ≤ 4 ∧
      w f2N01 + w f2NTop ≤ 3 ∧ w f2N10 + w f2NTop ≤ 3 ∧
      w f2N11 + w f2NTop ≤ 3 ∧ w f2NTop ≤ 2) ∧
    {w ∈ P | w f2N10 + w f2N11 + w f2NTop = 4} = F0 ∧
    {w ∈ P | w f2N01 + w f2N11 + w f2NTop = 4} = F0 ∧
    {w ∈ P | w f2N01 + w f2NTop = 3} = F0 ∧ {w ∈ P | w f2N10 + w f2NTop = 3} = F0 ∧
    {w ∈ P | w f2N11 + w f2NTop = 3} = F0 ∧ {w ∈ P | w f2NTop = 2} = F0 := by
  dsimp only; refine ⟨by rw [show {w ∈ P2 | (∑ X, w X) = 5} = {r2 (u2 2)} from Set.ext fun w ↦
      (reducedQRankPolytope_zmod2_fin2_face_F0 w).2, vectorSpan_singleton, finrank_bot],
    fun w hw ↦ by
      obtain ⟨_, _, _, h1, h2, h3, _, _, _, h4, _⟩ := mem_reducedQRankPolytope_zmod2_fin2_iff.mp hw
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h4⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals ext w; simp only [Set.mem_sep_iff, (f2_sum_nonzero_eq w).1]
  all_goals refine ⟨fun ⟨hw, _⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, _⟩ ↦ ⟨hw, ?_⟩⟩ <;>
    obtain ⟨_, _, _, h1, h2, h3, _, _, _, h4, _⟩ := mem_reducedQRankPolytope_zmod2_fin2_iff.mp hw
  all_goals linarith
/-- Example 3.6 (L423–428): supporting inequality $\sum_{\dim X = 1} v_X \le 3$ and $1$-face
$F_1 = \{(1, 1, 1, v_4) \mid 1 \le v_4 \le 2\}$ on $\bar{\mathcal{P}}_2^2$. -/
theorem reducedQRankPolytope_zmod2_fin2_face_F1
    (w : {X : Submodule (ZMod 2) (Fin 2 → ZMod 2) // X ≠ ⊥} → ℝ) :
    (w ∈ reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2) →
      (∑ X ∈ Finset.univ.filter (fun X ↦ Module.finrank (ZMod 2) X.1 = 1), w X) ≤ 3) ∧
    ((w ∈ reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2) ∧
      (∑ X ∈ Finset.univ.filter (fun X ↦ Module.finrank (ZMod 2) X.1 = 1), w X) = 3) ↔
      (∀ X : {X : Submodule (ZMod 2) (Fin 2 → ZMod 2) // X ≠ ⊥},
        Module.finrank (ZMod 2) X.1 = 1 → w X = 1) ∧
      1 ≤ w ⟨⊤, top_ne_bot⟩ ∧ w ⟨⊤, top_ne_bot⟩ ≤ 2) := by
  have := (f2_sum_nonzero_eq w).2
  refine ⟨fun hw ↦ by obtain ⟨_, _, _, h1, h2, h3, _⟩ :=
      mem_reducedQRankPolytope_zmod2_fin2_iff.mp hw; linarith,
    ⟨fun ⟨hw, _⟩ ↦ by
      obtain ⟨_, _, _, h1, h2, h3, _, _, _, h4, _⟩ := mem_reducedQRankPolytope_zmod2_fin2_iff.mp hw
      refine ⟨fun X hd ↦ ?_, by change 1 ≤ w f2NTop; linarith, h4⟩
      rcases f2N_eq_cases X with rfl | rfl | rfl | rfl
      exacts [by linarith, by linarith, by linarith,
        by exfalso; rw [finrank_top, Module.finrank_fin_fun] at hd; omega],
     fun ⟨h1, _, _⟩ ↦ by
      have := h1 f2N01 finrank_f2Line01; have := h1 f2N10 finrank_f2Line10
      have := h1 f2N11 finrank_f2Line11
      exact ⟨mem_reducedQRankPolytope_zmod2_fin2_iff.mpr
        (by (repeat' apply And.intro) <;> linarith), by linarith⟩⟩⟩
private lemma f2_int_mem_cases {F T : Set (N2 → ℝ)} (hFP : F ⊆ P2)
    (hT : ∀ w ∈ T, w ∈ F ∧ ∀ X, ∃ k : ℤ, w X = k)
    (hF : ∀ M ∈ f2SixQMatroids, r2 M ∈ F → r2 M ∈ T) : {w ∈ F | ∀ X, ∃ k : ℤ, w X = k} = T :=
  Set.ext fun _ ↦ ⟨fun ⟨hw, hi⟩ ↦ by
    obtain ⟨M, hM, rfl⟩ :=
      reducedQRankPolytope_zmod2_fin2_int_eq_six_and_extreme.1.subset ⟨hFP hw, hi⟩
    exact hF M hM hw, fun hw ↦ hT _ hw⟩
/-- Example 3.6 (L424–428): $F_1$ is $1$-dimensional and contains only the two $q$-matroids
$\mathcal{U}_{2,2}(2)$ and $\mathcal{U}_{1,2}(2)$. -/
theorem reducedQRankPolytope_zmod2_fin2_face_F1_dim_and_int :
    let P := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
    let F1 := {w ∈ P |
      (∑ X ∈ Finset.univ.filter (fun X ↦ Module.finrank (ZMod 2) X.1 = 1), w X) = 3}
    Module.finrank ℝ (vectorSpan ℝ F1) = 1 ∧
    {w ∈ F1 | ∀ X, ∃ k : ℤ, w X = k} =
      {reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2),
       reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)} := by
  dsimp only
  let F1 := {w ∈ P2 | (∑ X ∈ Finset.univ.filter (fun X ↦ Module.finrank (ZMod 2) X.1 = 1), w X) = 3}
  have hm (k : ℕ) (hk : k = 1 ∨ k = 2) : r2 (u2 k) ∈ F1 :=
    ⟨reducedPointOfQMatroid_mem_reducedQRankPolytope _, by
      rcases hk with rfl | rfl <;> rw [(f2_sum_nonzero_eq _).2] <;>
        simp only [f2Six_reducedPoint_apply] <;> norm_num⟩
  refine ⟨f2_face_finrank_eq ![f2NTop] ![1] (by simp) (fun _ _ _ ↦ Fin.ext (by omega))
    (fun i ↦ by fin_cases i; change _ + Pi.single f2NTop 1 ∈ F1
                rw [f2_u1_add_single_top]; exact hm 2 (Or.inr rfl)) (hm 1 (Or.inl rfl))
    (fun w hw X hX ↦ by
      have hlin := ((reducedQRankPolytope_zmod2_fin2_face_F1 w).2.mp hw).1
      rcases f2N_eq_cases X with rfl | rfl | rfl | rfl
      exacts [hlin _ finrank_f2Line01, hlin _ finrank_f2Line10,
        hlin _ finrank_f2Line11, absurd ⟨0, rfl⟩ hX]),
    f2_int_mem_cases (fun _ h ↦ h.1)
      (by rintro _ (rfl | rfl) <;> exact ⟨hm _ (by simp), int_reducedPoint _⟩)
      fun M hM hw ↦ by rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          (exfalso; have := hw.2; rw [(f2_sum_nonzero_eq _).2] at this
           simp only [f2Six_reducedPoint_apply] at this; norm_num at this)⟩
private lemma f2N_cases_perm {a b c X : N2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ f2NTop) (hb : b ≠ f2NTop) (hc : c ≠ f2NTop) :
    X = a ∨ X = b ∨ X = c ∨ X = f2NTop := by
  rcases f2N_eq_cases a with rfl | rfl | rfl | rfl <;> (try exact absurd rfl ha) <;>
    rcases f2N_eq_cases b with rfl | rfl | rfl | rfl <;> (try exact absurd rfl hb) <;>
    (try exact absurd rfl hab) <;> rcases f2N_eq_cases c with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hc) <;> (try exact absurd rfl hac) <;> (try exact absurd rfl hbc) <;>
    (rcases f2N_eq_cases X with rfl | rfl | rfl | rfl <;> tauto)
private lemma mem_f2_perm_iff {a b c : N2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ f2NTop) (hb : b ≠ f2NTop) (hc : c ≠ f2NTop) (w : N2 → ℝ) : w ∈ P2 ↔
    0 ≤ w a ∧ 0 ≤ w b ∧ 0 ≤ w c ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w c ≤ 1 ∧
    w a ≤ w f2NTop ∧ w b ≤ w f2NTop ∧ w c ≤ w f2NTop ∧ w f2NTop ≤ 2 ∧
    w f2NTop ≤ w a + w b ∧ w f2NTop ≤ w a + w c ∧ w f2NTop ≤ w b + w c := by
  rw [mem_reducedQRankPolytope_zmod2_fin2_iff]
  rcases f2N_eq_cases a with rfl | rfl | rfl | rfl <;> (try exact absurd rfl ha) <;>
    rcases f2N_eq_cases b with rfl | rfl | rfl | rfl <;> (try exact absurd rfl hb) <;>
    (try exact absurd rfl hab) <;> rcases f2N_eq_cases c with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hc) <;> (try exact absurd rfl hac) <;> (try exact absurd rfl hbc) <;>
    simp only [add_comm]
  all_goals tauto
private lemma f2_loop_ne_of_rk_one {ℓ : S2} (hℓ : Module.finrank (ZMod 2) ℓ = 1) {x : N2}
    (hx : r2 (f2SingleLoopQMatroid ℓ hℓ) x = 1) : ℓ ≠ x.1 := fun heq ↦ by
  simp [reducedPointOfQMatroid_apply, ← heq, f2SingleLoop_rk_apply _ _ hℓ hℓ] at hx
private lemma f2_sl_cases {ℓ : S2} (hℓ : Module.finrank (ZMod 2) ℓ = 1) {a b c : N2}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ≠ f2NTop) (hb : b ≠ f2NTop)
    (hc : c ≠ f2NTop) : ℓ = a.1 ∨ ℓ = b.1 ∨ ℓ = c.1 := by
  rcases f2N_cases_perm hab hac hbc ha hb hc
    (X := ⟨ℓ, fun h ↦ by rw [h, finrank_bot] at hℓ; omega⟩) with h | h | h | h
  exacts [Or.inl (congrArg Subtype.val h), Or.inr (Or.inl (congrArg Subtype.val h)),
    Or.inr (Or.inr (congrArg Subtype.val h)),
    absurd (congrArg (fun Z ↦ Module.finrank (ZMod 2) Z.1) h) (by simp [hℓ])]
private lemma f2_face2_aux {a b c : N2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ f2NTop) (hb : b ≠ f2NTop) (hc : c ≠ f2NTop) : let F := {w ∈ P2 | w a + w b = 2}
    (∀ w ∈ P2, w a + w b ≤ 2) ∧ (∀ w, w ∈ F ↔ w a = 1 ∧ w b = 1 ∧ 0 ≤ w c ∧ w c ≤ 1 ∧
      1 ≤ w f2NTop ∧ w f2NTop ≤ 2 ∧ w f2NTop - w c ≤ 1) ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧
    {w ∈ F | ∀ X, ∃ k : ℤ, w X = k} =
      {r2 (u2 2), r2 (u2 1), r2 (f2SingleLoopQMatroid c.1 (f2N_fin1 hc))} := by
  dsimp only; let F := {w ∈ P2 | w a + w b = 2}
  have ha1 := f2N_fin1 ha; have hb1 := f2N_fin1 hb; have hc1 := f2N_fin1 hc
  have hchar w : w ∈ F ↔ w a = 1 ∧ w b = 1 ∧ 0 ≤ w c ∧ w c ≤ 1 ∧
      1 ≤ w f2NTop ∧ w f2NTop ≤ 2 ∧ w f2NTop - w c ≤ 1 := by
    refine ⟨fun ⟨hw, _⟩ ↦ ?_, fun ⟨_, _, hc0, hc1', _, hd2, _⟩ ↦ ⟨(mem_f2_perm_iff hab hac hbc
      ha hb hc w).mpr (by (repeat' apply And.intro) <;> linarith), by linarith⟩⟩
    obtain ⟨_, _, _, _, _, h3, _, _, _, h4, _⟩ := (mem_f2_perm_iff hab hac hbc ha hb hc w).mp hw
    exact ⟨by linarith, by linarith, by linarith, h3, by linarith, h4, by linarith⟩
  have hm1 : r2 (u2 1) ∈ F := (hchar _).mpr (by simp only [f2_uniform1_apply]; norm_num)
  have hm2 : r2 (u2 2) ∈ F := (hchar _).mpr (by simp only [reducedPointOfQMatroid_apply,
    QMatroid.uniform_rk_apply, ha1, hb1, hc1, finrank_top, Module.finrank_fin_fun]; norm_num)
  have hmc : r2 (f2SingleLoopQMatroid c.1 hc1) ∈ F := (hchar _).mpr <| by
    simp only [reducedPointOfQMatroid_apply]; rw [f2SingleLoop_rk_apply _ _ hc1 ha1,
      f2SingleLoop_rk_apply _ _ hc1 hb1, f2SingleLoop_rk_apply _ _ hc1 hc1, QMatroid.rk_top]
    simp [Subtype.coe_ne_coe.mpr hac, Subtype.coe_ne_coe.mpr hbc, f2SingleLoopQMatroid,
      QMatroid.ofPavingCollection_rank]
  have sl_eq {ℓ : S2} (hℓ : Module.finrank (ZMod 2) ℓ = 1)
      (hw : r2 (f2SingleLoopQMatroid ℓ hℓ) ∈ F) :
      r2 (f2SingleLoopQMatroid ℓ hℓ) = r2 (f2SingleLoopQMatroid c.1 hc1) := by
    rcases f2_sl_cases hℓ hab hac hbc ha hb hc with h | h | h
    exacts [absurd h (f2_loop_ne_of_rk_one hℓ ((hchar _).mp hw).1),
      absurd h (f2_loop_ne_of_rk_one hℓ ((hchar _).mp hw).2.1), by subst h; rfl]
  refine ⟨fun w hw ↦ by
      obtain ⟨_, _, _, _⟩ := (mem_f2_perm_iff hab hac hbc ha hb hc w).mp hw; linarith,
    hchar, f2_face_finrank_eq ![c, f2NTop] ![-1, 1] (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [hc.symm])
      (fun i ↦ by
        fin_cases i
        · change _ + Pi.single c (-1) ∈ F; rw [f2_u1_add_single_ne hc]; exact hmc
        · change _ + Pi.single f2NTop 1 ∈ F; rw [f2_u1_add_single_top]; exact hm2)
      hm1 (fun w hw X hX ↦ by
        obtain ⟨ha1', hb1', _⟩ := (hchar w).mp hw
        rcases f2N_cases_perm hab hac hbc ha hb hc (X := X) with rfl | rfl | rfl | rfl
        exacts [ha1', hb1', absurd ⟨0, rfl⟩ hX, absurd ⟨1, rfl⟩ hX]),
    f2_int_mem_cases (fun _ h ↦ h.1) (by rintro _ (rfl | rfl | rfl); exacts
        [⟨hm2, int_reducedPoint _⟩, ⟨hm1, int_reducedPoint _⟩, ⟨hmc, int_reducedPoint _⟩])
      fun M hM hw ↦ by rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (sl_eq _ hw)) |
          (exfalso; have h0 := ((hchar _).mp hw).1
           simp [reducedPointOfQMatroid_apply, QMatroid.uniform_rk_apply] at h0)⟩
private lemma f2_face3_aux {a b c : N2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ f2NTop) (hb : b ≠ f2NTop) (hc : c ≠ f2NTop) : let F := {w ∈ P2 | w a = 1}
    (∀ w ∈ P2, w a ≤ 1) ∧ Module.finrank ℝ (vectorSpan ℝ F) = 3 ∧
    {w ∈ F | ∀ X, ∃ k : ℤ, w X = k} = {r2 (u2 2), r2 (f2SingleLoopQMatroid b.1 (f2N_fin1 hb)),
      r2 (f2SingleLoopQMatroid c.1 (f2N_fin1 hc)), r2 (u2 1)} := by
  dsimp only; let F := {w ∈ P2 | w a = 1}; have ha1 := f2N_fin1 ha
  have hm1 : r2 (u2 1) ∈ F :=
    ⟨reducedPointOfQMatroid_mem_reducedQRankPolytope _, f2_uniform1_apply a⟩
  have hm2 : r2 (u2 2) ∈ F := ⟨reducedPointOfQMatroid_mem_reducedQRankPolytope _,
    by simp [reducedPointOfQMatroid_apply, QMatroid.uniform_rk_apply, ha1]⟩
  have hms (x : N2) (hx : x ≠ f2NTop) (hax : a ≠ x) :
      r2 (f2SingleLoopQMatroid x.1 (f2N_fin1 hx)) ∈ F :=
    ⟨reducedPointOfQMatroid_mem_reducedQRankPolytope _, by
      simp [reducedPointOfQMatroid_apply, f2SingleLoop_rk_apply, ha1, Subtype.coe_ne_coe.mpr hax]⟩
  have sl_mem {ℓ : S2} (hℓ : Module.finrank (ZMod 2) ℓ = 1)
      (hw : r2 (f2SingleLoopQMatroid ℓ hℓ) ∈ F) :
      r2 (f2SingleLoopQMatroid ℓ hℓ) = r2 (f2SingleLoopQMatroid b.1 (f2N_fin1 hb)) ∨
      r2 (f2SingleLoopQMatroid ℓ hℓ) = r2 (f2SingleLoopQMatroid c.1 (f2N_fin1 hc)) := by
    rcases f2_sl_cases hℓ hab hac hbc ha hb hc with h | h | h
    exacts [absurd h (f2_loop_ne_of_rk_one hℓ hw.2),
      Or.inl (by subst h; rfl), Or.inr (by subst h; rfl)]
  refine ⟨fun w hw ↦ ((mem_f2_perm_iff hab hac hbc ha hb hc w).mp hw).2.2.2.1,
    f2_face_finrank_eq ![b, c, f2NTop] ![-1, -1, 1] (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [hbc.symm, hb.symm, hc.symm])
      (fun i ↦ by
        fin_cases i
        · change _ + Pi.single b (-1) ∈ F; rw [f2_u1_add_single_ne hb]; exact hms b hb hab
        · change _ + Pi.single c (-1) ∈ F; rw [f2_u1_add_single_ne hc]; exact hms c hc hac
        · change _ + Pi.single f2NTop 1 ∈ F; rw [f2_u1_add_single_top]; exact hm2)
      hm1 (fun w hw X hX ↦ by
        rcases f2N_cases_perm hab hac hbc ha hb hc (X := X) with rfl | rfl | rfl | rfl
        exacts [hw.2, absurd ⟨0, rfl⟩ hX, absurd ⟨1, rfl⟩ hX, absurd ⟨2, rfl⟩ hX]),
    f2_int_mem_cases (fun _ h ↦ h.1) (by rintro _ (rfl | rfl | rfl | rfl); exacts [⟨hm2,
        int_reducedPoint _⟩, ⟨hms b hb hab, int_reducedPoint _⟩, ⟨hms c hc hac,
        int_reducedPoint _⟩, ⟨hm1, int_reducedPoint _⟩]) fun M hM hw ↦ by
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (first | exact Or.inl rfl | exact Or.inr (Or.inr (Or.inr rfl)) |
          exact (sl_mem _ hw).elim (fun h ↦ Or.inr (Or.inl h)) (Or.inr <| Or.inr <| Or.inl ·) |
          (exfalso; have h0 := hw.2
           simp [reducedPointOfQMatroid_apply, QMatroid.uniform_rk_apply] at h0))⟩
/-- Example 3.6 (L431–437): $2$-face $F_{2,1} = \bar{\mathcal{P}}_2^2 \cap \{v_1 + v_2 = 2\} =
\{(1, 1, v_3, v_4) \mid 0 \le v_3 \le 1,\; 1 \le v_4 \le 2,\; v_4 - v_3 \le 1\}$, containing
$\mathcal{U}_{2,2}(2)$, $\mathcal{U}_{1,2}(2)$, and the single-loop $q$-matroid with loop space
$\langle 11 \rangle$. -/
theorem reducedQRankPolytope_zmod2_fin2_face_F2_1 :
    let P := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
    let F21 := {w ∈ P | w f2N01 + w f2N10 = 2}
    (∀ w ∈ P, w f2N01 + w f2N10 ≤ 2) ∧
    (∀ w, w ∈ F21 ↔ w f2N01 = 1 ∧ w f2N10 = 1 ∧ 0 ≤ w f2N11 ∧ w f2N11 ≤ 1 ∧
      1 ≤ w f2NTop ∧ w f2NTop ≤ 2 ∧ w f2NTop - w f2N11 ≤ 1) ∧
    Module.finrank ℝ (vectorSpan ℝ F21) = 2 ∧
    {w ∈ F21 | ∀ X, ∃ k : ℤ, w X = k} =
      {reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2),
       reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line11 finrank_f2Line11)} :=
  f2_face2_aux f2N_ne.1 f2N_ne.2.1 f2N_ne.2.2.1 f2N_ne.2.2.2.1 f2N_ne.2.2.2.2.1 f2N_ne.2.2.2.2.2
/-- Example 3.6 (L438–449): $2$-face $F_{2,2} = \bar{\mathcal{P}}_2^2 \cap \{v_1 + v_3 = 2\} =
\{(1, v_2, 1, v_4) \mid 0 \le v_2 \le 1,\; 1 \le v_4 \le 2,\; v_4 - v_2 \le 1\}$, containing
$\mathcal{U}_{2,2}(2)$, $\mathcal{U}_{1,2}(2)$, and the single-loop $q$-matroid with loop space
$\langle 10 \rangle$ (not $\langle 01 \rangle$, correcting `main.tex` L449). -/
theorem reducedQRankPolytope_zmod2_fin2_face_F2_2 :
    let P := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
    let F22 := {w ∈ P | w f2N01 + w f2N11 = 2}
    (∀ w ∈ P, w f2N01 + w f2N11 ≤ 2) ∧
    (∀ w, w ∈ F22 ↔ w f2N01 = 1 ∧ w f2N11 = 1 ∧ 0 ≤ w f2N10 ∧ w f2N10 ≤ 1 ∧
      1 ≤ w f2NTop ∧ w f2NTop ≤ 2 ∧ w f2NTop - w f2N10 ≤ 1) ∧
    Module.finrank ℝ (vectorSpan ℝ F22) = 2 ∧
    {w ∈ F22 | ∀ X, ∃ k : ℤ, w X = k} =
      {reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2),
       reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line10 finrank_f2Line10)} ∧
    reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line01 finrank_f2Line01) ∉ F22 :=
  let h := f2_face2_aux f2N_ne.2.1 f2N_ne.1 f2N_ne.2.2.1.symm
    f2N_ne.2.2.2.1 f2N_ne.2.2.2.2.2 f2N_ne.2.2.2.2.1
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
   fun hw ↦ by have := hw.2; simp only [f2Six_reducedPoint_apply] at this; norm_num at this⟩
/-- Example 3.6 (L443–449): $2$-face $F_{2,3} = \bar{\mathcal{P}}_2^2 \cap \{v_2 + v_3 = 2\} =
\{(v_1, 1, 1, v_4) \mid 0 \le v_1 \le 1,\; 1 \le v_4 \le 2,\; v_4 - v_1 \le 1\}$, containing
$\mathcal{U}_{2,2}(2)$, $\mathcal{U}_{1,2}(2)$, and the single-loop $q$-matroid with loop space
$\langle 01 \rangle$ (not $\langle 10 \rangle$, correcting `main.tex` L449). -/
theorem reducedQRankPolytope_zmod2_fin2_face_F2_3 :
    let P := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
    let F23 := {w ∈ P | w f2N10 + w f2N11 = 2}
    (∀ w ∈ P, w f2N10 + w f2N11 ≤ 2) ∧
    (∀ w, w ∈ F23 ↔ w f2N10 = 1 ∧ w f2N11 = 1 ∧ 0 ≤ w f2N01 ∧ w f2N01 ≤ 1 ∧
      1 ≤ w f2NTop ∧ w f2NTop ≤ 2 ∧ w f2NTop - w f2N01 ≤ 1) ∧
    Module.finrank ℝ (vectorSpan ℝ F23) = 2 ∧
    {w ∈ F23 | ∀ X, ∃ k : ℤ, w X = k} =
      {reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2),
       reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line01 finrank_f2Line01)} ∧
    reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line10 finrank_f2Line10) ∉ F23 :=
  let h := f2_face2_aux f2N_ne.2.2.1 f2N_ne.1.symm f2N_ne.2.1.symm
    f2N_ne.2.2.2.2.1 f2N_ne.2.2.2.2.2 f2N_ne.2.2.2.1
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
   fun hw ↦ by have := hw.2; simp only [f2Six_reducedPoint_apply] at this; norm_num at this⟩
/-- Example 3.6 (L453–458): $3$-face $F_{3,1} = \bar{\mathcal{P}}_2^2 \cap \{v_1 = 1\}$ has
dimension `3` and contains the four lattice points $(1,1,1,2), (1,1,1,1), (1,1,0,1), (1,0,1,1)$. -/
theorem reducedQRankPolytope_zmod2_fin2_face_F3_1 :
    let P := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
    let F31 := {w ∈ P | w f2N01 = 1}
    (∀ w ∈ P, w f2N01 ≤ 1) ∧
    Module.finrank ℝ (vectorSpan ℝ F31) = 3 ∧
    {w ∈ F31 | ∀ X, ∃ k : ℤ, w X = k} =
      {reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2),
       reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line11 finrank_f2Line11),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line10 finrank_f2Line10)} :=
  let h := f2_face3_aux f2N_ne.2.1 f2N_ne.1 f2N_ne.2.2.1.symm
    f2N_ne.2.2.2.1 f2N_ne.2.2.2.2.2 f2N_ne.2.2.2.2.1
  ⟨h.1, h.2.1, h.2.2.trans <| Set.ext fun _ ↦ by simp; tauto⟩
/-- Example 3.6 (L453–458): $3$-face $F_{3,2} = \bar{\mathcal{P}}_2^2 \cap \{v_2 = 1\}$ has
dimension `3` and contains the four lattice points $(1,1,1,2), (0,1,1,1), (1,1,0,1), (1,1,1,1)$. -/
theorem reducedQRankPolytope_zmod2_fin2_face_F3_2 :
    let P := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
    let F32 := {w ∈ P | w f2N10 = 1}
    (∀ w ∈ P, w f2N10 ≤ 1) ∧
    Module.finrank ℝ (vectorSpan ℝ F32) = 3 ∧
    {w ∈ F32 | ∀ X, ∃ k : ℤ, w X = k} =
      {reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line01 finrank_f2Line01),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line11 finrank_f2Line11),
       reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)} :=
  f2_face3_aux f2N_ne.1.symm f2N_ne.2.2.1 f2N_ne.2.1
    f2N_ne.2.2.2.2.1 f2N_ne.2.2.2.1 f2N_ne.2.2.2.2.2
/-- Example 3.6 (L453–458): $3$-face $F_{3,3} = \bar{\mathcal{P}}_2^2 \cap \{v_3 = 1\}$ has
dimension `3` and contains the four lattice points $(1,1,1,2), (0,1,1,1), (1,0,1,1), (1,1,1,1)$. -/
theorem reducedQRankPolytope_zmod2_fin2_face_F3_3 :
    let P := reducedQRankPolytope (ZMod 2) (Fin 2 → ZMod 2)
    let F33 := {w ∈ P | w f2N11 = 1}
    (∀ w ∈ P, w f2N11 ≤ 1) ∧
    Module.finrank ℝ (vectorSpan ℝ F33) = 3 ∧
    {w ∈ F33 | ∀ X, ∃ k : ℤ, w X = k} =
      {reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line01 finrank_f2Line01),
       reducedPointOfQMatroid (f2SingleLoopQMatroid f2Line10 finrank_f2Line10),
       reducedPointOfQMatroid (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)} :=
  f2_face3_aux f2N_ne.2.1.symm f2N_ne.2.2.1.symm f2N_ne.1
    f2N_ne.2.2.2.2.2 f2N_ne.2.2.2.1 f2N_ne.2.2.2.2.1
/-- Example 3.7 (L470): $\bar{\mathcal{P}}_3^2$ has precisely `7` lattice points. -/
theorem reducedQRankPolytope_zmod3_fin2_int_card :
    Nat.card {w ∈ reducedQRankPolytope (ZMod 3) (Fin 2 → ZMod 3) |
      ∀ X, ∃ k : ℤ, w X = k} = 7 := by
  rw [card_reducedQRankPolytope_int_eq_card_qMatroid,
    card_qMatroid_of_finrank_two (by rw [Module.finrank_fin_fun]), ZMod.card]; decide
/-- Example 3.7 (L471): $\bar{\mathcal{P}}_3^2$ has `0` internal lattice points. -/
theorem reducedQRankPolytope_zmod3_fin2_interior_int_empty :
    {w ∈ interior (reducedQRankPolytope (ZMod 3) (Fin 2 → ZMod 3)) |
      ∀ X, ∃ k : ℤ, w X = k} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hw, hint⟩ ↦
    not_mem_interior_reducedQRankPolytope_of_int hint hw
/-- Example 3.7 (L471): $\bar{\mathcal{P}}_2^3$ has `0` internal lattice points. -/
theorem reducedQRankPolytope_zmod2_fin3_interior_int_empty :
    {w ∈ interior (reducedQRankPolytope (ZMod 2) (Fin 3 → ZMod 2)) |
      ∀ X, ∃ k : ℤ, w X = k} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hw, hint⟩ ↦
    not_mem_interior_reducedQRankPolytope_of_int hint hw
private noncomputable def rankOneQMatroid {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (L : Submodule F E) : QMatroid F E where
  rk X := @ite ℕ (X ≤ L) (Classical.propDecidable _) 0 1
  rk_le_finrank X := by
    by_cases h : X ≤ L
    · simp [h]
    · simp only [h, ↓reduceIte, Nat.one_le_iff_ne_zero, ne_eq, finrank_eq_zero]
      rintro rfl; exact h bot_le
  rk_mono X Y hXY := by
    by_cases h1 : X ≤ L <;> by_cases h2 : Y ≤ L
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (hXY.trans h2) h1
    · simp [h1, h2]
  rk_submodular X Y := by
    by_cases hX : X ≤ L <;> by_cases hY : Y ≤ L
    · simp [hX, hY, sup_le hX hY, inf_le_left.trans hX]
    · simp [hX, hY, sup_le_iff, inf_le_left.trans hX]
    · simp [hX, hY, sup_le_iff, inf_le_right.trans hY]
    · simp [hX, hY, sup_le_iff]
      split_ifs <;> omega
private lemma eq_rankOneQMatroid_of_rank_eq_one {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E} (hr : M.rank = 1) :
    M.closure ⊥ ≠ ⊤ ∧ M = rankOneQMatroid (M.closure ⊥) := by
  have h0 := rk_loopSpace M
  refine ⟨fun htop ↦ by rw [loopSpace_def, htop, QMatroid.rk_top, hr] at h0; omega,
    QMatroid.ext_rk fun X ↦ ?_⟩
  dsimp only [rankOneQMatroid]; split_ifs with hX
  · rw [← loopSpace_def] at hX
    exact (le_loopSpace_iff M X).mp hX
  · obtain ⟨v, hvX, hvcl⟩ := IsConcreteLE.not_le_iff_exists.mp hX
    have h1 : M.rk (F ∙ v) ≠ 0 := fun h0 ↦ hvcl ((M.mem_closure_iff ⊥ v).mpr (by simpa using h0))
    have := M.rk_mono (span_le.mpr (Set.singleton_subset_iff.mpr hvX))
    have := M.rk_mono (le_top : X ≤ ⊤); rw [QMatroid.rk_top] at this; omega
/-- Example 3.7 (L470): $\bar{\mathcal{P}}_2^3$ has precisely `32` lattice points. -/
theorem reducedQRankPolytope_zmod2_fin3_int_card :
    Nat.card {w ∈ reducedQRankPolytope (ZMod 2) (Fin 3 → ZMod 2) |
      ∀ X, ∃ k : ℤ, w X = k} = 32 := by
  classical
  let E3 := Fin 3 → ZMod 2; let B := QMatroid.stdDotBilinForm (ZMod 2) (Fin 3)
  have hB := QMatroid.stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3)
  have hBs := QMatroid.stdDotBilinForm_isSymm (ZMod 2) (Fin 3)
  let P3 := {L : Submodule (ZMod 2) E3 // L ≠ ⊤}
  let g : Unit ⊕ P3 ⊕ P3 ⊕ Unit → QMatroid (ZMod 2) E3
    | Sum.inl () => QMatroid.uniform (ZMod 2) E3 0 | Sum.inr (Sum.inl L) => rankOneQMatroid L.1
    | Sum.inr (Sum.inr (Sum.inl L)) => (rankOneQMatroid L.1).dual B hB hBs
    | Sum.inr (Sum.inr (Sum.inr ())) => QMatroid.uniform (ZMod 2) E3 3
  have hrk1 (L : P3) : (rankOneQMatroid L.1).rank = 1 := by
    rw [QMatroid.rank_def]; dsimp [rankOneQMatroid]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (top_le_iff.mp h) L.2
  have hg_rk (x : Unit ⊕ P3 ⊕ P3 ⊕ Unit) : (g x).rank = match x with
    | Sum.inl () => 0 | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 2 | Sum.inr (Sum.inr (Sum.inr ())) => 3 := by
    rcases x with ⟨⟩ | L | L | ⟨⟩
    · simp [g, QMatroid.uniform_rank]
    · exact hrk1 L
    · dsimp [g]; rw [QMatroid.dual_rank, hrk1 L, Module.finrank_fin_fun]
    · simp [g, QMatroid.uniform_rank, E3]
  have hle_of_eq {L₁ L₂ : Submodule (ZMod 2) E3}
      (h : rankOneQMatroid L₁ = rankOneQMatroid L₂) : L₁ ≤ L₂ := by
    by_contra hn
    have this := congrArg (fun N : QMatroid _ _ ↦ N.rk L₁) h
    simp [rankOneQMatroid, hn] at this
  have hinj1 {L₁ L₂ : P3} (h : rankOneQMatroid L₁.1 = rankOneQMatroid L₂.1) : L₁ = L₂ :=
    Subtype.ext (le_antisymm (hle_of_eq h) (hle_of_eq h.symm))
  have hinj2 {L₁ L₂ : P3}
      (h : (rankOneQMatroid L₁.1).dual B hB hBs = (rankOneQMatroid L₂.1).dual B hB hBs) :
      L₁ = L₂ := by
    apply hinj1
    have h' := congrArg (fun N : QMatroid _ _ ↦ N.dual B hB hBs) h
    simpa [QMatroid.dual_dual] using h'
  have hbij : Function.Bijective g := by
    refine ⟨fun a b hab ↦ ?_, fun M ↦ ?_⟩
    · have hrk := congrArg QMatroid.rank hab
      rcases a with ⟨⟩ | L₁ | L₁ | ⟨⟩ <;> rcases b with ⟨⟩ | L₂ | L₂ | ⟨⟩ <;>
        simp only [hg_rk] at hrk
      all_goals first
        | omega
        | rfl
        | exact congrArg (Sum.inr ∘ Sum.inl) (hinj1 hab)
        | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (hinj2 hab)
    · have hle : M.rank ≤ 3 := by simpa [E3, Module.finrank_fin_fun] using M.rank_le_finrank
      interval_cases hr : M.rank
      · exact ⟨Sum.inl (), QMatroid.ext_rk fun X ↦ by
          have := M.rk_mono (le_top : X ≤ ⊤); rw [QMatroid.rk_top] at this
          dsimp [g]; simp; omega⟩
      · obtain ⟨hL, hM⟩ := eq_rankOneQMatroid_of_rank_eq_one hr
        exact ⟨Sum.inr (Sum.inl ⟨_, hL⟩), hM.symm⟩
      · obtain ⟨hL, hM⟩ := eq_rankOneQMatroid_of_rank_eq_one
          (by rw [QMatroid.dual_rank, Module.finrank_fin_fun, hr] : (M.dual B hB hBs).rank = 1)
        exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨_, hL⟩)), by dsimp [g]; rw [← hM, QMatroid.dual_dual]⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), QMatroid.ext_rk fun X ↦ by
          have htop : M.IsIndep ⊤ := by
            rw [QMatroid.isIndep_def, QMatroid.rk_top, hr, finrank_top, Module.finrank_fin_fun]
          have hX : Module.finrank (ZMod 2) X ≤ 3 := by
            simpa [E3, Module.finrank_fin_fun] using Submodule.finrank_le X
          rw [(htop.mono le_top).rk_eq_finrank, QMatroid.uniform_rk_apply, min_eq_right hX]⟩
  have hP3 : Fintype.card P3 = 15 := by
    have hsub := Fintype.card_subtype_compl (fun X : Submodule (ZMod 2) E3 ↦ X = ⊤)
    rw [Fintype.card_subtype_eq] at hsub
    have htot : Fintype.card (Submodule (ZMod 2) E3) = 16 := by
      rw [card_submodule, ZMod.card, Module.finrank_fin_fun]; decide
    change Fintype.card {X : Submodule (ZMod 2) E3 // ¬ X = ⊤} = 15; omega
  rw [card_reducedQRankPolytope_int_eq_card_qMatroid, ← Nat.card_congr (Equiv.ofBijective g hbij),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_unit, hP3]
end Examples
end Papers.arxiv_2505_08018
