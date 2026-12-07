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

public import Papers.arxiv_2510_16153.Delahaye3x2n
public import Papers.arxiv_2510_16153.GeneratingFunction
public import Papers.arxiv_2510_16153.CanonicalBijection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delahaye's $3 \times 2n$ Formula and $4 \times n$ Generating Function (`arXiv:2510.16153v2`)

Establishes:
1. Exact $4 \times n$ counts (`gridAutCongruentCutCount_four_eq_fsm15SubCount`,
   `gridAutCongruentCutCount_four_eq_oeisFirst30`), rational generating-function identities
   (`gfDenominatorPoly_mul_gridAutCongruentSeries`,
   `gfDenominatorPoly_mul_rectSymCongruentSeries`), and small-$n$ separations at $n = 4$
   (`*_ne_stipulatedGrahamCount_four`, `gfDenominatorPoly_mul_rectSymCongruentSeries_ne`,
   `gfDenominatorPoly_mul_congruentCutSeries_ne`).
2. Complete proof of Delahaye's formula $2^{n + 1} - n - 1$ for $3 \times 2n$ cuts ($n \ge 1$,
   `rectSymCongruentCutCount_three_even`, `gridAutCongruentCutCount_three_even`,
   `rectSymCongruentCutCount_three_six`), together with the $n = 0$ boundary separation
   (`rectSymCongruentCutCount_three_zero_ne`, `gridAutCongruentCutCount_three_zero_ne`), proved
   under standard Lean axioms.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Introduction (lines
  75–81, Delahaye's formula; lines 213–238, Theorem 1 and OEIS terms) and "The grammar" (331–358).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped BigOperators Finset PowerSeries Sym2

section SmallFourByNCounts

/-- At $n = 4$, there are $22$ unordered congruent connected cuts of the $4 \times 4$ grid. -/
theorem congruentCutCount_four_four : congruentCutCount 4 4 = 22 := by
  rw [congruentCutCount_four_eq_grahamCutCount, grahamCutCount_four_four]

/-- At $n = 4$, there are $12$ equivalence classes of congruent connected cuts of the $4 \times 4$
grid modulo the $4$-element rectangle symmetry group. -/
theorem rectSymCongruentCutCount_four_four : rectSymCongruentCutCount 4 4 = 12 := by
  rw [rectSymCongruentCutCount_four_eq_grahamRectSymCutCount, grahamRectSymCutCount_four]

/-- At $n = 4$, there are $6$ equivalence classes of congruent connected cuts of the $4 \times 4$
grid modulo the $8$-element full grid automorphism group. -/
theorem gridAutCongruentCutCount_four_four : gridAutCongruentCutCount 4 4 = 6 := by
  rw [gridAutCongruentCutCount_four_eq_grahamGridAutCutCount, grahamGridAutCutCount_four]

/-- For every $n < 4$, `rectSymCongruentCutCount 4 n = stipulatedGrahamCount n`. -/
theorem rectSymCongruentCutCount_four_eq_stipulatedGrahamCount_of_lt_four {n : ℕ} (hn : n < 4) :
    rectSymCongruentCutCount 4 n = stipulatedGrahamCount n := by
  rw [rectSymCongruentCutCount_four_eq_grahamRectSymCutCount,
    (stipulatedGrahamCount_eq_grahamRectSymCutCount_of_lt_four hn).symm]

/-- At $n = 3$, there are $5$ equivalence classes of congruent connected cuts of the $4 \times 3$
grid modulo rectangle symmetries (and also modulo full grid automorphisms). -/
theorem rectSymCongruentCutCount_four_three : rectSymCongruentCutCount 4 3 = 5 := by
  rw [rectSymCongruentCutCount_four_eq_grahamRectSymCutCount, grahamRectSymCutCount_three]

/-- At $n = 4$, `rectSymCongruentCutCount 4 4` ($12$) differs from
`stipulatedGrahamCount 4` ($14$). -/
theorem rectSymCongruentCutCount_four_ne_stipulatedGrahamCount_four :
    rectSymCongruentCutCount 4 4 ≠ stipulatedGrahamCount 4 := by
  rw [rectSymCongruentCutCount_four_four, stipulatedGrahamCount_four]; decide

/-- At $n = 4$, `gridAutCongruentCutCount 4 4` ($6$) differs from
`stipulatedGrahamCount 4` ($14$). -/
theorem gridAutCongruentCutCount_four_ne_stipulatedGrahamCount_four :
    gridAutCongruentCutCount 4 4 ≠ stipulatedGrahamCount 4 := by
  rw [gridAutCongruentCutCount_four_four, stipulatedGrahamCount_four]; decide

/-- At $n = 4$, `congruentCutCount 4 4` ($22$) differs from `stipulatedGrahamCount 4` ($14$). -/
theorem congruentCutCount_four_ne_stipulatedGrahamCount_four :
    congruentCutCount 4 4 ≠ stipulatedGrahamCount 4 := by
  rw [congruentCutCount_four_four, stipulatedGrahamCount_four]; decide

private lemma gfDenominatorPoly_coeff_zero :
    (gfDenominatorPoly : PowerSeries ℚ).coeff 0 = 1 := by
  rw [Polynomial.coeff_coe, gfDenominatorPoly_def]
  simp [Polynomial.coeff_zero_eq_eval_zero]

private lemma eq_of_gfDenominatorPoly_mul_eq {f g : ℕ → ℚ}
    (hf : (gfDenominatorPoly : PowerSeries ℚ) * PowerSeries.mk f = gfNumeratorPoly.toPowerSeries)
    (hg : (gfDenominatorPoly : PowerSeries ℚ) * PowerSeries.mk g = gfNumeratorPoly.toPowerSeries) :
    ∀ n : ℕ, f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
    have hmul :
        (gfDenominatorPoly : PowerSeries ℚ) * (PowerSeries.mk f - PowerSeries.mk g) = 0 := by
      rw [mul_sub, hf, hg, sub_self]
    have hcoeff := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_mul, map_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (PowerSeries.coeff i) (gfDenominatorPoly : PowerSeries ℚ) *
          ((PowerSeries.coeff j) (PowerSeries.mk f - PowerSeries.mk g)))] at hcoeff
    rw [Finset.sum_range_succ'] at hcoeff
    have hrest : ∑ i ∈ Finset.range n,
        (PowerSeries.coeff (i + 1)) (gfDenominatorPoly : PowerSeries ℚ) *
          ((PowerSeries.coeff (n - (i + 1))) (PowerSeries.mk f - PowerSeries.mk g)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hlt : n - (i + 1) < n := by have := Finset.mem_range.mp hi; omega
        simp only [map_sub, PowerSeries.coeff_mk, ih _ hlt, sub_self, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, gfDenominatorPoly_coeff_zero, one_mul, map_sub,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at hcoeff
    exact hcoeff

/-- For every $n \in \mathbb{N}$, `gridAutCongruentCutCount 4 n = fsm15SubCount n`. -/
theorem gridAutCongruentCutCount_four_eq_fsm15SubCount (n : ℕ) :
    gridAutCongruentCutCount 4 n = fsm15SubCount n := by
  rw [gridAutCongruentCutCount_four_eq_fsm15WalkCount_sub, fsm15SubCount_def]

/-- For every $k < 30$, `gridAutCongruentCutCount 4 (k + 1)` matches `oeisFirst30 k`. -/
theorem gridAutCongruentCutCount_four_eq_oeisFirst30 (k : Fin 30) :
    gridAutCongruentCutCount 4 (k + 1) = oeisFirst30 k := by
  rw [gridAutCongruentCutCount_four_eq_fsm15SubCount, fsm15SubCount_eq_oeisFirst30]

/-- The `v2` rational generating function holds for `gridAutCongruentCutCount 4`. -/
theorem gfDenominatorPoly_mul_gridAutCongruentSeries :
    gfDenominatorPoly.toPowerSeries * PowerSeries.mk (fun n : ℕ ↦
      (gridAutCongruentCutCount 4 n : ℚ)) = gfNumeratorPoly.toPowerSeries := by
  simpa only [gridAutCongruentCutCount_four_eq_fsm15SubCount] using
    gfDenominatorPoly_mul_fsm15SubCountSeries

/-- Modulo rectangle symmetries, `rectSymCongruentCutCount 4` matches `fsm15NumeratorPoly`. -/
theorem gfDenominatorPoly_mul_rectSymCongruentSeries :
    gfDenominatorPoly.toPowerSeries * PowerSeries.mk (fun n : ℕ ↦
      (rectSymCongruentCutCount 4 n : ℚ)) = fsm15NumeratorPoly.toPowerSeries := by
  simpa only [rectSymCongruentCutCount_four_eq_fsm15WalkCount] using
    gfDenominatorPoly_mul_fsm15WalkCountSeries

private lemma fsm15SubCount_four_eq_six : fsm15SubCount 4 = 6 := by
  simpa [oeisFirst30_def] using fsm15SubCount_eq_oeisFirst30 3

/-- The `v2` rational generating function fails for `rectSymCongruentCutCount 4` ($12 \ne 6$). -/
theorem gfDenominatorPoly_mul_rectSymCongruentSeries_ne :
    gfDenominatorPoly.toPowerSeries * PowerSeries.mk (fun n : ℕ ↦
      (rectSymCongruentCutCount 4 n : ℚ)) ≠ gfNumeratorPoly.toPowerSeries := fun h ↦ by
  have h4 := eq_of_gfDenominatorPoly_mul_eq h gfDenominatorPoly_mul_fsm15SubCountSeries 4
  rw [rectSymCongruentCutCount_four_four, fsm15SubCount_four_eq_six] at h4; norm_num at h4

/-- The `v2` rational generating function fails for `congruentCutCount 4` ($22 \ne 6$). -/
theorem gfDenominatorPoly_mul_congruentCutSeries_ne :
    gfDenominatorPoly.toPowerSeries * PowerSeries.mk (fun n : ℕ ↦
      (congruentCutCount 4 n : ℚ)) ≠ gfNumeratorPoly.toPowerSeries := fun h ↦ by
  have h4 := eq_of_gfDenominatorPoly_mul_eq h gfDenominatorPoly_mul_fsm15SubCountSeries 4
  rw [congruentCutCount_four_four, fsm15SubCount_four_eq_six] at h4; norm_num at h4

end SmallFourByNCounts

section DelahayeThreeByTwoN

private lemma fin2_cases'' (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

private lemma fin2_one_sub_one_sub (x : Fin 2) : 1 - (1 - x) = x := by
  rcases fin2_cases'' x with rfl | rfl <;> decide

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, _⟩ <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); omega]

private lemma const_of_connected_no_cross_3 {c : ℕ} {S : Finset (Fin 3 × Fin c)}
    (hconn : ((rectGridGraph 3 c).induce (S : Set (Fin 3 × Fin c))).Connected)
    (f : Fin 3 × Fin c → Bool)
    (hnocross : ∀ u ∈ S, ∀ v ∈ S, (rectGridGraph 3 c).Adj u v → f u = f v)
    {u v : Fin 3 × Fin c} (hu : u ∈ S) (hv : v ∈ S) : f u = f v := by
  obtain ⟨w⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have h : ∀ {x y : (S : Set _)}, ((rectGridGraph 3 c).induce _).Walk x y → f x.1 = f y.1 := by
    intro x y p; induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih => exact (hnocross a.1 a.2 b.1 b.2 hadj).trans ih
  exact h w

/-- Equivalence on $3 \times 2n$ Graham matrices induced by entrywise complement and the
$4$-element rectangle dihedral group $\{1, \mathrm{flipH}, \mathrm{flipV}, \mathrm{rot180}\}$. -/
def Graham3RectSymEquiv {n : ℕ} (M₁ M₂ : grahamMatrices 3 (2 * n)) : Prop :=
  ∃ σ ∈ ({RelIso.refl _, rectFlipHIso 3 (2 * n), rectFlipVIso 3 (2 * n),
      rectRot180Iso 3 (2 * n)} : Set (rectGridGraph 3 (2 * n) ≃g rectGridGraph 3 (2 * n))),
    ∃ b : Bool, M₂.1 = (if b then complementMatrix (actMatrixIso σ M₁.1) else actMatrixIso σ M₁.1)

/-- Setoid on `grahamMatrices 3 (2 * n)` modulo complement and the $4$ rectangle symmetries. -/
def graham3RectSymSetoid (n : ℕ) : Setoid (grahamMatrices 3 (2 * n)) where
  r := Graham3RectSymEquiv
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
        have hcomp : σ₁.trans σ₂ ∈ ({RelIso.refl _, rectFlipHIso 3 (2 * n),
            rectFlipVIso 3 (2 * n), rectRot180Iso 3 (2 * n)} :
            Set (rectGridGraph 3 (2 * n) ≃g rectGridGraph 3 (2 * n))) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ₁ hσ₂ ⊢
          rcases hσ₁ with rfl | rfl | rfl | rfl <;> rcases hσ₂ with rfl | rfl | rfl | rfl <;>
            simp [RelIso.ext_iff]
        refine ⟨σ₁.trans σ₂, hcomp, Bool.xor b₁ b₂, ?_⟩
        rw [hM₃, hM₂]; cases b₁ <;> cases b₂ <;> simp }

/-- Number of $3 \times 2n$ Graham cuts modulo the $4$-element rectangle symmetry group. -/
@[expose] noncomputable def graham3RectSymCutCount (n : ℕ) : ℕ :=
  Nat.card (Quotient (graham3RectSymSetoid n))

/-- Definitional unfolding of `graham3RectSymCutCount`. -/
lemma graham3RectSymCutCount_def (n : ℕ) :
    graham3RectSymCutCount n = Nat.card (Quotient (graham3RectSymSetoid n)) := rfl

private lemma grahamCut_eq_iff3 {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) (Fin 2)) :
    grahamCut M₁ = grahamCut M₂ ↔ M₁ = M₂ ∨ M₁ = complementMatrix M₂ := by
  simp only [grahamCut_def, Sym2.eq_iff]
  refine ⟨?_, fun h ↦ h.elim (fun e ↦ e ▸ Or.inl ⟨rfl, rfl⟩) fun e ↦
    e ▸ Or.inr ⟨zeroCells_complementMatrix M₂, oneCells_complementMatrix M₂⟩⟩
  rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> [left; right] <;> ext i j <;>
    have hm := (Finset.ext_iff.mp h0 (i, j)).symm <;>
    simp only [mem_zeroCells, mem_oneCells] at hm <;>
    (rcases fin2_cases'' (M₁ i j) with h1 | h1 <;> rcases fin2_cases'' (M₂ i j) with h2 | h2 <;>
      simp_all [complementMatrix_apply])

private lemma mapCutIso_grahamCut3 {m n : ℕ} (σ : rectGridGraph m n ≃g rectGridGraph m n)
    (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    mapCutIso σ (grahamCut M) = grahamCut (actMatrixIso σ M) := by
  simp only [grahamCut_def, mapCutIso_mk, zeroCells_actMatrixIso, oneCells_actMatrixIso]

private lemma grahamCut_mapCutIso_iff3 {n : ℕ}
    (σ : rectGridGraph 3 (2 * n) ≃g rectGridGraph 3 (2 * n))
    (M₁ M₂ : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)) :
    grahamCut M₂ = mapCutIso σ (grahamCut M₁) ↔
      ∃ b : Bool, M₂ = if b then complementMatrix (actMatrixIso σ M₁) else actMatrixIso σ M₁ := by
  rw [mapCutIso_grahamCut3, grahamCut_eq_iff3]
  exact ⟨fun h ↦ h.elim (fun e ↦ ⟨false, e⟩) (fun e ↦ ⟨true, e⟩),
    fun ⟨b, hb⟩ ↦ by cases b <;> simp [hb]⟩

/-- For every $n$, `rectSymCongruentCutCount 3 (2 * n) = graham3RectSymCutCount n`. -/
theorem rectSymCongruentCutCount_three_even_eq_graham3RectSymCutCount (n : ℕ) :
    rectSymCongruentCutCount 3 (2 * n) = graham3RectSymCutCount n := by
  rw [rectSymCongruentCutCount_def, graham3RectSymCutCount_def]
  let f : Quotient (graham3RectSymSetoid n) → Quotient (rectSymSetoid 3 (2 * n)) :=
    Quotient.lift (fun M : grahamMatrices 3 (2 * n) ↦ Quotient.mk (rectSymSetoid 3 (2 * n))
      ⟨grahamCut M.1, (mem_grahamMatrices.mp M.2).toCongruentGridCut⟩)
      fun M₁ M₂ ⟨σ, hσ, b, hM₂⟩ ↦ Quotient.sound <| by
        have hcut := (grahamCut_mapCutIso_iff3 σ M₁.1 M₂.1).mpr ⟨b, hM₂⟩
        rcases hσ with rfl | rfl | rfl | rfl
        · exact Or.inl (by simpa using hcut)
        · exact Or.inr (Or.inl hcut)
        · exact Or.inr (Or.inr (Or.inl hcut))
        · exact Or.inr (Or.inr (Or.inr hcut))
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩)).symm
  · induction q₁, q₂ using Quotient.inductionOn₂ with | h M₁ M₂ =>
      apply Quotient.sound
      rcases (Quotient.exact h : RectSymEquiv _ _) with h0 | h1 | h2 | h3
      · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff3 (RelIso.refl _) M₁.1 M₂.1).mp
          (by simpa using h0)
        exact ⟨_, Set.mem_insert _ _, b, hb⟩
      · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff3 _ M₁.1 M₂.1).mp h1; exact ⟨_, by simp, b, hb⟩
      · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff3 _ M₁.1 M₂.1).mp h2; exact ⟨_, by simp, b, hb⟩
      · obtain ⟨b, hb⟩ := (grahamCut_mapCutIso_iff3 _ M₁.1 M₂.1).mp h3; exact ⟨_, by simp, b, hb⟩
  · induction q using Quotient.inductionOn with | h P =>
      obtain ⟨M, hM, hP⟩ := isCongruentGridCut_three_even_iff_exists_grahamMatrix.mp
        (mem_congruentGridCuts.mp P.2)
      refine ⟨Quotient.mk _ ⟨M, mem_grahamMatrices.mpr hM⟩, Quotient.sound ?_⟩
      refine Or.inl ?_; change P.1 = grahamCut M; rw [grahamCut_def]; exact hP.symm

/-- Canonical symmetry-orbit representatives for $3 \times 2n$ Graham matrices ($n \ge 1$). -/
private inductive DelahayeCanon (n : ℕ) : Type
  | typeI (w : Fin (n - 1) → Fin 2)
  | typeIIZero (k : Fin n) (hk : 0 < (k : ℕ)) (tail : Fin (n - (k : ℕ)) → Fin 2)
  | typeIISpawn (k : Fin n) (a : Fin (k : ℕ)) (ha : 0 < (a : ℕ))
      (tail : Fin (n - (k : ℕ) - 1) → Fin 2)
  | typeIIFull

private def delahayeCanonEquiv (n : ℕ) :
    DelahayeCanon n ≃
      ((Fin (n - 1) → Fin 2) ⊕
       (k : {k : Fin n // 0 < (k : ℕ)}) × (Fin (n - (k.1 : ℕ)) → Fin 2)) ⊕
      (((k : Fin n) × (_a : {a : Fin (k : ℕ) // 0 < (a : ℕ)}) ×
        (Fin (n - (k : ℕ) - 1) → Fin 2)) ⊕ Unit) where
  toFun
    | .typeI w => Sum.inl (Sum.inl w)
    | .typeIIZero k hk tail => Sum.inl (Sum.inr ⟨⟨k, hk⟩, tail⟩)
    | .typeIISpawn k a ha tail => Sum.inr (Sum.inl ⟨k, ⟨a, ha⟩, tail⟩)
    | .typeIIFull => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (Sum.inl w) => .typeI w
    | Sum.inl (Sum.inr ⟨⟨k, hk⟩, tail⟩) => .typeIIZero k hk tail
    | Sum.inr (Sum.inl ⟨k, ⟨a, ha⟩, tail⟩) => .typeIISpawn k a ha tail
    | Sum.inr (Sum.inr ()) => .typeIIFull
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (w | ⟨⟨k, hk⟩, tail⟩) | (⟨k, ⟨a, ha⟩, tail⟩ | ⟨⟩) <;> rfl

private instance instFintypeDelahayeCanon (n : ℕ) : Fintype (DelahayeCanon n) :=
  Fintype.ofEquiv _ (delahayeCanonEquiv n).symm

private lemma card_fin_pos (m : ℕ) :
    Fintype.card {a : Fin m // 0 < (a : ℕ)} = m - 1 := by
  cases m with
  | zero =>
    have _ : IsEmpty {a : Fin 0 // 0 < (a : ℕ)} := ⟨fun a ↦ Fin.elim0 a.1⟩
    simp [Fintype.card_eq_zero]
  | succ d =>
    refine (Fintype.card_congr
      ({ toFun := fun ⟨a, _⟩ ↦ ⟨(a : ℕ) - 1, by have := a.isLt; omega⟩
         invFun := fun j ↦ ⟨j.succ, by simp⟩
         left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (Fin.ext (by simp; omega))
         right_inv := fun j ↦ Fin.ext (by simp) } :
        {a : Fin (d + 1) // 0 < (a : ℕ)} ≃ Fin d)).trans (Fintype.card_fin d)

private lemma delahaye_sum_formula {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) + (∑ k ∈ Finset.Ico 1 n, (k + 1) * 2 ^ (n - k - 1)) + 1 =
      2 ^ (n + 1) - n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : ∑ k ∈ Finset.Ico 1 (m + 1), (k + 1) * 2 ^ (m + 1 - k - 1) =
        (∑ k ∈ Finset.Ico 1 m, (k + 1) * 2 ^ (m + 1 - k - 1)) + (m + 1) * 2 ^ 0 := by
      rw [← Finset.sum_Ico_consecutive (fun k ↦ (k + 1) * 2 ^ (m + 1 - k - 1))
        hm (Nat.le_succ m), Nat.Ico_succ_singleton, Finset.sum_singleton]
      simp
    have hpow2 : ∑ k ∈ Finset.Ico 1 m, (k + 1) * 2 ^ (m + 1 - k - 1) =
        2 * ∑ k ∈ Finset.Ico 1 m, (k + 1) * 2 ^ (m - k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have heq : m + 1 - k - 1 = (m - k - 1) + 1 := by omega
      rw [heq, pow_succ]; ring
    have h2m : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
    have hm_le : m ≤ 2 ^ (m + 1) := by omega
    have hm1_le : 2 ^ (m - 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_m : (2 : ℕ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    have htwo : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    simp only [Nat.pow_zero, mul_one] at hsplit
    rw [hsplit, hpow2, show m + 1 - 1 = m by omega, hpow_m]
    omega

private lemma card_delahayeCanon {n : ℕ} (hn : 0 < n) :
    Fintype.card (DelahayeCanon n) = 2 ^ (n + 1) - n - 1 := by
  rw [Fintype.card_congr (delahayeCanonEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_unit]
  have hS1 : (∑ k : {k : Fin n // 0 < (k : ℕ)}, 2 ^ (n - (k.1 : ℕ))) =
      ∑ k ∈ Finset.Ico 1 n, 2 ^ (n - k) := by
    refine Finset.sum_bij (fun k _ ↦ (k.1 : ℕ))
      (fun k _ ↦ Finset.mem_Ico.mpr ⟨k.2, k.1.isLt⟩)
      (fun k₁ _ k₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun k hk ↦ ⟨⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, (Finset.mem_Ico.mp hk).1⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hS2_aux : (∑ x : Fin n, Fintype.card {a : Fin (x : ℕ) // 0 < (a : ℕ)} *
        2 ^ (n - (x : ℕ) - 1)) =
      ∑ k ∈ Finset.Ico 1 n, (k - 1) * 2 ^ (n - k - 1) := by
    have hcard_eq : (∑ x : Fin n, Fintype.card {a : Fin (x : ℕ) // 0 < (a : ℕ)} *
          2 ^ (n - (x : ℕ) - 1)) =
        ∑ k ∈ Finset.range n, (k - 1) * 2 ^ (n - k - 1) :=
      Finset.sum_bij (fun k _ ↦ (k : ℕ))
        (fun k _ ↦ Finset.mem_range.mpr k.isLt)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ by rw [card_fin_pos])
    rw [hcard_eq, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive
      (fun k ↦ (k - 1) * 2 ^ (n - k - 1)) (Nat.zero_le 1) hn,
      Nat.Ico_succ_singleton, Finset.sum_singleton]
    simp
  have hS2 : (∑ x : Fin n, ∑ _ : {a : Fin (x : ℕ) // 0 < (a : ℕ)}, 2 ^ (n - (x : ℕ) - 1)) =
      ∑ k ∈ Finset.Ico 1 n, (k - 1) * 2 ^ (n - k - 1) := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hS2_aux
  rw [hS1, hS2]
  have hcomb : (∑ k ∈ Finset.Ico 1 n, 2 ^ (n - k)) +
      (∑ k ∈ Finset.Ico 1 n, (k - 1) * 2 ^ (n - k - 1)) =
      ∑ k ∈ Finset.Ico 1 n, (k + 1) * 2 ^ (n - k - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hnk : n - k = (n - k - 1) + 1 := by omega
    rw [hnk, pow_succ]
    have hk1 : 1 ≤ k := hk.1
    calc 2 ^ (n - k - 1) * 2 + (k - 1) * 2 ^ (n - k - 1)
        = (2 + (k - 1)) * 2 ^ (n - k - 1) := by ring
      _ = (k + 1) * 2 ^ (n - k - 1) := by congr 1; omega
  have hform := delahaye_sum_formula hn
  omega

private def canonHalf {n : ℕ} (c : DelahayeCanon n) (i : Fin 3) (j : ℕ) : Fin 2 :=
  match c with
  | .typeI w =>
    match (i : ℕ) with
    | 0 => 1
    | 1 => if hj0 : j = 0 then 0 else if hjn : j < n then w ⟨j - 1, by omega⟩ else 0
    | _ => 0
  | .typeIIZero k _ tail =>
    match (i : ℕ) with
    | 0 => if j < (k : ℕ) then 0 else 1
    | 1 => if hjk : j < (k : ℕ) then 0 else if hjn : j < n then tail ⟨j - (k : ℕ), by omega⟩ else 0
    | _ => 0
  | .typeIISpawn k a _ tail =>
    match (i : ℕ) with
    | 0 => if j < (k : ℕ) then 0 else 1
    | 1 =>
      if hja : j < (a : ℕ) then 0 else
        if hjk : j ≤ (k : ℕ) then 1 else
          if hjn : j < n then
            tail ⟨j - (k : ℕ) - 1, by have := k.isLt; have := a.isLt; omega⟩
          else 0
    | _ => 0
  | .typeIIFull => 0

private def canonMatrix {n : ℕ} (c : DelahayeCanon n) : Matrix (Fin 3) (Fin (2 * n)) (Fin 2) :=
  Matrix.of fun i j ↦
    if (j : ℕ) < n then canonHalf c i (j : ℕ)
    else 1 - canonHalf c i.rev (2 * n - 1 - (j : ℕ))

private lemma isComplementSymmetric_canonMatrix {n : ℕ} (c : DelahayeCanon n) :
    IsComplementSymmetric (canonMatrix c) := by
  rw [isComplementSymmetric_def]
  intro i j
  have hj := j.isLt
  simp only [canonMatrix, Matrix.of_apply, Fin.val_rev, Fin.rev_rev]
  by_cases hjn : (j : ℕ) < n
  · have hrev : ¬ (2 * n - (j + 1) < n) := by omega
    simp only [hjn, hrev, ↓reduceIte]
    have heq : 2 * n - 1 - (2 * n - ((j : ℕ) + 1)) = (j : ℕ) := by omega
    rw [heq, fin2_one_sub_one_sub]
  · have hrev : 2 * n - (j + 1) < n := by omega
    simp only [hjn, hrev, ↓reduceIte]
    have heq : 2 * n - 1 - (j : ℕ) = 2 * n - ((j : ℕ) + 1) := by omega
    rw [heq]

private lemma canonMatrix_left {n : ℕ} (c : DelahayeCanon n) (i : Fin 3)
    (j : Fin (2 * n)) (hj : (j : ℕ) < n) :
    canonMatrix c i j = canonHalf c i (j : ℕ) := by
  simp [canonMatrix, hj]

private lemma canonMatrix_right {n : ℕ} (c : DelahayeCanon n) (i : Fin 3)
    (j : Fin (2 * n)) (hj : n ≤ (j : ℕ)) :
    canonMatrix c i j = 1 - canonHalf c i.rev (2 * n - 1 - (j : ℕ)) := by
  have hlt : ¬ ((j : ℕ) < n) := by omega
  simp [canonMatrix, hlt]

private lemma walk_row2_left_zero {n : ℕ} {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)}
    (hn : 0 < n) {c₀ : ℕ} (hrow2 : ∀ j : Fin (2 * n), (j : ℕ) ≤ c₀ → M 2 j = 0)
    (hc₀ : c₀ < 2 * n) :
    ∀ k : ℕ, (hk : k ≤ c₀) →
      ((rectGridGraph 3 (2 * n)).induce (zeroCells M : Set _)).Reachable
        ⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr (hrow2 ⟨0, by omega⟩ (Nat.zero_le _))⟩
        ⟨(2, ⟨k, by omega⟩), mem_zeroCells.mpr (hrow2 ⟨k, by omega⟩ hk)⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | k + 1, hk => by
    let vk : Fin (2 * n) := ⟨k, by omega⟩
    let vk1 : Fin (2 * n) := ⟨k + 1, by omega⟩
    have hadj : ((rectGridGraph 3 (2 * n)).induce (zeroCells M : Set _)).Adj
        ⟨(2, vk), mem_zeroCells.mpr (hrow2 vk (by change k ≤ c₀; omega))⟩
        ⟨(2, vk1), mem_zeroCells.mpr (hrow2 vk1 hk)⟩ := by
      rw [SimpleGraph.induce_adj, rectGridGraph_adj_iff]
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    exact (walk_row2_left_zero hn hrow2 hc₀ k (by omega)).trans hadj.reachable

private lemma adj_down_zero {n : ℕ} {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)}
    (j : Fin (2 * n)) (h1 : M 1 j = 0) (h2 : M 2 j = 0) :
    ((rectGridGraph 3 (2 * n)).induce (zeroCells M : Set _)).Adj
      ⟨(2, j), mem_zeroCells.mpr h2⟩ ⟨(1, j), mem_zeroCells.mpr h1⟩ := by
  rw [SimpleGraph.induce_adj, rectGridGraph_adj_iff]
  exact Or.inr ⟨rfl, Or.inr rfl⟩

private lemma adj_mid_up_zero {n : ℕ} {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)}
    (j : Fin (2 * n)) (h0 : M 0 j = 0) (h1 : M 1 j = 0) :
    ((rectGridGraph 3 (2 * n)).induce (zeroCells M : Set _)).Adj
      ⟨(1, j), mem_zeroCells.mpr h1⟩ ⟨(0, j), mem_zeroCells.mpr h0⟩ := by
  rw [SimpleGraph.induce_adj, rectGridGraph_adj_iff]
  exact Or.inr ⟨rfl, Or.inr rfl⟩

private lemma walk_row0_left_zero {n : ℕ} {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)}
    (hn : 0 < n) {c₀ : ℕ} (hrow0 : ∀ j : Fin (2 * n), (j : ℕ) ≤ c₀ → M 0 j = 0)
    (hc₀ : c₀ < 2 * n) :
    ∀ k : ℕ, (hk : k ≤ c₀) →
      ((rectGridGraph 3 (2 * n)).induce (zeroCells M : Set _)).Reachable
        ⟨(0, ⟨0, by omega⟩), mem_zeroCells.mpr (hrow0 ⟨0, by omega⟩ (Nat.zero_le _))⟩
        ⟨(0, ⟨k, by omega⟩), mem_zeroCells.mpr (hrow0 ⟨k, by omega⟩ hk)⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | k + 1, hk => by
    let vk : Fin (2 * n) := ⟨k, by omega⟩
    let vk1 : Fin (2 * n) := ⟨k + 1, by omega⟩
    have hadj : ((rectGridGraph 3 (2 * n)).induce (zeroCells M : Set _)).Adj
        ⟨(0, vk), mem_zeroCells.mpr (hrow0 vk (by change k ≤ c₀; omega))⟩
        ⟨(0, vk1), mem_zeroCells.mpr (hrow0 vk1 hk)⟩ := by
      rw [SimpleGraph.induce_adj, rectGridGraph_adj_iff]
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    exact (walk_row0_left_zero hn hrow0 hc₀ k (by omega)).trans hadj.reachable

private lemma isGrahamMatrix_canonMatrix {n : ℕ} (hn : 0 < n) (c : DelahayeCanon n) :
    IsGrahamMatrix (canonMatrix c) := by
  have hcs := isComplementSymmetric_canonMatrix c
  refine ⟨hcs, ?_, hcs.connected_oneCells_iff.mpr ?_⟩
  all_goals
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have h20 : canonMatrix c 2 ⟨0, by omega⟩ = 0 := by
      rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]
      cases c <;> simp [canonHalf]
    refine ⟨⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr h20⟩, fun ⟨⟨i, j⟩, hij⟩ ↦ ?_⟩
    rw [Finset.mem_coe, mem_zeroCells] at hij
    have hjlt := j.isLt
    cases c with
    | typeI w =>
      have hrow2 : ∀ j' : Fin (2 * n), (j' : ℕ) ≤ 2 * n - 1 → canonMatrix (.typeI w) 2 j' = 0 := by
        intro j' _
        by_cases hjn : (j' : ℕ) < n
        · simp [canonMatrix_left _ _ _ hjn, canonHalf]
        · simp [canonMatrix_right _ _ _ (by omega : n ≤ (j' : ℕ)), canonHalf,
            show (2 : Fin 3).rev = 0 from rfl]
      have hj_le : (j : ℕ) ≤ 2 * n - 1 := by omega
      have hreach2 : ((rectGridGraph 3 (2 * n)).induce
          (zeroCells (canonMatrix (.typeI w)) : Set _)).Reachable
          ⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr h20⟩
          ⟨(2, j), mem_zeroCells.mpr (hrow2 j hj_le)⟩ := by
        simpa using walk_row2_left_zero hn hrow2 (by omega) (j : ℕ) hj_le
      rcases fin3_cases i with rfl | rfl | rfl
      · exfalso
        by_cases hjn : (j : ℕ) < n
        · simp [canonMatrix_left _ _ _ hjn, canonHalf] at hij
        · simp [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ)), canonHalf,
            show (0 : Fin 3).rev = 2 from rfl] at hij
      · exact hreach2.trans (adj_down_zero j hij (hrow2 j hj_le)).reachable
      · exact hreach2
    | typeIIZero k hk tail =>
      have hkn := k.isLt
      have hrow2 : ∀ j' : Fin (2 * n), (j' : ℕ) ≤ 2 * n - (k : ℕ) - 1 →
          canonMatrix (.typeIIZero k hk tail) 2 j' = 0 := by
        intro j' hj'
        by_cases hjn : (j' : ℕ) < n
        · simp [canonMatrix_left _ _ _ hjn, canonHalf]
        · rw [canonMatrix_right _ _ _ (by omega : n ≤ (j' : ℕ))]
          simp only [canonHalf, show (2 : Fin 3).rev = 0 from rfl, Fin.val_zero,
            show ¬ 2 * n - 1 - (j' : ℕ) < (k : ℕ) by omega, ↓reduceIte]; rfl
      have hrow0 : ∀ j' : Fin (2 * n), (j' : ℕ) ≤ (k : ℕ) - 1 →
          canonMatrix (.typeIIZero k hk tail) 0 j' = 0 := by
        intro j' hj'
        have hjn : (j' : ℕ) < n := by omega
        rw [canonMatrix_left _ _ _ hjn]
        simp [canonHalf]; omega
      have h00 : canonMatrix (.typeIIZero k hk tail) 0 ⟨0, by omega⟩ = 0 := hrow0 _ (Nat.zero_le _)
      have h10 : canonMatrix (.typeIIZero k hk tail) 1 ⟨0, by omega⟩ = 0 := by
        rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; simp [canonHalf, hk]
      have hreach00 : ((rectGridGraph 3 (2 * n)).induce
          (zeroCells (canonMatrix (.typeIIZero k hk tail)) : Set _)).Reachable
          ⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr h20⟩
          ⟨(0, ⟨0, by omega⟩), mem_zeroCells.mpr h00⟩ :=
        (adj_down_zero ⟨0, by omega⟩ h10 h20).reachable.trans
          (adj_mid_up_zero ⟨0, by omega⟩ h00 h10).reachable
      rcases fin3_cases i with rfl | rfl | rfl
      · have hj_lt_k : (j : ℕ) < (k : ℕ) := by
          by_contra hge
          by_cases hjn : (j : ℕ) < n
          · rw [canonMatrix_left _ _ _ hjn] at hij
            simp [canonHalf, show ¬ ((j : ℕ) < (k : ℕ)) from hge] at hij
          · rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))] at hij
            simp [canonHalf, show (0 : Fin 3).rev = 2 from rfl] at hij
        exact hreach00.trans (by
          simpa using walk_row0_left_zero hn hrow0 (by omega) (j : ℕ) (by omega))
      · have hj_bound : (j : ℕ) ≤ 2 * n - (k : ℕ) - 1 := by
          by_contra hgt
          rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))] at hij
          simp only [canonHalf, show (1 : Fin 3).rev = 1 from rfl, Fin.val_one] at hij
          have h1 : 2 * n - 1 - (j : ℕ) < (k : ℕ) := by omega
          rw [dite_eq_left h1] at hij; cases hij
        have hr2 : ((rectGridGraph 3 (2 * n)).induce
            (zeroCells (canonMatrix (.typeIIZero k hk tail)) : Set _)).Reachable
            ⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr h20⟩
            ⟨(2, j), mem_zeroCells.mpr (hrow2 j hj_bound)⟩ := by
          simpa using walk_row2_left_zero hn hrow2 (by omega) (j : ℕ) hj_bound
        exact hr2.trans (adj_down_zero j hij (hrow2 j hj_bound)).reachable
      · have hj_bound : (j : ℕ) ≤ 2 * n - (k : ℕ) - 1 := by
          by_contra hgt
          rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))] at hij
          simp [canonHalf, show (2 : Fin 3).rev = 0 from rfl,
            show 2 * n - 1 - (j : ℕ) < (k : ℕ) by omega] at hij
        simpa using walk_row2_left_zero hn hrow2 (by omega) (j : ℕ) hj_bound
    | typeIISpawn k a ha tail =>
      have hkn := k.isLt; have hak := a.isLt
      have hrow2 : ∀ j' : Fin (2 * n), (j' : ℕ) ≤ 2 * n - (k : ℕ) - 1 →
          canonMatrix (.typeIISpawn k a ha tail) 2 j' = 0 := by
        intro j' hj'
        by_cases hjn : (j' : ℕ) < n
        · simp [canonMatrix_left _ _ _ hjn, canonHalf]
        · rw [canonMatrix_right _ _ _ (by omega : n ≤ (j' : ℕ))]
          simp only [canonHalf, show (2 : Fin 3).rev = 0 from rfl, Fin.val_zero,
            show ¬ 2 * n - 1 - (j' : ℕ) < (k : ℕ) by omega, ↓reduceIte]; rfl
      have hrow0 : ∀ j' : Fin (2 * n), (j' : ℕ) ≤ (k : ℕ) - 1 →
          canonMatrix (.typeIISpawn k a ha tail) 0 j' = 0 := by
        intro j' hj'
        have hjn : (j' : ℕ) < n := by omega
        rw [canonMatrix_left _ _ _ hjn]; simp [canonHalf]; omega
      have h00 : canonMatrix (.typeIISpawn k a ha tail) 0 ⟨0, by omega⟩ = 0 :=
        hrow0 _ (Nat.zero_le _)
      have h10 : canonMatrix (.typeIISpawn k a ha tail) 1 ⟨0, by omega⟩ = 0 := by
        rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; simp [canonHalf, ha]
      have hreach00 : ((rectGridGraph 3 (2 * n)).induce
          (zeroCells (canonMatrix (.typeIISpawn k a ha tail)) : Set _)).Reachable
          ⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr h20⟩
          ⟨(0, ⟨0, by omega⟩), mem_zeroCells.mpr h00⟩ :=
        (adj_down_zero ⟨0, by omega⟩ h10 h20).reachable.trans
          (adj_mid_up_zero ⟨0, by omega⟩ h00 h10).reachable
      rcases fin3_cases i with rfl | rfl | rfl
      · have hj_lt_k : (j : ℕ) < (k : ℕ) := by
          by_contra hge
          by_cases hjn : (j : ℕ) < n
          · rw [canonMatrix_left _ _ _ hjn] at hij
            simp [canonHalf, show ¬ ((j : ℕ) < (k : ℕ)) from hge] at hij
          · rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))] at hij
            simp [canonHalf, show (0 : Fin 3).rev = 2 from rfl] at hij
        exact hreach00.trans (by
          simpa using walk_row0_left_zero hn hrow0 (by omega) (j : ℕ) (by omega))
      · by_cases hj_bound : (j : ℕ) ≤ 2 * n - (k : ℕ) - 1
        · have hr2 : ((rectGridGraph 3 (2 * n)).induce
              (zeroCells (canonMatrix (.typeIISpawn k a ha tail)) : Set _)).Reachable
              ⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr h20⟩
              ⟨(2, j), mem_zeroCells.mpr (hrow2 j hj_bound)⟩ := by
            simpa using walk_row2_left_zero hn hrow2 (by omega) (j : ℕ) hj_bound
          exact hr2.trans (adj_down_zero j hij (hrow2 j hj_bound)).reachable
        · have hjn : n ≤ (j : ℕ) := by omega
          have hmid : ∀ t : ℕ, 2 * n - (k : ℕ) - 1 ≤ t → t ≤ (j : ℕ) → (ht : t < 2 * n) →
              canonMatrix (.typeIISpawn k a ha tail) 1 ⟨t, ht⟩ = 0 := by
            intro t ht1 ht2 ht
            rw [canonMatrix_right _ _ _ (by omega : n ≤ t)]
            simp only [canonHalf, show (1 : Fin 3).rev = 1 from rfl, Fin.val_one]
            have ha_le : (a : ℕ) ≤ 2 * n - 1 - (j : ℕ) := by
              by_contra hlt
              rw [canonMatrix_right _ _ _ hjn] at hij
              simp only [canonHalf, show (1 : Fin 3).rev = 1 from rfl, Fin.val_one] at hij
              rw [dite_eq_left (by omega : 2 * n - 1 - (j : ℕ) < (a : ℕ))] at hij
              cases hij
            rw [dite_eq_right (by omega : ¬ 2 * n - 1 - t < (a : ℕ)),
              dite_eq_left (by omega : 2 * n - 1 - t ≤ (k : ℕ))]
            rfl
          let startCol : Fin (2 * n) := ⟨2 * n - (k : ℕ) - 1, by omega⟩
          have hstep : ∀ t : ℕ, (ht1 : 2 * n - (k : ℕ) - 1 ≤ t) → (ht2 : t ≤ (j : ℕ)) →
              ((rectGridGraph 3 (2 * n)).induce
                (zeroCells (canonMatrix (.typeIISpawn k a ha tail)) : Set _)).Reachable
                ⟨(1, startCol), mem_zeroCells.mpr (hmid _ le_rfl (by omega) (by omega))⟩
                ⟨(1, ⟨t, by omega⟩), mem_zeroCells.mpr (hmid t ht1 ht2 (by omega))⟩ := by
            intro t ht1 ht2
            induction t with
            | zero => omega
            | succ t ih =>
              rcases Nat.eq_or_lt_of_le ht1 with heq | hlt
              · have hfin : startCol = ⟨t + 1, by omega⟩ := Fin.ext heq
                simp only [hfin]; exact SimpleGraph.Reachable.refl _
              · let vt : Fin (2 * n) := ⟨t, by omega⟩
                let vt1 : Fin (2 * n) := ⟨t + 1, by omega⟩
                have hadj : ((rectGridGraph 3 (2 * n)).induce
                      (zeroCells (canonMatrix (.typeIISpawn k a ha tail)) : Set _)).Adj
                    ⟨(1, vt), mem_zeroCells.mpr (hmid t (by omega) (by omega) (by omega))⟩
                    ⟨(1, vt1), mem_zeroCells.mpr (hmid (t + 1) ht1 ht2 (by omega))⟩ := by
                  rw [SimpleGraph.induce_adj, rectGridGraph_adj_iff]
                  exact Or.inl ⟨rfl, Or.inl rfl⟩
                exact (ih (by omega) (by omega)).trans hadj.reachable
          have hr2 : ((rectGridGraph 3 (2 * n)).induce
              (zeroCells (canonMatrix (.typeIISpawn k a ha tail)) : Set _)).Reachable
              ⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr h20⟩
              ⟨(2, startCol), mem_zeroCells.mpr (hrow2 startCol le_rfl)⟩ :=
            walk_row2_left_zero hn hrow2 (by omega) (2 * n - (k : ℕ) - 1) le_rfl
          have hup := adj_down_zero startCol
            (hmid _ le_rfl (by omega) (by omega)) (hrow2 _ le_rfl)
          exact hr2.trans (hup.reachable.trans (by
            simpa using hstep (j : ℕ) (by omega) le_rfl))
      · have hj_bound : (j : ℕ) ≤ 2 * n - (k : ℕ) - 1 := by
          by_contra hgt
          rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))] at hij
          simp [canonHalf, show (2 : Fin 3).rev = 0 from rfl,
            show 2 * n - 1 - (j : ℕ) < (k : ℕ) by omega] at hij
        simpa using walk_row2_left_zero hn hrow2 (by omega) (j : ℕ) hj_bound
    | typeIIFull =>
      have hjn : (j : ℕ) < n := by
        by_contra hge
        rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))] at hij
        simp [canonHalf] at hij
      have hrow2 : ∀ j' : Fin (2 * n), (j' : ℕ) ≤ n - 1 →
          canonMatrix (.typeIIFull : DelahayeCanon n) 2 j' = 0 := by
        intro j' hj'; rw [canonMatrix_left _ _ _ (by omega)]; rfl
      have hr2 : ((rectGridGraph 3 (2 * n)).induce
          (zeroCells (canonMatrix (.typeIIFull : DelahayeCanon n)) : Set _)).Reachable
          ⟨(2, ⟨0, by omega⟩), mem_zeroCells.mpr h20⟩
          ⟨(2, j), mem_zeroCells.mpr (hrow2 j (by omega))⟩ := by
        simpa using walk_row2_left_zero hn hrow2 (by omega) (j : ℕ) (by omega)
      rcases fin3_cases i with rfl | rfl | rfl
      · exact hr2.trans ((adj_down_zero j (by rw [canonMatrix_left _ _ _ hjn]; rfl)
          (hrow2 j (by omega))).reachable.trans (adj_mid_up_zero j hij
          (by rw [canonMatrix_left _ _ _ hjn]; rfl)).reachable)
      · exact hr2.trans (adj_down_zero j hij (hrow2 j (by omega))).reachable
      · exact hr2

private def row0ZeroCount {n : ℕ} (M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)) : ℕ :=
  #(Finset.univ.filter fun j : Fin (2 * n) ↦ M 0 j = 0)

private lemma row0ZeroCount_canon {n : ℕ} (hn : 0 < n) (c : DelahayeCanon n) :
    match c with
    | .typeI _ => row0ZeroCount (canonMatrix c) = 0
    | .typeIIZero k _ _ => row0ZeroCount (canonMatrix c) = (k : ℕ)
    | .typeIISpawn k _ _ _ => row0ZeroCount (canonMatrix c) = (k : ℕ)
    | .typeIIFull => row0ZeroCount (canonMatrix c) = n := by
  have hcard : ∀ (m : ℕ) (_ : m ≤ 2 * n),
      #(Finset.univ.filter fun j : Fin (2 * n) ↦ (j : ℕ) < m) = m := by
    intro m hm
    refine (Finset.card_bij (fun (j : Fin (2 * n)) _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun x hx ↦ ⟨(⟨x, by rw [Finset.mem_range] at hx; omega⟩ : Fin (2 * n)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩).trans
      (Finset.card_range m)
  cases c with
  | typeI w =>
    simp only [row0ZeroCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies]
    intro j
    by_cases hjn : (j : ℕ) < n
    · simp [canonMatrix_left _ _ _ hjn, canonHalf]
    · simp [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ)), canonHalf,
        show (0 : Fin 3).rev = 2 from rfl]
  | typeIIZero k hk tail =>
    have hkn := k.isLt
    have hfilt : (Finset.univ.filter fun j : Fin (2 * n) ↦
        canonMatrix (.typeIIZero k hk tail) 0 j = 0) =
        Finset.univ.filter fun j : Fin (2 * n) ↦ (j : ℕ) < (k : ℕ) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjn : (j : ℕ) < n
      · rw [canonMatrix_left _ _ _ hjn]; simp [canonHalf]
      · rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))]
        simp [canonHalf, show (0 : Fin 3).rev = 2 from rfl]; omega
    rw [row0ZeroCount, hfilt, hcard _ (by omega)]
  | typeIISpawn k a ha tail =>
    have hkn := k.isLt
    have hfilt : (Finset.univ.filter fun j : Fin (2 * n) ↦
        canonMatrix (.typeIISpawn k a ha tail) 0 j = 0) =
        Finset.univ.filter fun j : Fin (2 * n) ↦ (j : ℕ) < (k : ℕ) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjn : (j : ℕ) < n
      · rw [canonMatrix_left _ _ _ hjn]; simp [canonHalf]
      · rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))]
        simp [canonHalf, show (0 : Fin 3).rev = 2 from rfl]; omega
    rw [row0ZeroCount, hfilt, hcard _ (by omega)]
  | typeIIFull =>
    have hfilt : (Finset.univ.filter fun j : Fin (2 * n) ↦
        canonMatrix (.typeIIFull : DelahayeCanon n) 0 j = 0) =
        Finset.univ.filter fun j : Fin (2 * n) ↦ (j : ℕ) < n := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjn : (j : ℕ) < n
      · rw [canonMatrix_left _ _ _ hjn]; simp [canonHalf, hjn]
      · rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ))]
        simp [canonHalf, hjn]
    rw [row0ZeroCount, hfilt, hcard _ (by omega)]

private lemma row0ZeroCount_le_n {n : ℕ} (hn : 0 < n) (c : DelahayeCanon n) :
    row0ZeroCount (canonMatrix c) ≤ n := by
  have h := row0ZeroCount_canon hn c
  cases c with
  | typeI => omega
  | typeIIZero k => have := k.isLt; omega
  | typeIISpawn k => have := k.isLt; omega
  | typeIIFull => omega

private lemma row0ZeroCount_complement {n : ℕ} {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)} :
    row0ZeroCount (complementMatrix M) = 2 * n - row0ZeroCount M := by
  have hcompl : (Finset.univ.filter fun j : Fin (2 * n) ↦ complementMatrix M 0 j = 0) =
      (Finset.univ.filter fun j : Fin (2 * n) ↦ M 0 j = 0)ᶜ := by
    ext j
    rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, complementMatrix_apply]
    rcases fin2_cases'' (M 0 j) with h | h <;> rw [h] <;> decide
  rw [row0ZeroCount, hcompl, Finset.card_compl, Fintype.card_fin, row0ZeroCount]

private lemma row0ZeroCount_flipV {n : ℕ} {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)}
    (hcs : IsComplementSymmetric M) :
    row0ZeroCount (actMatrixIso (rectFlipVIso 3 (2 * n)) M) = 2 * n - row0ZeroCount M := by
  rw [← row0ZeroCount_complement (M := M)]
  simp only [row0ZeroCount]
  refine Finset.card_bij (fun (j : Fin (2 * n)) _ ↦ j.rev)
    (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : M (0 : Fin 3).rev j = 0 := hj.2
    rw [show (0 : Fin 3).rev = 2 from rfl] at h0
    have h := hcs 2 j; rw [show (2 : Fin 3).rev = 0 from rfl] at h
    simp only [complementMatrix_apply]; rw [h] at h0; exact h0
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : 1 - M 0 j = 0 := hj.2
    simp only [actMatrixIso_apply, rectFlipVIso_symm_apply, show (0 : Fin 3).rev = 2 from rfl]
    have h := hcs 2 j.rev; rw [show (2 : Fin 3).rev = 0 from rfl, Fin.rev_rev] at h
    rw [h]; exact h0

private lemma actMatrixIso_rot180_eq_complement {n : ℕ}
    {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)} (hcs : IsComplementSymmetric M) :
    actMatrixIso (rectRot180Iso 3 (2 * n)) M = complementMatrix M := by
  apply Matrix.ext; intro i j
  simp only [actMatrixIso_apply, rectRot180Iso_symm_apply, complementMatrix_apply]
  rw [hcs i j, fin2_one_sub_one_sub]

private lemma complementMatrix_act_flipH {n : ℕ}
    {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)} (hcs : IsComplementSymmetric M) :
    complementMatrix (actMatrixIso (rectFlipHIso 3 (2 * n)) M) =
      actMatrixIso (rectFlipVIso 3 (2 * n)) M := by
  apply Matrix.ext; intro i j
  simp only [complementMatrix_apply, actMatrixIso_apply, rectFlipHIso_symm_apply,
    rectFlipVIso_symm_apply]
  have h := hcs i j.rev
  rw [Fin.rev_rev] at h
  rcases fin2_cases'' (M i.rev j) with h1 | h1 <;> rw [h1] at h ⊢ <;> rw [h] <;> decide

private lemma row0ZeroCount_flipH {n : ℕ} (M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)) :
    row0ZeroCount (actMatrixIso (rectFlipHIso 3 (2 * n)) M) = row0ZeroCount M := by
  simp only [row0ZeroCount]
  refine Finset.card_bij (fun (j : Fin (2 * n)) _ ↦ j.rev)
    (fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by simpa [actMatrixIso_apply, rectFlipHIso_symm_apply] using hj.2⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by simpa [actMatrixIso_apply, rectFlipHIso_symm_apply] using hj.2⟩,
      Fin.rev_rev j⟩)

private lemma eq_typeIIFull_of_row0ZeroCount_eq_n {n : ℕ} (hn : 0 < n) (c : DelahayeCanon n)
    (hc : row0ZeroCount (canonMatrix c) = n) : c = .typeIIFull := by
  have h := row0ZeroCount_canon hn c
  cases c with
  | typeI => omega
  | typeIIZero k => have := k.isLt; omega
  | typeIISpawn k => have := k.isLt; omega
  | typeIIFull => rfl

private lemma canonMatrix_orbit_eq {n : ℕ} (hn : 0 < n) (c₁ c₂ : DelahayeCanon n)
    (heq : Graham3RectSymEquiv
      ⟨canonMatrix c₁, mem_grahamMatrices.mpr (isGrahamMatrix_canonMatrix hn c₁)⟩
      ⟨canonMatrix c₂, mem_grahamMatrices.mpr (isGrahamMatrix_canonMatrix hn c₂)⟩) :
    canonMatrix c₁ = canonMatrix c₂ := by
  obtain ⟨σ, hσ, b, hM₂⟩ := heq
  change canonMatrix c₂ =
    if b then complementMatrix (actMatrixIso σ (canonMatrix c₁))
    else actMatrixIso σ (canonMatrix c₁) at hM₂
  have hcs₁ := isComplementSymmetric_canonMatrix c₁
  have hle₁ := row0ZeroCount_le_n hn c₁
  have hle₂ := row0ZeroCount_le_n hn c₂
  have hcomp_case : canonMatrix c₂ = complementMatrix (canonMatrix c₁) →
      canonMatrix c₁ = canonMatrix c₂ := fun h ↦ by
    have hcnt := congrArg row0ZeroCount h
    rw [row0ZeroCount_complement] at hcnt
    have h1 : c₁ = .typeIIFull := eq_typeIIFull_of_row0ZeroCount_eq_n hn c₁ (by omega)
    have h2 : c₂ = .typeIIFull := eq_typeIIFull_of_row0ZeroCount_eq_n hn c₂ (by omega)
    subst h1 h2; rfl
  have hflipH_case : canonMatrix c₂ = actMatrixIso (rectFlipHIso 3 (2 * n)) (canonMatrix c₁) →
      canonMatrix c₁ = canonMatrix c₂ := fun h ↦ by
    have hcnt := congrArg row0ZeroCount h
    rw [row0ZeroCount_flipH] at hcnt
    exfalso
    cases c₁ with
    | typeI w₁ =>
      have hz₂ : row0ZeroCount (canonMatrix c₂) = 0 := by
        have := row0ZeroCount_canon hn (.typeI w₁); omega
      have hc₂ : ∃ w₂, c₂ = .typeI w₂ := by
        cases c₂ with
        | typeI w₂ => exact ⟨w₂, rfl⟩
        | typeIIZero k₂ hk₂ tail₂ =>
          have := row0ZeroCount_canon hn (.typeIIZero k₂ hk₂ tail₂); omega
        | typeIISpawn k₂ a₂ ha₂ tail₂ =>
          have := row0ZeroCount_canon hn (.typeIISpawn k₂ a₂ ha₂ tail₂); have := a₂.isLt; omega
        | typeIIFull =>
          have := row0ZeroCount_canon hn (.typeIIFull : DelahayeCanon n); omega
      obtain ⟨w₂, rfl⟩ := hc₂
      have h10_2 : canonMatrix (.typeI w₂) 1 ⟨0, by omega⟩ = 0 := by
        rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; simp [canonHalf]
      have h10_1 : (actMatrixIso (rectFlipHIso 3 (2 * n)) (canonMatrix (.typeI w₁))) 1
          ⟨0, by omega⟩ = 1 := by
        simp only [actMatrixIso_apply, rectFlipHIso_symm_apply]
        have hrev0 : (⟨0, by omega⟩ : Fin (2 * n)).rev = ⟨2 * n - 1, by omega⟩ := by ext; simp
        rw [hrev0, canonMatrix_right _ _ _ (by dsimp; omega)]
        simp only [canonHalf, show (1 : Fin 3).rev = 1 from rfl,
          show 2 * n - 1 - (2 * n - 1) = 0 from by omega, ↓reduceDIte]
        rfl
      have hval := congrArg (fun M ↦ M 1 ⟨0, by omega⟩) h
      rw [h10_2, h10_1] at hval; cases hval
    | typeIIZero k₁ hk₁ t₁ =>
      have hc₂_not : ∀ w₂, c₂ ≠ .typeI w₂ := fun w₂ hc ↦ by
        subst hc; have := row0ZeroCount_canon hn (.typeI w₂)
        have := row0ZeroCount_canon hn (.typeIIZero k₁ hk₁ t₁); omega
      have h00_2 : canonMatrix c₂ 0 ⟨0, by omega⟩ = 0 := by
        cases c₂ with
        | typeI w₂ => exact False.elim (hc₂_not w₂ rfl)
        | typeIIZero k₂ hk₂ =>
          rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; simp [canonHalf, hk₂]
        | typeIISpawn k₂ a₂ ha₂ =>
          have := a₂.isLt; rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; simp [canonHalf]; omega
        | typeIIFull => rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; rfl
      have h00_1 : (actMatrixIso (rectFlipHIso 3 (2 * n))
          (canonMatrix (.typeIIZero k₁ hk₁ t₁))) 0 ⟨0, by omega⟩ = 1 := by
        simp only [actMatrixIso_apply, rectFlipHIso_symm_apply]
        have hrev0 : (⟨0, by omega⟩ : Fin (2 * n)).rev = ⟨2 * n - 1, by omega⟩ := by ext; simp
        rw [hrev0, canonMatrix_right _ _ _ (by dsimp; omega)]
        simp [canonHalf, show (0 : Fin 3).rev = 2 from rfl]
      have hval := congrArg (fun M ↦ M 0 ⟨0, by omega⟩) h
      rw [h00_2, h00_1] at hval; cases hval
    | typeIISpawn k₁ a₁ ha₁ t₁ =>
      have hc₂_not : ∀ w₂, c₂ ≠ .typeI w₂ := fun w₂ hc ↦ by
        subst hc; have := row0ZeroCount_canon hn (.typeI w₂)
        have := row0ZeroCount_canon hn (.typeIISpawn k₁ a₁ ha₁ t₁); have := a₁.isLt; omega
      have h00_2 : canonMatrix c₂ 0 ⟨0, by omega⟩ = 0 := by
        cases c₂ with
        | typeI w₂ => exact False.elim (hc₂_not w₂ rfl)
        | typeIIZero k₂ hk₂ =>
          rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; simp [canonHalf, hk₂]
        | typeIISpawn k₂ a₂ ha₂ =>
          have := a₂.isLt; rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; simp [canonHalf]; omega
        | typeIIFull => rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; rfl
      have h00_1 : (actMatrixIso (rectFlipHIso 3 (2 * n))
          (canonMatrix (.typeIISpawn k₁ a₁ ha₁ t₁))) 0 ⟨0, by omega⟩ = 1 := by
        simp only [actMatrixIso_apply, rectFlipHIso_symm_apply]
        have hrev0 : (⟨0, by omega⟩ : Fin (2 * n)).rev = ⟨2 * n - 1, by omega⟩ := by ext; simp
        rw [hrev0, canonMatrix_right _ _ _ (by dsimp; omega)]
        simp [canonHalf, show (0 : Fin 3).rev = 2 from rfl]
      have hval := congrArg (fun M ↦ M 0 ⟨0, by omega⟩) h
      rw [h00_2, h00_1] at hval; cases hval
    | typeIIFull =>
      have hc₂_eq : c₂ = .typeIIFull := eq_typeIIFull_of_row0ZeroCount_eq_n hn c₂ (by
        have := row0ZeroCount_canon hn (.typeIIFull : DelahayeCanon n); omega)
      subst hc₂_eq
      have h00_2 : canonMatrix (.typeIIFull : DelahayeCanon n) 0 ⟨0, by omega⟩ = 0 := by
        rw [canonMatrix_left _ _ _ (by dsimp; exact hn)]; rfl
      have h00_1 : (actMatrixIso (rectFlipHIso 3 (2 * n))
          (canonMatrix (.typeIIFull : DelahayeCanon n))) 0 ⟨0, by omega⟩ = 1 := by
        simp only [actMatrixIso_apply, rectFlipHIso_symm_apply]
        have hrev0 : (⟨0, by omega⟩ : Fin (2 * n)).rev = ⟨2 * n - 1, by omega⟩ := by ext; simp
        rw [hrev0, canonMatrix_right _ _ _ (by dsimp; omega)]
        simp [canonHalf]
      have hval := congrArg (fun M ↦ M 0 ⟨0, by omega⟩) h
      rw [h00_2, h00_1] at hval; cases hval
  have hflipV_case : canonMatrix c₂ = actMatrixIso (rectFlipVIso 3 (2 * n)) (canonMatrix c₁) →
      canonMatrix c₁ = canonMatrix c₂ := fun h ↦ by
    have hcnt := congrArg row0ZeroCount h
    rw [row0ZeroCount_flipV hcs₁] at hcnt
    have h1 : c₁ = .typeIIFull := eq_typeIIFull_of_row0ZeroCount_eq_n hn c₁ (by omega)
    have h2 : c₂ = .typeIIFull := eq_typeIIFull_of_row0ZeroCount_eq_n hn c₂ (by omega)
    subst h1 h2; rfl
  rcases hσ with rfl | rfl | rfl | rfl
  · cases b
    · simpa using hM₂.symm
    · exact hcomp_case (by simpa using hM₂)
  · cases b
    · exact hflipH_case (by simpa using hM₂)
    · simp only [↓reduceIte, complementMatrix_act_flipH hcs₁] at hM₂
      exact hflipV_case hM₂
  · cases b
    · exact hflipV_case (by simpa using hM₂)
    · simp only [↓reduceIte] at hM₂
      have hcf : complementMatrix (actMatrixIso (rectFlipVIso 3 (2 * n)) (canonMatrix c₁)) =
          actMatrixIso (rectFlipHIso 3 (2 * n)) (canonMatrix c₁) := by
        rw [← complementMatrix_act_flipH hcs₁, complementMatrix_complementMatrix]
      rw [hcf] at hM₂; exact hflipH_case hM₂
  · rw [actMatrixIso_rot180_eq_complement hcs₁] at hM₂
    cases b
    · exact hcomp_case (by simpa using hM₂)
    · simp only [↓reduceIte, complementMatrix_complementMatrix] at hM₂; exact hM₂.symm

private lemma canonMatrix_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (canonMatrix (n := n)) := by
  intro c₁ c₂ h
  have hcnt := congrArg row0ZeroCount h
  have hr₁ := row0ZeroCount_canon hn c₁
  have hr₂ := row0ZeroCount_canon hn c₂
  cases c₁ with
  | typeI w₁ =>
    cases c₂ with
    | typeI w₂ =>
      congr 1; funext t
      have hval := congrArg (fun M ↦ M 1 ⟨(t : ℕ) + 1, by have := t.isLt; omega⟩) h
      rw [canonMatrix_left _ _ _ (by have := t.isLt; dsimp; omega),
        canonMatrix_left _ _ _ (by have := t.isLt; dsimp; omega)] at hval
      simp only [canonHalf, show (t : ℕ) + 1 ≠ 0 by omega, ↓reduceDIte,
        show (t : ℕ) + 1 < n by have := t.isLt; omega] at hval
      exact hval
    | typeIIZero _ hk => omega
    | typeIISpawn _ a ha => have := a.isLt; omega
    | typeIIFull => omega
  | typeIIZero k₁ hk₁ t₁ =>
    cases c₂ with
    | typeI => omega
    | typeIIZero k₂ hk₂ t₂ =>
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk; congr 1; funext idx
      have hval := congrArg (fun M ↦ M 1 ⟨(k₁ : ℕ) + (idx : ℕ), by have := idx.isLt; omega⟩) h
      rw [canonMatrix_left _ _ _ (by have := idx.isLt; dsimp; omega),
        canonMatrix_left _ _ _ (by have := idx.isLt; dsimp; omega)] at hval
      simp only [canonHalf, Fin.val_one, show ¬ ((k₁ : ℕ) + (idx : ℕ) < (k₁ : ℕ)) by omega,
        ↓reduceDIte, show (k₁ : ℕ) + (idx : ℕ) < n by have := idx.isLt; omega] at hval
      convert hval using 2 <;> exact Fin.ext (by dsimp; omega)
    | typeIISpawn k₂ a₂ ha₂ t₂ =>
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk
      have hval := congrArg (fun M ↦ M 1 ⟨(a₂ : ℕ), by have := a₂.isLt; have := k₁.isLt; omega⟩) h
      rw [canonMatrix_left _ _ _ (by have := a₂.isLt; have := k₁.isLt; dsimp; omega),
        canonMatrix_left _ _ _ (by have := a₂.isLt; have := k₁.isLt; dsimp; omega)] at hval
      simp [canonHalf, a₂.isLt] at hval
    | typeIIFull => have := k₁.isLt; omega
  | typeIISpawn k₁ a₁ ha₁ t₁ =>
    cases c₂ with
    | typeI => have := a₁.isLt; omega
    | typeIIZero k₂ hk₂ t₂ =>
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk
      have hval := congrArg (fun M ↦ M 1 ⟨(a₁ : ℕ), by have := a₁.isLt; have := k₁.isLt; omega⟩) h
      rw [canonMatrix_left _ _ _ (by have := a₁.isLt; have := k₁.isLt; dsimp; omega),
        canonMatrix_left _ _ _ (by have := a₁.isLt; have := k₁.isLt; dsimp; omega)] at hval
      simp [canonHalf, a₁.isLt] at hval
    | typeIISpawn k₂ a₂ ha₂ t₂ =>
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk
      have ha : a₁ = a₂ := Fin.ext <| by_contra fun hne ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hval := congrArg
            (fun M ↦ M 1 ⟨(a₁ : ℕ), by have := a₁.isLt; have := k₁.isLt; omega⟩) h
          rw [canonMatrix_left _ _ _ (by have := a₁.isLt; have := k₁.isLt; dsimp; omega),
            canonMatrix_left _ _ _ (by have := a₁.isLt; have := k₁.isLt; dsimp; omega)] at hval
          simp only [canonHalf, Fin.val_one] at hval
          rw [dite_eq_right (by omega : ¬ (a₁ : ℕ) < (a₁ : ℕ)),
            dite_eq_left (le_of_lt a₁.isLt), dite_eq_left hlt] at hval
          cases hval
        · have hval := congrArg
            (fun M ↦ M 1 ⟨(a₂ : ℕ), by have := a₂.isLt; have := k₁.isLt; omega⟩) h
          rw [canonMatrix_left _ _ _ (by have := a₂.isLt; have := k₁.isLt; dsimp; omega),
            canonMatrix_left _ _ _ (by have := a₂.isLt; have := k₁.isLt; dsimp; omega)] at hval
          simp only [canonHalf, Fin.val_one] at hval
          rw [dite_eq_left hgt, dite_eq_right (by omega : ¬ (a₂ : ℕ) < (a₂ : ℕ)),
            dite_eq_left (le_of_lt a₂.isLt)] at hval
          cases hval
      subst ha; congr 1; funext idx
      have hval := congrArg
        (fun M ↦ M 1 ⟨(k₁ : ℕ) + 1 + (idx : ℕ), by have := idx.isLt; omega⟩) h
      rw [canonMatrix_left _ _ _ (by have := idx.isLt; dsimp; omega),
        canonMatrix_left _ _ _ (by have := idx.isLt; dsimp; omega)] at hval
      simp only [canonHalf, Fin.val_one, show ¬ ((k₁ : ℕ) + 1 + (idx : ℕ) < (a₁ : ℕ)) by omega,
        show ¬ ((k₁ : ℕ) + 1 + (idx : ℕ) ≤ (k₁ : ℕ)) by omega,
        show (k₁ : ℕ) + 1 + (idx : ℕ) < n by have := idx.isLt; omega, ↓reduceDIte] at hval
      convert hval using 2 <;> exact Fin.ext (by dsimp; omega)
    | typeIIFull => have := k₁.isLt; omega
  | typeIIFull =>
    cases c₂ with
    | typeI => omega
    | typeIIZero k₂ => have := k₂.isLt; omega
    | typeIISpawn k₂ => have := k₂.isLt; omega
    | typeIIFull => rfl

private lemma grahamMatrix_top_row_zero_of_corners3 {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)} (hM : IsGrahamMatrix M)
    (htl : M 0 ⟨0, by omega⟩ = 0) (htr : M 0 ⟨2 * n - 1, by omega⟩ = 0) :
    ∀ j : Fin (2 * n), M 0 j = 0 := by
  have hbot := grahamMatrix_bottom_row_zero_of_corners (m := 3) (n := 2 * n) (by decide) (by omega)
    (hM.actMatrixIso (rectFlipVIso 3 (2 * n))) (by simpa using htl) (by simpa using htr)
  intro j; simpa using hbot j

private lemma grahamMatrix_top_row_monotone_of_corners3 {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)} (hM : IsGrahamMatrix M)
    (htl : M 0 ⟨0, by omega⟩ = 0) (htr : M 0 ⟨2 * n - 1, by omega⟩ = 1) :
    ∀ j k : Fin (2 * n), (j : ℕ) ≤ (k : ℕ) → M 0 j = 1 → M 0 k = 1 := by
  have hmono := grahamMatrix_bottom_row_monotone_of_corners (m := 3) (n := 2 * n)
    (by decide) (by omega) (hM.actMatrixIso (rectFlipVIso 3 (2 * n)))
    (by simpa using htl) (by simpa using htr)
  intro j k hjk hj1; simpa using hmono j k hjk (by simpa using hj1)

private lemma canonMatrix_eq_of_left_eq {n : ℕ} (c : DelahayeCanon n)
    {M : Matrix (Fin 3) (Fin (2 * n)) (Fin 2)} (hcs : IsComplementSymmetric M)
    (hleft : ∀ (i : Fin 3) (j : Fin (2 * n)), (j : ℕ) < n → M i j = canonHalf c i (j : ℕ)) :
    M = canonMatrix c := by
  apply Matrix.ext; intro i j
  by_cases hjn : (j : ℕ) < n
  · rw [canonMatrix_left _ _ _ hjn, hleft i j hjn]
  · rw [canonMatrix_right _ _ _ (by omega : n ≤ (j : ℕ)), hcs i j]
    have hrev_lt : (j.rev : ℕ) < n := by rw [Fin.val_rev]; omega
    have hrev_val : (j.rev : ℕ) = 2 * n - 1 - (j : ℕ) := by rw [Fin.val_rev]; omega
    rw [← hrev_val, hleft i.rev j.rev hrev_lt]

private lemma exists_graham3RectSym_canonMatrix {n : ℕ} (hn : 0 < n)
    (M : grahamMatrices 3 (2 * n)) :
    ∃ c : DelahayeCanon n, (graham3RectSymSetoid n).r M
      ⟨canonMatrix c, mem_grahamMatrices.mpr (isGrahamMatrix_canonMatrix hn c)⟩ := by
  have hM : IsGrahamMatrix M.1 := mem_grahamMatrices.mp M.2
  by_cases hconst : (∀ j : Fin (2 * n), M.1 0 j = 0) ∨ (∀ j : Fin (2 * n), M.1 0 j = 1)
  · obtain ⟨b₁, hM₁_graham, htop1⟩ :
        ∃ b₁ : Bool,
          let M₁ := if b₁ then complementMatrix M.1 else M.1
          IsGrahamMatrix M₁ ∧ ∀ j : Fin (2 * n), M₁ 0 j = 1 := by
      rcases hconst with h0 | h1
      · exact ⟨true, IsGrahamMatrix.complement.mpr hM, fun j ↦ by simp [h0 j]⟩
      · exact ⟨false, hM, h1⟩
    set M₁ := if b₁ then complementMatrix M.1 else M.1
    obtain ⟨σ₂, hσ₂, hM₂_graham, htop2, h10_2⟩ :
        ∃ σ₂ ∈ ({RelIso.refl _, rectFlipHIso 3 (2 * n)} :
            Set (rectGridGraph 3 (2 * n) ≃g rectGridGraph 3 (2 * n))),
          let M₂ := actMatrixIso σ₂ M₁
          IsGrahamMatrix M₂ ∧ (∀ j : Fin (2 * n), M₂ 0 j = 1) ∧ M₂ 1 ⟨0, by omega⟩ = 0 := by
      rcases fin2_cases'' (M₁ 1 ⟨0, by omega⟩) with h0 | h1
      · exact ⟨RelIso.refl _, Set.mem_insert _ _, by simpa using hM₁_graham,
          by simpa using htop1, by simpa using h0⟩
      · refine ⟨rectFlipHIso 3 (2 * n), by simp, hM₁_graham.actMatrixIso _,
          fun j ↦ by rw [actMatrixIso_apply, rectFlipHIso_symm_apply]; exact htop1 _, ?_⟩
        simp only [actMatrixIso_apply, rectFlipHIso_symm_apply]
        have hcs := hM₁_graham.1 1 ⟨0, by omega⟩
        rw [show (1 : Fin 3).rev = 1 from rfl, h1] at hcs
        rcases fin2_cases'' (M₁ 1 (⟨0, by omega⟩ : Fin (2 * n)).rev) with h | h
        · exact h
        · rw [h] at hcs; cases hcs
    let M₂ := actMatrixIso σ₂ M₁
    let w : Fin (n - 1) → Fin 2 := fun t ↦ M₂ 1 ⟨(t : ℕ) + 1, by have := t.isLt; omega⟩
    have hM₂_canon : M₂ = canonMatrix (.typeI w) := by
      refine canonMatrix_eq_of_left_eq (.typeI w) hM₂_graham.1 fun i j hjn ↦ ?_
      rcases fin3_cases i with rfl | rfl | rfl
      · exact htop2 j
      · simp only [canonHalf, Fin.val_one]
        split_ifs with hj0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact h10_2
        · simp only [w]; congr 2; exact Fin.ext (by dsimp; omega)
      · have hcs := hM₂_graham.1 2 j
        rw [show (2 : Fin 3).rev = 0 from rfl, htop2 j.rev] at hcs
        exact hcs
    refine ⟨.typeI w, ?_⟩
    change Graham3RectSymEquiv M ⟨canonMatrix (.typeI w), _⟩
    refine ⟨σ₂, ?_, b₁, ?_⟩
    · rcases hσ₂ with rfl | rfl <;> simp
    · change canonMatrix (.typeI w) =
        if b₁ = true then complementMatrix (actMatrixIso σ₂ M.1) else actMatrixIso σ₂ M.1
      rw [← hM₂_canon]; change actMatrixIso σ₂ M₁ = _; dsimp only [M₁]; cases b₁ <;> simp
  · push Not at hconst
    obtain ⟨b₁, hM₁_graham, h00_1, hnotall0⟩ :
        ∃ b₁ : Bool,
          let M₁ := if b₁ then complementMatrix M.1 else M.1
          IsGrahamMatrix M₁ ∧ M₁ 0 ⟨0, by omega⟩ = 0 ∧ ∃ j : Fin (2 * n), M₁ 0 j = 1 := by
      rcases fin2_cases'' (M.1 0 ⟨0, by omega⟩) with h0 | h1
      · obtain ⟨j, hj⟩ := hconst.1
        exact ⟨false, hM, h0, j, (fin2_cases'' (M.1 0 j)).resolve_left hj⟩
      · obtain ⟨j, hj⟩ := hconst.2
        exact ⟨true, IsGrahamMatrix.complement.mpr hM, by simp [h1], j,
          by simp [(fin2_cases'' (M.1 0 j)).resolve_right hj]⟩
    set M₁ := if b₁ then complementMatrix M.1 else M.1
    have htr1 : M₁ 0 ⟨2 * n - 1, by omega⟩ = 1 := by
      by_contra hne
      have h0 := (fin2_cases'' (M₁ 0 ⟨2 * n - 1, by omega⟩)).resolve_right hne
      obtain ⟨j, hj⟩ := hnotall0
      have := grahamMatrix_top_row_zero_of_corners3 hn hM₁_graham h00_1 h0 j
      rw [this] at hj; cases hj
    have hmono1 := grahamMatrix_top_row_monotone_of_corners3 hn hM₁_graham h00_1 htr1
    let k₀ := row0ZeroCount M₁
    have hk₀_pos : 0 < k₀ := Finset.card_pos.mpr
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h00_1⟩⟩
    have hk₀_lt : k₀ < 2 * n := by
      have hsub : (Finset.univ.filter fun j : Fin (2 * n) ↦ M₁ 0 j = 0) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun h ↦ by
          have := (Finset.ext_iff.mp h ⟨2 * n - 1, by omega⟩).mpr (Finset.mem_univ _)
          rw [Finset.mem_filter] at this; rw [this.2] at htr1; cases htr1
      have hlt := Finset.card_lt_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      exact hlt
    have hM₁_row0 : ∀ j : Fin (2 * n), M₁ 0 j = 0 ↔ (j : ℕ) < k₀ := by
      let S := Finset.univ.filter fun j : Fin (2 * n) ↦ M₁ 0 j = 0
      have hsub : S = Finset.univ.filter fun j : Fin (2 * n) ↦ (j : ℕ) < k₀ := by
        refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
        · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; by_contra hge
          have hsub_j : (Finset.univ.filter fun j' : Fin (2 * n) ↦ (j' : ℕ) ≤ (j : ℕ)) ⊆ S := by
            intro j' hj'; rw [Finset.mem_filter] at hj' ⊢; refine ⟨Finset.mem_univ _, ?_⟩
            by_contra h1; have h1' := (fin2_cases'' (M₁ 0 j')).resolve_left h1
            have := hmono1 j' j hj'.2 h1'; rw [(Finset.mem_filter.mp hj).2] at this; cases this
          have hcard := Finset.card_le_card hsub_j
          have hcard_le : #(Finset.univ.filter fun j' : Fin (2 * n) ↦ (j' : ℕ) ≤ (j : ℕ)) =
              (j : ℕ) + 1 := by
            refine (Finset.card_bij (fun (x : Fin (2 * n)) _ ↦ (x : ℕ))
              (fun x hx ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega))
              (fun _ _ _ _ heq ↦ Fin.ext heq)
              fun x hx ↦
                ⟨(⟨x, by rw [Finset.mem_range] at hx; have := j.isLt; omega⟩ : Fin (2 * n)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [Finset.mem_range] at hx; dsimp; omega⟩,
                rfl⟩).trans (Finset.card_range ((j : ℕ) + 1))
          rw [hcard_le] at hcard; change (j : ℕ) + 1 ≤ k₀ at hcard; omega
        · have hcard_lt : #(Finset.univ.filter fun j : Fin (2 * n) ↦ (j : ℕ) < k₀) = k₀ := by
            refine (Finset.card_bij (fun (x : Fin (2 * n)) _ ↦ (x : ℕ))
              (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
              (fun _ _ _ _ heq ↦ Fin.ext heq)
              fun x hx ↦ ⟨(⟨x, by rw [Finset.mem_range] at hx; omega⟩ : Fin (2 * n)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩).trans
              (Finset.card_range k₀)
          rw [hcard_lt]; exact le_rfl
      intro j; have := Finset.ext_iff.mp hsub j
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using this
    obtain ⟨σ₂, hσ₂, hM₂_graham, k, hk_pos, hk_le, hM₂_row0⟩ :
        ∃ σ₂ ∈ ({RelIso.refl _, rectFlipVIso 3 (2 * n)} :
            Set (rectGridGraph 3 (2 * n) ≃g rectGridGraph 3 (2 * n))),
          let M₂ := actMatrixIso σ₂ M₁
          IsGrahamMatrix M₂ ∧ ∃ k : ℕ, 0 < k ∧ k ≤ n ∧
          ∀ j : Fin (2 * n), M₂ 0 j = 0 ↔ (j : ℕ) < k := by
      by_cases hkn : k₀ ≤ n
      · exact ⟨RelIso.refl _, Set.mem_insert _ _, by simpa using hM₁_graham,
          k₀, hk₀_pos, hkn, by simpa using hM₁_row0⟩
      · refine ⟨rectFlipVIso 3 (2 * n), by simp, hM₁_graham.actMatrixIso _,
          2 * n - k₀, by omega, by omega, fun j ↦ ?_⟩
        simp only [actMatrixIso_apply, rectFlipVIso_symm_apply]
        change M₁ 2 j = 0 ↔ (j : ℕ) < 2 * n - k₀
        have hcs := hM₁_graham.1 2 j
        rw [show (2 : Fin 3).rev = 0 from rfl] at hcs
        have h1 : M₁ 2 j = 0 ↔ M₁ 0 j.rev = 1 := by
          rcases fin2_cases'' (M₁ 2 j) with ha | ha <;>
            rcases fin2_cases'' (M₁ 0 j.rev) with hb | hb <;>
            rw [ha] at hcs ⊢ <;> rw [hb] at hcs ⊢ <;> revert hcs <;> decide
        have h01 : M₁ 0 j.rev = 1 ↔ M₁ 0 j.rev ≠ 0 := by
          rcases fin2_cases'' (M₁ 0 j.rev) with ha | ha <;> rw [ha] <;> decide
        have hr : M₁ 0 j.rev = 0 ↔ (j.rev : ℕ) < k₀ := hM₁_row0 j.rev
        simp only [h1, h01, ne_eq, hr, Fin.val_rev]; have := j.isLt; omega
    set M₂ := actMatrixIso σ₂ M₁
    have hM₂_row2 : ∀ j : Fin (2 * n), M₂ 2 j = 0 ↔ (j : ℕ) < 2 * n - k := fun j ↦ by
      have hcs := hM₂_graham.1 2 j
      rw [show (2 : Fin 3).rev = 0 from rfl] at hcs
      have h1 : M₂ 2 j = 0 ↔ M₂ 0 j.rev = 1 := by
        rcases fin2_cases'' (M₂ 2 j) with ha | ha <;>
          rcases fin2_cases'' (M₂ 0 j.rev) with hb | hb <;>
          rw [ha] at hcs ⊢ <;> rw [hb] at hcs ⊢ <;> revert hcs <;> decide
      have h01 : M₂ 0 j.rev = 1 ↔ M₂ 0 j.rev ≠ 0 := by
        rcases fin2_cases'' (M₂ 0 j.rev) with ha | ha <;> rw [ha] <;> decide
      have hr : M₂ 0 j.rev = 0 ↔ (j.rev : ℕ) < k := hM₂_row0 j.rev
      simp only [h1, h01, ne_eq, hr, Fin.val_rev]; have := j.isLt; omega
    have hk_lt_2n : k < 2 * n := by omega
    have hM₂_top_k : M₂ 0 ⟨k, hk_lt_2n⟩ = 1 := by
      by_contra hne
      have h0 := (fin2_cases'' (M₂ 0 ⟨k, hk_lt_2n⟩)).resolve_right hne
      have := (hM₂_row0 ⟨k, hk_lt_2n⟩).mp h0; dsimp at this; omega
    have hmid_prop : ∀ j₁ : ℕ, (hj₁ : j₁ ≤ k) → ∀ j : ℕ, (hj_lt : j < j₁) →
        M₂ 1 ⟨j, by omega⟩ = 1 → M₂ 1 ⟨j₁, by omega⟩ = 1 := by
      intro j₁ hj₁ j hj_lt hj1
      by_contra hj₁_0
      have hj₁_zero : M₂ 1 ⟨j₁, by omega⟩ = 0 :=
        (fin2_cases'' (M₂ 1 ⟨j₁, by omega⟩)).resolve_right hj₁_0
      let side : Fin 3 × Fin (2 * n) → Bool := fun u ↦ decide (u.1 = 1 ∧ (u.2 : ℕ) < j₁)
      have heq := const_of_connected_no_cross_3 hM₂_graham.2.2 side
        (fun x hx y hy hadj ↦ by
          by_contra hne
          suffices hfalse : ∀ a b : Fin 3 × Fin (2 * n), a ∈ oneCells M₂ → b ∈ oneCells M₂ →
              (rectGridGraph 3 (2 * n)).Adj a b → side a = true → side b = false → False by
            cases hxa : side x <;> cases hya : side y
            · simp [hxa, hya] at hne
            · exact hfalse y x hy hx hadj.symm hya hxa
            · exact hfalse x y hx hy hadj hxa hya
            · simp [hxa, hya] at hne
          intro a b _ hb hadj' hsa hsb
          simp only [side, decide_eq_true_eq, decide_eq_false_iff_not] at hsa hsb
          rcases hsa with ⟨ha1, ha2⟩
          rw [mem_oneCells] at hb
          rw [rectGridGraph_adj_iff] at hadj'
          rcases hadj' with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
          · have hb1 : b.1 = 1 := hrow.symm.trans ha1
            have hbj : (b.2 : ℕ) = j₁ := by
              have : ¬ (b.2 : ℕ) < j₁ := fun hlt ↦ hsb ⟨hb1, hlt⟩
              omega
            have hb_eq : b = (1, ⟨j₁, by omega⟩) := Prod.ext hb1 (Fin.ext hbj)
            rw [hb_eq, hj₁_zero] at hb; cases hb
          · have hbj : (b.2 : ℕ) < k := by rw [← hcol]; have := b.2.isLt; omega
            rcases fin3_cases b.1 with hb0 | hb1 | hb2
            · have h0 := (hM₂_row0 b.2).mpr hbj
              have hb_eq : b = (0, b.2) := Prod.ext hb0 rfl
              rw [hb_eq, h0] at hb; cases hb
            · exact hsb ⟨hb1, by rw [← hcol]; exact ha2⟩
            · have h2 := (hM₂_row2 b.2).mpr (by have := b.2.isLt; omega)
              have hb_eq : b = (2, b.2) := Prod.ext hb2 rfl
              rw [hb_eq, h2] at hb; cases hb)
        ((mem_oneCells (u := (1, ⟨j, by omega⟩))).mpr hj1)
        ((mem_oneCells (u := (0, ⟨k, hk_lt_2n⟩))).mpr hM₂_top_k)
      simp only [side, decide_eq_true (⟨rfl, hj_lt⟩ : (1 : Fin 3) = 1 ∧ j < j₁),
        decide_eq_false (fun h ↦ by cases h.1 : ¬ ((0 : Fin 3) = 1 ∧ k < j₁))] at heq
      cases heq
    have hM₂_10 : M₂ 1 ⟨0, by omega⟩ = 0 := by
      by_contra hne
      have h10_1 := (fin2_cases'' (M₂ 1 ⟨0, by omega⟩)).resolve_left hne
      have hmid_all1 : ∀ j : ℕ, (hj : j ≤ k) → M₂ 1 ⟨j, by omega⟩ = 1 := fun j hj ↦ by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact h10_1
        · exact hmid_prop j hj 0 hpos h10_1
      let side : Fin 3 × Fin (2 * n) → Bool := fun u ↦ decide (u.1 = 0 ∧ (u.2 : ℕ) < k)
      have heq := const_of_connected_no_cross_3 hM₂_graham.2.1 side
        (fun x hx y hy hadj ↦ by
          by_contra hne'
          suffices hfalse : ∀ a b : Fin 3 × Fin (2 * n), a ∈ zeroCells M₂ → b ∈ zeroCells M₂ →
              (rectGridGraph 3 (2 * n)).Adj a b → side a = true → side b = false → False by
            cases hxa : side x <;> cases hya : side y
            · simp [hxa, hya] at hne'
            · exact hfalse y x hy hx hadj.symm hya hxa
            · exact hfalse x y hx hy hadj hxa hya
            · simp [hxa, hya] at hne'
          intro a b _ hb hadj' hsa hsb
          simp only [side, decide_eq_true_eq, decide_eq_false_iff_not] at hsa hsb
          rcases hsa with ⟨ha0, ha2⟩
          rw [mem_zeroCells] at hb
          rw [rectGridGraph_adj_iff] at hadj'
          rcases hadj' with ⟨hrow, hcol⟩ | ⟨hcol, hrow⟩
          · have hb0 : b.1 = 0 := hrow.symm.trans ha0
            have hbk : (b.2 : ℕ) = k := by
              have : ¬ (b.2 : ℕ) < k := fun hlt ↦ hsb ⟨hb0, hlt⟩
              omega
            have hb_eq : b = (0, ⟨k, by omega⟩) := Prod.ext hb0 (Fin.ext hbk)
            rw [hb_eq, hM₂_top_k] at hb; cases hb
          · have hbj : (b.2 : ℕ) < k := by rw [← hcol]; exact ha2
            have ha0_val : (a.1 : ℕ) = 0 := congrArg Fin.val ha0
            have hb1 : b.1 = 1 := Fin.ext (by omega)
            have h1 := hmid_all1 (b.2 : ℕ) (by omega)
            have hb_eq : b = (1, b.2) := Prod.ext hb1 rfl
            rw [hb_eq, h1] at hb; cases hb)
        ((mem_zeroCells (u := (0, ⟨0, by omega⟩))).mpr
          ((hM₂_row0 ⟨0, by omega⟩).mpr (by change 0 < k; exact hk_pos)))
        ((mem_zeroCells (u := (2, ⟨0, by omega⟩))).mpr
          ((hM₂_row2 ⟨0, by omega⟩).mpr (by change 0 < 2 * n - k; omega)))
      simp only [side, decide_eq_true (⟨rfl, hk_pos⟩ : (0 : Fin 3) = 0 ∧ 0 < k),
        decide_eq_false (fun h ↦ by cases h.1 : ¬ ((2 : Fin 3) = 0 ∧ 0 < k))] at heq
      cases heq
    have hM₂_canon_build : ∃ c : DelahayeCanon n, M₂ = canonMatrix c := by
      rcases Nat.eq_or_lt_of_le hk_le with hkn_eq | hkn
      · subst k
        have hmid0 : ∀ j : ℕ, (hj : j < n) → M₂ 1 ⟨j, by omega⟩ = 0 := fun j hj ↦ by
          by_contra hne
          have h1 := (fin2_cases'' (M₂ 1 ⟨j, by omega⟩)).resolve_left hne
          have hn1 : M₂ 1 ⟨n, by omega⟩ = 1 := hmid_prop n le_rfl j hj h1
          have hn0 : M₂ 1 ⟨n - 1, by omega⟩ = 1 := by
            rcases Nat.eq_or_lt_of_le (Nat.le_pred_of_lt hj) with heq | hlt
            · convert h1 using 2; exact Fin.ext heq.symm
            · exact hmid_prop (n - 1) (by omega) j hlt h1
          have hcs := hM₂_graham.1 1 ⟨n, by omega⟩
          have hrevn : (⟨n, by omega⟩ : Fin (2 * n)).rev = ⟨n - 1, by omega⟩ := by
            ext; simp; omega
          rw [show (1 : Fin 3).rev = 1 from rfl, hrevn, hn0, hn1] at hcs
          cases hcs
        refine ⟨.typeIIFull, canonMatrix_eq_of_left_eq .typeIIFull hM₂_graham.1 fun i j hjn ↦ ?_⟩
        rcases fin3_cases i with rfl | rfl | rfl
        · rw [(hM₂_row0 j).mpr hjn]; rfl
        · rw [hmid0 (j : ℕ) hjn]; rfl
        · rw [(hM₂_row2 j).mpr (by omega)]; rfl
      · have hk_lt_n : k < n := hkn
        let kFin : Fin n := ⟨k, hk_lt_n⟩
        by_cases hex : ∃ a : Fin k, M₂ 1 ⟨(a : ℕ), by have := a.isLt; omega⟩ = 1
        · let S := Finset.univ.filter fun a : Fin k ↦ M₂ 1 ⟨(a : ℕ), by have := a.isLt; omega⟩ = 1
          have hSne : S.Nonempty := by
            obtain ⟨a, ha2⟩ := hex
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩⟩
          let aMin := S.min' hSne
          have haMin_mem := Finset.min'_mem S hSne
          have ha_lt_k : (aMin : ℕ) < k := aMin.isLt
          have ha_1 : M₂ 1 ⟨(aMin : ℕ), by omega⟩ = 1 := (Finset.mem_filter.mp haMin_mem).2
          have ha_pos : 0 < (aMin : ℕ) := by
            by_contra h0
            have h0' : (aMin : ℕ) = 0 := by omega
            have hval : M₂ 1 ⟨0, by omega⟩ = 1 := by
              convert ha_1 using 2; exact Fin.ext h0'.symm
            rw [hM₂_10] at hval; cases hval
          have ha_below : ∀ j : ℕ, (hj : j < (aMin : ℕ)) → M₂ 1 ⟨j, by omega⟩ = 0 := fun j hj ↦ by
            by_contra hne
            have h1 := (fin2_cases'' (M₂ 1 ⟨j, by omega⟩)).resolve_left hne
            have hmem : (⟨j, by omega⟩ : Fin k) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            have hle := Finset.min'_le S ⟨j, by omega⟩ hmem
            have : (aMin : ℕ) ≤ j := hle
            omega
          have ha_above : ∀ j : ℕ, (aMin : ℕ) ≤ j → (hj2 : j ≤ k) → M₂ 1 ⟨j, by omega⟩ = 1 :=
            fun j hj1 hj2 ↦ by
              rcases Nat.eq_or_lt_of_le hj1 with heq | hlt
              · convert ha_1 using 2; exact Fin.ext heq.symm
              · exact hmid_prop j hj2 (aMin : ℕ) hlt ha_1
          let tail : Fin (n - k - 1) → Fin 2 := fun t ↦
            M₂ 1 ⟨k + 1 + (t : ℕ), by have := t.isLt; omega⟩
          let aFin : Fin (kFin : ℕ) := ⟨(aMin : ℕ), ha_lt_k⟩
          refine ⟨.typeIISpawn kFin aFin ha_pos tail,
            canonMatrix_eq_of_left_eq (.typeIISpawn kFin aFin ha_pos tail) hM₂_graham.1
              fun i j hj ↦ ?_⟩
          rcases fin3_cases i with rfl | rfl | rfl
          · simp only [canonHalf, Fin.val_zero]
            split_ifs with hjk
            · exact (hM₂_row0 j).mpr hjk
            · exact (fin2_cases'' (M₂ 0 j)).resolve_left fun h0 ↦ hjk ((hM₂_row0 j).mp h0)
          · simp only [canonHalf, Fin.val_one]
            split_ifs with hja hjk
            · exact ha_below (j : ℕ) hja
            · exact ha_above (j : ℕ) (by dsimp [aFin] at hja; omega) hjk
            · dsimp only [tail, kFin]; congr 2
              exact Fin.ext (by dsimp [kFin] at hjk ⊢; omega)
          · simp only [canonHalf, Fin.val_two]; exact (hM₂_row2 j).mpr (by omega)
        · push Not at hex
          have hmid0 : ∀ j : ℕ, (hj : j < k) → M₂ 1 ⟨j, by omega⟩ = 0 := fun j hj ↦
            (fin2_cases'' (M₂ 1 ⟨j, by omega⟩)).resolve_right (hex ⟨j, hj⟩)
          let tail : Fin (n - k) → Fin 2 := fun t ↦
            M₂ 1 ⟨k + (t : ℕ), by have := t.isLt; omega⟩
          refine ⟨.typeIIZero kFin hk_pos tail,
            canonMatrix_eq_of_left_eq (.typeIIZero kFin hk_pos tail) hM₂_graham.1
              fun i j hj ↦ ?_⟩
          rcases fin3_cases i with rfl | rfl | rfl
          · simp only [canonHalf, Fin.val_zero]
            split_ifs with hjk
            · exact (hM₂_row0 j).mpr hjk
            · exact (fin2_cases'' (M₂ 0 j)).resolve_left fun h0 ↦ hjk ((hM₂_row0 j).mp h0)
          · simp only [canonHalf, Fin.val_one]
            split_ifs with hjk
            · exact hmid0 (j : ℕ) hjk
            · dsimp only [tail, kFin]; congr 2
              exact Fin.ext (by dsimp [kFin] at hjk ⊢; omega)
          · simp only [canonHalf, Fin.val_two]; exact (hM₂_row2 j).mpr (by omega)
    obtain ⟨c, hc⟩ := hM₂_canon_build
    refine ⟨c, ?_⟩
    change Graham3RectSymEquiv M ⟨canonMatrix c, _⟩
    refine ⟨σ₂, ?_, b₁, ?_⟩
    · rcases hσ₂ with rfl | rfl <;> simp
    · change canonMatrix c =
        if b₁ = true then complementMatrix (actMatrixIso σ₂ M.1) else actMatrixIso σ₂ M.1
      rw [← hc]
      change actMatrixIso σ₂ (if b₁ then complementMatrix M.1 else M.1) = _
      cases b₁ <;> simp

/-- For every $n \ge 1$, the number of $3 \times 2n$ Graham cuts modulo rectangle symmetries is
$2^{n + 1} - n - 1$. -/
theorem graham3RectSymCutCount_eq {n : ℕ} (hn : 0 < n) :
    graham3RectSymCutCount n = 2 ^ (n + 1) - n - 1 := by
  rw [graham3RectSymCutCount_def, ← card_delahayeCanon hn, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun c : DelahayeCanon n ↦ Quotient.mk (graham3RectSymSetoid n)
      ⟨canonMatrix c, mem_grahamMatrices.mpr (isGrahamMatrix_canonMatrix hn c)⟩)
    ⟨fun c₁ c₂ h ↦ canonMatrix_injective hn (canonMatrix_orbit_eq hn c₁ c₂ (Quotient.exact h)),
     fun q ↦ by
       obtain ⟨M, rfl⟩ := Quotient.exists_rep q
       obtain ⟨c, hc⟩ := exists_graham3RectSym_canonMatrix hn M
       exact ⟨c, (Quotient.sound hc).symm⟩⟩)).symm

/-- **Delahaye's $3 \times 2n$ Formula** (`decoupage.tex`, lines 75–81): for every $n \ge 1$, the
number of connected congruent cuts of a $3 \times 2n$ grid modulo rectangle dihedral symmetries is
$2^{n + 1} - n - 1$. -/
theorem rectSymCongruentCutCount_three_even {n : ℕ} (hn : 0 < n) :
    rectSymCongruentCutCount 3 (2 * n) = 2 ^ (n + 1) - n - 1 := by
  rw [rectSymCongruentCutCount_three_even_eq_graham3RectSymCutCount, graham3RectSymCutCount_eq hn]

/-- **Delahaye's $3 \times 2n$ Formula (Full Grid Automorphisms)**: for every $n \ge 1$, the number
of connected congruent cuts of a $3 \times 2n$ grid modulo the full graph automorphism group of
`Combinatorics.Grid.rectGridGraph` $3$ $(2n)$ is $2^{n + 1} - n - 1$. -/
theorem gridAutCongruentCutCount_three_even {n : ℕ} (hn : 0 < n) :
    gridAutCongruentCutCount 3 (2 * n) = 2 ^ (n + 1) - n - 1 := by
  rw [gridAutCongruentCutCount_three_eq_rectSymCongruentCutCount,
    rectSymCongruentCutCount_three_even hn]

/-- At $n = 0$, the $3 \times 0$ grid is empty and admits $0$ congruent connected cuts modulo
rectangle dihedral symmetries, whereas Delahaye's expression $2^{n+1} - n - 1$ evaluates to $1$
(`decoupage.tex`, lines 75–81), showing that the positivity hypothesis `0 < n` is necessary. -/
theorem rectSymCongruentCutCount_three_zero_ne :
    rectSymCongruentCutCount 3 (2 * 0) = 0 ∧
      rectSymCongruentCutCount 3 (2 * 0) ≠ 2 ^ (0 + 1) - 0 - 1 := by
  have hempty : IsEmpty (congruentGridCuts 3 0) := ⟨fun P ↦ by
    have hcard : #(congruentGridCuts 3 0) = 0 :=
      (congruentCutCount_def 3 0).symm.trans (congruentCutCount_zero_right 3)
    rw [Finset.card_eq_zero] at hcard; exact (Finset.eq_empty_iff_forall_notMem.mp hcard P.1) P.2⟩
  have hqempty : IsEmpty (Quotient (rectSymSetoid 3 0)) :=
    ⟨fun q ↦ Quotient.inductionOn q hempty.false⟩
  have hzero : rectSymCongruentCutCount 3 (2 * 0) = 0 := by
    simp [rectSymCongruentCutCount_def]
  exact ⟨hzero, by rw [hzero]; decide⟩

/-- At $n = 0$, `gridAutCongruentCutCount 3 (2 * 0) = 0`, whereas $2^{0+1} - 0 - 1 = 1$. -/
theorem gridAutCongruentCutCount_three_zero_ne :
    gridAutCongruentCutCount 3 (2 * 0) = 0 ∧
      gridAutCongruentCutCount 3 (2 * 0) ≠ 2 ^ (0 + 1) - 0 - 1 := by
  rw [gridAutCongruentCutCount_three_eq_rectSymCongruentCutCount]
  exact rectSymCongruentCutCount_three_zero_ne

/-- At $3 \times 6$ ($n = 3$), there are exactly $12$ symmetry classes of connected congruent grid
cuts (`rectSymCongruentCutCount 3 6 = 12`). -/
theorem rectSymCongruentCutCount_three_six : rectSymCongruentCutCount 3 6 = 12 := by
  simpa using rectSymCongruentCutCount_three_even (n := 3) (by decide)

end DelahayeThreeByTwoN

end Papers.arxiv_2510_16153
