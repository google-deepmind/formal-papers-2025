module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19923.TwoDimDecidability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Disproofs and Non-Vacuity Witnesses (`arXiv:2502.19923v3`)

Standard-Lean-axiom counterexamples refuting the literal exclusive-or ("Exactly one of the two
statements holds") claims in `Lemma \ref{2d-comp-soon}` (`2d-case.tex:71-81`) and
`Lemma \ref{2d-comp-soon-min}` (`2d-case.tex:266-276`).

In both lemmas, starting from a vector incomparable with `0`, a two-dimensional substochastic
product family trajectory can reach a strictly positive vector in step 1 and remain strictly
positive forever: hence BOTH `(∀ n, F^[n] ε ≠ 0)` and `VecComparable 0 (F^[2] ε)` hold
simultaneously, refuting `Xor` (`2d-case.tex:76`, `2d-case.tex:271`). Replacing "Exactly one of
the two statements holds" (`Xor`) with the inclusive disjunction (`∨`) repairs both lemmas and
suffices for all downstream decidability proofs (`TwoDimDichotomy.lean`, `TwoDimDecidability.lean`).

## Main declarations

- `Papers.arxiv_2502_19923.famXorErratum`,
  `Papers.arxiv_2502_19923.epsXorErratumRat`: explicit $2 \times 2$ substochastic product
  family and incomparable initial vector `(-1/2, 3/4)` (`VecIncomparable 0 ε`).
- `Papers.arxiv_2502_19923.famXorErratum_nonvacuity`: non-vacuity witness showing
  `famXorErratum` and `epsXorErratumRat` satisfy every standing assumption of
  `Lemma \ref{2d-comp-soon}` and `Lemma \ref{2d-comp-soon-min}` with non-zero substochastic rows
  and `ε ⋈ 0`.
- `Papers.arxiv_2502_19923.not_xor_2d_comp_soon_max`,
  `Papers.arxiv_2502_19923.not_forall_xor_2d_comp_soon_max`,
  `Papers.arxiv_2502_19923.not_xor_2d_comp_soon_min`,
  `Papers.arxiv_2502_19923.not_forall_xor_2d_comp_soon_min`: standard-Lean-axiom disproofs of
  the literal `Xor` formulations of `Lemma \ref{2d-comp-soon}` and `Lemma \ref{2d-comp-soon-min}`.
- `Papers.arxiv_2502_19923.mdpXorErratum`,
  `Papers.arxiv_2502_19923.mdpXorErratum_hasNoEndComponents`,
  `Papers.arxiv_2502_19923.sXorErratumRat`,
  `Papers.arxiv_2502_19923.not_xor_mdpXorErratum_max`,
  `Papers.arxiv_2502_19923.not_xor_mdpXorErratum_min`: realization of the same `Xor`
  counterexample on a concrete 2D no-end-component MDP inside the tight-action neighborhood
  $U_\delta(\mu\Phi)$ from an initial state incomparable with $\mu\Phi$.

## Source correspondence

Corresponds to `2d-case.tex`:
- `2d-case.tex:71-81` (`Lemma \ref{2d-comp-soon}`): `not_xor_2d_comp_soon_max`,
  `not_forall_xor_2d_comp_soon_max`, `not_xor_mdpXorErratum_max`.
- `2d-case.tex:266-276` (`Lemma \ref{2d-comp-soon-min}`): `not_xor_2d_comp_soon_min`,
  `not_forall_xor_2d_comp_soon_min`, `not_xor_mdpXorErratum_min`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of the `Xor` erratum and its
inclusive-disjunction repair in `TwoDimDichotomy.lean`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2502_19923

/-! ### Counterexample on `ProductFamily2` (`\ref{2d-comp-soon}` & `\ref{2d-comp-soon-min}`) -/

/-- Two-dimensional substochastic product family with a single matrix `![![1/3, 1/3], ![1/4, 1/4]]`,
witnessing the `Xor` erratum in `Lemma \ref{2d-comp-soon}` and `Lemma \ref{2d-comp-soon-min}`. -/
def famXorErratum : ProductFamily2 where
  rows1 := {(1 / 3, 1 / 3)}
  rows2 := {(1 / 4, 1 / 4)}
  rows1_nonempty := Finset.singleton_nonempty _
  rows2_nonempty := Finset.singleton_nonempty _
  rows1_substoch r hr := by
    rw [Finset.mem_singleton.mp hr]
    rw [isSubstochasticRow2_iff]
    norm_num
  rows2_substoch r hr := by
    rw [Finset.mem_singleton.mp hr]
    rw [isSubstochasticRow2_iff]
    norm_num

/-- Initial incomparable vector `ε = (-1/2, 3/4)` (`ε ⋈ 0`). -/
def epsXorErratumRat : Fin 2 → ℚ :=
  ![-1 / 2, 3 / 4]

/-- `epsXorErratumRat` is incomparable with `0`. -/
theorem epsXorErratum_incomparable_zero :
    VecIncomparable (0 : Fin 2 → ℝ) (toRealVec epsXorErratumRat) := by
  rw [vecIncomparable_iff, vecComparable_iff]
  rintro (hle | hge)
  · have h0 := hle 0
    simp only [Pi.zero_apply, toRealVec_apply, epsXorErratumRat, Matrix.cons_val_zero] at h0
    norm_num at h0
  · have h1 := hge 1
    simp only [Pi.zero_apply, toRealVec_apply, epsXorErratumRat, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    norm_num at h1

/-- Non-vacuity witness showing `famXorErratum` and `epsXorErratumRat` satisfy every standing
hypothesis non-degenerately (non-zero substochastic rows and `ε ⋈ 0`). -/
theorem famXorErratum_nonvacuity :
    ((1 / 3, 1 / 3) ∈ famXorErratum.rows1 ∧ ((1 / 3, 1 / 3) : RowVec2) ≠ (0, 0)) ∧
    ((1 / 4, 1 / 4) ∈ famXorErratum.rows2 ∧ ((1 / 4, 1 / 4) : RowVec2) ≠ (0, 0)) ∧
    VecIncomparable (0 : Fin 2 → ℝ) (toRealVec epsXorErratumRat) := by
  refine ⟨⟨Finset.mem_singleton_self _, fun h ↦ ?_⟩,
    ⟨Finset.mem_singleton_self _, fun h ↦ ?_⟩,
    epsXorErratum_incomparable_zero⟩
  · have := congrArg Prod.fst h
    norm_num at this
  · have := congrArg Prod.fst h
    norm_num at this

private lemma pfrMax2_famXorErratum_apply (v : Fin 2 → ℝ) :
    pfrMax2 famXorErratum v =
      ![(1 / 3 : ℝ) * v 0 + (1 / 3 : ℝ) * v 1,
        (1 / 4 : ℝ) * v 0 + (1 / 4 : ℝ) * v 1] := by
  ext i
  fin_cases i
  · simp [pfrMax2_apply_zero, famXorErratum, evalRow2_apply]
  · simp [pfrMax2_apply_one, famXorErratum, evalRow2_apply]

private lemma pfrMin2_famXorErratum_apply (v : Fin 2 → ℝ) :
    pfrMin2 famXorErratum v =
      ![(1 / 3 : ℝ) * v 0 + (1 / 3 : ℝ) * v 1,
        (1 / 4 : ℝ) * v 0 + (1 / 4 : ℝ) * v 1] := by
  ext i
  fin_cases i
  · simp [pfrMin2_apply_zero, famXorErratum, evalRow2_apply]
  · simp [pfrMin2_apply_one, famXorErratum, evalRow2_apply]

private lemma pfrMax2_famXorErratum_pos (k : ℕ) :
    0 < ((pfrMax2 famXorErratum)^[k + 1]) (toRealVec epsXorErratumRat) 0 ∧
      0 < ((pfrMax2 famXorErratum)^[k + 1]) (toRealVec epsXorErratumRat) 1 := by
  induction k with
  | zero =>
    rw [Function.iterate_one, pfrMax2_famXorErratum_apply]
    refine ⟨?_, ?_⟩ <;> simp [toRealVec_apply, epsXorErratumRat] <;> norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', pfrMax2_famXorErratum_apply]
    refine ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> linarith [ih.1, ih.2]

private lemma pfrMin2_famXorErratum_pos (k : ℕ) :
    0 < ((pfrMin2 famXorErratum)^[k + 1]) (toRealVec epsXorErratumRat) 0 ∧
      0 < ((pfrMin2 famXorErratum)^[k + 1]) (toRealVec epsXorErratumRat) 1 := by
  induction k with
  | zero =>
    rw [Function.iterate_one, pfrMin2_famXorErratum_apply]
    refine ⟨?_, ?_⟩ <;> simp [toRealVec_apply, epsXorErratumRat] <;> norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', pfrMin2_famXorErratum_apply]
    refine ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> linarith [ih.1, ih.2]

/-- Both branches of `Lemma \ref{2d-comp-soon}` hold simultaneously for `famXorErratum` at
`epsXorErratumRat`. -/
theorem famXorErratum_never_zero_and_comparable2_max :
    (∀ n : ℕ, ((pfrMax2 famXorErratum)^[n]) (toRealVec epsXorErratumRat) ≠ 0) ∧
      VecComparable (0 : Fin 2 → ℝ)
        (((pfrMax2 famXorErratum)^[2]) (toRealVec epsXorErratumRat)) := by
  refine ⟨fun n h ↦ ?_, ?_⟩
  · cases n with
    | zero =>
      have h0 := congrFun h 0
      simp [toRealVec_apply, epsXorErratumRat] at h0
    | succ k =>
      have h0 := congrFun h 0
      simp only [Pi.zero_apply] at h0
      exact (ne_of_gt (pfrMax2_famXorErratum_pos k).1) h0
  · rw [vecComparable_iff]
    left
    intro i
    fin_cases i
    · exact le_of_lt (pfrMax2_famXorErratum_pos 1).1
    · exact le_of_lt (pfrMax2_famXorErratum_pos 1).2

/-- Both branches of `Lemma \ref{2d-comp-soon-min}` hold simultaneously for `famXorErratum` at
`epsXorErratumRat`. -/
theorem famXorErratum_never_zero_and_comparable2_min :
    (∀ n : ℕ, ((pfrMin2 famXorErratum)^[n]) (toRealVec epsXorErratumRat) ≠ 0) ∧
      VecComparable (0 : Fin 2 → ℝ)
        (((pfrMin2 famXorErratum)^[2]) (toRealVec epsXorErratumRat)) := by
  refine ⟨fun n h ↦ ?_, ?_⟩
  · cases n with
    | zero =>
      have h0 := congrFun h 0
      simp [toRealVec_apply, epsXorErratumRat] at h0
    | succ k =>
      have h0 := congrFun h 0
      simp only [Pi.zero_apply] at h0
      exact (ne_of_gt (pfrMin2_famXorErratum_pos k).1) h0
  · rw [vecComparable_iff]
    left
    intro i
    fin_cases i
    · exact le_of_lt (pfrMin2_famXorErratum_pos 1).1
    · exact le_of_lt (pfrMin2_famXorErratum_pos 1).2

/-- Standard-Lean-axiom disproof of the literal `Xor` claim in `Lemma \ref{2d-comp-soon}`
(`2d-case.tex:76`) at `(famXorErratum, toRealVec epsXorErratumRat)`. -/
theorem not_xor_2d_comp_soon_max :
    ¬ Xor (∀ n : ℕ, ((pfrMax2 famXorErratum)^[n]) (toRealVec epsXorErratumRat) ≠ 0)
        (VecComparable (0 : Fin 2 → ℝ)
          (((pfrMax2 famXorErratum)^[2]) (toRealVec epsXorErratumRat))) := by
  have ⟨hnever, hcomp⟩ := famXorErratum_never_zero_and_comparable2_max
  rintro (⟨_, hnot⟩ | ⟨_, hnot⟩)
  · exact hnot hcomp
  · exact hnot hnever

/-- Standard-Lean-axiom disproof of the universally quantified `Xor` statement of
`Lemma \ref{2d-comp-soon}` (`2d-case.tex:71-81`). -/
theorem not_forall_xor_2d_comp_soon_max :
    ¬ ∀ (F : ProductFamily2) (ε : Fin 2 → ℝ),
        Xor (∀ n : ℕ, ((pfrMax2 F)^[n]) ε ≠ 0)
          (VecComparable (0 : Fin 2 → ℝ) (((pfrMax2 F)^[2]) ε)) :=
  fun h ↦ not_xor_2d_comp_soon_max (h famXorErratum (toRealVec epsXorErratumRat))

/-- Standard-Lean-axiom disproof of the literal `Xor` claim in `Lemma \ref{2d-comp-soon-min}`
(`2d-case.tex:271`) at `(famXorErratum, toRealVec epsXorErratumRat)`. -/
theorem not_xor_2d_comp_soon_min :
    ¬ Xor (∀ n : ℕ, ((pfrMin2 famXorErratum)^[n]) (toRealVec epsXorErratumRat) ≠ 0)
        (VecComparable (0 : Fin 2 → ℝ)
          (((pfrMin2 famXorErratum)^[2]) (toRealVec epsXorErratumRat))) := by
  have ⟨hnever, hcomp⟩ := famXorErratum_never_zero_and_comparable2_min
  rintro (⟨_, hnot⟩ | ⟨_, hnot⟩)
  · exact hnot hcomp
  · exact hnot hnever

/-- Standard-Lean-axiom disproof of the universally quantified `Xor` statement of
`Lemma \ref{2d-comp-soon-min}` (`2d-case.tex:266-276`). -/
theorem not_forall_xor_2d_comp_soon_min :
    ¬ ∀ (F : ProductFamily2) (ε : Fin 2 → ℝ),
        Xor (∀ n : ℕ, ((pfrMin2 F)^[n]) ε ≠ 0)
          (VecComparable (0 : Fin 2 → ℝ) (((pfrMin2 F)^[2]) ε)) :=
  fun h ↦ not_xor_2d_comp_soon_min (h famXorErratum (toRealVec epsXorErratumRat))

/-! ### Concrete 2D MDP Realization Inside `U_δ(μΦ)` -/

/-- Action types for the four-state 2D MDP `mdpXorErratum` (`0 = s₁`, `1 = s₂`, `2 = s_- = fail`,
`3 = t = target`), realizing `famXorErratum`. -/
@[expose] def mdpXorErratumAct : Fin 4 → Type
  | 0 => Unit
  | 1 => Unit
  | 2 => PEmpty
  | 3 => PEmpty

instance instFintypeMdpXorErratumAct : ∀ s : Fin 4, Fintype (mdpXorErratumAct s)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype PEmpty)
  | 3 => inferInstanceAs (Fintype PEmpty)

private def mdpXorErratumProb : ∀ s : Fin 4, mdpXorErratumAct s → Fin 4 → ℚ
  | 0, (), 0 => 1 / 3
  | 0, (), 1 => 1 / 3
  | 0, (), 2 => 1 / 6
  | 0, (), 3 => 1 / 6
  | 1, (), 0 => 1 / 4
  | 1, (), 1 => 1 / 4
  | 1, (), 2 => 1 / 4
  | 1, (), 3 => 1 / 4
  | 2, a, _ => PEmpty.elim a
  | 3, a, _ => PEmpty.elim a

/-- Concrete 2D no-end-component MDP with unique fixed point `(1/2, 1/2)` whose tight-action
product family is `famXorErratum`. -/
def mdpXorErratum : ReachMDP (Fin 4) mdpXorErratumAct where
  target := 3
  fail := 2
  target_ne_fail := by decide
  prob := mdpXorErratumProb
  prob_nonneg s a s' := by
    fin_cases s <;> cases a <;> fin_cases s' <;> dsimp only <;>
      simp only [mdpXorErratumProb] <;>
      norm_num
  prob_sum_one s a := by
    fin_cases s <;> cases a <;> dsimp only <;>
      simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, mdpXorErratumProb] <;>
      norm_num
  act_target_empty := inferInstanceAs (IsEmpty PEmpty)
  act_fail_empty := inferInstanceAs (IsEmpty PEmpty)
  act_nonempty s h3 h2 := by
    fin_cases s
    · exact inferInstanceAs (Nonempty Unit)
    · exact inferInstanceAs (Nonempty Unit)
    · exact absurd rfl h2
    · exact absurd rfl h3

private lemma mdpXorErratum_target : mdpXorErratum.target = 3 := rfl
private lemma mdpXorErratum_fail : mdpXorErratum.fail = 2 := rfl
private lemma mdpXorErratum_prob : mdpXorErratum.prob = mdpXorErratumProb := rfl

/-- Non-sink state `s₁` (`0`) of `mdpXorErratum`. -/
@[expose] def mdpXorErratum_s1 : mdpXorErratum.NonSink :=
  ⟨0, by decide, by decide⟩

/-- Non-sink state `s₂` (`1`) of `mdpXorErratum`. -/
@[expose] def mdpXorErratum_s2 : mdpXorErratum.NonSink :=
  ⟨1, by decide, by decide⟩

private def mdpXorErratum_s1_act : mdpXorErratumAct mdpXorErratum_s1.1 := Unit.unit
private def mdpXorErratum_s2_act : mdpXorErratumAct mdpXorErratum_s2.1 := Unit.unit

private lemma mdpXorErratum_s1_act_eq (a : mdpXorErratumAct mdpXorErratum_s1.1) :
    a = mdpXorErratum_s1_act := by
  dsimp only [mdpXorErratum_s1, mdpXorErratumAct] at a
  cases a
  rfl

private lemma mdpXorErratum_s2_act_eq (a : mdpXorErratumAct mdpXorErratum_s2.1) :
    a = mdpXorErratum_s2_act := by
  dsimp only [mdpXorErratum_s2, mdpXorErratumAct] at a
  cases a
  rfl

private lemma univ_mdpXorErratum_nonSink :
    (Finset.univ : Finset mdpXorErratum.NonSink) = {mdpXorErratum_s1, mdpXorErratum_s2} := by
  ext ⟨s, hs1, hs2⟩
  rw [mdpXorErratum_target] at hs1
  rw [mdpXorErratum_fail] at hs2
  fin_cases s <;>
    simp only [mdpXorErratum_s1, mdpXorErratum_s2, Finset.mem_univ, true_iff, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq] at hs1 hs2 ⊢ <;>
    first | exact absurd rfl hs1 | exact absurd rfl hs2 | decide

private lemma mdpXorErratum_nonSink_eq (s : mdpXorErratum.NonSink) :
    s = mdpXorErratum_s1 ∨ s = mdpXorErratum_s2 := by
  have hs : s ∈ ({mdpXorErratum_s1, mdpXorErratum_s2} : Finset mdpXorErratum.NonSink) := by
    rw [← univ_mdpXorErratum_nonSink]
    exact Finset.mem_univ s
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hs

/-- `mdpXorErratum` has no end components. -/
theorem mdpXorErratum_hasNoEndComponents : HasNoEndComponents mdpXorErratum := by
  rw [hasNoEndComponents_iff]
  intro S' Act' hec
  have hns_fn : ∀ {u}, u ∈ S' → u ≠ mdpXorErratum.target ∧ u ≠ mdpXorErratum.fail :=
    fun hu ↦ hec.subset_nonSink hu
  rw [isEndComponent_iff] at hec
  obtain ⟨_, ⟨s, hs, a, ha⟩, hclosed, _⟩ := hec
  have hns := hns_fn hs
  rw [mdpXorErratum_target, mdpXorErratum_fail] at hns
  have ht_mem : mdpXorErratum.target ∈ S' := by
    refine hclosed s hs a ha mdpXorErratum.target ?_
    rw [mdpXorErratum_target, mdpXorErratum_prob]
    fin_cases s
    · cases a; simp only [mdpXorErratumProb]; norm_num
    · cases a; simp only [mdpXorErratumProb]; norm_num
    · exact absurd rfl hns.2
    · exact absurd rfl hns.1
  exact (hns_fn ht_mem).1 rfl

private def mdpXorErratumIdx (s : mdpXorErratum.NonSink) : Fin 2 :=
  ⟨s.1.1, by
    have h3 : mdpXorErratum.target = 3 := rfl
    have h2 : mdpXorErratum.fail = 2 := rfl
    have := s.2.1
    have := s.2.2
    omega⟩

private lemma mdpXorErratumIdx_s1 : mdpXorErratumIdx mdpXorErratum_s1 = 0 := rfl
private lemma mdpXorErratumIdx_s2 : mdpXorErratumIdx mdpXorErratum_s2 = 1 := rfl

/-- Embed a 2-coordinate rational vector into `mdpXorErratum.NonSink → ℚ`. -/
def mdpXorErratumVecRat (v : Fin 2 → ℚ) (s : mdpXorErratum.NonSink) : ℚ :=
  v (mdpXorErratumIdx s)

private lemma mdpXorErratumVecRat_eq_of_eq {u v : Fin 2 → ℚ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    mdpXorErratumVecRat u = mdpXorErratumVecRat v := by
  ext s
  rcases mdpXorErratum_nonSink_eq s with rfl | rfl
  · convert h0 <;> rfl
  · convert h1 <;> rfl

private lemma actionValRat_mdpXorErratum_s1 (v : Fin 2 → ℚ)
    (a : mdpXorErratumAct mdpXorErratum_s1.1) :
    actionValRat mdpXorErratum mdpXorErratum_s1 a (mdpXorErratumVecRat v) =
      (1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 1 / 6 := by
  rw [mdpXorErratum_s1_act_eq a, actionValRat_def, univ_mdpXorErratum_nonSink,
    Finset.sum_pair (by decide : mdpXorErratum_s1 ≠ mdpXorErratum_s2), mdpXorErratum_prob]
  dsimp only [mdpXorErratum_s1, mdpXorErratum_s2, mdpXorErratum_s1_act, mdpXorErratumProb,
    mdpXorErratumVecRat, mdpXorErratumIdx]
  simp only [mdpXorErratum_target]
  norm_num

private lemma actionValRat_mdpXorErratum_s2 (v : Fin 2 → ℚ)
    (a : mdpXorErratumAct mdpXorErratum_s2.1) :
    actionValRat mdpXorErratum mdpXorErratum_s2 a (mdpXorErratumVecRat v) =
      (1 / 4 : ℚ) * v 0 + (1 / 4 : ℚ) * v 1 + 1 / 4 := by
  rw [mdpXorErratum_s2_act_eq a, actionValRat_def, univ_mdpXorErratum_nonSink,
    Finset.sum_pair (by decide : mdpXorErratum_s1 ≠ mdpXorErratum_s2), mdpXorErratum_prob]
  dsimp only [mdpXorErratum_s1, mdpXorErratum_s2, mdpXorErratum_s2_act, mdpXorErratumProb,
    mdpXorErratumVecRat, mdpXorErratumIdx]
  simp only [mdpXorErratum_target]
  norm_num

private lemma bellmanOpRat_mdpXorErratum_eval (kind : BellmanKind) (v : Fin 2 → ℚ) :
    bellmanOpRat mdpXorErratum kind (mdpXorErratumVecRat v) =
      mdpXorErratumVecRat
        ![(1 / 3 : ℚ) * v 0 + (1 / 3 : ℚ) * v 1 + 1 / 6,
          (1 / 4 : ℚ) * v 0 + (1 / 4 : ℚ) * v 1 + 1 / 4] := by
  ext s
  rcases mdpXorErratum_nonSink_eq s with rfl | rfl
  · cases kind
    · rw [bellmanOpRat_max]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
      · rw [actionValRat_mdpXorErratum_s1]
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s1]
      · refine le_trans ?_ (Finset.le_sup'
          (fun a ↦ actionValRat mdpXorErratum mdpXorErratum_s1 a (mdpXorErratumVecRat v))
          (Finset.mem_univ mdpXorErratum_s1_act))
        rw [actionValRat_mdpXorErratum_s1]
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s1]
    · rw [bellmanOpRat_min]
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_)
      · refine (Finset.inf'_le
          (fun a ↦ actionValRat mdpXorErratum mdpXorErratum_s1 a (mdpXorErratumVecRat v))
          (Finset.mem_univ mdpXorErratum_s1_act)).trans ?_
        rw [actionValRat_mdpXorErratum_s1]
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s1]
      · rw [actionValRat_mdpXorErratum_s1]
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s1]
  · cases kind
    · rw [bellmanOpRat_max]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
      · rw [actionValRat_mdpXorErratum_s2]
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s2]
      · refine le_trans ?_ (Finset.le_sup'
          (fun a ↦ actionValRat mdpXorErratum mdpXorErratum_s2 a (mdpXorErratumVecRat v))
          (Finset.mem_univ mdpXorErratum_s2_act))
        rw [actionValRat_mdpXorErratum_s2]
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s2]
    · rw [bellmanOpRat_min]
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_)
      · refine (Finset.inf'_le
          (fun a ↦ actionValRat mdpXorErratum mdpXorErratum_s2 a (mdpXorErratumVecRat v))
          (Finset.mem_univ mdpXorErratum_s2_act)).trans ?_
        rw [actionValRat_mdpXorErratum_s2]
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s2]
      · rw [actionValRat_mdpXorErratum_s2]
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s2]

/-- Unique fixed point of `mdpXorErratum` for either objective is `(1/2, 1/2)`. -/
theorem uniqueFixedPoint_mdpXorErratum (kind : BellmanKind) :
    uniqueFixedPoint mdpXorErratum kind =
      toRealVec (mdpXorErratumVecRat ![1 / 2, 1 / 2]) := by
  refine (eq_uniqueFixedPoint_of_bellmanOp_eq mdpXorErratum mdpXorErratum_hasNoEndComponents kind
    ?_).symm
  rw [bellmanOp_toRealVec, bellmanOpRat_mdpXorErratum_eval]
  congr 1
  refine mdpXorErratumVecRat_eq_of_eq ?_ ?_ <;> norm_num

/-- Computable unique fixed point of `mdpXorErratum` equals `(1/2, 1/2)`. -/
theorem computeUniqueFixedPoint_mdpXorErratum (kind : BellmanKind) :
    computeUniqueFixedPoint mdpXorErratum kind = mdpXorErratumVecRat ![1 / 2, 1 / 2] :=
  toRealVec_inj
    ((computeUniqueFixedPoint_spec mdpXorErratum mdpXorErratum_hasNoEndComponents kind).trans
      (uniqueFixedPoint_mdpXorErratum kind))

/-- Rational initial vector `(31/64, 67/128) = (1/2, 1/2) + (-1/64, 3/128)` inside
`[0, 1]^2 ∩ U_δ(μΦ)` and incomparable with `(1/2, 1/2)`. -/
def sXorErratumRat : mdpXorErratum.NonSink → ℚ :=
  mdpXorErratumVecRat ![31 / 64, 67 / 128]

/-- `sXorErratumRat` lies in `[0, 1]^{S_d}`. -/
theorem sXorErratumRat_mem_Icc (s : mdpXorErratum.NonSink) :
    sXorErratumRat s ∈ Set.Icc (0 : ℚ) 1 := by
  rcases mdpXorErratum_nonSink_eq s with rfl | rfl <;>
    simp only [sXorErratumRat, mdpXorErratumVecRat, mdpXorErratumIdx_s1, mdpXorErratumIdx_s2,
      Set.mem_Icc] <;>
    norm_num

/-- `sXorErratumRat` is incomparable with the unique fixed point `(1/2, 1/2)`. -/
theorem sXorErratumRat_incomparable_fixedPoint (kind : BellmanKind) :
    VecIncomparable sXorErratumRat (computeUniqueFixedPoint mdpXorErratum kind) := by
  rw [computeUniqueFixedPoint_mdpXorErratum, vecIncomparable_iff, vecComparable_iff]
  rintro (hle | hge)
  · have h1 := hle mdpXorErratum_s2
    simp only [sXorErratumRat, mdpXorErratumVecRat, mdpXorErratumIdx_s2] at h1
    norm_num at h1
  · have h0 := hge mdpXorErratum_s1
    simp only [sXorErratumRat, mdpXorErratumVecRat, mdpXorErratumIdx_s1] at h0
    norm_num at h0

private lemma tightActionThresholdRat_mdpXorErratum (kind : BellmanKind) :
    tightActionThresholdRat mdpXorErratum (computeUniqueFixedPoint mdpXorErratum kind) =
      1 / 32 := by
  rw [computeUniqueFixedPoint_mdpXorErratum, tightActionThresholdRat_def, fixedPointGridDenom_def]
  have hp1 :
      (∏ s : mdpXorErratum.NonSink, (mdpXorErratumVecRat ![1 / 2, 1 / 2] s).den) = 4 := by
    rw [univ_mdpXorErratum_nonSink,
      Finset.prod_pair (by decide : mdpXorErratum_s1 ≠ mdpXorErratum_s2)]
    norm_num [mdpXorErratumVecRat, mdpXorErratumIdx_s1, mdpXorErratumIdx_s2]
  have hp2 :
      (∏ sa : Σ s : mdpXorErratum.NonSink, mdpXorErratumAct s.1,
        (actionValRat mdpXorErratum sa.1 sa.2 (mdpXorErratumVecRat ![1 / 2, 1 / 2])).den) = 4 := by
    rw [Fintype.prod_sigma, univ_mdpXorErratum_nonSink,
      Finset.prod_pair (by decide : mdpXorErratum_s1 ≠ mdpXorErratum_s2)]
    have ha1 :
        (∏ a : mdpXorErratumAct mdpXorErratum_s1.1,
          (actionValRat mdpXorErratum mdpXorErratum_s1 a
            (mdpXorErratumVecRat ![1 / 2, 1 / 2])).den) = 2 := by
      have huniq :
          (Finset.univ : Finset (mdpXorErratumAct mdpXorErratum_s1.1)) =
            {mdpXorErratum_s1_act} := by
        ext a
        rw [mdpXorErratum_s1_act_eq a]
        simp
      rw [huniq, Finset.prod_singleton, actionValRat_mdpXorErratum_s1]
      norm_num
    have ha2 :
        (∏ a : mdpXorErratumAct mdpXorErratum_s2.1,
          (actionValRat mdpXorErratum mdpXorErratum_s2 a
            (mdpXorErratumVecRat ![1 / 2, 1 / 2])).den) = 2 := by
      have huniq :
          (Finset.univ : Finset (mdpXorErratumAct mdpXorErratum_s2.1)) =
            {mdpXorErratum_s2_act} := by
        ext a
        rw [mdpXorErratum_s2_act_eq a]
        simp
      rw [huniq, Finset.prod_singleton, actionValRat_mdpXorErratum_s2]
      norm_num
    rw [ha1, ha2]
    norm_num
  rw [hp1, hp2]
  norm_num

/-- `sXorErratumRat` lies strictly inside the tight-action neighborhood `U_δ(μΦ)` (`δ = 1/32`). -/
theorem sXorErratumRat_in_tight_nbhd (kind : BellmanKind) :
    linfDist (toRealVec sXorErratumRat) (uniqueFixedPoint mdpXorErratum kind) <
      (tightActionThresholdRat mdpXorErratum (computeUniqueFixedPoint mdpXorErratum kind) : ℝ) := by
  rw [tightActionThresholdRat_mdpXorErratum, uniqueFixedPoint_mdpXorErratum, linfDist_toRealVec]
  have hle : linfDistRat sXorErratumRat (mdpXorErratumVecRat ![1 / 2, 1 / 2]) ≤ 3 / 128 := by
    refine linfDistRat_le_of_forall (by norm_num) fun s ↦ ?_
    rcases mdpXorErratum_nonSink_eq s with rfl | rfl <;>
      simp only [sXorErratumRat, mdpXorErratumVecRat, mdpXorErratumIdx_s1, mdpXorErratumIdx_s2] <;>
      norm_num
  have hlt : linfDistRat sXorErratumRat (mdpXorErratumVecRat ![1 / 2, 1 / 2]) < 1 / 32 :=
    lt_of_le_of_lt hle (by norm_num)
  exact_mod_cast hlt

private lemma iterate_bellmanOpRat_mdpXorErratum_gt (kind : BellmanKind) (k : ℕ) :
    (1 / 2 : ℚ) < ((bellmanOpRat mdpXorErratum kind)^[k + 1]) sXorErratumRat mdpXorErratum_s1 ∧
      (1 / 2 : ℚ) <
        ((bellmanOpRat mdpXorErratum kind)^[k + 1]) sXorErratumRat mdpXorErratum_s2 := by
  induction k with
  | zero =>
    rw [Function.iterate_one]
    change (1 / 2 : ℚ) < bellmanOpRat mdpXorErratum kind (mdpXorErratumVecRat ![31 / 64, 67 / 128])
        mdpXorErratum_s1 ∧
      (1 / 2 : ℚ) < bellmanOpRat mdpXorErratum kind (mdpXorErratumVecRat ![31 / 64, 67 / 128])
        mdpXorErratum_s2
    rw [bellmanOpRat_mdpXorErratum_eval]
    refine ⟨?_, ?_⟩ <;>
      simp only [mdpXorErratumVecRat, mdpXorErratumIdx_s1, mdpXorErratumIdx_s2] <;>
      norm_num
  | succ k ih =>
    let prev := ((bellmanOpRat mdpXorErratum kind)^[k + 1]) sXorErratumRat
    have hprev : prev =
        mdpXorErratumVecRat ![prev mdpXorErratum_s1, prev mdpXorErratum_s2] := by
      ext s
      rcases mdpXorErratum_nonSink_eq s with rfl | rfl <;>
        simp [mdpXorErratumVecRat, mdpXorErratumIdx_s1, mdpXorErratumIdx_s2]
    rw [Function.iterate_succ_apply']
    change (1 / 2 : ℚ) < bellmanOpRat mdpXorErratum kind prev mdpXorErratum_s1 ∧
      (1 / 2 : ℚ) < bellmanOpRat mdpXorErratum kind prev mdpXorErratum_s2
    rw [hprev, bellmanOpRat_mdpXorErratum_eval]
    refine ⟨?_, ?_⟩ <;>
      simp only [mdpXorErratumVecRat, mdpXorErratumIdx_s1, mdpXorErratumIdx_s2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      linarith [ih.1, ih.2]

/-- On the 2D MDP `mdpXorErratum` starting at `sXorErratumRat ∈ U_δ(μΦ)`, both
`(∀ n, Φ^[n] s ≠ μΦ)` and `VecComparable (Φ^[2] s) μΦ` hold simultaneously, refuting `Xor`
directly at the MDP level for `.max`. -/
theorem not_xor_mdpXorErratum_max :
    ¬ Xor
        (∀ n : ℕ, ((bellmanOpRat mdpXorErratum .max)^[n]) sXorErratumRat ≠
          computeUniqueFixedPoint mdpXorErratum .max)
        (VecComparable (((bellmanOpRat mdpXorErratum .max)^[2]) sXorErratumRat)
          (computeUniqueFixedPoint mdpXorErratum .max)) := by
  have hnever :
      ∀ n : ℕ, ((bellmanOpRat mdpXorErratum .max)^[n]) sXorErratumRat ≠
        computeUniqueFixedPoint mdpXorErratum .max := by
    intro n h
    cases n with
    | zero =>
      have h0 := congrFun h mdpXorErratum_s1
      rw [Function.iterate_zero_apply, computeUniqueFixedPoint_mdpXorErratum] at h0
      simp only [sXorErratumRat, mdpXorErratumVecRat, mdpXorErratumIdx_s1] at h0
      norm_num at h0
    | succ k =>
      have h0 := congrFun h mdpXorErratum_s1
      rw [computeUniqueFixedPoint_mdpXorErratum] at h0
      simp only [mdpXorErratumVecRat, mdpXorErratumIdx_s1, Matrix.cons_val_zero] at h0
      have hgt := (iterate_bellmanOpRat_mdpXorErratum_gt .max k).1
      linarith
  have hcomp :
      VecComparable (((bellmanOpRat mdpXorErratum .max)^[2]) sXorErratumRat)
        (computeUniqueFixedPoint mdpXorErratum .max) := by
    rw [vecComparable_iff, computeUniqueFixedPoint_mdpXorErratum]
    right
    intro s
    rcases mdpXorErratum_nonSink_eq s with rfl | rfl
    · simp only [mdpXorErratumVecRat, mdpXorErratumIdx_s1]
      exact le_of_lt (iterate_bellmanOpRat_mdpXorErratum_gt .max 1).1
    · simp only [mdpXorErratumVecRat, mdpXorErratumIdx_s2]
      exact le_of_lt (iterate_bellmanOpRat_mdpXorErratum_gt .max 1).2
  rintro (⟨_, hnot⟩ | ⟨_, hnot⟩)
  · exact hnot hcomp
  · exact hnot hnever

/-- On the 2D MDP `mdpXorErratum` starting at `sXorErratumRat ∈ U_δ(μΦ)`, both
`(∀ n, Φ^[n] s ≠ μΦ)` and `VecComparable (Φ^[2] s) μΦ` hold simultaneously, refuting `Xor`
directly at the MDP level for `.min`. -/
theorem not_xor_mdpXorErratum_min :
    ¬ Xor
        (∀ n : ℕ, ((bellmanOpRat mdpXorErratum .min)^[n]) sXorErratumRat ≠
          computeUniqueFixedPoint mdpXorErratum .min)
        (VecComparable (((bellmanOpRat mdpXorErratum .min)^[2]) sXorErratumRat)
          (computeUniqueFixedPoint mdpXorErratum .min)) := by
  have hnever :
      ∀ n : ℕ, ((bellmanOpRat mdpXorErratum .min)^[n]) sXorErratumRat ≠
        computeUniqueFixedPoint mdpXorErratum .min := by
    intro n h
    cases n with
    | zero =>
      have h0 := congrFun h mdpXorErratum_s1
      rw [Function.iterate_zero_apply, computeUniqueFixedPoint_mdpXorErratum] at h0
      simp only [sXorErratumRat, mdpXorErratumVecRat, mdpXorErratumIdx_s1] at h0
      norm_num at h0
    | succ k =>
      have h0 := congrFun h mdpXorErratum_s1
      rw [computeUniqueFixedPoint_mdpXorErratum] at h0
      simp only [mdpXorErratumVecRat, mdpXorErratumIdx_s1, Matrix.cons_val_zero] at h0
      have hgt := (iterate_bellmanOpRat_mdpXorErratum_gt .min k).1
      linarith
  have hcomp :
      VecComparable (((bellmanOpRat mdpXorErratum .min)^[2]) sXorErratumRat)
        (computeUniqueFixedPoint mdpXorErratum .min) := by
    rw [vecComparable_iff, computeUniqueFixedPoint_mdpXorErratum]
    right
    intro s
    rcases mdpXorErratum_nonSink_eq s with rfl | rfl
    · simp only [mdpXorErratumVecRat, mdpXorErratumIdx_s1]
      exact le_of_lt (iterate_bellmanOpRat_mdpXorErratum_gt .min 1).1
    · simp only [mdpXorErratumVecRat, mdpXorErratumIdx_s2]
      exact le_of_lt (iterate_bellmanOpRat_mdpXorErratum_gt .min 1).2
  rintro (⟨_, hnot⟩ | ⟨_, hnot⟩)
  · exact hnot hcomp
  · exact hnot hnever

end Papers.arxiv_2502_19923
