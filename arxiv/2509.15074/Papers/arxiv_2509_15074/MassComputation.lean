module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15074.WeightedAutomata
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Mass Computation for Rational `ℝ₊V`-Automata (Lemma 1)

This module formalizes Lemma 1 (`thm:computeMass`, `main.tex:644-659`) of Geißler & Winkler
(`arXiv:2509.15074`): given an `ℝ₊V`-automaton with rational transition weights, its total mass
`∑_{σ ∈ ℕ^V} ‖𝒜‖(σ) ∈ ℝ₊^∞` is computable in polynomial time.

## Main definitions

* `Papers.arxiv_2509_15074.RatLinEntry`, `Papers.arxiv_2509_15074.RatLinAut`: executable
  rational `ℝ₊V`-automaton representation with structured multi-tape binary encodings
  (`RatLinEntry.enc`, `RatLinAut.enc`) via `CslibFrontier`'s `enc_structure`.
* `Papers.arxiv_2509_15074.computeMassRat`: exact polynomial-time algorithm computing the total
  mass in `Option ℚ` (`some q` for finite rational mass `q ≥ 0`, `none` for `∞`), using active-state
  reachability trimming and a single call to `Cslib.LinearAlgebra.ratSolve` on the augmented
  `(k + 1) × (k + 1)` system `[1, -I_act; 0, I_k - M_act] · [x₀; x] = [0; F_act]`.

## Main results

* `Papers.arxiv_2509_15074.matStar_mulVec_eq`,
  `Papers.arxiv_2509_15074.matStar_mulVec_le_of_le`: Kuich (1997, Theorem 4.1) least-fixed-point
  theorem over `ℝ≥0∞`.
* `Papers.arxiv_2509_15074.active_mass_lp_characterization`: exact linear-system / LP
  characterization on active-state automata, plus `unreachable_divergent_counterexample` explaining
  why active-state trimming is necessary when unreachable states diverge.
* `Papers.arxiv_2509_15074.computeMassRat_correct` and
  `Papers.arxiv_2509_15074.computeMassRat_computableInPolyTime`: Lemma 1 (`thm:computeMass`) —
  soundness and genuine multi-tape Turing machine polynomial-time computability
  (`Turing.MultiTapeTM.ComputableInPolyTime`).
-/

public section

namespace Papers.arxiv_2509_15074

open scoped ENNReal NNReal BigOperators Matrix
open Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra

/-! ### Kuich (1997, Theorem 4.1) Least Fixed-Point Theorem over `ℝ≥0∞` -/

/-- `M* · F = M · (M* · F) + F` in `Q → ℝ≥0∞` (Kuich 1997, Theorem 4.1). -/
theorem matStar_mulVec_eq {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ≥0∞) (F : Q → ℝ≥0∞) :
    matStar M *ᵥ F = M *ᵥ (matStar M *ᵥ F) + F := by
  have h1 : matStar M = 1 + M * matStar M := matStar_eq_one_add_mul M
  calc matStar M *ᵥ F
      = (1 + M * matStar M) *ᵥ F := by rw [← h1]
    _ = (1 : Matrix Q Q ℝ≥0∞) *ᵥ F + (M * matStar M) *ᵥ F := Matrix.add_mulVec _ _ _
    _ = F + M *ᵥ (matStar M *ᵥ F) := by rw [Matrix.one_mulVec, Matrix.mulVec_mulVec]
    _ = M *ᵥ (matStar M *ᵥ F) + F := add_comm _ _

/-- Componentwise partial-sum expansion of `(matStar M *ᵥ F) q`. -/
theorem matStar_mulVec_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ≥0∞) (F : Q → ℝ≥0∞) (q : Q) :
    (matStar M *ᵥ F) q = ∑' n : ℕ, ((M ^ n) *ᵥ F) q := by
  have h1 : ∀ r : Q, matStar M q r * F r = ∑' n : ℕ, (M ^ n) q r * F r := fun r => by
    rw [matStar_apply, natInfSum_ennreal, ENNReal.tsum_mul_right]
  change (∑ r : Q, matStar M q r * F r) = ∑' n : ℕ, ∑ r : Q, (M ^ n) q r * F r
  simp_rw [h1]
  simpa only [infSum_ennreal] using
    OmegaContinuousSemiring.finset_sum_infSum (S := ℝ≥0∞) Finset.univ
      (fun r n => (M ^ n) q r * F r)

/-- Kuich (1997, Theorem 4.1): `M* · F` is the componentwise least pre-fixed point of
`B ↦ M · B + F` over `Q → ℝ≥0∞`. -/
theorem matStar_mulVec_le_of_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ≥0∞) (F B : Q → ℝ≥0∞) (hB : M *ᵥ B + F ≤ B) :
    matStar M *ᵥ F ≤ B := by
  have hpart : ∀ N : ℕ, ∀ q : Q, (∑ n ∈ Finset.range N, ((M ^ n) *ᵥ F) q) ≤ B q := by
    intro N
    induction N with
    | zero => intro q; simp
    | succ N ih =>
      intro q
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mulVec]
      have hsucc : ∑ k ∈ Finset.range N, ((M ^ (k + 1)) *ᵥ F) q ≤ (M *ᵥ B) q := by
        have hrew : ∀ k : ℕ, ((M ^ (k + 1)) *ᵥ F) q = ∑ u : Q, M q u * ((M ^ k) *ᵥ F) u := by
          intro k
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          rfl
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← Finset.mul_sum]
        have hu := ih u
        gcongr
      calc (∑ k ∈ Finset.range N, ((M ^ (k + 1)) *ᵥ F) q) + F q
          ≤ (M *ᵥ B) q + F q := by gcongr
        _ ≤ B q := hB q
  intro q
  rw [matStar_mulVec_apply, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N => hpart N q

/-! ### Active-State Reachability and Trimming -/

/-- State `q` is reachable from support `S` via a positive-weight walk in `M`. -/
def ReachableFrom {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ≥0∞) (S : Q → Prop) (q : Q) : Prop :=
  ∃ s : Q, S s ∧ ∃ d : ℕ, 0 < (M ^ d) s q

/-- State `q` can reach support `T` via a positive-weight walk in `M`. -/
def CoreachableTo {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ≥0∞) (T : Q → Prop) (q : Q) : Prop :=
  ∃ t : Q, T t ∧ ∃ d : ℕ, 0 < (M ^ d) q t

/-- Active states are both reachable from `I > 0` and co-reachable to `F > 0`. -/
def ActiveState {Q : Type*} [Fintype Q] [DecidableEq Q]
    (I : Q → ℝ≥0∞) (M : Matrix Q Q ℝ≥0∞) (F : Q → ℝ≥0∞) (q : Q) : Prop :=
  ReachableFrom M (fun s => 0 < I s) q ∧ CoreachableTo M (fun t => 0 < F t) q

/-- Positive entry in `M ^ d` is equivalent to the existence of a positive-weight walk of length
`d`. -/
theorem pos_pow_iff_exists_walk {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ≥0∞) (d : ℕ) (s t : Q) :
    0 < (M ^ d) s t ↔
      ∃ w : Fin (d + 1) → Q, w 0 = s ∧ w (Fin.last d) = t ∧
        ∀ i : Fin d, 0 < M (w i.castSucc) (w i.succ) := by
  induction d generalizing s t with
  | zero =>
    constructor
    · intro h
      have hst : s = t := by
        by_contra hne
        simp [hne] at h
      subst hst
      exact ⟨fun _ => s, rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨w, h0, hlast, _⟩
      have hst : s = t := h0.symm.trans hlast
      subst hst
      simp
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · intro h
      have hex : ∃ u ∈ (Finset.univ : Finset Q), 0 < (M ^ d) s u * M u t := by
        by_contra hall
        push Not at hall
        have hzero : ∑ u : Q, (M ^ d) s u * M u t = 0 :=
          Finset.sum_eq_zero fun u hu => le_antisymm (hall u hu) bot_le
        exact h.ne' hzero
      rcases hex with ⟨u, _, hpos⟩
      have hu1 : 0 < (M ^ d) s u := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hpos.ne')
      have hu2 : 0 < M u t := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hpos.ne')
      obtain ⟨w, hw0, hwl, hstep⟩ := (ih s u).mp hu1
      refine ⟨Fin.snoc w t, ?_, ?_, ?_⟩
      · simp [Fin.snoc, hw0]
      · simp [Fin.snoc]
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hwl]
          exact hu2
        · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact hstep j
    · rintro ⟨w, hw0, hwl, hstep⟩
      let u := w (Fin.last d).castSucc
      have hu1 : 0 < (M ^ d) s u := by
        refine (ih s u).mpr ⟨fun i => w i.castSucc, hw0, rfl, fun i => ?_⟩
        dsimp only
        rw [Fin.castSucc_succ]
        exact hstep i.castSucc
      have hu2 : 0 < M u t := by
        have := hstep (Fin.last d)
        rw [Fin.succ_last, hwl] at this
        exact this
      have hterm : 0 < (M ^ d) s u * M u t := ENNReal.mul_pos hu1.ne' hu2.ne'
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun v => (M ^ d) s v * M v t)
        (fun _ _ => bot_le) (Finset.mem_univ u))

/-- Pigeonhole bound: any positive-weight walk in a finite `Q`-state matrix can be shortened to
length `< Fintype.card Q`. -/
theorem exists_pos_pow_lt_card {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ≥0∞) {s t : Q} (h : ∃ d : ℕ, 0 < (M ^ d) s t) :
    ∃ d < Fintype.card Q, 0 < (M ^ d) s t := by
  classical
  let d := Nat.find h
  have hd : 0 < (M ^ d) s t := Nat.find_spec h
  refine ⟨d, ?_, hd⟩
  by_contra hge
  have hlt : Fintype.card Q < Fintype.card (Fin (d + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨w, hw0, hwl, hstep⟩ := (pos_pow_iff_exists_walk M d s t).mp hd
  obtain ⟨a, b, hab, hwa⟩ := Fintype.exists_ne_map_eq_of_card_lt w hlt
  wlog hlt_ab : a < b generalizing a b
  · exact this b a hab.symm hwa.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) hab.symm)
  let d' := d - (b.1 - a.1)
  have hd'_lt : d' < d := by omega
  let w' : Fin (d' + 1) → Q := fun k =>
    if hk : k.1 ≤ a.1 then w ⟨k.1, by omega⟩
    else w ⟨k.1 + (b.1 - a.1), by omega⟩
  have hpos' : 0 < (M ^ d') s t := by
    refine (pos_pow_iff_exists_walk M d' s t).mpr ⟨w', ?_, ?_, ?_⟩
    · simp [w', hw0]
    · by_cases hda : d' ≤ a.1
      · have hbd : b.1 = d := by omega
        have hda_eq : d' = a.1 := by omega
        simp only [w', Fin.val_last, hda, dite_true]
        have ha_eq : (⟨d', by omega⟩ : Fin (d + 1)) = a := Fin.ext hda_eq
        have hb_eq : b = Fin.last d := Fin.ext hbd
        rw [ha_eq, hwa, hb_eq, hwl]
      · simp only [w', Fin.val_last, hda, dite_false]
        have heq : (⟨d' + (b.1 - a.1), by omega⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by simp [d']; omega)
        rw [heq, hwl]
    · intro i
      by_cases h1 : i.1 < a.1
      · have hle1 : i.1 ≤ a.1 := le_of_lt h1
        have hle2 : i.1 + 1 ≤ a.1 := h1
        simp only [w', Fin.val_castSucc, Fin.val_succ, hle1, hle2, dite_true]
        exact hstep ⟨i.1, by omega⟩
      · by_cases h2 : i.1 = a.1
        · have hle1 : i.1 ≤ a.1 := le_of_eq h2
          have hnot2 : ¬ i.1 + 1 ≤ a.1 := by omega
          simp only [w', Fin.val_castSucc, Fin.val_succ, hle1, hnot2, dite_true, dite_false]
          have ha_eq : (⟨i.1, by omega⟩ : Fin (d + 1)) = a := Fin.ext h2
          rw [ha_eq, hwa]
          have hbi : b.1 < d := by omega
          have hb_succ : (⟨i.1 + 1 + (b.1 - a.1), by omega⟩ : Fin (d + 1)) =
              (⟨b.1, hbi⟩ : Fin d).succ := Fin.ext (by simp; omega)
          have hwb_cast : w b = w (⟨b.1, hbi⟩ : Fin d).castSucc :=
            congrArg w (Fin.ext rfl)
          rw [hb_succ, hwb_cast]
          exact hstep ⟨b.1, hbi⟩
        · have hnot1 : ¬ i.1 ≤ a.1 := by omega
          have hnot2 : ¬ i.1 + 1 ≤ a.1 := by omega
          simp only [w', Fin.val_castSucc, Fin.val_succ, hnot1, hnot2, dite_false]
          have hidx : i.1 + (b.1 - a.1) < d := by omega
          have heq2 : (⟨i.1 + 1 + (b.1 - a.1), by omega⟩ : Fin (d + 1)) =
              (⟨i.1 + (b.1 - a.1), hidx⟩ : Fin d).succ := Fin.ext (by simp; omega)
          rw [heq2]
          exact hstep ⟨i.1 + (b.1 - a.1), hidx⟩
  exact Nat.find_min h hd'_lt hpos'

/-- Every matrix power between a reachable source and co-reachable target factors entirely through
active states. -/
theorem pow_eq_active_submatrix_pow {Q : Type*} [Fintype Q] [DecidableEq Q]
    (I : Q → ℝ≥0∞) (M : Matrix Q Q ℝ≥0∞) (F : Q → ℝ≥0∞)
    {P : Q → Prop} [DecidablePred P] (hP : ∀ q, P q ↔ ActiveState I M F q) :
    let Mact : Matrix {q : Q // P q} {q : Q // P q} ℝ≥0∞ := fun u v => M u.1 v.1
    ∀ (n : ℕ) (q r : {q : Q // P q}), (M ^ n) q.1 r.1 = (Mact ^ n) q r := by
  intro Mact n
  induction n with
  | zero =>
    intro q r
    by_cases h : q = r
    · subst h; simp
    · have hne : q.1 ≠ r.1 := fun heq => h (Subtype.ext heq)
      simp [h, hne]
  | succ n ih =>
    intro q r
    simp only [pow_succ', Matrix.mul_apply]
    have hq_reach : ReachableFrom M (fun s => 0 < I s) q.1 := ((hP q.1).mp q.2).1
    have hr_coreach : CoreachableTo M (fun t => 0 < F t) r.1 := ((hP r.1).mp r.2).2
    have hfilt : (∑ u : Q, M q.1 u * (M ^ n) u r.1) =
        ∑ u ∈ Finset.univ.filter P, M q.1 u * (M ^ n) u r.1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset P Finset.univ) fun u _ hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      by_contra hne
      have hm : 0 < M q.1 u := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hne)
      have hmn : 0 < (M ^ n) u r.1 := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
      rcases hq_reach with ⟨s, hsI, d1, hd1⟩
      rcases hr_coreach with ⟨t, htF, d2, hd2⟩
      have hu_reach : ReachableFrom M (fun s => 0 < I s) u := by
        refine ⟨s, hsI, d1 + 1, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        exact lt_of_lt_of_le (ENNReal.mul_pos hd1.ne' hm.ne')
          (Finset.single_le_sum (f := fun v => (M ^ d1) s v * M v u)
            (fun _ _ => bot_le) (Finset.mem_univ q.1))
      have hu_coreach : CoreachableTo M (fun t => 0 < F t) u := by
        refine ⟨t, htF, n + d2, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (ENNReal.mul_pos hmn.ne' hd2.ne')
          (Finset.single_le_sum (f := fun v => (M ^ n) u v * (M ^ d2) v t)
            (fun _ _ => bot_le) (Finset.mem_univ r.1))
      exact hu ((hP u).mpr ⟨hu_reach, hu_coreach⟩)
    rw [hfilt, Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun x => by simp)]
    refine Finset.sum_congr rfl fun u _ => ?_
    change M q.1 u.1 * (M ^ n) u.1 r.1 = M q.1 u.1 * (Mact ^ n) u r
    rw [ih u r]

/-- Trimming to active states preserves the total mass `I · M* · F` exactly. -/
theorem sum_matStar_eq_active {Q : Type*} [Fintype Q] [DecidableEq Q]
    (I : Q → ℝ≥0∞) (M : Matrix Q Q ℝ≥0∞) (F : Q → ℝ≥0∞)
    {P : Q → Prop} [DecidablePred P] (hP : ∀ q, P q ↔ ActiveState I M F q) :
    let Mact : Matrix {q : Q // P q} {q : Q // P q} ℝ≥0∞ := fun u v => M u.1 v.1
    (∑ q : Q, ∑ r : Q, I q * matStar M q r * F r) =
      ∑ q : {q : Q // P q}, ∑ r : {q : Q // P q}, I q.1 * matStar Mact q r * F r.1 := by
  intro Mact
  have hstar : ∀ q r : {q : Q // P q}, matStar M q.1 r.1 = matStar Mact q r := fun q r => by
    simp only [matStar_apply, natInfSum_ennreal]
    congr 1; funext n
    exact pow_eq_active_submatrix_pow I M F hP n q r
  have hsub : ∀ q r : Q, ¬ (P q ∧ P r) → I q * matStar M q r * F r = 0 := by
    intro q r hnot
    by_contra hne
    have h1 : 0 < I q := pos_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have h2 : 0 < matStar M q r :=
      pos_iff_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have h3 : 0 < F r := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
    rw [matStar_apply, natInfSum_ennreal] at h2
    have hd : ∃ d : ℕ, 0 < (M ^ d) q r := by
      by_contra hall
      push Not at hall
      have hzero : (∑' d : ℕ, (M ^ d) q r) = 0 :=
        tsum_eq_zero_iff.mpr fun d => le_antisymm (hall d) bot_le
      exact h2.ne' hzero
    rcases hd with ⟨d, hd⟩
    have hPq : P q := (hP q).mpr ⟨⟨q, h1, 0, by simp⟩, ⟨r, h3, d, hd⟩⟩
    have hPr : P r := (hP r).mpr ⟨⟨q, h1, d, hd⟩, ⟨r, h3, 0, by simp⟩⟩
    exact hnot ⟨hPq, hPr⟩
  have hsum_q : (∑ q : Q, ∑ r : Q, I q * matStar M q r * F r) =
      ∑ q ∈ Finset.univ.filter P, ∑ r ∈ Finset.univ.filter P, I q * matStar M q r * F r := by
    rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)]
      intro r _ hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hsub q r (fun h => hr h.2)
    · intro q _ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Finset.sum_eq_zero fun r _ => hsub q r (fun h => hq h.1)
  rw [hsum_q]
  rw [Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun x => by simp)
    (f := fun q => ∑ r ∈ Finset.univ.filter P, I q * matStar M q r * F r)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun x => by simp)
    (f := fun r => I q.1 * matStar M q.1 r * F r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hstar q r]

/-! ### Exact M-Matrix & Linear-System Characterization on Active Rational Automata -/

/-- Canonical embedding of `Option ℚ` into `ℝ≥0∞` (`some q ↦ q`, `none ↦ ∞`). -/
@[expose] noncomputable def optionRatToENNReal : Option ℚ → ℝ≥0∞
  | some q => ENNReal.ofReal (q : ℝ)
  | none => ⊤

@[simp] theorem optionRatToENNReal_none : optionRatToENNReal none = ⊤ := rfl
@[simp] theorem optionRatToENNReal_some (q : ℚ) :
    optionRatToENNReal (some q) = ENNReal.ofReal (q : ℝ) := rfl

/-- Embedding a nonnegative rational matrix into `ℝ≥0∞`. -/
noncomputable def ratMatToENNReal {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) :
    Matrix (Fin k) (Fin k) ℝ≥0∞ :=
  fun i j => ENNReal.ofReal (M i j : ℝ)

/-- Embedding a nonnegative rational vector into `ℝ≥0∞`. -/
noncomputable def ratVecToENNReal {k : ℕ} (v : Fin k → ℚ) : Fin k → ℝ≥0∞ :=
  fun i => ENNReal.ofReal (v i : ℝ)

/-- Exact active-state M-matrix theorem: for a nonnegative rational triple `(I, M, F)` on `Fin k`
in which every state is active, the total mass `I · M* · F` is finite iff `(1 - M) *ᵥ x = F`
admits a nonnegative rational solution `x`; whenever finite, `1 - M` is invertible over `ℚ`, `x` is
unique, and `I · M* · F = I ⬝ᵥ x`. -/
theorem active_rat_mass_characterization {k : ℕ}
    (I F : Fin k → ℚ) (M : Matrix (Fin k) (Fin k) ℚ)
    (hI : ∀ i, 0 ≤ I i) (hF : ∀ i, 0 ≤ F i) (hM : ∀ i j, 0 ≤ M i j)
    (hact : ∀ q : Fin k,
      ActiveState (ratVecToENNReal I) (ratMatToENNReal M) (ratVecToENNReal F) q) :
    let Ie := ratVecToENNReal I
    let Me := ratMatToENNReal M
    let Fe := ratVecToENNReal F
    let mass : ℝ≥0∞ := ∑ q : Fin k, ∑ r : Fin k, Ie q * matStar Me q r * Fe r
    (mass < ⊤ →
      IsUnit (1 - M) ∧
        ∃! x : Fin k → ℚ, (1 - M) *ᵥ x = F ∧
          (∀ i, 0 ≤ x i) ∧
          (∀ i, ENNReal.ofReal (x i : ℝ) = (matStar Me *ᵥ Fe) i) ∧
          ENNReal.ofReal ((I ⬝ᵥ x : ℚ) : ℝ) = mass) ∧
    (∀ x : Fin k → ℚ, (∀ i, 0 ≤ x i) → (1 - M) *ᵥ x = F →
      mass < ⊤ ∧ ENNReal.ofReal ((I ⬝ᵥ x : ℚ) : ℝ) = mass) := by
  intro Ie Me Fe mass
  have hmass_eq : mass = ∑ q : Fin k, Ie q * (matStar Me *ᵥ Fe) q := by
    simp only [mass, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [mul_assoc]
  have hforward : mass < ⊤ →
      IsUnit (1 - M) ∧
        ∃! x : Fin k → ℚ, (1 - M) *ᵥ x = F ∧
          (∀ i, 0 ≤ x i) ∧
          (∀ i, ENNReal.ofReal (x i : ℝ) = (matStar Me *ᵥ Fe) i) ∧
          ENNReal.ofReal ((I ⬝ᵥ x : ℚ) : ℝ) = mass := by
    intro hfin
    -- Step 1: Every `(matStar Me *ᵥ Fe) q` is finite by reachability from `I > 0`.
    have hvec_lt : ∀ q : Fin k, (matStar Me *ᵥ Fe) q < ⊤ := by
      intro q
      rcases (hact q).1 with ⟨s, hsI, d, hd⟩
      have hterm_le : Ie s * (Me ^ d) s q * (matStar Me *ᵥ Fe) q ≤ mass := by
        have hstep1 : (Me ^ d) s q * (matStar Me *ᵥ Fe) q ≤ (matStar Me *ᵥ Fe) s := by
          rw [matStar_mulVec_apply, matStar_mulVec_apply, ← ENNReal.tsum_mul_left]
          calc ∑' n : ℕ, (Me ^ d) s q * ((Me ^ n) *ᵥ Fe) q
              ≤ ∑' n : ℕ, ((Me ^ (d + n)) *ᵥ Fe) s := by
                refine tsum_le_tsum fun n => ?_
                rw [pow_add, ← Matrix.mulVec_mulVec]
                exact Finset.single_le_sum (f := fun u => (Me ^ d) s u * ((Me ^ n) *ᵥ Fe) u)
                  (fun _ _ => bot_le) (Finset.mem_univ q)
            _ ≤ ∑' m : ℕ, ((Me ^ m) *ᵥ Fe) s :=
                tsum_comp_le_tsum_of_injective (fun a b hab => Nat.add_left_cancel hab)
                  (fun m => ((Me ^ m) *ᵥ Fe) s)
        calc Ie s * (Me ^ d) s q * (matStar Me *ᵥ Fe) q
            = Ie s * ((Me ^ d) s q * (matStar Me *ᵥ Fe) q) := mul_assoc _ _ _
          _ ≤ Ie s * (matStar Me *ᵥ Fe) s := by gcongr
          _ ≤ ∑ u : Fin k, Ie u * (matStar Me *ᵥ Fe) u :=
              Finset.single_le_sum (f := fun u => Ie u * (matStar Me *ᵥ Fe) u)
                (fun _ _ => bot_le) (Finset.mem_univ s)
          _ = mass := hmass_eq.symm
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hpos_prod : Ie s * (Me ^ d) s q ≠ 0 := (ENNReal.mul_pos hsI.ne' hd.ne').ne'
      rw [htop, ENNReal.mul_top hpos_prod] at hterm_le
      exact (lt_of_le_of_lt hterm_le hfin).false
    -- Step 2: Every entry `matStar Me i j` is finite by co-reachability to `F > 0`.
    have hmat_lt : ∀ i j : Fin k, matStar Me i j < ⊤ := by
      intro i j
      rcases (hact j).2 with ⟨t, htF, d, hd⟩
      have hterm_le : matStar Me i j * ((Me ^ d) j t * Fe t) ≤ (matStar Me *ᵥ Fe) i := by
        rw [matStar_apply, natInfSum_ennreal, matStar_mulVec_apply, ← ENNReal.tsum_mul_right]
        calc ∑' n : ℕ, (Me ^ n) i j * ((Me ^ d) j t * Fe t)
            ≤ ∑' n : ℕ, ((Me ^ (n + d)) *ᵥ Fe) i := by
              refine tsum_le_tsum fun n => ?_
              have h1 : (Me ^ n) i j * (Me ^ d) j t ≤ (Me ^ (n + d)) i t := by
                rw [pow_add, Matrix.mul_apply]
                exact Finset.single_le_sum (f := fun u => (Me ^ n) i u * (Me ^ d) u t)
                  (fun _ _ => bot_le) (Finset.mem_univ j)
              calc (Me ^ n) i j * ((Me ^ d) j t * Fe t)
                  = ((Me ^ n) i j * (Me ^ d) j t) * Fe t := (mul_assoc _ _ _).symm
                _ ≤ (Me ^ (n + d)) i t * Fe t := by gcongr
                _ ≤ ∑ u : Fin k, (Me ^ (n + d)) i u * Fe u :=
                    Finset.single_le_sum (f := fun u => (Me ^ (n + d)) i u * Fe u)
                      (fun _ _ => bot_le) (Finset.mem_univ t)
          _ ≤ ∑' m : ℕ, ((Me ^ m) *ᵥ Fe) i :=
              tsum_comp_le_tsum_of_injective (fun a b hab => Nat.add_right_cancel hab)
                (fun m => ((Me ^ m) *ᵥ Fe) i)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hpos_prod : (Me ^ d) j t * Fe t ≠ 0 := (ENNReal.mul_pos hd.ne' htF.ne').ne'
      rw [htop, ENNReal.top_mul hpos_prod] at hterm_le
      exact (lt_of_le_of_lt hterm_le (hvec_lt i)).false
    -- Step 3: Lift `matStar Me = 1 + Me * matStar Me` to `ℝ` and invert `1 - M` over `ℚ`.
    let B_real : Matrix (Fin k) (Fin k) ℝ := fun i j => (matStar Me i j).toReal
    let M_real : Matrix (Fin k) (Fin k) ℝ := M.map (Rat.castHom ℝ)
    have hB_eq : B_real = 1 + M_real * B_real := by
      ext i j
      have hstar_ij := congrFun (congrFun (matStar_eq_one_add_mul Me) i) j
      have hstar_toReal := congrArg ENNReal.toReal hstar_ij
      have hprod_fin : ∀ u : Fin k, Me i u * matStar Me u j ≠ ⊤ := fun u =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmat_lt u j).ne
      have hsum_fin : (∑ u : Fin k, Me i u * matStar Me u j) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun u _ => lt_top_iff_ne_top.mpr (hprod_fin u)).ne
      have hone_fin : ((1 : Matrix (Fin k) (Fin k) ℝ≥0∞) i j) ≠ ⊤ := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      simp only [Matrix.add_apply, Matrix.mul_apply] at hstar_toReal ⊢
      rw [ENNReal.toReal_add hone_fin hsum_fin,
        ENNReal.toReal_sum (fun u _ => hprod_fin u)] at hstar_toReal
      refine hstar_toReal.trans ?_
      congr 1
      · by_cases h : i = j <;> simp [Matrix.one_apply, h]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [ENNReal.toReal_mul]
        have hMe : (Me i u).toReal = M_real i u := by
          dsimp only [Me, ratMatToENNReal, M_real, Matrix.map_apply, Rat.coe_castHom]
          exact ENNReal.toReal_ofReal (by exact_mod_cast hM i u)
        rw [hMe]
    have hinv_real : (1 - M_real) * B_real = 1 := by
      rw [sub_mul, one_mul]
      calc B_real - M_real * B_real
          = (1 + M_real * B_real) - M_real * B_real := by rw [← hB_eq]
        _ = 1 := add_sub_cancel_right _ _
    have hmap_sub : (1 - M).map (Rat.castHom ℝ) = 1 - M_real := by
      ext i j
      by_cases h : i = j <;> simp [M_real, h]
    have hdet_real_ne : ((1 - M).map (Rat.castHom ℝ)).det ≠ 0 := by
      intro hzero
      have h1 : (((1 - M).map (Rat.castHom ℝ)) * B_real).det = (1 : Matrix (Fin k) (Fin k) ℝ).det :=
        congrArg Matrix.det (hmap_sub.symm ▸ hinv_real)
      rw [Matrix.det_mul, hzero, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hdet_ne : (1 - M).det ≠ 0 := by
      intro hzero
      apply hdet_real_ne
      change ((Rat.castHom ℝ).mapMatrix (1 - M)).det = 0
      rw [← RingHom.map_det, hzero, map_zero]
    have hunit : IsUnit (1 - M) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    let B_rat : Matrix (Fin k) (Fin k) ℚ := (1 - M)⁻¹
    have hBrat_mul : B_rat * (1 - M) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne)
    have hmul_Brat : (1 - M) * B_rat = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
    have hBrat_cast : B_rat.map (Rat.castHom ℝ) = B_real := by
      have hleft : B_rat.map (Rat.castHom ℝ) * (1 - M_real) = 1 := by
        rw [← hmap_sub, ← Matrix.map_mul, hBrat_mul]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      calc B_rat.map (Rat.castHom ℝ)
          = B_rat.map (Rat.castHom ℝ) * 1 := (Matrix.mul_one _).symm
        _ = B_rat.map (Rat.castHom ℝ) * ((1 - M_real) * B_real) := by rw [hinv_real]
        _ = (B_rat.map (Rat.castHom ℝ) * (1 - M_real)) * B_real := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * B_real := by rw [hleft]
        _ = B_real := Matrix.one_mul _
    let x₀ : Fin k → ℚ := B_rat *ᵥ F
    have hx₀_sol : (1 - M) *ᵥ x₀ = F := by
      simp only [x₀, Matrix.mulVec_mulVec, hmul_Brat, Matrix.one_mulVec]
    have hx₀_nn : ∀ i, 0 ≤ x₀ i := by
      intro i
      have hcast : (x₀ i : ℝ) = ∑ j : Fin k, B_real i j * (F j : ℝ) := by
        simp only [x₀, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hBrat_cast i) j
        simp only [Matrix.map_apply, Rat.coe_castHom] at hij
        rw [hij]
      exact_mod_cast (hcast ▸ Finset.sum_nonneg fun j _ =>
        mul_nonneg ENNReal.toReal_nonneg (by exact_mod_cast hF j))
    have hx₀_eq : ∀ i, ENNReal.ofReal (x₀ i : ℝ) = (matStar Me *ᵥ Fe) i := by
      intro i
      have hcast : (x₀ i : ℝ) = ∑ j : Fin k, B_real i j * (F j : ℝ) := by
        simp only [x₀, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hBrat_cast i) j
        simp only [Matrix.map_apply, Rat.coe_castHom] at hij
        rw [hij]
      rw [hcast, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg ENNReal.toReal_nonneg (by exact_mod_cast hF j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hmat_lt i j).ne]
      rfl
    have hdot_eq : ENNReal.ofReal ((I ⬝ᵥ x₀ : ℚ) : ℝ) = mass := by
      rw [hmass_eq]
      simp only [dotProduct, Rat.cast_sum, Rat.cast_mul]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (by exact_mod_cast hI i) (by exact_mod_cast hx₀_nn i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (by exact_mod_cast hI i), hx₀_eq i]
      rfl
    refine ⟨hunit, x₀, ⟨hx₀_sol, hx₀_nn, hx₀_eq, hdot_eq⟩, ?_⟩
    rintro y ⟨hy_sol, _, _, _⟩
    calc y = (1 : Matrix (Fin k) (Fin k) ℚ) *ᵥ y := (Matrix.one_mulVec y).symm
      _ = (B_rat * (1 - M)) *ᵥ y := by rw [hBrat_mul]
      _ = B_rat *ᵥ ((1 - M) *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = B_rat *ᵥ F := by rw [hy_sol]
  refine ⟨hforward, ?_⟩
  intro x hx_nn hx_sol
  have hle : Me *ᵥ (ratVecToENNReal x) + Fe ≤ ratVecToENNReal x := by
    intro i
    have hxi : x i = (M *ᵥ x) i + F i := by
      have hi := congrFun hx_sol i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hi
      simp only [Pi.sub_apply] at hi
      linarith
    have hcast : ENNReal.ofReal (x i : ℝ) =
        (Me *ᵥ ratVecToENNReal x) i + Fe i := by
      rw [hxi, Rat.cast_add, ENNReal.ofReal_add (by
        simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (by exact_mod_cast hM i j) (by exact_mod_cast hx_nn j))
        (by exact_mod_cast hF i)]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul]
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (by exact_mod_cast hM i j) (by exact_mod_cast hx_nn j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul (by exact_mod_cast hM i j)]
      rfl
    exact le_of_eq hcast.symm
  have hstar_le := matStar_mulVec_le_of_le Me Fe (ratVecToENNReal x) hle
  have hfin : mass < ⊤ := by
    rw [hmass_eq]
    refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (hstar_le i) ENNReal.ofReal_lt_top)
  obtain ⟨_, x₀, ⟨hx₀_sol, _, _, hx₀_dot⟩, huniq⟩ := hforward hfin
  have hx_eq_x₀ : x = x₀ := by
    -- Uniqueness follows from `IsUnit (1 - M)`.
    have hdet_ne : (1 - M).det ≠ 0 := by
      have hu : IsUnit (1 - M) := (hforward hfin).1
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have hinv : (1 - M)⁻¹ * (1 - M) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne)
    calc x = (1 : Matrix (Fin k) (Fin k) ℚ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((1 - M)⁻¹ * (1 - M)) *ᵥ x := by rw [hinv]
      _ = (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (1 - M)⁻¹ *ᵥ ((1 - M) *ᵥ x₀) := by rw [hx_sol, hx₀_sol]
      _ = ((1 - M)⁻¹ * (1 - M)) *ᵥ x₀ := Matrix.mulVec_mulVec _ _ _
      _ = x₀ := by rw [hinv, Matrix.one_mulVec]
  exact ⟨hfin, hx_eq_x₀ ▸ hx₀_dot⟩

/-- LP characterization on active automata (matching the paper's proof sketch `main.tex:651-658`
once restricted to active states): total mass is finite iff the nonnegative linear system
`B = M B + F, B ≥ 0` is feasible over `ℚ`, in which case it has a unique solution and `I · B`
equals the exact total mass. -/
theorem active_mass_lp_characterization {k : ℕ}
    (I F : Fin k → ℚ) (M : Matrix (Fin k) (Fin k) ℚ)
    (hI : ∀ i, 0 ≤ I i) (hF : ∀ i, 0 ≤ F i) (hM : ∀ i j, 0 ≤ M i j)
    (hact : ∀ q : Fin k,
      ActiveState (ratVecToENNReal I) (ratMatToENNReal M) (ratVecToENNReal F) q) :
    let mass : ℝ≥0∞ :=
      ∑ q : Fin k, ∑ r : Fin k,
        ratVecToENNReal I q * matStar (ratMatToENNReal M) q r * ratVecToENNReal F r
    (mass < ⊤ ↔ ∃ B : Fin k → ℚ, (∀ i, 0 ≤ B i) ∧ B = M *ᵥ B + F) ∧
    (∀ B : Fin k → ℚ, (∀ i, 0 ≤ B i) → B = M *ᵥ B + F →
      ENNReal.ofReal ((I ⬝ᵥ B : ℚ) : ℝ) = mass) := by
  intro mass
  have hchar := active_rat_mass_characterization I F M hI hF hM hact
  have heq_sys : ∀ B : Fin k → ℚ, (1 - M) *ᵥ B = F ↔ B = M *ᵥ B + F := by
    intro B
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hi
      simp only [Pi.sub_apply] at hi
      simp only [Pi.add_apply]
      linarith
    · intro h
      ext i
      have hi := congrFun h i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply]
      simp only [Pi.add_apply] at hi
      linarith
  refine ⟨⟨fun hfin => ?_, fun ⟨B, hBnn, hBeq⟩ => ?_⟩, fun B hBnn hBeq => ?_⟩
  · obtain ⟨_, x, ⟨hsol, hnn, _, _⟩, _⟩ := hchar.1 hfin
    exact ⟨x, hnn, (heq_sys x).mp hsol⟩
  · exact (hchar.2 B hBnn ((heq_sys B).mpr hBeq)).1
  · exact (hchar.2 B hBnn ((heq_sys B).mpr hBeq)).2

/-- Counterexample showing why active-state trimming is needed before solving `B = M B + F, B ≥ 0`
over `ℝ` / `ℚ`: a 2-state automaton with an unreachable self-loop of weight `2` has finite total
mass `1 < ∞`, yet `B = M B + F ∧ B ≥ 0` is infeasible over `ℝ` (since `B 1 = 2 B 1 + 1` forces
`B 1 = -1 < 0`). -/
theorem unreachable_divergent_counterexample :
    let I : Fin 2 → ℝ≥0∞ := ![1, 0]
    let F : Fin 2 → ℝ≥0∞ := ![1, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ≥0∞ := !![0, 0; 0, 2]
    let M_real : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 2]
    let F_real : Fin 2 → ℝ := ![1, 1]
    (∑ q : Fin 2, ∑ r : Fin 2, I q * matStar M q r * F r) = 1 ∧
      ¬ ∃ B : Fin 2 → ℝ, (∀ i, 0 ≤ B i) ∧ B = M_real *ᵥ B + F_real := by
  intro I F M M_real F_real
  constructor
  · have hpow : ∀ n : ℕ, (M ^ n) 0 0 = if n = 0 then 1 else 0 := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
        simp [M]
    have hpow01 : ∀ n : ℕ, (M ^ n) 0 1 = 0 := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
        simp [M]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [I, F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, zero_mul, mul_one, add_zero]
    rw [matStar_apply, matStar_apply, natInfSum_ennreal, natInfSum_ennreal]
    simp_rw [hpow, hpow01, tsum_ite_eq, tsum_zero, add_zero]
  · rintro ⟨B, hBnn, hBeq⟩
    have h1 := congrFun hBeq 1
    simp only [M_real, F_real, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add] at h1
    have hnn1 : 0 ≤ B 1 := hBnn 1
    linarith

/-! ### Executable Rational `ℝ₊V`-Automata and Structured Binary Encodings -/

/-- Executable rational transition/initial/final entry `(weight, var?)` with `var ∈ Option ℕ`. -/
structure RatLinEntry where
  /-- Rational weight `r ∈ ℚ` (nonnegative for valid automata). -/
  weight : ℚ
  /-- Optional variable index `X ∈ ℕ` (`none` for scalar/ε entry). -/
  var : Option ℕ
  deriving DecidableEq, Repr

/-- Executable finite `ℝ₊V`-automaton with rational weights and state space `Fin numStates`. -/
structure RatLinAut where
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Row-major `numStates × numStates` transition table. -/
  trans : List (List RatLinEntry)
  /-- Initial weight list of length `numStates`. -/
  init : List RatLinEntry
  /-- Final weight list of length `numStates`. -/
  final : List RatLinEntry
  deriving DecidableEq, Repr

namespace RatLinEntry

/-- Structured binary encoding of `RatLinEntry` (`encRat` weight + optional binary variable). -/
enc_structure enc : RatLinEntry where
  weight : encRat,
  var : (encOption encNat)

end RatLinEntry

namespace RatLinAut

/-- Structured binary encoding of `RatLinAut` with unary state count and framed rational entries. -/
enc_structure enc : RatLinAut where
  numStates : encUnary,
  trans : (encList (encList RatLinEntry.enc)),
  init : (encList RatLinEntry.enc),
  final : (encList RatLinEntry.enc)

/-- Zero rational entry `(0, none)`. -/
@[expose] def zeroEntry : RatLinEntry := ⟨0, none⟩

/-- Total transition lookup at `(q, r)`, defaulting out-of-bounds entries to `(0, none)`. -/
@[expose] def transEntry (A : RatLinAut) (q r : ℕ) : RatLinEntry :=
  (A.trans.getD q []).getD r zeroEntry

/-- Total initial weight lookup at `q`, defaulting out-of-bounds entries to `(0, none)`. -/
@[expose] def initEntry (A : RatLinAut) (q : ℕ) : RatLinEntry :=
  A.init.getD q zeroEntry

/-- Total final weight lookup at `q`, defaulting out-of-bounds entries to `(0, none)`. -/
@[expose] def finalEntry (A : RatLinAut) (q : ℕ) : RatLinEntry :=
  A.final.getD q zeroEntry

/-- Validity of a `RatLinAut`: nonempty state set and nonnegative rational weights. -/
structure Valid (A : RatLinAut) : Prop where
  /-- At least one state (`|Q| > 0`). -/
  numStates_pos : 0 < A.numStates
  /-- All transition weights are nonnegative. -/
  trans_nonneg : ∀ q r : Fin A.numStates, 0 ≤ (A.transEntry q.1 r.1).weight
  /-- All initial weights are nonnegative. -/
  init_nonneg : ∀ q : Fin A.numStates, 0 ≤ (A.initEntry q.1).weight
  /-- All final weights are nonnegative. -/
  final_nonneg : ∀ q : Fin A.numStates, 0 ≤ (A.finalEntry q.1).weight

/-- Convert a `RatLinEntry` to a `LinEntry ℕ` (casting nonnegative rational weight to `ℝ≥0`). -/
@[expose] noncomputable def entryToLin (e : RatLinEntry) : LinEntry ℕ :=
  ⟨Real.toNNReal (e.weight : ℝ), e.var⟩

/-- Convert a valid `RatLinAut` to a `FinLinAut ℕ`. -/
@[expose] noncomputable def toFinLinAut (A : RatLinAut) (hpos : 0 < A.numStates) : FinLinAut ℕ where
  numStates := A.numStates
  numStates_pos := hpos
  trans q r := entryToLin (A.transEntry q.1 r.1)
  init q := entryToLin (A.initEntry q.1)
  final q := entryToLin (A.finalEntry q.1)

theorem toFinLinAut_stripVars_trans (A : RatLinAut) (hpos : 0 < A.numStates)
    (q r : Fin (A.toFinLinAut hpos).numStates) :
    (A.toFinLinAut hpos).stripVars.trans q r =
      (Real.toNNReal ((A.transEntry q.1 r.1).weight : ℝ) : ℝ≥0∞) := rfl

theorem toFinLinAut_stripVars_init (A : RatLinAut) (hpos : 0 < A.numStates)
    (q : Fin (A.toFinLinAut hpos).numStates) :
    (A.toFinLinAut hpos).stripVars.init q =
      (Real.toNNReal ((A.initEntry q.1).weight : ℝ) : ℝ≥0∞) := rfl

theorem toFinLinAut_stripVars_final (A : RatLinAut) (hpos : 0 < A.numStates)
    (q : Fin (A.toFinLinAut hpos).numStates) :
    (A.toFinLinAut hpos).stripVars.final q =
      (Real.toNNReal ((A.finalEntry q.1).weight : ℝ) : ℝ≥0∞) := rfl

end RatLinAut

/-! ### Executable Polynomial-Time Mass Algorithm `computeMassRat` -/

/-- One forward reachability step on a Boolean state-indicator list of length `A.numStates`. -/
@[expose] def fwdReachStep (A : RatLinAut) (vec : List Bool) : List Bool :=
  (List.range A.numStates).map fun q =>
    vec.getD q false ||
      (List.range A.numStates).any fun p =>
        vec.getD p false && decide (0 < (A.transEntry p q).weight)

/-- Initial forward reachability indicator: states with `I_q > 0`. -/
@[expose] def fwdReachInit (A : RatLinAut) : List Bool :=
  (List.range A.numStates).map fun q => decide (0 < (A.initEntry q).weight)

/-- Forward reachability indicator after `A.numStates` steps. -/
@[expose] def fwdReach (A : RatLinAut) : List Bool :=
  (fwdReachStep A)^[A.numStates] (fwdReachInit A)

/-- One backward reachability step on a Boolean state-indicator list of length `A.numStates`. -/
@[expose] def bwdReachStep (A : RatLinAut) (vec : List Bool) : List Bool :=
  (List.range A.numStates).map fun p =>
    vec.getD p false ||
      (List.range A.numStates).any fun q =>
        vec.getD q false && decide (0 < (A.transEntry p q).weight)

/-- Initial backward reachability indicator: states with `F_q > 0`. -/
@[expose] def bwdReachInit (A : RatLinAut) : List Bool :=
  (List.range A.numStates).map fun q => decide (0 < (A.finalEntry q).weight)

/-- Backward reachability indicator after `A.numStates` steps. -/
@[expose] def bwdReach (A : RatLinAut) : List Bool :=
  (bwdReachStep A)^[A.numStates] (bwdReachInit A)

/-- Ordered list of active state indices in `0, …, A.numStates - 1`. -/
@[expose] def activeStateList (A : RatLinAut) : List ℕ :=
  let fwd := fwdReach A
  let bwd := bwdReach A
  (List.range A.numStates).filter fun q => fwd.getD q false && bwd.getD q false

/-- Augmented `(k + 1) × (k + 1)` rational linear system for computing total mass on active states:
`x₀ - ∑_{j} I_{act[j]} x_{j+1} = 0` and `(I_k - M_act) x = F_act`. -/
@[expose] def massLinearSystem (A : RatLinAut) : LinearSystemInput :=
  let act := activeStateList A
  let k := act.length
  let row0 : List ℚ := (1 : ℚ) :: act.map fun q => -((A.initEntry q).weight)
  let otherRows : List (List ℚ) :=
    (List.range k).map fun i =>
      (0 : ℚ) :: (List.range k).map fun j =>
        (if i = j then (1 : ℚ) else 0) - (A.transEntry (act.getD i 0) (act.getD j 0)).weight
  let mat : RatTable := ⟨k + 1, k + 1, row0 :: otherRows⟩
  let rhs : List ℚ := (0 : ℚ) :: act.map fun q => (A.finalEntry q).weight
  ⟨mat, rhs⟩

/-- Exact polynomial-time mass computation algorithm (`Lemma 1`, `thm:computeMass`):
returns `some q` (`q ≥ 0`) when the total mass is finite and equals `q`, and `none` when the total
mass is `∞`. -/
@[expose] def computeMassRat (A : RatLinAut) : Option ℚ :=
  match (ratSolve (massLinearSystem A)).solution with
  | none => none
  | some sol =>
    if sol.all (fun q => decide (0 ≤ q)) then
      some (sol.headD 0)
    else
      none

/-! ### Reachability and Correctness Proofs for `computeMassRat` -/

private theorem length_fwdReachInit (A : RatLinAut) :
    (fwdReachInit A).length = A.numStates := by
  simp [fwdReachInit]

private theorem length_fwdReachStep (A : RatLinAut) (vec : List Bool) :
    (fwdReachStep A vec).length = A.numStates := by
  simp [fwdReachStep]

private theorem length_fwdReach_iter (A : RatLinAut) (t : ℕ) :
    ((fwdReachStep A)^[t] (fwdReachInit A)).length = A.numStates := by
  induction t with
  | zero => exact length_fwdReachInit A
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact length_fwdReachStep A _

private theorem length_bwdReachInit (A : RatLinAut) :
    (bwdReachInit A).length = A.numStates := by
  simp [bwdReachInit]

private theorem length_bwdReachStep (A : RatLinAut) (vec : List Bool) :
    (bwdReachStep A vec).length = A.numStates := by
  simp [bwdReachStep]

private theorem length_bwdReach_iter (A : RatLinAut) (t : ℕ) :
    ((bwdReachStep A)^[t] (bwdReachInit A)).length = A.numStates := by
  induction t with
  | zero => exact length_bwdReachInit A
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact length_bwdReachStep A _

private theorem getD_map_range {α : Type*} {n : ℕ} (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem ratToENNReal_pos_iff {q : ℚ} :
    0 < ENNReal.ofReal (q : ℝ) ↔ 0 < q := by
  rw [ENNReal.ofReal_pos]
  exact_mod_cast Iff.rfl

private theorem fwdReach_iter_spec (A : RatLinAut) :
    let M : Matrix (Fin A.numStates) (Fin A.numStates) ℝ≥0∞ :=
      fun p q => ENNReal.ofReal ((A.transEntry p.1 q.1).weight : ℝ)
    let I : Fin A.numStates → ℝ≥0∞ :=
      fun q => ENNReal.ofReal ((A.initEntry q.1).weight : ℝ)
    ∀ (t : ℕ) (q : Fin A.numStates),
      ((fwdReachStep A)^[t] (fwdReachInit A)).getD q.1 false = true ↔
        ∃ s : Fin A.numStates, 0 < I s ∧ ∃ d ≤ t, 0 < (M ^ d) s q := by
  intro M I t
  induction t with
  | zero =>
    intro q
    simp only [Function.iterate_zero_apply, fwdReachInit]
    rw [getD_map_range _ false q.2]
    simp only [decide_eq_true_eq, Nat.le_zero]
    constructor
    · intro hq
      exact ⟨q, ratToENNReal_pos_iff.mpr hq, 0, rfl, by simp⟩
    · rintro ⟨s, hsI, d, rfl, hd⟩
      have hsq : s = q := by
        by_contra hne
        simp [hne] at hd
      subst hsq
      exact ratToENNReal_pos_iff.mp hsI
  | succ t ih =>
    intro q
    rw [Function.iterate_succ_apply', fwdReachStep, getD_map_range _ false q.2]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (hprev | ⟨p, hp, hp_reach, hstep⟩)
      · obtain ⟨s, hsI, d, hd_le, hd_pos⟩ := (ih q).mp hprev
        exact ⟨s, hsI, d, Nat.le_succ_of_le hd_le, hd_pos⟩
      · obtain ⟨s, hsI, d, hd_le, hd_pos⟩ := (ih ⟨p, hp⟩).mp hp_reach
        refine ⟨s, hsI, d + 1, Nat.succ_le_succ hd_le, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        have hm : 0 < M ⟨p, hp⟩ q := ratToENNReal_pos_iff.mpr hstep
        exact lt_of_lt_of_le (ENNReal.mul_pos hd_pos.ne' hm.ne')
          (Finset.single_le_sum (f := fun u => (M ^ d) s u * M u q)
            (fun _ _ => bot_le) (Finset.mem_univ (⟨p, hp⟩ : Fin A.numStates)))
    · rintro ⟨s, hsI, d, hd_le, hd_pos⟩
      by_cases hd : d ≤ t
      · exact Or.inl ((ih q).mpr ⟨s, hsI, d, hd, hd_pos⟩)
      · have hd_eq : d = t + 1 := by omega
        subst hd_eq
        rw [pow_succ, Matrix.mul_apply] at hd_pos
        have hex : ∃ u : Fin A.numStates, 0 < (M ^ t) s u * M u q := by
          by_contra hall
          push Not at hall
          have hzero : ∑ u : Fin A.numStates, (M ^ t) s u * M u q = 0 :=
            Finset.sum_eq_zero fun u _ => le_antisymm (hall u) bot_le
          exact hd_pos.ne' hzero
        rcases hex with ⟨u, hu⟩
        have hu1 : 0 < (M ^ t) s u := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hu.ne')
        have hu2 : 0 < M u q := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hu.ne')
        refine Or.inr ⟨u.1, u.2, (ih u).mpr ⟨s, hsI, t, le_rfl, hu1⟩, ?_⟩
        exact ratToENNReal_pos_iff.mp hu2

private theorem bwdReach_iter_spec (A : RatLinAut) :
    let M : Matrix (Fin A.numStates) (Fin A.numStates) ℝ≥0∞ :=
      fun p q => ENNReal.ofReal ((A.transEntry p.1 q.1).weight : ℝ)
    let F : Fin A.numStates → ℝ≥0∞ :=
      fun q => ENNReal.ofReal ((A.finalEntry q.1).weight : ℝ)
    ∀ (t : ℕ) (p : Fin A.numStates),
      ((bwdReachStep A)^[t] (bwdReachInit A)).getD p.1 false = true ↔
        ∃ r : Fin A.numStates, 0 < F r ∧ ∃ d ≤ t, 0 < (M ^ d) p r := by
  intro M F t
  induction t with
  | zero =>
    intro p
    simp only [Function.iterate_zero_apply, bwdReachInit]
    rw [getD_map_range _ false p.2]
    simp only [decide_eq_true_eq, Nat.le_zero]
    constructor
    · intro hp
      exact ⟨p, ratToENNReal_pos_iff.mpr hp, 0, rfl, by simp⟩
    · rintro ⟨r, hrF, d, rfl, hd⟩
      have hpr : p = r := by
        by_contra hne
        simp [hne] at hd
      subst hpr
      exact ratToENNReal_pos_iff.mp hrF
  | succ t ih =>
    intro p
    rw [Function.iterate_succ_apply', bwdReachStep, getD_map_range _ false p.2]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (hprev | ⟨q, hq, hq_reach, hstep⟩)
      · obtain ⟨r, hrF, d, hd_le, hd_pos⟩ := (ih p).mp hprev
        exact ⟨r, hrF, d, Nat.le_succ_of_le hd_le, hd_pos⟩
      · obtain ⟨r, hrF, d, hd_le, hd_pos⟩ := (ih ⟨q, hq⟩).mp hq_reach
        refine ⟨r, hrF, d + 1, Nat.succ_le_succ hd_le, ?_⟩
        rw [pow_succ', Matrix.mul_apply]
        have hm : 0 < M p ⟨q, hq⟩ := ratToENNReal_pos_iff.mpr hstep
        exact lt_of_lt_of_le (ENNReal.mul_pos hm.ne' hd_pos.ne')
          (Finset.single_le_sum (f := fun u => M p u * (M ^ d) u r)
            (fun _ _ => bot_le) (Finset.mem_univ (⟨q, hq⟩ : Fin A.numStates)))
    · rintro ⟨r, hrF, d, hd_le, hd_pos⟩
      by_cases hd : d ≤ t
      · exact Or.inl ((ih p).mpr ⟨r, hrF, d, hd, hd_pos⟩)
      · have hd_eq : d = t + 1 := by omega
        subst hd_eq
        rw [pow_succ', Matrix.mul_apply] at hd_pos
        have hex : ∃ u : Fin A.numStates, 0 < M p u * (M ^ t) u r := by
          by_contra hall
          push Not at hall
          have hzero : ∑ u : Fin A.numStates, M p u * (M ^ t) u r = 0 :=
            Finset.sum_eq_zero fun u _ => le_antisymm (hall u) bot_le
          exact hd_pos.ne' hzero
        rcases hex with ⟨u, hu⟩
        have hu1 : 0 < M p u := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hu.ne')
        have hu2 : 0 < (M ^ t) u r := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hu.ne')
        refine Or.inr ⟨u.1, u.2, (ih u).mpr ⟨r, hrF, t, le_rfl, hu2⟩, ?_⟩
        exact ratToENNReal_pos_iff.mp hu1

private theorem mem_activeStateList_iff (A : RatLinAut) (q : Fin A.numStates) :
    let M : Matrix (Fin A.numStates) (Fin A.numStates) ℝ≥0∞ :=
      fun p r => ENNReal.ofReal ((A.transEntry p.1 r.1).weight : ℝ)
    let I : Fin A.numStates → ℝ≥0∞ :=
      fun p => ENNReal.ofReal ((A.initEntry p.1).weight : ℝ)
    let F : Fin A.numStates → ℝ≥0∞ :=
      fun p => ENNReal.ofReal ((A.finalEntry p.1).weight : ℝ)
    q.1 ∈ activeStateList A ↔ ActiveState I M F q := by
  intro M I F
  simp only [activeStateList, List.mem_filter, List.mem_range, q.2, true_and, Bool.and_eq_true]
  rw [fwdReach, fwdReach_iter_spec A, bwdReach, bwdReach_iter_spec A]
  constructor
  · rintro ⟨⟨s, hsI, d1, _, hd1⟩, ⟨t, htF, d2, _, hd2⟩⟩
    exact ⟨⟨s, hsI, d1, hd1⟩, ⟨t, htF, d2, hd2⟩⟩
  · rintro ⟨⟨s, hsI, d1, hd1⟩, ⟨t, htF, d2, hd2⟩⟩
    obtain ⟨d1', hd1'_lt, hd1'_pos⟩ := exists_pos_pow_lt_card M ⟨d1, hd1⟩
    obtain ⟨d2', hd2'_lt, hd2'_pos⟩ := exists_pos_pow_lt_card M ⟨d2, hd2⟩
    simp only [Fintype.card_fin] at hd1'_lt hd2'_lt
    exact ⟨⟨s, hsI, d1', le_of_lt hd1'_lt, hd1'_pos⟩, ⟨t, htF, d2', le_of_lt hd2'_lt, hd2'_pos⟩⟩

private theorem activeStateList_nodup (A : RatLinAut) :
    (activeStateList A).Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem activeStateList_lt (A : RatLinAut) {q : ℕ} (hq : q ∈ activeStateList A) :
    q < A.numStates :=
  List.mem_range.mp (List.mem_of_mem_filter hq)

/-- Lemma 1 (`thm:computeMass`, `main.tex:644-659`), correctness: for every valid rational
`ℝ₊V`-automaton `A`, `computeMassRat A` returns the exact total mass `∑_{σ} ‖𝒜‖(σ) ∈ ℝ₊^∞`. -/
theorem computeMassRat_correct (A : RatLinAut) (hvalid : A.Valid) :
    optionRatToENNReal (computeMassRat A) = (A.toFinLinAut hvalid.numStates_pos).mass := by
  -- Step 1: Identify `(A.toFinLinAut _).mass` with the `ℝ≥0∞` matrix behavior of stripped weights.
  rw [FinLinAut.mass_behavior_eq_stripVars, WeightedAutomaton.behavior_eq_sum]
  let n := A.numStates
  let M : Matrix (Fin n) (Fin n) ℝ≥0∞ :=
    fun p r => ENNReal.ofReal ((A.transEntry p.1 r.1).weight : ℝ)
  let I : Fin n → ℝ≥0∞ := fun p => ENNReal.ofReal ((A.initEntry p.1).weight : ℝ)
  let F : Fin n → ℝ≥0∞ := fun p => ENNReal.ofReal ((A.finalEntry p.1).weight : ℝ)
  have hstrip_eq :
      (∑ q : Fin n, ∑ r : Fin n,
        (A.toFinLinAut hvalid.numStates_pos).stripVars.init q *
          matStar (A.toFinLinAut hvalid.numStates_pos).stripVars.trans q r *
          (A.toFinLinAut hvalid.numStates_pos).stripVars.final r) =
      ∑ q : Fin n, ∑ r : Fin n, I q * matStar M q r * F r := by
    have hM_eq : (A.toFinLinAut hvalid.numStates_pos).stripVars.trans = M := by
      ext p r; rfl
    have hI_eq : (A.toFinLinAut hvalid.numStates_pos).stripVars.init = I := by
      funext p; rfl
    have hF_eq : (A.toFinLinAut hvalid.numStates_pos).stripVars.final = F := by
      funext p; rfl
    rw [hM_eq, hI_eq, hF_eq]
    rfl
  change optionRatToENNReal (computeMassRat A) =
    ∑ q : Fin n, ∑ r : Fin n,
      (A.toFinLinAut hvalid.numStates_pos).stripVars.init q *
        matStar (A.toFinLinAut hvalid.numStates_pos).stripVars.trans q r *
        (A.toFinLinAut hvalid.numStates_pos).stripVars.final r
  rw [hstrip_eq]
  -- Step 2: Reindex the active subtype `{q : Fin n // q.1 ∈ activeStateList A}` to `Fin k`.
  let act := activeStateList A
  let k := act.length
  let idxFin : Fin k → Fin n := fun i => ⟨act[i.1], activeStateList_lt A (List.getElem_mem i.2)⟩
  let P : Fin n → Prop := fun q => q.1 ∈ act
  have hP : ∀ q : Fin n, P q ↔ ActiveState I M F q := mem_activeStateList_iff A
  have htrim := sum_matStar_eq_active I M F hP
  rw [htrim]
  let eAct : Fin k ≃ {q : Fin n // P q} :=
    { toFun := fun i => ⟨idxFin i, List.getElem_mem i.2⟩
      invFun := fun q =>
        ⟨act.idxOf q.1.1, List.idxOf_lt_length_iff.mpr q.2⟩
      left_inv := fun i => by
        ext
        exact List.Nodup.idxOf_getElem (activeStateList_nodup A) i.1 i.2
      right_inv := fun q => by
        ext
        exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr q.2) }
  let Iq : Fin k → ℚ := fun i => (A.initEntry (idxFin i).1).weight
  let Fq : Fin k → ℚ := fun i => (A.finalEntry (idxFin i).1).weight
  let Mq : Matrix (Fin k) (Fin k) ℚ := fun i j => (A.transEntry (idxFin i).1 (idxFin j).1).weight
  have hI_nn : ∀ i, 0 ≤ Iq i := fun i => hvalid.init_nonneg (idxFin i)
  have hF_nn : ∀ i, 0 ≤ Fq i := fun i => hvalid.final_nonneg (idxFin i)
  have hM_nn : ∀ i j, 0 ≤ Mq i j := fun i j => hvalid.trans_nonneg (idxFin i) (idxFin j)
  let Msub : Matrix {q : Fin n // P q} {q : Fin n // P q} ℝ≥0∞ := fun u v => M u.1 v.1
  have hpow_reindex : ∀ (d : ℕ) (i j : Fin k),
      (ratMatToENNReal Mq ^ d) i j = (Msub ^ d) (eAct i) (eAct j) := by
    intro d
    induction d with
    | zero =>
      intro i j
      by_cases h : i = j
      · subst h; simp
      · have hne : eAct i ≠ eAct j := fun heq => h (eAct.injective heq)
        simp [h, hne]
    | succ d ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      rw [← Equiv.sum_comp eAct]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih i u]
      rfl
  have hmass_reindex :
      (∑ q : {q : Fin n // P q}, ∑ r : {q : Fin n // P q}, I q.1 * matStar Msub q r * F r.1) =
      ∑ i : Fin k, ∑ j : Fin k,
        ratVecToENNReal Iq i * matStar (ratMatToENNReal Mq) i j * ratVecToENNReal Fq j := by
    rw [← Equiv.sum_comp eAct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp eAct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hst : matStar Msub (eAct i) (eAct j) = matStar (ratMatToENNReal Mq) i j := by
      simp only [matStar_apply, natInfSum_ennreal]
      congr 1; funext d
      exact (hpow_reindex d i j).symm
    rw [hst]
    rfl
  rw [hmass_reindex]
  -- Step 3: Every state of `Fin k` is active in `(Iq, Mq, Fq)`.
  have hact_k : ∀ i : Fin k,
      ActiveState (ratVecToENNReal Iq) (ratMatToENNReal Mq) (ratVecToENNReal Fq) i := by
    intro i
    have hi_act := (hP (idxFin i)).mp (eAct i).2
    constructor
    · rcases hi_act.1 with ⟨s, hsI, d, hd⟩
      have hsP : P s := (hP s).mpr ⟨⟨s, hsI, 0, by simp⟩, by
        rcases hi_act.2 with ⟨t, htF, d2, hd2⟩
        refine ⟨t, htF, d + d2, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (ENNReal.mul_pos hd.ne' hd2.ne')
          (Finset.single_le_sum (f := fun u => (M ^ d) s u * (M ^ d2) u t)
            (fun _ _ => bot_le) (Finset.mem_univ (idxFin i)))⟩
      let s' : Fin k := eAct.symm ⟨s, hsP⟩
      have hs'_eq : eAct s' = ⟨s, hsP⟩ := eAct.apply_symm_apply ⟨s, hsP⟩
      refine ⟨s', ?_, d, ?_⟩
      · have hs1 : idxFin s' = s := congrArg Subtype.val hs'_eq
        change 0 < ENNReal.ofReal ((A.initEntry (idxFin s').1).weight : ℝ)
        rw [hs1]
        exact hsI
      · rw [hpow_reindex, hs'_eq, ← pow_eq_active_submatrix_pow I M F hP d ⟨s, hsP⟩ (eAct i)]
        exact hd
    · rcases hi_act.2 with ⟨t, htF, d, hd⟩
      have htP : P t := (hP t).mpr ⟨by
        rcases hi_act.1 with ⟨s, hsI, d1, hd1⟩
        refine ⟨s, hsI, d1 + d, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (ENNReal.mul_pos hd1.ne' hd.ne')
          (Finset.single_le_sum (f := fun u => (M ^ d1) s u * (M ^ d) u t)
            (fun _ _ => bot_le) (Finset.mem_univ (idxFin i))),
        ⟨t, htF, 0, by simp⟩⟩
      let t' : Fin k := eAct.symm ⟨t, htP⟩
      have ht'_eq : eAct t' = ⟨t, htP⟩ := eAct.apply_symm_apply ⟨t, htP⟩
      refine ⟨t', ?_, d, ?_⟩
      · have ht1 : idxFin t' = t := congrArg Subtype.val ht'_eq
        change 0 < ENNReal.ofReal ((A.finalEntry (idxFin t').1).weight : ℝ)
        rw [ht1]
        exact htF
      · rw [hpow_reindex, ht'_eq, ← pow_eq_active_submatrix_pow I M F hP d (eAct i) ⟨t, htP⟩]
        exact hd
  -- Step 4: Characterize the augmented linear system `massLinearSystem A`.
  let sys := massLinearSystem A
  have hsys_rows : sys.matrix.numRows = k + 1 := rfl
  have hsys_cols : sys.matrix.numCols = k + 1 := rfl
  let Aaug : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := sys.matrix.toMatrix
  let baug : Fin (k + 1) → ℚ := fun i => sys.rhs.getD i.1 0
  have hmat_entry : ∀ i j : Fin (k + 1),
      Aaug i j =
        Fin.cases
          (Fin.cases (1 : ℚ) (fun j' => -(Iq j')) j)
          (fun i' => Fin.cases (0 : ℚ) (fun j' => (1 - Mq) i' j') j) i := by
    intro i j
    simp only [Aaug, Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry, sys, massLinearSystem]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
          Fin.cases_zero, Fin.cases_succ]
        rw [List.getD_eq_getElem _ _ (by simp [k, act, j'.2]), List.getElem_map]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.val_succ, Fin.val_zero, List.getD_cons_succ, Fin.cases_succ, Fin.cases_zero]
        rw [getD_map_range _ [] i'.2]
        simp
      · simp only [Fin.val_succ, List.getD_cons_succ, Fin.cases_succ]
        rw [getD_map_range _ [] i'.2, List.getD_cons_succ,
          getD_map_range _ 0 j'.2, List.getD_eq_getElem _ _ i'.2,
          List.getD_eq_getElem _ _ j'.2]
        rw [Matrix.sub_apply, Matrix.one_apply]
        by_cases hij : i' = j'
        · subst hij; simp [Mq, idxFin, act]
        · have hval : i'.1 ≠ j'.1 := fun h => hij (Fin.ext h)
          simp [hij, hval, Mq, idxFin, act]
  have hrhs_entry : ∀ i : Fin (k + 1), baug i = Fin.cases (0 : ℚ) Fq i := by
    intro i
    simp only [baug, sys, massLinearSystem]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp
    · simp only [Fin.val_succ, List.getD_cons_succ, Fin.cases_succ]
      rw [List.getD_eq_getElem _ _ (by simp [k, act, i'.2]), List.getElem_map]
  have haug_iff : ∀ v : Fin (k + 1) → ℚ,
      Aaug *ᵥ v = baug ↔
        v 0 = Iq ⬝ᵥ (fun j : Fin k => v j.succ) ∧
        (1 - Mq) *ᵥ (fun j : Fin k => v j.succ) = Fq := by
    intro v
    constructor
    · intro h
      have h0 := congrFun h 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0
      simp only [hmat_entry, hrhs_entry, Fin.cases_zero, Fin.cases_succ, one_mul, neg_mul,
        Finset.sum_neg_distrib] at h0
      refine ⟨by linarith [show ∑ j : Fin k, Iq j * v j.succ = Iq ⬝ᵥ (fun j => v j.succ) from rfl],
        ?_⟩
      ext i'
      have hi := congrFun h i'.succ
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hi
      simp only [hmat_entry, hrhs_entry, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add] at hi
      exact hi
    · rintro ⟨hv0, hrest⟩
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [hmat_entry, hrhs_entry, Fin.cases_zero, Fin.cases_succ, one_mul, neg_mul,
          Finset.sum_neg_distrib]
        linarith [hv0, show ∑ j : Fin k, Iq j * v j.succ = Iq ⬝ᵥ (fun j => v j.succ) from rfl]
      · simp only [hmat_entry, hrhs_entry, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
        exact congrFun hrest i'
  -- Step 5: Connect `ratSolve sys` with `active_rat_mass_characterization`.
  have hsolve := ratSolve_spec sys
  have hchar := active_rat_mass_characterization Iq Fq Mq hI_nn hF_nn hM_nn hact_k
  set mass : ℝ≥0∞ :=
    ∑ i : Fin k, ∑ j : Fin k,
      ratVecToENNReal Iq i * matStar (ratMatToENNReal Mq) i j * ratVecToENNReal Fq j
  unfold computeMassRat
  change optionRatToENNReal
      (match (ratSolve sys).solution with
        | none => none
        | some sol => if sol.all (fun q => decide (0 ≤ q)) then some (sol.headD 0) else none) =
    mass
  rcases hres : (ratSolve sys).solution with _ | sol
  · simp only [optionRatToENNReal]
    by_contra hne_top
    have hfin : mass < ⊤ := lt_top_iff_ne_top.mpr (Ne.symm hne_top)
    obtain ⟨_, x, ⟨hx_sol, _, _, _⟩, _⟩ := hchar.1 hfin
    let v : Fin (k + 1) → ℚ := Fin.cases (Iq ⬝ᵥ x) x
    have hv_sol : Aaug *ᵥ v = baug := (haug_iff v).mpr ⟨rfl, hx_sol⟩
    exact (hsolve.2.mp hres) ⟨v, hv_sol⟩
  · obtain ⟨hlen, hsol_eq⟩ := hsolve.1 sol hres
    let v : Fin (k + 1) → ℚ := fun i => sol.getD i.1 0
    have ⟨hv0, hv_rest⟩ := (haug_iff v).mp hsol_eq
    have hhead : sol.headD 0 = v 0 := by
      cases sol with
      | nil => simp [hsys_cols] at hlen
      | cons a tl => rfl
    by_cases hall : sol.all (fun q => decide (0 ≤ q)) = true
    · simp only [hall, ite_true, optionRatToENNReal, hhead, hv0]
      have hv_nn : ∀ j : Fin k, 0 ≤ v j.succ := by
        intro j
        have hlt : j.succ.1 < sol.length := by rw [hlen, hsys_cols]; exact j.succ.2
        have hmem : sol[j.succ.1] ∈ sol := List.getElem_mem hlt
        have hdec := (List.all_eq_true.mp hall) _ hmem
        simp only [decide_eq_true_eq] at hdec
        simpa only [v, List.getD_eq_getElem _ _ hlt] using hdec
      exact (hchar.2 (fun j => v j.succ) hv_nn hv_rest).2
    · simp only [hall, Bool.false_eq_true, ite_false, optionRatToENNReal]
      by_contra hne_top
      have hfin : mass < ⊤ := lt_top_iff_ne_top.mpr (Ne.symm hne_top)
      obtain ⟨hunit, x, ⟨hx_sol, hx_nn, _, _⟩, _⟩ := hchar.1 hfin
      have hv_eq_x : (fun j : Fin k => v j.succ) = x := by
        have huniq_mat : ∀ (B : Matrix (Fin k) (Fin k) ℚ), IsUnit B →
            ∀ (a b : Fin k → ℚ), B *ᵥ a = B *ᵥ b → a = b := by
          intro B hB a b hab
          have hdet : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
          have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
          calc a = (1 : Matrix (Fin k) (Fin k) ℚ) *ᵥ a := (Matrix.one_mulVec a).symm
            _ = (B⁻¹ * B) *ᵥ a := by rw [hinv]
            _ = B⁻¹ *ᵥ (B *ᵥ a) := (Matrix.mulVec_mulVec a B⁻¹ B).symm
            _ = B⁻¹ *ᵥ (B *ᵥ b) := by rw [hab]
            _ = (B⁻¹ * B) *ᵥ b := Matrix.mulVec_mulVec b B⁻¹ B
            _ = b := by rw [hinv, Matrix.one_mulVec]
        exact huniq_mat (1 - Mq) hunit _ _ (hv_rest.trans hx_sol.symm)
      have hlen' : sol.length = k + 1 := hlen.trans hsys_cols
      apply hall
      rw [List.all_eq_true]
      intro q hq
      obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hq
      have hidx_k : idx < k + 1 := hlen' ▸ hidx_lt
      have hget : sol[idx] = v ⟨idx, hidx_k⟩ := by
        simp only [v, List.getD_eq_getElem _ _ hidx_lt]
      rw [hget, decide_eq_true_eq]
      refine Fin.cases ?_ (fun j => ?_) (⟨idx, hidx_k⟩ : Fin (k + 1))
      · rw [hv0, hv_eq_x]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hI_nn j) (hx_nn j)
      · rw [congrFun hv_eq_x j]
        exact hx_nn j

/-! ### Polynomial-Time Computability Certificate (`Turing.MultiTapeTM.ComputableInPolyTime`) -/

open scoped RatLinEntry RatLinAut RatTable LinearSystemInput LinearSolveResult

private theorem numStates_le_length_enc (A : RatLinAut) :
    A.numStates ≤ (RatLinAut.enc A).length := by
  have h := RatLinAut.enc_numStates_length_le A
  simpa only [encUnary_apply, List.length_replicate] using h

private theorem transEntry_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → RatLinAut} {q r : α → ℕ}
    (hA : ComputableInPolyTime A encIn RatLinAut.enc)
    (hq : ComputableInPolyTime q encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => (A x).transEntry (q x) (r x)) encIn RatLinEntry.enc := by
  unfold RatLinAut.transEntry
  fun_prop

private theorem initEntry_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → RatLinAut} {q : α → ℕ}
    (hA : ComputableInPolyTime A encIn RatLinAut.enc)
    (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => (A x).initEntry (q x)) encIn RatLinEntry.enc := by
  unfold RatLinAut.initEntry
  fun_prop

private theorem finalEntry_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → RatLinAut} {q : α → ℕ}
    (hA : ComputableInPolyTime A encIn RatLinAut.enc)
    (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => (A x).finalEntry (q x)) encIn RatLinEntry.enc := by
  unfold RatLinAut.finalEntry
  fun_prop

attribute [local fun_prop] transEntry_poly initEntry_poly finalEntry_poly

private theorem fwdReachInit_poly :
    ComputableInPolyTime fwdReachInit RatLinAut.enc (encList encBool) := by
  unfold fwdReachInit
  exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)

private theorem fwdReachStep_poly :
    ComputableInPolyTime (fun p : RatLinAut × List Bool => fwdReachStep p.1 p.2)
      (encPair RatLinAut.enc (encList encBool)) (encList encBool) := by
  unfold fwdReachStep
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  have hany : ComputableInPolyTime
      (fun x : (RatLinAut × List Bool) × ℕ =>
        (List.range x.1.1.numStates).any fun p =>
          x.1.2.getD p false && decide (0 < (x.1.1.transEntry p x.2).weight))
      (encPair (encPair RatLinAut.enc (encList encBool)) encUnary) encBool :=
    anyWithInput (unary_range' (by fun_prop)) (by fun_prop)
  fun_prop

private theorem fwdReach_poly :
    ComputableInPolyTime fwdReach RatLinAut.enc (encList encBool) := by
  unfold fwdReach
  refine ComputableInPolyTime.iterateWith (encPar := RatLinAut.enc) (encState := encList encBool)
    (par := id) (count := RatLinAut.numStates) (init := fwdReachInit) (step := fwdReachStep)
    id' (by fun_prop) fwdReachInit_poly fwdReachStep_poly
    (bound := fun A => 3 * (RatLinAut.enc A).length)
    (PolyBounded.of_forall_le 3 1 fun A => by
      have := Nat.le_succ (RatLinAut.enc A).length
      simp only [pow_one]
      omega)
    (fun A i _ => ?_)
  have hlen : ((fwdReachStep A)^[i] (fwdReachInit A)).length = A.numStates :=
    length_fwdReach_iter A i
  calc (encList encBool ((fwdReachStep A)^[i] (fwdReachInit A))).length
      ≤ ((fwdReachStep A)^[i] (fwdReachInit A)).length * (2 * 1 + 1) :=
        length_encList_le encBool _ (fun b _ => by simp)
    _ = 3 * A.numStates := by rw [hlen]; omega
    _ ≤ 3 * (RatLinAut.enc A).length := Nat.mul_le_mul_left 3 (numStates_le_length_enc A)

private theorem bwdReachInit_poly :
    ComputableInPolyTime bwdReachInit RatLinAut.enc (encList encBool) := by
  unfold bwdReachInit
  exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)

private theorem bwdReachStep_poly :
    ComputableInPolyTime (fun p : RatLinAut × List Bool => bwdReachStep p.1 p.2)
      (encPair RatLinAut.enc (encList encBool)) (encList encBool) := by
  unfold bwdReachStep
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  have hany : ComputableInPolyTime
      (fun x : (RatLinAut × List Bool) × ℕ =>
        (List.range x.1.1.numStates).any fun q =>
          x.1.2.getD q false && decide (0 < (x.1.1.transEntry x.2 q).weight))
      (encPair (encPair RatLinAut.enc (encList encBool)) encUnary) encBool :=
    anyWithInput (unary_range' (by fun_prop)) (by fun_prop)
  fun_prop

private theorem bwdReach_poly :
    ComputableInPolyTime bwdReach RatLinAut.enc (encList encBool) := by
  unfold bwdReach
  refine ComputableInPolyTime.iterateWith (encPar := RatLinAut.enc) (encState := encList encBool)
    (par := id) (count := RatLinAut.numStates) (init := bwdReachInit) (step := bwdReachStep)
    id' (by fun_prop) bwdReachInit_poly bwdReachStep_poly
    (bound := fun A => 3 * (RatLinAut.enc A).length)
    (PolyBounded.of_forall_le 3 1 fun A => by
      have := Nat.le_succ (RatLinAut.enc A).length
      simp only [pow_one]
      omega)
    (fun A i _ => ?_)
  have hlen : ((bwdReachStep A)^[i] (bwdReachInit A)).length = A.numStates :=
    length_bwdReach_iter A i
  calc (encList encBool ((bwdReachStep A)^[i] (bwdReachInit A))).length
      ≤ ((bwdReachStep A)^[i] (bwdReachInit A)).length * (2 * 1 + 1) :=
        length_encList_le encBool _ (fun b _ => by simp)
    _ = 3 * A.numStates := by rw [hlen]; omega
    _ ≤ 3 * (RatLinAut.enc A).length := Nat.mul_le_mul_left 3 (numStates_le_length_enc A)

attribute [local fun_prop] fwdReach_poly bwdReach_poly

private theorem activeStateList_poly :
    ComputableInPolyTime activeStateList RatLinAut.enc (encList encUnary) := by
  unfold activeStateList
  exact filterWithInput (unary_range' (by fun_prop)) (by fun_prop)

attribute [local fun_prop] activeStateList_poly

private theorem massLinearSystem_poly :
    ComputableInPolyTime massLinearSystem RatLinAut.enc LinearSystemInput.enc := by
  let row0Of : RatLinAut → List ℚ := fun A =>
    (1 : ℚ) :: (activeStateList A).map fun q => -((A.initEntry q).weight)
  let otherOf : RatLinAut → List (List ℚ) := fun A =>
    (List.range (activeStateList A).length).map fun i =>
      (0 : ℚ) :: (List.range (activeStateList A).length).map fun j =>
        (if i = j then (1 : ℚ) else 0) -
          (A.transEntry ((activeStateList A).getD i 0) ((activeStateList A).getD j 0)).weight
  let rhsOf : RatLinAut → List ℚ := fun A =>
    (0 : ℚ) :: (activeStateList A).map fun q => (A.finalEntry q).weight
  have heq : massLinearSystem = fun A =>
      LinearSystemInput.mk
        ⟨(activeStateList A).length + 1, (activeStateList A).length + 1, row0Of A :: otherOf A⟩
        (rhsOf A) := by
    funext A; rfl
  rw [heq]
  have hrow0 : ComputableInPolyTime row0Of RatLinAut.enc (encList encRat) := by
    have htail : ComputableInPolyTime
        (fun A : RatLinAut => (activeStateList A).map fun q => -((A.initEntry q).weight))
        RatLinAut.enc (encList encRat) :=
      mapWithInput (by fun_prop) (by fun_prop)
    fun_prop
  have hother : ComputableInPolyTime otherOf RatLinAut.enc (encList (encList encRat)) := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    have hinner : ComputableInPolyTime
        (fun p : RatLinAut × ℕ =>
          (List.range (activeStateList p.1).length).map fun j =>
            (if p.2 = j then (1 : ℚ) else 0) -
              (p.1.transEntry ((activeStateList p.1).getD p.2 0)
                ((activeStateList p.1).getD j 0)).weight)
        (encPair RatLinAut.enc encUnary) (encList encRat) :=
      mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
    fun_prop
  have hrhs : ComputableInPolyTime rhsOf RatLinAut.enc (encList encRat) := by
    have htail : ComputableInPolyTime
        (fun A : RatLinAut => (activeStateList A).map fun q => (A.finalEntry q).weight)
        RatLinAut.enc (encList encRat) :=
      mapWithInput (by fun_prop) (by fun_prop)
    fun_prop
  fun_prop

attribute [local fun_prop] massLinearSystem_poly

/-- Lemma 1 (`thm:computeMass`, `main.tex:644-659`), polynomial-time complexity:
`computeMassRat` is computable in polynomial time on a multi-tape Turing machine. -/
theorem computeMassRat_computableInPolyTime :
    ComputableInPolyTime computeMassRat RatLinAut.enc (encOption encRat) := by
  unfold computeMassRat
  option_match_to_elim
  refine ComputableInPolyTime.optionElimWithInput (by fun_prop) (by fun_prop) ?_
  have hall : ComputableInPolyTime
      (fun p : RatLinAut × List ℚ => p.2.all fun q => decide (0 ≤ q))
      (encPair RatLinAut.enc (encList encRat)) encBool :=
    allWithInput (by fun_prop) (by fun_prop)
  exact hall.ite (by fun_prop) (by fun_prop)

end Papers.arxiv_2509_15074
