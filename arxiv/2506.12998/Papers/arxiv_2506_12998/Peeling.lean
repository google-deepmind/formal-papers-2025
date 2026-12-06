module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12998.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peeling Approximation Algorithms for SWAMP (Section 5.1)

Formalizes Section 5.1 of `arXiv:2506.12998`, including Algorithm 1 (`algo:peeling`),
Lemma `lem:intermed`, Theorem `thr:peel`, and Theorem `thm:max_se` (`PeelZero` and `PeelMax`).

## Main definitions

* `Papers.arxiv_2506_12998.SwampHypergraph.IsValidPeelBound`: admissibility conditions
  `0 ≤ s_e(i) ≤ r_e(i)` and `r_e(i) - s_e(i - 1) ≤ r_e(i + 1) - s_e(i)` from Theorem `thr:peel`.
* `Papers.arxiv_2506_12998.SwampHypergraph.peelPriority`: vertex peeling priority
  `∑_{e ∋ u} w(e) (r_e(|e ∩ X|) - s_e(|e ∩ X| - 1))` (Algorithm 1, line 3).
* `Papers.arxiv_2506_12998.SwampHypergraph.peelingLoop`, `peelingRun`: Algorithm 1
  (`algo:peeling`).
* `Papers.arxiv_2506_12998.SwampHypergraph.peelZero`, `peelMax`: the extremal lower and upper
  admissible bound functions `b_e(i) = 0` and
  `u_e(i) = r_e(i + 1) - max_{0 ≤ j ≤ i} (r_e(j + 1) - r_e(j))` (Theorem `thm:max_se`).

## Main results

* `Papers.arxiv_2506_12998.SwampHypergraph.density_le_marginal_of_isOptimal`:
  Lemma `lem:intermed`.
* `Papers.arxiv_2506_12998.SwampHypergraph.peelingLoop_isApprox`, `peelingRun_isApprox`:
  Theorem `thr:peel` — Algorithm 1 yields a `1 / k`-approximation for SWAMP.
* `Papers.arxiv_2506_12998.SwampHypergraph.isValidPeelBound_peelZero`,
  `isValidPeelBound_peelMax`, `peelZero_le_and_le_peelMax`, `peelMax_eq_reward_of_convex`:
  Theorem `thm:max_se`.
-/

public section

namespace Papers.arxiv_2506_12998

namespace SwampHypergraph

variable {V E : Type*}

/-! ### Lemma `lem:intermed`: marginal density bound at an optimal solution -/

/-- **Lemma `lem:intermed`** (`main.tex:409–429`): if `O` is an optimal solution to SWAMP,
then for every vertex `o ∈ O`,
`Γ(O) ≤ ∑_{e ∋ o} w(e) (r_e(|e ∩ O|) - r_e(|e ∩ O| - 1))`. -/
theorem density_le_marginal_of_isOptimal [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {O : Finset V} (hO : H.IsOptimal O) {o : V} (ho : o ∈ O) :
    H.density O ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ o ∈ H.edge e),
      H.weight e * (H.reward e (H.edge e ∩ O).card - H.reward e ((H.edge e ∩ O).card - 1)) := by
  rw [← H.score_sub_erase O o ho]
  have hOcard : 1 ≤ O.card := Finset.card_pos.mpr hO.nonempty
  rcases eq_or_lt_of_le hOcard with h1 | hgt1
  · have hOeq : O = {o} := Finset.card_eq_one.mp h1.symm |>.elim fun x hx ↦ by
      have : o = x := Finset.mem_singleton.mp (hx ▸ ho)
      exact this ▸ hx
    rw [hOeq, Finset.erase_singleton, H.density_singleton, H.score_empty, sub_zero]
  · have hne : (O.erase o).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hcard : (O.erase o).card = 0 := by simp [hempty]
      rw [Finset.card_erase_of_mem ho] at hcard
      omega
    have hopt := hO.le_density (O.erase o) hne
    rw [H.density_eq_div, H.density_eq_div, Finset.card_erase_of_mem ho] at hopt
    have hOpos : (0 : ℝ) < (O.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hOsubpos : (0 : ℝ) < ((O.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((O.card - 1 : ℕ) : ℝ) = (O.card : ℝ) - 1 := by
      rw [Nat.cast_sub hOcard, Nat.cast_one]
    rw [div_le_div_iff₀ hOsubpos hOpos, hcast] at hopt
    rw [H.density_eq_div, div_le_iff₀ hOpos]
    nlinarith

/-! ### Admissible bound functions and Algorithm 1 (`algo:peeling`) -/

/-- Admissibility conditions for the bound family `{s_e}` in Theorem `thr:peel` (`main.tex:404`):
for every edge `e ∈ E`, `0 ≤ s_e(i) ≤ r_e(i)` for `0 ≤ i < |e|` and
`r_e(i) - s_e(i - 1) ≤ r_e(i + 1) - s_e(i)` for `1 ≤ i < |e|`. -/
structure IsValidPeelBound (H : SwampHypergraph V E) (s : E → ℕ → ℝ) : Prop where
  /-- Pointwise bounds `0 ≤ s_e(i) ≤ r_e(i)` for `0 ≤ i < |e|`. -/
  bounds : ∀ e : E, ∀ i, i < (H.edge e).card → 0 ≤ s e i ∧ s e i ≤ H.reward e i
  /-- Monotonicity of shifted differences `r_e(i) - s_e(i - 1) ≤ r_e(i + 1) - s_e(i)`. -/
  diff_le : ∀ e : E, ∀ i, 1 ≤ i → i < (H.edge e).card →
    H.reward e i - s e (i - 1) ≤ H.reward e (i + 1) - s e i

/-- Under `IsValidPeelBound`, the shifted difference `i ↦ r_e(i) - s_e(i - 1)` is monotone
nondecreasing on `{1, ..., |e|}`. -/
theorem IsValidPeelBound.diff_mono {H : SwampHypergraph V E} {s : E → ℕ → ℝ}
    (hs : H.IsValidPeelBound s) (e : E) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (H.edge e).card) :
    H.reward e a - s e (a - 1) ≤ H.reward e b - s e (b - 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb1 : 1 ≤ b := ha.trans hab'
      calc H.reward e a - s e (a - 1)
          ≤ H.reward e b - s e (b - 1) := ih hab' (by omega)
        _ ≤ H.reward e (b + 1) - s e b := hs.diff_le e b hb1 (by omega)

/-- Vertex peeling priority `∑_{e ∋ u} w(e) (r_e(|e ∩ X|) - s_e(|e ∩ X| - 1))`
(Algorithm 1, line 3). -/
def peelPriority [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (s : E → ℕ → ℝ) (X : Finset V) (u : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ u ∈ H.edge e),
    H.weight e * (H.reward e (H.edge e ∩ X).card - s e ((H.edge e ∩ X).card - 1))

/-- Canonical minimum-priority vertex selector for Algorithm 1. -/
noncomputable def chooseMinPeel [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (s : E → ℕ → ℝ) (X : Finset V) (hX : X.Nonempty) : V :=
  (X.exists_min_image (H.peelPriority s X) hX).choose

theorem chooseMinPeel_mem [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (s : E → ℕ → ℝ) (X : Finset V) (hX : X.Nonempty) :
    H.chooseMinPeel s X hX ∈ X :=
  (X.exists_min_image (H.peelPriority s X) hX).choose_spec.1

theorem chooseMinPeel_le [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (s : E → ℕ → ℝ) (X : Finset V) (hX : X.Nonempty) {u : V} (hu : u ∈ X) :
    H.peelPriority s X (H.chooseMinPeel s X hX) ≤ H.peelPriority s X u :=
  (X.exists_min_image (H.peelPriority s X) hX).choose_spec.2 u hu

/-- Iterative peeling loop of Algorithm 1 (`algo:peeling`, `main.tex:383–398`), parameterized by
any valid minimum-priority vertex selector `pick`. -/
noncomputable def peelingLoop [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (pick : ∀ X : Finset V, X.Nonempty → V)
    (hpick_mem : ∀ X hX, pick X hX ∈ X)
    (X Y : Finset V) : Finset V :=
  if hX : X.Nonempty then
    let v := pick X hX
    let X' := X.erase v
    let Y' := if X'.Nonempty ∧ H.density Y ≤ H.density X' then X' else Y
    peelingLoop H pick hpick_mem X' Y'
  else Y
termination_by X.card
decreasing_by exact Finset.card_erase_lt_of_mem (hpick_mem X hX)

/-- Algorithm 1 (`algo:peeling`, `main.tex:383–398`): initialize `X = V, Y = V`, iteratively peel
a vertex minimizing `peelPriority H s X u`, and return the densest visited nonempty subset. -/
noncomputable def peelingRun [Fintype V] [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (s : E → ℕ → ℝ) : Finset V :=
  H.peelingLoop (H.chooseMinPeel s) (H.chooseMinPeel_mem s) Finset.univ Finset.univ

private theorem peelingLoop_nonempty [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (pick : ∀ X : Finset V, X.Nonempty → V) (hpick_mem : ∀ X hX, pick X hX ∈ X)
    (X Y : Finset V) (hY : Y.Nonempty) :
    (H.peelingLoop pick hpick_mem X Y).Nonempty := by
  induction hn : X.card using Nat.strong_induction_on generalizing X Y with
  | ind n ih =>
    unfold peelingLoop
    split_ifs with hX
    · dsimp only
      have hcard : (X.erase (pick X hX)).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem (hpick_mem X hX)
      refine ih _ hcard (X.erase (pick X hX)) _ ?_ rfl
      split_ifs with hcond
      · exact hcond.1
      · exact hY
    · exact hY

private theorem density_le_peelingLoop [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (pick : ∀ X : Finset V, X.Nonempty → V) (hpick_mem : ∀ X hX, pick X hX ∈ X)
    (X Y : Finset V) :
    H.density Y ≤ H.density (H.peelingLoop pick hpick_mem X Y) := by
  induction hn : X.card using Nat.strong_induction_on generalizing X Y with
  | ind n ih =>
    unfold peelingLoop
    split_ifs with hX
    · dsimp only
      have hcard : (X.erase (pick X hX)).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem (hpick_mem X hX)
      have hY' : H.density Y ≤ H.density (if (X.erase (pick X hX)).Nonempty ∧
          H.density Y ≤ H.density (X.erase (pick X hX)) then X.erase (pick X hX) else Y) := by
        split_ifs with hcond
        · exact hcond.2
        · exact le_rfl
      exact hY'.trans (ih _ hcard (X.erase (pick X hX)) _ rfl)
    · exact le_rfl

private theorem exists_first_peel_of_subset [Fintype E] [DecidableEq V] (H : SwampHypergraph V E)
    (pick : ∀ X : Finset V, X.Nonempty → V) (hpick_mem : ∀ X hX, pick X hX ∈ X)
    {O : Finset V} (hO : O.Nonempty) (X Y : Finset V)
    (hOX : O ⊆ X) (hXY : H.density X ≤ H.density Y) :
    ∃ (X' : Finset V) (hX' : X'.Nonempty),
      O ⊆ X' ∧ pick X' hX' ∈ O ∧ H.density X' ≤ H.density (H.peelingLoop pick hpick_mem X Y) := by
  induction hn : X.card using Nat.strong_induction_on generalizing X Y with
  | ind n ih =>
    have hX : X.Nonempty := hO.mono hOX
    by_cases hvO : pick X hX ∈ O
    · refine ⟨X, hX, hOX, hvO, ?_⟩
      exact hXY.trans (H.density_le_peelingLoop pick hpick_mem X Y)
    · have hOX' : O ⊆ X.erase (pick X hX) := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, hOX hu⟩
        intro heq
        exact hvO (heq ▸ hu)
      have hX'ne : (X.erase (pick X hX)).Nonempty := hO.mono hOX'
      let Y' := if (X.erase (pick X hX)).Nonempty ∧
          H.density Y ≤ H.density (X.erase (pick X hX)) then X.erase (pick X hX) else Y
      have hX'Y' : H.density (X.erase (pick X hX)) ≤ H.density Y' := by
        dsimp only [Y']
        split_ifs with hcond
        · exact le_rfl
        · push Not at hcond
          exact (hcond hX'ne).le
      have hcard : (X.erase (pick X hX)).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem (hpick_mem X hX)
      have hstep : H.peelingLoop pick hpick_mem X Y =
          H.peelingLoop pick hpick_mem (X.erase (pick X hX)) Y' := by
        conv_lhs => unfold peelingLoop
        simp only [hX, ↓reduceDIte, Y']
      rw [hstep]
      exact ih _ hcard (X.erase (pick X hX)) Y' hOX' hX'Y' rfl

/-- Core approximation bound for Algorithm 1 (`thr:peel`) with any minimum-priority vertex
selector `pick`. -/
theorem peelingLoop_isApprox [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {k : ℕ} (hk_pos : 1 ≤ k) (hk : H.HasMaxEdgeSize k)
    {s : E → ℕ → ℝ} (hs : H.IsValidPeelBound s)
    (pick : ∀ X : Finset V, X.Nonempty → V)
    (hpick_mem : ∀ X hX, pick X hX ∈ X)
    (hpick_min : ∀ X hX u, u ∈ X → H.peelPriority s X (pick X hX) ≤ H.peelPriority s X u) :
    H.IsApprox (1 / (k : ℝ)) (H.peelingLoop pick hpick_mem Finset.univ Finset.univ) := by
  have huniv : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  refine ⟨H.peelingLoop_nonempty pick hpick_mem Finset.univ Finset.univ huniv, fun T hT ↦ ?_⟩
  obtain ⟨O, hO⟩ := H.exists_isOptimal
  obtain ⟨X', hX', hOX', hxO, hX'le⟩ := H.exists_first_peel_of_subset pick hpick_mem hO.nonempty
    Finset.univ Finset.univ (Finset.subset_univ O) le_rfl
  set x := pick X' hX'
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) := Nat.cast_pos.mpr hX'.card_pos
  -- Step 1: k * Γ(X') ≥ (1 / |X'|) ∑_{u ∈ X'} ∑_{e ∋ u} w(e) r_e(|e ∩ X'|)
  have hstep1 : (∑ u ∈ X', ∑ e ∈ Finset.univ.filter (fun e ↦ u ∈ H.edge e),
      H.weight e * H.reward e (H.edge e ∩ X').card) / (X'.card : ℝ) ≤ (k : ℝ) * H.density X' := by
    rw [H.density_eq_div, mul_div_assoc', div_le_div_iff_of_pos_right hX'pos]
    have hdouble : ∑ u ∈ X', ∑ e ∈ Finset.univ.filter (fun e ↦ u ∈ H.edge e),
          H.weight e * H.reward e (H.edge e ∩ X').card =
        ∑ e : E, ((H.edge e ∩ X').card : ℝ) * (H.weight e * H.reward e (H.edge e ∩ X').card) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : X'.filter (fun u ↦ u ∈ H.edge e) = H.edge e ∩ X' := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_inter]
        tauto
      rw [hfilt]
    rw [hdouble, H.score_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hcard_le : ((H.edge e ∩ X').card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (hk.card_le e)
    have hterm_nonneg : 0 ≤ H.weight e * H.reward e (H.edge e ∩ X').card :=
      mul_nonneg (H.weight_nonneg e)
        (H.reward_nonneg e (Finset.card_le_card Finset.inter_subset_left))
    nlinarith
  -- Step 2: (1 / |X'|) ∑_{u ∈ X'} ∑_{e ∋ u} w(e) r_e(|e ∩ X'|) ≥ peelPriority H s X' x
  have hstep2 : H.peelPriority s X' x ≤
      (∑ u ∈ X', ∑ e ∈ Finset.univ.filter (fun e ↦ u ∈ H.edge e),
        H.weight e * H.reward e (H.edge e ∩ X').card) / (X'.card : ℝ) := by
    rw [le_div_iff₀ hX'pos]
    calc H.peelPriority s X' x * (X'.card : ℝ)
        = ∑ _u ∈ X', H.peelPriority s X' x := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ X', H.peelPriority s X' u :=
          Finset.sum_le_sum fun u hu ↦ hpick_min X' hX' u hu
      _ ≤ ∑ u ∈ X', ∑ e ∈ Finset.univ.filter (fun e ↦ u ∈ H.edge e),
            H.weight e * H.reward e (H.edge e ∩ X').card := by
          refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun e he ↦ ?_
          have hu_e : u ∈ H.edge e := (Finset.mem_filter.mp he).2
          have hpos : 1 ≤ (H.edge e ∩ X').card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu_e, hu⟩⟩
          have hlt : (H.edge e ∩ X').card - 1 < (H.edge e).card := by
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := H.edge e) (s₂ := X'))
            omega
          have hs_nonneg : 0 ≤ s e ((H.edge e ∩ X').card - 1) := (hs.bounds e _ hlt).1
          exact mul_le_mul_of_nonneg_left (by linarith) (H.weight_nonneg e)
  -- Step 3: peelPriority H s X' x ≥ marginal at O ≥ Γ(O)
  have hstep3 : H.density O ≤ H.peelPriority s X' x := by
    have hmarg := H.density_le_marginal_of_isOptimal hO hxO
    refine hmarg.trans (Finset.sum_le_sum fun e he ↦ ?_)
    have hx_e : x ∈ H.edge e := (Finset.mem_filter.mp he).2
    have hO_pos : 1 ≤ (H.edge e ∩ O).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx_e, hxO⟩⟩
    have hle_card : (H.edge e ∩ O).card ≤ (H.edge e ∩ X').card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hOX')
    have hX'_le : (H.edge e ∩ X').card ≤ (H.edge e).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hO_sub_lt : (H.edge e ∩ O).card - 1 < (H.edge e).card := by
      have := hle_card.trans hX'_le
      omega
    have hs_le_r : s e ((H.edge e ∩ O).card - 1) ≤ H.reward e ((H.edge e ∩ O).card - 1) :=
      (hs.bounds e _ hO_sub_lt).2
    have hmono := hs.diff_mono e hO_pos hle_card hX'_le
    exact mul_le_mul_of_nonneg_left (by linarith) (H.weight_nonneg e)
  have hO_le_kX' : H.density O ≤ (k : ℝ) * H.density X' :=
    hstep3.trans (hstep2.trans hstep1)
  have hT_le_O : H.density T ≤ H.density O := hO.le_density T hT
  have hdiv : 1 / (k : ℝ) * H.density O ≤ H.density X' := by
    rw [one_div, inv_mul_le_iff₀ hk_real]
    exact hO_le_kX'
  have h1k_nonneg : 0 ≤ 1 / (k : ℝ) := by positivity
  calc 1 / (k : ℝ) * H.density T
      ≤ 1 / (k : ℝ) * H.density O := mul_le_mul_of_nonneg_left hT_le_O h1k_nonneg
    _ ≤ H.density X' := hdiv
    _ ≤ H.density (H.peelingLoop pick hpick_mem Finset.univ Finset.univ) := hX'le

/-- **Theorem `thr:peel`** (`main.tex:402–450`): if `{s_e}` satisfies `IsValidPeelBound`, then
Algorithm 1 (`peelingRun`) returns a `1 / k`-approximate solution for SWAMP on any nonempty
hypergraph of maximum hyperedge size at most `k ≥ 1`. -/
theorem peelingRun_isApprox [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {k : ℕ} (hk_pos : 1 ≤ k) (hk : H.HasMaxEdgeSize k)
    {s : E → ℕ → ℝ} (hs : H.IsValidPeelBound s) :
    H.IsApprox (1 / (k : ℝ)) (H.peelingRun s) :=
  H.peelingLoop_isApprox hk_pos hk hs (H.chooseMinPeel s) (H.chooseMinPeel_mem s)
    (fun X hX _ hu ↦ H.chooseMinPeel_le s X hX hu)

/-! ### Theorem `thm:max_se`: extremal bound functions `b_e` and `u_e` -/

/-- The zero bound function `b_e(i) = 0` (`PeelZero`, Theorem `thm:max_se`). -/
def peelZero (_ : E) (_ : ℕ) : ℝ := 0

/-- Running maximum marginal increment `M_e(i) = max_{0 ≤ j ≤ i} (r_e(j + 1) - r_e(j))`
(proof of Theorem `thm:max_se`, `main.tex:464`). -/
noncomputable def maxMarginal (H : SwampHypergraph V E) (e : E) (i : ℕ) : ℝ :=
  ((Finset.range (i + 1)).image (fun j ↦ H.reward e (j + 1) - H.reward e j)).max'
    (by simp)

/-- The maximal admissible bound function
`u_e(i) = r_e(i + 1) - max_{0 ≤ j ≤ i} (r_e(j + 1) - r_e(j))` (`PeelMax`, Theorem `thm:max_se`). -/
noncomputable def peelMax (H : SwampHypergraph V E) (e : E) (i : ℕ) : ℝ :=
  H.reward e (i + 1) - H.maxMarginal e i

private theorem sub_le_maxMarginal (H : SwampHypergraph V E) (e : E) {i j : ℕ} (hji : j ≤ i) :
    H.reward e (j + 1) - H.reward e j ≤ H.maxMarginal e i := by
  unfold maxMarginal
  refine Finset.le_max' _ _ ?_
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hji), rfl⟩

private theorem maxMarginal_le_of_forall (H : SwampHypergraph V E) (e : E) (i : ℕ) {c : ℝ}
    (hc : ∀ j ≤ i, H.reward e (j + 1) - H.reward e j ≤ c) :
    H.maxMarginal e i ≤ c := by
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  exact hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private theorem maxMarginal_mono (H : SwampHypergraph V E) (e : E) {a b : ℕ} (hab : a ≤ b) :
    H.maxMarginal e a ≤ H.maxMarginal e b :=
  H.maxMarginal_le_of_forall e a fun _ hja ↦ H.sub_le_maxMarginal e (hja.trans hab)

private theorem maxMarginal_succ (H : SwampHypergraph V E) (e : E) (i : ℕ) :
    H.maxMarginal e (i + 1) =
      max (H.maxMarginal e i) (H.reward e (i + 2) - H.reward e (i + 1)) := by
  apply le_antisymm
  · refine H.maxMarginal_le_of_forall e (i + 1) fun j hj ↦ ?_
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (H.sub_le_maxMarginal e (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)
  · exact max_le (H.maxMarginal_mono e (Nat.le_succ i)) (H.sub_le_maxMarginal e le_rfl)

/-- **Theorem `thm:max_se` (Part 1a)** (`main.tex:454–462`): `b_e(i) = 0` satisfies the
admissibility conditions of Theorem `thr:peel`. -/
theorem isValidPeelBound_peelZero (H : SwampHypergraph V E) :
    H.IsValidPeelBound (peelZero (E := E)) := by
  refine ⟨fun e i hi ↦ ⟨le_rfl, H.reward_nonneg e hi.le⟩, fun e i _ hi ↦ ?_⟩
  simp only [peelZero, sub_zero]
  exact H.reward_mono e i (i + 1) (Nat.le_succ i) hi

/-- **Theorem `thm:max_se` (Part 1b)** (`main.tex:454–473`): `u_e(i) = r_e(i + 1) - M_e(i)`
satisfies the admissibility conditions of Theorem `thr:peel`. -/
theorem isValidPeelBound_peelMax (H : SwampHypergraph V E) :
    H.IsValidPeelBound H.peelMax := by
  refine ⟨fun e i hi ↦ ⟨?_, ?_⟩, fun e i hi1 hi ↦ ?_⟩
  · unfold peelMax
    have hM_le : H.maxMarginal e i ≤ H.reward e (i + 1) := by
      refine H.maxMarginal_le_of_forall e i fun j hji ↦ ?_
      have hrj : 0 ≤ H.reward e j := H.reward_nonneg e (by omega)
      have hrmono : H.reward e (j + 1) ≤ H.reward e (i + 1) :=
        H.reward_mono e (j + 1) (i + 1) (by omega) hi
      linarith
    linarith
  · unfold peelMax
    have hle := H.sub_le_maxMarginal e (i := i) (j := i) le_rfl
    linarith
  · unfold peelMax
    have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi1
    rw [hsub]
    have hM := H.maxMarginal_mono e (Nat.sub_le i 1)
    linarith

/-- **Theorem `thm:max_se` (Part 2)** (`main.tex:457, 475–484`): every admissible bound
function `s_e` satisfies `b_e(i) ≤ s_e(i) ≤ u_e(i)` for all `0 ≤ i < |e|`. -/
theorem peelZero_le_and_le_peelMax (H : SwampHypergraph V E) {s : E → ℕ → ℝ}
    (hs : H.IsValidPeelBound s) (e : E) {i : ℕ} (hi : i < (H.edge e).card) :
    peelZero e i ≤ s e i ∧ s e i ≤ H.peelMax e i := by
  refine ⟨(hs.bounds e i hi).1, ?_⟩
  induction i with
  | zero =>
    have hs0 : s e 0 ≤ H.reward e 0 := (hs.bounds e 0 hi).2
    have hM0 : H.maxMarginal e 0 = H.reward e 1 - H.reward e 0 := by
      simp [maxMarginal]
    unfold peelMax
    rw [hM0]
    linarith
  | succ i ih =>
    have hprev : s e i ≤ H.peelMax e i := ih (Nat.lt_of_succ_lt hi)
    have hstep := hs.diff_le e (i + 1) (Nat.succ_pos i) hi
    simp only [Nat.add_sub_cancel] at hstep
    rw [peelMax, maxMarginal_succ]
    rcases le_total (H.maxMarginal e i) (H.reward e (i + 2) - H.reward e (i + 1)) with hle | hge
    · rw [max_eq_right hle]
      have hsle : s e (i + 1) ≤ H.reward e (i + 1) := (hs.bounds e (i + 1) hi).2
      linarith
    · rw [max_eq_left hge]
      unfold peelMax at hprev
      linarith

/-- **Theorem `thm:max_se` (Part 3)** (`main.tex:457, 486`): if `r_e` is convex on
`{0, ..., |e|}`, then `u_e(i) = r_e(i)` for all `0 ≤ i < |e|`. -/
theorem peelMax_eq_reward_of_convex (H : SwampHypergraph V E) (e : E)
    (hconv : IsConvexReward (H.edge e).card (H.reward e)) {i : ℕ} (hi : i < (H.edge e).card) :
    H.peelMax e i = H.reward e i := by
  have hM : H.maxMarginal e i = H.reward e (i + 1) - H.reward e i := by
    apply le_antisymm
    · exact H.maxMarginal_le_of_forall e i fun j hji ↦ hconv.step_mono hji hi
    · exact H.sub_le_maxMarginal e le_rfl
  unfold peelMax
  rw [hM]
  ring

/-- Corollary of Theorems `thr:peel` and `thm:max_se`: `PeelZero` yields a `1 / k`-approximation
for SWAMP. -/
theorem peelZero_isApprox [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {k : ℕ} (hk_pos : 1 ≤ k) (hk : H.HasMaxEdgeSize k) :
    H.IsApprox (1 / (k : ℝ)) (H.peelingRun (peelZero (E := E))) :=
  H.peelingRun_isApprox hk_pos hk H.isValidPeelBound_peelZero

/-- Corollary of Theorems `thr:peel` and `thm:max_se`: `PeelMax` yields a `1 / k`-approximation
for SWAMP. -/
theorem peelMax_isApprox [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
    (H : SwampHypergraph V E) {k : ℕ} (hk_pos : 1 ≤ k) (hk : H.HasMaxEdgeSize k) :
    H.IsApprox (1 / (k : ℝ)) (H.peelingRun H.peelMax) :=
  H.peelingRun_isApprox hk_pos hk H.isValidPeelBound_peelMax

end SwampHypergraph

end Papers.arxiv_2506_12998
