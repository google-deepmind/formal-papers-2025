module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadym Mallek, Kirill Simonov, "Optimal
   Approximations for the Requirement Cut Problem on Sparse Graph Classes", arXiv:2505.21433,
   https://arxiv.org/abs/2505.21433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21433.Defs
public import Papers.arxiv_2505_21433.RoundingAlgorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2505_21433.LemmaILP
import Papers.arxiv_2505_21433.TreeBounds

/-!
# Refutation of Lemma `lem:anygroupsat` and Non-Vacuity Witnesses

This module proves that Lemma `lem:anygroupsat` (`main.tex:486-489`) of Mallek and Simonov,
*Optimal Approximations for the Requirement Cut Problem on Sparse Graph Classes*
(`arXiv:2505.21433`) is irreparably false for general requirements `r_i ≥ 3` under all standing
and local hypotheses:

- `pathCounterexampleInstance r L`: connected simple path `P_{(r-1)L+1}` (`τ(G) = 1`), unit edge
  costs `c ≡ 1`, `g = 3` terminal sets with `S₀ = {0, L, …, (r-1)L}` (`r₀ = r`), `S₁ = {0, L}`
  (`r₁ = 2`), `S₂ = {L, 2L}` (`r₂ = 2`), yielding fixed `σ(G, S) = 3` independent of `r` and `L`.
- `pathCounterexampleMetric_isRelaxedLPOptimal`: `d*(u, v) = min (|u - v| / L) 1` is an exact
  optimal solution of `Relaxed LP` with objective value `r - 1`.
- `pathCounterexample_fail_prob_ge`: for both `d = d*` (`κ = 1`) and `d = min (2 · d*) 1`
  (`κ = 2`), the probability that Algorithm `alg:RRRC` leaves `S₀` in fewer than `r` connected
  components is at least `1 - (1 - exp (-2 κ / α)) ^ (r - 1)`.
- `lem_anygroupsat_disproof`: for every `c ≥ 4`, `κ ∈ {1, 2}`, and `ε > 0`, there exist `r ≥ 3`
  and `L ≥ 1` such that this failure probability exceeds both `1 - ε` and
  `1 / σ ^ (c / 2 - 1)` (the claimed upper bound in `lem:anygroupsat`).
- `lem_anygroupsat_standing_hypotheses_nonvacuous` and `steiner_multicut_rounding_nonvacuous`:
  concrete non-degenerate witnesses verifying that the standing hypotheses of both the refuted
  claim and the proved Steiner Multicut guarantee (`steiner_multicut_rounding_guarantee`) are
  jointly satisfiable.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section DisproofOfLemmaAnyGroupSat

/-- Elementary convexity inequality `exp (-2 x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact one_div_le_one_div_of_le (by norm_num) he.le
  have h1 : (0 : ℝ) ≤ 1 - 2 * x := by linarith
  have h2 : (0 : ℝ) ≤ 2 * x := by linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) h1 h2 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hconv
  have hlin : (1 - 2 * x) + 2 * x * Real.exp (-1 : ℝ) ≤ 1 - x := by nlinarith
  have heq : -(2 * x) = -2 * x := by ring
  rw [← heq]
  exact hconv.trans hlin

/-- Index bound for segment `j : Fin (r - 1)` and offset `t < L`: `j * L + t < (r - 1) * L`. -/
private lemma seg_idx_lt {r L : ℕ} (j : Fin (r - 1)) {t : ℕ} (ht : t < L) :
    j.1 * L + t < (r - 1) * L := by
  have h1 : (j.1 + 1) * L ≤ (r - 1) * L := Nat.mul_le_mul_right L j.2
  have h2 : (j.1 + 1) * L = j.1 * L + L := Nat.add_one_mul j.1 L
  omega

/-- Index bound for segment `j : Fin (r - 1)` and offset `m ≤ L`: `j * L + m ≤ (r - 1) * L`. -/
private lemma seg_idx_le {r L : ℕ} (j : Fin (r - 1)) {m : ℕ} (hm : m ≤ L) :
    j.1 * L + m ≤ (r - 1) * L := by
  have h1 : (j.1 + 1) * L ≤ (r - 1) * L := Nat.mul_le_mul_right L j.2
  have h2 : (j.1 + 1) * L = j.1 * L + L := Nat.add_one_mul j.1 L
  omega

/-- The path graph counterexample instance `pathCounterexampleInstance r L` for `r ≥ 3`, `L ≥ 1`:
a connected simple path on `N = (r - 1) * L + 1` vertices (`τ(G) = 1`), unit edge costs `c ≡ 1`,
and `g = 3` terminal sets `S₀ = {0, L, 2L, …, (r-1)L}` (requirement `r`), `S₁ = {0, L}`
(requirement `2`), and `S₂ = {L, 2L}` (requirement `2`). -/
def pathCounterexampleInstance (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L) :
    RequirementCutInstance (Fin ((r - 1) * L + 1)) 3 where
  G := SimpleGraph.pathGraph ((r - 1) * L + 1)
  cost := fun _ ↦ 1
  cost_nonneg := fun _ ↦ zero_le_one
  terminals := fun i ↦
    match i with
    | ⟨0, _⟩ => Finset.univ.image fun j : Fin r ↦ ⟨j.1 * L, by
        have hj : j.1 ≤ r - 1 := by omega
        have hmul : j.1 * L ≤ (r - 1) * L := Nat.mul_le_mul_right L hj
        omega⟩
    | ⟨1, _⟩ => {⟨0, by omega⟩, ⟨L, by
        have : 2 * L ≤ (r - 1) * L := Nat.mul_le_mul_right L (by omega)
        omega⟩}
    | ⟨2, _⟩ => {⟨L, by
        have : 2 * L ≤ (r - 1) * L := Nat.mul_le_mul_right L (by omega)
        omega⟩, ⟨2 * L, by
        have : 2 * L ≤ (r - 1) * L := Nat.mul_le_mul_right L (by omega)
        omega⟩}
  req := fun i ↦
    match i with
    | ⟨0, _⟩ => r
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
  two_le_req := by
    intro i
    fin_cases i <;> dsimp <;> omega
  req_le_card := by
    intro i
    fin_cases i
    · dsimp
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hmul : a.1 * L = b.1 * L := congrArg Fin.val hab
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hmul)
    · dsimp
      rw [Finset.card_pair]
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    · dsimp
      rw [Finset.card_pair]
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega

/-- The fractional LP solution `d*(u, v) = min (|u - v| / L) 1` on
`pathCounterexampleInstance`. -/
noncomputable def pathCounterexampleMetric (r L : ℕ)
    (u v : Fin ((r - 1) * L + 1)) : ℝ :=
  min (|(u.1 : ℝ) - (v.1 : ℝ)| / (L : ℝ)) 1

/-- The underlying graph of `pathCounterexampleInstance` is connected and has `τ(G) = 1`. -/
theorem pathCounterexample_connected_and_tau (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L) :
    (pathCounterexampleInstance r L hr hL).G.Connected ∧
      spanningTreeCount (pathCounterexampleInstance r L hr hL).G = 1 := by
  have htree : (pathCounterexampleInstance r L hr hL).G.IsTree :=
    SimpleGraph.isTree_pathGraph_add_one ((r - 1) * L)
  refine ⟨htree.connected, ?_⟩
  rw [spanningTreeCount_eq_natCard]
  have huniq : Unique {T : SimpleGraph (Fin ((r - 1) * L + 1)) //
      (pathCounterexampleInstance r L hr hL).G.IsSpanningTree T} :=
    { default := ⟨(pathCounterexampleInstance r L hr hL).G, le_rfl, htree⟩
      uniq := by
        rintro ⟨T, hTG, hTtree⟩
        apply Subtype.ext
        classical
        have hsub : T.edgeFinset ⊆ (pathCounterexampleInstance r L hr hL).G.edgeFinset := by
          intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hTG he
        have hcard : T.edgeFinset.card =
            (pathCounterexampleInstance r L hr hL).G.edgeFinset.card := by
          have h1 := hTtree.card_edgeFinset
          have h2 := htree.card_edgeFinset
          omega
        have heq : T.edgeFinset = (pathCounterexampleInstance r L hr hL).G.edgeFinset :=
          Finset.eq_of_subset_of_card_le hsub hcard.ge
        exact SimpleGraph.edgeSet_inj.mp (by
          rw [← T.coe_edgeFinset, ← (pathCounterexampleInstance r L hr hL).G.coe_edgeFinset, heq]) }
  exact Nat.card_unique

/-- `pathCounterexampleInstance` has `σ(G, S) = 3` (independent of `r` and `L`). -/
theorem pathCounterexample_sigma (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L) :
    sigma (pathCounterexampleInstance r L hr hL).G
      (pathCounterexampleInstance r L hr hL).terminals = 3 := by
  obtain ⟨hconn, htau⟩ := pathCounterexample_connected_and_tau r L hr hL
  have htree : (pathCounterexampleInstance r L hr hL).G.IsTree :=
    SimpleGraph.isTree_pathGraph_add_one ((r - 1) * L)
  have heach : ∀ i : Fin 3,
      minimalSteinerTreeCount (pathCounterexampleInstance r L hr hL).G
        ((pathCounterexampleInstance r L hr hL).terminals i) = 1 := by
    intro i
    have hle : minimalSteinerTreeCount (pathCounterexampleInstance r L hr hL).G
        ((pathCounterexampleInstance r L hr hL).terminals i) ≤ 1 :=
      (minimalSteinerTreeCount_le_spanningTreeCount hconn
        ((pathCounterexampleInstance r L hr hL).terminals_nonempty i)).trans_eq htau
    have hge : 1 ≤ minimalSteinerTreeCount (pathCounterexampleInstance r L hr hL).G
        ((pathCounterexampleInstance r L hr hL).terminals i) := by
      let Ttop : (pathCounterexampleInstance r L hr hL).G.Subgraph := ⊤
      have hiso : Ttop.coe ≃g (pathCounterexampleInstance r L hr hL).G :=
        SimpleGraph.Subgraph.topIso
      have hTtop : IsSteinerTree (pathCounterexampleInstance r L hr hL).G
          ((pathCounterexampleInstance r L hr hL).terminals i) Ttop :=
        (isSteinerTree_iff _ _ _).mpr ⟨hiso.isTree_iff.mpr htree, fun _ _ ↦ trivial⟩
      obtain ⟨T', _, hT'min⟩ := exists_minimalSteinerTree_le
        ((pathCounterexampleInstance r L hr hL).terminals_nonempty i) hTtop
      rw [minimalSteinerTreeCount_eq_natCard]
      exact Nat.card_pos_iff.mpr ⟨⟨T', hT'min⟩, inferInstance⟩
    omega
  rw [sigma_eq_sum]
  simp [heach]

private lemma pathCounterexampleMetric_isBoundedSemiMetric (r L : ℕ) (hL : 1 ≤ L) :
    IsBoundedSemiMetric (pathCounterexampleMetric r L) :=
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  { self_eq_zero := fun u ↦ by simp [pathCounterexampleMetric]
    symm := fun u v ↦ by
      simp only [pathCounterexampleMetric]
      rw [abs_sub_comm]
    nonneg := fun u v ↦ le_min (div_nonneg (abs_nonneg _) hL_pos.le) zero_le_one
    le_one := fun u v ↦ min_le_right _ _
    triangle := fun u v w ↦ by
      simp only [pathCounterexampleMetric]
      rcases le_total (|(u.1 : ℝ) - (v.1 : ℝ)| / (L : ℝ)) 1 with huv | huv <;>
        rcases le_total (|(v.1 : ℝ) - (w.1 : ℝ)| / (L : ℝ)) 1 with hvw | hvw
      · rw [min_eq_left huv, min_eq_left hvw]
        refine (min_le_left _ _).trans ?_
        rw [← add_div]
        exact div_le_div_of_nonneg_right (abs_sub_le (u.1 : ℝ) (v.1 : ℝ) (w.1 : ℝ)) hL_pos.le
      · rw [min_eq_left huv, min_eq_right hvw]
        have hnn := div_nonneg (abs_nonneg ((u.1 : ℝ) - (v.1 : ℝ))) hL_pos.le
        exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_right huv, min_eq_left hvw]
        have hnn := div_nonneg (abs_nonneg ((v.1 : ℝ) - (w.1 : ℝ))) hL_pos.le
        exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_right huv, min_eq_right hvw]
        exact (min_le_right _ _).trans (by norm_num) }

private lemma pathCounterexampleMetric_term_one (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L)
    (i : Fin 3) (a b : (pathCounterexampleInstance r L hr hL).terminals i) (hab : a ≠ b) :
    pathCounterexampleMetric r L a.1 b.1 = 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have hL_le : (L : ℝ) ≤ |(a.1.1 : ℝ) - (b.1.1 : ℝ)| := by
    have hmul_diff :
        ∀ x y : ℕ, x ≠ y → (L : ℝ) ≤ |((x * L : ℕ) : ℝ) - ((y * L : ℕ) : ℝ)| := by
      intro x y hxy
      push_cast
      rw [← sub_mul, abs_mul, abs_of_pos hL_pos]
      have h1 : (1 : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · have : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith
    fin_cases i
    · obtain ⟨ja, _, ha⟩ := Finset.mem_image.mp a.2
      obtain ⟨jb, _, hb⟩ := Finset.mem_image.mp b.2
      have hja : a.1.1 = ja.1 * L := congrArg Fin.val ha.symm
      have hjb : b.1.1 = jb.1 * L := congrArg Fin.val hb.symm
      have hjne : ja.1 ≠ jb.1 := by
        intro h; apply hne; apply Fin.ext; rw [hja, hjb, h]
      rw [hja, hjb]
      exact hmul_diff ja.1 jb.1 hjne
    · have ha := Finset.mem_insert.mp a.2
      have hb := Finset.mem_insert.mp b.2
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exfalso; exact hne (ha.trans hb.symm)
      · rw [Finset.mem_singleton] at hb
        have ha0 : a.1.1 = 0 := congrArg Fin.val ha
        have hbL : b.1.1 = L := congrArg Fin.val hb
        rw [ha0, hbL]; simp [abs_of_pos hL_pos]
      · rw [Finset.mem_singleton] at ha
        have haL : a.1.1 = L := congrArg Fin.val ha
        have hb0 : b.1.1 = 0 := congrArg Fin.val hb
        rw [haL, hb0]; simp [abs_of_pos hL_pos]
      · rw [Finset.mem_singleton] at ha hb
        exfalso; exact hne (ha.trans hb.symm)
    · have ha := Finset.mem_insert.mp a.2
      have hb := Finset.mem_insert.mp b.2
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exfalso; exact hne (ha.trans hb.symm)
      · rw [Finset.mem_singleton] at hb
        have haL : a.1.1 = L := congrArg Fin.val ha
        have hb2L : b.1.1 = 2 * L := congrArg Fin.val hb
        rw [haL, hb2L]; push_cast
        have hsub : (L : ℝ) - 2 * (L : ℝ) = -(L : ℝ) := by ring
        rw [hsub, abs_neg, abs_of_pos hL_pos]
      · rw [Finset.mem_singleton] at ha
        have ha2L : a.1.1 = 2 * L := congrArg Fin.val ha
        have hbL : b.1.1 = L := congrArg Fin.val hb
        rw [ha2L, hbL]; push_cast
        have hsub : 2 * (L : ℝ) - (L : ℝ) = (L : ℝ) := by ring
        rw [hsub, abs_of_pos hL_pos]
      · rw [Finset.mem_singleton] at ha hb
        exfalso; exact hne (ha.trans hb.symm)
  dsimp only [pathCounterexampleMetric]
  exact min_eq_right ((one_le_div hL_pos).mpr hL_le)

private lemma pathCounterexampleInstance_edgeFinset (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L)
    [Fintype (pathCounterexampleInstance r L hr hL).G.edgeSet] :
    (pathCounterexampleInstance r L hr hL).G.edgeFinset =
      Finset.univ.image (fun k : Fin ((r - 1) * L) ↦
        s((⟨k.1, by omega⟩ : Fin ((r - 1) * L + 1)),
          (⟨k.1 + 1, by omega⟩ : Fin ((r - 1) * L + 1)))) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    dsimp only [pathCounterexampleInstance]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.pathGraph_adj]
    constructor
    · rintro (h | h)
      · refine ⟨⟨a.1, by omega⟩, ?_⟩
        have ha' : (⟨a.1, by omega⟩ : Fin ((r - 1) * L + 1)) = a := Fin.ext rfl
        have hb' : (⟨a.1 + 1, by omega⟩ : Fin ((r - 1) * L + 1)) = b := Fin.ext h
        rw [ha', hb']
      · refine ⟨⟨b.1, by omega⟩, ?_⟩
        have hb' : (⟨b.1, by omega⟩ : Fin ((r - 1) * L + 1)) = b := Fin.ext rfl
        have ha' : (⟨b.1 + 1, by omega⟩ : Fin ((r - 1) * L + 1)) = a := Fin.ext h
        rw [hb', ha', Sym2.eq_swap]
    · rintro ⟨k, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb
        dsimp at h1 h2; omega
      · right; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb
        dsimp at h1 h2; omega

private lemma pathCounterexampleInstance_edge_inj (r L : ℕ) :
    ∀ k₁ ∈ (Finset.univ : Finset (Fin ((r - 1) * L))),
    ∀ k₂ ∈ (Finset.univ : Finset (Fin ((r - 1) * L))),
      s((⟨k₁.1, by omega⟩ : Fin ((r - 1) * L + 1)),
        (⟨k₁.1 + 1, by omega⟩ : Fin ((r - 1) * L + 1))) =
      s((⟨k₂.1, by omega⟩ : Fin ((r - 1) * L + 1)),
        (⟨k₂.1 + 1, by omega⟩ : Fin ((r - 1) * L + 1))) → k₁ = k₂ := by
  intro k₁ _ k₂ _ heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (congrArg (Fin.val (n := (r - 1) * L + 1)) h1)
  · have h1' : k₁.1 = k₂.1 + 1 := congrArg (Fin.val (n := (r - 1) * L + 1)) h1
    have h2' : k₁.1 + 1 = k₂.1 := congrArg (Fin.val (n := (r - 1) * L + 1)) h2
    omega

private lemma pathCounterexampleMetric_lpObj (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L) :
    lpObj (pathCounterexampleInstance r L hr hL) (pathCounterexampleMetric r L) =
      ((r - 1 : ℕ) : ℝ) := by
  classical
  let I := pathCounterexampleInstance r L hr hL
  let d := pathCounterexampleMetric r L
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hd_met := pathCounterexampleMetric_isBoundedSemiMetric r L hL
  change lpObj I d = ((r - 1 : ℕ) : ℝ)
  rw [lpObj_eq_sum, pathCounterexampleInstance_edgeFinset r L hr hL,
    Finset.sum_image (pathCounterexampleInstance_edge_inj r L)]
  have heach : ∀ k : Fin ((r - 1) * L),
      I.cost s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩) *
        sym2Dist d s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩) = 1 / (L : ℝ) := by
    intro k
    rw [hd_met.sym2Dist_mk]
    change 1 * min (|(k.1 : ℝ) - ((k.1 + 1 : ℕ) : ℝ)| / (L : ℝ)) 1 = 1 / (L : ℝ)
    have hsub : (k.1 : ℝ) - ((k.1 : ℝ) + 1) = -1 := by ring
    rw [one_mul, Nat.cast_add, Nat.cast_one, hsub, abs_neg, abs_one]
    exact min_eq_left ((div_le_one hL_pos).mpr (by exact_mod_cast hL))
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  field_simp

/-- `pathCounterexampleMetric r L` is an exact optimal solution of `Relaxed LP` on
`pathCounterexampleInstance r L` with objective value `r - 1`. -/
theorem pathCounterexampleMetric_isRelaxedLPOptimal (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L) :
    IsRelaxedLPOptimal (pathCounterexampleInstance r L hr hL) (pathCounterexampleMetric r L) ∧
      lpObj (pathCounterexampleInstance r L hr hL) (pathCounterexampleMetric r L) =
        ((r - 1 : ℕ) : ℝ) := by
  classical
  let I := pathCounterexampleInstance r L hr hL
  let d := pathCounterexampleMetric r L
  have hd_met : IsBoundedSemiMetric d := pathCounterexampleMetric_isBoundedSemiMetric r L hL
  have hd_term_one : ∀ (i : Fin 3) (a b : I.terminals i), a ≠ b → d a.1 b.1 = 1 :=
    pathCounterexampleMetric_term_one r L hr hL
  have hd_feas : IsRelaxedLPFeasible I d := by
    rw [isRelaxedLPFeasible_iff]
    refine ⟨hd_met, fun i T hT ↦ ?_⟩
    rw [← T.coe_edgeFinset, finsum_mem_coe_finset]
    have hsum1 : ∑ e ∈ T.edgeFinset, sym2Dist d (Sym2.map Subtype.val e) =
        (T.edgeFinset.card : ℝ) := by
      calc ∑ e ∈ T.edgeFinset, sym2Dist d (Sym2.map Subtype.val e)
          = ∑ _e ∈ T.edgeFinset, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
              have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
              change sym2Dist d s(a.1, b.1) = 1
              rw [hd_met.sym2Dist_mk]
              exact hd_term_one i a b hab.ne
        _ = (T.edgeFinset.card : ℝ) := by simp
    rw [hsum1]
    have hcard := hT.card_edgeFinset
    have hreq_eq : I.req i = (I.terminals i).card := by
      fin_cases i
      · dsimp [I, pathCounterexampleInstance]
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (congrArg Fin.val hab))
      · dsimp [I, pathCounterexampleInstance]
        rw [Finset.card_pair]
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      · dsimp [I, pathCounterexampleInstance]
        rw [Finset.card_pair]
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hT_eq : T.edgeFinset.card = I.req i - 1 := by
      rw [Fintype.card_coe] at hcard
      omega
    rw [hT_eq]
  have hedge_list := pathCounterexampleInstance_edgeFinset r L hr hL
  have hedge_inj := pathCounterexampleInstance_edge_inj r L
  have hobj : lpObj I d = ((r - 1 : ℕ) : ℝ) := pathCounterexampleMetric_lpObj r L hr hL
  have hopt : ∀ d', IsRelaxedLPFeasible I d' → lpObj I d ≤ lpObj I d' := by
    intro d' hd'
    obtain ⟨hd'_met, hd'_trees⟩ := (isRelaxedLPFeasible_iff I d').mp hd'
    let e0 : Fin r ≃ I.terminals ⟨0, by omega⟩ :=
      Equiv.ofBijective (fun j : Fin r ↦
        ⟨⟨j.1 * L, by
          have hj : j.1 ≤ r - 1 := by omega
          have := Nat.mul_le_mul_right L hj
          omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) ⟨by
        intro a b hab
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega)
          (congrArg (fun x ↦ x.1.1) hab)), by
        rintro ⟨v, hv⟩
        obtain ⟨j, _, hjv⟩ := Finset.mem_image.mp hv
        exact ⟨j, Subtype.ext hjv⟩⟩
    let P0 : SimpleGraph (Fin r) := SimpleGraph.pathGraph r
    let T0 : SimpleGraph (I.terminals ⟨0, by omega⟩) := P0.map e0.toEmbedding
    have hT0_tree : T0.IsTree :=
      (SimpleGraph.Iso.map e0 P0).isTree_iff.mp (SimpleGraph.isTree_pathGraph.mpr (by omega))
    have hLP0 := hd'_trees ⟨0, by omega⟩ T0 hT0_tree
    have hP0_edges : P0.edgeFinset =
        Finset.univ.image (fun j : Fin (r - 1) ↦
          s((⟨j.1, by omega⟩ : Fin r), (⟨j.1 + 1, by omega⟩ : Fin r))) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
          Finset.mem_univ, true_and, P0, SimpleGraph.pathGraph_adj]
        constructor
        · rintro (h | h)
          · refine ⟨⟨a.1, by omega⟩, ?_⟩
            have ha' : (⟨a.1, by omega⟩ : Fin r) = a := Fin.ext rfl
            have hb' : (⟨a.1 + 1, by omega⟩ : Fin r) = b := Fin.ext h
            rw [ha', hb']
          · refine ⟨⟨b.1, by omega⟩, ?_⟩
            have hb' : (⟨b.1, by omega⟩ : Fin r) = b := Fin.ext rfl
            have ha' : (⟨b.1 + 1, by omega⟩ : Fin r) = a := Fin.ext h
            rw [hb', ha', Sym2.eq_swap]
        · rintro ⟨j, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb
            dsimp at h1 h2; omega
          · right; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb
            dsimp at h1 h2; omega
    have hT0_edges : T0.edgeFinset = P0.edgeFinset.image (Sym2.map e0) := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, T0, SimpleGraph.edgeSet_map,
        Set.mem_image]
      rfl
    have hT0_sum :
        ∑ᶠ e ∈ T0.edgeSet, sym2Dist d' (Sym2.map Subtype.val e) =
          ∑ j : Fin (r - 1),
            d' ⟨j.1 * L, by
                have := Nat.mul_le_mul_right L (by omega : j.1 ≤ r - 1); omega⟩
              ⟨(j.1 + 1) * L, by
                have := Nat.mul_le_mul_right L (by omega : j.1 + 1 ≤ r - 1); omega⟩ := by
      rw [← T0.coe_edgeFinset, finsum_mem_coe_finset, hT0_edges,
        Finset.sum_image (fun a _ b _ h ↦ Sym2.map.injective e0.injective h), hP0_edges,
        Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j _
        change sym2Dist d' s((e0 ⟨j.1, by omega⟩).1, (e0 ⟨j.1 + 1, by omega⟩).1) = _
        rw [hd'_met.sym2Dist_mk]
        rfl
      · intro i _ j _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (congrArg (Fin.val (n := r)) h1)
        · have h1' : i.1 = j.1 + 1 := congrArg (Fin.val (n := r)) h1
          have h2' : i.1 + 1 = j.1 := congrArg (Fin.val (n := r)) h2
          omega
    have htri_seg : ∀ (j : Fin (r - 1)),
        d' ⟨j.1 * L, by have := Nat.mul_le_mul_right L (by omega : j.1 ≤ r - 1); omega⟩
          ⟨(j.1 + 1) * L, by
            have := Nat.mul_le_mul_right L (by omega : j.1 + 1 ≤ r - 1); omega⟩ ≤
          ∑ t : Fin L,
            d' ⟨j.1 * L + t.1, by have := seg_idx_lt j t.2; omega⟩
              ⟨j.1 * L + t.1 + 1, by have := seg_idx_lt j t.2; omega⟩ := by
      intro j
      suffices h : ∀ m : ℕ, ∀ hm : j.1 * L + m ≤ (r - 1) * L,
          d' ⟨j.1 * L, by omega⟩ ⟨j.1 * L + m, by omega⟩ ≤
            ∑ t : Fin m, d' ⟨j.1 * L + t.1, by omega⟩ ⟨j.1 * L + t.1 + 1, by omega⟩ by
        have hL_bound : j.1 * L + L ≤ (r - 1) * L := seg_idx_le j le_rfl
        have h' := h L hL_bound
        have hgoal_eq : (⟨j.1 * L + L, by omega⟩ : Fin ((r - 1) * L + 1)) =
            ⟨(j.1 + 1) * L, by
              have := Nat.mul_le_mul_right L (by omega : j.1 + 1 ≤ r - 1); omega⟩ := by
          apply Fin.ext; dsimp; ring
        rwa [← hgoal_eq]
      intro m
      induction m with
      | zero =>
        intro _
        simp [hd'_met.self_eq_zero]
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        have h1 := ih (by omega)
        have h2 := hd'_met.triangle ⟨j.1 * L, by omega⟩ ⟨j.1 * L + k, by omega⟩
          ⟨j.1 * L + (k + 1), by omega⟩
        simp only [Fin.val_castSucc, Fin.val_last]
        have hlast : (⟨j.1 * L + k + 1, by omega⟩ : Fin ((r - 1) * L + 1)) =
            ⟨j.1 * L + (k + 1), by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hlast]
        linarith
    have hobj_d' : lpObj I d' =
        ∑ j : Fin (r - 1), ∑ t : Fin L,
          d' ⟨j.1 * L + t.1, by have := seg_idx_lt j t.2; omega⟩
            ⟨j.1 * L + t.1 + 1, by have := seg_idx_lt j t.2; omega⟩ := by
      rw [lpObj_eq_sum, hedge_list, Finset.sum_image hedge_inj]
      let pairEquiv : Fin (r - 1) × Fin L ≃ Fin ((r - 1) * L) :=
        { toFun := fun ⟨j, t⟩ ↦ ⟨j.1 * L + t.1, seg_idx_lt j t.2⟩
          invFun := fun k ↦
            ⟨⟨k.1 / L, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.2 (mul_comm _ _))⟩,
            ⟨k.1 % L, Nat.mod_lt _ (by omega)⟩⟩
          left_inv := fun ⟨j, t⟩ ↦ by
            apply Prod.ext <;> apply Fin.ext
            · change (j.1 * L + t.1) / L = j.1
              rw [mul_comm j.1 L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.2, add_zero]
            · change (j.1 * L + t.1) % L = t.1
              rw [mul_comm j.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
          right_inv := fun k ↦ by
            apply Fin.ext
            change k.1 / L * L + k.1 % L = k.1
            rw [mul_comm]
            exact Nat.div_add_mod k.1 L }
      rw [← Fintype.sum_equiv pairEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro t _
      change (1 : ℝ) * sym2Dist d' s(_, _) = _
      rw [one_mul, hd'_met.sym2Dist_mk]
      rfl
    rw [hobj, hobj_d']
    rw [hT0_sum] at hLP0
    exact hLP0.trans (Finset.sum_le_sum fun j _ ↦ htri_seg j)
  exact ⟨(isRelaxedLPOptimal_iff I d).mpr ⟨hd_feas, hopt⟩, hobj⟩

/-- `pathCounterexampleMetric r L` is also an exact optimal solution of the literal `Relaxed LP`
(`IsLiteralRelaxedLPOptimal`, `main.tex:399`) on `pathCounterexampleInstance r L` with objective
value `r - 1`. -/
theorem pathCounterexampleMetric_isLiteralRelaxedLPOptimal (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L) :
    IsLiteralRelaxedLPOptimal (pathCounterexampleInstance r L hr hL)
        (pathCounterexampleMetric r L) ∧
      lpObj (pathCounterexampleInstance r L hr hL) (pathCounterexampleMetric r L) =
        ((r - 1 : ℕ) : ℝ) := by
  classical
  let I := pathCounterexampleInstance r L hr hL
  let d := pathCounterexampleMetric r L
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hd_met : IsBoundedSemiMetric d := pathCounterexampleMetric_isBoundedSemiMetric r L hL
  have hd_feas : IsLiteralRelaxedLPFeasible I d := by
    rw [isLiteralRelaxedLPFeasible_iff]
    refine ⟨hd_met, fun i T hT ↦ ?_⟩
    rw [← T.coe_edgeFinset, finsum_mem_coe_finset]
    have hedge_ge : ∀ e ∈ T.edgeFinset, 1 / (L : ℝ) ≤ sym2Dist d e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (cliqueGraph I.G (I.terminals i)).Adj u v :=
          hT.1 (SimpleGraph.mem_edgeFinset.mp he)
        rw [cliqueGraph_adj_iff] at huv
        rw [hd_met.sym2Dist_mk]
        rcases huv with huvG | ⟨hu, hv, huv_ne⟩
        · have hpath : u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
            simpa [I, pathCounterexampleInstance, SimpleGraph.pathGraph_adj] using huvG
          have habs : |(u.1 : ℝ) - (v.1 : ℝ)| = 1 := by
            rcases hpath with h | h
            · have : (v.1 : ℝ) = (u.1 : ℝ) + 1 := by exact_mod_cast h.symm
              rw [this]; norm_num
            · have : (u.1 : ℝ) = (v.1 : ℝ) + 1 := by exact_mod_cast h.symm
              rw [this]; norm_num
          dsimp only [d, pathCounterexampleMetric]
          rw [habs]
          exact le_min le_rfl ((div_le_one hL_pos).mpr (by exact_mod_cast hL))
        · have h1 := pathCounterexampleMetric_term_one r L hr hL i ⟨u, hu⟩ ⟨v, hv⟩
            (fun h ↦ huv_ne (congrArg Subtype.val h))
          change d u v = 1 at h1
          rw [h1]
          exact (div_le_one hL_pos).mpr (by exact_mod_cast hL)
    have hsum_ge : (T.edgeFinset.card : ℝ) * (1 / (L : ℝ)) ≤
        ∑ e ∈ T.edgeFinset, sym2Dist d e := by
      calc (T.edgeFinset.card : ℝ) * (1 / (L : ℝ))
          = ∑ _e ∈ T.edgeFinset, (1 / (L : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ e ∈ T.edgeFinset, sym2Dist d e := Finset.sum_le_sum hedge_ge
    have hcard : T.edgeFinset.card = (r - 1) * L := by
      have := hT.2.card_edgeFinset
      simp only [Fintype.card_fin] at this
      omega
    have hprod : (T.edgeFinset.card : ℝ) * (1 / (L : ℝ)) = ((r - 1 : ℕ) : ℝ) := by
      rw [hcard, Nat.cast_mul]
      field_simp
    have hreq_le : I.req i - 1 ≤ r - 1 := by
      fin_cases i <;> dsimp [I, pathCounterexampleInstance] <;> omega
    exact ((Nat.cast_le (α := ℝ)).mpr hreq_le).trans (hprod ▸ hsum_ge)
  have hobj : lpObj I d = ((r - 1 : ℕ) : ℝ) := pathCounterexampleMetric_lpObj r L hr hL
  have hopt : ∀ d', IsLiteralRelaxedLPFeasible I d' → lpObj I d ≤ lpObj I d' := by
    intro d' hd'
    obtain ⟨hd'_met, hd'_trees⟩ := (isLiteralRelaxedLPFeasible_iff I d').mp hd'
    have htree : (cliqueGraph I.G (I.terminals ⟨0, by omega⟩)).IsSpanningTree I.G :=
      ⟨le_cliqueGraph _ _, SimpleGraph.isTree_pathGraph_add_one ((r - 1) * L)⟩
    have hLP0 := hd'_trees ⟨0, by omega⟩ I.G htree
    have hobj_eq : lpObj I d' = ∑ᶠ e ∈ I.G.edgeSet, sym2Dist d' e := by
      rw [lpObj_eq_sum, ← I.G.coe_edgeFinset, finsum_mem_coe_finset]
      apply Finset.sum_congr rfl
      intro e _
      change (1 : ℝ) * sym2Dist d' e = sym2Dist d' e
      exact one_mul _
    rw [hobj, hobj_eq]
    simpa [I, pathCounterexampleInstance] using hLP0
  exact ⟨(isLiteralRelaxedLPOptimal_iff I d).mpr ⟨hd_feas, hopt⟩, hobj⟩

/-- **Exact Failure Probability Lower Bound on the Path Counterexample**: For any threshold
`0 < α ≤ 1`, scaling factor `κ ∈ {1, 2}` (covering both `d = d*` and `d = min (2 · d*) 1`),
`r ≥ 3`, and `L ≥ 1` with `κ / (L * α) ≤ 1 / 2`, the probability that group `0` of
`pathCounterexampleInstance r L` lies in fewer than `r` connected components after Algorithm
`alg:RRRC` is at least `1 - (1 - exp (-2 * κ / α)) ^ (r - 1)`. -/
theorem pathCounterexample_fail_prob_ge (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L)
    [Fintype (pathCounterexampleInstance r L hr hL).G.edgeSet]
    (κ : ℝ) (hκ : κ = 1 ∨ κ = 2) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hstep : κ / ((L : ℝ) * α) ≤ 1 / 2) :
    let I := pathCounterexampleInstance r L hr hL
    let d_used : Sym2 (Fin ((r - 1) * L + 1)) → ℝ :=
      if κ = 1 then sym2Dist (pathCounterexampleMetric r L)
      else sym2Dist (scaledMetric (pathCounterexampleMetric r L))
    1 - (1 - Real.exp (-2 * κ / α)) ^ (r - 1) ≤
      pmfProb (roundingDist I.G d_used α)
        {ω | terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 _))
          (I.terminals ⟨0, by omega⟩) < I.req ⟨0, by omega⟩} := by
  classical
  intro I d_used
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hκ_pos : 0 < κ := by rcases hκ with rfl | rfl <;> norm_num
  let p_val : ℝ := κ / ((L : ℝ) * α)
  have hp_nonneg : 0 ≤ p_val := by dsimp only [p_val]; positivity
  have hp_le_half : p_val ≤ 1 / 2 := hstep
  have hp_le1 : p_val ≤ 1 := by linarith
  -- Classify the edge set of `I.G` via `Fin (r - 1) × Fin L`.
  let mkEdge (j : Fin (r - 1)) (t : Fin L) : I.G.edgeFinset :=
    ⟨s(⟨j.1 * L + t.1, by have := seg_idx_lt j t.2; omega⟩,
       ⟨j.1 * L + t.1 + 1, by have := seg_idx_lt j t.2; omega⟩),
     by
       rw [SimpleGraph.mem_edgeFinset]
       change (SimpleGraph.pathGraph ((r - 1) * L + 1)).Adj _ _
       simp [SimpleGraph.pathGraph_adj]⟩
  have hmkEdge_bij : Function.Bijective (fun p : Fin (r - 1) × Fin L ↦ mkEdge p.1 p.2) := by
    constructor
    · rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ heq
      have hval := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have he : j₁.1 * L + t₁.1 = j₂.1 * L + t₂.1 := congrArg Fin.val h1
        have hj : j₁.1 = j₂.1 := by
          have hdiv := congrArg (· / L) he
          rw [mul_comm j₁.1 L, mul_comm j₂.1 L,
            Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt t₁.2, Nat.div_eq_of_lt t₂.2, add_zero, add_zero] at hdiv
          exact hdiv
        have ht : t₁.1 = t₂.1 := by
          have hmod := congrArg (· % L) he
          rw [mul_comm j₁.1 L, mul_comm j₂.1 L,
            Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt t₁.2, Nat.mod_eq_of_lt t₂.2] at hmod
          exact hmod
        exact Prod.ext (Fin.ext hj) (Fin.ext ht)
      · have h1' : j₁.1 * L + t₁.1 = j₂.1 * L + t₂.1 + 1 := congrArg Fin.val h1
        have h2' : j₁.1 * L + t₁.1 + 1 = j₂.1 * L + t₂.1 := congrArg Fin.val h2
        omega
    · intro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : (SimpleGraph.pathGraph ((r - 1) * L + 1)).Adj a b :=
          SimpleGraph.mem_edgeFinset.mp he
        rw [SimpleGraph.pathGraph_adj] at hadj
        have hmk : ∀ (k : ℕ) (_hk : k < (r - 1) * L),
            ∃ p : Fin (r - 1) × Fin L,
              (mkEdge p.1 p.2).1 = s(⟨k, by omega⟩, ⟨k + 1, by omega⟩) := by
          intro k hk
          let j : Fin (r - 1) := ⟨k / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          let t : Fin L := ⟨k % L, Nat.mod_lt _ (by omega)⟩
          refine ⟨(j, t), ?_⟩
          have hkt : j.1 * L + t.1 = k := by
            change k / L * L + k % L = k
            rw [mul_comm]
            exact Nat.div_add_mod k L
          dsimp only [mkEdge]
          congr 1 <;> apply Fin.ext <;> dsimp <;> omega
        rcases hadj with h | h
        · obtain ⟨p, hp⟩ := hmk a.1 (by have := b.2; omega)
          refine ⟨p, Subtype.ext ?_⟩
          rw [hp]
          congr 1; apply Fin.ext; dsimp; omega
        · obtain ⟨p, hp⟩ := hmk b.1 (by have := a.2; omega)
          refine ⟨p, Subtype.ext ?_⟩
          rw [hp, Sym2.eq_swap]
          congr 1; apply Fin.ext; dsimp; omega
  let edgeEquiv : Fin (r - 1) × Fin L ≃ I.G.edgeFinset :=
    Equiv.ofBijective (fun p ↦ mkEdge p.1 p.2) hmkEdge_bij
  -- Every edge of `I.G` has exact inclusion probability `p_val = κ / (L * α)`.
  have hprob_eq : ∀ e : I.G.edgeFinset, ((edgeCutProb d_used α e.1 : NNReal) : ℝ) = p_val := by
    intro e
    obtain ⟨⟨j, t⟩, rfl⟩ := edgeEquiv.surjective e
    have hmet : IsBoundedSemiMetric (pathCounterexampleMetric r L) :=
      ((isRelaxedLPFeasible_iff _ _).mp
        ((isRelaxedLPOptimal_iff _ _).mp
          (pathCounterexampleMetric_isRelaxedLPOptimal r L hr hL).1).1).1
    have hraw : pathCounterexampleMetric r L
        ⟨j.1 * L + t.1, by have := seg_idx_lt j t.2; omega⟩
        ⟨j.1 * L + t.1 + 1, by have := seg_idx_lt j t.2; omega⟩ = 1 / (L : ℝ) := by
      unfold pathCounterexampleMetric
      dsimp only
      have hsub : ((j.1 * L + t.1 : ℕ) : ℝ) - ((j.1 * L + t.1 + 1 : ℕ) : ℝ) = -1 := by
        push_cast; ring
      rw [hsub, abs_neg, abs_one]
      exact min_eq_left ((div_le_one hL_pos).mpr (by exact_mod_cast hL))
    have hd_val : d_used (edgeEquiv (j, t)).1 = κ / (L : ℝ) := by
      dsimp only [d_used, edgeEquiv, Equiv.ofBijective_apply, mkEdge]
      rcases hκ with rfl | rfl
      · simp only [↓reduceIte]
        rw [hmet.sym2Dist_mk, hraw]
      · have hne : (2 : ℝ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte]
        rw [hmet.scaledMetric.sym2Dist_mk, scaledMetric_apply, hraw]
        have h2L_le1 : 2 * (1 / (L : ℝ)) ≤ 1 := by
          have h1 : 2 / ((L : ℝ) * α) ≤ 1 / 2 := hstep
          have h2 : (2 : ℝ) ≤ (1 / 2) * ((L : ℝ) * α) := (div_le_iff₀ (by positivity)).mp h1
          have h3 : (2 : ℝ) ≤ (L : ℝ) := by nlinarith
          have h4 : 2 / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr h3
          rwa [mul_one_div]
        rw [min_eq_left h2L_le1]
        ring
    rw [edgeCutProb_coe_eq (by rw [hd_val]; positivity) hα, hd_val]
    have hdiv : κ / (L : ℝ) / α = p_val := by
      dsimp only [p_val]
      rw [div_div]
    rw [hdiv, min_eq_right hp_le1]
  -- Define the event `Good` that every length-`L` segment between consecutive `S₀`-terminals
  -- contains at least one cut edge.
  let Good : Set (I.G.edgeFinset → Bool) :=
    {ω | ∀ j : Fin (r - 1), ∃ t : Fin L, ω (edgeEquiv (j, t)) = true}
  have hcompl_sub :
      Goodᶜ ⊆
        {ω | terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 _))
          (I.terminals ⟨0, by omega⟩) < I.req ⟨0, by omega⟩} := by
    intro ω hnot
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    let C : Set (Sym2 (Fin ((r - 1) * L + 1))) := (cutOfOutcome I.G ω : Set (Sym2 _))
    let u : Fin ((r - 1) * L + 1) :=
      ⟨j.1 * L, by have := Nat.mul_le_mul_right L (by omega : j.1 ≤ r - 1); omega⟩
    let v : Fin ((r - 1) * L + 1) :=
      ⟨(j.1 + 1) * L, by have := Nat.mul_le_mul_right L (by omega : j.1 + 1 ≤ r - 1); omega⟩
    have huS : u ∈ I.terminals ⟨0, by omega⟩ := by
      change u ∈ Finset.univ.image _
      refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    have hvS : v ∈ I.terminals ⟨0, by omega⟩ := by
      change v ∈ Finset.univ.image _
      refine Finset.mem_image.mpr ⟨⟨j.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    have huv_ne : u ≠ v := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [u, v] at hv
      have : j.1 * L + L = (j.1 + 1) * L := by ring
      omega
    -- Reachability along the uncut segment `j`.
    have hreach_step : ∀ m : ℕ, ∀ hm : m ≤ L,
        (I.G.deleteEdges C).Reachable u
          ⟨j.1 * L + m, by have := seg_idx_le j hm; omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        let t : Fin L := ⟨k, by omega⟩
        have hnotcut : (edgeEquiv (j, t)).1 ∉ C := by
          intro hmem
          have hmem' : (edgeEquiv (j, t)).1 ∈ cutOfOutcome I.G ω := Finset.mem_coe.mp hmem
          have htrue : ω (edgeEquiv (j, t)) = true :=
            (mem_cutOfOutcome_iff I.G ω (edgeEquiv (j, t))).mp hmem'
          exact hj t htrue
        have hadj_del :
            (I.G.deleteEdges C).Adj
              ⟨j.1 * L + k, by have := seg_idx_lt j (by omega : k < L); omega⟩
              ⟨j.1 * L + (k + 1), by have := seg_idx_le j hk; omega⟩ := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨?_, ?_⟩
          · change (SimpleGraph.pathGraph ((r - 1) * L + 1)).Adj _ _
            rw [SimpleGraph.pathGraph_adj]
            left
            dsimp
            omega
          · have hedge_eq :
                s((⟨j.1 * L + k, by have := seg_idx_lt j (by omega : k < L); omega⟩ :
                    Fin ((r - 1) * L + 1)),
                  (⟨j.1 * L + (k + 1), by have := seg_idx_le j hk; omega⟩ :
                    Fin ((r - 1) * L + 1))) = (edgeEquiv (j, t)).1 := by
              dsimp only [edgeEquiv, Equiv.ofBijective_apply, mkEdge, t]
              congr 1
            rwa [hedge_eq]
        exact hprev.trans hadj_del.reachable
    have hreach : (I.G.deleteEdges C).Reachable u v := by
      have hL_reach := hreach_step L le_rfl
      have hveq : (⟨j.1 * L + L, Nat.lt_succ_of_le (seg_idx_le j (le_refl L))⟩ :
          Fin ((r - 1) * L + 1)) = v := by
        apply Fin.ext; dsimp [v]; ring
      rwa [hveq] at hL_reach
    let S := I.terminals ⟨0, by omega⟩
    let f := (I.G.deleteEdges C).connectedComponentMk
    have hcomp_eq : f u = f v := SimpleGraph.ConnectedComponent.eq.mpr hreach
    rw [Set.mem_ofPred_eq, terminalComponentCount_eq_card_image]
    have himg_sub : S.image f ⊆ (S.erase v).image f := by
      intro c hc
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hc
      by_cases hxv : x = v
      · rw [hxv, ← hcomp_eq]
        exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨huv_ne, huS⟩)
      · exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hxv, hxS⟩)
    have hS_card : S.card = r := by
      dsimp only [S, I, pathCounterexampleInstance]
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (congrArg Fin.val hab))
    have hcard_lt : (S.image f).card < r := by
      calc (S.image f).card
          ≤ ((S.erase v).image f).card := Finset.card_le_card himg_sub
        _ ≤ (S.erase v).card := Finset.card_image_le
        _ = S.card - 1 := Finset.card_erase_of_mem hvS
        _ = r - 1 := by rw [hS_card]
        _ < r := by omega
    exact hcard_lt
  -- Compute `pmfProb (roundingDist I.G d_used α) Good = (1 - (1 - p_val) ^ L) ^ (r - 1)`.
  let w : Bool → ℝ := fun b ↦ if b = true then p_val else 1 - p_val
  have hbern_real : ∀ (e : I.G.edgeFinset) (b : Bool),
      (bernoulliPMF (edgeCutProb d_used α e.1) (edgeCutProb_le_one d_used α e.1) b).toReal =
        w b := by
    intro e b
    rw [bernoulliPMF_apply]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_toReal, w]
      rw [NNReal.coe_sub (edgeCutProb_le_one d_used α e.1), NNReal.coe_one, hprob_eq e]
    · simp only [↓reduceIte, ENNReal.coe_toReal, hprob_eq e, w]
  let fnEquiv : (Fin (r - 1) → Fin L → Bool) ≃ (I.G.edgeFinset → Bool) :=
    (Equiv.curry (Fin (r - 1)) (Fin L) Bool).symm.trans
      (Equiv.arrowCongr edgeEquiv (Equiv.refl Bool))
  have hfnEquiv_apply : ∀ (f : Fin (r - 1) → Fin L → Bool) (j : Fin (r - 1)) (t : Fin L),
      fnEquiv f (edgeEquiv (j, t)) = f j t := by
    intro f j t
    simp [fnEquiv]
  have hpmf_good :
      pmfProb (roundingDist I.G d_used α) Good = (1 - (1 - p_val) ^ L) ^ (r - 1) := by
    rw [pmfProb_eq_sum, Finset.sum_filter]
    rw [← Fintype.sum_equiv fnEquiv _ _ (fun _ ↦ rfl)]
    have hterm : ∀ f : Fin (r - 1) → Fin L → Bool,
        (if fnEquiv f ∈ Good then (roundingDist I.G d_used α (fnEquiv f)).toReal else 0) =
          ∏ j : Fin (r - 1),
            if ∃ t : Fin L, f j t = true then ∏ t : Fin L, w (f j t) else 0 := by
      intro f
      have hmass :
          (roundingDist I.G d_used α (fnEquiv f)).toReal =
            ∏ j : Fin (r - 1), ∏ t : Fin L, w (f j t) := by
        rw [roundingDist_apply, ENNReal.toReal_prod]
        simp_rw [hbern_real]
        rw [← Fintype.prod_equiv edgeEquiv _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro j _
        apply Finset.prod_congr rfl
        intro t _
        rw [hfnEquiv_apply]
      have hmem : fnEquiv f ∈ Good ↔ ∀ j : Fin (r - 1), ∃ t : Fin L, f j t = true := by
        simp only [Good, Set.mem_ofPred_eq, hfnEquiv_apply]
      by_cases hgood : ∀ j : Fin (r - 1), ∃ t : Fin L, f j t = true
      · have hgood' : fnEquiv f ∈ Good := hmem.mpr hgood
        simp only [hgood', ↓reduceIte, hmass]
        apply Finset.prod_congr rfl
        intro j _
        simp only [hgood j, ↓reduceIte]
      · have hnotgood' : fnEquiv f ∉ Good := mt hmem.mp hgood
        simp only [hnotgood', ↓reduceIte]
        push Not at hgood
        obtain ⟨j₀, hj₀⟩ := hgood
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hnotex : ¬∃ t : Fin L, f j₀ t = true := by
          push Not
          exact hj₀
        simp only [hnotex, ↓reduceIte]
    simp_rw [hterm]
    rw [← Fintype.prod_sum
      (f := fun (_ : Fin (r - 1)) (g : Fin L → Bool) ↦
        if ∃ t : Fin L, g t = true then ∏ t : Fin L, w (g t) else 0)]
    have hinner :
        (∑ g : Fin L → Bool,
          if ∃ t : Fin L, g t = true then ∏ t : Fin L, w (g t) else 0) =
          1 - (1 - p_val) ^ L := by
      have htot : ∑ g : Fin L → Bool, ∏ t : Fin L, w (g t) = 1 := by
        rw [← Fintype.prod_sum (f := fun (_ : Fin L) (b : Bool) ↦ w b)]
        have hbool : ∑ b : Bool, w b = 1 := by
          rw [Fintype.sum_bool]
          dsimp only [w]
          simp only [↓reduceIte, Bool.false_eq_true]
          ring
        simp_rw [hbool]
        exact Finset.prod_const_one
      let allFalse : Fin L → Bool := fun _ ↦ false
      have hsplit :
          (∑ g : Fin L → Bool, ∏ t : Fin L, w (g t)) =
            (∏ t : Fin L, w (allFalse t)) +
              ∑ g ∈ Finset.univ.erase allFalse, ∏ t : Fin L, w (g t) :=
        (Finset.add_sum_erase Finset.univ (fun g : Fin L → Bool ↦ ∏ t : Fin L, w (g t))
          (Finset.mem_univ allFalse)).symm
      have hfalse_val : (∏ t : Fin L, w (allFalse t)) = (1 - p_val) ^ L := by
        simp [allFalse, w]
      have hgood_sum :
          (∑ g : Fin L → Bool,
            if ∃ t : Fin L, g t = true then ∏ t : Fin L, w (g t) else 0) =
            ∑ g ∈ Finset.univ.erase allFalse, ∏ t : Fin L, w (g t) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr _ (fun _ _ ↦ rfl)
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro ⟨t, ht⟩ hEq
          have : g t = false := congrFun hEq t
          rw [ht] at this
          cases this
        · intro hne
          by_contra hall
          push Not at hall
          apply hne
          funext t
          cases hgt : g t
          · rfl
          · exact absurd hgt (hall t)
      rw [hgood_sum]
      linarith
    simp [hinner]
  -- Lower bound `(1 - p_val) ^ L ≥ exp (-2 * κ / α)` using `exp_neg_two_mul_le_one_sub`.
  have hexp_bound : Real.exp (-2 * κ / α) ≤ (1 - p_val) ^ L := by
    have h1 : Real.exp (-2 * p_val) ≤ 1 - p_val := exp_neg_two_mul_le_one_sub hp_nonneg hp_le_half
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 L
    rw [← Real.exp_nat_mul] at hpow
    have harg : (L : ℝ) * (-2 * p_val) = -2 * κ / α := by
      dsimp only [p_val]
      field_simp
    rwa [harg] at hpow
  have hbase_nonneg : 0 ≤ 1 - (1 - p_val) ^ L := by
    have h1 : (1 - p_val) ^ L ≤ 1 ^ L := pow_le_pow_left₀ (by linarith) (by linarith) L
    simp only [one_pow] at h1
    linarith
  have hpow_le : (1 - (1 - p_val) ^ L) ^ (r - 1) ≤ (1 - Real.exp (-2 * κ / α)) ^ (r - 1) :=
    pow_le_pow_left₀ hbase_nonneg (by linarith) (r - 1)
  have hcompl_prob : pmfProb (roundingDist I.G d_used α) Goodᶜ =
      1 - (1 - (1 - p_val) ^ L) ^ (r - 1) := by
    rw [pmfProb_compl, hpmf_good]
  calc 1 - (1 - Real.exp (-2 * κ / α)) ^ (r - 1)
      ≤ 1 - (1 - (1 - p_val) ^ L) ^ (r - 1) := by linarith
    _ = pmfProb (roundingDist I.G d_used α) Goodᶜ := hcompl_prob.symm
    _ ≤ pmfProb (roundingDist I.G d_used α)
          {ω | terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 _))
            (I.terminals ⟨0, by omega⟩) < I.req ⟨0, by omega⟩} :=
        pmfProb_mono _ hcompl_sub

/-- **Refutation of Lemma `lem:anygroupsat`** (`main.tex:486-489`):
For every constant `c ≥ 4`, every scaling choice `κ ∈ {1, 2}` (covering both the unscaled
optimal metric `d = d*` and the rescaled metric `d = min (2 · d*) 1`), and every `ε > 0`, there
exist `r ≥ 3` and `L ≥ 1` such that on the connected simple path instance
`I = pathCounterexampleInstance r L` (`τ(G) = 1`, `g = 3`, `σ = 3`) with exact optimal
`Relaxed LP` solution `d* = pathCounterexampleMetric r L` and `α = 1 / (c · log σ)`:
1. Algorithm `alg:RRRC` fails to separate terminal group `S₀` into `r₀ = r` connected components
   with probability strictly greater than `1 - ε`, and
2. This failure probability strictly exceeds the upper bound `1 / σ ^ (c / 2 - 1)` claimed in
   Lemma `lem:anygroupsat`. -/
theorem lem_anygroupsat_disproof {c : ℝ} (hc : 4 ≤ c) (κ : ℝ) (hκ : κ = 1 ∨ κ = 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L),
      let I := pathCounterexampleInstance r L hr hL
      let _ : Fintype I.G.edgeSet := Fintype.ofFinite _
      let d_star := pathCounterexampleMetric r L
      let d_used : Sym2 (Fin ((r - 1) * L + 1)) → ℝ :=
        if κ = 1 then sym2Dist d_star else sym2Dist (scaledMetric d_star)
      let σ : ℕ := sigma I.G I.terminals
      let α : ℝ := 1 / (c * Real.log (σ : ℝ))
      I.G.Connected ∧
      spanningTreeCount I.G = 1 ∧
      σ = 3 ∧
      IsRelaxedLPOptimal I d_star ∧
      1 - ε < pmfProb (roundingDist I.G d_used α)
        {ω | terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 _))
          (I.terminals ⟨0, by omega⟩) < I.req ⟨0, by omega⟩} ∧
      1 / (σ : ℝ) ^ (c / 2 - 1) < pmfProb (roundingDist I.G d_used α)
        {ω | terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 _))
          (I.terminals ⟨0, by omega⟩) < I.req ⟨0, by omega⟩} := by
  have hκ_pos : 0 < κ := by rcases hκ with rfl | rfl <;> norm_num
  let α : ℝ := 1 / (c * Real.log (3 : ℝ))
  have hα_props := alpha_bounds_and_exp (by omega : 3 ≤ 3) hc
  have hα0 : 0 < α := hα_props.1
  have hα4 : α ≤ 1 / 4 := hα_props.2.1
  have hα1 : α ≤ 1 := by linarith
  -- Choose `L` so that `κ / (L * α) ≤ 1 / 2`.
  let L : ℕ := max 1 (Nat.ceil (2 * κ / α))
  have hL : 1 ≤ L := le_max_left 1 _
  have hL_ge : 2 * κ / α ≤ (L : ℝ) :=
    (Nat.le_ceil (2 * κ / α)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * κ / α)))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hstep : κ / ((L : ℝ) * α) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : 2 * κ ≤ (L : ℝ) * α := (div_le_iff₀ hα0).mp hL_ge
    linarith
  -- Choose `r` so that `(1 - exp (-2 κ / α)) ^ (r - 1) < min ε (1 - 1 / 3 ^ (c / 2 - 1))`.
  let q : ℝ := Real.exp (-2 * κ / α)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < 2 * κ / α := by positivity
    have hneg : -2 * κ / α = -(2 * κ / α) := by ring
    linarith
  have h3pow : (3 : ℝ) ≤ (3 : ℝ) ^ (c / 2 - 1) := by
    calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ ≤ (3 : ℝ) ^ (c / 2 - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hinv_lt1 : 1 / (3 : ℝ) ^ (c / 2 - 1) < 1 := by
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (c / 2 - 1) := by linarith
    rw [div_lt_one hpos]
    linarith
  let δ : ℝ := min ε (1 - 1 / (3 : ℝ) ^ (c / 2 - 1))
  have hδ_pos : 0 < δ := lt_min hε (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ_pos (by linarith : 1 - q < 1)
  let r : ℕ := max 3 (m + 1)
  have hr : 3 ≤ r := le_max_left 3 _
  have hm_le : m ≤ r - 1 := by
    have : m + 1 ≤ r := le_max_right 3 (m + 1)
    omega
  have hpow_lt : (1 - q) ^ (r - 1) < δ :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) hm_le).trans_lt hm
  refine ⟨r, L, hr, hL, ?_⟩
  dsimp only
  let _ : Fintype (pathCounterexampleInstance r L hr hL).G.edgeSet := Fintype.ofFinite _
  obtain ⟨hconn, htau⟩ := pathCounterexample_connected_and_tau r L hr hL
  have hsig : sigma (pathCounterexampleInstance r L hr hL).G
      (pathCounterexampleInstance r L hr hL).terminals = 3 :=
    pathCounterexample_sigma r L hr hL
  have hopt := (pathCounterexampleMetric_isRelaxedLPOptimal r L hr hL).1
  have hfail := pathCounterexample_fail_prob_ge r L hr hL κ hκ hα0 hα1 hstep
  rw [hsig]
  have hα_eq : (1 : ℝ) / (c * Real.log ((3 : ℕ) : ℝ)) = α := by
    dsimp only [α]
    norm_num
  rw [hα_eq]
  have hδ_le_eps : δ ≤ ε := min_le_left _ _
  have hδ_le_bd : δ ≤ 1 - 1 / (3 : ℝ) ^ (c / 2 - 1) := min_le_right _ _
  refine ⟨hconn, htau, rfl, hopt, ?_, ?_⟩
  · linarith [hfail]
  · have hcast3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hcast3]
    linarith [hfail]

/-- **Refutation of Lemma `lem:anygroupsat` under the Literal `Relaxed LP` (`main.tex:399`)**:
The exact same path counterexample witness `d* = pathCounterexampleMetric r L` is also optimal for
`IsLiteralRelaxedLPOptimal` (`G_{S_i}` spanning trees), so the failure probability lower bound holds
under both the literal and repaired LP formulations. -/
theorem lem_anygroupsat_disproof_literal_lp {c : ℝ} (hc : 4 ≤ c) (κ : ℝ) (hκ : κ = 1 ∨ κ = 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r L : ℕ) (hr : 3 ≤ r) (hL : 1 ≤ L),
      let I := pathCounterexampleInstance r L hr hL
      let _ : Fintype I.G.edgeSet := Fintype.ofFinite _
      let d_star := pathCounterexampleMetric r L
      let d_used : Sym2 (Fin ((r - 1) * L + 1)) → ℝ :=
        if κ = 1 then sym2Dist d_star else sym2Dist (scaledMetric d_star)
      let σ : ℕ := sigma I.G I.terminals
      let α : ℝ := 1 / (c * Real.log (σ : ℝ))
      I.G.Connected ∧
      spanningTreeCount I.G = 1 ∧
      σ = 3 ∧
      IsLiteralRelaxedLPOptimal I d_star ∧
      1 - ε < pmfProb (roundingDist I.G d_used α)
        {ω | terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 _))
          (I.terminals ⟨0, by omega⟩) < I.req ⟨0, by omega⟩} ∧
      1 / (σ : ℝ) ^ (c / 2 - 1) < pmfProb (roundingDist I.G d_used α)
        {ω | terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 _))
          (I.terminals ⟨0, by omega⟩) < I.req ⟨0, by omega⟩} := by
  obtain ⟨r, L, hr, hL, hconn, htau, hsig, _, h1, h2⟩ := lem_anygroupsat_disproof hc κ hκ hε
  exact ⟨r, L, hr, hL, hconn, htau, hsig,
    (pathCounterexampleMetric_isLiteralRelaxedLPOptimal r L hr hL).1, h1, h2⟩

/-- **Non-Vacuity Witness for the Standing Hypotheses of `lem:anygroupsat`**:
The path counterexample at `r = 3`, `L = 1`, `c = 4` concretely satisfies every standing
hypothesis (connected graph, `τ(G) = 1`, `σ(G, S) = 3`, exact optimal `Relaxed LP` solution,
non-degenerate `r₀ = 3`, `|E(G)| = 2`). -/
theorem lem_anygroupsat_standing_hypotheses_nonvacuous :
    ∃ (I : RequirementCutInstance (Fin 3) 3) (d_star : Fin 3 → Fin 3 → ℝ),
      I.G.Connected ∧
      spanningTreeCount I.G = 1 ∧
      sigma I.G I.terminals = 3 ∧
      IsRelaxedLPOptimal I d_star ∧
      I.req ⟨0, by omega⟩ = 3 := by
  refine ⟨pathCounterexampleInstance 3 1 (by omega) (by omega),
    pathCounterexampleMetric 3 1, ?_, ?_, ?_, ?_, rfl⟩
  · exact (pathCounterexample_connected_and_tau 3 1 (by omega) (by omega)).1
  · exact (pathCounterexample_connected_and_tau 3 1 (by omega) (by omega)).2
  · exact pathCounterexample_sigma 3 1 (by omega) (by omega)
  · exact (pathCounterexampleMetric_isRelaxedLPOptimal 3 1 (by omega) (by omega)).1

/-- **Non-Vacuity Witness for `steiner_multicut_rounding_guarantee`**:
A concrete non-degenerate Steiner Multicut instance on `P₃` (`Fin 3`, `g = 3` terminal pairs,
`r_i = 2` for all `i`, `σ(G, S) = 3`, `c = 4`) jointly satisfies every hypothesis of
`steiner_multicut_rounding_guarantee`. -/
theorem steiner_multicut_rounding_nonvacuous :
    ∃ (I : RequirementCutInstance (Fin 3) 3) (d : Fin 3 → Fin 3 → ℝ),
      I.G.Connected ∧
      IsRelaxedLPFeasible I d ∧
      (∀ i : Fin 3, I.req i = 2) ∧
      3 ≤ sigma I.G I.terminals := by
  classical
  let I : RequirementCutInstance (Fin 3) 3 :=
    { G := SimpleGraph.pathGraph 3
      cost := fun _ ↦ 1
      cost_nonneg := fun _ ↦ zero_le_one
      terminals := fun i ↦
        match i with
        | ⟨0, _⟩ => {⟨0, by omega⟩, ⟨1, by omega⟩}
        | ⟨1, _⟩ => {⟨1, by omega⟩, ⟨2, by omega⟩}
        | ⟨2, _⟩ => {⟨0, by omega⟩, ⟨2, by omega⟩}
      req := fun _ ↦ 2
      two_le_req := fun _ ↦ le_rfl
      req_le_card := by
        intro i
        fin_cases i <;> dsimp <;> rw [Finset.card_pair] <;> decide }
  let d : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
  have hmet : IsBoundedSemiMetric d :=
    { self_eq_zero := fun u ↦ by simp [d]
      symm := fun u v ↦ by
        dsimp only [d]
        by_cases h : u = v
        · simp [h]
        · have h' : v ≠ u := Ne.symm h
          simp [h, h']
      nonneg := fun u v ↦ by dsimp only [d]; split_ifs <;> norm_num
      le_one := fun u v ↦ by dsimp only [d]; split_ifs <;> norm_num
      triangle := fun u v w ↦ by
        dsimp only [d]
        by_cases huv : u = v <;> by_cases hvw : v = w <;> by_cases huw : u = w <;> simp_all }
  have hfeas : IsRelaxedLPFeasible I d := by
    rw [isRelaxedLPFeasible_iff]
    refine ⟨hmet, fun i T hT ↦ ?_⟩
    rw [← T.coe_edgeFinset, finsum_mem_coe_finset]
    have hsum1 : ∑ e ∈ T.edgeFinset, sym2Dist d (Sym2.map Subtype.val e) =
        (T.edgeFinset.card : ℝ) := by
      calc ∑ e ∈ T.edgeFinset, sym2Dist d (Sym2.map Subtype.val e)
          = ∑ _e ∈ T.edgeFinset, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
              have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
              have hne : a.1 ≠ b.1 := fun h ↦ hab.ne (Subtype.ext h)
              change sym2Dist d s(a.1, b.1) = 1
              rw [hmet.sym2Dist_mk]
              simp [d, hne]
        _ = (T.edgeFinset.card : ℝ) := by simp
    rw [hsum1]
    have hcard := hT.card_edgeFinset
    have hterm_card : (I.terminals i).card = 2 := by
      fin_cases i <;> dsimp [I] <;> rw [Finset.card_pair] <;> decide
    have hT_eq : T.edgeFinset.card = 1 := by
      rw [Fintype.card_coe, hterm_card] at hcard
      omega
    rw [hT_eq]
    norm_num [I]
  have htree : I.G.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
  have hge_one : ∀ i : Fin 3, 1 ≤ minimalSteinerTreeCount I.G (I.terminals i) := by
    intro i
    let Ttop : I.G.Subgraph := ⊤
    have hiso : Ttop.coe ≃g I.G := SimpleGraph.Subgraph.topIso
    have hTtop : IsSteinerTree I.G (I.terminals i) Ttop :=
      (isSteinerTree_iff _ _ _).mpr ⟨hiso.isTree_iff.mpr htree, fun _ _ ↦ trivial⟩
    obtain ⟨T', _, hT'min⟩ := exists_minimalSteinerTree_le (I.terminals_nonempty i) hTtop
    rw [minimalSteinerTreeCount_eq_natCard]
    exact Nat.card_pos_iff.mpr ⟨⟨T', hT'min⟩, inferInstance⟩
  have hsig : 3 ≤ sigma I.G I.terminals := by
    rw [sigma_eq_sum]
    calc 3 = ∑ _i : Fin 3, 1 := by simp
      _ ≤ ∑ i : Fin 3, minimalSteinerTreeCount I.G (I.terminals i) :=
          Finset.sum_le_sum fun i _ ↦ hge_one i
  exact ⟨I, d, htree.connected, hfeas, fun _ ↦ rfl, hsig⟩

end DisproofOfLemmaAnyGroupSat

end Papers.arxiv_2505_21433
