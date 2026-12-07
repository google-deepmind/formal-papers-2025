module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel, "Network
   connectivity analysis via shortest paths", arXiv:2509.03230 (v2),
   https://arxiv.org/abs/2509.03230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03230.EdgeRemoval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Braess-Type Connectivity Increase Witness

Worked 5-node network examples and Braess-type edge-removal witness from Silvia Noschese and
Lothar Reichel, *"Network connectivity analysis via shortest paths"* (`arXiv:2509.03230v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Example 1 (`\label{ex1}`, Figure 1, lines 624–713)**: `example1Digraph : Digraph (Fin 5)`
   (`12` arcs, vertices `0..4` for nodes `1..5`), degrees, `L^{(1)}, C^{(1)}, L, C`, diameter `2`,
   global efficiency `4 / 5`, global connectivity `7 / 8`, `1`-connectivity `3 / 5`, and Figure 1
   centralities `(\hat{b}_{ij}, \hat{h}_{ij})` for all `12` edges (`ex1_2.pdf`, `ex1_3.pdf`).
2. **Table 1, Example 2 (`\label{ex2}`, lines 715–825), and Braess Witness**: strong
connectivity, diameter, `c^{(2)}, c^{(3)}, c`, and `e^{(2)}, e^{(3)},
   e` for all `12` graphs `example1Digraph.deleteArc i j`, disconnection at `(4, 2)`
   (`\mathcal{G}_{53}`), Braess increase at `(2, 1)` (`\mathcal{G}_{32}`), Proposition 11, and
   Example 2 comparisons across all `12` arcs.

Source correspondence: `paperR5_after_galley_proof.tex`
(`arXiv:2509.03230v2`), lines 624–825. Source discrepancies: None.
-/

public section

open Finset

namespace Papers.arxiv_2509_03230

/-! ### Computable `Fin 5` Path, Distance, Diameter, and Global Metric Verifier -/

section Fin5Verifier

private def fin5Pow (adj : Fin 5 → Fin 5 → Bool) : ℕ → Fin 5 → Fin 5 → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v =>
      let s (w : Fin 5) := if adj u w then fin5Pow adj k w v else 0
      s 0 + s 1 + s 2 + s 3 + s 4

private lemma fin5Pow_eq_adjMatrix_pow (adj : Fin 5 → Fin 5 → Bool) (D : Digraph (Fin 5))
    (hD : ∀ a b, D.Adj a b ↔ adj a b = true) :
    ∀ (k : ℕ) (u v : Fin 5), ((D.adjMatrix ℕ) ^ k) u v = fin5Pow adj k u v := by
  classical
  intro k; induction k with
  | zero => intro u v; simp [Matrix.one_apply, fin5Pow]
  | succ k ih =>
    intro u v; rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_five]
    have hterm : ∀ w : Fin 5,
        (D.adjMatrix ℕ u w) * ((D.adjMatrix ℕ ^ k) w v) =
          if adj u w then fin5Pow adj k w v else 0 := fun w ↦ by
      rw [D.adjMatrix_apply, ih w v]; cases h : adj u w <;> simp [hD u w, h]
    simp only [hterm, fin5Pow]

private def fin5Spec (adj : Fin 5 → Fin 5 → Bool) (u v : Fin 5) : Option (ℕ × ℕ) :=
  if u = v then some (0, 1)
  else let p1 := fin5Pow adj 1 u v; if 0 < p1 then some (1, p1)
  else let p2 := fin5Pow adj 2 u v; if 0 < p2 then some (2, p2)
  else let p3 := fin5Pow adj 3 u v; if 0 < p3 then some (3, p3)
  else let p4 := fin5Pow adj 4 u v; if 0 < p4 then some (4, p4) else none

private lemma fin5Spec_pos_step (adj : Fin 5 → Fin 5 → Bool) (D : Digraph (Fin 5))
    (hD : ∀ a b, D.Adj a b ↔ adj a b = true) {u v : Fin 5} (hne : u ≠ v) {q : ℕ}
    (hzero : ∀ r : ℕ, 1 ≤ r → r < q → fin5Pow adj r u v = 0) (hp : 0 < fin5Pow adj q u v) :
    D.edist u v = (q : ℕ∞) ∧
      (∀ K : ℕ, kPathLength D K u v = if q ≤ K then (q : ℕ∞) else ⊤) ∧
      (∀ K : ℕ, kPathCounter D K u v = if q ≤ K then fin5Pow adj q u v else 0) := by
  have hzero' : ∀ r : ℕ, 1 ≤ r → r < q → ((D.adjMatrix ℕ) ^ r) u v = 0 := fun r hr1 hrq ↦ by
    rw [fin5Pow_eq_adjMatrix_pow adj D hD]; exact hzero r hr1 hrq
  obtain ⟨hed, _, hge⟩ := kPathLength_kPathCounter_of_first_nonzero D hne hzero'
    (fin5Pow_eq_adjMatrix_pow adj D hD q u v) hp
  refine ⟨hed, fun K ↦ ?_, fun K ↦ ?_⟩ <;> by_cases hqK : q ≤ K
  · simp only [hqK, ↓reduceIte]; exact (hge K hqK).1
  · simp only [hqK, ↓reduceIte]
    exact kPathLength_of_gt (by rw [hed]; exact Nat.cast_lt.mpr (by omega))
  · simp only [hqK, ↓reduceIte]; exact (hge K hqK).2
  · simp only [hqK, ↓reduceIte]
    exact kPathCounter_of_gt (by rw [hed]; exact Nat.cast_lt.mpr (by omega))

private lemma fin5Spec_sound (adj : Fin 5 → Fin 5 → Bool) (D : Digraph (Fin 5))
    (hD : ∀ a b, D.Adj a b ↔ adj a b = true) (u v : Fin 5) :
    D.edist u v = (match fin5Spec adj u v with | none => ⊤ | some (q, _) => (q : ℕ∞)) ∧
      (∀ K : ℕ, kPathLength D K u v = match fin5Spec adj u v with
        | none => ⊤ | some (q, _) => if q ≤ K then (q : ℕ∞) else ⊤) ∧
      (∀ K : ℕ, kPathCounter D K u v = match fin5Spec adj u v with
        | none => 0 | some (q, p) => if q ≤ K then p else 0) := by
  by_cases huv : u = v; · subst huv; simp [fin5Spec]
  by_cases h1 : 0 < fin5Pow adj 1 u v
  · simp only [fin5Spec, huv, ↓reduceIte, h1]
    exact fin5Spec_pos_step adj D hD huv (fun _ _ _ ↦ by omega) h1
  by_cases h2 : 0 < fin5Pow adj 2 u v
  · simp only [fin5Spec, huv, ↓reduceIte, h1, h2]
    exact fin5Spec_pos_step adj D hD huv (fun r _ _ ↦ by rw [show r = 1 by omega]; omega) h2
  by_cases h3 : 0 < fin5Pow adj 3 u v
  · simp only [fin5Spec, huv, ↓reduceIte, h1, h2, h3]
    exact fin5Spec_pos_step adj D hD huv
      (fun r _ _ ↦ by rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> omega) h3
  by_cases h4 : 0 < fin5Pow adj 4 u v
  · simp only [fin5Spec, huv, ↓reduceIte, h1, h2, h3, h4]
    exact fin5Spec_pos_step adj D hD huv (fun r _ _ ↦ by
      rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl <;> omega) h4
  simp only [fin5Spec, huv, ↓reduceIte, h1, h2, h3, h4]
  have hzero : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ((D.adjMatrix ℕ) ^ r) u v = 0 := fun r _ _ ↦ by
    rw [fin5Pow_eq_adjMatrix_pow adj D hD]
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl <;> omega
  have hpath : pathLength D u v = ⊤ := (prop_fnnz2_of_forall_zero D (K := 4) huv hzero).1
  rw [pathLength_eq_edist] at hpath
  exact ⟨hpath, fun K ↦ kPathLength_of_gt (by rw [hpath]; exact ENat.natCast_lt_top K),
    fun K ↦ kPathCounter_of_gt (by rw [hpath]; exact ENat.natCast_lt_top K)⟩

private lemma fin5Spec_bounds {adj : Fin 5 → Fin 5 → Bool} {i j : Fin 5} (hne : i ≠ j)
    {q p : ℕ} (h : fin5Spec adj i j = some (q, p)) : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  simp only [fin5Spec, hne, ↓reduceIte] at h
  split_ifs at h <;> cases h <;> decide

private def optionMax : Option ℕ → Option ℕ → Option ℕ
  | none, _ => none | _, none => none | some a, some b => some (max a b)
private def optToENat : Option ℕ → ℕ∞ | none => ⊤ | some n => n
private lemma optToENat_optionMax (x y : Option ℕ) :
    optToENat (optionMax x y) = max (optToENat x) (optToENat y) := by
  cases x with
  | none => cases y <;> simp [optionMax, optToENat]
  | some a => cases y with
    | none => simp [optionMax, optToENat]
    | some b =>
      rcases le_total a b with h | h
      · simp [optionMax, optToENat, max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
      · simp [optionMax, optToENat, max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]

private lemma iSup_fin5_eq (g : Fin 5 → ℕ∞) :
    ⨆ i : Fin 5, g i = max (g 0) (max (g 1) (max (g 2) (max (g 3) (g 4)))) := by
  refine le_antisymm (iSup_le fun i ↦ ?_) (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
  · fin_cases i <;> simp [le_max_iff]
  all_goals exact le_iSup g _

private def invWeight12 : ℕ → ℕ | 1 => 12 | 2 => 6 | 3 => 4 | 4 => 3 | _ => 0

private structure Fin5Metrics where
  diam : Option ℕ
  (c2 c3 c4 e2 e3 e4 : ℕ)
  deriving DecidableEq

private def Fin5Metrics.add (a b : Fin5Metrics) : Fin5Metrics :=
  ⟨optionMax a.diam b.diam,
    a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.e2 + b.e2, a.e3 + b.e3, a.e4 + b.e4⟩

private def fin5PairMetrics (adj : Fin 5 → Fin 5 → Bool) (u v : Fin 5) : Fin5Metrics :=
  match fin5Spec adj u v with
  | none => ⟨none, 0, 0, 0, 0, 0, 0⟩
  | some (q, p) =>
    if u = v then ⟨some q, 0, 0, 0, 0, 0, 0⟩
    else let w := invWeight12 q; let cw := p * w
      ⟨some q, if q ≤ 2 then cw else 0, if q ≤ 3 then cw else 0, if q ≤ 4 then cw else 0,
        if q ≤ 2 then w else 0, if q ≤ 3 then w else 0, if q ≤ 4 then w else 0⟩

private def fin5AllMetrics (adj : Fin 5 → Fin 5 → Bool) : Fin5Metrics :=
  let row (u : Fin 5) := ((fin5PairMetrics adj u 0).add (fin5PairMetrics adj u 1)).add
    ((fin5PairMetrics adj u 2).add ((fin5PairMetrics adj u 3).add (fin5PairMetrics adj u 4)))
  ((row 0).add (row 1)).add ((row 2).add ((row 3).add (row 4)))

private def fin5Sum25 (f : Fin 5 → Fin 5 → ℕ) : ℕ :=
  let row (i : Fin 5) := f i 0 + f i 1 + f i 2 + f i 3 + f i 4
  row 0 + row 1 + row 2 + row 3 + row 4

private lemma sum_erase_fin5_nat_div (f : Fin 5 → Fin 5 → ℕ) (hf : ∀ i, f i i = 0) (d : ℝ) :
    (∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, (f i j : ℝ) / d) = (fin5Sum25 f : ℝ) / d := by
  have hrow : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i, (f i j : ℝ) / d =
      ((f i 0 + f i 1 + f i 2 + f i 3 + f i 4 : ℕ) : ℝ) / d := fun i ↦ by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hadd := Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i)
    rw [hf i, zero_add, Fin.sum_univ_five] at hadd; rw [hadd]
  simp_rw [hrow]; rw [← Finset.sum_div, ← Nat.cast_sum, Fin.sum_univ_five]; rfl

private lemma fin5PairMetrics_spec (adj : Fin 5 → Fin 5 → Bool) (D : Digraph (Fin 5))
    (hD : ∀ a b, D.Adj a b ↔ adj a b = true) {i j : Fin 5} (hne : i ≠ j) :
    (kPathCounter D 2 i j : ℝ) * invLength (kPathLength D 2 i j) =
        ((fin5PairMetrics adj i j).c2 : ℝ) / 12 ∧
      (kPathCounter D 3 i j : ℝ) * invLength (kPathLength D 3 i j) =
        ((fin5PairMetrics adj i j).c3 : ℝ) / 12 ∧
      (kPathCounter D 4 i j : ℝ) * invLength (kPathLength D 4 i j) =
        ((fin5PairMetrics adj i j).c4 : ℝ) / 12 ∧
      invLength (kPathLength D 2 i j) = ((fin5PairMetrics adj i j).e2 : ℝ) / 12 ∧
      invLength (kPathLength D 3 i j) = ((fin5PairMetrics adj i j).e3 : ℝ) / 12 ∧
      invLength (kPathLength D 4 i j) = ((fin5PairMetrics adj i j).e4 : ℝ) / 12 := by
  have hs := fin5Spec_sound adj D hD i j
  cases hsp : fin5Spec adj i j with
  | none => simp [fin5PairMetrics, hsp, hs.2.1, hs.2.2]
  | some qp =>
    rcases qp with ⟨q, p⟩
    have hinvq : invLength (q : ℕ∞) = ((invWeight12 q : ℕ) : ℝ) / 12 := by
      rw [invLength_natCast]
      rcases fin5Spec_bounds hne hsp with rfl | rfl | rfl | rfl <;> norm_num [invWeight12]
    have hK : ∀ K : ℕ,
        (kPathCounter D K i j : ℝ) * invLength (kPathLength D K i j) =
          (((if q ≤ K then p * invWeight12 q else 0 : ℕ) : ℝ) / 12) ∧
        invLength (kPathLength D K i j) =
          (((if q ≤ K then invWeight12 q else 0 : ℕ) : ℝ) / 12) := fun K ↦ by
      rw [hs.2.1 K, hs.2.2 K, hsp]
      by_cases hle : q ≤ K
      · simp only [hle, ↓reduceIte]; rw [hinvq, Nat.cast_mul]; exact ⟨by ring, rfl⟩
      · simp [hle]
    simp only [fin5PairMetrics, hsp, hne, ↓reduceIte]
    exact ⟨(hK 2).1, (hK 3).1, (hK 4).1, (hK 2).2, (hK 3).2, (hK 4).2⟩

private lemma fin5AllMetrics_sound (adj : Fin 5 → Fin 5 → Bool) (D : Digraph (Fin 5))
    (hD : ∀ a b, D.Adj a b ↔ adj a b = true) :
    D.ediam = optToENat (fin5AllMetrics adj).diam ∧
      globalKConnectivity D 2 = ((fin5AllMetrics adj).c2 : ℝ) / 240 ∧
      globalKConnectivity D 3 = ((fin5AllMetrics adj).c3 : ℝ) / 240 ∧
      globalKConnectivity D 4 = ((fin5AllMetrics adj).c4 : ℝ) / 240 ∧
      globalKEfficiency D 2 = ((fin5AllMetrics adj).e2 : ℝ) / 240 ∧
      globalKEfficiency D 3 = ((fin5AllMetrics adj).e3 : ℝ) / 240 ∧
      globalKEfficiency D 4 = ((fin5AllMetrics adj).e4 : ℝ) / 240 := by
  have hpd : ∀ u v : Fin 5, D.edist u v = optToENat (fin5PairMetrics adj u v).diam := fun u v ↦ by
    rw [(fin5Spec_sound adj D hD u v).1]
    by_cases huv : u = v; · subst huv; simp [fin5Spec, fin5PairMetrics, optToENat]
    cases hsp : fin5Spec adj u v <;> simp [fin5PairMetrics, hsp, huv, optToENat]
  have hed : D.ediam = optToENat (fin5AllMetrics adj).diam := by
    rw [Digraph.ediam_def]; simp_rw [Digraph.eccent_def, hpd, iSup_fin5_eq]
    simp only [fin5AllMetrics, Fin5Metrics.add, optToENat_optionMax, max_assoc]
  have hcard : (1 / ((Fintype.card (Fin 5) : ℝ) * ((Fintype.card (Fin 5) : ℝ) - 1))) = 1 / 20 := by
    simp only [Fintype.card_fin]; norm_num
  have hdiag : ∀ i : Fin 5, fin5PairMetrics adj i i = ⟨some 0, 0, 0, 0, 0, 0, 0⟩ := fun i ↦ by
    simp [fin5PairMetrics, fin5Spec]
  have hsp := fun u v huv ↦ fin5PairMetrics_spec adj D hD (i := u) (j := v) huv
  have hp : ∀ (proj : Fin5Metrics → ℕ) (term : Fin 5 → Fin 5 → ℝ),
      (∀ i j, i ≠ j → term i j = ((proj (fin5PairMetrics adj i j) : ℕ) : ℝ) / 12) →
      (∀ i, proj (fin5PairMetrics adj i i) = 0) →
      (∀ a b : Fin5Metrics, proj (a.add b) = proj a + proj b) →
      (1 / ((Fintype.card (Fin 5) : ℝ) * ((Fintype.card (Fin 5) : ℝ) - 1))) *
          ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, term i j =
        ((proj (fin5AllMetrics adj) : ℕ) : ℝ) / 240 := fun proj term ht hd ha ↦ by
    have hsum : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, term i j =
        (fin5Sum25 (fun i j ↦ proj (fin5PairMetrics adj i j)) : ℝ) / 12 := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
        ht i j (Finset.ne_of_mem_erase hj).symm, sum_erase_fin5_nat_div _ hd 12]
    have hproj : fin5Sum25 (fun i j ↦ proj (fin5PairMetrics adj i j)) =
        proj (fin5AllMetrics adj) := by simp only [fin5AllMetrics, fin5Sum25, ha]; ring
    rw [hcard, hsum, hproj]; ring
  exact ⟨hed, hp Fin5Metrics.c2 _ (fun _ _ h ↦ (hsp _ _ h).1) (by simp [hdiag]) (fun _ _ ↦ rfl),
    hp Fin5Metrics.c3 _ (fun _ _ h ↦ (hsp _ _ h).2.1) (by simp [hdiag]) (fun _ _ ↦ rfl),
    hp Fin5Metrics.c4 _ (fun _ _ h ↦ (hsp _ _ h).2.2.1) (by simp [hdiag]) (fun _ _ ↦ rfl),
    hp Fin5Metrics.e2 _ (fun _ _ h ↦ (hsp _ _ h).2.2.2.1) (by simp [hdiag]) (fun _ _ ↦ rfl),
    hp Fin5Metrics.e3 _ (fun _ _ h ↦ (hsp _ _ h).2.2.2.2.1) (by simp [hdiag]) (fun _ _ ↦ rfl),
    hp Fin5Metrics.e4 _ (fun _ _ h ↦ (hsp _ _ h).2.2.2.2.2) (by simp [hdiag]) (fun _ _ ↦ rfl)⟩

end Fin5Verifier

/-! ### Example 1: The 5-Node, 12-Edge Digraph (`\label{ex1}`, Figure 1) -/

section Example1

/-- The 12 directed arcs of Example 1 (`\label{ex1}`, lines 629–635), 0-indexed `0..4`. -/
@[expose] def example1Arcs : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 1), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 2)}

lemma example1Arcs_def : example1Arcs = {(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 1),
    (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 2)} := rfl

/-- The 5-node, 12-edge digraph $\mathcal{G}$ of Example 1 (`\label{ex1}`, Figure 1). -/
def example1Digraph : Digraph (Fin 5) := Digraph.ofArcSet (example1Arcs : Set (Fin 5 × Fin 5))

/-- Adjacency characterization for `example1Digraph`. -/
@[simp] theorem example1Digraph_adj (i j : Fin 5) :
    example1Digraph.Adj i j ↔ (i, j) ∈ example1Arcs := Digraph.ofArcSet_adj _ i j

private def ex1AdjBool (u v : Fin 5) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || (u == 1 && (v == 0 || v == 3)) ||
  (u == 2 && (v == 0 || v == 1 || v == 3 || v == 4)) ||
  (u == 3 && (v == 1 || v == 2 || v == 4)) || (u == 4 && v == 2)

private lemma example1Digraph_adj_iff_bool (u v : Fin 5) :
    example1Digraph.Adj u v ↔ ex1AdjBool u v = true := by
      rw [example1Digraph_adj]; revert u v; decide

private lemma ex1Arcs_cases {i j : Fin 5} (hij : (i, j) ∈ example1Arcs) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨
    (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨
    (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 2) := by
  revert i j hij; decide

/-- `example1Digraph` has no self-loops. -/
theorem example1Digraph_isLoopless : example1Digraph.IsLoopless := by
  intro v; rw [example1Digraph_adj]; revert v; decide

/-- `example1Digraph` has `m = 12` directed arcs (`\label{ex1}`, line 625). -/
theorem example1Digraph_arcCount : example1Digraph.arcCount = 12 := by
  classical
  rw [example1Digraph.arcCount_eq_card_filter]
  have hf : (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ example1Digraph.Adj p.1 p.2) =
      example1Arcs := by ext ⟨i, j⟩; simp [example1Digraph_adj]
  rw [hf]; decide

/-- Exact out-degrees of `example1Digraph` (`[2, 2, 4, 3, 1]`). -/
theorem example1Digraph_outDegree (i : Fin 5) :
    example1Digraph.outDegree i =
      match i with | 0 => 2 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 1 := by
  classical rw [example1Digraph.outDegree_eq_card_filter]; simp only [example1Digraph_adj]
  fin_cases i <;> decide

/-- Exact in-degrees of `example1Digraph` (`[2, 3, 3, 2, 2]`). -/
theorem example1Digraph_inDegree (j : Fin 5) :
    example1Digraph.inDegree j =
      match j with | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 2 | 4 => 2 := by
  classical rw [example1Digraph.inDegree_eq_card_filter]; simp only [example1Digraph_adj]
  fin_cases j <;> decide

/-- Shortest-path length and count table `(ℓ_{ij}, c_{ij})` for `example1Digraph`. -/
@[expose] def example1DistSpec (i j : Fin 5) : ℕ × ℕ :=
  match i, j with
  | 0, 0 => (0, 1) | 0, 1 => (1, 1) | 0, 2 => (1, 1) | 0, 3 => (2, 2) | 0, 4 => (2, 1)
  | 1, 0 => (1, 1) | 1, 1 => (0, 1) | 1, 2 => (2, 2) | 1, 3 => (1, 1) | 1, 4 => (2, 1)
  | 2, 0 => (1, 1) | 2, 1 => (1, 1) | 2, 2 => (0, 1) | 2, 3 => (1, 1) | 2, 4 => (1, 1)
  | 3, 0 => (2, 2) | 3, 1 => (1, 1) | 3, 2 => (1, 1) | 3, 3 => (0, 1) | 3, 4 => (1, 1)
  | 4, 0 => (2, 1) | 4, 1 => (2, 1) | 4, 2 => (1, 1) | 4, 3 => (2, 1) | 4, 4 => (0, 1)

private lemma ex1DistSpec_le_two (a b : Fin 5) : (example1DistSpec a b).1 ≤ 2 := by
  revert a b; decide

private lemma ex1DistSpec_le_four (a b : Fin 5) : (example1DistSpec a b).1 ≤ 4 :=
  (ex1DistSpec_le_two a b).trans (by decide : (2 : ℕ) ≤ 4)

private lemma ex1DistSpec_cnt (a b : Fin 5) :
    (example1DistSpec a b).2 = 1 ∨ (example1DistSpec a b).2 = 2 := by revert a b; decide

private lemma ex1DistSpec_ne_len (a b : Fin 5) (h : a ≠ b) :
    (example1DistSpec a b).1 = 1 ∨ (example1DistSpec a b).1 = 2 := by revert a b h; decide

private lemma example1Digraph_pair_data (i j : Fin 5) :
    example1Digraph.edist i j = ((example1DistSpec i j).1 : ℕ∞) ∧
      (∀ K : ℕ, kPathLength example1Digraph K i j =
        (if (example1DistSpec i j).1 ≤ K then ((example1DistSpec i j).1 : ℕ∞) else ⊤)) ∧
      (∀ K : ℕ, kPathCounter example1Digraph K i j =
        (if (example1DistSpec i j).1 ≤ K then (example1DistSpec i j).2 else 0)) := by
  have hspec : fin5Spec ex1AdjBool i j = some (example1DistSpec i j) := by revert i j; decide
  have hs := fin5Spec_sound ex1AdjBool example1Digraph example1Digraph_adj_iff_bool i j
  rwa [hspec] at hs

theorem example1Digraph_edist (i j : Fin 5) :
    example1Digraph.edist i j = ((example1DistSpec i j).1 : ℕ∞) := (example1Digraph_pair_data i j).1

theorem example1Digraph_kPathLength_one (i j : Fin 5) :
    kPathLength example1Digraph 1 i j =
      if (example1DistSpec i j).1 ≤ 1 then ((example1DistSpec i j).1 : ℕ∞) else ⊤ :=
  (example1Digraph_pair_data i j).2.1 1

theorem example1Digraph_kPathCounter_one (i j : Fin 5) :
    kPathCounter example1Digraph 1 i j =
      if (example1DistSpec i j).1 ≤ 1 then (example1DistSpec i j).2 else 0 :=
  (example1Digraph_pair_data i j).2.2 1

theorem example1Digraph_kPathLength_two (i j : Fin 5) :
    kPathLength example1Digraph 2 i j = ((example1DistSpec i j).1 : ℕ∞) := by
  simpa [ex1DistSpec_le_two i j] using (example1Digraph_pair_data i j).2.1 2

theorem example1Digraph_kPathCounter_two (i j : Fin 5) :
    kPathCounter example1Digraph 2 i j = (example1DistSpec i j).2 := by
  simpa [ex1DistSpec_le_two i j] using (example1Digraph_pair_data i j).2.2 2

private lemma ex1_allMetrics_eq :
    fin5AllMetrics ex1AdjBool = ⟨some 2, 210, 210, 210, 192, 192, 192⟩ := by decide

private lemma ex1_metrics_eval :
    example1Digraph.ediam = 2 ∧ globalKConnectivity example1Digraph 2 = 7 / 8 ∧
      globalConnectivity example1Digraph = 7 / 8 ∧
      globalEfficiency example1Digraph = 4 / 5 := by
  have hs := fin5AllMetrics_sound ex1AdjBool example1Digraph example1Digraph_adj_iff_bool
  rw [ex1_allMetrics_eq] at hs; refine ⟨hs.1, ?_, ?_, ?_⟩
  · rw [hs.2.1]; norm_num
  · change globalKConnectivity example1Digraph 4 = _; rw [hs.2.2.2.1]; norm_num
  · change globalKEfficiency example1Digraph 4 = _; rw [hs.2.2.2.2.2.2]; norm_num

/-- `example1Digraph` is strongly connected (`\label{ex1}`, line 670). -/
theorem example1Digraph_isStronglyConnected : example1Digraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_ediam_ne_top, ex1_metrics_eval.1]
  exact ENat.natCast_ne_top 2

/-- `example1Digraph` has diameter `d_{\mathcal{G}} = 2` (`\label{ex1}`, line 670). -/
theorem example1Digraph_diam : example1Digraph.diam = 2 := by
  rw [Digraph.diam_def, ex1_metrics_eval.1]; rfl

theorem example1Digraph_pathLength (i j : Fin 5) :
    pathLength example1Digraph i j = ((example1DistSpec i j).1 : ℕ∞) := by
  rw [pathLength_eq_edist, example1Digraph_edist]

theorem example1Digraph_pathCounter (i j : Fin 5) :
    pathCounter example1Digraph i j = (example1DistSpec i j).2 := by
  rw [← kPathCounter_eq_pathCounter_of_diam_le example1Digraph_isStronglyConnected
    (K := 4) (by rw [example1Digraph_diam]; decide) i j]
  simpa [ex1DistSpec_le_four i j] using (example1Digraph_pair_data i j).2.2 4

/-- Global efficiency of `example1Digraph` is `4 / 5` (`0.800`, line 672). -/
theorem example1Digraph_globalEfficiency : globalEfficiency example1Digraph = 4 / 5 :=
  ex1_metrics_eval.2.2.2

/-- Global connectivity of `example1Digraph` is `7 / 8` (`0.875`, line 673). -/
theorem example1Digraph_globalConnectivity : globalConnectivity example1Digraph = 7 / 8 :=
  ex1_metrics_eval.2.2.1

/-- Global `1`-connectivity of `example1Digraph` is `3 / 5` (`0.600`, line 674). -/
theorem example1Digraph_globalOneConnectivity : globalKConnectivity example1Digraph 1 = 3 / 5 := by
  rw [globalOneConnectivity_eq example1Digraph_isLoopless, example1Digraph_arcCount]
  simp only [Fintype.card_fin]; norm_num

end Example1

/-! ### Figure 1 Edge Betweenness and Connectivity Centralities (All 12 Edges) -/

section Figure1

private def ex1BetweenTerm2 (i j h k : Fin 5) : ℕ :=
  if h = k then 0
  else if (example1DistSpec h k).1 ≤ 4 ∧
      (example1DistSpec h i).1 + 1 + (example1DistSpec j k).1 = (example1DistSpec h k).1 then
    (example1DistSpec h i).2 * (example1DistSpec j k).2 *
      (if (example1DistSpec h k).2 = 1 then 2 else 1)
  else 0

private def ex1Pair (outMode : Bool) (u v : Fin 5) : Fin 5 × Fin 5 :=
  if outMode then (u, v) else (v, u)

private def ex1ConnHalfSum (outMode : Bool) (u : Fin 5) : ℕ :=
  ∑ v ∈ Finset.univ.erase u, let p := ex1Pair outMode u v
    (example1DistSpec p.1 p.2).2 * (if (example1DistSpec p.1 p.2).1 = 1 then 2 else 1)

private lemma ex1_edgeBetweenness_eq_div (i j : Fin 5) (hij : (i, j) ∈ example1Arcs) :
    edgeBetweennessCentrality example1Digraph i j =
      (fin5Sum25 (ex1BetweenTerm2 i j) : ℝ) / 2 := by
  have hadj : example1Digraph.Adj i j := (example1Digraph_adj i j).mpr hij
  have hne : i ≠ j := example1Digraph_isLoopless.ne_of_adj hadj
  rw [edgeBetweennessCentrality_def, edgeKBetweennessCentrality_def]
  simp only [Fintype.card_fin, Nat.reduceSub]
  have hterm : ∀ h k : Fin 5, h ≠ k →
      (if 0 < kPathCounter example1Digraph 4 h k then
        (kShortestPathsThroughArc example1Digraph 4 i j h k : ℝ) /
          (kPathCounter example1Digraph 4 h k : ℝ)
      else 0) = ((ex1BetweenTerm2 i j h k : ℕ) : ℝ) / 2 := fun h k hhk ↦ by
    have hc4 : kPathCounter example1Digraph 4 h k = (example1DistSpec h k).2 := by
      simpa [ex1DistSpec_le_four h k] using (example1Digraph_pair_data h k).2.2 4
    have hcpos : 0 < kPathCounter example1Digraph 4 h k := by
      rw [hc4]; rcases ex1DistSpec_cnt h k with h1 | h2 <;> omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcpos hn),
      kShortestPathsThroughArc_eq_mul example1Digraph 4 hadj hne]
    simp only [example1Digraph_edist, example1Digraph_pathCounter, hc4, ex1BetweenTerm2, hhk,
      ↓reduceIte]
    have hcond : ((example1DistSpec h k).1 : ℕ∞) ≤ ((4 : ℕ) : ℕ∞) ∧
        ((example1DistSpec h i).1 : ℕ∞) + 1 + ((example1DistSpec j k).1 : ℕ∞) =
          ((example1DistSpec h k).1 : ℕ∞) ↔
        (example1DistSpec h k).1 ≤ 4 ∧
          (example1DistSpec h i).1 + 1 + (example1DistSpec j k).1 = (example1DistSpec h k).1 := by
      norm_cast
    simp only [hcond]
    by_cases hc : (example1DistSpec h k).1 ≤ 4 ∧
        (example1DistSpec h i).1 + 1 + (example1DistSpec j k).1 = (example1DistSpec h k).1
    · simp only [hc.1, hc.2, and_self, ↓reduceIte]
      rcases ex1DistSpec_cnt h k with h1 | h2
      · rw [h1]; simp only [↓reduceIte]; push_cast; ring
      · rw [h2]; simp
    · simp [hc]
  rw [Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k hk ↦
    hterm h k (Finset.ne_of_mem_erase hk).symm]
  exact sum_erase_fin5_nat_div (ex1BetweenTerm2 i j) (fun h ↦ by simp [ex1BetweenTerm2]) 2

private lemma ex1_connHalfSum_eq (outMode : Bool) (u : Fin 5) :
    (∑ v ∈ Finset.univ.erase u,
        (kPathCounter example1Digraph 4 (ex1Pair outMode u v).1 (ex1Pair outMode u v).2 : ℝ) *
          invLength (kPathLength example1Digraph 4
            (ex1Pair outMode u v).1 (ex1Pair outMode u v).2)) =
      (ex1ConnHalfSum outMode u : ℝ) / 2 := by
  rw [ex1ConnHalfSum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm; set p := ex1Pair outMode u v
  have hp : p.1 ≠ p.2 := by cases outMode <;> simp [p, ex1Pair, huv, huv.symm]
  have hl : kPathLength example1Digraph 4 p.1 p.2 = ((example1DistSpec p.1 p.2).1 : ℕ∞) := by
    simpa [ex1DistSpec_le_four p.1 p.2] using (example1Digraph_pair_data p.1 p.2).2.1 4
  have hc : kPathCounter example1Digraph 4 p.1 p.2 = (example1DistSpec p.1 p.2).2 := by
    simpa [ex1DistSpec_le_four p.1 p.2] using (example1Digraph_pair_data p.1 p.2).2.2 4
  rw [hl, hc, invLength_natCast, Nat.cast_mul]
  rcases ex1DistSpec_ne_len p.1 p.2 hp with h1 | h2
  · rw [h1]; simp only [↓reduceIte]; push_cast; ring
  · rw [h2]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]; ring

private lemma ex1_edgeConnectivity_eq_div (i j : Fin 5) :
    edgeConnectivityCentrality example1Digraph i j =
      ((ex1ConnHalfSum true i * ex1ConnHalfSum false j : ℕ) : ℝ) / 4 := by
  have hout := ex1_connHalfSum_eq true i; have hin := ex1_connHalfSum_eq false j
  simp only [ex1Pair, ↓reduceIte, Bool.false_eq_true] at hout hin
  change (∑ v ∈ Finset.univ.erase i, (kPathCounter example1Digraph 4 i v : ℝ) *
        invLength (kPathLength example1Digraph 4 i v)) *
      (∑ u ∈ Finset.univ.erase j, (kPathCounter example1Digraph 4 u j : ℝ) *
        invLength (kPathLength example1Digraph 4 u j)) = _
  rw [hout, hin, Nat.cast_mul]; ring

/-- Figure 1 centrality table `(\hat{b}_{ij}, \hat{h}_{ij})` for all 12 edges (`ex1_2.pdf`,
`ex1_3.pdf`, Table 1). -/
@[expose] def example1EdgeCentralitySpec (i j : Fin 5) : ℚ × ℚ :=
  match i, j with
  | 0, 1 => (3 / 2, 49 / 4) | 0, 2 => (3, 14)       | 1, 0 => (2, 49 / 4)
  | 1, 3 => (3, 49 / 4)     | 2, 0 => (5 / 2, 14)   | 2, 1 => (2, 14)
  | 2, 3 => (5 / 2, 14)     | 2, 4 => (2, 12)       | 3, 1 => (3 / 2, 14)
  | 3, 2 => (2, 16)         | 3, 4 => (2, 12)       | 4, 2 => (4, 10)
  | _, _ => (0, 0)

private def ex1EdgeCentralityNat (i j : Fin 5) : ℕ × ℕ :=
  match i, j with
  | 0, 1 => (3, 49) | 0, 2 => (6, 56) | 1, 0 => (4, 49) | 1, 3 => (6, 49)
  | 2, 0 => (5, 56) | 2, 1 => (4, 56) | 2, 3 => (5, 56) | 2, 4 => (4, 48)
  | 3, 1 => (3, 56) | 3, 2 => (4, 64) | 3, 4 => (4, 48) | 4, 2 => (8, 40)
  | _, _ => (0, 0)

/-- Exact `\hat{b}_{ij}` and `\hat{h}_{ij}` for all 12 directed edges of Figure 1. -/
theorem example1Digraph_figure1_centralities {i j : Fin 5} (hij : (i, j) ∈ example1Arcs) :
    edgeBetweennessCentrality example1Digraph i j = ((example1EdgeCentralitySpec i j).1 : ℝ) ∧
      edgeConnectivityCentrality example1Digraph i j =
        ((example1EdgeCentralitySpec i j).2 : ℝ) := by
  have hbN : fin5Sum25 (ex1BetweenTerm2 i j) = (ex1EdgeCentralityNat i j).1 :=
    (by decide : ∀ a b : Fin 5, (a, b) ∈ example1Arcs →
      fin5Sum25 (ex1BetweenTerm2 a b) = (ex1EdgeCentralityNat a b).1) i j hij
  have hhN : ex1ConnHalfSum true i * ex1ConnHalfSum false j = (ex1EdgeCentralityNat i j).2 :=
    (by decide : ∀ a b : Fin 5, (a, b) ∈ example1Arcs →
      ex1ConnHalfSum true a * ex1ConnHalfSum false b = (ex1EdgeCentralityNat a b).2) i j hij
  rw [ex1_edgeBetweenness_eq_div i j hij, ex1_edgeConnectivity_eq_div i j, hbN, hhN]
  rcases ex1Arcs_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact ⟨by norm_num [ex1EdgeCentralityNat, example1EdgeCentralitySpec],
    by norm_num [ex1EdgeCentralityNat, example1EdgeCentralitySpec]⟩

theorem example1Digraph_edgeBetweennessCentrality_4_2 :
    edgeBetweennessCentrality example1Digraph 4 2 = 4 := by
  simpa [example1EdgeCentralitySpec] using
    (example1Digraph_figure1_centralities (i := 4) (j := 2) (by decide)).1

theorem example1Digraph_edgeConnectivityCentrality_4_2 :
    edgeConnectivityCentrality example1Digraph 4 2 = 10 := by
  simpa [example1EdgeCentralitySpec] using
    (example1Digraph_figure1_centralities (i := 4) (j := 2) (by decide)).2

theorem example1Digraph_oneConnectivityCentrality_4_2 :
    (example1Digraph.outDegree 4 : ℝ) * (example1Digraph.inDegree 2 : ℝ) = 3 := by
  rw [example1Digraph_outDegree 4, example1Digraph_inDegree 2]; norm_num

theorem example1Digraph_oneConnectivityCentrality_4_2_minimal (u v : Fin 5)
    (hadj : example1Digraph.Adj u v) :
    (example1Digraph.outDegree 4 : ℝ) * (example1Digraph.inDegree 2 : ℝ) ≤
      (example1Digraph.outDegree u : ℝ) * (example1Digraph.inDegree v : ℝ) := by
  rw [example1Digraph_oneConnectivityCentrality_4_2]; rw [example1Digraph_adj] at hadj
  rcases ex1Arcs_cases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals rw [example1Digraph_outDegree, example1Digraph_inDegree]; norm_num

theorem example1Digraph_edgeBetweennessCentrality_3_2 :
    edgeBetweennessCentrality example1Digraph 3 2 = 2 := by
  simpa [example1EdgeCentralitySpec] using
    (example1Digraph_figure1_centralities (i := 3) (j := 2) (by decide)).1

theorem example1Digraph_edgeConnectivityCentrality_3_2 :
    edgeConnectivityCentrality example1Digraph 3 2 = 16 := by
  simpa [example1EdgeCentralitySpec] using
    (example1Digraph_figure1_centralities (i := 3) (j := 2) (by decide)).2

theorem example1Digraph_edgeBetweennessCentrality_2_1 :
    edgeBetweennessCentrality example1Digraph 2 1 = 2 := by
  simpa [example1EdgeCentralitySpec] using
    (example1Digraph_figure1_centralities (i := 2) (j := 1) (by decide)).1

theorem example1Digraph_edgeConnectivityCentrality_2_1 :
    edgeConnectivityCentrality example1Digraph 2 1 = 14 := by
  simpa [example1EdgeCentralitySpec] using
    (example1Digraph_figure1_centralities (i := 2) (j := 1) (by decide)).2

end Figure1

/-! ### Table 1, Example 2, and Braess Witness -/

section Table1AndExample2

private def delAdjBool (i j u v : Fin 5) : Bool := ex1AdjBool u v && !(u == i && v == j)

private lemma deleteArc_adj_iff_bool (i j u v : Fin 5) :
    (example1Digraph.deleteArc i j).Adj u v ↔ delAdjBool i j u v = true := by
  rw [Digraph.deleteArc_adj, example1Digraph_adj_iff_bool]
  exact (by decide : ∀ a b x y : Fin 5,
    (ex1AdjBool x y = true ∧ ¬(x = a ∧ y = b)) ↔ delAdjBool a b x y = true) i j u v

/-- Expected diameter of `example1Digraph.deleteArc i j` in Table 1 (`none` for `(4, 2)`). -/
@[expose] def table1Diam (i j : Fin 5) : Option ℕ :=
  match i, j with | 4, 2 => none | 0, 1 | 3, 1 | 3, 2 => some 2 | _, _ => some 3

/-- Expected `(c^{(2)}, c^{(3)}, c)` for `example1Digraph.deleteArc i j` in Table 1. -/
@[expose] def table1Connectivity (i j : Fin 5) : ℚ × ℚ × ℚ :=
  match i, j with
  | 4, 2 => (3 / 4, 3 / 4, 3 / 4)         | 0, 2 | 1, 3 => (3 / 4, 47 / 60, 47 / 60)
  | 2, 3 | 2, 0 => (4 / 5, 49 / 60, 49 / 60)
  | 2, 4 | 3, 4 => (33 / 40, 103 / 120, 103 / 120)
  | 1, 0 => (31 / 40, 19 / 24, 19 / 24)   | 2, 1 => (17 / 20, 53 / 60, 53 / 60)
  | 3, 2 => (4 / 5, 4 / 5, 4 / 5)         | 0, 1 | 3, 1 => (33 / 40, 33 / 40, 33 / 40)
  | _, _ => (0, 0, 0)

/-- Expected `(e^{(2)}, e^{(3)}, e)` for `example1Digraph.deleteArc i j` in Table 1. -/
@[expose] def table1Efficiency (i j : Fin 5) : ℚ × ℚ × ℚ :=
  match i, j with
  | 4, 2 => (27 / 40, 27 / 40, 27 / 40)   | 0, 2 | 1, 3 => (29 / 40, 91 / 120, 91 / 120)
  | 3, 2 | 0, 1 | 3, 1 => (31 / 40, 31 / 40, 31 / 40) | _, _ => (3 / 4, 23 / 30, 23 / 30)

private def table1Spec240 (i j : Fin 5) : Fin5Metrics :=
  match i, j with
  | 4, 2 => ⟨none, 180, 180, 180, 162, 162, 162⟩
  | 0, 2 | 1, 3 => ⟨some 3, 180, 188, 188, 174, 182, 182⟩
  | 2, 3 | 2, 0 => ⟨some 3, 192, 196, 196, 180, 184, 184⟩
  | 2, 4 | 3, 4 => ⟨some 3, 198, 206, 206, 180, 184, 184⟩
  | 1, 0 => ⟨some 3, 186, 190, 190, 180, 184, 184⟩
  | 2, 1 => ⟨some 3, 204, 212, 212, 180, 184, 184⟩
  | 3, 2 => ⟨some 2, 192, 192, 192, 186, 186, 186⟩
  | 0, 1 | 3, 1 => ⟨some 2, 198, 198, 198, 186, 186, 186⟩
  | _, _ => ⟨none, 0, 0, 0, 0, 0, 0⟩

private lemma table1Spec240_eq_fin5AllMetrics {i j : Fin 5} (hij : (i, j) ∈ example1Arcs) :
    fin5AllMetrics (delAdjBool i j) = table1Spec240 i j :=
  (by decide : ∀ a b : Fin 5, ex1AdjBool a b = true →
    fin5AllMetrics (delAdjBool a b) = table1Spec240 a b) i j
    ((example1Digraph_adj_iff_bool i j).mp ((example1Digraph_adj i j).mpr hij))

/-- Complete verification of all 12 single-arc-deleted graphs `example1Digraph.deleteArc i j` in
Table 1 (`\label{tab1}`, lines 715–739). -/
theorem example1Digraph_table1 {i j : Fin 5} (hij : (i, j) ∈ example1Arcs) :
    let D' := example1Digraph.deleteArc i j
    (D'.IsStronglyConnected ↔ (i, j) ≠ (4, 2)) ∧
      D'.ediam = (match table1Diam i j with | none => ⊤ | some d => (d : ℕ∞)) ∧
      (∀ d : ℕ, table1Diam i j = some d → D'.diam = d) ∧
      globalKConnectivity D' 2 = ((table1Connectivity i j).1 : ℝ) ∧
      globalKConnectivity D' 3 = ((table1Connectivity i j).2.1 : ℝ) ∧
      globalConnectivity D' = ((table1Connectivity i j).2.2 : ℝ) ∧
      globalKEfficiency D' 2 = ((table1Efficiency i j).1 : ℝ) ∧
      globalKEfficiency D' 3 = ((table1Efficiency i j).2.1 : ℝ) ∧
      globalEfficiency D' = ((table1Efficiency i j).2.2 : ℝ) := by
  intro D'
  have hs := fin5AllMetrics_sound (delAdjBool i j) D' (deleteArc_adj_iff_bool i j)
  rw [table1Spec240_eq_fin5AllMetrics hij] at hs
  have hnum : (D'.IsStronglyConnected ↔ (i, j) ≠ (4, 2)) ∧
      D'.ediam = (match table1Diam i j with | none => ⊤ | some d => (d : ℕ∞)) ∧
      ((table1Spec240 i j).c2 : ℝ) / 240 = ((table1Connectivity i j).1 : ℝ) ∧
      ((table1Spec240 i j).c3 : ℝ) / 240 = ((table1Connectivity i j).2.1 : ℝ) ∧
      ((table1Spec240 i j).c4 : ℝ) / 240 = ((table1Connectivity i j).2.2 : ℝ) ∧
      ((table1Spec240 i j).e2 : ℝ) / 240 = ((table1Efficiency i j).1 : ℝ) ∧
      ((table1Spec240 i j).e3 : ℝ) / 240 = ((table1Efficiency i j).2.1 : ℝ) ∧
      ((table1Spec240 i j).e4 : ℝ) / 240 = ((table1Efficiency i j).2.2 : ℝ) := by
    rw [D'.isStronglyConnected_iff_ediam_ne_top, hs.1]
    rcases ex1Arcs_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals refine ⟨by simp [table1Spec240, optToENat],
      by simp [table1Spec240, table1Diam, optToENat], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [table1Spec240, table1Connectivity, table1Efficiency]
  exact ⟨hnum.1, hnum.2.1, fun d hd ↦ by rw [Digraph.diam_def, hnum.2.1, hd]; rfl,
    hs.2.1.trans hnum.2.2.1, hs.2.2.1.trans hnum.2.2.2.1, hs.2.2.2.1.trans hnum.2.2.2.2.1,
    hs.2.2.2.2.1.trans hnum.2.2.2.2.2.1, hs.2.2.2.2.2.1.trans hnum.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.trans hnum.2.2.2.2.2.2.2⟩

theorem not_isStronglyConnected_deleteArc_4_2 :
    ¬ (example1Digraph.deleteArc 4 2).IsStronglyConnected := by
  simpa using (example1Digraph_table1 (i := 4) (j := 2) (by decide)).1

theorem globalConnectivity_deleteArc_4_2 :
    globalConnectivity (example1Digraph.deleteArc 4 2) = 3 / 4 := by
  simpa [table1Connectivity] using
    (example1Digraph_table1 (i := 4) (j := 2) (by decide)).2.2.2.2.2.1

theorem globalEfficiency_deleteArc_4_2 :
    globalEfficiency (example1Digraph.deleteArc 4 2) = 27 / 40 := by
  simpa [table1Efficiency] using
    (example1Digraph_table1 (i := 4) (j := 2) (by decide)).2.2.2.2.2.2.2.2

/-- Shortest-path length and count table for `\mathcal{G}_{32} = example1Digraph.deleteArc 2 1`. -/
@[expose] def deleteArc21DistSpec (i j : Fin 5) : ℕ × ℕ :=
  match i, j with
  | 0, 0 => (0, 1) | 0, 1 => (1, 1) | 0, 2 => (1, 1) | 0, 3 => (2, 2) | 0, 4 => (2, 1)
  | 1, 0 => (1, 1) | 1, 1 => (0, 1) | 1, 2 => (2, 2) | 1, 3 => (1, 1) | 1, 4 => (2, 1)
  | 2, 0 => (1, 1) | 2, 1 => (2, 2) | 2, 2 => (0, 1) | 2, 3 => (1, 1) | 2, 4 => (1, 1)
  | 3, 0 => (2, 2) | 3, 1 => (1, 1) | 3, 2 => (1, 1) | 3, 3 => (0, 1) | 3, 4 => (1, 1)
  | 4, 0 => (2, 1) | 4, 1 => (3, 2) | 4, 2 => (1, 1) | 4, 3 => (2, 1) | 4, 4 => (0, 1)

theorem deleteArc_2_1_pathLength_pathCounter (i j : Fin 5) :
    pathLength (example1Digraph.deleteArc 2 1) i j = ((deleteArc21DistSpec i j).1 : ℕ∞) ∧
      pathCounter (example1Digraph.deleteArc 2 1) i j = (deleteArc21DistSpec i j).2 := by
  have ht := example1Digraph_table1 (i := 2) (j := 1) (by decide)
  have hspec : fin5Spec (delAdjBool 2 1) i j = some (deleteArc21DistSpec i j) := by
    revert i j; decide
  have hle : (deleteArc21DistSpec i j).1 ≤ 4 := by revert i j; decide
  have hs := fin5Spec_sound (delAdjBool 2 1) (example1Digraph.deleteArc 2 1)
    (deleteArc_adj_iff_bool 2 1) i j
  rw [hspec] at hs
  rw [pathLength_eq_edist, ← kPathCounter_eq_pathCounter_of_diam_le (ht.1.mpr (by decide))
    (K := 4) (by rw [ht.2.2.1 3 rfl]; decide) i j]
  exact ⟨hs.1, by simpa [hle] using hs.2.2 4⟩

theorem globalKConnectivity_two_deleteArc_2_1 :
    globalKConnectivity (example1Digraph.deleteArc 2 1) 2 = 17 / 20 := by
  simpa [table1Connectivity] using
    (example1Digraph_table1 (i := 2) (j := 1) (by decide)).2.2.2.1

theorem globalConnectivity_deleteArc_2_1 :
    globalConnectivity (example1Digraph.deleteArc 2 1) = 53 / 60 := by
  simpa [table1Connectivity] using
    (example1Digraph_table1 (i := 2) (j := 1) (by decide)).2.2.2.2.2.1

/-- **Braess witness**: deleting `(2, 1)` increases `c_G`. -/
theorem braess_paradox_example1_deleteArc_2_1 :
    globalConnectivity example1Digraph < globalConnectivity (example1Digraph.deleteArc 2 1) := by
  rw [example1Digraph_globalConnectivity, globalConnectivity_deleteArc_2_1]; norm_num

/-- Verification of Proposition 11 (`\label{remij}`, lines 819–821) for removing `(2, 1)`. -/
theorem example1Digraph_prop_remij_deleteArc_2_1 :
    let D' := example1Digraph.deleteArc 2 1
    globalKConnectivity example1Digraph 2 - globalKConnectivity D' 2 <
        1 / ((Fintype.card (Fin 5) : ℝ) * ((Fintype.card (Fin 5) : ℝ) - 1)) ∧
      globalKConnectivity D' 2 - globalKConnectivity D' 1 >
        globalKConnectivity example1Digraph 2 - globalKConnectivity example1Digraph 1 := by
  have hlt : globalKConnectivity example1Digraph 2 -
      globalKConnectivity (example1Digraph.deleteArc 2 1) 2 <
        1 / ((Fintype.card (Fin 5) : ℝ) * ((Fintype.card (Fin 5) : ℝ) - 1)) := by
    rw [ex1_metrics_eval.2.1, globalKConnectivity_two_deleteArc_2_1]
    simp only [Fintype.card_fin]; norm_num
  exact ⟨hlt,
    (prop_remij example1Digraph_isLoopless ((example1Digraph_adj 2 1).mpr (by decide))).mpr hlt⟩

/-- **Example 2 (`\label{ex2}`, lines 813–821)**: for every arc `(i, j) ≠ (2, 1)`,
`c^{(2)} - c^{(1)}` does not increase upon deleting `(i, j)`. -/
theorem example2_two_connectivity_component_le {i j : Fin 5} (hij : (i, j) ∈ example1Arcs)
    (hne : (i, j) ≠ (2, 1)) :
    globalKConnectivity (example1Digraph.deleteArc i j) 2 -
        globalKConnectivity (example1Digraph.deleteArc i j) 1 ≤
      globalKConnectivity example1Digraph 2 - globalKConnectivity example1Digraph 1 := by
  have hc1' : globalKConnectivity (example1Digraph.deleteArc i j) 1 = 11 / 20 := by
    rw [globalOneConnectivity_eq (isLoopless_deleteArc example1Digraph_isLoopless i j)]
    have harc := example1Digraph.arcCount_deleteArc_add_one ((example1Digraph_adj i j).mpr hij)
    rw [example1Digraph_arcCount] at harc
    rw [show (example1Digraph.deleteArc i j).arcCount = 11 by omega]
    simp only [Fintype.card_fin]; norm_num
  rw [(example1Digraph_table1 hij).2.2.2.1, hc1', ex1_metrics_eval.2.1,
    example1Digraph_globalOneConnectivity]
  rcases ex1Arcs_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact absurd rfl hne | norm_num [table1Connectivity]

/-- **Example 2 (`\label{ex2}`, lines 821–825)**: deleting any arc in `example1Arcs` strictly
decreases global efficiency. -/
theorem example2_globalEfficiency_lt {i j : Fin 5} (hij : (i, j) ∈ example1Arcs) :
    globalEfficiency (example1Digraph.deleteArc i j) < globalEfficiency example1Digraph := by
  rw [(example1Digraph_table1 hij).2.2.2.2.2.2.2.2, example1Digraph_globalEfficiency]
  rcases ex1Arcs_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [table1Efficiency]

end Table1AndExample2

end Papers.arxiv_2509_03230
