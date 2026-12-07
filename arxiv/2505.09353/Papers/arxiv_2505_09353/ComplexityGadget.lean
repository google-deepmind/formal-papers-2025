module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2505.09353,
   https://arxiv.org/abs/2505.09353. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09353.ComplexityNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Vertex-Cover-to-DSA Gadget DFA and Reverse Reduction Soundness (Section 7)

This module defines the complete DFA gadget `M_G` from Section 7 (Theorem `thm:np-complete`) of
Keerthan, Srivathsan, Venkatesh, and Verma, *"Deterministic Suffix-reading Automata"*
(`arXiv:2505.09353`), establishes its transition semantics, and proves the reverse direction of the
reduction: any language-equivalent DSA of total size `≤ (k' + 1) * 2θ + (2θ - 1)` induces a vertex
cover of size `≤ k'` in the graph.

## Implementation note

Because `L_G(q^{acc}) = {[]}` requires zero outgoing transitions in a DSA (no move on nonempty
words leaves an unmatched suffix and rejects), the tight threshold for a graph with a vertex cover
of size `≤ k'` is `(k' + 1) * 2θ + (2θ - 1)` rather than `(k' + 2) * 2θ + (2θ - 1)`.
-/

public section

namespace Papers.arxiv_2505_09353

/-! ### Gadget Parameters and Complete DFA Instance -/

/-- Penalty parameter `θ` chosen strictly above the size of all states and non-`D` transitions in
the vertex-cover DSA construction. -/
public def gadgetTheta (n m : ℕ) : ℕ :=
  (n + 3) + 3 * ((n + 1) * (n + m + 1) + n * (n + m + 1 + m * m)) + 1

public theorem gadgetTheta_eq (n m : ℕ) :
    gadgetTheta n m =
      (n + 3) + 3 * ((n + 1) * (n + m + 1) + n * (n + m + 1 + m * m)) + 1 := by rfl

public theorem gadgetTheta_pos (n m : ℕ) : 0 < gadgetTheta n m := by
  rw [gadgetTheta_eq]; omega

/-- Transition table row for state `q` in the vertex-cover gadget DFA `M_G`.
States are `0..n-1` (vertices), `n` (`q^{init}`), `n+1` (`q^{acc}`), `n+2` (`q^{sink}`).
Letters are `0..n-1` (`V`), `n..n+m-1` (`E`), `n+m` (`$`), `n+m+1..n+m+θ` (`D`). -/
public def gadgetRow (n : ℕ) (edges : List (ℕ × ℕ)) (q : ℕ) : List ℕ :=
  let m := edges.length
  let theta := gadgetTheta n m
  let numAlpha := n + m + 1 + theta
  (List.range numAlpha).map fun a =>
    if q < n then
      if a < n then n + 2
      else if a < n + m then
        let e := edges.getD (a - n) (0, 0)
        if e.1 = q then e.2 else if e.2 = q then e.1 else n + 2
      else if a = n + m then n + 1
      else n + 2
    else if q = n then
      if a < n then a else n + 2
    else n + 2

public theorem gadgetRow_eq (n : ℕ) (edges : List (ℕ × ℕ)) (q : ℕ) :
    gadgetRow n edges q =
      (List.range (n + edges.length + 1 + gadgetTheta n edges.length)).map fun a =>
        if q < n then
          if a < n then n + 2
          else if a < n + edges.length then
            let e := edges.getD (a - n) (0, 0)
            if e.1 = q then e.2 else if e.2 = q then e.1 else n + 2
          else if a = n + edges.length then n + 1
          else n + 2
        else if q = n then
          if a < n then a else n + 2
        else n + 2 := by rfl

/-- Complete DFA minimization instance `(M_G, k)` built from an `n`-vertex edge list `edges` and
vertex-cover target `kPrime`, with threshold `k = (kPrime + 1) * 2θ + (2θ - 1)`. -/
public def gadgetDFAInstance (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) : DSAMinInstance :=
  let m := edges.length
  let theta := gadgetTheta n m
  { numAlpha := n + m + 1 + theta
    start := n
    accept := (List.range (n + 3)).map fun q => decide (q = n + 1)
    table := (List.range (n + 3)).map fun q => gadgetRow n edges q
    k := (kPrime + 1) * (2 * theta) + (2 * theta - 1) }

public theorem gadgetDFAInstance_eq (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    gadgetDFAInstance n edges kPrime =
      { numAlpha := n + edges.length + 1 + gadgetTheta n edges.length
        start := n
        accept := (List.range (n + 3)).map fun q => decide (q = n + 1)
        table := (List.range (n + 3)).map fun q => gadgetRow n edges q
        k := (kPrime + 1) * (2 * gadgetTheta n edges.length) +
          (2 * gadgetTheta n edges.length - 1) } := by rfl

public theorem gadgetDFAInstance_numStates (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    (gadgetDFAInstance n edges kPrime).numStates = n + 3 := by
  rw [DSAMinInstance.numStates_eq]
  simp only [gadgetDFAInstance, List.length_map, List.length_range]
  omega

public theorem gadgetDFAInstance_numAlpha (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    (gadgetDFAInstance n edges kPrime).numAlpha =
      n + edges.length + 1 + gadgetTheta n edges.length := by rfl

public theorem gadgetDFAInstance_k (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    (gadgetDFAInstance n edges kPrime).k =
      (kPrime + 1) * (2 * gadgetTheta n edges.length) +
        (2 * gadgetTheta n edges.length - 1) := by rfl

/-! ### Named States, Alphabet Symbols, and Transition Semantics of `M_G` -/

/-- Vertex state `v ∈ Fin n` of `M_G`. -/
public def gStateV (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) (v : Fin n) :
    Fin (gadgetDFAInstance n edges kPrime).numStates :=
  ⟨v.val, by rw [gadgetDFAInstance_numStates]; omega⟩

/-- Initial state `q^{init}` of `M_G`. -/
public def gStateInit (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    Fin (gadgetDFAInstance n edges kPrime).numStates :=
  ⟨n, by rw [gadgetDFAInstance_numStates]; omega⟩

/-- Unique accepting state `q^{acc}` of `M_G`. -/
public def gStateAcc (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    Fin (gadgetDFAInstance n edges kPrime).numStates :=
  ⟨n + 1, by rw [gadgetDFAInstance_numStates]; omega⟩

/-- Sink state `q^{sink}` of `M_G`. -/
public def gStateSink (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    Fin (gadgetDFAInstance n edges kPrime).numStates :=
  ⟨n + 2, by rw [gadgetDFAInstance_numStates]; omega⟩

/-- Vertex letter `v ∈ V` of `Σ_G`. -/
public def gSymV (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) (v : Fin n) :
    Fin (gadgetDFAInstance n edges kPrime).numAlpha :=
  ⟨v.val, by rw [gadgetDFAInstance_numAlpha]; omega⟩

/-- Edge letter `e ∈ E` of `Σ_G`. -/
public def gSymE (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) (e : Fin edges.length) :
    Fin (gadgetDFAInstance n edges kPrime).numAlpha :=
  ⟨n + e.val, by rw [gadgetDFAInstance_numAlpha]; omega⟩

/-- End-marker letter `$` of `Σ_G`. -/
public def gSymDollar (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    Fin (gadgetDFAInstance n edges kPrime).numAlpha :=
  ⟨n + edges.length, by rw [gadgetDFAInstance_numAlpha]; omega⟩

/-- Penalty letter `d ∈ D = {1, …, θ}` of `Σ_G`. -/
public def gSymD (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ)
    (d : Fin (gadgetTheta n edges.length)) :
    Fin (gadgetDFAInstance n edges kPrime).numAlpha :=
  ⟨n + edges.length + 1 + d.val, by rw [gadgetDFAInstance_numAlpha]; omega⟩

public theorem gStateV_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) (v : Fin n) :
    (gStateV n edges kPrime v).val = v.val := by rfl

public theorem gStateInit_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    (gStateInit n edges kPrime).val = n := by rfl

public theorem gStateAcc_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    (gStateAcc n edges kPrime).val = n + 1 := by rfl

public theorem gStateSink_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    (gStateSink n edges kPrime).val = n + 2 := by rfl

public theorem gSymV_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) (v : Fin n) :
    (gSymV n edges kPrime v).val = v.val := by rfl

public theorem gSymE_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) (e : Fin edges.length) :
    (gSymE n edges kPrime e).val = n + e.val := by rfl

public theorem gSymDollar_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    (gSymDollar n edges kPrime).val = n + edges.length := by rfl

public theorem gSymD_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ)
    (d : Fin (gadgetTheta n edges.length)) :
    (gSymD n edges kPrime d).val = n + edges.length + 1 + d.val := by rfl

public theorem gStart_eq (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ) :
    (gadgetDFAInstance n edges kPrime).toDFA.start = gStateInit n edges kPrime := by
  apply Fin.ext
  rw [DSAMinInstance.toDFA_start]
  dsimp only
  rw [DSAMinInstance.startClamped_eq, gStateInit_val, gadgetDFAInstance_numStates]
  have hlt : n < n + 3 := by omega
  simp only [gadgetDFAInstance, hlt, ↓reduceIte]

public theorem gAccept_iff (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ)
    (q : Fin (gadgetDFAInstance n edges kPrime).numStates) :
    q ∈ (gadgetDFAInstance n edges kPrime).toDFA.accept ↔ q = gStateAcc n edges kPrime := by
  rw [DSAMinInstance.mem_toDFA_accept]
  have hq : q.val < n + 3 := by rw [← gadgetDFAInstance_numStates n edges kPrime]; exact q.isLt
  simp only [gadgetDFAInstance, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hq] : q.val < ((List.range (n + 3)).map _).length),
    List.getElem_map, List.getElem_range, Option.getD_some, decide_eq_true_eq]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

private theorem gStep_val (n : ℕ) (edges : List (ℕ × ℕ)) (kPrime : ℕ)
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (q : Fin (gadgetDFAInstance n edges kPrime).numStates)
    (a : Fin (gadgetDFAInstance n edges kPrime).numAlpha) :
    ((gadgetDFAInstance n edges kPrime).toDFA.step q a).val =
      if q.val < n then
        if a.val < n then n + 2
        else if a.val < n + edges.length then
          let e := edges.getD (a.val - n) (0, 0)
          if e.1 = q.val then e.2 else if e.2 = q.val then e.1 else n + 2
        else if a.val = n + edges.length then n + 1
        else n + 2
      else if q.val = n then
        if a.val < n then a.val else n + 2
      else n + 2 := by
  have hq : q.val < n + 3 := by rw [← gadgetDFAInstance_numStates n edges kPrime]; exact q.isLt
  have ha : a.val < n + edges.length + 1 + gadgetTheta n edges.length := by
    rw [← gadgetDFAInstance_numAlpha n edges kPrime]; exact a.isLt
  rw [DSAMinInstance.toDFA_step]
  dsimp only
  rw [DSAMinInstance.stepClamped_eq]
  have hrow : (gadgetDFAInstance n edges kPrime).table.getD q.val [] =
      gadgetRow n edges q.val := by
    simp only [gadgetDFAInstance, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hq] : q.val < ((List.range (n + 3)).map _).length),
      List.getElem_map, List.getElem_range, Option.getD_some]
  dsimp only
  rw [hrow]
  have hcell : (gadgetRow n edges q.val).getD a.val 0 =
      if q.val < n then
        if a.val < n then n + 2
        else if a.val < n + edges.length then
          let e := edges.getD (a.val - n) (0, 0)
          if e.1 = q.val then e.2 else if e.2 = q.val then e.1 else n + 2
        else if a.val = n + edges.length then n + 1
        else n + 2
      else if q.val = n then
        if a.val < n then a.val else n + 2
      else n + 2 := by
    dsimp only [gadgetRow]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ha]),
      Option.getD_some, List.getElem_map, List.getElem_range]
  rw [hcell]
  have hlt : (if q.val < n then
      if a.val < n then n + 2
      else if a.val < n + edges.length then
        let e := edges.getD (a.val - n) (0, 0)
        if e.1 = q.val then e.2 else if e.2 = q.val then e.1 else n + 2
      else if a.val = n + edges.length then n + 1
      else n + 2
    else if q.val = n then
      if a.val < n then a.val else n + 2
    else n + 2) < (gadgetDFAInstance n edges kPrime).numStates := by
    have hnumS := gadgetDFAInstance_numStates n edges kPrime
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try omega
    · have hmem : edges.getD (a.val - n) (0, 0) ∈ edges := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : a.val - n < edges.length), Option.getD_some]
        exact List.getElem_mem _
      have := hedges_wf _ hmem; omega
    · have hmem : edges.getD (a.val - n) (0, 0) ∈ edges := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : a.val - n < edges.length), Option.getD_some]
        exact List.getElem_mem _
      have := hedges_wf _ hmem; omega
  exact ite_eq_left_iff.2 fun h => absurd hlt h

public theorem gStep_init_symV {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (v : Fin n) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateInit n edges kPrime)
      (gSymV n edges kPrime v) = gStateV n edges kPrime v := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  simp [gStateInit, gSymV, gStateV, v.isLt]

public theorem gStep_init_nonV {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (a : Fin (gadgetDFAInstance n edges kPrime).numAlpha) (ha : n ≤ a.val) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateInit n edges kPrime) a =
      gStateSink n edges kPrime := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  simp [gStateInit, gStateSink, Nat.not_lt.2 ha]

public theorem gStep_v_symV {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (u v : Fin n) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateV n edges kPrime u)
      (gSymV n edges kPrime v) = gStateSink n edges kPrime := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  simp [gStateV, gSymV, gStateSink, u.isLt, v.isLt]

public theorem gStep_v_symDollar {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (u : Fin n) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateV n edges kPrime u)
      (gSymDollar n edges kPrime) = gStateAcc n edges kPrime := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  simp [gStateV, gSymDollar, gStateAcc, u.isLt]

public theorem gStep_v_symD {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (u : Fin n)
    (d : Fin (gadgetTheta n edges.length)) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateV n edges kPrime u)
      (gSymD n edges kPrime d) = gStateSink n edges kPrime := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  have h1 : ¬ (n + edges.length + 1 + d.val < n) := by omega
  have h2 : ¬ (n + edges.length + 1 + d.val < n + edges.length) := by omega
  have h3 : n + edges.length + 1 + d.val ≠ n + edges.length := by omega
  simp [gStateV, gSymD, gStateSink, u.isLt, h1, h2, h3]

public theorem gStep_v_symE_fst {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (u v : Fin n)
    (e : Fin edges.length) (he : edges[e.val] = (u.val, v.val)) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateV n edges kPrime u)
      (gSymE n edges kPrime e) = gStateV n edges kPrime v := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  have h1 : ¬ (n + e.val < n) := by omega
  have h2 : n + e.val < n + edges.length := by omega
  have hget : edges.getD (n + e.val - n) (0, 0) = (u.val, v.val) := by
    rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt,
      Option.getD_some, he]
  dsimp only [gStateV, gSymE]
  rw [hget]
  simp only [u.isLt, h1, h2, ↓reduceIte]

public theorem gStep_v_symE_snd {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (u v : Fin n)
    (e : Fin edges.length) (he : edges[e.val] = (v.val, u.val)) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateV n edges kPrime u)
      (gSymE n edges kPrime e) = gStateV n edges kPrime v := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  have hne : v.val ≠ u.val := by
    have hmem : (v.val, u.val) ∈ edges := he ▸ List.getElem_mem e.isLt
    have := hedges_wf _ hmem; omega
  have h1 : ¬ (n + e.val < n) := by omega
  have h2 : n + e.val < n + edges.length := by omega
  have hget : edges.getD (n + e.val - n) (0, 0) = (v.val, u.val) := by
    rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt,
      Option.getD_some, he]
  dsimp only [gStateV, gSymE]
  rw [hget]
  simp only [u.isLt, h1, h2, hne, ↓reduceIte]

public theorem gStep_v_symE_other {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n) (u : Fin n)
    (e : Fin edges.length) (h1 : edges[e.val].1 ≠ u.val) (h2 : edges[e.val].2 ≠ u.val) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateV n edges kPrime u)
      (gSymE n edges kPrime e) = gStateSink n edges kPrime := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  have ha1 : ¬ (n + e.val < n) := by omega
  have ha2 : n + e.val < n + edges.length := by omega
  have hget : edges.getD (n + e.val - n) (0, 0) = edges[e.val] := by
    rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt,
      Option.getD_some]
  dsimp only [gStateV, gSymE, gStateSink]
  rw [hget]
  simp only [u.isLt, ha1, ha2, h1, h2, ↓reduceIte]

public theorem gStep_acc {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (a : Fin (gadgetDFAInstance n edges kPrime).numAlpha) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateAcc n edges kPrime) a =
      gStateSink n edges kPrime := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  have h1 : ¬ (n + 1 < n) := by omega
  simp [gStateAcc, gStateSink, h1]

public theorem gStep_sink {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (a : Fin (gadgetDFAInstance n edges kPrime).numAlpha) :
    (gadgetDFAInstance n edges kPrime).toDFA.step (gStateSink n edges kPrime) a =
      gStateSink n edges kPrime := by
  apply Fin.ext
  rw [gStep_val n edges kPrime hedges_wf]
  have h1 : ¬ (n + 2 < n) := by omega
  simp [gStateSink, h1]

public theorem gEvalFrom_sink {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (w : List (Fin (gadgetDFAInstance n edges kPrime).numAlpha)) :
    (gadgetDFAInstance n edges kPrime).toDFA.evalFrom (gStateSink n edges kPrime) w =
      gStateSink n edges kPrime := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rw [DFA.evalFrom_cons, gStep_sink hedges_wf, ih]

public theorem gAcceptsFrom_sink {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (w : List (Fin (gadgetDFAInstance n edges kPrime).numAlpha)) :
    w ∉ (gadgetDFAInstance n edges kPrime).toDFA.acceptsFrom (gStateSink n edges kPrime) := by
  rw [DFA.mem_acceptsFrom, gEvalFrom_sink hedges_wf, gAccept_iff]
  intro h
  have := congrArg Fin.val h
  simp [gStateSink, gStateAcc] at this

public theorem gAcceptsFrom_acc {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (w : List (Fin (gadgetDFAInstance n edges kPrime).numAlpha)) :
    w ∈ (gadgetDFAInstance n edges kPrime).toDFA.acceptsFrom (gStateAcc n edges kPrime) ↔
      w = [] := by
  cases w with
  | nil => simp [DFA.mem_acceptsFrom, gAccept_iff]
  | cons a rest =>
    rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons, gStep_acc hedges_wf, gEvalFrom_sink hedges_wf,
      gAccept_iff]
    constructor
    · intro h; have := congrArg Fin.val h; simp [gStateSink, gStateAcc] at this
    · intro h; cases h

/-! ### Reverse Direction: Any Equivalent DSA of Size `≤ k` Yields a Vertex Cover of Size `≤ k'` -/

/-- Concatenating a zero-remainder DSA run with a second run gives a combined run. -/
private theorem runFrom_append_of_nil {α Q : Type*} {A : DSA α Q} {q₁ q₂ q₃ : Q}
    {w₁ w₂ rem : List α} (h₁ : A.RunFrom q₁ w₁ q₂ []) (h₂ : A.RunFrom q₂ w₂ q₃ rem) :
    A.RunFrom q₁ (w₁ ++ w₂) q₃ rem := by
  generalize hrem : ([] : List α) = r at h₁
  induction h₁ with
  | stop _ => subst hrem; simpa only [List.nil_append] using h₂
  | step hsrc hdst hmv _ ih =>
    rw [List.append_assoc]
    exact DSA.RunFrom.step hsrc hdst hmv (ih h₂ hrem)

/-- If a DSA reaches state `q` with empty remainder on word `w₁`, then `AcceptsFrom q` equals the
left quotient `{ w₂ | w₁ ++ w₂ ∈ A.language }`. -/
private theorem acceptsFrom_eq_leftQuot_of_runFrom_nil {α Q : Type*} {A : DSA α Q}
    {q : Q} {w₁ : List α} (hrun : A.RunFrom A.init w₁ q []) :
    ∀ w₂, w₂ ∈ A.AcceptsFrom q ↔ w₁ ++ w₂ ∈ A.language := by
  intro w₂
  rw [DSA.mem_acceptsFrom_iff, DSA.language_eq_acceptsFrom_init, DSA.mem_acceptsFrom_iff]
  constructor
  · rintro ⟨qEnd, hacc, h2⟩
    exact ⟨qEnd, hacc, runFrom_append_of_nil hrun h2⟩
  · rintro ⟨qEnd, hacc, h12⟩
    obtain ⟨⟨q₂, rem₂⟩, h2, _⟩ := A.existsUnique_runFrom q w₂
    obtain ⟨rfl, rfl⟩ := h12.unique (runFrom_append_of_nil hrun h2)
    exact ⟨qEnd, hacc, h2⟩

/-- **D-transition forcing lemma**: if `u ≠ []` is accepted from `q` while `c :: u` is rejected
from `q`, then `A` must have a transition out of `q` whose label starts with `c`. -/
private theorem exists_trans_head_of_accepts_not_cons {α Q : Type*} {A : DSA α Q}
    {q : Q} {c : α} {u : List α} (hu_ne : u ≠ [])
    (hacc : u ∈ A.AcceptsFrom q) (hrej : c :: u ∉ A.AcceptsFrom q) :
    ∃ t ∈ A.transitions, t.src = q ∧ t.label.head? = some c := by
  by_contra hno
  push Not at hno
  have hno_out : ∀ l ∈ A.out q, l.head? ≠ some c := by
    intro l hl
    obtain ⟨dst, ht⟩ := DSA.mem_out.1 hl
    exact hno ⟨q, l, dst⟩ ht rfl
  have hsuf_cons : ∀ {l xs : List α}, l ∈ A.out q → l <:+ c :: xs → l <:+ xs := by
    intro l xs hl hsuf
    obtain ⟨pre, hpre⟩ := hsuf
    cases pre with
    | nil =>
      simp only [List.nil_append] at hpre
      exact absurd (by rw [hpre]; rfl) (hno_out l hl)
    | cons a pre' =>
      simp only [List.cons_append] at hpre
      injection hpre with _ htail
      exact ⟨pre', htail⟩
  obtain ⟨qEnd, hqEnd, hrun⟩ := DSA.mem_acceptsFrom_iff.1 hacc
  cases hrun with
  | stop _ => exact absurd rfl hu_ne
  | @step _ q' _ u₁ u₂ _ t hsrc hdst hmv hrest =>
    have hmv_c : A.IsMove t (c :: u₁) := by
      refine ⟨hmv.mem_transitions, ?_, ?_⟩
      · refine ⟨hmv.longest.mem, hmv.longest.isSuffix.trans ⟨[c], rfl⟩, fun l hl hls => ?_⟩
        exact hmv.longest.le_length l hl (hsuf_cons (hsrc ▸ hl) hls)
      · intro p hp hne l hl hlp
        cases p with
        | nil => exact A.ne_nil_of_mem_out hl (List.suffix_nil.1 hlp)
        | cons x p' =>
          obtain ⟨suf, hsuf⟩ := hp
          simp only [List.cons_append] at hsuf
          injection hsuf with hx htail
          subst hx
          have hp'_pref : p' <+: u₁ := ⟨suf, htail⟩
          have hp'_ne : p' ≠ u₁ := fun h => hne (by rw [h])
          exact hmv.no_proper_prefix p' hp'_pref hp'_ne l hl (hsuf_cons (hsrc ▸ hl) hlp)
    have hrun_c : A.RunFrom q ((c :: u₁) ++ u₂) qEnd [] :=
      DSA.RunFrom.step hsrc hdst hmv_c hrest
    exact hrej (DSA.mem_acceptsFrom_iff.2 ⟨qEnd, hqEnd, hrun_c⟩)

/-- Evaluating `M_G` on `[symV u] ++ replicate j (symE e)` alternates between `u` and `v`. -/
private theorem gEval_edge_oscillate {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (e : Fin edges.length) (u v : Fin n) (he : edges[e.val] = (u.val, v.val)) (j : ℕ) :
    (gadgetDFAInstance n edges kPrime).toDFA.eval
      (gSymV n edges kPrime u :: List.replicate j (gSymE n edges kPrime e)) =
      if Even j then gStateV n edges kPrime u else gStateV n edges kPrime v := by
  induction j with
  | zero =>
    simp only [List.replicate_zero, DFA.eval, gStart_eq, DFA.evalFrom_cons,
      gStep_init_symV hedges_wf u, DFA.evalFrom_nil, Even.zero, ↓reduceIte]
  | succ k ih =>
    have hrep : gSymV n edges kPrime u :: List.replicate (k + 1) (gSymE n edges kPrime e) =
        (gSymV n edges kPrime u :: List.replicate k (gSymE n edges kPrime e)) ++
          [gSymE n edges kPrime e] := by
      rw [List.replicate_succ', List.cons_append]
    rw [hrep, DFA.eval_append_singleton, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 hk
      simp only [hk, ↓reduceIte, hk1]
      exact gStep_v_symE_fst hedges_wf u v e he
    · have hk1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      simp only [hk, ↓reduceIte, hk1]
      exact gStep_v_symE_snd hedges_wf v u e he

/-- **Reverse soundness of the Vertex-Cover reduction**: any DSA language equivalent to `M_G` of
total size `≤ (kPrime + 1) * 2θ + (2θ - 1)` yields a vertex cover of `(Fin n, edges)` of size
`≤ kPrime`. -/
public theorem gadgetDFAInstance_reverse {n : ℕ} {edges : List (ℕ × ℕ)} {kPrime : ℕ}
    (hn : 3 ≤ n)
    (hedges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n)
    (hedges_star : (∀ i < n - 3, (i, n - 3) ∈ edges) ∧
      (n - 3, n - 2) ∈ edges ∧ (n - 3, n - 1) ∈ edges)
    (hmem : gadgetDFAInstance n edges kPrime ∈ DSAMinimization) :
    ∃ C : Finset (Fin n),
      (∀ e ∈ edges, (∃ u ∈ C, u.val = e.1) ∨ (∃ v ∈ C, v.val = e.2)) ∧
      C.card ≤ kPrime := by
  classical
  obtain ⟨Q, _, A, hlang, hsz⟩ := mem_DSAMinimization_iff.1 hmem
  let M := (gadgetDFAInstance n edges kPrime).toDFA
  let theta := gadgetTheta n edges.length
  let C : Finset (Fin n) := Finset.univ.filter fun v =>
    ∃ q : Q, A.AcceptsFrom q = M.acceptsFrom (gStateV n edges kPrime v)
  refine ⟨C, ?_, ?_⟩
  · -- 1. `C` covers every edge `e ∈ edges`.
    intro e he_mem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he_mem
    have hwf := hedges_wf e he_mem
    let eFin : Fin edges.length := ⟨idx, hidx⟩
    let u : Fin n := ⟨e.1, by omega⟩
    let v : Fin n := ⟨e.2, hwf.2⟩
    have he_eq : edges[eFin.val] = (u.val, v.val) := hget
    let L : ℕ := A.transitions.sup fun t => t.label.length
    let r : ℕ := 2 * (L + 1)
    let w' : List (Fin (gadgetDFAInstance n edges kPrime).numAlpha) :=
      List.replicate r (gSymE n edges kPrime eFin) ++ [gSymDollar n edges kPrime]
    let w : List (Fin (gadgetDFAInstance n edges kPrime).numAlpha) :=
      gSymV n edges kPrime u :: w'
    have hw_acc : w ∈ A.language := by
      rw [hlang, DFA.mem_accepts]
      have hw_split : w = (gSymV n edges kPrime u ::
          List.replicate r (gSymE n edges kPrime eFin)) ++ [gSymDollar n edges kPrime] := rfl
      rw [hw_split, DFA.eval_append_singleton, gEval_edge_oscillate hedges_wf eFin u v he_eq r]
      have hr_even : Even r := ⟨L + 1, by omega⟩
      simp only [hr_even, ↓reduceIte, gStep_v_symDollar hedges_wf u, gAccept_iff]
    rw [DSA.language_eq_acceptsFrom_init, DSA.mem_acceptsFrom_iff] at hw_acc
    obtain ⟨qEnd, hqEnd, hrun⟩ := hw_acc
    generalize hw_eq : w = w0 at hrun
    cases hrun with
    | stop _ => exact absurd hw_eq (List.cons_ne_nil _ _)
    | @step _ q₁ _ w₁ w₂ _ t₁ hsrc hdst hmv hrest =>
      have hw12 : w₁ ++ w₂ = w := hw_eq.symm
      -- First move cannot consume all of `w`, else `t₁` would also fire on `w'`!
      have hw₂_ne : w₂ ≠ [] := by
        intro hw₂
        subst hw₂
        rw [List.append_nil] at hw12
        subst hw12
        have hlen_t₁ : t₁.label.length ≤ L :=
          Finset.le_sup (f := fun t : Transition _ Q => t.label.length) hmv.mem_transitions
        have ht₁_suf_w' : t₁.label <:+ w' := by
          obtain ⟨pre, hpre⟩ := hmv.longest.isSuffix
          cases pre with
          | nil =>
            have := congrArg List.length hpre
            simp [w, w', r] at this; omega
          | cons a pre' =>
            simp only [List.cons_append] at hpre
            injection hpre with _ htail
            exact ⟨pre', htail⟩
        have hmv_w' : A.IsMove t₁ w' := by
          refine ⟨hmv.mem_transitions, ?_, ?_⟩
          · refine ⟨hmv.longest.mem, ht₁_suf_w', fun l hl hlw' =>
              hmv.longest.le_length l hl (hlw'.trans ⟨[gSymV n edges kPrime u], rfl⟩)⟩
          · intro p hp hp_ne l hl hlp
            have hp1 : gSymV n edges kPrime u :: p <+: w := by
              obtain ⟨s, hs⟩ := hp; exact ⟨s, by simp [w, hs]⟩
            have hp1_ne : gSymV n edges kPrime u :: p ≠ w := fun h => by
              injection h with _ h'; exact hp_ne h'
            exact hmv.no_proper_prefix _ hp1 hp1_ne l hl
              (hlp.trans ⟨[gSymV n edges kPrime u], rfl⟩)
        have hq1_eq : q₁ = qEnd :=
          (hrest.unique (DSA.RunFrom.stop (A.hasNoMovePrefix_nil q₁))).1.symm
        have hw'_acc : w' ∈ A.language := by
          rw [DSA.language_eq_acceptsFrom_init, DSA.mem_acceptsFrom_iff]
          exact ⟨qEnd, hqEnd, by
            simpa only [List.append_nil] using DSA.RunFrom.step hsrc (hdst.trans hq1_eq) hmv_w'
              (DSA.RunFrom.stop (A.hasNoMovePrefix_nil qEnd))⟩
        rw [hlang, DFA.mem_accepts] at hw'_acc
        have hw'_cons : w' = gSymE n edges kPrime eFin ::
            (List.replicate (r - 1) (gSymE n edges kPrime eFin) ++
              [gSymDollar n edges kPrime]) := by
          dsimp only [w']; rw [show r = (r - 1) + 1 from by omega, List.replicate_succ]; rfl
        rw [hw'_cons, DFA.eval, gStart_eq, DFA.evalFrom_cons,
          gStep_init_nonV hedges_wf _ (by rw [gSymE_val]; omega),
          gEvalFrom_sink hedges_wf, gAccept_iff] at hw'_acc
        have := congrArg Fin.val hw'_acc; simp [gStateSink, gStateAcc] at this
      -- Thus `w₁` is a nonempty proper prefix of `w = symV u :: replicate r (symE e) ++ [$]`.
      have hw₁_ne : w₁ ≠ [] := hmv.ne_nil
      have hw₁_lt : w₁.length < w.length := by
        have := congrArg List.length hw12
        have hw₂_pos : 0 < w₂.length := List.length_pos_iff.2 hw₂_ne
        rw [List.length_append] at this; omega
      have hw₁_eq : w₁ = gSymV n edges kPrime u ::
          List.replicate (w₁.length - 1) (gSymE n edges kPrime eFin) := by
        have hw₁_pref : w₁ <+: w := ⟨w₂, hw12⟩
        have hw₁_len_le : w₁.length ≤ r + 1 := by
          have : w.length = r + 2 := by simp [w, w']
          omega
        have hw₁_pref2 : w₁ <+:
            gSymV n edges kPrime u :: List.replicate r (gSymE n edges kPrime eFin) :=
          isPrefix_of_isPrefix_of_length_le hw₁_pref
            (List.prefix_append (gSymV n edges kPrime u ::
              List.replicate r (gSymE n edges kPrime eFin)) [gSymDollar n edges kPrime])
            (by simp; omega)
        cases w₁ with
        | nil => exact absurd rfl hw₁_ne
        | cons c cs =>
          obtain ⟨suf, hsuf⟩ := hw₁_pref2
          simp only [List.cons_append] at hsuf
          injection hsuf with hc hcs
          subst hc
          have hcs_eq : cs = List.replicate cs.length (gSymE n edges kPrime eFin) := by
            apply List.ext_getElem (by simp)
            intro i hi₁ hi₂
            have hget_cs : (cs ++ suf)[i]'(by rw [List.length_append]; omega) =
                (List.replicate r (gSymE n edges kPrime eFin))[i]'(by
                  rw [← hcs, List.length_append]; omega) := by
              simp [hcs]
            rw [List.getElem_append_left hi₁, List.getElem_replicate] at hget_cs
            rw [hget_cs, List.getElem_replicate]
          simp only [List.length_cons, Nat.add_sub_cancel]
          exact congrArg (List.cons _) hcs_eq
      have hrun1 : A.RunFrom A.init w₁ q₁ [] := by
        simpa only [List.append_nil] using
          DSA.RunFrom.step hsrc hdst hmv (DSA.RunFrom.stop (A.hasNoMovePrefix_nil q₁))
      have hq₁_lang : A.AcceptsFrom q₁ = M.acceptsFrom (M.eval w₁) := by
        ext z
        rw [acceptsFrom_eq_leftQuot_of_runFrom_nil hrun1, hlang, DFA.mem_accepts,
          DFA.mem_acceptsFrom, DFA.eval, DFA.evalFrom_of_append]
      rw [hw₁_eq, gEval_edge_oscillate hedges_wf eFin u v he_eq (w₁.length - 1)] at hq₁_lang
      by_cases hev : Even (w₁.length - 1)
      · left; refine ⟨u, ?_, rfl⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨q₁, by simpa only [hev, ↓reduceIte] using hq₁_lang⟩
      · right; refine ⟨v, ?_, rfl⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨q₁, by simpa only [hev, ↓reduceIte] using hq₁_lang⟩
  · -- 2. `C.card ≤ kPrime` via pairwise distinct states and `D`-transition counting.
    have hchoose : ∀ v : { v : Fin n // v ∈ C },
        ∃ q : Q, A.AcceptsFrom q = M.acceptsFrom (gStateV n edges kPrime v.1) := fun v =>
      (Finset.mem_filter.1 v.2).2
    choose qOf hqOf using hchoose
    let stOf : Option { v : Fin n // v ∈ C } → Q
      | none => A.init
      | some v => qOf v
    have hdollar_v : ∀ v : Fin n,
        [gSymDollar n edges kPrime] ∈ M.acceptsFrom (gStateV n edges kPrime v) := by
      intro v
      rw [DFA.mem_acceptsFrom, DFA.evalFrom_singleton, gStep_v_symDollar hedges_wf v, gAccept_iff]
    have hdollar_init :
        [gSymDollar n edges kPrime] ∉ M.acceptsFrom (gStateInit n edges kPrime) := by
      rw [DFA.mem_acceptsFrom, DFA.evalFrom_singleton,
        gStep_init_nonV hedges_wf _ (by rw [gSymDollar_val]; omega), gAccept_iff]
      intro h; have := congrArg Fin.val h; simp [gStateSink, gStateAcc] at this
    have hv_sep : ∀ u v : Fin n, u ≠ v →
        M.acceptsFrom (gStateV n edges kPrime u) ≠ M.acceptsFrom (gStateV n edges kPrime v) := by
      intro u v huv heq
      have hex_edge : ∃ ep ∈ edges,
          ((ep.1 = u.val ∨ ep.2 = u.val) ∧ ep.1 ≠ v.val ∧ ep.2 ≠ v.val) ∨
          ((ep.1 = v.val ∨ ep.2 = v.val) ∧ ep.1 ≠ u.val ∧ ep.2 ≠ u.val) := by
        by_cases hu_ap : u.val = n - 3
        · by_cases hv_l1 : v.val = n - 2
          · exact ⟨(n - 3, n - 1), hedges_star.2.2,
              Or.inl ⟨Or.inl hu_ap.symm, by omega, by omega⟩⟩
          · exact ⟨(n - 3, n - 2), hedges_star.2.1,
              Or.inl ⟨Or.inl hu_ap.symm, by omega, by omega⟩⟩
        · by_cases hv_ap : v.val = n - 3
          · by_cases hu_l1 : u.val = n - 2
            · exact ⟨(n - 3, n - 1), hedges_star.2.2,
                Or.inr ⟨Or.inl hv_ap.symm, by omega, by omega⟩⟩
            · exact ⟨(n - 3, n - 2), hedges_star.2.1,
                Or.inr ⟨Or.inl hv_ap.symm, by omega, by omega⟩⟩
          · by_cases hu_small : u.val < n - 3
            · exact ⟨(u.val, n - 3), hedges_star.1 u.val hu_small,
                Or.inl ⟨Or.inl rfl, fun h => huv (Fin.ext h), fun h => hv_ap h.symm⟩⟩
            · by_cases hu_l1 : u.val = n - 2
              · exact ⟨(n - 3, n - 2), hedges_star.2.1,
                  Or.inl ⟨Or.inr hu_l1.symm, fun h => hv_ap h.symm,
                    fun h => huv (Fin.ext (by dsimp only at h; omega))⟩⟩
              · have hu_l2 : u.val = n - 1 := by omega
                exact ⟨(n - 3, n - 1), hedges_star.2.2,
                  Or.inl ⟨Or.inr hu_l2.symm, fun h => hv_ap h.symm,
                    fun h => huv (Fin.ext (by dsimp only at h; omega))⟩⟩
      obtain ⟨ep, hep_mem, hcase⟩ := hex_edge
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hep_mem
      let eFin : Fin edges.length := ⟨idx, hidx⟩
      have hstep_acc : ∀ x : Fin n, (ep.1 = x.val ∨ ep.2 = x.val) →
          [gSymE n edges kPrime eFin, gSymDollar n edges kPrime] ∈
            M.acceptsFrom (gStateV n edges kPrime x) := by
        intro x hx
        have hwf := hedges_wf ep hep_mem
        rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons]
        rcases hx with hx1 | hx2
        · rw [gStep_v_symE_fst hedges_wf x ⟨ep.2, hwf.2⟩ eFin (hget.trans (Prod.ext hx1 rfl)),
            DFA.evalFrom_singleton, gStep_v_symDollar hedges_wf, gAccept_iff]
        · rw [gStep_v_symE_snd hedges_wf x ⟨ep.1, by omega⟩ eFin (hget.trans (Prod.ext rfl hx2)),
            DFA.evalFrom_singleton, gStep_v_symDollar hedges_wf, gAccept_iff]
      have hstep_rej : ∀ x : Fin n, ep.1 ≠ x.val → ep.2 ≠ x.val →
          [gSymE n edges kPrime eFin, gSymDollar n edges kPrime] ∉
            M.acceptsFrom (gStateV n edges kPrime x) := by
        intro x h1 h2
        rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons,
          gStep_v_symE_other hedges_wf x eFin (hget.symm ▸ h1) (hget.symm ▸ h2),
          gEvalFrom_sink hedges_wf, gAccept_iff]
        intro h; have := congrArg Fin.val h; simp [gStateSink, gStateAcc] at this
      rcases hcase with ⟨hu_in, hv1, hv2⟩ | ⟨hv_in, hu1, hu2⟩
      · exact hstep_rej v hv1 hv2 (heq ▸ hstep_acc u hu_in)
      · exact hstep_rej u hu1 hu2 (heq.symm ▸ hstep_acc v hv_in)
    have hst_inj : Function.Injective stOf := by
      intro s₁ s₂ heq
      cases s₁ with
      | none =>
        cases s₂ with
        | none => rfl
        | some v₂ =>
          have hlang_eq : M.acceptsFrom (gStateInit n edges kPrime) =
              M.acceptsFrom (gStateV n edges kPrime v₂.1) := by
            rw [← gStart_eq, ← DFA.accepts, ← hlang, DSA.language_eq_acceptsFrom_init]
            exact (congrArg A.AcceptsFrom heq).trans (hqOf v₂)
          exact absurd (hlang_eq.symm ▸ hdollar_v v₂.1) hdollar_init
      | some v₁ =>
        cases s₂ with
        | none =>
          have hlang_eq : M.acceptsFrom (gStateInit n edges kPrime) =
              M.acceptsFrom (gStateV n edges kPrime v₁.1) := by
            rw [← gStart_eq, ← DFA.accepts, ← hlang, DSA.language_eq_acceptsFrom_init]
            exact (congrArg A.AcceptsFrom heq.symm).trans (hqOf v₁)
          exact absurd (hlang_eq.symm ▸ hdollar_v v₁.1) hdollar_init
        | some v₂ =>
          have hlang_eq : M.acceptsFrom (gStateV n edges kPrime v₁.1) =
              M.acceptsFrom (gStateV n edges kPrime v₂.1) :=
            (hqOf v₁).symm.trans ((congrArg A.AcceptsFrom heq).trans (hqOf v₂))
          by_contra hne
          exact hv_sep v₁.1 v₂.1 (fun h => hne (congrArg some (Subtype.ext h))) hlang_eq
    have hD_exists : ∀ p : Option { v : Fin n // v ∈ C } × Fin theta,
        ∃ t ∈ A.transitions, t.src = stOf p.1 ∧
          t.label.head? = some (gSymD n edges kPrime p.2) := by
      rintro ⟨s, d⟩
      cases s with
      | none =>
        let u0 := [gSymV n edges kPrime ⟨0, by omega⟩, gSymDollar n edges kPrime]
        have hacc0 : u0 ∈ A.AcceptsFrom A.init := by
          rw [← DSA.language_eq_acceptsFrom_init, hlang, DFA.mem_accepts, DFA.eval, gStart_eq,
            DFA.evalFrom_cons, gStep_init_symV hedges_wf, DFA.evalFrom_singleton,
            gStep_v_symDollar hedges_wf, gAccept_iff]
        have hrej0 : gSymD n edges kPrime d :: u0 ∉ A.AcceptsFrom A.init := by
          rw [← DSA.language_eq_acceptsFrom_init, hlang, DFA.mem_accepts, DFA.eval, gStart_eq,
            DFA.evalFrom_cons, gStep_init_nonV hedges_wf _ (by rw [gSymD_val]; omega),
            gEvalFrom_sink hedges_wf, gAccept_iff]
          intro h; have := congrArg Fin.val h; simp [gStateSink, gStateAcc] at this
        exact exists_trans_head_of_accepts_not_cons (List.cons_ne_nil _ _) hacc0 hrej0
      | some v =>
        have haccv : [gSymDollar n edges kPrime] ∈ A.AcceptsFrom (qOf v) := by
          rw [hqOf v]; exact hdollar_v v.1
        have hrejv : gSymD n edges kPrime d :: [gSymDollar n edges kPrime] ∉
            A.AcceptsFrom (qOf v) := by
          rw [hqOf v, DFA.mem_acceptsFrom, DFA.evalFrom_cons, gStep_v_symD hedges_wf v.1 d,
            gEvalFrom_sink hedges_wf, gAccept_iff]
          intro h; have := congrArg Fin.val h; simp [gStateSink, gStateAcc] at this
        exact exists_trans_head_of_accepts_not_cons (List.cons_ne_nil _ _) haccv hrejv
    choose trOf htrMem htrSrc htrHead using hD_exists
    have htr_inj : Function.Injective trOf := by
      intro p₁ p₂ heq
      have hs : p₁.1 = p₂.1 :=
        hst_inj ((htrSrc p₁).symm.trans ((congrArg Transition.src heq).trans (htrSrc p₂)))
      have hd_sym : gSymD n edges kPrime p₁.2 = gSymD n edges kPrime p₂.2 :=
        Option.some.inj
          ((htrHead p₁).symm.trans ((congrArg (fun t => t.label.head?) heq).trans (htrHead p₂)))
      have hd : p₁.2 = p₂.2 := Fin.ext (by
        have := congrArg Fin.val hd_sym; simp [gSymD] at this; omega)
      exact Prod.ext hs hd
    have hcard_Q : C.card + 1 ≤ Fintype.card Q := by
      have := Fintype.card_le_of_injective stOf hst_inj
      simpa only [Fintype.card_option, Fintype.card_coe] using this
    have hcard_tr : (C.card + 1) * theta ≤ A.transitions.card := by
      have hle := Finset.card_le_card_of_injOn (s := Finset.univ) trOf
        (fun p _ => htrMem p) htr_inj.injOn
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_coe,
        Fintype.card_fin] using hle
    have hsum_tr : A.transitions.card ≤ ∑ t ∈ A.transitions, t.label.length := by
      calc A.transitions.card = ∑ _ ∈ A.transitions, 1 := by simp
        _ ≤ ∑ t ∈ A.transitions, t.label.length :=
          Finset.sum_le_sum fun t ht => List.length_pos_iff.2 (A.nonempty_label t ht)
    rw [DSA.totalSize_eq, gadgetDFAInstance_k] at hsz
    change Fintype.card Q + A.transitions.card + ∑ t ∈ A.transitions, t.label.length ≤
      (kPrime + 1) * (2 * theta) + (2 * theta - 1) at hsz
    by_contra hgt
    push Not at hgt
    have h1 : (kPrime + 2) * theta ≤ (C.card + 1) * theta :=
      Nat.mul_le_mul_right theta (by omega)
    have h2 : (kPrime + 2) * (2 * theta) = 2 * ((kPrime + 2) * theta) := by ring
    have h3 : (kPrime + 1) * (2 * theta) + (2 * theta - 1) < (kPrime + 2) * (2 * theta) := by
      have hpos := gadgetTheta_pos n edges.length
      have h4 : (kPrime + 2) * (2 * theta) = (kPrime + 1) * (2 * theta) + 2 * theta := by ring
      omega
    omega

end Papers.arxiv_2505_09353
