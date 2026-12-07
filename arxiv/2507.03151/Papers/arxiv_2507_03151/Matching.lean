module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil S. Mande, Swagato Sanyal, Viktor
   Zamaraev, "Complexity of learning matchings and half graphs via edge queries",
   arXiv:2507.03151 (v2), https://arxiv.org/abs/2507.03151. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.DiscreteAdversary
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2507_03151.SearchSubroutines

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Complexity of Learning Matchings via Edge Queries

This module formalizes Section 3 (`\label{sec:matching}`) and Theorem 1.1 (`\label{thm-matching}`)
of Mande, Sanyal, and Zamaraev (`arXiv:2507.03151v2`) under standard Lean axioms, establishing
exact and asymptotically tight deterministic, randomized, and quantum edge-query complexities for
learning hidden matchings $\mathcal{M}_n$.

## Main declarations

- `Papers.arxiv_2507_03151.matchingGreedyTree`,
  `Papers.arxiv_2507_03151.depth_matchingGreedyTree_le`,
  `Papers.arxiv_2507_03151.eval_matchingGreedyTree`,
  `Papers.arxiv_2507_03151.lem_matching_ub_det`: explicit greedy deterministic decision tree of
  depth $\le n(n - 1)/2$ and deterministic upper bound $\mathsf{D}(\mathcal{M}_n) \le n(n - 1)/2$.
- `Papers.arxiv_2507_03151.lem_matching_lb_det`,
  `Papers.arxiv_2507_03151.detGraphComplexity_matchingFamily`: deterministic lower bound
  $n(n - 1)/2 \le \mathsf{D}(\mathcal{M}_n)$ and exact equality
  $\mathsf{D}(\mathcal{M}_n) = n(n - 1)/2$.
- `Papers.arxiv_2507_03151.thm_classical_adversary_bound`: Aaronson's classical relational
  adversary lower bound for bounded-error randomized query complexity.
- `Papers.arxiv_2507_03151.matchingColSwapWeight`,
  `Papers.arxiv_2507_03151.randGraphComplexity_matchingFamily_ge`,
  `Papers.arxiv_2507_03151.thm_matching_rand`: column-swap weight, explicit lower bound
  $n(n - 1)/12 \le \mathsf{R}(\mathcal{M}_n)$, and $\mathsf{R}(\mathcal{M}_n) = \Theta(n^2)$.
- `Papers.arxiv_2507_03151.quantumGraphComplexity_matchingFamily_ge`,
  `Papers.arxiv_2507_03151.lem_quantum_matching`,
  `Papers.arxiv_2507_03151.matchingQuantumAlg`,
  `Papers.arxiv_2507_03151.quantumGraphComplexity_matchingFamily_le`,
  `Papers.arxiv_2507_03151.thm_matching_quantum`: $\Omega(n^{3/2})$ quantum lower bound via
  Ambainis' bipartite adversary bound and $O(n^{3/2})$ quantum upper bound via BBHT search.
- `Papers.arxiv_2507_03151.thm_matching`: combined main theorem for $\mathsf{D}(\mathcal{M}_n)$,
  $\mathsf{R}(\mathcal{M}_n)$, and $\mathsf{Q}(\mathcal{M}_n)$, with $n = 4$ non-vacuity checks.

## Source correspondence

Anchored to `main-journal.tex` (`arXiv:2507.03151v2`):

- Theorem 1.1 (`\label{thm-matching}`, lines 215–223): `thm_matching`.
- Lemma 3.1 (`\label{lem:matchingub-det}`, lines 391–398): `matchingGreedyTree`,
  `lem_matching_ub_det`.
- Lemma 3.2 (`\label{lem:matchinglb-det}`, lines 400–408): `lem_matching_lb_det`,
  `detGraphComplexity_matchingFamily`.
- Theorem 3.3 (`\label{thm: classical adversary bound}`, lines 417–427):
  `thm_classical_adversary_bound`.
- Randomized matching bound (Section 3.2, lines 431–449): `matchingColSwapWeight`,
  `randGraphComplexity_matchingFamily_ge`, `thm_matching_rand`.
- Lemma 3.7 and quantum matching bounds (`\label{lem: quantum matching}`, Section 3.3,
  lines 453–457): `quantumGraphComplexity_matchingFamily_ge`, `lem_quantum_matching`,
  `matchingQuantumAlg`, `quantumGraphComplexity_matchingFamily_le`, `thm_matching_quantum`.
-/

public section

namespace Papers.arxiv_2507_03151

private def ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : matchingFamily n :=
  ⟨permMatrixAdj π, mem_matchingFamily_iff_permMatrixAdj.mpr ⟨π, rfl⟩⟩

private noncomputable def ofFunOrDefault {n : ℕ} (acc : Fin n → Fin n) : matchingFamily n := by
  classical
  exact if h : Function.Bijective acc then ofPerm (Equiv.ofBijective acc h)
    else ofPerm (Equiv.refl (Fin n))

private lemma ofFunOrDefault_eq_ofPerm {n : ℕ} {acc : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} (h : acc = π) : ofFunOrDefault acc = ofPerm π := by
  classical
  have hbij : Function.Bijective acc := h ▸ π.bijective
  dsimp only [ofFunOrDefault]
  rw [dite_eq_left hbij]
  exact Subtype.ext (congrArg permMatrixAdj (Equiv.ext fun k ↦ congrFun h k))

/-! ### Deterministic Upper Bound -/

private def findCol {n : ℕ} (i dflt : Fin n) :
    List (Fin n) → QueryComplexity.DTree (Fin n × Fin n) Bool (Fin n)
  | [] => .leaf dflt
  | c :: cs => .node (i, c) fun b ↦ if b then .leaf c else findCol i dflt cs

private lemma depth_findCol {n : ℕ} (i dflt : Fin n) (cs : List (Fin n)) :
    (findCol i dflt cs).depth ≤ cs.length := by
  induction cs with
  | nil => simp [findCol]
  | cons c cs ih =>
    rw [findCol, QueryComplexity.DTree.depth_node, List.length_cons]
    have hsup : (Finset.univ.sup fun b : Bool ↦
        (if b then QueryComplexity.DTree.leaf c else findCol i dflt cs).depth) ≤ cs.length :=
      Finset.sup_le fun b _ ↦ by cases b <;> simp [ih]
    omega

private lemma eval_findCol_perm {n : ℕ} (i dflt : Fin n) (cs : List (Fin n))
    (π : Equiv.Perm (Fin n)) (hmem : π i ∈ dflt :: cs) :
    (findCol i dflt cs).eval (permMatrixAdj π) = π i := by
  induction cs with
  | nil => simp only [List.mem_singleton] at hmem; simp [findCol, hmem]
  | cons c cs ih =>
    rw [findCol, QueryComplexity.DTree.eval_node, permMatrixAdj_apply]
    by_cases hci : c = π i
    · subst hci; simp
    · simp only [decide_eq_false hci, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hmem with hfirst | hrest
      · exact ih (hfirst ▸ List.mem_cons_self)
      · exact ih ((List.mem_cons.mp hrest).elim (fun h ↦ absurd h.symm hci)
          (List.mem_cons_of_mem _))

private def dtreeBindLocal {I A O₁ O₂ : Type*} :
    QueryComplexity.DTree I A O₁ → (O₁ → QueryComplexity.DTree I A O₂) →
      QueryComplexity.DTree I A O₂
  | .leaf o, k => k o
  | .node i br, k => .node i fun b ↦ dtreeBindLocal (br b) k

private lemma eval_dtreeBindLocal {I A O₁ O₂ : Type*} (T : QueryComplexity.DTree I A O₁)
    (k : O₁ → QueryComplexity.DTree I A O₂) (x : I → A) :
    (dtreeBindLocal T k).eval x = (k (T.eval x)).eval x := by
  induction T with
  | leaf _ => rfl
  | node _ _ ih => simp [dtreeBindLocal, ih]

private lemma depth_dtreeBindLocal_le {I A O₁ O₂ : Type*} [Fintype A]
    (T : QueryComplexity.DTree I A O₁) (k : O₁ → QueryComplexity.DTree I A O₂)
    {d₁ d₂ : ℕ} (h₁ : T.depth ≤ d₁) (h₂ : ∀ o : O₁, (k o).depth ≤ d₂) :
    (dtreeBindLocal T k).depth ≤ d₁ + d₂ := by
  induction T generalizing d₁ with
  | leaf o => exact (h₂ o).trans (Nat.le_add_left d₂ d₁)
  | node i br ih =>
    rw [dtreeBindLocal, QueryComplexity.DTree.depth_node]
    rw [QueryComplexity.DTree.depth_node] at h₁
    have hsup : (Finset.univ.sup fun a : A ↦ (dtreeBindLocal (br a) k).depth) ≤ (d₁ - 1) + d₂ :=
      Finset.sup_le fun a _ ↦ ih a (by
        have ha := Finset.le_sup (f := fun b : A ↦ (br b).depth) (Finset.mem_univ a); omega)
    omega

private noncomputable def matchRowsTree {n : ℕ} :
    (rs cols : List (Fin n)) → (Fin n → Fin n) →
      QueryComplexity.DTree (Fin n × Fin n) Bool (matchingFamily n)
  | [], _, acc => QueryComplexity.DTree.leaf (ofFunOrDefault acc)
  | _, [], _ => QueryComplexity.DTree.leaf (ofPerm (Equiv.refl (Fin n)))
  | i :: rs', dflt :: cs, acc =>
      dtreeBindLocal (findCol i dflt cs) fun c ↦
        if c ∈ dflt :: cs then
          matchRowsTree rs' ((dflt :: cs).erase c) (Function.update acc i c)
        else QueryComplexity.DTree.leaf (ofPerm (Equiv.refl (Fin n)))

private lemma add_mul_pred_div_two (r : ℕ) : r + r * (r - 1) / 2 = (r + 1) * r / 2 := by
  rcases r with _ | m
  · simp
  · obtain ⟨k, hk⟩ := Nat.even_mul_pred_self (m + 1)
    rw [Nat.add_sub_cancel] at hk ⊢
    have h1 : (m + 1) * m = 2 * k := by omega
    have h2 : (m + 2) * (m + 1) = 2 * (k + m + 1) := by linarith
    rw [h1, h2]; omega

private lemma depth_matchRowsTree_le {n : ℕ} :
    ∀ (rs cols : List (Fin n)) (acc : Fin n → Fin n),
      cols.length = rs.length → cols.Nodup →
      (matchRowsTree rs cols acc).depth ≤ rs.length * (rs.length - 1) / 2
  | [], _, _, _, _ => by simp [matchRowsTree]
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | i :: rs', dflt :: cs, acc, hlen, hnd => by
    rw [matchRowsTree]
    have hcs_len : cs.length = rs'.length := by simpa using hlen
    have hbind : (dtreeBindLocal (findCol i dflt cs) fun c ↦
        if c ∈ dflt :: cs then
          matchRowsTree rs' ((dflt :: cs).erase c) (Function.update acc i c)
        else QueryComplexity.DTree.leaf (ofPerm (Equiv.refl (Fin n)))).depth ≤
        cs.length + rs'.length * (rs'.length - 1) / 2 := by
      refine depth_dtreeBindLocal_le (findCol i dflt cs) _ (depth_findCol i dflt cs) fun c ↦ ?_
      split_ifs with hc
      · have her_len : ((dflt :: cs).erase c).length = rs'.length := by
          have := List.length_erase_add_one hc
          have : (dflt :: cs).length = rs'.length + 1 := by simpa using hlen
          omega
        exact depth_matchRowsTree_le rs' ((dflt :: cs).erase c) _ her_len (hnd.erase c)
      · simp
    calc _ ≤ cs.length + rs'.length * (rs'.length - 1) / 2 := hbind
      _ = rs'.length + rs'.length * (rs'.length - 1) / 2 := by rw [hcs_len]
      _ = (rs'.length + 1) * rs'.length / 2 := add_mul_pred_div_two rs'.length
      _ = (i :: rs').length * ((i :: rs').length - 1) / 2 := by simp

private lemma eval_matchRowsTree_perm {n : ℕ} :
    ∀ (rs cols : List (Fin n)) (acc : Fin n → Fin n) (π : Equiv.Perm (Fin n)),
      rs.Nodup → cols.Nodup → cols.length = rs.length →
      (∀ k : Fin n, k ∉ rs → acc k = π k) → (∀ k : Fin n, k ∈ rs → π k ∈ cols) →
      (matchRowsTree rs cols acc).eval (permMatrixAdj π) = ofPerm π
  | [], _, acc, π, _, _, _, hacc, _ => by
    rw [matchRowsTree, QueryComplexity.DTree.eval_leaf]
    exact ofFunOrDefault_eq_ofPerm (funext fun k ↦ hacc k (by simp))
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | i :: rs', dflt :: cs, acc, π, hrs_nd, hcols_nd, hlen, hacc, hcols => by
    rw [matchRowsTree, eval_dtreeBindLocal]
    have hi_mem : π i ∈ dflt :: cs := hcols i List.mem_cons_self
    rw [eval_findCol_perm i dflt cs π hi_mem]; simp only [hi_mem, ↓reduceIte]
    have her_len : ((dflt :: cs).erase (π i)).length = rs'.length := by
      have := List.length_erase_add_one hi_mem
      have : (dflt :: cs).length = rs'.length + 1 := by simpa using hlen
      omega
    refine eval_matchRowsTree_perm rs' ((dflt :: cs).erase (π i))
      (Function.update acc i (π i)) π (List.nodup_cons.mp hrs_nd).2 (hcols_nd.erase (π i))
      her_len (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki]
        exact hacc k (fun hm ↦ (List.mem_cons.mp hm).elim hki hk)
    · have hne : π k ≠ π i := fun h ↦ (List.nodup_cons.mp hrs_nd).1 (π.injective h ▸ hk)
      exact (List.mem_erase_of_ne hne).mpr (hcols k (List.mem_cons_of_mem _ hk))

/-- Explicit greedy deterministic decision tree learning a hidden matching in $\mathcal{M}_n$
using at most $n(n - 1)/2$ queries. -/
noncomputable def matchingGreedyTree (n : ℕ) :
    QueryComplexity.DTree (Fin n × Fin n) Bool (matchingFamily n) :=
  matchRowsTree (List.finRange n) (List.finRange n) id

/-- The greedy deterministic matching decision tree has worst-case depth at most
$n(n - 1)/2$. -/
theorem depth_matchingGreedyTree_le (n : ℕ) :
    (matchingGreedyTree n).depth ≤ n * (n - 1) / 2 := by
  simpa [matchingGreedyTree, List.length_finRange] using
    depth_matchRowsTree_le (List.finRange n) (List.finRange n) id rfl (List.nodup_finRange n)

/-- The greedy deterministic matching decision tree correctly identifies every matrix in
$\mathcal{M}_n$. -/
theorem eval_matchingGreedyTree (n : ℕ) (M : matchingFamily n) :
    (matchingGreedyTree n).eval M.1 = M := by
  rcases M with ⟨M, hM⟩
  obtain ⟨π, rfl⟩ := mem_matchingFamily_iff_permMatrixAdj.mp hM
  exact eval_matchRowsTree_perm (List.finRange n) (List.finRange n) id π
    (List.nodup_finRange n) (List.nodup_finRange n) rfl
    (fun k hk ↦ absurd (List.mem_finRange k) hk) (fun k _ ↦ List.mem_finRange (π k))

/-- Deterministic upper bound on learning a hidden matching: there exists a deterministic decision
tree of depth at most $n(n - 1)/2$ identifying $\mathcal{M}_n$, hence
$\mathsf{D}(\mathcal{M}_n) \le n(n - 1)/2$. -/
theorem lem_matching_ub_det (n : ℕ) :
    (∃ T : QueryComplexity.DTree (Fin n × Fin n) Bool (matchingFamily n),
      (∀ M : matchingFamily n, T.eval M.1 = M) ∧ T.depth ≤ n * (n - 1) / 2) ∧
      detGraphComplexity (matchingFamily n) ≤ n * (n - 1) / 2 :=
  ⟨⟨matchingGreedyTree n, eval_matchingGreedyTree n, depth_matchingGreedyTree_le n⟩, by
    rw [detGraphComplexity_def]
    exact (detComplexity_le_of_computes (eval_matchingGreedyTree n)).trans
      (depth_matchingGreedyTree_le n)⟩

/-! ### Deterministic Lower Bound and Exact Complexity -/

private def upperTriPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n)).offDiag.filter fun p : Fin n × Fin n ↦ p.1 < p.2

private lemma mem_upperTriPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperTriPairs n ↔ p.1 < p.2 := by
  simp only [upperTriPairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  exact ne_of_lt

private lemma card_upperTriPairs (n : ℕ) : (upperTriPairs n).card = n * (n - 1) / 2 := by
  let U := upperTriPairs n
  let L := (Finset.univ : Finset (Fin n)).offDiag.filter fun p : Fin n × Fin n ↦ p.2 < p.1
  have hUL : Disjoint U L := Finset.disjoint_left.mpr fun p hpU hpL ↦
    (lt_asymm (Finset.mem_filter.mp hpU).2 (Finset.mem_filter.mp hpL).2).elim
  have hunion : U ∪ L = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp only [U, L, upperTriPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hne ↦ (lt_or_gt_of_ne hne).imp (⟨hne, ·⟩) (⟨hne, ·⟩)⟩
  have hL_eq : L.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨Prod.swap p, ?_, Prod.swap_swap p⟩) <;>
    · rcases Finset.mem_filter.mp hp with ⟨hoff, hlt⟩; rw [Finset.mem_offDiag] at hoff
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hoff.2.1, hoff.1, hoff.2.2.symm⟩, hlt⟩
  have htot : 2 * U.card = n * n - n := by
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hUL, hL_eq, Finset.offDiag_card, Finset.card_fin] at hcard
    omega
  have hsub : n * n - n = n * (n - 1) := by
    rcases n with _ | m <;> [simp; (rw [Nat.add_sub_cancel]; ring_nf; omega)]
  rw [hsub] at htot
  calc U.card = 2 * U.card / 2 := by omega
    _ = n * (n - 1) / 2 := by rw [htot]

private def consistentPerms {n : ℕ} (Q : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ q ∈ Q, permMatrixAdj π q = false

private lemma card_ge_of_consistentPerms_subsingleton {n : ℕ} (Q : Finset (Fin n × Fin n))
    (π₀ : Equiv.Perm (Fin n)) (hπ₀ : π₀ ∈ consistentPerms Q)
    (huniq : ∀ π ∈ consistentPerms Q, π = π₀) : n * (n - 1) / 2 ≤ Q.card := by
  by_contra hlt; push Not at hlt; rw [← card_upperTriPairs n] at hlt
  let pairMap : Fin n × Fin n → Fin n × Fin n := fun q ↦
    (min q.1 (π₀.symm q.2), max q.1 (π₀.symm q.2))
  have hdiff_ne : (upperTriPairs n \ Q.image pairMap).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have h1 := (Finset.card_le_card (Finset.inter_subset_left (s₂ := upperTriPairs n))).trans
      (Finset.card_image_le (f := pairMap) (s := Q))
    omega
  obtain ⟨⟨a, b⟩, hab⟩ := hdiff_ne
  have hab_lt : a < b := mem_upperTriPairs_iff.mp (Finset.mem_sdiff.mp hab).1
  have hab_not : (a, b) ∉ Q.image pairMap := (Finset.mem_sdiff.mp hab).2
  let π₁ : Equiv.Perm (Fin n) := π₀ * Equiv.swap a b
  have hπ₁_ne : π₁ ≠ π₀ := fun heq ↦ by
    have hval := DFunLike.congr_fun heq a
    simp only [π₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hval
    exact hab_lt.ne (π₀.injective hval).symm
  refine hπ₁_ne (huniq π₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨i, j⟩ hij ↦ ?_⟩))
  rw [permMatrixAdj_apply, decide_eq_false_iff_not]; intro heq
  have hswap : Equiv.swap a b i = π₀.symm j := (Equiv.eq_symm_apply π₀).mpr heq.symm
  have hne₀ : i ≠ π₀.symm j := fun hEq ↦ by
    have h0 := (Finset.mem_filter.mp hπ₀).2 (i, j) hij
    rw [permMatrixAdj_apply, decide_eq_false_iff_not] at h0
    exact h0 ((Equiv.eq_symm_apply π₀).mp hEq).symm
  have hpair : pairMap (i, j) = (a, b) := by
    by_cases hia : i = a
    · subst hia; rw [Equiv.swap_apply_left] at hswap
      simp [pairMap, ← hswap, min_eq_left hab_lt.le, max_eq_right hab_lt.le]
    · by_cases hib : i = b
      · subst hib; rw [Equiv.swap_apply_right] at hswap
        simp [pairMap, ← hswap, min_eq_right hab_lt.le, max_eq_left hab_lt.le]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib] at hswap; exact absurd hswap hne₀
  exact hab_not (hpair ▸ Finset.mem_image_of_mem pairMap hij)

private lemma le_card_add_depth_of_consistentPerms {n : ℕ}
    (sub : QueryComplexity.DTree (Fin n × Fin n) Bool (matchingFamily n)) :
    ∀ (Q : Finset (Fin n × Fin n)),
      (consistentPerms Q).Nonempty →
      (∀ π ∈ consistentPerms Q, sub.eval (permMatrixAdj π) = ofPerm π) →
      n * (n - 1) / 2 ≤ Q.card + sub.depth := by
  induction sub with
  | leaf o =>
    intro Q ⟨π₀, hπ₀⟩ heval
    simpa using card_ge_of_consistentPerms_subsingleton Q π₀ hπ₀ fun π hπ ↦
      permMatrixAdj_injective n (congrArg Subtype.val ((heval π hπ).symm.trans (heval π₀ hπ₀)))
  | node p br ih =>
    intro Q hne heval
    by_cases hne_ins : (consistentPerms (insert p Q)).Nonempty
    · have hrec := ih false (insert p Q) hne_ins fun π hπ ↦ by
        have hp : permMatrixAdj π p = false :=
          (Finset.mem_filter.mp hπ).2 p (Finset.mem_insert_self p Q)
        have h0 := heval π (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq ↦
          (Finset.mem_filter.mp hπ).2 q (Finset.mem_insert_of_mem hq)⟩)
        rwa [QueryComplexity.DTree.eval_node, hp] at h0
      have hcard := Finset.card_insert_le p Q
      have hdep : (br false).depth + 1 ≤ (QueryComplexity.DTree.node p br).depth := by
        rw [QueryComplexity.DTree.depth_node]
        have := Finset.le_sup (f := fun b : Bool ↦ (br b).depth) (Finset.mem_univ false); omega
      omega
    · have htrue : ∀ π ∈ consistentPerms Q, permMatrixAdj π p = true := fun π hπ ↦ by
        by_contra hfalse
        exact hne_ins ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq ↦
          (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ Bool.eq_false_iff.mpr hfalse)
            ((Finset.mem_filter.mp hπ).2 q)⟩⟩
      have hrec := ih true Q hne fun π hπ ↦ by
        have h0 := heval π hπ; rwa [QueryComplexity.DTree.eval_node, htrue π hπ] at h0
      have hdep : (br true).depth ≤ (QueryComplexity.DTree.node p br).depth := by
        rw [QueryComplexity.DTree.depth_node]
        have := Finset.le_sup (f := fun b : Bool ↦ (br b).depth) (Finset.mem_univ true); omega
      omega

/-- Deterministic lower bound on learning a hidden matching: every deterministic decision tree
computing the identity on $\mathcal{M}_n$ has depth at least $n(n - 1)/2$, hence
$n(n - 1)/2 \le \mathsf{D}(\mathcal{M}_n)$. -/
theorem lem_matching_lb_det (n : ℕ) :
    (∀ T : QueryComplexity.DTree (Fin n × Fin n) Bool (matchingFamily n),
      (∀ M : matchingFamily n, T.eval M.1 = M) → n * (n - 1) / 2 ≤ T.depth) ∧
      n * (n - 1) / 2 ≤ detGraphComplexity (matchingFamily n) := by
  have htree : ∀ T : QueryComplexity.DTree (Fin n × Fin n) Bool (matchingFamily n),
      (∀ M : matchingFamily n, T.eval M.1 = M) → n * (n - 1) / 2 ≤ T.depth := fun T hT ↦ by
    have hne : (consistentPerms (∅ : Finset (Fin n × Fin n))).Nonempty :=
      ⟨Equiv.refl (Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h ↦ by simp at h⟩⟩
    simpa using le_card_add_depth_of_consistentPerms T ∅ hne fun π _ ↦ hT (ofPerm π)
  refine ⟨htree, ?_⟩
  have : Nonempty (matchingFamily n) := (matchingFamily_nonempty n).to_subtype
  obtain ⟨T, hT, hd⟩ := exists_dtree_detComplexity (matchingFamily n) id
  rw [detGraphComplexity_def, ← hd]; exact htree T hT

/-- Exact worst-case deterministic edge-query complexity of learning a hidden matching:
$\mathsf{D}(\mathcal{M}_n) = n(n - 1)/2$ for every $n \in \mathbb{N}$. -/
theorem detGraphComplexity_matchingFamily (n : ℕ) :
    detGraphComplexity (matchingFamily n) = n * (n - 1) / 2 :=
  le_antisymm (lem_matching_ub_det n).2 (lem_matching_lb_det n).2

/-! ### Classical Relational Adversary Bound and Randomized Complexity -/

/-- Aaronson's classical relational adversary lower bound for bounded-error randomized query
complexity of partial Boolean functions $f : S \to H$ on $S \subseteq \{0, 1\}^N$. -/
theorem thm_classical_adversary_bound {N : ℕ} {H : Type*}
    (S : Set (Fin N → Bool)) [Fintype S] (f : S → H) (R : S → S → ℝ) {M : ℝ}
    (hnonneg : ∀ x y : S, 0 ≤ R x y) (hsymm : ∀ x y : S, R x y = R y x)
    (hdisj : ∀ x y : S, f x = f y → R x y = 0) (hpos : ∃ x y : S, 0 < R x y)
    (hbound : ∀ (x y : S) (i : Fin N), 0 < R x y → x.1 i ≠ y.1 i →
      M ≤ max (QueryComplexity.craRatio Subtype.val R x i)
        (QueryComplexity.craRatio Subtype.val R y i)) :
    M / 6 ≤ (randComplexity S f : ℝ) := by
  have _ : Nonempty H := ⟨f hpos.choose⟩
  by_cases hM : 0 < M
  · rw [randComplexity_def]
    exact QueryComplexity.cra_div_six_le_randPartialQueryComplexity S f R hM
      hnonneg hsymm hdisj hpos hbound
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hM) (by norm_num))
      (Nat.cast_nonneg _)

/-- Column-swap adversary weight $R(M_1, M_2)$ on $\mathcal{M}_n$, equal to $1$ if $M_2$ is
obtained from $M_1$ by swapping two distinct columns and $0$ otherwise. -/
def matchingColSwapWeight (n : ℕ) (M₁ M₂ : matchingFamily n) : ℝ := by
  classical
  exact if ∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧ M₂.1 = fun p ↦ M₁.1 (p.1, Equiv.swap c₁ c₂ p.2)
    then 1 else 0

theorem matchingColSwapWeight_def (n : ℕ) (M₁ M₂ : matchingFamily n) :
    matchingColSwapWeight n M₁ M₂ = by
      classical
      exact if ∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧ M₂.1 = fun p ↦ M₁.1 (p.1, Equiv.swap c₁ c₂ p.2)
        then 1 else 0 := by rfl

private lemma matchingColSwapWeight_eq_one_iff {n : ℕ} (M₁ M₂ : matchingFamily n) :
    matchingColSwapWeight n M₁ M₂ = 1 ↔
      ∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧ M₂.1 = fun p ↦ M₁.1 (p.1, Equiv.swap c₁ c₂ p.2) := by
  classical
  rw [matchingColSwapWeight_def]; split_ifs with h <;> simp [h]

private lemma matchingColSwapWeight_zero_or_one {n : ℕ} (M₁ M₂ : matchingFamily n) :
    matchingColSwapWeight n M₁ M₂ = 0 ∨ matchingColSwapWeight n M₁ M₂ = 1 := by
  classical
  rw [matchingColSwapWeight_def]; split_ifs <;> simp

private lemma matchingColSwapWeight_symm {n : ℕ} (M₁ M₂ : matchingFamily n) :
    matchingColSwapWeight n M₁ M₂ = matchingColSwapWeight n M₂ M₁ := by
  classical
  have hiff :
      (∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧ M₂.1 = fun p ↦ M₁.1 (p.1, Equiv.swap c₁ c₂ p.2)) ↔
      (∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧ M₁.1 = fun p ↦ M₂.1 (p.1, Equiv.swap c₁ c₂ p.2)) := by
    constructor <;> rintro ⟨c₁, c₂, hne, h⟩ <;>
      exact ⟨c₁, c₂, hne, funext fun ⟨i, j⟩ ↦ by
        simpa [Equiv.swap_apply_self] using (congrFun h (i, Equiv.swap c₁ c₂ j)).symm⟩
  simp only [matchingColSwapWeight_def, hiff]

private lemma permMatrixAdj_colSwap {n : ℕ} (π : Equiv.Perm (Fin n)) (c₁ c₂ : Fin n) :
    (fun p : Fin n × Fin n ↦ permMatrixAdj π (p.1, Equiv.swap c₁ c₂ p.2)) =
      permMatrixAdj (Equiv.swap c₁ c₂ * π) := by
  ext ⟨i, j⟩; simp only [permMatrixAdj_apply, Equiv.Perm.mul_apply]
  exact decide_eq_decide.mpr (Equiv.swap_apply_eq_iff.trans (by simp))

private lemma swap_eq_swap_of_lt {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : Equiv.swap a b = Equiv.swap c d) : (a, b) = (c, d) := by
  have ha := DFunLike.congr_fun h a; rw [Equiv.swap_apply_left] at ha
  by_cases hac : a = c
  · subst hac; rw [Equiv.swap_apply_left] at ha; exact Prod.ext rfl ha
  · by_cases had : a = d
    · subst had; have hc := DFunLike.congr_fun h c
      rw [Equiv.swap_apply_of_ne_of_ne hcd.ne (hcd.trans hab).ne, Equiv.swap_apply_left] at hc
      exact absurd hc hcd.ne
    · rw [Equiv.swap_apply_of_ne_of_ne hac had] at ha; exact absurd ha hab.ne.symm

private lemma card_colSwap_row {n : ℕ} [Fintype (matchingFamily n)] (M₁ : matchingFamily n) :
    (Finset.univ.filter fun M₂ : matchingFamily n ↦
      matchingColSwapWeight n M₁ M₂ = 1).card = n * (n - 1) / 2 := by
  classical
  obtain ⟨π₁, hπ₁⟩ := mem_matchingFamily_iff_permMatrixAdj.mp M₁.2
  let swapImage : Fin n × Fin n → matchingFamily n := fun p ↦ ofPerm (Equiv.swap p.1 p.2 * π₁)
  have hinj : Set.InjOn swapImage (upperTriPairs n) := fun ⟨a, b⟩ hab ⟨c, d⟩ hcd heq ↦
    swap_eq_swap_of_lt (mem_upperTriPairs_iff.mp hab) (mem_upperTriPairs_iff.mp hcd)
      (mul_right_cancel (permMatrixAdj_injective n (congrArg Subtype.val heq)))
  have hfilt : (Finset.univ.filter fun M₂ : matchingFamily n ↦
      matchingColSwapWeight n M₁ M₂ = 1) = (upperTriPairs n).image swapImage := by
    ext M₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      matchingColSwapWeight_eq_one_iff, Finset.mem_image, mem_upperTriPairs_iff]
    constructor
    · rintro ⟨c₁, c₂, hne, hM₂⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(c₁, c₂), hlt, Subtype.ext (by rw [hM₂, hπ₁, permMatrixAdj_colSwap]; rfl)⟩
      · refine ⟨(c₂, c₁), hgt, Subtype.ext ?_⟩
        have hcomm : (fun p : Fin n × Fin n ↦ M₁.1 (p.1, Equiv.swap c₁ c₂ p.2)) =
            fun p : Fin n × Fin n ↦ M₁.1 (p.1, Equiv.swap c₂ c₁ p.2) := by
          ext ⟨r, s⟩; rw [Equiv.swap_comm]
        rw [hM₂, hcomm, hπ₁, permMatrixAdj_colSwap]; rfl
    · rintro ⟨⟨a, b⟩, hlt, rfl⟩; exact ⟨a, b, hlt.ne, by rw [hπ₁, permMatrixAdj_colSwap]; rfl⟩
  rw [hfilt, Finset.card_image_of_injOn hinj, card_upperTriPairs]

private lemma craRowSum_matchingColSwapWeight {n : ℕ} [Fintype (matchingFamily n)]
    (M₁ : matchingFamily n) :
    QueryComplexity.craRowSum (matchingColSwapWeight n) M₁ =
      ((n * (n - 1) / 2 : ℕ) : ℝ) := by
  rw [QueryComplexity.craRowSum_apply]
  have hsum : ∑ M₂ : matchingFamily n, matchingColSwapWeight n M₁ M₂ =
      ∑ M₂ ∈ Finset.univ.filter (fun M₂ : matchingFamily n ↦
        matchingColSwapWeight n M₁ M₂ = 1), (1 : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun M₂ _ ↦ ?_
    rcases matchingColSwapWeight_zero_or_one M₁ M₂ with h | h <;> [simp [h]; simp [h]]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_colSwap_row]

private lemma colSwap_unique_at_false {n : ℕ} {M₁ M₂ : matchingFamily n} {i j : Fin n}
    (h0 : M₁.1 (i, j) = false) (h1 : M₂.1 (i, j) = true)
    (hw : matchingColSwapWeight n M₁ M₂ = 1) :
    ∀ {π₁ : Equiv.Perm (Fin n)}, M₁.1 = permMatrixAdj π₁ →
      M₂.1 = fun p ↦ M₁.1 (p.1, Equiv.swap j (π₁ i) p.2) := by
  intro π₁ hπ₁
  obtain ⟨c₁, c₂, _, hM₂⟩ := (matchingColSwapWeight_eq_one_iff M₁ M₂).mp hw
  have hswap_eq : Equiv.swap c₁ c₂ j = π₁ i := by
    have hval := congrFun hM₂ (i, j); rw [h1, hπ₁, permMatrixAdj_apply] at hval
    exact decide_eq_true_iff.mp hval.symm
  have hj_ne : j ≠ π₁ i := by
    rw [hπ₁, permMatrixAdj_apply, decide_eq_false_iff_not] at h0; exact h0
  have hpair_eq : Equiv.swap c₁ c₂ = Equiv.swap j (π₁ i) := by
    by_cases hj1 : j = c₁
    · subst hj1; rw [Equiv.swap_apply_left] at hswap_eq; subst hswap_eq; rfl
    · by_cases hj2 : j = c₂
      · subst hj2; rw [Equiv.swap_apply_right] at hswap_eq; subst hswap_eq
        exact Equiv.swap_comm _ _
      · exact absurd (Equiv.swap_apply_of_ne_of_ne hj1 hj2) (hswap_eq.symm ▸ hj_ne.symm)
  rw [hM₂, hpair_eq]

private lemma craDiffSum_matchingColSwapWeight_of_false {n : ℕ} [Fintype (matchingFamily n)]
    {M₁ : matchingFamily n} {i j : Fin n} (h0 : M₁.1 (i, j) = false) :
    QueryComplexity.craDiffSum Subtype.val (matchingColSwapWeight n) M₁ (i, j) = 1 := by
  classical
  obtain ⟨π₁, hπ₁⟩ := mem_matchingFamily_iff_permMatrixAdj.mp M₁.2
  have hj_ne : j ≠ π₁ i := by
    rw [hπ₁, permMatrixAdj_apply, decide_eq_false_iff_not] at h0; exact h0
  let M₂star : matchingFamily n :=
    ⟨fun p ↦ M₁.1 (p.1, Equiv.swap j (π₁ i) p.2), by
      rw [hπ₁, permMatrixAdj_colSwap]; exact mem_matchingFamily_iff_permMatrixAdj.mpr ⟨_, rfl⟩⟩
  have hdiff_star : M₁.1 (i, j) ≠ M₂star.1 (i, j) := by
    have ht : M₂star.1 (i, j) = true := by simp [M₂star, hπ₁, permMatrixAdj_apply]
    rw [h0, ht]; decide
  rw [QueryComplexity.craDiffSum_eq_sum_filter,
    Finset.sum_eq_single M₂star (fun M₂ hmem hne ↦ ?_)
      (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff_star⟩)))]
  · exact (matchingColSwapWeight_eq_one_iff M₁ M₂star).mpr ⟨j, π₁ i, hj_ne, rfl⟩
  · rcases matchingColSwapWeight_zero_or_one M₁ M₂ with h0w | h1w
    · exact h0w
    · have hM₂1 : M₂.1 (i, j) = true := by
        cases hm : M₂.1 (i, j)
        · exact absurd (h0.trans hm.symm) (Finset.mem_filter.mp hmem).2
        · rfl
      exact absurd (Subtype.ext (colSwap_unique_at_false h0 hM₂1 h1w hπ₁)) hne

/-- Quantitative classical adversary lower bound for learning a hidden matching:
$n(n - 1)/12 \le \mathsf{R}(\mathcal{M}_n)$ for every $n \in \mathbb{N}$. -/
theorem randGraphComplexity_matchingFamily_ge (n : ℕ) :
    ((n * (n - 1) : ℕ) : ℝ) / 12 ≤ (randGraphComplexity (matchingFamily n) : ℝ) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hmul0 : n * (n - 1) = 0 := by interval_cases n <;> rfl
    rw [hmul0]; simp
  · classical
    let _ : Fintype (matchingFamily n) := Fintype.ofFinite (matchingFamily n)
    let _ : Nonempty (matchingFamily n) := (matchingFamily_nonempty n).to_subtype
    let W := matchingColSwapWeight n
    let M : ℝ := ((n * (n - 1) / 2 : ℕ) : ℝ)
    have hpos : ∃ M₁ M₂ : matchingFamily n, 0 < W M₁ M₂ := by
      let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      refine ⟨ofPerm (Equiv.refl _), ofPerm (Equiv.swap i₀ i₁), ?_⟩
      have hw : W (ofPerm (Equiv.refl _)) (ofPerm (Equiv.swap i₀ i₁)) = 1 :=
        (matchingColSwapWeight_eq_one_iff _ _).mpr ⟨i₀, i₁, h01, by
          change permMatrixAdj (Equiv.swap i₀ i₁) =
            fun p ↦ permMatrixAdj (Equiv.refl (Fin n)) (p.1, Equiv.swap i₀ i₁ p.2)
          rw [permMatrixAdj_colSwap]; rfl⟩
      linarith
    have hbound : ∀ (M₁ M₂ : matchingFamily n) (q : Fin n × Fin n),
        0 < W M₁ M₂ → M₁.1 q ≠ M₂.1 q →
        M ≤ max (QueryComplexity.craRatio Subtype.val W M₁ q)
          (QueryComplexity.craRatio Subtype.val W M₂ q) := by
      rintro M₁ M₂ ⟨i, j⟩ _ hdiff
      cases h1 : M₁.1 (i, j)
      · exact le_max_of_le_left (by rw [QueryComplexity.craRatio_apply,
          craRowSum_matchingColSwapWeight, craDiffSum_matchingColSwapWeight_of_false h1, div_one])
      · have h2 : M₂.1 (i, j) = false := by
          cases hm : M₂.1 (i, j) <;> [rfl; exact absurd (h1.trans hm.symm) hdiff]
        exact le_max_of_le_right (by rw [QueryComplexity.craRatio_apply,
          craRowSum_matchingColSwapWeight, craDiffSum_matchingColSwapWeight_of_false h2, div_one])
    let S₂ : Set (Fin (n * n) → Bool) := {y | y ∘ finProdFinEquiv ∈ matchingFamily n}
    let _ : Fintype S₂ := Fintype.ofFinite S₂
    let eR : matchingFamily n ≃ S₂ :=
      { toFun := fun x ↦ ⟨x.1 ∘ finProdFinEquiv.symm, by
          change (x.1 ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv ∈ matchingFamily n
          have hc : (x.1 ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = x.1 := by ext p; simp
          rw [hc]; exact x.2⟩
        invFun := fun y ↦ ⟨y.1 ∘ finProdFinEquiv, y.2⟩
        left_inv := fun x ↦ Subtype.ext (funext fun p ↦ by simp)
        right_inv := fun y ↦ Subtype.ext (funext fun q ↦ by
          change (y.1 ∘ finProdFinEquiv) (finProdFinEquiv.symm q) = y.1 q
          exact congrArg y.1 (finProdFinEquiv.apply_symm_apply q)) }
    let W₂ : S₂ → S₂ → ℝ := fun x y ↦ W (eR.symm x) (eR.symm y)
    have hcongr : randGraphComplexity (matchingFamily n) = randComplexity S₂ id := by
      rw [randGraphComplexity_def]
      exact randComplexity_congr finProdFinEquiv eR (matchingFamily n) S₂ (fun _ ↦ Iff.rfl) id id
        fun y _ ↦ Subtype.ext (funext fun p ↦ by
          change y p = (y ∘ finProdFinEquiv) (finProdFinEquiv.symm p)
          exact (congrArg y (finProdFinEquiv.apply_symm_apply p)).symm)
    have hW_nonneg : ∀ M₁ M₂ : matchingFamily n, 0 ≤ W M₁ M₂ := fun M₁ M₂ ↦ by
      rcases matchingColSwapWeight_zero_or_one M₁ M₂ with h | h <;> simp [W, h]
    have hW_disj : ∀ M₁ M₂ : matchingFamily n, M₁ = M₂ → W M₁ M₂ = 0 := fun M₁ M₂ heq ↦ by
      subst heq; rcases matchingColSwapWeight_zero_or_one M₁ M₁ with h0 | h1
      · exact h0
      · obtain ⟨c₁, c₂, hne, hM⟩ := (matchingColSwapWeight_eq_one_iff M₁ M₁).mp h1
        obtain ⟨π, hπ⟩ := mem_matchingFamily_iff_permMatrixAdj.mp M₁.2
        have hv := congrFun hM (π.symm c₁, c₁)
        simp only [hπ, permMatrixAdj_apply, Equiv.apply_symm_apply, decide_true,
          Equiv.swap_apply_left, true_eq_decide_iff] at hv
        exact absurd hv.symm hne
    have heval : ∀ (z : S₂) (d : Fin (n * n)), (eR.symm z).1 (finProdFinEquiv.symm d) = z.1 d :=
      fun z d ↦ congrArg z.1 (finProdFinEquiv.apply_symm_apply d)
    have hratio : ∀ (x : S₂) (d : Fin (n * n)),
        QueryComplexity.craRatio Subtype.val W₂ x d =
          QueryComplexity.craRatio Subtype.val W (eR.symm x) (finProdFinEquiv.symm d) :=
      fun x d ↦ by
        have hrow : QueryComplexity.craRowSum W₂ x = QueryComplexity.craRowSum W (eR.symm x) := by
          rw [QueryComplexity.craRowSum_apply, QueryComplexity.craRowSum_apply]
          exact Fintype.sum_equiv eR.symm _ _ fun y ↦ rfl
        have hdiff : QueryComplexity.craDiffSum Subtype.val W₂ x d =
            QueryComplexity.craDiffSum Subtype.val W (eR.symm x) (finProdFinEquiv.symm d) := by
          rw [QueryComplexity.craDiffSum_def, QueryComplexity.craDiffSum_def,
            Finset.sum_filter, Finset.sum_filter]
          refine Fintype.sum_equiv eR.symm _ _ fun y ↦ ?_
          simp only [heval, W₂]
        rw [QueryComplexity.craRatio_apply, QueryComplexity.craRatio_apply, hrow, hdiff]
    have hcra := thm_classical_adversary_bound S₂ id W₂
      (fun x y ↦ hW_nonneg (eR.symm x) (eR.symm y))
      (fun x y ↦ matchingColSwapWeight_symm (eR.symm x) (eR.symm y))
      (fun x y heq ↦ hW_disj (eR.symm x) (eR.symm y) (congrArg eR.symm heq))
      (let ⟨M₁, M₂, h⟩ := hpos; ⟨eR M₁, eR M₂, by simpa [W₂] using h⟩)
      (fun x y d hW₂ hne ↦ by
        rw [hratio x d, hratio y d]
        exact hbound (eR.symm x) (eR.symm y) (finProdFinEquiv.symm d) hW₂
          (by rw [heval, heval]; exact hne))
    rw [hcongr]
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
    have hk_eq : n * (n - 1) = 2 * k := by omega
    have hM6 : ((n * (n - 1) : ℕ) : ℝ) / 12 = M / 6 := by
      dsimp only [M]; rw [hk_eq, show 2 * k / 2 = k by omega]; push_cast; ring
    exact hM6.symm ▸ hcra

/-- Randomized edge-query complexity of learning a hidden matching:
$\mathsf{R}(\mathcal{M}_n) = \Theta(n^2)$. -/
theorem thm_matching_rand :
    (fun n : ℕ ↦ (randGraphComplexity (matchingFamily n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
    have : Nonempty (matchingFamily n) := (matchingFamily_nonempty n).to_subtype
    have hle : randGraphComplexity (matchingFamily n) ≤ n * (n - 1) / 2 := by
      rw [randGraphComplexity_def, ← detGraphComplexity_matchingFamily n, detGraphComplexity_def]
      exact randComplexity_le_detComplexity (matchingFamily n) id
    exact (Nat.cast_le.mpr hle).trans (by exact_mod_cast ((Nat.div_le_self _ 2).trans
      (Nat.mul_le_mul_left n (Nat.sub_le n 1))).trans_eq (sq n).symm)
  · refine Asymptotics.IsBigO.of_bound 24 (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hge := randGraphComplexity_matchingFamily_ge n
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul_eq : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hsq : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
    linarith

/-! ### Quantum Lower and Upper Bounds and Main Theorem -/

private lemma colSwap_backward_card_le {n : ℕ}
    (X : Finset (matchingFamily n)) {M₂ : matchingFamily n} {i j : Fin n}
    (h1 : M₂.1 (i, j) = true) :
    (X.filter fun M₁ ↦
      matchingColSwapWeight n M₁ M₂ = 1 ∧ M₁.1 (i, j) ≠ M₂.1 (i, j)).card ≤ n - 1 := by
  classical
  obtain ⟨π₂, hπ₂⟩ := mem_matchingFamily_iff_permMatrixAdj.mp M₂.2
  let colPartner : Fin n → matchingFamily n := fun k ↦
    ⟨fun p ↦ M₂.1 (p.1, Equiv.swap j k p.2), by
      rw [hπ₂, permMatrixAdj_colSwap]; exact mem_matchingFamily_iff_permMatrixAdj.mpr ⟨_, rfl⟩⟩
  have hsub : (X.filter fun M₁ ↦
      matchingColSwapWeight n M₁ M₂ = 1 ∧ M₁.1 (i, j) ≠ M₂.1 (i, j)) ⊆
      (Finset.univ.erase j).image colPartner := by
    intro M₁ hM₁; rcases Finset.mem_filter.mp hM₁ with ⟨_, hw, hdiff⟩
    rw [matchingColSwapWeight_symm] at hw
    obtain ⟨c₁, c₂, hne, hM₁_eq⟩ := (matchingColSwapWeight_eq_one_iff M₂ M₁).mp hw
    have hM₁_false : M₁.1 (i, j) = false := by
      cases hm : M₁.1 (i, j) <;> [rfl; exact absurd (hm.trans h1.symm) hdiff]
    have hswap_ne : Equiv.swap c₁ c₂ j ≠ j := fun hfix ↦ by
      have hv := congrFun hM₁_eq (i, j)
      rw [hM₁_false, hfix, h1] at hv; exact absurd hv (by decide)
    by_cases hj1 : j = c₁
    · subst hj1
      exact Finset.mem_image.mpr ⟨c₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩,
        Subtype.ext hM₁_eq.symm⟩
    · by_cases hj2 : j = c₂
      · subst hj2
        refine Finset.mem_image.mpr ⟨c₁, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
          Subtype.ext ?_⟩
        rw [hM₁_eq]; ext ⟨r, s⟩; simp [colPartner, Equiv.swap_comm]
      · exact absurd (Equiv.swap_apply_of_ne_of_ne hj1 hj2) hswap_ne
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

private lemma colSwap_forward_card_le {n : ℕ}
    (Y : Finset (matchingFamily n)) {M₁ : matchingFamily n} {i j : Fin n}
    (h0 : M₁.1 (i, j) = false) :
    (Y.filter fun M' ↦
      matchingColSwapWeight n M₁ M' = 1 ∧ M₁.1 (i, j) ≠ M'.1 (i, j)).card ≤ 1 := by
  obtain ⟨π₁, hπ₁⟩ := mem_matchingFamily_iff_permMatrixAdj.mp M₁.2
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  have ha1 : a.1 (i, j) = true := by
    cases hm : a.1 (i, j) <;> [exact absurd (h0.trans hm.symm) (Finset.mem_filter.mp ha).2.2; rfl]
  have hb1 : b.1 (i, j) = true := by
    cases hm : b.1 (i, j) <;> [exact absurd (h0.trans hm.symm) (Finset.mem_filter.mp hb).2.2; rfl]
  exact Subtype.ext ((colSwap_unique_at_false h0 ha1 (Finset.mem_filter.mp ha).2.1 hπ₁).trans
    (colSwap_unique_at_false h0 hb1 (Finset.mem_filter.mp hb).2.1 hπ₁).symm)

/-- Quantum adversary lower bound for learning a hidden matching:
$(1 / 120) n^{3/2} \le \mathsf{Q}(\mathcal{M}_n)$ for all $n \ge 2$. -/
theorem quantumGraphComplexity_matchingFamily_ge {n : ℕ} (hn : 2 ≤ n) :
    (1 / 120 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      (quantumGraphComplexity (matchingFamily n) : ℝ) := by
  classical
  let _ : Fintype (matchingFamily n) := Fintype.ofFinite (matchingFamily n)
  let _ : Nonempty (matchingFamily n) := (matchingFamily_nonempty n).to_subtype
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let signSet (s : ℤˣ) : Finset (matchingFamily n) :=
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ Equiv.Perm.sign π = s).image ofPerm
  let X := signSet 1; let Y := signSet (-1)
  let Rel : Finset (matchingFamily n × matchingFamily n) :=
    (X ×ˢ Y).filter fun p ↦ matchingColSwapWeight n p.1 p.2 = 1
  have hXY : ∀ x ∈ X, ∀ y ∈ Y, (id x : matchingFamily n) ≠ id y := fun x hx y hy hxy ↦ by
    rcases Finset.mem_image.mp hx with ⟨π₁, hπ₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨π₂, hπ₂, rfl⟩
    have hpeq := permMatrixAdj_injective n (congrArg Subtype.val hxy); subst hpeq
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    exact hne ((Finset.mem_filter.mp hπ₁).2.symm.trans (Finset.mem_filter.mp hπ₂).2)
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hRel_ne : Rel.Nonempty := by
    refine ⟨(ofPerm 1, ofPerm (Equiv.swap i₀ i₁)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩,
        Finset.mem_image.mpr ⟨Equiv.swap i₀ i₁,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.sign_swap h01⟩, rfl⟩⟩, ?_⟩⟩
    rw [matchingColSwapWeight_eq_one_iff]
    refine ⟨i₀, i₁, h01, ?_⟩
    change permMatrixAdj (Equiv.swap i₀ i₁) =
      fun p ↦ permMatrixAdj (1 : Equiv.Perm (Fin n)) (p.1, Equiv.swap i₀ i₁ p.2)
    rw [permMatrixAdj_colSwap, mul_one]
  have hswap_opp : ∀ {s₁ s₂ : ℤˣ} {π₁ : Equiv.Perm (Fin n)} {M₂ : matchingFamily n},
      s₂ = -s₁ → Equiv.Perm.sign π₁ = s₁ → matchingColSwapWeight n (ofPerm π₁) M₂ = 1 →
      M₂ ∈ signSet s₂ := by
    intro s₁ s₂ π₁ M₂ hs hπ₁ hw
    obtain ⟨c₁, c₂, hne, hM₂⟩ := (matchingColSwapWeight_eq_one_iff (ofPerm π₁) M₂).mp hw
    have hM₂_eq : M₂ = ofPerm (Equiv.swap c₁ c₂ * π₁) :=
      Subtype.ext (hM₂.trans (permMatrixAdj_colSwap π₁ c₁ c₂))
    rw [hM₂_eq]; refine Finset.mem_image.mpr ⟨Equiv.swap c₁ c₂ * π₁,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, hπ₁, hs, neg_one_mul]
  have hm : ∀ x ∈ X, n * (n - 1) / 2 ≤ (Y.filter fun y ↦ (x, y) ∈ Rel).card := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨π₁, hπ₁, rfl⟩
    have hfilt : (Y.filter fun y ↦ (ofPerm π₁, y) ∈ Rel) =
        Finset.univ.filter fun y ↦ matchingColSwapWeight n (ofPerm π₁) y = 1 := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rel, Finset.mem_product]
      exact ⟨fun ⟨_, _, hw⟩ ↦ hw, fun hw ↦ ⟨hswap_opp rfl (Finset.mem_filter.mp hπ₁).2 hw,
        ⟨hx, hswap_opp rfl (Finset.mem_filter.mp hπ₁).2 hw⟩, hw⟩⟩
    rw [hfilt, card_colSwap_row]
  have hm' : ∀ y ∈ Y, n * (n - 1) / 2 ≤ (X.filter fun x ↦ (x, y) ∈ Rel).card := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨π₂, hπ₂, rfl⟩
    have hfilt : (X.filter fun x ↦ (x, ofPerm π₂) ∈ Rel) =
        Finset.univ.filter fun x ↦ matchingColSwapWeight n (ofPerm π₂) x = 1 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rel, Finset.mem_product]
      exact ⟨fun ⟨_, _, hw⟩ ↦ matchingColSwapWeight_symm x (ofPerm π₂) ▸ hw,
        fun hw ↦ ⟨hswap_opp (by decide) (Finset.mem_filter.mp hπ₂).2 hw,
          ⟨hswap_opp (by decide) (Finset.mem_filter.mp hπ₂).2 hw, hy⟩,
          matchingColSwapWeight_symm (ofPerm π₂) x ▸ hw⟩⟩
    rw [hfilt, card_colSwap_row]
  have hprod : ∀ p ∈ Rel, ∀ d : Fin n × Fin n, p.1.1 d ≠ p.2.1 d →
      (Y.filter fun y ↦ (p.1, y) ∈ Rel ∧ p.1.1 d ≠ y.1 d).card *
        (X.filter fun x ↦ (x, p.2) ∈ Rel ∧ x.1 d ≠ p.2.1 d).card ≤ n - 1 := by
    rintro ⟨x, y⟩ _ ⟨i, j⟩ hdiff
    have hsub₁ : (Y.filter fun y' ↦ (x, y') ∈ Rel ∧ x.1 (i, j) ≠ y'.1 (i, j)) ⊆
        Y.filter fun y' ↦ matchingColSwapWeight n x y' = 1 ∧ x.1 (i, j) ≠ y'.1 (i, j) :=
      fun y' hy' ↦ let ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hy'
        Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp h2).2, h3⟩
    have hsub₂ : (X.filter fun x' ↦ (x', y) ∈ Rel ∧ x'.1 (i, j) ≠ y.1 (i, j)) ⊆
        X.filter fun x' ↦ matchingColSwapWeight n x' y = 1 ∧ x'.1 (i, j) ≠ y.1 (i, j) :=
      fun x' hx' ↦ let ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hx'
        Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp h2).2, h3⟩
    cases hx : x.1 (i, j)
    · have hy : y.1 (i, j) = true := by
        cases hy' : y.1 (i, j) <;> [exact absurd (hx.trans hy'.symm) hdiff; rfl]
      have h1 : (Y.filter fun y' ↦ (x, y') ∈ Rel ∧ false ≠ y'.1 (i, j)).card ≤ 1 := by
        simpa [hx] using (Finset.card_le_card hsub₁).trans (colSwap_forward_card_le Y hx)
      exact (Nat.mul_le_mul h1
        ((Finset.card_le_card hsub₂).trans (colSwap_backward_card_le X hy))).trans_eq (one_mul _)
    · have hy : y.1 (i, j) = false := by
        cases hy' : y.1 (i, j) <;> [rfl; exact absurd (hx.trans hy'.symm) hdiff]
      have hsym : ∀ (A : Finset (matchingFamily n)) (a : matchingFamily n),
          (A.filter fun b ↦ matchingColSwapWeight n b a = 1 ∧ b.1 (i, j) ≠ a.1 (i, j)) =
          A.filter fun b ↦ matchingColSwapWeight n a b = 1 ∧ a.1 (i, j) ≠ b.1 (i, j) :=
        fun A a ↦ by ext b; simp only [Finset.mem_filter, matchingColSwapWeight_symm, ne_comm]
      have h1 : (Y.filter fun y' ↦ (x, y') ∈ Rel ∧ true ≠ y'.1 (i, j)).card ≤ n - 1 := by
        simpa [hx] using (Finset.card_le_card hsub₁).trans
          ((hsym Y x).symm ▸ colSwap_backward_card_le Y hx)
      have h2 := (Finset.card_le_card hsub₂).trans ((hsym X y) ▸ colSwap_forward_card_le X hy)
      exact (Nat.mul_le_mul h1 h2).trans_eq (mul_one _)
  have hadv := QuantumQuery.le_partialQueryComplexity_of_bipartiteGeomAdversary
    (D := Fin n × Fin n) (R := Bool) (O := matchingFamily n)
    (S := matchingFamily n) (f := id) (θ := 1 / 3) (by norm_num) (by norm_num)
    X Y hXY Rel hRel_ne (fun p hp ↦ Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
    (m := n * (n - 1) / 2) (m' := n * (n - 1) / 2) (L := n - 1) (by omega) hm hm' hprod
  have hcomp : (QuantumQuery.partialQueryComplexity (1 / 3) (matchingFamily n) id : ℝ) ≤
      (quantumGraphComplexity (matchingFamily n) : ℝ) := by
    rw [quantumGraphComplexity_def]
    exact_mod_cast partialQueryComplexity_le_quantumComplexity _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_cast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
    have hpk : n * (n - 1) = 2 * k := by omega
    have hmk : (2 : ℝ) * (k : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hpk.symm
    have hdk : 2 * k / 2 = k := by omega
    rw [hpk, hdk]; linarith
  have hrad : (n : ℝ) ^ (3 / 2 : ℝ) / 3 ≤
      Real.sqrt (((((n * (n - 1) / 2 : ℕ) : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ)) /
        ((n - 1 : ℕ) : ℝ))) := by
    rw [hm_cast]; refine Real.le_sqrt_of_sq_le ?_
    have hsq : ((n : ℝ) ^ (3 / 2 : ℝ) / 3) ^ 2 = (n : ℝ) ^ 3 / 9 := by
      rw [div_pow, ← Real.rpow_mul_natCast hn_pos.le]; norm_num
    have hsimp : ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2)) /
        ((n - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) / 4 := by
      field_simp [hnm1_pos.ne']; norm_num
    have hle_n : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
    rw [hsq, hsimp]; nlinarith [sq_nonneg (n : ℝ)]
  have hc : (1 / 40 : ℝ) ≤ (1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))) / 2 := by
    have hsqrt : Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) < 19 / 40 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hconst_prod : (1 / 120 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      (1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 2 *
        Real.sqrt (((((n * (n - 1) / 2 : ℕ) : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ)) /
          ((n - 1 : ℕ) : ℝ))) :=
    (show (1 / 120 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (1 / 40 : ℝ) * ((n : ℝ) ^ (3 / 2 : ℝ) / 3)
      by ring).trans_le ((mul_le_mul_of_nonneg_right hc (by positivity)).trans
        (mul_le_mul_of_nonneg_left hrad (by linarith)))
  exact hconst_prod.trans (hadv.trans hcomp)

/-- Quantum lower bound on learning a hidden matching for positive multiples of $4$, both as an
explicit inequality $(1 / 120) n^{3/2} \le \mathsf{Q}(\mathcal{M}_n)$ and asymptotically as
$\mathsf{Q}(\mathcal{M}_{4(k+1)}) = \Omega((4(k+1))^{3/2})$. -/
theorem lem_quantum_matching :
    (∀ n : ℕ, 0 < n → 4 ∣ n →
      (1 / 120 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        (quantumGraphComplexity (matchingFamily n) : ℝ)) ∧
    ((fun k : ℕ ↦ ((4 * (k + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ)) =O[Filter.atTop]
      fun k : ℕ ↦ (quantumGraphComplexity (matchingFamily (4 * (k + 1))) : ℝ)) := by
  refine ⟨fun n hn ⟨m, hm⟩ ↦ ?_, ?_⟩
  · subst hm; exact quantumGraphComplexity_matchingFamily_ge (by omega)
  · refine Asymptotics.IsBigO.of_bound 120 (Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [quantumGraphComplexity_matchingFamily_ge (n := 4 * (k + 1)) (by omega)]

private noncomputable def matchingQuantumRows (n : ℕ) [NeZero n] :
    List (Fin n) → (Fin n → Fin n) →
      QuantumQuery.AdaptiveQuantumAlg (Fin n × Fin n) (matchingFamily n)
  | [], acc => QuantumQuery.AdaptiveQuantumAlg.ret (ofFunOrDefault acc)
  | i :: rs, acc =>
      ((QuantumQuery.bbhtSearchAlg (D := Fin n)).comap (fun j : Fin n ↦ (i, j))).bind
        fun c ↦ matchingQuantumRows n rs (Function.update acc i c)

private lemma matchingQuantumRows_spec (n : ℕ) [NeZero n] (π : Equiv.Perm (Fin n)) :
    ∀ (rs : List (Fin n)) (acc : Fin n → Fin n),
      rs.Nodup → (∀ k : Fin n, k ∉ rs → acc k = π k) →
      (matchingQuantumRows n rs acc).prob (permMatrixAdj π) {ofPerm π} = 1 ∧
        (matchingQuantumRows n rs acc).expectedQueries (permMatrixAdj π) ≤
          (rs.length : ℝ) * (400 * Real.sqrt (n : ℝ))
  | [], acc, _, hacc => by
    rw [matchingQuantumRows, QuantumQuery.AdaptiveQuantumAlg.prob_ret_of_mem _
      (by simp [ofFunOrDefault_eq_ofPerm (funext fun k ↦ hacc k (by simp))])]
    simp
  | i :: rs, acc, hrs, hacc => by
    rw [matchingQuantumRows]
    let M₀ := (QuantumQuery.bbhtSearchAlg (D := Fin n)).comap (fun j : Fin n ↦ (i, j))
    have hrow : (fun j : Fin n ↦ permMatrixAdj π (i, j)) = fun j : Fin n ↦ decide (j = π i) := by
      ext j; simp [permMatrixAdj_apply]
    have hbbht := QuantumQuery.bbhtSearchAlg_unique_marked (D := Fin n) (π i)
    have hM₀_prob : M₀.prob (permMatrixAdj π) {π i} = 1 := by
      dsimp only [M₀]; rw [QuantumQuery.AdaptiveQuantumAlg.prob_comap]
      change (QuantumQuery.bbhtSearchAlg (D := Fin n)).prob
        (fun j : Fin n ↦ permMatrixAdj π (i, j)) {π i} = 1
      rw [hrow]; exact hbbht.1
    have hM₀_exp : M₀.expectedQueries (permMatrixAdj π) ≤ 400 * Real.sqrt (n : ℝ) := by
      dsimp only [M₀]; rw [QuantumQuery.AdaptiveQuantumAlg.expectedQueries_comap]
      change (QuantumQuery.bbhtSearchAlg (D := Fin n)).expectedQueries
        (fun j : Fin n ↦ permMatrixAdj π (i, j)) ≤ _
      rw [hrow]; simpa [Fintype.card_fin] using hbbht.2
    have hacc' : ∀ k : Fin n, k ∉ rs → Function.update acc i (π i) k = π k := fun k hk ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki]
        exact hacc k (fun hm ↦ (List.mem_cons.mp hm).elim hki hk)
    obtain ⟨ih_prob, ih_exp⟩ := matchingQuantumRows_spec n π rs (Function.update acc i (π i))
      (List.nodup_cons.mp hrs).2 hacc'
    refine ⟨?_, ?_⟩
    · rw [QuantumQuery.AdaptiveQuantumAlg.prob_bind_of_det _ _ hM₀_prob]; exact ih_prob
    · rw [QuantumQuery.AdaptiveQuantumAlg.expectedQueries_bind_of_det _ _ hM₀_prob,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Adaptive zero-error quantum algorithm learning a hidden matching in $\mathcal{M}_n$
($n \ge 1$) by running BBHT search on each row. -/
noncomputable def matchingQuantumAlg (n : ℕ) [NeZero n] :
    QuantumQuery.AdaptiveQuantumAlg (Fin n × Fin n) (matchingFamily n) :=
  matchingQuantumRows n (List.finRange n) id

/-- Zero-error quantum upper bound for learning a hidden matching:
$\mathsf{Q}(\mathcal{M}_n) \le \lfloor 1200 n^{3/2} \rfloor$ for every $n \in \mathbb{N}$. -/
theorem quantumGraphComplexity_matchingFamily_le (n : ℕ) :
    quantumGraphComplexity (matchingFamily n) ≤ ⌊1200 * (n : ℝ) ^ (3 / 2 : ℝ)⌋₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : (matchingFamily 0).Subsingleton := fun _ _ _ _ ↦ by ext ⟨i, _⟩; exact Fin.elim0 i
    rw [quantumGraphComplexity_eq_zero_of_subsingleton (matchingFamily_nonempty 0) hsub]
    exact Nat.zero_le _
  · have : NeZero n := ⟨hn.ne'⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hprob : ∀ M : matchingFamily n, (matchingQuantumAlg n).prob M.1 {M} = 1 :=
      fun ⟨M, hM⟩ ↦ by
        obtain ⟨π, rfl⟩ := mem_matchingFamily_iff_permMatrixAdj.mp hM
        exact (matchingQuantumRows_spec n π (List.finRange n) id (List.nodup_finRange n)
          (fun k hk ↦ absurd (List.mem_finRange k) hk)).1
    have hexp : ∀ M : matchingFamily n,
        (matchingQuantumAlg n).expectedQueries M.1 ≤ 400 * (n : ℝ) ^ (3 / 2 : ℝ) :=
      fun ⟨M, hM⟩ ↦ by
        obtain ⟨π, rfl⟩ := mem_matchingFamily_iff_permMatrixAdj.mp hM
        have h := (matchingQuantumRows_spec n π (List.finRange n) id (List.nodup_finRange n)
          (fun k hk ↦ absurd (List.mem_finRange k) hk)).2
        rw [List.length_finRange] at h
        have hrpow : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
        have hmul : (n : ℝ) * (400 * Real.sqrt (n : ℝ)) = 400 * (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← hrpow]; ring
        exact h.trans_eq hmul
    have : Nonempty (matchingFamily n) := (matchingFamily_nonempty n).to_subtype
    rw [quantumGraphComplexity_def]
    refine (quantumComplexity_le_of_expected (matchingQuantumAlg n)
      (E := 400 * (n : ℝ) ^ (3 / 2 : ℝ)) (by positivity) hprob hexp).trans_eq ?_
    congr 1; ring

/-- Quantum edge-query complexity of learning a hidden matching:
$\mathsf{Q}(\mathcal{M}_n) = \Theta(n^{3/2})$. -/
theorem thm_matching_quantum :
    (fun n : ℕ ↦ (quantumGraphComplexity (matchingFamily n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 1200 (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (Nat.cast_le.mpr (quantumGraphComplexity_matchingFamily_le n)).trans
      (Nat.floor_le (by positivity))
  · refine Asymptotics.IsBigO.of_bound 120 (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [quantumGraphComplexity_matchingFamily_ge hn]

/-- Main matching theorem: for learning a hidden matching in $\mathcal{M}_n$,
$\mathsf{D}(\mathcal{M}_n) = n(n - 1)/2$, $\mathsf{R}(\mathcal{M}_n) = \Theta(n^2)$, and
$\mathsf{Q}(\mathcal{M}_n) = \Theta(n^{3/2})$. -/
theorem thm_matching :
    (∀ n : ℕ, detGraphComplexity (matchingFamily n) = n * (n - 1) / 2) ∧
    ((fun n : ℕ ↦ (randGraphComplexity (matchingFamily n) : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
    ((fun n : ℕ ↦ (quantumGraphComplexity (matchingFamily n) : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ)) :=
  ⟨detGraphComplexity_matchingFamily, thm_matching_rand, thm_matching_quantum⟩

/-- Concrete non-vacuity check at $n = 4$: $\mathsf{D}(\mathcal{M}_4) = 6$. -/
theorem detGraphComplexity_matchingFamily_four :
    detGraphComplexity (matchingFamily 4) = 6 := by
  rw [detGraphComplexity_matchingFamily]

/-- Concrete non-vacuity check at $n = 4$: $\mathsf{R}(\mathcal{M}_4) \ge 1$. -/
theorem one_le_randGraphComplexity_matchingFamily_four :
    1 ≤ randGraphComplexity (matchingFamily 4) := by
  have h := randGraphComplexity_matchingFamily_ge 4
  have hreal : (1 : ℝ) ≤ (randGraphComplexity (matchingFamily 4) : ℝ) := by
    have hnum : ((4 * (4 - 1) : ℕ) : ℝ) / 12 = 1 := by norm_num
    linarith
  exact Nat.one_le_cast.mp hreal

/-- Concrete non-vacuity check at $n = 4$: $\mathsf{Q}(\mathcal{M}_4) \ge 1$. -/
theorem one_le_quantumGraphComplexity_matchingFamily_four :
    1 ≤ quantumGraphComplexity (matchingFamily 4) := by
  have h := quantumGraphComplexity_matchingFamily_ge (n := 4) (by norm_num)
  have h4 : ((4 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4] at h
  exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.cast_zero] at h; norm_num at h

end Papers.arxiv_2507_03151

end
