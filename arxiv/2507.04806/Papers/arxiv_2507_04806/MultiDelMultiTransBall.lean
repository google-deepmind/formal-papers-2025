module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04806.SimultaneousTranspositions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds on the Size of $1$-Deletion-$t$-Transposition and $s$-Deletion-$t$-Transposition Balls

This module formalizes Theorem III.3 (`\label{thm_bound1delttrans}`), Lemma III.8
(`\label{lem_lowerboundsdeletion}`), and Theorem III.4 (`\label{thm_boundsdelttrans}`) from
Subsections III.C and III.D of Zuo Ye and Gennian Ge, "On the Maximum Size of Codes Under the
Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`), under standard Lean axioms.

## Main declarations

- **Bounds on $|\mathcal{B}_{1,t}(\mathbf{x})|$ (Theorem III.3)**:
  `card_transBall_le_prod`, `card_delTransBall_one_le`, `card_delTransBall_one_ge_tight`,
  `card_delTransBall_one_ge`, `card_delTransBall_one_real_ge`,
  `thm_bound1delttrans_real_counterexample_r12_t1`.
- **Bounds on $|\mathcal{D}_s(\mathbf{x})|$ (Lemma III.8)**:
  `choose_sub_add_one_le_sum_choose`, `sum_choose_le_card_delBall`, `card_delBall_le_choose`.
- **Bounds on $|\mathcal{B}_{s,t}(\mathbf{x})|$ (Theorem III.4)**:
  `card_delTransBall_le`, `card_delTransBall_ge`, `thm_boundsdelttrans_binom_counterexample`,
  `card_delTransBall_real_ge`.

## Source correspondence

- Subsection III.C (lines 515–558):
  - Theorem III.3 (`\label{thm_bound1delttrans}`, line 515): `card_delTransBall_one_le`,
    `card_delTransBall_one_ge_tight`, `card_delTransBall_one_ge`, `card_delTransBall_one_real_ge`,
    `thm_bound1delttrans_real_counterexample_r12_t1`.
- Subsection III.D (lines 560–588):
  - Lemma III.8 (`\label{lem_lowerboundsdeletion}`, line 563): `choose_sub_add_one_le_sum_choose`,
    `sum_choose_le_card_delBall`, `card_delBall_le_choose`.
  - Theorem III.4 (`\label{thm_boundsdelttrans}`, line 569): `card_delTransBall_le`,
    `card_delTransBall_ge`, `thm_boundsdelttrans_binom_counterexample`, `card_delTransBall_real_ge`.

## Formalization notes

- In Theorem III.3 (`\label{thm_bound1delttrans}`, line 518), both bounds
  $r\left(\frac{r - 4t - 3}{4t}\right)^t \le |\mathcal{B}_{1,t}(\mathbf{x})|$
  (`card_delTransBall_one_real_ge`) and
  $r \sum_{i=0}^t \binom{\lfloor(r - 4t - 1)/4\rfloor}{i}
  \binom{\lfloor(r - 4t - 1)/4\rfloor - 2i - 1}{t - i} \le |\mathcal{B}_{1,t}(\mathbf{x})|$
  (`card_delTransBall_one_ge`) hold via the sharper floor
  $\lfloor \lceil (r - 4t - 1)/2 \rceil / 2 \rfloor = \lfloor (r - 4t)/4 \rfloor$
  (`card_delTransBall_one_ge_tight`). However, the paper's intermediate inequality between those
  two expressions fails at $r = 12, t = 1$ ($12 \cdot 1 = 12 < 15 = 12 \cdot \frac{12 - 7}{4}$,
  proved in `thm_bound1delttrans_real_counterexample_r12_t1`).
- In Theorem III.4 (`\label{thm_boundsdelttrans}`, lines 574–577), the binomial lower bound is
  stated for $r \ge 4t + 2$ without an upper bound on $s$, whereas its prefix-deletion proof
  requires $s \le \lfloor r/2 \rfloor$ (`card_delTransBall_ge`). Without an upper bound on $s$, the
  printed inequality fails at $\mathbf{x} = 0101010 \in \{0, 1\}^7$, $s = 6$, $t = 1$
  (`thm_boundsdelttrans_binom_counterexample`). The real lower bound (`card_delTransBall_real_ge`)
  already assumes $r \ge \max\{4s + 1, 4t + 2\}$ and holds verbatim.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: Theorem III.3 — Bounds on $|\mathcal{B}_{1,t}(\mathbf{x})|$ -/

/-- Upper bound on the $t$-transposition ball of any non-empty word $\mathbf{u}$:
$|\mathcal{T}_{\le t}(\mathbf{u})| \le \prod_{i=0}^{t-1} (r(\mathbf{u}) + 2i)$. -/
theorem card_transBall_le_prod {α : Type*} [DecidableEq α] (t : ℕ) {u : List α} (hu : u ≠ []) :
    #(transBall t u) ≤ ∏ i ∈ Finset.range t, (runCount u + 2 * i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← transBall_biUnion_transBall t 1 u, Finset.prod_range_succ]
    have hstep : ∀ w ∈ transBall t u, #(transBall 1 w) ≤ runCount u + 2 * t := by
      intro w hw
      have hw_ne : w ≠ [] := fun hnil ↦
        hu (List.length_eq_zero_iff.mp (by rw [← length_eq_of_mem_transBall hw, hnil]; rfl))
      rw [card_transBall_one_eq_runCount hw_ne]
      exact runCount_le_add_two_mul_of_mem_transBall hw
    calc
      #((transBall t u).biUnion (transBall 1))
        ≤ ∑ w ∈ transBall t u, #(transBall 1 w) := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ transBall t u, (runCount u + 2 * t) := Finset.sum_le_sum hstep
      _ = #(transBall t u) * (runCount u + 2 * t) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (∏ i ∈ Finset.range t, (runCount u + 2 * i)) * (runCount u + 2 * t) :=
            Nat.mul_le_mul_right _ ih

/-- Theorem III.3 (`\label{thm_bound1delttrans}`, upper bound): for $t \ge 1$ and $\mathbf{x}$
with $r \ge 8t + 3$ runs,
$|\mathcal{B}_{1,t}(\mathbf{x})| \le r^2 \prod_{i=1}^{t-1} (r + 2i)$. -/
theorem card_delTransBall_one_le {α : Type*} [DecidableEq α] (x : List α) {t : ℕ}
    (ht : 1 ≤ t) (hr : 8 * t + 3 ≤ runCount x) :
    #(delTransBall 1 t x) ≤ (runCount x) ^ 2 * ∏ i ∈ Finset.Ico 1 t, (runCount x + 2 * i) := by
  rw [delTransBall_eq_transBallSet_delBall, transBallSet_def]
  have hprod_split : ∏ i ∈ Finset.range t, (runCount x + 2 * i) =
      (runCount x) * ∏ i ∈ Finset.Ico 1 t, (runCount x + 2 * i) := by
    have h0 : Finset.range t = insert 0 (Finset.Ico 1 t) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h0, Finset.prod_insert (by simp)]
    simp
  have hstep : ∀ w ∈ delBall 1 x,
      #(transBall t w) ≤ (runCount x) * ∏ i ∈ Finset.Ico 1 t, (runCount x + 2 * i) := by
    intro w hw
    have hw_ne : w ≠ [] := by
      rcases mem_delBall.mp hw with ⟨_, hlen⟩
      have := runCount_le_length x
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    rw [← hprod_split]
    exact (card_transBall_le_prod t hw_ne).trans
      (Finset.prod_le_prod fun i _ ↦ by have := runCount_le_of_mem_delBall_one hw; omega)
  calc
    #((delBall 1 x).biUnion (transBall t))
      ≤ ∑ w ∈ delBall 1 x, #(transBall t w) := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ delBall 1 x, ((runCount x) * ∏ i ∈ Finset.Ico 1 t, (runCount x + 2 * i)) :=
          Finset.sum_le_sum hstep
    _ = #(delBall 1 x) * ((runCount x) * ∏ i ∈ Finset.Ico 1 t, (runCount x + 2 * i)) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = (runCount x) ^ 2 * ∏ i ∈ Finset.Ico 1 t, (runCount x + 2 * i) := by
          rw [card_delBall_one_eq_runCount]
          ring

private theorem list_head?_eq_some_getElem_zero {α : Type*} :
    ∀ (r : List α) (hpos : 0 < r.length), r.head? = some (r[0]'hpos)
  | [], hpos => by simp at hpos
  | _ :: _, _ => rfl

private theorem getElem_zero_eq_of_head?_eq {α : Type*} {r₁ r₂ : List α}
    {h₁ : 0 < r₁.length} {h₂ : 0 < r₂.length} (h : r₁[0]'h₁ = r₂[0]'h₂) :
    r₁.head? = r₂.head? := by
  rw [list_head?_eq_some_getElem_zero r₁ h₁, list_head?_eq_some_getElem_zero r₂ h₂, h]

private theorem append_left_mem_transSphere {α : Type*} [DecidableEq α] (W : List α) :
    ∀ {t : ℕ} {v v' : List α}, v' ∈ transSphere t v → W ++ v' ∈ transSphere t (W ++ v)
  | 0, _, _, hv => by simp only [transSphere_zero, Finset.mem_singleton] at hv ⊢; rw [hv]
  | t + 1, _, _, hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨z, hz, hvz⟩
    rw [transSphere_succ]
    refine Finset.mem_biUnion.mpr ⟨W ++ z, append_left_mem_transSphere W hz, ?_⟩
    rcases mem_transSphere1_iff_append.mp hvz with ⟨p, q, a, b, hne, rfl, rfl⟩
    exact mem_transSphere1_iff_append.mpr ⟨W ++ p, q, a, b, hne, by simp, by simp⟩

private theorem append_right_mem_transSphere {α : Type*} [DecidableEq α] (M : List α) :
    ∀ {t : ℕ} {p p' : List α}, p' ∈ transSphere t p → p' ++ M ∈ transSphere t (p ++ M)
  | 0, _, _, hp => by simp only [transSphere_zero, Finset.mem_singleton] at hp ⊢; rw [hp]
  | t + 1, _, _, hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨z, hz, hpz⟩
    rw [transSphere_succ]
    refine Finset.mem_biUnion.mpr ⟨z ++ M, append_right_mem_transSphere M hz, ?_⟩
    rcases mem_transSphere1_iff_append.mp hpz with ⟨u, v, a, b, hne, rfl, rfl⟩
    exact mem_transSphere1_iff_append.mpr ⟨u, v ++ M, a, b, hne, by simp, by simp⟩

private theorem wordHammingDist_le_of_mem_transSphere {α : Type*} [DecidableEq α] :
    ∀ {t : ℕ} {u w : List α}, w ∈ transSphere t u → wordHammingDist u w ≤ 2 * t
  | 0, _, _, hw => by simp only [transSphere_zero, Finset.mem_singleton] at hw; rw [hw]; simp
  | t + 1, u, w, hw => by
    rcases Finset.mem_biUnion.mp hw with ⟨z, hz, hzw⟩
    have := wordHammingDist_le_of_mem_transSphere hz
    rcases mem_transSphere1_iff.mp hzw with ⟨i, hval, rfl⟩
    have := wordHammingDist_transpose0_eq_two hval
    have := wordHammingDist_triangle (length_eq_of_mem_transSphere hz).symm
      (length_eq_of_mem_transSphere1 hzw).symm
    omega

private theorem take_transpose0_of_le {α : Type*} (u : List α) {k m : ℕ} (hmk : m ≤ k) :
    (transpose0 u k).take m = u.take m := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have him : i < m := by simp at hi₁; omega
  have hiu : i < u.length := by simp at hi₂; omega
  simp only [List.getElem_take]
  exact getElem_transpose0_of_ne u k hiu (by omega) (by omega)

private theorem drop_transpose0_of_le {α : Type*} (u : List α) {k m : ℕ} (hkm : k + 2 ≤ m) :
    (transpose0 u k).drop m = u.drop m := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have him : m + i < u.length := by simp at hi₂; omega
  simp only [List.getElem_drop]
  exact getElem_transpose0_of_ne u k him (by omega) (by omega)

private theorem take_simulTranspose_of_le {α : Type*} (u : List α) (ks : List ℕ) {m : ℕ}
    (hmk : ∀ k ∈ ks, m ≤ k) : (simulTranspose u ks).take m = u.take m := by
  induction ks generalizing u with
  | nil => rfl
  | cons k ks ih =>
    simp only [simulTranspose_def, List.foldl_cons]
    exact (ih (transpose0 u k) fun j hj ↦ hmk j (List.mem_cons_of_mem k hj)).trans
      (take_transpose0_of_le u (hmk k List.mem_cons_self))

private theorem wordHammingDist_take_add_drop {α : Type*} [DecidableEq α]
    {u v : List α} (m : ℕ) (hlen : u.length = v.length) :
    wordHammingDist u v =
      wordHammingDist (u.take m) (v.take m) + wordHammingDist (u.drop m) (v.drop m) := by
  have h1 := wordHammingDist_append_add (u₁ := u.take m) (u₂ := v.take m)
    (v₁ := u.drop m) (v₂ := v.drop m) (by simp [hlen])
  simpa only [List.take_append_drop] using h1

private theorem wordHammingDist_simulTranspose {α : Type*} [DecidableEq α] :
    ∀ (ks : List ℕ) (u : List α), ks.Pairwise (fun a b ↦ a + 2 ≤ b) →
      (∀ k ∈ ks, CanTranspose0 u k) →
      wordHammingDist u (simulTranspose u ks) = 2 * ks.length
  | [], u, _, _ => by simp [simulTranspose_def]
  | k :: ks, u, hpw, hval => by
    rcases List.pairwise_cons.mp hpw with ⟨hk_all, hpw'⟩
    let u' := transpose0 u k
    let y := simulTranspose u' ks
    have hval_k : CanTranspose0 u k := hval k List.mem_cons_self
    have hval' : ∀ j ∈ ks, CanTranspose0 u' j := fun j hj ↦
      canTranspose0_transpose0_of_disjoint (Or.inl (hk_all j hj))
        (hval j (List.mem_cons_of_mem k hj))
    have ih : wordHammingDist u' y = 2 * ks.length :=
      wordHammingDist_simulTranspose ks u' hpw' hval'
    have hlen_u' : u.length = u'.length := (length_transpose0 u k).symm
    have hlen_y : u'.length = y.length := (length_simulTranspose u' ks).symm
    have htake_y : y.take (k + 2) = u'.take (k + 2) :=
      take_simulTranspose_of_le u' ks hk_all
    have hdrop_u' : u'.drop (k + 2) = u.drop (k + 2) := drop_transpose0_of_le u le_rfl
    have hdist_u_y := wordHammingDist_take_add_drop (k + 2) (hlen_u'.trans hlen_y)
    have hdist_u'_y := wordHammingDist_take_add_drop (k + 2) hlen_y
    have hdist_u_u' := wordHammingDist_take_add_drop (k + 2) hlen_u'
    rw [htake_y, wordHammingDist_self, zero_add, hdrop_u'] at hdist_u'_y
    rw [hdrop_u', wordHammingDist_self, add_zero, wordHammingDist_transpose0_eq_two hval_k]
      at hdist_u_u'
    have hsim : simulTranspose u (k :: ks) = y := rfl
    rw [hsim, hdist_u_y, htake_y, ← hdist_u_u', ← hdist_u'_y, ih]
    simp only [List.length_cons]
    omega

private theorem wordHammingDist_eq_two_mul_of_mem_simulTransSphere {α : Type*} [DecidableEq α]
    {t : ℕ} {u w : List α} (hw : w ∈ simulTransSphere t u) :
    wordHammingDist u w = 2 * t := by
  simp only [simulTransSphere_def, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hw
  rcases hw with ⟨ks, ⟨_, hlen, hpw, hval⟩, rfl⟩
  rw [wordHammingDist_simulTranspose ks u hpw hval, hlen]

private theorem take_flatten_add {α : Type*} [DecidableEq α] (x : List α) (m d : ℕ) :
    ((runs x).take (m + d)).flatten =
      ((runs x).take m).flatten ++ (((runs x).drop m).take d).flatten := by
  rw [List.take_add, List.flatten_append]

private theorem delRun_eq_split {α : Type*} [DecidableEq α] (x : List α) {k : ℕ}
    (hk : k < runCount x) :
    x = ((runs x).take k).flatten ++ ((runs x)[k]'hk) ++ ((runs x).drop (k + 1)).flatten ∧
      delRun x k = ((runs x).take k).flatten ++ ((runs x)[k]'hk).tail ++
        ((runs x).drop (k + 1)).flatten := by
  have hruns : runs x = (runs x).take k ++ ((runs x)[k]'hk) :: (runs x).drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k (runs x), List.drop_eq_getElem_cons hk]
  constructor
  · conv_lhs => rw [← flatten_runs x, hruns]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  · rw [delRun_def]
    have htakelen : ((runs x).take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
    have hset : (runs x).set k ((runs x).getD k []).tail =
        (runs x).take k ++ ((runs x)[k]'hk).tail :: (runs x).drop (k + 1) := by
      rw [runs_getD_eq x hk]
      have h1 := @List.set_append_right _ ((runs x).take k)
        (((runs x)[k]'hk) :: (runs x).drop (k + 1)) k ((runs x)[k]'hk).tail (by omega)
      simp only [htakelen, Nat.sub_self, List.set_cons_zero] at h1
      have h2 : ((runs x).take k ++ ((runs x)[k]'hk) :: (runs x).drop (k + 1)).set k
          ((runs x)[k]'hk).tail = (runs x).set k ((runs x)[k]'hk).tail := by
        congr 1
        exact hruns.symm
      exact h2.symm.trans h1
    rw [hset]
    simp [List.append_assoc]

private def delOneRightFiber {α : Type*} [DecidableEq α] (x : List α) (t k : ℕ) :
    Finset (List α) :=
  (simulTransSphere t ((runs x).drop (k + 1)).flatten).image fun v' ↦
    ((runs x).take k).flatten ++ ((runs x).getD k []).tail ++ v'

private def delOneLeftFiber {α : Type*} [DecidableEq α] (x : List α) (t k : ℕ) :
    Finset (List α) :=
  (simulTransSphere t ((runs x).take (k - 4 * t)).flatten).image fun p' ↦
    p' ++ (((runs x).drop (k - 4 * t)).take (4 * t)).flatten ++
      ((runs x).getD k []).tail ++ ((runs x).drop (k + 1)).flatten

private def delOneTransFiber {α : Type*} [DecidableEq α] (x : List α) (t k : ℕ) :
    Finset (List α) :=
  if k < 4 * t + 1 then delOneRightFiber x t k
  else delOneLeftFiber x t k ∪ delOneRightFiber x t k

private theorem delOneRightFiber_subset_transSphere {α : Type*} [DecidableEq α] (x : List α)
    (t : ℕ) {k : ℕ} (hk : k < runCount x) :
    delOneRightFiber x t k ⊆ transSphere t (delRun x k) := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨v', hv', rfl⟩
  rw [runs_getD_eq x hk, (delRun_eq_split x hk).2]
  simpa [List.append_assoc] using
    append_left_mem_transSphere (((runs x).take k).flatten ++ ((runs x)[k]'hk).tail)
      (simulTransSphere_subset_transSphere t _ hv')

private theorem delOneLeftFiber_subset_transSphere {α : Type*} [DecidableEq α] (x : List α)
    (t : ℕ) {k : ℕ} (hk4 : 4 * t + 1 ≤ k) (hk : k < runCount x) :
    delOneLeftFiber x t k ⊆ transSphere t (delRun x k) := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨p', hp', rfl⟩
  rw [runs_getD_eq x hk]
  have htake_k : ((runs x).take k).flatten = ((runs x).take (k - 4 * t)).flatten ++
      (((runs x).drop (k - 4 * t)).take (4 * t)).flatten := by
    rw [← take_flatten_add]
    congr 2
    omega
  have hdel : delRun x k = ((runs x).take (k - 4 * t)).flatten ++
      ((((runs x).drop (k - 4 * t)).take (4 * t)).flatten ++ ((runs x)[k]'hk).tail ++
        ((runs x).drop (k + 1)).flatten) := by
    rw [(delRun_eq_split x hk).2, htake_k]
    simp [List.append_assoc]
  rw [hdel]
  simpa [List.append_assoc] using
    append_right_mem_transSphere ((((runs x).drop (k - 4 * t)).take (4 * t)).flatten ++
      ((runs x)[k]'hk).tail ++ ((runs x).drop (k + 1)).flatten)
      (simulTransSphere_subset_transSphere t _ hp')

private theorem delOneTransFiber_subset_transSphere {α : Type*} [DecidableEq α] (x : List α)
    (t : ℕ) {k : ℕ} (hk : k < runCount x) :
    delOneTransFiber x t k ⊆ transSphere t (delRun x k) := by
  intro z hz
  unfold delOneTransFiber at hz
  split_ifs at hz with hlt
  · exact delOneRightFiber_subset_transSphere x t hk hz
  · rcases Finset.mem_union.mp hz with (hL | hR)
    · exact delOneLeftFiber_subset_transSphere x t (by omega) hk hL
    · exact delOneRightFiber_subset_transSphere x t hk hR

private theorem delOneTransFiber_subset_delTransBall {α : Type*} [DecidableEq α] (x : List α)
    (t : ℕ) {k : ℕ} (hk : k < runCount x) :
    delOneTransFiber x t k ⊆ delTransBall 1 t x := by
  intro z hz
  rw [delTransBall_eq_transBallSet_delBall]
  refine mem_transBallSet.mpr ⟨delRun x k, ?_,
    transSphere_subset_transBall le_rfl _ (delOneTransFiber_subset_transSphere x t hk hz)⟩
  rw [delBall_one_eq_image_delRun]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

private theorem wordHammingDist_delRun_of_mem_delOneTransFiber {α : Type*} [DecidableEq α]
    (x : List α) {t k : ℕ} (hk : k < runCount x) {z : List α} (hz : z ∈ delOneTransFiber x t k) :
    wordHammingDist (delRun x k) z = 2 * t := by
  have hR : ∀ {w}, w ∈ delOneRightFiber x t k → wordHammingDist (delRun x k) w = 2 * t := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v', hv', rfl⟩
    rw [runs_getD_eq x hk, (delRun_eq_split x hk).2,
      wordHammingDist_append_add (u₁ := ((runs x).take k).flatten ++ ((runs x)[k]'hk).tail) rfl,
      wordHammingDist_self, zero_add]
    exact wordHammingDist_eq_two_mul_of_mem_simulTransSphere hv'
  have hL : ∀ {w}, 4 * t + 1 ≤ k → w ∈ delOneLeftFiber x t k →
      wordHammingDist (delRun x k) w = 2 * t := by
    intro w hk4 hw
    rcases Finset.mem_image.mp hw with ⟨p', hp', rfl⟩
    rw [runs_getD_eq x hk]
    have htake_k : ((runs x).take k).flatten = ((runs x).take (k - 4 * t)).flatten ++
        (((runs x).drop (k - 4 * t)).take (4 * t)).flatten := by
      rw [← take_flatten_add]; congr 2; omega
    have hdel : delRun x k = ((runs x).take (k - 4 * t)).flatten ++
        ((((runs x).drop (k - 4 * t)).take (4 * t)).flatten ++ ((runs x)[k]'hk).tail ++
          ((runs x).drop (k + 1)).flatten) := by
      rw [(delRun_eq_split x hk).2, htake_k]; simp [List.append_assoc]
    have hp'_len : ((runs x).take (k - 4 * t)).flatten.length = p'.length :=
      (length_eq_of_mem_transSphere (simulTransSphere_subset_transSphere t _ hp')).symm
    rw [hdel]
    simp only [List.append_assoc]
    rw [wordHammingDist_append_add hp'_len, wordHammingDist_self, add_zero]
    exact wordHammingDist_eq_two_mul_of_mem_simulTransSphere hp'
  unfold delOneTransFiber at hz
  split_ifs at hz with hlt
  · exact hR hz
  · rcases Finset.mem_union.mp hz with (h | h)
    · exact hL (by omega) h
    · exact hR h

private theorem card_delOneTransFiber_ge {α : Type*} [DecidableEq α] (x : List α) {t k : ℕ}
    (hk : k < runCount x) :
    simulTransBinomSum ((runCount x - 4 * t) / 4) t ≤ #(delOneTransFiber x t k) := by
  have hcard_R : #(delOneRightFiber x t k) =
      #(simulTransSphere t ((runs x).drop (k + 1)).flatten) :=
    Finset.card_image_of_injective _ fun _ _ h ↦ (List.append_right_inj _).mp h
  have hcard_L : #(delOneLeftFiber x t k) =
      #(simulTransSphere t ((runs x).take (k - 4 * t)).flatten) :=
    Finset.card_image_of_injective _ fun _ _ h ↦ by
      simp only [List.append_assoc] at h
      exact (List.append_left_inj _).mp h
  unfold delOneTransFiber
  split_ifs with hlt
  · rw [hcard_R]
    have := runCount_flatten_drop_runs x (k + 1)
    exact (simulTransBinomSum_mono (by omega) t).trans (card_simulTransSphere_ge _)
  · by_cases hleft : (runCount x - 4 * t) / 2 ≤ k - 4 * t
    · have : runCount ((runs x).take (k - 4 * t)).flatten = k - 4 * t := by
        rw [runCount_flatten_take_runs]
        omega
      calc
        simulTransBinomSum ((runCount x - 4 * t) / 4) t
          ≤ #(simulTransSphere t ((runs x).take (k - 4 * t)).flatten) :=
              (simulTransBinomSum_mono (by omega) t).trans (card_simulTransSphere_ge _)
        _ = #(delOneLeftFiber x t k) := hcard_L.symm
        _ ≤ #(delOneLeftFiber x t k ∪ delOneRightFiber x t k) :=
              Finset.card_le_card Finset.subset_union_left
    · have := runCount_flatten_drop_runs x (k + 1)
      exact (simulTransBinomSum_mono (by omega) t).trans
        ((card_simulTransSphere_ge _).trans
          (hcard_R.symm.le.trans (Finset.card_le_card Finset.subset_union_right)))

private theorem disjoint_delOneTransFiber {α : Type*} [DecidableEq α] (x : List α) {t i j : ℕ}
    (hij : i < j) (hj : j < runCount x) :
    Disjoint (delOneTransFiber x t i) (delOneTransFiber x t j) := by
  rw [Finset.disjoint_left]
  intro z hzi hzj
  have hi_lt : i < runCount x := by omega
  have hzi_tr := delOneTransFiber_subset_transSphere x t hi_lt hzi
  have hzj_tr := delOneTransFiber_subset_transSphere x t hj hzj
  have hdist_le : j - i ≤ 4 * t := by
    have hd1 := wordHammingDist_le_of_mem_transSphere hzi_tr
    have hd2 := wordHammingDist_le_of_mem_transSphere hzj_tr
    rw [wordHammingDist_comm] at hd2
    have := wordHammingDist_triangle (length_eq_of_mem_transSphere hzi_tr).symm
      (length_eq_of_mem_transSphere hzj_tr)
    have := wordHammingDist_delRun_eq_sub x (Nat.le_of_lt hij) hj
    omega
  have hdi_z : wordHammingDist (delRun x i) z = 2 * t :=
    wordHammingDist_delRun_of_mem_delOneTransFiber x hi_lt hzi
  have hlen_iz : (delRun x i).length = z.length := (length_eq_of_mem_transSphere hzi_tr).symm
  have hlen_ij : (delRun x i).length = (delRun x j).length := by
    have h1 := length_delRun x hi_lt
    have h2 := length_delRun x hj
    omega
  have hne_del : delRun x i ≠ delRun x j := fun hEq ↦ by
    have hd := wordHammingDist_delRun_eq_sub x (Nat.le_of_lt hij) hj
    rw [hEq, wordHammingDist_self] at hd; omega
  have hcase_right : z ∈ delOneRightFiber x t j → False := by
    intro hRj
    rcases Finset.mem_image.mp hRj with ⟨v', hv', rfl⟩
    let Pj := ((runs x).take j).flatten ++ ((runs x)[j]'hj).tail
    let Vj := ((runs x).drop (j + 1)).flatten
    have hz_eq : ((runs x).take j).flatten ++ ((runs x).getD j []).tail ++ v' = Pj ++ v' := by
      rw [runs_getD_eq x hj]
    rw [hz_eq] at hdi_z hlen_iz
    have hv'_len : Vj.length = v'.length :=
      (length_eq_of_mem_transSphere (simulTransSphere_subset_transSphere t _ hv')).symm
    have hdrop_i_split : ((runs x).drop (i + 1)).flatten =
        (((runs x).drop (i + 1)).take (j - i)).flatten ++ Vj := by
      dsimp only [Vj]
      conv_lhs => rw [← List.take_append_drop (j - i) ((runs x).drop (i + 1)), List.drop_drop,
        show i + 1 + (j - i) = j + 1 by omega, List.flatten_append]
    let Pi := ((runs x).take i).flatten ++ ((runs x)[i]'hi_lt).tail ++
      (((runs x).drop (i + 1)).take (j - i)).flatten
    have hdel_i_eq : delRun x i = Pi ++ Vj := by
      rw [(delRun_eq_split x hi_lt).2, hdrop_i_split]; simp only [Pi, List.append_assoc]
    have hdel_j_eq : delRun x j = Pj ++ Vj := (delRun_eq_split x hj).2
    have hPi_len : Pi.length = Pj.length := by
      have h1 : (delRun x i).length = Pi.length + Vj.length := by rw [hdel_i_eq, List.length_append]
      have h2 : (delRun x j).length = Pj.length + Vj.length := by rw [hdel_j_eq, List.length_append]
      omega
    rw [hdel_i_eq, wordHammingDist_append_add hPi_len,
      wordHammingDist_eq_two_mul_of_mem_simulTransSphere hv'] at hdi_z
    have hPi_eq_Pj : Pi = Pj := (wordHammingDist_eq_zero_iff hPi_len).mp (by omega)
    exact hne_del (by rw [hdel_i_eq, hdel_j_eq, hPi_eq_Pj])
  have hcase_left : 4 * t + 1 ≤ j → z ∈ delOneLeftFiber x t j → False := by
    intro hj4 hLj
    rcases Finset.mem_image.mp hLj with ⟨p', hp', rfl⟩
    let Uj := ((runs x).take (j - 4 * t)).flatten
    let Qj := (((runs x).drop (j - 4 * t)).take (4 * t)).flatten ++
      ((runs x)[j]'hj).tail ++ ((runs x).drop (j + 1)).flatten
    have hz_eq : p' ++ (((runs x).drop (j - 4 * t)).take (4 * t)).flatten ++
        ((runs x).getD j []).tail ++ ((runs x).drop (j + 1)).flatten = p' ++ Qj := by
      rw [runs_getD_eq x hj]; simp only [Qj, List.append_assoc]
    rw [hz_eq] at hdi_z hlen_iz
    have hp'_len : Uj.length = p'.length :=
      (length_eq_of_mem_transSphere (simulTransSphere_subset_transSphere t _ hp')).symm
    have htake_i : ((runs x).take i).flatten =
        Uj ++ (((runs x).drop (j - 4 * t)).take (i - (j - 4 * t))).flatten := by
      dsimp only [Uj]; rw [← take_flatten_add]; congr 2; omega
    have htake_j : ((runs x).take j).flatten =
        Uj ++ (((runs x).drop (j - 4 * t)).take (4 * t)).flatten := by
      dsimp only [Uj]; rw [← take_flatten_add]; congr 2; omega
    let Qi := (((runs x).drop (j - 4 * t)).take (i - (j - 4 * t))).flatten ++
      ((runs x)[i]'hi_lt).tail ++ ((runs x).drop (i + 1)).flatten
    have hdel_i_eq : delRun x i = Uj ++ Qi := by
      rw [(delRun_eq_split x hi_lt).2, htake_i]; simp only [Qi, List.append_assoc]
    have hdel_j_eq : delRun x j = Uj ++ Qj := by
      rw [(delRun_eq_split x hj).2, htake_j]; simp only [Qj, List.append_assoc]
    have hQi_len : Qi.length = Qj.length := by
      have h1 : (delRun x i).length = Uj.length + Qi.length := by rw [hdel_i_eq, List.length_append]
      have h2 : (delRun x j).length = Uj.length + Qj.length := by rw [hdel_j_eq, List.length_append]
      omega
    rw [hdel_i_eq, wordHammingDist_append_add hp'_len,
      wordHammingDist_eq_two_mul_of_mem_simulTransSphere hp'] at hdi_z
    have hQi_eq_Qj : Qi = Qj := (wordHammingDist_eq_zero_iff hQi_len).mp (by omega)
    exact hne_del (by rw [hdel_i_eq, hdel_j_eq, hQi_eq_Qj])
  unfold delOneTransFiber at hzj
  split_ifs at hzj with hltj
  · exact hcase_right hzj
  · rcases Finset.mem_union.mp hzj with (hLj | hRj)
    · exact hcase_left (by omega) hLj
    · exact hcase_right hRj

/-- Theorem III.3 (`\label{thm_bound1delttrans}`, sharp binomial lower bound): for $t \ge 1$ and
$\mathbf{x}$ with $r \ge 8t + 3$ runs,
$|\mathcal{B}_{1,t}(\mathbf{x})| \ge r \sum_{i=0}^t \binom{\lfloor(r-4t)/4\rfloor}{i}
\binom{\lfloor(r-4t)/4\rfloor - 2i - 1}{t - i}$, where
$\lfloor(r-4t)/4\rfloor = \lfloor \lceil (r-4t-1)/2 \rceil / 2 \rfloor$. -/
theorem card_delTransBall_one_ge_tight {α : Type*} [DecidableEq α] (x : List α) {t : ℕ} :
    runCount x * simulTransBinomSum ((runCount x - 4 * t) / 4) t ≤ #(delTransBall 1 t x) := by
  have hsub : (Finset.range (runCount x)).biUnion (delOneTransFiber x t) ⊆ delTransBall 1 t x := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨k, hk, hzk⟩
    exact delOneTransFiber_subset_delTransBall x t (Finset.mem_range.mp hk) hzk
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range (runCount x)) (delOneTransFiber x t) := by
    intro i hi j hj hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact disjoint_delOneTransFiber x hij (Finset.mem_range.mp hj)
    · exact False.elim (hne rfl)
    · exact (disjoint_delOneTransFiber x hji (Finset.mem_range.mp hi)).symm
  calc
    runCount x * simulTransBinomSum ((runCount x - 4 * t) / 4) t
      = ∑ _k ∈ Finset.range (runCount x),
          simulTransBinomSum ((runCount x - 4 * t) / 4) t := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range (runCount x), #(delOneTransFiber x t k) :=
          Finset.sum_le_sum fun k hk ↦
            card_delOneTransFiber_ge x (Finset.mem_range.mp hk)
    _ = #((Finset.range (runCount x)).biUnion (delOneTransFiber x t)) :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ #(delTransBall 1 t x) := Finset.card_le_card hsub

/-- Theorem III.3 (`\label{thm_bound1delttrans}`, binomial lower bound): for $t \ge 1$ and
$\mathbf{x}$ with $r \ge 8t + 3$ runs (in fact unconditionally for all $t$ and $\mathbf{x}$),
$|\mathcal{B}_{1,t}(\mathbf{x})| \ge r \sum_{i=0}^t \binom{\lfloor(r-4t-1)/4\rfloor}{i}
\binom{\lfloor(r-4t-1)/4\rfloor - 2i - 1}{t - i}$. -/
theorem card_delTransBall_one_ge {α : Type*} [DecidableEq α] (x : List α) {t : ℕ} :
    runCount x * simulTransBinomSum ((runCount x - 4 * t - 1) / 4) t ≤ #(delTransBall 1 t x) :=
  (Nat.mul_le_mul_left _ (simulTransBinomSum_mono (by omega) t)).trans
    (card_delTransBall_one_ge_tight x)

/-- Theorem III.3 (`\label{thm_bound1delttrans}`, exact real lower bound): for $t \ge 1$ and
$\mathbf{x}$ with $r \ge 8t + 3$ runs,
$|\mathcal{B}_{1,t}(\mathbf{x})| \ge r \left(\frac{r - 4t - 3}{4t}\right)^t$. -/
theorem card_delTransBall_one_real_ge {α : Type*} [DecidableEq α] (x : List α) {t : ℕ}
    (ht : 1 ≤ t) (hr : 8 * t + 3 ≤ runCount x) :
    (runCount x : ℝ) * (((runCount x : ℝ) - 4 * (t : ℝ) - 3) / (4 * (t : ℝ))) ^ t ≤
      (#(delTransBall 1 t x) : ℝ) := by
  let m := (runCount x - 4 * t) / 4
  have hnat : runCount x * Nat.choose m t ≤ #(delTransBall 1 t x) :=
    (Nat.mul_le_mul_left _ (choose_le_simulTransBinomSum m t)).trans
      (card_delTransBall_one_ge_tight x)
  have hreal1 : (runCount x : ℝ) * (Nat.choose m t : ℝ) ≤ (#(delTransBall 1 t x) : ℝ) := by
    exact_mod_cast hnat
  have hreal2 : ((m : ℝ) / (t : ℝ)) ^ t ≤ (Nat.choose m t : ℝ) :=
    choose_pow_le_real ht (by omega)
  have hdiv : ((runCount x : ℝ) - 4 * (t : ℝ) - 3) / (4 * (t : ℝ)) ≤ (m : ℝ) / (t : ℝ) := by
    have hnat_m : (runCount x : ℝ) ≤ 4 * (t : ℝ) + 3 + 4 * (m : ℝ) := by
      have hle : runCount x ≤ 4 * t + 3 + 4 * m := by omega
      exact_mod_cast hle
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) ht_pos]
    nlinarith
  have hnonneg : 0 ≤ ((runCount x : ℝ) - 4 * (t : ℝ) - 3) / (4 * (t : ℝ)) := by
    have hr_real : 8 * (t : ℝ) + 3 ≤ (runCount x : ℝ) := by exact_mod_cast hr
    have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact div_nonneg (by linarith) (by positivity)
  calc
    (runCount x : ℝ) * (((runCount x : ℝ) - 4 * (t : ℝ) - 3) / (4 * (t : ℝ))) ^ t
      ≤ (runCount x : ℝ) * ((m : ℝ) / (t : ℝ)) ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hdiv t) (Nat.cast_nonneg _)
    _ ≤ (runCount x : ℝ) * (Nat.choose m t : ℝ) :=
          mul_le_mul_of_nonneg_left hreal2 (Nat.cast_nonneg _)
    _ ≤ (#(delTransBall 1 t x) : ℝ) := hreal1

/-- Counterexample at $r = 12, t = 1$ ($12 \ge 8(1) + 3$) showing that the paper's simplified
expression $r\left(\frac{r - 4t - 3}{4t}\right)^t = 15$ exceeds the intermediate binomial lower
bound $r \sum_{i=0}^t \binom{\lfloor(r-4t-1)/4\rfloor}{i}\binom{\lfloor(r-4t-1)/4\rfloor-2i-1}{t-i}
= 12$ on the alternating binary word $\mathbf{x} = 010101010101$ of length $12$ (even though both
expressions are valid lower bounds on $|\mathcal{B}_{1,1}(\mathbf{x})| = 94$). -/
theorem thm_bound1delttrans_real_counterexample_r12_t1 :
    let x : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
    runCount x = 12 ∧ 8 * 1 + 3 ≤ runCount x ∧
      #(delTransBall 1 1 x) = 94 ∧
      (12 : ℝ) * (simulTransBinomSum ((12 - 4 * 1 - 1) / 4) 1 : ℝ) <
        (12 : ℝ) * (((12 : ℝ) - 4 * 1 - 3) / (4 * 1)) ^ 1 := by
  dsimp only
  have hcard94 :
      #(delTransBall 1 1 ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))) = 94 := by
    rw [delTransBall_eq_transBallSet_delBall, transBallSet_def, delBall_one_eq_image_delRun]
    decide +kernel
  refine ⟨by decide, by decide, hcard94, ?_⟩
  have hsum : simulTransBinomSum ((12 - 4 * 1 - 1) / 4) 1 = 1 := by decide
  rw [hsum]
  norm_num

/-! ### Section 2: Lemma III.8 — Bounds on $|\mathcal{D}_s(\mathbf{x})|$ -/

/-- Lemma III.8 (`\label{lem_lowerboundsdeletion}`, left binomial inequality): for all $r, s \in
\mathbb{N}$, $\binom{r - s + 1}{s} \le \sum_{i=0}^{s} \binom{r - s}{i}$. -/
theorem choose_sub_add_one_le_sum_choose {r s : ℕ} :
    Nat.choose (r - s + 1) s ≤ ∑ i ∈ Finset.range (s + 1), Nat.choose (r - s) i := by
  cases s with
  | zero => simp
  | succ k =>
    have hsub : r - (k + 1) + 1 = (r - (k + 1)) + 1 := rfl
    rw [hsub, Nat.choose_succ_succ]
    have hpair : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
      omega
    calc
      Nat.choose (r - (k + 1)) k + Nat.choose (r - (k + 1)) (k + 1)
        = ∑ i ∈ ({k, k + 1} : Finset ℕ), Nat.choose (r - (k + 1)) i := by
            rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ i ∈ Finset.range (k + 2), Nat.choose (r - (k + 1)) i :=
            Finset.sum_le_sum_of_subset hpair

private def delRunBinomSum (r s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (s + 1), Nat.choose (r - s) i

private theorem delRunBinomSum_add_two {r' s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r' + 1) :
    delRunBinomSum (r' + 2) s = delRunBinomSum (r' + 1) s + delRunBinomSum r' (s - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  dsimp only [delRunBinomSum]
  have h1 : r' + 2 - (k + 1) = (r' + 1 - (k + 1)) + 1 := by omega
  have h2 : r' - k = r' + 1 - (k + 1) := by omega
  rw [h1, Nat.add_sub_cancel, Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right]
  rw [Finset.sum_add_distrib, h2]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.succ_eq_add_one]
  omega

private theorem sum_choose_le_card_delBall_of_isRunList {α : Type*} [DecidableEq α] :
    ∀ {L : List (List α)}, IsRunList L → ∀ {s : ℕ}, s ≤ L.length →
      delRunBinomSum L.length s ≤ #(delBall s L.flatten)
  | [], _, 0, _ => by simp [delRunBinomSum]
  | [], _, s + 1, hs => by simp at hs
  | [R], hL, 0, _ => by simp [delRunBinomSum]
  | [R], hL, 1, _ => by
    rcases hL.1 R List.mem_cons_self with ⟨hR_ne, _⟩
    rcases List.exists_cons_of_ne_nil hR_ne with ⟨a, t, rfl⟩
    have hmem : t ∈ delBall 1 ([a :: t].flatten) := by
      simp [mem_delBall]
    have hpos : 0 < #(delBall 1 ([a :: t].flatten)) := Finset.card_pos.mpr ⟨t, hmem⟩
    have hsum1 : delRunBinomSum [a :: t].length 1 = 1 := by
      simp [delRunBinomSum, Finset.sum_range_succ]
    rw [hsum1]
    exact Nat.succ_le_of_lt hpos
  | [R], _, s + 2, hs => by simp at hs
  | R :: R' :: Ls, hL, 0, _ => by simp [delRunBinomSum]
  | R :: R' :: Ls, hL, s + 1, hs => by
    by_cases hfull : s + 1 = (R :: R' :: Ls).length
    · rw [hfull]
      have hlen_le : (R :: R' :: Ls).length ≤ (R :: R' :: Ls).flatten.length := by
        have hrec : ∀ M : List (List α), (∀ r ∈ M, r ≠ []) → M.length ≤ M.flatten.length := by
          intro M hM
          induction M with
          | nil => exact Nat.zero_le _
          | cons r rs ih =>
            have hr_pos := List.length_pos_of_ne_nil (hM r List.mem_cons_self)
            have ih' := ih fun w hw ↦ hM w (List.mem_cons_of_mem r hw)
            simp only [List.length_cons, List.flatten_cons, List.length_append]
            omega
        exact hrec (R :: R' :: Ls) fun r hr ↦ (hL.1 r hr).1
      have hmem : ((R :: R' :: Ls).flatten).drop (R :: R' :: Ls).length ∈
          delBall (R :: R' :: Ls).length (R :: R' :: Ls).flatten := by
        rw [mem_delBall]
        exact ⟨List.drop_sublist _ _, by simp only [List.length_drop]; omega⟩
      have hsum_eq : delRunBinomSum (R :: R' :: Ls).length (R :: R' :: Ls).length = 1 := by
        dsimp only [delRunBinomSum]
        rw [Nat.sub_self, Finset.sum_range_succ']
        simp
      rw [hsum_eq]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    · have hs_lt : s + 1 ≤ Ls.length + 1 := by simp at hs hfull; omega
      rcases hL.1 R List.mem_cons_self with ⟨hR_ne, hR_const⟩
      rcases hL.1 R' (List.mem_cons_of_mem R List.mem_cons_self) with ⟨hR'_ne, _⟩
      have hadj : R.head? ≠ R'.head? := hL.2 0 (by simp)
      have hR_pos : 0 < R.length := List.length_pos_of_ne_nil hR_ne
      have hR'_pos : 0 < R'.length := List.length_pos_of_ne_nil hR'_ne
      let a := R[0]'hR_pos
      let b := R'[0]'hR'_pos
      have hab : a ≠ b := fun hEq ↦ hadj (getElem_zero_eq_of_head?_eq hEq)
      have ih1 := sum_choose_le_card_delBall_of_isRunList (isRunList_drop hL 1) (s := s + 1) hs_lt
      have ih2 := sum_choose_le_card_delBall_of_isRunList (isRunList_drop hL 2) (s := s)
        (by simp; omega)
      simp only [List.drop_succ_cons, List.drop_zero] at ih1 ih2
      let F₁ := (delBall (s + 1) (R' :: Ls).flatten).image (fun y ↦ R ++ y)
      let F₂ := (delBall s Ls.flatten).image (fun z ↦ R.tail ++ R' ++ z)
      have hF₁_sub : F₁ ⊆ delBall (s + 1) (R :: R' :: Ls).flatten := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        rcases mem_delBall.mp hy with ⟨hysub, hylen⟩
        rw [mem_delBall]
        simp only [List.flatten_cons, List.length_append] at hylen ⊢
        exact ⟨(List.Sublist.refl R).append hysub, by omega⟩
      have hF₂_sub : F₂ ⊆ delBall (s + 1) (R :: R' :: Ls).flatten := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        rcases mem_delBall.mp hz with ⟨hzsub, hzlen⟩
        rw [mem_delBall]
        have htail_sub : R.tail <+ R := by
          rw [← List.cons_head_tail hR_ne]
          exact List.sublist_cons_self _ _
        simp only [List.flatten_cons, List.length_append, List.length_tail, List.append_assoc]
          at hzlen ⊢
        exact ⟨htail_sub.append ((List.Sublist.refl R').append hzsub), by omega⟩
      have hdisj : Disjoint F₁ F₂ := by
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rcases Finset.mem_image.mp hw₁ with ⟨y, _, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨z, _, hEq⟩
        have hidx : R.length - 1 < (R ++ y).length := by simp; omega
        have hget1 : (R ++ y)[R.length - 1]'hidx = a := by
          rw [List.getElem_append_left (by omega)]
          exact hR_const _ (List.getElem_mem (by omega)) _ (List.getElem_mem hR_pos)
        have hget1' : (R.tail ++ R' ++ z)[R.length - 1]'(by rw [hEq]; exact hidx) = a := by
          simpa [hEq] using hget1
        have hget2 : (R.tail ++ R' ++ z)[R.length - 1]'(by rw [hEq]; exact hidx) = b := by
          have htail_len : R.tail.length ≤ R.length - 1 := by simp
          simp only [List.append_assoc]
          rw [List.getElem_append_right htail_len,
            List.getElem_append_left (by simp; omega)]
          congr 1; simp
        exact hab (hget1'.symm.trans hget2)
      have hlen_eq : (R :: R' :: Ls).length = Ls.length + 2 := by simp
      rw [hlen_eq, delRunBinomSum_add_two (by omega) hs_lt]
      simp only [List.length_cons] at ih1
      calc
        delRunBinomSum (Ls.length + 1) (s + 1) + delRunBinomSum Ls.length s
          ≤ #(delBall (s + 1) (R' :: Ls).flatten) + #(delBall s Ls.flatten) :=
              Nat.add_le_add ih1 ih2
        _ = #F₁ + #F₂ := by
              rw [Finset.card_image_of_injective _ fun _ _ h ↦ (List.append_right_inj _).mp h,
                Finset.card_image_of_injective _ fun _ _ h ↦ (List.append_right_inj _).mp h]
        _ = #(F₁ ∪ F₂) := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ #(delBall (s + 1) (R :: R' :: Ls).flatten) :=
              Finset.card_le_card (Finset.union_subset hF₁_sub hF₂_sub)

/-- Lemma III.8 (`\label{lem_lowerboundsdeletion}`, lower bound on $|\mathcal{D}_s(\mathbf{x})|$):
for $s \le |\mathbf{x}|$,
$\sum_{i=0}^{s} \binom{r(\mathbf{x}) - s}{i} \le |\mathcal{D}_s(\mathbf{x})|$. -/
theorem sum_choose_le_card_delBall {α : Type*} [DecidableEq α] (x : List α) {s : ℕ}
    (hs : s ≤ x.length) :
    ∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x - s) i ≤ #(delBall s x) := by
  by_cases hsr : s ≤ runCount x
  · have h := sum_choose_le_card_delBall_of_isRunList (isRunList_runs x) hsr
    rw [flatten_runs] at h
    exact h
  · have hzero : runCount x - s = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hsum_eq : ∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x - s) i = 1 := by
      rw [hzero, Finset.sum_range_succ']
      simp
    rw [hsum_eq]
    have hmem : x.drop s ∈ delBall s x := by
      rw [mem_delBall]
      exact ⟨List.drop_sublist s x, by simp only [List.length_drop]; omega⟩
    exact Finset.card_pos.mpr ⟨x.drop s, hmem⟩

private theorem sublist_of_const_eq_drop {α : Type*} :
    ∀ {R y : List α}, (∀ u ∈ R, ∀ v ∈ R, u = v) → y <+ R → y = R.drop (R.length - y.length)
  | [], _, _, hsub => by cases hsub; rfl
  | a :: xs, y, hconst, hsub => by
    have hconst' : ∀ u ∈ xs, ∀ v ∈ xs, u = v := fun u hu v hv ↦
      hconst u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv)
    cases hsub with
    | cons _ hsub' =>
      have ih := sublist_of_const_eq_drop hconst' hsub'
      have hlen_le := hsub'.length_le
      have hsub_eq : (a :: xs).length - y.length = (xs.length - y.length) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hsub_eq, List.drop_succ_cons]
      exact ih
    | @cons_cons y' _ _ hsub' =>
      have ih := sublist_of_const_eq_drop hconst' hsub'
      have hlen_le := hsub'.length_le
      have hsub_eq : (a :: xs).length - (a :: y').length = xs.length - y'.length := by
        simp only [List.length_cons]
        omega
      rw [hsub_eq]
      by_cases hfull : y'.length = xs.length
      · rw [Nat.sub_eq_zero_of_le (by omega), List.drop_zero]
        rw [Nat.sub_eq_zero_of_le (by omega), List.drop_zero] at ih
        rw [ih]
      · obtain ⟨k, hk⟩ : ∃ k, xs.length - y'.length = k + 1 := ⟨xs.length - y'.length - 1, by omega⟩
        have hlt : k < xs.length := by omega
        rw [hk, List.drop_succ_cons, List.drop_eq_getElem_cons hlt]
        have ha_eq : a = xs[k]'hlt :=
          hconst a List.mem_cons_self _ (List.mem_cons_of_mem a (List.getElem_mem hlt))
        rw [ha_eq, ih, hk]

private theorem hockey_stick_choose (k s : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Finset.range (s + 1), Nat.choose (k + (s - d) - 1) (s - d) = Nat.choose (k + s) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hsum_eq : ∑ d ∈ Finset.range (s + 1), Nat.choose (k + (s + 1 - (d + 1)) - 1)
        (s + 1 - (d + 1)) =
        ∑ d ∈ Finset.range (s + 1), Nat.choose (k + (s - d) - 1) (s - d) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hd : s + 1 - (d + 1) = s - d := by omega
      rw [hd]
    rw [hsum_eq, ih]
    have hk_add : k + (s + 1) - 1 = k + s := by omega
    rw [hk_add, ← Nat.choose_succ_succ (k + s) s]
    rfl

private theorem card_delBall_le_choose_of_isRunList {α : Type*} [DecidableEq α] :
    ∀ {L : List (List α)}, IsRunList L → ∀ (s : ℕ),
      #(delBall s L.flatten) ≤ Nat.choose (L.length + s - 1) s
  | [], _, 0 => by simp
  | [], _, s + 1 => by simp [delBall]
  | [R], hL, s => by
    rcases hL.1 R List.mem_cons_self with ⟨_, hR_const⟩
    have hsub : delBall s ([R].flatten) ⊆ {R.drop s} := by
      intro y hy
      rcases mem_delBall.mp hy with ⟨hysub, hylen⟩
      simp only [List.flatten_singleton] at hysub hylen
      rw [Finset.mem_singleton, sublist_of_const_eq_drop hR_const hysub]
      congr 1
      omega
    calc
      #(delBall s ([R].flatten)) ≤ #({R.drop s} : Finset (List α)) := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = Nat.choose ([R].length + s - 1) s := by simp
  | R :: R' :: Ls, hL, s => by
    rcases hL.1 R List.mem_cons_self with ⟨_, hR_const⟩
    have ih := card_delBall_le_choose_of_isRunList (isRunList_drop hL 1)
    simp only [List.drop_succ_cons, List.drop_zero] at ih
    let F : Finset (List α) := (Finset.range (s + 1)).biUnion fun d ↦
      (delBall (s - d) (R' :: Ls).flatten).image (fun z ↦ R.drop d ++ z)
    have hsub : delBall s (R :: R' :: Ls).flatten ⊆ F := by
      intro y hy
      rcases mem_delBall.mp hy with ⟨hysub, hylen⟩
      simp only [List.flatten_cons, List.length_append] at hysub hylen
      rcases List.sublist_append_iff.mp hysub with ⟨y₁, y₂, rfl, hy₁, hy₂⟩
      set d := R.length - y₁.length
      have hy₁_len : y₁.length ≤ R.length := hy₁.length_le
      have hy₂_len : y₂.length ≤ (R' :: Ls).flatten.length := hy₂.length_le
      simp only [List.flatten_cons, List.length_append] at hy₂_len hylen
      have hd_le : d ≤ s := by omega
      have hy₁_eq : y₁ = R.drop d := sublist_of_const_eq_drop hR_const hy₁
      have hy₂_mem : y₂ ∈ delBall (s - d) (R' :: Ls).flatten := by
        rw [mem_delBall]
        simp only [List.flatten_cons, List.length_append]
        exact ⟨hy₂, by omega⟩
      rw [hy₁_eq]
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨y₂, hy₂_mem, rfl⟩⟩
    calc
      #(delBall s (R :: R' :: Ls).flatten) ≤ #F := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.range (s + 1),
            #((delBall (s - d) (R' :: Ls).flatten).image (fun z ↦ R.drop d ++ z)) :=
            Finset.card_biUnion_le
      _ = ∑ d ∈ Finset.range (s + 1), #(delBall (s - d) (R' :: Ls).flatten) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            exact Finset.card_image_of_injective _ fun _ _ h ↦ (List.append_right_inj _).mp h
      _ ≤ ∑ d ∈ Finset.range (s + 1), Nat.choose ((R' :: Ls).length + (s - d) - 1) (s - d) :=
            Finset.sum_le_sum fun d _ ↦ ih (s - d)
      _ = Nat.choose ((R' :: Ls).length + s) s :=
            hockey_stick_choose (R' :: Ls).length s (by simp)
      _ = Nat.choose ((R :: R' :: Ls).length + s - 1) s := by
            congr 1
            simp only [List.length_cons]
            omega

/-- Lemma III.8 (`\label{lem_lowerboundsdeletion}`, upper bound on $|\mathcal{D}_s(\mathbf{x})|$):
for $1 \le s \le |\mathbf{x}|$,
$|\mathcal{D}_s(\mathbf{x})| \le \binom{r(\mathbf{x}) + s - 1}{s}$. -/
theorem card_delBall_le_choose {α : Type*} [DecidableEq α] (x : List α) {s : ℕ} :
    #(delBall s x) ≤ Nat.choose (runCount x + s - 1) s := by
  have h := card_delBall_le_choose_of_isRunList (isRunList_runs x) s
  rw [flatten_runs] at h
  exact h

/-! ### Section 3: Theorem III.4 — Bounds on $|\mathcal{B}_{s,t}(\mathbf{x})|$ -/

/-- Theorem III.4 (`\label{thm_boundsdelttrans}`, upper bound): for $s, t \ge 1$ and
$s \le |\mathbf{x}|$,
$|\mathcal{B}_{s,t}(\mathbf{x})| \le \binom{r(\mathbf{x}) + s - 1}{s}
\prod_{i=0}^{t-1} (r(\mathbf{x}) + 2i)$. -/
theorem card_delTransBall_le {α : Type*} [DecidableEq α] (x : List α) {s t : ℕ}
    (hs : 1 ≤ s) (hsx : s ≤ x.length) :
    #(delTransBall s t x) ≤
      Nat.choose (runCount x + s - 1) s * ∏ i ∈ Finset.range t, (runCount x + 2 * i) := by
  rw [delTransBall_eq_transBallSet_delBall, transBallSet_def]
  have hstep : ∀ w ∈ delBall s x,
      #(transBall t w) ≤ ∏ i ∈ Finset.range t, (runCount x + 2 * i) := by
    intro w hw
    by_cases hw_nil : w = []
    · subst hw_nil
      have hx_ne : x ≠ [] := fun hnil ↦ by rw [hnil] at hsx; simp at hsx; omega
      have hrc_pos : 1 ≤ runCount x := (runCount_pos_iff x).mpr hx_ne
      have htb_nil : transBall t ([] : List α) = {[]} := by
        ext y
        simp only [mem_transBall, Finset.mem_singleton]
        constructor
        · rintro ⟨i, _, hy⟩
          have hlen := length_eq_of_mem_transSphere hy
          exact List.length_eq_zero_iff.mp hlen
        · rintro rfl
          exact ⟨0, Nat.zero_le t, by simp⟩
      rw [htb_nil, Finset.card_singleton]
      exact Finset.one_le_prod fun i _ ↦ by omega
    · exact (card_transBall_le_prod t hw_nil).trans
        (Finset.prod_le_prod fun i _ ↦ by have := runCount_le_of_mem_delBall hw; omega)
  calc
    #((delBall s x).biUnion (transBall t))
      ≤ ∑ w ∈ delBall s x, #(transBall t w) := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ delBall s x, ∏ i ∈ Finset.range t, (runCount x + 2 * i) := Finset.sum_le_sum hstep
    _ = #(delBall s x) * ∏ i ∈ Finset.range t, (runCount x + 2 * i) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Nat.choose (runCount x + s - 1) s * ∏ i ∈ Finset.range t, (runCount x + 2 * i) :=
          Nat.mul_le_mul_right _ (card_delBall_le_choose x)

/-- Theorem III.4 (`\label{thm_boundsdelttrans}`, binomial lower bound): for $s, t \ge 1$ with
$s \le \lfloor r/2 \rfloor$ and $r \ge 4t + 2$,
$|\mathcal{B}_{s,t}(\mathbf{x})| \ge \left(\sum_{i=0}^{s} \binom{\lfloor r/2 \rfloor - s}{i}\right)
\left(\sum_{j=0}^{t} \binom{\lceil (r - 2)/4 \rceil}{j}
\binom{\lceil (r - 2)/4 \rceil - 2j - 1}{t - j}\right)$,
where $\lceil (r - 2)/4 \rceil = \lfloor (r + 1)/4 \rfloor$ for $r \ge 2$. -/
theorem card_delTransBall_ge {α : Type*} [DecidableEq α] (x : List α) {s t : ℕ}
    (hsr : s ≤ runCount x / 2) (hr : 4 * t + 2 ≤ runCount x) :
    (∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i) *
        simulTransBinomSum ((runCount x + 1) / 4) t ≤ #(delTransBall s t x) := by
  let m := runCount x / 2
  let u := ((runs x).take m).flatten
  let v := ((runs x).drop m).flatten
  have hx_uv : x = u ++ v := by
    dsimp only [u, v]
    rw [← List.flatten_append, List.take_append_drop, flatten_runs]
  have hrc_u : runCount u = m := by
    dsimp only [u]
    rw [runCount_flatten_take_runs]
    omega
  have hrc_v : runCount v = runCount x - m := by
    dsimp only [v]
    rw [runCount_flatten_drop_runs]
  have hu_ge : ∑ i ∈ Finset.range (s + 1), Nat.choose (m - s) i ≤ #(delBall s u) := by
    have hlen_u := runCount_le_length u
    have h := sum_choose_le_card_delBall u (s := s) (by omega)
    rwa [hrc_u] at h
  have hv_ge : simulTransBinomSum ((runCount x + 1) / 4) t ≤ #(simulTransSphere t v) := by
    have h := card_simulTransSphere_ge v (t := t)
    exact (simulTransBinomSum_mono (by omega) t).trans h
  let S := (delBall s u ×ˢ simulTransSphere t v).image (fun p ↦ p.1 ++ p.2)
  have hS_inj : Set.InjOn (fun p : List α × List α ↦ p.1 ++ p.2)
      ↑(delBall s u ×ˢ simulTransSphere t v) := by
    rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hEq
    dsimp only at hEq
    rcases Finset.mem_product.mp hp₁ with ⟨hu₁, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hu₂, _⟩
    have hlen₁ : u₁.length + s = u.length := by simpa using (mem_delBall.mp hu₁).2
    have hlen₂ : u₂.length + s = u.length := by simpa using (mem_delBall.mp hu₂).2
    rcases List.append_inj hEq (by omega) with ⟨rfl, rfl⟩
    rfl
  have hS_sub : S ⊆ delTransBall s t x := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨u', v'⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hu', hv'⟩
    have hu'_sub : u' <+ u := (mem_delBall.mp hu').1
    have hu'_len : u'.length + s = u.length := by simpa using (mem_delBall.mp hu').2
    rw [hx_uv, delTransBall_eq_transBallSet_delBall]
    refine mem_transBallSet.mpr ⟨u' ++ v, ?_, ?_⟩
    · rw [mem_delBall]
      simp only [List.length_append]
      exact ⟨hu'_sub.append (List.Sublist.refl v), by omega⟩
    · exact mem_transBall.mpr ⟨t, le_rfl,
        append_left_mem_transSphere u' (simulTransSphere_subset_transSphere t v hv')⟩
  calc
    (∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i) *
        simulTransBinomSum ((runCount x + 1) / 4) t
      ≤ #(delBall s u) * #(simulTransSphere t v) := Nat.mul_le_mul hu_ge hv_ge
    _ = #(delBall s u ×ˢ simulTransSphere t v) := (Finset.card_product _ _).symm
    _ = #S := (Finset.card_image_of_injOn hS_inj).symm
    _ ≤ #(delTransBall s t x) := Finset.card_le_card hS_sub

/-- Counterexample showing that the binomial lower bound of Theorem III.4
(`\label{thm_boundsdelttrans}`, line 576) fails without an upper bound on $s$ relative to
$r(\mathbf{x})$: for $\mathbf{x} = 0101010 \in \{0, 1\}^7$ ($n = 7$, $r = 7 \ge 4(1) + 2$,
$s = 6 < n$, $t = 1$), every sequence in $\mathcal{B}_{6,1}(\mathbf{x})$ has length $1$, so
$|\mathcal{B}_{6,1}(\mathbf{x})| \le 2$, whereas the right-hand side of line 576 evaluates
to $1 \cdot 3 = 3$ (under both the paper's integer convention $\binom{m}{0} = 1$ from
line 496 and `Nat.choose`). -/
theorem thm_boundsdelttrans_binom_counterexample :
    let x : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0]
    1 ≤ 6 ∧ 1 ≤ 1 ∧ 6 < x.length ∧ 4 * 1 + 2 ≤ runCount x ∧
      #(delTransBall 6 1 x) <
        (∑ i ∈ Finset.range (6 + 1), Nat.choose (runCount x / 2 - 6) i) *
          simulTransBinomSum ((runCount x + 1) / 4) 1 := by
  intro x
  have hcard_le_gen : ∀ u : List (Fin 2), u.length = 7 → #(delTransBall 6 1 u) ≤ 2 := by
    intro u hulen
    have hsub : delTransBall 6 1 u ⊆ wordsOfLength 2 1 := by
      intro y hy
      rw [delTransBall_eq_transBallSet_delBall] at hy
      rcases mem_transBallSet.mp hy with ⟨z, hz, hyz⟩
      have hylen : y.length = z.length := length_eq_of_mem_transBall hyz
      have hzlen : z.length + 6 = u.length := (mem_delBall.mp hz).2
      rw [mem_wordsOfLength]
      omega
    calc
      #(delTransBall 6 1 u) ≤ #(wordsOfLength 2 1) := Finset.card_le_card hsub
      _ = 2 ^ 1 := card_wordsOfLength 2 1
      _ = 2 := rfl
  have hcard_le : #(delTransBall 6 1 x) ≤ 2 := hcard_le_gen x rfl
  have hrhs : (∑ i ∈ Finset.range (6 + 1), Nat.choose (runCount x / 2 - 6) i) *
      simulTransBinomSum ((runCount x + 1) / 4) 1 = 3 := by
    have hrc : runCount x = 7 := by decide
    rw [hrc]
    decide
  refine ⟨by omega, by omega, by decide, by decide, by omega⟩

/-- Theorem III.4 (`\label{thm_boundsdelttrans}`, real lower bound): for $s, t \ge 1$ and
$r \ge \max\{4s + 1, 4t + 2\}$,
$|\mathcal{B}_{s,t}(\mathbf{x})| \ge \left(\frac{r - 1 - 2s}{2s}\right)^s
\left(\frac{r - 2}{4t}\right)^t$. -/
theorem card_delTransBall_real_ge {α : Type*} [DecidableEq α] (x : List α) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hr : max (4 * s + 1) (4 * t + 2) ≤ runCount x) :
    (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
      (((runCount x : ℝ) - 2) / (4 * (t : ℝ))) ^ t ≤ (#(delTransBall s t x) : ℝ) := by
  have hr_s : 4 * s + 1 ≤ runCount x := (le_max_left _ _).trans hr
  have hr_t : 4 * t + 2 ≤ runCount x := (le_max_right _ _).trans hr
  let m₁ := runCount x / 2 - s
  let m₂ := (runCount x + 1) / 4
  have h1_nat :
      Nat.choose m₁ s ≤ ∑ i ∈ Finset.range (s + 1), Nat.choose (runCount x / 2 - s) i :=
    Finset.single_le_sum (f := fun i ↦ Nat.choose (runCount x / 2 - s) i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self s))
  have h2_nat : Nat.choose m₂ t ≤ simulTransBinomSum ((runCount x + 1) / 4) t :=
    choose_le_simulTransBinomSum m₂ t
  have hprod_nat : Nat.choose m₁ s * Nat.choose m₂ t ≤ #(delTransBall s t x) :=
    (Nat.mul_le_mul h1_nat h2_nat).trans (card_delTransBall_ge x (by omega) hr_t)
  have hprod_real :
      (Nat.choose m₁ s : ℝ) * (Nat.choose m₂ t : ℝ) ≤ (#(delTransBall s t x) : ℝ) := by
    exact_mod_cast hprod_nat
  have h1_real : (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s ≤
      (Nat.choose m₁ s : ℝ) := by
    have hdiv : ((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ)) ≤ (m₁ : ℝ) / (s : ℝ) := by
      have hle : (runCount x : ℝ) ≤ 2 * (s : ℝ) + 1 + 2 * (m₁ : ℝ) := by
        have : runCount x ≤ 2 * s + 1 + 2 * m₁ := by omega
        exact_mod_cast this
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hs_pos]
      nlinarith
    have hnonneg : 0 ≤ ((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ)) := by
      have hr_real : 4 * (s : ℝ) + 1 ≤ (runCount x : ℝ) := by exact_mod_cast hr_s
      have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      exact div_nonneg (by linarith) (by positivity)
    exact (pow_le_pow_left₀ hnonneg hdiv s).trans (choose_pow_le_real hs (by omega))
  have hnonneg2 : 0 ≤ ((runCount x : ℝ) - 2) / (4 * (t : ℝ)) := by
    have hr_real : 4 * (t : ℝ) + 2 ≤ (runCount x : ℝ) := by exact_mod_cast hr_t
    have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact div_nonneg (by linarith) (by positivity)
  have h2_real : (((runCount x : ℝ) - 2) / (4 * (t : ℝ))) ^ t ≤ (Nat.choose m₂ t : ℝ) := by
    have hdiv : ((runCount x : ℝ) - 2) / (4 * (t : ℝ)) ≤ (m₂ : ℝ) / (t : ℝ) := by
      have hle : (runCount x : ℝ) ≤ 2 + 4 * (m₂ : ℝ) := by
        have : runCount x ≤ 2 + 4 * m₂ := by omega
        exact_mod_cast this
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) ht_pos]
      nlinarith
    exact (pow_le_pow_left₀ hnonneg2 hdiv t).trans (choose_pow_le_real ht (by omega))
  calc
    (((runCount x : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
        (((runCount x : ℝ) - 2) / (4 * (t : ℝ))) ^ t
      ≤ (Nat.choose m₁ s : ℝ) * (Nat.choose m₂ t : ℝ) :=
          mul_le_mul h1_real h2_real (pow_nonneg hnonneg2 t) (Nat.cast_nonneg _)
    _ ≤ (#(delTransBall s t x) : ℝ) := hprod_real

end Papers.arxiv_2507_04806
