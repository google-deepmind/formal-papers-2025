module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v1),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.WalkMatrices

/-!
# Walk-Count Recurrences, Weighted Powers, and Trace Identities

Section 2.2 walk-count recurrences for $P_{(2, r)}$ and $P_{(k, r)}$ (`k ≥ 3`), Lemma 1 for the
rotation-weighted walk matrices $r_k$, Lemma 2 for the dart-indexed walk-count matrices
$Q_{(k, r)}$, Corollary 1 for $(B_\alpha)^k$, and the Section 3.1 trace identity
$\mathrm{tr}(Q_{(k, r)}) = n_{(k, r)}$ under standard Lean axioms.

## Main declarations

- **Vertex walk-count recurrences $P_{(k, r)}$**: `nbtWalkCountMatrix_apply_swap`,
  `nbtWalkCountMatrix_transpose`, `isLoopless_nbtWalkCountMatrix_two`,
  `isLoopless_nbtWalkCountMatrix_two_zero`, `isLoopless_nbtWalkCountMatrix_two_one`,
  `isLoopless_nbtWalkCountMatrix_two_two`, `isLoopless_nbtWalkCountMatrix_two_sub_one`,
  `isLoopless_nbtWalkCountMatrix_two_sub_two`, `isLoopless_nbtWalkCountMatrix_two_of_ne`,
  `isLoopless_nbtWalkCountMatrix_two_of_three_le_val`, `isLoopless_nbtWalkCountMatrix_ge_three`.
- **Lemma 1 ($r_k$ recurrence)**: `weightedNBTWalkMatrix_zero`, `weightedNBTWalkMatrix_one`,
  `weightedNBTWalkMatrix_two`, `weightedNBTWalkMatrix_ge_three`.
- **Lemma 2 ($Q_{(k, r)}$ recurrence) and Corollary 1 ($(B_\alpha)^k$)**:
  `prependedNBTWalkCountMatrix_ge_one`, `pow_complexNonBacktrackingMatrix_zero`,
  `pow_complexNonBacktrackingMatrix_eq_sum`.
- **Section 3.1 trace identities**: `trace_prependedNBTWalkCountMatrix`,
  `trace_complexNonBacktrackingMatrix_pow`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v1`, `main.tex`
  (Section 2.2, Lemma 1, Eq. (5), Lemma 2, and Corollary 1, lines 284–391; trace identity on
  lines 471–473).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix

/-! ### 0. Internal Walk, Dart, and Matrix-Map Helpers -/

section Helpers
variable {V : Type*}

private def tailIsReduced {H : SimpleGraph V} {u : V} : ∀ {x : V}, H.Walk x u → Prop
  | _, .nil => False
  | _, .cons _ q => q.IsReduced

private lemma tailIsReduced_cons {H : SimpleGraph V} {x y u : V}
    (h : H.Adj x y) (q : H.Walk y u) : tailIsReduced (.cons h q) ↔ q.IsReduced := .rfl

private lemma tailIsReduced_of_isReduced_cons {H : SimpleGraph V} {x y u : V}
    (h : H.Adj x y) (q : H.Walk y u) (hr : (SimpleGraph.Walk.cons h q).IsReduced) :
    tailIsReduced (.cons h q) := by
  cases q with
  | nil => simp [tailIsReduced]
  | cons _ _ => exact ((SimpleGraph.Walk.isReduced_cons_cons_iff _ _ _).mp hr).2

private lemma walk_cons_eq_cons_snd {H : SimpleGraph V} {u x₁ x₂ v : V}
    {h₁ : H.Adj u x₁} {h₂ : H.Adj u x₂} {p₁ : H.Walk x₁ v} {p₂ : H.Walk x₂ v}
    (heq : SimpleGraph.Walk.cons h₁ p₁ = SimpleGraph.Walk.cons h₂ p₂) :
    x₁ = x₂ ∧ HEq p₁ p₂ := by
  cases heq; exact ⟨rfl, HEq.rfl⟩

private lemma walk_exists_cons_of_length_eq_succ {H : SimpleGraph V} {u v : V} {m : ℕ}
    (W : H.Walk u v) (hW : W.length = m + 1) :
    ∃ (w : V) (h : H.Adj u w) (W' : H.Walk w v), W = .cons h W' ∧ W'.length = m := by
  cases W with
  | nil => simp at hW
  | cons h W' => exact ⟨_, h, W', rfl, by simp at hW; omega⟩

private lemma isReduced_copy {H : SimpleGraph V} {u v u' v' : V} (p : H.Walk u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).IsReduced ↔ p.IsReduced := by
  subst hu hv; rfl

private lemma walkRotation_copy (G : Digraph V) (R : ℕ) {u v u' v' : V}
    (p : G.toSimpleGraphInclusive.Walk u v) (hu : u = u') (hv : v = v') :
    walkRotation G R (p.copy hu hv) = walkRotation G R p := by
  subst hu hv; rfl

private lemma sigma_walk_copy_eq {H : SimpleGraph V} {u u' : V} (C : H.Walk u u) (hu : u = u') :
    (⟨u', C.copy hu hu⟩ : Σ x, H.Walk x x) = ⟨u, C⟩ := by
  subst hu; rfl

private lemma dart_ext_of_fst_snd {H : SimpleGraph V} {h₁ h₂ : H.Dart}
    (hf : h₁.fst = h₂.fst) (hs : h₁.snd = h₂.snd) : h₁ = h₂ := by
  ext <;> simp [hf, hs]

private lemma dart_snd_eq_of_darts_getLast?_eq_some {H : SimpleGraph V} {u v : V}
    (W : H.Walk u v) {e : H.Dart} (he : W.darts.getLast? = some e) : e.snd = v := by
  induction W with
  | nil => simp at he
  | @cons u w v h p ih =>
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil,
        List.getLast?_singleton, Option.some.injEq] at he
      subst he; rfl
    | cons h' p' =>
      have hp_ne : (SimpleGraph.Walk.cons h' p').darts ≠ [] := by simp [SimpleGraph.Walk.darts_cons]
      rw [SimpleGraph.Walk.darts_cons, List.getLast?_cons_of_ne_nil hp_ne] at he
      exact ih he

private lemma darts_eq_of_heq {H : SimpleGraph V} {u₁ u₂ : V}
    {W₁ : H.Walk u₁ u₁} {W₂ : H.Walk u₂ u₂} (hu : u₁ = u₂) (hW : HEq W₁ W₂) :
    W₁.darts = W₂.darts := by
  cases hu; cases eq_of_heq hW; rfl

private lemma matrix_map_add {m n : Type*} (M N : Matrix m n ℤ) :
    (M + N).map (Int.castRingHom ℂ) =
      M.map (Int.castRingHom ℂ) + N.map (Int.castRingHom ℂ) :=
  Matrix.map_add _ (map_add _) M N

private lemma matrix_map_sub {m n : Type*} (M N : Matrix m n ℤ) :
    (M - N).map (Int.castRingHom ℂ) =
      M.map (Int.castRingHom ℂ) - N.map (Int.castRingHom ℂ) :=
  Matrix.map_sub _ (map_sub _) M N

private lemma matrix_map_zero {m n : Type*} :
    (0 : Matrix m n ℤ).map (Int.castRingHom ℂ) = 0 :=
  Matrix.map_zero _ (map_zero _)

private lemma matrix_map_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map (Int.castRingHom ℂ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

end Helpers

/-! ### 1. Vertex Walk-Count Recurrences $P_{(2, r)}$ and $P_{(k, r)}$ -/

section VertexWalkCounts
variable {V : Type*} [Fintype V]

/-- Reversing walks flips modular rotation and transposes entries:
$P_{(k, r)}(u, v) = P_{(k, -r)}(v, u)$. -/
theorem nbtWalkCountMatrix_apply_swap (G : Digraph V) (R k : ℕ) (r : ZMod R) (u v : V) :
    nbtWalkCountMatrix G R k r u v = nbtWalkCountMatrix G R k (-r) v u := by
  classical
  rw [nbtWalkCountMatrix_apply, nbtWalkCountMatrix_apply]
  congr 1
  refine Finset.card_bij (fun W _ ↦ W.reverse) (fun W hW ↦ ?_)
    (fun W₁ _ W₂ _ h ↦ SimpleGraph.Walk.reverse_injective h) (fun W' hW' ↦ ?_)
  · simp only [mem_filter, mem_walkFinsetOfLength] at hW ⊢
    exact ⟨by simp [hW.1], (SimpleGraph.Walk.isReduced_reverse_iff _).mpr hW.2.1,
      by simp [hW.2.2]⟩
  · simp only [mem_filter, mem_walkFinsetOfLength] at hW'
    refine ⟨W'.reverse, mem_filter.mpr ⟨mem_walkFinsetOfLength.mpr (by simp [hW'.1]),
      (SimpleGraph.Walk.isReduced_reverse_iff _).mpr hW'.2.1, by simp [hW'.2.2]⟩, by simp⟩

/-- Transpose identity $P_{(k, r)}^\top = P_{(k, -r)}$. -/
theorem nbtWalkCountMatrix_transpose (G : Digraph V) (R k : ℕ) (r : ZMod R) :
    (nbtWalkCountMatrix G R k r)ᵀ = nbtWalkCountMatrix G R k (-r) := by
  ext u v; simp [Matrix.transpose_apply, nbtWalkCountMatrix_apply_swap G R k r v u]

private lemma stepSum_apply {G : Digraph V} (hG : G.IsLoopless)
    [DecidableRel G.toSimpleGraphInclusive.Adj] (R : ℕ) (M : ZMod R → Matrix V V ℤ)
    (r : ZMod R) (u v : V) :
    (M r * biAdjMatrix G ℤ + M (r - 1) * strictOutAdjMatrix G ℤ +
      M (r + 1) * strictInAdjMatrix G ℤ) u v =
      ∑ y ∈ G.toSimpleGraphInclusive.neighborFinset v,
        M (r - (stepRotation G y v : ZMod R)) u y := by
  classical
  let H := G.toSimpleGraphInclusive
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  have hsub : (∑ y : V, (M r u y * biAdjMatrix G ℤ y v +
      M (r - 1) u y * strictOutAdjMatrix G ℤ y v +
      M (r + 1) u y * strictInAdjMatrix G ℤ y v)) =
      ∑ y ∈ H.neighborFinset v, (M r u y * biAdjMatrix G ℤ y v +
        M (r - 1) u y * strictOutAdjMatrix G ℤ y v +
        M (r + 1) u y * strictInAdjMatrix G ℤ y v) := by
    refine (Finset.sum_subset (Finset.subset_univ (H.neighborFinset v)) fun y _ hy ↦ ?_).symm
    have hna : ¬ H.Adj y v := fun hadj ↦ hy ((SimpleGraph.mem_neighborFinset H v y).mpr hadj.symm)
    have hnb : ¬ BiAdj G y v := fun h ↦ hna (h.toSimpleGraphInclusive_adj hG)
    have hno : ¬ StrictOutAdj G y v := fun h ↦ hna h.toSimpleGraphInclusive_adj
    have hni : ¬ StrictInAdj G y v := fun h ↦ hna h.toSimpleGraphInclusive_adj
    simp [biAdjMatrix_apply, strictOutAdjMatrix_apply, strictInAdjMatrix_apply, hnb, hno, hni]
  rw [hsub]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hadj : H.Adj y v := ((SimpleGraph.mem_neighborFinset H v y).mp hy).symm
  simp only [biAdjMatrix_apply, strictOutAdjMatrix_apply, strictInAdjMatrix_apply]
  rcases (isLoopless_toSimpleGraphInclusive_adj_iff hG y v).mp hadj with hout | hin | hbi
  · simp [hout, hout.not_biAdj, hout.not_strictInAdj]
  · simp [hin, hin.not_biAdj, hin.not_strictOutAdj, sub_eq_add_neg]
  · simp [hbi, hbi.not_strictOutAdj, hbi.not_strictInAdj]

private lemma stepSum_nbtWalkCountMatrix_eq_add {G : Digraph V} (hG : G.IsLoopless) (R m : ℕ)
    (r : ZMod R) (u v : V)
    [DecidablePred fun W : G.toSimpleGraphInclusive.Walk v u ↦
      ¬ W.IsReduced ∧ tailIsReduced W ∧ walkRotation G R W = -r] :
    (nbtWalkCountMatrix G R m r * biAdjMatrix G ℤ +
      nbtWalkCountMatrix G R m (r - 1) * strictOutAdjMatrix G ℤ +
      nbtWalkCountMatrix G R m (r + 1) * strictInAdjMatrix G ℤ) u v =
      nbtWalkCountMatrix G R (m + 1) r u v +
        (#((walkFinsetOfLength G.toSimpleGraphInclusive (m + 1) v u).filter fun W ↦
          ¬ W.IsReduced ∧ tailIsReduced W ∧ walkRotation G R W = -r) : ℤ) := by
  classical
  let H := G.toSimpleGraphInclusive
  rw [stepSum_apply hG R (nbtWalkCountMatrix G R m) r u v]
  have hsum : (∑ y ∈ H.neighborFinset v,
      nbtWalkCountMatrix G R m (r - (stepRotation G y v : ZMod R)) u y) =
      (#((H.neighborFinset v).sigma fun y ↦
        (walkFinsetOfLength H m y u).filter fun Q ↦
          Q.IsReduced ∧ (stepRotation G v y : ZMod R) + walkRotation G R Q = -r) : ℤ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [nbtWalkCountMatrix_apply_swap, nbtWalkCountMatrix_apply]
    congr 2; ext Q
    have hrot : -(r - (stepRotation G y v : ZMod R)) = -r - (stepRotation G v y : ZMod R) := by
      rw [stepRotation_swap G v y]; push_cast; ring
    simp only [mem_filter, mem_walkFinsetOfLength, hrot, eq_sub_iff_add_eq']
  let S := (walkFinsetOfLength H (m + 1) v u).filter fun W ↦
    tailIsReduced W ∧ walkRotation G R W = -r
  have hbij : #((H.neighborFinset v).sigma fun y ↦
      (walkFinsetOfLength H m y u).filter fun Q ↦
        Q.IsReduced ∧ (stepRotation G v y : ZMod R) + walkRotation G R Q = -r) = #S := by
    refine Finset.card_bij (fun ⟨y, Q⟩ hy ↦
      SimpleGraph.Walk.cons ((SimpleGraph.mem_neighborFinset H v y).mp (mem_sigma.mp hy).1) Q)
      (fun ⟨y, Q⟩ hy ↦ ?_) (fun ⟨y₁, Q₁⟩ _ ⟨y₂, Q₂⟩ _ heq ↦ ?_) (fun W hW ↦ ?_)
    · obtain ⟨_, hQ⟩ := mem_sigma.mp hy
      simp only [mem_filter, mem_walkFinsetOfLength] at hQ
      exact mem_filter.mpr ⟨mem_walkFinsetOfLength.mpr (by simp [hQ.1]),
        hQ.2.1, by simp [hQ.2.2]⟩
    · obtain ⟨hy_eq, hQ_heq⟩ := walk_cons_eq_cons_snd heq
      subst hy_eq; cases eq_of_heq hQ_heq; rfl
    · simp only [S, mem_filter, mem_walkFinsetOfLength] at hW
      rcases W with _ | ⟨hadj, Q⟩
      · simp at hW
      · refine ⟨⟨_, Q⟩, mem_sigma.mpr ⟨(SimpleGraph.mem_neighborFinset H v _).mpr hadj,
          mem_filter.mpr ⟨mem_walkFinsetOfLength.mpr (by simpa using hW.1), hW.2.1,
            by simpa using hW.2.2⟩⟩, rfl⟩
  have hsplit := (Finset.card_filter_add_card_filter_not (s := S)
    (p := fun W : H.Walk v u ↦ W.IsReduced)).symm
  have hgood : nbtWalkCountMatrix G R (m + 1) r u v =
      (#(S.filter fun W : H.Walk v u ↦ W.IsReduced) : ℤ) := by
    rw [nbtWalkCountMatrix_apply_swap, nbtWalkCountMatrix_apply]
    congr 2; ext W
    simp only [S, mem_filter, mem_walkFinsetOfLength]
    constructor
    · rintro ⟨hlen, hred, hrot⟩
      rcases W with _ | ⟨hadj, Q⟩
      · simp at hlen
      · exact ⟨⟨hlen, tailIsReduced_of_isReduced_cons hadj Q hred, hrot⟩, hred⟩
    · rintro ⟨⟨hlen, _, hrot⟩, hred⟩
      exact ⟨hlen, hred, hrot⟩
  have hbad : S.filter (fun W ↦ ¬ W.IsReduced) =
      (walkFinsetOfLength H (m + 1) v u).filter fun W ↦
        ¬ W.IsReduced ∧ tailIsReduced W ∧ walkRotation G R W = -r := by
    ext W; simp only [S, mem_filter]; tauto
  rw [hsum, hbij, hsplit, Nat.cast_add, ← hgood]
  congr 2; rw [← hbad]

/-- Universal length-`2` walk-count recurrence $P_{(2, r)}$ on any loopless digraph (`R : ℕ`). -/
theorem isLoopless_nbtWalkCountMatrix_two {G : Digraph V} (hG : G.IsLoopless) (R : ℕ)
    (r : ZMod R) :
    nbtWalkCountMatrix G R 2 r =
      nbtWalkCountMatrix G R 1 r * biAdjMatrix G ℤ +
        nbtWalkCountMatrix G R 1 (r - 1) * strictOutAdjMatrix G ℤ +
        nbtWalkCountMatrix G R 1 (r + 1) * strictInAdjMatrix G ℤ -
        if r = 0 then mixedDegreeMatrix G ℤ else 0 := by
  classical
  let H := G.toSimpleGraphInclusive
  ext u v
  rw [Matrix.sub_apply, stepSum_nbtWalkCountMatrix_eq_add hG R 1 r u v]
  suffices hbad : (#((walkFinsetOfLength H 2 v u).filter fun W ↦
      ¬ W.IsReduced ∧ tailIsReduced W ∧ walkRotation G R W = -r) : ℤ) =
      (if r = 0 then mixedDegreeMatrix G ℤ else 0) u v by
    rw [hbad]; ring
  by_cases hcond : u = v ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := hcond
    simp only [↓reduceIte, mixedDegreeMatrix_apply_self, isLoopless_mixedDegree_eq hG,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    refine Finset.card_bij (fun W _ ↦ W.getVert 1) (fun W hW ↦ ?_)
      (fun W₁ hW₁ W₂ hW₂ heq ↦ ?_) (fun y hy ↦ ?_)
    · simp only [mem_filter, mem_walkFinsetOfLength] at hW
      exact (SimpleGraph.mem_neighborFinset H u _).mpr
        (by simpa using W.adj_getVert_succ (i := 0) (by omega))
    · simp only [mem_filter, mem_walkFinsetOfLength] at hW₁ hW₂
      rcases W₁ with _ | ⟨h₁, _ | ⟨h₁', _ | ⟨_, _⟩⟩⟩
      · simp at hW₁
      · simp at hW₁
      · rcases W₂ with _ | ⟨h₂, _ | ⟨h₂', _ | ⟨_, _⟩⟩⟩
        · simp at hW₂
        · simp at hW₂
        · dsimp at heq; subst heq; rfl
        · simp at hW₂
      · simp at hW₁
    · have hadj : H.Adj u y := (SimpleGraph.mem_neighborFinset H u y).mp hy
      refine ⟨.cons hadj (.cons hadj.symm .nil), mem_filter.mpr ⟨mem_walkFinsetOfLength.mpr rfl,
        ?_, by simp [tailIsReduced], ?_⟩, rfl⟩
      · rw [SimpleGraph.Walk.isReduced_cons_cons_iff]; exact fun ⟨hne, _⟩ ↦ hne rfl
      · simp [stepRotation_swap G y u]
  · have hemp : (walkFinsetOfLength H 2 v u).filter (fun W ↦
        ¬ W.IsReduced ∧ tailIsReduced W ∧ walkRotation G R W = -r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro W hW ⟨hnred, htail, hrot⟩
      rw [mem_walkFinsetOfLength] at hW
      rcases W with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨_, _⟩⟩⟩
      · simp at hW
      · simp at hW
      · rw [SimpleGraph.Walk.isReduced_cons_cons_iff] at hnred
        have hvu : v = u := by_contra fun hne ↦ hnred ⟨hne, htail⟩
        subst hvu
        have h0 : (-r : ZMod R) = 0 := by
          simpa [stepRotation_swap G _ v] using hrot.symm
        exact hcond ⟨rfl, neg_eq_zero.mp h0⟩
      · simp at hW
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    split_ifs with hr
    · subst hr
      have huv : u ≠ v := fun h ↦ hcond ⟨h, rfl⟩
      simp [mixedDegreeMatrix_apply, huv]
    · rfl

private lemma zmod_cast_sub_one_eq {R : ℕ} (hR : 1 ≤ R) :
    ((R - 1 : ℕ) : ZMod R) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have hc : ((R - 1 + 1 : ℕ) : ZMod R) = (R : ZMod R) := congrArg Nat.cast (Nat.sub_add_cancel hR)
  simpa using hc

private lemma zmod_cast_sub_two_eq {R : ℕ} (hR : 2 ≤ R) :
    ((R - 2 : ℕ) : ZMod R) = -2 := by
  apply eq_neg_of_add_eq_zero_left
  have hc : ((R - 2 + 2 : ℕ) : ZMod R) = (R : ZMod R) := congrArg Nat.cast (Nat.sub_add_cancel hR)
  simpa using hc

private lemma zmod_int_ne_zero {R : ℕ} (z : ℤ) (hz0 : z ≠ 0) (hzlo : -(R : ℤ) < z)
    (hzhi : z < R) : (z : ZMod R) ≠ 0 := by
  have : NeZero R := ⟨by omega⟩
  intro h
  have hdvd : (R : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z R).mp h
  rcases le_or_gt 0 z with hz | hz
  · have := Int.le_of_dvd (by omega) hdvd; omega
  · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvd); omega

private lemma nbtWalkCountMatrix_one_int_eq_zero {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (z : ℤ) (hzne : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) (hzR : -(R : ℤ) + 1 < z ∧ z + 1 < R) :
    nbtWalkCountMatrix G R 1 (z : ZMod R) = 0 :=
  isLoopless_nbtWalkCountMatrix_one_of_ne hG R
    (zmod_int_ne_zero (R := R) z hzne.1 (by omega) (by omega))
    (fun h ↦ zmod_int_ne_zero (R := R) (z - 1) (sub_ne_zero.mpr hzne.2.1) (by omega) (by omega)
      (by push_cast; simp [h]))
    (fun h ↦ zmod_int_ne_zero (R := R) (z + 1)
      (fun h0 ↦ hzne.2.2 (eq_neg_of_add_eq_zero_left h0)) (by omega) (by omega)
      (by push_cast; simp [h]))

/-- Specialization $P_{(2, 0)} = P_{(1, 0)}\overleftrightarrow{A} + P_{(1, R-1)}\overrightarrow{A}
+ P_{(1, 1)}\overleftarrow{A} - D$ for `1 ≤ R`. -/
theorem isLoopless_nbtWalkCountMatrix_two_zero {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (hR : 1 ≤ R) :
    nbtWalkCountMatrix G R 2 0 =
      nbtWalkCountMatrix G R 1 0 * biAdjMatrix G ℤ +
        nbtWalkCountMatrix G R 1 (R - 1 : ℕ) * strictOutAdjMatrix G ℤ +
        nbtWalkCountMatrix G R 1 1 * strictInAdjMatrix G ℤ - mixedDegreeMatrix G ℤ := by
  rw [isLoopless_nbtWalkCountMatrix_two hG R 0, zmod_cast_sub_one_eq hR]
  simp

/-- Specialization $P_{(2, 1)} = P_{(1, 0)}\overrightarrow{A} + P_{(1, 1)}\overleftrightarrow{A}$
for `4 ≤ R`. -/
theorem isLoopless_nbtWalkCountMatrix_two_one {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (hR : 4 ≤ R) :
    nbtWalkCountMatrix G R 2 1 =
      nbtWalkCountMatrix G R 1 0 * strictOutAdjMatrix G ℤ +
        nbtWalkCountMatrix G R 1 1 * biAdjMatrix G ℤ := by
  have h10 : (1 : ZMod R) ≠ 0 := by
    simpa using zmod_int_ne_zero (R := R) 1 (by omega) (by omega) (by omega)
  have hz2 : nbtWalkCountMatrix G R 1 (1 + 1) = 0 := by
    simpa [show (1 + 1 : ZMod R) = ((2 : ℤ) : ZMod R) by norm_num] using
      nbtWalkCountMatrix_one_int_eq_zero hG (R := R) 2 (by omega) (by omega)
  rw [isLoopless_nbtWalkCountMatrix_two hG R 1, hz2]
  simp [h10, add_comm]

/-- Specialization $P_{(2, 2)} = P_{(1, 1)}\overrightarrow{A}$ for `5 ≤ R`. -/
theorem isLoopless_nbtWalkCountMatrix_two_two {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (hR : 5 ≤ R) :
    nbtWalkCountMatrix G R 2 2 = nbtWalkCountMatrix G R 1 1 * strictOutAdjMatrix G ℤ := by
  have h20 : (2 : ZMod R) ≠ 0 := by
    simpa using zmod_int_ne_zero (R := R) 2 (by omega) (by omega) (by omega)
  have hz2 : nbtWalkCountMatrix G R 1 2 = 0 := by
    simpa using nbtWalkCountMatrix_one_int_eq_zero hG (R := R) 2 (by omega) (by omega)
  have hz3 : nbtWalkCountMatrix G R 1 (2 + 1) = 0 := by
    simpa [show (2 + 1 : ZMod R) = ((3 : ℤ) : ZMod R) by norm_num] using
      nbtWalkCountMatrix_one_int_eq_zero hG (R := R) 3 (by omega) (by omega)
  rw [isLoopless_nbtWalkCountMatrix_two hG R 2, hz2, hz3]
  simp [h20, show (2 - 1 : ZMod R) = 1 by ring]

/-- Specialization $P_{(2, R-1)} = P_{(1, 0)}\overleftarrow{A} +
P_{(1, R-1)}\overleftrightarrow{A}$ for `4 ≤ R`. -/
theorem isLoopless_nbtWalkCountMatrix_two_sub_one {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (hR : 4 ≤ R) :
    nbtWalkCountMatrix G R 2 (R - 1 : ℕ) =
      nbtWalkCountMatrix G R 1 0 * strictInAdjMatrix G ℤ +
        nbtWalkCountMatrix G R 1 (R - 1 : ℕ) * biAdjMatrix G ℤ := by
  have hm10 : (-1 : ZMod R) ≠ 0 := by
    simpa using zmod_int_ne_zero (R := R) (-1) (by omega) (by omega) (by omega)
  have hzero : nbtWalkCountMatrix G R 1 (-1 - 1) = 0 := by
    simpa [show (-1 - 1 : ZMod R) = ((-2 : ℤ) : ZMod R) by norm_num] using
      nbtWalkCountMatrix_one_int_eq_zero hG (R := R) (-2) (by omega) (by omega)
  rw [zmod_cast_sub_one_eq (by omega), isLoopless_nbtWalkCountMatrix_two hG R (-1), hzero]
  simp [hm10, add_comm]

/-- Specialization $P_{(2, R-2)} = P_{(1, R-1)}\overleftarrow{A}$ for `5 ≤ R`. -/
theorem isLoopless_nbtWalkCountMatrix_two_sub_two {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (hR : 5 ≤ R) :
    nbtWalkCountMatrix G R 2 (R - 2 : ℕ) =
      nbtWalkCountMatrix G R 1 (R - 1 : ℕ) * strictInAdjMatrix G ℤ := by
  have hm20 : (-2 : ZMod R) ≠ 0 := by
    simpa using zmod_int_ne_zero (R := R) (-2) (by omega) (by omega) (by omega)
  have hzm2 : nbtWalkCountMatrix G R 1 (-2) = 0 := by
    simpa using nbtWalkCountMatrix_one_int_eq_zero hG (R := R) (-2) (by omega) (by omega)
  have hzm3 : nbtWalkCountMatrix G R 1 (-2 - 1) = 0 := by
    simpa [show (-2 - 1 : ZMod R) = ((-3 : ℤ) : ZMod R) by norm_num] using
      nbtWalkCountMatrix_one_int_eq_zero hG (R := R) (-3) (by omega) (by omega)
  rw [zmod_cast_sub_two_eq (by omega), zmod_cast_sub_one_eq (by omega),
    isLoopless_nbtWalkCountMatrix_two hG R (-2), hzm2, hzm3]
  simp [hm20, show (-2 + 1 : ZMod R) = -1 by ring]

/-- Vanishing $P_{(2, r)} = 0$ for `r ∉ {0, 1, 2, -1, -2}` in `ZMod R`. -/
theorem isLoopless_nbtWalkCountMatrix_two_of_ne {G : Digraph V} (hG : G.IsLoopless) (R : ℕ)
    {r : ZMod R} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr2 : r ≠ 2) (hrm1 : r ≠ -1) (hrm2 : r ≠ -2) :
    nbtWalkCountMatrix G R 2 r = 0 := by
  have hz1 := isLoopless_nbtWalkCountMatrix_one_of_ne hG R hr0 hr1 hrm1
  have hz2 := isLoopless_nbtWalkCountMatrix_one_of_ne hG R (sub_ne_zero.mpr hr1)
    (fun h ↦ hr2 (by linear_combination h)) (fun h ↦ hr0 (by linear_combination h))
  have hz3 := isLoopless_nbtWalkCountMatrix_one_of_ne hG R
    (fun h ↦ hrm1 (eq_neg_of_add_eq_zero_left h))
    (fun h ↦ hr0 (by linear_combination h)) (fun h ↦ hrm2 (by linear_combination h))
  rw [isLoopless_nbtWalkCountMatrix_two hG R r, hz1, hz2, hz3]
  simp [hr0]

/-- Vanishing $P_{(2, r)} = 0$ for `3 ≤ r.val ≤ R - 3`. -/
theorem isLoopless_nbtWalkCountMatrix_two_of_three_le_val {G : Digraph V} (hG : G.IsLoopless)
    {R : ℕ} {r : ZMod R} (hlo : 3 ≤ r.val) (hhi : r.val ≤ R - 3) :
    nbtWalkCountMatrix G R 2 r = 0 := by
  have hR : 6 ≤ R := by omega
  have : NeZero R := ⟨by omega⟩
  have hr0 : r ≠ 0 := fun h ↦ by subst h; simp at hlo
  have hr1 : r ≠ 1 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega)] at hv; omega
  have hr2 : r ≠ 2 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_ofNat (R := ZMod R), ZMod.val_natCast_of_lt (by omega : 2 < R)] at hv
    omega
  have hrm1 : r ≠ -1 := fun h ↦ by
    rw [← zmod_cast_sub_one_eq (by omega)] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : R - 1 < R)] at hv; omega
  have hrm2 : r ≠ -2 := fun h ↦ by
    rw [← zmod_cast_sub_two_eq (by omega)] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : R - 2 < R)] at hv; omega
  exact isLoopless_nbtWalkCountMatrix_two_of_ne hG R hr0 hr1 hr2 hrm1 hrm2

/-- Eq. (5) walk-count recurrence for $P_{(k, r)}$ when `k ≥ 3`. -/
theorem isLoopless_nbtWalkCountMatrix_ge_three [DecidableEq V] {G : Digraph V}
    (hG : G.IsLoopless) (R : ℕ) {k : ℕ} (hk : 3 ≤ k) (r : ZMod R) :
    nbtWalkCountMatrix G R k r =
      nbtWalkCountMatrix G R (k - 1) r * biAdjMatrix G ℤ +
        nbtWalkCountMatrix G R (k - 1) (r - 1) * strictOutAdjMatrix G ℤ +
        nbtWalkCountMatrix G R (k - 1) (r + 1) * strictInAdjMatrix G ℤ -
        nbtWalkCountMatrix G R (k - 2) r * (mixedDegreeMatrix G ℤ - 1) := by
  classical
  let H := G.toSimpleGraphInclusive
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hm_eq : m + 1 - 1 = m := by omega
  have hm2_eq : m + 1 - 2 = m - 1 := by omega
  rw [hm_eq, hm2_eq]
  ext u v
  rw [Matrix.sub_apply, stepSum_nbtWalkCountMatrix_eq_add hG R m r u v]
  suffices hbad : (#((walkFinsetOfLength H (m + 1) v u).filter fun W ↦
      ¬ W.IsReduced ∧ tailIsReduced W ∧ walkRotation G R W = -r) : ℤ) =
      (nbtWalkCountMatrix G R (m - 1) r * (mixedDegreeMatrix G ℤ - 1)) u v by
    rw [hbad]; ring
  have hmul : (nbtWalkCountMatrix G R (m - 1) r * (mixedDegreeMatrix G ℤ - 1)) u v =
      nbtWalkCountMatrix G R (m - 1) r u v * ((mixedDegree G v : ℤ) - 1) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v
      (fun y _ hyv ↦ by simp [mixedDegreeMatrix_apply, hyv])
      (fun hv ↦ (hv (mem_univ v)).elim)]
    simp [mixedDegreeMatrix_apply_self]
  rw [hmul, nbtWalkCountMatrix_apply_swap, nbtWalkCountMatrix_apply]
  let Prev := (walkFinsetOfLength H (m - 1) v u).filter fun Q ↦
    Q.IsReduced ∧ walkRotation G R Q = -r
  have hbij : #((walkFinsetOfLength H (m + 1) v u).filter fun W ↦
      ¬ W.IsReduced ∧ tailIsReduced W ∧ walkRotation G R W = -r) =
      #(Prev.sigma fun Q ↦ (H.neighborFinset v).erase (Q.getVert 1)) := by
    symm
    refine Finset.card_bij (fun ⟨Q, y⟩ hy ↦
      have hy_adj : H.Adj v y :=
        (SimpleGraph.mem_neighborFinset H v y).mp (Finset.mem_of_mem_erase (mem_sigma.mp hy).2)
      SimpleGraph.Walk.cons hy_adj (.cons hy_adj.symm Q))
      (fun ⟨Q, y⟩ hy ↦ ?_) (fun ⟨Q₁, y₁⟩ _ ⟨Q₂, y₂⟩ _ heq ↦ ?_) (fun W hW ↦ ?_)
    · obtain ⟨hQ, hy'⟩ := mem_sigma.mp hy
      dsimp only at hQ hy'
      simp only [Prev, mem_filter, mem_walkFinsetOfLength] at hQ
      obtain ⟨hne, hy_mem⟩ := Finset.mem_erase.mp hy'
      have hy_adj : H.Adj v y := (SimpleGraph.mem_neighborFinset H v y).mp hy_mem
      have hQ_len : 1 ≤ Q.length := by omega
      rcases Q with _ | ⟨h₃, Q'⟩
      · simp at hQ_len
      · have htail : tailIsReduced
            (SimpleGraph.Walk.cons hy_adj (.cons hy_adj.symm (.cons h₃ Q'))) := by
          rw [tailIsReduced_cons, SimpleGraph.Walk.isReduced_cons_cons_iff]
          exact ⟨by simpa using hne, hQ.2.1⟩
        refine mem_filter.mpr ⟨mem_walkFinsetOfLength.mpr (by simp [hQ.1]; omega), ?_, htail, ?_⟩
        · rw [SimpleGraph.Walk.isReduced_cons_cons_iff]; exact fun ⟨hvv, _⟩ ↦ hvv rfl
        · simp [stepRotation_swap G y v, hQ.2.2]
    · obtain ⟨hy_eq, hq_heq⟩ := walk_cons_eq_cons_snd heq
      subst hy_eq
      obtain ⟨_, hQ_heq⟩ := walk_cons_eq_cons_snd (eq_of_heq hq_heq)
      cases eq_of_heq hQ_heq
      rfl
    · simp only [mem_filter, mem_walkFinsetOfLength] at hW
      obtain ⟨hW_len, hnred, htail, hrot⟩ := hW
      rcases W with _ | ⟨h₁, _ | ⟨h₂, Q⟩⟩
      · simp at hW_len
      · simp at hW_len; omega
      · rw [tailIsReduced_cons] at htail
        rw [SimpleGraph.Walk.isReduced_cons_cons_iff] at hnred
        have hvx : v = _ := by_contra fun hne ↦ hnred ⟨hne, htail⟩
        cases hvx
        have hQ_len : Q.length = m - 1 := by simp at hW_len; omega
        have hQ_pos : 1 ≤ Q.length := by omega
        rcases Q with _ | ⟨h₃, Q'⟩
        · simp at hQ_pos
        · rw [SimpleGraph.Walk.isReduced_cons_cons_iff] at htail
          have hy_mem : _ ∈
              (H.neighborFinset v).erase ((SimpleGraph.Walk.cons h₃ Q').getVert 1) :=
            Finset.mem_erase.mpr ⟨by simpa using htail.1,
              (SimpleGraph.mem_neighborFinset H v _).mpr h₁⟩
          have hQ_rot : walkRotation G R (.cons h₃ Q') = -r := by
            simpa [stepRotation_swap G _ v] using hrot
          exact ⟨⟨.cons h₃ Q', _⟩, mem_sigma.mpr ⟨mem_filter.mpr
            ⟨mem_walkFinsetOfLength.mpr hQ_len, htail.2, hQ_rot⟩, hy_mem⟩, rfl⟩
  rw [hbij, Finset.card_sigma, Nat.cast_sum]
  by_cases hne : Prev.Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hne
    have hQ₀_len : (Q₀.getVert 1) ∈ H.neighborFinset v := by
      have hl := mem_walkFinsetOfLength.mp (mem_filter.mp hQ₀).1
      exact (SimpleGraph.mem_neighborFinset H v _).mpr
        (by simpa using Q₀.adj_getVert_succ (i := 0) (by omega))
    have hdeg_pos : 1 ≤ mixedDegree G v := by
      rw [isLoopless_mixedDegree_eq hG, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, hQ₀_len⟩
    have hcard_erase : ∀ Q ∈ Prev,
        (#((H.neighborFinset v).erase (Q.getVert 1)) : ℤ) = (mixedDegree G v : ℤ) - 1 := by
      intro Q hQ
      have hl := mem_walkFinsetOfLength.mp (mem_filter.mp hQ).1
      have hmem : Q.getVert 1 ∈ H.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset H v _).mpr
          (by simpa using Q.adj_getVert_succ (i := 0) (by omega))
      rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree,
        ← isLoopless_mixedDegree_eq hG, Nat.cast_sub hdeg_pos, Nat.cast_one]
    calc (∑ Q ∈ Prev, (#((H.neighborFinset v).erase (Q.getVert 1)) : ℤ))
        = ∑ _ ∈ Prev, ((mixedDegree G v : ℤ) - 1) := Finset.sum_congr rfl hcard_erase
      _ = (#Prev : ℤ) * ((mixedDegree G v : ℤ) - 1) := by simp; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change (∑ Q ∈ Prev, (#((H.neighborFinset v).erase (Q.getVert 1)) : ℤ)) =
      (#Prev : ℤ) * ((mixedDegree G v : ℤ) - 1)
    rw [hne, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]

end VertexWalkCounts

/-! ### 2. Modular Sum Shifts, Lemma 1 ($r_k$), Lemma 2 ($Q_{(k, r)}$), and Corollary 1 -/

section WeightedSumsAndRecurrences
variable {V : Type*}

private lemma sum_zmod_pow_smul_sub_one {R : ℕ} [NeZero R] {α : ℂ} (hα : ‖α‖ = 1)
    (hR : α ^ R = 1) {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : ZMod R → E) :
    (∑ r : ZMod R, α ^ r.val • f (r - 1)) = α • ∑ r : ZMod R, α ^ r.val • f r := by
  rw [Finset.smul_sum]
  exact (Fintype.sum_equiv (Equiv.addRight (1 : ZMod R))
    (fun r ↦ α ^ (r + 1).val • f (r + 1 - 1)) (fun r ↦ α ^ r.val • f (r - 1))
    (fun _ ↦ rfl)).symm.trans (Finset.sum_congr rfl fun r _ ↦ by
      simp only [add_sub_cancel_right, pow_zmod_val_add_one hα hR r, mul_smul])

private lemma sum_zmod_pow_smul_add_one {R : ℕ} [NeZero R] {α : ℂ} (hα : ‖α‖ = 1)
    (hR : α ^ R = 1) {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : ZMod R → E) :
    (∑ r : ZMod R, α ^ r.val • f (r + 1)) = star α • ∑ r : ZMod R, α ^ r.val • f r := by
  rw [Finset.smul_sum]
  exact (Fintype.sum_equiv (Equiv.subRight (1 : ZMod R))
    (fun r ↦ α ^ (r - 1).val • f (r - 1 + 1)) (fun r ↦ α ^ r.val • f (r + 1))
    (fun _ ↦ rfl)).symm.trans (Finset.sum_congr rfl fun r _ ↦ by
      simp only [sub_add_cancel, pow_zmod_val_sub_one hα hR r, mul_smul])

private lemma sum_zmod_pow_smul_ite_eq {R : ℕ} [NeZero R] (α : ℂ) {E : Type*} [AddCommMonoid E]
    [Module ℂ E] (c : ZMod R) (x : E) :
    (∑ r : ZMod R, α ^ r.val • (if c = r then x else 0)) = α ^ c.val • x := by
  classical
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma weighted_sum_mul_right {I : Type*} [Fintype I] {R : ℕ} [NeZero R] (α : ℂ)
    (F : ZMod R → Matrix I I ℂ) (B : Matrix I I ℂ) :
    (∑ r : ZMod R, α ^ r.val • (F r * B)) = (∑ r : ZMod R, α ^ r.val • F r) * B := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ (Matrix.smul_mul _ _ _).symm

private lemma weighted_sum_sub_mul_right {I : Type*} [Fintype I] {R : ℕ} [NeZero R]
    {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (F : ZMod R → Matrix I I ℂ) (B : Matrix I I ℂ) :
    (∑ r : ZMod R, α ^ r.val • (F (r - 1) * B)) =
      (∑ r : ZMod R, α ^ r.val • F r) * (α • B) := by
  rw [sum_zmod_pow_smul_sub_one hα hR (fun r ↦ F r * B), weighted_sum_mul_right,
    ← Matrix.mul_smul]

private lemma weighted_sum_add_mul_right {I : Type*} [Fintype I] {R : ℕ} [NeZero R]
    {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (F : ZMod R → Matrix I I ℂ) (B : Matrix I I ℂ) :
    (∑ r : ZMod R, α ^ r.val • (F (r + 1) * B)) =
      (∑ r : ZMod R, α ^ r.val • F r) * (star α • B) := by
  rw [sum_zmod_pow_smul_add_one hα hR (fun r ↦ F r * B), weighted_sum_mul_right,
    ← Matrix.mul_smul]

private lemma weighted_sum_mul_left {I : Type*} [Fintype I] {R : ℕ} [NeZero R] (α : ℂ)
    (B : Matrix I I ℂ) (F : ZMod R → Matrix I I ℂ) :
    (∑ r : ZMod R, α ^ r.val • (B * F r)) = B * ∑ r : ZMod R, α ^ r.val • F r := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ (Matrix.mul_smul _ _ _).symm

private lemma weighted_sum_sub_mul_left {I : Type*} [Fintype I] {R : ℕ} [NeZero R]
    {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (B : Matrix I I ℂ) (F : ZMod R → Matrix I I ℂ) :
    (∑ r : ZMod R, α ^ r.val • (B * F (r - 1))) =
      (α • B) * ∑ r : ZMod R, α ^ r.val • F r := by
  rw [sum_zmod_pow_smul_sub_one hα hR (fun r ↦ B * F r), weighted_sum_mul_left,
    ← Matrix.smul_mul]

private lemma weighted_sum_add_mul_left {I : Type*} [Fintype I] {R : ℕ} [NeZero R]
    {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (B : Matrix I I ℂ) (F : ZMod R → Matrix I I ℂ) :
    (∑ r : ZMod R, α ^ r.val • (B * F (r + 1))) =
      (star α • B) * ∑ r : ZMod R, α ^ r.val • F r := by
  rw [sum_zmod_pow_smul_add_one hα hR (fun r ↦ B * F r), weighted_sum_mul_left,
    ← Matrix.smul_mul]

private lemma map_int_weighted_stepSum [Fintype V] (G : Digraph V) (R : ℕ) [NeZero R]
    {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (M : ZMod R → Matrix V V ℤ) :
    (∑ r : ZMod R, α ^ r.val •
      (M r * biAdjMatrix G ℤ + M (r - 1) * strictOutAdjMatrix G ℤ +
        M (r + 1) * strictInAdjMatrix G ℤ).map (Int.castRingHom ℂ)) =
      (∑ r : ZMod R, α ^ r.val • (M r).map (Int.castRingHom ℂ)) * hermitianAdjMatrix G α := by
  simp only [matrix_map_add, Matrix.map_mul, map_biAdjMatrix, map_strictOutAdjMatrix,
    map_strictInAdjMatrix, smul_add, Finset.sum_add_distrib]
  rw [weighted_sum_mul_right α (fun r ↦ (M r).map (Int.castRingHom ℂ)) (biAdjMatrix G ℂ),
    weighted_sum_sub_mul_right hα hR (fun r ↦ (M r).map (Int.castRingHom ℂ))
      (strictOutAdjMatrix G ℂ),
    weighted_sum_add_mul_right hα hR (fun r ↦ (M r).map (Int.castRingHom ℂ))
      (strictInAdjMatrix G ℂ),
    hermitianAdjMatrix_eq_decomp]
  simp [Matrix.mul_add]

section Lemma1
variable [Fintype V]

/-- Base identity $r_0 = I$ for the rotation-weighted walk matrix. -/
theorem weightedNBTWalkMatrix_zero [DecidableEq V] (G : Digraph V) (R : ℕ) [NeZero R] (α : ℂ) :
    weightedNBTWalkMatrix G R α 0 = 1 := by
  classical
  rw [weightedNBTWalkMatrix_def]
  have hterm : ∀ r : ZMod R, (nbtWalkCountMatrix G R 0 r).map (Int.castRingHom ℂ) =
      if (0 : ZMod R) = r then (1 : Matrix V V ℂ) else 0 := by
    intro r
    by_cases hr : (0 : ZMod R) = r
    · subst hr
      rw [nbtWalkCountMatrix_zero_zero, matrix_map_one, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · rw [nbtWalkCountMatrix_zero_of_ne_zero G R (Ne.symm hr), matrix_map_zero,
        ite_eq_right_iff.mpr fun h ↦ (hr h).elim]
  simp_rw [hterm, sum_zmod_pow_smul_ite_eq, ZMod.val_zero, pow_zero, one_smul]

/-- Lemma 1, part 1: $r_1 = A_\alpha$. -/
theorem weightedNBTWalkMatrix_one {G : Digraph V} (hG : G.IsLoopless) (R : ℕ) [NeZero R]
    {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) :
    weightedNBTWalkMatrix G R α 1 = hermitianAdjMatrix G α := by
  rw [weightedNBTWalkMatrix_def, hermitianAdjMatrix_eq_decomp]
  have h1 : α ^ (1 : ZMod R).val = α := by simpa using pow_zmod_val_add_one hα hR 0
  have hm1 : α ^ (-1 : ZMod R).val = star α := by simpa using pow_zmod_val_sub_one hα hR 0
  have hterm : ∀ r : ZMod R, (nbtWalkCountMatrix G R 1 r).map (Int.castRingHom ℂ) =
      (if (0 : ZMod R) = r then biAdjMatrix G ℂ else 0) +
        (if (1 : ZMod R) = r then strictOutAdjMatrix G ℂ else 0) +
        (if (-1 : ZMod R) = r then strictInAdjMatrix G ℂ else 0) := by
    intro r
    rw [isLoopless_nbtWalkCountMatrix_one hG R r, matrix_map_add, matrix_map_add,
      apply_ite (Matrix.map · _), apply_ite (Matrix.map · _), apply_ite (Matrix.map · _),
      matrix_map_zero, map_biAdjMatrix, map_strictOutAdjMatrix, map_strictInAdjMatrix]
  simp_rw [hterm, smul_add, Finset.sum_add_distrib, sum_zmod_pow_smul_ite_eq, ZMod.val_zero,
    pow_zero, one_smul, h1, hm1]

/-- Lemma 1, part 2: $r_2 = A_\alpha^2 - D$. -/
theorem weightedNBTWalkMatrix_two [DecidableEq V] {G : Digraph V} (hG : G.IsLoopless) (R : ℕ)
    [NeZero R] {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) :
    weightedNBTWalkMatrix G R α 2 = hermitianAdjMatrix G α ^ 2 - mixedDegreeMatrix G ℂ := by
  classical
  rw [weightedNBTWalkMatrix_def]
  have hterm : ∀ r : ZMod R, (nbtWalkCountMatrix G R 2 r).map (Int.castRingHom ℂ) =
      (nbtWalkCountMatrix G R 1 r * biAdjMatrix G ℤ +
        nbtWalkCountMatrix G R 1 (r - 1) * strictOutAdjMatrix G ℤ +
        nbtWalkCountMatrix G R 1 (r + 1) * strictInAdjMatrix G ℤ).map (Int.castRingHom ℂ) -
        if (0 : ZMod R) = r then mixedDegreeMatrix G ℂ else 0 := by
    intro r
    rw [isLoopless_nbtWalkCountMatrix_two hG R r, matrix_map_sub]
    congr 1
    by_cases hr : r = 0
    · subst hr
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, map_mixedDegreeMatrix]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hr h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hr h.symm).elim, matrix_map_zero]
  simp_rw [hterm, smul_sub, Finset.sum_sub_distrib,
    map_int_weighted_stepSum G R hα hR (nbtWalkCountMatrix G R 1),
    sum_zmod_pow_smul_ite_eq, ZMod.val_zero, pow_zero, one_smul]
  rw [← weightedNBTWalkMatrix_def, weightedNBTWalkMatrix_one hG R hα hR, sq]

/-- Lemma 1, part 3: $r_k = r_{k-1} A_\alpha - r_{k-2}(D - I)$ for `k ≥ 3`. -/
theorem weightedNBTWalkMatrix_ge_three [DecidableEq V] {G : Digraph V} (hG : G.IsLoopless) (R : ℕ)
    [NeZero R] {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) {k : ℕ} (hk : 3 ≤ k) :
    weightedNBTWalkMatrix G R α k =
      weightedNBTWalkMatrix G R α (k - 1) * hermitianAdjMatrix G α -
        weightedNBTWalkMatrix G R α (k - 2) * (mixedDegreeMatrix G ℂ - 1) := by
  rw [weightedNBTWalkMatrix_def, weightedNBTWalkMatrix_def, weightedNBTWalkMatrix_def]
  have hterm : ∀ r : ZMod R, (nbtWalkCountMatrix G R k r).map (Int.castRingHom ℂ) =
      (nbtWalkCountMatrix G R (k - 1) r * biAdjMatrix G ℤ +
        nbtWalkCountMatrix G R (k - 1) (r - 1) * strictOutAdjMatrix G ℤ +
        nbtWalkCountMatrix G R (k - 1) (r + 1) * strictInAdjMatrix G ℤ).map
          (Int.castRingHom ℂ) -
        (nbtWalkCountMatrix G R (k - 2) r).map (Int.castRingHom ℂ) *
          (mixedDegreeMatrix G ℂ - 1) := by
    intro r
    rw [isLoopless_nbtWalkCountMatrix_ge_three hG R hk r, matrix_map_sub, Matrix.map_mul,
      matrix_map_sub, map_mixedDegreeMatrix, matrix_map_one]
  simp_rw [hterm, smul_sub, Finset.sum_sub_distrib,
    map_int_weighted_stepSum G R hα hR (nbtWalkCountMatrix G R (k - 1))]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ (Matrix.smul_mul _ _ _).symm

end Lemma1

section Lemma2AndCorollary1
variable [Fintype V]

omit [Fintype V] in
private lemma prependedStepSum_apply (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart]
    (R : ℕ) (M : ZMod R → Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℤ)
    (r : ZMod R) (e f : G.toSimpleGraphInclusive.Dart) :
    (biNonBacktrackingMatrix G ℤ * M r + strictOutNonBacktrackingMatrix G ℤ * M (r - 1) +
      strictInNonBacktrackingMatrix G ℤ * M (r + 1)) e f =
      ∑ h : G.toSimpleGraphInclusive.Dart,
        nonBacktrackingMatrix G.toSimpleGraphInclusive ℤ e h *
          M (r - (dartRotation G h : ZMod R)) h f := by
  classical
  simp only [Matrix.add_apply, Matrix.mul_apply, biNonBacktrackingMatrix_apply,
    strictOutNonBacktrackingMatrix_apply, strictInNonBacktrackingMatrix_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [dartRotation_def]
  rcases dart_trichotomy G h with hout | hin | hbi
  · simp [hout, hout.not_biAdj, hout.not_strictInAdj]
  · simp [hin, hin.not_biAdj, hin.not_strictOutAdj, sub_eq_add_neg]
  · simp [hbi, hbi.not_strictOutAdj, hbi.not_strictInAdj]

/-- Lemma 2: recurrence for $Q_{(k, r)}$ for all `k ≥ 1`. -/
theorem prependedNBTWalkCountMatrix_ge_one (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart]
    (R : ℕ) {k : ℕ} (hk : 1 ≤ k) (r : ZMod R) :
    prependedNBTWalkCountMatrix G R k r =
      biNonBacktrackingMatrix G ℤ * prependedNBTWalkCountMatrix G R (k - 1) r +
        strictOutNonBacktrackingMatrix G ℤ * prependedNBTWalkCountMatrix G R (k - 1) (r - 1) +
        strictInNonBacktrackingMatrix G ℤ * prependedNBTWalkCountMatrix G R (k - 1) (r + 1) := by
  classical
  let H := G.toSimpleGraphInclusive
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hmul : ∀ (M : Matrix H.Dart H.Dart ℤ) (s c : ZMod R), (s = 0 ↔ c = r) →
        M * prependedNBTWalkCountMatrix G R 0 s = if c = r then M else 0 := by
      intro M s c hsc
      by_cases hs : s = 0
      · subst hs; simp [hsc.mp rfl]
      · rw [prependedNBTWalkCountMatrix_zero_of_ne_zero G R hs, Matrix.mul_zero,
          ite_eq_right_iff.mpr fun h ↦ (hs (hsc.mpr h)).elim]
    rw [Nat.sub_self, prependedNBTWalkCountMatrix_one G R r,
      hmul _ r 0 eq_comm,
      hmul _ (r - 1) 1 (by rw [sub_eq_zero, eq_comm]),
      hmul _ (r + 1) (-1) (by rw [add_eq_zero_iff_eq_neg, eq_comm])]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm_pos : 1 ≤ m := by omega
    have hm_ne : m ≠ 0 := by omega
    rw [Nat.add_sub_cancel]
    ext e f
    rw [prependedStepSum_apply G R (prependedNBTWalkCountMatrix G R m) r e f,
      prependedNBTWalkCountMatrix_apply_of_ne_zero G R (by omega) r e f]
    have hsum_sub : (∑ h : H.Dart, nonBacktrackingMatrix H ℤ e h *
        prependedNBTWalkCountMatrix G R m (r - (dartRotation G h : ZMod R)) h f) =
        ∑ h ∈ univ.filter fun h : H.Dart ↦ e.snd = h.fst ∧ e.symm ≠ h,
          nonBacktrackingMatrix H ℤ e h *
            prependedNBTWalkCountMatrix G R m (r - (dartRotation G h : ZMod R)) h f := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun h _ hh ↦ ?_).symm
      rw [mem_filter] at hh
      have hnb : nonBacktrackingMatrix H ℤ e h = 0 := by
        rw [nonBacktrackingMatrix_apply]
        simp [show ¬ (e.snd = h.fst ∧ e.symm ≠ h) from fun hc ↦ hh ⟨mem_univ h, hc⟩]
      simp [hnb]
    have hsum : (∑ h : H.Dart, nonBacktrackingMatrix H ℤ e h *
        prependedNBTWalkCountMatrix G R m (r - (dartRotation G h : ZMod R)) h f) =
        (#((univ.filter fun h : H.Dart ↦ e.snd = h.fst ∧ e.symm ≠ h).sigma fun h ↦
          (walkFinsetOfLength H m h.snd f.snd).filter fun W' ↦
            W'.IsReduced ∧ walkRotation G R W' = r - (dartRotation G h : ZMod R) ∧
              W'.darts.getLast? = some f ∧ (SimpleGraph.Walk.cons h.adj W').IsReduced) : ℤ) := by
      rw [hsum_sub, Finset.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      obtain ⟨hsnd, hsymm⟩ := (mem_filter.mp hh).2
      rw [nonBacktrackingMatrix_apply,
        ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hsnd, hsymm⟩).elim,
        one_mul, prependedNBTWalkCountMatrix_apply_of_ne_zero G R hm_ne]
    rw [hsum]
    congr 1
    symm
    refine Finset.card_bij (fun ⟨h, W'⟩ hy ↦
      SimpleGraph.Walk.cons ((mem_filter.mp (mem_sigma.mp hy).1).2.1 ▸ h.adj) W')
      (fun ⟨h, W'⟩ hy ↦ ?_) (fun ⟨h₁, W'₁⟩ hy₁ ⟨h₂, W'₂⟩ hy₂ heq ↦ ?_) (fun W hW ↦ ?_)
    · obtain ⟨hh, hW'⟩ := mem_sigma.mp hy
      obtain ⟨hsnd, hsymm⟩ := (mem_filter.mp hh).2
      simp only [mem_filter, mem_walkFinsetOfLength] at hW'
      obtain ⟨hW'_len, _, hW'_rot, hW'_last, hcons_h⟩ := hW'
      have hadj : H.Adj e.snd h.snd := hsnd ▸ h.adj
      have hd_eq : (⟨(e.snd, h.snd), hadj⟩ : H.Dart) = h := dart_ext_of_fst_snd hsnd rfl
      have hW'_ne : W'.darts ≠ [] := fun hnil ↦ by
        have hl := congrArg List.length hnil
        rw [SimpleGraph.Walk.length_darts, List.length_nil] at hl; omega
      have hred : (SimpleGraph.Walk.cons hadj W').IsReduced := by
        rw [isReduced_cons_iff, hd_eq]
        exact (isReduced_cons_iff h.adj W').mp hcons_h
      have hrot : walkRotation G R (SimpleGraph.Walk.cons hadj W') = r := by
        rw [walkRotation_cons, hsnd, ← dartRotation_def, hW'_rot, add_sub_cancel]
      have hlast : (SimpleGraph.Walk.cons hadj W').darts.getLast? = some f := by
        rw [SimpleGraph.Walk.darts_cons, List.getLast?_cons_of_ne_nil hW'_ne]
        exact hW'_last
      have hcons_e : (SimpleGraph.Walk.cons e.adj (SimpleGraph.Walk.cons hadj W')).IsReduced := by
        rw [isReduced_cons_iff]
        refine ⟨hred, fun d hd ↦ ?_⟩
        rw [SimpleGraph.Walk.darts_cons, List.head?_cons, Option.some.injEq] at hd
        subst hd
        have he_eq : (⟨(e.fst, e.snd), e.adj⟩ : H.Dart) = e := rfl
        rw [he_eq, hd_eq]
        exact hsymm
      exact mem_filter.mpr ⟨mem_walkFinsetOfLength.mpr (by simp [hW'_len]),
        hred, hrot, hlast, hcons_e⟩
    · have hsnd₁ : e.snd = h₁.fst := (mem_filter.mp (mem_sigma.mp hy₁).1).2.1
      have hsnd₂ : e.snd = h₂.fst := (mem_filter.mp (mem_sigma.mp hy₂).1).2.1
      obtain ⟨h_snd, hp_heq⟩ := walk_cons_eq_cons_snd heq
      have hh_eq : h₁ = h₂ := dart_ext_of_fst_snd (hsnd₁.symm.trans hsnd₂) h_snd
      subst hh_eq
      cases eq_of_heq hp_heq
      rfl
    · simp only [mem_filter, mem_walkFinsetOfLength] at hW
      obtain ⟨hW_len, hW_red, hW_rot, hW_last, hcons_e⟩ := hW
      obtain ⟨w, hadj, W', rfl, hW'_len⟩ := walk_exists_cons_of_length_eq_succ W hW_len
      let h : H.Dart := ⟨(e.snd, w), hadj⟩
      have hW'_ne : W'.darts ≠ [] := fun hnil ↦ by
        have hl := congrArg List.length hnil
        rw [SimpleGraph.Walk.length_darts, List.length_nil] at hl; omega
      have hsymm : e.symm ≠ h := by
        have hcond := ((isReduced_cons_iff e.adj (.cons hadj W')).mp hcons_e).2 h
          (by simp [SimpleGraph.Walk.darts_cons, h])
        have he_eq : (⟨(e.fst, e.snd), e.adj⟩ : H.Dart) = e := rfl
        rwa [he_eq] at hcond
      have hW'_red : W'.IsReduced := ((isReduced_cons_iff hadj W').mp hW_red).1
      have hW'_rot : walkRotation G R W' = r - (dartRotation G h : ZMod R) := by
        have hr : (dartRotation G h : ZMod R) + walkRotation G R W' = r := by
          simpa [dartRotation_def, h] using hW_rot
        exact eq_sub_of_add_eq' hr
      have hW'_last : W'.darts.getLast? = some f := by
        simpa [SimpleGraph.Walk.darts_cons, List.getLast?_cons_of_ne_nil hW'_ne] using hW_last
      exact ⟨⟨h, W'⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ h, rfl, hsymm⟩,
        mem_filter.mpr ⟨mem_walkFinsetOfLength.mpr hW'_len, hW'_red, hW'_rot, hW'_last, hW_red⟩⟩,
        rfl⟩

/-- Length-`0` base case for Corollary 1: $B_\alpha^0 = \sum_{r=0}^{R-1} \alpha^r Q_{(0, r)}$. -/
theorem pow_complexNonBacktrackingMatrix_zero (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    (R : ℕ) [NeZero R] (α : ℂ) :
    complexNonBacktrackingMatrix G α ^ 0 =
      ∑ r : ZMod R, α ^ r.val • (prependedNBTWalkCountMatrix G R 0 r).map (Int.castRingHom ℂ) := by
  classical
  let D := G.toSimpleGraphInclusive.Dart
  have hterm : ∀ r : ZMod R, (prependedNBTWalkCountMatrix G R 0 r).map (Int.castRingHom ℂ) =
      if (0 : ZMod R) = r then (1 : Matrix D D ℂ) else 0 := by
    intro r
    by_cases hr : (0 : ZMod R) = r
    · subst hr
      have hq : prependedNBTWalkCountMatrix G R 0 0 = (1 : Matrix D D ℤ) := by
        convert prependedNBTWalkCountMatrix_zero_zero G R
      rw [hq, matrix_map_one, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · rw [prependedNBTWalkCountMatrix_zero_of_ne_zero G R (Ne.symm hr), matrix_map_zero,
        ite_eq_right_iff.mpr fun h ↦ (hr h).elim]
  simp_rw [pow_zero, hterm, sum_zmod_pow_smul_ite_eq, ZMod.val_zero, pow_zero, one_smul]

/-- Corollary 1:
$B_\alpha^k = \sum_{r=0}^{R-1} \alpha^r Q_{(k, r)}$ for all `k : ℕ` (including `k = 0` and
`k ≥ 1`). -/
theorem pow_complexNonBacktrackingMatrix_eq_sum (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    (R : ℕ) [NeZero R] {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) (k : ℕ) :
    complexNonBacktrackingMatrix G α ^ k =
      ∑ r : ZMod R, α ^ r.val • (prependedNBTWalkCountMatrix G R k r).map (Int.castRingHom ℂ) := by
  induction k with
  | zero => exact pow_complexNonBacktrackingMatrix_zero G R α
  | succ k ih =>
    let Q : ZMod R → Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℂ :=
      fun r ↦ (prependedNBTWalkCountMatrix G R k r).map (Int.castRingHom ℂ)
    let S := ∑ r : ZMod R, α ^ r.val • Q r
    rw [pow_succ', ih]
    change complexNonBacktrackingMatrix G α * S =
      ∑ r : ZMod R, α ^ r.val •
        (prependedNBTWalkCountMatrix G R (k + 1) r).map (Int.castRingHom ℂ)
    have hterm : ∀ r : ZMod R,
        (prependedNBTWalkCountMatrix G R (k + 1) r).map (Int.castRingHom ℂ) =
          biNonBacktrackingMatrix G ℂ * Q r +
            strictOutNonBacktrackingMatrix G ℂ * Q (r - 1) +
            strictInNonBacktrackingMatrix G ℂ * Q (r + 1) := by
      intro r
      rw [prependedNBTWalkCountMatrix_ge_one G R (by omega : 1 ≤ k + 1) r, Nat.add_sub_cancel,
        matrix_map_add, matrix_map_add, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
        map_biNonBacktrackingMatrix, map_strictOutNonBacktrackingMatrix,
        map_strictInNonBacktrackingMatrix]
    simp_rw [hterm, smul_add, Finset.sum_add_distrib]
    have h1 : (∑ r : ZMod R, α ^ r.val • (biNonBacktrackingMatrix G ℂ * Q r)) =
        biNonBacktrackingMatrix G ℂ * S :=
      weighted_sum_mul_left α (biNonBacktrackingMatrix G ℂ) Q
    have h2 : (∑ r : ZMod R, α ^ r.val • (strictOutNonBacktrackingMatrix G ℂ * Q (r - 1))) =
        (α • strictOutNonBacktrackingMatrix G ℂ) * S :=
      weighted_sum_sub_mul_left hα hR (strictOutNonBacktrackingMatrix G ℂ) Q
    have h3 : (∑ r : ZMod R, α ^ r.val • (strictInNonBacktrackingMatrix G ℂ * Q (r + 1))) =
        (star α • strictInNonBacktrackingMatrix G ℂ) * S :=
      weighted_sum_add_mul_left hα hR (strictInNonBacktrackingMatrix G ℂ) Q
    rw [h1, h2, h3, complexNonBacktrackingMatrix_eq_decomp]
    simp [Matrix.add_mul]

end Lemma2AndCorollary1

end WeightedSumsAndRecurrences

/-! ### 3. Section 3.1 Trace Identity $\mathrm{tr}(Q_{(k, r)}) = n_{(k, r)}$ -/

section TraceIdentity
variable {V : Type*} [Fintype V]

/-- Section 3.1 trace identity: $\mathrm{tr}(Q_{(k, r)}) = n_{(k, r)}$ for all `k ≥ 1`. -/
theorem trace_prependedNBTWalkCountMatrix (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart]
    (R : ℕ) {k : ℕ} (hk : 1 ≤ k) (r : ZMod R) :
    Matrix.trace (prependedNBTWalkCountMatrix G R k r) = (taillessNBTCycleCount G R k r : ℤ) := by
  classical
  let H := G.toSimpleGraphInclusive
  have hk_ne : k ≠ 0 := by omega
  rw [Matrix.trace, taillessNBTCycleCount_def]
  have hL : (∑ e : H.Dart, prependedNBTWalkCountMatrix G R k r e e) =
      (#((univ : Finset H.Dart).sigma fun e ↦
        (walkFinsetOfLength H k e.snd e.snd).filter fun W ↦
          W.IsReduced ∧ walkRotation G R W = r ∧ W.darts.getLast? = some e ∧
            (SimpleGraph.Walk.cons e.adj W).IsReduced) : ℤ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact prependedNBTWalkCountMatrix_apply_of_ne_zero G R hk_ne r e e
  have hR : ((∑ u : V, {C : H.Walk u u |
      C.length = k ∧ IsTaillessNBT C ∧ walkRotation G R C = r}.ncard : ℕ) : ℤ) =
      (#((univ : Finset V).sigma fun u ↦
        (walkFinsetOfLength H k u u).filter fun C ↦
          IsTaillessNBT C ∧ walkRotation G R C = r) : ℤ) := by
    rw [Finset.card_sigma]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Set.ncard_coe_finset]
    congr 1; ext C
    simp only [Finset.mem_coe, Finset.mem_filter, mem_walkFinsetOfLength, Set.mem_ofPred_eq]
  change (∑ e : H.Dart, prependedNBTWalkCountMatrix G R k r e e) =
    ((∑ u : V, {C : H.Walk u u |
      C.length = k ∧ IsTaillessNBT C ∧ walkRotation G R C = r}.ncard : ℕ) : ℤ)
  rw [hL, hR]
  congr 1
  refine Finset.card_bij (fun ⟨e, W⟩ _ ↦ ⟨e.snd, W⟩) (fun ⟨e, W⟩ hmem ↦ ?_)
    (fun ⟨e₁, W₁⟩ h₁ ⟨e₂, W₂⟩ h₂ heq ↦ ?_) (fun ⟨u, C⟩ hmem ↦ ?_)
  · obtain ⟨_, hW⟩ := mem_sigma.mp hmem
    simp only [mem_filter, mem_walkFinsetOfLength] at hW
    obtain ⟨hW_len, hW_red, hW_rot, hW_last, hW_cons⟩ := hW
    have htail : IsTaillessNBT W := by
      rw [isTaillessNBT_iff_head_getLast]
      refine ⟨by omega, hW_red, fun d₁ d₂ hd₁ hd₂ ↦ ?_⟩
      have hd₂_eq : d₂ = e := Option.some.inj (hd₂.symm.trans hW_last)
      rw [hd₂_eq]
      have he_eq : (⟨(e.fst, e.snd), e.adj⟩ : H.Dart) = e := rfl
      have hcons' := ((isReduced_cons_iff e.adj W).mp hW_cons).2 d₁ hd₁
      rwa [he_eq] at hcons'
    exact mem_sigma.mpr ⟨mem_univ e.snd,
      mem_filter.mpr ⟨mem_walkFinsetOfLength.mpr hW_len, htail, hW_rot⟩⟩
  · obtain ⟨hsnd, hW⟩ := Sigma.ext_iff.mp heq
    have hdarts : W₁.darts = W₂.darts := darts_eq_of_heq hsnd hW
    have hl₁ := (mem_filter.mp (mem_sigma.mp h₁).2).2.2.2.1
    have hl₂ := (mem_filter.mp (mem_sigma.mp h₂).2).2.2.2.1
    have he : e₁ = e₂ := Option.some.inj (hl₁.symm.trans (hdarts ▸ hl₂))
    subst he
    cases eq_of_heq hW
    rfl
  · obtain ⟨_, hC⟩ := mem_sigma.mp hmem
    simp only [mem_filter, mem_walkFinsetOfLength] at hC
    obtain ⟨hC_len, hC_tail, hC_rot⟩ := hC
    have hC_ne : C.darts ≠ [] := fun hnil ↦ by
      have hl := congrArg List.length hnil
      rw [SimpleGraph.Walk.length_darts, List.length_nil] at hl; omega
    let e : H.Dart := C.darts.getLast hC_ne
    have hlast : C.darts.getLast? = some e := List.getLast?_eq_some_getLast hC_ne
    have he_snd : e.snd = u := dart_snd_eq_of_darts_getLast?_eq_some C hlast
    let C' : H.Walk e.snd e.snd := C.copy he_snd.symm he_snd.symm
    have hC'_len : C'.length = k := (SimpleGraph.Walk.length_copy C _ _).trans hC_len
    have hC'_red : C'.IsReduced := (isReduced_copy C _ _).mpr (isTaillessNBT_iff.mp hC_tail).2.1
    have hC'_rot : walkRotation G R C' = r := (walkRotation_copy G R C _ _).trans hC_rot
    have hC'_last : C'.darts.getLast? = some e := by
      simpa [C', SimpleGraph.Walk.darts_copy] using hlast
    have hcons : (SimpleGraph.Walk.cons e.adj C').IsReduced := by
      rw [isReduced_cons_iff]
      have ht := (isTaillessNBT_iff_head_getLast C).mp hC_tail
      refine ⟨hC'_red, fun d hd ↦ ?_⟩
      have hd' : C.darts.head? = some d := by simpa [C', SimpleGraph.Walk.darts_copy] using hd
      have he_eq : (⟨(e.fst, e.snd), e.adj⟩ : H.Dart) = e := rfl
      rw [he_eq]
      exact ht.2.2 d e hd' hlast
    exact ⟨⟨e, C'⟩, mem_sigma.mpr ⟨mem_univ e, mem_filter.mpr
      ⟨mem_walkFinsetOfLength.mpr hC'_len, hC'_red, hC'_rot, hC'_last, hcons⟩⟩,
      sigma_walk_copy_eq C he_snd.symm⟩

/-- Consequent trace formula:
$\mathrm{tr}(B_\alpha^k) = \sum_{r=0}^{R-1} \alpha^r n_{(k, r)}$ for all `k ≥ 1`. -/
theorem trace_complexNonBacktrackingMatrix_pow (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    (R : ℕ) [NeZero R] {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.trace (complexNonBacktrackingMatrix G α ^ k) =
      ∑ r : ZMod R, α ^ r.val * (taillessNBTCycleCount G R k r : ℂ) := by
  rw [pow_complexNonBacktrackingMatrix_eq_sum G R hα hR k, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  have htr : Matrix.trace ((prependedNBTWalkCountMatrix G R k r).map (Int.castRingHom ℂ)) =
      (taillessNBTCycleCount G R k r : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, eq_intCast, ← Int.cast_sum]
    change ((Matrix.trace (prependedNBTWalkCountMatrix G R k r) : ℤ) : ℂ) = _
    rw [trace_prependedNBTWalkCountMatrix G R hk r, Int.cast_natCast]
  rw [htr]

end TraceIdentity

end Papers.arxiv_2507_12503
