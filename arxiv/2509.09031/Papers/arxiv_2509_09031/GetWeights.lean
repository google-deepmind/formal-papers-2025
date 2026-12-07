module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Asymptotic structure. II. Path-width and additive quasi-isometry", arXiv:2509.09031 (v3),
   https://arxiv.org/abs/2509.09031v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09031.Defs

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Order.Int.LeastGreatest

/-!
# Local Weighting Lemma (`as2.tex` Section 2.3)

This module provides interval, cofinality, and `IndexedPath` walk helpers together with the
local weighting lemma (`2.3` in `as2.tex`) and its finite `Fin 273` counterexample:

* `not_getweights_literal`: finite `Fin 273` counterexample showing literal `2.3` (`L = 4`) fails
  when gap lengths exceed `L`.
* `getweights` & `getweights_bound_repaired`: primary repaired `2.3` (gap-length `≤ L` for bound
  `L * (2 * L + 1)`) and bound-repaired `2.3` (literal hypotheses for `L * (2 * L ^ 2 + 1)`).
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

/-! ### 1. Interval, cofinality, and `IndexedPath` walk helpers -/

/-- Congruence for `IndexedPath.vert` along equal integer indices. -/
lemma vert_congr {V : Type*} {G : SimpleGraph V} {I : Set ℤ} (P : IndexedPath G I)
    {x y : ℤ} {hx : x ∈ I} {hy : y ∈ I} (h : x = y) : P.vert ⟨x, hx⟩ = P.vert ⟨y, hy⟩ := by
  subst h; rfl

/-- Cast a bounded extended graph distance `H.edist x y ≤ d` to `(H.edist x y).toNat`. -/
lemma edist_eq_toNat {W : Type*} {H : SimpleGraph W} {x y : W} {d : ℕ}
    (h : H.edist x y ≤ d) : H.edist x y = (H.edist x y).toNat :=
  (ENat.natCast_toNat (lt_of_le_of_lt h (WithTop.coe_lt_top d)).ne).symm

/-- Reversing signs preserves the integer-interval property. -/
lemma isIntInterval_neg {I : Set ℤ} (hI : IsIntInterval I) :
    IsIntInterval (Neg.neg ⁻¹' I) :=
  (isIntInterval_iff _).mpr fun _ _ _ hi hk h1 h2 ↦
    (isIntInterval_iff _).mp hI hk hi (neg_lt_neg h2) (neg_lt_neg h1)

/-- Reversing signs preserves cofinality of integer sets. -/
lemma isIntCofinal_neg {J I : Set ℤ} (h : IsIntCofinal J I) :
    IsIntCofinal (Neg.neg ⁻¹' J) (Neg.neg ⁻¹' I) := by
  rcases (isIntCofinal_iff J I).mp h with ⟨hJI, ⟨j₀, hj₀⟩, hmin, hmax⟩
  have hl : ∀ {S : Set ℤ} {m : ℤ}, IsLeast (Neg.neg ⁻¹' S) m ↔ IsGreatest S (-m) := fun {S m} ↦
    ⟨fun ⟨hm, hx⟩ ↦ ⟨hm, fun x h ↦ by have := hx (show -x ∈ Neg.neg ⁻¹' S by simpa); omega⟩,
     fun ⟨hm, hx⟩ ↦ ⟨hm, fun x h ↦ by have := hx h; omega⟩⟩
  have hg : ∀ {S : Set ℤ} {M : ℤ}, IsGreatest (Neg.neg ⁻¹' S) M ↔ IsLeast S (-M) := fun {S M} ↦
    ⟨fun ⟨hM, hx⟩ ↦ ⟨hM, fun x h ↦ by have := hx (show -x ∈ Neg.neg ⁻¹' S by simpa); omega⟩,
     fun ⟨hM, hx⟩ ↦ ⟨hM, fun x h ↦ by have := hx h; omega⟩⟩
  exact (isIntCofinal_iff _ _).mpr ⟨fun _ hx ↦ hJI hx, ⟨-j₀, by simpa using hj₀⟩,
    fun m ↦ by rw [hl, hl]; exact hmax (-m), fun M ↦ by rw [hg, hg]; exact hmin (-M)⟩

/-- Any element of `I` lies between two elements of a cofinal subset `J ⊆ I`. -/
lemma isIntCofinal_exists_bounds {J I : Set ℤ} (hJI : IsIntCofinal J I)
    {i : ℤ} (hi : i ∈ I) : ∃ j₁ ∈ J, ∃ j₂ ∈ J, j₁ ≤ i ∧ i ≤ j₂ := by
  rcases (isIntCofinal_iff J I).mp hJI with ⟨_, ⟨j₀, hj₀⟩, hmin, hmax⟩
  have hL : ∃ j₁ ∈ J, j₁ ≤ i := by_contra fun hgt ↦ by
    push Not at hgt
    obtain ⟨m, hmJ, hmle⟩ := Int.exists_least_of_bdd ⟨i, fun z hz ↦ (hgt z hz).le⟩ ⟨j₀, hj₀⟩
    exact (hgt m hmJ).not_ge (((hmin m).mpr ⟨hmJ, hmle⟩).2 hi)
  have hU : ∃ j₂ ∈ J, i ≤ j₂ := by_contra fun hlt ↦ by
    push Not at hlt
    obtain ⟨M, hMJ, hMle⟩ := Int.exists_greatest_of_bdd ⟨i, fun z hz ↦ (hlt z hz).le⟩ ⟨j₀, hj₀⟩
    exact (hlt M hMJ).not_ge (((hmax M).mpr ⟨hMJ, hMle⟩).2 hi)
  rcases hL with ⟨j₁, hj₁, h1⟩; rcases hU with ⟨j₂, hj₂, h2⟩; exact ⟨j₁, hj₁, j₂, hj₂, h1, h2⟩

/-- A nonempty integer interval without minimum or maximum equals `Set.univ`. -/
lemma isIntInterval_eq_univ_of_no_extremum {I : Set ℤ} (hI : IsIntInterval I)
    (hne : I.Nonempty) (hnoMin : ¬ ∃ m : ℤ, IsLeast I m)
    (hnoMax : ¬ ∃ M : ℤ, IsGreatest I M) : I = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true]; obtain ⟨i₀, hi₀⟩ := hne
  rcases le_total x i₀ with hxi | hix
  · obtain ⟨y, hy, hyx⟩ : ∃ y ∈ I, y ≤ x := by_contra fun hgt ↦ by
      push Not at hgt
      exact hnoMin (Int.exists_least_of_bdd ⟨x, fun z hz ↦ (hgt z hz).le⟩ ⟨i₀, hi₀⟩)
    exact hI.mem_of_le hy hi₀ hyx hxi
  · obtain ⟨y, hy, hxy⟩ : ∃ y ∈ I, x ≤ y := by_contra fun hlt ↦ by
      push Not at hlt
      exact hnoMax (Int.exists_greatest_of_bdd ⟨x, fun z hz ↦ (hlt z hz).le⟩ ⟨i₀, hi₀⟩)
    exact hI.mem_of_le hi₀ hy hix hxy

private lemma indexedPath_exists_walk {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (hK : IsIntInterval K) (Q : IndexedPath H K) (w : Sym2 W → ℕ)
    {a b : ℤ} (hab : a ≤ b) (ha : a ∈ K) (hb : b ∈ K) :
    ∃ p : H.Walk (Q.vert ⟨a, ha⟩) (Q.vert ⟨b, hb⟩),
      p.length = (b - a).natAbs ∧ p.natWeight w = Q.segmentWeight w a b := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  induction d generalizing a with
  | zero =>
    obtain rfl : a = b := by omega
    exact ⟨Walk.nil, by simp, by simp⟩
  | succ n ih =>
    have ha1 : a + 1 ∈ K := hK.mem_of_le ha hb (by omega) (by omega)
    obtain ⟨q, hql, hqw⟩ := ih (by omega) ha1 (by omega)
    refine ⟨Walk.cons (Q.adj_succ ha ha1) q, by simp [hql]; omega, ?_⟩
    rw [Walk.natWeight_cons, hqw, ← Q.segmentWeight_add_one w ha ha1,
      Q.segmentWeight_add w (by omega : a ≤ a + 1) (by omega : a + 1 ≤ b)]

/-- Upper bound on graph distance between two vertices of an `IndexedPath`. -/
lemma indexedPath_edist_le {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (hK : IsIntInterval K) (Q : IndexedPath H K) {a b : ℤ} (hab : a ≤ b)
    (ha : a ∈ K) (hb : b ∈ K) :
    H.edist (Q.vert ⟨a, ha⟩) (Q.vert ⟨b, hb⟩) ≤ ((b - a).natAbs : ℕ∞) := by
  obtain ⟨p, hlen, _⟩ := indexedPath_exists_walk hK Q (fun _ ↦ 0) hab ha hb
  exact (H.edist_le p).trans_eq (by rw [hlen])

private lemma indexedPath_edistWeight_le {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (hK : IsIntInterval K) (Q : IndexedPath H K) (w : Sym2 W → ℕ) {a b : ℤ} (hab : a ≤ b)
    (ha : a ∈ K) (hb : b ∈ K) :
    H.edistWeight w (Q.vert ⟨a, ha⟩) (Q.vert ⟨b, hb⟩) ≤ Q.segmentWeight w a b := by
  obtain ⟨p, _, hw⟩ := indexedPath_exists_walk hK Q w hab ha hb
  exact (H.edistWeight_le_natWeight w p).trans_eq (by rw [hw])

private lemma segmentWeight_mono {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (Q : IndexedPath H K) (w : Sym2 W → ℕ) {a b c d : ℤ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    Q.segmentWeight w c d ≤ Q.segmentWeight w a b := by
  have := Q.segmentWeight_add w hac (hcd.trans hdb); have := Q.segmentWeight_add w hcd hdb; omega

private lemma segmentWeight_eq_zero_of_edges {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (hK : IsIntInterval K) (Q : IndexedPath H K) (w : Sym2 W → ℕ) {a b : ℤ}
    (hab : a ≤ b) (ha : a ∈ K) (hb : b ∈ K)
    (hzero : ∀ x : ℤ, a ≤ x → x < b →
      ∀ (hx : x ∈ K) (hx1 : x + 1 ∈ K), w s(Q.vert ⟨x, hx⟩, Q.vert ⟨x + 1, hx1⟩) = 0) :
    Q.segmentWeight w a b = 0 := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  induction d generalizing a with
  | zero =>
    obtain rfl : a = b := by omega
    exact Q.segmentWeight_self w a
  | succ n ih =>
    have ha1 : a + 1 ∈ K := hK.mem_of_le ha hb (by omega) (by omega)
    have hadd := Q.segmentWeight_add w (by omega : a ≤ a + 1) (by omega : a + 1 ≤ b)
    have h1 := Q.segmentWeight_add_one w ha ha1; rw [hzero a le_rfl (by omega) ha ha1] at h1
    have h2 := ih (by omega) ha1 (fun x h1' h2' ↦ hzero x (by omega) h2') (by omega)
    omega

private lemma segmentWeight_minmax_triangle {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (Q : IndexedPath H K) (w : Sym2 W → ℕ) (a b c : ℤ) :
    Q.segmentWeight w (min a c) (max a c) ≤
      Q.segmentWeight w (min a b) (max a b) + Q.segmentWeight w (min b c) (max b c) := by
  have hle : ∀ x y z : ℤ, x ≤ z → Q.segmentWeight w x z ≤
      Q.segmentWeight w (min x y) (max x y) + Q.segmentWeight w (min y z) (max y z) := by
    intro x y z hxz
    rcases le_total y x with hyx | hxy
    · have := segmentWeight_mono Q w hyx hxz (le_max_right y z)
      rw [min_eq_right hyx, min_eq_left (hyx.trans hxz)]; omega
    · rcases le_total z y with hzy | hyz
      · have := segmentWeight_mono Q w (min_le_left x y) hxz hzy
        rw [max_eq_right hxy, max_eq_left hzy]; omega
      · rw [min_eq_left hxy, max_eq_right hxy, min_eq_left hyz, max_eq_right hyz,
          Q.segmentWeight_add w hxy hyz]
  rcases le_total a c with hac | hca
  · rw [min_eq_left hac, max_eq_right hac]; exact hle a b c hac
  · rw [min_eq_right hca, max_eq_left hca, add_comm, min_comm a b, max_comm a b,
      min_comm b c, max_comm b c]; exact hle c b a hca

private lemma walk_natWeight_eq_mul_of_edges {W : Type*} {H : SimpleGraph W} {w : Sym2 W → ℕ}
    {M : ℕ} {u v : W} (p : H.Walk u v) (hp : ∀ e ∈ p.edges, w e = M) :
    p.natWeight w = M * p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.natWeight_cons, hp s(a, b) (by simp), ih fun e he ↦ hp e (by simp [he]),
      Walk.length_cons]; ring

private lemma walk_split_at_first_mem {W : Type*} {H : SimpleGraph W} (S : Set W)
    {u v : W} (hv : v ∈ S) (q : H.Walk u v) :
    ∃ (z : W) (_hz : z ∈ S) (q₁ : H.Walk u z) (q₂ : H.Walk z v),
      q₁.length + q₂.length = q.length ∧
      (∀ w : Sym2 W → ℕ, q₁.natWeight w + q₂.natWeight w = q.natWeight w) ∧
      (∀ e ∈ q₁.edges, ∃ x, x ∈ e ∧ x ∉ S) ∧
      (u ∈ S → ∃ heq : u = z, q₁ = heq ▸ Walk.nil) := by
  classical
  induction q with
  | nil => exact ⟨_, hv, Walk.nil, Walk.nil, rfl, fun _ ↦ by simp, fun _ h ↦ by simp at h,
      fun _ ↦ ⟨rfl, rfl⟩⟩
  | @cons a b c hab q ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, Walk.nil, Walk.cons hab q, by simp, fun _ ↦ by simp,
        fun _ h ↦ by simp at h, fun _ ↦ ⟨rfl, rfl⟩⟩
    · obtain ⟨z, hz, q₁, q₂, hlen, hw, hedges, _⟩ := ih hv
      refine ⟨z, hz, Walk.cons hab q₁, q₂,
        by rw [Walk.length_cons, Walk.length_cons, ← hlen]; omega,
        fun w ↦ by simp [add_assoc, hw w], fun e he ↦ ?_, fun h ↦ absurd h ha⟩
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he <;> [exact ⟨a, by simp, ha⟩; exact hedges e he]

/-- The empty set is an integer interval. -/
lemma isIntInterval_empty : IsIntInterval (∅ : Set ℤ) :=
  (isIntInterval_iff ∅).mpr fun _ _ _ hi ↦ False.elim hi

/-- Any singleton integer set `{a}` is an integer interval. -/
lemma isIntInterval_singleton (a : ℤ) : IsIntInterval ({a} : Set ℤ) :=
  (isIntInterval_iff _).mpr fun _ _ _ ha hc _ _ ↦ by
    simp only [Set.mem_singleton_iff] at ha hc; omega

/-- Any closed integer interval `Set.Icc a b` is an integer interval. -/
lemma isIntInterval_Icc (a b : ℤ) : IsIntInterval (Set.Icc a b) :=
  (isIntInterval_iff _).mpr fun _ _ _ ha hc h1 h2 ↦ ⟨ha.1.trans h1.le, h2.le.trans hc.2⟩

/-- Adjacent vertices in a simple graph have extended distance `1`. -/
lemma edist_eq_one_of_adj {W : Type*} {H : SimpleGraph W} {u v : W}
    (h : H.Adj u v) : H.edist u v = 1 :=
  le_antisymm (by simpa using H.edist_le (Walk.cons h Walk.nil))
    (Order.add_one_le_of_lt (pos_iff_ne_zero.mpr fun h0 ↦
      H.ne_of_adj h (H.edist_eq_zero_iff.mp h0)))

/-- Empty `IndexedPath` indexed by `∅ : Set ℤ`. -/
def emptyIndexedPath {W : Type*} (H : SimpleGraph W) : IndexedPath H ∅ where
  vert t := False.elim t.2
  injective a := False.elim a.2
  adj_succ _ hi _ := False.elim hi

/-- Singleton `IndexedPath` indexed by `{0} : Set ℤ` mapping `0` to `x`. -/
def singletonIndexedPath {W : Type*} (H : SimpleGraph W) (x : W) :
    IndexedPath H {0} where
  vert _ := x
  injective a b _ := Subtype.ext (a.2.trans b.2.symm)
  adj_succ _ hi hi1 := by simp_all

/-- Every vertex of `singletonIndexedPath H x` equals `x`. -/
@[simp]
lemma singletonIndexedPath_vert {W : Type*} (H : SimpleGraph W) (x : W) (t : ({0} : Set ℤ)) :
    (singletonIndexedPath H x).vert t = x := by simp [singletonIndexedPath]

/-! ### 2. `getweights` (`2.3`), `Fin 273` disproof, and repairs -/

private lemma indexedPath_succ_ne {W : Type*} {H : SimpleGraph W} {K : Set ℤ}
    (Q : IndexedPath H K) {a b : ℤ} (ha : a ∈ K) (ha1 : a + 1 ∈ K) (hb : b ∈ K)
    (hb1 : b + 1 ∈ K) (heq : s(Q.vert ⟨a, ha⟩, Q.vert ⟨a + 1, ha1⟩) =
      s(Q.vert ⟨b, hb⟩, Q.vert ⟨b + 1, hb1⟩)) : a = b := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact congrArg Subtype.val (Q.injective h1)
  · have h1' := congrArg Subtype.val (Q.injective h1)
    have h2' := congrArg Subtype.val (Q.injective h2)
    dsimp at h1' h2'; omega

private lemma exists_succ_in_set_int {J : Set ℤ} {i j : J} (hij : i.1 < j.1) :
    ∃ j' : J, i.1 < j'.1 ∧ j'.1 ≤ j.1 ∧ ∀ m : ℤ, i.1 < m → m < j'.1 → m ∉ J := by
  obtain ⟨j', ⟨hj'J, hij'⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun x ↦ x ∈ J ∧ i.1 < x) ⟨i.1, fun _ h ↦ h.2.le⟩ ⟨j.1, j.2, hij⟩
  exact ⟨⟨j', hj'J⟩, hij', hmin j.1 ⟨j.2, hij⟩,
    fun m him hmj hmJ ↦ (hmin m ⟨hmJ, him⟩).not_gt hmj⟩

private lemma exists_max_below_in_J {J K : Set ℤ} {k : J → K}
    (hk_mono : StrictMono (fun j : J ↦ (k j).1))
    (hcov : ∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) (s : K) :
    ∃ i : J, (k i).1 ≤ s.1 ∧ ∀ a : J, (k a).1 ≤ s.1 → a.1 ≤ i.1 := by
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := hcov s
  obtain ⟨m, ⟨hmJ, hms⟩, hmmax⟩ := Int.exists_greatest_of_bdd
    (P := fun x ↦ ∃ hx : x ∈ J, (k ⟨x, hx⟩).1 ≤ s.1)
    ⟨b₀.1, fun x ⟨hx, hxs⟩ ↦ not_lt.mp fun hbx ↦
      (hk_mono (show b₀ < ⟨x, hx⟩ from hbx)).not_ge (hxs.trans hb₀)⟩ ⟨a₀.1, a₀.2, ha₀⟩
  exact ⟨⟨m, hmJ⟩, hms, fun a ha ↦ hmmax a.1 ⟨a.2, ha⟩⟩

private lemma exists_min_above_in_J {J K : Set ℤ} {k : J → K}
    (hk_mono : StrictMono (fun j : J ↦ (k j).1))
    (hcov : ∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) (t : K) :
    ∃ j : J, t.1 ≤ (k j).1 ∧ ∀ b : J, t.1 ≤ (k b).1 → j.1 ≤ b.1 := by
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := hcov t
  obtain ⟨M, ⟨hMJ, hMt⟩, hMmin⟩ := Int.exists_least_of_bdd
    (P := fun x ↦ ∃ hx : x ∈ J, t.1 ≤ (k ⟨x, hx⟩).1)
    ⟨a₀.1, fun x ⟨hx, htx⟩ ↦ not_lt.mp fun hxa ↦
      (hk_mono (show ⟨x, hx⟩ < a₀ from hxa)).not_ge (ha₀.trans htx)⟩ ⟨b₀.1, b₀.2, hb₀⟩
  exact ⟨⟨M, hMJ⟩, hMt, fun b hb ↦ hMmin b.1 ⟨b.2, hb⟩⟩

private lemma getweights_subpath_bound {W : Type*} {H : SimpleGraph W} {L G : ℕ}
    {K : Set ℤ} (hK : IsIntInterval K) (Q : IndexedPath H K) {J : Set ℤ} (k : J → K)
    (hk_mono : StrictMono (fun j : J ↦ (k j).1))
    (hcov : ∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1)
    (hgap_len : ∀ ⦃i j : J⦄, i.1 < j.1 →
      (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) → (k j).1 - (k i).1 ≤ G)
    (hedist : ∀ ⦃i j : J⦄, i.1 < j.1 →
      ((j.1 - i.1).natAbs : ℕ∞) ≤ L * H.edist (Q.vert (k i)) (Q.vert (k j)))
    {s t : K} (hst : s.1 < t.1) :
    ∃ i j : J, (k i).1 ≤ s.1 ∧ t.1 ≤ (k j).1 ∧ i.1 < j.1 ∧
      ((j.1 - i.1).natAbs : ℕ∞) ≤ (L * (2 * G + 1)) * H.edist (Q.vert s) (Q.vert t) := by
  obtain ⟨i, his, himax⟩ := exists_max_below_in_J hk_mono hcov s
  obtain ⟨j, hjt, hjmin⟩ := exists_min_above_in_J hk_mono hcov t
  have hij : i.1 < j.1 := not_le.mp fun hji ↦
    (hk_mono.monotone hji).not_gt (his.trans_lt (hst.trans_le hjt))
  have hleft : H.edist (Q.vert (k i)) (Q.vert s) ≤ G := by
    rcases eq_or_lt_of_le his with heq | hlt
    · rw [Subtype.ext heq, edist_self]; exact bot_le
    · obtain ⟨i', hi'gt, _, hi'cons⟩ := exists_succ_in_set_int hij
      have := himax i'; have hsi' : s.1 < (k i').1 := not_le.mp fun hle ↦ (this hle).not_gt hi'gt
      have := hgap_len hi'gt hi'cons
      exact (indexedPath_edist_le hK Q hlt.le (k i).2 s.2).trans (Nat.cast_le.mpr (by omega))
  have hright : H.edist (Q.vert t) (Q.vert (k j)) ≤ G := by
    rcases eq_or_lt_of_le hjt with heq | hlt
    · rw [← Subtype.ext heq, edist_self]; exact bot_le
    · obtain ⟨j', ⟨hj'J, htj'⟩, hj'max⟩ := Int.exists_greatest_of_bdd
        (P := fun x ↦ x ∈ J ∧ x < j.1) ⟨j.1, fun _ h ↦ h.2.le⟩ ⟨i.1, i.2, hij⟩
      have := hjmin ⟨j', hj'J⟩; have hj't : (k ⟨j', hj'J⟩).1 < t.1 :=
        not_le.mp fun hle ↦ (this hle).not_gt htj'
      have := hgap_len (i := ⟨j', hj'J⟩) (j := j) htj'
        fun m hm1 hm2 hmJ ↦ (hj'max m ⟨hmJ, hm2⟩).not_gt hm1
      exact (indexedPath_edist_le hK Q hlt.le t.2 (k j).2).trans (Nat.cast_le.mpr (by omega))
  have hone : (1 : ℕ∞) ≤ H.edist (Q.vert s) (Q.vert t) := Order.add_one_le_of_lt
    (pos_iff_ne_zero.mpr fun hz ↦
      hst.ne (congrArg Subtype.val (Q.injective (H.edist_eq_zero_iff.mp hz))))
  have htri : H.edist (Q.vert (k i)) (Q.vert (k j)) ≤
      H.edist (Q.vert (k i)) (Q.vert s) + H.edist (Q.vert s) (Q.vert t) +
        H.edist (Q.vert t) (Q.vert (k j)) :=
    (H.edist_triangle (v := Q.vert t)).trans
      (add_le_add_left (H.edist_triangle (v := Q.vert s)) _)
  have hm : (G : ℕ∞) ≤ (G : ℕ∞) * H.edist (Q.vert s) (Q.vert t) :=
    (mul_one (G : ℕ∞)).symm.le.trans (mul_le_mul_of_nonneg_left hone (by simp))
  have hed_bd : H.edist (Q.vert (k i)) (Q.vert (k j)) ≤
      ((2 * G + 1 : ℕ) : ℕ∞) * H.edist (Q.vert s) (Q.vert t) :=
    (htri.trans (add_le_add (add_le_add_left hleft _) hright)).trans
      ((add_le_add (add_le_add_left hm _) hm).trans_eq (by push_cast; ring))
  exact ⟨i, j, his, hjt, hij, (hedist hij).trans
    ((mul_le_mul_of_nonneg_left hed_bd (by simp)).trans_eq (by push_cast; ring))⟩

private lemma getweights_core {W : Type*} {H : SimpleGraph W} {L G : ℕ}
    {K : Set ℤ} (hK : IsIntInterval K) (Q : IndexedPath H K) {J : Set ℤ} (k : J → K)
    (hk_mono : StrictMono (fun j : J ↦ (k j).1))
    (hcov : ∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1)
    (hgap_len : ∀ ⦃i j : J⦄, i.1 < j.1 →
      (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) → (k j).1 - (k i).1 ≤ G)
    (hedist : ∀ ⦃i j : J⦄, i.1 < j.1 →
      ((j.1 - i.1).natAbs : ℕ∞) ≤ L * H.edist (Q.vert (k i)) (Q.vert (k j)))
    (hgap_wt : ∀ ⦃i j : J⦄, i.1 < j.1 →
      (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) → (j.1 - i.1).natAbs ≤ L * (2 * G + 1)) :
    ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w (L * (2 * G + 1)) ∧
      IsWeightedPathGeodesic w Q ∧
      ∀ ⦃i j : J⦄, i.1 ≤ j.1 →
        H.edistWeight w (Q.vert (k i)) (Q.vert (k j)) = ((j.1 - i.1).natAbs : ℕ∞) := by
  classical
  let IsGapEdge (e : Sym2 W) : Prop := ∃ (i j : J) (ht1 : (k i).1 + 1 ∈ K),
    i.1 < j.1 ∧ (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) ∧
    e = s(Q.vert (k i), Q.vert ⟨(k i).1 + 1, ht1⟩)
  let IsPathEdge (e : Sym2 W) : Prop :=
    ∃ (t : ℤ) (ht : t ∈ K) (ht1 : t + 1 ∈ K), e = s(Q.vert ⟨t, ht⟩, Q.vert ⟨t + 1, ht1⟩)
  let w : Sym2 W → ℕ := fun e ↦
    if h : IsGapEdge e then
      ((Classical.choose (Classical.choose_spec h)).1 - (Classical.choose h).1).natAbs
    else if IsPathEdge e then 0 else L * (2 * G + 1)
  have hw_gap : ∀ {i j : J} (hij : i.1 < j.1)
      (hcons : ∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) (ht1 : (k i).1 + 1 ∈ K),
      w s(Q.vert (k i), Q.vert ⟨(k i).1 + 1, ht1⟩) = (j.1 - i.1).natAbs := by
    intro i j hij hcons ht1
    have hgap : IsGapEdge s(Q.vert (k i), Q.vert ⟨(k i).1 + 1, ht1⟩) :=
      ⟨i, j, ht1, hij, hcons, rfl⟩
    simp only [w, hgap, ↓reduceDIte]
    set i' := Classical.choose hgap; set j' := Classical.choose (Classical.choose_spec hgap)
    obtain ⟨ht1', hij', hcons', heq⟩ := Classical.choose_spec (Classical.choose_spec hgap)
    have hi_val : i'.1 = i.1 := congrArg Subtype.val
      (hk_mono.injective (indexedPath_succ_ne Q (k i').2 ht1' (k i).2 ht1 heq.symm))
    have hj_eq : j' = j := Subtype.ext <| by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ hcons j'.1 (hi_val ▸ hij') hlt j'.2)
      fun hgt ↦ hcons' j.1 (hi_val ▸ hij) hgt j.2
    change (j'.1 - i'.1).natAbs = (j.1 - i.1).natAbs; rw [hi_val, congrArg Subtype.val hj_eq]
  have hw_nongap : ∀ {t : ℤ} (ht : t ∈ K) (ht1 : t + 1 ∈ K),
      (¬ ∃ i j : J, (k i).1 = t ∧ i.1 < j.1 ∧ ∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) →
      w s(Q.vert ⟨t, ht⟩, Q.vert ⟨t + 1, ht1⟩) = 0 := fun {t} ht ht1 hno ↦ by
    have hng : ¬ IsGapEdge s(Q.vert ⟨t, ht⟩, Q.vert ⟨t + 1, ht1⟩) :=
      fun ⟨i, j, ht1', hij, hcons, heq⟩ ↦
        hno ⟨i, j, indexedPath_succ_ne Q (k i).2 ht1' ht ht1 heq.symm, hij, hcons⟩
    have hpe : IsPathEdge s(Q.vert ⟨t, ht⟩, Q.vert ⟨t + 1, ht1⟩) := ⟨t, ht, ht1, rfl⟩
    simp only [w, hng, ↓reduceDIte, hpe, ↓reduceIte]
  have hw_off : ∀ {e : Sym2 W}, (∃ x ∈ e, x ∉ Set.range Q.vert) → w e = L * (2 * G + 1) := by
    intro e ⟨x, hxe, hxout⟩
    have hnp : ¬ IsPathEdge e := fun ⟨t, ht, ht1, he⟩ ↦ by
      subst he; simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl <;> [exact hxout ⟨⟨t, ht⟩, rfl⟩; exact hxout ⟨⟨t + 1, ht1⟩, rfl⟩]
    have hng : ¬ IsGapEdge e := fun ⟨i, _, ht1, _, _, heq⟩ ↦ hnp ⟨_, (k i).2, ht1, heq⟩
    simp only [w, hng, ↓reduceDIte, hnp, ↓reduceIte]
  have hseg_J : ∀ ⦃i j : J⦄, i.1 ≤ j.1 →
      Q.segmentWeight w (k i).1 (k j).1 = (j.1 - i.1).natAbs := by
    suffices h : ∀ n : ℕ, ∀ i j : J, (j.1 - i.1).natAbs = n → i.1 ≤ j.1 →
        Q.segmentWeight w (k i).1 (k j).1 = n from fun i j hij ↦ h _ i j rfl hij
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i j hn hij; rcases eq_or_lt_of_le hij with heq | hlt
      · obtain rfl : i = j := Subtype.ext heq; rw [show n = 0 by omega]; simp
      · obtain ⟨i', hi'gt, hi'le, hi'cons⟩ := exists_succ_in_set_int hlt
        have hih := ih (j.1 - i'.1).natAbs (by omega) i' j rfl hi'le
        have hlt_k : (k i).1 < (k i').1 := hk_mono hi'gt
        have ht1 : (k i).1 + 1 ∈ K := hK.mem_of_le (k i).2 (k i').2 (by omega) (by omega)
        have h1 := Q.segmentWeight_add_one w (k i).2 ht1; rw [hw_gap hi'gt hi'cons ht1] at h1
        have hrest : Q.segmentWeight w ((k i).1 + 1) (k i').1 = 0 :=
          segmentWeight_eq_zero_of_edges hK Q w (by omega) ht1 (k i').2
            fun x _ _ hx hxx1 ↦ hw_nongap hx hxx1 fun ⟨a, hxa, _⟩ ↦
              hi'cons a.1 (not_le.mp fun hle ↦ by have := hk_mono.monotone hle; omega)
                (not_le.mp fun hle ↦ by have := hk_mono.monotone hle; omega) a.2
        have := Q.segmentWeight_add w (by omega : (k i).1 ≤ (k i).1 + 1)
          (by omega : (k i).1 + 1 ≤ (k i').1)
        have := Q.segmentWeight_add w hlt_k.le (hk_mono.monotone hi'le); omega
  have hle_size : HasWeightSizeLe H w (L * (2 * G + 1)) := (hasWeightSizeLe_iff).mpr fun e _ ↦ by
    simp only [w]; split_ifs with hgap _
    · exact hgap_wt (Classical.choose_spec (Classical.choose_spec hgap)).2.1
        (Classical.choose_spec (Classical.choose_spec hgap)).2.2.1
    · exact Nat.zero_le _
    · exact le_rfl
  have hgeo_lower : ∀ (s t : K) (p : H.Walk (Q.vert s) (Q.vert t)),
      Q.segmentWeight w (min s.1 t.1) (max s.1 t.1) ≤ p.natWeight w := by
    suffices h : ∀ n : ℕ, ∀ {x y : W} (p : H.Walk x y), p.length = n →
        ∀ (s t : K), Q.vert s = x → Q.vert t = y →
        Q.segmentWeight w (min s.1 t.1) (max s.1 t.1) ≤ p.natWeight w from
      fun s t p ↦ h p.length p rfl s t rfl rfl
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y p hp s t hs ht; cases p with
      | nil => have heq : s = t := Q.injective (hs.trans ht.symm); subst heq; simp
      | @cons _ u _ hadj q =>
        subst hs
        obtain ⟨z, ⟨zK, hzK⟩, q₁, q₂, hqlen, hqw, hedges, hnil⟩ :=
          walk_split_at_first_mem (Set.range Q.vert) ⟨t, ht⟩ q
        subst hzK
        have ih₂ := ih q₂.length (by rw [← hp, Walk.length_cons, ← hqlen]; omega)
          q₂ rfl zK t rfl ht
        have hp₁ : Q.segmentWeight w (min s.1 zK.1) (max s.1 zK.1) ≤
            (Walk.cons hadj q₁).natWeight w := by
          rcases eq_or_ne s zK with rfl | hsz; · simp
          have hoff : (∀ e ∈ (Walk.cons hadj q₁).edges, w e = L * (2 * G + 1)) →
              Q.segmentWeight w (min s.1 zK.1) (max s.1 zK.1) ≤
                (Walk.cons hadj q₁).natWeight w := fun ho ↦ by
            rw [walk_natWeight_eq_mul_of_edges _ ho]
            let s' : K := ⟨min s.1 zK.1, by rcases min_cases s.1 zK.1 with h | h <;> simp [h]⟩
            let t' : K := ⟨max s.1 zK.1, by rcases max_cases s.1 zK.1 with h | h <;> simp [h]⟩
            have hne : s.1 ≠ zK.1 := fun he ↦ hsz (Subtype.ext he)
            have hst' : s'.1 < t'.1 := by
              dsimp [s', t']; rcases lt_or_gt_of_ne hne with h | h <;>
                [rw [min_eq_left h.le, max_eq_right h.le];
                 rw [min_eq_right h.le, max_eq_left h.le]] <;> exact h
            obtain ⟨i, j, his, hjt, hij, hed⟩ :=
              getweights_subpath_bound hK Q k hk_mono hcov hgap_len hedist hst'
            have hed_w : H.edist (Q.vert s') (Q.vert t') ≤ ((Walk.cons hadj q₁).length : ℕ∞) := by
              rcases le_total s.1 zK.1 with hle | hle
              · rw [show s' = s from Subtype.ext (min_eq_left hle),
                  show t' = zK from Subtype.ext (max_eq_right hle)]; exact H.edist_le _
              · rw [show s' = zK from Subtype.ext (min_eq_right hle),
                  show t' = s from Subtype.ext (max_eq_left hle), H.edist_comm]
                exact H.edist_le _
            have hle_cast := hed.trans (mul_le_mul_of_nonneg_left hed_w (by simp))
            norm_cast at hle_cast
            have hmono := segmentWeight_mono Q w his hst'.le hjt
            rw [hseg_J hij.le] at hmono; exact hmono.trans hle_cast
          by_cases hu : u ∈ Set.range Q.vert
          · obtain ⟨heq_uz, hq₁nil⟩ := hnil hu; subst heq_uz; subst hq₁nil
            by_cases hpe : IsPathEdge s(Q.vert s, Q.vert zK)
            · rcases hpe with ⟨x, hx, hx1, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨hsx, hzx⟩ | ⟨hsx, hzx⟩ <;>
                · have hs' := congrArg Subtype.val (Q.injective hsx)
                  have hz' := congrArg Subtype.val (Q.injective hzx)
                  dsimp at hs' hz'
                  rw [show min s.1 zK.1 = x by omega, show max s.1 zK.1 = x + 1 by omega,
                    Q.segmentWeight_add_one w hx hx1, Walk.natWeight_cons, Walk.natWeight_nil,
                    add_zero, heq]
            · refine hoff fun e he ↦ ?_
              simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; subst he
              have hng : ¬ IsGapEdge s(Q.vert s, Q.vert zK) :=
                fun ⟨i, _, ht1, _, _, heq⟩ ↦ hpe ⟨(k i).1, (k i).2, ht1, heq⟩
              simp only [w, hng, ↓reduceDIte, hpe, ↓reduceIte]
          · refine hoff fun e he ↦ ?_
            simp only [Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | he
            · exact hw_off ⟨u, by simp, hu⟩
            · exact hw_off (hedges e he)
        have := segmentWeight_minmax_triangle Q w s.1 zK.1 t.1
        have := hqw w; rw [Walk.natWeight_cons] at hp₁ ⊢; omega
  have hwt_seg : ∀ ⦃a b : K⦄, a.1 ≤ b.1 →
      H.edistWeight w (Q.vert a) (Q.vert b) = (Q.segmentWeight w a.1 b.1 : ℕ∞) := fun a b hab ↦
    le_antisymm (indexedPath_edistWeight_le hK Q w hab a.2 b.2) (by
      rw [H.edistWeight_def]; exact le_iInf fun p ↦ Nat.cast_le.mpr
        (by simpa [min_eq_left hab, max_eq_right hab] using hgeo_lower a b p))
  exact ⟨w, hle_size, (isWeightedPathGeodesic_iff).mpr ⟨hK, hwt_seg⟩,
    fun i j hij ↦ by rw [hwt_seg (hk_mono.monotone hij), hseg_J hij]⟩

/-- Primary repaired `2.3`: adding the gap-length bound `(k j).1 - (k i).1 ≤ L` from
`as2.tex:330` yields an edge-weighting `w` of size at most `L * (2 * L + 1)`. -/
theorem getweights {W : Type*} {H : SimpleGraph W} {L : ℕ} (hL : 1 ≤ L)
    {K : Set ℤ} (hK : IsIntInterval K) (Q : IndexedPath H K)
    {J : Set ℤ} (k : J → K)
    (hk_mono : StrictMono (fun j : J ↦ (k j).1))
    (hcov : ∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1)
    (hgap_idx : ∀ ⦃i j : J⦄, i.1 ≤ j.1 →
      (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) → j.1 - i.1 ≤ L)
    (hgap_len : ∀ ⦃i j : J⦄, i.1 < j.1 →
      (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) → (k j).1 - (k i).1 ≤ L)
    (hedist : ∀ ⦃i j : J⦄, i.1 < j.1 →
      ((j.1 - i.1).natAbs : ℕ∞) ≤ L * H.edist (Q.vert (k i)) (Q.vert (k j)))
    (_hdistQ : ∀ ⦃i j : J⦄, i.1 < j.1 → (k j).1 - (k i).1 ≤ L * (j.1 - i.1)) :
    ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w (L * (2 * L + 1)) ∧
      IsWeightedPathGeodesic w Q ∧
      ∀ ⦃i j : J⦄, i.1 ≤ j.1 →
        H.edistWeight w (Q.vert (k i)) (Q.vert (k j)) = ((j.1 - i.1).natAbs : ℕ∞) := by
  refine getweights_core hK Q k hk_mono hcov hgap_len hedist fun i j hij hcons ↦ ?_
  have := hgap_idx hij.le hcons
  exact (by omega : (j.1 - i.1).natAbs ≤ L).trans (Nat.le_mul_of_pos_right L (by omega))

/-- Alternative bound-repaired `2.3`: keeping only the literal hypotheses of `as2.tex:313-326`
yields an edge-weighting `w` of size at most `L * (2 * L ^ 2 + 1)`. -/
theorem getweights_bound_repaired {W : Type*} {H : SimpleGraph W} {L : ℕ} (hL : 1 ≤ L)
    {K : Set ℤ} (hK : IsIntInterval K) (Q : IndexedPath H K)
    {J : Set ℤ} (k : J → K)
    (hk_mono : StrictMono (fun j : J ↦ (k j).1))
    (hcov : ∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1)
    (hgap_idx : ∀ ⦃i j : J⦄, i.1 ≤ j.1 →
      (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) → j.1 - i.1 ≤ L)
    (hedist : ∀ ⦃i j : J⦄, i.1 < j.1 →
      ((j.1 - i.1).natAbs : ℕ∞) ≤ L * H.edist (Q.vert (k i)) (Q.vert (k j)))
    (hdistQ : ∀ ⦃i j : J⦄, i.1 < j.1 → (k j).1 - (k i).1 ≤ L * (j.1 - i.1)) :
    ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w (L * (2 * L ^ 2 + 1)) ∧
      IsWeightedPathGeodesic w Q ∧
      ∀ ⦃i j : J⦄, i.1 ≤ j.1 →
        H.edistWeight w (Q.vert (k i)) (Q.vert (k j)) = ((j.1 - i.1).natAbs : ℕ∞) := by
  refine getweights_core hK Q k hk_mono hcov (fun i j hij hcons ↦ ?_) hedist
    fun i j hij hcons ↦ ?_
  · have := mul_le_mul_of_nonneg_left (hgap_idx hij.le hcons) (by positivity : (0 : ℤ) ≤ L)
    exact (hdistQ hij).trans (by simpa [sq] using this)
  · have := hgap_idx hij.le hcons
    exact (by omega : (j.1 - i.1).natAbs ≤ L).trans (Nat.le_mul_of_pos_right L (by positivity))

private def chordPath273 : SimpleGraph (Fin 273) where
  Adj u v := (pathGraph 273).Adj u v ∨ (u = 8 ∧ v = 264) ∨ (u = 264 ∧ v = 8)
  symm := ⟨fun _ _ h ↦ by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [adj_symm]⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact (pathGraph 273).ne_of_adj h rfl
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)⟩

private def chordEndDist (x : Fin 273) : ℕ :=
  min ((x.1 : ℤ) - 8).natAbs ((x.1 : ℤ) - 264).natAbs

private lemma chordPath273_walk_bound {u v : Fin 273} (p : chordPath273.Walk u v) :
    ((u.1 : ℤ) - v.1).natAbs ≤ p.length ∨ chordEndDist u + 1 + chordEndDist v ≤ p.length := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons a b c hab q ih =>
    have hlen : (Walk.cons hab q).length = q.length + 1 := rfl
    rcases hab with hpath | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pathGraph_adj] at hpath
      have hcd : chordEndDist a ≤ chordEndDist b + 1 := by simp only [chordEndDist]; omega
      rcases ih with h | h <;> [left; right] <;> omega
    · have : chordEndDist 8 = 0 := by decide
      have : chordEndDist c ≤ ((264 : ℤ) - c.1).natAbs := by simp only [chordEndDist]; omega
      rcases ih with h | h <;> right <;> omega
    · have : chordEndDist 264 = 0 := by decide
      have : chordEndDist c ≤ ((8 : ℤ) - c.1).natAbs := by simp only [chordEndDist]; omega
      rcases ih with h | h <;> right <;> omega

/-- Disproof of literal `2.3` (`as2.tex:313-326`): with `L = 4`, `J = {4*m | m ≤ 17}`,
and `H = pathGraph 273` plus chord `s(8, 264)`, all literal hypotheses hold at `r_{4m} = 16*m`
yet any weighting making `Q` a `w`-geodesic and matching distances on `J` exceeds `4*(2*4+1)`. -/
theorem not_getweights_literal :
    ¬ (∀ {W : Type} {H : SimpleGraph W} {L : ℕ} (_hL : 1 ≤ L)
      {K : Set ℤ} (_hK : IsIntInterval K) (Q : IndexedPath H K)
      {J : Set ℤ} (k : J → K),
        StrictMono (fun j : J ↦ (k j).1) →
        (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) →
        (∀ ⦃i j : J⦄, i.1 ≤ j.1 → (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) → j.1 - i.1 ≤ L) →
        (∀ ⦃i j : J⦄, i.1 < j.1 →
          ((j.1 - i.1).natAbs : ℕ∞) ≤ L * H.edist (Q.vert (k i)) (Q.vert (k j))) →
        (∀ ⦃i j : J⦄, i.1 < j.1 → (k j).1 - (k i).1 ≤ L * (j.1 - i.1)) →
        ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w (L * (2 * L + 1)) ∧
          IsWeightedPathGeodesic w Q ∧
          ∀ ⦃i j : J⦄, i.1 ≤ j.1 →
            H.edistWeight w (Q.vert (k i)) (Q.vert (k j)) = ((j.1 - i.1).natAbs : ℕ∞)) := by
  intro hlit
  let K : Set ℤ := Set.Icc 0 272
  let Q : IndexedPath chordPath273 K :=
    { vert := fun t ↦ ⟨t.1.toNat, by have := t.2; simp only [K, Set.mem_Icc] at this; omega⟩
      injective := fun t₁ t₂ heq ↦ Subtype.ext (by
        have := t₁.2; have := t₂.2; simp only [K, Set.mem_Icc] at *
        have := congrArg Fin.val heq; dsimp at this; omega)
      adj_succ := fun i hi hi1 ↦ by
        simp only [K, Set.mem_Icc] at hi hi1; left; rw [pathGraph_adj]; left; dsimp; omega }
  let J : Set ℤ := { j : ℤ | ∃ m : ℕ, m ≤ 17 ∧ j = 4 * (m : ℤ) }
  let mkJ (m : ℕ) (hm : m ≤ 17) : J := ⟨4 * m, m, hm, rfl⟩
  let k : J → K := fun j ↦ ⟨4 * j.1, by rcases j.2 with ⟨m, _, _⟩; simp [K]; omega⟩
  have hk_mono : StrictMono (fun j : J ↦ (k j).1) := fun a b hab ↦ by
    change (a.1 : ℤ) < b.1 at hab; change 4 * a.1 < 4 * b.1; omega
  have hcov : ∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1 := fun t ↦
    ⟨mkJ 0 (by omega), mkJ 17 le_rfl, by
      have ht : 0 ≤ t.1 ∧ t.1 ≤ 272 := t.2; dsimp [k, mkJ]; omega⟩
  have hgap : ∀ ⦃i j : J⦄, i.1 ≤ j.1 →
      (∀ m : ℤ, i.1 < m → m < j.1 → m ∉ J) → j.1 - i.1 ≤ (4 : ℕ) := by
    intro i j _ hcons; rcases i.2 with ⟨a, _, _⟩; rcases j.2 with ⟨b, _, _⟩
    by_contra hgt; push Not at hgt
    exact hcons (4 * ((a + 1 : ℕ) : ℤ)) (by omega) (by omega) ⟨a + 1, by omega, rfl⟩
  have hedist : ∀ ⦃i j : J⦄, i.1 < j.1 →
      ((j.1 - i.1).natAbs : ℕ∞) ≤ (4 : ℕ) * chordPath273.edist (Q.vert (k i)) (Q.vert (k j)) := by
    intro i j hij; rcases i.2 with ⟨a, _, _⟩; rcases j.2 with ⟨b, _, _⟩
    have hed : ((b - a : ℕ) : ℕ∞) ≤ chordPath273.edist (Q.vert (k i)) (Q.vert (k j)) := by
      by_cases hr : chordPath273.Reachable (Q.vert (k i)) (Q.vert (k j))
      · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist; rw [← hp]; apply Nat.cast_le.mpr
        have h1 : 8 ≤ chordEndDist (Q.vert (k i)) := by dsimp [Q, k, chordEndDist]; omega
        have h2 : 8 ≤ chordEndDist (Q.vert (k j)) := by dsimp [Q, k, chordEndDist]; omega
        rcases chordPath273_walk_bound p with h | h <;> [dsimp [Q, k] at h; skip] <;> omega
      · rw [edist_eq_top_of_not_reachable hr]; exact le_top
    have hlhs : (4 : ℕ∞) * ((b - a : ℕ) : ℕ∞) = ((j.1 - i.1).natAbs : ℕ∞) := by norm_cast; omega
    exact hlhs ▸ mul_le_mul_of_nonneg_left hed (by simp)
  obtain ⟨w, hwsize, hwgeo, hdist⟩ := hlit (by omega : 1 ≤ 4) (isIntInterval_Icc 0 272) Q k
    hk_mono hcov hgap hedist (fun _ _ _ ↦ by dsimp [k]; omega)
  have hgeo := (isWeightedPathGeodesic_iff.mp hwgeo).2
  have hnat_seg : ∀ a b : J, a.1 ≤ b.1 →
      Q.segmentWeight w (k a).1 (k b).1 = (b.1 - a.1).natAbs := fun a b hab ↦
    Nat.cast_injective ((hgeo (hk_mono.monotone hab)).symm.trans (hdist hab))
  have h0_8 : Q.segmentWeight w 0 8 ≤ 4 :=
    (segmentWeight_mono Q w le_rfl (by omega) (by dsimp [k, mkJ]; omega)).trans_eq
      (hnat_seg (mkJ 0 (by omega)) (mkJ 1 (by omega)) (by dsimp [mkJ]; omega))
  have h264_272 : Q.segmentWeight w 264 272 ≤ 4 :=
    (segmentWeight_mono Q w (by dsimp [k, mkJ]; omega) (by omega) le_rfl).trans_eq
      (hnat_seg (mkJ 16 (by omega)) (mkJ 17 le_rfl) (by dsimp [mkJ]; omega))
  have h8_264 : Q.segmentWeight w 8 264 ≤ 36 := by
    have hk8 : (8 : ℤ) ∈ K := by simp [K]
    have hk264 : (264 : ℤ) ∈ K := by simp [K]
    have hadj : chordPath273.Adj (Q.vert ⟨8, hk8⟩) (Q.vert ⟨264, hk264⟩) := by
      change chordPath273.Adj 8 264; right; left; exact ⟨rfl, rfl⟩
    exact Nat.cast_le.mp ((hgeo (i := ⟨8, hk8⟩) (j := ⟨264, hk264⟩)
      (by change (8 : ℤ) ≤ 264; omega)).symm.le.trans
        ((chordPath273.edistWeight_adj_le w hadj).trans
          (Nat.cast_le.mpr ((hasWeightSizeLe_iff.mp hwsize) _ (by simpa using hadj)))))
  have hnat0_68 : Q.segmentWeight w 0 272 = 68 :=
    hnat_seg (mkJ 0 (by omega)) (mkJ 17 le_rfl) (by dsimp [mkJ]; omega)
  have := Q.segmentWeight_add w (by omega : (0 : ℤ) ≤ 8) (by omega : (8 : ℤ) ≤ 264)
  have := Q.segmentWeight_add w (by omega : (0 : ℤ) ≤ 264) (by omega : (264 : ℤ) ≤ 272)
  omega

end Papers.arxiv_2509_09031
