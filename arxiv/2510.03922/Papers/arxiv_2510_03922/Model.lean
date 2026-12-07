module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Probability.Percolation.CorrelationInequality


/-!
# Long-Range Oriented Percolation Model on Regular Trees

This module formalizes the foundational objects of Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Section 1):

1. **Rooted oriented $d$-ary tree and long-range edges**:
   `TreeVertex d` (`List (Fin d)`), root `rootVertex d`, prefix ancestor relation `u <+: v`,
   and directed long-range edges `LongRangeEdge d k` of strictly increasing lengths
   $k_1 < k_2 < \dots < k_m$.
2. **Product Bernoulli percolation measure and open connectivity**:
   `percMeasure d k p` built on `ProbabilityTheory.bernoulliProdMeasure`, open adjacency
   `OpenAdj`, directed open paths `OpenPath`, forward cluster `openCluster`, and measurability
   of the infinite-cluster event `percolatesEvent`.
3. **Percolation probability, monotonicity, critical surface, and two-length critical curves**:
   `theta d k p`, monotonicity `theta_mono` via FKG/stochastic domination, boundary values,
   the critical surface `criticalSurface d k` in $[0, 1]^m$, and the two-length critical
   parameter functions `pc d l k q` and `qc d l k p`.

## Main declarations

- `Papers.arxiv_2510_03922.TreeVertex`, `Papers.arxiv_2510_03922.rootVertex`:
  vertices and root of the rooted oriented $d$-ary tree.
- `Papers.arxiv_2510_03922.LongRangeEdge`, `Papers.arxiv_2510_03922.longRangeEdgeEquiv`:
  directed long-range edges of lengths $k_1 < \dots < k_m$ and their parameterization by
  `(u, j, suffix)`.
- `Papers.arxiv_2510_03922.percMeasure`, `Papers.arxiv_2510_03922.OpenPath`,
  `Papers.arxiv_2510_03922.openCluster`, `Papers.arxiv_2510_03922.percolatesEvent`:
  Bernoulli product percolation law, directed open paths, forward clusters, and percolation event.
- `Papers.arxiv_2510_03922.theta`, `Papers.arxiv_2510_03922.theta_mono`,
  `Papers.arxiv_2510_03922.criticalSurface`: percolation probability and critical surface
  $\mathcal{S}_c \subseteq [0, 1]^m$.
- `Papers.arxiv_2510_03922.thetaTwo`, `Papers.arxiv_2510_03922.pc`,
  `Papers.arxiv_2510_03922.qc`: two-length ($m = 2$) percolation probability and critical
  parameter functions $p_c(q)$ and $q_c(p)$.

## Source correspondence

- `multirange251208.tex`, Section 1 (lines 98–111, 146–154):
  definitions of $\mathcal{V}$, $u \to v$, $\mathcal{C}(v)$, $\theta(\mathbf{p})$,
  $\mathcal{S}_c$, $p_c(q)$, and $q_c(p)$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2510_03922

/-! ### 1. Rooted oriented $d$-ary tree and long-range edges -/

section TreeAndEdges

/-- Vertices of the rooted oriented $d$-ary tree, represented by finite words in `Fin d`. -/
abbrev TreeVertex (d : ℕ) := List (Fin d)

/-- The root vertex $o$ of the rooted oriented $d$-ary tree. -/
def rootVertex (d : ℕ) : TreeVertex d := []

/-- Definitional unfolding of `rootVertex`. -/
theorem rootVertex_def (d : ℕ) : rootVertex d = [] := rfl

@[simp]
theorem rootVertex_length (d : ℕ) : (rootVertex d).length = 0 := rfl

@[simp]
theorem rootVertex_isPrefix {d : ℕ} (v : TreeVertex d) : rootVertex d <+: v :=
  List.nil_prefix

/-- A directed long-range edge $(u, v)$ in the rooted oriented $d$-ary tree whose length
$d(u, v) = |v| - |u|$ belongs to $\{k_1, \dots, k_m\}$. -/
abbrev LongRangeEdge {m : ℕ} (d : ℕ) (k : Fin m → ℕ) : Type :=
  { e : TreeVertex d × TreeVertex d //
      ∃ j : Fin m, e.1 <+: e.2 ∧ e.2.length = e.1.length + k j }

/-- Constructor for `LongRangeEdge`. -/
def LongRangeEdge.mk' {m d : ℕ} {k : Fin m → ℕ} (u v : TreeVertex d) (j : Fin m)
    (hpref : u <+: v) (hlen : v.length = u.length + k j) : LongRangeEdge d k :=
  ⟨(u, v), ⟨j, hpref, hlen⟩⟩

@[simp]
theorem LongRangeEdge.mk'_fst {m d : ℕ} {k : Fin m → ℕ} (u v : TreeVertex d) (j : Fin m)
    (hpref : u <+: v) (hlen : v.length = u.length + k j) :
    (LongRangeEdge.mk' u v j hpref hlen).1.1 = u := rfl

@[simp]
theorem LongRangeEdge.mk'_snd {m d : ℕ} {k : Fin m → ℕ} (u v : TreeVertex d) (j : Fin m)
    (hpref : u <+: v) (hlen : v.length = u.length + k j) :
    (LongRangeEdge.mk' u v j hpref hlen).1.2 = v := rfl

/-- The length-class index $j \in \mathrm{Fin}\,m$ of a long-range edge. -/
noncomputable def LongRangeEdge.typeIdx {m d : ℕ} {k : Fin m → ℕ}
    (e : LongRangeEdge d k) : Fin m :=
  Classical.choose e.2

theorem LongRangeEdge.typeIdx_spec {m d : ℕ} {k : Fin m → ℕ} (e : LongRangeEdge d k) :
    e.1.1 <+: e.1.2 ∧ e.1.2.length = e.1.1.length + k e.typeIdx :=
  Classical.choose_spec e.2

theorem LongRangeEdge.typeIdx_mk' {m d : ℕ} {k : Fin m → ℕ} (hk : StrictMono k)
    (u v : TreeVertex d) (j : Fin m) (hpref : u <+: v) (hlen : v.length = u.length + k j) :
    (LongRangeEdge.mk' u v j hpref hlen).typeIdx = j := by
  have hspec := (LongRangeEdge.mk' u v j hpref hlen).typeIdx_spec.2
  simp only [LongRangeEdge.mk'_fst, LongRangeEdge.mk'_snd] at hspec
  exact hk.injective (by omega)

private theorem sigma_fin_ext {m d : ℕ} {k : Fin m → ℕ} {j₁ j₂ : Fin m}
    {s₁ : Fin (k j₁) → Fin d} {s₂ : Fin (k j₂) → Fin d} (hj : j₁ = j₂)
    (hs : ∀ (i : ℕ) (h₁ : i < k j₁) (h₂ : i < k j₂), s₁ ⟨i, h₁⟩ = s₂ ⟨i, h₂⟩) :
    (⟨j₁, s₁⟩ : (j : Fin m) × (Fin (k j) → Fin d)) = ⟨j₂, s₂⟩ := by
  subst hj
  exact congrArg (Sigma.mk j₁) (funext fun i ↦ hs i.1 i.2 i.2)

/-- Equivalence between `(u, j, s)` (start vertex, length index, and $k_j$-step descendant suffix)
and `LongRangeEdge d k` when $k$ is strictly increasing. -/
noncomputable def longRangeEdgeEquiv {m d : ℕ} {k : Fin m → ℕ} (hk : StrictMono k) :
    ((TreeVertex d) × (j : Fin m) × (Fin (k j) → Fin d)) ≃ LongRangeEdge d k where
  toFun t :=
    LongRangeEdge.mk' t.1 (t.1 ++ List.ofFn t.2.2) t.2.1
      (List.prefix_append t.1 _) (by simp)
  invFun e :=
    ⟨e.1.1, e.typeIdx, fun i ↦ (e.1.2.drop e.1.1.length)[i.1]'(by
      have hlen := e.typeIdx_spec.2
      simp only [List.length_drop]
      omega)⟩
  left_inv t := by
    rcases t with ⟨u, j, s⟩
    refine Prod.ext rfl (sigma_fin_ext ?_ fun i h₁ h₂ ↦ ?_)
    · exact LongRangeEdge.typeIdx_mk' hk u (u ++ List.ofFn s) j (List.prefix_append u _) (by simp)
    · simp
  right_inv e := by
    apply Subtype.ext
    ext1
    · rfl
    · simp only [LongRangeEdge.mk'_snd]
      have hspec := e.typeIdx_spec
      rcases hspec.1 with ⟨suf, hsuf⟩
      have hdrop_eq : e.1.2.drop e.1.1.length = suf := by
        rw [← hsuf]
        exact List.drop_left
      have hdrop : List.ofFn (fun i : Fin (k e.typeIdx) ↦
          (e.1.2.drop e.1.1.length)[i.1]'(by simp [hspec.2])) =
          e.1.2.drop e.1.1.length := by
        apply List.ext_getElem
        · simp [hspec.2]
        · intro n hn₁ hn₂
          simp
      rw [hdrop, hdrop_eq, hsuf]

end TreeAndEdges

/-! ### 2. Product Bernoulli percolation measure, open paths, and clusters -/

section PercolationMeasure

/-- Edge-wise opening probability vector on `LongRangeEdge d k` induced by
$\mathbf{p} \in [0, 1]^m$. -/
noncomputable def edgeProbVec {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (p : Fin m → unitInterval) :
    LongRangeEdge d k → unitInterval :=
  fun e ↦ p e.typeIdx

theorem edgeProbVec_def {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (p : Fin m → unitInterval) :
    edgeProbVec d k p = fun e ↦ p e.typeIdx := rfl

@[simp]
theorem edgeProbVec_apply {m d : ℕ} (k : Fin m → ℕ) (p : Fin m → unitInterval)
    (e : LongRangeEdge d k) :
    edgeProbVec d k p e = p e.typeIdx := rfl

theorem edgeProbVec_mono {m : ℕ} (d : ℕ) (k : Fin m → ℕ) {p q : Fin m → unitInterval}
    (hpq : p ≤ q) :
    edgeProbVec d k p ≤ edgeProbVec d k q :=
  fun e ↦ hpq e.typeIdx

/-- The product Bernoulli percolation probability measure $\mathbb{P}_{\mathbf{p}}$ on edge
configurations `LongRangeEdge d k → Bool`. -/
noncomputable def percMeasure {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (p : Fin m → unitInterval) :
    Measure (LongRangeEdge d k → Bool) :=
  ProbabilityTheory.bernoulliProdMeasure (edgeProbVec d k p)

theorem percMeasure_def {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (p : Fin m → unitInterval) :
    percMeasure d k p = ProbabilityTheory.bernoulliProdMeasure (edgeProbVec d k p) := rfl

instance instIsProbabilityMeasurePercMeasure {m : ℕ} (d : ℕ) (k : Fin m → ℕ)
    (p : Fin m → unitInterval) : IsProbabilityMeasure (percMeasure d k p) :=
  ProbabilityTheory.instIsProbabilityMeasureBernoulliProdMeasure (edgeProbVec d k p)

/-- Single-step open directed long-range edge from `u` to `v` in configuration `ω`. -/
def OpenAdj {m d : ℕ} (k : Fin m → ℕ) (ω : LongRangeEdge d k → Bool)
    (u v : TreeVertex d) : Prop :=
  ∃ h : ∃ j : Fin m, u <+: v ∧ v.length = u.length + k j, ω ⟨(u, v), h⟩ = true

theorem OpenAdj.isPrefix {m d : ℕ} {k : Fin m → ℕ} {ω : LongRangeEdge d k → Bool}
    {u v : TreeVertex d} (h : OpenAdj k ω u v) : u <+: v :=
  let ⟨⟨_, hp, _⟩, _⟩ := h
  hp

theorem OpenAdj.length_eq {m d : ℕ} {k : Fin m → ℕ} {ω : LongRangeEdge d k → Bool}
    {u v : TreeVertex d} (h : OpenAdj k ω u v) : ∃ j : Fin m, v.length = u.length + k j :=
  let ⟨⟨j, _, hl⟩, _⟩ := h
  ⟨j, hl⟩

theorem OpenAdj.mono {m d : ℕ} {k : Fin m → ℕ} {ω₁ ω₂ : LongRangeEdge d k → Bool}
    (hω : ω₁ ≤ ω₂) {u v : TreeVertex d} (h : OpenAdj k ω₁ u v) : OpenAdj k ω₂ u v := by
  rcases h with ⟨h, hopen⟩
  refine ⟨h, ?_⟩
  have hle := hω ⟨(u, v), h⟩
  rw [hopen] at hle
  cases hval : ω₂ ⟨(u, v), h⟩
  · rw [hval] at hle
    exact absurd (hle rfl) Bool.false_ne_true
  · rfl

/-- Directed open path $u \to v$ in configuration `ω`
(reflexive-transitive closure of `OpenAdj`). -/
def OpenPath {m d : ℕ} (k : Fin m → ℕ) (ω : LongRangeEdge d k → Bool)
    (u v : TreeVertex d) : Prop :=
  Relation.ReflTransGen (OpenAdj k ω) u v

theorem OpenPath.refl {m d : ℕ} (k : Fin m → ℕ) (ω : LongRangeEdge d k → Bool)
    (u : TreeVertex d) : OpenPath k ω u u :=
  Relation.ReflTransGen.refl

theorem OpenPath.trans {m d : ℕ} {k : Fin m → ℕ} {ω : LongRangeEdge d k → Bool}
    {u v w : TreeVertex d} (h₁ : OpenPath k ω u v) (h₂ : OpenPath k ω v w) :
    OpenPath k ω u w :=
  Relation.ReflTransGen.trans h₁ h₂

theorem OpenPath.single {m d : ℕ} {k : Fin m → ℕ} {ω : LongRangeEdge d k → Bool}
    {u v : TreeVertex d} (h : OpenAdj k ω u v) : OpenPath k ω u v :=
  Relation.ReflTransGen.single h

theorem OpenPath.isPrefix {m d : ℕ} {k : Fin m → ℕ} {ω : LongRangeEdge d k → Bool}
    {u v : TreeVertex d} (h : OpenPath k ω u v) : u <+: v := by
  induction h with
  | refl => exact List.prefix_rfl
  | tail _ hstep ih => exact ih.trans hstep.isPrefix

theorem OpenPath.length_le {m d : ℕ} {k : Fin m → ℕ} {ω : LongRangeEdge d k → Bool}
    {u v : TreeVertex d} (h : OpenPath k ω u v) : u.length ≤ v.length :=
  h.isPrefix.length_le

theorem OpenPath.mono {m d : ℕ} {k : Fin m → ℕ} {ω₁ ω₂ : LongRangeEdge d k → Bool}
    (hω : ω₁ ≤ ω₂) {u v : TreeVertex d} (h : OpenPath k ω₁ u v) : OpenPath k ω₂ u v := by
  induction h with
  | refl => exact OpenPath.refl k ω₂ u
  | tail _ hstep ih => exact ih.trans (OpenPath.single (hstep.mono hω))

/-- The forward open cluster $\mathcal{C}(v) = \{w \in \mathcal{V} : v \to w\}$ of `v`. -/
def openCluster {m d : ℕ} (k : Fin m → ℕ) (ω : LongRangeEdge d k → Bool)
    (v : TreeVertex d) : Set (TreeVertex d) :=
  { w | OpenPath k ω v w }

theorem mem_openCluster {m d : ℕ} {k : Fin m → ℕ} {ω : LongRangeEdge d k → Bool}
    {v w : TreeVertex d} : w ∈ openCluster k ω v ↔ OpenPath k ω v w := Iff.rfl

theorem openCluster_mono {m d : ℕ} {k : Fin m → ℕ} {ω₁ ω₂ : LongRangeEdge d k → Bool}
    (hω : ω₁ ≤ ω₂) (v : TreeVertex d) : openCluster k ω₁ v ⊆ openCluster k ω₂ v :=
  fun _ hw ↦ hw.mono hω

/-- The percolation event $\{|\mathcal{C}(o)| = \infty\}$ on configuration space. -/
def percolatesEvent {m : ℕ} (d : ℕ) (k : Fin m → ℕ) : Set (LongRangeEdge d k → Bool) :=
  { ω | (openCluster k ω (rootVertex d)).Infinite }

theorem isUpperSet_openPath {m d : ℕ} (k : Fin m → ℕ) (u v : TreeVertex d) :
    IsUpperSet { ω : LongRangeEdge d k → Bool | OpenPath k ω u v } :=
  fun _ _ hω h ↦ h.mono hω

theorem isUpperSet_percolatesEvent {m : ℕ} (d : ℕ) (k : Fin m → ℕ) :
    IsUpperSet (percolatesEvent d k) :=
  fun _ _ hω hinf ↦ hinf.mono (openCluster_mono hω (rootVertex d))

private abbrev prefixSub {d : ℕ} (w : TreeVertex d) : Type :=
  { z : TreeVertex d // z <+: w }

private noncomputable instance instFintypePrefixSub {d : ℕ} (w : TreeVertex d) :
    Fintype (prefixSub w) :=
  Fintype.ofEquiv { z : TreeVertex d // z ∈ w.inits }
    (Equiv.subtypeEquivRight fun z ↦ List.mem_inits z w)

private theorem openPath_iff_bounded_chain {m d : ℕ} (k : Fin m → ℕ)
    (ω : LongRangeEdge d k → Bool) (u w : TreeVertex d) :
    OpenPath k ω u w ↔
      ∃ n ≤ w.length, ∃ f : Fin (n + 1) → prefixSub w,
        (f 0).1 = u ∧ (f (Fin.last n)).1 = w ∧
          StrictMono (fun i : Fin (n + 1) ↦ (f i).1.length) ∧
          ∀ i : Fin n, OpenAdj k ω (f i.castSucc).1 (f i.succ).1 := by
  constructor
  · intro h
    induction h with
    | refl =>
      refine ⟨0, Nat.zero_le _, fun _ ↦ ⟨u, List.prefix_rfl⟩, rfl, rfl, ?_,
        fun i ↦ Fin.elim0 i⟩
      intro i j hij
      omega
    | @tail b c hpath hstep ih =>
      rcases ih with ⟨n, hn, f, hf0, hfn, hmono, hchain⟩
      by_cases hbc : b = c
      · subst hbc
        exact ⟨n, hn, f, hf0, hfn, hmono, hchain⟩
      · have hb_lt : b.length < c.length := by
          have hpref := hstep.isPrefix
          exact lt_of_le_of_ne hpref.length_le fun heq ↦ hbc (hpref.eq_of_length heq)
        have hlen_chain : ∀ i : Fin (n + 1), (f 0).1.length + i.1 ≤ (f i).1.length := by
          intro i
          induction i using Fin.induction with
          | zero => simp
          | succ j ihj =>
            have hlt_j : (f j.castSucc).1.length < (f j.succ).1.length :=
              hmono Fin.castSucc_lt_succ
            change (f 0).1.length + (j.1 + 1) ≤ (f j.succ).1.length
            change (f 0).1.length + j.1 ≤ (f j.castSucc).1.length at ihj
            omega
        have hn_lt : n < c.length := by
          have := hlen_chain (Fin.last n)
          rw [hfn] at this
          simp only [Fin.val_last] at this
          omega
        let g : Fin (n + 2) → prefixSub c :=
          Fin.snoc (fun i ↦ ⟨(f i).1, (f i).2.trans hstep.isPrefix⟩) ⟨c, List.prefix_rfl⟩
        refine ⟨n + 1, Nat.succ_le_of_lt hn_lt, g, by simpa [g] using hf0, by simp [g], ?_, ?_⟩
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' ↦ ?_) j <;> intro hij
          · have hij' : i.1 < n + 1 := Fin.lt_def.mp hij
            let i0 : Fin (n + 1) := ⟨i.1, hij'⟩
            have hi_eq : i = i0.castSucc := Fin.ext rfl
            rw [hi_eq]
            simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt ((f i0).2.length_le) hb_lt
          · have hij' : i.1 < i'.1 := Fin.lt_def.mp hij
            let i0 : Fin (n + 1) := ⟨i.1, lt_trans hij' i'.2⟩
            have hi_eq : i = i0.castSucc := Fin.ext rfl
            rw [hi_eq]
            simp only [g, Fin.snoc_castSucc]
            exact hmono (Fin.lt_def.mpr hij')
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [g, Fin.snoc_castSucc]
            have hlast_eq : (f (Fin.last n)).1 = b := hfn
            simpa [hlast_eq] using hstep
          · intro j
            have hidx : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
            rw [hidx]
            simp only [g, Fin.snoc_castSucc]
            exact hchain j
  · rintro ⟨n, _, f, hf0, hfn, _, hchain⟩
    have hrec : ∀ r : ℕ, (hr : r ≤ n) → OpenPath k ω u (f ⟨r, Nat.lt_succ_of_le hr⟩).1 := by
      intro r hr
      induction r with
      | zero =>
        have h0 : (⟨0, Nat.lt_succ_of_le hr⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
        rw [h0, hf0]
        exact OpenPath.refl k ω u
      | succ r ihr =>
        have h1 := ihr (Nat.le_of_succ_le hr)
        have h2 := OpenPath.single (hchain ⟨r, hr⟩)
        exact h1.trans h2
    have hlast := hrec n le_rfl
    have hln : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [hln, hfn] at hlast
    exact hlast

/-- For every pair of vertices `u, w`, `{ω | OpenPath k ω u w}` is measurable. -/
theorem measurableSet_openPath {m d : ℕ} (k : Fin m → ℕ) (u w : TreeVertex d) :
    MeasurableSet { ω : LongRangeEdge d k → Bool | OpenPath k ω u w } := by
  have heq : { ω : LongRangeEdge d k → Bool | OpenPath k ω u w } =
      ⋃ n ∈ Finset.range (w.length + 1),
        ⋃ f ∈ { f : Fin (n + 1) → prefixSub w |
          (f 0).1 = u ∧ (f (Fin.last n)).1 = w ∧
            StrictMono (fun i : Fin (n + 1) ↦ (f i).1.length) },
          ⋂ i : Fin n, { ω | OpenAdj k ω (f i.castSucc).1 (f i.succ).1 } := by
    ext ω
    simp only [Set.mem_ofPred_eq, openPath_iff_bounded_chain, Finset.mem_range, Set.mem_iUnion,
      exists_prop, Set.mem_iInter]
    constructor
    · rintro ⟨n, hn, f, hf0, hfn, hmono, hchain⟩
      exact ⟨n, Nat.lt_succ_of_le hn, f, ⟨hf0, hfn, hmono⟩, hchain⟩
    · rintro ⟨n, hn, f, ⟨hf0, hfn, hmono⟩, hchain⟩
      exact ⟨n, Nat.le_of_lt_succ hn, f, hf0, hfn, hmono, hchain⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun n _ ↦ ?_
  refine Set.Finite.measurableSet_biUnion (Set.toFinite _) fun f _ ↦ ?_
  refine MeasurableSet.iInter fun i ↦ ?_
  by_cases hex : ∃ j : Fin m,
      (f i.castSucc).1 <+: (f i.succ).1 ∧ (f i.succ).1.length = (f i.castSucc).1.length + k j
  · let e : LongRangeEdge d k := ⟨((f i.castSucc).1, (f i.succ).1), hex⟩
    have hsub : { ω : LongRangeEdge d k → Bool | OpenAdj k ω (f i.castSucc).1 (f i.succ).1 } =
        (fun ω : LongRangeEdge d k → Bool ↦ ω e) ⁻¹' {true} := by
      ext ω
      simp [OpenAdj, hex, e]
    rw [hsub]
    exact measurable_pi_apply e (measurableSet_singleton true)
  · have hemp :
        { ω : LongRangeEdge d k → Bool | OpenAdj k ω (f i.castSucc).1 (f i.succ).1 } = ∅ := by
      ext ω
      simp [OpenAdj, hex]
    rw [hemp]
    exact MeasurableSet.empty

private theorem finite_treeVertex_length_lt (d N : ℕ) :
    { w : TreeVertex d | w.length < N }.Finite := by
  have heq : { w : TreeVertex d | w.length < N } =
      ⋃ r ∈ Finset.range N, Set.range (fun s : Fin r → Fin d ↦ List.ofFn s) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_range, Set.mem_iUnion, Set.mem_range]
    constructor
    · intro hw
      exact ⟨w.length, hw, fun i ↦ w.get i, List.ofFn_get w⟩
    · rintro ⟨r, hr, s, rfl⟩
      simpa using hr
  rw [heq]
  exact Finset.finite_toSet _ |>.biUnion fun r _ ↦ Set.finite_range _

private theorem infinite_set_treeVertex_iff {d : ℕ} (S : Set (TreeVertex d)) :
    S.Infinite ↔ ∀ N : ℕ, ∃ w ∈ S, N ≤ w.length := by
  constructor
  · intro hinf N
    by_contra hall
    push Not at hall
    exact hinf ((finite_treeVertex_length_lt d N).subset fun w hw ↦ hall w hw)
  · intro hunb hfin
    obtain ⟨B, hB⟩ := (hfin.image List.length).bddAbove
    obtain ⟨w, hwS, hlen⟩ := hunb (B + 1)
    have : w.length ≤ B := hB ⟨w, hwS, rfl⟩
    omega

/-- The percolation event $\{|\mathcal{C}(o)| = \infty\}$ is measurable. -/
theorem measurableSet_percolatesEvent {m : ℕ} (d : ℕ) (k : Fin m → ℕ) :
    MeasurableSet (percolatesEvent d k) := by
  have heq : percolatesEvent d k =
      ⋂ N : ℕ, ⋃ w : TreeVertex d, ⋃ (_ : N ≤ w.length),
        { ω | OpenPath k ω (rootVertex d) w } := by
    ext ω
    simp only [percolatesEvent, Set.mem_ofPred_eq, infinite_set_treeVertex_iff, mem_openCluster,
      Set.mem_iInter, Set.mem_iUnion]
    exact forall_congr' fun N ↦ ⟨fun ⟨w, h1, h2⟩ ↦ ⟨w, h2, h1⟩, fun ⟨w, h1, h2⟩ ↦ ⟨w, h2, h1⟩⟩
  rw [heq]
  refine MeasurableSet.iInter fun N ↦ ?_
  refine MeasurableSet.iUnion fun w ↦ ?_
  refine MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_openPath k (rootVertex d) w

end PercolationMeasure

/-! ### 3. Percolation probability, critical surface, and two-length critical curves -/

section CriticalSurfaceAndCurves

/-- The percolation probability
$\theta(\mathbf{p}) = \mathbb{P}_{\mathbf{p}}(|\mathcal{C}(o)| = \infty)$. -/
noncomputable def theta {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (p : Fin m → unitInterval) : ℝ :=
  (percMeasure d k p).real (percolatesEvent d k)

theorem theta_def {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (p : Fin m → unitInterval) :
    theta d k p = (percMeasure d k p).real (percolatesEvent d k) := rfl

theorem theta_nonneg {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (p : Fin m → unitInterval) :
    0 ≤ theta d k p :=
  ENNReal.toReal_nonneg

theorem theta_le_one {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (p : Fin m → unitInterval) :
    theta d k p ≤ 1 := by
  rw [theta_def, Measure.real]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- Monotonicity of $\theta(\mathbf{p})$ in $\mathbf{p} \in [0, 1]^m$. -/
theorem theta_mono {m : ℕ} (d : ℕ) (k : Fin m → ℕ) {p q : Fin m → unitInterval} (hpq : p ≤ q) :
    theta d k p ≤ theta d k q :=
  ProbabilityTheory.bernoulliProdMeasure_real_mono_of_isUpperSet
    (edgeProbVec_mono d k hpq) (isUpperSet_percolatesEvent d k) (measurableSet_percolatesEvent d k)

/-- At $\mathbf{p} = \mathbf{0}$, there is no percolation: $\theta(\mathbf{0}) = 0$. -/
theorem theta_zero {m : ℕ} (d : ℕ) (k : Fin m → ℕ) :
    theta d k 0 = 0 := by
  have h0 : edgeProbVec d k (0 : Fin m → unitInterval) =
      (0 : LongRangeEdge d k → unitInterval) := by
    ext e
    rfl
  rw [theta_def, percMeasure_def, h0, ProbabilityTheory.bernoulliProdMeasure_zero]
  simp only [Measure.real, Measure.dirac_apply' _ (measurableSet_percolatesEvent d k)]
  have hnotmem : (fun _ : LongRangeEdge d k ↦ false) ∉ percolatesEvent d k := by
    intro hmem
    obtain ⟨w, hw, hlen⟩ := (infinite_set_treeVertex_iff _).mp hmem 1
    rw [mem_openCluster] at hw
    induction hw with
    | refl => simp at hlen
    | @tail b c _ hstep _ =>
      rcases hstep with ⟨h, hopen⟩
      simp at hopen
  simp [hnotmem]

/-- The critical surface $\mathcal{S}_c \subseteq [0, 1]^m$, defined as the topological
boundary between $\{\mathbf{p} \in [0, 1]^m : \theta(\mathbf{p}) > 0\}$ and
$\{\mathbf{p} \in [0, 1]^m : \theta(\mathbf{p}) = 0\}$. -/
def criticalSurface {m : ℕ} (d : ℕ) (k : Fin m → ℕ) : Set (Fin m → unitInterval) :=
  closure { p : Fin m → unitInterval | 0 < theta d k p } ∩
    closure { p : Fin m → unitInterval | theta d k p = 0 }

theorem criticalSurface_def {m : ℕ} (d : ℕ) (k : Fin m → ℕ) :
    criticalSurface d k =
      closure { p : Fin m → unitInterval | 0 < theta d k p } ∩
        closure { p : Fin m → unitInterval | theta d k p = 0 } :=
  rfl

/-- Two-length vector `![l, k] : Fin 2 → ℕ`. -/
def twoEdgeLengths (l k : ℕ) : Fin 2 → ℕ := ![l, k]

theorem twoEdgeLengths_def (l k : ℕ) : twoEdgeLengths l k = ![l, k] := rfl

/-- Two-parameter probability vector `![p, q] : Fin 2 → unitInterval`. -/
def twoEdgeProb (p q : unitInterval) : Fin 2 → unitInterval := ![p, q]

theorem twoEdgeProb_def (p q : unitInterval) : twoEdgeProb p q = ![p, q] := rfl

/-- Percolation probability $\theta(p, q)$ for the two-edge model with lengths $(l, k)$. -/
noncomputable def thetaTwo (d l k : ℕ) (p q : unitInterval) : ℝ :=
  theta d (twoEdgeLengths l k) (twoEdgeProb p q)

theorem thetaTwo_def (d l k : ℕ) (p q : unitInterval) :
    thetaTwo d l k p q = theta d (twoEdgeLengths l k) (twoEdgeProb p q) := rfl

theorem thetaTwo_nonneg (d l k : ℕ) (p q : unitInterval) : 0 ≤ thetaTwo d l k p q :=
  theta_nonneg d _ _

theorem thetaTwo_le_one (d l k : ℕ) (p q : unitInterval) : thetaTwo d l k p q ≤ 1 :=
  theta_le_one d _ _

theorem thetaTwo_mono (d l k : ℕ) {p₁ p₂ q₁ q₂ : unitInterval} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    thetaTwo d l k p₁ q₁ ≤ thetaTwo d l k p₂ q₂ := by
  refine theta_mono d (twoEdgeLengths l k) fun i ↦ ?_
  fin_cases i
  · exact hp
  · exact hq

/-- Critical short-edge probability $p_c(q) := \inf \{p \in (0, 1) : \theta(p, q) > 0\}$. -/
noncomputable def pc (d l k : ℕ) (q : unitInterval) : ℝ :=
  sInf { p : ℝ | 0 < p ∧ p < 1 ∧ 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one p) q }

/-- Critical long-edge probability $q_c(p) := \inf \{q \in (0, 1) : \theta(p, q) > 0\}$. -/
noncomputable def qc (d l k : ℕ) (p : unitInterval) : ℝ :=
  sInf { q : ℝ | 0 < q ∧ q < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one q) }

theorem pc_def (d l k : ℕ) (q : unitInterval) :
    pc d l k q =
      sInf { p : ℝ | 0 < p ∧ p < 1 ∧ 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one p) q } := rfl

theorem qc_def (d l k : ℕ) (p : unitInterval) :
    qc d l k p =
      sInf { q : ℝ | 0 < q ∧ q < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one q) } := rfl

theorem pc_nonneg (d l k : ℕ) (q : unitInterval) : 0 ≤ pc d l k q :=
  Real.sInf_nonneg fun _ ⟨hp0, _, _⟩ ↦ hp0.le

theorem qc_nonneg (d l k : ℕ) (p : unitInterval) : 0 ≤ qc d l k p :=
  Real.sInf_nonneg fun _ ⟨hq0, _, _⟩ ↦ hq0.le

theorem pc_le_one (d l k : ℕ) (q : unitInterval) : pc d l k q ≤ 1 := by
  rcases Set.eq_empty_or_nonempty
      { p : ℝ | 0 < p ∧ p < 1 ∧ 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one p) q } with
    hemp | hne
  · rw [pc_def, hemp, Real.sInf_empty]
    norm_num
  · obtain ⟨p, hp⟩ := hne
    have hbdd : BddBelow
        { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one x) q } :=
      ⟨0, fun _ hx ↦ hx.1.le⟩
    exact (csInf_le hbdd hp).trans hp.2.1.le

theorem qc_le_one (d l k : ℕ) (p : unitInterval) : qc d l k p ≤ 1 := by
  rcases Set.eq_empty_or_nonempty
      { q : ℝ | 0 < q ∧ q < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one q) } with
    hemp | hne
  · rw [qc_def, hemp, Real.sInf_empty]
    norm_num
  · obtain ⟨q, hq⟩ := hne
    have hbdd : BddBelow
        { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one x) } :=
      ⟨0, fun _ hx ↦ hx.1.le⟩
    exact (csInf_le hbdd hq).trans hq.2.1.le

theorem thetaTwo_eq_zero_of_lt_qc {d l k : ℕ} {p : unitInterval} {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (hlt : (q : ℝ) < qc d l k p) :
    thetaTwo d l k p q = 0 := by
  by_contra hne
  have hpos : 0 < thetaTwo d l k p q := lt_of_le_of_ne (thetaTwo_nonneg d l k p q) (Ne.symm hne)
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) = q :=
    Set.projIcc_of_mem zero_le_one q.2
  have hmem : (q : ℝ) ∈
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨hq0, hq1, by rwa [hproj]⟩
  have hbdd : BddBelow
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  have hle : qc d l k p ≤ (q : ℝ) := csInf_le hbdd hmem
  exact not_lt_of_ge hle hlt

theorem thetaTwo_pos_of_gt_qc {d l k : ℕ} {p : unitInterval} {q : unitInterval}
    (hne : { x : ℝ | 0 < x ∧ x < 1 ∧
      0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one x) }.Nonempty)
    (hgt : qc d l k p < (q : ℝ)) :
    0 < thetaTwo d l k p q := by
  have hbdd : BddBelow
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  obtain ⟨x, hp, hlt⟩ := (csInf_lt_iff hbdd hne).mp hgt
  obtain ⟨hx0, hx1, hpos⟩ := hp
  have hle : Set.projIcc (0 : ℝ) 1 zero_le_one x ≤ q := by
    rw [← Subtype.coe_le_coe, Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩]
    exact hlt.le
  exact lt_of_lt_of_le hpos (thetaTwo_mono d l k le_rfl hle)

theorem thetaTwo_eq_zero_of_lt_pc {d l k : ℕ} {p : unitInterval} {q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hlt : (p : ℝ) < pc d l k q) :
    thetaTwo d l k p q = 0 := by
  by_contra hne
  have hpos : 0 < thetaTwo d l k p q := lt_of_le_of_ne (thetaTwo_nonneg d l k p q) (Ne.symm hne)
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (p : ℝ) = p :=
    Set.projIcc_of_mem zero_le_one p.2
  have hmem : (p : ℝ) ∈
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one x) q } :=
    ⟨hp0, hp1, by rwa [hproj]⟩
  have hbdd : BddBelow
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one x) q } :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  have hle : pc d l k q ≤ (p : ℝ) := csInf_le hbdd hmem
  exact not_lt_of_ge hle hlt

theorem thetaTwo_pos_of_gt_pc {d l k : ℕ} {p : unitInterval} {q : unitInterval}
    (hne : { x : ℝ | 0 < x ∧ x < 1 ∧
      0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one x) q }.Nonempty)
    (hgt : pc d l k q < (p : ℝ)) :
    0 < thetaTwo d l k p q := by
  have hbdd : BddBelow
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k (Set.projIcc 0 1 zero_le_one x) q } :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  obtain ⟨x, hp, hlt⟩ := (csInf_lt_iff hbdd hne).mp hgt
  obtain ⟨hx0, hx1, hpos⟩ := hp
  have hle : Set.projIcc (0 : ℝ) 1 zero_le_one x ≤ p := by
    rw [← Subtype.coe_le_coe, Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1.le⟩]
    exact hlt.le
  exact lt_of_lt_of_le hpos (thetaTwo_mono d l k hle le_rfl)

end CriticalSurfaceAndCurves

end Papers.arxiv_2510_03922
