module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Mackey, "Revisiting products and
   powers of $(m,p)$ and $(m,\infty)$-isometries", arXiv:2503.09654,
   https://arxiv.org/abs/2503.09654v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Words.DeBruijn
public import PaperLib.Probability.Combinatorics.ExtremalGraph.Tournament
public import Papers.arxiv_2503_09654.BinaryWords

import Mathlib.Tactic.FinCases

/-!
# Sliding-Window De Bruijn Transition Digraphs and Periodic $(m,\infty)$-Operators

Formalization of general $(m,\infty)$-maps, sliding-window de Bruijn transition subdigraphs for
binary $(m,\infty)$-sequences, the $(3,\infty)$ and $(4,\infty)$ transition digraphs, degree and
cycle structure, Hamiltonian vs. non-Hamiltonian behavior, and periodic weighted shift
realizations, following Section 5 (`main.tex` lines 552–555, 631–695, 729–854, and 873–915,
Figures `\label{fig:d1}`) of Michael Mackey's
*Revisiting products and powers of $(m,p)$ and $(m,\infty)$-isometries* (`arXiv:2503.09654v2`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2503_09654.IsMInftyMap`, `Papers.arxiv_2503_09654.IsMInftyMap.succ`,
  `Papers.arxiv_2503_09654.IsMInftyMap.pow_two`, `Papers.arxiv_2503_09654.IsMInftyMap.inv`,
  `Papers.arxiv_2503_09654.isMInftyIsometry_iff_isMInftyMap`:
  arbitrary (possibly nonlinear or unbounded) `(m, ∞)`-maps on `[Norm X]`.
* `Papers.arxiv_2503_09654.mInftyVertexSet`, `Papers.arxiv_2503_09654.MInftyVertex`,
  `Papers.arxiv_2503_09654.mInftyDigraph`,
  `Papers.arxiv_2503_09654.isMInftySeq_binary_iff_infinite_walk`,
  `Papers.arxiv_2503_09654.mInftyWalkEquiv`,
  `Papers.arxiv_2503_09654.mInftyDigraphWalkEquiv`,
  `Papers.arxiv_2503_09654.card_walks_threeInftyDigraph`:
  sliding-window induced de Bruijn transition subdigraphs and walk bijections.
* `Papers.arxiv_2503_09654.IsDirectedHamiltonianCycle`,
  `Papers.arxiv_2503_09654.threeInftyPattern`, `Papers.arxiv_2503_09654.fig1Digraph`,
  `Papers.arxiv_2503_09654.fig1DigraphIso`, `Papers.arxiv_2503_09654.arcCount_fig1Digraph`,
  `Papers.arxiv_2503_09654.exists_hamiltonianCycle_fig1Digraph`,
  `Papers.arxiv_2503_09654.fig1Period9Seq`,
  `Papers.arxiv_2503_09654.isMInftySeq_three_fig1Period9Seq`:
  the `9`-vertex, `15`-arc `(3, ∞)` transition digraph, its cycles, and its Hamiltonian cycle.
* `Papers.arxiv_2503_09654.fourInftyPattern`, `Papers.arxiv_2503_09654.fig2Digraph`,
  `Papers.arxiv_2503_09654.fig2DigraphIso`,
  `Papers.arxiv_2503_09654.boundary_and_interior_degrees_fig2Digraph`,
  `Papers.arxiv_2503_09654.fig3Digraph`,
  `Papers.arxiv_2503_09654.not_exists_hamiltonianCycle_fig3Digraph`:
  the `21`-vertex, `36`-arc `(4, ∞)` transition digraph, degree classification, boundary pruning
  to the `15`-vertex, `25`-arc `fig3Digraph`, and non-Hamiltonicity.
* `Papers.arxiv_2503_09654.periodicWeightedCLM`,
  `Papers.arxiv_2503_09654.periodicWeightedCLM_isMInftyIsometry`,
  `Papers.arxiv_2503_09654.maxIndicator_periodicWeightedCLM_pow_single`:
  weighted cyclic shift realizations on `Fin L → ℝ` of periodic binary `(m, ∞)`-sequences.

## Source correspondence

* `main.tex` (Section 5 and Figures `\label{fig:d1}`):
  - General `(m, ∞)`-maps (lines 550–555): `IsMInftyMap*`, `isMInftyIsometry_iff_isMInftyMap`.
  - `(3, ∞)` digraph & paths (lines 631–695, 729–730, 835–843): `mInftyDigraph`,
    `fig1Digraph*`, `threeCycle_fig1Digraph`, `fourCycles_fig1Digraph`,
    `exists_hamiltonianCycle_fig1Digraph`, `fig1Period9Seq`, `card_walks_threeInftyDigraph`.
  - `(4, ∞)` digraphs & periodic operators (lines 735–823, 852–853, 873–915): `fig2Digraph*`,
    `boundary_and_interior_degrees_fig2Digraph`, `source_boundary_only_start_fig2Digraph`,
    `sink_boundary_not_in_infinite_walk_fig2Digraph`, `fig3Digraph*`,
    `not_exists_hamiltonianCycle_fig3Digraph`, `periodicWeightedCLM*`.

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the shorter directed `3`-cycle
`P2 → P7 → P5 → P2` (`main.tex` lines 688–690) and the non-walk/repeating-vertex written label
`$P_{(1234567981)}$` / `(110011011110)` (`main.tex` lines 729–730) for Figure `\label{fig:d1}`.
-/

public section

namespace Papers.arxiv_2503_09654

section MInftyMaps

/-- A self-map `T : X → X` on a normed type is an `(m, ∞)`-map when every orbit norm sequence
`k ↦ ‖(T^[k]) x‖` is an `(m, ∞)`-sequence. -/
def IsMInftyMap {X : Type*} [Norm X] (m : ℕ) (T : X → X) : Prop :=
  ∀ x : X, IsMInftySeq m (fun k ↦ ‖(T^[k]) x‖)
/-- Definitional unfolding equation for `IsMInftyMap`. -/
theorem isMInftyMap_def {X : Type*} [Norm X] :
    IsMInftyMap (X := X) = fun m T ↦ ∀ x : X, IsMInftySeq m (fun k ↦ ‖(T^[k]) x‖) := by rfl
/-- Characterization of `IsMInftyMap`. -/
@[simp, grind =] theorem isMInftyMap_iff {X : Type*} [Norm X] {m : ℕ} {T : X → X} :
    IsMInftyMap m T ↔ ∀ x : X, IsMInftySeq m (fun k ↦ ‖(T^[k]) x‖) := by rfl

private lemma clm_pow_apply_eq_iterate {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (T : X →L[𝕜] X) (k : ℕ) (x : X) : (T ^ k) x = (T^[k]) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']

/-- A bounded linear operator `T : X →L[𝕜] X` is an `(m, ∞)`-isometry iff it is an `(m, ∞)`-map. -/
theorem isMInftyIsometry_iff_isMInftyMap {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {m : ℕ} {T : X →L[𝕜] X} : IsMInftyIsometry m T ↔ IsMInftyMap m T := by
  rw [isMInftyIsometry_iff_isMInftySeq, isMInftyMap_iff]
  exact ⟨fun h x ↦ by simpa only [clm_pow_apply_eq_iterate] using (h x).2,
    fun h x ↦ ⟨(h 0).one_le, by simpa only [clm_pow_apply_eq_iterate] using h x⟩⟩
/-- Monotonicity in `m`: every `(m, ∞)`-map is an `(m + 1, ∞)`-map. -/
theorem IsMInftyMap.succ {X : Type*} [Norm X] {m : ℕ} {T : X → X} (hT : IsMInftyMap m T) :
    IsMInftyMap (m + 1) T := fun x ↦ (hT x).succ
/-- Every iterate `T^[r]` of a `(2, ∞)`-map `T` is again a `(2, ∞)`-map. -/
theorem IsMInftyMap.pow_two {X : Type*} [Norm X] {T : X → X} (hT : IsMInftyMap 2 T) (r : ℕ) :
    IsMInftyMap 2 (T^[r]) := fun x ↦ by
  simpa only [Function.iterate_mul] using (hT x).regular_subseq_two r

private lemma perm_iterate_cancel {X : Type*} (e : Equiv.Perm X) (n : ℕ) (x : X) :
    ((e : X → X)^[n]) (((e.symm : X → X)^[n]) x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (e.symm x),
      e.apply_symm_apply]
private lemma perm_symm_iterate_cancel {X : Type*} (e : Equiv.Perm X) (n : ℕ) (x : X) :
    ((e.symm : X → X)^[n]) (((e : X → X)^[n]) x) = x := perm_iterate_cancel e.symm n x

/-- The inverse of a bijective `(m, ∞)`-map `e : Equiv.Perm X` is again an `(m, ∞)`-map. -/
theorem IsMInftyMap.inv {X : Type*} [Norm X] {m : ℕ} {e : Equiv.Perm X} (he : IsMInftyMap m e) :
    IsMInftyMap m e.symm := fun x ↦ by
  have hm : 1 ≤ m := (he x).one_le; rw [isMInftySeq_iff]; refine ⟨hm, fun r ↦ ?_⟩
  let y : X := ((e.symm : X → X)^[r + m]) x
  let M : ℝ := evenWindowMax (fun t ↦ ‖((e : X → X)^[t]) y‖) 0 m hm
  obtain ⟨t₁, ht₁, t₂, ht₂, ⟨a, rfl⟩, ⟨b, rfl⟩, hM₁, hM₂⟩ := (he y).attains_twice hm 0
  rw [Finset.mem_Icc] at ht₁ ht₂
  have hflip (k : ℕ) (hk : k ≤ r + m) : ((e : X → X)^[r + m - k]) y = ((e.symm : X → X)^[k]) x := by
    have hy : y = ((e.symm : X → X)^[r + m - k]) (((e.symm : X → X)^[k]) x) := by
      dsimp only [y]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    rw [hy, perm_iterate_cancel]
  have hleM (k : ℕ) (hk : k ≤ r + m) : ‖((e.symm : X → X)^[k]) x‖ ≤ M :=
    hflip k hk ▸ (he y).le_windowMax_zero hm (r + m - k)
  have hval₁ : ‖((e.symm : X → X)^[r + m - (a + a)]) x‖ = M := by
    rw [← hflip _ (by omega), Nat.sub_sub_self (by omega)]; exact hM₁
  have hval₂ : ‖((e.symm : X → X)^[r + m - (2 * b + 1)]) x‖ = M := by
    rw [← hflip _ (by omega), Nat.sub_sub_self (by omega)]; exact hM₂
  rcases Nat.even_or_odd (r + m) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨fun k hk _ ↦ ⟨r + m - (2 * b + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨c - b - 1, by omega⟩, (hleM k (Finset.mem_Icc.mp hk).2).trans_eq hval₂.symm⟩,
      fun j hj _ ↦ ⟨r + m - (a + a), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨c - a, by omega⟩, (hleM j (Finset.mem_Icc.mp hj).2).trans_eq hval₁.symm⟩⟩
  · exact ⟨fun k hk _ ↦ ⟨r + m - (a + a), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨c - a, by omega⟩, (hleM k (Finset.mem_Icc.mp hk).2).trans_eq hval₁.symm⟩,
      fun j hj _ ↦ ⟨r + m - (2 * b + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨c - b, by omega⟩, (hleM j (Finset.mem_Icc.mp hj).2).trans_eq hval₂.symm⟩⟩

end MInftyMaps

section SlidingWindowDigraph

/-- Subset of `(m + 1)`-bit de Bruijn vertices forming valid non-zero `(m, ∞)` windows. -/
def mInftyVertexSet (m : ℕ) : Set (DeBruijnVertex (Fin 2) (m + 1)) :=
  { u | IsFiniteMInftyWord m u.val ∧ (1 : Fin 2) ∈ u.val }
/-- Definitional unfolding equation for `mInftyVertexSet`. -/
theorem mInftyVertexSet_def (m : ℕ) :
    mInftyVertexSet m = { u | IsFiniteMInftyWord m u.val ∧ (1 : Fin 2) ∈ u.val } := by rfl
/-- Membership characterization for `mInftyVertexSet m`. -/
@[simp, grind =] theorem mem_mInftyVertexSet_iff {m : ℕ} {u : DeBruijnVertex (Fin 2) (m + 1)} :
    u ∈ mInftyVertexSet m ↔ IsFiniteMInftyWord m u.val ∧ (1 : Fin 2) ∈ u.val := by rfl
/-- Decidability of membership in `mInftyVertexSet m`. -/
instance instDecidablePredMemMInftyVertexSet (m : ℕ) : DecidablePred (· ∈ mInftyVertexSet m) :=
  fun _ ↦ decidable_of_iff _ mem_mInftyVertexSet_iff.symm
/-- Vertex type of the `(m, ∞)` sliding-window transition digraph. -/
abbrev MInftyVertex (m : ℕ) : Type := ↥(mInftyVertexSet m)
/-- The `(m, ∞)` sliding-window transition digraph as an induced de Bruijn subdigraph. -/
def mInftyDigraph (m : ℕ) : Digraph (MInftyVertex m) :=
  (deBruijnDigraph (Fin 2) (m + 1)).induce (mInftyVertexSet m)
/-- Definitional unfolding equation for `mInftyDigraph`. -/
theorem mInftyDigraph_def (m : ℕ) :
    mInftyDigraph m = (deBruijnDigraph (Fin 2) (m + 1)).induce (mInftyVertexSet m) := by rfl
/-- Adjacency in `mInftyDigraph m` coincides with `DeBruijnAdj` on underlying vertices. -/
@[simp, grind =] theorem mInftyDigraph_adj {m : ℕ} {u v : MInftyVertex m} :
    (mInftyDigraph m).Adj u v ↔ DeBruijnAdj u.1 v.1 := by
  rw [mInftyDigraph, Digraph.induce_adj, deBruijnDigraph_adj]
/-- Shift characterization of adjacency in `mInftyDigraph m` via `drop 1` and `take m`. -/
theorem mInftyDigraph_adj_iff_drop_eq_take {m : ℕ} {u v : MInftyVertex m} :
    (mInftyDigraph m).Adj u v ↔ u.1.val.drop 1 = v.1.val.take m := by
  rw [mInftyDigraph_adj, deBruijnAdj_iff_drop_eq_take (Nat.succ_pos m)]; rfl
/-- Decidability of adjacency in `mInftyDigraph m`. -/
instance instDecidableRelMInftyDigraphAdj (m : ℕ) : DecidableRel (mInftyDigraph m).Adj :=
  fun _ _ ↦ decidable_of_iff _ mInftyDigraph_adj_iff_drop_eq_take.symm

private lemma shift_sub_both_parities {n k₁ k₂ m : ℕ} (hk₁ : n ≤ k₁ ∧ k₁ ≤ n + m)
    (hk₂ : n ≤ k₂ ∧ k₂ ≤ n + m) (he₁ : Even k₁) (ho₂ : Odd k₂) {P : ℕ → Prop}
    (h1 : P (k₁ - n)) (h2 : P (k₂ - n)) :
    (∃ ie ≤ m, Even ie ∧ P ie) ∧ (∃ io ≤ m, Odd io ∧ P io) := by
  rcases he₁ with ⟨c₁, hc₁⟩; rcases ho₂ with ⟨c₂, hc₂⟩
  rcases Nat.even_or_odd n with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨⟨k₁ - n, by omega, ⟨c₁ - c, by omega⟩, h1⟩, ⟨k₂ - n, by omega, ⟨c₂ - c, by omega⟩, h2⟩⟩
  · exact ⟨⟨k₂ - n, by omega, ⟨c₂ - c, by omega⟩, h2⟩,
      ⟨k₁ - n, by omega, ⟨c₁ - c - 1, by omega⟩, h1⟩⟩
private lemma add_both_parities (r m : ℕ) {ie io : ℕ} (hie : ie ≤ m) (hio : io ≤ m)
    (he : Even ie) (ho : Odd io) {P : ℕ → Prop} (h1 : P (r + ie)) (h2 : P (r + io)) :
    (∃ k ∈ Finset.Icc r (r + m), Even k ∧ P k) ∧ (∃ j ∈ Finset.Icc r (r + m), Odd j ∧ P j) := by
  rcases Nat.even_or_odd r with hr | hr
  · exact ⟨⟨r + ie, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr.add he, h1⟩,
      ⟨r + io, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr.add_odd ho, h2⟩⟩
  · exact ⟨⟨r + io, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr.add_odd ho, h2⟩,
      ⟨r + ie, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr.add_even he, h1⟩⟩

private lemma finiteMInftyWord_window_both_parities {m : ℕ} {w : List (Fin 2)}
    (hw : IsFiniteMInftyWord m w) (hone : (1 : Fin 2) ∈ w) (r : ℕ) (hr : r + m < w.length) :
    (∃ k : ℕ, (r ≤ k ∧ k ≤ r + m) ∧ Even k ∧ ∃ hk : k < w.length, w[k] = 1) ∧
    (∃ j : ℕ, (r ≤ j ∧ j ≤ r + m) ∧ Odd j ∧ ∃ hj : j < w.length, w[j] = 1) := by
  let HasOne (s : ℕ) : Prop := ∃ i : ℕ, s ≤ i ∧ i ≤ s + m ∧ ∃ hi : i < w.length, w[i] = 1
  have hwin (s : ℕ) (hs : s + m < w.length) : HasOne s →
      (∃ k : ℕ, (s ≤ k ∧ k ≤ s + m) ∧ Even k ∧ ∃ hk : k < w.length, w[k] = 1) ∧
      (∃ j : ℕ, (s ≤ j ∧ j ≤ s + m) ∧ Odd j ∧ ∃ hj : j < w.length, w[j] = 1) := by
    rintro ⟨i, hsi, his, hi, hval⟩; have hspec := (isFiniteMInftyWord_iff.mp hw).2 s hs
    rcases Nat.even_or_odd i with hie | hio
    · obtain ⟨j, hsj, hjs, hjo, hj, hjv⟩ := hspec.1 i hsi his hie hi hval
      exact ⟨⟨i, ⟨hsi, his⟩, hie, ⟨hi, hval⟩⟩, ⟨j, ⟨hsj, hjs⟩, hjo, ⟨hj, hjv⟩⟩⟩
    · obtain ⟨k, hsk, hks, hke, hk, hkv⟩ := hspec.2 i hsi his hio hi hval
      exact ⟨⟨k, ⟨hsk, hks⟩, hke, ⟨hk, hkv⟩⟩, ⟨i, ⟨hsi, his⟩, hio, ⟨hi, hval⟩⟩⟩
  have hstep (s : ℕ) (hs : s + 1 + m < w.length) : HasOne s ↔ HasOne (s + 1) := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨⟨k, hk, hke, hkv⟩, ⟨j, hj, hjo, hjv⟩⟩ := hwin s (by omega) hx
      by_cases hks : s + 1 ≤ k; · exact ⟨k, hks, by omega, hkv⟩
      have hjne : j ≠ s := fun h ↦ Nat.not_odd_iff_even.mpr (h ▸ (by omega : k = s) ▸ hke) hjo
      exact ⟨j, by omega, by omega, hjv⟩
    · obtain ⟨⟨k, hk, hke, hkv⟩, ⟨j, hj, hjo, hjv⟩⟩ := hwin (s + 1) hs hx
      by_cases hks : k ≤ s + m; · exact ⟨k, by omega, hks, hkv⟩
      have hjne : j ≠ s + 1 + m :=
        fun h ↦ Nat.not_odd_iff_even.mpr (h ▸ (by omega : k = s + 1 + m) ▸ hke) hjo
      exact ⟨j, by omega, by omega, hjv⟩
  have h0 : ∀ d : ℕ, d + m < w.length → (HasOne 0 ↔ HasOne d) := by
    intro d; induction d with
    | zero => exact fun _ ↦ Iff.rfl
    | succ d ih => exact fun hd ↦ (ih (by omega)).trans (hstep d (by omega))
  obtain ⟨i₀, hi₀, hi₀val⟩ := List.mem_iff_getElem.mp hone
  exact hwin r hr ((h0 r hr).mp
    ((h0 (min i₀ (w.length - (m + 1))) (by omega)).mpr ⟨i₀, by omega, by omega, ⟨hi₀, hi₀val⟩⟩))

private lemma mem_mInftyVertexSet_iff_both_parities {m : ℕ} (hm : 1 ≤ m)
    {u : DeBruijnVertex (Fin 2) (m + 1)} :
    u ∈ mInftyVertexSet m ↔
      (∃ k ≤ m, Even k ∧ ∃ hk : k < u.val.length, u.val[k] = 1) ∧
      (∃ j ≤ m, Odd j ∧ ∃ hj : j < u.val.length, u.val[j] = 1) := by
  rw [mem_mInftyVertexSet_iff]; refine ⟨fun ⟨hw, hone⟩ ↦ ?_,
    fun ⟨⟨ke, _, hke_ev, hke_lt, hke_val⟩, ⟨jo, _, hjo_od, hjo_lt, hjo_val⟩⟩ ↦
      ⟨(isFiniteMInftyWord_iff).mpr ⟨hm, fun r hr ↦ ?_⟩,
        List.mem_iff_getElem.mpr ⟨ke, hke_lt, hke_val⟩⟩⟩
  · obtain ⟨⟨k, hk, hke, hkv⟩, ⟨j, hj, hjo, hjv⟩⟩ :=
      finiteMInftyWord_window_both_parities hw hone 0 (by rw [u.length_val]; omega)
    exact ⟨⟨k, by omega, hke, hkv⟩, ⟨j, by omega, hjo, hjv⟩⟩
  · obtain rfl : r = 0 := by have := u.length_val; omega
    exact ⟨fun _ _ _ _ _ _ ↦ ⟨jo, by omega, by omega, hjo_od, ⟨hjo_lt, hjo_val⟩⟩,
      fun _ _ _ _ _ _ ↦ ⟨ke, by omega, by omega, hke_ev, ⟨hke_lt, hke_val⟩⟩⟩

/-- A binary sequence `a : ℕ → Fin 2` containing `1` (`1 ≤ m`) is an `(m, ∞)`-sequence if and only
if its length-`(m + 1)` sliding windows trace an infinite directed walk in `mInftyDigraph m`. -/
theorem isMInftySeq_binary_iff_infinite_walk {m : ℕ} (hm : 1 ≤ m) {a : ℕ → Fin 2}
    (hone : ∃ n : ℕ, a n = 1) :
    IsMInftySeq m (fun n ↦ ((a n : ℕ) : ℝ)) ↔
      ∃ γ : ℕ → MInftyVertex m,
        (∀ n : ℕ, (γ n).1.val = List.ofFn (fun i : Fin (m + 1) ↦ a (n + i.1))) ∧
        (∀ n : ℕ, (mInftyDigraph m).Adj (γ n) (γ (n + 1))) := by
  constructor
  · intro ha; obtain ⟨n₀, hn₀⟩ := hone
    have hmax : evenWindowMax (fun n ↦ ((a n : ℕ) : ℝ)) 0 m hm = 1 :=
      le_antisymm ((evenWindowMax_le_iff hm).mpr fun k _ _ ↦ by
          exact_mod_cast Nat.lt_succ_iff.mp (a k).isLt)
        (by simpa [hn₀] using ha.le_windowMax_zero hm n₀)
    have hmem (n : ℕ) :
        DeBruijnVertex.mk (List.ofFn fun i : Fin (m + 1) ↦ a (n + i.1)) List.length_ofFn ∈
          mInftyVertexSet m := by
      rw [mem_mInftyVertexSet_iff_both_parities hm]
      obtain ⟨k₁, hk₁, k₂, hk₂, he₁, ho₂, hv₁, hv₂⟩ := ha.attains_twice hm n
      rw [hmax] at hv₁ hv₂; rw [Finset.mem_Icc] at hk₁ hk₂
      have ha₁ : a k₁ = 1 := Fin.ext (by exact_mod_cast hv₁)
      have ha₂ : a k₂ = 1 := Fin.ext (by exact_mod_cast hv₂)
      exact shift_sub_both_parities hk₁ hk₂ he₁ ho₂
        ⟨by rw [DeBruijnVertex.val_mk, List.length_ofFn]; omega, by
          simp only [DeBruijnVertex.val_mk, List.getElem_ofFn, Nat.add_sub_of_le hk₁.1, ha₁]⟩
        ⟨by rw [DeBruijnVertex.val_mk, List.length_ofFn]; omega, by
          simp only [DeBruijnVertex.val_mk, List.getElem_ofFn, Nat.add_sub_of_le hk₂.1, ha₂]⟩
    refine ⟨fun n ↦ ⟨DeBruijnVertex.mk _ List.length_ofFn, hmem n⟩, fun _ ↦ rfl, fun n ↦ ?_⟩
    rw [mInftyDigraph_adj_iff_drop_eq_take]; exact List.ext_getElem (by simp) fun i _ _ ↦ by
      simp only [DeBruijnVertex.val_mk, List.getElem_drop, List.getElem_take, List.getElem_ofFn]
      congr 1; omega
  · rintro ⟨γ, hval, _⟩; rw [isMInftySeq_iff]; refine ⟨hm, fun r ↦ ?_⟩
    obtain ⟨⟨ie, hie_le, hie_ev, _, hie_val⟩, ⟨io, hio_le, hio_od, _, hio_val⟩⟩ :=
      (mem_mInftyVertexSet_iff_both_parities hm).mp (γ r).2
    simp only [hval r, List.getElem_ofFn] at hie_val hio_val
    obtain ⟨⟨ke, hke, hke_ev, hke1⟩, ⟨jo, hjo, hjo_od, hjo1⟩⟩ :=
      add_both_parities r m hie_le hio_le hie_ev hio_od (P := fun t ↦ a t = 1) hie_val hio_val
    have hle1 (t : ℕ) : ((a t : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (a t).isLt
    exact ⟨fun k _ _ ↦ ⟨jo, hjo, hjo_od, by simpa [hjo1] using hle1 k⟩,
      fun j _ _ ↦ ⟨ke, hke, hke_ev, by simpa [hke1] using hle1 j⟩⟩

private lemma word_iff_all_windows_in_mInftyVertexSet {m k : ℕ} (hm : 1 ≤ m)
    (w : { l : List (Fin 2) // l.length = m + 1 + k }) :
    (IsFiniteMInftyWord m w.1 ∧ (1 : Fin 2) ∈ w.1) ↔
      ∀ u ∈ (List.deBruijnWalkEquiv (Fin 2) (Nat.succ_pos m) k w).1, u ∈ mInftyVertexSet m := by
  rw [List.deBruijnWalkEquiv_apply_val]; constructor
  · rintro ⟨hw, hone⟩ u hu; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hu
    rw [mem_mInftyVertexSet_iff_both_parities hm]
    have hval := List.getElem_wordToDeBruijnVertices w.1 w.2 r hr
    obtain ⟨⟨i₁, hi₁b, he₁, _, hv₁⟩, ⟨i₂, hi₂b, ho₂, _, hv₂⟩⟩ :=
      finiteMInftyWord_window_both_parities hw hone r
        (by rw [List.length_wordToDeBruijnVertices] at hr; rw [w.2]; omega)
    exact shift_sub_both_parities hi₁b hi₂b he₁ ho₂
      ⟨by simp [hval, w.2]; omega, by simp [hval, Nat.add_sub_of_le hi₁b.1, hv₁]⟩
      ⟨by simp [hval, w.2]; omega, by simp [hval, Nat.add_sub_of_le hi₂b.1, hv₂]⟩
  · intro hall
    have hwin (r : ℕ) (hr : r < k + 1) :
        (∃ ie ≤ m, Even ie ∧ ∃ hlt : r + ie < w.1.length, w.1[r + ie] = 1) ∧
        (∃ io ≤ m, Odd io ∧ ∃ hlt : r + io < w.1.length, w.1[r + io] = 1) := by
      have hr' : r < (List.wordToDeBruijnVertices w.1 w.2).length := by
        rw [List.length_wordToDeBruijnVertices]; exact hr
      have hval := List.getElem_wordToDeBruijnVertices w.1 w.2 r hr'
      obtain ⟨⟨ie, hie_le, hie_ev, _, hie_val⟩, ⟨io, hio_le, hio_od, _, hio_val⟩⟩ :=
        (mem_mInftyVertexSet_iff_both_parities hm).mp (hall _ (List.getElem_mem hr'))
      simp only [hval, List.getElem_take, List.getElem_drop] at hie_val hio_val
      exact ⟨⟨ie, hie_le, hie_ev, ⟨by rw [w.2]; omega, hie_val⟩⟩,
        ⟨io, hio_le, hio_od, ⟨by rw [w.2]; omega, hio_val⟩⟩⟩
    refine ⟨(isFiniteMInftyWord_iff).mpr ⟨hm, fun r hr ↦ ?_⟩, ?_⟩
    · obtain ⟨⟨ie, hie_le, hie_ev, hiev⟩, ⟨io, hio_le, hio_od, hiov⟩⟩ :=
        hwin r (by rw [w.2] at hr; omega)
      obtain ⟨⟨ke, hke, hke_ev, hkev⟩, ⟨jo, hjo, hjo_od, hjov⟩⟩ := add_both_parities r m hie_le
        hio_le hie_ev hio_od (P := fun t ↦ ∃ hlt : t < w.1.length, w.1[t] = 1) hiev hiov
      rw [Finset.mem_Icc] at hke hjo
      exact ⟨fun _ _ _ _ _ _ ↦ ⟨jo, hjo.1, hjo.2, hjo_od, hjov⟩,
        fun _ _ _ _ _ _ ↦ ⟨ke, hke.1, hke.2, hke_ev, hkev⟩⟩
    · obtain ⟨⟨ie, _, _, hie_lt, hie_val⟩, _⟩ := hwin 0 (Nat.succ_pos k)
      exact List.mem_iff_getElem.mpr ⟨0 + ie, hie_lt, hie_val⟩

/-- Canonical sliding-window bijection (`1 ≤ m`) between `(m + 1 + k)`-bit finite `(m, ∞)`-words
containing `1` and length-`k` de Bruijn walks supported in `mInftyVertexSet m`. -/
def mInftyWalkEquiv {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    { w : List.Vector (Fin 2) (m + 1 + k) // IsFiniteMInftyWord m w.1 ∧ (1 : Fin 2) ∈ w.1 } ≃
      { W : DeBruijnWalk (Fin 2) (m + 1) k // ∀ u ∈ W.1, u ∈ mInftyVertexSet m } :=
  (Equiv.subtypeEquiv (⟨fun w ↦ ⟨w.1, w.2⟩, fun w ↦ ⟨w.1, w.2⟩, fun ⟨_, _⟩ ↦ rfl,
      fun ⟨_, _⟩ ↦ rfl⟩ :
      List.Vector (Fin 2) (m + 1 + k) ≃ { l : List (Fin 2) // l.length = m + 1 + k })
    fun _ ↦ Iff.rfl).trans <|
    (List.deBruijnWalkEquiv (Fin 2) (Nat.succ_pos m) k).subtypeEquiv
      (word_iff_all_windows_in_mInftyVertexSet hm)

private lemma pmap_mk_map_val {α : Type*} {p : α → Prop} (l : List (Subtype p))
    (hl : ∀ x ∈ l.map Subtype.val, p x) : (l.map Subtype.val).pmap Subtype.mk hl = l := by
  rw [List.pmap_map]; simp

/-- Canonical equivalence (`1 ≤ m`) between length-`k` directed walks in `mInftyDigraph m`
(`k` arcs, `k + 1` vertices) and `(m + 1 + k)`-bit finite `(m, ∞)`-words containing `1`. -/
def mInftyDigraphWalkEquiv {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    { W : List.Vector (MInftyVertex m) (k + 1) // W.1.IsChain (mInftyDigraph m).Adj } ≃
      { w : List.Vector (Fin 2) (m + 1 + k) // IsFiniteMInftyWord m w.1 ∧ (1 : Fin 2) ∈ w.1 } :=
  (⟨fun W ↦ ⟨⟨W.1.1.map Subtype.val, ⟨by simp [W.1.2], List.isChain_map_of_isChain Subtype.val
          (fun _ _ h ↦ mInftyDigraph_adj.mp h) W.2⟩⟩,
        by intro u hu; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu; exact v.2⟩,
    fun W ↦ ⟨⟨W.1.1.pmap Subtype.mk W.2, by simp [W.1.2.1]⟩, by
        have hch := W.1.2.2
        have hm1 : (W.1.1.pmap Subtype.mk W.2).map Subtype.val = W.1.1 := by simp [List.map_pmap]
        rw [← hm1, List.isChain_map] at hch; exact hch.imp fun _ _ h ↦ mInftyDigraph_adj.mpr h⟩,
    fun ⟨⟨l, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (pmap_mk_map_val l _)),
    fun ⟨⟨l, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by simp [List.map_pmap]))⟩ :
    { W : List.Vector (MInftyVertex m) (k + 1) // W.1.IsChain (mInftyDigraph m).Adj } ≃
    { W : DeBruijnWalk (Fin 2) (m + 1) k // ∀ u ∈ W.1, u ∈ mInftyVertexSet m }).trans
    (mInftyWalkEquiv hm k).symm

/-- Number of length-`k` directed walks (`k` arcs, `k + 1` vertices) in `mInftyDigraph 3`. -/
theorem card_walks_threeInftyDigraph (k : ℕ) :
    Fintype.card
        { W : List.Vector (MInftyVertex 3) (k + 1) // W.1.IsChain (mInftyDigraph 3).Adj } =
      Nat.fib ((k + 1) / 2 + 4) * Nat.fib (k / 2 + 4) := by
  rw [Fintype.card_congr (mInftyDigraphWalkEquiv (m := 3) (by omega) k)]
  exact card_finiteThreeInfty_four_add k
/-- The `(3, ∞)` sliding-window transition digraph has `9` vertices. -/
theorem card_mInftyVertex_three : Fintype.card (MInftyVertex 3) = 9 := by
  have heq : MInftyVertex 3 ≃
      { w : List.Vector (Fin 2) 4 // IsFiniteMInftyWord 3 w.1 ∧ (1 : Fin 2) ∈ w.1 } :=
    ⟨fun u ↦ ⟨⟨u.1.val, u.1.length_val⟩, u.2⟩, fun w ↦ ⟨DeBruijnVertex.mk w.1.1 w.1.2, w.2⟩,
      fun u ↦ Subtype.ext (DeBruijnVertex.mk_val u.1), fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr heq, card_finiteThreeInfty_four]
/-- The `(3, ∞)` sliding-window transition digraph has `15` directed arcs. -/
theorem arcCount_threeInftyDigraph : (mInftyDigraph 3).arcCount = 15 := by
  rw [Digraph.arcCount_eq_card_filter]; decide

end SlidingWindowDigraph

section Fig1Digraph

/-- A bijection `f : Fin (Fintype.card V) ≃ V` is a directed Hamiltonian cycle in `D` when `f` is a
directed Hamiltonian chain with a closing arc from the last vertex back to the first vertex. -/
def IsDirectedHamiltonianCycle {V : Type*} [Fintype V] (D : Digraph V)
    (f : Fin (Fintype.card V) ≃ V) : Prop :=
  D.IsHamiltonianChain f ∧ ∀ (h : 0 < Fintype.card V),
    D.Adj (f ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩) (f ⟨0, h⟩)
/-- Definitional unfolding equation for `IsDirectedHamiltonianCycle`. -/
theorem isDirectedHamiltonianCycle_def {V : Type*} [Fintype V] :
    IsDirectedHamiltonianCycle (V := V) = fun D f ↦ D.IsHamiltonianChain f ∧
      ∀ (h : 0 < Fintype.card V),
        D.Adj (f ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩) (f ⟨0, h⟩) := by rfl
/-- Characterization of `IsDirectedHamiltonianCycle`. -/
@[simp, grind =] theorem isDirectedHamiltonianCycle_iff {V : Type*} [Fintype V] {D : Digraph V}
    {f : Fin (Fintype.card V) ≃ V} : IsDirectedHamiltonianCycle D f ↔
      D.IsHamiltonianChain f ∧ ∀ (h : 0 < Fintype.card V),
        D.Adj (f ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩) (f ⟨0, h⟩) := by rfl

/-- Enumeration `P1..P9` (`0..8`) of the nine `4`-bit binary `(3, ∞)` patterns. -/
def threeInftyPattern : Fin 9 → List (Fin 2) :=
  ![[0, 0, 1, 1], [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 1], [1, 0, 1, 1],
    [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]]
private def threeInftyVertex (i : Fin 9) : MInftyVertex 3 :=
  ⟨DeBruijnVertex.mk (threeInftyPattern i) (by fin_cases i <;> rfl), by fin_cases i <;> decide⟩
private lemma threeInftyPattern_injective : Function.Injective threeInftyPattern := by
  have h : ∀ i j : Fin 9, threeInftyPattern i = threeInftyPattern j → i = j := by decide
  exact h
/-- Explicit bijection between `Fin 9` and `MInftyVertex 3` via `threeInftyPattern`. -/
noncomputable def threeInftyPatternEquiv : Fin 9 ≃ MInftyVertex 3 :=
  Equiv.ofBijective threeInftyVertex <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ hij ↦ threeInftyPattern_injective (congrArg (fun u : MInftyVertex 3 ↦ u.1.val) hij),
     by rw [Fintype.card_fin, card_mInftyVertex_three]⟩
/-- Underlying `4`-bit word of `threeInftyPatternEquiv i`. -/
@[simp] theorem threeInftyPatternEquiv_val (i : Fin 9) :
    (threeInftyPatternEquiv i).1.val = threeInftyPattern i := by rfl
/-- Concrete `9`-vertex transition digraph for `(3, ∞)` binary sequences on `Fin 9`. -/
def fig1Digraph : Digraph (Fin 9) where
  Adj i j := (threeInftyPattern i).drop 1 = (threeInftyPattern j).take 3
/-- Definitional unfolding equation for `fig1Digraph`. -/
theorem fig1Digraph_def :
    fig1Digraph = ⟨fun i j ↦ (threeInftyPattern i).drop 1 = (threeInftyPattern j).take 3⟩ := by rfl
/-- Adjacency characterization for `fig1Digraph`. -/
@[simp, grind =] theorem fig1Digraph_adj {i j : Fin 9} :
    fig1Digraph.Adj i j ↔ (threeInftyPattern i).drop 1 = (threeInftyPattern j).take 3 := by rfl
/-- Decidability of adjacency in `fig1Digraph`. -/
instance instDecidableRelFig1DigraphAdj : DecidableRel fig1Digraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ fig1Digraph_adj.symm
/-- Digraph isomorphism identifying `fig1Digraph` on `Fin 9` with `mInftyDigraph 3`. -/
noncomputable def fig1DigraphIso : fig1Digraph.Iso (mInftyDigraph 3) where
  toEquiv := threeInftyPatternEquiv
  map_rel_iff' := by
    intro i j; rw [mInftyDigraph_adj_iff_drop_eq_take, threeInftyPatternEquiv_val,
      threeInftyPatternEquiv_val, fig1Digraph_adj]
/-- Underlying `4`-bit word of `fig1DigraphIso i`. -/
@[simp] theorem fig1DigraphIso_val (i : Fin 9) :
    (fig1DigraphIso i).1.val = threeInftyPattern i := by rfl
/-- `fig1Digraph` has `15` directed arcs. -/
theorem arcCount_fig1Digraph : fig1Digraph.arcCount = 15 :=
  fig1DigraphIso.arcCount_eq.symm.trans arcCount_threeInftyDigraph
/-- Pattern `P4` (`3`) has unique out-neighbor `P1` (`0`) in `fig1Digraph`. -/
theorem outNeighbor_p4_fig1Digraph (j : Fin 9) : fig1Digraph.Adj 3 j ↔ j = 0 := by
  fin_cases j <;> decide
/-- Pattern `P1` (`0`) has exact out-neighbors `P2` (`1`) and `P3` (`2`) in `fig1Digraph`. -/
theorem outNeighbor_p1_fig1Digraph (j : Fin 9) : fig1Digraph.Adj 0 j ↔ j = 1 ∨ j = 2 := by
  fin_cases j <;> decide
/-- Pattern `P9` (`8`) is the unique vertex with a self-loop in `fig1Digraph`. -/
theorem selfLoop_iff_fig1Digraph (i : Fin 9) : fig1Digraph.Adj i i ↔ i = 8 := by
  fin_cases i <;> decide
/-- The two `4`-cycles `P1 → P2 → P6 → P4 → P1` and `P7 → P5 → P3 → P8 → P7` in `fig1Digraph`. -/
theorem fourCycles_fig1Digraph :
    (fig1Digraph.Adj 0 1 ∧ fig1Digraph.Adj 1 5 ∧ fig1Digraph.Adj 5 3 ∧ fig1Digraph.Adj 3 0) ∧
    (fig1Digraph.Adj 6 4 ∧ fig1Digraph.Adj 4 2 ∧ fig1Digraph.Adj 2 7 ∧ fig1Digraph.Adj 7 6) := by
  decide
/-- The `3`-cycle `P2 → P7 → P5 → P2` in `fig1Digraph`. -/
theorem threeCycle_fig1Digraph :
    fig1Digraph.Adj 1 6 ∧ fig1Digraph.Adj 6 4 ∧ fig1Digraph.Adj 4 1 := by decide
/-- `fig1Digraph` contains no directed `2`-cycles between distinct vertices. -/
theorem not_twoCycle_fig1Digraph (u v : Fin 9) (huv : u ≠ v) :
    ¬ (fig1Digraph.Adj u v ∧ fig1Digraph.Adj v u) := by
  fin_cases u <;> fin_cases v <;> simp_all [fig1Digraph, threeInftyPattern]

/-- Explicit `9`-cycle ordering `[0, 2, 8, 7, 6, 4, 1, 5, 3]` on `Fin 9`. -/
def fig1HamiltonianPerm : Equiv.Perm (Fin 9) :=
  ⟨![0, 2, 8, 7, 6, 4, 1, 5, 3], ![0, 6, 1, 8, 5, 7, 4, 3, 2],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
private lemma fig1HamiltonianPerm_adj_succ (r : Fin 9) :
    fig1Digraph.Adj (fig1HamiltonianPerm r)
      (fig1HamiltonianPerm ⟨(r.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩) := by fin_cases r <;> decide
/-- `fig1Digraph` has a directed Hamiltonian cycle given by `fig1HamiltonianPerm`. -/
theorem exists_hamiltonianCycle_fig1Digraph :
    ∃ f : Fin (Fintype.card (Fin 9)) ≃ Fin 9, IsDirectedHamiltonianCycle fig1Digraph f := by
  let f : Fin (Fintype.card (Fin 9)) ≃ Fin 9 :=
    (finCongr (Fintype.card_fin 9)).trans fig1HamiltonianPerm
  have hchain : fig1Digraph.IsHamiltonianChain f := by
    rw [Digraph.isHamiltonianChain_iff]
    exact (show ∀ (i : Fin (Fintype.card (Fin 9))) (hi : i.1 + 1 < Fintype.card (Fin 9)),
      fig1Digraph.Adj (f i) (f ⟨i.1 + 1, hi⟩) by decide)
  have hclose : ∀ h : 0 < Fintype.card (Fin 9),
      fig1Digraph.Adj (f ⟨Fintype.card (Fin 9) - 1, Nat.sub_lt h Nat.one_pos⟩) (f ⟨0, h⟩) := by
    decide
  exact ⟨f, hchain, hclose⟩
/-- Period-`9` binary sequence `(1, 1, 0, 0, 1, 1, 1, 1, 0)` generated by the Hamiltonian cycle of
`fig1Digraph` starting at `P6` (`1, 1, 0, 0`). -/
def fig1Period9Seq (n : ℕ) : Fin 2 :=
  (![1, 1, 0, 0, 1, 1, 1, 1, 0] : Fin 9 → Fin 2) ⟨n % 9, Nat.mod_lt n (by omega)⟩
/-- `fig1Period9Seq` has period `9` and forms a binary `(3, ∞)`-sequence whose sliding windows
traverse all `9` vertices of `fig1Digraph` along its Hamiltonian cycle. -/
theorem isMInftySeq_three_fig1Period9Seq :
    (∀ n : ℕ, fig1Period9Seq (n + 9) = fig1Period9Seq n) ∧
    (∀ n : ℕ, List.ofFn (fun i : Fin 4 ↦ fig1Period9Seq (n + i.1)) =
      threeInftyPattern (fig1HamiltonianPerm ⟨(n + 7) % 9, Nat.mod_lt _ (by omega)⟩)) ∧
    IsMInftySeq 3 (fun n ↦ ((fig1Period9Seq n : ℕ) : ℝ)) := by
  have hfin (r : Fin 9) : List.ofFn (fun i : Fin 4 ↦ fig1Period9Seq (r.1 + i.1)) =
      threeInftyPattern (fig1HamiltonianPerm ⟨(r.1 + 7) % 9, Nat.mod_lt _ (by omega)⟩) := by
    fin_cases r <;> decide
  have hwin (n : ℕ) : List.ofFn (fun i : Fin 4 ↦ fig1Period9Seq (n + i.1)) =
      threeInftyPattern (fig1HamiltonianPerm ⟨(n + 7) % 9, Nat.mod_lt _ (by omega)⟩) := by
    have hfn : (fun i : Fin 4 ↦ fig1Period9Seq (n + i.1)) =
        fun i : Fin 4 ↦ fig1Period9Seq (n % 9 + i.1) := funext fun i ↦ by
      dsimp only [fig1Period9Seq]; congr 1
      exact Fin.ext (by change (n + i.1) % 9 = (n % 9 + i.1) % 9; omega)
    rw [hfn, show (⟨(n + 7) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) =
      ⟨(n % 9 + 7) % 9, Nat.mod_lt _ (by omega)⟩ from
        Fin.ext (by change (n + 7) % 9 = (n % 9 + 7) % 9; omega)]
    exact hfin ⟨n % 9, Nat.mod_lt n (by omega)⟩
  refine ⟨fun n ↦ by simp [fig1Period9Seq, Nat.add_mod_right], hwin,
    (isMInftySeq_binary_iff_infinite_walk (by omega) ⟨0, rfl⟩).mpr
      ⟨fun n ↦ fig1DigraphIso (fig1HamiltonianPerm ⟨(n + 7) % 9, Nat.mod_lt _ (by omega)⟩),
        fun n ↦ (hwin n).symm, fun n ↦ ?_⟩⟩
  rw [fig1DigraphIso.map_rel_iff, show (⟨(n + 1 + 7) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) =
    ⟨((n + 7) % 9 + 1) % 9, Nat.mod_lt _ (by omega)⟩ from
      Fin.ext (by change (n + 1 + 7) % 9 = ((n + 7) % 9 + 1) % 9; omega)]
  exact fig1HamiltonianPerm_adj_succ ⟨(n + 7) % 9, Nat.mod_lt _ (by omega)⟩

end Fig1Digraph

section Fig2AndFig3Digraphs

/-- Enumeration `P0..P20` (`0..20`) of the `21` `5`-bit binary `(4, ∞)` patterns. -/
def fourInftyPattern : Fin 21 → List (Fin 2) :=
  ![[0, 0, 0, 1, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 1], [0, 1, 0, 0, 1], [0, 1, 0, 1, 1],
    [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 1], [1, 0, 0, 1, 0],
    [1, 0, 0, 1, 1], [1, 0, 1, 1, 0], [1, 0, 1, 1, 1], [1, 1, 0, 0, 0], [1, 1, 0, 0, 1],
    [1, 1, 0, 1, 0], [1, 1, 0, 1, 1], [1, 1, 1, 0, 0], [1, 1, 1, 0, 1], [1, 1, 1, 1, 0],
    [1, 1, 1, 1, 1]]
/-- The `(4, ∞)` sliding-window transition digraph has `21 = 7 × 3` vertices. -/
theorem card_mInftyVertex_four : Fintype.card (MInftyVertex 4) = 21 := by
  have hall : ∀ f : Fin 5 → Fin 2, ((f 0, f 2, f 4) ≠ (0, 0, 0) ∧ (f 1, f 3) ≠ (0, 0)) ↔
      (DeBruijnVertex.equivTuple (Fin 2) 5).symm f ∈ mInftyVertexSet 4 := by decide
  have heq₂ : { f : Fin 5 → Fin 2 // (f 0, f 2, f 4) ≠ (0, 0, 0) ∧ (f 1, f 3) ≠ (0, 0) } ≃
      { p : Fin 2 × Fin 2 × Fin 2 // p ≠ (0, 0, 0) } × { q : Fin 2 × Fin 2 // q ≠ (0, 0) } :=
    ⟨fun f ↦ (⟨(f.1 0, f.1 2, f.1 4), f.2.1⟩, ⟨(f.1 1, f.1 3), f.2.2⟩),
      fun pq ↦ ⟨![pq.1.1.1, pq.2.1.1, pq.1.1.2.1, pq.2.1.2, pq.1.1.2.2], pq.1.2, pq.2.2⟩,
      fun f ↦ by ext i; fin_cases i <;> rfl, fun ⟨⟨⟨_, _, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl⟩
  rw [Fintype.card_congr (((DeBruijnVertex.equivTuple (Fin 2) 5).symm.subtypeEquiv hall).symm.trans
    heq₂), Fintype.card_prod]
  change Fintype.card { p : Fin 2 × Fin 2 × Fin 2 // p ≠ (0, 0, 0) } *
    Fintype.card { q : Fin 2 × Fin 2 // q ≠ (0, 0) } = 21; decide

private def fourInftyVertex (i : Fin 21) : MInftyVertex 4 :=
  ⟨DeBruijnVertex.mk (fourInftyPattern i) (by fin_cases i <;> rfl), by fin_cases i <;> decide⟩
private def binVal (l : List (Fin 2)) : ℕ := l.foldl (fun acc b ↦ 2 * acc + b.1) 0
/-- Explicit bijection between `Fin 21` and `MInftyVertex 4` via `fourInftyPattern`. -/
noncomputable def fourInftyPatternEquiv : Fin 21 ≃ MInftyVertex 4 :=
  Equiv.ofBijective fourInftyVertex <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j hij ↦ (Fin.strictMono_iff_lt_succ.mpr (by decide) :
        StrictMono fun k : Fin 21 ↦ binVal (fourInftyPattern k)).injective
        (congrArg (fun u : MInftyVertex 4 ↦ binVal u.1.val) hij),
     by rw [Fintype.card_fin, card_mInftyVertex_four]⟩
/-- Underlying `5`-bit word of `fourInftyPatternEquiv i`. -/
@[simp] theorem fourInftyPatternEquiv_val (i : Fin 21) :
    (fourInftyPatternEquiv i).1.val = fourInftyPattern i := by rfl
/-- Concrete `21`-vertex transition digraph for `(4, ∞)` binary sequences on `Fin 21`. -/
def fig2Digraph : Digraph (Fin 21) where
  Adj i j := (fourInftyPattern i).drop 1 = (fourInftyPattern j).take 4
/-- Definitional unfolding equation for `fig2Digraph`. -/
theorem fig2Digraph_def :
    fig2Digraph = ⟨fun i j ↦ (fourInftyPattern i).drop 1 = (fourInftyPattern j).take 4⟩ := by rfl
/-- Adjacency characterization for `fig2Digraph`. -/
@[simp, grind =] theorem fig2Digraph_adj {i j : Fin 21} :
    fig2Digraph.Adj i j ↔ (fourInftyPattern i).drop 1 = (fourInftyPattern j).take 4 := by rfl
/-- Decidability of adjacency in `fig2Digraph`. -/
instance instDecidableRelFig2DigraphAdj : DecidableRel fig2Digraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ fig2Digraph_adj.symm
/-- Digraph isomorphism identifying `fig2Digraph` on `Fin 21` with `mInftyDigraph 4`. -/
noncomputable def fig2DigraphIso : fig2Digraph.Iso (mInftyDigraph 4) where
  toEquiv := fourInftyPatternEquiv
  map_rel_iff' := by
    intro i j; rw [mInftyDigraph_adj_iff_drop_eq_take, fourInftyPatternEquiv_val,
      fourInftyPatternEquiv_val, fig2Digraph_adj]

/-- Out-degrees in `fig2Digraph`: `{9, 13, 15}` have `0`, all other vertices have `2`. -/
theorem outDegree_fig2Digraph (i : Fin 21) :
    fig2Digraph.outDegree i = if i ∈ ({9, 13, 15} : Finset (Fin 21)) then 0 else 2 := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases i <;> decide
/-- In-degrees in `fig2Digraph`: `{0, 3, 4}` have `0`, all other vertices have `2`. -/
theorem inDegree_fig2Digraph (i : Fin 21) :
    fig2Digraph.inDegree i = if i ∈ ({0, 3, 4} : Finset (Fin 21)) then 0 else 2 := by
  rw [Digraph.inDegree_eq_card_filter]; fin_cases i <;> decide
/-- Exact `(inDegree, outDegree)` classification on `{0, 3, 4}`, `{9, 13, 15}`, and interior
vertices of `fig2Digraph`. -/
theorem boundary_and_interior_degrees_fig2Digraph :
    (∀ i ∈ ({0, 3, 4} : Finset (Fin 21)),
      fig2Digraph.inDegree i = 0 ∧ fig2Digraph.outDegree i = 2) ∧
    (∀ i ∈ ({9, 13, 15} : Finset (Fin 21)),
      fig2Digraph.inDegree i = 2 ∧ fig2Digraph.outDegree i = 0) ∧
    (∀ i : Fin 21, i ∉ ({0, 3, 4, 9, 13, 15} : Finset (Fin 21)) →
      fig2Digraph.inDegree i = 2 ∧ fig2Digraph.outDegree i = 2) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;>
    rw [inDegree_fig2Digraph, outDegree_fig2Digraph] <;> fin_cases i <;> simp_all
/-- Source boundary vertices `{0, 3, 4}` can only appear at `n = 0` in any infinite walk of
`fig2Digraph`. -/
theorem source_boundary_only_start_fig2Digraph {γ : ℕ → Fin 21}
    (hadj : ∀ n : ℕ, fig2Digraph.Adj (γ n) (γ (n + 1))) {n : ℕ}
    (hmem : γ n ∈ ({0, 3, 4} : Finset (Fin 21))) : n = 0 := by
  rcases n with _ | k; · rfl
  have hpos := Digraph.inDegree_pos_iff.mpr ⟨γ k, hadj k⟩
  rw [(boundary_and_interior_degrees_fig2Digraph.1 _ hmem).1] at hpos; omega
/-- Sink boundary vertices `{9, 13, 15}` never appear in any infinite walk of `fig2Digraph`. -/
theorem sink_boundary_not_in_infinite_walk_fig2Digraph {γ : ℕ → Fin 21}
    (hadj : ∀ n : ℕ, fig2Digraph.Adj (γ n) (γ (n + 1))) (n : ℕ) :
    γ n ∉ ({9, 13, 15} : Finset (Fin 21)) := fun hmem ↦ by
  have hpos := Digraph.outDegree_pos_iff.mpr ⟨γ (n + 1), hadj n⟩
  rw [(boundary_and_interior_degrees_fig2Digraph.2.1 _ hmem).2] at hpos; omega
/-- `fig2Digraph` has `36` directed arcs. -/
theorem arcCount_fig2Digraph : fig2Digraph.arcCount = 36 := by
  rw [← Digraph.sum_outDegree_eq_arcCount]; simp only [outDegree_fig2Digraph]; decide
/-- The `4`-cycle `P1 → P5 → P14 → P10 → P1` and `5`-cycle `P2 → P7 → P17 → P14 → P10 → P2` in
`fig2Digraph`. -/
theorem fourCycle_and_fiveCycle_fig2Digraph :
    (fig2Digraph.Adj 1 5 ∧ fig2Digraph.Adj 5 14 ∧
      fig2Digraph.Adj 14 10 ∧ fig2Digraph.Adj 10 1) ∧
    (fig2Digraph.Adj 2 7 ∧ fig2Digraph.Adj 7 17 ∧ fig2Digraph.Adj 17 14 ∧
      fig2Digraph.Adj 14 10 ∧ fig2Digraph.Adj 10 2) := by decide

/-- The `15` non-boundary vertices of `fig2Digraph`, deleting `{0, 3, 4, 9, 13, 15}`. -/
def fig3VertexSet : Set (Fin 21) := { i | i ∉ ({0, 3, 4, 9, 13, 15} : Finset (Fin 21)) }
/-- Definitional unfolding equation for `fig3VertexSet`. -/
theorem fig3VertexSet_def :
    fig3VertexSet = { i | i ∉ ({0, 3, 4, 9, 13, 15} : Finset (Fin 21)) } := by rfl
/-- Membership characterization for `fig3VertexSet`. -/
@[simp, grind =] theorem mem_fig3VertexSet_iff {i : Fin 21} :
    i ∈ fig3VertexSet ↔ i ∉ ({0, 3, 4, 9, 13, 15} : Finset (Fin 21)) := by rfl
/-- Decidability of membership in `fig3VertexSet`. -/
instance instDecidablePredMemFig3VertexSet : DecidablePred (· ∈ fig3VertexSet) :=
  fun _ ↦ decidable_of_iff _ mem_fig3VertexSet_iff.symm
/-- Boundary-pruned `15`-vertex induced subdigraph of `fig2Digraph`. -/
def fig3Digraph : Digraph ↥fig3VertexSet := fig2Digraph.induce fig3VertexSet
/-- Definitional unfolding equation for `fig3Digraph`. -/
theorem fig3Digraph_def : fig3Digraph = fig2Digraph.induce fig3VertexSet := by rfl
/-- Adjacency in `fig3Digraph` coincides with adjacency in `fig2Digraph`. -/
@[simp, grind =] theorem fig3Digraph_adj {u v : ↥fig3VertexSet} :
    fig3Digraph.Adj u v ↔ fig2Digraph.Adj u.1 v.1 := by rw [fig3Digraph, Digraph.induce_adj]
/-- Decidability of adjacency in `fig3Digraph`. -/
instance instDecidableRelFig3DigraphAdj : DecidableRel fig3Digraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ fig3Digraph_adj.symm
/-- `fig3Digraph` has `15` vertices. -/
theorem card_fig3VertexSet : Fintype.card ↥fig3VertexSet = 15 := by decide
/-- `fig3Digraph` has `25` directed arcs. -/
theorem arcCount_fig3Digraph : fig3Digraph.arcCount = 25 := by
  rw [Digraph.arcCount_eq_card_filter]; decide

private def cycPredFin {n : ℕ} (k : Fin n) : Fin n :=
  if k.1 = 0 then ⟨n - 1, Nat.sub_lt k.pos Nat.one_pos⟩ else ⟨k.1 - 1, by omega⟩
private lemma cycPredFin_injective {n : ℕ} : Function.Injective (cycPredFin (n := n)) := by
  intro a b hab; have hval := congrArg Fin.val hab; dsimp only [cycPredFin] at hval
  split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega)
private lemma adj_cycPredFin_of_hamiltonianCycle {V : Type*} [Fintype V] {D : Digraph V}
    {f : Fin (Fintype.card V) ≃ V} (hf : IsDirectedHamiltonianCycle D f)
    (k : Fin (Fintype.card V)) : D.Adj (f (cycPredFin k)) (f k) := by
  rw [isDirectedHamiltonianCycle_iff, Digraph.isHamiltonianChain_iff] at hf
  dsimp only [cycPredFin]; split_ifs with hk0
  · rw [show k = ⟨0, k.pos⟩ from Fin.ext hk0]; exact hf.2 k.pos
  · have hlt : (k.1 - 1) + 1 < Fintype.card V := by have := k.2; omega
    simpa [show (⟨(k.1 - 1) + 1, hlt⟩ : Fin (Fintype.card V)) = k from Fin.ext (by simp; omega)]
      using hf.1 ⟨k.1 - 1, by have := k.2; omega⟩ hlt
/-- `fig3Digraph` is not Hamiltonian: `P10` (`10`) is the unique predecessor in `fig3Digraph` of
both distinct vertices `P1` (`1`) and `P2` (`2`). -/
theorem not_exists_hamiltonianCycle_fig3Digraph :
    ¬ ∃ f : Fin (Fintype.card ↥fig3VertexSet) ≃ ↥fig3VertexSet,
        IsDirectedHamiltonianCycle fig3Digraph f := by
  rintro ⟨f, hf⟩
  have hin1 : ∀ u : ↥fig3VertexSet, fig3Digraph.Adj u ⟨1, by decide⟩ → u = ⟨10, by decide⟩ := by
    decide
  have hin2 : ∀ u : ↥fig3VertexSet, fig3Digraph.Adj u ⟨2, by decide⟩ → u = ⟨10, by decide⟩ := by
    decide
  let p1 : ↥fig3VertexSet := ⟨1, by decide⟩; let p2 : ↥fig3VertexSet := ⟨2, by decide⟩
  have ha1 := adj_cycPredFin_of_hamiltonianCycle hf (f.symm p1); rw [f.apply_symm_apply] at ha1
  have ha2 := adj_cycPredFin_of_hamiltonianCycle hf (f.symm p2); rw [f.apply_symm_apply] at ha2
  have h12 : f (cycPredFin (f.symm p1)) = f (cycPredFin (f.symm p2)) :=
    (hin1 _ ha1).trans (hin2 _ ha2).symm
  exact absurd (congrArg (fun x : ↥fig3VertexSet ↦ x.1.1)
    (f.symm.injective (cycPredFin_injective (f.injective h12)))) (by decide)

end Fig2AndFig3Digraphs

section PeriodicRealization

private def cycPerm (L : ℕ) [NeZero L] : Equiv.Perm (Fin L) where
  toFun j := ⟨(j.1 + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  invFun i := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  left_inv j := Fin.ext <| by
    have _ := NeZero.pos L; dsimp only
    rw [show (j.1 + 1) % L + L - 1 = (j.1 + 1) % L + (L - 1) by omega, Nat.mod_add_mod,
      show j.1 + 1 + (L - 1) = j.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  right_inv i := Fin.ext <| by
    have _ := NeZero.pos L; dsimp only
    rw [Nat.mod_add_mod, show i.1 + L - 1 + 1 = i.1 + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Cyclic right-shift operator `x i ↦ x ((i - 1) mod L)` on `Fin L → ℝ`. -/
def periodicShift (L : ℕ) [NeZero L] : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ) where
  toFun x i := x ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦
    continuous_apply (⟨(i.1 + L - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L)
/-- Coordinate evaluation of `periodicShift L`. -/
@[simp] theorem periodicShift_apply {L : ℕ} [NeZero L] (x : Fin L → ℝ) (i : Fin L) :
    periodicShift L x i = x ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by rfl

/-- Diagonal scaling equivalence `x i ↦ if w i = 1 then 2 * x i else x i` on `Fin L → ℝ`. -/
noncomputable def periodicWeightDiag {L : ℕ} (w : Fin L → Fin 2) :
    (Fin L → ℝ) ≃L[ℝ] (Fin L → ℝ) where
  toFun x i := if w i = 1 then 2 * x i else x i
  invFun y i := if w i = 1 then y i / 2 else y i
  left_inv x := by ext i; dsimp only; split_ifs <;> ring
  right_inv y := by ext i; dsimp only; split_ifs <;> ring
  map_add' x y := by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  continuous_toFun := continuous_pi fun i ↦ by split_ifs <;> continuity
  continuous_invFun := continuous_pi fun i ↦ by split_ifs <;> continuity
/-- Forward coordinate evaluation of `periodicWeightDiag w`. -/
@[simp] theorem periodicWeightDiag_apply {L : ℕ} (w : Fin L → Fin 2) (x : Fin L → ℝ) (i : Fin L) :
    periodicWeightDiag w x i = if w i = 1 then 2 * x i else x i := by rfl
/-- Inverse coordinate evaluation of `(periodicWeightDiag w).symm`. -/
@[simp] theorem periodicWeightDiag_symm_apply {L : ℕ} (w : Fin L → Fin 2) (y : Fin L → ℝ)
    (i : Fin L) : (periodicWeightDiag w).symm y i = if w i = 1 then y i / 2 else y i := by rfl
/-- Weighted cyclic shift operator on `Fin L → ℝ`, conjugating `periodicShift L` by
`periodicWeightDiag w`. -/
noncomputable def periodicWeightedCLM {L : ℕ} [NeZero L] (w : Fin L → Fin 2) :
    (Fin L → ℝ) →L[ℝ] (Fin L → ℝ) :=
  (periodicWeightDiag w).toContinuousLinearMap.comp
    ((periodicShift L).comp (periodicWeightDiag w).symm.toContinuousLinearMap)
/-- Power conjugacy intertwining `periodicShift L ^ k` and `periodicWeightedCLM w ^ k`. -/
theorem periodicWeightDiag_periodicShift_pow {L : ℕ} [NeZero L] (w : Fin L → Fin 2)
    (k : ℕ) (x : Fin L → ℝ) :
    (periodicWeightedCLM w ^ k) (periodicWeightDiag w x) =
      periodicWeightDiag w ((periodicShift L ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; simp [periodicWeightedCLM]

private lemma cycPerm_iterate {L : ℕ} [NeZero L] (k : ℕ) (j : Fin L) :
    ((cycPerm L : Fin L → Fin L)^[k]) j = ⟨(j.1 + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  induction k with
  | zero => exact Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Fin.ext (by simp [cycPerm, Nat.mod_add_mod, Nat.add_assoc])
private lemma periodicShift_pow_apply {L : ℕ} [NeZero L] (k : ℕ) (x : Fin L → ℝ) (i : Fin L) :
    ((periodicShift L ^ k) x) i = x (((cycPerm L).symm : Fin L → Fin L)^[k] i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, periodicShift_apply]
    exact (ih ((cycPerm L).symm i)).trans (by rw [← Function.iterate_succ_apply])
private lemma abs_periodicWeightDiag_apply {L : ℕ} (w : Fin L → Fin 2) (y : Fin L → ℝ)
    (i : Fin L) : |periodicWeightDiag w y i| = (1 + ((w i : ℕ) : ℝ)) * |y i| := by
  rw [periodicWeightDiag_apply]
  match hb : w i with | ⟨0, _⟩ => simp | ⟨1, _⟩ => norm_num [abs_mul]

/-- If `k ↦ w (k % L)` is an `(m, ∞)`-sequence, then `periodicWeightedCLM w` is an
`(m, ∞)`-isometry on `Fin L → ℝ`. -/
theorem periodicWeightedCLM_isMInftyIsometry {L m : ℕ} [NeZero L] {w : Fin L → Fin 2}
    (hseq : IsMInftySeq m (fun k ↦ ((w ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩ : ℕ) : ℝ))) :
    IsMInftyIsometry m (periodicWeightedCLM w) := by
  have hL : 0 < L := NeZero.pos L; have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hm : 1 ≤ m := hseq.one_le
  let a : ℕ → ℝ := fun k ↦ ((w ⟨k % L, Nat.mod_lt k hL⟩ : ℕ) : ℝ)
  let M : ℝ := evenWindowMax a 0 m hm
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans (hseq.le_windowMax_zero hm 0)
  refine ⟨hm, fun z ↦ ?_⟩; let x : Fin L → ℝ := (periodicWeightDiag w).symm z
  rw [show z = periodicWeightDiag w x from ((periodicWeightDiag w).apply_symm_apply z).symm]
  let f : ℕ → ℝ := fun k ↦ ‖(periodicWeightedCLM w ^ k) (periodicWeightDiag w x)‖
  have hupper (k : ℕ) : f k ≤ (1 + M) * ‖x‖ := by
    dsimp only [f]; rw [periodicWeightDiag_periodicShift_pow]
    refine (pi_norm_le_iff_of_nonempty _).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_periodicWeightDiag_apply, periodicShift_pow_apply]
    have hwi : ((w i : ℕ) : ℝ) ≤ M := by
      simpa [a, show (⟨i.1 % L, Nat.mod_lt i.1 hL⟩ : Fin L) = i from
        Fin.ext (Nat.mod_eq_of_lt i.2)] using hseq.le_windowMax_zero hm i.1
    exact mul_le_mul (by linarith) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x _)
      (abs_nonneg _) (by linarith)
  obtain ⟨j₀, _, hj₀max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin L ↦ |x j|)
  have hj₀norm : |x j₀| = ‖x‖ :=
    le_antisymm (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x j₀)
      ((pi_norm_le_iff_of_nonempty _).mpr fun j ↦ by
        rw [Real.norm_eq_abs, ← hj₀max]
        exact Finset.le_sup' (fun j : Fin L ↦ |x j|) (Finset.mem_univ j))
  have hlower (s : ℕ) (hs : a (j₀.1 + s) = M) : (1 + M) * ‖x‖ ≤ f s := by
    dsimp only [f]; rw [periodicWeightDiag_periodicShift_pow]
    have hc := norm_le_pi_norm (periodicWeightDiag w ((periodicShift L ^ s) x))
      (((cycPerm L : Fin L → Fin L)^[s]) j₀)
    rw [Real.norm_eq_abs, abs_periodicWeightDiag_apply, periodicShift_pow_apply,
      perm_symm_iterate_cancel (cycPerm L) s j₀, cycPerm_iterate, hj₀norm] at hc
    simpa [a, hs] using hc
  obtain ⟨t₁, ht₁, t₂, ht₂, he₁, ho₂, hM₁, hM₂⟩ := hseq.attains_twice hm j₀.1
  rw [Finset.mem_Icc] at ht₁ ht₂
  obtain ⟨⟨se, hse_le, hse_ev, hseM⟩, ⟨so, hso_le, hso_od, hsoM⟩⟩ :=
    shift_sub_both_parities ht₁ ht₂ he₁ ho₂ (P := fun s ↦ a (j₀.1 + s) = M)
      (by simpa [Nat.add_sub_of_le ht₁.1] using hM₁)
      (by simpa [Nat.add_sub_of_le ht₂.1] using hM₂)
  exact (le_antisymm ((evenWindowMax_le_iff hm).mpr fun k _ _ ↦ hupper k)
      ((hlower se hseM).trans (le_evenWindowMax f hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        hse_ev))).trans
    (le_antisymm ((oddWindowMax_le_iff hm).mpr fun k _ _ ↦ hupper k)
      ((hlower so hsoM).trans (le_oddWindowMax f hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        hso_od))).symm

/-- At `y = periodicWeightDiag w (Pi.single 0 1)`, `‖(periodicWeightedCLM w ^ k) y‖` equals `2`
when `w (k % L) = 1` and `1` otherwise. -/
theorem norm_periodicWeightedCLM_pow_single {L : ℕ} [NeZero L] (w : Fin L → Fin 2) (k : ℕ) :
    ‖(periodicWeightedCLM w ^ k) (periodicWeightDiag w (Pi.single 0 1))‖ =
      if w ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩ = 1 then 2 else 1 := by
  let idx : Fin L := ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩
  have hcyc : ((cycPerm L : Fin L → Fin L)^[k]) 0 = idx := by
    simpa [idx] using cycPerm_iterate (L := L) k 0
  have hvec : periodicWeightDiag w ((periodicShift L ^ k) (Pi.single 0 (1 : ℝ))) =
      Pi.single idx (if w idx = 1 then (2 : ℝ) else 1) := by
    ext i; rw [periodicWeightDiag_apply, periodicShift_pow_apply]
    by_cases hi : i = idx
    · subst hi; rw [← hcyc, perm_symm_iterate_cancel (cycPerm L) k 0, hcyc]
      simp only [Pi.single_eq_same]; split_ifs <;> ring
    · have hne : (((cycPerm L).symm : Fin L → Fin L)^[k] i) ≠ 0 := fun h0 ↦ hi <| by
        rw [← hcyc, ← h0, perm_iterate_cancel (cycPerm L) k i]
      simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hi]
  rw [periodicWeightDiag_periodicShift_pow, hvec, Pi.norm_single]; split_ifs <;> norm_num

/-- When `w` contains `1`, the orbit of `periodicWeightDiag w (Pi.single 0 1)` under
`periodicWeightedCLM w` attains maximum `2` and its `maxIndicator` reproduces `k ↦ w (k % L)`. -/
theorem maxIndicator_periodicWeightedCLM_pow_single {L : ℕ} [NeZero L] {w : Fin L → Fin 2}
    (hw1 : ∃ i : Fin L, w i = 1) :
    let y := periodicWeightDiag w (Pi.single 0 1)
    (∀ k : ℕ, ‖(periodicWeightedCLM w ^ k) y‖ ≤ 2) ∧
    (∃ k : ℕ, ‖(periodicWeightedCLM w ^ k) y‖ = 2) ∧
    (∀ k : ℕ, maxIndicator 2 (fun n ↦ ‖(periodicWeightedCLM w ^ n) y‖) k =
      w ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩) := by
  intro y; refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · dsimp only [y]; rw [norm_periodicWeightedCLM_pow_single]; split_ifs <;> norm_num
  · obtain ⟨i, hi⟩ := hw1; refine ⟨i.1, ?_⟩
    dsimp only [y]; rw [norm_periodicWeightedCLM_pow_single]
    simp [show (⟨i.1 % L, Nat.mod_lt i.1 (NeZero.pos L)⟩ : Fin L) = i from
      Fin.ext (Nat.mod_eq_of_lt i.2), hi]
  · dsimp only [y]; have hk := norm_periodicWeightedCLM_pow_single w k
    match hb : w ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩ with
    | ⟨0, _⟩ => exact maxIndicator_eq_zero_iff.mpr (by rw [hk, hb]; norm_num)
    | ⟨1, _⟩ => exact maxIndicator_eq_one_iff.mpr (by rw [hk, hb]; simp)

end PeriodicRealization

end Papers.arxiv_2503_09654
