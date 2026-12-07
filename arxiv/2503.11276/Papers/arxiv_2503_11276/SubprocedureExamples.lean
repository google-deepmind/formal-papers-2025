module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11276.Bipartitions
public import Papers.arxiv_2503_11276.DiagramBasis
public import Papers.arxiv_2503_11276.FullyLabelledDiagrams
public import Papers.arxiv_2503_11276.LabelledDiagrams
public import Papers.arxiv_2503_11276.MapLabelCorrectness
public import Papers.arxiv_2503_11276.MapLabels
public import Papers.arxiv_2503_11276.OrbitBasis
public import Papers.arxiv_2503_11276.Unrolling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Subprocedure I, II, and V Examples (Appendix D)

This module formalizes the worked intermediate-subprocedure and output-unrolling examples from
Appendix D (`ProcIex1`, `ProcIex16`, and Example `\ref{subIII34ex}` / `ProcIex29`) of
`arXiv:2503.11276` (`v1`) under standard Lean axioms, verifying:

- **Appendix D Subprocedure I Example (`ProcIex1`, `L3021–3260`)**: for $\pi = \{[1, 2], [0, 1],
  [0, 1]\}$, `subprocedureI π` has exact grouped-output cardinalities `1, 1, 2, 1` on `(2, 1, 1)`,
  `(3, 1)`, `(2, 2)`, and `(4)` (total `5` partially labelled diagrams, and `0` on any other
  `GroupedOutput 4`).
- **Appendix D Subprocedure II Example (`ProcIex16`, `L3415–3703`)**: for the partially labelled
  `(4, 3)`-diagram `P` with grouped output `(2, 1)`, zero input wires on the two output-labelled
  spiders, and unlabelled input-only wire multiset `{2, 1, 1}`, Subprocedure II produces `25 - 3 =
  22` distinct merged fully labelled diagrams.
- **Appendix D `(3, 4)` Example (`\ref{subIII34ex}`, `ProcIex29`, `L3911–4104`)**: for $\pi =
  \{[1, 2], [2, 2]\}$, Subprocedure V splits the `(2, 2)` left-grouped map label into `3` distinct
  map labels (`(i,i,j,j)`, `(i,j,i,j)`, `(i,j,j,i)`), yielding `(mapLabelProcedure 2 π).card = 4`,
  `(mapLabelProcedure 1 π).card = 1`, equations `\ref{D5equ1}`–`\ref{D5equ3}` for $i \neq j$, and
  $D_\pi(T)_{i,i,i,i} = T_{i,i,i}$ for all $n$ (including $n = 1$).
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276 TensorProduct

private theorem count_sym_ofFn_eq {n k : ℕ} (f : Fin k → Fin n) (c : Fin n) :
    Multiset.count c ((Sym.ofFn f : Sym (Fin n) k) : Multiset (Fin n)) =
      ∑ i : Fin k, if f i = c then 1 else 0 := by
  classical
  rw [Sym.coe_ofFn, Multiset.coe_count, List.count_ofFn, Finset.card_filter]

private theorem sym_ofFn_triple_eq_iff {n : ℕ} (x y a b d : Fin n) :
    (Sym.ofFn ![x, x, y] : Sym (Fin n) 3) = Sym.ofFn ![a, b, d] ↔
      (![a, b, d] : Fin 3 → Fin n) ∈ ({![x, x, y], ![x, y, x], ![y, x, x]} :
        Finset (Fin 3 → Fin n)) := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hmem3 : ∀ u v w : Fin n,
      ((Sym.ofFn ![u, v, w] : Sym (Fin n) 3) : Multiset (Fin n)) = u ::ₘ v ::ₘ w ::ₘ 0 := by
    intro u v w
    rw [Sym.coe_ofFn]
    simp [List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe]
  constructor
  · intro h
    have hm := congrArg (fun s : Sym (Fin n) 3 => (s : Multiset (Fin n))) h
    rw [hmem3, hmem3] at hm
    have hcy := congrArg (Multiset.count y) hm
    have hy : y = a ∨ y = b ∨ y = d := by
      have hm_mem : y ∈ (a ::ₘ b ::ₘ d ::ₘ (0 : Multiset (Fin n))) :=
        hm ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self y 0))
      simpa [or_assoc, eq_comm] using hm_mem
    have hpair : ∀ {u v : Fin n}, (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) = u ::ₘ v ::ₘ 0 →
        u = x ∧ v = x := by
      intro u v hmv
      have hu : u ∈ (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) := hmv ▸ Multiset.mem_cons_self u _
      have hv : v ∈ (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) :=
        hmv ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self v 0)
      exact ⟨by simpa using hu, by simpa using hv⟩
    rcases hy with rfl | rfl | rfl
    · have hperm : (x ::ₘ x ::ₘ y ::ₘ (0 : Multiset (Fin n))) = y ::ₘ x ::ₘ x ::ₘ 0 := by
        rw [Multiset.cons_swap x y 0, Multiset.cons_swap x y (x ::ₘ 0)]
      obtain ⟨rfl, rfl⟩ := hpair (Multiset.cons_inj_right y |>.mp (hperm.symm.trans hm))
      right; right; rfl
    · have hperm1 : (x ::ₘ x ::ₘ y ::ₘ (0 : Multiset (Fin n))) = y ::ₘ x ::ₘ x ::ₘ 0 := by
        rw [Multiset.cons_swap x y 0, Multiset.cons_swap x y (x ::ₘ 0)]
      have hperm2 : (a ::ₘ y ::ₘ d ::ₘ (0 : Multiset (Fin n))) = y ::ₘ a ::ₘ d ::ₘ 0 :=
        Multiset.cons_swap a y (d ::ₘ 0)
      obtain ⟨rfl, rfl⟩ :=
        hpair (Multiset.cons_inj_right y |>.mp (hperm1.symm.trans (hm.trans hperm2)))
      right; left; rfl
    · have hperm1 : (x ::ₘ x ::ₘ y ::ₘ (0 : Multiset (Fin n))) = y ::ₘ x ::ₘ x ::ₘ 0 := by
        rw [Multiset.cons_swap x y 0, Multiset.cons_swap x y (x ::ₘ 0)]
      have hperm2 : (a ::ₘ b ::ₘ y ::ₘ (0 : Multiset (Fin n))) = y ::ₘ a ::ₘ b ::ₘ 0 := by
        rw [Multiset.cons_swap b y 0, Multiset.cons_swap a y (b ::ₘ 0)]
      obtain ⟨rfl, rfl⟩ :=
        hpair (Multiset.cons_inj_right y |>.mp (hperm1.symm.trans (hm.trans hperm2)))
      left; rfl
  · rintro (h | h | h) <;> rw [h]
    · apply Sym.coe_injective; rw [hmem3, hmem3, Multiset.cons_swap x y 0]
    · apply Sym.coe_injective
      rw [hmem3, hmem3, Multiset.cons_swap x y 0, Multiset.cons_swap x y (x ::ₘ 0)]

private theorem propagateDiagramPair_eq_of_count {n k l t : ℕ} {π : Bipartition k l}
    (f : Fin t → ℕ × ℕ) (hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts)
    (v : Fin t → Fin n) (I : Sym (Fin n) l) (J : Sym (Fin n) k)
    (hI : ∀ c : Fin n, (∑ i : Fin t, if v i = c then (f i).2 else 0) =
      Multiset.count c (I : Multiset (Fin n)))
    (hJ : ∀ c : Fin n, (∑ i : Fin t, if v i = c then (f i).1 else 0) =
      Multiset.count c (J : Multiset (Fin n))) :
    propagateDiagramPair f hf v = (I, J) := by
  classical
  refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
    (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
  · rw [count_fst_propagateDiagramPair, Finset.sum_filter]; exact hI c
  · rw [count_snd_propagateDiagramPair, Finset.sum_filter]; exact hJ c

private theorem count_fst_eq_of_propagateDiagramPair {n k l t : ℕ} {π : Bipartition k l}
    {f : Fin t → ℕ × ℕ} {hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts}
    {v : Fin t → Fin n} {I : Sym (Fin n) l} {J : Sym (Fin n) k}
    (h : propagateDiagramPair f hf v = (I, J)) (c : Fin n) :
    (∑ i : Fin t, if v i = c then (f i).2 else 0) =
      Multiset.count c (I : Multiset (Fin n)) := by
  classical
  have hc := congrArg (fun p => Multiset.count c (p.1 : Multiset (Fin n))) h
  rwa [count_fst_propagateDiagramPair, Finset.sum_filter] at hc

private theorem count_snd_eq_of_propagateDiagramPair {n k l t : ℕ} {π : Bipartition k l}
    {f : Fin t → ℕ × ℕ} {hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts}
    {v : Fin t → Fin n} {I : Sym (Fin n) l} {J : Sym (Fin n) k}
    (h : propagateDiagramPair f hf v = (I, J)) (c : Fin n) :
    (∑ i : Fin t, if v i = c then (f i).1 else 0) =
      Multiset.count c (J : Multiset (Fin n)) := by
  classical
  have hc := congrArg (fun p => Multiset.count c (p.2 : Multiset (Fin n))) h
  rwa [count_snd_propagateDiagramPair, Finset.sum_filter] at hc

/-! ### Appendix D: Subprocedure I, II, and V Worked Examples -/

/-- **Appendix D Subprocedure I Example (`ProcIex1`, `L3021–3260`)**: for the `(1, 4)`-bipartition
$\pi = \{[1, 2], [0, 1], [0, 1]\}$, `subprocedureI π` has cardinalities `1, 1, 2, 1` on the four
grouped outputs `(2, 1, 1)`, `(3, 1)`, `(2, 2)`, and `(4)` (total `5` partially labelled diagrams,
and `0` on any other `GroupedOutput 4`). -/
theorem appD_procIex1 :
    let π : Bipartition 1 4 :=
      { parts := {(1, 2), (0, 1), (0, 1)}
        parts_ne_zero := by simp
        sum_fst := by decide
        sum_snd := by decide }
    let g211 : GroupedOutput 4 :=
      { numColors := 3
        counts := ![2, 1, 1]
        counts_antitone := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        counts_pos := by intro a; fin_cases a <;> decide
        counts_sum := by decide }
    let g31 : GroupedOutput 4 :=
      { numColors := 2
        counts := ![3, 1]
        counts_antitone := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        counts_pos := by intro a; fin_cases a <;> decide
        counts_sum := by decide }
    let g22 : GroupedOutput 4 :=
      { numColors := 2
        counts := ![2, 2]
        counts_antitone := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        counts_pos := by intro a; fin_cases a <;> decide
        counts_sum := by decide }
    let g4 : GroupedOutput 4 :=
      { numColors := 1
        counts := ![4]
        counts_antitone := by intro a b _; fin_cases a; fin_cases b; exact le_rfl
        counts_pos := by intro a; fin_cases a; decide
        counts_sum := by decide }
    (subprocedureI π g211).card = 1 ∧
    (subprocedureI π g31).card = 1 ∧
    (subprocedureI π g22).card = 2 ∧
    (subprocedureI π g4).card = 1 ∧
    (∀ g : GroupedOutput 4, g ∉ ({g211, g31, g22, g4} : Finset (GroupedOutput 4)) →
      subprocedureI π g = ∅) := by
  intro π g211 g31 g22 g4
  have hsorted : sortedSpiders π = [(1, 2), (0, 1), (0, 1)] := by
    let L₀ : List (ℕ × ℕ) := [(1, 2), (0, 1), (0, 1)]
    have hperm : List.Perm (sortedSpiders π) L₀ :=
      Multiset.coe_eq_coe.mp (coe_sortedSpiders π)
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ spiderGe) (by decide)
  have hout : outputSpiders π = [(1, 2), (0, 1), (0, 1)] := by
    rw [outputSpiders_def, hsorted]; decide
  have hin0 : inputOnlySpiders π = [] := by
    rw [inputOnlySpiders_def, hsorted]; decide
  have hlen : (outputSpiders π).length = 3 := by rw [hout]; rfl
  let P211 : PartiallyLabelledDiagram 1 4 :=
    { groupedOutput := g211, fixInOut := ![1, 0, 0], unlabelledIn := 0, sum_in := by decide }
  let P31 : PartiallyLabelledDiagram 1 4 :=
    { groupedOutput := g31, fixInOut := ![1, 0], unlabelledIn := 0, sum_in := by decide }
  let P22a : PartiallyLabelledDiagram 1 4 :=
    { groupedOutput := g22, fixInOut := ![1, 0], unlabelledIn := 0, sum_in := by decide }
  let P22b : PartiallyLabelledDiagram 1 4 :=
    { groupedOutput := g22, fixInOut := ![0, 1], unlabelledIn := 0, sum_in := by decide }
  let P4 : PartiallyLabelledDiagram 1 4 :=
    { groupedOutput := g4, fixInOut := ![1], unlabelledIn := 0, sum_in := by decide }
  have hmem_iff : ∀ (g : GroupedOutput 4) (P : PartiallyLabelledDiagram 1 4),
      P ∈ subprocedureI π g ↔
        ∃ hg : P.groupedOutput = g, P.unlabelledIn = 0 ∧
        ∃ α : Fin 3 → Fin g.numColors,
          (∀ q : Fin g.numColors,
              (if α 0 = q then 2 else 0) + (if α 1 = q then 1 else 0) +
              (if α 2 = q then 1 else 0) = g.counts q) ∧
          (∀ q : Fin P.groupedOutput.numColors,
              (if α 0 = Fin.cast (congrArg GroupedOutput.numColors hg) q then 1 else 0) =
                P.fixInOut q) := by
    intro g P
    rw [mem_subprocedureI_iff, hin0]
    simp only [List.map_nil, Multiset.coe_nil]
    have hout_elem : ∀ i : Fin (outputSpiders π).length,
        (outputSpiders π)[i.1] = (![(1, 2), (0, 1), (0, 1)] : Fin 3 → ℕ × ℕ) (Fin.cast hlen i) :=
      fun i => by
        have hi : (outputSpiders π)[i.1] = ([(1, 2), (0, 1), (0, 1)] : List (ℕ × ℕ))[i.1]'
            (by simpa [hout] using i.2) := by simp [hout]
        rw [hi]
        have hi3 : i.1 < 3 := hlen ▸ i.2
        rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with h0 | h1 | h2
        · have hf0 : Fin.cast hlen i = 0 := Fin.ext h0; simp [h0, hf0]
        · have hf1 : Fin.cast hlen i = 1 := Fin.ext h1; simp [h1, hf1]
        · have hf2 : Fin.cast hlen i = 2 := Fin.ext h2; simp [h2, hf2]
    have hsum_cast : ∀ (m₀ m₁ : ℕ) (hm : m₀ = m₁) (β₀ : Fin (outputSpiders π).length → Fin m₀)
        (β₁ : Fin 3 → Fin m₁) (hβ : ∀ i, Fin.cast hm (β₀ i) = β₁ (Fin.cast hlen i))
        (w : ℕ × ℕ → ℕ) (q₀ : Fin m₀) (q₁ : Fin m₁) (hq : Fin.cast hm q₀ = q₁),
        (∑ i ∈ Finset.univ.filter fun i => β₀ i = q₀, w (outputSpiders π)[i.1]) =
          ∑ j : Fin 3, if β₁ j = q₁ then w ((![(1, 2), (0, 1), (0, 1)] : Fin 3 → ℕ × ℕ) j)
            else 0 := by
      intro m₀ m₁ hm β₀ β₁ hβ w q₀ q₁ hq
      subst hm
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
      have hq' : q₀ = q₁ := by simpa using hq
      have hbi : β₀ i = β₁ (Fin.cast hlen i) := by simpa using hβ i
      rw [hout_elem i, hbi, hq']
      rfl
    constructor
    · rintro ⟨hg, hu, α₀, hout_sum, hin_sum⟩
      refine ⟨hg, hu, fun j => Fin.cast (congrArg GroupedOutput.numColors hg)
        (α₀ (Fin.cast hlen.symm j)), fun q => ?_, fun q => ?_⟩
      · have hs := hsum_cast _ _ (congrArg GroupedOutput.numColors hg) α₀
          (fun j => Fin.cast (congrArg GroupedOutput.numColors hg) (α₀ (Fin.cast hlen.symm j)))
          (fun _ => rfl) Prod.snd (Fin.cast (congrArg GroupedOutput.numColors hg.symm) q) q
          (Fin.ext rfl)
        rw [Fin.sum_univ_three] at hs
        have hq := hout_sum (Fin.cast (congrArg GroupedOutput.numColors hg.symm) q)
        have hgrhs : P.groupedOutput.counts
            (Fin.cast (congrArg GroupedOutput.numColors hg.symm) q) = g.counts q := by
          cases hg; rfl
        rw [hs, hgrhs] at hq
        exact hq
      · have hs := hsum_cast _ _ (congrArg GroupedOutput.numColors hg) α₀
          (fun j => Fin.cast (congrArg GroupedOutput.numColors hg) (α₀ (Fin.cast hlen.symm j)))
          (fun _ => rfl) Prod.fst q (Fin.cast (congrArg GroupedOutput.numColors hg) q) rfl
        rw [Fin.sum_univ_three] at hs
        have hq := hin_sum q
        rw [hs] at hq
        simpa using hq
    · rintro ⟨hg, hu, α, hout_sum, hin_sum⟩
      refine ⟨hg, hu, fun i => Fin.cast (congrArg GroupedOutput.numColors hg.symm)
        (α (Fin.cast hlen i)), fun q => ?_, fun q => ?_⟩
      · have hs := hsum_cast _ _ (congrArg GroupedOutput.numColors hg)
          (fun i => Fin.cast (congrArg GroupedOutput.numColors hg.symm) (α (Fin.cast hlen i)))
          α (fun _ => Fin.ext rfl) Prod.snd q
          (Fin.cast (congrArg GroupedOutput.numColors hg) q) rfl
        have hgrhs : g.counts (Fin.cast (congrArg GroupedOutput.numColors hg) q) =
            P.groupedOutput.counts q := by cases hg; rfl
        rw [hs, Fin.sum_univ_three]
        exact (hout_sum _).trans hgrhs
      · have hs := hsum_cast _ _ (congrArg GroupedOutput.numColors hg)
          (fun i => Fin.cast (congrArg GroupedOutput.numColors hg.symm) (α (Fin.cast hlen i)))
          α (fun _ => Fin.ext rfl) Prod.fst q
          (Fin.cast (congrArg GroupedOutput.numColors hg) q) rfl
        rw [hs, Fin.sum_univ_three]
        simpa using hin_sum q
  have h211 : subprocedureI π g211 = {P211} := by
    ext P
    rw [hmem_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, hu, α, hcnt, hfix⟩
      refine PartiallyLabelledDiagram.ext_of_eq hg (fun q => ?_) hu
      have hα0 : α 0 = 0 := by
        have hc1 := hcnt ⟨1, by dsimp [g211]; omega⟩
        have hc2 := hcnt ⟨2, by dsimp [g211]; omega⟩
        change (if α 0 = ⟨1, _⟩ then 2 else 0) + (if α 1 = ⟨1, _⟩ then 1 else 0) +
          (if α 2 = ⟨1, _⟩ then 1 else 0) = 1 at hc1
        change (if α 0 = ⟨2, _⟩ then 2 else 0) + (if α 1 = ⟨2, _⟩ then 1 else 0) +
          (if α 2 = ⟨2, _⟩ then 1 else 0) = 1 at hc2
        have hlt := (α 0).2
        change (α 0).1 < 3 at hlt
        rcases (show (α 0).1 = 0 ∨ (α 0).1 = 1 ∨ (α 0).1 = 2 by omega) with h0 | h1 | h2
        · exact Fin.ext h0
        · rw [show α 0 = ⟨1, by dsimp [g211]; omega⟩ from Fin.ext h1] at hc1
          split_ifs at hc1 <;> omega
        · rw [show α 0 = ⟨2, by dsimp [g211]; omega⟩ from Fin.ext h2] at hc2
          split_ifs at hc2 <;> omega
      rw [← hfix q, hα0]
      change (if (0 : Fin 3) = Fin.cast (congrArg GroupedOutput.numColors hg) q then 1 else 0) =
        P211.fixInOut (Fin.cast (congrArg GroupedOutput.numColors hg) q)
      have hq3 := (Fin.cast (congrArg GroupedOutput.numColors hg) q).2
      change (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 < 3 at hq3
      rcases (show (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 0 ∨
          (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 1 ∨
          (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 2 by omega) with h0 | h1 | h2
      · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 0 from Fin.ext h0]
        decide
      · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 1 from Fin.ext h1]
        decide
      · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 2 from Fin.ext h2]
        decide
    · rintro rfl
      exact ⟨rfl, rfl, ![0, 1, 2], fun q => by fin_cases q <;> decide,
        fun q => by fin_cases q <;> decide⟩
  have h31 : subprocedureI π g31 = {P31} := by
    ext P
    rw [hmem_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, hu, α, hcnt, hfix⟩
      refine PartiallyLabelledDiagram.ext_of_eq hg (fun q => ?_) hu
      have hα0 : α 0 = 0 := by
        have hc0 := hcnt ⟨0, by dsimp [g31]; omega⟩
        change (if α 0 = ⟨0, _⟩ then 2 else 0) + (if α 1 = ⟨0, _⟩ then 1 else 0) +
          (if α 2 = ⟨0, _⟩ then 1 else 0) = 3 at hc0
        have hlt := (α 0).2
        change (α 0).1 < 2 at hlt
        rcases (show (α 0).1 = 0 ∨ (α 0).1 = 1 by omega) with h0 | h1
        · exact Fin.ext h0
        · rw [show α 0 = ⟨1, by dsimp [g31]; omega⟩ from Fin.ext h1] at hc0
          change 0 + (if α 1 = ⟨0, _⟩ then 1 else 0) +
            (if α 2 = ⟨0, _⟩ then 1 else 0) = 3 at hc0
          split_ifs at hc0 <;> omega
      rw [← hfix q, hα0]
      change (if (0 : Fin 2) = Fin.cast (congrArg GroupedOutput.numColors hg) q then 1 else 0) =
        P31.fixInOut (Fin.cast (congrArg GroupedOutput.numColors hg) q)
      have hq2 := (Fin.cast (congrArg GroupedOutput.numColors hg) q).2
      change (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 < 2 at hq2
      rcases (show (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 0 ∨
          (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 1 by omega) with h0 | h1
      · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 0 from Fin.ext h0]
        decide
      · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 1 from Fin.ext h1]
        decide
    · rintro rfl
      exact ⟨rfl, rfl, ![0, 0, 1], fun q => by fin_cases q <;> decide,
        fun q => by fin_cases q <;> decide⟩
  have h22 : subprocedureI π g22 = {P22a, P22b} := by
    ext P
    rw [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, hu, α, _, hfix⟩
      have hlt := (α 0).2
      change (α 0).1 < 2 at hlt
      rcases (show (α 0).1 = 0 ∨ (α 0).1 = 1 by omega) with h0 | h1
      · left
        refine PartiallyLabelledDiagram.ext_of_eq hg (fun q => ?_) hu
        rw [← hfix q, show α 0 = ⟨0, by dsimp [g22]; omega⟩ from Fin.ext h0]
        change (if (0 : Fin 2) = Fin.cast (congrArg GroupedOutput.numColors hg) q then 1 else 0) =
          P22a.fixInOut (Fin.cast (congrArg GroupedOutput.numColors hg) q)
        have hq2 := (Fin.cast (congrArg GroupedOutput.numColors hg) q).2
        change (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 < 2 at hq2
        rcases (show (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 0 ∨
            (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 1 by omega) with hq0 | hq1
        · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 0 from Fin.ext hq0]
          decide
        · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 1 from Fin.ext hq1]
          decide
      · right
        refine PartiallyLabelledDiagram.ext_of_eq hg (fun q => ?_) hu
        rw [← hfix q, show α 0 = ⟨1, by dsimp [g22]; omega⟩ from Fin.ext h1]
        change (if (1 : Fin 2) = Fin.cast (congrArg GroupedOutput.numColors hg) q then 1 else 0) =
          P22b.fixInOut (Fin.cast (congrArg GroupedOutput.numColors hg) q)
        have hq2 := (Fin.cast (congrArg GroupedOutput.numColors hg) q).2
        change (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 < 2 at hq2
        rcases (show (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 0 ∨
            (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 1 by omega) with hq0 | hq1
        · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 0 from Fin.ext hq0]
          decide
        · rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 1 from Fin.ext hq1]
          decide
    · rintro (rfl | rfl)
      · exact ⟨rfl, rfl, ![0, 1, 1], fun q => by fin_cases q <;> decide,
          fun q => by fin_cases q <;> decide⟩
      · exact ⟨rfl, rfl, ![1, 0, 0], fun q => by fin_cases q <;> decide,
          fun q => by fin_cases q <;> decide⟩
  have h4 : subprocedureI π g4 = {P4} := by
    ext P
    rw [hmem_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, hu, α, _, hfix⟩
      refine PartiallyLabelledDiagram.ext_of_eq hg (fun q => ?_) hu
      have hlt : (α 0).1 < 1 := (α 0).2
      have hα0 : (α 0).1 = 0 := Nat.lt_one_iff.mp hlt
      rw [← hfix q, show α 0 = ⟨0, by dsimp [g4]; omega⟩ from Fin.ext hα0]
      change (if (0 : Fin 1) = Fin.cast (congrArg GroupedOutput.numColors hg) q then 1 else 0) =
        P4.fixInOut (Fin.cast (congrArg GroupedOutput.numColors hg) q)
      have hql : (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 < 1 :=
        (Fin.cast (congrArg GroupedOutput.numColors hg) q).2
      have hq0 : (Fin.cast (congrArg GroupedOutput.numColors hg) q).1 = 0 :=
        Nat.lt_one_iff.mp hql
      rw [show Fin.cast (congrArg GroupedOutput.numColors hg) q = 0 from Fin.ext hq0]
      decide
    · rintro rfl
      exact ⟨rfl, rfl, ![0, 0, 0], fun q => by fin_cases q; decide,
        fun q => by fin_cases q; decide⟩
  have hother : ∀ g : GroupedOutput 4, g ∉ ({g211, g31, g22, g4} : Finset (GroupedOutput 4)) →
      subprocedureI π g = ∅ := by
    intro g hg_not
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rcases (hmem_iff g P).mp hP with ⟨_, _, α, hcnt, _⟩
    apply hg_not
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hr_pos : 0 < g.numColors := by
      by_contra h0
      have hr0 : g.numColors = 0 := by omega
      have hs := g.counts_sum
      have hs0 : ∑ q : Fin g.numColors, g.counts q = 0 :=
        Finset.sum_eq_zero fun q _ => (Fin.cast hr0 q).elim0
      omega
    have hr_le3 : g.numColors ≤ 3 := by
      by_contra hgt
      have hle4 : g.numColors ≤ 4 := calc
        g.numColors = ∑ _ : Fin g.numColors, (1 : ℕ) := by simp
        _ ≤ ∑ q, g.counts q := Finset.sum_le_sum fun q _ => g.counts_pos q
        _ = 4 := g.counts_sum
      have hr4 : g.numColors = 4 := by omega
      let α4 : Fin 3 → Fin 4 := fun i => Fin.cast hr4 (α i)
      have hex : ∃ q : Fin 4, ∀ i : Fin 3, α4 i ≠ q := by
        by_contra hall
        have hall' : ∀ q : Fin 4, ∃ i : Fin 3, α4 i = q := fun q => by
          by_contra hq
          exact hall ⟨q, fun i hi => hq ⟨i, hi⟩⟩
        let f : Fin 4 → Fin 3 := fun q => (hall' q).choose
        have hf_inj : Function.Injective f := fun q₁ q₂ h => by
          have h1 : α4 (f q₁) = q₁ := (hall' q₁).choose_spec
          have h2 : α4 (f q₂) = q₂ := (hall' q₂).choose_spec
          dsimp only [f] at h
          rw [← h1, ← h2]
          dsimp only [f]
          rw [h]
        have hle3 := Fintype.card_le_of_injective f hf_inj
        simp at hle3
      rcases hex with ⟨q, hq⟩
      have hcq := hcnt (Fin.cast hr4.symm q)
      have h0 : (if α 0 = Fin.cast hr4.symm q then 2 else 0) +
          (if α 1 = Fin.cast hr4.symm q then 1 else 0) +
          (if α 2 = Fin.cast hr4.symm q then 1 else 0) = 0 := by
        have hn : ∀ i : Fin 3, α i ≠ Fin.cast hr4.symm q := fun i h =>
          hq i (Fin.ext (by simpa [α4] using congrArg Fin.val h))
        simp [hn 0, hn 1, hn 2]
      have hpos := g.counts_pos (Fin.cast hr4.symm q)
      omega
    rcases (show g.numColors = 1 ∨ g.numColors = 2 ∨ g.numColors = 3 by omega) with hr1 | hr2 | hr3
    · right; right; right
      refine GroupedOutput.ext_of_eq hr1 fun q => ?_
      rw [show q = Fin.cast hr1.symm 0 from Fin.ext (by omega)]
      have hs : (∑ x : Fin 1, g.counts (Fin.cast hr1.symm x)) = 4 :=
        (Fintype.sum_equiv (Fin.castOrderIso hr1.symm).toEquiv _ _ fun _ => rfl).trans g.counts_sum
      rw [Fin.sum_univ_one] at hs
      exact hs
    · have hs : (∑ x : Fin 2, g.counts (Fin.cast hr2.symm x)) = 4 :=
        (Fintype.sum_equiv (Fin.castOrderIso hr2.symm).toEquiv _ _ fun _ => rfl).trans g.counts_sum
      rw [Fin.sum_univ_two] at hs
      have hge := g.counts_antitone (show Fin.cast hr2.symm 0 ≤ Fin.cast hr2.symm 1
        from Fin.mk_le_mk.mpr (by decide))
      have hp1 := g.counts_pos (Fin.cast hr2.symm 1)
      rcases (show g.counts (Fin.cast hr2.symm 0) = 3 ∨
          g.counts (Fin.cast hr2.symm 0) = 2 by omega) with hc3 | hc2
      · right; left
        refine GroupedOutput.ext_of_eq hr2 fun q => ?_
        have hq2 : (Fin.cast hr2 q).1 < 2 := (Fin.cast hr2 q).2
        rcases (show (Fin.cast hr2 q).1 = 0 ∨ (Fin.cast hr2 q).1 = 1 by omega) with h0 | h1
        · rw [show q = Fin.cast hr2.symm 0 from Fin.ext h0]; change _ = 3; omega
        · rw [show q = Fin.cast hr2.symm 1 from Fin.ext h1]; change _ = 1; omega
      · right; right; left
        refine GroupedOutput.ext_of_eq hr2 fun q => ?_
        have hq2 : (Fin.cast hr2 q).1 < 2 := (Fin.cast hr2 q).2
        rcases (show (Fin.cast hr2 q).1 = 0 ∨ (Fin.cast hr2 q).1 = 1 by omega) with h0 | h1
        · rw [show q = Fin.cast hr2.symm 0 from Fin.ext h0]; change _ = 2; omega
        · rw [show q = Fin.cast hr2.symm 1 from Fin.ext h1]; change _ = 2; omega
    · left
      have hs : (∑ x : Fin 3, g.counts (Fin.cast hr3.symm x)) = 4 :=
        (Fintype.sum_equiv (Fin.castOrderIso hr3.symm).toEquiv _ _ fun _ => rfl).trans g.counts_sum
      rw [Fin.sum_univ_three] at hs
      have h01 := g.counts_antitone (show Fin.cast hr3.symm 0 ≤ Fin.cast hr3.symm 1
        from Fin.mk_le_mk.mpr (by decide))
      have h12 := g.counts_antitone (show Fin.cast hr3.symm 1 ≤ Fin.cast hr3.symm 2
        from Fin.mk_le_mk.mpr (by decide))
      have hp2 := g.counts_pos (Fin.cast hr3.symm 2)
      refine GroupedOutput.ext_of_eq hr3 fun q => ?_
      have hq3 : (Fin.cast hr3 q).1 < 3 := (Fin.cast hr3 q).2
      rcases (show (Fin.cast hr3 q).1 = 0 ∨ (Fin.cast hr3 q).1 = 1 ∨
          (Fin.cast hr3 q).1 = 2 by omega) with h0 | h1 | h2
      · rw [show q = Fin.cast hr3.symm 0 from Fin.ext h0]; change _ = 2; omega
      · rw [show q = Fin.cast hr3.symm 1 from Fin.ext h1]; change _ = 1; omega
      · rw [show q = Fin.cast hr3.symm 2 from Fin.ext h2]; change _ = 1; omega
  have hneq22 : P22a ≠ P22b := fun h => by
    have hfx := congrArg (fun X : PartiallyLabelledDiagram 1 4 =>
      if h0 : 0 < X.groupedOutput.numColors then X.fixInOut ⟨0, h0⟩ else 0) h
    have h0a : 0 < P22a.groupedOutput.numColors := by decide
    have h0b : 0 < P22b.groupedOutput.numColors := by decide
    rw [dite_eq_left_of_eq_true (eq_true h0a), dite_eq_left_of_eq_true (eq_true h0b)] at hfx
    change P22a.fixInOut ⟨0, h0a⟩ = P22b.fixInOut ⟨0, h0b⟩ at hfx
    have hfx' : (1 : ℕ) = 0 := hfx
    omega
  rw [h211, h31, h22, h4, Finset.card_pair hneq22]
  exact ⟨rfl, rfl, rfl, rfl, hother⟩

private def insDescNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insDescNat x ys

private def sortDescNat (xs : List ℕ) : List ℕ :=
  xs.foldr insDescNat []

private theorem coe_insDescNat (x : ℕ) (acc : List ℕ) :
    (insDescNat x acc : Multiset ℕ) = x ::ₘ ↑acc := by
  induction acc with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [insDescNat]
    split_ifs
    · rfl
    · rw [← Multiset.cons_coe, ih, Multiset.cons_swap]
      rfl

private theorem coe_sortDescNat (xs : List ℕ) :
    (sortDescNat xs : Multiset ℕ) = ↑xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (insDescNat x (sortDescNat xs) : Multiset ℕ) = ↑(x :: xs)
    rw [coe_insDescNat, ih, ← Multiset.cons_coe]

private theorem mem_insDescNat {x z : ℕ} {acc : List ℕ}
    (hz : z ∈ insDescNat x acc) : z = x ∨ z ∈ acc := by
  induction acc with
  | nil => simpa [insDescNat] using hz
  | cons y ys ih =>
    dsimp only [insDescNat] at hz
    split_ifs at hz with hle
    · simp only [List.mem_cons] at hz ⊢
      tauto
    · simp only [List.mem_cons] at hz ⊢
      rcases hz with rfl | hmem
      · exact Or.inr (Or.inl rfl)
      · rcases ih hmem with rfl | hys
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hys)

private theorem pairwise_insDescNat (x : ℕ) {acc : List ℕ}
    (hacc : acc.Pairwise (· ≥ ·)) : (insDescNat x acc).Pairwise (· ≥ ·) := by
  induction acc with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hacc with ⟨hy, hys⟩
    dsimp only [insDescNat]
    split_ifs with hle
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hle
        · exact le_trans (hy z hmem) hle, hacc⟩
    · have hxy : y ≥ x := by omega
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases mem_insDescNat hz with rfl | hmem
        · exact hxy
        · exact hy z hmem, ih hys⟩

private theorem pairwise_sortDescNat (xs : List ℕ) :
    (sortDescNat xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact pairwise_insDescNat x ih

private def evalProcIex16Code (β : Fin 3 → Fin 2 ⊕ Fin 3) : ℕ × ℕ × List ℕ :=
  let w : Fin 3 → ℕ := ![2, 1, 1]
  let fx0 := (if β 0 = Sum.inl 0 then w 0 else 0) + (if β 1 = Sum.inl 0 then w 1 else 0) +
    (if β 2 = Sum.inl 0 then w 2 else 0)
  let fx1 := (if β 0 = Sum.inl 1 then w 0 else 0) + (if β 1 = Sum.inl 1 then w 1 else 0) +
    (if β 2 = Sum.inl 1 then w 2 else 0)
  let fr (c : Fin 3) := (if β 0 = Sum.inr c then w 0 else 0) +
    (if β 1 = Sum.inr c then w 1 else 0) + (if β 2 = Sum.inr c then w 2 else 0)
  (fx0, fx1, sortDescNat (([fr 0, fr 1, fr 2]).filter (· > 0)))

/-- **Appendix D Subprocedure II Example (`ProcIex16`, `L3415–3703`)**: for the partially labelled
`(4, 3)`-diagram `P` with grouped output `(2, 1)`, zero input wires on the two output-labelled
spiders, and unlabelled input-only wire multiset `{2, 1, 1}`, Subprocedure II produces `25 - 3 = 22`
distinct merged fully labelled diagrams. -/
theorem appD_procIex16 :
    let g21 : GroupedOutput 3 :=
      { numColors := 2
        counts := ![2, 1]
        counts_antitone := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        counts_pos := by intro a; fin_cases a <;> decide
        counts_sum := by decide }
    let P : PartiallyLabelledDiagram 4 3 :=
      { groupedOutput := g21
        fixInOut := ![0, 0]
        unlabelledIn := {2, 1, 1}
        sum_in := by decide }
    (subprocedureII P).card = 22 := by
  intro g21 P
  have hinL : P.unlabelledIn.sort (· ≥ ·) = [2, 1, 1] := by
    have hperm : List.Perm (P.unlabelledIn.sort (· ≥ ·)) [2, 1, 1] :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq P.unlabelledIn (· ≥ ·))
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ (· ≥ ·)) (by decide)
  have hlen : (P.unlabelledIn.sort (· ≥ ·)).length = 3 := by rw [hinL]; rfl
  let toTuple (F : FullyLabelledDiagram 4 3) : ℕ × ℕ × List ℕ :=
    (if h0 : 0 < F.groupedOutput.numColors then F.fixIn ⟨0, h0⟩ else 0,
     if h1 : 1 < F.groupedOutput.numColors then F.fixIn ⟨1, h1⟩ else 0,
     List.ofFn F.freeIn)
  have htoTuple_inj : Set.InjOn toTuple ↑(subprocedureII P) := by
    intro F₁ hF₁ F₂ hF₂ heq
    rw [Finset.mem_coe, subprocedureII_def, Finset.mem_image] at hF₁ hF₂
    rcases hF₁ with ⟨β₁, _, rfl⟩
    rcases hF₂ with ⟨β₂, _, rfl⟩
    have hg1 : (mergeInputAssignment P β₁).groupedOutput = g21 :=
      mergeInputAssignment_groupedOutput P β₁
    have hg2 : (mergeInputAssignment P β₂).groupedOutput = g21 :=
      mergeInputAssignment_groupedOutput P β₂
    have h01 : 0 < (mergeInputAssignment P β₁).groupedOutput.numColors := by rw [hg1]; decide
    have h11 : 1 < (mergeInputAssignment P β₁).groupedOutput.numColors := by rw [hg1]; decide
    have h02 : 0 < (mergeInputAssignment P β₂).groupedOutput.numColors := by rw [hg2]; decide
    have h12 : 1 < (mergeInputAssignment P β₂).groupedOutput.numColors := by rw [hg2]; decide
    have heq0 : (mergeInputAssignment P β₁).fixIn ⟨0, h01⟩ =
        (mergeInputAssignment P β₂).fixIn ⟨0, h02⟩ := by
      have ht := congrArg Prod.fst heq
      dsimp only [toTuple] at ht
      rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_left_of_eq_true (eq_true h02)] at ht
      exact ht
    have heq1 : (mergeInputAssignment P β₁).fixIn ⟨1, h11⟩ =
        (mergeInputAssignment P β₂).fixIn ⟨1, h12⟩ := by
      have ht := congrArg (fun x => x.2.1) heq
      dsimp only [toTuple] at ht
      rw [dite_eq_left_of_eq_true (eq_true h11), dite_eq_left_of_eq_true (eq_true h12)] at ht
      exact ht
    have heqL : List.ofFn (mergeInputAssignment P β₁).freeIn =
        List.ofFn (mergeInputAssignment P β₂).freeIn := congrArg (fun x => x.2.2) heq
    have hnf : (mergeInputAssignment P β₁).numFree = (mergeInputAssignment P β₂).numFree := by
      simpa using congrArg List.length heqL
    refine FullyLabelledDiagram.ext_of_eq (hg1.trans hg2.symm) (fun q => ?_) hnf (fun p => ?_)
    · have hqlt : q.1 < 2 := by
        have hlt := q.2
        have hnc : (mergeInputAssignment P β₁).groupedOutput.numColors = 2 :=
          congrArg GroupedOutput.numColors hg1
        omega
      rcases (show q.1 = 0 ∨ q.1 = 1 by omega) with hq0 | hq1
      · have hq_l : q = ⟨0, h01⟩ := Fin.ext hq0
        have hq_r : Fin.cast (congrArg GroupedOutput.numColors (hg1.trans hg2.symm)) q =
            ⟨0, h02⟩ := Fin.ext hq0
        rw [hq_r, hq_l]
        exact heq0
      · have hq_l : q = ⟨1, h11⟩ := Fin.ext hq1
        have hq_r : Fin.cast (congrArg GroupedOutput.numColors (hg1.trans hg2.symm)) q =
            ⟨1, h12⟩ := Fin.ext hq1
        rw [hq_r, hq_l]
        exact heq1
    · have hp := congrArg (fun xs : List ℕ => xs.getD p.1 0) heqL
      have h1 : (List.ofFn (mergeInputAssignment P β₁).freeIn).getD p.1 0 =
          (mergeInputAssignment P β₁).freeIn p := by
        simp [List.getD_eq_getElem?_getD, p.2]
      have h2 : (List.ofFn (mergeInputAssignment P β₂).freeIn).getD p.1 0 =
          (mergeInputAssignment P β₂).freeIn (Fin.cast hnf p) := by
        have hp2 : p.1 < (mergeInputAssignment P β₂).numFree := hnf ▸ p.2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hp2, ↓reduceDIte,
          Option.getD_some]
        rfl
      exact h1.symm.trans (hp.trans h2)
  have hmap_eq : (subprocedureII P).image toTuple = Finset.univ.image evalProcIex16Code := by
    rw [subprocedureII_def, Finset.image_image]
    let eDom : (Fin 3 → Fin 2 ⊕ Fin 3) ≃
        (Fin (P.unlabelledIn.sort (· ≥ ·)).length →
          Fin P.groupedOutput.numColors ⊕ Fin (P.unlabelledIn.sort (· ≥ ·)).length) :=
      Equiv.arrowCongr (Fin.castOrderIso hlen.symm).toEquiv
        (Equiv.sumCongr (Equiv.refl _) (Fin.castOrderIso hlen.symm).toEquiv)
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    have hpoint : ∀ β : Fin 3 → Fin 2 ⊕ Fin 3,
        toTuple (mergeInputAssignment P (eDom β)) = evalProcIex16Code β := fun β => by
      let F := mergeInputAssignment P (eDom β)
      have hgF : F.groupedOutput = g21 := mergeInputAssignment_groupedOutput P (eDom β)
      have h0F : 0 < F.groupedOutput.numColors := by rw [hgF]; decide
      have h1F : 1 < F.groupedOutput.numColors := by rw [hgF]; decide
      have hget : ∀ j : Fin (P.unlabelledIn.sort (· ≥ ·)).length,
          (P.unlabelledIn.sort (· ≥ ·))[j.1] = (![2, 1, 1] : Fin 3 → ℕ) (Fin.cast hlen j) := by
        intro j
        have hj : (P.unlabelledIn.sort (· ≥ ·))[j.1] =
            ([2, 1, 1] : List ℕ)[j.1]'(by simpa [hinL] using j.2) := by simp [hinL]
        rw [hj]
        rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 by have := j.2; omega) with h0 | h1 | h2
        · have hf0 : Fin.cast hlen j = 0 := Fin.ext h0; simp [h0, hf0]
        · have hf1 : Fin.cast hlen j = 1 := Fin.ext h1; simp [h1, hf1]
        · have hf2 : Fin.cast hlen j = 2 := Fin.ext h2; simp [h2, hf2]
      have hsum_in : ∀ (q : Fin 2 ⊕ Fin 3),
          (∑ j : Fin (P.unlabelledIn.sort (· ≥ ·)).length,
            if eDom β j = Sum.map id (Fin.cast hlen.symm) q
              then (P.unlabelledIn.sort (· ≥ ·))[j.1] else 0) =
            ∑ k : Fin 3, if β k = q then (![2, 1, 1] : Fin 3 → ℕ) k else 0 := by
        intro q
        refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun j => ?_
        rw [hget j]
        have hcond : (eDom β j = Sum.map id (Fin.cast hlen.symm) q) ↔
            (β (Fin.cast hlen j) = q) := by
          change Sum.map id (Fin.cast hlen.symm) (β (Fin.cast hlen j)) =
              Sum.map id (Fin.cast hlen.symm) q ↔ β (Fin.cast hlen j) = q
          cases β (Fin.cast hlen j) <;> cases q <;> simp [Fin.ext_iff]
        by_cases hc : eDom β j = Sum.map id (Fin.cast hlen.symm) q
        · simp [hc, hcond.mp hc]
        · simp [hc, mt hcond.mpr hc]
      have hfx0 : F.fixIn ⟨0, h0F⟩ = (evalProcIex16Code β).1 := by
        have h := mergeInputAssignment_fixIn P (eDom β) 0
        have hq : (⟨0, h0F⟩ : Fin F.groupedOutput.numColors) =
            Fin.cast (congrArg GroupedOutput.numColors
              (mergeInputAssignment_groupedOutput P (eDom β)).symm) 0 := Fin.ext rfl
        rw [hq, h, Finset.sum_filter]
        have hs := hsum_in (Sum.inl 0)
        rw [Fin.sum_univ_three] at hs
        have hfix0 : P.fixInOut 0 = 0 := rfl
        change P.fixInOut 0 +
            ∑ j, (if eDom β j = Sum.map id (Fin.cast hlen.symm) (Sum.inl 0)
              then (P.unlabelledIn.sort (· ≥ ·))[j.1] else 0) =
            ((if β 0 = Sum.inl 0 then 2 else 0) + (if β 1 = Sum.inl 0 then 1 else 0) +
              (if β 2 = Sum.inl 0 then 1 else 0))
        rw [hs, hfix0, zero_add]
        rfl
      have hfx1 : F.fixIn ⟨1, h1F⟩ = (evalProcIex16Code β).2.1 := by
        have h := mergeInputAssignment_fixIn P (eDom β) 1
        have hq : (⟨1, h1F⟩ : Fin F.groupedOutput.numColors) =
            Fin.cast (congrArg GroupedOutput.numColors
              (mergeInputAssignment_groupedOutput P (eDom β)).symm) 1 := Fin.ext rfl
        rw [hq, h, Finset.sum_filter]
        have hs := hsum_in (Sum.inl 1)
        rw [Fin.sum_univ_three] at hs
        have hfix1 : P.fixInOut 1 = 0 := rfl
        change P.fixInOut 1 +
            ∑ j, (if eDom β j = Sum.map id (Fin.cast hlen.symm) (Sum.inl 1)
              then (P.unlabelledIn.sort (· ≥ ·))[j.1] else 0) =
            ((if β 0 = Sum.inl 1 then 2 else 0) + (if β 1 = Sum.inl 1 then 1 else 0) +
              (if β 2 = Sum.inl 1 then 1 else 0))
        rw [hs, hfix1, zero_add]
        rfl
      have hfrL : List.ofFn F.freeIn = (evalProcIex16Code β).2.2 := by
        let fr3 (c : Fin 3) : ℕ :=
          (if β 0 = Sum.inr c then 2 else 0) + (if β 1 = Sum.inr c then 1 else 0) +
          (if β 2 = Sum.inr c then 1 else 0)
        let freeSum (c : Fin (P.unlabelledIn.sort (· ≥ ·)).length) : ℕ :=
          ∑ j ∈ Finset.univ.filter fun j => eDom β j = Sum.inr c,
            (P.unlabelledIn.sort (· ≥ ·))[j.1]
        have hfr_eq : ∀ c : Fin (P.unlabelledIn.sort (· ≥ ·)).length,
            freeSum c = fr3 (Fin.cast hlen c) := fun c => by
          dsimp only [freeSum]
          rw [Finset.sum_filter]
          have hs := hsum_in (Sum.inr (Fin.cast hlen c))
          rw [Fin.sum_univ_three] at hs
          simpa [Sum.map, Fin.ext_iff] using hs
        have hmult : (List.ofFn F.freeIn : Multiset ℕ) = ↑((evalProcIex16Code β).2.2) := by
          have h1 : List.ofFn F.freeIn =
              ((Finset.univ.filter fun c => 0 < freeSum c).sort (scoreGe freeSum)).map freeSum := by
            refine List.ext_getElem ?_ fun i hi1 _ => ?_
            · rw [List.length_ofFn, List.length_map]
              exact mergeInputAssignment_numFree P (eDom β)
            · rw [List.getElem_ofFn, List.getElem_map]
              have hiF : i < F.numFree := by simpa using hi1
              exact mergeInputAssignment_freeIn P (eDom β) ⟨i, hiF⟩
          have h2 : ((((Finset.univ.filter fun c => 0 < freeSum c).sort
                (scoreGe freeSum)).map freeSum : List ℕ) : Multiset ℕ) =
              ((Finset.univ.filter fun c => 0 < freeSum c).val.map freeSum) := by
            rw [← Multiset.map_coe, Finset.sort_eq]
          have hl2 : (Finset.univ : Finset (Fin 3)).val.map fr3 = ↑[fr3 0, fr3 1, fr3 2] := by
            have huniv : (Finset.univ : Finset (Fin 3)).val =
                (↑[(0 : Fin 3), 1, 2] : Multiset (Fin 3)) := by decide
            rw [huniv, Multiset.map_coe, List.map_cons, List.map_cons, List.map_singleton]
          have h3 : ((Finset.univ.filter fun c => 0 < freeSum c).val.map freeSum) =
              ((Finset.univ.filter fun c : Fin 3 => 0 < fr3 c).val.map fr3) := by
            have hl1 : (Finset.univ : Finset (Fin (P.unlabelledIn.sort (· ≥ ·)).length)).val.map
                freeSum = ↑(List.ofFn freeSum) := by
              rw [← Finset.sort_eq Finset.univ (· ≤ ·)]
              have hperm : List.Perm
                  ((Finset.univ : Finset (Fin (P.unlabelledIn.sort (· ≥ ·)).length)).sort (· ≤ ·))
                  (List.finRange _) :=
                (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange _)).mpr
                  fun x => by simp
              rw [Multiset.coe_eq_coe.mpr hperm, Multiset.map_coe, List.ofFn_eq_map]
            have hl3 : List.ofFn freeSum = [fr3 0, fr3 1, fr3 2] := by
              refine List.ext_getElem (by simp [hlen]) fun i hi1 _ => ?_
              simp only [List.getElem_ofFn, hfr_eq]
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 by simp [hlen] at hi1; omega) with
                rfl | rfl | rfl <;> rfl
            have hu : (Finset.univ : Finset (Fin (P.unlabelledIn.sort (· ≥ ·)).length)).val.map
                freeSum = (Finset.univ : Finset (Fin 3)).val.map fr3 := by rw [hl1, hl2, hl3]
            have hf_left : ((Finset.univ.filter fun c => 0 < freeSum c).val.map freeSum) =
                (Finset.univ.val.map freeSum).filter (0 < ·) := by
              rw [Finset.filter_val, Multiset.filter_map (0 < ·) freeSum]
              rfl
            have hf_right : ((Finset.univ.filter fun c : Fin 3 => 0 < fr3 c).val.map fr3) =
                (Finset.univ.val.map fr3).filter (0 < ·) := by
              rw [Finset.filter_val, Multiset.filter_map (0 < ·) fr3]
              rfl
            rw [hf_left, hf_right, hu]
          have h4 : ((Finset.univ.filter fun c : Fin 3 => 0 < fr3 c).val.map fr3) =
              ↑(([fr3 0, fr3 1, fr3 2]).filter (· > 0)) := by
            have hf_right : ((Finset.univ.filter fun c : Fin 3 => 0 < fr3 c).val.map fr3) =
                (Finset.univ.val.map fr3).filter (0 < ·) := by
              rw [Finset.filter_val, Multiset.filter_map (0 < ·) fr3]
              rfl
            rw [hf_right, hl2]
            rfl
          rw [h1, h2, h3, h4]
          exact (coe_sortDescNat _).symm
        have hpair1 : (List.ofFn F.freeIn).Pairwise (· ≥ ·) :=
          List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
            simpa using F.freeIn_antitone (Fin.mk_le_mk.mpr hij.le)
        have hpair2 : ((evalProcIex16Code β).2.2).Pairwise (· ≥ ·) := pairwise_sortDescNat _
        exact (Multiset.coe_eq_coe.mp hmult).eq_of_pairwise' hpair1 hpair2
      dsimp only [toTuple]
      rw [dite_eq_left_of_eq_true (eq_true h0F), dite_eq_left_of_eq_true (eq_true h1F),
        hfx0, hfx1, hfrL]
    exact ⟨fun ⟨β', hβ'⟩ => ⟨eDom.symm β', by
        rw [← hpoint (eDom.symm β'), eDom.apply_symm_apply, hβ']⟩,
      fun ⟨β, hβ⟩ => ⟨eDom β, (hpoint β).trans hβ⟩⟩
  have hcard_eval : (Finset.univ.image evalProcIex16Code).card = 22 := by
    let allCodes : List (ℕ × ℕ × List ℕ) :=
      [(4, 0, []), (3, 1, []), (2, 2, []), (1, 3, []), (0, 4, []),
       (3, 0, [1]), (2, 1, [1]), (1, 2, [1]), (0, 3, [1]),
       (2, 0, [2]), (1, 1, [2]), (0, 2, [2]),
       (2, 0, [1, 1]), (0, 2, [1, 1]),
       (1, 0, [3]), (0, 1, [3]),
       (1, 0, [2, 1]), (0, 1, [2, 1]),
       (0, 0, [4]), (0, 0, [3, 1]), (0, 0, [2, 2]), (0, 0, [2, 1, 1])]
    have hall_nodup : allCodes.Nodup := by decide
    have himg : (Finset.univ.image evalProcIex16Code) = allCodes.toFinset := by
      ext t
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨β, rfl⟩
        have hall_dec : ∀ v0 v1 v2 : Fin 2 ⊕ Fin 3, evalProcIex16Code ![v0, v1, v2] ∈ allCodes := by
          decide
        have hev : evalProcIex16Code β = evalProcIex16Code ![β 0, β 1, β 2] := by
          simp only [evalProcIex16Code, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
          rfl
        rw [hev]
        exact hall_dec (β 0) (β 1) (β 2)
      · intro ht
        simp only [allCodes, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨![Sum.inl 0, Sum.inl 0, Sum.inl 0], by decide⟩
        · exact ⟨![Sum.inl 0, Sum.inl 0, Sum.inl 1], by decide⟩
        · exact ⟨![Sum.inl 0, Sum.inl 1, Sum.inl 1], by decide⟩
        · exact ⟨![Sum.inl 1, Sum.inl 1, Sum.inl 0], by decide⟩
        · exact ⟨![Sum.inl 1, Sum.inl 1, Sum.inl 1], by decide⟩
        · exact ⟨![Sum.inl 0, Sum.inl 0, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inl 1, Sum.inl 0, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inl 1, Sum.inl 1, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inl 0, Sum.inr 0, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩
        · exact ⟨![Sum.inl 1, Sum.inr 0, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inl 0, Sum.inr 0, Sum.inr 1], by decide⟩
        · exact ⟨![Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inl 0, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inl 1, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inl 0, Sum.inr 1], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inr 0, Sum.inr 0], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inr 0, Sum.inr 1], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inr 1, Sum.inr 1], by decide⟩
        · exact ⟨![Sum.inr 0, Sum.inr 1, Sum.inr 2], by decide⟩
    rw [himg, List.toFinset_card_of_nodup hall_nodup]
    rfl
  rw [← Finset.card_image_of_injOn htoTuple_inj, hmap_eq, hcard_eval]

private theorem sym_ofFn_pair_pair_eq_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b d e : Fin n) :
    (Sym.ofFn ![i, i, j, j] : Sym (Fin n) 4) = Sym.ofFn ![a, b, d, e] ↔
      Multiset.count i ((Sym.ofFn ![a, b, d, e] : Sym (Fin n) 4) : Multiset (Fin n)) = 2 ∧
      Multiset.count j ((Sym.ofFn ![a, b, d, e] : Sym (Fin n) 4) : Multiset (Fin n)) = 2 := by
  classical
  constructor
  · intro h
    have hm := congrArg (fun s : Sym (Fin n) 4 => (s : Multiset (Fin n))) h
    refine ⟨?_, ?_⟩
    · rw [← hm, count_sym_ofFn_eq, Fin.sum_univ_four]
      simp [hij.symm]
    · rw [← hm, count_sym_ofFn_eq, Fin.sum_univ_four]
      simp [hij]
  · rintro ⟨hci, hcj⟩
    have hm_sub : (i ::ₘ i ::ₘ j ::ₘ j ::ₘ 0 : Multiset (Fin n)) ≤
        ((Sym.ofFn ![a, b, d, e] : Sym (Fin n) 4) : Multiset (Fin n)) := by
      rw [Multiset.le_iff_count]
      intro c
      have hcnt_lhs : Multiset.count c (i ::ₘ i ::ₘ j ::ₘ j ::ₘ 0 : Multiset (Fin n)) =
          (if c = i then 2 else 0) + (if c = j then 2 else 0) := by
        simp only [Multiset.count_cons, Multiset.count_zero]
        by_cases hi : c = i <;> by_cases hj : c = j
        · exfalso; exact hij (hi.symm.trans hj)
        · subst hi; simp [hij]
        · subst hj; simp [hij.symm]
        · simp [hi, hj]
      rw [hcnt_lhs]
      by_cases hi : c = i
      · subst hi; simp only [↓reduceIte, hij, hci]; decide
      · by_cases hj : c = j
        · subst hj; simp only [↓reduceIte, hij.symm, hcj]; decide
        · simp [hi, hj]
    have hm_eq := Multiset.eq_of_le_of_card_le hm_sub (by simp)
    apply Sym.coe_injective
    rw [← hm_eq, Sym.coe_ofFn]
    simp [List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe]

/-- **Appendix D `(3, 4)` Example (`\ref{subIII34ex}`, `ProcIex29`, `L3911–4104`)**: for the
`(3, 4)`-bipartition $\pi = \{[1, 2], [2, 2]\}$:
1. For every `2 ≤ n`, Subprocedure V splits the `(2, 2)` left grouped map label into `3` map
   labels (`i,i,j,j`, `i,j,i,j`, `i,j,j,i`), and `(mapLabelProcedure 2 π).card = 4`.
2. For `n = 1`, `(mapLabelProcedure 1 π).card = 1`.
3. For all `n` (including `n = 1`), $D_\pi(T)_{i,i,i,i} = T_{i,i,i}$.
4. For all `i ≠ j` and any tuple `I` equal to `![i,i,j,j]`, `![i,j,i,j]`, or `![i,j,j,i]`
   (equations `\ref{D5equ1}`–`\ref{D5equ3}`),
   $D_\pi(T)_I = T_{i,j,j} + T_{j,i,j} + T_{j,j,i} + T_{i,i,j} + T_{i,j,i} + T_{j,i,i}$. -/
theorem appD_subIII34ex (T : ∀ n : ℕ, ⨂[ℝ] _ : Fin 3, Fin n → ℝ)
    {n : ℕ} (i j : Fin n) :
    let π : Bipartition 3 4 :=
      { parts := {(1, 2), (2, 2)}
        parts_ne_zero := by simp
        sum_fst := by decide
        sum_snd := by decide }
    let g22 : GroupedOutput 4 :=
      { numColors := 2
        counts := ![2, 2]
        counts_antitone := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        counts_pos := by intro a; fin_cases a <;> decide
        counts_sum := by decide }
    (∀ m, 2 ≤ m → (subprocedureV (subprocedureIVGrouped π m g22)).card = 3) ∧
      (mapLabelProcedure 2 π).card = 4 ∧
      (mapLabelProcedure 1 π).card = 1 ∧
      evalMapLabels n 3 4 (mapLabelProcedure n π) (T n) ![i, i, i, i] =
        (TauCeti.tensorPowerBasis ℝ n 3).repr (T n) ![i, i, i] ∧
      (i ≠ j → ∀ I ∈ ([![i, i, j, j], ![i, j, i, j], ![i, j, j, i]] : List (Fin 4 → Fin n)),
        evalMapLabels n 3 4 (mapLabelProcedure n π) (T n) I =
          (TauCeti.tensorPowerBasis ℝ n 3).repr (T n) ![i, j, j] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr (T n) ![j, i, j] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr (T n) ![j, j, i] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr (T n) ![i, i, j] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr (T n) ![i, j, i] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr (T n) ![j, i, i]) := by
  classical
  intro π g22
  have hf : (List.ofFn (![(1, 2), (2, 2)] : Fin 2 → ℕ × ℕ) : Multiset (ℕ × ℕ)) = π.parts := by
    decide
  let g4 : GroupedOutput 4 :=
    { numColors := 1
      counts := ![4]
      counts_antitone := by intro a b _; fin_cases a; fin_cases b; exact le_rfl
      counts_pos := by intro a; fin_cases a; decide
      counts_sum := by decide }
  have hV_g22 : ∀ m : ℕ, (subprocedureV (subprocedureIVGrouped π m g22)).card = 3 := by
    intro m
    let L := subprocedureIVGrouped π m g22
    change (subprocedureV L).card = 3
    rw [subprocedureV_def]
    have hinj : Function.Injective (fun u : MatchingOutputWords L.groupedOutput =>
        (⟨L.groupedOutput, u.1, u.2, L.terms⟩ : MapLabel 3 4)) := by
      rintro ⟨u₁, h1⟩ ⟨u₂, h2⟩ hu
      cases hu
      rfl
    rw [Finset.card_image_of_injective _ hinj]
    have hcard_mw : Fintype.card (MatchingOutputWords L.groupedOutput) = 6 := by
      let S : Finset (Fin 4 → Fin 2) :=
        (Finset.univ : Finset (Fin 4 → Fin 2)).filter fun f =>
          (Finset.univ.filter fun i => f i = 0).card = 2
      let e : MatchingOutputWords L.groupedOutput ≃ S :=
        { toFun := fun u => ⟨fun i => Fin.cast rfl (u.1 i), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, u.2 ⟨0, Nat.zero_lt_two⟩⟩⟩
          invFun := fun f => ⟨fun i => Fin.cast rfl (f.1 i), fun q => by
            have hq2 := q.2
            change q.1 < 2 at hq2
            rcases (show q.1 = 0 ∨ q.1 = 1 by omega) with h0 | h1
            · rw [show q = ⟨0, Nat.zero_lt_two⟩ from Fin.ext h0]
              exact (Finset.mem_filter.mp f.2).2
            · rw [show q = ⟨1, Nat.one_lt_two⟩ from Fin.ext h1]
              have hdisj : Disjoint (Finset.univ.filter fun i => f.1 i = 0)
                  (Finset.univ.filter fun i => f.1 i = 1) :=
                Finset.disjoint_filter.mpr fun i _ h0' h1' => by rw [h0'] at h1'; cases h1'
              have hun : (Finset.univ.filter fun i => f.1 i = 0) ∪
                  (Finset.univ.filter fun i => f.1 i = 1) = Finset.univ := by
                ext i
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                have hi := (f.1 i).2
                rcases (show (f.1 i).1 = 0 ∨ (f.1 i).1 = 1 by omega) with h0' | h1'
                · exact Or.inl (Fin.ext h0')
                · exact Or.inr (Fin.ext h1')
              have hsum := congrArg Finset.card hun
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_fin] at hsum
              have hf0 := (Finset.mem_filter.mp f.2).2
              change (Finset.univ.filter fun i => f.1 i = 1).card = 2
              omega⟩
          left_inv := fun u => Subtype.ext rfl
          right_inv := fun f => Subtype.ext rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
      decide
    have hcard_G : Fintype.card (outSymmetries L.groupedOutput) = 2 := by
      let toP : outSymmetries L.groupedOutput → Equiv.Perm (Fin 2) := fun σ => σ.1
      have htoP_inj : Function.Injective toP := fun σ₁ σ₂ h => Subtype.ext h
      have hsurj : Function.Surjective toP := fun σ => ⟨⟨σ, funext fun q => by
        change L.groupedOutput.counts (σ q) = L.groupedOutput.counts q
        have hσq : (σ q).1 = 0 ∨ (σ q).1 = 1 := by
          have := (σ q).2; change (σ q).1 < 2 at this; omega
        have hq : q.1 = 0 ∨ q.1 = 1 := by
          have := q.2; change q.1 < 2 at this; omega
        rcases hσq with h0 | h1 <;> rcases hq with q0 | q1
        · rw [show σ q = ⟨0, Nat.zero_lt_two⟩ from Fin.ext h0,
            show q = ⟨0, Nat.zero_lt_two⟩ from Fin.ext q0]
          rfl
        · rw [show σ q = ⟨0, Nat.zero_lt_two⟩ from Fin.ext h0,
            show q = ⟨1, Nat.one_lt_two⟩ from Fin.ext q1]; rfl
        · rw [show σ q = ⟨1, Nat.one_lt_two⟩ from Fin.ext h1,
            show q = ⟨0, Nat.zero_lt_two⟩ from Fin.ext q0]; rfl
        · rw [show σ q = ⟨1, Nat.one_lt_two⟩ from Fin.ext h1,
            show q = ⟨1, Nat.one_lt_two⟩ from Fin.ext q1]
          rfl⟩, rfl⟩
      exact (Fintype.card_of_bijective ⟨htoP_inj, hsurj⟩).trans (by decide)
    have hfree : ∀ (σ : outSymmetries L.groupedOutput) (u : MatchingOutputWords L.groupedOutput),
        let : MulAction (outSymmetries L.groupedOutput) (MatchingOutputWords L.groupedOutput) :=
          instMulActionOutSym L.groupedOutput
        σ • u = u → σ = 1 :=
      fun σ u h => outSym_acts_freely L.groupedOutput σ u h
    let : MulAction (outSymmetries L.groupedOutput) (MatchingOutputWords L.groupedOutput) :=
      instMulActionOutSym L.groupedOutput
    have hmul : (orbitReps (G := outSymmetries L.groupedOutput)
        (X := MatchingOutputWords L.groupedOutput)).card *
        Fintype.card (outSymmetries L.groupedOutput) =
        Fintype.card (MatchingOutputWords L.groupedOutput) := by
      have hsum_orb : (∑ u ∈ orbitReps (G := outSymmetries L.groupedOutput)
          (X := MatchingOutputWords L.groupedOutput),
          (MulAction.orbit (outSymmetries L.groupedOutput) u).toFinset.card) =
          Fintype.card (MatchingOutputWords L.groupedOutput) := by
        have hdisj : Set.PairwiseDisjoint (↑(orbitReps (G := outSymmetries L.groupedOutput)
            (X := MatchingOutputWords L.groupedOutput)) : Set (MatchingOutputWords L.groupedOutput))
            (fun u => (MulAction.orbit (outSymmetries L.groupedOutput) u).toFinset) := by
          intro u₁ hu₁ u₂ hu₂ hne
          rw [Finset.mem_coe] at hu₁ hu₂
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rw [Set.mem_toFinset] at hw1 hw2
          have horb := (MulAction.orbit_eq_iff.mpr hw1).symm.trans (MulAction.orbit_eq_iff.mpr hw2)
          rw [MulAction.orbit_eq_iff] at horb
          rcases horb with ⟨σ, hσ⟩
          exact hne (orbitReps_unique_of_orbit hu₁ hu₂ ⟨σ⁻¹, by rw [← hσ, inv_smul_smul]⟩)
        have hunion : ((orbitReps (G := outSymmetries L.groupedOutput)
            (X := MatchingOutputWords L.groupedOutput)).biUnion fun u =>
              (MulAction.orbit (outSymmetries L.groupedOutput) u).toFinset) = Finset.univ := by
          ext w
          simp only [Finset.mem_biUnion, Set.mem_toFinset, Finset.mem_univ, iff_true]
          rcases exists_orbitRep_of_free (G := outSymmetries L.groupedOutput) w with
            ⟨u, hu_orb, σ, hσ⟩
          exact ⟨u, hu_orb, ⟨σ, hσ⟩⟩
        rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
      have hcard_orb : ∀ u : MatchingOutputWords L.groupedOutput,
          (MulAction.orbit (outSymmetries L.groupedOutput) u).toFinset.card =
          Fintype.card (outSymmetries L.groupedOutput) := fun u => by
        rw [Set.toFinset_card]
        let f_orb : outSymmetries L.groupedOutput →
            MulAction.orbit (outSymmetries L.groupedOutput) u :=
          fun σ => ⟨σ • u, MulAction.mem_orbit u σ⟩
        have hbij : Function.Bijective f_orb := by
          refine ⟨fun σ₁ σ₂ h => ?_, fun ⟨w, hw⟩ => ?_⟩
          · have h12 : σ₁ • u = σ₂ • u := congrArg Subtype.val h
            have heq1 : (σ₂⁻¹ * σ₁) • u = u := by
              rw [mul_smul, h12, inv_smul_smul]
            have hinv := hfree (σ₂⁻¹ * σ₁) u heq1
            exact (eq_of_inv_mul_eq_one hinv).symm
          · rcases MulAction.mem_orbit_iff.mp hw with ⟨σ, rfl⟩
            exact ⟨σ, rfl⟩
        exact (Fintype.card_of_bijective hbij).symm
      rw [← hsum_orb, Finset.sum_congr rfl fun u _ => hcard_orb u, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hcard_G, hcard_mw] at hmul
    omega
  have hV_g4 : ∀ m : ℕ, (subprocedureV (subprocedureIVGrouped π m g4)).card = 1 := by
    intro m
    let L := subprocedureIVGrouped π m g4
    change (subprocedureV L).card = 1
    rw [subprocedureV_def]
    have hinj : Function.Injective (fun u : MatchingOutputWords L.groupedOutput =>
        (⟨L.groupedOutput, u.1, u.2, L.terms⟩ : MapLabel 3 4)) := by
      rintro ⟨u₁, h1⟩ ⟨u₂, h2⟩ hu
      cases hu
      rfl
    rw [Finset.card_image_of_injective _ hinj]
    let : MulAction (outSymmetries L.groupedOutput) (MatchingOutputWords L.groupedOutput) :=
      instMulActionOutSym L.groupedOutput
    have huniq : ∀ u₁ u₂ : MatchingOutputWords L.groupedOutput, u₁ = u₂ := fun u₁ u₂ =>
      Subtype.ext (funext fun x => Fin.ext (by
        have h1 : (u₁.1 x).1 < L.groupedOutput.numColors := (u₁.1 x).2
        have h2 : (u₂.1 x).1 < L.groupedOutput.numColors := (u₂.1 x).2
        have hnc : L.groupedOutput.numColors = 1 := rfl
        omega))
    have hinh : MatchingOutputWords L.groupedOutput :=
      ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun q => by
        have hlt : q.1 < L.groupedOutput.numColors := q.2
        have hnc : L.groupedOutput.numColors = 1 := rfl
        have hq0 : q = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hq0]
        change (Finset.univ.filter fun _ : Fin 4 =>
          (⟨0, Nat.zero_lt_one⟩ : Fin 1) = ⟨0, Nat.zero_lt_one⟩).card = 4
        simp⟩
    have hne : (orbitReps (G := outSymmetries L.groupedOutput)
        (X := MatchingOutputWords L.groupedOutput)).Nonempty := by
      rcases exists_orbitRep_of_free (G := outSymmetries L.groupedOutput) hinh with ⟨u₀, hu₀, _⟩
      exact ⟨u₀, hu₀⟩
    exact Finset.card_eq_one.mpr ⟨hne.choose, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hne.choose_spec, fun u _ => huniq u hne.choose⟩⟩
  have hF_coarsen : ∀ F : FullyLabelledDiagram 3 4, π ≤ F.toBipartition →
      F.groupedOutput = g22 ∨ F.groupedOutput = g4 := by
    intro F hle
    have hcard_le : F.numSpiders ≤ 2 := by
      rw [← F.card_parts_toBipartition]
      exact (Bipartition.card_le_of_refines hle).trans (by decide)
    have hr_pos : 0 < F.groupedOutput.numColors := by
      by_contra h0
      have hr0 : F.groupedOutput.numColors = 0 := by omega
      have hs := F.groupedOutput.counts_sum
      have hs0 : ∑ q : Fin F.groupedOutput.numColors, F.groupedOutput.counts q = 0 :=
        Finset.sum_eq_zero fun q _ => (Fin.cast hr0 q).elim0
      omega
    have hr_le2 : F.groupedOutput.numColors ≤ 2 := by
      have := F.numSpiders_def
      omega
    rcases (show F.groupedOutput.numColors = 1 ∨ F.groupedOutput.numColors = 2 by omega)
      with hr1 | hr2
    · right
      refine GroupedOutput.ext_of_eq hr1 fun q => ?_
      rw [show q = Fin.cast hr1.symm 0 from Fin.ext (by omega)]
      have hs : (∑ x : Fin 1, F.groupedOutput.counts (Fin.cast hr1.symm x)) = 4 :=
        (Fintype.sum_equiv (Fin.castOrderIso hr1.symm).toEquiv _ _ fun _ => rfl).trans
          F.groupedOutput.counts_sum
      rw [Fin.sum_univ_one] at hs
      exact hs
    · left
      have hf0 : F.numFree = 0 := by have := F.numSpiders_def; omega
      have hcard_eq : F.toBipartition.parts.card = 2 := by
        rw [F.card_parts_toBipartition, F.numSpiders_def, hr2, hf0]
      have hparts_eq : F.toBipartition = π := by
        rcases hle with ⟨G, hGne, hGsum, hGmap⟩
        have hGcard : G.card = 2 := by
          have hc := congrArg Multiset.card hGmap
          rw [Multiset.card_map, hcard_eq] at hc
          exact hc
        have hsum_cards : (G.map Multiset.card).sum = 2 := by
          have h1 : π.parts.card = 2 := by decide
          rw [← h1, ← hGsum]
          clear * -
          induction G using Multiset.induction_on with
          | empty => simp
          | cons g G ih => simp [ih]
        have hall1 : ∀ g ∈ G, g.card = 1 := by
          have hGpos : 0 < G.card := by omega
          rcases Multiset.card_pos_iff_exists_mem.mp hGpos with ⟨g₁, hg₁⟩
          rcases Multiset.exists_cons_of_mem hg₁ with ⟨G', rfl⟩
          rw [Multiset.card_cons, Nat.add_right_cancel_iff] at hGcard
          rcases Multiset.card_eq_one.mp hGcard with ⟨g₂, rfl⟩
          simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
            Multiset.sum_singleton] at hsum_cards
          have hp1 : 0 < g₁.card := Multiset.card_pos.mpr (hGne g₁ (Multiset.mem_cons_self _ _))
          have hp2 : 0 < g₂.card := Multiset.card_pos.mpr (hGne g₂
            (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))
          intro g hg
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at hg
          rcases hg with rfl | rfl <;> omega
        have hid : G.map Multiset.sum = G.sum := by
          have : ∀ H : Multiset (Multiset (ℕ × ℕ)), (∀ g ∈ H, g.card = 1) →
              H.map Multiset.sum = H.sum := by
            intro H hH
            induction H using Multiset.induction_on with
            | empty => simp
            | cons g H ih =>
              obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp (hH g (Multiset.mem_cons_self _ _))
              simp [ih fun g' hg' => hH g' (Multiset.mem_cons_of_mem hg')]
          exact this G hall1
        exact Bipartition.ext (hGmap.symm.trans (hid.trans hGsum))
      have hsnd : F.toBipartition.parts.map Prod.snd = {2, 2} := by
        rw [hparts_eq]
        decide
      rw [FullyLabelledDiagram.toBipartition_parts, Multiset.map_add, Multiset.map_map,
        Multiset.map_map] at hsnd
      have hfree_empty : ((Finset.univ : Finset (Fin F.numFree)).val.map
          (Prod.snd ∘ fun p => (F.freeIn p, 0))) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro y hy
        rcases Multiset.mem_map.mp hy with ⟨p, _, _⟩
        exact (Fin.cast hf0 p).elim0
      rw [hfree_empty, add_zero] at hsnd
      have hcnt_mem : ∀ q : Fin F.groupedOutput.numColors, F.groupedOutput.counts q = 2 := by
        intro q
        have hm : F.groupedOutput.counts q ∈ ({2, 2} : Multiset ℕ) := by
          rw [← hsnd]
          exact Multiset.mem_map_of_mem (Prod.snd ∘ fun q => (F.fixIn q, F.groupedOutput.counts q))
            (Finset.mem_val.mpr (Finset.mem_univ q))
        simpa using hm
      exact GroupedOutput.ext_of_eq hr2 fun q => by
        rw [hcnt_mem q]
        rcases (show (Fin.cast hr2 q).1 = 0 ∨ (Fin.cast hr2 q).1 = 1 by
            have := (Fin.cast hr2 q).2; omega) with h0 | h1
        · rw [show Fin.cast hr2 q = 0 from Fin.ext h0]; rfl
        · rw [show Fin.cast hr2 q = 1 from Fin.ext h1]; rfl
  let F4 : FullyLabelledDiagram 3 4 :=
    { groupedOutput := g4, fixIn := ![3], numFree := 0, freeIn := ![]
      freeIn_antitone := fun a => a.elim0, freeIn_pos := fun a => a.elim0, sum_in := by decide }
  have hF4_mem : F4 ∈ subprocedureIIForGrouped π g4 := by
    refine (mem_subprocedureIIForGrouped_iff π g4 F4).mpr ⟨rfl, {π.parts}, fun g hg => ?_,
      by simp, ?_⟩
    · rw [Multiset.mem_singleton] at hg; subst hg; decide
    · simp only [Multiset.map_singleton, FullyLabelledDiagram.toBipartition_parts]; decide
  let F22 : FullyLabelledDiagram 3 4 :=
    { groupedOutput := g22, fixIn := ![1, 2], numFree := 0, freeIn := ![]
      freeIn_antitone := fun a => a.elim0, freeIn_pos := fun a => a.elim0, sum_in := by decide }
  have hF22_mem : F22 ∈ subprocedureIIForGrouped π g22 := by
    refine (mem_subprocedureIIForGrouped_iff π g22 F22).mpr ⟨rfl, ?_⟩
    have heq : F22.toBipartition = π := Bipartition.ext (by
      rw [FullyLabelledDiagram.toBipartition_parts]; decide)
    rw [heq]
  have hcard1 : (mapLabelProcedure 1 π).card = 1 := by
    have hfilt1 : ((Finset.univ : Finset (GroupedOutput 4)).filter fun g =>
        ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ 1).Nonempty) = {g4} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨F, hF⟩
        rcases Finset.mem_filter.mp hF with ⟨hFg, hle1⟩
        rcases (mem_subprocedureIIForGrouped_iff π g F).mp hFg with ⟨rfl, hcoars⟩
        rcases hF_coarsen F hcoars with hg22 | hg4
        · exfalso
          have hr : F.groupedOutput.numColors = 2 := congrArg GroupedOutput.numColors hg22
          have := F.numSpiders_def
          omega
        · exact hg4
      · rintro rfl
        exact ⟨F4, Finset.mem_filter.mpr ⟨hF4_mem, by decide⟩⟩
    rw [mapLabelProcedure_def, hfilt1, Finset.singleton_biUnion, hV_g4 1]
  have hcard2 : (mapLabelProcedure 2 π).card = 4 := by
    have hfilt2 : ((Finset.univ : Finset (GroupedOutput 4)).filter fun g =>
        ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ 2).Nonempty) =
        {g22, g4} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨F, hF⟩
        rcases Finset.mem_filter.mp hF with ⟨hFg, _⟩
        rcases (mem_subprocedureIIForGrouped_iff π g F).mp hFg with ⟨rfl, hcoars⟩
        exact hF_coarsen F hcoars
      · rintro (rfl | rfl)
        · exact ⟨F22, Finset.mem_filter.mpr ⟨hF22_mem, by decide⟩⟩
        · exact ⟨F4, Finset.mem_filter.mpr ⟨hF4_mem, by decide⟩⟩
    have hg_ne : g22 ≠ g4 := fun h => by
      have := congrArg GroupedOutput.numColors h; simp [g22, g4] at this
    have hdisj : Disjoint (subprocedureV (subprocedureIVGrouped π 2 g22))
        (subprocedureV (subprocedureIVGrouped π 2 g4)) :=
      Finset.disjoint_left.mpr fun M h1 h2 => by
        simp only [subprocedureV_def, Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, hM⟩
        exact hg_ne (congrArg MapLabel.groupedOutput hM.symm)
    rw [mapLabelProcedure_def, hfilt2, Finset.biUnion_insert, Finset.singleton_biUnion,
      Finset.card_union_of_disjoint hdisj, hV_g22 2, hV_g4 2]
  refine ⟨fun m _ => hV_g22 m, hcard2, hcard1, ?_, fun hij I hI => ?_⟩
  · rw [mapLabelProcedure_elem_correct n 3 4 π (T n) ![i, i, i, i]]
    change (TauCeti.tensorPowerBasis ℝ n 4).repr
      (unrollLinearMap n 3 4 (diagramElemHom n 3 4 π).toLinearMap (T n)) ![i, i, i, i] = _
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun J : Fin 3 → Fin n =>
        π ≤ orbitBipartition (Sym.ofFn ![i, i, i, i], Sym.ofFn J)) = {![i, i, i]} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        ← mem_range_propagateDiagramPair_iff _ hf, Set.mem_range]
      constructor
      · rintro ⟨v, hv⟩
        have hvi : v 0 = i ∧ v 1 = i := by
          have hc := count_fst_eq_of_propagateDiagramPair hv i
          rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_four] at hc
          change (if v 0 = i then 2 else 0) + (if v 1 = i then 2 else 0) =
            (if i = i then 1 else 0) + (if i = i then 1 else 0) +
            (if i = i then 1 else 0) + (if i = i then 1 else 0) at hc
          split_ifs at hc <;> omega
        have hJ : Sym.ofFn J = Sym.ofFn ![i, i, i] := by
          apply Sym.coe_injective
          ext d
          have hc := count_snd_eq_of_propagateDiagramPair hv d
          rw [← hc, count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
          change (if v 0 = d then 1 else 0) + (if v 1 = d then 2 else 0) =
            (if i = d then 1 else 0) + (if i = d then 1 else 0) + (if i = d then 1 else 0)
          rw [hvi.1, hvi.2]
          split_ifs <;> omega
        have hmem : ∀ idx : Fin 3, J idx = i := fun idx => by
          have hm : J idx ∈ (Sym.ofFn ![i, i, i]).1 := by
            rw [← hJ, Sym.val_eq_coe, Sym.coe_ofFn]
            exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨idx, rfl⟩)
          rw [Sym.val_eq_coe, Sym.coe_ofFn] at hm
          simpa using Multiset.mem_coe.mp hm
        funext x; fin_cases x <;> simp [hmem]
      · rintro rfl
        refine ⟨![i, i],
          propagateDiagramPair_eq_of_count _ hf ![i, i] _ _ (fun d => ?_) (fun d => ?_)⟩
        · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_four]
          change (if i = d then 2 else 0) + (if i = d then 2 else 0) =
            (if i = d then 1 else 0) + (if i = d then 1 else 0) +
            (if i = d then 1 else 0) + (if i = d then 1 else 0)
          split_ifs <;> omega
        · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
          change (if i = d then 1 else 0) + (if i = d then 2 else 0) =
            (if i = d then 1 else 0) + (if i = d then 1 else 0) + (if i = d then 1 else 0)
          split_ifs <;> omega
    rw [hfilt, Finset.sum_singleton]
  · have hSymI : (Sym.ofFn ![i, i, j, j] : Sym (Fin n) 4) = Sym.ofFn I := by
      have hI4 : I = ![I 0, I 1, I 2, I 3] := funext fun x => by fin_cases x <;> rfl
      rw [hI4, sym_ofFn_pair_pair_eq_iff hij]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl | rfl
      all_goals
        refine ⟨?_, ?_⟩
        · rw [count_sym_ofFn_eq, Fin.sum_univ_four]
          simp [hij.symm]
        · rw [count_sym_ofFn_eq, Fin.sum_univ_four]
          simp [hij]
    rw [mapLabelProcedure_elem_correct n 3 4 π (T n) I]
    change (TauCeti.tensorPowerBasis ℝ n 4).repr
      (unrollLinearMap n 3 4 (diagramElemHom n 3 4 π).toLinearMap (T n)) I = _
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, ← hSymI]
    let S6 : Finset (Fin 3 → Fin n) :=
      {![i, j, j], ![j, i, j], ![j, j, i], ![i, i, j], ![i, j, i], ![j, i, i]}
    have hfilt : (Finset.univ.filter fun J : Fin 3 → Fin n =>
        π ≤ orbitBipartition (Sym.ofFn ![i, i, j, j], Sym.ofFn J)) = S6 := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ← mem_range_propagateDiagramPair_iff _ hf, Set.mem_range]
      constructor
      · rintro ⟨v, hv⟩
        have hv_cnt_i := count_fst_eq_of_propagateDiagramPair hv i
        have hv_cnt_j := count_fst_eq_of_propagateDiagramPair hv j
        rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_four] at hv_cnt_i hv_cnt_j
        change (if v 0 = i then 2 else 0) + (if v 1 = i then 2 else 0) =
          (if i = i then 1 else 0) + (if i = i then 1 else 0) +
          (if j = i then 1 else 0) + (if j = i then 1 else 0) at hv_cnt_i
        change (if v 0 = j then 2 else 0) + (if v 1 = j then 2 else 0) =
          (if i = j then 1 else 0) + (if i = j then 1 else 0) +
          (if j = j then 1 else 0) + (if j = j then 1 else 0) at hv_cnt_j
        simp only [↓reduceIte, hij, hij.symm] at hv_cnt_i hv_cnt_j
        have hv01 : (v 0 = i ∧ v 1 = j) ∨ (v 0 = j ∧ v 1 = i) := by
          by_cases h0i : v 0 = i
          · left; refine ⟨h0i, ?_⟩
            by_contra h1j
            have h0j : v 0 ≠ j := h0i ▸ hij
            split_ifs at hv_cnt_i hv_cnt_j <;> omega
          · right
            have h1i : v 1 = i := by split_ifs at hv_cnt_i <;> omega
            have h1j : v 1 ≠ j := h1i ▸ hij
            have h0j : v 0 = j := by split_ifs at hv_cnt_j <;> omega
            exact ⟨h0j, h1i⟩
        have hJ3 : (Sym.ofFn ![v 1, v 1, v 0] : Sym (Fin n) 3) = Sym.ofFn ![J 0, J 1, J 2] := by
          apply Sym.coe_injective
          ext d
          have hc0 := count_snd_eq_of_propagateDiagramPair hv d
          rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three] at hc0
          change (if v 0 = d then 1 else 0) + (if v 1 = d then 2 else 0) =
            (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
              (if J 2 = d then 1 else 0) at hc0
          rw [count_sym_ofFn_eq, Fin.sum_univ_three, count_sym_ofFn_eq, Fin.sum_univ_three]
          change (if v 1 = d then 1 else 0) + (if v 1 = d then 1 else 0) +
              (if v 0 = d then 1 else 0) =
            (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
              (if J 2 = d then 1 else 0)
          split_ifs at hc0 ⊢ <;> omega
        have hJ_eq : J = ![J 0, J 1, J 2] := funext fun x => by fin_cases x <;> rfl
        rcases hv01 with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
        · rw [hv0, hv1, sym_ofFn_triple_eq_iff] at hJ3
          rw [hJ_eq]
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hJ3 ⊢
          rcases hJ3 with h1 | h2 | h3
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inl h2)
          · exact Or.inl h3
        · rw [hv0, hv1, sym_ofFn_triple_eq_iff] at hJ3
          rw [hJ_eq]
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hJ3 ⊢
          rcases hJ3 with h1 | h2 | h3
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
      · intro hJ
        have hpair : ∀ (x y : Fin n) (a b d : Fin n),
            (Sym.ofFn ![y, y, x] : Sym (Fin n) 3) = Sym.ofFn ![a, b, d] →
            ({x, y} : Finset (Fin n)) = {i, j} →
            x ≠ y →
            ∃ v : Fin 2 → Fin n,
              propagateDiagramPair ![(1, 2), (2, 2)] hf v =
                (Sym.ofFn ![i, i, j, j], Sym.ofFn ![a, b, d]) := by
          intro x y a b d h3 hset hxy
          refine ⟨![x, y],
            propagateDiagramPair_eq_of_count _ hf ![x, y] _ _ (fun c => ?_) (fun c => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            change (if x = c then 2 else 0) + (if y = c then 2 else 0) =
              (if i = c then 1 else 0) + (if i = c then 1 else 0) +
              (if j = c then 1 else 0) + (if j = c then 1 else 0)
            have hx_mem : x ∈ ({i, j} : Finset (Fin n)) := by
              rw [← hset]; exact Finset.mem_insert_self x {y}
            have hy_mem : y ∈ ({i, j} : Finset (Fin n)) := by
              rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
            rcases hx_mem with rfl | rfl <;> rcases hy_mem with hye | hye
            · exact absurd hye.symm hxy
            · rw [hye]; split_ifs <;> omega
            · rw [hye]; split_ifs <;> omega
            · exact absurd hye.symm hxy
          · have hc3 := congrArg
              (fun s : Sym (Fin n) 3 => Multiset.count c (s : Multiset (Fin n))) h3
            rw [count_sym_ofFn_eq, count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_three]
              at hc3
            rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
            change (if x = c then 1 else 0) + (if y = c then 2 else 0) =
              (if a = c then 1 else 0) + (if b = c then 1 else 0) + (if d = c then 1 else 0)
            change (if y = c then 1 else 0) + (if y = c then 1 else 0) +
                (if x = c then 1 else 0) =
              (if a = c then 1 else 0) + (if b = c then 1 else 0) +
                (if d = c then 1 else 0) at hc3
            split_ifs at hc3 ⊢ <;> omega
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpair i j i j j (sym_ofFn_triple_eq_iff j i i j j |>.mpr (by simp)) rfl hij
        · exact hpair i j j i j (sym_ofFn_triple_eq_iff j i j i j |>.mpr (by simp)) rfl hij
        · exact hpair i j j j i (sym_ofFn_triple_eq_iff j i j j i |>.mpr (by simp)) rfl hij
        · exact hpair j i i i j (sym_ofFn_triple_eq_iff i j i i j |>.mpr (by simp))
            (Finset.pair_comm j i) hij.symm
        · exact hpair j i i j i (sym_ofFn_triple_eq_iff i j i j i |>.mpr (by simp))
            (Finset.pair_comm j i) hij.symm
        · exact hpair j i j i i (sym_ofFn_triple_eq_iff i j j i i |>.mpr (by simp))
            (Finset.pair_comm j i) hij.symm
    rw [hfilt]
    have hd1 : ![i, j, j] ∉ ({![j, i, j], ![j, j, i], ![i, i, j], ![i, j, i], ![j, i, i]} :
        Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hij (congrFun h 0), fun h => hij (congrFun h 0),
        fun h => hij (congrFun h 1).symm, fun h => hij (congrFun h 2).symm,
        fun h => hij (congrFun h 0)⟩
    have hd2 : ![j, i, j] ∉ ({![j, j, i], ![i, i, j], ![i, j, i], ![j, i, i]} :
        Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hij (congrFun h 1), fun h => hij (congrFun h 0).symm,
        fun h => hij (congrFun h 0).symm, fun h => hij (congrFun h 2).symm⟩
    have hd3 : ![j, j, i] ∉ ({![i, i, j], ![i, j, i], ![j, i, i]} :
        Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hij (congrFun h 0).symm, fun h => hij (congrFun h 0).symm,
        fun h => hij (congrFun h 1).symm⟩
    have hd4 : ![i, i, j] ∉ ({![i, j, i], ![j, i, i]} : Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hij (congrFun h 1), fun h => hij (congrFun h 0)⟩
    have hd5 : ![i, j, i] ∉ ({![j, i, i]} : Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_singleton]; exact fun h => hij (congrFun h 0)
    dsimp only [S6]
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_insert hd4, Finset.sum_insert hd5, Finset.sum_singleton]
    ring

end Papers.arxiv_2503_11276
