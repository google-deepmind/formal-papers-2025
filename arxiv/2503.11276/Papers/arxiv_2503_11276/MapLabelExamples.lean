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
public import Papers.arxiv_2503_11276.Examples
public import Papers.arxiv_2503_11276.MapLabelCorrectness
public import Papers.arxiv_2503_11276.MapLabels
public import Papers.arxiv_2503_11276.OrbitBasis
public import Papers.arxiv_2503_11276.Unrolling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Map-Label Examples (Section 7 and Appendix D)

This module formalizes the closed-form transformation map label calculations from Section 7
(`mainexmaplabels`) and Appendix D (`mainexmaplabelscalcs`, `subIII32ex`, and `ProcIex23`) of
`arXiv:2503.11276` (`v1`) under standard Lean axioms (see `SubprocedureExamples.lean` for
`ProcIex1`, `ProcIex16`, and `subIII34ex`), verifying:

- **Section 7 & Appendix D (`\ref{mainexmaplabels}`,
  `\ref{tensormaplabelex1}`–`\ref{tensormaplabelex4}`)**:
  for all $n$ above each diagram's block count, $D_{\pi_1}(T)_i = T_{i,i}$,
  $D_{\pi_2}(T)_i = \sum_j T_{j,j}$, $D_{\pi_3}(T)_i = \sum_j (T_{i,j} + T_{j,i}) - T_{i,i}$,
  and $D_{\pi_4}(T)_i = \sum_{j,k} T_{j,k}$.
- **Appendix D `(3, 2)` Example (`\ref{subIII32ex}`)**: for $\pi = \{[2, 1], [1, 1]\}$ and all $n$
  (including $n = 1$, where `(mapLabelProcedure 1 π).card = 1`),
  $D_\pi(T)_{i,i} = T_{i,i,i}$ and
  $D_\pi(T)_{i,j} = T_{i,i,j} + T_{i,j,i} + T_{j,i,i} + T_{j,j,i} + T_{j,i,j} + T_{i,j,j}$
  ($i \neq j$).
- **Appendix D `(3, 1)` Example (`ProcIex23`)**: for $\pi = \{[2, 0], [1, 0], [0, 1]\}$ and all $n$,
  $D_\pi(T)_i = \sum_{j,k} (T_{j,j,k} + T_{j,k,j} + T_{k,j,j}) - 2 \sum_j T_{j,j,j}$.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276 TensorProduct

private theorem count_sym_ofFn_eq {n k : ℕ} (f : Fin k → Fin n) (c : Fin n) :
    Multiset.count c ((Sym.ofFn f : Sym (Fin n) k) : Multiset (Fin n)) =
      ∑ i : Fin k, if f i = c then 1 else 0 := by
  classical
  rw [Sym.coe_ofFn, Multiset.coe_count, List.count_ofFn, Finset.card_filter]

private theorem sum_fin2_eq {n : ℕ} (g : (Fin 2 → Fin n) → ℝ) :
    (∑ J : Fin 2 → Fin n, g J) = ∑ j : Fin n, ∑ k : Fin n, g ![j, k] := by
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun J => (J 0, J 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun J => funext fun x => by fin_cases x <;> rfl }
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
  rfl

private theorem sym_ofFn_pair_eq_iff {n : ℕ} (a b c d : Fin n) :
    (Sym.ofFn ![a, b] : Sym (Fin n) 2) = Sym.ofFn ![c, d] ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  constructor
  · intro h
    have hm := congrArg (fun s : Sym (Fin n) 2 => (s : Multiset (Fin n))) h
    have hmc : Multiset.count a ((Sym.ofFn ![a, b] : Sym (Fin n) 2) : Multiset (Fin n)) =
        Multiset.count a ((Sym.ofFn ![c, d] : Sym (Fin n) 2) : Multiset (Fin n)) :=
      congrArg (Multiset.count a) hm
    rw [count_sym_ofFn_eq, count_sym_ofFn_eq, ← Finset.card_filter, ← Finset.card_filter] at hmc
    have ha_pos : 0 < (Finset.univ.filter fun k : Fin 2 => (![c, d] k) = a).card := by
      rw [← hmc]
      exact Finset.card_pos.mpr ⟨0, by simp⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.mp ha_pos
    have hka : (![c, d] k) = a := (Finset.mem_filter.mp hk).2
    fin_cases k
    · left
      have hac : a = c := hka.symm
      subst hac
      have hm' : ({b} : Multiset (Fin n)) = {d} := by
        rw [Sym.coe_ofFn, Sym.coe_ofFn] at hm
        simpa [List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe] using hm
      exact ⟨rfl, Multiset.singleton_inj.mp hm'⟩
    · right
      have had : a = d := hka.symm
      subst had
      have hm' : ({b} : Multiset (Fin n)) = {c} := by
        rw [Sym.coe_ofFn, Sym.coe_ofFn] at hm
        have hm0 : (a ::ₘ b ::ₘ (0 : Multiset (Fin n))) = c ::ₘ a ::ₘ 0 := by
          simpa [List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe] using hm
        have hcomm2 : (c ::ₘ a ::ₘ (0 : Multiset (Fin n))) = a ::ₘ c ::ₘ 0 :=
          Multiset.pair_comm c a
        rw [hcomm2] at hm0
        exact Multiset.cons_inj_right a |>.mp hm0
      exact ⟨rfl, Multiset.singleton_inj.mp hm'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Sym.coe_injective
      rw [Sym.coe_ofFn, Sym.coe_ofFn]
      simpa [List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe] using
        Multiset.pair_comm a b

private theorem sym_ofFn_triple_eq_iff {n : ℕ} (x y a b d : Fin n) :
    (Sym.ofFn ![x, x, y] : Sym (Fin n) 3) = Sym.ofFn ![a, b, d] ↔
      (![a, b, d] : Fin 3 → Fin n) ∈ ({![x, x, y], ![x, y, x], ![y, x, x]} :
        Finset (Fin 3 → Fin n)) := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hm := congrArg (fun s : Sym (Fin n) 3 => (s : Multiset (Fin n))) h
    have hcy : Multiset.count y ((Sym.ofFn ![x, x, y] : Sym (Fin n) 3) : Multiset (Fin n)) =
        Multiset.count y ((Sym.ofFn ![a, b, d] : Sym (Fin n) 3) : Multiset (Fin n)) :=
      congrArg (Multiset.count y) hm
    rw [count_sym_ofFn_eq, count_sym_ofFn_eq, ← Finset.card_filter, ← Finset.card_filter] at hcy
    have hy_pos : 0 < (Finset.univ.filter fun k : Fin 3 => (![a, b, d] k) = y).card := by
      rw [← hcy]
      exact Finset.card_pos.mpr ⟨2, by simp⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hy_pos
    have hky : (![a, b, d] k) = y := (Finset.mem_filter.mp hk).2
    fin_cases k
    · dsimp only at hky
      subst hky
      have hm' : (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) = b ::ₘ d ::ₘ 0 := by
        rw [Sym.coe_ofFn, Sym.coe_ofFn] at hm
        have hm0 : (x ::ₘ x ::ₘ a ::ₘ (0 : Multiset (Fin n))) = a ::ₘ b ::ₘ d ::ₘ 0 := by
          simpa [List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe] using hm
        have hperm : (x ::ₘ x ::ₘ a ::ₘ (0 : Multiset (Fin n))) = a ::ₘ x ::ₘ x ::ₘ 0 := by
          calc
            (x ::ₘ x ::ₘ a ::ₘ (0 : Multiset (Fin n))) = x ::ₘ a ::ₘ x ::ₘ 0 := by
              rw [Multiset.cons_swap x a 0]
            _ = a ::ₘ x ::ₘ x ::ₘ 0 := Multiset.cons_swap x a (x ::ₘ 0)
        rw [hperm] at hm0
        exact Multiset.cons_inj_right a |>.mp hm0
      have hxb : b = x := by
        have hmem : b ∈ (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) :=
          hm' ▸ Multiset.mem_cons_self b (d ::ₘ 0)
        simpa using hmem
      have hxd : d = x := by
        have hmem : d ∈ (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) :=
          hm' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self d 0)
        simpa using hmem
      subst hxb; subst hxd
      right; right; rfl
    · dsimp only at hky
      subst hky
      have hm' : (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) = a ::ₘ d ::ₘ 0 := by
        rw [Sym.coe_ofFn, Sym.coe_ofFn] at hm
        have hm0 : (x ::ₘ x ::ₘ b ::ₘ (0 : Multiset (Fin n))) = a ::ₘ b ::ₘ d ::ₘ 0 := by
          simpa [List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe] using hm
        have hperm1 : (x ::ₘ x ::ₘ b ::ₘ (0 : Multiset (Fin n))) = b ::ₘ x ::ₘ x ::ₘ 0 := by
          calc
            (x ::ₘ x ::ₘ b ::ₘ (0 : Multiset (Fin n))) = x ::ₘ b ::ₘ x ::ₘ 0 := by
              rw [Multiset.cons_swap x b 0]
            _ = b ::ₘ x ::ₘ x ::ₘ 0 := Multiset.cons_swap x b (x ::ₘ 0)
        have hperm2 : (a ::ₘ b ::ₘ d ::ₘ (0 : Multiset (Fin n))) = b ::ₘ a ::ₘ d ::ₘ 0 :=
          Multiset.cons_swap a b (d ::ₘ 0)
        rw [hperm1, hperm2] at hm0
        exact Multiset.cons_inj_right b |>.mp hm0
      have hxa : a = x := by
        have hmem : a ∈ (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) :=
          hm' ▸ Multiset.mem_cons_self a (d ::ₘ 0)
        simpa using hmem
      have hxd : d = x := by
        have hmem : d ∈ (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) :=
          hm' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self d 0)
        simpa using hmem
      subst hxa; subst hxd
      right; left; rfl
    · dsimp only at hky
      subst hky
      have hm' : (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) = a ::ₘ b ::ₘ 0 := by
        rw [Sym.coe_ofFn, Sym.coe_ofFn] at hm
        have hm0 : (x ::ₘ x ::ₘ d ::ₘ (0 : Multiset (Fin n))) = a ::ₘ b ::ₘ d ::ₘ 0 := by
          simpa [List.ofFn_succ, List.ofFn_zero, ← Multiset.cons_coe] using hm
        have hperm1 : (x ::ₘ x ::ₘ d ::ₘ (0 : Multiset (Fin n))) = d ::ₘ x ::ₘ x ::ₘ 0 := by
          calc
            (x ::ₘ x ::ₘ d ::ₘ (0 : Multiset (Fin n))) = x ::ₘ d ::ₘ x ::ₘ 0 := by
              rw [Multiset.cons_swap x d 0]
            _ = d ::ₘ x ::ₘ x ::ₘ 0 := Multiset.cons_swap x d (x ::ₘ 0)
        have hperm2 : (a ::ₘ b ::ₘ d ::ₘ (0 : Multiset (Fin n))) = d ::ₘ a ::ₘ b ::ₘ 0 := by
          calc
            (a ::ₘ b ::ₘ d ::ₘ (0 : Multiset (Fin n))) = a ::ₘ d ::ₘ b ::ₘ 0 := by
              rw [Multiset.cons_swap b d 0]
            _ = d ::ₘ a ::ₘ b ::ₘ 0 := Multiset.cons_swap a d (b ::ₘ 0)
        rw [hperm1, hperm2] at hm0
        exact Multiset.cons_inj_right d |>.mp hm0
      have hxa : a = x := by
        have hmem : a ∈ (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) :=
          hm' ▸ Multiset.mem_cons_self a (b ::ₘ 0)
        simpa using hmem
      have hxb : b = x := by
        have hmem : b ∈ (x ::ₘ x ::ₘ (0 : Multiset (Fin n))) :=
          hm' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self b 0)
        simpa using hmem
      subst hxa; subst hxb
      left; rfl
  · rintro (h | h | h)
    · rw [h]
    · rw [h]
      apply Sym.coe_injective
      rw [Sym.coe_ofFn, Sym.coe_ofFn]
      simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        ← Multiset.cons_coe, Multiset.coe_nil]
      exact Multiset.cons_inj_right x |>.mpr (Multiset.cons_swap x y 0)
    · rw [h]
      apply Sym.coe_injective
      rw [Sym.coe_ofFn, Sym.coe_ofFn]
      simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        ← Multiset.cons_coe, Multiset.coe_nil]
      calc
        (x ::ₘ x ::ₘ y ::ₘ (0 : Multiset (Fin n))) = x ::ₘ y ::ₘ x ::ₘ 0 := by
          rw [Multiset.cons_swap x y 0]
        _ = y ::ₘ x ::ₘ x ::ₘ 0 := Multiset.cons_swap x y (x ::ₘ 0)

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

/-! ### Section 7 & Appendix D: Closed-Form Map-Label Formulas -/

/-- **Examples `\ref{mainexmaplabels}` & `\ref{mainexmaplabelscalcs}` (`L1608–1685`,
`\ref{tensormaplabelex1}`–`\ref{tensormaplabelex4}`)**: evaluating `mapLabelProcedure` on the four
`(2, 1)`-bipartitions $\pi_1, \pi_2, \pi_3, \pi_4$ yields the exact transformation map labels
$D_{\pi_1}(T)_i = T_{i,i}$, $D_{\pi_2}(T)_i = \sum_j T_{j,j}$,
$D_{\pi_3}(T)_i = \sum_j (T_{i,j} + T_{j,i}) - T_{i,i}$, and
$D_{\pi_4}(T)_i = \sum_{j,k} T_{j,k}$ for all $n$ above each diagram's block count. -/
theorem sec7_mainexmaplabels (n : ℕ) (T : ⨂[ℝ] _ : Fin 2, Fin n → ℝ) (i : Fin n) :
    (bp21_1.parts.card ≤ n →
      evalMapLabels n 2 1 (mapLabelProcedure n bp21_1) T ![i] =
        (TauCeti.tensorPowerBasis ℝ n 2).repr T ![i, i]) ∧
    (bp21_2.parts.card ≤ n →
      evalMapLabels n 2 1 (mapLabelProcedure n bp21_2) T ![i] =
        ∑ j : Fin n, (TauCeti.tensorPowerBasis ℝ n 2).repr T ![j, j]) ∧
    (bp21_3.parts.card ≤ n →
      evalMapLabels n 2 1 (mapLabelProcedure n bp21_3) T ![i] =
        ∑ j : Fin n, ((TauCeti.tensorPowerBasis ℝ n 2).repr T ![i, j] +
          (TauCeti.tensorPowerBasis ℝ n 2).repr T ![j, i]) -
          (TauCeti.tensorPowerBasis ℝ n 2).repr T ![i, i]) ∧
    (bp21_4.parts.card ≤ n →
      evalMapLabels n 2 1 (mapLabelProcedure n bp21_4) T ![i] =
        ∑ j : Fin n, ∑ k : Fin n, (TauCeti.tensorPowerBasis ℝ n 2).repr T ![j, k]) := by
  classical
  let c : Fin n → Fin n → ℝ := fun a b => (TauCeti.tensorPowerBasis ℝ n 2).repr T ![a, b]
  have hrep : ∀ J : Fin 2 → Fin n,
      (TauCeti.tensorPowerBasis ℝ n 2).repr T J = c (J 0) (J 1) := fun J => by
    have hJ : J = ![J 0, J 1] := funext fun x => by fin_cases x <;> rfl
    rw [hJ]; rfl
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · rw [mapLabelProcedure_correct n 2 1 ⟨bp21_1, h1⟩ T ![i], diagramBasisHom_apply]
    change (TauCeti.tensorPowerBasis ℝ n 1).repr
      (unrollLinearMap n 2 1 (diagramElemHom n 2 1 bp21_1).toLinearMap T) ![i] = c i i
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hf1 : (List.ofFn (![(2, 1)] : Fin 1 → ℕ × ℕ) : Multiset (ℕ × ℕ)) = bp21_1.parts := by
      decide
    have hfilt : (Finset.univ.filter fun J : Fin 2 → Fin n =>
        bp21_1 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn J)) = {![i, i]} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        ← mem_range_propagateDiagramPair_iff _ hf1, Set.mem_range]
      constructor
      · rintro ⟨v, hv⟩
        have hvi : v 0 = i := by
          have hc := count_fst_eq_of_propagateDiagramPair hv i
          rw [count_sym_ofFn_eq, Fin.sum_univ_one, Fin.sum_univ_one] at hc
          by_contra hne
          simp [hne] at hc
        have hJ : Sym.ofFn J = Sym.ofFn ![i, i] := by
          apply Sym.coe_injective
          ext d
          have hc := count_snd_eq_of_propagateDiagramPair hv d
          rw [← hc, count_sym_ofFn_eq, Fin.sum_univ_one, Fin.sum_univ_two]
          change (if v 0 = d then 2 else 0) =
            (if i = d then 1 else 0) + (if i = d then 1 else 0)
          rw [hvi]
          split_ifs <;> omega
        have hm0 : J 0 ∈ (Sym.ofFn ![i, i]).1 := by
          rw [← hJ, Sym.val_eq_coe, Sym.coe_ofFn]
          exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨0, rfl⟩)
        have hm1 : J 1 ∈ (Sym.ofFn ![i, i]).1 := by
          rw [← hJ, Sym.val_eq_coe, Sym.coe_ofFn]
          exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨1, rfl⟩)
        rw [Sym.val_eq_coe, Sym.coe_ofFn] at hm0 hm1
        have hj0 : J 0 = i := by simpa using Multiset.mem_coe.mp hm0
        have hj1 : J 1 = i := by simpa using Multiset.mem_coe.mp hm1
        funext x; fin_cases x <;> simp [hj0, hj1]
      · rintro rfl
        refine ⟨![i], propagateDiagramPair_eq_of_count _ hf1 ![i] _ _ (fun d => ?_) (fun d => ?_)⟩
        · rw [count_sym_ofFn_eq, Fin.sum_univ_one, Fin.sum_univ_one]; rfl
        · rw [count_sym_ofFn_eq, Fin.sum_univ_one, Fin.sum_univ_two]
          change (if i = d then 2 else 0) =
            (if i = d then 1 else 0) + (if i = d then 1 else 0)
          split_ifs <;> omega
    rw [hfilt, Finset.sum_singleton]
  · rw [mapLabelProcedure_correct n 2 1 ⟨bp21_2, h2⟩ T ![i], diagramBasisHom_apply]
    change (TauCeti.tensorPowerBasis ℝ n 1).repr
      (unrollLinearMap n 2 1 (diagramElemHom n 2 1 bp21_2).toLinearMap T) ![i] = ∑ j : Fin n, c j j
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hrep]
    have hf2 : (List.ofFn (![(2, 0), (0, 1)] : Fin 2 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
        bp21_2.parts := by decide
    have hfilt : (Finset.univ.filter fun J : Fin 2 → Fin n =>
        bp21_2 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn J)) =
        Finset.univ.image (fun j : Fin n => ![j, j]) := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        ← mem_range_propagateDiagramPair_iff _ hf2, Set.mem_range]
      constructor
      · rintro ⟨v, hv⟩
        have hJ : Sym.ofFn J = Sym.ofFn ![v 0, v 0] := by
          apply Sym.coe_injective
          ext d
          have hc := count_snd_eq_of_propagateDiagramPair hv d
          rw [← hc, count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          change (if v 0 = d then 2 else 0) + (if v 1 = d then 0 else 0) =
            (if v 0 = d then 1 else 0) + (if v 0 = d then 1 else 0)
          split_ifs <;> omega
        have hm0 : J 0 ∈ (Sym.ofFn ![v 0, v 0]).1 := by
          rw [← hJ, Sym.val_eq_coe, Sym.coe_ofFn]
          exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨0, rfl⟩)
        have hm1 : J 1 ∈ (Sym.ofFn ![v 0, v 0]).1 := by
          rw [← hJ, Sym.val_eq_coe, Sym.coe_ofFn]
          exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨1, rfl⟩)
        rw [Sym.val_eq_coe, Sym.coe_ofFn] at hm0 hm1
        have hj0 : J 0 = v 0 := by simpa using Multiset.mem_coe.mp hm0
        have hj1 : J 1 = v 0 := by simpa using Multiset.mem_coe.mp hm1
        exact ⟨v 0, funext fun x => by fin_cases x <;> simp [hj0, hj1]⟩
      · rintro ⟨j, rfl⟩
        refine ⟨![j, i],
          propagateDiagramPair_eq_of_count _ hf2 ![j, i] _ _ (fun d => ?_) (fun d => ?_)⟩
        · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_one]
          change (if j = d then 0 else 0) + (if i = d then 1 else 0) = if i = d then 1 else 0
          split_ifs <;> omega
        · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          change (if j = d then 2 else 0) + (if i = d then 0 else 0) =
            (if j = d then 1 else 0) + (if j = d then 1 else 0)
          split_ifs <;> omega
    rw [hfilt, Finset.sum_image (fun j₁ _ j₂ _ h => congrFun h 0)]
    rfl
  · rw [mapLabelProcedure_correct n 2 1 ⟨bp21_3, h3⟩ T ![i], diagramBasisHom_apply]
    change (TauCeti.tensorPowerBasis ℝ n 1).repr
      (unrollLinearMap n 2 1 (diagramElemHom n 2 1 bp21_3).toLinearMap T) ![i] =
      ∑ j : Fin n, (c i j + c j i) - c i i
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hrep]
    have hf3 : (List.ofFn (![(1, 1), (1, 0)] : Fin 2 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
        bp21_3.parts := by decide
    have hfilt : (Finset.univ.filter fun J : Fin 2 → Fin n =>
        bp21_3 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn J)) =
        Finset.univ.filter (fun J : Fin 2 → Fin n => J 0 = i ∨ J 1 = i) := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ← mem_range_propagateDiagramPair_iff _ hf3, Set.mem_range]
      constructor
      · rintro ⟨v, hv⟩
        have hvi : v 0 = i := by
          have hc := count_fst_eq_of_propagateDiagramPair hv i
          rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_one] at hc
          by_contra hne
          simp [hne] at hc
        have hJ : (Sym.ofFn ![J 0, J 1] : Sym (Fin n) 2) = Sym.ofFn ![i, v 1] := by
          apply Sym.coe_injective
          ext d
          have hc := count_snd_eq_of_propagateDiagramPair hv d
          rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two] at hc
          rw [count_sym_ofFn_eq, Fin.sum_univ_two, count_sym_ofFn_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            hvi] at hc ⊢
          exact hc.symm
        rcases (sym_ofFn_pair_eq_iff (J 0) (J 1) i (v 1)).mp hJ with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact Or.inl h0
        · exact Or.inr h1
      · intro hor
        have hJ : J = ![J 0, J 1] := funext fun x => by fin_cases x <;> rfl
        rw [hJ]
        rcases hor with hj0 | hj1
        · subst hj0
          refine ⟨![J 0, J 1],
            propagateDiagramPair_eq_of_count _ hf3 ![J 0, J 1] _ _ (fun d => ?_) (fun d => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_one]
            change (if J 0 = d then 1 else 0) + (if J 1 = d then 0 else 0) =
              if J 0 = d then 1 else 0
            split_ifs <;> omega
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
        · subst hj1
          refine ⟨![J 1, J 0],
            propagateDiagramPair_eq_of_count _ hf3 ![J 1, J 0] _ _ (fun d => ?_) (fun d => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_one]
            change (if J 1 = d then 1 else 0) + (if J 0 = d then 0 else 0) =
              if J 1 = d then 1 else 0
            split_ifs <;> omega
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            change (if J 1 = d then 1 else 0) + (if J 0 = d then 1 else 0) =
              (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0)
            omega
    rw [hfilt, Finset.sum_filter]
    have hsplit : ∀ j : Fin n,
        (∑ k : Fin n, if j = i ∨ k = i then c j k else 0) =
          (if j = i then ∑ k : Fin n, c i k else c j i) := fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · simp only [hji, false_or, ↓reduceIte]
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk])
          (fun hm => absurd (Finset.mem_univ i) hm)]
        simp
    rw [sum_fin2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp_rw [hsplit]
    have hrest : (∑ j ∈ Finset.univ.erase i, c j i) + c i i = ∑ j : Fin n, c j i :=
      Finset.sum_erase_add Finset.univ (fun j => c j i) (Finset.mem_univ i)
    have hsplit_i :
        (∑ j ∈ Finset.univ.erase i, (if j = i then ∑ k : Fin n, c i k else c j i)) +
          (if i = i then ∑ k : Fin n, c i k else c i i) =
        ∑ j : Fin n, if j = i then ∑ k : Fin n, c i k else c j i :=
      Finset.sum_erase_add Finset.univ
        (fun j => if j = i then ∑ k : Fin n, c i k else c j i) (Finset.mem_univ i)
    have herase_i :
        (∑ j ∈ Finset.univ.erase i, (if j = i then ∑ k : Fin n, c i k else c j i)) =
          ∑ j ∈ Finset.univ.erase i, c j i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
    rw [herase_i] at hsplit_i
    simp only [↓reduceIte, Finset.sum_add_distrib] at hsplit_i ⊢
    linarith [hrest, hsplit_i]
  · rw [mapLabelProcedure_correct n 2 1 ⟨bp21_4, h4⟩ T ![i], diagramBasisHom_apply]
    change (TauCeti.tensorPowerBasis ℝ n 1).repr
      (unrollLinearMap n 2 1 (diagramElemHom n 2 1 bp21_4).toLinearMap T) ![i] =
      ∑ j : Fin n, ∑ k : Fin n, c j k
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hrep]
    have hf4 : (List.ofFn (![(1, 0), (1, 0), (0, 1)] : Fin 3 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
        bp21_4.parts := by decide
    have hfilt : (Finset.univ.filter fun J : Fin 2 → Fin n =>
        bp21_4 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn J)) = Finset.univ := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        ← mem_range_propagateDiagramPair_iff _ hf4, Set.mem_range]
      refine ⟨![J 0, J 1, i],
        propagateDiagramPair_eq_of_count _ hf4 ![J 0, J 1, i] _ _ (fun d => ?_) (fun d => ?_)⟩
      · rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_one]
        change (if J 0 = d then 0 else 0) + (if J 1 = d then 0 else 0) +
            (if i = d then 1 else 0) = if i = d then 1 else 0
        split_ifs <;> omega
      · rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_two]
        change (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
            (if i = d then 0 else 0) =
          (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0)
        split_ifs <;> omega
    rw [hfilt, sum_fin2_eq]
    rfl

/-- **Example `\ref{subIII32ex}` (`L3796–3909`)**: for the `(3, 2)`-bipartition
$\pi = \{[2, 1], [1, 1]\}$ (`ProcIex10`) and all ambient dimensions `n` (including `n = 1` at
`L3902–3908`, where `(mapLabelProcedure 1 π).card = 1`), `mapLabelProcedure` evaluates on diagonal
indices `![i, i]` to `T_{i,i,i}` and on off-diagonal indices `![i, j]` (`i ≠ j`) to
`T_{i,i,j} + T_{i,j,i} + T_{j,i,i} + T_{j,j,i} + T_{j,i,j} + T_{i,j,j}`. -/
theorem appD_subIII32ex (n : ℕ) (T : ⨂[ℝ] _ : Fin 3, Fin n → ℝ) (i j : Fin n) :
    let π : Bipartition 3 2 :=
      { parts := {(2, 1), (1, 1)}
        parts_ne_zero := by simp
        sum_fst := by decide
        sum_snd := by decide }
    (mapLabelProcedure 1 π).card = 1 ∧
      (i = j →
        evalMapLabels n 3 2 (mapLabelProcedure n π) T ![i, i] =
          (TauCeti.tensorPowerBasis ℝ n 3).repr T ![i, i, i]) ∧
      (i ≠ j →
        evalMapLabels n 3 2 (mapLabelProcedure n π) T ![i, j] =
          (TauCeti.tensorPowerBasis ℝ n 3).repr T ![i, i, j] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr T ![i, j, i] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr T ![j, i, i] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr T ![j, j, i] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr T ![j, i, j] +
          (TauCeti.tensorPowerBasis ℝ n 3).repr T ![i, j, j]) := by
  classical
  intro π
  have hf : (List.ofFn (![(2, 1), (1, 1)] : Fin 2 → ℕ × ℕ) : Multiset (ℕ × ℕ)) = π.parts := by
    decide
  have hcard1 : (mapLabelProcedure 1 π).card = 1 := by
    let g2 : GroupedOutput 2 :=
      { numColors := 1
        counts := ![2]
        counts_antitone := by intro a b _; fin_cases a; fin_cases b; exact le_rfl
        counts_pos := by intro a; fin_cases a; decide
        counts_sum := by decide }
    have hfilt_g : ((Finset.univ : Finset (GroupedOutput 2)).filter fun g =>
        ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ 1).Nonempty) = {g2} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨F, hF⟩
        rcases Finset.mem_filter.mp hF with ⟨hFg, hle1⟩
        have hpos : 0 < F.groupedOutput.numColors := by
          by_contra h0
          have hc0 : F.groupedOutput.numColors = 0 := by omega
          have hs := F.groupedOutput.counts_sum
          have hs0 : ∑ q : Fin F.groupedOutput.numColors, F.groupedOutput.counts q = 0 :=
            Finset.sum_eq_zero fun q _ => (Fin.cast hc0 q).elim0
          omega
        have hr1 : F.groupedOutput.numColors = 1 := by
          have := F.numSpiders_def
          omega
        have hg_eq := ((mem_subprocedureIIForGrouped_iff π g F).mp hFg).1
        rw [← hg_eq]
        refine GroupedOutput.ext_of_eq hr1 fun q => ?_
        have hq0 : q = ⟨0, hr1 ▸ Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hq0
        have hs' : (∑ x : Fin 1, F.groupedOutput.counts (Fin.cast hr1.symm x)) = 2 :=
          (Fintype.sum_equiv (Fin.castOrderIso hr1.symm).toEquiv _ _ fun _ => rfl).trans
            F.groupedOutput.counts_sum
        rw [Fin.sum_univ_one] at hs'
        exact hs'
      · rintro rfl
        let F1 : FullyLabelledDiagram 3 2 :=
          { groupedOutput := g2
            fixIn := ![3]
            numFree := 0
            freeIn := ![]
            freeIn_antitone := fun a => a.elim0
            freeIn_pos := fun a => a.elim0
            sum_in := by decide }
        refine ⟨F1, Finset.mem_filter.mpr ⟨(mem_subprocedureIIForGrouped_iff π g2 F1).mpr
          ⟨rfl, ?_⟩, by decide⟩⟩
        refine ⟨{π.parts}, fun g hg => ?_, by simp, ?_⟩
        · rw [Multiset.mem_singleton] at hg; subst hg; decide
        · simp only [Multiset.map_singleton, FullyLabelledDiagram.toBipartition_parts]
          decide
    have hV_card : (subprocedureV (subprocedureIVGrouped π 1 g2)).card = 1 := by
      let L := subprocedureIVGrouped π 1 g2
      change (subprocedureV L).card = 1
      rw [subprocedureV_def]
      have hinj : Function.Injective (fun u : MatchingOutputWords L.groupedOutput =>
          (⟨L.groupedOutput, u.1, u.2, L.terms⟩ : MapLabel 3 2)) := by
        rintro ⟨u₁, h1⟩ ⟨u₂, h2⟩ h
        cases h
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
          have hq : q = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
            have hlt : q.1 < L.groupedOutput.numColors := q.2
            have hnc : L.groupedOutput.numColors = 1 := rfl
            omega)
          subst hq
          decide⟩
      have hne : (orbitReps (G := outSymmetries L.groupedOutput)
          (X := MatchingOutputWords L.groupedOutput)).Nonempty := by
        rcases exists_orbitRep_of_free (G := outSymmetries L.groupedOutput) hinh with
          ⟨u₀, hu₀, _⟩
        exact ⟨u₀, hu₀⟩
      exact Finset.card_eq_one.mpr ⟨hne.choose, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hne.choose_spec, fun u _ => huniq u hne.choose⟩⟩
    rw [mapLabelProcedure_def, hfilt_g, Finset.singleton_biUnion, hV_card]
  refine ⟨hcard1, fun _ => ?_, fun hij => ?_⟩
  · rw [mapLabelProcedure_elem_correct n 3 2 π T ![i, i]]
    change (TauCeti.tensorPowerBasis ℝ n 2).repr
      (unrollLinearMap n 3 2 (diagramElemHom n 3 2 π).toLinearMap T) ![i, i] = _
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun J : Fin 3 → Fin n =>
        π ≤ orbitBipartition (Sym.ofFn ![i, i], Sym.ofFn J)) = {![i, i, i]} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        ← mem_range_propagateDiagramPair_iff _ hf, Set.mem_range]
      constructor
      · rintro ⟨v, hv⟩
        have hv01 : (Sym.ofFn ![v 0, v 1] : Sym (Fin n) 2) = Sym.ofFn ![i, i] := by
          apply Sym.coe_injective
          ext d
          have hc := count_fst_eq_of_propagateDiagramPair hv d
          rw [← hc, count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
        rcases (sym_ofFn_pair_eq_iff (v 0) (v 1) i i).mp hv01 with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
        all_goals
          have hJ : Sym.ofFn J = Sym.ofFn ![i, i, i] := by
            apply Sym.coe_injective
            ext d
            have hc := count_snd_eq_of_propagateDiagramPair hv d
            rw [← hc, count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
            change (if v 0 = d then 2 else 0) + (if v 1 = d then 1 else 0) =
              (if i = d then 1 else 0) + (if i = d then 1 else 0) + (if i = d then 1 else 0)
            rw [hv0, hv1]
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
        · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
        · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
          change (if i = d then 2 else 0) + (if i = d then 1 else 0) =
            (if i = d then 1 else 0) + (if i = d then 1 else 0) + (if i = d then 1 else 0)
          split_ifs <;> omega
    rw [hfilt, Finset.sum_singleton]
  · rw [mapLabelProcedure_elem_correct n 3 2 π T ![i, j]]
    change (TauCeti.tensorPowerBasis ℝ n 2).repr
      (unrollLinearMap n 3 2 (diagramElemHom n 3 2 π).toLinearMap T) ![i, j] = _
    rw [unrollLinearMap_coord_eq_sum]
    simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    let S6 : Finset (Fin 3 → Fin n) :=
      {![i, i, j], ![i, j, i], ![j, i, i], ![j, j, i], ![j, i, j], ![i, j, j]}
    have hfilt : (Finset.univ.filter fun J : Fin 3 → Fin n =>
        π ≤ orbitBipartition (Sym.ofFn ![i, j], Sym.ofFn J)) = S6 := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ← mem_range_propagateDiagramPair_iff _ hf, Set.mem_range]
      constructor
      · rintro ⟨v, hv⟩
        have hv01 : (Sym.ofFn ![v 0, v 1] : Sym (Fin n) 2) = Sym.ofFn ![i, j] := by
          apply Sym.coe_injective
          ext d
          have hc := count_fst_eq_of_propagateDiagramPair hv d
          rw [← hc, count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
        have hJ3 : (Sym.ofFn ![v 0, v 0, v 1] : Sym (Fin n) 3) = Sym.ofFn ![J 0, J 1, J 2] := by
          apply Sym.coe_injective
          ext d
          have hc0 := count_snd_eq_of_propagateDiagramPair hv d
          rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three] at hc0
          change (if v 0 = d then 2 else 0) + (if v 1 = d then 1 else 0) =
            (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
              (if J 2 = d then 1 else 0) at hc0
          rw [count_sym_ofFn_eq, Fin.sum_univ_three, count_sym_ofFn_eq, Fin.sum_univ_three]
          change (if v 0 = d then 1 else 0) + (if v 0 = d then 1 else 0) +
              (if v 1 = d then 1 else 0) =
            (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
              (if J 2 = d then 1 else 0)
          split_ifs at hc0 ⊢ <;> omega
        have hJ_eq : J = ![J 0, J 1, J 2] := funext fun x => by fin_cases x <;> rfl
        rcases (sym_ofFn_pair_eq_iff (v 0) (v 1) i j).mp hv01 with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
        · rw [hv0, hv1, sym_ofFn_triple_eq_iff] at hJ3
          rw [hJ_eq]
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hJ3 ⊢
          rcases hJ3 with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · rw [hv0, hv1, sym_ofFn_triple_eq_iff] at hJ3
          rw [hJ_eq]
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hJ3 ⊢
          rcases hJ3 with h1 | h2 | h3
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
      · intro hJ
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨![i, j],
            propagateDiagramPair_eq_of_count _ hf ![i, j] _ _ (fun d => ?_) (fun d => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
            change (if i = d then 2 else 0) + (if j = d then 1 else 0) =
              (if i = d then 1 else 0) + (if i = d then 1 else 0) + (if j = d then 1 else 0)
            split_ifs <;> omega
        · refine ⟨![i, j],
            propagateDiagramPair_eq_of_count _ hf ![i, j] _ _ (fun d => ?_) (fun d => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
            change (if i = d then 2 else 0) + (if j = d then 1 else 0) =
              (if i = d then 1 else 0) + (if j = d then 1 else 0) + (if i = d then 1 else 0)
            split_ifs <;> omega
        · refine ⟨![i, j],
            propagateDiagramPair_eq_of_count _ hf ![i, j] _ _ (fun d => ?_) (fun d => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
            change (if i = d then 2 else 0) + (if j = d then 1 else 0) =
              (if j = d then 1 else 0) + (if i = d then 1 else 0) + (if i = d then 1 else 0)
            split_ifs <;> omega
        · refine ⟨![j, i],
            propagateDiagramPair_eq_of_count _ hf ![j, i] _ _ (fun d => ?_) (fun d => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            change (if j = d then 1 else 0) + (if i = d then 1 else 0) =
              (if i = d then 1 else 0) + (if j = d then 1 else 0)
            omega
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
            change (if j = d then 2 else 0) + (if i = d then 1 else 0) =
              (if j = d then 1 else 0) + (if j = d then 1 else 0) + (if i = d then 1 else 0)
            split_ifs <;> omega
        · refine ⟨![j, i],
            propagateDiagramPair_eq_of_count _ hf ![j, i] _ _ (fun d => ?_) (fun d => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            change (if j = d then 1 else 0) + (if i = d then 1 else 0) =
              (if i = d then 1 else 0) + (if j = d then 1 else 0)
            omega
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
            change (if j = d then 2 else 0) + (if i = d then 1 else 0) =
              (if j = d then 1 else 0) + (if i = d then 1 else 0) + (if j = d then 1 else 0)
            split_ifs <;> omega
        · refine ⟨![j, i],
            propagateDiagramPair_eq_of_count _ hf ![j, i] _ _ (fun d => ?_) (fun d => ?_)⟩
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            change (if j = d then 1 else 0) + (if i = d then 1 else 0) =
              (if i = d then 1 else 0) + (if j = d then 1 else 0)
            omega
          · rw [count_sym_ofFn_eq, Fin.sum_univ_two, Fin.sum_univ_three]
            change (if j = d then 2 else 0) + (if i = d then 1 else 0) =
              (if i = d then 1 else 0) + (if j = d then 1 else 0) + (if j = d then 1 else 0)
            split_ifs <;> omega
    rw [hfilt]
    have hd1 : ![i, i, j] ∉ ({![i, j, i], ![j, i, i], ![j, j, i], ![j, i, j], ![i, j, j]} :
        Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hij (congrFun h 1), fun h => hij (congrFun h 0),
        fun h => hij (congrFun h 0), fun h => hij (congrFun h 0), fun h => hij (congrFun h 1)⟩
    have hd2 : ![i, j, i] ∉ ({![j, i, i], ![j, j, i], ![j, i, j], ![i, j, j]} :
        Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hij (congrFun h 0), fun h => hij (congrFun h 0),
        fun h => hij (congrFun h 0), fun h => hij (congrFun h 2)⟩
    have hd3 : ![j, i, i] ∉ ({![j, j, i], ![j, i, j], ![i, j, j]} :
        Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hij (congrFun h 1), fun h => hij (congrFun h 2),
        fun h => hij (congrFun h 0).symm⟩
    have hd4 : ![j, j, i] ∉ ({![j, i, j], ![i, j, j]} :
        Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hij (congrFun h 1).symm, fun h => hij (congrFun h 0).symm⟩
    have hd5 : ![j, i, j] ∉ ({![i, j, j]} : Finset (Fin 3 → Fin n)) := by
      simp only [Finset.mem_singleton]
      exact fun h => hij (congrFun h 0).symm
    dsimp only [S6]
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_insert hd4, Finset.sum_insert hd5, Finset.sum_singleton]
    ring

/-- **Appendix D `(3, 1)` Example (`ProcIex23`, `L4109–4306`)**: for the `(3, 1)`-bipartition
$\pi = \{[2, 0], [1, 0], [0, 1]\}$ (`ProcIex23`) and all ambient dimensions $n$ (both $n \ge 3$ at
`L4284` and $n = 1, 2$ at `L4304–4306`), `mapLabelProcedure` yields
$D_\pi(T)_i = \sum_{j,k} (T_{j,j,k} + T_{j,k,j} + T_{k,j,j}) - 2 \sum_j T_{j,j,j}$. -/
theorem appD_procIex23 (n : ℕ) (T : ⨂[ℝ] _ : Fin 3, Fin n → ℝ) (i : Fin n) :
    let π : Bipartition 3 1 :=
      { parts := {(2, 0), (1, 0), (0, 1)}
        parts_ne_zero := by simp
        sum_fst := by decide
        sum_snd := by decide }
    evalMapLabels n 3 1 (mapLabelProcedure n π) T ![i] =
      ∑ j : Fin n, ∑ k : Fin n,
        ((TauCeti.tensorPowerBasis ℝ n 3).repr T ![j, j, k] +
         (TauCeti.tensorPowerBasis ℝ n 3).repr T ![j, k, j] +
         (TauCeti.tensorPowerBasis ℝ n 3).repr T ![k, j, j]) -
        2 * ∑ j : Fin n, (TauCeti.tensorPowerBasis ℝ n 3).repr T ![j, j, j] := by
  classical
  intro π
  let c : Fin n → Fin n → Fin n → ℝ := fun a b d =>
    (TauCeti.tensorPowerBasis ℝ n 3).repr T ![a, b, d]
  have hrep : ∀ J : Fin 3 → Fin n,
      (TauCeti.tensorPowerBasis ℝ n 3).repr T J = c (J 0) (J 1) (J 2) := fun J => by
    have hJ : J = ![J 0, J 1, J 2] := funext fun x => by fin_cases x <;> rfl
    rw [hJ]; rfl
  have hf : (List.ofFn (![(2, 0), (1, 0), (0, 1)] : Fin 3 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
      π.parts := by decide
  rw [mapLabelProcedure_elem_correct n 3 1 π T ![i]]
  change (TauCeti.tensorPowerBasis ℝ n 1).repr
    (unrollLinearMap n 3 1 (diagramElemHom n 3 1 π).toLinearMap T) ![i] =
    ∑ j : Fin n, ∑ k : Fin n, (c j j k + c j k j + c k j j) - 2 * ∑ j : Fin n, c j j j
  rw [unrollLinearMap_coord_eq_sum]
  simp only [toMatrix_diagramElemHom, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun J : Fin 3 → Fin n =>
      π ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn J)) =
      Finset.univ.filter (fun J : Fin 3 → Fin n =>
        J 0 = J 1 ∨ J 0 = J 2 ∨ J 1 = J 2) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ← mem_range_propagateDiagramPair_iff _ hf, Set.mem_range]
    constructor
    · rintro ⟨v, hv⟩
      have hJ3 : (Sym.ofFn ![v 0, v 0, v 1] : Sym (Fin n) 3) = Sym.ofFn ![J 0, J 1, J 2] := by
        apply Sym.coe_injective
        ext d
        have hc0 := count_snd_eq_of_propagateDiagramPair hv d
        rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_three] at hc0
        change (if v 0 = d then 2 else 0) + (if v 1 = d then 1 else 0) +
            (if v 2 = d then 0 else 0) =
          (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
            (if J 2 = d then 1 else 0) at hc0
        rw [count_sym_ofFn_eq, Fin.sum_univ_three, count_sym_ofFn_eq, Fin.sum_univ_three]
        change (if v 0 = d then 1 else 0) + (if v 0 = d then 1 else 0) +
            (if v 1 = d then 1 else 0) =
          (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
            (if J 2 = d then 1 else 0)
        split_ifs at hc0 ⊢ <;> omega
      rw [sym_ofFn_triple_eq_iff] at hJ3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ3
      rcases hJ3 with h1 | h2 | h3
      · left; exact (congrFun h1 0).trans (congrFun h1 1).symm
      · right; left; exact (congrFun h2 0).trans (congrFun h2 2).symm
      · right; right; exact (congrFun h3 1).trans (congrFun h3 2).symm
    · intro hor
      have hJ : J = ![J 0, J 1, J 2] := funext fun x => by fin_cases x <;> rfl
      rw [hJ]
      rcases hor with h01 | h02 | h12
      · refine ⟨![J 0, J 2, i],
          propagateDiagramPair_eq_of_count _ hf ![J 0, J 2, i] _ _ (fun d => ?_) (fun d => ?_)⟩
        · rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_one]
          change (if J 0 = d then 0 else 0) + (if J 2 = d then 0 else 0) +
              (if i = d then 1 else 0) = if i = d then 1 else 0
          split_ifs <;> omega
        · rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_three]
          change (if J 0 = d then 2 else 0) + (if J 2 = d then 1 else 0) +
              (if i = d then 0 else 0) =
            (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
              (if J 2 = d then 1 else 0)
          rw [h01]
          split_ifs <;> omega
      · refine ⟨![J 0, J 1, i],
          propagateDiagramPair_eq_of_count _ hf ![J 0, J 1, i] _ _ (fun d => ?_) (fun d => ?_)⟩
        · rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_one]
          change (if J 0 = d then 0 else 0) + (if J 1 = d then 0 else 0) +
              (if i = d then 1 else 0) = if i = d then 1 else 0
          split_ifs <;> omega
        · rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_three]
          change (if J 0 = d then 2 else 0) + (if J 1 = d then 1 else 0) +
              (if i = d then 0 else 0) =
            (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
              (if J 2 = d then 1 else 0)
          rw [h02]
          split_ifs <;> omega
      · refine ⟨![J 1, J 0, i],
          propagateDiagramPair_eq_of_count _ hf ![J 1, J 0, i] _ _ (fun d => ?_) (fun d => ?_)⟩
        · rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_one]
          change (if J 1 = d then 0 else 0) + (if J 0 = d then 0 else 0) +
              (if i = d then 1 else 0) = if i = d then 1 else 0
          split_ifs <;> omega
        · rw [count_sym_ofFn_eq, Fin.sum_univ_three, Fin.sum_univ_three]
          change (if J 1 = d then 2 else 0) + (if J 0 = d then 1 else 0) +
              (if i = d then 0 else 0) =
            (if J 0 = d then 1 else 0) + (if J 1 = d then 1 else 0) +
              (if J 2 = d then 1 else 0)
          rw [h12]
          split_ifs <;> omega
  rw [hfilt, Finset.sum_filter]
  simp_rw [hrep]
  have hsum3 : ∀ g : (Fin 3 → Fin n) → ℝ,
      (∑ J : Fin 3 → Fin n, g J) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, g ![a, b, d] := by
    intro g
    let e : (Fin n × Fin n × Fin n) ≃ (Fin 3 → Fin n) :=
      { toFun := fun p => ![p.1, p.2.1, p.2.2]
        invFun := fun J => (J 0, J 1, J 2)
        left_inv := fun ⟨a, b, d⟩ => rfl
        right_inv := fun J => funext fun x => by fin_cases x <;> rfl }
    rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rfl
  rw [hsum3]
  have hcons : ∀ a b d : Fin n,
      (if (![a, b, d] : Fin 3 → Fin n) 0 = ![a, b, d] 1 ∨
          (![a, b, d] : Fin 3 → Fin n) 0 = ![a, b, d] 2 ∨
          (![a, b, d] : Fin 3 → Fin n) 1 = ![a, b, d] 2 then
          c (![a, b, d] 0) (![a, b, d] 1) (![a, b, d] 2) else 0) =
        if a = b ∨ a = d ∨ b = d then c a b d else 0 := fun _ _ _ => rfl
  simp_rw [hcons]
  have hrow : ∀ a b : Fin n,
      (∑ d : Fin n, if a = b ∨ a = d ∨ b = d then c a b d else 0) =
        if a = b then ∑ d : Fin n, c a a d else c a b a + c a b b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, false_or, ↓reduceIte]
      have hpair :
          (∑ d : Fin n, if a = d ∨ b = d then c a b d else 0) =
            ∑ d ∈ ({a, b} : Finset (Fin n)), c a b d := by
        rw [← Finset.sum_filter]
        congr 1; ext d; simp [eq_comm]
      rw [hpair, Finset.sum_pair hab]
  simp_rw [hrow]
  have hmid : ∀ a : Fin n,
      (∑ b : Fin n, if a = b then ∑ d : Fin n, c a a d else c a b a + c a b b) =
        (∑ d : Fin n, c a a d) + (∑ b : Fin n, c a b a) + (∑ b : Fin n, c a b b) -
          2 * c a a a := by
    intro a
    have he1 : (∑ b ∈ Finset.univ.erase a, c a b a) + c a a a = ∑ b : Fin n, c a b a :=
      Finset.sum_erase_add Finset.univ (fun b => c a b a) (Finset.mem_univ a)
    have he2 : (∑ b ∈ Finset.univ.erase a, c a b b) + c a a a = ∑ b : Fin n, c a b b :=
      Finset.sum_erase_add Finset.univ (fun b => c a b b) (Finset.mem_univ a)
    have hsplit_a :
        (∑ b ∈ Finset.univ.erase a,
          (if a = b then ∑ d : Fin n, c a a d else c a b a + c a b b)) +
          (if a = a then ∑ d : Fin n, c a a d else c a a a + c a a a) =
        ∑ b : Fin n, if a = b then ∑ d : Fin n, c a a d else c a b a + c a b b :=
      Finset.sum_erase_add Finset.univ
        (fun b => if a = b then ∑ d : Fin n, c a a d else c a b a + c a b b)
        (Finset.mem_univ a)
    have herase_eq :
        (∑ b ∈ Finset.univ.erase a,
          (if a = b then ∑ d : Fin n, c a a d else c a b a + c a b b)) =
        (∑ b ∈ Finset.univ.erase a, c a b a) + ∑ b ∈ Finset.univ.erase a, c a b b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      simp [hba]
    rw [herase_eq] at hsplit_a
    simp only [↓reduceIte] at hsplit_a
    linarith [he1, he2, hsplit_a]
  simp_rw [hmid]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : (∑ a : Fin n, ∑ b : Fin n, c a b b) = ∑ j : Fin n, ∑ k : Fin n, c k j j :=
    Finset.sum_comm
  rw [hswap]

end Papers.arxiv_2503_11276
