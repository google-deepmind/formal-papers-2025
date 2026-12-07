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
public import Papers.arxiv_2503_11276.Generation
public import Papers.arxiv_2503_11276.OrbitBasis
public import Papers.arxiv_2503_11276.SymRep
public import Papers.arxiv_2503_11276.Unrolling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Concrete Matrix Verifications (Sections 3–6 and Appendices A & C)

This module formalizes the concrete worked examples from Sections 3–6 and Appendices A & C of
`arXiv:2503.11276` (`v1`) under standard Lean axioms, verifying:

- **Section 3** (`L545–550`): the $S_3$-action sending `(1,1,1,2,3,3)` to `(1,2,2,3,3,3)` under
  `(1 3 2)`, plus stars-and-bars dimensions (`sec3_stars_and_bars_dims`).
- **Section 4 & Appendices A & C** (`\ref{orbitdiagex}`, `\ref{orbitdiagex2}`, `\ref{orbittuple1}`,
  `\ref{orbitexample}`, `\ref{orbitexampleapp}`): equal `(4, 6)` orbit bipartitions of same-orbit
  pairs, `propagateOrbitPair` on `(9,7)`-bipartition `{[3,1],[2,2],[2,1],[1,3],[1,0]}`, the four
  `3 × 6` orbit basis matrices $X_{\pi_1}, \dots, X_{\pi_4}$ for `(2,1)` at $n = 3$, and the
  $|\mathrm{Aut}| = 2$ multiplicity of `rawTupleOrbitHom` on $\pi_4$.
- **Section 5 & Appendices A & C** (`L1220–1235`, `\ref{fusespiders}`, `\ref{diagramexample}`,
  `\ref{diagramexampleapp}`, `\ref{deepsetsexample}`): coarsenings of `{[1,1],[1,0]}`, spider fusion
  on `(5,4)`-bipartition `{[2,1],[2,2],[1,1]}` with `(1,2,1)` yielding `{[3,2],[2,2]}`, the four
  `3 × 6` diagram basis matrices $D_{\pi_1}, \dots, D_{\pi_4}$ for `(2,1)` at $n = 3$,
  double-counting in `rawTupleDiagramHom`, and the Deep Sets characterization
  $\lambda_1 I_n + \lambda_2 \mathbf{1}\mathbf{1}^\top$ for $n > 1$.
- **Section 6** (`L1456–1488`): the unrolled `3 × 9` weight matrix for `(2,1)` at $n = 3$.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276 TensorProduct

/-! ### Helper Constructors for Concrete Bipartitions -/

/-- The `(2, 1)`-bipartition `π₁ = {[2, 1]}` from Example `\ref{orbitexample}` (`orbit21diags`). -/
def bp21_1 : Bipartition 2 1 where
  parts := {(2, 1)}
  parts_ne_zero := by simp
  sum_fst := by decide
  sum_snd := by decide

/-- The `(2, 1)`-bipartition `π₂ = {[2, 0], [0, 1]}` from Example `\ref{orbitexample}`. -/
def bp21_2 : Bipartition 2 1 where
  parts := {(2, 0), (0, 1)}
  parts_ne_zero := by simp
  sum_fst := by decide
  sum_snd := by decide

/-- The `(2, 1)`-bipartition `π₃ = {[1, 1], [1, 0]}` from Example `\ref{orbitexample}`. -/
def bp21_3 : Bipartition 2 1 where
  parts := {(1, 1), (1, 0)}
  parts_ne_zero := by simp
  sum_fst := by decide
  sum_snd := by decide

/-- The `(2, 1)`-bipartition `π₄ = {[1, 0], [1, 0], [0, 1]}` from Example `\ref{orbitexample}`. -/
def bp21_4 : Bipartition 2 1 where
  parts := {(1, 0), (1, 0), (0, 1)}
  parts_ne_zero := by simp
  sum_fst := by decide
  sum_snd := by decide

/-- The `(1, 1)`-bipartition `{[1, 1]}` from Example `\ref{deepsetsexample}` (`diagram11diags`). -/
def bp11_1 : Bipartition 1 1 where
  parts := {(1, 1)}
  parts_ne_zero := by simp
  sum_fst := by decide
  sum_snd := by decide

/-- The `(1, 1)`-bipartition `{[1, 0], [0, 1]}` from Example `\ref{deepsetsexample}`. -/
def bp11_2 : Bipartition 1 1 where
  parts := {(1, 0), (0, 1)}
  parts_ne_zero := by simp
  sum_fst := by decide
  sum_snd := by decide

/-! ### Section 3: Symmetric Group Action on $S[n]^k$ -/

/-- **Section 3 Example (`L545–550`)**: applying the 3-cycle `(1 3 2)` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`) to
`(1,1,1,2,3,3) ∈ S[3]^6` produces `(3,3,3,1,2,2)`, which reorders to `(1,2,2,3,3,3)`. -/
theorem sec3_perm_action_example :
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := ![2, 0, 1]
        invFun := ![1, 2, 0]
        left_inv := by decide
        right_inv := by decide }
    let s : Sym (Fin 3) 6 := Sym.ofFn ![0, 0, 0, 1, 2, 2]
    σ • s = Sym.ofFn ![0, 1, 1, 2, 2, 2] := by
  intro σ s
  apply Sym.coe_injective
  ext c
  change Multiset.count c (Multiset.map σ (s : Multiset (Fin 3))) =
    Multiset.count c ((Sym.ofFn ![0, 1, 1, 2, 2, 2] : Sym (Fin 3) 6) : Multiset (Fin 3))
  rw [Sym.coe_ofFn, Sym.coe_ofFn, Multiset.map_coe, Multiset.coe_count, Multiset.coe_count]
  fin_cases c <;> decide

/-- Stars-and-bars dimensions for $S[3]^2$ and $S[3]^1$ (`L535–537`, `L1060–1061`). -/
theorem sec3_stars_and_bars_dims :
    Fintype.card (Sym (Fin 3) 2) = 6 ∧ Fintype.card (Sym (Fin 3) 1) = 3 := by
  decide

/-! ### Section 4: Orbit Bipartitions, Propagation, and $3 \times 6$ Orbit Basis Matrices -/

/-- **Examples `\ref{orbitdiagex}` & `\ref{orbitdiagex2}` (`L793–808`, `L881–906`)**: for
$l = 6, k = 4, n = 3$, the pairs `([1,1,1,2,3,3], [1,1,2,3])` and `([1,2,2,3,3,3], [1,2,3,3])` in
$S[3]^6 \times S[3]^4$ lie in the same $S_3$-orbit (under `(1 3 2)`) and induce the identical
`(4, 6)`-bipartition `{[2, 3], [1, 1], [1, 2]}`. -/
theorem sec4_orbit_bipartition_same_orbit :
    let p₁ : Sym (Fin 3) 6 × Sym (Fin 3) 4 :=
      (Sym.ofFn ![0, 0, 0, 1, 2, 2], Sym.ofFn ![0, 0, 1, 2])
    let p₂ : Sym (Fin 3) 6 × Sym (Fin 3) 4 :=
      (Sym.ofFn ![0, 1, 1, 2, 2, 2], Sym.ofFn ![0, 1, 2, 2])
    (∃ σ : Equiv.Perm (Fin 3), σ • p₁ = p₂) ∧
      (orbitBipartition p₁).parts = {(2, 3), (1, 1), (1, 2)} ∧
      orbitBipartition p₁ = orbitBipartition p₂ := by
  intro p₁ p₂
  let π : Bipartition 4 6 :=
    { parts := {(2, 3), (1, 1), (1, 2)}
      parts_ne_zero := by simp
      sum_fst := by decide
      sum_snd := by decide }
  let f : Fin 3 → ℕ × ℕ := ![(2, 3), (1, 1), (1, 2)]
  have hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts := by decide
  let v₁ : Fin 3 ↪ Fin 3 := ⟨![0, 1, 2], by decide⟩
  let v₂ : Fin 3 ↪ Fin 3 := ⟨![2, 0, 1], by decide⟩
  have hp₁ : propagateOrbitPair 4 6 f hf v₁ = p₁ := by
    refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
      (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
    · fin_cases c
      · change Multiset.count (v₁ 0) (propagateOrbitPair 4 6 f hf v₁).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v₁ 1) (propagateOrbitPair 4 6 f hf v₁).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v₁ 2) (propagateOrbitPair 4 6 f hf v₁).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
    · fin_cases c
      · change Multiset.count (v₁ 0) (propagateOrbitPair 4 6 f hf v₁).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v₁ 1) (propagateOrbitPair 4 6 f hf v₁).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v₁ 2) (propagateOrbitPair 4 6 f hf v₁).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
  have hp₂ : propagateOrbitPair 4 6 f hf v₂ = p₂ := by
    refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
      (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
    · fin_cases c
      · change Multiset.count (v₂ 1) (propagateOrbitPair 4 6 f hf v₂).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v₂ 2) (propagateOrbitPair 4 6 f hf v₂).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v₂ 0) (propagateOrbitPair 4 6 f hf v₂).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
    · fin_cases c
      · change Multiset.count (v₂ 1) (propagateOrbitPair 4 6 f hf v₂).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v₂ 2) (propagateOrbitPair 4 6 f hf v₂).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v₂ 0) (propagateOrbitPair 4 6 f hf v₂).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
  have horb₁ : orbitBipartition p₁ = π := by
    rw [← hp₁]; exact orbitBipartition_propagateOrbitPair f hf v₁
  have horb₂ : orbitBipartition p₂ = π := by
    rw [← hp₂]; exact orbitBipartition_propagateOrbitPair f hf v₂
  have heq : orbitBipartition p₁ = orbitBipartition p₂ := horb₁.trans horb₂.symm
  have hmem : ∃ σ : Equiv.Perm (Fin 3), σ • p₁ = p₂ :=
    (orbitBipartition_eq_iff_mem_orbit p₂ p₁).mp heq.symm
  exact ⟨hmem, congrArg Bipartition.parts horb₁, heq⟩

/-- **Example `\ref{orbittuple1}` & `L1024–1036`**: propagating `(6, 2, 3, 1, 4)` (0-indexed
`(5, 1, 2, 0, 3)`) along the `(9, 7)`-bipartition `{[3,1], [2,2], [2,1], [1,3], [1,0]}` yields
`([1,1,1,2,2,3,6], [1,2,2,3,3,4,6,6,6])`, whose entry in `X_π` is `1`. -/
theorem sec4_propagateOrbitPair_example :
    let π : Bipartition 9 7 :=
      { parts := {(3, 1), (2, 2), (2, 1), (1, 3), (1, 0)}
        parts_ne_zero := by simp
        sum_fst := by decide
        sum_snd := by decide }
    let f : Fin 5 → ℕ × ℕ := ![(3, 1), (2, 2), (2, 1), (1, 3), (1, 0)]
    have hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts := by decide
    let v : Fin 5 ↪ Fin 6 := ⟨![5, 1, 2, 0, 3], by decide⟩
    let I : Sym (Fin 6) 7 := Sym.ofFn ![0, 0, 0, 1, 1, 2, 5]
    let J : Sym (Fin 6) 9 := Sym.ofFn ![0, 1, 1, 2, 2, 3, 5, 5, 5]
    propagateOrbitPair 9 7 f hf v = (I, J) ∧
      LinearMap.toMatrix (symStdBasis 6 9) (symStdBasis 6 7)
        (orbitBasisHom 6 9 7 ⟨π, by decide⟩).toLinearMap I J = 1 := by
  intro π f hf v I J
  have hprop : propagateOrbitPair 9 7 f hf v = (I, J) := by
    refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
      (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
    · fin_cases c
      · change Multiset.count (v 3) (propagateOrbitPair 9 7 f hf v).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v 1) (propagateOrbitPair 9 7 f hf v).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v 2) (propagateOrbitPair 9 7 f hf v).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v 4) (propagateOrbitPair 9 7 f hf v).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (4 : Fin 6) (propagateOrbitPair 9 7 f hf v).1.1 = _
        rw [count_fst_propagateOrbitPair_of_notMem f hf v (by decide), Sym.coe_ofFn,
          Multiset.coe_count]; decide
      · change Multiset.count (v 0) (propagateOrbitPair 9 7 f hf v).1.1 = _
        rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
    · fin_cases c
      · change Multiset.count (v 3) (propagateOrbitPair 9 7 f hf v).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v 1) (propagateOrbitPair 9 7 f hf v).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v 2) (propagateOrbitPair 9 7 f hf v).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (v 4) (propagateOrbitPair 9 7 f hf v).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
      · change Multiset.count (4 : Fin 6) (propagateOrbitPair 9 7 f hf v).2.1 = _
        rw [count_snd_propagateOrbitPair_of_notMem f hf v (by decide), Sym.coe_ofFn,
          Multiset.coe_count]; decide
      · change Multiset.count (v 0) (propagateOrbitPair 9 7 f hf v).2.1 = _
        rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; decide
  refine ⟨hprop, ?_⟩
  rw [toMatrix_orbitBasisHom]
  have horb : orbitBipartition (I, J) = π := by
    rw [← hprop]; exact orbitBipartition_propagateOrbitPair f hf v
  simp [horb]

private theorem sym_fin3_two_exists (J : Sym (Fin 3) 2) :
    ∃ a b : Fin 3, J = Sym.ofFn ![a, b] := by
  rcases J with ⟨l, hl⟩
  induction l using Quot.inductionOn with
  | _ xs =>
    rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hl
    exact ⟨a, b, Sym.coe_injective (by simp [Sym.coe_ofFn])⟩

private theorem count_sym_ofFn_one {n : ℕ} (a c : Fin n) :
    Multiset.count c ((Sym.ofFn ![a] : Sym (Fin n) 1) : Multiset (Fin n)) =
      if c = a then 1 else 0 := by
  rw [Sym.coe_ofFn, List.ofFn_succ, List.ofFn_zero, Multiset.coe_count, List.count_cons,
    List.count_nil]
  by_cases h : c = a <;> simp [h, Ne.symm]

private theorem count_sym_ofFn_two {n : ℕ} (a b c : Fin n) :
    Multiset.count c ((Sym.ofFn ![a, b] : Sym (Fin n) 2) : Multiset (Fin n)) =
      (if c = a then 1 else 0) + (if c = b then 1 else 0) := by
  rw [Sym.coe_ofFn, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, Multiset.coe_count,
    List.count_cons, List.count_cons, List.count_nil]
  by_cases hca : c = a <;> by_cases hcb : c = b <;> simp_all [Ne.symm]

private theorem hf1_bp21 :
    (List.ofFn (![(2, 1)] : Fin 1 → ℕ × ℕ) : Multiset (ℕ × ℕ)) = bp21_1.parts := by decide

private theorem hf2_bp21 :
    (List.ofFn (![(2, 0), (0, 1)] : Fin 2 → ℕ × ℕ) : Multiset (ℕ × ℕ)) = bp21_2.parts := by decide

private theorem hf3_bp21 :
    (List.ofFn (![(1, 1), (1, 0)] : Fin 2 → ℕ × ℕ) : Multiset (ℕ × ℕ)) = bp21_3.parts := by decide

private theorem hf4_bp21 :
    (List.ofFn (![(1, 0), (1, 0), (0, 1)] : Fin 3 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
      bp21_4.parts := by decide

private theorem orbitBipartition_fin3_cases (i a b : Fin 3) :
    (orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) = bp21_1 ↔ a = i ∧ b = i) ∧
    (orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) = bp21_2 ↔ a = b ∧ a ≠ i) ∧
    (orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) = bp21_3 ↔
      (a = i ∧ b ≠ i) ∨ (b = i ∧ a ≠ i)) ∧
    (orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) = bp21_4 ↔
      a ≠ i ∧ b ≠ i ∧ a ≠ b) := by
  have h1 : orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) = bp21_1 ↔ a = i ∧ b = i := by
    constructor
    · intro horb
      obtain ⟨v, hv⟩ := mem_range_propagateOrbitPair ⟨bp21_1, by decide⟩ ![(2, 1)] hf1_bp21 horb
      have hfst : ∀ c : Fin 3, Multiset.count c (propagateOrbitPair 2 1 ![(2, 1)] hf1_bp21 v).1.1 =
          Multiset.count c (Sym.ofFn ![i]).1 :=
        fun c => congrArg (fun p => Multiset.count c p.1.1) hv
      have hsnd : ∀ c : Fin 3, Multiset.count c (propagateOrbitPair 2 1 ![(2, 1)] hf1_bp21 v).2.1 =
          Multiset.count c (Sym.ofFn ![a, b]).1 :=
        fun c => congrArg (fun p => Multiset.count c p.2.1) hv
      have hvi : v 0 = i := by
        have h0 := hfst (v 0)
        rw [count_fst_propagateOrbitPair_apply] at h0
        simp only [Sym.val_eq_coe, Sym.coe_ofFn, Multiset.coe_count] at h0
        by_contra hne; simp [Ne.symm hne] at h0
      have h0 := hsnd (v 0)
      rw [count_snd_propagateOrbitPair_apply, hvi] at h0
      simp only [Sym.val_eq_coe, Sym.coe_ofFn, Multiset.coe_count] at h0
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
    · rintro ⟨rfl, rfl⟩
      let v : Fin 1 ↪ Fin 3 := ⟨![b], fun x y _ => Subsingleton.elim x y⟩
      have hp :
          propagateOrbitPair 2 1 ![(2, 1)] hf1_bp21 v = (Sym.ofFn ![b], Sym.ofFn ![b, b]) := by
        refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
          (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
        · by_cases hcb : c = b
          · subst hcb
            change Multiset.count (v 0) (propagateOrbitPair 2 1 ![(2, 1)] hf1_bp21 v).1.1 = _
            rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; simp
          · change Multiset.count c (propagateOrbitPair 2 1 ![(2, 1)] hf1_bp21 v).1.1 = _
            rw [count_fst_propagateOrbitPair_of_notMem _ _ v
                (by rintro ⟨x, hx⟩; fin_cases x; exact hcb hx.symm),
              Sym.coe_ofFn, Multiset.coe_count]; simp [Ne.symm hcb]
        · by_cases hcb : c = b
          · subst hcb
            change Multiset.count (v 0) (propagateOrbitPair 2 1 ![(2, 1)] hf1_bp21 v).2.1 = _
            rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; simp
          · change Multiset.count c (propagateOrbitPair 2 1 ![(2, 1)] hf1_bp21 v).2.1 = _
            rw [count_snd_propagateOrbitPair_of_notMem _ _ v
                (by rintro ⟨x, hx⟩; fin_cases x; exact hcb hx.symm),
              Sym.coe_ofFn, Multiset.coe_count]; simp [Ne.symm hcb]
      rw [← hp]; exact orbitBipartition_propagateOrbitPair _ hf1_bp21 v
  have h2 : orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) = bp21_2 ↔ a = b ∧ a ≠ i := by
    constructor
    · intro horb
      obtain ⟨v, hv⟩ :=
        mem_range_propagateOrbitPair ⟨bp21_2, by decide⟩ ![(2, 0), (0, 1)] hf2_bp21 horb
      have hfst : ∀ c : Fin 3,
          Multiset.count c (propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v).1.1 =
            Multiset.count c (Sym.ofFn ![i]).1 :=
        fun c => congrArg (fun p => Multiset.count c p.1.1) hv
      have hsnd : ∀ c : Fin 3,
          Multiset.count c (propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v).2.1 =
            Multiset.count c (Sym.ofFn ![a, b]).1 :=
        fun c => congrArg (fun p => Multiset.count c p.2.1) hv
      have hv1 : v 1 = i := by
        have h := hfst (v 1)
        rw [count_fst_propagateOrbitPair_apply] at h
        simp only [Sym.val_eq_coe, Sym.coe_ofFn, Multiset.coe_count] at h
        by_contra hne; simp [Ne.symm hne] at h
      have hv0_ne : v 0 ≠ i := hv1 ▸ v.injective.ne (by decide)
      have h0 := hsnd (v 0)
      rw [count_snd_propagateOrbitPair_apply] at h0
      simp only [Sym.val_eq_coe, Sym.coe_ofFn, Multiset.coe_count] at h0
      set u : Fin 3 := v 0
      clear_value u
      clear hfst hsnd hv hv1 v horb h1
      fin_cases u <;> fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
    · rintro ⟨rfl, hai⟩
      let v : Fin 2 ↪ Fin 3 := ⟨![a, i], fun x y hxy => by fin_cases x <;> fin_cases y <;> simp_all⟩
      have hp : propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v =
          (Sym.ofFn ![i], Sym.ofFn ![a, a]) := by
        refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
          (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
        · by_cases hci : c = i
          · subst hci
            change Multiset.count (v 1)
              (propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v).1.1 = _
            rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; simp
          · by_cases hca : c = a
            · subst hca
              change Multiset.count (v 0)
                (propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v).1.1 = _
              rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hci]
            · change Multiset.count c (propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v).1.1 = _
              rw [count_fst_propagateOrbitPair_of_notMem _ _ v
                  (by rintro ⟨x, hx⟩; fin_cases x
                      · exact hca hx.symm
                      · exact hci hx.symm),
                Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hci]
        · by_cases hca : c = a
          · subst hca
            change Multiset.count (v 0)
              (propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v).2.1 = _
            rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; simp
          · by_cases hci : c = i
            · subst hci
              change Multiset.count (v 1)
                (propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v).2.1 = _
              rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hca]
            · change Multiset.count c (propagateOrbitPair 2 1 ![(2, 0), (0, 1)] hf2_bp21 v).2.1 = _
              rw [count_snd_propagateOrbitPair_of_notMem _ _ v
                  (by rintro ⟨x, hx⟩; fin_cases x
                      · exact hca hx.symm
                      · exact hci hx.symm),
                Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hca]
      rw [← hp]; exact orbitBipartition_propagateOrbitPair _ hf2_bp21 v
  have h3 : orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) = bp21_3 ↔
      (a = i ∧ b ≠ i) ∨ (b = i ∧ a ≠ i) := by
    constructor
    · intro horb
      obtain ⟨v, hv⟩ :=
        mem_range_propagateOrbitPair ⟨bp21_3, by decide⟩ ![(1, 1), (1, 0)] hf3_bp21 horb
      have hfst : ∀ c : Fin 3,
          Multiset.count c (propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v).1.1 =
            Multiset.count c (Sym.ofFn ![i]).1 :=
        fun c => congrArg (fun p => Multiset.count c p.1.1) hv
      have hsnd : ∀ c : Fin 3,
          Multiset.count c (propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v).2.1 =
            Multiset.count c (Sym.ofFn ![a, b]).1 :=
        fun c => congrArg (fun p => Multiset.count c p.2.1) hv
      have hv0 : v 0 = i := by
        have h := hfst (v 0)
        rw [count_fst_propagateOrbitPair_apply] at h
        simp only [Sym.val_eq_coe, Sym.coe_ofFn, Multiset.coe_count] at h
        by_contra hne; simp [Ne.symm hne] at h
      have hv1_ne : v 1 ≠ i := hv0 ▸ v.injective.ne (by decide)
      have h0 := hsnd (v 0)
      have h1' := hsnd (v 1)
      rw [count_snd_propagateOrbitPair_apply, hv0] at h0
      rw [count_snd_propagateOrbitPair_apply] at h1'
      simp only [Sym.val_eq_coe, Sym.coe_ofFn, Multiset.coe_count] at h0 h1'
      set u : Fin 3 := v 1
      clear_value u
      clear hfst hsnd hv hv0 v horb h1 h2
      fin_cases u <;> fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
    · intro hor
      have hex : ∃ d : Fin 3, d ≠ i ∧ (Sym.ofFn ![a, b] : Sym (Fin 3) 2) = Sym.ofFn ![i, d] := by
        rcases hor with ⟨rfl, hbi⟩ | ⟨rfl, hai⟩
        · exact ⟨b, hbi, rfl⟩
        · refine ⟨a, hai, Sym.coe_injective ?_⟩
          rw [Sym.coe_ofFn, Sym.coe_ofFn]; exact Multiset.pair_comm a b
      rcases hex with ⟨d, hdi, hab⟩
      rw [hab]
      let v : Fin 2 ↪ Fin 3 := ⟨![i, d], fun x y hxy => by fin_cases x <;> fin_cases y <;> simp_all⟩
      have hp : propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v =
          (Sym.ofFn ![i], Sym.ofFn ![i, d]) := by
        refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
          (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
        · by_cases hci : c = i
          · subst hci
            change Multiset.count (v 0)
              (propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v).1.1 = _
            rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; simp
          · by_cases hcd : c = d
            · subst hcd
              change Multiset.count (v 1)
                (propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v).1.1 = _
              rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hci]
            · change Multiset.count c (propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v).1.1 = _
              rw [count_fst_propagateOrbitPair_of_notMem _ _ v
                  (by rintro ⟨x, hx⟩; fin_cases x
                      · exact hci hx.symm
                      · exact hcd hx.symm),
                Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hci]
        · by_cases hci : c = i
          · subst hci
            change Multiset.count (v 0)
              (propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v).2.1 = _
            rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
            simp [hdi.symm]
          · by_cases hcd : c = d
            · subst hcd
              change Multiset.count (v 1)
                (propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v).2.1 = _
              rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hci]
            · change Multiset.count c (propagateOrbitPair 2 1 ![(1, 1), (1, 0)] hf3_bp21 v).2.1 = _
              rw [count_snd_propagateOrbitPair_of_notMem _ _ v
                  (by rintro ⟨x, hx⟩; fin_cases x
                      · exact hci hx.symm
                      · exact hcd hx.symm),
                Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hci, Ne.symm hcd]
      rw [← hp]; exact orbitBipartition_propagateOrbitPair _ hf3_bp21 v
  have h4 : orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) = bp21_4 ↔
      a ≠ i ∧ b ≠ i ∧ a ≠ b := by
    constructor
    · intro horb
      by_cases h1c : a = i ∧ b = i
      · rw [h1.mpr h1c] at horb; exact absurd (congrArg Bipartition.parts horb) (by decide)
      by_cases h2c : a = b ∧ a ≠ i
      · rw [h2.mpr h2c] at horb; exact absurd (congrArg Bipartition.parts horb) (by decide)
      by_cases h3c : (a = i ∧ b ≠ i) ∨ (b = i ∧ a ≠ i)
      · rw [h3.mpr h3c] at horb; exact absurd (congrArg Bipartition.parts horb) (by decide)
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
    · rintro ⟨hai, hbi, hab⟩
      let v : Fin 3 ↪ Fin 3 :=
        ⟨![a, b, i], fun x y hxy => by fin_cases x <;> fin_cases y <;> simp_all⟩
      have hp : propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v =
          (Sym.ofFn ![i], Sym.ofFn ![a, b]) := by
        refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
          (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
        · by_cases hci : c = i
          · subst hci
            change Multiset.count (v 2)
              (propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v).1.1 = _
            rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; simp
          · by_cases hca : c = a
            · subst hca
              change Multiset.count (v 0)
                (propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v).1.1 = _
              rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hci]
            · by_cases hcb : c = b
              · subst hcb
                change Multiset.count (v 1)
                  (propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v).1.1 = _
                rw [count_fst_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
                simp [Ne.symm hci]
              · change Multiset.count c
                  (propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v).1.1 = _
                rw [count_fst_propagateOrbitPair_of_notMem _ _ v
                    (by rintro ⟨x, hx⟩; fin_cases x
                        · exact hca hx.symm
                        · exact hcb hx.symm
                        · exact hci hx.symm),
                  Sym.coe_ofFn, Multiset.coe_count]
                simp [Ne.symm hci]
        · by_cases hca : c = a
          · subst hca
            change Multiset.count (v 0)
              (propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v).2.1 = _
            rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]; simp [hab]
          · by_cases hcb : c = b
            · subst hcb
              change Multiset.count (v 1)
                (propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v).2.1 = _
              rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
              simp [Ne.symm hca]
            · by_cases hci : c = i
              · subst hci
                change Multiset.count (v 2)
                  (propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v).2.1 = _
                rw [count_snd_propagateOrbitPair_apply, Sym.coe_ofFn, Multiset.coe_count]
                simp [Ne.symm hca, Ne.symm hcb]
              · change Multiset.count c
                  (propagateOrbitPair 2 1 ![(1, 0), (1, 0), (0, 1)] hf4_bp21 v).2.1 = _
                rw [count_snd_propagateOrbitPair_of_notMem _ _ v
                    (by rintro ⟨x, hx⟩; fin_cases x
                        · exact hca hx.symm
                        · exact hcb hx.symm
                        · exact hci hx.symm),
                  Sym.coe_ofFn, Multiset.coe_count]
                simp [Ne.symm hca, Ne.symm hcb]
      rw [← hp]; exact orbitBipartition_propagateOrbitPair _ hf4_bp21 v
  exact ⟨h1, h2, h3, h4⟩

private theorem sym_fin3_pair_eq_iff (x y u w : Fin 3) :
    (Sym.ofFn ![x, y] : Sym (Fin 3) 2) = Sym.ofFn ![u, w] ↔
      (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  constructor
  · intro h
    have hc := fun c =>
      congrArg (fun s : Sym (Fin 3) 2 => Multiset.count c (s : Multiset (Fin 3))) h
    simp only [Sym.coe_ofFn, Multiset.coe_count, List.ofFn_succ, List.ofFn_zero, List.count_cons,
      List.count_nil] at hc
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases w <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Sym.coe_injective; rw [Sym.coe_ofFn, Sym.coe_ofFn]; exact Multiset.pair_comm x y

/-- **Examples `\ref{orbitexample}` & `\ref{orbitexampleapp}` (`L1043–1087`, `L2550–2679`)**:
the orbit basis matrices $X_{\pi_1}, X_{\pi_2}, X_{\pi_3}, X_{\pi_4}$ in
$\Hom_{S_3}(S^2(\mathbb{R}^3), S^1(\mathbb{R}^3))$ match the `3 × 6` matrices in
Example `\ref{orbitexampleapp}` (`L2612–2656`). -/
theorem sec4_orbitexample_matrices (i : Fin 3) (J : Sym (Fin 3) 2) :
    let I : Sym (Fin 3) 1 := Sym.ofFn ![i]
    let M (π : Bipartition 2 1) (h : π.parts.card ≤ 3) : ℝ :=
      LinearMap.toMatrix (symStdBasis 3 2) (symStdBasis 3 1)
        (orbitBasisHom 3 2 1 ⟨π, h⟩).toLinearMap I J
    M bp21_1 (by decide) = (if J = Sym.ofFn ![i, i] then 1 else 0) ∧
    M bp21_2 (by decide) = (if ∃ j : Fin 3, j ≠ i ∧ J = Sym.ofFn ![j, j] then 1 else 0) ∧
    M bp21_3 (by decide) = (if ∃ j : Fin 3, j ≠ i ∧ J = Sym.ofFn ![i, j] then 1 else 0) ∧
    M bp21_4 (by decide) =
      (if ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ J = Sym.ofFn ![j, k] then 1 else 0) := by
  dsimp only
  simp only [toMatrix_orbitBasisHom]
  obtain ⟨a, b, rfl⟩ := sym_fin3_two_exists J
  obtain ⟨h1, h2, h3, h4⟩ := orbitBipartition_fin3_cases i a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [h1, sym_fin3_pair_eq_iff]; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
  · simp only [h2, sym_fin3_pair_eq_iff]; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
  · simp only [h3, sym_fin3_pair_eq_iff]; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
  · simp only [h4, sym_fin3_pair_eq_iff]
    by_cases h : a ≠ i ∧ b ≠ i ∧ a ≠ b
    · have hR : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
          ((a = j ∧ b = k) ∨ (a = k ∧ b = j)) :=
        ⟨a, b, h.1, h.2.1, h.2.2, Or.inl ⟨rfl, rfl⟩⟩
      split_ifs; rfl
    · have hR : ¬∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
          ((a = j ∧ b = k) ∨ (a = k ∧ b = j)) := by
        rintro ⟨j, k, hji, hki, hjk, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> tauto
      split_ifs; rfl

/-- **Section 4 / Appendix A Automorphism Multiplicity**: for $\pi_4 = \{[1, 0], [1, 0], [0, 1]\}$,
`rawTupleOrbitHom` sums over all `3! = 6` injective `3`-tuples, yielding `2 • orbitBasisHom`
because swapping the two `[1, 0]` spiders fixes `(I, J)`, whereas `tupleOrbitHom` deduplicates
the image and equals `orbitBasisHom`. -/
theorem sec4_rawTupleOrbitHom_multiplicity :
    ∀ hf : (List.ofFn (![(1, 0), (1, 0), (0, 1)] : Fin 3 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
        bp21_4.parts,
      rawTupleOrbitHom ⟨bp21_4, by decide⟩ ![(1, 0), (1, 0), (0, 1)] hf =
        (2 : ℝ) • orbitBasisHom 3 2 1 ⟨bp21_4, by decide⟩ ∧
      tupleOrbitHom ⟨bp21_4, by decide⟩ ![(1, 0), (1, 0), (0, 1)] hf =
        orbitBasisHom 3 2 1 ⟨bp21_4, by decide⟩ := by
  intro hf
  refine ⟨?_, tupleOrbitHom_eq_orbitBasisHom ⟨bp21_4, by decide⟩ _ hf⟩
  rw [rawTupleOrbitHom_eq_card_stabilizer_smul]
  have hcard :
      Fintype.card {τ : Equiv.Perm (Fin 3) //
        (![(1, 0), (1, 0), (0, 1)] : Fin 3 → ℕ × ℕ) ∘ τ = ![(1, 0), (1, 0), (0, 1)]} = 2 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun τ => funext_iff)]
    decide
  rw [hcard]
  norm_cast

/-! ### Section 5: Coarsening, Spider Fusion, $3 \times 6$ Diagram Matrices, and Deep Sets -/

/-- **Section 5 Coarsening Example (`L1220–1235`)**: the coarsenings $\pi_3 \preceq \theta$ of
$\pi_3 = \{[1, 1], [1, 0]\}$ are $\pi_3$ itself and $\pi_1 = \{[2, 1]\}$. -/
theorem sec5_coarsening_example (θ : Bipartition 2 1) :
    bp21_3 ≤ θ ↔ θ = bp21_3 ∨ θ = bp21_1 := by
  constructor
  · intro hle
    have hle2 : θ.parts.card ≤ 2 := Bipartition.card_le_of_refines hle
    have hpos : 0 < θ.parts.card := by
      by_contra h0
      have hemp : θ.parts = 0 := Multiset.card_eq_zero.mp (by omega)
      have hs := θ.sum_fst
      rw [hemp] at hs
      simp at hs
    rcases (show θ.parts.card = 1 ∨ θ.parts.card = 2 by omega) with h1 | h2
    · right
      obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp h1
      have hs1 := θ.sum_fst
      have hs2 := θ.sum_snd
      rw [hp, Multiset.map_singleton, Multiset.sum_singleton] at hs1 hs2
      have hp_eq : p = (2, 1) := Prod.ext hs1 hs2
      subst hp_eq
      exact Bipartition.ext hp
    · left
      exact (eq_of_le_of_card_eq hle h2).symm
  · rintro (rfl | rfl)
    · exact le_rfl
    · refine ⟨{bp21_3.parts}, fun g hg => ?_, by simp, ?_⟩
      · rw [Multiset.mem_singleton] at hg
        subst hg
        decide
      · simp only [Multiset.map_singleton]
        decide

/-- **Figure `\ref{fusespiders}` (`L1301–1315`)**: labelling the `(5, 4)`-bipartition
`{[2,1], [2,2], [1,1]}` with `(1, 2, 1)` (0-indexed `(0, 1, 0)`) fuses the two `0`-spiders into
`[3, 2]`, producing the `(5, 4)`-bipartition `{[3, 2], [2, 2]}`. -/
theorem sec5_fuseSpiders_example :
    let π : Bipartition 5 4 :=
      { parts := {(2, 1), (2, 2), (1, 1)}
        parts_ne_zero := by simp
        sum_fst := by decide
        sum_snd := by decide }
    let f : Fin 3 → ℕ × ℕ := ![(2, 1), (2, 2), (1, 1)]
    have hf : (List.ofFn f : Multiset (ℕ × ℕ)) = π.parts := by decide
    let v : Fin 3 → Fin 3 := ![0, 1, 0]
    (orbitBipartition (propagateDiagramPair f hf v)).parts = {(3, 2), (2, 2)} := by
  intro π f hf v
  let π' : Bipartition 5 4 :=
    { parts := {(3, 2), (2, 2)}
      parts_ne_zero := by simp
      sum_fst := by decide
      sum_snd := by decide }
  let f' : Fin 2 → ℕ × ℕ := ![(3, 2), (2, 2)]
  have hf' : (List.ofFn f' : Multiset (ℕ × ℕ)) = π'.parts := by decide
  let w : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
  have hsame : propagateDiagramPair f hf v = propagateOrbitPair 5 4 f' hf' w := by
    refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
      (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
    · rw [count_fst_propagateDiagramPair]
      fin_cases c
      · change _ = Multiset.count (w 0) (propagateOrbitPair 5 4 f' hf' w).1.1
        rw [count_fst_propagateOrbitPair_apply]; decide
      · change _ = Multiset.count (w 1) (propagateOrbitPair 5 4 f' hf' w).1.1
        rw [count_fst_propagateOrbitPair_apply]; decide
      · change _ = Multiset.count (2 : Fin 3) (propagateOrbitPair 5 4 f' hf' w).1.1
        rw [count_fst_propagateOrbitPair_of_notMem _ _ w (by decide)]; decide
    · rw [count_snd_propagateDiagramPair]
      fin_cases c
      · change _ = Multiset.count (w 0) (propagateOrbitPair 5 4 f' hf' w).2.1
        rw [count_snd_propagateOrbitPair_apply]; decide
      · change _ = Multiset.count (w 1) (propagateOrbitPair 5 4 f' hf' w).2.1
        rw [count_snd_propagateOrbitPair_apply]; decide
      · change _ = Multiset.count (2 : Fin 3) (propagateOrbitPair 5 4 f' hf' w).2.1
        rw [count_snd_propagateOrbitPair_of_notMem _ _ w (by decide)]; decide
  rw [hsame, orbitBipartition_propagateOrbitPair]

/-- **Examples `\ref{diagramexample}` & `\ref{diagramexampleapp}` (`L1364–1402`, `L2681–2827`)**:
the four `3 × 6` diagram basis matrices $D_{\pi_1}, D_{\pi_2}, D_{\pi_3}, D_{\pi_4}$ match
Example `\ref{diagramexampleapp}` (`L2759–2803`) and yield the linear combination matrix
`\ref{diagweightmatex}` (`L1393–1398`). -/
theorem sec5_diagramexample_matrices (i : Fin 3) (J : Sym (Fin 3) 2) :
    let I : Sym (Fin 3) 1 := Sym.ofFn ![i]
    let D (π : Bipartition 2 1) (h : π.parts.card ≤ 3) : ℝ :=
      LinearMap.toMatrix (symStdBasis 3 2) (symStdBasis 3 1)
        (diagramBasisHom 3 2 1 ⟨π, h⟩).toLinearMap I J
    D bp21_1 (by decide) = (if J = Sym.ofFn ![i, i] then 1 else 0) ∧
    D bp21_2 (by decide) = (if ∃ j : Fin 3, J = Sym.ofFn ![j, j] then 1 else 0) ∧
    D bp21_3 (by decide) = (if ∃ j : Fin 3, J = Sym.ofFn ![i, j] then 1 else 0) ∧
    D bp21_4 (by decide) = 1 := by
  dsimp only
  simp only [diagramBasisHom_apply]
  obtain ⟨a, b, rfl⟩ := sym_fin3_two_exists J
  have heq_pair : ∀ (x y u w : Fin 3),
      (Sym.ofFn ![x, y] : Sym (Fin 3) 2) = Sym.ofFn ![u, w] ↔
        ∀ c : Fin 3, (if c = x then 1 else 0) + (if c = y then 1 else 0) =
          (if c = u then 1 else 0) + (if c = w then 1 else 0) := fun x y u w => by
    constructor
    · intro h c
      have hc := congrArg (fun s : Sym (Fin 3) 2 => Multiset.count c (s : Multiset (Fin 3))) h
      rw [count_sym_ofFn_two, count_sym_ofFn_two] at hc
      exact hc
    · intro h
      apply Sym.coe_injective
      ext c
      rw [count_sym_ofFn_two, count_sym_ofFn_two]
      exact h c
  have h1 : bp21_1 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) ↔
      (Sym.ofFn ![a, b] : Sym (Fin 3) 2) = Sym.ofFn ![i, i] := by
    rw [← mem_range_propagateDiagramPair_iff _ hf1_bp21]
    constructor
    · rintro ⟨v, hv⟩
      have hfst : ∀ c : Fin 3,
          (Finset.univ.filter fun x : Fin 1 => v x = c).card * 1 = if c = i then 1 else 0 :=
        fun c => by
          have hc := congrArg (fun p => Multiset.count c (p.1 : Multiset (Fin 3))) hv
          rw [count_fst_propagateDiagramPair, count_sym_ofFn_one] at hc
          simpa using hc
      have hsnd : ∀ c : Fin 3,
          (Finset.univ.filter fun x : Fin 1 => v x = c).card * 2 =
            (if c = a then 1 else 0) + (if c = b then 1 else 0) :=
        fun c => by
          have hc := congrArg (fun p => Multiset.count c (p.2 : Multiset (Fin 3))) hv
          rw [count_snd_propagateDiagramPair, count_sym_ofFn_two] at hc
          simpa using hc
      rw [heq_pair]
      clear hv
      fin_cases i <;> fin_cases a <;> fin_cases b <;> revert v <;> decide
    · rintro h
      refine ⟨![i], Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_)) (h ▸ ?_)⟩
      · rw [count_fst_propagateDiagramPair, count_sym_ofFn_one]
        fin_cases i <;> fin_cases c <;> decide
      · apply Sym.coe_injective
        ext c
        rw [count_snd_propagateDiagramPair, count_sym_ofFn_two]
        fin_cases i <;> fin_cases c <;> decide
  have h2 : bp21_2 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) ↔
      ∃ j : Fin 3, (Sym.ofFn ![a, b] : Sym (Fin 3) 2) = Sym.ofFn ![j, j] := by
    rw [← mem_range_propagateDiagramPair_iff _ hf2_bp21]
    constructor
    · rintro ⟨v, hv⟩
      have hfst : ∀ c : Fin 3,
          ∑ x ∈ Finset.univ.filter (fun x : Fin 2 => v x = c), (![(2, 0), (0, 1)] x).2 =
            if c = i then 1 else 0 := fun c => by
        have hc := congrArg (fun p => Multiset.count c (p.1 : Multiset (Fin 3))) hv
        rw [count_fst_propagateDiagramPair, count_sym_ofFn_one] at hc
        exact hc
      have hsnd : ∀ c : Fin 3,
          ∑ x ∈ Finset.univ.filter (fun x : Fin 2 => v x = c), (![(2, 0), (0, 1)] x).1 =
            (if c = a then 1 else 0) + (if c = b then 1 else 0) := fun c => by
        have hc := congrArg (fun p => Multiset.count c (p.2 : Multiset (Fin 3))) hv
        rw [count_snd_propagateDiagramPair, count_sym_ofFn_two] at hc
        exact hc
      simp_rw [heq_pair]
      clear hv
      fin_cases i <;> fin_cases a <;> fin_cases b <;> revert v <;> decide
    · rintro ⟨j, hj⟩
      refine ⟨![j, i], Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_)) (hj ▸ ?_)⟩
      · rw [count_fst_propagateDiagramPair, count_sym_ofFn_one]
        fin_cases i <;> fin_cases j <;> fin_cases c <;> decide
      · apply Sym.coe_injective
        ext c
        rw [count_snd_propagateDiagramPair, count_sym_ofFn_two]
        fin_cases i <;> fin_cases j <;> fin_cases c <;> decide
  have h3 : bp21_3 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) ↔
      ∃ j : Fin 3, (Sym.ofFn ![a, b] : Sym (Fin 3) 2) = Sym.ofFn ![i, j] := by
    rw [← mem_range_propagateDiagramPair_iff _ hf3_bp21]
    constructor
    · rintro ⟨v, hv⟩
      have hfst : ∀ c : Fin 3,
          ∑ x ∈ Finset.univ.filter (fun x : Fin 2 => v x = c), (![(1, 1), (1, 0)] x).2 =
            if c = i then 1 else 0 := fun c => by
        have hc := congrArg (fun p => Multiset.count c (p.1 : Multiset (Fin 3))) hv
        rw [count_fst_propagateDiagramPair, count_sym_ofFn_one] at hc
        exact hc
      have hsnd : ∀ c : Fin 3,
          ∑ x ∈ Finset.univ.filter (fun x : Fin 2 => v x = c), (![(1, 1), (1, 0)] x).1 =
            (if c = a then 1 else 0) + (if c = b then 1 else 0) := fun c => by
        have hc := congrArg (fun p => Multiset.count c (p.2 : Multiset (Fin 3))) hv
        rw [count_snd_propagateDiagramPair, count_sym_ofFn_two] at hc
        exact hc
      simp_rw [heq_pair]
      clear hv
      fin_cases i <;> fin_cases a <;> fin_cases b <;> revert v <;> decide
    · rintro ⟨j, hj⟩
      refine ⟨![i, j], Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_)) (hj ▸ ?_)⟩
      · rw [count_fst_propagateDiagramPair, count_sym_ofFn_one]
        fin_cases i <;> fin_cases j <;> fin_cases c <;> decide
      · apply Sym.coe_injective
        ext c
        rw [count_snd_propagateDiagramPair, count_sym_ofFn_two]
        fin_cases i <;> fin_cases j <;> fin_cases c <;> decide
  have h4 : bp21_4 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![a, b]) := by
    rw [← mem_range_propagateDiagramPair_iff _ hf4_bp21]
    refine ⟨![a, b, i], Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
      (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))⟩
    · rw [count_fst_propagateDiagramPair, count_sym_ofFn_one]
      fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    · rw [count_snd_propagateDiagramPair, count_sym_ofFn_two]
      fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  refine ⟨?_, ?_, ?_, toMatrix_diagramElemHom_of_le 3 2 1 h4⟩
  · split_ifs with h
    · exact toMatrix_diagramElemHom_of_le 3 2 1 (h1.mpr h)
    · exact toMatrix_diagramElemHom_of_not_le 3 2 1 (fun hm => h (h1.mp hm))
  · split_ifs with h
    · exact toMatrix_diagramElemHom_of_le 3 2 1 (h2.mpr h)
    · exact toMatrix_diagramElemHom_of_not_le 3 2 1 (fun hm => h (h2.mp hm))
  · split_ifs with h
    · exact toMatrix_diagramElemHom_of_le 3 2 1 (h3.mpr h)
    · exact toMatrix_diagramElemHom_of_not_le 3 2 1 (fun hm => h (h3.mp hm))

/-- **Section 5 / Appendix A Double-Counting Counterexample**: for
$\pi_4 = \{[1, 0], [1, 0], [0, 1]\}$, `rawTupleDiagramHom` has `(0, (1, 2))`-entry `2` instead of
`1` (`README.md#formalization-notes` Item 3), whereas `diagramBasisHom` has entry `1`. -/
theorem sec5_rawTupleDiagramHom_double_count :
    ∀ hf : (List.ofFn (![(1, 0), (1, 0), (0, 1)] : Fin 3 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
        bp21_4.parts,
      LinearMap.toMatrix (symStdBasis 3 2) (symStdBasis 3 1)
        (rawTupleDiagramHom ⟨bp21_4, by decide⟩ ![(1, 0), (1, 0), (0, 1)] hf).toLinearMap
        (Sym.ofFn ![0]) (Sym.ofFn ![1, 2]) = 2 ∧
      LinearMap.toMatrix (symStdBasis 3 2) (symStdBasis 3 1)
        (diagramBasisHom 3 2 1 ⟨bp21_4, by decide⟩).toLinearMap
        (Sym.ofFn ![0]) (Sym.ofFn ![1, 2]) = 1 := by
  intro hf
  have hp_iff : ∀ v : Fin 3 → Fin 3,
      propagateDiagramPair ![(1, 0), (1, 0), (0, 1)] hf v = (Sym.ofFn ![0], Sym.ofFn ![1, 2]) ↔
        ∀ c : Fin 3,
          (∑ x ∈ Finset.univ.filter (fun x : Fin 3 => v x = c),
            (![(1, 0), (1, 0), (0, 1)] x).2 = if c = 0 then 1 else 0) ∧
          (∑ x ∈ Finset.univ.filter (fun x : Fin 3 => v x = c),
            (![(1, 0), (1, 0), (0, 1)] x).1 =
              (if c = 1 then 1 else 0) + (if c = 2 then 1 else 0)) :=
    fun v => by
      constructor
      · intro h c
        refine ⟨?_, ?_⟩
        · have hc := congrArg (fun p => Multiset.count c (p.1 : Multiset (Fin 3))) h
          rw [count_fst_propagateDiagramPair, count_sym_ofFn_one] at hc
          exact hc
        · have hc := congrArg (fun p => Multiset.count c (p.2 : Multiset (Fin 3))) h
          rw [count_snd_propagateDiagramPair, count_sym_ofFn_two] at hc
          exact hc
      · intro h
        refine Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
          (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
        · rw [count_fst_propagateDiagramPair, count_sym_ofFn_one]
          exact (h c).1
        · rw [count_snd_propagateDiagramPair, count_sym_ofFn_two]
          exact (h c).2
  refine ⟨?_, ?_⟩
  · rw [toMatrix_rawTupleDiagramHom_eq_fiber_card]
    have hcard :
        Fintype.card { v : Fin 3 → Fin 3 //
          propagateDiagramPair ![(1, 0), (1, 0), (0, 1)] hf v =
            (Sym.ofFn ![0], Sym.ofFn ![1, 2]) } = 2 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hp_iff)]
      decide
    rw [hcard]
    norm_num
  · rw [diagramBasisHom_apply (n := 3)]
    have hle :
        bp21_4 ≤ orbitBipartition
          ((Sym.ofFn ![0] : Sym (Fin 3) 1), (Sym.ofFn ![1, 2] : Sym (Fin 3) 2)) := by
      let v0 : Fin 3 → Fin 3 := ![1, 2, 0]
      have hp :
          propagateDiagramPair ![(1, 0), (1, 0), (0, 1)] hf v0 =
            (Sym.ofFn ![0], Sym.ofFn ![1, 2]) := by
        rw [hp_iff]
        decide
      rw [← hp]
      exact le_orbitBipartition_propagateDiagramPair ![(1, 0), (1, 0), (0, 1)] hf v0
    exact toMatrix_diagramElemHom_of_le 3 2 1 hle

/-- **Example `\ref{deepsetsexample}` (`L1405–1414`, `L2829–2868`, Zaheer et al. 2017)**: for any
$n > 1$, $\dim \Hom_{S_n}(\mathbb{R}^n, \mathbb{R}^n) = p_n(1, 1) = 2$, and the two diagram basis
elements $D_{\{[1,1]\}}$ and $D_{\{[1,0],[0,1]\}}$ are the $n \times n$ identity matrix and
all-ones matrix, so $(\lambda_1 D_{\{[1,1]\}} + \lambda_2 D_{\{[1,0],[0,1]\}})_{i,j}$ equals
$\lambda_1 + \lambda_2$ if $i = j$ and $\lambda_2$ if $i \neq j$. -/
theorem sec5_deepsets_characterization (n : ℕ) (hn : 1 < n) (lam₁ lam₂ : ℝ) (i j : Fin n) :
    pBounded n 1 1 = 2 ∧
    let h1 : bp11_1.parts.card ≤ n := by
      have : bp11_1.parts.card = 1 := by decide
      omega
    let h2 : bp11_2.parts.card ≤ n := by
      have : bp11_2.parts.card = 2 := by decide
      omega
    let W : SymEquivHom n 1 1 :=
      lam₁ • diagramBasisHom n 1 1 ⟨bp11_1, h1⟩ + lam₂ • diagramBasisHom n 1 1 ⟨bp11_2, h2⟩
    LinearMap.toMatrix (symStdBasis n 1) (symStdBasis n 1) W.toLinearMap
        (Sym.ofFn ![i]) (Sym.ofFn ![j]) =
      if i = j then lam₁ + lam₂ else lam₂ := by
  refine ⟨?_, ?_⟩
  · rw [pBounded_eq_pTotal (by omega), pTotal_eq_pBounded_add, ← computePBounded_eq_pBounded]
    decide
  · intro h1 h2 W
    change LinearMap.toMatrix (symStdBasis n 1) (symStdBasis n 1)
        (lam₁ • (diagramBasisHom n 1 1 ⟨bp11_1, h1⟩).toLinearMap +
          lam₂ • (diagramBasisHom n 1 1 ⟨bp11_2, h2⟩).toLinearMap)
        (Sym.ofFn ![i]) (Sym.ofFn ![j]) = _
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diagramBasisHom_apply]
    have hf2 : (List.ofFn (![(1, 0), (0, 1)] : Fin 2 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
        bp11_2.parts := by decide
    have hbp2_ref : bp11_2 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![j]) := by
      rw [← mem_range_propagateDiagramPair_iff _ hf2]
      refine ⟨![j, i], Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
        (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))⟩
      · rw [count_fst_propagateDiagramPair, count_sym_ofFn_one, Finset.sum_filter,
          Fin.sum_univ_two]
        split_ifs <;> simp_all
      · rw [count_snd_propagateDiagramPair, count_sym_ofFn_one, Finset.sum_filter,
          Fin.sum_univ_two]
        split_ifs <;> simp_all
    have hf1 : (List.ofFn (![(1, 1)] : Fin 1 → ℕ × ℕ) : Multiset (ℕ × ℕ)) =
        bp11_1.parts := by decide
    have hbp1_ref :
        bp11_1 ≤ orbitBipartition (Sym.ofFn ![i], Sym.ofFn ![j]) ↔ i = j := by
      rw [← mem_range_propagateDiagramPair_iff _ hf1]
      constructor
      · rintro ⟨v, hv⟩
        have h1' : Multiset.count i ((propagateDiagramPair ![(1, 1)] hf1 v).1 : Multiset (Fin n)) =
            Multiset.count i ((Sym.ofFn ![i] : Sym (Fin n) 1) : Multiset (Fin n)) :=
          congrArg (fun p => Multiset.count i (p.1 : Multiset (Fin n))) hv
        have h2' : Multiset.count j ((propagateDiagramPair ![(1, 1)] hf1 v).2 : Multiset (Fin n)) =
            Multiset.count j ((Sym.ofFn ![j] : Sym (Fin n) 1) : Multiset (Fin n)) :=
          congrArg (fun p => Multiset.count j (p.2 : Multiset (Fin n))) hv
        rw [count_fst_propagateDiagramPair, count_sym_ofFn_one, Finset.sum_filter,
          Fin.sum_univ_one] at h1'
        rw [count_snd_propagateDiagramPair, count_sym_ofFn_one, Finset.sum_filter,
          Fin.sum_univ_one] at h2'
        simp only [Matrix.cons_val_fin_one, ↓reduceIte] at h1' h2'
        have hvi : v 0 = i := by
          by_contra hne
          simp [hne] at h1'
        have hvj : v 0 = j := by
          by_contra hne
          simp [hne] at h2'
        exact hvi.symm.trans hvj
      · rintro rfl
        refine ⟨![i], Prod.ext (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))
          (Sym.coe_injective (Multiset.ext.mpr fun c => ?_))⟩
        · rw [count_fst_propagateDiagramPair, count_sym_ofFn_one, Finset.sum_filter,
            Fin.sum_univ_one]
          by_cases hci : c = i
          · subst hci; simp
          · simp [hci, Ne.symm hci]
        · rw [count_snd_propagateDiagramPair, count_sym_ofFn_one, Finset.sum_filter,
            Fin.sum_univ_one]
          by_cases hci : c = i
          · subst hci; simp
          · simp [hci, Ne.symm hci]
    rw [toMatrix_diagramElemHom_of_le n 1 1 hbp2_ref, mul_one]
    split_ifs with hij
    · rw [toMatrix_diagramElemHom_of_le n 1 1 (hbp1_ref.mpr hij), mul_one]
    · rw [toMatrix_diagramElemHom_of_not_le n 1 1 (fun h => hij (hbp1_ref.mp h)), mul_zero,
        zero_add]

/-! ### Section 6: Unrolled $3 \times 9$ Matrix of Example `\ref{orbitexample}` -/

/-- **Section 6 Example (`L1456–1488`, `\ref{diagweightmatex2}`)**: unrolling
$\sum_{r=1}^4 \lambda_r X_{\pi_r}$ for `(2, 1)` at $n = 3$ produces the `3 × 9` tensor-power
matrix with entries $\lambda_1$ on `(i, (i,i))`, $\lambda_2$ on `(i, (j,j))` ($j \neq i$),
$\lambda_3$ on `(i, (i,j))` and `(i, (j,i))` ($j \neq i$), and $\lambda_4$ on `(i, (j,k))`
($i, j, k$ distinct). -/
theorem sec6_unrolled_orbitexample (lam₁ lam₂ lam₃ lam₄ : ℝ) (i : Fin 3) (J : Fin 2 → Fin 3) :
    let W : SymEquivHom 3 2 1 :=
      lam₁ • orbitBasisHom 3 2 1 ⟨bp21_1, by decide⟩ +
      lam₂ • orbitBasisHom 3 2 1 ⟨bp21_2, by decide⟩ +
      lam₃ • orbitBasisHom 3 2 1 ⟨bp21_3, by decide⟩ +
      lam₄ • orbitBasisHom 3 2 1 ⟨bp21_4, by decide⟩
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ 3 2) (TauCeti.tensorPowerBasis ℝ 3 1)
        (unrollHom 3 2 1 W).toLinearMap (![i]) J =
      if J 0 = i ∧ J 1 = i then lam₁
      else if J 0 = J 1 then lam₂
      else if J 0 = i ∨ J 1 = i then lam₃
      else lam₄ := by
  intro W
  have hW : W =
      lam₁ • orbitBasisHom 3 2 1 ⟨bp21_1, by decide⟩ +
      lam₂ • orbitBasisHom 3 2 1 ⟨bp21_2, by decide⟩ +
      lam₃ • orbitBasisHom 3 2 1 ⟨bp21_3, by decide⟩ +
      lam₄ • orbitBasisHom 3 2 1 ⟨bp21_4, by decide⟩ := rfl
  rw [hW, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  change LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ 3 2) (TauCeti.tensorPowerBasis ℝ 3 1)
      (lam₁ • (unrollHom 3 2 1 (orbitBasisHom 3 2 1 ⟨bp21_1, by decide⟩)).toLinearMap +
       lam₂ • (unrollHom 3 2 1 (orbitBasisHom 3 2 1 ⟨bp21_2, by decide⟩)).toLinearMap +
       lam₃ • (unrollHom 3 2 1 (orbitBasisHom 3 2 1 ⟨bp21_3, by decide⟩)).toLinearMap +
       lam₄ • (unrollHom 3 2 1 (orbitBasisHom 3 2 1 ⟨bp21_4, by decide⟩)).toLinearMap)
      (![i]) J = _
  simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
    toMatrix_unrollHom_orbitBasisHom, smul_eq_mul]
  obtain ⟨j₀, j₁, hj⟩ : ∃ a b, J = ![a, b] :=
    ⟨J 0, J 1, funext fun x => by fin_cases x <;> rfl⟩
  subst hj
  obtain ⟨hb1, hb2, hb3, hb4⟩ := orbitBipartition_fin3_cases i j₀ j₁
  have h1' : Sym.ofFn (![i] : Fin 1 → Fin 3) = Sym.ofFn ![i] := rfl
  have h2' : Sym.ofFn (![j₀, j₁] : Fin 2 → Fin 3) = Sym.ofFn ![j₀, j₁] := rfl
  simp only [h1', h2', hb1, hb2, hb3, hb4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  fin_cases i <;> fin_cases j₀ <;> fin_cases j₁ <;> simp

end Papers.arxiv_2503_11276
