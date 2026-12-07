module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anum Fatima, Gesine Reinert, "A Pure
   Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein
   Discrepancy", arXiv:2505.21580 (v3), https://arxiv.org/abs/2505.21580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Inhomogeneous Random Graph Models and Single-Edge Glauber Perturbations

This module formalizes the foundational inhomogeneous random graph (IRG), Erdős–Rényi mixture model
(ERMM), and Poissonised degree-corrected stochastic blockmodel (DCSBM) distributions together with
single-edge Glauber graph perturbations and discrete difference seminorms from Anum Fatima and
Gesine Reinert, *A Pure Hypothesis Test for Inhomogeneous Random Graph Models Based on a
Kernelised Stein Discrepancy* (`arXiv:2505.21580v3`).

## Main declarations

- **IRG likelihood, ERMM, and Poissonised DCSBM**:
  `inhomogeneousWeight_eq_prod_odds`, `ermmEdgeProb`, `ermmMeasure`,
  `ermmMeasure_const_eq_binomialRandom`, `ermmGroupSize`, `sum_ermmGroupSize`, `ermmPairCount`,
  `sum_nonDiagSym2Finset_comp_group_eq`, `sum_ermmPairCount_eq_choose_two`,
  `poissonDcsbmEdgeProb`, `poissonDcsbmMeasure`, `poissonDcsbm_link_approx`.
- **Single-edge graph perturbations and difference operators**:
  `setEdge`, `mem_edgeSet_setEdge_true`, `mem_edgeSet_setEdge_false`, `mem_edgeSet_setEdge_of_ne`,
  `decide_mem_edgeSet_setEdge_self`, `decide_mem_edgeSet_setEdge_of_ne`, `setEdge_setEdge_same`,
  `setEdge_comm`, `setEdge_decide_mem_edgeSet`, `inhomogeneousWeight_setEdge_true_add_false`,
  `inhomogeneousWeight_setEdge`, `edgeDiff`, `edgeDiffNorm`, `maxEdgeDiffNorm`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section 2.1 (`\label{sec:irg}`, `\eqref{eq:irg}`, `\eqref{eq:dcsbm}`) and Section E
  (`N_{i,j}` block-pair counts): `inhomogeneousWeight_eq_prod_odds`, `ermmEdgeProb`,
  `ermmMeasure`, `ermmGroupSize`, `ermmPairCount`, `sum_nonDiagSym2Finset_comp_group_eq`,
  `sum_ermmPairCount_eq_choose_two`, `poissonDcsbmEdgeProb`, `poissonDcsbmMeasure`,
  `poissonDcsbm_link_approx`.
- Section 3 and Section E (`\eqref{trans_ERMM}`): `setEdge`,
  `inhomogeneousWeight_setEdge_true_add_false`, `inhomogeneousWeight_setEdge`,
  `inhomogeneousWeight_setEdge_true`, `inhomogeneousWeight_setEdge_false`, `edgeDiff`,
  `edgeDiffNorm`, `maxEdgeDiffNorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset

/-! ### 1. IRG Likelihood, Erdős–Rényi Mixture Models, and Poissonised DCSBM -/

section IRGModels

/-- Odds-ratio product representation of the inhomogeneous random graph point mass
`SimpleGraph.inhomogeneousWeight p G` when all non-diagonal edge probabilities are strictly below
`1`. -/
theorem inhomogeneousWeight_eq_prod_odds {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)]
    (hp : ∀ e ∈ nonDiagSym2Finset V, (p e : ℝ) < 1) :
    inhomogeneousWeight p G =
      ∏ e ∈ nonDiagSym2Finset V,
        (1 - (p e : ℝ)) *
          ((p e : ℝ) / (1 - (p e : ℝ))) ^ (if e ∈ G.edgeSet then (1 : ℕ) else 0) := by
  rw [inhomogeneousWeight_def]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have hne : 1 - (p e : ℝ) ≠ 0 := sub_ne_zero.mpr (hp e he).ne'
  by_cases heG : e ∈ G.edgeSet
  · simp [heG, mul_div_cancel₀ _ hne]
  · simp [heG]

/-- Edge-probability assignment of an Erdős–Rényi mixture model (ERMM) with known vertex group
assignment `g : V → L` and symmetric block-probability kernel `Q : L → L → unitInterval`. -/
def ermmEdgeProb {V L : Type*} (g : V → L) (Q : L → L → unitInterval)
    (hQ : ∀ i j, Q i j = Q j i) : Sym2 V → unitInterval :=
  Sym2.lift ⟨fun u v ↦ Q (g u) (g v), fun u v ↦ hQ (g u) (g v)⟩

/-- Definitional unfolding of `ermmEdgeProb`. -/
theorem ermmEdgeProb_def {V L : Type*} (g : V → L) (Q : L → L → unitInterval)
    (hQ : ∀ i j, Q i j = Q j i) :
    ermmEdgeProb g Q hQ = Sym2.lift ⟨fun u v ↦ Q (g u) (g v), fun u v ↦ hQ (g u) (g v)⟩ := rfl

/-- Evaluating `ermmEdgeProb` on an unordered pair `s(u, v)` returns `Q (g u) (g v)`. -/
@[simp, grind =]
theorem ermmEdgeProb_mk {V L : Type*} (g : V → L) (Q : L → L → unitInterval)
    (hQ : ∀ i j, Q i j = Q j i) (u v : V) :
    ermmEdgeProb g Q hQ s(u, v) = Q (g u) (g v) := rfl

/-- Canonical probability measure on `SimpleGraph V` for an Erdős–Rényi mixture model with vertex
group assignment `g : V → L` and symmetric block-probability kernel `Q`. -/
noncomputable def ermmMeasure (V : Type*) [Fintype V] {L : Type*} (g : V → L)
    (Q : L → L → unitInterval) (hQ : ∀ i j, Q i j = Q j i) : Measure (SimpleGraph V) :=
  inhomogeneousRandomMeasure V (ermmEdgeProb g Q hQ)

/-- Definitional unfolding of `ermmMeasure`. -/
theorem ermmMeasure_def (V : Type*) [Fintype V] {L : Type*} (g : V → L)
    (Q : L → L → unitInterval) (hQ : ∀ i j, Q i j = Q j i) :
    ermmMeasure V g Q hQ = inhomogeneousRandomMeasure V (ermmEdgeProb g Q hQ) := rfl

/-- `ermmMeasure V g Q hQ` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasureErmmMeasure (V : Type*) [Fintype V] {L : Type*} (g : V → L)
    (Q : L → L → unitInterval) (hQ : ∀ i j, Q i j = Q j i) :
    IsProbabilityMeasure (ermmMeasure V g Q hQ) := by
  rw [ermmMeasure_def]
  infer_instance

/-- When every block pair has constant edge probability `q`, `ermmMeasure` reduces to the
homogeneous Erdős–Rényi measure `G(V, q)`. -/
theorem ermmMeasure_const_eq_binomialRandom (V : Type*) [Fintype V] {L : Type*}
    (g : V → L) (q : unitInterval) :
    ermmMeasure V g (fun _ _ ↦ q) (fun _ _ ↦ rfl) = G(V, q) := by
  rw [ermmMeasure_def]
  have hconst : ermmEdgeProb g (fun _ _ ↦ q) (fun _ _ ↦ rfl) = fun _ ↦ q := by
    ext s
    induction s using Sym2.ind with | _ u v => rfl
  rw [hconst, inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- Size `n_i` of vertex group `i` under vertex group assignment `g : V → L`. -/
noncomputable def ermmGroupSize {V L : Type*} [Fintype V] (g : V → L) (i : L) : ℕ :=
  let _ := Classical.decEq L
  (Finset.univ.filter fun u : V ↦ g u = i).card

/-- Definitional filter-cardinality formula for `ermmGroupSize` under `[DecidableEq L]`. -/
theorem ermmGroupSize_def {V L : Type*} [Fintype V] [DecidableEq L]
    (g : V → L) (i : L) :
    ermmGroupSize g i = (Finset.univ.filter fun u : V ↦ g u = i).card := by
  unfold ermmGroupSize
  exact congrArg Finset.card (by ext u; simp)

/-- The group sizes `ermmGroupSize g i` sum over a finite label type `L` to `Fintype.card V`. -/
theorem sum_ermmGroupSize {V L : Type*} [Fintype V] [Fintype L] (g : V → L) :
    ∑ i : L, ermmGroupSize g i = Fintype.card V := by
  classical
  simp_rw [ermmGroupSize_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Number `N_{i,j}` of unordered distinct-vertex pairs between groups `i` and `j`:
`C(n_i, 2)` when `i = j` and `n_i * n_j` when `i ≠ j`. -/
noncomputable def ermmPairCount {V L : Type*} [Fintype V] (g : V → L) (i j : L) : ℕ :=
  let _ := Classical.decEq L
  if i = j then (ermmGroupSize g i).choose 2 else ermmGroupSize g i * ermmGroupSize g j

/-- Definitional formula for `ermmPairCount` under `[DecidableEq L]`. -/
theorem ermmPairCount_def {V L : Type*} [Fintype V] [DecidableEq L]
    (g : V → L) (i j : L) :
    ermmPairCount g i j =
      if i = j then (ermmGroupSize g i).choose 2 else ermmGroupSize g i * ermmGroupSize g j := by
  unfold ermmPairCount
  by_cases hij : i = j <;> simp [hij]

/-- Within-group pair count `N_{i,i} = (ermmGroupSize g i).choose 2`. -/
@[simp, grind =]
theorem ermmPairCount_self {V L : Type*} [Fintype V] (g : V → L) (i : L) :
    ermmPairCount g i i = (ermmGroupSize g i).choose 2 := by
  classical
  simp [ermmPairCount_def]

/-- Between-group pair count `N_{i,j} = ermmGroupSize g i * ermmGroupSize g j` for `i ≠ j`. -/
theorem ermmPairCount_of_ne {V L : Type*} [Fintype V] (g : V → L) {i j : L} (hij : i ≠ j) :
    ermmPairCount g i j = ermmGroupSize g i * ermmGroupSize g j := by
  classical
  simp [ermmPairCount_def, hij]

/-- `ermmPairCount g` is symmetric in the group indices. -/
theorem ermmPairCount_symm {V L : Type*} [Fintype V] (g : V → L) (i j : L) :
    ermmPairCount g i j = ermmPairCount g j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ermmPairCount_of_ne g hij, ermmPairCount_of_ne g (Ne.symm hij), mul_comm]

private lemma two_mul_choose_two_eq_sq_sub (n : ℕ) : 2 * n.choose 2 = n * n - n := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd,
    Nat.mul_sub_left_distrib, mul_one]

/-- Summing any symmetric block function `F : Fin L → Fin L → ℝ` over all unordered non-diagonal
vertex pairs equals summing `(ermmPairCount g i j : ℝ) * F i j` over `i ≤ j`. -/
theorem sum_nonDiagSym2Finset_comp_group_eq {V : Type*} [Fintype V] [DecidableEq V]
    {L : ℕ} (g : V → Fin L) {F : Fin L → Fin L → ℝ} (hF : ∀ i j, F i j = F j i) :
    ∑ s ∈ nonDiagSym2Finset V,
        Sym2.lift ⟨fun u v ↦ F (g u) (g v), fun u v ↦ hF (g u) (g v)⟩ s =
      ∑ i : Fin L, ∑ j ∈ Finset.Ici i, (ermmPairCount g i j : ℝ) * F i j := by
  let liftF : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ F (g u) (g v), fun u v ↦ hF (g u) (g v)⟩
  have hdouble_lhs :
      ∑ p ∈ (Finset.univ : Finset V).offDiag, F (g p.1) (g p.2) =
        2 * ∑ s ∈ nonDiagSym2Finset V, liftF s := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2))
      (t := nonDiagSym2Finset V) (fun p hp ↦ by
        rw [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff]
        exact (Finset.mem_offDiag.mp hp).2.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    induction s using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using mem_nonDiagSym2Finset_iff.mp hs
    have hfib : ((Finset.univ : Finset V).offDiag.filter fun p ↦ s(p.1, p.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨_, h⟩ ↦ h, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hpair_ne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
    have hcongr : ∀ p ∈ ((Finset.univ : Finset V).offDiag.filter fun p ↦ s(p.1, p.2) = s(a, b)),
        F (g p.1) (g p.2) = liftF s(a, b) := fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      change liftF s(p.1, p.2) = liftF s(a, b)
      rw [hp']
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfib, Finset.card_pair hpair_ne]
    simp [two_smul, two_mul]
  have hcard_group : ∀ i j : Fin L,
      ((Finset.univ : Finset V).offDiag.filter fun p ↦ g p.1 = i ∧ g p.2 = j).card =
        if i = j then 2 * ermmPairCount g i i else ermmPairCount g i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hset : ((Finset.univ : Finset V).offDiag.filter fun p ↦ g p.1 = i ∧ g p.2 = i) =
          (Finset.univ.filter fun u : V ↦ g u = i).offDiag := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
        tauto
      simp only [↓reduceIte]
      rw [hset, Finset.offDiag_card, ermmPairCount_self, two_mul_choose_two_eq_sq_sub,
        ermmGroupSize_def]
    · have hset : ((Finset.univ : Finset V).offDiag.filter fun p ↦ g p.1 = i ∧ g p.2 = j) =
          (Finset.univ.filter fun u : V ↦ g u = i) ×ˢ
            (Finset.univ.filter fun v : V ↦ g v = j) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_product]
        exact ⟨fun h ↦ h.2, fun ⟨hu, hv⟩ ↦ ⟨fun huv ↦ hij (hu ▸ huv ▸ hv), hu, hv⟩⟩
      simp only [hij, ↓reduceIte]
      rw [hset, Finset.card_product, ermmPairCount_of_ne g hij, ermmGroupSize_def,
        ermmGroupSize_def]
  have hdouble_rhs :
      ∑ p ∈ (Finset.univ : Finset V).offDiag, F (g p.1) (g p.2) =
        2 * ∑ i : Fin L, ∑ j ∈ Finset.Ici i, (ermmPairCount g i j : ℝ) * F i j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ (g p.1, g p.2))
      (t := (Finset.univ : Finset (Fin L × Fin L))) (fun _ _ ↦ Finset.mem_univ _)]
    have hprod : ∀ q : Fin L × Fin L,
        (∑ p ∈ (Finset.univ : Finset V).offDiag with (g p.1, g p.2) = q, F (g p.1) (g p.2)) =
          ((if q.1 = q.2 then 2 * ermmPairCount g q.1 q.1 else ermmPairCount g q.1 q.2 : ℕ) : ℝ) *
            F q.1 q.2 := fun ⟨i, j⟩ ↦ by
      have hcongr : ∀ p ∈ ((Finset.univ : Finset V).offDiag.filter
          fun p ↦ (g p.1, g p.2) = (i, j)), F (g p.1) (g p.2) = F i j := fun p hp ↦ by
        obtain ⟨hi, hj⟩ := Prod.mk.inj (Finset.mem_filter.mp hp).2
        rw [hi, hj]
      have hfilt : ((Finset.univ : Finset V).offDiag.filter fun p ↦ (g p.1, g p.2) = (i, j)) =
          ((Finset.univ : Finset V).offDiag.filter fun p ↦ g p.1 = i ∧ g p.2 = j) := by
        ext p; simp [Prod.mk.injEq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfilt, hcard_group i j, nsmul_eq_mul]
    simp_rw [hprod]
    rw [Fintype.sum_prod_type]
    have hlt_swap :
        (∑ i : Fin L, ∑ j : Fin L,
            if j < i then (ermmPairCount g i j : ℝ) * F i j else 0) =
          ∑ i : Fin L, ∑ j : Fin L,
            if i < j then (ermmPairCount g i j : ℝ) * F i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ermmPairCount_symm g j i, hF j i]
    have hsplit_all :
        (∑ i : Fin L, ∑ j : Fin L,
            ((if i = j then 2 * ermmPairCount g i i else ermmPairCount g i j : ℕ) : ℝ) * F i j) =
          (∑ i : Fin L, 2 * ((ermmPairCount g i i : ℝ) * F i i)) +
            (∑ i : Fin L, ∑ j : Fin L,
              if i < j then (ermmPairCount g i j : ℝ) * F i j else 0) +
            (∑ i : Fin L, ∑ j : Fin L,
              if j < i then (ermmPairCount g i j : ℝ) * F i j else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiag : 2 * ((ermmPairCount g i i : ℝ) * F i i) =
          ∑ j : Fin L, if i = j then 2 * ((ermmPairCount g i i : ℝ) * F i i) else 0 := by
        simp
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne, asymm hij]
      · simp [mul_assoc]
      · simp [hji, hji.ne', asymm hji]
    have hIci : ∀ i : Fin L,
        ∑ j ∈ Finset.Ici i, (ermmPairCount g i j : ℝ) * F i j =
          (ermmPairCount g i i : ℝ) * F i i +
            ∑ j : Fin L, if i < j then (ermmPairCount g i j : ℝ) * F i j else 0 := fun i ↦ by
      have hrew : ∑ j ∈ Finset.Ici i, (ermmPairCount g i j : ℝ) * F i j =
          ∑ j : Fin L, if i ≤ j then (ermmPairCount g i j : ℝ) * F i j else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext j; simp
      have hhead : (ermmPairCount g i i : ℝ) * F i i =
          ∑ j : Fin L, if i = j then (ermmPairCount g i j : ℝ) * F i j else 0 := by
        simp
      rw [hrew, hhead, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.le, hij.ne]
      · simp
      · simp [hji.not_ge, hji.ne', asymm hji]
    rw [hsplit_all, hlt_swap]
    simp_rw [hIci, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  linarith

/-- Partition-counting identity for an `L`-group ERMM: summing `ermmPairCount g i j` over
`0 ≤ i ≤ j < L` recovers `(Fintype.card V).choose 2`. -/
theorem sum_ermmPairCount_eq_choose_two {V : Type*} [Fintype V] {L : ℕ} (g : V → Fin L) :
    ∑ i : Fin L, ∑ j ∈ Finset.Ici i, ermmPairCount g i j = (Fintype.card V).choose 2 := by
  classical
  have hreal := sum_nonDiagSym2Finset_comp_group_eq g (F := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  have hlhs : (∑ s ∈ nonDiagSym2Finset V,
      Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ s) = ((Fintype.card V).choose 2 : ℝ) := by
    have h1 : ∀ s : Sym2 V, Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ s = 1 := fun s ↦ by
      induction s using Sym2.ind with | _ u v => rfl
    simp [h1, card_nonDiagSym2Finset]
  rw [hlhs] at hreal
  simp only [mul_one] at hreal
  exact_mod_cast hreal.symm

/-- Bernoulli–Poisson link edge probabilities `1 - exp (-(θ u * θ v * Q (g u) (g v)))` for the
Poissonised degree-corrected stochastic block model (DCSBM). -/
noncomputable def poissonDcsbmEdgeProb {V L : Type*} (θ : V → ℝ) (hθ : ∀ u, 0 ≤ θ u)
    (g : V → L) (Q : L → L → ℝ) (hQ_symm : ∀ i j, Q i j = Q j i) (hQ_nn : ∀ i j, 0 ≤ Q i j) :
    Sym2 V → unitInterval :=
  Sym2.lift
    ⟨fun u v ↦ ⟨1 - Real.exp (-(θ u * θ v * Q (g u) (g v))),
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg (hθ u) (hθ v)) (hQ_nn (g u) (g v))))),
      sub_le_self 1 (Real.exp_nonneg _)⟩,
    fun u v ↦ Subtype.ext <| by simp [mul_comm (θ u) (θ v), hQ_symm (g u) (g v)]⟩

/-- Definitional unfolding of `poissonDcsbmEdgeProb`. -/
theorem poissonDcsbmEdgeProb_def {V L : Type*} (θ : V → ℝ) (hθ : ∀ u, 0 ≤ θ u)
    (g : V → L) (Q : L → L → ℝ) (hQ_symm : ∀ i j, Q i j = Q j i) (hQ_nn : ∀ i j, 0 ≤ Q i j) :
    poissonDcsbmEdgeProb θ hθ g Q hQ_symm hQ_nn =
      Sym2.lift
        ⟨fun u v ↦ ⟨1 - Real.exp (-(θ u * θ v * Q (g u) (g v))),
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg (mul_nonneg (hθ u) (hθ v)) (hQ_nn (g u) (g v))))),
          sub_le_self 1 (Real.exp_nonneg _)⟩,
        fun u v ↦ Subtype.ext <| by simp [mul_comm (θ u) (θ v), hQ_symm (g u) (g v)]⟩ := rfl

/-- Real evaluation of `poissonDcsbmEdgeProb` on an unordered vertex pair `s(u, v)`. -/
@[simp, grind =]
theorem coe_poissonDcsbmEdgeProb_mk {V L : Type*} (θ : V → ℝ) (hθ : ∀ u, 0 ≤ θ u)
    (g : V → L) (Q : L → L → ℝ) (hQ_symm : ∀ i j, Q i j = Q j i)
    (hQ_nn : ∀ i j, 0 ≤ Q i j) (u v : V) :
    (poissonDcsbmEdgeProb θ hθ g Q hQ_symm hQ_nn s(u, v) : ℝ) =
      1 - Real.exp (-(θ u * θ v * Q (g u) (g v))) := rfl

/-- Canonical probability measure on `SimpleGraph V` for the Poissonised Bernoulli–Poisson
degree-corrected stochastic block model. -/
noncomputable def poissonDcsbmMeasure (V : Type*) [Fintype V] {L : Type*}
    (θ : V → ℝ) (hθ : ∀ u, 0 ≤ θ u) (g : V → L) (Q : L → L → ℝ)
    (hQ_symm : ∀ i j, Q i j = Q j i) (hQ_nn : ∀ i j, 0 ≤ Q i j) : Measure (SimpleGraph V) :=
  inhomogeneousRandomMeasure V (poissonDcsbmEdgeProb θ hθ g Q hQ_symm hQ_nn)

/-- Definitional unfolding of `poissonDcsbmMeasure`. -/
theorem poissonDcsbmMeasure_def (V : Type*) [Fintype V] {L : Type*}
    (θ : V → ℝ) (hθ : ∀ u, 0 ≤ θ u) (g : V → L) (Q : L → L → ℝ)
    (hQ_symm : ∀ i j, Q i j = Q j i) (hQ_nn : ∀ i j, 0 ≤ Q i j) :
    poissonDcsbmMeasure V θ hθ g Q hQ_symm hQ_nn =
      inhomogeneousRandomMeasure V (poissonDcsbmEdgeProb θ hθ g Q hQ_symm hQ_nn) := rfl

/-- `poissonDcsbmMeasure` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasurePoissonDcsbmMeasure (V : Type*) [Fintype V] {L : Type*}
    (θ : V → ℝ) (hθ : ∀ u, 0 ≤ θ u) (g : V → L) (Q : L → L → ℝ)
    (hQ_symm : ∀ i j, Q i j = Q j i) (hQ_nn : ∀ i j, 0 ≤ Q i j) :
    IsProbabilityMeasure (poissonDcsbmMeasure V θ hθ g Q hQ_symm hQ_nn) := by
  rw [poissonDcsbmMeasure_def]
  infer_instance

/-- Quadratic sparse-regime approximation bound for the Bernoulli–Poisson link: for every `0 ≤ r`,
`0 ≤ r - (1 - exp (-r)) ≤ r ^ 2 / 2`. -/
theorem poissonDcsbm_link_approx {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r - (1 - Real.exp (-r)) ∧ r - (1 - Real.exp (-r)) ≤ r ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-r)], ?_⟩
  have hsum := Real.sum_le_exp_of_nonneg hr 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum
  norm_num [Nat.factorial] at hsum
  have hquad_nn : 0 ≤ 1 - r + r ^ 2 / 2 := by nlinarith [sq_nonneg (r - 1)]
  have hprod_ge : 1 ≤ (1 + r + r ^ 2 / 2 + r ^ 3 / 6) * (1 - r + r ^ 2 / 2) := by
    have hid : (1 + r + r ^ 2 / 2 + r ^ 3 / 6) * (1 - r + r ^ 2 / 2) =
        1 + r ^ 3 / 6 + r ^ 4 / 12 + r ^ 5 / 12 := by ring
    rw [hid]
    have htail : 0 ≤ r ^ 3 / 6 + r ^ 4 / 12 + r ^ 5 / 12 := by positivity
    linarith
  have hexp_prod : 1 ≤ Real.exp r * (1 - r + r ^ 2 / 2) :=
    hprod_ge.trans (mul_le_mul_of_nonneg_right hsum hquad_nn)
  have hmul := mul_le_mul_of_nonneg_left hexp_prod (Real.exp_nonneg (-r))
  rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  linarith

end IRGModels

/-! ### 2. Single-Edge Graph Perturbations and Difference Operators -/

section Perturbations

/-- Single-edge perturbation `G^{(s, b)}` of a simple graph `G` at unordered vertex pair `s`:
sets `s` present when `b = true` (leaving `G` unchanged if `s` is diagonal) and deletes `s` when
`b = false`. -/
def setEdge {V : Type*} (G : SimpleGraph V) (s : Sym2 V) (b : Bool) : SimpleGraph V :=
  match b with
  | true => G ⊔ SimpleGraph.fromEdgeSet {s}
  | false => G.deleteEdges {s}

/-- Definitional unfolding of `setEdge`. -/
theorem setEdge_def {V : Type*} (G : SimpleGraph V) (s : Sym2 V) (b : Bool) :
    setEdge G s b =
      match b with
      | true => G ⊔ SimpleGraph.fromEdgeSet {s}
      | false => G.deleteEdges {s} := rfl

/-- On a diagonal pair `s`, `setEdge G s b` leaves `G` unchanged. -/
@[simp, grind =]
theorem setEdge_of_isDiag {V : Type*} (G : SimpleGraph V) {s : Sym2 V} (hs : s.IsDiag)
    (b : Bool) : setEdge G s b = G := by
  cases b
  · exact deleteEdges_of_subset_diagSet G (Set.singleton_subset_iff.mpr hs)
  · ext u v
    simp only [setEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, or_iff_left_iff_imp]
    rintro ⟨rfl, huv⟩
    exact (huv (Sym2.mk_isDiag_iff.mp hs)).elim

/-- Edge-set membership for `setEdge G s true` at a non-diagonal vertex pair `s`. -/
@[simp, grind =]
theorem mem_edgeSet_setEdge_true {V : Type*} (G : SimpleGraph V) {s e : Sym2 V}
    (hs : ¬ s.IsDiag) :
    e ∈ (setEdge G s true).edgeSet ↔ e = s ∨ e ∈ G.edgeSet := by
  induction s using Sym2.ind with | _ u v =>
  induction e using Sym2.ind with | _ x y =>
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hs
  simp only [setEdge, mem_edgeSet, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (hG | ⟨hEq, _⟩)
    · exact Or.inr hG
    · exact Or.inl hEq
  · rintro (hEq | hG)
    · refine Or.inr ⟨hEq, ?_⟩
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    · exact Or.inl hG

/-- Edge-set membership for `setEdge G s false`. -/
@[simp, grind =]
theorem mem_edgeSet_setEdge_false {V : Type*} (G : SimpleGraph V) (s e : Sym2 V) :
    e ∈ (setEdge G s false).edgeSet ↔ e ∈ G.edgeSet ∧ e ≠ s := by
  simp [setEdge]

/-- Perturbing edge `s` does not alter membership of any distinct pair `e ≠ s`. -/
@[simp, grind =]
theorem mem_edgeSet_setEdge_of_ne {V : Type*} (G : SimpleGraph V) {s e : Sym2 V}
    (hne : e ≠ s) (b : Bool) :
    e ∈ (setEdge G s b).edgeSet ↔ e ∈ G.edgeSet := by
  cases b
  · simp [hne]
  · simp [setEdge, edgeSet_sup, edgeSet_fromEdgeSet, hne]

/-- Boolean indicator of `s` in `setEdge G s b` for non-diagonal `s` equals `b`. -/
@[simp, grind =]
theorem decide_mem_edgeSet_setEdge_self {V : Type*} (G : SimpleGraph V) {s : Sym2 V}
    (hs : ¬ s.IsDiag) (b : Bool) [Decidable (s ∈ (setEdge G s b).edgeSet)] :
    decide (s ∈ (setEdge G s b).edgeSet) = b := by
  cases b <;> simp [hs]

/-- Boolean indicator of `e ≠ s` in `setEdge G s b` coincides with its indicator in `G`. -/
@[grind =]
theorem decide_mem_edgeSet_setEdge_of_ne {V : Type*} (G : SimpleGraph V) {s e : Sym2 V}
    (hne : e ≠ s) (b : Bool) [Decidable (e ∈ (setEdge G s b).edgeSet)]
    [Decidable (e ∈ G.edgeSet)] :
    decide (e ∈ (setEdge G s b).edgeSet) = decide (e ∈ G.edgeSet) :=
  decide_eq_decide.mpr (mem_edgeSet_setEdge_of_ne G hne b)

/-- Overwriting the same coordinate `s` twice keeps only the second assignment `b₂`. -/
@[simp, grind =]
theorem setEdge_setEdge_same {V : Type*} (G : SimpleGraph V) (s : Sym2 V) (b₁ b₂ : Bool) :
    setEdge (setEdge G s b₁) s b₂ = setEdge G s b₂ := by
  rw [← edgeSet_inj]
  ext e
  by_cases hne : e = s
  · subst hne
    by_cases hs : e.IsDiag
    · simp [hs]
    · cases b₂ <;> simp [hs]
  · simp [hne]

/-- Single-edge perturbations at distinct pairs `s₁ ≠ s₂` commute. -/
theorem setEdge_comm {V : Type*} (G : SimpleGraph V) {s₁ s₂ : Sym2 V} (hne : s₁ ≠ s₂)
    (b₁ b₂ : Bool) :
    setEdge (setEdge G s₁ b₁) s₂ b₂ = setEdge (setEdge G s₂ b₂) s₁ b₁ := by
  rw [← edgeSet_inj]
  ext e
  by_cases he1 : e = s₁
  · subst he1
    rw [mem_edgeSet_setEdge_of_ne _ hne b₂]
    by_cases hs1 : e.IsDiag
    · simp [hs1]
    · cases b₁ <;> simp [hs1, hne]
  · by_cases he2 : e = s₂
    · subst he2
      rw [mem_edgeSet_setEdge_of_ne _ hne.symm b₁]
      by_cases hs2 : e.IsDiag
      · simp [hs2]
      · cases b₂ <;> simp [hs2, hne.symm]
    · simp [he1, he2]

/-- Setting an already present edge `s ∈ G.edgeSet` to `true` returns `G`. -/
@[simp, grind =]
theorem setEdge_eq_self_of_mem {V : Type*} {G : SimpleGraph V} {s : Sym2 V}
    (hs : s ∈ G.edgeSet) : setEdge G s true = G := by
  rw [← edgeSet_inj]
  ext e
  rw [mem_edgeSet_setEdge_true G (G.not_isDiag_of_mem_edgeSet hs)]
  refine ⟨?_, Or.inr⟩
  rintro (rfl | he)
  · exact hs
  · exact he

/-- Setting an absent pair `s ∉ G.edgeSet` to `false` returns `G`. -/
@[simp, grind =]
theorem setEdge_eq_self_of_notMem {V : Type*} {G : SimpleGraph V} {s : Sym2 V}
    (hs : s ∉ G.edgeSet) : setEdge G s false = G := by
  simp [setEdge, hs]

/-- Setting pair `s` to its current edge indicator `decide (s ∈ G.edgeSet)` returns `G`. -/
@[simp, grind =]
theorem setEdge_decide_mem_edgeSet {V : Type*} (G : SimpleGraph V) (s : Sym2 V)
    [Decidable (s ∈ G.edgeSet)] :
    setEdge G s (decide (s ∈ G.edgeSet)) = G := by
  by_cases hs : s ∈ G.edgeSet <;> simp [hs]

private lemma inhomogeneousWeight_setEdge_eq_mul_erase {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)]
    {s : Sym2 V} (hs : ¬ s.IsDiag) (b : Bool) :
    inhomogeneousWeight p (setEdge G s b) =
      (if b then (p s : ℝ) else 1 - (p s : ℝ)) *
        ∏ e ∈ (nonDiagSym2Finset V).erase s,
          if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ) := by
  let _ := Classical.decPred (· ∈ (setEdge G s b).edgeSet)
  rw [inhomogeneousWeight_def,
    ← Finset.mul_prod_erase (nonDiagSym2Finset V) _ (mem_nonDiagSym2Finset_iff.mpr hs)]
  congr 1
  · cases b <;> simp [hs]
  · refine Finset.prod_congr rfl fun e he ↦ ?_
    have hne : e ≠ s := (Finset.mem_erase.mp he).1
    by_cases heG : e ∈ G.edgeSet <;> simp [hne, heG]

/-- Marginalizing coordinate `s` out of `SimpleGraph.inhomogeneousWeight`: summing the weights of
`setEdge G s true` and `setEdge G s false` equals the product over all remaining non-diagonal
pairs `e ≠ s`. -/
theorem inhomogeneousWeight_setEdge_true_add_false {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)]
    {s : Sym2 V} (hs : ¬ s.IsDiag) :
    inhomogeneousWeight p (setEdge G s true) + inhomogeneousWeight p (setEdge G s false) =
      ∏ e ∈ (nonDiagSym2Finset V).erase s,
        if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ) := by
  rw [inhomogeneousWeight_setEdge_eq_mul_erase p G hs true,
    inhomogeneousWeight_setEdge_eq_mul_erase p G hs false]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Conditional Glauber weight factorization for `setEdge G s b` at any non-diagonal pair `s`. -/
theorem inhomogeneousWeight_setEdge {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) {s : Sym2 V} (hs : ¬ s.IsDiag) (b : Bool) :
    inhomogeneousWeight p (setEdge G s b) =
      (if b then (p s : ℝ) else 1 - (p s : ℝ)) *
        (inhomogeneousWeight p (setEdge G s true) + inhomogeneousWeight p (setEdge G s false)) := by
  classical
  rw [inhomogeneousWeight_setEdge_true_add_false p G hs,
    inhomogeneousWeight_setEdge_eq_mul_erase p G hs b]

/-- Conditional Glauber weight factorization for `setEdge G s true` at a non-diagonal pair `s`. -/
theorem inhomogeneousWeight_setEdge_true {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    inhomogeneousWeight p (setEdge G s true) =
      (p s : ℝ) *
        (inhomogeneousWeight p (setEdge G s true) + inhomogeneousWeight p (setEdge G s false)) := by
  simpa using inhomogeneousWeight_setEdge p G hs true

/-- Conditional Glauber weight factorization for `setEdge G s false` at a non-diagonal pair `s`. -/
theorem inhomogeneousWeight_setEdge_false {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) {s : Sym2 V} (hs : ¬ s.IsDiag) :
    inhomogeneousWeight p (setEdge G s false) =
      (1 - (p s : ℝ)) *
        (inhomogeneousWeight p (setEdge G s true) + inhomogeneousWeight p (setEdge G s false)) := by
  simpa using inhomogeneousWeight_setEdge p G hs false

/-- Single-edge discrete difference operator `Δ_s f(G) = f(G^{(s, 1)}) - f(G^{(s, 0)})`. -/
def edgeDiff {V : Type*} (s : Sym2 V) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) : ℝ :=
  f (setEdge G s true) - f (setEdge G s false)

/-- Definitional unfolding of `edgeDiff`. -/
theorem edgeDiff_def {V : Type*} (s : Sym2 V) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    edgeDiff s f G = f (setEdge G s true) - f (setEdge G s false) := rfl

/-- `edgeDiff s f` is invariant under perturbing the same pair `s`. -/
@[simp, grind =]
theorem edgeDiff_setEdge_same {V : Type*} (s : Sym2 V) (f : SimpleGraph V → ℝ)
    (G : SimpleGraph V) (b : Bool) :
    edgeDiff s f (setEdge G s b) = edgeDiff s f G := by
  simp [edgeDiff]

/-- `edgeDiff s f` vanishes when `s` is diagonal. -/
@[simp]
theorem edgeDiff_of_isDiag {V : Type*} {s : Sym2 V} (hs : s.IsDiag) (f : SimpleGraph V → ℝ)
    (G : SimpleGraph V) : edgeDiff s f G = 0 := by
  simp [edgeDiff, hs]

/-- `edgeDiff s` vanishes on constant functions. -/
@[simp]
theorem edgeDiff_const {V : Type*} (s : Sym2 V) (c : ℝ) (G : SimpleGraph V) :
    edgeDiff s (fun _ ↦ c) G = 0 := sub_self c

/-- Additivity of `edgeDiff s` in `f`. -/
@[simp]
theorem edgeDiff_add {V : Type*} (s : Sym2 V) (f g : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    edgeDiff s (fun H ↦ f H + g H) G = edgeDiff s f G + edgeDiff s g G := by
  simp only [edgeDiff]; ring

/-- Subtraction linearity of `edgeDiff s` in `f`. -/
@[simp]
theorem edgeDiff_sub {V : Type*} (s : Sym2 V) (f g : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    edgeDiff s (fun H ↦ f H - g H) G = edgeDiff s f G - edgeDiff s g G := by
  simp only [edgeDiff]; ring

/-- Scalar homogeneity of `edgeDiff s` in `f`. -/
@[simp]
theorem edgeDiff_smul {V : Type*} (s : Sym2 V) (c : ℝ) (f : SimpleGraph V → ℝ)
    (G : SimpleGraph V) :
    edgeDiff s (fun H ↦ c * f H) G = c * edgeDiff s f G := by
  simp only [edgeDiff]; ring

/-- Supremum norm `‖Δ_s f‖ = sup_G |Δ_s f(G)|` of the single-edge difference at pair `s`. -/
noncomputable def edgeDiffNorm {V : Type*} (s : Sym2 V)
    (f : SimpleGraph V → ℝ) : ℝ :=
  sSup (Set.range fun G : SimpleGraph V ↦ |edgeDiff s f G|)

/-- Definitional unfolding of `edgeDiffNorm`. -/
theorem edgeDiffNorm_def {V : Type*} (s : Sym2 V) (f : SimpleGraph V → ℝ) :
    edgeDiffNorm s f = sSup (Set.range fun G : SimpleGraph V ↦ |edgeDiff s f G|) := rfl

/-- Pointwise bound `|edgeDiff s f G| ≤ edgeDiffNorm s f` on any finite vertex type `V`. -/
theorem abs_edgeDiff_le_edgeDiffNorm {V : Type*} [Finite V] (s : Sym2 V)
    (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    |edgeDiff s f G| ≤ edgeDiffNorm s f := by
  classical
  cases nonempty_fintype V
  exact le_csSup (Set.toFinite _).bddAbove (Set.mem_range_self G)

/-- `edgeDiffNorm s f` is always nonnegative on any finite vertex type `V`. -/
theorem edgeDiffNorm_nonneg {V : Type*} [Finite V] (s : Sym2 V) (f : SimpleGraph V → ℝ) :
    0 ≤ edgeDiffNorm s f :=
  (abs_nonneg (edgeDiff s f ⊥)).trans (abs_edgeDiff_le_edgeDiffNorm s f ⊥)

/-- Exact upper-bound characterization of `edgeDiffNorm s f` on any finite vertex type `V`. -/
theorem edgeDiffNorm_le_iff {V : Type*} [Finite V] {s : Sym2 V}
    {f : SimpleGraph V → ℝ} {K : ℝ} :
    edgeDiffNorm s f ≤ K ↔ ∀ G : SimpleGraph V, |edgeDiff s f G| ≤ K :=
  ⟨fun h G ↦ (abs_edgeDiff_le_edgeDiffNorm s f G).trans h,
    fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨G, rfl⟩; exact h G)⟩

/-- Uniform discrete difference seminorm `‖Δ f‖ = max_{s ∈ E} ‖Δ_s f‖` (`0` when `V` has fewer
than `2` vertices). -/
noncomputable def maxEdgeDiffNorm {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ) : ℝ :=
  let _ := Classical.decEq V
  if h : (nonDiagSym2Finset V).Nonempty then
    (nonDiagSym2Finset V).sup' h (fun s ↦ edgeDiffNorm s f)
  else 0

/-- Definitional `Finset.sup'` formula for `maxEdgeDiffNorm` under `[DecidableEq V]`. -/
theorem maxEdgeDiffNorm_def {V : Type*} [Fintype V] [DecidableEq V]
    (f : SimpleGraph V → ℝ) :
    maxEdgeDiffNorm f =
      if h : (nonDiagSym2Finset V).Nonempty then
        (nonDiagSym2Finset V).sup' h (fun s ↦ edgeDiffNorm s f)
      else 0 := by
  unfold maxEdgeDiffNorm
  dsimp only
  have hset : @nonDiagSym2Finset V _ (Classical.decEq V) = nonDiagSym2Finset V := by
    ext e; simp
  by_cases h : (nonDiagSym2Finset V).Nonempty
  · have h' : (@nonDiagSym2Finset V _ (Classical.decEq V)).Nonempty := hset.symm ▸ h
    simp only [h', h, ↓reduceDIte]
    exact Finset.sup'_congr h' hset fun _ _ ↦ rfl
  · have h' : ¬ (@nonDiagSym2Finset V _ (Classical.decEq V)).Nonempty := fun hc ↦ h (hset ▸ hc)
    simp only [h', h, ↓reduceDIte]

/-- `maxEdgeDiffNorm f` is always nonnegative. -/
theorem maxEdgeDiffNorm_nonneg {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ) :
    0 ≤ maxEdgeDiffNorm f := by
  classical
  rw [maxEdgeDiffNorm_def]
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact (edgeDiffNorm_nonneg s f).trans (Finset.le_sup' (fun t ↦ edgeDiffNorm t f) hs)
  · exact le_rfl

/-- Every non-diagonal site difference norm `edgeDiffNorm s f` is bounded by `maxEdgeDiffNorm f`. -/
theorem edgeDiffNorm_le_maxEdgeDiffNorm {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ)
    {s : Sym2 V} (hs : ¬ s.IsDiag) :
    edgeDiffNorm s f ≤ maxEdgeDiffNorm f := by
  classical
  rw [maxEdgeDiffNorm_def]
  have hmem : s ∈ nonDiagSym2Finset V := mem_nonDiagSym2Finset_iff.mpr hs
  have hne : (nonDiagSym2Finset V).Nonempty := ⟨s, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun t ↦ edgeDiffNorm t f) hmem

/-- Pointwise bound `|edgeDiff s f G| ≤ maxEdgeDiffNorm f` valid for all `s : Sym2 V` and `G`. -/
theorem abs_edgeDiff_le_maxEdgeDiffNorm {V : Type*} [Fintype V] (f : SimpleGraph V → ℝ)
    (s : Sym2 V) (G : SimpleGraph V) :
    |edgeDiff s f G| ≤ maxEdgeDiffNorm f := by
  by_cases hs : s.IsDiag
  · simp [hs, maxEdgeDiffNorm_nonneg]
  · exact (abs_edgeDiff_le_edgeDiffNorm s f G).trans (edgeDiffNorm_le_maxEdgeDiffNorm f hs)

/-- Upper-bound characterization of `maxEdgeDiffNorm f` for `0 ≤ K`. -/
theorem maxEdgeDiffNorm_le_iff {V : Type*} [Fintype V] {f : SimpleGraph V → ℝ} {K : ℝ}
    (hK : 0 ≤ K) :
    maxEdgeDiffNorm f ≤ K ↔ ∀ s : Sym2 V, ¬ s.IsDiag → edgeDiffNorm s f ≤ K := by
  classical
  rw [maxEdgeDiffNorm_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    simp
  · refine ⟨fun _ s hs ↦ (h ⟨s, mem_nonDiagSym2Finset_iff.mpr hs⟩).elim, fun _ ↦ hK⟩

/-- `Finset`-membership form of `maxEdgeDiffNorm_le_iff` for `0 ≤ K`. -/
theorem maxEdgeDiffNorm_le_iff_mem {V : Type*} [Fintype V] [DecidableEq V]
    {f : SimpleGraph V → ℝ} {K : ℝ} (hK : 0 ≤ K) :
    maxEdgeDiffNorm f ≤ K ↔ ∀ s ∈ nonDiagSym2Finset V, edgeDiffNorm s f ≤ K := by
  rw [maxEdgeDiffNorm_le_iff hK]
  simp

end Perturbations

end Papers.arxiv_2505_21580
