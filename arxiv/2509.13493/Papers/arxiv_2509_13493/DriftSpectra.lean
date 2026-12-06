module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Paolo Dai Pra, Ida
   Germana Minelli, "Reinforced dynamics for interacting agents in competitive or cooperative
   environments", arXiv:2509.13493, https://arxiv.org/abs/2509.13493, DOI:
   https://doi.org/10.1214/26-ecp799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Papers.arxiv_2509_13493.Defs

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spectral Theory, Periodicity, and Hurwitz Stability of Agent Drift Matrices

This module proves the Markov-chain periodicity characterization of bipartite interaction graphs,
the invertibility criterion for `competitiveK` via the normalized off-diagonal chain `Q = L - I`,
the Gershgorin eigenvalue localization and irreducible diagonal-dominance invertibility criteria,
and Hurwitz stability and stationary-distribution properties under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13493.even_matrixPeriod_iff_isBipartite`: even period iff bipartite graph
  for irreducible zero-diagonal stochastic matrices.
- `Papers.arxiv_2509_13493.normalizedL`, `Papers.arxiv_2509_13493.offDiagChain`,
  `Papers.arxiv_2509_13493.isUnit_competitiveK_iff_not_isBipartite`: normalized chain reduction
  and invertibility of `competitiveK A`.
- `Papers.arxiv_2509_13493.gershgorin_re_neg_of_diag_nonpos`,
  `Papers.arxiv_2509_13493.gershgorin_re_neg_of_nonpos`,
  `Papers.arxiv_2509_13493.gershgorin_isUnit_of_irreducible`: Gershgorin eigenvalue real-part
  negativity and irreducible diagonal-dominance invertibility.
- `Papers.arxiv_2509_13493.isHurwitzStable_competitiveK_of_not_isBipartite`,
  `Papers.arxiv_2509_13493.isUnit_and_isHurwitzStable_competitiveK_of_taussky`,
  `Papers.arxiv_2509_13493.isUnit_and_isHurwitzStable_cooperativeK_of_taussky`,
  `Papers.arxiv_2509_13493.existsUnique_stationaryVec`,
  `Papers.arxiv_2509_13493.cooperativeSyncK`,
  `Papers.arxiv_2509_13493.isHurwitzStable_cooperativeSyncK`: Hurwitz stability and unique
  positive stationary vector for competitive, cooperative, and forced dynamics.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section `\label{sec:irred}`
  Lemma `\label{Lemma1}`, Proposition `\label{matrixK}` at lines 238–268, Theorem
  `\label{gervsgorin}` at lines 299–307, and Section `\label{sec:competitiveforce}`).

## Formalization Notes

None in this module; see companion modules and `README.md#formalization-notes`.
-/

public section

open Finset Polynomial ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2509_13493

/-! ### 1. Markov Periodicity and Bipartiteness of Zero-Diagonal Chains -/

section PeriodicityAndBipartite

variable {V : Type*}

private lemma pow_pos_bipartite_parity [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    (hQ : IsStochasticMatrix Q) (hdiag : ∀ i, Q i i = 0) {V₁ V₂ : Set V}
    (hdisj : Disjoint V₁ V₂) (hcov : V₁ ∪ V₂ = Set.univ)
    (hbip : (interactionGraph Q).IsBipartiteWith V₁ V₂) :
    ∀ (k : ℕ) (i j : V), 0 < (Q ^ k) i j →
      (Even k → (i ∈ V₁ ↔ j ∈ V₁)) ∧ (Odd k → (i ∈ V₁ ↔ j ∉ V₁)) := by
  have hcompl : ∀ x : V, x ∈ V₂ ↔ x ∉ V₁ := fun x ↦
    ⟨fun hx2 hx1 ↦ Set.disjoint_left.mp hdisj hx1 hx2,
      fun hx1 ↦ (hcov.symm ▸ Set.mem_univ x).resolve_left hx1⟩
  have hstep : ∀ a b : V, 0 < Q a b → (a ∈ V₁ ↔ b ∉ V₁) := fun a b hab ↦ by
    have hne : a ≠ b := fun h ↦ by subst h; linarith [hdiag a]
    rcases not_mem_same_part_of_ne_of_apply_ne_zero hbip hne hab.ne' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨fun _ ↦ (hcompl b).mp hb, fun _ ↦ ha⟩
    · exact ⟨fun ha1 ↦ absurd ha1 ((hcompl a).mp ha), fun hb_not ↦ absurd hb hb_not⟩
  intro k
  induction k with
  | zero =>
    intro i j hpos
    rw [pow_zero] at hpos
    by_cases hij : i = j
    · subst hij; exact ⟨fun _ ↦ Iff.rfl, fun hodd ↦ absurd hodd (by decide)⟩
    · rw [Matrix.one_apply_ne hij] at hpos; exact absurd hpos (lt_irrefl 0)
  | succ k ih =>
    intro i j hpos
    rw [pow_succ, Matrix.mul_apply] at hpos
    have hpow_nn := ((isRowSubstochastic_of_isStochasticMatrix hQ).pow k).nonneg
    obtain ⟨m, _, hm_pos⟩ : ∃ m ∈ Finset.univ, 0 < (Q ^ k) i m * Q m j := by
      by_contra! hle; exact absurd hpos (not_lt.mpr (Finset.sum_nonpos hle))
    have hih := ih i m (pos_of_mul_pos_left hm_pos (hQ.nonneg m j))
    have hst := hstep m j (pos_of_mul_pos_right hm_pos (hpow_nn i m))
    rcases Nat.even_or_odd k with hk | hk
    · exact ⟨fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hk.add_one),
        fun _ ↦ by have h1 := hih.1 hk; tauto⟩
    · exact ⟨fun _ ↦ by have h1 := hih.2 hk; tauto,
        fun hod ↦ absurd hod (Nat.not_odd_iff_even.mpr hk.add_one)⟩

/-- For an irreducible row-stochastic matrix `Q` with zero diagonal on a finite nonempty state
space, the matrix period of `Q` is even if and only if `interactionGraph Q` is bipartite. -/
theorem even_matrixPeriod_iff_isBipartite_of_isIrreducible [Fintype V] [Nonempty V]
    [DecidableEq V] {Q : Matrix V V ℝ} (hQ : IsStochasticMatrix Q) (hirr : Q.IsIrreducible)
    (hdiag : ∀ i, Q i i = 0) :
    Even (Matrix.matrixPeriod Q) ↔ (interactionGraph Q).IsBipartite := by
  let v₀ : V := Classical.arbitrary V
  rw [Matrix.matrixPeriod_eq_statePeriod hirr v₀, even_iff_two_dvd, Matrix.dvd_statePeriod_iff]
  constructor
  · intro hret
    let V₁ : Set V := {i : V | ∃ n : ℕ, Odd n ∧ 0 < (Q ^ n) v₀ i}
    let V₂ : Set V := {i : V | ∃ n : ℕ, Even n ∧ 1 ≤ n ∧ 0 < (Q ^ n) v₀ i}
    have hdisj : Disjoint V₁ V₂ := by
      rw [Set.disjoint_left]
      intro i ⟨n, hn_odd, hn_pos⟩ ⟨m, hm_even, _, hm_pos⟩
      obtain ⟨h, hh1, hh_pos⟩ := (Matrix.hasAccess_def Q i v₀).mp (hirr.hasAccess i v₀)
      have hev_nh : Even (n + h) := even_iff_two_dvd.mpr
        (hret (n + h) (by omega) (Matrix.pow_apply_add_pos_of_pos hQ.nonneg hn_pos hh_pos))
      have hev_mh : Even (m + h) := even_iff_two_dvd.mpr
        (hret (m + h) (by omega) (Matrix.pow_apply_add_pos_of_pos hQ.nonneg hm_pos hh_pos))
      exact Nat.not_even_iff_odd.mpr hn_odd
        ((Nat.even_add.mp hev_nh).mpr ((Nat.even_add.mp hev_mh).mp hm_even))
    have hdir : ∀ a b : V, Q a b ≠ 0 → (a ∈ V₁ ∧ b ∈ V₂) ∨ (a ∈ V₂ ∧ b ∈ V₁) := by
      intro a b hab
      have hab1 : 0 < (Q ^ 1) a b := by
        simpa using lt_of_le_of_ne (hQ.nonneg a b) (Ne.symm hab)
      obtain ⟨k, hk1, hk_pos⟩ := (Matrix.hasAccess_def Q v₀ a).mp (hirr.hasAccess v₀ a)
      rcases Nat.even_or_odd k with hk | hk
      · exact Or.inr ⟨⟨k, hk, hk1, hk_pos⟩,
          ⟨k + 1, hk.add_one, Matrix.pow_apply_add_pos_of_pos hQ.nonneg hk_pos hab1⟩⟩
      · exact Or.inl ⟨⟨k, hk, hk_pos⟩, ⟨k + 1, hk.add_one, by omega,
          Matrix.pow_apply_add_pos_of_pos hQ.nonneg hk_pos hab1⟩⟩
    refine SimpleGraph.IsBipartiteWith.isBipartite ⟨hdisj, fun u v huv ↦ ?_⟩
    rcases (interactionGraph_adj Q u v).mp huv |>.2 with hQuv | hQvu
    · exact hdir u v hQuv
    · exact (hdir v u hQvu).symm.imp And.symm And.symm
  · intro hbip k _ hk_pos
    obtain ⟨V₁, V₂, hdisj, hcov, hbip'⟩ := exists_bipartition_univ_of_isBipartite hbip
    have hpar := pow_pos_bipartite_parity hQ hdiag hdisj hcov hbip' k v₀ v₀ hk_pos
    rcases Nat.even_or_odd k with hk | hk
    · exact even_iff_two_dvd.mp hk
    · have hcontra := hpar.2 hk; tauto

/-- For a row-stochastic matrix `Q` with strongly connected interaction digraph and zero diagonal
on a finite nonempty vertex set, `Matrix.matrixPeriod Q` is even if and only if
`interactionGraph Q` is bipartite. -/
theorem even_matrixPeriod_iff_isBipartite [Fintype V] [Nonempty V] [DecidableEq V]
    {Q : Matrix V V ℝ} (hQ : IsStochasticMatrix Q)
    (hirr : (interactionDigraph Q).IsStronglyConnected) (hdiag : ∀ i, Q i i = 0) :
    Even (Matrix.matrixPeriod Q) ↔ (interactionGraph Q).IsBipartite :=
  even_matrixPeriod_iff_isBipartite_of_isIrreducible hQ
    ((isStronglyConnected_interactionDigraph_iff_isIrreducible hQ).mp hirr) hdiag

end PeriodicityAndBipartite

/-! ### 2. Normalized Transition Chain and Invertibility of `competitiveK` -/

section CompetitiveInvertibility

variable {V : Type*}

/-- On a nontrivial finite vertex set, strong connectivity of `interactionDigraph A` for a
row-stochastic matrix `A` forces every diagonal entry of `competitiveK A` to be strictly
negative. -/
theorem competitiveK_diag_neg_of_nontrivial [Fintype V] [Nontrivial V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) (i : V) :
    competitiveK A i i < 0 := by
  obtain ⟨j, hij⟩ := exists_ne i
  have hpath := Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr i j
  obtain ⟨k, hik⟩ : ∃ k : V, (interactionDigraph A).Adj i k := by
    induction hpath with
    | refl => exact absurd rfl hij.symm
    | @tail b c _ h_bc ih =>
      by_cases hib : i = b
      · subst hib; exact ⟨c, h_bc⟩
      · exact ih (Ne.symm hib)
  rw [interactionDigraph_adj] at hik
  have hle : A i k ≤ ∑ m ∈ Finset.univ.erase i, A i m :=
    Finset.single_le_sum (fun m _ ↦ hA.nonneg i m)
      (Finset.mem_erase.mpr ⟨hik.1.symm, Finset.mem_univ k⟩)
  rw [competitiveK_apply_self]
  linarith [lt_of_le_of_ne (hA.nonneg i k) hik.2.symm, hA.row_sum i,
    Finset.add_sum_erase Finset.univ (fun m ↦ A i m) (Finset.mem_univ i)]

/-- The row-normalized competitive matrix `L_{ij} = (competitiveK A)_{ij} / (competitiveK A)_{ii}`
used to reduce invertibility of `competitiveK A` to spectral periodicity of `L - I`. -/
noncomputable def normalizedL [DecidableEq V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j ↦ competitiveK A i j / competitiveK A i i

/-- Definitional expansion of `normalizedL`. -/
theorem normalizedL_def [DecidableEq V] (A : Matrix V V ℝ) :
    normalizedL A = fun i j ↦ competitiveK A i j / competitiveK A i i := by rfl

/-- Entrywise evaluation of `normalizedL A`. -/
@[simp, grind =]
theorem normalizedL_apply [DecidableEq V] (A : Matrix V V ℝ) (i j : V) :
    normalizedL A i j = competitiveK A i j / competitiveK A i i := by rfl

/-- The zero-diagonal transition matrix `Q = normalizedL A - I` induced by `competitiveK A`. -/
noncomputable def offDiagChain [DecidableEq V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  normalizedL A - 1

/-- Definitional expansion of `offDiagChain`. -/
theorem offDiagChain_def [DecidableEq V] (A : Matrix V V ℝ) :
    offDiagChain A = normalizedL A - 1 := by rfl

/-- Entrywise evaluation of `offDiagChain A`. -/
@[simp, grind =]
theorem offDiagChain_apply [DecidableEq V] (A : Matrix V V ℝ) (i j : V) :
    offDiagChain A i j = normalizedL A i j - (1 : Matrix V V ℝ) i j := by rfl

private lemma offDiagChain_apply_self [Fintype V] [Nontrivial V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) (i : V) :
    offDiagChain A i i = 0 := by
  rw [offDiagChain_apply, normalizedL_apply, Matrix.one_apply_eq,
    div_self (competitiveK_diag_neg_of_nontrivial hA hirr i).ne, sub_self]

private lemma offDiagChain_apply_ne [DecidableEq V] (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    offDiagChain A i j = A i j / (1 - A i i) := by
  rw [offDiagChain_apply, normalizedL_apply, Matrix.one_apply_ne hij, sub_zero,
    competitiveK_apply_ne A hij, competitiveK_apply_self]
  rw [show A i i - 1 = -(1 - A i i) by ring, neg_div_neg_eq]

/-- On a nontrivial strongly connected system, `offDiagChain A` is row-stochastic. -/
theorem isStochasticMatrix_offDiagChain [Fintype V] [Nontrivial V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) :
    IsStochasticMatrix (offDiagChain A) := by
  rw [isStochasticMatrix_iff]
  have hpos (i : V) : 0 < 1 - A i i := by
    linarith [competitiveK_diag_neg_of_nontrivial hA hirr i, competitiveK_apply_self A i]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [offDiagChain_apply_self hA hirr i]
    · rw [offDiagChain_apply_ne A hij]; exact div_nonneg (hA.nonneg i j) (hpos i).le
  · rw [← Finset.add_sum_erase Finset.univ (fun j ↦ offDiagChain A i j) (Finset.mem_univ i),
      offDiagChain_apply_self hA hirr i, zero_add]
    have hsum : ∑ j ∈ Finset.univ.erase i, offDiagChain A i j =
        (∑ j ∈ Finset.univ.erase i, A i j) / (1 - A i i) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj ↦
        offDiagChain_apply_ne A (Finset.mem_erase.mp hj).1.symm
    have hrow : ∑ j ∈ Finset.univ.erase i, A i j = 1 - A i i := by
      linarith [Finset.add_sum_erase Finset.univ (A i) (Finset.mem_univ i), hA.row_sum i]
    rw [hsum, hrow, div_self (hpos i).ne']

private lemma interactionDigraph_offDiagChain [Fintype V] [Nontrivial V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) :
    interactionDigraph (offDiagChain A) = interactionDigraph A := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [interactionDigraph_adj]
  · have hpos : 0 < 1 - A i i := by
      linarith [competitiveK_diag_neg_of_nontrivial hA hirr i, competitiveK_apply_self A i]
    rw [interactionDigraph_adj, interactionDigraph_adj, offDiagChain_apply_ne A hij]
    simp [hij, div_eq_zero_iff, hpos.ne']

private lemma interactionGraph_offDiagChain [Fintype V] [Nontrivial V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) :
    interactionGraph (offDiagChain A) = interactionGraph A := by
  rw [interactionGraph_def, interactionGraph_def, interactionDigraph_offDiagChain hA hirr]

private lemma competitiveK_mulVec_eq_zero_iff_offDiagChain [Fintype V] [Nontrivial V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) (v : V → ℝ) :
    competitiveK A *ᵥ v = 0 ↔ offDiagChain A *ᵥ v = (-1 : ℝ) • v := by
  have hne : ∀ i, competitiveK A i i ≠ 0 := fun i ↦
    (competitiveK_diag_neg_of_nontrivial hA hirr i).ne
  have hKL (i : V) : (competitiveK A *ᵥ v) i = competitiveK A i i * (normalizedL A *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct, normalizedL_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ (hne i)]
  have hL0 : competitiveK A *ᵥ v = 0 ↔ normalizedL A *ᵥ v = 0 := by
    simp only [funext_iff, Pi.zero_apply, hKL, mul_eq_zero]
    exact forall_congr' fun i ↦ ⟨fun h ↦ h.resolve_left (hne i), Or.inr⟩
  rw [hL0, offDiagChain_def, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [funext_iff, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma exists_mulVec_eq_neg_smul_iff_isBipartite [Fintype V] [Nonempty V]
    {Q : Matrix V V ℝ} (hQ : IsStochasticMatrix Q)
    (hirr : (interactionDigraph Q).IsStronglyConnected) (hdiag : ∀ i, Q i i = 0) :
    (∃ v : V → ℝ, v ≠ 0 ∧ Q *ᵥ v = (-1 : ℝ) • v) ↔ (interactionGraph Q).IsBipartite := by
  classical
  constructor
  · rintro ⟨v, hv0, hQv⟩
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ i₀))
    have hstep (i j : V) (hvi : |v i| = M) (hadj : (interactionDigraph Q).Adj i j) :
        v j = -v i := by
      rw [interactionDigraph_adj] at hadj
      have hQij_pos : 0 < Q i j := lt_of_le_of_ne (hQ.nonneg i j) hadj.2.symm
      have hQv_i : ∑ k, Q i k * v k = -v i := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun hQv i
      have hnn : ∀ k ∈ (Finset.univ : Finset V), 0 ≤ Q i k * (M ^ 2 + v i * v k) := fun k _ ↦ by
        refine mul_nonneg (hQ.nonneg i k) ?_
        have hp : |v i * v k| ≤ M ^ 2 := by
          rw [abs_mul, hvi, sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun m ↦ |v m|) (Finset.mem_univ k)) hM_pos.le
        linarith [(abs_le.mp hp).1]
      have hvi_sq : v i ^ 2 = M ^ 2 := by rw [← sq_abs, hvi]
      have hsum_zero : ∑ k, Q i k * (M ^ 2 + v i * v k) = 0 := by
        have hexp : ∑ k, Q i k * (M ^ 2 + v i * v k) =
            (∑ k, Q i k) * M ^ 2 + v i * ∑ k, Q i k * v k := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
        rw [hexp, hQ.row_sum i, hQv_i]; linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero j (Finset.mem_univ j)
      have hquad : M ^ 2 + v i * v j = 0 := (mul_eq_zero.mp hterm).resolve_left hQij_pos.ne'
      have hvi_ne : v i ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hvi; linarith
      linarith [(mul_eq_zero.mp (show v i * (v i + v j) = 0 by linarith)).resolve_left hvi_ne]
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |v i|)
    have hall_abs (i : V) : |v i| = M := by
      induction Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr r₀ i with
      | refl => exact hr₀.symm
      | @tail b c _ hbc ih => rw [hstep b c ih hbc, abs_neg, ih]
    let I : Set V := {i : V | v i = M}
    let J : Set V := {i : V | v i = -M}
    have hdisj : Disjoint I J := Set.disjoint_left.mpr fun i (hiI : v i = M) (hiJ : v i = -M) ↦ by
      linarith
    have hdir (a b : V) (hab : a ≠ b) (hQab : Q a b ≠ 0) :
        (a ∈ I ∧ b ∈ J) ∨ (a ∈ J ∧ b ∈ I) := by
      have hvb := hstep a b (hall_abs a) ((interactionDigraph_adj Q a b).mpr ⟨hab, hQab⟩)
      rcases eq_or_eq_neg_of_abs_eq (hall_abs a) with ha | ha
      · exact Or.inl ⟨ha, by change v b = -M; linarith⟩
      · exact Or.inr ⟨ha, by change v b = M; linarith⟩
    refine SimpleGraph.IsBipartiteWith.isBipartite ⟨hdisj, fun i j hij ↦ ?_⟩
    obtain ⟨hne, hQij | hQji⟩ := (interactionGraph_adj Q i j).mp hij
    · exact hdir i j hne hQij
    · exact (hdir j i hne.symm hQji).symm.imp And.symm And.symm
  · intro hbip
    obtain ⟨I, J, hdisj, _, hbip'⟩ := exists_bipartition_univ_of_isBipartite hbip
    let v : V → ℝ := fun i ↦ if i ∈ I then 1 else -1
    have hv0 : v ≠ 0 := fun h0 ↦ by
      have hi := congr_fun h0 (Classical.arbitrary V)
      dsimp only [v] at hi; split_ifs at hi <;> norm_num at hi
    refine ⟨v, hv0, funext fun i ↦ ?_⟩
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hterm (j : V) : Q i j * v j = Q i j * (-v i) := by
      by_cases hQij : Q i j = 0
      · simp [hQij]
      · have hij : i ≠ j := fun h ↦ by subst h; exact hQij (hdiag i)
        rcases not_mem_same_part_of_ne_of_apply_ne_zero hbip' hij hQij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · simp [v, hi, Set.disjoint_right.mp hdisj hj]
        · simp [v, Set.disjoint_right.mp hdisj hi, hj]
    simp_rw [hterm, ← Finset.sum_mul, hQ.row_sum i]; ring

private lemma exists_mulVec_eq_neg_smul_iff_even_matrixPeriod [Fintype V] [Nonempty V]
    [DecidableEq V] {Q : Matrix V V ℝ} (hQ : IsStochasticMatrix Q)
    (hirr : (interactionDigraph Q).IsStronglyConnected) (hdiag : ∀ i, Q i i = 0) :
    (∃ v : V → ℝ, v ≠ 0 ∧ Q *ᵥ v = (-1 : ℝ) • v) ↔ Even (Matrix.matrixPeriod Q) :=
  (exists_mulVec_eq_neg_smul_iff_isBipartite hQ hirr hdiag).trans
    (even_matrixPeriod_iff_isBipartite hQ hirr hdiag).symm

/-- For a row-stochastic matrix `A` with strongly connected interaction digraph on a finite
nonempty vertex set, `competitiveK A` is invertible if and only if `interactionGraph A` is not
bipartite. -/
theorem isUnit_competitiveK_iff_not_isBipartite [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) :
    IsUnit (competitiveK A) ↔ ¬ (interactionGraph A).IsBipartite := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hK0 : competitiveK A = 0 := by
      ext i j; cases Subsingleton.elim i j
      have huniv : (Finset.univ : Finset V) = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ i, fun y _ ↦ Subsingleton.elim y i⟩
      have hsum : A i i = 1 := by simpa [huniv] using hA.row_sum i
      rw [competitiveK_apply_self, hsum, sub_self, Matrix.zero_apply]
    have hnot_unit : ¬ IsUnit (competitiveK A) := by
      rw [hK0, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; simp
    have hbip : (interactionGraph A).IsBipartite :=
      SimpleGraph.IsBipartiteWith.isBipartite (s := Set.univ) (t := ∅)
        ⟨by simp, fun u v huv ↦ absurd (Subsingleton.elim u v)
          ((interactionGraph_adj A u v).mp huv).1⟩
    exact iff_of_false hnot_unit (not_not.mpr hbip)
  · have hQ_stoch := isStochasticMatrix_offDiagChain hA hirr
    have hQ_irr : (interactionDigraph (offDiagChain A)).IsStronglyConnected :=
      (interactionDigraph_offDiagChain hA hirr).symm ▸ hirr
    have hQ_diag := offDiagChain_apply_self hA hirr
    rw [← not_iff_not, not_not, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    simp_rw [competitiveK_mulVec_eq_zero_iff_offDiagChain hA hirr]
    rw [exists_mulVec_eq_neg_smul_iff_even_matrixPeriod hQ_stoch hQ_irr hQ_diag,
      even_matrixPeriod_iff_isBipartite hQ_stoch hQ_irr hQ_diag,
      interactionGraph_offDiagChain hA hirr]

end CompetitiveInvertibility

/-! ### 3. Gershgorin Eigenvalue Localization and Irreducible Diagonal Dominance -/

section GershgorinCriteria

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every nonzero complex eigenvalue associated with a nonzero eigenvector of a row diagonally
dominant real matrix with nonpositive diagonal has strictly negative real part. -/
theorem gershgorin_re_neg_of_diag_nonpos_of_mulVec_eq_smul {K : Matrix V V ℝ}
    (hdiag : ∀ i, K i i ≤ 0) (hdom : K.IsRowDiagDominant) {z : ℂ} {v : V → ℂ} (hv : v ≠ 0)
    (hev : (K.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) (hne : z ≠ 0) :
    z.re < 0 := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hev hv
  have hoff : (K.map (algebraMap ℝ ℂ)).offDiagRowSum i = K.offDiagRowSum i := by
    simp only [Matrix.offDiagRowSum_def, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.norm_real]
  rw [Matrix.mem_gershgorinRowDisk_iff, hoff, Matrix.map_apply, Complex.coe_algebraMap] at hi
  have hdom_i : K.offDiagRowSum i ≤ -K i i := by
    have h := Matrix.isRowDiagDominant_iff.mp hdom i
    rwa [Real.norm_eq_abs, abs_of_nonpos (hdiag i)] at h
  have hsq : ‖z - (K i i : ℂ)‖ ^ 2 ≤ (-K i i) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (neg_nonneg.mpr (hdiag i))).mpr (hi.trans hdom_i)
  have hnorm_sq : ‖z - (K i i : ℂ)‖ ^ 2 = (z.re - K i i) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hz_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
    have hpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
    rwa [Complex.normSq_apply, ← sq, ← sq] at hpos
  rw [hnorm_sq] at hsq
  by_contra! hge; nlinarith [hdiag i]

/-- Every nonzero root in `ℂ` of the characteristic polynomial of a row diagonally dominant real
matrix with nonpositive diagonal has strictly negative real part. -/
theorem gershgorin_re_neg_of_diag_nonpos {K : Matrix V V ℝ} (hdiag : ∀ i, K i i ≤ 0)
    (hdom : K.IsRowDiagDominant) {z : ℂ} (hz : Polynomial.aeval z K.charpoly = 0) (hne : z ≠ 0) :
    z.re < 0 := by
  rw [show Polynomial.aeval z K.charpoly = (K.map (algebraMap ℝ ℂ)).charpoly.eval z by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap],
    Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, hmv⟩ := hz
  exact gershgorin_re_neg_of_diag_nonpos_of_mulVec_eq_smul hdiag hdom hv
    (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv) hne

/-- Every nonzero eigenvalue of a row diagonally dominant real matrix with nonpositive entries has
strictly negative real part. -/
theorem gershgorin_re_neg_of_nonpos {K : Matrix V V ℝ} (hnonpos : ∀ i j, K i j ≤ 0)
    (hdom : K.IsRowDiagDominant) {z : ℂ} (hz : Polynomial.aeval z K.charpoly = 0) (hne : z ≠ 0) :
    z.re < 0 :=
  gershgorin_re_neg_of_diag_nonpos (fun i ↦ hnonpos i i) hdom hz hne

/-- An entrywise nonpositive row diagonally dominant real matrix with strongly connected
interaction digraph and at least one strictly diagonally dominant row is invertible. -/
theorem gershgorin_isUnit_of_irreducible {K : Matrix V V ℝ} (hnonpos : ∀ i j, K i j ≤ 0)
    (hdom : K.IsRowDiagDominant) (hirr : (interactionDigraph K).IsStronglyConnected)
    (hstrict : ∃ i, K.offDiagRowSum i < ‖K i i‖) :
    IsUnit K := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hKv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i₀, hi₀⟩ := hstrict
  let M : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun j ↦ |v j|)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
  have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hj₀)
    (Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ j₀))
  have hrow (i : V) : (-K i i) * |v i| ≤ ∑ j ∈ Finset.univ.erase i, (-K i j) * |v j| := by
    have hKi : ∑ j, K i j * v j = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hKv i
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ K i j * v j) (Finset.mem_univ i)
    calc (-K i i) * |v i| = |(-K i i) * v i| := by
          rw [abs_mul, abs_of_nonneg (neg_nonneg.mpr (hnonpos i i))]
      _ = |∑ j ∈ Finset.univ.erase i, K i j * v j| := congrArg abs (by linarith)
      _ ≤ ∑ j ∈ Finset.univ.erase i, |K i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i, (-K i j) * |v j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonpos (hnonpos i j)]
  have hoff (i : V) : K.offDiagRowSum i = ∑ j ∈ Finset.univ.erase i, -K i j := by
    rw [Matrix.offDiagRowSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, abs_of_nonpos (hnonpos i j)]
  have hmax_step (i j : V) (hvi : |v i| = M) (hadj : (interactionDigraph K).Adj i j) :
      |v j| = M := by
    rw [interactionDigraph_adj] at hadj
    have hKij_pos : 0 < -K i j := neg_pos.mpr (lt_of_le_of_ne (hnonpos i j) hadj.2)
    have hdom_i : K.offDiagRowSum i ≤ -K i i := by
      have h := Matrix.isRowDiagDominant_iff.mp hdom i
      rwa [Real.norm_eq_abs, abs_of_nonpos (hnonpos i i)] at h
    have hnn : ∀ k ∈ Finset.univ.erase i, 0 ≤ (-K i k) * (M - |v k|) := fun k _ ↦
      mul_nonneg (neg_nonneg.mpr (hnonpos i k))
        (sub_nonneg.mpr (Finset.le_sup' (fun m ↦ |v m|) (Finset.mem_univ k)))
    have hsum_le : ∑ k ∈ Finset.univ.erase i, (-K i k) * (M - |v k|) ≤ 0 := by
      have hexp : ∑ k ∈ Finset.univ.erase i, (-K i k) * (M - |v k|) =
          K.offDiagRowSum i * M - ∑ k ∈ Finset.univ.erase i, (-K i k) * |v k| := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hoff i]
      have hineq := hrow i; rw [hvi] at hineq
      linarith [mul_le_mul_of_nonneg_right hdom_i hM_pos.le]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hsum_le (Finset.sum_nonneg hnn)) j
      (Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_univ j⟩)
    linarith [(mul_eq_zero.mp hzero).resolve_left hKij_pos.ne']
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun j ↦ |v j|)
  have hall_max (x : V) : |v x| = M := by
    induction Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr r₀ x with
    | refl => exact hr₀.symm
    | @tail b c _ hbc ih => exact hmax_step b c ih hbc
  have hle_i₀ : ∑ j ∈ Finset.univ.erase i₀, (-K i₀ j) * |v j| ≤ K.offDiagRowSum i₀ * M := by
    rw [hoff i₀, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun m ↦ |v m|) (Finset.mem_univ j)) (neg_nonneg.mpr (hnonpos i₀ j))
  have hineq_i₀ := hrow i₀
  rw [hall_max i₀, ← abs_of_nonpos (hnonpos i₀ i₀), ← Real.norm_eq_abs] at hineq_i₀
  nlinarith [mul_lt_mul_of_pos_right hi₀ hM_pos]

end GershgorinCriteria

/-! ### 4. Hurwitz Stability and Stationary Distribution Corollaries -/

section HurwitzAndStationary

variable {V : Type*}

/-- Every invertible, row diagonally dominant real matrix with nonpositive diagonal is Hurwitz
stable. -/
theorem isHurwitzStable_of_diag_nonpos_of_isRowDiagDominant_of_isUnit [Fintype V] [DecidableEq V]
    {K : Matrix V V ℝ} (hdiag : ∀ i, K i i ≤ 0) (hdom : K.IsRowDiagDominant) (hunit : IsUnit K) :
    K.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hev
  refine gershgorin_re_neg_of_diag_nonpos_of_mulVec_eq_smul hdiag hdom hv hev ?_
  rintro rfl; rw [zero_smul] at hev
  have hdet_real : K.det ≠ 0 := by
    have hu := hunit; rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
  have hdet_C : (K.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ))).mpr hdet_real
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdet_C hev)

/-- On a finite nonempty vertex set, for a row-stochastic matrix `A` with strongly connected
interaction digraph whose underlying interaction graph is not bipartite, `competitiveK A` is
Hurwitz stable. -/
theorem isHurwitzStable_competitiveK_of_not_isBipartite [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected)
    (hnbip : ¬ (interactionGraph A).IsBipartite) :
    (competitiveK A).IsHurwitzStable := by
  have hsub := isRowSubstochastic_of_isStochasticMatrix hA
  exact isHurwitzStable_of_diag_nonpos_of_isRowDiagDominant_of_isUnit
    (fun i ↦ competitiveK_nonpos hsub i i) (competitiveK_isRowDiagDominant hsub)
    ((isUnit_competitiveK_iff_not_isBipartite hA hirr).mpr hnbip)

/-- On a finite nonempty vertex set, for a row-stochastic matrix `A` with strongly connected
interaction digraph, `competitiveK A` is Hurwitz stable if and only if `interactionGraph A` is not
bipartite. -/
theorem isHurwitzStable_competitiveK_iff_not_isBipartite [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) :
    (competitiveK A).IsHurwitzStable ↔ ¬ (interactionGraph A).IsBipartite :=
  ⟨fun h ↦ (isUnit_competitiveK_iff_not_isBipartite hA hirr).mp h.isUnit,
    isHurwitzStable_competitiveK_of_not_isBipartite hA hirr⟩

/-- Under Taussky reachability of strictly substochastic rows in `interactionDigraph A`, the
competitive drift matrix `competitiveK A` is both invertible and Hurwitz stable. -/
theorem isUnit_and_isHurwitzStable_competitiveK_of_taussky [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic)
    (hreach : ∀ i : V, ∃ h : V,
      Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1) :
    IsUnit (competitiveK A) ∧ (competitiveK A).IsHurwitzStable := by
  have hdom := competitiveK_isRowDiagDominant hA
  have hunit : IsUnit (competitiveK A) :=
    Matrix.isUnit_of_isRowDiagDominant_of_reachable hdom fun i ↦ by
      obtain ⟨h, hpath, hlt⟩ := hreach i
      rw [← interactionDigraph_competitiveK A, interactionDigraph_def] at hpath
      have hm : 0 < (competitiveK A).rowDomMargin h := by
        rw [competitiveK_rowDomMargin hA h]; linarith
      exact ⟨h, hpath, sub_pos.mp (Matrix.rowDomMargin_def (competitiveK A) h ▸ hm)⟩
  exact ⟨hunit, isHurwitzStable_of_diag_nonpos_of_isRowDiagDominant_of_isUnit
    (fun i ↦ competitiveK_nonpos hA i i) hdom hunit⟩

/-- Under Taussky reachability of strictly substochastic rows in `interactionDigraph A`, the
cooperative drift matrix `cooperativeK A` is both invertible and Hurwitz stable. -/
theorem isUnit_and_isHurwitzStable_cooperativeK_of_taussky [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic)
    (hreach : ∀ i : V, ∃ h : V,
      Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1) :
    IsUnit (cooperativeK A) ∧ (cooperativeK A).IsHurwitzStable := by
  have hdom := cooperativeK_isRowDiagDominant hA
  have hunit : IsUnit (cooperativeK A) :=
    Matrix.isUnit_of_isRowDiagDominant_of_reachable hdom fun i ↦ by
      obtain ⟨h, hpath, hlt⟩ := hreach i
      rw [← interactionDigraph_cooperativeK A, interactionDigraph_def] at hpath
      have hm : 0 < (cooperativeK A).rowDomMargin h := by
        rw [cooperativeK_rowDomMargin hA h]; linarith
      exact ⟨h, hpath, sub_pos.mp (Matrix.rowDomMargin_def (cooperativeK A) h ▸ hm)⟩
  exact ⟨hunit, isHurwitzStable_of_diag_nonpos_of_isRowDiagDominant_of_isUnit
    (cooperativeK_diag_nonpos hA) hdom hunit⟩

/-- For a row-substochastic matrix `A` with strongly connected interaction digraph and at least
one strictly substochastic row, `competitiveK A` is both invertible and Hurwitz stable. -/
theorem isUnit_and_isHurwitzStable_competitiveK_of_irreducible_substochastic
    [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic)
    (hirr : (interactionDigraph A).IsStronglyConnected) (hstrict : ∃ h : V, ∑ j, A h j < 1) :
    IsUnit (competitiveK A) ∧ (competitiveK A).IsHurwitzStable := by
  obtain ⟨h₀, hh₀⟩ := hstrict
  exact isUnit_and_isHurwitzStable_competitiveK_of_taussky hA fun i ↦
    ⟨h₀, Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr i h₀, hh₀⟩

/-- For a row-substochastic matrix `A` with strongly connected interaction digraph and at least
one strictly substochastic row, `cooperativeK A` is both invertible and Hurwitz stable. -/
theorem isUnit_and_isHurwitzStable_cooperativeK_of_irreducible_substochastic
    [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic)
    (hirr : (interactionDigraph A).IsStronglyConnected) (hstrict : ∃ h : V, ∑ j, A h j < 1) :
    IsUnit (cooperativeK A) ∧ (cooperativeK A).IsHurwitzStable := by
  obtain ⟨h₀, hh₀⟩ := hstrict
  exact isUnit_and_isHurwitzStable_cooperativeK_of_taussky hA fun i ↦
    ⟨h₀, Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr i h₀, hh₀⟩

/-- A row-stochastic matrix `A` with strongly connected interaction digraph on a finite nonempty
vertex set admits a unique stationary probability vector `π`, and `π` is strictly positive in
every coordinate. -/
theorem existsUnique_stationaryVec [Fintype V] [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (hirr : (interactionDigraph A).IsStronglyConnected) :
    ∃! π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* A = π := by
  classical
  have hmem : A ∈ Matrix.rowStochastic ℝ V := Matrix.mem_rowStochastic.mpr
    ⟨hA.nonneg, funext fun i ↦ by simp [Matrix.mulVec, dotProduct, hA.row_sum i]⟩
  exact Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hmem
    ((isStronglyConnected_interactionDigraph_iff_isIrreducible hA).mp hirr)

/-- Every right `1`-eigenvector (`A *ᵥ w = w`) of a row-stochastic matrix `A` with strongly
connected interaction digraph is constant across all vertices. -/
theorem eq_const_of_mulVec_eq_self [Fintype V] {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) {w : V → ℝ} (hw : A *ᵥ w = w) (i j : V) :
    w i = w j := by
  let M : ℝ := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ w
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩ w
  have hstep (u v : V) (hwu : w u = M) (hadj : (interactionDigraph A).Adj u v) : w v = M := by
    rw [interactionDigraph_adj] at hadj
    have hAuv_pos : 0 < A u v := lt_of_le_of_ne (hA.nonneg u v) hadj.2.symm
    have hnn : ∀ k ∈ (Finset.univ : Finset V), 0 ≤ A u k * (M - w k) := fun k _ ↦
      mul_nonneg (hA.nonneg u k) (sub_nonneg.mpr (Finset.le_sup' w (Finset.mem_univ k)))
    have hAw_u : ∑ k, A u k * w k = w u := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hw u
    have hsum_zero : ∑ k, A u k * (M - w k) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hA.row_sum u, hAw_u, hwu]; ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero v (Finset.mem_univ v)
    linarith [(mul_eq_zero.mp hzero).resolve_left hAuv_pos.ne']
  have hall (x : V) : w x = M := by
    induction Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr r₀ x with
    | refl => exact hr₀.symm
    | @tail b c _ hbc ih => exact hstep b c ih hbc
  rw [hall i, hall j]

/-- The rank-one-shifted cooperative synchronization matrix
`cooperativeSyncK A π = A - I - 1 ⊗ π`, which shifts the neutral consensus eigenvalue `0` of
`cooperativeK A` to `-1` while preserving all transverse eigenvalues. -/
def cooperativeSyncK [DecidableEq V] (A : Matrix V V ℝ) (π : V → ℝ) : Matrix V V ℝ :=
  A - 1 - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π

/-- Definitional expansion of `cooperativeSyncK`. -/
theorem cooperativeSyncK_def [DecidableEq V] (A : Matrix V V ℝ) (π : V → ℝ) :
    cooperativeSyncK A π = A - 1 - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π := by rfl

/-- Entrywise evaluation of `cooperativeSyncK A π`. -/
@[simp, grind =]
theorem cooperativeSyncK_apply [DecidableEq V] (A : Matrix V V ℝ) (π : V → ℝ) (i j : V) :
    cooperativeSyncK A π i j = cooperativeK A i j - π j := by
  simp [cooperativeSyncK_def, cooperativeK_def, Matrix.vecMulVec_apply]

/-- Matrix-vector action of `cooperativeSyncK A π` in terms of `cooperativeK A` and `π ⬝ᵥ x`. -/
theorem cooperativeSyncK_mulVec [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (π x : V → ℝ) :
    cooperativeSyncK A π *ᵥ x = cooperativeK A *ᵥ x - (π ⬝ᵥ x) • (1 : V → ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, cooperativeSyncK_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

/-- For a row-stochastic matrix `A` with strongly connected interaction digraph and positive
stationary probability vector `π` (`∑ i, π i = 1` and `π ᵥ* A = π`), `cooperativeSyncK A π` is
Hurwitz stable. -/
theorem isHurwitzStable_cooperativeSyncK [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) {π : V → ℝ} (hπ_pos : ∀ i, 0 < π i)
    (hπ_sum : ∑ i, π i = 1) (hπA : π ᵥ* A = π) :
    (cooperativeSyncK A π).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hev
  let S : ℂ := ∑ j, (π j : ℂ) * v j
  have hK_map : (cooperativeK A).map (algebraMap ℝ ℂ) *ᵥ v = A.map (algebraMap ℝ ℂ) *ᵥ v - v := by
    rw [← RingHom.mapMatrix_apply, cooperativeK_def, map_sub, map_one, RingHom.mapMatrix_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec]
  have hrow (i : V) : ((cooperativeK A).map (algebraMap ℝ ℂ) *ᵥ v) i - S = z * v i := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      cooperativeSyncK_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
      Pi.smul_apply, smul_eq_mul] using congr_fun hev i
  have hπ_K : ∑ i : V, (π i : ℂ) * ((cooperativeK A).map (algebraMap ℝ ℂ) *ᵥ v) i = 0 := by
    have hexp (i : V) : ((cooperativeK A).map (algebraMap ℝ ℂ) *ᵥ v) i =
        (∑ j, (A i j : ℂ) * v j) - v i := by
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap] using
        congr_fun hK_map i
    simp_rw [hexp, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap : ∑ i : V, ∑ j : V, (π i : ℂ) * ((A i j : ℂ) * v j) = S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hπAj : ∑ i : V, (π i : ℂ) * (A i j : ℂ) = (π j : ℂ) := by
        exact_mod_cast (by simpa [Matrix.vecMul, dotProduct] using congr_fun hπA j :
          ∑ i : V, π i * A i j = π j)
      simp_rw [← mul_assoc, ← Finset.sum_mul, hπAj]
    rw [hswap, sub_self]
  have hS_eig : -S = z * S := by
    have h1 : ∑ i : V, (π i : ℂ) * (((cooperativeK A).map (algebraMap ℝ ℂ) *ᵥ v) i - S) =
        ∑ i : V, (π i : ℂ) * (z * v i) := Finset.sum_congr rfl fun i _ ↦ by rw [hrow i]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    have h2 : ∑ i : V, (π i : ℂ) * (z * v i) = z * S := by
      simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hπ_sum_C : ∑ i : V, (π i : ℂ) = 1 := by exact_mod_cast hπ_sum
    rwa [hπ_K, hπ_sum_C, one_mul, zero_sub, h2] at h1
  by_cases hS : S = 0
  · have hev_K : (cooperativeK A).map (algebraMap ℝ ℂ) *ᵥ v = z • v :=
      funext fun i ↦ by have hi := hrow i; rwa [hS, sub_zero] at hi
    by_cases hz : z = 0
    · subst hz; rw [zero_smul, hK_map, sub_eq_zero] at hev_K
      have hre_eq : A *ᵥ (fun j ↦ (v j).re) = fun i ↦ (v i).re := funext fun i ↦ by
        have hi : Complex.reCLM ((A.map (algebraMap ℝ ℂ) *ᵥ v) i) = (v i).re :=
          congr_arg Complex.re (congr_fun hev_K i)
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, map_sum,
          Complex.reCLM_apply, Complex.re_ofReal_mul] at hi; exact hi
      have him_eq : A *ᵥ (fun j ↦ (v j).im) = fun i ↦ (v i).im := funext fun i ↦ by
        have hi : Complex.imCLM ((A.map (algebraMap ℝ ℂ) *ᵥ v) i) = (v i).im :=
          congr_arg Complex.im (congr_fun hev_K i)
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, map_sum,
          Complex.imCLM_apply, Complex.im_ofReal_mul] at hi; exact hi
      let i₀ : V := Classical.arbitrary V
      have hv_const (j : V) : v j = v i₀ :=
        Complex.ext (eq_const_of_mulVec_eq_self hA hirr hre_eq j i₀)
          (eq_const_of_mulVec_eq_self hA hirr him_eq j i₀)
      have hpos_sum : 0 < ∑ j : V, π j := Finset.sum_pos (fun j _ ↦ hπ_pos j) Finset.univ_nonempty
      have hS_val : S = ((∑ j : V, π j : ℝ) : ℂ) * v i₀ := by
        simp only [S, hv_const, ← Finset.sum_mul, Complex.ofReal_sum]
      have hvi₀ : v i₀ = 0 := (mul_eq_zero.mp (hS_val ▸ hS)).resolve_left
        (Complex.ofReal_ne_zero.mpr hpos_sum.ne')
      exact absurd (funext fun j ↦ (hv_const j).trans hvi₀) hv
    · have hsub := isRowSubstochastic_of_isStochasticMatrix hA
      exact gershgorin_re_neg_of_diag_nonpos_of_mulVec_eq_smul
        (cooperativeK_diag_nonpos hsub) (cooperativeK_isRowDiagDominant hsub) hv hev_K hz
  · have hz1 : (z + 1) * S = 0 := by linear_combination -hS_eig
    rw [eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz1).resolve_right hS)]; norm_num

end HurwitzAndStationary

end Papers.arxiv_2509_13493
