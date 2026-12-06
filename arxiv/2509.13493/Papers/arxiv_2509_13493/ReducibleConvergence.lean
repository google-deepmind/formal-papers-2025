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

public import Papers.arxiv_2509_13493.Defs
public import Papers.arxiv_2509_13493.GraphHierarchy
public import Papers.arxiv_2509_13493.ReducibleForcing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Papers.arxiv_2509_13493.ForcingDynamics
import Papers.arxiv_2509_13493.IrreducibleConvergence

/-!
# Almost-Sure Convergence on Reducible Interaction Graphs

This module proves the hierarchical almost-sure convergence and synchronization theorem for mixed
competitive and cooperative reinforced stochastic dynamics on finite reducible interaction graphs,
the two-class `(R₁, T₁)` competitive system corollary, and a non-vacuous four-agent multi-level
mixed witness, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13493.reducible_mixed_ae_convergence`: hierarchical strong-induction
  convergence theorem covering level-`0` cooperative synchronization, level-`0` competitive
  bipartite/non-bipartite dichotomy, and recursive level-`m + 1` equilibrium formulas using the
  repaired drift matrices `competitiveK` and `cooperativeK`.
- `Papers.arxiv_2509_13493.reducible_two_class_ae_convergence`: two-class `(R₁, T₁)`
  competitive system corollary combining irreducible convergence on `R₁` with forced convergence
  on `T₁`.
- `Papers.arxiv_2509_13493.mixedWitnessMatrix`,
  `Papers.arxiv_2509_13493.mixedWitnessAttitude`,
  `Papers.arxiv_2509_13493.isStochasticMatrix_mixedWitnessMatrix`,
  `Papers.arxiv_2509_13493.exists_reducible_mixed_nonvacuous_witness`: non-vacuous four-agent
  multi-level mixed reducible witness containing competitive and cooperative classes across levels
  `0`, `1`, and `2`.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section
  `\label{sec:reducble_graph}`, two-class `(R₁, T₁)` equations `\eqref{mainEQN1}`–`\eqref{RED}` at
  lines 345–372, and main reducible-graph convergence theorem at lines 553–576).

## Formalization Notes

- In the main theorem of Section `\label{sec:reducble_graph}` (`Main-arxiv.tex`, line 565), the
  displayed competitive drift matrix `2 diag(A_{m,h}) + I_{N_{m,h}} - A_{m,h}` has a sign typo on
  the identity matrix; the genuine drift matrix from equations `\eqref{equation5}`,
  `\eqref{EQNz}`, `\eqref{EQNm1}`, and `\eqref{EQNm}` is
  `competitiveK = 2 diag(A_{m,h}) - I_{N_{m,h}} - A_{m,h}`.
- Non-degeneracy `P(Z_inf^{(C)} = x) < 1` for level-`0` cooperative or bipartite competitive
  classes requires restricted conditional uncorrelatedness and non-polar initial state on `C`,
  parallel to the irreducible theorems in `IrreducibleConvergence.lean`. See
  `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Main Theorem for Mixed Reducible Graphs (Section 3.2) -/

section ReducibleMainTheorem

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

private lemma stronglyMeasurable_finsetCompetitiveForcing_limit [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S : Finset V) {zLim : Ω → V → ℝ}
    (hz_meas : ∀ j : V, StronglyMeasurable[mΩ] (fun ω ↦ zLim ω j)) (i : S) :
    StronglyMeasurable[mΩ]
      (fun ω ↦ finsetCompetitiveForcing A S (fun _ _ ↦ zLim ω) 0 ω i) := by
  simp only [finsetCompetitiveForcing_apply]
  split_ifs
  · exact stronglyMeasurable_const
  · simp_rw [div_eq_mul_inv]
    exact StronglyMeasurable.mul_const
      (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        (stronglyMeasurable_const.sub (hz_meas k)).const_mul _) _

private lemma stronglyMeasurable_finsetCooperativeForcing_limit [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (S : Finset V) {zLim : Ω → V → ℝ}
    (hz_meas : ∀ j : V, StronglyMeasurable[mΩ] (fun ω ↦ zLim ω j)) (i : S) :
    StronglyMeasurable[mΩ]
      (fun ω ↦ finsetCooperativeForcing A S (fun _ _ ↦ zLim ω) 0 ω i) := by
  simp only [finsetCooperativeForcing_apply]
  split_ifs
  · exact stronglyMeasurable_const
  · simp_rw [div_eq_mul_inv]
    exact StronglyMeasurable.mul_const
      (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ (hz_meas k).const_mul _) _

private lemma exists_clamped_inv_mulVec_limit [DecidableEq V] {P : Measure Ω} (S : Finset V)
    (K : Matrix S S ℝ) {cLim : Ω → S → ℝ}
    (hc_meas : ∀ j : S, StronglyMeasurable[mΩ] (fun ω ↦ cLim ω j)) {Z : ℕ → Ω → V → ℝ}
    (hZ_Icc : ∀ n ω (i : S), Z n ω i.1 ∈ Set.Icc (0 : ℝ) 1)
    (h_tend : ∀ᵐ ω ∂P, ∀ i : S,
      Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 ((-(K⁻¹ *ᵥ cLim ω)) i))) :
    ∃ zS : Ω → S → ℝ,
      (∀ i : S, StronglyMeasurable[mΩ] (fun ω ↦ zS ω i)) ∧
      (∀ ω (i : S), zS ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : S, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zS ω i))) := by
  let rawLim : Ω → S → ℝ := fun ω ↦ -(K⁻¹ *ᵥ cLim ω)
  let zS : Ω → S → ℝ := fun ω i ↦ max 0 (min 1 (rawLim ω i))
  have hraw_meas : ∀ i : S, StronglyMeasurable[mΩ] (fun ω ↦ rawLim ω i) := fun i ↦ by
    have hexp : (fun ω ↦ rawLim ω i) = fun ω ↦ ∑ j : S, (-K⁻¹ i j) * cLim ω j := by
      ext ω
      simp only [rawLim, Pi.neg_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib,
        neg_mul]
    rw [hexp]
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hc_meas j).const_mul _
  refine ⟨zS, fun i ↦ stronglyMeasurable_const.sup (stronglyMeasurable_const.inf (hraw_meas i)),
    fun ω i ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩, ?_⟩
  filter_upwards [h_tend] with ω hω i
  have hmem : rawLim ω i ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (hω i) (Filter.Eventually.of_forall fun n ↦ hZ_Icc n ω i)
  have hclamp : zS ω i = rawLim ω i := by
    dsimp only [zS]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
  rw [hclamp]
  exact hω i

private lemma exists_class_limit_level_zero [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {att : V → Attitude}
    (hclass_att : ∀ C : (interactionDigraph A).SCC,
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative))
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedDynamics r A att ℱ P Z Y)
    (C : (interactionDigraph A).SCC) (hC : C ∈ sccAtLevel (interactionDigraph A) 0) :
    ∃ zC : Ω → C.finset → ℝ,
      (∀ i : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ zC ω i)) ∧
      (∀ ω (i : C.finset), zC ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC ω i))) := by
  have : Nonempty C.finset := C.finset_nonempty.to_subtype
  obtain ⟨hA_C, hirr_C⟩ := isStochasticMatrix_finsetDiagBlock_of_level_zero hA hC
  rcases hclass_att C with hcomp | hcoop
  · have hdyn_C := isCompetitiveDynamics_finsetState_of_level_zero hdyn hC hcomp
    obtain ⟨⟨zC, hz_meas, hz_Icc, htend⟩, _, _⟩ :=
      competitive_irreducible_convergence hr hA_C hirr_C hdyn_C
    simp_rw [finsetState_apply] at htend
    exact ⟨zC, hz_meas, hz_Icc, htend⟩
  · have hdyn_C := isCooperativeDynamics_finsetState_of_level_zero hdyn hC hcoop
    obtain ⟨z_scalar, hz_meas, hz_Icc, htend, _⟩ :=
      cooperative_ae_synchronization hr hA_C hirr_C hdyn_C
    simp_rw [finsetState_apply] at htend
    exact ⟨fun ω _ ↦ z_scalar ω, fun _ ↦ hz_meas, fun ω _ ↦ hz_Icc ω, htend⟩

private lemma exists_class_limit_level_succ [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {att : V → Attitude}
    (hclass_att : ∀ C : (interactionDigraph A).SCC,
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative))
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedDynamics r A att ℱ P Z Y)
    {m : ℕ} (zPrev : Ω → V → ℝ)
    (hzPrev_meas : ∀ j : V, StronglyMeasurable[mΩ] (fun ω ↦ zPrev ω j))
    (hzPrev_tend : ∀ᵐ ω ∂P, ∀ j : V,
      sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) ≤ m →
      Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zPrev ω j)))
    (C : (interactionDigraph A).SCC) (hC : C ∈ sccAtLevel (interactionDigraph A) (m + 1)) :
    ∃ zC : Ω → C.finset → ℝ,
      (∀ i : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ zC ω i)) ∧
      (∀ ω (i : C.finset), zC ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC ω i))) := by
  obtain ⟨hsub, _, _, hreach⟩ :=
    isRowSubstochastic_and_taussky_finsetDiagBlock_of_level_succ hA hC
  have hlow_ae : ∀ᵐ ω ∂P, ∀ j : V,
      sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) <
        sccLevel (interactionDigraph A) C →
      Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zPrev ω j)) := by
    filter_upwards [hzPrev_tend] with ω hω j hj
    rw [sccLevel_eq_iff.mpr hC] at hj
    exact hω j (Nat.lt_succ_iff.mp hj)
  have hbase := (isMixedDynamics_iff r A att ℱ P Z Y).mp hdyn |>.1
  have hZ_Icc : ∀ n ω (i : C.finset), Z n ω i.1 ∈ Set.Icc (0 : ℝ) 1 :=
    fun n ω i ↦ hbase.Z_mem_Icc hr n ω i.1
  rcases hclass_att C with hcomp | hcoop
  · have hdyn_C := isCompetitiveForcingDynamics_finsetState hr hA hdyn C hcomp
    let qLim : Ω → C.finset → ℝ := fun ω i ↦
      finsetCompetitiveForcing A C.finset (fun _ _ ↦ zPrev ω) 0 ω i
    have hq_ae : ∀ᵐ ω ∂P, ∀ i : C.finset,
        Tendsto (fun n ↦ finsetCompetitiveForcing A C.finset Z n ω i) atTop (𝓝 (qLim ω i)) :=
      hlow_ae.mono fun ω hω i ↦ tendsto_finsetCompetitiveForcing_of_lower_tendsto C hω i
    have hfor := competitiveForcing_isUnit_and_ae_tendsto hr hsub hreach hdyn_C hq_ae
    have htend_for := hfor.2.2
    simp_rw [finsetState_apply] at htend_for
    have hq_meas := fun j ↦
      stronglyMeasurable_finsetCompetitiveForcing_limit A C.finset hzPrev_meas j
    have hc_meas : ∀ j : C.finset, StronglyMeasurable[mΩ]
        (fun ω ↦ competitiveForcingC (finsetDiagBlock A C.finset) (qLim ω) j) := fun j ↦ by
      simp_rw [competitiveForcingC_apply]
      exact ((hq_meas j).const_mul _).const_add _
    exact exists_clamped_inv_mulVec_limit C.finset (competitiveK (finsetDiagBlock A C.finset))
      hc_meas hZ_Icc htend_for
  · have hdyn_C := isCooperativeForcingDynamics_finsetState hr hA hdyn C hcoop
    let qLim : Ω → C.finset → ℝ := fun ω i ↦
      finsetCooperativeForcing A C.finset (fun _ _ ↦ zPrev ω) 0 ω i
    have hq_ae : ∀ᵐ ω ∂P, ∀ i : C.finset,
        Tendsto (fun n ↦ finsetCooperativeForcing A C.finset Z n ω i) atTop (𝓝 (qLim ω i)) :=
      hlow_ae.mono fun ω hω i ↦ tendsto_finsetCooperativeForcing_of_lower_tendsto C hω i
    have hfor := cooperativeForcing_isUnit_and_ae_tendsto hr hsub hreach hdyn_C hq_ae
    have htend_for := hfor.2.2
    simp_rw [finsetState_apply] at htend_for
    have hq_meas := fun j ↦
      stronglyMeasurable_finsetCooperativeForcing_limit A C.finset hzPrev_meas j
    have hc_meas : ∀ j : C.finset, StronglyMeasurable[mΩ]
        (fun ω ↦ cooperativeForcingC (finsetDiagBlock A C.finset) (qLim ω) j) := fun j ↦ by
      simp_rw [cooperativeForcingC_apply]
      exact (hq_meas j).const_mul _
    exact exists_clamped_inv_mulVec_limit C.finset (cooperativeK (finsetDiagBlock A C.finset))
      hc_meas hZ_Icc htend_for

private lemma exists_level_le_limit [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {att : V → Attitude}
    (hclass_att : ∀ C : (interactionDigraph A).SCC,
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative))
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedDynamics r A att ℱ P Z Y)
    (M : ℕ) :
    ∃ zM : Ω → V → ℝ,
      (∀ j : V, StronglyMeasurable[mΩ] (fun ω ↦ zM ω j)) ∧
      (∀ ω j, zM ω j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ ω ∂P, ∀ j : V,
        sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) ≤ M →
        Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zM ω j)) := by
  classical
  let D := interactionDigraph A
  induction M with
  | zero =>
    let hex : ∀ C : D.SCC, ∃ zC : Ω → C.finset → ℝ,
        (∀ i : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ zC ω i)) ∧
        (∀ ω (i : C.finset), zC ω i ∈ Set.Icc (0 : ℝ) 1) ∧
        (C ∈ sccAtLevel D 0 →
          ∀ᵐ ω ∂P, ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC ω i))) :=
      fun C ↦ by
        by_cases hC : C ∈ sccAtLevel D 0
        · obtain ⟨zC, hm, hI, ht⟩ := exists_class_limit_level_zero hr hA hclass_att hdyn C hC
          exact ⟨zC, hm, hI, fun _ ↦ ht⟩
        · exact ⟨fun _ _ ↦ 0, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ by norm_num,
            fun h ↦ absurd h hC⟩
    choose zC hz_meas hz_Icc hz_tend using hex
    let z0 : Ω → V → ℝ := fun ω j ↦ zC (D.toSCC j) ω ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
    have hae_all : ∀ᵐ ω ∂P, ∀ C ∈ sccAtLevelFinset D 0,
        ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC C ω i)) := by
      have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
      let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
      refine ae_all_iff.mpr fun C ↦ ?_
      by_cases hC : C ∈ sccAtLevel D 0
      · exact (hz_tend C hC).mono fun ω hω _ ↦ hω
      · exact ae_of_all P fun _ hmem ↦ absurd (mem_sccAtLevelFinset.mp hmem) hC
    refine ⟨z0, fun j ↦ hz_meas (D.toSCC j) ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩,
      fun ω j ↦ hz_Icc (D.toSCC j) ω ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩, ?_⟩
    filter_upwards [hae_all] with ω hω j hj
    have hj0 : D.toSCC j ∈ sccAtLevel D 0 := sccLevel_eq_iff.mp (Nat.le_zero.mp hj)
    exact hω (D.toSCC j) (mem_sccAtLevelFinset.mpr hj0) ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
  | succ m ih =>
    obtain ⟨zM, hzM_meas, hzM_Icc, hzM_tend⟩ := ih
    let hex : ∀ C : D.SCC, ∃ zC : Ω → C.finset → ℝ,
        (∀ i : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ zC ω i)) ∧
        (∀ ω (i : C.finset), zC ω i ∈ Set.Icc (0 : ℝ) 1) ∧
        (C ∈ sccAtLevel D (m + 1) →
          ∀ᵐ ω ∂P, ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC ω i))) :=
      fun C ↦ by
        by_cases hC : C ∈ sccAtLevel D (m + 1)
        · obtain ⟨zC, hm, hI, ht⟩ :=
            exists_class_limit_level_succ hr hA hclass_att hdyn zM hzM_meas hzM_tend C hC
          exact ⟨zC, hm, hI, fun _ ↦ ht⟩
        · exact ⟨fun _ _ ↦ 0, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ by norm_num,
            fun h ↦ absurd h hC⟩
    choose zC hz_meas hz_Icc hz_tend using hex
    let zNext : Ω → V → ℝ := fun ω j ↦
      if sccLevel D (D.toSCC j) = m + 1
        then zC (D.toSCC j) ω ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
        else zM ω j
    have hae_succ : ∀ᵐ ω ∂P, ∀ C ∈ sccAtLevelFinset D (m + 1),
        ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC C ω i)) := by
      have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
      let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
      refine ae_all_iff.mpr fun C ↦ ?_
      by_cases hC : C ∈ sccAtLevel D (m + 1)
      · exact (hz_tend C hC).mono fun ω hω _ ↦ hω
      · exact ae_of_all P fun _ hmem ↦ absurd (mem_sccAtLevelFinset.mp hmem) hC
    refine ⟨zNext, fun j ↦ ?_, fun ω j ↦ ?_, ?_⟩
    · dsimp only [zNext]
      split_ifs
      · exact hz_meas (D.toSCC j) ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
      · exact hzM_meas j
    · dsimp only [zNext]
      split_ifs
      · exact hz_Icc (D.toSCC j) ω ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
      · exact hzM_Icc ω j
    · filter_upwards [hzM_tend, hae_succ] with ω hprev hsucc j hj
      dsimp only [zNext, D]
      rcases Nat.of_le_succ hj with hle | heq
      · have hne : sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) ≠ m + 1 := by
          omega
        simp only [hne, ↓reduceIte]
        exact hprev j hle
      · simp only [heq, ↓reduceIte]
        exact hsucc ((interactionDigraph A).toSCC j)
          (mem_sccAtLevelFinset.mpr (sccLevel_eq_iff.mp heq)) ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩

private lemma ae_bipartite_limit_eq {P : Measure Ω} {S : Finset V} {Z : ℕ → Ω → V → ℝ}
    {Z_inf : Ω → V → ℝ}
    (htend : ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i)))
    {I J : Set S} {Z_C : Ω → ℝ}
    (htend_C : ∀ᵐ ω ∂P,
      (∀ i ∈ I, Tendsto (fun n ↦ finsetState Z S n ω i) atTop (𝓝 (Z_C ω))) ∧
      (∀ i ∈ J, Tendsto (fun n ↦ finsetState Z S n ω i) atTop (𝓝 (1 - Z_C ω)))) :
    ∀ᵐ ω ∂P,
      (∀ i : S, i ∈ I → Z_inf ω i.1 = Z_C ω) ∧
      (∀ i : S, i ∈ J → Z_inf ω i.1 = 1 - Z_C ω) := by
  simp_rw [finsetState_apply] at htend_C
  filter_upwards [htend, htend_C] with ω hω1 hω2
  exact ⟨fun i hiI ↦ tendsto_nhds_unique (hω1 i.1) (hω2.1 i hiI),
    fun i hiJ ↦ tendsto_nhds_unique (hω1 i.1) (hω2.2 i hiJ)⟩

/-- **Main Theorem of Section 3.2 (Hierarchical convergence and synchronization on mixed reducible
interaction graphs)**: for a finite agent network `(V, A)` with Robbins–Monro step sizes
`IsStepSize r`, uniform class attitudes `hclass_att`, and mixed dynamics
`IsMixedDynamics r A att ℱ P Z Y`, `Z n` converges almost surely coordinatewise to a measurable
`[0, 1]^V`-valued limit `Z_inf` satisfying:
1. Every level-`0` cooperative class `C` synchronizes to a common random variable `Z_C` in
   `[0, 1]` (non-degenerate under restricted `IsCondUncorrelated` and non-polar `Z 0` on `C`).
2. Every level-`0` competitive class `C` either anti-synchronizes to `(Z_C, 1 - Z_C)` on any
   bipartition `(I, J)` of `interactionGraph (finsetDiagBlock A C.finset)` (non-degenerate under
   restricted `IsCondUncorrelated` and non-polar `Z 0` on `C`) or converges a.s. to `1 / 2` when
   `interactionGraph (finsetDiagBlock A C.finset)` is not bipartite.
3. For every higher-level class `C` of level `m + 1`, both
   `competitiveK (finsetDiagBlock A C.finset)` and `cooperativeK (finsetDiagBlock A C.finset)` are
   invertible, and `Z_inf` on `C.finset` satisfies the repaired hierarchical linear equilibrium
   equation in terms of lower-level limits. -/
theorem reducible_mixed_ae_convergence [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (att : V → Attitude)
    (hclass_att : ∀ C : (interactionDigraph A).SCC,
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative))
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedDynamics r A att ℱ P Z Y) :
    ∃ Z_inf : Ω → V → ℝ,
      (∀ i : V, StronglyMeasurable[mΩ] (fun ω ↦ Z_inf ω i)) ∧
      (∀ ω i, Z_inf ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i))) ∧
      (∀ C : (interactionDigraph A).SCC,
        C ∈ sccAtLevel (interactionDigraph A) 0 →
        (∀ i ∈ C.carrier, att i = .cooperative) →
        ∃ Z_C : Ω → ℝ, StronglyMeasurable[mΩ] Z_C ∧ (∀ ω, Z_C ω ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z_inf ω i = Z_C ω) ∧
          (IsCondUncorrelated (finsetState Y C.finset) ℱ P →
            ¬ (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z 0 ω i = 0) →
            ¬ (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z 0 ω i = 1) →
            ∀ x ∈ Set.Icc (0 : ℝ) 1, P {ω | Z_C ω = x} < 1)) ∧
      (∀ C : (interactionDigraph A).SCC,
        C ∈ sccAtLevel (interactionDigraph A) 0 →
        (∀ i ∈ C.carrier, att i = .competitive) →
        (¬ (interactionGraph (finsetDiagBlock A C.finset)).IsBipartite →
          ∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z_inf ω i = (1 / 2 : ℝ)) ∧
        ∀ I J : Set C.finset, Disjoint I J → I ∪ J = Set.univ →
          (interactionGraph (finsetDiagBlock A C.finset)).IsBipartiteWith I J →
          ∃ Z_C : Ω → ℝ, StronglyMeasurable[mΩ] Z_C ∧ (∀ ω, Z_C ω ∈ Set.Icc (0 : ℝ) 1) ∧
            (∀ᵐ ω ∂P,
              (∀ i : C.finset, i ∈ I → Z_inf ω i.1 = Z_C ω) ∧
              (∀ i : C.finset, i ∈ J → Z_inf ω i.1 = 1 - Z_C ω)) ∧
            (IsCondUncorrelated (finsetState Y C.finset) ℱ P →
              ¬ (∀ᵐ ω ∂P,
                (∀ i : C.finset, i ∈ I → Z 0 ω i.1 = 0) ∧
                (∀ i : C.finset, i ∈ J → Z 0 ω i.1 = 1)) →
              ¬ (∀ᵐ ω ∂P,
                (∀ i : C.finset, i ∈ I → Z 0 ω i.1 = 1) ∧
                (∀ i : C.finset, i ∈ J → Z 0 ω i.1 = 0)) →
              ∀ x ∈ Set.Icc (0 : ℝ) 1, P {ω | Z_C ω = x} < 1)) ∧
      (∀ m : ℕ, ∀ C ∈ sccAtLevel (interactionDigraph A) (m + 1),
        IsUnit (competitiveK (finsetDiagBlock A C.finset)) ∧
        IsUnit (cooperativeK (finsetDiagBlock A C.finset)) ∧
        ((∀ i ∈ C.carrier, att i = .competitive) →
          ∀ᵐ ω ∂P, (fun i : C.finset ↦ Z_inf ω i.1) =
            -((competitiveK (finsetDiagBlock A C.finset))⁻¹ *ᵥ
              ((fun i : C.finset ↦ 1 - A i.1 i.1) -
                ∑ t ∈ Finset.range (m + 1),
                  ∑ C' ∈ sccAtLevelFinset (interactionDigraph A) t,
                    finsetInfluenceBlock A C.finset C'.finset *ᵥ
                      (fun j : C'.finset ↦ Z_inf ω j.1)))) ∧
        ((∀ i ∈ C.carrier, att i = .cooperative) →
          ∀ᵐ ω ∂P, (fun i : C.finset ↦ Z_inf ω i.1) =
            -((cooperativeK (finsetDiagBlock A C.finset))⁻¹ *ᵥ
              (∑ t ∈ Finset.range (m + 1),
                ∑ C' ∈ sccAtLevelFinset (interactionDigraph A) t,
                  finsetInfluenceBlock A C.finset C'.finset *ᵥ
                    (fun j : C'.finset ↦ Z_inf ω j.1))))) := by
  let D := interactionDigraph A
  obtain ⟨Z_inf, hZ_meas, hZ_Icc, hZ_le⟩ :=
    exists_level_le_limit hr hA hclass_att hdyn (Fintype.card V)
  have htend : ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i)) :=
    hZ_le.mono fun ω hω i ↦ hω i (sccLevel_lt_card D (D.toSCC i)).le
  refine ⟨Z_inf, hZ_meas, hZ_Icc, htend, ?_, ?_, ?_⟩
  · intro C hC hcoop
    have : Nonempty C.finset := C.finset_nonempty.to_subtype
    obtain ⟨hA_C, hirr_C⟩ := isStochasticMatrix_finsetDiagBlock_of_level_zero hA hC
    have hdyn_C := isCooperativeDynamics_finsetState_of_level_zero hdyn hC hcoop
    have hae_sync : ∀ {Z_C : Ω → ℝ},
        (∀ᵐ ω ∂P, ∀ i : C.finset,
          Tendsto (fun n ↦ finsetState Z C.finset n ω i) atTop (𝓝 (Z_C ω))) →
        ∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z_inf ω i = Z_C ω := by
      intro Z_C htend_C
      simp_rw [finsetState_apply] at htend_C
      filter_upwards [htend, htend_C] with ω hω1 hω2 i hi
      exact tendsto_nhds_unique (hω1 i)
        (hω2 ⟨i, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi)⟩)
    by_cases hhyp : IsCondUncorrelated (finsetState Y C.finset) ℱ P ∧
        ¬ (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z 0 ω i = 0) ∧
        ¬ (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z 0 ω i = 1)
    · have hnot0 : ¬ (∀ᵐ ω ∂P, ∀ i : C.finset, finsetState Z C.finset 0 ω i = 0) := fun h ↦
        hhyp.2.1 (h.mono fun ω hω i hi ↦ by
          simpa only [finsetState_apply] using
            hω ⟨i, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi)⟩)
      have hnot1 : ¬ (∀ᵐ ω ∂P, ∀ i : C.finset, finsetState Z C.finset 0 ω i = 1) := fun h ↦
        hhyp.2.2 (h.mono fun ω hω i hi ↦ by
          simpa only [finsetState_apply] using
            hω ⟨i, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi)⟩)
      obtain ⟨Z_C, hZC_meas, hZC_Icc, htend_C, hndeg⟩ :=
        cooperative_convergence_and_nondegenerate hr hA_C hirr_C hdyn_C hhyp.1 hnot0 hnot1
      exact ⟨Z_C, hZC_meas, hZC_Icc, hae_sync htend_C, fun _ _ _ ↦ hndeg⟩
    · obtain ⟨Z_C, hZC_meas, hZC_Icc, htend_C, _⟩ :=
        cooperative_ae_synchronization hr hA_C hirr_C hdyn_C
      exact ⟨Z_C, hZC_meas, hZC_Icc, hae_sync htend_C, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hhyp⟩
  · intro C hC hcomp
    have : Nonempty C.finset := C.finset_nonempty.to_subtype
    obtain ⟨hA_C, hirr_C⟩ := isStochasticMatrix_finsetDiagBlock_of_level_zero hA hC
    have hdyn_C := isCompetitiveDynamics_finsetState_of_level_zero hdyn hC hcomp
    refine ⟨fun hnbip ↦ ?_, fun I J hdisj huniv hbip ↦ ?_⟩
    · have htend_half :=
        competitive_ae_tendsto_half_of_not_isBipartite hr hA_C hirr_C hnbip hdyn_C
      simp_rw [finsetState_apply] at htend_half
      filter_upwards [htend, htend_half] with ω hω1 hω2 i hi
      exact tendsto_nhds_unique (hω1 i)
        (hω2 ⟨i, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi)⟩)
    · by_cases hhyp : IsCondUncorrelated (finsetState Y C.finset) ℱ P ∧
          ¬ (∀ᵐ ω ∂P,
            (∀ i : C.finset, i ∈ I → Z 0 ω i.1 = 0) ∧
            (∀ i : C.finset, i ∈ J → Z 0 ω i.1 = 1)) ∧
          ¬ (∀ᵐ ω ∂P,
            (∀ i : C.finset, i ∈ I → Z 0 ω i.1 = 1) ∧
            (∀ i : C.finset, i ∈ J → Z 0 ω i.1 = 0))
      · have hnot01 : ¬ (∀ᵐ ω ∂P,
            (∀ i : C.finset, i ∈ I → finsetState Z C.finset 0 ω i = 0) ∧
            (∀ i : C.finset, i ∈ J → finsetState Z C.finset 0 ω i = 1)) := by
          simpa only [finsetState_apply] using hhyp.2.1
        have hnot10 : ¬ (∀ᵐ ω ∂P,
            (∀ i : C.finset, i ∈ I → finsetState Z C.finset 0 ω i = 1) ∧
            (∀ i : C.finset, i ∈ J → finsetState Z C.finset 0 ω i = 0)) := by
          simpa only [finsetState_apply] using hhyp.2.2
        obtain ⟨Z_C, hZC_meas, hZC_Icc, htend_C, hndeg⟩ :=
          competitive_bipartite_convergence_and_nondegenerate hr hA_C hirr_C hdisj huniv hbip
            hdyn_C hhyp.1 hnot01 hnot10
        exact ⟨Z_C, hZC_meas, hZC_Icc, ae_bipartite_limit_eq htend htend_C, fun _ _ _ ↦ hndeg⟩
      · obtain ⟨Z_C, hZC_meas, hZC_Icc, htend_C⟩ :=
          competitive_bipartite_ae_synchronization hr hA_C hirr_C hdisj huniv hbip hdyn_C
        exact ⟨Z_C, hZC_meas, hZC_Icc, ae_bipartite_limit_eq htend htend_C,
          fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hhyp⟩
  · intro m C hC
    obtain ⟨hsub, _, _, hreach⟩ :=
      isRowSubstochastic_and_taussky_finsetDiagBlock_of_level_succ hA hC
    have hunit_comp : IsUnit (competitiveK (finsetDiagBlock A C.finset)) :=
      isUnit_competitiveK_of_taussky hsub hreach
    have hunit_coop : IsUnit (cooperativeK (finsetDiagBlock A C.finset)) :=
      isUnit_cooperativeK_of_taussky hsub hreach
    refine ⟨hunit_comp, hunit_coop, fun hcomp ↦ ?_, fun hcoop ↦ ?_⟩
    · have hdyn_C := isCompetitiveForcingDynamics_finsetState hr hA hdyn C hcomp
      let qLim : Ω → C.finset → ℝ := fun ω i ↦
        finsetCompetitiveForcing A C.finset (fun _ _ ↦ Z_inf ω) 0 ω i
      have hq_ae : ∀ᵐ ω ∂P, ∀ i : C.finset,
          Tendsto (fun n ↦ finsetCompetitiveForcing A C.finset Z n ω i) atTop (𝓝 (qLim ω i)) :=
        htend.mono fun ω hω i ↦
          tendsto_finsetCompetitiveForcing_of_lower_tendsto C (fun j _ ↦ hω j) i
      have hfor := competitiveForcing_isUnit_and_ae_tendsto hr hsub hreach hdyn_C hq_ae
      have htend_for := hfor.2.2
      simp_rw [finsetState_apply] at htend_for
      filter_upwards [htend, htend_for] with ω hω1 hω2
      ext i
      have huniq : Z_inf ω i.1 =
          (-((competitiveK (finsetDiagBlock A C.finset))⁻¹ *ᵥ
            competitiveForcingC (finsetDiagBlock A C.finset) (qLim ω))) i :=
        tendsto_nhds_unique (hω1 i.1) (hω2 i)
      have hq_pt : qLim ω = finsetCompetitiveForcing A C.finset (fun _ _ ↦ Z_inf ω) 0 () := by
        ext j; simp [qLim, finsetCompetitiveForcing_apply]
      have hvec : competitiveForcingC (finsetDiagBlock A C.finset) (qLim ω) =
          (fun i : C.finset ↦ 1 - A i.1 i.1) -
            ∑ t ∈ Finset.range (m + 1),
              ∑ C' ∈ sccAtLevelFinset D t,
                finsetInfluenceBlock A C.finset C'.finset *ᵥ
                  (fun j : C'.finset ↦ Z_inf ω j.1) := by
        ext j
        rw [hq_pt]
        simpa [Pi.sub_apply, Finset.sum_apply] using
          competitiveForcingC_finsetCompetitiveForcing_eq hA hC (Z_inf ω) j
      rw [huniq, hvec]
    · have hdyn_C := isCooperativeForcingDynamics_finsetState hr hA hdyn C hcoop
      let qLim : Ω → C.finset → ℝ := fun ω i ↦
        finsetCooperativeForcing A C.finset (fun _ _ ↦ Z_inf ω) 0 ω i
      have hq_ae : ∀ᵐ ω ∂P, ∀ i : C.finset,
          Tendsto (fun n ↦ finsetCooperativeForcing A C.finset Z n ω i) atTop (𝓝 (qLim ω i)) :=
        htend.mono fun ω hω i ↦
          tendsto_finsetCooperativeForcing_of_lower_tendsto C (fun j _ ↦ hω j) i
      have hfor := cooperativeForcing_isUnit_and_ae_tendsto hr hsub hreach hdyn_C hq_ae
      have htend_for := hfor.2.2
      simp_rw [finsetState_apply] at htend_for
      filter_upwards [htend, htend_for] with ω hω1 hω2
      ext i
      have huniq : Z_inf ω i.1 =
          (-((cooperativeK (finsetDiagBlock A C.finset))⁻¹ *ᵥ
            cooperativeForcingC (finsetDiagBlock A C.finset) (qLim ω))) i :=
        tendsto_nhds_unique (hω1 i.1) (hω2 i)
      have hq_pt : qLim ω = finsetCooperativeForcing A C.finset (fun _ _ ↦ Z_inf ω) 0 () := by
        ext j; simp [qLim, finsetCooperativeForcing_apply]
      have hvec : cooperativeForcingC (finsetDiagBlock A C.finset) (qLim ω) =
          ∑ t ∈ Finset.range (m + 1),
            ∑ C' ∈ sccAtLevelFinset D t,
              finsetInfluenceBlock A C.finset C'.finset *ᵥ
                (fun j : C'.finset ↦ Z_inf ω j.1) := by
        ext j
        rw [hq_pt]
        simpa [Finset.sum_apply] using
          cooperativeForcingC_finsetCooperativeForcing_eq hA hC (Z_inf ω) j
      rw [huniq, hvec]

end ReducibleMainTheorem

/-! ### 2. Two-Class `(R₁, T₁)` System Corollary -/

section TwoClassSystem

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

private lemma filter_notMem_eq_of_partition [Fintype V] [DecidableEq V] {R₁ T₁ : Finset V}
    (hdisj : Disjoint R₁ T₁) (huniv : R₁ ∪ T₁ = Finset.univ) :
    Finset.univ.filter (· ∉ T₁) = R₁ := by
  ext j
  have hmem : j ∈ R₁ ∨ j ∈ T₁ := Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ j)
  exact ⟨fun h ↦ hmem.resolve_right (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.disjoint_left.mp hdisj h⟩⟩

private lemma isStochasticMatrix_finsetDiagBlock_of_closed [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) {R₁ T₁ : Finset V} (hdisj : Disjoint R₁ T₁)
    (huniv : R₁ ∪ T₁ = Finset.univ) (hclosed : ∀ i ∈ R₁, ∀ j ∈ T₁, A i j = 0) :
    IsStochasticMatrix (finsetDiagBlock A R₁) := by
  refine (ProbabilityTheory.isStochasticMatrix_iff _).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [finsetDiagBlock_apply]; exact hA.nonneg i.1 j.1
  · simp_rw [finsetDiagBlock_apply, Finset.sum_coe_sort R₁ (fun j ↦ A i.1 j)]
    have hsum := Finset.sum_union hdisj (f := fun j ↦ A i.1 j)
    rw [huniv] at hsum
    have hout : ∑ j ∈ T₁, A i.1 j = 0 := Finset.sum_eq_zero fun j hj ↦ hclosed i.1 i.2 j hj
    linarith [hA.row_sum i.1]

private lemma isCompetitiveDynamics_finsetState_of_closed [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} {A : Matrix V V ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCompetitiveDynamics r A ℱ P Z Y) {R₁ T₁ : Finset V}
    (huniv : R₁ ∪ T₁ = Finset.univ) (hclosed : ∀ i ∈ R₁, ∀ j ∈ T₁, A i j = 0) :
    IsCompetitiveDynamics r (finsetDiagBlock A R₁) ℱ P (finsetState Z R₁) (finsetState Y R₁) := by
  obtain ⟨hbase, hcond⟩ := (isCompetitiveDynamics_iff r A ℱ P Z Y).mp hdyn
  rw [isCompetitiveDynamics_iff]
  refine ⟨isReinforcedBase_finsetState hbase R₁, fun n i ↦ ?_⟩
  simp_rw [finsetState_apply, finsetDiagBlock_apply]
  refine (hcond n i.1).trans (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i.1) (· ∈ R₁)
    (fun j ↦ A i.1 j * (1 - Z n ω j))
  have hout : ∑ j ∈ (Finset.univ.erase i.1).filter (· ∉ R₁), A i.1 j * (1 - Z n ω j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjT : j ∈ T₁ :=
        (Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ j)).resolve_left
          (Finset.mem_filter.mp hj).2
      rw [hclosed i.1 i.2 j hjT, zero_mul]
  have hfilt : (Finset.univ.erase i.1).filter (· ∈ R₁) =
      (Finset.univ.filter (· ∈ R₁)).erase i.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  have hin : (∑ j ∈ (Finset.univ.filter (· ∈ R₁)).erase i.1, A i.1 j * (1 - Z n ω j)) =
      ∑ j ∈ Finset.univ.erase i, A i.1 j.1 * (1 - Z n ω j.1) :=
    (erase_coe_finset_eq_filter_erase R₁ i (fun j ↦ A i.1 j * (1 - Z n ω j))).symm
  rw [← hsplit, hout, add_zero, hfilt, hin]

private lemma isRowSubstochastic_and_strict_finsetDiagBlock [Fintype V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {R₁ T₁ : Finset V} (hdisj : Disjoint R₁ T₁)
    (hpos : ∃ i ∈ T₁, ∃ j ∈ R₁, 0 < A i j) :
    (finsetDiagBlock A T₁).IsRowSubstochastic ∧
      ∃ h : T₁, ∑ j : T₁, finsetDiagBlock A T₁ h j < 1 := by
  classical
  have hsub : (finsetDiagBlock A T₁).IsRowSubstochastic := by
    rw [Matrix.isRowSubstochastic_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [finsetDiagBlock_apply]; exact hA.nonneg i.1 j.1
    · simp_rw [finsetDiagBlock_apply, Finset.sum_coe_sort T₁ (fun j ↦ A i.1 j)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T₁)
        fun j _ _ ↦ hA.nonneg i.1 j).trans_eq (hA.row_sum i.1)
  obtain ⟨i₀, hi₀, j₀, hj₀, hlt⟩ := hpos
  have hj₀_not : j₀ ∉ T₁ := Finset.disjoint_left.mp hdisj hj₀
  refine ⟨hsub, ⟨i₀, hi₀⟩, ?_⟩
  simp_rw [finsetDiagBlock_apply, Finset.sum_coe_sort T₁ (fun j ↦ A i₀ j)]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ T₁)
    (fun j ↦ A i₀ j)
  have hin : Finset.univ.filter (· ∈ T₁) = T₁ := by ext j; simp
  have hle_out : A i₀ j₀ ≤ ∑ j ∈ Finset.univ.filter (· ∉ T₁), A i₀ j :=
    Finset.single_le_sum (fun j _ ↦ hA.nonneg i₀ j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_not⟩)
  rw [hin] at hsplit
  linarith [hA.row_sum i₀]

private lemma isCompetitiveForcingDynamics_finsetState_of_competitive [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCompetitiveDynamics r A ℱ P Z Y)
    (S : Finset V) :
    IsCompetitiveForcingDynamics r (finsetDiagBlock A S) (finsetCompetitiveForcing A S Z) ℱ P
      (finsetState Z S) (finsetState Y S) := by
  obtain ⟨hbase, hcond⟩ := (isCompetitiveDynamics_iff r A ℱ P Z Y).mp hdyn
  rw [isCompetitiveForcingDynamics_iff]
  refine ⟨isReinforcedBase_finsetState hbase S,
    fun n i ↦ stronglyMeasurable_finsetCompetitiveForcing hbase A S n i,
    fun n ω i ↦
      finsetCompetitiveForcing_mem_Icc hA S (fun k η j ↦ hbase.Z_mem_Icc hr k η j) n ω i,
    fun n i ↦ ?_⟩
  simp only [finsetState_apply]
  refine (hcond n i.1).trans (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i.1) (· ∈ S)
    (fun j ↦ A i.1 j * (1 - Z n ω j))
  have hfilt_in : (Finset.univ.erase i.1).filter (· ∈ S) =
      (Finset.univ.filter (· ∈ S)).erase i.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  have hfilt_out : (Finset.univ.erase i.1).filter (· ∉ S) = Finset.univ.filter (· ∉ S) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro hj
    exact ⟨fun heq ↦ hj (heq ▸ i.2), trivial⟩
  have hin : (∑ j ∈ (Finset.univ.filter (· ∈ S)).erase i.1, A i.1 j * (1 - Z n ω j)) =
      ∑ j ∈ Finset.univ.erase i, finsetDiagBlock A S i j * (1 - Z n ω j.1) := by
    simpa only [finsetDiagBlock_apply] using
      (erase_coe_finset_eq_filter_erase S i (fun j ↦ A i.1 j * (1 - Z n ω j))).symm
  have hfor := one_sub_finsetDiagBlock_mul_finsetCompetitiveForcing hA S Z n ω i
  have hnot : Finset.univ.filter (fun j : V ↦ j ∉ S) = Finset.univ.filter (fun j : V ↦ ¬ j ∈ S) :=
    rfl
  rw [← hsplit, hfilt_in, hfilt_out, hin, ← hnot, ← hfor]
  simp only [finsetDiagBlock_apply]
  ring

private lemma tendsto_finsetCompetitiveForcing_two_class [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {R₁ T₁ : Finset V} (hdisj : Disjoint R₁ T₁) (huniv : R₁ ∪ T₁ = Finset.univ)
    {Z : ℕ → Ω → V → ℝ} {zR : V → ℝ} {ω : Ω}
    (hR : ∀ j ∈ R₁, Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zR j))) (i : T₁) :
    Tendsto (fun n ↦ finsetCompetitiveForcing A T₁ Z n ω i) atTop
      (𝓝 (finsetCompetitiveForcing A T₁ (fun _ _ ↦ zR) 0 ω i)) := by
  simp_rw [finsetCompetitiveForcing_apply]
  by_cases h0 : 1 - ∑ j : T₁, finsetDiagBlock A T₁ i j = 0
  · simp only [h0, ↓reduceIte]; exact tendsto_const_nhds
  · simp only [h0, ↓reduceIte]
    refine Tendsto.div_const (tendsto_finsetSum _ fun j hj ↦ ?_) _
    have hjR : j ∈ R₁ := by
      have hfilt := filter_notMem_eq_of_partition hdisj huniv
      rwa [← hfilt]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub (hR j hjR)).const_mul (A i.1 j)

private lemma competitiveForcingC_finsetCompetitiveForcing_two_class_eq
    [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A) {R₁ T₁ : Finset V} (hdisj : Disjoint R₁ T₁)
    (huniv : R₁ ∪ T₁ = Finset.univ) (z : V → ℝ) (i : T₁) :
    competitiveForcingC (finsetDiagBlock A T₁)
        (finsetCompetitiveForcing A T₁ (fun _ _ ↦ z) 0 ()) i =
      (1 - A i.1 i.1) - (finsetInfluenceBlock A T₁ R₁ *ᵥ (fun j : R₁ ↦ z j.1)) i := by
  have hfilt := filter_notMem_eq_of_partition hdisj huniv
  rw [competitiveForcingC_apply, finsetDiagBlock_apply,
    one_sub_finsetDiagBlock_mul_finsetCompetitiveForcing hA T₁ (fun _ _ ↦ z) 0 () i, hfilt]
  have hmul : (finsetInfluenceBlock A T₁ R₁ *ᵥ (fun j : R₁ ↦ z j.1)) i =
      ∑ j ∈ R₁, A i.1 j * z j := by
    simp only [Matrix.mulVec, dotProduct, finsetInfluenceBlock_apply]
    exact Finset.sum_coe_sort R₁ (fun j ↦ A i.1 j * z j)
  have hsum_R₁ : ∑ j ∈ R₁, A i.1 j = 1 - ∑ j : T₁, finsetDiagBlock A T₁ i j := by
    have htot := Finset.sum_union hdisj (f := fun j ↦ A i.1 j)
    rw [huniv] at htot
    simp_rw [finsetDiagBlock_apply, Finset.sum_coe_sort T₁ (fun j ↦ A i.1 j)]
    linarith [hA.row_sum i.1]
  have hsub : ∑ j ∈ R₁, A i.1 j * (1 - z j) =
      (∑ j ∈ R₁, A i.1 j) - ∑ j ∈ R₁, A i.1 j * z j := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

/-- **Two-class `(R₁, T₁)` reducible competitive convergence (`\eqref{mainEQN1}`–`\eqref{RED}`)**:
when `V` is partitioned into a nonempty closed irreducible competitive class `R₁` and a nonempty
irreducible competitive class `T₁` with at least one positive influence entry from `T₁` to `R₁`,
`Z n` converges almost surely to a measurable `[0, 1]^V`-valued limit `Z_inf` such that:
1. On `R₁`, `Z_inf` obeys the irreducible competitive dichotomy (`1 / 2` if non-bipartite, or
   `(Z_R, 1 - Z_R)` on any bipartition `(I, J)` of `R₁`, non-degenerate under restricted
   conditional uncorrelatedness and non-polar `Z 0`).
2. `competitiveK (finsetDiagBlock A T₁)` is invertible (`IsUnit`), and `Z_inf` on `T₁` equals
   `-((competitiveK (finsetDiagBlock A T₁))⁻¹ *ᵥ ((fun i : T₁ ↦ 1 - A i.1 i.1) -`
   `finsetInfluenceBlock A T₁ R₁ *ᵥ (fun j : R₁ ↦ Z_inf ω j.1)))` a.s. -/
theorem reducible_two_class_ae_convergence [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {R₁ T₁ : Finset V} (hdisj : Disjoint R₁ T₁)
    (huniv : R₁ ∪ T₁ = Finset.univ) (hR₁_ne : R₁.Nonempty) (hT₁_ne : T₁.Nonempty)
    (hR₁_irr : (interactionDigraph (finsetDiagBlock A R₁)).IsStronglyConnected)
    (hT₁_irr : (interactionDigraph (finsetDiagBlock A T₁)).IsStronglyConnected)
    (hR₁_closed : ∀ i ∈ R₁, ∀ j ∈ T₁, A i j = 0)
    (hT₁_pos : ∃ i ∈ T₁, ∃ j ∈ R₁, 0 < A i j)
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCompetitiveDynamics r A ℱ P Z Y) :
    ∃ Z_inf : Ω → V → ℝ,
      (∀ i : V, StronglyMeasurable[mΩ] (fun ω ↦ Z_inf ω i)) ∧
      (∀ ω i, Z_inf ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i))) ∧
      (¬ (interactionGraph (finsetDiagBlock A R₁)).IsBipartite →
        ∀ᵐ ω ∂P, ∀ i ∈ R₁, Z_inf ω i = (1 / 2 : ℝ)) ∧
      (∀ I J : Set R₁, Disjoint I J → I ∪ J = Set.univ →
        (interactionGraph (finsetDiagBlock A R₁)).IsBipartiteWith I J →
        ∃ Z_R : Ω → ℝ, StronglyMeasurable[mΩ] Z_R ∧ (∀ ω, Z_R ω ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ᵐ ω ∂P,
            (∀ i : R₁, i ∈ I → Z_inf ω i.1 = Z_R ω) ∧
            (∀ i : R₁, i ∈ J → Z_inf ω i.1 = 1 - Z_R ω)) ∧
          (IsCondUncorrelated (finsetState Y R₁) ℱ P →
            ¬ (∀ᵐ ω ∂P,
              (∀ i : R₁, i ∈ I → Z 0 ω i.1 = 0) ∧
              (∀ i : R₁, i ∈ J → Z 0 ω i.1 = 1)) →
            ¬ (∀ᵐ ω ∂P,
              (∀ i : R₁, i ∈ I → Z 0 ω i.1 = 1) ∧
              (∀ i : R₁, i ∈ J → Z 0 ω i.1 = 0)) →
            ∀ x ∈ Set.Icc (0 : ℝ) 1, P {ω | Z_R ω = x} < 1)) ∧
      IsUnit (competitiveK (finsetDiagBlock A T₁)) ∧
      ∀ᵐ ω ∂P, (fun i : T₁ ↦ Z_inf ω i.1) =
        -((competitiveK (finsetDiagBlock A T₁))⁻¹ *ᵥ
          ((fun i : T₁ ↦ 1 - A i.1 i.1) -
            finsetInfluenceBlock A T₁ R₁ *ᵥ (fun j : R₁ ↦ Z_inf ω j.1))) := by
  have : Nonempty R₁ := hR₁_ne.to_subtype
  have : Nonempty T₁ := hT₁_ne.to_subtype
  have hA_R₁ := isStochasticMatrix_finsetDiagBlock_of_closed hA hdisj huniv hR₁_closed
  have hdyn_R₁ := isCompetitiveDynamics_finsetState_of_closed hdyn huniv hR₁_closed
  obtain ⟨⟨zR, hzR_meas, hzR_Icc, hR_tend⟩, hR_nbip, hR_bip⟩ :=
    competitive_irreducible_convergence hr hA_R₁ hR₁_irr hdyn_R₁
  simp_rw [finsetState_apply] at hR_tend
  let zR_ext : Ω → V → ℝ := fun ω j ↦ if hj : j ∈ R₁ then zR ω ⟨j, hj⟩ else 0
  have hzR_ext_meas : ∀ j : V, StronglyMeasurable[mΩ] (fun ω ↦ zR_ext ω j) := fun j ↦ by
    dsimp only [zR_ext]
    split_ifs with hj
    · exact hzR_meas ⟨j, hj⟩
    · exact stronglyMeasurable_const
  obtain ⟨hsub_T₁, hstrict_T₁⟩ := isRowSubstochastic_and_strict_finsetDiagBlock hA hdisj hT₁_pos
  have hdyn_T₁ := isCompetitiveForcingDynamics_finsetState_of_competitive hr hA hdyn T₁
  let qLim : Ω → T₁ → ℝ := fun ω i ↦ finsetCompetitiveForcing A T₁ (fun _ _ ↦ zR_ext ω) 0 ω i
  have hq_ae : ∀ᵐ ω ∂P, ∀ i : T₁,
      Tendsto (fun n ↦ finsetCompetitiveForcing A T₁ Z n ω i) atTop (𝓝 (qLim ω i)) := by
    filter_upwards [hR_tend] with ω hω i
    refine tendsto_finsetCompetitiveForcing_two_class hdisj huniv (fun j hj ↦ ?_) i
    simpa only [zR_ext, hj, ↓reduceDIte] using hω ⟨j, hj⟩
  obtain ⟨hunit_T₁, _, hT₁_for⟩ :=
    competitiveForcing_isUnit_and_ae_tendsto_of_irreducible hr hsub_T₁ hT₁_irr hstrict_T₁ hdyn_T₁
      hq_ae
  simp_rw [finsetState_apply] at hT₁_for
  have hq_meas := fun j ↦ stronglyMeasurable_finsetCompetitiveForcing_limit A T₁ hzR_ext_meas j
  have hc_meas : ∀ j : T₁, StronglyMeasurable[mΩ]
      (fun ω ↦ competitiveForcingC (finsetDiagBlock A T₁) (qLim ω) j) := fun j ↦ by
    simp_rw [competitiveForcingC_apply]
    exact ((hq_meas j).const_mul _).const_add _
  have hbase := (isCompetitiveDynamics_iff r A ℱ P Z Y).mp hdyn |>.1
  obtain ⟨zT, hzT_meas, hzT_Icc, hT_tend⟩ := exists_clamped_inv_mulVec_limit T₁
    (competitiveK (finsetDiagBlock A T₁)) hc_meas
    (fun n ω i ↦ hbase.Z_mem_Icc hr n ω i.1) hT₁_for
  let Z_inf : Ω → V → ℝ := fun ω j ↦
    if hjR : j ∈ R₁ then zR ω ⟨j, hjR⟩
    else if hjT : j ∈ T₁ then zT ω ⟨j, hjT⟩
    else 0
  have hZ_meas : ∀ i : V, StronglyMeasurable[mΩ] (fun ω ↦ Z_inf ω i) := fun i ↦ by
    dsimp only [Z_inf]
    split_ifs with h1 h2
    · exact hzR_meas ⟨i, h1⟩
    · exact hzT_meas ⟨i, h2⟩
    · exact stronglyMeasurable_const
  have hZ_Icc : ∀ ω i, Z_inf ω i ∈ Set.Icc (0 : ℝ) 1 := fun ω i ↦ by
    dsimp only [Z_inf]
    split_ifs with h1 h2
    · exact hzR_Icc ω ⟨i, h1⟩
    · exact hzT_Icc ω ⟨i, h2⟩
    · norm_num
  have htend : ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i)) := by
    filter_upwards [hR_tend, hT_tend] with ω hωR hωT i
    dsimp only [Z_inf]
    by_cases hiR : i ∈ R₁
    · simp only [hiR, ↓reduceDIte]
      exact hωR ⟨i, hiR⟩
    · have hiT : i ∈ T₁ := (Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ i)).resolve_left hiR
      simp only [hiR, ↓reduceDIte, hiT]
      exact hωT ⟨i, hiT⟩
  refine ⟨Z_inf, hZ_meas, hZ_Icc, htend, ?_, ?_, hunit_T₁, ?_⟩
  · intro hnbip
    have hnbip_tend := hR_nbip hnbip
    simp_rw [finsetState_apply] at hnbip_tend
    filter_upwards [htend, hnbip_tend] with ω hω1 hω2 i hi
    exact tendsto_nhds_unique (hω1 i) (hω2 ⟨i, hi⟩)
  · intro I J hdisjIJ hunivIJ hbipIJ
    by_cases hhyp : IsCondUncorrelated (finsetState Y R₁) ℱ P ∧
        ¬ (∀ᵐ ω ∂P,
          (∀ i : R₁, i ∈ I → Z 0 ω i.1 = 0) ∧
          (∀ i : R₁, i ∈ J → Z 0 ω i.1 = 1)) ∧
        ¬ (∀ᵐ ω ∂P,
          (∀ i : R₁, i ∈ I → Z 0 ω i.1 = 1) ∧
          (∀ i : R₁, i ∈ J → Z 0 ω i.1 = 0))
    · obtain ⟨Z_R, hZR_meas, hZR_Icc, htend_R, hndeg⟩ :=
        hR_bip I J hdisjIJ hunivIJ hbipIJ
      have hnot01 : ¬ (∀ᵐ ω ∂P,
          (∀ i : R₁, i ∈ I → finsetState Z R₁ 0 ω i = 0) ∧
          (∀ i : R₁, i ∈ J → finsetState Z R₁ 0 ω i = 1)) := by
        simpa only [finsetState_apply] using hhyp.2.1
      have hnot10 : ¬ (∀ᵐ ω ∂P,
          (∀ i : R₁, i ∈ I → finsetState Z R₁ 0 ω i = 1) ∧
          (∀ i : R₁, i ∈ J → finsetState Z R₁ 0 ω i = 0)) := by
        simpa only [finsetState_apply] using hhyp.2.2
      exact ⟨Z_R, hZR_meas, hZR_Icc, ae_bipartite_limit_eq htend htend_R,
        fun _ _ _ ↦ hndeg hhyp.1 hnot01 hnot10⟩
    · obtain ⟨Z_R, hZR_meas, hZR_Icc, htend_R, _⟩ := hR_bip I J hdisjIJ hunivIJ hbipIJ
      exact ⟨Z_R, hZR_meas, hZR_Icc, ae_bipartite_limit_eq htend htend_R,
        fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hhyp⟩
  · filter_upwards [htend, hT₁_for] with ω hω1 hω2
    ext i
    have huniq : Z_inf ω i.1 =
        (-((competitiveK (finsetDiagBlock A T₁))⁻¹ *ᵥ
          competitiveForcingC (finsetDiagBlock A T₁) (qLim ω))) i :=
      tendsto_nhds_unique (hω1 i.1) (hω2 i)
    have hq_eq : qLim ω = finsetCompetitiveForcing A T₁ (fun _ _ ↦ Z_inf ω) 0 () := by
      ext k
      simp only [qLim, finsetCompetitiveForcing_apply]
      split_ifs with h0
      · rfl
      · congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjR : j ∈ R₁ := by
          have hfilt := filter_notMem_eq_of_partition hdisj huniv
          rwa [← hfilt]
        simp only [Z_inf, zR_ext, hjR, ↓reduceDIte]
    have hvec : competitiveForcingC (finsetDiagBlock A T₁) (qLim ω) =
        (fun i : T₁ ↦ 1 - A i.1 i.1) -
          finsetInfluenceBlock A T₁ R₁ *ᵥ (fun j : R₁ ↦ Z_inf ω j.1) := by
      ext k
      rw [hq_eq]
      simpa [Pi.sub_apply] using
        competitiveForcingC_finsetCompetitiveForcing_two_class_eq hA hdisj huniv (Z_inf ω) k
    rw [huniq, hvec]

end TwoClassSystem

/-! ### 3. Non-Vacuous Four-Agent Mixed Multi-Level Witness -/

section MixedWitness

/-- Four-agent reducible stochastic interaction matrix on `Fin 4` with three hierarchical levels:
a two-agent closed level-`0` class `{0, 1}`, a level-`1` singleton class `{2}` influenced by
`{0, 1}`, and a level-`2` singleton class `{3}` influenced by `{2}`. -/
noncomputable def mixedWitnessMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1 / 2, 1 / 2]]

/-- Definitional expansion of `mixedWitnessMatrix`. -/
theorem mixedWitnessMatrix_def :
    mixedWitnessMatrix =
      Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1 / 2, 1 / 2]] := by
  rfl

/-- Entrywise evaluation of `mixedWitnessMatrix`. -/
@[simp, grind =]
theorem mixedWitnessMatrix_apply (i j : Fin 4) :
    mixedWitnessMatrix i j =
      ![![(0 : ℝ), 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1 / 2, 1 / 2]] i j := by
  rfl

/-- `mixedWitnessMatrix` is a row-stochastic matrix. -/
theorem isStochasticMatrix_mixedWitnessMatrix : IsStochasticMatrix mixedWitnessMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_four]
    norm_num

/-- Attitude assignment on `Fin 4` assigning `.competitive` to `{0, 1, 3}` and `.cooperative` to
`{2}`. -/
def mixedWitnessAttitude (i : Fin 4) : Attitude :=
  if i = 2 then .cooperative else .competitive

/-- Definitional expansion of `mixedWitnessAttitude`. -/
theorem mixedWitnessAttitude_def :
    mixedWitnessAttitude = fun i : Fin 4 ↦ if i = 2 then .cooperative else .competitive := by
  rfl

/-- Coordinate evaluation of `mixedWitnessAttitude`. -/
@[simp, grind =]
theorem mixedWitnessAttitude_apply (i : Fin 4) :
    mixedWitnessAttitude i = if i = 2 then .cooperative else .competitive := by rfl

private lemma mixedWitness_toSCC_zero_eq_one :
    (interactionDigraph mixedWitnessMatrix).toSCC 0 =
      (interactionDigraph mixedWitnessMatrix).toSCC 1 := by
  rw [Digraph.toSCC_eq_iff]
  exact ⟨Relation.ReflTransGen.single
      ((interactionDigraph_adj _ _ _).mpr ⟨by decide, by norm_num⟩),
    Relation.ReflTransGen.single
      ((interactionDigraph_adj _ _ _).mpr ⟨by decide, by norm_num⟩)⟩

private lemma mixedWitness_reach_from_zero (a : Fin 4)
    (ha : Relation.ReflTransGen (interactionDigraph mixedWitnessMatrix).Adj 0 a) :
    a = 0 ∨ a = 1 := by
  induction ha with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    rw [interactionDigraph_adj] at hbc
    rcases ih with rfl | rfl <;> fin_cases c <;> simp at hbc ⊢

private lemma mixedWitness_reach_from_two (a : Fin 4)
    (ha : Relation.ReflTransGen (interactionDigraph mixedWitnessMatrix).Adj 2 a) :
    a = 0 ∨ a = 1 ∨ a = 2 := by
  induction ha with
  | refl => exact Or.inr (Or.inr rfl)
  | @tail b c _ hbc ih =>
    rw [interactionDigraph_adj] at hbc
    rcases ih with rfl | rfl | rfl <;> fin_cases c <;> simp at hbc ⊢

private lemma mixedWitness_reach_to_three (a : Fin 4)
    (ha : Relation.ReflTransGen (interactionDigraph mixedWitnessMatrix).Adj a 3) :
    a = 3 := by
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head x y hxy _ ih =>
    subst ih
    rw [interactionDigraph_adj] at hxy
    fin_cases x <;> simp at hxy

private lemma mixedWitness_level0 :
    (interactionDigraph mixedWitnessMatrix).toSCC 0 ∈
      sccAtLevel (interactionDigraph mixedWitnessMatrix) 0 := by
  rw [mem_sccAtLevel_zero_iff_closed]
  intro i hi j hj
  have hij := mixedWitness_reach_from_zero i (Digraph.toSCC_eq_iff.mp hi).2
  have hj_ne0 : j ≠ 0 := fun h ↦ hj (h ▸ rfl)
  have hj_ne1 : j ≠ 1 := fun h ↦ hj (h ▸ mixedWitness_toSCC_zero_eq_one.symm)
  rcases hij with rfl | rfl <;> fin_cases j <;> simp at hj_ne0 hj_ne1 <;> norm_num

private lemma mixedWitness_toSCC_two_ne_zero :
    (interactionDigraph mixedWitnessMatrix).toSCC 2 ≠
      (interactionDigraph mixedWitnessMatrix).toSCC 0 := by
  intro h
  rcases mixedWitness_reach_from_zero 2 (Digraph.toSCC_eq_iff.mp h).2 with h0 | h1 <;>
    contradiction

private lemma mixedWitness_level1 :
    (interactionDigraph mixedWitnessMatrix).toSCC 2 ∈
      sccAtLevel (interactionDigraph mixedWitnessMatrix) 1 := by
  rw [mem_sccAtLevel_succ_iff]
  refine ⟨fun i hi j hj ↦ ?_,
    2, rfl, (interactionDigraph mixedWitnessMatrix).toSCC 0, mixedWitness_level0,
    mixedWitness_toSCC_two_ne_zero.symm, 0, rfl, by norm_num⟩
  rw [Digraph.SCC.mem_carrier] at hi
  have hi2 : i = 2 := by
    rcases mixedWitness_reach_from_two i (Digraph.toSCC_eq_iff.mp hi).2 with rfl | rfl | rfl
    · exact absurd hi mixedWitness_toSCC_two_ne_zero.symm
    · exact absurd (mixedWitness_toSCC_zero_eq_one.trans hi)
        mixedWitness_toSCC_two_ne_zero.symm
    · rfl
  subst hi2
  by_cases hj0 : j = 0
  · exfalso; apply hj; right
    exact Set.mem_biUnion (sccAtLevel_subset_sccUpToLevel _ 0 mixedWitness_level0)
      (by rw [hj0]; rfl)
  by_cases hj1 : j = 1
  · exfalso; apply hj; right
    exact Set.mem_biUnion (sccAtLevel_subset_sccUpToLevel _ 0 mixedWitness_level0)
      (by rw [hj1]; exact mixedWitness_toSCC_zero_eq_one.symm)
  by_cases hj2 : j = 2
  · exfalso; apply hj; left; rw [hj2]; rfl
  fin_cases j <;> simp at hj0 hj1 hj2; norm_num

private lemma mixedWitness_toSCC_three_ne_two :
    (interactionDigraph mixedWitnessMatrix).toSCC 3 ≠
      (interactionDigraph mixedWitnessMatrix).toSCC 2 := by
  intro h
  rcases mixedWitness_reach_from_two 3 (Digraph.toSCC_eq_iff.mp h).2 with h0 | h1 | h2 <;>
    contradiction

private lemma mixedWitness_level2 :
    (interactionDigraph mixedWitnessMatrix).toSCC 3 ∈
      sccAtLevel (interactionDigraph mixedWitnessMatrix) 2 := by
  rw [mem_sccAtLevel_succ_iff]
  refine ⟨fun i hi j hj ↦ ?_,
    3, rfl, (interactionDigraph mixedWitnessMatrix).toSCC 2, mixedWitness_level1,
    mixedWitness_toSCC_three_ne_two.symm, 2, rfl, by norm_num⟩
  have hi3 := mixedWitness_reach_to_three i (Digraph.toSCC_eq_iff.mp hi).1
  subst hi3
  by_cases hj2 : j = 2
  · exfalso; apply hj; right
    exact Set.mem_biUnion (sccAtLevel_subset_sccUpToLevel _ 1 mixedWitness_level1)
      (by rw [hj2]; rfl)
  by_cases hj3 : j = 3
  · exfalso; apply hj; left; rw [hj3]; rfl
  fin_cases j <;> simp at hj2 hj3 <;> norm_num

/-- **Non-vacuity witness for `reducible_mixed_ae_convergence`**: on `V = Fin 4` and `Ω = Bool`,
`mixedWitnessMatrix` has a competitive level-`0` class `{0, 1}`, a cooperative level-`1` class
`{2}`, and a competitive level-`2` class `{3}`, and admits a non-constant random trajectory
satisfying every hypothesis of `reducible_mixed_ae_convergence` with values `![1, 0, 1, 0]` on
`true` and `![0, 1, 0, 1]` on `false`. -/
theorem exists_reducible_mixed_nonvacuous_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (r : ℕ → ℝ) (Z Y : ℕ → Bool → Fin 4 → ℝ),
      IsStepSize r ∧
      IsStochasticMatrix mixedWitnessMatrix ∧
      (∀ C : (interactionDigraph mixedWitnessMatrix).SCC,
        (∀ i ∈ C.carrier, mixedWitnessAttitude i = .competitive) ∨
        (∀ i ∈ C.carrier, mixedWitnessAttitude i = .cooperative)) ∧
      (∃ C0 C1 C2 : (interactionDigraph mixedWitnessMatrix).SCC,
        C0 ∈ sccAtLevel (interactionDigraph mixedWitnessMatrix) 0 ∧
        C1 ∈ sccAtLevel (interactionDigraph mixedWitnessMatrix) 1 ∧
        C2 ∈ sccAtLevel (interactionDigraph mixedWitnessMatrix) 2 ∧
        (∀ i ∈ C0.carrier, mixedWitnessAttitude i = .competitive) ∧
        (∀ i ∈ C1.carrier, mixedWitnessAttitude i = .cooperative) ∧
        (∀ i ∈ C2.carrier, mixedWitnessAttitude i = .competitive)) ∧
      IsMixedDynamics r mixedWitnessMatrix mixedWitnessAttitude ℱ P Z Y ∧
      Z 0 true ≠ Z 0 false := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    Filtration.const ℕ inferInstance le_rfl
  let r : ℕ → ℝ := urnStepSize 1
  let v0 : Bool → Fin 4 → ℝ := fun b ↦ if b then ![1, 0, 1, 0] else ![0, 1, 0, 1]
  let Z : ℕ → Bool → Fin 4 → ℝ := fun _ b ↦ v0 b
  let Y : ℕ → Bool → Fin 4 → ℝ := fun _ b ↦ v0 b
  have hmeas_bool : ∀ f : Bool → ℝ, StronglyMeasurable[inferInstance] f :=
    fun f ↦ Measurable.stronglyMeasurable (measurable_of_finite f)
  have hclass_att : ∀ C : (interactionDigraph mixedWitnessMatrix).SCC,
      (∀ i ∈ C.carrier, mixedWitnessAttitude i = .competitive) ∨
      (∀ i ∈ C.carrier, mixedWitnessAttitude i = .cooperative) := by
    intro C
    obtain ⟨v, hv⟩ := C.carrier_nonempty
    have hC_eq : C = (interactionDigraph mixedWitnessMatrix).toSCC v :=
      (Digraph.SCC.mem_carrier.mp hv).symm
    subst hC_eq
    fin_cases v
    · left; intro i hi
      rcases mixedWitness_reach_from_zero i (Digraph.toSCC_eq_iff.mp hi).2 with rfl | rfl <;>
        decide
    · left; intro i hi
      have hi0 := hi.trans mixedWitness_toSCC_zero_eq_one.symm
      rcases mixedWitness_reach_from_zero i (Digraph.toSCC_eq_iff.mp hi0).2 with rfl | rfl <;>
        decide
    · right; intro i hi
      rw [Digraph.SCC.mem_carrier] at hi
      rcases mixedWitness_reach_from_two i (Digraph.toSCC_eq_iff.mp hi).2 with rfl | rfl | rfl
      · exact absurd hi mixedWitness_toSCC_two_ne_zero.symm
      · exact absurd (mixedWitness_toSCC_zero_eq_one.trans hi)
          mixedWitness_toSCC_two_ne_zero.symm
      · decide
    · left; intro i hi
      rw [mixedWitness_reach_to_three i (Digraph.toSCC_eq_iff.mp hi).1]
      decide
  refine ⟨P, hP_prob, ℱ, r, Z, Y, isStepSize_urnStepSize le_rfl,
    isStochasticMatrix_mixedWitnessMatrix, hclass_att, ?_, ?_, ?_⟩
  · refine ⟨(interactionDigraph mixedWitnessMatrix).toSCC 0,
      (interactionDigraph mixedWitnessMatrix).toSCC 2,
      (interactionDigraph mixedWitnessMatrix).toSCC 3,
      mixedWitness_level0, mixedWitness_level1, mixedWitness_level2, ?_, ?_, ?_⟩
    · rcases hclass_att ((interactionDigraph mixedWitnessMatrix).toSCC 0) with h | h
      · exact h
      · have h0 := h 0 rfl; contradiction
    · rcases hclass_att ((interactionDigraph mixedWitnessMatrix).toSCC 2) with h | h
      · have h2 := h 2 rfl; contradiction
      · exact h
    · rcases hclass_att ((interactionDigraph mixedWitnessMatrix).toSCC 3) with h | h
      · exact h
      · have h3 := h 3 rfl; contradiction
  · rw [isMixedDynamics_iff, isReinforcedBase_iff]
    refine ⟨⟨fun _ ↦ hmeas_bool _, fun _ _ ↦ hmeas_bool _,
      fun b i ↦ by cases b <;> fin_cases i <;> simp [Z, v0],
      fun _ b i ↦ by cases b <;> fin_cases i <;> simp [Y, v0],
      fun _ b i ↦ by dsimp [Z, Y]; ring⟩, fun n i ↦ ?_⟩
    have hce : P[fun ω ↦ Y (n + 1) ω i | ℱ n] = fun ω ↦ Y (n + 1) ω i :=
      condExp_of_stronglyMeasurable (ℱ.le n) (hmeas_bool _) (Integrable.of_finite (μ := P))
    fin_cases i
    · rw [hce]; exact ae_of_all P fun b ↦ by cases b <;> simp [v0, Y, Z, Fin.sum_univ_four]
    · rw [hce]; exact ae_of_all P fun b ↦ by cases b <;> simp [v0, Y, Z, Fin.sum_univ_four]
    · rw [hce]; exact ae_of_all P fun b ↦ by cases b <;> simp [v0, Y, Z, Fin.sum_univ_four]
    · rw [hce]
      exact ae_of_all P fun b ↦ by
        cases b <;> simp [v0, Y, Z, Fin.sum_univ_four]
        norm_num
  · intro h
    have h0 := congr_fun h 0
    norm_num [Z, v0] at h0

end MixedWitness

end Papers.arxiv_2509_13493
