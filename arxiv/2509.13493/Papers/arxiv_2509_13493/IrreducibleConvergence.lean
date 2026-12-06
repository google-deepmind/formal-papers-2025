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

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2509_13493.DriftSpectra
import Papers.arxiv_2509_13493.StochasticApprox

/-!
# Convergence and Synchronization on Irreducible Interaction Graphs

Almost-sure convergence, synchronization, and limiting non-degeneracy for cooperative and
competitive reinforced stochastic agent dynamics on strongly connected interaction digraphs,
together with genuine-carrier counterexamples demonstrating the necessity of non-polar initial
states for non-degenerate random limits, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13493.cooperative_ae_synchronization`,
  `Papers.arxiv_2509_13493.cooperative_convergence_and_nondegenerate`: unconditional a.s.
  synchronization `Z_n(i) → Z_∞` and conditional non-degeneracy `P {ω | Z_∞ ω = x} < 1`.
- `Papers.arxiv_2509_13493.competitive_ae_tendsto_half_of_not_isBipartite`,
  `Papers.arxiv_2509_13493.competitive_bipartite_ae_synchronization`,
  `Papers.arxiv_2509_13493.competitive_bipartite_convergence_and_nondegenerate`,
  `Papers.arxiv_2509_13493.competitive_irreducible_convergence`: non-bipartite convergence to
  `1 / 2`, bipartite anti-synchronization `(Z_∞, 1 - Z_∞)`, conditional non-degeneracy, and the
  full bipartite/non-bipartite dichotomy for irreducible competitive dynamics.
- `Papers.arxiv_2509_13493.swapStochastic`,
  `Papers.arxiv_2509_13493.cooperative_polar_counterexample_prob_eq_one`,
  `Papers.arxiv_2509_13493.competitive_bipartite_polar_counterexample_prob_eq_one`:
  two-agent swap network and genuine-carrier polar counterexamples.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section `\label{sec:irred}`:
  Theorem `\label{convergence}` at lines 229–233, Theorem `\label{convergenceCoop}` at lines
  285–296, and proof of Theorem `\label{convergence}` at lines 309–338).

## Formalization Notes

- In Theorem `\label{convergence}` (line 232) and Theorem `\label{convergenceCoop}` (line 294) of
  `arXiv:2509.13493`, `P(Z_∞ = x) < 1` for all `x ∈ [0, 1]` requires non-polar initial states
  and conditional uncorrelatedness; see `cooperative_polar_counterexample_prob_eq_one`,
  `competitive_bipartite_polar_counterexample_prob_eq_one`, and
  `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Directed Path Crossing Helpers and Consensus Martingale -/

section CooperativeHelpers

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

private lemma exists_adj_mem_notMem_of_reflTransGen {D : Digraph V} {S : Set V} {a b : V}
    (hpath : Relation.ReflTransGen D.Adj a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u v : V, D.Adj u v ∧ u ∈ S ∧ v ∉ S := by
  induction hpath with
  | refl => exact absurd ha hb
  | @tail y z _ hyz ih =>
    by_cases hy : y ∈ S
    · exact ⟨y, z, hyz, hy, hb⟩
    · exact ih hy

private lemma exists_incoming_adj_of_isStronglyConnected [Nontrivial V] {D : Digraph V}
    (hirr : D.IsStronglyConnected) (target : V) : ∃ u : V, D.Adj u target := by
  obtain ⟨w, hw⟩ := exists_ne target
  obtain ⟨u, v, huv, _, hv⟩ := exists_adj_mem_notMem_of_reflTransGen (S := {target}ᶜ)
    (Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr w target) hw (by simp)
  exact ⟨u, (not_not.mp hv) ▸ huv⟩

private def consensusMartingale [Fintype V] (π : V → ℝ) (Z : ℕ → Ω → V → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : V, π i * Z n ω i

private lemma consensusMartingale_mem_Icc [Fintype V] {π : V → ℝ} (hπ_nn : ∀ i, 0 ≤ π i)
    (hπ_sum : ∑ i, π i = 1) {r : ℕ → ℝ} (hr : IsStepSize r) {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (hbase : IsReinforcedBase r ℱ Z Y) (n : ℕ) (ω : Ω) :
    consensusMartingale π Z n ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_nn i) (hbase.Z_mem_Icc hr n ω i).1,
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hbase.Z_mem_Icc hr n ω i).2 (hπ_nn i)).trans_eq (by simp [hπ_sum])⟩

private lemma stronglyAdapted_consensusMartingale [Fintype V] (π : V → ℝ) {r : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hbase : IsReinforcedBase r ℱ Z Y) :
    StronglyAdapted ℱ (consensusMartingale π Z) := fun n ↦
  Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hbase.stronglyMeasurable_Z n i).const_mul (π i)

private lemma ae_consensusMartingale_succ_eq [Fintype V] {P : Measure Ω} {r : ℕ → ℝ}
    {A : Matrix V V ℝ} {π : V → ℝ} (hπA : π ᵥ* A = π) {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCooperativeDynamics r A ℱ P Z Y) :
    ∀ᵐ ω ∂P, ∀ n, consensusMartingale π Z (n + 1) ω =
      consensusMartingale π Z n ω + r n * ∑ i : V, π i * scalarInnovation Y ℱ P n ω i := by
  obtain ⟨hbase, hcond⟩ := (isCooperativeDynamics_iff r A ℱ P Z Y).mp hdyn
  filter_upwards [ae_Z_succ_sub_eq_of_condExp_eq hbase hcond] with ω hω n
  have hdrift : ∑ i : V, π i * ((∑ j : V, A i j * Z n ω j) - Z n ω i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap : ∑ i : V, ∑ j : V, π i * (A i j * Z n ω j) = ∑ j : V, π j * Z n ω j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hπAj : ∑ i : V, π i * A i j = π j := by
        simpa [Matrix.vecMul, dotProduct] using congr_fun hπA j
      simp_rw [← mul_assoc, ← Finset.sum_mul, hπAj]
    rw [hswap, sub_self]
  dsimp only [consensusMartingale]
  have hexp : ∑ i : V, π i * Z (n + 1) ω i =
      (∑ i : V, π i * Z n ω i) + r n * (∑ i : V, π i * ((∑ j : V, A i j * Z n ω j) - Z n ω i)) +
        r n * ∑ i : V, π i * scalarInnovation Y ℱ P n ω i := by
    simp_rw [hω n, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, hdrift, mul_zero, add_zero]

private lemma martingale_consensusMartingale [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} {π : V → ℝ} (hπ_nn : ∀ i, 0 ≤ π i)
    (hπ_sum : ∑ i, π i = 1) (hπA : π ᵥ* A = π) {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCooperativeDynamics r A ℱ P Z Y) :
    Martingale (consensusMartingale π Z) ℱ P := by
  obtain ⟨hbase, _⟩ := (isCooperativeDynamics_iff r A ℱ P Z Y).mp hdyn
  have hadp := stronglyAdapted_consensusMartingale π hbase
  have hint : ∀ n, Integrable (consensusMartingale π Z n) P := fun n ↦
    Integrable.of_bound (((hadp n).mono (ℱ.le n)).aestronglyMeasurable) 1 (ae_of_all P fun ω ↦ by
      have hm := consensusMartingale_mem_Icc hπ_nn hπ_sum hr hbase n ω
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
  have hsucc_ae := ae_consensusMartingale_succ_eq hπA hdyn
  have hmd := fun i ↦ isMartingaleDifference_scalarInnovation (P := P) hbase i
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    let f : V → Ω → ℝ := fun i ω ↦ (π i) • scalarInnovation Y ℱ P k ω i
    let d : Ω → ℝ := (r k) • ∑ i : V, f i
    have hf_int : ∀ i ∈ (Finset.univ : Finset V), Integrable (f i) P :=
      fun i _ ↦ ((hmd i).integrable k).smul (π i)
    have hd_int : Integrable d P := (integrable_finsetSum' _ hf_int).smul (r k)
    have hd_cond_k : P[d | ℱ k] =ᵐ[P] 0 := by
      have h1 := condExp_smul (r k) (∑ i : V, f i) (ℱ k) (μ := P)
      have h2 := condExp_finsetSum (μ := P) (m := ℱ k) (s := Finset.univ) hf_int
      have h3 : ∀ i : V, P[f i | ℱ k] =ᵐ[P] 0 := fun i ↦ by
        filter_upwards [condExp_smul (π i) (fun ω ↦ scalarInnovation Y ℱ P k ω i) (ℱ k),
          (hmd i).condExp_ae_eq_zero k] with ω hsm h0
        simp only [f, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hsm h0 ⊢
        change P[π i • fun ω' ↦ scalarInnovation Y ℱ P k ω' i | ℱ k] ω = 0
        rw [hsm, h0, mul_zero]
      filter_upwards [h1, h2, ae_all_iff.mpr h3] with ω ha hb hc
      change P[r k • ∑ i : V, f i | ℱ k] ω = 0
      rw [ha, Pi.smul_apply, hb, Finset.sum_apply, Finset.sum_eq_zero fun i _ ↦ hc i, smul_zero]
    have htower : P[d | ℱ s] =ᵐ[P] 0 :=
      (ℱ.condExp_condExp d hsk).symm.trans
        ((condExp_congr_ae hd_cond_k).trans (by simp only [condExp_zero]; rfl))
    have hstep_eq : consensusMartingale π Z (k + 1) =ᵐ[P] consensusMartingale π Z k + d :=
      hsucc_ae.mono fun ω hω ↦ by
        simpa only [d, f, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using hω k
    refine (condExp_congr_ae hstep_eq).trans ?_
    filter_upwards [condExp_add (hint k) hd_int (ℱ s), ih, htower] with ω hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]

end CooperativeHelpers

/-! ### 2. Cooperative Convergence and Non-Degeneracy on Irreducible Graphs -/

section CooperativeConvergence

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V]

private lemma ae_consensusMartingale_eq_const_of_ae_tendsto {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} {π : V → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) (hπA : π ᵥ* A = π)
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCooperativeDynamics r A ℱ P Z Y)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ consensusMartingale π Z n ω) atTop (𝓝 x)) (n : ℕ) :
    consensusMartingale π Z n =ᵐ[P] fun _ ↦ x := by
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨hbase, _⟩ := (isCooperativeDynamics_iff r A ℱ P Z Y).mp hdyn
  have hmart := martingale_consensusMartingale hr hπ_nn hπ_sum hπA hdyn
  let g : ℕ → Ω → ℝ := fun k ↦ consensusMartingale π Z k - fun _ ↦ x
  have hg_int : ∀ k, Integrable (g k) P := fun k ↦ (hmart.integrable k).sub (integrable_const x)
  have hle_m : ∀ m ≥ n, (∫ ω, ‖g n ω‖ ∂P) ≤ ∫ ω, ‖g m ω‖ ∂P := by
    intro m hnm
    have hcond_eq : P[g m | ℱ n] =ᵐ[P] g n := by
      filter_upwards [condExp_sub (hmart.integrable m) (integrable_const x) (ℱ n),
        hmart.condExp_ae_eq hnm] with ω hsub hm_eq
      rw [hsub, Pi.sub_apply, condExp_const (ℱ.le n) x, hm_eq]; rfl
    rw [integral_congr_ae (hcond_eq.symm.mono fun ω hω ↦ congrArg norm hω)]
    exact integral_norm_condExp_le (μ := P) (m := ℱ n) (g m)
  have htend_int : Tendsto (fun m ↦ ∫ ω, ‖g m ω‖ ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hg_int m).norm.aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun m ↦ ae_of_all P fun ω ↦ ?_) (htend.mono fun ω hω ↦ ?_)
    · have hm := consensusMartingale_mem_Icc hπ_nn hπ_sum hr hbase m ω
      dsimp only [g, Pi.sub_apply]; rw [norm_norm, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hm.1, hx.2], by linarith [hm.2, hx.1]⟩
    · simpa only [g, Pi.sub_apply, sub_self, norm_zero] using (hω.sub_const x).norm
  rw [integral_const, smul_zero] at htend_int
  have hint_zero : (∫ ω, ‖g n ω‖ ∂P) = 0 :=
    le_antisymm (ge_of_tendsto htend_int ((eventually_ge_atTop n).mono hle_m))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) (hg_int n).norm).mp
    hint_zero] with ω hω using sub_eq_zero.mp (norm_eq_zero.mp hω)

private lemma ae_scalarInnovation_eq_zero_of_consensus_const {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} {π : V → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπA : π ᵥ* A = π) {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCooperativeDynamics r A ℱ P Z Y)
    (huncorr : IsCondUncorrelated Y ℱ P) {x : ℝ}
    (hconst : ∀ n, consensusMartingale π Z n =ᵐ[P] fun _ ↦ x) (n : ℕ) (i : V) :
    (fun ω ↦ scalarInnovation Y ℱ P n ω i) =ᵐ[P] 0 := by
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨hbase, _⟩ := (isCooperativeDynamics_iff r A ℱ P Z Y).mp hdyn
  have hsum_zero : (fun ω ↦ ∑ j : V, π j * scalarInnovation Y ℱ P n ω j) =ᵐ[P] 0 := by
    filter_upwards [ae_consensusMartingale_succ_eq hπA hdyn, hconst n, hconst (n + 1)]
      with ω hstep hn hn1
    have hmul : r n * ∑ j : V, π j * scalarInnovation Y ℱ P n ω j = 0 := by
      have h := hstep n; linarith
    exact (mul_eq_zero.mp hmul).resolve_left (hr.pos n).ne'
  have hmeas := fun j ↦
    ((isMartingaleDifference_scalarInnovation (P := P) hbase j).stronglyMeasurable_succ n).mono
      (ℱ.le (n + 1))
  have hint_prod : ∀ a b : V,
      Integrable (fun ω ↦ scalarInnovation Y ℱ P n ω a * scalarInnovation Y ℱ P n ω b) P :=
    fun a b ↦ Integrable.of_bound ((hmeas a).mul (hmeas b)).aestronglyMeasurable 1 (by
      filter_upwards [ae_abs_scalarInnovation_le_one hbase n a,
        ae_abs_scalarInnovation_le_one hbase n b] with ω ha hb
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (scalarInnovation Y ℱ P n ω a),
        abs_nonneg (scalarInnovation Y ℱ P n ω b)])
  have horth : ∀ a b : V, a ≠ b →
      (∫ ω, scalarInnovation Y ℱ P n ω a * scalarInnovation Y ℱ P n ω b ∂P) = 0 := by
    intro a b hab
    have hzero_ae : P[fun ω' ↦ scalarInnovation Y ℱ P n ω' a *
        scalarInnovation Y ℱ P n ω' b | ℱ n] =ᵐ[P] 0 := by
      simpa only [scalarInnovation_def] using (isCondUncorrelated_iff Y ℱ P).mp huncorr n a b hab
    rw [← integral_condExp (ℱ.le n)]; simpa using integral_congr_ae hzero_ae
  have hsq_zero : (∫ ω, (∑ j : V, π j * scalarInnovation Y ℱ P n ω j) ^ 2 ∂P) = 0 := by
    have hae_sq : (fun ω ↦ (∑ j : V, π j * scalarInnovation Y ℱ P n ω j) ^ 2) =ᵐ[P] 0 :=
      hsum_zero.mono fun ω hω ↦ by simp only [Pi.zero_apply] at hω ⊢; rw [hω, sq, mul_zero]
    simpa using integral_congr_ae hae_sq
  have hexpand : (∫ ω, (∑ j : V, π j * scalarInnovation Y ℱ P n ω j) ^ 2 ∂P) =
      ∑ a : V, π a ^ 2 * ∫ ω, scalarInnovation Y ℱ P n ω a ^ 2 ∂P := by
    have hpt : (fun ω ↦ (∑ j : V, π j * scalarInnovation Y ℱ P n ω j) ^ 2) =
        fun ω ↦ ∑ a : V, ∑ b : V,
          (π a * π b) * (scalarInnovation Y ℱ P n ω a * scalarInnovation Y ℱ P n ω b) := by
      ext ω; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hpt, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (hint_prod a b).const_mul (π a * π b)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ (hint_prod a b).const_mul (π a * π b),
      Finset.sum_eq_single a]
    · simp_rw [← sq]; rw [integral_const_mul]
    · intro b _ hba; rw [integral_const_mul, horth a b hba.symm, mul_zero]
    · intro ha_not; exact absurd (Finset.mem_univ a) ha_not
  rw [hexpand] at hsq_zero
  have hnn : ∀ a ∈ (Finset.univ : Finset V),
      0 ≤ π a ^ 2 * ∫ ω, scalarInnovation Y ℱ P n ω a ^ 2 ∂P := fun a _ ↦
    mul_nonneg (sq_nonneg (π a)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsq_zero i (Finset.mem_univ i)
  have hint_sq_zero : (∫ ω, scalarInnovation Y ℱ P n ω i ^ 2 ∂P) = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (sq_pos_of_pos (hπ_pos i)).ne'
  have hint_sq : Integrable (fun ω ↦ scalarInnovation Y ℱ P n ω i ^ 2) P := by
    simpa only [sq] using hint_prod i i
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hint_sq_zero]
    with ω hω using sq_eq_zero_iff.mp hω

private lemma false_of_interior_consensus_without_noise [Nonempty V] {r : ℕ → ℝ} (hr : IsStepSize r)
    {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected)
    {π : V → ℝ} (hπ_sum : ∑ i, π i = 1) (z y : ℕ → V → ℝ)
    (hz_Icc : ∀ n i, z n i ∈ Set.Icc (0 : ℝ) 1)
    (hy_01 : ∀ n i, y (n + 1) i = 0 ∨ y (n + 1) i = 1)
    (hz_succ : ∀ n i, z (n + 1) i = (1 - r n) * z n i + r n * y (n + 1) i)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hM0 : ∑ i : V, π i * z 0 i = x)
    (hyp : ∀ n i, y (n + 1) i = ∑ j : V, A i j * z n j) : False := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · let i₀ : V := Classical.arbitrary V
    have huniv : (Finset.univ : Finset V) = {i₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i₀, fun j _ ↦ Subsingleton.elim j i₀⟩
    have hAi₀ : A i₀ i₀ = 1 := by simpa [huniv] using hA.row_sum i₀
    have hπi₀ : π i₀ = 1 := by simpa [huniv] using hπ_sum
    have hz0 : z 0 i₀ = x := by simpa [huniv, hπi₀] using hM0
    have hy1 : y 1 i₀ = x := by simpa [huniv, hAi₀, hz0] using hyp 0 i₀
    rcases hy_01 0 i₀ with h0 | h1 <;> linarith
  · have hex_z1 : ∃ i₁ : V, 0 < z 1 i₁ ∧ z 1 i₁ < 1 := by
      by_cases hex0 : ∃ i : V, 0 < z 0 i ∧ z 0 i < 1
      · obtain ⟨i₁, hi0, hi1⟩ := hex0
        have hr0 : 0 < 1 - r 0 := sub_pos.mpr (hr.lt_one 0)
        have hy_nn : 0 ≤ y 1 i₁ := by rcases hy_01 0 i₁ with h0 | h1 <;> linarith
        have hy_le : y 1 i₁ ≤ 1 := by rcases hy_01 0 i₁ with h0 | h1 <;> linarith
        refine ⟨i₁, ?_, ?_⟩ <;> rw [hz_succ 0 i₁] <;> nlinarith [hr.pos 0]
      · push Not at hex0
        have hz0_bin : ∀ i : V, z 0 i = 0 ∨ z 0 i = 1 := fun i ↦
          if hpos : 0 < z 0 i then Or.inr (le_antisymm (hz_Icc 0 i).2 (hex0 i hpos))
          else Or.inl (le_antisymm (not_lt.mp hpos) (hz_Icc 0 i).1)
        obtain ⟨a, ha⟩ : ∃ a : V, z 0 a = 1 := by
          by_contra! hall
          have hz_all0 : ∀ i : V, z 0 i = 0 := fun i ↦ (hz0_bin i).resolve_right (hall i)
          linarith [show ∑ i : V, π i * z 0 i = 0 by simp [hz_all0]]
        obtain ⟨b, hb⟩ : ∃ b : V, z 0 b ≠ 1 := by
          by_contra! hall
          linarith [show ∑ i : V, π i * z 0 i = 1 by simp [hall, hπ_sum]]
        obtain ⟨u, v, huv, hzu, hvS⟩ := exists_adj_mem_notMem_of_reflTransGen (S := {i | z 0 i = 1})
          (Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr a b) ha hb
        have hzv : z 0 v = 0 := (hz0_bin v).resolve_right hvS
        have hAuv_pos : 0 < A u v :=
          lt_of_le_of_ne (hA.nonneg u v) ((interactionDigraph_adj A u v).mp huv).2.symm
        have hp_lt1 : ∑ j : V, A u j * z 0 j < 1 := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A u j * z 0 j) (Finset.mem_univ v),
            hzv, mul_zero, zero_add]
          have hle : ∑ j ∈ Finset.univ.erase v, A u j * z 0 j ≤ ∑ j ∈ Finset.univ.erase v, A u j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hA.nonneg u j) (hz_Icc 0 j).2
          linarith [Finset.add_sum_erase Finset.univ (fun j ↦ A u j) (Finset.mem_univ v),
            hA.row_sum u]
        have hy1_u : y 1 u = 0 := (hy_01 0 u).resolve_right fun h1 ↦ by linarith [hyp 0 u]
        refine ⟨u, ?_, ?_⟩ <;> rw [hz_succ 0 u, hzu, hy1_u]
        · linarith [hr.lt_one 0]
        · linarith [hr.pos 0]
    obtain ⟨i₁, hi₁_0, hi₁_1⟩ := hex_z1
    obtain ⟨k, hki₁⟩ := exists_incoming_adj_of_isStronglyConnected hirr i₁
    have hAki₁_pos : 0 < A k i₁ :=
      lt_of_le_of_ne (hA.nonneg k i₁) ((interactionDigraph_adj A k i₁).mp hki₁).2.symm
    have hp1_pos : 0 < ∑ j : V, A k j * z 1 j := lt_of_lt_of_le (mul_pos hAki₁_pos hi₁_0)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA.nonneg k j) (hz_Icc 1 j).1) (mem_univ i₁))
    have hp1_lt1 : ∑ j : V, A k j * z 1 j < 1 := by
      have hcomp : 1 - ∑ j : V, A k j * z 1 j = ∑ j : V, A k j * (1 - z 1 j) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hA.row_sum k]
      have hpos_comp : 0 < ∑ j : V, A k j * (1 - z 1 j) :=
        lt_of_lt_of_le (mul_pos hAki₁_pos (sub_pos.mpr hi₁_1)) (Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hA.nonneg k j) (sub_nonneg.mpr (hz_Icc 1 j).2)) (mem_univ i₁))
      linarith
    rcases hy_01 1 k with h0 | h1 <;> linarith [hyp 1 k]

private lemma cooperativeSyncK_inv_const [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (hirr : (interactionDigraph A).IsStronglyConnected) {π : V → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1) (hπA : π ᵥ* A = π) (z : ℝ) :
    -((cooperativeSyncK A π)⁻¹ *ᵥ (fun _ : V ↦ z)) = fun _ : V ↦ z := by
  have hK := isHurwitzStable_cooperativeSyncK hA hirr hπ_pos hπ_sum hπA
  have hones : (fun _ : V ↦ z) = z • (1 : V → ℝ) := by ext; simp
  have hmul : cooperativeSyncK A π *ᵥ (z • (1 : V → ℝ)) = -(z • (1 : V → ℝ)) := by
    rw [cooperativeSyncK_mulVec, Matrix.mulVec_smul, cooperativeK_mulVec_one hA.row_sum,
      smul_zero, zero_sub]
    have hdot : π ⬝ᵥ (z • (1 : V → ℝ)) = z := by simp [dotProduct, ← Finset.sum_mul, hπ_sum]
    rw [hdot]
  rw [hones, show -((cooperativeSyncK A π)⁻¹ *ᵥ (z • (1 : V → ℝ))) =
    (cooperativeSyncK A π)⁻¹ *ᵥ (-(z • (1 : V → ℝ))) from (Matrix.mulVec_neg _ _).symm,
    ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK.isUnit_det, Matrix.one_mulVec]

/-- **Unconditional almost-sure synchronization for cooperative reinforced dynamics**: on a finite
nonempty agent set `V` with row-stochastic interaction matrix `A` whose interaction digraph is
strongly connected, all agent trajectories `Z n ω i` converge almost surely to a common
`[0, 1]`-valued random variable `Z_inf`, with stationary-weighted expectation conservation. -/
theorem cooperative_ae_synchronization [Nonempty V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (hirr : (interactionDigraph A).IsStronglyConnected)
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCooperativeDynamics r A ℱ P Z Y) :
    ∃ Z_inf : Ω → ℝ, StronglyMeasurable[mΩ] Z_inf ∧ (∀ ω, Z_inf ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) ∧
      ∀ π : V → ℝ, (∀ i, 0 ≤ π i) → (∑ i, π i = 1) → π ᵥ* A = π →
        (∫ ω, Z_inf ω ∂P) = ∑ i : V, π i * ∫ ω, Z 0 ω i ∂P := by
  classical
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨hbase, _⟩ := (isCooperativeDynamics_iff r A ℱ P Z Y).mp hdyn
  obtain ⟨π₀, ⟨hπ₀_pos, hπ₀_sum, hπ₀A⟩, _⟩ := existsUnique_stationaryVec hA hirr
  have hπ₀_nn : ∀ i, 0 ≤ π₀ i := fun i ↦ (hπ₀_pos i).le
  have hmart := martingale_consensusMartingale hr hπ₀_nn hπ₀_sum hπ₀A hdyn
  have hM_nn : ∀ n, 0 ≤ᵐ[P] consensusMartingale π₀ Z n := fun n ↦
    ae_of_all P fun ω ↦ (consensusMartingale_mem_Icc hπ₀_nn hπ₀_sum hr hbase n ω).1
  obtain ⟨htend_L, _⟩ := hmart.supermartingale.ae_tendsto_limitProcess_of_nonneg hM_nn
  let Z_inf : Ω → ℝ := fun ω ↦ max 0 (min 1 (ℱ.limitProcess (consensusMartingale π₀ Z) P ω))
  have hZ_inf_meas : StronglyMeasurable[mΩ] Z_inf :=
    stronglyMeasurable_const.sup (stronglyMeasurable_const.inf ℱ.stronglyMeasurable_limit_process')
  have hZ_inf_Icc : ∀ ω, Z_inf ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun ω ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have htend_M : ∀ᵐ ω ∂P, Tendsto (fun n ↦ consensusMartingale π₀ Z n ω) atTop (𝓝 (Z_inf ω)) := by
    filter_upwards [htend_L] with ω hω
    have h1 := ge_of_tendsto' hω fun n ↦ (consensusMartingale_mem_Icc hπ₀_nn hπ₀_sum hr hbase n ω).1
    have h2 := le_of_tendsto' hω fun n ↦ (consensusMartingale_mem_Icc hπ₀_nn hπ₀_sum hr hbase n ω).2
    dsimp only [Z_inf]; rwa [min_eq_right h2, max_eq_right h1]
  have hK := isHurwitzStable_cooperativeSyncK hA hirr hπ₀_pos hπ₀_sum hπ₀A
  have hrec : ∀ᵐ ω ∂P, ∀ n, vecState Z (n + 1) ω = vecState Z n ω + r n •
      ((WithLp.equiv 2 (V → ℝ)).symm
          (cooperativeSyncK A π₀ *ᵥ Z n ω + fun _ ↦ consensusMartingale π₀ Z n ω) +
        vecInnovation Y ℱ P n ω) := by
    filter_upwards [ae_vecState_succ_cooperative hdyn] with ω hω n
    have hsplit : cooperativeSyncK A π₀ *ᵥ Z n ω + (fun _ ↦ consensusMartingale π₀ Z n ω) =
        cooperativeK A *ᵥ Z n ω := by
      rw [cooperativeSyncK_mulVec]; ext i; simp [consensusMartingale, dotProduct]
    rw [hsplit, hω n]
  have htend_vec := hurwitz_affine_reinforced_ae_tendsto hr hK hbase
    (cSeq := fun n ω _ ↦ consensusMartingale π₀ Z n ω) (cLim := fun ω _ ↦ Z_inf ω)
    (htend_M.mono fun ω hω _ ↦ hω) hrec
  have htend_coord : ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω)) := by
    filter_upwards [htend_vec] with ω hω
    rw [cooperativeSyncK_inv_const hA hirr hπ₀_pos hπ₀_sum hπ₀A (Z_inf ω)] at hω
    exact tendsto_pi_nhds.mp hω
  refine ⟨Z_inf, hZ_inf_meas, hZ_inf_Icc, htend_coord, fun π hπ_nn hπ_sum hπA ↦ ?_⟩
  have hmart_π := martingale_consensusMartingale hr hπ_nn hπ_sum hπA hdyn
  have htend_int : Tendsto (fun n ↦ ∫ ω, consensusMartingale π Z n ω ∂P)
      atTop (𝓝 (∫ ω, Z_inf ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hmart_π.integrable n).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun n ↦ ae_of_all P fun ω ↦ ?_) (htend_coord.mono fun ω hω ↦ ?_)
    · have hm := consensusMartingale_mem_Icc hπ_nn hπ_sum hr hbase n ω
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2
    · simpa only [consensusMartingale, ← Finset.sum_mul, hπ_sum, one_mul] using
        tendsto_finsetSum Finset.univ fun i _ ↦ (hω i).const_mul (π i)
  have hconst_int : ∀ n, (∫ ω, consensusMartingale π Z n ω ∂P) =
      ∫ ω, consensusMartingale π Z 0 ω ∂P := fun n ↦ by
    simpa only [Measure.restrict_univ] using (hmart_π.setIntegral_eq (Nat.zero_le n) .univ).symm
  have hZ0_int : ∀ i : V, Integrable (fun ω ↦ Z 0 ω i) P := fun i ↦
    Integrable.of_bound (((hbase.stronglyMeasurable_Z 0 i).mono (ℱ.le 0)).aestronglyMeasurable) 1
      (ae_of_all P fun ω ↦ by
        have hz := hbase.Z_mem_Icc hr 0 ω i; rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2)
  rw [tendsto_nhds_unique (htend_int.congr hconst_int) tendsto_const_nhds]
  dsimp only [consensusMartingale]
  rw [integral_finsetSum _ fun i _ ↦ (hZ0_int i).const_mul (π i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- **Cooperative convergence, synchronization, and non-degeneracy**: under conditionally
uncorrelated innovations and non-polar initial state `Z 0`, all agent states synchronize almost
surely to a `[0, 1]`-valued random variable `Z_inf` with `P {ω | Z_inf ω = x} < 1` on `[0, 1]`. -/
theorem cooperative_convergence_and_nondegenerate [Nonempty V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (hirr : (interactionDigraph A).IsStronglyConnected)
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCooperativeDynamics r A ℱ P Z Y)
    (huncorr : IsCondUncorrelated Y ℱ P)
    (hnot0 : ¬ (∀ᵐ ω ∂P, ∀ i : V, Z 0 ω i = 0)) (hnot1 : ¬ (∀ᵐ ω ∂P, ∀ i : V, Z 0 ω i = 1)) :
    ∃ Z_inf : Ω → ℝ, StronglyMeasurable[mΩ] Z_inf ∧ (∀ ω, Z_inf ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, P {ω | Z_inf ω = x} < 1 := by
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨Z_inf, hZ_inf_meas, hZ_inf_Icc, htend_coord, _⟩ :=
    cooperative_ae_synchronization hr hA hirr hdyn
  obtain ⟨hbase, hcond⟩ := (isCooperativeDynamics_iff r A ℱ P Z Y).mp hdyn
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπA⟩, _⟩ := existsUnique_stationaryVec hA hirr
  have hπ_nn : ∀ i, 0 ≤ π i := fun i ↦ (hπ_pos i).le
  refine ⟨Z_inf, hZ_inf_meas, hZ_inf_Icc, htend_coord, fun x hx ↦ ?_⟩
  refine lt_of_le_of_ne prob_le_one fun hprob1 ↦ ?_
  have hs_meas : MeasurableSet {ω : Ω | Z_inf ω = x} :=
    hZ_inf_meas.measurable (measurableSet_singleton x)
  have hae_x : ∀ᵐ ω ∂P, Z_inf ω = x := ae_iff.mpr (by
    change P {ω : Ω | Z_inf ω = x}ᶜ = 0
    rw [measure_compl hs_meas (measure_ne_top P _), measure_univ, hprob1, tsub_self])
  have htend_M_x : ∀ᵐ ω ∂P, Tendsto (fun n ↦ consensusMartingale π Z n ω) atTop (𝓝 x) := by
    filter_upwards [htend_coord, hae_x] with ω hω hxω
    simpa only [consensusMartingale, ← Finset.sum_mul, hπ_sum, one_mul, hxω] using
      tendsto_finsetSum Finset.univ fun i _ ↦ (hω i).const_mul (π i)
  have hconst := ae_consensusMartingale_eq_const_of_ae_tendsto hr hπ_nn hπ_sum hπA hdyn hx htend_M_x
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · refine hnot0 ((hconst 0).mono fun ω hω i ↦ ?_)
    have hnn : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ π j * Z 0 ω j := fun j _ ↦
      mul_nonneg (hπ_nn j) (hbase.Z_mem_Icc hr 0 ω j).1
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hω i
      (Finset.mem_univ i))).resolve_left (hπ_pos i).ne'
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · refine hnot1 ((hconst 0).mono fun ω hω i ↦ ?_)
      have hdiff : ∑ j : V, π j * (1 - Z 0 ω j) = 0 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hπ_sum]
        dsimp only [consensusMartingale] at hω; linarith
      have hnn : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ π j * (1 - Z 0 ω j) := fun j _ ↦
        mul_nonneg (hπ_nn j) (sub_nonneg.mpr (hbase.Z_mem_Icc hr 0 ω j).2)
      linarith [(mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i
        (Finset.mem_univ i))).resolve_left (hπ_pos i).ne']
    · have hinnov_zero :=
        ae_scalarInnovation_eq_zero_of_consensus_const hr hπ_pos hπA hdyn huncorr hconst
      have hfull : ∀ᵐ ω ∂P, consensusMartingale π Z 0 ω = x ∧
          ∀ n (i : V), Y (n + 1) ω i = ∑ j : V, A i j * Z n ω j := by
        filter_upwards [hconst 0, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦ hcond n i,
          ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦ hinnov_zero n i]
          with ω hM0 hcond_ω hinnov_ω
        refine ⟨hM0, fun n i ↦ ?_⟩
        have h0 := hinnov_ω n i
        simp only [scalarInnovation_apply, Pi.zero_apply] at h0; linarith [hcond_ω n i]
      have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
      obtain ⟨ω, hM0_ω, hyp_ω⟩ := hfull.exists
      obtain ⟨_, _, _, hY_01, hZ_succ⟩ := (isReinforcedBase_iff r ℱ Z Y).mp hbase
      exact false_of_interior_consensus_without_noise hr hA hirr hπ_sum
        (fun n i ↦ Z n ω i) (fun n i ↦ Y n ω i) (fun n i ↦ hbase.Z_mem_Icc hr n ω i)
        (fun n i ↦ hY_01 n ω i) (fun n i ↦ hZ_succ n ω i) hx0 hx1 hM0_ω hyp_ω

end CooperativeConvergence

/-! ### 3. Competitive Convergence and Bipartite Dichotomy on Irreducible Graphs -/

section CompetitiveConvergence

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

private lemma ae_bipartite_tendsto_of_flip {P : Measure Ω} {I J : Set V} (hdisj : Disjoint I J)
    {Z : ℕ → Ω → V → ℝ} {Z_inf : Ω → ℝ}
    (htend : ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ bipartiteFlip J Z n ω i) atTop (𝓝 (Z_inf ω))) :
    ∀ᵐ ω ∂P, (∀ i ∈ I, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) ∧
      (∀ i ∈ J, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (1 - Z_inf ω))) := by
  filter_upwards [htend] with ω hω
  refine ⟨fun i hiI ↦ ?_, fun i hiJ ↦ ?_⟩
  · simpa only [bipartiteFlip_of_notMem Z _ ω (Set.disjoint_left.mp hdisj hiI)] using hω i
  · have hflip : Tendsto (fun n ↦ 1 - Z n ω i) atTop (𝓝 (Z_inf ω)) := by
      simpa only [bipartiteFlip_of_mem Z _ ω hiJ] using hω i
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hflip).congr fun n ↦ sub_sub_cancel 1 (Z n ω i)

section CompetitiveFintype

variable [Fintype V] [Nonempty V] [DecidableEq V]

private lemma competitiveK_inv_competitiveC {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected)
    (hnbip : ¬ (interactionGraph A).IsBipartite) :
    -((competitiveK A)⁻¹ *ᵥ competitiveC A) = fun _ : V ↦ (1 / 2 : ℝ) := by
  have hK := isHurwitzStable_competitiveK_of_not_isBipartite hA hirr hnbip
  have hc_eq : competitiveC A = -(competitiveK A *ᵥ ((1 / 2 : ℝ) • (1 : V → ℝ))) :=
    eq_neg_of_add_eq_zero_right (competitiveK_mulVec_half_ones hA.row_sum)
  rw [hc_eq, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hK.isUnit_det, Matrix.one_mulVec]
  ext i; simp

/-- **Almost-sure convergence to `1 / 2` for non-bipartite competitive reinforced dynamics** on a
strongly connected interaction digraph. -/
theorem competitive_ae_tendsto_half_of_not_isBipartite {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected)
    (hnbip : ¬ (interactionGraph A).IsBipartite) {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCompetitiveDynamics r A ℱ P Z Y) :
    ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (1 / 2 : ℝ)) := by
  obtain ⟨hbase, _⟩ := (isCompetitiveDynamics_iff r A ℱ P Z Y).mp hdyn
  have hK := isHurwitzStable_competitiveK_of_not_isBipartite hA hirr hnbip
  have htend := hurwitz_affine_reinforced_ae_tendsto hr hK hbase
    (cSeq := fun _ _ ↦ competitiveC A) (cLim := fun _ ↦ competitiveC A)
    (ae_of_all P fun _ _ ↦ tendsto_const_nhds) (ae_vecState_succ_competitive hA hdyn)
  filter_upwards [htend] with ω hω
  rw [competitiveK_inv_competitiveC hA hirr hnbip] at hω
  exact tendsto_pi_nhds.mp hω

/-- **Unconditional bipartite anti-synchronization for competitive reinforced dynamics** on a
strongly connected interaction digraph with bipartition `(I, J)` covering `Set.univ`. -/
theorem competitive_bipartite_ae_synchronization {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) {I J : Set V} (hdisj : Disjoint I J)
    (huniv : I ∪ J = Set.univ) (hbip : (interactionGraph A).IsBipartiteWith I J)
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCompetitiveDynamics r A ℱ P Z Y) :
    ∃ Z_inf : Ω → ℝ, StronglyMeasurable[mΩ] Z_inf ∧ (∀ ω, Z_inf ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ ω ∂P, (∀ i ∈ I, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) ∧
        (∀ i ∈ J, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (1 - Z_inf ω))) := by
  obtain ⟨Z_inf, hZ_meas, hZ_Icc, htend, _⟩ := cooperative_ae_synchronization hr hA hirr
    (isCooperativeDynamics_bipartiteFlip hA hdisj huniv hbip hdyn)
  exact ⟨Z_inf, hZ_meas, hZ_Icc, ae_bipartite_tendsto_of_flip hdisj htend⟩

/-- **Bipartite anti-synchronization and non-degeneracy for competitive reinforced dynamics** under
conditionally uncorrelated innovations and initial state `Z 0` not almost surely polarized on
`(I, J)`. -/
theorem competitive_bipartite_convergence_and_nondegenerate {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (hirr : (interactionDigraph A).IsStronglyConnected) {I J : Set V}
    (hdisj : Disjoint I J) (huniv : I ∪ J = Set.univ)
    (hbip : (interactionGraph A).IsBipartiteWith I J) {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCompetitiveDynamics r A ℱ P Z Y)
    (huncorr : IsCondUncorrelated Y ℱ P)
    (hnot0 : ¬ (∀ᵐ ω ∂P, (∀ i ∈ I, Z 0 ω i = 0) ∧ (∀ i ∈ J, Z 0 ω i = 1)))
    (hnot1 : ¬ (∀ᵐ ω ∂P, (∀ i ∈ I, Z 0 ω i = 1) ∧ (∀ i ∈ J, Z 0 ω i = 0))) :
    ∃ Z_inf : Ω → ℝ, StronglyMeasurable[mΩ] Z_inf ∧ (∀ ω, Z_inf ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, (∀ i ∈ I, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) ∧
        (∀ i ∈ J, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (1 - Z_inf ω)))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, P {ω | Z_inf ω = x} < 1 := by
  obtain ⟨hbase, _⟩ := (isCompetitiveDynamics_iff r A ℱ P Z Y).mp hdyn
  have hcoop := isCooperativeDynamics_bipartiteFlip hA hdisj huniv hbip hdyn
  have huncorr_flip := isCondUncorrelated_bipartiteFlip J hbase huncorr
  have hnot0_flip : ¬ (∀ᵐ ω ∂P, ∀ i : V, bipartiteFlip J Z 0 ω i = 0) := fun hae ↦
    hnot0 <| hae.mono fun ω hω ↦ ⟨fun i hiI ↦ by
      simpa only [bipartiteFlip_of_notMem Z 0 ω (Set.disjoint_left.mp hdisj hiI)] using hω i,
      fun i hiJ ↦ by have hi := hω i; rw [bipartiteFlip_of_mem Z 0 ω hiJ] at hi; linarith⟩
  have hnot1_flip : ¬ (∀ᵐ ω ∂P, ∀ i : V, bipartiteFlip J Z 0 ω i = 1) := fun hae ↦
    hnot1 <| hae.mono fun ω hω ↦ ⟨fun i hiI ↦ by
      simpa only [bipartiteFlip_of_notMem Z 0 ω (Set.disjoint_left.mp hdisj hiI)] using hω i,
      fun i hiJ ↦ by have hi := hω i; rw [bipartiteFlip_of_mem Z 0 ω hiJ] at hi; linarith⟩
  obtain ⟨Z_inf, hZ_meas, hZ_Icc, htend, hndeg⟩ :=
    cooperative_convergence_and_nondegenerate hr hA hirr hcoop huncorr_flip hnot0_flip hnot1_flip
  exact ⟨Z_inf, hZ_meas, hZ_Icc, ae_bipartite_tendsto_of_flip hdisj htend, hndeg⟩

/-- **Convergence and synchronization dichotomy for irreducible competitive reinforced dynamics**:
`(Z n)` converges almost surely to a `[0, 1]^V`-valued random vector, equal to `1 / 2` when
`interactionGraph A` is not bipartite, and of bipartite form `(Z_inf, 1 - Z_inf)` (non-degenerate
under conditional uncorrelatedness and non-polar `Z 0`) when `interactionGraph A` is bipartite. -/
theorem competitive_irreducible_convergence {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ}
    (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    (hirr : (interactionDigraph A).IsStronglyConnected) {ℱ : Filtration ℕ mΩ}
    {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsCompetitiveDynamics r A ℱ P Z Y) :
    (∃ Z_vec : Ω → V → ℝ, (∀ i, StronglyMeasurable[mΩ] (fun ω ↦ Z_vec ω i)) ∧
        (∀ ω i, Z_vec ω i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_vec ω i))) ∧
      (¬ (interactionGraph A).IsBipartite →
        ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (1 / 2 : ℝ))) ∧
      ∀ I J : Set V, Disjoint I J → I ∪ J = Set.univ →
        (interactionGraph A).IsBipartiteWith I J →
        ∃ Z_inf : Ω → ℝ, StronglyMeasurable[mΩ] Z_inf ∧ (∀ ω, Z_inf ω ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ᵐ ω ∂P, (∀ i ∈ I, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) ∧
            (∀ i ∈ J, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (1 - Z_inf ω)))) ∧
          (IsCondUncorrelated Y ℱ P →
            ¬ (∀ᵐ ω ∂P, (∀ i ∈ I, Z 0 ω i = 0) ∧ (∀ i ∈ J, Z 0 ω i = 1)) →
            ¬ (∀ᵐ ω ∂P, (∀ i ∈ I, Z 0 ω i = 1) ∧ (∀ i ∈ J, Z 0 ω i = 0)) →
            ∀ x ∈ Set.Icc (0 : ℝ) 1, P {ω | Z_inf ω = x} < 1) := by
  classical
  refine ⟨?_, fun hnbip ↦ competitive_ae_tendsto_half_of_not_isBipartite hr hA hirr hnbip hdyn,
    fun I J hdisj huniv hbip ↦ ?_⟩
  · by_cases hbip : (interactionGraph A).IsBipartite
    · obtain ⟨I, J, hdisj, huniv, hbipIJ⟩ := exists_bipartition_univ_of_isBipartite hbip
      obtain ⟨Z_inf, hZ_meas, hZ_Icc, htend⟩ :=
        competitive_bipartite_ae_synchronization hr hA hirr hdisj huniv hbipIJ hdyn
      refine ⟨fun ω i ↦ if i ∈ I then Z_inf ω else 1 - Z_inf ω, fun i ↦ ?_, fun ω i ↦ ?_, ?_⟩
      · by_cases hi : i ∈ I
        · simpa [hi] using hZ_meas
        · rw [show (fun ω ↦ if i ∈ I then Z_inf ω else 1 - Z_inf ω) = (fun _ ↦ (1 : ℝ)) - Z_inf
            from funext fun _ ↦ by simp [hi]]
          exact stronglyMeasurable_const.sub hZ_meas
      · by_cases hi : i ∈ I
        · simpa [hi] using hZ_Icc ω
        · exact ⟨by simp [hi]; linarith [(hZ_Icc ω).2], by simp [hi]; linarith [(hZ_Icc ω).1]⟩
      · filter_upwards [htend] with ω hω i
        by_cases hi : i ∈ I
        · simpa [hi] using hω.1 i hi
        · simpa [hi] using hω.2 i ((huniv.symm ▸ Set.mem_univ i).resolve_left hi)
    · exact ⟨fun _ _ ↦ (1 / 2 : ℝ), fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ by norm_num,
        competitive_ae_tendsto_half_of_not_isBipartite hr hA hirr hbip hdyn⟩
  · by_cases hhyp : IsCondUncorrelated Y ℱ P ∧
        ¬ (∀ᵐ ω ∂P, (∀ i ∈ I, Z 0 ω i = 0) ∧ (∀ i ∈ J, Z 0 ω i = 1)) ∧
        ¬ (∀ᵐ ω ∂P, (∀ i ∈ I, Z 0 ω i = 1) ∧ (∀ i ∈ J, Z 0 ω i = 0))
    · obtain ⟨Z_inf, hZ_meas, hZ_Icc, htend, hndeg⟩ :=
        competitive_bipartite_convergence_and_nondegenerate hr hA hirr hdisj huniv hbip hdyn
          hhyp.1 hhyp.2.1 hhyp.2.2
      exact ⟨Z_inf, hZ_meas, hZ_Icc, htend, fun _ _ _ ↦ hndeg⟩
    · obtain ⟨Z_inf, hZ_meas, hZ_Icc, htend⟩ :=
        competitive_bipartite_ae_synchronization hr hA hirr hdisj huniv hbip hdyn
      exact ⟨Z_inf, hZ_meas, hZ_Icc, htend, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hhyp⟩

end CompetitiveFintype
end CompetitiveConvergence

/-! ### 4. Two-Agent Swap Matrix and Polar Non-Degeneracy Counterexamples -/

section PolarCounterexamples

/-- The two-agent pure off-diagonal swap stochastic matrix `![![0, 1], ![1, 0]]`. -/
def swapStochastic : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

/-- Definitional expansion of `swapStochastic`. -/
theorem swapStochastic_def : swapStochastic = Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- Entrywise evaluation of `swapStochastic`. -/
@[simp, grind =]
theorem swapStochastic_apply (i j : Fin 2) :
    swapStochastic i j = ![![(0 : ℝ), 1], ![1, 0]] i j := by rfl

/-- `swapStochastic` is a row-stochastic matrix. -/
theorem isStochasticMatrix_swapStochastic : IsStochasticMatrix swapStochastic := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]⟩

/-- `interactionDigraph swapStochastic` is strongly connected. -/
theorem isStronglyConnected_interactionDigraph_swapStochastic :
    (interactionDigraph swapStochastic).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro i j; fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single (by simp [interactionDigraph_adj])
  · exact .single (by simp [interactionDigraph_adj])
  · exact .refl

/-- `interactionGraph swapStochastic` is bipartite with vertex parts `{0}` and `{1}`. -/
theorem isBipartiteWith_interactionGraph_swapStochastic :
    (interactionGraph swapStochastic).IsBipartiteWith ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) :=
  ⟨by simp, fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [interactionGraph_adj]⟩

private lemma condExp_unit_top_eq (P : Measure Unit) [IsProbabilityMeasure P] (n : ℕ)
    (f : Unit → ℝ) : P[f | (⊤ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) n] = f := by
  rw [show f = fun _ ↦ f () from funext fun ⟨⟩ ↦ rfl]
  exact condExp_const ((⊤ : Filtration ℕ _).le n) (f ())

/-- **Polar initial-state counterexample for cooperative non-degeneracy**: on `Fin 2` with
`swapStochastic`, `urnStepSize 1`, and `P = Measure.dirac ()`, `Z ≡ 0` and `Y ≡ 0` satisfy
`IsCooperativeDynamics` and `IsCondUncorrelated`, yet `P {ω | Z_inf ω = 0} = 1` at `0 ∈ [0, 1]`. -/
theorem cooperative_polar_counterexample_prob_eq_one :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
    let Z : ℕ → Unit → Fin 2 → ℝ := fun _ _ _ ↦ 0
    IsStepSize (urnStepSize 1) ∧ IsStochasticMatrix swapStochastic ∧
      (interactionDigraph swapStochastic).IsStronglyConnected ∧
      IsCooperativeDynamics (urnStepSize 1) swapStochastic ℱ P Z Z ∧ IsCondUncorrelated Z ℱ P ∧
      ∀ Z_inf : Unit → ℝ,
        (∀ᵐ ω ∂P, ∀ i : Fin 2, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) →
        (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ P {ω | Z_inf ω = 0} = 1 := by
  dsimp only
  let P : Measure Unit := Measure.dirac ()
  refine ⟨isStepSize_urnStepSize (le_refl 1), isStochasticMatrix_swapStochastic,
    isStronglyConnected_interactionDigraph_swapStochastic, ?_, ?_, ?_⟩
  · rw [isCooperativeDynamics_iff, isReinforcedBase_iff]
    refine ⟨⟨fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ stronglyMeasurable_const,
      fun _ _ ↦ by simp, fun _ _ _ ↦ Or.inl rfl, fun _ _ _ ↦ by ring⟩, fun n _ ↦ ?_⟩
    rw [condExp_unit_top_eq]; exact ae_of_all P fun _ ↦ by simp
  · rw [isCondUncorrelated_iff]; intro n _ _ _
    simp only [condExp_unit_top_eq, sub_self, mul_zero]; exact ae_of_all P fun _ ↦ rfl
  · intro Z_inf htend
    have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨⟨⟩, h0⟩ := htend.exists
    have hZ0 : Z_inf () = 0 := tendsto_nhds_unique (h0 0) tendsto_const_nhds
    have hset : {ω : Unit | Z_inf ω = 0} = Set.univ := by ext ⟨⟩; simp [hZ0]
    exact ⟨by norm_num, by rw [hset, measure_univ]⟩

/-- **Polar initial-state counterexample for bipartite competitive non-degeneracy**: on `Fin 2`
with `swapStochastic` (bipartition `({0}, {1})`), `urnStepSize 1`, and `P = Measure.dirac ()`,
`Z n _ = ![1, 0]` and `Y n _ = ![1, 0]` satisfy `IsCompetitiveDynamics` and `IsCondUncorrelated`,
yet `P {ω | Z_inf ω = 1} = 1` at `1 ∈ [0, 1]`. -/
theorem competitive_bipartite_polar_counterexample_prob_eq_one :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
    let Z : ℕ → Unit → Fin 2 → ℝ := fun _ _ ↦ ![1, 0]
    IsStepSize (urnStepSize 1) ∧ IsStochasticMatrix swapStochastic ∧
      (interactionDigraph swapStochastic).IsStronglyConnected ∧
      Disjoint ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) ∧
      ({0} : Set (Fin 2)) ∪ ({1} : Set (Fin 2)) = Set.univ ∧
      (interactionGraph swapStochastic).IsBipartiteWith ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) ∧
      IsCompetitiveDynamics (urnStepSize 1) swapStochastic ℱ P Z Z ∧ IsCondUncorrelated Z ℱ P ∧
      ∀ Z_inf : Unit → ℝ,
        (∀ᵐ ω ∂P, (∀ i ∈ ({0} : Set (Fin 2)), Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) ∧
          (∀ i ∈ ({1} : Set (Fin 2)), Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (1 - Z_inf ω)))) →
        (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ P {ω | Z_inf ω = 1} = 1 := by
  dsimp only
  let P : Measure Unit := Measure.dirac ()
  have huniv : ({0} : Set (Fin 2)) ∪ ({1} : Set (Fin 2)) = Set.univ := by
    ext i; fin_cases i <;> simp
  refine ⟨isStepSize_urnStepSize (le_refl 1), isStochasticMatrix_swapStochastic,
    isStronglyConnected_interactionDigraph_swapStochastic, by simp, huniv,
    isBipartiteWith_interactionGraph_swapStochastic, ?_, ?_, ?_⟩
  · rw [isCompetitiveDynamics_iff, isReinforcedBase_iff]
    refine ⟨⟨fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ stronglyMeasurable_const,
      fun _ i ↦ by fin_cases i <;> simp, fun _ _ i ↦ by fin_cases i <;> simp,
      fun n _ i ↦ by fin_cases i <;> dsimp <;> ring⟩, fun n i ↦ ?_⟩
    rw [condExp_unit_top_eq]; exact ae_of_all P fun _ ↦ by fin_cases i <;> simp [Fin.sum_univ_two]
  · rw [isCondUncorrelated_iff]; intro n _ _ _
    simp only [condExp_unit_top_eq, sub_self, mul_zero]; exact ae_of_all P fun _ ↦ rfl
  · intro Z_inf htend
    have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨⟨⟩, h1, _⟩ := htend.exists
    have hZ1 : Z_inf () = 1 := tendsto_nhds_unique (h1 0 (Set.mem_singleton 0)) tendsto_const_nhds
    have hset : {ω : Unit | Z_inf ω = 1} = Set.univ := by ext ⟨⟩; simp [hZ1]
    exact ⟨by norm_num, by rw [hset, measure_univ]⟩

end PolarCounterexamples

end Papers.arxiv_2509_13493
