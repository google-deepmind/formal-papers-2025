module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeIndependence
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2508_17822.Defs
import Papers.arxiv_2508_17822.PoissonAndEnsembles

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sparse Random-Graph Counterexamples to Printed Residual and Self-Connectivity Scalings

This module proves two concrete sparse random-graph ensemble counterexamples unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via Markov's inequality on
vertex degrees conditioned on fixed edges:

1. **Sub-boundary oversquashing exponent (`subboundary_oversquashing_pow_r_counterexample`)**:
   - On the sparse Erdős–Rényi ensemble `V n = Fin (n + 4)` with edge probability
     `log (n + 10) / (n + 3)`, proves `IsSparseEnsemble V p`, `⟨d_n⟩ → ∞`, and a conditional
     lower bound `c * ⟨d_n⟩⁻¹ ^ 2 ≤ E[(Â_sym ^ 3)_{i₀ j₀} | λ_{i₀ j₀} = 1]`, refuting the
     printed `O(⟨d_n⟩⁻³)` scaling in `theorem:underreaching_oversquashing`
     (`eq:underreachingoversquashing_residual`, `main.tex:639, 1838`) at `r = 3, t = 1` and
     confirming sharpness of the exponent `(r + t + 1) / 2 = 2` in
     `condExp_pow_moorePenroseSymmAdj_subboundary_isBigO`.
2. **Sparse SBM second-order self-connectivity (`sparse_sbm_selfConn_two_counterexample`)**:
   - On the balanced `k = 2`, `h = 1 / 2` sparse planted-partition SBM on `Fin (2 * (n + 10))`
     with expected degree `log (n + 10)`, proves `IsSparseEnsemble V p`, `⟨d_n⟩ → ∞`,
     `⟨d_n⟩ ^ 4 = o(|V n|)`, and a lower bound `c * ⟨d_n⟩⁻¹ ≤ E[η(Â_sym ^ 2)]`, refuting the
     printed `O(⟨d_n⟩⁻²)` scaling in `eq:expected_l_homophily_approx`,
     `theorem:sbm_higher_order_homophily`, and `lemma:planted_partition_connectivity`
     (`main.tex:660, 1326, 1989–1993, 2016`) at `ℓ = 2`.

## Source correspondence

`main.tex`:
- `theorem:underreaching_oversquashing` (`eq:underreachingoversquashing_residual`, `L639, 1838`),
- `eq:expected_l_homophily_approx` (`L660`), `theorem:sbm_higher_order_homophily`
  (`L1326, 1989–1993`), `lemma:planted_partition_connectivity` (`L2016`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2508_17822

/-! ### 1. Logarithmic Degree Growth, Uniform Sparse Ensembles, and Asymptotics -/

section Helpers

private lemma two_lt_log_add_ten (n : ℕ) : 2 < Real.log ((n : ℝ) + 10) := by
  have hexp2 : Real.exp 2 < (n : ℝ) + 10 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (n : ℝ) + 10)).mpr hexp2

private lemma log_add_ten_lt_add_three (n : ℕ) : Real.log ((n : ℝ) + 10) < (n : ℝ) + 3 := by
  have h10_lt : (10 : ℝ) < Real.exp 3 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp3 : (2.7 : ℝ) ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    linarith [show (10 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  have hlog10 : Real.log 10 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h10_lt
  rw [show (n : ℝ) + 10 = 10 * (((n : ℝ) + 10) / 10) by ring,
    Real.log_mul (by norm_num) (by positivity)]
  have hratio := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ) + 10) / 10)
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tendsto_log_nat_add_ten :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 10)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma log_add_ten_pow_isLittleO (k : ℕ) {C : ℝ} (hC : 0 ≤ C) {f : ℕ → ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 10 ≤ C * f n) :
    (fun n : ℕ ↦ (Real.log ((n : ℝ) + 10)) ^ k) =o[atTop] f := by
  have hlog_o : (fun x : ℝ ↦ Real.log x ^ (k : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one
  have hcomp : (fun n : ℕ ↦ (Real.log ((n : ℝ) + 10)) ^ k) =o[atTop] fun n : ℕ ↦ (n : ℝ) + 10 := by
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) + 10) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (10 : ℝ)))
    have h0 := hlog_o.comp_tendsto htend
    refine h0.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · simp [Real.rpow_natCast]
    · simp
  refine hcomp.trans_isBigO (Asymptotics.IsBigO.of_bound C (hf.mono fun n hn ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  exact hn.trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hC)

private lemma expectedDegreeVec_const {V : Type*} [Fintype V] [DecidableEq V]
    (q : unitInterval) (u : V) :
    expectedDegreeVec (fun _ : Sym2 V ↦ q) u = ((Fintype.card V : ℝ) - 1) * (q : ℝ) := by
  have : Nonempty V := ⟨u⟩
  rw [expectedDegreeVec_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  simp only [expectedAdjMatrix_apply, ↓reduceIte, zero_add]
  have hsum :
      ∑ v ∈ Finset.univ.erase u, (if u = v then (0 : ℝ) else (q : ℝ)) =
        ∑ _v ∈ Finset.univ.erase u, (q : ℝ) := Finset.sum_congr rfl fun v hv ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hv).symm]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

private lemma expectedMeanDegree_const {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (q : unitInterval) :
    expectedMeanDegree (fun _ : Sym2 V ↦ q) = ((Fintype.card V : ℝ) - 1) * (q : ℝ) := by
  rw [expectedMeanDegree_def]
  simp_rw [expectedDegreeVec_const]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private lemma isSparseEnsemble_of_const {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (q : ℕ → unitInterval)
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop)
    (hq_pos : ∀ᶠ n in atTop, 0 < (q n : ℝ))
    (hq_o : (fun n ↦ ((Fintype.card (V n) : ℝ) - 1) * (q n : ℝ)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    IsSparseEnsemble V (fun n _ ↦ q n) := by
  rw [isSparseEnsemble_def]
  have hcard2 : ∀ᶠ n in atTop, 2 ≤ Fintype.card (V n) :=
    (hcard.eventually_ge_atTop 2).mono fun _ hn ↦ by exact_mod_cast hn
  have hmean_eq : ∀ᶠ n in atTop,
      expectedMeanDegree (fun _ : Sym2 (V n) ↦ q n) =
        ((Fintype.card (V n) : ℝ) - 1) * (q n : ℝ) :=
    hcard2.mono fun n hn ↦ by
      have : Nonempty (V n) := Fintype.card_pos_iff.mp (by omega)
      exact expectedMeanDegree_const (q n)
  refine ⟨hcard, ?_, ?_, ⟨2, by norm_num, ?_⟩, ⟨1, 1, zero_lt_one, le_rfl, ?_⟩, ?_⟩
  · filter_upwards [hcard2, hq_pos, hmean_eq] with n hn2 hqp hme
    have hnR : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hn2
    rw [hme]; exact mul_pos (by linarith) hqp
  · filter_upwards [hcard2, hq_pos] with n hn2 hqp u
    have hnR : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hn2
    rw [expectedDegreeVec_const]; exact mul_pos (by linarith) hqp
  · filter_upwards [hcard2, hq_pos, hmean_eq] with n hn2 hqp hme u v
    have hnR : (2 : ℝ) ≤ (Fintype.card (V n) : ℝ) := by exact_mod_cast hn2
    have hA_le : expectedAdjMatrix (fun _ : Sym2 (V n) ↦ q n) u v ≤ (q n : ℝ) := by
      rw [expectedAdjMatrix_apply]; split_ifs <;> [exact hqp.le; exact le_rfl]
    refine hA_le.trans ?_
    rw [hme, le_div_iff₀ (by linarith)]
    calc (q n : ℝ) * (Fintype.card (V n) : ℝ)
        ≤ (q n : ℝ) * (2 * ((Fintype.card (V n) : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hqp.le
      _ = 2 * (((Fintype.card (V n) : ℝ) - 1) * (q n : ℝ)) := by ring
  · filter_upwards [hmean_eq] with n hme u
    rw [hme, expectedDegreeVec_const, one_mul]; exact ⟨le_rfl, le_rfl⟩
  · exact hq_o.congr' (hmean_eq.mono fun _ h ↦ h.symm) (Eventually.of_forall fun _ ↦ rfl)

private lemma not_isBigO_inv_pow_of_tendsto {f d : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {a b : ℕ}
    (hab : a < b) (hd_top : Tendsto d atTop atTop)
    (h_lb : ∀ᶠ n in atTop, c * (d n)⁻¹ ^ a ≤ f n) :
    ¬ (f =O[atTop] fun n ↦ (d n)⁻¹ ^ b) := by
  intro hO
  obtain ⟨C, hbound⟩ := hO.bound
  have hcontrad : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hbound, h_lb, hd_top.eventually_ge_atTop 1,
      hd_top.eventually_ge_atTop (max C 0 / c + 1)] with n hn hfn hd1 hdbig
    have hd_pos : 0 < d n := lt_of_lt_of_le zero_lt_one hd1
    have hfn_nn : 0 ≤ f n := (mul_nonneg hc.le (by positivity)).trans hfn
    rw [Real.norm_of_nonneg hfn_nn, Real.norm_of_nonneg (by positivity)] at hn
    have hpow : c * (d n)⁻¹ ^ a ≤ max C 0 * (d n)⁻¹ ^ b :=
      (hfn.trans hn).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hd_pos.le b)
    have hlhs : c * (d n)⁻¹ ^ a * (d n) ^ b = c * (d n) ^ (b - a) := by
      have hb : b = a + (b - a) := by omega
      conv_lhs => rw [hb, pow_add, ← mul_assoc, mul_assoc c, ← mul_pow,
        inv_mul_cancel₀ hd_pos.ne', one_pow, mul_one]
    have hrhs : max C 0 * (d n)⁻¹ ^ b * (d n) ^ b = max C 0 := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hd_pos.ne', one_pow, mul_one]
    rw [hlhs, hrhs] at hmul
    have hpow_ge : d n ≤ (d n) ^ (b - a) := by
      conv_lhs => rw [← pow_one (d n)]
      exact pow_le_pow_right₀ hd1 (by omega)
    have hcd : c * d n ≤ max C 0 := (mul_le_mul_of_nonneg_left hpow_ge hc.le).trans hmul
    have hd_le : d n ≤ max C 0 / c := (le_div_iff₀ hc).mpr (by linarith)
    linarith
  exact absurd (Eventually.exists hcontrad).choose_spec id

end Helpers

/-! ### 2. Conditional Degree Expectation, Markov Bound, and Degree-Inverse Lower Bounds -/

section MarkovDegrees

private lemma sym2_mk_injective_right {V : Type*} (u : V) :
    Function.Injective (fun x : V ↦ s(u, x)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨_, hxy⟩ | ⟨rfl, rfl⟩
  · exact hxy
  · rfl

private lemma measureReal_forcedEdges {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {A₀ : Finset (Sym2 V)} (hA₀ : ∀ e ∈ A₀, ¬ e.IsDiag) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | ∀ e ∈ A₀, e ∈ G.edgeSet} =
      ∏ e ∈ A₀, (p e : ℝ) := by
  have hcyl := inhomogeneousRandomMeasure_cylinder (V := V) p (A := A₀) (B := ∅) hA₀
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right A₀)
  have hset : {G : SimpleGraph V | (∀ e ∈ A₀, e ∈ G.edgeSet) ∧
      ∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet} =
      {G : SimpleGraph V | ∀ e ∈ A₀, e ∈ G.edgeSet} := by ext G; simp
  rw [hset, Finset.prod_empty, mul_one] at hcyl
  rw [measureReal_def, hcyl, ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ (p _).2.1)]

private lemma setIntegral_degree_forcedEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj]
    (p : Sym2 V → unitInterval) {A₀ : Finset (Sym2 V)} (hA₀ : ∀ e ∈ A₀, ¬ e.IsDiag) (u : V) :
    let μ := inhomogeneousRandomMeasure V p
    let E₀ : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ A₀, e ∈ G.edgeSet}
    ∫ G in E₀, (G.degree u : ℝ) ∂μ ≤ μ.real E₀ * ((A₀.card : ℝ) + expectedDegreeVec p u) := by
  dsimp only
  let μ := inhomogeneousRandomMeasure V p
  let E₀ : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ A₀, e ∈ G.edgeSet}
  simp_rw [fun G : SimpleGraph V ↦ G.degree_eq_sum_if_adj (R := ℝ) u]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite.integrableOn]
  have hterm : ∀ v : V, ∫ G in E₀, (if G.Adj u v then (1 : ℝ) else 0) ∂μ ≤
      μ.real E₀ * ((if s(u, v) ∈ A₀ then (1 : ℝ) else 0) + expectedAdjMatrix p u v) := by
    intro v
    by_cases huv : u = v
    · subst huv
      have h0 : ∀ G : SimpleGraph V, (if G.Adj u u then (1 : ℝ) else 0) = 0 := fun G ↦ by simp
      simp_rw [h0, integral_zero]
      exact mul_nonneg measureReal_nonneg
        (add_nonneg (by split_ifs <;> norm_num) (expectedAdjMatrix_nonneg p u u))
    · let S : Set (SimpleGraph V) := {G : SimpleGraph V | G.Adj u v}
      have hind : (fun G : SimpleGraph V ↦ if G.Adj u v then (1 : ℝ) else 0) =
          S.indicator (fun _ ↦ (1 : ℝ)) := funext fun G ↦ by
        by_cases hG : G.Adj u v <;> simp [S, hG]
      rw [hind, setIntegral_indicator (Set.toFinite S).measurableSet, setIntegral_const,
        smul_eq_mul, mul_one]
      by_cases he : s(u, v) ∈ A₀
      · have hsub : E₀ ∩ S = E₀ := by
          ext G; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E₀, S, and_iff_left_iff_imp]
          exact fun hG ↦ (SimpleGraph.mem_edgeSet (G := G)).mp (hG s(u, v) he)
        rw [hsub, ite_eq_left_iff.mpr fun h ↦ absurd he h]
        exact le_mul_of_one_le_right measureReal_nonneg
          (by linarith [expectedAdjMatrix_nonneg p u v])
      · have hA₁ : ∀ e ∈ insert s(u, v) A₀, ¬ e.IsDiag := by
          intro e he'
          rcases Finset.mem_insert.mp he' with rfl | heA
          · simpa [Sym2.mk_isDiag_iff] using huv
          · exact hA₀ e heA
        have hinter : E₀ ∩ S = {G : SimpleGraph V | ∀ e ∈ insert s(u, v) A₀, e ∈ G.edgeSet} := by
          ext G; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert,
            forall_eq_or_imp, E₀, S, SimpleGraph.mem_edgeSet]; tauto
        rw [hinter, measureReal_forcedEdges p hA₁, Finset.prod_insert he,
          ← measureReal_forcedEdges p hA₀, ite_eq_right_iff.mpr fun h ↦ absurd h he, zero_add,
          expectedAdjMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
        exact le_of_eq (mul_comm _ _)
  refine (Finset.sum_le_sum fun v _ ↦ hterm v).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← expectedDegreeVec_apply]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) measureReal_nonneg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have himg : (Finset.univ.filter (fun v : V ↦ s(u, v) ∈ A₀)).image (fun v ↦ s(u, v)) ⊆ A₀ := by
    intro e he'; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he'; exact (Finset.mem_filter.mp hv).2
  have hcard_le : (Finset.univ.filter (fun v : V ↦ s(u, v) ∈ A₀)).card ≤ A₀.card := by
    calc (Finset.univ.filter (fun v : V ↦ s(u, v) ∈ A₀)).card
        = ((Finset.univ.filter (fun v : V ↦ s(u, v) ∈ A₀)).image (fun v ↦ s(u, v))).card :=
          (Finset.card_image_of_injective _ (sym2_mk_injective_right u)).symm
      _ ≤ A₀.card := Finset.card_le_card himg
  exact_mod_cast hcard_le

private lemma markov_forcedEdges_sum_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, DecidableRel G.Adj]
    (p : Sym2 V → unitInterval) {A₀ : Finset (Sym2 V)} (hA₀ : ∀ e ∈ A₀, ¬ e.IsDiag)
    (T : Finset V) {B M : ℝ} (hM : 0 < M)
    (hB : ∀ u ∈ T, (A₀.card : ℝ) + expectedDegreeVec p u ≤ B)
    (hTB : (T.card : ℝ) * B ≤ M / 2) :
    let μ := inhomogeneousRandomMeasure V p
    let E₀ : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ A₀, e ∈ G.edgeSet}
    (1 / 2 : ℝ) * μ.real E₀ ≤
      μ.real (E₀ ∩ {G : SimpleGraph V | ∑ u ∈ T, (G.degree u : ℝ) ≤ M}) := by
  dsimp only
  let μ := inhomogeneousRandomMeasure V p
  let E₀ : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ A₀, e ∈ G.edgeSet}
  let X : SimpleGraph V → ℝ := fun G ↦ ∑ u ∈ T, (G.degree u : ℝ)
  let E_good : Set (SimpleGraph V) := E₀ ∩ {G : SimpleGraph V | X G ≤ M}
  let E_bad : Set (SimpleGraph V) := E₀ ∩ {G : SimpleGraph V | M < X G}
  have hint_le : ∫ G in E₀, X G ∂μ ≤ μ.real E₀ * (M / 2) := by
    rw [show ∫ G in E₀, X G ∂μ = ∑ u ∈ T, ∫ G in E₀, (G.degree u : ℝ) ∂μ from
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite.integrableOn]
    calc ∑ u ∈ T, ∫ G in E₀, (G.degree u : ℝ) ∂μ
        ≤ ∑ u ∈ T, μ.real E₀ * ((A₀.card : ℝ) + expectedDegreeVec p u) :=
          Finset.sum_le_sum fun u _ ↦ setIntegral_degree_forcedEdges_le p hA₀ u
      _ ≤ ∑ _u ∈ T, μ.real E₀ * B :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hB u hu) measureReal_nonneg
      _ = μ.real E₀ * ((T.card : ℝ) * B) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ μ.real E₀ * (M / 2) := mul_le_mul_of_nonneg_left hTB measureReal_nonneg
  have hbad_le : M * μ.real E_bad ≤ μ.real E₀ * (M / 2) := by
    have hconst : M * μ.real E_bad = ∫ _G in E_bad, M ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hmono1 : ∫ _G in E_bad, M ∂μ ≤ ∫ G in E_bad, X G ∂μ :=
      setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
        (Set.toFinite E_bad).measurableSet fun G hG ↦ hG.2.le
    have hmono2 : ∫ G in E_bad, X G ∂μ ≤ ∫ G in E₀, X G ∂μ :=
      setIntegral_mono_set Integrable.of_finite.integrableOn
        (Eventually.of_forall fun G ↦ Finset.sum_nonneg fun u _ ↦ Nat.cast_nonneg _)
        (Eventually.of_forall fun _ h ↦ h.1)
    exact hconst.trans_le (hmono1.trans (hmono2.trans hint_le))
  have hbad_half : μ.real E_bad ≤ (1 / 2 : ℝ) * μ.real E₀ := by
    have h1 := mul_le_mul_of_nonneg_left hbad_le (inv_nonneg.mpr hM.le)
    rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] at h1
    refine h1.trans_eq ?_; field_simp [hM.ne']
  have hdisj : Disjoint E_good E_bad := Set.disjoint_left.mpr fun G h1 h2 ↦
    not_lt_of_ge (show X G ≤ M from h1.2) (show M < X G from h2.2)
  have hunion : E₀ = E_good ∪ E_bad := by
    ext G; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, E_good, E_bad]
    refine ⟨fun hG ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hX : X G ≤ M
    · exact Or.inl ⟨hG, hX⟩
    · exact Or.inr ⟨hG, lt_of_not_ge hX⟩
  have hmeas : μ.real E₀ = μ.real E_good + μ.real E_bad := by
    rw [hunion]; exact measureReal_union hdisj (Set.toFinite E_bad).measurableSet
  linarith

private lemma moorePenrose_ge_inv_of_deg_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) {M : ℝ} (hM : 0 < M)
    (hdu : (G.degree u : ℝ) ≤ M) (hdv : (G.degree v : ℝ) ≤ M) :
    M⁻¹ ≤ G.moorePenroseSymmAdj u v := by
  rw [SimpleGraph.moorePenroseSymmAdj_apply, ite_eq_left_iff.mpr fun h ↦ absurd huv h]
  have hpos_u : 0 < (G.degree u : ℝ) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩)
  have hpos_v : 0 < (G.degree v : ℝ) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩)
  have hsqrt_le : Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) ≤ M := by
    calc Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))
        ≤ Real.sqrt (M * M) := Real.sqrt_le_sqrt (mul_le_mul hdu hdv hpos_v.le hM.le)
      _ = M := Real.sqrt_mul_self hM.le
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hpos_u hpos_v)) hsqrt_le

end MarkovDegrees

/-! ### 3. Counterexample A (`theorem:underreaching_oversquashing`, `main.tex:639, 1838`) -/

section CounterexampleA

/-- Counterexample refuting the printed `O(⟨d⟩^{-r})` sub-boundary residual in
`theorem:underreaching_oversquashing` (`eq:underreachingoversquashing_residual`,
`main.tex:639, 1838`) at `r = 3, t = 1` on the sparse Erdős–Rényi ensemble
`V n = Fin (n + 4)`, `p n _ = log (n + 10) / (n + 3)`. Proves `IsSparseEnsemble`,
`⟨d_n⟩ → ∞`, the sharp lower bound `c * ⟨d_n⟩⁻² ≤ E[(Â_sym^3)_{i₀ j₀} | λ_{i₀ j₀} = 1]`,
and `¬ (E[(Â_sym^3)_{i₀ j₀} | λ_{i₀ j₀} = 1] =O[atTop] ⟨d_n⟩⁻³)`. -/
theorem subboundary_oversquashing_pow_r_counterexample :
    let V : ℕ → Type := fun n ↦ Fin (n + 4)
    let d : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 10)
    let p : ∀ n, Sym2 (V n) → unitInterval := fun n _ ↦
      Set.projIcc (0 : ℝ) 1 zero_le_one (d n / ((n : ℝ) + 3))
    let i₀ : ∀ n, V n := fun _ ↦ 0
    let j₀ : ∀ n, V n := fun _ ↦ ⟨1, by omega⟩
    IsSparseEnsemble V p ∧
      Tendsto (fun n ↦ expectedMeanDegree (p n)) atTop atTop ∧
      (∃ c > (0 : ℝ), ∀ᶠ n in atTop,
        c * (expectedMeanDegree (p n))⁻¹ ^ 2 ≤
          ∫ G, (G.moorePenroseSymmAdj ^ 3) (i₀ n) (j₀ n)
            ∂((inhomogeneousRandomMeasure (V n) (p n))[|
              {G : SimpleGraph (V n) | G.edist (i₀ n) (j₀ n) = (1 : ℕ∞)}])) ∧
      ¬ ((fun n ↦
          ∫ G, (G.moorePenroseSymmAdj ^ 3) (i₀ n) (j₀ n)
            ∂((inhomogeneousRandomMeasure (V n) (p n))[|
              {G : SimpleGraph (V n) | G.edist (i₀ n) (j₀ n) = (1 : ℕ∞)}])) =O[atTop]
          fun n ↦ (expectedMeanDegree (p n))⁻¹ ^ 3) := by
  dsimp only
  let V : ℕ → Type := fun n ↦ Fin (n + 4)
  let d : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 10)
  let q : ∀ n, unitInterval := fun n ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (d n / ((n : ℝ) + 3))
  let p : ∀ n, Sym2 (V n) → unitInterval := fun n _ ↦ q n
  let i₀ : ∀ n, V n := fun _ ↦ 0
  let j₀ : ∀ n, V n := fun _ ↦ ⟨1, by omega⟩
  have hq_val : ∀ n, (q n : ℝ) = d n / ((n : ℝ) + 3) := fun n ↦ by
    have hd_pos : 0 < d n := by linarith [two_lt_log_add_ten n]
    have hmem : d n / ((n : ℝ) + 3) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hd_pos.le (by positivity),
        (div_le_one (by positivity)).mpr (log_add_ten_lt_add_three n).le⟩
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  have hmean_eq : ∀ n, expectedMeanDegree (p n) = d n := fun n ↦ by
    rw [show p n = fun _ : Sym2 (V n) ↦ q n from rfl, expectedMeanDegree_const, Fintype.card_fin,
      hq_val n]
    push_cast
    rw [show ((n : ℝ) + 4) - 1 = (n : ℝ) + 3 by ring]
    exact mul_div_cancel₀ _ (by positivity)
  have hdeg_eq : ∀ n (u : V n), expectedDegreeVec (p n) u = d n := fun n u ↦ by
    rw [show p n = fun _ : Sym2 (V n) ↦ q n from rfl, expectedDegreeVec_const, Fintype.card_fin,
      hq_val n]
    push_cast
    rw [show ((n : ℝ) + 4) - 1 = (n : ℝ) + 3 by ring]
    exact mul_div_cancel₀ _ (by positivity)
  have hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop := by
    rw [show (fun n : ℕ ↦ (Fintype.card (V n) : ℝ)) = fun (n : ℕ) ↦ (n : ℝ) + 4 by
      funext n; rw [Fintype.card_fin]; push_cast; ring]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmean_o : (fun n ↦ ((Fintype.card (V n) : ℝ) - 1) * (q n : ℝ)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ) := by
    rw [show (fun n ↦ ((Fintype.card (V n) : ℝ) - 1) * (q n : ℝ)) = d by
      funext n; rw [← expectedMeanDegree_const (q n), hmean_eq n]]
    have hcomp := log_add_ten_pow_isLittleO 1 (by norm_num : (0 : ℝ) ≤ 3)
      (f := fun n : ℕ ↦ (Fintype.card (V n) : ℝ))
      (Eventually.of_forall fun (n : ℕ) ↦ by
        rw [Fintype.card_fin]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa only [pow_one] using hcomp
  have hsp : IsSparseEnsemble V p := isSparseEnsemble_of_const q hcard
    (Eventually.of_forall fun n ↦ by
      rw [hq_val n]; exact div_pos (by linarith [two_lt_log_add_ten n]) (by positivity))
    hmean_o
  have hmean_top : Tendsto (fun n ↦ expectedMeanDegree (p n)) atTop atTop := by
    rw [show (fun n ↦ expectedMeanDegree (p n)) = d from funext hmean_eq]
    exact tendsto_log_nat_add_ten
  have h_lb : ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
      c * (expectedMeanDegree (p n))⁻¹ ^ 2 ≤
        ∫ G, (G.moorePenroseSymmAdj ^ 3) (i₀ n) (j₀ n)
          ∂((inhomogeneousRandomMeasure (V n) (p n))[|
            {G : SimpleGraph (V n) | G.edist (i₀ n) (j₀ n) = (1 : ℕ∞)}]) := by
    refine ⟨(1 / 6912 : ℝ), by norm_num, Eventually.of_forall fun n ↦ ?_⟩
    classical
    let μ := inhomogeneousRandomMeasure (V n) (p n)
    let S₁ : Set (SimpleGraph (V n)) := {G : SimpleGraph (V n) | G.edist (i₀ n) (j₀ n) = (1 : ℕ∞)}
    have hij : i₀ n ≠ j₀ n := fun h ↦ by have := congrArg Fin.val h; simp [i₀, j₀] at this
    have hS₁_eq : S₁ = {G : SimpleGraph (V n) | s(i₀ n, j₀ n) ∈ G.edgeSet} := by
      ext G; simp only [Set.mem_ofPred_eq, S₁, SimpleGraph.edist_eq_one_iff_adj,
        SimpleGraph.mem_edgeSet]
    have hnd_ij : ¬ (s(i₀ n, j₀ n) : Sym2 (V n)).IsDiag := by
      simpa [Sym2.mk_isDiag_iff] using hij
    have hd_pos : 0 < d n := by linarith [two_lt_log_add_ten n]
    have hS₁_meas : μ.real S₁ = (q n : ℝ) := by
      rw [hS₁_eq, inhomogeneousRandomMeasure_real_edge_mem (p n) hnd_ij]
    have hS₁_pos : 0 < μ.real S₁ := by
      rw [hS₁_meas, hq_val n]; exact div_pos hd_pos (by positivity)
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def]
    let K := Finset.univ.filter (fun k : V n ↦ k ≠ i₀ n ∧ k ≠ j₀ n)
    have hterm_ge : ∀ k ∈ K,
        (1 / 2 : ℝ) * (q n : ℝ) ^ 2 * (12 * d n)⁻¹ ^ 3 ≤
          ∫ G in S₁, G.moorePenroseSymmAdj (i₀ n) k * G.moorePenroseSymmAdj k (i₀ n) *
            G.moorePenroseSymmAdj (i₀ n) (j₀ n) ∂μ := by
      intro k hk
      have hk_ne : k ≠ i₀ n ∧ k ≠ j₀ n := (Finset.mem_filter.mp hk).2
      let A₀ : Finset (Sym2 (V n)) := {s(i₀ n, j₀ n), s(i₀ n, k)}
      have hne_edges : s(i₀ n, j₀ n) ≠ s(i₀ n, k) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, hjk⟩ | ⟨hik, _⟩ <;> [exact hk_ne.2 hjk.symm;
          exact hk_ne.1 hik.symm]
      have hA₀_nd : ∀ e ∈ A₀, ¬ e.IsDiag := by
        intro e he; rcases Finset.mem_insert.mp he with rfl | he'
        · exact hnd_ij
        · rw [Finset.mem_singleton.mp he']; simpa [Sym2.mk_isDiag_iff] using hk_ne.1.symm
      let E₀ : Set (SimpleGraph (V n)) := {G : SimpleGraph (V n) | ∀ e ∈ A₀, e ∈ G.edgeSet}
      have hE₀_meas : μ.real E₀ = (q n : ℝ) ^ 2 := by
        rw [measureReal_forcedEdges (p n) hA₀_nd, Finset.prod_pair hne_edges, sq]
      let T : Finset (V n) := {i₀ n, j₀ n, k}
      have hmarkov := markov_forcedEdges_sum_degree_le (p n) hA₀_nd T
        (B := 2 * d n) (M := 12 * d n) (by positivity)
        (fun u _ ↦ by rw [Finset.card_pair hne_edges, hdeg_eq n u]; push_cast
                      linarith [two_lt_log_add_ten n])
        (by
          have hT3 : (T.card : ℝ) ≤ 3 := by
            exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              (Finset.card_insert_le _ _))
          calc (T.card : ℝ) * (2 * d n) ≤ 3 * (2 * d n) :=
                mul_le_mul_of_nonneg_right hT3 (by positivity)
            _ = (12 * d n) / 2 := by ring)
      dsimp only at hmarkov; rw [hE₀_meas] at hmarkov
      let E_good := E₀ ∩ {G : SimpleGraph (V n) | ∑ u ∈ T, (G.degree u : ℝ) ≤ 12 * d n}
      have hint_good :
          μ.real E_good * (12 * d n)⁻¹ ^ 3 ≤
            ∫ G in E_good, G.moorePenroseSymmAdj (i₀ n) k * G.moorePenroseSymmAdj k (i₀ n) *
              G.moorePenroseSymmAdj (i₀ n) (j₀ n) ∂μ := by
        rw [← smul_eq_mul, ← setIntegral_const]
        refine setIntegral_mono_on Integrable.of_finite.integrableOn
          Integrable.of_finite.integrableOn (Set.toFinite E_good).measurableSet fun G hG ↦ ?_
        have hadj_ij : G.Adj (i₀ n) (j₀ n) :=
          (SimpleGraph.mem_edgeSet (G := G)).mp (hG.1 s(i₀ n, j₀ n) (Finset.mem_insert_self _ _))
        have hadj_ik : G.Adj (i₀ n) k :=
          (SimpleGraph.mem_edgeSet (G := G)).mp
            (hG.1 s(i₀ n, k) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hsum_le : (G.degree (i₀ n) : ℝ) + (G.degree (j₀ n) : ℝ) + (G.degree k : ℝ) ≤
            12 * d n := by
          have h1 : i₀ n ∉ ({j₀ n, k} : Finset (V n)) := by simp [hij, hk_ne.1.symm]
          have h2 : j₀ n ∉ ({k} : Finset (V n)) := by simp [hk_ne.2.symm]
          have hT : ∑ u ∈ T, (G.degree u : ℝ) =
              (G.degree (i₀ n) : ℝ) + (G.degree (j₀ n) : ℝ) + (G.degree k : ℝ) := by
            dsimp [T]; rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
          linarith [show ∑ u ∈ T, (G.degree u : ℝ) ≤ 12 * d n from hG.2]
        have hnn : ∀ u : V n, (0 : ℝ) ≤ (G.degree u : ℝ) := fun u ↦ Nat.cast_nonneg _
        have h1 := moorePenrose_ge_inv_of_deg_le G hadj_ik (M := 12 * d n) (by positivity)
          (by linarith [hnn (j₀ n), hnn k]) (by linarith [hnn (i₀ n), hnn (j₀ n)])
        have h2 := moorePenrose_ge_inv_of_deg_le G hadj_ik.symm (M := 12 * d n) (by positivity)
          (by linarith [hnn (i₀ n), hnn (j₀ n)]) (by linarith [hnn (j₀ n), hnn k])
        have h3 := moorePenrose_ge_inv_of_deg_le G hadj_ij (M := 12 * d n) (by positivity)
          (by linarith [hnn (j₀ n), hnn k]) (by linarith [hnn (i₀ n), hnn k])
        have h12 := mul_le_mul h1 h2 (by positivity) (G.moorePenroseSymmAdj_nonneg _ _)
        exact (mul_le_mul h12 h3 (by positivity) (mul_nonneg (G.moorePenroseSymmAdj_nonneg _ _)
          (G.moorePenroseSymmAdj_nonneg _ _))).trans_eq' (by ring)
      have hint_mono :
          ∫ G in E_good, G.moorePenroseSymmAdj (i₀ n) k * G.moorePenroseSymmAdj k (i₀ n) *
              G.moorePenroseSymmAdj (i₀ n) (j₀ n) ∂μ ≤
            ∫ G in S₁, G.moorePenroseSymmAdj (i₀ n) k * G.moorePenroseSymmAdj k (i₀ n) *
              G.moorePenroseSymmAdj (i₀ n) (j₀ n) ∂μ :=
        setIntegral_mono_set Integrable.of_finite.integrableOn
          (Eventually.of_forall fun G ↦ mul_nonneg (mul_nonneg
            (G.moorePenroseSymmAdj_nonneg _ _) (G.moorePenroseSymmAdj_nonneg _ _))
            (G.moorePenroseSymmAdj_nonneg _ _))
          (Eventually.of_forall fun G hG ↦ by
            rw [hS₁_eq]; exact hG.1 s(i₀ n, j₀ n) (Finset.mem_insert_self _ _))
      exact (mul_le_mul_of_nonneg_right hmarkov (by positivity)).trans (hint_good.trans hint_mono)
    have hK_card : K.card = n + 2 := by
      have hK_eq : K = (Finset.univ.erase (i₀ n)).erase (j₀ n) := by
        ext k; simp [K, Finset.mem_erase, and_comm]
      rw [hK_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_ge :
        ((n + 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (q n : ℝ) ^ 2 * (12 * d n)⁻¹ ^ 3) ≤
          ∫ G in S₁, (G.moorePenroseSymmAdj ^ 3) (i₀ n) (j₀ n) ∂μ := by
      have h1 := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, hK_card, nsmul_eq_mul,
        ← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite.integrableOn] at h1
      refine h1.trans (setIntegral_mono_on Integrable.of_finite.integrableOn
        Integrable.of_finite.integrableOn (Set.toFinite S₁).measurableSet fun G _ ↦ ?_)
      have hstep1 : (G.moorePenroseSymmAdj * G.moorePenroseSymmAdj) (i₀ n) (i₀ n) *
          G.moorePenroseSymmAdj (i₀ n) (j₀ n) ≤ (G.moorePenroseSymmAdj ^ 3) (i₀ n) (j₀ n) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, Matrix.mul_apply]
        exact Finset.single_le_sum (f := fun b : V n ↦
            (G.moorePenroseSymmAdj * G.moorePenroseSymmAdj) (i₀ n) b *
              G.moorePenroseSymmAdj b (j₀ n))
          (fun b _ ↦ mul_nonneg (by
              rw [Matrix.mul_apply]
              exact Finset.sum_nonneg fun k _ ↦
                mul_nonneg (G.moorePenroseSymmAdj_nonneg (i₀ n) k)
                  (G.moorePenroseSymmAdj_nonneg k b))
            (G.moorePenroseSymmAdj_nonneg b (j₀ n)))
          (Finset.mem_univ (i₀ n))
      have hstep2 : ∑ k ∈ K, G.moorePenroseSymmAdj (i₀ n) k * G.moorePenroseSymmAdj k (i₀ n) *
            G.moorePenroseSymmAdj (i₀ n) (j₀ n) ≤
          (G.moorePenroseSymmAdj * G.moorePenroseSymmAdj) (i₀ n) (i₀ n) *
            G.moorePenroseSymmAdj (i₀ n) (j₀ n) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (mul_nonneg (G.moorePenroseSymmAdj_nonneg _ _)
            (G.moorePenroseSymmAdj_nonneg _ _)) (G.moorePenroseSymmAdj_nonneg _ _)
      exact hstep2.trans hstep1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hS₁_pos.le))
    rw [hS₁_meas, hmean_eq n, hq_val n]
    have hpow : (d n / ((n : ℝ) + 3))⁻¹ * (((n + 2 : ℕ) : ℝ) *
        ((1 / 2 : ℝ) * (d n / ((n : ℝ) + 3)) ^ 2 * (12 * d n)⁻¹ ^ 3)) =
        (1 / 2 : ℝ) * (((n : ℝ) + 2) / ((n : ℝ) + 3)) * ((12 : ℝ)⁻¹ ^ 3) * (d n)⁻¹ ^ 2 := by
      push_cast; rw [mul_inv, inv_pow, inv_pow, div_eq_mul_inv]
      field_simp [hd_pos.ne', (by positivity : (n : ℝ) + 3 ≠ 0)]
    have hratio : (1 / 2 : ℝ) ≤ ((n : ℝ) + 2) / ((n : ℝ) + 3) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hpow]
    calc (1 / 6912 : ℝ) * (d n)⁻¹ ^ 2
        = (1 / 2 : ℝ) * (1 / 2 : ℝ) * ((12 : ℝ)⁻¹ ^ 3) * (d n)⁻¹ ^ 2 := by norm_num
      _ ≤ (1 / 2 : ℝ) * (((n : ℝ) + 2) / ((n : ℝ) + 3)) * ((12 : ℝ)⁻¹ ^ 3) * (d n)⁻¹ ^ 2 := by
            gcongr
  obtain ⟨c, hc, hc_ev⟩ := h_lb
  exact ⟨hsp, hmean_top, ⟨c, hc, hc_ev⟩,
    not_isBigO_inv_pow_of_tendsto hc (by norm_num : 2 < 3) hmean_top hc_ev⟩

end CounterexampleA

/-! ### 4. Counterexample B (`eq:expected_l_homophily_approx`, `main.tex:660, 1326, 1989–1993,
  2016`) -/

section CounterexampleB

/-- Even-sized finite vertex type `Fin (2 * (n + 10))` for
`sparse_sbm_selfConn_two_counterexample`. -/
abbrev sparseSbmV (n : ℕ) : Type := Fin (2 * (n + 10))

/-- Balanced 2-class labeling on `sparseSbmV n`. -/
def sparseSbmY (n : ℕ) (i : sparseSbmV n) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩

/-- Logarithmic degree scale `log (n + 10)` for `sparse_sbm_selfConn_two_counterexample`. -/
noncomputable abbrev sparseSbmD (n : ℕ) : ℝ := Real.log ((n : ℝ) + 10)

/-- Balanced `k = 2, h = 1 / 2` planted-partition block matrix for
`sparse_sbm_selfConn_two_counterexample`. -/
noncomputable abbrev sparseSbmB (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  plantedPartitionB 2 (sparseSbmD n) (1 / 2)

theorem isSymm_sparseSbmB (n : ℕ) : (sparseSbmB n).IsSymm := by
  ext u v
  by_cases huv : u = v
  · subst huv; rfl
  · simp [sparseSbmB, plantedPartitionB_apply_ne, huv, Ne.symm]

/-- Induced `Sym2 (sparseSbmV n) → unitInterval` SBM edge probability for
`sparse_sbm_selfConn_two_counterexample`. -/
noncomputable abbrev sparseSbmProb (n : ℕ) : Sym2 (sparseSbmV n) → unitInterval :=
  sbmEdgeProb (sparseSbmB n) (isSymm_sparseSbmB n) (sparseSbmY n) (Fintype.card (sparseSbmV n))

/-- Counterexample refuting the printed `O(⟨d⟩^{-ℓ})` self-connectivity scaling in
`eq:expected_l_homophily_approx`, `theorem:sbm_higher_order_homophily`, and
`lemma:planted_partition_connectivity` (`main.tex:660, 1326, 1989–1993, 2016`) at `ℓ = 2` on a
balanced 2-community sparse planted-partition SBM (`k = 2`, `h = 1 / 2`, `d_n = log (n + 10)`).
Proves `IsSparseEnsemble sparseSbmV sparseSbmProb`, `⟨d_n⟩ → ∞`, `⟨d_n⟩^4 = o(|V n|)`, the sharp
lower bound `c * ⟨d_n⟩⁻¹ ≤ E[higherOrderSelfConn G.moorePenroseSymmAdj 2]`, and
`¬ (E[higherOrderSelfConn G.moorePenroseSymmAdj 2] =O[atTop] ⟨d_n⟩⁻²)`. -/
theorem sparse_sbm_selfConn_two_counterexample :
    IsSparseEnsemble sparseSbmV sparseSbmProb ∧
      Tendsto (fun n ↦ expectedMeanDegree (sparseSbmProb n)) atTop atTop ∧
      ((fun n ↦ (expectedMeanDegree (sparseSbmProb n)) ^ 4) =o[atTop]
        fun n ↦ (Fintype.card (sparseSbmV n) : ℝ)) ∧
      (∃ c > (0 : ℝ), ∀ᶠ n in atTop,
        c * (expectedMeanDegree (sparseSbmProb n))⁻¹ ≤
          ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj 2
            ∂(inhomogeneousRandomMeasure (sparseSbmV n) (sparseSbmProb n))) ∧
      ¬ ((fun n ↦
          ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj 2
            ∂(inhomogeneousRandomMeasure (sparseSbmV n) (sparseSbmProb n))) =O[atTop]
          fun n ↦ (expectedMeanDegree (sparseSbmProb n))⁻¹ ^ 2) := by
  let V := sparseSbmV
  let y := sparseSbmY
  let d := sparseSbmD
  let B := sparseSbmB
  let hB := isSymm_sparseSbmB
  let p := sparseSbmProb
  let q : ∀ n, unitInterval :=
    fun n ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (d n / (Fintype.card (V n) : ℝ))
  have hB_const : ∀ n (u v : Fin 2), B n u v = d n := fun n u v ↦ by
    dsimp [B, sparseSbmB]; by_cases huv : u = v
    · subst huv; rw [plantedPartitionB_apply_eq]; ring
    · rw [plantedPartitionB_apply_ne _ _ huv]; ring
  have hp_const : ∀ n, p n = fun _ : Sym2 (V n) ↦ q n := fun n ↦ by
    funext e; induction e using Sym2.ind with | _ a b =>
      simp only [p, q, sbmEdgeProb_apply]
      rw [show sparseSbmB n (sparseSbmY n a) (sparseSbmY n b) = d n from hB_const n _ _,
        show Fintype.card (V n) = 2 * (n + 10) from Fintype.card_fin _]
  have hq_val : ∀ n, (q n : ℝ) = d n / (2 * ((n : ℝ) + 10)) := fun n ↦ by
    have hd_pos : 0 < d n := by linarith [two_lt_log_add_ten n]
    have hd_lt : d n < 2 * ((n : ℝ) + 10) := by
      linarith [log_add_ten_lt_add_three n, Nat.cast_nonneg (α := ℝ) n]
    have hmem : d n / (Fintype.card (V n) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Fintype.card_fin]; push_cast
      exact ⟨div_nonneg hd_pos.le (by positivity), (div_le_one (by positivity)).mpr hd_lt.le⟩
    simpa [q, V, Fintype.card_fin] using congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  have hmean_eq : ∀ n, expectedMeanDegree (p n) =
      ((2 * (n + 10) - 1 : ℕ) : ℝ) * (d n / (2 * ((n : ℝ) + 10))) := fun n ↦ by
    rw [hp_const n, expectedMeanDegree_const, Fintype.card_fin, hq_val n]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdeg_eq : ∀ n (u : V n), expectedDegreeVec (p n) u = expectedMeanDegree (p n) := fun n u ↦ by
    rw [hp_const n, expectedDegreeVec_const, expectedMeanDegree_const]
  have hmean_cmp : ∀ n, (1 / 2 : ℝ) * d n ≤ expectedMeanDegree (p n) ∧
      expectedMeanDegree (p n) ≤ d n := fun n ↦ by
    rw [hmean_eq n, Nat.cast_sub (by omega), Nat.cast_one]
    have hd_pos : 0 < d n := by linarith [two_lt_log_add_ten n]
    have hden_pos : (0 : ℝ) < 2 * ((n : ℝ) + 10) := by positivity
    push_cast
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    constructor
    · calc (1 / 2 : ℝ) * d n
          = ((1 / 2 : ℝ) * (2 * ((n : ℝ) + 10))) * (d n / (2 * ((n : ℝ) + 10))) := by
            field_simp [hden_pos.ne']
        _ ≤ (2 * ((n : ℝ) + 10) - 1) * (d n / (2 * ((n : ℝ) + 10))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hd_pos.le hden_pos.le)
    · calc (2 * ((n : ℝ) + 10) - 1) * (d n / (2 * ((n : ℝ) + 10)))
          ≤ (2 * ((n : ℝ) + 10)) * (d n / (2 * ((n : ℝ) + 10))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hd_pos.le hden_pos.le)
        _ = d n := mul_div_cancel₀ _ hden_pos.ne'
  have hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop := by
    rw [show (fun n : ℕ ↦ (Fintype.card (V n) : ℝ)) = fun (n : ℕ) ↦ 2 * ((n : ℝ) + 10) by
      funext n; rw [Fintype.card_fin]; push_cast; ring]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
  have hdeg4_o : (fun n ↦ (expectedMeanDegree (p n)) ^ 4) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ) := by
    have hpow_o := log_add_ten_pow_isLittleO 4 (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun n : ℕ ↦ (Fintype.card (V n) : ℝ))
      (Eventually.of_forall fun (n : ℕ) ↦ by
        rw [Fintype.card_fin]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun n ↦ ?_)) hpow_o
    have hm_nn : 0 ≤ expectedMeanDegree (p n) :=
      (mul_nonneg (by norm_num) (by linarith [two_lt_log_add_ten n])).trans (hmean_cmp n).1
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg hm_nn 4),
      Real.norm_of_nonneg (pow_nonneg (by linarith [two_lt_log_add_ten n]) 4)]
    exact pow_le_pow_left₀ hm_nn (hmean_cmp n).2 4
  have hmean_o : (fun n ↦ ((Fintype.card (V n) : ℝ) - 1) * (q n : ℝ)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ) := by
    rw [show (fun n ↦ ((Fintype.card (V n) : ℝ) - 1) * (q n : ℝ)) =
        fun n ↦ expectedMeanDegree (p n) by
      funext n; rw [← expectedMeanDegree_const (q n), ← hp_const n]]
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun n ↦ ?_)) hdeg4_o
    have hm1 : 1 ≤ expectedMeanDegree (p n) := by linarith [two_lt_log_add_ten n, (hmean_cmp n).1]
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    conv_lhs => rw [← pow_one (expectedMeanDegree (p n))]
    exact pow_le_pow_right₀ hm1 (by norm_num)
  have hsp : IsSparseEnsemble V p := by
    rw [show p = fun n _ ↦ q n from funext hp_const]
    exact isSparseEnsemble_of_const q hcard
      (Eventually.of_forall fun n ↦ by
        rw [hq_val n]; exact div_pos (by linarith [two_lt_log_add_ten n]) (by positivity))
      hmean_o
  have hmean_top : Tendsto (fun n ↦ expectedMeanDegree (p n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hmean_cmp n).1)
      (tendsto_log_nat_add_ten.const_mul_atTop (by norm_num))
  have h_lb : ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
      c * (expectedMeanDegree (p n))⁻¹ ≤
        ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj 2
          ∂(inhomogeneousRandomMeasure (V n) (p n)) := by
    refine ⟨(1 / 512 : ℝ), by norm_num, Eventually.of_forall fun n ↦ ?_⟩
    classical
    let μ := inhomogeneousRandomMeasure (V n) (p n)
    have hd_pos : 0 < d n := by linarith [two_lt_log_add_ten n]
    have hm_pos : 0 < expectedMeanDegree (p n) :=
      lt_of_lt_of_le (by linarith [two_lt_log_add_ten n]) (hmean_cmp n).1
    have hdiag_lb : ∀ i : V n,
        (1 / 512 : ℝ) * (expectedMeanDegree (p n))⁻¹ ≤
          ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂μ := fun i ↦ by
      have hterm_ge : ∀ k ∈ Finset.univ.erase i,
          (1 / 2 : ℝ) * (q n : ℝ) * (8 * d n)⁻¹ ^ 2 ≤
            ∫ G, G.moorePenroseSymmAdj i k * G.moorePenroseSymmAdj k i ∂μ := by
        intro k hk
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        have hnd : ¬ (s(i, k) : Sym2 (V n)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hki.symm
        let A₀ : Finset (Sym2 (V n)) := {s(i, k)}
        have hA₀_nd : ∀ e ∈ A₀, ¬ e.IsDiag := fun e he ↦ (Finset.mem_singleton.mp he) ▸ hnd
        let T : Finset (V n) := {i, k}
        have hmarkov := markov_forcedEdges_sum_degree_le (p n) hA₀_nd T
          (B := 2 * d n) (M := 8 * d n) (by positivity)
          (fun u _ ↦ by
            rw [Finset.card_singleton, hdeg_eq n u]; push_cast
            linarith [(hmean_cmp n).2, two_lt_log_add_ten n])
          (by
            have hT2 : (T.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_insert_le _ _
            calc (T.card : ℝ) * (2 * d n) ≤ 2 * (2 * d n) :=
                  mul_le_mul_of_nonneg_right hT2 (by positivity)
              _ = (8 * d n) / 2 := by ring)
        dsimp only at hmarkov
        let E₀ : Set (SimpleGraph (V n)) := {G : SimpleGraph (V n) | ∀ e ∈ A₀, e ∈ G.edgeSet}
        have hE₀_meas : μ.real E₀ = (q n : ℝ) := by
          rw [measureReal_forcedEdges (p n) hA₀_nd, Finset.prod_singleton, hp_const n]
        rw [hE₀_meas] at hmarkov
        let E_good := E₀ ∩ {G : SimpleGraph (V n) | ∑ u ∈ T, (G.degree u : ℝ) ≤ 8 * d n}
        have hint_good :
            μ.real E_good * (8 * d n)⁻¹ ^ 2 ≤
              ∫ G in E_good, G.moorePenroseSymmAdj i k * G.moorePenroseSymmAdj k i ∂μ := by
          rw [← smul_eq_mul, ← setIntegral_const]
          refine setIntegral_mono_on Integrable.of_finite.integrableOn
            Integrable.of_finite.integrableOn (Set.toFinite E_good).measurableSet fun G hG ↦ ?_
          have hadj_ik : G.Adj i k :=
            (SimpleGraph.mem_edgeSet (G := G)).mp (hG.1 s(i, k) (Finset.mem_singleton_self _))
          have hT_sum : (G.degree i : ℝ) + (G.degree k : ℝ) ≤ 8 * d n := by
            have h1 : i ∉ ({k} : Finset (V n)) := by simp [hki.symm]
            have hsum : ∑ u ∈ T, (G.degree u : ℝ) = (G.degree i : ℝ) + (G.degree k : ℝ) := by
              dsimp [T]; rw [Finset.sum_insert h1, Finset.sum_singleton]
            linarith [show ∑ u ∈ T, (G.degree u : ℝ) ≤ 8 * d n from hG.2]
          have h1 := moorePenrose_ge_inv_of_deg_le G hadj_ik (M := 8 * d n) (by positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) (G.degree k)])
            (by linarith [Nat.cast_nonneg (α := ℝ) (G.degree i)])
          have h2 := moorePenrose_ge_inv_of_deg_le G hadj_ik.symm (M := 8 * d n) (by positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) (G.degree i)])
            (by linarith [Nat.cast_nonneg (α := ℝ) (G.degree k)])
          rw [sq]
          exact mul_le_mul h1 h2 (by positivity) (G.moorePenroseSymmAdj_nonneg i k)
        have hint_univ :
            ∫ G in E_good, G.moorePenroseSymmAdj i k * G.moorePenroseSymmAdj k i ∂μ ≤
              ∫ G, G.moorePenroseSymmAdj i k * G.moorePenroseSymmAdj k i ∂μ := by
          conv_rhs => rw [← setIntegral_univ]
          exact setIntegral_mono_set Integrable.of_finite.integrableOn
            (Eventually.of_forall fun G : SimpleGraph (V n) ↦
              mul_nonneg (G.moorePenroseSymmAdj_nonneg i k) (G.moorePenroseSymmAdj_nonneg k i))
            (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
        exact (mul_le_mul_of_nonneg_right hmarkov (by positivity)).trans
          (hint_good.trans hint_univ)
      have hsum_ge :
          ((2 * (n + 10) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (q n : ℝ) * (8 * d n)⁻¹ ^ 2) ≤
            ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂μ := by
        have h1 := Finset.sum_le_sum hterm_ge
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          at h1
        refine h1.trans (integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_)
        rw [sq, Matrix.mul_apply]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
          mul_nonneg (G.moorePenroseSymmAdj_nonneg i k) (G.moorePenroseSymmAdj_nonneg k i)
      refine le_trans ?_ hsum_ge
      rw [hq_val n]
      have hfactor : ((2 * (n + 10) - 1 : ℕ) : ℝ) *
            ((1 / 2 : ℝ) * (d n / (2 * ((n : ℝ) + 10))) * (8 * d n)⁻¹ ^ 2) =
          (1 / 128 : ℝ) * expectedMeanDegree (p n) * (d n)⁻¹ ^ 2 := by
        rw [hmean_eq n, mul_inv, inv_pow]
        field_simp [hd_pos.ne']
        ring
      rw [hfactor]
      have hd_inv : (1 / 2 : ℝ) * (expectedMeanDegree (p n))⁻¹ ≤ (d n)⁻¹ := by
        have h1 := inv_anti₀ hd_pos (by linarith [(hmean_cmp n).1] : d n ≤
          2 * expectedMeanDegree (p n))
        refine h1.trans_eq' ?_; rw [mul_inv]; ring
      have hsq_inv : (1 / 4 : ℝ) * (expectedMeanDegree (p n))⁻¹ ^ 2 ≤ (d n)⁻¹ ^ 2 := by
        exact (pow_le_pow_left₀ (by positivity) hd_inv 2).trans_eq' (by ring)
      calc (1 / 512 : ℝ) * (expectedMeanDegree (p n))⁻¹
          = (1 / 128 : ℝ) * expectedMeanDegree (p n) *
              ((1 / 4 : ℝ) * (expectedMeanDegree (p n))⁻¹ ^ 2) := by
            field_simp [hm_pos.ne']; ring
        _ ≤ (1 / 128 : ℝ) * expectedMeanDegree (p n) * (d n)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_inv (by positivity)
    have hself_eq :
        ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj 2 ∂μ =
          (Fintype.card (V n) : ℝ)⁻¹ * ∑ i : V n, ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂μ := by
      have hfn : (fun G : SimpleGraph (V n) ↦ higherOrderSelfConn G.moorePenroseSymmAdj 2) =
          fun G ↦ (Fintype.card (V n) : ℝ)⁻¹ * ∑ i : V n, (G.moorePenroseSymmAdj ^ 2) i i := by
        funext G; rw [higherOrderSelfConn_def, selfConnectivity_def]
      rw [hfn, integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    rw [hself_eq]
    have hsum :
        (Fintype.card (V n) : ℝ) * ((1 / 512 : ℝ) * (expectedMeanDegree (p n))⁻¹) ≤
          ∑ i : V n, ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂μ := by
      calc (Fintype.card (V n) : ℝ) * ((1 / 512 : ℝ) * (expectedMeanDegree (p n))⁻¹)
          = ∑ _i : V n, ((1 / 512 : ℝ) * (expectedMeanDegree (p n))⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ i : V n, ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂μ :=
          Finset.sum_le_sum fun i _ ↦ hdiag_lb i
    have hmul := mul_le_mul_of_nonneg_left hsum
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (V n))))
    have hn_ne : (Fintype.card (V n) : ℝ) ≠ 0 := by rw [Fintype.card_fin]; positivity
    rwa [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul] at hmul
  obtain ⟨c, hc, hc_ev⟩ := h_lb
  exact ⟨hsp, hmean_top, hdeg4_o, ⟨c, hc, hc_ev⟩,
    not_isBigO_inv_pow_of_tendsto hc (by norm_num : 1 < 2) hmean_top
      (hc_ev.mono fun n hn ↦ by simpa only [pow_one] using hn)⟩

end CounterexampleB

end Papers.arxiv_2508_17822
