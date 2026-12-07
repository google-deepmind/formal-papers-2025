module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Papers.arxiv_2502_08604.SobolevBridges
public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev

import Papers.arxiv_2502_08604.ScatteringConditions
import Papers.arxiv_2502_08604.SobolevScattering
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isolated Pole Decay and Bijection Corollary in $\dot{H}^{1/2}$ (Appendix C)

Formalization under standard Lean axioms of the first half of Appendix C ("Convergence in Sobolev
norm implies convergence in coefficients") of Gaspard Ohlmann, "Scattering of Rational Solutions to
the Half-Wave Maps Equation" (`arXiv:2502.08604`):
1. Algebraic difference, `ratSolPerturbLp` reduction, and translation-invariance helpers for
   `ratSolNegLp` in $\dot{H}^{1/2}(\mathbb{R})$.
2. Isolated-pole decay lemma (`lemma_isolated`, repaired with an upper bound on
   $\mathrm{Im}(z_{p, i_0})$), proved cleanly on the Fourier side via Plancherel, compact
   interval integration on $(-\infty, 0)$, and Vandermonde linear independence.
3. Bijection and residue matching corollary (`corollary_bij`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open MeasureTheory Filter Topology Finset FourierTransform
open scoped ComplexConjugate ENNReal

/-! ### 1. Difference, Real-Conjugate Reduction, and Shift Invariance -/

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (u : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ u, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ u, f i t) atTop (𝓝 (∑ i ∈ u, a i)) := by
  classical induction u using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x u hx ih =>
    simp only [sum_insert hx]
    exact (hf x (mem_insert_self x u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_sum_finset {ι X M : Type*} [AddCommMonoid M] [TopologicalSpace X]
    [TopologicalSpace M] [ContinuousAdd M] (u : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ u, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ u, f i x) := by
  classical induction u using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert x u hx ih =>
    simp only [sum_insert hx]
    exact (hf x (mem_insert_self x u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_finset {ι M : Type*} [NormedAddCommGroup M]
    (u : Finset ι) {f : ι → ℝ → M} {a b : ℝ}
    (hf : ∀ i ∈ u, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun ξ ↦ ∑ i ∈ u, f i ξ) volume a b := by
  classical induction u using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert x u hx ih =>
    simp only [sum_insert hx]
    exact (hf x (mem_insert_self x u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (u : Finset ι) {f : ι → ℝ → M} {a b : ℝ}
    (hf : ∀ i ∈ u, IntervalIntegrable (f i) volume a b) :
    ∫ ξ in a..b, ∑ i ∈ u, f i ξ = ∑ i ∈ u, ∫ ξ in a..b, f i ξ := by
  classical induction u using Finset.induction_on with
  | empty => simp
  | insert x u hx ih =>
    simp only [sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (mem_insert_self x u))
      (intervalIntegrable_sum_finset u fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ r, f (σ r) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hinf : (Set.ofPred (fun n ↦ f n = a)).Infinite := Set.infinite_coe_iff.mp ha
  exact ⟨a, Nat.nth (fun n ↦ f n = a), Nat.nth_strictMono hinf, Nat.nth_mem_of_infinite hinf⟩

private lemma ratSolNegLp_congr {N : ℕ} {s₁ s₂ : Fin N → Fin 3 → ℂ} {x₁ x₂ : Fin N → ℂ}
    {hx₁ : ∀ j, 0 < (x₁ j).im} {hx₂ : ∀ j, 0 < (x₂ j).im} (hs : s₁ = s₂) (hx : x₁ = x₂) :
    ratSolNegLp s₁ x₁ hx₁ = ratSolNegLp s₂ x₂ hx₂ := by subst hs hx; rfl

private def offDiagSep {N : ℕ} {α : Type*} [PseudoMetricSpace α] (f : Fin N → α) : ℝ :=
  if h : (univ : Finset (Fin N)).offDiag.Nonempty then
    univ.offDiag.inf' h (fun p ↦ dist (f p.1) (f p.2)) else 1

private lemma offDiagSep_pos {N : ℕ} {α : Type*} [MetricSpace α] {f : Fin N → α}
    (hf : Function.Injective f) : 0 < offDiagSep f := by
  dsimp only [offDiagSep]; split_ifs with h
  · exact (lt_inf'_iff h).mpr fun p hp ↦ dist_pos.mpr fun heq ↦ (mem_offDiag.mp hp).2.2 (hf heq)
  · exact one_pos

private lemma offDiagSep_le {N : ℕ} {α : Type*} [PseudoMetricSpace α] (f : Fin N → α)
    {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) : offDiagSep f ≤ dist (f j₁) (f j₂) := by
  have hmem : (j₁, j₂) ∈ (univ : Finset (Fin N)).offDiag :=
    mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hne⟩
  dsimp only [offDiagSep]; split_ifs with h
  · exact inf'_le (f := fun p : Fin N × Fin N ↦ dist (f p.1) (f p.2)) hmem
  · exact (h ⟨(j₁, j₂), hmem⟩).elim

theorem spanLp_neg (v : Fin 3 → ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    spanLp (-v) f = -spanLp v f := Lp.ext <| by
  rw [spanLp_def, spanLp_def]
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 (-v))).coeFn_compLp f,
    Lp.coeFn_neg ((ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v)).compLp f),
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v)).coeFn_compLp f] with u h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.toSpanSingleton_apply, WithLp.toLp_neg, smul_neg]

theorem spanLp_add (u v : Fin 3 → ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    spanLp (u + v) f = spanLp u f + spanLp v f := Lp.ext <| by
  rw [spanLp_def, spanLp_def, spanLp_def]
  filter_upwards
    [Lp.coeFn_add ((ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 u)).compLp f)
      ((ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v)).compLp f),
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 (u + v))).coeFn_compLp f,
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 u)).coeFn_compLp f,
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v)).coeFn_compLp f] with ξ hadd h1 h2 h3
  rw [hadd, Pi.add_apply, h1, h2, h3, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
    WithLp.toLp_add, smul_add]

theorem append_im_pos {N M : ℕ} {x₁ : Fin N → ℂ} {x₂ : Fin M → ℂ}
    (hx₁ : ∀ j, 0 < (x₁ j).im) (hx₂ : ∀ j, 0 < (x₂ j).im) (j : Fin (N + M)) :
    0 < (Fin.append x₁ x₂ j).im :=
  Fin.addCases (motive := fun j ↦ 0 < (Fin.append x₁ x₂ j).im)
    (fun i ↦ by simpa [Fin.append_left] using hx₁ i)
    (fun i ↦ by simpa [Fin.append_right] using hx₂ i) j

theorem ratSolNegLp_sub_eq_append {N M : ℕ} (s₁ : Fin N → Fin 3 → ℂ) (x₁ : Fin N → ℂ)
    (hx₁ : ∀ j, 0 < (x₁ j).im) (s₂ : Fin M → Fin 3 → ℂ) (x₂ : Fin M → ℂ)
    (hx₂ : ∀ j, 0 < (x₂ j).im) :
    ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂ =
      ratSolNegLp (Fin.append s₁ (fun j ↦ -s₂ j)) (Fin.append x₁ x₂)
        (append_im_pos hx₁ hx₂) := by
  rw [ratSolNegLp_def, ratSolNegLp_def, ratSolNegLp_def, Fin.sum_univ_add, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun j _ ↦ by simp only [Fin.append_left]
  · exact sum_congr rfl fun j _ ↦ by simp only [Fin.append_right, spanLp_neg]

theorem ratSolNegLp_comp_equiv {N : ℕ} (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin 3 → ℂ)
    (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    ratSolNegLp (s ∘ σ) (x ∘ σ) (fun j ↦ hx (σ j)) = ratSolNegLp s x hx := by
  rw [ratSolNegLp_def, ratSolNegLp_def]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private lemma ratSolNegLp_sub_same_poles {N : ℕ} (c₁ c₂ : Fin N → Fin 3 → ℂ)
    (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    ratSolNegLp c₁ x hx - ratSolNegLp c₂ x hx = ratSolNegLp (fun k ↦ c₁ k - c₂ k) x hx := by
  rw [ratSolNegLp_def, ratSolNegLp_def, ratSolNegLp_def, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ by rw [sub_eq_add_neg, sub_eq_add_neg, spanLp_add, spanLp_neg]

private lemma conjVecCLM_compLp_sub (f g : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) :
    conjVecCLM.compLp f - conjVecCLM.compLp g = conjVecCLM.compLp (f - g) := Lp.ext <| by
  filter_upwards [Lp.coeFn_sub (conjVecCLM.compLp f) (conjVecCLM.compLp g),
    conjVecCLM.coeFn_compLp f, conjVecCLM.coeFn_compLp g,
    conjVecCLM.coeFn_compLp (f - g), Lp.coeFn_sub f g] with u hsub hf hg hfg hfg0
  rw [hsub, Pi.sub_apply, hf, hg, hfg, hfg0, Pi.sub_apply, map_sub]

theorem ratSolPerturbLp_sub_eq_append {N M : ℕ} (s₁ : Fin N → Fin 3 → ℂ) (x₁ : Fin N → ℂ)
    (hx₁ : ∀ j, 0 < (x₁ j).im) (s₂ : Fin M → Fin 3 → ℂ) (x₂ : Fin M → ℂ)
    (hx₂ : ∀ j, 0 < (x₂ j).im) :
    ratSolPerturbLp s₁ x₁ hx₁ - ratSolPerturbLp s₂ x₂ hx₂ =
      ratSolPerturbLp (Fin.append s₁ (fun j ↦ -s₂ j)) (Fin.append x₁ x₂)
        (append_im_pos hx₁ hx₂) := by
  rw [ratSolPerturbLp_eq_add_conjVecL2, ratSolPerturbLp_eq_add_conjVecL2,
    ratSolPerturbLp_eq_add_conjVecL2, ← ratSolNegLp_sub_eq_append s₁ x₁ hx₁ s₂ x₂ hx₂,
    add_sub_add_comm, conjVecCLM_compLp_sub]

theorem homSobolevNorm_ratSolPerturb_sub_sq {N M : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (s₁ : Fin N → Fin 3 → ℂ) (x₁ : Fin N → ℂ) (hx₁ : ∀ j, 0 < (x₁ j).im)
    (s₂ : Fin M → Fin 3 → ℂ) (x₂ : Fin M → ℂ) (hx₂ : ∀ j, 0 < (x₂ j).im) :
    MeasureTheory.Lp.homSobolevNorm r
        (ratSolPerturbLp s₁ x₁ hx₁ - ratSolPerturbLp s₂ x₂ hx₂) ^ 2 =
      2 * MeasureTheory.Lp.homSobolevNorm r
        (ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂) ^ 2 := by
  rw [ratSolPerturbLp_sub_eq_append, ratSolNegLp_sub_eq_append]
  exact homSobolevNorm_ratSolPerturb_sq hr _ _ _

theorem homSobolevNorm_ratSolPerturb_sub_half_sq {N M : ℕ}
    (s₁ : Fin N → Fin 3 → ℂ) (x₁ : Fin N → ℂ) (hx₁ : ∀ j, 0 < (x₁ j).im)
    (s₂ : Fin M → Fin 3 → ℂ) (x₂ : Fin M → ℂ) (hx₂ : ∀ j, 0 < (x₂ j).im) :
    MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp s₁ x₁ hx₁ - ratSolPerturbLp s₂ x₂ hx₂) ^ 2 =
      2 * MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp s₁ x₁ hx₁ - ratSolNegLp s₂ x₂ hx₂) ^ 2 :=
  homSobolevNorm_ratSolPerturb_sub_sq (by norm_num) s₁ x₁ hx₁ s₂ x₂ hx₂

theorem homSobolevNorm_ratSolNeg_half_shift {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) (a : ℝ) :
    MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp s (fun j ↦ x j - (a : ℂ)) (fun j ↦ by simpa using hx j)) =
      MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp s x hx) := by
  have hsq : MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp s (fun j ↦ x j - (a : ℂ)) (fun j ↦ by simpa using hx j)) ^ 2 =
      MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp s x hx) ^ 2 := by
    rw [homSobolevNorm_ratSolNeg_half_sq, homSobolevNorm_ratSolNeg_half_sq]
    congr 1; refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    simp [map_sub, Complex.conj_ofReal]
  nlinarith [MeasureTheory.Lp.homSobolevNorm_nonneg (1 / 2)
    (ratSolNegLp s (fun j ↦ x j - (a : ℂ)) (fun j ↦ by simpa using hx j)),
    MeasureTheory.Lp.homSobolevNorm_nonneg (1 / 2) (ratSolNegLp s x hx)]

theorem homSobolevNorm_ratSolNeg_half_shift_sub {N M : ℕ}
    (s₁ : Fin N → Fin 3 → ℂ) (x₁ : Fin N → ℂ) (hx₁ : ∀ j, 0 < (x₁ j).im)
    (s₂ : Fin M → Fin 3 → ℂ) (x₂ : Fin M → ℂ) (hx₂ : ∀ j, 0 < (x₂ j).im) (a : ℝ) :
    MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp s₁ x₁ hx₁ -
          ratSolNegLp s₂ (fun j ↦ x₂ j + (a : ℂ)) (fun j ↦ by simpa using hx₂ j)) =
      MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp s₁ (fun j ↦ x₁ j - (a : ℂ)) (fun j ↦ by simpa using hx₁ j) -
          ratSolNegLp s₂ x₂ hx₂) := by
  rw [ratSolNegLp_sub_eq_append, ratSolNegLp_sub_eq_append,
    ← homSobolevNorm_ratSolNeg_half_shift _ _ _ a]
  congr 1; refine ratSolNegLp_congr rfl (funext fun m ↦ ?_)
  refine Fin.addCases (motive := fun m ↦
    Fin.append x₁ (fun j ↦ x₂ j + (a : ℂ)) m - (a : ℂ) =
      Fin.append (fun j ↦ x₁ j - (a : ℂ)) x₂ m) ?_ ?_ m
  · intro j; rw [Fin.append_left, Fin.append_left]
  · intro j; rw [Fin.append_right, Fin.append_right]; ring

/-! ### 2. Isolated Pole Decay Lemma (`lemma_isolated`, Appendix C Lemma `isolated`) -/

private lemma exists_subseq_bounded_or_tendsto_norm (u : ℕ → ℂ) :
    (∃ (φ : ℕ → ℕ) (w : ℂ), StrictMono φ ∧ Tendsto (fun r ↦ u (φ r)) atTop (𝓝 w)) ∨
      Tendsto (fun n ↦ ‖u n‖) atTop atTop := by
  by_cases hbd : ∃ R : ℝ, ∀ N : ℕ, ∃ n ≥ N, ‖u n‖ ≤ R
  · left; rcases hbd with ⟨R, hR⟩
    have hR' : ∀ N : ℕ, ∃ n ≥ N, ‖u n‖ ≤ max R 0 := fun N ↦
      let ⟨n, hn, hle⟩ := hR N; ⟨n, hn, hle.trans (le_max_left R 0)⟩
    choose next hnext_ge hnext_le using hR'
    let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hnext_ge (ψ k + 1))
    have hψ_mem : ∀ k : ℕ, u (ψ k) ∈ Metric.closedBall (0 : ℂ) (max R 0) := fun k ↦ by
      induction k with
      | zero => simpa [ψ, dist_zero_right] using hnext_le 0
      | succ k _ => simpa [ψ, dist_zero_right] using hnext_le (ψ k + 1)
    obtain ⟨w, -, σ, hσ, hσ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) (max R 0)).tendsto_subseq hψ_mem
    exact ⟨ψ ∘ σ, w, hψ_strict.comp hσ, hσ_lim⟩
  · right; push Not at hbd
    exact Filter.tendsto_atTop_atTop.mpr fun R ↦
      let ⟨N, hN⟩ := hbd R; ⟨N, fun n hn ↦ (hN n hn).le⟩

private lemma exists_subseq_partition {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u : ℕ → ι → ℂ) :
    ∃ (φ : ℕ → ℕ) (B : Finset ι) (zInf : ι → ℂ),
      StrictMono φ ∧ B ⊆ S ∧
      (∀ m ∈ B, Tendsto (fun r ↦ u (φ r) m) atTop (𝓝 (zInf m))) ∧
      (∀ m ∈ S \ B, Tendsto (fun r ↦ ‖u (φ r) m‖) atTop atTop) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id, ∅, fun _ ↦ 0, strictMono_id, Subset.rfl, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨φ₁, B₁, zInf₁, hφ₁, hB₁S, hconv₁, hdiv₁⟩ := ih
    rcases exists_subseq_bounded_or_tendsto_norm (fun r ↦ u (φ₁ r) a) with
      ⟨φ₂, w, hφ₂, hw⟩ | hdiv_a
    · refine ⟨φ₁ ∘ φ₂, insert a B₁, Function.update zInf₁ a w, hφ₁.comp hφ₂,
        insert_subset_insert a hB₁S, ?_, ?_⟩
      · intro m hm; rcases mem_insert.mp hm with rfl | hmB
        · simpa using hw
        · have hne : m ≠ a := fun heq ↦ ha (heq ▸ hB₁S hmB)
          simpa only [Function.update_of_ne hne, Function.comp_def] using
            (hconv₁ m hmB).comp hφ₂.tendsto_atTop
      · intro m hm; rw [Finset.mem_sdiff] at hm
        rcases mem_insert.mp hm.1 with rfl | hmS
        · exact False.elim (hm.2 (mem_insert_self _ _))
        · exact (hdiv₁ m (Finset.mem_sdiff.mpr ⟨hmS, fun h ↦ hm.2 (mem_insert_of_mem h)⟩)).comp
            hφ₂.tendsto_atTop
    · refine ⟨φ₁, B₁, zInf₁, hφ₁, hB₁S.trans (subset_insert _ _), hconv₁, ?_⟩
      intro m hm; rw [Finset.mem_sdiff] at hm
      rcases mem_insert.mp hm.1 with rfl | hmS
      · exact hdiv_a
      · exact hdiv₁ m (Finset.mem_sdiff.mpr ⟨hmS, hm.2⟩)

private def euclideanToFunCLM : EuclideanSpace ℂ (Fin 3) →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v.ofLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by rw [one_mul, ← spinNorm_eq_euclideanNorm]; exact norm_le_spinNorm v.ofLp

private lemma norm_intervalIntegral_fourier_ratSolNeg_le {K : ℕ}
    (c : Fin K → Fin 3 → ℂ) (z : Fin K → ℂ) (hz : ∀ j, 0 < (z j).im)
    {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    ‖∫ ξ in a..b, ∑ j : Fin K, cauchyFourier (z j) ξ • c j‖ ≤
      Real.sqrt (b - a) * Real.sqrt ((2 * Real.pi * (-b))⁻¹) *
        MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp c z hz) := by
  let g := ratSolNegLp c z hz
  let Fg : ℝ → EuclideanSpace ℂ (Fin 3) := (𝓕 g : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume)
  let μ := (volume : Measure ℝ).restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hFg_memLp : MemLp Fg 2 (volume : Measure ℝ) := Lp.memLp (𝓕 g)
  have hFg_ii : IntervalIntegrable Fg volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((hFg_memLp.restrict (Set.Ioc a b)).integrable (by norm_num))
  have hEq : (fun ξ : ℝ ↦ ∑ j : Fin K, cauchyFourier (z j) ξ • c j) =ᵐ[volume]
      fun ξ ↦ euclideanToFunCLM (Fg ξ) :=
    (fourier_ratSolNegLp c z hz).mono fun ξ hξ ↦ by dsimp only [Fg]; rw [hξ]; rfl
  have hInt_eq : ∫ ξ in a..b, ∑ j : Fin K, cauchyFourier (z j) ξ • c j =
      euclideanToFunCLM (∫ ξ in a..b, Fg ξ) := by
    rw [intervalIntegral.integral_congr_ae (hEq.mono fun _ h _ ↦ h),
      ContinuousLinearMap.intervalIntegral_comp_comm euclideanToFunCLM hFg_ii]
  have hNorm1 : ‖∫ ξ in a..b, ∑ j : Fin K, cauchyFourier (z j) ξ • c j‖ ≤
      ∫ ξ in Set.Ioc a b, ‖Fg ξ‖ := by
    rw [hInt_eq]
    calc ‖euclideanToFunCLM (∫ ξ in a..b, Fg ξ)‖
        ≤ ‖euclideanToFunCLM‖ * ‖∫ ξ in a..b, Fg ξ‖ := euclideanToFunCLM.le_opNorm _
      _ ≤ 1 * ‖∫ ξ in a..b, Fg ξ‖ := mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _)
      _ ≤ ∫ ξ in a..b, ‖Fg ξ‖ := by
          rw [one_mul]; exact intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ ξ in Set.Ioc a b, ‖Fg ξ‖ := intervalIntegral.integral_of_le hab
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ zero_le_one) (.of_forall fun ξ ↦ norm_nonneg (Fg ξ))
    (by rw [ENNReal.ofReal_ofNat]; exact memLp_const (1 : ℝ))
    (by rw [ENNReal.ofReal_ofNat]; exact hFg_memLp.norm.restrict _)
  have hOne_int : (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (b - a) := by
    simp only [Real.one_rpow, integral_const, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow]
    rw [show μ.real Set.univ = b - a by
      simp [μ, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]]
  have hb_neg : 0 < -b := neg_pos.mpr hb; have hc_pos : 0 < 2 * Real.pi * (-b) := by positivity
  have hm := memHomSobolev_ratSolNegLp (show (0 : ℝ) ≤ 1 / 2 by norm_num) c z hz
  have hSq_int : ∫ ξ : ℝ, ‖Fg ξ‖ ^ (2 : ℝ) ∂μ ≤ (2 * Real.pi * (-b))⁻¹ *
      MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp c z hz) ^ 2 := by
    rw [MeasureTheory.Lp.homSobolevNorm_sq_eq_integral hm]
    have hInt_norm : IntegrableOn (fun ξ : ℝ ↦ ‖Fg ξ‖ ^ (2 : ℝ)) (Set.Ioc a b) volume := by
      simpa only [Real.rpow_two] using (memLp_two_iff_integrable_sq_norm
        hFg_memLp.aestronglyMeasurable).mp hFg_memLp |>.integrableOn
    have hInt_sob := MeasureTheory.Lp.memHomSobolev_iff.mp hm
    calc ∫ ξ : ℝ, ‖Fg ξ‖ ^ (2 : ℝ) ∂μ
        ≤ ∫ ξ in Set.Ioc a b, (2 * Real.pi * (-b))⁻¹ *
            ((2 * Real.pi * ‖ξ‖) ^ (2 * (1 / 2 : ℝ)) * ‖Fg ξ‖ ^ 2) := by
          refine setIntegral_mono_on hInt_norm ((hInt_sob.const_mul _).integrableOn)
            measurableSet_Ioc fun ξ hξ ↦ ?_
          have hle_b : -b ≤ ‖ξ‖ := by
            rw [Real.norm_eq_abs, abs_of_neg (hξ.2.trans_lt hb)]; linarith [hξ.2]
          rw [Real.rpow_two, show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, ← mul_assoc]
          refine le_mul_of_one_le_left (sq_nonneg _) ?_
          rw [inv_mul_eq_div, one_le_div hc_pos]; nlinarith [Real.pi_pos]
      _ = (2 * Real.pi * (-b))⁻¹ * ∫ ξ in Set.Ioc a b,
            (2 * Real.pi * ‖ξ‖) ^ (2 * (1 / 2 : ℝ)) * ‖Fg ξ‖ ^ 2 := integral_const_mul _ _
      _ ≤ (2 * Real.pi * (-b))⁻¹ * ∫ ξ : ℝ,
            (2 * Real.pi * ‖ξ‖) ^ (2 * (1 / 2 : ℝ)) * ‖Fg ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hInt_sob (.of_forall fun ξ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))) (by positivity)
  have hRHS_le : (∫ ξ : ℝ, ‖Fg ξ‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
      Real.sqrt ((2 * Real.pi * (-b))⁻¹) *
        MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp c z hz) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hSq_int).trans_eq (by
      rw [Real.sqrt_mul (by positivity),
        Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _)])
  calc ‖∫ ξ in a..b, ∑ j : Fin K, cauchyFourier (z j) ξ • c j‖
      ≤ ∫ ξ : ℝ, 1 * ‖Fg ξ‖ ∂μ := by simpa only [one_mul] using hNorm1
    _ ≤ (∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ ξ : ℝ, ‖Fg ξ‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hCS
    _ ≤ _ := by
      rw [hOne_int]
      exact (mul_le_mul_of_nonneg_left hRHS_le (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma norm_intervalIntegral_cauchyFourier_le {w : ℂ} (hw : 0 < w.im)
    {a b : ℝ} (hab : a ≤ b) (hb : b < 0) : ‖∫ ξ in a..b, cauchyFourier w ξ‖ ≤ 2 / ‖w‖ := by
  have hw_ne : w ≠ 0 := fun h ↦ hw.ne' (by rw [h, Complex.zero_im])
  have hcon : Set.EqOn (cauchyFourier w) (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I *
      Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ))) (Set.uIcc a b) := fun ξ hξ ↦ by
    rw [Set.uIcc_of_le hab] at hξ
    rw [cauchyFourier_def, ite_eq_left_iff.mpr fun h ↦ (h (hξ.2.trans_lt hb)).elim]
  rw [intervalIntegral.integral_congr hcon]
  let F : ℝ → ℂ := fun ξ ↦ -w⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ))
  have hF_deriv : ∀ ξ ∈ Set.uIcc a b, HasDerivAt F (2 * Real.pi * Complex.I *
      Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ))) ξ := fun ξ _ ↦ by
    refine (((((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul
      (-2 * Real.pi * Complex.I * w)).cexp).const_mul (-w⁻¹))).congr_deriv ?_
    change -w⁻¹ * (Complex.exp (-2 * ↑Real.pi * Complex.I * w * (Complex.ofRealCLM ξ)) *
      (-2 * ↑Real.pi * Complex.I * w * (Complex.ofRealCLM 1))) = _
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; field_simp [hw_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  have hexp_le : ∀ ξ : ℝ, ξ < 0 →
      ‖Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ))‖ ≤ 1 := fun ξ hξ ↦ by
    rw [Complex.norm_exp, show (-2 * Real.pi * Complex.I * w * (ξ : ℂ)).re =
      2 * Real.pi * w.im * ξ by simp [Complex.mul_re, Complex.mul_im]]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hξ.le)
  have hFb : ‖F b‖ ≤ ‖w‖⁻¹ := by
    dsimp only [F]; rw [norm_mul, norm_neg, norm_inv]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg w)) (hexp_le b hb)
  have hFa : ‖F a‖ ≤ ‖w‖⁻¹ := by
    dsimp only [F]; rw [norm_mul, norm_neg, norm_inv]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg w)) (hexp_le a (hab.trans_lt hb))
  calc ‖F b - F a‖ ≤ ‖F b‖ + ‖F a‖ := norm_sub_le _ _
    _ ≤ ‖w‖⁻¹ + ‖w‖⁻¹ := add_le_add hFb hFa
    _ = 2 / ‖w‖ := by ring

private lemma exp_sum_eq_zero_of_intervalIntegral {ι : Type*} (B : Finset ι)
    (zInf : ι → ℂ) (cInf : ι → Fin 3 → ℂ) (hInt : ∀ a b : ℝ, a ≤ b → b < 0 →
      ∫ ξ in a..b, ∑ m ∈ B,
        Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ)) • cInf m = 0)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ < 0) :
    ∑ m ∈ B, Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ₀ : ℂ)) • cInf m = 0 := by
  let f : ℝ → Fin 3 → ℂ := fun ξ ↦
    ∑ m ∈ B, Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ)) • cInf m
  have hf_cont : Continuous f := continuous_sum_finset B fun m _ ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const
  have hderiv : HasDerivAt (fun b ↦ ∫ ξ in (ξ₀ - 1)..b, f ξ) (f ξ₀) ξ₀ :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 ξ₀)) hf_cont.continuousAt
  have hev : (fun b ↦ ∫ ξ in (ξ₀ - 1)..b, f ξ) =ᶠ[𝓝 ξ₀] 0 := by
    filter_upwards [Ioo_mem_nhds (by linarith : ξ₀ - 1 < ξ₀) hξ₀] with b hb
    exact hInt (ξ₀ - 1) b hb.1.le hb.2
  exact hderiv.unique ((hasDerivAt_const ξ₀ (0 : Fin 3 → ℂ)).congr_of_eventuallyEq hev)

private lemma contDiff_exp_const_mul (α : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Complex.exp (α * (t : ℂ))) :=
  (Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞)).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma iteratedDeriv_exp_const_mul (α : ℂ) (k : ℕ) (ξ : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.exp (α * (t : ℂ))) ξ =
      α ^ k * Complex.exp (α * (ξ : ℂ)) := by
  suffices h : iteratedDeriv k (fun t : ℝ ↦ Complex.exp (α * (t : ℂ))) =
      fun t : ℝ ↦ α ^ k * Complex.exp (α * (t : ℂ)) from congr_fun h ξ
  induction k with
  | zero => ext t; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext t; refine HasDerivAt.deriv <|
      ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).cexp).const_mul
        (α ^ k)).congr_deriv ?_
    change α ^ k * (Complex.exp (α * Complex.ofRealCLM t) * (α * Complex.ofRealCLM 1)) = _
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; rw [pow_succ]; ring

private lemma vandermonde_exp_sum_coeff_zero (Q : Finset ℂ) (d : ℂ → ℂ)
    (hsum : ∀ ξ : ℝ, ξ < 0 →
      ∑ w ∈ Q, Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ)) * d w = 0) :
    ∀ w ∈ Q, d w = 0 := by
  let g : ℝ → ℂ := fun ξ ↦
    ∑ w ∈ Q, d w * Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ))
  have hg_zero : g =ᶠ[𝓝 (-1 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with ξ hξ
    change ∑ w ∈ Q, d w * Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ)) = 0
    simpa only [mul_comm (d _)] using hsum ξ hξ
  have hg_deriv : ∀ k : ℕ, iteratedDeriv k g (-1) = 0 := fun k ↦ by
    rw [Filter.EventuallyEq.iteratedDeriv_eq k hg_zero]; simp
  let e : Fin Q.card ≃ Q := (Q.equivFin).symm
  let α : Fin Q.card → ℂ := fun i ↦ -2 * Real.pi * Complex.I * (e i : ℂ)
  let v : Fin Q.card → ℂ := fun i ↦ d (e i) * Complex.exp (2 * Real.pi * Complex.I * (e i : ℂ))
  have hα_inj : Function.Injective α := fun i j hij ↦ e.injective <| Subtype.ext <|
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) hij
  have hsys : ∀ k : Fin Q.card, ∑ j : Fin Q.card, v j * α j ^ (k : ℕ) = 0 := fun k ↦ by
    have hk := hg_deriv k
    have hfun : g = ∑ w ∈ Q, fun ξ : ℝ ↦
        d w * Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ)) := by ext ξ; simp [g]
    have hcd : ∀ w ∈ Q, ContDiffAt ℝ (k : ℕ) (fun ξ : ℝ ↦
        d w * Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ))) (-1) := fun w _ ↦
      ((contDiff_const.mul (contDiff_exp_const_mul _)).contDiffAt.of_le (by simp))
    rw [hfun, iteratedDeriv_sum hcd] at hk
    have hsum_d : ∑ w ∈ Q, iteratedDeriv (k : ℕ)
          (fun ξ : ℝ ↦ d w * Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ))) (-1) =
        ∑ w ∈ Q, d w * Complex.exp (2 * Real.pi * Complex.I * w) *
          (-2 * Real.pi * Complex.I * w) ^ (k : ℕ) :=
      sum_congr rfl fun w _ ↦ by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul,
          show (-2 * (Real.pi : ℂ) * Complex.I * w * ((-1 : ℝ) : ℂ)) =
            2 * Real.pi * Complex.I * w by push_cast; ring]
        ring
    rw [hsum_d] at hk; rw [← hk]
    exact (Fintype.sum_equiv e (fun j ↦ v j * α j ^ (k : ℕ))
      (fun w : Q ↦ d (w : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (w : ℂ)) *
        (-2 * Real.pi * Complex.I * (w : ℂ)) ^ (k : ℕ)) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort Q fun w ↦ d w * Complex.exp (2 * Real.pi * Complex.I * w) *
        (-2 * Real.pi * Complex.I * w) ^ (k : ℕ))
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hα_inj hsys
  intro w hw; have hi := congr_fun hv0 (e.symm ⟨w, hw⟩)
  dsimp only [v, Pi.zero_apply] at hi; rw [e.apply_symm_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_right (Complex.exp_ne_zero _)

/-- Isolated pole decay lemma (`arXiv:2502.08604`, Appendix C, Lemma `isolated`, subsequence
form, repaired with an upper bound `∀ p, (z p i₀).im ≤ M` on the isolated pole's imaginary
part). -/
theorem lemma_isolated_subseq {K : ℕ} (c : ℕ → Fin K → Fin 3 → ℂ) (z : ℕ → Fin K → ℂ)
    (hz_im : ∀ p j, 0 < (z p j).im) {C_bd M δ : ℝ}
    (hc_bd : ∀ p j, spinNorm (c p j) ≤ C_bd) (i₀ : Fin K) (hM : ∀ p, (z p i₀).im ≤ M)
    (hδ : 0 < δ) (hiso : ∀ p j, j ≠ i₀ → δ ≤ ‖z p i₀ - z p j‖)
    (hsob : Tendsto (fun p ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (c p) (z p) (hz_im p))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun r ↦ c (φ r) i₀) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C_bd := (spinNorm_nonneg _).trans (hc_bd 0 i₀)
  let z' : ℕ → Fin K → ℂ := fun p j ↦ z p j - ((z p i₀).re : ℝ)
  have hz'_im : ∀ p j, 0 < (z' p j).im := fun p j ↦ by simpa [z'] using hz_im p j
  have hsob' : Tendsto (fun p ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (c p) (z' p) (hz'_im p))) atTop (𝓝 0) :=
    hsob.congr fun p ↦ (homSobolevNorm_ratSolNeg_half_shift (c p) (z p) (hz_im p) _).symm
  have hc_mem : ∀ p : ℕ, c p ∈ Metric.closedBall (0 : Fin K → Fin 3 → ℂ) C_bd := fun p ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hC0).mpr fun j ↦ (norm_le_spinNorm _).trans (hc_bd p j)
  obtain ⟨cInf, -, φ₀, hφ₀, hc₀⟩ :=
    (isCompact_closedBall (0 : Fin K → Fin 3 → ℂ) C_bd).tendsto_subseq hc_mem
  obtain ⟨φ₁, B_bd, zInf, hφ₁, -, hz_conv, hz_div⟩ :=
    exists_subseq_partition (univ : Finset (Fin K)) (fun r j ↦ z' (φ₀ r) j)
  let φ := φ₀ ∘ φ₁; have hφ_mono : StrictMono φ := hφ₀.comp hφ₁
  have hc_lim : ∀ m : Fin K, Tendsto (fun r ↦ c (φ r) m) atTop (𝓝 (cInf m)) := fun m ↦
    (continuous_apply m).continuousAt.tendsto.comp (hc₀.comp hφ₁.tendsto_atTop)
  have hi₀_mem : i₀ ∈ B_bd := by
    by_contra hi₀_not
    obtain ⟨r, hr⟩ := (Filter.tendsto_atTop_atTop.mp (hz_div i₀
      (Finset.mem_sdiff.mpr ⟨mem_univ i₀, hi₀_not⟩))) (M + 1)
    have hr' : M + 1 ≤ ‖z' (φ r) i₀‖ := hr r le_rfl
    have hzi : z' (φ r) i₀ = ((z (φ r) i₀).im : ℂ) * Complex.I :=
      Complex.ext (by simp [z']) (by simp [z'])
    have hle : ‖z' (φ r) i₀‖ ≤ M := by
      rw [hzi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hz_im (φ r) i₀).le,
        Complex.norm_I, mul_one]; exact hM (φ r)
    linarith
  have hInt_zero : ∀ a b : ℝ, a ≤ b → b < 0 → ∫ ξ in a..b, ∑ m ∈ B_bd,
      Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ)) • cInf m = 0 := by
    intro a b hab hb; have hb_neg : 0 < -b := neg_pos.mpr hb
    have hTot : Tendsto (fun r ↦ ∫ ξ in a..b,
        ∑ m : Fin K, cauchyFourier (z' (φ r) m) ξ • c (φ r) m) atTop (𝓝 0) :=
      squeeze_zero_norm (fun r ↦ norm_intervalIntegral_fourier_ratSolNeg_le
          (c (φ r)) (z' (φ r)) (hz'_im (φ r)) hab hb) <| by
        simpa using (tendsto_const_nhds (x := Real.sqrt (b - a) *
          Real.sqrt ((2 * Real.pi * (-b))⁻¹))).mul (hsob'.comp hφ_mono.tendsto_atTop)
    have hDiv_sum : Tendsto (fun r ↦ ∑ m ∈ univ \ B_bd,
        ∫ ξ in a..b, cauchyFourier (z' (φ r) m) ξ • c (φ r) m) atTop (𝓝 0) := by
      have hterm : ∀ m ∈ univ \ B_bd, Tendsto (fun r ↦
          ∫ ξ in a..b, cauchyFourier (z' (φ r) m) ξ • c (φ r) m) atTop (𝓝 0) := fun m hm ↦ by
        have hB : Tendsto (fun r ↦ (2 / ‖z' (φ r) m‖) * C_bd) atTop (𝓝 0) := by
          change Tendsto (fun r ↦ (2 / ‖z' (φ₀ (φ₁ r)) m‖) * C_bd) atTop (𝓝 0)
          simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
            (hz_div m hm)).mul tendsto_const_nhds
        refine squeeze_zero_norm (fun r ↦ ?_) hB
        rw [intervalIntegral.integral_smul_const, norm_smul]
        exact mul_le_mul (norm_intervalIntegral_cauchyFourier_le (hz'_im (φ r) m) hab hb)
          ((norm_le_spinNorm _).trans (hc_bd (φ r) m)) (norm_nonneg _) (by positivity)
      simpa only [Finset.sum_const_zero] using tendsto_sum_finset (univ \ B_bd) hterm
    have hBd_sum : Tendsto (fun r ↦ ∑ m ∈ B_bd,
        ∫ ξ in a..b, cauchyFourier (z' (φ r) m) ξ • c (φ r) m) atTop
        (𝓝 (∑ m ∈ B_bd, ∫ ξ in a..b, (2 * Real.pi * Complex.I *
          Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ))) • cInf m)) := by
      refine tendsto_sum_finset B_bd fun m hm ↦ ?_
      simp_rw [intervalIntegral.integral_of_le hab]
      have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc a b)) := ⟨by simp⟩
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ ↦ 2 * Real.pi * C_bd) ?_ (integrable_const _) ?_ ?_
      · exact fun r ↦ ((Measurable.ite measurableSet_Iio (measurable_const.mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable)))
          measurable_const).aestronglyMeasurable.smul_const _).restrict
      · intro r; rw [ae_restrict_iff' measurableSet_Ioc]; refine .of_forall fun ξ hξ ↦ ?_
        have hξ_neg : ξ < 0 := hξ.2.trans_lt hb
        have hcf : ‖cauchyFourier (z' (φ r) m) ξ‖ ≤ 2 * Real.pi := by
          rw [cauchyFourier_def, ite_eq_left_iff.mpr fun hn ↦ (hn hξ_neg).elim,
            norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp,
            show (-2 * Real.pi * Complex.I * z' (φ r) m * (ξ : ℂ)).re =
              2 * Real.pi * (z' (φ r) m).im * ξ by simp [Complex.mul_re, Complex.mul_im]]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (hz'_im (φ r) m).le)
              hξ_neg.le))
        rw [norm_smul]; exact mul_le_mul hcf ((norm_le_spinNorm _).trans (hc_bd (φ r) m))
          (norm_nonneg _) (by positivity)
      · rw [ae_restrict_iff' measurableSet_Ioc]; refine .of_forall fun ξ hξ ↦ ?_
        have hξ_neg : ξ < 0 := hξ.2.trans_lt hb
        have hcf : Tendsto (fun r ↦ cauchyFourier (z' (φ r) m) ξ) atTop (𝓝 (2 * Real.pi *
            Complex.I * Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ)))) := by
          simp_rw [cauchyFourier_def, ite_eq_left_iff.mpr fun hn ↦ (hn hξ_neg).elim]
          exact tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp
            ((tendsto_const_nhds.mul (hz_conv m hm)).mul tendsto_const_nhds))
        exact hcf.smul (hc_lim m)
    have hEq_split : ∀ r : ℕ,
        (∫ ξ in a..b, ∑ m : Fin K, cauchyFourier (z' (φ r) m) ξ • c (φ r) m) -
          ∑ m ∈ univ \ B_bd, ∫ ξ in a..b, cauchyFourier (z' (φ r) m) ξ • c (φ r) m =
        ∑ m ∈ B_bd, ∫ ξ in a..b, cauchyFourier (z' (φ r) m) ξ • c (φ r) m := fun r ↦ by
      rw [intervalIntegral_sum_finset univ fun m _ ↦
        ((integrable_cauchyFourier (hz'_im (φ r) m)).smul_const (c (φ r) m)).intervalIntegrable,
        ← Finset.sum_sdiff (subset_univ B_bd), add_sub_cancel_left]
    have hZero_bd := tendsto_nhds_unique (hBd_sum.congr fun r ↦ (hEq_split r).symm)
      (by simpa using hTot.sub hDiv_sum)
    have hii_lim : ∀ m ∈ B_bd, IntervalIntegrable (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I *
        Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ))) • cInf m) volume a b :=
      fun m _ ↦ (Continuous.smul (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) continuous_const).intervalIntegrable _ _
    have hii_exp : ∀ m ∈ B_bd, IntervalIntegrable (fun ξ : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ)) • cInf m) volume a b :=
      fun m _ ↦ (Continuous.smul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)) continuous_const).intervalIntegrable _ _
    rw [← intervalIntegral_sum_finset B_bd hii_lim] at hZero_bd
    have hfac : (2 * (Real.pi : ℂ) * Complex.I) • ∫ ξ in a..b, ∑ m ∈ B_bd,
        Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ)) • cInf m = 0 := by
      rw [← intervalIntegral.integral_smul, ← hZero_bd]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by
        rw [Finset.smul_sum]; exact sum_congr rfl fun m _ ↦ by rw [smul_smul]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    rw [intervalIntegral_sum_finset B_bd hii_exp]
    exact (smul_eq_zero.mp ((intervalIntegral_sum_finset B_bd hii_exp) ▸ hfac)).resolve_left h2pi
  have hExp_zero : ∀ ξ : ℝ, ξ < 0 → ∑ m ∈ B_bd,
      Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ)) • cInf m = 0 :=
    fun _ hξ ↦ exp_sum_eq_zero_of_intervalIntegral B_bd zInf cInf hInt_zero hξ
  let Q : Finset ℂ := B_bd.image zInf
  have hcInf_zero : cInf i₀ = 0 := by
    ext coord; let d : ℂ → ℂ := fun w ↦ ∑ m ∈ B_bd with zInf m = w, cInf m coord
    have hd_sum : ∀ ξ : ℝ, ξ < 0 →
        ∑ w ∈ Q, Complex.exp (-2 * Real.pi * Complex.I * w * (ξ : ℂ)) * d w = 0 := fun ξ hξ ↦ by
      have hcoord := congr_fun (hExp_zero ξ hξ) coord
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      have hpart := Finset.sum_fiberwise_of_maps_to (s := B_bd) (t := Q) (g := zInf)
        (fun m hm ↦ mem_image_of_mem zInf hm)
        (fun m ↦ Complex.exp (-2 * Real.pi * Complex.I * zInf m * (ξ : ℂ)) * cInf m coord)
      rw [← hcoord, ← hpart]
      exact sum_congr rfl fun w _ ↦ by
        simp only [d, mul_sum]; exact sum_congr rfl fun m hm ↦ by rw [(mem_filter.mp hm).2]
    have hd_i0 := vandermonde_exp_sum_coeff_zero Q d hd_sum (zInf i₀)
      (mem_image_of_mem zInf hi₀_mem)
    have hsingleton : B_bd.filter (fun m ↦ zInf m = zInf i₀) = {i₀} := by
      ext m; simp only [mem_filter, mem_singleton]; constructor
      · rintro ⟨hmB, hzm⟩; by_contra hne
        have hlim : Tendsto (fun r ↦ ‖z' (φ r) i₀ - z' (φ r) m‖) atTop (𝓝 0) := by
          simpa [φ, hzm, sub_self] using ((hz_conv i₀ hi₀_mem).sub (hz_conv m hmB)).norm
        have hle : δ ≤ 0 := ge_of_tendsto hlim (.of_forall fun r ↦ by
          simpa [z'] using hiso (φ r) m hne)
        linarith
      · rintro rfl; exact ⟨hi₀_mem, rfl⟩
    simpa [d, hsingleton] using hd_i0
  exact ⟨φ, hφ_mono, hcInf_zero ▸ hc_lim i₀⟩

/-- Isolated pole decay lemma (`arXiv:2502.08604`, Appendix C, Lemma `isolated`, repaired with
`∀ p, (z p i₀).im ≤ M`): if `i₀` stays separated by `δ > 0` from all other poles and
`‖ratSolNegLp (c p) (z p)‖_{\dot H^{1/2}} → 0`, then `c p i₀ → 0`. -/
theorem lemma_isolated {K : ℕ} (c : ℕ → Fin K → Fin 3 → ℂ) (z : ℕ → Fin K → ℂ)
    (hz_im : ∀ p j, 0 < (z p j).im) {C_bd M δ : ℝ}
    (hc_bd : ∀ p j, spinNorm (c p j) ≤ C_bd) (i₀ : Fin K) (hM : ∀ p, (z p i₀).im ≤ M)
    (hδ : 0 < δ) (hiso : ∀ p j, j ≠ i₀ → δ ≤ ‖z p i₀ - z p j‖)
    (hsob : Tendsto (fun p ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (c p) (z p) (hz_im p))) atTop (𝓝 0)) :
    Tendsto (fun p ↦ c p i₀) atTop (𝓝 0) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose next hnext_ge hnext_le using (hfreq : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (c n i₀) 0)
  let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hnext_ge (ψ k + 1))
  have hψ_eps : ∀ k : ℕ, ε ≤ ‖c (ψ k) i₀‖ := fun k ↦ by
    induction k with
    | zero => simpa [ψ, dist_zero_right] using hnext_le 0
    | succ k _ => simpa [ψ, dist_zero_right] using hnext_le (ψ k + 1)
  obtain ⟨φ, -, hlim⟩ := lemma_isolated_subseq (fun k ↦ c (ψ k)) (fun k ↦ z (ψ k))
    (fun k ↦ hz_im (ψ k)) (fun k ↦ hc_bd (ψ k)) i₀ (fun k ↦ hM (ψ k)) hδ
    (fun k ↦ hiso (ψ k)) (hsob.comp hψ_strict.tendsto_atTop)
  have hle : ε ≤ 0 := ge_of_tendsto (by simpa using hlim.norm) (.of_forall fun r ↦ hψ_eps (φ r))
  linarith

/-- Matrix-valued `pauliC` version of `lemma_isolated`. -/
theorem lemma_isolated_pauliC {K : ℕ} (c : ℕ → Fin K → Fin 3 → ℂ) (z : ℕ → Fin K → ℂ)
    (hz_im : ∀ p j, 0 < (z p j).im) {C_bd M δ : ℝ}
    (hc_bd : ∀ p j, spinNorm (c p j) ≤ C_bd) (i₀ : Fin K) (hM : ∀ p, (z p i₀).im ≤ M)
    (hδ : 0 < δ) (hiso : ∀ p j, j ≠ i₀ → δ ≤ ‖z p i₀ - z p j‖)
    (hsob : Tendsto (fun p ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (c p) (z p) (hz_im p))) atTop (𝓝 0)) :
    Tendsto (fun p ↦ pauliC (c p i₀)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, LinearMap.coe_restrictScalars, map_zero] using
    ((pauliC.restrictScalars ℝ).continuous_of_finiteDimensional.continuousAt.tendsto).comp
      (lemma_isolated c z hz_im hc_bd i₀ hM hδ hiso hsob)

/-! ### 3. Bijection and Residue Matching Corollary (`corollary_bij`) -/

private def cauchyTerm (p₁ p₂ : Fin 3 → ℂ) (q₁ q₂ : ℂ) : ℝ :=
  (-2 * Real.pi * dotProduct p₁ (vecConj p₂) / (q₁ - conj q₂) ^ 2).re

private lemma tendsto_cauchyTerm_same_speed {v : ℝ} {p₁ p₂ : ℕ → Fin 3 → ℂ} {P₁ P₂ : Fin 3 → ℂ}
    {q₁ q₂ : ℕ → ℂ} {L₁ L₂ : ℂ} (hL₁ : 0 < L₁.im) (hL₂ : 0 < L₂.im) {t : ℕ → ℝ}
    (hp₁ : Tendsto p₁ atTop (𝓝 P₁)) (hp₂ : Tendsto p₂ atTop (𝓝 P₂))
    (hq₁ : Tendsto (fun r ↦ q₁ r - ((v * t r : ℝ) : ℂ)) atTop (𝓝 L₁))
    (hq₂ : Tendsto (fun r ↦ q₂ r - ((v * t r : ℝ) : ℂ)) atTop (𝓝 L₂)) :
    Tendsto (fun r ↦ cauchyTerm (p₁ r) (p₂ r) (q₁ r) (q₂ r)) atTop
      (𝓝 (cauchyTerm P₁ P₂ L₁ L₂)) := by
  have heq : ∀ r, cauchyTerm (p₁ r) (p₂ r) (q₁ r) (q₂ r) = cauchyTerm (p₁ r) (p₂ r)
      (q₁ r - ((v * t r : ℝ) : ℂ)) (q₂ r - ((v * t r : ℝ) : ℂ)) := fun r ↦ by
    simp only [cauchyTerm, map_sub, Complex.conj_ofReal, sub_sub_sub_cancel_right]
  simp_rw [heq]; refine Complex.continuous_re.continuousAt.tendsto.comp ?_
  have hdot : Tendsto (fun r ↦ dotProduct (p₁ r) (vecConj (p₂ r))) atTop
      (𝓝 (dotProduct P₁ (vecConj P₂))) := by
    simp only [dotProduct, Fin.sum_univ_three]
    have hc : ∀ i : Fin 3, Tendsto (fun r ↦ conj (p₂ r i)) atTop (𝓝 (conj (P₂ i))) := fun i ↦
      Complex.continuous_conj.continuousAt.tendsto.comp
        ((continuous_apply i).continuousAt.tendsto.comp hp₂)
    exact ((((continuous_apply 0).continuousAt.tendsto.comp hp₁).mul (hc 0)).add
      (((continuous_apply 1).continuousAt.tendsto.comp hp₁).mul (hc 1))).add
      (((continuous_apply 2).continuousAt.tendsto.comp hp₁).mul (hc 2))
  have hden_ne : (L₁ - conj L₂) ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ by
    have := congr_arg Complex.im h0; simp at this; linarith
  exact (tendsto_const_nhds.mul hdot).div ((hq₁.sub
    (Complex.continuous_conj.continuousAt.tendsto.comp hq₂)).pow 2) hden_ne

private lemma tendsto_homSobolevNorm_half_sq {N : ℕ} {s : ℕ → Fin N → Fin 3 → ℂ}
    {sInf : Fin N → Fin 3 → ℂ} {x : ℕ → Fin N → ℂ} {xInf : Fin N → ℂ}
    (hx : ∀ r j, 0 < (x r j).im) (hxInf : ∀ j, 0 < (xInf j).im)
    (hs : ∀ j, Tendsto (fun r ↦ s r j) atTop (𝓝 (sInf j)))
    (hx_lim : ∀ j, Tendsto (fun r ↦ x r j) atTop (𝓝 (xInf j))) :
    Tendsto (fun r ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp (s r) (x r) (hx r)) ^ 2) atTop
      (𝓝 (MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp sInf xInf hxInf) ^ 2)) := by
  simp_rw [homSobolevNorm_ratSolNeg_half_sq, Complex.re_sum]
  exact tendsto_sum_finset univ fun j _ ↦ tendsto_sum_finset univ fun k _ ↦
    tendsto_cauchyTerm_same_speed (v := 0) (hxInf j) (hxInf k) (hs j) (hs k)
      (by simpa using hx_lim j) (by simpa using hx_lim k) (t := fun _ ↦ 0)

theorem homSobolevNorm_ratSolPerturb_sub_tendsto_zero_iff {N M : ℕ}
    (s₁ : ℝ → Fin N → Fin 3 → ℂ) (x₁ : ℝ → Fin N → ℂ) (hx₁ : ∀ t j, 0 < (x₁ t j).im)
    (s₂ : ℝ → Fin M → Fin 3 → ℂ) (x₂ : ℝ → Fin M → ℂ) (hx₂ : ∀ t j, 0 < (x₂ t j).im) :
    Tendsto (fun t ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s₁ t) (x₁ t) (hx₁ t) - ratSolPerturbLp (s₂ t) (x₂ t) (hx₂ t)))
      atTop (𝓝 0) ↔
    Tendsto (fun t ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp (s₁ t) (x₁ t) (hx₁ t) - ratSolNegLp (s₂ t) (x₂ t) (hx₂ t)))
      atTop (𝓝 0) := by
  have hrel : ∀ t : ℝ, MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolPerturbLp (s₁ t) (x₁ t) (hx₁ t) - ratSolPerturbLp (s₂ t) (x₂ t) (hx₂ t)) =
      Real.sqrt 2 * MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp (s₁ t) (x₁ t) (hx₁ t) - ratSolNegLp (s₂ t) (x₂ t) (hx₂ t)) := fun t ↦ by
    have hsq := homSobolevNorm_ratSolPerturb_sub_half_sq
      (s₁ t) (x₁ t) (hx₁ t) (s₂ t) (x₂ t) (hx₂ t)
    rw [← Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _), hsq,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (MeasureTheory.Lp.homSobolevNorm_nonneg _ _)]
  simp_rw [hrel]; constructor
  · intro h; simpa only [inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr two_pos), mul_zero] using
      (tendsto_const_nhds (x := (Real.sqrt 2)⁻¹)).mul h
  · intro h; simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt 2)).mul h

theorem inf_dist_tendsto_zero_of_isolated {N : ℕ} (hN : 0 < N)
    (s : ℕ → Fin N → Fin 3 → ℂ) (x : ℕ → Fin N → ℂ) (hx_im : ∀ n j, 0 < (x n j).im)
    {S_bd : ℝ} (hs_bd : ∀ n j, spinNorm (s n j) ≤ S_bd)
    (C : Fin N → Fin 3 → ℂ) (hC_ne : ∀ j, C j ≠ 0) (y : ℕ → Fin N → ℂ)
    (hy_im : ∀ n j, 0 < (y n j).im) {M_y δ_y : ℝ} (hMy : ∀ n j, (y n j).im ≤ M_y)
    (hδy : 0 < δ_y) (hy_sep : ∀ n j₁ j₂, j₁ ≠ j₂ → δ_y ≤ ‖y n j₁ - y n j₂‖)
    (hsob : Tendsto (fun n ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s n) (x n) (hx_im n) - ratSolNegLp C (y n) (hy_im n))) atTop (𝓝 0)) :
    ∀ k : Fin N, Tendsto (fun n ↦ univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun j ↦ ‖y n k - x n j‖)) atTop (𝓝 0) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  intro k; by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose next hnext_ge hnext_le using hfreq
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun r ↦
    Nat.lt_of_succ_le (hnext_ge (φ r + 1))
  have hε_le : ∀ r j, ε ≤ ‖y (φ r) k - x (φ r) j‖ := fun r j ↦ by
    have hr : ε ≤ dist (univ.inf' univ_nonempty (fun j ↦ ‖y (φ r) k - x (φ r) j‖)) 0 := by
      induction r with
      | zero => exact hnext_le 0
      | succ r _ => exact hnext_le (φ r + 1)
    have hnn : 0 ≤ univ.inf' univ_nonempty (fun j ↦ ‖y (φ r) k - x (φ r) j‖) :=
      (le_inf'_iff univ_nonempty _).mpr fun j _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hr
    exact hr.trans (inf'_le _ (mem_univ j))
  let C_bd := max S_bd (∑ j : Fin N, spinNorm (C j))
  have hcbd : ∀ r (m : Fin (N + N)),
      spinNorm (Fin.append (s (φ r)) (fun j ↦ -C j) m) ≤ C_bd := fun r m ↦ by
    refine Fin.addCases (motive := fun m ↦
      spinNorm (Fin.append (s (φ r)) (fun j ↦ -C j) m) ≤ C_bd) ?_ ?_ m
    · intro j; rw [Fin.append_left]; exact (hs_bd (φ r) j).trans (le_max_left _ _)
    · intro j; rw [Fin.append_right, spinNorm_neg]
      exact (single_le_sum (fun i _ ↦ spinNorm_nonneg _) (mem_univ j)).trans (le_max_right _ _)
  let δ := min ε δ_y
  have hiso : ∀ r (m : Fin (N + N)), m ≠ Fin.natAdd N k →
      δ ≤ ‖Fin.append (x (φ r)) (y (φ r)) (Fin.natAdd N k) -
        Fin.append (x (φ r)) (y (φ r)) m‖ := fun r m hm ↦ by
    rw [Fin.append_right]
    refine Fin.addCases (motive := fun m ↦ m ≠ Fin.natAdd N k →
      δ ≤ ‖y (φ r) k - Fin.append (x (φ r)) (y (φ r)) m‖) ?_ ?_ m hm
    · intro j _; rw [Fin.append_left]; exact (min_le_left ε δ_y).trans (hε_le r j)
    · intro j hj; rw [Fin.append_right]
      exact (min_le_right ε δ_y).trans (hy_sep (φ r) k j (fun heq ↦ hj (by rw [heq])))
  have hsob' : Tendsto (fun r ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (Fin.append (s (φ r)) (fun j ↦ -C j)) (Fin.append (x (φ r)) (y (φ r)))
        (append_im_pos (hx_im (φ r)) (hy_im (φ r))))) atTop (𝓝 0) :=
    (hsob.comp hφ_strict.tendsto_atTop).congr fun r ↦
      congrArg _ (ratSolNegLp_sub_eq_append _ _ _ _ _ _)
  have hlim := lemma_isolated _ _ (fun r ↦ append_im_pos (hx_im (φ r)) (hy_im (φ r))) hcbd
    (Fin.natAdd N k) (fun r ↦ by rw [Fin.append_right]; exact hMy (φ r) k) (lt_min hε hδy)
    hiso hsob'
  have hC0 : -C k = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hlim.congr fun r ↦ by simp only [Fin.append_right])
  exact hC_ne k (neg_eq_zero.mp hC0)

/-- Bijection and residue matching corollary (`arXiv:2502.08604`, Appendix C, Corollary `bij`),
sequence version. -/
theorem corollary_bij_of_seq {N : ℕ} (s : ℕ → Fin N → Fin 3 → ℂ) (x : ℕ → Fin N → ℂ)
    (hx_im : ∀ n j, 0 < (x n j).im) {S_bd : ℝ}
    (hs_bd : ∀ n j, spinNorm (s n j) ≤ S_bd)
    (v : ℝ) (C : Fin N → Fin 3 → ℂ) (hC_ne : ∀ j, C j ≠ 0)
    (y : Fin N → ℂ) (hy_im : ∀ j, 0 < (y j).im) (hy_inj : Function.Injective y)
    (t : ℕ → ℝ)
    (hsob : Tendsto (fun n ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s n) (x n) (hx_im n) -
        ratSolNegLp C (fun j ↦ y j + ((v * t n : ℝ) : ℂ)) (fun j ↦ by simpa using hy_im j)))
      atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (φ : Equiv.Perm (Fin N)), StrictMono σ ∧
      (∀ j, Tendsto (fun r ↦ x (σ r) j - ((v * t (σ r) : ℝ) : ℂ)) atTop (𝓝 (y (φ j)))) ∧
      (∀ j, Tendsto (fun r ↦ s (σ r) j) atTop (𝓝 (C (φ j)))) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨id, Equiv.refl _, strictMono_id, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN; have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let x' : ℕ → Fin N → ℂ := fun n j ↦ x n j - ((v * t n : ℝ) : ℂ)
  have hx'_im : ∀ n j, 0 < (x' n j).im := fun n j ↦ by simpa [x'] using hx_im n j
  have hsob' : Tendsto (fun n ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s n) (x' n) (hx'_im n) - ratSolNegLp C y hy_im)) atTop (𝓝 0) :=
    hsob.congr fun n ↦ homSobolevNorm_ratSolNeg_half_shift_sub _ _ _ _ _ _ (v * t n)
  let δ_y := offDiagSep y; have hδy : 0 < δ_y := offDiagSep_pos hy_inj
  have hy_sep : ∀ j₁ j₂, j₁ ≠ j₂ → δ_y ≤ ‖y j₁ - y j₂‖ := fun j₁ j₂ hne ↦ by
    simpa only [dist_eq_norm] using offDiagSep_le y hne
  let M_y := ∑ j : Fin N, (y j).im
  have hMy : ∀ j, (y j).im ≤ M_y := fun j ↦ single_le_sum (fun i _ ↦ (hy_im i).le) (mem_univ j)
  have hinf := inf_dist_tendsto_zero_of_isolated hNpos s x' hx'_im hs_bd C hC_ne (fun _ ↦ y)
    (fun _ ↦ hy_im) (fun _ ↦ hMy) hδy (fun _ ↦ hy_sep) hsob'
  choose ψ hψ using fun n k ↦ exists_mem_eq_inf' univ_nonempty (fun j ↦ ‖y k - x' n j‖)
  obtain ⟨ψ₀, σ₀, hσ₀_mono, hσ₀_eq⟩ := exists_strictMono_const_of_finite ψ
  have hψ_lim : ∀ k : Fin N, Tendsto (fun r ↦ x' (σ₀ r) (ψ₀ k)) atTop (𝓝 (y k)) := fun k ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (fun r ↦ ?_) ((hinf k).comp hσ₀_mono.tendsto_atTop)
    rw [norm_sub_rev, Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _), ← hσ₀_eq r,
      ← (hψ (σ₀ r) k).2]
  have hψ_inj : Function.Injective ψ₀ := fun k₁ k₂ heq ↦ by
    have h1 := hψ_lim k₁; rw [heq] at h1; exact hy_inj (tendsto_nhds_unique h1 (hψ_lim k₂))
  let e : Equiv.Perm (Fin N) := Equiv.ofBijective ψ₀ (Finite.injective_iff_bijective.mp hψ_inj)
  let φ := e.symm
  have hx'_lim : ∀ j : Fin N, Tendsto (fun r ↦ x' (σ₀ r) j) atTop (𝓝 (y (φ j))) := fun j ↦ by
    have hψφ : ψ₀ (φ j) = j := e.apply_symm_apply j
    simpa [hψφ] using hψ_lim (φ j)
  have hS0 : 0 ≤ S_bd := (spinNorm_nonneg _).trans (hs_bd 0 ⟨0, hNpos⟩)
  have hs_mem : ∀ r : ℕ, s (σ₀ r) ∈ Metric.closedBall (0 : Fin N → Fin 3 → ℂ) S_bd := fun r ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hS0).mpr fun j ↦ (norm_le_spinNorm _).trans (hs_bd (σ₀ r) j)
  obtain ⟨sInf, -, τ, hτ_mono, hs_lim⟩ :=
    (isCompact_closedBall (0 : Fin N → Fin 3 → ℂ) S_bd).tendsto_subseq hs_mem
  let σ := σ₀ ∘ τ
  have hs_lim' : ∀ j : Fin N, Tendsto (fun r ↦ s (σ r) j) atTop (𝓝 (sInf j)) := fun j ↦
    (continuous_apply j).continuousAt.tendsto.comp hs_lim
  have hx_lim' : ∀ j : Fin N, Tendsto (fun r ↦ x' (σ r) j) atTop (𝓝 (y (φ j))) := fun j ↦
    (hx'_lim j).comp hτ_mono.tendsto_atTop
  let cInf := Fin.append sInf (fun j ↦ -C j); let zInf := Fin.append (fun j ↦ y (φ j)) y
  have hzInf_im : ∀ m : Fin (N + N), 0 < (zInf m).im :=
    append_im_pos (fun j ↦ hy_im (φ j)) hy_im
  have hlim_sob : Tendsto (fun r ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (Fin.append (s (σ r)) (fun j ↦ -C j)) (Fin.append (x' (σ r)) y)
        (append_im_pos (hx'_im (σ r)) hy_im)) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp (s (σ r)) (x' (σ r)) (hx'_im (σ r)) - ratSolNegLp C y hy_im) ^ 2)
        atTop (𝓝 0) := by
      change Tendsto (fun r ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
        (ratSolNegLp (s (σ₀ (τ r))) (x' (σ₀ (τ r))) (hx'_im (σ₀ (τ r))) -
          ratSolNegLp C y hy_im) ^ 2) atTop (𝓝 0)
      simpa using (hsob'.comp (hσ₀_mono.comp hτ_mono).tendsto_atTop).pow 2
    exact h0.congr fun r ↦ congrArg (· ^ 2) (congrArg _ (ratSolNegLp_sub_eq_append _ _ _ _ _ _))
  have hc_app : ∀ m, Tendsto (fun r ↦ Fin.append (s (σ r)) (fun j ↦ -C j) m) atTop
      (𝓝 (cInf m)) :=
    Fin.addCases (motive := fun m ↦
        Tendsto (fun r ↦ Fin.append (s (σ r)) (fun j ↦ -C j) m) atTop (𝓝 (cInf m)))
      (fun j ↦ by simpa [cInf] using hs_lim' j)
      (fun j ↦ by simp only [cInf, Fin.append_right]; exact tendsto_const_nhds)
  have hz_app : ∀ m, Tendsto (fun r ↦ Fin.append (x' (σ r)) y m) atTop (𝓝 (zInf m)) :=
    Fin.addCases (motive := fun m ↦
        Tendsto (fun r ↦ Fin.append (x' (σ r)) y m) atTop (𝓝 (zInf m)))
      (fun j ↦ by simpa [zInf] using hx_lim' j)
      (fun j ↦ by simp only [zInf, Fin.append_right]; exact tendsto_const_nhds)
  have hlim_sq := tendsto_homSobolevNorm_half_sq
    (fun r ↦ append_im_pos (hx'_im (σ r)) hy_im) hzInf_im hc_app hz_app
  have hzero_norm : MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp cInf zInf hzInf_im) = 0 :=
    sq_eq_zero_iff.mp (tendsto_nhds_unique hlim_sq hlim_sob)
  have h0 := (MeasureTheory.Lp.homSobolevNorm_eq_zero_iff (E := ℝ) (by simp)
    (memHomSobolev_ratSolNegLp (show (0 : ℝ) ≤ 1 / 2 by norm_num) cInf zInf hzInf_im)).mp
    hzero_norm
  have hre : ratSolNegLp cInf zInf hzInf_im = ratSolNegLp (fun k ↦ sInf (ψ₀ k) - C k) y hy_im := by
    rw [show ratSolNegLp cInf zInf hzInf_im =
        ratSolNegLp sInf (fun j ↦ y (φ j)) (fun j ↦ hy_im (φ j)) - ratSolNegLp C y hy_im from
          (ratSolNegLp_sub_eq_append _ _ _ _ _ _).symm,
      ← ratSolNegLp_comp_equiv e sInf (fun j ↦ y (φ j)) (fun j ↦ hy_im (φ j)),
      ratSolNegLp_congr (s₂ := sInf ∘ e) (x₂ := y) (hx₂ := hy_im) rfl
        (funext fun k ↦ by simp [φ, e]),
      ratSolNegLp_sub_same_poles]
    exact ratSolNegLp_congr (funext fun k ↦ by simp [e]) rfl
  have hsInf_eq : ∀ k : Fin N, sInf (ψ₀ k) = C k := fun k ↦ sub_eq_zero.mp <| by
    have hlim0 := lemma_isolated (fun _ k ↦ sInf (ψ₀ k) - C k) (fun _ ↦ y) (fun _ ↦ hy_im)
      (fun _ m ↦ single_le_sum (fun i _ ↦ spinNorm_nonneg (sInf (ψ₀ i) - C i)) (mem_univ m))
      k (fun _ ↦ hMy k) hδy (fun _ m hmk ↦ hy_sep k m hmk.symm)
      (by simp [hre ▸ h0, MeasureTheory.Lp.homSobolevNorm_zero])
    exact tendsto_nhds_unique tendsto_const_nhds hlim0
  refine ⟨σ, φ, hσ₀_mono.comp hτ_mono, hx_lim', fun j ↦ ?_⟩
  have hC : sInf j = C (φ j) := by
    have he := hsInf_eq (φ j)
    rwa [show ψ₀ (φ j) = j from e.apply_symm_apply j] at he
  exact hC ▸ hs_lim' j

/-- Bijection and residue matching corollary (`arXiv:2502.08604`, Appendix C, Corollary `bij`). -/
theorem corollary_bij {N : ℕ} (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ)
    (hx_im : ∀ t j, 0 < (x t j).im) {S_bd : ℝ}
    (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd)
    (v : ℝ) (C : Fin N → Fin 3 → ℂ) (hC_ne : ∀ j, C j ≠ 0)
    (y : Fin N → ℂ) (hy_im : ∀ j, 0 < (y j).im) (hy_inj : Function.Injective y)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolNegLp (s t) (x t) (hx_im t) -
        ratSolNegLp C (fun j ↦ y j + ((v * t : ℝ) : ℂ)) (fun j ↦ by simpa using hy_im j)))
      atTop (𝓝 0)) :
    ∃ (t : ℕ → ℝ) (φ : Equiv.Perm (Fin N)), StrictMono t ∧ Tendsto t atTop atTop ∧
      (∀ j, Tendsto (fun n ↦ x (t n) j - ((v * t n : ℝ) : ℂ)) atTop (𝓝 (y (φ j)))) ∧
      (∀ j, Tendsto (fun n ↦ s (t n) j) atTop (𝓝 (C (φ j)))) := by
  obtain ⟨σ, φ, hσ_mono, hx_lim, hs_lim⟩ := corollary_bij_of_seq (fun n ↦ s (n : ℝ))
    (fun n ↦ x (n : ℝ)) (fun n ↦ hx_im (n : ℝ)) (fun n ↦ hs_bd (n : ℝ))
    v C hC_ne y hy_im hy_inj (fun n ↦ (n : ℝ))
    (hsob.comp tendsto_natCast_atTop_atTop)
  exact ⟨fun r ↦ (σ r : ℝ), φ, Nat.strictMono_cast.comp hσ_mono,
    tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop, hx_lim, hs_lim⟩

/-- `ratSolPerturbLp` version of `corollary_bij`. -/
theorem corollary_bij_ratSolPerturb {N : ℕ} (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ)
    (hx_im : ∀ t j, 0 < (x t j).im) {S_bd : ℝ}
    (hs_bd : ∀ t j, spinNorm (s t j) ≤ S_bd)
    (v : ℝ) (C : Fin N → Fin 3 → ℂ) (hC_ne : ∀ j, C j ≠ 0)
    (y : Fin N → ℂ) (hy_im : ∀ j, 0 < (y j).im) (hy_inj : Function.Injective y)
    (hsob : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm (1 / 2)
      (ratSolPerturbLp (s t) (x t) (hx_im t) -
        ratSolPerturbLp C (fun j ↦ y j + ((v * t : ℝ) : ℂ)) (fun j ↦ by simpa using hy_im j)))
      atTop (𝓝 0)) :
    ∃ (t : ℕ → ℝ) (φ : Equiv.Perm (Fin N)), StrictMono t ∧ Tendsto t atTop atTop ∧
      (∀ j, Tendsto (fun n ↦ x (t n) j - ((v * t n : ℝ) : ℂ)) atTop (𝓝 (y (φ j)))) ∧
      (∀ j, Tendsto (fun n ↦ s (t n) j) atTop (𝓝 (C (φ j)))) :=
  corollary_bij s x hx_im hs_bd v C hC_ne y hy_im hy_inj
    ((homSobolevNorm_ratSolPerturb_sub_tendsto_zero_iff _ _ _ _ _ _).mp hsob)

end Papers.arxiv_2502_08604
