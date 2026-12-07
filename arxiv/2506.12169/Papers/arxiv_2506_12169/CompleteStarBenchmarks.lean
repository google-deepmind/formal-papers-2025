module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12169.MeanFieldCoalescence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Matrix.Normed

/-!
# Complete-Graph Moran Model and Star-Graph Mean-Field Breakdown Benchmarks

This module formalizes the exact complete-graph ($K_n$ Moran model) and star-graph ($K_{1,m}$)
network benchmarks from Sections I, IV, V, and VI of Avena, Capannoli, Garlaschelli, and Hazra,
*Voter model on heterogeneous directed networks* (`arXiv:2506.12169v3`), under standard Lean
axioms.

## Main declarations

* `completeDigraph`, `moranProfile`, `expectedMeetingTimeFrom_completeDigraph`,
  `stationaryMeetingTime_completeDigraph`, `hasReversibleMeanFieldMixing_completeDigraph`,
  `hasDirectedMeanFieldMixing_completeDigraph`, `expectedConsensusTimeFrom_completeDigraph`,
  `tendsto_expectedConsensusTime_completeDigraph_div`,
  `tendsto_expectedConsensusTime_completeDigraph_div_meeting`: unconditional verification on $K_n$
  of reversible and directed mean-field fast-mixing conditions, exact stationary meeting time
  $m_\pi(K_n) = (n - 1)^2 / (2n) \sim n / 2$, exact Moran consensus profile, and asymptotic
  consensus-to-meeting equivalence $\mathbf{E}_u[\tau^u_{\mathrm{cons}}(K_n)] \sim H(u) n \sim
  2 H(u) m_\pi(K_n)$.
* `starDigraph`, `starMeetProfile`, `rwStationaryDist_starDigraph`,
  `maxStationaryMass_starDigraph`, `diagStationaryMass_starDigraph`,
  `not_hasDirectedMeanFieldMixing_starDigraph`, `not_tendsto_diagStationaryMass_starDigraph_zero`,
  `stationaryMeetingTime_starDigraph`, `soodRednerScale_starDigraph`: unconditional star-graph
  evaluation showing hub mass concentration $\pi_{\max} = 1/2$ and
  $\pi_\Delta = 1/4 + 1/(4m) \to 1/4 \ne 0$ (refuting mean-field and Wright--Fisher
  non-concentration conditions) alongside $\Theta(1)$ meeting time
  $m_\pi(K_{1,m}) = (5m - 3)/(4(m + 1)) \to 5/4$ and $\Theta(1)$ Sood--Redner scale
  $\frac{4m}{m + 1} H(u) \to 4 H(u)$.

## Source correspondence

* Section I (`main.tex` lines 655, 715): complete-graph Moran benchmark and star-graph breakdown of
  mean-field and Wright--Fisher conditions while Sood--Redner scaling remains $\Theta(1)$.
* Section IV: complete-graph
  verification of $\mathbf{E}_u[\tau^u_{\mathrm{cons}}] \sim 2 H(u) m_\pi$.
* Section VI (`main.tex` line 1555): star-graph breakdown of $\pi_\Delta \to 0$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology unitInterval

namespace Papers.arxiv_2506_12169

/-! ### Section 3: Complete Graph $K_n$ Benchmark and Exact Consensus-to-Meeting Asymptotics -/

section CompleteDigraph

/-- Complete loopless directed graph $K_n$ on `Fin n` with unit multiplicity between distinct
vertices. -/
def completeDigraph (n : ℕ) : DirectedMultigraph (Fin n) where
  adj x y := if x ≠ y then 1 else 0

theorem isLoopless_completeDigraph (n : ℕ) : (completeDigraph n).IsLoopless :=
  fun x ↦ by simp [completeDigraph]

theorem isSymmetric_completeDigraph (n : ℕ) : (completeDigraph n).IsSymmetric := fun x y ↦ by
  by_cases hxy : x = y
  · subst hxy; simp [completeDigraph]
  · simp [completeDigraph, hxy, Ne.symm hxy]

@[simp] theorem outDeg_completeDigraph (n : ℕ) (x : Fin n) :
    (completeDigraph n).outDeg x = n - 1 := by
  rw [DirectedMultigraph.outDeg_def, Finset.sum_congr rfl fun y _ ↦
    (show (completeDigraph n).adj x y = if y ≠ x then 1 else 0 by
      by_cases h : y = x
      · subst h; simp [completeDigraph]
      · simp [completeDigraph, h, Ne.symm h])]
  rw [Finset.sum_ite, Finset.filter_ne', Finset.sum_const, Finset.sum_const_zero, add_zero,
    Finset.card_erase_of_mem (Finset.mem_univ x), smul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin]

@[simp] theorem inDeg_completeDigraph (n : ℕ) (x : Fin n) :
    (completeDigraph n).inDeg x = n - 1 := by
  rw [DirectedMultigraph.inDeg_def,
    Finset.sum_congr rfl fun y _ ↦ isSymmetric_completeDigraph n y x,
    ← DirectedMultigraph.outDeg_def, outDeg_completeDigraph]

theorem isBiRegular_completeDigraph (n : ℕ) : (completeDigraph n).IsBiRegular (n - 1) :=
  fun x ↦ ⟨outDeg_completeDigraph n x, inDeg_completeDigraph n x⟩

theorem isStronglyConnected_completeDigraph (n : ℕ) :
    (completeDigraph n).IsStronglyConnected := fun x y ↦ by
  by_cases hxy : x = y
  · subst hxy; exact .refl
  · exact .single (by simp [completeDigraph, hxy])

theorem hasPosOutDeg_completeDigraph {n : ℕ} (hn : 2 ≤ n) :
    (completeDigraph n).HasPosOutDeg := fun x ↦ by simp; omega

theorem rwRate_completeDigraph {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) :
    (completeDigraph n).rwRate x y = if x ≠ y then 1 / ((n : ℝ) - 1) else 0 := by
  have hn1 : 1 ≤ n := by omega
  rw [DirectedMultigraph.rwRate_def, outDeg_completeDigraph, completeDigraph, Nat.cast_sub hn1,
    Nat.cast_one]
  by_cases hxy : x ≠ y <;> simp [hxy, one_div]

theorem rwStationaryDist_completeDigraph {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    (completeDigraph n).rwStationaryDist x = 1 / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprob : ProbabilityTheory.IsProbDist (fun _ : Fin n ↦ 1 / (n : ℝ)) :=
    ⟨fun _ ↦ by positivity, by simp [hn0]⟩
  have hstat : ProbabilityTheory.IsStationaryMeasure (completeDigraph n).rwStepMatrix
      (fun _ : Fin n ↦ 1 / (n : ℝ)) := by
    ext y; simp only [Matrix.vecMul, dotProduct, DirectedMultigraph.rwStepMatrix_apply]
    have hsum : ∑ i : Fin n, (1 / (n : ℝ)) * (completeDigraph n).rwRate i y =
        (1 / (n : ℝ)) * ∑ i : Fin n, (if i ≠ y then 1 / ((n : ℝ) - 1) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hiy : i = y
        · subst hiy; simp [rwRate_completeDigraph hn]
        · simp [hiy, rwRate_completeDigraph hn]
    rw [hsum, Finset.sum_ite, Finset.filter_ne', Finset.sum_const, Finset.sum_const_zero,
      add_zero, Finset.card_erase_of_mem (Finset.mem_univ y), nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn0, hn1]
  exact congrFun ((completeDigraph n).eq_rwStationaryDist_of_isStationaryMeasure
    (isStronglyConnected_completeDigraph n) (hasPosOutDeg_completeDigraph hn) hstat hprob).symm x

theorem maxStationaryMass_completeDigraph {n : ℕ} (hn : 2 ≤ n) :
    (completeDigraph n).maxStationaryMass = 1 / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [DirectedMultigraph.maxStationaryMass_eq_sup']
  simp [rwStationaryDist_completeDigraph hn]

theorem diagStationaryMass_completeDigraph {n : ℕ} (hn : 2 ≤ n) :
    (completeDigraph n).diagStationaryMass = 1 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp [DirectedMultigraph.diagStationaryMass_def, rwStationaryDist_completeDigraph hn]
  field_simp [hn0]

theorem maxExitRate_completeDigraph {n : ℕ} (hn : 2 ≤ n) :
    (completeDigraph n).maxExitRate = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [(completeDigraph n).maxExitRate_eq_sup']
  have hexit : ∀ x : Fin n, ∑ y ∈ Finset.univ.erase x, (completeDigraph n).rwRate x y = 1 :=
    fun x ↦ by
      have htot := (completeDigraph n).sum_rwRate_eq_one (hasPosOutDeg_completeDigraph hn) x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), rwRate_completeDigraph hn,
        ite_eq_right (by simp), zero_add] at htot
      exact htot
  simp [hexit]

/-- Continuous-time random-walk mixing time bound on $K_n$ ($n \ge 2$):
$t_{\mathrm{mix}}(K_n) \le \log 4$. -/
theorem rwMixingTime_completeDigraph_le_log_four {n : ℕ} (hn : 2 ≤ n) :
    (completeDigraph n).rwMixingTime ≤ Real.log 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1 / (n : ℝ)
  let E : Matrix (Fin n) (Fin n) ℝ := 1 - J
  have hJJ : J * J = J := by ext i j; simp [J, Matrix.mul_apply]; field_simp [hn0]
  have hEE : E * E = E := by simp [E, sub_mul, mul_sub, hJJ]
  have hEpow : ∀ k : ℕ, 1 ≤ k → E ^ k = E := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact pow_one E
    | succ m _ ih => rw [pow_succ, ih, hEE]
  set c : ℝ := -((n : ℝ) / ((n : ℝ) - 1) * Real.log 4)
  have hQ : Real.log 4 • (completeDigraph n).rwRateMatrix = c • E := by
    rw [(completeDigraph n).rwRateMatrix_eq_rwStepMatrix_sub_one (hasPosOutDeg_completeDigraph hn)]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply_eq,
        DirectedMultigraph.rwStepMatrix_apply, rwRate_completeDigraph hn, ne_eq,
        not_true_eq_false, ↓reduceIte, E, J, Matrix.of_apply, c]
      field_simp [hn0, hn1.ne']; ring
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply_ne hij,
        DirectedMultigraph.rwStepMatrix_apply, rwRate_completeDigraph hn, ne_eq, hij,
        not_false_eq_true, ↓reduceIte, E, J, Matrix.of_apply, c]
      field_simp [hn0, hn1.ne']; ring
  have hexp : NormedSpace.exp (c • E) = J + Real.exp c • E := by
    open scoped Matrix.Norms.Operator in
    have hs1 := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).smul_const J
    open scoped Matrix.Norms.Operator in
    have hs2 := (Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const E
    rw [one_smul] at hs1
    open scoped Matrix.Norms.Operator in
    refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • E)).unique
      ((hs1.add hs2).congr_fun fun k ↦ ?_)
    rcases k with _ | k
    · simp [E]
    · simp [smul_pow, hEpow (k + 1) (by omega), smul_smul]
  refine Matrix.ctmcMixingTime_le_of_forall_le (Real.log_nonneg (by norm_num)) fun ν hν ↦ ?_
  have hvec : ν ᵥ* NormedSpace.exp (Real.log 4 • (completeDigraph n).rwRateMatrix) =
      fun y ↦ 1 / (n : ℝ) + Real.exp c * (ν y - 1 / (n : ℝ)) := by
    rw [hQ, hexp]; ext y
    simp only [Matrix.vecMul, dotProduct, E, J, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
    have h1 : ∑ x : Fin n, ν x * (1 : Matrix (Fin n) (Fin n) ℝ) x y = ν y :=
      congrFun (Matrix.vecMul_one ν) y
    have h2 : ∑ x : Fin n, ν x * (1 / (n : ℝ)) = 1 / (n : ℝ) := by
      rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
    have hexpand : ∀ x : Fin n,
        ν x * (1 / (n : ℝ) + Real.exp c * ((1 : Matrix (Fin n) (Fin n) ℝ) x y - 1 / (n : ℝ))) =
          (1 - Real.exp c) * (ν x * (1 / (n : ℝ))) +
            Real.exp c * (ν x * (1 : Matrix (Fin n) (Fin n) ℝ) x y) := fun _ ↦ by ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]; ring
  have hπ : (completeDigraph n).rwStationaryDist = fun _ ↦ 1 / (n : ℝ) :=
    funext (rwStationaryDist_completeDigraph hn)
  have htv : ProbabilityTheory.tvDistVec
      (ν ᵥ* NormedSpace.exp (Real.log 4 • (completeDigraph n).rwRateMatrix))
      (completeDigraph n).rwStationaryDist =
      Real.exp c * ProbabilityTheory.tvDistVec ν (completeDigraph n).rwStationaryDist := by
    rw [hvec, hπ, ProbabilityTheory.tvDistVec_apply, ProbabilityTheory.tvDistVec_apply]
    have habs : ∀ y : Fin n,
        |(1 / (n : ℝ) + Real.exp c * (ν y - 1 / (n : ℝ))) - 1 / (n : ℝ)| =
          Real.exp c * |ν y - 1 / (n : ℝ)| := fun y ↦ by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos c)]
    simp_rw [habs, ← Finset.mul_sum]; ring
  have hc_le : c ≤ -Real.log 4 := by
    have hge1 : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := (le_div_iff₀ hn1).mpr (by linarith)
    have hlog_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp only [c]; nlinarith
  have hexp_le : Real.exp c ≤ 1 / 4 :=
    (Real.exp_le_exp.mpr hc_le).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num)
  rw [htv]
  have htv_le1 := ProbabilityTheory.tvDistVec_le_one hν
    ((completeDigraph n).isProbDist_rwStationaryDist (isStronglyConnected_completeDigraph n)
      (hasPosOutDeg_completeDigraph hn))
  nlinarith [ProbabilityTheory.tvDistVec_nonneg ν (completeDigraph n).rwStationaryDist,
    Real.exp_pos c]

/-- Exact pairwise meeting time on $K_n$ ($n \ge 2$): $(n - 1) / 2$ for distinct vertices. -/
theorem expectedMeetingTimeFrom_completeDigraph {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) :
    expectedMeetingTimeFrom (completeDigraph n) x y =
      if x = y then 0 else ((n : ℝ) - 1) / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  refine expectedMeetingTimeFrom_eq_of_poisson (isStronglyConnected_completeDigraph n)
    (hasPosOutDeg_completeDigraph hn) (h := fun p ↦ if p.1 = p.2 then 0 else ((n : ℝ) - 1) / 2)
    (fun _ ↦ by simp) (fun u v huv ↦ ?_) x y
  rw [jumpGenerator_pairMeetRate_of_ne _ _ huv]
  have hs1 : ∑ x' : Fin n, (completeDigraph n).rwRate u x' *
      ((if x' = v then 0 else ((n : ℝ) - 1) / 2) -
        (if u = v then 0 else ((n : ℝ) - 1) / 2)) = -1 / 2 := by
    rw [Finset.sum_eq_single v]
    · simp [huv, rwRate_completeDigraph hn]; field_simp [hn1]
    · intro x' _ hx'v; simp [huv, hx'v]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hs2 : ∑ y' : Fin n, (completeDigraph n).rwRate v y' *
      ((if u = y' then 0 else ((n : ℝ) - 1) / 2) -
        (if u = v then 0 else ((n : ℝ) - 1) / 2)) = -1 / 2 := by
    rw [Finset.sum_eq_single u]
    · simp [huv, Ne.symm huv, rwRate_completeDigraph hn]; field_simp [hn1]
    · intro y' _ hy'u; simp [huv, Ne.symm hy'u]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  linarith

/-- Exact stationary mean meeting time on $K_n$ ($n \ge 2$):
$m_\pi(K_n) = \frac{(n - 1)^2}{2n}$. -/
theorem stationaryMeetingTime_completeDigraph {n : ℕ} (hn : 2 ≤ n) :
    stationaryMeetingTime (completeDigraph n) = ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [stationaryMeetingTime_def]
  simp_rw [rwStationaryDist_completeDigraph hn, expectedMeetingTimeFrom_completeDigraph hn]
  have hinner : ∀ x : Fin n,
      (∑ y : Fin n, (1 / (n : ℝ)) * (1 / (n : ℝ)) *
        (if x = y then 0 else ((n : ℝ) - 1) / 2)) =
        ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ) ^ 2) := fun x ↦ by
    have heq : ∀ y : Fin n,
        (1 / (n : ℝ)) * (1 / (n : ℝ)) * (if x = y then 0 else ((n : ℝ) - 1) / 2) =
        if y ≠ x then ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) else 0 := fun y ↦ by
      by_cases hxy : y = x
      · subst hxy; simp
      · simp only [Ne.symm hxy, ↓reduceIte, ne_eq, hxy, not_false_eq_true]; ring
    rw [Finset.sum_congr rfl fun y _ ↦ heq y, Finset.sum_ite, Finset.filter_ne',
      Finset.sum_const, Finset.sum_const_zero, add_zero,
      Finset.card_erase_of_mem (Finset.mem_univ x), nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  simp_rw [hinner]; simp; field_simp [hn0]

/-- Asymptotic growth $m_\pi(K_n) / (n / 2) \to 1$ as $n \to \infty$. -/
theorem tendsto_stationaryMeetingTime_completeDigraph_div :
    Tendsto (fun n : ℕ ↦ stationaryMeetingTime (completeDigraph n) / ((n : ℝ) / 2))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow 2
  rw [show ((1 : ℝ) - 0) ^ 2 = 1 by ring] at h1
  refine h1.congr' ?_
  filter_upwards [Ici_mem_atTop 2] with n (hn : 2 ≤ n)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [stationaryMeetingTime_completeDigraph hn]; field_simp [hn0]

/-- The complete-graph sequence $(K_{n+2})_{n \in \mathbb{N}}$ satisfies the reversible mean-field
condition $t_{\mathrm{mix}} / m_\pi \to 0$. -/
theorem hasReversibleMeanFieldMixing_completeDigraph :
    HasReversibleMeanFieldMixing (fun n ↦ completeDigraph (n + 2)) := by
  rw [hasReversibleMeanFieldMixing_iff]
  refine squeeze_zero (fun n ↦ div_nonneg (completeDigraph (n + 2)).rwMixingTime_nonneg
    (@stationaryMeetingTime_nonneg (Fin (n + 2)) _ _ ⟨⟨0, by omega⟩⟩ _
      (isStronglyConnected_completeDigraph _) (hasPosOutDeg_completeDigraph (by omega))))
    (fun n ↦ ?_)
    (tendsto_const_nhds (x := 8 * Real.log 4).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have hn2 : 2 ≤ n + 2 := by omega
  rw [stationaryMeetingTime_completeDigraph hn2]
  have hm_ge : (((n + 2 : ℕ) : ℝ) / 8) ≤
      (((n + 2 : ℕ) : ℝ) - 1) ^ 2 / (2 * ((n + 2 : ℕ) : ℝ)) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast; rw [le_div_iff₀ (by positivity)]; nlinarith
  calc (completeDigraph (n + 2)).rwMixingTime /
        ((((n + 2 : ℕ) : ℝ) - 1) ^ 2 / (2 * ((n + 2 : ℕ) : ℝ)))
      ≤ Real.log 4 / (((n + 2 : ℕ) : ℝ) / 8) :=
        div_le_div₀ (Real.log_nonneg (by norm_num)) (rwMixingTime_completeDigraph_le_log_four hn2)
          (by positivity) hm_ge
    _ = (8 * Real.log 4) / ((n + 2 : ℕ) : ℝ) := by field_simp

/-- The complete-graph sequence $(K_{n+2})_{n \in \mathbb{N}}$ satisfies the general directed
mean-field condition $(1 + q_{\max}\,t_{\mathrm{mix}})\,\pi_{\max} \to 0$. -/
theorem hasDirectedMeanFieldMixing_completeDigraph :
    HasDirectedMeanFieldMixing (fun n ↦ completeDigraph (n + 2)) := by
  rw [hasDirectedMeanFieldMixing_iff]
  refine squeeze_zero (fun n ↦ by
      have hn2 : 2 ≤ n + 2 := by omega
      rw [maxExitRate_completeDigraph hn2, maxStationaryMass_completeDigraph hn2]
      exact mul_nonneg (by linarith [(completeDigraph (n + 2)).rwMixingTime_nonneg])
        (by positivity))
    (fun n ↦ ?_)
    (tendsto_const_nhds (x := 1 + Real.log 4).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have hn2 : 2 ≤ n + 2 := by omega
  rw [maxExitRate_completeDigraph hn2, maxStationaryMass_completeDigraph hn2, one_mul,
    mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith [rwMixingTime_completeDigraph_le_log_four hn2])
    (by positivity)

/-- Exact Moran / voter consensus time profile on $K_n$ when $k$ vertices hold opinion `true`. -/
def moranProfile (n k : ℕ) : ℝ :=
  if k = 0 ∨ n ≤ k then 0
  else ((n : ℝ) - 1) / (n : ℝ) *
    ((k : ℝ) * (∑ i ∈ Finset.Ico k n, (1 / (i : ℝ))) +
     ((n - k : ℕ) : ℝ) * (∑ i ∈ Finset.Ico (n - k) n, (1 / (i : ℝ))) - 1)

private def moranHalf (n m : ℕ) : ℝ :=
  if m = 0 then 0 else (m : ℝ) * (∑ i ∈ Finset.Ico m n, (1 / (i : ℝ))) - ((n - m : ℕ) : ℝ) / (n : ℝ)

private theorem moranHalf_diff {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    moranHalf n m - moranHalf n (m + 1) =
      1 - 1 / (n : ℝ) - ∑ i ∈ Finset.Ico (m + 1) n, (1 / (i : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [moranHalf, show m ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte]
  rw [Finset.sum_eq_sum_Ico_succ_bot hmn, mul_add, mul_one_div_cancel hm0,
    Nat.cast_sub hmn.le, Nat.cast_sub (by omega : m + 1 ≤ n)]
  push_cast; field_simp [hn0]; ring

private theorem moranHalf_laplacian {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    2 * moranHalf n m - moranHalf n (m + 1) - moranHalf n (m - 1) = 1 / (m : ℝ) := by
  have hd1 := moranHalf_diff hm1 hmn
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : moranHalf n 1 = 1 / (n : ℝ) + ∑ i ∈ Finset.Ico 2 n, (1 / (i : ℝ)) := by
      simp only [moranHalf, one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul,
        Finset.sum_eq_sum_Ico_succ_bot hmn, div_one, Nat.cast_sub hmn.le]
      field_simp [hn0]; ring
    have h0 : moranHalf n 0 = 0 := by simp [moranHalf]
    simp only [Nat.sub_self, Nat.cast_one, div_one, h0]; linarith
  · have hd0 := moranHalf_diff (n := n) (m := m - 1) (by omega) (by omega)
    rw [show m - 1 + 1 = m by omega] at hd0
    have hsplit := Finset.sum_eq_sum_Ico_succ_bot hmn (f := fun i : ℕ ↦ 1 / (i : ℝ))
    linarith

private theorem moranProfile_eq_add_moranHalf {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    moranProfile n k = ((n : ℝ) - 1) / (n : ℝ) * (moranHalf n k + moranHalf n (n - k)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hk0 : k = 0
  · subst hk0; simp [moranProfile, moranHalf]
  · by_cases hkn : k = n
    · subst hkn; simp [moranProfile, moranHalf]
    · have hlt : k < n := lt_of_le_of_ne hk hkn
      simp only [moranProfile, hk0, not_le.mpr hlt, or_self, ↓reduceIte, moranHalf,
        show n - k ≠ 0 by omega]
      congr 1; rw [show n - (n - k) = k by omega, Nat.cast_sub hk]; field_simp [hn0]; ring

/-- **Exact Pointwise Consensus Time on $K_n$** ($n \ge 2$):
$\mathbf{E}_\eta[\tau_{\mathrm{cons}}(K_n)] = \mathrm{moranProfile}\,n\,|\{x : \eta(x) = 1\}|$. -/
theorem expectedConsensusTimeFrom_completeDigraph {n : ℕ} (hn : 2 ≤ n) (η : Fin n → Bool) :
    expectedConsensusTimeFrom (completeDigraph n) η =
      moranProfile n (Finset.univ.filter fun x ↦ η x = true).card := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  let cnt : (Fin n → Bool) → ℕ := fun ξ ↦ (Finset.univ.filter fun x ↦ ξ x = true).card
  refine expectedConsensusTimeFrom_eq_of_poisson (isStronglyConnected_completeDigraph n)
    (hasPosOutDeg_completeDigraph hn) (h := fun ξ ↦ moranProfile n (cnt ξ))
    (by simp [cnt, moranProfile]) (by simp [cnt, moranProfile]) (fun ξ hmono ↦ ?_) η
  set k := cnt ξ
  have hk_le : k ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hall : ξ = allZero := funext fun x ↦ by
      by_cases hx : ξ x = true
      · have hpos : 0 < k := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        omega
      · simpa using hx
    exact hmono (isMonochromatic_iff.mpr (Or.inl hall))
  have hk_lt : k < n := by
    refine lt_of_le_of_ne hk_le fun hkn ↦ hmono (isMonochromatic_iff.mpr (Or.inr ?_))
    have huniv : (Finset.univ.filter fun x ↦ ξ x = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by dsimp only [k, cnt] at hkn; simp only [Finset.card_univ, Fintype.card_fin, hkn, le_rfl])
    exact funext fun x ↦ by
      have hx : x ∈ Finset.univ.filter (fun z ↦ ξ z = true) := huniv.symm ▸ Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
  rw [voterGenerator_eq_sum]
  have hcnt_up : ∀ x y : Fin n, x ≠ y →
      cnt (voterUpdate ξ x y) =
        if ξ x = true ∧ ξ y = false then k - 1
        else if ξ x = false ∧ ξ y = true then k + 1
        else k := fun x y _ ↦ by
    cases hx : ξ x <;> cases hy : ξ y
    · have hsame : voterUpdate ξ x y = ξ := funext fun z ↦ by
        by_cases hzx : z = x
        · subst hzx; simp [hx, hy]
        · simp [hzx]
      simp [hsame, k]
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, and_self]
      have hsub : (Finset.univ.filter fun z ↦ voterUpdate ξ x y z = true) =
          insert x (Finset.univ.filter fun z ↦ ξ z = true) := by
        ext z; by_cases hzx : z = x
        · subst hzx; simp [hy]
        · simp [hzx]
      dsimp only [cnt, k]; rw [hsub, Finset.card_insert_of_notMem (by simp [hx])]
    · simp only [and_self, ↓reduceIte]
      have her : (Finset.univ.filter fun z ↦ voterUpdate ξ x y z = true) =
          (Finset.univ.filter fun z ↦ ξ z = true).erase x := by
        ext z; by_cases hzx : z = x
        · subst hzx; simp [hy]
        · simp [hzx]
      dsimp only [cnt, k]
      rw [her, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)]
    · have hsame : voterUpdate ξ x y = ξ := funext fun z ↦ by
        by_cases hzx : z = x
        · subst hzx; simp [hx, hy]
        · simp [hzx]
      simp [hsame, k]
  let ones := Finset.univ.filter fun z : Fin n ↦ ξ z = true
  let zeros := Finset.univ.filter fun z : Fin n ↦ ξ z = false
  have hzeros_card : zeros.card = n - k := by
    have hcomp : zeros = Finset.univ \ ones := by ext z; cases ξ z <;> simp [ones, zeros]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hrow : ∀ x : Fin n,
      (∑ y : Fin n, (completeDigraph n).rwRate x y *
        (moranProfile n (cnt (voterUpdate ξ x y)) - moranProfile n k)) =
      if ξ x = true then
        ((n - k : ℕ) : ℝ) / ((n : ℝ) - 1) * (moranProfile n (k - 1) - moranProfile n k)
      else
        (k : ℝ) / ((n : ℝ) - 1) * (moranProfile n (k + 1) - moranProfile n k) := fun x ↦ by
    cases hx : ξ x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hterm : ∀ y : Fin n,
          (completeDigraph n).rwRate x y *
            (moranProfile n (cnt (voterUpdate ξ x y)) - moranProfile n k) =
          if y ∈ ones then
            (1 / ((n : ℝ) - 1)) * (moranProfile n (k + 1) - moranProfile n k)
          else 0 := fun y ↦ by
        by_cases hyx : y = x
        · subst hyx; simp [ones, hx, rwRate_completeDigraph hn]
        · rw [rwRate_completeDigraph hn, ite_eq_left (Ne.symm hyx), hcnt_up x y (Ne.symm hyx)]
          cases hy : ξ y <;> simp [ones, hx, hy]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, show ones.card = k from rfl]; ring
    · simp only [↓reduceIte]
      have hterm : ∀ y : Fin n,
          (completeDigraph n).rwRate x y *
            (moranProfile n (cnt (voterUpdate ξ x y)) - moranProfile n k) =
          if y ∈ zeros then
            (1 / ((n : ℝ) - 1)) * (moranProfile n (k - 1) - moranProfile n k)
          else 0 := fun y ↦ by
        by_cases hyx : y = x
        · subst hyx; simp [zeros, hx, rwRate_completeDigraph hn]
        · rw [rwRate_completeDigraph hn, ite_eq_left (Ne.symm hyx), hcnt_up x y (Ne.symm hyx)]
          cases hy : ξ y <;> simp [zeros, hx, hy]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, hzeros_card]; ring
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_ite,
    show (Finset.univ.filter fun x ↦ ξ x = true) = ones from rfl,
    show (Finset.univ.filter fun x ↦ ¬ ξ x = true) = zeros by
      ext z; cases ξ z <;> simp [zeros],
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hzeros_card,
    show ones.card = k from rfl]
  have hlap_k := moranHalf_laplacian hk_pos hk_lt
  have hlap_nk := moranHalf_laplacian (n := n) (m := n - k) (by omega) (by omega)
  rw [moranProfile_eq_add_moranHalf (by omega) hk_le,
    moranProfile_eq_add_moranHalf (by omega) (by omega : k - 1 ≤ n),
    moranProfile_eq_add_moranHalf (by omega) (by omega : k + 1 ≤ n),
    show n - (k - 1) = (n - k) + 1 by omega,
    show n - (k + 1) = (n - k) - 1 by omega]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
  have hsum_lap : 2 * (moranHalf n k + moranHalf n (n - k)) -
      (moranHalf n (k - 1) + moranHalf n (n - k + 1)) -
      (moranHalf n (k + 1) + moranHalf n (n - k - 1)) =
      1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ) := by linarith
  calc -((k : ℝ) * (((n - k : ℕ) : ℝ) / ((n : ℝ) - 1) *
          (((n : ℝ) - 1) / (n : ℝ) * (moranHalf n (k - 1) + moranHalf n (n - k + 1)) -
            ((n : ℝ) - 1) / (n : ℝ) * (moranHalf n k + moranHalf n (n - k)))) +
        ((n - k : ℕ) : ℝ) * ((k : ℝ) / ((n : ℝ) - 1) *
          (((n : ℝ) - 1) / (n : ℝ) * (moranHalf n (k + 1) + moranHalf n (n - k - 1)) -
            ((n : ℝ) - 1) / (n : ℝ) * (moranHalf n k + moranHalf n (n - k)))))
      = ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) *
          (2 * (moranHalf n k + moranHalf n (n - k)) -
            (moranHalf n (k - 1) + moranHalf n (n - k + 1)) -
            (moranHalf n (k + 1) + moranHalf n (n - k - 1))) := by
        field_simp [hn0, hn1]; ring
    _ = ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) *
          (1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ)) := by rw [hsum_lap]
    _ = 1 := by
        rw [Nat.cast_sub hk_le] at hnk_ne ⊢
        field_simp [hn0, hk_ne, hnk_ne]; ring

private theorem harmonic_Ico_bounds {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    -Real.log ((m : ℝ) / (n : ℝ)) ≤ ∑ i ∈ Finset.Ico m n, (1 / (i : ℝ)) ∧
      (∑ i ∈ Finset.Ico m n, (1 / (i : ℝ))) ≤
        1 / (m : ℝ) - Real.log ((m : ℝ) / (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have htel_lo : ∑ i ∈ Finset.Ico m n, (Real.log ((i : ℝ) + 1) - Real.log (i : ℝ)) =
      Real.log (n : ℝ) - Real.log (m : ℝ) := by
    have := Finset.sum_Ico_sub (fun i : ℕ ↦ Real.log (i : ℝ)) hmn.le
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hlo : -Real.log ((m : ℝ) / (n : ℝ)) ≤ ∑ i ∈ Finset.Ico m n, (1 / (i : ℝ)) := by
    rw [Real.log_div hm_pos.ne' hn_pos.ne', neg_sub, ← htel_lo]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_pos : (0 : ℝ) < (i : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hm1.trans (Finset.mem_Ico.mp hi).1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (i : ℝ) + 1) hi_pos)
    rw [Real.log_div (by positivity) hi_pos.ne'] at hlog
    linarith [show ((i : ℝ) + 1) / (i : ℝ) - 1 = 1 / (i : ℝ) by field_simp [hi_pos.ne']; ring]
  have hup : (∑ i ∈ Finset.Ico m n, (1 / (i : ℝ))) ≤
      1 / (m : ℝ) - Real.log ((m : ℝ) / (n : ℝ)) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hmn, Real.log_div hm_pos.ne' hn_pos.ne']
    have htel_hi : ∑ i ∈ Finset.Ico (m + 1) n, (Real.log (i : ℝ) - Real.log ((i : ℝ) - 1)) =
        Real.log ((n - 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hsub := Finset.sum_Ico_sub (fun j : ℕ ↦ Real.log ((j - 1 : ℕ) : ℝ))
        (by omega : m + 1 ≤ n)
      rw [show m + 1 - 1 = m by omega] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := le_trans (by omega : 1 ≤ m + 1) (Finset.mem_Ico.mp hi).1
      rw [show i + 1 - 1 = i by omega, Nat.cast_sub hi1, Nat.cast_one]
    have hsum_le : ∑ i ∈ Finset.Ico (m + 1) n, (1 / (i : ℝ)) ≤
        Real.log ((n - 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← htel_hi]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi2 : 2 ≤ i := by linarith [(Finset.mem_Ico.mp hi).1]
      have hi2r : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
      have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
      have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith
      have hlog := Real.log_le_sub_one_of_pos (div_pos hi1_pos hi_pos)
      rw [Real.log_div hi1_pos.ne' hi_pos.ne'] at hlog
      linarith [show ((i : ℝ) - 1) / (i : ℝ) - 1 = -(1 / (i : ℝ)) by field_simp [hi_pos.ne']; ring]
    have hlog_mono : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1))
        (by exact_mod_cast (by omega : n - 1 ≤ n))
    linarith
  exact ⟨hlo, hup⟩

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Uniform error bound $\bigl|\frac{\mathrm{moranProfile}\,n\,k}{n} - H(k / n)\bigr| \le
\frac{2}{n}$ across all $0 \le k \le n$ ($n \ge 2$). -/
theorem abs_moranProfile_div_sub_voterEntropy_le {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    |moranProfile n k / (n : ℝ) - voterEntropy ((k : ℝ) / (n : ℝ))| ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    suffices (0 : ℝ) ≤ 2 / (n : ℝ) by simpa [moranProfile, voterEntropy_zero] using this
    positivity
  · by_cases hkn : k = n
    · rw [hkn]
      suffices (0 : ℝ) ≤ 2 / (n : ℝ) by
        simpa [moranProfile, div_self hn_pos.ne', voterEntropy_one] using this
      positivity
    · have hk1 : 1 ≤ k := by omega
      have hlt : k < n := lt_of_le_of_ne hk hkn
      have hbk := harmonic_Ico_bounds hk1 hlt
      have hbnk := harmonic_Ico_bounds (n := n) (m := n - k) (by omega) (by omega)
      set p : ℝ := (k : ℝ) / (n : ℝ)
      have hp_pos : 0 < p := div_pos (by positivity) hn_pos
      have h1p_eq : ((n - k : ℕ) : ℝ) / (n : ℝ) = 1 - p := by
        rw [Nat.cast_sub hk]; dsimp [p]; field_simp [hn_pos.ne']
      have h1p_pos : 0 < 1 - p := h1p_eq ▸ div_pos (by exact_mod_cast (by omega : 0 < n - k)) hn_pos
      have hk_mul_lo := mul_le_mul_of_nonneg_left hbk.1 hp_pos.le
      have hk_mul_hi := mul_le_mul_of_nonneg_left hbk.2 hp_pos.le
      have hnk_mul_lo := mul_le_mul_of_nonneg_left hbnk.1 h1p_pos.le
      have hnk_mul_hi := mul_le_mul_of_nonneg_left hbnk.2 h1p_pos.le
      rw [h1p_eq] at hnk_mul_lo hnk_mul_hi
      have hp1 : p * (1 / (k : ℝ)) = 1 / (n : ℝ) := by
        dsimp [p]; field_simp [hn_pos.ne', (by positivity : (k : ℝ) ≠ 0)]
      have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
      have h1p1 : (1 - p) * (1 / ((n - k : ℕ) : ℝ)) = 1 / (n : ℝ) := by
        rw [← h1p_eq, div_mul_div_comm, mul_one, div_mul_cancel_right₀ hnk_ne, one_div]
      rw [mul_sub, hp1] at hk_mul_hi
      rw [mul_sub, h1p1] at hnk_mul_hi
      have hprof : moranProfile n k / (n : ℝ) =
          ((n : ℝ) - 1) / (n : ℝ) *
            (p * (∑ i ∈ Finset.Ico k n, (1 / (i : ℝ))) +
              (1 - p) * (∑ i ∈ Finset.Ico (n - k) n, (1 / (i : ℝ))) - 1 / (n : ℝ)) := by
        simp only [moranProfile, hk0, not_le.mpr hlt, or_self, ↓reduceIte, ← h1p_eq, p]
        field_simp [hn_pos.ne']
      have hH_nn : 0 ≤ voterEntropy p := voterEntropy_nonneg ⟨hp_pos.le, by linarith⟩
      have hH_le1 : voterEntropy p ≤ 1 :=
        (voterEntropy_le_log_two ⟨hp_pos.le, by linarith⟩).trans log_two_le_one
      have h2div : 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
      have hS_lo : voterEntropy p ≤ p * (∑ i ∈ Finset.Ico k n, (1 / (i : ℝ))) +
          (1 - p) * (∑ i ∈ Finset.Ico (n - k) n, (1 / (i : ℝ))) := by
        have h := add_le_add hk_mul_lo hnk_mul_lo
        have hent : voterEntropy p = p * (-Real.log p) + (1 - p) * (-Real.log (1 - p)) := by
          rw [voterEntropy_def]; ring
        linarith
      have hS_hi : p * (∑ i ∈ Finset.Ico k n, (1 / (i : ℝ))) +
          (1 - p) * (∑ i ∈ Finset.Ico (n - k) n, (1 / (i : ℝ))) ≤
          voterEntropy p + 2 / (n : ℝ) := by
        have h := add_le_add hk_mul_hi hnk_mul_hi
        have hent : voterEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
          rw [voterEntropy_def]; ring
        linarith
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hf_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
      have hf_le1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      have hf_eq : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [hprof, abs_le]
      constructor
      · have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hS_lo (1 / (n : ℝ))) hf_nn
        rw [hf_eq] at h1 ⊢
        have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
        have hinvH : (1 / (n : ℝ)) * voterEntropy p ≤ 1 / (n : ℝ) :=
          mul_le_of_le_one_right hinv_nn hH_le1
        have hsq_nn : 0 ≤ (1 / (n : ℝ)) * (1 / (n : ℝ)) := mul_nonneg hinv_nn hinv_nn
        linarith [show (1 - 1 / (n : ℝ)) * (voterEntropy p - 1 / (n : ℝ)) =
          voterEntropy p - (1 / (n : ℝ)) * voterEntropy p - 1 / (n : ℝ) +
            (1 / (n : ℝ)) * (1 / (n : ℝ)) by ring]
      · have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hS_hi (1 / (n : ℝ))) hf_nn
        have hsub_le : voterEntropy p + 2 / (n : ℝ) - 1 / (n : ℝ) =
            voterEntropy p + 1 / (n : ℝ) := by ring
        rw [hsub_le] at h2
        linarith [mul_le_of_le_one_left (by positivity : 0 ≤ voterEntropy p + 1 / (n : ℝ)) hf_le1]

/-- **Exact Complete-Graph Consensus Asymptotics**: for every $u \in [0, 1]$,
$\lim_{n \to \infty} \frac{\mathbf{E}_u[\tau^u_{\mathrm{cons}}(K_n)]}{n} = H(u)$. -/
theorem tendsto_expectedConsensusTime_completeDigraph_div (u : unitInterval) :
    Tendsto (fun n : ℕ ↦ expectedConsensusTime (completeDigraph n) u / (n : ℝ))
      atTop (𝓝 (voterEntropy (u : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuousOn_voterEntropy)
    (ε / 3) (by linarith)
  obtain ⟨δ, hδ, hmod⟩ := huc
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 2 (max (6 / ε) (6 / (ε * δ ^ 2))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_gt : max 2 (max (6 / ε) (6 / (ε * δ ^ 2))) < (n : ℝ) :=
    hN₀.trans_le (by exact_mod_cast hn)
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
    exact_mod_cast this.le
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let cnt : (Fin n → Bool) → ℕ := fun η ↦ (Finset.univ.filter fun x ↦ η x = true).card
  let emp : (Fin n → Bool) → ℝ := fun η ↦ (cnt η : ℝ) / (n : ℝ)
  have hemp_sum : ∀ η : Fin n → Bool, emp η =
      (∑ x : Fin n, ProbabilityTheory.occInd (η x)) / (n : ℝ) := fun η ↦ by
    dsimp [emp, cnt]; congr 1; rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun x _ ↦ by cases η x <;> simp
  have hvar : ∫ η, (emp η - (u : ℝ)) ^ 2 ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u) ≤
      1 / (n : ℝ) := by
    have hexp_sq : ∀ η : Fin n → Bool, (emp η - (u : ℝ)) ^ 2 =
        (1 / (n : ℝ) ^ 2) * ∑ x : Fin n, ∑ y : Fin n,
          (allOnesOn ({x, y} : Finset (Fin n)) η -
            (u : ℝ) * allOnesOn ({x} : Finset (Fin n)) η -
            (u : ℝ) * allOnesOn ({y} : Finset (Fin n)) η + (u : ℝ) ^ 2) := fun η ↦ by
      have hdiff : emp η - (u : ℝ) =
          (1 / (n : ℝ)) * ∑ x : Fin n, (ProbabilityTheory.occInd (η x) - (u : ℝ)) := by
        rw [hemp_sum η, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [hdiff, mul_pow, div_pow, one_pow, sq (∑ x : Fin n, _), Fintype.sum_mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hpair : allOnesOn ({x, y} : Finset (Fin n)) η =
          ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y) := by
        by_cases hxy : x = y
        · subst hxy
          rw [Finset.pair_eq_singleton, allOnesOn_singleton]
          cases η x <;> simp
        · rw [allOnesOn_def, Finset.prod_pair hxy]
      rw [hpair, allOnesOn_singleton, allOnesOn_singleton]; ring
    simp_rw [hexp_sq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hrow : ∀ x : Fin n,
        (∫ a, ∑ y : Fin n, (allOnesOn ({x, y} : Finset (Fin n)) a -
          (u : ℝ) * allOnesOn ({x} : Finset (Fin n)) a -
          (u : ℝ) * allOnesOn ({y} : Finset (Fin n)) a + (u : ℝ) ^ 2)
          ∂ProbabilityTheory.bernoulliHomMeasure (Fin n) u) =
        (u : ℝ) * (1 - (u : ℝ)) := fun x ↦ by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hterm : ∀ y : Fin n,
          (∫ a, (allOnesOn ({x, y} : Finset (Fin n)) a -
            (u : ℝ) * allOnesOn ({x} : Finset (Fin n)) a -
            (u : ℝ) * allOnesOn ({y} : Finset (Fin n)) a + (u : ℝ) ^ 2)
            ∂ProbabilityTheory.bernoulliHomMeasure (Fin n) u) =
          if y = x then (u : ℝ) * (1 - (u : ℝ)) else 0 := fun y ↦ by
        rw [integral_add
            (Integrable.of_finite (f := fun a ↦ allOnesOn {x, y} a -
              (u : ℝ) * allOnesOn {x} a - (u : ℝ) * allOnesOn {y} a))
            (integrable_const _),
          integral_sub
            (Integrable.of_finite (f := fun a ↦ allOnesOn {x, y} a - (u : ℝ) * allOnesOn {x} a))
            (Integrable.of_finite (f := fun a ↦ (u : ℝ) * allOnesOn {y} a)),
          integral_sub (Integrable.of_finite (f := allOnesOn {x, y}))
            (Integrable.of_finite (f := fun a ↦ (u : ℝ) * allOnesOn {x} a)),
          integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
          integral_bernoulliHomMeasure_allOnesOn, integral_bernoulliHomMeasure_allOnesOn,
          integral_bernoulliHomMeasure_allOnesOn]
        by_cases hyx : y = x
        · subst hyx; simp; ring
        · rw [Finset.card_pair (Ne.symm hyx)]; simp [hyx]; ring
      simp_rw [hterm]; simp
    simp_rw [hrow]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hu1 : (u : ℝ) * (1 - (u : ℝ)) ≤ 1 := by
      nlinarith [u.2.1, unitInterval.one_sub_nonneg u]
    calc 1 / (n : ℝ) ^ 2 * ((n : ℝ) * ((u : ℝ) * (1 - (u : ℝ))))
        = ((u : ℝ) * (1 - (u : ℝ))) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hu1 hn_pos.le
  have hpt_bound : ∀ η : Fin n → Bool,
      |moranProfile n (cnt η) / (n : ℝ) - voterEntropy (u : ℝ)| ≤
        (2 / (n : ℝ) + ε / 3) + (2 / δ ^ 2) * (emp η - (u : ℝ)) ^ 2 := fun η ↦ by
    have hk_le : cnt η ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have h1 := abs_moranProfile_div_sub_voterEntropy_le hn2 hk_le
    have hemp_mem : emp η ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hk_le)⟩
    have h2 : |voterEntropy (emp η) - voterEntropy (u : ℝ)| ≤
        ε / 3 + (2 / δ ^ 2) * (emp η - (u : ℝ)) ^ 2 := by
      by_cases hd : |emp η - (u : ℝ)| < δ
      · have hm := hmod (emp η) hemp_mem (u : ℝ) u.2 (by rwa [Real.dist_eq])
        rw [Real.dist_eq] at hm
        linarith [mul_nonneg (by positivity : 0 ≤ 2 / δ ^ 2) (sq_nonneg (emp η - (u : ℝ)))]
      · push Not at hd
        have hsq : δ ^ 2 ≤ (emp η - (u : ℝ)) ^ 2 := by
          have := mul_self_le_mul_self hδ.le hd
          rwa [← sq, ← sq, sq_abs] at this
        have hge2 : 2 ≤ (2 / δ ^ 2) * (emp η - (u : ℝ)) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ 2)]; linarith
        have hH1 : 0 ≤ voterEntropy (emp η) ∧ voterEntropy (emp η) ≤ 1 :=
          ⟨voterEntropy_nonneg hemp_mem, (voterEntropy_le_log_two hemp_mem).trans log_two_le_one⟩
        have hH2 : 0 ≤ voterEntropy (u : ℝ) ∧ voterEntropy (u : ℝ) ≤ 1 :=
          ⟨voterEntropy_nonneg u.2, (voterEntropy_le_log_two u.2).trans log_two_le_one⟩
        have habs2 : |voterEntropy (emp η) - voterEntropy (u : ℝ)| ≤ 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
    calc |moranProfile n (cnt η) / (n : ℝ) - voterEntropy (u : ℝ)|
        ≤ |moranProfile n (cnt η) / (n : ℝ) - voterEntropy (emp η)| +
            |voterEntropy (emp η) - voterEntropy (u : ℝ)| := abs_sub_le _ _ _
      _ ≤ 2 / (n : ℝ) + (ε / 3 + (2 / δ ^ 2) * (emp η - (u : ℝ)) ^ 2) := add_le_add h1 h2
      _ = _ := by ring
  have hexp_eq : expectedConsensusTime (completeDigraph n) u / (n : ℝ) - voterEntropy (u : ℝ) =
      ∫ η, (moranProfile n (cnt η) / (n : ℝ) - voterEntropy (u : ℝ))
        ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u) := by
    have hcons : expectedConsensusTime (completeDigraph n) u =
        ∫ η, moranProfile n (cnt η) ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u) := by
      let w : (Fin n → Bool) → ℝ := fun η ↦ ∏ i, if η i then (u : ℝ) else 1 - (u : ℝ)
      have hsurv : ∀ t : ℝ, consensusSurvival (completeDigraph n) u t =
          ∑ η : Fin n → Bool, w η * consensusSurvivalFrom (completeDigraph n) η t := fun t ↦ by
        rw [consensusSurvival_def, ProbabilityTheory.bernoulliHomMeasure_def,
          ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
      rw [expectedConsensusTime_def,
        show (∫ t in Set.Ioi (0 : ℝ), consensusSurvival (completeDigraph n) u t) =
          ∫ t in Set.Ioi (0 : ℝ), ∑ η : Fin n → Bool,
            w η * consensusSurvivalFrom (completeDigraph n) η t by simp_rw [hsurv],
        integral_finsetSum Finset.univ fun η _ ↦
          (integrableOn_consensusSurvivalFrom (isStronglyConnected_completeDigraph n)
            (hasPosOutDeg_completeDigraph hn2) η).const_mul (w η)]
      simp_rw [integral_const_mul, ← expectedConsensusTimeFrom_def,
        expectedConsensusTimeFrom_completeDigraph hn2]
      rw [ProbabilityTheory.bernoulliHomMeasure_def,
        ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
    rw [hcons, integral_sub Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul, integral_div]
  rw [Real.dist_eq, hexp_eq]
  have : MeasurableSingletonClass (Fin n → Bool) :=
    ⟨fun _ ↦ (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := Fin n)) ▸ trivial⟩
  have hint_abs : |∫ η, (moranProfile n (cnt η) / (n : ℝ) - voterEntropy (u : ℝ))
      ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u)| ≤
      (2 / (n : ℝ) + ε / 3) + (2 / δ ^ 2) *
        ∫ η, (emp η - (u : ℝ)) ^ 2 ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u) := by
    calc |∫ η, (moranProfile n (cnt η) / (n : ℝ) - voterEntropy (u : ℝ))
            ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u)|
        ≤ ∫ η, |moranProfile n (cnt η) / (n : ℝ) - voterEntropy (u : ℝ)|
            ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u) := abs_integral_le_integral_abs
      _ ≤ ∫ η, ((2 / (n : ℝ) + ε / 3) + (2 / δ ^ 2) * (emp η - (u : ℝ)) ^ 2)
            ∂(ProbabilityTheory.bernoulliHomMeasure (Fin n) u) :=
          integral_mono Integrable.of_finite
            ((integrable_const _).add (Integrable.of_finite.const_mul _)) hpt_bound
      _ = _ := by
          rw [integral_add (integrable_const _) (Integrable.of_finite.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  have h1 : 2 / (n : ℝ) < ε / 3 := by
    have : 6 / ε < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) hn_gt)
    rw [div_lt_iff₀ hε] at this
    rw [div_lt_iff₀ hn_pos]; linarith
  have h2 : (2 / δ ^ 2) * (∫ a, (emp a - (u : ℝ)) ^ 2
      ∂ProbabilityTheory.bernoulliHomMeasure (Fin n) u) < ε / 3 := by
    have hn_d : 6 / (ε * δ ^ 2) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_right _ _) hn_gt)
    have hle := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 2 / δ ^ 2)
    have hlt : (2 / δ ^ 2) * (1 / (n : ℝ)) < ε / 3 := by
      rw [div_lt_iff₀ (mul_pos hε (pow_pos hδ 2))] at hn_d
      rw [div_mul_div_comm, mul_one, div_lt_iff₀ (mul_pos (pow_pos hδ 2) hn_pos)]
      nlinarith
    exact hle.trans_lt hlt
  linarith

/-- **Unconditional Complete-Graph Consensus-to-Meeting Equivalence**: for every $u \in (0, 1)$,
$$\lim_{n \to \infty} \frac{\mathbf{E}_u[\tau^u_{\mathrm{cons}}(K_n)]}{2 H(u)\,m_\pi(K_n)} = 1.$$ -/
theorem tendsto_expectedConsensusTime_completeDigraph_div_meeting {u : unitInterval}
    (hu0 : (u : ℝ) ≠ 0) (hu1 : (u : ℝ) ≠ 1) :
    Tendsto (fun n : ℕ ↦ expectedConsensusTime (completeDigraph n) u /
        (2 * voterEntropy (u : ℝ) * stationaryMeetingTime (completeDigraph n)))
      atTop (𝓝 1) := by
  have hH_pos : 0 < voterEntropy (u : ℝ) :=
    voterEntropy_pos ⟨lt_of_le_of_ne u.2.1 (Ne.symm hu0), lt_of_le_of_ne u.2.2 hu1⟩
  have hnum := (tendsto_expectedConsensusTime_completeDigraph_div u).div_const
    (voterEntropy (u : ℝ))
  rw [div_self hH_pos.ne'] at hnum
  have hquot := hnum.div tendsto_stationaryMeetingTime_completeDigraph_div one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ici_mem_atTop 2] with n (hn : 2 ≤ n)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm_ne : stationaryMeetingTime (completeDigraph n) ≠ 0 := by
    rw [stationaryMeetingTime_completeDigraph hn]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  dsimp only [Pi.div_apply]; field_simp [hn0, hH_pos.ne', hm_ne]

end CompleteDigraph

/-! ### Section 4: Star Graph $K_{1,m}$ Benchmark and Mean-Field Breakdown -/

section StarDigraph

/-- Undirected star graph $K_{1,m}$ on `Fin (m + 1)` with hub `0` and `m` leaves `1, ..., m`. -/
def starDigraph (m : ℕ) : DirectedMultigraph (Fin (m + 1)) where
  adj x y := if (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0) then 1 else 0

theorem isLoopless_starDigraph (m : ℕ) : (starDigraph m).IsLoopless :=
  fun x ↦ by simp [starDigraph]

theorem isSymmetric_starDigraph (m : ℕ) : (starDigraph m).IsSymmetric :=
  fun x y ↦ by
    dsimp only [starDigraph]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

@[simp] theorem outDeg_starDigraph_zero (m : ℕ) : (starDigraph m).outDeg 0 = m := by
  rw [DirectedMultigraph.outDeg_def, Finset.sum_congr rfl fun y _ ↦
    (show (starDigraph m).adj 0 y = if y ≠ 0 then 1 else 0 by simp [starDigraph])]
  rw [Finset.sum_ite, Finset.filter_ne', Finset.sum_const, Finset.sum_const_zero, add_zero,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (m + 1))), smul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right]

theorem outDeg_starDigraph_of_ne_zero {m : ℕ} {x : Fin (m + 1)} (hx : x ≠ 0) :
    (starDigraph m).outDeg x = 1 := by
  rw [DirectedMultigraph.outDeg_def]
  simp [starDigraph, hx]

theorem isStronglyConnected_starDigraph (m : ℕ) : (starDigraph m).IsStronglyConnected :=
  fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; exact .refl
    · by_cases hx : x = 0
      · subst hx; exact .single (by simp [starDigraph, Ne.symm hxy])
      · by_cases hy : y = 0
        · subst hy; exact .single (by simp [starDigraph, hx])
        · exact Relation.ReflTransGen.head (b := 0) (by simp [starDigraph, hx])
            (.single (by simp [starDigraph, hy]))

theorem hasPosOutDeg_starDigraph {m : ℕ} (hm : 1 ≤ m) : (starDigraph m).HasPosOutDeg := fun x ↦ by
  by_cases hx : x = 0
  · subst hx; simp; omega
  · rw [outDeg_starDigraph_of_ne_zero hx]; exact Nat.zero_lt_one

theorem rwRate_starDigraph_zero (m : ℕ) (y : Fin (m + 1)) :
    (starDigraph m).rwRate 0 y = if y ≠ 0 then 1 / (m : ℝ) else 0 := by
  rw [DirectedMultigraph.rwRate_def, outDeg_starDigraph_zero, starDigraph]
  by_cases hy : y = 0 <;> simp [hy, one_div]

theorem rwRate_starDigraph_of_ne_zero {m : ℕ} {x : Fin (m + 1)} (hx : x ≠ 0) (y : Fin (m + 1)) :
    (starDigraph m).rwRate x y = if y = 0 then 1 else 0 := by
  rw [DirectedMultigraph.rwRate_def, outDeg_starDigraph_of_ne_zero hx, starDigraph]
  by_cases hy : y = 0 <;> simp [hx, hy]

/-- Exact random-walk stationary distribution on $K_{1,m}$ ($m \ge 1$):
$\pi(0) = 1 / 2$ at the hub and $\pi(x) = 1 / (2 m)$ on each leaf $x \ne 0$. -/
theorem rwStationaryDist_starDigraph {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1)) :
    (starDigraph m).rwStationaryDist x = if x = 0 then 1 / 2 else 1 / (2 * (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  let μ : Fin (m + 1) → ℝ := fun z ↦ if z = 0 then 1 / 2 else 1 / (2 * (m : ℝ))
  have hsum_leaves : ∑ z ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 / (2 * (m : ℝ))) = 1 / 2 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      Fintype.card_fin, add_tsub_cancel_right, nsmul_eq_mul]
    field_simp [hm0]
  have hprob : ProbabilityTheory.IsProbDist μ := ⟨fun z ↦ by dsimp [μ]; split_ifs <;> positivity,
    by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
       have hcongr : ∑ z ∈ Finset.univ.erase (0 : Fin (m + 1)), μ z =
           ∑ z ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 / (2 * (m : ℝ))) :=
         Finset.sum_congr rfl fun z hz ↦ by simp [μ, Finset.ne_of_mem_erase hz]
       rw [hcongr, hsum_leaves]; simp [μ]; ring⟩
  have hstat : ProbabilityTheory.IsStationaryMeasure (starDigraph m).rwStepMatrix μ := by
    ext y; simp only [Matrix.vecMul, dotProduct, DirectedMultigraph.rwStepMatrix_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    by_cases hy : y = 0
    · subst hy
      rw [rwRate_starDigraph_zero, ite_eq_right (by simp), mul_zero, zero_add]
      have hc : ∑ z ∈ Finset.univ.erase (0 : Fin (m + 1)), μ z * (starDigraph m).rwRate z 0 =
          ∑ z ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 / (2 * (m : ℝ))) :=
        Finset.sum_congr rfl fun z hz ↦ by
          have hz0 := Finset.ne_of_mem_erase hz
          simp [μ, hz0, rwRate_starDigraph_of_ne_zero hz0]
      rw [hc, hsum_leaves]; simp [μ]
    · have hc : ∑ z ∈ Finset.univ.erase (0 : Fin (m + 1)), μ z * (starDigraph m).rwRate z y = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          simp [rwRate_starDigraph_of_ne_zero (Finset.ne_of_mem_erase hz), hy]
      rw [hc, add_zero, rwRate_starDigraph_zero, ite_eq_left hy]; simp [μ, hy]; ring
  exact congrFun ((starDigraph m).eq_rwStationaryDist_of_isStationaryMeasure
    (isStronglyConnected_starDigraph m) (hasPosOutDeg_starDigraph hm) hstat hprob).symm x

/-- Hub stationary mass $\pi_{\max}(K_{1,m}) = 1 / 2$ for every $m \ge 1$. -/
theorem maxStationaryMass_starDigraph {m : ℕ} (hm : 1 ≤ m) :
    (starDigraph m).maxStationaryMass = 1 / 2 := by
  rw [DirectedMultigraph.maxStationaryMass_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
  · rw [rwStationaryDist_starDigraph hm]
    split_ifs
    · exact le_rfl
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  · have h0 := Finset.le_sup' (f := (starDigraph m).rwStationaryDist)
      (Finset.mem_univ (0 : Fin (m + 1)))
    rwa [rwStationaryDist_starDigraph hm, ite_eq_left rfl] at h0

/-- Diagonal stationary mass $\pi_\Delta(K_{1,m}) = \frac{1}{4} + \frac{1}{4m}$ for $m \ge 1$. -/
theorem diagStationaryMass_starDigraph {m : ℕ} (hm : 1 ≤ m) :
    (starDigraph m).diagStationaryMass = 1 / 4 + 1 / (4 * (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [DirectedMultigraph.diagStationaryMass_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
  have hc : ∑ x ∈ Finset.univ.erase (0 : Fin (m + 1)), (starDigraph m).rwStationaryDist x ^ 2 =
      ∑ x ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 / (2 * (m : ℝ))) ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by
      simp [rwStationaryDist_starDigraph hm, Finset.ne_of_mem_erase hx]
  rw [hc, rwStationaryDist_starDigraph hm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
    add_tsub_cancel_right, nsmul_eq_mul]
  simp only [↓reduceIte]; field_simp [hm0]; ring

/-- Failure of the directed mean-field condition on $(K_{1,m+1})_{m \in \mathbb{N}}$. -/
theorem not_hasDirectedMeanFieldMixing_starDigraph :
    ¬ HasDirectedMeanFieldMixing (fun m ↦ starDigraph (m + 1)) := fun hmf ↦ by
  have ht := (hmf.tendsto_maxStationaryMass_and_diagStationaryMass
    (fun m ↦ isStronglyConnected_starDigraph (m + 1))
    (fun m ↦ hasPosOutDeg_starDigraph (by omega))).1
  have hconst : (fun m : ℕ ↦ (starDigraph (m + 1)).maxStationaryMass) = fun _ ↦ (1 / 2 : ℝ) :=
    funext fun m ↦ maxStationaryMass_starDigraph (by omega)
  rw [hconst] at ht
  linarith [tendsto_nhds_unique ht tendsto_const_nhds]

/-- Failure of stationary non-concentration $\pi_\Delta \to 0$ on
$(K_{1,m+1})_{m \in \mathbb{N}}$. -/
theorem not_tendsto_diagStationaryMass_starDigraph_zero :
    ¬ Tendsto (fun m : ℕ ↦ (starDigraph (m + 1)).diagStationaryMass) atTop (𝓝 0) := fun ht ↦ by
  have hge : ∀ m : ℕ, (1 / 4 : ℝ) ≤ (starDigraph (m + 1)).diagStationaryMass := fun m ↦ by
    rw [diagStationaryMass_starDigraph (by omega)]
    have : (0 : ℝ) ≤ 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by positivity
    linarith
  linarith [ge_of_tendsto' ht hge]

/-- Exact pairwise meeting-time profile on $K_{1,m}$ ($m \ge 1$):
$(3m - 1) / (2(m + 1))$ for hub-leaf pairs and $2m / (m + 1)$ for distinct leaf pairs. -/
def starMeetProfile (m : ℕ) (p : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  if p.1 = p.2 then 0
  else if p.1 = 0 ∨ p.2 = 0 then (3 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1))
  else 2 * (m : ℝ) / ((m : ℝ) + 1)

/-- Exact evaluation of `expectedMeetingTimeFrom` on $K_{1,m}$ ($m \ge 1$). -/
theorem expectedMeetingTimeFrom_starDigraph {m : ℕ} (hm : 1 ≤ m) (x y : Fin (m + 1)) :
    expectedMeetingTimeFrom (starDigraph m) x y = starMeetProfile m (x, y) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  refine expectedMeetingTimeFrom_eq_of_poisson (isStronglyConnected_starDigraph m)
    (hasPosOutDeg_starDigraph hm) (h := starMeetProfile m)
    (fun _ ↦ by simp [starMeetProfile]) (fun u v huv ↦ ?_) x y
  rw [jumpGenerator_pairMeetRate_of_ne _ _ huv]
  by_cases hu0 : u = 0
  · subst hu0
    have hv0 : v ≠ 0 := Ne.symm huv
    have hs2 : ∑ y' : Fin (m + 1), (starDigraph m).rwRate v y' *
        (starMeetProfile m (0, y') - starMeetProfile m (0, v)) =
        -(3 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) := by
      rw [Finset.sum_eq_single 0]
      · simp [rwRate_starDigraph_of_ne_zero hv0, starMeetProfile, huv]; ring
      · intro y' _ hy'0; simp [rwRate_starDigraph_of_ne_zero hv0, hy'0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hs1 : ∑ x' : Fin (m + 1), (starDigraph m).rwRate 0 x' *
        (starMeetProfile m (x', v) - starMeetProfile m (0, v)) =
        ((m : ℝ) - 3) / (2 * ((m : ℝ) + 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      simp only [rwRate_starDigraph_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul,
        zero_add]
      have hv_mem : v ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
        Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ hv_mem]
      have hrest : ∑ x' ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase v,
          (if x' ≠ 0 then 1 / (m : ℝ) else 0) *
            (starMeetProfile m (x', v) - starMeetProfile m (0, v)) =
          ∑ x' ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase v,
            (1 / (m : ℝ)) * (2 * (m : ℝ) / ((m : ℝ) + 1) -
              (3 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) :=
        Finset.sum_congr rfl fun x' hx' ↦ by
          have hx'v := (Finset.mem_erase.mp hx').1
          have hx'0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1
          simp [hx'0, hx'v, hv0, huv, starMeetProfile]
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hv_mem,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
        add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
      simp only [hv0, not_false_eq_true, ↓reduceIte, starMeetProfile, huv, true_or, zero_sub]
      field_simp [hm0, hm1]; ring
    rw [hs1, hs2]; field_simp [hm1]; ring
  · by_cases hv0 : v = 0
    · subst hv0
      have hs1 : ∑ x' : Fin (m + 1), (starDigraph m).rwRate u x' *
          (starMeetProfile m (x', 0) - starMeetProfile m (u, 0)) =
          -(3 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) := by
        rw [Finset.sum_eq_single 0]
        · simp [rwRate_starDigraph_of_ne_zero hu0, starMeetProfile, hu0]; ring
        · intro x' _ hx'0; simp [rwRate_starDigraph_of_ne_zero hu0, hx'0]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hs2 : ∑ y' : Fin (m + 1), (starDigraph m).rwRate 0 y' *
          (starMeetProfile m (u, y') - starMeetProfile m (u, 0)) =
          ((m : ℝ) - 3) / (2 * ((m : ℝ) + 1)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        simp only [rwRate_starDigraph_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul,
          zero_add]
        have hu_mem : u ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
          Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩
        rw [← Finset.add_sum_erase _ _ hu_mem]
        have hrest : ∑ y' ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase u,
            (if y' ≠ 0 then 1 / (m : ℝ) else 0) *
              (starMeetProfile m (u, y') - starMeetProfile m (u, 0)) =
            ∑ y' ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase u,
              (1 / (m : ℝ)) * (2 * (m : ℝ) / ((m : ℝ) + 1) -
                (3 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) :=
          Finset.sum_congr rfl fun y' hy' ↦ by
            have hy'u := (Finset.mem_erase.mp hy').1
            have hy'0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy').2).1
            simp [hy'0, Ne.symm hy'u, hu0, starMeetProfile]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hu_mem,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
          add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
        simp only [hu0, not_false_eq_true, ↓reduceIte, starMeetProfile, or_true, zero_sub]
        field_simp [hm0, hm1]; ring
      rw [hs1, hs2]; field_simp [hm1]; ring
    · have hs1 : ∑ x' : Fin (m + 1), (starDigraph m).rwRate u x' *
          (starMeetProfile m (x', v) - starMeetProfile m (u, v)) = -1 / 2 := by
        rw [Finset.sum_eq_single 0]
        · simp [rwRate_starDigraph_of_ne_zero hu0, starMeetProfile, hu0, hv0, huv, Ne.symm hv0]
          field_simp [hm1]; ring
        · intro x' _ hx'0; simp [rwRate_starDigraph_of_ne_zero hu0, hx'0]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hs2 : ∑ y' : Fin (m + 1), (starDigraph m).rwRate v y' *
          (starMeetProfile m (u, y') - starMeetProfile m (u, v)) = -1 / 2 := by
        rw [Finset.sum_eq_single 0]
        · simp [rwRate_starDigraph_of_ne_zero hv0, starMeetProfile, hu0, hv0, huv]
          field_simp [hm1]; ring
        · intro y' _ hy'0; simp [rwRate_starDigraph_of_ne_zero hv0, hy'0]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      linarith

/-- Exact stationary mean meeting time on $K_{1,m}$ ($m \ge 1$):
$m_\pi(K_{1,m}) = \frac{5m - 3}{4(m + 1)}$. -/
theorem stationaryMeetingTime_starDigraph {m : ℕ} (hm : 1 ≤ m) :
    stationaryMeetingTime (starDigraph m) = (5 * (m : ℝ) - 3) / (4 * ((m : ℝ) + 1)) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [stationaryMeetingTime_def]
  simp_rw [rwStationaryDist_starDigraph hm, expectedMeetingTimeFrom_starDigraph hm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
  have hrow0 : (∑ y : Fin (m + 1),
      (if (0 : Fin (m + 1)) = 0 then (1 / 2 : ℝ) else 1 / (2 * (m : ℝ))) *
      (if y = 0 then 1 / 2 else 1 / (2 * (m : ℝ))) * starMeetProfile m (0, y)) =
      (3 * (m : ℝ) - 1) / (8 * ((m : ℝ) + 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have hc : ∑ y ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (if (0 : Fin (m + 1)) = 0 then (1 / 2 : ℝ) else 1 / (2 * (m : ℝ))) *
          (if y = 0 then 1 / 2 else 1 / (2 * (m : ℝ))) * starMeetProfile m (0, y) =
        ∑ y ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (1 / 2) * (1 / (2 * (m : ℝ))) * ((3 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hy0 := Finset.ne_of_mem_erase hy
        simp [hy0, Ne.symm hy0, starMeetProfile]
    rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      Fintype.card_fin, add_tsub_cancel_right, nsmul_eq_mul]
    simp only [starMeetProfile, ↓reduceIte]; field_simp [hm0, hm1]; ring
  have hrow_leaf : ∀ x ∈ Finset.univ.erase (0 : Fin (m + 1)),
      (∑ y : Fin (m + 1), (if x = 0 then (1 / 2 : ℝ) else 1 / (2 * (m : ℝ))) *
        (if y = 0 then 1 / 2 else 1 / (2 * (m : ℝ))) * starMeetProfile m (x, y)) =
      (7 * (m : ℝ) - 5) / (8 * (m : ℝ) * ((m : ℝ) + 1)) := fun x hx ↦ by
    have hx0 := Finset.ne_of_mem_erase hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have hx_mem : x ∈ Finset.univ.erase (0 : Fin (m + 1)) := hx
    rw [← Finset.add_sum_erase _ _ hx_mem]
    have hc : ∑ y ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase x,
        (if x = 0 then (1 / 2 : ℝ) else 1 / (2 * (m : ℝ))) *
          (if y = 0 then 1 / 2 else 1 / (2 * (m : ℝ))) * starMeetProfile m (x, y) =
        ∑ y ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase x,
          (1 / (2 * (m : ℝ))) * (1 / (2 * (m : ℝ))) * (2 * (m : ℝ) / ((m : ℝ) + 1)) :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hyx := (Finset.mem_erase.mp hy).1
        have hy0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        simp [hx0, hy0, Ne.symm hyx, starMeetProfile]
    rw [hc, Finset.sum_const, Finset.card_erase_of_mem hx_mem,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
      add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    simp only [hx0, ↓reduceIte, starMeetProfile, or_true]
    field_simp [hm0, hm1]; ring
  rw [hrow0, Finset.sum_congr rfl hrow_leaf, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
    add_tsub_cancel_right, nsmul_eq_mul]
  field_simp [hm0, hm1]; ring

/-- On $K_{1,m}$, $m_\pi(K_{1,m}) \to 5 / 4$ as $m \to \infty$ ($\Theta(1)$ meeting time). -/
theorem tendsto_stationaryMeetingTime_starDigraph :
    Tendsto (fun m : ℕ ↦ stationaryMeetingTime (starDigraph m)) atTop (𝓝 (5 / 4)) := by
  have h1 : Tendsto (fun m : ℕ ↦ (5 - 3 / (m : ℝ)) / (4 * (1 + 1 / (m : ℝ))))
      atTop (𝓝 ((5 - 0) / (4 * (1 + 0)))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
      (tendsto_const_nhds.mul
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)))
      (by norm_num)
  rw [show ((5 : ℝ) - 0) / (4 * (1 + 0)) = 5 / 4 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with m (hm : 1 ≤ m)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [stationaryMeetingTime_starDigraph hm]; field_simp [hm0, hm1]

/-- Exact Sood--Redner consensus scale on $K_{1,m}$ ($m \ge 1$):
$\mathrm{soodRednerScale}\,u\,(\mathrm{outDeg}_{K_{1,m}}) = \frac{4 m}{m + 1} H(u)$. -/
theorem soodRednerScale_starDigraph {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    soodRednerScale u (starDigraph m).outDeg = (4 * (m : ℝ) / ((m : ℝ) + 1)) * voterEntropy u := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hdeg1 : empDegMoment (starDigraph m).outDeg 1 = 2 * (m : ℝ) / ((m : ℝ) + 1) := by
    rw [empDegMoment_def, Fintype.card_fin,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have hc : ∑ x ∈ Finset.univ.erase (0 : Fin (m + 1)), ((starDigraph m).outDeg x : ℝ) ^ 1 =
        ∑ _ ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [outDeg_starDigraph_of_ne_zero (Finset.ne_of_mem_erase hx)]; norm_num
    rw [hc, outDeg_starDigraph_zero, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
      add_tsub_cancel_right, nsmul_eq_mul, pow_one, mul_one, Nat.cast_add, Nat.cast_one]
    ring
  have hdeg2 : empDegMoment (starDigraph m).outDeg 2 = (m : ℝ) := by
    rw [empDegMoment_def, Fintype.card_fin,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have hc : ∑ x ∈ Finset.univ.erase (0 : Fin (m + 1)), ((starDigraph m).outDeg x : ℝ) ^ 2 =
        ∑ _ ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [outDeg_starDigraph_of_ne_zero (Finset.ne_of_mem_erase hx)]; norm_num
    rw [hc, outDeg_starDigraph_zero, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
      add_tsub_cancel_right, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    field_simp [hm1]
  rw [soodRednerScale_def, Fintype.card_fin, hdeg1, hdeg2, Nat.cast_add, Nat.cast_one]
  field_simp [hm0, hm1]; ring

/-- On $K_{1,m}$, the Sood--Redner consensus scale converges to $4 H(u)$ ($\Theta(1)$) as
$m \to \infty$. -/
theorem tendsto_soodRednerScale_starDigraph (u : ℝ) :
    Tendsto (fun m : ℕ ↦ soodRednerScale u (starDigraph m).outDeg)
      atTop (𝓝 (4 * voterEntropy u)) := by
  have h1 : Tendsto (fun m : ℕ ↦ (4 / (1 + 1 / (m : ℝ))) * voterEntropy u)
      atTop (𝓝 ((4 / (1 + 0)) * voterEntropy u)) :=
    (tendsto_const_nhds.div
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      (by norm_num)).mul tendsto_const_nhds
  rw [show (4 : ℝ) / (1 + 0) * voterEntropy u = 4 * voterEntropy u by ring] at h1
  refine h1.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with m (hm : 1 ≤ m)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [soodRednerScale_starDigraph hm]; field_simp [hm0, hm1]

/-- Strict positive lower bound $\pi_\Delta(K_{1,m}) > 1 / 4$ for every $m \ge 1$. -/
theorem diagStationaryMass_starDigraph_gt_quarter {m : ℕ} (hm : 1 ≤ m) :
    1 / 4 < (starDigraph m).diagStationaryMass := by
  rw [diagStationaryMass_starDigraph hm]
  have : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
  linarith

/-- On $K_{1,m}$, the diagonal stationary mass converges to $1 / 4 > 0$ as $m \to \infty$. -/
theorem tendsto_diagStationaryMass_starDigraph :
    Tendsto (fun m : ℕ ↦ (starDigraph m).diagStationaryMass) atTop (𝓝 (1 / 4)) := by
  have h0 : Tendsto (fun m : ℕ ↦ 1 / 4 + 1 / (4 * (m : ℝ))) atTop (𝓝 (1 / 4 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)))
  rw [add_zero] at h0
  exact h0.congr'
    ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ (diagStationaryMass_starDigraph hm).symm)

end StarDigraph


end Papers.arxiv_2506_12169

end
