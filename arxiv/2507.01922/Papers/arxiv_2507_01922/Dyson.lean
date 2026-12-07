module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathilde Gaillard, Ulysse Herbach,
   "Efficient stochastic simulation of gene regulatory networks using hybrid models of
   transcriptional bursting", arXiv:2507.01922 (v3), https://arxiv.org/abs/2507.01922, DOI:
   https://doi.org/10.1007/978-3-032-01436-8_7. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01922.Simulation
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Dyson Jump-Count Operators $Q_m(t)$ and Expectation Identity

This module defines the recursive $m$-jump Dyson operators $(Q_m(t))_{m \ge 0}$ on
`ZeroAtInftyContinuousMap (GeneState n) ℝ` and proves the term-by-term jump-count expectation
identity of Gaillard and Herbach (`arXiv:2507.01922v3`, Section 5, `eq_semigroup`, line 347):

* `continuous_koopmanOp_apply`, `continuous_koopman_jump`: strong continuity of $t \mapsto K_t f$
  and joint continuity of $(u, g) \mapsto K_u J g$.
* `iteratedJumpOp`, `norm_iteratedJumpOp_le`: recursive Dyson operators
  $Q_0(t) = e^{-\lambda t} K_t$ and
  $Q_{m+1}(t) f = \int_0^t \lambda e^{-\lambda u} K_u J Q_m(t - u) f\,du$
  with operator norm bound $\|Q_m(t)\| \le e^{-\lambda t} \frac{(\lambda t)^m}{m!}$.
* `integral_indicator_poissonCount_pdmpState`: the probabilistic Dyson identity
  $\mathbb{E}_{x_0}[\mathbf{1}_{\{N(t) = m\}} f(Y(t), Z(t))] = (Q_m(t) f)(x_0)$ for every
  $m \in \mathbb{N}$, $x_0 \in \mathbb{R}_+^n \times \mathbb{R}_+^n$, $t \ge 0$, and
  $f \in C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$.

## Source correspondence

* `article_simulation.tex` Section 5 (`sec_proof`, lines 346–356): Dyson expansion
  (`eq_semigroup`, line 347) and backward induction over Poisson arrival times.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2507_01922

noncomputable section

namespace BurstyGeneNetwork

variable {n : ℕ} (net : BurstyGeneNetwork n)

/-! ### Strong Continuity of the Koopman Semigroup on $[0, \infty)$ -/

/-- Pointwise evaluation functional $f \mapsto f(x)$ on `ZeroAtInftyContinuousMap`. -/
def evalFunctional (x : GeneState n) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x)

@[simp]
theorem evalFunctional_apply (x : GeneState n) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    evalFunctional x f = f x :=
  LinearMap.mkContinuous_apply _ _ _ f

/-- Global strong continuity $t \mapsto K_t f$ on $\mathbb{R}_{\ge 0}$ for every
$f \in C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$. -/
theorem continuous_koopmanOp_apply (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    Continuous (fun t : ℝ≥0 ↦ net.koopmanOp t f) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhds_nhds.mp (net.tendsto_koopmanOp_zero f) ε hε
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]
  rcases le_total s t with hst | hts
  · obtain ⟨h, rfl⟩ := exists_add_of_le hst
    have hdist : dist h 0 < δ := by
      simpa [NNReal.dist_eq] using ht
    have h0 := hδ hdist
    rw [dist_eq_norm] at h0
    have hfact : net.koopmanOp (s + h) f - net.koopmanOp s f =
        net.koopmanOp s (net.koopmanOp h f - f) := by
      rw [net.koopmanOp_add_apply, map_sub]
    rw [hfact]
    exact ((net.koopmanOp s).le_opNorm _).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (net.norm_koopmanOp_le s)).trans_lt h0)
  · obtain ⟨h, rfl⟩ := exists_add_of_le hts
    have hdist : dist h 0 < δ := by
      simpa [NNReal.dist_eq, add_comm, sub_add_cancel_left] using ht
    have h0 := hδ hdist
    rw [dist_eq_norm, norm_sub_rev] at h0
    have hfact : net.koopmanOp t f - net.koopmanOp (t + h) f =
        net.koopmanOp t (f - net.koopmanOp h f) := by
      rw [net.koopmanOp_add_apply, map_sub]
    rw [hfact]
    exact ((net.koopmanOp t).le_opNorm _).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (net.norm_koopmanOp_le t)).trans_lt h0)

/-- Joint continuity of $(u, g) \mapsto K_u J g$ on $\mathbb{R}_{\ge 0} \times C_0$. -/
theorem continuous_koopman_jump :
    Continuous (fun p : ℝ≥0 × ZeroAtInftyContinuousMap (GeneState n) ℝ ↦
      net.koopmanOp p.1 (net.jumpOp p.2)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨u₀, g₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (net.continuous_koopmanOp_apply (net.jumpOp g₀)).continuousAt
      (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun ⟨u, g⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hu_lt : dist u u₀ < δ₁ := (lt_min_iff.mp hdist.1).1
  have hg_lt : dist g g₀ < ε / 2 := (lt_min_iff.mp hdist.2).2
  have h1 : dist (net.koopmanOp u (net.jumpOp g)) (net.koopmanOp u (net.jumpOp g₀)) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub, ← map_sub]
    calc
      ‖net.koopmanOp u (net.jumpOp (g - g₀))‖
        ≤ ‖net.koopmanOp u‖ * ‖net.jumpOp (g - g₀)‖ := (net.koopmanOp u).le_opNorm _
      _ ≤ 1 * (‖net.jumpOp‖ * ‖g - g₀‖) :=
          mul_le_mul (net.norm_koopmanOp_le u) ((net.jumpOp).le_opNorm _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖g - g₀‖) := by gcongr; exact net.norm_jumpOp_le
      _ = dist g g₀ := by simp [dist_eq_norm]
      _ < ε / 2 := hg_lt
  have h2 : dist (net.koopmanOp u (net.jumpOp g₀)) (net.koopmanOp u₀ (net.jumpOp g₀)) < ε / 2 :=
    hδ₁ hu_lt
  rw [← add_halves ε]
  exact (dist_triangle _ (net.koopmanOp u (net.jumpOp g₀)) _).trans_lt (add_lt_add h1 h2)

/-! ### Recursive Dyson Jump-Count Operators $Q_m(t)$ -/

private lemma integral_pow_sub_left (t : ℝ) (m : ℕ) :
    ∫ u in (0 : ℝ)..t, (t - u) ^ m = t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ m) t (a := 0) (b := t)
  simp only [sub_zero, sub_self] at hsub
  rw [hsub, integral_pow]
  simp

private lemma continuous_parametric_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ≥0 → ℝ → E) (hΦ : Continuous (Function.uncurry Φ)) :
    Continuous (fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(t : ℝ), Φ t u) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set T : ℝ := (t₀ : ℝ) + 1
  have hT_pos : 0 < T := by positivity
  set K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Ψ : ℝ × ℝ → E := fun p ↦ Φ p.1.toNNReal p.2
  have hΨ_cont : Continuous Ψ :=
    hΦ.comp (continuous_real_toNNReal.prodMap continuous_id)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hΨ_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hΨ_uc : UniformContinuousOn Ψ K :=
    hK_comp.uniformContinuousOn_of_continuous hΨ_cont.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hΨ_uc
    (ε / (3 * (T + 1))) (by positivity)
  set δ : ℝ := min 1 (min δ₁ (ε / (3 * (M + 1))))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [NNReal.dist_eq] at ht
  have ht_lt1 : |(t : ℝ) - (t₀ : ℝ)| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_lt_d1 : |(t : ℝ) - (t₀ : ℝ)| < δ₁ :=
    lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht_lt_M : |(t : ℝ) - (t₀ : ℝ)| < ε / (3 * (M + 1)) :=
    lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  have ht_le_T : (t : ℝ) ≤ T := by
    have := (abs_lt.mp ht_lt1).2
    dsimp only [T]
    linarith
  have ht0_le_T : (t₀ : ℝ) ≤ T := by dsimp only [T]; linarith
  have hint_t : IntervalIntegrable (Φ t) volume 0 (t : ℝ) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (t : ℝ)
  have hint_t₀ : IntervalIntegrable (Φ t₀) volume 0 (t₀ : ℝ) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (t₀ : ℝ)
  have hint_t_t₀ : IntervalIntegrable (Φ t) volume 0 (t₀ : ℝ) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (t₀ : ℝ)
  have hint_t₀_t : IntervalIntegrable (Φ t) volume (t₀ : ℝ) (t : ℝ) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (t₀ : ℝ) (t : ℝ)
  have hsplit :
      (∫ u in (0 : ℝ)..(t : ℝ), Φ t u) - (∫ u in (0 : ℝ)..(t₀ : ℝ), Φ t₀ u) =
        (∫ u in (0 : ℝ)..(t₀ : ℝ), (Φ t u - Φ t₀ u)) + (∫ u in (t₀ : ℝ)..(t : ℝ), Φ t u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_t_t₀ hint_t₀_t,
      intervalIntegral.integral_sub hint_t_t₀ hint_t₀]
    abel
  rw [dist_eq_norm, hsplit]
  have hnorm1 : ‖∫ u in (0 : ℝ)..(t₀ : ℝ), (Φ t u - Φ t₀ u)‖ ≤ ε / 3 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (C := ε / (3 * (T + 1))) (ae_of_all _ fun u hu ↦ ?_)).trans ?_
    · rw [Set.uIoc_of_le t₀.coe_nonneg] at hu
      have hp1 : ((t : ℝ), u) ∈ K := ⟨⟨t.coe_nonneg, ht_le_T⟩, ⟨hu.1.le, hu.2.trans ht0_le_T⟩⟩
      have hp2 : ((t₀ : ℝ), u) ∈ K := ⟨⟨t₀.coe_nonneg, ht0_le_T⟩, ⟨hu.1.le, hu.2.trans ht0_le_T⟩⟩
      have hdp : dist ((t : ℝ), u) ((t₀ : ℝ), u) < δ₁ := by
        simpa [Prod.dist_eq, Real.dist_eq] using ht_lt_d1
      have hclose := hδ₁ ((t : ℝ), u) hp1 ((t₀ : ℝ), u) hp2 hdp
      simpa [Ψ, Real.toNNReal_coe, dist_eq_norm] using hclose.le
    · rw [sub_zero, abs_of_nonneg t₀.coe_nonneg]
      calc
        ε / (3 * (T + 1)) * (t₀ : ℝ) ≤ ε / (3 * (T + 1)) * (T + 1) := by
          gcongr; linarith
        _ = ε / 3 := by
          have hne : (3 : ℝ) * (T + 1) ≠ 0 := by positivity
          field_simp [hne]
  have hnorm2 : ‖∫ u in (t₀ : ℝ)..(t : ℝ), Φ t u‖ ≤ ε / 3 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := M)
      (ae_of_all _ fun u hu ↦ ?_)).trans ?_
    · have hu_Icc : u ∈ Set.Icc 0 T := by
        rcases Set.mem_uIoc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨t₀.coe_nonneg.trans h1.le, h2.trans ht_le_T⟩
        · exact ⟨t.coe_nonneg.trans h1.le, h2.trans ht0_le_T⟩
      have hp : ((t : ℝ), u) ∈ K := ⟨⟨t.coe_nonneg, ht_le_T⟩, hu_Icc⟩
      have h1 : ‖Ψ ((t : ℝ), u)‖ ≤ M₀ := hM₀ ((t : ℝ), u) hp
      simp only [Ψ, Real.toNNReal_coe] at h1
      exact h1.trans (le_max_left M₀ 0)
    · calc
        M * |(t : ℝ) - (t₀ : ℝ)| ≤ M * (ε / (3 * (M + 1))) :=
          mul_le_mul_of_nonneg_left ht_lt_M.le hM_nonneg
        _ ≤ (M + 1) * (ε / (3 * (M + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 3 := by
          have hne : (3 : ℝ) * (M + 1) ≠ 0 := by positivity
          field_simp [hne]
  calc
    ‖(∫ u in (0 : ℝ)..(t₀ : ℝ), (Φ t u - Φ t₀ u)) + (∫ u in (t₀ : ℝ)..(t : ℝ), Φ t u)‖
      ≤ ‖∫ u in (0 : ℝ)..(t₀ : ℝ), (Φ t u - Φ t₀ u)‖ + ‖∫ u in (t₀ : ℝ)..(t : ℝ), Φ t u‖ :=
        norm_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hnorm1 hnorm2
    _ < ε := by linarith

private structure DysonTerm (m : ℕ) where
  op : ℝ≥0 →
    ZeroAtInftyContinuousMap (GeneState n) ℝ →L[ℝ]
      ZeroAtInftyContinuousMap (GeneState n) ℝ
  cont : ∀ f : ZeroAtInftyContinuousMap (GeneState n) ℝ, Continuous (fun t : ℝ≥0 ↦ op t f)
  norm_le : ∀ t : ℝ≥0,
    ‖op t‖ ≤ Real.exp (-net.rateBound * (t : ℝ)) * (net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ)

private def dysonTermRec : ∀ m : ℕ, DysonTerm net m
  | 0 =>
    { op := fun t ↦ Real.exp (-net.rateBound * (t : ℝ)) • net.koopmanOp t
      cont := fun f ↦ by
        have h1 : Continuous (fun t : ℝ≥0 ↦ Real.exp (-net.rateBound * (t : ℝ))) := by fun_prop
        exact h1.smul (net.continuous_koopmanOp_apply f)
      norm_le := fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (net.norm_koopmanOp_le t) }
  | m + 1 =>
    let prev := dysonTermRec m
    let Φ : ZeroAtInftyContinuousMap (GeneState n) ℝ → ℝ≥0 → ℝ →
        ZeroAtInftyContinuousMap (GeneState n) ℝ := fun f t u ↦
      (net.rateBound * Real.exp (-net.rateBound * u)) •
        net.koopmanOp u.toNNReal (net.jumpOp (prev.op (t - u.toNNReal) f))
    have hΦ_cont : ∀ f, Continuous (Function.uncurry (Φ f)) := fun f ↦ by
      have h1 : Continuous (fun p : ℝ≥0 × ℝ ↦ net.rateBound * Real.exp (-net.rateBound * p.2)) := by
        fun_prop
      have h2 : Continuous (fun p : ℝ≥0 × ℝ ↦ p.1 - p.2.toNNReal) :=
        continuous_fst.sub (continuous_real_toNNReal.comp continuous_snd)
      exact h1.smul (net.continuous_koopman_jump.comp
        ((continuous_real_toNNReal.comp continuous_snd).prodMk ((prev.cont f).comp h2)))
    let linOp : ℝ≥0 →
        ZeroAtInftyContinuousMap (GeneState n) ℝ →ₗ[ℝ]
          ZeroAtInftyContinuousMap (GeneState n) ℝ := fun t ↦
      { toFun := fun f ↦ ∫ u in (0 : ℝ)..(t : ℝ), Φ f t u
        map_add' := fun f g ↦ by
          have hadd : Φ (f + g) t = fun u ↦ Φ f t u + Φ g t u := by
            funext u; simp [Φ, map_add, smul_add]
          rw [hadd]
          exact intervalIntegral.integral_add
            ((hΦ_cont f).comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 t)
            ((hΦ_cont g).comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 t)
        map_smul' := fun c f ↦ by
          have hsmul : Φ (c • f) t = fun u ↦ c • Φ f t u := by
            funext u; simp [Φ, map_smul, smul_comm c]
          rw [hsmul]
          exact intervalIntegral.integral_smul c (Φ f t) }
    have hbound_op : ∀ (t : ℝ≥0) (f : ZeroAtInftyContinuousMap (GeneState n) ℝ),
        ‖linOp t f‖ ≤
          (Real.exp (-net.rateBound * (t : ℝ)) *
            (net.rateBound * (t : ℝ)) ^ (m + 1) / ((m + 1) ! : ℝ)) * ‖f‖ := by
      intro t f
      have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (t : ℝ),
          ‖Φ f t u‖ ≤
            (Real.exp (-net.rateBound * (t : ℝ)) * net.rateBound ^ (m + 1) / (m ! : ℝ) *
              ‖f‖) * ((t : ℝ) - u) ^ m := by
        intro u hu
        dsimp only [Φ]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg net.rateBound_pos.le (Real.exp_nonneg _))]
        have hkj :
            ‖net.koopmanOp u.toNNReal (net.jumpOp (prev.op (t - u.toNNReal) f))‖ ≤
              ‖prev.op (t - u.toNNReal) f‖ := by
          calc
            ‖net.koopmanOp u.toNNReal (net.jumpOp (prev.op (t - u.toNNReal) f))‖
              ≤ ‖net.koopmanOp u.toNNReal‖ * ‖net.jumpOp (prev.op (t - u.toNNReal) f)‖ :=
                (net.koopmanOp u.toNNReal).le_opNorm _
            _ ≤ 1 * (‖net.jumpOp‖ * ‖prev.op (t - u.toNNReal) f‖) :=
                mul_le_mul (net.norm_koopmanOp_le _) ((net.jumpOp).le_opNorm _)
                  (norm_nonneg _) zero_le_one
            _ ≤ 1 * (1 * ‖prev.op (t - u.toNNReal) f‖) := by
                gcongr; exact net.norm_jumpOp_le
            _ = ‖prev.op (t - u.toNNReal) f‖ := by ring
        have hop :
            ‖prev.op (t - u.toNNReal) f‖ ≤
              (Real.exp (-net.rateBound * ((t - u.toNNReal : ℝ≥0) : ℝ)) *
                (net.rateBound * ((t - u.toNNReal : ℝ≥0) : ℝ)) ^ m / (m ! : ℝ)) * ‖f‖ :=
          ((prev.op _).le_opNorm f).trans
            (mul_le_mul_of_nonneg_right (prev.norm_le _) (norm_nonneg f))
        have hu_le : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
        have hsub_coe : ((t - u.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - u := by
          rw [NNReal.coe_sub hu_le, Real.coe_toNNReal u hu.1.le]
        rw [hsub_coe] at hop
        calc
          net.rateBound * Real.exp (-net.rateBound * u) *
              ‖net.koopmanOp u.toNNReal (net.jumpOp (prev.op (t - u.toNNReal) f))‖
            ≤ net.rateBound * Real.exp (-net.rateBound * u) *
                ((Real.exp (-net.rateBound * ((t : ℝ) - u)) *
                  (net.rateBound * ((t : ℝ) - u)) ^ m / (m ! : ℝ)) * ‖f‖) :=
              mul_le_mul_of_nonneg_left (hkj.trans hop)
                (mul_nonneg net.rateBound_pos.le (Real.exp_nonneg _))
          _ = (Real.exp (-net.rateBound * u) * Real.exp (-net.rateBound * ((t : ℝ) - u))) *
                (net.rateBound * (net.rateBound * ((t : ℝ) - u)) ^ m / (m ! : ℝ) * ‖f‖) := by
              ring
          _ = Real.exp (-net.rateBound * (t : ℝ)) *
                (net.rateBound * (net.rateBound * ((t : ℝ) - u)) ^ m / (m ! : ℝ) * ‖f‖) := by
              rw [← Real.exp_add]
              congr 2
              ring
          _ = (Real.exp (-net.rateBound * (t : ℝ)) * net.rateBound ^ (m + 1) / (m ! : ℝ) *
                ‖f‖) * ((t : ℝ) - u) ^ m := by
              rw [mul_pow, pow_succ']
              ring
      have hint_rhs :
          IntervalIntegrable
            (fun u : ℝ ↦
              (Real.exp (-net.rateBound * (t : ℝ)) * net.rateBound ^ (m + 1) / (m ! : ℝ) *
                ‖f‖) * ((t : ℝ) - u) ^ m)
            volume 0 (t : ℝ) :=
        Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)
      refine (intervalIntegral.norm_integral_le_of_norm_le t.coe_nonneg
        (ae_of_all _ hbound) hint_rhs).trans ?_
      rw [intervalIntegral.integral_const_mul, integral_pow_sub_left,
        Nat.factorial_succ, Nat.cast_mul, mul_pow]
      have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hle :
          (Real.exp (-net.rateBound * (t : ℝ)) * net.rateBound ^ (m + 1) / (m ! : ℝ) * ‖f‖) *
            ((t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
          Real.exp (-net.rateBound * (t : ℝ)) *
            (net.rateBound ^ (m + 1) * (t : ℝ) ^ (m + 1)) /
            (((m + 1 : ℕ) : ℝ) * (m ! : ℝ)) * ‖f‖ := by
        field_simp [hm_ne, hm1_ne]
      exact le_of_eq hle
    { op := fun t ↦
        LinearMap.mkContinuous (linOp t)
          (Real.exp (-net.rateBound * (t : ℝ)) *
            (net.rateBound * (t : ℝ)) ^ (m + 1) / ((m + 1) ! : ℝ))
          (hbound_op t)
      cont := fun f ↦ by
        have heq :
            (fun t : ℝ≥0 ↦
              LinearMap.mkContinuous (linOp t)
                (Real.exp (-net.rateBound * (t : ℝ)) *
                  (net.rateBound * (t : ℝ)) ^ (m + 1) / ((m + 1) ! : ℝ))
                (hbound_op t) f) =
              fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(t : ℝ), Φ f t u :=
          rfl
        rw [heq]
        exact continuous_parametric_intervalIntegral (Φ f) (hΦ_cont f)
      norm_le := fun t ↦
        LinearMap.mkContinuous_norm_le _
          (div_nonneg
            (mul_nonneg (Real.exp_nonneg _)
              (pow_nonneg (mul_nonneg net.rateBound_pos.le t.coe_nonneg) _))
            (Nat.cast_nonneg _)) _ }

/-- The $m$-jump Dyson operator $Q_m(t)$ on $C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$
(`eq_semigroup`, line 347). -/
def iteratedJumpOp (m : ℕ) (t : ℝ≥0) :
    ZeroAtInftyContinuousMap (GeneState n) ℝ →L[ℝ]
      ZeroAtInftyContinuousMap (GeneState n) ℝ :=
  (dysonTermRec net m).op t

theorem iteratedJumpOp_zero (t : ℝ≥0) :
    net.iteratedJumpOp 0 t = Real.exp (-net.rateBound * (t : ℝ)) • net.koopmanOp t := by
  unfold iteratedJumpOp dysonTermRec
  rfl

theorem iteratedJumpOp_succ_apply (m : ℕ) (t : ℝ≥0)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    net.iteratedJumpOp (m + 1) t f =
      ∫ u in (0 : ℝ)..(t : ℝ),
        (net.rateBound * Real.exp (-net.rateBound * u)) •
          net.koopmanOp u.toNNReal (net.jumpOp (net.iteratedJumpOp m (t - u.toNNReal) f)) := by
  simp only [iteratedJumpOp, dysonTermRec, LinearMap.mkContinuous_apply]
  rfl

theorem continuous_iteratedJumpOp_apply (m : ℕ)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    Continuous (fun t : ℝ≥0 ↦ net.iteratedJumpOp m t f) :=
  (dysonTermRec net m).cont f

theorem norm_iteratedJumpOp_le (m : ℕ) (t : ℝ≥0) :
    ‖net.iteratedJumpOp m t‖ ≤
      Real.exp (-net.rateBound * (t : ℝ)) * (net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ) :=
  (dysonTermRec net m).norm_le t

theorem norm_iteratedJumpOp_le_one (m : ℕ) (t : ℝ≥0) :
    ‖net.iteratedJumpOp m t‖ ≤ 1 := by
  have hx : 0 ≤ net.rateBound * (t : ℝ) := mul_nonneg net.rateBound_pos.le t.coe_nonneg
  have hterm : (net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ) ≤ Real.exp (net.rateBound * (t : ℝ)) :=
    Real.pow_div_factorial_le_exp (net.rateBound * (t : ℝ)) hx m
  calc
    ‖net.iteratedJumpOp m t‖
      ≤ Real.exp (-net.rateBound * (t : ℝ)) * (net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ) :=
        net.norm_iteratedJumpOp_le m t
    _ = Real.exp (-net.rateBound * (t : ℝ)) * ((net.rateBound * (t : ℝ)) ^ m / (m ! : ℝ)) := by
        ring
    _ ≤ Real.exp (-net.rateBound * (t : ℝ)) * Real.exp (net.rateBound * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hterm (Real.exp_nonneg _)
    _ = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

/-! ### Probabilistic Dyson Representation `𝔼[1_{N(t) = m} f(Y(t), Z(t))] = Q_m(t) f` -/

private lemma measurable_chainState (x₀ : GeneState n) (k : ℕ) :
    Measurable (net.chainState x₀ k) := by
  induction k with
  | zero =>
    have heq : net.chainState x₀ 0 = fun _ : SimSample n ↦ x₀ :=
      funext fun ω ↦ net.chainState_zero x₀ ω
    rw [heq]
    exact measurable_const
  | succ k ih =>
    have heq : net.chainState x₀ (k + 1) =
        fun ω : SimSample n ↦
          net.stepState (net.chainState x₀ k ω) (net.interArrival k ω, ω.2.1 k, ω.2.2 k) :=
      funext fun ω ↦ net.chainState_succ x₀ k ω
    have hint_k : Measurable (net.interArrival k) := by
      have h1 : net.interArrival k = fun ω : SimSample n ↦ ω.1 k / net.rateBoundNNReal :=
        funext fun ω ↦ net.interArrival_def k ω
      rw [h1]
      exact ((measurable_pi_apply k).comp measurable_fst).div_const _
    have harg : Measurable (fun ω : SimSample n ↦
        (net.chainState x₀ k ω, (net.interArrival k ω, ω.2.1 k, ω.2.2 k))) :=
      ih.prodMk (hint_k.prodMk
        (((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))))
    rw [heq]
    exact net.measurable_stepState.comp harg

private lemma measurable_poissonCount (t : ℝ≥0) :
    Measurable (net.poissonCount t) := by
  have heq : net.poissonCount t =
      ProbabilityTheory.poissonCountingProcess net.rateBoundNNReal t ∘ Prod.fst :=
    funext fun ω ↦ net.poissonCount_def t ω
  rw [heq]
  exact (ProbabilityTheory.measurable_poissonCountingProcess _ t).comp measurable_fst

private lemma measurable_pdmpState (x₀ : GeneState n) (t : ℝ≥0) :
    Measurable (net.pdmpState x₀ t) := by
  let _ : MeasurableSpace ℕ := ⊤
  have hcount : Measurable (net.poissonCount t) := net.measurable_poissonCount t
  have hjump : ∀ k : ℕ, Measurable (net.jumpTime k) := fun k ↦ by
    have heq : net.jumpTime k = fun ω : SimSample n ↦
        ∑ j ∈ Finset.range k, ω.1 j / net.rateBoundNNReal := by
      funext ω
      rw [net.jumpTime_def]
      simp only [net.interArrival_def]
    rw [heq]
    exact Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).div_const _
  have hpair : Measurable (fun ω : SimSample n ↦
      (net.chainState x₀ (net.poissonCount t ω) ω, t - net.jumpTime (net.poissonCount t ω) ω)) := by
    refine Measurable.prodMk ?_ (measurable_const.sub ?_)
    · exact (measurable_from_prod_countable_right
          (f := fun p : ℕ × SimSample n ↦ net.chainState x₀ p.1 p.2)
          (fun k : ℕ ↦ net.measurable_chainState x₀ k)).comp
        (hcount.prodMk measurable_id)
    · exact (measurable_from_prod_countable_right
          (f := fun p : ℕ × SimSample n ↦ net.jumpTime p.1 p.2) hjump).comp
        (hcount.prodMk measurable_id)
  have heq : net.pdmpState x₀ t =
      (fun p : GeneState n × ℝ≥0 ↦ net.flow p.1 p.2) ∘
        (fun ω : SimSample n ↦
          (net.chainState x₀ (net.poissonCount t ω) ω,
            t - net.jumpTime (net.poissonCount t ω) ω)) :=
    funext fun ω ↦ net.pdmpState_def x₀ t ω
  rw [heq]
  exact net.continuous_flow.measurable.comp hpair

private lemma arrival_eq_sum_range' (k : ℕ) (w : ℕ → ℝ≥0) :
    TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k w = ∑ j ∈ Finset.range k, w j := by
  induction k with
  | zero => simp
  | succ k ih => simp [TauCeti.Probability.arrival_succ, ih, Finset.sum_range_succ]

/-- Term-by-term Dyson expectation identity (`eq_semigroup`, line 347):
$\mathbb{E}_{x_0}[\mathbf{1}_{\{N(t) = m\}} f(Y(t), Z(t))] = (Q_m(t) f)(x_0)$. -/
theorem integral_indicator_poissonCount_pdmpState (m : ℕ) (x₀ : GeneState n) (t : ℝ≥0)
    (f : ZeroAtInftyContinuousMap (GeneState n) ℝ) :
    ∫ ω : SimSample n,
        {ω' : SimSample n | net.poissonCount t ω' = m}.indicator
          (fun ω' ↦ f (net.pdmpState x₀ t ω')) ω ∂simMeasure n =
      net.iteratedJumpOp m t f x₀ := by
  let _ : MeasurableSpace ℕ := ⊤
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure net.rateBound) :=
    isProbabilityMeasure_expMeasure net.rateBound_pos
  induction m generalizing x₀ t with
  | zero =>
    have hfst : MeasurePreserving (Prod.fst : SimSample n → ℕ → ℝ≥0)
        (simMeasure n) ProbabilityTheory.unitExpSeqLaw :=
      ⟨measurable_fst, by rw [simMeasure_def]; simp⟩
    have hlaw : HasLaw (net.poissonCount t)
        (ProbabilityTheory.poissonMeasure (net.rateBoundNNReal * t))
        (simMeasure n) := by
      have h1 := ProbabilityTheory.hasLaw_poissonCountingProcess net.rateBoundNNReal t
      have heq : net.poissonCount t =
          ProbabilityTheory.poissonCountingProcess net.rateBoundNNReal t ∘ Prod.fst :=
        funext fun ω ↦ net.poissonCount_def t ω
      refine ⟨(net.measurable_poissonCount t).aemeasurable, ?_⟩
      rw [heq, ← Measure.map_map
        (ProbabilityTheory.measurable_poissonCountingProcess _ t) measurable_fst, hfst.map_eq]
      exact h1.map_eq
    have hpre : {ω' : SimSample n | net.poissonCount t ω' = 0} =
        (net.poissonCount t) ⁻¹' {0} := rfl
    simp only [hpre]
    have hae_val : ∀ᵐ ω ∂simMeasure n,
        ((net.poissonCount t) ⁻¹' {0}).indicator
          (fun ω' ↦ f (net.pdmpState x₀ t ω')) ω =
          ((net.poissonCount t) ⁻¹' {0}).indicator
            (fun _ ↦ f (net.flow x₀ t)) ω := by
      refine ae_of_all _ fun ω ↦ ?_
      by_cases h0 : net.poissonCount t ω = 0
      · have hmem : ω ∈ (net.poissonCount t) ⁻¹' {0} := h0
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
          net.pdmpState_def, h0, net.chainState_zero, net.jumpTime_zero, tsub_zero]
      · have hnot : ω ∉ (net.poissonCount t) ⁻¹' {0} := h0
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]
    rw [integral_congr_ae hae_val,
      integral_indicator_const _ ((net.measurable_poissonCount t) (measurableSet_singleton 0)),
      smul_eq_mul, Measure.real]
    have hmeas0 : (simMeasure n) ((net.poissonCount t) ⁻¹' {0}) =
        ENNReal.ofReal (Real.exp (-net.rateBound * (t : ℝ))) := by
      rw [← Measure.map_apply (net.measurable_poissonCount t) (measurableSet_singleton 0),
        hlaw.map_eq]
      simp [ProbabilityTheory.poissonMeasure_singleton, neg_mul]
    rw [hmeas0, ENNReal.toReal_ofReal (Real.exp_nonneg _), iteratedJumpOp_zero]
    simp [koopmanOp_apply]
  | succ m ih =>
    rcases eq_or_ne t 0 with rfl | ht_pos
    · have hemp : {ω' : SimSample n | net.poissonCount 0 ω' = m + 1} = ∅ := by
        ext ω; simp
      rw [hemp]
      simp [iteratedJumpOp_succ_apply]
    · set lam : ℝ≥0 := net.rateBoundNNReal
      have hlam : (0 : ℝ≥0) < lam := net.rateBoundNNReal_pos
      let splitMap : SimSample n → (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n :=
        fun ω ↦ ((ω.1 0, ω.2.1 0, ω.2.2 0), shiftSample ω)
      let combMap : (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n → SimSample n :=
        fun p ↦ (Nat.rec p.1.1 (fun k _ ↦ p.2.1 k),
          Nat.rec p.1.2.1 (fun k _ ↦ p.2.2.1 k),
          Nat.rec p.1.2.2 (fun k _ ↦ p.2.2.2 k))
      have hcomb_split : ∀ ω : SimSample n, combMap (splitMap ω) = ω := by
        intro ⟨w, r, ξ⟩
        refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))
        · cases k <;> simp [splitMap, combMap, shiftSample_def]
        · cases k <;> simp [splitMap, combMap, shiftSample_def]
        · cases k <;> simp [splitMap, combMap, shiftSample_def]
      have hsplit_comb : ∀ p : (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n,
          splitMap (combMap p) = p := by
        rintro ⟨⟨w₀, r₀, ξ₀⟩, ⟨w, r, ξ⟩⟩
        refine Prod.ext rfl
          (Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)))
        · simp [splitMap, combMap, shiftSample_def]
        · simp [splitMap, combMap, shiftSample_def]
        · simp [splitMap, combMap, shiftSample_def]
      have hjump_comb : ∀ (k : ℕ) (p : (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n),
          net.jumpTime (k + 1) (combMap p) = p.1.1 / lam + net.jumpTime k p.2 := by
        intro k p
        rw [net.jumpTime_def, net.jumpTime_def, Finset.sum_range_succ']
        simp only [net.interArrival_def, combMap, lam, Nat.rec_zero]
        rw [add_comm]
      have hchain_comb : ∀ (k : ℕ) (p : (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) × SimSample n),
          net.chainState x₀ (k + 1) (combMap p) =
            net.chainState (net.stepState x₀ (p.1.1 / lam, p.1.2)) k p.2 := by
        intro k p
        rw [net.chainState_succ_eq_shiftSample]
        have hhead : (net.interArrival 0 (combMap p), (combMap p).2.1 0, (combMap p).2.2 0) =
            (p.1.1 / lam, p.1.2) := by
          simp [net.interArrival_def, combMap, lam]
        have htail : shiftSample (combMap p) = p.2 :=
          congr_arg Prod.snd (hsplit_comb p)
        rw [hhead, htail]
      let G : SimSample n → ℝ :=
        {ω' : SimSample n | net.poissonCount t ω' = m + 1}.indicator
          (fun ω' ↦ f (net.pdmpState x₀ t ω'))
      have hG_meas : Measurable G :=
        ((map_continuous f).measurable.comp (net.measurable_pdmpState x₀ t)).indicator
          ((net.measurable_poissonCount t) (measurableSet_singleton (m + 1)))
      have hcomb_meas : Measurable combMap := by
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · refine measurable_pi_iff.mpr fun k ↦ ?_
          cases k with
          | zero => exact measurable_fst.comp measurable_fst
          | succ k => exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
        · refine measurable_pi_iff.mpr fun k ↦ ?_
          cases k with
          | zero => exact measurable_fst.comp (measurable_snd.comp measurable_fst)
          | succ k =>
            exact (measurable_pi_apply k).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd))
        · refine measurable_pi_iff.mpr fun k ↦ ?_
          cases k with
          | zero => exact measurable_snd.comp (measurable_snd.comp measurable_fst)
          | succ k =>
            exact (measurable_pi_apply k).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hG_eq : ∀ ω : SimSample n,
          G ω = (G ∘ combMap) ((ω.1 0, ω.2.1 0, ω.2.2 0), shiftSample ω) := by
        intro ω; dsimp only [Function.comp]; rw [hcomb_split]
      have hmp := measurePreserving_head_shiftSample n
      rw [integral_congr_ae (ae_of_all _ hG_eq),
        ← integral_map hmp.measurable.aemeasurable
          (hG_meas.comp hcomb_meas).aestronglyMeasurable,
        hmp.map_eq]
      set μStep : Measure (ℝ≥0 × ℝ × (Fin n → ℝ≥0)) :=
        (TauCeti.Probability.nnrealExpMeasure 1).prod (unifUnitLaw.prod (burstStepLaw n))
      have hG_comb_int : Integrable (fun p ↦ G (combMap p)) (μStep.prod (simMeasure n)) := by
        refine Integrable.of_bound (hG_meas.comp hcomb_meas).aestronglyMeasurable ‖f‖
          (ae_of_all _ fun p ↦ ?_)
        dsimp only [G]
        by_cases hp : net.poissonCount t (combMap p) = m + 1
        · have hmem : combMap p ∈ {ω' : SimSample n | net.poissonCount t ω' = m + 1} := hp
          rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, ← Real.norm_eq_abs,
            ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF _
        · have hnot : combMap p ∉ {ω' : SimSample n | net.poissonCount t ω' = m + 1} := hp
          rw [Set.indicator_of_notMem hnot, norm_zero]
          exact norm_nonneg f
      dsimp only [Function.comp]
      rw [integral_prod _ hG_comb_int]
      have hae_comb : ∀ᵐ ω' ∂simMeasure n,
          Tendsto (fun k ↦ net.jumpTime k ω') atTop atTop ∧
          ∀ (s : ℝ≥0) (k : ℕ),
            net.poissonCount s ω' = k ↔ net.jumpTime k ω' ≤ s ∧ s < net.jumpTime (k + 1) ω' := by
        have hlaw_u : ∀ j : ℕ, HasLaw (fun u : ℕ → ℝ≥0 ↦ (u j : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ))
            ProbabilityTheory.unitExpSeqLaw := by
          intro j
          rw [ProbabilityTheory.unitExpSeqLaw_def]
          have heval : HasLaw (Function.eval j) (TauCeti.Probability.nnrealExpMeasure 1)
              (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) :=
            (measurePreserving_eval_infinitePi
              (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) j).hasLaw
          have hmap :
              (TauCeti.Probability.nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
            rw [TauCeti.Probability.nnrealExpMeasure_def,
              Measure.map_map (by fun_prop) measurable_real_toNNReal]
            refine (Measure.map_congr ?_).trans Measure.map_id
            filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
            exact Real.coe_toNNReal y hy.le
          have hcomp := (hasLaw_map (P := TauCeti.Probability.nnrealExpMeasure 1)
            (X := NNReal.toReal) (by fun_prop)).fun_comp heval
          simpa only [NNReal.coe_one, hmap] using hcomp
        have hae1 : ∀ᵐ w ∂ProbabilityTheory.unitExpSeqLaw,
            Tendsto (fun k ↦ TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k w)
              atTop atTop := by
          rw [ProbabilityTheory.unitExpSeqLaw_def]
          exact TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
            (TauCeti.Probability.iIndepFun_eval_infinitePi _) (by
              rw [← ProbabilityTheory.unitExpSeqLaw_def]; exact hlaw_u)
        have hae2 : ∀ᵐ w ∂ProbabilityTheory.unitExpSeqLaw,
            TauCeti.Probability.renewalCountNat (fun j (u : ℕ → ℝ≥0) ↦ u j) 0 w = 0 := by
          rw [ProbabilityTheory.unitExpSeqLaw_def]
          have hmeas0 := TauCeti.Probability.ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure
            (r := (1 : ℝ≥0)) (TauCeti.Probability.iIndepFun_eval_infinitePi _) (by
              rw [← ProbabilityTheory.unitExpSeqLaw_def]; exact hlaw_u)
          filter_upwards [hmeas0] with w' hw'
          have h0' := hw' 0
          simp only [Set.Ioc_self, measure_empty] at h0'
          exact_mod_cast h0'.symm
        have hprod_ae : ∀ᵐ ω' ∂simMeasure n,
            Tendsto (fun k ↦ TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k ω'.1)
              atTop atTop ∧
            TauCeti.Probability.renewalCountNat (fun j (u : ℕ → ℝ≥0) ↦ u j) 0 ω'.1 = 0 := by
          rw [simMeasure_def]
          have hfst : MeasurePreserving (Prod.fst : SimSample n → ℕ → ℝ≥0)
              (ProbabilityTheory.unitExpSeqLaw.prod (unifSeqLaw.prod (burstExpSeqLaw n)))
              ProbabilityTheory.unitExpSeqLaw :=
            ⟨measurable_fst, by simp⟩
          exact hfst.quasiMeasurePreserving.ae (hae1.and hae2)
        filter_upwards [hprod_ae] with ω' ⟨harr, hzero⟩
        have hjt : ∀ k, net.jumpTime k ω' =
            TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k ω'.1 / lam := by
          intro k
          rw [arrival_eq_sum_range', net.jumpTime_def]
          simp only [net.interArrival_def, Finset.sum_div, lam]
        refine ⟨?_, fun s k ↦ ?_⟩
        · have hdiv : Tendsto (fun k ↦
              TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k ω'.1 / lam)
              atTop atTop := by
            simpa [div_eq_mul_inv] using Tendsto.atTop_mul_const (inv_pos.mpr hlam) harr
          simpa only [hjt] using hdiv
        · simp only [net.poissonCount_def, ProbabilityTheory.poissonCountingProcess_def,
            hzero, Nat.sub_zero, hjt]
          rw [TauCeti.Probability.renewalCountNat_eq_iff harr]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨(div_le_iff₀ hlam).mpr (by simpa [mul_comm] using h1),
              (lt_div_iff₀ hlam).mpr (by simpa [mul_comm] using h2)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by simpa [mul_comm] using (div_le_iff₀ hlam).mp h1,
              by simpa [mul_comm] using (lt_div_iff₀ hlam).mp h2⟩
      have hinner_step : ∀ step : ℝ≥0 × ℝ × (Fin n → ℝ≥0), 0 < step.1 →
          ∫ ω' : SimSample n, G (combMap (step, ω')) ∂simMeasure n =
            {q : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | q.1 / lam ≤ t}.indicator
              (fun q ↦ (net.iteratedJumpOp m (t - q.1 / lam) f)
                (net.stepState x₀ (q.1 / lam, q.2))) step := by
        intro step hstep_pos
        have hiff_comb : ∀ ω' : SimSample n,
            Tendsto (fun k ↦ net.jumpTime k ω') atTop atTop →
            (net.poissonCount t (combMap (step, ω')) = m + 1 ↔
              net.jumpTime (m + 1) (combMap (step, ω')) ≤ t ∧
                t < net.jumpTime (m + 2) (combMap (step, ω'))) := by
          intro ω' harr'
          have harr_comb : Tendsto (fun k ↦ net.jumpTime k (combMap (step, ω'))) atTop atTop := by
            rw [← tendsto_add_atTop_iff_nat 1]
            simp_rw [hjump_comb]
            refine Filter.tendsto_atTop.mpr fun b ↦ ?_
            filter_upwards [Filter.tendsto_atTop.mp harr' b] with k hk
            exact hk.trans le_add_self
          have harr_arr_comb :
              Tendsto (fun k ↦
                TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k
                  (combMap (step, ω')).1) atTop atTop := by
            have heq_mul :
                (fun k ↦
                  TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k
                    (combMap (step, ω')).1) =
                fun k ↦ lam * net.jumpTime k (combMap (step, ω')) := by
              funext k
              rw [arrival_eq_sum_range', net.jumpTime_def]
              simp only [net.interArrival_def, lam]
              rw [← Finset.sum_div, mul_div_cancel₀ _ (ne_of_gt hlam)]
            rw [heq_mul]
            exact Tendsto.const_mul_atTop hlam harr_comb
          have hzero_comb :
              TauCeti.Probability.renewalCountNat (fun j (u : ℕ → ℝ≥0) ↦ u j) 0
                (combMap (step, ω')).1 = 0 := by
            rw [TauCeti.Probability.renewalCountNat_eq_iff harr_arr_comb]
            simp only [arrival_eq_sum_range', Finset.range_zero, Finset.sum_empty, le_rfl, true_and]
            simpa [Finset.sum_range_one, combMap] using hstep_pos
          simp only [net.poissonCount_def, ProbabilityTheory.poissonCountingProcess_def,
            hzero_comb, Nat.sub_zero]
          rw [TauCeti.Probability.renewalCountNat_eq_iff harr_arr_comb]
          have hjt_c : ∀ k, net.jumpTime k (combMap (step, ω')) =
              TauCeti.Probability.arrival (fun j (u : ℕ → ℝ≥0) ↦ u j) k
                (combMap (step, ω')).1 / lam := by
            intro k
            rw [arrival_eq_sum_range', net.jumpTime_def]
            simp only [net.interArrival_def, Finset.sum_div, lam]
          rw [hjt_c, hjt_c]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨(div_le_iff₀ hlam).mpr (by simpa [mul_comm] using h1),
              (lt_div_iff₀ hlam).mpr (by simpa [mul_comm] using h2)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by simpa [mul_comm] using (div_le_iff₀ hlam).mp h1,
              by simpa [mul_comm] using (lt_div_iff₀ hlam).mp h2⟩
        by_cases hu_le : step.1 / lam ≤ t
        · have hmem_u : step ∈ {q : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | q.1 / lam ≤ t} := hu_le
          rw [Set.indicator_of_mem hmem_u,
            ← ih (net.stepState x₀ (step.1 / lam, step.2)) (t - step.1 / lam)]
          refine integral_congr_ae ?_
          filter_upwards [hae_comb] with ω' ⟨harr', hiff'⟩
          have hcount_iff :
              net.poissonCount t (combMap (step, ω')) = m + 1 ↔
                net.poissonCount (t - step.1 / lam) ω' = m := by
            rw [hiff_comb ω' harr', hiff' (t - step.1 / lam) m, hjump_comb, hjump_comb]
            constructor
            · rintro ⟨h1, h2⟩
              have h1' := NNReal.coe_le_coe.mpr h1
              have h2' := NNReal.coe_lt_coe.mpr h2
              rw [NNReal.coe_add] at h1' h2'
              refine ⟨NNReal.coe_le_coe.mp ?_, NNReal.coe_lt_coe.mp ?_⟩
              · rw [NNReal.coe_sub hu_le]; linarith
              · rw [NNReal.coe_sub hu_le]; linarith
            · rintro ⟨h1, h2⟩
              have h1' := NNReal.coe_le_coe.mpr h1
              have h2' := NNReal.coe_lt_coe.mpr h2
              rw [NNReal.coe_sub hu_le] at h1' h2'
              refine ⟨NNReal.coe_le_coe.mp ?_, NNReal.coe_lt_coe.mp ?_⟩
              · rw [NNReal.coe_add]; linarith
              · rw [NNReal.coe_add]; linarith
          dsimp only [G]
          by_cases hc : net.poissonCount t (combMap (step, ω')) = m + 1
          · have hc' : net.poissonCount (t - step.1 / lam) ω' = m := hcount_iff.mp hc
            have hm1 : combMap (step, ω') ∈ {ω | net.poissonCount t ω = m + 1} := hc
            have hm2 : ω' ∈ {ω | net.poissonCount (t - step.1 / lam) ω = m} := hc'
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
            congr 1
            simp only [net.pdmpState_def, hc, hc', hchain_comb, hjump_comb, tsub_add_eq_tsub_tsub]
          · have hc' : ¬ net.poissonCount (t - step.1 / lam) ω' = m := mt hcount_iff.mpr hc
            have hn1 : combMap (step, ω') ∉ {ω | net.poissonCount t ω = m + 1} := hc
            have hn2 : ω' ∉ {ω | net.poissonCount (t - step.1 / lam) ω = m} := hc'
            rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
        · have hnot_u : step ∉ {q : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | q.1 / lam ≤ t} := hu_le
          rw [Set.indicator_of_notMem hnot_u]
          have hae_zero : ∀ᵐ ω' ∂simMeasure n, G (combMap (step, ω')) = 0 := by
            filter_upwards [hae_comb] with ω' ⟨harr', _⟩
            have hnot : combMap (step, ω') ∉ {ω | net.poissonCount t ω = m + 1} := by
              change ¬ net.poissonCount t (combMap (step, ω')) = m + 1
              rw [hiff_comb ω' harr', hjump_comb]
              rintro ⟨h1, _⟩
              exact hu_le ((le_self_add).trans h1)
            dsimp only [G]
            exact Set.indicator_of_notMem hnot _
          rw [integral_congr_ae hae_zero, integral_zero]
      have hae_step : ∀ᵐ step : ℝ≥0 × ℝ × (Fin n → ℝ≥0) ∂μStep,
          ∫ ω' : SimSample n, G (combMap (step, ω')) ∂simMeasure n =
            {q : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | q.1 / lam ≤ t}.indicator
              (fun q ↦ (net.iteratedJumpOp m (t - q.1 / lam) f)
                (net.stepState x₀ (q.1 / lam, q.2))) step := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_nnrealExpMeasure_one_pos] with
          step hpos
        exact hinner_step step hpos
      rw [integral_congr_ae hae_step]
      let H : ℝ≥0 × ℝ × (Fin n → ℝ≥0) → ℝ :=
        {q : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | q.1 / lam ≤ t}.indicator
          (fun q ↦ (net.iteratedJumpOp m (t - q.1 / lam) f)
            (net.stepState x₀ (q.1 / lam, q.2)))
      have hH_meas : Measurable H := by
        have hset : MeasurableSet {q : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | q.1 / lam ≤ t} :=
          measurableSet_le (measurable_fst.div_const _) measurable_const
        have hbody : Measurable (fun q : ℝ≥0 × ℝ × (Fin n → ℝ≥0) ↦
            (net.iteratedJumpOp m (t - q.1 / lam) f) (net.stepState x₀ (q.1 / lam, q.2))) := by
          have hcont_ev : Continuous (fun p : ℝ≥0 × GeneState n ↦
              (net.iteratedJumpOp m p.1 f) p.2) := by
            rw [continuous_iff_continuousAt]
            intro ⟨s₀, y₀⟩
            rw [Metric.continuousAt_iff]
            intro ε hε
            obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
              Metric.continuousAt_iff.mp
                (net.continuous_iteratedJumpOp_apply m f).continuousAt (ε / 2) (half_pos hε)
            obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
              Metric.continuousAt_iff.mp
                (map_continuous (net.iteratedJumpOp m s₀ f)).continuousAt (ε / 2) (half_pos hε)
            refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ⟨s, y⟩ hdist ↦ ?_⟩
            rw [Prod.dist_eq, max_lt_iff] at hdist
            have hs_lt : dist s s₀ < δ₁ := (lt_min_iff.mp hdist.1).1
            have hy_lt : dist y y₀ < δ₂ := (lt_min_iff.mp hdist.2).2
            have h1 : dist ((net.iteratedJumpOp m s f) y) ((net.iteratedJumpOp m s₀ f) y) <
                ε / 2 := by
              rw [Real.dist_eq]
              have hle : |(net.iteratedJumpOp m s f) y - (net.iteratedJumpOp m s₀ f) y| ≤
                  ‖net.iteratedJumpOp m s f - net.iteratedJumpOp m s₀ f‖ := by
                rw [← sub_apply, ← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
                exact BoundedContinuousFunction.norm_coe_le_norm
                  ((net.iteratedJumpOp m s f - net.iteratedJumpOp m s₀ f).toBCF) y
              exact hle.trans_lt (by simpa [dist_eq_norm] using hδ₁ hs_lt)
            have h2 : dist ((net.iteratedJumpOp m s₀ f) y) ((net.iteratedJumpOp m s₀ f) y₀) <
                ε / 2 :=
              hδ₂ hy_lt
            rw [← add_halves ε]
            exact (dist_triangle _ ((net.iteratedJumpOp m s₀ f) y) _).trans_lt (add_lt_add h1 h2)
          have harg_m : Measurable (fun q : ℝ≥0 × ℝ × (Fin n → ℝ≥0) ↦
              (t - q.1 / lam, net.stepState x₀ (q.1 / lam, q.2))) :=
            (measurable_const.sub (measurable_fst.div_const _)).prodMk
              (net.measurable_stepState.comp
                (measurable_const.prodMk ((measurable_fst.div_const _).prodMk measurable_snd)))
          exact hcont_ev.measurable.comp harg_m
        exact hbody.indicator hset
      have hH_int : Integrable H μStep := by
        refine Integrable.of_bound hH_meas.aestronglyMeasurable ‖f‖ (ae_of_all _ fun q ↦ ?_)
        dsimp only [H]
        by_cases hq : q.1 / lam ≤ t
        · have hmem_q : q ∈ {p : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | p.1 / lam ≤ t} := hq
          rw [Set.indicator_of_mem hmem_q, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          calc
            ‖(net.iteratedJumpOp m (t - q.1 / lam) f).toBCF _‖
              ≤ ‖(net.iteratedJumpOp m (t - q.1 / lam) f).toBCF‖ :=
                BoundedContinuousFunction.norm_coe_le_norm _ _
            _ = ‖net.iteratedJumpOp m (t - q.1 / lam) f‖ :=
                ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
            _ ≤ ‖net.iteratedJumpOp m (t - q.1 / lam)‖ * ‖f‖ :=
                (net.iteratedJumpOp m _).le_opNorm f
            _ ≤ 1 * ‖f‖ :=
                mul_le_mul_of_nonneg_right (net.norm_iteratedJumpOp_le_one _ _) (norm_nonneg f)
            _ = ‖f‖ := one_mul _
        · have hnot_q : q ∉ {p : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | p.1 / lam ≤ t} := hq
          rw [Set.indicator_of_notMem hnot_q, norm_zero]
          exact norm_nonneg f
      change ∫ step, H step ∂μStep = net.iteratedJumpOp (m + 1) t f x₀
      rw [integral_prod H hH_int]
      have hinner_w : ∀ w : ℝ≥0,
          (∫ q : ℝ × (Fin n → ℝ≥0), H (w, q) ∂(unifUnitLaw.prod (burstStepLaw n))) =
            {w' : ℝ≥0 | w' / lam ≤ t}.indicator
              (fun w' ↦ net.koopmanOp (w' / lam)
                (net.jumpOp (net.iteratedJumpOp m (t - w' / lam) f)) x₀) w := by
        intro w
        by_cases hw : w / lam ≤ t
        · have hmem_w : w ∈ {w' : ℝ≥0 | w' / lam ≤ t} := hw
          have heq_q : (fun q : ℝ × (Fin n → ℝ≥0) ↦ H (w, q)) =
              fun q ↦ (net.iteratedJumpOp m (t - w / lam) f)
                (net.stepState x₀ (w / lam, q)) := by
            funext q
            dsimp only [H]
            have hmem_wq : (w, q) ∈ {p : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | p.1 / lam ≤ t} := hw
            exact Set.indicator_of_mem hmem_wq _
          rw [heq_q, Set.indicator_of_mem hmem_w,
            net.integral_stepState_given_u x₀ (w / lam) (net.iteratedJumpOp m (t - w / lam) f)]
        · have hnot_w : w ∉ {w' : ℝ≥0 | w' / lam ≤ t} := hw
          have heq_q : (fun q : ℝ × (Fin n → ℝ≥0) ↦ H (w, q)) = fun _ ↦ 0 := by
            funext q
            dsimp only [H]
            have hnot_wq : (w, q) ∉ {p : ℝ≥0 × ℝ × (Fin n → ℝ≥0) | p.1 / lam ≤ t} := hw
            exact Set.indicator_of_notMem hnot_wq _
          rw [heq_q, integral_zero, Set.indicator_of_notMem hnot_w]
      simp_rw [hinner_w]
      let scaleFn : ℝ≥0 → ℝ := fun w ↦ (w : ℝ) / net.rateBound
      let ψ : ℝ → ℝ := fun s ↦
        net.koopmanOp s.toNNReal (net.jumpOp (net.iteratedJumpOp m (t - s.toNNReal) f)) x₀
      have hcomp_w :
          (fun w : ℝ≥0 ↦
            {w' : ℝ≥0 | w' / lam ≤ t}.indicator
              (fun w' ↦ net.koopmanOp (w' / lam)
                (net.jumpOp (net.iteratedJumpOp m (t - w' / lam) f)) x₀) w) =
          fun w : ℝ≥0 ↦ (Set.Iic (t : ℝ)).indicator ψ (scaleFn w) := by
        funext w
        have hw_div : w / lam = (scaleFn w).toNNReal := by
          ext
          simp [scaleFn, lam, Real.coe_toNNReal _ (div_nonneg w.coe_nonneg net.rateBound_pos.le)]
        by_cases hw : w / lam ≤ t
        · have hmem_w : w ∈ {w' : ℝ≥0 | w' / lam ≤ t} := hw
          have hscale_le : scaleFn w ∈ Set.Iic (t : ℝ) := by
            rw [Set.mem_Iic]
            have h1 : ((w / lam : ℝ≥0) : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hw
            simpa [scaleFn, lam] using h1
          rw [Set.indicator_of_mem hmem_w, Set.indicator_of_mem hscale_le]
          dsimp only [ψ]
          rw [hw_div]
        · have hnot_w : w ∉ {w' : ℝ≥0 | w' / lam ≤ t} := hw
          have hscale_not : scaleFn w ∉ Set.Iic (t : ℝ) := by
            rw [Set.mem_Iic]
            intro hle
            apply hw
            rw [← NNReal.coe_le_coe]
            simpa [scaleFn, lam] using hle
          rw [Set.indicator_of_notMem hnot_w, Set.indicator_of_notMem hscale_not]
      have hscale_meas : Measurable scaleFn := measurable_subtype_coe.div_const _
      have hψ_cont : Continuous ψ := by
        have h1 : Continuous (fun s : ℝ ↦
            (s.toNNReal, net.iteratedJumpOp m (t - s.toNNReal) f)) :=
          continuous_real_toNNReal.prodMk
            ((net.continuous_iteratedJumpOp_apply m f).comp
              (continuous_const.sub continuous_real_toNNReal))
        exact (map_continuous (evalFunctional x₀)).comp (net.continuous_koopman_jump.comp h1)
      have hψ_ind : Measurable ((Set.Iic (t : ℝ)).indicator ψ) :=
        hψ_cont.measurable.indicator measurableSet_Iic
      have hmap_exp :
          (TauCeti.Probability.nnrealExpMeasure 1).map scaleFn =
            expMeasure net.rateBound := by
        have h1 : (TauCeti.Probability.nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
          rw [TauCeti.Probability.nnrealExpMeasure_def,
            Measure.map_map (by fun_prop) measurable_real_toNNReal]
          refine (Measure.map_congr ?_).trans Measure.map_id
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
          exact Real.coe_toNNReal y hy.le
        have hmp1 : MeasurePreserving NNReal.toReal
            (TauCeti.Probability.nnrealExpMeasure 1) (expMeasure 1) :=
          ⟨measurable_subtype_coe, h1⟩
        have hmp2 : MeasurePreserving (fun y : ℝ ↦ net.rateBound⁻¹ * y)
            (expMeasure 1) (expMeasure net.rateBound) :=
          ⟨by fun_prop, by
            rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr net.rateBound_pos),
              one_div, inv_inv]⟩
        have h2 : scaleFn = (fun y : ℝ ↦ net.rateBound⁻¹ * y) ∘ NNReal.toReal := by
          funext e; simp [scaleFn, div_eq_mul_inv, mul_comm]
        rw [h2]
        exact (hmp2.comp hmp1).map_eq
      rw [hcomp_w, ← integral_map hscale_meas.aemeasurable hψ_ind.aestronglyMeasurable, hmap_exp,
        TauCeti.Probability.integral_expMeasure_eq_integral_Ioi net.rateBound_pos]
      have hset_eq :
          ∀ s ∈ Ioi (0 : ℝ),
            (net.rateBound * Real.exp (-(net.rateBound * s))) •
              ((Set.Iic (t : ℝ)).indicator ψ s) =
            (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
              (fun u ↦ (net.rateBound * Real.exp (-(net.rateBound * u))) * ψ u) s := by
        intro s hs
        rw [Set.mem_Ioi] at hs
        by_cases hst : s ≤ (t : ℝ)
        · have hmem1 : s ∈ Set.Iic (t : ℝ) := hst
          have hmem2 : s ∈ Set.Ioc (0 : ℝ) (t : ℝ) := ⟨hs, hst⟩
          simp [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, smul_eq_mul]
        · have hnot1 : s ∉ Set.Iic (t : ℝ) := hst
          have hnot2 : s ∉ Set.Ioc (0 : ℝ) (t : ℝ) := fun h ↦ hst h.2
          simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ) (t : ℝ) :=
        Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
      rw [setIntegral_congr_fun measurableSet_Ioi hset_eq,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter,
        ← intervalIntegral.integral_of_le t.coe_nonneg,
        iteratedJumpOp_succ_apply,
        ← evalFunctional_apply x₀,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (evalFunctional x₀)]
      · congr 1
        funext u
        simp [ψ, neg_mul]
      · exact (Continuous.smul
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          (net.continuous_koopman_jump.comp
            (continuous_real_toNNReal.prodMk
              ((net.continuous_iteratedJumpOp_apply m f).comp
                (continuous_const.sub continuous_real_toNNReal))))).intervalIntegrable 0 (t : ℝ)

end BurstyGeneNetwork

end

end Papers.arxiv_2507_01922
