module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08229.PalaisSmale
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonresonance Existence Theorems for Nonlinear $(p,q)$-Laplacian Problems (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes the two headline nonresonance existence
theorems of `arXiv:2507.08229v1` (repaired over the unconstrained Rayleigh infima $\Lambda_q$,
$\Pi_q = \Lambda_q(1,0)$, and $\Gamma_q = \Lambda_q(0,1)$; see `README.md#formalization-notes`
and `ErrataCounterexamples.lean`), together with a concrete non-degenerate joint non-vacuity
witness on `unitBallR2`:
* Theorem 2 (`exists_weakSolution_of_lt_Lambda_q`, `Manuscript.tex:200`): if `(C1)`–`(C5)` hold
  and $\limsup_{|u|\to\infty} q F(x,u)/|u|^q \le \lambda m(x)$,
  $\limsup_{|u|\to\infty} q G(x,u)/|u|^q \le \mu \rho(x)$ uniformly on $\overline{\Omega}$ with
  $\max\{\lambda, \mu\} < \Lambda_q$, then problem `(1)` admits at least one weak solution in
  $W^{1,\max\{p,q\}}(\Omega)$.
* Theorem 3 (`exists_weakSolution_of_below_steklov_neumann_line`, `Manuscript.tex:212`): if
  `(C1)`–`(C5)` hold and $\limsup_{|u|\to\infty} q F(x,u)/|u|^q \le \lambda < \Pi_q$,
  $\limsup_{|u|\to\infty} q G(x,u)/|u|^q \le \mu < \Gamma_q$ uniformly on $\overline{\Omega}$
  with $\Pi_q \mu + \Gamma_q \lambda < \Pi_q \Gamma_q$ (the shaded planar region $R$ of Figure 1),
  then problem `(1)` admits at least one weak solution in $W^{1,\max\{p,q\}}(\Omega)$.
* `exists_nonresonance_weak_solution_witness_unitBallR2`: concrete intended-domain witness on
  `unitBallR2` ($N = 2$, $p = 3$, $q = 2$, $c_1 = c_2 = m = \rho = 1$, nonlinear source $f(x,u) = 1$
  forcing $u \neq 0$, $g = 0$, $\lambda = \mu = 0$) simultaneously satisfying all hypotheses of
  both main theorems.

## Main declarations

* `exists_weakSolution_of_lt_Lambda_q`: Theorem 2 (repaired over $\Lambda_q$,
  `Manuscript.tex:200`).
* `exists_weakSolution_of_below_steklov_neumann_line`: Theorem 3 (repaired over
  $\Pi_q = \Lambda_q(1,0)$ and $\Gamma_q = \Lambda_q(0,1)$, `Manuscript.tex:212`).
* `exists_nonresonance_weak_solution_witness_unitBallR2`: joint non-vacuity and non-triviality
  witness on `unitBallR2`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`), lines
200–250 and 879–1090 (Theorems 2 and 3).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2507_08229

section NonresonanceTheorems

private lemma Lambda_q_mul_K_q_W_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    Lambda_q hΩ c₂ m ρ p q hq_top * K_q_W hΩ m ρ p q hq_top u ≤
      weightedEnergy Ω c₂ q (toW1q hΩ p q u) := by
  rcases eq_or_lt_of_le (K_q_W_nonneg hΩ hc2 p q hq_top u) with hK0 | hK_pos
  · rw [← hK0, mul_zero]
    exact weightedEnergy_nonneg hc₂_nn (toW1q hΩ p q u)
  · exact (le_div_iff₀ hK_pos).mp (Lambda_q_le_div_K_q_W hΩ hc₂_nn p q hq_top hK_pos).2

private lemma integral_abs_value_rpow_eq_norm_rpow {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_ne : q ≠ 0) (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |W1p.value u x| ^ q.toReal =
      ‖W1p.valueL (toW1q hΩ p q u)‖ ^ q.toReal := by
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hq_ne hq_top (W1p.valueL (toW1q hΩ p q u))]
  refine integral_congr_ae ?_
  filter_upwards [value_toW1q_ae hΩ p q u] with x hx
  rw [W1p.valueL_apply, Real.norm_eq_abs, hx]

private lemma integral_abs_traceLq_rpow_eq_norm_rpow {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_ne : q ≠ 0) (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    ∫ x, |traceLq hΩ p q hq_top u x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      ‖traceLq hΩ p q hq_top u‖ ^ q.toReal := by
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hq_ne hq_top (traceLq hΩ p q hq_top u)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs])

private lemma K_q_W_one_zero_eq {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_ne : q ≠ 0) (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    ‖W1p.valueL (toW1q hΩ p q u)‖ ^ q.toReal = K_q_W hΩ 1 0 p q hq_top u := by
  rw [K_q_W_eq hΩ 1 0 p q hq_top u]
  have hzero : ∫ x, (0 : EuclideanSpace ℝ (Fin N) → ℝ) x *
      |traceLq hΩ p q hq_top u x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Pi.zero_apply, zero_mul])
  have hone : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (1 : EuclideanSpace ℝ (Fin N) → ℝ) x * |W1p.value u x| ^ q.toReal =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |W1p.value u x| ^ q.toReal :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Pi.one_apply, one_mul])
  rw [hzero, add_zero, hone, integral_abs_value_rpow_eq_norm_rpow hΩ p q hq_ne hq_top u]

private lemma K_q_W_zero_one_eq {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_ne : q ≠ 0) (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    ‖traceLq hΩ p q hq_top u‖ ^ q.toReal = K_q_W hΩ 0 1 p q hq_top u := by
  rw [K_q_W_eq hΩ 0 1 p q hq_top u]
  have hzero : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (0 : EuclideanSpace ℝ (Fin N) → ℝ) x * |W1p.value u x| ^ q.toReal = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Pi.zero_apply, zero_mul])
  have hone : ∫ x, (1 : EuclideanSpace ℝ (Fin N) → ℝ) x *
      |traceLq hΩ p q hq_top u x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      ∫ x, |traceLq hΩ p q hq_top u x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Pi.one_apply, one_mul])
  rw [hzero, zero_add, hone, integral_abs_traceLq_rpow_eq_norm_rpow hΩ p q hq_ne hq_top u]

private lemma mul_eq_div_mul_of_ne_zero {a b c : ℝ} (hc : c ≠ 0) :
    a * b = (a / c) * (c * b) := by
  field_simp [hc]

private lemma energy_lower_algebra_1
    {p_val q E1 E2 IF IG Im Iρ V1 V2 lam mu ε C_q kLam δ MF MG Vvol Vsurf C_hat : ℝ}
    (hq : 0 < q) (hE1 : 0 ≤ (1 / p_val) * E1)
    (hδ_le1 : δ ≤ 1)
    (hδ_def : δ = 1 - ε * C_q - kLam)
    (hC_hat : C_hat = MF * Vvol + MG * Vsurf + 1)
    (hF : IF ≤ (1 / q) * (lam * Im) + (ε / q) * V1 + MF * Vvol)
    (hG : IG ≤ (1 / q) * (mu * Iρ) + (ε / q) * V2 + MG * Vsurf)
    (hK : lam * Im + mu * Iρ ≤ kLam * E2)
    (hV : V1 + V2 ≤ C_q * E2)
    (hε : 0 ≤ ε) :
    δ * ((1 / p_val) * E1 + (1 / q) * E2) - C_hat ≤
      (1 / p_val) * E1 + (1 / q) * E2 - IF - IG := by
  have h1 : δ * ((1 / p_val) * E1) ≤ (1 / p_val) * E1 := mul_le_of_le_one_left hE1 hδ_le1
  have hq_inv : 0 ≤ 1 / q := by positivity
  have h2 := mul_le_mul_of_nonneg_left hK hq_inv
  have h3 := mul_le_mul_of_nonneg_left hV (div_nonneg hε hq.le)
  have h4 : (1 / q) * (lam * Im) + (1 / q) * (mu * Iρ) = (1 / q) * (lam * Im + mu * Iρ) := by ring
  have h5 : (ε / q) * V1 + (ε / q) * V2 = (ε / q) * (V1 + V2) := by ring
  have h6 : (1 / q) * (kLam * E2) + (ε / q) * (C_q * E2) + δ * ((1 / q) * E2) = (1 / q) * E2 := by
    rw [hδ_def]; ring
  linarith

private lemma energy_lower_algebra_2 {p_val q E1 E2 IF IG r1 r2 δ MF MG Vvol Vsurf C_hat : ℝ}
    (hE1 : 0 ≤ (1 / p_val) * E1)
    (hδ_le1 : δ ≤ 1)
    (hδ_def : δ = 1 - r1 - r2)
    (hC_hat : C_hat = MF * Vvol + MG * Vsurf + 1)
    (hF : IF ≤ r1 * ((1 / q) * E2) + MF * Vvol)
    (hG : IG ≤ r2 * ((1 / q) * E2) + MG * Vsurf) :
    δ * ((1 / p_val) * E1 + (1 / q) * E2) - C_hat ≤
      (1 / p_val) * E1 + (1 / q) * E2 - IF - IG := by
  have h1 : δ * ((1 / p_val) * E1) ≤ (1 / p_val) * E1 := mul_le_of_le_one_left hE1 hδ_le1
  have h2 : r1 * ((1 / q) * E2) + r2 * ((1 / q) * E2) + δ * ((1 / q) * E2) = (1 / q) * E2 := by
    rw [hδ_def]; ring
  linarith

private lemma integral_linear_dom_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {w v : α → ℝ} {a b c : ℝ}
    (hw : Integrable w μ) (hv : Integrable v μ) :
    ∫ x, ((a * w x + b * v x) + c) ∂μ =
      a * (∫ x, w x ∂μ) + b * (∫ x, v x ∂μ) + c * (μ Set.univ).toReal := by
  have h1 := integral_add (f := fun x ↦ a * w x + b * v x) (g := fun _ ↦ c)
    ((hw.const_mul a).add (hv.const_mul b)) (integrable_const c)
  have h2 := integral_add (f := fun x ↦ a * w x) (g := fun x ↦ b * v x)
    (hw.const_mul a) (hv.const_mul b)
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_const, Measure.real, smul_eq_mul,
    mul_comm _ c]

private lemma lin_alg_dom (qv l mx e v c : ℝ) :
    (1 / qv) * (l * mx + e) * v + c = (((1 / qv) * l) * (mx * v) + (e / qv) * v) + c := by
  ring

private lemma isFiniteMeasure_surface_of_lipschitz {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  refine ⟨?_⟩
  have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
  rwa [euclideanSurfaceMeasure_univ]

private lemma primitiveF_integral_le_of_lt_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hm_mem : MemLp m ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_ne : q ≠ 0) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ : ℝ} (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f)
    {lam ε MF : ℝ}
    (hMF : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, primitiveF f x s ≤ (1 / q.toReal) * (lam * m x + ε) * |s| ^ q.toReal + MF)
    (u : W1p volume Ω (max p q)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), primitiveF f x (W1p.value u x)) ≤
      (1 / q.toReal) * (lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * |W1p.value u x| ^ q.toReal) +
      (ε / q.toReal) * ‖W1p.valueL (toW1q hΩ p q u)‖ ^ q.toReal +
      MF * ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) Set.univ).toReal := by
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hint_F := integrable_primitiveF_value hN hΩ hc3 hp1 hp_top hq_top hc4 u
  have hpow_int : Integrable (fun x ↦ |W1p.value u x| ^ q.toReal)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine ((Lp.memLp (W1p.valueL (toW1q hΩ p q u))).integrable_norm_rpow hq_ne hq_top).congr ?_
    filter_upwards [value_toW1q_ae hΩ p q u] with x hx
    rw [W1p.valueL_apply, Real.norm_eq_abs, hx]
  have hm_int : Integrable (fun x ↦ m x * |W1p.value u x| ^ q.toReal)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    hpow_int.bdd_mul hm_mem.aestronglyMeasurable
      ((memLp_top_ae_abs_le hm_mem).mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx)
  have hrew_F : (fun x ↦ (1 / q.toReal) * (lam * m x + ε) * |W1p.value u x| ^ q.toReal + MF) =
      fun x ↦ (((1 / q.toReal) * lam) * (m x * |W1p.value u x| ^ q.toReal) +
        (ε / q.toReal) * |W1p.value u x| ^ q.toReal) + MF :=
    funext fun x ↦ lin_alg_dom q.toReal lam (m x) ε (|W1p.value u x| ^ q.toReal) MF
  have hF_dom : Integrable (fun x ↦
      (1 / q.toReal) * (lam * m x + ε) * |W1p.value u x| ^ q.toReal + MF)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [hrew_F]
    exact ((hm_int.const_mul _).add (hpow_int.const_mul _)).add (integrable_const MF)
  have h1 := integral_mono_ae hint_F hF_dom (hMF.mono fun x hx ↦ hx (W1p.value u x))
  rw [hrew_F, integral_linear_dom_eq hm_int hpow_int,
    integral_abs_value_rpow_eq_norm_rpow hΩ p q hq_ne hq_top u, mul_assoc (1 / q.toReal)] at h1
  exact h1

private lemma primitiveG_integral_le_of_lt_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hρ_mem : MemLp ρ ⊤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_ne : q ≠ 0) (hq_top : q ≠ ⊤)
    {b₁ b₂ s₂ : ℝ} (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    {mu ε MG : ℝ}
    (hMG : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, primitiveG g x s ≤ (1 / q.toReal) * (mu * ρ x + ε) * |s| ^ q.toReal + MG)
    (u : W1p volume Ω (max p q)) :
    (∫ x, primitiveG g x (traceLq hΩ p q hq_top u x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      (1 / q.toReal) * (mu * ∫ x, ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) +
      (ε / q.toReal) * ‖traceLq hΩ p q hq_top u‖ ^ q.toReal +
      MG * (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Set.univ).toReal := by
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_surface_of_lipschitz hΩ
  have hint_G := integrable_primitiveG_traceLq hN hΩ hc3 hp1 hp_top hq_top hc5 u
  have hpow_bdry : Integrable (fun x ↦ |traceLq hΩ p q hq_top u x| ^ q.toReal)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine ((Lp.memLp (traceLq hΩ p q hq_top u)).integrable_norm_rpow hq_ne hq_top).congr ?_
    exact Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs]
  have hρ_int : Integrable (fun x ↦ ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    hpow_bdry.bdd_mul hρ_mem.aestronglyMeasurable
      ((memLp_top_ae_abs_le hρ_mem).mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx)
  have hrew_G : (fun x ↦
      (1 / q.toReal) * (mu * ρ x + ε) * |traceLq hΩ p q hq_top u x| ^ q.toReal + MG) =
      fun x ↦ (((1 / q.toReal) * mu) * (ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal) +
        (ε / q.toReal) * |traceLq hΩ p q hq_top u x| ^ q.toReal) + MG :=
    funext fun x ↦ lin_alg_dom q.toReal mu (ρ x) ε (|traceLq hΩ p q hq_top u x| ^ q.toReal) MG
  have hG_dom : Integrable (fun x ↦
      (1 / q.toReal) * (mu * ρ x + ε) * |traceLq hΩ p q hq_top u x| ^ q.toReal + MG)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [hrew_G]
    exact ((hρ_int.const_mul _).add (hpow_bdry.const_mul _)).add (integrable_const MG)
  have h1 := integral_mono_ae hint_G hG_dom
    (hMG.mono fun x hx ↦ hx (traceLq hΩ p q hq_top u x))
  rw [hrew_G, integral_linear_dom_eq hρ_int hpow_bdry,
    integral_abs_traceLq_rpow_eq_norm_rpow hΩ p q hq_ne hq_top u, mul_assoc (1 / q.toReal)] at h1
  exact h1

private lemma weighted_K_q_sum_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (hLam_pos : 0 < Lambda_q hΩ c₂ m ρ p q hq_top)
    {lam mu kappaPos : ℝ} (hkappa_def : kappaPos = max (max lam mu) 0)
    (u : W1p volume Ω (max p q)) :
    lam * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * |W1p.value u x| ^ q.toReal) +
      mu * (∫ x, ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      (kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top) * weightedEnergy Ω c₂ q (toW1q hΩ p q u) := by
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨_, _, hm_nn, hρ_nn, _⟩
  have hkappa_nn : 0 ≤ kappaPos := by rw [hkappa_def]; exact le_max_right _ 0
  have hm_nn_int : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      m x * |W1p.value u x| ^ q.toReal :=
    integral_nonneg_of_ae (hm_nn.mono fun _ hx ↦
      mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _))
  have hρ_nn_int : 0 ≤ ∫ x, ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    integral_nonneg_of_ae (hρ_nn.mono fun _ hx ↦
      mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _))
  have hlam_le : lam ≤ kappaPos := by
    rw [hkappa_def]; exact (le_max_left lam mu).trans (le_max_left _ 0)
  have hmu_le : mu ≤ kappaPos := by
    rw [hkappa_def]; exact (le_max_right lam mu).trans (le_max_left _ 0)
  have h1 : lam * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * |W1p.value u x| ^ q.toReal) +
      mu * (∫ x, ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      kappaPos * K_q_W hΩ m ρ p q hq_top u := by
    calc lam * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            m x * |W1p.value u x| ^ q.toReal) +
          mu * (∫ x, ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))
        ≤ kappaPos * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            m x * |W1p.value u x| ^ q.toReal) +
          kappaPos * (∫ x, ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
          add_le_add (mul_le_mul_of_nonneg_right hlam_le hm_nn_int)
            (mul_le_mul_of_nonneg_right hmu_le hρ_nn_int)
      _ = kappaPos * K_q_W hΩ m ρ p q hq_top u := by
          rw [← mul_add, ← K_q_W_eq hΩ m ρ p q hq_top u]
  have hLam_K := Lambda_q_mul_K_q_W_le hΩ hc₂_nn hc2 p q hq_top u
  calc lam * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          m x * |W1p.value u x| ^ q.toReal) +
        mu * (∫ x, ρ x * |traceLq hΩ p q hq_top u x| ^ q.toReal
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))
      ≤ kappaPos * K_q_W hΩ m ρ p q hq_top u := h1
    _ = (kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top) *
          (Lambda_q hΩ c₂ m ρ p q hq_top * K_q_W hΩ m ρ p q hq_top u) :=
        mul_eq_div_mul_of_ne_zero hLam_pos.ne'
    _ ≤ (kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top) * weightedEnergy Ω c₂ q (toW1q hΩ p q u) :=
        mul_le_mul_of_nonneg_left hLam_K (div_nonneg hkappa_nn hLam_pos.le)

private lemma condC2_one_one {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    CondC2 Ω 1 1 := by
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_surface_of_lipschitz hΩ
  rw [condC2_iff]
  refine ⟨memLp_const 1, memLp_const 1, Eventually.of_forall fun _ ↦ zero_le_one,
    Eventually.of_forall fun _ ↦ zero_le_one, ?_⟩
  have hvol_pos : 0 < (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) Set.univ).toReal := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne
  have hsurf_nn :
      0 ≤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Set.univ).toReal :=
    ENNReal.toReal_nonneg
  simp only [Pi.one_apply, integral_const, Measure.real, smul_eq_mul, mul_one]
  exact add_pos_of_pos_of_nonneg hvol_pos hsurf_nn

private lemma K_q_W_one_one_eq {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_ne : q ≠ 0) (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    ‖W1p.valueL (toW1q hΩ p q u)‖ ^ q.toReal + ‖traceLq hΩ p q hq_top u‖ ^ q.toReal =
      K_q_W hΩ 1 1 p q hq_top u := by
  rw [K_q_W_eq hΩ 1 1 p q hq_top u]
  have hone_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (1 : EuclideanSpace ℝ (Fin N) → ℝ) x * |W1p.value u x| ^ q.toReal =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |W1p.value u x| ^ q.toReal :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [Pi.one_apply, one_mul])
  have hone_bdry : ∫ x, (1 : EuclideanSpace ℝ (Fin N) → ℝ) x *
      |traceLq hΩ p q hq_top u x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      ∫ x, |traceLq hΩ p q hq_top u x| ^ q.toReal
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [Pi.one_apply, one_mul])
  rw [hone_int, hone_bdry, integral_abs_value_rpow_eq_norm_rpow hΩ p q hq_ne hq_top u,
    integral_abs_traceLq_rpow_eq_norm_rpow hΩ p q hq_ne hq_top u]

private lemma value_and_trace_rpow_le_weightedEnergy {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_ne : q ≠ 0) (hq_top : q ≠ ⊤)
    {C_unif α_q C_q : ℝ} (hC_unif_pos : 0 < C_unif) (hα_q_pos : 0 < α_q)
    (hK_unif : ∀ w : W1p volume Ω q, K_q hΩ 1 1 q hq_top w ≤ C_unif * ‖w‖ ^ q.toReal)
    (hα_q_le : ∀ w : W1p volume Ω q, α_q * ‖w‖ ^ q.toReal ≤ weightedEnergy Ω c₂ q w)
    (hC_q_def : C_q = C_unif / α_q + 1)
    (u : W1p volume Ω (max p q)) :
    ‖W1p.valueL (toW1q hΩ p q u)‖ ^ q.toReal + ‖traceLq hΩ p q hq_top u‖ ^ q.toReal ≤
      C_q * weightedEnergy Ω c₂ q (toW1q hΩ p q u) := by
  have h1 : ‖W1p.valueL (toW1q hΩ p q u)‖ ^ q.toReal + ‖traceLq hΩ p q hq_top u‖ ^ q.toReal ≤
      C_unif * ‖toW1q hΩ p q u‖ ^ q.toReal := by
    rw [K_q_W_one_one_eq hΩ p q hq_ne hq_top u, K_q_W_def]
    exact hK_unif (toW1q hΩ p q u)
  have hcoef_nn : 0 ≤ C_unif / α_q := div_nonneg hC_unif_pos.le hα_q_pos.le
  have h2 : C_unif * ‖toW1q hΩ p q u‖ ^ q.toReal ≤
      (C_unif / α_q) * weightedEnergy Ω c₂ q (toW1q hΩ p q u) :=
    (mul_eq_div_mul_of_ne_zero hα_q_pos.ne').trans_le
      (mul_le_mul_of_nonneg_left (hα_q_le (toW1q hΩ p q u)) hcoef_nn)
  have hcoef_le : C_unif / α_q ≤ C_q := by
    rw [hC_q_def]; exact le_add_of_nonneg_right zero_le_one
  exact h1.trans (h2.trans
    (mul_le_mul_of_nonneg_right hcoef_le (weightedEnergy_nonneg hc₂_nn _)))

private lemma nonlinearFunctional_ge_of_lt_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    {lam mu ε C_unif α_q C_q kappaPos δ MF MG C_hat : ℝ}
    (hε_pos : 0 < ε) (hC_unif_pos : 0 < C_unif) (hα_q_pos : 0 < α_q)
    (hK_unif : ∀ w : W1p volume Ω q, K_q hΩ 1 1 q hq_top w ≤ C_unif * ‖w‖ ^ q.toReal)
    (hα_q_le : ∀ w : W1p volume Ω q, α_q * ‖w‖ ^ q.toReal ≤ weightedEnergy Ω c₂ q w)
    (hLam_pos : 0 < Lambda_q hΩ c₂ m ρ p q hq_top)
    (hC_q_def : C_q = C_unif / α_q + 1)
    (hkappa_def : kappaPos = max (max lam mu) 0)
    (hδ_def : δ = 1 - ε * C_q - kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top)
    (hC_hat_def : C_hat =
      MF * ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) Set.univ).toReal +
      MG * (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Set.univ).toReal + 1)
    (hMF : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, primitiveF f x s ≤ (1 / q.toReal) * (lam * m x + ε) * |s| ^ q.toReal + MF)
    (hMG : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, primitiveG g x s ≤ (1 / q.toReal) * (mu * ρ x + ε) * |s| ^ q.toReal + MG)
    (u : W1p volume Ω (max p q)) :
    δ * ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) +
      (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) - C_hat ≤
      nonlinearFunctional hΩ c₁ c₂ f g p q hq_top u := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨_, _, hc₁_nn, hc₂_nn, _, _⟩
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨hm_mem, hρ_mem, _, _, _⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hq_ne : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hF_int_le := primitiveF_integral_le_of_lt_Lambda_q hN hΩ hm_mem hc3 hp1 hp_top hq_ne hq_top
    hc4 hMF u
  have hG_int_le := primitiveG_integral_le_of_lt_Lambda_q hN hΩ hρ_mem hc3 hp1 hp_top hq_ne hq_top
    hc5 hMG u
  have hK_bound := weighted_K_q_sum_le hΩ hc₂_nn hc2 p q hq_top hLam_pos hkappa_def u
  have hnorm_sum_le := value_and_trace_rpow_le_weightedEnergy hΩ hc₂_nn p q hq_ne hq_top
    hC_unif_pos hα_q_pos hK_unif hα_q_le hC_q_def u
  have hE1_nn : 0 ≤ (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) :=
    mul_nonneg (one_div_nonneg.mpr hp_pos.le) (weightedEnergy_nonneg hc₁_nn _)
  have hC_q_nn : 0 ≤ C_q := by
    rw [hC_q_def]
    exact add_nonneg (div_nonneg hC_unif_pos.le hα_q_pos.le) zero_le_one
  have hkappa_nn : 0 ≤ kappaPos := by rw [hkappa_def]; exact le_max_right _ 0
  have hδ_le1 : δ ≤ 1 := by
    rw [hδ_def]
    exact sub_le_self _ (div_nonneg hkappa_nn hLam_pos.le) |>.trans
      (sub_le_self 1 (mul_nonneg hε_pos.le hC_q_nn))
  rw [nonlinearFunctional_def hΩ c₁ c₂ f g p q hq_top u]
  exact energy_lower_algebra_1 hq_pos hE1_nn hδ_le1 hδ_def hC_hat_def hF_int_le hG_int_le
    hK_bound hnorm_sum_le hε_pos.le

/-- Theorem 2 (`Manuscript.tex:200`, repaired over unconstrained `\Lambda_q`): if `(C1)`--`(C5)`
hold and `\limsup_{|u|\to\infty} q F(x,u)/|u|^q \le \lambda m(x)`,
`\limsup_{|u|\to\infty} q G(x,u)/|u|^q \le \mu \rho(x)` uniformly on `\overline{\Omega}` with
`\max\{\lambda, \mu\} < \Lambda_q`, then `(1)` admits at least one weak solution in
`W^{1,r}(\Omega)`. -/
theorem exists_weakSolution_of_lt_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    {lam mu : ℝ}
    (hasymp_F : UniformAsymptoticRpowBound Ω q.toReal (primitiveF f) (fun x ↦ lam * m x))
    (hasymp_G : UniformAsymptoticRpowBound Ω q.toReal (primitiveG g) (fun x ↦ mu * ρ x))
    (hnonres : max lam mu < Lambda_q hΩ c₂ m ρ p q hq_top) :
    ∃ u : W1p volume Ω (max p q), IsWeakSolution hΩ c₁ c₂ f g p q hq_top u := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨_, hc₂_mem, _, hc₂_nn, _, hc₂_pos⟩
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨hm_mem, hρ_mem, _, _, _⟩
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty := nonempty_of_condC2 hc2
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  obtain ⟨hlam_q_pos, hlam_q_le⟩ :=
    lambda_q_le_Lambda_q hN hΩ hconn hc2 p q hp_top hq1 hq_top hc₂_mem hc₂_nn hc₂_pos
  have hLam_pos : 0 < Lambda_q hΩ c₂ m ρ p q hq_top := lt_of_lt_of_le hlam_q_pos hlam_q_le
  obtain ⟨C_unif, hC_unif_pos, hK_unif⟩ :=
    exists_K_q_le_mul_norm_rpow hΩ (condC2_one_one hΩ hΩ_ne) q hq_top
  obtain ⟨α_q, hα_q_pos, hα_q_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos
  let C_q : ℝ := C_unif / α_q + 1
  have hC_q_pos : 0 < C_q := by positivity
  let kappaPos : ℝ := max (max lam mu) 0
  have hkappaPos_lt : kappaPos < Lambda_q hΩ c₂ m ρ p q hq_top := max_lt hnonres hLam_pos
  have hrem_pos : 0 < 1 - kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top :=
    sub_pos.mpr ((div_lt_one hLam_pos).mpr hkappaPos_lt)
  let ε : ℝ := (1 - kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top) / (2 * C_q)
  have hε_pos : 0 < ε := div_pos hrem_pos (by positivity)
  let δ : ℝ := 1 - ε * C_q - kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top
  have hδ_pos : 0 < δ := by
    dsimp only [δ, ε]
    have h1 : (1 - kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top) / (2 * C_q) * C_q =
        (1 - kappaPos / Lambda_q hΩ c₂ m ρ p q hq_top) / 2 := by field_simp [hC_q_pos.ne']
    linarith
  obtain ⟨MF, _, hMF⟩ := exists_primitive_le_of_uniformAsymptoticRpowBound_ae
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) hΩ
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun _ hx ↦ subset_closure hx)
    hq_pos (continuous_primitiveF_on_closure hc3)
    (M_L := |lam| * (eLpNorm m ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal)
    ((memLp_top_ae_abs_le hm_mem).mono fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    hasymp_F hε_pos
  obtain ⟨MG, _, hMG⟩ := exists_primitive_le_of_uniformAsymptoticRpowBound_ae
    (μ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) hΩ
    (by rw [euclideanSurfaceMeasure_def]
        exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet
          fun _ hx ↦ frontier_subset_closure hx)
    hq_pos (continuous_primitiveG_on_closure hc3)
    (M_L := |mu| *
      (eLpNorm ρ ⊤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal)
    ((memLp_top_ae_abs_le hρ_mem).mono fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    hasymp_G hε_pos
  let C_hat : ℝ := MF * ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) Set.univ).toReal +
    MG * (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Set.univ).toReal + 1
  exact exists_weakSolution_of_energy_coercive hN hΩ hconn hc1 hc3 hp1 hp_top hq1 hq_top
    hc4 hc5 hδ_pos (C := C_hat) fun u ↦
      nonlinearFunctional_ge_of_lt_Lambda_q hN hΩ hc1 hc2 hc3 hp1 hp_top hq1 hq_top hc4 hc5
        hε_pos hC_unif_pos hα_q_pos hK_unif hα_q_le hLam_pos rfl rfl rfl rfl hMF hMG u

private lemma integral_const_mul_add_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {v : α → ℝ} {a c : ℝ} (hv : Integrable v μ) :
    ∫ x, (a * v x + c) ∂μ = a * (∫ x, v x ∂μ) + c * (μ Set.univ).toReal := by
  have h1 := integral_add (f := fun x ↦ a * v x) (g := fun _ ↦ c)
    (hv.const_mul a) (integrable_const c)
  rw [h1, integral_const_mul, integral_const, Measure.real, smul_eq_mul, mul_comm _ c]

private lemma nonlinearFunctional_ge_of_below_line {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    (hc2_neu : CondC2 Ω 1 0) (hc2_stek : CondC2 Ω 0 1)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    {lam mu ε piQ gammaQ lamPos muPos δ MF MG C_hat : ℝ}
    (hpiQ_def : piQ = Lambda_q hΩ c₂ 1 0 p q hq_top)
    (hgammaQ_def : gammaQ = Lambda_q hΩ c₂ 0 1 p q hq_top)
    (hlamPos_def : lamPos = max (lam + ε) 0)
    (hmuPos_def : muPos = max (mu + ε) 0)
    (hδ_def : δ = 1 - lamPos / piQ - muPos / gammaQ)
    (hC_hat_def : C_hat =
      MF * ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) Set.univ).toReal +
      MG * (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Set.univ).toReal + 1)
    (hpiQ_pos : 0 < piQ) (hgammaQ_pos : 0 < gammaQ)
    (hMF : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, primitiveF f x s ≤ (1 / q.toReal) * (lam + ε) * |s| ^ q.toReal + MF)
    (hMG : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, primitiveG g x s ≤ (1 / q.toReal) * (mu + ε) * |s| ^ q.toReal + MG)
    (u : W1p volume Ω (max p q)) :
    δ * ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) +
      (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) - C_hat ≤
      nonlinearFunctional hΩ c₁ c₂ f g p q hq_top u := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨_, _, hc₁_nn, hc₂_nn, _, _⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hq_ne : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hsurf_eq : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) univ =
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      euclideanSurfaceMeasure_univ]
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨hsurf_eq ▸ euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have hp_inv_nn : 0 ≤ 1 / p.toReal := one_div_nonneg.mpr hp_pos.le
  have hq_inv_nn : 0 ≤ 1 / q.toReal := one_div_nonneg.mpr hq_pos.le
  have hint_F := integrable_primitiveF_value hN hΩ hc3 hp1 hp_top hq_top hc4 u
  have hint_G := integrable_primitiveG_traceLq hN hΩ hc3 hp1 hp_top hq_top hc5 u
  have hpow_int : Integrable (fun x ↦ |W1p.value u x| ^ q.toReal)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine ((Lp.memLp (W1p.valueL (toW1q hΩ p q u))).integrable_norm_rpow hq_ne hq_top).congr ?_
    filter_upwards [value_toW1q_ae hΩ p q u] with x hx
    rw [W1p.valueL_apply, Real.norm_eq_abs, hx]
  have hF_dom : Integrable (fun x ↦
      (1 / q.toReal) * (lam + ε) * |W1p.value u x| ^ q.toReal + MF)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (hpow_int.const_mul _).add (integrable_const MF)
  have hpow_bdry : Integrable (fun x ↦ |traceLq hΩ p q hq_top u x| ^ q.toReal)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine ((Lp.memLp (traceLq hΩ p q hq_top u)).integrable_norm_rpow hq_ne hq_top).congr ?_
    exact Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs]
  have hG_dom : Integrable (fun x ↦
      (1 / q.toReal) * (mu + ε) * |traceLq hΩ p q hq_top u x| ^ q.toReal + MG)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (hpow_bdry.const_mul _).add (integrable_const MG)
  have hlamPos_nn : 0 ≤ lamPos := by rw [hlamPos_def]; exact le_max_right _ 0
  have hmuPos_nn : 0 ≤ muPos := by rw [hmuPos_def]; exact le_max_right _ 0
  have hid_div : ∀ a b c d : ℝ, d ≠ 0 → (a * b) * c = (b / d) * (a * (d * c)) :=
    fun a b c d hd ↦ by field_simp [hd]
  have hF_le : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), primitiveF f x (W1p.value u x)) ≤
      (lamPos / piQ) * ((1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) +
      MF * ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) Set.univ).toReal := by
    have h1 := integral_mono_ae hint_F hF_dom (hMF.mono fun x hx ↦ hx (W1p.value u x))
    rw [integral_const_mul_add_eq hpow_int,
      integral_abs_value_rpow_eq_norm_rpow hΩ p q hq_ne hq_top u,
      K_q_W_one_zero_eq hΩ p q hq_ne hq_top u] at h1
    have hpi_K : piQ * K_q_W hΩ 1 0 p q hq_top u ≤ weightedEnergy Ω c₂ q (toW1q hΩ p q u) := by
      rw [hpiQ_def]; exact Lambda_q_mul_K_q_W_le hΩ hc₂_nn hc2_neu p q hq_top u
    have hlam_bound : ((1 / q.toReal) * (lam + ε)) * K_q_W hΩ 1 0 p q hq_top u ≤
        (lamPos / piQ) * ((1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) := by
      have hK_nn : 0 ≤ K_q_W hΩ 1 0 p q hq_top u := K_q_W_nonneg hΩ hc2_neu p q hq_top u
      have hlam_le : lam + ε ≤ lamPos := by rw [hlamPos_def]; exact le_max_left _ 0
      calc ((1 / q.toReal) * (lam + ε)) * K_q_W hΩ 1 0 p q hq_top u
          ≤ ((1 / q.toReal) * lamPos) * K_q_W hΩ 1 0 p q hq_top u :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlam_le hq_inv_nn) hK_nn
        _ = (lamPos / piQ) * ((1 / q.toReal) * (piQ * K_q_W hΩ 1 0 p q hq_top u)) :=
            hid_div _ _ _ _ hpiQ_pos.ne'
        _ ≤ (lamPos / piQ) * ((1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpi_K hq_inv_nn)
              (div_nonneg hlamPos_nn hpiQ_pos.le)
    exact h1.trans (add_le_add_left hlam_bound _)
  have hG_le : (∫ x, primitiveG g x (traceLq hΩ p q hq_top u x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
      (muPos / gammaQ) * ((1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) +
      MG * (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Set.univ).toReal := by
    have h1 := integral_mono_ae hint_G hG_dom
      (hMG.mono fun x hx ↦ hx (traceLq hΩ p q hq_top u x))
    rw [integral_const_mul_add_eq hpow_bdry,
      integral_abs_traceLq_rpow_eq_norm_rpow hΩ p q hq_ne hq_top u,
      K_q_W_zero_one_eq hΩ p q hq_ne hq_top u] at h1
    have hgamma_K :
        gammaQ * K_q_W hΩ 0 1 p q hq_top u ≤ weightedEnergy Ω c₂ q (toW1q hΩ p q u) := by
      rw [hgammaQ_def]; exact Lambda_q_mul_K_q_W_le hΩ hc₂_nn hc2_stek p q hq_top u
    have hmu_bound : ((1 / q.toReal) * (mu + ε)) * K_q_W hΩ 0 1 p q hq_top u ≤
        (muPos / gammaQ) * ((1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) := by
      have hK_nn : 0 ≤ K_q_W hΩ 0 1 p q hq_top u := K_q_W_nonneg hΩ hc2_stek p q hq_top u
      have hmu_le : mu + ε ≤ muPos := by rw [hmuPos_def]; exact le_max_left _ 0
      calc ((1 / q.toReal) * (mu + ε)) * K_q_W hΩ 0 1 p q hq_top u
          ≤ ((1 / q.toReal) * muPos) * K_q_W hΩ 0 1 p q hq_top u :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmu_le hq_inv_nn) hK_nn
        _ = (muPos / gammaQ) * ((1 / q.toReal) * (gammaQ * K_q_W hΩ 0 1 p q hq_top u)) :=
            hid_div _ _ _ _ hgammaQ_pos.ne'
        _ ≤ (muPos / gammaQ) * ((1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgamma_K hq_inv_nn)
              (div_nonneg hmuPos_nn hgammaQ_pos.le)
    exact h1.trans (add_le_add_left hmu_bound _)
  rw [nonlinearFunctional_def hΩ c₁ c₂ f g p q hq_top u]
  have hE1_nn : 0 ≤ (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) :=
    mul_nonneg hp_inv_nn (weightedEnergy_nonneg hc₁_nn _)
  have hδ_le1 : δ ≤ 1 := by
    rw [hδ_def]
    exact sub_le_self _ (div_nonneg hmuPos_nn hgammaQ_pos.le) |>.trans
      (sub_le_self 1 (div_nonneg hlamPos_nn hpiQ_pos.le))
  exact energy_lower_algebra_2 hE1_nn hδ_le1 hδ_def hC_hat_def hF_le hG_le

/-- Theorem 3 (`Manuscript.tex:212`, repaired over unconstrained `\Pi_q = \Lambda_q(1,0)` and
`\Gamma_q = \Lambda_q(0,1)`): if `(C1)`--`(C5)` hold and
`\limsup_{|u|\to\infty} q F(x,u)/|u|^q \le \lambda < \Pi_q`,
`\limsup_{|u|\to\infty} q G(x,u)/|u|^q \le \mu < \Gamma_q` uniformly on `\overline{\Omega}` with
`\Pi_q \mu + \Gamma_q \lambda < \Pi_q \Gamma_q`, then `(1)` admits at least one weak solution in
`W^{1,r}(\Omega)`. -/
theorem exists_weakSolution_of_below_steklov_neumann_line {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    {lam mu : ℝ}
    (hasymp_F : UniformAsymptoticRpowBound Ω q.toReal (primitiveF f) (fun _ ↦ lam))
    (hasymp_G : UniformAsymptoticRpowBound Ω q.toReal (primitiveG g) (fun _ ↦ mu))
    (hlam_lt : lam < Lambda_q hΩ c₂ 1 0 p q hq_top)
    (hmu_lt : mu < Lambda_q hΩ c₂ 0 1 p q hq_top)
    (hline : Lambda_q hΩ c₂ 1 0 p q hq_top * mu + Lambda_q hΩ c₂ 0 1 p q hq_top * lam <
      Lambda_q hΩ c₂ 1 0 p q hq_top * Lambda_q hΩ c₂ 0 1 p q hq_top) :
    ∃ u : W1p volume Ω (max p q), IsWeakSolution hΩ c₁ c₂ f g p q hq_top u := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨_, hc₂_mem, _, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    simp [h_empty] at hc₁_pos
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hsurf_eq : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) univ =
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      euclideanSurfaceMeasure_univ]
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨hsurf_eq ▸ euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  let piQ := Lambda_q hΩ c₂ 1 0 p q hq_top
  let gammaQ := Lambda_q hΩ c₂ 0 1 p q hq_top
  have hc2_neu : CondC2 Ω 1 0 := by
    rw [condC2_iff]
    refine ⟨memLp_const 1, memLp_const 0, Eventually.of_forall fun _ ↦ zero_le_one,
      Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
    simp only [Pi.one_apply, Pi.zero_apply, integral_const, Measure.real,
      Measure.restrict_apply_univ, smul_eq_mul, mul_one, mul_zero, add_zero]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne
  have hc2_stek : CondC2 Ω 0 1 := by
    rw [condC2_iff]
    refine ⟨memLp_const 0, memLp_const 1, Eventually.of_forall fun _ ↦ le_rfl,
      Eventually.of_forall fun _ ↦ zero_le_one, ?_⟩
    simp only [Pi.zero_apply, integral_zero, Pi.one_apply, integral_const, Measure.real,
      smul_eq_mul, mul_one, zero_add]
    rw [hsurf_eq]
    exact ENNReal.toReal_pos
      (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hΩ_ne).ne'
      (euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ).ne
  have hpiQ_pos : 0 < piQ := by
    obtain ⟨h1, h2⟩ := lambda_q_le_Lambda_q hN hΩ hconn hc2_neu p q hp_top hq1 hq_top
      hc₂_mem hc₂_nn hc₂_pos
    exact lt_of_lt_of_le h1 h2
  have hgammaQ_pos : 0 < gammaQ := by
    obtain ⟨h1, h2⟩ := lambda_q_le_Lambda_q hN hΩ hconn hc2_stek p q hp_top hq1 hq_top
      hc₂_mem hc₂_nn hc₂_pos
    exact lt_of_lt_of_le h1 h2
  have hrem_line : 0 < piQ * gammaQ - (piQ * mu + gammaQ * lam) := sub_pos.mpr hline
  let ε : ℝ := min ((piQ - lam) / 2)
    (min ((gammaQ - mu) / 2)
      ((piQ * gammaQ - (piQ * mu + gammaQ * lam)) / (2 * (piQ + gammaQ))))
  have hε_pos : 0 < ε := by
    refine lt_min (half_pos (sub_pos.mpr hlam_lt)) (lt_min (half_pos (sub_pos.mpr hmu_lt)) ?_)
    exact div_pos hrem_line (by positivity)
  have hlam_eps_lt : lam + ε < piQ := by
    have : ε ≤ (piQ - lam) / 2 := min_le_left _ _
    linarith
  have hmu_eps_lt : mu + ε < gammaQ := by
    have : ε ≤ (gammaQ - mu) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hline_eps : piQ * (mu + ε) + gammaQ * (lam + ε) < piQ * gammaQ := by
    have h1 : ε ≤ (piQ * gammaQ - (piQ * mu + gammaQ * lam)) / (2 * (piQ + gammaQ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε * (2 * (piQ + gammaQ)) ≤ piQ * gammaQ - (piQ * mu + gammaQ * lam) :=
      (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  let lamPos : ℝ := max (lam + ε) 0
  let muPos : ℝ := max (mu + ε) 0
  let δ : ℝ := 1 - lamPos / piQ - muPos / gammaQ
  have hδ_pos : 0 < δ := by
    dsimp only [δ, lamPos, muPos]
    rcases le_total (lam + ε) 0 with hlam0 | hlam0 <;>
      rcases le_total (mu + ε) 0 with hmu0 | hmu0
    · rw [max_eq_right hlam0, max_eq_right hmu0]; norm_num
    · rw [max_eq_right hlam0, max_eq_left hmu0, zero_div, sub_zero, sub_pos]
      exact (div_lt_one hgammaQ_pos).mpr hmu_eps_lt
    · rw [max_eq_left hlam0, max_eq_right hmu0, zero_div, sub_zero, sub_pos]
      exact (div_lt_one hpiQ_pos).mpr hlam_eps_lt
    · rw [max_eq_left hlam0, max_eq_left hmu0]
      have hprod : 0 < piQ * gammaQ := mul_pos hpiQ_pos hgammaQ_pos
      have hdiv : (lam + ε) / piQ + (mu + ε) / gammaQ =
          (piQ * (mu + ε) + gammaQ * (lam + ε)) / (piQ * gammaQ) := by
        field_simp [hpiQ_pos.ne', hgammaQ_pos.ne']; ring
      linarith [(div_lt_one hprod).mpr hline_eps]
  obtain ⟨MF, _, hMF⟩ := exists_primitive_le_of_uniformAsymptoticRpowBound_ae
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) hΩ
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun _ hx ↦ subset_closure hx)
    hq_pos (continuous_primitiveF_on_closure hc3)
    (M_L := |lam|) (Eventually.of_forall fun _ ↦ le_rfl) hasymp_F hε_pos
  obtain ⟨MG, _, hMG⟩ := exists_primitive_le_of_uniformAsymptoticRpowBound_ae
    (μ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) hΩ
    (by rw [euclideanSurfaceMeasure_def]
        exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet
          fun _ hx ↦ frontier_subset_closure hx)
    hq_pos (continuous_primitiveG_on_closure hc3)
    (M_L := |mu|) (Eventually.of_forall fun _ ↦ le_rfl) hasymp_G hε_pos
  let C_hat : ℝ := MF * ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) Set.univ).toReal +
    MG * (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Set.univ).toReal + 1
  exact exists_weakSolution_of_energy_coercive hN hΩ hconn hc1 hc3 hp1 hp_top hq1 hq_top
    hc4 hc5 hδ_pos (C := C_hat) fun u ↦
      nonlinearFunctional_ge_of_below_line hN hΩ hc1 hc3 hc2_neu hc2_stek hp1 hp_top hq1 hq_top
        hc4 hc5 rfl rfl rfl rfl rfl rfl hpiQ_pos hgammaQ_pos hMF hMG u

private lemma weakFormB_zero_left {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (φ : W1p volume Ω (max p q)) :
    weakFormB hΩ c₁ c₂ p q 0 φ = 0 := by
  have hp0 : toW1p hΩ p q 0 = 0 := map_zero _
  have hq0 : toW1q hΩ p q 0 = 0 := map_zero _
  have hval0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      W1p.value (0 : W1p volume Ω (max p q)) x = 0 := by
    rw [← W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ (max p q) _
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₁ x * (|W1p.value (0 : W1p volume Ω (max p q)) x| ^ (p.toReal - 2) *
        W1p.value (0 : W1p volume Ω (max p q)) x) * W1p.value φ x = 0 :=
    integral_eq_zero_of_ae (hval0.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
  have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₂ x * (|W1p.value (0 : W1p volume Ω (max p q)) x| ^ (q.toReal - 2) *
        W1p.value (0 : W1p volume Ω (max p q)) x) * W1p.value φ x = 0 :=
    integral_eq_zero_of_ae (hval0.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
  rw [weakFormB_def, hp0, hq0, pLaplacePairing_zero_left, pLaplacePairing_zero_left, h1, h2]
  ring

/-- Concrete intended-domain joint non-vacuity witness on `unitBallR2` (`N = 2`, `p = 3`, `q = 2`,
`c_1 = c_2 = m = \rho = 1`, `f(x,u) = 1`, `g(x,u) = 0`, `\lambda = \mu = 0`), verifying that all
hypotheses of `exists_weakSolution_of_lt_Lambda_q` and
`exists_weakSolution_of_below_steklov_neumann_line` are simultaneously inhabited and produce a
non-trivial (`u \neq 0`) weak solution. -/
theorem exists_nonresonance_weak_solution_witness_unitBallR2 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := unitBallR2
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      isBoundedLipschitzDomain_unitBallR2
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let _ : Fact (1 ≤ max (3 : ℝ≥0∞) 2) := ⟨by norm_num⟩
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
    CondC1 Ω 1 1 ∧ CondC2 Ω 1 1 ∧ CondC3 Ω f₀ 0 ∧
      CondC4 Ω (max (3 : ℝ≥0∞) 2) 1 1 0 f₀ ∧ CondC5 Ω (max (3 : ℝ≥0∞) 2) 1 1 0 0 ∧
      0 < Lambda_q hΩ 1 1 1 3 2 ENNReal.ofNat_ne_top ∧
      (∃ u : W1p volume Ω (max (3 : ℝ≥0∞) 2),
        u ≠ 0 ∧ IsWeakSolution hΩ 1 1 f₀ 0 3 2 ENNReal.ofNat_ne_top u) := by
  intro Ω hΩ _ _ _ f₀
  have hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [show (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 from coe_unitBallR2]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, by rw [coe_unitBallR2]; simp⟩
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hsurf_eq : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) univ =
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      euclideanSurfaceMeasure_univ]
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨hsurf_eq ▸ euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have hvol_pos : 0 < (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne
  have hc1 : CondC1 Ω 1 1 := by
    rw [condC1_iff]
    refine ⟨memLp_const 1, memLp_const 1, Eventually.of_forall fun _ ↦ zero_le_one,
      Eventually.of_forall fun _ ↦ zero_le_one, ?_, ?_⟩ <;>
    · simp only [Pi.one_apply, integral_const, Measure.real, smul_eq_mul, mul_one]; exact hvol_pos
  have hc2 : CondC2 Ω 1 1 := by
    rw [condC2_iff]
    refine ⟨memLp_const 1, memLp_const 1, Eventually.of_forall fun _ ↦ zero_le_one,
      Eventually.of_forall fun _ ↦ zero_le_one, ?_⟩
    have hsurf_pos :
        0 < (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
      rw [hsurf_eq]
      exact ENNReal.toReal_pos
        (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hΩ_ne).ne'
        (euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ).ne
    simp only [Pi.one_apply, integral_const, Measure.real, smul_eq_mul, mul_one]
    linarith
  have hc3 : CondC3 Ω f₀ 0 := by
    rw [condC3_iff]
    exact ⟨continuousOn_const, continuousOn_const⟩
  have hc4 : CondC4 Ω (max (3 : ℝ≥0∞) 2) 1 1 0 f₀ := by
    rw [condC4_iff]
    refine ⟨zero_lt_one, zero_lt_one,
      (subcriticalInteriorExponent_iff 2 (max (3 : ℝ≥0∞) 2) 0).mpr
        ⟨le_rfl, fun hlt ↦ by norm_num at hlt⟩,
      Eventually.of_forall fun _ _ ↦ ?_⟩
    dsimp only [f₀]
    norm_num
  have hc5 : CondC5 Ω (max (3 : ℝ≥0∞) 2) 1 1 0 0 := by
    rw [condC5_iff]
    refine ⟨zero_lt_one, zero_lt_one,
      (subcriticalBoundaryExponent_iff 2 (max (3 : ℝ≥0∞) 2) 0).mpr
        ⟨le_rfl, fun hlt ↦ by norm_num at hlt⟩,
      Eventually.of_forall fun _ _ ↦ by simp⟩
  obtain ⟨hlam_pos, hlam_le⟩ := lambda_q_le_Lambda_q (by norm_num : 2 ≤ 2) hΩ hconn hc2 3 2
    ENNReal.ofNat_ne_top (by norm_num) ENNReal.ofNat_ne_top (memLp_const 1)
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (by simp only [integral_const, Measure.real, smul_eq_mul, mul_one]; exact hvol_pos)
  have hLam_pos : 0 < Lambda_q hΩ 1 1 1 3 2 ENNReal.ofNat_ne_top := lt_of_lt_of_le hlam_pos hlam_le
  have hF0 : ∀ x u, primitiveF f₀ x u = u := fun x u ↦ by
    rw [primitiveF_def]; simp [f₀]
  have hG0 : ∀ x u, primitiveG (0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) x u = 0 := fun x u ↦ by
    rw [primitiveG_def]; simp
  have hasympF : UniformAsymptoticRpowBound Ω (2 : ℝ≥0∞).toReal (primitiveF f₀)
      (fun x ↦ 0 * (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
    rw [uniformAsymptoticRpowBound_iff]
    intro ε hε
    refine ⟨max 1 (2 / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x _ u hu ↦ ?_⟩
    rw [hF0]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, zero_mul, zero_add]
    have hu_ge1 : 1 ≤ |u| := (le_max_left 1 (2 / ε)).trans hu
    have hu_ge_eps : 2 / ε ≤ |u| := (le_max_right 1 (2 / ε)).trans hu
    have hu_pos : 0 < |u| := lt_of_lt_of_le zero_lt_one hu_ge1
    have hsq_pos : 0 < |u| ^ 2 := sq_pos_of_pos hu_pos
    rw [div_le_iff₀ hsq_pos]
    have h1 : 2 ≤ ε * |u| := (div_le_iff₀' hε).mp hu_ge_eps
    have h2 : 2 * u ≤ 2 * |u| := mul_le_mul_of_nonneg_left (le_abs_self u) (by norm_num)
    have h3 : ε * |u| * |u| = ε * |u| ^ 2 := by ring
    nlinarith
  have hasympG : UniformAsymptoticRpowBound Ω (2 : ℝ≥0∞).toReal
      (primitiveG (0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ))
      (fun x ↦ 0 * (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
    rw [uniformAsymptoticRpowBound_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, fun x _ u _ ↦ ?_⟩
    rw [hG0]
    simp [hε.le]
  obtain ⟨u, hu_sol⟩ :=
    exists_weakSolution_of_lt_Lambda_q (by norm_num : 2 ≤ 2) hΩ hconn hc1 hc2 hc3
      (by norm_num) ENNReal.ofNat_ne_top (by norm_num) ENNReal.ofNat_ne_top hc4 hc5
      (lam := 0) (mu := 0) hasympF hasympG (by simpa using hLam_pos)
  refine ⟨hc1, hc2, hc3, hc4, hc5, hLam_pos, u, ?_, hu_sol⟩
  intro hu0
  obtain ⟨φ, hφ_def⟩ : ∃ φ : W1p volume Ω (max 3 2),
      φ = constantW1p (m := volume) (p := max 3 2) Ω hΩ_bdd 1 := ⟨_, rfl⟩
  have htest := (isWeakSolution_iff hΩ 1 1 f₀ 0 3 2 ENNReal.ofNat_ne_top u).mp hu_sol φ
  have hB0 : weakFormB hΩ 1 1 3 2 u φ = 0 := by
    rw [hu0]
    exact weakFormB_zero_left hΩ 1 1 3 2 φ
  have hint_zero : ∫ x, (0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) x
      (traceLq hΩ 3 2 ENNReal.ofNat_ne_top u x) *
      traceLq hΩ 3 2 ENNReal.ofNat_ne_top φ x
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by simp)
  have hφ_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), f₀ x (W1p.value u x) * W1p.value φ x =
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), f₀ x (W1p.value u x) * W1p.value φ x
        = ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) := by
          refine integral_congr_ae ?_
          have hφ_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              W1p.value φ x = 1 := by
            rw [hφ_def]
            exact value_constantW1p_ae (m := volume) (p := max 3 2) Ω hΩ_bdd 1
          filter_upwards [hφ_ae] with x hx
          dsimp only [f₀]
          rw [one_mul, hx]
      _ = (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) Set.univ).toReal := by
          simp [Measure.real]
  linarith

end NonresonanceTheorems

end Papers.arxiv_2507_08229
