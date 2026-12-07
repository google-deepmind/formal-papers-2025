module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Lafargue, Adriana Laurindo
   Monteiro, Emmanuelle Claeys, Laurent Risser, Jean-Michel Loubes, "Exposing the Illusion of
   Fairness: Auditing Vulnerabilities to Distributional Manipulation Attacks", arXiv:2507.20708
   (v3), https://arxiv.org/abs/2507.20708. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2507_20708.Defs
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Monge–Kantorovich Fairwashing Projection, Counterexamples, and Gradient Formulas

Formalization of the Monge–Kantorovich $W_2$ projection framework of Lafargue, Monteiro, Claeys,
Risser, and Loubes (`arXiv:2507.20708v3`) under standard Lean axioms.

## Source correspondence & errata

* Section 5.2 (`\label{sec:monge_kanto_proj}`, `main_all.tex:279-309`), Appendix G
  (`prop:extproje`, `main_all.tex:994-1008`), and Appendix H.2–H.3 (`1023-1067`): sufficiency of
  best-response maps via Kantorovich dual certificates
  (`isOptimalCoupling_graphPlan_swap_of_isBestResponseMap`,
  `isDualCertificate_of_isBestResponseMap_univ`, `wassersteinEDist_two_map_sq_eq_integral`,
  `wassersteinEDist_two_map_le_of_momentConstraintSet`,
  `wassersteinEDist_two_map_le_of_momentIneqConstraintSet`).
* Erratum (necessity in `thm:empirical` and `prop:extproje`): an optimal Kantorovich plan can split
  mass from an empirical atom even on a compact convex set under Slater's condition and smooth
  constraints (`exists_empirical_wasserstein_minimizer_not_pushforward`).
* Erratum (`main_all.tex:309`): `∇ ‖· - z‖²(x) = 2 • (x - z) ≠ 2 • (z - x)`
  (`hasGradientAt_mkLagrangianObj`, `gradient_norm_sq_sub_ne_reversed`).
* Erratum (Algorithm 3, `app:alg:MK_c_proj`, `main_all.tex:1396-1398`): the signs `d_0, d_1` are
  swapped (`hasGradientAt_alg3_inc`, `hasGradientAt_alg3_dec`, `gradient_alg3_sign_swap_ne`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Gradient

namespace Papers.arxiv_2507_20708

section KantorovichProjection

section CostDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- Pointwise Monge–Kantorovich Lagrangian transport cost
`‖x - y‖² - ∑ j, λ_j Φ_j(x)` for fairness moment multipliers `lam`. -/
def mkLagrangianCost {k : ℕ} (Φ : E → Fin k → ℝ) (lam : Fin k → ℝ) (x y : E) : ℝ :=
  dist x y ^ 2 - ∑ j, lam j * Φ x j

/-- Definitional equation for `mkLagrangianCost`. -/
theorem mkLagrangianCost_def {k : ℕ} (Φ : E → Fin k → ℝ) (lam : Fin k → ℝ) :
    mkLagrangianCost Φ lam = fun x y ↦ dist x y ^ 2 - ∑ j, lam j * Φ x j := by rfl

/-- Pointwise evaluation of `mkLagrangianCost`. -/
@[simp]
theorem mkLagrangianCost_apply {k : ℕ} (Φ : E → Fin k → ℝ) (lam : Fin k → ℝ) (x y : E) :
    mkLagrangianCost Φ lam x y = dist x y ^ 2 - ∑ j, lam j * Φ x j := by rfl

/-- Best-response condition on a subset `K`: for every `y ∈ K`, `T y ∈ K` and `T y` minimizes
`x ↦ mkLagrangianCost Φ lam x y` over `K`. -/
def IsBestResponseMap {k : ℕ} (K : Set E) (Φ : E → Fin k → ℝ) (lam : Fin k → ℝ)
    (T : E → E) : Prop :=
  ∀ y ∈ K, T y ∈ K ∧ IsMinOn (fun x ↦ mkLagrangianCost Φ lam x y) K (T y)

/-- Definitional equation for `IsBestResponseMap`. -/
theorem isBestResponseMap_def {k : ℕ} (K : Set E) (Φ : E → Fin k → ℝ) (lam : Fin k → ℝ)
    (T : E → E) :
    IsBestResponseMap K Φ lam T =
      (∀ y ∈ K, T y ∈ K ∧ IsMinOn (fun x ↦ mkLagrangianCost Φ lam x y) K (T y)) := by rfl

/-- Characterization of `IsBestResponseMap`. -/
@[simp]
theorem isBestResponseMap_iff {k : ℕ} {K : Set E} {Φ : E → Fin k → ℝ} {lam : Fin k → ℝ}
    {T : E → E} :
    IsBestResponseMap K Φ lam T ↔
      ∀ y ∈ K, T y ∈ K ∧ IsMinOn (fun x ↦ mkLagrangianCost Φ lam x y) K (T y) := by rfl

private lemma edist_rpow_two_eq_ofReal_dist_sq (x y : E) :
    edist x y ^ (2 : ℝ) = ENNReal.ofReal (dist x y ^ 2) := by
  rw [edist_dist, ENNReal.ofReal_pow dist_nonneg, ← ENNReal.rpow_two]

end CostDefs

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

omit [PseudoMetricSpace E] in
private lemma ae_mem_map_of_bestResponse {K : Set E} {Q : Measure E} (hK : MeasurableSet K)
    (hQK : Q Kᶜ = 0) {T : E → E} (hT : Measurable T) (hTK : ∀ y ∈ K, T y ∈ K) :
    (Q.map T) Kᶜ = 0 := by
  rw [Measure.map_apply hT hK.compl]
  refine measure_mono_null ?_ hQK
  intro y hy hyK
  exact hy (hTK y hyK)

private lemma measurable_edist_rpow_two (hd : Measurable fun z : E × E ↦ edist z.1 z.2) :
    Measurable fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ) := by
  simpa only [ENNReal.rpow_two] using hd.pow_const 2

private lemma measurable_mkPotentials {k : ℕ} (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ) (lam : Fin k → ℝ) {T : E → E}
    (hT : Measurable T) :
    Measurable (fun x ↦ ∑ j, lam j * Φ x j) ∧
      Measurable (fun y ↦ mkLagrangianCost Φ lam (T y) y) := by
  have hφ : Measurable (fun x ↦ ∑ j, lam j * Φ x j) := Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hΦ)
  have hd_real : Measurable fun z : E × E ↦ dist z.1 z.2 := by
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hd.ennreal_toReal
  exact ⟨hφ, ((hd_real.comp (hT.prodMk measurable_id)).pow_const 2).sub (hφ.comp hT)⟩

private lemma ae_mem_dualContactSet_graphSwap {k : ℕ} {Q : Measure E} {Φ : E → Fin k → ℝ}
    (hΦ : Measurable Φ) (lam : Fin k → ℝ) {T : E → E} (hT : Measurable T)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) :
    ∀ᵐ z ∂(Q.map fun y ↦ (T y, y)),
      z ∈ TauCeti.dualContactSet (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (fun x ↦ ∑ j, lam j * Φ x j) (fun y ↦ mkLagrangianCost Φ lam (T y) y) := by
  let φ : E → ℝ := fun x ↦ ∑ j, lam j * Φ x j
  let ψ : E → ℝ := fun y ↦ mkLagrangianCost Φ lam (T y) y
  let c : E × E → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  obtain ⟨hφm, hψm⟩ := measurable_mkPotentials hd hΦ lam hT
  have hcon_m := TauCeti.measurableSet_dualContactSet (measurable_edist_rpow_two hd) hφm hψm
  have hpair : Measurable fun y ↦ (T y, y) := hT.prodMk measurable_id
  change ∀ᵐ z ∂(Q.map fun y ↦ (T y, y)), z ∈ TauCeti.dualContactSet c φ ψ
  rw [ae_iff, ← Set.compl_def, Measure.map_apply hpair hcon_m.compl]
  have hsub : (fun y ↦ (T y, y)) ⁻¹' (TauCeti.dualContactSet c φ ψ)ᶜ = ∅ := by
    ext y
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    refine TauCeti.mem_dualContactSet_iff_ofReal_eq.2 ⟨?_, ?_⟩
    · dsimp only [c, φ, ψ]; rw [mkLagrangianCost_apply]; linarith [sq_nonneg (dist (T y) y)]
    · dsimp only [c, φ, ψ]; rw [mkLagrangianCost_apply, edist_rpow_two_eq_ofReal_dist_sq]
      congr 1; ring
  rw [hsub, measure_empty]

private lemma lintegral_graphSwap_dist_sq (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {Q : Measure E} {T : E → E} (hT : Measurable T)
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q) :
    ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(Q.map fun y ↦ (T y, y)) =
      ENNReal.ofReal (∫ y, dist (T y) y ^ 2 ∂Q) := by
  have hpair : Measurable fun y ↦ (T y, y) := hT.prodMk measurable_id
  rw [lintegral_map (measurable_edist_rpow_two hd) hpair]
  refine (lintegral_congr fun y ↦ edist_rpow_two_eq_ofReal_dist_sq (T y) y).trans ?_
  exact (ofReal_integral_eq_lintegral_ofReal hdist (.of_forall fun _ ↦ sq_nonneg _)).symm

/-- Optimality of the reversed graph coupling `Q.map (fun y ↦ (T y, y))` between `Q.map T` and
`Q` for the squared distance cost when `T` is a best-response map on `K`. -/
theorem isOptimalCoupling_graphPlan_swap_of_isBestResponseMap
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {k : ℕ} {K : Set E} (hK : MeasurableSet K) {Q : Measure E} [IsProbabilityMeasure Q]
    (hQK : Q Kᶜ = 0) {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ) (lam : Fin k → ℝ)
    {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap K Φ lam T) :
    TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (Q.map fun y ↦ (T y, y)) (Q.map T) Q := by
  have hπ : TauCeti.IsCoupling (Q.map fun y ↦ (T y, y)) (Q.map T) Q :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hT.aemeasurable aemeasurable_id
      rfl Measure.map_id
  obtain ⟨hφm, hψm⟩ := measurable_mkPotentials hd hΦ lam hT
  have hAK := ae_mem_map_of_bestResponse hK hQK hT fun y hy ↦ (hBR y hy).1
  have hfeas : ∀ x ∈ K, ∀ y ∈ K, ENNReal.ofReal ((∑ j, lam j * Φ x j) +
      mkLagrangianCost Φ lam (T y) y) ≤ edist x y ^ (2 : ℝ) := fun x hx y hy ↦ by
    have hmin := isMinOn_iff.mp (hBR y hy).2 x hx
    rw [edist_rpow_two_eq_ofReal_dist_sq]
    exact ENNReal.ofReal_le_ofReal (by simp only [mkLagrangianCost_apply] at hmin ⊢; linarith)
  exact hπ.isOptimalCoupling_of_ae_mem_dualContactSet hAK hQK
    hφm.aemeasurable hψm.aemeasurable hfeas (ae_mem_dualContactSet_graphSwap hΦ lam hT hd)

/-- Dual certificate for a best-response map on `Set.univ` under integrability of the
potentials. -/
theorem isDualCertificate_of_isBestResponseMap_univ
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {k : ℕ} {Q : Measure E} [IsProbabilityMeasure Q]
    {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ) (lam : Fin k → ℝ)
    {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap Set.univ Φ lam T)
    (hΦint : ∀ j, Integrable (fun x ↦ Φ x j) (Q.map T))
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q) :
    TauCeti.IsDualCertificate (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (Q.map fun y ↦ (T y, y)) (Q.map T) Q
      (fun x ↦ ∑ j, lam j * Φ x j) (fun y ↦ mkLagrangianCost Φ lam (T y) y) := by
  have hφint : Integrable (fun x ↦ ∑ j, lam j * Φ x j) (Q.map T) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hΦint j).const_mul (lam j)
  have hΦT_int : ∀ j, Integrable (fun y ↦ Φ (T y) j) Q := fun j ↦
    (integrable_map_measure ((measurable_pi_apply j).comp hΦ).aestronglyMeasurable
      hT.aemeasurable).1 (hΦint j)
  have hψint : Integrable (fun y ↦ mkLagrangianCost Φ lam (T y) y) Q :=
    hdist.sub (integrable_finsetSum Finset.univ fun j _ ↦ (hΦT_int j).const_mul (lam j))
  have hfeas : TauCeti.DualFeasible
      (fun z : E × E ↦ ((edist z.1 z.2 ^ (2 : ℝ) : ℝ≥0∞) : EReal))
      (fun x ↦ ∑ j, lam j * Φ x j) (fun y ↦ mkLagrangianCost Φ lam (T y) y) := by
    rw [TauCeti.dualFeasible_iff_ofReal_add_le]
    intro x y
    have hmin := isMinOn_iff.mp (hBR y (mem_univ y)).2 x (mem_univ x)
    rw [edist_rpow_two_eq_ofReal_dist_sq]
    exact ENNReal.ofReal_le_ofReal (by simp only [mkLagrangianCost_apply] at hmin ⊢; linarith)
  have hopt := isOptimalCoupling_graphPlan_swap_of_isBestResponseMap (Q := Q) hd MeasurableSet.univ
    (by simp) hΦ lam hT hBR
  exact ⟨hopt.toIsCoupling, hfeas, hφint, hψint, ae_mem_dualContactSet_graphSwap hΦ lam hT hd⟩

/-- Exact squared $2$-Wasserstein distance identity for a best-response pushforward map:
`W_2(T_\sharp Q, Q)^2 = \int \mathrm{dist}(T y, y)^2 \, dQ`. -/
theorem wassersteinEDist_two_map_sq_eq_integral
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {k : ℕ} {K : Set E} (hK : MeasurableSet K) {Q : Measure E} [IsProbabilityMeasure Q]
    (hQK : Q Kᶜ = 0) {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ) (lam : Fin k → ℝ)
    {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap K Φ lam T)
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q) :
    (TauCeti.wassersteinEDist 2 (Q.map T) Q).toReal ^ 2 = ∫ y, dist (T y) y ^ 2 ∂Q := by
  have hopt := isOptimalCoupling_graphPlan_swap_of_isBestResponseMap hd hK hQK hΦ lam hT hBR
  have hl : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(Q.map fun y ↦ (T y, y)) =
      TauCeti.wassersteinEDist 2 (Q.map T) Q ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using
      hopt.lintegral_edist_rpow_eq hd two_ne_zero ENNReal.ofNat_ne_top
  have hreal := congrArg ENNReal.toReal
    (hl.symm.trans (lintegral_graphSwap_dist_sq hd hT hdist))
  rwa [ENNReal.rpow_two, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal

/-- Finiteness of `W_2(T_\sharp Q, Q)` whenever the squared displacement is `Q`-integrable. -/
theorem wassersteinEDist_two_map_ne_top
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {Q : Measure E} {T : E → E} (hT : Measurable T)
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q) :
    TauCeti.wassersteinEDist 2 (Q.map T) Q ≠ ⊤ := by
  have hπ : TauCeti.IsCoupling (Q.map fun y ↦ (T y, y)) (Q.map T) Q :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hT.aemeasurable aemeasurable_id
      rfl Measure.map_id
  have hle : TauCeti.wassersteinEDist 2 (Q.map T) Q ^ (2 : ℝ) ≤
      ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(Q.map fun y ↦ (T y, y)) := by
    simpa only [ENNReal.toReal_ofNat] using
      TauCeti.wassersteinEDist_rpow_le_lintegral hd two_ne_zero ENNReal.ofNat_ne_top hπ
  have hpow_ne : TauCeti.wassersteinEDist 2 (Q.map T) Q ^ (2 : ℝ) ≠ ⊤ :=
    ne_top_of_le_ne_top ((lintegral_graphSwap_dist_sq hd hT hdist) ▸ ENNReal.ofReal_ne_top) hle
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hpow_ne
  exact hpow_ne rfl

/-- Direct coupling lower bound: for measures `P`, `Q` supported on `K` with integrable
moment features `Φ`, the Lagrangian objective of `T` bounds `W_2(P, Q)^2` from below. -/
theorem lagrangian_le_wassersteinEDist_two_rpow
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {k : ℕ} {K : Set E} {P Q : Measure E}
    (hPK : P Kᶜ = 0) (hQK : Q Kᶜ = 0) {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ)
    (lam : Fin k → ℝ) {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap K Φ lam T)
    (hΦP : ∀ j, Integrable (fun x ↦ Φ x j) P)
    (hΦQ : ∀ j, Integrable (fun y ↦ Φ (T y) j) Q)
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q) :
    ENNReal.ofReal (∫ y, dist (T y) y ^ 2 ∂Q +
      ∑ j, lam j * (∫ x, Φ x j ∂P - ∫ x, Φ x j ∂(Q.map T))) ≤
        TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) := by
  have hmap_int : ∀ j, ∫ x, Φ x j ∂(Q.map T) = ∫ y, Φ (T y) j ∂Q := fun j ↦
    integral_map hT.aemeasurable ((measurable_pi_apply j).comp hΦ).aestronglyMeasurable
  let φ : E → ℝ := fun x ↦ ∑ j, lam j * Φ x j
  let ψ : E → ℝ := fun y ↦ mkLagrangianCost Φ lam (T y) y
  have hφP : Integrable φ P :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hΦP j).const_mul (lam j)
  have hψQ : Integrable ψ Q :=
    hdist.sub (integrable_finsetSum Finset.univ fun j _ ↦ (hΦQ j).const_mul (lam j))
  have hval : ∫ y, dist (T y) y ^ 2 ∂Q +
      ∑ j, lam j * (∫ x, Φ x j ∂P - ∫ x, Φ x j ∂(Q.map T)) = ∫ x, φ x ∂P + ∫ y, ψ y ∂Q := by
    simp only [φ, ψ, mkLagrangianCost_apply]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hΦP j).const_mul (lam j),
      integral_sub hdist (integrable_finsetSum Finset.univ fun j _ ↦ (hΦQ j).const_mul (lam j)),
      integral_finsetSum Finset.univ fun j _ ↦ (hΦQ j).const_mul (lam j)]
    simp only [integral_const_mul, hmap_int, mul_sub, Finset.sum_sub_distrib]; ring
  have hbridge : TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) =
      TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) P Q := by
    simpa only [ENNReal.toReal_ofNat] using
      TauCeti.wassersteinEDist_rpow_eq_transportCost hd two_ne_zero ENNReal.ofNat_ne_top P Q
  rw [hval, hbridge]
  refine TauCeti.le_transportCost fun σ hσ ↦ ?_
  by_cases htop : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂σ = ⊤
  · rw [htop]; exact le_top
  have hσP := hσ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_iff.2 hPK)
  have hσQ := hσ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.2 hQK)
  have hc_int : Integrable (fun z : E × E ↦ dist z.1 z.2 ^ 2) σ := by
    have h := integrable_toReal_of_lintegral_ne_top (measurable_edist_rpow_two hd).aemeasurable htop
    simpa only [edist_rpow_two_eq_ofReal_dist_sq, ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have hsplit : ∫ x, φ x ∂P + ∫ y, ψ y ∂Q = ∫ z, (φ z.1 + ψ z.2) ∂σ :=
    (TauCeti.kantorovichDualValue_def P Q φ ψ).symm.trans
      (TauCeti.kantorovichDualValue_eq_integral hσ hφP hψQ)
  have hle_real : ∫ z, (φ z.1 + ψ z.2) ∂σ ≤ ∫ z, dist z.1 z.2 ^ 2 ∂σ := by
    refine integral_mono_ae (hσ.integrable_add_split hφP hψQ) hc_int ?_
    filter_upwards [hσP, hσQ] with z hz1 hz2
    have hmin := isMinOn_iff.mp (hBR z.2 hz2).2 z.1 hz1
    dsimp only [φ, ψ]; simp only [mkLagrangianCost_apply] at hmin ⊢; linarith
  rw [hsplit]
  calc
    ENNReal.ofReal (∫ z, (φ z.1 + ψ z.2) ∂σ) ≤ ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂σ) :=
      ENNReal.ofReal_le_ofReal hle_real
    _ = ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂σ := by
      rw [ofReal_integral_eq_lintegral_ofReal hc_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun z ↦ (edist_rpow_two_eq_ofReal_dist_sq z.1 z.2).symm

/-- Real-valued version of `lagrangian_le_wassersteinEDist_two_rpow` under finite second
moments on `P` and `Q`. -/
theorem lagrangian_le_wassersteinEDist_two_sq
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {k : ℕ} {K : Set E} {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPmom : TauCeti.HasFiniteMoment 2 P) (hQmom : TauCeti.HasFiniteMoment 2 Q)
    (hPK : P Kᶜ = 0) (hQK : Q Kᶜ = 0) {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ)
    (lam : Fin k → ℝ) {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap K Φ lam T)
    (hΦP : ∀ j, Integrable (fun x ↦ Φ x j) P)
    (hΦQ : ∀ j, Integrable (fun y ↦ Φ (T y) j) Q)
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q) :
    ∫ y, dist (T y) y ^ 2 ∂Q + ∑ j, lam j * (∫ x, Φ x j ∂P - ∫ x, Φ x j ∂(Q.map T)) ≤
      (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 := by
  have hne := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd
    hPmom).1 hQmom
  have hpow_ne : TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) ≠ ⊤ := by
    rw [ENNReal.rpow_two]; exact ENNReal.pow_ne_top hne
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hpow_ne).1
    (lagrangian_le_wassersteinEDist_two_rpow hd hPK hQK hΦ lam hT hBR hΦP hΦQ hdist)
  rwa [ENNReal.rpow_two, ENNReal.toReal_pow] at hreal

private lemma wassersteinEDist_two_map_le_of_nonneg_slack
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {k : ℕ} {K : Set E} (hK : MeasurableSet K) {P Q : Measure E}
    [IsProbabilityMeasure Q]
    (hPK : P Kᶜ = 0) (hQK : Q Kᶜ = 0) {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ)
    (lam : Fin k → ℝ) {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap K Φ lam T)
    (hΦP : ∀ j, Integrable (fun x ↦ Φ x j) P)
    (hΦQ : ∀ j, Integrable (fun y ↦ Φ (T y) j) Q)
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q)
    (hslack : 0 ≤ ∑ j, lam j * (∫ x, Φ x j ∂P - ∫ x, Φ x j ∂(Q.map T))) :
    TauCeti.wassersteinEDist 2 (Q.map T) Q ≤ TauCeti.wassersteinEDist 2 P Q := by
  have heq := wassersteinEDist_two_map_sq_eq_integral hd hK hQK hΦ lam hT hBR hdist
  have hne := wassersteinEDist_two_map_ne_top hd hT hdist
  have hle := lagrangian_le_wassersteinEDist_two_rpow hd hPK hQK hΦ lam hT hBR hΦP hΦQ hdist
  have hpow_le : TauCeti.wassersteinEDist 2 (Q.map T) Q ^ (2 : ℝ) ≤
      TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) := by
    calc
      TauCeti.wassersteinEDist 2 (Q.map T) Q ^ (2 : ℝ)
          = ENNReal.ofReal ((TauCeti.wassersteinEDist 2 (Q.map T) Q).toReal ^ 2) := by
            rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hne]
      _ = ENNReal.ofReal (∫ y, dist (T y) y ^ 2 ∂Q) := by rw [heq]
      _ ≤ ENNReal.ofReal (∫ y, dist (T y) y ^ 2 ∂Q +
            ∑ j, lam j * (∫ x, Φ x j ∂P - ∫ x, Φ x j ∂(Q.map T))) :=
            ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hslack)
      _ ≤ TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) := hle
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hpow_le

/-- Sufficiency of best-response maps for equality moment constraints: if `T_\sharp Q ∈
momentConstraintSet Φ t`, then `T_\sharp Q` minimizes `W_2(·, Q)` among all `P ∈
momentConstraintSet Φ t` supported on `K`. -/
theorem wassersteinEDist_two_map_le_of_momentConstraintSet
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {k : ℕ} {K : Set E} (hK : MeasurableSet K) {Q : Measure E} [IsProbabilityMeasure Q]
    (hQK : Q Kᶜ = 0) {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ) {t : Fin k → ℝ}
    {lam : Fin k → ℝ} {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap K Φ lam T)
    (hTfeas : Q.map T ∈ momentConstraintSet Φ t)
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q)
    {P : Measure E} (hPfeas : P ∈ momentConstraintSet Φ t) (hPK : P Kᶜ = 0) :
    TauCeti.wassersteinEDist 2 (Q.map T) Q ≤ TauCeti.wassersteinEDist 2 P Q := by
  rw [mem_momentConstraintSet_iff] at hTfeas hPfeas
  have : IsProbabilityMeasure P := hPfeas.1
  have hΦQ : ∀ j, Integrable (fun y ↦ Φ (T y) j) Q := fun j ↦
    (integrable_map_measure ((measurable_pi_apply j).comp hΦ).aestronglyMeasurable
      hT.aemeasurable).1 (hTfeas.2.1 j)
  refine wassersteinEDist_two_map_le_of_nonneg_slack hd hK hPK hQK hΦ lam hT hBR
    hPfeas.2.1 hΦQ hdist ?_
  exact (Finset.sum_eq_zero fun j _ ↦ by rw [hPfeas.2.2 j, hTfeas.2.2 j, sub_self, mul_zero]).ge

omit [PseudoMetricSpace E] in
/-- Empirical pushforward formula and coordinate average for `uniformProbMeasure Z`. -/
theorem map_uniformProbMeasure_and_integral [MeasurableSingletonClass E] {n k : ℕ}
    (Z : Fin n → E) (Φ : E → Fin k → ℝ) {T : E → E} (hT : Measurable T) :
    (uniformProbMeasure Z).map T = uniformProbMeasure (T ∘ Z) ∧
      ∀ j, ∫ x, Φ x j ∂((uniformProbMeasure Z).map T) = (n : ℝ)⁻¹ * ∑ i, Φ (T (Z i)) j := by
  refine ⟨map_uniformProbMeasure Z hT, fun j ↦ ?_⟩
  rw [map_uniformProbMeasure Z hT, integral_uniformProbMeasure (T ∘ Z) (fun x ↦ Φ x j)]
  simp only [Fintype.card_fin, smul_eq_mul, Function.comp_apply]

/-- Sufficiency of best-response maps specialized to empirical measures `Q = uniformProbMeasure Z`
supported on `K`. -/
theorem wassersteinEDist_two_uniformProbMeasure_map_le_of_momentConstraintSet
    [MeasurableSingletonClass E] (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {n k : ℕ} [NeZero n] (Z : Fin n → E) {K : Set E} (hK : MeasurableSet K)
    (hZK : ∀ i, Z i ∈ K) {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ) {t : Fin k → ℝ}
    {lam : Fin k → ℝ} {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap K Φ lam T)
    (hTmean : ∀ j, (n : ℝ)⁻¹ * ∑ i, Φ (T (Z i)) j = t j)
    {P : Measure E} (hPfeas : P ∈ momentConstraintSet Φ t) (hPK : P Kᶜ = 0) :
    TauCeti.wassersteinEDist 2 (uniformProbMeasure (T ∘ Z)) (uniformProbMeasure Z) ≤
      TauCeti.wassersteinEDist 2 P (uniformProbMeasure Z) := by
  let Q := uniformProbMeasure Z
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_uniformProbMeasure Z
  have hQK : Q Kᶜ = 0 := by
    dsimp only [Q]; rw [uniformProbMeasure_def, finiteProbMeasure_apply Z _ hK.compl]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Set.indicator_of_notMem (fun (hi : Z i ∈ Kᶜ) ↦ hi (hZK i)), mul_zero]
  have hmap := map_uniformProbMeasure_and_integral Z Φ hT
  have hTfeas : Q.map T ∈ momentConstraintSet Φ t := by
    rw [mem_momentConstraintSet_iff, hmap.1]
    exact ⟨isProbabilityMeasure_uniformProbMeasure (T ∘ Z),
      fun _ ↦ integrable_finiteProbMeasure _ _ _, fun j ↦ by rw [← hmap.1, hmap.2 j, hTmean j]⟩
  rw [← hmap.1]
  exact wassersteinEDist_two_map_le_of_momentConstraintSet hd hK hQK hΦ hT hBR hTfeas
    (integrable_finiteProbMeasure Z _ (fun y ↦ dist (T y) y ^ 2)) hPfeas hPK

/-- Sufficiency of best-response maps for inequality moment constraints under nonnegative
multipliers and complementary slackness. -/
theorem wassersteinEDist_two_map_le_of_momentIneqConstraintSet
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {k : ℕ} {K : Set E} (hK : MeasurableSet K) {Q : Measure E} [IsProbabilityMeasure Q]
    (hQK : Q Kᶜ = 0) {Φ : E → Fin k → ℝ} (hΦ : Measurable Φ) {t : Fin k → ℝ}
    {lam : Fin k → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {T : E → E} (hT : Measurable T) (hBR : IsBestResponseMap K Φ lam T)
    (hTfeas : Q.map T ∈ momentIneqConstraintSet Φ t)
    (hcs : ∑ j, lam j * (t j - ∫ x, Φ x j ∂(Q.map T)) = 0)
    (hdist : Integrable (fun y ↦ dist (T y) y ^ 2) Q)
    {P : Measure E} (hPfeas : P ∈ momentIneqConstraintSet Φ t) (hPK : P Kᶜ = 0) :
    TauCeti.wassersteinEDist 2 (Q.map T) Q ≤ TauCeti.wassersteinEDist 2 P Q := by
  rw [mem_momentIneqConstraintSet_iff] at hTfeas hPfeas
  have : IsProbabilityMeasure P := hPfeas.1
  have hΦQ : ∀ j, Integrable (fun y ↦ Φ (T y) j) Q := fun j ↦
    (integrable_map_measure ((measurable_pi_apply j).comp hΦ).aestronglyMeasurable
      hT.aemeasurable).1 (hTfeas.2.1 j)
  refine wassersteinEDist_two_map_le_of_nonneg_slack hd hK hPK hQK hΦ lam hT hBR
    hPfeas.2.1 hΦQ hdist ?_
  calc
    0 = ∑ j, lam j * (t j - ∫ x, Φ x j ∂(Q.map T)) := hcs.symm
    _ ≤ ∑ j, lam j * (∫ x, Φ x j ∂P - ∫ x, Φ x j ∂(Q.map T)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right (hPfeas.2.2 j) _)
        (hlam j)

end KantorovichProjection

section NecessityCounterexample

/-- Compact unit box `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def ceCompactSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ j, |x j| ≤ 1}

/-- Definitional characterization of `ceCompactSet`. -/
theorem mem_ceCompactSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ceCompactSet ↔ ∀ j, |x j| ≤ 1 := by rfl

/-- `ceCompactSet` is nonempty, compact, convex, and measurable. -/
theorem ceCompactSet_properties :
    ceCompactSet.Nonempty ∧ IsCompact ceCompactSet ∧ Convex ℝ ceCompactSet ∧
      MeasurableSet ceCompactSet := by
  have hpi : ceCompactSet =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Icc (-1 : ℝ) 1) := by
    ext x
    simp only [mem_ceCompactSet_iff, mem_preimage, mem_pi, mem_univ, forall_true_left,
      mem_Icc, abs_le]
    rfl
  have hcomp : IsCompact ceCompactSet := by
    rw [hpi]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage).2
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hconv : Convex ℝ ceCompactSet := by
    rw [hpi]
    exact (convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1).linear_preimage
      (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap
  exact ⟨⟨0, fun j ↦ by simp⟩, hcomp, hconv, hcomp.measurableSet⟩

/-- Two distinct empirical atoms `(0, -1/2)` and `(0, 1/2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def ceEmpPts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, (-1 / 2 : ℝ)], !₂[0, (1 / 2 : ℝ)]]

/-- Definitional equation for `ceEmpPts`. -/
theorem ceEmpPts_def : ceEmpPts = ![!₂[0, (-1 / 2 : ℝ)], !₂[0, (1 / 2 : ℝ)]] := by rfl

/-- Evaluation of `ceEmpPts` at `0`. -/
@[simp] theorem ceEmpPts_zero : ceEmpPts 0 = !₂[0, (-1 / 2 : ℝ)] := by rfl

/-- Evaluation of `ceEmpPts` at `1`. -/
@[simp] theorem ceEmpPts_one : ceEmpPts 1 = !₂[0, (1 / 2 : ℝ)] := by rfl

/-- Empirical distribution `Q₂ = (1/2) δ_{(0, -1/2)} + (1/2) δ_{(0, 1/2)}`. -/
def ceEmpMeasure : Measure (EuclideanSpace ℝ (Fin 2)) := uniformProbMeasure ceEmpPts

/-- Definitional equation for `ceEmpMeasure`. -/
theorem ceEmpMeasure_def : ceEmpMeasure = uniformProbMeasure ceEmpPts := by rfl

/-- Smooth constraint feature `Φ(x)_0 = x_0^4`. -/
def cePhi (x : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) : ℝ := (x 0) ^ 4

/-- Pointwise evaluation of `cePhi`. -/
@[simp] theorem cePhi_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    cePhi x j = (x 0) ^ 4 := by rfl

/-- `cePhi` is `C^∞` in `x`. -/
theorem cePhi_contDiff : ContDiff ℝ ⊤ (fun x ↦ cePhi x 0) := by
  have hproj : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  simpa [cePhi_apply] using hproj.pow 4

/-- Moment target `t_0 = 1/4`. -/
def ceTarget (_ : Fin 1) : ℝ := 1 / 4

/-- Pointwise evaluation of `ceTarget`. -/
@[simp] theorem ceTarget_apply (j : Fin 1) : ceTarget j = 1 / 4 := by rfl

/-- Split optimal measure `P⋆ = (1/4) δ_{(1, -1/2)} + (1/4) δ_{(0, -1/2)} + (1/2) δ_{(0, 1/2)}`. -/
def ceSplitMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  finiteProbMeasure ![!₂[(1 : ℝ), (-1 / 2 : ℝ)], !₂[0, (-1 / 2 : ℝ)], !₂[0, (1 / 2 : ℝ)]]
    ![(1 / 4 : ℝ), 1 / 4, 1 / 2]

/-- Definitional equation for `ceSplitMeasure`. -/
theorem ceSplitMeasure_def :
    ceSplitMeasure =
      finiteProbMeasure ![!₂[(1 : ℝ), (-1 / 2 : ℝ)], !₂[0, (-1 / 2 : ℝ)], !₂[0, (1 / 2 : ℝ)]]
        ![(1 / 4 : ℝ), 1 / 4, 1 / 2] := by rfl

private lemma ceSplitWeights_isWeightVec : IsWeightVec ![(1 / 4 : ℝ), 1 / 4, 1 / 2] := by
  rw [isWeightVec_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num

private lemma ceSplitPts_mem (i : Fin 3) :
    (![!₂[(1 : ℝ), (-1 / 2 : ℝ)], !₂[0, (-1 / 2 : ℝ)], !₂[0, (1 / 2 : ℝ)]] i) ∈
      ceCompactSet := by
  intro j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `ceEmpPts` are distinct and contained in `ceCompactSet`, and Slater's condition holds on
`ceCompactSet`. -/
theorem ce_slater_and_support :
    ceEmpPts 0 ≠ ceEmpPts 1 ∧ (∀ i, ceEmpPts i ∈ ceCompactSet) ∧
      ∃ P₀ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure P₀ ∧ P₀ ceCompactSetᶜ = 0 ∧ ceTarget 0 < ∫ x, cePhi x 0 ∂P₀ := by
  have hne : ceEmpPts 0 ≠ ceEmpPts 1 := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp at h1; norm_num at h1
  have hmem : ∀ i, ceEmpPts i ∈ ceCompactSet := by
    intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨hne, hmem, Measure.dirac !₂[(1 : ℝ), 0], inferInstance, ?_, ?_⟩
  · have hx : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉ ceCompactSetᶜ := by
      intro hx'; apply hx'; intro j; fin_cases j <;> simp
    rw [Measure.dirac_apply' _ ceCompactSet_properties.2.2.2.compl, Set.indicator_of_notMem hx]
  · simp [cePhi_apply, ceTarget_apply]; norm_num

/-- `ceSplitMeasure` belongs to both `momentConstraintSet cePhi ceTarget` and
`momentIneqConstraintSet cePhi ceTarget`, and is supported on `ceCompactSet`. -/
theorem ceSplitMeasure_feasible :
    ceSplitMeasure ∈ momentConstraintSet cePhi ceTarget ∧
      ceSplitMeasure ∈ momentIneqConstraintSet cePhi ceTarget ∧
      ceSplitMeasure ceCompactSetᶜ = 0 := by
  have hprob : IsProbabilityMeasure ceSplitMeasure :=
    isProbabilityMeasure_finiteProbMeasure _ ceSplitWeights_isWeightVec
  have heq : ∀ j, ∫ x, cePhi x j ∂ceSplitMeasure = ceTarget j := fun j ↦ by
    rw [ceSplitMeasure_def, integral_finiteProbMeasure _ ceSplitWeights_isWeightVec.nonneg]
    simp [Fin.sum_univ_three]
  have hmemC : ceSplitMeasure ∈ momentConstraintSet cePhi ceTarget :=
    (mem_momentConstraintSet_iff).2 ⟨hprob, fun _ ↦ integrable_finiteProbMeasure _ _ _, heq⟩
  refine ⟨hmemC, momentConstraintSet_subset_momentIneqConstraintSet cePhi ceTarget hmemC, ?_⟩
  rw [ceSplitMeasure_def, finiteProbMeasure_apply _ _ ceCompactSet_properties.2.2.2.compl]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have hi : ((![!₂[(1 : ℝ), (-1 / 2 : ℝ)], !₂[0, (-1 / 2 : ℝ)], !₂[0, (1 / 2 : ℝ)]] :
        Fin 3 → EuclideanSpace ℝ (Fin 2)) i) ∉ ceCompactSetᶜ := fun h ↦ h (ceSplitPts_mem i)
    rw [Set.indicator_of_notMem hi, mul_zero]

/-- Universal lower bound: every `P ∈ momentIneqConstraintSet cePhi ceTarget` supported on
`ceCompactSet` satisfies `1 / 4 ≤ W_2(P, ceEmpMeasure)^2`. -/
theorem ce_lower_bound {P : Measure (EuclideanSpace ℝ (Fin 2))}
    (hPfeas : P ∈ momentIneqConstraintSet cePhi ceTarget) (hPK : P ceCompactSetᶜ = 0) :
    (1 / 4 : ℝ) ≤ (TauCeti.wassersteinEDist 2 P ceEmpMeasure).toReal ^ 2 := by
  rw [mem_momentIneqConstraintSet_iff] at hPfeas
  have hPprob : IsProbabilityMeasure P := hPfeas.1
  have hQprob : IsProbabilityMeasure ceEmpMeasure :=
    isProbabilityMeasure_uniformProbMeasure ceEmpPts
  have hPmom : TauCeti.HasFiniteMoment 2 P :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0
      ceCompactSet_properties.2.1.isBounded (ae_iff.2 hPK)
  have hQae : ∀ᵐ y ∂ceEmpMeasure, y ∈ ({ceEmpPts 0, ceEmpPts 1} : Finset _) := by
    rw [ae_iff, ceEmpMeasure_def, uniformProbMeasure_def,
      finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ceEmpPts i ∉ ({y | y ∉ ({ceEmpPts 0, ceEmpPts 1} : Finset _)} : Set _) := by
      fin_cases i <;> simp [ceEmpPts_zero, ceEmpPts_one]
    rw [Set.indicator_of_notMem hi, mul_zero]
  have hpow_ne : TauCeti.wassersteinEDist 2 P ceEmpMeasure ^ (2 : ℝ) ≠ ⊤ := by
    rw [ENNReal.rpow_two]
    exact ENNReal.pow_ne_top
      ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hPmom).1 (TauCeti.hasFiniteMoment_of_ae_mem_finset 0 hQae))
  have hbridge : TauCeti.wassersteinEDist 2 P ceEmpMeasure ^ (2 : ℝ) =
      TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        edist z.1 z.2 ^ (2 : ℝ)) P ceEmpMeasure := by
    simpa only [ENNReal.toReal_ofNat] using
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top P ceEmpMeasure
  have hle : ENNReal.ofReal (1 / 4 : ℝ) ≤ TauCeti.wassersteinEDist 2 P ceEmpMeasure ^ (2 : ℝ) := by
    rw [hbridge]
    refine TauCeti.le_transportCost fun σ hσ ↦ ?_
    have hσP := hσ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_iff.2 hPK)
    have hσQ := hσ.measurePreserving_snd.quasiMeasurePreserving.ae hQae
    have htarget : (1 / 4 : ℝ) ≤ ∫ x, cePhi x 0 ∂P := by
      simpa [ceTarget_apply] using hPfeas.2.2 0
    calc
      ENNReal.ofReal (1 / 4 : ℝ)
          ≤ ENNReal.ofReal (∫ x, cePhi x 0 ∂P) := ENNReal.ofReal_le_ofReal htarget
      _ = ∫⁻ x, ENNReal.ofReal (cePhi x 0) ∂P :=
            ofReal_integral_eq_lintegral_ofReal (hPfeas.2.1 0)
              (.of_forall fun x ↦ show (0 : ℝ) ≤ cePhi x 0 by rw [cePhi_apply]; positivity)
      _ = ∫⁻ z, ENNReal.ofReal (cePhi z.1 0) ∂σ := by
            rw [← hσ.lintegral_comp_fst]
            exact (ENNReal.measurable_ofReal.comp
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 4).measurable).aemeasurable
      _ ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂σ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hσP, hσQ] with z hz1 hz2
            rw [edist_rpow_two_eq_ofReal_dist_sq]
            apply ENNReal.ofReal_le_ofReal
            have hy0 : z.2 0 = 0 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
              rcases hz2 with h0 | h1 <;> [simp [h0]; simp [h1]]
            have hx0_sq : (z.1 0) ^ 2 ≤ 1 := by nlinarith [abs_le.1 (hz1 0)]
            have hpow4 : (z.1 0) ^ 4 ≤ (z.1 0) ^ 2 := by nlinarith [sq_nonneg (z.1 0)]
            have hdist_ge : (z.1 0) ^ 2 ≤ dist z.1 z.2 ^ 2 := by
              rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, hy0, sub_zero, sq_abs]
              linarith [sq_nonneg (dist (z.1 1) (z.2 1))]
            simpa only [cePhi_apply] using hpow4.trans hdist_ge
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hpow_ne).1 hle
  rwa [ENNReal.rpow_two, ENNReal.toReal_pow] at hreal

/-- Attainment of `W_2(ceSplitMeasure, ceEmpMeasure)^2 = 1 / 4` via an explicit 3-by-2 coupling,
and non-existence of any Monge pushforward `T` such that `ceSplitMeasure = ceEmpMeasure.map T`. -/
theorem ceSplitMeasure_optimal_and_not_pushforward :
    (TauCeti.wassersteinEDist 2 ceSplitMeasure ceEmpMeasure).toReal ^ 2 = 1 / 4 ∧
      ∀ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ceSplitMeasure ≠ ceEmpMeasure.map T := by
  have hlb := ce_lower_bound ceSplitMeasure_feasible.2.1 ceSplitMeasure_feasible.2.2
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[(1 : ℝ), (-1 / 2 : ℝ)], !₂[0, (-1 / 2 : ℝ)], !₂[0, (1 / 2 : ℝ)]]
  let w : Fin 3 → ℝ := ![(1 / 4 : ℝ), 1 / 4, 1 / 2]
  let v : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
  let W : Fin 3 → Fin 2 → ℝ := ![![1 / 4, 0], ![1 / 4, 0], ![0, 1 / 2]]
  have hW : IsDiscreteCoupling w v W := by
    rw [isDiscreteCoupling_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W]
    · fin_cases i <;> simp [W, w, Fin.sum_univ_two]
    · fin_cases j
      · simp [W, v, Fin.sum_univ_three]; norm_num
      · simp [W, v, Fin.sum_univ_three]
  have hub := wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling
    x ceEmpPts hW
  have hv : ceEmpMeasure = finiteProbMeasure ceEmpPts v := by
    rw [ceEmpMeasure_def, uniformProbMeasure_def]
    congr 1; ext i; fin_cases i <;> simp [v]
  have hcost : ∑ i, ∑ j, W i j * dist (x i) (ceEmpPts j) ^ 2 = 1 / 4 := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, EuclideanSpace.dist_sq_eq, Real.dist_eq]
    simp [W, x, ceEmpPts]
  have heq : (TauCeti.wassersteinEDist 2 ceSplitMeasure ceEmpMeasure).toReal ^ 2 = 1 / 4 :=
    le_antisymm (by rw [ceSplitMeasure_def, hv]; exact hub.trans_eq hcost) hlb
  refine ⟨heq, fun T hTeq ↦ ?_⟩
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), (-1 / 2 : ℝ)]
  have hp0_split : ceSplitMeasure.real {p0} = 1 / 4 := by
    rw [ceSplitMeasure_def, Measure.real_def, finiteProbMeasure_apply_of_measurableSingletonClass]
    have h01 : !₂[(0 : ℝ), (-1 / 2 : ℝ)] ≠ p0 := by
      intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [p0] at h0
    simp [Fin.sum_univ_three, p0, h01]
  have hp0_map : (ceEmpMeasure.map T).real {p0} =
      (Nat.card {i : Fin 2 | ceEmpPts i ∈ T ⁻¹' {p0}} : ℝ) / 2 := by
    have hTm : AEMeasurable T ceEmpMeasure := aemeasurable_finiteProbMeasure ceEmpPts _ T
    rw [Measure.real_def, Measure.map_apply_of_aemeasurable hTm (measurableSet_singleton p0),
      ← Measure.real_def, ceEmpMeasure_def, uniformProbMeasure_real_set]
    simp
  have hne : ceSplitMeasure.real {p0} ≠ (ceEmpMeasure.map T).real {p0} := by
    rw [hp0_split, hp0_map]
    intro h
    have hk : 2 * Nat.card {i : Fin 2 | ceEmpPts i ∈ T ⁻¹' {p0}} = 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) *
        (Nat.card {i : Fin 2 | ceEmpPts i ∈ T ⁻¹' {p0}} : ℝ) = 1)
    omega
  exact hne (congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ.real {p0}) hTeq)

/-- Combined necessity counterexample refuting the literal Monge-pushforward necessity claims
in both the equality and inequality formulations, even on a nonempty compact convex domain
with distinct empirical atoms, `C^∞` constraint, and Slater's condition. -/
theorem exists_empirical_wasserstein_minimizer_not_pushforward :
    ceCompactSet.Nonempty ∧ IsCompact ceCompactSet ∧ Convex ℝ ceCompactSet ∧
      ContDiff ℝ ⊤ (fun x ↦ cePhi x 0) ∧
      ceEmpPts 0 ≠ ceEmpPts 1 ∧ (∀ i, ceEmpPts i ∈ ceCompactSet) ∧
      (∃ P₀ : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure P₀ ∧ P₀ ceCompactSetᶜ = 0 ∧ ceTarget 0 < ∫ x, cePhi x 0 ∂P₀) ∧
      ceSplitMeasure ∈ momentConstraintSet cePhi ceTarget ∧
      ceSplitMeasure ∈ momentIneqConstraintSet cePhi ceTarget ∧
      ceSplitMeasure ceCompactSetᶜ = 0 ∧
      (∀ P ∈ momentIneqConstraintSet cePhi ceTarget, P ceCompactSetᶜ = 0 →
        (TauCeti.wassersteinEDist 2 ceSplitMeasure ceEmpMeasure).toReal ^ 2 ≤
          (TauCeti.wassersteinEDist 2 P ceEmpMeasure).toReal ^ 2) ∧
      (∀ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ceSplitMeasure ≠ ceEmpMeasure.map T) :=
  ⟨ceCompactSet_properties.1, ceCompactSet_properties.2.1, ceCompactSet_properties.2.2.1,
    cePhi_contDiff, ce_slater_and_support.1, ce_slater_and_support.2.1,
    ce_slater_and_support.2.2, ceSplitMeasure_feasible.1, ceSplitMeasure_feasible.2.1,
    ceSplitMeasure_feasible.2.2, fun P hP hPK ↦
      by rw [ceSplitMeasure_optimal_and_not_pushforward.1]; exact ce_lower_bound hP hPK,
    ceSplitMeasure_optimal_and_not_pushforward.2⟩

end NecessityCounterexample

section GradientFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_const_mul {f : E → ℝ} {f' x : E} (c : ℝ)
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; simpa only [map_smul] using hf.const_mul c

private lemma hasGradientAt_add_fn {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; simpa only [map_add] using hf.fun_add hg

private lemma hasGradientAt_sub_fn {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; simpa only [map_sub] using hf.fun_sub hg

/-- Exact Fréchet gradient of the penalized squared-distance objective
`x' ↦ ‖x' - z‖² + ∑ j, λ_j (t_j - f_j(x'))`. -/
theorem hasGradientAt_mkLagrangianObj {k : ℕ} (z x : E) (lam t : Fin k → ℝ)
    {f : E → Fin k → ℝ} (hf : ∀ j, DifferentiableAt ℝ (fun y ↦ f y j) x) :
    HasGradientAt (fun x' ↦ ‖x' - z‖ ^ 2 + ∑ j, lam j * (t j - f x' j))
      ((2 : ℝ) • (x - z) - ∑ j, lam j • ∇ (fun y ↦ f y j) x) x := by
  have hterm : ∀ j, HasGradientAt (fun x' ↦ lam j * (t j - f x' j))
      (-(lam j • ∇ (fun y ↦ f y j) x)) x := fun j ↦ by
    have hc : HasGradientAt (fun _ : E ↦ t j) 0 x :=
      hasGradientAt_iff_hasFDerivAt.2 (by simpa only [map_zero] using hasFDerivAt_const (t j) x)
    rw [← smul_neg]
    exact hasGradientAt_const_mul (lam j)
      (by simpa using hasGradientAt_sub_fn hc (hf j).hasGradientAt)
  have hsum : HasGradientAt (fun y ↦ ∑ j, lam j * (t j - f y j))
      (∑ j, -(lam j • ∇ (fun y ↦ f y j) x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [map_sum] using HasFDerivAt.fun_sum fun j _ ↦ (hterm j).hasFDerivAt
  simpa [Finset.sum_neg_distrib, sub_eq_add_neg] using
    hasGradientAt_add_fn (TauCeti.hasGradientAt_norm_sq_sub z x) hsum

/-- Gradient equality form of `hasGradientAt_mkLagrangianObj`. -/
theorem gradient_mkLagrangianObj {k : ℕ} (z x : E) (lam t : Fin k → ℝ)
    {f : E → Fin k → ℝ} (hf : ∀ j, DifferentiableAt ℝ (fun y ↦ f y j) x) :
    ∇ (fun x' ↦ ‖x' - z‖ ^ 2 + ∑ j, lam j * (t j - f x' j)) x =
      (2 : ℝ) • (x - z) - ∑ j, lam j • ∇ (fun y ↦ f y j) x :=
  (hasGradientAt_mkLagrangianObj z x lam t hf).gradient

omit [CompleteSpace E] in
/-- Sign erratum refutation: for `x ≠ z`, the true gradient `2 • (x - z)` of `‖x' - z‖²`
differs from the opposite-sign expression `2 • (z - x)`. -/
theorem gradient_norm_sq_sub_ne_reversed {x z : E} (hxz : x ≠ z) (v : E) :
    (2 : ℝ) • (x - z) ≠ (2 : ℝ) • (z - x) ∧
      (2 : ℝ) • (x - z) - v ≠ (2 : ℝ) • (z - x) - v := by
  have h1 : (2 : ℝ) • (x - z) ≠ (2 : ℝ) • (z - x) := fun h ↦ by
    have h4 : (4 : ℝ) • (x - z) = 0 := by
      calc (4 : ℝ) • (x - z) = (2 : ℝ) • (x - z) - (2 : ℝ) • (z - x) := by module
        _ = 0 := sub_eq_zero.mpr h
    exact hxz (sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_left (by norm_num)))
  exact ⟨h1, fun h ↦ h1 (sub_left_inj.mp h)⟩

/-- Scalar gradient for increasing `f`: minimizing `‖x' - z‖² - λ f(x')` has gradient
`2 • (x - z) - λ • ∇ f(x)`. -/
theorem hasGradientAt_alg3_inc (z x : E) (lam : ℝ) {f : E → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasGradientAt (fun x' ↦ ‖x' - z‖ ^ 2 - lam * f x')
      ((2 : ℝ) • (x - z) - lam • ∇ f x) x :=
  hasGradientAt_sub_fn (TauCeti.hasGradientAt_norm_sq_sub z x)
    (hasGradientAt_const_mul lam hf.hasGradientAt)

/-- Scalar gradient for decreasing `f`: minimizing `‖x' - z‖² + λ f(x')` has gradient
`2 • (x - z) + λ • ∇ f(x)`. -/
theorem hasGradientAt_alg3_dec (z x : E) (lam : ℝ) {f : E → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasGradientAt (fun x' ↦ ‖x' - z‖ ^ 2 + lam * f x')
      ((2 : ℝ) • (x - z) + lam • ∇ f x) x :=
  hasGradientAt_add_fn (TauCeti.hasGradientAt_norm_sq_sub z x)
    (hasGradientAt_const_mul lam hf.hasGradientAt)

/-- Sign-swap erratum refutation: whenever `λ ≠ 0` and `∇ f(x) ≠ 0`, the increasing-`f` and
decreasing-`f` gradients `2 • (x - z) - λ • ∇ f(x)` and `2 • (x - z) + λ • ∇ f(x)` differ. -/
theorem gradient_alg3_sign_swap_ne {z x : E} {lam : ℝ} {f : E → ℝ}
    (hlam : lam ≠ 0) (hg : ∇ f x ≠ 0) :
    (2 : ℝ) • (x - z) - lam • ∇ f x ≠ (2 : ℝ) • (x - z) + lam • ∇ f x := by
  intro h
  have hzero : (2 : ℝ) • (lam • ∇ f x) = 0 := by
    calc (2 : ℝ) • (lam • ∇ f x) =
        ((2 : ℝ) • (x - z) + lam • ∇ f x) - ((2 : ℝ) • (x - z) - lam • ∇ f x) := by module
      _ = 0 := sub_eq_zero.mpr h.symm
  rcases smul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by norm_num)) with h0 | hg0
  · exact hlam h0
  · exact hg hg0

end GradientFormulas

end Papers.arxiv_2507_20708
