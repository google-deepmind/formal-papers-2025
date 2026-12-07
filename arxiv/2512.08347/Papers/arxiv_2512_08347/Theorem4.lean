module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A constrained
   approximation theorem for integral functionals on $L^p$", arXiv:2512.08347,
   https://arxiv.org/abs/2512.08347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BressanExistence
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2512_08347.Prop1Theorem2

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Approximate Differential Inclusions Driven by $L^p$ Solution Multifunctions

This module formalizes the Euclidean set neighborhood bridges and Theorem 4 from Biagio Ricceri's
*A constrained approximation theorem for integral functionals on $L^p$* (`arXiv:2512.08347`,
`arXiv:2512.08347v2`), proved under standard Lean axioms, together with a concrete
infinite-dimensional joint-satisfiability witness on $\ell^2(\mathbb{N}, \mathbb{R})$
simultaneously instantiating Theorems 1, 2, and 4.

## Main declarations

- `Papers.«arxiv-2512.08347».closedSetNeighborhood_singleton`,
  `Papers.«arxiv-2512.08347».openSetNeighborhood_singleton`: singleton set neighborhoods
  $\bar{B}(\{y_0\}, r)$ and $B(\{y_0\}, r)$ in $\mathbb{R}^k$ coincide with the metric closed and
  open balls centered at $y_0$.
- `Papers.«arxiv-2512.08347».exists_lipschitz_differential_inclusion_approx`,
  `Papers.«arxiv-2512.08347».exists_lipschitz_differential_inclusion_approx'`: local existence of
  Lipschitz absolutely continuous trajectories $\varphi : [0, a] \to \bar{B}(y_0, r)$ with
  $\varphi(0) = y_0$ whose derivative $\varphi'(s)$ lies almost everywhere in the $\varepsilon$-set
  neighborhood $B(G(u), \varepsilon)$ of a solution $u \in \Phi(h(\varphi(s)))$ for every
  $\varepsilon > 0$.
- `Papers.«arxiv-2512.08347».witness_infiniteDim_lp_theorems`: genuine infinite-dimensional
  separable Banach space witness on $E = \ell^2(\mathbb{N}, \mathbb{R})$ and
  $\mu = \mathrm{Leb}|_{[0, 1]}$ simultaneously instantiating `constrained_approximation_lp`,
  `seqLowerHemicontinuousAt_solutionMultifunction`, and
  `exists_lipschitz_differential_inclusion_approx`.

## Source correspondence

- `approx.tex` (lines 204–231):
  - Euclidean set neighborhoods $B(A, r)$ and $\bar{B}(A, r)$ on singletons (lines 206–208):
    `Papers.«arxiv-2512.08347».openSetNeighborhood_singleton`,
    `Papers.«arxiv-2512.08347».closedSetNeighborhood_singleton`
  - Theorem 4 and proof via Theorem 2, Proposition 1(c), Proposition 1(a), upper semicontinuity
    of $\mathrm{dist}(0, F(\cdot))$, truncation $H(y) = F(y) \cap B(0, \rho + 1)$, and Bressan's
    existence theorem (lines 210–230):
    `Papers.«arxiv-2512.08347».exists_lipschitz_differential_inclusion_approx`,
    `Papers.«arxiv-2512.08347».exists_lipschitz_differential_inclusion_approx'`
-/

public section

namespace Papers.arxiv_2512_08347

open Filter MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

/-! ### Euclidean Set Neighborhood Bridges -/

section SetNeighborhoods

/-- For any singleton `{y₀}` in `EuclideanSpace ℝ (Fin k)` and radius `r : ℝ`, the closed
`r`-neighborhood `closedSetNeighborhood k {y₀} r` equals `Metric.closedBall y₀ r`. -/
@[simp]
theorem closedSetNeighborhood_singleton (k : ℕ) (y₀ : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    closedSetNeighborhood k {y₀} r = Metric.closedBall y₀ r := by
  ext y
  rw [mem_closedSetNeighborhood_iff, Metric.infDist_singleton, Metric.mem_closedBall]

/-- For any singleton `{y₀}` in `EuclideanSpace ℝ (Fin k)` and radius `r : ℝ`, the open
`r`-neighborhood `openSetNeighborhood k {y₀} r` equals `Metric.ball y₀ r`. -/
@[simp]
theorem openSetNeighborhood_singleton (k : ℕ) (y₀ : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    openSetNeighborhood k {y₀} r = Metric.ball y₀ r := by
  ext y
  rw [mem_openSetNeighborhood_iff, Metric.infDist_singleton, Metric.mem_ball]

end SetNeighborhoods

/-! ### Theorem 4: Approximate Differential Inclusions via $L^p$ Solution Multifunctions -/

section Theorem4

private lemma seqLowerHemicontinuous_comp_seqContinuous {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {Φ : Y → Set Z} (hΦ : SetValued.SeqLowerHemicontinuous Φ)
    {h : X → Y} (hh : SeqContinuous h) :
    SetValued.SeqLowerHemicontinuous (fun x ↦ Φ (h x)) := by
  rw [SetValued.seqLowerHemicontinuous_iff]
  intro x₀ z₀ hz₀ x_seq hx_lim
  exact (SetValued.seqLowerHemicontinuous_iff.mp hΦ) (h x₀) z₀ hz₀
    (fun n ↦ h (x_seq n)) (hh hx_lim)

private lemma upperSemicontinuous_infDist_zero_of_lowerHemicontinuous {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] [Zero Y]
    {F : X → Set Y} (hF_ne : ∀ x, (F x).Nonempty) (hF_lhc : LowerHemicontinuous F) :
    UpperSemicontinuous (fun x ↦ Metric.infDist (0 : Y) (F x)) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  have heq : (fun x : X ↦ Metric.infDist (0 : Y) (F x)) ⁻¹' Iio c =
      {x : X | (F x ∩ Metric.ball (0 : Y) c).Nonempty} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_ofPred_eq, Metric.infDist_lt_iff (hF_ne x), Set.Nonempty,
      mem_inter_iff, Metric.mem_ball, dist_comm (0 : Y)]
  rw [heq]
  exact (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF_lhc)
    (Metric.ball (0 : Y) c) Metric.isOpen_ball

private lemma lowerHemicontinuous_inter_open {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Set Y} (hF : LowerHemicontinuous F) {U : Set Y} (hU : IsOpen U) :
    LowerHemicontinuous (fun x ↦ F x ∩ U) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro Ω hΩ
  have heq : {x : X | ((F x ∩ U) ∩ Ω).Nonempty} = {x : X | (F x ∩ (U ∩ Ω)).Nonempty} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, inter_assoc]
  rw [heq]
  exact (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hF) (U ∩ Ω) (hU.inter hΩ)

private lemma lowerHemicontinuous_closure_comp {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {H : X → Set Y} (hH : LowerHemicontinuous H) :
    LowerHemicontinuous (fun x ↦ closure (H x)) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro Ω hΩ
  have heq : {x : X | (closure (H x) ∩ Ω).Nonempty} = {x : X | (H x ∩ Ω).Nonempty} := by
    ext x
    exact closure_inter_open_nonempty_iff hΩ
  rw [heq]
  exact (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hH) Ω hΩ

/-- Let `(T, μ)` be a $\sigma$-finite atomless measure space, `E` a separable real Banach space,
`p ≥ 1`, `M ∈ L¹(T)`, `Ψ ∈ (Lᵖ(T, E))^*`, and `g ∈ 𝒜(T × E)` with `J_g` Lipschitz of constant
`L < ‖Ψ‖`. For any `y₀ ∈ ℝ^k`, `r > 0`, sequentially continuous map `h : B̄(y₀, r) → Λ` (where `Λ`
carries the topology of pointwise convergence on `T × E`), and sequentially lower hemicontinuous
correspondence `G : Lᵖ(T, E) → Set ℝ^k` with nonempty values, there exist `a > 0`, a Lipschitz
constant `K_lip`, and a curve `φ : ℝ → ℝ^k` with `φ 0 = y₀`, `φ([0, a]) ⊆ B̄(y₀, r)`,
`LipschitzOnWith K_lip φ [0, a]`, and `ODE.IsAbsolutelyContinuousOn φ 0 a` such that for Lebesgue
almost every `s ∈ [0, a]` and every `ε > 0`, there exists `u ∈ Lᵖ(T, E)` satisfying
`φ'(s) ∈ B(G(u), ε)` and `Ψ(u) = J_{h(φ(s))}(u) + J_g(u)`. -/
theorem exists_lipschitz_differential_inclusion_approx {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {p : ℝ} (hp : 1 ≤ p)
    {M : T → ℝ} (hM : Integrable M μ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ {Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)} {g : T → E → ℝ},
      g ∈ caratheodoryIntegrableClass μ p E →
      ∀ {L : ℝ≥0}, (L : ℝ) < ‖Ψ‖ → LipschitzWith L (integralFunctional μ p g) →
      ∀ {k : ℕ} (y₀ : EuclideanSpace ℝ (Fin k)) {r : ℝ}, 0 < r →
      ∀ {h : Metric.closedBall y₀ r → lambdaClass μ p M}, SeqContinuous h →
      ∀ {G : Lp E (ENNReal.ofReal p) μ → Set (EuclideanSpace ℝ (Fin k))},
        SetValued.SeqLowerHemicontinuous G → (∀ u, (G u).Nonempty) →
        ∃ (a : ℝ) (K_lip : ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin k)),
          0 < a ∧
          φ 0 = y₀ ∧
          (∀ s ∈ Set.Icc 0 a, φ s ∈ Metric.closedBall y₀ r) ∧
          LipschitzOnWith K_lip φ (Set.Icc 0 a) ∧
          ODE.IsAbsolutelyContinuousOn φ 0 a ∧
          ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)),
            HasDerivAt φ (deriv φ s) s ∧
            ∃ hs : φ s ∈ Metric.closedBall y₀ r,
              ∀ ε > 0, ∃ u : Lp E (ENNReal.ofReal p) μ,
                deriv φ s ∈ openSetNeighborhood k (G u) ε ∧
                Ψ u = integralFunctional μ p (h ⟨φ s, hs⟩).1 u + integralFunctional μ p g u := by
  intro _ Ψ g hg L hL hLip k y₀ r hr h hh G hG_lhc hG_ne
  let F : Metric.closedBall y₀ r → Set (EuclideanSpace ℝ (Fin k)) :=
    fun y ↦ ⋃ u ∈ solutionMultifunction μ p Ψ g (h y).1, G u
  have hF_ne : ∀ y : Metric.closedBall y₀ r, (F y).Nonempty := by
    intro y
    obtain ⟨u₀, hu₀⟩ := nonempty_solutionMultifunction_of_mem_lambdaClass hp hM hL hLip (h y).2
    obtain ⟨v₀, hv₀⟩ := hG_ne u₀
    exact ⟨v₀, mem_iUnion₂.mpr ⟨u₀, hu₀, hv₀⟩⟩
  have hΦ_lhc : SetValued.SeqLowerHemicontinuous
      (fun φ : lambdaClass μ p M ↦ solutionMultifunction μ p Ψ g φ.1) :=
    seqLowerHemicontinuous_solutionMultifunction_on_lambdaClass hp hM hg hL hLip
  have hΦh_lhc : SetValued.SeqLowerHemicontinuous
      (fun y : Metric.closedBall y₀ r ↦ solutionMultifunction μ p Ψ g (h y).1) :=
    seqLowerHemicontinuous_comp_seqContinuous hΦ_lhc hh
  have hF_seq_lhc : SetValued.SeqLowerHemicontinuous F :=
    seqLowerHemicontinuous_biUnion hΦh_lhc hG_lhc
  have hF_lhc : LowerHemicontinuous F :=
    lowerHemicontinuous_of_seqLowerHemicontinuous hF_seq_lhc
  have h_usc : UpperSemicontinuous
      (fun y : Metric.closedBall y₀ r ↦ Metric.infDist (0 : EuclideanSpace ℝ (Fin k)) (F y)) :=
    upperSemicontinuous_infDist_zero_of_lowerHemicontinuous hF_ne hF_lhc
  have : CompactSpace (Metric.closedBall y₀ r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall y₀ r)
  have huniv_ne : (Set.univ : Set (Metric.closedBall y₀ r)).Nonempty :=
    ⟨⟨y₀, Metric.mem_closedBall_self hr.le⟩, trivial⟩
  obtain ⟨y_max, _, hy_max⟩ :=
    (h_usc.upperSemicontinuousOn Set.univ).exists_isMaxOn huniv_ne isCompact_univ
  let ρ : ℝ := Metric.infDist (0 : EuclideanSpace ℝ (Fin k)) (F y_max)
  have hρ_nn : 0 ≤ ρ := Metric.infDist_nonneg
  have hρ_bound : ∀ y : Metric.closedBall y₀ r,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin k)) (F y) ≤ ρ :=
    fun y ↦ isMaxOn_iff.mp hy_max y trivial
  let H : Metric.closedBall y₀ r → Set (EuclideanSpace ℝ (Fin k)) :=
    fun y ↦ F y ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (ρ + 1)
  let H_cl : Metric.closedBall y₀ r → Set (EuclideanSpace ℝ (Fin k)) :=
    fun y ↦ closure (H y)
  have hH_ne : ∀ y : Metric.closedBall y₀ r, (H y).Nonempty := by
    intro y
    have hlt : Metric.infDist (0 : EuclideanSpace ℝ (Fin k)) (F y) < ρ + 1 :=
      (hρ_bound y).trans_lt (lt_add_one ρ)
    obtain ⟨v, hvF, hdist⟩ := (Metric.infDist_lt_iff (hF_ne y)).mp hlt
    rw [dist_comm] at hdist
    exact ⟨v, hvF, Metric.mem_ball.mpr hdist⟩
  have hHcl_ne : ∀ y : Metric.closedBall y₀ r, (H_cl y).Nonempty :=
    fun y ↦ (hH_ne y).mono subset_closure
  have hHcl_closed : ∀ y : Metric.closedBall y₀ r, IsClosed (H_cl y) :=
    fun _ ↦ isClosed_closure
  have hHcl_bdd : ∀ y : Metric.closedBall y₀ r, ∀ v ∈ H_cl y, ‖v‖ ≤ ρ + 1 := by
    intro y v hv
    have hsub : H_cl y ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (ρ + 1) :=
      closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall
    exact mem_closedBall_zero_iff.mp (hsub hv)
  have hH_lhc : LowerHemicontinuous H :=
    lowerHemicontinuous_inter_open hF_lhc Metric.isOpen_ball
  have hHcl_lhc : LowerHemicontinuous H_cl :=
    lowerHemicontinuous_closure_comp hH_lhc
  obtain ⟨a, K_lip, φ, ha, hφ0, hφ_ball, hφ_lip, hφ_ac, hae⟩ :=
    ODE.exists_lipschitzWith_deriv_mem_of_lowerHemicontinuous y₀ hr (by positivity : 0 ≤ ρ + 1)
      H_cl hHcl_ne hHcl_closed hHcl_bdd hHcl_lhc
  refine ⟨a, K_lip, φ, ha, hφ0, hφ_ball, hφ_lip.lipschitzOnWith, hφ_ac, ?_⟩
  filter_upwards [hae] with s ⟨hs, hderiv, hmem_Hcl⟩
  refine ⟨hderiv, hs, fun ε hε ↦ ?_⟩
  have hmem_Fcl : deriv φ s ∈ closure (F ⟨φ s, hs⟩) :=
    closure_mono inter_subset_left hmem_Hcl
  obtain ⟨w, hwF, hw_dist⟩ := Metric.mem_closure_iff.mp hmem_Fcl ε hε
  obtain ⟨u, hu_sol, hwG⟩ := mem_iUnion₂.mp hwF
  refine ⟨u, mem_openSetNeighborhood_iff.mpr ?_, mem_solutionMultifunction_iff.mp hu_sol⟩
  exact (Metric.infDist_le_dist_of_mem hwG).trans_lt hw_dist

/-- Ambient-domain formulation of `exists_lipschitz_differential_inclusion_approx` written with
`closedSetNeighborhood k {y₀} r` and an unbundled map `h : ℝ^k → T → E → ℝ` taking values in
`lambdaClass μ p M` on `closedSetNeighborhood k {y₀} r` and sequentially continuous with respect
to pointwise convergence on `T × E`. -/
theorem exists_lipschitz_differential_inclusion_approx' {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {p : ℝ} (hp : 1 ≤ p)
    {M : T → ℝ} (hM : Integrable M μ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ {Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)} {g : T → E → ℝ},
      g ∈ caratheodoryIntegrableClass μ p E →
      ∀ {L : ℝ≥0}, (L : ℝ) < ‖Ψ‖ → LipschitzWith L (integralFunctional μ p g) →
      ∀ {k : ℕ} (y₀ : EuclideanSpace ℝ (Fin k)) {r : ℝ}, 0 < r →
      ∀ {h : EuclideanSpace ℝ (Fin k) → T → E → ℝ},
        (∀ y ∈ closedSetNeighborhood k {y₀} r, h y ∈ lambdaClass μ p M) →
        (∀ (y_seq : ℕ → EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin k)),
          (∀ n, y_seq n ∈ closedSetNeighborhood k {y₀} r) →
          y ∈ closedSetNeighborhood k {y₀} r →
          Tendsto y_seq atTop (𝓝 y) →
          ∀ t x, Tendsto (fun n ↦ h (y_seq n) t x) atTop (𝓝 (h y t x))) →
        ∀ {G : Lp E (ENNReal.ofReal p) μ → Set (EuclideanSpace ℝ (Fin k))},
          SetValued.SeqLowerHemicontinuous G → (∀ u, (G u).Nonempty) →
          ∃ (a : ℝ) (K_lip : ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin k)),
            0 < a ∧
            φ 0 = y₀ ∧
            (∀ s ∈ Set.Icc 0 a, φ s ∈ closedSetNeighborhood k {y₀} r) ∧
            LipschitzOnWith K_lip φ (Set.Icc 0 a) ∧
            ODE.IsAbsolutelyContinuousOn φ 0 a ∧
            ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)),
              HasDerivAt φ (deriv φ s) s ∧
              ∀ ε > 0, ∃ u : Lp E (ENNReal.ofReal p) μ,
                deriv φ s ∈ openSetNeighborhood k (G u) ε ∧
                Ψ u = integralFunctional μ p (h (φ s)) u + integralFunctional μ p g u := by
  intro _ Ψ g hg L hL hLip k y₀ r hr h hh_mem hh_seq G hG_lhc hG_ne
  let h_sub : Metric.closedBall y₀ r → lambdaClass μ p M :=
    fun y ↦ ⟨h y.1, hh_mem y.1 ((closedSetNeighborhood_singleton k y₀ r).symm ▸ y.2)⟩
  have hh_sub_seq : SeqContinuous h_sub := by
    intro y_seq y hy_lim
    have hy_val : Tendsto (fun n ↦ (y_seq n).1) atTop (𝓝 y.1) :=
      tendsto_subtype_rng.mp hy_lim
    have hpt : ∀ t x, Tendsto (fun n ↦ h (y_seq n).1 t x) atTop (𝓝 (h y.1 t x)) :=
      hh_seq (fun n ↦ (y_seq n).1) y.1
        (fun n ↦ (closedSetNeighborhood_singleton k y₀ r).symm ▸ (y_seq n).2)
        ((closedSetNeighborhood_singleton k y₀ r).symm ▸ y.2)
        hy_val
    refine tendsto_subtype_rng.mpr ?_
    exact tendsto_pi_nhds.mpr fun t ↦ tendsto_pi_nhds.mpr fun x ↦ hpt t x
  obtain ⟨a, K_lip, φ, ha, hφ0, hφ_ball, hφ_lip, hφ_ac, hae⟩ :=
    exists_lipschitz_differential_inclusion_approx hp hM hg hL hLip y₀ hr hh_sub_seq hG_lhc hG_ne
  refine ⟨a, K_lip, φ, ha, hφ0, fun s hs ↦ ?_, hφ_lip, hφ_ac, ?_⟩
  · rw [closedSetNeighborhood_singleton]
    exact hφ_ball s hs
  · filter_upwards [hae] with s ⟨hderiv, hs, hex⟩
    exact ⟨hderiv, hex⟩

end Theorem4

/-! ### Infinite-Dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Joint-Satisfiability Witness -/

section InfiniteDimWitness

private abbrev witnessSeqSpace : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def witnessUnitMeas : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma witnessSeqSpace_not_finiteDimensional :
    ¬ FiniteDimensional ℝ witnessSeqSpace := by
  intro hfd
  have hli : LinearIndependent ℝ (fun i : ℕ ↦ lp.single 2 i (1 : ℝ)) :=
    lp.linearIndependent_single_one
  have hlt : #ℕ < ℵ₀ := hli.lt_aleph0_of_finiteDimensional
  rw [Cardinal.mk_nat] at hlt
  exact lt_irrefl ℵ₀ hlt

private lemma witnessUnitMeas_univ : witnessUnitMeas Set.univ = 1 := by
  simp [witnessUnitMeas, Real.volume_Icc]

private lemma witnessUnitMeas_real_univ : witnessUnitMeas.real Set.univ = 1 := by
  simp [Measure.real, witnessUnitMeas_univ]

private instance instIsFiniteMeasureWitnessUnitMeas : IsFiniteMeasure witnessUnitMeas :=
  ⟨by rw [witnessUnitMeas_univ]; exact ENNReal.one_lt_top⟩

private lemma isAtomless_witnessUnitMeas : IsAtomless witnessUnitMeas :=
  MeasureTheory.IsAtomless.restrict measurableSet_Icc

private lemma integral_norm_le_lp_norm_witness
    (_hFact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)))
    (u : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) :
    ∫ t, ‖u t‖ ∂witnessUnitMeas ≤ ‖u‖ := by
  have hp_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hel1 : eLpNorm u 1 witnessUnitMeas ≤
      eLpNorm u (ENNReal.ofReal 2) witnessUnitMeas := by
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by rw [hp_eq]; norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) (Lp.aestronglyMeasurable u)
    rw [witnessUnitMeas_univ, ENNReal.one_rpow, mul_one] at hcomp
    exact hcomp
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u), Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hel1

private noncomputable def witnessCoordZeroCLM : witnessSeqSpace →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0

private lemma witnessCoordZeroCLM_apply (x : witnessSeqSpace) :
    witnessCoordZeroCLM x = x 0 :=
  lp.evalCLM_apply 0 x

private lemma continuous_witness_apply_zero : Continuous (fun x : witnessSeqSpace ↦ x 0) := by
  have heq : (fun x : witnessSeqSpace ↦ x 0) = witnessCoordZeroCLM :=
    funext fun x ↦ (witnessCoordZeroCLM_apply x).symm
  rw [heq]
  exact witnessCoordZeroCLM.continuous

private lemma abs_apply_zero_le_norm (x : witnessSeqSpace) :
    |x 0| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) x 0

private noncomputable def witnessDual (hFact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ))) :
    StrongDual ℝ (Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ t, (u t) 0 ∂witnessUnitMeas
      map_add' := fun u v ↦ by
        have huv_int : ∀ w : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas,
            Integrable (fun t ↦ (w t) 0) witnessUnitMeas := by
          intro w
          have hw1 : Integrable w witnessUnitMeas :=
            memLp_one_iff_integrable.mp ((Lp.memLp w).mono_exponent (by norm_num))
          simpa only [Function.comp_def, witnessCoordZeroCLM_apply] using
            witnessCoordZeroCLM.integrable_comp hw1
        have hae : (fun t ↦ ((u + v : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t) 0)
            =ᵐ[witnessUnitMeas] fun t ↦ (u t) 0 + (v t) 0 := by
          filter_upwards [Lp.coeFn_add u v] with t ht
          have ht' : (u + v : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t =
              u t + v t := ht
          rw [ht']
          rfl
        rw [integral_congr_ae hae, integral_add (huv_int u) (huv_int v)]
      map_smul' := fun c u ↦ by
        have hae : (fun t ↦ ((c • u : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t) 0)
            =ᵐ[witnessUnitMeas] fun t ↦ c * (u t) 0 := by
          filter_upwards [Lp.coeFn_smul c u] with t ht
          have ht' : (c • u : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t =
              c • u t := ht
          rw [ht']
          rfl
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    1
    (fun u ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hw1 : Integrable u witnessUnitMeas :=
        memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num))
      have hcomp : Integrable (fun t ↦ (u t) 0) witnessUnitMeas := by
        simpa only [Function.comp_def, witnessCoordZeroCLM_apply] using
          witnessCoordZeroCLM.integrable_comp hw1
      calc
        |∫ t, (u t) 0 ∂witnessUnitMeas|
            ≤ ∫ t, |(u t) 0| ∂witnessUnitMeas := abs_integral_le_integral_abs
        _ ≤ ∫ t, ‖u t‖ ∂witnessUnitMeas :=
            integral_mono_ae hcomp.abs hw1.norm (Eventually.of_forall fun t ↦
              abs_apply_zero_le_norm (u t))
        _ ≤ ‖u‖ := integral_norm_le_lp_norm_witness hFact u)

private lemma witnessDual_apply (hFact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)))
    (u : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) :
    witnessDual hFact u = ∫ t, (u t) 0 ∂witnessUnitMeas :=
  rfl

private lemma one_le_norm_witnessDual (hFact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ))) :
    (1 : ℝ) ≤ ‖witnessDual hFact‖ := by
  let e₀ : witnessSeqSpace := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ), norm_one]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  have huniv_ne : witnessUnitMeas Set.univ ≠ ∞ := by
    rw [witnessUnitMeas_univ]
    exact ENNReal.one_ne_top
  let u₀ : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas :=
    indicatorConstLp (ENNReal.ofReal 2) MeasurableSet.univ huniv_ne e₀
  have hu₀_val : witnessDual hFact u₀ = 1 := by
    rw [witnessDual_apply]
    have hae : (fun t ↦ (u₀ t) 0) =ᵐ[witnessUnitMeas] fun _ ↦ (1 : ℝ) := by
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal 2) (hs := MeasurableSet.univ)
        (hμs := huniv_ne) (c := e₀)] with t ht
      dsimp only [u₀]
      rw [ht, indicator_univ, he₀_zero]
    rw [integral_congr_ae hae, integral_const, witnessUnitMeas_real_univ, smul_eq_mul, mul_one]
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), witnessUnitMeas_real_univ,
      Real.one_rpow, he₀_norm, mul_one]
  have hle := (witnessDual hFact).le_opNorm u₀
  rw [hu₀_val, Real.norm_eq_abs, abs_one, hu₀_norm, mul_one] at hle
  exact hle

/-- **Infinite-dimensional joint-satisfiability witness** on `E = lp (fun _ : ℕ ↦ ℝ) 2`
($\ell^2(\mathbb{N}, \mathbb{R})$) and `μ = volume.restrict (Set.Icc 0 1)` with `p = 2`:
`E` is an infinite-dimensional separable real Banach space, `μ` is $\sigma$-finite and atomless,
`Ψ(u) = ∫_0^1 u(t)_0 dt` is a bounded linear functional with `‖Ψ‖ ≥ 1`,
`g(t, x) = (1 / 4) sin(x_0)` induces a Lipschitz integral functional with constant `1 / 4 < ‖Ψ‖`,
`f(t, x) = arctan(x_0)` satisfies `|f(t, x)| ≤ π / 2` with extremum-free fiber locus `Set.univ`
of measure `1`, and Theorems 1, 2, and 4 all apply simultaneously with non-constant state/control
data and non-convex velocity sets in `ℝ²`. -/
theorem witness_infiniteDim_lp_theorems :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ennreal_ofReal one_le_two
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let M : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let g : ℝ → E → ℝ := fun _ x ↦ (1 / 4 : ℝ) * Real.sin (x 0)
    let f : ℝ → E → ℝ := fun _ x ↦ Real.arctan (x 0)
    ¬ FiniteDimensional ℝ E ∧
    TopologicalSpace.SeparableSpace E ∧
    SigmaFinite μ ∧
    IsAtomless μ ∧
    Integrable M μ ∧
    g ∈ caratheodoryIntegrableClass μ 2 E ∧
    noGlobalExtremaSet f = Set.univ ∧
    μ (noGlobalExtremaSet f) = 1 ∧
    f ∈ lambdaClass μ 2 M ∧
    ∃ Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal 2) μ),
      (∀ u, Ψ u = ∫ t, (u t) 0 ∂μ) ∧
      ((1 / 4 : ℝ≥0) : ℝ) < ‖Ψ‖ ∧
      LipschitzWith (1 / 4 : ℝ≥0) (integralFunctional μ 2 g) ∧
      (∃ u₀ ∈ {u : Lp E (ENNReal.ofReal 2) μ | Ψ u = integralFunctional μ 2 g u},
        ∀ (lam : ℕ → ℝ), Tendsto lam atTop (𝓝 (integralFunctional μ 2 f u₀)) →
          ∃ (u_seq : ℕ → Lp E (ENNReal.ofReal 2) μ) (N : ℕ),
            (∀ n, Ψ (u_seq n) = integralFunctional μ 2 g (u_seq n)) ∧
            Tendsto u_seq atTop (𝓝 u₀) ∧
            ∀ n ≥ N, integralFunctional μ 2 f (u_seq n) = lam n) ∧
      (∀ hf_lam : f ∈ lambdaClass μ 2 M,
        SetValued.SeqLowerHemicontinuousAt
          (fun φ : gammaClass μ 2 M 1 ↦ solutionMultifunction μ 2 Ψ g φ.1)
          ⟨f, lambdaClass_subset_gammaClass zero_le_one hf_lam⟩) ∧
      (∃ (h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → lambdaClass μ 2 M)
         (G : Lp E (ENNReal.ofReal 2) μ → Set (EuclideanSpace ℝ (Fin 2))),
          SeqContinuous h ∧
          SetValued.SeqLowerHemicontinuous G ∧
          (∀ u, (G u).Nonempty ∧ ¬ Convex ℝ (G u)) ∧
          ∃ (a : ℝ) (K_lip : ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin 2)),
            0 < a ∧
            φ 0 = 0 ∧
            (∀ s ∈ Set.Icc 0 a, φ s ∈ Metric.closedBall 0 1) ∧
            LipschitzOnWith K_lip φ (Set.Icc 0 a) ∧
            ODE.IsAbsolutelyContinuousOn φ 0 a ∧
            ∀ᵐ s ∂(volume.restrict (Set.Icc 0 a)),
              HasDerivAt φ (deriv φ s) s ∧
              ∃ hs : φ s ∈ Metric.closedBall 0 1,
                ∀ ε > 0, ∃ u : Lp E (ENNReal.ofReal 2) μ,
                  deriv φ s ∈ openSetNeighborhood 2 (G u) ε ∧
                  Ψ u = integralFunctional μ 2 (h ⟨φ s, hs⟩).1 u + integralFunctional μ 2 g u) := by
  let hFact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ennreal_ofReal one_le_two
  have hSep : TopologicalSpace.SeparableSpace witnessSeqSpace :=
    lp.separableSpace (by norm_num)
  have hAtomless : IsAtomless witnessUnitMeas := isAtomless_witnessUnitMeas
  let M : ℝ → ℝ := fun _ ↦ Real.pi / 2
  let g : ℝ → witnessSeqSpace → ℝ := fun _ x ↦ (1 / 4 : ℝ) * Real.sin (x 0)
  let f : ℝ → witnessSeqSpace → ℝ := fun _ x ↦ Real.arctan (x 0)
  have hM_int : Integrable M witnessUnitMeas := integrable_const (Real.pi / 2)
  have hg_cara : IsCaratheodoryIntegrand g :=
    ⟨fun _ ↦ measurable_const,
     fun _ ↦ continuous_const.mul (Real.continuous_sin.comp continuous_witness_apply_zero)⟩
  have hg_mem : g ∈ caratheodoryIntegrableClass witnessUnitMeas 2 witnessSeqSpace := by
    refine caratheodory_mem_caratheodoryIntegrableClass_of_bound (c := 0) one_le_two hg_cara
      (integrable_const (1 / 4 : ℝ)) ?_
    exact Eventually.of_forall fun _ x ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), zero_mul, add_zero]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one (x 0))
  have hf_cara : IsCaratheodoryIntegrand f :=
    ⟨fun _ ↦ measurable_const,
     fun _ ↦ Real.continuous_arctan.comp continuous_witness_apply_zero⟩
  have hf_bound : ∀ t : ℝ, ∀ x : witnessSeqSpace, |f t x| ≤ M t := fun _ x ↦
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (x 0)).le, (Real.arctan_lt_pi_div_two (x 0)).le⟩
  have hf_mem : f ∈ caratheodoryIntegrableClass witnessUnitMeas 2 witnessSeqSpace :=
    caratheodory_mem_caratheodoryIntegrableClass_of_bound (c := 0) one_le_two hf_cara hM_int
      (Eventually.of_forall fun t x ↦ by simpa using hf_bound t x)
  have hf_noext : noGlobalExtremaSet f = Set.univ := by
    ext t
    simp only [mem_noGlobalExtremaSet_iff, mem_univ, iff_true,
      hasNoGlobalExtrema_iff_forall_exists_lt_and_gt]
    intro y
    let x_lo : witnessSeqSpace := lp.single 2 0 (y 0 - 1)
    let x_hi : witnessSeqSpace := lp.single 2 0 (y 0 + 1)
    have hx_lo : x_lo 0 = y 0 - 1 := by simp [x_lo]
    have hx_hi : x_hi 0 = y 0 + 1 := by simp [x_hi]
    refine ⟨⟨x_lo, ?_⟩, ⟨x_hi, ?_⟩⟩
    · dsimp only [f]
      rw [hx_lo]
      exact Real.arctan_strictMono (by linarith)
    · dsimp only [f]
      rw [hx_hi]
      exact Real.arctan_strictMono (by linarith)
  have hf_meas : witnessUnitMeas (noGlobalExtremaSet f) = 1 := by
    rw [hf_noext, witnessUnitMeas_univ]
  have hf_lam : f ∈ lambdaClass witnessUnitMeas 2 M :=
    mem_lambdaClass_iff.mpr ⟨hf_mem, hf_bound, by rw [hf_meas]; exact zero_lt_one⟩
  let Ψ := witnessDual hFact
  have hL_lt : ((1 / 4 : ℝ≥0) : ℝ) < ‖Ψ‖ :=
    lt_of_lt_of_le (by norm_num) (one_le_norm_witnessDual hFact)
  have hg_lip : LipschitzWith (1 / 4 : ℝ≥0) (integralFunctional witnessUnitMeas 2 g) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, integralFunctional_apply, integralFunctional_apply,
      ← integral_sub ((mem_caratheodoryIntegrableClass_iff.mp hg_mem).2 u)
        ((mem_caratheodoryIntegrableClass_iff.mp hg_mem).2 v)]
    have hw_sub : Integrable (u - v) witnessUnitMeas :=
      memLp_one_iff_integrable.mp ((Lp.memLp (u - v)).mono_exponent (by norm_num))
    have hdiff_int : Integrable (fun t ↦ g t (u t) - g t (v t)) witnessUnitMeas :=
      ((mem_caratheodoryIntegrableClass_iff.mp hg_mem).2 u).sub
        ((mem_caratheodoryIntegrableClass_iff.mp hg_mem).2 v)
    have hae_le : (fun t ↦ |g t (u t) - g t (v t)|) ≤ᵐ[witnessUnitMeas]
        fun t ↦ (1 / 4 : ℝ) *
          ‖(u - v : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t‖ := by
      filter_upwards [Lp.coeFn_sub u v] with t ht
      have ht' : (u - v : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t =
          u t - v t := ht
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc
        |Real.sin (u t 0) - Real.sin (v t 0)|
            ≤ |u t 0 - v t 0| := Real.abs_sin_sub_sin_le (u t 0) (v t 0)
        _ = |(u t - v t) 0| := rfl
        _ ≤ ‖u t - v t‖ := abs_apply_zero_le_norm (u t - v t)
        _ = ‖(u - v : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t‖ := by rw [ht']
    calc
      |∫ t, (g t (u t) - g t (v t)) ∂witnessUnitMeas|
          ≤ ∫ t, |g t (u t) - g t (v t)| ∂witnessUnitMeas := abs_integral_le_integral_abs
      _ ≤ ∫ t, (1 / 4 : ℝ) *
            ‖(u - v : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t‖ ∂witnessUnitMeas :=
          integral_mono_ae hdiff_int.abs (hw_sub.norm.const_mul (1 / 4 : ℝ)) hae_le
      _ = (1 / 4 : ℝ) *
            ∫ t, ‖(u - v : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) t‖
              ∂witnessUnitMeas := integral_const_mul _ _
      _ ≤ ((1 / 4 : ℝ≥0) : ℝ) * ‖u - v‖ := by
          push_cast
          exact mul_le_mul_of_nonneg_left
            (integral_norm_le_lp_norm_witness hFact (u - v)) (by norm_num)
  refine ⟨witnessSeqSpace_not_finiteDimensional, hSep, inferInstance, hAtomless, hM_int, hg_mem,
    hf_noext, hf_meas, hf_lam, Ψ, witnessDual_apply hFact, hL_lt, hg_lip, ?_, ?_, ?_⟩
  · let V : Set (Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas) :=
      {u | Ψ u = integralFunctional witnessUnitMeas 2 g u}
    have hV : V ∈ subLipschitzLevelFamily witnessUnitMeas 2 one_le_two witnessSeqSpace :=
      (mem_subLipschitzLevelFamily_iff one_le_two).mpr ⟨Ψ, g, 1 / 4, hg_mem, hL_lt, hg_lip, rfl⟩
    obtain ⟨u₀, hu₀_sol⟩ :=
      nonempty_solutionMultifunction_of_bound (f := fun _ _ ↦ (0 : ℝ)) one_le_two
        (integrable_const (0 : ℝ)) hL_lt hg_lip
        ⟨fun _ ↦ measurable_const, fun _ ↦ continuous_const⟩
        (Eventually.of_forall fun _ _ ↦ by simp)
    have hu₀_V : u₀ ∈ V := by
      have hsol := mem_solutionMultifunction_iff.mp hu₀_sol
      rw [integralFunctional_apply] at hsol
      simp only [integral_zero, zero_add] at hsol
      exact hsol
    refine ⟨u₀, hu₀_V, fun lam hlam ↦ ?_⟩
    exact constrained_approximation_lp one_le_two (fun _ ↦ hf_cara) hM_int zero_le_one
      (fun _ ↦ Eventually.of_forall fun t x ↦ (hf_bound t x).trans
        (le_add_of_nonneg_right (by positivity)))
      hf_cara (fun _ _ ↦ tendsto_const_nhds) (Eventually.of_forall hf_bound)
      (by rw [hf_meas]; exact zero_lt_one) hV hu₀_V hlam
  · intro hf_lam'
    exact seqLowerHemicontinuousAt_solutionMultifunction one_le_two hM_int zero_le_one hg_mem
      hL_lt hg_lip hf_lam'
  · let h_fun : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        (ℝ → witnessSeqSpace → ℝ) :=
      fun y _ x ↦ (1 / (1 + ‖y.1‖ ^ 2)) * Real.arctan (x 0)
    have hh_mem : ∀ y, h_fun y ∈ lambdaClass witnessUnitMeas 2 M := by
      intro y
      have hc_pos : 0 < 1 / (1 + ‖y.1‖ ^ 2) := by positivity
      have hc_le : 1 / (1 + ‖y.1‖ ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [sq_nonneg ‖y.1‖]) (by positivity)
      have hy_cara : IsCaratheodoryIntegrand (h_fun y) :=
        ⟨fun _ ↦ measurable_const,
         fun _ ↦ continuous_const.mul (Real.continuous_arctan.comp continuous_witness_apply_zero)⟩
      have hy_bdd : ∀ t x, |h_fun y t x| ≤ M t := fun t x ↦ by
        dsimp only [h_fun]
        rw [abs_mul, abs_of_pos hc_pos]
        exact (mul_le_of_le_one_left (abs_nonneg _) hc_le).trans (hf_bound t x)
      have hy_int : h_fun y ∈ caratheodoryIntegrableClass witnessUnitMeas 2 witnessSeqSpace :=
        caratheodory_mem_caratheodoryIntegrableClass_of_bound (c := 0) one_le_two hy_cara hM_int
          (Eventually.of_forall fun t x ↦ by simpa using hy_bdd t x)
      have hy_noext : noGlobalExtremaSet (h_fun y) = Set.univ := by
        ext t
        simp only [mem_noGlobalExtremaSet_iff, mem_univ, iff_true,
          hasNoGlobalExtrema_iff_forall_exists_lt_and_gt]
        intro z
        let x_lo : witnessSeqSpace := lp.single 2 0 (z 0 - 1)
        let x_hi : witnessSeqSpace := lp.single 2 0 (z 0 + 1)
        refine ⟨⟨x_lo, ?_⟩, ⟨x_hi, ?_⟩⟩
        · dsimp only [h_fun]
          have hx : x_lo 0 = z 0 - 1 := by simp [x_lo]
          rw [hx]
          exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (by linarith)) hc_pos
        · dsimp only [h_fun]
          have hx : x_hi 0 = z 0 + 1 := by simp [x_hi]
          rw [hx]
          exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (by linarith)) hc_pos
      exact mem_lambdaClass_iff.mpr
        ⟨hy_int, hy_bdd, by rw [hy_noext, witnessUnitMeas_univ]; exact zero_lt_one⟩
    let h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        lambdaClass witnessUnitMeas 2 M :=
      fun y ↦ ⟨h_fun y, hh_mem y⟩
    have hh_cont : Continuous h := by
      refine continuous_pi ?_ |>.subtype_mk hh_mem
      intro t
      refine continuous_pi fun x ↦ ?_
      have hden : ∀ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          1 + ‖y.1‖ ^ 2 ≠ 0 := fun y ↦ by positivity
      exact (continuous_const.div
        (continuous_const.add ((continuous_subtype_val.norm).pow 2)) hden).mul continuous_const
    let e_vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let γ₁ : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas →
        EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ (Ψ u + 1) • e_vec
    let γ₂ : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas →
        EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ (Ψ u - 1) • e_vec
    have hγ₁_cont : Continuous γ₁ :=
      (Ψ.continuous.add continuous_const).smul continuous_const
    have hγ₂_cont : Continuous γ₂ :=
      (Ψ.continuous.sub continuous_const).smul continuous_const
    have he_vec_zero : e_vec.ofLp 0 = 1 := by
      simp [e_vec, EuclideanSpace.single]
    let G : Lp witnessSeqSpace (ENNReal.ofReal 2) witnessUnitMeas →
        Set (EuclideanSpace ℝ (Fin 2)) :=
      fun u ↦ {γ₁ u, γ₂ u}
    have hG_lhc : SetValued.SeqLowerHemicontinuous G := by
      rw [SetValued.seqLowerHemicontinuous_iff]
      intro u₀ z hz u_seq hu_lim
      rcases hz with rfl | hmem2
      · exact ⟨fun n ↦ γ₁ (u_seq n), hγ₁_cont.continuousAt.tendsto.comp hu_lim,
          Eventually.of_forall fun _ ↦ Or.inl rfl⟩
      · rw [mem_singleton_iff.mp hmem2]
        exact ⟨fun n ↦ γ₂ (u_seq n), hγ₂_cont.continuousAt.tendsto.comp hu_lim,
          Eventually.of_forall fun _ ↦ Or.inr (mem_singleton _)⟩
    have hG_ne_nc : ∀ u, (G u).Nonempty ∧ ¬ Convex ℝ (G u) := by
      intro u
      refine ⟨⟨γ₁ u, Or.inl rfl⟩, fun hconv ↦ ?_⟩
      have hmid : (1 / 2 : ℝ) • γ₁ u + (1 / 2 : ℝ) • γ₂ u ∈ G u :=
        hconv (Or.inl rfl) (Or.inr (mem_singleton _))
          (by norm_num) (by norm_num) (by norm_num)
      rcases hmid with h1 | h2
      · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h1
        simp only [γ₁, γ₂, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, he_vec_zero, mul_one] at hc0
        linarith
      · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
          (mem_singleton_iff.mp h2)
        simp only [γ₁, γ₂, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, he_vec_zero, mul_one] at hc0
        linarith
    obtain ⟨a, K_lip, φ, ha, hφ0, hφ_ball, hφ_lip, hφ_ac, hae⟩ :=
      exists_lipschitz_differential_inclusion_approx one_le_two hM_int hg_mem hL_lt hg_lip
        (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one hh_cont.seqContinuous hG_lhc
        (fun u ↦ (hG_ne_nc u).1)
    exact ⟨h, G, hh_cont.seqContinuous, hG_lhc, hG_ne_nc,
      a, K_lip, φ, ha, hφ0, hφ_ball, hφ_lip, hφ_ac, hae⟩

end InfiniteDimWitness

end Papers.arxiv_2512_08347
