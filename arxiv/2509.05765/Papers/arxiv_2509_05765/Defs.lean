module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.MetricSubregularityGrowth
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularProximal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Globalized Semismooth Newton on Prox-Regular Composite Problems

This module formalizes the problem formulation, proximal-gradient residual mappings,
forward-backward envelope operators, generalized Hessians, standing assumptions, Algorithm 1
(`PGSSN`), and local superlinear convergence conditions from Yuqia Wu, Pengcheng Wu, Yaohua Hu,
Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular Optimization
Problems* (`arXiv:2509.05765v1`).

All definitions are stated on the canonical Euclidean space `EuclideanSpace ℝ (Fin n)` and reuse
the variational-analysis carriers from `PaperLib.Optimization.VariationalAnalysis`.

## Main declarations

- `compositeObj`, `effDom`, `IsCompositeRegular`: composite objective `F(x) = f(x) + g(x)` and
  standing regularity assumption.
- `pgMap`, `pgResidualSet`, `proxSelection`, `pgSelection`, `pgResidual`, `IsLStationaryPoint`:
  proximal-gradient mapping `𝒯_γ`, set-valued and single-valued residual `ℛ_γ`, and
  `L`-stationary points.
- `hessianShift`, `fbeGenHessian`: curvature operator `Q_γ(x) = I - γ ∇²f(x)` and generalized
  Hessian `∂² F_γ(x)`.
- `vecSupport`, `minSupportAbs`: vector support and minimum nonzero magnitude `|v|_min` (`§1.3`).
- `IsProxRegularObjective`, `IsLocallySingleValuedLipschitzAt`, `IsPGSSNConstants`, `IsPGSSNStep`,
  `IsPGSSNRun`: Assumption 2 and Algorithm 1.
- `fbeStar`, `pgMapStar`, `pgSelectionStar`, `pgResidualSetStar`, `pgResidualStar`,
  `stationarySetStar`: asymptotic envelope and stationary set at `γ = L̃⁻¹`.
- `HasProxModulusLtAt`, `IsClusterProxModulusBounded`, `IsLocalConvergenceRegime`,
  `IsSuperlinearDirectionSeq`, `HasCalmGenHessian`, `HasPosSemidefGenHessian`,
  `HasOrderSemismoothResidual`: cluster-point prox-regularity modulus condition, Assumption 4,
  superlinear direction condition, and conditions `(C1)`–`(C3)` (`§5`).

## Source correspondence

- Composite model `Eq. (1)` and Assumption 1 (`Final_version.tex:95-110`).
- Residual `Eq. (2)` and Definition 2.1 (`Final_version.tex:120-180`).
- Forward-backward envelope `Eq. (11)` (`Final_version.tex:313-318`).
- Generalized Hessian `Eq. (14)`, Assumption 2, Algorithm 1, and Assumption 3
  (`Final_version.tex:453-559`).
- Asymptotic notation `Eq. (17)` (`Final_version.tex:648-651`).
- Assumption 4 and conditions `(C1)`–`(C3)` (`Final_version.tex:736-789`).

## Source clarifications

- Assumption 1(i) (`Final_version.tex:101-103`) states only that `O ⊃ dom g` is open;
  Lemma 2.2(ii) requires `Convex ℝ O` so line segments in `O` remain inside `O` (counterexample
  in `Preliminaries.lean`; see `README.md`).
- Proposition 4.1(ii) (`Final_version.tex:622-624`) invokes [Themelis–Stella–Patrinos 2018,
  Theorem 4.7] at cluster points without stating its modulus requirement `r < L̃`;
  `IsClusterProxModulusBounded` records this condition explicitly (with counterexample in
  `ClusterProperties.lean` and unconditional verification for the paper's `ℓ_q` and fused-`ℓ_0`
  regularizers in `LqExamples.lean`, `FusedZeroProxRegular.lean`, and `FusedZeroExamples.lean`).
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Composite Objective, Effective Domain, and Vector Support -/

section BasicCarriers

variable {E : Type*}

/-- Effective domain `{x | h x ≠ ⊤}` of an extended-real-valued function `h`. -/
def effDom (h : E → EReal) : Set E := {x : E | h x ≠ ⊤}

theorem effDom_def (h : E → EReal) : effDom h = {x : E | h x ≠ ⊤} := by rfl

@[simp, grind =]
theorem mem_effDom_iff {h : E → EReal} {x : E} : x ∈ effDom h ↔ h x ≠ ⊤ := by rfl

/-- Composite objective `F(x) := f(x) + g(x)` of problem `Eq. (1)`. -/
noncomputable def compositeObj (f : E → ℝ) (g : E → EReal) (x : E) : EReal := (f x : EReal) + g x

theorem compositeObj_def (f : E → ℝ) (g : E → EReal) :
    compositeObj f g = fun x ↦ (f x : EReal) + g x := by rfl

@[simp, grind =]
theorem compositeObj_apply (f : E → ℝ) (g : E → EReal) (x : E) :
    compositeObj f g x = (f x : EReal) + g x := by rfl

theorem compositeObj_ne_bot (f : E → ℝ) {g : E → EReal}
    (hg : IsProperPotential g) (x : E) : compositeObj f g x ≠ ⊥ := by
  rw [compositeObj_apply]
  intro h
  rcases EReal.add_eq_bot_iff.1 h with h1 | h2
  · exact EReal.coe_ne_bot (f x) h1
  · exact hg.ne_bot x h2

theorem compositeObj_ne_top_iff {f : E → ℝ} {g : E → EReal} {x : E} :
    compositeObj f g x ≠ ⊤ ↔ x ∈ effDom g := by
  rw [compositeObj_apply, mem_effDom_iff]
  constructor
  · intro h hg_top
    apply h
    rw [hg_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot (f x))]
  · intro hx
    exact EReal.add_ne_top (EReal.coe_ne_top (f x)) hx

theorem toReal_compositeObj (f : E → ℝ) {g : E → EReal}
    (hg : IsProperPotential g) {x : E} (hx : x ∈ effDom g) :
    (compositeObj f g x).toReal = f x + (g x).toReal := by
  have htop : g x ≠ ⊤ := hx
  have hbot : g x ≠ ⊥ := hg.ne_bot x
  conv_lhs => rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add]
  exact EReal.toReal_coe _

end BasicCarriers

section Support

variable {n : ℕ}

/-- Coordinate support `{i : Fin n | x i ≠ 0}` of a Euclidean vector `x ∈ ℝⁿ`. -/
def vecSupport (x : EuclideanSpace ℝ (Fin n)) : Set (Fin n) := {i : Fin n | x i ≠ 0}

theorem vecSupport_def (x : EuclideanSpace ℝ (Fin n)) : vecSupport x = {i | x i ≠ 0} := by rfl

@[simp, grind =]
theorem mem_vecSupport_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by rfl

/-- Minimum nonzero coordinate magnitude `|x|_min := inf {|x_i| : i ∈ supp(x)}` valued in `EReal`
(taking `⊤` when `x = 0` so `(ν : EReal) ≤ minSupportAbs x` uniformly means
`∀ i ∈ vecSupport x, ν ≤ |x i|`). -/
noncomputable def minSupportAbs (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ i ∈ vecSupport x, ((|x i| : ℝ) : EReal)

theorem minSupportAbs_def (x : EuclideanSpace ℝ (Fin n)) :
    minSupportAbs x = ⨅ i ∈ vecSupport x, ((|x i| : ℝ) : EReal) := by rfl

@[grind =]
theorem coe_le_minSupportAbs_iff {x : EuclideanSpace ℝ (Fin n)} {ν : ℝ} :
    (ν : EReal) ≤ minSupportAbs x ↔ ∀ i : Fin n, x i ≠ 0 → ν ≤ |x i| := by
  simp [minSupportAbs]

end Support

/-! ### Proximal-Gradient Mapping, Residual Operators, and `L`-Stationarity -/

section ProxSelection

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Canonical global selection of `highOrderProxOp h 2 γ u`, coinciding with the unique proximal
point whenever `highOrderProxOp h 2 γ u = {p}`. -/
noncomputable def proxSelection (h : E → EReal) (γ : ℝ) (u : E) : E := by
  classical
  exact if hne : (highOrderProxOp h 2 γ u).Nonempty then hne.some else u

theorem proxSelection_def (h : E → EReal) (γ : ℝ) (u : E) :
    proxSelection h γ u =
      (by classical exact if hne : (highOrderProxOp h 2 γ u).Nonempty then hne.some else u) := by
  rfl

theorem proxSelection_mem {h : E → EReal} {γ : ℝ} {u : E}
    (hne : (highOrderProxOp h 2 γ u).Nonempty) :
    proxSelection h γ u ∈ highOrderProxOp h 2 γ u := by
  classical
  dsimp only [proxSelection]
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact hne.some_mem

@[simp]
theorem proxSelection_eq_of_eq_singleton {h : E → EReal} {γ : ℝ} {u p : E}
    (hp : highOrderProxOp h 2 γ u = {p}) : proxSelection h γ u = p := by
  have hne : (highOrderProxOp h 2 γ u).Nonempty := hp ▸ singleton_nonempty p
  have hmem := proxSelection_mem hne
  rwa [hp, mem_singleton_iff] at hmem

end ProxSelection

section HilbertOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proximal-gradient mapping `𝒯_γ(x) := 𝒫_γ g(x - γ ∇f(x))` from `Eq. (2)`. -/
noncomputable def pgMap (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) : Set H :=
  highOrderProxOp g 2 γ (x - γ • gradient f x)

theorem pgMap_def (f : H → ℝ) (g : H → EReal) (γ : ℝ) :
    pgMap f g γ = fun x ↦ highOrderProxOp g 2 γ (x - γ • gradient f x) := by rfl

@[simp, grind =]
theorem mem_pgMap_iff {f : H → ℝ} {g : H → EReal} {γ : ℝ} {x z : H} :
    z ∈ pgMap f g γ x ↔ z ∈ highOrderProxOp g 2 γ (x - γ • gradient f x) := by rfl

/-- Set-valued proximal-gradient residual `ℛ_γ(x) := {γ⁻¹ (x - z) | z ∈ 𝒯_γ(x)}` (`Eq. (2)`). -/
noncomputable def pgResidualSet (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) : Set H :=
  (fun z : H ↦ γ⁻¹ • (x - z)) '' pgMap f g γ x

theorem pgResidualSet_def (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) :
    pgResidualSet f g γ x = (fun z : H ↦ γ⁻¹ • (x - z)) '' pgMap f g γ x := by rfl

@[grind =]
theorem mem_pgResidualSet_iff {f : H → ℝ} {g : H → EReal} {γ : ℝ} {x r : H} :
    r ∈ pgResidualSet f g γ x ↔ ∃ z ∈ pgMap f g γ x, γ⁻¹ • (x - z) = r := by rfl

theorem zero_mem_pgResidualSet_iff {f : H → ℝ} {g : H → EReal} {γ : ℝ} (hγ : γ ≠ 0) {x : H} :
    (0 : H) ∈ pgResidualSet f g γ x ↔ x ∈ pgMap f g γ x := by
  rw [mem_pgResidualSet_iff]
  constructor
  · rintro ⟨z, hz, h0⟩
    have hxz : x = z := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hγ))
    subst hxz
    exact hz
  · intro hx
    exact ⟨x, hx, by simp⟩

/-- Point `x` is an `L`-stationary point of `F = f + g` (`Definition 2.1`)
if there exists `γ > 0` such that `0 ∈ ℛ_γ(x)`. -/
def IsLStationaryPoint (f : H → ℝ) (g : H → EReal) (x : H) : Prop :=
  ∃ γ > (0 : ℝ), (0 : H) ∈ pgResidualSet f g γ x

theorem isLStationaryPoint_def (f : H → ℝ) (g : H → EReal) (x : H) :
    IsLStationaryPoint f g x = (∃ γ > (0 : ℝ), (0 : H) ∈ pgResidualSet f g γ x) := by rfl

@[grind =]
theorem isLStationaryPoint_iff {f : H → ℝ} {g : H → EReal} {x : H} :
    IsLStationaryPoint f g x ↔ ∃ γ > (0 : ℝ), (0 : H) ∈ pgResidualSet f g γ x := by rfl

/-- Single-valued selection `x ↦ proxSelection g γ (x - γ • gradient f x)` of `𝒯_γ`. -/
noncomputable def pgSelection (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) : H :=
  proxSelection g γ (x - γ • gradient f x)

theorem pgSelection_def (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) :
    pgSelection f g γ x = proxSelection g γ (x - γ • gradient f x) := by rfl

@[simp]
theorem pgSelection_eq_of_eq_singleton {f : H → ℝ} {g : H → EReal} {γ : ℝ} {x p : H}
    (hp : pgMap f g γ x = {p}) : pgSelection f g γ x = p :=
  proxSelection_eq_of_eq_singleton hp

/-- Single-valued residual `x ↦ γ⁻¹ • (x - pgSelection f g γ x)` agreeing with `ℛ_γ` wherever
`𝒯_γ` is single-valued. -/
noncomputable def pgResidual (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) : H :=
  γ⁻¹ • (x - pgSelection f g γ x)

theorem pgResidual_def (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) :
    pgResidual f g γ x = γ⁻¹ • (x - pgSelection f g γ x) := by rfl

@[simp]
theorem pgResidualSet_eq_singleton_pgResidual {f : H → ℝ} {g : H → EReal} {γ : ℝ} {x p : H}
    (hp : pgMap f g γ x = {p}) : pgResidualSet f g γ x = {pgResidual f g γ x} := by
  rw [pgResidualSet_def, hp, image_singleton, pgResidual_def, pgSelection_eq_of_eq_singleton hp]

/-- Curvature operator `Q_γ(x) := I - γ ∇²f(x)` from Proposition 2.2. -/
noncomputable def hessianShift (f : H → ℝ) (γ : ℝ) (x : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient f) x

theorem hessianShift_def (f : H → ℝ) (γ : ℝ) (x : H) :
    hessianShift f γ x = ContinuousLinearMap.id ℝ H - γ • fderiv ℝ (gradient f) x := by rfl

@[simp, grind =]
theorem hessianShift_apply (f : H → ℝ) (γ : ℝ) (x v : H) :
    hessianShift f γ x v = v - γ • fderiv ℝ (gradient f) x v := by rfl

/-- Generalized Hessian `∂² F_γ(x) := {γ⁻¹ Q_γ(x)(I - W Q_γ(x)) | W ∈ ∂_C 𝒫_γ g(x - γ ∇f(x))}`
from `Eq. (14)` (`Final_version.tex:458-460`). -/
def fbeGenHessian (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) : Set (H →L[ℝ] H) :=
  {M : H →L[ℝ] H |
    ∃ W ∈ clarkeJacobian (proxSelection g γ) (x - γ • gradient f x),
      M = γ⁻¹ • (hessianShift f γ x).comp
        (ContinuousLinearMap.id ℝ H - W.comp (hessianShift f γ x))}

theorem fbeGenHessian_def (f : H → ℝ) (g : H → EReal) (γ : ℝ) (x : H) :
    fbeGenHessian f g γ x =
      {M : H →L[ℝ] H |
        ∃ W ∈ clarkeJacobian (proxSelection g γ) (x - γ • gradient f x),
          M = γ⁻¹ • (hessianShift f γ x).comp
            (ContinuousLinearMap.id ℝ H - W.comp (hessianShift f γ x))} := by rfl

@[grind =]
theorem mem_fbeGenHessian_iff {f : H → ℝ} {g : H → EReal} {γ : ℝ} {x : H} {M : H →L[ℝ] H} :
    M ∈ fbeGenHessian f g γ x ↔
      ∃ W ∈ clarkeJacobian (proxSelection g γ) (x - γ • gradient f x),
        M = γ⁻¹ • (hessianShift f γ x).comp
          (ContinuousLinearMap.id ℝ H - W.comp (hessianShift f γ x)) := by rfl

end HilbertOperators

/-! ### Standing Assumptions and Algorithm 1 (`PGSSN`) -/

section GeneralPredicates

/-- Set-valued map `T : E → Set F` is locally single-valued and Lipschitz continuous around `x`
(`Final_version.tex:483`). -/
def IsLocallySingleValuedLipschitzAt {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (T : E → Set F) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, ∃ t : E → F, (∀ z ∈ U, T z = {t z}) ∧ LipschitzOnWith K t U

theorem isLocallySingleValuedLipschitzAt_def {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (T : E → Set F) (x : E) :
    IsLocallySingleValuedLipschitzAt T x =
      (∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, ∃ t : E → F, (∀ z ∈ U, T z = {t z}) ∧ LipschitzOnWith K t U) := by
  rfl

@[grind =]
theorem isLocallySingleValuedLipschitzAt_iff {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {T : E → Set F} {x : E} :
    IsLocallySingleValuedLipschitzAt T x ↔
      ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0, ∃ t : E → F, (∀ z ∈ U, T z = {t z}) ∧ LipschitzOnWith K t U := by
  rfl

/-- Set `ω(x⁰)` of cluster points of a sequence `x : ℕ → E` (`Final_version.tex:615`). -/
def seqClusterSet {E : Type*} [TopologicalSpace E] (x : ℕ → E) : Set E :=
  {xStar : E | MapClusterPt xStar atTop x}

theorem seqClusterSet_def {E : Type*} [TopologicalSpace E] (x : ℕ → E) :
    seqClusterSet x = {xStar : E | MapClusterPt xStar atTop x} := by rfl

@[simp, grind =]
theorem mem_seqClusterSet_iff {E : Type*} [TopologicalSpace E] {x : ℕ → E} {xStar : E} :
    xStar ∈ seqClusterSet x ↔ MapClusterPt xStar atTop x := by rfl

/-- Sequence `{d^k}` is a sequence of superlinear directions relative to `{x^k}` and `S`
(`Final_version.tex:748-749`), stated division-free (`dist(x^k + d^k, S) ≤ c_k dist(x^k, S)` with
`c_k → 0`) so `dist(x^k, S) = 0` cannot vacuously satisfy `a / 0 = 0`. -/
def IsSuperlinearDirectionSeq {E : Type*} [SeminormedAddCommGroup E]
    (x d : ℕ → E) (S : Set E) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, Metric.infDist (x k + d k) S ≤ c k * Metric.infDist (x k) S

theorem isSuperlinearDirectionSeq_def {E : Type*} [SeminormedAddCommGroup E]
    (x d : ℕ → E) (S : Set E) :
    IsSuperlinearDirectionSeq x d S =
      (∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, Metric.infDist (x k + d k) S ≤ c k * Metric.infDist (x k) S) := by rfl

@[grind =]
theorem isSuperlinearDirectionSeq_iff {E : Type*} [SeminormedAddCommGroup E]
    {x d : ℕ → E} {S : Set E} :
    IsSuperlinearDirectionSeq x d S ↔
      ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, Metric.infDist (x k + d k) S ≤ c k * Metric.infDist (x k) S := by rfl

/-- Metric projection set `proj_S(x) := {z ∈ S | dist x z = infDist x S}` (`§1.3`). -/
def metricProjSet {E : Type*} [PseudoMetricSpace E] (S : Set E) (x : E) : Set E :=
  {z ∈ S | dist x z = Metric.infDist x S}

theorem metricProjSet_def {E : Type*} [PseudoMetricSpace E] (S : Set E) (x : E) :
    metricProjSet S x = {z ∈ S | dist x z = Metric.infDist x S} := by rfl

@[grind =]
theorem mem_metricProjSet_iff {E : Type*} [PseudoMetricSpace E] {S : Set E} {x z : E} :
    z ∈ metricProjSet S x ↔ z ∈ S ∧ dist x z = Metric.infDist x S := by rfl

/-- Admissible algorithmic constants for Algorithm 1 (`Final_version.tex:466`). -/
def IsPGSSNConstants (β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ 0 < α ∧ 1 / (L + α) ≤ γBar ∧ lTilde = L + 2 * α ∧
    0 < τ ∧ τ < 1 ∧ 0 < ϱ ∧ ϱ < 1 - τ ∧
    0 < ςLow ∧ ςLow < ςHigh ∧ 0 < σLow ∧ σLow < σHigh

theorem isPGSSNConstants_def (β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh : ℝ) :
    IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh =
      (0 < β ∧ β < 1 ∧ 0 < α ∧ 1 / (L + α) ≤ γBar ∧ lTilde = L + 2 * α ∧
        0 < τ ∧ τ < 1 ∧ 0 < ϱ ∧ ϱ < 1 - τ ∧
        0 < ςLow ∧ ςLow < ςHigh ∧ 0 < σLow ∧ σLow < σHigh) := by rfl

@[grind =]
theorem isPGSSNConstants_iff {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh : ℝ} :
    IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh ↔
      0 < β ∧ β < 1 ∧ 0 < α ∧ 1 / (L + α) ≤ γBar ∧ lTilde = L + 2 * α ∧
        0 < τ ∧ τ < 1 ∧ 0 < ϱ ∧ ϱ < 1 - τ ∧
        0 < ςLow ∧ ςLow < ςHigh ∧ 0 < σLow ∧ σLow < σHigh := by rfl

end GeneralPredicates

section EuclideanModel

variable {n : ℕ}

/-- Standing problem regularity (`Assumption 1`, repaired with `Convex ℝ O`):
`O` is an open convex superset of `effDom g`, `f` is `C²` on `O` with `L`-Lipschitz gradient
(`L > 0`) and `L₂`-Lipschitz Hessian (`L₂ ≥ 0`), `g` is proper and lsc, and `F = f + g` is bounded
below on `ℝⁿ`. -/
def IsCompositeRegular (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal) (L L₂ : ℝ) : Prop :=
  IsOpen O ∧ Convex ℝ O ∧ effDom g ⊆ O ∧ 0 < L ∧ 0 ≤ L₂ ∧ ContDiffOn ℝ 2 f O ∧
    (∀ x ∈ O, ∀ y ∈ O, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ∧
    (∀ x ∈ O, ∀ y ∈ O, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ L₂ * ‖x - y‖) ∧
    IsProperPotential g ∧ LowerSemicontinuous g ∧
    ∃ fLow : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), (fLow : EReal) ≤ compositeObj f g x

theorem isCompositeRegular_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal) (L L₂ : ℝ) :
    IsCompositeRegular O f g L L₂ =
      (IsOpen O ∧ Convex ℝ O ∧ effDom g ⊆ O ∧ 0 < L ∧ 0 ≤ L₂ ∧ ContDiffOn ℝ 2 f O ∧
        (∀ x ∈ O, ∀ y ∈ O, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ∧
        (∀ x ∈ O, ∀ y ∈ O, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ L₂ * ‖x - y‖) ∧
        IsProperPotential g ∧ LowerSemicontinuous g ∧
        ∃ fLow : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), (fLow : EReal) ≤ compositeObj f g x) := by rfl

@[grind =]
theorem isCompositeRegular_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ : ℝ} :
    IsCompositeRegular O f g L L₂ ↔
      IsOpen O ∧ Convex ℝ O ∧ effDom g ⊆ O ∧ 0 < L ∧ 0 ≤ L₂ ∧ ContDiffOn ℝ 2 f O ∧
        (∀ x ∈ O, ∀ y ∈ O, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ∧
        (∀ x ∈ O, ∀ y ∈ O, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ L₂ * ‖x - y‖) ∧
        IsProperPotential g ∧ LowerSemicontinuous g ∧
        ∃ fLow : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), (fLow : EReal) ≤ compositeObj f g x := by rfl

theorem IsCompositeRegular.isOpen {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ : ℝ}
    (h : IsCompositeRegular O f g L L₂) : IsOpen O := h.1

theorem IsCompositeRegular.contDiffOn {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal} {L L₂ : ℝ}
    (h : IsCompositeRegular O f g L L₂) : ContDiffOn ℝ 2 f O := h.2.2.2.2.2.1

/-- Prox-regularity and prox-boundedness assumption (`Assumption 2`). -/
def IsProxRegularObjective (g : EuclideanSpace ℝ (Fin n) → EReal) (L : ℝ) : Prop :=
  (∀ x ∈ effDom g, IsProxRegularAt g x) ∧ ENNReal.ofReal (1 / L) ≤ highOrderProxThreshold g 2

theorem isProxRegularObjective_def (g : EuclideanSpace ℝ (Fin n) → EReal) (L : ℝ) :
    IsProxRegularObjective g L =
      ((∀ x ∈ effDom g, IsProxRegularAt g x) ∧
        ENNReal.ofReal (1 / L) ≤ highOrderProxThreshold g 2) := by rfl

@[grind =]
theorem isProxRegularObjective_iff {g : EuclideanSpace ℝ (Fin n) → EReal} {L : ℝ} :
    IsProxRegularObjective g L ↔
      (∀ x ∈ effDom g, IsProxRegularAt g x) ∧
        ENNReal.ofReal (1 / L) ≤ highOrderProxThreshold g 2 := by rfl

/-- Quadratic subproblem objective in Step (2b) of Algorithm 1 (`Final_version.tex:489`). -/
noncomputable def ssnSubproblemObj
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (γTilde τ σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let r := pgResidual f g γTilde x
  (1 / 2 : ℝ) * ⟪d, (H + (‖r‖ ^ τ * σ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d⟫ +
    ⟪hessianShift f γTilde x r, d⟫

theorem ssnSubproblemObj_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (γTilde τ σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n)) :
    ssnSubproblemObj f g γTilde τ σ x H d =
      (1 / 2 : ℝ) * ⟪d, (H + (‖pgResidual f g γTilde x‖ ^ τ * σ) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d⟫ +
      ⟪hessianShift f γTilde x (pgResidual f g γTilde x), d⟫ := by rfl

@[simp]
theorem ssnSubproblemObj_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (γTilde τ σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ssnSubproblemObj f g γTilde τ σ x H 0 = 0 := by simp [ssnSubproblemObj_def]

/-- Line-search trial point `β^l (x + d) + (1 - β^l) 𝒯_{γ̃}(x)` in Step (2c) of Algorithm 1. -/
noncomputable def ssnTrialPoint
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β γTilde : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (l : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (β ^ l) • (x + d) + (1 - β ^ l) • pgSelection f g γTilde x

theorem ssnTrialPoint_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β γTilde : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    ssnTrialPoint f g β γTilde x d l =
      (β ^ l) • (x + d) + (1 - β ^ l) • pgSelection f g γTilde x := by rfl

@[simp]
theorem ssnTrialPoint_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β γTilde : ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    ssnTrialPoint f g β γTilde x d 0 = x + d := by simp [ssnTrialPoint_def]

/-- Line-search acceptance predicate in Step (2c) of Algorithm 1 (`Final_version.tex:494`). -/
def IsSSNLineSearchAccepted (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β L γTilde : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (l : ℕ) : Prop :=
  ssnTrialPoint f g β γTilde x d l ∈ O ∧
    (forwardBackwardEnvelope f g γTilde (ssnTrialPoint f g β γTilde x d l)).toReal ≤
      (forwardBackwardEnvelope f g γTilde x).toReal -
        ((γTilde - γTilde ^ 2 * L) / 4) * ‖pgResidual f g γTilde x‖ ^ 2

theorem isSSNLineSearchAccepted_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β L γTilde : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    IsSSNLineSearchAccepted O f g β L γTilde x d l =
      (ssnTrialPoint f g β γTilde x d l ∈ O ∧
        (forwardBackwardEnvelope f g γTilde (ssnTrialPoint f g β γTilde x d l)).toReal ≤
          (forwardBackwardEnvelope f g γTilde x).toReal -
            ((γTilde - γTilde ^ 2 * L) / 4) * ‖pgResidual f g γTilde x‖ ^ 2) := by rfl

@[grind =]
theorem isSSNLineSearchAccepted_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {β L γTilde : ℝ} {x d : EuclideanSpace ℝ (Fin n)} {l : ℕ} :
    IsSSNLineSearchAccepted O f g β L γTilde x d l ↔
      ssnTrialPoint f g β γTilde x d l ∈ O ∧
        (forwardBackwardEnvelope f g γTilde (ssnTrialPoint f g β γTilde x d l)).toReal ≤
          (forwardBackwardEnvelope f g γTilde x).toReal -
            ((γTilde - γTilde ^ 2 * L) / 4) * ‖pgResidual f g γTilde x‖ ^ 2 := by rfl

/-- One full iteration (`y^k ↦ x^k ↦ y^{k+1}`) of Algorithm 1. -/
def IsPGSSNStep (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh : ℝ)
    (y x yNext d : EuclideanSpace ℝ (Fin n)) (γ γTilde σ ς : ℝ)
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (m l : ℕ) : Prop :=
  y ∈ O ∧ γ ∈ Icc (1 / (L + α)) γBar ∧ x ∈ pgMap f g γ y ∧
    (compositeObj f g x).toReal ≤
      (forwardBackwardEnvelope f g γ y).toReal - (α / 2) * ‖x - y‖ ^ 2 ∧
    γTilde = lTilde⁻¹ * β ^ m ∧
    IsLeast {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (lTilde⁻¹ * β ^ j)) x} m ∧
    H ∈ fbeGenHessian f g γTilde x ∧ σ ∈ Icc σLow σHigh ∧ ς ∈ Icc ςLow ςHigh ∧
    d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ς * ‖pgResidual f g γTilde x‖ ^ ϱ) ∧
    IsMinOn (ssnSubproblemObj f g γTilde τ σ x H)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ς * ‖pgResidual f g γTilde x‖ ^ ϱ)) d ∧
    IsLeast {j : ℕ | IsSSNLineSearchAccepted O f g β L γTilde x d j} l ∧
    yNext = ssnTrialPoint f g β γTilde x d l

theorem isPGSSNStep_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh : ℝ)
    (y x yNext d : EuclideanSpace ℝ (Fin n)) (γ γTilde σ ς : ℝ)
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (m l : ℕ) :
    IsPGSSNStep O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh y x yNext d γ γTilde σ ς H m l =
      (y ∈ O ∧ γ ∈ Icc (1 / (L + α)) γBar ∧ x ∈ pgMap f g γ y ∧
        (compositeObj f g x).toReal ≤
          (forwardBackwardEnvelope f g γ y).toReal - (α / 2) * ‖x - y‖ ^ 2 ∧
        γTilde = lTilde⁻¹ * β ^ m ∧
        IsLeast {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (lTilde⁻¹ * β ^ j)) x} m ∧
        H ∈ fbeGenHessian f g γTilde x ∧ σ ∈ Icc σLow σHigh ∧ ς ∈ Icc ςLow ςHigh ∧
        d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ς * ‖pgResidual f g γTilde x‖ ^ ϱ) ∧
        IsMinOn (ssnSubproblemObj f g γTilde τ σ x H)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ς * ‖pgResidual f g γTilde x‖ ^ ϱ)) d ∧
        IsLeast {j : ℕ | IsSSNLineSearchAccepted O f g β L γTilde x d j} l ∧
        yNext = ssnTrialPoint f g β γTilde x d l) := by rfl

/-- Infinite sequence generated by Algorithm 1 (`Final_version.tex:532`). -/
def IsPGSSNRun (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh : ℝ)
    (x y d : ℕ → EuclideanSpace ℝ (Fin n)) (γ γTilde σ ς : ℕ → ℝ)
    (H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (m l : ℕ → ℕ) : Prop :=
  IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh ∧
    ∀ k : ℕ, IsPGSSNStep O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      (y k) (x k) (y (k + 1)) (d k) (γ k) (γTilde k) (σ k) (ς k) (H k) (m k) (l k)

theorem isPGSSNRun_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh : ℝ)
    (x y d : ℕ → EuclideanSpace ℝ (Fin n)) (γ γTilde σ ς : ℕ → ℝ)
    (H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (m l : ℕ → ℕ) :
    IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh x y d γ γTilde σ ς H m l =
      (IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh ∧
        ∀ k : ℕ, IsPGSSNStep O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
          (y k) (x k) (y (k + 1)) (d k) (γ k) (γTilde k) (σ k) (ς k) (H k) (m k) (l k)) := by rfl

@[grind =]
theorem isPGSSNRun_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh : ℝ}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m l : ℕ → ℕ} :
    IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh x y d γ γTilde σ ς H m l ↔
      IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh ∧
        ∀ k : ℕ, IsPGSSNStep O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
          (y k) (x k) (y (k + 1)) (d k) (γ k) (γTilde k) (σ k) (ς k) (H k) (m k) (l k) := by rfl

/-! ### Asymptotic Envelope `F_*`, Stationary Set `𝒳*`, and Local Regime -/

/-- Asymptotic forward-backward envelope `F_* := F_{L̃⁻¹}` (`Eq. (17)`). -/
noncomputable def fbeStar (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  forwardBackwardEnvelope f g lTilde⁻¹ x

theorem fbeStar_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) :
    fbeStar f g lTilde = forwardBackwardEnvelope f g lTilde⁻¹ := by rfl

@[simp, grind =]
theorem fbeStar_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fbeStar f g lTilde x = forwardBackwardEnvelope f g lTilde⁻¹ x := by rfl

/-- Asymptotic PG mapping `𝒯_* := 𝒯_{L̃⁻¹}` (`Eq. (17)`). -/
noncomputable def pgMapStar (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  pgMap f g lTilde⁻¹ x

theorem pgMapStar_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) :
    pgMapStar f g lTilde = pgMap f g lTilde⁻¹ := by rfl

@[simp, grind =]
theorem pgMapStar_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pgMapStar f g lTilde x = pgMap f g lTilde⁻¹ x := by rfl

/-- Asymptotic PG selection `pgSelection f g L̃⁻¹` (`Eq. (17)`). -/
noncomputable def pgSelectionStar (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  pgSelection f g lTilde⁻¹ x

theorem pgSelectionStar_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) :
    pgSelectionStar f g lTilde = pgSelection f g lTilde⁻¹ := by rfl

@[simp, grind =]
theorem pgSelectionStar_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pgSelectionStar f g lTilde x = pgSelection f g lTilde⁻¹ x := by rfl

/-- Set-valued asymptotic residual `ℛ_* := ℛ_{L̃⁻¹}` (`Eq. (17)`). -/
noncomputable def pgResidualSetStar (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  pgResidualSet f g lTilde⁻¹ x

theorem pgResidualSetStar_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) :
    pgResidualSetStar f g lTilde = pgResidualSet f g lTilde⁻¹ := by rfl

@[simp, grind =]
theorem pgResidualSetStar_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pgResidualSetStar f g lTilde x = pgResidualSet f g lTilde⁻¹ x := by rfl

/-- Single-valued asymptotic residual `pgResidual f g L̃⁻¹` (`Eq. (17)`). -/
noncomputable def pgResidualStar (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  pgResidual f g lTilde⁻¹ x

theorem pgResidualStar_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) :
    pgResidualStar f g lTilde = pgResidual f g lTilde⁻¹ := by rfl

@[simp, grind =]
theorem pgResidualStar_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pgResidualStar f g lTilde x = pgResidual f g lTilde⁻¹ x := by rfl

/-- Asymptotic stationary set `𝒳* := {x ∈ ℝⁿ | 0 ∈ ℛ_*(x)}` (`Eq. (17)`). -/
def stationarySetStar (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSetStar f g lTilde x}

theorem stationarySetStar_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) :
    stationarySetStar f g lTilde =
      {x | (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSetStar f g lTilde x} := by rfl

@[simp, grind =]
theorem mem_stationarySetStar_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {lTilde : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stationarySetStar f g lTilde ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ pgResidualSetStar f g lTilde x := by rfl

/-- Prox-regularity modulus condition of [Themelis–Stella–Patrinos 2018, Theorem 4.7] at `xStar`:
`g` admits a local prox-regular quadratic minorant around `(xStar, -∇f(xStar))` with modulus
`r < lTilde`. -/
def HasProxModulusLtAt (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (lTilde : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > (0 : ℝ), ∃ r < lTilde,
    ∀ z ∈ Metric.closedBall xStar ε, ∀ z' ∈ Metric.closedBall xStar ε,
      g z ≤ (((g xStar).toReal + ε : ℝ) : EReal) →
        ∀ v ∈ innerLimitingSubdiff g z ∩ Metric.closedBall (-gradient f xStar) ε,
          (((g z).toReal + ⟪v, z' - z⟫ - (r / 2) * ‖z' - z‖ ^ 2 : ℝ) : EReal) ≤ g z'

theorem hasProxModulusLtAt_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    HasProxModulusLtAt f g lTilde xStar =
      (∃ ε > (0 : ℝ), ∃ r < lTilde,
        ∀ z ∈ Metric.closedBall xStar ε, ∀ z' ∈ Metric.closedBall xStar ε,
          g z ≤ (((g xStar).toReal + ε : ℝ) : EReal) →
            ∀ v ∈ innerLimitingSubdiff g z ∩ Metric.closedBall (-gradient f xStar) ε,
              (((g z).toReal + ⟪v, z' - z⟫ - (r / 2) * ‖z' - z‖ ^ 2 : ℝ) : EReal) ≤ g z') := by rfl

@[grind =]
theorem hasProxModulusLtAt_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {lTilde : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    HasProxModulusLtAt f g lTilde xStar ↔
      ∃ ε > (0 : ℝ), ∃ r < lTilde,
        ∀ z ∈ Metric.closedBall xStar ε, ∀ z' ∈ Metric.closedBall xStar ε,
          g z ≤ (((g xStar).toReal + ε : ℝ) : EReal) →
            ∀ v ∈ innerLimitingSubdiff g z ∩ Metric.closedBall (-gradient f xStar) ε,
              (((g z).toReal + ⟪v, z' - z⟫ - (r / 2) * ‖z' - z‖ ^ 2 : ℝ) : EReal) ≤ g z' := by rfl

/-- Cluster-point prox-regularity modulus condition: every `xStar ∈ ω(x⁰)` satisfies
`HasProxModulusLtAt f g lTilde xStar`. -/
def IsClusterProxModulusBounded (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ xStar ∈ seqClusterSet x, HasProxModulusLtAt f g lTilde xStar

theorem isClusterProxModulusBounded_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsClusterProxModulusBounded f g lTilde x =
      (∀ xStar ∈ seqClusterSet x, HasProxModulusLtAt f g lTilde xStar) := by rfl

@[grind =]
theorem isClusterProxModulusBounded_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {lTilde : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsClusterProxModulusBounded f g lTilde x ↔
      ∀ xStar ∈ seqClusterSet x, HasProxModulusLtAt f g lTilde xStar := by rfl

/-- Local convergence regime (`Assumption 4`, `Final_version.tex:736-744`). -/
def IsLocalConvergenceRegime (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Tendsto x atTop (𝓝 xStar) ∧ xStar ∈ stationarySetStar f g lTilde ∧
    IsLocalMin (compositeObj f g) xStar ∧
    (∃ ε > (0 : ℝ), ∃ κ > (0 : ℝ),
      (∀ z ∈ Metric.closedBall xStar ε ∩ O, (pgResidualSetStar f g lTilde z).Nonempty →
        Metric.infDist z (stationarySetStar f g lTilde) ≤
          κ * Metric.infDist 0 (pgResidualSetStar f g lTilde z)) ∧
      ∃ εBar ∈ Ioo (0 : ℝ) ε,
        ∀ z ∈ Metric.closedBall xStar εBar ∩ stationarySetStar f g lTilde,
          fbeStar f g lTilde z = fbeStar f g lTilde xStar)

theorem isLocalConvergenceRegime_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsLocalConvergenceRegime O f g lTilde x xStar =
      (Tendsto x atTop (𝓝 xStar) ∧ xStar ∈ stationarySetStar f g lTilde ∧
        IsLocalMin (compositeObj f g) xStar ∧
        (∃ ε > (0 : ℝ), ∃ κ > (0 : ℝ),
          (∀ z ∈ Metric.closedBall xStar ε ∩ O, (pgResidualSetStar f g lTilde z).Nonempty →
            Metric.infDist z (stationarySetStar f g lTilde) ≤
              κ * Metric.infDist 0 (pgResidualSetStar f g lTilde z)) ∧
          ∃ εBar ∈ Ioo (0 : ℝ) ε,
            ∀ z ∈ Metric.closedBall xStar εBar ∩ stationarySetStar f g lTilde,
              fbeStar f g lTilde z = fbeStar f g lTilde xStar)) := by rfl

@[grind =]
theorem isLocalConvergenceRegime_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal} {lTilde : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsLocalConvergenceRegime O f g lTilde x xStar ↔
      Tendsto x atTop (𝓝 xStar) ∧ xStar ∈ stationarySetStar f g lTilde ∧
        IsLocalMin (compositeObj f g) xStar ∧
        (∃ ε > (0 : ℝ), ∃ κ > (0 : ℝ),
          (∀ z ∈ Metric.closedBall xStar ε ∩ O, (pgResidualSetStar f g lTilde z).Nonempty →
            Metric.infDist z (stationarySetStar f g lTilde) ≤
              κ * Metric.infDist 0 (pgResidualSetStar f g lTilde z)) ∧
          ∃ εBar ∈ Ioo (0 : ℝ) ε,
            ∀ z ∈ Metric.closedBall xStar εBar ∩ stationarySetStar f g lTilde,
              fbeStar f g lTilde z = fbeStar f g lTilde xStar) := by rfl

/-- Condition `(C1)` (`Final_version.tex:784`): Hölder calmness of `∂² F_*` with exponent
`ρ₁ ∈ (τ, 1]` along projections onto `𝒳*` near `x*`. -/
def HasCalmGenHessian (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (lTilde τ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε₁ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ ρ₁ ∈ Ioc τ 1,
    ∀ x ∈ Metric.closedBall xStar ε₁ ∩ O,
      ∀ xBar ∈ metricProjSet (stationarySetStar f g lTilde) x,
        ∀ H ∈ fbeGenHessian f g lTilde⁻¹ x,
          ∃ HBar ∈ fbeGenHessian f g lTilde⁻¹ xBar, ‖H - HBar‖ ≤ κ₁ * ‖x - xBar‖ ^ ρ₁

theorem hasCalmGenHessian_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (lTilde τ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    HasCalmGenHessian O f g lTilde τ xStar =
      (∃ ε₁ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ ρ₁ ∈ Ioc τ 1,
        ∀ x ∈ Metric.closedBall xStar ε₁ ∩ O,
          ∀ xBar ∈ metricProjSet (stationarySetStar f g lTilde) x,
            ∀ H ∈ fbeGenHessian f g lTilde⁻¹ x,
              ∃ HBar ∈ fbeGenHessian f g lTilde⁻¹ xBar, ‖H - HBar‖ ≤ κ₁ * ‖x - xBar‖ ^ ρ₁) := by
  rfl

@[grind =]
theorem hasCalmGenHessian_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {lTilde τ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    HasCalmGenHessian O f g lTilde τ xStar ↔
      ∃ ε₁ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ ρ₁ ∈ Ioc τ 1,
        ∀ x ∈ Metric.closedBall xStar ε₁ ∩ O,
          ∀ xBar ∈ metricProjSet (stationarySetStar f g lTilde) x,
            ∀ H ∈ fbeGenHessian f g lTilde⁻¹ x,
              ∃ HBar ∈ fbeGenHessian f g lTilde⁻¹ xBar, ‖H - HBar‖ ≤ κ₁ * ‖x - xBar‖ ^ ρ₁ := by
  rfl

/-- Condition `(C2)` (`Final_version.tex:786`): positive semidefiniteness `H ⪰ 0` (`⟪d, H d⟫ ≥ 0`)
of every `H ∈ ∂² F_*(x)` for `x ∈ 𝒳* ∩ 𝔹(x*, δ)`. -/
def HasPosSemidefGenHessian (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ δ > (0 : ℝ),
    ∀ x ∈ stationarySetStar f g lTilde ∩ Metric.closedBall xStar δ,
      ∀ H ∈ fbeGenHessian f g lTilde⁻¹ x, ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, H d⟫

theorem hasPosSemidefGenHessian_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (lTilde : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    HasPosSemidefGenHessian f g lTilde xStar =
      (∃ δ > (0 : ℝ),
        ∀ x ∈ stationarySetStar f g lTilde ∩ Metric.closedBall xStar δ,
          ∀ H ∈ fbeGenHessian f g lTilde⁻¹ x, ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, H d⟫) := by
  rfl

@[grind =]
theorem hasPosSemidefGenHessian_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {lTilde : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    HasPosSemidefGenHessian f g lTilde xStar ↔
      ∃ δ > (0 : ℝ),
        ∀ x ∈ stationarySetStar f g lTilde ∩ Metric.closedBall xStar δ,
          ∀ H ∈ fbeGenHessian f g lTilde⁻¹ x, ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, H d⟫ := by
  rfl

/-- Condition `(C3)` (`Final_version.tex:788`): `ρ₂`-order uniform semismoothness of `ℛ_*` around
`x*` along `O` with `ρ₂ ∈ [τ, 1]`. -/
def HasOrderSemismoothResidual (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (lTilde τ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε₂ > (0 : ℝ), ∃ κ₂ > (0 : ℝ), ∃ ρ₂ ∈ Icc τ 1,
    ∀ x ∈ Metric.closedBall xStar ε₂ ∩ O, ∀ y ∈ Metric.closedBall xStar ε₂ ∩ O,
      ∀ Jx ∈ clarkeJacobian (pgResidualStar f g lTilde) x,
        ‖pgResidualStar f g lTilde y - pgResidualStar f g lTilde x - Jx (y - x)‖ ≤
          κ₂ * ‖y - x‖ ^ (1 + ρ₂)

theorem hasOrderSemismoothResidual_def (O : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (lTilde τ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    HasOrderSemismoothResidual O f g lTilde τ xStar =
      (∃ ε₂ > (0 : ℝ), ∃ κ₂ > (0 : ℝ), ∃ ρ₂ ∈ Icc τ 1,
        ∀ x ∈ Metric.closedBall xStar ε₂ ∩ O, ∀ y ∈ Metric.closedBall xStar ε₂ ∩ O,
          ∀ Jx ∈ clarkeJacobian (pgResidualStar f g lTilde) x,
            ‖pgResidualStar f g lTilde y - pgResidualStar f g lTilde x - Jx (y - x)‖ ≤
              κ₂ * ‖y - x‖ ^ (1 + ρ₂)) := by rfl

@[grind =]
theorem hasOrderSemismoothResidual_iff {O : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {lTilde τ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    HasOrderSemismoothResidual O f g lTilde τ xStar ↔
      ∃ ε₂ > (0 : ℝ), ∃ κ₂ > (0 : ℝ), ∃ ρ₂ ∈ Icc τ 1,
        ∀ x ∈ Metric.closedBall xStar ε₂ ∩ O, ∀ y ∈ Metric.closedBall xStar ε₂ ∩ O,
          ∀ Jx ∈ clarkeJacobian (pgResidualStar f g lTilde) x,
            ‖pgResidualStar f g lTilde y - pgResidualStar f g lTilde x - Jx (y - x)‖ ≤
              κ₂ * ‖y - x‖ ^ (1 + ρ₂) := by rfl

end EuclideanModel

end Papers.arxiv_2509_05765
