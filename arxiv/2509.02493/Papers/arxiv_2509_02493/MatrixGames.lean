module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raj Kiriti Velicheti, Subhonmesh Bose,
   Tamer Başar, "Harnessing Information in Incentive Design", arXiv:2509.02493 (v1),
   https://arxiv.org/abs/2509.02493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02493.Defs
public import TauCeti.Topology.PL.Map

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.Topology.PL.FiniteInf

/-!
# Matrix-Game Feedback Stackelberg Equilibria, Persuasion, and Costly Monitoring

General theory of matrix-game feedback Stackelberg incentive design under complete information
(`G₁`), Bayesian asymmetric information (`G₂`), agent-chosen Bayesian persuasion (`G₃`), and
principal-chosen costly information acquisition (`G₄`), following Section 3 of Velicheti, Bose,
and Başar, *Harnessing Information in Incentive Design* (`arXiv:2509.02493v1`).

## Main declarations

* `feasibleG1_nonempty`, `bayesFeasibleG2_nonempty`, `isClosed_feasibleG2`,
  `isCompact_feasibleG2`, `convex_feasibleG2`: polytope geometry and feasibility of `G₁` and `G₂`.
* `finite_extremePoints_feasibleG2`, `nonempty_recSignal`, `finite_recSignal`,
  `RecSignal.fintype`, `instFintypeRecSignal`: polyhedral vertex characterization and finiteness
  of recommendation signals `RecSignal G`.
* `exists_optCostPG1State_attained`, `exists_optCostPG2_attained`, `exists_recSignal_optCostG2`,
  `optCostPG1_le_optCostPG2`: equilibrium attainment and the Principal's information rent
  inequality `J_{P,1}^\star(μ₀) ≤ J_{P,2}^\star(μ₀)`.
* `optCostPG2Fun_eq_iInf_recSignal`, `isPiecewiseAffineOn_of_eq_iInf_continuousAffineMap`,
  `isPiecewiseAffine_optCostPG2Fun`, `concaveOn_optCostPG2Fun`, `continuous_optCostPG2Fun`,
  `expectedPosteriorVal_optCostPG2Fun_le`: concavity, piecewise affinity via
  `TauCeti.IsPiecewiseAffineOn`, continuity, and Blackwell–Jensen benefit of information.
* `lowerSemicontinuous_optCostAG2Fun`, `optCostAG3_eq_simplexBiconjugate`,
  `exists_kernel_optCostAG3`, `optCostAG3_eq_optCostAG3RecLP`: lower semicontinuity of
  `J_{A,2}^\star`, convexification characterization of `J_{A,3}^\star`, and equivalence with the
  action-recommendation linear program (`prog: g3_agent`).
* `expected_binaryEntropy_ref_eq_weighted`, `optCostPG4_eq_simplexBiconjugate`,
  `optCostPG4_fin_two_uniform_eq_simplexBiconjugate`, `counterexample_unweighted_ref_entropy_eq`,
  `counterexample_unweighted_lemma3`: sharp Alonso–Câmara likelihood-weighted identity, repaired
  costly-monitoring convexification formula, and disproofs of the unweighted source formulas.

## Source correspondence

* `\label{Subsec: g1_g2_matrix}` (`arxivCDC.tex`, lines 387–513):
  `feasibleG1_nonempty`, `bayesFeasibleG2_nonempty`, `exists_optCostPG1State_attained`,
  `exists_optCostPG2_attained`, `optCostPG1_le_optCostPG2`.
* `\label{lem: cvx_obj}` (lines 518–551): `optCostPG2Fun_eq_iInf_recSignal`,
  `isPiecewiseAffine_optCostPG2Fun`, `concaveOn_optCostPG2Fun`, `continuous_optCostPG2Fun`,
  `expectedPosteriorVal_optCostPG2Fun_le`.
* `\label{lem: g2_convexification}`, `\label{prog: g3_agent}` (lines 554–652):
  `finite_extremePoints_feasibleG2`, `nonempty_recSignal`, `finite_recSignal`,
  `exists_recSignal_optCostG2`, `lowerSemicontinuous_optCostAG2Fun`,
  `optCostAG3_eq_simplexBiconjugate`, `exists_kernel_optCostAG3`, `optCostAG3_eq_optCostAG3RecLP`.
* `\label{eq: g4_agent_min}` (lines 740–764): `expected_binaryEntropy_ref_eq_weighted`,
  `optCostPG4_eq_simplexBiconjugate`, `optCostPG4_fin_two_uniform_eq_simplexBiconjugate`,
  `counterexample_unweighted_ref_entropy_eq`, `counterexample_unweighted_lemma3`.

## Formalization Notes

* Line 759 of `arxivCDC.tex` (`arXiv:2509.02493v1`) writes the
  reference-prior expected posterior entropy under `μ₀'` as the unweighted `μ₀`-expectation of
  `H(μ_s')`, omitting the likelihood-ratio weight `GameTheory.priorRatioWeight`, which invalidates
  the unweighted identity (`counterexample_unweighted_ref_entropy_eq`) and the resulting Lemma 3
  formula (`counterexample_unweighted_lemma3`). The sharp repairs are proved in
  `expected_binaryEntropy_ref_eq_weighted` and `optCostPG4_eq_simplexBiconjugate`.
-/

public section

open Filter Set
open scoped BigOperators

namespace Papers.arxiv_2509_02493

/-! ### 1. Polytope Geometry, Compactness, and Extreme Points of `G₁` / `G₂` -/

section PolytopeGeometry

/-- Continuity of `toMatrixVec`. -/
@[fun_prop]
theorem continuous_toMatrixVec {U V : Type*} [Finite U] :
    Continuous (toMatrixVec (U := U) (V := V)) := by
  have := Fintype.ofFinite U
  rw [continuous_pi_iff]; intro v; rw [continuous_pi_iff]; intro u
  have heq : (fun γ : V → Convexity.StdSimplex ℝ U ↦ toMatrixVec γ v u) =
      fun γ ↦ (γ v).weights u :=
    funext fun γ ↦ toMatrixVec_apply γ v u
  rw [heq]
  exact (Convexity.StdSimplex.continuous_weights_apply ℝ u).comp (continuous_apply v)

/-- For every state `θ`, at least one action `v : V` admits a nonempty `G₁` feasible policy set. -/
theorem feasibleG1_nonempty {U V Θ : Type*} [Fintype U] [Nonempty U] [Finite V] [Nonempty V]
    (G : MatrixGame U V Θ) (θ : Θ) :
    ∃ v : V, (feasibleG1 G θ v).Nonempty := by
  have := Fintype.ofFinite V
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let γ₀ : V → Convexity.StdSimplex ℝ U := fun _ ↦ Convexity.StdSimplex.single u₀
  obtain ⟨v, _, hv⟩ := Finset.univ.exists_min_image
    (fun l : V ↦ expectedMatrixCost (G.costA θ) (γ₀ l) l) Finset.univ_nonempty
  exact ⟨v, γ₀, (mem_feasibleG1_iff).2 fun l ↦ hv l (Finset.mem_univ l)⟩

/-- The Bayesian feasible set `bayesFeasibleG2 G` is nonempty for any matrix game. -/
theorem bayesFeasibleG2_nonempty {U V Θ : Type*} [Fintype U] [Nonempty U] [Finite V] [Nonempty V]
    (G : MatrixGame U V Θ) :
    (bayesFeasibleG2 G).Nonempty := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let γ₀ : V → Convexity.StdSimplex ℝ U := fun _ ↦ Convexity.StdSimplex.single u₀
  let hmin (θ : Θ) := Finset.univ.exists_min_image
    (fun l : V ↦ expectedMatrixCost (G.costA θ) (γ₀ l) l) Finset.univ_nonempty
  refine ⟨(fun θ ↦ (hmin θ).choose, γ₀), ?_⟩
  rw [mem_bayesFeasibleG2_iff, mem_feasibleG2_iff]
  exact fun θ l ↦ (hmin θ).choose_spec.2 l (Finset.mem_univ l)

/-- Closedness of the `G₁` feasible policy set `feasibleG1 G θ v`. -/
theorem isClosed_feasibleG1 {U V Θ : Type*} [Fintype U]
    (G : MatrixGame U V Θ) (θ : Θ) (v : V) :
    IsClosed (feasibleG1 G θ v) := by
  have heq : feasibleG1 G θ v = ⋂ l : V, {γ : V → Convexity.StdSimplex ℝ U |
      expectedMatrixCost (G.costA θ) (γ v) v ≤
        expectedMatrixCost (G.costA θ) (γ l) l} := by
    ext γ; simp [feasibleG1_def]
  rw [heq]
  exact isClosed_iInter fun l ↦ isClosed_le
    (continuous_policy_expectedMatrixCost (G.costA θ) v)
    (continuous_policy_expectedMatrixCost (G.costA θ) l)

/-- Compactness of the `G₁` feasible policy set `feasibleG1 G θ v`. -/
theorem isCompact_feasibleG1 {U V Θ : Type*} [Fintype U] [Finite V]
    (G : MatrixGame U V Θ) (θ : Θ) (v : V) :
    IsCompact (feasibleG1 G θ v) := by
  have := Fintype.ofFinite V
  exact (isClosed_feasibleG1 G θ v).isCompact

/-- Closedness of the `G₂` feasible policy polytope `feasibleG2 G σ`. -/
theorem isClosed_feasibleG2 {U V Θ : Type*} [Fintype U]
    (G : MatrixGame U V Θ) (σ : Θ → V) :
    IsClosed (feasibleG2 G σ) := by
  have heq : feasibleG2 G σ = ⋂ θ : Θ, feasibleG1 G θ (σ θ) := by
    ext γ; simp [feasibleG2_def]
  rw [heq]
  exact isClosed_iInter fun θ ↦ isClosed_feasibleG1 G θ (σ θ)

/-- Compactness of `feasibleG2 G σ` inside the compact policy cube `V → Convexity.StdSimplex ℝ U`.
-/
theorem isCompact_feasibleG2 {U V Θ : Type*} [Fintype U] [Finite V]
    (G : MatrixGame U V Θ) (σ : Θ → V) :
    IsCompact (feasibleG2 G σ) := by
  have := Fintype.ofFinite V
  exact (isClosed_feasibleG2 G σ).isCompact

/-- Compactness of the Euclidean image `toMatrixVec '' feasibleG2 G σ` in `V → U → ℝ`. -/
theorem isCompact_toMatrixVec_feasibleG2 {U V Θ : Type*} [Fintype U] [Finite V]
    (G : MatrixGame U V Θ) (σ : Θ → V) :
    IsCompact (toMatrixVec '' feasibleG2 G σ) :=
  (isCompact_feasibleG2 G σ).image continuous_toMatrixVec

private def coordFunctional {U V : Type*} (v : V) (u : U) : Module.Dual ℝ (V → U → ℝ) where
  toFun x := x v u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rowSumFunctional {U V : Type*} [Fintype U] (v : V) :
    Module.Dual ℝ (V → U → ℝ) where
  toFun x := ∑ u : U, x v u
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

private def icFunctional {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ)
    (σ : Θ → V) (θ : Θ) (l : V) : Module.Dual ℝ (V → U → ℝ) where
  toFun x := (∑ u : U, x l u * G.costA θ u l) - ∑ u : U, x (σ θ) u * G.costA θ u (σ θ)
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]; ring

private abbrev PolyIndex (U V Θ : Type*) := (V × U) ⊕ V ⊕ V ⊕ (Θ × V)

private noncomputable def polyFunctional {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ)
    (σ : Θ → V) : PolyIndex U V Θ → Module.Dual ℝ (V → U → ℝ)
  | Sum.inl (v, u) => coordFunctional v u
  | Sum.inr (Sum.inl v) => rowSumFunctional v
  | Sum.inr (Sum.inr (Sum.inl v)) => -rowSumFunctional v
  | Sum.inr (Sum.inr (Sum.inr (θ, l))) => icFunctional G σ θ l

private def polyBound {U V Θ : Type*} : PolyIndex U V Θ → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => -1
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

private lemma toMatrixVec_image_feasibleG2_eq_polyhedron {U V Θ : Type*} [Fintype U]
    (G : MatrixGame U V Θ) (σ : Θ → V) :
    toMatrixVec '' feasibleG2 G σ = TauCeti.polyhedron (polyFunctional G σ) polyBound := by
  ext x
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [TauCeti.mem_polyhedron]
    rintro (⟨v, u⟩ | v | v | ⟨θ, l⟩)
    · simp only [polyFunctional, coordFunctional, polyBound, LinearMap.coe_mk, AddHom.coe_mk,
        toMatrixVec_apply]
      exact (γ v).weights_nonneg u
    · simp [polyFunctional, rowSumFunctional, polyBound]
    · simp [polyFunctional, rowSumFunctional, polyBound]
    · have hle := (mem_feasibleG2_iff.1 hγ) θ l
      simp only [polyFunctional, icFunctional, polyBound, LinearMap.coe_mk, AddHom.coe_mk,
        toMatrixVec_apply, sub_nonneg]
      simpa [expectedMatrixCost_apply] using hle
  · intro hx
    rw [TauCeti.mem_polyhedron] at hx
    have hnn : ∀ v u, 0 ≤ x v u := fun v u ↦ hx (Sum.inl (v, u))
    have hsum : ∀ v, ∑ u : U, x v u = 1 := fun v ↦ by
      have hge : 1 ≤ ∑ u : U, x v u := hx (Sum.inr (Sum.inl v))
      have hle : -1 ≤ -(∑ u : U, x v u) := hx (Sum.inr (Sum.inr (Sum.inl v)))
      linarith
    refine ⟨fun v ↦ GameTheory.simplexOfWeights (x v) (hnn v) (hsum v), ?_, ?_⟩
    · rw [mem_feasibleG2_iff]
      intro θ l
      have hic := hx (Sum.inr (Sum.inr (Sum.inr (θ, l))))
      simpa [polyFunctional, icFunctional, polyBound, expectedMatrixCost_apply] using hic
    · ext v u; simp [toMatrixVec_apply]

/-- Convexity of the Euclidean polytope `toMatrixVec '' feasibleG2 G σ`. -/
theorem convex_feasibleG2 {U V Θ : Type*} [Fintype U] (G : MatrixGame U V Θ) (σ : Θ → V) :
    Convex ℝ (toMatrixVec '' feasibleG2 G σ) := by
  rw [toMatrixVec_image_feasibleG2_eq_polyhedron]; exact TauCeti.convex_polyhedron

/-- Finiteness of extreme points of `toMatrixVec '' feasibleG2 G σ` for each response profile `σ`.
-/
theorem finite_extremePoints_feasibleG2 {U V Θ : Type*} [Fintype U] [Finite V] [Finite Θ]
    (G : MatrixGame U V Θ) (σ : Θ → V) :
    Set.Finite (Set.extremePoints ℝ (toMatrixVec '' feasibleG2 G σ)) := by
  rw [toMatrixVec_image_feasibleG2_eq_polyhedron]
  let P : Set (V → U → ℝ) := TauCeti.polyhedron (polyFunctional G σ) polyBound
  let act : P.extremePoints ℝ → Set (PolyIndex U V Θ) :=
    fun x ↦ TauCeti.activeSet (polyFunctional G σ) polyBound x.1
  have hinj : Function.Injective act := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hact
    have hzero : x₁ - x₂ = 0 :=
      (TauCeti.mem_extremePoints_polyhedron_iff.1 hx₁).2 (x₁ - x₂) fun j hj ↦ by
        have hj₂ : j ∈ TauCeti.activeSet (polyFunctional G σ) polyBound x₂ := by
          simpa [act, hact] using hj
        rw [map_sub, TauCeti.mem_activeSet.1 hj, TauCeti.mem_activeSet.1 hj₂, sub_self]
    exact Subtype.ext (sub_eq_zero.1 hzero)
  exact Finite.of_injective act hinj

/-- Nonemptiness of the extreme-point recommendation signal set `RecSignal G`. -/
theorem nonempty_recSignal {U V Θ : Type*} [Fintype U] [Nonempty U] [Finite V] [Nonempty V]
    (G : MatrixGame U V Θ) :
    Nonempty (RecSignal G) := by
  obtain ⟨⟨σ, γ⟩, hγ⟩ := bayesFeasibleG2_nonempty G
  rw [mem_bayesFeasibleG2_iff] at hγ
  obtain ⟨x, hx⟩ := (isCompact_toMatrixVec_feasibleG2 G σ).extremePoints_nonempty
    ⟨toMatrixVec γ, γ, hγ, rfl⟩
  obtain ⟨γ', _, rfl⟩ := extremePoints_subset hx
  exact ⟨⟨σ, γ', hx⟩⟩

/-- Finiteness of the extreme-point recommendation signal set `RecSignal G`. -/
theorem finite_recSignal {U V Θ : Type*} [Fintype U] [Finite V] [Finite Θ]
    (G : MatrixGame U V Θ) :
    Finite (RecSignal G) := by
  let embed : RecSignal G →
      (σ : Θ → V) × Set.extremePoints ℝ (toMatrixVec '' feasibleG2 G σ) :=
    fun s ↦ ⟨s.resp, ⟨toMatrixVec s.policy, s.isExtreme⟩⟩
  have hinj : Function.Injective embed := by
    intro s₁ s₂ h
    have hpol : toMatrixVec s₁.policy = toMatrixVec s₂.policy := by
      cases s₁; cases s₂
      obtain ⟨rfl, hsnd⟩ := Sigma.ext_iff.1 h
      exact congrArg Subtype.val (eq_of_heq hsnd)
    exact RecSignal.ext (congrArg Sigma.fst h) (toMatrixVec_injective hpol)
  have : ∀ σ : Θ → V, Finite (Set.extremePoints ℝ (toMatrixVec '' feasibleG2 G σ)) :=
    fun σ ↦ (finite_extremePoints_feasibleG2 G σ).to_subtype
  exact Finite.of_injective embed hinj

/-- Canonical `Fintype` structure on `RecSignal G`. -/
@[instance_reducible]
noncomputable def RecSignal.fintype {U V Θ : Type*} [Fintype U] [Finite V] [Finite Θ]
    (G : MatrixGame U V Θ) : Fintype (RecSignal G) :=
  let := finite_recSignal G
  Fintype.ofFinite (RecSignal G)

/-- Canonical `Fintype` instance on `RecSignal G`. -/
noncomputable instance instFintypeRecSignal {U V Θ : Type*} [Fintype U] [Finite V] [Finite Θ]
    (G : MatrixGame U V Θ) : Fintype (RecSignal G) :=
  RecSignal.fintype G

/-- Every recommendation signal `s : RecSignal G` carries a `feasibleG2 G s.resp` policy. -/
theorem RecSignal.mem_feasibleG2 {U V Θ : Type*} [Fintype U] {G : MatrixGame U V Θ}
    (s : RecSignal G) :
    s.policy ∈ feasibleG2 G s.resp := by
  obtain ⟨γ, hγ, hvec⟩ := extremePoints_subset s.isExtreme
  rwa [← toMatrixVec_injective hvec]

end PolytopeGeometry

/-! ### 2. Equilibrium Attainment and Information Rent (`J_{P,1}^\star ≤ J_{P,2}^\star`) -/

section AttainmentAndRent

private lemma bddBelow_iUnion_compact {ι E : Type*} [Finite ι] [TopologicalSpace E]
    (S : ι → Set E) (f : ι → E → ℝ) (hS : ∀ i, IsCompact (S i))
    (hf : ∀ i, Continuous (f i)) :
    BddBelow {c : ℝ | ∃ (i : ι) (γ : E), γ ∈ S i ∧ c = f i γ} := by
  have hcomp : IsCompact (⋃ i : ι, f i '' S i) := isCompact_iUnion fun i ↦ (hS i).image (hf i)
  have heq : {c : ℝ | ∃ (i : ι) (γ : E), γ ∈ S i ∧ c = f i γ} = ⋃ i : ι, f i '' S i := by
    ext c; simp [eq_comm]
  rw [heq]
  exact hcomp.bddBelow

private lemma exists_two_stage_min {ι E : Type*} [Finite ι] [TopologicalSpace E]
    (S : ι → Set E) (fP fA : ι → E → ℝ) (hS : ∀ i, IsCompact (S i))
    (hfP : ∀ i, Continuous (fP i)) (hfA : ∀ i, Continuous (fA i))
    (hne : ∃ i, (S i).Nonempty) :
    let cP := sInf {c : ℝ | ∃ (i : ι) (γ : E), γ ∈ S i ∧ c = fP i γ}
    let cA := sInf {a : ℝ | ∃ (i : ι) (γ : E), γ ∈ S i ∧ fP i γ = cP ∧ a = fA i γ}
    ∃ (i : ι) (γ : E), γ ∈ S i ∧ fP i γ = cP ∧ fA i γ = cA := by
  classical
  have := Fintype.ofFinite ι
  intro cP cA
  have hbddP := bddBelow_iUnion_compact S fP hS hfP
  let S_ne : Finset ι := Finset.univ.filter fun i ↦ (S i).Nonempty
  have hS_ne : S_ne.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hne
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hex_P : ∀ i ∈ S_ne, ∃ γ ∈ S i, ∀ γ' ∈ S i, fP i γ ≤ fP i γ' := fun i hi ↦ by
    obtain ⟨γ, hγ, hmin⟩ := (hS i).exists_isMinOn (Finset.mem_filter.mp hi).2 (hfP i).continuousOn
    exact ⟨γ, hγ, fun γ' hγ' ↦ hmin hγ'⟩
  let minP (i : ι) : ℝ := if hi : i ∈ S_ne then fP i (hex_P i hi).choose else 0
  obtain ⟨iP, hiP_mem, hiP_min⟩ := S_ne.exists_min_image minP hS_ne
  let γP := (hex_P iP hiP_mem).choose
  have hγP_mem : γP ∈ S iP := (hex_P iP hiP_mem).choose_spec.1
  have hcP_eq : minP iP = cP := by
    have hminP : minP iP = fP iP γP := dite_eq_left hiP_mem
    refine le_antisymm ?_ (hminP ▸ csInf_le hbddP ⟨iP, γP, hγP_mem, rfl⟩)
    refine le_csInf ⟨fP iP γP, iP, γP, hγP_mem, rfl⟩ ?_
    rintro _ ⟨i, γ, hγ, rfl⟩
    have hi_mem : i ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨γ, hγ⟩⟩
    calc minP iP ≤ minP i := hiP_min i hi_mem
      _ = fP i (hex_P i hi_mem).choose := dite_eq_left hi_mem
      _ ≤ fP i γ := (hex_P i hi_mem).choose_spec.2 γ hγ
  let face (i : ι) : Set E := S i ∩ {γ | fP i γ = cP}
  have hface_comp (i : ι) : IsCompact (face i) :=
    (hS i).inter_right (isClosed_eq (hfP i) continuous_const)
  have hbddA : BddBelow {a : ℝ | ∃ (i : ι) (γ : E), γ ∈ S i ∧ fP i γ = cP ∧ a = fA i γ} := by
    have heq : {a : ℝ | ∃ (i : ι) (γ : E), γ ∈ S i ∧ fP i γ = cP ∧ a = fA i γ} =
        {a : ℝ | ∃ (i : ι) (γ : E), γ ∈ face i ∧ a = fA i γ} := by
      ext a; simp [face, and_assoc]
    rw [heq]; exact bddBelow_iUnion_compact face fA hface_comp hfA
  let S_opt : Finset ι := Finset.univ.filter fun i ↦ (face i).Nonempty
  have hminP : minP iP = fP iP γP := dite_eq_left hiP_mem
  have hS_opt_ne : S_opt.Nonempty := ⟨iP, Finset.mem_filter.mpr ⟨Finset.mem_univ iP,
    ⟨γP, hγP_mem, hminP.symm.trans hcP_eq⟩⟩⟩
  have hex_A : ∀ i ∈ S_opt, ∃ γ ∈ face i, ∀ γ' ∈ face i, fA i γ ≤ fA i γ' := fun i hi ↦ by
    obtain ⟨γ, hγ, hmin⟩ := (hface_comp i).exists_isMinOn
      (Finset.mem_filter.mp hi).2 (hfA i).continuousOn
    exact ⟨γ, hγ, fun γ' hγ' ↦ hmin hγ'⟩
  let minA (i : ι) : ℝ := if hi : i ∈ S_opt then fA i (hex_A i hi).choose else 0
  obtain ⟨iA, hiA_mem, hiA_min⟩ := S_opt.exists_min_image minA hS_opt_ne
  let γA := (hex_A iA hiA_mem).choose
  have hγA_face : γA ∈ face iA := (hex_A iA hiA_mem).choose_spec.1
  have hminA : minA iA = fA iA γA := dite_eq_left hiA_mem
  refine ⟨iA, γA, hγA_face.1, hγA_face.2, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨fA iA γA, iA, γA, hγA_face.1, hγA_face.2, rfl⟩ ?_
    rintro _ ⟨i, γ, hγ, hP_eq, rfl⟩
    have hi_opt : i ∈ S_opt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨γ, hγ, hP_eq⟩⟩
    calc fA iA γA = minA iA := hminA.symm
      _ ≤ minA i := hiA_min i hi_opt
      _ = fA i (hex_A i hi_opt).choose := dite_eq_left hi_opt
      _ ≤ fA i γ := (hex_A i hi_opt).choose_spec.2 γ ⟨hγ, hP_eq⟩
  · exact csInf_le hbddA ⟨iA, γA, hγA_face.1, hγA_face.2, rfl⟩

private lemma continuous_policyCostP {U V Θ : Type*} [Fintype U] [Fintype Θ]
    (G : MatrixGame U V Θ) (x : Θ → ℝ) (σ : Θ → V) : Continuous (policyCostP G x σ) := by
  have heq : policyCostP G x σ =
      fun γ ↦ ∑ θ : Θ, x θ * expectedMatrixCost (G.costP θ) (γ (σ θ)) (σ θ) := by
    ext γ; exact policyCostP_apply G x σ γ
  rw [heq]; fun_prop

private lemma continuous_policyCostA {U V Θ : Type*} [Fintype U] [Fintype Θ]
    (G : MatrixGame U V Θ) (x : Θ → ℝ) (σ : Θ → V) : Continuous (policyCostA G x σ) := by
  have heq : policyCostA G x σ =
      fun γ ↦ ∑ θ : Θ, x θ * expectedMatrixCost (G.costA θ) (γ (σ θ)) (σ θ) := by
    ext γ; exact policyCostA_apply G x σ γ
  rw [heq]; fun_prop

/-- Lower bound on `optCostPG1State` from any `G₁`-feasible pair `(v, γ)`. -/
theorem optCostPG1State_le_expectedMatrixCost {U V Θ : Type*} [Fintype U] [Finite V]
    {G : MatrixGame U V Θ} {θ : Θ} {v : V} {γ : V → Convexity.StdSimplex ℝ U}
    (hγ : γ ∈ feasibleG1 G θ v) :
    optCostPG1State G θ ≤ expectedMatrixCost (G.costP θ) (γ v) v := by
  rw [optCostPG1State_def]
  exact csInf_le (bddBelow_iUnion_compact (feasibleG1 G θ)
    (fun l γ' ↦ expectedMatrixCost (G.costP θ) (γ' l) l) (isCompact_feasibleG1 G θ)
    (fun l ↦ continuous_policy_expectedMatrixCost (G.costP θ) l)) ⟨v, γ, hγ, rfl⟩

/-- Lower bound on `optCostPG2Fun` from any `G₂`-feasible pair `(σ, γ)`. -/
theorem optCostPG2Fun_le_policyCostP {U V Θ : Type*} [Fintype U] [Finite V] [Fintype Θ]
    {G : MatrixGame U V Θ} {x : Θ → ℝ} {σ : Θ → V} {γ : V → Convexity.StdSimplex ℝ U}
    (h : (σ, γ) ∈ bayesFeasibleG2 G) :
    optCostPG2Fun G x ≤ policyCostP G x σ γ := by
  rw [mem_bayesFeasibleG2_iff] at h
  rw [optCostPG2Fun_def]
  have hbdd := bddBelow_iUnion_compact (feasibleG2 G) (fun σ' γ' ↦ policyCostP G x σ' γ')
    (isCompact_feasibleG2 G) (continuous_policyCostP G x)
  have heq : {c : ℝ | ∃ (σ' : Θ → V) (γ' : V → Convexity.StdSimplex ℝ U),
      (σ', γ') ∈ bayesFeasibleG2 G ∧ c = policyCostP G x σ' γ'} =
      {c : ℝ | ∃ (σ' : Θ → V) (γ' : V → Convexity.StdSimplex ℝ U),
      γ' ∈ feasibleG2 G σ' ∧ c = policyCostP G x σ' γ'} := by
    ext c; simp [mem_bayesFeasibleG2_iff]
  rw [heq]; exact csInf_le hbdd ⟨σ, γ, h, rfl⟩

/-- Lower bound on `optCostAG2Fun` from any `G₂`-feasible Principal-optimal pair `(σ, γ)`. -/
theorem optCostAG2Fun_le_policyCostA {U V Θ : Type*} [Fintype U] [Finite V] [Fintype Θ]
    {G : MatrixGame U V Θ} {x : Θ → ℝ} {σ : Θ → V} {γ : V → Convexity.StdSimplex ℝ U}
    (h : (σ, γ) ∈ bayesFeasibleG2 G) (hopt : policyCostP G x σ γ = optCostPG2Fun G x) :
    optCostAG2Fun G x ≤ policyCostA G x σ γ := by
  rw [mem_bayesFeasibleG2_iff] at h
  rw [optCostAG2Fun_def]
  let face (σ' : Θ → V) : Set (V → Convexity.StdSimplex ℝ U) :=
    feasibleG2 G σ' ∩ {γ' | policyCostP G x σ' γ' = optCostPG2Fun G x}
  have hbdd := bddBelow_iUnion_compact face (fun σ' γ' ↦ policyCostA G x σ' γ')
    (fun σ' ↦ (isCompact_feasibleG2 G σ').inter_right
      (isClosed_eq (continuous_policyCostP G x σ') continuous_const))
    (continuous_policyCostA G x)
  have heq : {a : ℝ | ∃ (σ' : Θ → V) (γ' : V → Convexity.StdSimplex ℝ U),
      (σ', γ') ∈ bayesFeasibleG2 G ∧ policyCostP G x σ' γ' = optCostPG2Fun G x ∧
        a = policyCostA G x σ' γ'} =
      {a : ℝ | ∃ (σ' : Θ → V) (γ' : V → Convexity.StdSimplex ℝ U),
        γ' ∈ face σ' ∧ a = policyCostA G x σ' γ'} := by
    ext a; simp [face, mem_bayesFeasibleG2_iff, and_assoc]
  rw [heq]; exact csInf_le hbdd ⟨σ, γ, ⟨h, hopt⟩, rfl⟩

/-- Joint attainment of `optCostPG1State` and `optCostAG1State` in `G₁` at every state `θ`. -/
theorem exists_optCostPG1State_attained {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] (G : MatrixGame U V Θ) (θ : Θ) :
    ∃ (v : V) (γ : V → Convexity.StdSimplex ℝ U),
      γ ∈ feasibleG1 G θ v ∧
      expectedMatrixCost (G.costP θ) (γ v) v = optCostPG1State G θ ∧
      expectedMatrixCost (G.costA θ) (γ v) v = optCostAG1State G θ := by
  simpa [optCostPG1State_def, optCostAG1State_def] using exists_two_stage_min
    (feasibleG1 G θ) (fun v γ ↦ expectedMatrixCost (G.costP θ) (γ v) v)
    (fun v γ ↦ expectedMatrixCost (G.costA θ) (γ v) v) (isCompact_feasibleG1 G θ)
    (fun v ↦ continuous_policy_expectedMatrixCost (G.costP θ) v)
    (fun v ↦ continuous_policy_expectedMatrixCost (G.costA θ) v) (feasibleG1_nonempty G θ)

/-- Joint attainment of `optCostPG2Fun G x` and `optCostAG2Fun G x` in `G₂` at every belief
`x : Θ → ℝ`. -/
theorem exists_optCostPG2_attained {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) (x : Θ → ℝ) :
    ∃ (σ : Θ → V) (γ : V → Convexity.StdSimplex ℝ U),
      (σ, γ) ∈ bayesFeasibleG2 G ∧
      policyCostP G x σ γ = optCostPG2Fun G x ∧
      policyCostA G x σ γ = optCostAG2Fun G x := by
  classical
  obtain ⟨⟨σ₀, γ₀⟩, h₀⟩ := bayesFeasibleG2_nonempty G
  rw [mem_bayesFeasibleG2_iff] at h₀
  simpa [optCostPG2Fun_def, optCostAG2Fun_def, mem_bayesFeasibleG2_iff] using
    exists_two_stage_min (feasibleG2 G) (fun σ γ ↦ policyCostP G x σ γ)
      (fun σ γ ↦ policyCostA G x σ γ) (isCompact_feasibleG2 G)
      (continuous_policyCostP G x) (continuous_policyCostA G x) ⟨σ₀, γ₀, h₀⟩

private lemma isExtreme_linear_min_face {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) {A : Set E} {c : ℝ} (hc : ∀ y ∈ A, c ≤ L y) :
    IsExtreme ℝ A (A ∩ {y | L y = c}) := by
  refine ⟨Set.inter_subset_left, fun x₁ hx₁ x₂ hx₂ x hx hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have heq : a * L x₁ + b * L x₂ = c := by simpa [map_add, map_smul, smul_eq_mul] using hx.2
  have hdiff : a * (L x₁ - c) + b * (L x₂ - c) = 0 := by
    calc a * (L x₁ - c) + b * (L x₂ - c) = a * L x₁ + b * L x₂ - (a + b) * c := by ring
      _ = 0 := by rw [hab, one_mul, heq, sub_self]
  have hterm : a * (L x₁ - c) = 0 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 (hc x₁ hx₁)),
      mul_nonneg hb.le (sub_nonneg.2 (hc x₂ hx₂))]
  exact ⟨hx₁, sub_eq_zero.1 ((mul_eq_zero.1 hterm).resolve_left ha.ne')⟩

/-- Vertex attainment in `G₂`: at any belief `x : Θ → ℝ`, both `optCostPG2Fun G x` and
`optCostAG2Fun G x` are simultaneously achieved by an extreme-point recommendation signal
`s : RecSignal G`. -/
theorem exists_recSignal_optCostG2 {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) (x : Θ → ℝ) :
    ∃ s : RecSignal G,
      policyCostP G x s.resp s.policy = optCostPG2Fun G x ∧
      policyCostA G x s.resp s.policy = optCostAG2Fun G x := by
  obtain ⟨σ, γ₀, hγ₀, hP₀, hA₀⟩ := exists_optCostPG2_attained G x
  rw [mem_bayesFeasibleG2_iff] at hγ₀
  let P_σ : Set (V → U → ℝ) := toMatrixVec '' feasibleG2 G σ
  let LP : (V → U → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ θ : Θ, x θ * ∑ u : U, y (σ θ) u * G.costP θ u (σ θ)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm (x _),
          RingHom.id_apply] }
  let LA : (V → U → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ θ : Θ, x θ * ∑ u : U, y (σ θ) u * G.costA θ u (σ θ)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm (x _),
          RingHom.id_apply] }
  have hLP_eq (γ : V → Convexity.StdSimplex ℝ U) : LP (toMatrixVec γ) = policyCostP G x σ γ := by
    simp [LP, policyCostP_apply, expectedMatrixCost_apply, toMatrixVec_apply]
  have hLA_eq (γ : V → Convexity.StdSimplex ℝ U) : LA (toMatrixVec γ) = policyCostA G x σ γ := by
    simp [LA, policyCostA_apply, expectedMatrixCost_apply, toMatrixVec_apply]
  have hLP_ge : ∀ y ∈ P_σ, optCostPG2Fun G x ≤ LP y := by
    rintro _ ⟨γ, hγ, rfl⟩; rw [hLP_eq]
    exact optCostPG2Fun_le_policyCostP (mem_bayesFeasibleG2_iff.2 hγ)
  let F_P : Set (V → U → ℝ) := P_σ ∩ {y | LP y = optCostPG2Fun G x}
  have hLA_ge : ∀ y ∈ F_P, optCostAG2Fun G x ≤ LA y := by
    rintro _ ⟨⟨γ, hγ, rfl⟩, hLP⟩; rw [hLA_eq]
    exact optCostAG2Fun_le_policyCostA (mem_bayesFeasibleG2_iff.2 hγ) (by rwa [← hLP_eq])
  let F_A : Set (V → U → ℝ) := F_P ∩ {y | LA y = optCostAG2Fun G x}
  have hcontLP : Continuous LP := by
    change Continuous fun y : V → U → ℝ ↦ ∑ θ : Θ, x θ * ∑ u : U, y (σ θ) u * G.costP θ u (σ θ)
    fun_prop
  have hcontLA : Continuous LA := by
    change Continuous fun y : V → U → ℝ ↦ ∑ θ : Θ, x θ * ∑ u : U, y (σ θ) u * G.costA θ u (σ θ)
    fun_prop
  have hF_A_comp : IsCompact F_A :=
    ((isCompact_toMatrixVec_feasibleG2 G σ).inter_right
      (isClosed_eq hcontLP continuous_const)).inter_right (isClosed_eq hcontLA continuous_const)
  obtain ⟨y_ext, hy_ext⟩ := hF_A_comp.extremePoints_nonempty
    ⟨toMatrixVec γ₀, ⟨⟨γ₀, hγ₀, rfl⟩, by change LP (toMatrixVec γ₀) = _; rw [hLP_eq, hP₀]⟩,
      by change LA (toMatrixVec γ₀) = _; rw [hLA_eq, hA₀]⟩
  have hy_ext_P : y_ext ∈ P_σ.extremePoints ℝ :=
    ((isExtreme_linear_min_face LP hLP_ge).trans
      (isExtreme_linear_min_face LA hLA_ge)).extremePoints_subset_extremePoints hy_ext
  have hy_mem_FA : y_ext ∈ F_A := extremePoints_subset hy_ext
  obtain ⟨γ_ext, -, hvec⟩ := hy_mem_FA.1.1
  have hmem : toMatrixVec γ_ext ∈ P_σ.extremePoints ℝ := hvec ▸ hy_ext_P
  dsimp only [P_σ] at hmem
  refine ⟨⟨σ, γ_ext, hmem⟩, ?_, ?_⟩
  · have hP_mem : LP y_ext = optCostPG2Fun G x := hy_mem_FA.1.2
    rwa [← hvec, hLP_eq] at hP_mem
  · have hA_mem : LA y_ext = optCostAG2Fun G x := hy_mem_FA.2
    rwa [← hvec, hLA_eq] at hA_mem

/-- Information rent inequality (`arxivCDC.tex`, line 502):
`J_{P,1}^\star(μ₀) ≤ J_{P,2}^\star(μ₀)` for every prior `μ₀ : Convexity.StdSimplex ℝ Θ`. -/
theorem optCostPG1_le_optCostPG2 {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostPG1 G μ₀ ≤ optCostPG2 G μ₀ := by
  obtain ⟨σ, γ, hγ, hopt, -⟩ := exists_optCostPG2_attained G μ₀.weights
  rw [mem_bayesFeasibleG2_iff, mem_feasibleG2_iff] at hγ
  rw [optCostPG1_apply, optCostPG2_apply, ← hopt, policyCostP_apply]
  refine Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left ?_ (μ₀.weights_nonneg θ)
  exact optCostPG1State_le_expectedMatrixCost (mem_feasibleG1_iff.2 fun l ↦ hγ θ l)

end AttainmentAndRent

/-! ### 3. Concavity, Piecewise Affinity, and Blackwell–Jensen Bound for `J_{P,2}^\star` -/

section PrincipalValueStructure

/-- Representation of `optCostPG2Fun G x` as the finite infimum over `RecSignal G`. -/
theorem optCostPG2Fun_eq_iInf_recSignal {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) (x : Θ → ℝ) :
    optCostPG2Fun G x = ⨅ s : RecSignal G, policyCostP G x s.resp s.policy := by
  have : Nonempty (RecSignal G) := nonempty_recSignal G
  have : Finite (RecSignal G) := finite_recSignal G
  obtain ⟨s₀, hs₀, -⟩ := exists_recSignal_optCostG2 G x
  exact le_antisymm
    (le_ciInf fun s ↦ optCostPG2Fun_le_policyCostP (mem_bayesFeasibleG2_iff.2 s.mem_feasibleG2))
    ((ciInf_le (Finite.bddBelow_range _) s₀).trans_eq hs₀)

/-- Representation of `optCostPG2Fun G x` as `Finset.univ.inf'` over `RecSignal G`. -/
theorem optCostPG2Fun_eq_inf'_recSignal {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ)
    [Fintype (RecSignal G)] (x : Θ → ℝ) :
    optCostPG2Fun G x =
      Finset.univ.inf' (by have := nonempty_recSignal G; exact Finset.univ_nonempty)
        (fun s : RecSignal G ↦ policyCostP G x s.resp s.policy) := by
  have : Nonempty (RecSignal G) := nonempty_recSignal G
  have : Finite (RecSignal G) := finite_recSignal G
  rw [optCostPG2Fun_eq_iInf_recSignal]
  exact le_antisymm (Finset.le_inf' _ _ fun s _ ↦ ciInf_le (Finite.bddBelow_range _) s)
    (le_ciInf fun s ↦ Finset.inf'_le _ (Finset.mem_univ s))

/-- Any finite pointwise infimum of continuous affine functionals on `S` is piecewise affine on
`S` in the sense of `TauCeti.IsPiecewiseAffineOn`. -/
theorem isPiecewiseAffineOn_of_eq_iInf_continuousAffineMap {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite ι] [Nonempty ι]
    {S : Set E} {f : E → ℝ} (A : ι → (E →ᴬ[ℝ] ℝ))
    (hf : ∀ x ∈ S, f x = ⨅ i : ι, A i x) :
    TauCeti.IsPiecewiseAffineOn f S := by
  have := Fintype.ofFinite ι
  refine TauCeti.isPiecewiseAffineOn_of_finite
    (C := Finset.univ.infCell A) (A := fun i : Finset.univ ↦ A i.1)
    (fun i ↦ Finset.univ.isConvexPolyhedron_infCell A i)
    ((Set.subset_univ _).trans (Finset.univ.subset_iUnion_infCell Finset.univ_nonempty A))
    fun i x hx ↦ ?_
  rw [hf x hx.1]
  have hinf : (⨅ j : ι, A j x) = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ A j x) :=
    le_antisymm (Finset.le_inf' _ _ fun j _ ↦ ciInf_le (Finite.bddBelow_range _) j)
      (le_ciInf fun j ↦ Finset.inf'_le _ (Finset.mem_univ j))
  rw [hinf, Finset.univ.infAffine_eq_of_mem_infCell Finset.univ_nonempty A i hx.2]

/-- Lemma 1 (`\label{lem: cvx_obj}`, `arxivCDC.tex`, line 519):
`optCostPG2Fun G` is piecewise affine on `Θ → ℝ`. -/
theorem isPiecewiseAffine_optCostPG2Fun {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) :
    TauCeti.IsPiecewiseAffineOn (optCostPG2Fun G) Set.univ := by
  have : Nonempty (RecSignal G) := nonempty_recSignal G
  have : Finite (RecSignal G) := finite_recSignal G
  let L : RecSignal G → ((Θ → ℝ) →L[ℝ] ℝ) := fun s ↦
    { toLinearMap :=
        { toFun := fun x ↦ policyCostP G x s.resp s.policy
          map_add' := fun x y ↦ by
            simp only [policyCostP_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            simp only [policyCostP_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
              RingHom.id_apply] }
      cont := by
        have heq : (fun x : Θ → ℝ ↦ policyCostP G x s.resp s.policy) = fun x ↦
            ∑ θ : Θ, x θ * expectedMatrixCost (G.costP θ) (s.policy (s.resp θ)) (s.resp θ) :=
          funext fun x ↦ policyCostP_apply G x s.resp s.policy
        rw [heq]; fun_prop }
  refine isPiecewiseAffineOn_of_eq_iInf_continuousAffineMap
    (fun s : RecSignal G ↦ (L s).toContinuousAffineMap) fun x _ ↦ ?_
  rw [optCostPG2Fun_eq_iInf_recSignal]
  rfl

/-- `optCostPG2Fun G` is piecewise affine on the standard probability simplex. -/
theorem isPiecewiseAffine_optCostPG2Fun_simplex {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) :
    TauCeti.IsPiecewiseAffineOn (optCostPG2Fun G)
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
  (isPiecewiseAffine_optCostPG2Fun G).mono (Set.subset_univ _)

/-- Concavity of `optCostPG2Fun G` on `Θ → ℝ`. -/
theorem concaveOn_optCostPG2Fun {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) :
    ConcaveOn ℝ Set.univ (optCostPG2Fun G) := by
  have : Nonempty (RecSignal G) := nonempty_recSignal G
  have hfinite : Finite (RecSignal G) := finite_recSignal G
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  rw [optCostPG2Fun_eq_iInf_recSignal G (a • x + b • y)]
  refine le_ciInf fun s ↦ ?_
  have hlin : policyCostP G (a • x + b • y) s.resp s.policy =
      a * policyCostP G x s.resp s.policy + b * policyCostP G y s.resp s.policy := by
    simp only [policyCostP_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hlin]
  have hle (z : Θ → ℝ) : optCostPG2Fun G z ≤ policyCostP G z s.resp s.policy := by
    rw [optCostPG2Fun_eq_iInf_recSignal]; exact ciInf_le (Finite.bddBelow_range _) s
  exact add_le_add (mul_le_mul_of_nonneg_left (hle x) ha) (mul_le_mul_of_nonneg_left (hle y) hb)

/-- Concavity of `optCostPG2Fun G` on the standard probability simplex `Δ(Θ)`. -/
theorem concaveOn_optCostPG2Fun_simplex {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) :
    ConcaveOn ℝ (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ))
      (optCostPG2Fun G) :=
  (concaveOn_optCostPG2Fun G).subset (Set.subset_univ _)
    (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ Θ)

/-- Continuity of `optCostPG2Fun G` on `Θ → ℝ`. -/
@[fun_prop]
theorem continuous_optCostPG2Fun {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) :
    Continuous (optCostPG2Fun G) :=
  continuousOn_univ.mp (isPiecewiseAffine_optCostPG2Fun G).continuousOn

/-- Blackwell–Jensen benefit of information for the Principal (`arxivCDC.tex`, line 550):
under any finite-alphabet signaling mechanism `π`, expected `G₂` cost never exceeds `optCostPG2 G
μ₀`. -/
theorem expectedPosteriorVal_optCostPG2Fun_le {U V Θ S : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] [Fintype S] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) (π : Θ → Convexity.StdSimplex ℝ S) :
    GameTheory.expectedPosteriorVal μ₀ π (optCostPG2Fun G) ≤ optCostPG2 G μ₀ := by
  rw [optCostPG2_apply]
  exact GameTheory.expectedPosteriorVal_le_of_concaveOn (concaveOn_optCostPG2Fun_simplex G) μ₀ π

end PrincipalValueStructure

/-! ### 4. Lower Semicontinuity of `J_{A,2}^\star`, Lemma 2, and Action-Recommendation LP -/

section AgentPersuasion

/-- Lower semicontinuity of the Agent's optimistic equilibrium cost `optCostAG2Fun G` on `Θ → ℝ`.
-/
theorem lowerSemicontinuous_optCostAG2Fun {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) :
    LowerSemicontinuous (optCostAG2Fun G) := by
  have : Finite (RecSignal G) := finite_recSignal G
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  have hpre : (optCostAG2Fun G) ⁻¹' Set.Iic r = ⋃ s : RecSignal G, {x : Θ → ℝ |
      policyCostP G x s.resp s.policy ≤ optCostPG2Fun G x ∧
        policyCostA G x s.resp s.policy ≤ r} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hle
      obtain ⟨s, hsP, hsA⟩ := exists_recSignal_optCostG2 G x
      exact ⟨s, hsP.le, hsA.trans_le hle⟩
    · rintro ⟨s, hsP, hsA⟩
      have hs_eq : policyCostP G x s.resp s.policy = optCostPG2Fun G x :=
        le_antisymm hsP (optCostPG2Fun_le_policyCostP (mem_bayesFeasibleG2_iff.2 s.mem_feasibleG2))
      exact (optCostAG2Fun_le_policyCostA (mem_bayesFeasibleG2_iff.2 s.mem_feasibleG2) hs_eq).trans
        hsA
  rw [hpre]
  refine isClosed_iUnion_of_finite fun s ↦ ?_
  have hcontP : Continuous (fun x : Θ → ℝ ↦ policyCostP G x s.resp s.policy) := by
    simp_rw [policyCostP_apply]; fun_prop
  have hcontA : Continuous (fun x : Θ → ℝ ↦ policyCostA G x s.resp s.policy) := by
    simp_rw [policyCostA_apply]; fun_prop
  exact (isClosed_le hcontP (continuous_optCostPG2Fun G)).inter
    (isClosed_le hcontA continuous_const)

private lemma abs_expectedMatrixCost_le {U V : Type*} [Fintype U] (M : Matrix U V ℝ)
    (q : Convexity.StdSimplex ℝ U) (v : V) :
    |expectedMatrixCost M q v| ≤ ∑ u : U, |M u v| := by
  calc |expectedMatrixCost M q v|
    _ = |∑ u : U, q.weights u * M u v| := by rw [expectedMatrixCost_apply]
    _ ≤ ∑ u : U, q.weights u * |M u v| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun u _ ↦ by
          rw [abs_mul, abs_of_nonneg (q.weights_nonneg u)])
    _ ≤ ∑ u : U, |M u v| :=
        Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_left (abs_nonneg _) (q.weights_apply_le_one u)

/-- Upper boundedness of `optCostAG2Fun G` on the standard probability simplex. -/
theorem bddAbove_optCostAG2Fun_simplex {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) :
    BddAbove (optCostAG2Fun G '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦
      (μ.weights : Θ → ℝ)) := by
  have := Fintype.ofFinite V
  refine ⟨∑ θ : Θ, ∑ v : V, ∑ u : U, |G.costA θ u v|, ?_⟩
  rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
  obtain ⟨s, -, hsA⟩ := exists_recSignal_optCostG2 G μ.weights
  rw [← hsA, policyCostA_apply]
  refine Finset.sum_le_sum fun θ _ ↦ ?_
  have hsum_nn : 0 ≤ ∑ v : V, ∑ u : U, |G.costA θ u v| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ) ≤
      ∑ v : V, ∑ u : U, |G.costA θ u v| :=
    (le_abs_self _).trans ((abs_expectedMatrixCost_le _ _ _).trans
      (Finset.single_le_sum (f := fun v ↦ ∑ u : U, |G.costA θ u v|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (s.resp θ))))
  exact (mul_le_mul_of_nonneg_left h1 (μ.weights_nonneg θ)).trans
    ((mul_le_mul_of_nonneg_right (μ.weights_apply_le_one θ) hsum_nn).trans_eq (one_mul _))

/-- Lower boundedness of `optCostAG2Fun G` on the standard probability simplex. -/
theorem bddBelow_optCostAG2Fun_simplex {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) :
    BddBelow (optCostAG2Fun G '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦
      (μ.weights : Θ → ℝ)) :=
  ((lowerSemicontinuous_optCostAG2Fun G).lowerSemicontinuousOn _).bddBelow_of_isCompact
    (isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous)

/-- Lemma 2 (`\label{lem: g2_convexification}`, `arxivCDC.tex`, line 567):
`J_{A,3}^\star(μ₀)` equals the simplex biconjugate of `J_{A,2}^\star` at `μ₀`. -/
theorem optCostAG3_eq_simplexBiconjugate {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostAG3 G μ₀ = GameTheory.simplexBiconjugate (optCostAG2Fun G) μ₀.weights := by
  rw [optCostAG3_def]
  exact GameTheory.persuasionValue_eq_simplexBiconjugate (bddAbove_optCostAG2Fun_simplex G)
    ((lowerSemicontinuous_optCostAG2Fun G).lowerSemicontinuousOn _) μ₀

/-- Signal-cardinality attainment for `G₃`: an optimal persuasion kernel exists on
`Fin (Fintype.card Θ)`. -/
theorem exists_kernel_optCostAG3 {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ)
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    ∃ π : Θ → Convexity.StdSimplex ℝ (Fin (Fintype.card Θ)),
      GameTheory.expectedPosteriorVal μ₀ π (optCostAG2Fun G) = optCostAG3 G μ₀ := by
  rw [optCostAG3_eq_simplexBiconjugate]
  exact GameTheory.exists_kernel_card_eq_simplexBiconjugate (bddAbove_optCostAG2Fun_simplex G)
    ((lowerSemicontinuous_optCostAG2Fun G).lowerSemicontinuousOn _) μ₀

private lemma bddBelow_recLP_set {U V Θ : Type*} [Fintype U] [Finite V] [Fintype Θ]
    (G : MatrixGame U V Θ) [Fintype (RecSignal G)] (μ₀ : Convexity.StdSimplex ℝ Θ) :
    BddBelow {v : ℝ | ∃ π : Θ → Convexity.StdSimplex ℝ (RecSignal G),
      isRecLPFeasible G μ₀ π ∧ v = recLPObj G μ₀ π} := by
  have := Fintype.ofFinite V
  refine ⟨-(∑ θ : Θ, ∑ v : V, ∑ u : U, |G.costA θ u v|), ?_⟩
  rintro _ ⟨π, -, rfl⟩
  rw [recLPObj_apply]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun θ _ ↦ ?_
  let B : ℝ := ∑ v : V, ∑ u : U, |G.costA θ u v|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 (s : RecSignal G) :
      -B ≤ expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ) := by
    have ha : |expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ)| ≤ B :=
      (abs_expectedMatrixCost_le _ _ _).trans (Finset.single_le_sum
        (f := fun v ↦ ∑ u : U, |G.costA θ u v|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (s.resp θ)))
    linarith [neg_abs_le (expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ))]
  calc -B ≤ -(μ₀.weights θ * B) := by nlinarith [μ₀.weights_apply_le_one θ]
    _ = ∑ s : RecSignal G, (recProb π θ s * μ₀.weights θ) * (-B) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; simp [recProb_apply, (π θ).total_of_fintype]
    _ ≤ ∑ s : RecSignal G, recProb π θ s * μ₀.weights θ *
          expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h1 s)
          (by rw [recProb_apply]; exact mul_nonneg ((π θ).weights_nonneg s) (μ₀.weights_nonneg θ))

/-- Action-recommendation LP equivalence (`prog: g3_agent`, `arxivCDC.tex`, lines 587–602):
the Agent's optimal Bayesian persuasion cost `optCostAG3 G μ₀` equals the optimal value
`optCostAG3RecLP G μ₀` of the linear program over extreme-point signals `RecSignal G`. -/
theorem optCostAG3_eq_optCostAG3RecLP {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ)
    [Fintype (RecSignal G)] (μ₀ : Convexity.StdSimplex ℝ Θ) :
    optCostAG3 G μ₀ = optCostAG3RecLP G μ₀ := by
  classical
  have : Nonempty (RecSignal G) := nonempty_recSignal G
  obtain ⟨π, hπ⟩ := exists_kernel_optCostAG3 G μ₀
  let rec_k : Fin (Fintype.card Θ) → RecSignal G := fun k ↦
    (exists_recSignal_optCostG2 G (GameTheory.bayesUpdate μ₀ π k).weights).choose
  have hrecP (k : Fin (Fintype.card Θ)) :
      policyCostP G (GameTheory.bayesUpdate μ₀ π k).weights (rec_k k).resp (rec_k k).policy =
        optCostPG2Fun G (GameTheory.bayesUpdate μ₀ π k).weights :=
    (exists_recSignal_optCostG2 G (GameTheory.bayesUpdate μ₀ π k).weights).choose_spec.1
  have hrecA (k : Fin (Fintype.card Θ)) :
      policyCostA G (GameTheory.bayesUpdate μ₀ π k).weights (rec_k k).resp (rec_k k).policy =
        optCostAG2Fun G (GameTheory.bayesUpdate μ₀ π k).weights :=
    (exists_recSignal_optCostG2 G (GameTheory.bayesUpdate μ₀ π k).weights).choose_spec.2
  let π_rec0 : Θ → Convexity.StdSimplex ℝ (RecSignal G) := fun θ ↦
    GameTheory.simplexOfWeights
      (fun s : RecSignal G ↦ ∑ k : Fin (Fintype.card Θ), if rec_k k = s then (π θ).weights k else 0)
      (fun _ ↦ Finset.sum_nonneg fun k _ ↦ by split_ifs; exacts [(π θ).weights_nonneg k, le_rfl])
      (by rw [Finset.sum_comm]; simp [(π θ).total_of_fintype])
  have hgrp_gen (F : Θ → RecSignal G → ℝ) (s : RecSignal G) :
      ∑ θ : Θ, recProb π_rec0 θ s * μ₀.weights θ * F θ s =
        ∑ k : Fin (Fintype.card Θ), if rec_k k = s then
          (GameTheory.signalMarginal μ₀ π).weights k *
            ∑ θ : Θ, (GameTheory.bayesUpdate μ₀ π k).weights θ * F θ s else 0 := by
    have h1 (θ : Θ) : recProb π_rec0 θ s * μ₀.weights θ * F θ s =
        ∑ k : Fin (Fintype.card Θ), if rec_k k = s then
          (μ₀.weights θ * (π θ).weights k) * F θ s else 0 := by
      simp only [recProb_apply, π_rec0, GameTheory.simplexOfWeights_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [← mul_assoc, ← GameTheory.signalMarginal_mul_bayesUpdate μ₀ π k θ, mul_assoc]
    · simp
  have hfeas0 : isRecLPFeasible G μ₀ π_rec0 := by
    rw [isRecLPFeasible_def]; intro s s'
    have hs := hgrp_gen
      (fun θ t ↦ expectedMatrixCost (G.costP θ) (t.policy (t.resp θ)) (t.resp θ)) s
    have hs' := hgrp_gen
      (fun θ _ ↦ expectedMatrixCost (G.costP θ) (s'.policy (s'.resp θ)) (s'.resp θ)) s
    rw [hs, hs']
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · refine mul_le_mul_of_nonneg_left ?_ ((GameTheory.signalMarginal μ₀ π).weights_nonneg k)
      have hlhs : ∑ θ : Θ, (GameTheory.bayesUpdate μ₀ π k).weights θ *
          expectedMatrixCost (G.costP θ) (s.policy (s.resp θ)) (s.resp θ) =
          optCostPG2Fun G (GameTheory.bayesUpdate μ₀ π k).weights := by
        rw [← hk, ← policyCostP_apply, hrecP k]
      rw [hlhs, ← policyCostP_apply]
      exact optCostPG2Fun_le_policyCostP (mem_bayesFeasibleG2_iff.2 s'.mem_feasibleG2)
    · exact le_rfl
  have hobj0 : recLPObj G μ₀ π_rec0 = optCostAG3 G μ₀ := by
    rw [← hπ, GameTheory.expectedPosteriorVal_def, recLPObj_apply]
    have hs (s : RecSignal G) := hgrp_gen
      (fun θ t ↦ expectedMatrixCost (G.costA θ) (t.policy (t.resp θ)) (t.resp θ)) s
    rw [Finset.sum_congr rfl fun s _ ↦ hs s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum : ∑ s : RecSignal G, (if rec_k k = s then
          (GameTheory.signalMarginal μ₀ π).weights k *
            ∑ θ : Θ, (GameTheory.bayesUpdate μ₀ π k).weights θ *
              expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ) else 0) =
        (GameTheory.signalMarginal μ₀ π).weights k *
          policyCostA G (GameTheory.bayesUpdate μ₀ π k).weights (rec_k k).resp
            (rec_k k).policy := by
      simp [policyCostA_apply]
    rw [hsum, hrecA k]
  have hle_lp : optCostAG3RecLP G μ₀ ≤ optCostAG3 G μ₀ := by
    rw [optCostAG3RecLP_def, ← hobj0]
    exact csInf_le (bddBelow_recLP_set G μ₀) ⟨π_rec0, hfeas0, rfl⟩
  have hge_lp : optCostAG3 G μ₀ ≤ optCostAG3RecLP G μ₀ := by
    rw [optCostAG3RecLP_def]
    refine le_csInf ⟨recLPObj G μ₀ π_rec0, π_rec0, hfeas0, rfl⟩ ?_
    rintro _ ⟨π_rec, hfeas, rfl⟩
    rw [optCostAG3_eq_simplexBiconjugate]
    refine (GameTheory.simplexBiconjugate_le_expectedPosteriorVal
      (bddBelow_optCostAG2Fun_simplex G) μ₀ π_rec).trans ?_
    rw [GameTheory.expectedPosteriorVal_def, recLPObj_apply]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rcases ((GameTheory.signalMarginal μ₀ π_rec).weights_nonneg s).lt_or_eq with hpos | hzero
    · have hsideP (t : RecSignal G) :
          ∑ θ : Θ, recProb π_rec θ s * μ₀.weights θ *
              expectedMatrixCost (G.costP θ) (t.policy (t.resp θ)) (t.resp θ) =
            (GameTheory.signalMarginal μ₀ π_rec).weights s *
              policyCostP G (GameTheory.bayesUpdate μ₀ π_rec s).weights t.resp t.policy := by
        rw [policyCostP_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun θ _ ↦ by
          rw [← mul_assoc, GameTheory.signalMarginal_mul_bayesUpdate μ₀ π_rec s θ, recProb_apply,
            mul_comm ((π_rec θ).weights s)]
      have hP_opt : policyCostP G (GameTheory.bayesUpdate μ₀ π_rec s).weights s.resp s.policy =
          optCostPG2Fun G (GameTheory.bayesUpdate μ₀ π_rec s).weights := by
        refine le_antisymm ?_
          (optCostPG2Fun_le_policyCostP (mem_bayesFeasibleG2_iff.2 s.mem_feasibleG2))
        rw [optCostPG2Fun_eq_iInf_recSignal]
        refine le_ciInf fun s' ↦ ?_
        have hic := (isRecLPFeasible_def G μ₀ π_rec ▸ hfeas) s s'
        rw [hsideP s, hsideP s'] at hic
        exact le_of_mul_le_mul_left hic hpos
      have hrhs : ∑ θ : Θ, recProb π_rec θ s * μ₀.weights θ *
            expectedMatrixCost (G.costA θ) (s.policy (s.resp θ)) (s.resp θ) =
          (GameTheory.signalMarginal μ₀ π_rec).weights s *
            policyCostA G (GameTheory.bayesUpdate μ₀ π_rec s).weights s.resp s.policy := by
        rw [policyCostA_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun θ _ ↦ by
          rw [← mul_assoc, GameTheory.signalMarginal_mul_bayesUpdate μ₀ π_rec s θ, recProb_apply,
            mul_comm ((π_rec θ).weights s)]
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left
        (optCostAG2Fun_le_policyCostA (mem_bayesFeasibleG2_iff.2 s.mem_feasibleG2) hP_opt) hpos.le
    · rw [← hzero, zero_mul]
      have hzero_term (θ : Θ) : (π_rec θ).weights s * μ₀.weights θ = 0 := by
        have hprod := GameTheory.signalMarginal_mul_bayesUpdate μ₀ π_rec s θ
        rw [← hzero, zero_mul] at hprod; rw [mul_comm, ← hprod]
      simp only [recProb_apply, hzero_term, zero_mul, Finset.sum_const_zero, le_rfl]
  exact le_antisymm hge_lp hle_lp

end AgentPersuasion

/-! ### 5. `G₄` Costly Monitoring, Alonso–Câmara Identity, and Lemma 3 Repair -/

section CostlyMonitoring

/-- Sharp Alonso–Câmara likelihood-weighted entropy identity (repairing `arxivCDC.tex`,
line 759): for full-support priors `μ₀, μ₀'`, the expected reference-prior posterior entropy
under `μ₀'` equals the `μ₀`-expectation of `weightedRefEntropy μ₀ μ₀'`. -/
theorem expected_binaryEntropy_ref_eq_weighted {Θ S : Type*} [Fintype Θ] [Fintype S]
    {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ)
    (π : Θ → Convexity.StdSimplex ℝ S) :
    GameTheory.expectedPosteriorVal μ₀' π binaryEntropy =
      GameTheory.expectedPosteriorVal μ₀ π (weightedRefEntropy μ₀ μ₀') := by
  rw [GameTheory.expectedPosteriorVal_other_prior hpos₀ hpos' π binaryEntropy,
    GameTheory.expectedPosteriorVal_def, GameTheory.expectedPosteriorVal_def]
  simp only [weightedRefEntropy_def]

private lemma continuousOn_weightedRefEntropy {Θ : Type*} [Fintype Θ]
    {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ) :
    ContinuousOn (weightedRefEntropy μ₀ μ₀')
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) := by
  rw [show weightedRefEntropy μ₀ μ₀' = fun x ↦ GameTheory.priorRatioWeight μ₀ μ₀' x *
      binaryEntropy (fun θ ↦ x θ * (μ₀'.weights θ / μ₀.weights θ) /
        GameTheory.priorRatioWeight μ₀ μ₀' x) from funext (weightedRefEntropy_def μ₀ μ₀')]
  have hcw := GameTheory.continuous_priorRatioWeight μ₀ μ₀'
  refine hcw.continuousOn.mul (continuous_binaryEntropy.comp_continuousOn ?_)
  rw [continuousOn_pi]; intro θ
  exact ((continuous_apply θ).mul continuous_const).continuousOn.div hcw.continuousOn
    (fun _ ⟨μ, hm⟩ ↦ hm ▸ (GameTheory.priorRatioWeight_pos hpos₀ hpos' μ).ne')

/-- Sharp repaired Lemma 3 (`arxivCDC.tex`, line 763): for full-support priors `μ₀, μ₀'`,
`optCostPG4 G κ μ₀ μ₀'` equals the simplex biconjugate of
`optCostPG2Fun G - κ * weightedRefEntropy μ₀ μ₀'` at `μ₀`, shifted by
`κ * binaryEntropy μ₀'.weights`. -/
theorem optCostPG4_eq_simplexBiconjugate {U V Θ : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] [Fintype Θ] (G : MatrixGame U V Θ) (κ : ℝ)
    {μ₀ μ₀' : Convexity.StdSimplex ℝ Θ}
    (hpos₀ : ∀ θ, 0 < μ₀.weights θ) (hpos' : ∀ θ, 0 < μ₀'.weights θ) :
    optCostPG4 G κ μ₀ μ₀' =
      GameTheory.simplexBiconjugate
          (fun x ↦ optCostPG2Fun G x - κ * weightedRefEntropy μ₀ μ₀' x) μ₀.weights +
        κ * binaryEntropy μ₀'.weights := by
  have : Nonempty Θ := μ₀.nonempty
  let φ : (Θ → ℝ) → ℝ := fun x ↦ optCostPG2Fun G x - κ * weightedRefEntropy μ₀ μ₀' x
  let Δ : Set (Θ → ℝ) := Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)
  have hcont_φ : ContinuousOn φ Δ :=
    (continuous_optCostPG2Fun G).continuousOn.sub
      (continuousOn_const.mul (continuousOn_weightedRefEntropy hpos₀ hpos'))
  have hΔ_comp : IsCompact Δ :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous
  have hbddA : BddAbove (φ '' Δ) := (hΔ_comp.image_of_continuousOn hcont_φ).bddAbove
  have hbddB : BddBelow (φ '' Δ) := (hΔ_comp.image_of_continuousOn hcont_φ).bddBelow
  let c : ℝ := κ * binaryEntropy μ₀'.weights
  have hval_eq (n : ℕ) (π : Θ → Convexity.StdSimplex ℝ (Fin n)) :
      GameTheory.expectedPosteriorVal μ₀ π (optCostPG2Fun G) + κ * channelCost μ₀' π =
        GameTheory.expectedPosteriorVal μ₀ π φ + c := by
    rw [channelCost_def, expected_binaryEntropy_ref_eq_weighted hpos₀ hpos' π]
    have hsub : GameTheory.expectedPosteriorVal μ₀ π φ =
        GameTheory.expectedPosteriorVal μ₀ π (optCostPG2Fun G) -
          κ * GameTheory.expectedPosteriorVal μ₀ π (weightedRefEntropy μ₀ μ₀') := by
      dsimp only [φ]; rw [GameTheory.expectedPosteriorVal_sub, GameTheory.expectedPosteriorVal_smul]
    dsimp only [c]; linarith
  let T : Set ℝ := {v : ℝ | ∃ (n : ℕ) (_ : NeZero n) (π : Θ → Convexity.StdSimplex ℝ (Fin n)),
    v = GameTheory.expectedPosteriorVal μ₀ π φ}
  have hT_eq : sInf T = GameTheory.simplexBiconjugate φ μ₀.weights :=
    GameTheory.persuasionValue_eq_simplexBiconjugate hbddA hcont_φ.lowerSemicontinuousOn μ₀
  have hT_ne : T.Nonempty := ⟨_, 1, inferInstance, GameTheory.uninformativeKernel 0, rfl⟩
  have hT_bdd : BddBelow T := ⟨GameTheory.simplexBiconjugate φ μ₀.weights,
    fun _ ⟨n, _, π, h⟩ ↦ h ▸ GameTheory.simplexBiconjugate_le_expectedPosteriorVal hbddB μ₀ π⟩
  have hset_eq : {v : ℝ | ∃ (n : ℕ) (_ : NeZero n) (π : Θ → Convexity.StdSimplex ℝ (Fin n)),
      v = GameTheory.expectedPosteriorVal μ₀ π (optCostPG2Fun G) + κ * channelCost μ₀' π} =
      (fun v ↦ v + c) '' T := by
    ext w
    exact ⟨fun ⟨n, hn, π, hw⟩ ↦ ⟨_, ⟨n, hn, π, rfl⟩, hw ▸ (hval_eq n π).symm⟩,
      fun ⟨_, ⟨n, hn, π, rfl⟩, hw⟩ ↦ ⟨n, hn, π, hw ▸ (hval_eq n π).symm⟩⟩
  rw [optCostPG4_def, hset_eq, ← hT_eq]
  refine le_antisymm ?_ (le_csInf (hT_ne.image _) fun _ ⟨v, hv, h⟩ ↦
    h ▸ add_le_add (csInf_le hT_bdd hv) le_rfl)
  rw [← sub_le_iff_le_add]
  refine le_csInf hT_ne fun v hv ↦ ?_
  rw [sub_le_iff_le_add]
  obtain ⟨b, hb⟩ := hT_bdd
  exact csInf_le ⟨b + c, fun _ ⟨u, hu, hu'⟩ ↦ hu' ▸ add_le_add (hb hu) le_rfl⟩ ⟨v, hv, rfl⟩

/-- Specialization of `optCostPG4_eq_simplexBiconjugate` to `Θ = Fin 2` and the uniform
reference prior `refPriorUniform (Fin 2)` (with `binaryEntropy = 1`). -/
theorem optCostPG4_fin_two_uniform_eq_simplexBiconjugate {U V : Type*} [Fintype U] [Nonempty U]
    [Finite V] [Nonempty V] (G : MatrixGame U V (Fin 2)) (κ : ℝ)
    {μ₀ : Convexity.StdSimplex ℝ (Fin 2)} (hpos₀ : ∀ θ, 0 < μ₀.weights θ) :
    optCostPG4 G κ μ₀ (refPriorUniform (Fin 2)) =
      GameTheory.simplexBiconjugate
          (fun x ↦ optCostPG2Fun G x - κ * weightedRefEntropy μ₀ (refPriorUniform (Fin 2)) x)
          μ₀.weights +
        κ := by
  have hpos' : ∀ θ : Fin 2, 0 < (refPriorUniform (Fin 2)).weights θ := fun θ ↦ by simp
  rw [optCostPG4_eq_simplexBiconjugate G κ hpos₀ hpos',
    binaryEntropy_refPriorUniform_fin_two, mul_one]

private noncomputable def counterPrior : Convexity.StdSimplex ℝ (Fin 2) :=
  GameTheory.simplexOfWeights ![3 / 4, 1 / 4]
    (fun θ ↦ by fin_cases θ <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)

private lemma fin2_reweight_eq {μ₀ μ₀' : Convexity.StdSimplex ℝ (Fin 2)}
    {x y : Fin 2 → ℝ} (w : ℝ) (hw : GameTheory.priorRatioWeight μ₀ μ₀' x = w)
    (h0 : x 0 * (μ₀'.weights 0 / μ₀.weights 0) / w = y 0)
    (h1 : x 1 * (μ₀'.weights 1 / μ₀.weights 1) / w = y 1) :
    (fun θ : Fin 2 ↦ x θ * (μ₀'.weights θ / μ₀.weights θ) /
      GameTheory.priorRatioWeight μ₀ μ₀' x) = y := by
  rw [hw]; ext θ; fin_cases θ <;> [exact h0; exact h1]

/-- Counterexample refuting the unweighted reference-prior entropy identity (`arxivCDC.tex`,
line 759): with `μ₀ = (3/4, 1/4)`, `μ₀' = refPriorUniform (Fin 2)`, and `π 0 = (1/2, 1/2)`,
`π 1 = (0, 1)`, the two sides disagree (`(3/4) * H(1/3, 2/3) ≠ (5/8) * H(1/3, 2/3)`). -/
theorem counterexample_unweighted_ref_entropy_eq :
    ∃ (μ₀ : Convexity.StdSimplex ℝ (Fin 2)) (π : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)),
      (∀ θ, 0 < μ₀.weights θ) ∧
      (∀ θ, 0 < (refPriorUniform (Fin 2)).weights θ) ∧
      GameTheory.expectedPosteriorVal (refPriorUniform (Fin 2)) π binaryEntropy ≠
        GameTheory.expectedPosteriorVal μ₀ π
          (unweightedRefEntropy μ₀ (refPriorUniform (Fin 2))) := by
  let μ₀ := counterPrior
  let π : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) := fun θ ↦
    if θ = 0 then
      GameTheory.simplexOfWeights ![1 / 2, 1 / 2]
        (fun s ↦ by fin_cases s <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    else
      GameTheory.simplexOfWeights ![0, 1]
        (fun s ↦ by fin_cases s <;> norm_num) (by simp [Fin.sum_univ_two])
  have hpos₀ : ∀ θ : Fin 2, 0 < μ₀.weights θ := fun θ ↦ by
    fin_cases θ <;> simp [μ₀, counterPrior]
  have hpos' : ∀ θ : Fin 2, 0 < (refPriorUniform (Fin 2)).weights θ := fun θ ↦ by simp
  refine ⟨μ₀, π, hpos₀, hpos', ?_⟩
  let μ₀' := refPriorUniform (Fin 2)
  have hm'_0 : (GameTheory.signalMarginal μ₀' π).weights 0 = 1 / 4 := by
    simp [GameTheory.signalMarginal_apply, Fin.sum_univ_two, μ₀', π]; norm_num
  have hm'_1 : (GameTheory.signalMarginal μ₀' π).weights 1 = 3 / 4 := by
    simp [GameTheory.signalMarginal_apply, Fin.sum_univ_two, μ₀', π]; norm_num
  have hm_0 : (GameTheory.signalMarginal μ₀ π).weights 0 = 3 / 8 := by
    simp [GameTheory.signalMarginal_apply, Fin.sum_univ_two, μ₀, counterPrior, π]; norm_num
  have hm_1 : (GameTheory.signalMarginal μ₀ π).weights 1 = 5 / 8 := by
    simp [GameTheory.signalMarginal_apply, Fin.sum_univ_two, μ₀, counterPrior, π]; norm_num
  have hb'_0 : ((GameTheory.bayesUpdate μ₀' π 0).weights : Fin 2 → ℝ) = ![1, 0] := by
    ext θ; rw [GameTheory.bayesUpdate_apply_of_pos μ₀' π (by linarith [hm'_0])]
    fin_cases θ <;> simp [μ₀', π]
  have hb'_1 : ((GameTheory.bayesUpdate μ₀' π 1).weights : Fin 2 → ℝ) = ![1 / 3, 2 / 3] := by
    ext θ; rw [GameTheory.bayesUpdate_apply_of_pos μ₀' π (by linarith [hm'_1])]
    fin_cases θ <;> simp [μ₀', π] <;> norm_num
  have hb_0 : ((GameTheory.bayesUpdate μ₀ π 0).weights : Fin 2 → ℝ) = ![1, 0] := by
    ext θ; rw [GameTheory.bayesUpdate_apply_of_pos μ₀ π (by linarith [hm_0])]
    fin_cases θ <;> simp [μ₀, counterPrior, π]
  have hb_1 : ((GameTheory.bayesUpdate μ₀ π 1).weights : Fin 2 → ℝ) = ![3 / 5, 2 / 5] := by
    ext θ; rw [GameTheory.bayesUpdate_apply_of_pos μ₀ π (by linarith [hm_1])]
    fin_cases θ <;> simp [μ₀, counterPrior, π] <;> norm_num
  have hμ0_0 : μ₀.weights 0 = 3 / 4 := by simp [μ₀, counterPrior]
  have hμ0_1 : μ₀.weights 1 = 1 / 4 := by simp [μ₀, counterPrior]
  have hμ'_0 : μ₀'.weights 0 = 1 / 2 := by simp [μ₀']
  have hμ'_1 : μ₀'.weights 1 = 1 / 2 := by simp [μ₀']
  have hrew_0 : (fun θ : Fin 2 ↦ (GameTheory.bayesUpdate μ₀ π 0).weights θ *
      (μ₀'.weights θ / μ₀.weights θ) /
      GameTheory.priorRatioWeight μ₀ μ₀' (GameTheory.bayesUpdate μ₀ π 0).weights) = ![1, 0] := by
    refine fin2_reweight_eq (2 / 3) ?_ ?_ ?_
    · rw [GameTheory.priorRatioWeight_def, Fin.sum_univ_two, congrFun hb_0 0, congrFun hb_0 1,
        hμ'_0, hμ'_1, hμ0_0, hμ0_1]; norm_num
    · rw [congrFun hb_0 0, hμ'_0, hμ0_0]; norm_num
    · rw [congrFun hb_0 1, hμ'_1, hμ0_1]; norm_num
  have hrew_1 : (fun θ : Fin 2 ↦ (GameTheory.bayesUpdate μ₀ π 1).weights θ *
      (μ₀'.weights θ / μ₀.weights θ) /
      GameTheory.priorRatioWeight μ₀ μ₀' (GameTheory.bayesUpdate μ₀ π 1).weights) =
      ![1 / 3, 2 / 3] := by
    refine fin2_reweight_eq (6 / 5) ?_ ?_ ?_
    · rw [GameTheory.priorRatioWeight_def, Fin.sum_univ_two, congrFun hb_1 0, congrFun hb_1 1,
        hμ'_0, hμ'_1, hμ0_0, hμ0_1]; norm_num
    · rw [congrFun hb_1 0, hμ'_0, hμ0_0]; norm_num
    · rw [congrFun hb_1 1, hμ'_1, hμ0_1]; norm_num
  have hH_zero : binaryEntropy (![1, 0] : Fin 2 → ℝ) = 0 := by
    simp [binaryEntropy_apply, Fin.sum_univ_two, Real.negMulLog]
  have hH_pos : 0 < binaryEntropy (![1 / 3, 2 / 3] : Fin 2 → ℝ) := by
    rw [binaryEntropy_apply, Fin.sum_univ_two]
    have hl1 : Real.log (1 / 3) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hl2 : Real.log (2 / 3) < 0 := Real.log_neg (by norm_num) (by norm_num)
    refine div_pos (add_pos ?_ ?_) (Real.log_pos one_lt_two)
    · simp only [Matrix.cons_val_zero, Real.negMulLog]
      exact mul_pos_of_neg_of_neg (by norm_num) hl1
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.negMulLog]
      exact mul_pos_of_neg_of_neg (by norm_num) hl2
  have hlhs : GameTheory.expectedPosteriorVal μ₀' π binaryEntropy =
      3 / 4 * binaryEntropy (![1 / 3, 2 / 3] : Fin 2 → ℝ) := by
    rw [GameTheory.expectedPosteriorVal_def, Fin.sum_univ_two, hm'_0, hm'_1, hb'_0, hb'_1,
      hH_zero, mul_zero, zero_add]
  have hrhs : GameTheory.expectedPosteriorVal μ₀ π (unweightedRefEntropy μ₀ μ₀') =
      5 / 8 * binaryEntropy (![1 / 3, 2 / 3] : Fin 2 → ℝ) := by
    rw [GameTheory.expectedPosteriorVal_def, Fin.sum_univ_two, hm_0, hm_1,
      unweightedRefEntropy_def, unweightedRefEntropy_def, hrew_0, hrew_1, hH_zero, mul_zero,
      zero_add]
  rw [hlhs, hrhs]; linarith

private lemma negMulLog_le_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) : Real.negMulLog a ≤ 1 := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp [Real.negMulLog]
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    rw [Real.negMulLog]; linarith

private lemma mul_log_le_mul_log_add_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log b ≤ a * Real.log a + b - a := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog ha
    rw [Real.log_div hb.ne' ha_pos.ne', mul_sub, mul_sub, mul_one,
      mul_div_cancel₀ _ ha_pos.ne'] at hmul
    linarith

private lemma negMulLog_pair_bound {p r : ℝ} (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Ioo 0 1) :
    p * Real.log r + (1 - p) * Real.log (1 - r) ≤
      -(Real.negMulLog p + Real.negMulLog (1 - p)) := by
  have h1 := mul_log_le_mul_log_add_sub hp.1 hr.1
  have h2 := mul_log_le_mul_log_add_sub (sub_nonneg.mpr hp.2) (sub_pos.mpr hr.2)
  rw [Real.negMulLog, Real.negMulLog]; linarith

/-- Counterexample refuting the unweighted Lemma 3 (`arxivCDC.tex`, line 763):
with a 2-state 2x1 game `costP 0 = (4; 0)`, `costP 1 = (0; 4)`, `costA = 0`, `μ₀ = (3/4, 1/4)`,
`μ₀' = refPriorUniform (Fin 2)`, and `κ = 1`, the unweighted biconjugate value plus `1` is
strictly less than `2/3 < log(8/5)/log 2 ≤ optCostPG4 G 1 μ₀ μ₀'`. -/
theorem counterexample_unweighted_lemma3 :
    ∃ (G : MatrixGame (Fin 2) (Fin 1) (Fin 2)) (μ₀ : Convexity.StdSimplex ℝ (Fin 2)),
      (∀ θ, 0 < μ₀.weights θ) ∧
      (∀ θ, 0 < (refPriorUniform (Fin 2)).weights θ) ∧
      GameTheory.simplexBiconjugate
          (fun x ↦ optCostPG2Fun G x -
            1 * unweightedRefEntropy μ₀ (refPriorUniform (Fin 2)) x) μ₀.weights + 1 <
        optCostPG4 G 1 μ₀ (refPriorUniform (Fin 2)) := by
  let G : MatrixGame (Fin 2) (Fin 1) (Fin 2) :=
    { costP := fun θ ↦ Matrix.of fun u _ ↦ if θ = u then (4 : ℝ) else 0
      costA := fun _ ↦ 0 }
  let μ₀ := counterPrior
  let μ₀' := refPriorUniform (Fin 2)
  have hpos₀ : ∀ θ : Fin 2, 0 < μ₀.weights θ := fun θ ↦ by
    fin_cases θ <;> simp [μ₀, counterPrior]
  have hpos' : ∀ θ : Fin 2, 0 < μ₀'.weights θ := fun θ ↦ by simp [μ₀']
  refine ⟨G, μ₀, hpos₀, hpos', ?_⟩
  have hoptP (x : Fin 2 → ℝ) : optCostPG2Fun G x = 4 * min (x 0) (x 1) := by
    have hfeas (u₀ : Fin 2) :
        (fun _ : Fin 2 ↦ (0 : Fin 1), fun _ : Fin 1 ↦ Convexity.StdSimplex.single u₀) ∈
          bayesFeasibleG2 G := by
      rw [mem_bayesFeasibleG2_iff, mem_feasibleG2_iff]; intro θ l; simp [G]
    have h0 : optCostPG2Fun G x ≤ 4 * x 0 := by
      refine (optCostPG2Fun_le_policyCostP (hfeas 0)).trans_eq ?_
      simp [policyCostP_apply, expectedMatrixCost_apply, G, Fin.sum_univ_two]; ring
    have h1 : optCostPG2Fun G x ≤ 4 * x 1 := by
      refine (optCostPG2Fun_le_policyCostP (hfeas 1)).trans_eq ?_
      simp [policyCostP_apply, expectedMatrixCost_apply, G, Fin.sum_univ_two]; ring
    refine le_antisymm (by rw [mul_min_of_nonneg _ _ (by norm_num)]; exact le_min h0 h1) ?_
    rw [optCostPG2Fun_def]
    refine le_csInf ⟨4 * x 0, _, _, hfeas 0, by
      simp [policyCostP_apply, expectedMatrixCost_apply, G, Fin.sum_univ_two]; ring⟩ ?_
    rintro _ ⟨σ, γ, -, rfl⟩
    have hσ : σ = fun _ ↦ 0 := funext fun θ ↦ Subsingleton.elim _ _
    rw [hσ, policyCostP_apply, Fin.sum_univ_two]
    have hc0 : (if (0 : Fin 2) = 1 then (4 : ℝ) else 0) = 0 := ite_eq_right_iff.2 (by decide)
    have hc1 : (if (1 : Fin 2) = 0 then (4 : ℝ) else 0) = 0 := ite_eq_right_iff.2 (by decide)
    simp only [expectedMatrixCost_apply, G, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
      hc0, hc1, mul_zero, add_zero, zero_add]
    have hsum : (γ 0).weights 0 + (γ 0).weights 1 = 1 := by simp
    rw [show 4 * min (x 0) (x 1) =
      ((γ 0).weights 0 + (γ 0).weights 1) * (4 * min (x 0) (x 1)) by rw [hsum, one_mul]]
    nlinarith [(γ 0).weights_nonneg 0, (γ 0).weights_nonneg 1,
      min_le_left (x 0) (x 1), min_le_right (x 0) (x 1)]
  let φ_unw : (Fin 2 → ℝ) → ℝ := fun x ↦ optCostPG2Fun G x - 1 * unweightedRefEntropy μ₀ μ₀' x
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbddB : BddBelow (φ_unw '' Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦
      (μ.weights : Fin 2 → ℝ)) := by
    refine ⟨-(2 / Real.log 2), ?_⟩
    rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
    have hopt_nn : 0 ≤ optCostPG2Fun G μ.weights := by
      rw [hoptP]
      exact mul_nonneg (by norm_num) (le_min (μ.weights_nonneg 0) (μ.weights_nonneg 1))
    have hpr_pos := GameTheory.priorRatioWeight_pos hpos₀ hpos' μ
    have hent_le : unweightedRefEntropy μ₀ μ₀' μ.weights ≤ 2 / Real.log 2 := by
      rw [unweightedRefEntropy_def, binaryEntropy_apply, Fin.sum_univ_two]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      have hn (θ : Fin 2) : 0 ≤ μ.weights θ * (μ₀'.weights θ / μ₀.weights θ) /
          GameTheory.priorRatioWeight μ₀ μ₀' μ.weights :=
        div_nonneg (mul_nonneg (μ.weights_nonneg θ) (div_nonneg (hpos' θ).le (hpos₀ θ).le))
          hpr_pos.le
      linarith [negMulLog_le_one_of_nonneg (hn 0), negMulLog_le_one_of_nonneg (hn 1)]
    dsimp only [φ_unw]; linarith
  let α : Convexity.StdSimplex ℝ (Fin 2) :=
    GameTheory.simplexOfWeights ![1 / 6, 5 / 6]
      (fun s ↦ by fin_cases s <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
  let ν : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) := fun s ↦
    if s = 0 then GameTheory.simplexOfWeights ![0, 1]
      (fun θ ↦ by fin_cases θ <;> norm_num) (by simp [Fin.sum_univ_two])
    else GameTheory.simplexOfWeights ![9 / 10, 1 / 10]
      (fun θ ↦ by fin_cases θ <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
  have hbp : GameTheory.IsBayesPlausible μ₀ α ν := by
    rw [GameTheory.isBayesPlausible_iff]; intro θ
    fin_cases θ <;> simp [Fin.sum_univ_two, α, ν, μ₀, counterPrior]; all_goals norm_num
  have hbi_le : GameTheory.simplexBiconjugate φ_unw μ₀.weights ≤
      ∑ s : Fin 2, α.weights s * φ_unw (ν s).weights := by
    have h := GameTheory.simplexBiconjugate_le_expectedPosteriorVal hbddB μ₀
      (GameTheory.splittingKernel μ₀ α ν hbp)
    rwa [GameTheory.expectedPosteriorVal_splittingKernel] at h
  have hμ0_0 : μ₀.weights 0 = 3 / 4 := by simp [μ₀, counterPrior]
  have hμ0_1 : μ₀.weights 1 = 1 / 4 := by simp [μ₀, counterPrior]
  have hμ'_0 : μ₀'.weights 0 = 1 / 2 := by simp [μ₀']
  have hμ'_1 : μ₀'.weights 1 = 1 / 2 := by simp [μ₀']
  have hφ_0 : φ_unw (ν 0).weights = 0 := by
    have hν0 : ((ν 0).weights : Fin 2 → ℝ) = ![0, 1] := by ext θ; fin_cases θ <;> simp [ν]
    have hrew0 : (fun θ : Fin 2 ↦ (ν 0).weights θ * (μ₀'.weights θ / μ₀.weights θ) /
        GameTheory.priorRatioWeight μ₀ μ₀' (ν 0).weights) = ![0, 1] := by
      refine fin2_reweight_eq 2 ?_ ?_ ?_
      · rw [GameTheory.priorRatioWeight_def, Fin.sum_univ_two, congrFun hν0 0, congrFun hν0 1,
          hμ'_0, hμ'_1, hμ0_0, hμ0_1]; norm_num
      · rw [congrFun hν0 0, hμ'_0, hμ0_0]; norm_num
      · rw [congrFun hν0 1, hμ'_1, hμ0_1]; norm_num
    dsimp only [φ_unw]; rw [hoptP, unweightedRefEntropy_def, hrew0, hν0]
    simp [binaryEntropy_apply, Fin.sum_univ_two, Real.negMulLog]
  have hφ_1 : φ_unw (ν 1).weights = 4 / 10 - binaryEntropy (![3 / 4, 1 / 4] : Fin 2 → ℝ) := by
    have hν1 : ((ν 1).weights : Fin 2 → ℝ) = ![9 / 10, 1 / 10] := by
      ext θ; fin_cases θ <;> simp [ν]
    have hrew1 : (fun θ : Fin 2 ↦ (ν 1).weights θ * (μ₀'.weights θ / μ₀.weights θ) /
        GameTheory.priorRatioWeight μ₀ μ₀' (ν 1).weights) = ![3 / 4, 1 / 4] := by
      refine fin2_reweight_eq (4 / 5) ?_ ?_ ?_
      · rw [GameTheory.priorRatioWeight_def, Fin.sum_univ_two, congrFun hν1 0, congrFun hν1 1,
          hμ'_0, hμ'_1, hμ0_0, hμ0_1]; norm_num
      · rw [congrFun hν1 0, hμ'_0, hμ0_0]; norm_num
      · rw [congrFun hν1 1, hμ'_1, hμ0_1]; norm_num
    dsimp only [φ_unw]; rw [hoptP, unweightedRefEntropy_def, hrew1, hν1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [min_eq_right (by norm_num : (1 / 10 : ℝ) ≤ 9 / 10)]; ring
  have hH_gt : (4 / 5 : ℝ) < binaryEntropy (![3 / 4, 1 / 4] : Fin 2 → ℝ) := by
    have hlog_lt : 5 * Real.log 3 < 8 * Real.log 2 := by
      have h := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8)
      rwa [Real.log_pow, Real.log_pow] at h
    have hval : binaryEntropy (![3 / 4, 1 / 4] : Fin 2 → ℝ) =
        (2 * Real.log 2 - (3 / 4) * Real.log 3) / Real.log 2 := by
      rw [binaryEntropy_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.negMulLog]
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [hval, lt_div_iff₀ hlog2]; linarith
  have hunw_lt : GameTheory.simplexBiconjugate φ_unw μ₀.weights + 1 < 2 / 3 := by
    have hsum : ∑ s : Fin 2, α.weights s * φ_unw (ν s).weights =
        5 / 6 * (4 / 10 - binaryEntropy (![3 / 4, 1 / 4] : Fin 2 → ℝ)) := by
      rw [Fin.sum_univ_two, hφ_0, hφ_1]; simp [α]
    linarith
  have hptwise (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
      Real.log (8 / 5) / Real.log 2 ≤ min (6 * q) (2 * (1 - q)) +
        (1 - (Real.negMulLog q + Real.negMulLog (1 - q)) / Real.log 2) := by
    have hlog5_eq : Real.log (8 / 5) = 3 * Real.log 2 - Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow]; push_cast; ring
    have hkl_r := negMulLog_pair_bound (r := 4 / 5) hq ⟨by norm_num, by norm_num⟩
    rw [show (1 - (4 / 5 : ℝ)) = (5 : ℝ)⁻¹ by norm_num, Real.log_inv,
      Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow] at hkl_r
    push_cast at hkl_r; ring_nf at hkl_r
    have hright : Real.log (8 / 5) / Real.log 2 ≤ 2 * (1 - q) +
        (1 - (Real.negMulLog q + Real.negMulLog (1 - q)) / Real.log 2) := by
      rw [hlog5_eq, div_le_iff₀ hlog2]
      have heq : (2 * (1 - q) + (1 - (Real.negMulLog q + Real.negMulLog (1 - q)) / Real.log 2)) *
          Real.log 2 = 3 * Real.log 2 - 2 * (q * Real.log 2) -
          (Real.negMulLog q + Real.negMulLog (1 - q)) := by
        field_simp [hlog2.ne']; ring
      rw [heq]; linarith
    have hkl_l := negMulLog_pair_bound (r := 1 / 64) hq ⟨by norm_num, by norm_num⟩
    rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow] at hkl_l
    push_cast at hkl_l; ring_nf at hkl_l
    have hlog63_le : Real.log (1 - (1 / 64 : ℝ)) ≤ (1 - q) * Real.log (1 - (1 / 64 : ℝ)) := by
      nlinarith [hq.1, Real.log_nonpos (by norm_num : 0 ≤ 1 - (1 / 64 : ℝ)) (by norm_num)]
    have hcomp : Real.log (8 / 5) ≤ Real.log 2 + Real.log (1 - (1 / 64 : ℝ)) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    ring_nf at hlog63_le hcomp
    have hleft : Real.log (8 / 5) / Real.log 2 ≤ 6 * q +
        (1 - (Real.negMulLog q + Real.negMulLog (1 - q)) / Real.log 2) := by
      rw [div_le_iff₀ hlog2]
      have heq : (6 * q + (1 - (Real.negMulLog q + Real.negMulLog (1 - q)) / Real.log 2)) *
          Real.log 2 = 6 * (q * Real.log 2) + Real.log 2 -
          (Real.negMulLog q + Real.negMulLog (1 - q)) := by
        field_simp [hlog2.ne']; ring
      rw [heq]; linarith
    rw [min_add]; exact le_min hleft hright
  have hpg4_ge : Real.log (8 / 5) / Real.log 2 ≤ optCostPG4 G 1 μ₀ μ₀' := by
    rw [optCostPG4_def]
    refine le_csInf ⟨_, 1, inferInstance, GameTheory.uninformativeKernel 0, rfl⟩ ?_
    rintro _ ⟨n, _, π, rfl⟩
    have hrewrite : GameTheory.expectedPosteriorVal μ₀ π (optCostPG2Fun G) + 1 * channelCost μ₀' π =
        ∑ s : Fin n, (GameTheory.signalMarginal μ₀' π).weights s *
          (min (6 * (GameTheory.bayesUpdate μ₀' π s).weights 0)
            (2 * (1 - (GameTheory.bayesUpdate μ₀' π s).weights 0)) +
            (1 - (Real.negMulLog ((GameTheory.bayesUpdate μ₀' π s).weights 0) +
              Real.negMulLog (1 - (GameTheory.bayesUpdate μ₀' π s).weights 0)) / Real.log 2)) := by
      rw [one_mul, channelCost_def, binaryEntropy_refPriorUniform_fin_two,
        GameTheory.expectedPosteriorVal_def, GameTheory.expectedPosteriorVal_def]
      have htot : (1 : ℝ) = ∑ s : Fin n, (GameTheory.signalMarginal μ₀' π).weights s :=
        ((GameTheory.signalMarginal μ₀' π).total_of_fintype).symm
      have hsub_s : (1 : ℝ) - ∑ s : Fin n, (GameTheory.signalMarginal μ₀' π).weights s *
            binaryEntropy (GameTheory.bayesUpdate μ₀' π s).weights =
          ∑ s : Fin n, ((GameTheory.signalMarginal μ₀' π).weights s -
            (GameTheory.signalMarginal μ₀' π).weights s *
              binaryEntropy (GameTheory.bayesUpdate μ₀' π s).weights) := by
        conv_lhs => lhs; rw [htot]
        rw [← Finset.sum_sub_distrib]
      rw [hsub_s, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hp0_eq : (GameTheory.signalMarginal μ₀ π).weights s *
            (GameTheory.bayesUpdate μ₀ π s).weights 0 =
          3 / 2 * ((GameTheory.signalMarginal μ₀' π).weights s *
            (GameTheory.bayesUpdate μ₀' π s).weights 0) := by
        rw [GameTheory.signalMarginal_mul_bayesUpdate, GameTheory.signalMarginal_mul_bayesUpdate]
        simp [μ₀, counterPrior, μ₀']; ring
      have hp1_eq : (GameTheory.signalMarginal μ₀ π).weights s *
            (GameTheory.bayesUpdate μ₀ π s).weights 1 =
          1 / 2 * ((GameTheory.signalMarginal μ₀' π).weights s *
            (GameTheory.bayesUpdate μ₀' π s).weights 1) := by
        rw [GameTheory.signalMarginal_mul_bayesUpdate, GameTheory.signalMarginal_mul_bayesUpdate]
        simp [μ₀, counterPrior, μ₀']; ring
      have hq1_eq : (GameTheory.bayesUpdate μ₀' π s).weights 1 =
          1 - (GameTheory.bayesUpdate μ₀' π s).weights 0 := by
        have hsum := (GameTheory.bayesUpdate μ₀' π s).total_of_fintype
        rw [Fin.sum_univ_two] at hsum; linarith
      have hcost_s : (GameTheory.signalMarginal μ₀ π).weights s *
            optCostPG2Fun G (GameTheory.bayesUpdate μ₀ π s).weights =
          (GameTheory.signalMarginal μ₀' π).weights s *
            min (6 * (GameTheory.bayesUpdate μ₀' π s).weights 0)
              (2 * (1 - (GameTheory.bayesUpdate μ₀' π s).weights 0)) := by
        rw [hoptP, ← mul_assoc, mul_comm _ 4, mul_assoc,
          mul_min_of_nonneg _ _ ((GameTheory.signalMarginal μ₀ π).weights_nonneg s),
          hp0_eq, hp1_eq, hq1_eq,
          mul_min_of_nonneg _ _ ((GameTheory.signalMarginal μ₀' π).weights_nonneg s),
          mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1 <;> ring
      have hent_s : binaryEntropy (GameTheory.bayesUpdate μ₀' π s).weights =
          (Real.negMulLog ((GameTheory.bayesUpdate μ₀' π s).weights 0) +
            Real.negMulLog (1 - (GameTheory.bayesUpdate μ₀' π s).weights 0)) / Real.log 2 := by
        rw [binaryEntropy_apply, Fin.sum_univ_two, hq1_eq]
      rw [hcost_s, hent_s]; ring
    rw [hrewrite]
    calc Real.log (8 / 5) / Real.log 2
      _ = ∑ s : Fin n, (GameTheory.signalMarginal μ₀' π).weights s *
            (Real.log (8 / 5) / Real.log 2) := by
          rw [← Finset.sum_mul, (GameTheory.signalMarginal μ₀' π).total_of_fintype, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (hptwise _ ⟨(GameTheory.bayesUpdate μ₀' π s).weights_nonneg 0,
            (GameTheory.bayesUpdate μ₀' π s).weights_apply_le_one 0⟩)
          ((GameTheory.signalMarginal μ₀' π).weights_nonneg s)
  have hlog_gt : (2 / 3 : ℝ) < Real.log (8 / 5) / Real.log 2 := by
    have hlog := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 2 < (8 / 5 : ℝ) ^ 3)
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_div_iff₀ (by norm_num) hlog2]; push_cast at hlog; linarith
  linarith

end CostlyMonitoring

end Papers.arxiv_2509_02493
