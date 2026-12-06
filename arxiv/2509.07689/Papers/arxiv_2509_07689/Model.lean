module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Moujaes, Dmitri Kuzmin, and Christian Bäumer, "Realizability-preserving monolithic convex
limiting in continuous Galerkin discretizations of the M1 model of radiative transfer",
arXiv:2509.07689v1, https://arxiv.org/abs/2509.07689. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The $M_1$ Model of Radiative Transfer: Realizable Cone, Moments, and Levermore Closure

Formalization of Section 2 of Paul Moujaes, Dmitri Kuzmin, and Christian Bäumer,
*Realizability-preserving monolithic convex limiting in continuous Galerkin discretizations of the
$M_1$ model of radiative transfer* (`arXiv:2509.07689v1`, `main.tex`).

## Main declarations

- **Carriers and realizable cone**: `Papers.arxiv_2509_07689.Vec`,
  `Papers.arxiv_2509_07689.State`,
  `Papers.arxiv_2509_07689.stateEquivVec`, `Papers.arxiv_2509_07689.realizableSet`,
  `Papers.arxiv_2509_07689.closedRealizableSet`, `Papers.arxiv_2509_07689.convex_realizableSet`,
  `Papers.arxiv_2509_07689.convex_closedRealizableSet`,
  `Papers.arxiv_2509_07689.isOpen_realizableSet`,
  `Papers.arxiv_2509_07689.isClosed_closedRealizableSet`,
  `Papers.arxiv_2509_07689.closure_realizableSet`,
  `Papers.arxiv_2509_07689.frontier_realizableSet`,
  `Papers.arxiv_2509_07689.smul_mem_realizableSet`,
  `Papers.arxiv_2509_07689.smul_mem_closedRealizableSet`,
  `Papers.arxiv_2509_07689.add_mem_realizableSet_of_mem_closed`.
- **Angular moments and LBE reduction**: `Papers.arxiv_2509_07689.secondMoment`,
  `Papers.arxiv_2509_07689.momentState`, `Papers.arxiv_2509_07689.lbeCollisionRHS`,
  `Papers.arxiv_2509_07689.reactionMatrix`,
  `Papers.arxiv_2509_07689.momentState_lbeCollisionRHS`.
- **Moment cone characterization (`2 ≤ d`)**:
  `Papers.arxiv_2509_07689.momentState_mem_realizableSet`,
  `Papers.arxiv_2509_07689.exists_memLp_momentState_eq`.
- **Levermore closure and second-moment realizability**:
  `Papers.arxiv_2509_07689.eddingtonFactor`, `Papers.arxiv_2509_07689.eddingtonTensorWith`,
  `Papers.arxiv_2509_07689.eddingtonTensor`, `Papers.arxiv_2509_07689.secondMomentClosure`,
  `Papers.arxiv_2509_07689.m1Flux`,
  `Papers.arxiv_2509_07689.exists_memLp_secondMoment_eq_closure`,
  `Papers.arxiv_2509_07689.liftVec3`, `Papers.arxiv_2509_07689.projVec3`,
  `Papers.arxiv_2509_07689.exists_memLp_projected_secondMoment_eq_closure`.

## Source correspondence

- `main.tex`, Section 2 (lines 186–340):
  - Eq. (1) (`lbeCollisionRHS`), Eqs. (2)–(3) (`momentState`, `secondMoment`), Eq. (4)
    (`reactionMatrix`, `momentState_lbeCollisionRHS`).
  - Eqs. (5)–(7) (`secondMomentClosure`, `eddingtonTensor`, `eddingtonTensorWith`,
    `eddingtonFactor`, `m1Flux`).
  - Eq. (8) and Eq. (9) (`realizableSet`, `closedRealizableSet`, `momentState_mem_realizableSet`,
    `exists_memLp_momentState_eq`).
  - Levermore second-moment realizability (Section 2, line 304):
    `exists_memLp_secondMoment_eq_closure` on `S²` and its 3D-to-`d`-dimensional projection
    `exists_memLp_projected_secondMoment_eq_closure` for `1 ≤ d ≤ 3`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2509_07689

/-! ### 1. Carriers and Realizable Cone -/

/-- Euclidean velocity/moment vector space `ℝᵈ`. -/
@[nolint defsWithUnderscore]
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Conserved state space `ℝ × ℝᵈ` pairing zeroth and first moments. -/
@[nolint defsWithUnderscore]
abbrev State (d : ℕ) := ℝ × Vec d

/-- Canonical linear equivalence identifying `State d` with `Fin (d + 1) → ℝ` via
`(s, v) ↦ Fin.cons s v.ofLp`. -/
@[nolint defsWithUnderscore]
def stateEquivVec (d : ℕ) : State d ≃ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun u := Fin.cons u.1 u.2.ofLp
  invFun w := (w 0, WithLp.toLp 2 (Fin.tail w))
  map_add' u v := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c u := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  left_inv u := by ext <;> simp [Fin.tail]
  right_inv w := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]

/-- Unfolding lemma for `stateEquivVec`. -/
theorem stateEquivVec_def (d : ℕ) (u : State d) :
    stateEquivVec d u = Fin.cons u.1 u.2.ofLp := by rfl

@[simp, grind =]
theorem stateEquivVec_apply (d : ℕ) (u : State d) :
    stateEquivVec d u = Fin.cons u.1 u.2.ofLp := by rfl

@[simp, grind =]
theorem stateEquivVec_symm_apply (d : ℕ) (w : Fin (d + 1) → ℝ) :
    (stateEquivVec d).symm w = (w 0, WithLp.toLp 2 (Fin.tail w)) := by rfl

/-- Open realizable cone `R₁ = {u = (u₀, u₁) ∈ ℝ × ℝᵈ : u₀ > 0 ∧ ‖u₁‖ < u₀}`. -/
@[nolint defsWithUnderscore]
def realizableSet (d : ℕ) : Set (State d) :=
  {u | 0 < u.1 ∧ ‖u.2‖ < u.1}

/-- Unfolding lemma for `realizableSet`. -/
theorem realizableSet_def (d : ℕ) :
    realizableSet d = {u | 0 < u.1 ∧ ‖u.2‖ < u.1} := by rfl

@[simp, grind =]
theorem mem_realizableSet {d : ℕ} {u : State d} :
    u ∈ realizableSet d ↔ 0 < u.1 ∧ ‖u.2‖ < u.1 := by rfl

/-- Closed realizable cone `{u = (u₀, u₁) ∈ ℝ × ℝᵈ : u₀ ≥ 0 ∧ ‖u₁‖ ≤ u₀}`. -/
@[nolint defsWithUnderscore]
def closedRealizableSet (d : ℕ) : Set (State d) :=
  {u | 0 ≤ u.1 ∧ ‖u.2‖ ≤ u.1}

/-- Unfolding lemma for `closedRealizableSet`. -/
theorem closedRealizableSet_def (d : ℕ) :
    closedRealizableSet d = {u | 0 ≤ u.1 ∧ ‖u.2‖ ≤ u.1} := by rfl

@[simp, grind =]
theorem mem_closedRealizableSet {d : ℕ} {u : State d} :
    u ∈ closedRealizableSet d ↔ 0 ≤ u.1 ∧ ‖u.2‖ ≤ u.1 := by rfl

/-- The open realizable cone is contained in the closed realizable cone. -/
theorem realizableSet_subset_closedRealizableSet (d : ℕ) :
    realizableSet d ⊆ closedRealizableSet d := fun _ hu ↦ ⟨hu.1.le, hu.2.le⟩

/-- The open realizable cone `realizableSet d` is convex. -/
theorem convex_realizableSet (d : ℕ) : Convex ℝ (realizableSet d) := by
  intro u hu v hv a b ha hb hab
  rw [mem_realizableSet] at hu hv ⊢
  have hpos : 0 < a * u.1 + b * v.1 := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1, hv.1]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hu.1, hv.1]
  refine ⟨hpos, (norm_add_le (a • u.2) (b • v.2)).trans_lt ?_⟩
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  change a * ‖u.2‖ + b * ‖v.2‖ < a * u.1 + b * v.1
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simp [ha0, hb1, hv.2]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith [hu.2, hv.2]

/-- The closed realizable cone `closedRealizableSet d` is convex. -/
theorem convex_closedRealizableSet (d : ℕ) : Convex ℝ (closedRealizableSet d) := by
  intro u hu v hv a b ha hb _
  rw [mem_closedRealizableSet] at hu hv ⊢
  refine ⟨by change 0 ≤ a * u.1 + b * v.1; nlinarith [hu.1, hv.1], ?_⟩
  calc ‖a • u.2 + b • v.2‖ ≤ ‖a • u.2‖ + ‖b • v.2‖ := norm_add_le _ _
    _ = a * ‖u.2‖ + b * ‖v.2‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * u.1 + b * v.1 := by nlinarith [hu.2, hv.2]

/-- The open realizable cone `realizableSet d` is open in `State d`. -/
theorem isOpen_realizableSet (d : ℕ) : IsOpen (realizableSet d) := by
  rw [realizableSet_def]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_snd.norm continuous_fst)

/-- The closed realizable cone `closedRealizableSet d` is closed in `State d`. -/
theorem isClosed_closedRealizableSet (d : ℕ) : IsClosed (closedRealizableSet d) := by
  rw [closedRealizableSet_def]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_snd.norm continuous_fst)

/-- The topological closure of `realizableSet d` is `closedRealizableSet d`. -/
theorem closure_realizableSet (d : ℕ) :
    closure (realizableSet d) = closedRealizableSet d := by
  refine Subset.antisymm
    ((isClosed_closedRealizableSet d).closure_subset_iff.mpr
      (realizableSet_subset_closedRealizableSet d))
    fun u hu ↦ ?_
  rw [mem_closedRealizableSet] at hu
  let seq : ℕ → State d := fun n ↦ (u.1 + ((n + 1 : ℕ) : ℝ)⁻¹, u.2)
  have hmem : ∀ n, seq n ∈ realizableSet d := fun n ↦ by
    have hinv : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlim : Tendsto seq atTop (𝓝 u) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hfst : Tendsto (fun n : ℕ ↦ u.1 + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 u.1) := by
      simpa using tendsto_const_nhds.add hinv
    exact hfst.prodMk_nhds tendsto_const_nhds
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

/-- The topological frontier of `realizableSet d` is `{u | 0 ≤ u.1 ∧ ‖u.2‖ = u.1}`. -/
theorem frontier_realizableSet (d : ℕ) :
    frontier (realizableSet d) = {u | 0 ≤ u.1 ∧ ‖u.2‖ = u.1} := by
  rw [frontier, closure_realizableSet, (isOpen_realizableSet d).interior_eq]
  ext u
  rw [Set.mem_sdiff, mem_closedRealizableSet, mem_realizableSet, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h0, hle⟩, hnot⟩
    refine ⟨h0, ?_⟩
    rcases eq_or_lt_of_le h0 with h0' | hpos
    · rw [← h0'] at hle ⊢
      exact le_antisymm hle (norm_nonneg _)
    · exact le_antisymm hle (not_lt.mp fun hlt ↦ hnot ⟨hpos, hlt⟩)
  · rintro ⟨h0, heq⟩
    exact ⟨⟨h0, heq.le⟩, fun ⟨_, hlt⟩ ↦ by linarith⟩

/-- Positive scalar multiplication preserves `realizableSet d`. -/
theorem smul_mem_realizableSet {d : ℕ} {c : ℝ} (hc : 0 < c) {u : State d}
    (hu : u ∈ realizableSet d) : c • u ∈ realizableSet d := by
  rw [mem_realizableSet] at hu ⊢
  refine ⟨mul_pos hc hu.1, ?_⟩
  change ‖c • u.2‖ < c * u.1
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_lt_mul_of_pos_left hu.2 hc

/-- Nonnegative scalar multiplication preserves `closedRealizableSet d`. -/
theorem smul_mem_closedRealizableSet {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {u : State d}
    (hu : u ∈ closedRealizableSet d) : c • u ∈ closedRealizableSet d := by
  rw [mem_closedRealizableSet] at hu ⊢
  refine ⟨mul_nonneg hc hu.1, ?_⟩
  change ‖c • u.2‖ ≤ c * u.1
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hu.2 hc

/-- Adding a closed-realizable state to an open-realizable state remains open-realizable. -/
theorem add_mem_realizableSet_of_mem_closed {d : ℕ} {u v : State d}
    (hu : u ∈ realizableSet d) (hv : v ∈ closedRealizableSet d) :
    u + v ∈ realizableSet d := by
  rw [mem_realizableSet] at hu ⊢
  rw [mem_closedRealizableSet] at hv
  change 0 < u.1 + v.1 ∧ ‖u.2 + v.2‖ < u.1 + v.1
  exact ⟨by linarith, (norm_add_le u.2 v.2).trans_lt (by linarith)⟩

/-! ### 2. Angular Moments and Linear Boltzmann Moment Integration -/

/-- Second angular moment matrix `ψ⁽²⁾ = ∫ Ω ⊗ Ω ψ(Ω) dσ(Ω)`. -/
@[nolint defsWithUnderscore]
def secondMoment {d : ℕ} (ψ : KineticTransport.UnitSphere d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ Ω, ψ Ω * Ω.1.ofLp i * Ω.1.ofLp j ∂KineticTransport.sphereMeasure d

/-- Unfolding lemma for `secondMoment`. -/
theorem secondMoment_def {d : ℕ} (ψ : KineticTransport.UnitSphere d → ℝ) :
    secondMoment ψ =
      Matrix.of fun i j ↦
        ∫ Ω, ψ Ω * Ω.1.ofLp i * Ω.1.ofLp j ∂KineticTransport.sphereMeasure d := by rfl

@[simp, grind =]
theorem secondMoment_apply {d : ℕ} (ψ : KineticTransport.UnitSphere d → ℝ) (i j : Fin d) :
    secondMoment ψ i j =
      ∫ Ω, ψ Ω * Ω.1.ofLp i * Ω.1.ofLp j ∂KineticTransport.sphereMeasure d := by rfl

/-- The second angular moment matrix `secondMoment ψ` is symmetric. -/
theorem isSymm_secondMoment {d : ℕ} (ψ : KineticTransport.UnitSphere d → ℝ) :
    (secondMoment ψ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [secondMoment_apply]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Combined zeroth and first angular moment state `(ψ⁽⁰⁾, ψ⁽¹⁾)`. -/
@[nolint defsWithUnderscore]
def momentState {d : ℕ} (ψ : KineticTransport.UnitSphere d → ℝ) : State d :=
  (KineticTransport.sphereZerothMoment ψ, KineticTransport.sphereFirstMoment ψ)

/-- Unfolding lemma for `momentState`. -/
theorem momentState_def {d : ℕ} (ψ : KineticTransport.UnitSphere d → ℝ) :
    momentState ψ = (KineticTransport.sphereZerothMoment ψ, KineticTransport.sphereFirstMoment ψ) :=
  by rfl

@[simp, grind =]
theorem momentState_fst {d : ℕ} (ψ : KineticTransport.UnitSphere d → ℝ) :
    (momentState ψ).1 = KineticTransport.sphereZerothMoment ψ := by rfl

@[simp, grind =]
theorem momentState_snd {d : ℕ} (ψ : KineticTransport.UnitSphere d → ℝ) :
    (momentState ψ).2 = KineticTransport.sphereFirstMoment ψ := by rfl

/-- Collision-plus-source right-hand side of the 3D linear Boltzmann equation. -/
@[nolint defsWithUnderscore]
def lbeCollisionRHS (σa σs : ℝ) (Q ψ : KineticTransport.UnitSphere 3 → ℝ)
    (Ω : KineticTransport.UnitSphere 3) : ℝ :=
  -(σs + σa) * ψ Ω + (σs / (4 * Real.pi)) * ∫ Ω', ψ Ω' ∂KineticTransport.sphereMeasure 3 + Q Ω

/-- Unfolding lemma for `lbeCollisionRHS`. -/
theorem lbeCollisionRHS_def (σa σs : ℝ) (Q ψ : KineticTransport.UnitSphere 3 → ℝ) :
    lbeCollisionRHS σa σs Q ψ = fun Ω ↦
      -(σs + σa) * ψ Ω +
        (σs / (4 * Real.pi)) * ∫ Ω', ψ Ω' ∂KineticTransport.sphereMeasure 3 + Q Ω := by rfl

@[simp, grind =]
theorem lbeCollisionRHS_apply (σa σs : ℝ) (Q ψ : KineticTransport.UnitSphere 3 → ℝ)
    (Ω : KineticTransport.UnitSphere 3) :
    lbeCollisionRHS σa σs Q ψ Ω =
      -(σs + σa) * ψ Ω +
        (σs / (4 * Real.pi)) * ∫ Ω', ψ Ω' ∂KineticTransport.sphereMeasure 3 + Q Ω := by rfl

/-- Diagonal reaction matrix `diag(σa, σa + σs, …, σa + σs)` of the `M₁` system. -/
@[nolint defsWithUnderscore]
def reactionMatrix {d : ℕ} (σa σs : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal (Fin.cons σa fun _ ↦ σa + σs)

/-- Unfolding lemma for `reactionMatrix`. -/
theorem reactionMatrix_def {d : ℕ} (σa σs : ℝ) :
    reactionMatrix (d := d) σa σs = Matrix.diagonal (Fin.cons σa fun _ ↦ σa + σs) := by rfl

@[simp, grind =]
theorem reactionMatrix_apply {d : ℕ} (σa σs : ℝ) (i j : Fin (d + 1)) :
    reactionMatrix (d := d) σa σs i j =
      if i = j then Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) σa (fun _ ↦ σa + σs) i else 0 :=
  Matrix.diagonal_apply _ i j

/-- Multiplying `stateEquivVec d u` by `reactionMatrix σa σs` scales `u.1` by `σa` and `u.2` by
`σa + σs`. -/
theorem reactionMatrix_mulVec_stateEquivVec {d : ℕ} (σa σs : ℝ) (u : State d) :
    reactionMatrix σa σs *ᵥ stateEquivVec d u =
      stateEquivVec d (σa * u.1, (σa + σs) • u.2) := by
  ext i
  rw [reactionMatrix_def, Matrix.mulVec_diagonal]
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private lemma integrable_smul_unitSphere {d : ℕ} {f : KineticTransport.UnitSphere d → ℝ}
    (hf : Integrable f (KineticTransport.sphereMeasure d)) :
    Integrable (fun Ω : KineticTransport.UnitSphere d ↦ f Ω • Ω.1)
      (KineticTransport.sphereMeasure d) :=
  hf.norm.mono'
    (hf.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
    (ae_of_all _ fun Ω ↦ by rw [norm_smul, mem_sphere_zero_iff_norm.mp Ω.2, mul_one])

private lemma integral_unitSphere_val_eq_zero (d : ℕ) :
    ∫ Ω : KineticTransport.UnitSphere d, Ω.1 ∂KineticTransport.sphereMeasure d = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hint : Integrable (fun Ω : KineticTransport.UnitSphere d ↦ Ω.1)
      (KineticTransport.sphereMeasure d) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [inner_zero_left, real_inner_comm, ← integral_inner hint]
  exact (integral_congr_ae (ae_of_all _ fun Ω ↦ by
    change ⟪w, Ω.1⟫_ℝ = ⟪Ω.1, w⟫_ℝ; rw [real_inner_comm])).trans
      (KineticTransport.integral_sphere_inner_eq_zero w)

/-- Integrating the 3D linear Boltzmann collision-and-source operator produces the `M₁` reaction
and source terms for `(ψ⁽⁰⁾, ψ⁽¹⁾)`. -/
theorem momentState_lbeCollisionRHS (σa σs : ℝ)
    {Q ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hQ : Integrable Q (KineticTransport.sphereMeasure 3))
    (hψ : Integrable ψ (KineticTransport.sphereMeasure 3)) :
    momentState (lbeCollisionRHS σa σs Q ψ) =
      (-σa * (momentState ψ).1 + (momentState Q).1,
        -(σa + σs) • (momentState ψ).2 + (momentState Q).2) := by
  set μ := KineticTransport.sphereMeasure 3
  set c : ℝ := (σs / (4 * Real.pi)) * ∫ Ω', ψ Ω' ∂μ
  have hc_int : Integrable (fun _ : KineticTransport.UnitSphere 3 ↦ c) μ := integrable_const c
  have h1_int : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ -(σs + σa) * ψ Ω) μ :=
    hψ.const_mul _
  have h12_int : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ -(σs + σa) * ψ Ω + c) μ :=
    h1_int.add hc_int
  have harea : μ.real univ = 4 * Real.pi := by
    rw [← KineticTransport.sphereArea_def, KineticTransport.sphereArea_three]
  refine Prod.ext ?_ ?_
  · simp only [momentState_fst, KineticTransport.sphereZerothMoment_def]
    simp_rw [lbeCollisionRHS_apply]
    change ∫ v, (-(σs + σa) * ψ v + c + Q v) ∂μ = _
    rw [integral_add h12_int hQ, integral_add h1_int hc_int, integral_const_mul,
      integral_const, smul_eq_mul, harea]
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    dsimp only [c]; field_simp [hpi]; ring
  · simp only [momentState_snd, KineticTransport.sphereFirstMoment_def]
    have heq : (fun Ω : KineticTransport.UnitSphere 3 ↦
        lbeCollisionRHS σa σs Q ψ Ω • Ω.1) =
        fun Ω ↦ ((-(σs + σa) * ψ Ω) • Ω.1 + c • Ω.1) + Q Ω • Ω.1 := by
      ext Ω i
      simp only [lbeCollisionRHS_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (-(σs + σa) * ψ Ω + c + Q Ω) * Ω.1.ofLp i = _
      ring
    rw [heq, integral_add (f := fun Ω ↦ (-(σs + σa) * ψ Ω) • Ω.1 + c • Ω.1)
        (g := fun Ω ↦ Q Ω • Ω.1) ((integrable_smul_unitSphere h1_int).add
          (integrable_smul_unitSphere hc_int)) (integrable_smul_unitSphere hQ),
      integral_add (f := fun Ω ↦ (-(σs + σa) * ψ Ω) • Ω.1) (g := fun Ω ↦ c • Ω.1)
        (integrable_smul_unitSphere h1_int) (integrable_smul_unitSphere hc_int)]
    have h1 : ∫ Ω : KineticTransport.UnitSphere 3, (-(σs + σa) * ψ Ω) • Ω.1 ∂μ =
        -(σa + σs) • ∫ Ω : KineticTransport.UnitSphere 3, ψ Ω • Ω.1 ∂μ := by
      rw [← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun Ω ↦ by
        dsimp only; rw [smul_smul]; congr 1; ring)
    have h2 : ∫ Ω : KineticTransport.UnitSphere 3, c • Ω.1 ∂μ = 0 := by
      rw [integral_smul, integral_unitSphere_val_eq_zero, smul_zero]
    rw [h1, h2, add_zero]

/-! ### 3. Moment Cone Characterization (`2 ≤ d`) -/

private lemma sphereMeasure_singleton_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (p : KineticTransport.UnitSphere d) :
    KineticTransport.sphereMeasure d {p} = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let e₀ : Vec d := EuclideanSpace.single i₀ 1
  let e₁ : Vec d := EuclideanSpace.single i₁ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left, hi₀₁]
  let θ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let γ : ℕ → Vec d := fun k ↦ Real.cos (θ k) • e₀ + Real.sin (θ k) • e₁
  have hγ_norm : ∀ k, ‖γ k‖ = 1 := fun k ↦ by
    have hsq : ‖γ k‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        he₀₁, mul_zero, mul_zero, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq (θ k)
    nlinarith [norm_nonneg (γ k)]
  let pt : ℕ → KineticTransport.UnitSphere d :=
    fun k ↦ ⟨γ k, mem_sphere_zero_iff_norm.mpr (hγ_norm k)⟩
  have hpt_inj : Function.Injective pt := by
    intro k₁ k₂ h
    have h0 := congrArg (fun q : KineticTransport.UnitSphere d ↦ q.1.ofLp i₀) h
    have hcos : Real.cos (θ k₁) = Real.cos (θ k₂) := by
      simpa [pt, γ, e₀, e₁, hi₀₁, PiLp.single_apply] using h0
    have hθ_mem : ∀ k, θ k ∈ Icc 0 Real.pi := fun k ↦ by
      have hpos : 0 < (k : ℝ) + 2 := by positivity
      have hle : θ k ≤ 1 / 2 :=
        (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ⟨(inv_pos.mpr hpos).le, hle.trans (by linarith [Real.pi_gt_three])⟩
    have hθeq := Real.strictAntiOn_cos.injOn (hθ_mem k₁) (hθ_mem k₂) hcos
    exact Nat.cast_injective (by linarith [inv_injective hθeq] : (k₁ : ℝ) = (k₂ : ℝ))
  have hmeas_eq : ∀ k, KineticTransport.sphereMeasure d {pt k} =
      KineticTransport.sphereMeasure d {p} := fun k ↦ by
    obtain ⟨R, hR⟩ := MulAction.exists_smul_eq (M := Vec d ≃ₗᵢ[ℝ] Vec d) p (pt k)
    have hpre : R.unitSphereEquiv ⁻¹' {pt k} = {p} := by
      ext q
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun hq ↦ R.unitSphereEquiv.injective (hq.trans hR.symm), fun hq ↦ hq ▸ hR⟩
    rw [← hpre]
    exact ((KineticTransport.measurePreserving_unitSphereEquiv R).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet).symm
  by_contra hne
  have hpos_m : 0 < (KineticTransport.sphereMeasure d {p}).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((KineticTransport.sphereMeasure d univ).toReal / (KineticTransport.sphereMeasure d {p}).toReal)
  have hsum_le : (N : ℝ) * (KineticTransport.sphereMeasure d {p}).toReal ≤
      (KineticTransport.sphereMeasure d univ).toReal := by
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint
        (fun k ↦ ({pt k} : Set (KineticTransport.UnitSphere d))) := fun a _ b _ hab ↦
      disjoint_singleton.mpr (fun h ↦ hab (hpt_inj h))
    have hm : ∑ k ∈ Finset.range N, KineticTransport.sphereMeasure d {pt k} ≤
        KineticTransport.sphereMeasure d univ := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
      exact measure_mono (subset_univ _)
    have hm_real := ENNReal.toReal_mono (measure_ne_top _ _) hm
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hm_real
    simpa [hmeas_eq, nsmul_eq_mul] using hm_real
  linarith [(div_lt_iff₀ hpos_m).mp hN]

private lemma integral_comp_sphereReflectionMap {d : ℕ} {ν : Vec d} (hν : ‖ν‖ = 1)
    (g : KineticTransport.UnitSphere d → ℝ) :
    ∫ Ω, g (KineticTransport.sphereReflectionMap hν Ω) ∂KineticTransport.sphereMeasure d =
      ∫ Ω, g Ω ∂KineticTransport.sphereMeasure d := by
  let e : Vec d ≃ₗᵢ[ℝ] Vec d := (Submodule.span ℝ {ν})ᗮ.reflection
  let me : KineticTransport.UnitSphere d ≃ᵐ KineticTransport.UnitSphere d :=
    e.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcoe : (me : KineticTransport.UnitSphere d → KineticTransport.UnitSphere d) =
      KineticTransport.sphereReflectionMap hν := by
    rw [KineticTransport.sphereReflectionMap_def hν]
    exact funext fun _ ↦ Subtype.ext (by simp [me, e])
  have hmp : MeasurePreserving me (KineticTransport.sphereMeasure d)
      (KineticTransport.sphereMeasure d) := by
    rw [show (me : KineticTransport.UnitSphere d → KineticTransport.UnitSphere d) =
      KineticTransport.sphereReflectionMap hν from hcoe]
    exact KineticTransport.measurePreserving_sphereReflection hν
  simpa only [hcoe] using hmp.integral_comp' g

private lemma inner_coe_sphereReflectionMap_eq_of_orth {d : ℕ}
    {e ν : Vec d} (hν : ‖ν‖ = 1) (heν : ⟪e, ν⟫_ℝ = 0)
    (Ω : KineticTransport.UnitSphere d) :
    ⟪e, (KineticTransport.sphereReflectionMap hν Ω).1⟫_ℝ = ⟪e, Ω.1⟫_ℝ := by
  rw [KineticTransport.coe_sphereReflectionMap_apply, KineticTransport.sphereReflection_def,
    inner_sub_right, inner_smul_right, heν, mul_zero, sub_zero]

private lemma sphereFirstMoment_eq_smul_of_reflection_inv {d : ℕ}
    {e : Vec d} (he : ‖e‖ = 1) {φ : KineticTransport.UnitSphere d → ℝ}
    (hφ : Integrable φ (KineticTransport.sphereMeasure d))
    (hinv : ∀ {ν : Vec d} (hν : ‖ν‖ = 1), ⟪e, ν⟫_ℝ = 0 →
      ∀ Ω : KineticTransport.UnitSphere d, φ (KineticTransport.sphereReflectionMap hν Ω) = φ Ω) :
    KineticTransport.sphereFirstMoment φ = ⟪KineticTransport.sphereFirstMoment φ, e⟫_ℝ • e := by
  set wperp : Vec d := KineticTransport.sphereFirstMoment φ -
    ⟪KineticTransport.sphereFirstMoment φ, e⟫_ℝ • e
  have horth : ⟪e, wperp⟫_ℝ = 0 := by
    simp [wperp, inner_sub_right, inner_smul_right, he, real_inner_comm]
  suffices hw : wperp = 0 from sub_eq_zero.mp hw
  by_contra hw0
  let ν : Vec d := ‖wperp‖⁻¹ • wperp
  have hν : ‖ν‖ = 1 := norm_smul_inv_norm hw0
  have heν : ⟪e, ν⟫_ℝ = 0 := by rw [inner_smul_right, horth, mul_zero]
  have hinner_zero : ⟪KineticTransport.sphereFirstMoment φ, ν⟫_ℝ = 0 := by
    have hcomp := integral_comp_sphereReflectionMap hν (fun Ω ↦ φ Ω * ⟪Ω.1, ν⟫_ℝ)
    have hneg : ∀ Ω : KineticTransport.UnitSphere d,
        φ (KineticTransport.sphereReflectionMap hν Ω) *
          ⟪(KineticTransport.sphereReflectionMap hν Ω).1, ν⟫_ℝ = -(φ Ω * ⟪Ω.1, ν⟫_ℝ) := fun Ω ↦ by
      rw [hinv hν heν Ω, KineticTransport.coe_sphereReflectionMap_apply,
        KineticTransport.inner_sphereReflection_self hν Ω, mul_neg]
    simp_rw [hneg, integral_neg] at hcomp
    rw [KineticTransport.inner_sphereFirstMoment hφ ν]
    linarith
  have hw_sq : ⟪wperp, wperp⟫_ℝ = 0 := by
    have h1 : ⟪KineticTransport.sphereFirstMoment φ, wperp⟫_ℝ = 0 := by
      have hw_eq : wperp = ‖wperp‖ • ν := by
        simp [ν, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      rw [hw_eq, inner_smul_right, hinner_zero, mul_zero]
    calc ⟪wperp, wperp⟫_ℝ
        = ⟪KineticTransport.sphereFirstMoment φ, wperp⟫_ℝ -
            (starRingEnd ℝ) ⟪KineticTransport.sphereFirstMoment φ, e⟫_ℝ * ⟪e, wperp⟫_ℝ := by
          conv_lhs => rw [show wperp = KineticTransport.sphereFirstMoment φ -
            ⟪KineticTransport.sphereFirstMoment φ, e⟫_ℝ • e from rfl]
          rw [inner_sub_left, inner_smul_left]
      _ = 0 := by rw [h1, horth, mul_zero, sub_zero]
  exact hw0 (inner_self_eq_zero.mp hw_sq)

/-- Every nontrivial nonnegative `L²` angular distribution on `S^{d-1}` (`2 ≤ d`) has moment state
in the open realizable cone `realizableSet d`. -/
theorem momentState_mem_realizableSet {d : ℕ} (hd : 2 ≤ d)
    {ψ : KineticTransport.UnitSphere d → ℝ}
    (hL2 : MemLp ψ 2 (KineticTransport.sphereMeasure d))
    (hnn : ∀ᵐ Ω ∂KineticTransport.sphereMeasure d, 0 ≤ ψ Ω)
    (hpos : 0 < ∫ Ω, |ψ Ω| ∂KineticTransport.sphereMeasure d) :
    momentState ψ ∈ realizableSet d := by
  set μ := KineticTransport.sphereMeasure d
  have hψ : Integrable ψ μ := hL2.integrable one_le_two
  have hm0 : 0 < (momentState ψ).1 := by
    rw [momentState_fst, KineticTransport.sphereZerothMoment_def]
    have habs : (fun Ω ↦ |ψ Ω|) =ᵐ[μ] ψ := hnn.mono fun _ hΩ ↦ abs_of_nonneg hΩ
    rwa [← integral_congr_ae habs]
  rw [mem_realizableSet]
  refine ⟨hm0, ?_⟩
  by_cases hzero : (momentState ψ).2 = 0
  · rw [hzero, norm_zero]; exact hm0
  · set m1 := (momentState ψ).2
    let e : Vec d := ‖m1‖⁻¹ • m1
    have he : ‖e‖ = 1 := norm_smul_inv_norm hzero
    have h1 : Integrable (fun Ω : KineticTransport.UnitSphere d ↦ ψ Ω * ⟪Ω.1, e⟫_ℝ) μ :=
      (hψ.norm.const_mul 1).mono'
        (hψ.aestronglyMeasurable.mul
          (continuous_subtype_val.inner continuous_const).aestronglyMeasurable)
        (ae_of_all _ fun Ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm Ω.1 e).trans
              (by rw [mem_sphere_zero_iff_norm.mp Ω.2, he, mul_one]))
            (abs_nonneg _)).trans_eq (mul_one _))
    have hm1_inner : ‖m1‖ = ∫ Ω : KineticTransport.UnitSphere d, ψ Ω * ⟪Ω.1, e⟫_ℝ ∂μ := by
      have hm1_eq : ‖m1‖ = ⟪m1, e⟫_ℝ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [norm_ne_zero_iff.mpr hzero]
      rw [hm1_eq]
      exact KineticTransport.inner_sphereFirstMoment hψ e
    let g : KineticTransport.UnitSphere d → ℝ := fun Ω ↦ ψ Ω * (1 - ⟪Ω.1, e⟫_ℝ)
    have hg_int : Integrable g μ :=
      (hψ.sub h1).congr (ae_of_all _ fun Ω ↦ by
        change ψ Ω - ψ Ω * ⟪Ω.1, e⟫_ℝ = g Ω; dsimp [g]; ring)
    have hg_nn : 0 ≤ᵐ[μ] g := hnn.mono fun Ω hΩ ↦
      mul_nonneg hΩ (sub_nonneg.mpr
        ((real_inner_le_norm Ω.1 e).trans (by rw [mem_sphere_zero_iff_norm.mp Ω.2, he, mul_one])))
    have hg_eq : ∫ Ω, g Ω ∂μ = (momentState ψ).1 - ‖m1‖ := by
      rw [momentState_fst, KineticTransport.sphereZerothMoment_def, hm1_inner, ← integral_sub hψ h1]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [g]; ring)
    have hg_pos : 0 < ∫ Ω, g Ω ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae hg_nn) fun h0 ↦ ?_
      have hg0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp h0.symm
      let pe : KineticTransport.UnitSphere d := ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
      have hsing : ∀ᵐ Ω ∂μ, Ω ≠ pe := by
        rw [ae_iff]
        convert sphereMeasure_singleton_eq_zero hd pe using 2
        ext Ω; simp
      have hψ0 : ψ =ᵐ[μ] 0 := (hg0.and hsing).mono fun Ω ⟨hΩ, hne⟩ ↦ by
        have hlt : ⟪Ω.1, e⟫_ℝ < 1 := by
          have hsub_ne : Ω.1 - e ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))
          have hsq : 0 < ‖Ω.1 - e‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hsub_ne)
          rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp Ω.2, he] at hsq
          linarith
        exact (mul_eq_zero.mp hΩ).resolve_right (sub_ne_zero.mpr hlt.ne')
      have habs_ae : (fun Ω ↦ |ψ Ω|) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        hψ0.mono fun Ω hΩ ↦ by
          change |ψ Ω| = 0
          have h0Ω : ψ Ω = 0 := hΩ
          rw [h0Ω, abs_zero]
      have habs0 : ∫ Ω, |ψ Ω| ∂μ = 0 := by rw [integral_congr_ae habs_ae, integral_zero]
      linarith [hpos]
    linarith

/-- Converse moment realization (`2 ≤ d`): every state in `realizableSet d` is the moment state
of a nonnegative `L²(S^{d-1})` distribution with positive `L¹` norm. -/
theorem exists_memLp_momentState_eq {d : ℕ} (hd : 2 ≤ d) {u : State d}
    (hu : u ∈ realizableSet d) :
    ∃ ψ : KineticTransport.UnitSphere d → ℝ,
      MemLp ψ 2 (KineticTransport.sphereMeasure d) ∧
      (∀ Ω, 0 ≤ ψ Ω) ∧
      (0 < ∫ Ω, |ψ Ω| ∂KineticTransport.sphereMeasure d) ∧
      momentState ψ = u := by
  set μ := KineticTransport.sphereMeasure d
  have hA : 0 < KineticTransport.sphereArea d := KineticTransport.sphereArea_pos (by omega)
  rw [mem_realizableSet] at hu
  by_cases hu2 : u.2 = 0
  · let ψ : KineticTransport.UnitSphere d → ℝ := fun _ ↦ u.1 / KineticTransport.sphereArea d
    have hψ_nn : ∀ Ω, 0 ≤ ψ Ω := fun _ ↦ div_nonneg hu.1.le hA.le
    have hm0 : KineticTransport.sphereZerothMoment ψ = u.1 := by
      rw [KineticTransport.sphereZerothMoment_def, integral_const, smul_eq_mul,
        ← KineticTransport.sphereArea_def]
      field_simp [hA.ne']
    have hm1 : KineticTransport.sphereFirstMoment ψ = 0 := by
      rw [KineticTransport.sphereFirstMoment_def]
      simp_rw [show ∀ Ω : KineticTransport.UnitSphere d,
          ψ Ω • Ω.1 = (u.1 / KineticTransport.sphereArea d) • Ω.1 from fun _ ↦ rfl]
      rw [integral_smul, integral_unitSphere_val_eq_zero, smul_zero]
    refine ⟨ψ, memLp_const _, hψ_nn, ?_, Prod.ext hm0 (hm1.trans hu2.symm)⟩
    rw [show (fun Ω ↦ |ψ Ω|) = ψ from funext fun Ω ↦ abs_of_nonneg (hψ_nn Ω),
      ← KineticTransport.sphereZerothMoment_def, hm0]
    exact hu.1
  · let e : Vec d := ‖u.2‖⁻¹ • u.2
    have he : ‖e‖ = 1 := norm_smul_inv_norm hu2
    let f : ℝ := ‖u.2‖ / u.1
    have hf0 : 0 < f := div_pos (norm_pos_iff.mpr hu2) hu.1
    have hf1 : f < 1 := (div_lt_one hu.1).mpr hu.2
    let ε : ℝ := (1 - f) / 2
    have hε0 : 0 < ε := by dsimp [ε]; linarith
    have h1ε_pos : 0 < 1 - ε := by dsimp [ε]; linarith
    have hf_lt_1ε : f < 1 - ε := by dsimp [ε]; linarith
    let C : Set (KineticTransport.UnitSphere d) := {Ω | 1 - ε ≤ ⟪e, Ω.1⟫_ℝ}
    let U : Set (KineticTransport.UnitSphere d) := {Ω | 1 - ε < ⟪e, Ω.1⟫_ℝ}
    have hC_meas : MeasurableSet C :=
      (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    have hU_ne : U.Nonempty := ⟨⟨e, mem_sphere_zero_iff_norm.mpr he⟩, by
      change 1 - ε < ⟪e, e⟫_ℝ
      rw [real_inner_self_eq_norm_sq, he]; linarith⟩
    have hmC_pos : 0 < μ.real C := by
      have hU_pos : 0 < μ U := hU_open.measure_pos μ hU_ne
      have hUC : U ⊆ C := fun _ h ↦ by simp only [U, C, mem_ofPred_eq] at h ⊢; exact le_of_lt h
      exact ENNReal.toReal_pos (hU_pos.trans_le (measure_mono hUC)).ne' (measure_ne_top μ C)
    let φ : KineticTransport.UnitSphere d → ℝ := C.indicator (fun _ ↦ 1)
    have hφ_Lp : MemLp φ 2 μ := by
      refine MemLp.of_bound ((measurable_const.indicator hC_meas).aestronglyMeasurable) 1
        (ae_of_all _ fun Ω ↦ ?_)
      by_cases hΩ : Ω ∈ C <;> simp [φ, hΩ]
    have hφ_int : Integrable φ μ := hφ_Lp.integrable one_le_two
    have hφ_m0 : KineticTransport.sphereZerothMoment φ = μ.real C := by
      rw [KineticTransport.sphereZerothMoment_def, integral_indicator hC_meas,
        setIntegral_const, smul_eq_mul, mul_one]
    have hφ_m1 : KineticTransport.sphereFirstMoment φ =
        ⟪KineticTransport.sphereFirstMoment φ, e⟫_ℝ • e := by
      refine sphereFirstMoment_eq_smul_of_reflection_inv he hφ_int fun {ν} hν heν Ω ↦ ?_
      have hiff : KineticTransport.sphereReflectionMap hν Ω ∈ C ↔ Ω ∈ C := by
        simp only [C, mem_ofPred_eq, inner_coe_sphereReflectionMap_eq_of_orth hν heν]
      by_cases hΩ : Ω ∈ C
      · simp [φ, hiff.mpr hΩ, hΩ]
      · simp [φ, mt hiff.mp hΩ, hΩ]
    set α : ℝ := ⟪KineticTransport.sphereFirstMoment φ, e⟫_ℝ
    have hα_ge : (1 - ε) * μ.real C ≤ α := by
      have h1 : α = ∫ Ω in C, ⟪e, Ω.1⟫_ℝ ∂μ := by
        dsimp only [α]
        rw [KineticTransport.inner_sphereFirstMoment hφ_int e]
        have heq : (fun Ω : KineticTransport.UnitSphere d ↦ φ Ω * ⟪Ω.1, e⟫_ℝ) =
            C.indicator (fun Ω ↦ ⟪e, Ω.1⟫_ℝ) := by
          ext Ω; by_cases hΩ : Ω ∈ C <;> simp [φ, hΩ, real_inner_comm]
        rw [heq, integral_indicator hC_meas]
      have h2 : ∫ Ω in C, (1 - ε) ∂μ ≤ ∫ Ω in C, ⟪e, Ω.1⟫_ℝ ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ C))
          ((continuous_const.inner continuous_subtype_val).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn
          hC_meas fun _ hΩ ↦ hΩ
      simpa [h1, setIntegral_const, smul_eq_mul, mul_comm] using h2
    have hα_pos : 0 < α := lt_of_lt_of_le (mul_pos h1ε_pos hmC_pos) hα_ge
    set c1 : ℝ := ‖u.2‖ / α
    set c0 : ℝ := (u.1 - c1 * μ.real C) / KineticTransport.sphereArea d
    have hc1_pos : 0 < c1 := div_pos (norm_pos_iff.mpr hu2) hα_pos
    have hc0_pos : 0 < c0 := by
      have hlt : f * μ.real C < α :=
        (mul_lt_mul_of_pos_right hf_lt_1ε hmC_pos).trans_le hα_ge
      have hc1m_lt : c1 * μ.real C < u.1 := by
        rw [show c1 * μ.real C = (u.1 * (f * μ.real C)) / α by
          dsimp only [c1, f]; field_simp [hu.1.ne'], div_lt_iff₀ hα_pos]
        exact mul_lt_mul_of_pos_left hlt hu.1
      exact div_pos (sub_pos.mpr hc1m_lt) hA
    let ψ : KineticTransport.UnitSphere d → ℝ := fun Ω ↦ c0 + c1 * φ Ω
    have hψ_Lp : MemLp ψ 2 μ := (memLp_const c0).add (hφ_Lp.const_smul c1)
    have hψ_nn : ∀ Ω, 0 ≤ ψ Ω := fun Ω ↦ add_nonneg hc0_pos.le
      (mul_nonneg hc1_pos.le (by by_cases hΩ : Ω ∈ C <;> simp [φ, hΩ]))
    have hm0 : KineticTransport.sphereZerothMoment ψ = u.1 := by
      rw [KineticTransport.sphereZerothMoment_def]
      change ∫ Ω, (c0 + c1 * φ Ω) ∂μ = u.1
      rw [integral_add (integrable_const c0) (hφ_int.const_mul c1), integral_const,
        smul_eq_mul, ← KineticTransport.sphereArea_def, integral_const_mul,
        ← KineticTransport.sphereZerothMoment_def, hφ_m0]
      dsimp only [c0]; field_simp [hA.ne']; ring
    have hm1 : KineticTransport.sphereFirstMoment ψ = u.2 := by
      rw [KineticTransport.sphereFirstMoment_def]
      have hsplit : (fun Ω : KineticTransport.UnitSphere d ↦ ψ Ω • Ω.1) =
          fun Ω ↦ c0 • Ω.1 + (c1 * φ Ω) • Ω.1 := by ext Ω; simp [ψ, add_smul]
      rw [hsplit, integral_add (f := fun Ω ↦ c0 • Ω.1) (g := fun Ω ↦ (c1 * φ Ω) • Ω.1)
          (integrable_smul_unitSphere (integrable_const c0))
          (integrable_smul_unitSphere (hφ_int.const_mul c1)),
        integral_smul, integral_unitSphere_val_eq_zero, smul_zero, zero_add]
      have hsmul_c1 : (fun Ω : KineticTransport.UnitSphere d ↦ (c1 * φ Ω) • Ω.1) =
          fun Ω ↦ c1 • (φ Ω • Ω.1) := funext fun _ ↦ mul_smul _ _ _
      rw [hsmul_c1, integral_smul, ← KineticTransport.sphereFirstMoment_def, hφ_m1, smul_smul,
        show c1 * α = ‖u.2‖ from div_mul_cancel₀ _ hα_pos.ne']
      simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu2)]
    refine ⟨ψ, hψ_Lp, hψ_nn, ?_, Prod.ext hm0 hm1⟩
    rw [show (fun Ω ↦ |ψ Ω|) = ψ from funext fun Ω ↦ abs_of_nonneg (hψ_nn Ω),
      ← KineticTransport.sphereZerothMoment_def, hm0]
    exact hu.1

/-! ### 4. Levermore Closure and Second-Moment Realizability -/

/-- Levermore Eddington factor `χ(f) = (3 + 4 f²) / (5 + 2 √(4 - 3 f²))`. -/
@[nolint defsWithUnderscore]
def eddingtonFactor (f : ℝ) : ℝ :=
  (3 + 4 * f ^ 2) / (5 + 2 * Real.sqrt (4 - 3 * f ^ 2))

/-- Unfolding lemma for `eddingtonFactor`. -/
theorem eddingtonFactor_def (f : ℝ) :
    eddingtonFactor f = (3 + 4 * f ^ 2) / (5 + 2 * Real.sqrt (4 - 3 * f ^ 2)) := by rfl

@[simp, grind =]
theorem eddingtonFactor_neg (f : ℝ) : eddingtonFactor (-f) = eddingtonFactor f := by
  simp only [eddingtonFactor_def, neg_sq]

/-- Rationalized form of `eddingtonFactor f` for `f² ≤ 4 / 3`:
`χ(f) = (5 - 2 √(4 - 3 f²)) / 3`. -/
theorem eddingtonFactor_eq_sub {f : ℝ} (hf : f ^ 2 ≤ 4 / 3) :
    eddingtonFactor f = (5 - 2 * Real.sqrt (4 - 3 * f ^ 2)) / 3 := by
  rw [eddingtonFactor_def]
  have hs_nn : 0 ≤ Real.sqrt (4 - 3 * f ^ 2) := Real.sqrt_nonneg _
  have hden : 5 + 2 * Real.sqrt (4 - 3 * f ^ 2) ≠ 0 := by linarith
  have hsq : Real.sqrt (4 - 3 * f ^ 2) ^ 2 = 4 - 3 * f ^ 2 := Real.sq_sqrt (by linarith)
  field_simp [hden]
  nlinarith [hsq]

@[simp, grind =]
theorem eddingtonFactor_zero : eddingtonFactor 0 = 1 / 3 := by
  rw [eddingtonFactor_eq_sub (by norm_num)]
  have h4 : Real.sqrt (4 - 3 * (0 : ℝ) ^ 2) = 2 := by
    rw [show (4 - 3 * (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]; norm_num

@[simp, grind =]
theorem eddingtonFactor_one : eddingtonFactor 1 = 1 := by
  rw [eddingtonFactor_eq_sub (by norm_num)]
  norm_num

/-- For `0 ≤ f < 1`, the Eddington factor satisfies `f² < χ(f) < 1`. -/
theorem eddingtonFactor_strict_bounds {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    f ^ 2 < eddingtonFactor f ∧ eddingtonFactor f < 1 := by
  have hf_sq_lt : f ^ 2 < 1 := by nlinarith
  rw [eddingtonFactor_eq_sub (by linarith)]
  set s := Real.sqrt (4 - 3 * f ^ 2)
  have hs_gt : 1 < s := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  refine ⟨?_, by linarith⟩
  have hsq_s : s ^ 2 = 4 - 3 * f ^ 2 := Real.sq_sqrt (by linarith)
  have hsq_lt : (2 * s) ^ 2 < (5 - 3 * f ^ 2) ^ 2 := by
    have hdiff : (5 - 3 * f ^ 2) ^ 2 - (2 * s) ^ 2 = 9 * (1 - f ^ 2) ^ 2 := by nlinarith [hsq_s]
    have hpos_diff : 0 < 9 * (1 - f ^ 2) ^ 2 := by positivity [sub_pos.mpr hf_sq_lt]
    linarith
  have hlt : 2 * s < 5 - 3 * f ^ 2 := by nlinarith [Real.sqrt_nonneg (4 - 3 * f ^ 2)]
  linarith

/-- Lower bound `1 / 3 ≤ χ(f)` whenever `f² ≤ 4 / 3`. -/
theorem one_third_le_eddingtonFactor {f : ℝ} (hf : f ^ 2 ≤ 4 / 3) :
    1 / 3 ≤ eddingtonFactor f := by
  rw [eddingtonFactor_eq_sub hf]
  have hs_le : Real.sqrt (4 - 3 * f ^ 2) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [sq_nonneg f])
  linarith

/-- Parametrized Eddington tensor `D(χ; v) = ((1 - χ)/2) I + ((3χ - 1)/2 / ‖v‖²) v ⊗ v`. -/
@[nolint defsWithUnderscore]
def eddingtonTensorWith {d : ℕ} (χ : ℝ) (v : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 - χ) / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    ((3 * χ - 1) / 2 / ‖v‖ ^ 2) • Matrix.of fun i j ↦ v.ofLp i * v.ofLp j

/-- Unfolding lemma for `eddingtonTensorWith`. -/
theorem eddingtonTensorWith_def {d : ℕ} (χ : ℝ) (v : Vec d) :
    eddingtonTensorWith χ v =
      ((1 - χ) / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ((3 * χ - 1) / 2 / ‖v‖ ^ 2) • Matrix.of fun i j ↦ v.ofLp i * v.ofLp j := by rfl

@[simp, grind =]
theorem eddingtonTensorWith_apply {d : ℕ} (χ : ℝ) (v : Vec d) (i j : Fin d) :
    eddingtonTensorWith χ v i j =
      ((1 - χ) / 2) * (if i = j then 1 else 0) +
        ((3 * χ - 1) / 2 / ‖v‖ ^ 2) * (v.ofLp i * v.ofLp j) := by
  simp [eddingtonTensorWith_def, Matrix.one_apply]

/-- Levermore Eddington tensor `D(v) = D(χ(‖v‖); v)`. -/
@[nolint defsWithUnderscore]
def eddingtonTensor {d : ℕ} (v : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  eddingtonTensorWith (eddingtonFactor ‖v‖) v

/-- Unfolding lemma for `eddingtonTensor`. -/
theorem eddingtonTensor_def {d : ℕ} (v : Vec d) :
    eddingtonTensor v = eddingtonTensorWith (eddingtonFactor ‖v‖) v := by rfl

@[simp, grind =]
theorem eddingtonTensor_apply {d : ℕ} (v : Vec d) (i j : Fin d) :
    eddingtonTensor v i j = eddingtonTensorWith (eddingtonFactor ‖v‖) v i j := by rfl

/-- At `v = 0`, the Eddington tensor equals `(1 / 3) • I`. -/
@[simp, grind =]
theorem eddingtonTensor_zero (d : ℕ) :
    eddingtonTensor (0 : Vec d) = (1 / 3 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  simp only [eddingtonTensor_apply, eddingtonTensorWith_apply, norm_zero, eddingtonFactor_zero,
    PiLp.zero_apply, mul_zero, add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- Smooth form of `eddingtonTensor v` on `‖v‖ ≤ 1`, removing the `0 / 0` singularity at `0`. -/
theorem eddingtonTensor_eq_smooth {d : ℕ} {v : Vec d} (hv : ‖v‖ ≤ 1) :
    eddingtonTensor v =
      ((Real.sqrt (4 - 3 * ‖v‖ ^ 2) - 1) / 3) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (3 / (2 + Real.sqrt (4 - 3 * ‖v‖ ^ 2))) •
          Matrix.of fun i j ↦ v.ofLp i * v.ofLp j := by
  have hsq_le : ‖v‖ ^ 2 ≤ 4 / 3 := by nlinarith [norm_nonneg v]
  have hχ : eddingtonFactor ‖v‖ = (5 - 2 * Real.sqrt (4 - 3 * ‖v‖ ^ 2)) / 3 :=
    eddingtonFactor_eq_sub hsq_le
  ext i j
  simp only [eddingtonTensor_apply, eddingtonTensorWith_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, hχ]
  have hs_nn : 0 ≤ Real.sqrt (4 - 3 * ‖v‖ ^ 2) := Real.sqrt_nonneg _
  have hden : 2 + Real.sqrt (4 - 3 * ‖v‖ ^ 2) ≠ 0 := by linarith
  have hsq : Real.sqrt (4 - 3 * ‖v‖ ^ 2) ^ 2 = 4 - 3 * ‖v‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg v])
  by_cases hv0 : v = 0
  · subst hv0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, PiLp.zero_apply, add_zero]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    split_ifs <;> norm_num
  · have hn2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
    have hcoeff : (3 * ((5 - 2 * Real.sqrt (4 - 3 * ‖v‖ ^ 2)) / 3) - 1) / 2 / ‖v‖ ^ 2 =
        3 / (2 + Real.sqrt (4 - 3 * ‖v‖ ^ 2)) := by
      field_simp [hn2, hden]; nlinarith [hsq]
    rw [hcoeff]; ring

/-- In dimension `d = 1`, the `(0, 0)` entry of `eddingtonTensor v` equals `eddingtonFactor ‖v‖`. -/
theorem eddingtonTensor_fin_one (v : Vec 1) :
    eddingtonTensor v 0 0 = eddingtonFactor ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp only [eddingtonTensor_zero, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one, norm_zero, eddingtonFactor_zero]
  · have hnorm : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hv0 : v.ofLp 0 ≠ 0 := fun h ↦ hv (by ext i; fin_cases i; simpa using h)
    simp only [eddingtonTensor_apply, eddingtonTensorWith_apply, ↓reduceIte, mul_one]
    rw [hnorm]
    field_simp [hv0]; ring

/-- The Eddington tensor `eddingtonTensor v` is symmetric in every dimension `d`. -/
theorem isSymm_eddingtonTensor {d : ℕ} (v : Vec d) : (eddingtonTensor v).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [eddingtonTensor_apply, eddingtonTensorWith_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]; ring

/-- In dimension `d = 3`, `eddingtonTensor v` has unit trace. -/
theorem trace_eddingtonTensor_fin_three (v : Vec 3) :
    (eddingtonTensor v).trace = 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [eddingtonTensor_zero, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  · have hn2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have htr : (Matrix.of fun i j : Fin 3 ↦ v.ofLp i * v.ofLp j).trace = ‖v‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ (sq (v.ofLp i)).symm
    rw [eddingtonTensor_def, eddingtonTensorWith_def, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, htr, smul_eq_mul, smul_eq_mul]
    field_simp [hn2]; ring

/-- Levermore second-moment closure `ψ⁽²⁾(u) = u₀ D(u₁ / u₀)`. -/
@[nolint defsWithUnderscore]
def secondMomentClosure {d : ℕ} (u : State d) : Matrix (Fin d) (Fin d) ℝ :=
  u.1 • eddingtonTensor (u.1⁻¹ • u.2)

/-- Unfolding lemma for `secondMomentClosure`. -/
theorem secondMomentClosure_def {d : ℕ} (u : State d) :
    secondMomentClosure u = u.1 • eddingtonTensor (u.1⁻¹ • u.2) := by rfl

@[simp, grind =]
theorem secondMomentClosure_apply {d : ℕ} (u : State d) (i j : Fin d) :
    secondMomentClosure u i j = u.1 * eddingtonTensor (u.1⁻¹ • u.2) i j := by rfl

/-- `secondMomentClosure u` is symmetric for every state `u`. -/
theorem isSymm_secondMomentClosure {d : ℕ} (u : State d) :
    (secondMomentClosure u).IsSymm := by
  rw [secondMomentClosure_def]; exact (isSymm_eddingtonTensor _).smul u.1

/-- `secondMomentClosure` is positively homogeneous of degree `1`. -/
theorem secondMomentClosure_smul {d : ℕ} {c : ℝ} (hc : 0 < c) (u : State d) :
    secondMomentClosure (c • u) = c • secondMomentClosure u := by
  rw [secondMomentClosure_def, secondMomentClosure_def]
  have h2 : (c * u.1)⁻¹ • (c • u.2) = u.1⁻¹ • u.2 := by
    rw [smul_smul]; congr 1; field_simp [hc.ne']
  change (c * u.1) • eddingtonTensor ((c * u.1)⁻¹ • (c • u.2)) = _
  rw [h2, mul_smul]

/-- In dimension `d = 3`, `(secondMomentClosure u).trace = u.1`. -/
theorem trace_secondMomentClosure_fin_three (u : State 3) :
    (secondMomentClosure u).trace = u.1 := by
  rw [secondMomentClosure_def, Matrix.trace_smul, trace_eddingtonTensor_fin_three,
    smul_eq_mul, mul_one]

/-- Directional `M₁` flux `f(u) · n = (⟪u₁, n⟫, ψ⁽²⁾(u) n)`. -/
@[nolint defsWithUnderscore]
def m1Flux {d : ℕ} (u : State d) (n : Vec d) : State d :=
  (⟪u.2, n⟫_ℝ, WithLp.toLp 2 (secondMomentClosure u *ᵥ n.ofLp))

/-- Unfolding lemma for `m1Flux`. -/
theorem m1Flux_def {d : ℕ} (u : State d) (n : Vec d) :
    m1Flux u n = (⟪u.2, n⟫_ℝ, WithLp.toLp 2 (secondMomentClosure u *ᵥ n.ofLp)) := by rfl

@[simp, grind =]
theorem m1Flux_fst {d : ℕ} (u : State d) (n : Vec d) :
    (m1Flux u n).1 = ⟪u.2, n⟫_ℝ := by rfl

@[simp, grind =]
theorem m1Flux_snd {d : ℕ} (u : State d) (n : Vec d) :
    (m1Flux u n).2 = WithLp.toLp 2 (secondMomentClosure u *ᵥ n.ofLp) := by rfl

/-- Additivity of `m1Flux` in the direction `n`. -/
theorem m1Flux_add_right {d : ℕ} (u : State d) (n₁ n₂ : Vec d) :
    m1Flux u (n₁ + n₂) = m1Flux u n₁ + m1Flux u n₂ := by
  refine Prod.ext (by simp [inner_add_right]) ?_
  ext i; simp [Matrix.mulVec_add]

/-- Scalar homogeneity of `m1Flux` in the direction `n`. -/
theorem m1Flux_smul_right {d : ℕ} (u : State d) (c : ℝ) (n : Vec d) :
    m1Flux u (c • n) = c • m1Flux u n := by
  refine Prod.ext (by simp [inner_smul_right]) ?_
  ext i; simp [Matrix.mulVec_smul]

/-- Positive homogeneity of `m1Flux` in the state `u`. -/
theorem m1Flux_smul_state {d : ℕ} {c : ℝ} (hc : 0 < c) (u : State d) (n : Vec d) :
    m1Flux (c • u) n = c • m1Flux u n := by
  refine Prod.ext ?_ ?_
  · simp only [m1Flux_fst]
    change ⟪c • u.2, n⟫_ℝ = c * ⟪u.2, n⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real]
  · ext i; simp [secondMomentClosure_smul hc, Matrix.smul_mulVec]

/-- Explicit 1D evaluation of `m1Flux`. -/
theorem m1Flux_fin_one (u : State 1) (n : Vec 1) :
    m1Flux u n =
      (u.2.ofLp 0 * n.ofLp 0,
        WithLp.toLp 2 (fun _ ↦ u.1 * eddingtonFactor ‖u.1⁻¹ • u.2‖ * n.ofLp 0)) := by
  refine Prod.ext ?_ ?_
  · simp only [m1Flux_fst, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
      conj_trivial]; ring
  · ext i
    fin_cases i
    simp only [m1Flux_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      secondMomentClosure_apply]
    change u.1 * eddingtonTensor (u.1⁻¹ • u.2) 0 0 * n.ofLp 0 = _
    rw [eddingtonTensor_fin_one]

/-! ### 4b. Levermore 3D Second-Moment Realizability and `d`-Dimensional Projection -/

private lemma integral_inv_one_sub_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ)
    (hk : 1 ≤ k) :
    ∫ t in (-1 : ℝ)..1, ((1 - r * t) ^ (k + 1))⁻¹ =
      ((k : ℝ) * r)⁻¹ * (((1 - r) ^ k)⁻¹ - ((1 + r) ^ k)⁻¹) := by
  let F : ℝ → ℝ := fun t ↦ ((k : ℝ) * r)⁻¹ * (((1 - r * t) ^ k)⁻¹)
  have hpos : ∀ t ∈ uIcc (-1 : ℝ) 1, 0 < 1 - r * t := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    nlinarith [ht.1, ht.2]
  have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (((1 - r * t) ^ (k + 1))⁻¹) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x ↦ 1 - r * x) (0 - r * 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul r)
    rw [zero_sub, mul_one] at h1
    have h2 : HasDerivAt (fun x ↦ (1 - r * x) ^ k)
        ((k : ℝ) * (1 - r * t) ^ (k - 1) * (-r)) t := h1.pow k
    have h3 := h2.inv (pow_ne_zero k (hpos t ht).ne')
    have h4 := h3.const_mul (((k : ℝ) * r)⁻¹)
    convert h4 using 1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht0 : 1 - r * t ≠ 0 := (hpos t ht).ne'
    have hpow_split : (1 - r * t) ^ k = (1 - r * t) ^ (k - 1) * (1 - r * t) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hkp1 : (1 - r * t) ^ (k + 1) = (1 - r * t) ^ (k - 1) * (1 - r * t) ^ 2 := by
      rw [← pow_add, show (k - 1) + 2 = k + 1 by omega]
    rw [hpow_split, hkp1]
    field_simp [hk0, hr0.ne', pow_ne_zero (k - 1) ht0, ht0]
  have hint : IntervalIntegrable (fun t ↦ ((1 - r * t) ^ (k + 1))⁻¹) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_
    exact pow_ne_zero _ (hpos t (by simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_neg, sub_neg_eq_add]; ring

private lemma integral_levermore_one_sub_moments {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ t in (-1 : ℝ)..1, ((1 - r * t) ^ 4)⁻¹ = 2 * (3 + r ^ 2) / (3 * (1 - r ^ 2) ^ 3)) ∧
    (∫ t in (-1 : ℝ)..1, t * ((1 - r * t) ^ 4)⁻¹ = 8 * r / (3 * (1 - r ^ 2) ^ 3)) ∧
    (∫ t in (-1 : ℝ)..1, t ^ 2 * ((1 - r * t) ^ 4)⁻¹ =
      2 * (1 + 3 * r ^ 2) / (3 * (1 - r ^ 2) ^ 3)) := by
  have hm1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hp1 : 1 + r ≠ 0 := by linarith
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < 1 - r * t := fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hint_pow : ∀ m : ℕ,
      IntervalIntegrable (fun t ↦ ((1 - r * t) ^ m)⁻¹) volume (-1) 1 := fun m ↦
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
        fun t ht ↦ pow_ne_zero _ (hpos t ht).ne')
  have hJ2 : ∫ t in (-1 : ℝ)..1, ((1 - r * t) ^ 2)⁻¹ = 2 / (1 - r ^ 2) :=
    (integral_inv_one_sub_mul_pow hr0 hr1 1 le_rfl).trans
      (by norm_num; field_simp [hr0.ne', hm1, hp1, h1r2]; ring)
  have hJ3 : ∫ t in (-1 : ℝ)..1, ((1 - r * t) ^ 3)⁻¹ = 2 / (1 - r ^ 2) ^ 2 :=
    (integral_inv_one_sub_mul_pow hr0 hr1 2 (by omega)).trans
      (by norm_num; field_simp [hr0.ne', hm1, hp1, h1r2]; ring)
  have hI0 : ∫ t in (-1 : ℝ)..1, ((1 - r * t) ^ 4)⁻¹ =
      2 * (3 + r ^ 2) / (3 * (1 - r ^ 2) ^ 3) :=
    (integral_inv_one_sub_mul_pow hr0 hr1 3 (by omega)).trans
      (by norm_num; field_simp [hr0.ne', hm1, hp1, h1r2]; ring)
  have hI1 : ∫ t in (-1 : ℝ)..1, t * ((1 - r * t) ^ 4)⁻¹ =
      8 * r / (3 * (1 - r ^ 2) ^ 3) := by
    have hrew : (fun t : ℝ ↦ t * ((1 - r * t) ^ 4)⁻¹) =
        fun t ↦ r⁻¹ * (((1 - r * t) ^ 4)⁻¹ - ((1 - r * t) ^ 3)⁻¹) := by
      ext t; by_cases ht : 1 - r * t = 0 <;> [simp [ht]; (field_simp [hr0.ne', ht]; ring)]
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_pow 4) (hint_pow 3), hI0, hJ3]
    field_simp [hr0.ne', h1r2]; ring
  have hI2 : ∫ t in (-1 : ℝ)..1, t ^ 2 * ((1 - r * t) ^ 4)⁻¹ =
      2 * (1 + 3 * r ^ 2) / (3 * (1 - r ^ 2) ^ 3) := by
    have hrew : (fun t : ℝ ↦ t ^ 2 * ((1 - r * t) ^ 4)⁻¹) =
        fun t ↦ (r ^ 2)⁻¹ * ((((1 - r * t) ^ 4)⁻¹ - 2 * ((1 - r * t) ^ 3)⁻¹) +
          ((1 - r * t) ^ 2)⁻¹) := by
      ext t; by_cases ht : 1 - r * t = 0 <;> [simp [ht]; (field_simp [hr0.ne', ht]; ring)]
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hint_pow 4).sub ((hint_pow 3).const_mul 2)) (hint_pow 2),
      intervalIntegral.integral_sub (hint_pow 4) ((hint_pow 3).const_mul 2),
      intervalIntegral.integral_const_mul, hI0, hJ3, hJ2]
    field_simp [hr0.ne', h1r2]; ring
  exact ⟨hI0, hI1, hI2⟩

private lemma secondMoment_zonal_identity {e : Vec 3} (he : ‖e‖ = 1)
    {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hψ_int : Integrable ψ (KineticTransport.sphereMeasure 3))
    (hinv : ∀ {ν : Vec 3} (hν : ‖ν‖ = 1), ⟪e, ν⟫_ℝ = 0 →
      ∀ Ω : KineticTransport.UnitSphere 3, ψ (KineticTransport.sphereReflectionMap hν Ω) = ψ Ω)
    {m0 χ : ℝ} (hm0 : ∫ Ω, ψ Ω ∂KineticTransport.sphereMeasure 3 = m0)
    (hpar : ∫ Ω, ψ Ω * ⟪e, Ω.1⟫_ℝ ^ 2 ∂KineticTransport.sphereMeasure 3 = m0 * χ) :
    secondMoment ψ = m0 • eddingtonTensorWith χ e := by
  set μ := KineticTransport.sphereMeasure 3
  let B : Vec 3 → Vec 3 → ℝ := fun v₁ v₂ ↦
    ∫ Ω : KineticTransport.UnitSphere 3, ψ Ω * ⟪v₁, Ω.1⟫_ℝ * ⟪v₂, Ω.1⟫_ℝ ∂μ
  have hB_int : ∀ v₁ v₂ : Vec 3,
      Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ ψ Ω * ⟪v₁, Ω.1⟫_ℝ * ⟪v₂, Ω.1⟫_ℝ) μ :=
    fun v₁ v₂ ↦ (hψ_int.norm.const_mul (‖v₁‖ * ‖v₂‖)).mono'
      ((hψ_int.aestronglyMeasurable.mul
        (continuous_const.inner continuous_subtype_val).aestronglyMeasurable).mul
        (continuous_const.inner continuous_subtype_val).aestronglyMeasurable)
      (ae_of_all _ fun Ω ↦ by
        have hb1 := (abs_real_inner_le_norm v₁ Ω.1).trans
          (by rw [mem_sphere_zero_iff_norm.mp Ω.2, mul_one])
        have hb2 := (abs_real_inner_le_norm v₂ Ω.1).trans
          (by rw [mem_sphere_zero_iff_norm.mp Ω.2, mul_one])
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, mul_assoc]
        calc |ψ Ω| * (|⟪v₁, Ω.1⟫_ℝ| * |⟪v₂, Ω.1⟫_ℝ|)
            ≤ |ψ Ω| * (‖v₁‖ * ‖v₂‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (abs_nonneg _) (norm_nonneg _))
                (abs_nonneg _)
          _ = ‖v₁‖ * ‖v₂‖ * |ψ Ω| := by ring)
  have horth_fam : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 ↦ e)) :=
    ⟨fun _ ↦ he, fun {i j} hij ↦ absurd (Subtype.ext (i.2.trans j.2.symm)) hij⟩
  obtain ⟨b, hb0⟩ := horth_fam.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb_e : b 0 = e := hb0 0 (mem_singleton 0)
  have hb_unit : ∀ k : Fin 3, ‖b k‖ = 1 := b.orthonormal.1
  have hb_orth : ∀ {k l : Fin 3}, k ≠ l → ⟪b k, b l⟫_ℝ = 0 := fun hkl ↦ b.orthonormal.2 hkl
  have hB_off : ∀ {k l : Fin 3}, k ≠ l → B (b k) (b l) = 0 := by
    intro k l hkl
    have h_case : ∀ {p q : Fin 3}, p ≠ q → p ≠ 0 → B (b q) (b p) = 0 := fun {p q} hpq hp0 ↦ by
      have hν : ‖b p‖ = 1 := hb_unit p
      have heν : ⟪e, b p⟫_ℝ = 0 := by rw [← hb_e]; exact hb_orth hp0.symm
      have hqν : ⟪b q, b p⟫_ℝ = 0 := hb_orth hpq.symm
      have hcomp := integral_comp_sphereReflectionMap hν
        (fun Ω ↦ ψ Ω * ⟪b q, Ω.1⟫_ℝ * ⟪b p, Ω.1⟫_ℝ)
      have hneg : ∀ Ω : KineticTransport.UnitSphere 3,
          ψ (KineticTransport.sphereReflectionMap hν Ω) *
            ⟪b q, (KineticTransport.sphereReflectionMap hν Ω).1⟫_ℝ *
            ⟪b p, (KineticTransport.sphereReflectionMap hν Ω).1⟫_ℝ =
              -(ψ Ω * ⟪b q, Ω.1⟫_ℝ * ⟪b p, Ω.1⟫_ℝ) := fun Ω ↦ by
        rw [hinv hν heν Ω, inner_coe_sphereReflectionMap_eq_of_orth hν hqν Ω,
          KineticTransport.coe_sphereReflectionMap_apply,
          real_inner_comm (KineticTransport.sphereReflection (b p) Ω) (b p),
          KineticTransport.inner_sphereReflection_self hν Ω, real_inner_comm (b p) Ω.1]
        ring
      simp_rw [hneg, integral_neg] at hcomp
      change _ = B (b q) (b p) at hcomp
      linarith
    by_cases hl0 : l = 0
    · subst hl0
      have hsym : B (b k) (b 0) = B (b 0) (b k) :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
      rw [hsym]; exact h_case hkl hkl
    · exact h_case hkl.symm hl0
  have hB_12 : B (b 1) (b 1) = B (b 2) (b 2) := by
    have h12_ne : b 1 ≠ b 2 := fun h ↦ absurd (b.toBasis.injective h) (by decide)
    let ν : Vec 3 := ‖b 1 - b 2‖⁻¹ • (b 1 - b 2)
    have hν : ‖ν‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr h12_ne)
    have heν : ⟪e, ν⟫_ℝ = 0 := by
      rw [← hb_e, inner_smul_right, inner_sub_right, hb_orth (by decide), hb_orth (by decide),
        sub_zero, mul_zero]
    have hcomp := integral_comp_sphereReflectionMap hν
      (fun Ω ↦ ψ Ω * ⟪b 1, Ω.1⟫_ℝ * ⟪b 1, Ω.1⟫_ℝ)
    have huR : ∀ Ω : KineticTransport.UnitSphere 3,
        ⟪b 1, (KineticTransport.sphereReflectionMap hν Ω).1⟫_ℝ = ⟪b 2, Ω.1⟫_ℝ := fun Ω ↦ by
      rw [KineticTransport.coe_sphereReflectionMap_apply, KineticTransport.sphereReflection_def,
        inner_sub_right, inner_smul_right]
      have hdiff_sq : 2 * ⟪b 1, b 1 - b 2⟫_ℝ = ‖b 1 - b 2‖ ^ 2 := by
        rw [norm_sub_sq_real, hb_unit 1, hb_unit 2, inner_sub_right, real_inner_self_eq_norm_sq,
          hb_unit 1]; ring
      have hn12 : ‖b 1 - b 2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h12_ne)
      simp only [ν, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hcalc : 2 * (‖b 1 - b 2‖⁻¹ * ⟪b 1 - b 2, Ω.1⟫_ℝ) *
          (‖b 1 - b 2‖⁻¹ * ⟪b 1, b 1 - b 2⟫_ℝ) =
          ((2 * ⟪b 1, b 1 - b 2⟫_ℝ) / ‖b 1 - b 2‖ ^ 2) * ⟪b 1 - b 2, Ω.1⟫_ℝ := by ring
      rw [hcalc, hdiff_sq, div_self (pow_ne_zero 2 hn12), one_mul, inner_sub_left]; ring
    rw [show B (b 1) (b 1) = _ from hcomp.symm]
    exact integral_congr_ae (ae_of_all _ fun Ω ↦ by dsimp only; rw [hinv hν heν Ω, huR Ω])
  have hB_00 : B (b 0) (b 0) = m0 * χ := by
    rw [hb_e]
    exact (integral_congr_ae (ae_of_all _ fun _ ↦ by ring)).trans hpar
  have hB_11 : B (b 1) (b 1) = m0 * ((1 - χ) / 2) := by
    have htr : B (b 0) (b 0) + B (b 1) (b 1) + B (b 2) (b 2) = m0 := by
      rw [← Fin.sum_univ_three (fun k ↦ B (b k) (b k)), ← hm0,
        ← integral_finsetSum _ (fun k _ ↦ hB_int (b k) (b k))]
      refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
      change ∑ k : Fin 3, ψ Ω * ⟪b k, Ω.1⟫_ℝ * ⟪b k, Ω.1⟫_ℝ = ψ Ω
      have hparseval : ∑ k : Fin 3, ⟪b k, Ω.1⟫_ℝ * ⟪b k, Ω.1⟫_ℝ = 1 := by
        have h := b.sum_inner_mul_inner Ω.1 Ω.1
        simpa [real_inner_comm, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp Ω.2] using h
      rw [show (∑ k : Fin 3, ψ Ω * ⟪b k, Ω.1⟫_ℝ * ⟪b k, Ω.1⟫_ℝ) =
          ψ Ω * ∑ k : Fin 3, ⟪b k, Ω.1⟫_ℝ * ⟪b k, Ω.1⟫_ℝ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hparseval, mul_one]
    linarith [hB_00, hB_12]
  ext i j
  let ei : Vec 3 := EuclideanSpace.single i 1
  let ej : Vec 3 := EuclideanSpace.single j 1
  have hij : secondMoment ψ i j = B ei ej := by
    simp only [secondMoment_apply, B, ei, ej, EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  have hexp : B ei ej = ∑ k : Fin 3, ∑ l : Fin 3,
      ⟪b k, ei⟫_ℝ * ⟪b l, ej⟫_ℝ * B (b k) (b l) := by
    have hpt : ∀ Ω : KineticTransport.UnitSphere 3,
        ψ Ω * ⟪ei, Ω.1⟫_ℝ * ⟪ej, Ω.1⟫_ℝ =
          ∑ k : Fin 3, ∑ l : Fin 3,
            (⟪b k, ei⟫_ℝ * ⟪b l, ej⟫_ℝ) * (ψ Ω * ⟪b k, Ω.1⟫_ℝ * ⟪b l, Ω.1⟫_ℝ) := fun Ω ↦ by
      have h1 : ⟪ei, Ω.1⟫_ℝ = ∑ k : Fin 3, ⟪b k, ei⟫_ℝ * ⟪b k, Ω.1⟫_ℝ := by
        simpa [real_inner_comm] using (b.sum_inner_mul_inner ei Ω.1).symm
      have h2 : ⟪ej, Ω.1⟫_ℝ = ∑ l : Fin 3, ⟪b l, ej⟫_ℝ * ⟪b l, Ω.1⟫_ℝ := by
        simpa [real_inner_comm] using (b.sum_inner_mul_inner ej Ω.1).symm
      change ψ Ω * ⟪ei, Ω.1⟫_ℝ * ⟪ej, Ω.1⟫_ℝ =
        ∑ k : Fin 3, ∑ l : Fin 3,
          (⟪b k, ei⟫_ℝ * ⟪b l, ej⟫_ℝ) * (ψ Ω * ⟪b k, Ω.1⟫_ℝ * ⟪b l, Ω.1⟫_ℝ)
      rw [h1, h2]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    dsimp only [B]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ (hB_int (b k) (b l)).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (hB_int (b k) (b l)).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  have hdiag : ∑ k : Fin 3, ∑ l : Fin 3, ⟪b k, ei⟫_ℝ * ⟪b l, ej⟫_ℝ * B (b k) (b l) =
      ∑ k : Fin 3, ⟪b k, ei⟫_ℝ * ⟪b k, ej⟫_ℝ * B (b k) (b k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by rw [hB_off hlk.symm, mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  have hparseval_ij : ∑ k : Fin 3, ⟪b k, ei⟫_ℝ * ⟪b k, ej⟫_ℝ = ⟪ei, ej⟫_ℝ := by
    simpa [real_inner_comm] using b.sum_inner_mul_inner ei ej
  rw [hij, hexp, hdiag, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hparseval_ij
  rw [hB_00, ← hB_12, hB_11, hb_e]
  have hei0 : ⟪e, ei⟫_ℝ = e.ofLp i := by simp [ei, EuclideanSpace.inner_single_right]
  have hej0 : ⟪e, ej⟫_ℝ = e.ofLp j := by simp [ej, EuclideanSpace.inner_single_right]
  have heij : ⟪ei, ej⟫_ℝ = if i = j then 1 else 0 := by
    simp [ei, ej, EuclideanSpace.inner_single_left, PiLp.single_apply]
  rw [hb_e, hei0, hej0, heij] at hparseval_ij
  rw [hei0, hej0]
  simp only [Matrix.smul_apply, eddingtonTensorWith_apply, smul_eq_mul, he, one_pow, div_one]
  linear_combination (m0 * ((1 - χ) / 2)) * hparseval_ij

/-- Levermore second-moment realizability on `S²`: every state `u ∈ realizableSet 3` is realized
(both first and second moments) by a nonnegative `L²(S²)` distribution with positive `L¹` norm. -/
theorem exists_memLp_secondMoment_eq_closure {u : State 3} (hu : u ∈ realizableSet 3) :
    ∃ ψ : KineticTransport.UnitSphere 3 → ℝ,
      MemLp ψ 2 (KineticTransport.sphereMeasure 3) ∧
      (∀ Ω, 0 ≤ ψ Ω) ∧
      (0 < ∫ Ω, |ψ Ω| ∂KineticTransport.sphereMeasure 3) ∧
      momentState ψ = u ∧
      secondMoment ψ = secondMomentClosure u := by
  set μ := KineticTransport.sphereMeasure 3
  rw [mem_realizableSet] at hu
  by_cases hu2 : u.2 = 0
  · let ψ : KineticTransport.UnitSphere 3 → ℝ := fun _ ↦ u.1 / (4 * Real.pi)
    have hψ_nn : ∀ Ω, 0 ≤ ψ Ω := fun _ ↦ div_nonneg hu.1.le (by positivity)
    have harea : μ.real univ = 4 * Real.pi := by
      rw [← KineticTransport.sphereArea_def, KineticTransport.sphereArea_three]
    have hm0 : KineticTransport.sphereZerothMoment ψ = u.1 := by
      rw [KineticTransport.sphereZerothMoment_def, integral_const, smul_eq_mul, harea]
      field_simp [Real.pi_ne_zero]
    have hm1 : KineticTransport.sphereFirstMoment ψ = 0 := by
      rw [KineticTransport.sphereFirstMoment_def]
      simp_rw [show ∀ Ω : KineticTransport.UnitSphere 3,
          ψ Ω • Ω.1 = (u.1 / (4 * Real.pi)) • Ω.1 from fun _ ↦ rfl]
      rw [integral_smul, integral_unitSphere_val_eq_zero, smul_zero]
    have hm2 : secondMoment ψ = secondMomentClosure u := by
      ext i j
      rw [secondMoment_apply, secondMomentClosure_apply]
      have hcoord := KineticTransport.integral_sphere_coord_mul_coord (by omega : 1 ≤ 3) i j
      rw [KineticTransport.sphereArea_three] at hcoord
      have hrew : ∫ Ω, ψ Ω * Ω.1.ofLp i * Ω.1.ofLp j ∂μ =
          (u.1 / (4 * Real.pi)) * ∫ Ω, Ω.1.ofLp i * Ω.1.ofLp j ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [ψ]; ring)
      rw [hrew, hcoord, show u.1⁻¹ • u.2 = 0 by simp [hu2], eddingtonTensor_zero]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> [field_simp [Real.pi_ne_zero]; simp]
      ring
    refine ⟨ψ, memLp_const _, hψ_nn, ?_, Prod.ext hm0 (hm1.trans hu2.symm), hm2⟩
    rw [show (fun Ω ↦ |ψ Ω|) = ψ from funext fun Ω ↦ abs_of_nonneg (hψ_nn Ω),
      ← KineticTransport.sphereZerothMoment_def, hm0]
    exact hu.1
  · let e : Vec 3 := ‖u.2‖⁻¹ • u.2
    have he : ‖e‖ = 1 := norm_smul_inv_norm hu2
    set f : ℝ := ‖u.2‖ / u.1
    have hf0 : 0 < f := div_pos (norm_pos_iff.mpr hu2) hu.1
    have hf1 : f < 1 := (div_lt_one hu.1).mpr hu.2
    set s : ℝ := Real.sqrt (4 - 3 * f ^ 2)
    have hs_sq : s ^ 2 = 4 - 3 * f ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs_gt1 : 1 < s := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
    set r : ℝ := 3 * f / (2 + s)
    have hr0 : 0 < r := div_pos (by positivity) (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    set a : ℝ := u.1 * 3 * (1 - r ^ 2) ^ 3 / (4 * Real.pi * (3 + r ^ 2))
    have ha_pos : 0 < a := by
      have hnum : 0 < u.1 * 3 * (1 - r ^ 2) ^ 3 :=
        mul_pos (mul_pos hu.1 (by norm_num)) (pow_pos (by nlinarith) 3)
      exact div_pos hnum (by positivity)
    let g : ℝ → ℝ := fun t ↦ a * ((1 - r * t) ^ 4)⁻¹
    let ψ : KineticTransport.UnitSphere 3 → ℝ := fun Ω ↦ g ⟪e, Ω.1⟫_ℝ
    have hdenom_pos : ∀ Ω : KineticTransport.UnitSphere 3, 0 < 1 - r * ⟪e, Ω.1⟫_ℝ := fun Ω ↦ by
      have hle := (abs_real_inner_le_norm e Ω.1).trans
        (by rw [he, mem_sphere_zero_iff_norm.mp Ω.2, mul_one])
      rcases abs_le.mp hle with ⟨hl, hr'⟩; nlinarith
    have hψ_cont : Continuous ψ :=
      continuous_const.mul (Continuous.inv₀
        ((continuous_const.sub (continuous_const.mul
          (continuous_const.inner continuous_subtype_val))).pow 4)
        fun Ω ↦ pow_ne_zero 4 (hdenom_pos Ω).ne')
    have hψ_Lp : MemLp ψ 2 μ :=
      hψ_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hψ_int : Integrable ψ μ := hψ_Lp.integrable one_le_two
    have hψ_nn : ∀ Ω, 0 ≤ ψ Ω := fun Ω ↦
      mul_nonneg ha_pos.le (inv_nonneg.mpr (pow_nonneg (hdenom_pos Ω).le 4))
    have hI := integral_levermore_one_sub_moments hr0 hr1
    have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
    have h3r2 : 3 + r ^ 2 = 12 / (2 + s) := by
      have h2s : 2 + s ≠ 0 := by linarith
      dsimp only [r]; field_simp [h2s]; nlinarith [hs_sq]
    have hg_int : ∀ k : ℕ, IntervalIntegrable (fun t ↦ g t * t ^ k) volume (-1) 1 := fun k ↦
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
        ((ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀
          (Continuous.continuousOn (by fun_prop)) fun t ht ↦
            pow_ne_zero 4 (by nlinarith [ht.1, ht.2]))).mul
          (Continuous.continuousOn (by fun_prop)))
    let hpe : KineticTransport.UnitSphere 3 := ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
    have hzonal : ∀ k : ℕ, ∫ Ω, ψ Ω * ⟪e, Ω.1⟫_ℝ ^ k ∂μ =
        2 * Real.pi * ∫ t in (-1 : ℝ)..1, g t * t ^ k := fun k ↦ by
      dsimp only [μ]
      rw [KineticTransport.sphereMeasure_def]
      exact MvPolynomial.integral_toSphere_comp_inner_fin_three hpe (hg_int k)
    have hm0 : ∫ Ω, ψ Ω ∂μ = u.1 := by
      have hz0 := hzonal 0
      simp only [pow_zero, mul_one] at hz0
      rw [hz0]; simp_rw [g]; rw [intervalIntegral.integral_const_mul, hI.1]
      dsimp only [a]
      field_simp [Real.pi_ne_zero, h1r2, show 3 + r ^ 2 ≠ 0 by positivity]
      ring
    have hpar1 : ∫ Ω, ψ Ω * ⟪e, Ω.1⟫_ℝ ∂μ = ‖u.2‖ := by
      have hz1 := hzonal 1
      simp only [pow_one] at hz1
      rw [hz1]; simp_rw [g, mul_assoc]
      rw [intervalIntegral.integral_const_mul,
        show (fun t : ℝ ↦ ((1 - r * t) ^ 4)⁻¹ * t) = fun t ↦ t * ((1 - r * t) ^ 4)⁻¹ from
          funext fun _ ↦ mul_comm _ _, hI.2.1]
      have h4r : 4 * r / (3 + r ^ 2) = f := by
        rw [h3r2]; dsimp only [r]
        have h2s : 2 + s ≠ 0 := by linarith
        field_simp [h2s]; ring
      have halg : 2 * (Real.pi * (a * (8 * r / (3 * (1 - r ^ 2) ^ 3)))) =
          u.1 * (4 * r / (3 + r ^ 2)) := by
        dsimp only [a]
        field_simp [Real.pi_ne_zero, h1r2, show 3 + r ^ 2 ≠ 0 by positivity]; ring
      rw [halg, h4r]
      exact mul_div_cancel₀ _ hu.1.ne'
    have hinv : ∀ {ν : Vec 3} (hν : ‖ν‖ = 1), ⟪e, ν⟫_ℝ = 0 →
        ∀ Ω : KineticTransport.UnitSphere 3,
          ψ (KineticTransport.sphereReflectionMap hν Ω) = ψ Ω :=
      fun hν heν Ω ↦ by dsimp only [ψ]; rw [inner_coe_sphereReflectionMap_eq_of_orth hν heν Ω]
    have hm1 : KineticTransport.sphereFirstMoment ψ = u.2 := by
      rw [sphereFirstMoment_eq_smul_of_reflection_inv he hψ_int hinv,
        KineticTransport.inner_sphereFirstMoment hψ_int e,
        show ∫ Ω, ψ Ω * ⟪Ω.1, e⟫_ℝ ∂μ = ∫ Ω, ψ Ω * ⟪e, Ω.1⟫_ℝ ∂μ from
          integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_comm]),
        hpar1]
      simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu2)]
    have hpar2 : ∫ Ω, ψ Ω * ⟪e, Ω.1⟫_ℝ ^ 2 ∂μ = u.1 * eddingtonFactor f := by
      rw [hzonal 2]; simp_rw [g, mul_assoc]
      rw [intervalIntegral.integral_const_mul,
        show (fun t : ℝ ↦ ((1 - r * t) ^ 4)⁻¹ * t ^ 2) = fun t ↦ t ^ 2 * ((1 - r * t) ^ 4)⁻¹ from
          funext fun _ ↦ mul_comm _ _, hI.2.2]
      have hχ : (1 + 3 * r ^ 2) / (3 + r ^ 2) = eddingtonFactor f := by
        rw [eddingtonFactor_eq_sub (by nlinarith), h3r2]
        have h2s : 2 + s ≠ 0 := by linarith
        have hr2_eq : r ^ 2 = 3 * (2 - s) / (2 + s) := by
          dsimp only [r]; field_simp [h2s]; nlinarith [hs_sq]
        rw [hr2_eq]; field_simp [h2s]; ring
      have halg : 2 * (Real.pi * (a * (2 * (1 + 3 * r ^ 2) / (3 * (1 - r ^ 2) ^ 3)))) =
          u.1 * ((1 + 3 * r ^ 2) / (3 + r ^ 2)) := by
        dsimp only [a]
        field_simp [Real.pi_ne_zero, h1r2, show 3 + r ^ 2 ≠ 0 by positivity]; ring
      rw [halg, hχ]
    have hm2 : secondMoment ψ = secondMomentClosure u := by
      rw [secondMoment_zonal_identity he hψ_int hinv hm0 hpar2]
      ext i j
      have hnorm_v : ‖u.1⁻¹ • u.2‖ = f := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.1.le), inv_mul_eq_div]
      have he_eq : e = ‖u.1⁻¹ • u.2‖⁻¹ • (u.1⁻¹ • u.2) := by
        rw [hnorm_v]; simp only [e, f, inv_div, smul_smul]
        congr 1; field_simp [hu.1.ne', norm_ne_zero_iff.mpr hu2]
      simp only [Matrix.smul_apply, eddingtonTensorWith_apply, secondMomentClosure_apply,
        eddingtonTensor_apply, smul_eq_mul, hnorm_v, he, one_pow, div_one]
      have hv_div : (u.1⁻¹ • u.2).ofLp i * (u.1⁻¹ • u.2).ofLp j / f ^ 2 =
          e.ofLp i * e.ofLp j := by
        have hij : (‖u.1⁻¹ • u.2‖⁻¹ • (u.1⁻¹ • u.2)).ofLp i *
            (‖u.1⁻¹ • u.2‖⁻¹ • (u.1⁻¹ • u.2)).ofLp j = e.ofLp i * e.ofLp j := by rw [← he_eq]
        rw [← hij, hnorm_v]
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [pow_ne_zero 2 hf0.ne']
      have hmul_div : (3 * eddingtonFactor f - 1) / 2 / f ^ 2 *
            ((u.1⁻¹ • u.2).ofLp i * (u.1⁻¹ • u.2).ofLp j) =
          (3 * eddingtonFactor f - 1) / 2 *
            ((u.1⁻¹ • u.2).ofLp i * (u.1⁻¹ • u.2).ofLp j / f ^ 2) := by ring
      rw [hmul_div, hv_div]
    have hm0_state : (momentState ψ).1 = u.1 := by
      rw [momentState_fst, KineticTransport.sphereZerothMoment_def]; exact hm0
    refine ⟨ψ, hψ_Lp, hψ_nn, ?_, Prod.ext hm0_state hm1, hm2⟩
    rw [show (fun Ω ↦ |ψ Ω|) = ψ from funext fun Ω ↦ abs_of_nonneg (hψ_nn Ω), hm0]
    exact hu.1

/-- Canonical isometric embedding `ℝᵈ → ℝ³` zero-padding coordinates `i ≥ d`. -/
@[nolint defsWithUnderscore]
def liftVec3 {d : ℕ} (v : Vec d) : Vec 3 :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if h : i.1 < d then v.ofLp ⟨i.1, h⟩ else 0)

/-- Unfolding lemma for `liftVec3`. -/
theorem liftVec3_def {d : ℕ} (v : Vec d) :
    liftVec3 v = WithLp.toLp 2 (fun i : Fin 3 ↦ if h : i.1 < d then v.ofLp ⟨i.1, h⟩ else 0) :=
  by rfl

@[simp, grind =]
theorem liftVec3_apply {d : ℕ} (v : Vec d) (i : Fin 3) :
    (liftVec3 v).ofLp i = if h : i.1 < d then v.ofLp ⟨i.1, h⟩ else 0 := by rfl

/-- Coordinate projection `ℝ³ → ℝᵈ` keeping coordinates `i < 3`. -/
@[nolint defsWithUnderscore]
def projVec3 {d : ℕ} (w : Vec 3) : Vec d :=
  WithLp.toLp 2 (fun i : Fin d ↦ if h : i.1 < 3 then w.ofLp ⟨i.1, h⟩ else 0)

/-- Unfolding lemma for `projVec3`. -/
theorem projVec3_def {d : ℕ} (w : Vec 3) :
    projVec3 (d := d) w =
      WithLp.toLp 2 (fun i : Fin d ↦ if h : i.1 < 3 then w.ofLp ⟨i.1, h⟩ else 0) := by rfl

@[simp, grind =]
theorem projVec3_apply {d : ℕ} (w : Vec 3) (i : Fin d) :
    (projVec3 w).ofLp i = if h : i.1 < 3 then w.ofLp ⟨i.1, h⟩ else 0 := by rfl

/-- For `d ≤ 3`, `liftVec3` preserves Euclidean norms. -/
theorem norm_liftVec3 {d : ℕ} (hd : d ≤ 3) (v : Vec d) : ‖liftVec3 v‖ = ‖v‖ := by
  have hsq : ‖liftVec3 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    interval_cases d
    · simp [liftVec3_apply]
    · simp [liftVec3_apply]
    · simp [Fin.sum_univ_three, Fin.sum_univ_two, liftVec3_apply]
    · simp [Fin.sum_univ_three, liftVec3_apply]
  nlinarith [norm_nonneg (liftVec3 v), norm_nonneg v]

/-- For `d ≤ 3`, `projVec3` is a left inverse to `liftVec3`. -/
@[simp]
theorem projVec3_liftVec3 {d : ℕ} (hd : d ≤ 3) (v : Vec d) :
    projVec3 (liftVec3 v) = v := by
  ext i
  simp only [projVec3_apply, liftVec3_apply, show i.1 < 3 by omega, ↓reduceDIte, i.2]

/-- Projecting the 3D first moment onto `Fin d` (`d ≤ 3`) gives the coordinatewise integrals
against `Ωᵢ` (`i < d`). -/
theorem projVec3_sphereFirstMoment {d : ℕ} (hd : d ≤ 3)
    {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hψ : Integrable ψ (KineticTransport.sphereMeasure 3)) :
    projVec3 (d := d) (KineticTransport.sphereFirstMoment ψ) =
      WithLp.toLp 2 (fun i : Fin d ↦
        ∫ Ω, ψ Ω * Ω.1.ofLp ⟨i.1, by omega⟩ ∂KineticTransport.sphereMeasure 3) := by
  ext i
  simp only [projVec3_apply, show i.1 < 3 by omega, ↓reduceDIte]
  set idx : Fin 3 := ⟨i.1, by omega⟩
  have hcoord : (KineticTransport.sphereFirstMoment ψ).ofLp idx =
      ⟪KineticTransport.sphereFirstMoment ψ, EuclideanSpace.single idx (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [hcoord, KineticTransport.inner_sphereFirstMoment hψ]
  exact integral_congr_ae (ae_of_all _ fun Ω ↦ by
    dsimp only; simp [EuclideanSpace.inner_single_right])

/-- Projected 3D-to-`d`-dimensional Levermore second-moment realization (`1 ≤ d ≤ 3`): every state
`u ∈ realizableSet d` has its zeroth moment, `d`-projected first moment, and `d × d` projected
second moment realized by a nonnegative `L²(S²)` distribution with positive `L¹` norm. -/
theorem exists_memLp_projected_secondMoment_eq_closure {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {u : State d} (hu : u ∈ realizableSet d) :
    ∃ ψ : KineticTransport.UnitSphere 3 → ℝ,
      MemLp ψ 2 (KineticTransport.sphereMeasure 3) ∧
      (∀ Ω, 0 ≤ ψ Ω) ∧
      (0 < ∫ Ω, |ψ Ω| ∂KineticTransport.sphereMeasure 3) ∧
      KineticTransport.sphereZerothMoment ψ = u.1 ∧
      projVec3 (KineticTransport.sphereFirstMoment ψ) = u.2 ∧
      (Matrix.of fun i j : Fin d ↦
        ∫ Ω, ψ Ω * Ω.1.ofLp ⟨i.1, by omega⟩ * Ω.1.ofLp ⟨j.1, by omega⟩
          ∂KineticTransport.sphereMeasure 3) = secondMomentClosure u := by
  let _ : Fin d := ⟨0, by omega⟩
  let u3 : State 3 := (u.1, liftVec3 u.2)
  have hu3 : u3 ∈ realizableSet 3 := by
    rw [mem_realizableSet] at hu ⊢
    exact ⟨hu.1, by simpa [u3, norm_liftVec3 hd3] using hu.2⟩
  obtain ⟨ψ, hLp, hnn, hpos, hm1, hm2⟩ := exists_memLp_secondMoment_eq_closure hu3
  have hm0 : KineticTransport.sphereZerothMoment ψ = u.1 := by
    simpa [momentState_fst, u3] using congrArg Prod.fst hm1
  have hm1_vec : KineticTransport.sphereFirstMoment ψ = liftVec3 u.2 := by
    simpa [momentState_snd, u3] using congrArg Prod.snd hm1
  refine ⟨ψ, hLp, hnn, hpos, hm0, ?_, ?_⟩
  · rw [hm1_vec, projVec3_liftVec3 hd3]
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
      M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) hm2
    simp only [secondMoment_apply, secondMomentClosure_apply, eddingtonTensor_apply,
      eddingtonTensorWith_apply, Matrix.of_apply] at hij ⊢
    have hnorm_u3 : ‖u3.1⁻¹ • u3.2‖ = ‖u.1⁻¹ • u.2‖ := by
      change ‖u.1⁻¹ • liftVec3 u.2‖ = ‖u.1⁻¹ • u.2‖
      rw [norm_smul, norm_smul, norm_liftVec3 hd3]
    have hite : (if (⟨i.1, by omega⟩ : Fin 3) = ⟨j.1, by omega⟩ then (1 : ℝ) else 0) =
        if i = j then 1 else 0 := by
      congr 1; exact propext ⟨fun h ↦ Fin.ext (Fin.mk.inj h), fun h ↦ by subst h; rfl⟩
    have hcoord_i : (u3.1⁻¹ • u3.2).ofLp ⟨i.1, by omega⟩ = (u.1⁻¹ • u.2).ofLp i := by
      change u.1⁻¹ * (liftVec3 u.2).ofLp ⟨i.1, by omega⟩ = u.1⁻¹ * u.2.ofLp i
      simp [liftVec3_apply]
    have hcoord_j : (u3.1⁻¹ • u3.2).ofLp ⟨j.1, by omega⟩ = (u.1⁻¹ • u.2).ofLp j := by
      change u.1⁻¹ * (liftVec3 u.2).ofLp ⟨j.1, by omega⟩ = u.1⁻¹ * u.2.ofLp j
      simp [liftVec3_apply]
    rw [hij, hnorm_u3, hite, hcoord_i, hcoord_j]

end Papers.arxiv_2509_07689
