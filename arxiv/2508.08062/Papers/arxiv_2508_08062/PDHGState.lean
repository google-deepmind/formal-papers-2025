module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxin Zhou, Stefano Cipolla, Phan Tu
   Vuong, "Anderson Accelerated Primal-Dual Hybrid Gradient for solving LP", arXiv:2508.08062,
   https://arxiv.org/abs/2508.08062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2508_08062.Preliminaries

/-!
# Primal–Dual State Space, Composite Formulation, and PDHG Operator

Formalization of the combined Euclidean primal–dual state space `PDState`, the min-max and
composite indicator-conjugate LP formulations (Eq. (7), `INFORMS-IJOC-Template.tex:319`;
Eq. (10), `INFORMS-IJOC-Template.tex:343`), coordinate projections onto the primal box and dual
cone, and the Primal–Dual Hybrid Gradient (PDHG) fixed-point operator (Eqs. (8a)–(8b),
`INFORMS-IJOC-Template.tex:327–332`) from Section 3 and Supplementary Material Section 0.2
(`INFORMS-IJOC-Template.tex:1493–1530`) of Zhou–Cipolla–Vuong, *"Anderson Accelerated Primal-Dual
Hybrid Gradient for solving LP"* (`arXiv:2508.08062`, dated 2026-07-10).

## Main declarations

- **Combined primal–dual state space**: `PDState`, `pdIndexEquiv`, `pdPrimal`, `pdDual`, `pdPair`,
  `inner_pdPair`, `norm_sq_pdPair`.
- **Min-max and composite formulations (Eqs. (7), (10))**:
  `LPBoxProblem.minmaxLagrangian`, `LPBoxProblem.primalBox_eq_inter`,
  `LPBoxProblem.constraintCone`, `LPBoxProblem.isPrimalFeasible_iff_mem_constraintCone`,
  `LPBoxProblem.fenchelConjugate_indicatorEReal_dualCone_eq_indicatorEReal_constraintCone`,
  `LPBoxProblem.compositeObj_eq`.
- **Projections and PDHG operator (Eqs. (8a)–(8b), (11))**:
  `LPBoxProblem.projPrimal`, `LPBoxProblem.projDual`, `LPBoxProblem.pdProj`,
  `LPBoxProblem.pdhgXUpdate`, `LPBoxProblem.pdhgYUpdate`, `LPBoxProblem.pdhgOp`,
  `LPBoxProblem.lipschitzWith_one_pdProj`, `LPBoxProblem.pdProj_pdhgOp`.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2508_08062

/-! ### 1. Combined Primal–Dual Euclidean State Space -/

section StateSpace

/-- Combined primal–dual state space `ℝ^{n + (m₁ + m₂)}` equipped with the Euclidean `ℓ₂` norm. -/
abbrev PDState (m₁ m₂ n : ℕ) := EuclideanSpace ℝ (Fin (n + (m₁ + m₂)))

/-- Canonical bijection `Fin n ⊕ (Fin m₁ ⊕ Fin m₂) ≃ Fin (n + (m₁ + m₂))` stacking primal
coordinates before inequality and equality dual coordinates. -/
def pdIndexEquiv (m₁ m₂ n : ℕ) : Fin n ⊕ (Fin m₁ ⊕ Fin m₂) ≃ Fin (n + (m₁ + m₂)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finSumFinEquiv

theorem pdIndexEquiv_def (m₁ m₂ n : ℕ) :
    pdIndexEquiv m₁ m₂ n =
      (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finSumFinEquiv := by rfl

/-- Primal component `x ∈ ℝⁿ` of a combined primal–dual state `u = (x, y)`. -/
def pdPrimal {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ u (pdIndexEquiv m₁ m₂ n (.inl i))

theorem pdPrimal_def {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) :
    pdPrimal u = WithLp.toLp 2 fun i ↦ u (pdIndexEquiv m₁ m₂ n (.inl i)) := by rfl

@[simp]
theorem pdPrimal_apply {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) (i : Fin n) :
    pdPrimal u i = u (pdIndexEquiv m₁ m₂ n (.inl i)) := by rfl

/-- Dual component `y ∈ ℝ^{m₁ + m₂}` of a combined primal–dual state `u = (x, y)`. -/
def pdDual {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  WithLp.toLp 2 fun j ↦ u (pdIndexEquiv m₁ m₂ n (.inr j))

theorem pdDual_def {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) :
    pdDual u = WithLp.toLp 2 fun j ↦ u (pdIndexEquiv m₁ m₂ n (.inr j)) := by rfl

@[simp]
theorem pdDual_apply {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) (j : Fin m₁ ⊕ Fin m₂) :
    pdDual u j = u (pdIndexEquiv m₁ m₂ n (.inr j)) := by rfl

/-- Assemble a combined primal–dual state `u = (x, y) ∈ PDState m₁ m₂ n`. -/
def pdPair {m₁ m₂ n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : PDState m₁ m₂ n :=
  WithLp.toLp 2 fun k ↦ Sum.elim x.ofLp y.ofLp ((pdIndexEquiv m₁ m₂ n).symm k)

theorem pdPair_def {m₁ m₂ n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    pdPair x y = WithLp.toLp 2 fun k ↦ Sum.elim x.ofLp y.ofLp ((pdIndexEquiv m₁ m₂ n).symm k) := by
  rfl

@[simp]
theorem pdPrimal_pdPair {m₁ m₂ n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : pdPrimal (pdPair x y) = x := by
  ext i
  simp [pdPrimal_apply, pdPair_def]

@[simp]
theorem pdDual_pdPair {m₁ m₂ n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : pdDual (pdPair x y) = y := by
  ext j
  simp [pdDual_apply, pdPair_def]

@[simp]
theorem pdPair_pdPrimal_pdDual {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) :
    pdPair (pdPrimal u) (pdDual u) = u := by
  ext k
  rw [pdPair_def]
  change Sum.elim (pdPrimal u).ofLp (pdDual u).ofLp ((pdIndexEquiv m₁ m₂ n).symm k) = u k
  rcases h : (pdIndexEquiv m₁ m₂ n).symm k with i | j
  · have hk : k = pdIndexEquiv m₁ m₂ n (.inl i) := (Equiv.symm_apply_eq _).mp h
    simp [hk, pdPrimal_apply]
  · have hk : k = pdIndexEquiv m₁ m₂ n (.inr j) := (Equiv.symm_apply_eq _).mp h
    simp [hk, pdDual_apply]

/-- Extensionality for `PDState m₁ m₂ n` via primal and dual components. -/
theorem pdState_ext {m₁ m₂ n : ℕ} {u v : PDState m₁ m₂ n}
    (hx : pdPrimal u = pdPrimal v) (hy : pdDual u = pdDual v) : u = v := by
  rw [← pdPair_pdPrimal_pdDual u, ← pdPair_pdPrimal_pdDual v, hx, hy]

@[simp]
theorem pdPrimal_zero {m₁ m₂ n : ℕ} : pdPrimal (0 : PDState m₁ m₂ n) = 0 := by
  ext i; simp [pdPrimal_apply]

@[simp]
theorem pdDual_zero {m₁ m₂ n : ℕ} : pdDual (0 : PDState m₁ m₂ n) = 0 := by
  ext j; simp [pdDual_apply]

@[simp]
theorem pdPrimal_add {m₁ m₂ n : ℕ} (u v : PDState m₁ m₂ n) :
    pdPrimal (u + v) = pdPrimal u + pdPrimal v := by
  ext i; simp [pdPrimal_apply]

@[simp]
theorem pdDual_add {m₁ m₂ n : ℕ} (u v : PDState m₁ m₂ n) :
    pdDual (u + v) = pdDual u + pdDual v := by
  ext j; simp [pdDual_apply]

@[simp]
theorem pdPrimal_sub {m₁ m₂ n : ℕ} (u v : PDState m₁ m₂ n) :
    pdPrimal (u - v) = pdPrimal u - pdPrimal v := by
  ext i; simp [pdPrimal_apply]

@[simp]
theorem pdDual_sub {m₁ m₂ n : ℕ} (u v : PDState m₁ m₂ n) :
    pdDual (u - v) = pdDual u - pdDual v := by
  ext j; simp [pdDual_apply]

@[simp]
theorem pdPrimal_neg {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) :
    pdPrimal (-u) = -pdPrimal u := by
  ext i; simp [pdPrimal_apply]

@[simp]
theorem pdDual_neg {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) :
    pdDual (-u) = -pdDual u := by
  ext j; simp [pdDual_apply]

@[simp]
theorem pdPrimal_smul {m₁ m₂ n : ℕ} (r : ℝ) (u : PDState m₁ m₂ n) :
    pdPrimal (r • u) = r • pdPrimal u := by
  ext i; simp [pdPrimal_apply]

@[simp]
theorem pdDual_smul {m₁ m₂ n : ℕ} (r : ℝ) (u : PDState m₁ m₂ n) :
    pdDual (r • u) = r • pdDual u := by
  ext j; simp [pdDual_apply]

@[simp]
theorem pdPair_zero {m₁ m₂ n : ℕ} :
    pdPair (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) = 0 :=
  pdState_ext (by simp) (by simp)

@[simp]
theorem pdPair_add {m₁ m₂ n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    pdPair (x₁ + x₂) (y₁ + y₂) = pdPair x₁ y₁ + pdPair x₂ y₂ :=
  pdState_ext (by simp) (by simp)

@[simp]
theorem pdPair_sub {m₁ m₂ n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    pdPair (x₁ - x₂) (y₁ - y₂) = pdPair x₁ y₁ - pdPair x₂ y₂ :=
  pdState_ext (by simp) (by simp)

@[simp]
theorem pdPair_smul {m₁ m₂ n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    pdPair (r • x) (r • y) = r • pdPair x y :=
  pdState_ext (by simp) (by simp)

/-- Orthogonal inner-product splitting on `PDState m₁ m₂ n`. -/
theorem inner_eq_inner_pdPrimal_add_pdDual {m₁ m₂ n : ℕ} (u v : PDState m₁ m₂ n) :
    ⟪u, v⟫_ℝ = ⟪pdPrimal u, pdPrimal v⟫_ℝ + ⟪pdDual u, pdDual v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Equiv.sum_comp (pdIndexEquiv m₁ m₂ n), Fintype.sum_sum_type]
  rfl

/-- Inner product of paired primal–dual states. -/
theorem inner_pdPair {m₁ m₂ n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    ⟪pdPair x₁ y₁, pdPair x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  rw [inner_eq_inner_pdPrimal_add_pdDual, pdPrimal_pdPair, pdPrimal_pdPair, pdDual_pdPair,
    pdDual_pdPair]

/-- Squared Euclidean norm splitting `‖u‖² = ‖pdPrimal u‖² + ‖pdDual u‖²`. -/
theorem norm_sq_eq_pdPrimal_add_pdDual {m₁ m₂ n : ℕ} (u : PDState m₁ m₂ n) :
    ‖u‖ ^ 2 = ‖pdPrimal u‖ ^ 2 + ‖pdDual u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact inner_eq_inner_pdPrimal_add_pdDual u u

/-- Squared Euclidean norm of a paired state `‖pdPair x y‖² = ‖x‖² + ‖y‖²`. -/
theorem norm_sq_pdPair {m₁ m₂ n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    ‖pdPair x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_eq_pdPrimal_add_pdDual, pdPrimal_pdPair, pdDual_pdPair]

end StateSpace

namespace LPBoxProblem

/-! ### 2. Min-Max and Composite Indicator-Conjugate Equivalence -/

section CompositeEquivalence

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Primal–dual min-max Lagrangian `L(x, y) := cᵀ x - yᵀ (K x - q)` on `X × Y`. -/
def minmaxLagrangian (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  P.c ⬝ᵥ x.ofLp - y.ofLp ⬝ᵥ (P.K *ᵥ x.ofLp - P.q)

theorem minmaxLagrangian_def (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.minmaxLagrangian x y = P.c ⬝ᵥ x.ofLp - y.ofLp ⬝ᵥ (P.K *ᵥ x.ofLp - P.q) := by rfl

/-- Decomposition of the primal box into lower-bound and upper-bound halfspace intersections. -/
theorem primalBox_eq_inter :
    P.primalBox =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, P.l i ≤ (x i : EReal)} ∩
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, (x i : EReal) ≤ P.u i} := by
  ext x
  simp only [mem_primalBox_iff, BoxProjection.mem_extendedScalarInterval_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, forall_and]

/-- Constraint image set `Q = {z ∈ ℝ^{m₁ + m₂} | z_{1:m₁} ≥ h, z_{m₁+1:m} = b}` for the
composite reformulation `min_x cᵀ x + I_X(x) + I_Q(K x)`. -/
def constraintCone : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :=
  {z | (∀ i : Fin m₁, P.h i ≤ z (.inl i)) ∧ (∀ i : Fin m₂, z (.inr i) = P.b i)}

theorem constraintCone_def :
    P.constraintCone =
      {z | (∀ i : Fin m₁, P.h i ≤ z (.inl i)) ∧ (∀ i : Fin m₂, z (.inr i) = P.b i)} := by rfl

@[simp, grind =]
theorem mem_constraintCone_iff {z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    z ∈ P.constraintCone ↔
      (∀ i : Fin m₁, P.h i ≤ z (.inl i)) ∧ (∀ i : Fin m₂, z (.inr i) = P.b i) := by
  exact Iff.rfl

/-- Primal feasibility holds if and only if `x ∈ P.primalBox` and `K x ∈ P.constraintCone`. -/
theorem isPrimalFeasible_iff_mem_constraintCone {x : EuclideanSpace ℝ (Fin n)} :
    P.IsPrimalFeasible x ↔
      x ∈ P.primalBox ∧ WithLp.toLp 2 (P.K *ᵥ x.ofLp) ∈ P.constraintCone := by
  rw [P.isPrimalFeasible_iff, P.mem_constraintCone_iff]
  constructor
  · rintro ⟨hG, hA, hx⟩
    exact ⟨hx, fun i ↦ by simpa only [WithLp.ofLp_toLp, P.K_mulVec_inl] using hG i,
      fun i ↦ by simpa only [WithLp.ofLp_toLp, P.K_mulVec_inr] using congrFun hA i⟩
  · rintro ⟨hx, hG, hA⟩
    exact ⟨fun i ↦ by simpa only [WithLp.ofLp_toLp, P.K_mulVec_inl] using hG i,
      funext fun i ↦ by simpa only [WithLp.ofLp_toLp, P.K_mulVec_inr] using hA i, hx⟩

/-- Indicator-conjugate identity `(I_Y)⋆(-z + q) = I_Q(z)` in `EReal`, establishing the composite
reformulation of the min-max LP problem. -/
theorem fenchelConjugate_indicatorEReal_dualCone_eq_indicatorEReal_constraintCone
    (z : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)))
        (MonotoneOperator.indicatorEReal P.dualCone) (WithLp.toLp 2 (P.q - z.ofLp)) =
      MonotoneOperator.indicatorEReal P.constraintCone z := by
  classical
  rw [fenchelConjugate_indicatorEReal_eq]
  by_cases hz : z ∈ P.constraintCone
  · rw [MonotoneOperator.indicatorEReal_of_mem hz]
    obtain ⟨hG, hA⟩ := P.mem_constraintCone_iff.mp hz
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
    · rw [EReal.coe_nonpos]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
        Pi.sub_apply, q_inl, q_inr]
      have h1 : ∑ i : Fin m₁, y (.inl i) * (P.h i - z (.inl i)) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (P.mem_dualCone_iff.mp hy i) (sub_nonpos.mpr (hG i))
      have h2 : ∑ i : Fin m₂, y (.inr i) * (P.b i - z (.inr i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hA i, sub_self, mul_zero]
      linarith
    · have h0 : (0 : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) ∈ P.dualCone :=
        P.mem_dualCone_iff.mpr fun _ ↦ le_rfl
      have hle := le_biSup (fun y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) ↦
        (⟪WithLp.toLp 2 (P.q - z.ofLp), y⟫_ℝ : EReal)) h0
      simpa using hle
  · rw [MonotoneOperator.indicatorEReal_of_notMem hz]
    rw [P.mem_constraintCone_iff, not_and_or] at hz
    by_contra hne
    rw [← ne_eq, ← fenchelConjugate_indicatorEReal_eq,
      fenchelConjugate_indicatorEReal_ne_top_iff] at hne
    obtain ⟨r, hr⟩ := hne
    rcases hz with hG | hA
    · push Not at hG
      obtain ⟨i₀, hi₀⟩ := hG
      have hpos : 0 < P.h i₀ - z (.inl i₀) := sub_pos.mpr hi₀
      let t : ℝ := max 0 ((r + 1) / (P.h i₀ - z (.inl i₀)))
      let y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
        WithLp.toLp 2 fun j ↦ if j = .inl i₀ then t else 0
      have hy : y ∈ P.dualCone := P.mem_dualCone_iff.mpr fun i ↦ by
        change (if Sum.inl i = Sum.inl i₀ then t else 0) ≥ 0
        split_ifs
        · exact le_max_left 0 _
        · exact le_rfl
      have hval : ⟪WithLp.toLp 2 (P.q - z.ofLp), y⟫_ℝ = t * (P.h i₀ - z (.inl i₀)) := by
        simp [PiLp.inner_apply, y, P.q_inl]
      have hgt : r < t * (P.h i₀ - z (.inl i₀)) := by
        have ht : (r + 1) / (P.h i₀ - z (.inl i₀)) ≤ t := le_max_right 0 _
        have hmul := mul_le_mul_of_nonneg_right ht hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
      linarith [hr y hy]
    · push Not at hA
      obtain ⟨i₀, hi₀⟩ := hA
      have hne0 : P.b i₀ - z (.inr i₀) ≠ 0 := sub_ne_zero.mpr hi₀.symm
      let t : ℝ := (r + 1) / (P.b i₀ - z (.inr i₀))
      let y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
        WithLp.toLp 2 fun j ↦ if j = .inr i₀ then t else 0
      have hy : y ∈ P.dualCone := P.mem_dualCone_iff.mpr fun i ↦ by
        change (if Sum.inl i = Sum.inr i₀ then t else 0) ≥ 0
        simp
      have hval : ⟪WithLp.toLp 2 (P.q - z.ofLp), y⟫_ℝ = r + 1 := by
        simp [PiLp.inner_apply, y, P.q_inr, t, div_mul_cancel₀ _ hne0]
      linarith [hr y hy]

/-- Specialization of the indicator-conjugate identity to `z = K x`:
`(I_Y)⋆(-K x + q) = I_Q(K x)`. -/
theorem fenchelConjugate_indicatorEReal_dualCone_apply_K (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)))
        (MonotoneOperator.indicatorEReal P.dualCone)
        (WithLp.toLp 2 (P.q - P.K *ᵥ x.ofLp)) =
      MonotoneOperator.indicatorEReal P.constraintCone (WithLp.toLp 2 (P.K *ᵥ x.ofLp)) :=
  P.fenchelConjugate_indicatorEReal_dualCone_eq_indicatorEReal_constraintCone
    (WithLp.toLp 2 (P.K *ᵥ x.ofLp))

/-- Composite objective equivalence: `cᵀ x + I_X(x) + I_Q(K x)` equals `cᵀ x` on the primal
feasible set and `+∞` outside it. -/
theorem compositeObj_eq (x : EuclideanSpace ℝ (Fin n)) :
    ((P.c ⬝ᵥ x.ofLp : ℝ) : EReal) + MonotoneOperator.indicatorEReal P.primalBox x +
        MonotoneOperator.indicatorEReal P.constraintCone (WithLp.toLp 2 (P.K *ᵥ x.ofLp)) =
      by
        classical
        exact if P.IsPrimalFeasible x then ((P.c ⬝ᵥ x.ofLp : ℝ) : EReal) else ⊤ := by
  classical
  by_cases hx : P.IsPrimalFeasible x
  · simp only [hx, ite_true]
    obtain ⟨hxX, hxQ⟩ := P.isPrimalFeasible_iff_mem_constraintCone.mp hx
    rw [MonotoneOperator.indicatorEReal_of_mem hxX, MonotoneOperator.indicatorEReal_of_mem hxQ,
      add_zero, add_zero]
  · simp only [hx, ite_false]
    rw [P.isPrimalFeasible_iff_mem_constraintCone, not_and_or] at hx
    rcases hx with hX | hQ
    · rw [MonotoneOperator.indicatorEReal_of_notMem hX, EReal.coe_add_top]
      by_cases hq : WithLp.toLp 2 (P.K *ᵥ x.ofLp) ∈ P.constraintCone
      · rw [MonotoneOperator.indicatorEReal_of_mem hq, add_zero]
      · rw [MonotoneOperator.indicatorEReal_of_notMem hq, EReal.top_add_top]
    · rw [MonotoneOperator.indicatorEReal_of_notMem hQ]
      by_cases hx' : x ∈ P.primalBox
      · rw [MonotoneOperator.indicatorEReal_of_mem hx', add_zero, EReal.coe_add_top]
      · rw [MonotoneOperator.indicatorEReal_of_notMem hx', EReal.coe_add_top, EReal.top_add_top]

end CompositeEquivalence

/-! ### 3. Primal–Dual Projections and PDHG Fixed-Point Operator -/

section ProjectionsAndPDHG

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Euclidean projection `P_X : ℝⁿ → X` onto the extended primal variable box `P.primalBox`. -/
def projPrimal (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  BoxProjection.extendedEuclideanBoxProj P.l P.u x

theorem projPrimal_def (x : EuclideanSpace ℝ (Fin n)) :
    P.projPrimal x = BoxProjection.extendedEuclideanBoxProj P.l P.u x := by rfl

theorem projPrimal_mem (hBox : P.IsBoxWellPosed) (x : EuclideanSpace ℝ (Fin n)) :
    P.projPrimal x ∈ P.primalBox := by
  rw [P.primalBox_def, P.projPrimal_def]
  exact BoxProjection.extendedEuclideanBoxProj_mem (P.isBoxWellPosed_iff.mp hBox) x

theorem projPrimal_eq_self {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.primalBox) :
    P.projPrimal x = x :=
  BoxProjection.extendedEuclideanBoxProj_eq_self (P.mem_primalBox_iff.mp hx)

theorem projPrimal_idem (hBox : P.IsBoxWellPosed) (x : EuclideanSpace ℝ (Fin n)) :
    P.projPrimal (P.projPrimal x) = P.projPrimal x :=
  BoxProjection.extendedEuclideanBoxProj_idem (P.isBoxWellPosed_iff.mp hBox) x

theorem lipschitzWith_one_projPrimal : LipschitzWith 1 P.projPrimal :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj P.l P.u

/-- Variational (normal-cone) characterization of `P.projPrimal`:
`xNext = P_X(x) ↔ x - xNext ∈ N_X(xNext)`. -/
theorem eq_projPrimal_iff_mem_convexNormalCone (hBox : P.IsBoxWellPosed)
    {x xNext : EuclideanSpace ℝ (Fin n)} :
    xNext = P.projPrimal x ↔
      x - xNext ∈ VariationalAnalysis.convexNormalCone P.primalBox xNext := by
  have hVI := BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (P.isBoxWellPosed_iff.mp hBox) x
  have hp_mem : P.projPrimal x ∈ P.primalBox := P.projPrimal_mem hBox x
  have hp_norm : x - P.projPrimal x ∈
      VariationalAnalysis.convexNormalCone P.primalBox (P.projPrimal x) := by
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨hp_mem, fun z hz ↦ ?_⟩
    have hge := hVI.2 z (P.mem_primalBox_iff.mp hz)
    rw [← projPrimal_def] at hge
    have hneg : ⟪x - P.projPrimal x, z - P.projPrimal x⟫_ℝ =
        -⟪P.projPrimal x - x, z - P.projPrimal x⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  constructor
  · rintro rfl; exact hp_norm
  · intro hnorm
    have hx_mem : xNext ∈ P.primalBox := (VariationalAnalysis.mem_convexNormalCone_iff.mp hnorm).1
    have h1 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hnorm).2 (P.projPrimal x) hp_mem
    have h2 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hp_norm).2 xNext hx_mem
    have hsq : ‖P.projPrimal x - xNext‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hid : ⟪P.projPrimal x - xNext, P.projPrimal x - xNext⟫_ℝ =
          ⟪x - xNext, P.projPrimal x - xNext⟫_ℝ +
            ⟪x - P.projPrimal x, xNext - P.projPrimal x⟫_ℝ := by
        calc ⟪P.projPrimal x - xNext, P.projPrimal x - xNext⟫_ℝ
            = ⟪(x - xNext) - (x - P.projPrimal x), P.projPrimal x - xNext⟫_ℝ := by
                congr 1; abel
          _ = ⟪x - xNext, P.projPrimal x - xNext⟫_ℝ -
                ⟪x - P.projPrimal x, P.projPrimal x - xNext⟫_ℝ := inner_sub_left _ _ _
          _ = ⟪x - xNext, P.projPrimal x - xNext⟫_ℝ +
                ⟪x - P.projPrimal x, xNext - P.projPrimal x⟫_ℝ := by
                rw [show xNext - P.projPrimal x = -(P.projPrimal x - xNext) by abel,
                  inner_neg_right, sub_eq_add_neg]
      linarith
    have hzero : ‖P.projPrimal x - xNext‖ = 0 := by nlinarith [norm_nonneg (P.projPrimal x - xNext)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Euclidean projection `P_Y : ℝ^{m₁ + m₂} → Y` onto the dual cone `Y = ℝ₊^{m₁} × ℝ^{m₂}`,
acting as `max · 0` on inequality dual coordinates and identity on equality dual coordinates. -/
def projDual (_P : LPBoxProblem m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  WithLp.toLp 2 fun j ↦ Sum.casesOn j (fun i ↦ max (y (.inl i)) 0) (fun i ↦ y (.inr i))

theorem projDual_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.projDual y =
      WithLp.toLp 2 fun j ↦ Sum.casesOn j (fun i ↦ max (y (.inl i)) 0) (fun i ↦ y (.inr i)) := by
  rfl

@[simp]
theorem projDual_apply_inl (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (i : Fin m₁) :
    P.projDual y (.inl i) = max (y (.inl i)) 0 := by rfl

@[simp]
theorem projDual_apply_inr (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (i : Fin m₂) :
    P.projDual y (.inr i) = y (.inr i) := by rfl

theorem projDual_mem (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.projDual y ∈ P.dualCone :=
  P.mem_dualCone_iff.mpr fun _ ↦ le_max_right _ 0

theorem projDual_eq_self {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} (hy : y ∈ P.dualCone) :
    P.projDual y = y := by
  ext j
  cases j with
  | inl i => exact max_eq_left (P.mem_dualCone_iff.mp hy i)
  | inr i => rfl

theorem projDual_idem (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.projDual (P.projDual y) = P.projDual y :=
  P.projDual_eq_self (P.projDual_mem y)

theorem lipschitzWith_one_projDual : LipschitzWith 1 P.projDual := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsq : ‖P.projDual y₁ - P.projDual y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
      Fintype.sum_sum_type, projDual_apply_inl, projDual_apply_inr]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs _ _ 0) 2
  nlinarith [norm_nonneg (P.projDual y₁ - P.projDual y₂), norm_nonneg (y₁ - y₂)]

/-- Variational (normal-cone) characterization of `P.projDual`:
`yNext = P_Y(y) ↔ y - yNext ∈ N_Y(yNext)`. -/
theorem eq_projDual_iff_mem_convexNormalCone {y yNext : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    yNext = P.projDual y ↔
      y - yNext ∈ VariationalAnalysis.convexNormalCone P.dualCone yNext := by
  have hp_norm : y - P.projDual y ∈
      VariationalAnalysis.convexNormalCone P.dualCone (P.projDual y) := by
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨P.projDual_mem y, fun z hz ↦ ?_⟩
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_sum_type, projDual_apply_inl, projDual_apply_inr, sub_self, mul_zero,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases h0 : 0 ≤ y (.inl i)
    · rw [max_eq_left h0, sub_self, mul_zero]
    · push Not at h0
      rw [max_eq_right h0.le, sub_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (P.mem_dualCone_iff.mp hz i) h0.le
  constructor
  · rintro rfl; exact hp_norm
  · intro hnorm
    have hy_mem : yNext ∈ P.dualCone := (VariationalAnalysis.mem_convexNormalCone_iff.mp hnorm).1
    have h1 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hnorm).2 (P.projDual y)
      (P.projDual_mem y)
    have h2 := (VariationalAnalysis.mem_convexNormalCone_iff.mp hp_norm).2 yNext hy_mem
    have hsq : ‖P.projDual y - yNext‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hid : ⟪P.projDual y - yNext, P.projDual y - yNext⟫_ℝ =
          ⟪y - yNext, P.projDual y - yNext⟫_ℝ + ⟪y - P.projDual y, yNext - P.projDual y⟫_ℝ := by
        calc ⟪P.projDual y - yNext, P.projDual y - yNext⟫_ℝ
            = ⟪(y - yNext) - (y - P.projDual y), P.projDual y - yNext⟫_ℝ := by
                congr 1; abel
          _ = ⟪y - yNext, P.projDual y - yNext⟫_ℝ -
                ⟪y - P.projDual y, P.projDual y - yNext⟫_ℝ := inner_sub_left _ _ _
          _ = ⟪y - yNext, P.projDual y - yNext⟫_ℝ +
                ⟪y - P.projDual y, yNext - P.projDual y⟫_ℝ := by
                rw [show yNext - P.projDual y = -(P.projDual y - yNext) by abel,
                  inner_neg_right, sub_eq_add_neg]
      linarith
    have hzero : ‖P.projDual y - yNext‖ = 0 := by nlinarith [norm_nonneg (P.projDual y - yNext)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- `P.projDual` coincides with the Hilbert metric projection onto `P.dualCone`. -/
theorem projDual_eq_hilbertProjection (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.projDual y =
      GameTheory.hilbertProjection P.dualCone P.nonempty_dualCone P.isComplete_dualCone
        P.convex_dualCone y := by
  have hnorm :=
    (P.eq_projDual_iff_mem_convexNormalCone (y := y) (yNext := P.projDual y)).mp rfl
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hnorm
  exact (GameTheory.eq_hilbertProjection_iff P.nonempty_dualCone P.isComplete_dualCone
    P.convex_dualCone).mpr hnorm

/-- Block-diagonal primal–dual feasibility projection `P = diag(P_X, P_Y)` on `PDState m₁ m₂ n`. -/
def pdProj (u : PDState m₁ m₂ n) : PDState m₁ m₂ n :=
  pdPair (P.projPrimal (pdPrimal u)) (P.projDual (pdDual u))

theorem pdProj_def (u : PDState m₁ m₂ n) :
    P.pdProj u = pdPair (P.projPrimal (pdPrimal u)) (P.projDual (pdDual u)) := by rfl

@[simp]
theorem pdPrimal_pdProj (u : PDState m₁ m₂ n) :
    pdPrimal (P.pdProj u) = P.projPrimal (pdPrimal u) := by
  rw [pdProj_def, pdPrimal_pdPair]

@[simp]
theorem pdDual_pdProj (u : PDState m₁ m₂ n) :
    pdDual (P.pdProj u) = P.projDual (pdDual u) := by
  rw [pdProj_def, pdDual_pdPair]

theorem lipschitzWith_one_pdProj : LipschitzWith 1 P.pdProj := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hx :
      ‖P.projPrimal (pdPrimal u) - P.projPrimal (pdPrimal v)‖ ≤ ‖pdPrimal u - pdPrimal v‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      P.lipschitzWith_one_projPrimal.dist_le_mul (pdPrimal u) (pdPrimal v)
  have hy : ‖P.projDual (pdDual u) - P.projDual (pdDual v)‖ ≤ ‖pdDual u - pdDual v‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      P.lipschitzWith_one_projDual.dist_le_mul (pdDual u) (pdDual v)
  have hsq : ‖P.pdProj u - P.pdProj v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [norm_sq_eq_pdPrimal_add_pdDual (P.pdProj u - P.pdProj v),
      norm_sq_eq_pdPrimal_add_pdDual (u - v), pdPrimal_sub, pdDual_sub, pdPrimal_sub, pdDual_sub,
      pdPrimal_pdProj, pdPrimal_pdProj, pdDual_pdProj, pdDual_pdProj]
    nlinarith [norm_nonneg (P.projPrimal (pdPrimal u) - P.projPrimal (pdPrimal v)),
      norm_nonneg (P.projDual (pdDual u) - P.projDual (pdDual v)),
      norm_nonneg (pdPrimal u - pdPrimal v), norm_nonneg (pdDual u - pdDual v)]
  nlinarith [norm_nonneg (P.pdProj u - P.pdProj v), norm_nonneg (u - v)]

theorem pdProj_idem (hBox : P.IsBoxWellPosed) (u : PDState m₁ m₂ n) :
    P.pdProj (P.pdProj u) = P.pdProj u :=
  pdState_ext (by simp [P.projPrimal_idem hBox]) (by simp [P.projDual_idem])

theorem pdProj_eq_self_iff (hBox : P.IsBoxWellPosed) {u : PDState m₁ m₂ n} :
    P.pdProj u = u ↔ pdPrimal u ∈ P.primalBox ∧ pdDual u ∈ P.dualCone := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← congrArg pdPrimal h, pdPrimal_pdProj]; exact P.projPrimal_mem hBox _
    · rw [← congrArg pdDual h, pdDual_pdProj]; exact P.projDual_mem _
  · rintro ⟨hx, hy⟩
    exact pdState_ext (by rw [pdPrimal_pdProj, P.projPrimal_eq_self hx])
      (by rw [pdDual_pdProj, P.projDual_eq_self hy])

/-- Primal PDHG update `x^{k+1} = P_X(x^k - τ (c - Kᵀ y^k))`. -/
def pdhgXUpdate (τ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : EuclideanSpace ℝ (Fin n) :=
  P.projPrimal (x - τ • WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp))

theorem pdhgXUpdate_def (τ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.pdhgXUpdate τ x y = P.projPrimal (x - τ • WithLp.toLp 2 (P.c - P.Kᵀ *ᵥ y.ofLp)) := by rfl

/-- Dual PDHG update `y^{k+1} = P_Y(y^k + σ (q - K (2 x^{k+1} - x^k)))`. -/
def pdhgYUpdate (σ : ℝ) (x xNext : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  P.projDual (y + σ • WithLp.toLp 2 (P.q - P.K *ᵥ ((2 : ℝ) • xNext - x).ofLp))

theorem pdhgYUpdate_def (σ : ℝ) (x xNext : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    P.pdhgYUpdate σ x xNext y =
      P.projDual (y + σ • WithLp.toLp 2 (P.q - P.K *ᵥ ((2 : ℝ) • xNext - x).ofLp)) := by rfl

/-- Combined PDHG fixed-point operator `T(x, y) = (x⁺, y⁺)` on `PDState m₁ m₂ n`. -/
def pdhgOp (τ σ : ℝ) (u : PDState m₁ m₂ n) : PDState m₁ m₂ n :=
  let xNext := P.pdhgXUpdate τ (pdPrimal u) (pdDual u)
  pdPair xNext (P.pdhgYUpdate σ (pdPrimal u) xNext (pdDual u))

theorem pdhgOp_def (τ σ : ℝ) (u : PDState m₁ m₂ n) :
    P.pdhgOp τ σ u =
      let xNext := P.pdhgXUpdate τ (pdPrimal u) (pdDual u)
      pdPair xNext (P.pdhgYUpdate σ (pdPrimal u) xNext (pdDual u)) := by rfl

@[simp]
theorem pdPrimal_pdhgOp (τ σ : ℝ) (u : PDState m₁ m₂ n) :
    pdPrimal (P.pdhgOp τ σ u) = P.pdhgXUpdate τ (pdPrimal u) (pdDual u) := by
  rw [pdhgOp_def, pdPrimal_pdPair]

@[simp]
theorem pdDual_pdhgOp (τ σ : ℝ) (u : PDState m₁ m₂ n) :
    pdDual (P.pdhgOp τ σ u) =
      P.pdhgYUpdate σ (pdPrimal u) (P.pdhgXUpdate τ (pdPrimal u) (pdDual u)) (pdDual u) := by
  rw [pdhgOp_def, pdDual_pdPair]

/-- Every PDHG iterate lies in the primal–dual feasible set `X × Y`, so `P (T u) = T u`. -/
theorem pdProj_pdhgOp (hBox : P.IsBoxWellPosed) (τ σ : ℝ) (u : PDState m₁ m₂ n) :
    P.pdProj (P.pdhgOp τ σ u) = P.pdhgOp τ σ u :=
  pdState_ext (by rw [pdPrimal_pdProj, pdPrimal_pdhgOp, pdhgXUpdate_def, P.projPrimal_idem hBox])
    (by rw [pdDual_pdProj, pdDual_pdhgOp, pdhgYUpdate_def, P.projDual_idem])

end ProjectionsAndPDHG

end LPBoxProblem

end Papers.arxiv_2508_08062

end
