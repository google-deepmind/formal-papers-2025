module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phan Quoc Khanh, Le Ba Khiet, "On the
   Equilibria Computation of Set-Valued Lur'e Dynamical Systems", arXiv:2505.15006,
   https://arxiv.org/abs/2505.15006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MetricResolvent
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions, Passivity, and Standing Assumptions for Set-Valued Lur'e Dynamical Systems

This module formalizes the foundational objects, operator positivity conditions, passivity
notions, implicit/semi-implicit Euler discretizations, and standing assumptions of Phan Quoc
Khanh and Le Ba Khiet, *On the Equilibria Computation of Set-Valued Lur'e Dynamical Systems*
(`arXiv:2505.15006`).

## Main declarations

- Operator positivity & semi-coercivity: `IsPosSemidef`, `IsPosDefWith`, `IsPosDef`,
  `IsSemiCoerciveWith`, `IsSemiCoercive`,
  `isSemiCoercive_of_isPosSemidef_of_finiteDimensional`.
- Set-valued Lur'e system operators, equilibria & discretizations: `lureOperator`,
  `equilibriumSet`, `IsLureEquilibrium`, `IsImplicitDiscretizationStep`,
  `IsSemiImplicitDiscretizationStep`, `isImplicitDiscretizationStep_iff_mem_zeroSet`,
  `isSemiImplicitDiscretizationStep_iff_mem_zeroSet`.
- Minty characterization & metric-preconditioned resolvents:
  `isMaximalMonotone_iff_exists_range_add_smul_eq_univ`,
  `metricResolvent_singleValued_fullDomain_lipschitz`.
- $P$-passivity & block-operator characterization: `IsPPassive`,
  `IsPPassive.isMonotoneOperator_comp`, `IsPPassive.isPosSemidef_D`,
  `isPPassive_linear_iff_block_posSemidef`.
- Standing assumptions: `Assumption1`, `Assumption2`, `Assumption3`, `Assumption1.isPPassive`,
  `Assumption1Prime`, `Assumption4`.

## Source correspondence

Anchored to `Khanh_Khiet_2025.tex` (`arXiv:2505.15006`):
- Section 1:
  `lureOperator`, `equilibriumSet`, `IsLureEquilibrium`, `IsImplicitDiscretizationStep`,
  `IsSemiImplicitDiscretizationStep`, `isImplicitDiscretizationStep_iff_mem_zeroSet`,
  `isSemiImplicitDiscretizationStep_iff_mem_zeroSet`.
- Section 2: `IsPosSemidef`, `IsPosDefWith`,
  `IsPosDef`, `IsSemiCoerciveWith`, `IsSemiCoercive`,
  `isMaximalMonotone_iff_exists_range_add_smul_eq_univ`,
  `metricResolvent_singleValued_fullDomain_lipschitz`, `IsPPassive`,
  `IsPPassive.isMonotoneOperator_comp`, `IsPPassive.isPosSemidef_D`,
  `isPPassive_linear_iff_block_posSemidef`.
- Section 3: `Assumption1`, `Assumption2`, `Assumption3`,
  `Assumption1.isPPassive`, `Assumption1Prime`, `Assumption4`,
  `isSemiCoercive_of_isPosSemidef_of_finiteDimensional`.
-/

public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2505_15006

/-! ### Operator Positivity and Semi-Coercivity -/

section Positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded linear operator $E : H \to_L H$ is positive semidefinite ($E \ge 0$) if
$\langle E x, x \rangle \ge 0$ for all $x \in H$. -/
@[nolint defsWithUnderscore]
def IsPosSemidef (E : H →L[ℝ] H) : Prop :=
  ∀ x : H, 0 ≤ ⟪E x, x⟫_ℝ

/-- Characterization of `IsPosSemidef`. -/
@[grind =]
theorem isPosSemidef_iff {E : H →L[ℝ] H} :
    IsPosSemidef E ↔ ∀ x : H, 0 ≤ ⟪E x, x⟫_ℝ := Iff.rfl

/-- A bounded linear operator $E : H \to_L H$ is positive definite with modulus $c > 0$ if
$\langle E x, x \rangle \ge c \|x\|^2$ for all $x \in H$. -/
@[nolint defsWithUnderscore]
def IsPosDefWith (c : ℝ) (E : H →L[ℝ] H) : Prop :=
  0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ

/-- Characterization of `IsPosDefWith`. -/
@[grind =]
theorem isPosDefWith_iff {c : ℝ} {E : H →L[ℝ] H} :
    IsPosDefWith c E ↔ 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ := Iff.rfl

/-- A bounded linear operator $E : H \to_L H$ is positive definite ($E > 0$) if there exists
$c > 0$ such that $\langle E x, x \rangle \ge c \|x\|^2$ for all $x \in H$. -/
@[nolint defsWithUnderscore]
def IsPosDef (E : H →L[ℝ] H) : Prop :=
  ∃ c : ℝ, IsPosDefWith c E

/-- Characterization of `IsPosDef`. -/
@[grind =]
theorem isPosDef_iff {E : H →L[ℝ] H} :
    IsPosDef E ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ := Iff.rfl

/-- Every positive definite operator is positive semidefinite. -/
theorem IsPosDef.isPosSemidef {E : H →L[ℝ] H} (hE : IsPosDef E) : IsPosSemidef E := by
  obtain ⟨c, hc, hbound⟩ := hE
  intro x
  exact le_trans (by positivity) (hbound x)

/-- If $P : H \to_L H$ is symmetric and positive definite with modulus $c > 0$, then $P$ is a
metric operator with lower bound $c$ and upper bound $\|P\|$. -/
theorem isMetricOperator_of_isPosDefWith [CompleteSpace H] {P : H →L[ℝ] H}
    (hPsym : ContinuousLinearMap.adjoint P = P) {c : ℝ} (hP : IsPosDefWith c P) :
    IsMetricOperator P c ‖P‖ where
  isSymmetric x y := by
    have h := ContinuousLinearMap.adjoint_inner_right P x y
    rw [hPsym] at h
    exact h.symm
  pos_lower := hP.1
  lower_le x := by
    rw [real_inner_comm]
    exact hP.2 x
  le_upper x := by
    rw [real_inner_comm]
    calc ⟪P x, x⟫_ℝ ≤ |⟪P x, x⟫_ℝ| := le_abs_self _
      _ ≤ ‖P x‖ * ‖x‖ := abs_real_inner_le_norm (P x) x
      _ ≤ (‖P‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (P.le_opNorm x) (norm_nonneg x)
      _ = ‖P‖ * ‖x‖ ^ 2 := by ring

end Positivity

section SemiCoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded linear operator $E : H \to_L H$ is semi-coercive with modulus $c > 0$ if
$\langle E x, x \rangle \ge c \|x\|^2$ for all $x \in \mathrm{rge}(E + E^*)$. -/
@[nolint defsWithUnderscore]
def IsSemiCoerciveWith (c : ℝ) (E : H →L[ℝ] H) : Prop :=
  0 < c ∧ ∀ x ∈ Set.range (E + ContinuousLinearMap.adjoint E), c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ

/-- Characterization of `IsSemiCoerciveWith`. -/
@[grind =]
theorem isSemiCoerciveWith_iff {c : ℝ} {E : H →L[ℝ] H} :
    IsSemiCoerciveWith c E ↔
      0 < c ∧ ∀ x ∈ Set.range (E + ContinuousLinearMap.adjoint E),
        c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ := Iff.rfl

/-- A bounded linear operator $E : H \to_L H$ is semi-coercive if there exists $c > 0$ such
that $\langle E x, x \rangle \ge c \|x\|^2$ for all $x \in \mathrm{rge}(E + E^*)$. -/
@[nolint defsWithUnderscore]
def IsSemiCoercive (E : H →L[ℝ] H) : Prop :=
  ∃ c : ℝ, IsSemiCoerciveWith c E

/-- Characterization of `IsSemiCoercive`. -/
@[grind =]
theorem isSemiCoercive_iff {E : H →L[ℝ] H} :
    IsSemiCoercive E ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Set.range (E + ContinuousLinearMap.adjoint E),
        c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ := Iff.rfl

/-- In a finite-dimensional real Hilbert space, every positive semidefinite bounded linear
operator $D : H \to_L H$ is automatically semi-coercive. -/
theorem isSemiCoercive_of_isPosSemidef_of_finiteDimensional [FiniteDimensional ℝ H]
    {D : H →L[ℝ] H} (hD : IsPosSemidef D) :
    IsSemiCoercive D := by
  let S : H →L[ℝ] H := D + ContinuousLinearMap.adjoint D
  have hS_sym : ContinuousLinearMap.adjoint S = S := by
    simp [S, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  have hS_inner : ∀ y : H, ⟪S y, y⟫_ℝ = 2 * ⟪D y, y⟫_ℝ := fun y ↦ by
    simp only [S, add_apply, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    ring
  have hS_psd : ∀ y : H, 0 ≤ ⟪S y, y⟫_ℝ := fun y ↦ by
    rw [hS_inner]
    linarith [hD y]
  have hker_eq : ∀ y : H, ⟪D y, y⟫_ℝ = 0 → S y = 0 := by
    intro y hy0
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_zero_left]
    by_contra hne
    let t : ℝ := -⟪S y, z⟫_ℝ / (⟪S z, z⟫_ℝ + 1)
    have hquad := hS_psd (y + t • z)
    have hexp : ⟪S (y + t • z), y + t • z⟫_ℝ =
        ⟪S y, y⟫_ℝ + 2 * t * ⟪S y, z⟫_ℝ + t * (t * ⟪S z, z⟫_ℝ) := by
      have hsym_yz : ⟪S z, y⟫_ℝ = ⟪S y, z⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hS_sym, real_inner_comm]
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, hsym_yz]
      ring
    rw [hexp, hS_inner y, hy0, mul_zero, zero_add] at hquad
    have hdenom_pos : 0 < ⟪S z, z⟫_ℝ + 1 := by linarith [hS_psd z]
    have hcalc : 2 * t * ⟪S y, z⟫_ℝ + t * (t * ⟪S z, z⟫_ℝ) =
        -(⟪S y, z⟫_ℝ ^ 2) * (⟪S z, z⟫_ℝ + 2) / (⟪S z, z⟫_ℝ + 1) ^ 2 := by
      dsimp [t]
      field_simp
      ring
    rw [hcalc] at hquad
    have hnum_pos : 0 < ⟪S y, z⟫_ℝ ^ 2 * (⟪S z, z⟫_ℝ + 2) := by
      have hsq : 0 < ⟪S y, z⟫_ℝ ^ 2 := sq_pos_of_ne_zero hne
      have h2 : 0 < ⟪S z, z⟫_ℝ + 2 := by linarith [hS_psd z]
      positivity
    have hneg : -(⟪S y, z⟫_ℝ ^ 2) * (⟪S z, z⟫_ℝ + 2) / (⟪S z, z⟫_ℝ + 1) ^ 2 < 0 := by
      have hden2 : 0 < (⟪S z, z⟫_ℝ + 1) ^ 2 := sq_pos_of_ne_zero hdenom_pos.ne'
      exact div_neg_of_neg_of_pos (by linarith) hden2
    linarith
  let K : Set H := Set.range S ∩ Metric.sphere (0 : H) 1
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · exfalso
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨u, hu⟩ := hx
      have hmem : (‖x‖⁻¹ • x) ∈ K := by
        refine ⟨⟨‖x‖⁻¹ • u, by rw [map_smul, hu]⟩, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      rw [hK_empty] at hmem
      exact Set.notMem_empty _ hmem
  · have hR_closed : IsClosed (Set.range S) :=
      Submodule.isClosed_of_finiteDimensional (LinearMap.range S.toLinearMap)
    have hK_compact : IsCompact K := (isCompact_sphere (0 : H) 1).inter_left hR_closed
    have hcont : Continuous fun y : H ↦ ⟪D y, y⟫_ℝ :=
      D.continuous.inner continuous_id
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
    have hy₀_pos : 0 < ⟪D y₀, y₀⟫_ℝ := by
      have hge := hD y₀
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso
        have hSy₀ : S y₀ = 0 := hker_eq y₀ heq.symm
        obtain ⟨u, hSu⟩ := hy₀_mem.1
        have horth : ⟪y₀, y₀⟫_ℝ = 0 := by
          calc ⟪y₀, y₀⟫_ℝ = ⟪S u, y₀⟫_ℝ := by rw [hSu]
            _ = ⟪u, ContinuousLinearMap.adjoint S y₀⟫_ℝ :=
                (ContinuousLinearMap.adjoint_inner_right S u y₀).symm
            _ = ⟪u, S y₀⟫_ℝ := by rw [hS_sym]
            _ = 0 := by rw [hSy₀, inner_zero_right]
        have hy₀_zero : y₀ = 0 := inner_self_eq_zero.mp horth
        have hy₀_norm := hy₀_mem.2
        rw [hy₀_zero, mem_sphere_zero_iff_norm, norm_zero] at hy₀_norm
        norm_num at hy₀_norm
      · exact hlt
    refine ⟨⟪D y₀, y₀⟫_ℝ, hy₀_pos, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨v, hv⟩ := hx
      let u : H := ‖x‖⁻¹ • x
      have hu_mem : u ∈ K := by
        refine ⟨⟨‖x‖⁻¹ • v, by rw [map_smul, hv]⟩, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hle : ⟪D y₀, y₀⟫_ℝ ≤ ⟪D u, u⟫_ℝ := hy₀_min hu_mem
      have hDu : ⟪D u, u⟫_ℝ = ‖x‖⁻¹ ^ 2 * ⟪D x, x⟫_ℝ := by
        dsimp [u]
        rw [map_smul, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        ring
      rw [hDu] at hle
      have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)
      calc ⟪D y₀, y₀⟫_ℝ * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * ⟪D x, x⟫_ℝ) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle hsq_pos.le
        _ = ⟪D x, x⟫_ℝ := by
            field_simp

end SemiCoercivity

/-! ### Set-Valued Lur'e Operator, Equilibria, and Euler Discretizations -/

section LureSystem

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The set-valued operator
$\mathcal{H}_{\mathrm{orig}}(x) := f(x) + B(\mathcal{F}^{-1} + D)^{-1}(C x)$
governing the differential inclusion $\dot{x} \in -\mathcal{H}_{\mathrm{orig}}(x)$ of the
set-valued Lur'e dynamical system $(\mathcal{L})$. -/
@[nolint defsWithUnderscore]
def lureOperator (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁) (C : H₁ →L[ℝ] H₂) (D : H₂ →L[ℝ] H₂)
    (F : H₂ → Set H₂) (x : H₁) : Set H₁ :=
  opAdd (ofFun f) (fun z ↦ B '' opInv (opAdd (opInv F) (ofFun D)) (C z)) x

/-- Membership characterization for `lureOperator`. -/
@[grind =]
theorem mem_lureOperator_iff {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂}
    {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂} {x w : H₁} :
    w ∈ lureOperator f B C D F x ↔
      ∃ u : H₂, u ∈ F (C x - D u) ∧ f x + B u = w := by
  change w ∈ opAdd (ofFun f) (fun z ↦ B '' opInv (opAdd (opInv F) (ofFun D)) (C z)) x ↔ _
  rw [mem_opAdd_iff]
  constructor
  · rintro ⟨a, ha, b, ⟨u, hu, rfl⟩, rfl⟩
    rw [mem_ofFun_iff] at ha
    subst ha
    rw [mem_opInv_iff, mem_opAdd_iff] at hu
    obtain ⟨p, hp, q, hq, hpq⟩ := hu
    rw [mem_ofFun_iff] at hq
    subst hq
    rw [mem_opInv_iff] at hp
    have hp_eq : p = C x - D u := eq_sub_of_add_eq hpq
    exact ⟨u, hp_eq ▸ hp, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨f x, rfl, B u, ⟨u, ?_, rfl⟩, rfl⟩
    rw [mem_opInv_iff, mem_opAdd_iff]
    refine ⟨C x - D u, ?_, D u, rfl, sub_add_cancel (C x) (D u)⟩
    rwa [mem_opInv_iff]

/-- The set of equilibrium points $x^* \in H_1$ satisfying
$0 \in f(x^*) + B(\mathcal{F}^{-1} + D)^{-1}(C x^*)$. -/
@[nolint defsWithUnderscore]
def equilibriumSet (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁) (C : H₁ →L[ℝ] H₂) (D : H₂ →L[ℝ] H₂)
    (F : H₂ → Set H₂) : Set H₁ :=
  zeroSet (lureOperator f B C D F)

/-- Predicate asserting that $x^* \in H_1$ is an equilibrium point of the set-valued Lur'e
dynamical system $(\mathcal{L})$. -/
@[nolint defsWithUnderscore]
def IsLureEquilibrium (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁) (C : H₁ →L[ℝ] H₂) (D : H₂ →L[ℝ] H₂)
    (F : H₂ → Set H₂) (x : H₁) : Prop :=
  x ∈ equilibriumSet f B C D F

/-- Membership characterization for `equilibriumSet`. -/
@[simp, grind =]
theorem mem_equilibriumSet_iff {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂}
    {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂} {x : H₁} :
    x ∈ equilibriumSet f B C D F ↔ IsLureEquilibrium f B C D F x := Iff.rfl

/-- Characterization of `IsLureEquilibrium`. -/
@[grind =]
theorem isLureEquilibrium_iff {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂}
    {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂} {x : H₁} :
    IsLureEquilibrium f B C D F x ↔ ∃ u : H₂, u ∈ F (C x - D u) ∧ f x + B u = 0 := by
  change x ∈ zeroSet (lureOperator f B C D F) ↔ _
  rw [mem_zeroSet_iff, mem_lureOperator_iff]

/-- One step of the fully implicit Euler discretization
$\frac{x_{n+1} - x_n}{h} \in -f(x_{n+1}) - B(\mathcal{F}^{-1} + D)^{-1}(C x_{n+1})$. -/
@[nolint defsWithUnderscore]
def IsImplicitDiscretizationStep (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (h : ℝ) (x_n x_next : H₁) : Prop :=
  ∃ u : H₂, u ∈ F (C x_next - D u) ∧ h⁻¹ • (x_next - x_n) = -f x_next - B u

/-- One step of the semi-implicit Euler discretization
$\frac{x_{n+1} - x_n}{h} \in -f(x_n) - B(\mathcal{F}^{-1} + D)^{-1}(C x_{n+1})$. -/
@[nolint defsWithUnderscore]
def IsSemiImplicitDiscretizationStep (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) (h : ℝ) (x_n x_next : H₁) : Prop :=
  ∃ u : H₂, u ∈ F (C x_next - D u) ∧ h⁻¹ • (x_next - x_n) = -f x_n - B u

/-- Reduction of the fully implicit Euler discretization step to a shifted equilibrium inclusion
$0 \in (f(x_{n+1}) + h^{-1}(x_{n+1} - x_n)) + B(\mathcal{F}^{-1} + D)^{-1}(C x_{n+1})$. -/
theorem isImplicitDiscretizationStep_iff_mem_zeroSet {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁}
    {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂} {h : ℝ} {x_n x_next : H₁} :
    IsImplicitDiscretizationStep f B C D F h x_n x_next ↔
      IsLureEquilibrium (fun z ↦ f z + h⁻¹ • (z - x_n)) B C D F x_next := by
  rw [IsImplicitDiscretizationStep, isLureEquilibrium_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro heq
    calc (f x_next + h⁻¹ • (x_next - x_n)) + B u
        = f x_next + (-f x_next - B u) + B u := by rw [heq]
      _ = 0 := by abel
  · intro hzero
    calc h⁻¹ • (x_next - x_n)
        = (f x_next + h⁻¹ • (x_next - x_n) + B u) - f x_next - B u := by abel
      _ = -f x_next - B u := by rw [hzero]; abel

/-- Reduction of the semi-implicit Euler discretization step to a shifted equilibrium inclusion
$0 \in (f(x_n) + h^{-1}(x_{n+1} - x_n)) + B(\mathcal{F}^{-1} + D)^{-1}(C x_{n+1})$. -/
theorem isSemiImplicitDiscretizationStep_iff_mem_zeroSet {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁}
    {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂} {h : ℝ} {x_n x_next : H₁} :
    IsSemiImplicitDiscretizationStep f B C D F h x_n x_next ↔
      IsLureEquilibrium (fun z ↦ f x_n + h⁻¹ • (z - x_n)) B C D F x_next := by
  rw [IsSemiImplicitDiscretizationStep, isLureEquilibrium_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro heq
    calc (f x_n + h⁻¹ • (x_next - x_n)) + B u
        = f x_n + (-f x_n - B u) + B u := by rw [heq]
      _ = 0 := by abel
  · intro hzero
    calc h⁻¹ • (x_next - x_n)
        = (f x_n + h⁻¹ • (x_next - x_n) + B u) - f x_n - B u := by abel
      _ = -f x_n - B u := by rw [hzero]; abel

end LureSystem

/-! ### Minty's Theorem and Metric-Preconditioned Resolvents -/

section Preliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Minty's characterization**: on a real Hilbert space, a monotone set-valued operator
$\mathcal{F} : H \to \mathcal{P}(H)$ is maximal monotone if and only if
$\mathrm{rge}(\mathcal{F} + \lambda I) = H$ for some $\lambda > 0$. -/
theorem isMaximalMonotone_iff_exists_range_add_smul_eq_univ {F : H → Set H}
    (hF : IsSetMonotone F) :
    IsMaximalMonotone F ↔ ∃ lam : ℝ, 0 < lam ∧ ∀ y : H, ∃ x : H, y - lam • x ∈ F x := by
  constructor
  · intro hmax
    refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    simpa only [one_smul] using hmax.surjective_id_add y
  · rintro ⟨lam, hlam, hsurj⟩
    have hscaled : IsMaximalMonotone (opSmul lam⁻¹ F) := by
      refine (isSetMonotone_opSmul (inv_nonneg.mpr hlam.le)
        hF).isMaximalMonotone_of_surjective_id_add fun z ↦ ?_
      obtain ⟨x, hx⟩ := hsurj (lam • z)
      refine ⟨x, lam • z - lam • x, hx, ?_⟩
      dsimp only
      rw [smul_sub, inv_smul_smul₀ hlam.ne', inv_smul_smul₀ hlam.ne']
    have hback := hscaled.opSmul hlam
    rwa [opSmul_smul, mul_inv_cancel₀ hlam.ne', opSmul_one] at hback

/-- **Well-definedness and Lipschitz continuity of $J^E_{\mathcal{F}} := (E + \mathcal{F})^{-1}$**:
if $\mathcal{F} : H \to \mathcal{P}(H)$ is maximal monotone and $E : H \to_L H$ is positive
definite with modulus $c > 0$, then for every $x \in H$ there exists a unique $y \in H$ such
that $x - E y \in \mathcal{F}(y)$, namely $y = J^E_{\mathcal{F}}(x)$, and $J^E_{\mathcal{F}}$
is $c^{-1}$-Lipschitz continuous. -/
theorem metricResolvent_singleValued_fullDomain_lipschitz {F : H → Set H}
    (hF : IsMaximalMonotone F) {E : H →L[ℝ] H} {c : ℝ} (hE : IsPosDefWith c E) :
    (∀ x : H, ∃! y : H, x - E y ∈ F y) ∧
      (∀ x : H, x - E (metricResolvent E F x) ∈ F (metricResolvent E F x)) ∧
      LipschitzWith (Real.toNNReal c⁻¹) (metricResolvent E F) := by
  have hE' : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪y, E y⟫_ℝ := fun y ↦ by
    rw [real_inner_comm]
    exact hE.2 y
  exact ⟨fun x ↦ hF.existsUnique_metricResolvent_mem hE.1 hE' x,
    fun x ↦ hF.metricResolvent_spec hE.1 hE' x,
    hF.lipschitzWith_metricResolvent hE.1 hE'⟩

end Preliminaries

/-! ### P-Passivity and Block-Operator Characterization -/

section Passivity

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The system $(f, B, C, D)$ is $P$-passive if $P : H_1 \to_L H_1$ is symmetric and positive
definite and for all $x_1, x_2 \in H_1$ and $y_1, y_2 \in H_2$,
$$\langle P(f(x_1) - f(x_2)), x_1 - x_2 \rangle + \langle (P B - C^*)(y_1 - y_2), x_1 - x_2 \rangle
  + \langle D(y_1 - y_2), y_1 - y_2 \rangle \ge 0.$$ -/
@[nolint defsWithUnderscore]
def IsPPassive (P : H₁ →L[ℝ] H₁) (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁) (C : H₁ →L[ℝ] H₂)
    (D : H₂ →L[ℝ] H₂) : Prop :=
  ContinuousLinearMap.adjoint P = P ∧ IsPosDef P ∧
    ∀ (x₁ x₂ : H₁) (y₁ y₂ : H₂),
      0 ≤ ⟪P (f x₁ - f x₂), x₁ - x₂⟫_ℝ +
        ⟪(P.comp B - ContinuousLinearMap.adjoint C) (y₁ - y₂), x₁ - x₂⟫_ℝ +
        ⟪D (y₁ - y₂), y₁ - y₂⟫_ℝ

/-- Characterization of `IsPPassive`. -/
@[grind =]
theorem isPPassive_iff {P : H₁ →L[ℝ] H₁} {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂}
    {D : H₂ →L[ℝ] H₂} :
    IsPPassive P f B C D ↔
      ContinuousLinearMap.adjoint P = P ∧ IsPosDef P ∧
        ∀ (x₁ x₂ : H₁) (y₁ y₂ : H₂),
          0 ≤ ⟪P (f x₁ - f x₂), x₁ - x₂⟫_ℝ +
            ⟪(P.comp B - ContinuousLinearMap.adjoint C) (y₁ - y₂), x₁ - x₂⟫_ℝ +
            ⟪D (y₁ - y₂), y₁ - y₂⟫_ℝ := Iff.rfl

/-- If $(f, B, C, D)$ is $P$-passive, then $P \circ f$ is monotone. -/
theorem IsPPassive.isMonotoneOperator_comp {P : H₁ →L[ℝ] H₁} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂}
    (hp : IsPPassive P f B C D) :
    IsMonotoneOperator (P ∘ f) := by
  intro x₁ x₂
  have h := hp.2.2 x₁ x₂ 0 0
  simpa only [sub_self, map_zero, inner_zero_left, add_zero, Function.comp_apply, map_sub] using h

/-- If $(f, B, C, D)$ is $P$-passive, then $D$ is positive semidefinite (hence monotone). -/
theorem IsPPassive.isPosSemidef_D {P : H₁ →L[ℝ] H₁} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂}
    (hp : IsPPassive P f B C D) :
    IsPosSemidef D := by
  intro y
  have h := hp.2.2 0 0 y 0
  simpa only [sub_self, map_zero, inner_zero_right, zero_add, sub_zero] using h

/-- For a linear state map $A : H_1 \to_L H_1$, $(A, B, C, D)$ is $P$-passive if and only if
$P$ is symmetric positive definite and the block operator
$\begin{pmatrix} P A + A^* P & P B - C^* \\ B^* P - C & D + D^* \end{pmatrix}$ on
`WithLp 2 (H₁ × H₂)` is positive semidefinite. -/
theorem isPPassive_linear_iff_block_posSemidef {P A : H₁ →L[ℝ] H₁} {B : H₂ →L[ℝ] H₁}
    {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} :
    IsPPassive P A B C D ↔
      ContinuousLinearMap.adjoint P = P ∧ IsPosDef P ∧
      ∀ z : WithLp 2 (H₁ × H₂),
        0 ≤ ⟪(P.comp A + (ContinuousLinearMap.adjoint A).comp P) z.ofLp.1 +
              (P.comp B - ContinuousLinearMap.adjoint C) z.ofLp.2, z.ofLp.1⟫_ℝ +
            ⟪((ContinuousLinearMap.adjoint B).comp P - C) z.ofLp.1 +
              (D + ContinuousLinearMap.adjoint D) z.ofLp.2, z.ofLp.2⟫_ℝ := by
  refine and_congr_right fun hPsym ↦ and_congr_right fun _ ↦ ?_
  have hquad_eq : ∀ (x : H₁) (y : H₂),
      ⟪(P.comp A + (ContinuousLinearMap.adjoint A).comp P) x +
          (P.comp B - ContinuousLinearMap.adjoint C) y, x⟫_ℝ +
        ⟪((ContinuousLinearMap.adjoint B).comp P - C) x +
          (D + ContinuousLinearMap.adjoint D) y, y⟫_ℝ =
      2 * (⟪P (A x), x⟫_ℝ + ⟪(P.comp B - ContinuousLinearMap.adjoint C) y, x⟫_ℝ +
        ⟪D y, y⟫_ℝ) := by
    intro x y
    have h1 : ⟪((ContinuousLinearMap.adjoint A).comp P) x, x⟫_ℝ = ⟪P (A x), x⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.adjoint_inner_right P x (A x), hPsym, real_inner_comm]
    have h2 : ⟪((ContinuousLinearMap.adjoint B).comp P - C) x, y⟫_ℝ =
        ⟪(P.comp B - ContinuousLinearMap.adjoint C) y, x⟫_ℝ := by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
        ContinuousLinearMap.adjoint_inner_left]
      rw [← ContinuousLinearMap.adjoint_inner_right P x (B y), hPsym,
        real_inner_comm (P (B y)) x, real_inner_comm (C x) y]
    have h3 : ⟪(ContinuousLinearMap.adjoint D) y, y⟫_ℝ = ⟪D y, y⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [add_apply, add_apply, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      ContinuousLinearMap.comp_apply P A, h1, h2, h3]
    ring
  constructor
  · intro hpass z
    have h0 := hpass z.ofLp.1 0 z.ofLp.2 0
    simp only [sub_zero, map_zero] at h0
    rw [hquad_eq]
    linarith
  · intro hblock x₁ x₂ y₁ y₂
    have hz := hblock (WithLp.toLp 2 (x₁ - x₂, y₁ - y₂))
    rw [hquad_eq] at hz
    dsimp only [WithLp.ofLp_toLp] at hz
    rw [← map_sub A x₁ x₂]
    linarith

end Passivity

/-! ### Standing Assumptions (Section 3) -/

section Assumptions

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Assumption 1**: $f : H_1 \to H_1$ is $L_f$-Lipschitz continuous,
$B : H_2 \to_L H_1$, $C : H_1 \to_L H_2$, $D : H_2 \to_L H_2$ are bounded linear, there exists a
symmetric positive definite $P : H_1 \to_L H_1$ with $P B = C^*$, and both $P \circ f$ and $D$
are monotone. -/
@[nolint defsWithUnderscore]
def Assumption1 (P : H₁ →L[ℝ] H₁) (L_f : ℝ) (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁)
    (C : H₁ →L[ℝ] H₂) (D : H₂ →L[ℝ] H₂) : Prop :=
  0 ≤ L_f ∧ (∀ u v : H₁, ‖f u - f v‖ ≤ L_f * ‖u - v‖) ∧
    ContinuousLinearMap.adjoint P = P ∧ IsPosDef P ∧
    P.comp B = ContinuousLinearMap.adjoint C ∧
    IsMonotoneOperator (P ∘ f) ∧ IsPosSemidef D

/-- Characterization of `Assumption1`. -/
@[grind =]
theorem assumption1_iff {P : H₁ →L[ℝ] H₁} {L_f : ℝ} {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁}
    {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} :
    Assumption1 P L_f f B C D ↔
      0 ≤ L_f ∧ (∀ u v : H₁, ‖f u - f v‖ ≤ L_f * ‖u - v‖) ∧
        ContinuousLinearMap.adjoint P = P ∧ IsPosDef P ∧
        P.comp B = ContinuousLinearMap.adjoint C ∧
        IsMonotoneOperator (P ∘ f) ∧ IsPosSemidef D := Iff.rfl

/-- Under Assumption 1, the system $(f, B, C, D)$ is $P$-passive. -/
theorem Assumption1.isPPassive {P : H₁ →L[ℝ] H₁} {L_f : ℝ} {f : H₁ → H₁}
    {B : H₂ →L[ℝ] H₁} {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂}
    (h1 : Assumption1 P L_f f B C D) :
    IsPPassive P f B C D := by
  refine ⟨h1.2.2.1, h1.2.2.2.1, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  have hPf : 0 ≤ ⟪P (f x₁ - f x₂), x₁ - x₂⟫_ℝ := by
    rw [map_sub]
    exact h1.2.2.2.2.2.1 x₁ x₂
  have hcross : (P.comp B - ContinuousLinearMap.adjoint C) (y₁ - y₂) = 0 := by
    rw [h1.2.2.2.2.1, sub_self, zero_apply]
  rw [hcross, inner_zero_left, add_zero]
  exact add_nonneg hPf (h1.2.2.2.2.2.2 (y₁ - y₂))

/-- **Assumption 2**: $\mathcal{F} : H_2 \to \mathcal{P}(H_2)$ is maximal monotone. -/
@[nolint defsWithUnderscore]
def Assumption2 (F : H₂ → Set H₂) : Prop :=
  IsMaximalMonotone F

omit [CompleteSpace H₂] in
/-- Characterization of `Assumption2`. -/
@[simp, grind =]
theorem assumption2_iff {F : H₂ → Set H₂} :
    Assumption2 F ↔ IsMaximalMonotone F := Iff.rfl

/-- **Assumption 3**: $0 \in \mathrm{ri}(\mathrm{rge}(C) - \mathrm{rge}(\mathcal{F}^{-1} + D))$
(taken in the closed affine hull), where
$\mathrm{rge}(\mathcal{F}^{-1} + D) = \mathrm{dom}((\mathcal{F}^{-1} + D)^{-1})$. -/
@[nolint defsWithUnderscore]
def Assumption3 (C : H₁ →L[ℝ] H₂) (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) : Prop :=
  (0 : H₂) ∈ closedRelInterior
    (Set.range C - effectiveDomain (opInv (opAdd (opInv F) (ofFun D))))

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Characterization of `Assumption3`. -/
@[simp, grind =]
theorem assumption3_iff {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂} :
    Assumption3 C D F ↔
      (0 : H₂) ∈ closedRelInterior
        (Set.range C - effectiveDomain (opInv (opAdd (opInv F) (ofFun D)))) := Iff.rfl

/-- **Assumption 1'**: $(f, B, C, D)$ is $P$-passive, $f : H_1 \to H_1$ is $L_f$-Lipschitz
continuous, and $D : H_2 \to_L H_2$ is semi-coercive with modulus $c > 0$. -/
@[nolint defsWithUnderscore]
def Assumption1Prime (P : H₁ →L[ℝ] H₁) (L_f c : ℝ) (f : H₁ → H₁) (B : H₂ →L[ℝ] H₁)
    (C : H₁ →L[ℝ] H₂) (D : H₂ →L[ℝ] H₂) : Prop :=
  IsPPassive P f B C D ∧ 0 ≤ L_f ∧ (∀ u v : H₁, ‖f u - f v‖ ≤ L_f * ‖u - v‖) ∧
    IsSemiCoerciveWith c D

/-- Characterization of `Assumption1Prime`. -/
@[grind =]
theorem assumption1Prime_iff {P : H₁ →L[ℝ] H₁} {L_f c : ℝ} {f : H₁ → H₁} {B : H₂ →L[ℝ] H₁}
    {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} :
    Assumption1Prime P L_f c f B C D ↔
      IsPPassive P f B C D ∧ 0 ≤ L_f ∧ (∀ u v : H₁, ‖f u - f v‖ ≤ L_f * ‖u - v‖) ∧
        IsSemiCoerciveWith c D := Iff.rfl

/-- **Assumption 4**: there exists $y_0 \in H_2$ such that whenever
$C x \in \mathrm{rge}(\mathcal{F}^{-1} + D)$, the intersection
$(y_0 + \mathrm{rge}(D + D^*)) \cap (\mathcal{F}^{-1} + D)^{-1}(C x)$ is nonempty. -/
@[nolint defsWithUnderscore]
def Assumption4 (C : H₁ →L[ℝ] H₂) (D : H₂ →L[ℝ] H₂) (F : H₂ → Set H₂) : Prop :=
  ∃ y₀ : H₂, ∀ x : H₁,
    C x ∈ effectiveDomain (opInv (opAdd (opInv F) (ofFun D))) →
    ∃ w ∈ Set.range (D + ContinuousLinearMap.adjoint D),
      y₀ + w ∈ opInv (opAdd (opInv F) (ofFun D)) (C x)

omit [CompleteSpace H₁] in
/-- Characterization of `Assumption4`. -/
@[grind =]
theorem assumption4_iff {C : H₁ →L[ℝ] H₂} {D : H₂ →L[ℝ] H₂} {F : H₂ → Set H₂} :
    Assumption4 C D F ↔
      ∃ y₀ : H₂, ∀ x : H₁,
        C x ∈ effectiveDomain (opInv (opAdd (opInv F) (ofFun D))) →
        ∃ w ∈ Set.range (D + ContinuousLinearMap.adjoint D),
          y₀ + w ∈ opInv (opAdd (opInv F) (ofFun D)) (C x) := Iff.rfl

end Assumptions

end Papers.arxiv_2505_15006
