module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassin Bahid, Eduardo Corona, Nancy
   Rodriguez, "A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social
   Phenomena", arXiv:2512.10027 (v1), https://arxiv.org/abs/2512.10027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Banach State Space, Encounter Loss, and Abstract Bilinear Kinetic Well-Posedness

This module formalizes the functional-analytic framework, encounter loss operator, mass
conservation identities, and abstract positive mass-conserving bilinear kinetic well-posedness
engine for multi-subsystem integro-differential kinetic equations under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.10027».SubsystemL1` and `Papers.«arxiv-2512.10027».KineticSpace`:
  the Banach state space $\mathbf{X} = \bigoplus_{i=1}^n L^1(D_i)$ equipped with the $\ell^1$
  direct-sum norm $\|f\| = \sum_{i=1}^n \|f_i\|_{L^1(D_i)}$.
- `Papers.«arxiv-2512.10027».IsNonnegState`, `Papers.«arxiv-2512.10027».subsystemMass`, and
  `Papers.«arxiv-2512.10027».totalMass`: non-negative density cone (closed and convex in
  `KineticSpace n D`), per-subsystem mass, and continuous linear total mass functional.
- `Papers.«arxiv-2512.10027».kineticLoss` and `Papers.«arxiv-2512.10027».kineticLossCLM`:
  the bilinear encounter outflow operator, its norm bound, non-negativity, dominance under
  bounded encounter rates, and exact Fubini mass formula.
- `Papers.«arxiv-2512.10027».bilinearKineticField`,
  `Papers.«arxiv-2512.10027».existsUnique_bilinear_kinetic_solution_Icc`, and
  `Papers.«arxiv-2512.10027».existsUnique_bilinear_kinetic_solution_Ici`: abstract global $C^1$
  existence, uniqueness, positivity preservation, and unit-mass conservation for any continuous
  bilinear gain operator balancing the encounter loss mass.

## Source correspondence

- `main.tex`, Sections 2.1–2.3 (Equation (1), Theorem 1) and Appendix A.

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2512_10027

/-! ### Banach state space, non-negative cone, and mass functionals -/

/-- Space $L^1(D_i)$ of integrable microstate densities on the domain $D_i \subseteq \mathbb{R}$
of subsystem $i$. -/
abbrev SubsystemL1 {n : ℕ} (D : Fin n → Set ℝ) (i : Fin n) : Type :=
  MeasureTheory.Lp ℝ 1 (Measure.restrict volume (D i))

/-- Banach state space $\mathbf{X} = \bigoplus_{i=1}^n L^1(D_i)$ of an $n$-subsystem kinetic
model equipped with the $\ell^1$ sum norm $\|f\| = \sum_{i=1}^n \|f_i\|_{L^1(D_i)}$. -/
abbrev KineticSpace (n : ℕ) (D : Fin n → Set ℝ) : Type :=
  PiLp 1 (SubsystemL1 D)

/-- The $\ell^1$-sum norm identity on `KineticSpace n D`. -/
theorem kineticSpace_norm_eq {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D) :
    ‖f‖ = ∑ i : Fin n, ‖f i‖ :=
  PiLp.norm_eq_of_L1 f

/-- A kinetic state $f = (f_1, \dots, f_n)$ is non-negative if each component density $f_i$ is
almost everywhere non-negative on its microstate domain $D_i$. -/
def IsNonnegState {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D) : Prop :=
  ∀ i : Fin n, 0 ≤ᵐ[Measure.restrict volume (D i)] (f i : ℝ → ℝ)

/-- Unfolding lemma for `IsNonnegState`. -/
theorem isNonnegState_def {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D) :
    IsNonnegState f = ∀ i : Fin n, 0 ≤ᵐ[Measure.restrict volume (D i)] (f i : ℝ → ℝ) := by rfl

/-- Componentwise characterization of `IsNonnegState`. -/
@[simp, grind =]
theorem isNonnegState_iff {n : ℕ} {D : Fin n → Set ℝ} {f : KineticSpace n D} :
    IsNonnegState f ↔ ∀ i : Fin n, 0 ≤ᵐ[Measure.restrict volume (D i)] (f i : ℝ → ℝ) := by rfl

/-- Characterization of `IsNonnegState` via the order on each $L^1(D_i)$ factor. -/
theorem isNonnegState_iff_nonneg {n : ℕ} {D : Fin n → Set ℝ} {f : KineticSpace n D} :
    IsNonnegState f ↔ ∀ i : Fin n, 0 ≤ f i := by
  simp_rw [isNonnegState_iff, Lp.coeFn_nonneg]

/-- The zero state is non-negative. -/
theorem isNonnegState_zero {n : ℕ} {D : Fin n → Set ℝ} :
    IsNonnegState (0 : KineticSpace n D) := by
  rw [isNonnegState_iff_nonneg]; exact fun _ ↦ le_rfl

/-- Non-negative kinetic states are closed under addition. -/
theorem IsNonnegState.add {n : ℕ} {D : Fin n → Set ℝ} {f g : KineticSpace n D}
    (hf : IsNonnegState f) (hg : IsNonnegState g) : IsNonnegState (f + g) := by
  rw [isNonnegState_iff_nonneg] at hf hg ⊢
  exact fun i ↦ add_nonneg (hf i) (hg i)

/-- Non-negative kinetic states are closed under finite sums. -/
theorem isNonnegState_sum {n : ℕ} {D : Fin n → Set ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → KineticSpace n D) (hf : ∀ a ∈ s, IsNonnegState (f a)) :
    IsNonnegState (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isNonnegState_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Non-negative kinetic states are closed under non-negative scalar multiplication. -/
theorem IsNonnegState.smul {n : ℕ} {D : Fin n → Set ℝ} {c : ℝ} {f : KineticSpace n D}
    (hc : 0 ≤ c) (hf : IsNonnegState f) : IsNonnegState (c • f) := by
  rw [isNonnegState_iff] at hf ⊢
  intro i
  change 0 ≤ᵐ[Measure.restrict volume (D i)] ((c • f i : SubsystemL1 D i) : ℝ → ℝ)
  filter_upwards [Lp.coeFn_smul c (f i), hf i] with u hsmul hfu
  rw [hsmul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc hfu

/-- The cone of non-negative states in `KineticSpace n D` is convex. -/
theorem convex_setOf_isNonnegState {n : ℕ} {D : Fin n → Set ℝ} :
    Convex ℝ {f : KineticSpace n D | IsNonnegState f} :=
  fun _ hf _ hg _ _ ha hb _ ↦ (hf.smul ha).add (hg.smul hb)

/-- The cone of non-negative states in `KineticSpace n D` is closed in the norm topology. -/
theorem isClosed_setOf_isNonnegState {n : ℕ} {D : Fin n → Set ℝ} :
    IsClosed {f : KineticSpace n D | IsNonnegState f} := by
  have heq : {f : KineticSpace n D | IsNonnegState f} =
      ⋂ i : Fin n, (fun f : KineticSpace n D ↦ f i) ⁻¹' Set.Ici (0 : SubsystemL1 D i) := by
    ext f; rw [Set.mem_ofPred_eq, isNonnegState_iff_nonneg, Set.mem_iInter]; rfl
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 1 (SubsystemL1 D) i)

/-- Mass $\int_{D_i} f_i(u)\,du$ of subsystem $i$ in state $f$. -/
noncomputable def subsystemMass {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D)
    (i : Fin n) : ℝ :=
  ∫ u, (f i : ℝ → ℝ) u ∂(Measure.restrict volume (D i))

/-- Unfolding lemma for `subsystemMass`. -/
theorem subsystemMass_def {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D) (i : Fin n) :
    subsystemMass f i = ∫ u, (f i : ℝ → ℝ) u ∂(Measure.restrict volume (D i)) := by rfl

/-- Zero state has zero subsystem mass. -/
@[simp, grind =]
theorem subsystemMass_zero {n : ℕ} {D : Fin n → Set ℝ} (i : Fin n) :
    subsystemMass (0 : KineticSpace n D) i = 0 := by
  rw [subsystemMass_def]
  have h0 : (((0 : KineticSpace n D) i : SubsystemL1 D i) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      0 := Lp.coeFn_zero ℝ 1 _
  rw [integral_congr_ae h0]; simp

/-- Additivity of `subsystemMass`. -/
@[simp, grind =]
theorem subsystemMass_add {n : ℕ} {D : Fin n → Set ℝ} (f g : KineticSpace n D) (i : Fin n) :
    subsystemMass (f + g) i = subsystemMass f i + subsystemMass g i := by
  rw [subsystemMass_def, subsystemMass_def, subsystemMass_def]
  have hfg : (((f + g) i : SubsystemL1 D i) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      (f i : ℝ → ℝ) + (g i : ℝ → ℝ) := Lp.coeFn_add (f i) (g i)
  rw [integral_congr_ae hfg]
  exact integral_add (L1.integrable_coeFn (f i)) (L1.integrable_coeFn (g i))

/-- Subtraction rule for `subsystemMass`. -/
@[simp, grind =]
theorem subsystemMass_sub {n : ℕ} {D : Fin n → Set ℝ} (f g : KineticSpace n D) (i : Fin n) :
    subsystemMass (f - g) i = subsystemMass f i - subsystemMass g i := by
  rw [subsystemMass_def, subsystemMass_def, subsystemMass_def]
  have hfg : (((f - g) i : SubsystemL1 D i) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      (f i : ℝ → ℝ) - (g i : ℝ → ℝ) := Lp.coeFn_sub (f i) (g i)
  rw [integral_congr_ae hfg]
  exact integral_sub (L1.integrable_coeFn (f i)) (L1.integrable_coeFn (g i))

/-- Scalar multiplication rule for `subsystemMass`. -/
@[simp, grind =]
theorem subsystemMass_smul {n : ℕ} {D : Fin n → Set ℝ} (c : ℝ) (f : KineticSpace n D)
    (i : Fin n) : subsystemMass (c • f) i = c * subsystemMass f i := by
  rw [subsystemMass_def, subsystemMass_def]
  have hcf : (((c • f) i : SubsystemL1 D i) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      fun u ↦ c * (f i : ℝ → ℝ) u := Lp.coeFn_smul c (f i)
  rw [integral_congr_ae hcf, integral_const_mul]

/-- Bound on subsystem mass by component $L^1$ norm. -/
theorem abs_subsystemMass_le_norm {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D)
    (i : Fin n) : |subsystemMass f i| ≤ ‖f i‖ := by
  rw [subsystemMass_def, L1.norm_eq_integral_norm]
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm ((f i : SubsystemL1 D i) : ℝ → ℝ)

/-- Non-negative states have non-negative subsystem masses. -/
theorem subsystemMass_nonneg_of_isNonnegState {n : ℕ} {D : Fin n → Set ℝ}
    {f : KineticSpace n D} (hf : IsNonnegState f) (i : Fin n) : 0 ≤ subsystemMass f i :=
  integral_nonneg_of_ae (isNonnegState_iff.mp hf i)

/-- For a non-negative state, the subsystem mass equals the component $L^1$ norm. -/
theorem subsystemMass_eq_norm_of_isNonnegState {n : ℕ} {D : Fin n → Set ℝ}
    {f : KineticSpace n D} (hf : IsNonnegState f) (i : Fin n) : subsystemMass f i = ‖f i‖ := by
  rw [subsystemMass_def, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [isNonnegState_iff.mp hf i] with u hu
  exact (Real.norm_of_nonneg hu).symm

/-- Total mass $\sum_{i=1}^n \int_{D_i} f_i(u)\,du$ across all $n$ subsystems. -/
noncomputable def totalMass {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D) : ℝ :=
  ∑ i : Fin n, subsystemMass f i

/-- Unfolding lemma for `totalMass`. -/
theorem totalMass_def {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D) :
    totalMass f = ∑ i : Fin n, subsystemMass f i := by rfl

/-- Zero state has zero total mass. -/
@[simp, grind =]
theorem totalMass_zero {n : ℕ} {D : Fin n → Set ℝ} : totalMass (0 : KineticSpace n D) = 0 := by
  simp [totalMass_def]

/-- Additivity of `totalMass`. -/
@[simp, grind =]
theorem totalMass_add {n : ℕ} {D : Fin n → Set ℝ} (f g : KineticSpace n D) :
    totalMass (f + g) = totalMass f + totalMass g := by
  simp [totalMass_def, Finset.sum_add_distrib]

/-- Subtraction rule for `totalMass`. -/
@[simp, grind =]
theorem totalMass_sub {n : ℕ} {D : Fin n → Set ℝ} (f g : KineticSpace n D) :
    totalMass (f - g) = totalMass f - totalMass g := by
  simp [totalMass_def, Finset.sum_sub_distrib]

/-- Scalar multiplication rule for `totalMass`. -/
@[simp, grind =]
theorem totalMass_smul {n : ℕ} {D : Fin n → Set ℝ} (c : ℝ) (f : KineticSpace n D) :
    totalMass (c • f) = c * totalMass f := by
  simp [totalMass_def, Finset.mul_sum]

/-- Finite sum rule for `totalMass`. -/
theorem totalMass_sum {n : ℕ} {D : Fin n → Set ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → KineticSpace n D) :
    totalMass (∑ a ∈ s, f a) = ∑ a ∈ s, totalMass (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The total mass functional is 1-Lipschitz bounded by the `KineticSpace` norm. -/
theorem abs_totalMass_le_norm {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D) :
    |totalMass f| ≤ ‖f‖ := by
  rw [totalMass_def, kineticSpace_norm_eq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_subsystemMass_le_norm f i)

/-- Non-negative states have non-negative total mass. -/
theorem totalMass_nonneg_of_isNonnegState {n : ℕ} {D : Fin n → Set ℝ} {f : KineticSpace n D}
    (hf : IsNonnegState f) : 0 ≤ totalMass f :=
  Finset.sum_nonneg fun i _ ↦ subsystemMass_nonneg_of_isNonnegState hf i

/-- On the non-negative cone, `totalMass` coincides with the `KineticSpace` norm. -/
theorem totalMass_eq_norm_of_isNonnegState {n : ℕ} {D : Fin n → Set ℝ} {f : KineticSpace n D}
    (hf : IsNonnegState f) : totalMass f = ‖f‖ := by
  rw [totalMass_def, kineticSpace_norm_eq]
  exact Finset.sum_congr rfl fun i _ ↦ subsystemMass_eq_norm_of_isNonnegState hf i

/-- Continuous linear map packaging `totalMass : KineticSpace n D →L[ℝ] ℝ`. -/
noncomputable def totalMassCLM {n : ℕ} {D : Fin n → Set ℝ} : KineticSpace n D →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := totalMass, map_add' := totalMass_add, map_smul' := fun c f ↦ by simp } 1
    (fun f ↦ by simpa [Real.norm_eq_abs] using abs_totalMass_le_norm f)

/-- Evaluation of `totalMassCLM` agrees with `totalMass`. -/
@[simp, grind =]
theorem totalMassCLM_apply {n : ℕ} {D : Fin n → Set ℝ} (f : KineticSpace n D) :
    totalMassCLM f = totalMass f := by rfl

/-! ### Encounter loss operator -/

/-- Pointwise representative of the encounter outflow density
$f_i(u) \sum_{k=1}^n \int_{D_k} \eta_{ik}(u, x) g_k(x)\,dx$ in subsystem $i$. -/
noncomputable def kineticLossRaw {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (f g : KineticSpace n D) (i : Fin n) (u : ℝ) : ℝ :=
  (f i : ℝ → ℝ) u * ∑ k : Fin n, ∫ x in D k, η i k u x * (g k : ℝ → ℝ) x

/-- Unfolding lemma for `kineticLossRaw`. -/
theorem kineticLossRaw_def {n : ℕ} (D : Fin n → Set ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (f g : KineticSpace n D) (i : Fin n) (u : ℝ) :
    kineticLossRaw D η f g i u =
      (f i : ℝ → ℝ) u * ∑ k : Fin n, ∫ x in D k, η i k u x * (g k : ℝ → ℝ) x := by rfl

/-- Bilinear encounter outflow operator on `KineticSpace n D`, defined coordinatewise by
projecting `kineticLossRaw` into $L^1(D_i)$ when integrable and $0$ otherwise. -/
noncomputable def kineticLoss {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (f g : KineticSpace n D) : KineticSpace n D := by
  classical
  exact WithLp.toLp 1 fun i ↦
    if h : MemLp (kineticLossRaw D η f g i) 1 (Measure.restrict volume (D i)) then
      h.toLp (kineticLossRaw D η f g i)
    else 0

private theorem integrable_eta_mul_slice {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (g : KineticSpace n D) {i k : Fin n} {u : ℝ} (hu : u ∈ D i) :
    Integrable (fun x ↦ η i k u x * (g k : ℝ → ℝ) x) (Measure.restrict volume (D k)) := by
  have hg_int := L1.integrable_coeFn (g k)
  have hmeas_eta : Measurable (fun x ↦ η i k u x) := (hη_meas i k).comp measurable_prodMk_left
  refine Integrable.mono' (hg_int.norm.const_mul Cη)
    (hmeas_eta.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (hD k)] with x hx
  rw [norm_mul, Real.norm_of_nonneg (hη_nonneg i k u hu x hx)]
  exact mul_le_mul_of_nonneg_right (hη_bdd i k u hu x hx) (norm_nonneg _)

private theorem norm_integral_eta_mul_slice_le {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (g : KineticSpace n D) {i k : Fin n} {u : ℝ} (hu : u ∈ D i) :
    ‖∫ x in D k, η i k u x * (g k : ℝ → ℝ) x‖ ≤ Cη * ‖g k‖ := by
  have hg_int := L1.integrable_coeFn (g k)
  calc
    ‖∫ x in D k, η i k u x * (g k : ℝ → ℝ) x‖
      ≤ ∫ x in D k, ‖η i k u x * (g k : ℝ → ℝ) x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in D k, Cη * ‖(g k : ℝ → ℝ) x‖ := by
        refine integral_mono_ae
          (integrable_eta_mul_slice hD hη_meas hη_nonneg hη_bdd g hu).norm
          (hg_int.norm.const_mul Cη) ?_
        filter_upwards [ae_restrict_mem (hD k)] with x hx
        rw [norm_mul, Real.norm_of_nonneg (hη_nonneg i k u hu x hx)]
        exact mul_le_mul_of_nonneg_right (hη_bdd i k u hu x hx) (norm_nonneg _)
    _ = Cη * ‖g k‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

/-- Integrability on $D_i$ of each pairwise encounter outflow summand
$u \mapsto f_i(u) \int_{D_k} \eta_{ik}(u, x) g_k(x)\,dx$. -/
theorem integrable_loss_term {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g : KineticSpace n D) (i k : Fin n) :
    Integrable (fun u ↦ (f i : ℝ → ℝ) u * ∫ x in D k, η i k u x * (g k : ℝ → ℝ) x)
      (Measure.restrict volume (D i)) := by
  have hf_int := L1.integrable_coeFn (f i)
  have hg_int := L1.integrable_coeFn (g k)
  have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ η i k p.1 p.2 * (g k : ℝ → ℝ) p.2)
      ((Measure.restrict volume (D i)).prod (Measure.restrict volume (D k))) :=
    (hη_meas i k).aestronglyMeasurable.mul hg_int.aestronglyMeasurable.comp_snd
  refine Integrable.mono' (hf_int.norm.mul_const (Cη * ‖g k‖))
    (hf_int.aestronglyMeasurable.mul hprod.integral_prod_right') ?_
  filter_upwards [ae_restrict_mem (hD i)] with u hu
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_eta_mul_slice_le hD hη_meas hη_nonneg hη_bdd g hu) (norm_nonneg _)

/-- Integrability in $L^1(D_i)$ of the pointwise encounter loss representative under measurable
non-negative bounded encounter rates. -/
theorem memLp_kineticLossRaw {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g : KineticSpace n D) (i : Fin n) :
    MemLp (kineticLossRaw D η f g i) 1 (Measure.restrict volume (D i)) := by
  rw [memLp_one_iff_integrable]
  have hraw : kineticLossRaw D η f g i =
      fun u ↦ ∑ k : Fin n, (f i : ℝ → ℝ) u * ∫ x in D k, η i k u x * (g k : ℝ → ℝ) x := by
    ext u; rw [kineticLossRaw_def, Finset.mul_sum]
  rw [hraw]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_loss_term hD hη_meas hη_nonneg hη_bdd f g i k

/-- Almost-everywhere characterization of the coordinates of `kineticLoss`. -/
theorem kineticLoss_coeFn_ae {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g : KineticSpace n D) (i : Fin n) :
    (kineticLoss D η f g i : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      kineticLossRaw D η f g i := by
  have hmem := memLp_kineticLossRaw hD hη_meas hη_nonneg hη_bdd f g i
  have hi : kineticLoss D η f g i = hmem.toLp (kineticLossRaw D η f g i) := by
    classical
    change (if h : MemLp (kineticLossRaw D η f g i) 1 (Measure.restrict volume (D i)) then
      h.toLp (kineticLossRaw D η f g i) else 0) = _
    split_ifs; rfl
  rw [hi]; exact hmem.coeFn_toLp

/-- Additivity of `kineticLoss` in its first argument. -/
theorem kineticLoss_add_left {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f₁ f₂ g : KineticSpace n D) :
    kineticLoss D η (f₁ + f₂) g = kineticLoss D η f₁ g + kineticLoss D η f₂ g := by
  ext i : 1; apply Lp.ext
  have hadd : (((kineticLoss D η f₁ g + kineticLoss D η f₂ g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)]
      (kineticLoss D η f₁ g i : ℝ → ℝ) + (kineticLoss D η f₂ g i : ℝ → ℝ) := Lp.coeFn_add _ _
  have hfadd : (((f₁ + f₂) i : SubsystemL1 D i) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      (f₁ i : ℝ → ℝ) + (f₂ i : ℝ → ℝ) := Lp.coeFn_add (f₁ i) (f₂ i)
  filter_upwards [kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd (f₁ + f₂) g i,
    kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f₁ g i,
    kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f₂ g i, hadd, hfadd]
    with u hu12 hu1 hu2 huadd hfu
  rw [hu12, huadd, Pi.add_apply, hu1, hu2, kineticLossRaw_def, kineticLossRaw_def,
    kineticLossRaw_def, hfu, Pi.add_apply, add_mul]

/-- Scalar linearity of `kineticLoss` in its first argument. -/
theorem kineticLoss_smul_left {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (c : ℝ) (f g : KineticSpace n D) :
    kineticLoss D η (c • f) g = c • kineticLoss D η f g := by
  ext i : 1; apply Lp.ext
  have hsmul : (((c • kineticLoss D η f g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)] c • (kineticLoss D η f g i : ℝ → ℝ) := Lp.coeFn_smul c _
  have hcf_ae : (((c • f) i : SubsystemL1 D i) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      c • (f i : ℝ → ℝ) := Lp.coeFn_smul c (f i)
  filter_upwards [kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd (c • f) g i,
    kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f g i, hsmul, hcf_ae]
    with u hucf huf husmul hfsmul
  rw [hucf, husmul, Pi.smul_apply, smul_eq_mul, huf, kineticLossRaw_def, kineticLossRaw_def,
    hfsmul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Additivity of `kineticLoss` in its second argument. -/
theorem kineticLoss_add_right {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g₁ g₂ : KineticSpace n D) :
    kineticLoss D η f (g₁ + g₂) = kineticLoss D η f g₁ + kineticLoss D η f g₂ := by
  ext i : 1; apply Lp.ext
  have hadd : (((kineticLoss D η f g₁ + kineticLoss D η f g₂) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)]
      (kineticLoss D η f g₁ i : ℝ → ℝ) + (kineticLoss D η f g₂ i : ℝ → ℝ) := Lp.coeFn_add _ _
  filter_upwards [kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f (g₁ + g₂) i,
    kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f g₁ i,
    kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f g₂ i, hadd, ae_restrict_mem (hD i)]
    with u hu12 hu1 hu2 huadd hu
  rw [hu12, huadd, Pi.add_apply, hu1, hu2, kineticLossRaw_def, kineticLossRaw_def,
    kineticLossRaw_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hg_ae : (((g₁ + g₂) k : SubsystemL1 D k) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D k)]
      (g₁ k : ℝ → ℝ) + (g₂ k : ℝ → ℝ) := Lp.coeFn_add (g₁ k) (g₂ k)
  have hint_eq : (fun x ↦ η i k u x * (((g₁ + g₂) k : SubsystemL1 D k) : ℝ → ℝ) x)
      =ᵐ[Measure.restrict volume (D k)]
      fun x ↦ η i k u x * (g₁ k : ℝ → ℝ) x + η i k u x * (g₂ k : ℝ → ℝ) x := by
    filter_upwards [hg_ae] with x hx; rw [hx, Pi.add_apply, mul_add]
  rw [integral_congr_ae hint_eq]
  exact integral_add (integrable_eta_mul_slice hD hη_meas hη_nonneg hη_bdd g₁ hu)
    (integrable_eta_mul_slice hD hη_meas hη_nonneg hη_bdd g₂ hu)

/-- Scalar linearity of `kineticLoss` in its second argument. -/
theorem kineticLoss_smul_right {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (c : ℝ) (f g : KineticSpace n D) :
    kineticLoss D η f (c • g) = c • kineticLoss D η f g := by
  ext i : 1; apply Lp.ext
  have hsmul : (((c • kineticLoss D η f g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)] c • (kineticLoss D η f g i : ℝ → ℝ) := Lp.coeFn_smul c _
  filter_upwards [kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f (c • g) i,
    kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f g i, hsmul] with u hucg hug husmul
  rw [hucg, husmul, Pi.smul_apply, smul_eq_mul, hug, kineticLossRaw_def, kineticLossRaw_def,
    mul_left_comm]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hg_ae : (((c • g) k : SubsystemL1 D k) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D k)]
      c • (g k : ℝ → ℝ) := Lp.coeFn_smul c (g k)
  have hint_eq : (fun x ↦ η i k u x * (((c • g) k : SubsystemL1 D k) : ℝ → ℝ) x)
      =ᵐ[Measure.restrict volume (D k)] fun x ↦ c * (η i k u x * (g k : ℝ → ℝ) x) := by
    filter_upwards [hg_ae] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [integral_congr_ae hint_eq, integral_const_mul]

/-- Norm bound $\|L(f, g)\| \le C_\eta \|f\| \|g\|$ on the encounter loss operator. -/
theorem norm_kineticLoss_le {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g : KineticSpace n D) :
    ‖kineticLoss D η f g‖ ≤ Cη * ‖f‖ * ‖g‖ := by
  rw [kineticSpace_norm_eq]
  have hcomp : ∀ i : Fin n, ‖kineticLoss D η f g i‖ ≤ ‖f i‖ * (Cη * ‖g‖) := by
    intro i; rw [L1.norm_eq_integral_norm]
    have hnorm_ae : (fun u ↦ ‖(kineticLoss D η f g i : ℝ → ℝ) u‖)
        =ᵐ[Measure.restrict volume (D i)] fun u ↦ ‖kineticLossRaw D η f g i u‖ := by
      filter_upwards [kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f g i] with u hu; rw [hu]
    rw [integral_congr_ae hnorm_ae]
    have hf_int := L1.integrable_coeFn (f i)
    have hraw_int := memLp_one_iff_integrable.mp
      (memLp_kineticLossRaw hD hη_meas hη_nonneg hη_bdd f g i)
    calc
      ∫ u in D i, ‖kineticLossRaw D η f g i u‖
        ≤ ∫ u in D i, ‖(f i : ℝ → ℝ) u‖ * (Cη * ‖g‖) := by
          refine integral_mono_ae hraw_int.norm (hf_int.norm.mul_const (Cη * ‖g‖)) ?_
          filter_upwards [ae_restrict_mem (hD i)] with u hu
          rw [kineticLossRaw_def, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc
            ‖∑ k : Fin n, ∫ x in D k, η i k u x * (g k : ℝ → ℝ) x‖
              ≤ ∑ k : Fin n, ‖∫ x in D k, η i k u x * (g k : ℝ → ℝ) x‖ := norm_sum_le _ _
            _ ≤ ∑ k : Fin n, Cη * ‖g k‖ := Finset.sum_le_sum fun k _ ↦
                norm_integral_eta_mul_slice_le hD hη_meas hη_nonneg hη_bdd g hu
            _ = Cη * ‖g‖ := by rw [← Finset.mul_sum, kineticSpace_norm_eq]
      _ = ‖f i‖ * (Cη * ‖g‖) := by rw [integral_mul_const, L1.norm_eq_integral_norm]
  calc
    ∑ i : Fin n, ‖kineticLoss D η f g i‖
      ≤ ∑ i : Fin n, ‖f i‖ * (Cη * ‖g‖) := Finset.sum_le_sum fun i _ ↦ hcomp i
    _ = (∑ i : Fin n, ‖f i‖) * (Cη * ‖g‖) := (Finset.sum_mul _ _ _).symm
    _ = Cη * ‖f‖ * ‖g‖ := by rw [← kineticSpace_norm_eq]; ring

/-- Continuous bilinear map packaging the encounter loss operator on `KineticSpace n D`. -/
noncomputable def kineticLossCLM {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (Cη : ℝ) (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη) :
    KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (kineticLoss D η)
      (kineticLoss_add_left hD hη_meas hη_nonneg hη_bdd)
      (kineticLoss_smul_left hD hη_meas hη_nonneg hη_bdd)
      (kineticLoss_add_right hD hη_meas hη_nonneg hη_bdd)
      (kineticLoss_smul_right hD hη_meas hη_nonneg hη_bdd))
    Cη (norm_kineticLoss_le hD hη_meas hη_nonneg hη_bdd)

/-- Evaluation of `kineticLossCLM` agrees with `kineticLoss`. -/
@[simp, grind =]
theorem kineticLossCLM_apply {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g : KineticSpace n D) :
    kineticLossCLM D η Cη hD hη_meas hη_nonneg hη_bdd f g = kineticLoss D η f g := by rfl

/-- Positivity of `kineticLoss` on non-negative states. -/
theorem isNonnegState_kineticLoss {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    {f g : KineticSpace n D} (hf : IsNonnegState f) (hg : IsNonnegState g) :
    IsNonnegState (kineticLoss D η f g) := by
  rw [isNonnegState_iff]; intro i
  filter_upwards [kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f g i,
    isNonnegState_iff.mp hf i, ae_restrict_mem (hD i)] with u hu hfu hui
  rw [Pi.zero_apply, hu, kineticLossRaw_def]
  refine mul_nonneg hfu (Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae ?_)
  filter_upwards [isNonnegState_iff.mp hg k, ae_restrict_mem (hD k)] with x hgx hxk
  exact mul_nonneg (hη_nonneg i k u hui x hxk) hgx

/-- Pointwise dominance $C_\eta f - L(f, g) \ge 0$ when $f, g \ge 0$ and
$\mathrm{totalMass}(g) \le 1$, the key positivity step in the mild contraction operator. -/
theorem isNonnegState_smul_sub_kineticLoss {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 ≤ Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    {f g : KineticSpace n D} (hf : IsNonnegState f) (hg : IsNonnegState g)
    (hg_mass : totalMass g ≤ 1) :
    IsNonnegState (Cη • f - kineticLoss D η f g) := by
  rw [isNonnegState_iff]; intro i
  have hsub_ae : (((Cη • f - kineticLoss D η f g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)]
      Cη • (f i : ℝ → ℝ) - (kineticLoss D η f g i : ℝ → ℝ) :=
    (Lp.coeFn_sub _ _).trans (EventuallyEq.sub (Lp.coeFn_smul Cη (f i)) EventuallyEq.rfl)
  filter_upwards [hsub_ae, kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f g i,
    isNonnegState_iff.mp hf i, ae_restrict_mem (hD i)] with u hsub hu hfu hui
  rw [Pi.zero_apply, hsub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, kineticLossRaw_def,
    sub_nonneg]
  have hsum_le : (∑ k : Fin n, ∫ x in D k, η i k u x * (g k : ℝ → ℝ) x) ≤ Cη := calc
    (∑ k : Fin n, ∫ x in D k, η i k u x * (g k : ℝ → ℝ) x)
      ≤ ∑ k : Fin n, ∫ x in D k, Cη * (g k : ℝ → ℝ) x := by
        refine Finset.sum_le_sum fun k _ ↦ integral_mono_ae
          (integrable_eta_mul_slice hD hη_meas hη_nonneg hη_bdd g hui)
          ((L1.integrable_coeFn (g k)).const_mul Cη) ?_
        filter_upwards [isNonnegState_iff.mp hg k, ae_restrict_mem (hD k)] with x hgx hxk
        exact mul_le_mul_of_nonneg_right (hη_bdd i k u hui x hxk) hgx
    _ = ∑ k : Fin n, Cη * subsystemMass g k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, subsystemMass_def]
    _ = Cη * totalMass g := by rw [← Finset.mul_sum, totalMass_def]
    _ ≤ Cη * 1 := mul_le_mul_of_nonneg_left hg_mass hCη
    _ = Cη := mul_one Cη
  exact (mul_le_mul_of_nonneg_left hsum_le hfu).trans_eq (mul_comm _ _)

/-- Exact total mass identity for the encounter loss operator. -/
theorem totalMass_kineticLoss {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ} (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g : KineticSpace n D) :
    totalMass (kineticLoss D η f g) =
      ∑ i : Fin n, ∑ k : Fin n,
        ∫ u in D i, ∫ x in D k, η i k u x * (f i : ℝ → ℝ) u * (g k : ℝ → ℝ) x := by
  rw [totalMass_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [subsystemMass_def, integral_congr_ae (kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd f g i)]
  have hraw : kineticLossRaw D η f g i =
      fun u ↦ ∑ k : Fin n, (f i : ℝ → ℝ) u * ∫ x in D k, η i k u x * (g k : ℝ → ℝ) x := by
    ext u; rw [kineticLossRaw_def, Finset.mul_sum]
  rw [hraw, integral_finsetSum Finset.univ fun k _ ↦
    integrable_loss_term hD hη_meas hη_nonneg hη_bdd f g i k]
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
  filter_upwards with u; rw [← integral_const_mul]
  refine integral_congr_ae ?_; filter_upwards with x; ring

/-! ### Abstract positive mass-conserving bilinear kinetic well-posedness engine -/

/-- Quadratic kinetic vector field $V(f) = G(f, f) - L(f, f)$ associated with an arbitrary
bilinear gain operator $G$ and the encounter loss operator $L$. -/
noncomputable def bilinearKineticField {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D)
    (f : KineticSpace n D) : KineticSpace n D :=
  G f f - kineticLoss D η f f

/-- Unfolding lemma for `bilinearKineticField`. -/
theorem bilinearKineticField_def {n : ℕ} (D : Fin n → Set ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D)
    (f : KineticSpace n D) :
    bilinearKineticField D η G f = G f f - kineticLoss D η f f := by rfl

/-- Zero total mass of `bilinearKineticField` whenever the gain mass balances the loss mass. -/
theorem totalMass_bilinearKineticField {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hG_mass : ∀ f g, totalMass (G f g) = totalMass (kineticLoss D η f g))
    (f : KineticSpace n D) :
    totalMass (bilinearKineticField D η G f) = 0 := by
  rw [bilinearKineticField_def, totalMass_sub, hG_mass f f, sub_self]

private theorem norm_bilin_diag_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] E) {C : ℝ} (hB : ∀ f g, ‖B f g‖ ≤ C * ‖f‖ * ‖g‖) (f g : E) :
    ‖B f f - B g g‖ ≤ C * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have hdecomp : B f f - B g g = B f (f - g) + B (f - g) g := by simp [map_sub]
  rw [hdecomp]
  calc
    ‖B f (f - g) + B (f - g) g‖ ≤ ‖B f (f - g)‖ + ‖B (f - g) g‖ := norm_add_le _ _
    _ ≤ C * ‖f‖ * ‖f - g‖ + C * ‖f - g‖ * ‖g‖ := add_le_add (hB f (f - g)) (hB (f - g) g)
    _ = C * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring

/-- Explicit norm difference bound for `bilinearKineticField`. -/
theorem norm_bilinearKineticField_sub_le {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hG_bound : ∀ f g, ‖G f g‖ ≤ Cη * ‖f‖ * ‖g‖) (f g : KineticSpace n D) :
    ‖bilinearKineticField D η G f - bilinearKineticField D η G g‖ ≤
      2 * Cη * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  let L := kineticLossCLM D η Cη hD hη_meas hη_nonneg hη_bdd
  have hsub : bilinearKineticField D η G f - bilinearKineticField D η G g =
      (G f f - G g g) - (L f f - L g g) := by
    simp only [bilinearKineticField_def, L, kineticLossCLM_apply]; abel
  rw [hsub]
  calc
    ‖(G f f - G g g) - (L f f - L g g)‖ ≤ ‖G f f - G g g‖ + ‖L f f - L g g‖ := norm_sub_le _ _
    _ ≤ Cη * (‖f‖ + ‖g‖) * ‖f - g‖ + Cη * (‖f‖ + ‖g‖) * ‖f - g‖ :=
        add_le_add (norm_bilin_diag_sub_le G hG_bound f g)
          (norm_bilin_diag_sub_le L (norm_kineticLoss_le hD hη_meas hη_nonneg hη_bdd) f g)
    _ = 2 * Cη * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring

/-- Local Lipschitz bound for `bilinearKineticField` on any closed ball of radius $R \ge 0$
with Lipschitz constant $4 C_\eta R$. -/
theorem lipschitzOnWith_bilinearKineticField {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη R : ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 ≤ Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hG_bound : ∀ f g, ‖G f g‖ ≤ Cη * ‖f‖ * ‖g‖) (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (4 * Cη * R))
      (bilinearKineticField D η G) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun f hf g hg ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hf hg
  rw [Real.coe_toNNReal (4 * Cη * R) (by positivity), dist_eq_norm, dist_eq_norm]
  calc
    ‖bilinearKineticField D η G f - bilinearKineticField D η G g‖
      ≤ 2 * Cη * (‖f‖ + ‖g‖) * ‖f - g‖ :=
        norm_bilinearKineticField_sub_le hD hη_meas hη_nonneg hη_bdd hG_bound f g
    _ ≤ 2 * Cη * (R + R) * ‖f - g‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by positivity)) (norm_nonneg _)
    _ = 4 * Cη * R * ‖f - g‖ := by ring

/-- Smoothness (`ContDiff ℝ ⊤`) of the quadratic kinetic vector field `bilinearKineticField`. -/
theorem contDiff_bilinearKineticField {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη) :
    ContDiff ℝ (⊤ : ℕ∞ω) (bilinearKineticField D η G) := by
  let L := kineticLossCLM D η Cη hD hη_meas hη_nonneg hη_bdd
  have hG : ContDiff ℝ (⊤ : ℕ∞ω) (fun f : KineticSpace n D ↦ G f f) :=
    G.isBoundedBilinearMap.contDiff.comp₂ contDiff_id contDiff_id
  have hL : ContDiff ℝ (⊤ : ℕ∞ω) (fun f : KineticSpace n D ↦ L f f) :=
    L.isBoundedBilinearMap.contDiff.comp₂ contDiff_id contDiff_id
  exact hG.sub hL

private noncomputable def subsystemSetIntegralCLM {n : ℕ} (D : Fin n → Set ℝ) (i : Fin n)
    (A : Set ℝ) : KineticSpace n D →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ u in A, (f i : ℝ → ℝ) u ∂(Measure.restrict volume (D i))
      map_add' := fun f g ↦ by
        have hfgA : (((f + g) i : SubsystemL1 D i) : ℝ → ℝ)
            =ᵐ[(Measure.restrict volume (D i)).restrict A]
            (f i : ℝ → ℝ) + (g i : ℝ → ℝ) := ae_restrict_of_ae (Lp.coeFn_add (f i) (g i))
        rw [integral_congr_ae hfgA]
        exact integral_add (L1.integrable_coeFn (f i)).integrableOn
          (L1.integrable_coeFn (g i)).integrableOn
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hcfA : (((c • f) i : SubsystemL1 D i) : ℝ → ℝ)
            =ᵐ[(Measure.restrict volume (D i)).restrict A]
            fun u ↦ c * (f i : ℝ → ℝ) u := ae_restrict_of_ae (Lp.coeFn_smul c (f i))
        rw [integral_congr_ae hcfA, integral_const_mul] } 1
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
      calc
        |∫ u in A, (f i : ℝ → ℝ) u ∂(Measure.restrict volume (D i))|
          ≤ ∫ u in A, ‖(f i : ℝ → ℝ) u‖ ∂(Measure.restrict volume (D i)) := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm ((f i : SubsystemL1 D i) : ℝ → ℝ)
        _ ≤ ∫ u, ‖(f i : ℝ → ℝ) u‖ ∂(Measure.restrict volume (D i)) :=
            setIntegral_le_integral (L1.integrable_coeFn (f i)).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
        _ = ‖f i‖ := (L1.norm_eq_integral_norm (f i)).symm
        _ ≤ ‖f‖ := by
            rw [kineticSpace_norm_eq]
            exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i))

private theorem isNonnegState_intervalIntegral {n : ℕ} {D : Fin n → Set ℝ}
    {H : ℝ → KineticSpace n D} {t : ℝ} (ht : 0 ≤ t)
    (hInt : IntervalIntegrable H volume 0 t)
    (hNonneg : ∀ s ∈ Set.Icc 0 t, IsNonnegState (H s)) :
    IsNonnegState (∫ s in (0 : ℝ)..t, H s) := by
  rw [isNonnegState_iff]; intro i
  refine ae_nonneg_of_forall_setIntegral_nonneg
    (L1.integrable_coeFn ((∫ s in (0 : ℝ)..t, H s) i)) fun A _ _ ↦ ?_
  let L : KineticSpace n D →L[ℝ] ℝ := subsystemSetIntegralCLM D i A
  change 0 ≤ L (∫ s in (0 : ℝ)..t, H s)
  rw [(L.intervalIntegral_comp_comm hInt).symm]
  exact intervalIntegral.integral_nonneg ht fun s hs ↦
    setIntegral_nonneg_of_ae (isNonnegState_iff.mp (hNonneg s hs) i)

private theorem exp_decay_integral_eq {Cη t : ℝ} :
    Real.exp (-Cη * t) + ∫ s in (0 : ℝ)..t, Real.exp (-Cη * (t - s)) * Cη = 1 := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-Cη * (t - s))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt φ (Real.exp (-Cη * (t - s)) * Cη) s := by
    intro s _
    have h1 : HasDerivAt (fun x ↦ t - x) (-1) s := (hasDerivAt_id s).const_sub t
    have hlin : HasDerivAt (fun x ↦ -Cη * (t - x)) Cη s := by
      have hm := h1.const_mul (-Cη)
      have hc : -Cη * -1 = Cη := by ring
      rwa [hc] at hm
    simpa [φ] using hlin.exp
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-Cη * (t - s)) * Cη) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp [φ]

private theorem exp_decay_norm_integral_le {Cη t : ℝ} (hCη : 0 < Cη) :
    ∫ s in (0 : ℝ)..t, Real.exp (-Cη * (t - s)) = (1 - Real.exp (-Cη * t)) / Cη := by
  have h1 := exp_decay_integral_eq (Cη := Cη) (t := t)
  have hpull : (∫ s in (0 : ℝ)..t, Real.exp (-Cη * (t - s)) * Cη) =
      (∫ s in (0 : ℝ)..t, Real.exp (-Cη * (t - s))) * Cη := by
    simp_rw [mul_comm _ Cη]; rw [intervalIntegral.integral_const_mul, mul_comm]
  rw [hpull] at h1; rw [eq_div_iff hCη.ne']; linarith

private noncomputable def mildSource {n : ℕ} (D : Fin n → Set ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (Cη : ℝ)
    (G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D)
    (f : KineticSpace n D) : KineticSpace n D :=
  G f f + (Cη • f - kineticLoss D η f f)

private theorem continuous_mildSource {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη) :
    Continuous (mildSource D η Cη G) := by
  have hvec : Continuous (bilinearKineticField D η G) :=
    (contDiff_bilinearKineticField hD hη_meas hη_nonneg hη_bdd (G := G)).continuous
  have heq : mildSource D η Cη G = fun f ↦ bilinearKineticField D η G f + Cη • f := by
    ext f : 1; simp only [mildSource, bilinearKineticField_def]; abel
  rw [heq]; exact hvec.add (continuous_const_smul Cη)

private theorem norm_mildSource_sub_le {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 ≤ Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hG_bound : ∀ f g, ‖G f g‖ ≤ Cη * ‖f‖ * ‖g‖)
    {f g : KineticSpace n D} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖mildSource D η Cη G f - mildSource D η Cη G g‖ ≤ 5 * Cη * ‖f - g‖ := by
  have hdecomp : mildSource D η Cη G f - mildSource D η Cη G g =
      (bilinearKineticField D η G f - bilinearKineticField D η G g) + Cη • (f - g) := by
    simp only [mildSource, bilinearKineticField_def, smul_sub]; abel
  rw [hdecomp]
  calc
    ‖(bilinearKineticField D η G f - bilinearKineticField D η G g) + Cη • (f - g)‖
      ≤ ‖bilinearKineticField D η G f - bilinearKineticField D η G g‖ + ‖Cη • (f - g)‖ :=
        norm_add_le _ _
    _ ≤ 2 * Cη * (‖f‖ + ‖g‖) * ‖f - g‖ + Cη * ‖f - g‖ := by
        refine add_le_add
          (norm_bilinearKineticField_sub_le hD hη_meas hη_nonneg hη_bdd hG_bound f g) ?_
        rw [norm_smul, Real.norm_of_nonneg hCη]
    _ ≤ 2 * Cη * (1 + 1) * ‖f - g‖ + Cη * ‖f - g‖ := by
        have hfg_le : 2 * Cη * (‖f‖ + ‖g‖) * ‖f - g‖ ≤ 2 * Cη * (1 + 1) * ‖f - g‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by positivity)) (norm_nonneg _)
        linarith
    _ = 5 * Cη * ‖f - g‖ := by ring

private theorem exists_local_bilinear_kinetic_solution {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη τ : ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 < Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hG_nonneg : ∀ f g, IsNonnegState f → IsNonnegState g → IsNonnegState (G f g))
    (hG_bound : ∀ f g, ‖G f g‖ ≤ Cη * ‖f‖ * ‖g‖)
    (hG_mass : ∀ f g, totalMass (G f g) = totalMass (kineticLoss D η f g))
    (hτ : 0 < τ) (hτ_small : 5 * (1 - Real.exp (-Cη * τ)) ≤ (1 / 2 : ℝ))
    {f₀ : KineticSpace n D} (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 f (Set.Icc 0 τ) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Icc 0 τ) t) ∧
      (∀ t ∈ Set.Icc 0 τ, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Icc 0 τ, totalMass (f t) = 1) := by
  let I := Set.Icc (0 : ℝ) τ
  have h0τ : (0 : ℝ) ≤ τ := hτ.le
  let _ : Fact ((0 : ℝ) ≤ τ) := ⟨h0τ⟩
  let extU : C(I, KineticSpace n D) → ℝ → KineticSpace n D :=
    fun u s ↦ u (Set.projIcc 0 τ h0τ s)
  have hextU_cont : ∀ u : C(I, KineticSpace n D), Continuous (extU u) :=
    fun u ↦ u.continuous.comp continuous_projIcc
  have hQ_cont : Continuous (mildSource D η Cη G) :=
    continuous_mildSource hD hη_meas hη_nonneg hη_bdd
  let mildFun : C(I, KineticSpace n D) → ℝ → KineticSpace n D := fun u t ↦
    Real.exp (-Cη * t) • (f₀ + ∫ s in (0 : ℝ)..t,
      Real.exp (Cη * s) • mildSource D η Cη G (extU u s))
  have hmild_cont : ∀ u : C(I, KineticSpace n D), Continuous (mildFun u) := by
    intro u
    have hint_cont : Continuous (fun s ↦ Real.exp (Cη * s) • mildSource D η Cη G (extU u s)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (hQ_cont.comp (hextU_cont u))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_const.add
        (intervalIntegral.differentiable_integral_of_continuous hint_cont).continuous)
  let Tmap : C(I, KineticSpace n D) → C(I, KineticSpace n D) :=
    fun u ↦ ⟨fun t ↦ mildFun u t.1, (hmild_cont u).comp continuous_subtype_val⟩
  have hmild_eq : ∀ (u : C(I, KineticSpace n D)) (t : ℝ),
      mildFun u t = Real.exp (-Cη * t) • f₀ +
        ∫ s in (0 : ℝ)..t, Real.exp (-Cη * (t - s)) • mildSource D η Cη G (extU u s) := by
    intro u t; simp only [mildFun, smul_add]; congr 1
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_smul, ← Real.exp_add]
    have hexp_eq : -Cη * t + Cη * s = -Cη * (t - s) := by ring
    rw [hexp_eq]
  let S : Set C(I, KineticSpace n D) :=
    {u | ∀ t : I, IsNonnegState (u t) ∧ totalMass (u t) = 1}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ t : I,
        ((fun u : C(I, KineticSpace n D) ↦ u t) ⁻¹' {g | IsNonnegState g}) ∩
        ((fun u : C(I, KineticSpace n D) ↦ totalMassCLM (u t)) ⁻¹' {1}) := by
      ext u; simp [S, forall_and]
    rw [heq]; refine isClosed_iInter fun t ↦ IsClosed.inter ?_ ?_
    · exact isClosed_setOf_isNonnegState.preimage (continuous_eval_const t)
    · exact isClosed_singleton.preimage (totalMassCLM.continuous.comp (continuous_eval_const t))
  have hS_complete : IsComplete S := hS_closed.isComplete
  let u₀ : C(I, KineticSpace n D) := ContinuousMap.const I f₀
  have hu₀_mem : u₀ ∈ S := fun _ ↦ ⟨hf₀_nonneg, hf₀_mass⟩
  have hMapsTo : MapsTo Tmap S S := by
    intro u hu t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have hInt : IntervalIntegrable
        (fun s ↦ Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU u s)) volume 0 t.1 :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
        (hQ_cont.comp (hextU_cont u))).intervalIntegrable 0 t.1
    have hIntegrand_nonneg : ∀ s ∈ Set.Icc 0 (t : ℝ),
        IsNonnegState (Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU u s)) := by
      intro s hs
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
      have hext_eq : extU u s = u ⟨s, hsI⟩ := by simp [extU, Set.projIcc_of_mem h0τ hsI]
      rw [hext_eq]
      obtain ⟨hus_nn, hus_mass⟩ := hu ⟨s, hsI⟩
      exact IsNonnegState.smul (Real.exp_pos _).le ((hG_nonneg _ _ hus_nn hus_nn).add
        (isNonnegState_smul_sub_kineticLoss hD hη_meas hη_nonneg hCη.le hη_bdd
          hus_nn hus_nn hus_mass.le))
    change IsNonnegState (mildFun u t.1) ∧ totalMass (mildFun u t.1) = 1
    rw [hmild_eq]
    refine ⟨(hf₀_nonneg.smul (Real.exp_pos _).le).add
      (isNonnegState_intervalIntegral ht0 hInt hIntegrand_nonneg), ?_⟩
    change totalMassCLM _ = 1
    rw [map_add, map_smul, smul_eq_mul, totalMassCLM_apply, hf₀_mass, mul_one,
      ← totalMassCLM.intervalIntegral_comp_comm hInt]
    have hmass_integrand : ∀ s ∈ Set.uIcc 0 (t : ℝ),
        totalMassCLM (Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU u s)) =
          Real.exp (-Cη * ((t : ℝ) - s)) * Cη := by
      intro s hs; rw [Set.uIcc_of_le ht0] at hs
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
      have hext_eq : extU u s = u ⟨s, hsI⟩ := by simp [extU, Set.projIcc_of_mem h0τ hsI]
      obtain ⟨_, hus_mass⟩ := hu ⟨s, hsI⟩
      rw [map_smul, smul_eq_mul, totalMassCLM_apply, hext_eq]
      simp only [mildSource, totalMass_add, totalMass_sub, totalMass_smul, hG_mass, hus_mass]
      ring
    rw [intervalIntegral.integral_congr hmass_integrand]
    exact exp_decay_integral_eq
  have hContract : ContractingWith (1 / 2 : ℝ≥0) (hMapsTo.restrict Tmap S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (Tmap u.1) (Tmap v.1) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have htτ : (t : ℝ) ≤ τ := t.2.2
    change dist (mildFun u.1 t.1) (mildFun v.1 t.1) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, hmild_eq, hmild_eq, add_sub_add_left_eq_sub]
    have hIntU : IntervalIntegrable
        (fun s ↦ Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU u.1 s)) volume 0 t.1 :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
        (hQ_cont.comp (hextU_cont u.1))).intervalIntegrable 0 t.1
    have hIntV : IntervalIntegrable
        (fun s ↦ Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU v.1 s)) volume 0 t.1 :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
        (hQ_cont.comp (hextU_cont v.1))).intervalIntegrable 0 t.1
    rw [← intervalIntegral.integral_sub hIntU hIntV]
    have hbound : ∀ s ∈ Set.Ioc 0 (t : ℝ),
        ‖Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU u.1 s) -
          Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU v.1 s)‖ ≤
          Real.exp (-Cη * ((t : ℝ) - s)) * (5 * Cη * dist u.1 v.1) := by
      intro s hs
      have hsI : s ∈ I := ⟨hs.1.le, hs.2.trans htτ⟩
      let sPt : I := ⟨s, hsI⟩
      have heu : extU u.1 s = u.1 sPt := by simp [extU, sPt, Set.projIcc_of_mem h0τ hsI]
      have hev : extU v.1 s = v.1 sPt := by simp [extU, sPt, Set.projIcc_of_mem h0τ hsI]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, heu, hev]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hu_norm : ‖u.1 sPt‖ ≤ 1 := by
        rw [← totalMass_eq_norm_of_isNonnegState (u.2 sPt).1, (u.2 sPt).2]
      have hv_norm : ‖v.1 sPt‖ ≤ 1 := by
        rw [← totalMass_eq_norm_of_isNonnegState (v.2 sPt).1, (v.2 sPt).2]
      calc
        ‖mildSource D η Cη G (u.1 sPt) - mildSource D η Cη G (v.1 sPt)‖
          ≤ 5 * Cη * ‖u.1 sPt - v.1 sPt‖ :=
            norm_mildSource_sub_le hD hη_meas hη_nonneg hCη.le hη_bdd hG_bound hu_norm hv_norm
        _ = 5 * Cη * dist (u.1 sPt) (v.1 sPt) := by rw [dist_eq_norm]
        _ ≤ 5 * Cη * dist u.1 v.1 :=
            mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist sPt) (by positivity)
    calc
      ‖∫ s in (0 : ℝ)..t.1,
          (Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU u.1 s) -
            Real.exp (-Cη * ((t : ℝ) - s)) • mildSource D η Cη G (extU v.1 s))‖
        ≤ ∫ s in (0 : ℝ)..t.1, Real.exp (-Cη * ((t : ℝ) - s)) * (5 * Cη * dist u.1 v.1) :=
          intervalIntegral.norm_integral_le_of_norm_le ht0 (Eventually.of_forall hbound)
            (((Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable 0 t.1)
      _ = (∫ s in (0 : ℝ)..t.1, Real.exp (-Cη * ((t : ℝ) - s))) * (5 * Cη * dist u.1 v.1) := by
          simp_rw [mul_comm _ (5 * Cη * dist u.1 v.1)]
          rw [intervalIntegral.integral_const_mul, mul_comm]
      _ = ((1 - Real.exp (-Cη * t.1)) / Cη) * (5 * Cη * dist u.1 v.1) := by
          rw [exp_decay_norm_integral_le hCη]
      _ = 5 * (1 - Real.exp (-Cη * t.1)) * dist u.1 v.1 := by field_simp [hCη.ne']
      _ ≤ 5 * (1 - Real.exp (-Cη * τ)) * dist u.1 v.1 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            dist_nonneg
          have hexp_le : Real.exp (-Cη * τ) ≤ Real.exp (-Cη * t.1) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith
      _ ≤ (1 / 2 : ℝ) * dist u.1 v.1 := mul_le_mul_of_nonneg_right hτ_small dist_nonneg
  let uStar := ContractingWith.efixedPoint' Tmap hS_complete hMapsTo hContract u₀ hu₀_mem
    (edist_ne_top u₀ (Tmap u₀))
  have huStar_mem : uStar ∈ S :=
    ContractingWith.efixedPoint_mem' hS_complete hMapsTo hContract hu₀_mem
      (edist_ne_top u₀ (Tmap u₀))
  have huStar_fix : Tmap uStar = uStar :=
    ContractingWith.efixedPoint_isFixedPt' hS_complete hMapsTo hContract hu₀_mem
      (edist_ne_top u₀ (Tmap u₀))
  let f : ℝ → KineticSpace n D := mildFun uStar
  have hf_eq_on : ∀ t : ℝ, (ht : t ∈ I) → f t = uStar ⟨t, ht⟩ :=
    fun t ht ↦ congr_arg (fun w : C(I, KineticSpace n D) ↦ w ⟨t, ht⟩) huStar_fix
  have hf_ext_eq : ∀ t ∈ I, extU uStar t = f t := fun t ht ↦ by
    rw [hf_eq_on t ht]; simp [extU, Set.projIcc_of_mem h0τ ht]
  have hf_deriv_all : ∀ t : ℝ,
      HasDerivAt f (-Cη • f t + mildSource D η Cη G (extU uStar t)) t := by
    intro t
    let H : ℝ → KineticSpace n D :=
      fun s ↦ Real.exp (Cη * s) • mildSource D η Cη G (extU uStar s)
    have hH_cont : Continuous H :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (hQ_cont.comp (hextU_cont uStar))
    have hIntDeriv : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, H s) (H t) t :=
      intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable 0 t)
        hH_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hH_cont.continuousAt
    have hPrim : HasDerivAt (fun x ↦ f₀ + ∫ s in (0 : ℝ)..x, H s) (H t) t := by
      have h0add := (hasDerivAt_const t f₀).add hIntDeriv
      rw [zero_add] at h0add
      exact h0add
    have hExp : HasDerivAt (fun x ↦ Real.exp (-Cη * x)) (-Cη * Real.exp (-Cη * t)) t := by
      have hlin : HasDerivAt (fun x ↦ -Cη * x) (-Cη) t := by
        simpa using (hasDerivAt_id t).const_mul (-Cη)
      simpa [mul_comm] using hlin.exp
    have hProd := hExp.smul hPrim
    have hval : Real.exp (-Cη * t) • H t +
        (-Cη * Real.exp (-Cη * t)) • (f₀ + ∫ s in (0 : ℝ)..t, H s) =
        -Cη • f t + mildSource D η Cη G (extU uStar t) := by
      have hterm1 : Real.exp (-Cη * t) • H t = mildSource D η Cη G (extU uStar t) := by
        change Real.exp (-Cη * t) • (Real.exp (Cη * t) • mildSource D η Cη G (extU uStar t)) = _
        rw [smul_smul, ← Real.exp_add]
        have hc : -Cη * t + Cη * t = 0 := by ring
        rw [hc, Real.exp_zero, one_smul]
      have hterm2 : (-Cη * Real.exp (-Cη * t)) • (f₀ + ∫ s in (0 : ℝ)..t, H s) = -Cη • f t := by
        change (-Cη * Real.exp (-Cη * t)) • (f₀ + ∫ s in (0 : ℝ)..t, H s) =
          -Cη • (Real.exp (-Cη * t) • (f₀ + ∫ s in (0 : ℝ)..t, H s))
        rw [smul_smul, neg_mul]
      rw [hterm1, hterm2, add_comm]
    exact hProd.congr_deriv hval
  have hf_deriv_Icc : ∀ t ∈ I,
      HasDerivWithinAt f (bilinearKineticField D η G (f t)) I t := by
    intro t ht
    refine ((hf_deriv_all t).hasDerivWithinAt (s := I)).congr_deriv ?_
    rw [hf_ext_eq t ht]; simp only [mildSource, bilinearKineticField_def, neg_smul]; abel
  have hf_diffOn : DifferentiableOn ℝ f I := fun t ht ↦ (hf_deriv_Icc t ht).differentiableWithinAt
  have hf_contDiff : ContDiffOn ℝ 1 f I := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hτ)]
    refine ⟨hf_diffOn, ?_⟩
    have hderiv_eq : EqOn (fun t ↦ bilinearKineticField D η G (f t)) (derivWithin f I) I :=
      fun t ht ↦ ((hf_deriv_Icc t ht).derivWithin (uniqueDiffOn_Icc hτ t ht)).symm
    have hvec_cont :=
      (contDiff_bilinearKineticField hD hη_meas hη_nonneg hη_bdd (G := G)).continuous
    exact (hvec_cont.comp (hmild_cont uStar)).continuousOn.congr hderiv_eq.symm
  refine ⟨f, hf_contDiff, by simp [f, mildFun], hf_deriv_Icc, ?_, ?_⟩
  · intro t ht; rw [hf_eq_on t ht]; exact (huStar_mem ⟨t, ht⟩).1
  · intro t ht; rw [hf_eq_on t ht]; exact (huStar_mem ⟨t, ht⟩).2

/-- Uniqueness on $[0, T]$ for any two continuous trajectories solving the bilinear kinetic IVP
with identical initial data (no positivity or mass assumption required on the competitors). -/
theorem bilinear_kinetic_solution_unique_Icc {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη T : ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 ≤ Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hG_bound : ∀ f g, ‖G f g‖ ≤ Cη * ‖f‖ * ‖g‖) (hT : 0 ≤ T)
    {f g : ℝ → KineticSpace n D}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Icc 0 T) t)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt g (bilinearKineticField D η G (g t)) (Set.Icc 0 T) t)
    (h0 : f 0 = g 0) :
    EqOn f g (Set.Icc 0 T) := by
  obtain ⟨Rf, hRf⟩ := (isCompact_Icc.image_of_continuousOn hf_cont).isBounded.subset_closedBall 0
  obtain ⟨Rg, hRg⟩ := (isCompact_Icc.image_of_continuousOn hg_cont).isBounded.subset_closedBall 0
  let R : ℝ := max 0 (max Rf Rg)
  have hf_ball : ∀ t ∈ Set.Ico 0 T, f t ∈ Metric.closedBall 0 R := fun t ht ↦
    Metric.closedBall_subset_closedBall (le_trans (le_max_left Rf Rg) (le_max_right 0 _))
      (hRf ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
  have hg_ball : ∀ t ∈ Set.Ico 0 T, g t ∈ Metric.closedBall 0 R := fun t ht ↦
    Metric.closedBall_subset_closedBall (le_trans (le_max_right Rf Rg) (le_max_right 0 _))
      (hRg ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
  have hLip := lipschitzOnWith_bilinearKineticField hD hη_meas hη_nonneg hCη hη_bdd hG_bound
    (le_max_left 0 (max Rf Rg))
  have right_deriv : ∀ {w : ℝ → KineticSpace n D},
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w (bilinearKineticField D η G (w t)) (Set.Icc 0 T) t) →
      ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt w (bilinearKineticField D η G (w t)) (Set.Ici t) t := by
    intro w hw t ht
    have hw_sub := (hw t ⟨ht.1, ht.2.le⟩).mono (Set.Icc_subset_Icc_left ht.1)
    have hnhds : 𝓝[Set.Icc t T] t = 𝓝[Set.Ici t] t := nhdsWithin_Icc_eq_nhdsGE ht.2
    simpa [HasDerivWithinAt, HasDerivAtFilter, hnhds] using hw_sub
  rcases eq_or_lt_of_le hT with rfl | _
  · intro t ht; rw [Set.Icc_self, Set.mem_singleton_iff] at ht; rw [ht, h0]
  · exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip)
      hf_cont (right_deriv hf_deriv) hf_ball hg_cont (right_deriv hg_deriv) hg_ball h0

private theorem exists_stitched_bilinear_kinetic_solution {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη τ : ℝ}
    {G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 < Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hG_nonneg : ∀ f g, IsNonnegState f → IsNonnegState g → IsNonnegState (G f g))
    (hG_bound : ∀ f g, ‖G f g‖ ≤ Cη * ‖f‖ * ‖g‖)
    (hG_mass : ∀ f g, totalMass (G f g) = totalMass (kineticLoss D η f g))
    (hτ : 0 < τ) (hτ_small : 5 * (1 - Real.exp (-Cη * τ)) ≤ (1 / 2 : ℝ))
    {f₀ : KineticSpace n D} (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∀ m : ℕ, ∃ f : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 f (Set.Icc 0 ((m + 1 : ℕ) * τ)) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Icc 0 ((m + 1 : ℕ) * τ),
        HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Icc 0 ((m + 1 : ℕ) * τ)) t) ∧
      (∀ t ∈ Set.Icc 0 ((m + 1 : ℕ) * τ), IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Icc 0 ((m + 1 : ℕ) * τ), totalMass (f t) = 1) := by
  intro m; induction m with
  | zero =>
    simpa using exists_local_bilinear_kinetic_solution hD hη_meas hη_nonneg hCη hη_bdd
      hG_nonneg hG_bound hG_mass hτ hτ_small hf₀_nonneg hf₀_mass
  | succ m ih =>
    obtain ⟨f₁, _, hf₁_0, hf₁_deriv, hf₁_nn, hf₁_mass⟩ := ih
    let T₁ : ℝ := (m + 1 : ℕ) * τ
    let T₂ : ℝ := (m + 1 + 1 : ℕ) * τ
    have hT₁_pos : 0 < T₁ := by positivity
    have hT₂_eq : T₂ = T₁ + τ := by simp only [T₁, T₂]; push_cast; ring
    have hT₂_pos : 0 < T₂ := by linarith
    have hT₁_mem : T₁ ∈ Set.Icc 0 T₁ := ⟨hT₁_pos.le, le_rfl⟩
    obtain ⟨g, _, hg_0, hg_deriv, hg_nn, hg_mass⟩ :=
      exists_local_bilinear_kinetic_solution hD hη_meas hη_nonneg hCη hη_bdd
        hG_nonneg hG_bound hG_mass hτ hτ_small (hf₁_nn T₁ hT₁_mem) (hf₁_mass T₁ hT₁_mem)
    let f : ℝ → KineticSpace n D := fun t ↦ if t ≤ T₁ then f₁ t else g (t - T₁)
    have hf_left : ∀ t ≤ T₁, f t = f₁ t := fun t ht ↦ by simp [f, ht]
    have hf_right : ∀ t, T₁ ≤ t → f t = g (t - T₁) := fun t ht ↦ by
      by_cases hteq : t = T₁
      · subst hteq; simp [f, hg_0]
      · simp [f, not_le.mpr (lt_of_le_of_ne ht (Ne.symm hteq))]
    have hshift_deriv : ∀ t ∈ Set.Icc T₁ T₂,
        HasDerivWithinAt (fun s ↦ g (s - T₁))
          (bilinearKineticField D η G (g (t - T₁))) (Set.Icc T₁ T₂) t := by
      intro t ht
      have hmaps : MapsTo (fun s ↦ s - T₁) (Set.Icc T₁ T₂) (Set.Icc 0 τ) :=
        fun s hs ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, hT₂_eq]⟩
      have hsub_d : HasDerivWithinAt (fun s ↦ s - T₁) 1 (Set.Icc T₁ T₂) t := by
        simpa using ((hasDerivAt_id t).sub_const T₁).hasDerivWithinAt
      have hcomp := (hg_deriv (t - T₁) (hmaps ht)).scomp t hsub_d hmaps
      rw [one_smul] at hcomp
      exact hcomp
    have hf_deriv_all : ∀ t ∈ Set.Icc 0 T₂,
        HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Icc 0 T₂) t := by
      intro t ht
      have hunion : Set.Icc 0 T₂ = Set.Icc 0 T₁ ∪ Set.Icc T₁ T₂ :=
        (Set.Icc_union_Icc_eq_Icc hT₁_pos.le (by linarith)).symm
      rcases lt_trichotomy t T₁ with hlt | rfl | hgt
      · have hd1 : HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Icc 0 T₁) t := by
          rw [hf_left t hlt.le]
          exact (hf₁_deriv t ⟨ht.1, hlt.le⟩).congr (fun s hs ↦ hf_left s hs.2) (hf_left t hlt.le)
        have hbot : 𝓝[Set.Icc T₁ T₂] t = ⊥ := by
          rw [← notMem_closure_iff_nhdsWithin_eq_bot, closure_Icc]; intro hmem; linarith [hmem.1]
        have hnhds : 𝓝[Set.Icc 0 T₂] t = 𝓝[Set.Icc 0 T₁] t := by
          rw [hunion, nhdsWithin_union, hbot, sup_bot_eq]
        simpa [HasDerivWithinAt, HasDerivAtFilter, hnhds] using hd1
      · have hd_left : HasDerivWithinAt f (bilinearKineticField D η G (f T₁))
            (Set.Icc 0 T₁) T₁ := by
          rw [hf_left T₁ le_rfl]
          exact (hf₁_deriv T₁ hT₁_mem).congr (fun s hs ↦ hf_left s hs.2) (hf_left T₁ le_rfl)
        have hd_right : HasDerivWithinAt f (bilinearKineticField D η G (f T₁))
            (Set.Icc T₁ T₂) T₁ := by
          rw [hf_right T₁ le_rfl]
          exact (hshift_deriv T₁ ⟨le_rfl, by linarith⟩).congr
            (fun s hs ↦ hf_right s hs.1) (hf_right T₁ le_rfl)
        rw [hunion]; exact hd_left.union hd_right
      · have hd2 : HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Icc T₁ T₂) t := by
          rw [hf_right t hgt.le]
          exact (hshift_deriv t ⟨hgt.le, ht.2⟩).congr
            (fun s hs ↦ hf_right s hs.1) (hf_right t hgt.le)
        have hbot : 𝓝[Set.Icc 0 T₁] t = ⊥ := by
          rw [← notMem_closure_iff_nhdsWithin_eq_bot, closure_Icc]; intro hmem; linarith [hmem.2]
        have hnhds : 𝓝[Set.Icc 0 T₂] t = 𝓝[Set.Icc T₁ T₂] t := by
          rw [hunion, nhdsWithin_union, hbot, bot_sup_eq]
        simpa [HasDerivWithinAt, HasDerivAtFilter, hnhds] using hd2
    have hf_diffOn : DifferentiableOn ℝ f (Set.Icc 0 T₂) :=
      fun t ht ↦ (hf_deriv_all t ht).differentiableWithinAt
    have hf_c1 : ContDiffOn ℝ 1 f (Set.Icc 0 T₂) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT₂_pos)]
      refine ⟨hf_diffOn, ?_⟩
      have hderiv_eq : EqOn (fun t ↦ bilinearKineticField D η G (f t))
          (derivWithin f (Set.Icc 0 T₂)) (Set.Icc 0 T₂) :=
        fun t ht ↦ ((hf_deriv_all t ht).derivWithin (uniqueDiffOn_Icc hT₂_pos t ht)).symm
      have hvec_cont :=
        (contDiff_bilinearKineticField hD hη_meas hη_nonneg hη_bdd (G := G)).continuous
      exact (hvec_cont.comp_continuousOn hf_diffOn.continuousOn).congr hderiv_eq.symm
    refine ⟨f, hf_c1, by rw [hf_left 0 hT₁_pos.le, hf₁_0], hf_deriv_all, ?_, ?_⟩
    · intro t ht; by_cases hle : t ≤ T₁
      · rw [hf_left t hle]; exact hf₁_nn t ⟨ht.1, hle⟩
      · have ht₂ : t ≤ T₂ := ht.2
        rw [hf_right t (le_of_not_ge hle)]
        exact hg_nn (t - T₁) ⟨by linarith, by linarith⟩
    · intro t ht; by_cases hle : t ≤ T₁
      · rw [hf_left t hle]; exact hf₁_mass t ⟨ht.1, hle⟩
      · have ht₂ : t ≤ T₂ := ht.2
        rw [hf_right t (le_of_not_ge hle)]
        exact hg_mass (t - T₁) ⟨by linarith, by linarith⟩

private theorem exists_small_step {Cη : ℝ} (hCη : 0 < Cη) :
    ∃ τ : ℝ, 0 < τ ∧ 5 * (1 - Real.exp (-Cη * τ)) ≤ (1 / 2 : ℝ) := by
  let τ : ℝ := Real.log (10 / 9 : ℝ) / Cη
  refine ⟨τ, div_pos (Real.log_pos (by norm_num)) hCη, ?_⟩
  have hmul : -Cη * τ = -Real.log (10 / 9 : ℝ) := by simp only [τ]; field_simp [hCη.ne']
  rw [hmul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10 / 9)]; norm_num

/-- Finite-horizon existence, uniqueness, positivity, and mass conservation for the abstract
bilinear kinetic equation $\partial_t f = G(f, f) - L(f, f)$ on $[0, T]$ ($T > 0$). -/
theorem existsUnique_bilinear_kinetic_solution_Icc {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη T : ℝ}
    (G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D)
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 < Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hG_nonneg : ∀ f g, IsNonnegState f → IsNonnegState g → IsNonnegState (G f g))
    (hG_bound : ∀ f g, ‖G f g‖ ≤ Cη * ‖f‖ * ‖g‖)
    (hG_mass : ∀ f g, totalMass (G f g) = totalMass (kineticLoss D η f g))
    (hT : 0 < T) {f₀ : KineticSpace n D} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 f (Set.Icc 0 T) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Icc 0 T, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace n D,
        ContinuousOn g (Set.Icc 0 T) → g 0 = f₀ →
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt g (bilinearKineticField D η G (g t)) (Set.Icc 0 T) t) →
        EqOn g f (Set.Icc 0 T) := by
  obtain ⟨τ, hτ_pos, hτ_small⟩ := exists_small_step hCη
  obtain ⟨m, hm⟩ := exists_nat_gt (T / τ)
  have hT_le : T ≤ (m + 1 : ℕ) * τ := by
    have hm' : T < m * τ := (div_lt_iff₀ hτ_pos).mp hm
    have hle : (m : ℝ) * τ ≤ (m + 1 : ℕ) * τ := by push_cast; nlinarith
    linarith
  obtain ⟨f, hf_c1, hf_0, hf_deriv, hf_nn, hf_mass⟩ :=
    exists_stitched_bilinear_kinetic_solution hD hη_meas hη_nonneg hCη hη_bdd
      hG_nonneg hG_bound hG_mass hτ_pos hτ_small hf₀_nonneg hf₀_mass m
  have hsub : Set.Icc 0 T ⊆ Set.Icc 0 ((m + 1 : ℕ) * τ) := Set.Icc_subset_Icc_right hT_le
  have hf_deriv_T : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Icc 0 T) t :=
    fun t ht ↦ (hf_deriv t (hsub ht)).mono hsub
  refine ⟨f, hf_c1.mono hsub, hf_0, hf_deriv_T,
    fun t ht ↦ hf_nn t (hsub ht), fun t ht ↦ hf_mass t (hsub ht), ?_⟩
  intro g hg_cont hg_0 hg_deriv
  exact bilinear_kinetic_solution_unique_Icc hD hη_meas hη_nonneg hCη.le hη_bdd hG_bound hT.le
    hg_cont hg_deriv (hf_c1.mono hsub).continuousOn hf_deriv_T (hg_0.trans hf_0.symm)

/-- Global-in-time ($t \in [0, \infty)$) existence, uniqueness, positivity, and mass conservation
for the abstract bilinear kinetic equation $\partial_t f = G(f, f) - L(f, f)$. -/
theorem existsUnique_bilinear_kinetic_solution_Ici {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (G : KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D)
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 < Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hG_nonneg : ∀ f g, IsNonnegState f → IsNonnegState g → IsNonnegState (G f g))
    (hG_bound : ∀ f g, ‖G f g‖ ≤ Cη * ‖f‖ * ‖g‖)
    (hG_mass : ∀ f g, totalMass (G f g) = totalMass (kineticLoss D η f g))
    {f₀ : KineticSpace n D} (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace n D,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (bilinearKineticField D η G (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) := by
  have hex : ∀ k : ℕ, ∃ fk : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 fk (Set.Icc 0 (k + 1 : ℝ)) ∧ fk 0 = f₀ ∧
      (∀ t ∈ Set.Icc 0 (k + 1 : ℝ),
        HasDerivWithinAt fk (bilinearKineticField D η G (fk t)) (Set.Icc 0 (k + 1 : ℝ)) t) ∧
      (∀ t ∈ Set.Icc 0 (k + 1 : ℝ), IsNonnegState (fk t)) ∧
      (∀ t ∈ Set.Icc 0 (k + 1 : ℝ), totalMass (fk t) = 1) := fun k ↦ by
    obtain ⟨fk, h1, h2, h3, h4, h5, _⟩ :=
      existsUnique_bilinear_kinetic_solution_Icc G hD hη_meas hη_nonneg hCη hη_bdd
        hG_nonneg hG_bound hG_mass (by positivity : (0 : ℝ) < k + 1) hf₀_nonneg hf₀_mass
    exact ⟨fk, h1, h2, h3, h4, h5⟩
  choose fk hfk_c1 hfk_0 hfk_deriv hfk_nn hfk_mass using hex
  have hcoh : ∀ {k m : ℕ}, k ≤ m → EqOn (fk k) (fk m) (Set.Icc 0 (k + 1 : ℝ)) := by
    intro k m hkm
    have hsub : Set.Icc 0 (k + 1 : ℝ) ⊆ Set.Icc 0 (m + 1 : ℝ) :=
      Set.Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hkm 1)
    exact bilinear_kinetic_solution_unique_Icc hD hη_meas hη_nonneg hCη.le hη_bdd hG_bound
      (by positivity) (hfk_c1 k).continuousOn (hfk_deriv k)
      ((hfk_c1 m).continuousOn.mono hsub) (fun t ht ↦ (hfk_deriv m t (hsub ht)).mono hsub)
      ((hfk_0 k).trans (hfk_0 m).symm)
  let f : ℝ → KineticSpace n D := fun t ↦ fk ⌊max 0 t⌋₊ t
  have hf_agrees : ∀ (k : ℕ), ∀ t ∈ Set.Icc 0 (k + 1 : ℝ), f t = fk k t := by
    intro k t ht
    change fk ⌊max 0 t⌋₊ t = fk k t
    rw [max_eq_right ht.1]
    rcases le_total ⌊t⌋₊ k with hle | hge
    · exact hcoh hle ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
    · exact (hcoh hge ht).symm
  have hf0_eq : f 0 = f₀ := by
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 ((0 : ℕ) + 1 : ℝ) := ⟨le_rfl, by norm_num⟩
    rw [hf_agrees 0 0 h0mem, hfk_0 0]
  have hf_deriv_Ici : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt f (bilinearKineticField D η G (f t)) (Set.Ici 0) t := by
    intro t ht
    obtain ⟨k, hk⟩ := exists_nat_gt t
    have htk : t < (k + 1 : ℝ) := by linarith
    have ht_mem : t ∈ Set.Icc 0 (k + 1 : ℝ) := ⟨ht, htk.le⟩
    have hd_k : HasDerivWithinAt f (bilinearKineticField D η G (f t))
        (Set.Icc 0 (k + 1 : ℝ)) t := by
      rw [hf_agrees k t ht_mem]
      exact (hfk_deriv k t ht_mem).congr (fun s hs ↦ hf_agrees k s hs) (hf_agrees k t ht_mem)
    have hnhds : 𝓝[Set.Icc 0 (k + 1 : ℝ)] t = 𝓝[Set.Ici 0] t := by
      apply le_antisymm (nhdsWithin_mono t Set.Icc_subset_Ici_self)
      rw [nhdsWithin_le_iff, mem_nhdsWithin]
      exact ⟨Set.Iio (k + 1 : ℝ), isOpen_Iio, htk, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
    simpa [HasDerivWithinAt, HasDerivAtFilter, hnhds] using hd_k
  have hf_diffOn : DifferentiableOn ℝ f (Set.Ici 0) :=
    fun t ht ↦ (hf_deriv_Ici t ht).differentiableWithinAt
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨hf_diffOn, ?_⟩
    have hderiv_eq : EqOn (fun t ↦ bilinearKineticField D η G (f t))
        (derivWithin f (Set.Ici 0)) (Set.Ici 0) :=
      fun t ht ↦ ((hf_deriv_Ici t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)).symm
    have hvec_cont :=
      (contDiff_bilinearKineticField hD hη_meas hη_nonneg hη_bdd (G := G)).continuous
    exact (hvec_cont.comp_continuousOn hf_diffOn.continuousOn).congr hderiv_eq.symm
  refine ⟨f, hf_c1, hf0_eq, hf_deriv_Ici, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨k, hk⟩ := exists_nat_gt t
    rw [hf_agrees k t ⟨ht, by linarith⟩]; exact hfk_nn k t ⟨ht, by linarith⟩
  · intro t ht; obtain ⟨k, hk⟩ := exists_nat_gt t
    rw [hf_agrees k t ⟨ht, by linarith⟩]; exact hfk_mass k t ⟨ht, by linarith⟩
  · intro g hg_cont hg_0 hg_deriv t ht
    obtain ⟨k, hk⟩ := exists_nat_gt t
    have hsub : Set.Icc 0 (k + 1 : ℝ) ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    exact bilinear_kinetic_solution_unique_Icc hD hη_meas hη_nonneg hCη.le hη_bdd hG_bound
      (by positivity) (hg_cont.mono hsub) (fun s hs ↦ (hg_deriv s (hsub hs)).mono hsub)
      (hf_c1.continuousOn.mono hsub) (fun s hs ↦ (hf_deriv_Ici s (hsub hs)).mono hsub)
      (hg_0.trans hf0_eq.symm) ⟨ht, by linarith⟩


end Papers.arxiv_2512_10027
