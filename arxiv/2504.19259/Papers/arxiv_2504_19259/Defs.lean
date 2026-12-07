module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adwait Datar, Nihat Ay, "Convergence
   Properties of Natural Gradient Descent for Minimizing KL Divergence", arXiv:2504.19259 (v2),
   https://arxiv.org/abs/2504.19259. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Probability Simplex Charts, Dual Potentials, and Legendre Hessian Duality

Information-geometric foundations on the open discrete probability simplex from `arXiv:2504.19259v2`
under standard Lean axioms:
1. **Open probability simplex**: `openSimplex n`, coordinate bounds, convexity, `uniformDist n`, and
   the discrete probability measure bridge `simplexMeasure`.
2. **Mixture and exponential global charts**: `phiM`, `etaDomain n`, `etaLast`, `phiMInv`,
   `phiMHomeomorph`, log-partition potential `psi`, `phiE`, `phiEInv`, and `phiEHomeomorph`.
3. **Dual potential, Legendre conjugacy, and inverse Hessians**: negative-entropy potential
   `varphi`, reciprocal gradients `gradient_psi` and `gradient_varphi`, closed-form
   positive-definite Hessians `hessianMat_varphi` and `hessianMat_psi`, strict convexity, Legendre
   conjugacy (`varphi_eq_max_legendre`, `psi_eq_max_legendre`), and
   `hessianMat_varphi_eq_inv_hessianMat_psi`.

Read against `intro_inf_geom.tex` (lines 1–79) and `proofs.tex`
(lines 52–68). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2504_19259

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal Gradient Matrix MatrixOrder RealInnerProductSpace Topology

/-! ### 1. Open Probability Simplex and Measure Bridge -/

/-- Open `n`-dimensional probability simplex of strictly positive vectors summing to `1`. -/
def openSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) := {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}
theorem openSimplex_def (n : ℕ) : openSimplex n = {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} := by rfl
@[simp, grind =] theorem mem_openSimplex_iff {n : ℕ} {p : Fin (n + 1) → ℝ} :
    p ∈ openSimplex n ↔ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := Iff.rfl

/-- Every coordinate of `p ∈ openSimplex n` is at most `1`. -/
theorem le_one_of_mem_openSimplex {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n)
    (i : Fin (n + 1)) : p i ≤ 1 :=
  hp.2 ▸ Finset.single_le_sum (fun j _ ↦ (hp.1 j).le) (Finset.mem_univ i)

/-- When `n ≠ 0`, every coordinate of `p ∈ openSimplex n` lies strictly inside `(0, 1)`. -/
theorem mem_Ioo_of_mem_openSimplex {n : ℕ} [NeZero n] {p : Fin (n + 1) → ℝ}
    (hp : p ∈ openSimplex n) (i : Fin (n + 1)) : p i ∈ Set.Ioo 0 1 := by
  let j : Fin (n + 1) := if i = 0 then ⟨1, by have := NeZero.ne n; omega⟩ else 0
  have hij : i ≠ j := by by_cases h : i = 0 <;> simp [j, h]
  have hpair : p i + p j ≤ ∑ k : Fin (n + 1), p k := by
    classical
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ (hp.1 k).le
  exact ⟨hp.1 i, by linarith [hp.1 j, hp.2]⟩

/-- The open probability simplex `openSimplex n` is convex. -/
theorem convex_openSimplex (n : ℕ) : Convex ℝ (openSimplex n) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2, hab]⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hq.1 i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp.1 i)) (mul_nonneg hb (hq.1 i).le)

/-- Uniform probability distribution on `Fin (n + 1)`. -/
noncomputable def uniformDist (n : ℕ) : Fin (n + 1) → ℝ := fun _ ↦ 1 / ((n : ℝ) + 1)
theorem uniformDist_def (n : ℕ) : uniformDist n = fun _ ↦ 1 / ((n : ℝ) + 1) := by rfl
@[simp, grind =] theorem uniformDist_apply (n : ℕ) (i : Fin (n + 1)) :
    uniformDist n i = 1 / ((n : ℝ) + 1) := by rfl

/-- The uniform distribution lies in `openSimplex n`. -/
theorem uniformDist_mem_openSimplex (n : ℕ) : uniformDist n ∈ openSimplex n :=
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  ⟨fun _ ↦ div_pos one_pos hpos, by simp [div_eq_mul_inv, mul_inv_cancel₀ hpos.ne']⟩

/-- Discrete measure `∑ i, p_i δ_i` on `Fin (n + 1)` associated with a weight vector `p`. -/
noncomputable def simplexMeasure {n : ℕ} (p : Fin (n + 1) → ℝ) : Measure (Fin (n + 1)) :=
  ∑ i : Fin (n + 1), ENNReal.ofReal (p i) • Measure.dirac i
theorem simplexMeasure_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    simplexMeasure p = ∑ i : Fin (n + 1), ENNReal.ofReal (p i) • Measure.dirac i := by rfl

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (t : Set α) : (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem simplexMeasure_singleton {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    simplexMeasure p {i} = ENNReal.ofReal (p i) := by
  rw [simplexMeasure_def, measure_finset_sum_apply]
  simp [Measure.dirac_apply' _ (measurableSet_singleton i), Set.indicator_apply, eq_comm]
@[simp, grind =] theorem simplexMeasure_real_singleton {n : ℕ} {p : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) (hpi : 0 ≤ p i) : (simplexMeasure p).real {i} = p i := by
  rw [Measure.real, simplexMeasure_singleton, ENNReal.toReal_ofReal hpi]

/-- For `p ∈ openSimplex n`, every singleton has nonzero `simplexMeasure p` mass. -/
theorem simplexMeasure_singleton_ne_zero {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : p ∈ openSimplex n) (i : Fin (n + 1)) : simplexMeasure p {i} ≠ 0 :=
  simplexMeasure_singleton p i ▸ (ENNReal.ofReal_pos.mpr (hp.1 i)).ne'

/-- For `p ∈ openSimplex n`, `simplexMeasure p` is a probability measure on `Fin (n + 1)`. -/
theorem isProbabilityMeasure_simplexMeasure {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : p ∈ openSimplex n) : IsProbabilityMeasure (simplexMeasure p) := by
  refine ⟨?_⟩; rw [simplexMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hp.1 i).le, hp.2, ENNReal.ofReal_one]

/-! ### 2. Mixture and Exponential Global Coordinate Charts -/

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
@[simp] private lemma coordCLM_apply {n : ℕ} (i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    coordCLM i w = w.ofLp i := rfl
private lemma contDiff_ofLp_apply {n : ℕ} (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) := (coordCLM i).contDiff
private lemma ofLp_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := rfl

/-- Mixture coordinate chart `φ_m : S_n → ℝ^n` projecting onto the first `n` probabilities. -/
noncomputable def phiM {n : ℕ} (p : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)
theorem phiM_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    phiM p = WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc) := by rfl
@[simp, grind =] theorem phiM_apply {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) :
    (phiM p).ofLp i = p i.castSucc := by rfl

/-- Open mixture-parameter domain `{η ∈ ℝ^n | (∀ i, 0 < η_i) ∧ ∑ i, η_i < 1}`. -/
def etaDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {η | (∀ i : Fin n, 0 < η.ofLp i) ∧ ∑ i : Fin n, η.ofLp i < 1}
theorem etaDomain_def (n : ℕ) :
    etaDomain n = {η | (∀ i : Fin n, 0 < η.ofLp i) ∧ ∑ i : Fin n, η.ofLp i < 1} := by rfl
@[simp, grind =] theorem mem_etaDomain_iff {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} :
    η ∈ etaDomain n ↔ (∀ i : Fin n, 0 < η.ofLp i) ∧ ∑ i : Fin n, η.ofLp i < 1 := Iff.rfl

/-- Residual probability mass `1 - ∑_{i=1}^n η_i` at the `(n + 1)`-th outcome. -/
def etaLast {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) : ℝ := 1 - ∑ i : Fin n, η.ofLp i
theorem etaLast_def {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    etaLast η = 1 - ∑ i : Fin n, η.ofLp i := by rfl
/-- On `etaDomain n`, the residual mass `etaLast η` is strictly positive. -/
theorem etaLast_pos {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    0 < etaLast η := sub_pos.mpr hη.2
/-- Every coordinate of `η ∈ etaDomain n` lies strictly inside `(0, 1)`. -/
theorem mem_Ioo_of_mem_etaDomain {n : ℕ} {η : EuclideanSpace ℝ (Fin n)}
    (hη : η ∈ etaDomain n) (i : Fin n) : η.ofLp i ∈ Set.Ioo 0 1 :=
  ⟨hη.1 i, (Finset.single_le_sum (fun j _ ↦ (hη.1 j).le) (Finset.mem_univ i)).trans_lt hη.2⟩

/-- The mixture domain `etaDomain n` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_etaDomain (n : ℕ) : IsOpen (etaDomain n) := by
  rw [show etaDomain n = (⋂ i : Fin n, {η : EuclideanSpace ℝ (Fin n) | 0 < η.ofLp i}) ∩
    {η : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, η.ofLp i < 1} by ext η; simp [etaDomain_def]]
  exact (isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (contDiff_ofLp_apply i).continuous).inter
    (isOpen_lt (ContDiff.sum fun i _ ↦ contDiff_ofLp_apply i).continuous continuous_const)

/-- The mixture domain `etaDomain n` is convex. -/
theorem convex_etaDomain (n : ℕ) : Convex ℝ (etaDomain n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩ <;> simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy.2
    · nlinarith [hx.2, hy.2]

/-- Inverse mixture chart `φ_m⁻¹(η) = (η_1, ..., η_n, 1 - ∑_{k=1}^n η_k)`. -/
noncomputable def phiMInv {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.snoc η.ofLp (etaLast η)
theorem phiMInv_def {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    phiMInv η = Fin.snoc η.ofLp (etaLast η) := by rfl
@[simp, grind =] theorem phiMInv_castSucc {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phiMInv η i.castSucc = η.ofLp i := by simp [phiMInv_def]
@[simp, grind =] theorem phiMInv_last {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    phiMInv η (Fin.last n) = etaLast η := by simp [phiMInv_def]
/-- The entries of `phiMInv η` always sum to `1`. -/
theorem sum_phiMInv {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin (n + 1), phiMInv η i = 1 := by rw [Fin.sum_univ_castSucc]; simp [etaLast_def]

@[simp] theorem etaLast_phiM {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    etaLast (phiM p) = p (Fin.last n) := by
  have hsum := hp.2; rw [Fin.sum_univ_castSucc] at hsum; rw [etaLast_def]; simp; linarith

/-- `phiM` maps `openSimplex n` into `etaDomain n`. -/
theorem phiM_mem_etaDomain {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    phiM p ∈ etaDomain n := by
  have hlast : 0 < etaLast (phiM p) := etaLast_phiM hp ▸ hp.1 (Fin.last n)
  exact ⟨fun i ↦ hp.1 i.castSucc, by rw [etaLast_def] at hlast; linarith⟩

/-- `phiMInv` maps `etaDomain n` into `openSimplex n`. -/
theorem phiMInv_mem_openSimplex {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    phiMInv η ∈ openSimplex n :=
  ⟨Fin.lastCases (by simpa using etaLast_pos hη) (fun i ↦ by simpa using hη.1 i), sum_phiMInv η⟩

@[simp] theorem phiM_phiMInv {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) : phiM (phiMInv η) = η := by
  ext i; simp
/-- `phiMInv` is a left inverse to `phiM` on `openSimplex n`. -/
theorem phiMInv_phiM {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    phiMInv (phiM p) = p := by
  ext i; exact Fin.lastCases (by simp [etaLast_phiM hp]) (fun _ ↦ by simp) i
/-- The image of `openSimplex n` under `phiM` is `etaDomain n`. -/
theorem image_phiM_openSimplex (n : ℕ) : phiM '' openSimplex n = etaDomain n := by
  ext η; exact ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ phiM_mem_etaDomain hp,
    fun hη ↦ ⟨phiMInv η, phiMInv_mem_openSimplex hη, phiM_phiMInv η⟩⟩
/-- `phiM` is injective on `openSimplex n`. -/
theorem injOn_phiM (n : ℕ) : Set.InjOn (phiM (n := n)) (openSimplex n) :=
  fun _ hp _ hq heq ↦ by rw [← phiMInv_phiM hp, ← phiMInv_phiM hq, heq]

/-- `phiM` is globally smooth (`C^∞`). -/
theorem contDiff_phiM (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (phiM (n := n)) := by
  rw [show (phiM (n := n)) = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘
    fun p : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ p i.castSucc from funext phiM_def]
  exact (ContinuousLinearMap.contDiff _).comp (contDiff_pi.mpr fun i ↦
    (LinearMap.toContinuousLinearMap
      (LinearMap.proj i.castSucc : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)).contDiff)

/-- `phiMInv` is globally smooth (`C^∞`). -/
theorem contDiff_phiMInv (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (phiMInv (n := n)) :=
  contDiff_pi.mpr (Fin.lastCases
    (by simp only [phiMInv_last, etaLast_def]
        exact contDiff_const.sub (ContDiff.sum fun j _ ↦ contDiff_ofLp_apply j))
    fun i ↦ by simpa only [phiMInv_castSucc] using contDiff_ofLp_apply i)

/-- Bundled homeomorphism `φ_m : openSimplex n ≃ₜ etaDomain n`. -/
noncomputable def phiMHomeomorph (n : ℕ) : openSimplex n ≃ₜ etaDomain n where
  toFun p := ⟨phiM p.1, phiM_mem_etaDomain p.2⟩
  invFun η := ⟨phiMInv η.1, phiMInv_mem_openSimplex η.2⟩
  left_inv p := Subtype.ext (phiMInv_phiM p.2)
  right_inv η := Subtype.ext (phiM_phiMInv η.1)
  continuous_toFun := ((contDiff_phiM n).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((contDiff_phiMInv n).continuous.comp continuous_subtype_val).subtype_mk _
@[simp] theorem phiMHomeomorph_apply {n : ℕ} (p : openSimplex n) :
    (phiMHomeomorph n p).1 = phiM p.1 := by rfl
@[simp] theorem phiMHomeomorph_symm_apply {n : ℕ} (η : etaDomain n) :
    ((phiMHomeomorph n).symm η).1 = phiMInv η.1 := by rfl

/-- Log-partition function `ψ(θ) = log(1 + ∑_{i=1}^n exp(θ_i))` of the exponential family. -/
noncomputable def psi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (1 + ∑ i : Fin n, Real.exp (θ.ofLp i))
theorem psi_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    psi θ = Real.log (1 + ∑ i : Fin n, Real.exp (θ.ofLp i)) := by rfl
/-- The partition sum `1 + ∑_{i=1}^n exp(θ_i)` is strictly positive. -/
theorem one_add_sum_exp_pos {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    0 < 1 + ∑ i : Fin n, Real.exp (θ.ofLp i) :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
/-- Exponentiating `psi θ` recovers the partition sum `1 + ∑_{i=1}^n exp(θ_i)`. -/
theorem exp_psi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    Real.exp (psi θ) = 1 + ∑ i : Fin n, Real.exp (θ.ofLp i) := Real.exp_log (one_add_sum_exp_pos θ)
/-- When `n ≠ 0`, `psi θ` is strictly positive for all `θ`. -/
theorem psi_pos {n : ℕ} [NeZero n] (θ : EuclideanSpace ℝ (Fin n)) : 0 < psi θ := by
  have h0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  exact psi_def θ ▸ Real.log_pos
    (by linarith [Finset.sum_pos (fun i _ ↦ Real.exp_pos (θ.ofLp i)) ⟨h0, Finset.mem_univ h0⟩])

/-- Exponential coordinate chart `φ_e : S_n → ℝ^n` with `θ_i = log(p_i / p_{n+1})`. -/
noncomputable def phiE {n : ℕ} (p : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ Real.log (p i.castSucc / p (Fin.last n)))
theorem phiE_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    phiE p = WithLp.toLp 2 (fun i : Fin n ↦ Real.log (p i.castSucc / p (Fin.last n))) := by rfl
@[simp, grind =] theorem phiE_apply {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) :
    (phiE p).ofLp i = Real.log (p i.castSucc / p (Fin.last n)) := by rfl

/-- Inverse exponential chart `φ_e⁻¹(θ) = (exp(θ_1 - ψ(θ)), ..., exp(θ_n - ψ(θ)), exp(-ψ(θ)))`. -/
noncomputable def phiEInv {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun i : Fin n ↦ Real.exp (θ.ofLp i - psi θ)) (Real.exp (-psi θ))
theorem phiEInv_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    phiEInv θ = Fin.snoc (fun i : Fin n ↦ Real.exp (θ.ofLp i - psi θ)) (Real.exp (-psi θ)) := by rfl
@[simp, grind =] theorem phiEInv_castSucc {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phiEInv θ i.castSucc = Real.exp (θ.ofLp i - psi θ) := by simp [phiEInv_def]
@[simp, grind =] theorem phiEInv_last {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    phiEInv θ (Fin.last n) = Real.exp (-psi θ) := by simp [phiEInv_def]
/-- Rational-exponential formula `exp(θ_i) / (1 + ∑_k exp(θ_k))` for `phiEInv θ i.castSucc`. -/
theorem phiEInv_castSucc_eq_div {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phiEInv θ i.castSucc = Real.exp (θ.ofLp i) / (1 + ∑ k : Fin n, Real.exp (θ.ofLp k)) := by
  rw [phiEInv_castSucc, Real.exp_sub, exp_psi]
/-- Rational-exponential formula `1 / (1 + ∑_k exp(θ_k))` for `phiEInv θ (Fin.last n)`. -/
theorem phiEInv_last_eq_div {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    phiEInv θ (Fin.last n) = 1 / (1 + ∑ k : Fin n, Real.exp (θ.ofLp k)) := by
  rw [phiEInv_last, Real.exp_neg, exp_psi, one_div]

/-- `phiEInv` maps every `θ : EuclideanSpace ℝ (Fin n)` into `openSimplex n`. -/
theorem phiEInv_mem_openSimplex {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    phiEInv θ ∈ openSimplex n := by
  refine ⟨Fin.lastCases (by simp [Real.exp_pos]) (fun _ ↦ by simp [Real.exp_pos]), ?_⟩
  rw [Fin.sum_univ_castSucc]; simp only [phiEInv_castSucc_eq_div, phiEInv_last_eq_div,
    ← Finset.sum_div, ← add_div, add_comm, div_self (one_add_sum_exp_pos θ).ne']

@[simp] theorem phiE_phiEInv {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : phiE (phiEInv θ) = θ := by
  ext i; rw [phiE_apply, phiEInv_castSucc, phiEInv_last, ← Real.exp_sub, sub_neg_eq_add,
    sub_add_cancel, Real.log_exp]

/-- Evaluating `psi` at `phiE p` for `p ∈ openSimplex n` yields `-log(p_{n+1})`. -/
theorem psi_phiE {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    psi (phiE p) = -Real.log (p (Fin.last n)) := by
  have hlast : 0 < p (Fin.last n) := hp.1 (Fin.last n)
  have hsum := hp.2; rw [Fin.sum_univ_castSucc] at hsum; rw [psi_def]
  have hexp : ∑ i : Fin n, Real.exp ((phiE p).ofLp i) =
      (∑ i : Fin n, p i.castSucc) / p (Fin.last n) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [phiE_apply, Real.exp_log (div_pos (hp.1 _) hlast)]
  rw [hexp, one_add_div hlast.ne', add_comm (p (Fin.last n)), hsum, one_div, Real.log_inv]

/-- `phiEInv` is a left inverse to `phiE` on `openSimplex n`. -/
theorem phiEInv_phiE {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    phiEInv (phiE p) = p := by
  have hlast : 0 < p (Fin.last n) := hp.1 (Fin.last n)
  ext i; exact Fin.lastCases (by rw [phiEInv_last, psi_phiE hp, neg_neg, Real.exp_log hlast])
    (fun j ↦ by rw [phiEInv_castSucc, phiE_apply, psi_phiE hp, sub_neg_eq_add,
      ← Real.log_mul (div_pos (hp.1 j.castSucc) hlast).ne' hlast.ne',
      div_mul_cancel₀ _ hlast.ne', Real.exp_log (hp.1 j.castSucc)]) i
/-- The image of `openSimplex n` under `phiE` is all of `EuclideanSpace ℝ (Fin n)`. -/
theorem image_phiE_openSimplex (n : ℕ) : phiE '' openSimplex n = Set.univ := by
  ext θ; exact ⟨fun _ ↦ mem_univ θ, fun _ ↦ ⟨phiEInv θ, phiEInv_mem_openSimplex θ, phiE_phiEInv θ⟩⟩
/-- `phiE` is injective on `openSimplex n`. -/
theorem injOn_phiE (n : ℕ) : Set.InjOn (phiE (n := n)) (openSimplex n) :=
  fun _ hp _ hq heq ↦ by rw [← phiEInv_phiE hp, ← phiEInv_phiE hq, heq]

/-- `psi` is globally smooth (`C^∞`). -/
theorem contDiff_psi {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (psi (n := n)) :=
  (funext psi_def) ▸ (contDiff_const.add (ContDiff.sum fun i _ ↦ (contDiff_ofLp_apply i).exp)).log
    fun θ ↦ (one_add_sum_exp_pos θ).ne'
/-- `phiEInv` is globally smooth (`C^∞`). -/
theorem contDiff_phiEInv {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (phiEInv (n := n)) :=
  contDiff_pi.mpr (Fin.lastCases (by simpa only [phiEInv_last] using contDiff_psi.neg.exp)
    fun i ↦ by simpa only [phiEInv_castSucc] using ((contDiff_ofLp_apply i).sub contDiff_psi).exp)

/-- `phiE` is continuous on `openSimplex n`. -/
theorem continuousOn_phiE (n : ℕ) : ContinuousOn (phiE (n := n)) (openSimplex n) := by
  rw [show (phiE (n := n)) = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘
    fun p : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ Real.log (p i.castSucc / p (Fin.last n)) from
    funext phiE_def]
  exact (ContinuousLinearMap.continuous _).comp_continuousOn (continuousOn_pi.mpr fun i ↦
    ContinuousOn.log ((continuousOn_apply i.castSucc _).div (continuousOn_apply (Fin.last n) _)
      fun _ hp ↦ (hp.1 (Fin.last n)).ne')
      fun _ hp ↦ (div_pos (hp.1 i.castSucc) (hp.1 (Fin.last n))).ne')

/-- Bundled homeomorphism `φ_e : openSimplex n ≃ₜ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def phiEHomeomorph (n : ℕ) : openSimplex n ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun p := phiE p.1
  invFun θ := ⟨phiEInv θ, phiEInv_mem_openSimplex θ⟩
  left_inv p := Subtype.ext (phiEInv_phiE p.2)
  right_inv θ := phiE_phiEInv θ
  continuous_toFun := (continuousOn_phiE n).comp_continuous continuous_subtype_val Subtype.prop
  continuous_invFun := contDiff_phiEInv.continuous.subtype_mk _
@[simp] theorem phiEHomeomorph_apply {n : ℕ} (p : openSimplex n) :
    phiEHomeomorph n p = phiE p.1 := by rfl
@[simp] theorem phiEHomeomorph_symm_apply {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    ((phiEHomeomorph n).symm θ).1 = phiEInv θ := by rfl

/-! ### 3. Dual Potential `varphi`, Gradients, Hessians, and Legendre Duality -/

/-- Negative-entropy potential `φ(η) = (∑_{i=1}^n η_i log η_i) + (1 - ∑_j η_j) log(1 - ∑_k η_k)`. -/
noncomputable def varphi {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, η.ofLp i * Real.log (η.ofLp i)) + etaLast η * Real.log (etaLast η)
theorem varphi_def {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    varphi η =
      (∑ i : Fin n, η.ofLp i * Real.log (η.ofLp i)) + etaLast η * Real.log (etaLast η) := by rfl
/-- `varphi η` equals the `(n + 1)`-term negative Shannon entropy of `phiMInv η`. -/
theorem varphi_eq_sum_phiMInv {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    varphi η = ∑ i : Fin (n + 1), phiMInv η i * Real.log (phiMInv η i) := by
  rw [Fin.sum_univ_castSucc]; simp [varphi_def]
/-- For `p ∈ openSimplex n`, `varphi (phiM p) = ∑_{i=1}^{n+1} p_i log p_i`. -/
theorem varphi_phiM_eq_sum {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    varphi (phiM p) = ∑ i : Fin (n + 1), p i * Real.log (p i) := by
  rw [varphi_eq_sum_phiMInv, phiMInv_phiM hp]

private lemma contDiff_etaLast {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (etaLast (n := n)) :=
  (funext etaLast_def) ▸ contDiff_const.sub (ContDiff.sum fun i _ ↦ contDiff_ofLp_apply i)
/-- `varphi` is `C^∞` on `etaDomain n`. -/
theorem contDiffOn_varphi {n : ℕ} : ContDiffOn ℝ (⊤ : ℕ∞) (varphi (n := n)) (etaDomain n) :=
  (funext varphi_def) ▸ (ContDiffOn.sum fun i _ ↦ (contDiff_ofLp_apply i).contDiffOn.mul
    ((contDiff_ofLp_apply i).contDiffOn.log fun _ hη ↦ (hη.1 i).ne')).add
    (contDiff_etaLast.contDiffOn.mul
      (contDiff_etaLast.contDiffOn.log fun _ hη ↦ (etaLast_pos hη).ne'))
/-- `varphi` is `C^∞` in a neighborhood of any `η ∈ etaDomain n`. -/
theorem contDiffAt_varphi {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    ContDiffAt ℝ (⊤ : ℕ∞) varphi η :=
  contDiffOn_varphi.contDiffAt ((isOpen_etaDomain n).mem_nhds hη)

/-- Exact gradient derivative of `psi`: `∇ ψ(θ) = φ_m(φ_e⁻¹(θ))`. -/
theorem hasGradientAt_psi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt psi (phiM (phiEInv θ)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 + ∑ i : Fin n, Real.exp (x.ofLp i))
      (∑ i : Fin n, Real.exp (θ.ofLp i) • coordCLM i) θ := by
    simpa using (HasFDerivAt.sum fun i _ ↦ by
      simpa only [Function.comp_def, coordCLM_apply] using
        (Real.hasDerivAt_exp (θ.ofLp i)).comp_hasFDerivAt θ (coordCLM i).hasFDerivAt).const_add 1
  refine (((Real.hasDerivAt_log (one_add_sum_exp_pos θ).ne').comp_hasFDerivAt θ
    hsum).congr_of_eventuallyEq (Eventually.of_forall psi_def)).congr_fderiv ?_
  ext v; simp only [smul_apply, sum_apply, coordCLM_apply, smul_eq_mul, toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, phiM_apply,
    phiEInv_castSucc_eq_div, div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem gradient_psi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    ∇ psi θ = phiM (phiEInv θ) := (hasGradientAt_psi θ).gradient
/-- `∇ psi θ` always lies in `etaDomain n`. -/
theorem gradient_psi_mem_etaDomain {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    ∇ psi θ ∈ etaDomain n := gradient_psi θ ▸ phiM_mem_etaDomain (phiEInv_mem_openSimplex θ)
/-- At `θ_p = phiE p` (`p ∈ openSimplex n`), `∇ psi (phiE p) = phiM p`. -/
theorem gradient_psi_phiE {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    ∇ psi (phiE p) = phiM p := by rw [gradient_psi, phiEInv_phiE hp]

private lemma hasDerivAt_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
  simpa [mul_inv_cancel₀ hx] using (hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx)
private lemma hasFDerivAt_etaLast {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (etaLast (n := n)) (-∑ i : Fin n, coordCLM i) η :=
  (((hasFDerivAt_const (1 : ℝ) η).sub (∑ i : Fin n, coordCLM i).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [etaLast_def, sum_apply])).congr_fderiv (zero_sub _)

/-- Exact gradient derivative of `varphi` on `etaDomain n`: `∇ φ(η) = φ_e(φ_m⁻¹(η))`. -/
theorem hasGradientAt_varphi {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    HasGradientAt varphi (phiE (phiMInv η)) η := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i * Real.log (x.ofLp i))
        ((Real.log (η.ofLp i) + 1) • coordCLM i) η := fun i ↦ by
    simpa only [Function.comp_def, coordCLM_apply] using
      (hasDerivAt_mul_log (hη.1 i).ne').comp_hasFDerivAt η (coordCLM i).hasFDerivAt
  have hlast := (hasDerivAt_mul_log (etaLast_pos hη).ne').comp_hasFDerivAt η (hasFDerivAt_etaLast η)
  refine (((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).add hlast).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [varphi_def, Finset.sum_apply])).congr_fderiv ?_
  ext v; simp only [add_apply, sum_apply, smul_apply, neg_apply, coordCLM_apply, smul_eq_mul,
    toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    phiE_apply, phiMInv_castSucc, phiMInv_last, mul_neg, Finset.mul_sum, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_div (hη.1 i).ne' (etaLast_pos hη).ne']; ring
/-- Gradient formula `∇ φ(η) = φ_e(φ_m⁻¹(η))` for `η ∈ etaDomain n`. -/
theorem gradient_varphi {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    ∇ varphi η = phiE (phiMInv η) := (hasGradientAt_varphi hη).gradient
/-- At `η_p = phiM p` (`p ∈ openSimplex n`), `∇ varphi (phiM p) = phiE p`. -/
theorem gradient_varphi_phiM {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    ∇ varphi (phiM p) = phiE p := by rw [gradient_varphi (phiM_mem_etaDomain hp), phiMInv_phiM hp]
/-- Inverse-gradient identity `∇ φ(∇ ψ(θ)) = θ` for all `θ`. -/
theorem gradient_varphi_gradient_psi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    ∇ varphi (∇ psi θ) = θ := by
  rw [gradient_psi, gradient_varphi (phiM_mem_etaDomain (phiEInv_mem_openSimplex θ)),
    phiMInv_phiM (phiEInv_mem_openSimplex θ), phiE_phiEInv]
/-- Inverse-gradient identity `∇ ψ(∇ φ(η)) = η` for `η ∈ etaDomain n`. -/
theorem gradient_psi_gradient_varphi {n : ℕ} {η : EuclideanSpace ℝ (Fin n)}
    (hη : η ∈ etaDomain n) : ∇ psi (∇ varphi η) = η := by
  rw [gradient_varphi hη, gradient_psi, phiEInv_phiE (phiMInv_mem_openSimplex hη), phiM_phiMInv]

private lemma hessianMat_eq_of_hasFDerivAt_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ}
    (hH : HasFDerivAt (∇ f) M.toEuclideanLin.toContinuousLinearMap x) :
    Optimization.hessianMat f x = M := by
  have hop : TauCeti.hessianOperator f x = M.toEuclideanLin.toContinuousLinearMap := by
    rw [← TauCeti.fderiv_gradient, hH.fderiv]
  ext i j
  have hv := congrArg (· i) (Optimization.hessianMat_mulVec f x (EuclideanSpace.single j (1 : ℝ)))
  rw [hop] at hv; simpa [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply] using hv

/-- Closed-form Hessian matrix `diag(1 / η_i) + (1 / (1 - ∑_k η_k)) 1 1ᵀ` of `varphi`. -/
noncomputable def varphiHessForm {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (η.ofLp i)⁻¹) + (etaLast η)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))
theorem varphiHessForm_def {n : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    varphiHessForm η =
      Matrix.diagonal (fun i ↦ (η.ofLp i)⁻¹) + (etaLast η)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rfl
@[simp, grind =] theorem varphiHessForm_apply {n : ℕ} (η : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : varphiHessForm η i j = (if i = j then (η.ofLp i)⁻¹ else 0) + (etaLast η)⁻¹ := by
  simp [varphiHessForm_def, Matrix.diagonal_apply]

/-- Explicit Hessian matrix of `varphi` on `etaDomain n`. -/
theorem hessianMat_varphi {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    Optimization.hessianMat varphi η = varphiHessForm η := by
  apply hessianMat_eq_of_hasFDerivAt_gradient
  have hev : (∇ varphi) =ᶠ[𝓝 η] fun x ↦ phiE (phiMInv x) :=
    ((isOpen_etaDomain n).eventually_mem hη).mono fun _ hx ↦ gradient_varphi hx
  have hlast_log := (Real.hasDerivAt_log (etaLast_pos hη).ne').comp_hasFDerivAt η
    (hasFDerivAt_etaLast η)
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (phiE (phiMInv x)).ofLp i)
        ((η.ofLp i)⁻¹ • coordCLM i - (etaLast η)⁻¹ • (-∑ k : Fin n, coordCLM k)) η := fun i ↦ by
    have hlog_i : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (x.ofLp i))
        ((η.ofLp i)⁻¹ • coordCLM i) η := by
      simpa only [Function.comp_def, coordCLM_apply] using
        (Real.hasDerivAt_log (hη.1 i).ne').comp_hasFDerivAt η (coordCLM i).hasFDerivAt
    refine (hlog_i.sub hlast_log).congr_of_eventuallyEq
      (((isOpen_etaDomain n).eventually_mem hη).mono fun x hx ↦ ?_)
    simp [phiE_apply, Real.log_div (hx.1 i).ne' (etaLast_pos hx).ne']
  refine (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp η
    (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v i; change ((η.ofLp i)⁻¹ • coordCLM i - (etaLast η)⁻¹ • (-∑ k : Fin n, coordCLM k)) v =
    (varphiHessForm η *ᵥ v.ofLp) i
  simp only [sub_apply, smul_apply, neg_apply, sum_apply, coordCLM_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, varphiHessForm_apply, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; ring

/-- Closed-form Hessian matrix `diag(∇ψ(θ)) - ∇ψ(θ) ∇ψ(θ)ᵀ` of `psi`. -/
noncomputable def psiHessForm {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (∇ psi θ).ofLp - Matrix.vecMulVec (∇ psi θ).ofLp (∇ psi θ).ofLp
theorem psiHessForm_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    psiHessForm θ =
      Matrix.diagonal (∇ psi θ).ofLp - Matrix.vecMulVec (∇ psi θ).ofLp (∇ psi θ).ofLp := by rfl
@[simp, grind =] theorem psiHessForm_apply {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    psiHessForm θ i j =
      (if i = j then (∇ psi θ).ofLp i else 0) - (∇ psi θ).ofLp i * (∇ psi θ).ofLp j := by
  simp [psiHessForm_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Explicit Hessian matrix of `psi` at every `θ : EuclideanSpace ℝ (Fin n)`. -/
theorem hessianMat_psi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMat psi θ = psiHessForm θ := by
  apply hessianMat_eq_of_hasFDerivAt_gradient
  have hpsi : HasFDerivAt (psi (n := n)) (toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ psi θ)) θ := by
    have h := (hasGradientAt_psi θ).hasFDerivAt; rwa [← gradient_psi] at h
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (∇ psi x).ofLp i)
        ((∇ psi θ).ofLp i • (coordCLM i - toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ psi θ))) θ :=
    fun i ↦ by
      simpa [Function.comp_def, gradient_psi, phiM_apply, phiEInv_castSucc] using
        (Real.hasDerivAt_exp (θ.ofLp i - psi θ)).comp_hasFDerivAt θ
          ((coordCLM i).hasFDerivAt.sub hpsi)
  have hlp := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp θ
    (hasFDerivAt_pi.mpr hcoord)
  refine (hlp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v i
  change ((∇ psi θ).ofLp i • (coordCLM i - toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ psi θ))) v =
    (psiHessForm θ *ᵥ v.ofLp) i
  simp only [smul_apply, sub_apply, coordCLM_apply, toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, smul_eq_mul,
    Matrix.mulVec, psiHessForm_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
  rw [mul_sub]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Sherman–Morrison product identity `∇²φ(∇ψ(θ)) * ∇²ψ(θ) = I`. -/
theorem hessianMat_varphi_mul_hessianMat_psi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMat varphi (∇ psi θ) * Optimization.hessianMat psi θ = 1 := by
  have hη := gradient_psi_mem_etaDomain θ
  rw [hessianMat_varphi hη, hessianMat_psi]
  have hlast_ne : etaLast (∇ psi θ) ≠ 0 := (etaLast_pos hη).ne'
  have hsum : ∑ k : Fin n, (∇ psi θ).ofLp k = 1 - etaLast (∇ psi θ) := by rw [etaLast_def]; ring
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [varphiHessForm_apply, psiHessForm_apply, add_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, hsum]
  have hi_ne : (∇ psi θ).ofLp i ≠ 0 := (hη.1 i).ne'
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> field_simp [hi_ne, hlast_ne] <;> ring

/-- Commuted product identity `∇²ψ(θ) * ∇²φ(∇ψ(θ)) = I`. -/
theorem hessianMat_psi_mul_hessianMat_varphi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMat psi θ * Optimization.hessianMat varphi (∇ psi θ) = 1 := by
  have hs₁ := Optimization.isSymm_hessianMat (x := θ) (contDiff_psi.contDiffAt.of_le (by norm_num))
  have hs₂ := Optimization.isSymm_hessianMat
    ((contDiffAt_varphi (gradient_psi_mem_etaDomain θ)).of_le (by norm_num))
  rw [← hs₁.eq, ← hs₂.eq, ← Matrix.transpose_mul, hessianMat_varphi_mul_hessianMat_psi θ,
    Matrix.transpose_one]

/-- Inverse Hessian relation `∇²φ(φ_m(p)) = (∇²ψ(φ_e(p)))⁻¹` for `p ∈ openSimplex n`. -/
theorem hessianMat_varphi_eq_inv_hessianMat_psi {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : p ∈ openSimplex n) :
    Optimization.hessianMat varphi (phiM p) = (Optimization.hessianMat psi (phiE p))⁻¹ := by
  have hmul := hessianMat_psi_mul_hessianMat_varphi (phiE p)
  rw [gradient_psi_phiE hp] at hmul; exact (Matrix.inv_eq_right_inv hmul).symm
/-- Dual inverse Hessian relation `∇²ψ(φ_e(p)) = (∇²φ(φ_m(p)))⁻¹` for `p ∈ openSimplex n`. -/
theorem hessianMat_psi_eq_inv_hessianMat_varphi {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : p ∈ openSimplex n) :
    Optimization.hessianMat psi (phiE p) = (Optimization.hessianMat varphi (phiM p))⁻¹ := by
  have hmul := hessianMat_varphi_mul_hessianMat_psi (phiE p)
  rw [gradient_psi_phiE hp] at hmul; exact (Matrix.inv_eq_right_inv hmul).symm

/-- On `etaDomain n`, the Hessian matrix `∇²φ(η)` is symmetric positive definite. -/
theorem posDef_hessianMat_varphi {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    (Optimization.hessianMat varphi η).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Optimization.isHermitian_hessianMat ((contDiffAt_varphi hη).of_le (by norm_num))) fun u hu ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  rw [star_trivial, hessianMat_varphi hη, varphiHessForm_def, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hdiag : 0 < u ⬝ᵥ (Matrix.diagonal (fun i ↦ (η.ofLp i)⁻¹) *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_pos' (fun i _ ↦ ?_)
      ⟨i₀, Finset.mem_univ i₀, by nlinarith [mul_self_pos.mpr hi₀, inv_pos.mpr (hη.1 i₀)]⟩
    have := inv_nonneg.mpr (hη.1 i).le; nlinarith [sq_nonneg (u i)]
  have hones : 0 ≤ (etaLast η)⁻¹ * (u ⬝ᵥ (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ u)) := by
    rw [show u ⬝ᵥ (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ u) = (∑ i : Fin n, u i) ^ 2 by
      simp [dotProduct, Matrix.mulVec, sq, Finset.sum_mul]]
    exact mul_nonneg (inv_nonneg.mpr (etaLast_pos hη).le) (sq_nonneg _)
  linarith

/-- At every `θ`, the Hessian matrix `∇²ψ(θ)` is symmetric positive definite. -/
theorem posDef_hessianMat_psi {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    (Optimization.hessianMat psi θ).PosDef := by
  have hp := phiEInv_mem_openSimplex θ; have heq := hessianMat_psi_eq_inv_hessianMat_varphi hp
  rw [phiE_phiEInv] at heq; rw [heq]; exact (posDef_hessianMat_varphi (phiM_mem_etaDomain hp)).inv

/-- A `C²` function on an open convex set `U ⊆ EuclideanSpace ℝ (Fin n)` with positive-definite
Hessian matrix everywhere on `U` is strictly convex on `U`. -/
theorem strictConvexOn_of_posDef_hessianMat {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hf : ContDiffOn ℝ 2 f U) (hpos : ∀ x ∈ U, (Optimization.hessianMat f x).PosDef) :
    StrictConvexOn ℝ U f := by
  refine ⟨hU_conv, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin n) := y - x
  have hv : v.ofLp ≠ 0 := fun h0 ↦ hne.symm (sub_eq_zero.mp ((WithLp.ofLp_eq_zero _).mp h0))
  set D : Set ℝ := {t : ℝ | x + t • v ∈ U}
  have hD_open : IsOpen D := hU_open.preimage (by fun_prop)
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ D := fun t ht ↦ by
    rw [Set.mem_ofPred_eq, show x + t • v = (1 - t) • x + t • y by dsimp [v]; module]
    exact hU_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  set φ : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hderiv : ∀ t ∈ D, HasDerivAt φ ⟪v, ∇ f (x + t • v)⟫_ℝ t ∧
      HasDerivAt (fun s ↦ ⟪v, ∇ f (x + s • v)⟫_ℝ)
        (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) t := fun t ht ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hfc : ContDiffAt ℝ 2 f (x + t • v) := hf.contDiffAt (hU_open.mem_nhds ht)
    exact ⟨by simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
        (hfc.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ,
      by simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
          Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using
        (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (hfc.hasDerivAt_gradient_comp hγ)⟩
  have hderiv2 : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 < (deriv^[2] φ) t := fun t ht ↦ by
    rw [interior_Icc] at ht; have htD : t ∈ D := hIcc (Ioo_subset_Icc_self ht)
    have hd1 : deriv φ =ᶠ[𝓝 t] fun s ↦ ⟪v, ∇ f (x + s • v)⟫_ℝ :=
      (hD_open.eventually_mem htD).mono fun s hs ↦ (hderiv s hs).1.deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, (hderiv t htD).2.deriv]
    simpa only [star_trivial] using (hpos (x + t • v) htD).dotProduct_mulVec_pos hv
  have hline := (strictConvexOn_of_deriv2_pos (convex_Icc (0 : ℝ) 1)
    (fun t ht ↦ (hderiv t (hIcc ht)).1.continuousAt.continuousWithinAt) hderiv2).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb hab
  simp only [φ, smul_eq_mul, mul_zero, zero_add, mul_one, zero_smul, add_zero, one_smul] at hline
  rwa [add_sub_cancel x y, show x + b • v = a • x + b • y by
    rw [show a = 1 - b by linarith]; dsimp [v]; module] at hline

/-- `psi` is strictly convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem strictConvexOn_psi {n : ℕ} : StrictConvexOn ℝ Set.univ (psi (n := n)) :=
  Optimization.strictConvexOn_univ_of_posDef_hessianMat (contDiff_psi.of_le (by norm_num))
    posDef_hessianMat_psi
/-- `psi` is convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_psi {n : ℕ} : ConvexOn ℝ Set.univ (psi (n := n)) := strictConvexOn_psi.convexOn
/-- `varphi` is strictly convex on `etaDomain n`. -/
theorem strictConvexOn_varphi {n : ℕ} : StrictConvexOn ℝ (etaDomain n) (varphi (n := n)) :=
  strictConvexOn_of_posDef_hessianMat (isOpen_etaDomain n) (convex_etaDomain n)
    (contDiffOn_varphi.of_le (by norm_num)) fun _ hη ↦ posDef_hessianMat_varphi hη
/-- `varphi` is convex on `etaDomain n`. -/
theorem convexOn_varphi {n : ℕ} : ConvexOn ℝ (etaDomain n) (varphi (n := n)) :=
  strictConvexOn_varphi.convexOn

private lemma strictConvexOn_lt_of_hasGradientAt {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x y g : EuclideanSpace ℝ (Fin n)}
    (hsc : StrictConvexOn ℝ U f) (hx : x ∈ U) (hy : y ∈ U) (hne : y ≠ x)
    (hg : HasGradientAt f g x) : f x + ⟪g, y - x⟫_ℝ < f y := by
  set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm : m ∈ U := hsc.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmid := hsc.2 hx hy hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hγ : HasDerivAt (fun t : ℝ ↦ (1 - t) • x + t • m) (m - x) 0 := by
    rw [show (fun t : ℝ ↦ (1 - t) • x + t • m) = fun t ↦ x + t • (m - x) from
      funext fun _ ↦ by module]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (m - x)).const_add x
  have hφ : HasDerivAt (fun t : ℝ ↦ f ((1 - t) • x + t • m)) ⟪g, m - x⟫_ℝ 0 := by
    simpa [Function.comp_def, toDual_apply_apply] using
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hg.hasFDerivAt hγ (by simp)
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (f ((1 - (0 + t)) • x + (0 + t) • m) - f ((1 - (0 : ℝ)) • x + (0 : ℝ) • m)) ≤
        f m - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hle := hsc.convexOn.2 hx hm (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [zero_add, sub_zero, one_smul, zero_smul, add_zero, smul_eq_mul] at hle ⊢
    rw [inv_mul_le_iff₀ ht.1]; linarith
  have htan := le_of_tendsto hφ.tendsto_slope_zero_right hslope
  rw [show m - x = (1 / 2 : ℝ) • (y - x) by dsimp [m]; module, real_inner_smul_right] at htan
  simp only [smul_eq_mul] at hmid; linarith

/-- Fenchel–Young equality `φ(η) = ⟪η, ∇φ(η)⟫ - ψ(∇φ(η))` on `etaDomain n`. -/
theorem varphi_eq_inner_sub_psi {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    varphi η = ⟪η, ∇ varphi η⟫_ℝ - psi (∇ varphi η) := by
  rw [varphi_def, gradient_varphi hη, psi_phiE (phiMInv_mem_openSimplex hη),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp only [phiE_apply, phiMInv_castSucc, phiMInv_last]
  have hdiv : ∀ i : Fin n, Real.log (η.ofLp i / etaLast η) * η.ofLp i =
      η.ofLp i * Real.log (η.ofLp i) - η.ofLp i * Real.log (etaLast η) := fun i ↦ by
    rw [Real.log_div (hη.1 i).ne' (etaLast_pos hη).ne']; ring
  simp_rw [hdiv, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [etaLast_def]; ring

/-- Dual coordinate Fenchel–Young equality `φ(φ_m(p)) = ⟪φ_m(p), φ_e(p)⟫ - ψ(φ_e(p))`. -/
theorem varphi_phiM_eq_inner_sub_psi {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ openSimplex n) :
    varphi (phiM p) = ⟪phiM p, phiE p⟫_ℝ - psi (phiE p) := by
  rw [varphi_eq_inner_sub_psi (phiM_mem_etaDomain hp), gradient_varphi_phiM hp]

private lemma inner_sub_psi_lt_varphi_of_ne {n : ℕ} {η ϑ : EuclideanSpace ℝ (Fin n)}
    (hη : η ∈ etaDomain n) (hne : ϑ ≠ ∇ varphi η) : ⟪η, ϑ⟫_ℝ - psi ϑ < varphi η := by
  have h := strictConvexOn_lt_of_hasGradientAt strictConvexOn_psi (mem_univ (∇ varphi η))
    (mem_univ ϑ) hne (hasGradientAt_psi (∇ varphi η))
  rw [← gradient_psi, gradient_psi_gradient_varphi hη, inner_sub_right] at h
  linarith [varphi_eq_inner_sub_psi hη]

/-- Strict Fenchel–Young characterization of `varphi`: `⟪η, ϑ⟫ - ψ(ϑ) = φ(η)` iff `ϑ = ∇φ(η)`. -/
theorem inner_sub_psi_eq_varphi_iff {n : ℕ} {η ϑ : EuclideanSpace ℝ (Fin n)}
    (hη : η ∈ etaDomain n) : ⟪η, ϑ⟫_ℝ - psi ϑ = varphi η ↔ ϑ = ∇ varphi η :=
  ⟨fun heq ↦ by_contra fun hne ↦ (inner_sub_psi_lt_varphi_of_ne hη hne).ne heq,
    fun h ↦ by rw [h, ← varphi_eq_inner_sub_psi hη]⟩

/-- Legendre conjugacy `φ(η) = max_ϑ (⟪η, ϑ⟫ - ψ(ϑ))` for `η ∈ etaDomain n`. -/
theorem varphi_eq_max_legendre {n : ℕ} {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ etaDomain n) :
    IsGreatest (Set.range fun ϑ : EuclideanSpace ℝ (Fin n) ↦ ⟪η, ϑ⟫_ℝ - psi ϑ) (varphi η) := by
  refine ⟨⟨∇ varphi η, (varphi_eq_inner_sub_psi hη).symm⟩, ?_⟩; rintro _ ⟨ϑ, rfl⟩
  by_cases h : ϑ = ∇ varphi η
  · exact ((inner_sub_psi_eq_varphi_iff hη).mpr h).le
  · exact (inner_sub_psi_lt_varphi_of_ne hη h).le

private lemma inner_sub_varphi_lt_psi_of_ne {n : ℕ} {η θ : EuclideanSpace ℝ (Fin n)}
    (hη : η ∈ etaDomain n) (hne : η ≠ ∇ psi θ) : ⟪η, θ⟫_ℝ - varphi η < psi θ := by
  have hη₀ := gradient_psi_mem_etaDomain θ
  have h := strictConvexOn_lt_of_hasGradientAt strictConvexOn_varphi hη₀ hη hne
    (hasGradientAt_varphi hη₀)
  rw [← gradient_varphi hη₀, gradient_varphi_gradient_psi, inner_sub_right,
    real_inner_comm η θ, real_inner_comm (∇ psi θ) θ] at h
  have h0 := varphi_eq_inner_sub_psi hη₀; rw [gradient_varphi_gradient_psi] at h0; linarith

/-- Strict Fenchel–Young characterization of `psi`: `⟪η, θ⟫ - φ(η) = ψ(θ)` iff `η = ∇ψ(θ)`. -/
theorem inner_sub_varphi_eq_psi_iff {n : ℕ} {η θ : EuclideanSpace ℝ (Fin n)}
    (hη : η ∈ etaDomain n) : ⟪η, θ⟫_ℝ - varphi η = psi θ ↔ η = ∇ psi θ := by
  have hpsi_val : ⟪∇ psi θ, θ⟫_ℝ - varphi (∇ psi θ) = psi θ := by
    have h := varphi_eq_inner_sub_psi (gradient_psi_mem_etaDomain θ)
    rw [gradient_varphi_gradient_psi] at h; linarith
  exact ⟨fun heq ↦ by_contra fun hne ↦ (inner_sub_varphi_lt_psi_of_ne hη hne).ne heq,
    fun h ↦ by rw [h, hpsi_val]⟩

/-- Dual Legendre conjugacy `ψ(θ) = max_{η ∈ etaDomain n} (⟪η, θ⟫ - φ(η))`. -/
theorem psi_eq_max_legendre {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun η : EuclideanSpace ℝ (Fin n) ↦ ⟪η, θ⟫_ℝ - varphi η) '' etaDomain n)
      (psi θ) := by
  have hη₀ := gradient_psi_mem_etaDomain θ
  refine ⟨⟨∇ psi θ, hη₀, (inner_sub_varphi_eq_psi_iff hη₀).mpr rfl⟩, ?_⟩; rintro _ ⟨η, hη, rfl⟩
  by_cases h : η = ∇ psi θ
  · exact ((inner_sub_varphi_eq_psi_iff hη).mpr h).le
  · exact (inner_sub_varphi_lt_psi_of_ne hη h).le

end Papers.arxiv_2504_19259
