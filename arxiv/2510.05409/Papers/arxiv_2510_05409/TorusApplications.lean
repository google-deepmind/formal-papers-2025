module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05409.DirectionalPoincare
public import Papers.arxiv_2510_05409.GreenfieldWallach
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.DiophantineApproximation.Exponent
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
import PaperLib.NumberTheory.DiophantineApproximation.Metric.LinearForm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic

/-!
# Directional Poincaré Inequality on the $n$-Torus $\mathbb{T}^n$

This module formalizes the unitary dual skeleton and Corollaries 3.9–3.10 of Section 3.1.1 of
Dattori da Silva and Pedroso Kowacs (`arXiv:2510.05409v1`) (Corollaries 3.11–3.12
are formalized in `TorusTwoApplications`):

1. **Unitary dual skeleton and global symbols on `\mathbb{T}^n`**:
   `torusIrrepModel` constructs the one-dimensional irreducible unitary representations indexed by
   `\xi \in \mathbb{Z}^n` on `\mathbb{T}^n = (\mathrm{AddCircle}(2\pi))^n` from
   `TauCeti.fourierIrrepModel`, `torusLaplacianEig` defines `\nu_\xi = \sum_{j=1}^n \xi_j^2`,
   and `torusVectorFieldSymbol` / `torusRealVectorFieldSymbol` define
   `\sigma_Y(\xi) = (i \langle \xi, \alpha \rangle)` for
   `Y = \langle \nabla_{\mathbb{T}^n}, \alpha \rangle`.
2. **Diophantine directions on `\mathbb{T}^n` (Corollary 3.9)**:
   `coro_irrational_iff`, `coro_irrational_empty_of_lt`, `coro_irrational_nonempty_self`,
   `coro_irrational_nonempty`, `coro_irrational_nonempty_iff`,
   `coro_irrational_uncountable_of_nonempty`, and `coro_irrational_mono` characterize the set
   `\mathcal{B}_\delta \subset \mathbb{R}^n` of directions admitting a directional Poincaré
   inequality on mean-zero `H^1(\mathbb{T}^n)` functions, proving emptiness for `\delta < n` via
   `TauCeti.dirichlet_linearForm_infinite`, nonemptiness for all `\delta \ge n` (`n \ge 2`) via
   Perron's algebraic-integer construction (`(1, 2^{1/n}, \dots, 2^{(n-1)/n})`) and the metric
   Khintchine--Groshev theorem, uncountability, and monotonicity in `\delta`.
3. **`\mathbb{Q}`-collinear directions (Corollary 3.10)**:
   `coro_rational_iff`, `coro_rational_uncountable`, and `coro_rational_measure_zero` characterize
   the `\delta = 1` directions as the `\mathbb{Q}`-collinear vectors `\alpha = c q`
   (`c \in \mathbb{R}`, `q \in \mathbb{Q}^n`), proving uncountability and Lebesgue nullity.

## Main declarations

* `Papers.arxiv_2510_05409.torusIrrepModel`, `Papers.arxiv_2510_05409.torusLaplacianEig`,
  `Papers.arxiv_2510_05409.torusVectorFieldSymbol`
* `Papers.arxiv_2510_05409.diophantineDirectionSet`,
  `Papers.arxiv_2510_05409.coro_irrational_iff`,
  `Papers.arxiv_2510_05409.coro_irrational_empty_of_lt`,
  `Papers.arxiv_2510_05409.coro_irrational_nonempty_of_gt`,
  `Papers.arxiv_2510_05409.coro_irrational_uncountable_of_nonempty`,
  `Papers.arxiv_2510_05409.coro_irrational_mono`
* `Papers.arxiv_2510_05409.rationalDirectionSet`,
  `Papers.arxiv_2510_05409.coro_rational_iff`,
  `Papers.arxiv_2510_05409.coro_rational_uncountable`,
  `Papers.arxiv_2510_05409.coro_rational_measure_zero`

## Source correspondence

* `main.tex`:
  * Corollary 3.9: `coro_irrational_iff`,
    `coro_irrational_empty_of_lt`, `coro_irrational_nonempty_of_gt`,
    `coro_irrational_nonempty_two`, `coro_irrational_uncountable_of_nonempty`,
    `coro_irrational_mono`.
  * Corollary 3.10: `coro_rational_iff`, `coro_rational_uncountable`,
    `coro_rational_measure_zero`.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped InnerProductSpace BigOperators ENNReal

namespace Papers.arxiv_2510_05409

/-! ### 1. Unitary dual skeleton and global symbols on $\mathbb{T}^n$ -/

section TorusCarrier

/-- Standard one-dimensional circle group
`\mathbb{T}^1 = \mathrm{Multiplicative}(\mathrm{AddCircle}(2\pi))`. -/
abbrev CircleGroup : Type := Multiplicative (AddCircle (2 * Real.pi))

/-- Standard `n`-dimensional torus `\mathbb{T}^n = (\mathrm{AddCircle}(2\pi))^n`. -/
abbrev TorusGroup (n : ℕ) : Type := Fin n → CircleGroup

/-- Product linear character `x \mapsto \prod_{j=1}^n e^{i \xi_j x_j}` on `\mathbb{T}^n`. -/
noncomputable def torusLinearChar {n : ℕ} (ξ : Fin n → ℤ) : TorusGroup n →* ℂˣ where
  toFun x := ∏ j : Fin n, TauCeti.fourierChar (2 * Real.pi) (ξ j) (x j)
  map_one' := by simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => map_mul _ _ _

/-- One-dimensional continuous representation `\xi \in \mathbb{Z}^n` on `\mathbb{T}^n`
carried by `ℂ`. -/
noncomputable def torusRep {n : ℕ} (ξ : Fin n → ℤ) :
    ContRepresentation ℂ (TorusGroup n) ℂ :=
  .ofMonoidHom
    { toFun := fun x => (torusLinearChar ξ x : ℂ) • (1 : ℂ →L[ℂ] ℂ)
      map_one' := ContinuousLinearMap.ext fun z => by simp
      map_mul' := fun x y => ContinuousLinearMap.ext fun z => by simp [mul_assoc, mul_left_comm] }

theorem torusRep_apply {n : ℕ} (ξ : Fin n → ℤ) (x : TorusGroup n) (z : ℂ) :
    torusRep ξ x z = (torusLinearChar ξ x : ℂ) * z := (rfl)

theorem toRepresentation_torusRep {n : ℕ} (ξ : Fin n → ℤ) :
    (torusRep ξ).toRepresentation = Representation.ofLinearCharacter (torusLinearChar ξ) :=
  MonoidHom.ext fun x => LinearMap.ext fun z => by
    rw [Representation.ofLinearCharacter_apply]
    exact torusRep_apply ξ x z

private lemma coe_prod_units {ι : Type*} (s : Finset ι) (f : ι → ℂˣ) :
    ((∏ j ∈ s, f j : ℂˣ) : ℂ) = ∏ j ∈ s, (f j : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

theorem continuous_torusRep {n : ℕ} (ξ : Fin n → ℤ) : Continuous (torusRep ξ) := by
  have hchar : Continuous fun x : TorusGroup n => (torusLinearChar ξ x : ℂ) := by
    have heq : (fun x : TorusGroup n => (torusLinearChar ξ x : ℂ)) =
        fun x => ∏ j ∈ Finset.univ, (TauCeti.fourierChar (2 * Real.pi) (ξ j) (x j) : ℂ) := by
      ext x
      exact coe_prod_units Finset.univ _
    rw [heq]
    have hprod_cont : ∀ s : Finset (Fin n),
        Continuous fun x : TorusGroup n =>
          ∏ j ∈ s, (TauCeti.fourierChar (2 * Real.pi) (ξ j) (x j) : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact ((TauCeti.continuous_coe_fourierChar (2 * Real.pi) (ξ a)).comp
          (continuous_apply a)).mul ih
    exact hprod_cont Finset.univ
  exact Continuous.congr
    (f := fun x : TorusGroup n => (torusLinearChar ξ x : ℂ) • (1 : ℂ →L[ℂ] ℂ))
    (hchar.smul continuous_const)
    fun x => ContinuousLinearMap.ext fun z => by simp [torusRep_apply, mul_comm]

theorem isUnitary_torusRep {n : ℕ} (ξ : Fin n → ℤ) :
    ContRepresentation.IsUnitary (torusRep ξ) := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro x z
  rw [torusRep_apply, norm_mul]
  have hnorm1 : ‖(torusLinearChar ξ x : ℂ)‖ = 1 := by
    have heq : (torusLinearChar ξ x : ℂ) =
        ∏ j ∈ Finset.univ, (TauCeti.fourierChar (2 * Real.pi) (ξ j) (x j) : ℂ) :=
      coe_prod_units Finset.univ _
    rw [heq, norm_prod]
    exact Finset.prod_eq_one fun j _ => by
      rw [TauCeti.coe_fourierChar, fourier_apply, Circle.norm_coe]
  rw [hnorm1, one_mul]

theorem isIrreducible_torusRep {n : ℕ} (ξ : Fin n → ℤ) :
    Representation.IsIrreducible (torusRep ξ).toRepresentation := by
  rw [toRepresentation_torusRep]
  infer_instance

/-- One-dimensional irreducible unitary representation `\xi \in \mathbb{Z}^n` on `\mathbb{T}^n`. -/
@[expose] noncomputable def torusIrrepModel (n : ℕ) (ξ : Fin n → ℤ) :
    TauCeti.IrrepModel ℂ (TorusGroup n) where
  dim := 1
  rep := ContinuousLinearEquiv.congr
    TauCeti.IrrepModel.oneDimensionalEquiv.toContinuousLinearEquiv (torusRep ξ)
  continuous_rep := ContinuousLinearEquiv.continuous_congr _ (continuous_torusRep ξ)
  isUnitary := (isUnitary_torusRep ξ).congr TauCeti.IrrepModel.oneDimensionalEquiv
  isIrreducible := ContinuousLinearEquiv.isIrreducible_congr _ (isIrreducible_torusRep ξ)

@[simp]
theorem torusIrrepModel_dim (n : ℕ) (ξ : Fin n → ℤ) : (torusIrrepModel n ξ).dim = 1 := (rfl)

/-- Laplace--Beltrami eigenvalue `\nu_\xi = \sum_{j=1}^n \xi_j^2` on `\mathbb{T}^n`. -/
def torusLaplacianEig {n : ℕ} (ξ : Fin n → ℤ) : ℝ :=
  ∑ j : Fin n, (ξ j : ℝ) ^ 2

/-- Definitional unfolding of `torusLaplacianEig`. -/
theorem torusLaplacianEig_def {n : ℕ} (ξ : Fin n → ℤ) :
    torusLaplacianEig ξ = ∑ j : Fin n, (ξ j : ℝ) ^ 2 := (rfl)

@[simp]
theorem torusLaplacianEig_zero (n : ℕ) : torusLaplacianEig (0 : Fin n → ℤ) = 0 := by
  simp [torusLaplacianEig]

theorem torusLaplacianEig_nonneg {n : ℕ} (ξ : Fin n → ℤ) : 0 ≤ torusLaplacianEig ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem torusLaplacianEig_eq_zero_iff {n : ℕ} (ξ : Fin n → ℤ) :
    torusLaplacianEig ξ = 0 ↔ ξ = 0 := by
  rw [torusLaplacianEig, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h
    ext j
    have hj := h j (Finset.mem_univ j)
    exact Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro h j _
    simp [h]

theorem one_le_torusLaplacianEig_of_ne_zero {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    (1 : ℝ) ≤ torusLaplacianEig ξ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hξ
  have hj1 : (1 : ℤ) ≤ (ξ j) ^ 2 := by
    have : 1 ≤ |ξ j| := Int.one_le_abs hj
    nlinarith [abs_nonneg (ξ j), sq_abs (ξ j)]
  have hj1' : (1 : ℝ) ≤ (ξ j : ℝ) ^ 2 := by exact_mod_cast hj1
  exact hj1'.trans (Finset.single_le_sum (fun k _ => sq_nonneg (ξ k : ℝ)) (Finset.mem_univ j))

/-- Euclidean norm `|\xi| = \sqrt{\sum_{j=1}^n \xi_j^2}` of a frequency `\xi \in \mathbb{Z}^n`. -/
noncomputable def torusFreqNorm {n : ℕ} (ξ : Fin n → ℤ) : ℝ :=
  Real.sqrt (torusLaplacianEig ξ)

/-- Definitional unfolding of `torusFreqNorm`. -/
theorem torusFreqNorm_def {n : ℕ} (ξ : Fin n → ℤ) :
    torusFreqNorm ξ = Real.sqrt (torusLaplacianEig ξ) := (rfl)

theorem torusFreqNorm_pos_of_ne_zero {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    0 < torusFreqNorm ξ :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_torusLaplacianEig_of_ne_zero hξ))

theorem torusFreqNorm_le_laplacianWeight {n : ℕ} (ξ : Fin n → ℤ) :
    torusFreqNorm ξ ≤ laplacianWeight (torusLaplacianEig ξ) := by
  rw [torusFreqNorm_def, laplacianWeight_def]
  exact Real.sqrt_le_sqrt (by linarith [torusLaplacianEig_nonneg ξ])

theorem laplacianWeight_le_sqrt_two_mul_torusFreqNorm {n : ℕ} {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    laplacianWeight (torusLaplacianEig ξ) ≤ Real.sqrt 2 * torusFreqNorm ξ := by
  rw [laplacianWeight_def, torusFreqNorm, ← Real.sqrt_mul zero_le_two]
  exact Real.sqrt_le_sqrt (by linarith [one_le_torusLaplacianEig_of_ne_zero hξ])

section TorusLieGroup

open scoped ContDiff Manifold

/-- Canonical homeomorphism between `CircleGroup` and `AddCircle (2 * π)`. -/
def circleGroupHomeo : CircleGroup ≃ₜ AddCircle (2 * Real.pi) where
  toEquiv := Multiplicative.toAdd
  continuous_toFun := continuous_toAdd
  continuous_invFun := continuous_ofAdd

theorem instFactTwoPi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] instFactTwoPi

/-- Smooth charted-space structure on `CircleGroup = Multiplicative (AddCircle (2 * π))`
pulled back from `AddCircle (2 * π)`. -/
@[instance_reducible]
noncomputable def circleGroupChartedSpace : ChartedSpace ℝ CircleGroup :=
  circleGroupHomeo.pullbackChartedSpace

/-- Smooth manifold structure on `CircleGroup`. -/
theorem circleGroupIsManifold :
    let _ := circleGroupChartedSpace
    IsManifold 𝓘(ℝ) ∞ CircleGroup :=
  circleGroupHomeo.pullback_isManifold 𝓘(ℝ) ∞

/-- Smooth Lie group structure on `CircleGroup`. -/
theorem circleGroupLieGroup :
    let _ := circleGroupChartedSpace
    LieGroup 𝓘(ℝ) ∞ CircleGroup := by
  let _ := circleGroupChartedSpace; let _ := circleGroupIsManifold
  let e : CircleGroup ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (2 * Real.pi) :=
    circleGroupHomeo.pullbackDiffeomorph 𝓘(ℝ) ∞
  have hm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun p : CircleGroup × CircleGroup => p.1 * p.2 := by
    rw [show (fun p : CircleGroup × CircleGroup => p.1 * p.2) = fun p => e.symm (e p.1 + e p.2) from
      funext fun p => by simp [e]; rfl]
    exact e.symm.contMDiff.comp
      ((e.contMDiff.comp contMDiff_fst).add (e.contMDiff.comp contMDiff_snd))
  have hi : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun x : CircleGroup => x⁻¹ := by
    rw [show (fun x : CircleGroup => x⁻¹) = fun x => e.symm (-e x) from
      funext fun x => by simp [e]; rfl]
    exact e.symm.contMDiff.comp e.contMDiff.neg
  exact { contMDiff_mul := hm, contMDiff_inv := hi }

attribute [local instance] circleGroupChartedSpace circleGroupIsManifold circleGroupLieGroup

/-- Product charted-space structure on `TorusGroup n = Fin n → CircleGroup`. -/
@[instance_reducible]
noncomputable def torusChartedSpace (n : ℕ) : ChartedSpace (Fin n → ℝ) (TorusGroup n) :=
  piChartedSpace (fun _ => ℝ) (fun _ => CircleGroup)

/-- Smooth manifold structure on `TorusGroup n` over `𝓘(ℝ, Fin n → ℝ)`. -/
theorem torusIsManifold (n : ℕ) :
    let _ := torusChartedSpace n
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (TorusGroup n) := by
  let _ := torusChartedSpace n
  have hfw : ∀ k : Fin n → OpenPartialHomeomorph ℝ ℝ, (∀ i, k i ∈ contDiffGroupoid ∞ 𝓘(ℝ)) →
      ContDiffOn ℝ ∞ (OpenPartialHomeomorph.pi k) (OpenPartialHomeomorph.pi k).source := by
    intro k hk x hx
    refine (contDiffWithinAt_pi.mpr fun i => ?_).congr (fun _ _ => rfl) rfl
    exact (by simpa using (hk i).1 (x i) (by simpa using hx i (Set.mem_univ i)) :
        ContDiffWithinAt ℝ ∞ (k i) (k i).source (x i)).comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.contDiffWithinAt
      fun y hy => hy i (Set.mem_univ i)
  refine { compatible := fun {e e'} he he' => ?_ }
  rcases he with ⟨f, hf, rfl⟩; rcases he' with ⟨f', hf', rfl⟩
  rw [OpenPartialHomeomorph.pi_symm, OpenPartialHomeomorph.pi_trans]
  have hg := fun i => (contDiffGroupoid ∞ 𝓘(ℝ)).compatible (hf i trivial) (hf' i trivial)
  refine ⟨fun x hx => by simpa using (hfw _ hg) x (by simpa using hx), fun x hx => ?_⟩
  rw [OpenPartialHomeomorph.pi_symm]
  simpa using (hfw _ fun i => (contDiffGroupoid ∞ 𝓘(ℝ)).symm (hg i)) x (by simpa using hx)

/-- Smooth Lie group structure on `TorusGroup n` over `𝓘(ℝ, Fin n → ℝ)`. -/
theorem torusLieGroup (n : ℕ) :
    let _ := torusChartedSpace n
    LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (TorusGroup n) := by
  let _ := torusChartedSpace n; let _ := torusIsManifold n
  let I₁ := ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ); let I₂ := 𝓘(ℝ, Fin n → ℝ)
  have hPiMan : IsManifold I₁ ∞ (TorusGroup n) := TauCeti.instIsManifoldPi
  have mkId : ∀ (Ia Ib : ModelWithCorners ℝ (Fin n → ℝ) (Fin n → ℝ)),
      (∀ x z, extChartAt Ia x z = chartAt (Fin n → ℝ) x z) →
      (∀ x z, extChartAt Ib x z = chartAt (Fin n → ℝ) x z) →
      (∀ x y, (extChartAt Ib x).symm y = (chartAt (Fin n → ℝ) x).symm y) →
      ContMDiff Ib Ia ∞ (id : TorusGroup n → TorusGroup n) := fun Ia Ib ha hb hsb x => by
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_⟩
    · have ht : (chartAt (Fin n → ℝ) x).target ∈ nhds (extChartAt Ib x x) := by
        rw [hb]; exact (chartAt (Fin n → ℝ) x).open_target.mem_nhds (mem_chart_target _ x)
      filter_upwards [nhdsWithin_le_nhds ht] with y hy
      dsimp only [Function.comp_def, id_eq]; rw [hsb, ha, (chartAt (Fin n → ℝ) x).right_inv hy]
    · dsimp only [Function.comp_def, id_eq]
      rw [hsb, ha, hb, (chartAt (Fin n → ℝ) x).right_inv (mem_chart_target _ x)]
  have hid_to : ContMDiff I₂ I₁ ∞ (id : TorusGroup n → TorusGroup n) :=
    mkId I₁ I₂ (fun _ _ => funext fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hid_from : ContMDiff I₁ I₂ ∞ (id : TorusGroup n → TorusGroup n) :=
    mkId I₂ I₁ (fun _ _ => rfl) (fun _ _ => funext fun _ => rfl)
      (fun x _ => congrArg (chartAt (Fin n → ℝ) x).symm (funext fun _ => rfl))
  have hm_pi : ContMDiff (I₁.prod I₁) I₁ ∞ fun p : TorusGroup n × TorusGroup n => p.1 * p.2 := by
    rw [contMDiff_pi_iff]
    exact fun i => ((contMDiff_apply (Ii := fun _ : Fin n => 𝓘(ℝ)) (i := i)).comp contMDiff_fst).mul
      ((contMDiff_apply (Ii := fun _ : Fin n => 𝓘(ℝ)) (i := i)).comp contMDiff_snd)
  have hi_pi : ContMDiff I₁ I₁ ∞ fun x : TorusGroup n => x⁻¹ := by
    rw [contMDiff_pi_iff]
    exact fun i => (contMDiff_apply (Ii := fun _ : Fin n => 𝓘(ℝ)) (i := i)).inv
  exact
    { contMDiff_mul := hid_from.comp (hm_pi.comp
        ((hid_to.comp contMDiff_fst).prodMk (hid_to.comp contMDiff_snd)))
      contMDiff_inv := hid_from.comp (hi_pi.comp hid_to) }

attribute [local instance] torusChartedSpace torusIsManifold torusLieGroup

/-- Infinitesimal generator `\partial_t` on `CircleGroup = \mathbb{T}^1`. -/
noncomputable def circleGroupPartialDeriv : LeftInvariantDerivation 𝓘(ℝ) CircleGroup :=
  (oneParameterSubgroupEquiv (I := 𝓘(ℝ)) (G := CircleGroup)).symm
    { toFun := fun t => Multiplicative.ofAdd (t.toAdd : AddCircle (2 * Real.pi))
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun :=
        continuous_ofAdd.comp ((AddCircle.continuous_mk' _).comp continuous_toAdd) }

theorem lieExp_smul_circleGroupPartialDeriv (t : ℝ) :
    lieExp (I := 𝓘(ℝ)) (t • circleGroupPartialDeriv) =
      Multiplicative.ofAdd (t : AddCircle (2 * Real.pi)) := by
  rw [← oneParameterSubgroup_apply, circleGroupPartialDeriv, ← oneParameterSubgroupEquiv_apply,
    Equiv.apply_symm_apply]
  rfl

/-- Coordinate left-invariant derivation `\partial / \partial x_j` on `\mathbb{T}^n`. -/
noncomputable def torusPartialDeriv (n : ℕ) (j : Fin n) :
    LeftInvariantDerivation 𝓘(ℝ, Fin n → ℝ) (TorusGroup n) :=
  (oneParameterSubgroupEquiv (I := 𝓘(ℝ, Fin n → ℝ)) (G := TorusGroup n)).symm
    { toFun := fun t i =>
        if i = j then Multiplicative.ofAdd (t.toAdd : AddCircle (2 * Real.pi)) else 1
      map_one' := funext fun i => by split_ifs <;> rfl
      map_mul' := fun s t => funext fun i => by by_cases hi : i = j <;> simp [hi, ofAdd_add]
      continuous_toFun := continuous_pi fun i => by
        by_cases hi : i = j
        · simp only [hi, ↓reduceIte]
          exact continuous_ofAdd.comp ((AddCircle.continuous_mk' _).comp continuous_toAdd)
        · simp only [hi, ↓reduceIte]; exact continuous_const }

/-- Real directional left-invariant vector field `Y = \sum_{j=1}^n \alpha_j \partial_{x_j}`
on `\mathbb{T}^n`. -/
noncomputable def torusLieVectorField {n : ℕ} (α : Fin n → ℝ) :
    LeftInvariantDerivation 𝓘(ℝ, Fin n → ℝ) (TorusGroup n) :=
  ∑ j : Fin n, α j • torusPartialDeriv n j

theorem lieExp_smul_torusLieVectorField {n : ℕ} (α : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    lieExp (I := 𝓘(ℝ, Fin n → ℝ)) (t • torusLieVectorField α) i =
      Multiplicative.ofAdd ((t * α i : ℝ) : AddCircle (2 * Real.pi)) := by
  have hsum : t • torusLieVectorField α = ∑ j : Fin n, (t * α j) • torusPartialDeriv n j := by
    rw [torusLieVectorField, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul t (α j) (torusPartialDeriv n j)
  have hprod : ∀ s : Finset (Fin n),
      lieExp (I := 𝓘(ℝ, Fin n → ℝ)) (∑ j ∈ s, (t * α j) • torusPartialDeriv n j) =
        ∏ j ∈ s, lieExp (I := 𝓘(ℝ, Fin n → ℝ)) ((t * α j) • torusPartialDeriv n j) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp [lieExp_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, TauCeti.lieExp_add, ih]
  rw [hsum, hprod Finset.univ, Finset.prod_apply]
  have hcoord : ∀ j : Fin n,
      lieExp (I := 𝓘(ℝ, Fin n → ℝ)) ((t * α j) • torusPartialDeriv n j) i =
        if i = j then Multiplicative.ofAdd ((t * α j : ℝ) : AddCircle (2 * Real.pi)) else 1 := by
    intro j
    rw [← oneParameterSubgroup_apply, torusPartialDeriv, ← oneParameterSubgroupEquiv_apply,
      Equiv.apply_symm_apply]
    rfl
  simp_rw [hcoord]
  rw [Finset.prod_eq_single i (fun j _ hj => ite_eq_right_iff.mpr fun h => absurd h.symm hj)
    (fun hi => absurd (Finset.mem_univ i) hi)]
  simp only [↓reduceIte]

theorem lieVectorFieldSymbol_torusLieVectorField {n : ℕ} (α : Fin n → ℝ) (ξ : Fin n → ℤ) :
    lieVectorFieldSymbol (E := Fin n → ℝ) (torusIrrepModel n) (torusLieVectorField α) ξ =
      Matrix.of fun _ _ => Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ) := by
  let z : ℂ := Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ)
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hinf : ∀ v : EuclideanSpace ℂ (Fin (torusIrrepModel n ξ).dim),
      infinitesimalRep (torusIrrepModel n ξ).rep (torusLieVectorField α) v = z • v := by
    intro v
    have hcurve : (fun t : ℝ =>
        (torusIrrepModel n ξ).rep
          (lieExp (I := 𝓘(ℝ, Fin n → ℝ)) (t • torusLieVectorField α)) v) =
        fun t : ℝ => Complex.exp ((t : ℂ) * z) • v := by
      funext t
      have hrep : (torusIrrepModel n ξ).rep
          (lieExp (I := 𝓘(ℝ, Fin n → ℝ)) (t • torusLieVectorField α)) v =
          (torusLinearChar ξ (lieExp (I := 𝓘(ℝ, Fin n → ℝ))
            (t • torusLieVectorField α)) : ℂ) • v := by
        let g := lieExp (I := 𝓘(ℝ, Fin n → ℝ)) (t • torusLieVectorField α)
        let v1 : EuclideanSpace ℂ (Fin 1) := v
        have h1 : ContinuousLinearEquiv.congr
            TauCeti.IrrepModel.oneDimensionalEquiv.toContinuousLinearEquiv
            (torusRep ξ) g v1 = (torusLinearChar ξ g : ℂ) • v1 := by
          rw [ContinuousLinearEquiv.congr_apply, torusRep_apply, ← smul_eq_mul, map_smul,
            ContinuousLinearEquiv.apply_symm_apply]
        exact h1
      rw [hrep]; congr 1
      rw [torusLinearChar, MonoidHom.coe_mk, OneHom.coe_mk, coe_prod_units]
      have hprod_exp : (∏ j : Fin n, (TauCeti.fourierChar (2 * Real.pi) (ξ j)
          (lieExp (I := 𝓘(ℝ, Fin n → ℝ)) (t • torusLieVectorField α) j) : ℂ)) =
          ∏ j : Fin n, Complex.exp ((t : ℂ) * (Complex.I * (α j : ℂ) * (ξ j : ℂ))) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [TauCeti.coe_fourierChar, lieExp_smul_torusLieVectorField, toAdd_ofAdd,
          fourier_coe_apply]
        congr 1; push_cast; field_simp [hpi]
      rw [hprod_exp, ← Complex.exp_sum]
      congr 1; simp only [z, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    have hd1 := hasDerivAt_comp_lieExp_smul_apply (E := Fin n → ℝ)
      (torusIrrepModel n ξ).rep (torusIrrepModel n ξ).continuous_rep (torusLieVectorField α) v
    rw [hcurve] at hd1
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const z
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z)) z 0 := by
      simpa [zero_mul, Complex.exp_zero, mul_one] using hlin.cexp
    exact hd1.unique (by convert hexp.smul_const v)
  have hlin : (infinitesimalRep (torusIrrepModel n ξ).rep (torusLieVectorField α)).toLinearMap =
      z • LinearMap.id := LinearMap.ext hinf
  rw [lieVectorFieldSymbol_def, hlin, map_smul, LinearMap.toMatrix_id]
  ext r c
  have hrc : r = c := Fin.ext (by
    have h1 : (r : ℕ) < 1 := r.isLt; have h2 : (c : ℕ) < 1 := c.isLt; omega)
  subst hrc; rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply]

/-- Global matrix symbol
`\sigma_Y(\xi) = (i \langle \xi, \alpha \rangle) \in \mathbb{C}^{1 \times 1}` of the directional
derivative `Y = \langle \nabla_{\mathbb{T}^n}, \alpha \rangle` on `\mathbb{T}^n`, defined
directly via the infinitesimal symbol `lieVectorFieldSymbol` of `torusLieVectorField α`. -/
noncomputable def torusVectorFieldSymbol {n : ℕ} (α : Fin n → ℝ) (ξ : Fin n → ℤ) :
    Matrix (Fin (torusIrrepModel n ξ).dim) (Fin (torusIrrepModel n ξ).dim) ℂ :=
  lieVectorFieldSymbol (E := Fin n → ℝ) (torusIrrepModel n) (torusLieVectorField α) ξ

/-- Closed-form unfolding of `torusVectorFieldSymbol`. -/
theorem torusVectorFieldSymbol_def {n : ℕ} (α : Fin n → ℝ) (ξ : Fin n → ℤ) :
    torusVectorFieldSymbol α ξ =
      Matrix.of fun _ _ => Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ) :=
  lieVectorFieldSymbol_torusLieVectorField α ξ

end TorusLieGroup

/-- Bundled `FourierMultiplierSymbol` of order `1` for the directional derivative
`Y = \langle \nabla_{\mathbb{T}^n}, \alpha \rangle` on `\mathbb{T}^n`. -/
@[expose] noncomputable def torusVectorFieldMultiplier {n : ℕ} (α : Fin n → ℝ) :
    FourierMultiplierSymbol (torusIrrepModel n) torusLaplacianEig 1 where
  symbol := torusVectorFieldSymbol α
  bound := by
    let B : ℝ := 1 + ∑ j : Fin n, |α j|
    have hB : 0 < B := by
      dsimp [B]
      linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (α j))]
    refine ⟨B, hB, fun ξ => ?_⟩
    rw [ContinuousLinearMap.opNorm_le_iff
      (mul_nonneg hB.le (Real.rpow_nonneg (laplacianWeight_pos (torusLaplacianEig_nonneg ξ)).le _))]
    intro v
    have hTv : (Matrix.toEuclideanLin (torusVectorFieldSymbol α ξ)).toContinuousLinearMap v =
        (Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ)) • v := by
      ext i
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, torusVectorFieldSymbol_def,
        Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => ?_
      exfalso
      apply hk
      ext
      have hk1 : (k : ℕ) < 1 := by simpa [torusIrrepModel_dim] using k.isLt
      have hi1 : (i : ℕ) < 1 := by simpa [torusIrrepModel_dim] using i.isLt
      omega
    have hnorm : ‖(Matrix.toEuclideanLin (torusVectorFieldSymbol α ξ)).toContinuousLinearMap v‖ =
        |∑ j : Fin n, α j * (ξ j : ℝ)| * ‖v‖ := by
      rw [hTv, norm_smul, norm_mul, Complex.norm_I, one_mul]
      have hcast : (∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ)) =
          ((∑ j : Fin n, α j * (ξ j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hsum_le : |∑ j : Fin n, α j * (ξ j : ℝ)| ≤ B * laplacianWeight (torusLaplacianEig ξ) := by
      have hw1 : 1 ≤ laplacianWeight (torusLaplacianEig ξ) :=
        one_le_laplacianWeight (torusLaplacianEig_nonneg ξ)
      have h1 : |∑ j : Fin n, α j * (ξ j : ℝ)| ≤ (∑ j : Fin n, |α j|) *
          laplacianWeight (torusLaplacianEig ξ) := by
        calc |∑ j : Fin n, α j * (ξ j : ℝ)|
            ≤ ∑ j : Fin n, |α j * (ξ j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |α j| * |(ξ j : ℝ)| := by simp [abs_mul]
          _ ≤ ∑ j : Fin n, |α j| * laplacianWeight (torusLaplacianEig ξ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hle : |(ξ j : ℝ)| ≤ laplacianWeight (torusLaplacianEig ξ) := by
                have hsq : (ξ j : ℝ) ^ 2 ≤ torusLaplacianEig ξ :=
                  Finset.single_le_sum (fun k _ => sq_nonneg (ξ k : ℝ)) (Finset.mem_univ j)
                have hfreq : |(ξ j : ℝ)| ≤ torusFreqNorm ξ := by
                  rw [← Real.sqrt_sq_eq_abs, torusFreqNorm]
                  exact Real.sqrt_le_sqrt hsq
                exact hfreq.trans (torusFreqNorm_le_laplacianWeight ξ)
              exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = (∑ j : Fin n, |α j|) * laplacianWeight (torusLaplacianEig ξ) :=
              (Finset.sum_mul _ _ _).symm
      dsimp [B]
      nlinarith
    calc |∑ j : Fin n, α j * (ξ j : ℝ)| * ‖v‖
        ≤ (B * laplacianWeight (torusLaplacianEig ξ)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
      _ = B * laplacianWeight (torusLaplacianEig ξ) ^ (1 : ℝ) * ‖v‖ := by
          rw [Real.rpow_one]

@[simp]
theorem torusVectorFieldMultiplier_symbol {n : ℕ} (α : Fin n → ℝ) (ξ : Fin n → ℤ) :
    (torusVectorFieldMultiplier α).symbol ξ = torusVectorFieldSymbol α ξ := (rfl)

theorem torusVectorFieldSymbol_eq_zero_iff {n : ℕ} (α : Fin n → ℝ) (ξ : Fin n → ℤ) :
    torusVectorFieldSymbol α ξ = 0 ↔ ∑ j : Fin n, α j * (ξ j : ℝ) = 0 := by
  let z0 : Fin (torusIrrepModel n ξ).dim := ⟨0, by simp⟩
  constructor
  · intro h
    have h00 := congrFun (congrFun h z0) z0
    simp only [torusVectorFieldSymbol_def, Matrix.of_apply, Matrix.zero_apply, mul_eq_zero,
      Complex.I_ne_zero, false_or] at h00
    exact_mod_cast h00
  · intro h
    ext r c
    have hr : r = z0 := Fin.ext (Nat.lt_one_iff.mp (torusIrrepModel_dim n ξ ▸ r.isLt))
    have hc : c = z0 := Fin.ext (Nat.lt_one_iff.mp (torusIrrepModel_dim n ξ ▸ c.isLt))
    subst hr; subst hc
    have hsum0 : ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ) = 0 := by exact_mod_cast h
    simp only [torusVectorFieldSymbol_def, Matrix.of_apply, Matrix.zero_apply, hsum0, mul_zero]

/-- Real left-invariant vector field symbol on `\mathbb{T}^n` with trivial character `0`. -/
noncomputable def torusRealVectorFieldSymbol {n : ℕ} (α : Fin n → ℝ) :
    RealVectorFieldSymbol (torusIrrepModel n) torusLaplacianEig 0 where
  toFourierMultiplierSymbol := torusVectorFieldMultiplier α
  skew_hermitian ξ := by
    ext r c
    simp only [torusVectorFieldMultiplier_symbol, torusVectorFieldSymbol_def,
      Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_I, map_sum, map_mul, Complex.conj_ofReal, map_intCast]
    ring
  symbol_trivial := by
    rw [torusVectorFieldMultiplier_symbol, torusVectorFieldSymbol_eq_zero_iff]
    simp

theorem smallestPosSingularValue_oneByOne (z : ℂ) (hz : z ≠ 0) :
    smallestPosSingularValue (Matrix.of fun (_ _ : Fin 1) => z) = ‖z‖ := by
  set M : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => z
  have hM_ne : M ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [M, Matrix.of_apply, Matrix.zero_apply] at h00
    exact hz h00
  obtain ⟨v, _, hv_norm, hv_apply⟩ :=
    exists_unit_mem_orthKer_norm_apply_eq_smallestPosSingularValue hM_ne
  have hTv : Matrix.toEuclideanLin M v = z • v := by
    ext i
    fin_cases i
    simp [M, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [hTv, norm_smul, hv_norm, mul_one] at hv_apply
  exact hv_apply.symm

private theorem smallestPosSingularValue_of_dim_one {d : ℕ} (hd : d = 1) (z : ℂ) (hz : z ≠ 0) :
    smallestPosSingularValue (Matrix.of fun (_ _ : Fin d) => z) = ‖z‖ := by
  subst hd
  exact smallestPosSingularValue_oneByOne z hz

theorem smallestPosSingularValue_torusVectorFieldSymbol {n : ℕ} (α : Fin n → ℝ) (ξ : Fin n → ℤ)
    (h : ∑ j : Fin n, α j * (ξ j : ℝ) ≠ 0) :
    smallestPosSingularValue (torusVectorFieldSymbol α ξ) = |∑ j : Fin n, α j * (ξ j : ℝ)| := by
  have hz : Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    intro h0
    apply h
    exact_mod_cast h0
  have hval := smallestPosSingularValue_of_dim_one (torusIrrepModel_dim n ξ)
    (Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ)) hz
  have hnorm : ‖Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ)‖ =
      |∑ j : Fin n, α j * (ξ j : ℝ)| := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hcast : (∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ)) =
        ((∑ j : Fin n, α j * (ξ j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [torusVectorFieldSymbol_def]
  exact hval.trans hnorm

end TorusCarrier

/-! ### 2. Diophantine directions on $\mathbb{T}^n$ (Corollary 3.9) -/

section TorusIrrational

/-- The set `\mathcal{B}_\delta \subset \mathbb{R}^n` of Diophantine directions of order `\delta`:
`\alpha \in \mathbb{R}^n` such that there exists `C > 0` with
`|\langle \xi, \alpha \rangle| \ge C |\xi|^{-(\delta - 1)}` for each nonzero `\xi`. -/
@[expose] def diophantineDirectionSet (n : ℕ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {α | ∃ C > 0, ∀ ξ : Fin n → ℤ, ξ ≠ 0 →
    C * (torusFreqNorm ξ) ^ (-(δ - 1)) ≤ |∑ j : Fin n, α j * (ξ j : ℝ)|}

/-- **Monotonicity of `\mathcal{B}_\delta` (Corollary 3.9)**:
For `\delta \le \delta'`, `\mathcal{B}_\delta \subset \mathcal{B}_{\delta'}`. -/
theorem coro_irrational_mono {n : ℕ} {δ δ' : ℝ} (hδ : δ ≤ δ') :
    diophantineDirectionSet n δ ⊆ diophantineDirectionSet n δ' := by
  rintro α ⟨C, hC, hα⟩
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  have hnorm1 : (1 : ℝ) ≤ torusFreqNorm ξ := by
    rw [torusFreqNorm]
    exact Real.one_le_sqrt.mpr (one_le_torusLaplacianEig_of_ne_zero hξ)
  have hexp : -(δ' - 1) ≤ -(δ - 1) := by linarith
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnorm1 hexp) hC.le).trans
    (hα ξ hξ)

/-- **Corollary 3.9, characterization**:
For `\delta \ge 1`, `\alpha \in \mathcal{B}_\delta` if and only if there exists `c_\alpha > 0`
such that
`\|\nabla_{\mathbb{T}^n} f\|_{L^2(\mathbb{T}^n)}^{\delta - 1}`
`\|\langle \nabla_{\mathbb{T}^n} f, \alpha \rangle\|_{L^2(\mathbb{T}^n)} \ge`
`c_\alpha \|f\|_{L^2(\mathbb{T}^n)}^\delta`
for every `f \in H^1(\mathbb{T}^n)` with mean value zero (`\widehat{f}(0) = 0`). -/
theorem coro_irrational_iff {n : ℕ} (α : Fin n → ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    α ∈ diophantineDirectionSet n δ ↔
      ∃ c > 0, ∀ u : FourierSeq (torusIrrepModel n),
        MemSobolev torusLaplacianEig 1 u → u 0 = 0 →
        c * (sobolevNorm torusLaplacianEig 0 u) ^ δ ≤
          (gradientNorm torusLaplacianEig u) ^ (δ - 1) *
            sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) u) := by
  have hY0 : (torusVectorFieldMultiplier α).symbol 0 = 0 := by
    rw [show (torusVectorFieldMultiplier α).symbol = torusVectorFieldSymbol α by
          unfold torusVectorFieldMultiplier; rfl,
      torusVectorFieldSymbol_eq_zero_iff]
    simp
  have hiff := directional_poincare_meanZero_of_dim_eq_one
    (fun ξ => torusIrrepModel_dim n ξ) torusLaplacianEig_nonneg
    (i₀ := (0 : Fin n → ℤ)) (νMin := 1) zero_lt_one
    (fun ξ hξ => one_le_torusLaplacianEig_of_ne_zero hξ)
    (torusVectorFieldMultiplier α) hY0 hδ
  change α ∈ diophantineDirectionSet n δ ↔
    ∃ c > 0, ∀ u : FourierSeq (torusIrrepModel n),
      MemSobolev torusLaplacianEig 1 u → u 0 = 0 →
      c * (sobolevNorm torusLaplacianEig 0 u) ^ δ ≤
        (gradientNorm torusLaplacianEig u) ^ (δ - 1) *
          sobolevNorm torusLaplacianEig 0
            (multiplierApply (torusVectorFieldMultiplier α).symbol u)
  rw [hiff]
  have hexp_nonneg : 0 ≤ δ - 1 := sub_nonneg.mpr hδ
  have hsing_eq : ∀ ξ : Fin n → ℤ, ∑ j : Fin n, α j * (ξ j : ℝ) ≠ 0 →
      smallestSingularValue ((torusVectorFieldMultiplier α).symbol ξ) =
        |∑ j : Fin n, α j * (ξ j : ℝ)| := by
    intro ξ hinner_ne
    have hsym : (torusVectorFieldMultiplier α).symbol = torusVectorFieldSymbol α := by
      unfold torusVectorFieldMultiplier; rfl
    have h1 := smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner_ne
    have hfinrank :
        Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (torusVectorFieldSymbol α ξ))) =
          (torusIrrepModel n ξ).dim := by
      have hle :
          Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (torusVectorFieldSymbol α ξ))) ≤
            (torusIrrepModel n ξ).dim :=
        (Submodule.finrank_le _).trans_eq
          (by
            rw [torusIrrepModel_dim]
            convert (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin 1))
            simp)
      have hpos : 0 < Module.finrank ℂ
          (LinearMap.range (Matrix.toEuclideanLin (torusVectorFieldSymbol α ξ))) := by
        rw [Module.finrank_pos_iff]
        have hσ_ne : torusVectorFieldSymbol α ξ ≠ 0 :=
          mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mp hinner_ne
        obtain ⟨r, c, hrc⟩ : ∃ r c, torusVectorFieldSymbol α ξ r c ≠ 0 := by
          by_contra h0; push Not at h0; exact hσ_ne (Matrix.ext fun r c => h0 r c)
        refine ⟨⟨⟨Matrix.toEuclideanLin (torusVectorFieldSymbol α ξ) (EuclideanSpace.single c 1),
          LinearMap.mem_range_self _ _⟩, 0, fun h0 => hrc ?_⟩⟩
        have hr := congrArg (fun w => (w.1 : EuclideanSpace ℂ (Fin (torusIrrepModel n ξ).dim)) r) h0
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr
        exact hr
      have hd := torusIrrepModel_dim n ξ
      omega
    rw [smallestPosSingularValue_def] at h1
    simp only [hsym, smallestSingularValue_def, ← hfinrank]
    split_ifs with h0
    · exact h1
    · exfalso; apply h0; rw [hfinrank, torusIrrepModel_dim]; exact zero_lt_one
  constructor
  · rintro ⟨C, hC, hα⟩
    refine ⟨C, hC, fun ξ hξ => ?_⟩
    have hinner_ne : ∑ j : Fin n, α j * (ξ j : ℝ) ≠ 0 := by
      intro h0
      have hpos : 0 < C * (torusFreqNorm ξ) ^ (-(δ - 1)) :=
        mul_pos hC (Real.rpow_pos_of_pos (torusFreqNorm_pos_of_ne_zero hξ) _)
      have hle := hα ξ hξ
      rw [h0, abs_zero] at hle
      linarith
    rw [hsing_eq ξ hinner_ne]
    have hrpow :
        laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤
          (torusFreqNorm ξ) ^ (-(δ - 1)) :=
      Real.rpow_le_rpow_of_nonpos (torusFreqNorm_pos_of_ne_zero hξ)
        (torusFreqNorm_le_laplacianWeight ξ) (neg_nonpos.mpr hexp_nonneg)
    exact (mul_le_mul_of_nonneg_left hrpow hC.le).trans (hα ξ hξ)
  · rintro ⟨C, hC, hα⟩
    refine ⟨C * (Real.sqrt 2) ^ (-(δ - 1)), by positivity, fun ξ hξ => ?_⟩
    have hpos : 0 < C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) :=
      mul_pos hC (Real.rpow_pos_of_pos (laplacianWeight_pos (torusLaplacianEig_nonneg ξ)) _)
    have h1 := hα ξ hξ
    have hinner_ne : ∑ j : Fin n, α j * (ξ j : ℝ) ≠ 0 := by
      intro h0
      have hσ0 : (torusVectorFieldMultiplier α).symbol ξ = 0 :=
        (torusVectorFieldSymbol_eq_zero_iff α ξ).mpr h0
      rw [hσ0] at h1
      rw [smallestSingularValue_def] at h1
      rw [map_zero, LinearMap.singularValues_zero] at h1
      split_ifs at h1
      · change C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤ 0 at h1
        linarith
      · linarith
    rw [hsing_eq ξ hinner_ne] at h1
    have hrpow :
        (Real.sqrt 2 * torusFreqNorm ξ) ^ (-(δ - 1)) ≤
          laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) :=
      Real.rpow_le_rpow_of_nonpos (laplacianWeight_pos (torusLaplacianEig_nonneg ξ))
        (laplacianWeight_le_sqrt_two_mul_torusFreqNorm hξ) (neg_nonpos.mpr hexp_nonneg)
    rw [Real.mul_rpow (Real.sqrt_nonneg 2) (torusFreqNorm_pos_of_ne_zero hξ).le] at hrpow
    calc C * (Real.sqrt 2) ^ (-(δ - 1)) * (torusFreqNorm ξ) ^ (-(δ - 1))
        = C * ((Real.sqrt 2) ^ (-(δ - 1)) * (torusFreqNorm ξ) ^ (-(δ - 1))) := by ring
      _ ≤ C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) :=
          mul_le_mul_of_nonneg_left hrpow hC.le
      _ ≤ |∑ j : Fin n, α j * (ξ j : ℝ)| := h1

/-- **Corollary 3.9, emptiness for `\delta < 1` (`n \ge 2`)**:
For any `n \ge 2` and `\delta < 1`, `\mathcal{B}_\delta = \emptyset`. -/
theorem coro_irrational_empty_of_lt_one {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : δ < 1) :
    diophantineDirectionSet n δ = ∅ := by
  ext α
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, hC, hα⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, hn⟩
  have hj01 : j0 ≠ j1 := by simp [j0, j1]
  by_cases hα0 : α j0 = 0
  · have h1 := hα (Pi.single j0 (1 : ℤ)) (by
      intro h0
      have := congrFun h0 j0
      simp at this)
    have hsum0 : ∑ j : Fin n, α j * (((Pi.single j0 (1 : ℤ) : Fin n → ℤ) j : ℤ) : ℝ) = 0 := by
      rw [Finset.sum_eq_single j0]
      · simp [hα0]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
    rw [hsum0, abs_zero] at h1
    have hpos : 0 < C * (torusFreqNorm (Pi.single j0 1)) ^ (-(δ - 1)) :=
      mul_pos hC (Real.rpow_pos_of_pos (torusFreqNorm_pos_of_ne_zero (by
        intro h0; have := congrFun h0 j0; simp at this)) _)
    linarith
  · have h1mδ : 0 < 1 - δ := by linarith
    let R : ℝ := |α j0| / C + 1
    have hR_pos : 0 < R := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (R ^ (1 / (1 - δ)))
    let m : ℕ := max 1 M
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left 1 M
      linarith
    have hm_gt : R ^ (1 / (1 - δ)) < (m : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast le_max_right 1 M)
    have hm_rpow : |α j0| / C < (m : ℝ) ^ (1 - δ) := by
      have hpow_lt : (R ^ (1 / (1 - δ))) ^ (1 - δ) < (m : ℝ) ^ (1 - δ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hR_pos.le _) hm_gt h1mδ
      rw [← Real.rpow_mul hR_pos.le, one_div_mul_cancel h1mδ.ne', Real.rpow_one] at hpow_lt
      dsimp [R] at hpow_lt
      linarith
    let θ : ℝ := α j1 / α j0
    let k : ℤ := round ((m : ℝ) * θ)
    let ξ : Fin n → ℤ := (-k) • Pi.single j0 1 + (m : ℤ) • Pi.single j1 1
    have hξ_j0 : ξ j0 = -k := by simp [ξ, Pi.single_eq_of_ne hj01]
    have hξ_j1 : ξ j1 = m := by simp [ξ, Pi.single_eq_of_ne hj01.symm]
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have := congrFun h0 j1
      rw [hξ_j1] at this
      have hm1 : 1 ≤ m := le_max_left 1 M
      exact (by omega : (m : ℤ) ≠ 0) this
    have hm_le_freq : (m : ℝ) ≤ torusFreqNorm ξ := by
      rw [torusFreqNorm_def, torusLaplacianEig_def, ← Real.sqrt_sq (Nat.cast_nonneg m)]
      refine Real.sqrt_le_sqrt ?_
      have hterm : ((m : ℝ) ^ 2) = (ξ j1 : ℝ) ^ 2 := by simp [hξ_j1]
      rw [hterm]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (ξ j : ℝ)) (Finset.mem_univ j1)
    have hrpow_mono : (m : ℝ) ^ (1 - δ) ≤ (torusFreqNorm ξ) ^ (-(δ - 1)) := by
      have hexp : -(δ - 1) = 1 - δ := by ring
      rw [hexp]
      exact Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_freq h1mδ.le
    have hsum_eq : ∑ j : Fin n, α j * (ξ j : ℝ) = α j0 * ((m : ℝ) * θ - (k : ℝ)) := by
      have hsplit : ∑ j : Fin n, α j * (ξ j : ℝ) = α j0 * (ξ j0 : ℝ) + α j1 * (ξ j1 : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
          ← Finset.add_sum_erase (Finset.univ.erase j0) _
            (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1, α j * (ξ j : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [ξ, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1]
        linarith
      rw [hsplit, hξ_j0, hξ_j1]
      dsimp [θ]
      push_cast
      field_simp [hα0]
      ring
    have habs_le : |∑ j : Fin n, α j * (ξ j : ℝ)| ≤ |α j0| := by
      rw [hsum_eq, abs_mul]
      have hround : |(m : ℝ) * θ - (k : ℝ)| ≤ 1 :=
        (abs_sub_round ((m : ℝ) * θ)).trans (by norm_num)
      nlinarith [abs_nonneg (α j0)]
    have hlow := hα ξ hξ_ne
    have hC_mul : |α j0| < C * (m : ℝ) ^ (1 - δ) := by
      have hmul := (div_lt_iff₀ hC).mp hm_rpow
      linarith
    have hC_freq : C * (m : ℝ) ^ (1 - δ) ≤ C * (torusFreqNorm ξ) ^ (-(δ - 1)) :=
      mul_le_mul_of_nonneg_left hrpow_mono hC.le
    linarith

/-- **Corollary 3.9, emptiness for `1 \le \delta < n`**:
By Dirichlet's approximation theorem (`TauCeti.dirichlet_linearForm_infinite`),
`\mathcal{B}_\delta = \emptyset` whenever `1 \le \delta < n`. -/
theorem coro_irrational_empty_of_lt {n : ℕ} {δ : ℝ} (hδ1 : 1 ≤ δ) (hδ : δ < n) :
    diophantineDirectionSet n δ = ∅ := by
  ext α
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, hC, hα⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm1
  have hα_ne : α ≠ 0 := by
    intro h0
    have h1 := hα (Pi.single 0 1) (by simp)
    simp only [h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero] at h1
    have hpos : 0 < C * (torusFreqNorm (Pi.single (0 : Fin (m + 1)) 1)) ^ (-(δ - 1)) :=
      mul_pos hC (Real.rpow_pos_of_pos (torusFreqNorm_pos_of_ne_zero (by simp)) _)
    linarith
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα_ne
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j₀
  let α' : Fin (m + 1) → ℝ := α ∘ σ
  have hα'0 : α' 0 ≠ 0 := by simpa [α', σ] using hj₀
  have hα' : ∀ ξ : Fin (m + 1) → ℤ, ξ ≠ 0 →
      C * (torusFreqNorm ξ) ^ (-(δ - 1)) ≤ |∑ j : Fin (m + 1), α' j * (ξ j : ℝ)| := by
    intro ξ hξ
    have hξσ : ξ ∘ σ.symm ≠ 0 := fun h => hξ (by ext j; simpa using congrFun h (σ j))
    have hnorm_eq : torusFreqNorm (ξ ∘ σ.symm) = torusFreqNorm ξ := by
      simp only [torusFreqNorm, torusLaplacianEig, Function.comp_apply]
      congr 1
      exact Equiv.sum_comp σ.symm fun j => (ξ j : ℝ) ^ 2
    have hsum_eq : ∑ j : Fin (m + 1), α j * ((ξ ∘ σ.symm) j : ℝ) =
        ∑ j : Fin (m + 1), α' j * (ξ j : ℝ) := by
      simpa [α', Function.comp_apply] using
        (Equiv.sum_comp σ fun j => α j * (ξ (σ.symm j) : ℝ)).symm
    rw [← hnorm_eq, ← hsum_eq]
    exact hα (ξ ∘ σ.symm) hξσ
  let θ : Fin m → ℝ := fun i => α' i.succ / α' 0
  have hinf := TauCeti.dirichlet_linearForm_infinite θ
  let M : ℝ := 1 + ∑ i : Fin m, |θ i|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin m, |θ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let K : ℝ := Real.sqrt (M ^ 2 + (m : ℝ))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hexp_pos : 0 < (m : ℝ) - (δ - 1) := by push_cast at hδ; linarith
  let B : ℝ := ((|α' 0| / C) * K ^ (δ - 1)) ^ (1 / ((m : ℝ) - (δ - 1)))
  have hbound : ∀ p ∈ {p : ℤ × (Fin m → ℤ) | p.2 ≠ 0 ∧
      |∑ j : Fin m, θ j * (p.2 j : ℝ) - (p.1 : ℝ)| ≤ ‖p.2‖ ^ (-(Fintype.card (Fin m) : ℝ))},
      ‖p.2‖ ≤ B := by
    rintro ⟨k, y⟩ ⟨hy_ne, hdir⟩
    simp only [Fintype.card_fin] at hdir
    have hy_pos : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr hy_ne
    have hy_ge1 : (1 : ℝ) ≤ ‖y‖ := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
      have h1 : (1 : ℤ) ≤ |y i₀| := Int.one_le_abs hi₀
      have h1' : (1 : ℝ) ≤ ‖y i₀‖ := by rw [Int.norm_eq_abs]; exact_mod_cast h1
      exact h1'.trans (norm_le_pi_norm y i₀)
    have hk_le : |(k : ℝ)| ≤ M * ‖y‖ := by
      have hdir1 : |∑ i : Fin m, θ i * (y i : ℝ) - (k : ℝ)| ≤ 1 :=
        hdir.trans (Real.rpow_le_one_of_one_le_of_nonpos hy_ge1 (by simp))
      have hsum_le : |∑ i : Fin m, θ i * (y i : ℝ)| ≤ (∑ i : Fin m, |θ i|) * ‖y‖ := by
        calc |∑ i : Fin m, θ i * (y i : ℝ)|
            ≤ ∑ i : Fin m, |θ i * (y i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin m, |θ i| * |(y i : ℝ)| := by simp [abs_mul]
          _ ≤ ∑ i : Fin m, |θ i| * ‖y‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hle : |(y i : ℝ)| ≤ ‖y‖ := by
                simpa [Int.norm_eq_abs] using norm_le_pi_norm y i
              exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = (∑ i : Fin m, |θ i|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
      have habs_k : |(k : ℝ)| ≤ |∑ i : Fin m, θ i * (y i : ℝ)| +
          |∑ i : Fin m, θ i * (y i : ℝ) - (k : ℝ)| := by
        have := abs_sub_le (0 : ℝ) (∑ i : Fin m, θ i * (y i : ℝ)) (k : ℝ)
        simpa [abs_sub_comm] using this
      dsimp [M]
      nlinarith
    let ξ : Fin (m + 1) → ℤ := Fin.cons (-k) y
    have hξ_ne : ξ ≠ 0 := fun h => hy_ne (funext fun i => by simpa [ξ] using congrFun h i.succ)
    have hfreq_le : torusFreqNorm ξ ≤ K * ‖y‖ := by
      rw [torusFreqNorm, torusLaplacianEig, Fin.sum_univ_succ, ← Real.sqrt_sq (norm_nonneg y),
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      simp only [ξ, Fin.cons_zero, Int.cast_neg, neg_sq, Fin.cons_succ]
      have hsum_sq : ∑ i : Fin m, (y i : ℝ) ^ 2 ≤ (m : ℝ) * ‖y‖ ^ 2 := by
        calc ∑ i : Fin m, (y i : ℝ) ^ 2
            ≤ ∑ _ : Fin m, ‖y‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hle : |(y i : ℝ)| ≤ ‖y‖ := by
                simpa [Int.norm_eq_abs] using norm_le_pi_norm y i
              nlinarith [abs_nonneg (y i : ℝ), sq_abs (y i : ℝ)]
          _ = (m : ℝ) * ‖y‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hk_sq : (k : ℝ) ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
        nlinarith [abs_nonneg (k : ℝ), sq_abs (k : ℝ)]
      have hK_sq : K ^ 2 = M ^ 2 + (m : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have hlow := hα' ξ hξ_ne
    have hsum_rel : |∑ j : Fin (m + 1), α' j * (ξ j : ℝ)| =
        |α' 0| * |∑ i : Fin m, θ i * (y i : ℝ) - (k : ℝ)| := by
      rw [Fin.sum_univ_succ]
      simp only [ξ, Fin.cons_zero, Int.cast_neg, Fin.cons_succ]
      have hmul : ∑ i : Fin m, α' i.succ * (y i : ℝ) =
          α' 0 * ∑ i : Fin m, θ i * (y i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [θ]; field_simp [hα'0]
      rw [hmul, ← abs_mul]
      congr 1; ring
    have hexp_nonneg : 0 ≤ δ - 1 := sub_nonneg.mpr hδ1
    have hrpow_freq : (K * ‖y‖) ^ (-(δ - 1)) ≤ (torusFreqNorm ξ) ^ (-(δ - 1)) :=
      Real.rpow_le_rpow_of_nonpos (torusFreqNorm_pos_of_ne_zero hξ_ne) hfreq_le
        (neg_nonpos.mpr hexp_nonneg)
    have hchain : C * (K * ‖y‖) ^ (-(δ - 1)) ≤ |α' 0| * ‖y‖ ^ (-(m : ℝ)) := by
      calc C * (K * ‖y‖) ^ (-(δ - 1))
          ≤ C * (torusFreqNorm ξ) ^ (-(δ - 1)) := mul_le_mul_of_nonneg_left hrpow_freq hC.le
        _ ≤ |∑ j : Fin (m + 1), α' j * (ξ j : ℝ)| := hlow
        _ = |α' 0| * |∑ i : Fin m, θ i * (y i : ℝ) - (k : ℝ)| := hsum_rel
        _ ≤ |α' 0| * ‖y‖ ^ (-(m : ℝ)) :=
            mul_le_mul_of_nonneg_left hdir (abs_nonneg _)
    rw [Real.mul_rpow hK_pos.le hy_pos.le] at hchain
    have hpow_diff : ‖y‖ ^ ((m : ℝ) - (δ - 1)) ≤ (|α' 0| / C) * K ^ (δ - 1) := by
      have hK_rpow_pos : 0 < K ^ (-(δ - 1)) := Real.rpow_pos_of_pos hK_pos _
      have hy_m_pos : 0 < ‖y‖ ^ (m : ℝ) := Real.rpow_pos_of_pos hy_pos _
      have h1 : C * K ^ (-(δ - 1)) * ‖y‖ ^ ((m : ℝ) - (δ - 1)) ≤ |α' 0| := by
        calc C * K ^ (-(δ - 1)) * ‖y‖ ^ ((m : ℝ) - (δ - 1))
            = (C * (K ^ (-(δ - 1)) * ‖y‖ ^ (-(δ - 1)))) * ‖y‖ ^ (m : ℝ) := by
              rw [show (m : ℝ) - (δ - 1) = (-(δ - 1)) + (m : ℝ) by ring, Real.rpow_add hy_pos]
              ring
          _ ≤ (|α' 0| * ‖y‖ ^ (-(m : ℝ))) * ‖y‖ ^ (m : ℝ) :=
              mul_le_mul_of_nonneg_right hchain hy_m_pos.le
          _ = |α' 0| := by
              rw [mul_assoc, ← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_inv : (K ^ (-(δ - 1)))⁻¹ = K ^ (δ - 1) := by
        rw [Real.rpow_neg hK_pos.le, inv_inv]
      calc ‖y‖ ^ ((m : ℝ) - (δ - 1))
          = (C * K ^ (-(δ - 1)))⁻¹ * (C * K ^ (-(δ - 1)) * ‖y‖ ^ ((m : ℝ) - (δ - 1))) := by
            rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hC.ne' hK_rpow_pos.ne'), one_mul]
        _ ≤ (C * K ^ (-(δ - 1)))⁻¹ * |α' 0| :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_nonneg hC.le hK_rpow_pos.le))
        _ = (|α' 0| / C) * K ^ (δ - 1) := by
            rw [mul_inv, hK_inv]; ring
    calc ‖y‖ = (‖y‖ ^ ((m : ℝ) - (δ - 1))) ^ (1 / ((m : ℝ) - (δ - 1))) := by
          rw [← Real.rpow_mul hy_pos.le, mul_one_div_cancel hexp_pos.ne', Real.rpow_one]
      _ ≤ B := Real.rpow_le_rpow (Real.rpow_nonneg hy_pos.le _) hpow_diff (by positivity)
  have hfin : {p : ℤ × (Fin m → ℤ) | p.2 ≠ 0 ∧
      |∑ j : Fin m, θ j * (p.2 j : ℝ) - (p.1 : ℝ)| ≤
        ‖p.2‖ ^ (-(Fintype.card (Fin m) : ℝ))}.Finite := by
    let bound : ℤ := ⌈max B (M * B)⌉ + 1
    refine Set.Finite.subset
      ((Set.finite_Icc (-bound) bound).prod
        (Set.Finite.pi fun _ : Fin m => Set.finite_Icc (-bound) bound)) ?_
    rintro ⟨k, y⟩ hp
    have hyB := hbound ⟨k, y⟩ hp
    have hk_le : |(k : ℝ)| ≤ M * ‖y‖ := by
      obtain ⟨hy_ne, hdir⟩ := hp
      simp only [Fintype.card_fin] at hdir
      have hy_ge1 : (1 : ℝ) ≤ ‖y‖ := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
        have h1 : (1 : ℤ) ≤ |y i₀| := Int.one_le_abs hi₀
        have h1' : (1 : ℝ) ≤ ‖y i₀‖ := by rw [Int.norm_eq_abs]; exact_mod_cast h1
        exact h1'.trans (norm_le_pi_norm y i₀)
      have hdir1 : |∑ i : Fin m, θ i * (y i : ℝ) - (k : ℝ)| ≤ 1 :=
        hdir.trans (Real.rpow_le_one_of_one_le_of_nonpos hy_ge1 (by simp))
      have hsum_le : |∑ i : Fin m, θ i * (y i : ℝ)| ≤ (∑ i : Fin m, |θ i|) * ‖y‖ := by
        calc |∑ i : Fin m, θ i * (y i : ℝ)|
            ≤ ∑ i : Fin m, |θ i * (y i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin m, |θ i| * |(y i : ℝ)| := by simp [abs_mul]
          _ ≤ ∑ i : Fin m, |θ i| * ‖y‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hle : |(y i : ℝ)| ≤ ‖y‖ := by
                simpa [Int.norm_eq_abs] using norm_le_pi_norm y i
              exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = (∑ i : Fin m, |θ i|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
      have habs_k : |(k : ℝ)| ≤ |∑ i : Fin m, θ i * (y i : ℝ)| +
          |∑ i : Fin m, θ i * (y i : ℝ) - (k : ℝ)| := by
        have := abs_sub_le (0 : ℝ) (∑ i : Fin m, θ i * (y i : ℝ)) (k : ℝ)
        simpa [abs_sub_comm] using this
      dsimp [M]; nlinarith
    have hceil : max B (M * B) ≤ (bound : ℝ) := by
      have : max B (M * B) ≤ (⌈max B (M * B)⌉ : ℝ) := Int.le_ceil _
      dsimp [bound]; push_cast; linarith
    refine ⟨Set.mem_Icc.mpr ?_, fun i _ => Set.mem_Icc.mpr ?_⟩
    · have hk_bound : |(k : ℝ)| ≤ (bound : ℝ) :=
        hk_le.trans
          ((mul_le_mul_of_nonneg_left hyB hM_pos.le).trans ((le_max_right _ _).trans hceil))
      have hk_int : |k| ≤ bound := by exact_mod_cast hk_bound
      exact abs_le.mp hk_int
    · have hyi_le : |(y i : ℝ)| ≤ (bound : ℝ) := by
        have hle : |(y i : ℝ)| ≤ ‖y‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm y i
        exact hle.trans (hyB.trans ((le_max_left _ _).trans hceil))
      have hyi_int : |y i| ≤ bound := by exact_mod_cast hyi_le
      exact abs_le.mp hyi_int
  exact hinf hfin

/-- **Corollary 3.9, nonemptiness for `\delta > n` (`n \ge 2`)**:
By the metric Khintchine--Groshev theorem (`TauCeti.ae_linearFormExponent_eq_card`),
`\mathcal{B}_\delta` is nonempty for every `\delta > n`. -/
theorem coro_irrational_nonempty_of_gt {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : (n : ℝ) < δ) :
    (diophantineDirectionSet n δ).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm1
  have hae_exp : ∀ᵐ θ : Fin m → ℝ, TauCeti.linearFormExponent θ = (m : ℝ≥0∞) := by
    simpa [Fintype.card_fin] using (TauCeti.ae_linearFormExponent_eq_card (ι := Fin m))
  have hae_indep : ∀ᵐ θ : Fin m → ℝ,
      ∀ x : ℤ × (Fin m → ℤ), (x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i = 0 → x = 0 := by
    rw [ae_all_iff]
    intro x
    by_cases hx0 : x = 0
    · exact Eventually.of_forall fun _ _ => hx0
    · by_cases hx2 : x.2 = 0
      · exact Eventually.of_forall fun θ h => by
          exfalso
          apply hx0
          refine Prod.ext ?_ hx2
          simp only [hx2, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero,
            add_zero] at h
          exact Int.cast_eq_zero.mp h
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx2
        simp only [Pi.zero_apply] at hi₀
        have hnull : volume {θ : Fin m → ℝ |
            (x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i = 0} = 0 := by
          let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
            { toFun := fun θ => ∑ i : Fin m, (x.2 i : ℝ) * θ i
              map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c u => by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring }
          have hL_ne : LinearMap.ker L ≠ ⊤ := by
            intro htop
            have hmem : Pi.single i₀ (1 : ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
            rw [LinearMap.mem_ker] at hmem
            simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Int.cast_eq_zero] at hmem
            exact hi₀ hmem
          have hsub_null :
              volume ((LinearMap.ker L : Submodule ℝ (Fin m → ℝ)) : Set (Fin m → ℝ)) = 0 :=
            Measure.addHaar_submodule volume _ hL_ne
          let v₀ : Fin m → ℝ := Pi.single i₀ (-((x.1 : ℝ) / (x.2 i₀ : ℝ)))
          have hx_ne : (x.2 i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
          have hset_eq : {θ : Fin m → ℝ | (x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i = 0} =
              (fun θ => (-v₀) + θ) ⁻¹'
                ((LinearMap.ker L : Submodule ℝ (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
            ext θ
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker,
              L, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg,
              Finset.sum_add_distrib, Finset.sum_neg_distrib, v₀, Pi.single_apply, mul_ite,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_div_cancel₀ _ hx_ne,
              neg_neg]
          rw [hset_eq, measure_preimage_add]
          exact hsub_null
        rw [ae_iff]
        exact measure_mono_null (fun θ hθ => (not_imp.mp hθ).1) hnull
  obtain ⟨θ, hexp, hindep⟩ := (hae_exp.and hae_indep).exists
  let w : ℝ := δ - 1
  have hw_gt : (m : ℝ) < w := by dsimp [w]; push_cast at hδ; linarith
  have hw_pos : 0 < w := by dsimp [w]; linarith
  have hfin_approx : (TauCeti.linearFormApproximations θ w).Finite := by
    by_contra hinf
    have hle := TauCeti.le_linearFormExponent_of_infinite hinf
    rw [hexp] at hle
    have hlt : (m : ℝ≥0∞) < ENNReal.ofReal w := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff hw_pos).mpr hw_gt
    exact not_lt_of_ge hle hlt
  let S : Finset (ℤ × (Fin m → ℤ)) := hfin_approx.toFinset
  let C₀ : ℝ := if hS : S.Nonempty then
    S.inf' hS fun x => |(x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i| * ‖x‖ ^ w
    else 1
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro x hx
      have hx_mem : x ∈ TauCeti.linearFormApproximations θ w := hfin_approx.mem_toFinset.mp hx
      have hx_ne : x ≠ 0 := by
        intro h0; simp [h0] at hx_mem
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      rw [TauCeti.mem_linearFormApproximations] at hx_mem
      exact mul_pos hx_mem.1 (Real.rpow_pos_of_pos hnorm_pos w)
    · exact zero_lt_one
  let C : ℝ := min 1 C₀
  have hC_pos : 0 < C := lt_min zero_lt_one hC₀_pos
  let α : Fin (m + 1) → ℝ := Fin.cons 1 θ
  refine ⟨α, C, hC_pos, fun ξ hξ => ?_⟩
  let x : ℤ × (Fin m → ℤ) := (ξ 0, fun i => ξ i.succ)
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hξ
    ext j
    rcases j with ⟨_ | k, hk⟩
    · exact congrArg Prod.fst h0
    · exact congrFun (congrArg Prod.snd h0) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  have hsum_eq : ∑ j : Fin (m + 1), α j * (ξ j : ℝ) =
      (x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i := by
    rw [Fin.sum_univ_succ]
    simp only [α, Fin.cons_zero, one_mul, Fin.cons_succ, x]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum_eq]
  have hlin_pos : 0 < |(x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i| :=
    abs_pos.mpr fun h0 => hx_ne (hindep x h0)
  have hnorm_le : ‖x‖ ≤ torusFreqNorm ξ := by
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Int.norm_eq_abs, torusFreqNorm, torusLaplacianEig, ← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (ξ j : ℝ)) (Finset.mem_univ 0)
    · rw [torusFreqNorm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Int.norm_eq_abs, torusLaplacianEig, ← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (ξ j : ℝ)) (Finset.mem_univ i.succ)
  have hnorm_x_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hrpow_le : (torusFreqNorm ξ) ^ (-w) ≤ ‖x‖ ^ (-w) :=
    Real.rpow_le_rpow_of_nonpos hnorm_x_pos hnorm_le (neg_nonpos.mpr hw_pos.le)
  by_cases hx_mem : x ∈ TauCeti.linearFormApproximations θ w
  · have hxS : x ∈ S := (hfin_approx.mem_toFinset).mpr hx_mem
    have hS_ne : S.Nonempty := ⟨x, hxS⟩
    have hinf_le : C₀ ≤ |(x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i| * ‖x‖ ^ w := by
      dsimp [C₀]; rw [dite_eq_left hS_ne]
      exact Finset.inf'_le _ hxS
    have hC_le : C ≤ |(x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i| * ‖x‖ ^ w :=
      (min_le_right 1 C₀).trans hinf_le
    calc C * (torusFreqNorm ξ) ^ (-w)
        ≤ C * ‖x‖ ^ (-w) := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
      _ ≤ (|(x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i| * ‖x‖ ^ w) * ‖x‖ ^ (-w) :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hnorm_x_pos.le _)
      _ = |(x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i| := by
          rw [mul_assoc, ← Real.rpow_add hnorm_x_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  · simp only [TauCeti.mem_linearFormApproximations, hlin_pos, true_and, not_le] at hx_mem
    calc C * (torusFreqNorm ξ) ^ (-w)
        ≤ 1 * ‖x‖ ^ (-w) := mul_le_mul (min_le_left 1 C₀) hrpow_le
          (Real.rpow_nonneg (torusFreqNorm_pos_of_ne_zero hξ).le _) zero_le_one
      _ = ‖x‖ ^ (-w) := one_mul _
      _ ≤ |(x.1 : ℝ) + ∑ i : Fin m, (x.2 i : ℝ) * θ i| := hx_mem.le

/-- **Corollary 3.9, endpoint `\delta = n = 2`**:
The badly approximable direction `(1, \sqrt{2})` belongs to `\mathcal{B}_2`. -/
theorem coro_irrational_nonempty_two : (diophantineDirectionSet 2 2).Nonempty := by
  obtain ⟨c, hc, hsqrt2⟩ :=
    TauCeti.badlyApproximable_iff_forall_ratCast.mp TauCeti.badlyApproximable_sqrt_two
  refine ⟨![1, Real.sqrt 2], min 1 c, lt_min zero_lt_one hc, fun ξ hξ => ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  have hfreq_pos : 0 < torusFreqNorm ξ := torusFreqNorm_pos_of_ne_zero hξ
  have hfreq_ge1 : (1 : ℝ) ≤ torusFreqNorm ξ := by
    rw [torusFreqNorm]; exact Real.one_le_sqrt.mpr (one_le_torusLaplacianEig_of_ne_zero hξ)
  by_cases h1 : ξ 1 = 0
  · have h0 : ξ 0 ≠ 0 := fun h0 => hξ (by ext j; fin_cases j <;> simp [h0, h1])
    have h0_ge1 : (1 : ℝ) ≤ |(ξ 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have hrpow_le1 : (torusFreqNorm ξ) ^ (-(2 - 1 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hfreq_ge1 (by norm_num)
    simp only [h1, Int.cast_zero, mul_zero, add_zero]
    calc min 1 c * (torusFreqNorm ξ) ^ (-(2 - 1 : ℝ))
        ≤ 1 * 1 := mul_le_mul (min_le_left 1 c) hrpow_le1 (Real.rpow_nonneg hfreq_pos.le _)
          zero_le_one
      _ ≤ |(ξ 0 : ℝ)| := by linarith
  · let r : ℚ := -(ξ 0 : ℚ) / (ξ 1 : ℚ)
    have hr_den_le : (r.den : ℝ) ≤ |(ξ 1 : ℝ)| := by
      have hdvd : r.den ∣ (ξ 1).natAbs := by
        have hmk : r = Rat.divInt (-ξ 0) (ξ 1) := by simp [r, Rat.divInt_eq_div]
        rw [hmk]
        exact Int.ofNat_dvd_left.mp (Rat.den_dvd (-ξ 0) (ξ 1))
      have hle_nat : r.den ≤ (ξ 1).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr h1) hdvd
      have hle_real : (r.den : ℝ) ≤ ((ξ 1).natAbs : ℝ) := by exact_mod_cast hle_nat
      simpa [Nat.cast_natAbs] using hle_real
    have hr_den_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
    have hξ1_pos : (0 : ℝ) < |(ξ 1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h1)
    have hξ1_le_freq : |(ξ 1 : ℝ)| ≤ torusFreqNorm ξ := by
      rw [torusFreqNorm, torusLaplacianEig, Fin.sum_univ_two, ← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs]
      linarith [sq_nonneg (ξ 0 : ℝ)]
    have hrat_bound := hsqrt2 r
    have hr_cast : (r : ℝ) = -(ξ 0 : ℝ) / (ξ 1 : ℝ) := by
      simp [r, Rat.cast_div]
    rw [hr_cast] at hrat_bound
    have hξ1_ne : (ξ 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
    have hprod_eq : |(ξ 0 : ℝ) + Real.sqrt 2 * (ξ 1 : ℝ)| =
        |(ξ 1 : ℝ)| * |Real.sqrt 2 - -(ξ 0 : ℝ) / (ξ 1 : ℝ)| := by
      rw [← abs_mul]
      congr 1
      field_simp [hξ1_ne]
      ring
    rw [hprod_eq, show -(2 - 1 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    calc min 1 c * (torusFreqNorm ξ)⁻¹
        ≤ c * |(ξ 1 : ℝ)|⁻¹ := by
          refine mul_le_mul (min_le_right 1 c) ?_ (inv_nonneg.mpr hfreq_pos.le) hc.le
          exact inv_anti₀ hξ1_pos hξ1_le_freq
      _ = |(ξ 1 : ℝ)| * (c / |(ξ 1 : ℝ)| ^ 2) := by field_simp [hξ1_pos.ne']
      _ ≤ |(ξ 1 : ℝ)| * (c / (r.den : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hξ1_pos.le
          exact div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hr_den_pos)
            (sq_le_sq.mpr (by rwa [abs_of_pos hr_den_pos, abs_of_pos hξ1_pos]))
      _ ≤ |(ξ 1 : ℝ)| * |Real.sqrt 2 - -(ξ 0 : ℝ) / (ξ 1 : ℝ)| :=
          mul_le_mul_of_nonneg_left hrat_bound hξ1_pos.le

/-- **Corollary 3.9, uncountability**:
For `n \ge 1`, whenever `\mathcal{B}_\delta` is nonempty, it is uncountable (by positive scalar
rescaling). -/
theorem coro_irrational_uncountable_of_nonempty {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hne : (diophantineDirectionSet n δ).Nonempty) :
    ¬ (diophantineDirectionSet n δ).Countable := by
  obtain ⟨α, C, hC, hα⟩ := hne
  let j0 : Fin n := ⟨0, hn⟩
  have hα_ne : α ≠ 0 := by
    intro h0
    have h1 := hα (Pi.single j0 1) (by
      intro h0'
      have := congrFun h0' j0
      simp at this)
    simp only [h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero] at h1
    have hpos : 0 < C * (torusFreqNorm (Pi.single j0 1)) ^ (-(δ - 1)) :=
      mul_pos hC (Real.rpow_pos_of_pos (torusFreqNorm_pos_of_ne_zero (by
        intro h0'; have := congrFun h0' j0; simp at this)) _)
    linarith
  have hmem : ∀ t ∈ Set.Ioi (0 : ℝ), t • α ∈ diophantineDirectionSet n δ := by
    rintro t (ht : 0 < t)
    refine ⟨t * C, mul_pos ht hC, fun ξ hξ => ?_⟩
    have hsum : ∑ j : Fin n, (t • α) j * (ξ j : ℝ) = t * ∑ j : Fin n, α j * (ξ j : ℝ) := by
      simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hsum, abs_mul, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hα ξ hξ) ht.le
  intro hcount
  have hinj : Function.Injective (fun t : ℝ => Real.exp t • α) := fun s t hst =>
    Real.exp_injective (smul_left_injective ℝ hα_ne hst)
  have himg : ((fun t : ℝ => Real.exp t • α) '' Set.univ).Countable := by
    rw [Set.image_univ]
    exact hcount.mono (Set.range_subset_iff.mpr fun t => hmem _ (Real.exp_pos t))
  exact Set.not_countable_univ (Set.countable_of_injective_of_countable_image hinj.injOn himg)

end TorusIrrational

/-! ### 3. $\mathbb{Q}$-collinear directions (Corollary 3.10) -/

section TorusRational

/-- The set `\mathcal{B}_1 \subset \mathbb{R}^n` of `\mathbb{Q}`-collinear directions
`\alpha = c \cdot q` (`c \in \mathbb{R}`, `q \in \mathbb{Q}^n`). -/
@[expose] def rationalDirectionSet (n : ℕ) : Set (Fin n → ℝ) :=
  {α | ∃ (c : ℝ) (q : Fin n → ℚ), α = fun j => c * (q j : ℝ)}

/-- **Corollary 3.10, characterization**:
For `\alpha \in \mathbb{R}^n`, there exists `c_\alpha > 0` such that
`\|\langle \nabla_{\mathbb{T}^n} f, \alpha \rangle\|_{L^2(\mathbb{T}^n)} \ge`
`c_\alpha \|f\|_{L^2(\mathbb{T}^n)}`
for every `f \in (\ker Y|_{H^1(\mathbb{T}^n)})^\perp` if and only if `\alpha \in \mathcal{B}_1`
(all coordinates of `\alpha` are linearly dependent over `\mathbb{Q}`). -/
theorem coro_rational_iff {n : ℕ} (α : Fin n → ℝ) :
    α ∈ rationalDirectionSet n ↔
      ∃ c > 0, ∀ u : FourierSeq (torusIrrepModel n),
        u ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
        c * sobolevNorm torusLaplacianEig 0 u ≤
          sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) u) := by
  have hmult' := directional_poincare_multiplier_iff torusLaplacianEig_nonneg
    (i₀ := (0 : Fin n → ℤ)) (νMin := 1) zero_lt_one
    (fun ξ hξ => one_le_torusLaplacianEig_of_ne_zero hξ)
    (torusVectorFieldMultiplier α) le_rfl (le_rfl : (1 : ℝ) ≤ 1) (Or.inl rfl)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one] at hmult'
  have hsym : (torusVectorFieldMultiplier α).symbol = torusVectorFieldSymbol α := by
    unfold torusVectorFieldMultiplier; rfl
  simp only [← hsym]
  simp_rw [ge_iff_le] at hmult'
  rw [hmult']
  constructor
  · rintro ⟨c, q, rfl⟩
    by_cases hc0 : c = 0
    · refine ⟨1, zero_lt_one, fun ξ hσ => ?_⟩
      exfalso
      apply hσ
      rw [show (torusVectorFieldMultiplier (fun j => c * (q j : ℝ))).symbol =
            torusVectorFieldSymbol (fun j => c * (q j : ℝ)) by
            unfold torusVectorFieldMultiplier; rfl,
        torusVectorFieldSymbol_eq_zero_iff]
      simp [hc0]
    · let D : ℕ := ∏ j : Fin n, (q j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => (q j).den_pos
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      let k : Fin n → ℕ := fun j => D / (q j).den
      let p : Fin n → ℤ := fun j => (q j).num * (k j : ℤ)
      have hp_eq : ∀ j : Fin n, (q j : ℝ) = (p j : ℝ) / (D : ℝ) := by
        intro j
        have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hD_split : (D : ℝ) = ((q j).den : ℝ) * ((k j : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        have hdiv_ne : ((k j : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (q j).den_pos).ne'
        have hp_j : (p j : ℝ) = ((q j).num : ℝ) * ((k j : ℕ) : ℝ) := by
          dsimp [p]
          rw [Int.cast_mul, Int.cast_natCast]
        rw [Rat.cast_def, hD_split, hp_j, mul_div_mul_right _ _ hdiv_ne]
      refine ⟨|c| / (D : ℝ), div_pos (abs_pos.mpr hc0) (Nat.cast_pos.mpr hD_pos), fun ξ hσ => ?_⟩
      have hsym_cq : (torusVectorFieldMultiplier (fun j => c * (q j : ℝ))).symbol =
          torusVectorFieldSymbol (fun j => c * (q j : ℝ)) := by
        unfold torusVectorFieldMultiplier; rfl
      have hinner_ne : ∑ j : Fin n, (c * (q j : ℝ)) * (ξ j : ℝ) ≠ 0 := by
        rw [hsym_cq] at hσ
        exact mt (torusVectorFieldSymbol_eq_zero_iff (fun j => c * (q j : ℝ)) ξ).mpr hσ
      rw [hsym_cq, smallestPosSingularValue_torusVectorFieldSymbol _ ξ hinner_ne]
      have hsum_int : ∑ j : Fin n, (c * (q j : ℝ)) * (ξ j : ℝ) =
          (c / (D : ℝ)) * ((∑ j : Fin n, p j * ξ j : ℤ) : ℝ) := by
        simp only [hp_eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum_int] at hinner_ne ⊢
      rw [abs_mul, abs_div, Nat.abs_cast]
      have hint_ne : ∑ j : Fin n, p j * ξ j ≠ 0 := by
        intro h0
        apply hinner_ne
        simp [h0]
      have hint_ge1 : (1 : ℝ) ≤ |((∑ j : Fin n, p j * ξ j : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hint_ne
      calc |c| / (D : ℝ) * laplacianWeight (torusLaplacianEig ξ) ^ (-0 : ℝ)
          = |c| / (D : ℝ) := by simp
        _ = (|c| / (D : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (|c| / (D : ℝ)) * |((∑ j : Fin n, p j * ξ j : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_left hint_ge1 (by positivity)
  · rintro ⟨C, hC, hα⟩
    by_cases hα0 : α = 0
    · exact ⟨0, 0, by ext j; simp [hα0]⟩
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα0
      have hrat : ∀ j : Fin n, ∃ r : ℚ, α j / α j₀ = (r : ℝ) := by
        intro j
        by_contra hirr
        have hirr' : Irrational (α j / α j₀) := fun ⟨r, hr⟩ => hirr ⟨r, hr.symm⟩
        have hinf := Real.infinite_setOf_mul_abs_mul_sub_round_le_one (α j / α j₀)
        have hfin_small : {q : ℕ | 0 < q ∧
            (q : ℝ) * |(q : ℝ) * (α j / α j₀) - round ((q : ℝ) * (α j / α j₀))| ≤ 1 ∧
            (q : ℝ) ≤ |α j₀| / C}.Finite := by
          refine Set.Finite.subset (Set.finite_Iic ⌊|α j₀| / C⌋₊) ?_
          intro q ⟨_, _, hq⟩
          exact Nat.le_floor hq
        obtain ⟨q, ⟨hq_pos, hq_dir⟩, hq_gt⟩ := (hinf.sdiff hfin_small).nonempty
        simp only [Set.mem_ofPred_eq, not_and, not_le] at hq_gt
        have hq_large : |α j₀| / C < (q : ℝ) := hq_gt hq_pos hq_dir
        let p : ℤ := round ((q : ℝ) * (α j / α j₀))
        have hj_ne_j₀ : j ≠ j₀ := by
          rintro rfl
          apply hirr
          exact ⟨1, by simp [div_self hj₀]⟩
        let ξ : Fin n → ℤ := Pi.single j (q : ℤ) + Pi.single j₀ (-p)
        have hsum_val : ∑ k : Fin n, α k * (ξ k : ℝ) =
            α j₀ * ((q : ℝ) * (α j / α j₀) - (p : ℝ)) := by
          simp only [ξ, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib,
            Pi.single_apply, Int.cast_ite, Int.cast_natCast, Int.cast_neg, Int.cast_zero,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [mul_sub, ← mul_assoc, mul_comm (α j₀) (q : ℝ), mul_assoc,
            mul_div_cancel₀ _ hj₀]
          ring
        have hdiff_ne : (q : ℝ) * (α j / α j₀) - (p : ℝ) ≠ 0 := by
          intro h0
          apply hirr
          have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
          have hq_mul : (q : ℝ) * (α j / α j₀) = (p : ℝ) := sub_eq_zero.mp h0
          refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
          push_cast
          rw [eq_div_iff hq_ne, mul_comm]
          exact hq_mul
        have hinner_ne : ∑ k : Fin n, α k * (ξ k : ℝ) ≠ 0 := by
          rw [hsum_val]
          exact mul_ne_zero hj₀ hdiff_ne
        have hsym : (torusVectorFieldMultiplier α).symbol = torusVectorFieldSymbol α := by
          unfold torusVectorFieldMultiplier; rfl
        have hσ_ne : (torusVectorFieldMultiplier α).symbol ξ ≠ 0 := by
          rw [hsym]
          exact mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mp hinner_ne
        have hlow := hα ξ hσ_ne
        rw [hsym, smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner_ne,
          hsum_val, abs_mul] at hlow
        have hq_pos' : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
        have h1 : |α j₀| < C * (q : ℝ) := ((div_lt_iff₀ hC).mp hq_large).trans_eq (mul_comm _ _)
        have h2 : (q : ℝ) * (|α j₀| * |(q : ℝ) * (α j / α j₀) - (p : ℝ)|) ≤ |α j₀| := by
          calc (q : ℝ) * (|α j₀| * |(q : ℝ) * (α j / α j₀) - (p : ℝ)|)
              = |α j₀| * ((q : ℝ) * |(q : ℝ) * (α j / α j₀) - (p : ℝ)|) := by ring
            _ ≤ |α j₀| * 1 := mul_le_mul_of_nonneg_left hq_dir (abs_nonneg _)
            _ = |α j₀| := mul_one _
        have hlow' : C ≤ |α j₀| * |(q : ℝ) * (α j / α j₀) - (p : ℝ)| := by
          simpa using hlow
        have h3 : C * (q : ℝ) ≤ (q : ℝ) * (|α j₀| * |(q : ℝ) * (α j / α j₀) - (p : ℝ)|) :=
          (mul_comm C (q : ℝ)).le.trans (mul_le_mul_of_nonneg_left hlow' hq_pos'.le)
        exact False.elim (not_lt_of_ge (h3.trans h2) h1)
      choose q hq using hrat
      refine ⟨α j₀, q, funext fun j => ?_⟩
      rw [← hq j, mul_div_cancel₀ _ hj₀]

/-- **Corollary 3.10, uncountability**:
For `n \ge 1`, `\mathcal{B}_1` is uncountable. -/
theorem coro_rational_uncountable {n : ℕ} (hn : 1 ≤ n) :
    ¬ (rationalDirectionSet n).Countable := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hmem : ∀ t ∈ Set.Ioi (0 : ℝ), (fun _ : Fin n => t) ∈ rationalDirectionSet n :=
    fun t _ => ⟨t, fun _ => 1, by ext j; simp⟩
  intro hcount
  have hinj : Function.Injective (fun t : ℝ => (fun _ : Fin n => Real.exp t)) := fun s t hst =>
    Real.exp_injective (congrFun hst ⟨0, hn⟩)
  have himg : ((fun t : ℝ => (fun _ : Fin n => Real.exp t)) '' Set.univ).Countable := by
    rw [Set.image_univ]
    exact hcount.mono (Set.range_subset_iff.mpr fun t => hmem _ (Real.exp_pos t))
  exact Set.not_countable_univ (Set.countable_of_injective_of_countable_image hinj.injOn himg)

/-- **Corollary 3.10, Lebesgue nullity**:
For `n \ge 2`, `\mathcal{B}_1` has Lebesgue measure zero in `\mathbb{R}^n`. -/
theorem coro_rational_measure_zero {n : ℕ} (hn : 2 ≤ n) :
    volume (rationalDirectionSet n) = 0 := by
  have hsub : rationalDirectionSet n ⊆
      ⋃ q : Fin n → ℚ, (Submodule.span ℝ ({fun j : Fin n => (q j : ℝ)} : Set (Fin n → ℝ)) :
        Set (Fin n → ℝ)) := by
    rintro α ⟨c, q, rfl⟩
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro q
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({fun j : Fin n => (q j : ℝ)} :
      Set (Fin n → ℝ))) ≤ 1 :=
    (finrank_span_le_card _).trans (by simp)
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfin_span
  omega

end TorusRational

end Papers.arxiv_2510_05409
