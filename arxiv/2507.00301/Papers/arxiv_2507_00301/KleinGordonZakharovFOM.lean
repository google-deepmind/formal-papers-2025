module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Juan Diego Draxl Giannoni,
   Boris Kramer, "Structure-preserving Lift & Learn: Scientific machine learning for nonlinear
   conservative partial differential equations", arXiv:2507.00301 (v2),
   https://arxiv.org/abs/2507.00301. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
import Papers.arxiv_2507_00301.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linter.Style

/-!
# Two-Dimensional Klein–Gordon–Zakharov FOM and Quadratic Lifted FOM

This module formalizes the coupled non-canonical Klein–Gordon–Zakharov (KGZ) space-discretized
full-order model and its seven-block quadratic lifted FOM from `arXiv:2507.00301v2`:
- Benchmark two-soliton initial profile (`kgzBenchmarkInit`), six-block KGZ FOM
  (`IsKGZFOMTrajectoryOn`), weighted and unweighted block matrices (`kgzBlockMatrix`,
  `kgzPrintedBlockMatrix`), conservation of `kgzFOMEnergy`, and residual derivative of
  `kgzPrintedFOMEnergy`.
- Seven-block quadratic lifted KGZ FOM (`IsKGZLiftedFOMTrajectoryOn`), conservation of
  `kgzLiftedFOMEnergy`, and bidirectional equivalence with the six-block nonlinear FOM on the
  lifting manifold `w = q₁² + q₂²`.
- Closed-form 2D periodic trajectory on `ZMod 2 × ZMod 2` (`-Matrix.periodicLaplacian2D 2`) proving
  `kgzFOMEnergy = kgzLiftedFOMEnergy = 8` while `kgzPrintedFOMEnergy` and `kgzPrintedLiftedEnergy`
  equal `4 + 4 tanh⁴ t` and strictly vary between `t = 0` and `t = 1`.

## Main declarations
- `Papers.arxiv_2507_00301.IsKGZFOMTrajectoryOn`
- `Papers.arxiv_2507_00301.kgzFOMEnergy_conserved`
- `Papers.arxiv_2507_00301.IsKGZLiftedFOMTrajectoryOn`
- `Papers.arxiv_2507_00301.kgzLiftedFOMEnergy_conserved`
- `Papers.arxiv_2507_00301.isKGZLiftedFOMTrajectoryOn_iff_fom_of_isOpen`
- `Papers.arxiv_2507_00301.kgzPrintedFOMEnergy_kgzSoliton_one_ne_zero`
- `Papers.arxiv_2507_00301.kgzPrintedLiftedEnergy_kgzSoliton_one_ne_zero`

## Source correspondence
- `main.tex` (`arXiv:2507.00301v2`), Section 4.3 (lines 935–955 for the KGZ energy expressions):
  coupled 2D KGZ PDEs, six-block nonlinear FOM, and seven-block quadratic lifted FOM.

## Formalization notes
In `main.tex` Section 4.3 (lines 935–955, `arXiv:2507.00301v2`),
`M = blkdiag(I_n - D, I_n - D, I_n, I_n, -D, I_n)` inside `(1/2) yᵀ M y` omits the factor `2` on
`(q₁, q₂, p₁, p₂)` relative to the conserved KGZ energy of Guo & Zhuang (2023) (`kgzBlockMatrix`).
Both matrices are formalized here, with conservation proved for `kgzBlockMatrix` and an explicit 2D
periodic counterexample proved on `ZMod 2 × ZMod 2` for `kgzPrintedBlockMatrix`.
-/

namespace Papers.arxiv_2507_00301

open Matrix
open scoped BigOperators

public section

private lemma blockDiagonal_mulVec_pack {ι α o : Type*} [Fintype α] [Fintype o] [DecidableEq o]
    (B : o → Matrix ι α ℝ) (v : o → α → ℝ) : (Matrix.blockDiagonal B *ᵥ fun p : α × o ↦ v p.2 p.1) =
      fun p : ι × o ↦ (B p.2 *ᵥ v p.2) p.1 := by
  ext ⟨i, k⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, ite_mul, zero_mul]; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]

private lemma dotProduct_blockDiagonal_mulVec_pack {ι o : Type*} [Fintype ι] [Fintype o]
    [DecidableEq o] (B : o → Matrix ι ι ℝ) (u v : o → ι → ℝ) :
    (fun p : ι × o ↦ u p.2 p.1) ⬝ᵥ (Matrix.blockDiagonal B *ᵥ fun p : ι × o ↦ v p.2 p.1) =
      ∑ k : o, u k ⬝ᵥ (B k *ᵥ v k) := by
  rw [blockDiagonal_mulVec_pack]; simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ v τ) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  simpa only [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i (_ : i ∈ _) ↦
    (hasDerivAt_pi.mp hu i).fun_mul (hasDerivAt_pi.mp hv i)

private lemma hasDerivAt_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) {u : ℝ → ι → ℝ}
    {u' : ι → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) : HasDerivAt (fun τ ↦ A *ᵥ u τ) (A *ᵥ u') t :=
  hasDerivAt_pi.mpr fun k ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hasDerivAt_pi.mp hu i).const_mul (A k i)

private lemma hasDerivAt_quadForm_symm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ (A *ᵥ u τ)) (2 * (u' ⬝ᵥ (A *ᵥ u t))) t := by
  refine (hasDerivAt_dotProduct hu (hasDerivAt_mulVec A hu)).congr_deriv ?_
  rw [Matrix.dotProduct_mulVec (u t), ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]; ring

private lemma hasDerivAt_dotProduct_self {ι : Type*} [Fintype ι] {u : ℝ → ι → ℝ} {u' : ι → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) : HasDerivAt (fun τ ↦ u τ ⬝ᵥ u τ) (2 * (u' ⬝ᵥ u t)) t := by
  refine (hasDerivAt_dotProduct hu hu).congr_deriv ?_; rw [dotProduct_comm (u t) u']; ring

private lemma hasDerivAt_sq_add_sq {ι : Type*} {q₁ q₂ : ℝ → ι → ℝ} {p₁ p₂ : ι → ℝ} {t : ℝ}
    (hq₁ : HasDerivAt q₁ p₁ t) (hq₂ : HasDerivAt q₂ p₂ t) :
    HasDerivAt (fun τ ↦ q₁ τ ^ 2 + q₂ τ ^ 2) ((2 : ℝ) • (q₁ t * p₁) + (2 : ℝ) • (q₂ t * p₂)) t :=
  hasDerivAt_pi.mpr fun i ↦ by
    simpa only [Pi.add_apply, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using
      (((hasDerivAt_pi.mp hq₁ i).fun_pow 2).congr_deriv (by ring : 2 * q₁ t i ^ 1 * p₁ i =
        2 * (q₁ t i * p₁ i))).fun_add (((hasDerivAt_pi.mp hq₂ i).fun_pow 2).congr_deriv
          (by ring : 2 * q₂ t i ^ 1 * p₂ i = 2 * (q₂ t i * p₂ i)))

private lemma eq_of_hasDerivAt_zero_on {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {s : Set ℝ} (hs : Convex ℝ s) (hf : ∀ t ∈ s, HasDerivAt f 0 t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ := by
  simpa [sub_eq_zero] using hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ (0 : G))
    (C := 0) (fun t ht ↦ (hf t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₂ ht₁

/-! ### Coupled 6-Block Non-Canonical KGZ FOM and 7-Block Quadratic Lifted FOM -/

/-- Two-soliton benchmark initial profile `sech(-(x - 2)² - y²) + sech(-x² - (y - 2)²)` on `ℝ²`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzBenchmarkInit (x y : ℝ) : ℝ :=
  1 / Real.cosh (-(x - 2) ^ 2 - y ^ 2) + 1 / Real.cosh (-x ^ 2 - (y - 2) ^ 2)
theorem kgzBenchmarkInit_def (x y : ℝ) : kgzBenchmarkInit x y =
    1 / Real.cosh (-(x - 2) ^ 2 - y ^ 2) + 1 / Real.cosh (-x ^ 2 - (y - 2) ^ 2) := by rfl

/-- Strict positivity of `kgzBenchmarkInit` on `ℝ²`. -/
theorem kgzBenchmarkInit_pos (x y : ℝ) : 0 < kgzBenchmarkInit x y := by
  rw [kgzBenchmarkInit_def]
  exact add_pos (one_div_pos.mpr (Real.cosh_pos _)) (one_div_pos.mpr (Real.cosh_pos _))

/-- Six-block packed state vector `y = [q₁ᵀ, q₂ᵀ, p₁ᵀ, p₂ᵀ, φ_potᵀ, φ_ionᵀ]ᵀ` on `ι × Fin 6`. -/
@[nolint defsWithUnderscore]
def kgzPackState {ι : Type*} (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) : ι × Fin 6 → ℝ :=
  fun p ↦ (![q₁, q₂, p₁, p₂, φ_pot, φ_ion] p.2) p.1
theorem kgzPackState_def {ι : Type*} (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) :
    kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion = fun p ↦ (![q₁, q₂, p₁, p₂, φ_pot, φ_ion] p.2) p.1 := by
  rfl

/-- Unweighted six-block diagonal matrix `blkdiag(1 - D, 1 - D, 1, 1, -D, 1)`. -/
@[nolint defsWithUnderscore]
def kgzPrintedBlockMatrix {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) :
    Matrix (ι × Fin 6) (ι × Fin 6) ℝ := Matrix.blockDiagonal ![1 - D, 1 - D, 1, 1, -D, 1]
theorem kgzPrintedBlockMatrix_def {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) :
    kgzPrintedBlockMatrix D = Matrix.blockDiagonal ![1 - D, 1 - D, 1, 1, -D, 1] := by rfl

/-- Weight-corrected six-block matrix `blkdiag(2 • (1 - D), 2 • (1 - D), 2 • 1, 2 • 1, -D, 1)`. -/
@[nolint defsWithUnderscore]
def kgzBlockMatrix {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) :
    Matrix (ι × Fin 6) (ι × Fin 6) ℝ :=
  Matrix.blockDiagonal ![(2 : ℝ) • (1 - D), (2 : ℝ) • (1 - D), (2 : ℝ) • 1, (2 : ℝ) • 1, -D, 1]
theorem kgzBlockMatrix_def {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) : kgzBlockMatrix D =
    Matrix.blockDiagonal
      ![(2 : ℝ) • (1 - D), (2 : ℝ) • (1 - D), (2 : ℝ) • 1, (2 : ℝ) • 1, -D, 1] := by rfl

section FOMTrajectories
variable {ι : Type*} [Fintype ι]

/-- Trajectory predicate for the six-block space-discretized Klein–Gordon–Zakharov FOM. -/
@[nolint defsWithUnderscore]
def IsKGZFOMTrajectoryOn (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion : ℝ → ι → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt q₁ (p₁ t) t ∧ HasDerivAt q₂ (p₂ t) t ∧
    HasDerivAt p₁ (D *ᵥ q₁ t - q₁ t - φ_ion t * q₁ t - (q₁ t ^ 2 + q₂ t ^ 2) * q₁ t) t ∧
    HasDerivAt p₂ (D *ᵥ q₂ t - q₂ t - φ_ion t * q₂ t - (q₁ t ^ 2 + q₂ t ^ 2) * q₂ t) t ∧
    HasDerivAt φ_pot (φ_ion t + (q₁ t ^ 2 + q₂ t ^ 2)) t ∧ HasDerivAt φ_ion (D *ᵥ φ_pot t) t
@[simp] theorem isKGZFOMTrajectoryOn_iff (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion : ℝ → ι → ℝ)
    (s : Set ℝ) : IsKGZFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion s ↔ ∀ t ∈ s,
      HasDerivAt q₁ (p₁ t) t ∧ HasDerivAt q₂ (p₂ t) t ∧
      HasDerivAt p₁ (D *ᵥ q₁ t - q₁ t - φ_ion t * q₁ t - (q₁ t ^ 2 + q₂ t ^ 2) * q₁ t) t ∧
      HasDerivAt p₂ (D *ᵥ q₂ t - q₂ t - φ_ion t * q₂ t - (q₁ t ^ 2 + q₂ t ^ 2) * q₂ t) t ∧
      HasDerivAt φ_pot (φ_ion t + (q₁ t ^ 2 + q₂ t ^ 2)) t ∧
      HasDerivAt φ_ion (D *ᵥ φ_pot t) t := by rfl

/-- Trajectory predicate for the seven-block quadratic lifted Klein–Gordon–Zakharov FOM. -/
@[nolint defsWithUnderscore]
def IsKGZLiftedFOMTrajectoryOn (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion w : ℝ → ι → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt q₁ (p₁ t) t ∧ HasDerivAt q₂ (p₂ t) t ∧
    HasDerivAt p₁ (D *ᵥ q₁ t - q₁ t - φ_ion t * q₁ t - w t * q₁ t) t ∧
    HasDerivAt p₂ (D *ᵥ q₂ t - q₂ t - φ_ion t * q₂ t - w t * q₂ t) t ∧
    HasDerivAt φ_pot (φ_ion t + w t) t ∧ HasDerivAt φ_ion (D *ᵥ φ_pot t) t ∧
    HasDerivAt w ((2 : ℝ) • (q₁ t * p₁ t) + (2 : ℝ) • (q₂ t * p₂ t)) t
@[simp] theorem isKGZLiftedFOMTrajectoryOn_iff (D : Matrix ι ι ℝ)
    (q₁ q₂ p₁ p₂ φ_pot φ_ion w : ℝ → ι → ℝ) (s : Set ℝ) :
    IsKGZLiftedFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion w s ↔ ∀ t ∈ s,
      HasDerivAt q₁ (p₁ t) t ∧ HasDerivAt q₂ (p₂ t) t ∧
      HasDerivAt p₁ (D *ᵥ q₁ t - q₁ t - φ_ion t * q₁ t - w t * q₁ t) t ∧
      HasDerivAt p₂ (D *ᵥ q₂ t - q₂ t - φ_ion t * q₂ t - w t * q₂ t) t ∧
      HasDerivAt φ_pot (φ_ion t + w t) t ∧ HasDerivAt φ_ion (D *ᵥ φ_pot t) t ∧
      HasDerivAt w ((2 : ℝ) • (q₁ t * p₁ t) + (2 : ℝ) • (q₂ t * p₂ t)) t := by rfl

/-- Lifting a six-block KGZ FOM solution via `w = q₁² + q₂²` yields a lifted KGZ FOM trajectory. -/
theorem isKGZLiftedFOMTrajectoryOn_of_fom {D : Matrix ι ι ℝ} {q₁ q₂ p₁ p₂ φ_pot φ_ion : ℝ → ι → ℝ}
    {s : Set ℝ} (hfom : IsKGZFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion s) :
    IsKGZLiftedFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion (fun t ↦ q₁ t ^ 2 + q₂ t ^ 2) s := by
  intro t ht; obtain ⟨hq₁, hq₂, hp₁, hp₂, hφ_pot, hφ_ion⟩ := hfom t ht
  exact ⟨hq₁, hq₂, hp₁, hp₂, hφ_pot, hφ_ion, hasDerivAt_sq_add_sq hq₁ hq₂⟩

/-- Any lifted KGZ FOM trajectory on convex `s` initialized on `w = q₁² + q₂²` solves the nonlinear
KGZ FOM and satisfies `w(t) = q₁(t)² + q₂(t)²` throughout `s`. -/
theorem isKGZFOMTrajectoryOn_of_lifted {D : Matrix ι ι ℝ} {q₁ q₂ p₁ p₂ φ_pot φ_ion w : ℝ → ι → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hlift : IsKGZLiftedFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion w s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hw₀ : w t₀ = q₁ t₀ ^ 2 + q₂ t₀ ^ 2) :
    IsKGZFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion s ∧ ∀ t ∈ s, w t = q₁ t ^ 2 + q₂ t ^ 2 := by
  have hinv : ∀ t ∈ s, w t = q₁ t ^ 2 + q₂ t ^ 2 := fun t ht ↦ by
    have h0 : ∀ τ ∈ s, HasDerivAt (fun r ↦ w r - (q₁ r ^ 2 + q₂ r ^ 2)) 0 τ := fun τ hτ ↦ by
      obtain ⟨hq₁, hq₂, _, _, _, _, hw⟩ := hlift τ hτ
      simpa only [sub_self] using hw.fun_sub (hasDerivAt_sq_add_sq hq₁ hq₂)
    have heq := eq_of_hasDerivAt_zero_on hs h0 ht ht₀; rw [hw₀, sub_self] at heq
    exact sub_eq_zero.mp heq
  refine ⟨fun t ht ↦ ?_, hinv⟩; obtain ⟨hq₁, hq₂, hp₁, hp₂, hφ_pot, hφ_ion, _⟩ := hlift t ht
  rw [hinv t ht] at hp₁ hp₂ hφ_pot; exact ⟨hq₁, hq₂, hp₁, hp₂, hφ_pot, hφ_ion⟩

/-- Exact bidirectional lifting equivalence on any open convex time interval `s` containing `t₀`. -/
theorem isKGZLiftedFOMTrajectoryOn_iff_fom_of_isOpen {D : Matrix ι ι ℝ}
    {q₁ q₂ p₁ p₂ φ_pot φ_ion w : ℝ → ι → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    IsKGZLiftedFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion w s ∧ w t₀ = q₁ t₀ ^ 2 + q₂ t₀ ^ 2 ↔
      IsKGZFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion s ∧ ∀ t ∈ s, w t = q₁ t ^ 2 + q₂ t ^ 2 := by
  refine ⟨fun ⟨hlift, hw₀⟩ ↦ isKGZFOMTrajectoryOn_of_lifted hs_conv hlift ht₀ hw₀,
    fun ⟨hfom, hw⟩ ↦ ⟨fun t ht ↦ ?_, hw t₀ ht₀⟩⟩
  obtain ⟨hq₁, hq₂, hp₁, hp₂, hφ_pot, hφ_ion⟩ := hfom t ht; rw [← hw t ht] at hp₁ hp₂ hφ_pot
  exact ⟨hq₁, hq₂, hp₁, hp₂, hφ_pot, hφ_ion, (hasDerivAt_sq_add_sq hq₁ hq₂).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hs_open.mem_nhds ht) fun τ hτ ↦ hw τ hτ)⟩
end FOMTrajectories

section FOMEnergies
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Space-discretized KGZ energy functional with the unweighted matrix `kgzPrintedBlockMatrix D`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzPrintedFOMEnergy (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) : ℝ :=
  let y := kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion
  (1 / 2 : ℝ) * (y ⬝ᵥ (kgzPrintedBlockMatrix D *ᵥ y)) + φ_ion ⬝ᵥ (q₁ ^ 2 + q₂ ^ 2) +
    ∑ i : ι, (1 / 2 : ℝ) * (q₁ i ^ 2 + q₂ i ^ 2) ^ 2
theorem kgzPrintedFOMEnergy_def (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) :
    kgzPrintedFOMEnergy D q₁ q₂ p₁ p₂ φ_pot φ_ion =
      (1 / 2 : ℝ) * (kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion ⬝ᵥ
        (kgzPrintedBlockMatrix D *ᵥ kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion)) +
      φ_ion ⬝ᵥ (q₁ ^ 2 + q₂ ^ 2) + ∑ i : ι, (1 / 2 : ℝ) * (q₁ i ^ 2 + q₂ i ^ 2) ^ 2 := by rfl

/-- Conserved space-discretized nonlinear energy of the coupled Klein–Gordon–Zakharov FOM. -/
@[nolint defsWithUnderscore]
noncomputable def kgzFOMEnergy (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) : ℝ :=
  let y := kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion
  (1 / 2 : ℝ) * (y ⬝ᵥ (kgzBlockMatrix D *ᵥ y)) + φ_ion ⬝ᵥ (q₁ ^ 2 + q₂ ^ 2) +
    ∑ i : ι, (1 / 2 : ℝ) * (q₁ i ^ 2 + q₂ i ^ 2) ^ 2
theorem kgzFOMEnergy_def (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) :
    kgzFOMEnergy D q₁ q₂ p₁ p₂ φ_pot φ_ion =
      (1 / 2 : ℝ) * (kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion ⬝ᵥ
        (kgzBlockMatrix D *ᵥ kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion)) +
      φ_ion ⬝ᵥ (q₁ ^ 2 + q₂ ^ 2) + ∑ i : ι, (1 / 2 : ℝ) * (q₁ i ^ 2 + q₂ i ^ 2) ^ 2 := by rfl

/-- Conserved quadratic lifted energy of the seven-block lifted KGZ FOM. -/
@[nolint defsWithUnderscore]
noncomputable def kgzLiftedFOMEnergy (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion w : ι → ℝ) : ℝ :=
  let y := kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion
  (1 / 2 : ℝ) * (y ⬝ᵥ (kgzBlockMatrix D *ᵥ y)) + φ_ion ⬝ᵥ w + (1 / 2 : ℝ) * (w ⬝ᵥ w)
theorem kgzLiftedFOMEnergy_def (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion w : ι → ℝ) :
    kgzLiftedFOMEnergy D q₁ q₂ p₁ p₂ φ_pot φ_ion w =
      (1 / 2 : ℝ) * (kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion ⬝ᵥ
        (kgzBlockMatrix D *ᵥ kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion)) +
      φ_ion ⬝ᵥ w + (1 / 2 : ℝ) * (w ⬝ᵥ w) := by rfl

/-- Unweighted quadratic lifted energy evaluated with `kgzPrintedBlockMatrix D`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzPrintedLiftedEnergy (D : Matrix ι ι ℝ)
    (q₁ q₂ p₁ p₂ φ_pot φ_ion w : ι → ℝ) : ℝ :=
  let y := kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion
  (1 / 2 : ℝ) * (y ⬝ᵥ (kgzPrintedBlockMatrix D *ᵥ y)) + φ_ion ⬝ᵥ w + (1 / 2 : ℝ) * (w ⬝ᵥ w)
theorem kgzPrintedLiftedEnergy_def (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion w : ι → ℝ) :
    kgzPrintedLiftedEnergy D q₁ q₂ p₁ p₂ φ_pot φ_ion w =
      (1 / 2 : ℝ) * (kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion ⬝ᵥ
        (kgzPrintedBlockMatrix D *ᵥ kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion)) +
      φ_ion ⬝ᵥ w + (1 / 2 : ℝ) * (w ⬝ᵥ w) := by rfl

/-- Blockwise expansion of the weighted quadratic form `(1/2) yᵀ (kgzBlockMatrix D) y`. -/
theorem dotProduct_kgzBlockMatrix (D : Matrix ι ι ℝ) (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) :
    (1 / 2 : ℝ) * (kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion ⬝ᵥ
        (kgzBlockMatrix D *ᵥ kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion)) =
      q₁ ⬝ᵥ ((1 - D) *ᵥ q₁) + q₂ ⬝ᵥ ((1 - D) *ᵥ q₂) + p₁ ⬝ᵥ p₁ + p₂ ⬝ᵥ p₂ -
        (1 / 2 : ℝ) * (φ_pot ⬝ᵥ (D *ᵥ φ_pot)) + (1 / 2 : ℝ) * (φ_ion ⬝ᵥ φ_ion) := by
  rw [kgzPackState_def, kgzBlockMatrix_def, dotProduct_blockDiagonal_mulVec_pack, Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.neg_mulVec, dotProduct_smul, dotProduct_neg, smul_eq_mul]; ring

private lemma dotProduct_kgzPrintedBlockMatrix (D : Matrix ι ι ℝ)
    (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) :
    (1 / 2 : ℝ) * (kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion ⬝ᵥ
        (kgzPrintedBlockMatrix D *ᵥ kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion)) =
      (1 / 2 : ℝ) * (kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion ⬝ᵥ
        (kgzBlockMatrix D *ᵥ kgzPackState q₁ q₂ p₁ p₂ φ_pot φ_ion)) -
      (1 / 2 : ℝ) * (q₁ ⬝ᵥ ((1 - D) *ᵥ q₁) + q₂ ⬝ᵥ ((1 - D) *ᵥ q₂) + p₁ ⬝ᵥ p₁ + p₂ ⬝ᵥ p₂) := by
  rw [dotProduct_kgzBlockMatrix, kgzPackState_def, kgzPrintedBlockMatrix_def,
    dotProduct_blockDiagonal_mulVec_pack, Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_mulVec,
    Matrix.neg_mulVec, dotProduct_neg]; ring

private lemma hasDerivAt_kgzWaveBlocks {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q₁ q₂ p₁ p₂ w : ℝ → ι → ℝ} {φ_ion_t : ι → ℝ} {t : ℝ}
    (hq₁ : HasDerivAt q₁ (p₁ t) t) (hq₂ : HasDerivAt q₂ (p₂ t) t)
    (hp₁ : HasDerivAt p₁ (D *ᵥ q₁ t - q₁ t - φ_ion_t * q₁ t - w t * q₁ t) t)
    (hp₂ : HasDerivAt p₂ (D *ᵥ q₂ t - q₂ t - φ_ion_t * q₂ t - w t * q₂ t) t) :
    HasDerivAt (fun τ ↦ q₁ τ ⬝ᵥ ((1 - D) *ᵥ q₁ τ) + q₂ τ ⬝ᵥ ((1 - D) *ᵥ q₂ τ) +
      p₁ τ ⬝ᵥ p₁ τ + p₂ τ ⬝ᵥ p₂ τ) (-2 * ((φ_ion_t + w t) ⬝ᵥ (q₁ t * p₁ t + q₂ t * p₂ t))) t := by
  have h1D : (1 - D).IsSymm := Matrix.isSymm_one.sub hD
  refine ((((hasDerivAt_quadForm_symm h1D hq₁).fun_add (hasDerivAt_quadForm_symm h1D hq₂)).fun_add
    (hasDerivAt_dotProduct_self hp₁)).fun_add (hasDerivAt_dotProduct_self hp₂)).congr_deriv ?_
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On `w = q₁² + q₂²`, `kgzLiftedFOMEnergy` equals `kgzFOMEnergy`. -/
@[simp] theorem kgzLiftedFOMEnergy_quadratic_manifold (D : Matrix ι ι ℝ)
    (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) :
    kgzLiftedFOMEnergy D q₁ q₂ p₁ p₂ φ_pot φ_ion (q₁ ^ 2 + q₂ ^ 2) =
      kgzFOMEnergy D q₁ q₂ p₁ p₂ φ_pot φ_ion := by
  rw [kgzLiftedFOMEnergy_def, kgzFOMEnergy_def]; congr 1
  simp only [dotProduct, Pi.add_apply, Pi.pow_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On `w = q₁² + q₂²`, `kgzPrintedLiftedEnergy` equals `kgzPrintedFOMEnergy`. -/
@[simp] theorem kgzPrintedLiftedEnergy_quadratic_manifold (D : Matrix ι ι ℝ)
    (q₁ q₂ p₁ p₂ φ_pot φ_ion : ι → ℝ) :
    kgzPrintedLiftedEnergy D q₁ q₂ p₁ p₂ φ_pot φ_ion (q₁ ^ 2 + q₂ ^ 2) =
      kgzPrintedFOMEnergy D q₁ q₂ p₁ p₂ φ_pot φ_ion := by
  rw [kgzPrintedLiftedEnergy_def, kgzPrintedFOMEnergy_def]; congr 1
  simp only [dotProduct, Pi.add_apply, Pi.pow_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Vanishing time derivative of `kgzLiftedFOMEnergy` along lifted KGZ trajectories (`D.IsSymm`). -/
theorem hasDerivAt_kgzLiftedFOMEnergy_zero {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q₁ q₂ p₁ p₂ φ_pot φ_ion w : ℝ → ι → ℝ} {s : Set ℝ}
    (htraj : IsKGZLiftedFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion w s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt
      (fun τ ↦ kgzLiftedFOMEnergy D (q₁ τ) (q₂ τ) (p₁ τ) (p₂ τ) (φ_pot τ) (φ_ion τ) (w τ)) 0 t := by
  obtain ⟨hq₁, hq₂, hp₁, hp₂, hφ_pot, hφ_ion, hw⟩ := htraj t ht
  have heq : (fun τ ↦ kgzLiftedFOMEnergy D (q₁ τ) (q₂ τ) (p₁ τ) (p₂ τ) (φ_pot τ) (φ_ion τ) (w τ)) =
      fun τ ↦ (q₁ τ ⬝ᵥ ((1 - D) *ᵥ q₁ τ) + q₂ τ ⬝ᵥ ((1 - D) *ᵥ q₂ τ) + p₁ τ ⬝ᵥ p₁ τ +
        p₂ τ ⬝ᵥ p₂ τ) - (1 / 2 : ℝ) * (φ_pot τ ⬝ᵥ (D *ᵥ φ_pot τ)) +
        (1 / 2 : ℝ) * (φ_ion τ ⬝ᵥ φ_ion τ) + φ_ion τ ⬝ᵥ w τ + (1 / 2 : ℝ) * (w τ ⬝ᵥ w τ) := by
    ext τ; rw [kgzLiftedFOMEnergy_def, dotProduct_kgzBlockMatrix]
  rw [heq]; refine (((((hasDerivAt_kgzWaveBlocks hD hq₁ hq₂ hp₁ hp₂).fun_sub
    ((hasDerivAt_quadForm_symm hD hφ_pot).const_mul (1 / 2 : ℝ))).fun_add
    ((hasDerivAt_dotProduct_self hφ_ion).const_mul (1 / 2 : ℝ))).fun_add
    (hasDerivAt_dotProduct hφ_ion hw)).fun_add
    ((hasDerivAt_dotProduct_self hw).const_mul (1 / 2 : ℝ))).congr_deriv ?_
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- Exact conservation of `kgzLiftedFOMEnergy` on any convex time domain `s` when `D.IsSymm`. -/
theorem kgzLiftedFOMEnergy_conserved {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q₁ q₂ p₁ p₂ φ_pot φ_ion w : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (htraj : IsKGZLiftedFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion w s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    kgzLiftedFOMEnergy D (q₁ t₁) (q₂ t₁) (p₁ t₁) (p₂ t₁) (φ_pot t₁) (φ_ion t₁) (w t₁) =
      kgzLiftedFOMEnergy D (q₁ t₂) (q₂ t₂) (p₁ t₂) (p₂ t₂) (φ_pot t₂) (φ_ion t₂) (w t₂) :=
  eq_of_hasDerivAt_zero_on hs (fun _ ht ↦ hasDerivAt_kgzLiftedFOMEnergy_zero hD htraj ht) ht₁ ht₂

/-- Vanishing time derivative of `kgzFOMEnergy` along six-block KGZ trajectories (`D.IsSymm`). -/
theorem hasDerivAt_kgzFOMEnergy_zero {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q₁ q₂ p₁ p₂ φ_pot φ_ion : ℝ → ι → ℝ} {s : Set ℝ}
    (hfom : IsKGZFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ kgzFOMEnergy D (q₁ τ) (q₂ τ) (p₁ τ) (p₂ τ) (φ_pot τ) (φ_ion τ)) 0 t := by
  simpa only [kgzLiftedFOMEnergy_quadratic_manifold] using
    hasDerivAt_kgzLiftedFOMEnergy_zero hD (isKGZLiftedFOMTrajectoryOn_of_fom hfom) ht

/-- Exact conservation of `kgzFOMEnergy` on any convex time domain `s` when `D.IsSymm`. -/
theorem kgzFOMEnergy_conserved {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q₁ q₂ p₁ p₂ φ_pot φ_ion : ℝ → ι → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hfom : IsKGZFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    kgzFOMEnergy D (q₁ t₁) (q₂ t₁) (p₁ t₁) (p₂ t₁) (φ_pot t₁) (φ_ion t₁) =
      kgzFOMEnergy D (q₁ t₂) (q₂ t₂) (p₁ t₂) (p₂ t₂) (φ_pot t₂) (φ_ion t₂) :=
  eq_of_hasDerivAt_zero_on hs (fun _ ht ↦ hasDerivAt_kgzFOMEnergy_zero hD hfom ht) ht₁ ht₂

/-- Residual time derivative of `kgzPrintedFOMEnergy` along any six-block KGZ FOM trajectory. -/
theorem hasDerivAt_kgzPrintedFOMEnergy {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    {q₁ q₂ p₁ p₂ φ_pot φ_ion : ℝ → ι → ℝ} {s : Set ℝ}
    (hfom : IsKGZFOMTrajectoryOn D q₁ q₂ p₁ p₂ φ_pot φ_ion s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ kgzPrintedFOMEnergy D (q₁ τ) (q₂ τ) (p₁ τ) (p₂ τ) (φ_pot τ) (φ_ion τ))
      ((φ_ion t + (q₁ t ^ 2 + q₂ t ^ 2)) ⬝ᵥ (q₁ t * p₁ t + q₂ t * p₂ t)) t := by
  obtain ⟨hq₁, hq₂, hp₁, hp₂, _, _⟩ := hfom t ht
  have heq : (fun τ ↦ kgzPrintedFOMEnergy D (q₁ τ) (q₂ τ) (p₁ τ) (p₂ τ) (φ_pot τ) (φ_ion τ)) =
      fun τ ↦ kgzFOMEnergy D (q₁ τ) (q₂ τ) (p₁ τ) (p₂ τ) (φ_pot τ) (φ_ion τ) -
        (1 / 2 : ℝ) * (q₁ τ ⬝ᵥ ((1 - D) *ᵥ q₁ τ) + q₂ τ ⬝ᵥ ((1 - D) *ᵥ q₂ τ) +
          p₁ τ ⬝ᵥ p₁ τ + p₂ τ ⬝ᵥ p₂ τ) := by
    ext τ; rw [kgzPrintedFOMEnergy_def, kgzFOMEnergy_def, dotProduct_kgzPrintedBlockMatrix]; ring
  rw [heq]; exact ((hasDerivAt_kgzFOMEnergy_zero hD hfom ht).fun_sub
    ((hasDerivAt_kgzWaveBlocks (w := fun τ ↦ q₁ τ ^ 2 + q₂ τ ^ 2)
      hD hq₁ hq₂ hp₁ hp₂).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
end FOMEnergies

/-! ### Closed-Form 2D Periodic Disproof of the Unweighted Block Matrix -/

/-- Closed-form `q₁` component `√2 / cosh t` on `ZMod 2 × ZMod 2`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzSolitonQ1 (t : ℝ) (_ : ZMod 2 × ZMod 2) : ℝ := Real.sqrt 2 / Real.cosh t
/-- Closed-form `p₁` component `-√2 sinh t / cosh² t` on `ZMod 2 × ZMod 2`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzSolitonP1 (t : ℝ) (_ : ZMod 2 × ZMod 2) : ℝ :=
  -Real.sqrt 2 * Real.sinh t / Real.cosh t ^ 2
/-- Closed-form ion potential `-2 t + 2 tanh t` on `ZMod 2 × ZMod 2`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzSolitonPhiPot (t : ℝ) (_ : ZMod 2 × ZMod 2) : ℝ := -2 * t + 2 * Real.tanh t
/-- Closed-form ion density `-2` on `ZMod 2 × ZMod 2`. -/
@[nolint defsWithUnderscore]
def kgzSolitonPhiIon (_ : ℝ) (_ : ZMod 2 × ZMod 2) : ℝ := -2
/-- Closed-form lifted intensity `2 / cosh² t` on `ZMod 2 × ZMod 2`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzSolitonW (t : ℝ) (_ : ZMod 2 × ZMod 2) : ℝ := 2 / Real.cosh t ^ 2
@[simp] theorem kgzSolitonQ1_apply (t : ℝ) (p : ZMod 2 × ZMod 2) :
    kgzSolitonQ1 t p = Real.sqrt 2 / Real.cosh t := by rfl
@[simp] theorem kgzSolitonP1_apply (t : ℝ) (p : ZMod 2 × ZMod 2) :
    kgzSolitonP1 t p = -Real.sqrt 2 * Real.sinh t / Real.cosh t ^ 2 := by rfl
@[simp] theorem kgzSolitonPhiPot_apply (t : ℝ) (p : ZMod 2 × ZMod 2) :
    kgzSolitonPhiPot t p = -2 * t + 2 * Real.tanh t := by rfl
@[simp] theorem kgzSolitonPhiIon_apply (t : ℝ) (p : ZMod 2 × ZMod 2) :
    kgzSolitonPhiIon t p = -2 := by rfl
@[simp] theorem kgzSolitonW_apply (t : ℝ) (p : ZMod 2 × ZMod 2) :
    kgzSolitonW t p = 2 / Real.cosh t ^ 2 := by rfl

private lemma neg_periodicLaplacian2D_two_const (c : ℝ) :
    (-Matrix.periodicLaplacian2D 2) *ᵥ (fun _ : ZMod 2 × ZMod 2 ↦ c) = 0 := by
  rw [Matrix.neg_mulVec, Matrix.periodicLaplacian2D_mulVec_const, neg_zero]

private lemma kgzSolitonW_eq_sq (t : ℝ) : kgzSolitonW t = kgzSolitonQ1 t ^ 2 + 0 ^ 2 := by
  ext p; simp only [kgzSolitonW_apply, Pi.add_apply, Pi.pow_apply, Pi.zero_apply,
    kgzSolitonQ1_apply, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Scalar hyperbolic ODE identities satisfied by `(√2 / cosh t, -√2 sinh t / cosh² t,
-2 t + 2 tanh t, 2 / cosh² t)` for every `t : ℝ`. -/
theorem kgzSoliton_scalar_derivs (t : ℝ) :
    HasDerivAt (fun τ ↦ Real.sqrt 2 / Real.cosh τ)
      (-Real.sqrt 2 * Real.sinh t / Real.cosh t ^ 2) t ∧
    HasDerivAt (fun τ ↦ -Real.sqrt 2 * Real.sinh τ / Real.cosh τ ^ 2)
      (Real.sqrt 2 / Real.cosh t - (2 / Real.cosh t ^ 2) * (Real.sqrt 2 / Real.cosh t)) t ∧
    HasDerivAt (fun τ ↦ -2 * τ + 2 * Real.tanh τ) (-2 + 2 / Real.cosh t ^ 2) t ∧
    HasDerivAt (fun τ ↦ 2 / Real.cosh τ ^ 2)
      (2 * ((Real.sqrt 2 / Real.cosh t) * (-Real.sqrt 2 * Real.sinh t / Real.cosh t ^ 2))) t := by
  have hc_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hc2_ne : Real.cosh t ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  have htanh : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc_ne).congr_deriv ?_
    rw [show Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 by
      linarith [Real.cosh_sq_sub_sinh_sq t]]
  have hden := (Real.hasDerivAt_cosh t).fun_pow 2
  refine ⟨((hasDerivAt_const t (Real.sqrt 2)).div (Real.hasDerivAt_cosh t) hc_ne).congr_deriv
    (by ring), ?_, (((hasDerivAt_id t).const_mul (-2 : ℝ)).fun_add
    (htanh.const_mul (2 : ℝ))).congr_deriv (by ring), ?_⟩
  · refine (((Real.hasDerivAt_sinh t).const_mul (-Real.sqrt 2)).div hden hc2_ne).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hc_ne]
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  · refine ((hasDerivAt_const t (2 : ℝ)).div hden hc2_ne).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hc_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Global seven-block lifted KGZ FOM solution on `ZMod 2 × ZMod 2`. -/
theorem isKGZLiftedFOMTrajectoryOn_kgzSoliton :
    IsKGZLiftedFOMTrajectoryOn (-Matrix.periodicLaplacian2D 2) kgzSolitonQ1 0 kgzSolitonP1 0
      kgzSolitonPhiPot kgzSolitonPhiIon kgzSolitonW Set.univ := by
  intro t _; obtain ⟨hdq1, hdp1, hdphi, hdw⟩ := kgzSoliton_scalar_derivs t
  refine ⟨hasDerivAt_pi.mpr fun _ ↦ hdq1, hasDerivAt_const t 0,
    hasDerivAt_pi.mpr fun p ↦ hdp1.congr_deriv ?_,
    (hasDerivAt_const t (0 : ZMod 2 × ZMod 2 → ℝ)).congr_deriv (by simp),
    hasDerivAt_pi.mpr fun _ ↦ hdphi,
    hasDerivAt_pi.mpr fun p ↦ (hasDerivAt_const t (-2 : ℝ)).congr_deriv ?_,
    hasDerivAt_pi.mpr fun _ ↦ hdw.congr_deriv ?_⟩
  · have h0 : ((-Matrix.periodicLaplacian2D 2) *ᵥ kgzSolitonQ1 t) p = 0 := by
      rw [funext (kgzSolitonQ1_apply t), neg_periodicLaplacian2D_two_const]; rfl
    simp only [Pi.sub_apply, Pi.mul_apply, h0, kgzSolitonQ1_apply, kgzSolitonPhiIon_apply,
      kgzSolitonW_apply]; ring
  · rw [funext (kgzSolitonPhiPot_apply t), neg_periodicLaplacian2D_two_const]; rfl
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, smul_eq_mul,
      kgzSolitonQ1_apply, kgzSolitonP1_apply]; ring

/-- Global six-block nonlinear KGZ FOM solution on `ZMod 2 × ZMod 2`. -/
theorem isKGZFOMTrajectoryOn_kgzSoliton :
    IsKGZFOMTrajectoryOn (-Matrix.periodicLaplacian2D 2) kgzSolitonQ1 0 kgzSolitonP1 0
      kgzSolitonPhiPot kgzSolitonPhiIon Set.univ :=
  (isKGZFOMTrajectoryOn_of_lifted convex_univ isKGZLiftedFOMTrajectoryOn_kgzSoliton
    (Set.mem_univ (0 : ℝ)) (by simpa using kgzSolitonW_eq_sq 0)).1

/-- Exact constancy `kgzLiftedFOMEnergy = 8` for all `t : ℝ` along the 2D periodic soliton. -/
theorem kgzLiftedFOMEnergy_kgzSoliton_eq_eight (t : ℝ) :
    kgzLiftedFOMEnergy (-Matrix.periodicLaplacian2D 2) (kgzSolitonQ1 t) 0 (kgzSolitonP1 t) 0
      (kgzSolitonPhiPot t) (kgzSolitonPhiIon t) (kgzSolitonW t) = 8 := by
  have hcons := kgzLiftedFOMEnergy_conserved (Matrix.isSymm_periodicLaplacian2D 2).neg convex_univ
    isKGZLiftedFOMTrajectoryOn_kgzSoliton (Set.mem_univ t) (Set.mem_univ 0)
  dsimp only [Pi.zero_apply] at hcons
  rw [hcons, kgzLiftedFOMEnergy_def, dotProduct_kgzBlockMatrix, funext (kgzSolitonQ1_apply 0),
    funext (kgzSolitonP1_apply 0), funext (kgzSolitonPhiPot_apply 0),
    funext (kgzSolitonPhiIon_apply 0), funext (kgzSolitonW_apply 0)]
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  simp only [Real.cosh_zero, Real.sinh_zero, Real.tanh_zero, Matrix.mulVec_zero, Matrix.sub_mulVec,
    Matrix.one_mulVec, neg_periodicLaplacian2D_two_const, sub_zero, dotProduct, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat, div_one,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Exact constancy `kgzFOMEnergy = 8` for all `t : ℝ` along the 2D periodic soliton. -/
theorem kgzFOMEnergy_kgzSoliton_eq_eight (t : ℝ) :
    kgzFOMEnergy (-Matrix.periodicLaplacian2D 2) (kgzSolitonQ1 t) 0 (kgzSolitonP1 t) 0
      (kgzSolitonPhiPot t) (kgzSolitonPhiIon t) = 8 := by
  rw [← kgzLiftedFOMEnergy_quadratic_manifold, ← kgzSolitonW_eq_sq]
  exact kgzLiftedFOMEnergy_kgzSoliton_eq_eight t

/-- Closed-form formula `kgzPrintedFOMEnergy(t) = 4 + 4 tanh⁴ t` along the 2D periodic soliton. -/
theorem kgzPrintedFOMEnergy_kgzSoliton_eq (t : ℝ) :
    kgzPrintedFOMEnergy (-Matrix.periodicLaplacian2D 2) (kgzSolitonQ1 t) 0 (kgzSolitonP1 t) 0
      (kgzSolitonPhiPot t) (kgzSolitonPhiIon t) = 4 + 4 * Real.tanh t ^ 4 := by
  let D := -Matrix.periodicLaplacian2D 2
  have hdiff : kgzPrintedFOMEnergy D (kgzSolitonQ1 t) 0 (kgzSolitonP1 t) 0 (kgzSolitonPhiPot t)
      (kgzSolitonPhiIon t) = kgzFOMEnergy D (kgzSolitonQ1 t) 0 (kgzSolitonP1 t) 0
        (kgzSolitonPhiPot t) (kgzSolitonPhiIon t) -
      (1 / 2 : ℝ) * (kgzSolitonQ1 t ⬝ᵥ ((1 - D) *ᵥ kgzSolitonQ1 t) +
        kgzSolitonP1 t ⬝ᵥ kgzSolitonP1 t) := by
    rw [kgzPrintedFOMEnergy_def, kgzFOMEnergy_def, dotProduct_kgzPrintedBlockMatrix,
      zero_dotProduct, zero_dotProduct]; ring
  have hDq1 : D *ᵥ kgzSolitonQ1 t = 0 := by
    rw [funext (kgzSolitonQ1_apply t), neg_periodicLaplacian2D_two_const]
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  have hc_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rw [hdiff, kgzFOMEnergy_kgzSoliton_eq_eight, Matrix.sub_mulVec, Matrix.one_mulVec, hDq1, sub_zero,
    Real.tanh_eq_sinh_div_cosh]
  simp only [dotProduct, kgzSolitonQ1_apply, kgzSolitonP1_apply, Finset.sum_const, Finset.card_univ,
    hcard, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hc_ne]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [Real.cosh_sq_sub_sinh_sq t, sq_nonneg (Real.cosh t ^ 2 - 1)]

/-- Non-conservation of `kgzPrintedFOMEnergy` between `t = 0` and `t = 1` on `ZMod 2 × ZMod 2`. -/
theorem kgzPrintedFOMEnergy_kgzSoliton_one_ne_zero :
    kgzPrintedFOMEnergy (-Matrix.periodicLaplacian2D 2) (kgzSolitonQ1 1) 0 (kgzSolitonP1 1) 0
      (kgzSolitonPhiPot 1) (kgzSolitonPhiIon 1) ≠
    kgzPrintedFOMEnergy (-Matrix.periodicLaplacian2D 2) (kgzSolitonQ1 0) 0 (kgzSolitonP1 0) 0
      (kgzSolitonPhiPot 0) (kgzSolitonPhiIon 0) := by
  rw [kgzPrintedFOMEnergy_kgzSoliton_eq 1, kgzPrintedFOMEnergy_kgzSoliton_eq 0, Real.tanh_zero]
  have hth : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  linarith [pow_pos hth 4]

/-- Non-conservation of `kgzPrintedLiftedEnergy` between `t = 0` and `t = 1` on `ZMod 2 × ZMod 2`.
-/
theorem kgzPrintedLiftedEnergy_kgzSoliton_one_ne_zero :
    kgzPrintedLiftedEnergy (-Matrix.periodicLaplacian2D 2) (kgzSolitonQ1 1) 0 (kgzSolitonP1 1) 0
      (kgzSolitonPhiPot 1) (kgzSolitonPhiIon 1) (kgzSolitonW 1) ≠
    kgzPrintedLiftedEnergy (-Matrix.periodicLaplacian2D 2) (kgzSolitonQ1 0) 0 (kgzSolitonP1 0) 0
      (kgzSolitonPhiPot 0) (kgzSolitonPhiIon 0) (kgzSolitonW 0) := by
  rw [kgzSolitonW_eq_sq 1, kgzSolitonW_eq_sq 0, kgzPrintedLiftedEnergy_quadratic_manifold,
    kgzPrintedLiftedEnergy_quadratic_manifold]
  exact kgzPrintedFOMEnergy_kgzSoliton_one_ne_zero

end

end Papers.arxiv_2507_00301
