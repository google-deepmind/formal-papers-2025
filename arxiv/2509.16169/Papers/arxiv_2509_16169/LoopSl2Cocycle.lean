module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169v2,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16169.CircleVirasoroBorel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Coadjoint Orbits of the Loop Group `L(\widetilde{SL_2}(\mathbb{R}))` and
Drinfeld–Sokolov Reduction

This module formalizes Section 3.1 (`Paper/Sec3/3.1_Ex1/`, files `3.1.0_Intro.tex`,
`3.1.1_Loop_group.tex`, `3.1.2_Diff.tex`, `3.1.3_Stab.tex`, and `3.1.4_DS.tex`) of Viacheslav
Goncharov, *"An easier way to compute 2-cocycles coming from a reduction for semidirect products"*
(`arXiv:2509.16169v2`) on canonical `LoopSl2Alg` (`≤ SmoothMatrixLoop 2`) and
`SmoothMatrixLoopGroup 2`.

## Main declarations

* `Papers.arxiv_2509_16169.LoopSl2Alg.derivLoopSl2`,
  `Papers.arxiv_2509_16169.LoopSl2Alg.funMul`,
  `Papers.arxiv_2509_16169.LoopSl2Alg.lowerPart`,
  `Papers.arxiv_2509_16169.LoopSl2Alg.strictUpperPart`,
  `Papers.arxiv_2509_16169.LoopSl2Alg.tracePairing`, and
  `Papers.arxiv_2509_16169.LoopSl2Alg.loopSl2Cocycle`: spatial differentiation, scalar loop
  multiplication, triangular decomposition `A = A^- + A^+`, ad-invariant trace pairing, and loop
  `2`-cocycle on canonical `LoopSl2Alg`, bridged to `LieAlgebra.Virasoro.loopTraceCocycle` and
  `cocycleC1`, together with `Papers.arxiv_2509_16169.loopBorelCocycle`.
* `Papers.arxiv_2509_16169.loopBorelMomentum`, `Papers.arxiv_2509_16169.diffMomentum`,
  `Papers.arxiv_2509_16169.IsInfinitesimalLift`, and
  `diffMomentumCocycle_eq_zero`: momentum maps `\mu_{loop}` and `\mu_D`, infinitesimal lift
  relation, and vanishing of the `\widetilde{\mathrm{Diff}^+}(S^1)` `2`-cocycle.
* `Papers.arxiv_2509_16169.combinedRightMomentum`,
  `Papers.arxiv_2509_16169.combinedLeftMomentum`,
  `Papers.arxiv_2509_16169.combinedSl2Momentum`,
  `Papers.arxiv_2509_16169.loopSl2_stabilizerCocycle_right_eq_gelfandFuchs`,
  `Papers.arxiv_2509_16169.loopSl2_stabilizerCocycle_left_eq_neg_gelfandFuchs`, and
  `Papers.arxiv_2509_16169.loopSl2_stabilizerCocycle_add_eq`: sign-consistent stabilizer
  `2`-cocycle computations recovering `\pm\frac{1}{4} c_3` (Gelfand–Fuchs cocycle).
* `Papers.arxiv_2509_16169.mem_loopBorelMomentum_fiber_iff`,
  `Papers.arxiv_2509_16169.hillOperator`, `Papers.arxiv_2509_16169.dsHyperplane`,
  `Papers.arxiv_2509_16169.LoopLowerUnipotentGroup`, `Papers.arxiv_2509_16169.dsProjection`,
  `Papers.arxiv_2509_16169.dsLambda`, and
  `Papers.arxiv_2509_16169.dsProjection_coadjoint_dsLambda_fixed`: identification of
  `\mu_{loop}^{-1}(\eta)` with Hill operators and Drinfeld–Sokolov reduction on `H_{-1}` and
  `LN_-`.

## Source correspondence

* Section 3.1.1 (`Paper/Sec3/3.1_Ex1/3.1.1_Loop_group.tex`), Eq. (3.14):
  `LoopSl2Alg.lowerPart`, `LoopSl2Alg.strictUpperPart`, `loopBorelMomentum`, `loopBorelCocycle`.
* Section 3.1.2 (`Paper/Sec3/3.1_Ex1/3.1.2_Diff.tex`), Eqs. (3.16) and (3.19):
  `IsInfinitesimalLift`, `diffMomentum`, `diffMomentumCocycle_eq_zero`.
* Section 3.1.3 (`Paper/Sec3/3.1_Ex1/3.1.3_Stab.tex`), Eqs. (3.21)–(3.23):
  `loopSl2_stabilizerCocycle_right_eq_gelfandFuchs`,
  `loopSl2_stabilizerCocycle_left_eq_neg_gelfandFuchs`, `loopSl2_stabilizerCocycle_add_eq`.
* Section 3.1.4 (`Paper/Sec3/3.1_Ex1/3.1.4_DS.tex`): `mem_loopBorelMomentum_fiber_iff`,
  `hillOperator`, `dsHyperplane`, `LoopLowerUnipotentGroup`, `dsProjection`, `dsLambda`,
  `dsProjection_coadjoint_dsLambda_fixed`.
-/

public section

open LieAlgebra.Virasoro LieModule.Cohomology Matrix MeasureTheory intervalIntegral
open scoped ContDiff Real

namespace Papers.arxiv_2509_16169

/-! ### 1. Loop Algebra Operations on Canonical `LoopSl2Alg` -/

private theorem derivVect_zero : SmoothCircleVect.derivVect 0 = 0 := by
  ext θ
  simp

@[simp]
theorem ofLoopBorel_coe (b : LoopBorelAlg) : (ofLoopBorel b).1 = b.1 :=
  rfl

@[simp]
theorem ofLoopBorel_diag (b : LoopBorelAlg) :
    LoopSl2Alg.diag (ofLoopBorel b) = LoopBorelAlg.diag b :=
  rfl

@[simp]
theorem ofLoopBorel_upper (b : LoopBorelAlg) :
    LoopSl2Alg.upper (ofLoopBorel b) = LoopBorelAlg.upper b :=
  rfl

@[simp]
theorem ofLoopBorel_lower (b : LoopBorelAlg) :
    LoopSl2Alg.lower (ofLoopBorel b) = 0 := by
  ext θ
  exact LoopBorelAlg.lower_eq_zero b θ

namespace LoopSl2Alg

@[simp] theorem zero_diag : diag (0 : LoopSl2Alg) = 0 := rfl
@[simp] theorem zero_upper : upper (0 : LoopSl2Alg) = 0 := rfl
@[simp] theorem zero_lower : lower (0 : LoopSl2Alg) = 0 := rfl
@[simp] theorem add_diag (A B : LoopSl2Alg) : diag (A + B) = diag A + diag B := rfl
@[simp] theorem add_upper (A B : LoopSl2Alg) : upper (A + B) = upper A + upper B := rfl
@[simp] theorem add_lower (A B : LoopSl2Alg) : lower (A + B) = lower A + lower B := rfl
@[simp] theorem sub_diag (A B : LoopSl2Alg) : diag (A - B) = diag A - diag B := rfl
@[simp] theorem sub_upper (A B : LoopSl2Alg) : upper (A - B) = upper A - upper B := rfl
@[simp] theorem sub_lower (A B : LoopSl2Alg) : lower (A - B) = lower A - lower B := rfl
@[simp] theorem neg_diag (A : LoopSl2Alg) : diag (-A) = -diag A := rfl
@[simp] theorem neg_upper (A : LoopSl2Alg) : upper (-A) = -upper A := rfl
@[simp] theorem neg_lower (A : LoopSl2Alg) : lower (-A) = -lower A := rfl
@[simp] theorem smul_diag (r : ℝ) (A : LoopSl2Alg) : diag (r • A) = r • diag A := rfl
@[simp] theorem smul_upper (r : ℝ) (A : LoopSl2Alg) : upper (r • A) = r • upper A := rfl
@[simp] theorem smul_lower (r : ℝ) (A : LoopSl2Alg) : lower (r • A) = r • lower A := rfl

@[simp]
theorem bracket_diag (A B : LoopSl2Alg) :
    diag ⁅A, B⁆ =
      SmoothCircleVect.mulVect (upper A) (lower B) -
        SmoothCircleVect.mulVect (lower A) (upper B) := by
  ext θ
  rw [diag_apply]
  change (⁅A.1, B.1⁆ θ) 0 0 =
    (SmoothCircleVect.mulVect (upper A) (lower B) -
      SmoothCircleVect.mulVect (lower A) (upper B)) θ
  rw [SmoothMatrixLoop.lie_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

@[simp]
theorem bracket_upper (A B : LoopSl2Alg) :
    upper ⁅A, B⁆ =
      (2 : ℝ) • (SmoothCircleVect.mulVect (diag A) (upper B) -
        SmoothCircleVect.mulVect (upper A) (diag B)) := by
  ext θ
  rw [upper_apply]
  change (⁅A.1, B.1⁆ θ) 0 1 =
    ((2 : ℝ) • (SmoothCircleVect.mulVect (diag A) (upper B) -
      SmoothCircleVect.mulVect (upper A) (diag B))) θ
  rw [SmoothMatrixLoop.lie_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two, entry_one_one A θ, entry_one_one B θ]
  ring

@[simp]
theorem bracket_lower (A B : LoopSl2Alg) :
    lower ⁅A, B⁆ =
      (2 : ℝ) • (SmoothCircleVect.mulVect (lower A) (diag B) -
        SmoothCircleVect.mulVect (diag A) (lower B)) := by
  ext θ
  rw [lower_apply]
  change (⁅A.1, B.1⁆ θ) 1 0 =
    ((2 : ℝ) • (SmoothCircleVect.mulVect (lower A) (diag B) -
      SmoothCircleVect.mulVect (diag A) (lower B))) θ
  rw [SmoothMatrixLoop.lie_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two, entry_one_one A θ, entry_one_one B θ]
  ring

/-- Spatial differentiation `A \mapsto A'` on `LoopSl2Alg` via `SmoothMatrixLoop.derivLoop 2`. -/
@[expose] noncomputable def derivLoopSl2 (A : LoopSl2Alg) : LoopSl2Alg :=
  ⟨SmoothMatrixLoop.derivLoop 2 A.1, fun θ ↦ by
    have hfun : (fun s ↦ A.1 s 0 0 + A.1 s 1 1) = 0 := by
      ext s
      simpa [Matrix.trace_fin_two] using A.2 s
    have hd0 : deriv (fun s ↦ A.1 s 0 0 + A.1 s 1 1) θ = 0 := by
      rw [hfun]
      simp
    have hdadd : deriv (fun s ↦ A.1 s 0 0 + A.1 s 1 1) θ =
        deriv (fun s ↦ A.1 s 0 0) θ + deriv (fun s ↦ A.1 s 1 1) θ :=
      deriv_add (A.1.differentiable_entry 0 0 θ) (A.1.differentiable_entry 1 1 θ)
    simp only [Matrix.trace_fin_two, SmoothMatrixLoop.derivLoop_apply]
    linarith⟩

@[simp]
theorem derivLoopSl2_coe (A : LoopSl2Alg) :
    (derivLoopSl2 A).1 = SmoothMatrixLoop.derivLoop 2 A.1 :=
  rfl

@[simp]
theorem derivLoopSl2_diag (A : LoopSl2Alg) :
    diag (derivLoopSl2 A) = SmoothCircleVect.derivVect (diag A) := by
  ext θ
  rw [diag_apply, derivLoopSl2_coe, SmoothMatrixLoop.derivLoop_apply,
    SmoothCircleVect.derivVect_apply]
  rfl

@[simp]
theorem derivLoopSl2_upper (A : LoopSl2Alg) :
    upper (derivLoopSl2 A) = SmoothCircleVect.derivVect (upper A) := by
  ext θ
  rw [upper_apply, derivLoopSl2_coe, SmoothMatrixLoop.derivLoop_apply,
    SmoothCircleVect.derivVect_apply]
  rfl

@[simp]
theorem derivLoopSl2_lower (A : LoopSl2Alg) :
    lower (derivLoopSl2 A) = SmoothCircleVect.derivVect (lower A) := by
  ext θ
  rw [lower_apply, derivLoopSl2_coe, SmoothMatrixLoop.derivLoop_apply,
    SmoothCircleVect.derivVect_apply]
  rfl

@[simp]
theorem derivLoopSl2_zero : derivLoopSl2 0 = 0 := by
  apply Subtype.ext
  exact map_zero _

@[simp]
theorem derivLoopSl2_add (A B : LoopSl2Alg) :
    derivLoopSl2 (A + B) = derivLoopSl2 A + derivLoopSl2 B := by
  apply Subtype.ext
  exact map_add _ A.1 B.1

@[simp]
theorem derivLoopSl2_sub (A B : LoopSl2Alg) :
    derivLoopSl2 (A - B) = derivLoopSl2 A - derivLoopSl2 B := by
  apply Subtype.ext
  exact map_sub _ A.1 B.1

@[simp]
theorem derivLoopSl2_neg (A : LoopSl2Alg) : derivLoopSl2 (-A) = -derivLoopSl2 A := by
  apply Subtype.ext
  exact map_neg _ A.1

@[simp]
theorem derivLoopSl2_smul (r : ℝ) (A : LoopSl2Alg) :
    derivLoopSl2 (r • A) = r • derivLoopSl2 A := by
  apply Subtype.ext
  exact map_smul _ r A.1

/-- Pointwise multiplication `f \cdot A` of `f \in C^\infty(S^1)` with `A \in
L\mathfrak{sl}_2(\mathbb{R})`. -/
@[expose] def funMul (f : SmoothCircleVect) (A : LoopSl2Alg) : LoopSl2Alg :=
  ⟨{ toFun := fun θ ↦ f θ • A.1 θ
     contDiff_entry := fun i j ↦ f.contDiff.mul (A.1.contDiff_entry i j)
     periodic := fun θ ↦ by simp [f.periodic θ, A.1.periodic θ] },
   fun θ ↦ by simp [Matrix.trace_smul, A.2 θ]⟩

@[simp, grind =]
theorem funMul_coe_apply (f : SmoothCircleVect) (A : LoopSl2Alg) (θ : ℝ) :
    (funMul f A).1 θ = f θ • A.1 θ :=
  rfl

@[simp]
theorem funMul_diag (f : SmoothCircleVect) (A : LoopSl2Alg) :
    diag (funMul f A) = SmoothCircleVect.mulVect f (diag A) := by
  ext θ
  rw [diag_apply, funMul_coe_apply, SmoothCircleVect.mulVect_apply]
  simp

@[simp]
theorem funMul_upper (f : SmoothCircleVect) (A : LoopSl2Alg) :
    upper (funMul f A) = SmoothCircleVect.mulVect f (upper A) := by
  ext θ
  rw [upper_apply, funMul_coe_apply, SmoothCircleVect.mulVect_apply]
  simp

@[simp]
theorem funMul_lower (f : SmoothCircleVect) (A : LoopSl2Alg) :
    lower (funMul f A) = SmoothCircleVect.mulVect f (lower A) := by
  ext θ
  rw [lower_apply, funMul_coe_apply, SmoothCircleVect.mulVect_apply]
  simp

/-- Leibniz product rule `(f A)' = f' A + f A'` for `derivLoopSl2` and `funMul`. -/
theorem derivLoopSl2_funMul (f : SmoothCircleVect) (A : LoopSl2Alg) :
    derivLoopSl2 (funMul f A) =
      funMul (SmoothCircleVect.derivVect f) A + funMul f (derivLoopSl2 A) := by
  apply ext_entries <;> simp [derivVect_mulVect]

/-- Every scalar multiple `f A` commutes with `A` in `LoopSl2Alg`. -/
@[simp]
theorem bracket_funMul_self (f : SmoothCircleVect) (A : LoopSl2Alg) :
    ⁅funMul f A, A⁆ = 0 := by
  apply ext_entries
  · simp [mulVect_comm (upper A) (lower A), mulVect_assoc]
  · simp [mulVect_comm (diag A) (upper A), mulVect_assoc]
  · simp [mulVect_comm (lower A) (diag A), mulVect_assoc]

/-- Lower-triangular projection `A^- = \begin{pmatrix} a & 0 \\ c & -a \end{pmatrix}`
(`3.1.1_Loop_group.tex`, Eq. (3.14)). -/
@[expose] def lowerPart (A : LoopSl2Alg) : LoopSl2Alg :=
  mkSl2 (diag A) 0 (lower A)

/-- Strictly upper-triangular projection `A^+ = A - A^- = \begin{pmatrix} 0 & b \\ 0 & 0
\end{pmatrix}` (`3.1.1_Loop_group.tex`, line 22). -/
@[expose] def strictUpperPart (A : LoopSl2Alg) : LoopSl2Alg :=
  mkSl2 0 (upper A) 0

@[simp] theorem lowerPart_diag (A : LoopSl2Alg) : diag (lowerPart A) = diag A :=
  mkSl2_diag _ _ _
@[simp] theorem lowerPart_upper (A : LoopSl2Alg) : upper (lowerPart A) = 0 :=
  mkSl2_upper _ _ _
@[simp] theorem lowerPart_lower (A : LoopSl2Alg) : lower (lowerPart A) = lower A :=
  mkSl2_lower _ _ _
@[simp] theorem strictUpperPart_diag (A : LoopSl2Alg) : diag (strictUpperPart A) = 0 :=
  mkSl2_diag _ _ _
@[simp] theorem strictUpperPart_upper (A : LoopSl2Alg) :
    upper (strictUpperPart A) = upper A :=
  mkSl2_upper _ _ _
@[simp] theorem strictUpperPart_lower (A : LoopSl2Alg) : lower (strictUpperPart A) = 0 :=
  mkSl2_lower _ _ _

@[simp]
theorem lowerPart_add_strictUpperPart (A : LoopSl2Alg) :
    lowerPart A + strictUpperPart A = A := by
  apply ext_entries <;> simp

/-- Pointwise trace product `\theta \mapsto \mathrm{tr}(A(\theta) B(\theta))` as a
`SmoothCircleVect`. -/
@[expose] def traceMulVect (A B : LoopSl2Alg) : SmoothCircleVect :=
  (2 : ℝ) • SmoothCircleVect.mulVect (diag A) (diag B) +
    SmoothCircleVect.mulVect (upper A) (lower B) +
    SmoothCircleVect.mulVect (lower A) (upper B)

@[simp]
theorem traceMulVect_apply (A B : LoopSl2Alg) (θ : ℝ) :
    traceMulVect A B θ = Matrix.trace (A.1 θ * B.1 θ) := by
  simp only [traceMulVect, SmoothCircleVect.add_apply, SmoothCircleVect.smul_apply,
    SmoothCircleVect.mulVect_apply, diag_apply, upper_apply, lower_apply,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, entry_one_one]
  ring

/-- The invariant trace pairing `\langle A, B \rangle = \int_{S^1} \mathrm{tr}(A(\theta)
B(\theta))\,d\theta` on `L\mathfrak{sl}_2(\mathbb{R})` (`3.1.2_Diff.tex`, line 8). -/
@[expose] noncomputable def tracePairing (A B : LoopSl2Alg) : ℝ :=
  circleIntegral (traceMulVect A B)

theorem tracePairing_def (A B : LoopSl2Alg) :
    tracePairing A B = ∫ θ in (0 : ℝ)..(2 * Real.pi), Matrix.trace (A.1 θ * B.1 θ) := by
  rw [tracePairing, circleIntegral_def]
  exact intervalIntegral.integral_congr fun θ _ ↦ traceMulVect_apply A B θ

theorem tracePairing_eq_entries (A B : LoopSl2Alg) :
    tracePairing A B =
      circleIntegral ((2 : ℝ) • SmoothCircleVect.mulVect (diag A) (diag B) +
        SmoothCircleVect.mulVect (upper A) (lower B) +
        SmoothCircleVect.mulVect (lower A) (upper B)) :=
  rfl

theorem tracePairing_symm (A B : LoopSl2Alg) :
    tracePairing A B = tracePairing B A := by
  rw [tracePairing_def, tracePairing_def]
  exact intervalIntegral.integral_congr fun θ _ ↦ Matrix.trace_mul_comm (A.1 θ) (B.1 θ)

@[simp]
theorem tracePairing_zero_left (B : LoopSl2Alg) : tracePairing 0 B = 0 := by
  rw [tracePairing_eq_entries]
  simp

@[simp]
theorem tracePairing_zero_right (A : LoopSl2Alg) : tracePairing A 0 = 0 := by
  rw [tracePairing_symm, tracePairing_zero_left]

theorem tracePairing_add_left (A₁ A₂ B : LoopSl2Alg) :
    tracePairing (A₁ + A₂) B = tracePairing A₁ B + tracePairing A₂ B := by
  rw [tracePairing_eq_entries, tracePairing_eq_entries, tracePairing_eq_entries]
  simp only [add_diag, add_upper, add_lower, add_mulVect, smul_add, circleIntegral_add]
  ring

theorem tracePairing_add_right (A B₁ B₂ : LoopSl2Alg) :
    tracePairing A (B₁ + B₂) = tracePairing A B₁ + tracePairing A B₂ := by
  rw [tracePairing_symm, tracePairing_add_left, tracePairing_symm B₁ A, tracePairing_symm B₂ A]

theorem tracePairing_sub_left (A₁ A₂ B : LoopSl2Alg) :
    tracePairing (A₁ - A₂) B = tracePairing A₁ B - tracePairing A₂ B := by
  have h : A₁ = (A₁ - A₂) + A₂ := by abel
  have h1 := tracePairing_add_left (A₁ - A₂) A₂ B
  rw [← h] at h1
  linarith

theorem tracePairing_sub_right (A B₁ B₂ : LoopSl2Alg) :
    tracePairing A (B₁ - B₂) = tracePairing A B₁ - tracePairing A B₂ := by
  rw [tracePairing_symm, tracePairing_sub_left, tracePairing_symm B₁ A, tracePairing_symm B₂ A]

theorem tracePairing_neg_left (A B : LoopSl2Alg) :
    tracePairing (-A) B = -tracePairing A B := by
  have h : -A = 0 - A := by abel
  rw [h, tracePairing_sub_left, tracePairing_zero_left, zero_sub]

theorem tracePairing_neg_right (A B : LoopSl2Alg) :
    tracePairing A (-B) = -tracePairing A B := by
  rw [tracePairing_symm, tracePairing_neg_left, tracePairing_symm]

theorem tracePairing_smul_left (r : ℝ) (A B : LoopSl2Alg) :
    tracePairing (r • A) B = r * tracePairing A B := by
  unfold tracePairing
  have h : traceMulVect (r • A) B = r • traceMulVect A B := by
    ext θ
    simp only [traceMulVect_apply, SmoothCircleVect.smul_apply, SetLike.val_smul,
      SmoothMatrixLoop.smul_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h, circleIntegral_smul]

theorem tracePairing_smul_right (r : ℝ) (A B : LoopSl2Alg) :
    tracePairing A (r • B) = r * tracePairing A B := by
  rw [tracePairing_symm, tracePairing_smul_left, tracePairing_symm]

theorem tracePairing_funMul_left (f : SmoothCircleVect) (A B : LoopSl2Alg) :
    tracePairing (funMul f A) B = tracePairing A (funMul f B) := by
  rw [tracePairing_def, tracePairing_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [funMul_coe_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Cyclic ad-invariance `\mathrm{tr}(A [B, C]) = \mathrm{tr}([A, B] C)` of the trace pairing
(`3.1.2_Diff.tex`, line 38; `3.1.3_Stab.tex`, line 37). -/
theorem tracePairing_lie (A B C : LoopSl2Alg) :
    tracePairing A ⁅B, C⁆ = tracePairing ⁅A, B⁆ C := by
  rw [tracePairing_def, tracePairing_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hB : ⁅B, C⁆.1 θ = B.1 θ * C.1 θ - C.1 θ * B.1 θ :=
    SmoothMatrixLoop.lie_apply B.1 C.1 θ
  have hA : ⁅A, B⁆.1 θ = A.1 θ * B.1 θ - B.1 θ * A.1 θ :=
    SmoothMatrixLoop.lie_apply A.1 B.1 θ
  rw [hB, hA, mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
    Matrix.trace_mul_comm (A.1 θ) (C.1 θ * B.1 θ), Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm (C.1 θ) (B.1 θ * A.1 θ)]
  simp only [Matrix.mul_assoc]

/-- Integration by parts for the trace pairing: `\int_{S^1} \mathrm{tr}(A B')\,d\theta =
-\int_{S^1} \mathrm{tr}(A' B)\,d\theta`. -/
theorem tracePairing_deriv_right (A B : LoopSl2Alg) :
    tracePairing A (derivLoopSl2 B) = -tracePairing (derivLoopSl2 A) B := by
  rw [tracePairing_eq_entries, tracePairing_eq_entries,
    derivLoopSl2_diag A, derivLoopSl2_upper A, derivLoopSl2_lower A,
    derivLoopSl2_diag B, derivLoopSl2_upper B, derivLoopSl2_lower B]
  simp only [circleIntegral_add, circleIntegral_smul]
  rw [circleIntegral_mulVect_derivVect (diag A) (diag B),
    circleIntegral_mulVect_derivVect (upper A) (lower B),
    circleIntegral_mulVect_derivVect (lower A) (upper B)]
  ring

/-- Strictly upper-triangular loops pair to zero with Borel loops:
`\int_{S^1} \mathrm{tr}(A^+ b)\,d\theta = 0` (`3.1.3_Stab.tex`, Eq. (3.23)). -/
@[simp]
theorem tracePairing_strictUpperPart_ofLoopBorel (A : LoopSl2Alg) (b : LoopBorelAlg) :
    tracePairing (strictUpperPart A) (ofLoopBorel b) = 0 := by
  rw [tracePairing_eq_entries]
  simp

/-- Consequently, `\int_{S^1} \mathrm{tr}(A b)\,d\theta = \int_{S^1} \mathrm{tr}(A^- b)\,d\theta`
for every `b \in Lb`. -/
theorem tracePairing_ofLoopBorel_eq_lowerPart (A : LoopSl2Alg) (b : LoopBorelAlg) :
    tracePairing A (ofLoopBorel b) = tracePairing (lowerPart A) (ofLoopBorel b) := by
  have hdecomp : A = lowerPart A + strictUpperPart A := (lowerPart_add_strictUpperPart A).symm
  conv_lhs =>
    rw [hdecomp, tracePairing_add_left, tracePairing_strictUpperPart_ofLoopBorel, add_zero]

/-- The standard loop `2`-cocycle `C_1(A, B) = \int_{S^1} \mathrm{tr}(A'\,B)\,d\theta` on
`L\mathfrak{sl}_2(\mathbb{R})` (`3.1.2_Diff.tex`, Eq. (3.17);
`3.1.3_Stab.tex`, Eq. (3.22)). -/
@[expose] noncomputable def loopSl2Cocycle (A B : LoopSl2Alg) : ℝ :=
  tracePairing (derivLoopSl2 A) B

theorem loopSl2Cocycle_def (A B : LoopSl2Alg) :
    loopSl2Cocycle A B = tracePairing (derivLoopSl2 A) B :=
  rfl

@[simp]
theorem loopSl2Cocycle_zero_left (B : LoopSl2Alg) : loopSl2Cocycle 0 B = 0 := by
  simp [loopSl2Cocycle]

@[simp]
theorem loopSl2Cocycle_zero_right (A : LoopSl2Alg) : loopSl2Cocycle A 0 = 0 := by
  simp [loopSl2Cocycle]

theorem loopSl2Cocycle_add_left (A₁ A₂ B : LoopSl2Alg) :
    loopSl2Cocycle (A₁ + A₂) B = loopSl2Cocycle A₁ B + loopSl2Cocycle A₂ B := by
  simp [loopSl2Cocycle, tracePairing_add_left]

theorem loopSl2Cocycle_add_right (A B₁ B₂ : LoopSl2Alg) :
    loopSl2Cocycle A (B₁ + B₂) = loopSl2Cocycle A B₁ + loopSl2Cocycle A B₂ := by
  simp [loopSl2Cocycle, tracePairing_add_right]

theorem loopSl2Cocycle_sub_left (A₁ A₂ B : LoopSl2Alg) :
    loopSl2Cocycle (A₁ - A₂) B = loopSl2Cocycle A₁ B - loopSl2Cocycle A₂ B := by
  simp [loopSl2Cocycle, tracePairing_sub_left]

theorem loopSl2Cocycle_sub_right (A B₁ B₂ : LoopSl2Alg) :
    loopSl2Cocycle A (B₁ - B₂) = loopSl2Cocycle A B₁ - loopSl2Cocycle A B₂ := by
  simp [loopSl2Cocycle, tracePairing_sub_right]

theorem loopSl2Cocycle_neg_left (A B : LoopSl2Alg) :
    loopSl2Cocycle (-A) B = -loopSl2Cocycle A B := by
  simp [loopSl2Cocycle, tracePairing_neg_left]

theorem loopSl2Cocycle_neg_right (A B : LoopSl2Alg) :
    loopSl2Cocycle A (-B) = -loopSl2Cocycle A B := by
  simp [loopSl2Cocycle, tracePairing_neg_right]

theorem loopSl2Cocycle_skew (A B : LoopSl2Alg) :
    loopSl2Cocycle A B = -loopSl2Cocycle B A := by
  rw [loopSl2Cocycle_def, loopSl2Cocycle_def, tracePairing_symm, tracePairing_deriv_right]

/-- Bridge between `loopSl2Cocycle` and `PaperLib`'s canonical
`LieAlgebra.Virasoro.loopTraceCocycle`. -/
theorem loopSl2Cocycle_eq_neg_two_pi_mul_loopTraceCocycle (A B : LoopSl2Alg) :
    loopSl2Cocycle A B = -(2 * Real.pi) * LieAlgebra.Virasoro.loopTraceCocycle A.1 B.1 := by
  rw [loopSl2Cocycle_def, ← neg_neg (tracePairing (derivLoopSl2 A) B),
    ← tracePairing_deriv_right A B, tracePairing_def, derivLoopSl2_coe,
    LieAlgebra.Virasoro.loopTraceCocycle_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- On the Borel loop subalgebra `Lb`, `C_1(b_1, b_2) = -2 c_1(b_1, b_2)`
(`3.1.3_Stab.tex`, Eq. (3.23)). -/
theorem loopSl2Cocycle_ofLoopBorel (b₁ b₂ : LoopBorelAlg) :
    loopSl2Cocycle (ofLoopBorel b₁) (ofLoopBorel b₂) =
      -2 * circleIntegral (SmoothCircleVect.mulVect (LoopBorelAlg.diag b₁)
        (SmoothCircleVect.derivVect (LoopBorelAlg.diag b₂))) := by
  rw [loopSl2Cocycle_def, ← neg_neg (tracePairing (derivLoopSl2 (ofLoopBorel b₁)) (ofLoopBorel b₂)),
    ← tracePairing_deriv_right, tracePairing_eq_entries]
  simp only [ofLoopBorel_diag, ofLoopBorel_upper, ofLoopBorel_lower, derivLoopSl2_diag,
    derivLoopSl2_upper, derivLoopSl2_lower, derivVect_zero, mulVect_zero, zero_mulVect,
    add_zero, circleIntegral_smul]
  ring

theorem loopSl2Cocycle_ofLoopBorel_eq_neg_two_mul_cocycleC1 (b₁ b₂ : LoopBorelAlg) :
    loopSl2Cocycle (ofLoopBorel b₁) (ofLoopBorel b₂) =
      -2 * realTwoCochainEval cocycleC1.1
        (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b₁⟩)
        (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b₂⟩) := by
  rw [loopSl2Cocycle_ofLoopBorel, realTwoCochainEval_cocycleC1]
  simp

end LoopSl2Alg

open LoopSl2Alg

/-- The loop Borel `2`-cocycle `c_{loop}(b_1, b_2) = \int_{S^1} \mathrm{tr}(b_1\,db_2)`
(`3.1.1_Loop_group.tex`, Eq. (3.14)). -/
@[expose] noncomputable def loopBorelCocycle (b₁ b₂ : LoopBorelAlg) : ℝ :=
  tracePairing (ofLoopBorel b₁) (derivLoopSl2 (ofLoopBorel b₂))

theorem loopBorelCocycle_def (b₁ b₂ : LoopBorelAlg) :
    loopBorelCocycle b₁ b₂ = tracePairing (ofLoopBorel b₁) (derivLoopSl2 (ofLoopBorel b₂)) :=
  rfl

theorem loopBorelCocycle_eq_two_mul_circleIntegral (b₁ b₂ : LoopBorelAlg) :
    loopBorelCocycle b₁ b₂ =
      2 * circleIntegral (SmoothCircleVect.mulVect (LoopBorelAlg.diag b₁)
        (SmoothCircleVect.derivVect (LoopBorelAlg.diag b₂))) := by
  rw [loopBorelCocycle_def, tracePairing_eq_entries]
  simp only [ofLoopBorel_diag, ofLoopBorel_upper, ofLoopBorel_lower, derivLoopSl2_diag,
    derivLoopSl2_upper, derivLoopSl2_lower, derivVect_zero, mulVect_zero, zero_mulVect,
    add_zero, circleIntegral_smul]

/-- Relation `c_{loop}(b_1, b_2) = 2 c_1(b_1, b_2)` with the first basis `2`-cocycle `cocycleC1`
(`3.1.1_Loop_group.tex`, Eq. (3.14); `3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.9)). -/
theorem loopBorelCocycle_eq_two_mul_cocycleC1 (b₁ b₂ : LoopBorelAlg) :
    loopBorelCocycle b₁ b₂ =
      2 * realTwoCochainEval cocycleC1.1
        (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b₁⟩)
        (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b₂⟩) := by
  rw [loopBorelCocycle_eq_two_mul_circleIntegral, realTwoCochainEval_cocycleC1]
  simp

/-! ### 2. Momentum Maps `\mu_{loop}` and `\mu_D` (`3.1.1` & `3.1.2`) -/

/-- Momentum map `\mu_{loop}(A, 1)(b) = \int_{S^1} \mathrm{tr}(A^- b)\,d\theta` for the action
`LB \curvearrowright \mathcal{O}_\ell^{L\bar{G}}` (`3.1.1_Loop_group.tex`, Eq. (3.14)). -/
@[expose] noncomputable def loopBorelMomentum (A : LoopSl2Alg) (b : LoopBorelAlg) : ℝ :=
  tracePairing (lowerPart A) (ofLoopBorel b)

theorem loopBorelMomentum_def (A : LoopSl2Alg) (b : LoopBorelAlg) :
    loopBorelMomentum A b = tracePairing (lowerPart A) (ofLoopBorel b) :=
  rfl

theorem loopBorelMomentum_add_right (A : LoopSl2Alg) (b₁ b₂ : LoopBorelAlg) :
    loopBorelMomentum A (b₁ + b₂) = loopBorelMomentum A b₁ + loopBorelMomentum A b₂ := by
  simp [loopBorelMomentum, map_add, tracePairing_add_right]

theorem loopBorelMomentum_sub_right (A : LoopSl2Alg) (b₁ b₂ : LoopBorelAlg) :
    loopBorelMomentum A (b₁ - b₂) = loopBorelMomentum A b₁ - loopBorelMomentum A b₂ := by
  simp [loopBorelMomentum, map_sub, tracePairing_sub_right]

/-- Momentum map `\langle \mu_D(A, 1), f\partial_\theta \rangle = -\frac{1}{2}\int_{S^1}
\mathrm{tr}(A^2) f\,d\theta` for `\widetilde{\mathrm{Diff}^+}(S^1) \curvearrowright
\mathcal{O}_\ell^{L\bar{G}}` (`3.1.2_Diff.tex`, Eq. (3.18)). -/
@[expose] noncomputable def diffMomentum (A : LoopSl2Alg) (f : SmoothCircleVect) : ℝ :=
  -(1 / 2 : ℝ) * tracePairing A (funMul f A)

theorem diffMomentum_def (A : LoopSl2Alg) (f : SmoothCircleVect) :
    diffMomentum A f = -(1 / 2 : ℝ) * tracePairing A (funMul f A) :=
  rfl

/-- Infinitesimal lift relation `[r_f, A] - r_f' = (f A)'` relating `\mathfrak{X}(S^1)` to
`L\mathfrak{sl}_2(\mathbb{R})` (`3.1.2_Diff.tex`, Eq. (3.16)). -/
@[expose] def IsInfinitesimalLift (A r_f : LoopSl2Alg) (f : SmoothCircleVect) : Prop :=
  ⁅r_f, A⁆ - derivLoopSl2 r_f = derivLoopSl2 (funMul f A)

theorem isInfinitesimalLift_iff (A r_f : LoopSl2Alg) (f : SmoothCircleVect) :
    IsInfinitesimalLift A r_f f ↔ ⁅r_f, A⁆ - derivLoopSl2 r_f = derivLoopSl2 (funMul f A) :=
  Iff.rfl

/-- Universal infinitesimal lift `r_f = -f A` satisfying `[r_f, A] - r_f' = (f A)'` for every
`A \in L\mathfrak{sl}_2(\mathbb{R})` and `f \in \mathfrak{X}(S^1)`. -/
theorem isInfinitesimalLift_neg_funMul (A : LoopSl2Alg) (f : SmoothCircleVect) :
    IsInfinitesimalLift A (-funMul f A) f := by
  rw [isInfinitesimalLift_iff, neg_lie, bracket_funMul_self, neg_zero, zero_sub,
    derivLoopSl2_neg, neg_neg]

private theorem kks_infinitesimalLift_left {A r_f : LoopSl2Alg} {f : SmoothCircleVect}
    (hf : IsInfinitesimalLift A r_f f) (Y : LoopSl2Alg) :
    tracePairing A ⁅r_f, Y⁆ + loopSl2Cocycle r_f Y =
      tracePairing A (funMul f (derivLoopSl2 Y)) := by
  have hArf : ⁅A, r_f⁆ = -derivLoopSl2 r_f - derivLoopSl2 (funMul f A) := by
    have hskew : ⁅A, r_f⁆ = -⁅r_f, A⁆ := (lie_skew A r_f).symm
    have hrf : ⁅r_f, A⁆ = derivLoopSl2 r_f + derivLoopSl2 (funMul f A) := sub_eq_iff_eq_add'.1 hf
    rw [hskew, hrf]
    abel
  rw [tracePairing_lie, hArf, loopSl2Cocycle_def]
  have hlin : tracePairing (-derivLoopSl2 r_f - derivLoopSl2 (funMul f A)) Y =
      -tracePairing (derivLoopSl2 r_f) Y - tracePairing (derivLoopSl2 (funMul f A)) Y := by
    rw [tracePairing_sub_left, tracePairing_neg_left]
  have hibp : tracePairing (derivLoopSl2 (funMul f A)) Y =
      -tracePairing (funMul f A) (derivLoopSl2 Y) := by
    linarith [tracePairing_deriv_right (funMul f A) Y]
  rw [hlin, hibp, tracePairing_funMul_left]
  ring

private theorem kks_infinitesimalLift_right {A r_g : LoopSl2Alg} {g : SmoothCircleVect}
    (hg : IsInfinitesimalLift A r_g g) (X : LoopSl2Alg) :
    tracePairing A ⁅X, r_g⁆ + loopSl2Cocycle X r_g =
      -tracePairing A (funMul g (derivLoopSl2 X)) := by
  have hskew : ⁅X, r_g⁆ = -⁅r_g, X⁆ := (lie_skew X r_g).symm
  rw [hskew, tracePairing_neg_right, loopSl2Cocycle_skew X r_g]
  linarith [kks_infinitesimalLift_left hg X]

private lemma deriv_two_mul_sq_add_two_mul (u v w : SmoothCircleVect) (θ : ℝ) :
    deriv (fun s ↦ (2 : ℝ) * (u s * u s) + (2 : ℝ) * (v s * w s)) θ =
      (4 : ℝ) * (u θ * deriv u θ) + (2 : ℝ) * (v θ * deriv w θ + w θ * deriv v θ) := by
  have h1 : HasDerivAt (fun s ↦ (2 : ℝ) * (u s * u s))
      ((2 : ℝ) * (deriv u θ * u θ + u θ * deriv u θ)) θ :=
    ((u.differentiable θ).hasDerivAt.mul (u.differentiable θ).hasDerivAt).const_mul 2
  have h2 : HasDerivAt (fun s ↦ (2 : ℝ) * (v s * w s))
      ((2 : ℝ) * (deriv v θ * w θ + v θ * deriv w θ)) θ :=
    ((v.differentiable θ).hasDerivAt.mul (w.differentiable θ).hasDerivAt).const_mul 2
  have hsum := h1.add h2
  have hfn : ((fun s ↦ (2 : ℝ) * (u s * u s)) + fun s ↦ (2 : ℝ) * (v s * w s)) =
      fun s ↦ (2 : ℝ) * (u s * u s) + (2 : ℝ) * (v s * w s) := rfl
  rw [← hfn, hsum.deriv]
  ring

/-- **Section 3.1.2 (`3.1.2_Diff.tex`, Eq. (3.19))**: the `2`-cocycle of the
`\widetilde{\mathrm{Diff}^+}(S^1)` momentum map `\mu_D` vanishes identically:
`c_D(f\partial_\theta, g\partial_\theta) = 0`. -/
theorem diffMomentumCocycle_eq_zero {A r_f r_g : LoopSl2Alg} {f g : SmoothCircleVect}
    (hf : IsInfinitesimalLift A r_f f) (hg : IsInfinitesimalLift A r_g g) :
    tracePairing A ⁅r_f, r_g⁆ + loopSl2Cocycle r_f r_g - diffMomentum A ⁅f, g⁆ = 0 := by
  rw [kks_infinitesimalLift_left hf r_g, ← tracePairing_funMul_left]
  have hrg_deriv : derivLoopSl2 r_g = -⁅A, r_g⁆ - derivLoopSl2 (funMul g A) := by
    have hskew : ⁅A, r_g⁆ = -⁅r_g, A⁆ := (lie_skew A r_g).symm
    have hrg : ⁅r_g, A⁆ = derivLoopSl2 r_g + derivLoopSl2 (funMul g A) := sub_eq_iff_eq_add'.1 hg
    rw [hskew, hrg]
    abel
  have horth : tracePairing (funMul f A) (-⁅A, r_g⁆) = 0 := by
    rw [tracePairing_neg_right, tracePairing_lie, bracket_funMul_self, tracePairing_zero_left,
      neg_zero]
  rw [hrg_deriv, tracePairing_sub_right, horth, zero_sub]
  unfold diffMomentum
  rw [derivLoopSl2_funMul, tracePairing_add_right, tracePairing_eq_entries (funMul f A) _,
    tracePairing_eq_entries (funMul f A) _, tracePairing_eq_entries A (funMul ⁅f, g⁆ A)]
  set trA2 : SmoothCircleVect :=
    (2 : ℝ) • SmoothCircleVect.mulVect (diag A) (diag A) +
      (2 : ℝ) • SmoothCircleVect.mulVect (upper A) (lower A)
  have htr_deriv : SmoothCircleVect.derivVect trA2 =
      (4 : ℝ) • SmoothCircleVect.mulVect (diag A) (SmoothCircleVect.derivVect (diag A)) +
        (2 : ℝ) • (SmoothCircleVect.mulVect (upper A) (SmoothCircleVect.derivVect (lower A)) +
          SmoothCircleVect.mulVect (lower A) (SmoothCircleVect.derivVect (upper A))) := by
    ext θ
    simp only [trA2, SmoothCircleVect.derivVect_apply, SmoothCircleVect.add_apply,
      SmoothCircleVect.smul_apply, SmoothCircleVect.mulVect_apply]
    have hcoe : (⇑((2 : ℝ) • SmoothCircleVect.mulVect (diag A) (diag A) +
        (2 : ℝ) • SmoothCircleVect.mulVect (upper A) (lower A))) =
        fun s ↦ (2 : ℝ) * (diag A s * diag A s) + (2 : ℝ) * (upper A s * lower A s) :=
      funext fun s ↦ by simp
    rw [hcoe, deriv_two_mul_sq_add_two_mul (diag A) (upper A) (lower A) θ]
  have hibp := circleIntegral_mulVect_derivVect (SmoothCircleVect.mulVect f g) trA2
  rw [derivVect_mulVect, add_mulVect, circleIntegral_add] at hibp
  have h1 :
      circleIntegral ((2 : ℝ) • SmoothCircleVect.mulVect (diag (funMul f A))
          (diag (funMul (SmoothCircleVect.derivVect g) A)) +
        SmoothCircleVect.mulVect (upper (funMul f A))
          (lower (funMul (SmoothCircleVect.derivVect g) A)) +
        SmoothCircleVect.mulVect (lower (funMul f A))
          (upper (funMul (SmoothCircleVect.derivVect g) A))) =
      circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.mulVect f
        (SmoothCircleVect.derivVect g)) trA2) := by
    congr 1
    ext θ
    simp only [trA2, funMul_diag, funMul_upper, funMul_lower, SmoothCircleVect.add_apply,
      SmoothCircleVect.smul_apply, SmoothCircleVect.mulVect_apply]
    ring
  have h2 :
      circleIntegral ((2 : ℝ) • SmoothCircleVect.mulVect (diag (funMul f A))
          (diag (funMul g (derivLoopSl2 A))) +
        SmoothCircleVect.mulVect (upper (funMul f A)) (lower (funMul g (derivLoopSl2 A))) +
        SmoothCircleVect.mulVect (lower (funMul f A)) (upper (funMul g (derivLoopSl2 A)))) =
      (1 / 2 : ℝ) * circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.mulVect f g)
        (SmoothCircleVect.derivVect trA2)) := by
    rw [← circleIntegral_smul]
    congr 1
    ext θ
    simp only [htr_deriv, funMul_diag, funMul_upper, funMul_lower, derivLoopSl2_diag,
      derivLoopSl2_upper, derivLoopSl2_lower, SmoothCircleVect.add_apply,
      SmoothCircleVect.smul_apply, SmoothCircleVect.mulVect_apply]
    ring
  have h3 :
      circleIntegral ((2 : ℝ) • SmoothCircleVect.mulVect (diag A) (diag (funMul ⁅f, g⁆ A)) +
        SmoothCircleVect.mulVect (upper A) (lower (funMul ⁅f, g⁆ A)) +
        SmoothCircleVect.mulVect (lower A) (upper (funMul ⁅f, g⁆ A))) =
      circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.mulVect f
          (SmoothCircleVect.derivVect g)) trA2) -
        circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.mulVect
          (SmoothCircleVect.derivVect f) g) trA2) := by
    rw [← circleIntegral_sub]
    congr 1
    ext θ
    simp only [trA2, funMul_diag, funMul_upper, funMul_lower, SmoothCircleVect.add_apply,
      SmoothCircleVect.sub_apply, SmoothCircleVect.smul_apply, SmoothCircleVect.mulVect_apply,
      SmoothCircleVect.lie_apply, SmoothCircleVect.derivVect_apply]
    ring
  rw [h1, h2, h3, hibp]
  ring

/-! ### 3. Stabilizer Cocycle Computation (`3.1.3_Stab.tex`, Eq. (3.23)) -/

/-- Sign-consistent right-action combined momentum map
`\mu^R(A, 1)(b, f\partial_\theta) = \langle \mu_D(A, 1), f\partial_\theta \rangle -
\langle \mu_{loop}(A, 1), b \rangle` matching the right-action Lie algebra homomorphism
`(f\partial_\theta, b) \mapsto r_f - b`. -/
@[expose] noncomputable def combinedRightMomentum (A : LoopSl2Alg) (u : DiffBorelLieAlg) : ℝ :=
  diffMomentum A u.right - loopBorelMomentum A u.left.unop

theorem combinedRightMomentum_apply (A : LoopSl2Alg) (u : DiffBorelLieAlg) :
    combinedRightMomentum A u = diffMomentum A u.right - loopBorelMomentum A u.left.unop :=
  rfl

/-- Sign-consistent left-action combined momentum map
`\mu^L(A, 1)(b, f\partial_\theta) = -\langle \mu_D(A, 1), f\partial_\theta \rangle +
\langle \mu_{loop}(A, 1), b \rangle` (`(\frac{1}{2}\mathrm{tr}\,A^2, A^-)`, matching Section 3.3
Eq. (3.39)). -/
@[expose] noncomputable def combinedLeftMomentum (A : LoopSl2Alg) (u : DiffBorelLieAlg) : ℝ :=
  -diffMomentum A u.right + loopBorelMomentum A u.left.unop

theorem combinedLeftMomentum_apply (A : LoopSl2Alg) (u : DiffBorelLieAlg) :
    combinedLeftMomentum A u = -diffMomentum A u.right + loopBorelMomentum A u.left.unop :=
  rfl

/-- Paper combined momentum map `\mu(A, 1)(b, f\partial_\theta) = \langle \mu_D(A, 1),
f\partial_\theta \rangle + \langle \mu_{loop}(A, 1), b \rangle` (`(-\frac{1}{2}\mathrm{tr}\,A^2,
A^-)`, `3.1.3_Stab.tex`, Eq. (3.20)). -/
@[expose] noncomputable def combinedSl2Momentum (A : LoopSl2Alg) (u : DiffBorelLieAlg) : ℝ :=
  diffMomentum A u.right + loopBorelMomentum A u.left.unop

theorem combinedSl2Momentum_apply (A : LoopSl2Alg) (u : DiffBorelLieAlg) :
    combinedSl2Momentum A u = diffMomentum A u.right + loopBorelMomentum A u.left.unop :=
  rfl

private theorem ofLoopBorel_vectFieldDerivLoop (f : SmoothCircleVect) (b : LoopBorelAlg) :
    ofLoopBorel (vectFieldDerivLoop f b) = funMul f (derivLoopSl2 (ofLoopBorel b)) := by
  apply ext_entries
  · simp [vectFieldDerivLoop_diag]
  · simp [vectFieldDerivLoop_upper]
  · simp

private theorem loopSl2Cocycle_stabilizer_eq_quarter_gelfandFuchs
    (l₁ l₂ a : ℝ) (f g : SmoothCircleVect) :
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    loopSl2Cocycle (ofLoopBorel u.left.unop) (ofLoopBorel v.left.unop) =
      (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v := by
  intro u v
  rw [gelfandFuchsCocycle_eq_two_mul u v, loopSl2Cocycle_ofLoopBorel]
  simp only [u, v, stabilizerElement_right]
  have hmul :
      SmoothCircleVect.mulVect
          (LoopBorelAlg.diag (stabilizerElement l₁ l₂ a f).left.unop)
          (SmoothCircleVect.derivVect
            (LoopBorelAlg.diag (stabilizerElement l₁ l₂ a g).left.unop)) =
        (1 / 4 : ℝ) • SmoothCircleVect.mulVect (SmoothCircleVect.derivVect f)
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g)) := by
    simp only [stabilizerElement_left_unop, stabilizerLoopLift_diag]
    ext θ
    simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.smul_apply,
      SmoothCircleVect.derivVect_apply]
    have hcoe : (⇑(-(1 / 2 : ℝ) • SmoothCircleVect.derivVect g)) =
        fun s ↦ -(1 / 2 : ℝ) * SmoothCircleVect.derivVect g s :=
      funext fun s ↦ by simp
    rw [hcoe, deriv_const_mul _ ((SmoothCircleVect.derivVect g).differentiable θ)]
    ring
  rw [hmul, circleIntegral_smul,
    circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect f) (SmoothCircleVect.derivVect g)]
  ring

/-- **Section 3.1.3 (`3.1.3_Stab.tex`, Eq. (3.23), right-action convention)**: for the
homomorphism `(f\partial_\theta, b) \mapsto r_f - b` and `combinedRightMomentum`, the stabilizer
`2`-cocycle equals `(1 / 4) * c_3(f\partial_\theta, g\partial_\theta)`. -/
theorem loopSl2_stabilizerCocycle_right_eq_gelfandFuchs
    {A r_f r_g : LoopSl2Alg} {f g : SmoothCircleVect}
    (hf : IsInfinitesimalLift A r_f f) (hg : IsInfinitesimalLift A r_g g)
    (l₁ l₂ a : ℝ) :
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    (tracePairing A ⁅r_f - Nf, r_g - Ng⁆ + loopSl2Cocycle (r_f - Nf) (r_g - Ng)) -
      combinedRightMomentum A ⁅u, v⁆ =
      (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v := by
  intro u v Nf Ng
  have hbr_expand : ⁅r_f - Nf, r_g - Ng⁆ =
      ⁅r_f, r_g⁆ - ⁅r_f, Ng⁆ - ⁅Nf, r_g⁆ + ⁅Nf, Ng⁆ := by
    rw [sub_lie, lie_sub, lie_sub]
    abel
  have hcoc_expand : loopSl2Cocycle (r_f - Nf) (r_g - Ng) =
      loopSl2Cocycle r_f r_g - loopSl2Cocycle r_f Ng -
        loopSl2Cocycle Nf r_g + loopSl2Cocycle Nf Ng := by
    rw [loopSl2Cocycle_sub_left, loopSl2Cocycle_sub_right, loopSl2Cocycle_sub_right]
    ring
  have hDiff0 := diffMomentumCocycle_eq_zero hf hg
  have hcross1 := kks_infinitesimalLift_left hf Ng
  have hcross2 := kks_infinitesimalLift_right hg Nf
  have h1term :
      tracePairing A ⁅r_f - Nf, r_g - Ng⁆ + loopSl2Cocycle (r_f - Nf) (r_g - Ng) =
        diffMomentum A ⁅f, g⁆ + tracePairing A ⁅Nf, Ng⁆ -
          tracePairing A (funMul f (derivLoopSl2 Ng)) +
          tracePairing A (funMul g (derivLoopSl2 Nf)) + loopSl2Cocycle Nf Ng := by
    rw [hbr_expand, hcoc_expand, tracePairing_add_right, tracePairing_sub_right,
      tracePairing_sub_right]
    linarith
  have h2term : combinedRightMomentum A ⁅u, v⁆ =
      diffMomentum A ⁅f, g⁆ + tracePairing A ⁅Nf, Ng⁆ -
        tracePairing A (funMul f (derivLoopSl2 Ng)) +
        tracePairing A (funMul g (derivLoopSl2 Nf)) := by
    rw [combinedRightMomentum_apply, diffBorelLieAlg_bracket_right, loopBorelMomentum_def,
      ← tracePairing_ofLoopBorel_eq_lowerPart, diffBorelLieAlg_bracket_left_unop]
    have hof : ofLoopBorel (⁅v.left.unop, u.left.unop⁆ +
        vectFieldDerivLoop u.right v.left.unop - vectFieldDerivLoop v.right u.left.unop) =
        ⁅Ng, Nf⁆ + funMul f (derivLoopSl2 Ng) - funMul g (derivLoopSl2 Nf) := by
      rw [map_sub, map_add, ofLoopBorel.map_lie,
        ofLoopBorel_vectFieldDerivLoop, ofLoopBorel_vectFieldDerivLoop]
      simp only [u, v, stabilizerElement_right, Nf, Ng]
    rw [hof, tracePairing_sub_right, tracePairing_add_right, ← lie_skew Nf Ng,
      tracePairing_neg_right]
    simp only [u, v, stabilizerElement_right]
    ring
  have hcoc_gf := loopSl2Cocycle_stabilizer_eq_quarter_gelfandFuchs l₁ l₂ a f g
  linarith

/-- **Section 3.1.3 (`3.1.3_Stab.tex`, Eq. (3.23), left-action convention)**: for the
anti-homomorphism `(f\partial_\theta, b) \mapsto -r_f + b` and `combinedLeftMomentum`
`(\frac{1}{2}\mathrm{tr}\,A^2, A^-)`, the stabilizer `2`-cocycle equals
`-(1 / 4) * c_3(f\partial_\theta, g\partial_\theta)`. -/
theorem loopSl2_stabilizerCocycle_left_eq_neg_gelfandFuchs
    {A r_f r_g : LoopSl2Alg} {f g : SmoothCircleVect}
    (hf : IsInfinitesimalLift A r_f f) (hg : IsInfinitesimalLift A r_g g)
    (l₁ l₂ a : ℝ) :
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    (-(tracePairing A ⁅-r_f + Nf, -r_g + Ng⁆ + loopSl2Cocycle (-r_f + Nf) (-r_g + Ng)) -
        combinedLeftMomentum A ⁅u, v⁆) =
      -(1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v := by
  intro u v Nf Ng
  have hneg1 : -r_f + Nf = -(r_f - Nf) := by abel
  have hneg2 : -r_g + Ng = -(r_g - Ng) := by abel
  have hbr : ⁅-(r_f - Nf), -(r_g - Ng)⁆ = ⁅r_f - Nf, r_g - Ng⁆ := by
    rw [neg_lie, lie_neg, neg_neg]
  have hcoc : loopSl2Cocycle (-(r_f - Nf)) (-(r_g - Ng)) =
      loopSl2Cocycle (r_f - Nf) (r_g - Ng) := by
    rw [loopSl2Cocycle_neg_left, loopSl2Cocycle_neg_right, neg_neg]
  have hmom : combinedLeftMomentum A ⁅u, v⁆ = -combinedRightMomentum A ⁅u, v⁆ := by
    rw [combinedLeftMomentum_apply, combinedRightMomentum_apply]
    ring
  rw [hneg1, hneg2, hbr, hcoc, hmom]
  linarith [loopSl2_stabilizerCocycle_right_eq_gelfandFuchs hf hg l₁ l₂ a]

/-- Exact stabilizer cocycle identity for `r_f + N_f` and `combinedSl2Momentum`, making explicit
the commutator term `2 \langle A^-, [N_f, N_g] \rangle` arising from `[N_g, N_f]` in
`DiffBorelLieAlg`. -/
theorem loopSl2_stabilizerCocycle_add_eq
    {A r_f r_g : LoopSl2Alg} {f g : SmoothCircleVect}
    (hf : IsInfinitesimalLift A r_f f) (hg : IsInfinitesimalLift A r_g g)
    (l₁ l₂ a : ℝ) :
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    (tracePairing A ⁅r_f + Nf, r_g + Ng⁆ + loopSl2Cocycle (r_f + Nf) (r_g + Ng)) -
      combinedSl2Momentum A ⁅u, v⁆ =
      (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v +
        2 * tracePairing (lowerPart A) ⁅Nf, Ng⁆ := by
  intro u v Nf Ng
  have hbr_expand : ⁅r_f + Nf, r_g + Ng⁆ =
      ⁅r_f, r_g⁆ + ⁅r_f, Ng⁆ + ⁅Nf, r_g⁆ + ⁅Nf, Ng⁆ := by
    rw [add_lie, lie_add, lie_add]
    abel
  have hcoc_expand : loopSl2Cocycle (r_f + Nf) (r_g + Ng) =
      loopSl2Cocycle r_f r_g + loopSl2Cocycle r_f Ng +
        loopSl2Cocycle Nf r_g + loopSl2Cocycle Nf Ng := by
    rw [loopSl2Cocycle_add_left, loopSl2Cocycle_add_right, loopSl2Cocycle_add_right]
    ring
  have hDiff0 := diffMomentumCocycle_eq_zero hf hg
  have hcross1 := kks_infinitesimalLift_left hf Ng
  have hcross2 := kks_infinitesimalLift_right hg Nf
  have h1term :
      tracePairing A ⁅r_f + Nf, r_g + Ng⁆ + loopSl2Cocycle (r_f + Nf) (r_g + Ng) =
        diffMomentum A ⁅f, g⁆ + tracePairing A ⁅Nf, Ng⁆ +
          tracePairing A (funMul f (derivLoopSl2 Ng)) -
          tracePairing A (funMul g (derivLoopSl2 Nf)) + loopSl2Cocycle Nf Ng := by
    rw [hbr_expand, hcoc_expand, tracePairing_add_right, tracePairing_add_right,
      tracePairing_add_right]
    linarith
  have h2term : combinedSl2Momentum A ⁅u, v⁆ =
      diffMomentum A ⁅f, g⁆ - tracePairing A ⁅Nf, Ng⁆ +
        tracePairing A (funMul f (derivLoopSl2 Ng)) -
        tracePairing A (funMul g (derivLoopSl2 Nf)) := by
    rw [combinedSl2Momentum_apply, diffBorelLieAlg_bracket_right, loopBorelMomentum_def,
      ← tracePairing_ofLoopBorel_eq_lowerPart, diffBorelLieAlg_bracket_left_unop]
    have hof : ofLoopBorel (⁅v.left.unop, u.left.unop⁆ +
        vectFieldDerivLoop u.right v.left.unop - vectFieldDerivLoop v.right u.left.unop) =
        ⁅Ng, Nf⁆ + funMul f (derivLoopSl2 Ng) - funMul g (derivLoopSl2 Nf) := by
      rw [map_sub, map_add, ofLoopBorel.map_lie,
        ofLoopBorel_vectFieldDerivLoop, ofLoopBorel_vectFieldDerivLoop]
      simp only [u, v, stabilizerElement_right, Nf, Ng]
    rw [hof, tracePairing_sub_right, tracePairing_add_right, ← lie_skew Nf Ng,
      tracePairing_neg_right]
    simp only [u, v, stabilizerElement_right]
    ring
  have hlower : tracePairing A ⁅Nf, Ng⁆ = tracePairing (lowerPart A) ⁅Nf, Ng⁆ := by
    have hlie : ⁅Nf, Ng⁆ = ofLoopBorel ⁅u.left.unop, v.left.unop⁆ :=
      (ofLoopBorel.map_lie u.left.unop v.left.unop).symm
    rw [hlie, tracePairing_ofLoopBorel_eq_lowerPart]
  have hcoc_gf := loopSl2Cocycle_stabilizer_eq_quarter_gelfandFuchs l₁ l₂ a f g
  linarith

/-- When `a = 0` or `\lambda_1/2 + \lambda_2 = 0`, `N_f` and `N_g` are diagonal and commute, so
`r_f + N_f` with `combinedSl2Momentum` directly yields `(1 / 4) * c_3`. -/
theorem loopSl2_stabilizerCocycle_add_eq_gelfandFuchs
    {A r_f r_g : LoopSl2Alg} {f g : SmoothCircleVect}
    (hf : IsInfinitesimalLift A r_f f) (hg : IsInfinitesimalLift A r_g g)
    {l₁ l₂ a : ℝ} (hdeg : a = 0 ∨ l₁ / 2 + l₂ = 0) :
    let u := stabilizerElement l₁ l₂ a f
    let v := stabilizerElement l₁ l₂ a g
    let Nf := ofLoopBorel u.left.unop
    let Ng := ofLoopBorel v.left.unop
    (tracePairing A ⁅r_f + Nf, r_g + Ng⁆ + loopSl2Cocycle (r_f + Nf) (r_g + Ng)) -
      combinedSl2Momentum A ⁅u, v⁆ =
      (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1 u v := by
  intro u v Nf Ng
  have hcomm : ⁅Nf, Ng⁆ = 0 := by
    have hcoef : (1 / 2 : ℝ) * a * (l₁ / 2 + l₂) = 0 := by
      rcases hdeg with ha | hl
      · simp [ha]
      · rw [hl, mul_zero]
    have hlie : ⁅Nf, Ng⁆ = ofLoopBorel ⁅u.left.unop, v.left.unop⁆ :=
      (ofLoopBorel.map_lie u.left.unop v.left.unop).symm
    have hbr0 : ⁅u.left.unop, v.left.unop⁆ = 0 := by
      apply LoopBorelAlg.ext_entries
      · simp
      · simp only [u, v, stabilizerElement_left_unop, LoopBorelAlg.lie_upper,
          stabilizerLoopLift_diag, stabilizerLoopLift_upper, LoopBorelAlg.upper_zero]
        ext θ
        simp only [SmoothCircleVect.smul_apply, SmoothCircleVect.sub_apply,
          SmoothCircleVect.mulVect_apply, SmoothCircleVect.zero_apply]
        have h1 : (1 / 2 : ℝ) * a * (l₁ / 2 + l₂) = 0 := hcoef
        linear_combination
          (2 * (-(1 / 2 : ℝ) * SmoothCircleVect.derivVect f θ *
            SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g) θ -
          -(1 / 2 : ℝ) * SmoothCircleVect.derivVect g θ *
            SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f) θ)) * (-h1)
    rw [hlie, hbr0, map_zero]
  have h := loopSl2_stabilizerCocycle_add_eq hf hg l₁ l₂ a
  dsimp only at h
  rw [h, hcomm, tracePairing_zero_right, mul_zero, add_zero]

/-- Explicit integral and Virasoro expressions for `(1 / 4) * c_3`:
`\frac{1}{4} c_3(f\partial_\theta, g\partial_\theta) = \frac{1}{2}\int_0^{2\pi} f'' g'\,d\theta
= \pi \cdot \omega_{\mathrm{GF}}(f, g)`. -/
theorem quarter_gelfandFuchsCocycle_eq_integral (l₁ l₂ a : ℝ) (f g : SmoothCircleVect) :
    (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1
        (stabilizerElement l₁ l₂ a f) (stabilizerElement l₁ l₂ a g) =
      (1 / 2 : ℝ) * circleIntegral (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
        (SmoothCircleVect.derivVect g)) := by
  rw [gelfandFuchsCocycle_eq_two_mul]
  simp only [stabilizerElement_right]
  ring

theorem quarter_gelfandFuchsCocycle_eq_pi_mul_virasoro (l₁ l₂ a : ℝ) (f g : SmoothCircleVect) :
    (1 / 4 : ℝ) * realTwoCochainEval gelfandFuchsCocycle.1
        (stabilizerElement l₁ l₂ a f) (stabilizerElement l₁ l₂ a g) =
      Real.pi * LieAlgebra.Virasoro.gelfandFuchsCocycle f g := by
  rw [realTwoCochainEval_gelfandFuchsCocycle_eq_virasoro]
  simp only [stabilizerElement_right]
  ring

/-! ### 4. Section 3.1.4: Hill Operators and Drinfeld–Sokolov Reduction (`3.1.4_DS.tex`) -/

/-- **Section 3.1.4 (`3.1.4_DS.tex`, Eq. (3.24))**: the level set `\mu_{loop}^{-1}(\eta)` of
the Borel momentum map consists precisely of loops of the form
`A(\theta) = \begin{pmatrix} 0 & T(\theta) \\ 1 & 0 \end{pmatrix}` with `T \in C^\infty(S^1)`
(the space of Hill operators). -/
theorem mem_loopBorelMomentum_fiber_iff (A : LoopSl2Alg) :
    (∀ b : LoopBorelAlg, loopBorelMomentum A b =
      borelEta (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b⟩)) ↔
      diag A = 0 ∧ lower A = constCircleVect 1 := by
  constructor
  · intro h
    constructor
    · have h0 : 2 * circleIntegral (SmoothCircleVect.mulVect (diag A) (diag A)) = 0 := by
        have h' := h (LoopBorelAlg.mkBorel (diag A) 0)
        rw [loopBorelMomentum_def, tracePairing_eq_entries, borelEta_apply] at h'
        simpa using h'
      have hsq : circleIntegral (SmoothCircleVect.mulVect (diag A) (diag A)) = 0 := by linarith
      exact eq_zero_of_circleIntegral_mulVect_self_eq_zero hsq
    · set r := lower A - constCircleVect 1
      have h0 : circleIntegral (SmoothCircleVect.mulVect (lower A) r) = circleIntegral r := by
        have h' := h (LoopBorelAlg.mkBorel 0 r)
        rw [loopBorelMomentum_def, tracePairing_eq_entries, borelEta_apply] at h'
        simpa using h'
      have hsq : SmoothCircleVect.mulVect r r =
          SmoothCircleVect.mulVect (lower A) r - r := by
        ext θ
        simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.sub_apply, r,
          constCircleVect_apply]
        ring
      have hr0 : circleIntegral (SmoothCircleVect.mulVect r r) = 0 := by
        rw [hsq, circleIntegral_sub]
        linarith
      exact sub_eq_zero.1 (eq_zero_of_circleIntegral_mulVect_self_eq_zero hr0)
  · rintro ⟨hdiag, hlower⟩ b
    rw [loopBorelMomentum_def, tracePairing_eq_entries, borelEta_apply]
    have hmul : SmoothCircleVect.mulVect (constCircleVect 1) (LoopBorelAlg.upper b) =
        LoopBorelAlg.upper b := by
      ext θ
      simp [constCircleVect_apply]
    simp [hdiag, hlower, hmul]

/-- The Hill operator loop `A_T(\theta) = \begin{pmatrix} 0 & T(\theta) \\ 1 & 0 \end{pmatrix}`
associated to a smooth periodic potential `T \in C^\infty(S^1)` (`3.1.4_DS.tex`, Eq. (3.24)). -/
@[expose] def hillOperator (T : SmoothCircleVect) : LoopSl2Alg :=
  mkSl2 0 T (constCircleVect 1)

@[simp] theorem hillOperator_diag (T : SmoothCircleVect) : diag (hillOperator T) = 0 :=
  mkSl2_diag _ _ _
@[simp] theorem hillOperator_upper (T : SmoothCircleVect) : upper (hillOperator T) = T :=
  mkSl2_upper _ _ _
@[simp] theorem hillOperator_lower (T : SmoothCircleVect) :
    lower (hillOperator T) = constCircleVect 1 :=
  mkSl2_lower _ _ _

theorem hillOperator_mem_loopBorelMomentum_fiber (T : SmoothCircleVect) :
    ∀ b : LoopBorelAlg, loopBorelMomentum (hillOperator T) b =
      borelEta (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b⟩) :=
  (mem_loopBorelMomentum_fiber_iff (hillOperator T)).2
    ⟨hillOperator_diag T, hillOperator_lower T⟩

theorem exists_hillOperator_of_mem_loopBorelMomentum_fiber {A : LoopSl2Alg}
    (h : ∀ b : LoopBorelAlg, loopBorelMomentum A b =
      borelEta (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨b⟩)) :
    ∃ T : SmoothCircleVect, A = hillOperator T := by
  rcases (mem_loopBorelMomentum_fiber_iff A).1 h with ⟨hd, hl⟩
  refine ⟨upper A, ?_⟩
  apply ext_entries
  · simp [hd]
  · simp
  · simp [hl]

/-- Affine hyperplane `H_{-1} = \{-\partial + A \mid A \in L\mathfrak{gl}_2(\mathbb{R})\} \subset
\widehat{L\mathfrak{gl}_2}^*` at central level `a = -1` (`3.1.4_DS.tex`, line 20). -/
@[expose] def dsHyperplane (A : SmoothMatrixLoop 2) :
    LieAlgebra.Virasoro.SmoothKacMoodyDual 2 :=
  ⟨A, -1⟩

@[simp]
theorem dsHyperplane_conn (A : SmoothMatrixLoop 2) : (dsHyperplane A).conn = A :=
  rfl

@[simp]
theorem dsHyperplane_central (A : SmoothMatrixLoop 2) : (dsHyperplane A).central = -1 :=
  rfl

/-- Invariance of the hyperplane `H_{-1}` (`central = -1`) under the Kac–Moody coadjoint action
of `L\mathrm{GL}_2(\mathbb{R})` (`3.1.4_DS.tex`, line 20). -/
theorem kacMoodyCoadjointAct_dsHyperplane_central (g : SmoothMatrixLoopGroup 2)
    (A : SmoothMatrixLoop 2) :
    (kacMoodyCoadjointAct g (dsHyperplane A)).central = -1 :=
  kacMoodyCoadjointAct_central g (dsHyperplane A)

/-- The lower-triangular unipotent loop group `LN_- \le L\mathrm{GL}_2(\mathbb{R})` consisting of
loops taking values in `\begin{pmatrix} 1 & 0 \\ c(\theta) & 1 \end{pmatrix}`
(`3.1.4_DS.tex`, line 22). -/
@[expose] def LoopLowerUnipotentGroup : Subgroup (SmoothMatrixLoopGroup 2) where
  carrier := {g | ∀ θ : ℝ, g θ 0 0 = 1 ∧ g θ 0 1 = 0 ∧ g θ 1 1 = 1}
  one_mem' θ := by
    simp [SmoothMatrixLoopGroup.one_apply]
  mul_mem' {g h} hg hh θ := by
    rcases hg θ with ⟨hg00, hg01, hg11⟩
    rcases hh θ with ⟨hh00, hh01, hh11⟩
    rw [SmoothMatrixLoopGroup.mul_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hg00, hg01, hh00]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hg00, hg01, hh01, hh11]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hg11, hh01, hh11]
  inv_mem' {g} hg θ := by
    rcases hg θ with ⟨hg00, hg01, hg11⟩
    rw [SmoothMatrixLoopGroup.inv_apply]
    have hmul : g θ * (g θ)⁻¹ = 1 := g.mul_inv_self_apply θ
    have h01 : (g θ)⁻¹ 0 1 = 0 := by
      have h : (g θ * (g θ)⁻¹) 0 1 = 0 := by simp [hmul]
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hg00, hg01] using h
    have h00 : (g θ)⁻¹ 0 0 = 1 := by
      have h : (g θ * (g θ)⁻¹) 0 0 = 1 := by simp [hmul]
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hg00, hg01] using h
    have h11 : (g θ)⁻¹ 1 1 = 1 := by
      have h : (g θ * (g θ)⁻¹) 1 1 = 1 := by simp [hmul]
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, hg11] using h
    exact ⟨h00, h01, h11⟩

@[simp]
theorem mem_loopLowerUnipotentGroup_iff (g : SmoothMatrixLoopGroup 2) :
    g ∈ LoopLowerUnipotentGroup ↔ ∀ θ : ℝ, g θ 0 0 = 1 ∧ g θ 0 1 = 0 ∧ g θ 1 1 = 1 :=
  Iff.rfl

@[simp]
theorem LoopLowerUnipotentGroup.entry_zero_zero (g : LoopLowerUnipotentGroup) (θ : ℝ) :
    g.1 θ 0 0 = 1 :=
  (g.2 θ).1

@[simp]
theorem LoopLowerUnipotentGroup.entry_zero_one (g : LoopLowerUnipotentGroup) (θ : ℝ) :
    g.1 θ 0 1 = 0 :=
  (g.2 θ).2.1

@[simp]
theorem LoopLowerUnipotentGroup.entry_one_one (g : LoopLowerUnipotentGroup) (θ : ℝ) :
    g.1 θ 1 1 = 1 :=
  (g.2 θ).2.2

/-- Natural projection `\Phi : H_{-1} \to L\mathfrak{n}_+` extracting the strictly
upper-triangular part `\begin{pmatrix} 0 & A_{01} \\ 0 & 0 \end{pmatrix}`
(`3.1.4_DS.tex`, line 22). -/
@[expose] def dsProjection (A : SmoothMatrixLoop 2) : SmoothMatrixLoop 2 where
  toFun θ := !![0, A θ 0 1; 0, 0]
  contDiff_entry i j := by
    fin_cases i <;> fin_cases j
    · exact contDiff_const
    · exact A.contDiff_entry 0 1
    · exact contDiff_const
    · exact contDiff_const
  periodic θ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A.periodic_entry 0 1 θ]

@[simp, grind =]
theorem dsProjection_apply (A : SmoothMatrixLoop 2) (θ : ℝ) :
    dsProjection A θ = !![0, A θ 0 1; 0, 0] :=
  rfl

/-- The regular nilpotent element `\Lambda = \begin{pmatrix} 0 & -1 \\ 0 & 0 \end{pmatrix} \in
L\mathfrak{n}_+` (`3.1.4_DS.tex`, lines 23–25). -/
@[expose] def dsLambda : SmoothMatrixLoop 2 where
  toFun _ := !![0, -1; 0, 0]
  contDiff_entry i j := by
    fin_cases i <;> fin_cases j <;> exact contDiff_const
  periodic _ := rfl

@[simp, grind =]
theorem dsLambda_apply (θ : ℝ) : dsLambda θ = !![0, -1; 0, 0] :=
  rfl

private theorem dsProjection_eq_dsLambda_of_entry {M : SmoothMatrixLoop 2}
    (h : ∀ θ : ℝ, M θ 0 1 = -1) : dsProjection M = dsLambda := by
  ext θ i j
  fin_cases i <;> fin_cases j <;> simp [h θ]

private theorem conj_dsLambda_entry_zero_one (g : LoopLowerUnipotentGroup) (θ : ℝ) :
    (g.1 θ * dsLambda θ * (g.1 θ)⁻¹) 0 1 = -1 := by
  have hinv01 : (g.1 θ)⁻¹ 0 1 = 0 := (g⁻¹.2 θ).2.1
  have hinv11 : (g.1 θ)⁻¹ 1 1 = 1 := (g⁻¹.2 θ).2.2
  simp [Matrix.mul_apply, Fin.sum_univ_two, hinv01, hinv11]

/-- **Section 3.1.4 (`3.1.4_DS.tex`, lines 22–25)**: `\Lambda = \begin{pmatrix} 0 & -1 \\ 0 & 0
\end{pmatrix}` is fixed under the `LN_-`-conjugation action projected to `L\mathfrak{n}_+`. -/
theorem dsProjection_conj_dsLambda_fixed (g : LoopLowerUnipotentGroup) :
    dsProjection (SmoothMatrixLoop.mulLoop
      (SmoothMatrixLoop.mulLoop g.1.toLoop dsLambda) g.1⁻¹.toLoop) = dsLambda := by
  refine dsProjection_eq_dsLambda_of_entry fun θ ↦ ?_
  simpa [SmoothMatrixLoop.mulLoop_apply] using conj_dsLambda_entry_zero_one g θ

/-- **Section 3.1.4 (`3.1.4_DS.tex`, lines 22–25)**: `\Phi(\mathrm{Ad}^*_g(\partial + \Lambda)) =
\Lambda` for every `g \in LN_-` under the Kac–Moody coadjoint action on `H_{-1}`. -/
theorem dsProjection_coadjoint_dsLambda_fixed (g : LoopLowerUnipotentGroup) :
    dsProjection (kacMoodyCoadjointAct g.1 (dsHyperplane dsLambda)).conn = dsLambda := by
  refine dsProjection_eq_dsLambda_of_entry fun θ ↦ ?_
  rw [kacMoodyCoadjointAct_conn_apply]
  have hd00 : deriv (fun s ↦ g.1 s 0 0) θ = 0 := by
    have hfun : (fun s ↦ g.1 s 0 0) = fun _ ↦ (1 : ℝ) :=
      funext (LoopLowerUnipotentGroup.entry_zero_zero g)
    rw [hfun]
    exact deriv_const θ (1 : ℝ)
  have hd01 : deriv (fun s ↦ g.1 s 0 1) θ = 0 := by
    have hfun : (fun s ↦ g.1 s 0 1) = fun _ ↦ (0 : ℝ) :=
      funext (LoopLowerUnipotentGroup.entry_zero_one g)
    rw [hfun]
    exact deriv_const θ (0 : ℝ)
  have hmc01 : (SmoothMatrixLoop.derivLoop 2 g.1.toLoop θ * (g.1 θ)⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, SmoothMatrixLoop.derivLoop_apply,
      SmoothMatrixLoopGroup.toLoop_apply]
    rw [hd00, hd01]
    ring
  have hconj := conj_dsLambda_entry_zero_one g θ
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, dsHyperplane_conn,
    dsHyperplane_central]
  linarith

end Papers.arxiv_2509_16169
