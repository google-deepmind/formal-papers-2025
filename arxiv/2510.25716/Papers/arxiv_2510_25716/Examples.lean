module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v2), https://arxiv.org/abs/2510.25716v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25716.QuadraticGames

/-!
# Motivating Examples and Counterexamples for GDA, CGD, and SGA

This module formalizes the explicit 1D motivating example, Neumann CGD inverse bound, indefinite
potential game counterexample, and variable-skew non-cocoercivity counterexample from Vater, Foglia,
Colao, and Borzì, *A Low-Rank Symplectic Gradient Adjustment Method for Computing Nash Equilibria*
(`arXiv:2510.25716v2`, Sections 1, 3, and 4.2):

* Motivating bilinear-quadratic game `(eNEsimple)` (`main.tex:357-434`): unique Nash equilibrium
  `(0, 0)`, 4-cycle non-convergence of GDA at `η = 1`, `0.58`-rate Euclidean contraction of GDA at
  `η = 0.7`, one-step convergence of exact CGD at `η = 1`, and `(1/√2)`-norm-rate
  (`1/2`-squared-norm-rate) linear contraction of SGA at `η = 1, τ = 1/2`.
* First-order Neumann approximation error bound for the CGD block inverse `(MCGD)`
  (`main.tex:397-409`).
* Indefinite quadratic potential game (`ex:quadratic_game`, `main.tex:768-793`): invertible
  indefinite game Hessian (`det = -5`, eigenvalues `-1` and `5`) with zero skew part (`A = 0`),
  non-stability of `(0, 0)`, exponential divergence of GDA/SGA along `(ε, -ε)` for all `η > 0`,
  and exact potential function `φ(x, y) = x² + y² + 3 x y`.
* Variable-skew non-cocoercivity counterexample (`ex:counterexample-variable-skew`,
  `main.tex:1217-1335`): Nash equilibrium `(0, 0)` with positive semidefinite `S(x, y)` on
  `|x| ≤ 2` whose variable skew-corrected field `Γ_τ` fails local monotonicity and local
  cocoercivity in every neighbourhood of `(0, 0)`.

## Source correspondence

* Equation `(eNEsimple)` and CGD/SGA motivating comparison (`main.tex:357-434`):
  `motivatingGameF`, `motivatingGameG`, `motivatingGame_unique_ne`, `motivatingGame_gda_cycle`,
  `motivatingGame_gda_not_tendsto_zero`, `motivatingGame_gda_07_contraction`,
  `motivatingGame_exactCGD_oneStep`, `motivatingGame_sga_step_eq`, `motivatingGame_sga_contraction`.
* Equation `(MCGD)` Neumann approximation (`main.tex:397-409`): `mcgd_neumann_approximation`.
* `ex:quadratic_game` and potential remark (`main.tex:768-793`): `indefiniteQuadGameF`,
  `indefiniteQuadGameG`, `indefiniteQuadGame_isNE`, `indefiniteQuadGame_hessian_entries`,
  `indefiniteQuadGame_hessian_isUnit_and_eigenvalues`, `indefiniteQuadGame_not_SNE`,
  `indefiniteQuadGame_sga_diverges`, `indefiniteQuadGame_potential`.
* `ex:counterexample-variable-skew` (`main.tex:1217-1335`): `counterexampleSkewF`,
  `counterexampleSkewG`, `counterexampleSkew_isNE`, `counterexampleSkew_symm_posSemidef`,
  `counterexampleSkew_not_locally_monotone`, `counterexampleSkew_not_locally_cocoercive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25716

open Filter Topology
open scoped InnerProductSpace Matrix

private lemma ex_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin v).ofLp i = (A.mulVec v.ofLp) i :=
  rfl

private lemma ex_mul_toEuclideanLin_apply {m n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private lemma ex_one_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v := by
  ext i
  exact congrFun (Matrix.one_mulVec v.ofLp) i

private lemma ex_add_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.add_mulVec A B v.ofLp) i

private lemma ex_smul_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.smul_mulVec c A v.ofLp) i

section ScalarEuclideanHelpers

/-- Construct a 1D Euclidean pair `(x, y)` from real scalars `x y : ℝ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def mkPair1D (x y : ℝ) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ y))

theorem mkPair1D_def (x y : ℝ) :
    mkPair1D x y = (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ y)) :=
  rfl

@[simp]
theorem mkPair1D_fst_apply (x y : ℝ) (i : Fin 1) :
    (mkPair1D x y).1.ofLp i = x :=
  rfl

@[simp]
theorem mkPair1D_snd_apply (x y : ℝ) (i : Fin 1) :
    (mkPair1D x y).2.ofLp i = y :=
  rfl

theorem mkPair1D_zero :
    (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = mkPair1D 0 0 := by
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> rfl

theorem mkPair1D_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    mkPair1D x₁ y₁ = mkPair1D x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrFun (congrArg WithLp.ofLp (congrArg Prod.fst h)) 0,
      congrFun (congrArg WithLp.ofLp (congrArg Prod.snd h)) 0⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem eq_mkPair1D (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    w = mkPair1D (w.1.ofLp 0) (w.2.ofLp 0) := by
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> rfl

/-- Construct a 1D Euclidean vector `(x, y) ∈ ℝ^{1+1}` from real scalars `x y : ℝ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def mkVec1D (x y : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  sumEuclideanEquiv 1 1 (mkPair1D x y)

theorem mkVec1D_def (x y : ℝ) :
    mkVec1D x y = sumEuclideanEquiv 1 1 (mkPair1D x y) :=
  rfl

@[simp]
theorem mkVec1D_apply_inl (x y : ℝ) (i : Fin 1) :
    (mkVec1D x y).ofLp (Sum.inl i) = x :=
  rfl

@[simp]
theorem mkVec1D_apply_inr (x y : ℝ) (j : Fin 1) :
    (mkVec1D x y).ofLp (Sum.inr j) = y :=
  rfl

theorem mkVec1D_zero : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) = mkVec1D 0 0 := by
  ext k
  cases k <;> rfl

theorem eq_mkVec1D (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    z = mkVec1D (z.ofLp (Sum.inl 0)) (z.ofLp (Sum.inr 0)) := by
  ext k
  cases k with
  | inl i => fin_cases i; rfl
  | inr j => fin_cases j; rfl

theorem sumEuclideanEquiv_symm_mkVec1D (x y : ℝ) :
    (sumEuclideanEquiv 1 1).symm (mkVec1D x y) = mkPair1D x y :=
  (sumEuclideanEquiv 1 1).symm_apply_apply (mkPair1D x y)

/-- Helper to evaluate `partialGradX` on a 1D game given a scalar derivative formula. -/
theorem partialGradX_1D_eq
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ}
    {w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (WithLp.toLp 2 (fun _ : Fin 1 ↦ t), w.2)) d (w.1.ofLp 0)) :
    partialGradX f w = WithLp.toLp 2 (fun _ : Fin 1 ↦ d) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_partialGradX_eq]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x, w.2)) =
      (fun t : ℝ ↦ f (WithLp.toLp 2 (fun _ : Fin 1 ↦ t), w.2)) ∘ (fun x ↦ x.ofLp 0) := by
    ext x
    congr 1
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    rfl
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0) w.1 :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 1 ↦ ℝ) w.1 0
  have hcomp_deriv := hd.hasFDerivAt.comp w.1 hlin
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x, w.2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0)) w.1 := by
    rw [hcomp]
    exact hcomp_deriv
  rw [hf.fderiv]
  simp [PiLp.inner_apply, mul_comm]

/-- Helper to evaluate `partialGradY` on a 1D game given a scalar derivative formula. -/
theorem partialGradY_1D_eq
    {g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ}
    {w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ g (w.1, WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) d (w.2.ofLp 0)) :
    partialGradY g w = WithLp.toLp 2 (fun _ : Fin 1 ↦ d) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_partialGradY_eq]
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (w.1, y)) =
      (fun t : ℝ ↦ g (w.1, WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) ∘ (fun y ↦ y.ofLp 0) := by
    ext y
    congr 1
    refine Prod.ext rfl ?_
    ext i
    fin_cases i
    rfl
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0) w.2 :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 1 ↦ ℝ) w.2 0
  have hcomp_deriv := hd.hasFDerivAt.comp w.2 hlin
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (w.1, y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0)) w.2 := by
    rw [hcomp]
    exact hcomp_deriv
  rw [hg.fderiv]
  simp [PiLp.inner_apply, mul_comm]

/-- First coordinate projection on 1D strategy pairs as a continuous linear map. -/
@[nolint defsWithUnderscore, expose]
noncomputable def fstCoord1D :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))

/-- Second coordinate projection on 1D strategy pairs as a continuous linear map. -/
@[nolint defsWithUnderscore, expose]
noncomputable def sndCoord1D :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))

@[simp]
theorem fstCoord1D_apply (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fstCoord1D w = w.1.ofLp 0 :=
  rfl

@[simp]
theorem sndCoord1D_apply (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    sndCoord1D w = w.2.ofLp 0 :=
  rfl

theorem hasFDerivAt_fstCoord1D
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ u.1.ofLp 0)
      fstCoord1D w :=
  (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 1 ↦ ℝ) w.1 0).comp w
    hasFDerivAt_fst

theorem hasFDerivAt_sndCoord1D
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ u.2.ofLp 0)
      sndCoord1D w :=
  (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 1 ↦ ℝ) w.2 0).comp w
    hasFDerivAt_snd

/-- Helper to read the four entries of `gameHessian f g w` from the Fréchet derivatives of the
two scalar components of `gameGradient f g`. -/
theorem gameHessian_1D_entries
    {f g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ}
    {w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    {L₁ L₂ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ}
    (h₁ : HasFDerivAt (fun u ↦ (gameGradient f g u).1.ofLp 0) L₁ w)
    (h₂ : HasFDerivAt (fun u ↦ (gameGradient f g u).2.ofLp 0) L₂ w) :
    gameHessian f g w (Sum.inl 0) (Sum.inl 0) = L₁ (mkPair1D 1 0) ∧
      gameHessian f g w (Sum.inl 0) (Sum.inr 0) = L₁ (mkPair1D 0 1) ∧
      gameHessian f g w (Sum.inr 0) (Sum.inl 0) = L₂ (mkPair1D 1 0) ∧
      gameHessian f g w (Sum.inr 0) (Sum.inr 0) = L₂ (mkPair1D 0 1) := by
  have hdecomp : gameGradient f g =
      fun u ↦ (gameGradient f g u).1.ofLp 0 • mkPair1D 1 0 +
        (gameGradient f g u).2.ofLp 0 • mkPair1D 0 1 := by
    ext u i <;> fin_cases i <;> simp
  have hdF : HasFDerivAt (gameGradient f g)
      (L₁.smulRight (mkPair1D 1 0) + L₂.smulRight (mkPair1D 0 1)) w := by
    rw [hdecomp]
    exact (h₁.smul_const (mkPair1D 1 0)).add (h₂.smul_const (mkPair1D 0 1))
  have he1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) =
      mkPair1D 1 0 := by
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [EuclideanSpace.single]
  have he2 : ((0 : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      mkPair1D 0 1 := by
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [EuclideanSpace.single]
  rw [gameHessian_apply, gameHessian_apply, gameHessian_apply, gameHessian_apply, hdF.fderiv]
  simp [Sum.elim_inl, Sum.elim_inr, he1, he2]

end ScalarEuclideanHelpers

section MotivatingExample

/-- Player 1 objective `f(x, y) = (1/2) x² + x y` of the motivating game `(eNEsimple)`. -/
@[nolint defsWithUnderscore]
noncomputable def motivatingGameF
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (w.1.ofLp 0) ^ 2 + (w.1.ofLp 0) * (w.2.ofLp 0)

/-- Player 2 objective `g(x, y) = (1/2) y² - x y` of the motivating game `(eNEsimple)`. -/
@[nolint defsWithUnderscore]
noncomputable def motivatingGameG
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (w.2.ofLp 0) ^ 2 - (w.1.ofLp 0) * (w.2.ofLp 0)

/-- Explicit game gradient formula for `(eNEsimple)`. -/
theorem motivatingGame_gameGradient
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gameGradient motivatingGameF motivatingGameG w =
      mkPair1D (w.1.ofLp 0 + w.2.ofLp 0) (w.2.ofLp 0 - w.1.ofLp 0) := by
  refine Prod.ext ?_ ?_
  · rw [gameGradient_fst]
    refine partialGradX_1D_eq ?_
    dsimp [motivatingGameF]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + t * w.2.ofLp 0)
        ((1 / 2 : ℝ) * (2 * (w.1.ofLp 0) ^ 1) + 1 * w.2.ofLp 0) (w.1.ofLp 0) :=
      ((hasDerivAt_pow 2 (w.1.ofLp 0)).const_mul (1 / 2 : ℝ)).add
        ((hasDerivAt_id (w.1.ofLp 0)).mul_const (w.2.ofLp 0))
    convert h1 using 1
    ring
  · rw [gameGradient_snd]
    refine partialGradY_1D_eq ?_
    dsimp [motivatingGameG]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - w.1.ofLp 0 * t)
        ((1 / 2 : ℝ) * (2 * (w.2.ofLp 0) ^ 1) - w.1.ofLp 0 * 1) (w.2.ofLp 0) :=
      ((hasDerivAt_pow 2 (w.2.ofLp 0)).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_id (w.2.ofLp 0)).const_mul (w.1.ofLp 0))
    convert h1 using 1
    ring

/-- **Motivating game `(eNEsimple)` (`main.tex:363-365`)**: `(0, 0)` is the unique Nash
equilibrium of `f(x, y) = (1/2) x² + x y`, `g(x, y) = (1/2) y² - x y`. -/
theorem motivatingGame_unique_ne
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    IsTwoPlayerNashEquilibrium motivatingGameF motivatingGameG w ↔ w = 0 := by
  rw [isTwoPlayerNashEquilibrium_iff]
  constructor
  · rintro ⟨hx, hy⟩
    have hx0 := hx 0
    have hx2 := hx (WithLp.toLp 2 (fun _ : Fin 1 ↦ -(w.1.ofLp 0 + w.2.ofLp 0)))
    have hy0 := hy 0
    have hy2 := hy (WithLp.toLp 2 (fun _ : Fin 1 ↦ w.1.ofLp 0 - w.2.ofLp 0))
    simp only [motivatingGameF, motivatingGameG, WithLp.ofLp_zero, Pi.zero_apply]
      at hx0 hx2 hy0 hy2
    have hsum : w.1.ofLp 0 + w.2.ofLp 0 = 0 := by nlinarith
    have hdiff : w.2.ofLp 0 - w.1.ofLp 0 = 0 := by nlinarith
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [motivatingGameF, Prod.fst_zero, Prod.snd_zero, WithLp.ofLp_zero, Pi.zero_apply]
      nlinarith [sq_nonneg (x.ofLp 0)]
    · simp only [motivatingGameG, Prod.fst_zero, Prod.snd_zero, WithLp.ofLp_zero, Pi.zero_apply]
      nlinarith [sq_nonneg (y.ofLp 0)]

/-- **Motivating game GDA cycle (`main.tex:367-369`)**: with stepsize `η = 1` and initial point
`(1, 1)`, the GDA iterates `z_{k+1} = z_k - F(z_k)` cycle with period 4 through
`(1, 1) → (-1, 1) → (-1, -1) → (1, -1)` and never converge to `(0, 0)`. -/
theorem motivatingGame_gda_cycle (k : ℕ) :
    let F : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ sumEuclideanEquiv 1 1
        (gameGradient motivatingGameF motivatingGameG ((sumEuclideanEquiv 1 1).symm z))
    (forwardStepOp F 1)^[k] (mkVec1D 1 1) =
      match k % 4 with
      | 0 => mkVec1D 1 1
      | 1 => mkVec1D (-1) 1
      | 2 => mkVec1D (-1) (-1)
      | _ => mkVec1D 1 (-1) := by
  intro F
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hstep : ∀ a b : ℝ, forwardStepOp F 1 (mkVec1D a b) = mkVec1D (-b) a := by
      intro a b
      rw [forwardStepOp_apply, one_smul]
      dsimp [F]
      rw [sumEuclideanEquiv_symm_mkVec1D, motivatingGame_gameGradient]
      ext i
      cases i with
      | inl j =>
        fin_cases j
        simp only [PiLp.sub_apply, mkVec1D_apply_inl, sumEuclideanEquiv_apply_inl,
          mkPair1D_fst_apply, mkPair1D_snd_apply]
        ring
      | inr j =>
        fin_cases j
        simp only [PiLp.sub_apply, mkVec1D_apply_inr, sumEuclideanEquiv_apply_inr,
          mkPair1D_fst_apply, mkPair1D_snd_apply]
        ring
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
    · have h1 : (k + 1) % 4 = 1 := by omega
      rw [h, h1]
      exact hstep 1 1
    · have h1 : (k + 1) % 4 = 2 := by omega
      rw [h, h1]
      exact hstep (-1) 1
    · have h1 : (k + 1) % 4 = 3 := by omega
      rw [h, h1]
      have hs := hstep (-1) (-1)
      rw [neg_neg] at hs
      exact hs
    · have h1 : (k + 1) % 4 = 0 := by omega
      rw [h, h1]
      have hs := hstep 1 (-1)
      rw [neg_neg] at hs
      exact hs

/-- Because the period-4 GDA orbit remains at `(1, 1)` along `4 * m`, it does not converge to
`(0, 0)`. -/
theorem motivatingGame_gda_not_tendsto_zero :
    let F : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ sumEuclideanEquiv 1 1
        (gameGradient motivatingGameF motivatingGameG ((sumEuclideanEquiv 1 1).symm z))
    ¬ Tendsto (fun k ↦ (forwardStepOp F 1)^[k] (mkVec1D 1 1)) atTop (𝓝 0) := by
  dsimp only
  intro ht
  let F : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun z ↦ sumEuclideanEquiv 1 1
      (gameGradient motivatingGameF motivatingGameG ((sumEuclideanEquiv 1 1).symm z))
  have hsub : Tendsto (fun m ↦ (forwardStepOp F 1)^[4 * m] (mkVec1D 1 1)) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 4 h)
      fun b ↦ ⟨b, by omega⟩)
  have hconst : (fun m : ℕ ↦ (forwardStepOp F 1)^[4 * m] (mkVec1D 1 1)) =
      fun _ ↦ mkVec1D 1 1 := by
    ext m
    rw [motivatingGame_gda_cycle]
    have hm : (4 * m) % 4 = 0 := Nat.mul_mod_right 4 m
    simp [hm]
  rw [hconst, tendsto_const_nhds_iff] at hsub
  have h1 : (mkVec1D 1 1).ofLp (Sum.inl 0) =
      (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)).ofLp (Sum.inl 0) :=
    congrFun (congrArg WithLp.ofLp hsub) (Sum.inl 0)
  simp at h1

/-- **Motivating game GDA contraction at `η = 0.7` (`main.tex:365-367`)**: with stepsize `η = 0.7`,
each GDA step shrinks the squared Euclidean norm by `(1 - 0.7)² + 0.7² = 0.58`, so the spiraling
iterates converge geometrically to `(0, 0)` from every initial point `(x₀, y₀)`. -/
theorem motivatingGame_gda_07_contraction (x₀ y₀ : ℝ) :
    let F : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ sumEuclideanEquiv 1 1
        (gameGradient motivatingGameF motivatingGameG ((sumEuclideanEquiv 1 1).symm z))
    (∀ k : ℕ,
      ‖(forwardStepOp F (0.7 : ℝ))^[k] (mkVec1D x₀ y₀)‖ ^ 2 =
        (0.58 : ℝ) ^ k * ‖mkVec1D x₀ y₀‖ ^ 2) ∧
    Tendsto (fun k ↦ (forwardStepOp F (0.7 : ℝ))^[k] (mkVec1D x₀ y₀)) atTop (𝓝 0) := by
  dsimp only
  let F : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun z ↦ sumEuclideanEquiv 1 1
      (gameGradient motivatingGameF motivatingGameG ((sumEuclideanEquiv 1 1).symm z))
  let T := forwardStepOp F (0.7 : ℝ)
  have hstep : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ‖T z‖ ^ 2 = (0.58 : ℝ) * ‖z‖ ^ 2 := by
    intro z
    rw [eq_mkVec1D z]
    change ‖forwardStepOp F (0.7 : ℝ) (mkVec1D (z.ofLp (Sum.inl 0)) (z.ofLp (Sum.inr 0)))‖ ^ 2 =
      (0.58 : ℝ) * ‖mkVec1D (z.ofLp (Sum.inl 0)) (z.ofLp (Sum.inr 0))‖ ^ 2
    rw [forwardStepOp_apply]
    dsimp [F]
    rw [sumEuclideanEquiv_symm_mkVec1D, motivatingGame_gameGradient,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, mkVec1D_apply_inl, mkVec1D_apply_inr,
      sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr, mkPair1D_fst_apply,
      mkPair1D_snd_apply, Real.norm_eq_abs, sq_abs]
    ring
  have hnorm_sq : ∀ k : ℕ, ‖T^[k] (mkVec1D x₀ y₀)‖ ^ 2 =
      (0.58 : ℝ) ^ k * ‖mkVec1D x₀ y₀‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hstep, ih, pow_succ']
      ring
  refine ⟨hnorm_sq, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := ‖mkVec1D x₀ y₀‖ ^ 2
  have hlim : Tendsto (fun k : ℕ ↦ (0.58 : ℝ) ^ k * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const C
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt : ‖T^[k] (mkVec1D x₀ y₀)‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq k]
    have := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))] at this
    exact this
  rw [dist_zero_right]
  change ‖T^[k] (mkVec1D x₀ y₀)‖ < ε
  nlinarith [norm_nonneg (T^[k] (mkVec1D x₀ y₀))]

theorem motivatingGame_mixedHessians
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    mixedHessianXY motivatingGameF w = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      mixedHessianYX motivatingGameG w = -(1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      gameHessianSkew motivatingGameF motivatingGameG w =
        Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 (-1) 0 := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let Lx : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) := (fstCoord1D + sndCoord1D).smulRight e₁
  let Ly : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) := (sndCoord1D - fstCoord1D).smulRight e₁
  have hpx : partialGradX motivatingGameF = Lx := by
    ext u i
    fin_cases i
    rw [← gameGradient_fst, motivatingGame_gameGradient]
    simp [Lx, e₁]
  have hpy : partialGradY motivatingGameG = Ly := by
    ext u j
    fin_cases j
    rw [← gameGradient_snd, motivatingGame_gameGradient]
    simp [Ly, e₁]
  have hG : gameGradient motivatingGameF motivatingGameG = Lx.prod Ly := by
    ext u <;> simp [gameGradient_def, hpx, hpy]
  have hdx : fderiv ℝ (partialGradX motivatingGameF) w = Lx := by
    rw [hpx]
    exact Lx.hasFDerivAt.fderiv
  have hdy : fderiv ℝ (partialGradY motivatingGameG) w = Ly := by
    rw [hpy]
    exact Ly.hasFDerivAt.fderiv
  have hdG : fderiv ℝ (gameGradient motivatingGameF motivatingGameG) w = Lx.prod Ly := by
    rw [hG]
    exact (Lx.prod Ly).hasFDerivAt.fderiv
  have hMxy : mixedHessianXY motivatingGameF w = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero j
    simp [mixedHessianXY_apply, hdx, Lx, e₁, EuclideanSpace.single]
  have hMyx : mixedHessianYX motivatingGameG w = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext j i
    obtain rfl := Fin.eq_zero j
    obtain rfl := Fin.eq_zero i
    simp [mixedHessianYX_apply, hdy, Ly, e₁, EuclideanSpace.single]
  refine ⟨hMxy, hMyx, ?_⟩
  ext p q
  rcases p with p | p <;> rcases q with q | q <;>
    obtain rfl := Fin.eq_zero p <;> obtain rfl := Fin.eq_zero q <;>
    simp [gameHessianSkew_apply, gameHessian_apply, hdG, Lx, Ly, e₁, EuclideanSpace.single] <;>
    norm_num

/-- **Motivating game exact CGD (`main.tex:398, 420-421`)**: at `η = 1`, exact CGD preconditioning
`M_{CGD} = [[1, 1], [-1, 1]]⁻¹ = (1/2) [[1, -1], [1, 1]]` reaches the Nash equilibrium `(0, 0)`
in a single step from any initial point `(x₀, y₀)`. -/
theorem motivatingGame_exactCGD_oneStep (x₀ y₀ : ℝ) :
    let w := mkPair1D x₀ y₀
    let M_inv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 ((1 : ℝ) • mixedHessianXY motivatingGameF w)
        ((1 : ℝ) • mixedHessianYX motivatingGameG w) 1
    IsUnit M_inv ∧
    M_inv⁻¹ = (1 / 2 : ℝ) • Matrix.fromBlocks 1 (-1) 1 1 ∧
    mkVec1D x₀ y₀ - (1 : ℝ) • (M_inv⁻¹).toEuclideanLin
      (sumEuclideanEquiv 1 1 (gameGradient motivatingGameF motivatingGameG w)) = 0 := by
  intro w M_inv
  obtain ⟨hMxy, hMyx, -⟩ := motivatingGame_mixedHessians w
  let N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    (1 / 2 : ℝ) • Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1) 1 1
  have hMN : M_inv * N = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      obtain rfl := Fin.eq_zero i <;> obtain rfl := Fin.eq_zero j <;>
      simp [M_inv, N, hMxy, hMyx, Matrix.mul_apply, Fintype.sum_sum_type] <;> norm_num
  have hNM : N * M_inv = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      obtain rfl := Fin.eq_zero i <;> obtain rfl := Fin.eq_zero j <;>
      simp [M_inv, N, hMxy, hMyx, Matrix.mul_apply, Fintype.sum_sum_type] <;> norm_num
  have hunit : IsUnit M_inv := ⟨⟨M_inv, N, hMN, hNM⟩, rfl⟩
  have hinv : M_inv⁻¹ = N := Matrix.inv_eq_right_inv hMN
  refine ⟨hunit, hinv, ?_⟩
  rw [hinv, one_smul, motivatingGame_gameGradient]
  ext p
  rcases p with i | i <;> obtain rfl := Fin.eq_zero i <;>
    simp [N, ex_toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w] <;>
    ring

/-- **Motivating game SGA step (`main.tex:414, 421-422`)**: with `η = 1` and `τ = 1/2`,
one SGA step maps `(x₀, y₀)` to `(-(1/2)(x₀ + y₀), (1/2)(x₀ - y₀))`. -/
theorem motivatingGame_sga_step_eq (x₀ y₀ : ℝ) :
    let F : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ sumEuclideanEquiv 1 1
        (gameGradient motivatingGameF motivatingGameG ((sumEuclideanEquiv 1 1).symm z))
    let A : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →
        EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ LinearMap.toContinuousLinearMap
        (gameHessianSkew motivatingGameF motivatingGameG
          ((sumEuclideanEquiv 1 1).symm z)).toEuclideanLin
    sgaStepOp F A 1 (1 / 2) (mkVec1D x₀ y₀) =
      mkVec1D (-(1 / 2 : ℝ) * (x₀ + y₀)) ((1 / 2 : ℝ) * (x₀ - y₀)) := by
  intro F A
  obtain ⟨-, -, hA⟩ := motivatingGame_mixedHessians (mkPair1D x₀ y₀)
  rw [sgaStepOp_apply, skewCorrectedOp_apply, one_smul]
  dsimp [F, A]
  rw [sumEuclideanEquiv_symm_mkVec1D, hA, motivatingGame_gameGradient]
  ext k
  cases k with
  | inl i =>
    obtain rfl := Fin.eq_zero i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec1D_apply_inl,
      sumEuclideanEquiv_apply_inl, mkPair1D_fst_apply, ex_toEuclideanLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.one_apply_eq,
      sumEuclideanEquiv_apply_inr, mkPair1D_snd_apply, zero_mul, one_mul, zero_add]
    ring
  | inr j =>
    obtain rfl := Fin.eq_zero j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec1D_apply_inr,
      sumEuclideanEquiv_apply_inr, mkPair1D_snd_apply, ex_toEuclideanLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply_eq,
      sumEuclideanEquiv_apply_inl, mkPair1D_fst_apply, neg_mul, one_mul]
    ring

/-- **Motivating game SGA contraction (`main.tex:421-422`)**: with `η = 1` and `τ = 1/2`, the SGA
iterates contract the `ℓ₂` Euclidean norm by `1 / √2` (squared norm by `1 / 2`) at every step
and converge linearly to `(0, 0)`. -/
theorem motivatingGame_sga_contraction (x₀ y₀ : ℝ) :
    let F : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ sumEuclideanEquiv 1 1
        (gameGradient motivatingGameF motivatingGameG ((sumEuclideanEquiv 1 1).symm z))
    let A : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →
        EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ LinearMap.toContinuousLinearMap
        (gameHessianSkew motivatingGameF motivatingGameG
          ((sumEuclideanEquiv 1 1).symm z)).toEuclideanLin
    (∀ k : ℕ,
      ‖(sgaStepOp F A 1 (1 / 2))^[k] (mkVec1D x₀ y₀)‖ =
        (1 / Real.sqrt 2) ^ k * ‖mkVec1D x₀ y₀‖) ∧
    Tendsto (fun k ↦ (sgaStepOp F A 1 (1 / 2))^[k] (mkVec1D x₀ y₀)) atTop (𝓝 0) := by
  intro F A
  let T := sgaStepOp F A 1 (1 / 2)
  have hstep : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      T z = mkVec1D (-(1 / 2 : ℝ) * (z.ofLp (Sum.inl 0) + z.ofLp (Sum.inr 0)))
        ((1 / 2 : ℝ) * (z.ofLp (Sum.inl 0) - z.ofLp (Sum.inr 0))) := by
    intro z
    conv_lhs => rw [eq_mkVec1D z]
    exact motivatingGame_sga_step_eq (z.ofLp (Sum.inl 0)) (z.ofLp (Sum.inr 0))
  have heuc_step : ∀ z, ‖T z‖ = (1 / Real.sqrt 2) * ‖z‖ := by
    intro z
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : ‖T z‖ ^ 2 = ((1 / Real.sqrt 2) * ‖z‖) ^ 2 := by
      rw [hstep z, mul_pow, div_pow, one_pow, hs2, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        mkVec1D_apply_inl, mkVec1D_apply_inr, Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hnorms : ∀ k : ℕ, ‖T^[k] (mkVec1D x₀ y₀)‖ =
      (1 / Real.sqrt 2) ^ k * ‖mkVec1D x₀ y₀‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', heuc_step, ih, pow_succ']
      ring
  refine ⟨hnorms, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  change Tendsto (fun k ↦ ‖T^[k] (mkVec1D x₀ y₀)‖) atTop (𝓝 0)
  simp_rw [hnorms]
  have hq_lt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt1).mul_const
    ‖mkVec1D x₀ y₀‖

/-- **First-order Neumann approximation of CGD `(MCGD)` (`main.tex:397-409`)**:
for an off-diagonal block matrix `B = [[0, B₁₂], [B₂₁, 0]]`,
`(1 + η • B) * (1 - η • B) = 1 - η² • (B * B)`; whenever `|η| * ‖B‖₂ < 1`, `1 + η • B` is
invertible and `‖(1 + η • B)⁻¹ - (1 - η • B)‖₂ ≤ (η² * ‖B‖₂²) / (1 - |η| * ‖B‖₂)`. -/
theorem mcgd_neumann_approximation {m n : ℕ}
    (B₁₂ : Matrix (Fin m) (Fin n) ℝ) (B₂₁ : Matrix (Fin n) (Fin m) ℝ) (η : ℝ) :
    let B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks 0 B₁₂ B₂₁ 0
    (1 + η • B) * (1 - η • B) = 1 - η ^ 2 • (B * B) ∧
      (|η| * B.spectralNorm < 1 →
        IsUnit (1 + η • B) ∧
        ((1 + η • B)⁻¹ - (1 - η • B)).spectralNorm ≤
          (η ^ 2 * B.spectralNorm ^ 2) / (1 - |η| * B.spectralNorm)) := by
  intro B
  have hprod : (1 + η • B) * (1 - η • B) = 1 - η ^ 2 • (B * B) := by
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq]
    module
  refine ⟨hprod, fun hbd ↦ ?_⟩
  have hden_pos : 0 < 1 - |η| * B.spectralNorm := sub_pos.mpr hbd
  have hlb : ∀ z : EuclideanSpace ℝ (Fin m ⊕ Fin n),
      (1 - |η| * B.spectralNorm) * ‖z‖ ≤ ‖(1 + η • B).toEuclideanLin z‖ := by
    intro z
    have hsplit : (1 + η • B).toEuclideanLin z = z + η • B.toEuclideanLin z := by
      rw [ex_add_toEuclideanLin_apply, ex_one_toEuclideanLin_apply, ex_smul_toEuclideanLin_apply]
    have htri : ‖z‖ ≤ ‖(1 + η • B).toEuclideanLin z‖ + |η| * ‖B.toEuclideanLin z‖ := by
      calc ‖z‖ = ‖(z + η • B.toEuclideanLin z) - η • B.toEuclideanLin z‖ := by
              rw [add_sub_cancel_right]
        _ ≤ ‖z + η • B.toEuclideanLin z‖ + ‖η • B.toEuclideanLin z‖ := norm_sub_le _ _
        _ = ‖(1 + η • B).toEuclideanLin z‖ + |η| * ‖B.toEuclideanLin z‖ := by
              rw [hsplit, norm_smul, Real.norm_eq_abs]
    have hB : |η| * ‖B.toEuclideanLin z‖ ≤ |η| * B.spectralNorm * ‖z‖ := by
      calc |η| * ‖B.toEuclideanLin z‖
          ≤ |η| * (B.spectralNorm * ‖z‖) :=
            mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm B z)
              (abs_nonneg η)
        _ = |η| * B.spectralNorm * ‖z‖ := by ring
    linarith
  have hunit : IsUnit (1 + η • B) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv0, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    set z : EuclideanSpace ℝ (Fin m ⊕ Fin n) := WithLp.toLp 2 v
    have hz_zero : (1 + η • B).toEuclideanLin z = 0 := by
      ext i
      exact congrFun hmul0 i
    have hle := hlb z
    rw [hz_zero, norm_zero] at hle
    have hzn0 : ‖z‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hden_pos) (norm_nonneg z)
    have hz0 : z = 0 := norm_eq_zero.mp hzn0
    exact hv0 (congrArg WithLp.ofLp hz0)
  refine ⟨hunit, ?_⟩
  have hdet_u : IsUnit (1 + η • B).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv_eq : (1 + η • B)⁻¹ - (1 - η • B) = (1 + η • B)⁻¹ * (η ^ 2 • (B * B)) := by
    calc (1 + η • B)⁻¹ - (1 - η • B)
        = (1 + η • B)⁻¹ * 1 - ((1 + η • B)⁻¹ * (1 + η • B)) * (1 - η • B) := by
            rw [mul_one, Matrix.nonsing_inv_mul _ hdet_u, one_mul]
      _ = (1 + η • B)⁻¹ * (1 - (1 + η • B) * (1 - η • B)) := by
            rw [mul_assoc, ← mul_sub]
      _ = (1 + η • B)⁻¹ * (1 - (1 - η ^ 2 • (B * B))) := by rw [hprod]
      _ = (1 + η • B)⁻¹ * (η ^ 2 • (B * B)) := by rw [sub_sub_cancel]
  rw [Matrix.spectralNorm_le_iff (div_nonneg (by positivity) hden_pos.le)]
  intro v
  set y : EuclideanSpace ℝ (Fin m ⊕ Fin n) := ((1 + η • B)⁻¹ - (1 - η • B)).toEuclideanLin v
  have hy_eq : (1 + η • B).toEuclideanLin y = (η ^ 2 • (B * B)).toEuclideanLin v := by
    dsimp [y]
    rw [hinv_eq, ex_mul_toEuclideanLin_apply, ← ex_mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv _ hdet_u, ex_one_toEuclideanLin_apply]
  have hy_norm : (1 - |η| * B.spectralNorm) * ‖y‖ ≤ (η ^ 2 * B.spectralNorm ^ 2) * ‖v‖ := by
    calc (1 - |η| * B.spectralNorm) * ‖y‖
        ≤ ‖(1 + η • B).toEuclideanLin y‖ := hlb y
      _ = ‖(η ^ 2 • (B * B)).toEuclideanLin v‖ := by rw [hy_eq]
      _ = η ^ 2 * ‖B.toEuclideanLin (B.toEuclideanLin v)‖ := by
            rw [ex_smul_toEuclideanLin_apply, ex_mul_toEuclideanLin_apply, norm_smul,
              Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η)]
      _ ≤ η ^ 2 * (B.spectralNorm * ‖B.toEuclideanLin v‖) :=
            mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm B _) (sq_nonneg η)
      _ ≤ η ^ 2 * (B.spectralNorm * (B.spectralNorm * ‖v‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm B v)
                (Matrix.spectralNorm_nonneg B))
              (sq_nonneg η)
      _ = (η ^ 2 * B.spectralNorm ^ 2) * ‖v‖ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

end MotivatingExample

section IndefiniteQuadraticGame

/-- Player 1 objective `f(x, y) = x² + 3 x y` of `ex:quadratic_game` (`main.tex:771`). -/
@[nolint defsWithUnderscore]
noncomputable def indefiniteQuadGameF
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (w.1.ofLp 0) ^ 2 + 3 * (w.1.ofLp 0) * (w.2.ofLp 0)

/-- Player 2 objective `g(x, y) = y² + 3 x y` of `ex:quadratic_game` (`main.tex:771`). -/
@[nolint defsWithUnderscore]
noncomputable def indefiniteQuadGameG
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (w.2.ofLp 0) ^ 2 + 3 * (w.1.ofLp 0) * (w.2.ofLp 0)

/-- Explicit game gradient formula for `ex:quadratic_game`. -/
theorem indefiniteQuadGame_gameGradient
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gameGradient indefiniteQuadGameF indefiniteQuadGameG w =
      mkPair1D (2 * w.1.ofLp 0 + 3 * w.2.ofLp 0) (2 * w.2.ofLp 0 + 3 * w.1.ofLp 0) := by
  refine Prod.ext ?_ ?_
  · rw [gameGradient_fst]
    refine partialGradX_1D_eq ?_
    dsimp [indefiniteQuadGameF]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 3 * t * w.2.ofLp 0)
        (2 * (w.1.ofLp 0) ^ 1 + 3 * 1 * w.2.ofLp 0) (w.1.ofLp 0) :=
      (hasDerivAt_pow 2 (w.1.ofLp 0)).add
        (((hasDerivAt_id (w.1.ofLp 0)).const_mul 3).mul_const (w.2.ofLp 0))
    convert h1 using 1
    ring
  · rw [gameGradient_snd]
    refine partialGradY_1D_eq ?_
    dsimp [indefiniteQuadGameG]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 3 * w.1.ofLp 0 * t)
        (2 * (w.2.ofLp 0) ^ 1 + (3 * w.1.ofLp 0) * 1) (w.2.ofLp 0) :=
      (hasDerivAt_pow 2 (w.2.ofLp 0)).add
        ((hasDerivAt_id (w.2.ofLp 0)).const_mul (3 * w.1.ofLp 0))
    convert h1 using 1
    ring

/-- `(0, 0)` is a Nash equilibrium of `ex:quadratic_game` (`main.tex:772-774`). -/
theorem indefiniteQuadGame_isNE :
    IsTwoPlayerNashEquilibrium indefiniteQuadGameF indefiniteQuadGameG 0 := by
  rw [isTwoPlayerNashEquilibrium_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [indefiniteQuadGameF, Prod.fst_zero, Prod.snd_zero, WithLp.ofLp_zero, Pi.zero_apply]
    nlinarith [sq_nonneg (x.ofLp 0)]
  · simp only [indefiniteQuadGameG, Prod.fst_zero, Prod.snd_zero, WithLp.ofLp_zero, Pi.zero_apply]
    nlinarith [sq_nonneg (y.ofLp 0)]

/-- Exact game Hessian entries for `ex:quadratic_game` (`main.tex:775-778`). -/
theorem indefiniteQuadGame_hessian_entries
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gameHessian indefiniteQuadGameF indefiniteQuadGameG w (Sum.inl 0) (Sum.inl 0) = 2 ∧
      gameHessian indefiniteQuadGameF indefiniteQuadGameG w (Sum.inl 0) (Sum.inr 0) = 3 ∧
      gameHessian indefiniteQuadGameF indefiniteQuadGameG w (Sum.inr 0) (Sum.inl 0) = 3 ∧
      gameHessian indefiniteQuadGameF indefiniteQuadGameG w (Sum.inr 0) (Sum.inr 0) = 2 := by
  have h1 : (fun u ↦ (gameGradient indefiniteQuadGameF indefiniteQuadGameG u).1.ofLp 0) =
      fun u ↦ 2 * u.1.ofLp 0 + 3 * u.2.ofLp 0 :=
    funext fun u ↦ by rw [indefiniteQuadGame_gameGradient]; rfl
  have h2 : (fun u ↦ (gameGradient indefiniteQuadGameF indefiniteQuadGameG u).2.ofLp 0) =
      fun u ↦ 2 * u.2.ofLp 0 + 3 * u.1.ofLp 0 :=
    funext fun u ↦ by rw [indefiniteQuadGame_gameGradient]; rfl
  have hd1_aux := ((hasFDerivAt_fstCoord1D w).const_mul 2).add
    ((hasFDerivAt_sndCoord1D w).const_mul 3)
  have hd1 : HasFDerivAt
      (fun u ↦ (gameGradient indefiniteQuadGameF indefiniteQuadGameG u).1.ofLp 0) _ w :=
    hd1_aux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ congrFun h1 u)
  have hd2_aux := ((hasFDerivAt_sndCoord1D w).const_mul 2).add
    ((hasFDerivAt_fstCoord1D w).const_mul 3)
  have hd2 : HasFDerivAt
      (fun u ↦ (gameGradient indefiniteQuadGameF indefiniteQuadGameG u).2.ofLp 0) _ w :=
    hd2_aux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ congrFun h2 u)
  obtain ⟨e11, e12, e21, e22⟩ := gameHessian_1D_entries hd1 hd2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e11]; simp
  · rw [e12]; simp
  · rw [e21]; simp
  · rw [e22]; simp

/-- Invertibility, determinant `-5`, vanishing skew part `A = 0`, and eigenvalues `-1` and `5` of
the game Hessian in `ex:quadratic_game` (`main.tex:778-784`). -/
theorem indefiniteQuadGame_hessian_isUnit_and_eigenvalues
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    IsUnit (gameHessian indefiniteQuadGameF indefiniteQuadGameG w) ∧
      (gameHessian indefiniteQuadGameF indefiniteQuadGameG w).det = -5 ∧
      gameHessianSkew indefiniteQuadGameF indefiniteQuadGameG w = 0 ∧
      (gameHessian indefiniteQuadGameF indefiniteQuadGameG w).mulVec
          (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))) =
        (-1 : ℝ) • Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) ∧
      (gameHessian indefiniteQuadGameF indefiniteQuadGameG w).mulVec
          (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))) =
        (5 : ℝ) • Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨h11, h12, h21, h22⟩ := indefiniteQuadGame_hessian_entries w
  have hdet : (gameHessian indefiniteQuadGameF indefiniteQuadGameG w).det = -5 := by
    rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 1) (n := 1)), Matrix.det_fin_two]
    have hi0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have hi1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hi0, hi1, h11, h12, h21, h22]
    norm_num
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)),
    hdet, ?_, ?_, ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      obtain rfl := Fin.eq_zero i <;> obtain rfl := Fin.eq_zero j <;>
      simp only [gameHessianSkew_apply, Matrix.zero_apply, h11, h12, h21, h22] <;> norm_num
  · ext i
    rcases i with i | i <;> obtain rfl := Fin.eq_zero i <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul, h11, h12, h21, h22] <;> norm_num
  · ext i
    rcases i with i | i <;> obtain rfl := Fin.eq_zero i <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul, h11, h12, h21, h22] <;> norm_num

/-- **Example `ex:quadratic_game` (`main.tex:768-791`)**: `(0, 0)` is NOT a stable Nash
equilibrium because the game Hessian is indefinite along `(1, -1)`. -/
theorem indefiniteQuadGame_not_SNE :
    ¬ IsStableNashEquilibrium Set.univ Set.univ indefiniteQuadGameF indefiniteQuadGameG 0 := by
  rw [isStableNashEquilibrium_iff]
  rintro ⟨-, -, hpsd⟩
  obtain ⟨h11, h12, h21, h22⟩ := indefiniteQuadGame_hessian_entries 0
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hneg := hpsd v
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
    h11, h12, h21, h22] at hneg
  linarith

/-- For every `η > 0` and `ε ≠ 0`, GDA/SGA initialized at `(ε, -ε)` expands geometrically as
`(1 + η)^k (ε, -ε)` and diverges in norm (`main.tex:785-791`). -/
theorem indefiniteQuadGame_sga_diverges {η ε : ℝ} (hη : 0 < η) (hε : ε ≠ 0) :
    let F : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ sumEuclideanEquiv 1 1
        (gameGradient indefiniteQuadGameF indefiniteQuadGameG ((sumEuclideanEquiv 1 1).symm z))
    (∀ k : ℕ, (forwardStepOp F η)^[k] (mkVec1D ε (-ε)) =
      mkVec1D ((1 + η) ^ k * ε) ((1 + η) ^ k * (-ε))) ∧
    Tendsto (fun k ↦ ‖(forwardStepOp F η)^[k] (mkVec1D ε (-ε))‖) atTop atTop := by
  intro F
  have hiter : ∀ k : ℕ, (forwardStepOp F η)^[k] (mkVec1D ε (-ε)) =
      mkVec1D ((1 + η) ^ k * ε) ((1 + η) ^ k * (-ε)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, forwardStepOp_apply]
      dsimp [F]
      rw [sumEuclideanEquiv_symm_mkVec1D, indefiniteQuadGame_gameGradient]
      ext i
      cases i with
      | inl j =>
        fin_cases j
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec1D_apply_inl,
          sumEuclideanEquiv_apply_inl, mkPair1D_fst_apply, mkPair1D_snd_apply]
        ring
      | inr j =>
        fin_cases j
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec1D_apply_inr,
          sumEuclideanEquiv_apply_inr, mkPair1D_fst_apply, mkPair1D_snd_apply]
        ring
  refine ⟨hiter, ?_⟩
  have hnorm : ∀ k : ℕ,
      ‖(forwardStepOp F η)^[k] (mkVec1D ε (-ε))‖ = (1 + η) ^ k * ‖mkVec1D ε (-ε)‖ := by
    intro k
    rw [hiter k]
    have hsmul : mkVec1D ((1 + η) ^ k * ε) ((1 + η) ^ k * (-ε)) =
        ((1 + η) ^ k) • mkVec1D ε (-ε) := by
      ext i
      cases i with
      | inl j => fin_cases j; simp
      | inr j => fin_cases j; simp
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp_rw [hnorm]
  have hw0_pos : 0 < ‖mkVec1D ε (-ε)‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : (mkVec1D ε (-ε)).ofLp (Sum.inl 0) =
        (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)).ofLp (Sum.inl 0) :=
      congrFun (congrArg WithLp.ofLp h0) (Sum.inl 0)
    simp [hε] at h1
  exact (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const hw0_pos

/-- **Potential-game property (`main.tex:792-793`)**: the game `ex:quadratic_game` is a potential
game with exact potential `φ(x, y) = x² + y² + 3 x y`. -/
theorem indefiniteQuadGame_potential
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    let φ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u ↦ (u.1.ofLp 0) ^ 2 + (u.2.ofLp 0) ^ 2 + 3 * (u.1.ofLp 0) * (u.2.ofLp 0)
    gameGradient φ φ w = gameGradient indefiniteQuadGameF indefiniteQuadGameG w := by
  dsimp only
  rw [indefiniteQuadGame_gameGradient]
  refine Prod.ext ?_ ?_
  · rw [gameGradient_fst]
    refine partialGradX_1D_eq ?_
    have h1 : HasDerivAt
        (fun t : ℝ ↦ t ^ 2 + (w.2.ofLp 0) ^ 2 + 3 * t * w.2.ofLp 0)
        (2 * (w.1.ofLp 0) ^ 1 + 0 + 3 * 1 * w.2.ofLp 0) (w.1.ofLp 0) :=
      ((hasDerivAt_pow 2 (w.1.ofLp 0)).add (hasDerivAt_const (w.1.ofLp 0) ((w.2.ofLp 0) ^ 2))).add
        (((hasDerivAt_id (w.1.ofLp 0)).const_mul 3).mul_const (w.2.ofLp 0))
    convert h1 using 1
    ring
  · rw [gameGradient_snd]
    refine partialGradY_1D_eq ?_
    have h1 : HasDerivAt
        (fun t : ℝ ↦ (w.1.ofLp 0) ^ 2 + t ^ 2 + 3 * w.1.ofLp 0 * t)
        (0 + 2 * (w.2.ofLp 0) ^ 1 + (3 * w.1.ofLp 0) * 1) (w.2.ofLp 0) :=
      ((hasDerivAt_const (w.2.ofLp 0) ((w.1.ofLp 0) ^ 2)).add
        (hasDerivAt_pow 2 (w.2.ofLp 0))).add
        ((hasDerivAt_id (w.2.ofLp 0)).const_mul (3 * w.1.ofLp 0))
    convert h1 using 1
    ring

end IndefiniteQuadraticGame

section VariableSkewCounterexample

/-- Player 1 objective `f(x, y) = x² / 2 + x y` of `ex:counterexample-variable-skew`
(`main.tex:1221`). -/
@[nolint defsWithUnderscore]
noncomputable def counterexampleSkewF
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (w.1.ofLp 0) ^ 2 / 2 + (w.1.ofLp 0) * (w.2.ofLp 0)

/-- Player 2 objective `g(x, y) = x y - x³ y / 3 + y² / 2` of `ex:counterexample-variable-skew`
(`main.tex:1223`). -/
@[nolint defsWithUnderscore]
noncomputable def counterexampleSkewG
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (w.1.ofLp 0) * (w.2.ofLp 0) - (w.1.ofLp 0) ^ 3 * (w.2.ofLp 0) / 3 + (w.2.ofLp 0) ^ 2 / 2

/-- Explicit game gradient formula for `ex:counterexample-variable-skew`. -/
theorem counterexampleSkew_gameGradient
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gameGradient counterexampleSkewF counterexampleSkewG w =
      mkPair1D (w.1.ofLp 0 + w.2.ofLp 0)
        (w.1.ofLp 0 - (w.1.ofLp 0) ^ 3 / 3 + w.2.ofLp 0) := by
  refine Prod.ext ?_ ?_
  · rw [gameGradient_fst]
    refine partialGradX_1D_eq ?_
    dsimp [counterexampleSkewF]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + t * w.2.ofLp 0)
        (2 * (w.1.ofLp 0) ^ 1 / 2 + 1 * w.2.ofLp 0) (w.1.ofLp 0) :=
      ((hasDerivAt_pow 2 (w.1.ofLp 0)).div_const 2).add
        ((hasDerivAt_id (w.1.ofLp 0)).mul_const (w.2.ofLp 0))
    convert h1 using 1
    ring
  · rw [gameGradient_snd]
    refine partialGradY_1D_eq ?_
    dsimp [counterexampleSkewG]
    have h1 : HasDerivAt
        (fun t : ℝ ↦ w.1.ofLp 0 * t - (w.1.ofLp 0) ^ 3 * t / 3 + t ^ 2 / 2)
        (w.1.ofLp 0 * 1 - ((w.1.ofLp 0) ^ 3 * 1) / 3 + 2 * (w.2.ofLp 0) ^ 1 / 2) (w.2.ofLp 0) :=
      (((hasDerivAt_id (w.2.ofLp 0)).const_mul (w.1.ofLp 0)).sub
        (((hasDerivAt_id (w.2.ofLp 0)).const_mul ((w.1.ofLp 0) ^ 3)).div_const 3)).add
        ((hasDerivAt_pow 2 (w.2.ofLp 0)).div_const 2)
    convert h1 using 1
    ring

/-- `(0, 0)` is a Nash equilibrium of `ex:counterexample-variable-skew` (`main.tex:1235-1238`). -/
theorem counterexampleSkew_isNE :
    IsTwoPlayerNashEquilibrium counterexampleSkewF counterexampleSkewG 0 := by
  rw [isTwoPlayerNashEquilibrium_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [counterexampleSkewF, Prod.fst_zero, Prod.snd_zero, WithLp.ofLp_zero, Pi.zero_apply]
    nlinarith [sq_nonneg (x.ofLp 0)]
  · simp only [counterexampleSkewG, Prod.fst_zero, Prod.snd_zero, WithLp.ofLp_zero, Pi.zero_apply]
    nlinarith [sq_nonneg (y.ofLp 0)]

/-- Exact game Hessian entries for `ex:counterexample-variable-skew` (`main.tex:1248-1253`). -/
theorem counterexampleSkew_gameHessian_entries
    (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gameHessian counterexampleSkewF counterexampleSkewG w (Sum.inl 0) (Sum.inl 0) = 1 ∧
      gameHessian counterexampleSkewF counterexampleSkewG w (Sum.inl 0) (Sum.inr 0) = 1 ∧
      gameHessian counterexampleSkewF counterexampleSkewG w (Sum.inr 0) (Sum.inl 0) =
        1 - (w.1.ofLp 0) ^ 2 ∧
      gameHessian counterexampleSkewF counterexampleSkewG w (Sum.inr 0) (Sum.inr 0) = 1 := by
  have h1 : (fun u ↦ (gameGradient counterexampleSkewF counterexampleSkewG u).1.ofLp 0) =
      fun u ↦ u.1.ofLp 0 + u.2.ofLp 0 :=
    funext fun u ↦ by rw [counterexampleSkew_gameGradient]; rfl
  have h2 : (fun u ↦ (gameGradient counterexampleSkewF counterexampleSkewG u).2.ofLp 0) =
      fun u ↦ u.1.ofLp 0 - (u.1.ofLp 0) ^ 3 / 3 + u.2.ofLp 0 :=
    funext fun u ↦ by rw [counterexampleSkew_gameGradient]; rfl
  have hx := hasFDerivAt_fstCoord1D w
  have hy := hasFDerivAt_sndCoord1D w
  have hd1_aux := hx.add hy
  have hd1 : HasFDerivAt (fun u ↦ (gameGradient counterexampleSkewF counterexampleSkewG u).1.ofLp 0)
      _ w :=
    hd1_aux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ congrFun h1 u)
  have hd2_aux := (hx.sub ((hx.pow 3).mul_const ((3 : ℝ)⁻¹))).add hy
  have hd2 : HasFDerivAt (fun u ↦ (gameGradient counterexampleSkewF counterexampleSkewG u).2.ofLp 0)
      _ w :=
    hd2_aux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      have hu := congrFun h2 u
      simp only [Pi.sub_apply, Pi.add_apply] at hu ⊢
      rw [hu]; ring)
  obtain ⟨e11, e12, e21, e22⟩ := gameHessian_1D_entries hd1 hd2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e11]; simp
  · rw [e12]; simp
  · rw [e21]; simp
  · rw [e22]; simp

/-- Symmetric part `S(x, y)` of the game Hessian is positive semidefinite for `|x| ≤ 2`
(`main.tex:1255-1283`). -/
theorem counterexampleSkew_symm_posSemidef
    {w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} (hx : |w.1.ofLp 0| ≤ 2)
    (v : Fin 1 ⊕ Fin 1 → ℝ) :
    0 ≤ dotProduct v ((gameHessianSymm counterexampleSkewF counterexampleSkewG w).mulVec v) := by
  obtain ⟨h11, h12, h21, h22⟩ := counterexampleSkew_gameHessian_entries w
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, gameHessianSymm_apply, h11, h12, h21, h22]
  have hxsq : (w.1.ofLp 0) ^ 2 ≤ 4 := by
    nlinarith [abs_nonneg (w.1.ofLp 0), sq_abs (w.1.ofLp 0)]
  have h1 : 0 ≤ (v (Sum.inl 0) + (1 - (w.1.ofLp 0) ^ 2 / 2) * v (Sum.inr 0)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((w.1.ofLp 0) ^ 2 - (w.1.ofLp 0) ^ 4 / 4) * (v (Sum.inr 0)) ^ 2 := by
    have hcoeff : 0 ≤ (w.1.ofLp 0) ^ 2 - (w.1.ofLp 0) ^ 4 / 4 := by
      have : (w.1.ofLp 0) ^ 4 = ((w.1.ofLp 0) ^ 2) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (w.1.ofLp 0)]
    exact mul_nonneg hcoeff (sq_nonneg _)
  linarith

/-- **Counterexample `ex:counterexample-variable-skew` (`main.tex:1217-1335`)**: for every
`τ > 0`, the variable skew-corrected field `Γ_τ(z) = (Id - τ A(z)) F(z)` fails local
monotonicity (and hence local cocoercivity for any `β > 0`) on every open neighbourhood `U` of
`(0, 0)`, even though `(0, 0)` is a Nash equilibrium and `S(z) ⪰ 0` near `(0, 0)`. -/
theorem counterexampleSkew_not_locally_monotone {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))}
    (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) ∈ U) :
    ¬ GameTheory.IsMonotoneOperatorOn U
      (skewCorrectedOp
        (fun z ↦ sumEuclideanEquiv 1 1
          (gameGradient counterexampleSkewF counterexampleSkewG ((sumEuclideanEquiv 1 1).symm z)))
        (fun z ↦ LinearMap.toContinuousLinearMap
          (gameHessianSkew counterexampleSkewF counterexampleSkewG
            ((sumEuclideanEquiv 1 1).symm z)).toEuclideanLin)
        τ) := by
  intro hmono
  rw [GameTheory.isMonotoneOperatorOn_iff] at hmono
  let F_euc : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun z ↦ sumEuclideanEquiv 1 1
      (gameGradient counterexampleSkewF counterexampleSkewG ((sumEuclideanEquiv 1 1).symm z))
  let A_op : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →
      EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    fun z ↦ LinearMap.toContinuousLinearMap
      (gameHessianSkew counterexampleSkewF counterexampleSkewG
        ((sumEuclideanEquiv 1 1).symm z)).toEuclideanLin
  have hΓ_eval : ∀ a b : ℝ,
      skewCorrectedOp F_euc A_op τ (mkVec1D a b) =
      mkVec1D (a + b - (τ / 2) * a ^ 2 * (a - a ^ 3 / 3 + b))
        (a - a ^ 3 / 3 + b + (τ / 2) * a ^ 2 * (a + b)) := by
    intro a b
    obtain ⟨h11, h12, h21, h22⟩ := counterexampleSkew_gameHessian_entries (mkPair1D a b)
    rw [skewCorrectedOp_apply]
    dsimp [F_euc, A_op]
    rw [sumEuclideanEquiv_symm_mkVec1D, counterexampleSkew_gameGradient]
    ext p
    cases p with
    | inl i =>
      obtain rfl := Fin.eq_zero i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sumEuclideanEquiv_apply_inl,
        mkPair1D_fst_apply, ex_toEuclideanLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, gameHessianSkew_apply, h11, h12, h21,
        sumEuclideanEquiv_apply_inr, mkPair1D_snd_apply, mkVec1D_apply_inl]
      ring
    | inr j =>
      obtain rfl := Fin.eq_zero j
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sumEuclideanEquiv_apply_inr,
        mkPair1D_snd_apply, ex_toEuclideanLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, gameHessianSkew_apply, h12, h21, h22,
        sumEuclideanEquiv_apply_inl, mkPair1D_fst_apply, mkVec1D_apply_inr]
      ring
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let k : ℝ := 1 / (2 * τ) + 1
  set c : ℝ := 1 - 2 * τ * (1 + k)
  have hc_neg : c < 0 := by
    have hmul : 2 * τ * (1 + k) = 1 + 4 * τ := by
      dsimp [k]
      field_simp [hτ.ne']
      ring
    dsimp [c]
    linarith
  have hc_pos : 0 < -c := neg_pos.mpr hc_neg
  let x : ℝ := min (r / (4 * (|k| + 1))) (Real.sqrt ((-c) / (2 * τ)))
  have hx_pos : 0 < x := by
    have h1 : 0 < r / (4 * (|k| + 1)) := by positivity
    have h2 : 0 < Real.sqrt ((-c) / (2 * τ)) := Real.sqrt_pos.mpr (by positivity)
    exact lt_min h1 h2
  have hx_sq_le : x ^ 2 ≤ (-c) / (2 * τ) := by
    have hle : x ≤ Real.sqrt ((-c) / (2 * τ)) := min_le_right _ _
    calc x ^ 2 ≤ (Real.sqrt ((-c) / (2 * τ))) ^ 2 :=
          pow_le_pow_left₀ hx_pos.le hle 2
      _ = (-c) / (2 * τ) := Real.sq_sqrt (by positivity)
  have hdom_neg : x ^ 2 * c + (5 / 6 : ℝ) * τ * x ^ 4 < 0 := by
    have hx4 : τ * x ^ 4 ≤ (-c / 2) * x ^ 2 := by
      have h1 : x ^ 2 * (2 * τ) ≤ -c := (le_div_iff₀ (by positivity)).mp hx_sq_le
      nlinarith [sq_nonneg x]
    nlinarith [sq_pos_of_pos hx_pos]
  let P : ℝ → ℝ := fun t ↦
    ⟪skewCorrectedOp F_euc A_op τ (mkVec1D (x + t) (k * x - t)) -
      skewCorrectedOp F_euc A_op τ (mkVec1D x (k * x)),
      mkVec1D (x + t) (k * x - t) - mkVec1D x (k * x)⟫_ℝ
  have hP_poly : ∀ t : ℝ, P t =
      t ^ 2 * ((x ^ 2 * c + (5 / 6 : ℝ) * τ * x ^ 4) +
        t * (x * (1 - τ * (1 + k)) + (5 / 3 : ℝ) * τ * x ^ 3 +
          t * ((1 / 3 : ℝ) + (5 / 3 : ℝ) * τ * x ^ 2 +
            t * ((5 / 6 : ℝ) * τ * x + (1 / 6 : ℝ) * τ * t)))) := by
    intro t
    dsimp only [P]
    rw [hΓ_eval (x + t) (k * x - t), hΓ_eval x (k * x)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      mkVec1D_apply_inl, mkVec1D_apply_inr]
    dsimp [c]
    ring
  have hmk_norm : ∀ a b : ℝ, ‖mkVec1D a b‖ ≤ |a| + |b| := by
    intro a b
    have hsq : ‖mkVec1D a b‖ ^ 2 ≤ (|a| + |b|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        mkVec1D_apply_inl, mkVec1D_apply_inr, Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
    nlinarith [norm_nonneg (mkVec1D a b), abs_nonneg a, abs_nonneg b]
  have hux_mem : mkVec1D x (k * x) ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm := hmk_norm x (k * x)
    rw [abs_of_pos hx_pos, abs_mul, abs_of_pos hx_pos] at hnorm
    have hle : x ≤ r / (4 * (|k| + 1)) := min_le_left _ _
    have hmul : x * (4 * (|k| + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp hle
    nlinarith [abs_nonneg k]
  let Q : ℝ → ℝ := fun t ↦
    (x ^ 2 * c + (5 / 6 : ℝ) * τ * x ^ 4) +
      t * (x * (1 - τ * (1 + k)) + (5 / 3 : ℝ) * τ * x ^ 3 +
        t * ((1 / 3 : ℝ) + (5 / 3 : ℝ) * τ * x ^ 2 +
          t * ((5 / 6 : ℝ) * τ * x + (1 / 6 : ℝ) * τ * t)))
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  have hQ0 : Q 0 < 0 := by simpa [Q] using hdom_neg
  obtain ⟨δ, hδ_pos, hQ_neg⟩ := Metric.continuousAt_iff.mp hQ_cont.continuousAt
    (-(Q 0)) (neg_pos.mpr hQ0)
  let t : ℝ := min (δ / 2) (r / 4)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have hQt : Q t < 0 := by
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [min_le_left (δ / 2) (r / 4)]
    have habs := hQ_neg hdist
    rw [Real.dist_eq] at habs
    linarith [(abs_lt.mp habs).2]
  have hPt_neg : P t < 0 := by
    rw [hP_poly t]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hQt
  have huxt_mem : mkVec1D (x + t) (k * x - t) ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm := hmk_norm (x + t) (k * x - t)
    have hx_le : x ≤ r / (4 * (|k| + 1)) := min_le_left _ _
    have hmul : x * (4 * (|k| + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp hx_le
    have ht_le : t ≤ r / 4 := min_le_right _ _
    have ha1 : |x + t| ≤ x + t := by rw [abs_of_pos (by linarith)]
    have ha2 : |k * x - t| ≤ |k| * x + t := by
      calc |k * x - t| ≤ |k * x| + |t| := abs_sub _ _
        _ = |k| * x + t := by rw [abs_mul, abs_of_pos hx_pos, abs_of_pos ht_pos]
    nlinarith [abs_nonneg k]
  have hnonneg := hmono _ huxt_mem _ hux_mem
  change 0 ≤ P t at hnonneg
  linarith

/-- Consequently, for every `τ > 0` and `β`, the variable skew-corrected field `Γ_τ` is not
locally `β`-cocoercive on any open neighbourhood `U` of `(0, 0)` (`main.tex:1330-1334`). -/
theorem counterexampleSkew_not_locally_cocoercive {τ β : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))}
    (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) ∈ U) :
    ¬ IsCocoerciveOnHilbert U β
      (skewCorrectedOp
        (fun z ↦ sumEuclideanEquiv 1 1
          (gameGradient counterexampleSkewF counterexampleSkewG ((sumEuclideanEquiv 1 1).symm z)))
        (fun z ↦ LinearMap.toContinuousLinearMap
          (gameHessianSkew counterexampleSkewF counterexampleSkewG
            ((sumEuclideanEquiv 1 1).symm z)).toEuclideanLin)
        τ) := by
  intro hcoco
  apply counterexampleSkew_not_locally_monotone hτ hU h0
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro z hz v hv
  have h1 := hcoco.2 hz hv
  have h2 : 0 ≤ β * ‖skewCorrectedOp
      (fun z ↦ sumEuclideanEquiv 1 1
        (gameGradient counterexampleSkewF counterexampleSkewG ((sumEuclideanEquiv 1 1).symm z)))
      (fun z ↦ LinearMap.toContinuousLinearMap
        (gameHessianSkew counterexampleSkewF counterexampleSkewG
          ((sumEuclideanEquiv 1 1).symm z)).toEuclideanLin)
      τ z -
    skewCorrectedOp
      (fun z ↦ sumEuclideanEquiv 1 1
        (gameGradient counterexampleSkewF counterexampleSkewG ((sumEuclideanEquiv 1 1).symm z)))
      (fun z ↦ LinearMap.toContinuousLinearMap
        (gameHessianSkew counterexampleSkewF counterexampleSkewG
          ((sumEuclideanEquiv 1 1).symm z)).toEuclideanLin)
      τ v‖ ^ 2 :=
    mul_nonneg hcoco.1.le (sq_nonneg _)
  linarith

end VariableSkewCounterexample

end Papers.arxiv_2510_25716
