module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05081.CP1Surface
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature

/-!
# $\mathbb{CP}^{1}$ `SU(2)` Sym-Tafel Immersions and `ParametricSurface` Curvatures

This module completes Section 2.3 of Ferko, Galli, Huang, and
Tartaglino-Mazzucchelli (`arXiv:2509.05081v1`) by bridging real `TauCeti.SU2`-valued Sym-Tafel
frames at spectral parameter $z = i\lambda$ ($\lambda \in \mathbb{R}$) to `PaperLib`'s
`ParametricSurface` API on $\mathbb{R}^2 \to \mathbb{R}^3$:

1. Real spectral derivative `matDerivR` and `SU(2)` Sym-Tafel surface map `cp1RealSymTafel`.
2. Proof that `cp1RealSymTafel` takes values in $\mathfrak{su}(2) \simeq \mathbb{R}^3$, tangent
   pushforward via `su2AdIso`, squared cross-product normal
   $\|\partial_0 \sigma \times \partial_1 \sigma\|^2 = \frac{64}{(1+\lambda^2)^4}(|D_+\phi|^2 -
   |D_-\phi|^2)^2$, and `firstFundForm.PosDef ↔ ‖D_+ φ‖^2 ≠ ‖D_- φ‖^2`.
3. Exact scalar second fundamental form `secondFundFormMat` on `cpnEOM` solutions, constant
   Gaussian curvature `ParametricSurface.gaussCurvature σ x = (1 + lam ^ 2) ^ 2 / 2`, and
   instanton `firstFundForm` and constant `ParametricSurface.meanCurvature σ x = (1 + lam ^ 2) /
   Real.sqrt 2`.

## Source correspondence

Corresponds to Section 2.3 (lines 1212–1261) of
`current_draft.tex`.
-/

public section

open Matrix Set Complex WithLp
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2509_05081

noncomputable section

/-! ### 1. Real spectral derivative and `SU(2)` Sym-Tafel map -/

section RealSymTafel

/-- Entrywise derivative $\partial_\lambda F(\lambda)$ with respect to a real parameter
$\lambda \in \mathbb{R}$. -/
def matDerivR {N : ℕ} (F : ℝ → Matrix (Fin N) (Fin N) ℂ) (l : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ F s i j) l

theorem matDerivR_def {N : ℕ} (F : ℝ → Matrix (Fin N) (Fin N) ℂ) (l : ℝ) :
    matDerivR F l = Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ F s i j) l := by rfl

theorem matDerivR_apply {N : ℕ} (F : ℝ → Matrix (Fin N) (Fin N) ℂ) (l : ℝ) (i j : Fin N) :
    matDerivR F l i j = deriv (fun s : ℝ ↦ F s i j) l := by rfl

/-- Real `SU(2)`-valued Sym-Tafel immersion
$\sigma(y) = \mathrm{su2ToVec}(\Phi(y, \lambda)^{-1} \partial_\lambda \Phi(y, \lambda)) \in
\mathbb{R}^3$ at spectral parameter $z = i\lambda$. -/
def cp1RealSymTafel (Φ : Spacetime2D → ℝ → TauCeti.SU2) (lam : ℝ) (y : Spacetime2D) :
    EuclideanSpace ℝ (Fin 3) :=
  su2ToVec ((Φ y lam : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
    matDerivR (fun l ↦ (Φ y l : Matrix (Fin 2) (Fin 2) ℂ)) lam)

theorem cp1RealSymTafel_def (Φ : Spacetime2D → ℝ → TauCeti.SU2) (lam : ℝ) (y : Spacetime2D) :
    cp1RealSymTafel Φ lam y =
      su2ToVec ((Φ y lam : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
        matDerivR (fun l ↦ (Φ y l : Matrix (Fin 2) (Fin 2) ℂ)) lam) := by rfl

private lemma matDerivR_cpnLaxReal0 (lam : ℝ) (φ : Spacetime2D → Multiplet 2) (y : Spacetime2D) :
    matDerivR (fun l ↦ cpnLaxReal0 l φ y) lam =
      ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) •
        (((-2 * lam : ℝ) : ℂ) • projCurrent 0 φ y +
          ((lam ^ 2 - 1 : ℝ) : ℂ) • projCurrent 1 φ y) := by
  have hden : 1 + lam ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 / (1 + s ^ 2)) (-4 * lam / (1 + lam ^ 2) ^ 2) lam := by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * lam) lam := by
      simpa using ((hasDerivAt_id lam).pow 2).const_add (1 : ℝ)
    convert (hasDerivAt_const lam (2 : ℝ)).div ha hden using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ -2 * s / (1 + s ^ 2))
      (2 * (lam ^ 2 - 1) / (1 + lam ^ 2) ^ 2) lam := by
    have hn : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) lam := by
      simpa using (hasDerivAt_id lam).const_mul (-2 : ℝ)
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * lam) lam := by
      simpa using ((hasDerivAt_id lam).pow 2).const_add (1 : ℝ)
    convert hn.div ha hden using 1
    ring
  ext i j
  rw [matDerivR_apply]
  have hfn : (fun l ↦ cpnLaxReal0 l φ y i j) =
      fun l ↦ ((2 / (1 + l ^ 2) : ℝ) : ℂ) * projCurrent 0 φ y i j +
        ((-2 * l / (1 + l ^ 2) : ℝ) : ℂ) * projCurrent 1 φ y i j := by
    funext l
    simp only [cpnLaxReal0_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    ring
  have hd : HasDerivAt (fun l ↦ cpnLaxReal0 l φ y i j)
      (((-4 * lam / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * projCurrent 0 φ y i j +
        ((2 * (lam ^ 2 - 1) / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * projCurrent 1 φ y i j) lam := by
    rw [hfn]
    exact ((h1.ofReal_comp).mul_const _).add ((h2.ofReal_comp).mul_const _)
  rw [hd.deriv]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

private lemma matDerivR_cpnLaxReal1 (lam : ℝ) (φ : Spacetime2D → Multiplet 2) (y : Spacetime2D) :
    matDerivR (fun l ↦ cpnLaxReal1 l φ y) lam =
      ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) •
        (((-2 * lam : ℝ) : ℂ) • projCurrent 1 φ y -
          ((lam ^ 2 - 1 : ℝ) : ℂ) • projCurrent 0 φ y) := by
  have hden : 1 + lam ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 / (1 + s ^ 2)) (-4 * lam / (1 + lam ^ 2) ^ 2) lam := by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * lam) lam := by
      simpa using ((hasDerivAt_id lam).pow 2).const_add (1 : ℝ)
    convert (hasDerivAt_const lam (2 : ℝ)).div ha hden using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2))
      (-2 * (lam ^ 2 - 1) / (1 + lam ^ 2) ^ 2) lam := by
    have hn : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 lam := by
      simpa using (hasDerivAt_id lam).const_mul (2 : ℝ)
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * lam) lam := by
      simpa using ((hasDerivAt_id lam).pow 2).const_add (1 : ℝ)
    convert hn.div ha hden using 1
    ring
  ext i j
  rw [matDerivR_apply]
  have hfn : (fun l ↦ cpnLaxReal1 l φ y i j) =
      fun l ↦ ((2 / (1 + l ^ 2) : ℝ) : ℂ) * projCurrent 1 φ y i j +
        ((2 * l / (1 + l ^ 2) : ℝ) : ℂ) * projCurrent 0 φ y i j := by
    funext l
    simp only [cpnLaxReal1_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring
  have hd : HasDerivAt (fun l ↦ cpnLaxReal1 l φ y i j)
      (((-4 * lam / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * projCurrent 1 φ y i j +
        ((-2 * (lam ^ 2 - 1) / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * projCurrent 0 φ y i j) lam := by
    rw [hfn]
    exact ((h1.ofReal_comp).mul_const _).add ((h2.ofReal_comp).mul_const _)
  rw [hd.deriv]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  ring

private lemma matDerivR_cpnLaxReal_mem_su2 (lam : ℝ) (α : Fin 2)
    {φ : Spacetime2D → Multiplet 2} {y : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ y) (hunit : ∀ᶠ z in 𝓝 y, ‖φ z‖ ^ 2 = 1) :
    let dL := matDerivR (fun l ↦ if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) lam
    dLᴴ = -dL ∧ dL.trace = 0 := by
  intro dL
  have hK0 := projCurrent_conjTranspose hφ hunit 0
  have hK1 := projCurrent_conjTranspose hφ hunit 1
  have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
  rcases hα with rfl | rfl
  · have hd0 : dL = matDerivR (fun l ↦ cpnLaxReal0 l φ y) lam := rfl
    rw [hd0, matDerivR_cpnLaxReal0]
    constructor
    · simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hK0, hK1,
        Complex.star_def, Complex.conj_ofReal]
      ext i j; simp [smul_eq_mul]; ring
    · simp only [Matrix.trace_smul, Matrix.trace_add, trace_projCurrent, smul_zero, add_zero]
  · have hd1 : dL = matDerivR (fun l ↦ cpnLaxReal1 l φ y) lam := rfl
    rw [hd1, matDerivR_cpnLaxReal1]
    constructor
    · simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hK0, hK1,
        Complex.star_def, Complex.conj_ofReal]
      ext i j; simp [smul_eq_mul]; ring
    · simp only [Matrix.trace_smul, Matrix.trace_sub, trace_projCurrent, smul_zero, sub_zero]

private lemma inv_fin_two_of_det_one {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 1) :
    A⁻¹ = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.det_fin_two] at hdet
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet

private lemma su2_inv_mul_matDerivR_mem_su2 {A : ℝ → TauCeti.SU2} {lam : ℝ}
    (hA : ∀ i j : Fin 2, DifferentiableAt ℝ (fun l ↦ (A l : Matrix (Fin 2) (Fin 2) ℂ) i j) lam) :
    let X := (A lam : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
      matDerivR (fun l ↦ (A l : Matrix (Fin 2) (Fin 2) ℂ)) lam
    Xᴴ = -X ∧ X.trace = 0 := by
  intro X
  set M := fun l : ℝ ↦ (A l : Matrix (Fin 2) (Fin 2) ℂ)
  have hMem : ∀ l, M l ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ (M l).det = 1 := fun l ↦
    Matrix.mem_specialUnitaryGroup_iff.mp (A l).2
  have hMinv : (M lam)⁻¹ = (M lam)ᴴ :=
    Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp (hMem lam).1)
  have hconjDeriv : ∀ i j : Fin 2,
      HasDerivAt (fun l ↦ starRingEnd ℂ (M l i j))
        (starRingEnd ℂ (matDerivR M lam i j)) lam := fun i j ↦ by
    simpa [Function.comp_def, Complex.conjCLE_apply, matDerivR_apply] using
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt lam (hA i j).hasDerivAt
  have hconj : Xᴴ = -X := by
    change ((M lam)⁻¹ * matDerivR M lam)ᴴ = -((M lam)⁻¹ * matDerivR M lam)
    rw [Matrix.conjTranspose_mul, hMinv, Matrix.conjTranspose_conjTranspose]
    have hsum0 : (matDerivR M lam)ᴴ * M lam + (M lam)ᴴ * matDerivR M lam = 0 := by
      ext i j
      have hconst : (fun l : ℝ ↦ ∑ k : Fin 2, starRingEnd ℂ (M l k i) * M l k j) =
          fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
        funext l
        have hu := Matrix.mem_unitaryGroup_iff'.mp (hMem l).1
        have hij := congrFun (congrFun hu i) j
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using hij
      have hderiv : HasDerivAt (fun l : ℝ ↦ ∑ k : Fin 2, starRingEnd ℂ (M l k i) * M l k j)
          (∑ k : Fin 2, (starRingEnd ℂ (matDerivR M lam k i) * M lam k j +
            starRingEnd ℂ (M lam k i) * matDerivR M lam k j)) lam :=
        HasDerivAt.fun_sum fun k _ ↦ (hconjDeriv k i).mul (hA k j).hasDerivAt
      have hz := hderiv.deriv
      rw [hconst, deriv_const] at hz
      simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.zero_apply, Complex.star_def, Finset.sum_add_distrib] using hz.symm
    exact eq_neg_of_add_eq_zero_left hsum0
  have htr : X.trace = 0 := by
    change ((M lam)⁻¹ * matDerivR M lam).trace = 0
    rw [inv_fin_two_of_det_one (hMem lam).2, Matrix.trace_fin_two]
    have hdet1 : (fun l : ℝ ↦ M l 0 0 * M l 1 1 - M l 0 1 * M l 1 0) = fun _ ↦ (1 : ℂ) := by
      funext l
      simpa [Matrix.det_fin_two] using (hMem l).2
    have hd_det : HasDerivAt (fun l : ℝ ↦ M l 0 0 * M l 1 1 - M l 0 1 * M l 1 0)
        ((matDerivR M lam 0 0 * M lam 1 1 + M lam 0 0 * matDerivR M lam 1 1) -
          (matDerivR M lam 0 1 * M lam 1 0 + M lam 0 1 * matDerivR M lam 1 0)) lam :=
      ((hA 0 0).hasDerivAt.mul (hA 1 1).hasDerivAt).sub
        ((hA 0 1).hasDerivAt.mul (hA 1 0).hasDerivAt)
    have hz := hd_det.deriv
    rw [hdet1, deriv_const] at hz
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    linear_combination -hz
  exact ⟨hconj, htr⟩

private lemma real_dirDeriv_derivR_comm {g : Spacetime2D → ℝ → ℂ} {x : Spacetime2D} {lam : ℝ}
    (μ : Fin 2) (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, lam)) :
    coordDeriv μ (fun y ↦ deriv (g y) lam) x =
      deriv (fun s ↦ coordDeriv μ (fun y ↦ g y s) x) lam ∧
      DifferentiableAt ℝ (fun y ↦ deriv (g y) lam) x ∧
      DifferentiableAt ℝ (fun s ↦ coordDeriv μ (fun y ↦ g y s) x) lam := by
  let G := Function.uncurry g
  let e : Spacetime2D := EuclideanSpace.single μ 1
  let v1 : Spacetime2D × ℝ := (e, (0 : ℝ))
  let v2 : Spacetime2D × ℝ := ((0 : Spacetime2D), (1 : ℝ))
  have hG_ev : ∀ᶠ p in 𝓝 (x, lam), DifferentiableAt ℝ G p :=
    (hg.eventually (by decide)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hG_slice_s : ∀ p : Spacetime2D × ℝ, DifferentiableAt ℝ G p →
      deriv (g p.1) p.2 = fderiv ℝ G p v2 := fun p hp ↦ by
    have hc := hp.hasFDerivAt.comp (𝕜 := ℝ) p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    have hd := hc.hasDerivAt.deriv
    have heq : (G ∘ fun s ↦ (p.1, id s)) = g p.1 := rfl
    rw [heq] at hd
    simpa [v2] using hd
  have hG_slice_y : ∀ p : Spacetime2D × ℝ, DifferentiableAt ℝ G p →
      coordDeriv μ (fun y ↦ g y p.2) p.1 = fderiv ℝ G p v1 := fun p hp ↦ by
    have hc := hp.hasFDerivAt.comp (𝕜 := ℝ) p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))
    have h2 := congrArg (fun T : Spacetime2D →L[ℝ] ℂ ↦ T e) hc.fderiv
    have heq : (G ∘ fun y ↦ (id y, p.2)) = fun y ↦ g y p.2 := rfl
    rw [heq] at h2
    simpa [coordDeriv_def, v1, e] using h2
  have heq1 : (fun y ↦ deriv (g y) lam) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ G (y, lam) v2 :=
    ((continuousAt_id.prodMk continuousAt_const).eventually hG_ev).mono fun y hy ↦
      hG_slice_s (y, lam) hy
  have heq2 : (fun s ↦ coordDeriv μ (fun y ↦ g y s) x) =ᶠ[𝓝 lam]
      fun s ↦ fderiv ℝ G (x, s) v1 :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hG_ev).mono fun s hs ↦
      hG_slice_y (x, s) hs
  have hfd_v2 : HasFDerivAt (fun p ↦ fderiv ℝ G p v2)
      ((fderiv ℝ (fderiv ℝ G) (x, lam)).flip v2) (x, lam) :=
    hg.hasFDerivAt_fderiv_apply le_rfl v2
  have hfd_v1 : HasFDerivAt (fun p ↦ fderiv ℝ G p v1)
      ((fderiv ℝ (fderiv ℝ G) (x, lam)).flip v1) (x, lam) :=
    hg.hasFDerivAt_fderiv_apply le_rfl v1
  have hL1 : HasFDerivAt (fun y ↦ fderiv ℝ G (y, lam) v2)
      (((fderiv ℝ (fderiv ℝ G) (x, lam)).flip v2).comp
        ((ContinuousLinearMap.id ℝ Spacetime2D).prod 0)) x := by
    simpa [Function.comp_def] using
      hfd_v2.comp (𝕜 := ℝ) x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const lam x))
  have hL2 : HasFDerivAt (fun s ↦ fderiv ℝ G (x, s) v1)
      (((fderiv ℝ (fderiv ℝ G) (x, lam)).flip v1).comp
        ((0 : ℝ →L[ℝ] Spacetime2D).prod (ContinuousLinearMap.id ℝ ℝ))) lam := by
    simpa [Function.comp_def] using
      hfd_v1.comp (𝕜 := ℝ) lam ((hasFDerivAt_const x lam).prodMk (hasFDerivAt_id lam))
  have hdiff1 : DifferentiableAt ℝ (fun y ↦ deriv (g y) lam) x :=
    hL1.differentiableAt.congr_of_eventuallyEq heq1
  have hdiff2 : DifferentiableAt ℝ (fun s ↦ coordDeriv μ (fun y ↦ g y s) x) lam :=
    hL2.differentiableAt.congr_of_eventuallyEq heq2
  have hsymm := hg.isSymmSndFDerivAt (by simp)
  have hval1 : coordDeriv μ (fun y ↦ deriv (g y) lam) x =
      fderiv ℝ (fderiv ℝ G) (x, lam) v1 v2 := by
    rw [coordDeriv_def, Filter.EventuallyEq.fderiv_eq heq1, hL1.fderiv]
    simp [v1, v2, e]
  have hval2 : deriv (fun s ↦ coordDeriv μ (fun y ↦ g y s) x) lam =
      fderiv ℝ (fderiv ℝ G) (x, lam) v2 v1 := by
    rw [Filter.EventuallyEq.deriv_eq heq2, hL2.hasDerivAt.deriv]
    simp [v1, v2]
  exact ⟨hval1.trans ((hsymm.eq v1 v2).trans hval2.symm), hdiff1, hdiff2⟩

private lemma hasFDerivAt_su2ToVec {M : Spacetime2D → Matrix (Fin 2) (Fin 2) ℂ} {x : Spacetime2D}
    (hM : MatDifferentiableAt M x) :
    HasFDerivAt (fun y ↦ su2ToVec (M y))
      (∑ a : Fin 3,
        (fderiv ℝ (fun y ↦ -(M y * su2Basis a).trace.re) x).smulRight
          (EuclideanSpace.single a (1 : ℝ))) x := by
  have hM' := (matDifferentiableAt_iff M x).mp hM
  have hf_diff : ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ -(M y * su2Basis a).trace.re) x := by
    intro a
    have htr : DifferentiableAt ℝ (fun y ↦ (M y * su2Basis a).trace) x := by
      have hfn : (fun y ↦ (M y * su2Basis a).trace) =
          fun y ↦ ∑ i : Fin 2, ∑ j : Fin 2, M y i j * su2Basis a j i := by
        funext y; simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfn]
      exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
        (hM' i j).mul_const _
    exact (Complex.reCLM.differentiableAt.comp x htr).neg
  have hsu2 : (fun y ↦ su2ToVec (M y)) =
      fun y ↦ ∑ a : Fin 3, (-(M y * su2Basis a).trace.re) • EuclideanSpace.single a (1 : ℝ) := by
    funext y
    ext b
    fin_cases b <;> simp [su2ToVec_def, Fin.sum_univ_three]
  rw [hsu2]
  exact HasFDerivAt.fun_sum fun a _ ↦
    (hf_diff a).hasFDerivAt.smul_const (EuclideanSpace.single a (1 : ℝ))

private lemma paramTangent_su2ToVec {M : Spacetime2D → Matrix (Fin 2) (Fin 2) ℂ}
    {x : Spacetime2D} (hM : MatDifferentiableAt M x) (α : Fin 2) :
    ParametricSurface.paramTangent (fun y ↦ su2ToVec (M y)) x α =
      su2ToVec (matCoordDeriv α M x) := by
  have hM' := (matDifferentiableAt_iff M x).mp hM
  have hf := hasFDerivAt_su2ToVec hM
  rw [ParametricSurface.paramTangent_def, hf.fderiv]
  have hcoord : ∀ a : Fin 3,
      fderiv ℝ (fun y ↦ (M y * su2Basis a).trace.re) x (EuclideanSpace.single α 1) =
        (matCoordDeriv α M x * su2Basis a).trace.re := by
    intro a
    have hfn : (fun y ↦ (M y * su2Basis a).trace) =
        fun y ↦ ∑ i : Fin 2, ∑ j : Fin 2, M y i j * su2Basis a j i := by
      funext y; simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    have htr_diff : DifferentiableAt ℝ (fun y ↦ (M y * su2Basis a).trace) x := by
      rw [hfn]
      exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
        (hM' i j).mul_const _
    have hre_f : (fun y ↦ (M y * su2Basis a).trace.re) =
        Complex.reCLM ∘ fun y ↦ (M y * su2Basis a).trace := rfl
    rw [hre_f, (Complex.reCLM.hasFDerivAt.comp x htr_diff.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
    rw [hfn, fderiv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hM' i j).mul_const _]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ i j : Fin 2,
        fderiv ℝ (fun y ↦ M y i j * su2Basis a j i) x (EuclideanSpace.single α 1) =
          matCoordDeriv α M x i j * su2Basis a j i := by
      intro i j
      have hmul := (hM' i j).hasFDerivAt.mul_const (su2Basis a j i)
      have hf_eq := congrArg (fun T : Spacetime2D →L[ℝ] ℂ ↦ T (EuclideanSpace.single α 1))
        hmul.fderiv
      simpa [matCoordDeriv_apply, coordDeriv_def, mul_comm] using hf_eq
    simp_rw [fderiv_fun_sum fun j _ ↦ (hM' _ j).mul_const _, FunLike.coe_sum,
      Finset.sum_apply, hterm]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ext a
  fin_cases a <;> simp [hcoord, su2ToVec_def, Fin.sum_univ_three]

end RealSymTafel

/-! ### 2. Curvature formulas for `cp1RealSymTafel` via `ParametricSurface` -/

section RealParametricSurface

private lemma cp1RealSymTafel_tangent_eventually {Φ : Spacetime2D → ℝ → TauCeti.SU2}
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D} (lam : ℝ)
    (hΦ : ∀ i j : Fin 2, ContDiffAt ℝ 2 (Function.uncurry fun y l ↦
      (Φ y l : Matrix (Fin 2) (Fin 2) ℂ) i j) (x, lam))
    (hlin : ∀ α : Fin 2, ∀ᶠ y in 𝓝 x, ∀ᶠ l in 𝓝 lam,
      matCoordDeriv α (fun z ↦ (Φ z l : Matrix (Fin 2) (Fin 2) ℂ)) y =
        (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) *
          (Φ y l : Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    ∀ α : Fin 2, ∀ᶠ y in 𝓝 x,
      ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) y α =
        su2AdIso (Φ y lam) (su2ToVec (matDerivR
          (fun l ↦ if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) lam)) := by
  let Φmat : Spacetime2D → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y l ↦ Φ y l
  have hΦ_ev : ∀ᶠ y in 𝓝 x, ∀ i j : Fin 2,
      ContDiffAt ℝ 2 (Function.uncurry fun z l ↦ Φmat z l i j) (y, lam) := by
    have h_each : ∀ i j : Fin 2, ∀ᶠ y in 𝓝 x,
        ContDiffAt ℝ 2 (Function.uncurry fun z l ↦ Φmat z l i j) (y, lam) := fun i j ↦
      (continuousAt_id.prodMk continuousAt_const).eventually ((hΦ i j).eventually (by decide))
    exact Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ h_each i j
  have hφ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hunit_ev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ‖φ z‖ ^ 2 = 1 :=
    eventually_nhds_iff.mpr (by
      obtain ⟨s, hs_sub, hs_open, hx_s⟩ := eventually_nhds_iff.mp hunit
      exact ⟨s, fun y hy ↦ eventually_nhds_iff.mpr ⟨s, hs_sub, hs_open, hy⟩, hs_open, hx_s⟩)
  intro α
  refine (hΦ_ev.and ((hlin α).and (hφ_ev.and hunit_ev))).mono fun y ⟨hyΦ, hylin, hyφ, hyu⟩ ↦ ?_
  have hΦy_diff : MatDifferentiableAt (fun z ↦ Φmat z lam) y :=
    (matDifferentiableAt_iff _ _).mpr fun i j ↦ by
      have hd1 : DifferentiableAt ℝ (Function.uncurry fun z l ↦ Φmat z l i j) (y, lam) :=
        (hyΦ i j).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (fun z : Spacetime2D ↦ (z, lam)) y :=
        differentiableAt_id.prodMk (differentiableAt_const lam)
      simpa [Function.comp_def] using hd1.comp y hd2
  have hdΦl_diff : MatDifferentiableAt (fun z ↦ matDerivR (Φmat z) lam) y :=
    (matDifferentiableAt_iff _ _).mpr fun i j ↦ (real_dirDeriv_derivR_comm 0 (hyΦ i j)).2.1
  have hdet : IsUnit (Φmat y lam).det :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (Φ y lam).2).2 ▸ isUnit_one
  have hfn_r : cp1RealSymTafel Φ lam =
      fun z ↦ su2ToVec ((Φmat z lam)⁻¹ * matDerivR (Φmat z) lam) := rfl
  have hr_diff : MatDifferentiableAt (fun z ↦ (Φmat z lam)⁻¹ * matDerivR (Φmat z) lam) y := by
    have hinv := matDifferentiableAt_inv hΦy_diff hdet
    rw [matDifferentiableAt_iff]
    intro i j
    have hfun : (fun z ↦ ((Φmat z lam)⁻¹ * matDerivR (Φmat z) lam) i j) =
        fun z ↦ ∑ k : Fin 2, (Φmat z lam)⁻¹ i k * matDerivR (Φmat z) lam k j :=
      funext fun z ↦ by simp [Matrix.mul_apply]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((matDifferentiableAt_iff _ _).mp hinv i k).mul
        ((matDifferentiableAt_iff _ _).mp hdΦl_diff k j)
  rw [hfn_r, paramTangent_su2ToVec hr_diff α,
    matCoordDeriv_mul (matDifferentiableAt_inv hΦy_diff hdet) hdΦl_diff α,
    matCoordDeriv_inv hΦy_diff hdet α]
  have hcomm_mat : matCoordDeriv α (fun z ↦ matDerivR (Φmat z) lam) y =
      matDerivR (fun l ↦ matCoordDeriv α (fun z ↦ Φmat z l) y) lam := by
    ext i j
    simp only [matCoordDeriv_apply, matDerivR_apply]
    exact (real_dirDeriv_derivR_comm α (hyΦ i j)).1
  have hlin_deriv : matDerivR (fun l ↦ matCoordDeriv α (fun z ↦ Φmat z l) y) lam =
      matDerivR (fun l ↦ (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) *
        Φmat y l) lam := by
    ext i j
    rw [matDerivR_apply, matDerivR_apply]
    exact Filter.EventuallyEq.deriv_eq (hylin.mono fun l hl ↦ congrFun (congrFun hl i) j)
  have hL_diff : ∀ i j : Fin 2, DifferentiableAt ℝ
      (fun l ↦ (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) i j) lam := by
    intro i j
    have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    rcases hα with rfl | rfl
    · simp only [↓reduceIte]
      have hfn : (fun l ↦ cpnLaxReal0 l φ y i j) = fun l ↦
          ((2 / (1 + l ^ 2) : ℝ) : ℂ) * projCurrent 0 φ y i j +
            ((-2 * l / (1 + l ^ 2) : ℝ) : ℂ) * projCurrent 1 φ y i j := by
        funext l; simp [cpnLaxReal0_def, smul_eq_mul]; ring
      rw [hfn]
      have hd_den : DifferentiableAt ℝ (fun l : ℝ ↦ 1 + l ^ 2) lam :=
        (differentiableAt_id.pow 2).const_add 1
      have hne : 1 + lam ^ 2 ≠ 0 := by positivity
      exact (((Complex.ofRealCLM.differentiableAt.comp lam
        ((differentiableAt_const 2).div hd_den hne)).mul_const _)).add
        ((Complex.ofRealCLM.differentiableAt.comp lam
          (((differentiableAt_id.const_mul (-2)).div hd_den hne))).mul_const _)
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      have hfn : (fun l ↦ cpnLaxReal1 l φ y i j) = fun l ↦
          ((2 / (1 + l ^ 2) : ℝ) : ℂ) * projCurrent 1 φ y i j +
            ((2 * l / (1 + l ^ 2) : ℝ) : ℂ) * projCurrent 0 φ y i j := by
        funext l; simp [cpnLaxReal1_def, smul_eq_mul]; ring
      rw [hfn]
      have hd_den : DifferentiableAt ℝ (fun l : ℝ ↦ 1 + l ^ 2) lam :=
        (differentiableAt_id.pow 2).const_add 1
      have hne : 1 + lam ^ 2 ≠ 0 := by positivity
      exact (((Complex.ofRealCLM.differentiableAt.comp lam
        ((differentiableAt_const 2).div hd_den hne)).mul_const _)).add
        ((Complex.ofRealCLM.differentiableAt.comp lam
          (((differentiableAt_id.const_mul 2).div hd_den hne))).mul_const _)
  have hΦl_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun l ↦ Φmat y l i j) lam :=
    fun i j ↦ by
      have hd1 : DifferentiableAt ℝ (Function.uncurry fun z l ↦ Φmat z l i j) (y, lam) :=
        (hyΦ i j).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (fun l : ℝ ↦ (y, l)) lam :=
        (differentiableAt_const y).prodMk differentiableAt_id
      simpa [Function.comp_def] using hd1.comp lam hd2
  have hmul_deriv : matDerivR (fun l ↦
      (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) * Φmat y l) lam =
      matDerivR (fun l ↦ if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) lam *
        Φmat y lam +
      (if α = 0 then cpnLaxReal0 lam φ y else cpnLaxReal1 lam φ y) * matDerivR (Φmat y) lam := by
    ext i j
    simp only [matDerivR_apply, Matrix.add_apply, Matrix.mul_apply]
    have hd : ∀ k : Fin 2, DifferentiableAt ℝ
        (fun l ↦ (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) i k *
          Φmat y l k j) lam := fun k ↦ (hL_diff i k).mul (hΦl_diff k j)
    rw [deriv_fun_sum fun k _ ↦ hd k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ deriv_mul (hL_diff i k) (hΦl_diff k j)
  have hmat_eq : (-(Φmat y lam)⁻¹ * matCoordDeriv α (fun z ↦ Φmat z lam) y * (Φmat y lam)⁻¹ *
        matDerivR (Φmat y) lam +
      (Φmat y lam)⁻¹ * matCoordDeriv α (fun z ↦ matDerivR (Φmat z) lam) y) =
      (Φmat y lam)⁻¹ *
        matDerivR (fun l ↦ if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) lam *
        Φmat y lam := by
    rw [hcomm_mat, hlin_deriv, hmul_deriv, hylin.self_of_nhds]
    simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]
    have hid : (Φmat y lam)⁻¹ * ((if α = 0 then cpnLaxReal0 lam φ y else cpnLaxReal1 lam φ y) *
        (Φmat y lam * ((Φmat y lam)⁻¹ * matDerivR (Φmat y) lam))) =
        (Φmat y lam)⁻¹ * ((if α = 0 then cpnLaxReal0 lam φ y else cpnLaxReal1 lam φ y) *
          matDerivR (Φmat y) lam) := by
      rw [← Matrix.mul_assoc (Φmat y lam), Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [hid]
    abel
  rw [hmat_eq]
  have hdL_su2 := matDerivR_cpnLaxReal_mem_su2 lam α hyφ hyu
  rw [su2AdIso_apply, vecToSu2_su2ToVec hdL_su2.1 hdL_su2.2]

/-- Squared Euclidean norm of `normalCross (cp1RealSymTafel Φ lam) x` and positive definiteness
of `ParametricSurface.firstFundForm`:
$\|\partial_0 \sigma \times \partial_1 \sigma\|^2 =
\frac{64}{(1+\lambda^2)^4}(|D_+\phi|^2 - |D_-\phi|^2)^2$, so `firstFundForm` is positive
definite if and only if $|D_+\phi|^2 \neq |D_-\phi|^2$. -/
theorem cp1RealSymTafel_normalCross_norm_sq {Φ : Spacetime2D → ℝ → TauCeti.SU2}
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D} (lam : ℝ)
    (hΦ : ∀ i j : Fin 2, ContDiffAt ℝ 2 (Function.uncurry fun y l ↦
      (Φ y l : Matrix (Fin 2) (Fin 2) ℂ) i j) (x, lam))
    (hlin : ∀ α : Fin 2, ∀ᶠ y in 𝓝 x, ∀ᶠ l in 𝓝 lam,
      matCoordDeriv α (fun z ↦ (Φ z l : Matrix (Fin 2) (Fin 2) ℂ)) y =
        (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) *
          (Φ y l : Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    ‖ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x‖ ^ 2 =
      (64 / (1 + lam ^ 2) ^ 4) *
        (‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2) ^ 2 ∧
      ((ParametricSurface.firstFundForm (cp1RealSymTafel Φ lam) x).PosDef ↔
        ‖covDerivPlus φ x‖ ^ 2 ≠ ‖covDerivMinus φ x‖ ^ 2) := by
  have htan := cp1RealSymTafel_tangent_eventually lam hΦ hlin hφ hunit
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  let dL0 := matDerivR (fun l ↦ cpnLaxReal0 l φ x) lam
  let dL1 := matDerivR (fun l ↦ cpnLaxReal1 l φ x) lam
  have htan0 : ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) x 0 =
      su2AdIso (Φ x lam) (su2ToVec dL0) := (htan 0).self_of_nhds
  have htan1 : ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) x 1 =
      su2AdIso (Φ x lam) (su2ToVec dL1) := (htan 1).self_of_nhds
  have hdL0 : dL0ᴴ = -dL0 ∧ dL0.trace = 0 := by
    simpa [dL0] using matDerivR_cpnLaxReal_mem_su2 lam 0 hφx hunit
  have hdL1 : dL1ᴴ = -dL1 ∧ dL1.trace = 0 := by
    simpa [dL1] using matDerivR_cpnLaxReal_mem_su2 lam 1 hφx hunit
  have hnorm_cross : ‖ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x‖ ^ 2 =
      -(1 / 2 : ℝ) * (⁅dL0, dL1⁆ * ⁅dL0, dL1⁆).trace.re := by
    rw [ParametricSurface.normalCross_def, htan0, htan1, su2AdIso_preserves_cross,
      (su2AdIso (Φ x lam)).norm_map]
    set w := toLp 2 (ofLp (su2ToVec dL0) ⨯₃ ofLp (su2ToVec dL1))
    have hw_sq : ((2 * ‖w‖ ^ 2 : ℝ) : ℂ) = -(⁅dL0, dL1⁆ * ⁅dL0, dL1⁆).trace := by
      have hbr := su2_bracket_eq_cross (su2ToVec dL0) (su2ToVec dL1)
      rw [vecToSu2_su2ToVec hdL0.1 hdL0.2, vecToSu2_su2ToVec hdL1.1 hdL1.2] at hbr
      change _ = -(⁅dL0, dL1⁆ * ⁅dL0, dL1⁆).trace
      rw [hbr, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      have h2c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hinn := su2_inner_vecToSu2 w w
      rw [← real_inner_self_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_ofNat, ← hinn]
      calc ((2 : ℂ) * -(vecToSu2 w * vecToSu2 w).trace)
          = -((Real.sqrt 2 : ℂ) ^ 2 * (vecToSu2 w * vecToSu2 w).trace) := by rw [h2c]; ring
        _ = -((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (vecToSu2 w * vecToSu2 w).trace)) := by
            ring
    have hre := congrArg Complex.re hw_sq
    simp only [Complex.ofReal_re, Complex.neg_re] at hre
    linarith
  have hden_c : (1 + (lam : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 1 + lam ^ 2 ≠ 0)
  have hcomm_dL : ⁅dL0, dL1⁆ =
      ((4 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) • ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ := by
    simp only [dL0, dL1, matDerivR_cpnLaxReal0, matDerivR_cpnLaxReal1]
    set s : ℂ := ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ)
    set a : ℂ := ((-2 * lam : ℝ) : ℂ)
    set b : ℂ := ((lam ^ 2 - 1 : ℝ) : ℂ)
    rw [Ring.lie_def, Ring.lie_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsum_eq :
        (∑ k, ((s * (a * projCurrent 0 φ x i k + b * projCurrent 1 φ x i k)) *
            (s * (a * projCurrent 1 φ x k j - b * projCurrent 0 φ x k j)) -
          (s * (a * projCurrent 1 φ x i k - b * projCurrent 0 φ x i k)) *
            (s * (a * projCurrent 0 φ x k j + b * projCurrent 1 φ x k j)))) =
        ∑ k, s ^ 2 * (a ^ 2 + b ^ 2) *
          (projCurrent 0 φ x i k * projCurrent 1 φ x k j -
            projCurrent 1 φ x i k * projCurrent 0 φ x k j) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum_eq, ← Finset.mul_sum]
    congr 1
    simp only [s, a, b]
    push_cast
    field_simp [hden_c]
    ring
  have htr_dL : (⁅dL0, dL1⁆ * ⁅dL0, dL1⁆).trace =
      ((-128 / (1 + lam ^ 2) ^ 4 : ℝ) : ℂ) *
        ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [hcomm_dL, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, projCurrent_commutator_01_eq_pm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      cp1_trace_sq_commutator_projCurrentPM hφx hunit]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    calc ((4 / (1 + (lam : ℂ) ^ 2) ^ 2) * ((4 / (1 + (lam : ℂ) ^ 2) ^ 2) *
          (-2 * Complex.I * (-2 * Complex.I *
            (2 * ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℂ) ^ 2))))))
        = ((128 * Complex.I ^ 2 : ℂ) / (1 + (lam : ℂ) ^ 2) ^ 4) *
            ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℂ) ^ 2) := by
          field_simp [hden_c]; ring
      _ = ((-128 : ℂ) / (1 + (lam : ℂ) ^ 2) ^ 4) *
            ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℂ) ^ 2) := by
          rw [hI2]; ring
  have hre_tr : (⁅dL0, dL1⁆ * ⁅dL0, dL1⁆).trace.re =
      (-128 / (1 + lam ^ 2) ^ 4) * (‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2) ^ 2 := by
    rw [htr_dL, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsq_val : ‖ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x‖ ^ 2 =
      (64 / (1 + lam ^ 2) ^ 4) * (‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2) ^ 2 := by
    rw [hnorm_cross, hre_tr]
    ring
  refine ⟨hsq_val, ?_⟩
  rw [ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero, ne_eq,
    ← norm_eq_zero, ← sq_eq_zero_iff, hsq_val, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  have hpos : (64 / (1 + lam ^ 2) ^ 4 : ℝ) ≠ 0 := by positivity
  simp [hpos]

private lemma cp1RealSymTafel_secondDeriv_inner_normalCross {Φ : Spacetime2D → ℝ → TauCeti.SU2}
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D} (lam : ℝ)
    (hΦ : ∀ i j : Fin 2, ContDiffAt ℝ 2 (Function.uncurry fun y l ↦
      (Φ y l : Matrix (Fin 2) (Fin 2) ℂ) i j) (x, lam))
    (hlin : ∀ α : Fin 2, ∀ᶠ y in 𝓝 x, ∀ᶠ l in 𝓝 lam,
      matCoordDeriv α (fun z ↦ (Φ z l : Matrix (Fin 2) (Fin 2) ℂ)) y =
        (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) *
          (Φ y l : Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (heom : cpnEOM φ x) :
    ∀ α β : Fin 2,
      inner ℝ (ParametricSurface.paramSecondDeriv (cp1RealSymTafel Φ lam) x α β)
          (ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x) =
        if α = β then
          -(8 / (Real.sqrt 2 * (1 + lam ^ 2) ^ 3)) *
            (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ *
              ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆).trace.re
        else 0 := by
  let Φmat : Spacetime2D → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y l ↦ Φ y l
  have htan := cp1RealSymTafel_tangent_eventually lam hΦ hlin hφ hunit
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hΦ_diff : MatDifferentiableAt (fun y ↦ Φmat y lam) x :=
    (matDifferentiableAt_iff _ _).mpr fun i j ↦ by
      have hd1 : DifferentiableAt ℝ (Function.uncurry fun z l ↦ Φmat z l i j) (x, lam) :=
        (hΦ i j).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (fun z : Spacetime2D ↦ (z, lam)) x :=
        differentiableAt_id.prodMk (differentiableAt_const lam)
      simpa [Function.comp_def] using hd1.comp x hd2
  have hdet : IsUnit (Φmat x lam).det :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (Φ x lam).2).2 ▸ isUnit_one
  have hk0 := matDifferentiableAt_projCurrent hφ 0
  have hk1 := matDifferentiableAt_projCurrent hφ 1
  let dL : Fin 2 → Spacetime2D → Matrix (Fin 2) (Fin 2) ℂ := fun β y ↦
    matDerivR (fun l ↦ if β = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) lam
  have hdL_diff : ∀ β : Fin 2, MatDifferentiableAt (dL β) x := fun β ↦ by
    have hβ : β = 0 ∨ β = 1 := by fin_cases β <;> simp
    rcases hβ with rfl | rfl
    · have hfn : dL 0 = fun y ↦ ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) •
          (((-2 * lam : ℝ) : ℂ) • projCurrent 0 φ y +
            ((lam ^ 2 - 1 : ℝ) : ℂ) • projCurrent 1 φ y) :=
        funext fun y ↦ matDerivR_cpnLaxReal0 lam φ y
      rw [hfn]
      exact matDifferentiableAt_const_smul _
        (matDifferentiableAt_add (matDifferentiableAt_const_smul _ hk0)
          (matDifferentiableAt_const_smul _ hk1))
    · have hfn : dL 1 = fun y ↦ ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) •
          (((-2 * lam : ℝ) : ℂ) • projCurrent 1 φ y -
            ((lam ^ 2 - 1 : ℝ) : ℂ) • projCurrent 0 φ y) :=
        funext fun y ↦ matDerivR_cpnLaxReal1 lam φ y
      rw [hfn]
      exact matDifferentiableAt_const_smul _
        (matDifferentiableAt_sub (matDifferentiableAt_const_smul _ hk1)
          (matDifferentiableAt_const_smul _ hk0))
  have hΦ_inv_diff : MatDifferentiableAt (fun y ↦ (Φmat y lam)⁻¹) x :=
    matDifferentiableAt_inv hΦ_diff hdet
  have hconj_diff : ∀ β : Fin 2,
      MatDifferentiableAt (fun y ↦ (Φmat y lam)⁻¹ * dL β y * Φmat y lam) x := by
    intro β
    have hmul1 : MatDifferentiableAt (fun y ↦ (Φmat y lam)⁻¹ * dL β y) x :=
      (matDifferentiableAt_iff _ _).mpr fun i j ↦ by
        have hfn : (fun y ↦ ((Φmat y lam)⁻¹ * dL β y) i j) =
            fun y ↦ ∑ k : Fin 2, (Φmat y lam)⁻¹ i k * dL β y k j :=
          funext fun y ↦ by simp [Matrix.mul_apply]
        rw [hfn]
        exact DifferentiableAt.fun_sum fun k _ ↦
          ((matDifferentiableAt_iff _ _).mp hΦ_inv_diff i k).mul
            ((matDifferentiableAt_iff _ _).mp (hdL_diff β) k j)
    rw [matDifferentiableAt_iff]
    intro i j
    have hfn : (fun y ↦ ((Φmat y lam)⁻¹ * dL β y * Φmat y lam) i j) =
        fun y ↦ ∑ k : Fin 2, ((Φmat y lam)⁻¹ * dL β y) i k * Φmat y lam k j :=
      funext fun y ↦ by simp [Matrix.mul_apply]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((matDifferentiableAt_iff _ _).mp hmul1 i k).mul
        ((matDifferentiableAt_iff _ _).mp hΦ_diff k j)
  have had_su2 : ∀ (y : Spacetime2D) (W : Matrix (Fin 2) (Fin 2) ℂ),
      Wᴴ = -W → W.trace = 0 →
      su2AdIso (Φ y lam) (su2ToVec W) = su2ToVec ((Φmat y lam)⁻¹ * W * Φmat y lam) := by
    intro y W hW1 hW2
    rw [su2AdIso_apply, vecToSu2_su2ToVec hW1 hW2]
  have hdL_su2 : ∀ β : Fin 2, (dL β x)ᴴ = -dL β x ∧ (dL β x).trace = 0 := fun β ↦
    matDerivR_cpnLaxReal_mem_su2 lam β hφx hunit
  have hnc_eq : ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x =
      su2AdIso (Φ x lam) ((Real.sqrt 2)⁻¹ • su2ToVec ⁅dL 0 x, dL 1 x⁆) := by
    have ht0 : ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) x 0 =
        su2AdIso (Φ x lam) (su2ToVec (dL 0 x)) := (htan 0).self_of_nhds
    have ht1 : ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) x 1 =
        su2AdIso (Φ x lam) (su2ToVec (dL 1 x)) := (htan 1).self_of_nhds
    rw [ParametricSurface.normalCross_def, ht0, ht1, su2AdIso_preserves_cross]
    congr 1
    have hbr := su2_bracket_eq_cross (su2ToVec (dL 0 x)) (su2ToVec (dL 1 x))
    rw [vecToSu2_su2ToVec (hdL_su2 0).1 (hdL_su2 0).2,
      vecToSu2_su2ToVec (hdL_su2 1).1 (hdL_su2 1).2] at hbr
    have hvec_eq := congrArg (fun M ↦ su2ToVec ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • M)) hbr
    have hlin_su2 : ∀ (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ),
        su2ToVec ((c : ℂ) • M) = c • su2ToVec M := fun c M ↦ by
      ext a
      simp [su2ToVec_def, Matrix.trace_smul]
    simp only [hlin_su2] at hvec_eq
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, su2ToVec_vecToSu2] at hvec_eq
    exact hvec_eq.symm
  have hden_r0 : 1 + lam ^ 2 ≠ 0 := by positivity
  have hden_c0 : (1 + (lam : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_r0
  have hcomm_dL : ⁅dL 0 x, dL 1 x⁆ =
      ((4 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) • ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ := by
    have hd0 : dL 0 x = matDerivR (fun l ↦ cpnLaxReal0 l φ x) lam := rfl
    have hd1 : dL 1 x = matDerivR (fun l ↦ cpnLaxReal1 l φ x) lam := rfl
    rw [hd0, hd1, matDerivR_cpnLaxReal0, matDerivR_cpnLaxReal1, Ring.lie_def, Ring.lie_def]
    set s : ℂ := ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ)
    set a : ℂ := ((-2 * lam : ℝ) : ℂ)
    set b : ℂ := ((lam ^ 2 - 1 : ℝ) : ℂ)
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsum_eq :
        (∑ k, ((s * (a * projCurrent 0 φ x i k + b * projCurrent 1 φ x i k)) *
            (s * (a * projCurrent 1 φ x k j - b * projCurrent 0 φ x k j)) -
          (s * (a * projCurrent 1 φ x i k - b * projCurrent 0 φ x i k)) *
            (s * (a * projCurrent 0 φ x k j + b * projCurrent 1 φ x k j)))) =
        ∑ k, s ^ 2 * (a ^ 2 + b ^ 2) *
          (projCurrent 0 φ x i k * projCurrent 1 φ x k j -
            projCurrent 1 φ x i k * projCurrent 0 φ x k j) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum_eq, ← Finset.mul_sum]
    congr 1
    simp only [s, a, b]
    push_cast
    field_simp [hden_c0]
    ring
  have hcomm_su2 : ⁅dL 0 x, dL 1 x⁆ᴴ = -⁅dL 0 x, dL 1 x⁆ ∧ ⁅dL 0 x, dL 1 x⁆.trace = 0 := by
    refine ⟨?_, ?_⟩
    · rw [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, (hdL_su2 0).1, (hdL_su2 1).1, neg_mul_neg, neg_mul_neg]
      abel
    · rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hK_ent := cp1_trace_commutator01_entries hφ hunit heom
  intro α β
  have hφ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hunit_ev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ‖φ z‖ ^ 2 = 1 :=
    eventually_nhds_iff.mpr (by
      obtain ⟨s, hs_sub, hs_open, hx_s⟩ := eventually_nhds_iff.mp hunit
      exact ⟨s, fun y hy ↦ eventually_nhds_iff.mpr ⟨s, hs_sub, hs_open, hy⟩, hs_open, hx_s⟩)
  let K₀ := projCurrent 0 φ x
  let K₁ := projCurrent 1 φ x
  let C := ⁅K₀, K₁⁆
  have hbr_lin : ∀ c0 c1 d0 d1 : ℂ,
      ⁅c0 • K₀ + c1 • K₁, d0 • K₀ + d1 • K₁⁆ = (c0 * d1 - c1 * d0) • C := by
    intro c0 c1 d0 d1
    ext i j
    simp only [C, K₀, K₁, Ring.lie_def, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  let s1 : ℂ := ((2 / (1 + lam ^ 2) : ℝ) : ℂ)
  let s2 : ℂ := ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ)
  let a : ℂ := ((-2 * lam : ℝ) : ℂ)
  let b : ℂ := ((lam ^ 2 - 1 : ℝ) : ℂ)
  have hden_r : 1 + lam ^ 2 ≠ 0 := by positivity
  have hden_c : (1 + (lam : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_r
  have hdL0_expr : dL 0 x = (s2 * a) • K₀ + (s2 * b) • K₁ := by
    change matDerivR (fun l ↦ cpnLaxReal0 l φ x) lam = _
    rw [matDerivR_cpnLaxReal0]
    ext i j; simp [s2, a, b, K₀, K₁, smul_eq_mul]; ring
  have hdL1_expr : dL 1 x = (-s2 * b) • K₀ + (s2 * a) • K₁ := by
    change matDerivR (fun l ↦ cpnLaxReal1 l φ x) lam = _
    rw [matDerivR_cpnLaxReal1]
    ext i j; simp [s2, a, b, K₀, K₁, smul_eq_mul]; ring
  have hL0_expr : cpnLaxReal0 lam φ x = s1 • K₀ + (-s1 * (lam : ℂ)) • K₁ := by
    rw [cpnLaxReal0_def]
    ext i j; simp [s1, K₀, K₁, smul_eq_mul]; ring
  have hL1_expr : cpnLaxReal1 lam φ x = (s1 * (lam : ℂ)) • K₀ + s1 • K₁ := by
    rw [cpnLaxReal1_def]
    ext i j; simp [s1, K₀, K₁, smul_eq_mul]; ring
  have htan_β_ev : (fun q ↦ ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) q β) =ᶠ[𝓝 x]
      fun y ↦ su2ToVec ((Φmat y lam)⁻¹ * dL β y * Φmat y lam) := by
    refine ((htan β).and (hφ_ev.and hunit_ev)).mono fun y ⟨hy_tan, hyφ, hyu⟩ ↦ ?_
    have hdl := matDerivR_cpnLaxReal_mem_su2 lam β hyφ hyu
    dsimp only
    rw [hy_tan, had_su2 y (dL β y) hdl.1 hdl.2]
  let Lα := if α = 0 then cpnLaxReal0 lam φ x else cpnLaxReal1 lam φ x
  let M := matCoordDeriv α (dL β) x + ⁅dL β x, Lα⁆
  have hM_su2 : Mᴴ = -M ∧ M.trace = 0 := by
    have hL_su2 : Lαᴴ = -Lα ∧ Lα.trace = 0 := by
      have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
      rcases hα with rfl | rfl
      · simp only [Lα, ↓reduceIte]
        exact ⟨cpnLaxReal0_mem_skewAdjoint lam hφx hunit, trace_cpnLaxReal0 lam φ x⟩
      · simp only [Lα, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact ⟨cpnLaxReal1_mem_skewAdjoint lam hφx hunit, trace_cpnLaxReal1 lam φ x⟩
    have hderiv_conj : ∀ (A : Spacetime2D → Matrix (Fin 2) (Fin 2) ℂ),
        MatDifferentiableAt A x → (∀ᶠ y in 𝓝 x, (A y)ᴴ = -A y) →
        (matCoordDeriv α A x)ᴴ = -matCoordDeriv α A x := fun A hA hAc ↦ by
      ext i j
      have hfn : (fun y ↦ A y j i) =ᶠ[𝓝 x] fun y ↦ -starRingEnd ℂ (A y i j) :=
        hAc.mono fun y hy ↦ by
          have hc := congrFun (congrFun hy j) i
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using (congrArg Neg.neg hc).symm
      have h1 : coordDeriv α (fun y ↦ A y j i) x =
          -starRingEnd ℂ (coordDeriv α (fun y ↦ A y i j) x) := by
        have hconj :=
          Complex.conjCLE.hasFDerivAt.comp x ((matDifferentiableAt_iff _ _).mp hA i j).hasFDerivAt
        have heq : (fun y ↦ starRingEnd ℂ (A y i j)) = Complex.conjCLE ∘ fun y ↦ A y i j := rfl
        rw [coordDeriv_def, Filter.EventuallyEq.fderiv_eq hfn, fderiv_fun_neg, neg_apply, heq,
          hconj.fderiv]
        simp [coordDeriv_def]
      have h1' := congrArg (starRingEnd ℂ) h1
      simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1'
      simpa [Matrix.conjTranspose_apply, Matrix.neg_apply, matCoordDeriv_apply,
        Complex.star_def] using h1'
    have hderiv_tr : ∀ (A : Spacetime2D → Matrix (Fin 2) (Fin 2) ℂ),
        MatDifferentiableAt A x → (∀ y, (A y).trace = 0) →
        (matCoordDeriv α A x).trace = 0 := fun A hA hAt ↦ by
      have hfn : (fun y ↦ ∑ i : Fin 2, A y i i) = fun _ ↦ (0 : ℂ) := funext fun y ↦ hAt y
      have hd : ∀ i ∈ (Finset.univ : Finset (Fin 2)), DifferentiableAt ℝ (fun y ↦ A y i i) x :=
        fun i _ ↦ (matDifferentiableAt_iff _ _).mp hA i i
      have hs := congrArg (fun T : Spacetime2D →L[ℝ] ℂ ↦ T (EuclideanSpace.single α 1))
        (fderiv_fun_sum hd)
      rw [show (fun y ↦ ∑ i ∈ Finset.univ, A y i i) = fun _ ↦ (0 : ℂ) from hfn,
        (hasFDerivAt_const (0 : ℂ) x).fderiv] at hs
      simpa [Matrix.trace, Matrix.diag_apply, matCoordDeriv_apply, coordDeriv_def] using hs.symm
    have hdL_ev_su2 : ∀ᶠ y in 𝓝 x, (dL β y)ᴴ = -dL β y :=
      (hφ_ev.and hunit_ev).mono fun y ⟨hyφ, hyu⟩ ↦
        (matDerivR_cpnLaxReal_mem_su2 lam β hyφ hyu).1
    have hdL_all_tr : ∀ y, (dL β y).trace = 0 := fun y ↦ by
      have hβ : β = 0 ∨ β = 1 := by fin_cases β <;> simp
      rcases hβ with rfl | rfl
      · change (matDerivR (fun l ↦ cpnLaxReal0 l φ y) lam).trace = 0
        rw [matDerivR_cpnLaxReal0]
        simp only [Matrix.trace_smul, Matrix.trace_add, trace_projCurrent, smul_zero, add_zero]
      · change (matDerivR (fun l ↦ cpnLaxReal1 l φ y) lam).trace = 0
        rw [matDerivR_cpnLaxReal1]
        simp only [Matrix.trace_smul, Matrix.trace_sub, trace_projCurrent, smul_zero, sub_zero]
    have hd_su2 : (matCoordDeriv α (dL β) x)ᴴ = -matCoordDeriv α (dL β) x ∧
        (matCoordDeriv α (dL β) x).trace = 0 :=
      ⟨hderiv_conj (dL β) (hdL_diff β) hdL_ev_su2, hderiv_tr (dL β) (hdL_diff β) hdL_all_tr⟩
    have hbr_su2 : ⁅dL β x, Lα⁆ᴴ = -⁅dL β x, Lα⁆ ∧ ⁅dL β x, Lα⁆.trace = 0 := by
      refine ⟨?_, ?_⟩
      · rw [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, (hdL_su2 β).1, hL_su2.1, neg_mul_neg, neg_mul_neg]
        abel
      · rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    refine ⟨?_, ?_⟩
    · rw [show M = matCoordDeriv α (dL β) x + ⁅dL β x, Lα⁆ from rfl, Matrix.conjTranspose_add,
        hd_su2.1, hbr_su2.1]
      abel
    · rw [show M = matCoordDeriv α (dL β) x + ⁅dL β x, Lα⁆ from rfl, Matrix.trace_add,
        hd_su2.2, hbr_su2.2, add_zero]
  have h2_eq : ParametricSurface.paramSecondDeriv (cp1RealSymTafel Φ lam) x α β =
      su2AdIso (Φ x lam) (su2ToVec M) := by
    rw [ParametricSurface.paramSecondDeriv_def]
    have hfd_eq : fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) q β) x =
        fderiv ℝ (fun y ↦ su2ToVec ((Φmat y lam)⁻¹ * dL β y * Φmat y lam)) x :=
      Filter.EventuallyEq.fderiv_eq htan_β_ev
    rw [hfd_eq, ← ParametricSurface.paramTangent_def,
      paramTangent_su2ToVec (hconj_diff β) α]
    have hlin_pt := ((hlin α).self_of_nhds).self_of_nhds
    rw [matCoordDeriv_conj_inv_mul α hΦ_diff hdet (hdL_diff β) hlin_pt,
      had_su2 x M hM_su2.1 hM_su2.2]
  have hd_mc : (matCoordDeriv α (dL β) x * C).trace =
      (C * matCoordDeriv α (dL β) x).trace := Matrix.trace_mul_comm _ _
  have hm_deriv_c : (matCoordDeriv α (dL β) x * C).trace =
      match α, β with
      | 0, 0 => s2 * b * (C * C).trace
      | 0, 1 => s2 * a * (C * C).trace
      | 1, 0 => -(s2 * a) * (C * C).trace
      | 1, 1 => s2 * b * (C * C).trace := by
    have hdL0_mat : matCoordDeriv α (dL 0) x =
        (s2 * a) • matCoordDeriv α (projCurrent 0 φ) x +
          (s2 * b) • matCoordDeriv α (projCurrent 1 φ) x := by
      have hfn : dL 0 = fun y ↦ (s2 * a) • projCurrent 0 φ y + (s2 * b) • projCurrent 1 φ y := by
        funext y; change matDerivR (fun l ↦ cpnLaxReal0 l φ y) lam = _
        rw [matDerivR_cpnLaxReal0]; ext i j; simp [s2, a, b, smul_eq_mul]; ring
      rw [hfn, matCoordDeriv_add (matDifferentiableAt_const_smul _ hk0)
        (matDifferentiableAt_const_smul _ hk1) α,
        matCoordDeriv_const_smul _ hk0 α, matCoordDeriv_const_smul _ hk1 α]
    have hdL1_mat : matCoordDeriv α (dL 1) x =
        (s2 * a) • matCoordDeriv α (projCurrent 1 φ) x -
          (s2 * b) • matCoordDeriv α (projCurrent 0 φ) x := by
      have hfn : dL 1 = fun y ↦ (s2 * a) • projCurrent 1 φ y - (s2 * b) • projCurrent 0 φ y := by
        funext y; change matDerivR (fun l ↦ cpnLaxReal1 l φ y) lam = _
        rw [matDerivR_cpnLaxReal1]; ext i j; simp [s2, a, b, smul_eq_mul]; ring
      rw [hfn, matCoordDeriv_sub (matDifferentiableAt_const_smul _ hk1)
        (matDifferentiableAt_const_smul _ hk0) α,
        matCoordDeriv_const_smul _ hk1 α, matCoordDeriv_const_smul _ hk0 α]
    have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    have hβ : β = 0 ∨ β = 1 := by fin_cases β <;> simp
    rw [hd_mc]
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> dsimp only
    · rw [hdL0_mat, mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        hK_ent.1, hK_ent.2.2.1, mul_zero, zero_add]
    · rw [hdL1_mat, mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        hK_ent.1, hK_ent.2.2.1, mul_zero, sub_zero]
    · rw [hdL0_mat, mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        hK_ent.2.2.2, hK_ent.2.1, mul_zero, add_zero]
      ring
    · rw [hdL1_mat, mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        hK_ent.2.1, hK_ent.2.2.2, mul_zero, zero_sub]
      ring
  have hbr_mc : (⁅dL β x, Lα⁆ * C).trace =
      match α, β with
      | 0, 0 => ((4 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * (C * C).trace
      | 0, 1 => ((4 * lam / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * (C * C).trace
      | 1, 0 => ((-4 * lam / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * (C * C).trace
      | 1, 1 => ((4 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * (C * C).trace := by
    have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    have hβ : β = 0 ∨ β = 1 := by fin_cases β <;> simp
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> dsimp only
    · change (⁅dL 0 x, cpnLaxReal0 lam φ x⁆ * C).trace = _
      rw [hdL0_expr, hL0_expr, hbr_lin, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [s1, s2, a, b]
      push_cast; field_simp [hden_c]; ring
    · change (⁅dL 1 x, cpnLaxReal0 lam φ x⁆ * C).trace = _
      rw [hdL1_expr, hL0_expr, hbr_lin, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [s1, s2, a, b]
      push_cast; field_simp [hden_c]; ring
    · change (⁅dL 0 x, cpnLaxReal1 lam φ x⁆ * C).trace = _
      rw [hdL0_expr, hL1_expr, hbr_lin, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [s1, s2, a, b]
      push_cast; field_simp [hden_c]; ring
    · change (⁅dL 1 x, cpnLaxReal1 lam φ x⁆ * C).trace = _
      rw [hdL1_expr, hL1_expr, hbr_lin, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [s1, s2, a, b]
      push_cast; field_simp [hden_c]; ring
  have hmc_eq : (M * C).trace =
      if α = β then ((2 / (1 + lam ^ 2) : ℝ) : ℂ) * (C * C).trace else 0 := by
    rw [show M = matCoordDeriv α (dL β) x + ⁅dL β x, Lα⁆ from rfl, add_mul, Matrix.trace_add,
      hm_deriv_c, hbr_mc]
    have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    have hβ : β = 0 ∨ β = 1 := by fin_cases β <;> simp
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> dsimp only
    · simp only [↓reduceIte, s2, b]
      rw [← add_mul]; congr 1; push_cast; field_simp [hden_c]; ring
    · simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, s2, a]
      rw [← add_mul]
      convert zero_mul (C * C).trace using 1
      push_cast; field_simp [hden_c]; ring
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, s2, a]
      rw [← add_mul]
      convert zero_mul (C * C).trace using 1
      push_cast; field_simp [hden_c]; ring
    · simp only [↓reduceIte, s2, b]
      rw [← add_mul]; congr 1; push_cast; field_simp [hden_c]; ring
  rw [h2_eq, hnc_eq, (su2AdIso (Φ x lam)).inner_map_map, real_inner_smul_right]
  have htr_c : ((inner ℝ (su2ToVec M) (su2ToVec ⁅dL 0 x, dL 1 x⁆) : ℝ) : ℂ) =
      -((4 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) * (M * C).trace := by
    rw [← su2_inner_eq hM_su2.1 hM_su2.2 hcomm_su2.1 hcomm_su2.2, hcomm_dL,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  have htr_re : inner ℝ (su2ToVec M) (su2ToVec ⁅dL 0 x, dL 1 x⁆) =
      -(4 / (1 + lam ^ 2) ^ 2) * (M * C).trace.re := by
    have h := congrArg Complex.re htr_c
    rw [Complex.ofReal_re, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h
    exact h.trans (neg_mul _ _).symm
  rw [htr_re, hmc_eq]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  by_cases hab : α = β
  · simp only [hab, ↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    field_simp [hden_r, hsq2]
    ring
  · simp only [hab, ↓reduceIte, Complex.zero_re, mul_zero]

/-- Exact $\mathbb{CP}^1$ second fundamental form matrix on solutions of `cpnEOM`:
$II = \frac{4\sqrt{2}}{1+\lambda^2}\, \big||D_+\phi|^2 - |D_-\phi|^2\big|\, I_2$. -/
theorem cp1RealSymTafel_secondFundFormMat_eq {Φ : Spacetime2D → ℝ → TauCeti.SU2}
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D} (lam : ℝ)
    (hΦ : ∀ i j : Fin 2, ContDiffAt ℝ 2 (Function.uncurry fun y l ↦
      (Φ y l : Matrix (Fin 2) (Fin 2) ℂ) i j) (x, lam))
    (hlin : ∀ α : Fin 2, ∀ᶠ y in 𝓝 x, ∀ᶠ l in 𝓝 lam,
      matCoordDeriv α (fun z ↦ (Φ z l : Matrix (Fin 2) (Fin 2) ℂ)) y =
        (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) *
          (Φ y l : Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (heom : cpnEOM φ x) :
    ParametricSurface.secondFundFormMat (cp1RealSymTafel Φ lam) x =
      ((4 * Real.sqrt 2 / (1 + lam ^ 2)) *
        |‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2|) • 1 := by
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  set D : ℝ := ‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2
  have hden : 1 + lam ^ 2 ≠ 0 := by positivity
  have hnc_sq := (cp1RealSymTafel_normalCross_norm_sq lam hΦ hlin hφ hunit).1
  have hnc_norm : ‖ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x‖ =
      (8 / (1 + lam ^ 2) ^ 2) * |D| := by
    have hsq : ‖ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x‖ ^ 2 =
        ((8 / (1 + lam ^ 2) ^ 2) * |D|) ^ 2 := by
      rw [hnc_sq, mul_pow, sq_abs]
      simp only [D]
      field_simp [hden]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hC_tr : (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ *
      ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆).trace =
      -8 * ((D : ℂ) ^ 2) := by
    rw [projCurrent_commutator_01_eq_pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      cp1_trace_sq_commutator_projCurrentPM hφx hunit]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    calc (-2 * Complex.I) * (-2 * Complex.I *
          (2 * ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℂ) ^ 2)))
        = (8 * Complex.I ^ 2) *
            ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℂ) ^ 2) := by ring
      _ = -8 * ((D : ℂ) ^ 2) := by rw [hI2]; simp [D]
  have hC_re : (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ *
      ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆).trace.re = -8 * D ^ 2 := by
    rw [hC_tr, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hinner := cp1RealSymTafel_secondDeriv_inner_normalCross lam hΦ hlin hφ hunit heom
  ext α β
  rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.unitNormal_def,
    real_inner_smul_right, hinner α β, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : α = β
  · simp only [hab, ↓reduceIte, hnc_norm, hC_re]
    by_cases hD : D = 0
    · simp [hD]
    · have hD_abs : |D| ≠ 0 := abs_ne_zero.mpr hD
      have hden : 1 + lam ^ 2 ≠ 0 := by positivity
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsq2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hD2 : D ^ 2 = |D| ^ 2 := (sq_abs D).symm
      rw [hD2]
      field_simp [hD_abs, hden, hsq2]
      rw [hsq2_2]
      ring
  · simp [hab]

/-- **Main Theorem ($\mathbb{CP}^1$ Constant Real Gaussian Curvature):** At every $C^2$ solution of
`cpnEOM` with $|D_+\phi|^2 \neq |D_-\phi|^2$, the `ParametricSurface.gaussCurvature` of
`cp1RealSymTafel Φ lam` is identically $(1 + \lambda^2)^2 / 2$ (Section 2.3 / Eq. (2.83)). -/
theorem cp1RealSymTafel_gaussCurvature {Φ : Spacetime2D → ℝ → TauCeti.SU2}
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D} (lam : ℝ)
    (hΦ : ∀ i j : Fin 2, ContDiffAt ℝ 2 (Function.uncurry fun y l ↦
      (Φ y l : Matrix (Fin 2) (Fin 2) ℂ) i j) (x, lam))
    (hlin : ∀ α : Fin 2, ∀ᶠ y in 𝓝 x, ∀ᶠ l in 𝓝 lam,
      matCoordDeriv α (fun z ↦ (Φ z l : Matrix (Fin 2) (Fin 2) ℂ)) y =
        (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) *
          (Φ y l : Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (heom : cpnEOM φ x)
    (hne : ‖covDerivPlus φ x‖ ^ 2 ≠ ‖covDerivMinus φ x‖ ^ 2) :
    ParametricSurface.gaussCurvature (cp1RealSymTafel Φ lam) x = (1 + lam ^ 2) ^ 2 / 2 := by
  have hnorm_sq := cp1RealSymTafel_normalCross_norm_sq lam hΦ hlin hφ hunit
  have hpd : (ParametricSurface.firstFundForm (cp1RealSymTafel Φ lam) x).PosDef :=
    hnorm_sq.2.mpr hne
  have hnc : ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x ≠ 0 :=
    (ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero _ _).mp hpd
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc,
    ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, hnorm_sq.1,
    cp1RealSymTafel_secondFundFormMat_eq lam hΦ hlin hφ hunit heom,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hD : ‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 ≠ 0 := sub_ne_zero.mpr hne
  have hden : 1 + lam ^ 2 ≠ 0 := by positivity
  have hsq2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, div_pow, mul_pow, sq_abs]
  field_simp [hD, hden]
  rw [hsq2_2]
  ring

/-- On instantons ($D_-\phi = 0$ or $D_+\phi = 0$), the `firstFundForm` of `cp1RealSymTafel Φ lam`
is conformal: $I = \frac{4}{(1+\lambda^2)^2}\mathcal{L}\, I_2$. -/
theorem cp1RealSymTafel_firstFundForm_instanton {Φ : Spacetime2D → ℝ → TauCeti.SU2}
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D} (lam : ℝ)
    (hΦ : ∀ i j : Fin 2, ContDiffAt ℝ 2 (Function.uncurry fun y l ↦
      (Φ y l : Matrix (Fin 2) (Fin 2) ℂ) i j) (x, lam))
    (hlin : ∀ α : Fin 2, ∀ᶠ y in 𝓝 x, ∀ᶠ l in 𝓝 lam,
      matCoordDeriv α (fun z ↦ (Φ z l : Matrix (Fin 2) (Fin 2) ℂ)) y =
        (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) *
          (Φ y l : Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (hchiral : covDerivMinus φ x = 0 ∨ covDerivPlus φ x = 0) :
    ParametricSurface.firstFundForm (cp1RealSymTafel Φ lam) x =
      ((4 / (1 + lam ^ 2) ^ 2) * cpnLagrangian φ x) • 1 := by
  have htan := cp1RealSymTafel_tangent_eventually lam hΦ hlin hφ hunit
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  let dL : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun α ↦
    matDerivR (fun l ↦ if α = 0 then cpnLaxReal0 l φ x else cpnLaxReal1 l φ x) lam
  have hdL_su2 : ∀ α : Fin 2, (dL α)ᴴ = -dL α ∧ (dL α).trace = 0 := fun α ↦
    matDerivR_cpnLaxReal_mem_su2 lam α hφx hunit
  have hKp2 : (projCurrentPlus φ x * projCurrentPlus φ x).trace = 0 := by
    have hT := cpnStressTensorPP_eq_neg_trace hφx hunit
    rw [cpnStressTensorPP_eq_inner] at hT
    have h0 : 2 * inner ℂ (covDerivMinus φ x) (covDerivPlus φ x) = 0 := by
      rcases hchiral with h | h <;> simp [h]
    rw [h0] at hT
    exact neg_eq_zero.mp hT.symm
  have hKm2 : (projCurrentMinus φ x * projCurrentMinus φ x).trace = 0 := by
    have hT := cpnStressTensorMM_eq_neg_trace hφx hunit
    rw [cpnStressTensorMM_eq_inner] at hT
    have h0 : 2 * inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) = 0 := by
      rcases hchiral with h | h <;> simp [h]
    rw [h0] at hT
    exact neg_eq_zero.mp hT.symm
  have hKpm : (projCurrentPlus φ x * projCurrentMinus φ x).trace =
      -((1 / 2 : ℂ) * (cpnLagrangian φ x : ℂ)) := by
    have hL := cpnLagrangian_eq_neg_two_trace_projCurrentPM hφx hunit
    linear_combination hL / 2
  have hKmp : (projCurrentMinus φ x * projCurrentPlus φ x).trace =
      -((1 / 2 : ℂ) * (cpnLagrangian φ x : ℂ)) := by
    rw [Matrix.trace_mul_comm, hKpm]
  have hK0_eq : projCurrent 0 φ x = projCurrentPlus φ x + projCurrentMinus φ x := by
    rw [projCurrentPlus_def, projCurrentMinus_def]
    ext i j; simp [smul_eq_mul]; ring
  have hK1_eq : projCurrent 1 φ x = Complex.I • (projCurrentPlus φ x - projCurrentMinus φ x) := by
    rw [projCurrentPlus_def, projCurrentMinus_def]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hK00 : (projCurrent 0 φ x * projCurrent 0 φ x).trace = -(cpnLagrangian φ x : ℂ) := by
    rw [hK0_eq, add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      hKp2, hKm2, hKpm, hKmp]
    ring
  have hK11 : (projCurrent 1 φ x * projCurrent 1 φ x).trace = -(cpnLagrangian φ x : ℂ) := by
    rw [hK1_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, hKp2, hKm2, hKpm, hKmp]
    ring_nf; rw [Complex.I_sq]; ring
  have hK01 : (projCurrent 0 φ x * projCurrent 1 φ x).trace = 0 := by
    rw [hK0_eq, hK1_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, add_mul, mul_sub, mul_sub,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hKp2, hKm2, hKpm, hKmp]
    ring
  have hK10 : (projCurrent 1 φ x * projCurrent 0 φ x).trace = 0 := by
    rw [Matrix.trace_mul_comm, hK01]
  have hden : 1 + lam ^ 2 ≠ 0 := by positivity
  have hden_c : (1 + (lam : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden
  ext α β
  have hta : ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) x α =
      su2AdIso (Φ x lam) (su2ToVec (dL α)) := (htan α).self_of_nhds
  have htb : ParametricSurface.paramTangent (cp1RealSymTafel Φ lam) x β =
      su2AdIso (Φ x lam) (su2ToVec (dL β)) := (htan β).self_of_nhds
  rw [ParametricSurface.firstFundForm_apply, hta, htb, (su2AdIso (Φ x lam)).inner_map_map,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hin_c : ((inner ℝ (su2ToVec (dL α)) (su2ToVec (dL β)) : ℝ) : ℂ) =
      -(dL α * dL β).trace :=
    (su2_inner_eq (hdL_su2 α).1 (hdL_su2 α).2 (hdL_su2 β).1 (hdL_su2 β).2).symm
  have hdL0_val : dL 0 = ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) •
      (((-2 * lam : ℝ) : ℂ) • projCurrent 0 φ x +
        ((lam ^ 2 - 1 : ℝ) : ℂ) • projCurrent 1 φ x) := matDerivR_cpnLaxReal0 lam φ x
  have hdL1_val : dL 1 = ((2 / (1 + lam ^ 2) ^ 2 : ℝ) : ℂ) •
      (((-2 * lam : ℝ) : ℂ) • projCurrent 1 φ x -
        ((lam ^ 2 - 1 : ℝ) : ℂ) • projCurrent 0 φ x) := matDerivR_cpnLaxReal1 lam φ x
  have htr_val : -(dL α * dL β).trace =
      if α = β then (((4 / (1 + lam ^ 2) ^ 2) * cpnLagrangian φ x : ℝ) : ℂ) else 0 := by
    have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    have hβ : β = 0 ∨ β = 1 := by fin_cases β <;> simp
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · rw [hdL0_val]
      simp only [↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, add_mul,
        mul_add, Matrix.trace_add, smul_eq_mul, hK00, hK11, hK01, hK10]
      push_cast; field_simp [hden_c]; ring
    · rw [hdL0_val, hdL1_val]
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, add_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul,
        hK00, hK11, hK01, hK10]
      push_cast; ring
    · rw [hdL0_val, hdL1_val]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, sub_mul, mul_add, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul,
        hK00, hK11, hK01, hK10]
      push_cast; ring
    · rw [hdL1_val]
      simp only [↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, sub_mul,
        mul_sub, Matrix.trace_sub, smul_eq_mul, hK00, hK11, hK01, hK10]
      push_cast; field_simp [hden_c]; ring
  have hre : inner ℝ (su2ToVec (dL α)) (su2ToVec (dL β)) =
      if α = β then (4 / (1 + lam ^ 2) ^ 2) * cpnLagrangian φ x else 0 := by
    have h := congrArg Complex.re (hin_c.trans htr_val)
    rw [Complex.ofReal_re, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re] at h
    exact h
  rw [hre]
  by_cases hab : α = β <;> simp [hab]

/-- **Main Theorem ($\mathbb{CP}^1$ Constant Real Mean Curvature on Instantons):** At any $C^2$
instanton ($D_-\phi = 0$ or $D_+\phi = 0$) solving `cpnEOM` with $|D_+\phi|^2 \neq |D_-\phi|^2$,
the `ParametricSurface.meanCurvature` of `cp1RealSymTafel Φ lam` is the constant
$(1 + \lambda^2) / \sqrt{2}$ (Section 2.3 / Eq. (2.84)). -/
theorem cp1RealSymTafel_meanCurvature_instanton {Φ : Spacetime2D → ℝ → TauCeti.SU2}
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D} (lam : ℝ)
    (hΦ : ∀ i j : Fin 2, ContDiffAt ℝ 2 (Function.uncurry fun y l ↦
      (Φ y l : Matrix (Fin 2) (Fin 2) ℂ) i j) (x, lam))
    (hlin : ∀ α : Fin 2, ∀ᶠ y in 𝓝 x, ∀ᶠ l in 𝓝 lam,
      matCoordDeriv α (fun z ↦ (Φ z l : Matrix (Fin 2) (Fin 2) ℂ)) y =
        (if α = 0 then cpnLaxReal0 l φ y else cpnLaxReal1 l φ y) *
          (Φ y l : Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (heom : cpnEOM φ x)
    (hchiral : covDerivMinus φ x = 0 ∨ covDerivPlus φ x = 0)
    (hne : ‖covDerivPlus φ x‖ ^ 2 ≠ ‖covDerivMinus φ x‖ ^ 2) :
    ParametricSurface.meanCurvature (cp1RealSymTafel Φ lam) x = (1 + lam ^ 2) / Real.sqrt 2 := by
  have hnorm_sq := cp1RealSymTafel_normalCross_norm_sq lam hΦ hlin hφ hunit
  have hpd : (ParametricSurface.firstFundForm (cp1RealSymTafel Φ lam) x).PosDef :=
    hnorm_sq.2.mpr hne
  have hnc : ParametricSurface.normalCross (cp1RealSymTafel Φ lam) x ≠ 0 :=
    (ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero _ _).mp hpd
  have hI := cp1RealSymTafel_firstFundForm_instanton lam hΦ hlin hφ hunit hchiral
  have hII := cp1RealSymTafel_secondFundFormMat_eq lam hΦ hlin hφ hunit heom
  have hL_eq : cpnLagrangian φ x = 2 * |‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2| := by
    rw [cpnLagrangian_eq_covDerivPlus_add_covDerivMinus]
    rcases hchiral with h | h
    · simp [h, abs_of_nonneg (sq_nonneg (‖covDerivPlus φ x‖))]
    · simp [h, abs_of_nonneg (sq_nonneg (‖covDerivMinus φ x‖))]
  have hden : 1 + lam ^ 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [ParametricSurface.meanCurvature_eq_div hnc, hI, hII, hL_eq]
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
    smul_eq_mul, mul_one, mul_zero, sub_zero]
  have hD_abs : |‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  field_simp [hD_abs, hden, hsq2]
  rw [hsq2_2]
  ring

end RealParametricSurface

end

end Papers.arxiv_2509_05081
