module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08813.LatticeSU3

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# $\mathrm{SU}(3)$ Force-Gradient Commutators and Integrators

Under standard Lean axioms, this module formalizes the iterated Lie-bracket commutator
$[\hat{\mathcal{S}}, [\hat{\mathcal{T}}, \hat{\mathcal{S}}]]$, the exact force-gradient term,
and the multi-stage exact $\mathrm{SU}(3)$ force-gradient integrator of Appendix A
(`Appendix.tex`, lines 64–87, Eq. `\label{eq:fg_update_SU3}`) of
Schäfers, Finkenrath, Günther, and Knechtli (`arXiv:2506.08813v2`), building on
`Papers.arxiv_2506_08813.LatticeSU3`. Hessian-free $\mathrm{SU}(3)$ integrators, their
$\mathcal{O}(h^5)$ equivalence, and the Appendix A sign erratum are formalized in
`Papers.arxiv_2506_08813.LatticeSU3HessianFree`.

## Main declarations

- `Papers.arxiv_2506_08813.contDiff_lieDerivLink`.
- `Papers.arxiv_2506_08813.Su3CoordPhase`, `Papers.arxiv_2506_08813.partialMomCoord`,
  `Papers.arxiv_2506_08813.su3KineticOp`, `Papers.arxiv_2506_08813.su3ActionOp`,
  `Papers.arxiv_2506_08813.su3CommutatorTS_apply`,
  `Papers.arxiv_2506_08813.su3ForceGradientOp_apply`.
- `Papers.arxiv_2506_08813.su3ForceGradientTerm`,
  `Papers.arxiv_2506_08813.su3ForceGradientStep`,
  `Papers.arxiv_2506_08813.su3ForceGradientIntegrator`,
  `Papers.arxiv_2506_08813.su3ForceGradientIntegrator_eq_su3SplittingMethod`,
  `Papers.arxiv_2506_08813.su3ForceGradientIntegrator_neg_cancel_of_isSelfAdjoint`,
  `Papers.arxiv_2506_08813.su3ForceGradientIntegrator_cancel_neg_of_isSelfAdjoint`.

## Source correspondence

- `Appendix.tex` (`arXiv:2506.08813v2`, Appendix A, lines 64–87):
  - Lines 64–67 (Force-gradient commutator): `contDiff_lieDerivLink`, `su3KineticOp`,
    `su3ActionOp`, `su3CommutatorTS_apply`, `su3ForceGradientOp_apply`, `su3ForceGradientTerm`.
  - Lines 69–87 (Eq. `\label{eq:fg_update_SU3}` and force-gradient integrators):
    `su3ForceGradientStep`, `su3ForceGradientIntegrator`,
    `su3ForceGradientIntegrator_eq_su3SplittingMethod`,
    `su3ForceGradientIntegrator_neg_cancel_of_isSelfAdjoint`,
    `su3ForceGradientIntegrator_cancel_neg_of_isSelfAdjoint`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_08813

open Matrix NumericalAnalysis Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-! ### 1. Iterated Commutator $[\hat{\mathcal{S}}, [\hat{\mathcal{T}}, \hat{\mathcal{S}}]]$ and
Exact $\mathrm{SU}(3)$ Force-Gradient Integrators -/

/-- Ambient coordinate phase space
$\mathrm{AmbientLinks}\,\Lambda \times (\Lambda \to \mathrm{Fin}\,8 \to \mathbb{R})$ for smooth
link-momentum observables. -/
abbrev Su3CoordPhase (Λ : Type*) : Type _ := AmbientLinks Λ × (Λ → Fin 8 → ℝ)

/-- Partial derivative $\frac{\partial F}{\partial p_{x,i}}(U, p)$ with respect to the $(x, i)$-th
momentum coordinate. -/
def partialMomCoord {Λ : Type*} [DecidableEq Λ]
    (F : Su3CoordPhase Λ → ℝ) (z : Su3CoordPhase Λ) (x : Λ) (i : Fin 8) : ℝ :=
  fderiv ℝ (fun p : Λ → Fin 8 → ℝ ↦ F (z.1, p)) z.2 (Function.update 0 x (Pi.single i 1))
lemma partialMomCoord_def {Λ : Type*} [DecidableEq Λ]
    (F : Su3CoordPhase Λ → ℝ) (z : Su3CoordPhase Λ) (x : Λ) (i : Fin 8) :
    partialMomCoord F z x i = fderiv ℝ (fun p : Λ → Fin 8 → ℝ ↦ F (z.1, p)) z.2
      (Function.update 0 x (Pi.single i 1)) := by rfl

/-- Kinetic Lie-derivative differential operator
$\hat{\mathcal{T}}(F)(U, p) = \sum_{x,j} p_{x,j}\,\boldsymbol{e}_{x,j}(F(\cdot, p))(U)$. -/
def su3KineticOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (F : Su3CoordPhase Λ → ℝ) (z : Su3CoordPhase Λ) : ℝ :=
  ∑ x : Λ, ∑ j : Fin 8, z.2 x j * lieDerivLink B (fun U ↦ F (U, z.2)) z.1 x j
lemma su3KineticOp_def {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (F : Su3CoordPhase Λ → ℝ) : su3KineticOp B F = fun z ↦
      ∑ x : Λ, ∑ j : Fin 8, z.2 x j * lieDerivLink B (fun U ↦ F (U, z.2)) z.1 x j := by rfl
@[simp, grind =] lemma su3KineticOp_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (F : Su3CoordPhase Λ → ℝ) (z : Su3CoordPhase Λ) :
    su3KineticOp B F z =
      ∑ x : Λ, ∑ j : Fin 8, z.2 x j * lieDerivLink B (fun U ↦ F (U, z.2)) z.1 x j := by rfl

/-- Action momentum-derivative differential operator $\hat{\mathcal{S}}(F)(U, p) =
-\sum_{x,i} \boldsymbol{e}_{x,i}(\mathcal{S})(U)\,\frac{\partial F}{\partial p_{x,i}}(U, p)$. -/
def su3ActionOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (F : Su3CoordPhase Λ → ℝ) (z : Su3CoordPhase Λ) : ℝ :=
  -∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S z.1 x i * partialMomCoord F z x i
lemma su3ActionOp_def {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (F : Su3CoordPhase Λ → ℝ) : su3ActionOp B S F = fun z ↦
      -∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S z.1 x i * partialMomCoord F z x i := by rfl
@[simp, grind =] lemma su3ActionOp_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ)
    (F : Su3CoordPhase Λ → ℝ) (z : Su3CoordPhase Λ) :
    su3ActionOp B S F z =
      -∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S z.1 x i * partialMomCoord F z x i := by rfl

private def lieDirCLM {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (x : Λ) (i : Fin 8) : AmbientLinks Λ →L[ℝ] AmbientLinks Λ :=
  (ContinuousLinearMap.single ℝ (fun _ : Λ ↦ Matrix (Fin 3) (Fin 3) ℂ) x).comp
    ((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin 3) (Fin 3) ℂ)
      (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ)) (1 : Matrix (Fin 3) (Fin 3) ℂ)).comp
      (ContinuousLinearMap.proj x))

private lemma lieDirCLM_apply {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (x : Λ) (i : Fin 8) (U : AmbientLinks Λ) :
    lieDirCLM B x i U =
      Function.update (0 : AmbientLinks Λ) x (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x) := by
  ext y : 1; by_cases hy : y = x <;> [ (subst hy; simp [lieDirCLM]); simp [lieDirCLM, hy] ]

/-- If $f : \mathrm{AmbientLinks}\,\Lambda \to \mathbb{R}$ is $C^{n+1}$, then its left-invariant
Lie derivative $U \mapsto \boldsymbol{e}_{x,i}(f)(U)$ is $C^n$. -/
theorem contDiff_lieDerivLink {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {n : ℕ} {f : AmbientLinks Λ → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (x : Λ) (i : Fin 8) :
    ContDiff ℝ n (fun U ↦ lieDerivLink B f U x i) := by
  rw [show (fun U ↦ lieDerivLink B f U x i) = fun U ↦ fderiv ℝ f U (lieDirCLM B x i U) from
    funext fun U ↦ by rw [lieDerivLink_def, lieDirCLM_apply]]
  exact (hf.fderiv_right (by norm_cast)).clm_apply (lieDirCLM B x i).contDiff

private def phaseLieDirCLM {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (x : Λ) (i : Fin 8) : Su3CoordPhase Λ →L[ℝ] Su3CoordPhase Λ :=
  (ContinuousLinearMap.inl ℝ (AmbientLinks Λ) (Λ → Fin 8 → ℝ)).comp
    ((lieDirCLM B x i).comp (ContinuousLinearMap.fst ℝ (AmbientLinks Λ) (Λ → Fin 8 → ℝ)))

private def phaseMomVec {Λ : Type*} [DecidableEq Λ] (x : Λ) (i : Fin 8) : Su3CoordPhase Λ :=
  (0, Function.update 0 x (Pi.single i 1))

private def momCoordPhaseCLM {Λ : Type*} (x : Λ) (i : Fin 8) : Su3CoordPhase Λ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ ↦ Fin 8 → ℝ) x)).comp
    (ContinuousLinearMap.snd ℝ (AmbientLinks Λ) (Λ → Fin 8 → ℝ))

private lemma lieDerivLink_fst_eq_fderiv {Λ : Type*} [Finite Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {F : Su3CoordPhase Λ → ℝ} {z : Su3CoordPhase Λ}
    (hF : DifferentiableAt ℝ F z) (x : Λ) (i : Fin 8) :
    lieDerivLink B (fun U ↦ F (U, z.2)) z.1 x i = fderiv ℝ F z (phaseLieDirCLM B x i z) := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  have hc := hF.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  rw [lieDerivLink_def, ← lieDirCLM_apply]
  change fderiv ℝ (F ∘ fun U ↦ (U, z.2)) z.1 (lieDirCLM B x i z.1) = _
  rw [hc.fderiv]; rfl

private lemma partialMomCoord_eq_fderiv {Λ : Type*} [Finite Λ] [DecidableEq Λ]
    {F : Su3CoordPhase Λ → ℝ} {z : Su3CoordPhase Λ}
    (hF : DifferentiableAt ℝ F z) (x : Λ) (i : Fin 8) :
    partialMomCoord F z x i = fderiv ℝ F z (phaseMomVec x i) := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  have hc := hF.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  rw [partialMomCoord_def]
  change fderiv ℝ (F ∘ fun p ↦ (z.1, p)) z.2 (Function.update 0 x (Pi.single i 1)) = _
  rw [hc.fderiv]; rfl

private def dirDerivOp {Λ : Type*}
    (X : Su3CoordPhase Λ → Su3CoordPhase Λ) (F : Su3CoordPhase Λ → ℝ) (z : Su3CoordPhase Λ) : ℝ :=
  fderiv ℝ F z (X z)

private lemma contDiff_dirDerivOp {Λ : Type*} [Fintype Λ] {n : ℕ}
    {X : Su3CoordPhase Λ → Su3CoordPhase Λ} (hX : ContDiff ℝ n X)
    {F : Su3CoordPhase Λ → ℝ} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (dirDerivOp X F) :=
  (hF.fderiv_right (by norm_cast)).clm_apply hX

private lemma dirDerivOp_comm {Λ : Type*} [Fintype Λ]
    {X Y : Su3CoordPhase Λ → Su3CoordPhase Λ} (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    {F : Su3CoordPhase Λ → ℝ} (hF : ContDiff ℝ 2 F) (z : Su3CoordPhase Λ) :
    dirDerivOp X (dirDerivOp Y F) z - dirDerivOp Y (dirDerivOp X F) z =
      fderiv ℝ F z (fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)) := by
  have hd2F : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero z
  have hdX := hX.differentiable one_ne_zero z
  have hdY := hY.differentiable one_ne_zero z
  have hXY := (hd2F.hasFDerivAt.clm_apply hdY.hasFDerivAt).fderiv
  have hYX := (hd2F.hasFDerivAt.clm_apply hdX.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ fderiv ℝ F y (Y y)) z (X z) -
    fderiv ℝ (fun y ↦ fderiv ℝ F y (X y)) z (Y z) = _
  rw [hXY, hYX]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sub]
  linarith [(hF.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) (X z) (Y z)]

private def kineticVF {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (z : Su3CoordPhase Λ) : Su3CoordPhase Λ :=
  ∑ x : Λ, ∑ j : Fin 8, momCoordPhaseCLM x j z • phaseLieDirCLM B x j z

private def actionVF {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (z : Su3CoordPhase Λ) : Su3CoordPhase Λ :=
  -∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S z.1 x i • phaseMomVec x i

private def bracketVF {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (z : Su3CoordPhase Λ) : Su3CoordPhase Λ :=
  (∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S z.1 x i • phaseLieDirCLM B x i z) -
    ∑ x : Λ, ∑ i : Fin 8, (∑ y : Λ, ∑ j : Fin 8,
      momCoordPhaseCLM y j z * lieDerivLink B (fun V ↦ lieDerivLink B S V x i) z.1 y j) •
        phaseMomVec x i

private lemma su3KineticOp_eq_dirDerivOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {F : Su3CoordPhase Λ → ℝ} (hF : Differentiable ℝ F) :
    su3KineticOp B F = dirDerivOp (kineticVF B) F := by
  ext z; simp only [su3KineticOp_apply, dirDerivOp, kineticVF, map_sum, map_smul, smul_eq_mul,
    lieDerivLink_fst_eq_fderiv B (hF z), momCoordPhaseCLM]; rfl

private lemma su3ActionOp_eq_dirDerivOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) {F : Su3CoordPhase Λ → ℝ}
    (hF : Differentiable ℝ F) : su3ActionOp B S F = dirDerivOp (actionVF B S) F := by
  ext z; simp only [su3ActionOp_apply, dirDerivOp, actionVF, map_neg, map_sum, map_smul,
    smul_eq_mul, partialMomCoord_eq_fderiv (hF z)]

private lemma contDiff_kineticVF {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (n : ℕ) : ContDiff ℝ n (kineticVF B (Λ := Λ)) :=
  ContDiff.sum fun x _ ↦ ContDiff.sum fun j _ ↦
    (momCoordPhaseCLM x j).contDiff.smul (phaseLieDirCLM B x j).contDiff

private lemma contDiff_actionVF {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {n : ℕ} {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ (n + 1) S) :
    ContDiff ℝ n (actionVF B S) :=
  ContDiff.neg (ContDiff.sum fun x _ ↦ ContDiff.sum fun i _ ↦
    ((contDiff_lieDerivLink B hS x i).comp contDiff_fst).smul contDiff_const)

private lemma contDiff_bracketVF {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S) :
    ContDiff ℝ 1 (bracketVF B S) := by
  refine (ContDiff.sum fun x _ ↦ ContDiff.sum fun i _ ↦
    ((contDiff_lieDerivLink B (n := 1) (hS.of_le (by decide)) x i).comp contDiff_fst).smul
      (phaseLieDirCLM B x i).contDiff).sub
    (ContDiff.sum fun x _ ↦ ContDiff.sum fun i _ ↦ (ContDiff.sum fun y _ ↦
      ContDiff.sum fun j _ ↦ (momCoordPhaseCLM y j).contDiff.mul
        ((contDiff_lieDerivLink B (n := 1) (contDiff_lieDerivLink B (n := 2) hS x i) y j).comp
          contDiff_fst)).smul contDiff_const)

private lemma momCoordPhaseCLM_actionVF {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (z : Su3CoordPhase Λ) (y : Λ) (j : Fin 8) :
    momCoordPhaseCLM y j (actionVF B S z) = -lieDerivLink B S z.1 y j := by
  simp only [actionVF, map_neg, map_sum, map_smul, smul_eq_mul, momCoordPhaseCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, phaseMomVec]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single j] <;>
      [simp; (intro i _ hij; simp [hij]); (intro hj; exact absurd (Finset.mem_univ j) hj)]
  · intro x _ hxy; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Function.update_of_ne (Ne.symm hxy)]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma fderiv_actionVF_apply_sum {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 2 S)
    (z v : Su3CoordPhase Λ) (c : Λ → Fin 8 → ℝ)
    (hv : v.1 = ∑ y : Λ, ∑ j : Fin 8, c y j • lieDirCLM B y j z.1) :
    fderiv ℝ (actionVF B S) z v =
      -∑ x : Λ, ∑ i : Fin 8, (∑ y : Λ, ∑ j : Fin 8,
        c y j * lieDerivLink B (fun V ↦ lieDerivLink B S V x i) z.1 y j) • phaseMomVec x i := by
  have hterm : ∀ x i, HasFDerivAt (fun w : Su3CoordPhase Λ ↦
      lieDerivLink B S w.1 x i • phaseMomVec x i)
      (((fderiv ℝ (fun V ↦ lieDerivLink B S V x i) z.1).comp
        (ContinuousLinearMap.fst ℝ _ _)).smulRight (phaseMomVec x i)) z := fun x i ↦
    (((contDiff_lieDerivLink B (n := 1) hS x i).differentiable one_ne_zero z.1).hasFDerivAt.comp z
      hasFDerivAt_fst).smul_const (phaseMomVec x i)
  have hall : HasFDerivAt (actionVF B S) _ z :=
    (HasFDerivAt.fun_sum fun x _ ↦ HasFDerivAt.fun_sum fun i _ ↦ hterm x i).fun_neg
  rw [hall.fderiv]
  simp only [neg_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hv, map_sum, map_smul,
    smul_eq_mul, lieDerivLink_def, ← lieDirCLM_apply]

private lemma lieBracket_kineticVF_actionVF {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 2 S)
    (z : Su3CoordPhase Λ) :
    fderiv ℝ (actionVF B S) z (kineticVF B z) - fderiv ℝ (kineticVF B) z (actionVF B S z) =
      bracketVF B S z := by
  have hS_kin := fderiv_actionVF_apply_sum B hS z (kineticVF B z) (fun y j ↦ momCoordPhaseCLM y j z)
    (by simp [kineticVF, phaseLieDirCLM, Prod.fst_sum])
  have hK_term : ∀ x j, HasFDerivAt
      (fun w : Su3CoordPhase Λ ↦ momCoordPhaseCLM x j w • phaseLieDirCLM B x j w)
      (momCoordPhaseCLM x j z • phaseLieDirCLM B x j +
        (momCoordPhaseCLM x j).smulRight (phaseLieDirCLM B x j z)) z :=
    fun x j ↦ (momCoordPhaseCLM x j).hasFDerivAt.fun_smul (phaseLieDirCLM B x j).hasFDerivAt
  have hK_act : HasFDerivAt (kineticVF B) _ z :=
    HasFDerivAt.fun_sum fun x _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hK_term x j
  have h1 : fderiv ℝ (kineticVF B) z (actionVF B S z) =
      -∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S z.1 x i • phaseLieDirCLM B x i z := by
    rw [hK_act.fderiv]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hfst0 : ∀ x j, phaseLieDirCLM B x j (actionVF B S z) = 0 := fun x j ↦ by
      simp [actionVF, phaseLieDirCLM, phaseMomVec, Prod.fst_sum]
    simp_rw [hfst0, smul_zero, zero_add, momCoordPhaseCLM_actionVF, neg_smul,
      Finset.sum_neg_distrib]
  rw [hS_kin, h1, sub_neg_eq_add, add_comm]; rfl

/-- First-order commutator $[\hat{\mathcal{T}}, \hat{\mathcal{S}}](F)$ of the $\mathrm{SU}(3)$
kinetic and action differential operators on $C^2$ observables. -/
theorem su3CommutatorTS_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 2 S)
    {F : Su3CoordPhase Λ → ℝ} (hF : ContDiff ℝ 2 F) (z : Su3CoordPhase Λ) :
    (su3KineticOp B (su3ActionOp B S F) - su3ActionOp B S (su3KineticOp B F)) z =
      (∑ x : Λ, ∑ i : Fin 8,
        lieDerivLink B S z.1 x i * lieDerivLink B (fun U ↦ F (U, z.2)) z.1 x i) -
      ∑ x : Λ, ∑ i : Fin 8,
        (∑ y : Λ, ∑ j : Fin 8, z.2 y j * lieDerivLink B (fun V ↦ lieDerivLink B S V x i) z.1 y j) *
          partialMomCoord F z x i := by
  have hdF : Differentiable ℝ F := (hF.of_le one_le_two).differentiable one_ne_zero
  have hdKF : Differentiable ℝ (dirDerivOp (kineticVF B) F) :=
    (contDiff_dirDerivOp (contDiff_kineticVF B 1) hF).differentiable one_ne_zero
  have hdSF : Differentiable ℝ (dirDerivOp (actionVF B S) F) :=
    (contDiff_dirDerivOp (contDiff_actionVF B hS) hF).differentiable one_ne_zero
  rw [su3ActionOp_eq_dirDerivOp B S hdF, su3KineticOp_eq_dirDerivOp B hdF,
    su3KineticOp_eq_dirDerivOp B hdSF, su3ActionOp_eq_dirDerivOp B S hdKF]
  change dirDerivOp (kineticVF B) (dirDerivOp (actionVF B S) F) z -
    dirDerivOp (actionVF B S) (dirDerivOp (kineticVF B) F) z = _
  rw [dirDerivOp_comm (contDiff_kineticVF B 1) (contDiff_actionVF B hS) hF z,
    lieBracket_kineticVF_actionVF B hS z]
  simp only [bracketVF, map_sub, map_sum, map_smul, smul_eq_mul,
    lieDerivLink_fst_eq_fderiv B (hdF z), partialMomCoord_eq_fderiv (hdF z), momCoordPhaseCLM]
  rfl

/-- Exact non-abelian force-gradient iterated commutator identity
$[\hat{\mathcal{S}}, [\hat{\mathcal{T}}, \hat{\mathcal{S}}]](F)(U, p) =
2\sum_{x,i} \big(\sum_{y,j} \boldsymbol{e}_{y,j}(\mathcal{S})(U)\,
\boldsymbol{e}_{y,j}(\boldsymbol{e}_{x,i}(\mathcal{S}))(U)\big)\,
\frac{\partial F}{\partial p_{x,i}}(U, p)$ for $C^3$ action $\mathcal{S}$ and $C^3$ observable
$F$. -/
theorem su3ForceGradientOp_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    {F : Su3CoordPhase Λ → ℝ} (hF : ContDiff ℝ 3 F) :
    su3ActionOp B S (su3KineticOp B (su3ActionOp B S F) - su3ActionOp B S (su3KineticOp B F)) -
      (su3KineticOp B (su3ActionOp B S (su3ActionOp B S F)) -
        su3ActionOp B S (su3KineticOp B (su3ActionOp B S F))) =
      fun z ↦ 2 * ∑ x : Λ, ∑ i : Fin 8,
        (∑ y : Λ, ∑ j : Fin 8, lieDerivLink B S z.1 y j *
          lieDerivLink B (fun V ↦ lieDerivLink B S V x i) z.1 y j) *
          partialMomCoord F z x i := by
  have hS2 : ContDiff ℝ 2 S := hS.of_le (by decide)
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by decide)
  have hdF : Differentiable ℝ F := (hF2.of_le one_le_two).differentiable one_ne_zero
  have hSF2 : ContDiff ℝ 2 (su3ActionOp B S F) := by
    rw [su3ActionOp_eq_dirDerivOp B S hdF]
    exact contDiff_dirDerivOp (contDiff_actionVF B (n := 2) hS) hF
  have hcomm_eq : ∀ {G : Su3CoordPhase Λ → ℝ}, ContDiff ℝ 2 G →
      su3KineticOp B (su3ActionOp B S G) - su3ActionOp B S (su3KineticOp B G) =
        dirDerivOp (bracketVF B S) G := fun {G} hG ↦ by
    have hdG : Differentiable ℝ G := (hG.of_le one_le_two).differentiable one_ne_zero
    ext z; rw [su3CommutatorTS_apply B hS2 hG z]
    simp only [dirDerivOp, bracketVF, map_sub, map_sum, map_smul, smul_eq_mul,
      lieDerivLink_fst_eq_fderiv B (hdG z), partialMomCoord_eq_fderiv (hdG z), momCoordPhaseCLM]
    rfl
  rw [hcomm_eq hF2, hcomm_eq hSF2, su3ActionOp_eq_dirDerivOp B S hdF,
    su3ActionOp_eq_dirDerivOp B S
      ((contDiff_dirDerivOp (contDiff_bracketVF B hS) hF2).differentiable one_ne_zero)]
  ext z; simp only [Pi.sub_apply]
  rw [dirDerivOp_comm (contDiff_actionVF B (n := 1) hS2) (contDiff_bracketVF B hS) hF2 z]
  have hS_br := fderiv_actionVF_apply_sum B hS2 z (bracketVF B S z)
    (fun y j ↦ lieDerivLink B S z.1 y j)
    (by simp [bracketVF, phaseLieDirCLM, phaseMomVec, Prod.fst_sum])
  have hbr_S : fderiv ℝ (bracketVF B S) z (actionVF B S z) =
      ∑ x : Λ, ∑ i : Fin 8, (∑ y : Λ, ∑ j : Fin 8,
        lieDerivLink B S z.1 y j * lieDerivLink B (fun V ↦ lieDerivLink B S V x i) z.1 y j) •
          phaseMomVec x i := by
    have h1_diff : DifferentiableAt ℝ (fun U : AmbientLinks Λ ↦
        ∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S U x i •
          phaseLieDirCLM B x i (U, (0 : Λ → Fin 8 → ℝ))) z.1 :=
      DifferentiableAt.fun_sum fun x _ ↦ DifferentiableAt.fun_sum fun i _ ↦
        ((contDiff_lieDerivLink B (n := 1) hS2 x i).differentiable one_ne_zero z.1).smul
          ((phaseLieDirCLM B x i).differentiableAt.comp z.1
            (differentiableAt_id.prodMk (differentiableAt_const 0)))
    have h1 : HasFDerivAt (fun w : Su3CoordPhase Λ ↦
        ∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S w.1 x i • phaseLieDirCLM B x i w)
        ((fderiv ℝ (fun U ↦ ∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S U x i •
          phaseLieDirCLM B x i (U, 0)) z.1).comp (ContinuousLinearMap.fst ℝ _ _)) z := by
      have heq : (fun w : Su3CoordPhase Λ ↦ ∑ x : Λ, ∑ i : Fin 8,
          lieDerivLink B S w.1 x i • phaseLieDirCLM B x i w) =
          (fun U ↦ ∑ x : Λ, ∑ i : Fin 8, lieDerivLink B S U x i • phaseLieDirCLM B x i (U, 0)) ∘
            Prod.fst := funext fun w ↦ by simp [phaseLieDirCLM]
      rw [heq]; exact h1_diff.hasFDerivAt.comp z hasFDerivAt_fst
    have h2_ij : ∀ x i y j, HasFDerivAt (fun w : Su3CoordPhase Λ ↦
        momCoordPhaseCLM y j w * lieDerivLink B (fun V ↦ lieDerivLink B S V x i) w.1 y j)
        (momCoordPhaseCLM y j z • ((fderiv ℝ (fun U ↦ lieDerivLink B
            (fun V ↦ lieDerivLink B S V x i) U y j) z.1).comp (ContinuousLinearMap.fst ℝ _ _)) +
          lieDerivLink B (fun V ↦ lieDerivLink B S V x i) z.1 y j • momCoordPhaseCLM y j) z :=
      fun x i y j ↦ by
        have hd2 := ((contDiff_lieDerivLink B (n := 1)
          (contDiff_lieDerivLink B (n := 2) hS x i) y j).differentiable one_ne_zero z.1).hasFDerivAt
        exact (momCoordPhaseCLM y j).hasFDerivAt.fun_mul (hd2.comp z hasFDerivAt_fst)
    have h2 : HasFDerivAt (bracketVF B S) _ z := h1.fun_sub
      (HasFDerivAt.fun_sum fun x _ ↦ HasFDerivAt.fun_sum fun i _ ↦
        (HasFDerivAt.fun_sum fun y _ ↦ HasFDerivAt.fun_sum fun j _ ↦ h2_ij x i y j).smul_const
          (phaseMomVec x i))
    rw [h2.fderiv]
    have hfst0 : (actionVF B S z).1 = 0 := by simp [actionVF, phaseMomVec, Prod.fst_sum]
    simp only [sub_apply, sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hfst0, map_zero,
      momCoordPhaseCLM_actionVF, smul_eq_mul, mul_zero, zero_add, zero_sub]
    simp_rw [mul_comm (lieDerivLink B _ z.1 _ _) (-lieDerivLink B S z.1 _ _), neg_mul,
      Finset.sum_neg_distrib, neg_smul, Finset.sum_neg_distrib, neg_neg]
  rw [hbr_S, hS_br, sub_neg_eq_add, ← two_smul ℝ, map_smul]
  simp only [map_sum, map_smul, smul_eq_mul, partialMomCoord_eq_fderiv (hdF z)]

/-- $\mathfrak{su}(3)$-valued force-gradient term
$\sum_{i=0}^7 \big(\sum_{y,j} \boldsymbol{e}_{y,j}(\mathcal{S})(U)\,
\boldsymbol{e}_{y,j}(\boldsymbol{e}_{x,i}(\mathcal{S}))(U)\big)\,T_i$ at link $x \in \Lambda$. -/
def su3ForceGradientTerm {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) : LatticeMomenta Λ :=
  fun x ↦ ∑ i : Fin 8, (∑ y : Λ, ∑ j : Fin 8, lieDerivLink B S (coeLinks U) y j *
    lieDerivLink B (fun V ↦ lieDerivLink B S V x i) (coeLinks U) y j) • B.T i
lemma su3ForceGradientTerm_def {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) :
    su3ForceGradientTerm B S U = fun x ↦ ∑ i : Fin 8,
      (∑ y : Λ, ∑ j : Fin 8, lieDerivLink B S (coeLinks U) y j *
        lieDerivLink B (fun V ↦ lieDerivLink B S V x i) (coeLinks U) y j) • B.T i := by rfl
@[simp, grind =] lemma su3ForceGradientTerm_apply {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) (x : Λ) :
    su3ForceGradientTerm B S U x = ∑ i : Fin 8,
      (∑ y : Λ, ∑ j : Fin 8, lieDerivLink B S (coeLinks U) y j *
        lieDerivLink B (fun V ↦ lieDerivLink B S V x i) (coeLinks U) y j) • B.T i := by rfl

/-- Exact $\mathrm{SU}(3)$ force-gradient momentum step staying in
$\mathrm{SU}(3)^\Lambda \times \mathfrak{su}(3)^\Lambda$. -/
def su3ForceGradientStep {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  (z.1, z.2 - (b * h) • su3Force B S z.1 + (2 * c * h ^ 3) • su3ForceGradientTerm B S z.1)
lemma su3ForceGradientStep_def {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientStep B S b c h z = (z.1, z.2 - (b * h) • su3Force B S z.1 +
      (2 * c * h ^ 3) • su3ForceGradientTerm B S z.1) := by rfl
@[simp, grind =] lemma su3ForceGradientStep_fst {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : (su3ForceGradientStep B S b c h z).1 = z.1 := by rfl
@[simp, grind =] lemma su3ForceGradientStep_snd {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : (su3ForceGradientStep B S b c h z).2 =
      z.2 - (b * h) • su3Force B S z.1 + (2 * c * h ^ 3) • su3ForceGradientTerm B S z.1 := by rfl
@[simp, grind =] theorem su3ForceGradientStep_c_zero {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientStep B S b 0 h z = su3MomentumUpdate B S (b * h) z := by
  ext <;> simp [su3ForceGradientStep_def, su3MomentumUpdate_def]
@[simp, grind =] theorem su3ForceGradientStep_zero_step {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : su3ForceGradientStep B S b c 0 z = z := by
  ext <;> simp [su3ForceGradientStep_def]
@[simp, grind =] theorem su3ForceGradientStep_neg_cancel {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientStep B S b c (-h) (su3ForceGradientStep B S b c h z) = z := by
  ext <;> simp [su3ForceGradientStep_def, show (-h) ^ 3 = -(h ^ 3) by ring, mul_neg, neg_smul,
    sub_eq_add_neg]; abel
@[simp, grind =] theorem su3ForceGradientStep_cancel_neg {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientStep B S b c h (su3ForceGradientStep B S b c (-h) z) = z := by
  simpa using su3ForceGradientStep_neg_cancel B S b c (-h) z

/-- Multi-stage $\mathrm{SU}(3)$ force-gradient integrator composing `su3LinkUpdate` and
`su3ForceGradientStep` across `stages : List ForceGradientStage`. -/
def su3ForceGradientIntegrator {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  stages.foldl (fun w st ↦ su3ForceGradientStep B S st.b st.c h (su3LinkUpdate (st.a * h) w)) z
lemma su3ForceGradientIntegrator_def {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientIntegrator B S stages h z = stages.foldl
      (fun w st ↦ su3ForceGradientStep B S st.b st.c h (su3LinkUpdate (st.a * h) w)) z := by rfl
@[simp, grind =] lemma su3ForceGradientIntegrator_nil {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : su3ForceGradientIntegrator B S [] h z = z := by rfl
@[simp, grind =] lemma su3ForceGradientIntegrator_cons {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (st : ForceGradientStage)
    (stages : List ForceGradientStage) (h : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientIntegrator B S (st :: stages) h z = su3ForceGradientIntegrator B S stages h
      (su3ForceGradientStep B S st.b st.c h (su3LinkUpdate (st.a * h) z)) := by rfl
@[simp, grind =] theorem su3ForceGradientIntegrator_zero_step {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ)
    (stages : List ForceGradientStage) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientIntegrator B S stages 0 z = z := by
  induction stages generalizing z with | nil => rfl | cons _ _ ih => simp [ih]

/-- When all force-gradient weights $c_\ell = 0$, `su3ForceGradientIntegrator` reduces identically
to `su3SplittingMethod`. -/
theorem su3ForceGradientIntegrator_eq_su3SplittingMethod {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) {stages : List ForceGradientStage}
    (hc : ∀ st ∈ stages, st.c = 0) (h : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientIntegrator B S stages h z =
      su3SplittingMethod B S (stages.map fun st ↦ (st.a, st.b)) h z := by
  induction stages generalizing z with
  | nil => simp
  | cons st rest ih =>
    simp only [su3ForceGradientIntegrator_cons, List.map_cons, su3SplittingMethod_cons,
      hc st List.mem_cons_self, su3ForceGradientStep_c_zero]
    exact ih (fun s hs ↦ hc s (List.mem_cons_of_mem st hs)) _

/-- Exact time-reversibility of `su3ForceGradientIntegrator` on $\mathrm{SU}(3)^\Lambda \times
\mathfrak{su}(3)^\Lambda$ for any self-adjoint stage list. -/
theorem su3ForceGradientIntegrator_neg_cancel_of_isSelfAdjoint {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientIntegrator B S stages (-h)
      (su3ForceGradientIntegrator B S stages h z) = z := by
  rw [su3ForceGradientIntegrator_def, su3ForceGradientIntegrator_def]
  exact selfAdjointStages_foldl_neg_cancel su3LinkUpdate (su3ForceGradientStep B S)
    su3LinkUpdate_zero su3LinkUpdate_neg_cancel
    (fun _ w ↦ by ext <;> simp [su3ForceGradientStep_def])
    (su3ForceGradientStep_neg_cancel B S) hsym h z

/-- Reverse-order time-reversibility of `su3ForceGradientIntegrator` for any self-adjoint stage
list. -/
theorem su3ForceGradientIntegrator_cancel_neg_of_isSelfAdjoint {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3ForceGradientIntegrator B S stages h
      (su3ForceGradientIntegrator B S stages (-h) z) = z := by
  simpa using su3ForceGradientIntegrator_neg_cancel_of_isSelfAdjoint hsym B S (-h) z

end Papers.arxiv_2506_08813
