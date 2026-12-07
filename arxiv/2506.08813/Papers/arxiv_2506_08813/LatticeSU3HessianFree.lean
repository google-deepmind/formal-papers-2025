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

public import Papers.arxiv_2506_08813.LatticeSU3ForceGradient
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Hessian-Free $\mathrm{SU}(3)$ Integrators, $\mathcal{O}(h^5)$ Equivalence, and Sign Erratum

Under standard Lean axioms, this module formalizes the Hessian-free $\mathrm{SU}(3)$ force-gradient
approximation of Appendix A (`Appendix.tex`, lines 89–104, Eq.
`\label{eq:approx_fg-step_SU3}`) of Schäfers, Finkenrath, Günther, and Knechtli
(`arXiv:2506.08813v2`), building on `Papers.arxiv_2506_08813.LatticeSU3ForceGradient`:

1. **Repaired Hessian-free $\mathrm{SU}(3)$ integrators**:
   `Su3AmbientPhase`, `coePhase`, `su3HessianFreeAuxLinks`, `su3HessianFreeStep`, and
   `su3HessianFreeIntegrator`, using $\exp(+\frac{2 c_\ell h^2}{b_\ell} F)\,U_0$ to compensate the
   left-invariant derivative sign $\boldsymbol{e}_j U = -T_j U$, with exact single-step and
   multi-stage $\mathcal{O}(h^5)$ agreement with `su3ForceGradientStep` and
   `su3ForceGradientIntegrator` under $C^3$ actions
   (`su3HessianFreeStep_sub_su3ForceGradientStep_isBigO`,
   `su3HessianFreeIntegrator_sub_su3ForceGradientIntegrator_isBigO`), reduction to
   `su3SplittingMethod` at `c = 0`, and exact self-adjoint time-reversibility
   (`su3HessianFreeIntegrator_neg_cancel_of_isSelfAdjoint`).
2. **Literal printed Hessian-free step and sign erratum**:
   `su3HessianFreeAuxLinksPaper`, `su3HessianFreeStepPaper`, and `su3HessianFreeIntegratorPaper`
   using $\exp(-\frac{2 c_\ell h^2}{b_\ell} F)\,U_0$, proved to introduce a leading-order error
   $-4 c_\ell h^3\,\mathrm{su3ForceGradientTerm}$ (`su3HessianFreeStepPaper_sub_exact_isBigO`) and
   disproved at $\mathcal{O}(h^5)$ on an explicit non-degenerate 4D periodic lattice
   `Lattice4DLinks 1 1` gauge action (`not_su3HessianFreeStepPaper_sub_exact_isBigO_pow_five`).

## Main declarations

- `Papers.arxiv_2506_08813.Su3AmbientPhase`, `Papers.arxiv_2506_08813.coePhase`,
  `Papers.arxiv_2506_08813.su3HessianFreeAuxLinks`,
  `Papers.arxiv_2506_08813.su3HessianFreeStep`,
  `Papers.arxiv_2506_08813.su3HessianFreeIntegrator`,
  `Papers.arxiv_2506_08813.su3HessianFreeStep_sub_su3ForceGradientStep_isBigO`,
  `Papers.arxiv_2506_08813.su3HessianFreeIntegrator_sub_su3ForceGradientIntegrator_isBigO`,
  `Papers.arxiv_2506_08813.su3HessianFreeIntegrator_neg_cancel_of_isSelfAdjoint`.
- `Papers.arxiv_2506_08813.su3HessianFreeAuxLinksPaper`,
  `Papers.arxiv_2506_08813.su3HessianFreeStepPaper`,
  `Papers.arxiv_2506_08813.su3HessianFreeIntegratorPaper`,
  `Papers.arxiv_2506_08813.su3HessianFreeStepPaper_sub_exact_isBigO`,
  `Papers.arxiv_2506_08813.not_su3HessianFreeStepPaper_sub_exact_isBigO_pow_five`.

## Source correspondence

- `Appendix.tex` (`arXiv:2506.08813v2`, Appendix A, lines 89–104):
  Eq. `\label{eq:approx_fg-step_SU3}` and lines 89–104 (`su3HessianFreeAuxLinks`,
  `su3HessianFreeStep`, `su3HessianFreeIntegrator`,
  `su3HessianFreeStep_sub_su3ForceGradientStep_isBigO`,
  `su3HessianFreeIntegrator_sub_su3ForceGradientIntegrator_isBigO`,
  `su3HessianFreeIntegrator_neg_cancel_of_isSelfAdjoint`, `su3HessianFreeStepPaper`,
  `su3HessianFreeStepPaper_sub_exact_isBigO`,
  `not_su3HessianFreeStepPaper_sub_exact_isBigO_pow_five`).

## Formalization Notes

- `Appendix.tex`, lines 92–101 (`arXiv:2506.08813v2`,
  Eq. `\label{eq:approx_fg-step_SU3}`):
  Because the left-invariant derivative acts as $\boldsymbol{e}_j U = -T_j U$, the exponential
  update $\exp(-\frac{2 c_\ell h^2}{b_\ell} F)\,U_0$ printed in Eq. `\label{eq:approx_fg-step_SU3}`
  (`su3HessianFreeStepPaper`) perturbs $U_0$ in direction $+F^j \boldsymbol{e}_j U_0$, flipping the
  sign of the $\mathcal{O}(h^3)$ force-gradient term from $+2 c_\ell h^3$ to $-2 c_\ell h^3$
  (`su3HessianFreeStepPaper_sub_exact_isBigO`). For any nonzero $b_\ell, c_\ell$ and configuration
  with nonzero `su3ForceGradientTerm`, the resulting discrepancy with Eq. `\label{eq:fg_update_SU3}`
  is $\Theta(h^3)$ rather than $\mathcal{O}(h^5)$, as shown explicitly on `Lattice4DLinks 1 1` in
  `not_su3HessianFreeStepPaper_sub_exact_isBigO_pow_five`. Replacing the exponent sign with
  $\exp(+\frac{2 c_\ell h^2}{b_\ell} F)\,U_0$ (`su3HessianFreeStep`) recovers the claimed
  $\mathcal{O}(h^5)$ agreement.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_08813

open Asymptotics Filter Matrix NormedSpace NumericalAnalysis Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Normed additive commutative group structure on $\mathfrak{su}(3)$ induced by the ambient
operator norm on $M_3(\mathbb{C})$. -/
local instance instNormedAddCommGroupSu3HF :
    NormedAddCommGroup (LieAlgebra.Unitary.su (Fin 3)) :=
  NormedAddCommGroup.induced (LieAlgebra.Unitary.su (Fin 3)) (Matrix (Fin 3) (Fin 3) ℂ)
    (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap.toAddMonoidHom Subtype.val_injective

/-- Real normed vector space structure on $\mathfrak{su}(3)$ induced from $M_3(\mathbb{C})$. -/
local instance instNormedSpaceSu3HF : NormedSpace ℝ (LieAlgebra.Unitary.su (Fin 3)) :=
  NormedSpace.induced ℝ (LieAlgebra.Unitary.su (Fin 3)) (Matrix (Fin 3) (Fin 3) ℂ)
    (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap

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

/-- Ambient normed phase space $M_3(\mathbb{C})^\Lambda \times M_3(\mathbb{C})^\Lambda$ hosting
gauge-link and momentum differences for $\mathcal{O}(h^5)$ asymptotic estimates. -/
abbrev Su3AmbientPhase (Λ : Type*) : Type _ := AmbientLinks Λ × AmbientLinks Λ

/-- Embedding of $\mathrm{SU}(3)^\Lambda \times \mathfrak{su}(3)^\Lambda$ into
`Su3AmbientPhase Λ`. -/
def coePhase {Λ : Type*} (z : LatticeLinks Λ × LatticeMomenta Λ) : Su3AmbientPhase Λ :=
  (coeLinks z.1, coeMomenta z.2)
lemma coePhase_def {Λ : Type*} (z : LatticeLinks Λ × LatticeMomenta Λ) :
    coePhase z = (coeLinks z.1, coeMomenta z.2) := by rfl
@[simp, grind =] lemma coePhase_fst {Λ : Type*} (z : LatticeLinks Λ × LatticeMomenta Λ) :
    (coePhase z).1 = coeLinks z.1 := by rfl
@[simp, grind =] lemma coePhase_snd {Λ : Type*} (z : LatticeLinks Λ × LatticeMomenta Λ) :
    (coePhase z).2 = coeMomenta z.2 := by rfl

/-- Repaired intermediate auxiliary link configuration
$\tilde{U}_x = \exp\!\left(+\frac{2 c_\ell h^2}{b_\ell} F_x\right) U_x$ for the Hessian-free
$\mathrm{SU}(3)$ force-gradient update, compensating $\boldsymbol{e}_j U = -T_j U$. -/
def su3HessianFreeAuxLinks {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (b c h : ℝ) (U : LatticeLinks Λ) : LatticeLinks Λ :=
  (su3LinkUpdate (-(2 * c * h ^ 2 / b)) (U, su3Force B S U)).1
lemma su3HessianFreeAuxLinks_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (b c h : ℝ) (U : LatticeLinks Λ) :
    su3HessianFreeAuxLinks B S b c h U =
      (su3LinkUpdate (-(2 * c * h ^ 2 / b)) (U, su3Force B S U)).1 := by rfl
@[simp, grind =] lemma su3HessianFreeAuxLinks_coe {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (U : LatticeLinks Λ) (x : Λ) :
    (su3HessianFreeAuxLinks B S b c h U x : Matrix (Fin 3) (Fin 3) ℂ) =
      NormedSpace.exp ((2 * c * h ^ 2 / b) •
        (su3Force B S U x : Matrix (Fin 3) (Fin 3) ℂ)) * (U x : Matrix (Fin 3) (Fin 3) ℂ) := by
  simp [su3HessianFreeAuxLinks_def]

@[simp, grind =] theorem su3HessianFreeAuxLinks_c_zero {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b h : ℝ) (U : LatticeLinks Λ) :
    su3HessianFreeAuxLinks B S b 0 h U = U := by
  simp [su3HessianFreeAuxLinks_def]

@[simp, grind =] theorem su3HessianFreeAuxLinks_zero_step {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c : ℝ) (U : LatticeLinks Λ) :
    su3HessianFreeAuxLinks B S b c 0 U = U := by
  simp [su3HessianFreeAuxLinks_def]

@[simp, grind =] theorem su3HessianFreeAuxLinks_neg_h {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ) (U : LatticeLinks Λ) :
    su3HessianFreeAuxLinks B S b c (-h) U = su3HessianFreeAuxLinks B S b c h U := by
  simp [su3HessianFreeAuxLinks_def]

/-- Repaired Hessian-free $\mathrm{SU}(3)$ force-gradient momentum step staying in
$\mathrm{SU}(3)^\Lambda \times \mathfrak{su}(3)^\Lambda$. -/
def su3HessianFreeStep {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  (z.1, z.2 - (b * h) • su3Force B S (su3HessianFreeAuxLinks B S b c h z.1))
lemma su3HessianFreeStep_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (b c h : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeStep B S b c h z =
      (z.1, z.2 - (b * h) • su3Force B S (su3HessianFreeAuxLinks B S b c h z.1)) := by rfl
@[simp, grind =] lemma su3HessianFreeStep_fst {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : (su3HessianFreeStep B S b c h z).1 = z.1 := by rfl
@[simp, grind =] lemma su3HessianFreeStep_snd {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : (su3HessianFreeStep B S b c h z).2 =
      z.2 - (b * h) • su3Force B S (su3HessianFreeAuxLinks B S b c h z.1) := by rfl

@[simp, grind =] theorem su3HessianFreeStep_c_zero {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeStep B S b 0 h z = su3MomentumUpdate B S (b * h) z := by
  ext <;> simp [su3HessianFreeStep_def, su3MomentumUpdate_def]

@[simp, grind =] theorem su3HessianFreeStep_zero_weight {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : su3HessianFreeStep B S 0 c h z = z := by
  ext <;> simp [su3HessianFreeStep_def]

@[simp, grind =] theorem su3HessianFreeStep_zero_step {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : su3HessianFreeStep B S b c 0 z = z := by
  ext <;> simp [su3HessianFreeStep_def]

@[simp, grind =] theorem su3HessianFreeStep_neg_cancel {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeStep B S b c (-h) (su3HessianFreeStep B S b c h z) = z := by
  ext <;> simp [su3HessianFreeStep_def, mul_neg, neg_smul, sub_eq_add_neg]

@[simp, grind =] theorem su3HessianFreeStep_cancel_neg {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeStep B S b c h (su3HessianFreeStep B S b c (-h) z) = z := by
  simpa using su3HessianFreeStep_neg_cancel B S b c (-h) z

/-- Repaired multi-stage Hessian-free $\mathrm{SU}(3)$ force-gradient integrator composing
`su3LinkUpdate` and `su3HessianFreeStep` across `stages : List ForceGradientStage`. -/
def su3HessianFreeIntegrator {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  stages.foldl (fun w st ↦ su3HessianFreeStep B S st.b st.c h (su3LinkUpdate (st.a * h) w)) z
lemma su3HessianFreeIntegrator_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeIntegrator B S stages h z = stages.foldl
      (fun w st ↦ su3HessianFreeStep B S st.b st.c h (su3LinkUpdate (st.a * h) w)) z := by rfl
@[simp, grind =] lemma su3HessianFreeIntegrator_nil {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : su3HessianFreeIntegrator B S [] h z = z := by rfl
@[simp, grind =] lemma su3HessianFreeIntegrator_cons {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (st : ForceGradientStage)
    (stages : List ForceGradientStage) (h : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeIntegrator B S (st :: stages) h z = su3HessianFreeIntegrator B S stages h
      (su3HessianFreeStep B S st.b st.c h (su3LinkUpdate (st.a * h) z)) := by rfl
@[simp, grind =] theorem su3HessianFreeIntegrator_zero_step {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (stages : List ForceGradientStage)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : su3HessianFreeIntegrator B S stages 0 z = z := by
  induction stages generalizing z with | nil => rfl | cons _ _ ih => simp [ih]

/-- When all force-gradient weights $c_\ell = 0$, `su3HessianFreeIntegrator` reduces identically to
`su3SplittingMethod`. -/
theorem su3HessianFreeIntegrator_eq_su3SplittingMethod {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) {stages : List ForceGradientStage}
    (hc : ∀ st ∈ stages, st.c = 0) (h : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeIntegrator B S stages h z =
      su3SplittingMethod B S (stages.map fun st ↦ (st.a, st.b)) h z := by
  induction stages generalizing z with
  | nil => simp
  | cons st rest ih =>
    simp only [su3HessianFreeIntegrator_cons, List.map_cons, su3SplittingMethod_cons,
      hc st List.mem_cons_self, su3HessianFreeStep_c_zero]
    exact ih (fun s hs ↦ hc s (List.mem_cons_of_mem st hs)) _

/-- Exact time-reversibility of `su3HessianFreeIntegrator` for any self-adjoint stage list. -/
theorem su3HessianFreeIntegrator_neg_cancel_of_isSelfAdjoint {Λ : Type*} [DecidableEq Λ]
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeIntegrator B S stages (-h)
      (su3HessianFreeIntegrator B S stages h z) = z := by
  rw [su3HessianFreeIntegrator_def, su3HessianFreeIntegrator_def]
  exact selfAdjointStages_foldl_neg_cancel su3LinkUpdate (su3HessianFreeStep B S)
    su3LinkUpdate_zero su3LinkUpdate_neg_cancel
    (fun _ w ↦ su3HessianFreeStep_zero_weight B S 0 _ w)
    (su3HessianFreeStep_neg_cancel B S) hsym h z

/-- Reverse-order time-reversibility of `su3HessianFreeIntegrator` for any self-adjoint stage
list. -/
theorem su3HessianFreeIntegrator_cancel_neg_of_isSelfAdjoint {Λ : Type*} [DecidableEq Λ]
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeIntegrator B S stages h
      (su3HessianFreeIntegrator B S stages (-h) z) = z := by
  simpa using su3HessianFreeIntegrator_neg_cancel_of_isSelfAdjoint hsym B S (-h) z

/-- Literal printed intermediate link configuration
$\tilde{U}_x^{\mathrm{lit}} = \exp\!\left(-\frac{2 c_\ell h^2}{b_\ell} F_x\right) U_x$
from Appendix A, Eq.. -/
def su3HessianFreeAuxLinksPaper {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (b c h : ℝ) (U : LatticeLinks Λ) : LatticeLinks Λ :=
  (su3LinkUpdate (2 * c * h ^ 2 / b) (U, su3Force B S U)).1
lemma su3HessianFreeAuxLinksPaper_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (b c h : ℝ) (U : LatticeLinks Λ) :
    su3HessianFreeAuxLinksPaper B S b c h U =
      (su3LinkUpdate (2 * c * h ^ 2 / b) (U, su3Force B S U)).1 := by rfl
@[simp, grind =] lemma su3HessianFreeAuxLinksPaper_coe {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (U : LatticeLinks Λ) (x : Λ) :
    (su3HessianFreeAuxLinksPaper B S b c h U x : Matrix (Fin 3) (Fin 3) ℂ) =
      NormedSpace.exp ((-(2 * c * h ^ 2 / b)) •
        (su3Force B S U x : Matrix (Fin 3) (Fin 3) ℂ)) * (U x : Matrix (Fin 3) (Fin 3) ℂ) := by
  simp [su3HessianFreeAuxLinksPaper_def]

/-- Literal printed Hessian-free $\mathrm{SU}(3)$ step from Appendix A,
Eq.. -/
def su3HessianFreeStepPaper {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  (z.1, z.2 - (b * h) • su3Force B S (su3HessianFreeAuxLinksPaper B S b c h z.1))
lemma su3HessianFreeStepPaper_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (b c h : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeStepPaper B S b c h z =
      (z.1, z.2 - (b * h) • su3Force B S (su3HessianFreeAuxLinksPaper B S b c h z.1)) := by rfl
@[simp, grind =] lemma su3HessianFreeStepPaper_fst {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    (su3HessianFreeStepPaper B S b c h z).1 = z.1 := by rfl
@[simp, grind =] lemma su3HessianFreeStepPaper_snd {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : (su3HessianFreeStepPaper B S b c h z).2 =
      z.2 - (b * h) • su3Force B S (su3HessianFreeAuxLinksPaper B S b c h z.1) := by rfl

/-- Literal printed multi-stage Hessian-free $\mathrm{SU}(3)$ integrator from Appendix A,
lines 101–103. -/
def su3HessianFreeIntegratorPaper {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  stages.foldl
    (fun w st ↦ su3HessianFreeStepPaper B S st.b st.c h (su3LinkUpdate (st.a * h) w)) z
lemma su3HessianFreeIntegratorPaper_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (stages : List ForceGradientStage) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3HessianFreeIntegratorPaper B S stages h z = stages.foldl
      (fun w st ↦ su3HessianFreeStepPaper B S st.b st.c h (su3LinkUpdate (st.a * h) w)) z := by rfl

private noncomputable def ambientForce {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (U : AmbientLinks Λ) : AmbientLinks Λ :=
  fun x ↦ ∑ i : Fin 8, lieDerivLink B S U x i • (B.T i : Matrix (Fin 3) (Fin 3) ℂ)

private lemma coeMomenta_su3Force {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) :
    coeMomenta (su3Force B S U) = ambientForce B S (coeLinks U) := by
  ext x; simp [coeMomenta_apply, su3Force_apply, ambientForce]

private lemma coeMomenta_su3ForceGradientTerm {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) :
    coeMomenta (su3ForceGradientTerm B S U) = fun x ↦ ∑ i : Fin 8,
      (∑ y : Λ, ∑ j : Fin 8, lieDerivLink B S (coeLinks U) y j *
        lieDerivLink B (fun V ↦ lieDerivLink B S V x i) (coeLinks U) y j) •
        (B.T i : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext x; simp [coeMomenta_apply, su3ForceGradientTerm_apply]

private lemma contDiff_ambientForce {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {n : ℕ} {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ (n + 1) S) :
    ContDiff ℝ n (ambientForce B S) := by
  rw [show ambientForce B S = fun U x ↦
      ∑ i : Fin 8, lieDerivLink B S U x i • (B.T i : Matrix (Fin 3) (Fin 3) ℂ) from rfl]
  exact contDiff_pi.mpr fun x ↦ ContDiff.sum fun i _ ↦
    (contDiff_lieDerivLink B hS x i).smul contDiff_const

private lemma contDiff_ambientExpFlow {Λ : Type*} [Fintype Λ]
    (U F : AmbientLinks Λ) :
    ContDiff ℝ ⊤ (fun ε : ℝ ↦ fun x : Λ ↦ NormedSpace.exp (ε • F x) * U x) := by
  rw [contDiff_pi]; intro x
  exact ((NormedSpace.contDiff_exp ℝ).comp (contDiff_id.smul contDiff_const)).mul contDiff_const

private lemma hasDerivAt_ambientExpFlow {Λ : Type*} [Finite Λ] (U F : AmbientLinks Λ) :
    HasDerivAt (fun ε : ℝ ↦ fun x : Λ ↦ NormedSpace.exp (ε • F x) * U x)
      (fun x : Λ ↦ F x * U x) 0 := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  rw [hasDerivAt_pi]; intro x
  simpa [NormedSpace.exp_zero] using (hasDerivAt_exp_smul_const' (F x) (0 : ℝ)).mul_const (U x)

private lemma norm_sub_sub_deriv_le_of_contDiff2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {g' : E} (hg : ContDiff ℝ 2 g) (hg0 : HasDerivAt g g' 0) :
    (fun ε : ℝ ↦ g ε - g 0 - ε • g') =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  let K : ℝ := ‖deriv (deriv g) 0‖ + 1
  have hdg : ContDiff ℝ 1 (deriv g) := (hg.of_le (by decide) : ContDiff ℝ (1 + 1) g).deriv'
  have hd2 : Continuous (deriv (deriv g)) := hdg.continuous_deriv (le_refl 1)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hd2.norm.continuousAt (x := (0 : ℝ))).eventually_lt tendsto_const_nhds (lt_add_one _))
  have hbound : ∀ x ∈ Metric.ball (0 : ℝ) r, ‖deriv g x - g'‖ ≤ K * |x| := fun x hx ↦ by
    have hdiff : Differentiable ℝ (deriv g) := hdg.differentiable one_ne_zero
    simpa [hg0.deriv, Real.dist_0_eq_abs] using
      (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hdiff y)
        (fun y hy ↦ (hr hy).le) (Metric.mem_ball_self hr_pos) hx
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hr_pos) fun ε hε ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ g t - g 0 - t • g'
  have hγ_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt γ (deriv g t - g') t := fun t _ ↦ by
    have hdg_t : HasDerivAt g (deriv g t) t := (hg.differentiable (by decide) t).hasDerivAt
    exact ((hdg_t.sub_const (g 0)).sub ((hasDerivAt_id t).smul_const g')).congr_deriv (by simp)
  have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * ε ∈ Metric.ball (0 : ℝ) r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg ε) ht.2).trans_lt (by simpa using hε)
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ γ (s * ε)) (ε • (deriv g (t * ε) - g')) t := fun t ht ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ s * ε) ε t := by
      simpa using (hasDerivAt_id t).mul_const ε
    simpa [Function.comp_def, smul_eq_mul] using (hγ_deriv (t * ε) (hmem_seg t ht)).scomp t hs
  have hnorm_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖ε • (deriv g (t * ε) - g')‖ ≤ K * ε ^ 2 := fun t ht ↦ by
    have ht1 : t * ε ∈ Metric.ball (0 : ℝ) r := hmem_seg t ⟨ht.1, ht.2.le⟩
    calc ‖ε • (deriv g (t * ε) - g')‖ = |ε| * ‖deriv g (t * ε) - g'‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |ε| * (K * |t * ε|) := by gcongr; exact hbound (t * ε) ht1
      _ = |ε| * (K * (t * |ε|)) := by rw [abs_mul, abs_of_nonneg ht.1]
      _ ≤ |ε| * (K * (1 * |ε|)) := by gcongr; exact ht.2.le
      _ = K * ε ^ 2 := by rw [one_mul, ← mul_assoc, mul_comm |ε| K, mul_assoc, ← sq, sq_abs]
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht ↦ (hcomp t ht).hasDerivWithinAt) hnorm_deriv 1 (Set.right_mem_Icc.mpr zero_le_one)
  simpa [γ, Real.norm_eq_abs, abs_pow, sub_zero] using hseg

private lemma ambient_force_curve_hasDerivAt {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    (U : LatticeLinks Λ) :
    HasDerivAt (fun ε : ℝ ↦ ambientForce B S (coeLinks (su3LinkUpdate (-ε) (U, su3Force B S U)).1))
      (-coeMomenta (su3ForceGradientTerm B S U)) 0 := by
  let flow : ℝ → AmbientLinks Λ :=
    fun ε x ↦ NormedSpace.exp (ε • coeMomenta (su3Force B S U) x) * coeLinks U x
  have hg_eq :
      (fun ε : ℝ ↦ ambientForce B S (coeLinks (su3LinkUpdate (-ε) (U, su3Force B S U)).1)) =
      fun ε ↦ ambientForce B S (flow ε) := by
    funext ε; dsimp [flow]; congr 1; funext x
    rw [coeLinks_apply, su3LinkUpdate_fst_coe, neg_neg, coeMomenta_apply, coeLinks_apply]
  have hAF_cd : ContDiff ℝ 2 (ambientForce B S) := contDiff_ambientForce B hS
  have hflow0 : flow 0 = coeLinks U := by
    funext x; simp [flow, NormedSpace.exp_zero, coeLinks_apply]
  have hderiv_flow : HasDerivAt flow (fun y : Λ ↦
      coeMomenta (su3Force B S U) y * coeLinks U y) 0 :=
    hasDerivAt_ambientExpFlow (coeLinks U) (coeMomenta (su3Force B S U))
  have hderiv_vec : (fun y : Λ ↦ coeMomenta (su3Force B S U) y * coeLinks U y) =
      -∑ y : Λ, ∑ j : Fin 8, lieDerivLink B S (coeLinks U) y j • lieDirCLM B y j (coeLinks U) := by
    funext z; rw [Pi.neg_apply, Finset.sum_apply]; simp_rw [Finset.sum_apply, Pi.smul_apply,
      lieDirCLM_apply]
    rw [Finset.sum_eq_single z]
    · simp only [Function.update_self, coeMomenta_apply, su3Force_apply, coeLinks_apply]
      push_cast; rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, neg_mul, smul_neg, neg_neg]
    · intro y _ hyz; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Function.update_of_ne (Ne.symm hyz)]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  have hcomp : HasFDerivAt (ambientForce B S) (fderiv ℝ (ambientForce B S) (flow 0)) (flow 0) :=
    ((hAF_cd.of_le one_le_two).differentiable one_ne_zero (flow 0)).hasFDerivAt
  have hd_raw : HasDerivAt
      (fun ε : ℝ ↦ ambientForce B S (coeLinks (su3LinkUpdate (-ε) (U, su3Force B S U)).1))
      (fderiv ℝ (ambientForce B S) (coeLinks U)
        (-∑ y : Λ, ∑ j : Fin 8,
          lieDerivLink B S (coeLinks U) y j • lieDirCLM B y j (coeLinks U))) 0 := by
    rw [hg_eq]; exact (hcomp.comp_hasDerivAt 0 hderiv_flow).congr_deriv (by rw [hflow0, hderiv_vec])
  refine hd_raw.congr_deriv ?_
  have hterm : ∀ x i, HasFDerivAt
      (fun V : AmbientLinks Λ ↦ lieDerivLink B S V x i • (B.T i : Matrix (Fin 3) (Fin 3) ℂ))
      ((fderiv ℝ (fun V ↦ lieDerivLink B S V x i) (coeLinks U)).smulRight
        (B.T i : Matrix (Fin 3) (Fin 3) ℂ)) (coeLinks U) := fun x i ↦
    ((contDiff_lieDerivLink B (n := 1) (hS.of_le (by decide)) x i).differentiable
      one_ne_zero (coeLinks U)).hasFDerivAt.smul_const _
  have hAF_fd : HasFDerivAt (ambientForce B S) _ (coeLinks U) :=
    hasFDerivAt_pi.mpr fun x ↦ HasFDerivAt.fun_sum fun i _ ↦ hterm x i
  rw [hAF_fd.fderiv]; funext x; rw [coeMomenta_su3ForceGradientTerm]
  simp only [Pi.neg_apply, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, map_neg, map_sum, map_smul, Finset.sum_smul]
  simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
  have hcomm : ∀ (f : Λ → Fin 8 → Fin 8 → Matrix (Fin 3) (Fin 3) ℂ),
      ∑ y : Λ, ∑ j : Fin 8, ∑ i : Fin 8, f y j i =
        ∑ i : Fin 8, ∑ y : Λ, ∑ j : Fin 8, f y j i := fun f ↦ by
    calc ∑ y : Λ, ∑ j : Fin 8, ∑ i : Fin 8, f y j i
        = ∑ y : Λ, ∑ i : Fin 8, ∑ j : Fin 8, f y j i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin 8, ∑ y : Λ, ∑ j : Fin 8, f y j i := Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [lieDerivLink_def, ← lieDirCLM_apply]

private lemma ambient_force_curve_taylor {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    (U : LatticeLinks Λ) :
    let g : ℝ → AmbientLinks Λ :=
      fun ε ↦ ambientForce B S (coeLinks (su3LinkUpdate (-ε) (U, su3Force B S U)).1)
    (fun ε : ℝ ↦ g ε - g 0 - ε • (-coeMomenta (su3ForceGradientTerm B S U))) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  intro g
  let flow : ℝ → AmbientLinks Λ :=
    fun ε x ↦ NormedSpace.exp (ε • coeMomenta (su3Force B S U) x) * coeLinks U x
  have hg_eq : g = fun ε ↦ ambientForce B S (flow ε) := by
    funext ε; dsimp [g, flow]; congr 1; funext x
    rw [coeLinks_apply, su3LinkUpdate_fst_coe, neg_neg, coeMomenta_apply, coeLinks_apply]
  have hg_cd : ContDiff ℝ 2 g := by
    rw [hg_eq]
    exact (contDiff_ambientForce B hS).comp
      ((contDiff_ambientExpFlow (coeLinks U) (coeMomenta (su3Force B S U))).of_le (by simp))
  exact norm_sub_sub_deriv_le_of_contDiff2 hg_cd (ambient_force_curve_hasDerivAt B hS U)

private lemma coeMomenta_sub {Λ : Type*} (A B' : LatticeMomenta Λ) :
    coeMomenta (A - B') = coeMomenta A - coeMomenta B' := by ext; simp [coeMomenta_apply]

private lemma coeMomenta_add {Λ : Type*} (A B' : LatticeMomenta Λ) :
    coeMomenta (A + B') = coeMomenta A + coeMomenta B' := by ext; simp [coeMomenta_apply]

private lemma coeMomenta_smul {Λ : Type*} (r : ℝ) (A : LatticeMomenta Λ) :
    coeMomenta (r • A) = r • coeMomenta A := by ext; simp [coeMomenta_apply]

private lemma coePhase_hessianFree_diff_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) {b : ℝ} (hb : b ≠ 0) (c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    coePhase (su3HessianFreeStep B S b c h z) - coePhase (su3ForceGradientStep B S b c h z) =
      (0, -(b * h) • (ambientForce B S
          (coeLinks (su3LinkUpdate (-(2 * c * h ^ 2 / b)) (z.1, su3Force B S z.1)).1) -
        ambientForce B S (coeLinks z.1) -
        (2 * c * h ^ 2 / b) • (-coeMomenta (su3ForceGradientTerm B S z.1)))) := by
  ext x : 2
  · simp [coePhase_def, su3HessianFreeStep_def, su3ForceGradientStep_def]
  · simp only [Prod.snd_sub, coePhase_snd, su3HessianFreeStep_snd, su3ForceGradientStep_snd,
      su3HessianFreeAuxLinks_def, coeMomenta_sub, coeMomenta_add, coeMomenta_smul,
      coeMomenta_su3Force, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
    have hcoeff : (b * h) * (2 * c * h ^ 2 / b) = 2 * c * h ^ 3 := by field_simp
    simp only [smul_sub, smul_neg, neg_smul, sub_neg_eq_add, smul_add, smul_smul]
    rw [show -(b * h) * (2 * c * h ^ 2 / b) = -(2 * c * h ^ 3) by rw [neg_mul, hcoeff]]
    simp only [neg_smul]; abel

private lemma coePhase_hessianFreePaper_diff_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) {b : ℝ} (hb : b ≠ 0) (c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    coePhase (su3HessianFreeStepPaper B S b c h z) - coePhase (su3ForceGradientStep B S b c h z) =
      (0, -(4 * c * h ^ 3) • coeMomenta (su3ForceGradientTerm B S z.1) +
        -(b * h) • (ambientForce B S
          (coeLinks (su3LinkUpdate (2 * c * h ^ 2 / b) (z.1, su3Force B S z.1)).1) -
          ambientForce B S (coeLinks z.1) -
          (-(2 * c * h ^ 2 / b)) • (-coeMomenta (su3ForceGradientTerm B S z.1)))) := by
  ext x : 2
  · simp [coePhase_def, su3HessianFreeStepPaper_def, su3ForceGradientStep_def]
  · simp only [Prod.snd_sub, coePhase_snd, su3HessianFreeStepPaper_snd, su3ForceGradientStep_snd,
      su3HessianFreeAuxLinksPaper_def, coeMomenta_sub, coeMomenta_add, coeMomenta_smul,
      coeMomenta_su3Force, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
    have hcoeff : (b * h) * (2 * c * h ^ 2 / b) = 2 * c * h ^ 3 := by field_simp
    simp only [smul_sub, smul_neg, neg_smul, sub_neg_eq_add, smul_smul, neg_neg]
    rw [show -(b * h) * (2 * c * h ^ 2 / b) = -(2 * c * h ^ 3) by rw [neg_mul, hcoeff]]
    simp only [neg_smul]
    have h42 : (4 * c * h ^ 3) • coeMomenta (su3ForceGradientTerm B S z.1) x =
        (2 * c * h ^ 3) • coeMomenta (su3ForceGradientTerm B S z.1) x +
        (2 * c * h ^ 3) • coeMomenta (su3ForceGradientTerm B S z.1) x := by
      rw [← add_smul]; congr 1; ring
    rw [h42]; abel

private lemma isBigO_norm_smul_taylor {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    {b : ℝ} (z : LatticeLinks Λ × LatticeMomenta Λ) (α : ℝ → ℝ)
    (hα_bd : (fun h : ℝ ↦ (α h) ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4))
    (hα0 : Filter.Tendsto α (𝓝 0) (𝓝 0)) :
    (fun h : ℝ ↦ -(b * h) • (ambientForce B S
          (coeLinks (su3LinkUpdate (-α h) (z.1, su3Force B S z.1)).1) -
        ambientForce B S (coeLinks z.1) -
        α h • (-coeMomenta (su3ForceGradientTerm B S z.1)))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  have hcomp : (fun h : ℝ ↦ ambientForce B S
        (coeLinks (su3LinkUpdate (-α h) (z.1, su3Force B S z.1)).1) -
      ambientForce B S (coeLinks z.1) -
      α h • (-coeMomenta (su3ForceGradientTerm B S z.1))) =O[𝓝 0] (fun h : ℝ ↦ (α h) ^ 2) := by
    simpa only [Function.comp_def, neg_zero, su3LinkUpdate_zero] using
      (ambient_force_curve_taylor B hS z.1).comp_tendsto hα0
  have hlin : (fun h : ℝ ↦ -(b * h)) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    Asymptotics.IsBigO.of_bound |b| (Eventually.of_forall fun h ↦ by simp [Real.norm_eq_abs])
  exact (hlin.smul (hcomp.trans hα_bd)).congr_right fun h ↦ by simp [smul_eq_mul]; ring

/-- Single-step $\mathcal{O}(h^5)$ equivalence between the repaired Hessian-free step
`su3HessianFreeStep` and the exact force-gradient step `su3ForceGradientStep` for any $C^3$
gauge action $\mathcal{S}$ whenever $b \neq 0$ or $c = 0$. -/
theorem su3HessianFreeStep_sub_su3ForceGradientStep_isBigO {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    {b c : ℝ} (hbc : b ≠ 0 ∨ c = 0) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    (fun h : ℝ ↦ coePhase (su3HessianFreeStep B S b c h z) -
        coePhase (su3ForceGradientStep B S b c h z)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  rcases hbc with hb | rfl
  · let α : ℝ → ℝ := fun h ↦ 2 * c * h ^ 2 / b
    have hα_tend : Filter.Tendsto α (𝓝 0) (𝓝 0) :=
      by simpa [α] using (by fun_prop : ContinuousAt α 0).tendsto
    have hpow4 : (fun h : ℝ ↦ (α h) ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) :=
      Asymptotics.IsBigO.of_bound ((2 * |c| / |b|) ^ 2) (Eventually.of_forall fun h ↦ by
        simp only [α, Real.norm_eq_abs, abs_pow, abs_div, abs_mul, Nat.abs_ofNat]
        exact (show (2 * |c| * |h| ^ 2 / |b|) ^ 2 = (2 * |c| / |b|) ^ 2 * |h| ^ 4 by ring).le)
    have hmul := isBigO_norm_smul_taylor B hS z α hpow4 hα_tend (b := b)
    rw [Asymptotics.isBigO_iff] at hmul; rcases hmul with ⟨C, hC⟩
    refine (Asymptotics.IsBigO.of_bound C (hC.mono fun h hh ↦ ?_)).congr_left
      (fun h ↦ (coePhase_hessianFree_diff_eq B S hb c h z).symm)
    simpa only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), α] using hh
  · simp only [su3HessianFreeStep_c_zero, su3ForceGradientStep_c_zero, sub_self]
    exact Asymptotics.isBigO_zero _ _

/-- Leading $\mathcal{O}(h^3)$ sign-discrepancy expansion for the literal printed Hessian-free
step `su3HessianFreeStepPaper`: subtracting `su3ForceGradientStep` leaves a residual
$-4 c h^3\,\mathrm{su3ForceGradientTerm} + \mathcal{O}(h^5)$ whenever $b \neq 0$ and $\mathcal{S}$
is $C^3$. -/
theorem su3HessianFreeStepPaper_sub_exact_isBigO {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    {b : ℝ} (hb : b ≠ 0) (c : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    (fun h : ℝ ↦ (coePhase (su3HessianFreeStepPaper B S b c h z) -
        coePhase (su3ForceGradientStep B S b c h z)) -
      ((0 : AmbientLinks Λ), -(4 * c * h ^ 3) • coeMomenta (su3ForceGradientTerm B S z.1))) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 5) := by
  let β : ℝ → ℝ := fun h ↦ -(2 * c * h ^ 2 / b)
  have hβ_tend : Filter.Tendsto β (𝓝 0) (𝓝 0) :=
    by simpa [β] using (by fun_prop : ContinuousAt β 0).tendsto
  have hpow4 : (fun h : ℝ ↦ (β h) ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) :=
    Asymptotics.IsBigO.of_bound ((2 * |c| / |b|) ^ 2) (Eventually.of_forall fun h ↦ by
      simp only [β, Real.norm_eq_abs, abs_pow, abs_neg, abs_div, abs_mul, Nat.abs_ofNat]
      exact (show (2 * |c| * |h| ^ 2 / |b|) ^ 2 = (2 * |c| / |b|) ^ 2 * |h| ^ 4 by ring).le)
  have hmul := isBigO_norm_smul_taylor B hS z β hpow4 hβ_tend (b := b)
  rw [Asymptotics.isBigO_iff] at hmul; rcases hmul with ⟨C, hC⟩
  have hprod : (fun h : ℝ ↦ ((0 : AmbientLinks Λ), -(b * h) • (ambientForce B S
      (coeLinks (su3LinkUpdate (-β h) (z.1, su3Force B S z.1)).1) -
      ambientForce B S (coeLinks z.1) -
      β h • (-coeMomenta (su3ForceGradientTerm B S z.1))))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    Asymptotics.IsBigO.of_bound C (hC.mono fun h hh ↦ by
      simpa only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), β, neg_neg] using hh)
  exact hprod.congr_left fun h ↦ by
    rw [coePhase_hessianFreePaper_diff_eq B S hb c h z]
    ext : 1
    · simp
    · simp only [Prod.snd_sub, add_sub_cancel_left, β, neg_neg]

private lemma norm_sub_sub_deriv_le_of_contDiff2_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × E → F} (hG : ContDiff ℝ 2 G) (u₀ : E) :
    ∃ r > 0, ∃ K : ℝ, ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ u ∈ Metric.ball u₀ r,
      ‖G (t, u) - G (0, u) - t • fderiv ℝ G (0, u) ((1 : ℝ), (0 : E))‖ ≤ K * t ^ 2 := by
  have hd : ContDiff ℝ 1 (fun p : ℝ × E ↦ fderiv ℝ G p ((1 : ℝ), (0 : E))) :=
    (hG.fderiv_right (by decide)).clm_apply contDiff_const
  let K : ℝ :=
    ‖fderiv ℝ (fun p : ℝ × E ↦ fderiv ℝ G p ((1 : ℝ), (0 : E))) ((0 : ℝ), u₀)‖ + 1
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (((hd.continuous_fderiv one_ne_zero).norm.continuousAt (x := ((0 : ℝ), u₀))).eventually_lt
      tendsto_const_nhds (lt_add_one _))
  refine ⟨r / 2, half_pos hr_pos, max 0 K, fun t ht u hu ↦ ?_⟩
  let g : ℝ → F := fun s ↦ G (s, u)
  let g' : F := fderiv ℝ G (0, u) ((1 : ℝ), (0 : E))
  have hg_d : ∀ s : ℝ, HasDerivAt g (fderiv ℝ G (s, u) (1, 0)) s := fun s ↦
    ((hG.differentiable (by decide) (s, u)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))).congr_deriv (by simp)
  have hmem : ∀ s ∈ Metric.ball (0 : ℝ) (r / 2), (s, u) ∈ Metric.ball ((0 : ℝ), u₀) r :=
    fun s hs ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hs) (half_le_self hr_pos.le),
        lt_of_lt_of_le (Metric.mem_ball.mp hu) (half_le_self hr_pos.le)⟩
  have hder_bound : ∀ s ∈ Metric.ball (0 : ℝ) (r / 2), ‖deriv g s - g'‖ ≤ max 0 K * |s| := by
    intro s hs
    have hdiff_line : ∀ τ ∈ Metric.ball (0 : ℝ) (r / 2),
        DifferentiableAt ℝ (fun ξ : ℝ ↦ fderiv ℝ G (ξ, u) (1, 0)) τ := fun τ _ ↦ by
      simpa only [Function.comp_def, id_eq] using
        ((hd.differentiable one_ne_zero (τ, u)).comp τ
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const u)))
    have hnorm_line : ∀ τ ∈ Metric.ball (0 : ℝ) (r / 2),
        ‖deriv (fun ξ : ℝ ↦ fderiv ℝ G (ξ, u) (1, 0)) τ‖ ≤ max 0 K := fun τ hτ ↦ by
      have hd1 : HasDerivAt (fun ξ : ℝ ↦ fderiv ℝ G (ξ, u) (1, 0))
          (fderiv ℝ (fun p : ℝ × E ↦ fderiv ℝ G p (1, 0)) (τ, u) (1, 0)) τ := by
        simpa only [Function.comp_def, id_eq] using
          (hd.differentiable one_ne_zero (τ, u)).hasFDerivAt.comp_hasDerivAt τ
            ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ u))
      rw [hd1.deriv]
      calc ‖fderiv ℝ (fun p : ℝ × E ↦ fderiv ℝ G p (1, 0)) (τ, u) (1, 0)‖
          ≤ ‖fderiv ℝ (fun p : ℝ × E ↦ fderiv ℝ G p (1, 0)) (τ, u)‖ *
              ‖((1 : ℝ), (0 : E))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max 0 K * 1 := mul_le_mul (le_max_of_le_right (hr (hmem τ hτ)).le)
            (by simp [Prod.norm_mk]) (norm_nonneg _) (le_max_left _ _)
        _ = max 0 K := mul_one _
    have hmv := (convex_ball (0 : ℝ) (r / 2)).norm_image_sub_le_of_norm_deriv_le hdiff_line
      hnorm_line (Metric.mem_ball_self (half_pos hr_pos)) hs
    simpa [g, g', (hg_d s).deriv, Real.dist_0_eq_abs] using hmv
  let γ : ℝ → F := fun s ↦ g s - g 0 - s • g'
  have hγ_d : ∀ s ∈ Metric.ball (0 : ℝ) (r / 2), HasDerivAt γ (deriv g s - g') s := fun s _ ↦
    (((hg_d s).deriv ▸ (hg_d s).sub_const (g 0)).sub
      ((hasDerivAt_id s).smul_const g')).congr_deriv (by simp)
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, s * t ∈ Metric.ball (0 : ℝ) (r / 2) := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt (by simpa using ht)
  have hcomp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ γ (τ * t)) (t • (deriv g (s * t) - g')) s := fun s hs ↦ by
    simpa [Function.comp_def, smul_eq_mul] using
      (hγ_d (s * t) (hseg_mem s hs)).scomp s ((hasDerivAt_id s).mul_const t)
  have hnd : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖t • (deriv g (s * t) - g')‖ ≤ max 0 K * t ^ 2 :=
    fun s hs ↦ by
      calc ‖t • _‖ = |t| * ‖deriv g (s * t) - g'‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (max 0 K * |s * t|) := by
            gcongr; exact hder_bound (s * t) (hseg_mem s ⟨hs.1, hs.2.le⟩)
        _ = |t| * (max 0 K * (s * |t|)) := by rw [abs_mul, abs_of_nonneg hs.1]
        _ ≤ |t| * (max 0 K * (1 * |t|)) := by gcongr; exact hs.2.le
        _ = max 0 K * t ^ 2 := by
            rw [one_mul, ← mul_assoc, mul_comm |t| (max 0 K), mul_assoc, ← sq, sq_abs]
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs ↦ (hcomp s hs).hasDerivWithinAt) hnd 1 (Set.right_mem_Icc.mpr zero_le_one)
  simpa [γ, g, g', sub_zero] using hseg

private noncomputable def ambientFG {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (U : AmbientLinks Λ) : AmbientLinks Λ :=
  fun x ↦ ∑ i : Fin 8, (∑ y : Λ, ∑ j : Fin 8, lieDerivLink B S U y j *
    lieDerivLink B (fun V ↦ lieDerivLink B S V x i) U y j) • (B.T i : Matrix (Fin 3) (Fin 3) ℂ)

private lemma contDiff_ambientFG {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S) :
    ContDiff ℝ 1 (ambientFG B S) :=
  contDiff_pi.mpr fun x ↦ ContDiff.sum fun i _ ↦ (ContDiff.sum fun y _ ↦
    ContDiff.sum fun j _ ↦ (contDiff_lieDerivLink B (hS.of_le (by decide)) y j).mul
      (contDiff_lieDerivLink B (contDiff_lieDerivLink B hS x i) y j)).smul contDiff_const

private noncomputable def ambientFGStep {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (w : Su3AmbientPhase Λ) : Su3AmbientPhase Λ :=
  (w.1, w.2 - (b * h) • ambientForce B S w.1 + (2 * c * h ^ 3) • ambientFG B S w.1)

private noncomputable def ambientLinkUpdate {Λ : Type*} (t : ℝ)
    (w : Su3AmbientPhase Λ) : Su3AmbientPhase Λ :=
  (fun x ↦ NormedSpace.exp ((-t) • w.2 x) * w.1 x, w.2)

private lemma coePhase_su3ForceGradientStep {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (b c h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    coePhase (su3ForceGradientStep B S b c h z) = ambientFGStep B S b c h (coePhase z) := by
  ext x : 2
  · simp [coePhase_def, su3ForceGradientStep_def, ambientFGStep]
  · simp [coePhase_def, su3ForceGradientStep_def, ambientFGStep, coeMomenta_sub,
      coeMomenta_add, coeMomenta_smul, coeMomenta_su3Force, coeMomenta_su3ForceGradientTerm,
      ambientFG]

private lemma coePhase_su3LinkUpdate {Λ : Type*} (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    coePhase (su3LinkUpdate t z) = ambientLinkUpdate t (coePhase z) := by
  ext x : 2 <;> simp [coePhase_def, su3LinkUpdate_def, ambientLinkUpdate]

private lemma contDiff_ambientStage {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    (st : ForceGradientStage) :
    ContDiff ℝ 1 (fun p : ℝ × Su3AmbientPhase Λ ↦
      ambientFGStep B S st.b st.c p.1 (ambientLinkUpdate (st.a * p.1) p.2)) := by
  have hlink : ContDiff ℝ 1 (fun p : ℝ × Su3AmbientPhase Λ ↦
      ambientLinkUpdate (st.a * p.1) p.2) := by
    refine ContDiff.prodMk (contDiff_pi.mpr fun x ↦ ?_) (contDiff_snd.comp contDiff_snd)
    exact ((NormedSpace.contDiff_exp ℝ).comp ((contDiff_const.mul contDiff_fst).neg.smul
      ((contDiff_apply ℝ _ x).comp (contDiff_snd.comp contDiff_snd)))).mul
      ((contDiff_apply ℝ _ x).comp (contDiff_fst.comp contDiff_snd))
  have hAF := (contDiff_ambientForce B (hS.of_le (by decide))).comp (contDiff_fst.comp hlink)
  have hFG := (contDiff_ambientFG B hS).comp (contDiff_fst.comp hlink)
  exact (contDiff_fst.comp hlink).prodMk
    (((contDiff_snd.comp hlink).sub ((contDiff_const.mul contDiff_fst).smul hAF)).add
      ((contDiff_const.mul (contDiff_fst.pow 3)).smul hFG))

private lemma tendsto_of_isBigO_id {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {v : E} (hf : (fun h : ℝ ↦ f h - v) =O[𝓝 0] (fun h : ℝ ↦ h)) :
    Filter.Tendsto f (𝓝 0) (𝓝 v) := by
  obtain ⟨C, hC⟩ := hf.bound; rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hC, Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (by positivity : 0 < max C 1))]
    with h hh hhε
  rw [dist_eq_norm]
  have h1 : ‖f h - v‖ ≤ max C 1 * |h| :=
    hh.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg h))
  have h2 : |h| < ε / max C 1 := by simpa [Real.dist_0_eq_abs] using hhε
  exact h1.trans_lt (lt_of_lt_of_eq
    (mul_lt_mul_of_pos_left h2 (lt_of_lt_of_le zero_lt_one (le_max_right C 1)))
    (mul_div_cancel₀ ε (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right C 1)))))

private lemma ambient_stage_lip {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    (st : ForceGradientStage) (z₀ : Su3AmbientPhase Λ) :
    ∃ r > 0, ∃ L : ℝ, ∀ᶠ h : ℝ in 𝓝 0,
      ∀ u ∈ Metric.ball z₀ r, ∀ v ∈ Metric.ball z₀ r,
        ‖ambientFGStep B S st.b st.c h (ambientLinkUpdate (st.a * h) u) -
          ambientFGStep B S st.b st.c h (ambientLinkUpdate (st.a * h) v)‖ ≤ L * ‖u - v‖ := by
  let Φ : ℝ × Su3AmbientPhase Λ → Su3AmbientPhase Λ :=
    fun p ↦ ambientFGStep B S st.b st.c p.1 (ambientLinkUpdate (st.a * p.1) p.2)
  have hΦ : ContDiff ℝ 1 Φ := contDiff_ambientStage B hS st
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((hΦ.continuous_fderiv one_ne_zero).norm.continuousAt (x := (0, z₀))).eventually_lt
      tendsto_const_nhds (lt_add_one ‖fderiv ℝ Φ (0, z₀)‖))
  let L : ℝ := max 0 (‖fderiv ℝ Φ (0, z₀)‖ + 1)
  refine ⟨δ, hδ_pos, L, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh u hu v hv
  have hmem : ∀ w ∈ Metric.ball z₀ δ, (h, w) ∈ Metric.ball (0, z₀) δ := fun w hw ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hh, hw⟩
  have hmv : ‖Φ (h, u) - Φ (h, v)‖ ≤ L * ‖(h, u) - (h, v)‖ :=
    (convex_ball ((0 : ℝ), z₀) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ (hΦ.differentiable one_ne_zero) p)
      (fun p hp ↦ le_max_of_le_right (hδ hp).le) (hmem v hv) (hmem u hu)
  simpa [Φ, Prod.norm_mk, sub_self] using hmv

private lemma ambient_stage_close_of_isBigO {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    (st : ForceGradientStage) (w : LatticeLinks Λ × LatticeMomenta Λ)
    {u : ℝ → LatticeLinks Λ × LatticeMomenta Λ}
    (hu : (fun h : ℝ ↦ coePhase (u h) - coePhase w) =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦ coePhase (su3ForceGradientStep B S st.b st.c h (su3LinkUpdate (st.a * h) (u h))) -
      coePhase w) =O[𝓝 0] (fun h : ℝ ↦ h) := by
  let Φ : ℝ × Su3AmbientPhase Λ → Su3AmbientPhase Λ :=
    fun p ↦ ambientFGStep B S st.b st.c p.1 (ambientLinkUpdate (st.a * p.1) p.2)
  have hΦ : ContDiff ℝ 1 Φ := contDiff_ambientStage B hS st
  have hΦ0 : Φ (0, coePhase w) = coePhase w := by
    simp [Φ, ← coePhase_su3LinkUpdate, ← coePhase_su3ForceGradientStep]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((hΦ.continuous_fderiv one_ne_zero).norm.continuousAt (x := (0, coePhase w))).eventually_lt
      tendsto_const_nhds (lt_add_one ‖fderiv ℝ Φ (0, coePhase w)‖))
  have hball_u : ∀ᶠ h : ℝ in 𝓝 0, coePhase (u h) ∈ Metric.ball (coePhase w) δ :=
    (tendsto_of_isBigO_id hu).eventually (Metric.ball_mem_nhds _ hδ_pos)
  have hp_bigO : (fun h : ℝ ↦ (h, coePhase (u h)) - (0, coePhase w)) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    have hid : (fun h : ℝ ↦ (h, (0 : Su3AmbientPhase Λ))) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by simp [Prod.norm_mk])
    obtain ⟨D, hD⟩ := hu.bound
    have hsnd : (fun h : ℝ ↦ ((0 : ℝ), coePhase (u h) - coePhase w)) =O[𝓝 0] (fun h : ℝ ↦ h) :=
      Asymptotics.IsBigO.of_bound D
        (hD.mono fun h hh ↦ by simpa [Prod.norm_mk, max_eq_right (norm_nonneg _)] using hh)
    exact (hid.add hsnd).congr_left fun h ↦ by ext <;> simp
  obtain ⟨C₂, hC₂⟩ := hp_bigO.bound
  let C : ℝ := max 0 (‖fderiv ℝ Φ (0, coePhase w)‖ + 1)
  refine Asymptotics.IsBigO.of_bound (C * C₂) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos, hball_u, hC₂] with h hh hu_ball hc₂
  have hp : (h, coePhase (u h)) ∈ Metric.ball (0, coePhase w) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hh, hu_ball⟩
  have hmv : ‖Φ (h, coePhase (u h)) - Φ (0, coePhase w)‖ ≤
      C * ‖(h, coePhase (u h)) - (0, coePhase w)‖ :=
    (convex_ball ((0 : ℝ), coePhase w) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ (hΦ.differentiable one_ne_zero) p)
      (fun p hp' ↦ le_max_of_le_right (hδ hp').le) (Metric.mem_ball_self hδ_pos) hp
  rw [hΦ0] at hmv
  rw [coePhase_su3ForceGradientStep, coePhase_su3LinkUpdate]
  exact hmv.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc₂ (le_max_left _ _))

private lemma hessianFree_step_family_isBigO {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    {b c : ℝ} (hb : b ≠ 0) {U : ℝ → LatticeLinks Λ} (U₀ : LatticeLinks Λ)
    (hU : (fun h : ℝ ↦ coeLinks (U h) - coeLinks U₀) =O[𝓝 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦ -(b * h) • (ambientForce B S (coeLinks (su3LinkUpdate (-(2 * c * h ^ 2 / b))
          (U h, su3Force B S (U h))).1) - ambientForce B S (coeLinks (U h)) -
        (2 * c * h ^ 2 / b) • (-coeMomenta (su3ForceGradientTerm B S (U h))))) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 5) := by
  let α : ℝ → ℝ := fun h ↦ 2 * c * h ^ 2 / b
  let flow : ℝ × AmbientLinks Λ → AmbientLinks Λ :=
    fun p x ↦ NormedSpace.exp (p.1 • ambientForce B S p.2 x) * p.2 x
  have hflow : ContDiff ℝ 2 flow := contDiff_pi.mpr fun x ↦
    ((NormedSpace.contDiff_exp ℝ).comp (contDiff_fst.smul ((contDiff_apply ℝ _ x).comp
      ((contDiff_ambientForce B hS).comp contDiff_snd)))).mul
      ((contDiff_apply ℝ _ x).comp contDiff_snd)
  let G : ℝ × AmbientLinks Λ → AmbientLinks Λ := fun p ↦ ambientForce B S (flow p)
  have hG : ContDiff ℝ 2 G := (contDiff_ambientForce B hS).comp hflow
  obtain ⟨r, hr_pos, K, hK⟩ := norm_sub_sub_deriv_le_of_contDiff2_param hG (coeLinks U₀)
  have hU_ball : ∀ᶠ h : ℝ in 𝓝 0, coeLinks (U h) ∈ Metric.ball (coeLinks U₀) r :=
    (tendsto_of_isBigO_id hU).eventually (Metric.ball_mem_nhds _ hr_pos)
  have hα_ball : ∀ᶠ h : ℝ in 𝓝 0, α h ∈ Metric.ball (0 : ℝ) r := by
    have ht : Filter.Tendsto α (𝓝 0) (𝓝 0) :=
      by simpa [α] using (by fun_prop : ContinuousAt α 0).tendsto
    exact ht.eventually (Metric.ball_mem_nhds (0 : ℝ) hr_pos)
  have hGd : ∀ V : LatticeLinks Λ,
      fderiv ℝ G (0, coeLinks V) ((1 : ℝ), (0 : AmbientLinks Λ)) =
        -coeMomenta (su3ForceGradientTerm B S V) := fun V ↦ by
    have hd_f : HasDerivAt (fun t : ℝ ↦ G (t, coeLinks V))
        (fderiv ℝ G (0, coeLinks V) ((1 : ℝ), (0 : AmbientLinks Λ))) 0 := by
      simpa only [Function.comp_def, id_eq] using
        ((hG.differentiable (by decide) ((0 : ℝ), coeLinks V)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (coeLinks V))))
    have heq : (fun t : ℝ ↦ G (t, coeLinks V)) = (fun t : ℝ ↦
        ambientForce B S (coeLinks (su3LinkUpdate (-t) (V, su3Force B S V)).1)) := by
      funext t; dsimp [G, flow]; congr 1; funext x
      simp [coeLinks_apply, su3LinkUpdate_fst_coe, ambientForce]
    exact hd_f.unique (heq ▸ ambient_force_curve_hasDerivAt B hS V)
  have hrem : (fun h : ℝ ↦
      ambientForce B S (coeLinks (su3LinkUpdate (-α h) (U h, su3Force B S (U h))).1) -
      ambientForce B S (coeLinks (U h)) -
      α h • (-coeMomenta (su3ForceGradientTerm B S (U h)))) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 4) := by
    refine Asymptotics.IsBigO.of_bound (K * (2 * |c| / |b|) ^ 2) ?_
    filter_upwards [hα_ball, hU_ball] with h hα hUb
    have h1 := hK (α h) hα (coeLinks (U h)) hUb
    have hG0 : G (0, coeLinks (U h)) = ambientForce B S (coeLinks (U h)) := by
      dsimp [G, flow]; congr 1; funext x; simp [NormedSpace.exp_zero, coeLinks_apply]
    have hGt : G (α h, coeLinks (U h)) =
        ambientForce B S (coeLinks (su3LinkUpdate (-α h) (U h, su3Force B S (U h))).1) := by
      dsimp [G, flow]; congr 1; funext x
      simp [coeLinks_apply, su3LinkUpdate_fst_coe, ambientForce]
    rw [hGt, hG0, hGd] at h1
    have h4 : |h| ^ 4 = h ^ 4 := by
      calc |h| ^ 4 = (|h| ^ 2) ^ 2 := by ring
        _ = (h ^ 2) ^ 2 := by rw [sq_abs]
        _ = h ^ 4 := by ring
    refine h1.trans_eq ?_
    simp only [α, Real.norm_eq_abs, abs_pow, div_pow, mul_pow, sq_abs, h4]; ring
  have hlin : (fun h : ℝ ↦ -(b * h)) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    Asymptotics.IsBigO.of_bound |b| (Eventually.of_forall fun h ↦ by simp [Real.norm_eq_abs])
  exact (hlin.smul hrem).congr_right fun h ↦ by simp [smul_eq_mul]; ring

/-- Multi-stage $\mathcal{O}(h^5)$ equivalence between the repaired Hessian-free integrator
`su3HessianFreeIntegrator` and the exact force-gradient integrator `su3ForceGradientIntegrator` for
any $C^3$ gauge action $\mathcal{S}$ and any stage list satisfying $b_\ell \neq 0 \lor c_\ell = 0$.
-/
theorem su3HessianFreeIntegrator_sub_su3ForceGradientIntegrator_isBigO {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    {stages : List ForceGradientStage} (hbc : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    (fun h : ℝ ↦ coePhase (su3HessianFreeIntegrator B S stages h z) -
        coePhase (su3ForceGradientIntegrator B S stages h z)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  have hgen : ∀ (sts : List ForceGradientStage), (∀ st ∈ sts, st.b ≠ 0 ∨ st.c = 0) →
      ∀ (w : LatticeLinks Λ × LatticeMomenta Λ) (u₁ u₂ : ℝ → LatticeLinks Λ × LatticeMomenta Λ),
        (fun h : ℝ ↦ coePhase (u₁ h) - coePhase w) =O[𝓝 0] (fun h : ℝ ↦ h) →
        (fun h : ℝ ↦ coePhase (u₂ h) - coePhase w) =O[𝓝 0] (fun h : ℝ ↦ h) →
        (fun h : ℝ ↦ coePhase (u₁ h) - coePhase (u₂ h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) →
        (fun h : ℝ ↦ coePhase (su3HessianFreeIntegrator B S sts h (u₁ h)) -
          coePhase (su3ForceGradientIntegrator B S sts h (u₂ h))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    intro sts; induction sts with
    | nil =>
      intro _ _ _ _ _ _ hdiff
      simpa [su3HessianFreeIntegrator_nil, su3ForceGradientIntegrator_nil] using hdiff
    | cons st rest ih =>
      intro hsts w u₁ u₂ hu₁ hu₂ hdiff
      let v₁ : ℝ → LatticeLinks Λ × LatticeMomenta Λ :=
        fun h ↦ su3HessianFreeStep B S st.b st.c h (su3LinkUpdate (st.a * h) (u₁ h))
      let v₂ : ℝ → LatticeLinks Λ × LatticeMomenta Λ :=
        fun h ↦ su3ForceGradientStep B S st.b st.c h (su3LinkUpdate (st.a * h) (u₂ h))
      have hv_err : (fun h : ℝ ↦ coePhase (su3HessianFreeStep B S st.b st.c h
            (su3LinkUpdate (st.a * h) (u₁ h))) -
          coePhase (su3ForceGradientStep B S st.b st.c h
            (su3LinkUpdate (st.a * h) (u₁ h)))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
        rcases hsts st List.mem_cons_self with hb | hc
        · have hu₁_link : (fun h : ℝ ↦
              coeLinks (su3LinkUpdate (st.a * h) (u₁ h)).1 - coeLinks w.1) =O[𝓝 0]
                (fun h : ℝ ↦ h) := by
            obtain ⟨C, hC⟩ := (ambient_stage_close_of_isBigO B hS ⟨st.a, 0, 0⟩ w hu₁).bound
            refine Asymptotics.IsBigO.of_bound C (hC.mono fun h hh ↦ ?_)
            have hfst : (coePhase (su3ForceGradientStep B S 0 0 h
                (su3LinkUpdate (st.a * h) (u₁ h))) - coePhase w).1 =
                coeLinks (su3LinkUpdate (st.a * h) (u₁ h)).1 - coeLinks w.1 := by
              simp [coePhase_def, su3ForceGradientStep_def]
            exact (hfst ▸ norm_fst_le _).trans hh
          have hmul := hessianFree_step_family_isBigO B hS hb w.1 hu₁_link (c := st.c)
          rw [Asymptotics.isBigO_iff] at hmul; rcases hmul with ⟨C, hC⟩
          refine (Asymptotics.IsBigO.of_bound C (hC.mono fun h hh ↦ ?_)).congr_left
            (fun h ↦ (coePhase_hessianFree_diff_eq B S hb st.c h
              (su3LinkUpdate (st.a * h) (u₁ h))).symm)
          simpa only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] using hh
        · simp only [hc, su3HessianFreeStep_c_zero, su3ForceGradientStep_c_zero, sub_self]
          exact Asymptotics.isBigO_zero _ _
      have hv_lip : (fun h : ℝ ↦ coePhase (su3ForceGradientStep B S st.b st.c h
            (su3LinkUpdate (st.a * h) (u₁ h))) - coePhase (v₂ h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
        obtain ⟨r, hr_pos, L, hL⟩ := ambient_stage_lip B hS st (coePhase w)
        have hb1 := (tendsto_of_isBigO_id hu₁).eventually (Metric.ball_mem_nhds _ hr_pos)
        have hb2 := (tendsto_of_isBigO_id hu₂).eventually (Metric.ball_mem_nhds _ hr_pos)
        obtain ⟨C, hC⟩ := hdiff.bound
        refine Asymptotics.IsBigO.of_bound (max 0 L * C) ?_
        filter_upwards [hL, hb1, hb2, hC] with h hl h1 h2 hc
        simp only [v₂, coePhase_su3ForceGradientStep, coePhase_su3LinkUpdate]
        exact (hl _ h1 _ h2).trans ((mul_le_mul_of_nonneg_right (le_max_right 0 L)
          (norm_nonneg _)).trans (by simpa [mul_assoc] using
            mul_le_mul_of_nonneg_left hc (le_max_left 0 L)))
      have hv_diff : (fun h : ℝ ↦ coePhase (v₁ h) - coePhase (v₂ h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
        (hv_err.add hv_lip).congr_left fun h ↦ sub_add_sub_cancel _ _ _
      have hv₂ := ambient_stage_close_of_isBigO B hS st w hu₂
      have hv₁ : (fun h : ℝ ↦ coePhase (v₁ h) - coePhase w) =O[𝓝 0] (fun h : ℝ ↦ h) := by
        have h51 : (fun h : ℝ ↦ h ^ 5) =O[𝓝 0] (fun h : ℝ ↦ h) := by
          refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.mono
            (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun h hh ↦ ?_)
          have hab : |h| ≤ 1 := (by simpa using hh : |h| < 1).le
          calc ‖h ^ 5‖ = |h| * |h| ^ 4 := by simp [Real.norm_eq_abs, pow_succ']
            _ ≤ |h| * 1 ^ 4 := by gcongr
            _ = 1 * ‖h‖ := by simp [Real.norm_eq_abs]
        exact ((hv_diff.trans h51).add hv₂).congr_left fun h ↦ sub_add_sub_cancel _ _ _
      simpa only [su3HessianFreeIntegrator_cons, su3ForceGradientIntegrator_cons] using
        ih (fun s hs ↦ hsts s (List.mem_cons_of_mem st hs)) w v₁ v₂ hv₁ hv₂ hv_diff
  exact hgen stages hbc z (fun _ ↦ z) (fun _ ↦ z)
    (by simp only [sub_self]; exact Asymptotics.isBigO_zero _ _)
    (by simp only [sub_self]; exact Asymptotics.isBigO_zero _ _)
    (by simp only [sub_self]; exact Asymptotics.isBigO_zero _ _)

/-- General $\mathcal{O}(h^5)$ failure of the literal printed Hessian-free step
`su3HessianFreeStepPaper`: whenever $b \neq 0$, $c \neq 0$, and the exact force-gradient term
`su3ForceGradientTerm B S z.1` is nonzero, the difference between `su3HessianFreeStepPaper` and
`su3ForceGradientStep` is $\Theta(h^3)$ and cannot be $\mathcal{O}(h^5)$ as $h \to 0$. -/
theorem not_su3HessianFreeStepPaper_sub_exact_isBigO_of_ne_zero {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : ContDiff ℝ 3 S)
    {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) {z : LatticeLinks Λ × LatticeMomenta Λ}
    (hfg : su3ForceGradientTerm B S z.1 ≠ 0) :
    ¬ ((fun h : ℝ ↦ coePhase (su3HessianFreeStepPaper B S b c h z) -
        coePhase (su3ForceGradientStep B S b c h z)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5)) := by
  intro hbig5
  have hfg_ne : coeMomenta (su3ForceGradientTerm B S z.1) ≠ 0 := fun h0 ↦ hfg <| by
    ext x : 1; exact Subtype.ext (by simpa [coeMomenta_apply] using congrFun h0 x)
  have hnorm_pos : 0 < ‖coeMomenta (su3ForceGradientTerm B S z.1)‖ := norm_pos_iff.mpr hfg_ne
  have hrem : (fun h : ℝ ↦ ((0 : AmbientLinks Λ),
      -(4 * c * h ^ 3) • coeMomenta (su3ForceGradientTerm B S z.1))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    ((su3HessianFreeStepPaper_sub_exact_isBigO B hS hb c z).sub hbig5).neg_left.congr_left
      fun h ↦ by ext <;> simp
  have hdom : (fun h : ℝ ↦ -(4 * c * h ^ 3) • coeMomenta (su3ForceGradientTerm B S z.1)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 5) := by
    obtain ⟨C, hC⟩ := hrem.bound
    exact Asymptotics.IsBigO.of_bound C (hC.mono fun h hh ↦ by
      simpa only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] using hh)
  rw [Asymptotics.isBigO_iff] at hdom; rcases hdom with ⟨C, hC⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hC
  let M : ℝ := 4 * |c| * ‖coeMomenta (su3ForceGradientTerm B S z.1)‖
  have hM_pos : 0 < M := by positivity
  let h : ℝ := min (r / 2) (Real.sqrt (M / (max C 1 + 1)) / 2)
  have hh_pos : 0 < h := lt_min (half_pos hr_pos) (half_pos (Real.sqrt_pos.mpr (by positivity)))
  have hh_r : dist h 0 < r := by
    rw [Real.dist_0_eq_abs, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hbd := hr hh_r
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, Nat.abs_ofNat, abs_pow,
    Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hbd
  have hsq : h ^ 2 ≤ M / (max C 1 + 1) / 4 := by
    calc h ^ 2 ≤ (Real.sqrt (M / (max C 1 + 1)) / 2) ^ 2 :=
          pow_le_pow_left₀ hh_pos.le (min_le_right _ _) 2
      _ = M / (max C 1 + 1) / 4 := by rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hbd' : M * h ^ 3 ≤ (max C 1 + 1) * h ^ 5 := calc
    M * h ^ 3 = 4 * |c| * h ^ 3 * ‖coeMomenta (su3ForceGradientTerm B S z.1)‖ := by dsimp [M]; ring
    _ ≤ C * h ^ 5 := hbd
    _ ≤ (max C 1 + 1) * h ^ 5 := mul_le_mul_of_nonneg_right (by linarith [le_max_left C 1])
        (pow_nonneg hh_pos.le 5)
  have h5_lt : (max C 1 + 1) * h ^ 5 < M * h ^ 3 := calc
    (max C 1 + 1) * h ^ 5 = (max C 1 + 1) * h ^ 2 * h ^ 3 := by ring
    _ ≤ (max C 1 + 1) * (M / (max C 1 + 1) / 4) * h ^ 3 := by gcongr
    _ = (M / 4) * h ^ 3 := by field_simp
    _ < M * h ^ 3 := by nlinarith [pow_pos hh_pos 3]
  linarith

private noncomputable def wilsonSingleLinkCLM4D : AmbientLinks (Lattice4DLinks 1 1) →L[ℝ] ℝ :=
  (-2 : ℝ) • (Complex.reCLM.comp
    ({ toFun := fun U ↦ U ((0, 0, 0, 0), 0) 0 0
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ by simp
       cont := by
         have h1 : Continuous fun U : AmbientLinks (Lattice4DLinks 1 1) ↦
             U ((0, 0, 0, 0), 0) 0 0 := by fun_prop
         exact h1 } : AmbientLinks (Lattice4DLinks 1 1) →L[ℝ] ℂ))

private lemma wilsonSingleLinkCLM4D_apply (U : AmbientLinks (Lattice4DLinks 1 1)) :
    wilsonSingleLinkCLM4D U = -2 * (U ((0, 0, 0, 0), 0) 0 0).re := rfl

/-- Explicit non-degenerate 4D periodic lattice (`Lattice4DLinks 1 1`) counterexample disproving the
$\mathcal{O}(h^5)$ error claim in Appendix A, Eq., lines 92–101,
for the literal printed Hessian-free step `su3HessianFreeStepPaper`: on the genuine smooth Wilson
single-link gauge action $S(U) = -2\,\mathrm{Re}(U_{x_0,0;0,0})$ and $\mathrm{SU}(3)$ link
configuration $U_{x} = \mathrm{su2RotLink}(3/5, 4/5)$, the exact force-gradient term is nonzero,
so `su3HessianFreeStepPaper` cannot agree with `su3ForceGradientStep` to $\mathcal{O}(h^5)$ for
any nonzero $b, c$. -/
theorem not_su3HessianFreeStepPaper_sub_exact_isBigO_pow_five
    {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    let U₀ : LatticeLinks (Lattice4DLinks 1 1) :=
      fun _ ↦ su2RotLink (3 / 5) (4 / 5) (by norm_num)
    let P₀ : LatticeMomenta (Lattice4DLinks 1 1) := 0
    ¬ ((fun h : ℝ ↦ coePhase (su3HessianFreeStepPaper gellMannAntiHermitianBasis
          (fun U ↦ -2 * (U ((0, 0, 0, 0), 0) 0 0).re) b c h (U₀, P₀)) -
        coePhase (su3ForceGradientStep gellMannAntiHermitianBasis
          (fun U ↦ -2 * (U ((0, 0, 0, 0), 0) 0 0).re) b c h (U₀, P₀)))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5)) := by
  intro U₀ P₀
  let x₀ : Lattice4DLinks 1 1 := ((0, 0, 0, 0), 0)
  let S : AmbientLinks (Lattice4DLinks 1 1) → ℝ := fun U ↦ -2 * (U x₀ 0 0).re
  have hS_eq : S = ⇑wilsonSingleLinkCLM4D := funext fun U ↦ (wilsonSingleLinkCLM4D_apply U).symm
  have hS : ContDiff ℝ 3 S := by rw [hS_eq]; exact wilsonSingleLinkCLM4D.contDiff
  have hderiv : ∀ (V : AmbientLinks (Lattice4DLinks 1 1)) (y : Lattice4DLinks 1 1) (j : Fin 8),
      lieDerivLink gellMannAntiHermitianBasis S V y j = if y = x₀ then
        (-2 : ℝ) * ((-(gellMannAntiHermitianBasis.T j : Matrix (Fin 3) (Fin 3) ℂ) * V x₀) 0 0).re
      else 0 := fun V y j ↦ by
    rw [lieDerivLink_def, hS_eq, wilsonSingleLinkCLM4D.fderiv, wilsonSingleLinkCLM4D_apply]
    by_cases hy : y = x₀
    · subst hy; simp [x₀]
    · have hne : ((0, 0, 0, 0), (0 : Fin 4)) ≠ y := fun h ↦ hy h.symm
      rw [Function.update_of_ne hne]
      simp [hy]
  have hcoord0 : su3Coord gellMannAntiHermitianBasis
      (su3ForceGradientTerm gellMannAntiHermitianBasis S U₀ x₀) 0 ≠ 0 := by
    rw [su3ForceGradientTerm_apply]
    simp only [su3Coord_def]
    push_cast
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      gellMannAntiHermitianBasis.traceBilinForm_T, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hL0 : ∀ j : Fin 8,
        lieDerivLink gellMannAntiHermitianBasis S (coeLinks U₀) x₀ j =
          if j = 0 then (4 * Real.sqrt 2 / 5 : ℝ) else 0 := fun j ↦ by
      rw [hderiv _ x₀ j]
      simp only [ite_true, coeLinks_apply, U₀, su2RotLink_coe]
      rw [re_neg_gellMannT_mul_su2RotMat_zero_zero]; split_ifs <;> ring
    have hD0 : lieDerivLink gellMannAntiHermitianBasis
        (fun V ↦ lieDerivLink gellMannAntiHermitianBasis S V x₀ 0)
        (coeLinks U₀) x₀ 0 = (3 / 5 : ℝ) := by
      have heq : (fun V ↦ lieDerivLink gellMannAntiHermitianBasis S V x₀ 0) = fun V ↦ (-2 : ℝ) *
          ((-(gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) * V x₀) 0 0).re := by
        funext V; simp [hderiv V x₀ 0]
      let L : AmbientLinks (Lattice4DLinks 1 1) →L[ℝ] ℝ :=
        (-2 : ℝ) • (Complex.reCLM.comp
          ({ toFun := fun V ↦ (-(gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) *
                V x₀) 0 0
             map_add' := fun V W ↦ by simp [Matrix.mul_add]; abel
             map_smul' := fun r V ↦ by simp
             cont := by
               have hc : Continuous fun V : AmbientLinks (Lattice4DLinks 1 1) ↦
                   (-(gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) * V x₀) 0 0 := by
                 simp only [Matrix.mul_apply, Fin.sum_univ_three]; fun_prop
               exact hc } : AmbientLinks (Lattice4DLinks 1 1) →L[ℝ] ℂ))
      have hL_eq : (fun V : AmbientLinks (Lattice4DLinks 1 1) ↦ (-2 : ℝ) *
          ((-(gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) * V x₀) 0 0).re) =
          ⇑L := rfl
      rw [heq, lieDerivLink_def, hL_eq, L.fderiv]
      change (-2 : ℝ) * ((-(gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) *
        (Function.update (0 : AmbientLinks (Lattice4DLinks 1 1)) x₀
          (-(gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) * coeLinks U₀ x₀)) x₀)
          0 0).re = _
      simp only [Function.update_self, coeLinks_apply, U₀, su2RotLink_coe]
      rw [re_neg_gellMannT_zero_sq_mul_su2RotMat_zero_zero]; ring
    rw [Finset.sum_eq_single x₀]
    · simp_rw [hL0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hD0]
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    · intro y _ hy; simp [hderiv _ y, hy]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  have hfg_ne : su3ForceGradientTerm gellMannAntiHermitianBasis S U₀ ≠ 0 := fun h0 ↦ by
    apply hcoord0; rw [h0, Pi.zero_apply, su3Coord_zero]
  exact not_su3HessianFreeStepPaper_sub_exact_isBigO_of_ne_zero gellMannAntiHermitianBasis hS hb hc
    hfg_ne

end Papers.arxiv_2506_08813
