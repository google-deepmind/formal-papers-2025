module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Garcia, Nicole LoGiudice, Robert
   Parker, Russell Bent, "Transient Stability-Constrained OPF: Neural Network Surrogate Models
   and Pricing Stability", arXiv:2502.01844 (v1), https://arxiv.org/abs/2502.01844v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2502_01844.PricingAndIncentives

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-!
# Smooth Nonlinear Programming Bridge for TSC-OPF (`arXiv:2502.01844`, Section II-A & III-A)

Bridges the smooth-transmission TSC-OPF formulation (`SmoothTransmissionSpec`,
`polarAcTransmissionSpec`, `IsSmoothTscOpfKktPoint`) of Garcia, LoGiudice, Parker, and Bent
(`arXiv:2502.01844`) to `Optimization.NonlinearProgram` and
`Optimization.NonlinearProgram.IsKKTPoint` from
`PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`:

1. **`SmoothTscOpfState` and `toNonlinearProgram`**: packs the primal decision vector
   `(g, r, h, p, q, u)` together with all nodal balance, reserve headroom, transmission equality,
   stability, generator box/nonnegativity, and transmission inequality constraints into an
   `Optimization.NonlinearProgram`.
2. **Primal feasibility equivalence (`isFeasible_toNonlinearProgram_iff`)**: proves exact
   equivalence between existential feasibility of `toNonlinearProgram` and
   `TscOpfProblem.IsTscOpfFeasible`.
3. **KKT equivalence away from reserve kinks (`isSmoothTscOpfKktPoint_iff_nlpIsKKTPoint`)**:
   proves exact equivalence between `IsSmoothTscOpfKktPoint` and
   `Optimization.NonlinearProgram.IsKKTPoint` whenever `hMax_j ≠ gMax_j - g_j` and the objective and
   constraints are differentiable.

## Main declarations

- `Papers.arxiv_2502_01844.SmoothTscOpfState`,
  `Papers.arxiv_2502_01844.toNonlinearProgram`,
  `Papers.arxiv_2502_01844.isFeasible_toNonlinearProgram_iff`,
  `Papers.arxiv_2502_01844.isSmoothTscOpfKktPoint_iff_nlpIsKKTPoint`.

## Source correspondence

- `Main.tex` (`arXiv:2502.01844`):
  - Section II-A and Section
    III-A: smooth nonlinear programming representation of TSC-OPF and KKT
    optimality conditions away from the kink `h̄_j = ḡ_j - g_j`.

## Formalization Notes

None.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2502_01844

/-- Ambient Euclidean/Pi variable space `(g, r, h, p, q, u)` for smooth-transmission TSC-OPF. -/
abbrev SmoothTscOpfState (n m nAux : ℕ) : Type :=
  (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin nAux → ℝ)

private lemma diffAt_comp_of_eq {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : DifferentiableAt ℝ g y) (hf : DifferentiableAt ℝ f x) (hy : f x = y) :
    DifferentiableAt ℝ (fun t ↦ g (f t)) x := by
  subst hy
  exact hg.comp x hf

/-- Smooth nonlinear program encoding Section II-A Eq. (1) together with `SmoothTransmissionSpec`
on `SmoothTscOpfState n m nAux`. -/
noncomputable def toNonlinearProgram {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq) :
    Optimization.NonlinearProgram (SmoothTscOpfState n m nAux)
      (Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq)
      (Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq) where
  obj x := prob.totalCost x.1 x.2.1
  eqCon idx x := match idx with
    | Sum.inl i => (prob.genBusMat *ᵥ x.1) i - prob.pLoad i - x.2.2.2.1 i
    | Sum.inr (Sum.inl i) => (prob.genBusMat *ᵥ x.2.1) i - prob.qLoad i - x.2.2.2.2.1 i
    | Sum.inr (Sum.inr (Sum.inl j)) =>
        x.2.2.1 j - min (prob.units j).hMax ((prob.units j).gMax - x.1 j)
    | Sum.inr (Sum.inr (Sum.inr k)) =>
        trans.eqCon k x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  ineqCon idx x := match idx with
    | Sum.inl rIdx =>
        prob.stabilityMap x.1 prob.pLoad x.2.1 prob.qLoad (prob.zoneMat *ᵥ x.2.2.1)
          x.2.2.2.1 rIdx - prob.threshold rIdx
    | Sum.inr (Sum.inl j) => x.1 j - (prob.units j).gMin
    | Sum.inr (Sum.inr (Sum.inl j)) => (prob.units j).gMax - x.1 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => x.2.1 j - (prob.units j).rMin
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => (prob.units j).rMax - x.2.1 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => x.2.2.1 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))) =>
        trans.ineqCon l x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

/-- Definitional unfolding of `toNonlinearProgram`. -/
theorem toNonlinearProgram_def {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq) :
    toNonlinearProgram prob trans =
      { obj := fun x ↦ prob.totalCost x.1 x.2.1
        eqCon := fun idx x ↦ match idx with
          | Sum.inl i => (prob.genBusMat *ᵥ x.1) i - prob.pLoad i - x.2.2.2.1 i
          | Sum.inr (Sum.inl i) => (prob.genBusMat *ᵥ x.2.1) i - prob.qLoad i - x.2.2.2.2.1 i
          | Sum.inr (Sum.inr (Sum.inl j)) =>
              x.2.2.1 j - min (prob.units j).hMax ((prob.units j).gMax - x.1 j)
          | Sum.inr (Sum.inr (Sum.inr k)) =>
              trans.eqCon k x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
        ineqCon := fun idx x ↦ match idx with
          | Sum.inl rIdx =>
              prob.stabilityMap x.1 prob.pLoad x.2.1 prob.qLoad (prob.zoneMat *ᵥ x.2.2.1)
                x.2.2.2.1 rIdx - prob.threshold rIdx
          | Sum.inr (Sum.inl j) => x.1 j - (prob.units j).gMin
          | Sum.inr (Sum.inr (Sum.inl j)) => (prob.units j).gMax - x.1 j
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => x.2.1 j - (prob.units j).rMin
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => (prob.units j).rMax - x.2.1 j
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => x.2.2.1 j
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))) =>
              trans.ineqCon l x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 } := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).obj`. -/
theorem toNonlinearProgram_obj {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq) :
    (toNonlinearProgram prob trans).obj = fun x ↦ prob.totalCost x.1 x.2.1 := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).eqCon` on real-power balance at bus `i`. -/
theorem toNonlinearProgram_eqCon_p {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (i : Fin n) :
    (toNonlinearProgram prob trans).eqCon (Sum.inl i) = fun x ↦
      (∑ j : Fin m, prob.genBusMat i j * x.1 j) - prob.pLoad i - x.2.2.2.1 i := by
  funext x
  show (toNonlinearProgram prob trans).eqCon (Sum.inl i) x = _
  simp [toNonlinearProgram, Matrix.mulVec, dotProduct]

/-- Unfolding of `(toNonlinearProgram prob trans).eqCon` on reactive-power balance at bus `i`. -/
theorem toNonlinearProgram_eqCon_q {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (i : Fin n) :
    (toNonlinearProgram prob trans).eqCon (Sum.inr (Sum.inl i)) = fun x ↦
      (∑ j : Fin m, prob.genBusMat i j * x.2.1 j) - prob.qLoad i - x.2.2.2.2.1 i := by
  funext x
  show (toNonlinearProgram prob trans).eqCon (Sum.inr (Sum.inl i)) x = _
  simp [toNonlinearProgram, Matrix.mulVec, dotProduct]

/-- Unfolding of `(toNonlinearProgram prob trans).eqCon` on reserve headroom of unit `j`. -/
theorem toNonlinearProgram_eqCon_h {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (j : Fin m) :
    (toNonlinearProgram prob trans).eqCon (Sum.inr (Sum.inr (Sum.inl j))) = fun x ↦
      x.2.2.1 j - min (prob.units j).hMax ((prob.units j).gMax - x.1 j) := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).eqCon` on transmission equality `k`. -/
theorem toNonlinearProgram_eqCon_trans {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (k : Fin nEq) :
    (toNonlinearProgram prob trans).eqCon (Sum.inr (Sum.inr (Sum.inr k))) = fun x ↦
      trans.eqCon k x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).ineqCon` on stability constraint `rIdx`. -/
theorem toNonlinearProgram_ineqCon_stab {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (rIdx : Fin ρ) :
    (toNonlinearProgram prob trans).ineqCon (Sum.inl rIdx) = fun x ↦
      prob.stabilityMap x.1 prob.pLoad x.2.1 prob.qLoad (prob.zoneMat *ᵥ x.2.2.1)
        x.2.2.2.1 rIdx - prob.threshold rIdx := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).ineqCon` on lower real generation bound `j`. -/
theorem toNonlinearProgram_ineqCon_gMin {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (j : Fin m) :
    (toNonlinearProgram prob trans).ineqCon (Sum.inr (Sum.inl j)) = fun x ↦
      x.1 j - (prob.units j).gMin := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).ineqCon` on upper real generation bound `j`. -/
theorem toNonlinearProgram_ineqCon_gMax {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (j : Fin m) :
    (toNonlinearProgram prob trans).ineqCon (Sum.inr (Sum.inr (Sum.inl j))) = fun x ↦
      (prob.units j).gMax - x.1 j := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).ineqCon` on lower reactive bound `j`. -/
theorem toNonlinearProgram_ineqCon_rMin {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (j : Fin m) :
    (toNonlinearProgram prob trans).ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = fun x ↦
      x.2.1 j - (prob.units j).rMin := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).ineqCon` on upper reactive bound `j`. -/
theorem toNonlinearProgram_ineqCon_rMax {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (j : Fin m) :
    (toNonlinearProgram prob trans).ineqCon
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = fun x ↦
      (prob.units j).rMax - x.2.1 j := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).ineqCon` on nonnegativity of reserve `j`. -/
theorem toNonlinearProgram_ineqCon_hMin {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (j : Fin m) :
    (toNonlinearProgram prob trans).ineqCon
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) = fun x ↦
      x.2.2.1 j := by rfl

/-- Unfolding of `(toNonlinearProgram prob trans).ineqCon` on transmission inequality `l`. -/
theorem toNonlinearProgram_ineqCon_trans {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (l : Fin nIneq) :
    (toNonlinearProgram prob trans).ineqCon
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) = fun x ↦
      trans.ineqCon l x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by rfl

/-- Primal feasibility in `toNonlinearProgram prob trans` coincides with TSC-OPF feasibility
when `prob.transmissionSet = trans.feasibleSet`. -/
theorem isFeasible_toNonlinearProgram_iff {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (htrans : prob.transmissionSet = trans.feasibleSet)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    (∃ u : Fin nAux → ℝ, (toNonlinearProgram prob trans).IsFeasible (g, r, h, p, q, u)) ↔
      prob.IsTscOpfFeasible g r h p q := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, TscOpfProblem.isTscOpfFeasible_iff,
    TscOpfProblem.isAcOpfFeasible_iff, htrans, SmoothTransmissionSpec.feasibleSet_def]
  constructor
  · rintro ⟨u, heq, hineq⟩
    refine ⟨⟨?_, ?_, fun j ↦ ?_, ⟨u, fun k ↦ ?_, fun l ↦ ?_⟩⟩, fun rIdx ↦ ?_⟩
    · ext i; have h1 := heq (Sum.inl i); simp [toNonlinearProgram] at h1 ⊢; linarith
    · ext i; have h1 := heq (Sum.inr (Sum.inl i)); simp [toNonlinearProgram] at h1 ⊢; linarith
    · rw [GeneratorUnit.mem_genFeasibleSet_iff]
      refine ⟨sub_nonneg.mp (hineq (Sum.inr (Sum.inl j))),
        sub_nonneg.mp (hineq (Sum.inr (Sum.inr (Sum.inl j)))),
        sub_nonneg.mp (hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))),
        sub_nonneg.mp (hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))),
        hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))),
        sub_eq_zero.mp (heq (Sum.inr (Sum.inr (Sum.inl j))))⟩
    · simpa [toNonlinearProgram] using heq (Sum.inr (Sum.inr (Sum.inr k)))
    · simpa [toNonlinearProgram] using
        hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
    · simpa [toNonlinearProgram] using sub_nonneg.mp (hineq (Sum.inl rIdx))
  · rintro ⟨⟨hp, hq, hgen, ⟨u, heqT, hineqT⟩⟩, hstab⟩
    refine ⟨u, ?_, ?_⟩
    · rintro (i | i | j | k)
      · have h1 := congrFun hp i; simp [toNonlinearProgram] at h1 ⊢; linarith
      · have h1 := congrFun hq i; simp [toNonlinearProgram] at h1 ⊢; linarith
      · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
        exact sub_eq_zero.mpr hj.2.2.2.2.2
      · exact heqT k
    · rintro (rIdx | j | j | j | j | j | l)
      · exact sub_nonneg.mpr (hstab rIdx)
      · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
        exact sub_nonneg.mpr hj.1
      · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
        exact sub_nonneg.mpr hj.2.1
      · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
        exact sub_nonneg.mpr hj.2.2.1
      · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
        exact sub_nonneg.mpr hj.2.2.2.1
      · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
        exact hj.2.2.2.2.1
      · exact hineqT l

private lemma deriv_sum_update_pi {κ : ℕ} (F : Fin κ → ℝ → ℝ) (v : Fin κ → ℝ) (j : Fin κ) :
    deriv (fun t : ℝ ↦
      ∑ j' : Fin κ, F j' ((v + t • (Pi.single j (1 : ℝ) : Fin κ → ℝ)) j')) 0 =
      deriv (fun t : ℝ ↦ F j (v j + t)) 0 := by
  have hfun : (fun t : ℝ ↦
      ∑ j' : Fin κ, F j' ((v + t • (Pi.single j (1 : ℝ) : Fin κ → ℝ)) j')) =
      fun t : ℝ ↦ F j (v j + t) + ∑ j' ∈ Finset.univ.erase j, F j' (v j') := by
    ext t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj')]
  rw [hfun, deriv_add_const]

/-- Equivalence between `Optimization.NonlinearProgram.IsKKTPoint` for `toNonlinearProgram` and
`IsSmoothTscOpfKktPoint` away from reserve kinks (`∀ j, hMax_j ≠ gMax_j - g_j`) when the objective
and constraints are differentiable. -/
theorem isSmoothTscOpfKktPoint_iff_nlpIsKKTPoint {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (htrans : prob.transmissionSet = trans.feasibleSet)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {u : Fin nAux → ℝ}
    (hkink : ∀ j : Fin m, (prob.units j).hMax ≠ (prob.units j).gMax - g j)
    (hdiff : DifferentiableAt ℝ (toNonlinearProgram prob trans).obj (g, r, h, p, q, u))
    (hdiffEq : ∀ idx,
      DifferentiableAt ℝ ((toNonlinearProgram prob trans).eqCon idx) (g, r, h, p, q, u))
    (hdiffIneq : ∀ idx,
      DifferentiableAt ℝ ((toNonlinearProgram prob trans).ineqCon idx) (g, r, h, p, q, u)) :
    (∃ mult : TscOpfKktMultipliers n m ρ, ∃ (tauEq : Fin nEq → ℝ) (tauIneq : Fin nIneq → ℝ),
        IsSmoothTscOpfKktPoint prob trans g r h p q u mult tauEq tauIneq) ↔
      ∃ μ lam, (toNonlinearProgram prob trans).IsKKTPoint (g, r, h, p, q, u) μ lam := by
  classical
  let x : SmoothTscOpfState n m nAux := (g, r, h, p, q, u)
  let P := toNonlinearProgram prob trans
  let eG : Fin m → SmoothTscOpfState n m nAux := fun j ↦ (Pi.single j 1, 0, 0, 0, 0, 0)
  let eR : Fin m → SmoothTscOpfState n m nAux := fun j ↦ (0, Pi.single j 1, 0, 0, 0, 0)
  let eH : Fin m → SmoothTscOpfState n m nAux := fun j ↦ (0, 0, Pi.single j 1, 0, 0, 0)
  let eP : Fin n → SmoothTscOpfState n m nAux := fun i ↦ (0, 0, 0, Pi.single i 1, 0, 0)
  let eQ : Fin n → SmoothTscOpfState n m nAux := fun i ↦ (0, 0, 0, 0, Pi.single i 1, 0)
  let eU : Fin nAux → SmoothTscOpfState n m nAux := fun s ↦ (0, 0, 0, 0, 0, Pi.single s 1)
  have hfderiv_zero_iff : ∀ L' : StrongDual ℝ (SmoothTscOpfState n m nAux),
      L' = 0 ↔ (∀ j, L' (eG j) = 0) ∧ (∀ j, L' (eR j) = 0) ∧ (∀ j, L' (eH j) = 0) ∧
        (∀ i, L' (eP i) = 0) ∧ (∀ i, L' (eQ i) = 0) ∧ (∀ s, L' (eU s) = 0) := by
    intro L'
    refine ⟨fun h0 ↦ by simp [h0], fun ⟨hG, hR, hH, hP, hQ, hU⟩ ↦ ?_⟩
    apply ContinuousLinearMap.ext
    rintro ⟨dg, dr, dh, dp, dq, du⟩
    have hdecomp : (dg, dr, dh, dp, dq, du) =
        (∑ j, dg j • eG j) + (∑ j, dr j • eR j) + (∑ j, dh j • eH j) +
        (∑ i, dp i • eP i) + (∑ i, dq i • eQ i) + (∑ s, du s • eU s) := by
      simp only [eG, eR, eH, eP, eQ, eU]
      refine Prod.ext (by ext j; simp [Prod.fst_sum, Pi.single_apply])
        (Prod.ext (by ext j; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])
        (Prod.ext (by ext j; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])
        (Prod.ext (by ext i; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])
        (Prod.ext (by ext i; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])
                  (by ext s; simp [Prod.snd_sum, Pi.single_apply])))))
    rw [hdecomp, map_add, map_add, map_add, map_add, map_add,
      map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
    simp [map_smul, hG, hR, hH, hP, hQ, hU]
  have hderiv_dir : ∀ (F : SmoothTscOpfState n m nAux → ℝ) (v : SmoothTscOpfState n m nAux),
      DifferentiableAt ℝ F x →
      fderiv ℝ F x v = deriv (fun t : ℝ ↦ F (x + t • v)) 0 := by
    intro F v hF
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hx0 : x = x + (0 : ℝ) • v := by simp
    exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hx0).deriv.symm
  have hstat_eval :
      ∀ (μ : Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq → ℝ)
        (lam : Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq → ℝ)
        (v : SmoothTscOpfState n m nAux),
      (fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x)) v =
      deriv (fun t : ℝ ↦ P.obj (x + t • v)) 0 -
      (∑ i, μ i * deriv (fun t : ℝ ↦ P.eqCon i (x + t • v)) 0) -
      (∑ j, lam j * deriv (fun t : ℝ ↦ P.ineqCon j (x + t • v)) 0) := by
    intro μ lam v
    simp only [sub_apply, FunLike.coe_sum, smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hderiv_dir _ v hdiff]
    refine congrArg₂ Sub.sub (congrArg₂ Sub.sub rfl ?_) ?_
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hderiv_dir _ v (hdiffEq i)]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hderiv_dir _ v (hdiffIneq j)]
  have hupd_eq : ∀ {κ : ℕ} (w : Fin κ → ℝ) (j : Fin κ) (t : ℝ),
      w + t • Pi.single j (1 : ℝ) = Function.update w j (w j + t) := by
    intro κ w j t; ext j'; by_cases hj : j' = j <;> simp [hj]
  have hshift_deriv : ∀ (F : ℝ → ℝ) (a : ℝ), deriv (fun t : ℝ ↦ F (a + t)) 0 = deriv F a := by
    intro F a
    simpa using deriv_comp_const_add F a 0
  have hSG :
      ∀ (μ : Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq → ℝ)
        (lam : Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq → ℝ) (j : Fin m),
      (fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j', lam j' • fderiv ℝ (P.ineqCon j') x)) (eG j) =
        partialCostG (prob.units j).cost (g j) (r j) -
        (prob.genBusMatᵀ *ᵥ fun i ↦ μ (Sum.inl i)) j -
        (∑ rIdx, lam (Sum.inl rIdx) *
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
        lam (Sum.inr (Sum.inl j)) + lam (Sum.inr (Sum.inr (Sum.inl j))) -
        μ (Sum.inr (Sum.inr (Sum.inl j))) *
          (if (prob.units j).hMax < (prob.units j).gMax - g j then 0 else 1) := by
    intro μ lam j
    rw [hstat_eval μ lam (eG j)]
    have hobj : deriv (fun t : ℝ ↦ P.obj (x + t • eG j)) 0 =
        partialCostG (prob.units j).cost (g j) (r j) := by
      simp only [P, toNonlinearProgram, x, eG, TscOpfProblem.totalCost_apply, Prod.mk_add_mk,
        add_zero, Prod.smul_mk, smul_zero]
      rw [deriv_sum_update_pi (fun j' s ↦ (prob.units j').cost s (r j')) g j,
        hshift_deriv (fun s : ℝ ↦ (prob.units j).cost s (r j)) (g j), partialCostG_def]
    have heq1 : (∑ i : Fin n, μ (Sum.inl i) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inl i) (x + t • eG j)) 0) =
        (prob.genBusMatᵀ *ᵥ fun i ↦ μ (Sum.inl i)) j := by
      simp only [P, toNonlinearProgram, x, eG, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      have hterm : ∀ i : Fin n,
          deriv (fun t : ℝ ↦
            (prob.genBusMat *ᵥ (g + t • (Pi.single j (1 : ℝ) : Fin m → ℝ))) i -
              prob.pLoad i - p i) 0 =
          prob.genBusMat i j := fun i ↦ by
        have hmv : (fun t : ℝ ↦
            (prob.genBusMat *ᵥ (g + t • (Pi.single j (1 : ℝ) : Fin m → ℝ))) i -
              prob.pLoad i - p i) =
            fun t : ℝ ↦ ((prob.genBusMat *ᵥ g) i - prob.pLoad i - p i) +
              prob.genBusMat i j * t := by
          ext t
          simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib]
          have hsingle : (∑ x : Fin m, prob.genBusMat i x *
              (t * (Pi.single j (1 : ℝ) : Fin m → ℝ) x)) = prob.genBusMat i j * t := by
            rw [Finset.sum_eq_single j]
            · simp [mul_comm]
            · intro j' _ hj'
              simp [hj']
            · intro hmem
              exact (hmem (Finset.mem_univ j)).elim
          rw [hsingle]
          ring
        rw [hmv]
        simp
      simp_rw [hterm]
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have heq3 : (∑ j' : Fin m, μ (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eG j)) 0) =
        μ (Sum.inr (Sum.inr (Sum.inl j))) *
          (if (prob.units j).hMax < (prob.units j).gMax - g j then 0 else 1) := by
      simp only [P, toNonlinearProgram, x, eG, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      have hterm : ∀ j' : Fin m,
          deriv (fun t : ℝ ↦ h j' - min (prob.units j').hMax
            ((prob.units j').gMax - (g + t • (Pi.single j (1 : ℝ) : Fin m → ℝ)) j')) 0 =
          if j' = j then
            (if (prob.units j).hMax < (prob.units j).gMax - g j then 0 else 1) else 0 := by
        intro j'
        by_cases hj' : j' = j
        · subst hj'
          simp only [↓reduceIte]
          have hpi : ∀ t : ℝ, (g + t • (Pi.single j' (1 : ℝ) : Fin m → ℝ)) j' = g j' + t :=
            fun t ↦ by simp
          simp_rw [hpi]
          rcases lt_or_gt_of_ne (hkink j') with hlt | hgt
          · simp only [hlt, ↓reduceIte]
            have hevt : (fun t : ℝ ↦ h j' - min (prob.units j').hMax
                ((prob.units j').gMax - (g j' + t))) =ᶠ[nhds 0]
                fun _ ↦ h j' - (prob.units j').hMax := by
              have hc : Continuous (fun t : ℝ ↦ (prob.units j').gMax - (g j' + t)) := by fun_prop
              filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds (by simpa using hlt)] with t ht
              rw [min_eq_left ht.le]
            exact hevt.deriv_eq.trans (deriv_const 0 _)
          · have hnot : ¬ (prob.units j').hMax < (prob.units j').gMax - g j' := not_lt.mpr hgt.le
            simp only [hnot, ↓reduceIte]
            have hevt : (fun t : ℝ ↦ h j' - min (prob.units j').hMax
                ((prob.units j').gMax - (g j' + t))) =ᶠ[nhds 0]
                fun t : ℝ ↦ h j' - ((prob.units j').gMax - (g j' + t)) := by
              have hc : Continuous (fun t : ℝ ↦ (prob.units j').gMax - (g j' + t)) := by fun_prop
              filter_upwards [(isOpen_Iio.preimage hc).mem_nhds (by simpa using hgt)] with t ht
              rw [min_eq_right ht.le]
            have hlin : (fun t : ℝ ↦ h j' - ((prob.units j').gMax - (g j' + t))) =
                fun t : ℝ ↦ (h j' - (prob.units j').gMax + g j') + t := by
              ext t; ring
            rw [hevt.deriv_eq, hlin, deriv_const_add, deriv_id'']
        · simp [hj']
      simp_rw [hterm]
      simp
    have hin1 : (∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inl rIdx) (x + t • eG j)) 0) =
        ∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j := by
      refine Finset.sum_congr rfl fun rIdx _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eG, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      rw [deriv_sub_const]
      rw [hshift_deriv (fun s : ℝ ↦ prob.stabilityMap (Function.update g j s)
        prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx) (g j), partialG_def]
    have hin2 : (∑ j' : Fin m, lam (Sum.inr (Sum.inl j')) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inl j')) (x + t • eG j)) 0) =
        lam (Sum.inr (Sum.inl j)) := by
      have hterm : ∀ j' : Fin m,
          deriv (fun t : ℝ ↦ (g + t • (Pi.single j (1 : ℝ) : Fin m → ℝ)) j' -
            (prob.units j').gMin) 0 =
          if j' = j then 1 else 0 := fun j' ↦ by
        by_cases hj' : j' = j
        · subst hj'; simp
        · simp [hj']
      simp only [P, toNonlinearProgram, x, eG, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hterm]
      simp
    have hin3 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eG j)) 0) =
        -lam (Sum.inr (Sum.inr (Sum.inl j))) := by
      have hterm : ∀ j' : Fin m,
          deriv (fun t : ℝ ↦ (prob.units j').gMax -
            (g + t • (Pi.single j (1 : ℝ) : Fin m → ℝ)) j') 0 =
          if j' = j then -1 else 0 := fun j' ↦ by
        by_cases hj' : j' = j
        · subst hj'; simp
        · simp [hj']
      simp only [P, toNonlinearProgram, x, eG, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hterm]
      simp
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have heq2 : (∑ i : Fin n, μ (Sum.inr (Sum.inl i)) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inl i)) (x + t • eG j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eG]
    have heq4 : (∑ k : Fin nEq, μ (Sum.inr (Sum.inr (Sum.inr k))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inr k))) (x + t • eG j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eG]
    have hin4 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) (x + t • eG j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eG]
    have hin5 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))
            (x + t • eG j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eG]
    have hin6 : (∑ j' : Fin m,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))))
            (x + t • eG j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eG]
    have hin7 : (∑ l : Fin nIneq,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
            (x + t • eG j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eG]
    rw [hobj, heq1, heq2, heq3, heq4, hin1, hin2, hin3, hin4, hin5, hin6, hin7]
    ring
  have hSR :
      ∀ (μ : Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq → ℝ)
        (lam : Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq → ℝ) (j : Fin m),
      (fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j', lam j' • fderiv ℝ (P.ineqCon j') x)) (eR j) =
        partialCostR (prob.units j).cost (g j) (r j) -
        (prob.genBusMatᵀ *ᵥ fun i ↦ μ (Sum.inr (Sum.inl i))) j -
        (∑ rIdx, lam (Sum.inl rIdx) *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) +
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) := by
    intro μ lam j
    rw [hstat_eval μ lam (eR j)]
    have hobj : deriv (fun t : ℝ ↦ P.obj (x + t • eR j)) 0 =
        partialCostR (prob.units j).cost (g j) (r j) := by
      simp only [P, toNonlinearProgram, x, eR, TscOpfProblem.totalCost_apply, Prod.mk_add_mk,
        add_zero, Prod.smul_mk, smul_zero]
      rw [deriv_sum_update_pi (fun j' s ↦ (prob.units j').cost (g j') s) r j,
        hshift_deriv (fun s : ℝ ↦ (prob.units j).cost (g j) s) (r j), partialCostR_def]
    have heq2 : (∑ i : Fin n, μ (Sum.inr (Sum.inl i)) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inl i)) (x + t • eR j)) 0) =
        (prob.genBusMatᵀ *ᵥ fun i ↦ μ (Sum.inr (Sum.inl i))) j := by
      simp only [P, toNonlinearProgram, x, eR, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      have hterm : ∀ i : Fin n,
          deriv (fun t : ℝ ↦
            (prob.genBusMat *ᵥ (r + t • (Pi.single j (1 : ℝ) : Fin m → ℝ))) i -
              prob.qLoad i - q i) 0 =
          prob.genBusMat i j := fun i ↦ by
        have hmv : (fun t : ℝ ↦
            (prob.genBusMat *ᵥ (r + t • (Pi.single j (1 : ℝ) : Fin m → ℝ))) i -
              prob.qLoad i - q i) =
            fun t : ℝ ↦ ((prob.genBusMat *ᵥ r) i - prob.qLoad i - q i) +
              prob.genBusMat i j * t := by
          ext t
          simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib]
          have hsingle : (∑ x : Fin m, prob.genBusMat i x *
              (t * (Pi.single j (1 : ℝ) : Fin m → ℝ) x)) = prob.genBusMat i j * t := by
            rw [Finset.sum_eq_single j]
            · simp [mul_comm]
            · intro j' _ hj'
              simp [hj']
            · intro hmem
              exact (hmem (Finset.mem_univ j)).elim
          rw [hsingle]
          ring
        rw [hmv]
        simp
      simp_rw [hterm]
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hin1 : (∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inl rIdx) (x + t • eR j)) 0) =
        ∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j := by
      refine Finset.sum_congr rfl fun rIdx _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eR, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      rw [deriv_sub_const]
      rw [hshift_deriv (fun s : ℝ ↦ prob.stabilityMap g prob.pLoad (Function.update r j s)
        prob.qLoad (prob.zoneMat *ᵥ h) p rIdx) (r j), partialR_def]
    have hin4 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) (x + t • eR j)) 0) =
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) := by
      have hterm : ∀ j' : Fin m,
          deriv (fun t : ℝ ↦ (r + t • (Pi.single j (1 : ℝ) : Fin m → ℝ)) j' -
            (prob.units j').rMin) 0 =
          if j' = j then 1 else 0 := fun j' ↦ by
        by_cases hj' : j' = j
        · subst hj'; simp
        · simp [hj']
      simp only [P, toNonlinearProgram, x, eR, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hterm]
      simp
    have hin5 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))) (x + t • eR j)) 0) =
        -lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) := by
      have hterm : ∀ j' : Fin m,
          deriv (fun t : ℝ ↦ (prob.units j').rMax -
            (r + t • (Pi.single j (1 : ℝ) : Fin m → ℝ)) j') 0 =
          if j' = j then -1 else 0 := fun j' ↦ by
        by_cases hj' : j' = j
        · subst hj'; simp
        · simp [hj']
      simp only [P, toNonlinearProgram, x, eR, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hterm]
      simp
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have heq1 : (∑ i : Fin n, μ (Sum.inl i) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inl i) (x + t • eR j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eR]
    have heq3 : (∑ j' : Fin m, μ (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eR j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eR]
    have heq4 : (∑ k : Fin nEq, μ (Sum.inr (Sum.inr (Sum.inr k))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inr k))) (x + t • eR j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eR]
    have hin2 : (∑ j' : Fin m, lam (Sum.inr (Sum.inl j')) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inl j')) (x + t • eR j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eR]
    have hin3 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eR j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eR]
    have hin6 : (∑ j' : Fin m,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))))
            (x + t • eR j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eR]
    have hin7 : (∑ l : Fin nIneq,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
            (x + t • eR j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eR]
    rw [hobj, heq1, heq2, heq3, heq4, hin1, hin2, hin3, hin4, hin5, hin6, hin7]
    ring
  have hSH :
      ∀ (μ : Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq → ℝ)
        (lam : Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq → ℝ) (j : Fin m),
      (fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j', lam j' • fderiv ℝ (P.ineqCon j') x)) (eH j) =
        -(∑ rIdx, lam (Sum.inl rIdx) *
          deriv (fun t : ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j)) -
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) -
        μ (Sum.inr (Sum.inr (Sum.inl j))) := by
    intro μ lam j
    rw [hstat_eval μ lam (eH j)]
    have hobj : deriv (fun t : ℝ ↦ P.obj (x + t • eH j)) 0 = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    have heq3 : (∑ j' : Fin m, μ (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eH j)) 0) =
        μ (Sum.inr (Sum.inr (Sum.inl j))) := by
      have hterm : ∀ j' : Fin m,
          deriv (fun t : ℝ ↦ (h + t • (Pi.single j (1 : ℝ) : Fin m → ℝ)) j' -
            min (prob.units j').hMax ((prob.units j').gMax - g j')) 0 =
          if j' = j then 1 else 0 := fun j' ↦ by
        by_cases hj' : j' = j
        · subst hj'; simp
        · simp [hj']
      simp only [P, toNonlinearProgram, x, eH, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hterm]
      simp
    have hin1 : (∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inl rIdx) (x + t • eH j)) 0) =
        ∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
          deriv (fun t : ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j) := by
      refine Finset.sum_congr rfl fun rIdx _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eH, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      rw [deriv_sub_const]
      exact hshift_deriv (fun s : ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
        (prob.zoneMat *ᵥ Function.update h j s) p rIdx) (h j)
    have hin6 : (∑ j' : Fin m,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))))
            (x + t • eH j)) 0) =
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) := by
      have hterm : ∀ j' : Fin m,
          deriv (fun t : ℝ ↦ (h + t • (Pi.single j (1 : ℝ) : Fin m → ℝ)) j') 0 =
          if j' = j then 1 else 0 := fun j' ↦ by
        by_cases hj' : j' = j
        · subst hj'; simp
        · simp [hj']
      simp only [P, toNonlinearProgram, x, eH, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hterm]
      simp
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have heq1 : (∑ i : Fin n, μ (Sum.inl i) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inl i) (x + t • eH j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    have heq2 : (∑ i : Fin n, μ (Sum.inr (Sum.inl i)) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inl i)) (x + t • eH j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    have heq4 : (∑ k : Fin nEq, μ (Sum.inr (Sum.inr (Sum.inr k))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inr k))) (x + t • eH j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    have hin2 : (∑ j' : Fin m, lam (Sum.inr (Sum.inl j')) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inl j')) (x + t • eH j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    have hin3 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eH j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    have hin4 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) (x + t • eH j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    have hin5 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))
            (x + t • eH j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    have hin7 : (∑ l : Fin nIneq,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
            (x + t • eH j)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eH]
    rw [hobj, heq1, heq2, heq3, heq4, hin1, hin2, hin3, hin4, hin5, hin6, hin7]
    ring
  have hSP :
      ∀ (μ : Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq → ℝ)
        (lam : Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq → ℝ) (i : Fin n),
      (fderiv ℝ P.obj x - (∑ i', μ i' • fderiv ℝ (P.eqCon i') x) -
        (∑ j', lam j' • fderiv ℝ (P.ineqCon j') x)) (eP i) =
        μ (Sum.inl i) -
        (∑ rIdx, lam (Sum.inl rIdx) *
          partialP prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx i) -
        (∑ k, μ (Sum.inr (Sum.inr (Sum.inr k))) *
          deriv (fun t : ℝ ↦ trans.eqCon k (Function.update p i t) q u) (p i)) -
        (∑ l, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
          deriv (fun t : ℝ ↦ trans.ineqCon l (Function.update p i t) q u) (p i)) := by
    intro μ lam i
    rw [hstat_eval μ lam (eP i)]
    have hobj : deriv (fun t : ℝ ↦ P.obj (x + t • eP i)) 0 = 0 := by
      simp [P, toNonlinearProgram, x, eP]
    have heq1 : (∑ i' : Fin n, μ (Sum.inl i') *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inl i') (x + t • eP i)) 0) = -μ (Sum.inl i) := by
      have hterm : ∀ i' : Fin n,
          deriv (fun t : ℝ ↦ (prob.genBusMat *ᵥ g) i' - prob.pLoad i' -
            (p + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) i') 0 =
          if i' = i then -1 else 0 := fun i' ↦ by
        by_cases hi' : i' = i
        · subst hi'; simp
        · simp [hi']
      simp only [P, toNonlinearProgram, x, eP, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hterm]
      simp
    have heq4 : (∑ k : Fin nEq, μ (Sum.inr (Sum.inr (Sum.inr k))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inr k))) (x + t • eP i)) 0) =
        ∑ k, μ (Sum.inr (Sum.inr (Sum.inr k))) *
          deriv (fun t : ℝ ↦ trans.eqCon k (Function.update p i t) q u) (p i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eP, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      exact hshift_deriv (fun s : ℝ ↦ trans.eqCon k (Function.update p i s) q u) (p i)
    have hin1 : (∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inl rIdx) (x + t • eP i)) 0) =
        ∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
          partialP prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx i := by
      refine Finset.sum_congr rfl fun rIdx _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eP, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      rw [deriv_sub_const]
      rw [hshift_deriv (fun s : ℝ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
        (prob.zoneMat *ᵥ h) (Function.update p i s) rIdx) (p i), partialP_def]
    have hin7 : (∑ l : Fin nIneq,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
            (x + t • eP i)) 0) =
        ∑ l, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
          deriv (fun t : ℝ ↦ trans.ineqCon l (Function.update p i t) q u) (p i) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eP, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      exact hshift_deriv (fun s : ℝ ↦ trans.ineqCon l (Function.update p i s) q u) (p i)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have heq2 : (∑ i' : Fin n, μ (Sum.inr (Sum.inl i')) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inl i')) (x + t • eP i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eP]
    have heq3 : (∑ j' : Fin m, μ (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eP i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eP]
    have hin2 : (∑ j' : Fin m, lam (Sum.inr (Sum.inl j')) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inl j')) (x + t • eP i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eP]
    have hin3 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eP i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eP]
    have hin4 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) (x + t • eP i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eP]
    have hin5 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))
            (x + t • eP i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eP]
    have hin6 : (∑ j' : Fin m,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))))
            (x + t • eP i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eP]
    rw [hobj, heq1, heq2, heq3, heq4, hin1, hin2, hin3, hin4, hin5, hin6, hin7]
    ring
  have hSQ :
      ∀ (μ : Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq → ℝ)
        (lam : Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq → ℝ) (i : Fin n),
      (fderiv ℝ P.obj x - (∑ i', μ i' • fderiv ℝ (P.eqCon i') x) -
        (∑ j', lam j' • fderiv ℝ (P.ineqCon j') x)) (eQ i) =
        μ (Sum.inr (Sum.inl i)) -
        (∑ k, μ (Sum.inr (Sum.inr (Sum.inr k))) *
          deriv (fun t : ℝ ↦ trans.eqCon k p (Function.update q i t) u) (q i)) -
        (∑ l, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
          deriv (fun t : ℝ ↦ trans.ineqCon l p (Function.update q i t) u) (q i)) := by
    intro μ lam i
    rw [hstat_eval μ lam (eQ i)]
    have hobj : deriv (fun t : ℝ ↦ P.obj (x + t • eQ i)) 0 = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    have heq2 : (∑ i' : Fin n, μ (Sum.inr (Sum.inl i')) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inl i')) (x + t • eQ i)) 0) =
        -μ (Sum.inr (Sum.inl i)) := by
      have hterm : ∀ i' : Fin n,
          deriv (fun t : ℝ ↦ (prob.genBusMat *ᵥ r) i' - prob.qLoad i' -
            (q + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) i') 0 =
          if i' = i then -1 else 0 := fun i' ↦ by
        by_cases hi' : i' = i
        · subst hi'; simp
        · simp [hi']
      simp only [P, toNonlinearProgram, x, eQ, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hterm]
      simp
    have heq4 : (∑ k : Fin nEq, μ (Sum.inr (Sum.inr (Sum.inr k))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inr k))) (x + t • eQ i)) 0) =
        ∑ k, μ (Sum.inr (Sum.inr (Sum.inr k))) *
          deriv (fun t : ℝ ↦ trans.eqCon k p (Function.update q i t) u) (q i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eQ, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      exact hshift_deriv (fun s : ℝ ↦ trans.eqCon k p (Function.update q i s) u) (q i)
    have hin7 : (∑ l : Fin nIneq,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
            (x + t • eQ i)) 0) =
        ∑ l, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
          deriv (fun t : ℝ ↦ trans.ineqCon l p (Function.update q i t) u) (q i) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eQ, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      exact hshift_deriv (fun s : ℝ ↦ trans.ineqCon l p (Function.update q i s) u) (q i)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have heq1 : (∑ i' : Fin n, μ (Sum.inl i') *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inl i') (x + t • eQ i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    have heq3 : (∑ j' : Fin m, μ (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eQ i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    have hin1 : (∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inl rIdx) (x + t • eQ i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    have hin2 : (∑ j' : Fin m, lam (Sum.inr (Sum.inl j')) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inl j')) (x + t • eQ i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    have hin3 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eQ i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    have hin4 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) (x + t • eQ i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    have hin5 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))
            (x + t • eQ i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    have hin6 : (∑ j' : Fin m,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))))
            (x + t • eQ i)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eQ]
    rw [hobj, heq1, heq2, heq3, heq4, hin1, hin2, hin3, hin4, hin5, hin6, hin7]
    ring
  have hSU :
      ∀ (μ : Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq → ℝ)
        (lam : Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq → ℝ) (s : Fin nAux),
      (fderiv ℝ P.obj x - (∑ i', μ i' • fderiv ℝ (P.eqCon i') x) -
        (∑ j', lam j' • fderiv ℝ (P.ineqCon j') x)) (eU s) =
        -(∑ k, μ (Sum.inr (Sum.inr (Sum.inr k))) *
          deriv (fun t : ℝ ↦ trans.eqCon k p q (Function.update u s t)) (u s)) -
        (∑ l, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
          deriv (fun t : ℝ ↦ trans.ineqCon l p q (Function.update u s t)) (u s)) := by
    intro μ lam s
    rw [hstat_eval μ lam (eU s)]
    have hobj : deriv (fun t : ℝ ↦ P.obj (x + t • eU s)) 0 = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have heq4 : (∑ k : Fin nEq, μ (Sum.inr (Sum.inr (Sum.inr k))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inr k))) (x + t • eU s)) 0) =
        ∑ k, μ (Sum.inr (Sum.inr (Sum.inr k))) *
          deriv (fun t : ℝ ↦ trans.eqCon k p q (Function.update u s t)) (u s) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eU, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      exact hshift_deriv (fun r' : ℝ ↦ trans.eqCon k p q (Function.update u s r')) (u s)
    have hin7 : (∑ l : Fin nIneq,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
            (x + t • eU s)) 0) =
        ∑ l, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))) *
          deriv (fun t : ℝ ↦ trans.ineqCon l p q (Function.update u s t)) (u s) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      simp only [P, toNonlinearProgram, x, eU, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_zero]
      simp_rw [hupd_eq]
      exact hshift_deriv (fun r' : ℝ ↦ trans.ineqCon l p q (Function.update u s r')) (u s)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have heq1 : (∑ i' : Fin n, μ (Sum.inl i') *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inl i') (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have heq2 : (∑ i' : Fin n, μ (Sum.inr (Sum.inl i')) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inl i')) (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have heq3 : (∑ j' : Fin m, μ (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.eqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have hin1 : (∑ rIdx : Fin ρ, lam (Sum.inl rIdx) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inl rIdx) (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have hin2 : (∑ j' : Fin m, lam (Sum.inr (Sum.inl j')) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inl j')) (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have hin3 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inl j'))) *
        deriv (fun t : ℝ ↦ P.ineqCon (Sum.inr (Sum.inr (Sum.inl j'))) (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have hin4 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))) (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have hin5 : (∑ j' : Fin m, lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))
            (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    have hin6 : (∑ j' : Fin m,
        lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j')))))) *
        deriv (fun t : ℝ ↦
          P.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j'))))))
            (x + t • eU s)) 0) = 0 := by
      simp [P, toNonlinearProgram, x, eU]
    rw [hobj, heq1, heq2, heq3, heq4, hin1, hin2, hin3, hin4, hin5, hin6, hin7]
    ring
  constructor
  · rintro ⟨mult, tauEq, tauIneq, hsm⟩
    rw [isSmoothTscOpfKktPoint_def, isTscOpfKktPoint_def] at hsm
    rcases hsm with
      ⟨⟨hfeas, hgamN, hetaN, hclarke, hcgam, hceta, hsG, hsR, hsH, _, _, _, _⟩,
       heqT, hineqT, hsP, hsQ, hsU, _, _, _, _, _, _, _⟩
    let μ : Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin nEq → ℝ :=
      Sum.elim mult.lambda (Sum.elim mult.mu (Sum.elim mult.hEq tauEq))
    let lam : Fin ρ ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin nIneq → ℝ :=
      Sum.elim mult.gamma (Sum.elim mult.gLower (Sum.elim mult.gUpper
        (Sum.elim mult.rLower (Sum.elim mult.rUpper (Sum.elim mult.hLower tauIneq)))))
    refine ⟨μ, lam, ?_⟩
    rw [P.isKKTPoint_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Optimization.NonlinearProgram.isFeasible_iff]
      rw [TscOpfProblem.isTscOpfFeasible_iff, TscOpfProblem.isAcOpfFeasible_iff] at hfeas
      obtain ⟨⟨hp, hq, hgen, _⟩, hstab⟩ := hfeas
      refine ⟨?_, ?_⟩
      · rintro (i | i | j | k)
        · have h1 := congrFun hp i; simp [P, toNonlinearProgram] at h1 ⊢; linarith
        · have h1 := congrFun hq i; simp [P, toNonlinearProgram] at h1 ⊢; linarith
        · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
          exact sub_eq_zero.mpr hj.2.2.2.2.2
        · exact heqT k
      · rintro (rIdx | j | j | j | j | j | l)
        · exact sub_nonneg.mpr (hstab rIdx)
        · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
          exact sub_nonneg.mpr hj.1
        · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
          exact sub_nonneg.mpr hj.2.1
        · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
          exact sub_nonneg.mpr hj.2.2.1
        · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
          exact sub_nonneg.mpr hj.2.2.2.1
        · have hj := hgen j; rw [GeneratorUnit.mem_genFeasibleSet_iff] at hj
          exact hj.2.2.2.2.1
        · exact (hineqT l).1
    · rintro (rIdx | j | j | j | j | j | l)
      · exact hgamN rIdx
      · exact (hetaN j).1
      · exact (hetaN j).2.1
      · exact (hetaN j).2.2.1
      · exact (hetaN j).2.2.2.1
      · exact (hetaN j).2.2.2.2
      · exact (hineqT l).2.1
    · rintro (rIdx | j | j | j | j | j | l)
      · exact hcgam rIdx
      · exact (hceta j).1
      · exact (hceta j).2.1
      · exact (hceta j).2.2.1
      · exact (hceta j).2.2.2.1
      · exact (hceta j).2.2.2.2
      · exact (hineqT l).2.2
    · rw [hfderiv_zero_iff]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun s ↦ ?_⟩
      · rw [hSG]
        have hθ : mult.clarkeWeight j =
            if (prob.units j).hMax < (prob.units j).gMax - g j then 0 else 1 := by
          rcases lt_or_gt_of_ne (hkink j) with hlt | hgt
          · simp [hlt, (hclarke j).2.2.1 hlt]
          · have hnot : ¬ (prob.units j).hMax < (prob.units j).gMax - g j := not_lt.mpr hgt.le
            simp [hnot, (hclarke j).2.2.2 hgt]
        simpa [μ, lam, hθ] using hsG j
      · rw [hSR]; simpa [μ, lam] using hsR j
      · rw [hSH]; simpa [μ, lam] using hsH j
      · rw [hSP]; simpa [μ, lam] using hsP i
      · rw [hSQ]; simpa [μ, lam] using hsQ i
      · rw [hSU]; simpa [μ, lam] using hsU s
  · rintro ⟨μ, lam, hkktP⟩
    rw [P.isKKTPoint_iff, Optimization.NonlinearProgram.isFeasible_iff,
      hfderiv_zero_iff] at hkktP
    obtain ⟨⟨heqP, hineqP⟩, hlamN, hcomplP, ⟨hsG, hsR, hsH, hsP, hsQ, hsU⟩⟩ := hkktP
    let mult : TscOpfKktMultipliers n m ρ :=
      { lambda := fun i ↦ μ (Sum.inl i)
        mu := fun i ↦ μ (Sum.inr (Sum.inl i))
        gamma := fun rIdx ↦ lam (Sum.inl rIdx)
        gLower := fun j ↦ lam (Sum.inr (Sum.inl j))
        gUpper := fun j ↦ lam (Sum.inr (Sum.inr (Sum.inl j)))
        rLower := fun j ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
        rUpper := fun j ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
        hLower := fun j ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))
        hEq := fun j ↦ μ (Sum.inr (Sum.inr (Sum.inl j)))
        clarkeWeight := fun j ↦
          if (prob.units j).hMax < (prob.units j).gMax - g j then 0 else 1 }
    let tauEq : Fin nEq → ℝ := fun k ↦ μ (Sum.inr (Sum.inr (Sum.inr k)))
    let tauIneq : Fin nIneq → ℝ :=
      fun l ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
    have hdiffUpd : ∀ {κ : ℕ} (v : Fin κ → ℝ) (q : Fin κ) (t₀ : ℝ),
        DifferentiableAt ℝ (fun t : ℝ ↦ Function.update v q t) t₀ := fun v q t₀ ↦ by
      rw [differentiableAt_pi]
      intro i
      by_cases hi : i = q
      · subst hi; simp
      · simp [hi, differentiableAt_const]
    have hdiffCost : ∀ j : Fin m,
        DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j) := by
      intro j
      let ψ : ℝ × ℝ → SmoothTscOpfState n m nAux :=
        fun gr ↦ (Function.update g j gr.1, Function.update r j gr.2, h, p, q, u)
      have hψ1_comp :
          DifferentiableAt ℝ ((fun t : ℝ ↦ Function.update g j t) ∘ Prod.fst) (g j, r j) :=
        (hdiffUpd g j (g j)).comp (g j, r j) (differentiableAt_fst (𝕜 := ℝ))
      have hψ1 : DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ Function.update g j gr.1) (g j, r j) :=
        hψ1_comp
      have hψ2_comp :
          DifferentiableAt ℝ ((fun t : ℝ ↦ Function.update r j t) ∘ Prod.snd) (g j, r j) :=
        (hdiffUpd r j (r j)).comp (g j, r j) (differentiableAt_snd (𝕜 := ℝ))
      have hψ2 : DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ Function.update r j gr.2) (g j, r j) :=
        hψ2_comp
      have hψ : DifferentiableAt ℝ ψ (g j, r j) :=
        hψ1.prodMk (hψ2.prodMk (differentiableAt_const _))
      have hψ0 : ψ (g j, r j) = x := by
        simp [ψ, x, Function.update_eq_self]
      have hcomp := diffAt_comp_of_eq hdiff hψ hψ0
      let cRest : ℝ := ∑ j' ∈ Finset.univ.erase j, (prob.units j').cost (g j') (r j')
      have heq : (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) =
          fun gr : ℝ × ℝ ↦ P.obj (ψ gr) - cRest := by
        ext gr
        simp only [P, toNonlinearProgram, ψ, TscOpfProblem.totalCost_apply, cRest]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
          Function.update_self]
        have hsum : (∑ j' ∈ Finset.univ.erase j,
            (prob.units j').cost (Function.update g j gr.1 j') (Function.update r j gr.2 j')) =
            ∑ j' ∈ Finset.univ.erase j, (prob.units j').cost (g j') (r j') := by
          refine Finset.sum_congr rfl fun j' hj' ↦ ?_
          have hne := Finset.ne_of_mem_erase hj'
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
        rw [hsum]
        ring
      rw [heq]
      exact hcomp.sub (differentiableAt_const cRest)
    have hfnG : ∀ j : Fin m,
        DifferentiableAt ℝ (fun t : ℝ ↦ (Function.update g j t, r, h, p, q, u)) (g j) :=
      fun j ↦ (hdiffUpd g j (g j)).prodMk (differentiableAt_const _)
    have hfnR : ∀ j : Fin m,
        DifferentiableAt ℝ (fun t : ℝ ↦ (g, Function.update r j t, h, p, q, u)) (r j) :=
      fun j ↦ (differentiableAt_const _).prodMk
        ((hdiffUpd r j (r j)).prodMk (differentiableAt_const _))
    have hfnH : ∀ j : Fin m,
        DifferentiableAt ℝ (fun t : ℝ ↦ (g, r, Function.update h j t, p, q, u)) (h j) :=
      fun j ↦ (differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk
          ((hdiffUpd h j (h j)).prodMk (differentiableAt_const _)))
    have hfnP : ∀ i : Fin n,
        DifferentiableAt ℝ (fun t : ℝ ↦ (g, r, h, Function.update p i t, q, u)) (p i) :=
      fun i ↦ (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk
          ((hdiffUpd p i (p i)).prodMk (differentiableAt_const _))))
    have hfnQ : ∀ i : Fin n,
        DifferentiableAt ℝ (fun t : ℝ ↦ (g, r, h, p, Function.update q i t, u)) (q i) :=
      fun i ↦ (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
          ((hdiffUpd q i (q i)).prodMk (differentiableAt_const _)))))
    have hfnU : ∀ s : Fin nAux,
        DifferentiableAt ℝ (fun t : ℝ ↦ (g, r, h, p, q, Function.update u s t)) (u s) :=
      fun s ↦ (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
          ((differentiableAt_const _).prodMk (hdiffUpd u s (u s))))))
    have hdiffStab : ∀ rIdx : Fin ρ,
        DifferentiableAt ℝ
          (fun y : SmoothTscOpfState n m nAux ↦
            prob.stabilityMap y.1 prob.pLoad y.2.1 prob.qLoad
              (prob.zoneMat *ᵥ y.2.2.1) y.2.2.2.1 rIdx) x := fun rIdx ↦ by
      simpa [P, toNonlinearProgram] using (hdiffIneq (Sum.inl rIdx)).add_const (prob.threshold rIdx)
    refine ⟨mult, tauEq, tauIneq, ?_⟩
    rw [isSmoothTscOpfKktPoint_def, isTscOpfKktPoint_def]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdiffCost, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [TscOpfProblem.isTscOpfFeasible_iff, TscOpfProblem.isAcOpfFeasible_iff, htrans,
        SmoothTransmissionSpec.feasibleSet_def]
      refine ⟨⟨?_, ?_, fun j ↦ ?_, ⟨u, fun k ↦ ?_, fun l ↦ ?_⟩⟩, fun rIdx ↦ ?_⟩
      · ext i; have h1 := heqP (Sum.inl i); simp [P, toNonlinearProgram] at h1 ⊢; linarith
      · ext i
        have h1 := heqP (Sum.inr (Sum.inl i)); simp [P, toNonlinearProgram] at h1 ⊢; linarith
      · rw [GeneratorUnit.mem_genFeasibleSet_iff]
        exact ⟨sub_nonneg.mp (hineqP (Sum.inr (Sum.inl j))),
          sub_nonneg.mp (hineqP (Sum.inr (Sum.inr (Sum.inl j)))),
          sub_nonneg.mp (hineqP (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))),
          sub_nonneg.mp (hineqP (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))),
          hineqP (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))),
          sub_eq_zero.mp (heqP (Sum.inr (Sum.inr (Sum.inl j))))⟩
      · exact heqP (Sum.inr (Sum.inr (Sum.inr k)))
      · exact hineqP (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))
      · exact sub_nonneg.mp (hineqP (Sum.inl rIdx))
    · intro rIdx; exact hlamN (Sum.inl rIdx)
    · intro j; exact ⟨hlamN _, hlamN _, hlamN _, hlamN _, hlamN _⟩
    · intro j
      dsimp [mult]
      split_ifs with hlt
      · exact ⟨le_rfl, zero_le_one, fun _ ↦ rfl, fun hgt ↦ absurd hgt (not_lt.mpr hlt.le)⟩
      · exact ⟨zero_le_one, le_rfl, fun hlt' ↦ absurd hlt' hlt, fun _ ↦ rfl⟩
    · intro rIdx; exact hcomplP (Sum.inl rIdx)
    · intro j; exact ⟨hcomplP _, hcomplP _, hcomplP _, hcomplP _, hcomplP _⟩
    · intro j; simpa [mult] using (hSG μ lam j).symm.trans (hsG j)
    · intro j; simpa [mult] using (hSR μ lam j).symm.trans (hsR j)
    · intro j; simpa [mult] using (hSH μ lam j).symm.trans (hsH j)
    · intro rIdx j
      have hc := diffAt_comp_of_eq (hdiffStab rIdx) (hfnG j) (by simp [x, Function.update_eq_self])
      exact hc
    · intro rIdx j
      have hc := diffAt_comp_of_eq (hdiffStab rIdx) (hfnR j) (by simp [x, Function.update_eq_self])
      exact hc
    · intro rIdx j
      have hc := diffAt_comp_of_eq (hdiffStab rIdx) (hfnH j) (by simp [x, Function.update_eq_self])
      exact hc
    · intro k; exact heqP (Sum.inr (Sum.inr (Sum.inr k)))
    · intro l
      exact ⟨hineqP (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))))),
        hlamN _, hcomplP _⟩
    · intro i; simpa [mult, tauEq, tauIneq] using (hSP μ lam i).symm.trans (hsP i)
    · intro i; simpa [mult, tauEq, tauIneq] using (hSQ μ lam i).symm.trans (hsQ i)
    · intro s; simpa [mult, tauEq, tauIneq] using (hSU μ lam s).symm.trans (hsU s)
    · intro rIdx i
      have hc := diffAt_comp_of_eq (hdiffStab rIdx) (hfnP i) (by simp [x, Function.update_eq_self])
      exact hc
    · intro k i
      have hc := diffAt_comp_of_eq (hdiffEq (Sum.inr (Sum.inr (Sum.inr k)))) (hfnP i)
        (by simp [Function.update_eq_self])
      exact hc
    · intro l i
      have hc := diffAt_comp_of_eq
        (hdiffIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))) (hfnP i)
        (by simp [Function.update_eq_self])
      exact hc
    · intro k i
      have hc := diffAt_comp_of_eq (hdiffEq (Sum.inr (Sum.inr (Sum.inr k)))) (hfnQ i)
        (by simp [Function.update_eq_self])
      exact hc
    · intro l i
      have hc := diffAt_comp_of_eq
        (hdiffIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))) (hfnQ i)
        (by simp [Function.update_eq_self])
      exact hc
    · intro k s
      have hc := diffAt_comp_of_eq (hdiffEq (Sum.inr (Sum.inr (Sum.inr k)))) (hfnU s)
        (by simp [Function.update_eq_self])
      exact hc
    · intro l s
      have hc := diffAt_comp_of_eq
        (hdiffIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))))) (hfnU s)
        (by simp [Function.update_eq_self])
      exact hc

end Papers.arxiv_2502_01844
