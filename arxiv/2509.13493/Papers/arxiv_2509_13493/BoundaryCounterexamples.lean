module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Paolo Dai Pra, Ida
   Germana Minelli, "Reinforced dynamics for interacting agents in competitive or cooperative
   environments", arXiv:2509.13493, https://arxiv.org/abs/2509.13493, DOI:
   https://doi.org/10.1214/26-ecp799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2509_13493.Defs
public import Papers.arxiv_2509_13493.GraphHierarchy
public import Papers.arxiv_2509_13493.IrreducibleConvergence
public import Papers.arxiv_2509_13493.ReducibleForcing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Boundary Cases and Erratum Counterexamples for Reinforced Agent Dynamics

This module records genuine-carrier counterexamples and boundary verifications corresponding to
the errata and boundary hypotheses of `arXiv:2509.13493`, under standard Lean axioms:

1. **Reducible drift sign error** (`Main-arxiv.tex`, line 565 vs. line 516): a concrete two-agent
   reducible stochastic interaction matrix `erratumReducibleMatrix` whose level-1 competitive
   class `{1}` has literal line-565 matrix `2 * diag(A_{1,1}) + I - A_{1,1} = !![3 / 2]`
   predicting the inadmissible limit `-1 / 3 ∉ [0, 1]`, while the genuine `IsMixedDynamics`
   trajectory converges almost surely to `1 = -((competitiveK A_{1,1})⁻¹ *ᵥ q)`.
2. **Non-polar correlated-innovation counterexample** (`Main-arxiv.tex`, lines 232 and 294): on
   the infinite product probability space `Ω = ℕ → unitInterval` with uniform product measure
   `Measure.infinitePi (fun _ ↦ volume)`, starting from the deterministic non-polar state
   `![0, 1]` under `swapStochastic` and `urnStepSize 1`, anti-correlated `{0, 1}` innovations
   satisfy `IsCooperativeDynamics` and keep `Z_n(0) + Z_n(1) = 1` everywhere, forcing almost-sure
   synchronization to `Z_∞ = 1 / 2` (`P {ω | Z_∞ ω = 1 / 2} = 1`). This proves that conditional
   uncorrelatedness (`IsCondUncorrelated`) cannot be dropped even for non-polar initial states.
3. **One-vertex (`N = 1`) boundary case** (`Main-arxiv.tex`, lines 232, 242, 250–268): on `Fin 1`,
   `oneVertexStochastic = !![1]` is row-stochastic with strongly connected `interactionDigraph`,
   yet `competitiveK oneVertexStochastic = 0` is singular (contradicting `k_{ii} < 0` at line 263)
   and admits no bipartition into two nonempty parts (`V₁, V₂` nonempty per line 242).
4. **Zero-ball (`m = 0`) urn step-size boundary** (`Main-arxiv.tex`, line 206): `urnStepSize 0`
   fails `IsStepSize` because `urnStepSize 0 0 = 1`, contrasting with `1 ≤ m`.

## Main declarations

- `Papers.arxiv_2509_13493.erratumReducibleMatrix`,
  `Papers.arxiv_2509_13493.erratumReducibleWrongK`,
  `Papers.arxiv_2509_13493.erratumReducible_counterexample`: reducible competitive `+ I` sign
  error counterexample on `Fin 2`.
- `Papers.arxiv_2509_13493.AntiCorrOmega`,
  `Papers.arxiv_2509_13493.antiCorrMeasure`,
  `Papers.arxiv_2509_13493.antiCorrFiltration`,
  `Papers.arxiv_2509_13493.antiCorrState`,
  `Papers.arxiv_2509_13493.antiCorrInnov`,
  `Papers.arxiv_2509_13493.cooperative_nonpolar_correlated_counterexample`: genuine
  infinite-product counterexample showing `IsCondUncorrelated` is indispensable even for non-polar
  `Z 0`.
- `Papers.arxiv_2509_13493.oneVertexStochastic`,
  `Papers.arxiv_2509_13493.oneVertex_boundary_properties`: `N = 1` boundary verification.
- `Papers.arxiv_2509_13493.not_isStepSize_urnStepSize_zero`: `m = 0` urn step-size boundary.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, lines 206, 232, 242,
  250–268, 294, 516, 565).

## Formalization Notes

- Discrepancies documented in `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Reducible Competitive Drift Sign Error (`Main-arxiv.tex` line 565 vs. line 516) -/

section ReducibleSignErratum

/-- Concrete two-agent reducible row-stochastic matrix `![![1, 0], ![1 / 2, 1 / 2]]` on `Fin 2`:
agent `0` forms a closed level-0 class `{0}` and agent `1` forms a level-1 class `{1}` forced by
agent `0`. -/
noncomputable def erratumReducibleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1 / 2, 1 / 2]]

/-- Definitional expansion of `erratumReducibleMatrix`. -/
theorem erratumReducibleMatrix_def :
    erratumReducibleMatrix = Matrix.of ![![1, 0], ![1 / 2, 1 / 2]] := by rfl

/-- Entrywise evaluation of `erratumReducibleMatrix`. -/
@[simp, grind =]
theorem erratumReducibleMatrix_apply (i j : Fin 2) :
    erratumReducibleMatrix i j = ![![(1 : ℝ), 0], ![1 / 2, 1 / 2]] i j := by rfl

/-- `erratumReducibleMatrix` is row-stochastic. -/
theorem isStochasticMatrix_erratumReducibleMatrix :
    IsStochasticMatrix erratumReducibleMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Erroneous competitive matrix formula `2 * diag(A) + I - A` from `Main-arxiv.tex` line 565
(with `+ I` instead of `- I`). -/
def erratumReducibleWrongK {V : Type*} [DecidableEq V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  (2 : ℝ) • Matrix.diagonal A.diag + 1 - A

/-- Definitional expansion of `erratumReducibleWrongK`. -/
theorem erratumReducibleWrongK_def {V : Type*} [DecidableEq V] (A : Matrix V V ℝ) :
    erratumReducibleWrongK A = (2 : ℝ) • Matrix.diagonal A.diag + 1 - A := by rfl

/-- Diagonal entry of `erratumReducibleWrongK A`. -/
@[simp, grind =]
theorem erratumReducibleWrongK_apply_self {V : Type*} [DecidableEq V] (A : Matrix V V ℝ)
    (i : V) :
    erratumReducibleWrongK A i i = A i i + 1 := by
  simp only [erratumReducibleWrongK_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply_eq, Matrix.diag_apply, smul_eq_mul, Matrix.one_apply_eq]
  ring

/-- Off-diagonal entry of `erratumReducibleWrongK A`. -/
@[simp, grind =]
theorem erratumReducibleWrongK_apply_ne {V : Type*} [DecidableEq V] (A : Matrix V V ℝ) {i j : V}
    (hij : i ≠ j) :
    erratumReducibleWrongK A i j = -A i j := by
  simp [erratumReducibleWrongK_def, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Stationary mixed trajectory `Z n _ = ![0, 1]`, `Y n _ = ![0, 1]` on `Ω = Unit`. -/
def erratumReducibleTraj (_n : ℕ) (_ω : Unit) : Fin 2 → ℝ := ![0, 1]

/-- Definitional expansion of `erratumReducibleTraj`. -/
theorem erratumReducibleTraj_def : erratumReducibleTraj = fun _ _ ↦ ![0, 1] := by rfl

/-- Entrywise evaluation of `erratumReducibleTraj`. -/
@[simp, grind =]
theorem erratumReducibleTraj_apply (n : ℕ) (ω : Unit) (i : Fin 2) :
    erratumReducibleTraj n ω i = (![(0 : ℝ), 1] : Fin 2 → ℝ) i := by rfl

private lemma erase_fin_two_zero_b : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma erase_fin_two_one_b : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

/-- **Reducible competitive `+ I` sign-error counterexample**:
for `A = erratumReducibleMatrix = ![![1, 0], ![1 / 2, 1 / 2]]` on `Fin 2`,
- class `C₀ = toSCC 0` has `carrier = {0}` and `sccLevel = 0`,
- class `C₁ = toSCC 1` has `carrier = {1}` and `sccLevel = 1`,
- `Z_n ≡ ![0, 1]` satisfies `IsMixedDynamics (urnStepSize 1) A (fun _ ↦ .competitive) ⊤ dirac`
  so `Z_n(1) → 1`,
- for forcing `q(j) = c^{(1)}_j - B_{1,0} Z_∞^{(0)} j = 1 / 2`, the true formula
  `-(competitiveK A_{1,1})⁻¹ *ᵥ q` gives `1`, whereas the literal line-565 formula
  `-(erratumReducibleWrongK A_{1,1})⁻¹ *ᵥ q` gives `-1 / 3 ∉ [0, 1]`. -/
theorem erratumReducible_counterexample :
    let D := interactionDigraph erratumReducibleMatrix
    let C₀ := D.toSCC 0
    let C₁ := D.toSCC 1
    let A₁₁ := finsetDiagBlock erratumReducibleMatrix C₁.finset
    let B₁₀ := finsetInfluenceBlock erratumReducibleMatrix C₁.finset C₀.finset
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
    let Z_inf0 : C₀.finset → ℝ := fun _ ↦ 0
    let q : C₁.finset → ℝ :=
      fun i ↦ competitiveC A₁₁ i - (B₁₀ *ᵥ Z_inf0) i
    IsStochasticMatrix erratumReducibleMatrix ∧
      IsStepSize (urnStepSize 1) ∧
      C₀.carrier = ({0} : Set (Fin 2)) ∧
      C₁.carrier = ({1} : Set (Fin 2)) ∧
      sccLevel D C₀ = 0 ∧
      sccLevel D C₁ = 1 ∧
      IsMixedDynamics (urnStepSize 1) erratumReducibleMatrix (fun _ ↦ .competitive) ℱ P
        erratumReducibleTraj erratumReducibleTraj ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ erratumReducibleTraj n ω 1) atTop (𝓝 (1 : ℝ))) ∧
      (∀ i : C₁.finset, -((competitiveK A₁₁)⁻¹ *ᵥ q) i = 1) ∧
      (∀ i : C₁.finset,
        -((erratumReducibleWrongK A₁₁)⁻¹ *ᵥ q) i = -(1 / 3 : ℝ) ∧
          -((erratumReducibleWrongK A₁₁)⁻¹ *ᵥ q) i ∉ Set.Icc (0 : ℝ) 1) := by
  dsimp only
  set D := interactionDigraph erratumReducibleMatrix
  set C₀ := D.toSCC 0
  set C₁ := D.toSCC 1
  have hno01 : ¬ D.Adj 0 1 := by simp [D, interactionDigraph_adj]
  have h10 : D.Adj 1 0 := by simp [D, interactionDigraph_adj]
  have hno_from0 : ∀ v : Fin 2, D.Adj 0 v → False := by
    intro v hv; fin_cases v
    · exact (isLoopless_interactionDigraph erratumReducibleMatrix).not_adj_self 0 hv
    · exact hno01 hv
  have hreach0 : ∀ v : Fin 2, Relation.ReflTransGen D.Adj 0 v → v = 0 := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail b c _ hbc ih => subst ih; exact False.elim (hno_from0 c hbc)
  have hne_scc : C₀ ≠ C₁ := by
    intro hEq
    have h01 : Relation.ReflTransGen D.Adj 0 1 :=
      (Digraph.toSCC_eq_iff.mp hEq).1
    exact absurd (hreach0 1 h01) (by decide)
  have hC₀_car : C₀.carrier = ({0} : Set (Fin 2)) := by
    ext v; fin_cases v
    · simp [C₀]
    · simp only [C₀, Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
      exact iff_of_false hne_scc.symm (by decide)
  have hC₁_car : C₁.carrier = ({1} : Set (Fin 2)) := by
    ext v; fin_cases v
    · simp only [C₁, Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
      exact iff_of_false hne_scc (by decide)
    · simp [C₁]
  have hsink0 : D.condensation.IsSink C₀ := by
    rintro C' ⟨_, i, j, hi, _, hadj⟩
    have hi0 : i = 0 := hreach0 i (Digraph.toSCC_eq_iff.mp hi).2
    subst hi0
    exact hno_from0 j hadj
  have hlev0 : sccLevel D C₀ = 0 := sccLevel_eq_zero_iff.mpr hsink0
  have hadj_cond : D.condensation.Adj C₁ C₀ := ⟨hne_scc.symm, 1, 0, rfl, rfl, h10⟩
  have hlev1 : sccLevel D C₁ = 1 := by
    refine sccLevel_eq_iff.mpr ?_
    rw [mem_sccAtLevel_succ_iff_condensation]
    refine ⟨?_, fun C' hC' ↦ ?_⟩
    · intro hmem
      have h0 : sccLevel D C₀ < sccLevel D C₁ := condensation_adj_imp_sccLevel_lt hadj_cond
      rw [sccUpToLevel_zero] at hmem
      have hC₁0 : sccLevel D C₁ = 0 :=
        sccLevel_eq_zero_iff.mpr (mem_sccAtLevel_zero_iff_isSink.mp hmem)
      omega
    · rcases hC' with ⟨_, i, j, hi, hj, hadj⟩
      have hi1 : i = 1 := by
        have hmem : i ∈ C₁.carrier := Digraph.SCC.mem_carrier.mp hi
        rw [hC₁_car] at hmem; exact hmem
      subst hi1
      fin_cases j
      · have hC'0 : C' = C₀ := hj.symm
        subst hC'0
        exact sccAtLevel_subset_sccUpToLevel D 0 (sccLevel_eq_iff.mp hlev0)
      · exact False.elim
          ((isLoopless_interactionDigraph erratumReducibleMatrix).not_adj_self 1 hadj)
  let P : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
  have hdyn : IsMixedDynamics (urnStepSize 1) erratumReducibleMatrix (fun _ ↦ .competitive) ℱ P
      erratumReducibleTraj erratumReducibleTraj := by
    rw [isMixedDynamics_iff, isReinforcedBase_iff]
    refine ⟨⟨fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ stronglyMeasurable_const,
      fun _ i ↦ by fin_cases i <;> simp, fun _ _ i ↦ by fin_cases i <;> simp,
      fun n _ i ↦ by simp only [erratumReducibleTraj_apply]; ring⟩, fun n i ↦ ?_⟩
    dsimp only
    rw [show (fun ω' ↦ erratumReducibleTraj (n + 1) ω' i) =
        fun _ ↦ erratumReducibleTraj (n + 1) () i from funext fun ⟨⟩ ↦ rfl,
      condExp_const (ℱ.le n)]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    fin_cases i
    · simp [erase_fin_two_zero_b]
    · simp [erase_fin_two_one_b]; norm_num
  have hC₁_mem : ∀ x : C₁.finset, x.1 = 1 := fun x ↦ by
    have hx : x.1 ∈ C₁.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp x.2)
    simpa [hC₁_car] using hx
  let _ : Unique C₁.finset :=
    ⟨⟨⟨1, Digraph.SCC.mem_finset.mpr rfl⟩⟩, fun x ↦ Subtype.ext (hC₁_mem x)⟩
  have hZ0 : ∀ i : C₁.finset,
      (finsetInfluenceBlock erratumReducibleMatrix C₁.finset C₀.finset *ᵥ
        (fun _ : C₀.finset ↦ (0 : ℝ))) i = 0 := fun i ↦ by
    simp [Matrix.mulVec, dotProduct]
  have hq_val : ∀ i : C₁.finset,
      competitiveC (finsetDiagBlock erratumReducibleMatrix C₁.finset) i -
        (finsetInfluenceBlock erratumReducibleMatrix C₁.finset C₀.finset *ᵥ
          (fun _ : C₀.finset ↦ (0 : ℝ))) i = (1 / 2 : ℝ) := fun i ↦ by
    rw [hZ0 i, sub_zero, competitiveC_apply, finsetDiagBlock_apply, hC₁_mem i]
    norm_num
  refine ⟨isStochasticMatrix_erratumReducibleMatrix, isStepSize_urnStepSize le_rfl,
    hC₀_car, hC₁_car, hlev0, hlev1, hdyn,
    Filter.Eventually.of_forall fun _ ↦ tendsto_const_nhds, ?_, ?_⟩
  · intro i
    have hK_entry : ∀ a b : C₁.finset,
        competitiveK (finsetDiagBlock erratumReducibleMatrix C₁.finset) a b = -(1 / 2 : ℝ) := by
      intro a b
      have ha : a = b := Subsingleton.elim a b
      subst ha
      rw [competitiveK_apply_self, finsetDiagBlock_apply, hC₁_mem a]
      norm_num
    have hmul : competitiveK (finsetDiagBlock erratumReducibleMatrix C₁.finset) *
        Matrix.of (fun (_ _ : C₁.finset) ↦ (-2 : ℝ)) = 1 := by
      ext a b
      have ha : a = b := Subsingleton.elim a b
      subst ha
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq, hK_entry, Matrix.of_apply]
      norm_num
    have hinv : (competitiveK (finsetDiagBlock erratumReducibleMatrix C₁.finset))⁻¹ =
        Matrix.of (fun (_ _ : C₁.finset) ↦ (-2 : ℝ)) :=
      Matrix.inv_eq_right_inv hmul
    rw [hinv, Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.of_apply, hq_val]
    norm_num
  · intro i
    have hK_entry : ∀ a b : C₁.finset,
        erratumReducibleWrongK (finsetDiagBlock erratumReducibleMatrix C₁.finset) a b =
          (3 / 2 : ℝ) := by
      intro a b
      have ha : a = b := Subsingleton.elim a b
      subst ha
      rw [erratumReducibleWrongK_apply_self, finsetDiagBlock_apply, hC₁_mem a]
      norm_num
    have hmul : erratumReducibleWrongK (finsetDiagBlock erratumReducibleMatrix C₁.finset) *
        Matrix.of (fun (_ _ : C₁.finset) ↦ (2 / 3 : ℝ)) = 1 := by
      ext a b
      have ha : a = b := Subsingleton.elim a b
      subst ha
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq, hK_entry, Matrix.of_apply]
      norm_num
    have hinv : (erratumReducibleWrongK (finsetDiagBlock erratumReducibleMatrix C₁.finset))⁻¹ =
        Matrix.of (fun (_ _ : C₁.finset) ↦ (2 / 3 : ℝ)) :=
      Matrix.inv_eq_right_inv hmul
    have hval :
        -((erratumReducibleWrongK (finsetDiagBlock erratumReducibleMatrix C₁.finset))⁻¹ *ᵥ
          (fun j ↦ competitiveC (finsetDiagBlock erratumReducibleMatrix C₁.finset) j -
            (finsetInfluenceBlock erratumReducibleMatrix C₁.finset C₀.finset *ᵥ
              (fun _ : C₀.finset ↦ (0 : ℝ))) j)) i = -(1 / 3 : ℝ) := by
      rw [hinv, Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.of_apply, hq_val]
      norm_num
    refine ⟨hval, fun hmem ↦ ?_⟩
    rw [hval] at hmem
    linarith [hmem.1]

end ReducibleSignErratum

/-! ### 2. Correlated-Innovation Counterexample from a Non-Polar Initial State -/

section NonPolarCorrelatedCounterexample

/-- Infinite product sample space `ℕ → unitInterval` of i.i.d. uniform `[0, 1]` variables. -/
abbrev AntiCorrOmega : Type := ℕ → unitInterval

/-- Uniform product probability measure on `ℕ → unitInterval`. -/
noncomputable def antiCorrMeasure : Measure AntiCorrOmega :=
  Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))

/-- Definitional expansion of `antiCorrMeasure`. -/
theorem antiCorrMeasure_def :
    antiCorrMeasure = Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) := by
  rfl

instance instIsProbabilityMeasure_antiCorrMeasure : IsProbabilityMeasure antiCorrMeasure := by
  rw [antiCorrMeasure_def]; infer_instance

/-- Canonical prefix filtration `ℱ n = σ(ω 0, ..., ω (n - 1))` on `ℕ → unitInterval`
(with `ℱ 0 = ⊥` and `ℱ (n + 1) = blockSigma eval {k | k < n + 1}`). -/
noncomputable def antiCorrFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace AntiCorrOmega) where
  seq n :=
    TauCeti.Probability.blockSigma (fun (k : ℕ) (ω : AntiCorrOmega) ↦ ω k) {k | k < n}
  mono' _ _ hmn := TauCeti.Probability.blockSigma_mono fun _ hk ↦ lt_of_lt_of_le hk hmn
  le' n := TauCeti.Probability.blockSigma_le {k | k < n} fun k _ ↦ measurable_pi_apply k

/-- Evaluates the coupled anti-correlated state and innovation process `(Z_n, Y_n)` recursively on
`ℕ → unitInterval` starting from the deterministic non-polar state `Z_0 = ![0, 1]`. -/
noncomputable def antiCorrState (r : ℕ → ℝ) : ℕ → AntiCorrOmega → Fin 2 → ℝ
  | 0, _ => ![0, 1]
  | n + 1, ω => fun i ↦
      let z := antiCorrState r n ω
      let y0 : ℝ := if (ω n : ℝ) ≤ z 1 then 1 else 0
      let y : Fin 2 → ℝ := ![y0, 1 - y0]
      (1 - r n) * z i + r n * y i

/-- Innovations `Y_0 = ![0, 0]`, `Y_{n+1} ω = ![1_{ω n ≤ Z_n(ω, 1)}, 1 - 1_{ω n ≤ Z_n(ω, 1)}]`. -/
noncomputable def antiCorrInnov (r : ℕ → ℝ) : ℕ → AntiCorrOmega → Fin 2 → ℝ
  | 0, _ => ![0, 0]
  | n + 1, ω =>
      let y0 : ℝ := if (ω n : ℝ) ≤ antiCorrState r n ω 1 then 1 else 0
      ![y0, 1 - y0]

@[simp, grind =]
theorem antiCorrState_zero (r : ℕ → ℝ) (ω : AntiCorrOmega) :
    antiCorrState r 0 ω = ![0, 1] := by rfl

@[simp, grind =]
theorem antiCorrState_succ (r : ℕ → ℝ) (n : ℕ) (ω : AntiCorrOmega) (i : Fin 2) :
    antiCorrState r (n + 1) ω i =
      (1 - r n) * antiCorrState r n ω i + r n * antiCorrInnov r (n + 1) ω i := by rfl

@[simp, grind =]
theorem antiCorrInnov_succ_zero (r : ℕ → ℝ) (n : ℕ) (ω : AntiCorrOmega) :
    antiCorrInnov r (n + 1) ω 0 = if (ω n : ℝ) ≤ antiCorrState r n ω 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem antiCorrInnov_succ_one (r : ℕ → ℝ) (n : ℕ) (ω : AntiCorrOmega) :
    antiCorrInnov r (n + 1) ω 1 = 1 - antiCorrInnov r (n + 1) ω 0 := by rfl

/-- Conservation law `Z_n(ω, 0) + Z_n(ω, 1) = 1` for all `n` and `ω`. -/
theorem antiCorrState_sum_eq_one (r : ℕ → ℝ) (n : ℕ) (ω : AntiCorrOmega) :
    antiCorrState r n ω 0 + antiCorrState r n ω 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [antiCorrState_succ, antiCorrState_succ, antiCorrInnov_succ_one]
    linear_combination (1 - r n) * ih

private lemma measurable_eval_antiCorrFiltration (n : ℕ) :
    Measurable[antiCorrFiltration (n + 1)] (fun ω : AntiCorrOmega ↦ ω n) :=
  TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun (k : ℕ) (ω : AntiCorrOmega) ↦ ω k) (S := {k | k < n + 1}) (Nat.lt_succ_self n)

private lemma measurable_antiCorrState (r : ℕ → ℝ) (n : ℕ) (i : Fin 2) :
    Measurable[antiCorrFiltration n] (fun ω ↦ antiCorrState r n ω i) := by
  induction n generalizing i with
  | zero =>
    have hconst : (fun ω ↦ antiCorrState r 0 ω i) = fun _ ↦ (![(0 : ℝ), 1] : Fin 2 → ℝ) i :=
      rfl
    rw [hconst]
    exact measurable_const
  | succ n ih =>
    have hZ_m : Measurable[antiCorrFiltration (n + 1)] (fun ω ↦ antiCorrState r n ω i) :=
      (ih i).mono (antiCorrFiltration.mono (Nat.le_succ n)) le_rfl
    have hZ1_m : Measurable[antiCorrFiltration (n + 1)] (fun ω ↦ antiCorrState r n ω 1) :=
      (ih 1).mono (antiCorrFiltration.mono (Nat.le_succ n)) le_rfl
    have hωn_m :
        Measurable[antiCorrFiltration (n + 1)] (fun ω : AntiCorrOmega ↦ (ω n : ℝ)) :=
      measurable_subtype_coe.comp (measurable_eval_antiCorrFiltration n)
    have hset : MeasurableSet[antiCorrFiltration (n + 1)]
        {ω : AntiCorrOmega | (ω n : ℝ) ≤ antiCorrState r n ω 1} :=
      measurableSet_le hωn_m hZ1_m
    have hy0_m :
        Measurable[antiCorrFiltration (n + 1)] (fun ω ↦ antiCorrInnov r (n + 1) ω 0) :=
      measurable_const.piecewise hset measurable_const
    have hy_m :
        Measurable[antiCorrFiltration (n + 1)] (fun ω ↦ antiCorrInnov r (n + 1) ω i) := by
      fin_cases i
      · exact hy0_m
      · exact measurable_const.sub hy0_m
    have heq : (fun ω ↦ antiCorrState r (n + 1) ω i) =
        fun ω ↦ (1 - r n) * antiCorrState r n ω i + r n * antiCorrInnov r (n + 1) ω i := rfl
    rw [heq]
    exact (measurable_const.mul hZ_m).add (measurable_const.mul hy_m)

private lemma antiCorrState_mem_Icc {r : ℕ → ℝ} (hr : IsStepSize r) (n : ℕ) (ω : AntiCorrOmega)
    (i : Fin 2) : antiCorrState r n ω i ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing i with
  | zero => fin_cases i <;> simp
  | succ n ih =>
    rw [antiCorrState_succ]
    have hy : antiCorrInnov r (n + 1) ω i ∈ Set.Icc (0 : ℝ) 1 := by
      have hy0 : antiCorrInnov r (n + 1) ω 0 = 0 ∨ antiCorrInnov r (n + 1) ω 0 = 1 := by
        rw [antiCorrInnov_succ_zero]; split_ifs <;> simp
      fin_cases i
      · rcases hy0 with h0 | h1
        · simp [h0]
        · simp [h1]
      · change antiCorrInnov r (n + 1) ω 1 ∈ Set.Icc (0 : ℝ) 1
        rw [antiCorrInnov_succ_one]
        rcases hy0 with h0 | h1
        · simp [h0]
        · simp [h1]
    have hr0 : 0 ≤ 1 - r n := sub_nonneg.mpr (hr.lt_one n).le
    have hrn : 0 ≤ r n := (hr.pos n).le
    exact ⟨add_nonneg (mul_nonneg hr0 (ih i).1) (mul_nonneg hrn hy.1),
      by nlinarith [(ih i).2, hy.2]⟩

private lemma isReinforcedBase_antiCorr (r : ℕ → ℝ) :
    IsReinforcedBase r antiCorrFiltration (antiCorrState r) (antiCorrInnov r) := by
  rw [isReinforcedBase_iff]
  refine ⟨fun i ↦ (measurable_antiCorrState r 0 i).stronglyMeasurable, fun n i ↦ ?_,
    fun ω i ↦ by fin_cases i <;> simp, fun n ω i ↦ ?_,
    fun n ω i ↦ antiCorrState_succ r n ω i⟩
  · have hZ1_m : Measurable[antiCorrFiltration (n + 1)] (fun ω ↦ antiCorrState r n ω 1) :=
      (measurable_antiCorrState r n 1).mono (antiCorrFiltration.mono (Nat.le_succ n)) le_rfl
    have hωn_m :
        Measurable[antiCorrFiltration (n + 1)] (fun ω : AntiCorrOmega ↦ (ω n : ℝ)) :=
      measurable_subtype_coe.comp (measurable_eval_antiCorrFiltration n)
    have hset : MeasurableSet[antiCorrFiltration (n + 1)]
        {ω : AntiCorrOmega | (ω n : ℝ) ≤ antiCorrState r n ω 1} :=
      measurableSet_le hωn_m hZ1_m
    have hy0_m :
        Measurable[antiCorrFiltration (n + 1)] (fun ω ↦ antiCorrInnov r (n + 1) ω 0) :=
      measurable_const.piecewise hset measurable_const
    fin_cases i
    · exact hy0_m.stronglyMeasurable
    · exact (measurable_const.sub hy0_m).stronglyMeasurable
  · have hy0 : antiCorrInnov r (n + 1) ω 0 = 0 ∨ antiCorrInnov r (n + 1) ω 0 = 1 := by
      rw [antiCorrInnov_succ_zero]; split_ifs <;> simp
    fin_cases i
    · exact hy0
    · change antiCorrInnov r (n + 1) ω 1 = 0 ∨ antiCorrInnov r (n + 1) ω 1 = 1
      rw [antiCorrInnov_succ_one]
      rcases hy0 with h0 | h1
      · right; simp [h0]
      · left; simp [h1]

private lemma condExp_antiCorrInnov_zero {r : ℕ → ℝ} (hr : IsStepSize r) (n : ℕ) :
    antiCorrMeasure[fun ω ↦ antiCorrInnov r (n + 1) ω 0 | antiCorrFiltration n] =ᵐ[
      antiCorrMeasure] fun ω ↦ antiCorrState r n ω 1 := by
  have hind_family : iIndepFun (fun (k : ℕ) (ω : AntiCorrOmega) ↦ ω k) antiCorrMeasure :=
    iIndepFun_infinitePi (X := fun _ (u : unitInterval) ↦ u) (fun _ ↦ measurable_id)
  have hind_blocks : Indep
      (TauCeti.Probability.blockSigma
        (fun (k : ℕ) (ω : AntiCorrOmega) ↦ ω k) ({n} : Set ℕ))
      (TauCeti.Probability.blockSigma
        (fun (k : ℕ) (ω : AntiCorrOmega) ↦ ω k) {k | k < n})
      antiCorrMeasure :=
    TauCeti.Probability.indep_blockSigma_of_disjoint hind_family (fun _ ↦ measurable_pi_apply _)
      (Set.disjoint_singleton_left.mpr (lt_irrefl n))
  have hY_indep : Indep (MeasurableSpace.comap (fun ω : AntiCorrOmega ↦ ω n) inferInstance)
      (antiCorrFiltration n) antiCorrMeasure := by
    refine indep_of_indep_of_le_left hind_blocks ?_
    exact (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (k : ℕ) (ω : AntiCorrOmega) ↦ ω k) (S := ({n} : Set ℕ))
      (Set.mem_singleton n)).comap_le
  let f : ℝ × unitInterval → ℝ := fun p ↦ if (p.2 : ℝ) ≤ p.1 then 1 else 0
  have hf_meas : StronglyMeasurable f :=
    (measurable_const.piecewise
      (measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_fst)
      measurable_const).stronglyMeasurable
  have hf_int : Integrable (fun ω ↦ f (antiCorrState r n ω 1, ω n)) antiCorrMeasure := by
    refine Integrable.of_bound ?_ 1 (ae_of_all antiCorrMeasure fun ω ↦ ?_)
    · exact (hf_meas.comp_measurable
        (((measurable_antiCorrState r n 1).mono (antiCorrFiltration.le n) le_rfl).prodMk
          (measurable_pi_apply n))).aestronglyMeasurable
    · dsimp only [f]; split_ifs <;> norm_num
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (antiCorrFiltration.le n) (measurable_antiCorrState r n 1) (measurable_pi_apply n) hY_indep
    hf_meas hf_int
  have hmap :
      antiCorrMeasure.map (fun ω : AntiCorrOmega ↦ ω n) = (volume : Measure unitInterval) := by
    simpa [antiCorrMeasure_def] using
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ (volume : Measure unitInterval)) n
  refine hce.trans (ae_of_all antiCorrMeasure fun ω ↦ ?_)
  dsimp only
  rw [hmap]
  have hz_mem := antiCorrState_mem_Icc hr n ω 1
  let zI : unitInterval := ⟨antiCorrState r n ω 1, hz_mem⟩
  have hind_fn : (fun y : unitInterval ↦ f (antiCorrState r n ω 1, y)) =
      (Set.Iic zI).indicator (1 : unitInterval → ℝ) := by
    ext y
    simp only [f, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    have hiff : (y : ℝ) ≤ antiCorrState r n ω 1 ↔ y ≤ zI :=
      Subtype.coe_le_coe (x := y) (y := zI)
    simp only [hiff]
  rw [hind_fn, integral_indicator_one measurableSet_Iic, measureReal_def,
    unitInterval.volume_Iic, ENNReal.toReal_ofReal hz_mem.1]

/-- **Non-polar correlated-innovation counterexample to dropping `IsCondUncorrelated`**:
on `Fin 2` with `swapStochastic`, `urnStepSize 1`, infinite uniform product space
`antiCorrMeasure`, and deterministic non-polar initial state `Z 0 = ![0, 1]`, the anti-correlated
system `(antiCorrState (urnStepSize 1), antiCorrInnov (urnStepSize 1))` satisfies
`IsCooperativeDynamics`, `Z 0` is not polarized at `0` or `1`, yet `Z_n` converges almost surely
to `1 / 2` (`P {ω | Z_∞ ω = 1 / 2} = 1`). -/
theorem cooperative_nonpolar_correlated_counterexample :
    let r : ℕ → ℝ := urnStepSize 1
    let P : Measure AntiCorrOmega := antiCorrMeasure
    let ℱ := antiCorrFiltration
    let Z := antiCorrState r
    let Y := antiCorrInnov r
    IsStepSize r ∧
      IsStochasticMatrix swapStochastic ∧
      (interactionDigraph swapStochastic).IsStronglyConnected ∧
      ¬ (∀ᵐ ω ∂P, ∀ i : Fin 2, Z 0 ω i = 0) ∧
      ¬ (∀ᵐ ω ∂P, ∀ i : Fin 2, Z 0 ω i = 1) ∧
      IsCooperativeDynamics r swapStochastic ℱ P Z Y ∧
      ∃ Z_inf : AntiCorrOmega → ℝ,
        StronglyMeasurable Z_inf ∧ (∀ ω, Z_inf ω ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ᵐ ω ∂P, ∀ i : Fin 2, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω))) ∧
        (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        P {ω | Z_inf ω = 1 / 2} = 1 := by
  dsimp only
  let r : ℕ → ℝ := urnStepSize 1
  let P : Measure AntiCorrOmega := antiCorrMeasure
  let ℱ := antiCorrFiltration
  let Z := antiCorrState r
  let Y := antiCorrInnov r
  have hr : IsStepSize r := isStepSize_urnStepSize le_rfl
  have hbase : IsReinforcedBase r ℱ Z Y := isReinforcedBase_antiCorr r
  have hnot0 : ¬ (∀ᵐ ω ∂P, ∀ i : Fin 2, Z 0 ω i = 0) := fun h ↦ by
    have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, hω⟩ := h.exists
    have h1 := hω 1
    simp [Z] at h1
  have hnot1 : ¬ (∀ᵐ ω ∂P, ∀ i : Fin 2, Z 0 ω i = 1) := fun h ↦ by
    have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, hω⟩ := h.exists
    have h0 := hω 0
    simp [Z] at h0
  have hdyn : IsCooperativeDynamics r swapStochastic ℱ P Z Y := by
    rw [isCooperativeDynamics_iff]
    refine ⟨hbase, fun n i ↦ ?_⟩
    fin_cases i
    · refine (condExp_antiCorrInnov_zero hr n).trans (ae_of_all P fun ω ↦ ?_)
      simp [Z, Fin.sum_univ_two]
    · change P[fun ω ↦ Y (n + 1) ω 1 | ℱ n] =ᵐ[P] fun ω ↦ ∑ j, swapStochastic 1 j * Z n ω j
      have hfn : (fun ω ↦ Y (n + 1) ω 1) = (fun _ ↦ (1 : ℝ)) - fun ω ↦ Y (n + 1) ω 0 := by
        ext ω; exact antiCorrInnov_succ_one r n ω
      have hY0_int : Integrable (fun ω ↦ Y (n + 1) ω 0) P :=
        Integrable.of_bound
          ((((isReinforcedBase_iff r ℱ Z Y).mp hbase).2.1 n 0).mono
            (ℱ.le (n + 1))).aestronglyMeasurable 1
          (ae_of_all P fun ω ↦ by
            have hmem := hbase.Y_mem_Icc n ω 0
            rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2)
      rw [hfn]
      filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hY0_int (ℱ n),
        condExp_antiCorrInnov_zero hr n] with ω hsub hce0
      simp only [Pi.sub_apply, condExp_const (ℱ.le n) (1 : ℝ)] at hsub
      rw [hsub, hce0]
      simp only [Fin.sum_univ_two, swapStochastic_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_mul, zero_mul, add_zero]
      linarith [antiCorrState_sum_eq_one r n ω]
  obtain ⟨Z_inf, hZ_meas, hZ_Icc, htend, _⟩ :=
    cooperative_ae_synchronization hr isStochasticMatrix_swapStochastic
      isStronglyConnected_interactionDigraph_swapStochastic hdyn
  have hae_half : ∀ᵐ ω ∂P, Z_inf ω = 1 / 2 := by
    filter_upwards [htend] with ω hω
    have hsum : Tendsto (fun n ↦ Z n ω 0 + Z n ω 1) atTop (𝓝 (Z_inf ω + Z_inf ω)) :=
      (hω 0).add (hω 1)
    have hconst : (fun n ↦ Z n ω 0 + Z n ω 1) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ antiCorrState_sum_eq_one r n ω
    rw [hconst] at hsum
    have heq := tendsto_nhds_unique hsum tendsto_const_nhds
    linarith
  have hprob1 : P {ω | Z_inf ω = 1 / 2} = 1 := by
    have hs_meas : MeasurableSet {ω : AntiCorrOmega | Z_inf ω = 1 / 2} :=
      hZ_meas.measurable (measurableSet_singleton (1 / 2 : ℝ))
    have hcompl0 : P {ω : AntiCorrOmega | Z_inf ω = 1 / 2}ᶜ = 0 := ae_iff.mp hae_half
    have hsum_compl := measure_add_measure_compl hs_meas (μ := P)
    rw [measure_univ, hcompl0, add_zero] at hsum_compl
    exact hsum_compl
  exact ⟨hr, isStochasticMatrix_swapStochastic,
    isStronglyConnected_interactionDigraph_swapStochastic, hnot0, hnot1, hdyn,
    Z_inf, hZ_meas, hZ_Icc, htend, by norm_num, hprob1⟩

end NonPolarCorrelatedCounterexample

/-! ### 3. One-Vertex (`N = 1`) and Zero-Ball (`m = 0`) Boundary Verifications -/

section BoundaryCases

/-- The trivial one-agent stochastic matrix `!![(1 : ℝ)]` on `Fin 1`. -/
def oneVertexStochastic : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]

/-- Definitional expansion of `oneVertexStochastic`. -/
theorem oneVertexStochastic_def : oneVertexStochastic = Matrix.of ![![1]] := by rfl

/-- Entrywise evaluation of `oneVertexStochastic`. -/
@[simp, grind =]
theorem oneVertexStochastic_apply (i j : Fin 1) : oneVertexStochastic i j = 1 := by
  fin_cases i; fin_cases j; rfl

/-- **One-vertex (`N = 1`) boundary behavior** (`Main-arxiv.tex`, lines 232, 242, 250–268):
`oneVertexStochastic` is row-stochastic and `interactionDigraph oneVertexStochastic` is strongly
connected, yet `competitiveK oneVertexStochastic = 0` is singular (`competitiveK 0 0 = 0`,
violating `k_{ii} < 0` at line 263) and `interactionGraph oneVertexStochastic` admits no
bipartition into two nonempty parts `I, J`. -/
theorem oneVertex_boundary_properties :
    IsStochasticMatrix oneVertexStochastic ∧
      (interactionDigraph oneVertexStochastic).IsStronglyConnected ∧
      competitiveK oneVertexStochastic 0 0 = 0 ∧
      ¬ IsUnit (competitiveK oneVertexStochastic) ∧
      (interactionGraph oneVertexStochastic).IsBipartite ∧
      ¬ ∃ I J : Set (Fin 1), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧
        (interactionGraph oneVertexStochastic).IsBipartiteWith I J := by
  refine ⟨(isStochasticMatrix_iff _).mpr ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp⟩,
    Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun i j ↦ ?_,
    by simp [competitiveK_apply_self], ?_, ?_, ?_⟩
  · fin_cases i; fin_cases j; exact .refl
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_unique]
    simp [competitiveK_apply_self]
  · exact SimpleGraph.IsBipartiteWith.isBipartite (s := Set.univ) (t := ∅)
      ⟨by simp, fun u v huv ↦ absurd (Subsingleton.elim u v)
        ((interactionGraph_adj oneVertexStochastic u v).mp huv).1⟩
  · rintro ⟨I, J, ⟨i, hi⟩, ⟨j, hj⟩, hdisj, _⟩
    have hij : i = j := Subsingleton.elim i j
    subst hij
    exact Set.disjoint_left.mp hdisj hi hj

/-- **Zero initial ball boundary (`m = 0`)** (`Main-arxiv.tex`, line 206):
`urnStepSize 0 0 = 1`, so `urnStepSize 0` violates `IsStepSize` (which requires `r n < 1`). -/
theorem not_isStepSize_urnStepSize_zero : ¬ IsStepSize (urnStepSize 0) := by
  intro h
  have hlt := h.lt_one 0
  rw [urnStepSize_apply] at hlt
  norm_num at hlt

end BoundaryCases

end Papers.arxiv_2509_13493
