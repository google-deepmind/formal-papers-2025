module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2508_03826.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Finitary State Models for Stochastic Languages

Formalization of Section 4 (`sec:models`, `main.tex:234-370`) and Appendix B (`thrm:app:affine`,
`main.tex:788-806`) of *Identity Testing for Stochastic Languages* (`arXiv:2508.03826`):

## Main definitions

* `CostRegisterAutomaton`: general cost register automata (`main.tex:238-257`).
* `AffineCRA`, `LinearCRA`: cost register automata with affine and linear register updates and
  finalization (`main.tex:320, 473, 788-806`).
* `WeightedAutomaton`: weighted automata over an arbitrary semiring `K` (`def:weighted`,
  `main.tex:325-342`), with both path-sum and matrix-product semantics.
* `IsRationalStochasticLanguage`, `IsNonnegRationalStochasticLanguage`: classes `𝒮_ℝ^{rat}`
  and `𝒮_{ℝ⁺}^{rat}` (`def:stochastic-rational`, `main.tex:346-355`).

## Main results

* `affineCRA_expressive_equiv_linearCRA`: CRAs with linear functions are as expressive as CRAs
  with affine functions (`thrm:app:affine`, `main.tex:788-806`), preserving non-negativity.
* `WeightedAutomaton.semantics_eq_matrix`: path-sum semantics equals matrix-product semantics.
* `linearCRA_equiv_weightedAutomaton`: bidirectional equivalence between linear CRAs and
  weighted automata over `ℝ` (preserving non-negativity, `main.tex:323`).
* `nonnegRational_ssubset_rational` and `rational_ssubset_stochastic`: both strict inclusions
  `𝒮_{ℝ⁺}^{rat} ⊊ 𝒮_ℝ^{rat} ⊊ 𝒮` from the Remark (`main.tex:366-368`), proved unconditionally.
-/

public section

namespace Papers.arxiv_2508_03826

open scoped BigOperators Matrix Polynomial

section CostRegisterAutomata

/-- A cost register automaton (CRA) over alphabet `A`, state set `Q`, and register set `X`
(`main.tex:238-257`). -/
@[ext]
structure CostRegisterAutomaton (A Q X : Type*) where
  /-- Initial control state `q₀`. -/
  q₀ : Q
  /-- Initial register valuation `x₀ : X → ℝ`. -/
  x₀ : X → ℝ
  /-- State transition function `δ : Q × A → Q`. -/
  δ : Q → A → Q
  /-- Register update function `ρ : Q × A × ℝ^X → ℝ^X`. -/
  ρ : Q → A → (X → ℝ) → (X → ℝ)
  /-- Finalization function `μ : Q × ℝ^X → ℝ`. -/
  μ : Q → (X → ℝ) → ℝ

namespace CostRegisterAutomaton

variable {A Q X : Type*}

/-- Run of a CRA starting from `(q, x)` on a list of input symbols. -/
def runList (M : CostRegisterAutomaton A Q X) : Q → (X → ℝ) → List A → Q × (X → ℝ)
  | q, x, [] => (q, x)
  | q, x, a :: as => M.runList (M.δ q a) (M.ρ q a x) as

@[simp]
theorem runList_nil (M : CostRegisterAutomaton A Q X) (q : Q) (x : X → ℝ) :
    M.runList q x [] = (q, x) := by
  rfl

@[simp]
theorem runList_cons (M : CostRegisterAutomaton A Q X) (q : Q) (x : X → ℝ) (a : A) (as : List A) :
    M.runList q x (a :: as) = M.runList (M.δ q a) (M.ρ q a x) as := by
  rfl

/-- Concatenation law for CRA runs. -/
theorem runList_append (M : CostRegisterAutomaton A Q X) (q : Q) (x : X → ℝ) (u v : List A) :
    M.runList q x (u ++ v) =
      let p := M.runList q x u
      M.runList p.1 p.2 v := by
  induction u generalizing q x with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Semantics of a CRA starting from state `q` and initial register valuation `x`. -/
def semanticsFrom (M : CostRegisterAutomaton A Q X) (q : Q) (x : X → ℝ)
    (w : NonemptyWord A) : ℝ :=
  let p := M.runList q x w.toList
  M.μ p.1 p.2

/-- Semantics `⟦M⟧ : A⁺ → ℝ` of a CRA (`main.tex:250-257`). -/
def semantics (M : CostRegisterAutomaton A Q X) (w : NonemptyWord A) : ℝ :=
  M.semanticsFrom M.q₀ M.x₀ w

/-- Semantics evaluation equation for `CostRegisterAutomaton.semantics`. -/
theorem semantics_eq (M : CostRegisterAutomaton A Q X) (w : NonemptyWord A) :
    M.semantics w = let p := M.runList M.q₀ M.x₀ w.toList; M.μ p.1 p.2 := by
  rfl

end CostRegisterAutomaton

/-- A CRA with affine register updates `x ↦ A_{q,a} x + b_{q,a}` and affine finalization
`x ↦ μ_qᵀ x + c_q` (`thrm:app:affine`, `main.tex:788-806`). -/
@[ext]
structure AffineCRA (A Q X : Type*) where
  /-- Initial control state. -/
  q₀ : Q
  /-- Initial register valuation. -/
  x₀ : X → ℝ
  /-- State transition function. -/
  δ : Q → A → Q
  /-- Linear update matrix `A_{q,a}`. -/
  updMat : Q → A → Matrix X X ℝ
  /-- Affine update bias vector `b_{q,a}`. -/
  updBias : Q → A → (X → ℝ)
  /-- Linear finalization vector `μ_q`. -/
  finVec : Q → (X → ℝ)
  /-- Affine finalization constant `c_q`. -/
  finBias : Q → ℝ

/-- A CRA with linear register updates `x ↦ A_{q,a} x` and linear finalization
`x ↦ μ_qᵀ x` (`main.tex:320, 473-495`). -/
@[ext]
structure LinearCRA (A Q X : Type*) where
  /-- Initial control state. -/
  q₀ : Q
  /-- Initial register valuation. -/
  x₀ : X → ℝ
  /-- State transition function. -/
  δ : Q → A → Q
  /-- Linear update matrix `A_{q,a}`. -/
  updMat : Q → A → Matrix X X ℝ
  /-- Linear finalization vector `μ_q`. -/
  finVec : Q → (X → ℝ)

namespace LinearCRA

variable {A Q X : Type*}

/-- Non-negativity condition on a linear CRA: all initial, update, and final entries are `≥ 0`
(`main.tex:364`). -/
def IsNonneg (M : LinearCRA A Q X) : Prop :=
  (∀ i, 0 ≤ M.x₀ i) ∧ (∀ q a i j, 0 ≤ M.updMat q a i j) ∧ (∀ q i, 0 ≤ M.finVec q i)

/-- Characterization of `LinearCRA.IsNonneg`. -/
theorem isNonneg_iff {M : LinearCRA A Q X} :
    M.IsNonneg ↔
      (∀ i, 0 ≤ M.x₀ i) ∧ (∀ q a i j, 0 ≤ M.updMat q a i j) ∧ (∀ q i, 0 ≤ M.finVec q i) :=
  Iff.rfl

/-- View a `LinearCRA` as an `AffineCRA` with zero bias terms. -/
def toAffineCRA (M : LinearCRA A Q X) : AffineCRA A Q X where
  q₀ := M.q₀
  x₀ := M.x₀
  δ := M.δ
  updMat := M.updMat
  updBias _ _ := 0
  finVec := M.finVec
  finBias _ := 0

/-- Underlying `CostRegisterAutomaton` of a `LinearCRA`. -/
def toCRA [Fintype X] (M : LinearCRA A Q X) : CostRegisterAutomaton A Q X where
  q₀ := M.q₀
  x₀ := M.x₀
  δ := M.δ
  ρ q a x := M.updMat q a *ᵥ x
  μ q x := dotProduct (M.finVec q) x

/-- State reached by `M` after reading `l` from state `q`. -/
def runState (M : LinearCRA A Q X) : Q → List A → Q
  | q, [] => q
  | q, a :: as => M.runState (M.δ q a) as

/-- Register vector reached by `M` after reading `l` from `(q, x)`. -/
def runVec [Fintype X] (M : LinearCRA A Q X) : Q → (X → ℝ) → List A → (X → ℝ)
  | _, x, [] => x
  | q, x, a :: as => M.runVec (M.δ q a) (M.updMat q a *ᵥ x) as

@[simp]
theorem runState_nil (M : LinearCRA A Q X) (q : Q) : M.runState q [] = q := by rfl

@[simp]
theorem runState_cons (M : LinearCRA A Q X) (q : Q) (a : A) (l : List A) :
    M.runState q (a :: l) = M.runState (M.δ q a) l := by rfl

@[simp]
theorem runVec_nil [Fintype X] (M : LinearCRA A Q X) (q : Q) (x : X → ℝ) :
    M.runVec q x [] = x := by rfl

@[simp]
theorem runVec_cons [Fintype X] (M : LinearCRA A Q X) (q : Q) (x : X → ℝ) (a : A) (l : List A) :
    M.runVec q x (a :: l) = M.runVec (M.δ q a) (M.updMat q a *ᵥ x) l := by rfl

/-- Semantics of a `LinearCRA` from `(q, x)` on a non-empty word. -/
def semanticsFrom [Fintype X] (M : LinearCRA A Q X) (q : Q) (x : X → ℝ)
    (w : NonemptyWord A) : ℝ :=
  M.toCRA.semanticsFrom q x w

/-- Semantics of a `LinearCRA` on `A⁺`. -/
def semantics [Fintype X] (M : LinearCRA A Q X) (w : NonemptyWord A) : ℝ :=
  M.toCRA.semantics w

/-- Semantics of a `LinearCRA` on any word `l : List A` (including `[]`, giving `μ_qᵀ x`). -/
def semanticsListFrom [Fintype X] (M : LinearCRA A Q X) (q : Q) (x : X → ℝ) (l : List A) : ℝ :=
  dotProduct (M.finVec (M.runState q l)) (M.runVec q x l)

/-- Semantics of a `LinearCRA` on `l : List A` from `(q₀, x₀)`. -/
def semanticsList [Fintype X] (M : LinearCRA A Q X) (l : List A) : ℝ :=
  M.semanticsListFrom M.q₀ M.x₀ l

/-- Decomposition of `toCRA.runList` into `(runState, runVec)`. -/
theorem runList_eq_pair [Fintype X] (M : LinearCRA A Q X) (q : Q) (x : X → ℝ) (l : List A) :
    M.toCRA.runList q x l = (M.runState q l, M.runVec q x l) := by
  induction l generalizing q x with
  | nil => rfl
  | cons a l ih => exact ih (M.δ q a) (M.updMat q a *ᵥ x)

/-- `semanticsFrom` expressed via `runState` and `runVec`. -/
theorem semanticsFrom_eq [Fintype X] (M : LinearCRA A Q X) (q : Q) (x : X → ℝ)
    (w : NonemptyWord A) :
    M.semanticsFrom q x w =
      dotProduct (M.finVec (M.runState q w.toList)) (M.runVec q x w.toList) := by
  unfold semanticsFrom CostRegisterAutomaton.semanticsFrom
  rw [runList_eq_pair M q x w.toList]
  rfl

/-- `semantics` expressed via `runState` and `runVec`. -/
theorem semantics_eq [Fintype X] (M : LinearCRA A Q X) (w : NonemptyWord A) :
    M.semantics w =
      dotProduct (M.finVec (M.runState M.q₀ w.toList)) (M.runVec M.q₀ M.x₀ w.toList) :=
  M.semanticsFrom_eq M.q₀ M.x₀ w

/-- `semanticsList` agrees with `semantics` on every non-empty word. -/
theorem semanticsList_eq_semantics [Fintype X] (M : LinearCRA A Q X) (w : NonemptyWord A) :
    M.semanticsList w.toList = M.semantics w :=
  (M.semantics_eq w).symm

/-- `semantics` equals `semanticsFrom` starting at `(M.q₀, M.x₀)`. -/
theorem semantics_eq_semanticsFrom [Fintype X] (M : LinearCRA A Q X) (w : NonemptyWord A) :
    M.semantics w = M.semanticsFrom M.q₀ M.x₀ w := by rfl

/-- `semanticsList` equals `semanticsListFrom` starting at `(M.q₀, M.x₀)`. -/
theorem semanticsList_eq_semanticsListFrom [Fintype X] (M : LinearCRA A Q X) (l : List A) :
    M.semanticsList l = M.semanticsListFrom M.q₀ M.x₀ l := by rfl

/-- `semanticsListFrom` on the empty word `[]` is `μ_qᵀ x`. -/
@[simp]
theorem semanticsListFrom_nil [Fintype X] (M : LinearCRA A Q X) (q : Q) (x : X → ℝ) :
    M.semanticsListFrom q x [] = dotProduct (M.finVec q) x := by rfl

/-- One-step recurrence for `semanticsListFrom` on `a :: l`. -/
@[simp]
theorem semanticsListFrom_cons [Fintype X] (M : LinearCRA A Q X) (q : Q) (x : X → ℝ)
    (a : A) (l : List A) :
    M.semanticsListFrom q x (a :: l) =
      M.semanticsListFrom (M.δ q a) (M.updMat q a *ᵥ x) l := by rfl

/-- Non-negative `LinearCRA` preserves non-negativity of register valuations along any run. -/
theorem runVec_nonneg [Fintype X] (M : LinearCRA A Q X)
    (hupd : ∀ q a i j, 0 ≤ M.updMat q a i j) {q : Q} {x : X → ℝ} (hx : ∀ i, 0 ≤ x i)
    (l : List A) : ∀ i, 0 ≤ M.runVec q x l i := by
  induction l generalizing q x with
  | nil => exact hx
  | cons a l ih =>
    exact ih (fun i ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hupd q a i j : 0 ≤ M.updMat q a i j) (hx j))

/-- A non-negative `LinearCRA` assigns non-negative weight to every word. -/
theorem semantics_nonneg [Fintype X] (M : LinearCRA A Q X) (hM : M.IsNonneg)
    (w : NonemptyWord A) : 0 ≤ M.semantics w := by
  rcases hM with ⟨hx0, hupd, hfin⟩
  rw [M.semantics_eq w]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hfin _ i) (M.runVec_nonneg hupd hx0 w.toList i)

/-- A non-negative `LinearCRA` assigns non-negative weight to every list `l`. -/
theorem semanticsList_nonneg [Fintype X] (M : LinearCRA A Q X) (hM : M.IsNonneg)
    (l : List A) : 0 ≤ M.semanticsList l := by
  rcases hM with ⟨hx0, hupd, hfin⟩
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hfin _ i) (M.runVec_nonneg hupd hx0 l i)

end LinearCRA

namespace AffineCRA

variable {A Q X : Type*}

/-- Non-negativity condition on an affine CRA. -/
def IsNonneg (M : AffineCRA A Q X) : Prop :=
  (∀ i, 0 ≤ M.x₀ i) ∧ (∀ q a i j, 0 ≤ M.updMat q a i j) ∧
    (∀ q a i, 0 ≤ M.updBias q a i) ∧ (∀ q i, 0 ≤ M.finVec q i) ∧ (∀ q, 0 ≤ M.finBias q)

/-- Underlying `CostRegisterAutomaton` of an `AffineCRA`. -/
def toCRA [Fintype X] (M : AffineCRA A Q X) : CostRegisterAutomaton A Q X where
  q₀ := M.q₀
  x₀ := M.x₀
  δ := M.δ
  ρ q a x := M.updMat q a *ᵥ x + M.updBias q a
  μ q x := dotProduct (M.finVec q) x + M.finBias q

/-- Semantics of an `AffineCRA` on `A⁺`. -/
def semantics [Fintype X] (M : AffineCRA A Q X) (w : NonemptyWord A) : ℝ :=
  M.toCRA.semantics w

/-- Homogenization of an `AffineCRA` with registers `X` into an equivalent `LinearCRA` with
registers `X ⊕ Unit` (`thrm:app:affine`, `main.tex:788-806`). -/
def toLinearCRA (M : AffineCRA A Q X) : LinearCRA A Q (X ⊕ Unit) where
  q₀ := M.q₀
  x₀ := Sum.elim M.x₀ (fun _ ↦ 1)
  δ := M.δ
  updMat q a := Matrix.fromBlocks (M.updMat q a) (Matrix.of fun i _ ↦ M.updBias q a i) 0 1
  finVec q := Sum.elim (M.finVec q) (fun _ ↦ M.finBias q)

/-- Homogenization preserves non-negativity. -/
theorem toLinearCRA_isNonneg (M : AffineCRA A Q X) (hM : M.IsNonneg) :
    M.toLinearCRA.IsNonneg := by
  rcases hM with ⟨hx0, hupd, hbias, hfin, hfinc⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | ⟨⟩)
    · exact hx0 i
    · exact zero_le_one
  · intro q a i j
    cases i <;> cases j
    · exact hupd q a _ _
    · exact hbias q a _
    · exact le_rfl
    · exact zero_le_one
  · rintro q (i | ⟨⟩)
    · exact hfin q i
    · exact hfinc q

/-- Invariant of the homogenized run: the extra register stays identically `1`. -/
theorem runList_toLinearCRA [Fintype X] (M : AffineCRA A Q X) (q : Q) (x : X → ℝ) (l : List A) :
    M.toLinearCRA.toCRA.runList q (Sum.elim x (fun _ ↦ 1)) l =
      let p := M.toCRA.runList q x l
      (p.1, Sum.elim p.2 (fun _ ↦ 1)) := by
  induction l generalizing q x with
  | nil => rfl
  | cons a l ih =>
    simp only [CostRegisterAutomaton.runList_cons]
    have hstep : M.toLinearCRA.toCRA.ρ q a (Sum.elim x (fun _ ↦ 1)) =
        Sum.elim (M.toCRA.ρ q a x) (fun _ ↦ 1) := by
      change (Matrix.fromBlocks (M.updMat q a) (Matrix.of fun i _ ↦ M.updBias q a i) 0 1) *ᵥ
        Sum.elim x (fun _ ↦ 1) = Sum.elim (M.updMat q a *ᵥ x + M.updBias q a) (fun _ ↦ 1)
      rw [Matrix.fromBlocks_mulVec]
      congr 1
      · ext i
        simp [Matrix.mulVec, dotProduct]
      · ext ⟨⟩
        simp
    change M.toLinearCRA.toCRA.runList (M.δ q a)
      (M.toLinearCRA.toCRA.ρ q a (Sum.elim x (fun _ ↦ 1))) l = _
    rw [hstep]
    exact ih (M.δ q a) (M.toCRA.ρ q a x)

/-- Homogenization preserves semantics on every word (`thrm:app:affine`, `main.tex:788-806`). -/
theorem semantics_toLinearCRA [Fintype X] (M : AffineCRA A Q X) (w : NonemptyWord A) :
    M.toLinearCRA.semantics w = M.semantics w := by
  unfold LinearCRA.semantics AffineCRA.semantics CostRegisterAutomaton.semantics
    CostRegisterAutomaton.semanticsFrom
  change M.toLinearCRA.toCRA.μ
      (M.toLinearCRA.toCRA.runList M.q₀ (Sum.elim M.x₀ (fun _ ↦ 1)) w.toList).1
      (M.toLinearCRA.toCRA.runList M.q₀ (Sum.elim M.x₀ (fun _ ↦ 1)) w.toList).2 = _
  rw [runList_toLinearCRA]
  dsimp only [LinearCRA.toCRA, AffineCRA.toCRA, toLinearCRA]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, mul_one]

end AffineCRA

/-- **Theorem (`thrm:app:affine`, `main.tex:788-806`)**: CRAs with linear updates and finalization
are exactly as expressive as CRAs with affine updates and finalization. -/
theorem affineCRA_expressive_equiv_linearCRA {A : Type*} (f : FormalSeries A ℝ) :
    (∃ (n m : ℕ) (M : AffineCRA A (Fin n) (Fin m)), M.semantics = f) ↔
      (∃ (n m : ℕ) (M : LinearCRA A (Fin n) (Fin m)), M.semantics = f) := by
  constructor
  · rintro ⟨n, m, M, rfl⟩
    let e : Fin m ⊕ Unit ≃ Fin (m + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
    let L0 := M.toLinearCRA
    let L : LinearCRA A (Fin n) (Fin (m + 1)) :=
      { q₀ := L0.q₀
        x₀ := L0.x₀ ∘ e.symm
        δ := L0.δ
        updMat := fun q a ↦ (L0.updMat q a).submatrix e.symm e.symm
        finVec := fun q ↦ L0.finVec q ∘ e.symm }
    refine ⟨n, m + 1, L, ?_⟩
    ext w
    have hrun : ∀ q x (l : List A),
        L.toCRA.runList q (x ∘ e.symm) l =
          let p := L0.toCRA.runList q x l
          (p.1, p.2 ∘ e.symm) := by
      intro q x l
      induction l generalizing q x with
      | nil => rfl
      | cons a l ih =>
        simp only [CostRegisterAutomaton.runList_cons]
        have hstep : L.toCRA.ρ q a (x ∘ e.symm) = (L0.toCRA.ρ q a x) ∘ e.symm := by
          ext i
          change ∑ j : Fin (m + 1), L0.updMat q a (e.symm i) (e.symm j) * x (e.symm j) =
            ∑ j : Fin m ⊕ Unit, L0.updMat q a (e.symm i) j * x j
          exact Equiv.sum_comp e.symm (fun j ↦ L0.updMat q a (e.symm i) j * x j)
        change L.toCRA.runList (L0.δ q a) (L.toCRA.ρ q a (x ∘ e.symm)) l = _
        rw [hstep]
        exact ih (L0.δ q a) (L0.toCRA.ρ q a x)
    have hsem : L.semantics w = L0.semantics w := by
      unfold LinearCRA.semantics CostRegisterAutomaton.semantics
        CostRegisterAutomaton.semanticsFrom
      let p := L0.toCRA.runList L0.q₀ L0.x₀ w.toList
      change dotProduct (L.finVec (L.toCRA.runList L0.q₀ (L0.x₀ ∘ e.symm) w.toList).1)
          (L.toCRA.runList L0.q₀ (L0.x₀ ∘ e.symm) w.toList).2 =
        dotProduct (L0.finVec p.1) p.2
      rw [hrun]
      exact Equiv.sum_comp e.symm (fun i ↦ L0.finVec p.1 i * p.2 i)
    rw [hsem]
    exact M.semantics_toLinearCRA w
  · rintro ⟨n, m, M, rfl⟩
    refine ⟨n, m, M.toAffineCRA, ?_⟩
    ext w
    have hrun : ∀ q x (l : List A),
        M.toAffineCRA.toCRA.runList q x l = M.toCRA.runList q x l := by
      intro q x l
      induction l generalizing q x with
      | nil => rfl
      | cons a l ih =>
        simp only [CostRegisterAutomaton.runList_cons]
        have hstep : M.toAffineCRA.toCRA.ρ q a x = M.toCRA.ρ q a x := by
          change M.updMat q a *ᵥ x + 0 = M.updMat q a *ᵥ x
          rw [add_zero]
        change M.toAffineCRA.toCRA.runList (M.δ q a) (M.toAffineCRA.toCRA.ρ q a x) l = _
        rw [hstep]
        exact ih (M.δ q a) (M.toCRA.ρ q a x)
    unfold AffineCRA.semantics LinearCRA.semantics CostRegisterAutomaton.semantics
      CostRegisterAutomaton.semanticsFrom
    rw [hrun]
    change dotProduct (M.finVec (M.toCRA.runList M.q₀ M.x₀ w.toList).1)
        (M.toCRA.runList M.q₀ M.x₀ w.toList).2 + 0 = _
    rw [add_zero]
    rfl

end CostRegisterAutomata

section WeightedAutomata

/-- A weighted automaton over alphabet `A`, state set `Q`, and semiring `K`
(`def:weighted`, `main.tex:325-342`). -/
@[ext]
structure WeightedAutomaton (A Q K : Type*) where
  /-- Initial weight vector `λ : Q → K`. -/
  initWeight : Q → K
  /-- Transition weight function `ρ : Q × A × Q → K`. -/
  transWeight : Q → A → Q → K
  /-- Final weight vector `μ : Q → K`. -/
  finalWeight : Q → K

namespace WeightedAutomaton

variable {A Q K : Type*}

/-- Non-negativity predicate for a real-valued weighted automaton (`def:stochastic-rational`,
`main.tex:354`). -/
def IsNonneg (M : WeightedAutomaton A Q ℝ) : Prop :=
  (∀ q, 0 ≤ M.initWeight q) ∧ (∀ q a q', 0 ≤ M.transWeight q a q') ∧ (∀ q, 0 ≤ M.finalWeight q)

/-- Characterization of `WeightedAutomaton.IsNonneg`. -/
theorem isNonneg_iff {M : WeightedAutomaton A Q ℝ} :
    M.IsNonneg ↔
      (∀ q, 0 ≤ M.initWeight q) ∧ (∀ q a q', 0 ≤ M.transWeight q a q') ∧
        (∀ q, 0 ≤ M.finalWeight q) :=
  Iff.rfl

/-- Transition matrix `M_a(q, q') = ρ(q, a, q')` for symbol `a : A`. -/
def transMat (M : WeightedAutomaton A Q K) (a : A) : Matrix Q Q K :=
  Matrix.of fun q q' ↦ M.transWeight q a q'

@[simp]
theorem transMat_apply (M : WeightedAutomaton A Q K) (a : A) (q q' : Q) :
    M.transMat a q q' = M.transWeight q a q' := by rfl

/-- Product of transition matrices along a list of symbols `l : List A`. -/
def wordMat [Fintype Q] [DecidableEq Q] [Semiring K]
    (M : WeightedAutomaton A Q K) (l : List A) : Matrix Q Q K :=
  (l.map M.transMat).prod

@[simp]
theorem wordMat_nil [Fintype Q] [DecidableEq Q] [Semiring K] (M : WeightedAutomaton A Q K) :
    M.wordMat [] = 1 := by
  change (([] : List A).map M.transMat).prod = 1
  simp

@[simp]
theorem wordMat_cons [Fintype Q] [DecidableEq Q] [Semiring K] (M : WeightedAutomaton A Q K)
    (a : A) (l : List A) :
    M.wordMat (a :: l) = M.transMat a * M.wordMat l := by
  change ((a :: l).map M.transMat).prod = M.transMat a * M.wordMat l
  simp [wordMat]

theorem wordMat_append [Fintype Q] [DecidableEq Q] [Semiring K] (M : WeightedAutomaton A Q K)
    (u v : List A) :
    M.wordMat (u ++ v) = M.wordMat u * M.wordMat v := by
  change ((u ++ v).map M.transMat).prod = M.wordMat u * M.wordMat v
  simp [wordMat, List.map_append, List.prod_append]

/-- Ordered edge-weight product `∏_{i=0}^{|l|-1} ρ(π i, l[i], π (i+1))` along a state path `π`,
valid over any (possibly non-commutative) semiring `K`. -/
def pathEdgeWeight [Semiring K] (M : WeightedAutomaton A Q K) :
    (l : List A) → (Fin (l.length + 1) → Q) → K
  | [], _ => 1
  | a :: l, π => M.transWeight (π 0) a (π 1) * M.pathEdgeWeight l (fun i ↦ π i.succ)

@[simp]
theorem pathEdgeWeight_nil [Semiring K] (M : WeightedAutomaton A Q K) (π : Fin 1 → Q) :
    M.pathEdgeWeight [] π = 1 := by rfl

@[simp]
theorem pathEdgeWeight_cons [Semiring K] (M : WeightedAutomaton A Q K) (a : A) (l : List A)
    (π : Fin ((a :: l).length + 1) → Q) :
    M.pathEdgeWeight (a :: l) π =
      M.transWeight (π 0) a (π 1) * M.pathEdgeWeight l (fun i ↦ π i.succ) := by rfl

/-- Full path weight `λ(π 0) · (∏ ρ(π i, w_i, π (i+1))) · μ(π |w|)` (`def:weighted`,
`main.tex:336`). -/
def pathWeight [Semiring K] (M : WeightedAutomaton A Q K) (w : NonemptyWord A)
    (π : Fin (w.length + 1) → Q) : K :=
  M.initWeight (π 0) * M.pathEdgeWeight w.toList π * M.finalWeight (π (Fin.last w.length))

/-- Unfolding identity for `pathWeight`. -/
theorem pathWeight_eq [Semiring K] (M : WeightedAutomaton A Q K) (w : NonemptyWord A)
    (π : Fin (w.length + 1) → Q) :
    M.pathWeight w π =
      M.initWeight (π 0) * M.pathEdgeWeight w.toList π *
        M.finalWeight (π (Fin.last w.length)) := by rfl

/-- Path-sum semantics `⟦M⟧(w) = ∑_π w(π)` of a weighted automaton (`def:weighted`,
`main.tex:339`). -/
def semantics [Fintype Q] [Semiring K] (M : WeightedAutomaton A Q K)
    (w : NonemptyWord A) : K :=
  ∑ π : Fin (w.length + 1) → Q, M.pathWeight w π

/-- Unfolding identity for `WeightedAutomaton.semantics`. -/
theorem semantics_eq_sum_paths [Fintype Q] [Semiring K] (M : WeightedAutomaton A Q K)
    (w : NonemptyWord A) :
    M.semantics w = ∑ π : Fin (w.length + 1) → Q, M.pathWeight w π := by rfl

/-- Matrix entry `(wordMat l) q q'` equals the sum of edge weights of all paths from `q` to `q'`
labeled `l`. -/
theorem wordMat_apply_eq_sum_paths [Fintype Q] [DecidableEq Q] [Semiring K]
    (M : WeightedAutomaton A Q K) :
    ∀ (l : List A) (q q' : Q),
      M.wordMat l q q' =
        ∑ π : Fin (l.length + 1) → Q,
          if π 0 = q ∧ π (Fin.last l.length) = q' then M.pathEdgeWeight l π else 0
  | [], q, q' => by
    simp only [wordMat_nil, Matrix.one_apply, List.length_nil]
    have h : (∑ π : Fin 1 → Q,
        if π 0 = q ∧ π (Fin.last 0) = q' then M.pathEdgeWeight [] π else 0) =
        ∑ r : Q, if r = q ∧ r = q' then (1 : K) else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Q) _ _ fun π ↦ ?_
      simp [pathEdgeWeight_nil]
    rw [h]
    by_cases hqq : q = q'
    · subst hqq
      simp
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hqq)]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · exact absurd (hr.1.symm.trans hr.2) hqq
      · rfl
  | a :: l, q, q' => by
    rw [wordMat_cons, Matrix.mul_apply]
    have ih := fun r ↦ M.wordMat_apply_eq_sum_paths l r q'
    simp_rw [ih, transMat, Matrix.of_apply, Finset.mul_sum]
    let e : (Fin (l.length + 1 + 1) → Q) ≃ Q × (Fin (l.length + 1) → Q) :=
      { toFun := fun π ↦ (π 0, fun i ↦ π i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun π ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨r, π⟩ ↦ by ext <;> simp }
    have hsplit : (∑ π : Fin ((a :: l).length + 1) → Q,
        if π 0 = q ∧ π (Fin.last (a :: l).length) = q' then M.pathEdgeWeight (a :: l) π else 0) =
        ∑ p : Q × (Fin (l.length + 1) → Q),
          if p.1 = q ∧ p.2 (Fin.last l.length) = q' then
            M.transWeight p.1 a (p.2 0) * M.pathEdgeWeight l p.2
          else 0 := by
      refine Fintype.sum_equiv e _ _ fun π ↦ ?_
      have hcond : (π 0 = q ∧ π (Fin.last (a :: l).length) = q') ↔
          (π 0 = q ∧ (fun i : Fin (l.length + 1) ↦ π i.succ) (Fin.last l.length) = q') := by
        rfl
      dsimp only [e, Equiv.coe_fn_mk]
      rw [if_congr hcond (pathEdgeWeight_cons M a l π) rfl, Fin.succ_zero_eq_one]
    rw [hsplit, Fintype.sum_prod_type]
    have hq : ∀ r : Q, (∑ π : Fin (l.length + 1) → Q,
        if r = q ∧ π (Fin.last l.length) = q' then
          M.transWeight r a (π 0) * M.pathEdgeWeight l π
        else 0) =
        if r = q then ∑ π : Fin (l.length + 1) → Q,
          if π (Fin.last l.length) = q' then
            M.transWeight q a (π 0) * M.pathEdgeWeight l π
          else 0
        else 0 := by
      intro r
      split_ifs with hr
      · subst hr; simp
      · simp [hr]
    simp only [hq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have h1 : ∀ r : Q, M.transWeight q a r *
        (if π 0 = r ∧ π (Fin.last l.length) = q' then M.pathEdgeWeight l π else 0) =
        if r = π 0 then
          if π (Fin.last l.length) = q' then M.transWeight q a (π 0) * M.pathEdgeWeight l π else 0
        else 0 := by
      intro r
      by_cases hr : r = π 0
      · subst hr
        by_cases hl : π (Fin.last l.length) = q'
        · simp [hl]
        · simp [hl]
      · have hr' : π 0 ≠ r := Ne.symm hr
        simp [hr, hr']
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Matrix-product formula for weighted automaton semantics**:
`⟦M⟧(w) = λᵀ · M_{w₁} ··· M_{wₙ} · μ`. -/
theorem semantics_eq_matrix [Fintype Q] [DecidableEq Q] [Semiring K]
    (M : WeightedAutomaton A Q K) (w : NonemptyWord A) :
    M.semantics w = dotProduct M.initWeight (M.wordMat w.toList *ᵥ M.finalWeight) := by
  unfold semantics pathWeight
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [M.wordMat_apply_eq_sum_paths w.toList, Finset.sum_mul, Finset.mul_sum]
  calc ∑ π : Fin (w.length + 1) → Q,
        M.initWeight (π 0) * M.pathEdgeWeight w.toList π * M.finalWeight (π (Fin.last w.length))
      = ∑ π : Fin (w.length + 1) → Q, ∑ q : Q, ∑ q' : Q,
          M.initWeight q *
            ((if π 0 = q ∧ π (Fin.last w.length) = q' then M.pathEdgeWeight w.toList π else 0) *
              M.finalWeight q') := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [Finset.sum_eq_single (π 0)]
        · rw [Finset.sum_eq_single (π (Fin.last w.length))]
          · simp [mul_assoc]
          · intro q' _ hq'
            simp [Ne.symm hq']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro q _ hq
          refine Finset.sum_eq_zero fun q' _ ↦ ?_
          simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ q : Q, ∑ π : Fin (w.length + 1) → Q, ∑ q' : Q,
          M.initWeight q *
            ((if π 0 = q ∧ π (Fin.last w.length) = q' then M.pathEdgeWeight w.toList π else 0) *
              M.finalWeight q') := Finset.sum_comm
    _ = ∑ q : Q, ∑ q' : Q, ∑ π : Fin (w.length + 1) → Q,
          M.initWeight q *
            ((if π 0 = q ∧ π (Fin.last w.length) = q' then M.pathEdgeWeight w.toList π else 0) *
              M.finalWeight q') := by
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm

/-- Edge-weight products of non-negative weighted automata are non-negative. -/
theorem pathEdgeWeight_nonneg (M : WeightedAutomaton A Q ℝ) (hM : M.IsNonneg) :
    ∀ (l : List A) (π : Fin (l.length + 1) → Q), 0 ≤ M.pathEdgeWeight l π := by
  intro l
  induction l with
  | nil => intro _; exact zero_le_one
  | cons a l ih =>
    intro π
    exact mul_nonneg (hM.2.1 (π 0) a (π 1) : 0 ≤ M.transWeight (π 0) a (π 1))
      (ih fun i ↦ π i.succ)

/-- A non-negative weighted automaton assigns non-negative weight to every word. -/
theorem semantics_nonneg [Fintype Q] (M : WeightedAutomaton A Q ℝ) (hM : M.IsNonneg)
    (w : NonemptyWord A) : 0 ≤ M.semantics w := by
  unfold semantics pathWeight
  refine Finset.sum_nonneg fun π _ ↦
    mul_nonneg (mul_nonneg (hM.1 _) (M.pathEdgeWeight_nonneg hM w.toList π)) (hM.2.2 _)

/-- Convert a real `WeightedAutomaton` to a 1-state `LinearCRA` with registers `Q`
(`main.tex:323`). -/
def toLinearCRA (M : WeightedAutomaton A Q ℝ) : LinearCRA A Unit Q where
  q₀ := ()
  x₀ := M.initWeight
  δ _ _ := ()
  updMat _ a := (M.transMat a)ᵀ
  finVec _ := M.finalWeight

/-- `WeightedAutomaton.toLinearCRA` preserves non-negativity. -/
theorem toLinearCRA_isNonneg (M : WeightedAutomaton A Q ℝ) (hM : M.IsNonneg) :
    M.toLinearCRA.IsNonneg :=
  ⟨hM.1, fun _ a i j ↦ hM.2.1 j a i, fun _ i ↦ hM.2.2 i⟩

/-- `WeightedAutomaton.toLinearCRA` preserves semantics on every word. -/
theorem semantics_toLinearCRA [Fintype Q] (M : WeightedAutomaton A Q ℝ)
    (w : NonemptyWord A) :
    M.toLinearCRA.semantics w = M.semantics w := by
  classical
  rw [semantics_eq_matrix]
  have hrun : ∀ (x : Q → ℝ) (l : List A),
      M.toLinearCRA.runVec () x l = (M.wordMat l)ᵀ *ᵥ x := by
    intro x l
    induction l generalizing x with
    | nil => simp [LinearCRA.runVec]
    | cons a l ih =>
      simp only [LinearCRA.runVec_cons, wordMat_cons, Matrix.transpose_mul]
      rw [ih]
      change (M.wordMat l)ᵀ *ᵥ ((M.transMat a)ᵀ *ᵥ x) = ((M.wordMat l)ᵀ * (M.transMat a)ᵀ) *ᵥ x
      rw [Matrix.mulVec_mulVec]
  rw [LinearCRA.semantics_eq]
  change dotProduct M.finalWeight (M.toLinearCRA.runVec () M.initWeight w.toList) = _
  rw [hrun, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

end WeightedAutomaton

namespace LinearCRA

variable {A Q X : Type*}

/-- Convert a `LinearCRA` into an equivalent `WeightedAutomaton` with state set `Q × X`
(`main.tex:323`). -/
def toWeightedAutomaton [DecidableEq Q] (M : LinearCRA A Q X) :
    WeightedAutomaton A (Q × X) ℝ where
  initWeight p := if p.1 = M.q₀ then M.x₀ p.2 else 0
  transWeight p a p' := if p'.1 = M.δ p.1 a then M.updMat p.1 a p'.2 p.2 else 0
  finalWeight p := M.finVec p.1 p.2

/-- `LinearCRA.toWeightedAutomaton` preserves non-negativity. -/
theorem toWeightedAutomaton_isNonneg [DecidableEq Q] (M : LinearCRA A Q X) (hM : M.IsNonneg) :
    M.toWeightedAutomaton.IsNonneg := by
  refine ⟨fun p ↦ ?_, fun p a p' ↦ ?_, fun p ↦ hM.2.2 p.1 p.2⟩
  · dsimp only [toWeightedAutomaton]; split_ifs <;> [exact hM.1 p.2; exact le_rfl]
  · dsimp only [toWeightedAutomaton]; split_ifs <;> [exact hM.2.1 p.1 a p'.2 p.2; exact le_rfl]

/-- `LinearCRA.toWeightedAutomaton` preserves semantics on every word. -/
theorem semantics_toWeightedAutomaton [Fintype Q] [Fintype X] [DecidableEq Q]
    (M : LinearCRA A Q X) (w : NonemptyWord A) :
    M.toWeightedAutomaton.semantics w = M.semantics w := by
  classical
  rw [WeightedAutomaton.semantics_eq_matrix]
  have hvec : ∀ (l : List A) (q : Q) (x : X → ℝ),
      (M.toWeightedAutomaton.wordMat l)ᵀ *ᵥ (fun p : Q × X ↦ if p.1 = q then x p.2 else 0) =
        fun p : Q × X ↦ if p.1 = M.runState q l then M.runVec q x l p.2 else 0 := by
    intro l
    induction l with
    | nil =>
      intro q x
      ext p
      simp [LinearCRA.runState_nil, LinearCRA.runVec_nil]
    | cons a l ih =>
      intro q x
      rw [WeightedAutomaton.wordMat_cons, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      have hstep : (M.toWeightedAutomaton.transMat a)ᵀ *ᵥ
          (fun p : Q × X ↦ if p.1 = q then x p.2 else 0) =
          fun p : Q × X ↦ if p.1 = M.δ q a then (M.updMat q a *ᵥ x) p.2 else 0 := by
        ext ⟨q', j⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          WeightedAutomaton.transMat, Matrix.of_apply, toWeightedAutomaton]
        rw [Fintype.sum_prod_type]
        have hq : ∀ r : Q, (∑ i : X,
            (if q' = M.δ r a then M.updMat r a j i else 0) * (if r = q then x i else 0)) =
            if r = q then
              if q' = M.δ q a then ∑ i : X, M.updMat q a j i * x i else 0
            else 0 := by
          intro r
          by_cases hr : r = q
          · subst hr
            by_cases hq' : q' = M.δ r a
            · simp [hq']
            · simp [hq']
          · simp [hr]
        simp only [hq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hstep]
      exact ih (M.δ q a) (M.updMat q a *ᵥ x)
  have h0 := hvec w.toList M.q₀ M.x₀
  have hlhs : dotProduct M.toWeightedAutomaton.initWeight
      (M.toWeightedAutomaton.wordMat w.toList *ᵥ M.toWeightedAutomaton.finalWeight) =
      dotProduct M.toWeightedAutomaton.finalWeight
        ((M.toWeightedAutomaton.wordMat w.toList)ᵀ *ᵥ M.toWeightedAutomaton.initWeight) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hlhs]
  change dotProduct M.toWeightedAutomaton.finalWeight
      ((M.toWeightedAutomaton.wordMat w.toList)ᵀ *ᵥ
        (fun p : Q × X ↦ if p.1 = M.q₀ then M.x₀ p.2 else 0)) = _
  rw [h0, M.semantics_eq w]
  dsimp only [dotProduct, toWeightedAutomaton]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ r : Q, (∑ i : X, M.finVec r i *
      (if r = M.runState M.q₀ w.toList then M.runVec M.q₀ M.x₀ w.toList i else 0)) =
      if r = M.runState M.q₀ w.toList then
        ∑ i : X, M.finVec (M.runState M.q₀ w.toList) i * M.runVec M.q₀ M.x₀ w.toList i
      else 0 := by
    intro r
    split_ifs with hr
    · subst hr; rfl
    · simp
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end LinearCRA

/-- **Equivalence of linear CRAs and weighted automata over `ℝ`** (`main.tex:323`). -/
theorem linearCRA_equiv_weightedAutomaton {A : Type*} (f : FormalSeries A ℝ) :
    (∃ (n m : ℕ) (M : LinearCRA A (Fin n) (Fin m)), M.semantics = f) ↔
      (∃ (k : ℕ) (W : WeightedAutomaton A (Fin k) ℝ), W.semantics = f) := by
  constructor
  · rintro ⟨n, m, M, rfl⟩
    let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
    let W0 := M.toWeightedAutomaton
    let W : WeightedAutomaton A (Fin (n * m)) ℝ :=
      { initWeight := W0.initWeight ∘ e.symm
        transWeight := fun q a q' ↦ W0.transWeight (e.symm q) a (e.symm q')
        finalWeight := W0.finalWeight ∘ e.symm }
    refine ⟨n * m, W, ?_⟩
    ext w
    rw [← M.semantics_toWeightedAutomaton w]
    have hedge : ∀ (l : List A) (π : Fin (l.length + 1) → Fin (n * m)),
        W.pathEdgeWeight l π = W0.pathEdgeWeight l (fun i ↦ e.symm (π i)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro π
        simp only [WeightedAutomaton.pathEdgeWeight_cons, ih]
        rfl
    unfold WeightedAutomaton.semantics WeightedAutomaton.pathWeight
    let ePath : (Fin (w.length + 1) → Fin (n * m)) ≃ (Fin (w.length + 1) → Fin n × Fin m) :=
      Equiv.arrowCongr (Equiv.refl _) e.symm
    refine Fintype.sum_equiv ePath _ _ fun π ↦ ?_
    have h := hedge w.toList π
    exact congrArg (fun z ↦ W.initWeight (π 0) * z * W.finalWeight (π (Fin.last w.length))) h
  · rintro ⟨k, W, rfl⟩
    let L : LinearCRA A (Fin 1) (Fin k) :=
      { q₀ := 0
        x₀ := W.initWeight
        δ := fun _ _ ↦ 0
        updMat := fun _ a ↦ (W.transMat a)ᵀ
        finVec := fun _ ↦ W.finalWeight }
    refine ⟨1, k, L, ?_⟩
    ext w
    rw [← W.semantics_toLinearCRA w]
    have hrun : ∀ (x : Fin k → ℝ) (l : List A),
        L.runVec 0 x l = W.toLinearCRA.runVec () x l := by
      intro x l
      induction l generalizing x with
      | nil => rfl
      | cons a l ih => exact ih ((W.transMat a)ᵀ *ᵥ x)
    rw [L.semantics_eq w, W.toLinearCRA.semantics_eq w]
    change dotProduct W.finalWeight (L.runVec 0 W.initWeight w.toList) =
      dotProduct W.finalWeight (W.toLinearCRA.runVec () W.initWeight w.toList)
    rw [hrun]

end WeightedAutomata

section RationalStochasticLanguages

variable {A : Type*}

/-- The class `𝒮_ℝ^{rat}(A)` of rational stochastic languages over `ℝ` (`def:stochastic-rational`,
`main.tex:346-355`). -/
def IsRationalStochasticLanguage (f : FormalSeries A ℝ) : Prop :=
  IsStochasticLanguage f ∧ ∃ (n : ℕ) (M : WeightedAutomaton A (Fin n) ℝ), M.semantics = f

/-- Characterization of `IsRationalStochasticLanguage`. -/
theorem isRationalStochasticLanguage_iff {f : FormalSeries A ℝ} :
    IsRationalStochasticLanguage f ↔
      IsStochasticLanguage f ∧ ∃ (n : ℕ) (M : WeightedAutomaton A (Fin n) ℝ), M.semantics = f :=
  ⟨fun ⟨h1, n, M, hM⟩ ↦ ⟨h1, n, M, hM⟩, fun ⟨h1, n, M, hM⟩ ↦ ⟨h1, n, M, hM⟩⟩

/-- The restricted class `𝒮_{ℝ⁺}^{rat}(A)` of rational stochastic languages represented by
non-negative weighted automata (`def:stochastic-rational`, `main.tex:354`). -/
def IsNonnegRationalStochasticLanguage (f : FormalSeries A ℝ) : Prop :=
  IsStochasticLanguage f ∧
    ∃ (n : ℕ) (M : WeightedAutomaton A (Fin n) ℝ), M.IsNonneg ∧ M.semantics = f

/-- Characterization of `IsNonnegRationalStochasticLanguage`. -/
theorem isNonnegRationalStochasticLanguage_iff {f : FormalSeries A ℝ} :
    IsNonnegRationalStochasticLanguage f ↔
      IsStochasticLanguage f ∧
        ∃ (n : ℕ) (M : WeightedAutomaton A (Fin n) ℝ), M.IsNonneg ∧ M.semantics = f :=
  ⟨fun ⟨h1, n, M, h2, hM⟩ ↦ ⟨h1, n, M, h2, hM⟩,
    fun ⟨h1, n, M, h2, hM⟩ ↦ ⟨h1, n, M, h2, hM⟩⟩

/-- Every non-negative rational stochastic language is a rational stochastic language. -/
theorem IsNonnegRationalStochasticLanguage.isRational {f : FormalSeries A ℝ}
    (hf : IsNonnegRationalStochasticLanguage f) :
    IsRationalStochasticLanguage f :=
  ⟨hf.1, let ⟨n, M, _, hM⟩ := hf.2; ⟨n, M, hM⟩⟩

/-- Reindexing a weighted automaton along a bijection of state sets preserves semantics and
non-negativity. -/
def WeightedAutomaton.reindex {Q Q' K : Type*} (e : Q ≃ Q')
    (M : WeightedAutomaton A Q K) : WeightedAutomaton A Q' K where
  initWeight q := M.initWeight (e.symm q)
  transWeight q a q' := M.transWeight (e.symm q) a (e.symm q')
  finalWeight q := M.finalWeight (e.symm q)

/-- Reindexing preserves semantics. -/
theorem WeightedAutomaton.semantics_reindex {Q Q' K : Type*} [Fintype Q] [Fintype Q'] [Semiring K]
    (e : Q ≃ Q') (M : WeightedAutomaton A Q K) (w : NonemptyWord A) :
    (M.reindex e).semantics w = M.semantics w := by
  have hedge : ∀ (l : List A) (π : Fin (l.length + 1) → Q'),
      (M.reindex e).pathEdgeWeight l π = M.pathEdgeWeight l (fun i ↦ e.symm (π i)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro π
      simp only [pathEdgeWeight_cons, ih]
      rfl
  unfold semantics pathWeight
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e.symm) _ _ fun π ↦ ?_
  have h := hedge w.toList π
  exact congrArg (fun z ↦ (M.reindex e).initWeight (π 0) * z *
    (M.reindex e).finalWeight (π (Fin.last w.length))) h

/-- Reindexing preserves non-negativity. -/
theorem WeightedAutomaton.reindex_isNonneg {Q Q' : Type*} (e : Q ≃ Q')
    (M : WeightedAutomaton A Q ℝ) (hM : M.IsNonneg) :
    (M.reindex e).IsNonneg :=
  ⟨fun q ↦ hM.1 (e.symm q), fun q a q' ↦ hM.2.1 (e.symm q) a (e.symm q'),
    fun q ↦ hM.2.2 (e.symm q)⟩

/-- Helper to establish `IsNonnegRationalStochasticLanguage` from any `Fintype` state set `Q`. -/
theorem isNonnegRational_of_fintype {Q : Type*} [Fintype Q] (M : WeightedAutomaton A Q ℝ)
    (hnonneg : M.IsNonneg) (hst : IsStochasticLanguage M.semantics) :
    IsNonnegRationalStochasticLanguage M.semantics := by
  refine ⟨hst, Fintype.card Q, M.reindex (Fintype.equivFin Q),
    M.reindex_isNonneg (Fintype.equivFin Q) hnonneg, ?_⟩
  ext w
  exact M.semantics_reindex (Fintype.equivFin Q) w

/-- Helper to establish `IsRationalStochasticLanguage` from any `Fintype` state set `Q`. -/
theorem isRational_of_fintype {Q : Type*} [Fintype Q] (M : WeightedAutomaton A Q ℝ)
    (hst : IsStochasticLanguage M.semantics) :
    IsRationalStochasticLanguage M.semantics := by
  refine ⟨hst, Fintype.card Q, M.reindex (Fintype.equivFin Q), ?_⟩
  ext w
  exact M.semantics_reindex (Fintype.equivFin Q) w

end RationalStochasticLanguages

section ExpressivityHierarchy

/-- Explicit signed rational stochastic language on `Bool` witnessing
`𝒮_{ℝ⁺}^{rat}(Bool) ⊊ 𝒮_ℝ^{rat}(Bool)` (`main.tex:367`):
`f(w) = (1 / 2) * (|w|_true - |w|_false)² / 4^|w|`. -/
noncomputable def balancedDiffSeries (w : NonemptyWord Bool) : ℝ :=
  (1 / 2 : ℝ) * (((w.toList.count true : ℝ) - (w.toList.count false : ℝ)) ^ 2) /
    (4 : ℝ) ^ w.length

private lemma sum_sq_sub_card_bool (n : ℕ) :
    ∑ v : Fin n → Bool,
      ((((Finset.univ.filter fun i ↦ v i = true).card : ℝ) -
        ((Finset.univ.filter fun i ↦ v i = false).card : ℝ)) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨b, v⟩ ↦ by ext <;> simp }
    rw [Fintype.sum_equiv e _ (fun p : Bool × (Fin n → Bool) ↦
      let cT : ℝ := ((Finset.univ.filter fun i : Fin n ↦ p.2 i = true).card : ℝ)
      let cF : ℝ := ((Finset.univ.filter fun i : Fin n ↦ p.2 i = false).card : ℝ)
      ((cT - cF) + if p.1 = true then 1 else -1) ^ 2)]
    · rw [Fintype.sum_prod_type]
      have hbool : ∑ b : Bool, ∑ v : Fin n → Bool,
          ((((Finset.univ.filter fun i : Fin n ↦ v i = true).card : ℝ) -
            ((Finset.univ.filter fun i : Fin n ↦ v i = false).card : ℝ)) +
            if b = true then 1 else -1) ^ 2 =
          ∑ v : Fin n → Bool, (2 * (((Finset.univ.filter fun i : Fin n ↦ v i = true).card : ℝ) -
            ((Finset.univ.filter fun i : Fin n ↦ v i = false).card : ℝ)) ^ 2 + 2) := by
        rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      rw [hbool, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    · intro v
      have hcardT : (Finset.univ.filter fun i : Fin (n + 1) ↦ v i = true).card =
          (if v 0 = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin n ↦ v i.succ = true).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
      have hcardF : (Finset.univ.filter fun i : Fin (n + 1) ↦ v i = false).card =
          (if v 0 = false then 1 else 0) +
            (Finset.univ.filter fun i : Fin n ↦ v i.succ = false).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
      simp only [e, Equiv.coe_fn_mk, hcardT, hcardF]
      by_cases hv : v 0 = true
      · simp [hv]; ring
      · simp [hv]; ring

private lemma count_ofFn_eq_card_filter {n : ℕ} (v : Fin (n + 1) → Bool) (b : Bool) :
    (List.ofFn v).count b = (Finset.univ.filter fun i ↦ v i = b).card := by
  rw [List.count_eq_countP, List.countP_ofFn]
  congr 1

/-- `balancedDiffSeries` is a stochastic language over `Bool`. -/
theorem balancedDiffSeries_isStochastic : IsStochasticLanguage balancedDiffSeries := by
  rw [isStochasticLanguage_iff]
  refine ⟨fun w ↦ by unfold balancedDiffSeries; positivity, ?_⟩
  rw [hasSum_nonemptyWord_iff_sigma (fun w ↦ by unfold balancedDiffSeries; positivity)]
  have hgeom : HasSum (fun n : ℕ ↦ (n : ℝ) * ((1 / 2 : ℝ) ^ n)) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := (1 / 2 : ℝ)) (by norm_num)
    convert h using 1
    norm_num
  have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) 2 := by
    rw [← hasSum_nat_add_iff' 1] at hgeom
    simpa [Nat.cast_add, Nat.cast_one] using hgeom
  have hhalf := hshift.mul_left (1 / 2 : ℝ)
  have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [h1] at hhalf
  convert hhalf using 1
  ext n
  have hterm : ∑ v : Fin (n + 1) → Bool, balancedDiffSeries (NonemptyWord.ofFn v) =
      ((1 / 2 : ℝ) / (4 : ℝ) ^ (n + 1)) *
        ∑ v : Fin (n + 1) → Bool,
          ((((Finset.univ.filter fun i ↦ v i = true).card : ℝ) -
            ((Finset.univ.filter fun i ↦ v i = false).card : ℝ)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold balancedDiffSeries
    rw [NonemptyWord.length_ofFn, NonemptyWord.toList_ofFn,
      count_ofFn_eq_card_filter v true, count_ofFn_eq_card_filter v false]
    ring
  rw [hterm, sum_sq_sub_card_bool (n + 1)]
  have h4 : (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by
    rw [← mul_pow]; norm_num
  rw [h4]
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have h12 : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow]; norm_num
  field_simp
  linarith [h12]

/-- 1-state, 3-register linear CRA over `ℝ` computing `balancedDiffSeries`. -/
noncomputable def balancedDiffLinearCRA : LinearCRA Bool Unit (Fin 3) where
  q₀ := ()
  x₀ := ![0, 0, 1]
  δ _ _ := ()
  updMat _ b :=
    let s : ℝ := if b then 1 else -1
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / 4
      | 0, 1 => s / 2
      | 0, 2 => 1 / 4
      | 1, 0 => 0
      | 1, 1 => 1 / 4
      | 1, 2 => s / 4
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1 / 4
  finVec _ := ![1 / 2, 0, 0]

/-- `balancedDiffSeries` belongs to `𝒮_ℝ^{rat}(Bool)`. -/
theorem balancedDiffSeries_isRational : IsRationalStochasticLanguage balancedDiffSeries := by
  have hrun : ∀ l : List Bool,
      let d : ℝ := (l.count true : ℝ) - (l.count false : ℝ)
      balancedDiffLinearCRA.runVec () balancedDiffLinearCRA.x₀ l =
        ![d ^ 2 / (4 : ℝ) ^ l.length, d / (4 : ℝ) ^ l.length, 1 / (4 : ℝ) ^ l.length] := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      ext i; fin_cases i <;> simp [balancedDiffLinearCRA]
    | append_singleton l b ih =>
      have happ : ∀ (x : Fin 3 → ℝ) (u v : List Bool),
          balancedDiffLinearCRA.runVec () x (u ++ v) =
            balancedDiffLinearCRA.runVec () (balancedDiffLinearCRA.runVec () x u) v := by
        intro x u v
        induction u generalizing x with
        | nil => rfl
        | cons a u ihu => exact ihu _
      rw [happ, ih]
      change balancedDiffLinearCRA.updMat () b *ᵥ _ = _
      have hcntT : ((l ++ [b]).count true : ℝ) =
          (l.count true : ℝ) + if b = true then 1 else 0 := by
        rw [List.count_append, List.count_singleton]
        cases b <;> simp
      have hcntF : ((l ++ [b]).count false : ℝ) =
          (l.count false : ℝ) + if b = false then 1 else 0 := by
        rw [List.count_append, List.count_singleton]
        cases b <;> simp
      ext i
      fin_cases i <;>
        · simp only [balancedDiffLinearCRA, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, List.length_append, List.length_singleton,
            pow_succ, hcntT, hcntF]
          cases b <;> simp <;> ring
  have hsem : balancedDiffLinearCRA.semantics = balancedDiffSeries := by
    ext w
    have hlen : w.length = w.toList.length := rfl
    rw [balancedDiffLinearCRA.semantics_eq w, hrun w.toList]
    simp only [balancedDiffLinearCRA, balancedDiffSeries, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hlen]
    ring
  have hwa : balancedDiffLinearCRA.toWeightedAutomaton.semantics = balancedDiffSeries := by
    ext w
    rw [balancedDiffLinearCRA.semantics_toWeightedAutomaton w, hsem]
  rw [← hwa]
  exact isRational_of_fintype _ (by rw [hwa]; exact balancedDiffSeries_isStochastic)

private def HasPosPath {A Q : Type*} (M : WeightedAutomaton A Q ℝ) :
    Q → Q → List A → Prop
  | q, q', [] => q = q'
  | q, q', a :: l => ∃ r, 0 < M.transWeight q a r ∧ HasPosPath M r q' l

private lemma hasPosPath_append {A Q : Type*} {M : WeightedAutomaton A Q ℝ}
    {q r s : Q} {u v : List A} (hu : HasPosPath M q r u) (hv : HasPosPath M r s v) :
    HasPosPath M q s (u ++ v) := by
  induction u generalizing q with
  | nil => exact hu ▸ hv
  | cons a u ih =>
    rcases hu with ⟨q₁, hq₁, hu'⟩
    exact ⟨q₁, hq₁, ih hu'⟩

private lemma hasPosPath_replicate_cycle {A Q : Type*} {M : WeightedAutomaton A Q ℝ}
    {q : Q} {v : List A} (hv : HasPosPath M q q v) :
    ∀ m : ℕ, HasPosPath M q q (List.replicate m v).flatten
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    exact hasPosPath_append hv (hasPosPath_replicate_cycle hv m)

private lemma hasPosPath_split_append {A Q : Type*} {M : WeightedAutomaton A Q ℝ}
    {q s : Q} {u v : List A} (h : HasPosPath M q s (u ++ v)) :
    ∃ r, HasPosPath M q r u ∧ HasPosPath M r s v := by
  induction u generalizing q with
  | nil => exact ⟨q, rfl, h⟩
  | cons a u ih =>
    rcases h with ⟨q₁, hq₁, h'⟩
    rcases ih h' with ⟨r, hu, hv⟩
    exact ⟨r, ⟨q₁, hq₁, hu⟩, hv⟩

private lemma wordMat_pos_iff_hasPosPath {A Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : WeightedAutomaton A Q ℝ} (hM : M.IsNonneg) :
    ∀ (l : List A) (q q' : Q), 0 < M.wordMat l q q' ↔ HasPosPath M q q' l
  | [], q, q' => by
    simp only [WeightedAutomaton.wordMat_nil, Matrix.one_apply, HasPosPath]
    by_cases h : q = q' <;> simp [h]
  | a :: l, q, q' => by
    rw [WeightedAutomaton.wordMat_cons, Matrix.mul_apply]
    have hnonneg : ∀ r : Q, 0 ≤ M.transMat a q r * M.wordMat l r q' := by
      intro r
      refine mul_nonneg (hM.2.1 q a r) ?_
      rw [M.wordMat_apply_eq_sum_paths l r q']
      exact Finset.sum_nonneg fun π _ ↦ by
        split_ifs
        · exact M.pathEdgeWeight_nonneg hM l π
        · exact le_rfl
    constructor
    · intro hpos
      have hex : ∃ r : Q, 0 < M.transMat a q r * M.wordMat l r q' := by
        by_contra hno
        push Not at hno
        exact absurd (Finset.sum_nonpos fun r _ ↦ hno r) (not_le_of_gt hpos)
      rcases hex with ⟨r, hr⟩
      have h1 : 0 < M.transWeight q a r := by
        rcases lt_or_eq_of_le (hM.2.1 q a r) with h | h
        · exact h
        · change 0 < M.transWeight q a r * M.wordMat l r q' at hr
          rw [← h, zero_mul] at hr; exact absurd hr (lt_irrefl _)
      have h2 : 0 < M.wordMat l r q' := by
        have hwl : 0 ≤ M.wordMat l r q' := by
          rw [M.wordMat_apply_eq_sum_paths l r q']
          exact Finset.sum_nonneg fun π _ ↦ by
            split_ifs
            · exact M.pathEdgeWeight_nonneg hM l π
            · exact le_rfl
        rcases lt_or_eq_of_le hwl with h | h
        · exact h
        · rw [← h, mul_zero] at hr; exact absurd hr (lt_irrefl _)
      exact ⟨r, h1, (wordMat_pos_iff_hasPosPath hM l r q').mp h2⟩
    · rintro ⟨r, h1, h2⟩
      have hprod : 0 < M.transMat a q r * M.wordMat l r q' :=
        mul_pos h1 ((wordMat_pos_iff_hasPosPath hM l r q').mpr h2)
      exact lt_of_lt_of_le hprod (Finset.single_le_sum (fun s _ ↦ hnonneg s) (Finset.mem_univ r))

private lemma hasPosPath_replicate_states {A Q : Type*} {M : WeightedAutomaton A Q ℝ}
    {a : A} : ∀ (n : ℕ) {q q' : Q}, HasPosPath M q q' (List.replicate n a) →
      ∃ s : Fin (n + 1) → Q, s 0 = q ∧ s (Fin.last n) = q' ∧
        ∀ i j : Fin (n + 1), i.1 ≤ j.1 → HasPosPath M (s i) (s j) (List.replicate (j.1 - i.1) a)
  | 0, q, q', h => by
    refine ⟨fun _ ↦ q, rfl, h, fun i j _ ↦ ?_⟩
    have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
    have hj : j.1 = 0 := Nat.lt_one_iff.mp j.2
    rw [hi, hj]
    simp [HasPosPath]
  | n + 1, q, q', h => by
    rcases h with ⟨r, hqr, hrq'⟩
    rcases hasPosPath_replicate_states n hrq' with ⟨s, hs0, hslast, hstep⟩
    refine ⟨Fin.cons q s, rfl, hslast, fun i j ↦ ?_⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ by simp [HasPosPath]) (fun j' _ ↦ ?_) j
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.sub_zero,
        List.replicate_succ]
      refine ⟨r, hqr, ?_⟩
      simpa [hs0] using hstep 0 j' (Nat.zero_le _)
    · refine Fin.cases (fun h0 ↦ absurd h0 (by simp)) (fun j' hle ↦ ?_) j
      simp only [Fin.cons_succ, Fin.val_succ, Nat.add_sub_add_right]
      exact hstep i' j' (Nat.succ_le_succ_iff.mp hle)

/-- `balancedDiffSeries` is NOT representable by any non-negative weighted automaton. -/
theorem balancedDiffSeries_not_nonnegRational :
    ¬ IsNonnegRationalStochasticLanguage balancedDiffSeries := by
  rintro ⟨_, N, M, hM, hsem⟩
  let aLen : ℕ := N + 1
  let bLen : ℕ := N + 1 + N.factorial
  let w : NonemptyWord Bool :=
    ⟨List.replicate aLen true ++ List.replicate bLen false, by
      intro h
      have := congrArg List.length h
      simp [aLen] at this⟩
  have hpos_w : 0 < M.semantics w := by
    rw [hsem]
    unfold balancedDiffSeries
    have hT : w.toList.count true = aLen := by
      simp [w, List.count_append, List.count_replicate]
    have hF : w.toList.count false = bLen := by
      simp [w, List.count_append, List.count_replicate]
    rw [hT, hF]
    have hne : (aLen : ℝ) - (bLen : ℝ) ≠ 0 := by
      have : aLen < bLen := by
        have := Nat.factorial_pos N
        dsimp [aLen, bLen]; omega
      exact sub_ne_zero.mpr (Nat.cast_injective.ne (ne_of_lt this))
    positivity
  have hmat_pos : ∃ q q' : Fin N,
      0 < M.initWeight q ∧ HasPosPath M q q' w.toList ∧ 0 < M.finalWeight q' := by
    rw [M.semantics_eq_matrix w] at hpos_w
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at hpos_w
    have hex : ∃ q : Fin N, ∃ q' : Fin N,
        0 < M.initWeight q * (M.wordMat w.toList q q' * M.finalWeight q') := by
      by_contra hno
      push Not at hno
      have hle : ∑ q : Fin N, ∑ q' : Fin N,
          M.initWeight q * (M.wordMat w.toList q q' * M.finalWeight q') ≤ 0 :=
        Finset.sum_nonpos fun q _ ↦ Finset.sum_nonpos fun q' _ ↦ hno q q'
      linarith
    rcases hex with ⟨q, q', hqq'⟩
    have hwl : 0 ≤ M.wordMat w.toList q q' := by
      rw [M.wordMat_apply_eq_sum_paths w.toList q q']
      exact Finset.sum_nonneg fun π _ ↦ by
        split_ifs
        · exact M.pathEdgeWeight_nonneg hM w.toList π
        · exact le_rfl
    have h1 : 0 < M.initWeight q := by
      rcases lt_or_eq_of_le (hM.1 q) with h | h
      · exact h
      · rw [← h, zero_mul] at hqq'; exact absurd hqq' (lt_irrefl _)
    have h2 : 0 < M.wordMat w.toList q q' := by
      rcases lt_or_eq_of_le hwl with h | h
      · exact h
      · rw [← h, zero_mul, mul_zero] at hqq'; exact absurd hqq' (lt_irrefl _)
    have h3 : 0 < M.finalWeight q' := by
      rcases lt_or_eq_of_le (hM.2.2 q') with h | h
      · exact h
      · rw [← h, mul_zero, mul_zero] at hqq'; exact absurd hqq' (lt_irrefl _)
    exact ⟨q, q', h1, (wordMat_pos_iff_hasPosPath hM w.toList q q').mp h2, h3⟩
  rcases hmat_pos with ⟨q, q', hinit, hpath, hfin⟩
  rcases hasPosPath_split_append hpath with ⟨r, hr_a, hr_b⟩
  rcases hasPosPath_replicate_states aLen hr_a with ⟨s, hs0, hslast, hstep⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨i₀, j₀, hij_ne, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) ↦ s ⟨k.1, by dsimp [aLen]; omega⟩) hcard
  wlog hij_lt : i₀.1 < j₀.1 generalizing i₀ j₀
  · exact this j₀ i₀ hij_ne.symm hseq.symm (by
      have : i₀.1 ≠ j₀.1 := fun h ↦ hij_ne (Fin.ext h)
      omega)
  set d := j₀.1 - i₀.1 with hd_def
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ N := by omega
  have hd_dvd : d ∣ N.factorial := Nat.dvd_factorial hd_pos hd_le
  set m := N.factorial / d with hm_def
  have hmd : m * d = N.factorial := Nat.div_mul_cancel hd_dvd
  let iF : Fin (aLen + 1) := ⟨i₀.1, by dsimp [aLen]; omega⟩
  let jF : Fin (aLen + 1) := ⟨j₀.1, by dsimp [aLen]; omega⟩
  have h1 : HasPosPath M q (s iF) (List.replicate i₀.1 true) := by
    simpa [hs0, iF] using hstep 0 iF (Nat.zero_le _)
  have hcyc : HasPosPath M (s iF) (s iF) (List.replicate d true) := by
    have h := hstep iF jF (le_of_lt hij_lt)
    rwa [hseq.symm] at h
  have h2 : HasPosPath M (s iF) r (List.replicate (aLen - j₀.1) true) := by
    have h := hstep jF (Fin.last aLen) (by dsimp [jF, aLen]; omega)
    rw [← hseq, hslast] at h
    exact h
  have hrep : HasPosPath M (s iF) (s iF) (List.replicate (m + 1) (List.replicate d true)).flatten :=
    hasPosPath_replicate_cycle hcyc (m + 1)
  have hrep' : HasPosPath M (s iF) (s iF) (List.replicate ((m + 1) * d) true) := by
    rwa [List.flatten_replicate_replicate] at hrep
  have hfull_a : HasPosPath M q r (List.replicate bLen true) := by
    have hcat := hasPosPath_append (hasPosPath_append h1 hrep') h2
    have hlen_eq : i₀.1 + (m + 1) * d + (aLen - j₀.1) = bLen := by
      have : (m + 1) * d = N.factorial + d := by rw [add_mul, one_mul, hmd]
      dsimp [aLen, bLen] at *
      omega
    rwa [← List.replicate_add, ← List.replicate_add, hlen_eq] at hcat
  have hfull : HasPosPath M q q' (List.replicate bLen true ++ List.replicate bLen false) :=
    hasPosPath_append hfull_a hr_b
  let w' : NonemptyWord Bool :=
    ⟨List.replicate bLen true ++ List.replicate bLen false, by
      intro h
      have := congrArg List.length h
      simp [bLen] at this⟩
  have hpos_w' : 0 < M.semantics w' := by
    rw [M.semantics_eq_matrix w']
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hterm : 0 < M.initWeight q * (M.wordMat w'.toList q q' * M.finalWeight q') :=
      mul_pos hinit (mul_pos ((wordMat_pos_iff_hasPosPath hM w'.toList q q').mpr hfull) hfin)
    have hnonneg : ∀ x y : Fin N,
        0 ≤ M.initWeight x * (M.wordMat w'.toList x y * M.finalWeight y) := by
      intro x y
      refine mul_nonneg (hM.1 x) (mul_nonneg ?_ (hM.2.2 y))
      rw [M.wordMat_apply_eq_sum_paths w'.toList x y]
      exact Finset.sum_nonneg fun π _ ↦ by
        split_ifs
        · exact M.pathEdgeWeight_nonneg hM w'.toList π
        · exact le_rfl
    have hinner : M.initWeight q * (M.wordMat w'.toList q q' * M.finalWeight q') ≤
        ∑ y : Fin N, M.initWeight q * (M.wordMat w'.toList q y * M.finalWeight y) :=
      Finset.single_le_sum (fun y _ ↦ hnonneg q y) (Finset.mem_univ q')
    have houter : (∑ y : Fin N, M.initWeight q * (M.wordMat w'.toList q y * M.finalWeight y)) ≤
        ∑ x : Fin N, ∑ y : Fin N, M.initWeight x * (M.wordMat w'.toList x y * M.finalWeight y) :=
      Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnonneg x y) (Finset.mem_univ q)
    linarith
  have hzero : balancedDiffSeries w' = 0 := by
    unfold balancedDiffSeries
    have hT : w'.toList.count true = bLen := by simp [w', List.count_append, List.count_replicate]
    have hF : w'.toList.count false = bLen := by simp [w', List.count_append, List.count_replicate]
    rw [hT, hF, sub_self, zero_pow two_ne_zero, mul_zero, zero_div]
  rw [hsem, hzero] at hpos_w'
  exact lt_irrefl 0 hpos_w'

/-- **Remark (`main.tex:366-368`, Part 1)**: `𝒮_{ℝ⁺}^{rat}(Bool) ⊊ 𝒮_ℝ^{rat}(Bool)`. -/
theorem nonnegRational_ssubset_rational :
    ∃ f : FormalSeries Bool ℝ,
      IsRationalStochasticLanguage f ∧ ¬ IsNonnegRationalStochasticLanguage f :=
  ⟨balancedDiffSeries, balancedDiffSeries_isRational, balancedDiffSeries_not_nonnegRational⟩

/-- **Remark (`main.tex:366-368`, Part 2)**: `𝒮_ℝ^{rat}(Unit) ⊊ 𝒮(Unit)`, witnessed by the
zeta distribution `zetaDist`. -/
theorem rational_ssubset_stochastic :
    ∃ f : FormalSeries Unit ℝ,
      IsStochasticLanguage f ∧ ¬ IsRationalStochasticLanguage f := by
  refine ⟨zetaDist, zetaDist.isStochastic, ?_⟩
  rintro ⟨_, N, M, hsem⟩
  let T : Matrix (Fin N) (Fin N) ℝ := M.transMat ()
  let p : ℝ[X] := T.charpoly
  have hmonic : p.Monic := Matrix.charpoly_monic T
  have hdeg : p.natDegree = N := by simp [p]
  have hch : Polynomial.aeval T p = 0 := Matrix.aeval_self_charpoly T
  have hwordMat : ∀ n : ℕ, M.wordMat (List.replicate n ()) = T ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, WeightedAutomaton.wordMat_cons, ih, pow_succ']
  have hrec : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (N + 1), p.coeff k * (1 / ((m + k : ℕ) : ℝ) ^ 2) = 0 := by
    intro m hm
    have hmat : ∑ k ∈ Finset.range (N + 1), p.coeff k • (T ^ (m + k)) = 0 := by
      have haeval : Polynomial.aeval T p = ∑ k ∈ Finset.range (N + 1), p.coeff k • T ^ k := by
        rw [Polynomial.aeval_eq_sum_range' (n := N + 1) (by omega)]
      have hmul : T ^ m * (∑ k ∈ Finset.range (N + 1), p.coeff k • T ^ k) = 0 := by
        rw [← haeval, hch, mul_zero]
      rw [Finset.mul_sum] at hmul
      convert hmul using 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, pow_add]
    have hdot : dotProduct M.initWeight
        ((∑ k ∈ Finset.range (N + 1), p.coeff k • T ^ (m + k)) *ᵥ M.finalWeight) = 0 := by
      rw [hmat, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.sum_mulVec, dotProduct_sum] at hdot
    have hzeta : ∑ k ∈ Finset.range (N + 1),
        p.coeff k * ((6 / Real.pi ^ 2) * (1 / ((m + k : ℕ) : ℝ) ^ 2)) = 0 := by
      convert hdot using 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      let w : NonemptyWord Unit := ⟨List.replicate (m + k) (), by
        intro h; have := congrArg List.length h; simp at this; omega⟩
      have hw : M.semantics w = zetaDist w := congrFun hsem w
      rw [M.semantics_eq_matrix w] at hw
      have hlen : w.length = m + k := by
        change w.toList.length = m + k
        simp [w]
      rw [zetaDist_apply, hlen] at hw
      rw [← hw]
      have hwlist : w.toList = List.replicate (m + k) () := rfl
      rw [hwlist, hwordMat]
    have hc : (6 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    have hfactor : (6 / Real.pi ^ 2) *
        ∑ k ∈ Finset.range (N + 1), p.coeff k * (1 / ((m + k : ℕ) : ℝ) ^ 2) = 0 := by
      rw [Finset.mul_sum]
      convert hzeta using 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact (mul_eq_zero.mp hfactor).resolve_left hc
  let Q : ℝ[X] := ∑ k ∈ Finset.range (N + 1),
    Polynomial.C (p.coeff k) *
      ∏ j ∈ (Finset.range (N + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℝ)) ^ 2
  have eval_Q : ∀ x : ℝ, Polynomial.eval x Q = ∑ k ∈ Finset.range (N + 1),
      p.coeff k * ∏ j ∈ (Finset.range (N + 1)).erase k, (x + (j : ℝ)) ^ 2 := by
    intro x
    change Polynomial.evalRingHom x Q = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.eval_prod]
  have hQ_root : ∀ m : ℕ, 1 ≤ m → Q.IsRoot (m : ℝ) := by
    intro m hm
    rw [Polynomial.IsRoot, eval_Q]
    have hprod_ne : ∀ j ∈ Finset.range (N + 1), ((m : ℝ) + (j : ℝ)) ^ 2 ≠ 0 := by
      intro j _
      have : (0 : ℝ) < (m : ℝ) + (j : ℝ) := by positivity
      positivity
    have htotal : (∏ j ∈ Finset.range (N + 1), ((m : ℝ) + (j : ℝ)) ^ 2) *
        (∑ k ∈ Finset.range (N + 1), p.coeff k * (1 / ((m + k : ℕ) : ℝ) ^ 2)) =
        ∑ k ∈ Finset.range (N + 1),
          p.coeff k * ∏ j ∈ (Finset.range (N + 1)).erase k, ((m : ℝ) + (j : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsplit : ∏ j ∈ Finset.range (N + 1), ((m : ℝ) + (j : ℝ)) ^ 2 =
          ((m : ℝ) + (k : ℝ)) ^ 2 *
            ∏ j ∈ (Finset.range (N + 1)).erase k, ((m : ℝ) + (j : ℝ)) ^ 2 :=
        (Finset.mul_prod_erase (Finset.range (N + 1)) (fun j ↦ ((m : ℝ) + (j : ℝ)) ^ 2) hk).symm
      rw [hsplit]
      have hk_ne : ((m : ℝ) + (k : ℝ)) ^ 2 ≠ 0 := hprod_ne k hk
      rw [Nat.cast_add]
      field_simp
    rw [← htotal, hrec m hm, mul_zero]
  have hQ_zero : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q ?_
    refine Set.Infinite.mono (s := Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact hQ_root (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    · exact Set.infinite_range_of_injective fun a b h ↦ by
        have : a + 1 = b + 1 := Nat.cast_injective h
        omega
  have hevalN : Polynomial.eval (-(N : ℝ)) Q = 0 := by rw [hQ_zero, Polynomial.eval_zero]
  rw [eval_Q] at hevalN
  have hevalN' : ∑ k ∈ Finset.range (N + 1),
      p.coeff k * ∏ j ∈ (Finset.range (N + 1)).erase k, (-(N : ℝ) + (j : ℝ)) ^ 2 =
      ∏ j ∈ (Finset.range (N + 1)).erase N, (-(N : ℝ) + (j : ℝ)) ^ 2 := by
    rw [Finset.sum_eq_single N]
    · have hcoeff : p.coeff N = 1 := by
        rw [← hdeg]
        exact hmonic.leadingCoeff
      rw [hcoeff, one_mul]
    · intro k _ hkN
      have hNmem : N ∈ (Finset.range (N + 1)).erase k :=
        Finset.mem_erase.mpr ⟨Ne.symm hkN, Finset.mem_range.mpr (Nat.lt_succ_self N)⟩
      have hprod0 : ∏ j ∈ (Finset.range (N + 1)).erase k, (-(N : ℝ) + (j : ℝ)) ^ 2 = 0 :=
        Finset.prod_eq_zero hNmem (by ring)
      rw [hprod0, mul_zero]
    · intro hN
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hN
  rw [hevalN'] at hevalN
  have hprod_pos : 0 < ∏ j ∈ (Finset.range (N + 1)).erase N, (-(N : ℝ) + (j : ℝ)) ^ 2 := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjN : j ≠ N := (Finset.mem_erase.mp hj).1
    have hne : -(N : ℝ) + (j : ℝ) ≠ 0 := by
      intro h
      have : (j : ℝ) = (N : ℝ) := by linarith
      exact hjN (Nat.cast_injective this)
    positivity
  linarith

end ExpressivityHierarchy

end Papers.arxiv_2508_03826
