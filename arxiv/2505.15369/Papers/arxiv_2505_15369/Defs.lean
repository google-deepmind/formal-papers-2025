module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Tanja Neder, "An adaptive
   proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
   constraints", arXiv:2505.15369 (arXiv:2505.15369v4), https://arxiv.org/abs/2505.15369v4, DOI:
   https://doi.org/10.46298/jnsao-2026-15731. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2505_15369.MatrixVec

/-!
# Nonsmooth DC Problem, Stationarity, Constraint Qualifications, and Augmented Lagrangian

Core problem definitions and foundational API for Kanzow and Neder, *An adaptive proximal
safeguarded augmented Lagrangian method for nonsmooth DC problems with convex constraints*
(`arXiv:2505.15369v4`, JNSAO Vol. 6, 2026, DOI: `10.46298/jnsao-2026-15731`), formalized under
standard Lean axioms inside `namespace Papers.arxiv_2505_15369`.

## Main declarations

* `Papers.arxiv_2505_15369.DCProblem` — the nonsmooth DC optimization problem `(P)` with convex
  components `g, h`, linear equality constraints `A x = b`, convex inequality constraints
  `c_i(x) ≤ 0`, and nonempty closed convex set `C`.
* `Papers.arxiv_2505_15369.DCProblem.IsDStationary`,
  `Papers.arxiv_2505_15369.DCProblem.IsCriticalPoint`,
  `Papers.arxiv_2505_15369.DCProblem.StCQ`,
  `Papers.arxiv_2505_15369.DCProblem.IsGeneralizedKKT` — d-stationarity, criticality, the
  Slater-type constraint qualification (StCQ), and generalized KKT triples.
* `Papers.arxiv_2505_15369.DCProblem.IsSlaterPoint`,
  `Papers.arxiv_2505_15369.DCProblem.MSCQ`,
  `Papers.arxiv_2505_15369.DCProblem.MEMFCQ`,
  `Papers.arxiv_2505_15369.DCProblem.NNAMCQ` — the modified Slater, modified extended
  Mangasarian–Fromovitz, and no-nonzero-abnormal-multiplier constraint qualifications.
* `Papers.arxiv_2505_15369.DCProblem.augLag`,
  `Papers.arxiv_2505_15369.DCProblem.linAugLag` — the exact and linearized safeguarded
  augmented Lagrangian functions.

## Source correspondence

Anchored to `psALMDC_jnsao.tex` (`arXiv:2505.15369v4`):

* Problem `(P)` (`\eqref{eq: problemFormulation}`, lines 154–159) — `DCProblem`, `DCProblem.obj`.
* Equality map `ℓ` (`\eqref{eq: equalityConstraints}`, line 285) and feasible set `X`
  (`\eqref{eq: feasibleSet}`, line 289) — `DCProblem.eqMap`, `DCProblem.feasibleSet`.
* d-stationarity and criticality (`\eqref{eq: dStationarity_DC}`, `\eqref{eq: criticality}`,
  lines 296–315) — `DCProblem.IsDStationary`, `DCProblem.IsCriticalPoint`.
* StCQ (`\label{def: SCQ}`, lines 318–320) and generalized KKT points (`\eqref{eq: KKT}`,
  lines 325–347) — `DCProblem.StCQ`, `DCProblem.IsGeneralizedKKT`.
* Augmented Lagrangian `L_ρ` and linearized `L_ρ^(k)` (lines 364–369, 555–557) —
  `DCProblem.augLag`, `DCProblem.linAugLag`.
* Constraint qualifications mSCQ, mEMFCQ, NNAMCQ (`\label{def: CQs}`, lines 708–735) —
  `DCProblem.IsSlaterPoint`, `DCProblem.MSCQ`, `DCProblem.MEMFCQ`, `DCProblem.NNAMCQ`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2505_15369

/-! ### The Nonsmooth DC Optimization Problem `(P)` -/

/-- The nonsmooth difference-of-convex (DC) optimization problem `(P)` on `ℝⁿ`:
minimize `f(x) := g(x) - h(x)` subject to `A x = b`, `c_i(x) ≤ 0` (`i : Fin m`), and `x ∈ C`,
where `g, h, c_i : ℝⁿ → ℝ` are convex and `C ⊆ ℝⁿ` is nonempty, closed, and convex. -/
structure DCProblem (n m p : ℕ) where
  /-- First convex DC component `g : ℝⁿ → ℝ`. -/
  g : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Global convexity of `g`. -/
  hg : ConvexOn ℝ Set.univ g
  /-- Second convex DC component `h : ℝⁿ → ℝ`. -/
  h : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Global convexity of `h`. -/
  hh : ConvexOn ℝ Set.univ h
  /-- Linear equality constraint matrix `A ∈ ℝ^{p × n}`. -/
  A : Matrix (Fin p) (Fin n) ℝ
  /-- Right-hand side vector `b ∈ ℝᵖ` for the equality constraints `A x = b`. -/
  b : EuclideanSpace ℝ (Fin p)
  /-- Convex inequality constraint functions `c_i : ℝⁿ → ℝ` (`i : Fin m`). -/
  c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Global convexity of each inequality constraint `c_i`. -/
  hc : ∀ i, ConvexOn ℝ Set.univ (c i)
  /-- Abstract constraint set `C ⊆ ℝⁿ`. -/
  C : Set (EuclideanSpace ℝ (Fin n))
  /-- Nonemptiness of `C`. -/
  hC_nonempty : C.Nonempty
  /-- Closedness of `C`. -/
  hC_closed : IsClosed C
  /-- Convexity of `C`. -/
  hC_convex : Convex ℝ C

namespace DCProblem

variable {n m p : ℕ} (P : DCProblem n m p)

/-- The DC objective function `f(x) := g(x) - h(x)`. -/
def obj (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.g x - P.h x

/-- Unfolding lemma for `DCProblem.obj`. -/
lemma obj_def : P.obj = fun x ↦ P.g x - P.h x :=
  (rfl)

@[simp, grind =]
lemma obj_apply (x : EuclideanSpace ℝ (Fin n)) : P.obj x = P.g x - P.h x :=
  (rfl)

/-- Linear map `x ↦ A x` into `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def eqMatVec (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (P.A.mulVec x.ofLp)

/-- Unfolding lemma for `DCProblem.eqMatVec`. -/
lemma eqMatVec_def (x : EuclideanSpace ℝ (Fin n)) :
    P.eqMatVec x = WithLp.toLp 2 (P.A.mulVec x.ofLp) :=
  (rfl)

@[simp, grind =]
lemma eqMatVec_apply (x : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    P.eqMatVec x j = P.A.mulVec x.ofLp j :=
  (rfl)

@[simp]
lemma eqMatVec_zero : P.eqMatVec 0 = 0 := by
  ext j; simp [eqMatVec_apply]

lemma eqMatVec_add (x y : EuclideanSpace ℝ (Fin n)) :
    P.eqMatVec (x + y) = P.eqMatVec x + P.eqMatVec y := by
  ext j; simp [eqMatVec_apply, Matrix.mulVec_add]

lemma eqMatVec_sub (x y : EuclideanSpace ℝ (Fin n)) :
    P.eqMatVec (x - y) = P.eqMatVec x - P.eqMatVec y := by
  ext j; simp [eqMatVec_apply, Matrix.mulVec_sub]

lemma eqMatVec_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.eqMatVec (r • x) = r • P.eqMatVec x := by
  ext j; simp [eqMatVec_apply, Matrix.mulVec_smul]

/-- Adjoint linear map `μ ↦ Aᵀ μ` into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eqMatTransposeVec (μ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (P.Aᵀ.mulVec μ.ofLp)

/-- Unfolding lemma for `DCProblem.eqMatTransposeVec`. -/
lemma eqMatTransposeVec_def (μ : EuclideanSpace ℝ (Fin p)) :
    P.eqMatTransposeVec μ = WithLp.toLp 2 (P.Aᵀ.mulVec μ.ofLp) :=
  (rfl)

@[simp, grind =]
lemma eqMatTransposeVec_apply (μ : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    P.eqMatTransposeVec μ i = P.Aᵀ.mulVec μ.ofLp i :=
  (rfl)

@[simp]
lemma eqMatTransposeVec_zero : P.eqMatTransposeVec 0 = 0 := by
  ext i; simp [eqMatTransposeVec_apply]

lemma eqMatTransposeVec_add (μ ν : EuclideanSpace ℝ (Fin p)) :
    P.eqMatTransposeVec (μ + ν) = P.eqMatTransposeVec μ + P.eqMatTransposeVec ν := by
  ext i; simp [eqMatTransposeVec_apply, Matrix.mulVec_add]

lemma eqMatTransposeVec_smul (r : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    P.eqMatTransposeVec (r • μ) = r • P.eqMatTransposeVec μ := by
  ext i; simp [eqMatTransposeVec_apply, Matrix.mulVec_smul]

lemma eqMatTransposeVec_neg (μ : EuclideanSpace ℝ (Fin p)) :
    P.eqMatTransposeVec (-μ) = -P.eqMatTransposeVec μ := by
  ext i; simp [eqMatTransposeVec_apply, Matrix.mulVec_neg]

/-- Adjointness relation `⟪Aᵀ μ, x⟫ = ⟪μ, A x⟫`. -/
lemma inner_eqMatTransposeVec (μ : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪P.eqMatTransposeVec μ, x⟫_ℝ = ⟪μ, P.eqMatVec x⟫_ℝ := by
  rw [eqMatTransposeVec_def, eqMatVec_def, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  change x.ofLp ⬝ᵥ (P.Aᵀ *ᵥ μ.ofLp) = (P.A *ᵥ x.ofLp) ⬝ᵥ μ.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Continuity of `μ ↦ Aᵀ μ`. -/
lemma continuous_eqMatTransposeVec : Continuous P.eqMatTransposeVec := by
  change Continuous (fun μ : EuclideanSpace ℝ (Fin p) ↦
    WithLp.toLp 2 (fun i ↦ ∑ j, P.Aᵀ i j * μ j))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)

/-- Equality constraint map `ℓ(x) := A x - b`. -/
noncomputable def eqMap (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  P.eqMatVec x - P.b

/-- Unfolding lemma for `DCProblem.eqMap`. -/
lemma eqMap_def (x : EuclideanSpace ℝ (Fin n)) :
    P.eqMap x = P.eqMatVec x - P.b :=
  (rfl)

@[simp, grind =]
lemma eqMap_apply (x : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    P.eqMap x j = P.eqMatVec x j - P.b j :=
  (rfl)

lemma eqMap_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) :
    P.eqMap x = 0 ↔ P.eqMatVec x = P.b := by
  rw [eqMap_def, sub_eq_zero]

lemma eqMap_sub_eqMap (x y : EuclideanSpace ℝ (Fin n)) :
    P.eqMap x - P.eqMap y = P.eqMatVec (x - y) := by
  rw [eqMap_def, eqMap_def, P.eqMatVec_sub]; abel

/-- Inequality constraint vector `c(x) = (c_1(x), …, c_m(x)) ∈ ℝᵐ`. -/
noncomputable def ineqVec (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ P.c i x)

/-- Unfolding lemma for `DCProblem.ineqVec`. -/
lemma ineqVec_def (x : EuclideanSpace ℝ (Fin n)) :
    P.ineqVec x = WithLp.toLp 2 (fun i ↦ P.c i x) :=
  (rfl)

@[simp, grind =]
lemma ineqVec_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    P.ineqVec x i = P.c i x :=
  (rfl)

/-- Feasible set `X := {x ∈ C | (∀ i, c_i(x) ≤ 0) ∧ A x - b = 0}` of problem `(P)`. -/
def feasibleSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ P.C ∧ (∀ i, P.c i x ≤ 0) ∧ P.eqMap x = 0}

/-- Unfolding lemma for `DCProblem.feasibleSet`. -/
lemma feasibleSet_def :
    P.feasibleSet = {x | x ∈ P.C ∧ (∀ i, P.c i x ≤ 0) ∧ P.eqMap x = 0} :=
  (rfl)

@[simp, grind =]
lemma mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasibleSet ↔ x ∈ P.C ∧ (∀ i, P.c i x ≤ 0) ∧ P.eqMap x = 0 :=
  Iff.rfl

/-- Active inequality index set `I(x) := {i | c_i(x) = 0}` at `x`. -/
def activeSet (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {i | P.c i x = 0}

/-- Unfolding lemma for `DCProblem.activeSet`. -/
lemma activeSet_def (x : EuclideanSpace ℝ (Fin n)) :
    P.activeSet x = {i | P.c i x = 0} :=
  (rfl)

@[simp, grind =]
lemma mem_activeSet_iff (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    i ∈ P.activeSet x ↔ P.c i x = 0 :=
  Iff.rfl

/-- Equivalence between `min {-c(x), λ} = 0` and complementarity `c_i(x) ≤ 0`, `λ_i ≥ 0`,
`λ_i c_i(x) = 0`. -/
lemma vecMin_neg_eq_zero_iff (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    vecMin (- P.ineqVec x) lam = 0 ↔
      (∀ i, P.c i x ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * P.c i x = 0) := by
  constructor
  · intro h0
    have hcoord : ∀ i, min (- P.c i x) (lam i) = 0 := fun i ↦ by
      simpa only [vecMin_apply, PiLp.neg_apply, ineqVec_apply, PiLp.zero_apply] using
        congr_arg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) h0
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · linarith [min_le_left (- P.c i x) (lam i), hcoord i]
    · linarith [min_le_right (- P.c i x) (lam i), hcoord i]
    · rcases min_cases (- P.c i x) (lam i) with ⟨hm, _⟩ | ⟨hm, _⟩
      · have hc0 : P.c i x = 0 := by linarith [hcoord i]
        rw [hc0, mul_zero]
      · have hl0 : lam i = 0 := by linarith [hcoord i]
        rw [hl0, zero_mul]
  · rintro ⟨hc, hlam, hcomp⟩
    ext i
    simp only [vecMin_apply, PiLp.neg_apply, ineqVec_apply, PiLp.zero_apply]
    rcases mul_eq_zero.mp (hcomp i) with hl0 | hc0
    · rw [hl0]; exact min_eq_right (by linarith [hc i])
    · rw [hc0, neg_zero]; exact min_eq_left (hlam i)

/-- Global continuity of `g`. -/
lemma continuous_g : Continuous P.g :=
  continuousOn_univ.mp (P.hg.continuousOn isOpen_univ)

/-- Global continuity of `h`. -/
lemma continuous_h : Continuous P.h :=
  continuousOn_univ.mp (P.hh.continuousOn isOpen_univ)

/-- Global continuity of `obj = g - h`. -/
lemma continuous_obj : Continuous P.obj :=
  P.continuous_g.sub P.continuous_h

/-- Global continuity of each `c_i`. -/
lemma continuous_c (i : Fin m) : Continuous (P.c i) :=
  continuousOn_univ.mp ((P.hc i).continuousOn isOpen_univ)

/-- Continuity of `x ↦ A x`. -/
lemma continuous_eqMatVec : Continuous P.eqMatVec := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
    WithLp.toLp 2 (fun j ↦ ∑ i, P.A j i * x i))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by fun_prop)

/-- Continuity of `ℓ(x) = A x - b`. -/
lemma continuous_eqMap : Continuous P.eqMap :=
  P.continuous_eqMatVec.sub continuous_const

/-- Continuity of `c(x)`. -/
lemma continuous_ineqVec : Continuous P.ineqVec := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun i ↦ P.c i x))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ P.continuous_c i)

/-- Closedness of the feasible set `X`. -/
lemma isClosed_feasibleSet : IsClosed P.feasibleSet := by
  rw [feasibleSet_def]
  have h1 : IsClosed {x | ∀ i, P.c i x ≤ 0} := by
    rw [show {x | ∀ i, P.c i x ≤ 0} = ⋂ i, {x | P.c i x ≤ 0} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (P.continuous_c i) continuous_const
  exact P.hC_closed.inter (h1.inter (isClosed_eq P.continuous_eqMap continuous_const))

/-- Convexity of the feasible set `X`. -/
lemma convex_feasibleSet : Convex ℝ P.feasibleSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSet_iff] at hx hy ⊢
  refine ⟨P.hC_convex hx.1 hy.1 ha hb hab, fun i ↦ ?_, ?_⟩
  · exact ((P.hc i).2 (mem_univ x) (mem_univ y) ha hb hab).trans
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2.1 i))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy.2.1 i)))
  · rw [eqMap_def, P.eqMatVec_add, P.eqMatVec_smul, P.eqMatVec_smul,
      (P.eqMap_eq_zero_iff x).mp hx.2.2, (P.eqMap_eq_zero_iff y).mp hy.2.2, ← add_smul, hab,
      one_smul, sub_self]

/-! ### Stationarity, Criticality, Generalized KKT, and Constraint Qualifications -/

/-- Right-hand directional derivative `HasDerivWithinAt` for any real-valued convex function on
`EuclideanSpace ℝ (Fin n)`. -/
lemma hasDerivWithinAt_Ioi_of_convexOn {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x d : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun t : ℝ ↦ φ (x + t • d)) (TauCeti.rightDirDeriv φ x d) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim := TauCeti.tendsto_rightDirDerivOn hφ (mem_univ x) (u := d)
    ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  rw [TauCeti.rightDirDerivOn_univ] at hlim
  have hnhds : 𝓝[Set.Ioi (0 : ℝ) \ {0}] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
    congr 1; ext t; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_gt
  rw [hnhds]
  refine hlim.congr fun t ↦ ?_
  simp [slope_def_field]

/-- Right-hand directional derivative `derivWithin` of a real-valued convex function equals
`TauCeti.rightDirDeriv`. -/
lemma derivWithin_Ioi_eq_rightDirDeriv {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x d : EuclideanSpace ℝ (Fin n)) :
    derivWithin (fun t : ℝ ↦ φ (x + t • d)) (Set.Ioi 0) 0 = TauCeti.rightDirDeriv φ x d :=
  (hasDerivWithinAt_Ioi_of_convexOn hφ x d).derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- The DC objective `f = g - h` has right-hand directional derivative `g'(x; d) - h'(x; d)` in
every direction `d`. -/
lemma hasDerivWithinAt_obj_Ioi (x d : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun t : ℝ ↦ P.obj (x + t • d))
      (TauCeti.rightDirDeriv P.g x d - TauCeti.rightDirDeriv P.h x d) (Set.Ioi 0) 0 :=
  (hasDerivWithinAt_Ioi_of_convexOn P.hg x d).sub (hasDerivWithinAt_Ioi_of_convexOn P.hh x d)

/-- Exact formula `f'(x; d) = g'(x; d) - h'(x; d)` for the right-hand directional derivative of
`P.obj`. -/
lemma derivWithin_obj_Ioi (x d : EuclideanSpace ℝ (Fin n)) :
    derivWithin (fun t : ℝ ↦ P.obj (x + t • d)) (Set.Ioi 0) 0 =
      TauCeti.rightDirDeriv P.g x d - TauCeti.rightDirDeriv P.h x d :=
  (P.hasDerivWithinAt_obj_Ioi x d).derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- Directional stationary (*d-stationary*) point of `(P)`: a feasible point `x* ∈ X` satisfying
`f'(x*; x - x*) ≥ 0` for every `x ∈ X`. -/
def IsDStationary (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ P.feasibleSet ∧
    ∀ x ∈ P.feasibleSet,
      0 ≤ derivWithin (fun t : ℝ ↦ P.obj (xStar + t • (x - xStar))) (Set.Ioi 0) 0

lemma isDStationary_def (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsDStationary xStar ↔
      xStar ∈ P.feasibleSet ∧
        ∀ x ∈ P.feasibleSet,
          0 ≤ derivWithin (fun t : ℝ ↦ P.obj (xStar + t • (x - xStar))) (Set.Ioi 0) 0 :=
  Iff.rfl

@[simp, grind =]
lemma isDStationary_iff (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsDStationary xStar ↔
      xStar ∈ P.feasibleSet ∧
        ∀ x ∈ P.feasibleSet,
          TauCeti.rightDirDeriv P.h xStar (x - xStar) ≤
            TauCeti.rightDirDeriv P.g xStar (x - xStar) := by
  rw [isDStationary_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [P.derivWithin_obj_Ioi, sub_nonneg]

/-- Critical point of `(P)`: a feasible point `x* ∈ X` satisfying
`∂h(x*) ∩ (∂g(x*) + N_X(x*)) ≠ ∅`. -/
def IsCriticalPoint (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ P.feasibleSet ∧
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.h z : EReal)) xStar ∩
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (P.g z : EReal)) xStar +
        Optimization.normalCone P.feasibleSet xStar)).Nonempty

lemma isCriticalPoint_def (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsCriticalPoint xStar ↔
      xStar ∈ P.feasibleSet ∧
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.h z : EReal)) xStar ∩
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun z ↦ (P.g z : EReal)) xStar +
            Optimization.normalCone P.feasibleSet xStar)).Nonempty :=
  Iff.rfl

@[simp, grind =]
lemma isCriticalPoint_iff (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsCriticalPoint xStar ↔
      xStar ∈ P.feasibleSet ∧
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.h z : EReal)) xStar ∩
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun z ↦ (P.g z : EReal)) xStar +
            Optimization.normalCone P.feasibleSet xStar)).Nonempty :=
  Iff.rfl

/-- Slater-type Constraint Qualification (*StCQ*): existence of
`x̃ ∈ ri(C)` with `c_i(x̃) < 0` for all `i` and `A x̃ = b`. -/
def StCQ : Prop :=
  ∃ xTilde ∈ intrinsicInterior ℝ P.C, (∀ i, P.c i xTilde < 0) ∧ P.eqMatVec xTilde = P.b

lemma stCQ_def :
    P.StCQ ↔
      ∃ xTilde ∈ intrinsicInterior ℝ P.C, (∀ i, P.c i xTilde < 0) ∧ P.eqMatVec xTilde = P.b :=
  Iff.rfl

@[simp, grind =]
lemma stCQ_iff :
    P.StCQ ↔
      ∃ xTilde ∈ intrinsicInterior ℝ P.C, (∀ i, P.c i xTilde < 0) ∧ P.eqMatVec xTilde = P.b :=
  Iff.rfl

/-- Generalized Karush–Kuhn–Tucker (*generalized KKT*) triple `(x*, λ*, μ*)` of `(P)`
(`\eqref{eq: KKT}`). -/
def IsGeneralizedKKT (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (P.h z : EReal)) xStar ∩
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (P.g z : EReal)) xStar +
      {P.eqMatTransposeVec muStar} +
      (∑ i : Fin m, lamStar i •
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (P.c i z : EReal)) xStar) +
      Optimization.normalCone P.C xStar)).Nonempty ∧
  (∀ i, P.c i xStar ≤ 0 ∧ 0 ≤ lamStar i ∧ lamStar i * P.c i xStar = 0) ∧
  P.eqMatVec xStar = P.b ∧ xStar ∈ P.C

lemma isGeneralizedKKT_def (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)) :
    P.IsGeneralizedKKT xStar lamStar muStar ↔
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (P.h z : EReal)) xStar ∩
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.g z : EReal)) xStar +
          {P.eqMatTransposeVec muStar} +
          (∑ i : Fin m, lamStar i •
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun z ↦ (P.c i z : EReal)) xStar) +
          Optimization.normalCone P.C xStar)).Nonempty ∧
      (∀ i, P.c i xStar ≤ 0 ∧ 0 ≤ lamStar i ∧ lamStar i * P.c i xStar = 0) ∧
      P.eqMatVec xStar = P.b ∧ xStar ∈ P.C :=
  Iff.rfl

@[simp, grind =]
lemma isGeneralizedKKT_iff (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin p)) :
    P.IsGeneralizedKKT xStar lamStar muStar ↔
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (P.h z : EReal)) xStar ∩
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (P.g z : EReal)) xStar +
          {P.eqMatTransposeVec muStar} +
          (∑ i : Fin m, lamStar i •
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun z ↦ (P.c i z : EReal)) xStar) +
          Optimization.normalCone P.C xStar)).Nonempty ∧
      (∀ i, P.c i xStar ≤ 0 ∧ 0 ≤ lamStar i ∧ lamStar i * P.c i xStar = 0) ∧
      P.eqMatVec xStar = P.b ∧ xStar ∈ P.C :=
  Iff.rfl

/-- Every generalized KKT point has feasible primal component `x* ∈ X`. -/
lemma IsGeneralizedKKT.mem_feasibleSet {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {muStar : EuclideanSpace ℝ (Fin p)}
    (hkkt : P.IsGeneralizedKKT xStar lamStar muStar) :
    xStar ∈ P.feasibleSet := by
  rw [isGeneralizedKKT_def] at hkkt
  exact ⟨hkkt.2.2.2, fun i ↦ (hkkt.2.1 i).1, (P.eqMap_eq_zero_iff xStar).2 hkkt.2.2.1⟩

/-- Slater point in the sense of `\label{def: CQs_mSCQ}`: `x̃ ∈ C` with `c_i(x̃) < 0` for all `i`,
`A x̃ = b`, and `0 ∈ int(ℓ(C))`. -/
def IsSlaterPoint (xTilde : EuclideanSpace ℝ (Fin n)) : Prop :=
  xTilde ∈ P.C ∧ (∀ i, P.c i xTilde < 0) ∧ P.eqMatVec xTilde = P.b ∧
    (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C)

lemma isSlaterPoint_def (xTilde : EuclideanSpace ℝ (Fin n)) :
    P.IsSlaterPoint xTilde ↔
      xTilde ∈ P.C ∧ (∀ i, P.c i xTilde < 0) ∧ P.eqMatVec xTilde = P.b ∧
        (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C) :=
  Iff.rfl

@[simp, grind =]
lemma isSlaterPoint_iff (xTilde : EuclideanSpace ℝ (Fin n)) :
    P.IsSlaterPoint xTilde ↔
      xTilde ∈ P.C ∧ (∀ i, P.c i xTilde < 0) ∧ P.eqMatVec xTilde = P.b ∧
        (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C) :=
  Iff.rfl

/-- Every Slater point is feasible for `(P)`. -/
lemma IsSlaterPoint.mem_feasibleSet {xTilde : EuclideanSpace ℝ (Fin n)}
    (hs : P.IsSlaterPoint xTilde) : xTilde ∈ P.feasibleSet := by
  rw [isSlaterPoint_def] at hs
  exact ⟨hs.1, fun i ↦ (hs.2.1 i).le, (P.eqMap_eq_zero_iff xTilde).2 hs.2.2.1⟩

/-- Modified Slater Constraint Qualification (*mSCQ*). -/
def MSCQ : Prop :=
  ∃ xTilde, P.IsSlaterPoint xTilde

lemma mscq_def : P.MSCQ ↔ ∃ xTilde, P.IsSlaterPoint xTilde :=
  Iff.rfl

@[simp, grind =]
lemma mscq_iff : P.MSCQ ↔ ∃ xTilde, P.IsSlaterPoint xTilde :=
  Iff.rfl

/-- Modified Extended Mangasarian–Fromovitz Constraint Qualification (*mEMFCQ*) at `xHat`. -/
def MEMFCQ (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C) ∧
    ∃ d ∈ Optimization.bouligandTangentCone P.C xHat,
      P.eqMatVec d = 0 ∧
      ∀ i ∈ P.activeSet xHat, TauCeti.rightDirDeriv (P.c i) xHat d < 0

lemma memfcq_def (xHat : EuclideanSpace ℝ (Fin n)) :
    P.MEMFCQ xHat ↔
      (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C) ∧
        ∃ d ∈ Optimization.bouligandTangentCone P.C xHat,
          P.eqMatVec d = 0 ∧
          ∀ i ∈ P.activeSet xHat, TauCeti.rightDirDeriv (P.c i) xHat d < 0 :=
  Iff.rfl

@[simp, grind =]
lemma memfcq_iff (xHat : EuclideanSpace ℝ (Fin n)) :
    P.MEMFCQ xHat ↔
      (0 : EuclideanSpace ℝ (Fin p)) ∈ interior (P.eqMap '' P.C) ∧
        ∃ d ∈ Optimization.bouligandTangentCone P.C xHat,
          P.eqMatVec d = 0 ∧
          ∀ i ∈ P.activeSet xHat, TauCeti.rightDirDeriv (P.c i) xHat d < 0 :=
  Iff.rfl

/-- No Nonzero Abnormal Multiplier Constraint Qualification (*NNAMCQ*, `\eqref{eq: NNAMCQ}`) at
`xHat`. -/
def NNAMCQ (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
      (lam ≠ 0 ∨ mu ≠ 0) ∧ (∀ i, 0 ≤ lam i) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        ({P.eqMatTransposeVec mu} +
          (∑ i : Fin m, lam i •
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (fun z ↦ (P.c i z : EReal)) xHat) +
          Optimization.normalCone P.C xHat) ∧
      ⟪lam, P.ineqVec xHat⟫_ℝ = 0

lemma nnamcq_def (xHat : EuclideanSpace ℝ (Fin n)) :
    P.NNAMCQ xHat ↔
      ¬ ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
          (lam ≠ 0 ∨ mu ≠ 0) ∧ (∀ i, 0 ≤ lam i) ∧
          (0 : EuclideanSpace ℝ (Fin n)) ∈
            ({P.eqMatTransposeVec mu} +
              (∑ i : Fin m, lam i •
                TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
                  (fun z ↦ (P.c i z : EReal)) xHat) +
              Optimization.normalCone P.C xHat) ∧
          ⟪lam, P.ineqVec xHat⟫_ℝ = 0 :=
  Iff.rfl

@[simp, grind =]
lemma nnamcq_iff (xHat : EuclideanSpace ℝ (Fin n)) :
    P.NNAMCQ xHat ↔
      ¬ ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
          (lam ≠ 0 ∨ mu ≠ 0) ∧ (∀ i, 0 ≤ lam i) ∧
          (0 : EuclideanSpace ℝ (Fin n)) ∈
            ({P.eqMatTransposeVec mu} +
              (∑ i : Fin m, lam i •
                TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
                  (fun z ↦ (P.c i z : EReal)) xHat) +
              Optimization.normalCone P.C xHat) ∧
          ⟪lam, P.ineqVec xHat⟫_ℝ = 0 :=
  Iff.rfl

/-! ### Augmented Lagrangian and Linearized Augmented Lagrangian -/

/-- Exact safeguarded augmented Lagrangian `L_ρ(x, λ, μ)` of `(P)`. -/
noncomputable def augLag (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) : ℝ :=
  P.g x - P.h x + ⟪mu, P.eqMap x⟫_ℝ + (ρ / 2) * ‖P.eqMap x‖ ^ 2 +
    (1 / (2 * ρ)) * (‖vecPosPart (lam + ρ • P.ineqVec x)‖ ^ 2 - ‖lam‖ ^ 2)

lemma augLag_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) :
    P.augLag ρ x lam mu =
      P.g x - P.h x + ⟪mu, P.eqMap x⟫_ℝ + (ρ / 2) * ‖P.eqMap x‖ ^ 2 +
        (1 / (2 * ρ)) * (‖vecPosPart (lam + ρ • P.ineqVec x)‖ ^ 2 - ‖lam‖ ^ 2) :=
  (rfl)

/-- Linearized augmented Lagrangian `L_ρ^(k)(x, λ, μ)` replacing `-h(x)` with
`-h(x_k) - ⟪s_k, x - x_k⟫`. -/
noncomputable def linAugLag (ρ : ℝ) (xk sk x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) : ℝ :=
  P.g x - P.h xk - ⟪sk, x - xk⟫_ℝ + ⟪mu, P.eqMap x⟫_ℝ + (ρ / 2) * ‖P.eqMap x‖ ^ 2 +
    (1 / (2 * ρ)) * (‖vecPosPart (lam + ρ • P.ineqVec x)‖ ^ 2 - ‖lam‖ ^ 2)

lemma linAugLag_def (ρ : ℝ) (xk sk x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) :
    P.linAugLag ρ xk sk x lam mu =
      P.g x - P.h xk - ⟪sk, x - xk⟫_ℝ + ⟪mu, P.eqMap x⟫_ℝ + (ρ / 2) * ‖P.eqMap x‖ ^ 2 +
        (1 / (2 * ρ)) * (‖vecPosPart (lam + ρ • P.ineqVec x)‖ ^ 2 - ‖lam‖ ^ 2) :=
  (rfl)

/-- At `x = x_k`, `L_ρ^(k)(x_k, λ, μ) = L_ρ(x_k, λ, μ)`. -/
@[simp]
lemma linAugLag_self (ρ : ℝ) (xk sk : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) :
    P.linAugLag ρ xk sk xk lam mu = P.augLag ρ xk lam mu := by
  simp only [linAugLag_def, augLag_def, sub_self, inner_zero_right, sub_zero]

/-- Whenever `s_k ∈ ∂h(x_k)`, `L_ρ(x, λ, μ) ≤ L_ρ^(k)(x, λ, μ)` for all `x`. -/
lemma augLag_le_linAugLag {ρ : ℝ} {xk sk x : EuclideanSpace ℝ (Fin n)}
    (hsk : sk ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (P.h z : EReal)) xk)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)) :
    P.augLag ρ x lam mu ≤ P.linAugLag ρ xk sk x lam mu := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff
    (innerₗ (EuclideanSpace ℝ (Fin n))) P.h).mp hsk x
  simp only [innerₗ_apply_apply] at hsub
  rw [real_inner_comm] at hsub
  rw [augLag_def, linAugLag_def]
  linarith

end DCProblem

end Papers.arxiv_2505_15369

end
