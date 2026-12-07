module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max H. Cohen, Eugene Lavretsky, Aaron D.
   Ames, "Compatibility of Multiple Control Barrier Functions for Constrained Nonlinear
   Systems", arXiv:2509.04220 (v1), https://arxiv.org/abs/2509.04220. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import PaperLib.Optimization.FeedbackLinearization.VectorRelativeDegree
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Preliminaries on Control Barrier Functions, Vector Relative Degree, and Constraint Compatibility

Formalizes Section 2 of Cohen, Lavretsky, and Ames (`arXiv:2509.04220v1`):

1. **Control-affine systems (`ControlAffineSystem`)**: drift `f : ℝ^n → ℝ^n`, control matrix
   `g : ℝ^n → ℝ^{n × m}`, control columns `controlCol`, vector field `vectorField`, and
   closed-loop dynamics `closedLoopField`.
2. **Control Barrier Functions (Definition 1)**: `IsCBF` and its equivalence
   (`isCBF_iff_controlCol_zero`) with vanishing control-Lie-derivative implication.
3. **Exponential Control Barrier Functions (Definition 2, Eq. (6),
   and Theorem 1)**: Hurwitz real-root gain polynomial `ecbfGainPoly`,
   `HasHurwitzRealRoots`, `IsECBF`, recursive barrier cascade `ecbfPsi`,
   sublevel sets `ecbfLevelSet`, safe intersection `ecbfSafeSet`, Vieta
   polynomial expansion (`ecbfPsi_eq_iteratedLieDeriv_add_sum`), and forward invariance
   (`isForwardInvariantOn_ecbfSafeSet`).
4. **Vector relative degree (Definition 3)**: `decouplingMatrix`,
   `decouplingRow`, and `HasVectorRelativeDegreeOn`.
5. **Compatibility of affine input constraints (Definition 4 and Lemma 1)**:
   `AreAffineConstraintsCompatible`
   and Farkas-type dual characterization `areAffineConstraintsCompatible_iff`.

## Source correspondence

- `main.tex` (Section 2, lines 50–169):
  - Eqs. (1)–(3): `ControlAffineSystem`, `vectorField`,
    `closedLoopField`.
  - Definition 1 (Eq. (4), lines 68–77): `IsCBF`, `isCBF_iff_controlCol_zero`.
  - Definition 2 (Eqs. (5)–(6), lines 80–101): `ecbfGainPoly`,
    `HasHurwitzRealRoots`, `IsECBF`, `ecbfPsi`, `ecbfLevelSet`, `ecbfSafeSet`.
  - Theorem 1 (lines 103–109):
    `isForwardInvariantOn_ecbfSafeSet`.
  - Definition 3 (Eq. (11), lines 124–149): `decouplingMatrix`,
    `decouplingRow`, `HasVectorRelativeDegreeOn`.
  - Definition 4 & Lemma 1 (Eq. (13), lines 153–168):
    `AreAffineConstraintsCompatible`, `areAffineConstraintsCompatible_iff`.

## Formalization Notes

- In Eq. (5) (`main.tex:83`), the product is typeset as
  `\prod_{i=1}^r (s_i - \nu_i)` with subscripted indeterminate `s_i`; `ecbfGainPoly` uses the
  single polynomial indeterminate `X`.
- In Eqs. (7), (8), and Theorem 1 (`main.tex:95-109`), the index range is written
  `i \in \{0, \dots, r\}` rather than `i \in \{0, \dots, r-1\}` and the relative-degree vanishing
  condition `L_{g_l} L_f^j h(x) = 0` for `j < r - 1` is omitted; both literal omissions fail in
  general (`errata_ecbf_Cr_not_invariant`, `errata_thmECBF_requires_relDeg` in
  `ErrataWitnesses.lean`). `ecbfSafeSet` intersects over `i : Fin r` (`0 ≤ i < r`) and
  `isForwardInvariantOn_ecbfSafeSet` includes the relative-degree hypothesis, ensuring genuine
  forward invariance.
-/

public section

open Dynamics Filter Matrix ODE Polynomial Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_04220

/-! ### 1. Control-Affine Systems and Lie Derivative Identities -/

section ControlAffine

variable {n m : ℕ}

/-- A nonlinear control-affine system $\dot{x} = f(x) + g(x) u$ with state
$x \in \mathbb{R}^n$ and input $u \in \mathbb{R}^m$ (Eq. (1)). -/
structure ControlAffineSystem (n m : ℕ) where
  /-- Drift vector field $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Control input matrix $g : \mathbb{R}^n \to \mathbb{R}^{n \times m}$. -/
  g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ

namespace ControlAffineSystem

/-- The `j`-th column vector field $g_j(x) \in \mathbb{R}^n$ of the input matrix $g(x)$. -/
@[expose] noncomputable def controlCol (sys : ControlAffineSystem n m) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ sys.g x i j)

@[simp]
theorem controlCol_apply (sys : ControlAffineSystem n m) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (sys.controlCol j x).ofLp i = sys.g x i j := rfl

/-- The open-loop control-affine vector field $f(x) + g(x) u$ at state `x` and input `u`. -/
@[expose] noncomputable def vectorField (sys : ControlAffineSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  sys.f x + WithLp.toLp 2 (sys.g x *ᵥ u.ofLp)

theorem vectorField_def (sys : ControlAffineSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.vectorField x u = sys.f x + WithLp.toLp 2 (sys.g x *ᵥ u.ofLp) := rfl

/-- Decomposition of $f(x) + g(x) u$ into drift plus linear combination of control columns. -/
theorem vectorField_eq_add_sum (sys : ControlAffineSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.vectorField x u = sys.f x + ∑ j : Fin m, (u.ofLp j) • sys.controlCol j x := by
  rcases sys with ⟨f, g⟩
  ext i
  simp [vectorField, controlCol, Matrix.mulVec, dotProduct, mul_comm]

/-- Exact bridge between `ControlAffineSystem.vectorField` and canonical
`ODE.controlAffineField`. -/
theorem vectorField_eq_controlAffineField (sys : ControlAffineSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.vectorField x u = ODE.controlAffineField sys.f sys.controlCol u.ofLp x := by
  rw [ODE.controlAffineField_def]
  exact sys.vectorField_eq_add_sum x u

/-- The closed-loop vector field $f_{\mathrm{cl}}(x) := f(x) + g(x) k(x)$ (Eq. (3)). -/
@[expose] noncomputable def closedLoopField (sys : ControlAffineSystem n m)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  sys.vectorField x (k x)

theorem closedLoopField_def (sys : ControlAffineSystem n m)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    sys.closedLoopField k x = sys.vectorField x (k x) := rfl

/-- Lie derivative of a scalar function along $x \mapsto f(x) + g(x) u$. -/
theorem lieDeriv_vectorField (sys : ControlAffineSystem n m)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    lieDeriv (fun z ↦ sys.vectorField z u) φ x =
      lieDeriv sys.f φ x + ∑ j : Fin m, u.ofLp j * lieDeriv (sys.controlCol j) φ x := by
  simp only [lieDeriv_def, vectorField_eq_add_sum, map_add, map_sum, map_smul, smul_eq_mul]

/-- Lie derivative of a scalar function along the closed-loop field. -/
theorem lieDeriv_closedLoopField (sys : ControlAffineSystem n m)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (sys.closedLoopField k) φ x =
      lieDeriv sys.f φ x + ∑ j : Fin m, (k x).ofLp j * lieDeriv (sys.controlCol j) φ x := by
  simpa only [lieDeriv_def, closedLoopField_def] using sys.lieDeriv_vectorField φ x (k x)

end ControlAffineSystem

end ControlAffine

/-! ### 2. Control Barrier Functions (Definition 1) -/

section CBF

variable {n m : ℕ}

/-- **Control Barrier Function (CBF)** (`[AmesTAC17]`, Definition 1, Eq. (4)):
a $C^1$ function $h : \mathbb{R}^n \to \mathbb{R}$ for which there exists $\alpha > 0$ such that
for all $x \in \mathbb{R}^n$ there is an input $u \in \mathbb{R}^m$ with
$L_f h(x) + L_g h(x) u \ge -\alpha h(x)$. -/
@[expose] def IsCBF (sys : ControlAffineSystem n m) (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ α : ℝ, 0 < α ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ u : EuclideanSpace ℝ (Fin m),
        -α * h x ≤ lieDeriv (fun z ↦ sys.vectorField z u) h x

theorem isCBF_def (sys : ControlAffineSystem n m) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCBF sys h = (ContDiff ℝ 1 h ∧ ∃ α : ℝ, 0 < α ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ∃ u : EuclideanSpace ℝ (Fin m),
          -α * h x ≤ lieDeriv (fun z ↦ sys.vectorField z u) h x) := rfl

/-- Equivalent characterization of a CBF (`main.tex:75-77`):
$L_g h(x) = 0 \implies L_f h(x) + \alpha h(x) \ge 0$ for all $x \in \mathbb{R}^n$. -/
theorem isCBF_iff_controlCol_zero (sys : ControlAffineSystem n m)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCBF sys h ↔ ContDiff ℝ 1 h ∧ ∃ α : ℝ, 0 < α ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        (∀ j : Fin m, lieDeriv (sys.controlCol j) h x = 0) →
          0 ≤ lieDeriv sys.f h x + α * h x := by
  constructor
  · rintro ⟨hh, α, hα, hsup⟩
    refine ⟨hh, α, hα, fun x hzero ↦ ?_⟩
    obtain ⟨u, hu⟩ := hsup x
    rw [sys.lieDeriv_vectorField h x u] at hu
    simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero] at hu
    linarith
  · rintro ⟨hh, α, hα, himp⟩
    refine ⟨hh, α, hα, fun x ↦ ?_⟩
    by_cases hzero : ∀ j : Fin m, lieDeriv (sys.controlCol j) h x = 0
    · refine ⟨0, ?_⟩
      rw [sys.lieDeriv_vectorField h x 0]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      linarith [himp x hzero]
    · push Not at hzero
      obtain ⟨j₀, hj₀⟩ := hzero
      let b : Fin m → ℝ := fun j ↦ lieDeriv (sys.controlCol j) h x
      let S : ℝ := ∑ j : Fin m, b j ^ 2
      have hS_pos : 0 < S := by
        have hle : b j₀ ^ 2 ≤ S :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ j₀)
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀) hle
      let c : ℝ := (-α * h x - lieDeriv sys.f h x) / S
      refine ⟨WithLp.toLp 2 (fun j ↦ c * b j), ?_⟩
      rw [sys.lieDeriv_vectorField h x]
      have hsum : ∑ j : Fin m, (c * b j) * b j = -α * h x - lieDeriv sys.f h x := by
        calc ∑ j : Fin m, (c * b j) * b j
            = c * ∑ j : Fin m, b j ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = -α * h x - lieDeriv sys.f h x := div_mul_cancel₀ _ hS_pos.ne'
      change lieDeriv sys.f h x + ∑ j : Fin m, (c * b j) * b j ≥ -α * h x
      linarith

/-- Literal extended-real supremum equivalence for Definition 1 (Eq. (4)):
`IsCBF sys h` holds iff $\sup_{u \in \mathbb{R}^m} (L_f h(x) + L_g h(x) u) \ge -\alpha h(x)$
in `EReal` for all $x \in \mathbb{R}^n$. -/
theorem isCBF_iff_iSup_ereal (sys : ControlAffineSystem n m)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCBF sys h ↔ ContDiff ℝ 1 h ∧ ∃ α : ℝ, 0 < α ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ((-α * h x : ℝ) : EReal) ≤
          ⨆ u : EuclideanSpace ℝ (Fin m),
            ((lieDeriv (fun z ↦ sys.vectorField z u) h x : ℝ) : EReal) := by
  constructor
  · rintro ⟨hh, α, hα, hex⟩
    refine ⟨hh, α, hα, fun x ↦ ?_⟩
    obtain ⟨u, hu⟩ := hex x
    exact (EReal.coe_le_coe_iff.mpr hu).trans
      (le_iSup (fun u : EuclideanSpace ℝ (Fin m) ↦
        ((lieDeriv (fun z ↦ sys.vectorField z u) h x : ℝ) : EReal)) u)
  · rintro ⟨hh, α, hα, hsup⟩
    rw [isCBF_iff_controlCol_zero]
    refine ⟨hh, α, hα, fun x hzero ↦ ?_⟩
    have hconst : ∀ u : EuclideanSpace ℝ (Fin m),
        ((lieDeriv (fun z ↦ sys.vectorField z u) h x : ℝ) : EReal) =
          ((lieDeriv sys.f h x : ℝ) : EReal) := fun u ↦ by
      rw [sys.lieDeriv_vectorField h x u]
      simp [hzero]
    have hle : ((-α * h x : ℝ) : EReal) ≤ ((lieDeriv sys.f h x : ℝ) : EReal) := by
      simpa [hconst] using hsup x
    have hle_real := EReal.coe_le_coe_iff.mp hle
    linarith

end CBF

/-! ### 3. Exponential Control Barrier Functions and Forward Invariance -/

section ECBF

variable {n m : ℕ}

/-- Monic gain polynomial $s^r + \alpha_r s^{r-1} + \dots + \alpha_1$ (Eq. (5)). -/
@[expose] noncomputable def ecbfGainPoly (r : ℕ) (α : Fin r → ℝ) : Polynomial ℝ :=
  Polynomial.X ^ r + ∑ i : Fin r, Polynomial.C (α i) * Polynomial.X ^ i.1

/-- Predicate stating that `ecbfGainPoly r α` factors into linear terms $(s - \nu_i)$ with
strictly negative real roots $\nu_i < 0$ (Eq. (5)). -/
@[expose] def HasHurwitzRealRoots (r : ℕ) (α : Fin r → ℝ) : Prop :=
  ∃ ν : Fin r → ℝ, (∀ i : Fin r, ν i < 0) ∧
    ecbfGainPoly r α = ∏ i : Fin r, (Polynomial.X - Polynomial.C (ν i))

/-- The normal-form output derivative vector
$\mathbf{H}(x) = (h(x), L_f h(x), \dots, L_f^{r-1} h(x))$, transparently reusing canonical
`Dynamics.normalOutputCoord`. -/
noncomputable abbrev ecbfRegressors
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin r) : ℝ :=
  Dynamics.normalOutputCoord f h r x i

@[simp]
theorem ecbfRegressors_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin r) :
    ecbfRegressors f r h x i = iteratedLieDeriv f i.1 h x := rfl

/-- **Exponential Control Barrier Function (ECBF)** of order `r` (`[SreenathACC16]`,
Definition 2, Eqs. (5)–(6)). -/
@[expose] def IsECBF (sys : ControlAffineSystem n m) (r : ℕ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < r ∧ ContDiff ℝ (r + 1) h ∧ ContDiff ℝ r sys.f ∧
    ∃ α : Fin r → ℝ, HasHurwitzRealRoots r α ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ∃ u : EuclideanSpace ℝ (Fin m),
          -(∑ i : Fin r, α i * ecbfRegressors sys.f r h x i) ≤
            iteratedLieDeriv sys.f r h x +
              ∑ j : Fin m,
                u.ofLp j * lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r - 1) h) x

theorem isECBF_def (sys : ControlAffineSystem n m) (r : ℕ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsECBF sys r h =
      (0 < r ∧ ContDiff ℝ (r + 1) h ∧ ContDiff ℝ r sys.f ∧
        ∃ α : Fin r → ℝ, HasHurwitzRealRoots r α ∧
          ∀ x : EuclideanSpace ℝ (Fin n),
            ∃ u : EuclideanSpace ℝ (Fin m),
              -(∑ i : Fin r, α i * ecbfRegressors sys.f r h x i) ≤
                iteratedLieDeriv sys.f r h x +
                  ∑ j : Fin m,
                    u.ofLp j * lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r - 1) h) x) :=
  rfl

/-- Literal extended-real supremum equivalence for Definition 2 (Eq. (6)):
`IsECBF sys r h` holds iff $\sup_{u \in \mathbb{R}^m} (L_f^r h(x) + L_g L_f^{r-1} h(x) u) \ge
-\bm{\alpha}^\top \mathbf{H}(x)$ in `EReal` for all $x \in \mathbb{R}^n$. -/
theorem isECBF_iff_iSup_ereal (sys : ControlAffineSystem n m) (r : ℕ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsECBF sys r h ↔
      0 < r ∧ ContDiff ℝ (r + 1) h ∧ ContDiff ℝ r sys.f ∧
        ∃ α : Fin r → ℝ, HasHurwitzRealRoots r α ∧
          ∀ x : EuclideanSpace ℝ (Fin n),
            ((-(∑ i : Fin r, α i * ecbfRegressors sys.f r h x i) : ℝ) : EReal) ≤
              ⨆ u : EuclideanSpace ℝ (Fin m),
                ((iteratedLieDeriv sys.f r h x +
                  ∑ j : Fin m,
                    u.ofLp j *
                      lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r - 1) h) x : ℝ) :
                  EReal) := by
  constructor
  · rintro ⟨hr, hh, hf, α, hroots, hex⟩
    refine ⟨hr, hh, hf, α, hroots, fun x ↦ ?_⟩
    obtain ⟨u, hu⟩ := hex x
    exact (EReal.coe_le_coe_iff.mpr hu).trans
      (le_iSup (fun u : EuclideanSpace ℝ (Fin m) ↦
        ((iteratedLieDeriv sys.f r h x +
          ∑ j : Fin m,
            u.ofLp j *
              lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r - 1) h) x : ℝ) : EReal)) u)
  · rintro ⟨hr, hh, hf, α, hroots, hsup⟩
    refine ⟨hr, hh, hf, α, hroots, fun x ↦ ?_⟩
    by_cases hzero : ∀ j : Fin m,
        lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r - 1) h) x = 0
    · refine ⟨0, ?_⟩
      have hconst : ∀ u : EuclideanSpace ℝ (Fin m),
          ((iteratedLieDeriv sys.f r h x +
            ∑ j : Fin m,
              u.ofLp j *
                lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r - 1) h) x : ℝ) : EReal) =
            ((iteratedLieDeriv sys.f r h x : ℝ) : EReal) := fun u ↦ by
        simp [hzero]
      have hsupx := hsup x
      simp only [hconst, ciSup_const] at hsupx
      have hle := EReal.coe_le_coe_iff.mp hsupx
      simpa [hzero] using hle
    · push Not at hzero
      obtain ⟨j₀, hj₀⟩ := hzero
      let b : Fin m → ℝ :=
        fun j ↦ lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r - 1) h) x
      let S : ℝ := ∑ j : Fin m, b j ^ 2
      have hS_pos : 0 < S :=
        lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ j₀))
      let c : ℝ :=
        (-(∑ i : Fin r, α i * ecbfRegressors sys.f r h x i) - iteratedLieDeriv sys.f r h x) / S
      refine ⟨WithLp.toLp 2 (fun j ↦ c * b j), ?_⟩
      have hsum : ∑ j : Fin m, (c * b j) * b j =
          -(∑ i : Fin r, α i * ecbfRegressors sys.f r h x i) - iteratedLieDeriv sys.f r h x := by
        calc ∑ j : Fin m, (c * b j) * b j
            = c * ∑ j : Fin m, b j ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := div_mul_cancel₀ _ hS_pos.ne'
      change -(∑ i : Fin r, α i * ecbfRegressors sys.f r h x i) ≤
        iteratedLieDeriv sys.f r h x + ∑ j : Fin m, (c * b j) * b j
      linarith

/-- Recursive ECBF cascade functions $\psi_0, \dots, \psi_r$ defined by $\psi_0(x) = h(x)$ and
$\psi_i(x) = L_f \psi_{i-1}(x) - \nu_i \psi_{i-1}(x)$ (Eq. (7)). -/
@[expose] noncomputable def ecbfPsi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (r : ℕ) (ν : Fin r → ℝ) (h : E → ℝ) : ℕ → E → ℝ
  | 0 => h
  | i + 1 =>
    if hi : i < r then
      fun x ↦ lieDeriv f (ecbfPsi f r ν h i) x - ν ⟨i, hi⟩ * ecbfPsi f r ν h i x
    else
      fun _ ↦ 0

@[simp]
theorem ecbfPsi_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (r : ℕ) (ν : Fin r → ℝ) (h : E → ℝ) :
    ecbfPsi f r ν h 0 = h := rfl

theorem ecbfPsi_succ_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (r : ℕ) (ν : Fin r → ℝ) (h : E → ℝ) {i : ℕ} (hi : i < r) (x : E) :
    ecbfPsi f r ν h (i + 1) x =
      lieDeriv f (ecbfPsi f r ν h i) x - ν ⟨i, hi⟩ * ecbfPsi f r ν h i x := by
  simp [ecbfPsi, hi]

/-- The `i`-th ECBF superlevel set $\mathcal{C}_i = \{x : \psi_i(x) \ge 0\}$ (Eq. (8)). -/
@[expose] def ecbfLevelSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (r : ℕ) (ν : Fin r → ℝ) (h : E → ℝ) (i : ℕ) : Set E :=
  {x : E | 0 ≤ ecbfPsi f r ν h i x}

/-- The ECBF safe intersection $\mathcal{S} = \bigcap_{i=0}^{r-1} \mathcal{C}_i$. -/
@[expose] def ecbfSafeSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (r : ℕ) (ν : Fin r → ℝ) (h : E → ℝ) : Set E :=
  ⋂ i : Fin r, ecbfLevelSet f r ν h i.1

theorem mem_ecbfSafeSet_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {r : ℕ} {ν : Fin r → ℝ} {h : E → ℝ} {x : E} :
    x ∈ ecbfSafeSet f r ν h ↔ ∀ i : Fin r, 0 ≤ ecbfPsi f r ν h i.1 x := by
  simp [ecbfSafeSet, ecbfLevelSet]

/-- Every state in `ecbfSafeSet` satisfies $h(x) \ge 0$ when $r > 0$. -/
theorem nonneg_of_mem_ecbfSafeSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {r : ℕ} (hr : 0 < r) {ν : Fin r → ℝ} {h : E → ℝ} {x : E}
    (hx : x ∈ ecbfSafeSet f r ν h) : 0 ≤ h x := by
  simpa using mem_ecbfSafeSet_iff.mp hx ⟨0, hr⟩

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

/-- Partial Vieta polynomial expansion for the ECBF cascade: for every $k \le r$,
$\psi_k(x) = \sum_{j=0}^{k} c_{k, j} L_f^j h(x)$, where
$\prod_{i=0}^{k-1} (X - \nu_i) = \sum_{j=0}^k c_{k, j} X^j$. -/
theorem ecbfPsi_eq_sum_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {h : E → ℝ} {U : Set E} {r : ℕ} (ν : Fin r → ℝ)
    (hU : IsOpen U) (hf : ContDiffOn ℝ r f U) (hh : ContDiffOn ℝ (r + 1) h U) :
    ∀ k : ℕ, (hk : k ≤ r) →
      ∀ x ∈ U,
        ecbfPsi f r ν h k x =
          ∑ j ∈ Finset.range (k + 1),
            (∏ i : Fin k,
              (Polynomial.X - Polynomial.C (ν ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))).coeff j *
              iteratedLieDeriv f j h x := by
  intro k
  induction k with
  | zero =>
    intro _ x _
    simp [ecbfPsi]
  | succ k ih =>
    intro hk x hx
    have hkr : k < r := Nat.lt_of_succ_le hk
    rw [ecbfPsi_succ_of_lt f r ν h hkr x]
    let P : Polynomial ℝ :=
      ∏ i : Fin k,
        (Polynomial.X - Polynomial.C (ν ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hkr)⟩))
    have h_eqOn : EqOn (ecbfPsi f r ν h k)
        (fun z ↦ ∑ j ∈ Finset.range (k + 1), P.coeff j * iteratedLieDeriv f j h z) U := by
      intro z hz
      exact ih (Nat.le_of_lt hkr) z hz
    have hdiff_rhs : DifferentiableAt ℝ
        (fun z ↦ ∑ j ∈ Finset.range (k + 1), P.coeff j * iteratedLieDeriv f j h z) x := by
      refine DifferentiableAt.fun_sum fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine (differentiableAt_iteratedLieDeriv_of_contDiffOn hU hx hf hh j ?_ ?_).const_mul _
      · intro _
        exact_mod_cast (show j ≤ r by omega)
      · exact_mod_cast (show j + 1 ≤ r + 1 by omega)
    have hfderiv_eq : fderiv ℝ (ecbfPsi f r ν h k) x =
        fderiv ℝ (fun z ↦ ∑ j ∈ Finset.range (k + 1), P.coeff j * iteratedLieDeriv f j h z) x :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h_eqOn)
    have hlie_lhs : lieDeriv f (ecbfPsi f r ν h k) x =
        ∑ j ∈ Finset.range (k + 1), P.coeff j * iteratedLieDeriv f (j + 1) h x := by
      rw [lieDeriv_def, hfderiv_eq]
      have hderiv_sum : HasFDerivAt
          (fun z ↦ ∑ j ∈ Finset.range (k + 1), P.coeff j * iteratedLieDeriv f j h z)
          (∑ j ∈ Finset.range (k + 1),
            P.coeff j • fderiv ℝ (iteratedLieDeriv f j h) x) x := by
        refine HasFDerivAt.fun_sum fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdj : DifferentiableAt ℝ (iteratedLieDeriv f j h) x := by
          refine differentiableAt_iteratedLieDeriv_of_contDiffOn hU hx hf hh j ?_ ?_
          · intro _
            exact_mod_cast (show j ≤ r by omega)
          · exact_mod_cast (show j + 1 ≤ r + 1 by omega)
        exact hdj.hasFDerivAt.const_mul (P.coeff j)
      rw [hderiv_sum.fderiv]
      simp [sum_apply, smul_apply, smul_eq_mul, lieDeriv_def, iteratedLieDeriv_succ]
    rw [hlie_lhs, ih (Nat.le_of_lt hkr) x hx]
    have hprod : (∏ i : Fin (k + 1),
        (Polynomial.X - Polynomial.C (ν ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))) =
        P * (Polynomial.X - Polynomial.C (ν ⟨k, hkr⟩)) := by
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hprod]
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : P.natDegree = k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hP_top : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hsplit : ∑ j ∈ Finset.range (k + 2),
        (P * (Polynomial.X - Polynomial.C (ν ⟨k, hkr⟩))).coeff j * iteratedLieDeriv f j h x =
        (∑ j ∈ Finset.range (k + 1),
          (P * (Polynomial.X - Polynomial.C (ν ⟨k, hkr⟩))).coeff (j + 1) *
            iteratedLieDeriv f (j + 1) h x) +
        (P * (Polynomial.X - Polynomial.C (ν ⟨k, hkr⟩))).coeff 0 * iteratedLieDeriv f 0 h x :=
      Finset.sum_range_succ'
        (fun j ↦ (P * (Polynomial.X - Polynomial.C (ν ⟨k, hkr⟩))).coeff j *
          iteratedLieDeriv f j h x) (k + 1)
    rw [hsplit, Finset.sum_range_succ' (fun j ↦ P.coeff j * iteratedLieDeriv f j h x) k]
    have hPX0 : (P * Polynomial.X).coeff 0 = 0 := by simp
    simp only [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      hPX0, zero_sub]
    rw [Finset.sum_range_succ
      (fun j ↦ P.coeff (j + 1) * (ν ⟨k, hkr⟩ * iteratedLieDeriv f (j + 1) h x)) k,
      hP_top, mul_add, Finset.mul_sum]
    ring

/-- Top-level Vieta identity for an ECBF:
$\psi_r(x) = L_f^r h(x) + \sum_{j=0}^{r-1} \alpha_j L_f^j h(x)$. -/
theorem ecbfPsi_eq_iteratedLieDeriv_add_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {h : E → ℝ} {U : Set E} {r : ℕ} {α ν : Fin r → ℝ}
    (hpoly : ecbfGainPoly r α = ∏ i : Fin r, (Polynomial.X - Polynomial.C (ν i)))
    (hU : IsOpen U) (hf : ContDiffOn ℝ r f U) (hh : ContDiffOn ℝ (r + 1) h U)
    {x : E} (hx : x ∈ U) :
    ecbfPsi f r ν h r x =
      iteratedLieDeriv f r h x + ∑ j : Fin r, α j * iteratedLieDeriv f j.1 h x := by
  have h1 := ecbfPsi_eq_sum_coeff ν hU hf hh r le_rfl x hx
  have hprod_eq : (∏ i : Fin r, (Polynomial.X - Polynomial.C (ν ⟨i.1, i.2⟩))) = ecbfGainPoly r α :=
    hpoly.symm
  rw [hprod_eq] at h1
  rw [h1, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have hcoeff_r : (ecbfGainPoly r α).coeff r = 1 := by
    rw [ecbfGainPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum]
    simp only [↓reduceIte, Polynomial.coeff_C_mul_X_pow]
    have hzero : ∑ i : Fin r, (if r = i.1 then α i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Nat.ne_of_gt i.2]
    rw [hzero, add_zero]
  rw [hcoeff_r, one_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff_j : (ecbfGainPoly r α).coeff j.1 = α j := by
    rw [ecbfGainPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum]
    simp only [Nat.ne_of_lt j.2, ↓reduceIte, zero_add, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
      simp [hne]
    · intro hj_mem
      exact False.elim (hj_mem (Finset.mem_univ j))
  rw [hcoeff_j]

/-- Control Lie derivative of $\psi_i$ vanishes for $i < r - 1$ and equals
$L_{g_l} L_f^{r-1} h(x)$ for $i = r - 1$ when $h$ has relative degree $r$ on `U`. -/
theorem lieDeriv_controlCol_ecbfPsi {sys : ControlAffineSystem n m}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    (ν : Fin r → ℝ) (hU : IsOpen U) (hf : ContDiffOn ℝ r sys.f U) (hh : ContDiffOn ℝ (r + 1) h U)
    (hrel : ∀ j < r - 1, ∀ l : Fin m, ∀ x ∈ U,
      lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f j h) x = 0)
    {k : ℕ} (hk : k < r) (l : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    lieDeriv (sys.controlCol l) (ecbfPsi sys.f r ν h k) x =
      if k = r - 1 then
        lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f (r - 1) h) x
      else 0 := by
  let P : Polynomial ℝ :=
    ∏ i : Fin k,
      (Polynomial.X - Polynomial.C (ν ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hk)⟩))
  have h_eqOn : EqOn (ecbfPsi sys.f r ν h k)
      (fun z ↦ ∑ j ∈ Finset.range (k + 1), P.coeff j * iteratedLieDeriv sys.f j h z) U :=
    fun z hz ↦ ecbfPsi_eq_sum_coeff ν hU hf hh k (Nat.le_of_lt hk) z hz
  have hfderiv_eq : fderiv ℝ (ecbfPsi sys.f r ν h k) x =
      fderiv ℝ (fun z ↦ ∑ j ∈ Finset.range (k + 1), P.coeff j * iteratedLieDeriv sys.f j h z) x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h_eqOn)
  have hderiv_sum : HasFDerivAt
      (fun z ↦ ∑ j ∈ Finset.range (k + 1), P.coeff j * iteratedLieDeriv sys.f j h z)
      (∑ j ∈ Finset.range (k + 1),
        P.coeff j • fderiv ℝ (iteratedLieDeriv sys.f j h) x) x := by
    refine HasFDerivAt.fun_sum fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdj : DifferentiableAt ℝ (iteratedLieDeriv sys.f j h) x := by
      refine differentiableAt_iteratedLieDeriv_of_contDiffOn hU hx hf hh j ?_ ?_
      · intro _
        exact_mod_cast (show j ≤ r by omega)
      · exact_mod_cast (show j + 1 ≤ r + 1 by omega)
    exact hdj.hasFDerivAt.const_mul (P.coeff j)
  rw [lieDeriv_def, hfderiv_eq, hderiv_sum.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, ← lieDeriv_def]
  by_cases hkr : k = r - 1
  · subst hkr
    simp only [↓reduceIte]
    rw [Finset.sum_range_succ]
    have hsum0 : ∑ j ∈ Finset.range (r - 1),
        P.coeff j * lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f j h) x = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hrel j (Finset.mem_range.mp hj) l x hx, mul_zero]
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : P.natDegree = r - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hP_lead : P.coeff (r - 1) = 1 := by
      rw [← hP_deg]
      exact hP_monic.leadingCoeff
    rw [hsum0, zero_add, hP_lead, one_mul]
  · simp only [hkr, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < r - 1 := by
      have := Finset.mem_range.mp hj
      omega
    rw [hrel j hj_lt l x hx, mul_zero]

/-- Local-horizon form of **Theorem 1**: along any local forward ODE solution
`x` on `[0, T]` staying in `E_set` and starting in
$\mathcal{S} = \bigcap_{i=0}^{r-1} \mathcal{C}_i$, every ECBF level $\psi_i(x(t))$ remains
nonnegative for all $t \in [0, T]$. -/
theorem mem_ecbfSafeSet_of_isLocalForwardODESol (sys : ControlAffineSystem n m)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {E_set : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ} (hr : 0 < r) {α ν : Fin r → ℝ}
    (hE : IsOpen E_set)
    (hpoly : ecbfGainPoly r α = ∏ i : Fin r, (Polynomial.X - Polynomial.C (ν i)))
    (hf : ContDiffOn ℝ r sys.f E_set) (hh : ContDiffOn ℝ (r + 1) h E_set)
    (hrel : ∀ j < r - 1, ∀ l : Fin m, ∀ x ∈ E_set,
      lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f j h) x = 0)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hk : ∀ x ∈ E_set,
      -(∑ i : Fin r, α i * iteratedLieDeriv sys.f i.1 h x) ≤
        iteratedLieDeriv sys.f r h x +
          ∑ l : Fin m, (k x).ofLp l *
            lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f (r - 1) h) x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ecbfSafeSet sys.f r ν h)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsLocalForwardODESol (sys.closedLoopField k) E_set x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ ecbfSafeSet sys.f r ν h := by
  have hdiff_psi : ∀ i : Fin r, ∀ z ∈ E_set, DifferentiableAt ℝ (ecbfPsi sys.f r ν h i.1) z := by
    intro i z hz
    let P : Polynomial ℝ :=
      ∏ j : Fin i.1,
        (Polynomial.X - Polynomial.C (ν ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt i.2)⟩))
    have h_eqOn : EqOn (ecbfPsi sys.f r ν h i.1)
        (fun w ↦ ∑ j ∈ Finset.range (i.1 + 1), P.coeff j * iteratedLieDeriv sys.f j h w) E_set :=
      fun w hw ↦ ecbfPsi_eq_sum_coeff ν hE hf hh i.1 (Nat.le_of_lt i.2) w hw
    have hdiff_rhs : DifferentiableAt ℝ
        (fun w ↦ ∑ j ∈ Finset.range (i.1 + 1), P.coeff j * iteratedLieDeriv sys.f j h w) z := by
      refine DifferentiableAt.fun_sum fun j hj ↦ ?_
      have hj_le : j ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine (differentiableAt_iteratedLieDeriv_of_contDiffOn hE hz hf hh j ?_ ?_).const_mul _
      · intro _
        exact_mod_cast (show j ≤ r by omega)
      · exact_mod_cast (show j + 1 ≤ r + 1 by omega)
    exact hdiff_rhs.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hE.mem_nhds hz) h_eqOn)
  have h_downward : ∀ d : ℕ, ∀ i : Fin r, r - 1 - i.1 = d →
      ∀ s ∈ Icc 0 T, 0 ≤ ecbfPsi sys.f r ν h i.1 (x s) := by
    intro d
    induction d with
    | zero =>
      intro i hid s hs
      have hir : i.1 = r - 1 := by omega
      have hneg_psi : ∀ u ∈ Ico 0 T,
          HasDerivWithinAt (fun w ↦ -ecbfPsi sys.f r ν h (r - 1) (x w))
            (-lieDeriv (sys.closedLoopField k) (ecbfPsi sys.f r ν h (r - 1)) (x u)) (Ici u) u := by
        intro u hu
        have hcomp := (hdiff_psi ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ (x u)
          (hx.mem_domain (Ico_subset_Icc_self hu))).hasFDerivAt.comp_hasDerivWithinAt u
            (hx.hasDerivWithinAt_Ici hu)
        exact hcomp.neg
      have hle : ∀ u ∈ Ico 0 T,
          -lieDeriv (sys.closedLoopField k) (ecbfPsi sys.f r ν h (r - 1)) (x u) ≤
            -(-ν ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) *
              (-ecbfPsi sys.f r ν h (r - 1) (x u)) := by
        intro u hu
        have hxu : x u ∈ E_set := hx.mem_domain (Ico_subset_Icc_self hu)
        rw [sys.lieDeriv_closedLoopField k (ecbfPsi sys.f r ν h (r - 1)) (x u)]
        simp only [lieDeriv_controlCol_ecbfPsi ν hE hf hh hrel
          (Nat.sub_lt hr Nat.zero_lt_one) _ hxu, ↓reduceIte]
        have hsucc := ecbfPsi_succ_of_lt sys.f r ν h (Nat.sub_lt hr Nat.zero_lt_one) (x u)
        have hr_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr
        rw [hr_eq] at hsucc
        have hvieta := ecbfPsi_eq_iteratedLieDeriv_add_sum hpoly hE hf hh hxu
        have hk_u := hk (x u) hxu
        linarith
      have hcont : ContinuousOn (fun w ↦ -ecbfPsi sys.f r ν h (r - 1) (x w)) (Icc 0 T) :=
        fun u hu ↦ ((hdiff_psi ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ (x u)
          (hx.mem_domain hu)).continuousAt.comp_continuousWithinAt
          (hx.continuousOn u hu)).neg
      have hdecay := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hcont hneg_psi hle hs
      rw [hx.apply_zero] at hdecay
      have hx₀_i : 0 ≤ ecbfPsi sys.f r ν h (r - 1) x₀ :=
        hir ▸ mem_ecbfSafeSet_iff.mp hx₀ i
      have hmul_nonpos : -ecbfPsi sys.f r ν h (r - 1) x₀ *
          Real.exp (-(-ν ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ * (s - 0))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx₀_i) (Real.exp_pos _).le
      have hgoal : 0 ≤ ecbfPsi sys.f r ν h (r - 1) (x s) := by linarith
      simpa [hir] using hgoal
    | succ d ih =>
      intro i hid s hs
      have hi_lt : i.1 < r - 1 := by omega
      have hid' : r - 1 - (i.1 + 1) = d := by omega
      have h_ih : ∀ u ∈ Icc 0 T, 0 ≤ ecbfPsi sys.f r ν h (i.1 + 1) (x u) :=
        fun u hu ↦ ih ⟨i.1 + 1, by omega⟩ hid' u hu
      have hneg_psi : ∀ u ∈ Ico 0 T,
          HasDerivWithinAt (fun w ↦ -ecbfPsi sys.f r ν h i.1 (x w))
            (-lieDeriv (sys.closedLoopField k) (ecbfPsi sys.f r ν h i.1) (x u)) (Ici u) u := by
        intro u hu
        have hcomp := (hdiff_psi i (x u) (hx.mem_domain (Ico_subset_Icc_self hu))).hasFDerivAt
          |>.comp_hasDerivWithinAt u (hx.hasDerivWithinAt_Ici hu)
        exact hcomp.neg
      have hle : ∀ u ∈ Ico 0 T,
          -lieDeriv (sys.closedLoopField k) (ecbfPsi sys.f r ν h i.1) (x u) ≤
            -(-ν i) * (-ecbfPsi sys.f r ν h i.1 (x u)) := by
        intro u hu
        have hxu : x u ∈ E_set := hx.mem_domain (Ico_subset_Icc_self hu)
        rw [sys.lieDeriv_closedLoopField k (ecbfPsi sys.f r ν h i.1) (x u)]
        have hne : i.1 ≠ r - 1 := Nat.ne_of_lt hi_lt
        simp only [lieDeriv_controlCol_ecbfPsi ν hE hf hh hrel i.2 _ hxu, hne, ↓reduceIte,
          mul_zero, Finset.sum_const_zero, add_zero]
        have hsucc := ecbfPsi_succ_of_lt sys.f r ν h i.2 (x u)
        have hu_pos := h_ih u (Ico_subset_Icc_self hu)
        linarith
      have hcont : ContinuousOn (fun w ↦ -ecbfPsi sys.f r ν h i.1 (x w)) (Icc 0 T) :=
        fun u hu ↦ ((hdiff_psi i (x u) (hx.mem_domain hu)).continuousAt.comp_continuousWithinAt
          (hx.continuousOn u hu)).neg
      have hdecay := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hcont hneg_psi hle hs
      rw [hx.apply_zero] at hdecay
      have hx₀_i : 0 ≤ ecbfPsi sys.f r ν h i.1 x₀ := mem_ecbfSafeSet_iff.mp hx₀ i
      have hmul_nonpos : -ecbfPsi sys.f r ν h i.1 x₀ * Real.exp (-(-ν i * (s - 0))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx₀_i) (Real.exp_pos _).le
      linarith
  rw [mem_ecbfSafeSet_iff]
  intro i
  exact h_downward (r - 1 - i.1) i rfl t ht

/-- **Theorem 1 (`[SreenathACC16]`)**:
If `h` is an ECBF of order `r` on an open set `E_set` (with relative degree `r` on `E_set`), then
any feedback controller $k : \mathbb{R}^n \to \mathbb{R}^m$ satisfying
$L_f^r h(x) + L_g L_f^{r-1} h(x) k(x) \ge -\bm{\alpha}^\top \mathbf{H}(x)$ for all
$x \in E_{\mathrm{set}}$ renders the safe set $\mathcal{S} = \bigcap_{i=0}^{r-1} \mathcal{C}_i$
forward invariant on `E_set`. -/
theorem isForwardInvariantOn_ecbfSafeSet (sys : ControlAffineSystem n m)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {E_set : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ} (hr : 0 < r) {α ν : Fin r → ℝ}
    (hE : IsOpen E_set)
    (hpoly : ecbfGainPoly r α = ∏ i : Fin r, (Polynomial.X - Polynomial.C (ν i)))
    (hf : ContDiffOn ℝ r sys.f E_set) (hh : ContDiffOn ℝ (r + 1) h E_set)
    (hrel : ∀ j < r - 1, ∀ l : Fin m, ∀ x ∈ E_set,
      lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f j h) x = 0)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hk : ∀ x ∈ E_set,
      -(∑ i : Fin r, α i * iteratedLieDeriv sys.f i.1 h x) ≤
        iteratedLieDeriv sys.f r h x +
          ∑ l : Fin m, (k x).ofLp l *
            lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f (r - 1) h) x) :
    IsForwardInvariantOn (sys.closedLoopField k) E_set (ecbfSafeSet sys.f r ν h) :=
  fun _ hx₀ _ hx _ ht ↦
    mem_ecbfSafeSet_of_isLocalForwardODESol sys hr hE hpoly hf hh hrel hk hx₀
      (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- **Theorem 1 (global $\mathbb{R}^n$ form, `[SreenathACC16]`)**:
When `h` has relative degree `r` on $\mathbb{R}^n$ and `ecbfGainPoly r α` has real roots `ν`,
any feedback controller $k : \mathbb{R}^n \to \mathbb{R}^m$ satisfying
$L_f^r h(x) + L_g L_f^{r-1} h(x) k(x) \ge -\bm{\alpha}^\top \mathbf{H}(x)$ on $\mathbb{R}^n$
renders $\mathcal{S} = \bigcap_{i=0}^{r-1} \mathcal{C}_i$ forward invariant on $\mathbb{R}^n$ and
guarantees $h(x(t)) \ge 0$ for all $t \ge 0$ whenever $x_0 \in \mathcal{S}$. -/
theorem isForwardInvariant_ecbfSafeSet_of_isECBF (sys : ControlAffineSystem n m)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℕ} (hr : 0 < r) {α ν : Fin r → ℝ}
    (hpoly : ecbfGainPoly r α = ∏ i : Fin r, (Polynomial.X - Polynomial.C (ν i)))
    (hf : ContDiff ℝ r sys.f) (hh : ContDiff ℝ (r + 1) h)
    (hrel : ∀ j < r - 1, ∀ l : Fin m, ∀ x : EuclideanSpace ℝ (Fin n),
      lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f j h) x = 0)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hk : ∀ x : EuclideanSpace ℝ (Fin n),
      -(∑ i : Fin r, α i * iteratedLieDeriv sys.f i.1 h x) ≤
        iteratedLieDeriv sys.f r h x +
          ∑ l : Fin m, (k x).ofLp l *
            lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f (r - 1) h) x) :
    IsForwardInvariant (sys.closedLoopField k) (ecbfSafeSet sys.f r ν h) ∧
      ∀ x₀ ∈ ecbfSafeSet sys.f r ν h,
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsGlobalForwardODESol (sys.closedLoopField k) univ x₀ x →
            ∀ t : ℝ, 0 ≤ t → 0 ≤ h (x t) := by
  have hinv := isForwardInvariantOn_ecbfSafeSet sys hr isOpen_univ hpoly
    hf.contDiffOn hh.contDiffOn (fun j hj l x _ ↦ hrel j hj l x) (fun x _ ↦ hk x)
  refine ⟨?_, fun x₀ hx₀ x hx t ht ↦
    nonneg_of_mem_ecbfSafeSet hr (hinv x₀ hx₀ x hx t ht)⟩
  intro x₀ hx₀ x hx t ht
  exact hinv x₀ hx₀ x hx t ht

end ECBF

/-! ### 4. Vector Relative Degree and Decoupling Matrix (Definition 3) -/

section VectorRelativeDegree

variable {n m : ℕ}

/-- The $m \times m$ decoupling matrix $B(x)$ with $(i, j)$-entry
$L_{g_j} L_f^{r_i - 1} y_i(x)$ (Eq. (11)), defined as the canonical
`Dynamics.decouplingMatrix`. -/
noncomputable abbrev decouplingMatrix (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  Dynamics.decouplingMatrix sys.f sys.controlCol (fun i z ↦ (y z).ofLp i) r x

@[simp]
theorem decouplingMatrix_apply (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin m) :
    decouplingMatrix sys y r x i j =
      lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) x :=
  rfl

/-- The $i$-th row of the decoupling matrix $B(x)$ viewed as a column vector
$b_i(x) \in \mathbb{R}^m$ (Eq. (11)). -/
@[expose] noncomputable def decouplingRow (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (decouplingMatrix sys y r x i)

@[simp]
theorem decouplingRow_apply (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin m) :
    (decouplingRow sys y r x i).ofLp j =
      lieDeriv (sys.controlCol j) (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) x :=
  rfl

/-- Inner product $\langle b_i(x), u \rangle$ equals the $i$-th entry of $B(x) u$. -/
theorem inner_decouplingRow (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (u : EuclideanSpace ℝ (Fin m)) :
    ⟪decouplingRow sys y r x i, u⟫ = (decouplingMatrix sys y r x *ᵥ u.ofLp) i := by
  simp [PiLp.inner_apply, decouplingRow, Matrix.mulVec, dotProduct, mul_comm]

/-- **Vector Relative Degree on a domain** (`[Isidori]`, Definition 3, Eq. (11)):
transparent specialization of the canonical `Dynamics.HasVectorRelativeDegreeOn`. -/
abbrev HasVectorRelativeDegreeOn (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (E_set : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Dynamics.HasVectorRelativeDegreeOn sys.f sys.controlCol (fun i z ↦ (y z).ofLp i) E_set r

/-- **Vector Relative Degree at a point** (Definition 3):
$y : \mathbb{R}^n \to \mathbb{R}^m$ has vector relative degree $r = (r_1, \dots, r_m)$ at $x_0$ if
there is an open neighborhood $U$ of $x_0$ on which $y$ has vector relative degree $r$. -/
@[expose] def HasVectorRelativeDegreeAt (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x₀ ∈ U ∧ HasVectorRelativeDegreeOn sys y r U

theorem hasVectorRelativeDegreeAt_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasVectorRelativeDegreeAt sys y r x₀ =
      (∃ U : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ x₀ ∈ U ∧ HasVectorRelativeDegreeOn sys y r U) := rfl

theorem hasVectorRelativeDegreeOn_iff (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (E_set : Set (EuclideanSpace ℝ (Fin n))) :
    HasVectorRelativeDegreeOn sys y r E_set ↔
      (∀ i : Fin m, 0 < r i) ∧
        (∀ i : Fin m, ∀ j < r i - 1, ∀ l : Fin m, ∀ x ∈ E_set,
          lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f j (fun z ↦ (y z).ofLp i)) x = 0) ∧
        (∀ x ∈ E_set, IsUnit (decouplingMatrix sys y r x).det) := by
  refine ⟨fun h ↦ ⟨h.1, fun i j hj l x hx ↦ h.2.1 i l j hj x hx,
    fun x hx ↦ (Matrix.isUnit_iff_isUnit_det _).mp (h.2.2 x hx)⟩,
    fun ⟨hpos, hzero, hdet⟩ ↦ ⟨hpos, fun i l j hj x hx ↦ hzero i j hj l x hx,
      fun x hx ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (hdet x hx)⟩⟩

theorem det_decouplingMatrix_isUnit {sys : ControlAffineSystem n m}
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {r : Fin m → ℕ} {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ E_set) :
    IsUnit (decouplingMatrix sys y r x).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (hrel.isUnit_decouplingMatrix hx)

end VectorRelativeDegree

/-! ### 5. Compatibility of Affine Inequality Constraints (Definition 4 & Lemma 1) -/

section Compatibility

variable {m : ℕ}

/-- **Compatibility of affine inequality constraints** (Definition 4, `main.tex:153-158`):
a collection $c_i + \langle d_i, u \rangle \ge 0$ ($i \in \iota$) is compatible if there exists
$u \in \mathbb{R}^m$ satisfying every inequality simultaneously. -/
@[expose] def AreAffineConstraintsCompatible {ι : Type*} (c : ι → ℝ)
    (d : ι → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin m), ∀ i : ι, 0 ≤ c i + ⟪d i, u⟫

theorem areAffineConstraintsCompatible_def {ι : Type*} (c : ι → ℝ)
    (d : ι → EuclideanSpace ℝ (Fin m)) :
    AreAffineConstraintsCompatible c d =
      ∃ u : EuclideanSpace ℝ (Fin m), ∀ i : ι, 0 ≤ c i + ⟪d i, u⟫ := rfl

/-- **Lemma 1**:
A finite collection of affine inequality constraints $c_i + \langle d_i, u \rangle \ge 0$ is
compatible if and only if for all $\lambda_i \ge 0$,
$\sum_i \lambda_i d_i = 0 \implies \sum_i \lambda_i c_i \ge 0$. -/
theorem areAffineConstraintsCompatible_iff {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (d : ι → EuclideanSpace ℝ (Fin m)) :
    AreAffineConstraintsCompatible c d ↔
      ∀ lam : ι → ℝ, (∀ i : ι, 0 ≤ lam i) → (∑ i : ι, lam i • d i = 0) →
        0 ≤ ∑ i : ι, lam i * c i := by
  let D : Matrix ι (Fin m) ℝ := Matrix.of fun i j ↦ -(d i).ofLp j
  have hfeas : AreAffineConstraintsCompatible c d ↔ ∃ v : Fin m → ℝ, D *ᵥ v ≤ c := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u.ofLp, fun i ↦ ?_⟩
      have hdot : (D *ᵥ u.ofLp) i = -⟪d i, u⟫ := by
        simp [D, Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.sum_neg_distrib, mul_comm]
      linarith [hu i]
    · rintro ⟨v, hv⟩
      refine ⟨WithLp.toLp 2 v, fun i ↦ ?_⟩
      have hdot : (D *ᵥ v) i = -⟪d i, WithLp.toLp 2 v⟫ := by
        simp [D, Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.sum_neg_distrib, mul_comm]
      linarith [hv i]
  rw [hfeas, D.exists_mulVec_le_iff_not_exists_dual c]
  constructor
  · intro hnot lam hlam hsum
    by_contra hneg
    push Not at hneg
    refine hnot ⟨lam, hlam, ?_, ?_⟩
    · ext j
      have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) hsum
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hj
      simp only [D, Matrix.mulVec, dotProduct, transpose_apply, of_apply, neg_mul,
        Finset.sum_neg_distrib, Pi.zero_apply, neg_eq_zero]
      simpa [mul_comm] using hj
    · simpa [dotProduct] using hneg
  · rintro hall ⟨lam, hlam, hDlam, hdot_lt⟩
    have hsum : ∑ i : ι, lam i • d i = 0 := by
      ext j
      have hj := congrFun hDlam j
      simp only [D, Matrix.mulVec, dotProduct, transpose_apply, of_apply, neg_mul,
        Finset.sum_neg_distrib, Pi.zero_apply, neg_eq_zero] at hj
      simpa [mul_comm] using hj
    have hge := hall lam hlam hsum
    have hdot_eq : lam ⬝ᵥ c = ∑ i : ι, lam i * c i := rfl
    linarith

end Compatibility

end Papers.arxiv_2509_04220
