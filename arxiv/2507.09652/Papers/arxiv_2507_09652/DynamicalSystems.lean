module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Niklas Boers,
   "Machine-Precision Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data",
   arXiv:2507.09652 (v1), https://arxiv.org/abs/2507.09652. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Lorenz96
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chaotic Dynamical Systems Benchmark Models

Formalization of the three continuous-time autonomous ordinary differential equation benchmark
models studied in `arXiv:2507.09652v2` (*"Machine-Precision Prediction of Low-Dimensional Chaotic
Systems from Noise-Free Data"* by Christof Schötz and Niklas Boers), proved under standard Lean
axioms:

1. **Lorenz-63 (L63)**: the three-dimensional quadratic vector field `lorenz63Field` with
   parameters `(a, b, c)` and its standard chaotic parameterization `standardLorenz63Field` with
   `(a, b, c) = (10, 28, 8 / 3)`, together with coordinate evaluation lemmas, its degree-2
   multivariate polynomial representation (`lorenz63MvPoly`, `eval_lorenz63MvPoly`,
   `totalDegree_lorenz63MvPoly_one`, `totalDegree_lorenz63MvPoly_two`,
   `sup_totalDegree_lorenz63MvPoly`), smoothness (`contDiff_lorenz63Field`), rotational
   equivariance under `(x, y, z) ↦ (-x, -y, z)` (`lorenz63Field_rot_symm`), and the origin
   equilibrium (`lorenz63Field_origin`).
2. **Thomas' Cyclically Symmetric Attractor (TCSA)**: the three-dimensional smooth non-polynomial
   vector field `thomasField b` and its standard parameterization `standardThomasField`
   (`b = 0.208`), coordinate evaluation lemmas, smoothness (`contDiff_thomasField`),
   non-polynomiality (`not_exists_mvPolynomial_thomasField`), cyclic permutation equivariance
   (`thomasField_cyclic_equivariant`), global Lipschitz continuity (`lipschitzWith_thomasField`),
   and global trajectory existence and uniqueness via `thomasFlow` (`hasDerivAt_thomasFlow`,
   `eq_thomasFlow`).
3. **Lorenz-96 (L96)**: the `(m + 1)`-dimensional cyclically coupled quadratic vector field
   `lorenz96Field m F` and its standard parameterization `standardLorenz96Field m` (`F = 8`),
   coordinate evaluation lemmas including explicit boundary index formulas for `0` and
   `Fin.last m` when `3 ≤ m` (`lorenz96Field_apply_zero`, `lorenz96Field_apply_last`), its
   degree-2 multivariate polynomial representation (`lorenz96MvPoly`, `eval_lorenz96MvPoly`,
   `totalDegree_lorenz96MvPoly`), smoothness (`contDiff_lorenz96Field`), cyclic shift equivariance
   (`lorenz96Field_shift_equivariant`), the quadratic energy identity (`inner_lorenz96Field`,
   `inner_lorenz96Field_unforced`), the constant steady state (`lorenz96Field_const`), the bridges
   to `Dynamics.lorenz96Vec`, `Dynamics.lorenz96Energy`, and `Dynamics.lorenz96EnergyRate` over
   `ZMod (m + 1)` (`lorenz96Field_apply_eq_lorenz96Vec`, `lorenz96Energy_eq_half_norm_sq`,
   `inner_lorenz96Field_eq_lorenz96EnergyRate`), and strict radial energy dissipation outside the
   trapping ball (`inner_lorenz96Field_lt_zero_of_norm_gt`).

## Main declarations

- `Papers.arxiv_2507_09652.lorenz63Field`,
  `Papers.arxiv_2507_09652.standardLorenz63Field`,
  `Papers.arxiv_2507_09652.lorenz63MvPoly`,
  `Papers.arxiv_2507_09652.eval_lorenz63MvPoly`,
  `Papers.arxiv_2507_09652.sup_totalDegree_lorenz63MvPoly`,
  `Papers.arxiv_2507_09652.contDiff_lorenz63Field`,
  `Papers.arxiv_2507_09652.lorenz63Field_rot_symm`,
  `Papers.arxiv_2507_09652.lorenz63Field_origin`.
- `Papers.arxiv_2507_09652.thomasField`,
  `Papers.arxiv_2507_09652.standardThomasField`,
  `Papers.arxiv_2507_09652.contDiff_thomasField`,
  `Papers.arxiv_2507_09652.not_exists_mvPolynomial_thomasField`,
  `Papers.arxiv_2507_09652.thomasField_cyclic_equivariant`,
  `Papers.arxiv_2507_09652.lipschitzWith_thomasField`,
  `Papers.arxiv_2507_09652.thomasFlow`,
  `Papers.arxiv_2507_09652.hasDerivAt_thomasFlow`,
  `Papers.arxiv_2507_09652.eq_thomasFlow`.
- `Papers.arxiv_2507_09652.lorenz96Field`,
  `Papers.arxiv_2507_09652.standardLorenz96Field`,
  `Papers.arxiv_2507_09652.lorenz96MvPoly`,
  `Papers.arxiv_2507_09652.eval_lorenz96MvPoly`,
  `Papers.arxiv_2507_09652.totalDegree_lorenz96MvPoly`,
  `Papers.arxiv_2507_09652.contDiff_lorenz96Field`,
  `Papers.arxiv_2507_09652.lorenz96Field_shift_equivariant`,
  `Papers.arxiv_2507_09652.inner_lorenz96Field`,
  `Papers.arxiv_2507_09652.lorenz96Field_const`,
  `Papers.arxiv_2507_09652.lorenz96Field_apply_eq_lorenz96Vec`,
  `Papers.arxiv_2507_09652.lorenz96Energy_eq_half_norm_sq`,
  `Papers.arxiv_2507_09652.inner_lorenz96Field_eq_lorenz96EnergyRate`,
  `Papers.arxiv_2507_09652.inner_lorenz96Field_lt_zero_of_norm_gt`.

## Source correspondence

- `\label{eq:l63}` (`sec_intro.tex`) and `\label{eq:lorenz}` (`sec_setup.tex`):
  `standardLorenz63Field`, `lorenz63MvPoly`, `sup_totalDegree_lorenz63MvPoly`.
- Parameterized Lorenz-63 vector field $f_{\mathsf{L63}}$ (`sec_app_polyode.tex`):
  `lorenz63Field`.
- `\label{eq:thomas}` (`sec_setup.tex`): `thomasField`, `standardThomasField`,
  `contDiff_thomasField`, `not_exists_mvPolynomial_thomasField`, `lipschitzWith_thomasField`,
  `thomasFlow`, `hasDerivAt_thomasFlow`, `eq_thomasFlow`.
- Lorenz-96 vector field (`sec_setup.tex` and `sec_intro.tex`): `lorenz96Field`,
  `standardLorenz96Field`, `lorenz96Field_apply_zero`, `lorenz96Field_apply_last`,
  `lorenz96MvPoly`, `totalDegree_lorenz96MvPoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09652

open PaperLib
open scoped InnerProductSpace NNReal

/-! ### Lorenz-63 System -/

/-- Parameterized Lorenz-63 vector field on `EuclideanSpace ℝ (Fin 3)`:
`(x, y, z) ↦ (a (y - x), x (b - z) - y, x y - c z)`. -/
def lorenz63Field (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a * (u 1 - u 0), u 0 * (b - u 2) - u 1, u 0 * u 1 - c * u 2]

/-- Defining equation for `lorenz63Field`. -/
theorem lorenz63Field_def (a b c : ℝ) :
    lorenz63Field a b c = fun u ↦
      WithLp.toLp 2 ![a * (u 1 - u 0), u 0 * (b - u 2) - u 1, u 0 * u 1 - c * u 2] := by
  rfl

/-- Pointwise defining equation for `lorenz63Field`. -/
theorem lorenz63Field_apply_eq (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field a b c u =
      WithLp.toLp 2 ![a * (u 1 - u 0), u 0 * (b - u 2) - u 1, u 0 * u 1 - c * u 2] := by
  rfl

/-- Standard chaotic Lorenz-63 vector field with parameters `(a, b, c) = (10, 28, 8 / 3)`. -/
noncomputable def standardLorenz63Field :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  lorenz63Field 10 28 (8 / 3)

/-- Defining equation for `standardLorenz63Field`. -/
theorem standardLorenz63Field_def :
    standardLorenz63Field = lorenz63Field 10 28 (8 / 3) := by
  rfl

@[simp, grind =]
theorem standardLorenz63Field_apply (u : EuclideanSpace ℝ (Fin 3)) :
    standardLorenz63Field u = lorenz63Field 10 28 (8 / 3) u := by
  rfl

@[simp, grind =]
theorem lorenz63Field_apply_zero (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field a b c u 0 = a * (u 1 - u 0) := by
  rfl

@[simp, grind =]
theorem lorenz63Field_apply_one (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field a b c u 1 = u 0 * (b - u 2) - u 1 := by
  rfl

@[simp, grind =]
theorem lorenz63Field_apply_two (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field a b c u 2 = u 0 * u 1 - c * u 2 := by
  rfl

/-- Coordinate multivariate polynomials of the parameterized Lorenz-63 vector field in
`MvPolynomial (Fin 3) ℝ`. -/
noncomputable def lorenz63MvPoly (a b c : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.C a * (MvPolynomial.X 1 - MvPolynomial.X 0),
    MvPolynomial.X 0 * (MvPolynomial.C b - MvPolynomial.X 2) - MvPolynomial.X 1,
    MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 2]

/-- Defining equation for `lorenz63MvPoly`. -/
theorem lorenz63MvPoly_def (a b c : ℝ) :
    lorenz63MvPoly a b c =
      ![MvPolynomial.C a * (MvPolynomial.X 1 - MvPolynomial.X 0),
        MvPolynomial.X 0 * (MvPolynomial.C b - MvPolynomial.X 2) - MvPolynomial.X 1,
        MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 2] := by
  rfl

@[simp, grind =]
theorem lorenz63MvPoly_zero (a b c : ℝ) :
    lorenz63MvPoly a b c 0 = MvPolynomial.C a * (MvPolynomial.X 1 - MvPolynomial.X 0) := by
  rfl

@[simp, grind =]
theorem lorenz63MvPoly_one (a b c : ℝ) :
    lorenz63MvPoly a b c 1 =
      MvPolynomial.X 0 * (MvPolynomial.C b - MvPolynomial.X 2) - MvPolynomial.X 1 := by
  rfl

@[simp, grind =]
theorem lorenz63MvPoly_two (a b c : ℝ) :
    lorenz63MvPoly a b c 2 =
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 2 := by
  rfl

/-- Evaluating `lorenz63MvPoly a b c` at `u` recovers `lorenz63Field a b c u`. -/
@[simp]
theorem eval_lorenz63MvPoly (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    MvPolynomial.eval u.ofLp (lorenz63MvPoly a b c i) = lorenz63Field a b c u i := by
  fin_cases i <;> simp

private lemma totalDegree_X_fin {d : ℕ} (i : Fin d) :
    (MvPolynomial.X i : MvPolynomial (Fin d) ℝ).totalDegree = 1 :=
  MvPolynomial.totalDegree_X i

private lemma totalDegree_C_mul_le {d : ℕ} (r : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.C r * p).totalDegree ≤ p.totalDegree := by
  calc
    (MvPolynomial.C r * p).totalDegree ≤
        (MvPolynomial.C r : MvPolynomial (Fin d) ℝ).totalDegree + p.totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = p.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]

private lemma totalDegree_neg_eq {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    (-p).totalDegree = p.totalDegree := by
  have hle : ∀ q : MvPolynomial (Fin d) ℝ, (-q).totalDegree ≤ q.totalDegree := fun q ↦ by
    have hrew : -q = MvPolynomial.C (-1) * q := by rw [map_neg, map_one, neg_one_mul]
    rw [hrew]
    exact totalDegree_C_mul_le (-1) q
  exact le_antisymm (hle p) (by simpa only [neg_neg] using hle (-p))

private lemma totalDegree_sub_le {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (by rw [totalDegree_neg_eq])

private lemma totalDegree_X_mul_X {d : ℕ} (i j : Fin d) :
    ((MvPolynomial.X i : MvPolynomial (Fin d) ℝ) * MvPolynomial.X j).totalDegree = 2 := by
  rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i)
    (MvPolynomial.X_ne_zero j), totalDegree_X_fin, totalDegree_X_fin]

/-- The first coordinate of `lorenz63MvPoly` has total degree at most `1`. -/
theorem totalDegree_lorenz63MvPoly_zero_le (a b c : ℝ) :
    (lorenz63MvPoly a b c 0).totalDegree ≤ 1 := by
  rw [lorenz63MvPoly_zero]
  refine (totalDegree_C_mul_le a _).trans ?_
  refine (totalDegree_sub_le _ _).trans ?_
  rw [totalDegree_X_fin, totalDegree_X_fin, max_self]

/-- The second coordinate of `lorenz63MvPoly` has exact total degree `2`. -/
theorem totalDegree_lorenz63MvPoly_one (a b c : ℝ) :
    (lorenz63MvPoly a b c 1).totalDegree = 2 := by
  have hrew : lorenz63MvPoly a b c 1 =
      -(MvPolynomial.X 0 * MvPolynomial.X 2) +
        (MvPolynomial.C b * MvPolynomial.X 0 - MvPolynomial.X 1) := by
    rw [lorenz63MvPoly_one]
    ring
  rw [hrew]
  have hlead :
      (-(MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ)).totalDegree = 2 := by
    rw [totalDegree_neg_eq, totalDegree_X_mul_X]
  have hrem : (MvPolynomial.C b * MvPolynomial.X 0 - MvPolynomial.X 1 :
      MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    refine (totalDegree_sub_le _ _).trans ?_
    exact max_le ((totalDegree_C_mul_le b _).trans (totalDegree_X_fin 0).le)
      (totalDegree_X_fin 1).le
  rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by omega), hlead]

/-- The third coordinate of `lorenz63MvPoly` has exact total degree `2`. -/
theorem totalDegree_lorenz63MvPoly_two (a b c : ℝ) :
    (lorenz63MvPoly a b c 2).totalDegree = 2 := by
  have hrew : lorenz63MvPoly a b c 2 =
      MvPolynomial.X 0 * MvPolynomial.X 1 + (-(MvPolynomial.C c * MvPolynomial.X 2)) := by
    rw [lorenz63MvPoly_two]
    ring
  rw [hrew]
  have hlead : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).totalDegree = 2 :=
    totalDegree_X_mul_X 0 1
  have hrem :
      (-(MvPolynomial.C c * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 1 := by
    rw [totalDegree_neg_eq]
    exact (totalDegree_C_mul_le c _).trans (totalDegree_X_fin 2).le
  rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by omega), hlead]

/-- The maximum coordinate total degree of the Lorenz-63 polynomial vector field is `2`. -/
theorem sup_totalDegree_lorenz63MvPoly (a b c : ℝ) :
    Finset.univ.sup (fun i : Fin 3 ↦ (lorenz63MvPoly a b c i).totalDegree) = 2 := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i
    · exact (totalDegree_lorenz63MvPoly_zero_le a b c).trans (by decide)
    · exact (totalDegree_lorenz63MvPoly_one a b c).le
    · exact (totalDegree_lorenz63MvPoly_two a b c).le
  · have h := Finset.le_sup (f := fun i : Fin 3 ↦ (lorenz63MvPoly a b c i).totalDegree)
      (Finset.mem_univ (1 : Fin 3))
    rwa [totalDegree_lorenz63MvPoly_one] at h

/-- The Lorenz-63 vector field is smooth (`C^⊤`) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_lorenz63Field (a b c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (lorenz63Field a b c) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, lorenz63Field_apply_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, lorenz63Field_apply_one]
    fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, lorenz63Field_apply_two]
    fun_prop

/-- Rotational symmetry of the Lorenz-63 vector field under `(x, y, z) ↦ (-x, -y, z)`. -/
theorem lorenz63Field_rot_symm (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field a b c (WithLp.toLp 2 ![-u 0, -u 1, u 2]) =
      WithLp.toLp 2
        ![-(lorenz63Field a b c u 0), -(lorenz63Field a b c u 1), lorenz63Field a b c u 2] := by
  ext i
  fin_cases i <;> simp <;> ring

/-- The origin `0` is an equilibrium of the Lorenz-63 vector field for any `(a, b, c)`. -/
theorem lorenz63Field_origin (a b c : ℝ) : lorenz63Field a b c 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-! ### Thomas' Cyclically Symmetric Attractor -/

/-- Thomas' cyclically symmetric attractor vector field on `EuclideanSpace ℝ (Fin 3)`:
`(u₀, u₁, u₂) ↦ (sin u₁ - b u₀, sin u₂ - b u₁, sin u₀ - b u₂)`. -/
noncomputable def thomasField (b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (u 1) - b * u 0, Real.sin (u 2) - b * u 1, Real.sin (u 0) - b * u 2]

/-- Defining equation for `thomasField`. -/
theorem thomasField_def (b : ℝ) :
    thomasField b = fun u ↦
      WithLp.toLp 2
        ![Real.sin (u 1) - b * u 0, Real.sin (u 2) - b * u 1, Real.sin (u 0) - b * u 2] := by
  rfl

/-- Standard Thomas' cyclically symmetric attractor vector field with `b = 0.208`. -/
noncomputable def standardThomasField : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  thomasField (208 / 1000)

/-- Defining equation for `standardThomasField`. -/
theorem standardThomasField_def :
    standardThomasField = thomasField (208 / 1000) := by
  rfl

@[simp, grind =]
theorem standardThomasField_apply (u : EuclideanSpace ℝ (Fin 3)) :
    standardThomasField u = thomasField (208 / 1000) u := by
  rfl

/-- Equality between `standardThomasField` and `thomasField 0.208`. -/
theorem standardThomasField_eq_decimal : standardThomasField = thomasField 0.208 := by
  norm_num [standardThomasField_def]

@[simp, grind =]
theorem thomasField_apply_zero (b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    thomasField b u 0 = Real.sin (u 1) - b * u 0 := by
  rfl

@[simp, grind =]
theorem thomasField_apply_one (b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    thomasField b u 1 = Real.sin (u 2) - b * u 1 := by
  rfl

@[simp, grind =]
theorem thomasField_apply_two (b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    thomasField b u 2 = Real.sin (u 0) - b * u 2 := by
  rfl

/-- Thomas' cyclically symmetric attractor vector field is smooth (`C^⊤`). -/
theorem contDiff_thomasField (b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (thomasField b) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, thomasField_apply_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, thomasField_apply_one]
    fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, thomasField_apply_two]
    fun_prop

/-- Thomas' cyclically symmetric attractor vector field is non-polynomial: no tuple of multivariate
polynomials `P : Fin 3 → MvPolynomial (Fin 3) ℝ` represents `thomasField b` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_exists_mvPolynomial_thomasField (b : ℝ) :
    ¬ ∃ P : Fin 3 → MvPolynomial (Fin 3) ℝ,
      ∀ u : EuclideanSpace ℝ (Fin 3), ∀ i : Fin 3,
        MvPolynomial.eval u.ofLp (P i) = thomasField b u i := by
  rintro ⟨P, hP⟩
  let q : Polynomial ℝ :=
    MvPolynomial.aeval ![0, Polynomial.X, 0] (P 0)
  have hq_eval : ∀ t : ℝ, q.eval t = Real.sin t := by
    intro t
    have h1 := hP (WithLp.toLp 2 ![0, t, 0]) 0
    simp only [thomasField_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      sub_zero] at h1
    have haeval : q.eval t = MvPolynomial.eval ![0, t, 0] (P 0) := by
      simp only [q]
      induction P 0 using MvPolynomial.induction_on with
      | C r => simp
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | mul_X p₁ j hp₁ =>
        fin_cases j <;> simp [hp₁]
    rw [haeval]
    exact h1
  have hq_ne : q ≠ 0 := by
    intro h0
    have hpi := hq_eval (Real.pi / 2)
    rw [h0, Polynomial.eval_zero, Real.sin_pi_div_two] at hpi
    norm_num at hpi
  have hinf : Set.Infinite {t : ℝ | q.IsRoot t} := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k : ℝ) * Real.pi) ?_ ?_
    · intro m n hmn
      have hmn' := mul_right_cancel₀ Real.pi_ne_zero hmn
      exact_mod_cast hmn'
    · intro k
      simp [Polynomial.IsRoot.def, hq_eval, Real.sin_nat_mul_pi]
  exact hinf (Polynomial.finite_setOfPred_isRoot hq_ne)

/-- Cyclic permutation equivariance of `thomasField` under `(u₀, u₁, u₂) ↦ (u₁, u₂, u₀)`. -/
theorem thomasField_cyclic_equivariant (b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    thomasField b (WithLp.toLp 2 ![u 1, u 2, u 0]) =
      WithLp.toLp 2 ![thomasField b u 1, thomasField b u 2, thomasField b u 0] := by
  ext i
  fin_cases i <;> rfl

/-- Global `(1 + ‖b‖₊)`-Lipschitz continuity of Thomas' cyclically symmetric attractor vector field
on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_thomasField (b : ℝ) : LipschitzWith (1 + ‖b‖₊) (thomasField b) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  let s : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2
      ![Real.sin (u 1) - Real.sin (v 1), Real.sin (u 2) - Real.sin (v 2),
        Real.sin (u 0) - Real.sin (v 0)]
  have hdecomp : thomasField b u - thomasField b v = s + (-b) • (u - v) := by
    ext i
    fin_cases i <;> simp [s] <;> ring
  have hs : ‖s‖ ≤ ‖u - v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp only [s, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.sub_apply]
    have h0 : (Real.sin (u 0) - Real.sin (v 0)) ^ 2 ≤ (u 0 - v 0) ^ 2 :=
      sq_le_sq.2 (Real.abs_sin_sub_sin_le _ _)
    have h1 : (Real.sin (u 1) - Real.sin (v 1)) ^ 2 ≤ (u 1 - v 1) ^ 2 :=
      sq_le_sq.2 (Real.abs_sin_sub_sin_le _ _)
    have h2 : (Real.sin (u 2) - Real.sin (v 2)) ^ 2 ≤ (u 2 - v 2) ^ 2 :=
      sq_le_sq.2 (Real.abs_sin_sub_sin_le _ _)
    linarith
  calc
    dist (thomasField b u) (thomasField b v)
        = ‖thomasField b u - thomasField b v‖ := dist_eq_norm _ _
    _ = ‖s + (-b) • (u - v)‖ := by rw [hdecomp]
    _ ≤ ‖s‖ + ‖(-b) • (u - v)‖ := norm_add_le _ _
    _ = ‖s‖ + ‖b‖ * ‖u - v‖ := by rw [norm_smul, norm_neg]
    _ ≤ ‖u - v‖ + ‖b‖ * ‖u - v‖ := by gcongr
    _ = ↑(1 + ‖b‖₊) * dist u v := by
      rw [NNReal.coe_add, NNReal.coe_one, coe_nnNorm, dist_eq_norm]
      ring

/-- Global flow of Thomas' cyclically symmetric attractor on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def thomasFlow (b : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (thomasField b) (lipschitzWith_thomasField b)

/-- Defining equation for `thomasFlow`. -/
theorem thomasFlow_def (b : ℝ) :
    thomasFlow b = TauCeti.flowOfLipschitz (thomasField b) (lipschitzWith_thomasField b) := by
  rfl

@[simp]
theorem thomasFlow_apply (b : ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    thomasFlow b t u =
      TauCeti.flowOfLipschitz (thomasField b) (lipschitzWith_thomasField b) t u := by
  rfl

/-- Every orbit of `thomasFlow b` is a global solution of Thomas' cyclically symmetric ODE. -/
theorem hasDerivAt_thomasFlow (b : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ thomasFlow b s u₀) (thomasField b (thomasFlow b t u₀)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_thomasField b) u₀ t

/-- Every global solution of Thomas' cyclically symmetric ODE coincides with the `thomasFlow b`
orbit through its initial condition `γ 0`. -/
theorem eq_thomasFlow (b : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ (thomasField b (γ t)) t) (t : ℝ) :
    γ t = thomasFlow b t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_thomasField b) hγ t

/-! ### Lorenz-96 System -/

/-- Lorenz-96 vector field in dimension `m + 1` with forcing parameter `F : ℝ` and cyclic
`Fin (m + 1)` indexing: `(f u)_i = (u_{i+1} - u_{i-2}) u_{i-1} - u_i + F`. -/
def lorenz96Field (m : ℕ) (F : ℝ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i ↦ (u (i + 1) - u (i - 2)) * u (i - 1) - u i + F

/-- Defining equation for `lorenz96Field`. -/
theorem lorenz96Field_def (m : ℕ) (F : ℝ) :
    lorenz96Field m F = fun u ↦
      WithLp.toLp 2 fun i ↦ (u (i + 1) - u (i - 2)) * u (i - 1) - u i + F := by
  rfl

@[simp, grind =]
theorem lorenz96Field_apply (m : ℕ) (F : ℝ) (u : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin (m + 1)) :
    lorenz96Field m F u i = (u (i + 1) - u (i - 2)) * u (i - 1) - u i + F := by
  rfl

/-- Standard Lorenz-96 vector field in dimension `m + 1` with forcing `F = 8`. -/
def standardLorenz96Field (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
  lorenz96Field m 8

/-- Defining equation for `standardLorenz96Field`. -/
theorem standardLorenz96Field_def (m : ℕ) :
    standardLorenz96Field m = lorenz96Field m 8 := by
  rfl

@[simp, grind =]
theorem standardLorenz96Field_apply (m : ℕ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    standardLorenz96Field m u = lorenz96Field m 8 u := by
  rfl

/-- Coordinate multivariate polynomials of the `(m + 1)`-dimensional Lorenz-96 vector field in
`MvPolynomial (Fin (m + 1)) ℝ`. -/
noncomputable def lorenz96MvPoly (m : ℕ) (F : ℝ) (i : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  (MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2)) * MvPolynomial.X (i - 1) -
    MvPolynomial.X i + MvPolynomial.C F

/-- Defining equation for `lorenz96MvPoly`. -/
theorem lorenz96MvPoly_def (m : ℕ) (F : ℝ) (i : Fin (m + 1)) :
    lorenz96MvPoly m F i =
      (MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2)) * MvPolynomial.X (i - 1) -
        MvPolynomial.X i + MvPolynomial.C F := by
  rfl

/-- Evaluating `lorenz96MvPoly m F i` at `u` recovers `lorenz96Field m F u i`. -/
@[simp]
theorem eval_lorenz96MvPoly (m : ℕ) (F : ℝ) (u : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin (m + 1)) :
    MvPolynomial.eval u.ofLp (lorenz96MvPoly m F i) = lorenz96Field m F u i := by
  simp [lorenz96MvPoly_def]

/-- For dimension `m + 1 ≥ 4` (`3 ≤ m`, covering all $d \in \{5, 6, 7, 8, 9\}$ and $d \ge 5$),
every coordinate of `lorenz96MvPoly m F` has exact total degree `2`. -/
theorem totalDegree_lorenz96MvPoly {m : ℕ} (hm : 3 ≤ m) (F : ℝ) (i : Fin (m + 1)) :
    (lorenz96MvPoly m F i).totalDegree = 2 := by
  have hne : i + 1 ≠ i - 2 := by
    intro heq
    have h3 : ((1 : Fin (m + 1)) + 2) = 0 := by
      have hadd : i + (1 + 2) = i + 0 := by
        calc
          i + (1 + 2) = (i + 1) + 2 := (add_assoc i 1 2).symm
          _ = (i - 2) + 2 := by rw [heq]
          _ = i + 0 := by rw [sub_add_cancel, add_zero]
      exact add_left_cancel hadd
    have hval := congrArg Fin.val h3
    simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < m + 1),
      Nat.mod_eq_of_lt (by omega : 2 < m + 1),
      Nat.mod_eq_of_lt (by omega : 3 < m + 1)] at hval
  have hsub_ne : (MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2) :
      MvPolynomial (Fin (m + 1)) ℝ) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single (i + 1) (1 : ℝ))) h0
    simp [Pi.single_eq_of_ne hne.symm] at hev
  have hsub_deg : (MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2) :
      MvPolynomial (Fin (m + 1)) ℝ).totalDegree = 1 := by
    apply le_antisymm
    · refine (totalDegree_sub_le _ _).trans ?_
      rw [totalDegree_X_fin, totalDegree_X_fin, max_self]
    · by_contra hlt
      have hdeg0 : (MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2) :
          MvPolynomial (Fin (m + 1)) ℝ).totalDegree = 0 := by omega
      have hC : MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2) =
          MvPolynomial.C ((MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2) :
            MvPolynomial (Fin (m + 1)) ℝ).coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : (MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2) :
          MvPolynomial (Fin (m + 1)) ℝ).coeff 0 = 0 := by simp
      rw [hc0, map_zero] at hC
      exact hsub_ne hC
  have hquad_deg : ((MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2)) * MvPolynomial.X (i - 1) :
      MvPolynomial (Fin (m + 1)) ℝ).totalDegree = 2 := by
    have hX_ne : (MvPolynomial.X (i - 1) : MvPolynomial (Fin (m + 1)) ℝ) ≠ 0 :=
      MvPolynomial.X_ne_zero (i - 1)
    rw [MvPolynomial.totalDegree_mul_of_isDomain hsub_ne hX_ne, hsub_deg, totalDegree_X_fin]
  have hlin_deg : (-MvPolynomial.X i + MvPolynomial.C F :
      MvPolynomial (Fin (m + 1)) ℝ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [totalDegree_neg_eq, totalDegree_X_fin, MvPolynomial.totalDegree_C]
    decide
  have hrew : lorenz96MvPoly m F i =
      (MvPolynomial.X (i + 1) - MvPolynomial.X (i - 2)) * MvPolynomial.X (i - 1) +
        (-MvPolynomial.X i + MvPolynomial.C F) := by
    rw [lorenz96MvPoly_def]
    ring
  rw [hrew, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by omega), hquad_deg]

/-- Explicit boundary coordinate formula for `lorenz96Field m F u` at index `0` when `3 ≤ m`
(dimension `m + 1 ≥ 4`). -/
theorem lorenz96Field_apply_zero {m : ℕ} (hm : 3 ≤ m) (F : ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    lorenz96Field m F u 0 =
      (u 1 - u ⟨m - 1, by omega⟩) * u ⟨m, Nat.lt_succ_self m⟩ - u 0 + F := by
  have h1 : (0 : Fin (m + 1)) + 1 = 1 := Fin.ext (by simp)
  have hm1 : (0 : Fin (m + 1)) - 1 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp)
  have hm2 : (0 : Fin (m + 1)) - 2 = ⟨m - 1, by omega⟩ := by
    rw [sub_eq_iff_eq_add]
    ext
    simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 2 < m + 1),
      show m - 1 + 2 = m + 1 by omega]
  rw [lorenz96Field_apply, h1, hm1, hm2]

/-- Explicit boundary coordinate formula for `lorenz96Field m F u` at index `Fin.last m` when
`3 ≤ m` (dimension `m + 1 ≥ 4`). -/
theorem lorenz96Field_apply_last {m : ℕ} (hm : 3 ≤ m) (F : ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    lorenz96Field m F u (Fin.last m) =
      (u 0 - u ⟨m - 2, by omega⟩) * u ⟨m - 1, by omega⟩ - u (Fin.last m) + F := by
  have h1 : Fin.last m + 1 = 0 := Fin.ext (by simp)
  have hm1 : Fin.last m - 1 = ⟨m - 1, by omega⟩ := by
    rw [sub_eq_iff_eq_add]
    ext
    simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < m + 1),
      show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega : m < m + 1)]
  have hm2 : Fin.last m - 2 = ⟨m - 2, by omega⟩ := by
    rw [sub_eq_iff_eq_add]
    ext
    simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 2 < m + 1),
      show m - 2 + 2 = m by omega, Nat.mod_eq_of_lt (by omega : m < m + 1)]
  rw [lorenz96Field_apply, h1, hm1, hm2]

/-- The Lorenz-96 vector field is smooth (`C^⊤`) on `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem contDiff_lorenz96Field (m : ℕ) (F : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (lorenz96Field m F) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  simp only [lorenz96Field_apply]
  fun_prop

/-- Cyclic shift equivariance of `lorenz96Field` under `(u_i) ↦ (u_{i+1})`. -/
theorem lorenz96Field_shift_equivariant (m : ℕ) (F : ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    lorenz96Field m F (WithLp.toLp 2 fun i ↦ u (i + 1)) =
      WithLp.toLp 2 fun i ↦ lorenz96Field m F u (i + 1) := by
  ext i
  simp only [lorenz96Field_apply]
  rw [sub_add_eq_add_sub i 2 1, sub_add_eq_add_sub i 1 1]

/-- Quadratic energy identity for the Lorenz-96 vector field: the nonlinear advection term cancels
cyclically, leaving `⟪u, lorenz96Field m F u⟫_ℝ = -‖u‖ ^ 2 + F * ∑ i, u i`. -/
theorem inner_lorenz96Field (m : ℕ) (F : ℝ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪u, lorenz96Field m F u⟫_ℝ = -‖u‖ ^ 2 + F * ∑ i : Fin (m + 1), u i := by
  have hshift :
      (∑ i : Fin (m + 1), u (i - 1) * u i * u (i + 1)) =
        ∑ i : Fin (m + 1), u (i - 2) * u (i - 1) * u i := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1)))
      (fun i ↦ u (i - 2) * u (i - 1) * u i))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.coe_addRight]
    have h2 : (i + 1 - 2 : Fin (m + 1)) = i - 1 := by
      have h11 : (2 : Fin (m + 1)) = 1 + 1 := Fin.ext (by simp [Fin.add_def])
      rw [h11, sub_add_eq_sub_sub, add_sub_cancel_right]
    rw [h2, add_sub_cancel_right]
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [lorenz96Field_apply, RCLike.inner_apply, conj_trivial]
  have hterm : ∀ i : Fin (m + 1),
      ((u (i + 1) - u (i - 2)) * u (i - 1) - u i + F) * u i =
        (u (i - 1) * u i * u (i + 1) - u (i - 2) * u (i - 1) * u i) +
          (-(u i ^ 2) + F * u i) :=
    fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, sub_self, zero_add,
    Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Energy dissipation identity for the unforced (`F = 0`) Lorenz-96 vector field:
`⟪u, lorenz96Field m 0 u⟫_ℝ = -‖u‖ ^ 2`. -/
theorem inner_lorenz96Field_unforced (m : ℕ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪u, lorenz96Field m 0 u⟫_ℝ = -‖u‖ ^ 2 := by
  rw [inner_lorenz96Field]
  simp

/-- The uniform state `u_i = F` is an equilibrium of `lorenz96Field m F`. -/
theorem lorenz96Field_const (m : ℕ) (F : ℝ) :
    lorenz96Field m F (WithLp.toLp 2 fun _ ↦ F) = 0 := by
  ext i
  simp

/-- Pointwise bridge between `lorenz96Field m F` on `EuclideanSpace ℝ (Fin (m + 1))` and
`Dynamics.lorenz96Vec F` on `ZMod (m + 1) → ℝ` via the canonical ring isomorphism
`ZMod.finEquiv (m + 1) : Fin (m + 1) ≃+* ZMod (m + 1)`. -/
theorem lorenz96Field_apply_eq_lorenz96Vec (m : ℕ) (F : ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    lorenz96Field m F u i =
      Dynamics.lorenz96Vec F (fun k : ZMod (m + 1) ↦ u ((ZMod.finEquiv (m + 1)).symm k))
        (ZMod.finEquiv (m + 1) i) := by
  let e : Fin (m + 1) ≃+* ZMod (m + 1) := ZMod.finEquiv (m + 1)
  have h0 : e.symm (e i) = i := e.symm_apply_apply i
  have h1 : e.symm (e i + 1) = i + 1 := by
    rw [map_add, map_one, h0]
  have hm1 : e.symm (e i - 1) = i - 1 := by
    rw [map_sub, map_one, h0]
  have h2_z : (2 : ZMod (m + 1)) = 1 + 1 := one_add_one_eq_two.symm
  have h2_f : (2 : Fin (m + 1)) = 1 + 1 := Fin.ext (by simp [Fin.add_def])
  have hm2 : e.symm (e i - 2) = i - 2 := by
    rw [h2_z, h2_f, map_sub, map_add, map_one, h0]
  simp only [lorenz96Field_apply, Dynamics.lorenz96Vec_def, Dynamics.lorenz96Advection_def]
  change (u (i + 1) - u (i - 2)) * u (i - 1) - u i + F =
    (u (e.symm (e i + 1)) - u (e.symm (e i - 2))) * u (e.symm (e i - 1)) - u (e.symm (e i)) + F
  rw [h1, hm2, hm1, h0]

/-- Quadratic energy bridge between `Dynamics.lorenz96Energy` on `ZMod (m + 1) → ℝ` and
`‖u‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin (m + 1))` via `ZMod.finEquiv (m + 1)`. -/
theorem lorenz96Energy_eq_half_norm_sq (m : ℕ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    Dynamics.lorenz96Energy (fun k : ZMod (m + 1) ↦ u ((ZMod.finEquiv (m + 1)).symm k)) =
      ‖u‖ ^ 2 / 2 := by
  rw [Dynamics.lorenz96Energy_def, EuclideanSpace.real_norm_sq_eq]
  have hsum :
      (∑ k : ZMod (m + 1), u ((ZMod.finEquiv (m + 1)).symm k) ^ 2) =
        ∑ i : Fin (m + 1), u i ^ 2 :=
    Equiv.sum_comp (ZMod.finEquiv (m + 1)).symm.toEquiv (fun i ↦ u i ^ 2)
  rw [hsum]
  ring

/-- Energy-rate bridge between `⟪u, lorenz96Field m F u⟫_ℝ` on `EuclideanSpace ℝ (Fin (m + 1))`
and `Dynamics.lorenz96EnergyRate F` on `ZMod (m + 1) → ℝ` via `ZMod.finEquiv (m + 1)`. -/
theorem inner_lorenz96Field_eq_lorenz96EnergyRate (m : ℕ) (F : ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪u, lorenz96Field m F u⟫_ℝ =
      Dynamics.lorenz96EnergyRate F
        (fun k : ZMod (m + 1) ↦ u ((ZMod.finEquiv (m + 1)).symm k)) := by
  rw [PiLp.inner_apply, Dynamics.lorenz96EnergyRate_def]
  refine Fintype.sum_equiv (ZMod.finEquiv (m + 1)).toEquiv _ _ fun i ↦ ?_
  have hi : (ZMod.finEquiv (m + 1)).symm ((ZMod.finEquiv (m + 1)).toEquiv i) = i :=
    (ZMod.finEquiv (m + 1)).symm_apply_apply i
  simp only [RCLike.inner_apply, conj_trivial, hi]
  rw [lorenz96Field_apply_eq_lorenz96Vec, mul_comm]
  rfl

/-- Strict radial energy dissipation outside the trapping ball of radius
`|F| * Real.sqrt (m + 1)`: whenever `|F| * Real.sqrt (m + 1) < ‖u‖`, the Lorenz-96 vector field
points strictly inward (`⟪u, lorenz96Field m F u⟫_ℝ < 0`). -/
theorem inner_lorenz96Field_lt_zero_of_norm_gt (m : ℕ) (F : ℝ)
    {u : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : |F| * Real.sqrt ((m + 1 : ℕ) : ℝ) < ‖u‖) :
    ⟪u, lorenz96Field m F u⟫_ℝ < 0 := by
  have hu_pos : 0 < ‖u‖ :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg F) (Real.sqrt_nonneg _)) hu
  have hsqrt_u : Real.sqrt (∑ i : Fin (m + 1), u i ^ 2) = ‖u‖ := by
    rw [← EuclideanSpace.real_norm_sq_eq u, Real.sqrt_sq (norm_nonneg u)]
  have hones : (∑ _i : Fin (m + 1), (1 : ℝ) ^ 2) = ((m + 1 : ℕ) : ℝ) := by
    simp
  have hcs_pos : ∑ i : Fin (m + 1), u i ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖u‖ := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : Fin (m + 1) ↦ (1 : ℝ)) (fun i ↦ u i)
    simpa only [one_mul, hones, hsqrt_u] using hcs
  have hcs_neg : -(∑ i : Fin (m + 1), u i) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖u‖ := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : Fin (m + 1) ↦ (-1 : ℝ)) (fun i ↦ u i)
    have hneg_ones : (∑ _i : Fin (m + 1), (-1 : ℝ) ^ 2) = ((m + 1 : ℕ) : ℝ) := by
      simp
    have hsum_neg : (∑ i : Fin (m + 1), (-1 : ℝ) * u i) = -(∑ i : Fin (m + 1), u i) := by
      simp [Finset.sum_neg_distrib]
    simpa only [hsum_neg, hneg_ones, hsqrt_u] using hcs
  have habs_sum : |∑ i : Fin (m + 1), u i| ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖u‖ :=
    abs_le.mpr ⟨by linarith, hcs_pos⟩
  have hF : F * ∑ i : Fin (m + 1), u i ≤ |F| * Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖u‖ := by
    calc
      F * ∑ i : Fin (m + 1), u i ≤ |F * ∑ i : Fin (m + 1), u i| := le_abs_self _
      _ = |F| * |∑ i : Fin (m + 1), u i| := abs_mul _ _
      _ ≤ |F| * (Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖u‖) :=
        mul_le_mul_of_nonneg_left habs_sum (abs_nonneg F)
      _ = |F| * Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖u‖ := (mul_assoc _ _ _).symm
  have hlt : |F| * Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖u‖ < ‖u‖ ^ 2 := by
    calc
      |F| * Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖u‖ < ‖u‖ * ‖u‖ :=
        mul_lt_mul_of_pos_right hu hu_pos
      _ = ‖u‖ ^ 2 := (sq ‖u‖).symm
  rw [inner_lorenz96Field]
  linarith

end Papers.arxiv_2507_09652

end
