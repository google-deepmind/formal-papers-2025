module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Critical
   ageing correlators from Schrödinger-invariance", arXiv:2505.22301 (v2),
   https://arxiv.org/abs/2505.22301, DOI: https://doi.org/10.1088/1751-8121/ae2075. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# 1D Schrödinger Lie Algebra Generators and Commutator Relations

Formalizes the 1D Schrödinger Lie algebra $\mathfrak{sch}(1)$ generators
$\langle X_{\pm 1,0}, Y_{\pm 1/2}, M_0 \rangle$ and their commutator relations from Section 2.2
(lines 400–406) of Malte Henkel and Stoimen Stoimenov, *Critical ageing correlators from
Schrödinger-invariance* (`arXiv:2505.22301v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_22301.schrodingerX`, `schrodingerY`, `schrodingerM0`, `opBracket`:
  infinitesimal generators $X_n$ ($n \in \{-1, 0, 1\}$), $Y_{\pm 1/2}$, $M_0 = -M$, and
  differential-operator bracket $[A, B]$.
* `opBracket_schrodingerXZero_schrodingerXNegOne`, `opBracket_schrodingerXZero_schrodingerXOne`,
  `opBracket_schrodingerXOne_schrodingerXNegOne`, `opBracket_schrodingerX*_schrodingerY_*`,
  `opBracket_schrodingerY_true_schrodingerY_false`, `opBracket_schrodingerM0_*`: full Lie bracket
  closure of $\mathfrak{sch}(1)$ on $C^2$ functions on $(0, \infty) \times \mathbb{R}$.
* `Papers.arxiv_2505_22301.schrodingerYLiteral`,
  `Papers.arxiv_2505_22301.erratum_Ym_missing_r_counterexample`: Case-1 counterexample for the
  missing spatial factor $r$ in $Y_m$ at line 403 of `stoimenov15-correlateur-arxiv.tex`.

## Source correspondence

* `stoimenov15-correlateur-arxiv.tex` Section 2.2 (lines 400–406):
  generators $X_n, Y_m, M_0$ and $\mathfrak{sch}(1)$ commutation relations.

## Formalization Notes

* Line 403 prints $Y_m = -t^{m+1/2}\partial_r - (m+1/2) \mathcal{M} t^{m-1/2}$, omitting the
  spatial coordinate $r$; without $r$, $[Y_{1/2}^{\mathrm{lit}}, Y_{-1/2}^{\mathrm{lit}}] = 0$
  instead of $M_0 = -\mathcal{M}$ (`erratum_Ym_missing_r_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22301

/-! ### 1D Schrödinger Lie algebra generators -/

/-- Infinitesimal time/conformal generator `X_n` of the 1D Schrödinger algebra `sch(1)`
acting on `f : ℝ → ℝ → ℝ` at `(t, r)`. Intended for `n ∈ {-1, 0, 1}`. -/
def schrodingerX (n : ℤ) (M δ : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(t ^ (n + 1)) * deriv (fun τ ↦ f τ r) t
    - (((n : ℝ) + 1) / 2) * t ^ n * r * deriv (fun x ↦ f t x) r
    - ((n : ℝ) + 1) * δ * t ^ n * f t r
    - ((n : ℝ) * ((n : ℝ) + 1) / 4) * M * t ^ (n - 1) * r ^ 2 * f t r

theorem schrodingerX_def (n : ℤ) (M δ : ℝ) (f : ℝ → ℝ → ℝ) :
    schrodingerX n M δ f = fun t r ↦
      -(t ^ (n + 1)) * deriv (fun τ ↦ f τ r) t
        - (((n : ℝ) + 1) / 2) * t ^ n * r * deriv (fun x ↦ f t x) r
        - ((n : ℝ) + 1) * δ * t ^ n * f t r
        - ((n : ℝ) * ((n : ℝ) + 1) / 4) * M * t ^ (n - 1) * r ^ 2 * f t r := by
  funext t r; rfl

@[simp]
theorem schrodingerX_neg_one (M δ : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    schrodingerX (-1) M δ f t r = -deriv (fun τ ↦ f τ r) t := by
  simp [schrodingerX]

@[simp]
theorem schrodingerX_zero (M δ : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    schrodingerX 0 M δ f t r =
      -t * deriv (fun τ ↦ f τ r) t - (1 / 2) * r * deriv (fun x ↦ f t x) r - δ * f t r := by
  simp [schrodingerX]

@[simp]
theorem schrodingerX_one (M δ : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    schrodingerX 1 M δ f t r =
      -t ^ 2 * deriv (fun τ ↦ f τ r) t - t * r * deriv (fun x ↦ f t x) r
        - 2 * δ * t * f t r - (1 / 2) * M * r ^ 2 * f t r := by
  simp [schrodingerX]; ring

/-- Infinitesimal Galilean / spatial translation generator `Y_m` of `sch(1)` (`m_half = false`
for `m = -1/2`, `m_half = true` for `m = +1/2`), with the corrected spatial factor `r` in
`Y_{1/2} = -t ∂_r - M r` (missing in literal source line 403). -/
def schrodingerY (m_half : Bool) (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  if m_half then -t * deriv (fun x ↦ f t x) r - M * r * f t r
  else -deriv (fun x ↦ f t x) r

theorem schrodingerY_def (m_half : Bool) (M : ℝ) (f : ℝ → ℝ → ℝ) :
    schrodingerY m_half M f = fun t r ↦
      if m_half then -t * deriv (fun x ↦ f t x) r - M * r * f t r
      else -deriv (fun x ↦ f t x) r := by
  funext t r; rfl

@[simp]
theorem schrodingerY_false (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    schrodingerY false M f t r = -deriv (fun x ↦ f t x) r := by
  simp [schrodingerY]

@[simp]
theorem schrodingerY_true (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    schrodingerY true M f t r = -t * deriv (fun x ↦ f t x) r - M * r * f t r := by
  simp [schrodingerY]

/-- Literal source TeX expression for `Y_m` at line 403, omitting the spatial coordinate `r`
in the `M`-term (`-t^{m+1/2} ∂_r - (m + 1/2) M t^{m-1/2}`). -/
def schrodingerYLiteral (m_half : Bool) (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  if m_half then -t * deriv (fun x ↦ f t x) r - M * f t r
  else -deriv (fun x ↦ f t x) r

theorem schrodingerYLiteral_def (m_half : Bool) (M : ℝ) (f : ℝ → ℝ → ℝ) :
    schrodingerYLiteral m_half M f = fun t r ↦
      if m_half then -t * deriv (fun x ↦ f t x) r - M * f t r
      else -deriv (fun x ↦ f t x) r := by
  funext t r; rfl

@[simp]
theorem schrodingerYLiteral_false (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    schrodingerYLiteral false M f t r = -deriv (fun x ↦ f t x) r := by
  simp [schrodingerYLiteral]

@[simp]
theorem schrodingerYLiteral_true (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    schrodingerYLiteral true M f t r = -t * deriv (fun x ↦ f t x) r - M * f t r := by
  simp [schrodingerYLiteral]

/-- Central mass generator `M_0 = -M` of the 1D Schrödinger algebra. -/
def schrodingerM0 (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  -M * f t r

theorem schrodingerM0_def (M : ℝ) (f : ℝ → ℝ → ℝ) :
    schrodingerM0 M f = fun t r ↦ -M * f t r := by
  funext t r; rfl

@[simp]
theorem schrodingerM0_apply (M : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    schrodingerM0 M f t r = -M * f t r := by
  rfl

/-- Commutator `[A, B] f = A(B f) - B(A f)` of differential operators on `ℝ → ℝ → ℝ`. -/
def opBracket (A B : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  A (B f) t r - B (A f) t r

theorem opBracket_def (A B : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    opBracket A B f = fun t r ↦ A (B f) t r - B (A f) t r := by
  funext t r; rfl

@[simp]
theorem opBracket_apply (A B : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    opBracket A B f t r = A (B f) t r - B (A f) t r := by
  rfl

/-! ### Private partial-derivative helpers on `Ioi 0 ×ˢ univ` -/

private lemma isOpen_posTime : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  isOpen_Ioi.prod isOpen_univ

private lemma contDiffAt_of_contDiffOn {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ContDiffAt ℝ n (Function.uncurry f) (t, r) :=
  hf.contDiffAt (isOpen_posTime.mem_nhds ⟨ht, trivial⟩)

private lemma differentiableAt_uncurry_of_contDiffOn {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    DifferentiableAt ℝ (Function.uncurry f) (t, r) :=
  (contDiffAt_of_contDiffOn hf ht r).differentiableAt (by positivity)

private lemma hasDerivAt_t {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun τ ↦ f τ r) (deriv (fun τ ↦ f τ r) t) t :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry
    (differentiableAt_uncurry_of_contDiffOn hf ht r)).differentiableAt.hasDerivAt

private lemma hasDerivAt_r {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun x ↦ f t x) (deriv (fun x ↦ f t x) r) r :=
  (TauCeti.hasDerivAt_timeSlice_uncurry
    (differentiableAt_uncurry_of_contDiffOn hf ht r)).differentiableAt.hasDerivAt

private lemma contDiffOn_dt {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ)) :
    ContDiffOn ℝ m (Function.uncurry fun t r ↦ deriv (fun τ ↦ f τ r) t)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
  have hfd : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    ((hf.fderiv_of_isOpen isOpen_posTime (by rw [hcast])).clm_apply contDiffOn_const)
  refine hfd.congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.contDiffAt (isOpen_posTime.mem_nhds hp)).differentiableAt (by positivity)
  exact (TauCeti.hasDerivAt_parameterCurve_uncurry hdiff).deriv

private lemma contDiffOn_dr {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ)) :
    ContDiffOn ℝ m (Function.uncurry fun t r ↦ deriv (fun x ↦ f t x) r)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
  have hfd : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    ((hf.fderiv_of_isOpen isOpen_posTime (by rw [hcast])).clm_apply contDiffOn_const)
  refine hfd.congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.contDiffAt (isOpen_posTime.mem_nhds hp)).differentiableAt (by positivity)
  exact (TauCeti.hasDerivAt_timeSlice_uncurry hdiff).deriv

private lemma deriv_tr_eq_rt {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t =
      deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r := by
  have hca : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry f) (t, r) := by
    simpa using contDiffAt_of_contDiffOn hf ht r
  simpa [Function.uncurry] using deriv_deriv_comm hca

private lemma deriv_t_xNegOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun τ ↦ schrodingerX (-1) M δ f τ r) t =
      -deriv (fun τ ↦ deriv (fun s ↦ f s r) τ) t := by
  have hd := (hasDerivAt_t (m := 0) (contDiffOn_dt (m := 1) hf) ht r).neg
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
    simp [schrodingerX_neg_one])).deriv

private lemma deriv_r_xNegOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun x ↦ schrodingerX (-1) M δ f t x) r =
      -deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r := by
  have hd := (hasDerivAt_r (m := 0) (contDiffOn_dt (m := 1) hf) ht r).neg
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [schrodingerX_neg_one])).deriv

private lemma deriv_t_xZero {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun τ ↦ schrodingerX 0 M δ f τ r) t =
      -deriv (fun τ ↦ f τ r) t - t * deriv (fun τ ↦ deriv (fun s ↦ f s r) τ) t
        - (1 / 2) * r * deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t
        - δ * deriv (fun τ ↦ f τ r) t := by
  have h1 := (hasDerivAt_id t).neg.mul (hasDerivAt_t (m := 0) (contDiffOn_dt (m := 1) hf) ht r)
  have h2 := (hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) hf) ht r).const_mul ((1 / 2 : ℝ) * r)
  have h3 := (hasDerivAt_t (m := 1) hf ht r).const_mul δ
  have hall : HasDerivAt (fun τ ↦ schrodingerX 0 M δ f τ r) _ t :=
    ((h1.sub h2).sub h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [schrodingerX_zero])
  rw [hall.deriv]; simp only [Pi.neg_apply, id_eq]; ring

private lemma deriv_r_xZero {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun x ↦ schrodingerX 0 M δ f t x) r =
      -t * deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r
        - (1 / 2) * deriv (fun x ↦ f t x) r - (1 / 2) * r * deriv (deriv (f t)) r
        - δ * deriv (fun x ↦ f t x) r := by
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dt (m := 1) hf) ht r).const_mul (-t)
  have h2 := ((hasDerivAt_id r).const_mul (1 / 2 : ℝ)).mul
    (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r)
  have h3 := (hasDerivAt_r (m := 1) hf ht r).const_mul δ
  have hall : HasDerivAt (fun x ↦ schrodingerX 0 M δ f t x) _ r :=
    ((h1.sub h2).sub h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerX_zero])
  rw [hall.deriv]; simp only [id_eq]; ring

private lemma deriv_t_xOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun τ ↦ schrodingerX 1 M δ f τ r) t =
      -2 * t * deriv (fun τ ↦ f τ r) t - t ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ f s r) τ) t
        - r * deriv (fun x ↦ f t x) r - t * r * deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t
        - 2 * δ * f t r - 2 * δ * t * deriv (fun τ ↦ f τ r) t
        - (1 / 2) * M * r ^ 2 * deriv (fun τ ↦ f τ r) t := by
  have h1 := (hasDerivAt_pow 2 t).neg.mul (hasDerivAt_t (m := 0) (contDiffOn_dt (m := 1) hf) ht r)
  have h2 := ((hasDerivAt_id t).mul_const r).mul
    (hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) hf) ht r)
  have h3 := ((hasDerivAt_id t).const_mul (2 * δ)).mul (hasDerivAt_t (m := 1) hf ht r)
  have h4 := (hasDerivAt_t (m := 1) hf ht r).const_mul ((1 / 2 : ℝ) * M * r ^ 2)
  have hall : HasDerivAt (fun τ ↦ schrodingerX 1 M δ f τ r) _ t :=
    (((h1.sub h2).sub h3).sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [schrodingerX_one])
  rw [hall.deriv]; simp only [Pi.neg_apply, id_eq, Nat.cast_ofNat]; ring

private lemma deriv_r_xOne {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M δ : ℝ) :
    deriv (fun x ↦ schrodingerX 1 M δ f t x) r =
      -t ^ 2 * deriv (fun x ↦ deriv (fun τ ↦ f τ x) t) r
        - t * deriv (fun x ↦ f t x) r - t * r * deriv (deriv (f t)) r
        - 2 * δ * t * deriv (fun x ↦ f t x) r
        - M * r * f t r - (1 / 2) * M * r ^ 2 * deriv (fun x ↦ f t x) r := by
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dt (m := 1) hf) ht r).const_mul (-(t ^ 2))
  have h2 := ((hasDerivAt_id r).const_mul t).mul
    (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r)
  have h3 := (hasDerivAt_r (m := 1) hf ht r).const_mul (2 * δ * t)
  have h4 := ((hasDerivAt_pow 2 r).const_mul ((1 / 2 : ℝ) * M)).mul
    (hasDerivAt_r (m := 1) hf ht r)
  have hall : HasDerivAt (fun x ↦ schrodingerX 1 M δ f t x) _ r :=
    (((h1.sub h2).sub h3).sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerX_one])
  rw [hall.deriv]; simp only [id_eq, Nat.cast_ofNat]; ring

private lemma deriv_t_yFalse {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun τ ↦ schrodingerY false M f τ r) t =
      -deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t := by
  have hd := (hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) hf) ht r).neg
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
    simp [schrodingerY_false])).deriv

private lemma deriv_r_yFalse {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun x ↦ schrodingerY false M f t x) r = -deriv (deriv (f t)) r := by
  have hd := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r).neg
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [schrodingerY_false])).deriv

private lemma deriv_t_yTrue {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun τ ↦ schrodingerY true M f τ r) t =
      -deriv (fun x ↦ f t x) r - t * deriv (fun τ ↦ deriv (fun x ↦ f τ x) r) t
        - M * r * deriv (fun τ ↦ f τ r) t := by
  have h1 := (hasDerivAt_id t).neg.mul (hasDerivAt_t (m := 0) (contDiffOn_dr (m := 1) hf) ht r)
  have h2 := (hasDerivAt_t (m := 1) hf ht r).const_mul (M * r)
  have hall : HasDerivAt (fun τ ↦ schrodingerY true M f τ r) _ t :=
    (h1.sub h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [schrodingerY_true])
  rw [hall.deriv]; simp only [Pi.neg_apply, id_eq]; ring

private lemma deriv_r_yTrue {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (M : ℝ) :
    deriv (fun x ↦ schrodingerY true M f t x) r =
      -t * deriv (deriv (f t)) r - M * f t r - M * r * deriv (fun x ↦ f t x) r := by
  have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r).const_mul (-t)
  have h2 := ((hasDerivAt_id r).const_mul M).mul (hasDerivAt_r (m := 1) hf ht r)
  have hall : HasDerivAt (fun x ↦ schrodingerY true M f t x) _ r :=
    (h1.sub h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerY_true])
  rw [hall.deriv]; simp only [id_eq]; ring

/-! ### Lie bracket identities for the 1D Schrödinger algebra `sch(1)` -/

/-- Lie bracket `[X_0, X_{-1}] = X_{-1}` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXZero_schrodingerXNegOne (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX 0 M δ) (schrodingerX (-1) M δ) f t r =
      schrodingerX (-1) M δ f t r := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_zero]
  conv_lhs => arg 2; rw [schrodingerX_neg_one]
  rw [deriv_t_xNegOne hf ht r M δ, deriv_r_xNegOne hf ht r M δ,
    deriv_t_xZero hf ht r M δ, schrodingerX_neg_one, deriv_tr_eq_rt hf ht r]
  ring

/-- Lie bracket `[X_0, X_1] = -X_1` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXZero_schrodingerXOne (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX 0 M δ) (schrodingerX 1 M δ) f t r =
      -schrodingerX 1 M δ f t r := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_zero]
  conv_lhs => arg 2; rw [schrodingerX_one]
  rw [deriv_t_xOne hf ht r M δ, deriv_r_xOne hf ht r M δ,
    deriv_t_xZero hf ht r M δ, deriv_r_xZero hf ht r M δ,
    schrodingerX_one, schrodingerX_zero, deriv_tr_eq_rt hf ht r]
  ring

/-- Lie bracket `[X_1, X_{-1}] = 2 X_0` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXOne_schrodingerXNegOne (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX 1 M δ) (schrodingerX (-1) M δ) f t r =
      2 * schrodingerX 0 M δ f t r := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_one]
  conv_lhs => arg 2; rw [schrodingerX_neg_one]
  rw [deriv_t_xNegOne hf ht r M δ, deriv_r_xNegOne hf ht r M δ,
    deriv_t_xOne hf ht r M δ, schrodingerX_neg_one, schrodingerX_zero,
    deriv_tr_eq_rt hf ht r]
  ring

/-- Lie bracket `[X_{-1}, Y_{1/2}] = -Y_{-1/2}` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXNegOne_schrodingerY_true (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX (-1) M δ) (schrodingerY true M) f t r =
      -schrodingerY false M f t r := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_neg_one]
  conv_lhs => arg 2; rw [schrodingerY_true]
  rw [deriv_t_yTrue hf ht r M, deriv_r_xNegOne hf ht r M δ,
    schrodingerX_neg_one, schrodingerY_false, deriv_tr_eq_rt hf ht r]
  ring

/-- Lie bracket `[X_0, Y_{1/2}] = -(1/2) Y_{1/2}` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXZero_schrodingerY_true (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX 0 M δ) (schrodingerY true M) f t r =
      -(1 / 2) * schrodingerY true M f t r := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_zero]
  conv_lhs => arg 2; rw [schrodingerY_true]
  rw [deriv_t_yTrue hf ht r M, deriv_r_yTrue hf ht r M,
    deriv_r_xZero hf ht r M δ, schrodingerX_zero, schrodingerY_true, deriv_tr_eq_rt hf ht r]
  ring

/-- Lie bracket `[X_0, Y_{-1/2}] = (1/2) Y_{-1/2}` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXZero_schrodingerY_false (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX 0 M δ) (schrodingerY false M) f t r =
      (1 / 2) * schrodingerY false M f t r := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_zero]
  conv_lhs => arg 2; rw [schrodingerY_false]
  rw [deriv_t_yFalse hf ht r M, deriv_r_yFalse hf ht r M,
    deriv_r_xZero hf ht r M δ, schrodingerY_false, deriv_tr_eq_rt hf ht r]
  ring

/-- Lie bracket `[X_1, Y_{-1/2}] = Y_{1/2}` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXOne_schrodingerY_false (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX 1 M δ) (schrodingerY false M) f t r =
      schrodingerY true M f t r := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_one]
  conv_lhs => arg 2; rw [schrodingerY_false]
  rw [deriv_t_yFalse hf ht r M, deriv_r_yFalse hf ht r M,
    deriv_r_xOne hf ht r M δ, schrodingerY_false, schrodingerY_true,
    deriv_tr_eq_rt hf ht r]
  ring

/-- Lie bracket `[X_{-1}, Y_{-1/2}] = 0` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXNegOne_schrodingerY_false (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX (-1) M δ) (schrodingerY false M) f t r = 0 := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_neg_one]
  conv_lhs => arg 2; rw [schrodingerY_false]
  rw [deriv_t_yFalse hf ht r M, deriv_r_xNegOne hf ht r M δ, deriv_tr_eq_rt hf ht r]
  ring

/-- Lie bracket `[X_1, Y_{1/2}] = 0` on $C^2$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerXOne_schrodingerY_true (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerX 1 M δ) (schrodingerY true M) f t r = 0 := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerX_one]
  conv_lhs => arg 2; rw [schrodingerY_true]
  rw [deriv_t_yTrue hf ht r M, deriv_r_yTrue hf ht r M,
    deriv_r_xOne hf ht r M δ, schrodingerX_one, schrodingerY_true, deriv_tr_eq_rt hf ht r]
  ring

/-- Heisenberg-type Lie bracket `[Y_{1/2}, Y_{-1/2}] = M_0` on $C^2$ functions. -/
theorem opBracket_schrodingerY_true_schrodingerY_false (M : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerY true M) (schrodingerY false M) f t r =
      schrodingerM0 M f t r := by
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerY_true]
  conv_lhs => arg 2; rw [schrodingerY_false]
  rw [deriv_r_yFalse hf ht r M, deriv_r_yTrue hf ht r M, schrodingerY_false, schrodingerM0_apply]
  ring

/-- Centrality of the mass generator `[M_0, X_n] = 0` on $C^1$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerM0_schrodingerX (n : ℤ) (M δ : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerM0 M) (schrodingerX n M δ) f t r = 0 := by
  have hdt : deriv (fun τ ↦ schrodingerM0 M f τ r) t = -M * deriv (fun τ ↦ f τ r) t :=
    (((hasDerivAt_t (m := 0) hf ht r).const_mul (-M)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [schrodingerM0_apply])).deriv
  have hdr : deriv (fun x ↦ schrodingerM0 M f t x) r = -M * deriv (fun x ↦ f t x) r :=
    (((hasDerivAt_r (m := 0) hf ht r).const_mul (-M)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerM0_apply])).deriv
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerM0_apply]
  conv_lhs => arg 2; rw [schrodingerX_def]
  dsimp only
  rw [hdt, hdr, schrodingerX_def, schrodingerM0_apply]
  ring

/-- Centrality of the mass generator `[M_0, Y_m] = 0` on $C^1$ functions on `(0, ∞) × ℝ`. -/
theorem opBracket_schrodingerM0_schrodingerY (m_half : Bool) (M : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerM0 M) (schrodingerY m_half M) f t r = 0 := by
  have hdr : deriv (fun x ↦ schrodingerM0 M f t x) r = -M * deriv (fun x ↦ f t x) r :=
    (((hasDerivAt_r (m := 0) hf ht r).const_mul (-M)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerM0_apply])).deriv
  cases m_half
  · rw [opBracket_apply]
    conv_lhs => arg 1; rw [schrodingerM0_apply]
    conv_lhs => arg 2; rw [schrodingerY_false]
    rw [hdr, schrodingerY_false]
    ring
  · rw [opBracket_apply]
    conv_lhs => arg 1; rw [schrodingerM0_apply]
    conv_lhs => arg 2; rw [schrodingerY_true]
    rw [hdr, schrodingerY_true, schrodingerM0_apply]
    ring

/-- Commutativity `[M_0(M), M_0(M')] = 0`. -/
theorem opBracket_schrodingerM0_self (M M' : ℝ) (f : ℝ → ℝ → ℝ) (t r : ℝ) :
    opBracket (schrodingerM0 M) (schrodingerM0 M') f t r = 0 := by
  simp only [opBracket_apply, schrodingerM0_apply]; ring

/-! ### Case-1 counterexample for literal `Y_m` at line 403 (`README.md#formalization-notes`) -/

/-- The literal generator `Y_m^{lit}` of line 403 satisfies `[Y_{1/2}^{lit}, Y_{-1/2}^{lit}] = 0`
identically on $C^2$ functions. -/
theorem opBracket_schrodingerYLiteral_eq_zero (M : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    opBracket (schrodingerYLiteral true M) (schrodingerYLiteral false M) f t r = 0 := by
  have hdr_r : deriv (fun x ↦ schrodingerYLiteral false M f t x) r = -deriv (deriv (f t)) r :=
    ((hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerYLiteral_false])).deriv
  have hd_lit : deriv (fun x ↦ schrodingerYLiteral true M f t x) r =
      -t * deriv (deriv (f t)) r - M * deriv (fun x ↦ f t x) r := by
    have h1 := (hasDerivAt_r (m := 0) (contDiffOn_dr (m := 1) hf) ht r).const_mul (-t)
    have h2 := (hasDerivAt_r (m := 1) hf ht r).const_mul M
    have hall : HasDerivAt (fun x ↦ schrodingerYLiteral true M f t x) _ r :=
      (h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [schrodingerYLiteral_true])
    exact hall.deriv
  rw [opBracket_apply]
  conv_lhs => arg 1; rw [schrodingerYLiteral_true]
  conv_lhs => arg 2; rw [schrodingerYLiteral_false]
  rw [hdr_r, hd_lit]
  simp only [schrodingerYLiteral_false]; ring

/-- Counterexample showing literal line 403 (`Y_m` without the spatial factor `r`) gives
`[Y_{1/2}^{lit}, Y_{-1/2}^{lit}] = 0 ≠ M_0` on `M = 1`, `f(t, r) = r`, `(t, r) = (1, 1)`. -/
theorem erratum_Ym_missing_r_counterexample :
    opBracket (schrodingerYLiteral true 1) (schrodingerYLiteral false 1) (fun _ x ↦ x) 1 1 ≠
      schrodingerM0 1 (fun _ x ↦ x) 1 1 := by
  have hf : ContDiffOn ℝ 2 (Function.uncurry fun _ x : ℝ ↦ x) (Set.Ioi 0 ×ˢ Set.univ) :=
    contDiffOn_snd
  rw [opBracket_schrodingerYLiteral_eq_zero 1 hf one_pos 1, schrodingerM0_apply]; norm_num

end Papers.arxiv_2505_22301
