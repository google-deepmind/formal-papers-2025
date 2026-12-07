module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spacetime Wave, Klein–Gordon, and Secular Differential Operators

First- and second-order partial differential operators on `(1 + 1)`-dimensional Minkowski spacetime
`ℝ × ℝ` (with coordinates `(x, t) = (p.1, p.2)`) and their regularity, locality, and linearity
properties for *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`).

## Main declarations

* `Papers.arxiv_2502_09136.partialX`, `Papers.arxiv_2502_09136.partialT`: spatial and temporal
  coordinate partial derivatives on `ℝ × ℝ`.
* `Papers.arxiv_2502_09136.dAlembertian`: wave operator `∂^2 u = ∂_t^2 u - ∂_x^2 u`.
* `Papers.arxiv_2502_09136.kleinGordonOp`: unit-mass Klein–Gordon operator
  `(∂^2 + 1) u = ∂_t^2 u - ∂_x^2 u + u`.
* `Papers.arxiv_2502_09136.rgSecularOp`: characteristic secular operator
  `∂_1^2 S - ∂_2^2 S + 2 i ∂_1 S` (Eq. 379).
* `Papers.arxiv_2502_09136.minkowskiGradientSq`: Minkowski gradient invariant
  `∂_μ Ψ ∂^μ Ψ = (∂_t Ψ)^2 - (∂_x Ψ)^2` (Eq. 907).
* Regularity, open-set congruence, `ℝ`-linearity, `ℂ`-linearity, complex conjugation
  (`contDiff_conj`), and real-to-complex embedding lemmas for `partialX`, `partialT`,
  `dAlembertian`, and `kleinGordonOp`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Sections 3, 5, and 6:
  `(1+1)`D wave operator `∂^2 = ∂_t^2 - ∂_x^2` (Eq. 338–340), secular PDE operator (Eq. 379),
  and Minkowski gradient invariant (Eq. 907).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

private lemma diffAt_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (s, y)) x :=
  (hF (x, y)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))

private lemma diffAt_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (x, s)) y :=
  (hF (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)

private lemma contDiff2_to_1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 f :=
  hf.of_le (by norm_num)

/-! ### 1. Planar Spacetime Differential Operators -/

section SpacetimeOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial partial derivative `∂_x u (x, t)` on `ℝ × ℝ`, where `p = (x, t)`. -/
def partialX (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  partialFst u p

/-- Temporal partial derivative `∂_t u (x, t)` on `ℝ × ℝ`, where `p = (x, t)`. -/
def partialT (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  partialSnd u p

/-- `(1 + 1)`-dimensional d'Alembertian wave operator `∂^2 u = ∂_t^2 u - ∂_x^2 u`. -/
def dAlembertian (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  partialT (partialT u) p - partialX (partialX u) p

/-- `(1 + 1)`-dimensional unit-mass Klein–Gordon operator `(∂^2 + 1) u = ∂_t^2 u - ∂_x^2 u + u`. -/
def kleinGordonOp (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  dAlembertian u p + u p

theorem partialX_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialX u p = partialFst u p := rfl

theorem partialT_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialT u p = partialSnd u p := rfl

theorem dAlembertian_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    dAlembertian u p = partialT (partialT u) p - partialX (partialX u) p := rfl

theorem kleinGordonOp_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    kleinGordonOp u p = dAlembertian u p + u p := rfl

@[simp]
theorem partialX_apply (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialX u p = partialFst u p := rfl

@[simp]
theorem partialT_apply (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialT u p = partialSnd u p := rfl

@[simp]
theorem dAlembertian_apply (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    dAlembertian u p = partialT (partialT u) p - partialX (partialX u) p := rfl

@[simp]
theorem kleinGordonOp_apply (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    kleinGordonOp u p = dAlembertian u p + u p := rfl

/-- Secular characteristic differential operator `∂_1^2 S - ∂_2^2 S + 2 i ∂_1 S` on `ℝ × ℝ`,
corresponding to `∂_θ^2 S - ∂_{\bar{θ}}^2 S + 2 i ∂_θ S` in Eq. (379). -/
def rgSecularOp (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialX (partialX S) p - partialT (partialT S) p + 2 * Complex.I * partialX S p

theorem rgSecularOp_def (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rgSecularOp S p =
      partialX (partialX S) p - partialT (partialT S) p + 2 * Complex.I * partialX S p := rfl

@[simp]
theorem rgSecularOp_apply (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rgSecularOp S p =
      partialX (partialX S) p - partialT (partialT S) p + 2 * Complex.I * partialX S p := rfl

/-- Minkowski gradient square `∂_μ Ψ ∂^μ Ψ = (∂_t Ψ)^2 - (∂_x Ψ)^2` in signature `(+,-)`. -/
def minkowskiGradientSq (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialT Ψ p ^ 2 - partialX Ψ p ^ 2

theorem minkowskiGradientSq_def (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    minkowskiGradientSq Ψ p = partialT Ψ p ^ 2 - partialX Ψ p ^ 2 := rfl

@[simp]
theorem minkowskiGradientSq_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    minkowskiGradientSq Ψ p = partialT Ψ p ^ 2 - partialX Ψ p ^ 2 := rfl

end SpacetimeOperators

/-! ### 2. Regularity, Congruence, and Linearity Rules -/

section LinearityAndRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_partialX {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → E}
    (hu : ContDiffOn ℝ (n + 1) u Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (partialX u) Ω :=
  ContDiffOn.partialFst hu hΩ

theorem contDiffOn_partialT {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → E}
    (hu : ContDiffOn ℝ (n + 1) u Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (partialT u) Ω :=
  ContDiffOn.partialSnd hu hΩ

theorem contDiff_partialX {n : WithTop ℕ∞} {u : ℝ × ℝ → E} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (partialX u) := by
  rw [← contDiffOn_univ] at hu ⊢
  exact contDiffOn_partialX hu isOpen_univ

theorem contDiff_partialT {n : WithTop ℕ∞} {u : ℝ × ℝ → E} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (partialT u) := by
  rw [← contDiffOn_univ] at hu ⊢
  exact contDiffOn_partialT hu isOpen_univ

theorem contDiff_dAlembertian {n : WithTop ℕ∞} {u : ℝ × ℝ → E} (hu : ContDiff ℝ (n + 2) u) :
    ContDiff ℝ n (dAlembertian u) := by
  have h1 : ContDiff ℝ ((n + 1) + 1) u := by simpa [add_assoc, one_add_one_eq_two] using hu
  exact (contDiff_partialT (contDiff_partialT h1)).sub (contDiff_partialX (contDiff_partialX h1))

theorem contDiff_kleinGordonOp {n : WithTop ℕ∞} {u : ℝ × ℝ → E} (hu : ContDiff ℝ (n + 2) u) :
    ContDiff ℝ n (kleinGordonOp u) :=
  (contDiff_dAlembertian hu).add (hu.of_le (by simp))

theorem partialX_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) :
    partialX u p = partialX v p :=
  partialFst_congrOn hΩ hp h

theorem partialT_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) :
    partialT u p = partialT v p :=
  partialSnd_congrOn hΩ hp h

theorem dAlembertian_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) :
    dAlembertian u p = dAlembertian v p := by
  have hx : EqOn (partialX u) (partialX v) Ω := fun q hq ↦ partialX_congrOn hΩ hq h
  have ht : EqOn (partialT u) (partialT v) Ω := fun q hq ↦ partialT_congrOn hΩ hq h
  simp only [dAlembertian_apply]
  rw [partialT_congrOn hΩ hp ht, partialX_congrOn hΩ hp hx]

theorem kleinGordonOp_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) :
    kleinGordonOp u p = kleinGordonOp v p := by
  simp only [kleinGordonOp_apply]
  rw [dAlembertian_congrOn hΩ hp h, h hp]

theorem partialX_const (c : E) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 :=
  partialFst_const c p

theorem partialT_const (c : E) (p : ℝ × ℝ) : partialT (fun _ ↦ c) p = 0 :=
  partialSnd_const c p

theorem dAlembertian_const (c : E) (p : ℝ × ℝ) : dAlembertian (fun _ ↦ c) p = 0 := by
  have hx : partialX (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := funext (partialX_const c)
  have ht : partialT (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := funext (partialT_const c)
  rw [dAlembertian_apply, hx, ht, partialX_const, partialT_const, sub_zero]

theorem kleinGordonOp_const (c : E) (p : ℝ × ℝ) : kleinGordonOp (fun _ ↦ c) p = c := by
  rw [kleinGordonOp_apply, dAlembertian_const, zero_add]

theorem partialX_add {u v : ℝ × ℝ → E} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (p : ℝ × ℝ) :
    partialX (fun q ↦ u q + v q) p = partialX u p + partialX v p :=
  partialFst_add (diffAt_fst hu p.1 p.2) (diffAt_fst hv p.1 p.2)

theorem partialT_add {u v : ℝ × ℝ → E} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (p : ℝ × ℝ) :
    partialT (fun q ↦ u q + v q) p = partialT u p + partialT v p :=
  partialSnd_add (diffAt_snd hu p.1 p.2) (diffAt_snd hv p.1 p.2)

theorem dAlembertian_add {u v : ℝ × ℝ → E} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (p : ℝ × ℝ) :
    dAlembertian (fun q ↦ u q + v q) p = dAlembertian u p + dAlembertian v p := by
  have hu1 : Differentiable ℝ u := (contDiff2_to_1 hu).differentiable (by norm_num)
  have hv1 : Differentiable ℝ v := (contDiff2_to_1 hv).differentiable (by norm_num)
  have hux1 : Differentiable ℝ (partialX u) :=
    (contDiff_partialX (n := 1) hu).differentiable (by norm_num)
  have hvx1 : Differentiable ℝ (partialX v) :=
    (contDiff_partialX (n := 1) hv).differentiable (by norm_num)
  have hut1 : Differentiable ℝ (partialT u) :=
    (contDiff_partialT (n := 1) hu).differentiable (by norm_num)
  have hvt1 : Differentiable ℝ (partialT v) :=
    (contDiff_partialT (n := 1) hv).differentiable (by norm_num)
  have hpx : partialX (fun q ↦ u q + v q) = fun q ↦ partialX u q + partialX v q := by
    ext q; exact partialX_add hu1 hv1 q
  have hpt : partialT (fun q ↦ u q + v q) = fun q ↦ partialT u q + partialT v q := by
    ext q; exact partialT_add hu1 hv1 q
  rw [dAlembertian_apply, hpx, hpt, partialX_add hux1 hvx1 p, partialT_add hut1 hvt1 p,
    dAlembertian_apply, dAlembertian_apply]
  abel

theorem partialX_neg (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialX (fun q ↦ -u q) p = -partialX u p :=
  partialFst_neg u p

theorem partialT_neg (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialT (fun q ↦ -u q) p = -partialT u p :=
  partialSnd_neg u p

theorem dAlembertian_neg (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    dAlembertian (fun q ↦ -u q) p = -dAlembertian u p := by
  have hpx : partialX (fun q ↦ -u q) = fun q ↦ -partialX u q := funext (partialX_neg u)
  have hpt : partialT (fun q ↦ -u q) = fun q ↦ -partialT u q := funext (partialT_neg u)
  rw [dAlembertian_apply, hpx, hpt, partialX_neg, partialT_neg, dAlembertian_apply]
  abel

theorem dAlembertian_sub {u v : ℝ × ℝ → E} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (p : ℝ × ℝ) :
    dAlembertian (fun q ↦ u q - v q) p = dAlembertian u p - dAlembertian v p := by
  have h : (fun q ↦ u q - v q) = fun q ↦ u q + (-v q) := by ext q; exact sub_eq_add_neg _ _
  rw [h, dAlembertian_add hu hv.neg p, dAlembertian_neg, sub_eq_add_neg]

theorem partialX_const_smul (c : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialX (fun q ↦ c • u q) p = c • partialX u p :=
  partialFst_const_smul c u p

theorem partialT_const_smul (c : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialT (fun q ↦ c • u q) p = c • partialT u p :=
  partialSnd_const_smul c u p

theorem dAlembertian_const_smul (c : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    dAlembertian (fun q ↦ c • u q) p = c • dAlembertian u p := by
  have hpx : partialX (fun q ↦ c • u q) = fun q ↦ c • partialX u q :=
    funext (partialX_const_smul c u)
  have hpt : partialT (fun q ↦ c • u q) = fun q ↦ c • partialT u q :=
    funext (partialT_const_smul c u)
  rw [dAlembertian_apply, hpx, hpt, partialX_const_smul, partialT_const_smul,
    dAlembertian_apply, smul_sub]

theorem kleinGordonOp_add {u v : ℝ × ℝ → E} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ u q + v q) p = kleinGordonOp u p + kleinGordonOp v p := by
  simp only [kleinGordonOp_apply, dAlembertian_add hu hv p]
  abel

theorem kleinGordonOp_neg (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ -u q) p = -kleinGordonOp u p := by
  simp only [kleinGordonOp_apply, dAlembertian_neg]
  abel

theorem kleinGordonOp_sub {u v : ℝ × ℝ → E} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ u q - v q) p = kleinGordonOp u p - kleinGordonOp v p := by
  simp only [kleinGordonOp_apply, dAlembertian_sub hu hv p]
  abel

theorem kleinGordonOp_const_smul (c : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ c • u q) p = c • kleinGordonOp u p := by
  simp only [kleinGordonOp_apply, dAlembertian_const_smul, smul_add]

theorem partialX_const_mul (c : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX (fun q ↦ c * u q) p = c * partialX u p := by
  by_cases hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1
  · exact (hu.hasDerivAt.const_mul c).deriv
  · by_cases hc : c = 0
    · subst hc; simp
    · have hnot : ¬ DifferentiableAt ℝ (fun x ↦ c * u (x, p.2)) p.1 := by
        intro hcu
        have hinv : (fun x ↦ u (x, p.2)) = fun x ↦ c⁻¹ * (c * u (x, p.2)) := by
          ext x; rw [inv_mul_cancel_left₀ hc]
        have hu' : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1 := by
          rw [hinv]; exact hcu.const_mul c⁻¹
        exact hu hu'
      simp only [partialX_apply, partialFst_def]
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hu, mul_zero]

theorem partialT_const_mul (c : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialT (fun q ↦ c * u q) p = c * partialT u p := by
  by_cases hu : DifferentiableAt ℝ (fun y ↦ u (p.1, y)) p.2
  · exact (hu.hasDerivAt.const_mul c).deriv
  · by_cases hc : c = 0
    · subst hc; simp
    · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ c * u (p.1, y)) p.2 := by
        intro hcu
        have hinv : (fun y ↦ u (p.1, y)) = fun y ↦ c⁻¹ * (c * u (p.1, y)) := by
          ext y; rw [inv_mul_cancel_left₀ hc]
        have hu' : DifferentiableAt ℝ (fun y ↦ u (p.1, y)) p.2 := by
          rw [hinv]; exact hcu.const_mul c⁻¹
        exact hu hu'
      simp only [partialT_apply, partialSnd_def]
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hu, mul_zero]

theorem dAlembertian_const_mul (c : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dAlembertian (fun q ↦ c * u q) p = c * dAlembertian u p := by
  have hpx : partialX (fun q ↦ c * u q) = fun q ↦ c * partialX u q :=
    funext (partialX_const_mul c u)
  have hpt : partialT (fun q ↦ c * u q) = fun q ↦ c * partialT u q :=
    funext (partialT_const_mul c u)
  rw [dAlembertian_apply, hpx, hpt, partialX_const_mul, partialT_const_mul, dAlembertian_apply]
  ring

theorem kleinGordonOp_const_mul (c : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ c * u q) p = c * kleinGordonOp u p := by
  simp only [kleinGordonOp_apply, dAlembertian_const_mul]
  ring

theorem partialX_conj (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX (fun q ↦ star (u q)) p = star (partialX u p) := by
  by_cases hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.1 hu.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun x ↦ star (u (x, p.2))) p.1 := by
      intro hcu
      have hinv : (fun x ↦ u (x, p.2)) = fun x ↦ star (star (u (x, p.2))) := by
        ext x; exact (star_star _).symm
      have hu' : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1 := by
        rw [hinv]; exact Complex.conjCLE.differentiableAt.comp p.1 hcu
      exact hu hu'
    simp only [partialX_apply, partialFst_def]
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hu, star_zero]

theorem partialT_conj (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialT (fun q ↦ star (u q)) p = star (partialT u p) := by
  by_cases hu : DifferentiableAt ℝ (fun y ↦ u (p.1, y)) p.2
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.2 hu.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ star (u (p.1, y))) p.2 := by
      intro hcu
      have hinv : (fun y ↦ u (p.1, y)) = fun y ↦ star (star (u (p.1, y))) := by
        ext y; exact (star_star _).symm
      have hu' : DifferentiableAt ℝ (fun y ↦ u (p.1, y)) p.2 := by
        rw [hinv]; exact Complex.conjCLE.differentiableAt.comp p.2 hcu
      exact hu hu'
    simp only [partialT_apply, partialSnd_def]
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hu, star_zero]

theorem dAlembertian_conj (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dAlembertian (fun q ↦ star (u q)) p = star (dAlembertian u p) := by
  have hpx : partialX (fun q ↦ star (u q)) = fun q ↦ star (partialX u q) :=
    funext (partialX_conj u)
  have hpt : partialT (fun q ↦ star (u q)) = fun q ↦ star (partialT u q) :=
    funext (partialT_conj u)
  rw [dAlembertian_apply, hpx, hpt, partialX_conj, partialT_conj, dAlembertian_apply, star_sub]

theorem kleinGordonOp_conj (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ star (u q)) p = star (kleinGordonOp u p) := by
  simp only [kleinGordonOp_apply, dAlembertian_conj, star_add]

theorem contDiff_conj {n : WithTop ℕ∞} {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun q ↦ star (u q)) :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.comp hu

theorem kleinGordonOp_add_conj {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ u q + star (u q)) p =
      kleinGordonOp u p + star (kleinGordonOp u p) := by
  rw [kleinGordonOp_add hu (contDiff_conj hu) p, kleinGordonOp_conj]

theorem partialX_ofReal (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ (u q : ℂ)) p = ((partialX u p : ℝ) : ℂ) := by
  by_cases hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1
  · simpa [partialX_apply, partialFst_def, Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 hu.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun x ↦ (u (x, p.2) : ℂ)) p.1 := by
      intro hcu
      exact hu (Complex.reCLM.differentiableAt.comp p.1 hcu)
    have h1 : deriv (fun x ↦ (u (x, p.2) : ℂ)) p.1 = 0 :=
      deriv_zero_of_not_differentiableAt hnot
    have h2 : deriv (fun x ↦ u (x, p.2)) p.1 = 0 :=
      deriv_zero_of_not_differentiableAt hu
    simp only [partialX_apply, partialFst_def, h1, h2, Complex.ofReal_zero]

theorem partialT_ofReal (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT (fun q ↦ (u q : ℂ)) p = ((partialT u p : ℝ) : ℂ) := by
  by_cases hu : DifferentiableAt ℝ (fun y ↦ u (p.1, y)) p.2
  · simpa [partialT_apply, partialSnd_def, Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 hu.hasDerivAt).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ (u (p.1, y) : ℂ)) p.2 := by
      intro hcu
      exact hu (Complex.reCLM.differentiableAt.comp p.2 hcu)
    have h1 : deriv (fun y ↦ (u (p.1, y) : ℂ)) p.2 = 0 :=
      deriv_zero_of_not_differentiableAt hnot
    have h2 : deriv (fun y ↦ u (p.1, y)) p.2 = 0 :=
      deriv_zero_of_not_differentiableAt hu
    simp only [partialT_apply, partialSnd_def, h1, h2, Complex.ofReal_zero]

theorem dAlembertian_ofReal (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dAlembertian (fun q ↦ (u q : ℂ)) p = ((dAlembertian u p : ℝ) : ℂ) := by
  have hpx : partialX (fun q ↦ (u q : ℂ)) = fun q ↦ ((partialX u q : ℝ) : ℂ) :=
    funext (partialX_ofReal u)
  have hpt : partialT (fun q ↦ (u q : ℂ)) = fun q ↦ ((partialT u q : ℝ) : ℂ) :=
    funext (partialT_ofReal u)
  rw [dAlembertian_apply, hpx, hpt, partialX_ofReal, partialT_ofReal, dAlembertian_apply,
    Complex.ofReal_sub]

theorem kleinGordonOp_ofReal (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ (u q : ℂ)) p = ((kleinGordonOp u p : ℝ) : ℂ) := by
  rw [kleinGordonOp_apply, dAlembertian_ofReal, kleinGordonOp_apply, Complex.ofReal_add]

theorem kleinGordonOp_re_add_conj {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ (u q + star (u q)).re) p =
      (kleinGordonOp u p + star (kleinGordonOp u p)).re := by
  have h : (fun q ↦ ((u q + star (u q)).re : ℂ)) = fun q ↦ u q + star (u q) := by
    ext q
    exact Complex.ext (by simp) (by simp)
  have h1 := kleinGordonOp_ofReal (fun q ↦ (u q + star (u q)).re) p
  rw [h, kleinGordonOp_add_conj hu p] at h1
  simpa using (congrArg Complex.re h1).symm

end LinearityAndRegularity

end Papers.arxiv_2502_09136
