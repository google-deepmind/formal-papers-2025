module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li,
   Ye Ji, Chungang Zhu, "Regularity analysis and verification of Coons volume mappings",
   arXiv:2512.21656v1, https://arxiv.org/abs/2512.21656. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BezierBlossom.Trivariate
public import Papers.arxiv_2512_21656.Derivatives

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.Ring

/-!
# Bézier-Form Coons Volume Assembly and Partial Derivatives

Formalizes Eqs. (40)–(43) and Eq. (47) of `arXiv:2512.21656v1`:
1. Trivariate Bézier volume evaluation `evalBezierVol` (Eq. (42)) and arbitrary mixed-degree
   `evalBezierVolMixed`, with their componentwise bridge to `Bezier.evalVol`.
2. Discrete Coons-volume control-point assembly `coonsBezierControl` (repaired Eq. (43)) and
   the proof that a Bézier-form Coons volume built from six degree-`(n, n)` Bézier boundary faces
   and a degree-`n` Bézier blending function `F₁(t) = ∑ α_i B_i^n(t)` coincides with the
   trivariate Bézier volume with control points `coonsBezierControl`
   (`coonsMap_bezier_eq_evalBezierVol`), alongside `printed_eq30_missing_terms_counterexample`
   witnessing the two omitted terms in printed Eq. (43).
3. First-order partial derivatives `∂_u T, ∂_v T, ∂_w T` of equal- and mixed-degree trivariate
   Bézier volumes in terms of directional forward differences of control points
   (`hasDerivAt_evalBezierVol_{u,v,w}` for Eq. (47) and `hasDerivAt_evalBezierVolMixed_{u,v,w}`).

## Main declarations

- `Papers.arxiv_2512_21656.evalBezierVol`, `Papers.arxiv_2512_21656.evalBezierVol_def`,
  `Papers.arxiv_2512_21656.evalBezierVol_apply`, `Papers.arxiv_2512_21656.evalBezierVol_at_zero`
- `Papers.arxiv_2512_21656.evalBezierVolMixed`,
  `Papers.arxiv_2512_21656.evalBezierVolMixed_def`,
  `Papers.arxiv_2512_21656.evalBezierVolMixed_apply`
- `Papers.arxiv_2512_21656.coonsBezierControl`,
  `Papers.arxiv_2512_21656.bezierBoundarySurfaces`,
  `Papers.arxiv_2512_21656.coonsMap_bezier_eq_evalBezierVol`,
  `Papers.arxiv_2512_21656.printed_eq30_missing_terms_counterexample`
- `Papers.arxiv_2512_21656.hasDerivAt_evalBezierVol_u`,
  `Papers.arxiv_2512_21656.hasDerivAt_evalBezierVol_v`,
  `Papers.arxiv_2512_21656.hasDerivAt_evalBezierVol_w`
- `Papers.arxiv_2512_21656.hasDerivAt_evalBezierVolMixed_u`,
  `Papers.arxiv_2512_21656.hasDerivAt_evalBezierVolMixed_v`,
  `Papers.arxiv_2512_21656.hasDerivAt_evalBezierVolMixed_w`

## Source correspondence

From `manuscript_elsevier.tex` (`arXiv:2512.21656v1`):
- Section 2.3:
  Eqs. (40)–(43) and Eq. (47).

## Formalization Notes

See `README.md#formalization-notes` for the two omitted terms (`+ P_{i00}` inside the `α_j`
bracket and `- P_{i0n}` inside the `α_k` bracket) in the printed Eq. (43) of `arXiv:2512.21656v1`,
witnessed by `printed_eq30_missing_terms_counterexample`.
-/

public section

namespace Papers.arxiv_2512_21656

open Bezier

private lemma hasDerivAt_piLp_iff_vol {f : ℝ → Vec3} {d : Vec3} {x : ℝ} :
    HasDerivAt f d x ↔ ∀ c : Fin 3, HasDerivAt (fun t ↦ f t c) (d c) x := by
  refine ⟨fun hf c ↦ ?_, fun hc ↦ ?_⟩
  · exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f x) c).comp_hasDerivAt x hf
  · have hpi := hasFDerivAt_pi.mpr fun c ↦ (hc c).hasFDerivAt
    have hcomp := ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun c ↦ f x c)).comp x hpi).hasDerivAt
    convert hcomp using 1
    · ext t c; rfl
    · exact PiLp.ext fun c ↦ by simp

private lemma vec3_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Vec3) (c : Fin 3) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Evaluate a trivariate Bézier volume of degree `(n, n, n)` with control points
`P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3` at `(u, v, w) : ℝ³` (Eq. (42)). -/
def evalBezierVol (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3)
    (u v w : ℝ) : Vec3 :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
    (bernsteinEval n i u * bernsteinEval n j v * bernsteinEval n k w) • P i j k

/-- Definitional formula for `evalBezierVol`. -/
theorem evalBezierVol_def (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3)
    (u v w : ℝ) :
    evalBezierVol n P u v w =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        (bernsteinEval n i u * bernsteinEval n j v * bernsteinEval n k w) • P i j k := by rfl

@[simp, grind =]
theorem evalBezierVol_apply (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3)
    (u v w : ℝ) (c : Fin 3) :
    evalBezierVol n P u v w c =
      evalVol n n n (fun i j k ↦ P i j k c) u v w := by
  simp only [evalBezierVol_def, evalVol_def, vec3_sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

@[simp, grind =]
theorem evalBezierVol_at_zero (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) :
    evalBezierVol n P 0 0 0 = P 0 0 0 := by
  ext c; simp

/-- Evaluate a trivariate Bézier volume of arbitrary mixed degree `(d₁, d₂, d₃)` with control net
`P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → Vec3` at `(u, v, w) : ℝ³`. -/
def evalBezierVolMixed (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → Vec3) (u v w : ℝ) : Vec3 :=
  ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), ∑ k : Fin (d₃ + 1),
    (bernsteinEval d₁ i u * bernsteinEval d₂ j v * bernsteinEval d₃ k w) • P i j k

/-- Definitional formula for `evalBezierVolMixed`. -/
theorem evalBezierVolMixed_def (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → Vec3) (u v w : ℝ) :
    evalBezierVolMixed d₁ d₂ d₃ P u v w =
      ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), ∑ k : Fin (d₃ + 1),
        (bernsteinEval d₁ i u * bernsteinEval d₂ j v * bernsteinEval d₃ k w) • P i j k := by rfl

@[simp, grind =]
theorem evalBezierVolMixed_apply (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → Vec3) (u v w : ℝ) (c : Fin 3) :
    evalBezierVolMixed d₁ d₂ d₃ P u v w c =
      evalVol d₁ d₂ d₃ (fun i j k ↦ P i j k c) u v w := by
  simp only [evalBezierVolMixed_def, evalVol_def, vec3_sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

@[simp, grind =]
theorem evalBezierVolMixed_at_zero (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → Vec3) :
    evalBezierVolMixed d₁ d₂ d₃ P 0 0 0 = P 0 0 0 := by
  ext c; simp

/-- Equal-degree `evalBezierVol n` agrees with `evalBezierVolMixed n n n`. -/
theorem evalBezierVol_eq_mixed (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3)
    (u v w : ℝ) :
    evalBezierVol n P u v w = evalBezierVolMixed n n n P u v w := by rfl

/-- Discrete Coons-volume control points `P_{ijk}` (repaired Eq. (43)) computed from boundary
control points of a degree-`(n, n, n)` net `P` and Bézier blending coefficients
`α : Fin (n + 1) → ℝ` of `F₁(t) = ∑ α_i B_i^n(t)`. -/
def coonsBezierControl (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3)
    (α : Fin (n + 1) → ℝ) (i j k : Fin (n + 1)) : Vec3 :=
  let z : Fin (n + 1) := 0
  let e : Fin (n + 1) := Fin.last n
  let β : Fin (n + 1) → ℝ := fun r ↦ 1 - α r
  β i • P z j k + α i • P e j k +
  β j • P i z k + α j • P i e k +
  β k • P i j z + α k • P i j e -
  ((β i * β j) • P z z k + (β i * α j) • P z e k +
   (α i * β j) • P e z k + (α i * α j) • P e e k) -
  ((β j * β k) • P i z z + (β j * α k) • P i z e +
   (α j * β k) • P i e z + (α j * α k) • P i e e) -
  ((β k * β i) • P z j z + (β k * α i) • P e j z +
   (α k * β i) • P z j e + (α k * α i) • P e j e) +
  (β k * β i * β j) • P z z z + (β k * β i * α j) • P z e z +
  (β k * α i * β j) • P e z z + (β k * α i * α j) • P e e z +
  (α k * β i * β j) • P z z e + (α k * β i * α j) • P z e e +
  (α k * α i * β j) • P e z e + (α k * α i * α j) • P e e e

/-- Definitional formula for `coonsBezierControl`. -/
theorem coonsBezierControl_def (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3)
    (α : Fin (n + 1) → ℝ) (i j k : Fin (n + 1)) :
    coonsBezierControl n P α i j k =
      let z : Fin (n + 1) := 0
      let e : Fin (n + 1) := Fin.last n
      let β : Fin (n + 1) → ℝ := fun r ↦ 1 - α r
      β i • P z j k + α i • P e j k +
      β j • P i z k + α j • P i e k +
      β k • P i j z + α k • P i j e -
      ((β i * β j) • P z z k + (β i * α j) • P z e k +
       (α i * β j) • P e z k + (α i * α j) • P e e k) -
      ((β j * β k) • P i z z + (β j * α k) • P i z e +
       (α j * β k) • P i e z + (α j * α k) • P i e e) -
      ((β k * β i) • P z j z + (β k * α i) • P e j z +
       (α k * β i) • P z j e + (α k * α i) • P e j e) +
      (β k * β i * β j) • P z z z + (β k * β i * α j) • P z e z +
      (β k * α i * β j) • P e z z + (β k * α i * α j) • P e e z +
      (α k * β i * β j) • P z z e + (α k * β i * α j) • P z e e +
      (α k * α i * β j) • P e z e + (α k * α i * α j) • P e e e := by rfl

private lemma bezier_face_eval_at_zero {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → Vec3)
    (t : ℝ) (c : Fin 3) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (bernsteinEval n i 0 * bernsteinEval n j t) • f i j) c =
      ∑ j : Fin (n + 1), bernsteinEval n j t * f 0 j c := by
  simp only [vec3_sum_apply, PiLp.smul_apply, smul_eq_mul, bernsteinEval_at_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro i _ hi; have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bezier_face_eval_at_one {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → Vec3)
    (t : ℝ) (c : Fin 3) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (bernsteinEval n i 1 * bernsteinEval n j t) • f i j) c =
      ∑ j : Fin (n + 1), bernsteinEval n j t * f (Fin.last n) j c := by
  simp only [vec3_sum_apply, PiLp.smul_apply, smul_eq_mul, bernsteinEval_at_one]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro i _ hi; have hne : (i : ℕ) ≠ n := fun h ↦ hi (Fin.ext h); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bezier_face_eval_snd_zero {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → Vec3)
    (s : ℝ) (c : Fin 3) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (bernsteinEval n i s * bernsteinEval n j 0) • f i j) c =
      ∑ i : Fin (n + 1), bernsteinEval n i s * f i 0 c := by
  simp only [vec3_sum_apply, PiLp.smul_apply, smul_eq_mul, bernsteinEval_at_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro j _ hj; have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bezier_face_eval_snd_one {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → Vec3)
    (s : ℝ) (c : Fin 3) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (bernsteinEval n i s * bernsteinEval n j 1) • f i j) c =
      ∑ i : Fin (n + 1), bernsteinEval n i s * f i (Fin.last n) c := by
  simp only [vec3_sum_apply, PiLp.smul_apply, smul_eq_mul, bernsteinEval_at_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro j _ hj; have hne : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext h); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Boundary surface data extracted from the six boundary faces of a degree-`(n, n, n)` Bézier
control net `P` (Eq. (40)). -/
def bezierBoundarySurfaces (n : ℕ) (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) :
    BoundarySurfaces where
  S₁ := fun u v ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    (bernsteinEval n i u * bernsteinEval n j v) • P i j 0
  S₂ := fun u v ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    (bernsteinEval n i u * bernsteinEval n j v) • P i j (Fin.last n)
  S₃ := fun u w ↦ ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
    (bernsteinEval n i u * bernsteinEval n k w) • P i 0 k
  S₄ := fun u w ↦ ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
    (bernsteinEval n i u * bernsteinEval n k w) • P i (Fin.last n) k
  S₅ := fun v w ↦ ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
    (bernsteinEval n j v * bernsteinEval n k w) • P (Fin.last n) j k
  S₆ := fun v w ↦ ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
    (bernsteinEval n j v * bernsteinEval n k w) • P 0 j k
  compat_S₁_S₆ := fun v ↦ by
    ext c; rw [bezier_face_eval_at_zero, bezier_face_eval_snd_zero]
  compat_S₁_S₅ := fun v ↦ by
    ext c; rw [bezier_face_eval_at_one, bezier_face_eval_snd_zero]
  compat_S₁_S₃ := fun u ↦ by
    ext c; rw [bezier_face_eval_snd_zero, bezier_face_eval_snd_zero]
  compat_S₁_S₄ := fun u ↦ by
    ext c; rw [bezier_face_eval_snd_one, bezier_face_eval_snd_zero]
  compat_S₂_S₃ := fun u ↦ by
    ext c; rw [bezier_face_eval_snd_zero, bezier_face_eval_snd_one]
  compat_S₂_S₄ := fun u ↦ by
    ext c; rw [bezier_face_eval_snd_one, bezier_face_eval_snd_one]
  compat_S₂_S₆ := fun v ↦ by
    ext c; rw [bezier_face_eval_at_zero, bezier_face_eval_snd_one]
  compat_S₂_S₅ := fun v ↦ by
    ext c; rw [bezier_face_eval_at_one, bezier_face_eval_snd_one]
  compat_S₃_S₆ := fun w ↦ by
    ext c; rw [bezier_face_eval_at_zero, bezier_face_eval_at_zero]
  compat_S₃_S₅ := fun w ↦ by
    ext c; rw [bezier_face_eval_at_one, bezier_face_eval_at_zero]
  compat_S₄_S₆ := fun w ↦ by
    ext c; rw [bezier_face_eval_at_zero, bezier_face_eval_at_one]
  compat_S₄_S₅ := fun w ↦ by
    ext c; rw [bezier_face_eval_at_one, bezier_face_eval_at_one]

/-- Face `S₁` of `bezierBoundarySurfaces`. -/
theorem bezierBoundarySurfaces_S₁ (n : ℕ)
    (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) (u v : ℝ) :
    (bezierBoundarySurfaces n P).S₁ u v = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (bernsteinEval n i u * bernsteinEval n j v) • P i j 0 := by rfl

/-- Face `S₂` of `bezierBoundarySurfaces`. -/
theorem bezierBoundarySurfaces_S₂ (n : ℕ)
    (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) (u v : ℝ) :
    (bezierBoundarySurfaces n P).S₂ u v = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (bernsteinEval n i u * bernsteinEval n j v) • P i j (Fin.last n) := by rfl

/-- Face `S₃` of `bezierBoundarySurfaces`. -/
theorem bezierBoundarySurfaces_S₃ (n : ℕ)
    (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) (u w : ℝ) :
    (bezierBoundarySurfaces n P).S₃ u w = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
      (bernsteinEval n i u * bernsteinEval n k w) • P i 0 k := by rfl

/-- Face `S₄` of `bezierBoundarySurfaces`. -/
theorem bezierBoundarySurfaces_S₄ (n : ℕ)
    (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) (u w : ℝ) :
    (bezierBoundarySurfaces n P).S₄ u w = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
      (bernsteinEval n i u * bernsteinEval n k w) • P i (Fin.last n) k := by rfl

/-- Face `S₅` of `bezierBoundarySurfaces`. -/
theorem bezierBoundarySurfaces_S₅ (n : ℕ)
    (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) (v w : ℝ) :
    (bezierBoundarySurfaces n P).S₅ v w = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      (bernsteinEval n j v * bernsteinEval n k w) • P (Fin.last n) j k := by rfl

/-- Face `S₆` of `bezierBoundarySurfaces`. -/
theorem bezierBoundarySurfaces_S₆ (n : ℕ)
    (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) (v w : ℝ) :
    (bezierBoundarySurfaces n P).S₆ v w = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      (bernsteinEval n j v * bernsteinEval n k w) • P 0 j k := by rfl

/-- A Bézier-form Coons volume with degree-`(n, n)` Bézier boundary faces and degree-`n` Bézier
blending function `F₁(t) = ∑ α_i B_i^n(t)` equals the trivariate Bézier volume with control points
`coonsBezierControl n P α` (Eqs. (40)–(43)). -/
theorem coonsMap_bezier_eq_evalBezierVol (n : ℕ) (B : BlendingPair) (α : Fin (n + 1) → ℝ)
    (hF1 : ∀ t, B.F₁ t = ∑ i : Fin (n + 1), α i * bernsteinEval n i t)
    (P : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Vec3) (u v w : ℝ) :
    coonsMap B (bezierBoundarySurfaces n P) u v w =
      evalBezierVol n (coonsBezierControl n P α) u v w := by
  have hF0 : ∀ t, B.F₀ t = ∑ i : Fin (n + 1), (1 - α i) * bernsteinEval n i t := fun t ↦ by
    rw [B.F₀_eq_one_sub, hF1 t]
    nth_rw 1 [← sum_bernsteinEval n t]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let β : Fin (n + 1) → ℝ := fun r ↦ 1 - α r
  have hb0 : ∀ i : Fin (n + 1), bernsteinEval n i 0 = if i = 0 then 1 else 0 := fun i ↦ by
    rw [bernsteinEval_at_zero]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext h1) h2
    · exact absurd (congrArg Fin.val h2) h1
    · rfl
  have hb1 : ∀ i : Fin (n + 1), bernsteinEval n i 1 = if i = Fin.last n then 1 else 0 := fun i ↦ by
    rw [bernsteinEval_at_one]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext h1) h2
    · exact absurd (congrArg Fin.val h2) h1
    · rfl
  ext c
  rw [evalBezierVol_apply, evalVol_def]
  simp only [coonsBezierControl, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum3_factor_jk : ∀ (f : Fin (n + 1) → ℝ) (g : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∑ i : Fin (n + 1), f i * bernsteinEval n i u) *
        (∑ j : Fin (n + 1), ∑ k : Fin (n + 1), bernsteinEval n j v * bernsteinEval n k w * g j k) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        f i * g j k * bernsteinEval n i u * bernsteinEval n j v * bernsteinEval n k w := by
    intro f g
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum3_factor_ik : ∀ (f : Fin (n + 1) → ℝ) (g : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∑ j : Fin (n + 1), f j * bernsteinEval n j v) *
        (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), bernsteinEval n i u * bernsteinEval n k w * g i k) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        f j * g i k * bernsteinEval n i u * bernsteinEval n j v * bernsteinEval n k w := by
    intro f g
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum3_factor_ij : ∀ (f : Fin (n + 1) → ℝ) (g : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∑ k : Fin (n + 1), f k * bernsteinEval n k w) *
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), bernsteinEval n i u * bernsteinEval n j v * g i j) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        f k * g i j * bernsteinEval n i u * bernsteinEval n j v * bernsteinEval n k w := by
    intro f g
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum3_edge_k : ∀ (fa fb : Fin (n + 1) → ℝ) (g : Fin (n + 1) → ℝ),
      ((∑ i : Fin (n + 1), fa i * bernsteinEval n i u) *
        (∑ j : Fin (n + 1), fb j * bernsteinEval n j v)) *
        (∑ k : Fin (n + 1), bernsteinEval n k w * g k) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        (fa i * fb j * g k) * bernsteinEval n i u * bernsteinEval n j v * bernsteinEval n k w := by
    intro fa fb g
    have h1 : (∑ k : Fin (n + 1), g k * bernsteinEval n k w) *
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          bernsteinEval n i u * bernsteinEval n j v * (fa i * fb j)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (fa i * fb j * g k) * bernsteinEval n i u * bernsteinEval n j v *
            bernsteinEval n k w := by
      rw [hsum3_factor_ij]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← h1, mul_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum3_edge_i : ∀ (fb fc : Fin (n + 1) → ℝ) (g : Fin (n + 1) → ℝ),
      ((∑ j : Fin (n + 1), fb j * bernsteinEval n j v) *
        (∑ k : Fin (n + 1), fc k * bernsteinEval n k w)) *
        (∑ i : Fin (n + 1), bernsteinEval n i u * g i) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        (fb j * fc k * g i) * bernsteinEval n i u * bernsteinEval n j v * bernsteinEval n k w := by
    intro fb fc g
    have h1 : (∑ i : Fin (n + 1), bernsteinEval n i u * g i) *
        ((∑ j : Fin (n + 1), fb j * bernsteinEval n j v) *
          (∑ k : Fin (n + 1), fc k * bernsteinEval n k w)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (fb j * fc k * g i) * bernsteinEval n i u * bernsteinEval n j v *
            bernsteinEval n k w := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [mul_comm, h1]
  have hsum3_edge_j : ∀ (fc fa : Fin (n + 1) → ℝ) (g : Fin (n + 1) → ℝ),
      ((∑ k : Fin (n + 1), fc k * bernsteinEval n k w) *
        (∑ i : Fin (n + 1), fa i * bernsteinEval n i u)) *
        (∑ j : Fin (n + 1), bernsteinEval n j v * g j) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        (fc k * fa i * g j) * bernsteinEval n i u * bernsteinEval n j v * bernsteinEval n k w := by
    intro fc fa g
    have h1 : (∑ i : Fin (n + 1), fa i * bernsteinEval n i u) *
        ((∑ j : Fin (n + 1), bernsteinEval n j v * g j) *
          (∑ k : Fin (n + 1), fc k * bernsteinEval n k w)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (fc k * fa i * g j) * bernsteinEval n i u * bernsteinEval n j v *
            bernsteinEval n k w := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← h1]; ring
  have hsum3_corner : ∀ (fc fa fb : Fin (n + 1) → ℝ) (val : ℝ),
      ((∑ k : Fin (n + 1), fc k * bernsteinEval n k w) *
        (∑ i : Fin (n + 1), fa i * bernsteinEval n i u) *
        (∑ j : Fin (n + 1), fb j * bernsteinEval n j v)) * val =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        (fc k * fa i * fb j * val) * bernsteinEval n i u * bernsteinEval n j v *
          bernsteinEval n k w := by
    intro fc fa fb val
    have h1 : ((∑ i : Fin (n + 1), fa i * bernsteinEval n i u) *
        (∑ j : Fin (n + 1), fb j * bernsteinEval n j v)) *
        (∑ k : Fin (n + 1), bernsteinEval n k w * (fc k * val)) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (fc k * fa i * fb j * val) * bernsteinEval n i u * bernsteinEval n j v *
            bernsteinEval n k w := by
      rw [hsum3_edge_k]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← h1, mul_assoc (∑ k, fc k * bernsteinEval n k w),
      mul_comm (∑ k, fc k * bernsteinEval n k w), mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [coonsMap_def, bezierBoundarySurfaces, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, bezier_face_eval_at_zero, bezier_face_eval_at_one,
    bezier_face_eval_snd_zero, bezier_face_eval_snd_one]
  have hS_zero : ∀ g : Fin (n + 1) → ℝ,
      ∑ x : Fin (n + 1), bernsteinEval n x 0 * g x = g 0 := fun g ↦ by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; rw [hb0]; split_ifs with h
      · exact absurd h hx
      · ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS_one : ∀ g : Fin (n + 1) → ℝ,
      ∑ x : Fin (n + 1), bernsteinEval n x 1 * g x = g (Fin.last n) := fun g ↦ by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro x _ hx; rw [hb1]; split_ifs with h
      · exact absurd h hx
      · ring
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hS_zero, hS_one, vec3_sum_apply, PiLp.smul_apply, smul_eq_mul, hF0, hF1]
  rw [hsum3_factor_jk β (fun j k ↦ P 0 j k c),
      hsum3_factor_jk α (fun j k ↦ P (Fin.last n) j k c),
      hsum3_factor_ik β (fun i k ↦ P i 0 k c),
      hsum3_factor_ik α (fun i k ↦ P i (Fin.last n) k c),
      hsum3_factor_ij β (fun i j ↦ P i j 0 c),
      hsum3_factor_ij α (fun i j ↦ P i j (Fin.last n) c),
      hsum3_edge_k β β (fun k ↦ P 0 0 k c),
      hsum3_edge_k β α (fun k ↦ P 0 (Fin.last n) k c),
      hsum3_edge_k α β (fun k ↦ P (Fin.last n) 0 k c),
      hsum3_edge_k α α (fun k ↦ P (Fin.last n) (Fin.last n) k c),
      hsum3_edge_i β β (fun i ↦ P i 0 0 c),
      hsum3_edge_i β α (fun i ↦ P i 0 (Fin.last n) c),
      hsum3_edge_i α β (fun i ↦ P i (Fin.last n) 0 c),
      hsum3_edge_i α α (fun i ↦ P i (Fin.last n) (Fin.last n) c),
      hsum3_edge_j β β (fun j ↦ P 0 j 0 c),
      hsum3_edge_j β α (fun j ↦ P (Fin.last n) j 0 c),
      hsum3_edge_j α β (fun j ↦ P 0 j (Fin.last n) c),
      hsum3_edge_j α α (fun j ↦ P (Fin.last n) j (Fin.last n) c),
      hsum3_corner β β β (P 0 0 0 c),
      hsum3_corner β β α (P 0 (Fin.last n) 0 c),
      hsum3_corner β α β (P (Fin.last n) 0 0 c),
      hsum3_corner β α α (P (Fin.last n) (Fin.last n) 0 c),
      hsum3_corner α β β (P 0 0 (Fin.last n) c),
      hsum3_corner α β α (P 0 (Fin.last n) (Fin.last n) c),
      hsum3_corner α α β (P (Fin.last n) 0 (Fin.last n) c),
      hsum3_corner α α α (P (Fin.last n) (Fin.last n) (Fin.last n) c)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [β]
  ring

/-- Counterexample witnessing the two omitted terms (`+ P_{i00}` in the `α_j` bracket and
`- P_{i0n}` in the `α_k` bracket) in the printed Eq. (43) of `arXiv:2512.21656v1`: for the
standard unit cube (`n = 1`, `P_{ijk} = (i, j, k)` and linear blending `α = (0, 1)`), the
printed Eq. (43) evaluates to `(0, 1, 0)` at `(i, j, k) = (1, 1, 0)` instead of `(1, 1, 0)`. -/
theorem printed_eq30_missing_terms_counterexample :
    let P : Fin 2 → Fin 2 → Fin 2 → Vec3 :=
      fun i j k ↦ mkVec3 (i : ℝ) (j : ℝ) (k : ℝ)
    let α : Fin 2 → ℝ := fun r ↦ (r : ℝ)
    let printedEq30 (i j k : Fin 2) : Vec3 :=
      P 0 j k + P i 0 k + P i j 0 - P i 0 0 - P 0 j 0 - P 0 0 k + P 0 0 0 +
      α i • (P 1 j k - P 0 j k + P 0 0 k - P 1 0 k + P 0 j 0 - P 1 j 0 - P 0 0 0 + P 1 0 0 +
        α j • (P 1 0 k - P 0 0 k + P 0 1 k - P 1 1 k + P 0 0 0 - P 0 1 0 - P 1 0 0 + P 1 1 0) +
        α k • (P 0 j 1 - P 0 j 0 + P 1 j 0 - P 1 j 1 + P 0 0 0 - P 1 0 0 - P 0 0 1 + P 1 0 1) +
        (α j * α k) • (P 0 1 0 - P 0 0 0 + P 1 0 0 + P 0 0 1 - P 1 1 0 - P 0 1 1 - P 1 0 1 +
          P 1 1 1)) +
      α j • (P i 1 k - P i 0 k + P 0 0 k - P 0 1 k - P i 1 0 + P 0 1 0 - P 0 0 0 +
        α k • (P i 1 0 - P i 0 0 + P i 0 1 - P i 1 1 + P 0 0 0 - P 0 1 0 - P 0 0 1 + P 0 1 1)) +
      α k • (P i j 1 - P i j 0 + P i 0 0 + P 0 j 0 - P 0 j 1 - P 0 0 0 + P 0 0 1)
    printedEq30 1 1 0 ≠ P 1 1 0 ∧ coonsBezierControl 1 P α 1 1 0 = P 1 1 0 := by
  intro P α printedEq30
  constructor
  · intro h
    have h0 := congrArg (fun x : Vec3 ↦ x 0) h
    norm_num [printedEq30, P, α, mkVec3_apply_zero] at h0
  · ext c
    fin_cases c <;>
      (simp only [coonsBezierControl, P, α, Fin.last, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul];
       try simp only [Fin.zero_eta, mkVec3_apply_zero];
       try simp only [Fin.mk_one, mkVec3_apply_one];
       try simp only [Fin.reduceFinMk, mkVec3_apply_two];
       norm_num)

/-- Partial derivative with respect to `u` of a degree-`(n + 1, n + 1, n + 1)` Bézier volume
(Eq. (47a)). -/
theorem hasDerivAt_evalBezierVol_u (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3) (u v w : ℝ) :
    HasDerivAt (fun x ↦ evalBezierVol (n + 1) P x v w)
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
        (bernsteinEval n i u * bernsteinEval (n + 1) j v * bernsteinEval (n + 1) k w *
          ((n + 1 : ℕ) : ℝ)) • (P i.succ j k - P i.castSucc j k)) u := by
  rw [hasDerivAt_piLp_iff_vol]
  intro c
  have hfun : (fun x ↦ evalBezierVol (n + 1) P x v w c) =
      evalCurve (n + 1) (fun i ↦ ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
        bernsteinEval (n + 1) j v * bernsteinEval (n + 1) k w * P i j k c) := by
    ext x
    simp only [evalBezierVol_apply, evalVol_def, evalCurve_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  convert hasDerivAt_evalCurve_succ n
    (fun i ↦ ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
      bernsteinEval (n + 1) j v * bernsteinEval (n + 1) k w * P i j k c) u using 1
  simp only [vec3_sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Partial derivative with respect to `v` of a degree-`(n + 1, n + 1, n + 1)` Bézier volume
(Eq. (47b)). -/
theorem hasDerivAt_evalBezierVol_v (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3) (u v w : ℝ) :
    HasDerivAt (fun y ↦ evalBezierVol (n + 1) P u y w)
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 1), ∑ k : Fin (n + 2),
        (bernsteinEval (n + 1) i u * bernsteinEval n j v * bernsteinEval (n + 1) k w *
          ((n + 1 : ℕ) : ℝ)) • (P i j.succ k - P i j.castSucc k)) v := by
  rw [hasDerivAt_piLp_iff_vol]
  intro c
  have hfun : (fun y ↦ evalBezierVol (n + 1) P u y w c) =
      evalCurve (n + 1) (fun j ↦ ∑ i : Fin (n + 2), ∑ k : Fin (n + 2),
        bernsteinEval (n + 1) i u * bernsteinEval (n + 1) k w * P i j k c) := by
    ext y
    simp only [evalBezierVol_apply, evalVol_def, evalCurve_def, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  convert hasDerivAt_evalCurve_succ n
    (fun j ↦ ∑ i : Fin (n + 2), ∑ k : Fin (n + 2),
      bernsteinEval (n + 1) i u * bernsteinEval (n + 1) k w * P i j k c) v using 1
  simp only [vec3_sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Partial derivative with respect to `w` of a degree-`(n + 1, n + 1, n + 1)` Bézier volume
(Eq. (47c)). -/
theorem hasDerivAt_evalBezierVol_w (n : ℕ)
    (P : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Vec3) (u v w : ℝ) :
    HasDerivAt (fun z ↦ evalBezierVol (n + 1) P u v z)
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ k : Fin (n + 1),
        (bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v * bernsteinEval n k w *
          ((n + 1 : ℕ) : ℝ)) • (P i j k.succ - P i j k.castSucc)) w := by
  rw [hasDerivAt_piLp_iff_vol]
  intro c
  have hfun : (fun z ↦ evalBezierVol (n + 1) P u v z c) =
      evalCurve (n + 1) (fun k ↦ ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v * P i j k c) := by
    ext z
    simp only [evalBezierVol_apply, evalVol_def, evalCurve_def, smul_eq_mul, Finset.mul_sum]
    have hswap : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
        P i j k c * bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v *
          bernsteinEval (n + 1) k z) =
        ∑ k : Fin (n + 2), ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          bernsteinEval (n + 1) k z *
            (bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v * P i j k c) := by
      have h1 : ∀ i : Fin (n + 2),
          (∑ j : Fin (n + 2), ∑ k : Fin (n + 2),
            P i j k c * bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v *
              bernsteinEval (n + 1) k z) =
          ∑ k : Fin (n + 2), ∑ j : Fin (n + 2),
            P i j k c * bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v *
              bernsteinEval (n + 1) k z := fun i ↦ Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    exact hswap
  rw [hfun]
  convert hasDerivAt_evalCurve_succ n
    (fun k ↦ ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v * P i j k c) w using 1
  simp only [vec3_sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have h1 : ∀ i : Fin (n + 2),
      (∑ j : Fin (n + 2), ∑ k : Fin (n + 1),
        bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v * bernsteinEval n k w *
          ((n + 1 : ℕ) : ℝ) * (P i j k.succ c - P i j k.castSucc c)) =
      ∑ k : Fin (n + 1), ∑ j : Fin (n + 2),
        bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v * bernsteinEval n k w *
          ((n + 1 : ℕ) : ℝ) * (P i j k.succ c - P i j k.castSucc c) := fun i ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Partial derivative with respect to `u` of a mixed-degree `(n₁ + 1, d₂, d₃)` Bézier volume. -/
theorem hasDerivAt_evalBezierVolMixed_u (n₁ d₂ d₃ : ℕ)
    (P : Fin (n₁ + 2) → Fin (d₂ + 1) → Fin (d₃ + 1) → Vec3) (u v w : ℝ) :
    HasDerivAt (fun x ↦ evalBezierVolMixed (n₁ + 1) d₂ d₃ P x v w)
      (∑ i : Fin (n₁ + 1), ∑ j : Fin (d₂ + 1), ∑ k : Fin (d₃ + 1),
        (bernsteinEval n₁ i u * bernsteinEval d₂ j v * bernsteinEval d₃ k w *
          ((n₁ + 1 : ℕ) : ℝ)) • (P i.succ j k - P i.castSucc j k)) u := by
  rw [hasDerivAt_piLp_iff_vol]
  intro c
  have hfun : (fun x ↦ evalBezierVolMixed (n₁ + 1) d₂ d₃ P x v w c) =
      evalCurve (n₁ + 1) (fun i ↦ ∑ j : Fin (d₂ + 1), ∑ k : Fin (d₃ + 1),
        bernsteinEval d₂ j v * bernsteinEval d₃ k w * P i j k c) := by
    ext x
    simp only [evalBezierVolMixed_apply, evalVol_def, evalCurve_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  convert hasDerivAt_evalCurve_succ n₁
    (fun i ↦ ∑ j : Fin (d₂ + 1), ∑ k : Fin (d₃ + 1),
      bernsteinEval d₂ j v * bernsteinEval d₃ k w * P i j k c) u using 1
  simp only [vec3_sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Partial derivative with respect to `v` of a mixed-degree `(d₁, n₂ + 1, d₃)` Bézier volume. -/
theorem hasDerivAt_evalBezierVolMixed_v (d₁ n₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (n₂ + 2) → Fin (d₃ + 1) → Vec3) (u v w : ℝ) :
    HasDerivAt (fun y ↦ evalBezierVolMixed d₁ (n₂ + 1) d₃ P u y w)
      (∑ i : Fin (d₁ + 1), ∑ j : Fin (n₂ + 1), ∑ k : Fin (d₃ + 1),
        (bernsteinEval d₁ i u * bernsteinEval n₂ j v * bernsteinEval d₃ k w *
          ((n₂ + 1 : ℕ) : ℝ)) • (P i j.succ k - P i j.castSucc k)) v := by
  rw [hasDerivAt_piLp_iff_vol]
  intro c
  have hfun : (fun y ↦ evalBezierVolMixed d₁ (n₂ + 1) d₃ P u y w c) =
      evalCurve (n₂ + 1) (fun j ↦ ∑ i : Fin (d₁ + 1), ∑ k : Fin (d₃ + 1),
        bernsteinEval d₁ i u * bernsteinEval d₃ k w * P i j k c) := by
    ext y
    simp only [evalBezierVolMixed_apply, evalVol_def, evalCurve_def, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  convert hasDerivAt_evalCurve_succ n₂
    (fun j ↦ ∑ i : Fin (d₁ + 1), ∑ k : Fin (d₃ + 1),
      bernsteinEval d₁ i u * bernsteinEval d₃ k w * P i j k c) v using 1
  simp only [vec3_sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Partial derivative with respect to `w` of a mixed-degree `(d₁, d₂, n₃ + 1)` Bézier volume. -/
theorem hasDerivAt_evalBezierVolMixed_w (d₁ d₂ n₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (n₃ + 2) → Vec3) (u v w : ℝ) :
    HasDerivAt (fun z ↦ evalBezierVolMixed d₁ d₂ (n₃ + 1) P u v z)
      (∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), ∑ k : Fin (n₃ + 1),
        (bernsteinEval d₁ i u * bernsteinEval d₂ j v * bernsteinEval n₃ k w *
          ((n₃ + 1 : ℕ) : ℝ)) • (P i j k.succ - P i j k.castSucc)) w := by
  rw [hasDerivAt_piLp_iff_vol]
  intro c
  have hfun : (fun z ↦ evalBezierVolMixed d₁ d₂ (n₃ + 1) P u v z c) =
      evalCurve (n₃ + 1) (fun k ↦ ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
        bernsteinEval d₁ i u * bernsteinEval d₂ j v * P i j k c) := by
    ext z
    simp only [evalBezierVolMixed_apply, evalVol_def, evalCurve_def, smul_eq_mul, Finset.mul_sum]
    have hswap : (∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), ∑ k : Fin (n₃ + 2),
        P i j k c * bernsteinEval d₁ i u * bernsteinEval d₂ j v *
          bernsteinEval (n₃ + 1) k z) =
        ∑ k : Fin (n₃ + 2), ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
          bernsteinEval (n₃ + 1) k z *
            (bernsteinEval d₁ i u * bernsteinEval d₂ j v * P i j k c) := by
      have h1 : ∀ i : Fin (d₁ + 1),
          (∑ j : Fin (d₂ + 1), ∑ k : Fin (n₃ + 2),
            P i j k c * bernsteinEval d₁ i u * bernsteinEval d₂ j v *
              bernsteinEval (n₃ + 1) k z) =
          ∑ k : Fin (n₃ + 2), ∑ j : Fin (d₂ + 1),
            P i j k c * bernsteinEval d₁ i u * bernsteinEval d₂ j v *
              bernsteinEval (n₃ + 1) k z := fun i ↦ Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    exact hswap
  rw [hfun]
  convert hasDerivAt_evalCurve_succ n₃
    (fun k ↦ ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
      bernsteinEval d₁ i u * bernsteinEval d₂ j v * P i j k c) w using 1
  simp only [vec3_sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have h1 : ∀ i : Fin (d₁ + 1),
      (∑ j : Fin (d₂ + 1), ∑ k : Fin (n₃ + 1),
        bernsteinEval d₁ i u * bernsteinEval d₂ j v * bernsteinEval n₃ k w *
          ((n₃ + 1 : ℕ) : ℝ) * (P i j k.succ c - P i j k.castSucc c)) =
      ∑ k : Fin (n₃ + 1), ∑ j : Fin (d₂ + 1),
        bernsteinEval d₁ i u * bernsteinEval d₂ j v * bernsteinEval n₃ k w *
          ((n₃ + 1 : ℕ) : ℝ) * (P i j k.succ c - P i j k.castSucc c) := fun i ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2512_21656
