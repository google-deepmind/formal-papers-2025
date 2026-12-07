module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhay Benmoussa, "Normal Ordering and
   Bessel Numbers with Integral Operators", arXiv:2511.09817, https://arxiv.org/abs/2511.09817v2.
   Original paper copyright (c) 2025-2026 Abdelhay Benmoussa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BesselNumber.Basic
public import PaperLib.RingTheory.WeylAlgebra.QWeylAlgebra.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Volterra Normal Ordering and Mansour–Schork Algebras

This module defines the shared mathematical objects used across the formalization of
Abdelhay Benmoussa, *Normal Ordering and Bessel Numbers with Integral Operators*
(`arXiv:2511.09817`), strictly inside `namespace Papers.arxiv_2511_09817`:

- Function-level definite Volterra integral operator `volterraIntegral`, coordinate multiplication
  `mulCoord`, and the recursive coordinate-weighted simplex integral `iteratedCoordSimplex`.
- Continuous-function endomorphisms `volterraEnd` ($I$) and `mulXEnd` ($x$) in
  `Module.End 𝕜 C(ℝ, 𝕜)` for `[RCLike 𝕜]`.
- Mansour–Schork generalized Stirling numbers `mansourSchork` ($\mathfrak{S}_{s; h}(n, k)$),
  Mansour–Schork operator pairs `IsMansourSchorkPair`, and the universal algebra
  `MansourSchorkAlgebra R s h` ($\mathscr{A}_{s; h}$) with canonical generators `U` and `V`.
-/

namespace Papers.arxiv_2511_09817

public section

section VolterraOperators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The definite Volterra integral operator `I` acting on functions `f : ℝ → 𝕜`, sending `x` to
`∫ t in (0 : ℝ)..x, f t` with respect to Lebesgue measure. -/
noncomputable def volterraIntegral (f : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  ∫ t in (0 : ℝ)..x, f t

/-- Definitional unfolding lemma for `volterraIntegral`. -/
theorem volterraIntegral_def (f : ℝ → 𝕜) (x : ℝ) :
    volterraIntegral f x = ∫ t in (0 : ℝ)..x, f t := by
  rfl

/-- At the origin `x = 0`, the definite Volterra integral of any function vanishes. -/
@[simp, grind =]
theorem volterraIntegral_zero_right (f : ℝ → 𝕜) : volterraIntegral f 0 = 0 :=
  intervalIntegral.integral_same

/-- The definite Volterra integral of the identically zero function vanishes everywhere. -/
@[simp, grind =]
theorem volterraIntegral_zero (x : ℝ) : volterraIntegral (0 : ℝ → 𝕜) x = 0 :=
  intervalIntegral.integral_zero

/-- Pointwise agreement on the unordered interval `Set.uIcc 0 x` implies equality of definite
Volterra integrals at `x`. -/
theorem volterraIntegral_congr {f g : ℝ → 𝕜} {x : ℝ} (h : Set.EqOn f g (Set.uIcc 0 x)) :
    volterraIntegral f x = volterraIntegral g x :=
  intervalIntegral.integral_congr h

/-- Additivity of `volterraIntegral` for interval-integrable functions on `0..x`. -/
theorem volterraIntegral_add {f g : ℝ → 𝕜} {x : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 x)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 x) :
    volterraIntegral (f + g) x = volterraIntegral f x + volterraIntegral g x :=
  intervalIntegral.integral_add hf hg

/-- Scalar linearity of `volterraIntegral` on `ℝ → 𝕜`. -/
theorem volterraIntegral_smul (c : 𝕜) (f : ℝ → 𝕜) (x : ℝ) :
    volterraIntegral (c • f) x = c * volterraIntegral f x := by
  simp [volterraIntegral_def]

/-- The definite Volterra integral of a continuous function `f : ℝ → 𝕜` is continuous on `ℝ`. -/
theorem continuous_volterraIntegral {f : ℝ → 𝕜} (hf : Continuous f) :
    Continuous (volterraIntegral f) :=
  (intervalIntegral.differentiable_integral_of_continuous hf).continuous

/-- Coordinate multiplication operator acting on functions `f : ℝ → 𝕜`, sending `x` to
`(x : 𝕜) * f x`. -/
def mulCoord (f : ℝ → 𝕜) (x : ℝ) : 𝕜 :=
  (x : 𝕜) * f x

/-- Function-level unfolding lemma for `mulCoord`. -/
theorem mulCoord_def (f : ℝ → 𝕜) : mulCoord f = fun (x : ℝ) ↦ (x : 𝕜) * f x := by
  rfl

/-- Pointwise evaluation of `mulCoord`. -/
@[simp, grind =]
theorem mulCoord_apply (f : ℝ → 𝕜) (x : ℝ) : mulCoord f x = (x : 𝕜) * f x := by
  rfl

/-- The `m`-fold iterate of `mulCoord` multiplies `f x` by `(x : 𝕜) ^ m`. -/
@[simp, grind =]
theorem mulCoord_iterate_apply (m : ℕ) (f : ℝ → 𝕜) (x : ℝ) :
    (mulCoord^[m] f) x = (x : 𝕜) ^ m * f x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', mulCoord_apply, ih, pow_succ', mul_assoc]

/-- Iterated coordinate-weighted integral over the simplex between `t` and `x`, defined recursively
by `iteratedCoordSimplex 0 t x = 1` and
`iteratedCoordSimplex (m + 1) t x = ∫ u in t..x, u * iteratedCoordSimplex m t u`. -/
noncomputable def iteratedCoordSimplex : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | m + 1, t, x => ∫ u in t..x, u * iteratedCoordSimplex m t u

/-- Definitional unfolding lemma for `iteratedCoordSimplex`. -/
theorem iteratedCoordSimplex_def (m : ℕ) (t x : ℝ) :
    iteratedCoordSimplex m t x =
      match m with
      | 0 => 1
      | m + 1 => ∫ u in t..x, u * iteratedCoordSimplex m t u := by
  cases m <;> rfl

/-- Base case `m = 0` of `iteratedCoordSimplex`. -/
@[simp, grind =]
theorem iteratedCoordSimplex_zero (t x : ℝ) : iteratedCoordSimplex 0 t x = 1 := by
  rfl

/-- Recursive step of `iteratedCoordSimplex` at `m + 1`. -/
@[simp, grind =]
theorem iteratedCoordSimplex_succ (m : ℕ) (t x : ℝ) :
    iteratedCoordSimplex (m + 1) t x = ∫ u in t..x, u * iteratedCoordSimplex m t u := by
  rfl

end VolterraOperators

section VolterraEndomorphisms

/-- The definite Volterra integral operator `I` as a `𝕜`-linear endomorphism of `C(ℝ, 𝕜)`,
mapping `f` to `x ↦ ∫ t in (0 : ℝ)..x, f t`. -/
noncomputable def volterraEnd (𝕜 : Type*) [RCLike 𝕜] : Module.End 𝕜 C(ℝ, 𝕜) where
  toFun f :=
    { toFun := volterraIntegral f
      continuous_toFun := continuous_volterraIntegral f.continuous }
  map_add' f g := by
    ext x
    exact volterraIntegral_add
      (f.continuous.intervalIntegrable 0 x) (g.continuous.intervalIntegrable 0 x)
  map_smul' c f := by
    ext x
    simpa using volterraIntegral_smul c f x

/-- The coordinate multiplication operator `x` as a `𝕜`-linear endomorphism of `C(ℝ, 𝕜)`,
mapping `f` to `x ↦ (x : 𝕜) * f x`. -/
def mulXEnd (𝕜 : Type*) [RCLike 𝕜] : Module.End 𝕜 C(ℝ, 𝕜) where
  toFun f :=
    { toFun := mulCoord f
      continuous_toFun := RCLike.continuous_ofReal.mul f.continuous }
  map_add' f g := by
    ext x
    exact mul_add (x : 𝕜) (f x) (g x)
  map_smul' c f := by
    ext x
    exact mul_left_comm (x : 𝕜) c (f x)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Coercion-level unfolding of `volterraEnd` to `volterraIntegral`. -/
theorem volterraEnd_def (f : C(ℝ, 𝕜)) :
    ⇑(volterraEnd 𝕜 f) = volterraIntegral ⇑f := by
  rfl

/-- Pointwise evaluation of `volterraEnd`. -/
@[simp, grind =]
theorem volterraEnd_apply (f : C(ℝ, 𝕜)) (x : ℝ) :
    (volterraEnd 𝕜 f) x = ∫ t in (0 : ℝ)..x, f t := by
  rfl

/-- Coercion-level unfolding of `mulXEnd` to `mulCoord`. -/
theorem mulXEnd_def (f : C(ℝ, 𝕜)) :
    ⇑(mulXEnd 𝕜 f) = mulCoord ⇑f := by
  rfl

/-- Pointwise evaluation of `mulXEnd`. -/
@[simp, grind =]
theorem mulXEnd_apply (f : C(ℝ, 𝕜)) (x : ℝ) :
    (mulXEnd 𝕜 f) x = (x : 𝕜) * f x := by
  rfl

end VolterraEndomorphisms

open PaperLib (IsQWeylPair isQWeylPair_iff QWeylAlgebra)

section MansourSchorkDefs

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The Mansour–Schork generalized Stirling numbers $\mathfrak{S}_{s; h}(n, k)$ over a commutative
ring `R` (`[CommRing R]`), parameterized by `s : ℕ` and `h : R`, defined recursively by boundary
conditions $\mathfrak{S}_{s; h}(0, 0) = 1$, $\mathfrak{S}_{s; h}(0, k + 1) = 0$,
$\mathfrak{S}_{s; h}(n + 1, 0) = 0$, and the triangular recurrence
$\mathfrak{S}_{s; h}(n + 1, k + 1) = \mathfrak{S}_{s; h}(n, k) +
h ((k + 1) + s (n - (k + 1))) \mathfrak{S}_{s; h}(n, k + 1)$. -/
def mansourSchork (s : ℕ) (h : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    mansourSchork s h n k +
      h * ((k + 1 : R) + (s : R) * ((n : R) - (k + 1 : R))) * mansourSchork s h n (k + 1)

/-- Pattern-matching characterization of `mansourSchork` over `[CommRing R]`. -/
theorem mansourSchork_def (s : ℕ) (h : R) (n k : ℕ) :
    mansourSchork s h n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        mansourSchork s h n k +
          h * ((k + 1 : R) + (s : R) * ((n : R) - (k + 1 : R))) *
            mansourSchork s h n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Origin value $\mathfrak{S}_{s; h}(0, 0) = 1$ over `[CommRing R]`. -/
theorem mansourSchork_zero_zero (s : ℕ) (h : R) :
    mansourSchork s h 0 0 = 1 := by
  rfl

/-- Top-row vanishing $\mathfrak{S}_{s; h}(0, k + 1) = 0$ over `[CommRing R]`. -/
@[simp, grind =]
theorem mansourSchork_zero_succ (s : ℕ) (h : R) (k : ℕ) :
    mansourSchork s h 0 (k + 1) = 0 := by
  rfl

/-- Left-column vanishing $\mathfrak{S}_{s; h}(n + 1, 0) = 0$ over `[CommRing R]`. -/
@[simp, grind =]
theorem mansourSchork_succ_zero (s : ℕ) (h : R) (n : ℕ) :
    mansourSchork s h (n + 1) 0 = 0 := by
  rfl

/-- Defining two-term triangular recurrence for `mansourSchork` at `(n + 1, k + 1)` over
`[CommRing R]`. -/
theorem mansourSchork_succ_succ (s : ℕ) (h : R) (n k : ℕ) :
    mansourSchork s h (n + 1) (k + 1) =
      mansourSchork s h n k +
        h * ((k + 1 : R) + (s : R) * ((n : R) - (k + 1 : R))) *
          mansourSchork s h n (k + 1) := by
  rfl

/-- Two elements `u` and `v` in an `R`-algebra `A` (`[CommRing R] [Ring A] [Algebra R A]`) form a
*Mansour–Schork pair* of parameters `s : ℕ` and `h : R` if $u v - v u = h \cdot u^s$, realized as
the canonical generalized $q$-Weyl pair `IsQWeylPair (1 : R) (-h) s u v`. -/
abbrev IsMansourSchorkPair (s : ℕ) (h : R) (u v : A) : Prop :=
  IsQWeylPair (1 : R) (-h) s u v

/-- Definitional equality relating `IsMansourSchorkPair` to `IsQWeylPair`. -/
theorem isMansourSchorkPair_def (s : ℕ) (h : R) (u v : A) :
    IsMansourSchorkPair s h u v = IsQWeylPair (1 : R) (-h) s u v := by
  rfl

/-- Unfolding equivalence characterizing `IsMansourSchorkPair s h u v` by $u v - v u = h \cdot u^s$
in an `R`-algebra `A`. -/
theorem isMansourSchorkPair_iff {s : ℕ} {h : R} {u v : A} :
    IsMansourSchorkPair s h u v ↔ u * v - v * u = h • u ^ s := by
  rw [isMansourSchorkPair_def, isQWeylPair_iff, one_smul, neg_smul, ← sub_eq_add_neg,
    eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]

end MansourSchorkDefs

/-- The universal Mansour–Schork algebra $\mathscr{A}_{s; h}$ over a commutative ring `R`
(`[CommRing R]`) with parameters `s : ℕ` and `h : R`, realized as the canonical generalized
$q$-Weyl algebra `QWeylAlgebra R 1 (-h) s` ($V U = U V - h U^s$, i.e., $U V - V U = h U^s$). -/
abbrev MansourSchorkAlgebra (R : Type*) [CommRing R] (s : ℕ) (h : R) : Type _ :=
  QWeylAlgebra R 1 (-h) s

namespace MansourSchorkAlgebra

/-- The first canonical generator $U \in \mathscr{A}_{s; h}$ over `[CommRing R]`, corresponding to
`QWeylAlgebra.X R 1 (-h) s`. -/
abbrev U (R : Type*) [CommRing R] (s : ℕ) (h : R) : MansourSchorkAlgebra R s h :=
  QWeylAlgebra.X R 1 (-h) s

/-- Definitional equality for `MansourSchorkAlgebra.U` over `[CommRing R]`. -/
theorem U_def (R : Type*) [CommRing R] (s : ℕ) (h : R) :
    U R s h = QWeylAlgebra.X R 1 (-h) s :=
  rfl

/-- The second canonical generator $V \in \mathscr{A}_{s; h}$ over `[CommRing R]`, corresponding to
`QWeylAlgebra.D R 1 (-h) s`. -/
abbrev V (R : Type*) [CommRing R] (s : ℕ) (h : R) : MansourSchorkAlgebra R s h :=
  QWeylAlgebra.D R 1 (-h) s

/-- Definitional equality for `MansourSchorkAlgebra.V` over `[CommRing R]`. -/
theorem V_def (R : Type*) [CommRing R] (s : ℕ) (h : R) :
    V R s h = QWeylAlgebra.D R 1 (-h) s :=
  rfl

end MansourSchorkAlgebra

end

end Papers.arxiv_2511_09817
