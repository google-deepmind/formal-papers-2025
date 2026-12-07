module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kołaczek, Vladimir Müller, "Real
   linear operators and numerical ranges", arXiv:2508.04347 (v1),
   https://arxiv.org/abs/2508.04347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Basic Structure and Duality of Real Linear Operators

This module formalizes Section 2 of Damian Kołaczek and Vladimir Müller, *Real linear operators
and numerical ranges* (`arXiv:2508.04347v1`), covering automatic `ℝ`-linearity of continuous
additive maps between complex normed spaces, the unique canonical decomposition of a continuous
real-linear operator into complex-linear and complex-antilinear parts, the Banach-space dual
operator `Φ^* = T^* + A^*`, and the real-dual correspondence.

## Main declarations

* `Papers.«arxiv-2508.04347».real_smul_of_continuous_add`: every continuous additive map between
  complex normed spaces commutes with real scalar multiplication.
* `Papers.«arxiv-2508.04347».existsUnique_linear_add_antilinear`: unique decomposition
  `Φ = T + A` into a continuous `ℂ`-linear operator `T` and a continuous `ℂ`-antilinear
  operator `A`.
* `Papers.«arxiv-2508.04347».linearDual`, `Papers.«arxiv-2508.04347».antilinearDual`,
  `Papers.«arxiv-2508.04347».realDual`: dual operators on `StrongDual ℂ` and their norm and
  pairing identities.
* `Papers.«arxiv-2508.04347».realDual_add`, `Papers.«arxiv-2508.04347».realDual_comp`:
  additivity and contravariant functoriality `(Ψ ∘ Φ)^* = Φ^* ∘ Ψ^*`.
* `Papers.«arxiv-2508.04347».realFunctionalEquiv`,
  `Papers.«arxiv-2508.04347».realFunctionalEquiv_comp_realDual`: isometric isomorphism
  `η_X : StrongDual ℂ X ≃ₗᵢ[ℝ] StrongDual ℝ X` intertwining `Φ^*` and `Φ_r^*`.
* `Papers.«arxiv-2508.04347».isClosed_range_realDual_iff`,
  `Papers.«arxiv-2508.04347».injective_realDual_iff_denseRange`,
  `Papers.«arxiv-2508.04347».denseRange_weakDual_realDual_iff_injective`: closed range, dense
  range, and weak*-dense range characterizations for `Φ^*`.

## Source correspondence

* `main.tex` (`arXiv:2508.04347v1`, Section 2):
  - Theorem 2.1: `real_smul_of_continuous_add`, `continuousRealLinearOfContinuousAdd`.
  - Theorem 2.2: `existsUnique_linear_add_antilinear`.
  - Dual definitions & eq. (2.1): `linearDual`, `antilinearDual`, `realDual`, `re_realDual_apply`,
    `norm_realDual`.
  - Proposition 2.3: `realDual_add`.
  - Proposition 2.4: `realDual_comp`.
  - Remark 2.5 (`main.tex:211-236`): `realFunctionalEquiv`, `realFunctionalEquiv_comp_realDual`.
  - Proposition 2.6 (`main.tex:240-247`): `isClosed_range_realDual_iff`,
    `injective_realDual_iff_denseRange`, `denseRange_weakDual_realDual_iff_injective`.
-/

public section

namespace Papers.arxiv_2508_04347

open Filter Function Metric Set Topology
open scoped ComplexConjugate

/-! ### Theorem 2.1: Continuous additive mappings are real linear -/

section ContinuityAdd

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- **Theorem 2.1**: Every continuous additive mapping `Φ : X → Y` between complex normed spaces
satisfies `Φ (t • x) = t • Φ x` for all `x : X` and `t : ℝ`. -/
theorem real_smul_of_continuous_add {Φ : X → Y} (hcont : Continuous Φ)
    (hadd : ∀ x y : X, Φ (x + y) = Φ x + Φ y) (x : X) (t : ℝ) :
    Φ (t • x) = t • Φ x := by
  let f : X →+ Y := AddMonoidHom.mk' Φ hadd
  have hrat : ∀ q : ℚ, f ((q : ℝ) • x) = (q : ℝ) • f x := by
    intro q
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have h1 : (q.den : ℝ) • f ((q : ℝ) • x) = f (q.den • ((q : ℝ) • x)) := by
      rw [Nat.cast_smul_eq_nsmul, map_nsmul]
    have h2 : q.den • ((q : ℝ) • x) = q.num • x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Rat.cast_natCast, ← Rat.cast_mul,
        Rat.den_mul_eq_num, Rat.cast_intCast, Int.cast_smul_eq_zsmul ℝ]
    have h3 : (q.den : ℝ) • ((q : ℝ) • f x) = q.num • f x := by
      rw [smul_smul, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num,
        Rat.cast_intCast, Int.cast_smul_eq_zsmul ℝ]
    have heq : (q.den : ℝ) • f ((q : ℝ) • x) = (q.den : ℝ) • ((q : ℝ) • f x) := by
      rw [h1, h2, map_zsmul, h3]
    have hinv := congrArg ((q.den : ℝ)⁻¹ • ·) heq
    simpa [smul_smul, hden] using hinv
  have hc1 : Continuous (fun r : ℝ ↦ f (r • x)) :=
    hcont.comp (continuous_id.smul continuous_const)
  have hc2 : Continuous (fun r : ℝ ↦ r • f x) :=
    continuous_id.smul continuous_const
  exact congrFun (Rat.denseRange_cast.equalizer hc1 hc2 (funext hrat)) t

/-- Bundle a continuous additive mapping `Φ : X → Y` between complex normed spaces as a
continuous `ℝ`-linear operator `X →L[ℝ] Y`. -/
noncomputable def continuousRealLinearOfContinuousAdd {Φ : X → Y} (hcont : Continuous Φ)
    (hadd : ∀ x y : X, Φ (x + y) = Φ x + Φ y) : X →L[ℝ] Y where
  toFun := Φ
  map_add' := hadd
  map_smul' t x := real_smul_of_continuous_add hcont hadd x t
  cont := hcont

@[simp]
theorem continuousRealLinearOfContinuousAdd_apply {Φ : X → Y} (hcont : Continuous Φ)
    (hadd : ∀ x y : X, Φ (x + y) = Φ x + Φ y) (x : X) :
    continuousRealLinearOfContinuousAdd hcont hadd x = Φ x := by rfl

end ContinuityAdd

/-! ### Theorem 2.2: Canonical linear / antilinear decomposition -/

section Decomposition

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- View a continuous complex-antilinear operator `A : X →L⋆[ℂ] Y` as a continuous real-linear
operator `X →L[ℝ] Y`. -/
@[expose] noncomputable def antilinearToReal (A : X →L⋆[ℂ] Y) : X →L[ℝ] Y where
  toFun := A
  map_add' := map_add A
  map_smul' r x := by
    change A ((r : ℂ) • x) = (r : ℂ) • A x
    rw [map_smulₛₗ, Complex.conj_ofReal]
  cont := A.continuous

@[simp]
theorem antilinearToReal_apply (A : X →L⋆[ℂ] Y) (x : X) :
    antilinearToReal A x = A x := by rfl

@[simp]
theorem norm_antilinearToReal (A : X →L⋆[ℂ] Y) :
    ‖antilinearToReal A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    exact A.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (antilinearToReal A)) fun x ↦ ?_
    exact (antilinearToReal A).le_opNorm x

/-- Every continuous real-linear operator `Φ : X →L[ℝ] Y` decomposes as the sum of its
complex-linear part `Φ.complexLinearPart` and its complex-antilinear part
`Φ.complexAntilinearPart`. -/
theorem eq_complexLinearPart_add_complexAntilinearPart (Φ : X →L[ℝ] Y) :
    Φ = Φ.complexLinearPart.restrictScalars ℝ + antilinearToReal Φ.complexAntilinearPart := by
  ext x
  exact (Φ.complexLinearPart_add_complexAntilinearPart_apply x).symm

/-- **Theorem 2.2**: Every continuous real-linear operator `Φ : X →L[ℝ] Y` between complex
normed spaces admits a unique decomposition `Φ = T + A` with `T : X →L[ℂ] Y` continuous
`ℂ`-linear and `A : X →L⋆[ℂ] Y` continuous `ℂ`-antilinear. -/
theorem existsUnique_linear_add_antilinear (Φ : X →L[ℝ] Y) :
    ∃! p : (X →L[ℂ] Y) × (X →L⋆[ℂ] Y),
      Φ = p.1.restrictScalars ℝ + antilinearToReal p.2 := by
  refine ⟨(Φ.complexLinearPart, Φ.complexAntilinearPart),
    eq_complexLinearPart_add_complexAntilinearPart Φ, ?_⟩
  rintro ⟨T, A⟩ hΦ
  have h1 : Φ.complexLinearPart = T := by
    rw [hΦ, ContinuousLinearMap.complexLinearPart_add,
      ContinuousLinearMap.complexLinearPart_restrictScalars]
    ext x
    simp [ContinuousLinearMap.complexLinearPart_apply, map_smulₛₗ, Complex.conj_I,
      smul_smul, Complex.I_mul_I]
  have h2 : Φ.complexAntilinearPart = A := by
    rw [hΦ, ContinuousLinearMap.complexAntilinearPart_add,
      ContinuousLinearMap.complexAntilinearPart_restrictScalars, zero_add]
    ext x
    simp only [ContinuousLinearMap.complexAntilinearPart_apply, antilinearToReal_apply,
      map_smulₛₗ, Complex.conj_I, neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_neg]
    rw [one_smul, ← two_smul ℝ, smul_smul]
    norm_num
  exact Prod.ext h1.symm h2.symm

end Decomposition

/-! ### Dual operators on Banach spaces (Propositions 2.3 and 2.4) -/

section DualOperators

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The Banach-space dual `T^* : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X` of a continuous complex
linear operator `T : X →L[ℂ] Y`, defined by `(T^* y^*) x = y^* (T x)`. -/
noncomputable def linearDual (T : X →L[ℂ] Y) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X :=
  ContinuousLinearMap.precomp ℂ T

@[simp]
theorem linearDual_apply (T : X →L[ℂ] Y) (y' : StrongDual ℂ Y) (x : X) :
    linearDual T y' x = y' (T x) := by rfl

/-- The Banach-space antilinear dual `A^* : StrongDual ℂ Y →L⋆[ℂ] StrongDual ℂ X` of a continuous
antilinear operator `A : X →L⋆[ℂ] Y`, defined by `(A^* y^*) x = conj (y^* (A x))`. -/
noncomputable def antilinearDual (A : X →L⋆[ℂ] Y) : StrongDual ℂ Y →L⋆[ℂ] StrongDual ℂ X :=
  let toFun' (y' : StrongDual ℂ Y) : StrongDual ℂ X :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ conj (y' (A x))
        map_add' := fun x₁ x₂ ↦ by simp [map_add]
        map_smul' := fun c x ↦ by
          simp only [map_smulₛₗ, smul_eq_mul, map_mul, RingHom.id_apply,
            starRingEnd_self_apply] }
      (‖y'‖ * ‖A‖)
      (fun x ↦ by
        change ‖conj (y' (A x))‖ ≤ ‖y'‖ * ‖A‖ * ‖x‖
        rw [RCLike.norm_conj]
        calc ‖y' (A x)‖ ≤ ‖y'‖ * ‖A x‖ := y'.le_opNorm (A x)
          _ ≤ ‖y'‖ * (‖A‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg y')
          _ = ‖y'‖ * ‖A‖ * ‖x‖ := by ring)
  LinearMap.mkContinuous
    { toFun := toFun'
      map_add' := fun y₁' y₂' ↦ by ext x; simp [toFun', map_add]
      map_smul' := fun c y' ↦ by ext x; simp [toFun', map_mul] }
    ‖A‖
    (fun y' ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      change ‖toFun' y' x‖ ≤ ‖A‖ * ‖y'‖ * ‖x‖
      dsimp only [toFun']
      rw [LinearMap.mkContinuous_apply]
      change ‖conj (y' (A x))‖ ≤ ‖A‖ * ‖y'‖ * ‖x‖
      rw [RCLike.norm_conj]
      calc ‖y' (A x)‖ ≤ ‖y'‖ * ‖A x‖ := y'.le_opNorm (A x)
        _ ≤ ‖y'‖ * (‖A‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg y')
        _ = ‖A‖ * ‖y'‖ * ‖x‖ := by ring)

@[simp]
theorem antilinearDual_apply (A : X →L⋆[ℂ] Y) (y' : StrongDual ℂ Y) (x : X) :
    antilinearDual A y' x = conj (y' (A x)) := by
  simp [antilinearDual]

/-- The Banach-space dual `Φ^* : StrongDual ℂ Y →L[ℝ] StrongDual ℂ X` of a continuous real-linear
operator `Φ = T + A`, defined by `Φ^* = T^* + A^*`. -/
noncomputable def realDual (Φ : X →L[ℝ] Y) : StrongDual ℂ Y →L[ℝ] StrongDual ℂ X :=
  (linearDual Φ.complexLinearPart).restrictScalars ℝ +
    antilinearToReal (antilinearDual Φ.complexAntilinearPart)

theorem realDual_apply (Φ : X →L[ℝ] Y) (y' : StrongDual ℂ Y) (x : X) :
    realDual Φ y' x = y' (Φ.complexLinearPart x) + conj (y' (Φ.complexAntilinearPart x)) := by
  simp [realDual]

/-- Fundamental duality pairing identity: `Re ⟨x, Φ^* y^*⟩ = Re ⟨Φ x, y^*⟩`. -/
@[simp]
theorem re_realDual_apply (Φ : X →L[ℝ] Y) (y' : StrongDual ℂ Y) (x : X) :
    (realDual Φ y' x).re = (y' (Φ x)).re := by
  rw [realDual_apply, Complex.add_re, Complex.conj_re, ← Complex.add_re, ← map_add,
    Φ.complexLinearPart_add_complexAntilinearPart_apply]

/-- **Proposition 2.3**: The dual of a sum of real-linear operators is the sum of their duals:
`(Φ + Ψ)^* = Φ^* + Ψ^*`. -/
@[simp]
theorem realDual_add (Φ Ψ : X →L[ℝ] Y) :
    realDual (Φ + Ψ) = realDual Φ + realDual Ψ := by
  ext y' x
  simp [realDual_apply, map_add, add_add_add_comm]

@[simp]
theorem realDual_zero : realDual (0 : X →L[ℝ] Y) = 0 := by
  ext y' x
  simp [realDual_apply]

@[simp]
theorem realDual_neg (Φ : X →L[ℝ] Y) : realDual (-Φ) = -realDual Φ := by
  ext y' x
  simp [realDual_apply, add_comm]

@[simp]
theorem realDual_sub (Φ Ψ : X →L[ℝ] Y) : realDual (Φ - Ψ) = realDual Φ - realDual Ψ := by
  rw [sub_eq_add_neg, realDual_add, realDual_neg, ← sub_eq_add_neg]

@[simp]
theorem realDual_smul_real (r : ℝ) (Φ : X →L[ℝ] Y) :
    realDual (r • Φ) = r • realDual Φ := by
  ext y' x
  simp only [realDual_apply, ContinuousLinearMap.complexLinearPart_smul,
    ContinuousLinearMap.complexAntilinearPart_smul, smul_apply]
  change y' ((r : ℂ) • Φ.complexLinearPart x) + conj (y' ((r : ℂ) • Φ.complexAntilinearPart x)) =
    (r : ℂ) * (y' (Φ.complexLinearPart x) + conj (y' (Φ.complexAntilinearPart x)))
  simp only [map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

@[simp]
theorem realDual_id :
    realDual (ContinuousLinearMap.id ℝ X) = ContinuousLinearMap.id ℝ (StrongDual ℂ X) := by
  ext x' x
  have h1 : (ContinuousLinearMap.id ℝ X).complexLinearPart = ContinuousLinearMap.id ℂ X := by
    have h := ContinuousLinearMap.complexLinearPart_restrictScalars (ContinuousLinearMap.id ℂ X)
    exact h
  have h2 : (ContinuousLinearMap.id ℝ X).complexAntilinearPart = 0 := by
    have h := ContinuousLinearMap.complexAntilinearPart_restrictScalars (ContinuousLinearMap.id ℂ X)
    exact h
  simp [realDual_apply, h1, h2]

theorem realDual_linear (T : X →L[ℂ] Y) :
    realDual (T.restrictScalars ℝ) = (linearDual T).restrictScalars ℝ := by
  ext y' x
  simp [realDual_apply]

theorem realDual_antilinear (A : X →L⋆[ℂ] Y) :
    realDual (antilinearToReal A) = antilinearToReal (antilinearDual A) := by
  ext y' x
  have hlin : (antilinearToReal A).complexLinearPart = 0 := by
    ext v
    simp [ContinuousLinearMap.complexLinearPart_apply, map_smulₛₗ, Complex.conj_I,
      smul_smul, Complex.I_mul_I]
  have hant : (antilinearToReal A).complexAntilinearPart = A := by
    ext v
    simp only [ContinuousLinearMap.complexAntilinearPart_apply, antilinearToReal_apply,
      map_smulₛₗ, Complex.conj_I, neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_neg]
    rw [one_smul, ← two_smul ℝ, smul_smul]
    norm_num
  simp [realDual_apply, hlin, hant]

private lemma complexLinearPart_comp_real (Ψ : Y →L[ℝ] Z) (Φ : X →L[ℝ] Y) :
    (Ψ.comp Φ).complexLinearPart =
      Ψ.complexLinearPart.comp Φ.complexLinearPart +
        Ψ.complexAntilinearPart.comp Φ.complexAntilinearPart := by
  ext x
  rw [ContinuousLinearMap.complexLinearPart_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  set a := Φ.complexLinearPart x
  set b := Φ.complexAntilinearPart x
  set c := Ψ.complexLinearPart a
  set d := Ψ.complexAntilinearPart a
  set e := Ψ.complexLinearPart b
  set f := Ψ.complexAntilinearPart b
  have hΦ0 : Φ x = a + b := (Φ.complexLinearPart_add_complexAntilinearPart_apply x).symm
  have hΦI : Φ (Complex.I • x) = Complex.I • a - Complex.I • b := by
    have h1 := Φ.complexLinearPart_add_complexAntilinearPart_apply (Complex.I • x)
    rw [map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, ← sub_eq_add_neg] at h1
    exact h1.symm
  have hΨa : Ψ a = c + d := (Ψ.complexLinearPart_add_complexAntilinearPart_apply a).symm
  have hΨb : Ψ b = e + f := (Ψ.complexLinearPart_add_complexAntilinearPart_apply b).symm
  have hΨIa : Ψ (Complex.I • a) = Complex.I • c - Complex.I • d := by
    have h1 := Ψ.complexLinearPart_add_complexAntilinearPart_apply (Complex.I • a)
    rw [map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, ← sub_eq_add_neg] at h1
    exact h1.symm
  have hΨIb : Ψ (Complex.I • b) = Complex.I • e - Complex.I • f := by
    have h1 := Ψ.complexLinearPart_add_complexAntilinearPart_apply (Complex.I • b)
    rw [map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, ← sub_eq_add_neg] at h1
    exact h1.symm
  rw [hΦ0, hΦI, map_add, map_sub, hΨa, hΨb, hΨIa, hΨIb]
  have h2 : (c + d + (e + f)) - Complex.I • ((Complex.I • c - Complex.I • d) -
      (Complex.I • e - Complex.I • f)) = (2 : ℝ) • (c + f) := by
    simp only [smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  rw [h2, smul_smul]
  norm_num

private lemma complexAntilinearPart_comp_real (Ψ : Y →L[ℝ] Z) (Φ : X →L[ℝ] Y) :
    (Ψ.comp Φ).complexAntilinearPart =
      Ψ.complexLinearPart.comp Φ.complexAntilinearPart +
        Ψ.complexAntilinearPart.comp Φ.complexLinearPart := by
  ext x
  rw [ContinuousLinearMap.complexAntilinearPart_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  set a := Φ.complexLinearPart x
  set b := Φ.complexAntilinearPart x
  set c := Ψ.complexLinearPart a
  set d := Ψ.complexAntilinearPart a
  set e := Ψ.complexLinearPart b
  set f := Ψ.complexAntilinearPart b
  have hΦ0 : Φ x = a + b := (Φ.complexLinearPart_add_complexAntilinearPart_apply x).symm
  have hΦI : Φ (Complex.I • x) = Complex.I • a - Complex.I • b := by
    have h1 := Φ.complexLinearPart_add_complexAntilinearPart_apply (Complex.I • x)
    rw [map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, ← sub_eq_add_neg] at h1
    exact h1.symm
  have hΨa : Ψ a = c + d := (Ψ.complexLinearPart_add_complexAntilinearPart_apply a).symm
  have hΨb : Ψ b = e + f := (Ψ.complexLinearPart_add_complexAntilinearPart_apply b).symm
  have hΨIa : Ψ (Complex.I • a) = Complex.I • c - Complex.I • d := by
    have h1 := Ψ.complexLinearPart_add_complexAntilinearPart_apply (Complex.I • a)
    rw [map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, ← sub_eq_add_neg] at h1
    exact h1.symm
  have hΨIb : Ψ (Complex.I • b) = Complex.I • e - Complex.I • f := by
    have h1 := Ψ.complexLinearPart_add_complexAntilinearPart_apply (Complex.I • b)
    rw [map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, ← sub_eq_add_neg] at h1
    exact h1.symm
  rw [hΦ0, hΦI, map_add, map_sub, hΨa, hΨb, hΨIa, hΨIb]
  have h2 : (c + d + (e + f)) + Complex.I • ((Complex.I • c - Complex.I • d) -
      (Complex.I • e - Complex.I • f)) = (2 : ℝ) • (e + d) := by
    simp only [smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  rw [h2, smul_smul]
  norm_num

/-- **Proposition 2.4**: The dual of a composition of real-linear operators reverses order:
`(Ψ ∘ Φ)^* = Φ^* ∘ Ψ^*`. -/
theorem realDual_comp (Ψ : Y →L[ℝ] Z) (Φ : X →L[ℝ] Y) :
    realDual (Ψ.comp Φ) = (realDual Φ).comp (realDual Ψ) := by
  ext z' x
  simp only [realDual_apply, ContinuousLinearMap.comp_apply, complexLinearPart_comp_real,
    complexAntilinearPart_comp_real, add_apply, map_add, starRingEnd_self_apply]
  ring

end DualOperators

/-! ### Remark 2.5 & Proposition 2.6: Real-dual correspondence and range/kernel duality -/

/-- **Remark 2.5**: The canonical real-linear isometric isomorphism
`η_X : StrongDual ℂ X ≃ₗᵢ[ℝ] StrongDual ℝ X` sending `x^*` to `Re x^*`. -/
noncomputable def realFunctionalEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    StrongDual ℂ X ≃ₗᵢ[ℝ] StrongDual ℝ X :=
  (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := X)).symm

section RealDualBridge

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

@[simp]
theorem realFunctionalEquiv_apply (x' : StrongDual ℂ X) (x : X) :
    realFunctionalEquiv X x' x = (x' x).re := by rfl

@[simp]
theorem realFunctionalEquiv_symm_apply (xr' : StrongDual ℝ X) (x : X) :
    (realFunctionalEquiv X).symm xr' x =
      (xr' x : ℂ) - Complex.I * (xr' (Complex.I • x) : ℂ) := by rfl

/-- **Remark 2.5 (commuting diagram)**: `η_X ∘ Φ^* = Φ_r^* ∘ η_Y`, where
`Φ_r^* = ContinuousLinearMap.precomp ℝ Φ`. -/
theorem realFunctionalEquiv_comp_realDual (Φ : X →L[ℝ] Y) :
    ((realFunctionalEquiv X).toContinuousLinearEquiv :
        StrongDual ℂ X →L[ℝ] StrongDual ℝ X).comp (realDual Φ) =
      (ContinuousLinearMap.precomp ℝ Φ : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X).comp
        ((realFunctionalEquiv Y).toContinuousLinearEquiv :
          StrongDual ℂ Y →L[ℝ] StrongDual ℝ Y) := by
  ext y' x
  simp

/-- The operator norm of `Φ^*` equals the operator norm of `Φ`. -/
@[simp]
theorem norm_realDual (Φ : X →L[ℝ] Y) : ‖realDual Φ‖ = ‖Φ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun y' ↦ ?_
    rw [← (realFunctionalEquiv X).norm_map]
    have heq : realFunctionalEquiv X (realDual Φ y') =
        (realFunctionalEquiv Y y').comp Φ := by ext x; simp
    rw [heq]
    calc ‖(realFunctionalEquiv Y y').comp Φ‖
        ≤ ‖realFunctionalEquiv Y y'‖ * ‖Φ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖y'‖ * ‖Φ‖ := by rw [(realFunctionalEquiv Y).norm_map]
      _ = ‖Φ‖ * ‖y'‖ := mul_comm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (realDual Φ)) fun x ↦ ?_
    by_cases hx : Φ x = 0
    · rw [hx, norm_zero]
      positivity
    · obtain ⟨xr', hxr_norm, hxr_apply⟩ := exists_dual_vector ℝ (Φ x) (norm_ne_zero_iff.mpr hx)
      let y' : StrongDual ℂ Y := (realFunctionalEquiv Y).symm xr'
      have hy_norm : ‖y'‖ = 1 := by
        rw [← (realFunctionalEquiv Y).norm_map]
        simpa [y'] using hxr_norm
      have hpair : realFunctionalEquiv X (realDual Φ y') x = xr' (Φ x) := by
        have h := DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Φ) y'
        simp [y']
      calc ‖Φ x‖ = |xr' (Φ x)| := by
            rw [hxr_apply, RCLike.ofReal_real_eq_id, id_eq, abs_norm]
        _ = ‖realFunctionalEquiv X (realDual Φ y') x‖ := by rw [← hpair, Real.norm_eq_abs]
        _ ≤ ‖realFunctionalEquiv X (realDual Φ y')‖ * ‖x‖ :=
            (realFunctionalEquiv X (realDual Φ y')).le_opNorm x
        _ = ‖realDual Φ y'‖ * ‖x‖ := by rw [(realFunctionalEquiv X).norm_map]
        _ ≤ (‖realDual Φ‖ * ‖y'‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ((realDual Φ).le_opNorm y') (norm_nonneg x)
        _ = ‖realDual Φ‖ * ‖x‖ := by rw [hy_norm, mul_one]

/-- **Proposition 2.6 (i)**: On a complex Banach space `X`, `Φ^*` has closed range if and only
if `Φ` has closed range. -/
theorem isClosed_range_realDual_iff [CompleteSpace X] (Φ : X →L[ℝ] X) :
    IsClosed (LinearMap.range (realDual Φ : StrongDual ℂ X →ₗ[ℝ] StrongDual ℂ X) :
      Set (StrongDual ℂ X)) ↔
    IsClosed (LinearMap.range (Φ : X →ₗ[ℝ] X) : Set X) := by
  let e := (realFunctionalEquiv X).toHomeomorph
  have himg : e '' (LinearMap.range (realDual Φ : StrongDual ℂ X →ₗ[ℝ] StrongDual ℂ X) :
      Set (StrongDual ℂ X)) =
      (LinearMap.range ((ContinuousLinearMap.precomp ℝ Φ :
        StrongDual ℝ X →L[ℝ] StrongDual ℝ X) : StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ X) :
        Set (StrongDual ℝ X)) := by
    ext xr'
    simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, e,
      LinearIsometryEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨y', ⟨w', rfl⟩, rfl⟩
      refine ⟨realFunctionalEquiv X w', ?_⟩
      have h := DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Φ) w'
      simpa using h.symm
    · rintro ⟨wr', rfl⟩
      refine ⟨realDual Φ ((realFunctionalEquiv X).symm wr'),
        ⟨(realFunctionalEquiv X).symm wr', rfl⟩, ?_⟩
      have h := DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Φ)
        ((realFunctionalEquiv X).symm wr')
      simpa using h
  rw [← e.isClosed_image, himg]
  exact ContinuousLinearMap.isClosed_range_precomp_iff Φ

/-- **Proposition 2.6 (ii)**: `Φ^*` is injective if and only if `Φ` has dense range. -/
theorem injective_realDual_iff_denseRange (Φ : X →L[ℝ] X) :
    Function.Injective (realDual Φ) ↔ DenseRange Φ := by
  let P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ Φ
  have hinj_eq : Function.Injective (realDual Φ) ↔ Function.Injective P := by
    have h1 : Function.Injective (realFunctionalEquiv X ∘ realDual Φ) ↔
        Function.Injective (realDual Φ) :=
      (realFunctionalEquiv X).injective.of_comp_iff (realDual Φ)
    have h2 : Function.Injective (P ∘ realFunctionalEquiv X) ↔ Function.Injective P := by
      constructor
      · intro h a b hab
        obtain ⟨a', rfl⟩ := (realFunctionalEquiv X).surjective a
        obtain ⟨b', rfl⟩ := (realFunctionalEquiv X).surjective b
        exact congrArg (realFunctionalEquiv X) (h hab)
      · intro h a b hab
        exact (realFunctionalEquiv X).injective (h hab)
    have hcomp : (realFunctionalEquiv X : StrongDual ℂ X → StrongDual ℝ X) ∘ realDual Φ =
        P ∘ realFunctionalEquiv X := by
      ext y' x
      exact DFunLike.congr_fun
        (DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Φ) y') x
    rw [← h1, hcomp, h2]
  have hinj_ker : Function.Injective P ↔
      LinearMap.ker (P : StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ X) = ⊥ :=
    LinearMap.ker_eq_bot.symm
  have hker_eq : LinearMap.ker (P : StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ X) =
      (Φ.range).orthogonalBilin (topDualPairing ℝ X).flip :=
    ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range Φ
  rw [hinj_eq, hinj_ker, hker_eq]
  constructor
  · intro hker
    have hrange : Set.range Φ = (Φ.range : Set X) := by ext y; simp
    rw [denseRange_iff_closure_range, hrange, ← Submodule.topologicalClosure_coe]
    have htop : Φ.range.topologicalClosure = ⊤ := by
      rw [eq_top_iff]
      intro x _
      by_contra hx_not
      obtain ⟨f, u, hfk, hfx⟩ :=
        RCLike.geometric_hahn_banach_closed_point (𝕜 := ℝ)
          Φ.range.topologicalClosure.convex Φ.range.isClosed_topologicalClosure hx_not
      have h0u : (0 : ℝ) < u := by simpa using hfk 0 (Submodule.zero_mem _)
      have hf0 : ∀ y : X, f (Φ y) = 0 := by
        intro y
        by_contra hne
        have hmem : Φ y ∈ Φ.range.topologicalClosure :=
          subset_closure (LinearMap.mem_range.mpr ⟨y, rfl⟩)
        have hlt := hfk (((u + 1) / f (Φ y)) • Φ y)
          (Submodule.smul_mem _ _ hmem)
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
        simp only [RCLike.re_to_real] at hlt
        linarith
      have hf : f ∈ (Φ.range).orthogonalBilin (topDualPairing ℝ X).flip := by
        rw [Submodule.mem_orthogonalBilin]
        rintro _ ⟨y, rfl⟩
        exact hf0 y
      rw [hker, Submodule.mem_bot] at hf
      simp [hf] at hfx
      linarith
    simp [htop]
  · intro hdense
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonalBilin] at hf
    rw [Submodule.mem_bot]
    ext x
    have hzero : Set.EqOn f 0 (Set.range Φ) := by
      rintro _ ⟨y, rfl⟩
      exact hf (Φ y) ⟨y, rfl⟩
    exact congrFun (hdense.equalizer f.continuous continuous_zero (funext fun y ↦ hzero ⟨y, rfl⟩)) x

/-- **Proposition 2.6 (iii)**: `Φ` is injective if and only if `Φ^*` has `w^*`-dense range. -/
theorem denseRange_weakDual_realDual_iff_injective (Φ : X →L[ℝ] X) :
    DenseRange (fun x' : StrongDual ℂ X ↦ StrongDual.toWeakDual (realDual Φ x')) ↔
      Function.Injective Φ := by
  let P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ Φ
  let eW : WeakDual ℂ X ≃ₜ WeakDual ℝ X :=
    (WeakDual.extendRCLikeL (𝕜 := ℂ) (F := X)).symm.toHomeomorph
  let fC : StrongDual ℂ X → WeakDual ℂ X := fun x' ↦ StrongDual.toWeakDual (realDual Φ x')
  let fR : StrongDual ℝ X → WeakDual ℝ X := fun xr' ↦ StrongDual.toWeakDual (P xr')
  have hcomm : eW ∘ fC = fR ∘ realFunctionalEquiv X := by
    ext x'
    exact DFunLike.congr_fun (realFunctionalEquiv_comp_realDual Φ) x'
  have hdense_eq : DenseRange fC ↔ DenseRange fR := by
    rw [denseRange_iff_closure_range, denseRange_iff_closure_range]
    have h1 : closure (Set.range (eW ∘ fC)) = eW '' closure (Set.range fC) := by
      rw [Set.range_comp, ← eW.image_closure]
    have h2 : Set.range (fR ∘ realFunctionalEquiv X) = Set.range fR :=
      (realFunctionalEquiv X).surjective.range_comp fR
    constructor
    · intro hcl
      rw [← h2, ← hcomm, h1, hcl, Set.image_univ, eW.surjective.range_eq]
    · intro hcl
      have heq : eW '' closure (Set.range fC) = Set.univ := by
        rw [← h1, hcomm, h2, hcl]
      ext w
      simp only [Set.mem_univ, iff_true]
      obtain ⟨w', hw', hww'⟩ := (Set.eq_univ_iff_forall.mp heq) (eW w)
      exact eW.injective hww' ▸ hw'
  rw [hdense_eq]
  constructor
  · intro hdense
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) x).mpr fun f ↦ ?_
    have hf_mem : StrongDual.toWeakDual f ∈ closure (Set.range fR) := by
      rw [denseRange_iff_closure_range.mp hdense]; exact Set.mem_univ _
    have heval : Continuous (fun w : WeakDual ℝ X ↦ w x) := WeakDual.eval_continuous x
    have hvan : ∀ w ∈ closure (Set.range fR), w x = 0 := by
      refine isClosed_eq heval continuous_const |>.closure_subset_iff.mpr ?_
      rintro _ ⟨fr', rfl⟩
      change fr' (Φ x) = 0
      rw [hx, map_zero]
    exact hvan _ hf_mem
  · intro hinj
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro w₀
    rw [mem_closure_iff_nhds]
    intro U hU
    have hind : Topology.IsInducing ((↑) : WeakDual ℝ X → X → ℝ) :=
      DFunLike.coe_injective.isEmbedding_induced.isInducing
    rw [hind.nhds_eq_comap, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    rw [nhds_pi, Filter.mem_pi] at hV
    obtain ⟨I, hI_fin, t, ht, htV⟩ := hV
    let S : Submodule ℝ X := Submodule.span ℝ (I : Set X)
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hI_fin
    let ΦS : S →ₗ[ℝ] X := Φ.toLinearMap.domRestrict S
    have hΦS_inj : Function.Injective ΦS :=
      hinj.comp Subtype.val_injective
    let eS : S ≃ₗ[ℝ] LinearMap.range ΦS := LinearEquiv.ofInjective ΦS hΦS_inj
    let L₀ : LinearMap.range ΦS →ₗ[ℝ] ℝ :=
      ((WeakDual.toStrongDual w₀).toLinearMap.domRestrict S).comp eS.symm.toLinearMap
    let L₀c : StrongDual ℝ (LinearMap.range ΦS) := L₀.toContinuousLinearMap
    obtain ⟨fr', hfr'_ext, _⟩ := exists_extension_norm_eq (LinearMap.range ΦS) L₀c
    refine ⟨fR fr', hVU (htV fun x hxI ↦ ?_), ⟨fr', rfl⟩⟩
    have hxS : x ∈ S := Submodule.subset_span hxI
    have hval : fR fr' x = w₀ x := by
      change fr' (ΦS ⟨x, hxS⟩) = w₀ x
      have h1 : ΦS ⟨x, hxS⟩ = ((eS ⟨x, hxS⟩ : LinearMap.range ΦS) : X) := rfl
      rw [h1, hfr'_ext]
      simp [L₀c, L₀, WeakDual.toStrongDual_apply]
    rw [hval]
    exact mem_of_mem_nhds (ht x)

end RealDualBridge

end Papers.arxiv_2508_04347
