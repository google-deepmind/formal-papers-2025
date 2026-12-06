module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leena Mondal, Amrutha Chalil, Kalyan
   Banerjee, "Nagell-Lutz Theorem for Imaginary Quadratic Fields and class groups of quadratic
   fields", arXiv:2509.07524 (v2), https://arxiv.org/abs/2509.07524v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07524.Defs

/-!
# Counterexamples and Formal Disproofs (`arXiv:2509.07524v2`)

This module proves standing-hypothesis non-vacuity and constructs explicit non-`2`-torsion
counterexamples refuting the claimed conclusion `(x, y) ∈ ℤ[√(-d)]²` for every Heegner radicand
`d ∈ {3, 7, 11, 19, 43, 67, 163}` (`D = -d ≡ 1 (mod 4)`).

Specifically, for `α = (1 + √(-d)) / 2` and `z = α² = α - (1 + d) / 4 ∈ 𝓞 (KField d)`, the
elliptic curve `E_d : y² = x³ + (6z - 27z²) x + (z - 18z² + 54z³)` has coefficients in
`𝓞 (KField d)`, discriminant `Δ = -432 z² (1 - 4z) ≠ 0`, and a `3`-torsion (hence non-`2`-torsion)
point `P_d = (3z, α)` with neither coordinate in `ℤ[√(-d)]`. Moreover, the curve
`y² = x³ + (k - 1) x + k` with `k = (1 + d) / 4 ∈ ℤ` exhibits a `2`-torsion point `(α, 0)` whose
`x`-coordinate does not lie in `ℤ[√(-d)]`, illustrating why `arXiv:2509.07524v2` explicitly
excludes `2`-torsion points (cf. the Remark at `main.tex:494-497`).

## Main declarations

- `Papers.arxiv_2509_07524.counterexampleA`, `Papers.arxiv_2509_07524.counterexampleB`,
  `Papers.arxiv_2509_07524.counterexamplePoint`: canonical order-`3` counterexample family
  for `d ∈ modFourEqOneHeegner`.
- `Papers.arxiv_2509_07524.standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2509_07524.standing_hypotheses_nonvacuous_forall`: joint satisfiability of the
  standing and local hypotheses (including non-`2`-torsion) under standard Lean axioms.
- `Papers.arxiv_2509_07524.claim_disproof`, `Papers.arxiv_2509_07524.thm1_disproof`,
  `Papers.arxiv_2509_07524.thm2_disproof`, `Papers.arxiv_2509_07524.main_thm_disproof`:
  formal refutations of `Claim`, `Theorem 3`, `Theorem 4`, and
  `Theorem 1` (`Main Theorem`).
- `Papers.arxiv_2509_07524.integral_coeff_two_torsion_counterexample`: `2`-torsion
  counterexample with rational integer coefficients `A, B : ℤ`, illustrating the `2`-torsion
  exclusion in `arXiv:2509.07524v2`.

## Source correspondence (`main.tex`, `arXiv:2509.07524v2`)

- Section 1 (`main.tex:132-134`, Theorem 1 / `\label{main thm}`): `main_thm_counterexample_forall`,
  `main_thm_disproof`.
- Section 2 (`main.tex:420`, `Claim`): `claim_counterexample_forall`, `claim_disproof`.
- Section 2 (`main.tex:491-493`, Theorem 3 / `\label{thm1}`): `thm1_disproof`.
- Section 2 (`main.tex:494-497`, Remark): `integral_coeff_two_torsion_counterexample`.
- Subsection 2.1 (`main.tex:762-764`, Theorem 4 / `\label{thm2}`): `thm2_counterexample_forall`,
  `thm2_disproof`.
-/

public section

namespace Papers.arxiv_2509_07524

open NumberField WeierstrassCurve

/-! ### 1. Canonical Order-3 Counterexample Family for `d ∈ {3, 7, 11, 19, 43, 67, 163}` -/

/-- Every Heegner radicand with `(-d) % 4 = 1` is nonzero. -/
theorem ne_zero_of_mem_modFourEqOneHeegner {d : ℕ} (hd : d ∈ modFourEqOneHeegner) : d ≠ 0 :=
  ne_zero_of_mem_heegnerNumbers (mem_heegnerNumbers_iff_modFour.mpr (Or.inr hd))

private lemma halfGenElem_isIntegral {d : ℕ} [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    IsIntegral ℤ (halfGenElem d) := by
  obtain ⟨α₀, hα₀⟩ := halfGenElem_mem_ringOfIntegers hd
  rw [← hα₀, ← RingOfIntegers.coe_eq_algebraMap]
  exact α₀.isIntegral_coe

private lemma halfGenElem_ne_zero (d : ℕ) : halfGenElem d ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [im_halfGenElem, QuadraticAlgebra.im_zero] at him
  norm_num at him

private lemma halfGenElem_sq_im (d : ℕ) : (halfGenElem d ^ 2).im = 1 / 2 := by
  simp only [sq, QuadraticAlgebra.im_mul, re_halfGenElem, im_halfGenElem]; ring

private lemma halfGenElem_sq_ne_zero (d : ℕ) : halfGenElem d ^ 2 ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  rw [halfGenElem_sq_im, QuadraticAlgebra.im_zero] at him
  norm_num at him

private lemma one_sub_four_mul_halfGenElem_sq_ne_zero (d : ℕ) :
    1 - 4 * halfGenElem d ^ 2 ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  rw [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_ofNat, halfGenElem_sq_im,
    QuadraticAlgebra.im_zero] at him
  norm_num at him

/-- The algebraic-integer coefficient `A = 6 z - 27 z² ∈ 𝓞 (KField d)` where
`z = ((1 + √(-d)) / 2)²`, defining the counterexample elliptic curve `y² = x³ + Ax + B`. -/
noncomputable def counterexampleA (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    𝓞 (KField d) :=
  let α₀ : 𝓞 (KField d) := ⟨halfGenElem d, halfGenElem_isIntegral hd⟩
  let z := α₀ ^ 2
  6 * z - 27 * z ^ 2

/-- Coercion of `counterexampleA d hd` into `KField d`. -/
@[simp]
theorem counterexampleA_coe (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (counterexampleA d hd : KField d) = 6 * halfGenElem d ^ 2 - 27 * halfGenElem d ^ 4 := by
  dsimp [counterexampleA]
  rw [RingOfIntegers.coe_eq_algebraMap]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  change 6 * (halfGenElem d) ^ 2 - 27 * ((halfGenElem d) ^ 2) ^ 2 = _
  ring

/-- The algebraic-integer coefficient `B = z - 18 z² + 54 z³ ∈ 𝓞 (KField d)` where
`z = ((1 + √(-d)) / 2)²`, defining the counterexample elliptic curve `y² = x³ + Ax + B`. -/
noncomputable def counterexampleB (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    𝓞 (KField d) :=
  let α₀ : 𝓞 (KField d) := ⟨halfGenElem d, halfGenElem_isIntegral hd⟩
  let z := α₀ ^ 2
  z - 18 * z ^ 2 + 54 * z ^ 3

/-- Coercion of `counterexampleB d hd` into `KField d`. -/
@[simp]
theorem counterexampleB_coe (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (counterexampleB d hd : KField d) =
      halfGenElem d ^ 2 - 18 * halfGenElem d ^ 4 + 54 * halfGenElem d ^ 6 := by
  dsimp [counterexampleB]
  rw [RingOfIntegers.coe_eq_algebraMap]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  change halfGenElem d ^ 2 - 18 * (halfGenElem d ^ 2) ^ 2 + 54 * (halfGenElem d ^ 2) ^ 3 = _
  ring

/-- Discriminant factor identity `4 A³ + 27 B² = 27 z² (1 - 4 z)` for the counterexample curve. -/
theorem counterexample_discr_factor (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    4 * (counterexampleA d hd : KField d) ^ 3 + 27 * (counterexampleB d hd : KField d) ^ 2 =
      27 * (halfGenElem d ^ 2) ^ 2 * (1 - 4 * halfGenElem d ^ 2) := by
  rw [counterexampleA_coe, counterexampleB_coe]; ring

/-- Exact discriminant `-432 z² (1 - 4 z)` of the counterexample curve. -/
theorem counterexample_discriminant (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (shortCurve (counterexampleA d hd : KField d) (counterexampleB d hd : KField d)).Δ =
      -432 * (halfGenElem d ^ 2) ^ 2 * (1 - 4 * halfGenElem d ^ 2) := by
  rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, counterexample_discr_factor]; ring

/-- The counterexample curve has nonzero discriminant. -/
theorem counterexample_delta_ne_zero (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (shortCurve (counterexampleA d hd : KField d) (counterexampleB d hd : KField d)).Δ ≠ 0 := by
  rw [counterexample_discriminant]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (halfGenElem_sq_ne_zero d)))
    (one_sub_four_mul_halfGenElem_sq_ne_zero d)

/-- The counterexample short Weierstrass curve is elliptic. -/
local instance instIsEllipticCounterexample (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (shortCurve (counterexampleA d hd : KField d)
      (counterexampleB d hd : KField d)).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (counterexample_delta_ne_zero d hd)⟩

/-- The point `(3 α², α)` satisfies the Weierstrass equation of the counterexample curve. -/
theorem counterexample_equation (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (shortCurve (counterexampleA d hd : KField d)
      (counterexampleB d hd : KField d)).toAffine.Equation
      (3 * halfGenElem d ^ 2) (halfGenElem d) := by
  rw [shortCurve_equation_iff, counterexampleA_coe, counterexampleB_coe]; ring

/-- The point `(3 α², α)` is nonsingular on the counterexample curve. -/
theorem counterexample_nonsingular (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (shortCurve (counterexampleA d hd : KField d)
      (counterexampleB d hd : KField d)).toAffine.Nonsingular
      (3 * halfGenElem d ^ 2) (halfGenElem d) :=
  Affine.equation_iff_nonsingular.mp (counterexample_equation d hd)

/-- The canonical order-`3` torsion point `(3 ((1 + √(-d)) / 2)², (1 + √(-d)) / 2)` on the
counterexample elliptic curve over `KField d`. -/
noncomputable def counterexamplePoint (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (shortCurve (counterexampleA d hd : KField d)
      (counterexampleB d hd : KField d)).toAffine.Point :=
  Affine.Point.some (3 * halfGenElem d ^ 2) (halfGenElem d) (counterexample_nonsingular d hd)

/-- Unapplied defining equation for `counterexamplePoint`. -/
lemma counterexamplePoint_def (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    counterexamplePoint d hd =
      Affine.Point.some (3 * halfGenElem d ^ 2) (halfGenElem d)
        (counterexample_nonsingular d hd) := by
  dsimp [counterexamplePoint]

/-- `counterexamplePoint d hd` is not the point at infinity. -/
theorem counterexamplePoint_ne_zero (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    counterexamplePoint d hd ≠ 0 := by
  rw [counterexamplePoint_def]; exact Affine.Point.some_ne_zero _

/-- Doubling `counterexamplePoint d hd` gives `-counterexamplePoint d hd`. -/
theorem two_nsmul_counterexamplePoint (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (2 : ℕ) • counterexamplePoint d hd = -counterexamplePoint d hd := by
  let W := (shortCurve (counterexampleA d hd : KField d)
    (counterexampleB d hd : KField d)).toAffine
  have hα := halfGenElem_ne_zero d
  have h2α : (2 : KField d) * halfGenElem d ≠ 0 := mul_ne_zero (by norm_num) hα
  have hnegY : W.negY (3 * halfGenElem d ^ 2) (halfGenElem d) = -halfGenElem d := by
    simp [W, Affine.negY]
  have hney : halfGenElem d ≠ W.negY (3 * halfGenElem d ^ 2) (halfGenElem d) := by
    rw [hnegY]; intro h; apply h2α; linear_combination h
  have hslope : W.slope (3 * halfGenElem d ^ 2) (3 * halfGenElem d ^ 2)
      (halfGenElem d) (halfGenElem d) = 3 * halfGenElem d := by
    rw [Affine.slope_of_Y_ne rfl hney, hnegY]
    simp only [W, shortCurve_a₁, shortCurve_a₂, shortCurve_a₄, counterexampleA_coe]
    field_simp; ring
  rw [two_nsmul, counterexamplePoint_def, Affine.Point.add_self_of_Y_ne hney,
    Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩
  · rw [Affine.addX, hslope]; simp only [W, shortCurve_a₁, shortCurve_a₂]; ring
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hslope]
    simp only [W, Affine.negY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃]; ring

/-- `counterexamplePoint d hd` satisfies `3 • P = 0`. -/
theorem three_nsmul_counterexamplePoint (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    (3 : ℕ) • counterexamplePoint d hd = 0 := by
  rw [succ_nsmul, two_nsmul_counterexamplePoint, neg_add_cancel]

/-- `counterexamplePoint d hd` has finite additive order. -/
theorem isOfFinAddOrder_counterexamplePoint (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    IsOfFinAddOrder (counterexamplePoint d hd) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, three_nsmul_counterexamplePoint d hd⟩

/-- `counterexamplePoint d hd` has exact additive order `3`. -/
theorem addOrderOf_counterexamplePoint (d : ℕ) [NeZero d] (hd : d ∈ modFourEqOneHeegner) :
    addOrderOf (counterexamplePoint d hd) = 3 := by
  rw [addOrderOf_eq_iff (by norm_num : 0 < 3)]
  refine ⟨three_nsmul_counterexamplePoint d hd, fun m hm hm0 ↦ ?_⟩
  interval_cases m
  · rw [one_nsmul]; exact counterexamplePoint_ne_zero d hd
  · rw [two_nsmul_counterexamplePoint, neg_ne_zero]; exact counterexamplePoint_ne_zero d hd

/-- Neither coordinate of `(3 ((1 + √(-d)) / 2)², (1 + √(-d)) / 2)` lies in `ℤ[√(-d)]`. -/
theorem counterexample_coords_not_inZsqrtd (d : ℕ) :
    ¬ inZsqrtd d (3 * halfGenElem d ^ 2) ∧ ¬ inZsqrtd d (halfGenElem d) :=
  ⟨not_inZsqrtd_three_mul_halfGenElem_sq d, not_inZsqrtd_halfGenElem d⟩

/-! ### 2. Standing-Hypothesis Non-Vacuity -/

/-- Joint satisfiability of all standing and local hypotheses (including the non-`2`-torsion
condition) on the genuine elliptic curve `E_3` over `ℚ(√(-3))` with its nonzero `3`-torsion point
`counterexamplePoint 3`. -/
theorem standing_hypotheses_nonvacuous :
    3 ∈ TauCeti.heegnerNumbers ∧ 3 ∈ modFourEqOneHeegner ∧
      NumberField (KField 3) ∧ IsPrincipalIdealRing (𝓞 (KField 3)) ∧
      UniqueFactorizationMonoid (𝓞 (KField 3)) ∧
      ∃ (A B : 𝓞 (KField 3)),
        (shortCurve (A : KField 3) (B : KField 3)).IsElliptic ∧
        ∃ (P : (shortCurve (A : KField 3) (B : KField 3)).toAffine.Point),
          IsOfFinAddOrder P ∧ P ≠ 0 ∧ addOrderOf P ≠ 2 := by
  have h3h : (3 : ℕ) ∈ TauCeti.heegnerNumbers := by simp
  have h3m : (3 : ℕ) ∈ modFourEqOneHeegner := by simp
  refine ⟨h3h, h3m, inferInstance, isPrincipalIdealRing_ringOfIntegers h3h,
    uniqueFactorizationMonoid_ringOfIntegers h3h, counterexampleA 3 h3m, counterexampleB 3 h3m,
    instIsEllipticCounterexample 3 h3m, counterexamplePoint 3 h3m,
    isOfFinAddOrder_counterexamplePoint 3 h3m, counterexamplePoint_ne_zero 3 h3m, ?_⟩
  rw [addOrderOf_counterexamplePoint 3 h3m]
  decide

/-- Every Heegner field `KField d` (`d ∈ {1, 2, 3, 7, 11, 19, 43, 67, 163}`) satisfies all
standing PID/UFD hypotheses and admits an elliptic curve `y² = x³ + 1` over `𝓞 (KField d)` with
the nonzero non-`2`-torsion (order-`3`) point `(0, 1)`. -/
theorem standing_hypotheses_nonvacuous_forall :
    ∀ d ∈ TauCeti.heegnerNumbers,
      ∃ _ : NeZero d,
        NumberField (KField d) ∧ IsPrincipalIdealRing (𝓞 (KField d)) ∧
        UniqueFactorizationMonoid (𝓞 (KField d)) ∧
        ∃ (A B : 𝓞 (KField d)),
          (shortCurve (A : KField d) (B : KField d)).IsElliptic ∧
          ∃ (P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point),
            IsOfFinAddOrder P ∧ P ≠ 0 ∧ addOrderOf P ≠ 2 := by
  intro d hd
  have : NeZero d := ⟨ne_zero_of_mem_heegnerNumbers hd⟩
  let W := (shortCurve ((0 : 𝓞 (KField d)) : KField d)
    ((1 : 𝓞 (KField d)) : KField d)).toAffine
  have hΔ : (shortCurve ((0 : 𝓞 (KField d)) : KField d)
      ((1 : 𝓞 (KField d)) : KField d)).Δ ≠ 0 := by
    rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; norm_num
  have hE : (shortCurve ((0 : 𝓞 (KField d)) : KField d)
      ((1 : 𝓞 (KField d)) : KField d)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have heq : W.Equation (0 : KField d) 1 := by
    dsimp only [W]; rw [shortCurve_equation_iff]; norm_num
  have hns : W.Nonsingular (0 : KField d) 1 :=
    Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ |>.mp heq
  let P : W.Point := Affine.Point.some 0 1 hns
  have hnegY : W.negY (0 : KField d) 1 = -1 := by
    simp [W, Affine.negY]
  have hney : (1 : KField d) ≠ W.negY 0 1 := by
    rw [hnegY]; intro h
    have h2 : (2 : KField d) = 0 := by linear_combination h
    exact absurd h2 (by norm_num)
  have hslope : W.slope (0 : KField d) 0 1 1 = 0 := by
    rw [Affine.slope_of_Y_ne rfl hney, hnegY]
    simp only [W, shortCurve_a₁, shortCurve_a₂, shortCurve_a₄]
    norm_num
  have h2P : (2 : ℕ) • P = -P := by
    rw [two_nsmul]
    dsimp only [P]
    rw [Affine.Point.add_self_of_Y_ne hney, Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq]
    refine ⟨?_, ?_⟩
    · rw [Affine.addX, hslope]; simp only [W, shortCurve_a₁, shortCurve_a₂]; ring
    · rw [Affine.addY, Affine.negAddY, Affine.addX, hslope]
      simp only [W, Affine.negY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃]; ring
  have h3P : (3 : ℕ) • P = 0 := by
    rw [succ_nsmul, h2P, neg_add_cancel]
  have hPne : P ≠ 0 := Affine.Point.some_ne_zero hns
  have hord3 : addOrderOf P = 3 := by
    rw [addOrderOf_eq_iff (by norm_num : 0 < 3)]
    refine ⟨h3P, fun m hm hm0 ↦ ?_⟩
    interval_cases m
    · rw [one_nsmul]; exact hPne
    · rw [h2P, neg_ne_zero]; exact hPne
  have hne2 : addOrderOf P ≠ 2 := by rw [hord3]; decide
  exact ⟨inferInstance, inferInstance, isPrincipalIdealRing_ringOfIntegers hd,
    uniqueFactorizationMonoid_ringOfIntegers hd, 0, 1, hE, P,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, h3P⟩, hPne, hne2⟩

/-! ### 3. Formal Refutations of Claim, Theorem 3, Theorem 4, and Main Theorem (Theorem 1) -/

/-- For every `d ∈ {3, 7, 11, 19, 43, 67, 163}`, all standing hypotheses hold and there exists an
elliptic curve over `𝓞 (KField d)` with a nonzero `3`-torsion point whose coordinates both lie
outside `ℤ[√(-d)]`. -/
theorem counterexample_of_mem_modFourEqOneHeegner {d : ℕ} (hd : d ∈ modFourEqOneHeegner) :
    ∃ _ : NeZero d,
      NumberField (KField d) ∧ IsPrincipalIdealRing (𝓞 (KField d)) ∧
      UniqueFactorizationMonoid (𝓞 (KField d)) ∧
      ∃ (A B : 𝓞 (KField d)),
        (shortCurve (A : KField d) (B : KField d)).IsElliptic ∧
        ∃ (x y : KField d)
          (hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y),
          IsOfFinAddOrder (Affine.Point.some x y hns) ∧
          addOrderOf (Affine.Point.some x y hns) = 3 ∧
          Affine.Point.some x y hns ≠ 0 ∧ ¬ inZsqrtd d x ∧ ¬ inZsqrtd d y := by
  have : NeZero d := ⟨ne_zero_of_mem_modFourEqOneHeegner hd⟩
  have hd_h : d ∈ TauCeti.heegnerNumbers := mem_heegnerNumbers_iff_modFour.mpr (Or.inr hd)
  refine ⟨inferInstance, inferInstance, isPrincipalIdealRing_ringOfIntegers hd_h,
    uniqueFactorizationMonoid_ringOfIntegers hd_h, counterexampleA d hd, counterexampleB d hd,
    instIsEllipticCounterexample d hd, 3 * halfGenElem d ^ 2, halfGenElem d,
    counterexample_nonsingular d hd, ?_, ?_, ?_,
    not_inZsqrtd_three_mul_halfGenElem_sq d, not_inZsqrtd_halfGenElem d⟩
  · rw [← counterexamplePoint_def d hd]; exact isOfFinAddOrder_counterexamplePoint d hd
  · rw [← counterexamplePoint_def d hd]; exact addOrderOf_counterexamplePoint d hd
  · rw [← counterexamplePoint_def d hd]; exact counterexamplePoint_ne_zero d hd

private theorem refutes_universal_over {S : Finset ℕ} {d : ℕ}
    (hdS : d ∈ S) (hd4 : d ∈ modFourEqOneHeegner) :
    ¬ ∀ d ∈ S, ∀ [NeZero d],
      NumberField (KField d) → IsPrincipalIdealRing (𝓞 (KField d)) →
      UniqueFactorizationMonoid (𝓞 (KField d)) →
      ∀ (A B : 𝓞 (KField d)), (shortCurve (A : KField d) (B : KField d)).IsElliptic →
      ∀ (P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point),
        IsOfFinAddOrder P → P ≠ 0 → addOrderOf P ≠ 2 →
        ∃ x y hns, P = Affine.Point.some x y hns ∧ inZsqrtd d x ∧ inZsqrtd d y := by
  intro H
  obtain ⟨_, hNF, hPID, hUFD, A, B, hE, x, y, hns, hord, hord3, hne, hnx, _⟩ :=
    counterexample_of_mem_modFourEqOneHeegner hd4
  have hne2 : addOrderOf (Affine.Point.some x y hns) ≠ 2 := by rw [hord3]; decide
  obtain ⟨x', y', _, hPeq, hx', _⟩ :=
    H d hdS hNF hPID hUFD A B hE (Affine.Point.some x y hns) hord hne hne2
  exact hnx (((Affine.Point.some.injEq ..).mp hPeq).1 ▸ hx')

/-- Pointwise counterexample to `ℤ[√(-d)]`-integrality of non-`2`-torsion coordinates for every
`d ∈ {3, 7, 11}`. -/
theorem claim_counterexample_forall {d : ℕ} (hd : d ∈ ({3, 7, 11} : Finset ℕ)) :
    ∃ _ : NeZero d,
      NumberField (KField d) ∧ IsPrincipalIdealRing (𝓞 (KField d)) ∧
      UniqueFactorizationMonoid (𝓞 (KField d)) ∧
      ∃ (A B : 𝓞 (KField d)),
        (shortCurve (A : KField d) (B : KField d)).IsElliptic ∧
        ∃ (x y : KField d)
          (hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y),
          IsOfFinAddOrder (Affine.Point.some x y hns) ∧
          addOrderOf (Affine.Point.some x y hns) = 3 ∧
          Affine.Point.some x y hns ≠ 0 ∧ ¬ inZsqrtd d x ∧ ¬ inZsqrtd d y := by
  have hd4 : d ∈ modFourEqOneHeegner := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    simp only [mem_modFourEqOneHeegner]; omega
  exact counterexample_of_mem_modFourEqOneHeegner hd4

/-- Formal disproof of `ℤ[√(-d)]`-integrality of non-`2`-torsion coordinates for
`D ∈ {-3, -7, -11}` under all standing and local hypotheses. -/
theorem claim_disproof :
    ¬ ∀ d ∈ ({3, 7, 11} : Finset ℕ), ∀ [NeZero d],
      NumberField (KField d) → IsPrincipalIdealRing (𝓞 (KField d)) →
      UniqueFactorizationMonoid (𝓞 (KField d)) →
      ∀ (A B : 𝓞 (KField d)), (shortCurve (A : KField d) (B : KField d)).IsElliptic →
      ∀ (P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point),
        IsOfFinAddOrder P → P ≠ 0 → addOrderOf P ≠ 2 →
        ∃ x y hns, P = Affine.Point.some x y hns ∧ inZsqrtd d x ∧ inZsqrtd d y :=
  refutes_universal_over (by decide : 3 ∈ ({3, 7, 11} : Finset ℕ))
    (by simp : (3 : ℕ) ∈ modFourEqOneHeegner)

/-- Formal disproof of `ℤ[√(-d)]`-integrality of non-`2`-torsion coordinates across the Euclidean
Heegner fields (`D ∈ {-1, -2, -3, -7, -11}`) under all standing and local hypotheses. -/
theorem thm1_disproof :
    ¬ ∀ d ∈ euclideanHeegnerNumbers, ∀ [NeZero d],
      NumberField (KField d) → IsPrincipalIdealRing (𝓞 (KField d)) →
      UniqueFactorizationMonoid (𝓞 (KField d)) →
      ∀ (A B : 𝓞 (KField d)), (shortCurve (A : KField d) (B : KField d)).IsElliptic →
      ∀ (P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point),
        IsOfFinAddOrder P → P ≠ 0 → addOrderOf P ≠ 2 →
        ∃ x y hns, P = Affine.Point.some x y hns ∧ inZsqrtd d x ∧ inZsqrtd d y :=
  refutes_universal_over (by simp : (3 : ℕ) ∈ euclideanHeegnerNumbers)
    (by simp : (3 : ℕ) ∈ modFourEqOneHeegner)

/-- Pointwise counterexample to `ℤ[√(-d)]`-integrality of non-`2`-torsion coordinates for every
non-Euclidean Heegner radicand `d ∈ {19, 43, 67, 163}`. -/
theorem thm2_counterexample_forall {d : ℕ} (hd : d ∈ nonEuclideanHeegnerNumbers) :
    ∃ _ : NeZero d,
      NumberField (KField d) ∧ IsPrincipalIdealRing (𝓞 (KField d)) ∧
      UniqueFactorizationMonoid (𝓞 (KField d)) ∧
      ∃ (A B : 𝓞 (KField d)),
        (shortCurve (A : KField d) (B : KField d)).IsElliptic ∧
        ∃ (x y : KField d)
          (hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y),
          IsOfFinAddOrder (Affine.Point.some x y hns) ∧
          addOrderOf (Affine.Point.some x y hns) = 3 ∧
          Affine.Point.some x y hns ≠ 0 ∧ ¬ inZsqrtd d x ∧ ¬ inZsqrtd d y := by
  have hd4 : d ∈ modFourEqOneHeegner := by
    simp only [mem_nonEuclideanHeegnerNumbers] at hd
    simp only [mem_modFourEqOneHeegner]; omega
  exact counterexample_of_mem_modFourEqOneHeegner hd4

/-- Formal disproof of `ℤ[√(-d)]`-integrality of non-`2`-torsion coordinates across the
non-Euclidean Heegner fields (`D ∈ {-19, -43, -67, -163}`) under all standing and local
hypotheses. -/
theorem thm2_disproof :
    ¬ ∀ d ∈ nonEuclideanHeegnerNumbers, ∀ [NeZero d],
      NumberField (KField d) → IsPrincipalIdealRing (𝓞 (KField d)) →
      UniqueFactorizationMonoid (𝓞 (KField d)) →
      ∀ (A B : 𝓞 (KField d)), (shortCurve (A : KField d) (B : KField d)).IsElliptic →
      ∀ (P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point),
        IsOfFinAddOrder P → P ≠ 0 → addOrderOf P ≠ 2 →
        ∃ x y hns, P = Affine.Point.some x y hns ∧ inZsqrtd d x ∧ inZsqrtd d y :=
  refutes_universal_over (by simp : (19 : ℕ) ∈ nonEuclideanHeegnerNumbers)
    (by simp : (19 : ℕ) ∈ modFourEqOneHeegner)

/-- Pointwise counterexample to `ℤ[√(-d)]`-integrality of non-`2`-torsion coordinates for every
`d ∈ {3, 7, 11, 19, 43, 67, 163}` with `-d ≡ 1 (mod 4)`. -/
theorem main_thm_counterexample_forall {d : ℕ} (hd : d ∈ modFourEqOneHeegner) :
    ∃ _ : NeZero d,
      NumberField (KField d) ∧ IsPrincipalIdealRing (𝓞 (KField d)) ∧
      UniqueFactorizationMonoid (𝓞 (KField d)) ∧
      ∃ (A B : 𝓞 (KField d)),
        (shortCurve (A : KField d) (B : KField d)).IsElliptic ∧
        ∃ (x y : KField d)
          (hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular x y),
          IsOfFinAddOrder (Affine.Point.some x y hns) ∧
          addOrderOf (Affine.Point.some x y hns) = 3 ∧
          Affine.Point.some x y hns ≠ 0 ∧ ¬ inZsqrtd d x ∧ ¬ inZsqrtd d y :=
  counterexample_of_mem_modFourEqOneHeegner hd

/-- Formal disproof of universal `ℤ[√(-d)]`-integrality of non-`2`-torsion coordinates across all
nine class-number-one imaginary quadratic fields under all standing and local hypotheses. -/
theorem main_thm_disproof :
    ¬ ∀ d ∈ TauCeti.heegnerNumbers, ∀ [NeZero d],
      NumberField (KField d) → IsPrincipalIdealRing (𝓞 (KField d)) →
      UniqueFactorizationMonoid (𝓞 (KField d)) →
      ∀ (A B : 𝓞 (KField d)), (shortCurve (A : KField d) (B : KField d)).IsElliptic →
      ∀ (P : (shortCurve (A : KField d) (B : KField d)).toAffine.Point),
        IsOfFinAddOrder P → P ≠ 0 → addOrderOf P ≠ 2 →
        ∃ x y hns, P = Affine.Point.some x y hns ∧ inZsqrtd d x ∧ inZsqrtd d y :=
  refutes_universal_over (by simp : (3 : ℕ) ∈ TauCeti.heegnerNumbers)
    (by simp : (3 : ℕ) ∈ modFourEqOneHeegner)

/-! ### 4. Rational-Integer-Coefficient 2-Torsion Counterexample (Illustrating the Remark) -/

/-- For every `d ∈ {3, 7, 11, 19, 43, 67, 163}`, even the rational-integer Weierstrass curve
`y² = x³ + (k - 1) x + k` with `k = (1 + d) / 4 ∈ ℤ` is elliptic and has the `2`-torsion point
`((1 + √(-d)) / 2, 0)` whose `x`-coordinate does not lie in `ℤ[√(-d)]`, illustrating why
`2`-torsion points are explicitly excluded from the integrality claims. -/
theorem integral_coeff_two_torsion_counterexample {d : ℕ} (hd : d ∈ modFourEqOneHeegner) :
    ∃ _ : NeZero d,
      NumberField (KField d) ∧ IsPrincipalIdealRing (𝓞 (KField d)) ∧
      UniqueFactorizationMonoid (𝓞 (KField d)) ∧
      ∃ (A B : ℤ),
        (shortCurve (A : KField d) (B : KField d)).IsElliptic ∧
        ∃ (hns : (shortCurve (A : KField d) (B : KField d)).toAffine.Nonsingular
          (halfGenElem d) 0),
          IsOfFinAddOrder (Affine.Point.some (halfGenElem d) 0 hns) ∧
          addOrderOf (Affine.Point.some (halfGenElem d) 0 hns) = 2 ∧
          Affine.Point.some (halfGenElem d) 0 hns ≠ 0 ∧ ¬ inZsqrtd d (halfGenElem d) := by
  have : NeZero d := ⟨ne_zero_of_mem_modFourEqOneHeegner hd⟩
  have hd_h : d ∈ TauCeti.heegnerNumbers := mem_heegnerNumbers_iff_modFour.mpr (Or.inr hd)
  have hd4 : (-(d : ℤ)) % 4 = 1 := mod_four_eq_one_of_mem_modFourEqOneHeegner hd
  let k : ℤ := (1 + (d : ℤ)) / 4
  have hk_pos : 1 ≤ k := by
    simp only [mem_modFourEqOneHeegner] at hd; dsimp [k]; omega
  have hdisc_int : 4 * (k - 1) ^ 3 + 27 * k ^ 2 > 0 := by nlinarith
  have hdisc_ne : (4 * ((k - 1 : ℤ) : KField d) ^ 3 + 27 * (k : KField d) ^ 2) ≠ 0 := by
    have hcast :
        (4 * ((k - 1 : ℤ) : KField d) ^ 3 + 27 * (k : KField d) ^ 2) =
          (((4 * (k - 1) ^ 3 + 27 * k ^ 2 : ℤ) : KField d)) := by
      push_cast; ring
    rw [hcast, Int.cast_ne_zero]; omega
  have hΔ : (shortCurve ((k - 1 : ℤ) : KField d) (k : KField d)).Δ ≠ 0 := by
    rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; exact mul_ne_zero (by norm_num) hdisc_ne
  have hE : (shortCurve ((k - 1 : ℤ) : KField d) (k : KField d)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have heq : (shortCurve ((k - 1 : ℤ) : KField d) (k : KField d)).toAffine.Equation
      (halfGenElem d) 0 := by
    rw [shortCurve_equation_iff]; push_cast
    have hquad := halfGenElem_sq_sub_self_add d hd4
    have hk_eq : (((1 + (d : ℤ)) / 4 : ℤ) : KField d) = (k : KField d) := rfl
    rw [hk_eq] at hquad
    linear_combination (norm := ring) -(halfGenElem d + 1) * hquad
  have hns : (shortCurve ((k - 1 : ℤ) : KField d) (k : KField d)).toAffine.Nonsingular
      (halfGenElem d) 0 :=
    Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ |>.mp heq
  let P : (shortCurve ((k - 1 : ℤ) : KField d) (k : KField d)).toAffine.Point :=
    Affine.Point.some (halfGenElem d) 0 hns
  have h2P : (2 : ℕ) • P = 0 := by
    rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])
  have hord2 : addOrderOf P = 2 := by
    rw [addOrderOf_eq_iff (by norm_num : 0 < 2)]
    refine ⟨h2P, fun m hm hm0 ↦ ?_⟩
    interval_cases m; rw [one_nsmul]; exact Affine.Point.some_ne_zero hns
  exact ⟨inferInstance, inferInstance, isPrincipalIdealRing_ringOfIntegers hd_h,
    uniqueFactorizationMonoid_ringOfIntegers hd_h, k - 1, k, hE, hns,
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, h2P⟩, hord2,
    Affine.Point.some_ne_zero hns, not_inZsqrtd_halfGenElem d⟩

end Papers.arxiv_2509_07524
