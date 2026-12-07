module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, "Operator-isomorphism
   pairs and Zak transform methods for the study of Gabor systems", arXiv:2502.08358 (v2),
   https://arxiv.org/abs/2502.08358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08358.OperatorPairs
public import Papers.arxiv_2502_08358.ZakTransform
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

/-!
# Zak Transform and Gabor Frame Analysis for Hermite Functions

Formalization of Section 6 (including Subsections 6.1 and 6.3) of Markus Faulhuber,
*Operator-isomorphism pairs and Zak transform methods for the study of Gabor systems*
(`arXiv:2502.08358v2`, 2025): Zak zeros of the `2π`-normalized Hermite functions `h_n`, Lemvig's
vanishing identity for `Z (D_{√2}⁻¹ h_{4ℓ+2})` at `(1/4, 1/2)` and `(3/4, 1/2)`, unitary
equivalence of two-window `ℤ²` systems with lattice unions, non-frame theorems for
`G(h_{4ℓ+2}, (1/√2) ℤ²)` and `G(h_{4ℓ+2}, (1/√2) R_r ℤ²)`, the alternative proof via
`G(h_{4ℓ+2}, ℤ² ∪ (ℤ + 1/2)²)` and converse zero existence, and the double over-sampling
frame criterion on `Λ ∪ (Λ + z)`.

## Main declarations

- Hermite windows & FrFT eigenfunction law: `hermiteFun`, `hermiteLp`, `inWienerSpace_hermiteFun`,
  `fourier_hermiteFun`, `frftOp_hermiteLp`.
- Zak zeros of Hermite functions & Lemvig's identity: `zak_hermiteFun_zero_zero_eq`,
  `zak_hermiteFun_zero_zero_of_not_four_dvd`, `zak_hermiteFun_four_mul_add_two_zeros`,
  `zak_hermiteFun_zero_half_half`, `zak_hermiteFun_zero_zero_pos`,
  `zak_dilateInv_sqrtTwo_hermiteFun_quarter_half`,
  `zak_dilateInv_sqrtTwo_hermiteFun_three_quarters_half`.
- Lattice decompositions, unitary equivalences & non-frame theorems: `latticeZ2`,
  `latticeZ2HalfX`, `latticeZ2HalfBoth`, `latticeSqrtTwoInv`, `shiftedDilateHermiteWindow`,
  `not_isGaborSystemFrame_shiftedDilateHermite`, `isGaborSystemFrame_twoShift_iff_union`,
  `dilatePlane_sqrtTwo_union_eq_latticeSqrtTwoInv`,
  `not_isSingleGaborFrame_hermite_latticeSqrtTwoInv`, `not_isGaborFrame_hermite_inv_sqrtTwo`,
  `not_isSingleGaborFrame_hermite_rot_latticeSqrtTwoInv`.
- Alternative proof & converse zero existence (Subsection 6.1):
  `not_isSingleGaborFrame_hermite_quincunx`, `rotPlaneClockwise_pi_div_four_latticeSqrtTwoInv`,
  `exists_zak_zero_half_x_of_not_isSingleGaborFrame`,
  `exists_zak_zero_half_x_dilateInv_hermite`.
- Double over-sampling Gabor frame criterion (Subsection 6.3):
  `isSingleGaborFrame_doubleOversampling_of_no_common_zak_zero`,
  `isSingleGaborFrame_doubleOversampling_of_zeros_subset_quincunx`,
  `isSingleGaborFrame_doubleOversampling_symplectic`.

## Source correspondence

From `Zak_SampTA_Faulhuber.tex` (`arXiv:2502.08358v2`, Section 6):
- Equation (91) & Section 6 (`lines 91, 272–276`): `hermiteFun`, `hermiteLp`,
  `zak_hermiteFun_zero_zero_eq`, `zak_hermiteFun_zero_zero_of_not_four_dvd` (`eq:zero_PSF`),
  `zak_hermiteFun_zero_half_half`, `zak_hermiteFun_zero_zero_pos`.
- Equation (`\label{eq:Zak_h4m+2_Lem}`, line 286):
  `zak_dilateInv_sqrtTwo_hermiteFun_quarter_half`,
  `zak_dilateInv_sqrtTwo_hermiteFun_three_quarters_half`.
- Equations (293)–(310) & Theorem (`line 317`): `shiftedDilateHermiteWindow`,
  `not_isGaborSystemFrame_shiftedDilateHermite`, `isGaborSystemFrame_twoShift_iff_union`,
  `dilatePlane_sqrtTwo_union_eq_latticeSqrtTwoInv`,
  `not_isSingleGaborFrame_hermite_latticeSqrtTwoInv`, `not_isGaborFrame_hermite_inv_sqrtTwo`.
- Lemma (`line 318`) & Corollary (`line 325`): `frftOp_hermiteLp`,
  `not_isSingleGaborFrame_hermite_rot_latticeSqrtTwoInv`.
- Subsection 6.1 (`lines 332–361`): `zak_hermiteFun_four_mul_add_two_zeros` (`eq:zeros_h4l+2`),
  `not_isSingleGaborFrame_hermite_quincunx` (Proposition, line 342),
  `rotPlaneClockwise_pi_div_four_latticeSqrtTwoInv` (eq. 347),
  `exists_zak_zero_half_x_of_not_isSingleGaborFrame`,
  `exists_zak_zero_half_x_dilateInv_hermite` (eq. 361).
- Subsection 6.3 (`lines 406–415`):
  `isSingleGaborFrame_doubleOversampling_of_no_common_zak_zero`,
  `isSingleGaborFrame_doubleOversampling_of_zeros_subset_quincunx`,
  `isSingleGaborFrame_doubleOversampling_symplectic`.

## Formalization Notes

In Subsection 6.3 (`line 413`), the double over-sampling condition is written
`z ∉ (ℤ + 1/2)²`; for `z ∈ ℤ²` the union `ℤ² ∪ (ℤ² + z)` collapses to `ℤ²`, which is
single-density and fails to be a frame whenever `Z g(0, 0) = 0`. The exact non-overlap and
non-vanishing condition for windows with zeros in `ℤ² ∪ (ℤ + 1/2)²` is
`z ∉ ℤ² ∪ (ℤ + 1/2)²` (`isSingleGaborFrame_doubleOversampling_of_zeros_subset_quincunx`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

namespace Papers.arxiv_2502_08358

private lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'

/-! ### 1. Hermite Windows, Parity, Fourier Transform, and FrFT Eigenfunctions -/

/-- The `n`-th `2π`-normalized complex-valued Hermite function `h_n : ℝ → ℂ`. -/
def hermiteFun (n : ℕ) (t : ℝ) : ℂ :=
  (TauCeti.twoPiHermiteFunction n t : ℂ)

/-- Definitional unfolding of `hermiteFun`. -/
theorem hermiteFun_def (n : ℕ) (t : ℝ) :
    hermiteFun n t = (TauCeti.twoPiHermiteFunction n t : ℂ) := by rfl

/-- Pointwise evaluation of `hermiteFun`. -/
@[simp, grind =]
theorem hermiteFun_apply (n : ℕ) (t : ℝ) :
    hermiteFun n t = (TauCeti.twoPiHermiteFunction n t : ℂ) := by rfl

/-- The `n`-th `2π`-normalized Hermite function as an element of `L²(ℝ, ℂ)`. -/
def hermiteLp (n : ℕ) : L2R :=
  TauCeti.twoPiHermiteFunctionLp ℂ n

/-- Definitional unfolding of `hermiteLp`. -/
theorem hermiteLp_def (n : ℕ) :
    hermiteLp n = TauCeti.twoPiHermiteFunctionLp ℂ n := by rfl

/-- Reflection symmetry `h_n(-t) = (-1)^n h_n(t)`. -/
theorem hermiteFun_neg (n : ℕ) (t : ℝ) :
    hermiteFun n (-t) = (-1 : ℂ) ^ n * hermiteFun n t := by
  simp only [hermiteFun_apply, TauCeti.twoPiHermiteFunction_def, mul_neg,
    TauCeti.hermiteFunction_neg]
  push_cast
  ring

/-- For even `n = 2 * k`, `h_{2k}` is an even function. -/
theorem hermiteFun_even (k : ℕ) (t : ℝ) :
    hermiteFun (2 * k) (-t) = hermiteFun (2 * k) t := by
  rw [hermiteFun_neg, pow_mul, neg_one_sq, one_pow, one_mul]

/-- For odd `n = 2 * k + 1`, `h_{2k+1}` is an odd function. -/
theorem hermiteFun_odd (k : ℕ) (t : ℝ) :
    hermiteFun (2 * k + 1) (-t) = -hermiteFun (2 * k + 1) t := by
  rw [hermiteFun_neg, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

/-- Every `2π`-normalized Hermite function belongs to the continuous Wiener space `W₀(ℝ)`. -/
theorem inWienerSpace_hermiteFun (n : ℕ) : InWienerSpace (hermiteFun n) := by
  have hcoe : (⇑(TauCeti.twoPiHermiteSchwartzMap n) : ℝ → ℂ) = hermiteFun n := by
    ext t
    rw [TauCeti.coe_twoPiHermiteSchwartzMap, hermiteFun_apply]
  rw [← hcoe]
  exact InWienerSpace.of_schwartz (TauCeti.twoPiHermiteSchwartzMap n)

/-- Embedding `hermiteFun n` into `L²(ℝ, ℂ)` yields `hermiteLp n`. -/
theorem toLp_hermiteFun (n : ℕ) :
    (inWienerSpace_hermiteFun n).memWienerShiftSpace.memLp_two.toLp (hermiteFun n) =
      hermiteLp n := by
  have hcoe : (⇑(TauCeti.twoPiHermiteSchwartzMap n) : ℝ → ℂ) = hermiteFun n := by
    ext t
    rw [TauCeti.coe_twoPiHermiteSchwartzMap, hermiteFun_apply]
  rw [hermiteLp_def, ← TauCeti.toLp_twoPiHermiteSchwartzMap n]
  exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq hcoe.symm)

/-- Fourier eigenvalue identity `𝓕 h_n = (-i)^n h_n`. -/
theorem fourier_hermiteFun (n : ℕ) (ξ : ℝ) :
    𝓕 (hermiteFun n) ξ = (-Complex.I) ^ n * hermiteFun n ξ := by
  rw [hermiteFun_def]
  exact congrFun (TauCeti.fourier_twoPiHermiteFunction n) ξ

/-- Fractional Fourier transform eigenvalue identity (`Zak_SampTA_Faulhuber.tex`, line 318):
`ℱ_r h_n = exp(-i r n) h_n` in `L²(ℝ, ℂ)` for every `n : ℕ` and `r : ℝ`. -/
theorem frftOp_hermiteLp (r : ℝ) (n : ℕ) :
    frftOp r (hermiteLp n) = Complex.exp (-Complex.I * (r : ℂ) * (n : ℂ)) • hermiteLp n := by
  rw [frftOp_apply, hermiteLp_def]
  exact Gabor.fractionalFourier_twoPiHermiteFunctionLp r n

/-! ### 2. Zak Zeros of Hermite Functions and Lemvig's Identity -/

/-- Eigenvalue equation at the origin (`eq:zero_PSF`, line 274):
`(Z h_n)(0, 0) = (-i)^n (Z h_n)(0, 0)`. -/
theorem zak_hermiteFun_zero_zero_eq (n : ℕ) :
    zak (hermiteFun n) 0 0 = (-Complex.I) ^ n * zak (hermiteFun n) 0 0 := by
  have hF : 𝓕 (hermiteFun n) = fun ξ ↦ (-Complex.I) ^ n * hermiteFun n ξ :=
    funext (fourier_hermiteFun n)
  have h0 := zak_zero_zero_eq_zak_fourier (inWienerSpace_hermiteFun n)
    (hF ▸ inWienerSpace_iff.mpr ⟨continuous_const.mul (inWienerSpace_hermiteFun n).continuous,
      (inWienerSpace_hermiteFun n).memWienerShiftSpace.const_mul _⟩)
  rw [hF, zak_const_mul] at h0
  exact h0

private lemma neg_I_pow_ne_one_of_not_four_dvd {n : ℕ} (hn : ¬ 4 ∣ n) :
    (-Complex.I) ^ n ≠ 1 := by
  have hmod : n % 4 ≠ 0 := fun h0 ↦ hn (Nat.dvd_of_mod_eq_zero h0)
  have hpow : (-Complex.I) ^ n = (-Complex.I) ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul]
    have h4 : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by simp [Complex.I_sq]
        _ = 1 := by norm_num
    rw [h4, one_pow, one_mul]
  rw [hpow]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by positivity)
  interval_cases h : n % 4
  · exact False.elim (hmod rfl)
  · intro heq
    have him := congrArg Complex.im heq
    norm_num at him
  · norm_num [Complex.I_sq]
  · have h3 : (-Complex.I) ^ 3 = Complex.I := by
      calc (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
        _ = (-1 : ℂ) * (-Complex.I) := by simp [Complex.I_sq]
        _ = Complex.I := by ring
    rw [h3]
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him

/-- Vanishing at `(0, 0)` for `n ∉ 4 ℕ₀` (`eq:zero_PSF`, line 274):
if `¬ (4 ∣ n)`, then `(Z h_n)(0, 0) = 0`. -/
theorem zak_hermiteFun_zero_zero_of_not_four_dvd {n : ℕ} (hn : ¬ 4 ∣ n) :
    zak (hermiteFun n) 0 0 = 0 := by
  have heq := zak_hermiteFun_zero_zero_eq n
  have hsub : (1 - (-Complex.I) ^ n) * zak (hermiteFun n) 0 0 = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hsub with h1 | hz
  · exfalso
    apply neg_I_pow_ne_one_of_not_four_dvd hn
    linear_combination -h1
  · exact hz

/-- Both `(0, 0)` and `(1/2, 1/2)` are Zak zeros of `h_{4ℓ+2}` (`eq:zeros_h4l+2`, line 332). -/
theorem zak_hermiteFun_four_mul_add_two_zeros (ℓ : ℕ) :
    zak (hermiteFun (4 * ℓ + 2)) 0 0 = 0 ∧
      zak (hermiteFun (4 * ℓ + 2)) (1 / 2) (1 / 2) = 0 := by
  refine ⟨zak_hermiteFun_zero_zero_of_not_four_dvd (by omega), ?_⟩
  have heven : ∀ t : ℝ, hermiteFun (4 * ℓ + 2) (-t) = hermiteFun (4 * ℓ + 2) t := by
    have h2 : 4 * ℓ + 2 = 2 * (2 * ℓ + 1) := by ring
    rw [h2]
    exact hermiteFun_even (2 * ℓ + 1)
  exact zak_half_half_eq_zero_of_even heven

/-- The Gaussian `h_0` vanishes at `(1/2, 1/2)` under the Zak transform (line 276). -/
theorem zak_hermiteFun_zero_half_half : zak (hermiteFun 0) (1 / 2) (1 / 2) = 0 :=
  zak_half_half_eq_zero_of_even (hermiteFun_even 0)

/-- The Gaussian `h_0` has strictly positive real Zak transform at `(0, 0)` (line 276). -/
theorem zak_hermiteFun_zero_zero_pos : 0 < (zak (hermiteFun 0) 0 0).re := by
  have hsum := summable_zakTerm (inWienerSpace_hermiteFun 0).memWienerShiftSpace 0 0
  have hmap := Complex.reCLM.map_tsum hsum
  rw [← zak_def, Complex.reCLM_apply] at hmap
  rw [hmap]
  let c : ℝ := Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi)
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  have hterm : ∀ k : ℤ, Complex.reCLM
      (hermiteFun 0 ((k : ℝ) - 0) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ) * (k : ℂ))) =
      c * Real.exp (-Real.pi * (k : ℝ) ^ 2) := fun k ↦ by
    rw [Complex.reCLM_apply, sub_zero, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, hermiteFun_apply, TauCeti.twoPiHermiteFunction_zero,
      Complex.ofReal_re]
  rw [tsum_congr hterm, tsum_mul_left]
  have hsum_r : Summable (fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2)) := by
    have h1 := Complex.reCLM.summable hsum
    have h2 : (fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2)) =
        fun k : ℤ ↦ c⁻¹ * Complex.reCLM (hermiteFun 0 ((k : ℝ) - 0) *
          Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ) * (k : ℂ))) := by
      ext k
      rw [hterm, inv_mul_cancel_left₀ hc_pos.ne']
    rw [h2]
    exact h1.mul_left c⁻¹
  have h0_lt : 0 < ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2) :=
    hsum_r.tsum_pos (fun k ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  exact mul_pos hc_pos h0_lt

private lemma inWienerSpace_const_mul_hermiteFun_comp_mul (c : ℂ) {s : ℝ} (hs : s ≠ 0) (n : ℕ) :
    InWienerSpace (fun x : ℝ ↦ c * hermiteFun n (s * x)) := by
  let φ : 𝓢(ℝ, ℂ) := TauCeti.twoPiHermiteSchwartzMap n
  have hφ : ∀ y : ℝ, φ y = hermiteFun n y := fun y ↦ by
    rw [TauCeti.coe_twoPiHermiteSchwartzMap, hermiteFun_apply]
  have hcont : Continuous (fun x : ℝ ↦ c * hermiteFun n (s * x)) :=
    continuous_const.mul
      ((inWienerSpace_hermiteFun n).continuous.comp (continuous_const.mul continuous_id))
  let C₀ : ℝ := (SchwartzMap.seminorm ℝ 0 0) φ
  let C₂ : ℝ := (SchwartzMap.seminorm ℝ 2 0) φ
  let C : ℝ := ‖c‖ * (C₀ + C₂ / s ^ 2)
  refine inWienerSpace_iff.mpr ⟨hcont, Gabor.memWienerShiftSpace_of_inv_one_add_sq
    hcont.aestronglyMeasurable (C := C) (by positivity) fun x ↦ ?_⟩
  rw [le_div_iff₀ (by positivity), norm_mul]
  have h0 : ‖hermiteFun n (s * x)‖ ≤ C₀ := by
    rw [← hφ]
    simpa [C₀] using φ.le_seminorm ℝ 0 0 (s * x)
  have h2 : |s * x| ^ 2 * ‖hermiteFun n (s * x)‖ ≤ C₂ := by
    rw [← hφ]
    simpa [C₂, Real.norm_eq_abs] using φ.le_seminorm ℝ 2 0 (s * x)
  have hsq : |s * x| ^ 2 = s ^ 2 * x ^ 2 := by
    rw [sq_abs]
    ring
  have hx2 : x ^ 2 * ‖hermiteFun n (s * x)‖ ≤ C₂ / s ^ 2 := by
    rw [le_div_iff₀' (sq_pos_of_ne_zero hs)]
    rw [hsq, mul_assoc] at h2
    exact h2
  have hsum : (1 + x ^ 2) * ‖hermiteFun n (s * x)‖ ≤ C₀ + C₂ / s ^ 2 := by
    linarith
  calc (‖c‖ * ‖hermiteFun n (s * x)‖) * (1 + x ^ 2)
      = ‖c‖ * ((1 + x ^ 2) * ‖hermiteFun n (s * x)‖) := by ring
    _ ≤ ‖c‖ * (C₀ + C₂ / s ^ 2) := mul_le_mul_of_nonneg_left hsum (norm_nonneg c)

private lemma inWienerSpace_dilateInv_sqrtTwo_hermiteFun (n : ℕ) :
    InWienerSpace (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun n)) := by
  have heq : Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun n) =
      fun x : ℝ ↦ ((Real.sqrt (Real.sqrt 2)⁻¹)⁻¹ : ℂ) * hermiteFun n (Real.sqrt 2 * x) := by
    ext x
    rw [Gabor.dilateFun_apply, div_inv_eq_mul, mul_comm x]
  rw [heq]
  exact inWienerSpace_const_mul_hermiteFun_comp_mul _ sqrt_two_ne_zero n

private lemma int_tsum_split_even_odd {F : ℤ → ℂ} (hF : Summable F) :
    ∑' k : ℤ, F k = (∑' m : ℤ, F (2 * m)) + (∑' m : ℤ, F (2 * m + 1)) := by
  let e : ℤ ⊕ ℤ ≃ ℤ :=
    { toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
      invFun := fun k ↦ if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr ((k - 1) / 2)
      left_inv := fun s ↦ by
        rcases s with m | m
        · simp
        · simp
      right_inv := fun k ↦ by
        rcases Int.emod_two_eq_zero_or_one k with h0 | h1
        · simp only [h0, ↓reduceIte, Sum.elim_inl]
          exact Int.mul_ediv_cancel_of_emod_eq_zero h0
        · have hne : k % 2 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, Sum.elim_inr]
          have hsub : (k - 1) % 2 = 0 := by omega
          have hdiv := Int.mul_ediv_cancel_of_emod_eq_zero hsub
          omega }
  have hinj0 : Function.Injective (fun m : ℤ ↦ 2 * m) := fun a b h ↦ by dsimp at h; omega
  have hinj1 : Function.Injective (fun m : ℤ ↦ 2 * m + 1) := fun a b h ↦ by dsimp at h; omega
  rw [← e.tsum_eq F, (hF.comp_injective hinj0).tsum_sum (hF.comp_injective hinj1)]
  rfl

private lemma quarter_half_phase_eq :
    Complex.exp (2 * Real.pi * Complex.I * (1 / 4) * (1 / 2)) *
      (1 - Complex.I) * (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = -1 := by
  have hpi4 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 4) * (1 / 2)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 4) * (1 / 2) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr sqrt_two_ne_zero
  rw [hpi4]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_inv]
  calc (((Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I) * (1 - Complex.I) *
          -((Real.sqrt 2 : ℂ)⁻¹))
      = -(((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) / 2 * (1 - Complex.I ^ 2)) := by ring
    _ = -(1 / 2 * (1 - (-1))) := by rw [mul_inv_cancel₀ hne, Complex.I_sq]
    _ = -1 := by ring

private lemma fourier_dilateInv_sqrtTwo_hermiteFun_four_mul_add_two (ℓ : ℕ) :
    𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) = fun ξ : ℝ ↦
      -(((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        hermiteFun (4 * ℓ + 2) ((Real.sqrt 2)⁻¹ * ξ) := by
  have hs_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr sqrt_two_pos
  ext ξ
  rw [Gabor.fourier_dilateFun hs_pos, fourier_hermiteFun]
  have hpow : (-Complex.I) ^ (4 * ℓ + 2) = -1 := by
    rw [pow_add, pow_mul]
    have h4 : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by simp [Complex.I_sq]
        _ = 1 := by norm_num
    rw [h4, one_pow, one_mul]
    simp [Complex.I_sq]
  rw [hpow]
  ring

private lemma quarter_half_odd_term_eq (ℓ : ℕ) (m : ℤ) :
    (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))
        (((2 * (-m) + 1 : ℤ) : ℝ) - 1 / 2) *
      Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * ((2 * (-m) + 1 : ℤ) : ℝ))) =
    (-Complex.I) *
      (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))
          (((2 * m : ℤ) : ℝ) - 1 / 2) *
        Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * ((2 * m : ℤ) : ℝ))) := by
  rw [fourier_dilateInv_sqrtTwo_hermiteFun_four_mul_add_two]
  dsimp only
  have harg : (Real.sqrt 2)⁻¹ * (((2 * (-m) + 1 : ℤ) : ℝ) - 1 / 2) =
      -((Real.sqrt 2)⁻¹ * (((2 * m : ℤ) : ℝ) - 1 / 2)) := by
    push_cast; ring
  have heven_h : ∀ t : ℝ, hermiteFun (4 * ℓ + 2) (-t) = hermiteFun (4 * ℓ + 2) t := by
    have h2 : 4 * ℓ + 2 = 2 * (2 * ℓ + 1) := by ring
    rw [h2]
    exact hermiteFun_even (2 * ℓ + 1)
  rw [harg, heven_h]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * ((2 * (-m) + 1 : ℤ) : ℝ)) =
      (-Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * ((2 * m : ℤ) : ℝ)) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (-((1 / 4 : ℝ) : ℂ)) *
          (((2 * (-m) + 1 : ℤ) : ℝ) : ℂ) =
        -(Real.pi / 2 * Complex.I) +
          (2 * (Real.pi : ℂ) * Complex.I * (-((1 / 4 : ℝ) : ℂ)) *
              (((2 * m : ℤ) : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) := by
      push_cast; ring
    have h2 : Complex.exp (-(Real.pi / 2 * Complex.I)) = -Complex.I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have h3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1, Complex.exp_add, Complex.exp_add, h2, h3, mul_one]
  rw [hexp]
  ring

private lemma quarter_half_even_term_eq (ℓ : ℕ) (m : ℤ) :
    (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))
        (((2 * m : ℤ) : ℝ) - 1 / 2) *
      Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * ((2 * m : ℤ) : ℝ))) =
    -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)) ((m : ℝ) - 1 / 4) *
        Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℝ) * (m : ℝ))) := by
  have hs_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr sqrt_two_pos
  rw [fourier_dilateInv_sqrtTwo_hermiteFun_four_mul_add_two, Gabor.dilateFun_apply,
    div_inv_eq_mul, mul_comm ((m : ℝ) - 1 / 4)]
  dsimp only
  have harg : (Real.sqrt 2)⁻¹ * (((2 * m : ℤ) : ℝ) - 1 / 2) =
      Real.sqrt 2 * ((m : ℝ) - 1 / 4) := by
    have hsq : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      rw [inv_mul_eq_iff_eq_mul₀ sqrt_two_ne_zero, Real.mul_self_sqrt zero_le_two]
    push_cast
    calc (Real.sqrt 2)⁻¹ * (2 * (m : ℝ) - 1 / 2)
        = ((Real.sqrt 2)⁻¹ * 2) * ((m : ℝ) - 1 / 4) := by ring
      _ = Real.sqrt 2 * ((m : ℝ) - 1 / 4) := by rw [hsq]
  rw [harg]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * ((2 * m : ℤ) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℝ) * (m : ℝ)) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (-((1 / 4 : ℝ) : ℂ)) *
          (((2 * m : ℤ) : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * ((m : ℝ) : ℂ) +
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-m), mul_one]
  rw [hexp]
  have hcoeff : -(((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt 2)⁻¹)⁻¹ : ℂ) := by
    have hsq : Real.sqrt (Real.sqrt 2)⁻¹ * Real.sqrt (Real.sqrt 2)⁻¹ = (Real.sqrt 2)⁻¹ :=
      Real.mul_self_sqrt hs_pos.le
    have hne : ((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hs_pos)
    have hsqc : ((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hsq
    rw [← hsqc]
    calc -(((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = -(((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((Real.sqrt (Real.sqrt 2)⁻¹ : ℝ) : ℂ)⁻¹)) := by
            rw [mul_inv_cancel₀ hne, mul_one]
      _ = _ := by
            ring
  rw [hcoeff]
  ring

private lemma zak_fourier_dilateInv_quarter_neg_quarter (ℓ : ℕ) :
    zak (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))) (1 / 2) (-(1 / 4)) =
      (1 - Complex.I) *
        ∑' m : ℤ,
          (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))
              (((2 * m : ℤ) : ℝ) - 1 / 2) *
            Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * ((2 * m : ℤ) : ℝ))) := by
  have hs_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr sqrt_two_pos
  have hFg_wiener :
      InWienerSpace (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))) := by
    rw [fourier_dilateInv_sqrtTwo_hermiteFun_four_mul_add_two]
    exact inWienerSpace_const_mul_hermiteFun_comp_mul _ hs_pos.ne' (4 * ℓ + 2)
  have hF_sum := summable_zakTerm hFg_wiener.memWienerShiftSpace (1 / 2) (-(1 / 4))
  rw [zak_def, int_tsum_split_even_odd hF_sum]
  conv_lhs => arg 2; rw [← (Equiv.neg ℤ).tsum_eq]
  push_cast
  have hodd :
      (∑' c : ℤ, 𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))
          (((2 * (Equiv.neg ℤ c) + 1 : ℤ) : ℝ) - 1 / 2) *
        Complex.exp (2 * Real.pi * Complex.I * (-((1 / 4 : ℝ) : ℂ)) *
          ((2 * (Equiv.neg ℤ c) + 1 : ℤ) : ℂ))) =
      (-Complex.I) * ∑' m : ℤ,
        (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))
            (((2 * m : ℤ) : ℝ) - 1 / 2) *
          Complex.exp (2 * Real.pi * Complex.I * (-((1 / 4 : ℝ) : ℂ)) * ((2 * m : ℤ) : ℂ))) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by simpa [Equiv.neg_apply] using quarter_half_odd_term_eq ℓ m
  push_cast at hodd ⊢
  rw [hodd]; ring

/-- **Lemvig's zero identity** (`eq:Zak_h4m+2_Lem`, line 286):
`Z (D_{√2}⁻¹ h_{4ℓ+2})(1/4, 1/2) = 0` for every `ℓ : ℕ`. -/
theorem zak_dilateInv_sqrtTwo_hermiteFun_quarter_half (ℓ : ℕ) :
    zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) (1 / 4) (1 / 2) = 0 := by
  have hs_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr sqrt_two_pos
  have hg_wiener : InWienerSpace (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) :=
    inWienerSpace_dilateInv_sqrtTwo_hermiteFun (4 * ℓ + 2)
  have hFg_wiener :
      InWienerSpace (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))) := by
    rw [fourier_dilateInv_sqrtTwo_hermiteFun_four_mul_add_two]
    exact inWienerSpace_const_mul_hermiteFun_comp_mul _ hs_pos.ne' (4 * ℓ + 2)
  have hpois := zak_fourier hg_wiener hFg_wiener (1 / 4) (1 / 2)
  have hself :
      zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) (1 / 4) (1 / 2) =
        -zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) (1 / 4) (1 / 2) := by
    calc zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) (1 / 4) (1 / 2)
        = Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
            zak (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))))
              (1 / 2) (-(1 / 4)) := hpois
      _ = Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
            ((1 - Complex.I) * ∑' m : ℤ,
              (𝓕 (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)))
                  (((2 * m : ℤ) : ℝ) - 1 / 2) *
                Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ)) * ((2 * m : ℤ) : ℝ)))) := by
          rw [zak_fourier_dilateInv_quarter_neg_quarter]
      _ = Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
            ((1 - Complex.I) * ∑' m : ℤ,
              (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)) ((m : ℝ) - 1 / 4) *
                  Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℝ) * (m : ℝ))))) := by
          rw [tsum_congr fun m ↦ quarter_half_even_term_eq ℓ m]
      _ = (Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
            (1 - Complex.I) * (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            ∑' m : ℤ,
              (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2)) ((m : ℝ) - 1 / 4) *
                Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℝ) * (m : ℝ))) := by
          rw [tsum_mul_left, ← mul_assoc, ← mul_assoc]
      _ = (-1) *
            zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) (1 / 4) (1 / 2) := by
          rw [show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) *
                ((1 / 2 : ℝ) : ℂ)) * (1 - Complex.I) * (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = -1 by
              simpa using quarter_half_phase_eq, zak_def]
          push_cast
          rfl
      _ = -zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) (1 / 4) (1 / 2) :=
          neg_one_mul _
  exact CharZero.eq_neg_self_iff.mp hself

/-- **Lemvig's zero identity** (`eq:Zak_h4m+2_Lem`, line 286):
`Z (D_{√2}⁻¹ h_{4ℓ+2})(3/4, 1/2) = 0` for every `ℓ : ℕ`. -/
theorem zak_dilateInv_sqrtTwo_hermiteFun_three_quarters_half (ℓ : ℕ) :
    zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))) (3 / 4) (1 / 2) = 0 := by
  let g : ℝ → ℂ := Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))
  have heven : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    dsimp only [g]
    rw [Gabor.dilateFun_apply, Gabor.dilateFun_apply, neg_div]
    have h2 : 4 * ℓ + 2 = 2 * (2 * ℓ + 1) := by ring
    rw [h2, hermiteFun_even]
  have h1 : zak g (-(1 / 4)) (1 / 2) = zak g (1 / 4) (1 / 2) := by
    calc zak g (-(1 / 4)) (1 / 2)
        = Gabor.zakTransform g (1 / 4) (-(1 / 2)) := by
          rw [zak_eq_gaborZakTransform_of_even heven, Gabor.zakTransform_neg_left_of_even heven]
      _ = Gabor.zakTransform g (1 / 4) (-(1 / 2) + (1 : ℤ)) :=
          (Gabor.zakTransform_add_int_right g (1 / 4) (-(1 / 2)) 1).symm
      _ = Gabor.zakTransform g (1 / 4) (1 / 2) := by norm_num
      _ = zak g (1 / 4) (1 / 2) :=
          (zak_eq_gaborZakTransform_of_even heven (1 / 4) (1 / 2)).symm
  have hshift := zak_add_one_left g (-(1 / 4)) (1 / 2)
  rw [show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, h1,
    zak_dilateInv_sqrtTwo_hermiteFun_quarter_half ℓ, mul_zero] at hshift
  exact hshift

/-! ### 3. Lattice Unions, Unitary Equivalences, and Non-Frame Theorems -/

/-- The standard integer lattice `ℤ² ⊂ ℝ × ℝ`. -/
def latticeZ2 : Set (ℝ × ℝ) :=
  Set.range fun km : ℤ × ℤ ↦ ((km.1 : ℝ), (km.2 : ℝ))

/-- Definitional unfolding of `latticeZ2`. -/
theorem latticeZ2_def :
    latticeZ2 = Set.range fun km : ℤ × ℤ ↦ ((km.1 : ℝ), (km.2 : ℝ)) := by rfl

/-- The horizontally half-shifted integer lattice `(ℤ + 1/2) × ℤ ⊂ ℝ × ℝ`. -/
def latticeZ2HalfX : Set (ℝ × ℝ) :=
  Set.range fun km : ℤ × ℤ ↦ ((km.1 : ℝ) + 1 / 2, (km.2 : ℝ))

/-- Definitional unfolding of `latticeZ2HalfX`. -/
theorem latticeZ2HalfX_def :
    latticeZ2HalfX = Set.range fun km : ℤ × ℤ ↦ ((km.1 : ℝ) + 1 / 2, (km.2 : ℝ)) := by rfl

/-- The diagonally half-shifted integer lattice `(ℤ + 1/2)² ⊂ ℝ × ℝ`. -/
def latticeZ2HalfBoth : Set (ℝ × ℝ) :=
  Set.range fun km : ℤ × ℤ ↦ ((km.1 : ℝ) + 1 / 2, (km.2 : ℝ) + 1 / 2)

/-- Definitional unfolding of `latticeZ2HalfBoth`. -/
theorem latticeZ2HalfBoth_def :
    latticeZ2HalfBoth = Set.range fun km : ℤ × ℤ ↦ ((km.1 : ℝ) + 1 / 2, (km.2 : ℝ) + 1 / 2) := by
  rfl

/-- The scaled square lattice `(1/√2) ℤ² ⊂ ℝ × ℝ` of density `2`. -/
def latticeSqrtTwoInv : Set (ℝ × ℝ) :=
  Set.range fun km : ℤ × ℤ ↦ ((1 / Real.sqrt 2) * (km.1 : ℝ), (1 / Real.sqrt 2) * (km.2 : ℝ))

/-- Definitional unfolding of `latticeSqrtTwoInv`. -/
theorem latticeSqrtTwoInv_def :
    latticeSqrtTwoInv =
      Set.range fun km : ℤ × ℤ ↦ ((1 / Real.sqrt 2) * (km.1 : ℝ), (1 / Real.sqrt 2) * (km.2 : ℝ)) :=
  by rfl

private def intProdEquivLatticeZ2 : ℤ × ℤ ≃ latticeZ2 :=
  Equiv.ofInjective (fun km : ℤ × ℤ ↦ ((km.1 : ℝ), (km.2 : ℝ)))
    (fun _ _ h ↦ Prod.ext (Int.cast_injective (congrArg Prod.fst h))
      (Int.cast_injective (congrArg Prod.snd h)))

private def finTwoIntProdEquivLatticeZ2 : Fin 2 × (ℤ × ℤ) ≃ Fin 2 × latticeZ2 :=
  Equiv.prodCongr (Equiv.refl _) intProdEquivLatticeZ2

private lemma inWienerSpace_timeFreqShiftFun {g : ℝ → ℂ} (hg : InWienerSpace g) (ξ η : ℝ) :
    InWienerSpace (Gabor.timeFreqShiftFun ξ η g) := by
  have hg_cont : Continuous g := hg.continuous
  have hcont : Continuous (Gabor.timeFreqShiftFun ξ η g) := by
    simp only [Gabor.timeFreqShiftFun_def, Gabor.modulateFun_def, Gabor.translateFun_def]
    fun_prop
  obtain ⟨_, b, hb0, hbsum, hbound⟩ := Gabor.memWienerShiftSpace_iff.mp hg.memWienerShiftSpace
  let k₀ : ℤ := ⌊ξ⌋
  let frac : ℝ := ξ - (k₀ : ℝ)
  refine inWienerSpace_iff.mpr ⟨hcont, Gabor.memWienerShiftSpace_iff.mpr
    ⟨hcont.aestronglyMeasurable, fun k ↦ b (k - k₀) + b (k - k₀ - 1),
      fun _ ↦ add_nonneg (hb0 _) (hb0 _),
      ((Equiv.subRight k₀).summable_iff.mpr hbsum).add
        (((Equiv.subRight (k₀ + 1)).summable_iff.mpr hbsum).congr fun _ ↦ by simp [sub_sub]),
      fun k x hx ↦ ?_⟩⟩
  rw [Gabor.timeFreqShiftFun_apply, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * ((x + (k : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * η * (x + (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Int.floor_le ξ)
  have hfrac1 : frac < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ξ)
  by_cases hle : frac ≤ x
  · rw [show x + (k : ℝ) - ξ = (x - frac) + ((k - k₀ : ℤ) : ℝ) by dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀) (x - frac) ⟨sub_nonneg.mpr hle, by linarith [hx.2]⟩).trans
      (le_add_of_nonneg_right (hb0 _))
  · push Not at hle
    rw [show x + (k : ℝ) - ξ = (x - frac + 1) + ((k - k₀ - 1 : ℤ) : ℝ) by
      dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀ - 1) (x - frac + 1) ⟨by linarith [hx.1], by linarith⟩).trans
      (le_add_of_nonneg_left (hb0 _))

private lemma isGaborSystemFrame_finTwo_z2_iff_multiZ2 {w : Fin 2 → ℝ → ℂ}
    (hw : ∀ j : Fin 2, InWienerSpace (w j)) (A B : ℝ) :
    IsGaborSystemFrame
        (fun j : Fin 2 ↦ (hw j).memWienerShiftSpace.memLp_two.toLp (w j)) latticeZ2 A B ↔
      InnerProductSpace.IsHilbertFrame ℂ
        (fun p : Fin 2 × (ℤ × ℤ) ↦
          Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
            ((hw p.1).memWienerShiftSpace.memLp_two.toLp (w p.1))) A B := by
  have hcomp : multiGaborFamily
      (fun j : Fin 2 ↦ (hw j).memWienerShiftSpace.memLp_two.toLp (w j)) latticeZ2 ∘
      finTwoIntProdEquivLatticeZ2 =
      fun p : Fin 2 × (ℤ × ℤ) ↦
        Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ)
          ((hw p.1).memWienerShiftSpace.memLp_two.toLp (w p.1)) := by
    funext ⟨j, km⟩
    simp only [Function.comp_apply, multiGaborFamily_apply, tfShift_def,
      Gabor.timeFreqShiftLp_apply]
    rfl
  rw [isGaborSystemFrame_iff,
    ← InnerProductSpace.isHilbertFrame_comp_equiv_iff finTwoIntProdEquivLatticeZ2, hcomp]

/-- The two shifted inverse-dilated Hermite windows (`Zak_SampTA_Faulhuber.tex`, line 293):
`h̃_m = π(1/4 + m/2, 1/2) (D_{√2}⁻¹ h_{4ℓ+2})` for `m ∈ {0, 1}` (indexing `m ∈ {1, 2}`). -/
def shiftedDilateHermiteWindow (ℓ : ℕ) (m : Fin 2) : L2R :=
  tfShift (1 / 4 + (m : ℝ) / 2, 1 / 2)
    (dilateOp (inv_pos.mpr sqrt_two_pos) (hermiteLp (4 * ℓ + 2)))

/-- The two-window Gabor system `𝔊_2(h̃_m, ℤ²)` is not a frame for `L²(ℝ, ℂ)` (line 298). -/
theorem not_isGaborSystemFrame_shiftedDilateHermite (ℓ : ℕ) (A B : ℝ) :
    ¬ IsGaborSystemFrame (shiftedDilateHermiteWindow ℓ) latticeZ2 A B := by
  let g₀ : ℝ → ℂ := Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * ℓ + 2))
  have hg₀_wiener : InWienerSpace g₀ := inWienerSpace_dilateInv_sqrtTwo_hermiteFun (4 * ℓ + 2)
  let w : Fin 2 → ℝ → ℂ := fun m ↦
    Gabor.timeFreqShiftFun (1 / 4 + (m : ℝ) / 2) (1 / 2) g₀
  have hw_wiener : ∀ m : Fin 2, InWienerSpace (w m) := fun m ↦
    inWienerSpace_timeFreqShiftFun hg₀_wiener _ _
  have hw_toLp : ∀ m : Fin 2,
      (hw_wiener m).memWienerShiftSpace.memLp_two.toLp (w m) = shiftedDilateHermiteWindow ℓ m := by
    intro m
    dsimp only [shiftedDilateHermiteWindow, w]
    rw [tfShift_apply, modulateOp_apply, translateOp_apply, ← Gabor.timeFreqShiftLp_apply,
      ← toLp_hermiteFun (4 * ℓ + 2), dilateOp_apply]
    refine Lp.ext ?_
    filter_upwards [(hw_wiener m).memWienerShiftSpace.memLp_two.coeFn_toLp,
      Gabor.coeFn_timeFreqShiftLp (1 / 4 + (m : ℝ) / 2) (1 / 2)
        (Gabor.dilateLp (Real.sqrt 2)⁻¹ (inv_pos.mpr sqrt_two_pos)
          ((inWienerSpace_hermiteFun (4 * ℓ + 2)).memWienerShiftSpace.memLp_two.toLp
            (hermiteFun (4 * ℓ + 2)))),
      (measurePreserving_sub_right (volume : Measure ℝ)
        (1 / 4 + (m : ℝ) / 2)).quasiMeasurePreserving.ae_eq_comp
        (Gabor.coeFn_dilateLp_toLp (inv_pos.mpr sqrt_two_pos)
          (inWienerSpace_hermiteFun (4 * ℓ + 2)).memWienerShiftSpace.memLp_two)] with t h1 h2 h3
    simp only [Function.comp_apply, Gabor.timeFreqShiftFun_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    simp only [w, g₀, Gabor.timeFreqShiftFun_apply]
  have hzero : ∃ x₀ ω₀ : ℝ, ∀ m : Fin 2, zak (w m) x₀ ω₀ = 0 := by
    refine ⟨0, 0, fun m ↦ ?_⟩
    dsimp only [w]
    rw [zak_timeFreqShiftFun, zero_add, zero_add]
    fin_cases m
    · simp only [CharP.cast_eq_zero, zero_div, add_zero]
      rw [zak_dilateInv_sqrtTwo_hermiteFun_quarter_half ℓ, mul_zero]
    · simp only [Nat.cast_one]
      rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
        zak_dilateInv_sqrtTwo_hermiteFun_three_quarters_half ℓ, mul_zero]
  have hfn_eq : shiftedDilateHermiteWindow ℓ =
      fun m : Fin 2 ↦ (hw_wiener m).memWienerShiftSpace.memLp_two.toLp (w m) :=
    funext fun m ↦ (hw_toLp m).symm
  rw [hfn_eq, isGaborSystemFrame_finTwo_z2_iff_multiZ2 hw_wiener]
  exact not_isHilbertFrame_multiZ2_of_common_zero hw_wiener hzero A B

/-- Two-window frame equivalence for disjoint cosets of a discrete set `Λ` (`eqs. (301)–(302)`):
`𝔊_2({π(z₀) g, π(z₁) g}, Λ)` is an `(A, B)`-frame if and only if `𝒢(g, (Λ + z₀) ∪ (Λ + z₁))` is. -/
theorem isGaborSystemFrame_twoShift_iff_union (g : L2R) (Λ : Set (ℝ × ℝ)) (z₀ z₁ : ℝ × ℝ)
    (hdisj : Disjoint ((· + z₀) '' Λ) ((· + z₁) '' Λ)) (A B : ℝ) :
    IsGaborSystemFrame (fun m : Fin 2 ↦ tfShift (![z₀, z₁] m) g) Λ A B ↔
      IsSingleGaborFrame g (((· + z₀) '' Λ) ∪ ((· + z₁) '' Λ)) A B := by
  classical
  let S₀ : Set (ℝ × ℝ) := (· + z₀) '' Λ
  let S₁ : Set (ℝ × ℝ) := (· + z₁) '' Λ
  let e₀ : Λ ≃ S₀ := Equiv.Set.image (· + z₀) Λ (add_left_injective z₀)
  let e₁ : Λ ≃ S₁ := Equiv.Set.image (· + z₁) Λ (add_left_injective z₁)
  let eUnion : S₀ ⊕ S₁ ≃ (S₀ ∪ S₁ : Set (ℝ × ℝ)) := (Equiv.Set.union hdisj).symm
  let eFin : Fin 2 × Λ ≃ Λ ⊕ Λ :=
    { toFun := fun ⟨m, lam⟩ ↦ if m = 0 then Sum.inl lam else Sum.inr lam
      invFun := Sum.elim (fun lam ↦ (0, lam)) (fun lam ↦ (1, lam))
      left_inv := fun ⟨m, lam⟩ ↦ by fin_cases m <;> rfl
      right_inv := fun s ↦ by rcases s with lam | lam <;> rfl }
  let σ : Fin 2 × Λ ≃ (S₀ ∪ S₁ : Set (ℝ × ℝ)) :=
    eFin.trans ((Equiv.sumCongr e₀ e₁).trans eUnion)
  let u : Fin 2 × Λ → ℂ := fun p ↦
    Complex.exp (-2 * Real.pi * Complex.I * p.2.1.1 * (![z₀, z₁] p.1).2)
  have hu : ∀ p : Fin 2 × Λ, ‖u p‖ = 1 := fun p ↦ by
    dsimp only [u]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (p.2.1.1 : ℂ) * ((![z₀, z₁] p.1).2 : ℂ) =
        ((-2 * Real.pi * p.2.1.1 * (![z₀, z₁] p.1).2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcomp : multiGaborFamily (fun m : Fin 2 ↦ tfShift (![z₀, z₁] m) g) Λ =
      fun p : Fin 2 × Λ ↦ u p • (gaborFamily g (S₀ ∪ S₁) ∘ σ) p := by
    funext ⟨m, lam⟩
    fin_cases m
    · simp only [multiGaborFamily_apply, Function.comp_apply, gaborFamily_apply, u]
      exact tfShift_comp_tfShift lam.1 z₀ g
    · simp only [multiGaborFamily_apply, Function.comp_apply, gaborFamily_apply, u]
      exact tfShift_comp_tfShift lam.1 z₁ g
  have hunit : InnerProductSpace.IsHilbertFrame ℂ
      (fun p : Fin 2 × Λ ↦ u p • (gaborFamily g (S₀ ∪ S₁) ∘ σ) p) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (gaborFamily g (S₀ ∪ S₁) ∘ σ) A B := by
    simp only [InnerProductSpace.isHilbertFrame_iff]
    simp_rw [fun (x : L2R) (p : Fin 2 × Λ) ↦
      show ‖⟪u p • (gaborFamily g (S₀ ∪ S₁) ∘ σ) p, x⟫_ℂ‖ ^ 2 =
        ‖⟪(gaborFamily g (S₀ ∪ S₁) ∘ σ) p, x⟫_ℂ‖ ^ 2 by
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu p, one_mul]]
  rw [isGaborSystemFrame_iff, isSingleGaborFrame_iff, hcomp, hunit,
    InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Lattice decomposition (`Zak_SampTA_Faulhuber.tex`, lines 307–310):
`D_{√2} (ℤ² ∪ ((ℤ + 1/2) × ℤ)) = (1/√2) ℤ²`. -/
theorem dilatePlane_sqrtTwo_union_eq_latticeSqrtTwoInv :
    dilatePlane (Real.sqrt_pos.mpr zero_lt_two) '' (latticeZ2 ∪ latticeZ2HalfX) =
      latticeSqrtTwoInv := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  ext p
  simp only [mem_image, mem_union, latticeZ2, latticeZ2HalfX, latticeSqrtTwoInv, mem_range,
    dilatePlane_apply]
  constructor
  · rintro ⟨q, (⟨⟨k, m⟩, rfl⟩ | ⟨⟨k, m⟩, rfl⟩), rfl⟩
    · refine ⟨⟨2 * k, m⟩, Prod.ext ?_ ?_⟩
      · push_cast; field_simp [hne]; rw [hsq]
      · field_simp [hne]
    · refine ⟨⟨2 * k + 1, m⟩, Prod.ext ?_ ?_⟩
      · push_cast; field_simp [hne]; rw [hsq]
      · field_simp [hne]
  · rintro ⟨⟨j, m⟩, rfl⟩
    rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨((k : ℝ), (m : ℝ)), Or.inl ⟨⟨k, m⟩, rfl⟩, Prod.ext ?_ ?_⟩
      · push_cast; field_simp [hne]; rw [hsq]; ring
      · field_simp [hne]
    · refine ⟨((k : ℝ) + 1 / 2, (m : ℝ)), Or.inr ⟨⟨k, m⟩, rfl⟩, Prod.ext ?_ ?_⟩
      · push_cast; field_simp [hne]; rw [hsq]
      · field_simp [hne]

private lemma isSingleGaborFrame_tfShift_left_iff (z : ℝ × ℝ) (g : L2R)
    (Λ : Set (ℝ × ℝ)) (A B : ℝ) :
    IsSingleGaborFrame (tfShift z g) Λ A B ↔ IsSingleGaborFrame g Λ A B := by
  let 𝒰 : L2R ≃ₗᵢ[ℂ] L2R := (translateOp z.1).trans (modulateOp z.2)
  have h𝒰 : ∀ h : L2R, 𝒰 h = tfShift z h := fun h ↦ by
    simp [𝒰, tfShift_apply]
  let u : Λ → ℂ := fun lam ↦
    Complex.exp (-2 * Real.pi * Complex.I * lam.1.1 * z.2) *
      Complex.exp (2 * Real.pi * Complex.I * z.1 * lam.1.2)
  have hu : ∀ lam : Λ, ‖u lam‖ = 1 := fun lam ↦ by
    dsimp only [u]
    rw [norm_mul,
      show -2 * (Real.pi : ℂ) * Complex.I * (lam.1.1 : ℂ) * (z.2 : ℂ) =
        ((-2 * Real.pi * lam.1.1 * z.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * (Real.pi : ℂ) * Complex.I * (z.1 : ℂ) * (lam.1.2 : ℂ) =
        ((2 * Real.pi * z.1 * lam.1.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcomp : gaborFamily (tfShift z g) Λ = fun lam : Λ ↦ u lam • 𝒰 (gaborFamily g Λ lam) := by
    funext lam
    rw [h𝒰, gaborFamily_apply, gaborFamily_apply, tfShift_comp_tfShift, tfShift_comp_tfShift,
      add_comm z lam.1, smul_smul]
    congr 1
    dsimp only [u]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hunit : InnerProductSpace.IsHilbertFrame ℂ
      (fun lam : Λ ↦ u lam • 𝒰 (gaborFamily g Λ lam)) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun lam : Λ ↦ 𝒰 (gaborFamily g Λ lam)) A B := by
    simp only [InnerProductSpace.isHilbertFrame_iff]
    simp_rw [fun (x : L2R) (lam : Λ) ↦
      show ‖⟪u lam • 𝒰 (gaborFamily g Λ lam), x⟫_ℂ‖ ^ 2 =
        ‖⟪𝒰 (gaborFamily g Λ lam), x⟫_ℂ‖ ^ 2 by
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu lam, one_mul]]
  rw [isSingleGaborFrame_iff, isSingleGaborFrame_iff, hcomp, hunit,
    InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff]

/-- **Lemvig's non-frame theorem** (`Zak_SampTA_Faulhuber.tex`, line 317):
for every `ℓ : ℕ`, the single-window Gabor system `G(h_{4ℓ+2}, (1/√2) ℤ²)` is not a frame for
`L²(ℝ, ℂ)`. -/
theorem not_isSingleGaborFrame_hermite_latticeSqrtTwoInv (ℓ : ℕ) (A B : ℝ) :
    ¬ IsSingleGaborFrame (hermiteLp (4 * ℓ + 2)) latticeSqrtTwoInv A B := by
  let gInv : L2R := dilateOp (inv_pos.mpr sqrt_two_pos) (hermiteLp (4 * ℓ + 2))
  have hdisj : Disjoint ((· + ((1 / 4 : ℝ), (1 / 2 : ℝ))) '' latticeZ2)
      ((· + ((3 / 4 : ℝ), (1 / 2 : ℝ))) '' latticeZ2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨k₁, m₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨k₂, m₂⟩, rfl⟩, h2⟩
    have hfst := congrArg Prod.fst h2
    simp only [Prod.mk_add_mk] at hfst
    have hint : ((k₁ - k₂ : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have hlt1 : (k₁ - k₂ : ℤ) < 1 := by exact_mod_cast (by linarith : ((k₁ - k₂ : ℤ) : ℝ) < 1)
    have hgt0 : 0 < (k₁ - k₂ : ℤ) := by
      exact_mod_cast (by linarith : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ))
    omega
  have heq1 : IsGaborSystemFrame (shiftedDilateHermiteWindow ℓ) latticeZ2 A B ↔
      IsSingleGaborFrame gInv
        (((· + ((1 / 4 : ℝ), (1 / 2 : ℝ))) '' latticeZ2) ∪
          ((· + ((3 / 4 : ℝ), (1 / 2 : ℝ))) '' latticeZ2)) A B := by
    have hfn : shiftedDilateHermiteWindow ℓ =
        fun m : Fin 2 ↦
          tfShift (![((1 / 4 : ℝ), (1 / 2 : ℝ)), ((3 / 4 : ℝ), (1 / 2 : ℝ))] m) gInv := by
      funext m
      fin_cases m
      · simp [shiftedDilateHermiteWindow, gInv]
      · simp only [shiftedDilateHermiteWindow, gInv, Fin.mk_one, Fin.isValue, Nat.cast_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    rw [hfn]
    exact isGaborSystemFrame_twoShift_iff_union gInv latticeZ2 _ _ hdisj A B
  have hshift_eq :
      ((· + ((1 / 4 : ℝ), (1 / 2 : ℝ))) ''
        (((· + ((1 / 4 : ℝ), (1 / 2 : ℝ))) '' latticeZ2) ∪
          ((· + ((3 / 4 : ℝ), (1 / 2 : ℝ))) '' latticeZ2))) =
      latticeZ2 ∪ latticeZ2HalfX := by
    ext p
    simp only [mem_image, mem_union, latticeZ2, latticeZ2HalfX, mem_range]
    constructor
    · rintro ⟨_, (⟨_, ⟨⟨k, m⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨k, m⟩, rfl⟩, rfl⟩), rfl⟩
      · refine Or.inr ⟨⟨k, m + 1⟩, Prod.ext ?_ ?_⟩
        · simp only [Prod.fst_add]; ring
        · simp only [Prod.snd_add]; push_cast; ring
      · refine Or.inl ⟨⟨k + 1, m + 1⟩, Prod.ext ?_ ?_⟩
        · simp only [Prod.fst_add]; push_cast; ring
        · simp only [Prod.snd_add]; push_cast; ring
    · rintro (⟨⟨k, m⟩, rfl⟩ | ⟨⟨k, m⟩, rfl⟩)
      · refine ⟨((k - 1 : ℤ) + 3 / 4, (m - 1 : ℤ) + 1 / 2),
          Or.inr ⟨_, ⟨⟨k - 1, m - 1⟩, rfl⟩, Prod.ext ?_ ?_⟩, Prod.ext ?_ ?_⟩
        · simp only [Prod.fst_add]
        · simp only [Prod.snd_add]
        · simp only [Prod.fst_add]; push_cast; ring
        · simp only [Prod.snd_add]; push_cast; ring
      · refine ⟨((k : ℝ) + 1 / 4, (m - 1 : ℤ) + 1 / 2),
          Or.inl ⟨_, ⟨⟨k, m - 1⟩, rfl⟩, Prod.ext ?_ ?_⟩, Prod.ext ?_ ?_⟩
        · simp only [Prod.fst_add]
        · simp only [Prod.snd_add]
        · simp only [Prod.fst_add]; ring
        · simp only [Prod.snd_add]; push_cast; ring
  have heq2 : IsSingleGaborFrame gInv
      (((· + ((1 / 4 : ℝ), (1 / 2 : ℝ))) '' latticeZ2) ∪
        ((· + ((3 / 4 : ℝ), (1 / 2 : ℝ))) '' latticeZ2)) A B ↔
      IsSingleGaborFrame gInv (latticeZ2 ∪ latticeZ2HalfX) A B :=
    (isSingleGaborFrame_tfShift_left_iff (1 / 4, 1 / 2) gInv _ A B).symm.trans
      ((isSingleGaborFrame_tfShift_iff (1 / 4, 1 / 2) gInv _ A B).trans (by rw [hshift_eq]))
  have heq4 : IsSingleGaborFrame gInv (latticeZ2 ∪ latticeZ2HalfX) A B ↔
      IsSingleGaborFrame (hermiteLp (4 * ℓ + 2)) latticeSqrtTwoInv A B := by
    have hdil := (isOperatorIsoPair_dilate sqrt_two_pos).isSingleGaborFrame_iff
      gInv (latticeZ2 ∪ latticeZ2HalfX) A B
    have hg_eq : dilateOp sqrt_two_pos gInv = hermiteLp (4 * ℓ + 2) := by
      dsimp only [gInv]
      rw [← dilateOp_symm sqrt_two_pos, LinearIsometryEquiv.apply_symm_apply]
    rw [hg_eq, dilatePlane_sqrtTwo_union_eq_latticeSqrtTwoInv] at hdil
    exact hdil.symm
  intro hf
  exact not_isGaborSystemFrame_shiftedDilateHermite ℓ A B
    (heq1.mpr (heq2.mpr (heq4.mpr hf)))

/-- `Gabor.IsGaborFrame` form of Lemvig's theorem (`Zak_SampTA_Faulhuber.tex`, line 317):
`(1/√2, 1/√2)` is not in the Gabor frame set of `h_{4ℓ+2}`. -/
theorem not_isGaborFrame_hermite_inv_sqrtTwo (ℓ : ℕ) :
    ¬ Gabor.IsGaborFrame (hermiteFun (4 * ℓ + 2)) (1 / Real.sqrt 2) (1 / Real.sqrt 2) := by
  intro hframe
  obtain ⟨hg2, hf⟩ := Gabor.isGaborFrame_iff.mp hframe
  obtain ⟨A, B, hf⟩ := Gabor.isGaborFrameLp_iff.mp hf
  rw [MemLp.toLp_congr hg2
      (inWienerSpace_hermiteFun (4 * ℓ + 2)).memWienerShiftSpace.memLp_two .rfl,
    toLp_hermiteFun] at hf
  let f : ℤ × ℤ → ℝ × ℝ := fun km ↦
    ((1 / Real.sqrt 2) * (km.1 : ℝ), (1 / Real.sqrt 2) * (km.2 : ℝ))
  have hf_inj : Function.Injective f := fun _ _ h ↦ Prod.ext
    (Int.cast_injective (mul_left_cancel₀ (one_div_ne_zero sqrt_two_ne_zero)
      (congrArg Prod.fst h)))
    (Int.cast_injective (mul_left_cancel₀ (one_div_ne_zero sqrt_two_ne_zero)
      (congrArg Prod.snd h)))
  let σ : ℤ × ℤ ≃ latticeSqrtTwoInv :=
    { toFun := fun km ↦ ⟨f km, ⟨km, rfl⟩⟩
      invFun := fun p ↦ p.2.choose
      left_inv := fun km ↦ hf_inj (⟨f km, ⟨km, rfl⟩⟩ : latticeSqrtTwoInv).2.choose_spec
      right_inv := fun p ↦ Subtype.ext p.2.choose_spec }
  have hcomp : gaborFamily (hermiteLp (4 * ℓ + 2)) latticeSqrtTwoInv ∘ σ =
      Gabor.gaborSystemLp (hermiteLp (4 * ℓ + 2)) (1 / Real.sqrt 2) (1 / Real.sqrt 2) := by
    funext km
    simp [σ, f, gaborFamily_apply, Gabor.gaborSystemLp_apply, tfShift_def, one_div]
  apply not_isSingleGaborFrame_hermite_latticeSqrtTwoInv ℓ A B
  rw [isSingleGaborFrame_iff, ← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ, hcomp]
  exact hf

/-- **Corollary** (`Zak_SampTA_Faulhuber.tex`, line 325):
for every `ℓ : ℕ` and every rotation angle `r : ℝ`, `G(h_{4ℓ+2}, (1/√2) R_r ℤ²)` is not a Gabor
frame for `L²(ℝ, ℂ)`. -/
theorem not_isSingleGaborFrame_hermite_rot_latticeSqrtTwoInv (ℓ : ℕ) (r A B : ℝ) :
    ¬ IsSingleGaborFrame (hermiteLp (4 * ℓ + 2))
      (rotPlaneClockwise r '' latticeSqrtTwoInv) A B := by
  intro hf
  have hrot := ((isOperatorIsoPair_frft (-r)).isSingleGaborFrame_iff
    (hermiteLp (4 * ℓ + 2)) (rotPlaneClockwise r '' latticeSqrtTwoInv) A B).mpr hf
  have himg : rotPlaneClockwise (-r) '' (rotPlaneClockwise r '' latticeSqrtTwoInv) =
      latticeSqrtTwoInv := by
    ext p
    simp only [mem_image, exists_exists_and_eq_and, ← rotPlaneClockwise_symm_apply,
      Equiv.symm_apply_apply, exists_eq_right]
  rw [himg, frftOp_hermiteLp] at hrot
  have hphase_norm :
      ‖Complex.exp (-Complex.I * ((-r : ℝ) : ℂ) * ((4 * ℓ + 2 : ℕ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((-r : ℝ) : ℂ) * ((4 * ℓ + 2 : ℕ) : ℂ) =
        ((r * ((4 * ℓ + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hsmul : IsSingleGaborFrame
      (Complex.exp (-Complex.I * ((-r : ℝ) : ℂ) * ((4 * ℓ + 2 : ℕ) : ℂ)) • hermiteLp (4 * ℓ + 2))
      latticeSqrtTwoInv A B ↔
      IsSingleGaborFrame (hermiteLp (4 * ℓ + 2)) latticeSqrtTwoInv A B := by
    simp only [isSingleGaborFrame_iff, InnerProductSpace.isHilbertFrame_iff, gaborFamily_apply]
    simp_rw [fun (x : L2R) (lam : latticeSqrtTwoInv) ↦
      show ‖⟪tfShift lam.1
        (Complex.exp (-Complex.I * ((-r : ℝ) : ℂ) * ((4 * ℓ + 2 : ℕ) : ℂ)) •
          hermiteLp (4 * ℓ + 2)), x⟫_ℂ‖ ^ 2 =
        ‖⟪tfShift lam.1 (hermiteLp (4 * ℓ + 2)), x⟫_ℂ‖ ^ 2 by
      rw [map_smul, inner_smul_left, norm_mul, RCLike.norm_conj, hphase_norm, one_mul]]
  exact not_isSingleGaborFrame_hermite_latticeSqrtTwoInv ℓ A B (hsmul.mp hrot)

/-! ### 4. Alternative Proof via Quincunx Lattice and Converse Zero Existence (Subsection 6.1) -/

/-- **Proposition** (`Zak_SampTA_Faulhuber.tex`, line 342):
the Gabor system `G(h_{4m+2}, ℤ² ∪ (ℤ + 1/2)²)` is not a Gabor frame for `L²(ℝ, ℂ)`. -/
theorem not_isSingleGaborFrame_hermite_quincunx (m : ℕ) (A B : ℝ) :
    ¬ IsSingleGaborFrame (hermiteLp (4 * m + 2)) (latticeZ2 ∪ latticeZ2HalfBoth) A B := by
  have hdisj : Disjoint ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2)
      ((· + ((1 / 2 : ℝ), (1 / 2 : ℝ))) '' latticeZ2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨k₁, n₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨k₂, n₂⟩, rfl⟩, h2⟩
    have hfst := congrArg Prod.fst h2
    simp only [Prod.mk_add_mk, add_zero] at hfst
    have hint : ((k₁ - k₂ : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have hlt1 : (k₁ - k₂ : ℤ) < 1 := by exact_mod_cast (by linarith : ((k₁ - k₂ : ℤ) : ℝ) < 1)
    have hgt0 : 0 < (k₁ - k₂ : ℤ) := by
      exact_mod_cast (by linarith : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ))
    omega
  have hunion : ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2) ∪
      ((· + ((1 / 2 : ℝ), (1 / 2 : ℝ))) '' latticeZ2) = latticeZ2 ∪ latticeZ2HalfBoth := by
    ext p
    simp only [mem_union, mem_image, latticeZ2, latticeZ2HalfBoth, mem_range]
    constructor
    · rintro (⟨_, ⟨⟨k, m⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨k, m⟩, rfl⟩, rfl⟩)
      · exact Or.inl ⟨⟨k, m⟩, by simp⟩
      · exact Or.inr ⟨⟨k, m⟩, by simp⟩
    · rintro (⟨⟨k, m⟩, rfl⟩ | ⟨⟨k, m⟩, rfl⟩)
      · exact Or.inl ⟨((k : ℝ), (m : ℝ)), ⟨⟨k, m⟩, rfl⟩, by simp⟩
      · exact Or.inr ⟨((k : ℝ), (m : ℝ)), ⟨⟨k, m⟩, rfl⟩, by simp⟩
  let w : Fin 2 → ℝ → ℂ := fun j ↦
    Gabor.timeFreqShiftFun ((j : ℝ) / 2) ((j : ℝ) / 2) (hermiteFun (4 * m + 2))
  have hw_wiener : ∀ j : Fin 2, InWienerSpace (w j) := fun j ↦
    inWienerSpace_timeFreqShiftFun (inWienerSpace_hermiteFun (4 * m + 2)) _ _
  have hw_toLp : ∀ j : Fin 2,
      (hw_wiener j).memWienerShiftSpace.memLp_two.toLp (w j) =
        tfShift (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ))] j) (hermiteLp (4 * m + 2)) := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Prod.mk_zero_zero, tfShift_zero]
      rw [← toLp_hermiteFun (4 * m + 2)]
      refine Lp.ext ?_
      filter_upwards [(hw_wiener 0).memWienerShiftSpace.memLp_two.coeFn_toLp,
        (inWienerSpace_hermiteFun (4 * m + 2)).memWienerShiftSpace.memLp_two.coeFn_toLp] with
        t h1 h2
      rw [h1, h2]
      simp [w, Gabor.timeFreqShiftFun_apply]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← toLp_hermiteFun (4 * m + 2), tfShift_def]
      refine Lp.ext ?_
      filter_upwards [(hw_wiener 1).memWienerShiftSpace.memLp_two.coeFn_toLp,
        Gabor.coeFn_timeFreqShiftLp_toLp (1 / 2) (1 / 2)
          (inWienerSpace_hermiteFun (4 * m + 2)).memWienerShiftSpace.memLp_two] with t h1 h2
      rw [h1, h2]
      simp [w]
  have hzero : ∃ x₀ ω₀ : ℝ, ∀ j : Fin 2, zak (w j) x₀ ω₀ = 0 := by
    refine ⟨0, 0, fun j ↦ ?_⟩
    fin_cases j
    · simp only [w, Fin.zero_eta, Fin.isValue, CharP.cast_eq_zero, zero_div]
      rw [zak_timeFreqShiftFun, zero_add, (zak_hermiteFun_four_mul_add_two_zeros m).1, mul_zero]
    · dsimp only [w]
      simp only [Nat.cast_one]
      rw [zak_timeFreqShiftFun, zero_add, (zak_hermiteFun_four_mul_add_two_zeros m).2, mul_zero]
  intro hf
  have h2 := (isGaborSystemFrame_twoShift_iff_union (hermiteLp (4 * m + 2)) latticeZ2 _ _
    hdisj A B).mpr (hunion ▸ hf)
  have hfn_eq : (fun j : Fin 2 ↦ tfShift (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ))] j)
        (hermiteLp (4 * m + 2))) =
      fun j : Fin 2 ↦ (hw_wiener j).memWienerShiftSpace.memLp_two.toLp (w j) :=
    funext fun j ↦ (hw_toLp j).symm
  rw [hfn_eq, isGaborSystemFrame_finTwo_z2_iff_multiZ2 hw_wiener] at h2
  exact not_isHilbertFrame_multiZ2_of_common_zero hw_wiener hzero A B h2

/-- Lattice rotation identity (`Zak_SampTA_Faulhuber.tex`, eq. (347)):
`(1/√2) R_{π/4} ℤ² = ℤ² ∪ (ℤ + 1/2)²`. -/
theorem rotPlaneClockwise_pi_div_four_latticeSqrtTwoInv :
    rotPlaneClockwise (Real.pi / 4) '' latticeSqrtTwoInv = latticeZ2 ∪ latticeZ2HalfBoth := by
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  ext p
  simp only [mem_image, mem_union, latticeSqrtTwoInv, latticeZ2, latticeZ2HalfBoth, mem_range,
    rotPlaneClockwise_apply, hcos, hsin]
  constructor
  · rintro ⟨_, ⟨⟨k, m⟩, rfl⟩, rfl⟩
    have h1 : (1 / Real.sqrt 2) * (k : ℝ) * (Real.sqrt 2 / 2) +
        (1 / Real.sqrt 2) * (m : ℝ) * (Real.sqrt 2 / 2) = ((k + m : ℤ) : ℝ) / 2 := by
      push_cast; field_simp [hne, hsq]
    have h2 : -((1 / Real.sqrt 2) * (k : ℝ)) * (Real.sqrt 2 / 2) +
        (1 / Real.sqrt 2) * (m : ℝ) * (Real.sqrt 2 / 2) = ((m - k : ℤ) : ℝ) / 2 := by
      push_cast; field_simp [hne, hsq]; ring
    rw [h1, h2]
    rcases Int.even_or_odd (k + m) with ⟨j, hj⟩ | ⟨j, hj⟩
    · left
      refine ⟨⟨j, m - j⟩, Prod.ext ?_ ?_⟩
      · have hj' : ((k + m : ℤ) : ℝ) = (j : ℝ) + (j : ℝ) := by exact_mod_cast hj
        rw [hj']; ring
      · have hm : ((m - k : ℤ) : ℝ) = ((m - j : ℤ) : ℝ) + ((m - j : ℤ) : ℝ) := by
          have hmi : m - k = (m - j) + (m - j) := by omega
          exact_mod_cast hmi
        rw [hm]; ring
    · right
      refine ⟨⟨j, m - j - 1⟩, Prod.ext ?_ ?_⟩
      · have hj' : ((k + m : ℤ) : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast hj
        rw [hj']; ring
      · have hm : ((m - k : ℤ) : ℝ) = 2 * ((m - j - 1 : ℤ) : ℝ) + 1 := by
          have hmi : m - k = 2 * (m - j - 1) + 1 := by omega
          exact_mod_cast hmi
        rw [hm]; ring
  · rintro (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · refine ⟨_, ⟨⟨a - b, a + b⟩, rfl⟩, Prod.ext ?_ ?_⟩
      · push_cast; field_simp [hne, hsq]; ring
      · push_cast; field_simp [hne, hsq]; ring
    · refine ⟨_, ⟨⟨a - b, a + b + 1⟩, rfl⟩, Prod.ext ?_ ?_⟩
      · push_cast; field_simp [hne, hsq]; ring
      · push_cast; field_simp [hne, hsq]; ring

private lemma norm_zak_add_int_left (g : ℝ → ℂ) (x ω : ℝ) (n : ℤ) :
    ‖zak g (x + n) ω‖ = ‖zak g x ω‖ := by
  rw [zak_add_int_left, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ω : ℂ) =
      ((2 * Real.pi * (n : ℝ) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Converse zero criterion (`Zak_SampTA_Faulhuber.tex`, eq. (361)):
if `g ∈ W₀(ℝ)` fails to generate a single-window Gabor frame over `ℤ² ∪ ((ℤ + 1/2) × ℤ)`, then
there exists `(x₀, ω₀) ∈ [0, 1)²` such that `Z g(x₀, ω₀) = Z g(x₀ + 1/2, ω₀) = 0`. -/
theorem exists_zak_zero_half_x_of_not_isSingleGaborFrame {g : ℝ → ℂ} (hg : InWienerSpace g)
    (hnot : ∀ A B : ℝ,
      ¬ IsSingleGaborFrame (hg.memWienerShiftSpace.memLp_two.toLp g)
        (latticeZ2 ∪ latticeZ2HalfX) A B) :
    ∃ x₀ ∈ Set.Ico (0 : ℝ) 1, ∃ ω₀ ∈ Set.Ico (0 : ℝ) 1,
      zak g x₀ ω₀ = 0 ∧ zak g (x₀ + 1 / 2) ω₀ = 0 := by
  by_contra hall
  push Not at hall
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ‖zak g p.1 p.2‖ ^ 2 + ‖zak g (p.1 + 1 / 2) p.2‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ ‖zak g p.1 p.2‖ ^ 2) := (hg.continuous_zak.norm).pow 2
    have h2 : Continuous (fun p : ℝ × ℝ ↦ ‖zak g (p.1 + 1 / 2) p.2‖ ^ 2) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ (p.1 + 1 / 2, p.2)) :=
        (continuous_fst.add continuous_const).prodMk continuous_snd
      exact ((hg.continuous_zak.comp hc).norm).pow 2
    exact h1.add h2
  have hΦ_pos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 < Φ p := by
    rintro ⟨x, ω⟩ ⟨hx, hω⟩
    let x₀ : ℝ := x - (⌊x⌋ : ℝ)
    let ω₀ : ℝ := ω - (⌊ω⌋ : ℝ)
    have hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
    have hω₀ : ω₀ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le ω), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ω)⟩
    have hΦ_eq : Φ (x, ω) = Φ (x₀, ω₀) := by
      calc Φ (x, ω)
          = Φ (x₀ + (⌊x⌋ : ℝ), ω₀ + (⌊ω⌋ : ℝ)) := by
            congr 1; ext <;> dsimp only [x₀, ω₀] <;> ring
        _ = Φ (x₀, ω₀) := by
            dsimp only [Φ]
            rw [show x₀ + (⌊x⌋ : ℝ) + 1 / 2 = (x₀ + 1 / 2) + (⌊x⌋ : ℝ) by ring,
              norm_zak_add_int_left, zak_add_int_right,
              norm_zak_add_int_left, zak_add_int_right]
    rw [hΦ_eq]
    by_cases hz1 : zak g x₀ ω₀ = 0
    · have hz2 : zak g (x₀ + 1 / 2) ω₀ ≠ 0 := hall x₀ hx₀ ω₀ hω₀ hz1
      dsimp only [Φ]
      positivity [norm_pos_iff.mpr hz2]
    · dsimp only [Φ]
      positivity [norm_pos_iff.mpr hz1]
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨pMin, hpMin_mem, hpMin_le⟩ := hK_comp.exists_isMinOn hK_ne hΦ_cont.continuousOn
  obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont.continuousOn
  let A : ℝ := Φ pMin
  let B : ℝ := Φ pMax
  have hA_pos : 0 < A := hΦ_pos pMin hpMin_mem
  have hAB : A ≤ B := hpMin_le hpMax_mem
  have hΦ_all : ∀ x ω : ℝ, A ≤ Φ (x, ω) ∧ Φ (x, ω) ≤ B := by
    intro x ω
    let x₀ : ℝ := x - (⌊x⌋ : ℝ)
    let ω₀ : ℝ := ω - (⌊ω⌋ : ℝ)
    have hp₀ : (x₀, ω₀) ∈ K :=
      ⟨⟨sub_nonneg.mpr (Int.floor_le x), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩,
       ⟨sub_nonneg.mpr (Int.floor_le ω), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ω)).le⟩⟩
    have hΦ_eq : Φ (x, ω) = Φ (x₀, ω₀) := by
      calc Φ (x, ω)
          = Φ (x₀ + (⌊x⌋ : ℝ), ω₀ + (⌊ω⌋ : ℝ)) := by
            congr 1; ext <;> dsimp only [x₀, ω₀] <;> ring
        _ = Φ (x₀, ω₀) := by
            dsimp only [Φ]
            rw [show x₀ + (⌊x⌋ : ℝ) + 1 / 2 = (x₀ + 1 / 2) + (⌊x⌋ : ℝ) by ring,
              norm_zak_add_int_left, zak_add_int_right,
              norm_zak_add_int_left, zak_add_int_right]
    rw [hΦ_eq]
    exact ⟨hpMin_le hp₀, hpMax_ge hp₀⟩
  let w : Fin 2 → ℝ → ℂ := fun j ↦ Gabor.timeFreqShiftFun ((j : ℝ) / 2) 0 g
  have hw_wiener : ∀ j : Fin 2, InWienerSpace (w j) := fun j ↦
    inWienerSpace_timeFreqShiftFun hg _ _
  have hzak_sum : ∀ x ω : ℝ, ∑ j : Fin 2, ‖zak (w j) x ω‖ ^ 2 = Φ (x, ω) := fun x ω ↦ by
    rw [Fin.sum_univ_two]
    dsimp only [w, Φ]
    simp only [Fin.isValue, CharP.cast_eq_zero, zero_div, Fin.val_one, Nat.cast_one,
      zak_timeFreqShiftFun, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero]
  have hframe2 := (isHilbertFrame_multiZ2_iff_zak hw_wiener A B).mpr
    ⟨hA_pos, hAB, fun x ω ↦ by rw [hzak_sum]; exact hΦ_all x ω⟩
  let gLp : L2R := hg.memWienerShiftSpace.memLp_two.toLp g
  have hw_toLp : ∀ j : Fin 2,
      (hw_wiener j).memWienerShiftSpace.memLp_two.toLp (w j) =
        tfShift (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (0 : ℝ))] j) gLp := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Prod.mk_zero_zero, tfShift_zero]
      refine Lp.ext ?_
      filter_upwards [(hw_wiener 0).memWienerShiftSpace.memLp_two.coeFn_toLp,
        hg.memWienerShiftSpace.memLp_two.coeFn_toLp] with t h1 h2
      rw [h1, h2]
      simp [w, Gabor.timeFreqShiftFun_apply]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, tfShift_def]
      refine Lp.ext ?_
      filter_upwards [(hw_wiener 1).memWienerShiftSpace.memLp_two.coeFn_toLp,
        Gabor.coeFn_timeFreqShiftLp_toLp (1 / 2) 0 hg.memWienerShiftSpace.memLp_two] with t h1 h2
      rw [h1, h2]
      simp [w]
  have hfn_eq : (fun j : Fin 2 ↦ tfShift (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (0 : ℝ))] j) gLp) =
      fun j : Fin 2 ↦ (hw_wiener j).memWienerShiftSpace.memLp_two.toLp (w j) :=
    funext fun j ↦ (hw_toLp j).symm
  have hmulti : IsGaborSystemFrame
      (fun j : Fin 2 ↦ tfShift (![((0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (0 : ℝ))] j) gLp)
      latticeZ2 A B := by
    rw [hfn_eq, isGaborSystemFrame_finTwo_z2_iff_multiZ2 hw_wiener]
    exact hframe2
  have hdisj : Disjoint ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2)
      ((· + ((1 / 2 : ℝ), (0 : ℝ))) '' latticeZ2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨k₁, n₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨k₂, n₂⟩, rfl⟩, h2⟩
    have hfst := congrArg Prod.fst h2
    simp only [Prod.mk_add_mk, add_zero] at hfst
    have hint : ((k₁ - k₂ : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have hlt1 : (k₁ - k₂ : ℤ) < 1 := by exact_mod_cast (by linarith : ((k₁ - k₂ : ℤ) : ℝ) < 1)
    have hgt0 : 0 < (k₁ - k₂ : ℤ) := by
      exact_mod_cast (by linarith : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ))
    omega
  have hunion : ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2) ∪
      ((· + ((1 / 2 : ℝ), (0 : ℝ))) '' latticeZ2) = latticeZ2 ∪ latticeZ2HalfX := by
    ext p
    simp only [mem_union, mem_image, latticeZ2, latticeZ2HalfX, mem_range]
    constructor
    · rintro (⟨_, ⟨⟨k, m⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨k, m⟩, rfl⟩, rfl⟩)
      · exact Or.inl ⟨⟨k, m⟩, by simp⟩
      · exact Or.inr ⟨⟨k, m⟩, by simp⟩
    · rintro (⟨⟨k, m⟩, rfl⟩ | ⟨⟨k, m⟩, rfl⟩)
      · exact Or.inl ⟨((k : ℝ), (m : ℝ)), ⟨⟨k, m⟩, rfl⟩, by simp⟩
      · exact Or.inr ⟨((k : ℝ), (m : ℝ)), ⟨⟨k, m⟩, rfl⟩, by simp⟩
  have hsingle := (isGaborSystemFrame_twoShift_iff_union gLp latticeZ2 _ _ hdisj A B).mp hmulti
  rw [hunion] at hsingle
  exact hnot A B hsingle

/-- Converse existence of a horizontal zero pair (`Zak_SampTA_Faulhuber.tex`, eq. (361)):
there exists `(x₀, ω₀) ∈ [0, 1)²` such that
`Z (D_{√2}⁻¹ h_{4m+2})(x₀, ω₀) = Z (D_{√2}⁻¹ h_{4m+2})(x₀ + 1/2, ω₀) = 0`. -/
theorem exists_zak_zero_half_x_dilateInv_hermite (m : ℕ) :
    ∃ x₀ ∈ Set.Ico (0 : ℝ) 1, ∃ ω₀ ∈ Set.Ico (0 : ℝ) 1,
      zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * m + 2))) x₀ ω₀ = 0 ∧
      zak (Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * m + 2))) (x₀ + 1 / 2) ω₀ = 0 := by
  let g : ℝ → ℂ := Gabor.dilateFun (Real.sqrt 2)⁻¹ (hermiteFun (4 * m + 2))
  have hg : InWienerSpace g := inWienerSpace_dilateInv_sqrtTwo_hermiteFun (4 * m + 2)
  refine exists_zak_zero_half_x_of_not_isSingleGaborFrame hg fun A B hf ↦ ?_
  have htoLp : hg.memWienerShiftSpace.memLp_two.toLp g =
      dilateOp (inv_pos.mpr sqrt_two_pos) (hermiteLp (4 * m + 2)) := by
    rw [← toLp_hermiteFun (4 * m + 2), dilateOp_apply]
    refine Lp.ext ?_
    filter_upwards [hg.memWienerShiftSpace.memLp_two.coeFn_toLp,
      Gabor.coeFn_dilateLp_toLp (inv_pos.mpr sqrt_two_pos)
        (inWienerSpace_hermiteFun (4 * m + 2)).memWienerShiftSpace.memLp_two] with t h1 h2
    rw [h1, h2]
  rw [htoLp] at hf
  have hdil := ((isOperatorIsoPair_dilate sqrt_two_pos).isSingleGaborFrame_iff
    (dilateOp (inv_pos.mpr sqrt_two_pos) (hermiteLp (4 * m + 2)))
    (latticeZ2 ∪ latticeZ2HalfX) A B).mpr hf
  have hg_eq : dilateOp sqrt_two_pos
      (dilateOp (inv_pos.mpr sqrt_two_pos) (hermiteLp (4 * m + 2))) =
      hermiteLp (4 * m + 2) := by
    rw [← dilateOp_symm sqrt_two_pos, LinearIsometryEquiv.apply_symm_apply]
  rw [hg_eq, dilatePlane_sqrtTwo_union_eq_latticeSqrtTwoInv] at hdil
  exact not_isSingleGaborFrame_hermite_latticeSqrtTwoInv m A B hdil

/-! ### 5. Double Over-Sampling Gabor Frame Criterion (Subsection 6.3) -/

/-- **Double over-sampling frame criterion over `ℤ² ∪ (ℤ² + z)`** (`Zak_SampTA_Faulhuber.tex`,
eq. (413)): if `g ∈ W₀(ℝ)` and `Z g(x, ω)` and `Z g(x + z.1, ω + z.2)` have no common zero,
then `G(g, ℤ² ∪ (ℤ² + z))` is a Gabor frame for `L²(ℝ, ℂ)`. -/
theorem isSingleGaborFrame_doubleOversampling_of_no_common_zak_zero {g : ℝ → ℂ}
    (hg : InWienerSpace g) (z : ℝ × ℝ)
    (hno : ∀ x ω : ℝ, zak g x ω ≠ 0 ∨ zak g (x + z.1) (ω + z.2) ≠ 0) :
    ∃ A B : ℝ, IsSingleGaborFrame (hg.memWienerShiftSpace.memLp_two.toLp g)
      (latticeZ2 ∪ ((· + z) '' latticeZ2)) A B := by
  let gLp : L2R := hg.memWienerShiftSpace.memLp_two.toLp g
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  by_cases hz : z ∈ latticeZ2
  · obtain ⟨⟨k₀, m₀⟩, hkm₀⟩ := hz
    have hxk : z.1 = (k₀ : ℝ) := (congrArg Prod.fst hkm₀).symm
    have hωm : z.2 = (m₀ : ℝ) := (congrArg Prod.snd hkm₀).symm
    have hunion : latticeZ2 ∪ ((· + z) '' latticeZ2) = latticeZ2 := by
      ext p
      simp only [mem_union, mem_image, latticeZ2, mem_range, or_iff_left_iff_imp]
      rintro ⟨_, ⟨⟨k, m⟩, rfl⟩, rfl⟩
      refine ⟨⟨k + k₀, m + m₀⟩, Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_add]; push_cast; linarith
      · simp only [Prod.snd_add]; push_cast; linarith
    have hne_all : ∀ x ω : ℝ, zak g x ω ≠ 0 := fun x ω hz0 ↦ by
      rcases hno x ω with h1 | h2
      · exact h1 hz0
      · apply h2
        rw [hxk, hωm, zak_add_int_left, zak_add_int_right, hz0, mul_zero]
    let Φ₀ : ℝ × ℝ → ℝ := fun p ↦ ‖zak g p.1 p.2‖ ^ 2
    have hΦ₀_cont : Continuous Φ₀ := (hg.continuous_zak.norm).pow 2
    obtain ⟨pMin, _, hpMin_le⟩ := hK_comp.exists_isMinOn hK_ne hΦ₀_cont.continuousOn
    obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := hK_comp.exists_isMaxOn hK_ne hΦ₀_cont.continuousOn
    let A : ℝ := Φ₀ pMin
    let B : ℝ := Φ₀ pMax
    have hA_pos : 0 < A := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne_all pMin.1 pMin.2))
    have hAB : A ≤ B := hpMin_le hpMax_mem
    have hΦ₀_all : ∀ x ω : ℝ, A ≤ Φ₀ (x, ω) ∧ Φ₀ (x, ω) ≤ B := fun x ω ↦ by
      let x₀ : ℝ := x - (⌊x⌋ : ℝ)
      let ω₀ : ℝ := ω - (⌊ω⌋ : ℝ)
      have hp₀ : (x₀, ω₀) ∈ K :=
        ⟨⟨sub_nonneg.mpr (Int.floor_le x), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩,
         ⟨sub_nonneg.mpr (Int.floor_le ω), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ω)).le⟩⟩
      have hΦ_eq : Φ₀ (x, ω) = Φ₀ (x₀, ω₀) := by
        calc Φ₀ (x, ω)
            = Φ₀ (x₀ + (⌊x⌋ : ℝ), ω₀ + (⌊ω⌋ : ℝ)) := by
              congr 1; ext <;> dsimp only [x₀, ω₀] <;> ring
          _ = Φ₀ (x₀, ω₀) := by
              dsimp only [Φ₀]
              rw [norm_zak_add_int_left, zak_add_int_right]
      rw [hΦ_eq]
      exact ⟨hpMin_le hp₀, hpMax_ge hp₀⟩
    have hf1 := (isHilbertFrame_multiZ2_iff_zak (M := 1) (g := fun _ ↦ g) (fun _ ↦ hg) A B).mpr
      ⟨hA_pos, hAB, fun x ω ↦ by simpa [Φ₀] using hΦ₀_all x ω⟩
    let σ : Fin 1 × (ℤ × ℤ) ≃ latticeZ2 :=
      (Equiv.uniqueProd (ℤ × ℤ) (Fin 1)).trans intProdEquivLatticeZ2
    have hcomp : gaborFamily gLp latticeZ2 ∘ σ =
        fun p : Fin 1 × (ℤ × ℤ) ↦
          Gabor.timeFreqShiftLp (p.2.1 : ℝ) (p.2.2 : ℝ) gLp := by
      funext ⟨i, km⟩
      simp only [Function.comp_apply, gaborFamily_apply, tfShift_def, Gabor.timeFreqShiftLp_apply]
      rfl
    refine ⟨A, B, ?_⟩
    rw [hunion, isSingleGaborFrame_iff, ← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ, hcomp]
    exact hf1
  · have hdisj : Disjoint ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2) ((· + z) '' latticeZ2) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨k₁, m₁⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨k₂, m₂⟩, rfl⟩, h2⟩
      apply hz
      refine ⟨⟨k₁ - k₂, m₁ - m₂⟩, Prod.ext ?_ ?_⟩
      · have hfst := congrArg Prod.fst h2
        simp only [Prod.fst_add, add_zero] at hfst
        push_cast; linarith
      · have hsnd := congrArg Prod.snd h2
        simp only [Prod.snd_add, add_zero] at hsnd
        push_cast; linarith
    let Φ : ℝ × ℝ → ℝ := fun p ↦ ‖zak g p.1 p.2‖ ^ 2 + ‖zak g (p.1 + z.1) (p.2 + z.2)‖ ^ 2
    have hΦ_cont : Continuous Φ := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ ‖zak g p.1 p.2‖ ^ 2) := (hg.continuous_zak.norm).pow 2
      have h2 : Continuous (fun p : ℝ × ℝ ↦ ‖zak g (p.1 + z.1) (p.2 + z.2)‖ ^ 2) := by
        have hc : Continuous (fun p : ℝ × ℝ ↦ (p.1 + z.1, p.2 + z.2)) :=
          (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
        exact ((hg.continuous_zak.comp hc).norm).pow 2
      exact h1.add h2
    have hΦ_pos : ∀ x ω : ℝ, 0 < Φ (x, ω) := fun x ω ↦ by
      rcases hno x ω with h1 | h2
      · dsimp only [Φ]; positivity [norm_pos_iff.mpr h1]
      · dsimp only [Φ]; positivity [norm_pos_iff.mpr h2]
    obtain ⟨pMin, _, hpMin_le⟩ := hK_comp.exists_isMinOn hK_ne hΦ_cont.continuousOn
    obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont.continuousOn
    let A : ℝ := Φ pMin
    let B : ℝ := Φ pMax
    have hA_pos : 0 < A := hΦ_pos pMin.1 pMin.2
    have hAB : A ≤ B := hpMin_le hpMax_mem
    have hΦ_all : ∀ x ω : ℝ, A ≤ Φ (x, ω) ∧ Φ (x, ω) ≤ B := fun x ω ↦ by
      let x₀ : ℝ := x - (⌊x⌋ : ℝ)
      let ω₀ : ℝ := ω - (⌊ω⌋ : ℝ)
      have hp₀ : (x₀, ω₀) ∈ K :=
        ⟨⟨sub_nonneg.mpr (Int.floor_le x), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩,
         ⟨sub_nonneg.mpr (Int.floor_le ω), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ω)).le⟩⟩
      have hΦ_eq : Φ (x, ω) = Φ (x₀, ω₀) := by
        calc Φ (x, ω)
            = Φ (x₀ + (⌊x⌋ : ℝ), ω₀ + (⌊ω⌋ : ℝ)) := by
              congr 1; ext <;> dsimp only [x₀, ω₀] <;> ring
          _ = Φ (x₀, ω₀) := by
              dsimp only [Φ]
              rw [show x₀ + (⌊x⌋ : ℝ) + z.1 = (x₀ + z.1) + (⌊x⌋ : ℝ) by ring,
                show ω₀ + (⌊ω⌋ : ℝ) + z.2 = (ω₀ + z.2) + (⌊ω⌋ : ℝ) by ring,
                norm_zak_add_int_left, zak_add_int_right,
                norm_zak_add_int_left, zak_add_int_right]
      rw [hΦ_eq]
      exact ⟨hpMin_le hp₀, hpMax_ge hp₀⟩
    let w : Fin 2 → ℝ → ℂ := fun j ↦
      Gabor.timeFreqShiftFun (![((0 : ℝ), (0 : ℝ)), z] j).1 (![((0 : ℝ), (0 : ℝ)), z] j).2 g
    have hw_wiener : ∀ j : Fin 2, InWienerSpace (w j) := fun j ↦
      inWienerSpace_timeFreqShiftFun hg _ _
    have hzak_sum : ∀ x ω : ℝ, ∑ j : Fin 2, ‖zak (w j) x ω‖ ^ 2 = Φ (x, ω) := fun x ω ↦ by
      rw [Fin.sum_univ_two]
      dsimp only [w, Φ]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zak_timeFreqShiftFun, norm_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_mul, add_zero]
      have hnorm : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (z.2 : ℂ))‖ = 1 := by
        rw [show -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (z.2 : ℂ) =
          ((-2 * Real.pi * x * z.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hnorm, one_mul]
    have hframe2 := (isHilbertFrame_multiZ2_iff_zak hw_wiener A B).mpr
      ⟨hA_pos, hAB, fun x ω ↦ by rw [hzak_sum]; exact hΦ_all x ω⟩
    have hw_toLp : ∀ j : Fin 2,
        (hw_wiener j).memWienerShiftSpace.memLp_two.toLp (w j) =
          tfShift (![((0 : ℝ), (0 : ℝ)), z] j) gLp := by
      intro j
      fin_cases j
      · have hw0 : w 0 = g := by
          ext t
          simp [w, Gabor.timeFreqShiftFun_apply]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Prod.mk_zero_zero, tfShift_zero]
        refine Lp.ext ?_
        filter_upwards [(hw_wiener 0).memWienerShiftSpace.memLp_two.coeFn_toLp,
          hg.memWienerShiftSpace.memLp_two.coeFn_toLp] with t h1 h2
        rw [h1, h2, hw0]
      · have hw1 : w 1 = Gabor.timeFreqShiftFun z.1 z.2 g := rfl
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          tfShift_def]
        refine Lp.ext ?_
        filter_upwards [(hw_wiener 1).memWienerShiftSpace.memLp_two.coeFn_toLp,
          Gabor.coeFn_timeFreqShiftLp_toLp z.1 z.2 hg.memWienerShiftSpace.memLp_two] with t h1 h2
        rw [h1, h2, hw1]
    have hfn_eq : (fun j : Fin 2 ↦ tfShift (![((0 : ℝ), (0 : ℝ)), z] j) gLp) =
        fun j : Fin 2 ↦ (hw_wiener j).memWienerShiftSpace.memLp_two.toLp (w j) :=
      funext fun j ↦ (hw_toLp j).symm
    have hmulti : IsGaborSystemFrame
        (fun j : Fin 2 ↦ tfShift (![((0 : ℝ), (0 : ℝ)), z] j) gLp) latticeZ2 A B := by
      rw [hfn_eq, isGaborSystemFrame_finTwo_z2_iff_multiZ2 hw_wiener]
      exact hframe2
    have hunion : ((· + ((0 : ℝ), (0 : ℝ))) '' latticeZ2) ∪ ((· + z) '' latticeZ2) =
        latticeZ2 ∪ ((· + z) '' latticeZ2) := by
      ext p
      simp [Prod.mk_zero_zero]
    have hsingle := (isGaborSystemFrame_twoShift_iff_union gLp latticeZ2 _ _ hdisj A B).mp hmulti
    rw [hunion] at hsingle
    exact ⟨A, B, hsingle⟩

/-- Double over-sampling criterion when all Zak zeros of `g ∈ W₀(ℝ)` lie in
`ℤ² ∪ (ℤ + 1/2)²` (`Zak_SampTA_Faulhuber.tex`, line 413): for every `z ∉ ℤ² ∪ (ℤ + 1/2)²`,
`G(g, ℤ² ∪ (ℤ² + z))` is a Gabor frame for `L²(ℝ, ℂ)`. -/
theorem isSingleGaborFrame_doubleOversampling_of_zeros_subset_quincunx {g : ℝ → ℂ}
    (hg : InWienerSpace g)
    (hzeros : ∀ x ω : ℝ, zak g x ω = 0 → (x, ω) ∈ latticeZ2 ∪ latticeZ2HalfBoth)
    {z : ℝ × ℝ} (hz : z ∉ latticeZ2 ∪ latticeZ2HalfBoth) :
    ∃ A B : ℝ, IsSingleGaborFrame (hg.memWienerShiftSpace.memLp_two.toLp g)
      (latticeZ2 ∪ ((· + z) '' latticeZ2)) A B := by
  refine isSingleGaborFrame_doubleOversampling_of_no_common_zak_zero hg z fun x ω ↦ ?_
  by_cases h1 : zak g x ω = 0
  · right
    intro h2
    apply hz
    rcases hzeros x ω h1 with (⟨⟨k₁, m₁⟩, hkm₁⟩ | ⟨⟨k₁, m₁⟩, hkm₁⟩) <;>
      rcases hzeros (x + z.1) (ω + z.2) h2 with (⟨⟨k₂, m₂⟩, hkm₂⟩ | ⟨⟨k₂, m₂⟩, hkm₂⟩)
    · left
      refine ⟨⟨k₂ - k₁, m₂ - m₁⟩, Prod.ext ?_ ?_⟩
      · have hx1 := congrArg Prod.fst hkm₁
        have hx2 := congrArg Prod.fst hkm₂
        dsimp only at hx1 hx2; push_cast; linarith
      · have hω1 := congrArg Prod.snd hkm₁
        have hω2 := congrArg Prod.snd hkm₂
        dsimp only at hω1 hω2; push_cast; linarith
    · right
      refine ⟨⟨k₂ - k₁, m₂ - m₁⟩, Prod.ext ?_ ?_⟩
      · have hx1 := congrArg Prod.fst hkm₁
        have hx2 := congrArg Prod.fst hkm₂
        dsimp only at hx1 hx2; push_cast; linarith
      · have hω1 := congrArg Prod.snd hkm₁
        have hω2 := congrArg Prod.snd hkm₂
        dsimp only at hω1 hω2; push_cast; linarith
    · right
      refine ⟨⟨k₂ - k₁ - 1, m₂ - m₁ - 1⟩, Prod.ext ?_ ?_⟩
      · have hx1 := congrArg Prod.fst hkm₁
        have hx2 := congrArg Prod.fst hkm₂
        dsimp only at hx1 hx2; push_cast; linarith
      · have hω1 := congrArg Prod.snd hkm₁
        have hω2 := congrArg Prod.snd hkm₂
        dsimp only at hω1 hω2; push_cast; linarith
    · left
      refine ⟨⟨k₂ - k₁, m₂ - m₁⟩, Prod.ext ?_ ?_⟩
      · have hx1 := congrArg Prod.fst hkm₁
        have hx2 := congrArg Prod.fst hkm₂
        dsimp only at hx1 hx2; push_cast; linarith
      · have hω1 := congrArg Prod.snd hkm₁
        have hω2 := congrArg Prod.snd hkm₂
        dsimp only at hω1 hω2; push_cast; linarith
  · exact Or.inl h1

/-- Symplectic invariance of double over-sampling Gabor frames (`Zak_SampTA_Faulhuber.tex`,
line 415): if `G(g₀, ℤ² ∪ (ℤ² + z))` is an `(A, B)`-frame and `U = R_r ∘ V_q ∘ D_a` (`a > 0`)
with `Λ = U '' ℤ²` and `𝒰 = ℱ_r ∘ 𝒱_q ∘ 𝒟_a`, then `G(𝒰 g₀, Λ ∪ (Λ + U z))` is also an
`(A, B)`-frame. -/
theorem isSingleGaborFrame_doubleOversampling_symplectic {g₀ : L2R} {z : ℝ × ℝ} {A B : ℝ}
    (hf : IsSingleGaborFrame g₀ (latticeZ2 ∪ ((· + z) '' latticeZ2)) A B)
    (r q : ℝ) {a : ℝ} (ha : 0 < a) :
    let 𝒰 : L2R ≃ₗᵢ[ℂ] L2R := (dilateOp ha).trans ((chirpOp q).trans (frftOp r))
    let U : ℝ × ℝ ≃ ℝ × ℝ := (dilatePlane ha).trans ((chirpPlane q).trans (rotPlaneClockwise r))
    IsSingleGaborFrame (𝒰 g₀) ((U '' latticeZ2) ∪ ((· + U z) '' (U '' latticeZ2))) A B := by
  intro 𝒰 U
  have hpair : IsOperatorIsoPair 𝒰 U :=
    (isOperatorIsoPair_frft r).comp ((isOperatorIsoPair_chirp q).comp (isOperatorIsoPair_dilate ha))
  have hU_add : ∀ u v : ℝ × ℝ, U (u + v) = U u + U v := fun u v ↦ by
    simp only [U, Equiv.trans_apply, dilatePlane_apply, chirpPlane_apply, rotPlaneClockwise_apply,
      Prod.fst_add, Prod.snd_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have himg : U '' (latticeZ2 ∪ ((· + z) '' latticeZ2)) =
      (U '' latticeZ2) ∪ ((· + U z) '' (U '' latticeZ2)) := by
    ext p
    simp only [mem_image, mem_union]
    constructor
    · rintro ⟨q, hq | ⟨w, hw, rfl⟩, rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
      · exact Or.inr ⟨U w, ⟨w, hw, rfl⟩, by rw [hU_add, add_comm]⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
      · exact ⟨q, Or.inl hq, rfl⟩
      · exact ⟨w + z, Or.inr ⟨w, hw, rfl⟩, by rw [hU_add, add_comm]⟩
  rw [← himg]
  exact (hpair.isSingleGaborFrame_iff g₀ (latticeZ2 ∪ ((· + z) '' latticeZ2)) A B).mpr hf

end Papers.arxiv_2502_08358
