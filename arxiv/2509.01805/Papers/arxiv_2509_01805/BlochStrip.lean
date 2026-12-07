module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen E. Read, Giada Risso, Adel Djellouli,
   Katia Bertoldi, Arnaud Lazarus, "Wave-number lock-in in buckled elastic structures: an
   analogue to parametric instabilities", arXiv:2509.01805v1, https://arxiv.org/abs/2509.01805v1,
   DOI: https://doi.org/10.1103/56q8-bjw2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicDecimation
public import PaperLib.Analysis.ODE.HillHarmonicBalance.FloquetModes

/-!
# Modulated Elastic Strip, Bloch Wave Conditions, and Unit-Cell Reconstruction

This module formalizes the geometric specification, Bloch wave boundary conditions, first Brillouin
zone symmetry, extended reciprocal wavenumber spectra, unit-cell Bloch-mode reconstruction, discrete
Fourier transform conjugate symmetry, and experimental and finite-element parameter instantiations
for the height-modulated elastic strip under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_01805.ModulatedStrip`, `heightProfile`, `lamRec`, `lamModRatio`,
  `postbucklingScaleFactor`: modulated strip geometry, unmodulated buckling wavelength
  $\lambda_{\mathrm{rec}} = 3.256 H_0$, normalized wavelength ratio, and post-buckling mesh scale
  factor $\varepsilon = 0.05 t$.
* `blochFactor`, `IsBlochPerturbation`, `isBlochPerturbation_conj`,
  `one_div_sub_mem_Icc_half`, `exists_firstBrillouin_half_of_Ico`, `nuUnmod`: Bloch periodic
  boundary conditions, first Brillouin zone reduction $[0, 1/L^*) \to [0, 0.5/L^*]$, and
  unmodulated strip validation.
* `extendedWavenumber`, `reBlochMode`, `periodic_reBlochMode_of_mul_eq_int`,
  `antiperiodic_reBlochMode_of_mul_eq_half_add_int`, `periodic_reBlochMode_of_mul_eq_div_nat`,
  `not_isPosPeriodic_reBlochMode_of_irrational`: extended reciprocal spectrum
  $\tilde{\nu}^* = n/\lambda_{\mathrm{mod}} \pm \tilde{\nu}$ and lock-in / rational subharmonic /
  irrational quasi-periodic classification.
* `blochCellCoord`, `blochExtend`, `isBlochPerturbation_blochExtend`, `blochExtend_eqOn_Ico`,
  `blochExtend_re_eq`, `continuous_blochExtend`, `paperBlochReconstruction`,
  `paperReconstruction_not_blochPeriodic_example`: repaired periodic unit-cell Bloch extension,
  global continuity under the Bloch boundary gluing condition, and discrepancy/non-periodicity
  witness for the printed reconstruction formula.
* `stripDFTConjugateSymmetry`, `stripDFTConjugateSymmetry_norm`, `experimentalStrip`,
  `feBlochStrip`: real-signal DFT conjugate symmetry at $n_{\mathrm{fft}} = 2^{14}$ and
  experimental / finite-element strip instantiations.

## Source correspondence

* Source file: `mainPRL.tex` (main text ll. 155–227 and Appendix D, Sections D.1–D.2,
  ll. 763–919, 976).
* `ModulatedStrip`, `heightProfile`, `lamRec`, `lamModRatio`: ll. 157–168, 194, 790–792.
* `postbucklingScaleFactor`: ll. 832–835 ($\varepsilon = 0.05 t$).
* `IsBlochPerturbation`, `blochFactor`, `isBlochPerturbation_conj`, `nuUnmod`: ll. 184–191,
  865–885.
* `extendedWavenumber`, `reBlochMode` periodicity classification: ll. 809–817.
* `blochCellCoord`, `blochExtend`, `blochExtend_re_eq`, `continuous_blochExtend`: ll. 910–916.
* `stripDFTConjugateSymmetry`: ll. 785, 976 ($n_{\mathrm{fft}} = 2^{14}$).
* `experimentalStrip`, `feBlochStrip`: ll. 197–199, 775, 900.
-/

public section

open Filter Set
open scoped ComplexConjugate Real Topology ZMod

namespace Papers.arxiv_2509_01805

/-! ### 1. Modulated Elastic Strip Geometry -/

section ModulatedStripGeometry

/-- Geometric parameters of an axially compressed elastic strip with periodically modulated height:
nominal height `H0`, modulation amplitude `H1`, modulation wavelength `lamMod`, out-of-plane
thickness `t`, and finite length `L`. -/
@[ext]
structure ModulatedStrip where
  /-- Nominal strip height $H_0$. -/
  H0 : ℝ
  /-- Height modulation amplitude $H_1$. -/
  H1 : ℝ
  /-- Spatial modulation wavelength $\lambda_{\mathrm{mod}}$. -/
  lamMod : ℝ
  /-- Out-of-plane strip thickness $t$. -/
  t : ℝ
  /-- Finite strip length $L$. -/
  L : ℝ

/-- Spatial height profile $H(x) = H_0 + H_1 \cos(2\pi x / \lambda_{\mathrm{mod}})$ of a
modulated elastic strip. -/
@[expose]
noncomputable def heightProfile (s : ModulatedStrip) (x : ℝ) : ℝ :=
  s.H0 + s.H1 * Real.cos (2 * Real.pi / s.lamMod * x)

/-- Unfolded function-level formula for `heightProfile`. -/
theorem heightProfile_def (s : ModulatedStrip) :
    heightProfile s = fun x ↦ s.H0 + s.H1 * Real.cos (2 * Real.pi / s.lamMod * x) := rfl

/-- Pointwise evaluation formula for `heightProfile`. -/
@[simp, grind =]
theorem heightProfile_apply (s : ModulatedStrip) (x : ℝ) :
    heightProfile s x = s.H0 + s.H1 * Real.cos (2 * Real.pi / s.lamMod * x) := rfl

/-- At `x = 0`, the strip height equals `H0 + H1`. -/
theorem heightProfile_zero (s : ModulatedStrip) : heightProfile s 0 = s.H0 + s.H1 := by
  rw [heightProfile_apply s 0]; simp

/-- Reflection symmetry of the cosine height profile: `heightProfile s (-x) = heightProfile s x`. -/
theorem heightProfile_neg (s : ModulatedStrip) (x : ℝ) :
    heightProfile s (-x) = heightProfile s x := by
  rw [heightProfile_apply s (-x), heightProfile_apply s x, mul_neg, Real.cos_neg]

/-- When `s.lamMod ≠ 0`, `heightProfile s` is `s.lamMod`-periodic. -/
theorem heightProfile_periodic (s : ModulatedStrip) (hlam : s.lamMod ≠ 0) :
    Function.Periodic (heightProfile s) s.lamMod := fun x ↦ by
  have harg : 2 * Real.pi / s.lamMod * (x + s.lamMod) =
      2 * Real.pi / s.lamMod * x + 2 * Real.pi := by
    rw [mul_add, div_mul_cancel₀ _ hlam]
  simp [heightProfile_apply, harg, Real.cos_add_two_pi]

/-- Strict positivity of the strip height profile whenever `|s.H1| < s.H0`. -/
theorem heightProfile_pos (s : ModulatedStrip) (hamp : |s.H1| < s.H0) (x : ℝ) :
    0 < heightProfile s x := by
  have hle : |s.H1 * Real.cos (2 * Real.pi / s.lamMod * x)| ≤ |s.H1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg s.H1)
      (Real.abs_cos_le_one (2 * Real.pi / s.lamMod * x))
  have hneg : -|s.H1| ≤ s.H1 * Real.cos (2 * Real.pi / s.lamMod * x) :=
    (neg_le_neg hle).trans (neg_abs_le _)
  linarith [heightProfile_apply s x]

/-- Theoretical buckling wavelength $\lambda_{\mathrm{rec}} = 3.256 H_0$ of an unmodulated
rectangular strip of nominal height $H_0$. -/
@[expose]
noncomputable def lamRec (H0 : ℝ) : ℝ := 3.256 * H0

/-- Definitional formula for `lamRec`. -/
theorem lamRec_def (H0 : ℝ) : lamRec H0 = 3.256 * H0 := rfl

/-- Positivity of `lamRec H0` for positive nominal height `H0`. -/
theorem lamRec_pos {H0 : ℝ} (hH0 : 0 < H0) : 0 < lamRec H0 := by
  unfold lamRec; positivity

/-- Normalized modulation wavelength $\lambda_{\mathrm{mod}} / \lambda_{\mathrm{rec}}$. -/
@[expose]
noncomputable def lamModRatio (s : ModulatedStrip) : ℝ := s.lamMod / lamRec s.H0

/-- Definitional formula for `lamModRatio`. -/
theorem lamModRatio_def (s : ModulatedStrip) : lamModRatio s = s.lamMod / lamRec s.H0 := rfl

/-- Across `lamMod ∈ [5, 50]` at nominal height `H0 = 5`, `lamModRatio` spans
`[1 / 3.256, 10 / 3.256]`, contained in `(0.307, 3.08)`. -/
theorem lamModRatio_bounds_of_H0_eq_five {s : ModulatedStrip} (hH0 : s.H0 = 5)
    (hlam : s.lamMod ∈ Set.Icc 5 50) :
    (1 / 3.256 ≤ lamModRatio s ∧ lamModRatio s ≤ 10 / 3.256) ∧
      lamModRatio s ∈ Set.Ioo 0.307 3.08 := by
  have hrec : lamRec s.H0 = 3.256 * 5 := by rw [lamRec_def, hH0]
  have h1 : 1 / 3.256 ≤ lamModRatio s := by
    rw [lamModRatio_def, hrec]
    linarith [div_le_div_of_nonneg_right hlam.1 (by norm_num : (0 : ℝ) ≤ 3.256 * 5)]
  have h2 : lamModRatio s ≤ 10 / 3.256 := by
    rw [lamModRatio_def, hrec]
    linarith [div_le_div_of_nonneg_right hlam.2 (by norm_num : (0 : ℝ) ≤ 3.256 * 5)]
  exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

/-- At `H0 = 5` and `lamMod = 5`, `lamModRatio s = 1 / 3.256 ∈ (0.307, 0.308)`. -/
theorem lamModRatio_eq_five_five {s : ModulatedStrip} (hH0 : s.H0 = 5) (hlam : s.lamMod = 5) :
    lamModRatio s = 1 / 3.256 ∧ lamModRatio s ∈ Set.Ioo 0.307 0.308 := by
  have heq : lamModRatio s = 1 / 3.256 := by
    rw [lamModRatio_def, lamRec_def, hH0, hlam]; norm_num
  exact ⟨heq, heq ▸ ⟨by norm_num, by norm_num⟩⟩

/-- At `H0 = 5` and `lamMod = 50`, `lamModRatio s = 10 / 3.256 ∈ (3.07, 3.08)`. -/
theorem lamModRatio_eq_five_fifty {s : ModulatedStrip} (hH0 : s.H0 = 5)
    (hlam : s.lamMod = 50) :
    lamModRatio s = 10 / 3.256 ∧ lamModRatio s ∈ Set.Ioo 3.07 3.08 := by
  have heq : lamModRatio s = 10 / 3.256 := by
    rw [lamModRatio_def, lamRec_def, hH0, hlam]; norm_num
  exact ⟨heq, heq ▸ ⟨by norm_num, by norm_num⟩⟩

/-- Post-buckling geometric imperfection amplitude scale factor $\varepsilon = 0.05 t$. -/
@[expose]
noncomputable def postbucklingScaleFactor (s : ModulatedStrip) : ℝ := 0.05 * s.t

/-- Definitional formula for `postbucklingScaleFactor`. -/
theorem postbucklingScaleFactor_def (s : ModulatedStrip) :
    postbucklingScaleFactor s = 0.05 * s.t := rfl

/-- Nonnegativity of `postbucklingScaleFactor s` for nonnegative thickness `s.t`. -/
theorem postbucklingScaleFactor_nonneg {s : ModulatedStrip} (ht : 0 ≤ s.t) :
    0 ≤ postbucklingScaleFactor s := by
  unfold postbucklingScaleFactor; positivity

end ModulatedStripGeometry

/-! ### 2. Bloch Boundary Conditions and First Brillouin Zone Symmetry -/

section BlochBoundaryConditions

/-- Complex Bloch phase multiplier $\exp(i 2\pi \tilde{\nu} L^*)$ across a unit cell of length
$L^*$. -/
@[expose]
noncomputable def blochFactor (Lstar nu : ℝ) : ℂ :=
  Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ))

/-- Definitional formula for `blochFactor`. -/
theorem blochFactor_def (Lstar nu : ℝ) :
    blochFactor Lstar nu =
      Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ)) := rfl

/-- The Bloch multiplier lies on the complex unit circle: `‖blochFactor Lstar nu‖ = 1`. -/
theorem norm_blochFactor (Lstar nu : ℝ) : ‖blochFactor Lstar nu‖ = 1 := by
  rw [blochFactor_def, Complex.norm_exp]
  have hre : (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ)).re = 0 := by
    have heq : Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) =
        ((2 * Real.pi * nu * Lstar : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- At `nu = 0`, the Bloch multiplier equals `1`. -/
@[simp]
theorem blochFactor_zero_right (Lstar : ℝ) : blochFactor Lstar 0 = 1 := by
  simp [blochFactor_def]

/-- Reciprocal lattice invariance of `blochFactor`: shifting `nu` by `n / Lstar` (`Lstar ≠ 0`,
`n : ℤ`) preserves `blochFactor Lstar`. -/
theorem blochFactor_add_div (Lstar : ℝ) (hL : Lstar ≠ 0) (nu : ℝ) (n : ℤ) :
    blochFactor Lstar (nu + (n : ℝ) / Lstar) = blochFactor Lstar nu := by
  rw [blochFactor_def, blochFactor_def]
  have hL_ne : (Lstar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have harg : Complex.I * 2 * (Real.pi : ℂ) * ((nu + (n : ℝ) / Lstar : ℝ) : ℂ) * (Lstar : ℂ) =
      Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) +
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hL_ne]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Complex conjugation negates the Bloch wavenumber:
`blochFactor Lstar (-nu) = star (blochFactor Lstar nu)`. -/
theorem blochFactor_neg (Lstar nu : ℝ) : blochFactor Lstar (-nu) = star (blochFactor Lstar nu) := by
  rw [blochFactor_def, blochFactor_def]
  change _ = (starRingEnd ℂ) _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_neg]
  ring

/-- Combined reciprocal-lattice and conjugation symmetry of `blochFactor`:
for `Lstar ≠ 0`, `blochFactor Lstar (1 / Lstar - nu) = star (blochFactor Lstar nu)`. -/
theorem blochFactor_one_div_sub (Lstar : ℝ) (hL : Lstar ≠ 0) (nu : ℝ) :
    blochFactor Lstar (1 / Lstar - nu) = star (blochFactor Lstar nu) := by
  have hrewrite : (1 : ℝ) / Lstar - nu = -nu + ((1 : ℤ) : ℝ) / Lstar := by
    push_cast; ring
  rw [hrewrite, blochFactor_add_div Lstar hL (-nu) 1, blochFactor_neg]

/-- Bloch-periodic boundary condition for a 3D complex displacement perturbation `u : ℝ → Fin 3 → ℂ`
on a unit cell of length `Lstar`: `u (x + Lstar) = exp (i 2π ν L*) • u x` for all `x : ℝ`. -/
@[expose]
def IsBlochPerturbation (Lstar nu : ℝ) (u : ℝ → Fin 3 → ℂ) : Prop :=
  ∀ x : ℝ, u (x + Lstar) =
    Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ)) • u x

/-- Unfolded formula for `IsBlochPerturbation`. -/
theorem isBlochPerturbation_def (Lstar nu : ℝ) (u : ℝ → Fin 3 → ℂ) :
    IsBlochPerturbation Lstar nu u =
      (∀ x : ℝ, u (x + Lstar) =
        Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ)) • u x) := rfl

/-- Characterization of `IsBlochPerturbation` in terms of `blochFactor`. -/
@[grind =]
theorem isBlochPerturbation_iff (Lstar nu : ℝ) (u : ℝ → Fin 3 → ℂ) :
    IsBlochPerturbation Lstar nu u ↔ ∀ x : ℝ, u (x + Lstar) = blochFactor Lstar nu • u x :=
  Iff.rfl

/-- Reciprocal-lattice shift invariance of `IsBlochPerturbation`. -/
theorem isBlochPerturbation_add_div {Lstar nu : ℝ} {u : ℝ → Fin 3 → ℂ} (hL : Lstar ≠ 0) (n : ℤ) :
    IsBlochPerturbation Lstar (nu + (n : ℝ) / Lstar) u ↔ IsBlochPerturbation Lstar nu u := by
  simp only [isBlochPerturbation_iff, blochFactor_add_div Lstar hL nu n]

/-- Conjugation symmetry of the Bloch boundary condition: if `u` satisfies `IsBlochPerturbation`
at wavenumber `nu` (`Lstar ≠ 0`), then its entrywise complex conjugate satisfies
`IsBlochPerturbation` at wavenumber `1 / Lstar - nu`. -/
theorem isBlochPerturbation_conj {Lstar nu : ℝ} {u : ℝ → Fin 3 → ℂ} (hL : Lstar ≠ 0)
    (hu : IsBlochPerturbation Lstar nu u) :
    IsBlochPerturbation Lstar (1 / Lstar - nu) (fun x j ↦ star (u x j)) := by
  intro x; ext j
  have hx := congrFun (hu x) j
  simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
  rw [hx, star_mul']
  change star (blochFactor Lstar nu) * star (u x j) =
    blochFactor Lstar (1 / Lstar - nu) * star (u x j)
  rw [blochFactor_one_div_sub Lstar hL nu]

/-- Brillouin-zone folding of the upper half `[1 / (2 * Lstar), 1 / Lstar)` onto
`[0, 1 / (2 * Lstar)]` via `nu ↦ 1 / Lstar - nu`. -/
theorem one_div_sub_mem_Icc_half {Lstar nu : ℝ} (hL : Lstar ≠ 0)
    (hnu : nu ∈ Set.Ico (1 / (2 * Lstar)) (1 / Lstar)) :
    1 / Lstar - nu ∈ Set.Icc 0 (1 / (2 * Lstar)) := by
  have hhalf : 1 / Lstar - 1 / (2 * Lstar) = 1 / (2 * Lstar) := by
    field_simp [hL]; ring
  exact ⟨by linarith [hnu.2], by linarith [hnu.1]⟩

/-- Any wavenumber `nu` can be shifted into the first Brillouin zone `[0, 1 / Lstar)` (`0 < Lstar`)
while preserving `IsBlochPerturbation`. -/
theorem exists_firstBrillouin_Ico {Lstar : ℝ} (hL : 0 < Lstar) (nu : ℝ)
    {u : ℝ → Fin 3 → ℂ} (hu : IsBlochPerturbation Lstar nu u) :
    ∃ nu₀ ∈ Set.Ico 0 (1 / Lstar), IsBlochPerturbation Lstar nu₀ u := by
  let m : ℤ := -⌊nu * Lstar⌋
  refine ⟨nu + (m : ℝ) / Lstar, ⟨?_, ?_⟩,
    (isBlochPerturbation_add_div hL.ne' m).mpr hu⟩
  · have hle : (⌊nu * Lstar⌋ : ℝ) ≤ nu * Lstar := Int.floor_le (nu * Lstar)
    have hmul : 0 ≤ (nu + (m : ℝ) / Lstar) * Lstar := by
      have hm : (m : ℝ) = -(⌊nu * Lstar⌋ : ℝ) := by simp [m]
      rw [add_mul, div_mul_cancel₀ _ hL.ne', hm]; linarith
    exact nonneg_of_mul_nonneg_left hmul hL
  · have hlt : nu * Lstar < (⌊nu * Lstar⌋ : ℝ) + 1 := Int.lt_floor_add_one (nu * Lstar)
    have hmul : (nu + (m : ℝ) / Lstar) * Lstar < 1 := by
      have hm : (m : ℝ) = -(⌊nu * Lstar⌋ : ℝ) := by simp [m]
      rw [add_mul, div_mul_cancel₀ _ hL.ne', hm]; linarith
    exact (lt_div_iff₀ hL).mpr hmul

/-- Half-Brillouin-zone reduction: any `nu ∈ [0, 1 / Lstar)` reduces either directly or via complex
conjugation to a Bloch perturbation in `[0, 1 / (2 * Lstar)]`. -/
theorem exists_firstBrillouin_half_of_Ico {Lstar nu : ℝ} (hL : Lstar ≠ 0)
    (hnu : nu ∈ Set.Ico 0 (1 / Lstar)) {u : ℝ → Fin 3 → ℂ}
    (hu : IsBlochPerturbation Lstar nu u) :
    ∃ nu₀ ∈ Set.Icc 0 (1 / (2 * Lstar)), ∃ u₀ : ℝ → Fin 3 → ℂ,
      IsBlochPerturbation Lstar nu₀ u₀ ∧
        ((nu₀ = nu ∧ u₀ = u) ∨ (nu₀ = 1 / Lstar - nu ∧ u₀ = fun x j ↦ star (u x j))) := by
  by_cases hle : nu ≤ 1 / (2 * Lstar)
  · exact ⟨nu, ⟨hnu.1, hle⟩, u, hu, Or.inl ⟨rfl, rfl⟩⟩
  · push Not at hle
    exact ⟨1 / Lstar - nu, one_div_sub_mem_Icc_half hL ⟨hle.le, hnu.2⟩,
      fun x j ↦ star (u x j), isBlochPerturbation_conj hL hu, Or.inr ⟨rfl, rfl⟩⟩

/-- Expected unmodulated fundamental buckling wavenumber $\tilde{\nu}_{\mathrm{unmod}} =
1 / \lambda_{\mathrm{rec}}(H_0) = 1 / (3.256 H_0)$. -/
@[expose]
noncomputable def nuUnmod (H0 : ℝ) : ℝ := 1 / lamRec H0

/-- Definitional formula for `nuUnmod`. -/
theorem nuUnmod_def (H0 : ℝ) : nuUnmod H0 = 1 / lamRec H0 := rfl

/-- For unit-cell length $L^* = H_0 > 0$, `nuUnmod H0 * H0` lies strictly inside `(0, 0.5)`. -/
theorem nuUnmod_mul_self_bounds {H0 : ℝ} (hH0 : 0 < H0) :
    0 < nuUnmod H0 * H0 ∧ nuUnmod H0 * H0 < 0.5 := by
  have heq : nuUnmod H0 * H0 = 1 / 3.256 := by
    rw [nuUnmod_def, lamRec_def]; field_simp [hH0.ne']
  rw [heq]
  exact ⟨by norm_num, by norm_num⟩

/-- For `0 < H0`, `nuUnmod H0` lies in the reduced half Brillouin zone `[0, 1 / (2 * H0)]`. -/
theorem nuUnmod_mem_Icc_half {H0 : ℝ} (hH0 : 0 < H0) :
    nuUnmod H0 ∈ Set.Icc 0 (1 / (2 * H0)) := by
  obtain ⟨hpos, hlt⟩ := nuUnmod_mul_self_bounds hH0
  exact ⟨(div_pos hpos hH0).le.trans_eq (by rw [mul_div_cancel_right₀ _ hH0.ne']),
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * H0)).mpr (by linarith)⟩

end BlochBoundaryConditions

/-! ### 3. Extended Reciprocal Wavenumber Spectrum and Lock-In Periodicity -/

section ExtendedSpectrumAndPeriodicity

/-- Extended reciprocal-space wavenumber $\tilde{\nu}^* = n / \lambda_{\mathrm{mod}} +
\mathrm{sgn} \cdot \tilde{\nu}$ ($n \in \mathbb{Z}$, $\mathrm{sgn} \in \{\pm 1\}$). -/
@[expose]
noncomputable def extendedWavenumber (lamMod : ℝ) (n sgn : ℤ) (nu : ℝ) : ℝ :=
  (n : ℝ) / lamMod + (sgn : ℝ) * nu

/-- Definitional formula for `extendedWavenumber`. -/
theorem extendedWavenumber_def (lamMod : ℝ) (n sgn : ℤ) (nu : ℝ) :
    extendedWavenumber lamMod n sgn nu = (n : ℝ) / lamMod + (sgn : ℝ) * nu := rfl

/-- Multiplication by $2\pi$ converts `extendedWavenumber lamMod n 1 nu` into the Floquet Brillouin
shift $2\pi \tilde{\nu} + n \cdot (2\pi / \lambda_{\mathrm{mod}})$. -/
theorem two_pi_mul_extendedWavenumber_one (lamMod : ℝ) (n : ℤ) (nu : ℝ) :
    2 * Real.pi * extendedWavenumber lamMod n 1 nu =
      2 * Real.pi * nu + (n : ℝ) * (2 * Real.pi / lamMod) := by
  rw [extendedWavenumber_def, Int.cast_one, one_mul]; ring

/-- Multiplication by $2\pi$ converts `extendedWavenumber lamMod n (-1) nu` into the conjugate
Floquet Brillouin shift $-2\pi \tilde{\nu} + n \cdot (2\pi / \lambda_{\mathrm{mod}})$. -/
theorem two_pi_mul_extendedWavenumber_neg_one (lamMod : ℝ) (n : ℤ) (nu : ℝ) :
    2 * Real.pi * extendedWavenumber lamMod n (-1) nu =
      -(2 * Real.pi * nu) + (n : ℝ) * (2 * Real.pi / lamMod) := by
  rw [extendedWavenumber_def, Int.cast_neg, Int.cast_one]; ring

/-- All positive-branch extended wavenumbers `extendedWavenumber lamMod n 1 nu` share the same
Bloch factor when `lamMod ≠ 0`. -/
theorem blochFactor_extendedWavenumber_one {lamMod : ℝ} (hlam : lamMod ≠ 0) (n : ℤ) (nu : ℝ) :
    blochFactor lamMod (extendedWavenumber lamMod n 1 nu) = blochFactor lamMod nu := by
  rw [extendedWavenumber_def, Int.cast_one, one_mul, add_comm]
  exact blochFactor_add_div lamMod hlam nu n

/-- All negative-branch extended wavenumbers `extendedWavenumber lamMod n (-1) nu` carry the
conjugate Bloch factor when `lamMod ≠ 0`. -/
theorem blochFactor_extendedWavenumber_neg_one {lamMod : ℝ} (hlam : lamMod ≠ 0) (n : ℤ)
    (nu : ℝ) :
    blochFactor lamMod (extendedWavenumber lamMod n (-1) nu) = star (blochFactor lamMod nu) := by
  rw [extendedWavenumber_def, Int.cast_neg, Int.cast_one, neg_one_mul, add_comm,
    blochFactor_add_div lamMod hlam (-nu) n, blochFactor_neg]

/-- Real physical Bloch wave mode
$\mathrm{Re}(e^{i 2\pi \tilde{\nu} x} \mathbf{u}_{\mathrm{env}}(x))$ with periodic Bloch
envelope `uEnv`. -/
@[expose]
noncomputable def reBlochMode (nu : ℝ) (uEnv : ℝ → Fin 3 → ℂ) (x : ℝ)
    (j : Fin 3) : ℝ :=
  (Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (x : ℂ)) * uEnv x j).re

/-- Unfolded function-level formula for `reBlochMode`. -/
theorem reBlochMode_def (nu : ℝ) (uEnv : ℝ → Fin 3 → ℂ) :
    reBlochMode nu uEnv = fun (x : ℝ) (j : Fin 3) ↦
      (Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (x : ℂ)) * uEnv x j).re := rfl

/-- Pointwise evaluation formula for `reBlochMode`. -/
@[simp, grind =]
theorem reBlochMode_apply (nu : ℝ) (uEnv : ℝ → Fin 3 → ℂ) (x : ℝ) (j : Fin 3) :
    reBlochMode nu uEnv x j =
      (Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (x : ℂ)) * uEnv x j).re := rfl

/-- Relation between `reBlochMode` and the real part of `ODE.floquetMode` with purely imaginary
exponent `I * (2 * π * nu)`. -/
theorem reBlochMode_eq_re_floquetMode (nu : ℝ) (uEnv : ℝ → Fin 3 → ℂ) (x : ℝ)
    (j : Fin 3) :
    reBlochMode nu uEnv x j =
      (ODE.floquetMode (Complex.I * ((2 * Real.pi * nu : ℝ) : ℂ)) (fun t ↦ uEnv t j) x).re := by
  simp only [reBlochMode_apply, ODE.floquetMode_apply, smul_eq_mul]
  congr 3; push_cast; ring

/-- Integer wavenumber lock-in (`nu * Lstar = k`, in `[0, 0.5]` this is `0`): `reBlochMode` is
`Lstar`-periodic. -/
theorem periodic_reBlochMode_of_mul_eq_int {Lstar nu : ℝ} {k : ℤ}
    (hnu : nu * Lstar = (k : ℝ)) {uEnv : ℝ → Fin 3 → ℂ} (hper : Function.Periodic uEnv Lstar) :
    Function.Periodic (reBlochMode nu uEnv) Lstar := fun x ↦ by
  ext j
  simp only [reBlochMode_apply, hper x]
  have hnuC : (nu : ℂ) * (Lstar : ℂ) = (k : ℂ) := by exact_mod_cast hnu
  have harg : Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * ((x + Lstar : ℝ) : ℂ) =
      Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (x : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    linear_combination Complex.I * 2 * (Real.pi : ℂ) * hnuC
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Half-integer wavenumber lock-in (`nu * Lstar = k + 1 / 2`, in `[0, 0.5]` this is `0.5`):
`reBlochMode` is `Lstar`-antiperiodic and `2 * Lstar`-periodic. -/
theorem antiperiodic_reBlochMode_of_mul_eq_half_add_int {Lstar nu : ℝ} {k : ℤ}
    (hnu : nu * Lstar = (k : ℝ) + 1 / 2) {uEnv : ℝ → Fin 3 → ℂ}
    (hper : Function.Periodic uEnv Lstar) :
    (∀ x : ℝ, reBlochMode nu uEnv (x + Lstar) = -reBlochMode nu uEnv x) ∧
      Function.Periodic (reBlochMode nu uEnv) (2 * Lstar) := by
  have hanti : ∀ x : ℝ, reBlochMode nu uEnv (x + Lstar) = -reBlochMode nu uEnv x :=
    fun x ↦ by
      ext j
      simp only [reBlochMode_apply, Pi.neg_apply, hper x]
      have hnuC : (nu : ℂ) * (Lstar : ℂ) = (k : ℂ) + 1 / 2 := by
        rw [← Complex.ofReal_mul, hnu]; push_cast; norm_num
      have harg : Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * ((x + Lstar : ℝ) : ℂ) =
          Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (x : ℂ) +
            ((Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
        push_cast
        linear_combination Complex.I * 2 * (Real.pi : ℂ) * hnuC
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_neg_one, neg_mul, Complex.neg_re]
  exact ⟨hanti, fun x ↦ by rw [show x + 2 * Lstar = (x + Lstar) + Lstar by ring, hanti, hanti,
    neg_neg]⟩

/-- Rational subharmonic periodicity (`nu * Lstar = p / q` with `0 < q`): `reBlochMode` is
`(q * Lstar)`-periodic. -/
theorem periodic_reBlochMode_of_mul_eq_div_nat {Lstar nu : ℝ} {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hnu : nu * Lstar = (p : ℝ) / (q : ℝ)) {uEnv : ℝ → Fin 3 → ℂ}
    (hper : Function.Periodic uEnv Lstar) :
    Function.Periodic (reBlochMode nu uEnv) ((q : ℝ) * Lstar) := fun x ↦ by
  ext j
  have hper_q : uEnv (x + (q : ℝ) * Lstar) = uEnv x := by
    simpa [nsmul_eq_mul] using hper.nat_mul q x
  simp only [reBlochMode_apply, hper_q]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hnu_mul : nu * ((q : ℝ) * Lstar) = (p : ℝ) := by
    rw [mul_left_comm, hnu, mul_div_cancel₀ _ hqR]
  have hnuC : (nu : ℂ) * ((q : ℂ) * (Lstar : ℂ)) = (p : ℂ) := by exact_mod_cast hnu_mul
  have harg : Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * ((x + (q : ℝ) * Lstar : ℝ) : ℂ) =
      Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (x : ℂ) +
        (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    linear_combination Complex.I * 2 * (Real.pi : ℂ) * hnuC
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Quasi-periodic non-periodicity for irrational `nu * Lstar`: if `0 < Lstar`
(`[Fact (0 < Lstar)]`), `uEnv · j` is continuous and `Lstar`-periodic with at least two distinct
nonzero Fourier harmonics on `AddCircle Lstar`, then `x ↦ reBlochMode nu uEnv x j` has no
positive period. -/
theorem not_isPosPeriodic_reBlochMode_of_irrational {Lstar nu : ℝ} [hL : Fact (0 < Lstar)]
    {uEnv : ℝ → Fin 3 → ℂ} (j : Fin 3) (hu : Continuous (fun x ↦ uEnv x j))
    (hper : Function.Periodic uEnv Lstar) (hirr : Irrational (nu * Lstar))
    (htwo : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧
      fourierCoeff (fun z : AddCircle Lstar ↦ (hper.lift z) j) h₁ ≠ 0 ∧
      fourierCoeff (fun z : AddCircle Lstar ↦ (hper.lift z) j) h₂ ≠ 0) :
    ¬ Function.IsPosPeriodic (fun x ↦ reBlochMode nu uEnv x j) := by
  have hL_pos : 0 < Lstar := hL.out
  have hper_j : Function.Periodic (fun x ↦ uEnv x j) Lstar := fun x ↦ congrFun (hper x) j
  have hlift_eq : (fun z : AddCircle Lstar ↦ hper_j.lift z) =
      fun z : AddCircle Lstar ↦ (hper.lift z) j := by
    ext z
    refine Quotient.inductionOn' z fun x ↦ ?_
    change hper_j.lift (x : AddCircle Lstar) = (hper.lift (x : AddCircle Lstar)) j
    rw [hper_j.lift_coe, hper.lift_coe]
  have hirr_div : Irrational ((2 * Real.pi * nu) / (2 * Real.pi / Lstar)) := by
    have hdiv : (2 * Real.pi * nu) / (2 * Real.pi / Lstar) = nu * Lstar := by
      field_simp [Real.two_pi_pos.ne', hL_pos.ne']
    rwa [hdiv]
  have htwo_j : ∃ h₁ h₂ : ℤ, h₁ ≠ h₂ ∧
      fourierCoeff (fun z : AddCircle Lstar ↦ hper_j.lift z) h₁ ≠ 0 ∧
      fourierCoeff (fun z : AddCircle Lstar ↦ hper_j.lift z) h₂ ≠ 0 := by
    simpa only [hlift_eq] using htwo
  have hnot := ODE.not_isPosPeriodic_re_exp_I_mul_of_irrational (T := Lstar)
    (Ω := 2 * Real.pi / Lstar) (ω := 2 * Real.pi * nu) rfl hu hper_j hirr_div htwo_j
  have heq : (fun (x : ℝ) ↦ reBlochMode nu uEnv x j) =
      fun (ξ : ℝ) ↦ (Complex.exp (Complex.I * ((2 * Real.pi * nu : ℝ) : ℂ) * (ξ : ℂ)) *
        uEnv ξ j).re := by
    ext x
    simp only [reBlochMode_apply]
    congr 3; push_cast; ring
  rwa [heq]

end ExtendedSpectrumAndPeriodicity

/-! ### 4. Repaired Unit-Cell Bloch-Mode Reconstruction -/

section UnitCellReconstruction

/-- Cell-local spatial coordinate $x_{\mathrm{cell}} = x - \lfloor x / L^* \rfloor L^*$. -/
@[expose]
noncomputable def blochCellCoord (Lstar x : ℝ) : ℝ :=
  x - (⌊x / Lstar⌋ : ℝ) * Lstar

/-- Definitional formula for `blochCellCoord`. -/
theorem blochCellCoord_def (Lstar x : ℝ) :
    blochCellCoord Lstar x = x - (⌊x / Lstar⌋ : ℝ) * Lstar := rfl

/-- Nonnegativity of `blochCellCoord Lstar x` for `0 < Lstar`. -/
theorem blochCellCoord_nonneg {Lstar : ℝ} (hL : 0 < Lstar) (x : ℝ) :
    0 ≤ blochCellCoord Lstar x := by
  have hle : (⌊x / Lstar⌋ : ℝ) * Lstar ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / Lstar))
  linarith [blochCellCoord_def Lstar x]

/-- Strict upper bound `blochCellCoord Lstar x < Lstar` for `0 < Lstar`. -/
theorem blochCellCoord_lt {Lstar : ℝ} (hL : 0 < Lstar) (x : ℝ) :
    blochCellCoord Lstar x < Lstar := by
  have hlt : x < ((⌊x / Lstar⌋ : ℝ) + 1) * Lstar :=
    (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / Lstar))
  linarith [blochCellCoord_def Lstar x]

/-- Membership `blochCellCoord Lstar x ∈ Set.Ico 0 Lstar` for `0 < Lstar`. -/
theorem blochCellCoord_mem_Ico {Lstar : ℝ} (hL : 0 < Lstar) (x : ℝ) :
    blochCellCoord Lstar x ∈ Set.Ico 0 Lstar :=
  ⟨blochCellCoord_nonneg hL x, blochCellCoord_lt hL x⟩

/-- Fractional-part representation `blochCellCoord Lstar x = Lstar * Int.fract (x / Lstar)` for
`Lstar ≠ 0`. -/
theorem blochCellCoord_eq_mul_fract {Lstar : ℝ} (hL : Lstar ≠ 0) (x : ℝ) :
    blochCellCoord Lstar x = Lstar * Int.fract (x / Lstar) := by
  rw [blochCellCoord_def, Int.fract, mul_sub, mul_div_cancel₀ _ hL, mul_comm Lstar]

/-- On the base cell `[0, Lstar)`, `blochCellCoord Lstar x = x`. -/
theorem blochCellCoord_eq_self {Lstar x : ℝ} (hx : x ∈ Set.Ico 0 Lstar) :
    blochCellCoord Lstar x = x := by
  have hL : 0 < Lstar := hx.1.trans_lt hx.2
  have hfl : ⌊x / Lstar⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx.1 hL.le, (div_lt_one hL).mpr hx.2⟩
  simp [blochCellCoord_def, hfl]

/-- Translation invariance of `blochCellCoord` by one cell length `Lstar ≠ 0`. -/
theorem blochCellCoord_add_self {Lstar : ℝ} (hL : Lstar ≠ 0) (x : ℝ) :
    blochCellCoord Lstar (x + Lstar) = blochCellCoord Lstar x := by
  have hdiv : (x + Lstar) / Lstar = x / Lstar + 1 := by rw [add_div, div_self hL]
  rw [blochCellCoord_def, blochCellCoord_def, hdiv, Int.floor_add_one]
  push_cast; ring

/-- Full-strip complex Bloch extension of a unit-cell eigenmode `uCell : ℝ → Fin 3 → ℂ` at
unit-cell length `Lstar` and wavenumber `nu`. -/
@[expose]
noncomputable def blochExtend (Lstar nu : ℝ) (uCell : ℝ → Fin 3 → ℂ) (x : ℝ) : Fin 3 → ℂ :=
  Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) * (⌊x / Lstar⌋ : ℂ)) •
    uCell (blochCellCoord Lstar x)

/-- Unfolded function-level formula for `blochExtend`. -/
theorem blochExtend_def (Lstar nu : ℝ) (uCell : ℝ → Fin 3 → ℂ) :
    blochExtend Lstar nu uCell = fun x ↦
      Complex.exp
        (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) * (⌊x / Lstar⌋ : ℂ)) •
        uCell (blochCellCoord Lstar x) := rfl

/-- Pointwise evaluation formula for `blochExtend`. -/
@[simp, grind =]
theorem blochExtend_apply (Lstar nu : ℝ) (uCell : ℝ → Fin 3 → ℂ) (x : ℝ) :
    blochExtend Lstar nu uCell x =
      Complex.exp
        (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) * (⌊x / Lstar⌋ : ℂ)) •
        uCell (blochCellCoord Lstar x) := rfl

/-- Unconditional Bloch periodicity of `blochExtend Lstar nu uCell` for `0 < Lstar`. -/
theorem isBlochPerturbation_blochExtend {Lstar : ℝ} (hL : 0 < Lstar) (nu : ℝ)
    (uCell : ℝ → Fin 3 → ℂ) :
    IsBlochPerturbation Lstar nu (blochExtend Lstar nu uCell) := by
  intro x
  have hdiv : (x + Lstar) / Lstar = x / Lstar + 1 := by rw [add_div, div_self hL.ne']
  rw [blochExtend_apply, blochExtend_apply, hdiv, Int.floor_add_one,
    blochCellCoord_add_self hL.ne' x]
  push_cast
  rw [mul_add, mul_one, add_comm, Complex.exp_add, smul_smul]

/-- On the base unit cell `[0, Lstar)`, `blochExtend` agrees identically with `uCell`. -/
theorem blochExtend_eqOn_Ico (Lstar nu : ℝ) (uCell : ℝ → Fin 3 → ℂ) :
    Set.EqOn (blochExtend Lstar nu uCell) uCell (Set.Ico 0 Lstar) := by
  intro x hx
  have hL : 0 < Lstar := hx.1.trans_lt hx.2
  have hfl : ⌊x / Lstar⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx.1 hL.le, (div_lt_one hL).mpr hx.2⟩
  rw [blochExtend_apply, blochCellCoord_eq_self hx, hfl]
  simp

/-- Repaired real-part Bloch reconstruction formula for the physical displacement from the real and
imaginary unit-cell eigenmodes:
`Re(u(x)_j) = u^Re(x_cell)_j * cos(2π ν̃ L* ⌊x/L*⌋) - u^Im(x_cell)_j * sin(2π ν̃ L* ⌊x/L*⌋)`. -/
theorem blochExtend_re_eq (Lstar nu : ℝ) (uCell : ℝ → Fin 3 → ℂ) (x : ℝ) (j : Fin 3) :
    (blochExtend Lstar nu uCell x j).re =
      (uCell (blochCellCoord Lstar x) j).re *
          Real.cos (2 * Real.pi * nu * Lstar * (⌊x / Lstar⌋ : ℝ)) -
        (uCell (blochCellCoord Lstar x) j).im *
          Real.sin (2 * Real.pi * nu * Lstar * (⌊x / Lstar⌋ : ℝ)) := by
  rw [blochExtend_apply, Pi.smul_apply, smul_eq_mul]
  let θ : ℝ := 2 * Real.pi * nu * Lstar * (⌊x / Lstar⌋ : ℝ)
  have harg : Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) * (⌊x / Lstar⌋ : ℂ) =
      (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

private theorem blochExtend_eqOn_Icc_shift {Lstar nu : ℝ} (hL : 0 < Lstar)
    {uCell : ℝ → Fin 3 → ℂ}
    (hbc : uCell Lstar = Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ)) •
      uCell 0) (k : ℤ) :
    Set.EqOn (blochExtend Lstar nu uCell)
      (fun x ↦ Complex.exp
        (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) * (k : ℂ)) •
        uCell (x - (k : ℝ) * Lstar))
      (Set.Icc ((k : ℝ) * Lstar) (((k + 1 : ℤ) : ℝ) * Lstar)) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
  · have hfl : ⌊x / Lstar⌋ = k := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hL).mpr hx.1, by
      have hk1 : (((k + 1 : ℤ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
      exact (div_lt_iff₀ hL).mpr (by rwa [hk1] at hx_lt)⟩
    rw [blochExtend_apply, blochCellCoord_def, hfl]
  · have hdiv : (((k + 1 : ℤ) : ℝ) * Lstar) / Lstar = ((k + 1 : ℤ) : ℝ) := by
      rw [mul_div_cancel_right₀ _ hL.ne']
    have hcell : blochCellCoord Lstar (((k + 1 : ℤ) : ℝ) * Lstar) = 0 := by
      rw [blochCellCoord_def, hdiv, Int.floor_intCast, sub_self]
    have hsub : ((k + 1 : ℤ) : ℝ) * Lstar - (k : ℝ) * Lstar = Lstar := by
      push_cast; ring
    dsimp only
    rw [blochExtend_apply, hdiv, Int.floor_intCast, hcell, hsub, hbc]
    push_cast
    rw [mul_add, mul_one, Complex.exp_add, smul_smul]

/-- Global continuity of `blochExtend Lstar nu uCell` on `ℝ` whenever `0 < Lstar`, `uCell` is
continuous on `[0, Lstar]`, and `uCell` satisfies the unit-cell Bloch boundary condition
`uCell Lstar = exp (i 2π ν L*) • uCell 0`. -/
theorem continuous_blochExtend {Lstar nu : ℝ} (hL : 0 < Lstar) {uCell : ℝ → Fin 3 → ℂ}
    (hcont : ContinuousOn uCell (Set.Icc 0 Lstar))
    (hbc : uCell Lstar = Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ)) •
      uCell 0) :
    Continuous (blochExtend Lstar nu uCell) := by
  have hcell_cont : ∀ k : ℤ,
      ContinuousOn (blochExtend Lstar nu uCell)
        (Set.Icc ((k : ℝ) * Lstar) (((k + 1 : ℤ) : ℝ) * Lstar)) := fun k ↦ by
    have hmaps : Set.MapsTo (fun x : ℝ ↦ x - (k : ℝ) * Lstar)
        (Set.Icc ((k : ℝ) * Lstar) (((k + 1 : ℤ) : ℝ) * Lstar)) (Set.Icc 0 Lstar) := by
      intro x hx
      have hk1 : (((k + 1 : ℤ) : ℝ) * Lstar) = (k : ℝ) * Lstar + Lstar := by push_cast; ring
      exact ⟨sub_nonneg.mpr hx.1, by linarith [hx.2, hk1]⟩
    exact ((continuousOn_const (c := Complex.exp
        (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) * (k : ℂ)))).smul
      (hcont.comp (continuousOn_id.sub continuousOn_const) hmaps)).congr fun x hx ↦ by
        change blochExtend Lstar nu uCell x = Complex.exp
            (Complex.I * 2 * (Real.pi : ℂ) * (nu : ℂ) * (Lstar : ℂ) * (k : ℂ)) •
          uCell (x - (k : ℝ) * Lstar)
        exact blochExtend_eqOn_Icc_shift hL hbc k hx
  rw [continuous_iff_continuousAt]
  intro x₀
  let k : ℤ := ⌊x₀ / Lstar⌋
  have hle : (k : ℝ) * Lstar ≤ x₀ := (le_div_iff₀ hL).mp (Int.floor_le (x₀ / Lstar))
  have hlt : x₀ < (((k + 1 : ℤ) : ℝ) * Lstar) := by
    have hk1 : (((k + 1 : ℤ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk1]; exact (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x₀ / Lstar))
  rcases lt_or_eq_of_le hle with hk_lt | hk_eq
  · exact (hcell_cont k).continuousAt (Icc_mem_nhds hk_lt hlt)
  · have hunion : ContinuousOn (blochExtend Lstar nu uCell)
        (Set.Icc (((k - 1 : ℤ) : ℝ) * Lstar) ((k : ℝ) * Lstar) ∪
          Set.Icc ((k : ℝ) * Lstar) (((k + 1 : ℤ) : ℝ) * Lstar)) := by
      have hleft := hcell_cont (k - 1)
      rw [show ((k - 1 + 1 : ℤ) : ℝ) = (k : ℝ) by congr 1; ring] at hleft
      exact hleft.union_of_isClosed (hcell_cont k) isClosed_Icc isClosed_Icc
    have hsub : Set.Icc (((k - 1 : ℤ) : ℝ) * Lstar) (((k + 1 : ℤ) : ℝ) * Lstar) ⊆
        Set.Icc (((k - 1 : ℤ) : ℝ) * Lstar) ((k : ℝ) * Lstar) ∪
          Set.Icc ((k : ℝ) * Lstar) (((k + 1 : ℤ) : ℝ) * Lstar) := by
      intro x hx
      rcases le_total x ((k : ℝ) * Lstar) with hxl | hxr
      · exact Or.inl ⟨hx.1, hxl⟩
      · exact Or.inr ⟨hxr, hx.2⟩
    have hkm1 : ((k - 1 : ℤ) : ℝ) * Lstar < x₀ := by
      have hk_sub : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
      rw [← hk_eq, hk_sub]; linarith
    exact (hunion.mono hsub).continuousAt (Icc_mem_nhds hkm1 hlt)

/-- Printed unit-cell reconstruction formula from Appendix D.2 of `mainPRL.tex`:
`u^Re(x / L*) * sin(2π L* ⌊x / L*⌋) + u^Im(x / L*) * cos(2π L* ⌊x / L*⌋)`. -/
@[expose]
noncomputable def paperBlochReconstruction (Lstar : ℝ) (uCell : ℝ → Fin 3 → ℂ) (x : ℝ)
    (j : Fin 3) : ℝ :=
  (uCell (x / Lstar) j).re * Real.sin (2 * Real.pi * Lstar * (⌊x / Lstar⌋ : ℝ)) +
    (uCell (x / Lstar) j).im * Real.cos (2 * Real.pi * Lstar * (⌊x / Lstar⌋ : ℝ))

/-- Unfolded formula for `paperBlochReconstruction`. -/
theorem paperBlochReconstruction_def (Lstar : ℝ) (uCell : ℝ → Fin 3 → ℂ) (x : ℝ) (j : Fin 3) :
    paperBlochReconstruction Lstar uCell x j =
      (uCell (x / Lstar) j).re * Real.sin (2 * Real.pi * Lstar * (⌊x / Lstar⌋ : ℝ)) +
        (uCell (x / Lstar) j).im * Real.cos (2 * Real.pi * Lstar * (⌊x / Lstar⌋ : ℝ)) := rfl

/-- Discrepancy and non-Bloch-periodicity witness for the printed sine-cosine reconstruction
formula `paperBlochReconstruction`:
1. On a constant real unit mode `(uRe, uIm) = (1, 0)` at `Lstar = 1.5`, `nu = 0`, `x = 1.5`, the
   true Bloch-extended mode `blochExtend` equals `1`, whereas the printed formula evaluates to `0`.
2. On a constant imaginary unit mode `(uRe, uIm) = (0, 1)` at `Lstar = 1.5`, `nu = 0` (which
   satisfies the `nu = 0` Bloch boundary gluing condition), `paperBlochReconstruction` evaluates to
   `1` at `x = 0` and `-1` at `x = 1.5`, so it fails both `1.5`-periodicity and
   `IsBlochPerturbation 1.5 0`.
3. On `(uRe, uIm) = (1, 0)` at `Lstar = 1.25`, `nu = 0`, `paperBlochReconstruction` evaluates to
   `0` at `x = 0` and `1` at `x = 1.25`, so it fails both `1.25`-periodicity and
   `IsBlochPerturbation 1.25 0`. -/
theorem paperReconstruction_not_blochPeriodic_example :
    let uCell : ℝ → Fin 3 → ℂ := fun _ _ ↦ 1
    let uCellIm : ℝ → Fin 3 → ℂ := fun _ _ ↦ Complex.I
    (blochExtend 1.5 0 uCell 1.5 0).re = 1 ∧
      (1 : ℝ) * Real.sin (2 * Real.pi * 1.5 * (⌊(1.5 : ℝ) / 1.5⌋ : ℝ)) +
        (0 : ℝ) * Real.cos (2 * Real.pi * 1.5 * (⌊(1.5 : ℝ) / 1.5⌋ : ℝ)) = 0 ∧
      paperBlochReconstruction 1.5 uCell 1.5 0 = 0 ∧
      uCellIm 1.5 = blochFactor 1.5 0 • uCellIm 0 ∧
      paperBlochReconstruction 1.5 uCellIm 0 0 = 1 ∧
      paperBlochReconstruction 1.5 uCellIm (0 + 1.5) 0 = -1 ∧
      ¬ Function.Periodic (paperBlochReconstruction 1.5 uCellIm) 1.5 ∧
      ¬ IsBlochPerturbation 1.5 0 (fun x j ↦ (paperBlochReconstruction 1.5 uCellIm x j : ℂ)) ∧
      uCell 1.25 = blochFactor 1.25 0 • uCell 0 ∧
      paperBlochReconstruction 1.25 uCell 0 0 = 0 ∧
      paperBlochReconstruction 1.25 uCell (0 + 1.25) 0 = 1 ∧
      ¬ Function.Periodic (paperBlochReconstruction 1.25 uCell) 1.25 ∧
      ¬ IsBlochPerturbation 1.25 0 (fun x j ↦ (paperBlochReconstruction 1.25 uCell x j : ℂ)) := by
  intro uCell uCellIm
  have hfl15 : ⌊(1.5 : ℝ) / 1.5⌋ = 1 := by norm_num
  have hfl125 : ⌊(1.25 : ℝ) / 1.25⌋ = 1 := by norm_num
  have hsin3pi : Real.sin (2 * Real.pi * 1.5 * (⌊(1.5 : ℝ) / 1.5⌋ : ℝ)) = 0 := by
    rw [hfl15, Int.cast_one, mul_one, show 2 * Real.pi * (1.5 : ℝ) = 3 * Real.pi by ring]
    simp [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring]
  have hcos3pi : Real.cos (2 * Real.pi * 1.5 * (⌊(1.5 : ℝ) / 1.5⌋ : ℝ)) = -1 := by
    rw [hfl15, Int.cast_one, mul_one, show 2 * Real.pi * (1.5 : ℝ) = 3 * Real.pi by ring]
    simp [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring]
  have hsin25pi : Real.sin (2 * Real.pi * 1.25 * (⌊(1.25 : ℝ) / 1.25⌋ : ℝ)) = 1 := by
    rw [hfl125, Int.cast_one, mul_one,
      show 2 * Real.pi * (1.25 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring]
    simp
  have him0 : paperBlochReconstruction 1.5 uCellIm 0 0 = 1 := by
    simp [paperBlochReconstruction_def, uCellIm]
  have him15 : paperBlochReconstruction 1.5 uCellIm (0 + 1.5) 0 = -1 := by
    simpa [paperBlochReconstruction_def, uCellIm] using hcos3pi
  have hre0 : paperBlochReconstruction 1.25 uCell 0 0 = 0 := by
    simp [paperBlochReconstruction_def, uCell]
  have hre125 : paperBlochReconstruction 1.25 uCell (0 + 1.25) 0 = 1 := by
    simpa [paperBlochReconstruction_def, uCell] using hsin25pi
  refine ⟨by simp [uCell], ?_, ?_, by simp [uCellIm], him0, him15, ?_, ?_,
    by simp [uCell], hre0, hre125, ?_, ?_⟩
  · rw [hsin3pi]; ring
  · rw [paperBlochReconstruction_def]; simp only [uCell, Complex.one_re,
      Complex.one_im, one_mul, zero_mul, add_zero, hsin3pi]
  · intro hper
    have h0 := congrFun (hper 0) 0
    rw [him15, him0] at h0
    norm_num at h0
  · intro hbloch
    have h0 := congrFun (hbloch 0) 0
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul] at h0
    have h1 := congrArg Complex.re h0
    simp only [Complex.ofReal_re] at h1
    linarith [him15, him0]
  · intro hper
    have h0 := congrFun (hper 0) 0
    rw [hre125, hre0] at h0
    norm_num at h0
  · intro hbloch
    have h0 := congrFun (hbloch 0) 0
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul] at h0
    have h1 := congrArg Complex.re h0
    simp only [Complex.ofReal_re] at h1
    linarith [hre125, hre0]

end UnitCellReconstruction

/-! ### 5. DFT Conjugate Symmetry and Experimental / FE Strip Instantiations -/

section DFTAndPhysicalStrips

/-- Exact conjugate symmetry of the $2^{14}$-point discrete Fourier transform (`n_fft = 16384`) for
real-valued top-edge displacement data `z : ZMod (2 ^ 14) → ℝ`. -/
theorem stripDFTConjugateSymmetry (z : ZMod (2 ^ 14) → ℝ) (k : ZMod (2 ^ 14)) :
    𝓕 (fun n ↦ (z n : ℂ)) (-k) = star (𝓕 (fun n ↦ (z n : ℂ)) k) :=
  ZMod.dft_real_neg z k

/-- Magnitude symmetry of the $2^{14}$-point discrete Fourier transform for real-valued displacement
data. -/
theorem stripDFTConjugateSymmetry_norm (z : ZMod (2 ^ 14) → ℝ) (k : ZMod (2 ^ 14)) :
    ‖𝓕 (fun n ↦ (z n : ℂ)) (-k)‖ = ‖𝓕 (fun n ↦ (z n : ℂ)) k‖ := by
  rw [stripDFTConjugateSymmetry, norm_star]

/-- Experimental modulated strip configuration (`H0 = 5`, `H1 = 2.5`, `t = 0.5`, `L = 200` mm)
parameterized by modulation wavelength `lamMod`. -/
@[expose]
noncomputable def experimentalStrip (lamMod : ℝ) : ModulatedStrip where
  H0 := 5
  H1 := 2.5
  lamMod := lamMod
  t := 0.5
  L := 200

/-- Finite-element Bloch-wave modulated strip configuration (`H0 = 5`, `H1 = 1.25`, `lamMod = 11.4`,
`t = 0.5`, `L = 1200` mm). -/
@[expose]
noncomputable def feBlochStrip : ModulatedStrip where
  H0 := 5
  H1 := 1.25
  lamMod := 11.4
  t := 0.5
  L := 1200

/-- Every experimental strip has modulation amplitude ratio `H1 / H0 = 0.5`. -/
theorem experimentalStrip_modRatio (lamMod : ℝ) :
    (experimentalStrip lamMod).H1 / (experimentalStrip lamMod).H0 = 0.5 := by
  norm_num [experimentalStrip]

/-- The finite-element Bloch-wave strip has modulation amplitude ratio `H1 / H0 = 0.25`. -/
theorem feBlochStrip_modRatio : feBlochStrip.H1 / feBlochStrip.H0 = 0.25 := by
  norm_num [feBlochStrip]

/-- At `lamMod = 5` mm, the normalized wavelength ratio for `experimentalStrip 5` equals
`1 / 3.256 ∈ (0.307, 0.308)`. -/
theorem lamModRatio_experimentalStrip_5 :
    lamModRatio (experimentalStrip 5) = 1 / 3.256 ∧
      lamModRatio (experimentalStrip 5) ∈ Set.Ioo 0.307 0.308 :=
  lamModRatio_eq_five_five rfl rfl

/-- At `lamMod = 50` mm, the normalized wavelength ratio for `experimentalStrip 50` equals
`10 / 3.256 ∈ (3.07, 3.08)`. -/
theorem lamModRatio_experimentalStrip_50 :
    lamModRatio (experimentalStrip 50) = 10 / 3.256 ∧
      lamModRatio (experimentalStrip 50) ∈ Set.Ioo 3.07 3.08 :=
  lamModRatio_eq_five_fifty rfl rfl

/-- The normalized wavelength ratio for the quasi-periodic experimental sample (`lamMod = 8.2` mm)
lies in `(0.503, 0.504)`. -/
theorem lamModRatio_experimentalStrip_8p2 :
    lamModRatio (experimentalStrip 8.2) ∈ Set.Ioo 0.503 0.504 := by
  rw [lamModRatio_def, lamRec_def]
  simp only [experimentalStrip]
  exact ⟨by norm_num, by norm_num⟩

/-- The normalized wavelength ratio for the locked-in periodic experimental sample
(`lamMod = 12.2` mm) lies in `(0.749, 0.75)`. -/
theorem lamModRatio_experimentalStrip_12p2 :
    lamModRatio (experimentalStrip 12.2) ∈ Set.Ioo 0.749 0.75 := by
  rw [lamModRatio_def, lamRec_def]
  simp only [experimentalStrip]
  exact ⟨by norm_num, by norm_num⟩

/-- The normalized wavelength ratio for `feBlochStrip` (`lamMod = 11.4` mm) lies in
`(0.7, 0.701)`. -/
theorem lamModRatio_feBlochStrip : lamModRatio feBlochStrip ∈ Set.Ioo 0.7 0.701 := by
  rw [lamModRatio_def, lamRec_def]
  simp only [feBlochStrip]
  exact ⟨by norm_num, by norm_num⟩

/-- The post-buckling imperfection scale factor `0.05 * t` equals `0.025` mm for
`experimentalStrip lamMod`. -/
theorem postbucklingScaleFactor_experimentalStrip (lamMod : ℝ) :
    postbucklingScaleFactor (experimentalStrip lamMod) = 0.025 := by
  norm_num [postbucklingScaleFactor, experimentalStrip]

/-- The post-buckling imperfection scale factor `0.05 * t` equals `0.025` mm for `feBlochStrip`. -/
theorem postbucklingScaleFactor_feBlochStrip :
    postbucklingScaleFactor feBlochStrip = 0.025 := by
  norm_num [postbucklingScaleFactor, feBlochStrip]

/-- Non-vacuity witness for `IsBlochPerturbation` and `continuous_blochExtend` on the locked-in
experimental strip (`lamMod = 12.2`, `nu = 0`): a non-constant out-of-plane cosine mode is
globally continuous, `12.2`-periodic, and satisfies `IsBlochPerturbation 12.2 0`. -/
theorem exists_continuous_blochExtend_experimental_locked :
    let s := experimentalStrip 12.2
    let uCell : ℝ → Fin 3 → ℂ := fun x j ↦
      if j = 2 then (Real.cos (2 * Real.pi / s.lamMod * x) : ℂ) else 0
    Continuous (blochExtend s.lamMod 0 uCell) ∧
      IsBlochPerturbation s.lamMod 0 (blochExtend s.lamMod 0 uCell) ∧
      (blochExtend s.lamMod 0 uCell 0 2).re = 1 := by
  intro s uCell
  have hlam : 0 < s.lamMod := by norm_num [s, experimentalStrip]
  have hcont_cell : Continuous uCell := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j = 2
    · subst hj; simp only [uCell, ↓reduceIte]; fun_prop
    · simp only [uCell, hj, ↓reduceIte]; exact continuous_const
  have hbc : uCell s.lamMod =
      Complex.exp (Complex.I * 2 * (Real.pi : ℂ) * (0 : ℂ) * (s.lamMod : ℂ)) • uCell 0 := by
    ext j
    by_cases hj : j = 2
    · subst hj
      have harg : 2 * Real.pi / s.lamMod * s.lamMod = 2 * Real.pi := div_mul_cancel₀ _ hlam.ne'
      simp only [uCell, ↓reduceIte]
      rw [harg, Real.cos_two_pi]
      simp
    · simp [uCell, hj]
  refine ⟨continuous_blochExtend hlam hcont_cell.continuousOn hbc,
    isBlochPerturbation_blochExtend hlam 0 uCell, ?_⟩
  have h0mem : (0 : ℝ) ∈ Set.Ico 0 s.lamMod := ⟨le_rfl, hlam⟩
  rw [blochExtend_eqOn_Ico s.lamMod 0 uCell h0mem]
  simp [uCell]

end DFTAndPhysicalStrips

end Papers.arxiv_2509_01805
