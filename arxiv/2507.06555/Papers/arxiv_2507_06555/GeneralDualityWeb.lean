module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_06555.DualityWeb
public import Papers.arxiv_2507_06555.GaugeTheory
public import Papers.arxiv_2507_06555.HubbardStratonovich
public import Papers.arxiv_2507_06555.KramersWannierDuality
public import Papers.arxiv_2507_06555.LatticeComplex

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# General Finite Abelian Four-Corner Kramers–Wannier / Hubbard–Stratonovich Duality Web

Extends the $G = \mathbb{Z}_2$ duality web (`kw_hs_duality_web_z2`) of Figure 1 and Section 5.2
(`arXiv_ver1.tex`, Figure 1 lines 165–190 and Appendix D lines 2639–2654) to arbitrary finite
abelian groups `[AddCommGroup G] [Fintype G]` and arbitrary even interaction densities `F : G → ℝ`
whose Boltzmann Fourier coefficients are positive: `(boltzmannFourier β F χ).re > 0` for all
`χ : AddChar G ℂ`.

## Main declarations

- `realGroupFourier`, `realGroupFourier_cos_expansion`: finite abelian cosine/real-part Fourier
  expansion for arbitrary even real functions on `G` and `AddChar G ℂ`.
- `posDef_shiftAdd_signed_surfaceMatrix`, `posDef_shiftAdd_signed_gaugedSurfaceMatrix`: signed
  positive definiteness of `k₀ I ± H_sym` and `k₀ I ± H_{M,sym}` for `k₀ > |OPlaq|`.
- `multiHsPartitionFun`, `gaugedMultiHsPartitionFun`: multi-mode Landau dual partition functions on
  primal and gauged dual lattices.
- `kw_hs_duality_web`: exact four-corner commuting KW/HS duality square for general finite abelian
  gauge groups `G`, with `kw_hs_duality_web_zmod3_nonvacuous` providing a non-`ZMod 2` witness
  at `G = ZMod 3`.
- `transversePlaquettePair_nonlinear_firstOrder_tendsto` and
  `transversePlaquettePair_nonlinear_secondOrder_tendsto`: scaling limits ($a \to 0$) for the
  opposite-side transverse-neighbor plaquette pair on arbitrary $C^2$ nonlinear observables.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_06555

open Finset MeasureTheory TauCeti TauCeti.Probability
open scoped ComplexOrder Matrix

private abbrev Cell := HypercubicCell
private abbrev OPlaq := OrientedPlaquette
private abbrev SAS := SelfAvoidingSurface

section RealGroupFourier

/-- Finite abelian Fourier transform `|K|⁻¹ ∑ x, star (ψ x) * h x` of a real function `h : K → ℝ`.
-/
def realGroupFourier {K : Type*} [AddCommGroup K] [Fintype K] (h : K → ℝ)
    (ψ : AddChar K ℂ) : ℂ :=
  (Fintype.card K : ℂ)⁻¹ * ∑ x : K, star (ψ x) * (h x : ℂ)

lemma realGroupFourier_def {K : Type*} [AddCommGroup K] [Fintype K] (h : K → ℝ)
    (ψ : AddChar K ℂ) :
    realGroupFourier h ψ = (Fintype.card K : ℂ)⁻¹ * ∑ x : K, star (ψ x) * (h x : ℂ) := by
  rfl

lemma realGroupFourier_im_eq_zero {K : Type*} [AddCommGroup K] [Fintype K] {h : K → ℝ}
    (hh : ∀ x, h (-x) = h x) (ψ : AddChar K ℂ) : (realGroupFourier h ψ).im = 0 := by
  have hneg : realGroupFourier h (-ψ) = realGroupFourier h ψ := by
    simp only [realGroupFourier_def, Complex.star_def, ← AddChar.map_neg_eq_conj,
      AddChar.neg_apply, neg_neg]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg K) _ _ fun x ↦ by simp [hh x]
  have hconj : star (realGroupFourier h ψ) = realGroupFourier h ψ := by
    have h1 : star (realGroupFourier h ψ) = realGroupFourier h (-ψ) := by
      simp only [realGroupFourier_def, star_mul', Complex.star_def, star_inv₀, map_natCast,
        star_sum, Complex.conj_ofReal, starRingEnd_self_apply]
      congr 1
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← AddChar.map_neg_eq_conj, AddChar.neg_apply, neg_neg]
    exact h1.trans hneg
  exact Complex.conj_eq_iff_im.mp hconj

theorem realGroupFourier_inversion {K : Type*} [AddCommGroup K] [Fintype K] (h : K → ℝ) (x : K) :
    ∑ ψ : AddChar K ℂ, realGroupFourier h ψ * ψ x = (h x : ℂ) := by
  classical
  simp only [realGroupFourier_def, Complex.star_def, ← AddChar.map_neg_eq_conj, mul_sum,
    sum_mul]
  rw [sum_comm]
  have h1 (y : K) (ψ : AddChar K ℂ) :
      (Fintype.card K : ℂ)⁻¹ * (ψ (-y) * (h y : ℂ)) * ψ x =
        ((Fintype.card K : ℂ)⁻¹ * (h y : ℂ)) * ψ (x - y) := by
    rw [sub_eq_add_neg, ψ.map_add_eq_mul]; ring
  simp_rw [h1, ← mul_sum, AddChar.sum_apply_eq_ite]
  rw [sum_eq_single x (fun y _ hne ↦ by simp [sub_ne_zero.mpr hne.symm])
    (absurd (mem_univ x) ·)]
  simp only [sub_self, ↓reduceIte]
  rw [mul_right_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Exact real-part cosine expansion of any even function `h : K → ℝ` over nontrivial characters
`ψ ∈ univ.erase 0`: `h x = h 0 - ∑ ψ ≠ 0, (realGroupFourier h ψ).re * (1 - (ψ x).re)`. -/
theorem realGroupFourier_cos_expansion {K : Type*} [AddCommGroup K] [Fintype K] {h : K → ℝ}
    (hh : ∀ x, h (-x) = h x) (x : K) :
    h x = h 0 - ∑ ψ ∈ univ.erase (0 : AddChar K ℂ),
      (realGroupFourier h ψ).re * (1 - (ψ x).re) := by
  classical
  have hre (y : K) : h y = ∑ ψ : AddChar K ℂ, (realGroupFourier h ψ).re * (ψ y).re := by
    have hz := congrArg Complex.re (realGroupFourier_inversion h y)
    rw [Complex.ofReal_re, Complex.re_sum] at hz
    refine hz.symm.trans (sum_congr rfl fun ψ _ ↦ ?_)
    rw [Complex.mul_re, realGroupFourier_im_eq_zero hh ψ, zero_mul, sub_zero]
  have h0 : h 0 = ∑ ψ : AddChar K ℂ, (realGroupFourier h ψ).re := by
    simpa [AddChar.map_zero_eq_one] using hre 0
  have hsub : h 0 - h x =
      ∑ ψ : AddChar K ℂ, (realGroupFourier h ψ).re * (1 - (ψ x).re) := by
    rw [h0, hre x, ← sum_sub_distrib]
    exact sum_congr rfl fun ψ _ ↦ by ring
  have herase : ∑ ψ ∈ univ.erase (0 : AddChar K ℂ),
        (realGroupFourier h ψ).re * (1 - (ψ x).re) =
      ∑ ψ : AddChar K ℂ, (realGroupFourier h ψ).re * (1 - (ψ x).re) := by
    have hadd := Finset.add_sum_erase univ
      (fun ψ : AddChar K ℂ ↦ (realGroupFourier h ψ).re * (1 - (ψ x).re))
      (mem_univ (0 : AddChar K ℂ))
    have hz0 : (realGroupFourier h 0).re * (1 - ((0 : AddChar K ℂ) x).re) = 0 := by simp
    linarith
  linarith

end RealGroupFourier

section MultiModeHubbardStratonovich

private lemma sum_sum_ite_le_card_gen {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (huniq : ∀ b, ∀ a₁ a₂, R a₁ b → R a₂ b → a₁ = a₂) :
    ∑ a : α, ∑ b : β, (if R a b then (1 : ℝ) else 0) ≤ (Fintype.card β : ℝ) := by
  rw [sum_comm]
  calc ∑ b : β, ∑ a : α, (if R a b then (1 : ℝ) else 0)
      ≤ ∑ _ : β, (1 : ℝ) := by
        refine sum_le_sum fun b _ ↦ ?_
        have hle : (univ.filter fun a : α ↦ R a b).card ≤ 1 :=
          Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦
            huniq b a₁ a₂ (mem_filter.mp ha₁).2 (mem_filter.mp ha₂).2
        have heq : ∑ a : α, (if R a b then (1 : ℝ) else 0) =
            ((univ.filter fun a : α ↦ R a b).card : ℝ) := by simp [Finset.sum_boole]
        rw [heq]
        exact_mod_cast hle
    _ = (Fintype.card β : ℝ) := by simp

private lemma isHermitian_real_smul {ι : Type*} {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (s : ℝ) : ((s : ℂ) • H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact congrFun (congrFun hH.eq i) j

/-- Signed positive definiteness `(k₀ : ℂ) • 1 + (s : ℂ) • surfaceSymMatrix D L p` for `s = ±1`
and `k₀ > Fintype.card (OrientedPlaquette D L p)`. -/
theorem posDef_shiftAdd_signed_surfaceMatrix (D L p : ℕ) [NeZero L] {s : ℝ}
    (hs : s = 1 ∨ s = -1) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀) :
    ((k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
      (s : ℂ) • surfaceSymMatrix D L p).PosDef := by
  classical
  refine posDef_shiftAdd_of_isHermitian (isHermitian_real_smul (isHermitian_surfaceSymMatrix D L p)
    s) fun C ↦ ?_
  have hs_norm : ‖(s : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> norm_num
  have hc (C₀ : SAS D L p) : ‖((2 * (D - p) * chainWeight C₀.1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
    by_cases h0 : 2 * (D - p) * chainWeight C₀.1 = 0
    · simp [h0]
    · rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by norm_cast; exact Nat.pos_of_ne_zero h0)
  let R1 (C' : SAS D L p) (P : OPlaq D L p) := SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain
  let R2 (C' : SAS D L p) (P : OPlaq D L p) := SharesLink C'.1 P ∧ C.1 = C'.1 + P.toChain
  have hrow : ∑ C', ‖surfaceOperatorMatrix D L p C C'‖ ≤ Fintype.card (OPlaq D L p) :=
    (sum_le_sum fun C' _ ↦ by
      rw [surfaceOperatorMatrix_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hc C) (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun P _ ↦ ?_)
      dsimp only [R1]; split_ifs <;> simp).trans
      (sum_sum_ite_le_card_gen R1 fun P C₁ C₂ h1 h2 ↦ Subtype.ext (h1.2.trans h2.2.symm))
  have hcol : ∑ C', ‖(surfaceOperatorMatrix D L p)ᴴ C C'‖ ≤ Fintype.card (OPlaq D L p) :=
    (sum_le_sum fun C' _ ↦ by
      rw [Matrix.conjTranspose_apply, norm_star, surfaceOperatorMatrix_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hc C') (norm_nonneg _)).trans ?_
      rw [one_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun P _ ↦ ?_)
      dsimp only [R2]; split_ifs <;> simp).trans
      (sum_sum_ite_le_card_gen R2 fun P C₁ C₂ h1 h2 ↦
        Subtype.ext (add_right_cancel (h1.2.symm.trans h2.2)))
  calc ∑ C', ‖((s : ℂ) • surfaceSymMatrix D L p) C C'‖
      = ∑ C', ‖surfaceSymMatrix D L p C C'‖ := sum_congr rfl fun C' _ ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hs_norm, one_mul]
    _ ≤ (1 / 2 : ℝ) * (∑ C', ‖surfaceOperatorMatrix D L p C C'‖ +
          ∑ C', ‖(surfaceOperatorMatrix D L p)ᴴ C C'‖) := by
        rw [← sum_add_distrib, Finset.mul_sum]; refine sum_le_sum fun C' _ ↦ ?_
        rw [surfaceSymMatrix_def, Matrix.smul_apply, Matrix.add_apply, norm_smul,
          show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ < k₀ := by linarith

/-- Signed positive definiteness `(k₀ : ℂ) • 1 + (s : ℂ) • gaugedSurfaceSymMatrix D L q M` for
`s = ±1` and `k₀ > Fintype.card (OrientedPlaquette D L q)`. -/
theorem posDef_shiftAdd_signed_gaugedSurfaceMatrix (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) {s : ℝ} (hs : s = 1 ∨ s = -1) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L q) : ℝ) < k₀) :
    ((k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L q) (SelfAvoidingSurface D L q) ℂ) +
      (s : ℂ) • gaugedSurfaceSymMatrix D L q M).PosDef := by
  classical
  refine posDef_shiftAdd_of_isHermitian
    (isHermitian_real_smul (isHermitian_gaugedSurfaceSymMatrix D L q M) s) fun C ↦ ?_
  have hs_norm : ‖(s : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> norm_num
  have hc (C₀ : SAS D L q) : ‖((2 * (D - q) * chainWeight C₀.1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
    by_cases h0 : 2 * (D - q) * chainWeight C₀.1 = 0
    · simp [h0]
    · rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by norm_cast; exact Nat.pos_of_ne_zero h0)
  let R1 (C' : SAS D L q) (P : OPlaq D L q) := SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain
  let R2 (C' : SAS D L q) (P : OPlaq D L q) := SharesLink C'.1 P ∧ C.1 = C'.1 + P.toChain
  have hrow : ∑ C', ‖gaugedSurfaceOperatorMatrix D L q M C C'‖ ≤ Fintype.card (OPlaq D L q) :=
    (sum_le_sum fun C' _ ↦ by
      rw [gaugedSurfaceOperatorMatrix_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hc C) (norm_nonneg _)).trans ?_
      rw [one_mul]; refine (norm_sum_le _ _).trans (sum_le_sum fun P _ ↦ ?_)
      dsimp only [R1]; split_ifs <;> simp [Circle.norm_coe]).trans
      (sum_sum_ite_le_card_gen R1 fun P C₁ C₂ h1 h2 ↦ Subtype.ext (h1.2.trans h2.2.symm))
  have hcol : ∑ C', ‖(gaugedSurfaceOperatorMatrix D L q M)ᴴ C C'‖ ≤ Fintype.card (OPlaq D L q) :=
    (sum_le_sum fun C' _ ↦ by
      rw [Matrix.conjTranspose_apply, norm_star, gaugedSurfaceOperatorMatrix_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hc C') (norm_nonneg _)).trans ?_
      rw [one_mul]; refine (norm_sum_le _ _).trans (sum_le_sum fun P _ ↦ ?_)
      dsimp only [R2]; split_ifs <;> simp [Circle.norm_coe]).trans
      (sum_sum_ite_le_card_gen R2 fun P C₁ C₂ h1 h2 ↦
        Subtype.ext (add_right_cancel (h1.2.symm.trans h2.2)))
  calc ∑ C', ‖((s : ℂ) • gaugedSurfaceSymMatrix D L q M) C C'‖
      = ∑ C', ‖gaugedSurfaceSymMatrix D L q M C C'‖ := sum_congr rfl fun C' _ ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hs_norm, one_mul]
    _ ≤ (1 / 2 : ℝ) * (∑ C', ‖gaugedSurfaceOperatorMatrix D L q M C C'‖ +
          ∑ C', ‖(gaugedSurfaceOperatorMatrix D L q M)ᴴ C C'‖) := by
        rw [← sum_add_distrib, Finset.mul_sum]; refine sum_le_sum fun C' _ ↦ ?_
        rw [gaugedSurfaceSymMatrix_def, Matrix.smul_apply, Matrix.add_apply, norm_smul,
          show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ < k₀ := by linarith

/-- Multi-mode Hubbard–Stratonovich potential over a finite family of circle characters
`χ : ι → AddChar K Circle`. -/
def multiHsDualPotential (D L q : ℕ) [NeZero L] (K : Type*) [AddCommGroup K] [Fintype K]
    {ι : Type*} [Fintype ι] (χ : ι → AddChar K Circle)
    (w : SelfAvoidingSurface D L q → ℂ) (Φ : ι → SelfAvoidingSurface D L q → ℂ) : ℝ :=
  -Real.log ((Fintype.card K : ℝ)⁻¹ ^ Fintype.card (HypercubicCell D L q) *
    ∑ θ : HypercubicCell D L q → K, Real.exp (-2 * ∑ i : ι,
      (star (fun C : SelfAvoidingSurface D L q ↦
        star (w C) * ((wilsonSurface (fun c ↦ χ i (θ c)) C.1 : Circle) : ℂ)) ⬝ᵥ Φ i).re))

private theorem multiMode_hs_identity {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (K : Type*) [AddCommGroup K] [Fintype K]
    (n_cells : ℕ) {A : ι → Matrix α α ℂ} (hA : ∀ i, (A i).PosDef)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (v : ι → (Fin n_cells → K) → α → ℂ) :
    (Fintype.card K : ℝ)⁻¹ ^ n_cells *
        ∑ θ : Fin n_cells → K, ∏ i : ι, Real.exp ((c i / 2) * (star (v i θ) ⬝ᵥ A i *ᵥ v i θ).re) =
      (∏ i : ι, ((Real.pi * c i / 2) ^ Fintype.card α * (A i).det.re)⁻¹) *
        ∫ Φ : ι → α → ℂ, Real.exp (-∑ i : ι, (2 / c i) * (star (Φ i) ⬝ᵥ (A i)⁻¹ *ᵥ Φ i).re +
          Real.log ((Fintype.card K : ℝ)⁻¹ ^ n_cells *
            ∑ θ : Fin n_cells → K, Real.exp (-2 * ∑ i : ι, (star (v i θ) ⬝ᵥ Φ i).re))) := by
  classical
  let p i : ℝ := ((Real.pi * c i / 2) ^ Fintype.card α * (A i).det.re)⁻¹
  let g i (θ : Fin n_cells → K) (φ : α → ℂ) : ℝ :=
    Real.exp (-(2 / c i) * (star φ ⬝ᵥ (A i)⁻¹ *ᵥ φ).re - 2 * (star (v i θ) ⬝ᵥ φ).re)
  have hint (θ : Fin n_cells → K) :
      Integrable (fun Φ : ι → α → ℂ ↦ ∏ i : ι, g i θ (Φ i)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun i ↦ integrable_complexGaussian_hs (hA i) (hc i)
      (v i θ)
  have hprod (θ : Fin n_cells → K) :
      (∏ i : ι, Real.exp ((c i / 2) * (star (v i θ) ⬝ᵥ A i *ᵥ v i θ).re)) =
        (∏ i : ι, p i) * ∫ Φ : ι → α → ℂ, ∏ i : ι, g i θ (Φ i) := by
    have h1 : (∏ i : ι, Real.exp ((c i / 2) * (star (v i θ) ⬝ᵥ A i *ᵥ v i θ).re)) =
        ∏ i : ι, p i * ∫ φ : α → ℂ, g i θ φ :=
      prod_congr rfl fun i _ ↦ complexGaussian_hs_integral (hA i) (hc i) (v i θ)
    rw [h1, prod_mul_distrib,
      MeasureTheory.integral_fintype_prod_volume_eq_prod fun i φ ↦ g i θ φ]
  simp_rw [hprod, ← Finset.mul_sum]
  rw [mul_left_comm ((Fintype.card K : ℝ)⁻¹ ^ n_cells), ← integral_finsetSum _ fun θ _ ↦ hint θ]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Φ ↦ ?_)
  dsimp only
  have hpos_sum : 0 < (Fintype.card K : ℝ)⁻¹ ^ n_cells *
      ∑ θ : Fin n_cells → K, Real.exp (-2 * ∑ i : ι, (star (v i θ) ⬝ᵥ Φ i).re) :=
    mul_pos (by positivity) (Finset.sum_pos (fun θ _ ↦ Real.exp_pos _) univ_nonempty)
  rw [Real.exp_add, Real.exp_log hpos_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun θ _ ↦ ?_
  have hprod_g : (∏ i : ι, g i θ (Φ i)) =
      Real.exp (-∑ i : ι, (2 / c i) * (star (Φ i) ⬝ᵥ (A i)⁻¹ *ᵥ Φ i).re -
        2 * ∑ i : ι, (star (v i θ) ⬝ᵥ Φ i).re) := by
    dsimp only [g]
    rw [← Real.exp_sum]
    congr 1
    simp only [sum_sub_distrib, ← Finset.mul_sum, ← sum_neg_distrib, neg_mul]
  rw [hprod_g, ← mul_assoc, mul_comm (Real.exp (-∑ i, _)), mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma multiMode_hs_identity_domain {α ι D : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [Fintype D] [DecidableEq D] (K : Type*) [AddCommGroup K] [Fintype K]
    {A : ι → Matrix α α ℂ} (hA : ∀ i, (A i).PosDef)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (v : ι → (D → K) → α → ℂ) :
    (Fintype.card K : ℝ)⁻¹ ^ Fintype.card D *
        ∑ θ : D → K, ∏ i : ι, Real.exp ((c i / 2) * (star (v i θ) ⬝ᵥ A i *ᵥ v i θ).re) =
      (∏ i : ι, ((Real.pi * c i / 2) ^ Fintype.card α * (A i).det.re)⁻¹) *
        ∫ Φ : ι → α → ℂ, Real.exp (-∑ i : ι, (2 / c i) * (star (Φ i) ⬝ᵥ (A i)⁻¹ *ᵥ Φ i).re +
          Real.log ((Fintype.card K : ℝ)⁻¹ ^ Fintype.card D *
            ∑ θ : D → K, Real.exp (-2 * ∑ i : ι, (star (v i θ) ⬝ᵥ Φ i).re))) := by
  let e : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let pe : (D → K) ≃ (Fin (Fintype.card D) → K) := Equiv.piCongrLeft' (fun _ ↦ K) e
  have hsum : (∑ θ : D → K, ∏ i : ι, Real.exp ((c i / 2) * (star (v i θ) ⬝ᵥ A i *ᵥ v i θ).re)) =
      ∑ θ : Fin (Fintype.card D) → K,
        ∏ i : ι, Real.exp ((c i / 2) * (star (v i (pe.symm θ)) ⬝ᵥ A i *ᵥ v i (pe.symm θ)).re) :=
    Fintype.sum_equiv pe _ _ fun θ ↦ by
      have heq : pe.symm (pe θ) = θ := pe.symm_apply_apply θ
      rw [heq]
  rw [hsum, multiMode_hs_identity K (Fintype.card D) hA hc (fun i θ ↦ v i (pe.symm θ))]
  congr 2
  ext Φ
  congr 2
  congr 2
  exact (Fintype.sum_equiv pe
    (fun θ ↦ Real.exp (-2 * ∑ i, (star (v i θ) ⬝ᵥ Φ i).re))
    (fun θ ↦ Real.exp (-2 * ∑ i, (star (v i (pe.symm θ)) ⬝ᵥ Φ i).re))
    fun θ ↦ by rw [pe.symm_apply_apply]).symm

end MultiModeHubbardStratonovich

section GeneralDualityWeb

/-- Active primal character modes of `(G, β, F)`: nontrivial `ψ : AddChar G ℂ` with
`β * (realGroupFourier F ψ).re ≠ 0`. -/
abbrev PrimalFourierMode (G : Type*) [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ) : Type _ :=
  { ψ : AddChar G ℂ // ψ ≠ 0 ∧ β * (realGroupFourier F ψ).re ≠ 0 }

/-- Active dual character modes of `(G, β, F)` (indexed via Pontryagin double duality by `g : G`):
nontrivial `g ≠ 0` with nonzero logarithmic Fourier coefficient of `(boltzmannFourier β F χ).re`.
-/
abbrev DualFourierMode (G : Type*) [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ) : Type _ :=
  { g : G // g ≠ 0 ∧
    (realGroupFourier (fun χ : AddChar G ℂ ↦ -Real.log ((boltzmannFourier β F χ).re))
      (AddChar.doubleDualEquiv g)).re ≠ 0 }

/-- Circle-valued additive character associated to `ψ : AddChar G ℂ`. -/
def primalCircleChar {G : Type*} [AddCommGroup G] [Finite G] (ψ : AddChar G ℂ) :
    AddChar G Circle :=
  AddChar.circleEquivComplex.symm ψ

/-- Circle-valued additive character on `AddChar G ℂ` associated to `g : G` via Pontryagin double
duality. -/
def dualCircleChar {G : Type*} [AddCommGroup G] [Finite G] (g : G) :
    AddChar (AddChar G ℂ) Circle :=
  AddChar.circleEquivComplex.symm (AddChar.doubleDualEquiv g)

private noncomputable def hsSign (r : ℝ) : ℝ := by
  classical exact if 0 ≤ r then 1 else -1

private lemma hsSign_pm (r : ℝ) : hsSign r = 1 ∨ hsSign r = -1 := by
  classical dsimp only [hsSign]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma hsSign_abs_mul (r : ℝ) : |r| * hsSign r = r := by
  classical
  dsimp only [hsSign]
  split_ifs with h0
  · rw [abs_of_nonneg h0, mul_one]
  · rw [abs_of_neg (lt_of_not_ge h0)]; ring

/-- Multi-mode Landau partition function $Z_{\mathrm{Landau}}^{(p)}(G, \beta, F)$ for general
finite abelian group `G` and even action `F`. -/
def multiHsPartitionFun (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G] [Fintype G]
    (β : ℝ) (F : G → ℝ) (w : SelfAvoidingSurface D L p → ℂ) (k₀ : ℝ) : ℝ :=
  let ι := PrimalFourierMode G β F
  let _hfin : Fintype ι := @Fintype.ofFinite ι Subtype.finite
  let c : ι → ℝ := fun ψ ↦ -β * (realGroupFourier F ψ.1).re
  let s : ι → ℝ := fun ψ ↦ hsSign (c ψ)
  let χ : ι → AddChar G Circle := fun ψ ↦ primalCircleChar ψ.1
  let A : ι → Matrix (SAS D L p) (SAS D L p) ℂ := fun ψ ↦
    (k₀ : ℂ) • (1 : Matrix (SAS D L p) (SAS D L p) ℂ) + (s ψ : ℂ) • surfaceSymMatrix D L p
  Real.exp (-(∑ ψ : ι, c ψ) * (Fintype.card (HypercubicCell D L (p + 1)) : ℝ) -
      (∑ ψ : ι, |c ψ| / 2) * k₀ * ∑ C : SelfAvoidingSurface D L p, ‖w C‖ ^ 2) *
    ((∏ ψ : ι, ((Real.pi * |c ψ| / 2) ^ Fintype.card (SelfAvoidingSurface D L p) *
        (A ψ).det.re)⁻¹) *
      ∫ Φ : ι → SelfAvoidingSurface D L p → ℂ,
        Real.exp (-∑ ψ : ι, (2 / |c ψ|) * (star (Φ ψ) ⬝ᵥ (A ψ)⁻¹ *ᵥ Φ ψ).re -
          multiHsDualPotential D L p G χ w Φ))

/-- Gauged multi-mode Landau partition function $Z_{\mathrm{Landau}/\widehat{G}}^{(q)}(G, \beta, F)$
for general finite abelian group `G` and even action `F`. -/
def gaugedMultiHsPartitionFun (D L q : ℕ) [NeZero L] (G : Type*) [AddCommGroup G] [Fintype G]
    (β : ℝ) (F : G → ℝ) (w : SelfAvoidingSurface D L q → ℂ) (k₀ : ℝ) : ℝ :=
  let ι := DualFourierMode G β F
  let _hfin : Fintype ι := @Fintype.ofFinite ι Subtype.finite
  let c : ι → ℝ := fun g ↦
    -(realGroupFourier (fun χ : AddChar G ℂ ↦ -Real.log ((boltzmannFourier β F χ).re))
      (AddChar.doubleDualEquiv g.1)).re
  let s : ι → ℝ := fun g ↦ hsSign (c g)
  let χ_hat : ι → AddChar (AddChar G ℂ) Circle := fun g ↦ dualCircleChar g.1
  Real.exp (-(∑ g : ι, c g) * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ) -
      (∑ g : ι, |c g| / 2) * k₀ * ∑ C : SelfAvoidingSurface D L q, ‖w C‖ ^ 2) *
    ∑' U_hat : { U : HypercubicCell D L (q + 1) → AddChar G ℂ // cobdry U = 0 },
      let A : ι → Matrix (SAS D L q) (SAS D L q) ℂ := fun g ↦
        (k₀ : ℂ) • (1 : Matrix (SAS D L q) (SAS D L q) ℂ) +
          (s g : ℂ) • gaugedSurfaceSymMatrix D L q (fun d ↦ χ_hat g (U_hat.1 d))
      (∏ g : ι, ((Real.pi * |c g| / 2) ^ Fintype.card (SelfAvoidingSurface D L q) *
          (A g).det.re)⁻¹) *
        ∫ Φ : ι → SelfAvoidingSurface D L q → ℂ,
          Real.exp (-∑ g : ι, (2 / |c g|) * (star (Φ g) ⬝ᵥ (A g)⁻¹ *ᵥ Φ g).re -
            multiHsDualPotential D L q (AddChar G ℂ) χ_hat w Φ)

private lemma primalCircleChar_re {G : Type*} [AddCommGroup G] [Finite G] (ψ : AddChar G ℂ)
    (a : G) :
    ((primalCircleChar ψ a : Circle) : ℂ).re = (ψ a).re := by
  have h : AddChar.circleEquivComplex (primalCircleChar ψ) = ψ :=
    AddChar.circleEquivComplex.apply_symm_apply ψ
  have h1 : (AddChar.circleEquivComplex (primalCircleChar ψ)) a = ψ a := congrArg (fun f ↦ f a) h
  change ((primalCircleChar ψ a : Circle) : ℂ) = ψ a at h1
  exact congrArg Complex.re h1

private lemma dualCircleChar_re {G : Type*} [AddCommGroup G] [Finite G] (g : G)
    (χ : AddChar G ℂ) :
    ((dualCircleChar g χ : Circle) : ℂ).re = ((AddChar.doubleDualEquiv g) χ).re := by
  have h : AddChar.circleEquivComplex (dualCircleChar g) = AddChar.doubleDualEquiv g :=
    AddChar.circleEquivComplex.apply_symm_apply (AddChar.doubleDualEquiv g)
  have h1 : (AddChar.circleEquivComplex (dualCircleChar g)) χ =
      (AddChar.doubleDualEquiv g) χ := congrArg (fun f ↦ f χ) h
  change ((dualCircleChar g χ : Circle) : ℂ) = (AddChar.doubleDualEquiv g) χ at h1
  exact congrArg Complex.re h1

private lemma finitePartitionFun_eq_multiHs (D L p : ℕ) [NeZero L] (G : Type*)
    [AddCommGroup G] [Fintype G] (β : ℝ) {F : G → ℝ} (hF : ∀ θ, F (-θ) = F θ)
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀) :
    finitePartitionFun D L p G β F =
      Real.exp (-β * F 0 * (Fintype.card (HypercubicCell D L (p + 1)) : ℝ)) *
        multiHsPartitionFun D L p G β F w k₀ := by
  classical
  let ι := PrimalFourierMode G β F
  let _hfin : Fintype ι := @Fintype.ofFinite ι Subtype.finite
  let c : ι → ℝ := fun ψ ↦ -β * (realGroupFourier F ψ.1).re
  let s : ι → ℝ := fun ψ ↦ hsSign (c ψ)
  let χ : ι → AddChar G Circle := fun ψ ↦ primalCircleChar ψ.1
  let A : ι → Matrix (SAS D L p) (SAS D L p) ℂ := fun ψ ↦
    (k₀ : ℂ) • (1 : Matrix (SAS D L p) (SAS D L p) ℂ) + (s ψ : ℂ) • surfaceSymMatrix D L p
  have hc_pos (ψ : ι) : 0 < |c ψ| := by
    dsimp only [c]; rw [neg_mul, abs_neg]; exact abs_pos.mpr ψ.2.2
  have hs_pm (ψ : ι) : s ψ = 1 ∨ s ψ = -1 := hsSign_pm (c ψ)
  have hA (ψ : ι) : (A ψ).PosDef := posDef_shiftAdd_signed_surfaceMatrix D L p (hs_pm ψ) hk₀
  let v (ψ : ι) (θ : Cell D L p → G) (C : SAS D L p) : ℂ :=
    star (w C) * ((wilsonSurface (fun a ↦ χ ψ (θ a)) C.1 : Circle) : ℂ)
  have hF_exp (a : G) : β * F a =
      β * F 0 + ∑ ψ : ι, c ψ * (1 - ((χ ψ a : Circle) : ℂ).re) := by
    have hcos := realGroupFourier_cos_expansion hF a
    have h1 : β * F a = β * F 0 + ∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
        (-β * (realGroupFourier F ψ).re) * (1 - ((primalCircleChar ψ a : Circle) : ℂ).re) := by
      rw [hcos, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun ψ _ ↦ ?_
      rw [primalCircleChar_re]; ring
    rw [h1]
    congr 1
    let S : Finset (AddChar G ℂ) :=
      univ.filter (fun ψ : AddChar G ℂ ↦ ψ ≠ 0 ∧ β * (realGroupFourier F ψ).re ≠ 0)
    have hsub : S ⊆ univ.erase (0 : AddChar G ℂ) := fun ψ hψ ↦
      mem_erase.mpr ⟨(mem_filter.mp hψ).2.1, mem_univ _⟩
    have hsum_flt : (∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
        (-β * (realGroupFourier F ψ).re) * (1 - ((primalCircleChar ψ a : Circle) : ℂ).re)) =
        ∑ ψ ∈ S,
          (-β * (realGroupFourier F ψ).re) * (1 - ((primalCircleChar ψ a : Circle) : ℂ).re) := by
      refine (Finset.sum_subset hsub fun ψ hmem hnS ↦ ?_).symm
      have h0 : β * (realGroupFourier F ψ).re = 0 := by
        by_contra hne
        exact hnS (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hmem).1, hne⟩)
      simp [h0]
    rw [hsum_flt]
    exact (Finset.sum_bij (s := (univ : Finset ι)) (fun ψ _ ↦ ψ.1)
      (fun ψ _ ↦ mem_filter.mpr ⟨mem_univ _, ψ.2⟩)
      (fun ψ₁ _ ψ₂ _ heq ↦ Subtype.ext heq)
      (fun ψ hψ ↦ ⟨⟨ψ, (mem_filter.mp hψ).2⟩, mem_univ _, rfl⟩)
      (fun ψ _ ↦ rfl)).symm
  have hquad (ψ : ι) (θ : Cell D L p → G) :
      (star (v ψ θ) ⬝ᵥ A ψ *ᵥ v ψ θ).re = k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2 +
        s ψ * ∑ c₁ : Cell D L (p + 1),
          2 * ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re := by
    have hre_sym : (star (v ψ θ) ⬝ᵥ surfaceSymMatrix D L p *ᵥ v ψ θ).re =
        ∑ c₁ : Cell D L (p + 1), 2 * ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re := by
      have hq := wilsonAction_eq_surfaceSymQuadratic hw (fun a ↦ χ ψ (θ a))
      change star (v ψ θ) ⬝ᵥ surfaceSymMatrix D L p *ᵥ v ψ θ = _ at hq
      rw [hq, Complex.re_sum]
      refine sum_congr rfl fun c₁ _ ↦ ?_
      rw [wilsonSurface_addChar_plaquette, wilsonSurface_neg, wilsonSurface_addChar_plaquette]
      have hinv : ((↑((χ ψ (cobdry θ c₁))⁻¹ : Circle) : ℂ)).re =
          ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re := by
        rw [Circle.coe_inv_eq_conj, Complex.conj_re]
      rw [Complex.add_re, hinv]
      ring
    have hnorm_v : k₀ * (star (v ψ θ) ⬝ᵥ (1 : Matrix (SAS D L p) (SAS D L p) ℂ) *ᵥ v ψ θ).re =
        k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2 := by
      congr 1
      rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
      refine sum_congr rfl fun C _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul',
        show ‖v ψ θ C‖ = ‖w C‖ by simp [v, Circle.norm_coe], ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hnorm_v, hre_sym]
  have hact (θ : Cell D L p → G) :
      Real.exp (-finiteGaugeAction β F θ) =
        Real.exp (-β * F 0 * (Fintype.card (Cell D L (p + 1)) : ℝ) -
          (∑ ψ : ι, c ψ) * (Fintype.card (Cell D L (p + 1)) : ℝ) -
          (∑ ψ : ι, |c ψ| / 2) * k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2) *
          ∏ ψ : ι, Real.exp ((|c ψ| / 2) * (star (v ψ θ) ⬝ᵥ A ψ *ᵥ v ψ θ).re) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    have hlhs : -finiteGaugeAction β F θ =
        -β * F 0 * (Fintype.card (Cell D L (p + 1)) : ℝ) -
          (∑ ψ : ι, c ψ) * (Fintype.card (Cell D L (p + 1)) : ℝ) +
          ∑ ψ : ι, (c ψ / 2) * ∑ c₁ : Cell D L (p + 1),
            2 * ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re := by
      rw [finiteGaugeAction_def, Finset.mul_sum]
      have hterm : ∑ c₁ : Cell D L (p + 1), β * F (cobdry θ c₁) =
          β * F 0 * (Fintype.card (Cell D L (p + 1)) : ℝ) +
            (∑ ψ : ι, c ψ) * (Fintype.card (Cell D L (p + 1)) : ℝ) -
            ∑ ψ : ι, (c ψ / 2) * ∑ c₁ : Cell D L (p + 1),
              2 * ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re := by
        have h1 : ∑ c₁ : Cell D L (p + 1), β * F (cobdry θ c₁) =
            ∑ c₁ : Cell D L (p + 1),
              (β * F 0 + ∑ ψ : ι, c ψ * (1 - ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re)) :=
          sum_congr rfl fun c₁ _ ↦ hF_exp (cobdry θ c₁)
        rw [h1, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Finset.sum_comm]
        have h2 : ∑ ψ : ι, ∑ c₁ : Cell D L (p + 1),
              c ψ * (1 - ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re) =
            (∑ ψ : ι, c ψ) * (Fintype.card (Cell D L (p + 1)) : ℝ) -
              ∑ ψ : ι, (c ψ / 2) * ∑ c₁ : Cell D L (p + 1),
                2 * ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re := by
          rw [Finset.sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun ψ _ ↦ ?_
          simp_rw [mul_sub, sum_sub_distrib, mul_one, sum_const, card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
        rw [h2]; ring
      rw [hterm]; ring
    have hrhs : (-β * F 0 * (Fintype.card (Cell D L (p + 1)) : ℝ) -
          (∑ ψ : ι, c ψ) * (Fintype.card (Cell D L (p + 1)) : ℝ) -
          (∑ ψ : ι, |c ψ| / 2) * k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2) +
          ∑ ψ : ι, (|c ψ| / 2) * (star (v ψ θ) ⬝ᵥ A ψ *ᵥ v ψ θ).re =
        -β * F 0 * (Fintype.card (Cell D L (p + 1)) : ℝ) -
          (∑ ψ : ι, c ψ) * (Fintype.card (Cell D L (p + 1)) : ℝ) +
          ∑ ψ : ι, (c ψ / 2) * ∑ c₁ : Cell D L (p + 1),
            2 * ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re := by
      have hsc (ψ : ι) : |c ψ| * s ψ = c ψ := hsSign_abs_mul (c ψ)
      have hsum_quad : ∑ ψ : ι, (|c ψ| / 2) * (star (v ψ θ) ⬝ᵥ A ψ *ᵥ v ψ θ).re =
          (∑ ψ : ι, |c ψ| / 2) * k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2 +
            ∑ ψ : ι, (c ψ / 2) * ∑ c₁ : Cell D L (p + 1),
              2 * ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re := by
        have h1 : ∑ ψ : ι, (|c ψ| / 2) * (star (v ψ θ) ⬝ᵥ A ψ *ᵥ v ψ θ).re =
            ∑ ψ : ι, ((|c ψ| / 2) * (k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2) +
              (c ψ / 2) * ∑ c₁ : Cell D L (p + 1),
                2 * ((χ ψ (cobdry θ c₁) : Circle) : ℂ).re) := by
          refine sum_congr rfl fun ψ _ ↦ ?_
          rw [hquad ψ θ, mul_add]
          congr 1
          rw [← mul_assoc, div_mul_eq_mul_div, hsc ψ]
        rw [h1, sum_add_distrib, ← Finset.sum_mul, ← mul_assoc]
      rw [hsum_quad]; ring
    exact hlhs.trans hrhs.symm
  rw [finitePartitionFun_def]
  simp_rw [hact, ← Finset.mul_sum]
  rw [mul_left_comm ((Fintype.card G : ℝ)⁻¹ ^ Fintype.card (Cell D L p)),
    multiMode_hs_identity_domain G hA hc_pos v]
  dsimp only [multiHsPartitionFun]
  simp_rw [← mul_assoc]
  rw [← Real.exp_add]
  dsimp only [c, s, χ, A]
  congr 1
  · congr 1
    congr 1
    ring
  · congr 1
    ext Φ
    congr 1
    rw [sub_eq_add_neg, multiHsDualPotential, neg_neg]

private lemma gaugedDualPartitionFun_eq_multiHs (D L q : ℕ) [NeZero L] (G : Type*)
    [AddCommGroup G] [Fintype G] (β : ℝ) {F : G → ℝ} (hF : ∀ θ, F (-θ) = F θ)
    (hpos : ∀ χ : AddChar G ℂ, 0 < (boltzmannFourier β F χ).re)
    {w : SelfAvoidingSurface D L q → ℂ} (hw : IsNormalizedWeight D L q w) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L q) : ℝ) < k₀) :
    gaugedDualPartitionFun D L q (AddChar G ℂ) (fun _ χ ↦ boltzmannFourier β F χ) =
      (((boltzmannFourier β F 0).re ^ Fintype.card (HypercubicCell D L (q + 1)) *
        gaugedMultiHsPartitionFun D L q G β F w k₀ : ℝ) : ℂ) := by
  classical
  let H := AddChar G ℂ
  let h : H → ℝ := fun χ ↦ -Real.log ((boltzmannFourier β F χ).re)
  have hh_even : ∀ χ : H, h (-χ) = h χ := fun χ ↦ by
    dsimp only [h]; rw [boltzmannFourier_neg_eq β hF χ]
  let ι := DualFourierMode G β F
  let _hfin : Fintype ι := @Fintype.ofFinite ι Subtype.finite
  let c : ι → ℝ := fun g ↦ -(realGroupFourier h (AddChar.doubleDualEquiv g.1)).re
  let s : ι → ℝ := fun g ↦ hsSign (c g)
  let χ_hat : ι → AddChar H Circle := fun g ↦ dualCircleChar g.1
  have hc_pos (g : ι) : 0 < |c g| := by
    dsimp only [c]; rw [abs_neg]; exact abs_pos.mpr g.2.2
  have hs_pm (g : ι) : s g = 1 ∨ s g = -1 := hsSign_pm (c g)
  have hlog_exp (χ : H) : h χ =
      h 0 + ∑ g : ι, c g * (1 - ((χ_hat g χ : Circle) : ℂ).re) := by
    have hcos := realGroupFourier_cos_expansion hh_even χ
    have heq_univ :
        (∑ ψ ∈ univ.erase (0 : AddChar H ℂ),
            -(realGroupFourier h ψ).re * (1 - (ψ χ).re)) =
          ∑ g ∈ univ.erase (0 : G),
            -(realGroupFourier h (AddChar.doubleDualEquiv g)).re *
              (1 - ((dualCircleChar g χ : Circle) : ℂ).re) := by
      refine Finset.sum_bij (fun ψ _ ↦ AddChar.doubleDualEquiv.symm ψ)
        (fun ψ hψ ↦ mem_erase.mpr ⟨fun h0 ↦ (mem_erase.mp hψ).1
          (by simpa using congrArg AddChar.doubleDualEquiv h0), mem_univ _⟩)
        (fun ψ₁ _ ψ₂ _ heq ↦ AddChar.doubleDualEquiv.symm.injective heq)
        (fun g hg ↦ ⟨AddChar.doubleDualEquiv g, mem_erase.mpr ⟨fun h0 ↦ (mem_erase.mp hg).1
          (by simpa using congrArg AddChar.doubleDualEquiv.symm h0), mem_univ _⟩,
          AddEquiv.symm_apply_apply _ _⟩)
        (fun ψ _ ↦ by
          rw [AddEquiv.apply_symm_apply, dualCircleChar_re, AddEquiv.apply_symm_apply])
    rw [hcos, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp_rw [← neg_mul]
    rw [heq_univ]
    congr 1
    let S : Finset G := univ.filter (fun g : G ↦
      g ≠ 0 ∧ (realGroupFourier h (AddChar.doubleDualEquiv g)).re ≠ 0)
    have hsub : S ⊆ univ.erase (0 : G) := fun g hg ↦
      mem_erase.mpr ⟨(mem_filter.mp hg).2.1, mem_univ _⟩
    have hsum_flt : (∑ g ∈ univ.erase (0 : G),
        -(realGroupFourier h (AddChar.doubleDualEquiv g)).re *
          (1 - ((dualCircleChar g χ : Circle) : ℂ).re)) =
        ∑ g ∈ S, -(realGroupFourier h (AddChar.doubleDualEquiv g)).re *
          (1 - ((dualCircleChar g χ : Circle) : ℂ).re) := by
      refine (Finset.sum_subset hsub fun g hmem hnS ↦ ?_).symm
      have h0 : (realGroupFourier h (AddChar.doubleDualEquiv g)).re = 0 := by
        by_contra hne
        exact hnS (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hmem).1, hne⟩)
      change -(realGroupFourier h (AddChar.doubleDualEquiv g)).re *
        (1 - ((dualCircleChar g χ : Circle) : ℂ).re) = 0
      rw [h0, neg_zero, zero_mul]
    rw [hsum_flt]
    exact (Finset.sum_bij (s := (univ : Finset ι)) (fun g _ ↦ g.1)
      (fun g _ ↦ mem_filter.mpr ⟨mem_univ _, g.2⟩)
      (fun g₁ _ g₂ _ heq ↦ Subtype.ext heq)
      (fun g hg ↦ ⟨⟨g, (mem_filter.mp hg).2⟩, mem_univ _, rfl⟩)
      (fun g _ ↦ rfl)).symm
  have hboltz (χ : H) : boltzmannFourier β F χ =
      (((boltzmannFourier β F 0).re *
        Real.exp (-∑ g : ι, c g * (1 - ((χ_hat g χ : Circle) : ℂ).re)) : ℝ) : ℂ) := by
    have him : (boltzmannFourier β F χ).im = 0 := boltzmannFourier_im_eq_zero β hF χ
    have hre_eq : (boltzmannFourier β F χ).re = (boltzmannFourier β F 0).re *
        Real.exp (-∑ g : ι, c g * (1 - ((χ_hat g χ : Circle) : ℂ).re)) := by
      have h1 : (boltzmannFourier β F χ).re = Real.exp (-h χ) := by
        dsimp only [h]; rw [neg_neg, Real.exp_log (hpos χ)]
      have h0 : (boltzmannFourier β F 0).re = Real.exp (-h 0) := by
        dsimp only [h]; rw [neg_neg, Real.exp_log (hpos 0)]
      rw [h1, h0, ← Real.exp_add]
      congr 1
      rw [hlog_exp χ]; ring
    exact Complex.ext (by rw [hre_eq, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])
  have hweight (M_hat : Cell D L q → H) (U_hat : Cell D L (q + 1) → H) :
      gaugedDualWeight (fun _ χ ↦ boltzmannFourier β F χ) M_hat U_hat =
        (((boltzmannFourier β F 0).re ^ Fintype.card (Cell D L (q + 1)) *
          Real.exp (-∑ d : Cell D L (q + 1), ∑ g : ι,
            c g * (1 - ((χ_hat g (U_hat d + cobdry M_hat d) : Circle) : ℂ).re)) : ℝ) : ℂ) := by
    rw [gaugedDualWeight_def]
    have hprod : (∏ d : Cell D L (q + 1), boltzmannFourier β F (U_hat d + cobdry M_hat d)) =
        ∏ d : Cell D L (q + 1), (((boltzmannFourier β F 0).re *
          Real.exp (-∑ g : ι,
            c g * (1 - ((χ_hat g (U_hat d + cobdry M_hat d) : Circle) : ℂ).re)) : ℝ) : ℂ) :=
      prod_congr rfl fun d _ ↦ hboltz (U_hat d + cobdry M_hat d)
    rw [hprod, ← Complex.ofReal_prod, prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum,
      ← sum_neg_distrib]
  rw [gaugedDualPartitionFun_def]
  simp_rw [tsum_fintype, hweight, ← Complex.ofReal_sum]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  rw [sum_comm]
  have hfixed (U_hat : Cell D L (q + 1) → H) :
      (Fintype.card H : ℝ)⁻¹ ^ Fintype.card (Cell D L q) *
          ∑ M_hat : Cell D L q → H,
            (boltzmannFourier β F 0).re ^ Fintype.card (Cell D L (q + 1)) *
              Real.exp (-∑ d : Cell D L (q + 1), ∑ g : ι,
                c g * (1 - ((χ_hat g (U_hat d + cobdry M_hat d) : Circle) : ℂ).re)) =
        (boltzmannFourier β F 0).re ^ Fintype.card (Cell D L (q + 1)) *
          (Real.exp (-(∑ g : ι, c g) * (Fintype.card (Cell D L (q + 1)) : ℝ) -
            (∑ g : ι, |c g| / 2) * k₀ * ∑ C : SAS D L q, ‖w C‖ ^ 2) *
            (let A : ι → Matrix (SAS D L q) (SAS D L q) ℂ := fun g ↦
              (k₀ : ℂ) • (1 : Matrix (SAS D L q) (SAS D L q) ℂ) +
                (s g : ℂ) • gaugedSurfaceSymMatrix D L q (fun d ↦ χ_hat g (U_hat d))
            (∏ g : ι, ((Real.pi * |c g| / 2) ^ Fintype.card (SAS D L q) * (A g).det.re)⁻¹) *
              ∫ Φ : ι → SAS D L q → ℂ,
                Real.exp (-∑ g : ι, (2 / |c g|) * (star (Φ g) ⬝ᵥ (A g)⁻¹ *ᵥ Φ g).re -
                  multiHsDualPotential D L q H χ_hat w Φ))) := by
    let A : ι → Matrix (SAS D L q) (SAS D L q) ℂ := fun g ↦
      (k₀ : ℂ) • (1 : Matrix (SAS D L q) (SAS D L q) ℂ) +
        (s g : ℂ) • gaugedSurfaceSymMatrix D L q (fun d ↦ χ_hat g (U_hat d))
    have hA (g : ι) : (A g).PosDef :=
      posDef_shiftAdd_signed_gaugedSurfaceMatrix D L q (fun d ↦ χ_hat g (U_hat d)) (hs_pm g) hk₀
    let v (g : ι) (M_hat : Cell D L q → H) (C : SAS D L q) : ℂ :=
      star (w C) * ((wilsonSurface (fun a ↦ χ_hat g (M_hat a)) C.1 : Circle) : ℂ)
    have hquad (g : ι) (M_hat : Cell D L q → H) :
        (star (v g M_hat) ⬝ᵥ A g *ᵥ v g M_hat).re = k₀ * ∑ C : SAS D L q, ‖w C‖ ^ 2 +
          s g * ∑ c₁ : Cell D L (q + 1),
            2 * ((χ_hat g (U_hat c₁ + cobdry M_hat c₁) : Circle) : ℂ).re := by
      have hre_sym : (star (v g M_hat) ⬝ᵥ gaugedSurfaceSymMatrix D L q
            (fun d ↦ χ_hat g (U_hat d)) *ᵥ v g M_hat).re =
          ∑ c₁ : Cell D L (q + 1),
            2 * ((χ_hat g (U_hat c₁ + cobdry M_hat c₁) : Circle) : ℂ).re := by
        have hq := gaugedWilsonAction_eq_surfaceSymQuadratic hw (fun d ↦ χ_hat g (U_hat d))
          (fun a ↦ χ_hat g (M_hat a))
        change star (v g M_hat) ⬝ᵥ gaugedSurfaceSymMatrix D L q
          (fun d ↦ χ_hat g (U_hat d)) *ᵥ v g M_hat = _ at hq
        rw [hq, Complex.re_sum]
        refine sum_congr rfl fun c₁ _ ↦ ?_
        have hact1 : χ_hat g (U_hat c₁) * wilsonSurface (fun a ↦ χ_hat g (M_hat a)) (plaquette c₁) =
            χ_hat g (U_hat c₁ + cobdry M_hat c₁) := by
          rw [wilsonSurface_addChar_plaquette, (χ_hat g).map_add_eq_mul]
        rw [hact1]
        simp
      have hnorm_v : k₀ * (star (v g M_hat) ⬝ᵥ (1 : Matrix (SAS D L q) (SAS D L q) ℂ) *ᵥ
            v g M_hat).re = k₀ * ∑ C : SAS D L q, ‖w C‖ ^ 2 := by
        congr 1
        rw [Matrix.one_mulVec, dotProduct, Complex.re_sum]
        refine sum_congr rfl fun C _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul',
          show ‖v g M_hat C‖ = ‖w C‖ by simp [v, Circle.norm_coe], ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hnorm_v, hre_sym]
    have hexp (M_hat : Cell D L q → H) :
        Real.exp (-∑ d : Cell D L (q + 1), ∑ g : ι,
            c g * (1 - ((χ_hat g (U_hat d + cobdry M_hat d) : Circle) : ℂ).re)) =
          Real.exp (-(∑ g : ι, c g) * (Fintype.card (Cell D L (q + 1)) : ℝ) -
            (∑ g : ι, |c g| / 2) * k₀ * ∑ C : SAS D L q, ‖w C‖ ^ 2) *
            ∏ g : ι, Real.exp ((|c g| / 2) * (star (v g M_hat) ⬝ᵥ A g *ᵥ v g M_hat).re) := by
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      simp_rw [hquad]
      have hsum_comm : ∑ d : Cell D L (q + 1), ∑ g : ι,
            c g * (1 - ((χ_hat g (U_hat d + cobdry M_hat d) : Circle) : ℂ).re) =
          ∑ g : ι, (c g * (Fintype.card (Cell D L (q + 1)) : ℝ) -
            (c g / 2) * ∑ d : Cell D L (q + 1),
              2 * ((χ_hat g (U_hat d + cobdry M_hat d) : Circle) : ℂ).re) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun g _ ↦ ?_
        simp_rw [mul_sub, sum_sub_distrib, mul_one, sum_const, card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      have hsc (g : ι) : |c g| * s g = c g := hsSign_abs_mul (c g)
      have hsum_prod : ∑ g : ι, (|c g| / 2) * (k₀ * ∑ C : SAS D L q, ‖w C‖ ^ 2 +
            s g * ∑ d : Cell D L (q + 1),
              2 * ((χ_hat g (U_hat d + cobdry M_hat d) : Circle) : ℂ).re) =
          (∑ g : ι, |c g| / 2) * k₀ * ∑ C : SAS D L q, ‖w C‖ ^ 2 +
            ∑ g : ι, (c g / 2) * ∑ d : Cell D L (q + 1),
              2 * ((χ_hat g (U_hat d + cobdry M_hat d) : Circle) : ℂ).re := by
        simp_rw [mul_add, sum_add_distrib, ← Finset.sum_mul, ← mul_assoc]
        congr 1
        refine sum_congr rfl fun g _ ↦ ?_
        rw [div_mul_eq_mul_div, hsc g]
      rw [hsum_comm, hsum_prod, Finset.sum_mul]
      simp only [sum_sub_distrib, mul_comm (|c _| / 2) k₀, ← Finset.sum_mul]
      ring
    simp_rw [← Finset.mul_sum, mul_left_comm ((Fintype.card H : ℝ)⁻¹ ^ Fintype.card (Cell D L q))]
    congr 1
    simp_rw [hexp, ← Finset.mul_sum]
    rw [mul_left_comm ((Fintype.card H : ℝ)⁻¹ ^ Fintype.card (Cell D L q)),
      multiMode_hs_identity_domain H hA hc_pos v]
    congr 1
    dsimp only [A]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun Φ ↦ ?_)
    dsimp only
    congr 1
    rw [sub_eq_add_neg, multiHsDualPotential, neg_neg]
  conv_lhs =>
    rw [Finset.mul_sum]
    arg 2; ext U_hat
    rw [hfixed U_hat.1]
  simp_rw [← Finset.mul_sum]
  dsimp only [gaugedMultiHsPartitionFun, c, s, χ_hat]
  rw [tsum_fintype]

/-- General finite abelian four-corner commuting Kramers–Wannier / Hubbard–Stratonovich duality
web of Figure 1 for arbitrary `[AddCommGroup G] [Fintype G]`, `p + 2 ≤ D`, and even interaction
`F : G → ℝ` with positive Boltzmann Fourier coefficients `0 < (boltzmannFourier β F χ).re`. -/
theorem kw_hs_duality_web {D L p : ℕ} [NeZero L] (hp2 : p + 2 ≤ D)
    (G : Type*) [AddCommGroup G] [Fintype G] (β : ℝ) {F : G → ℝ} (hF : ∀ θ, F (-θ) = F θ)
    (hpos : ∀ χ : AddChar G ℂ, 0 < (boltzmannFourier β F χ).re)
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w)
    {w_hat : SelfAvoidingSurface D L (D - p - 2) → ℂ}
    (hw_hat : IsNormalizedWeight D L (D - p - 2) w_hat) {k₀ k₀_hat : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀)
    (hk₀_hat : (Fintype.card (OrientedPlaquette D L (D - p - 2)) : ℝ) < k₀_hat) :
    let q := D - p - 2
    let n_p := Fintype.card (HypercubicCell D L (p + 1))
    let n_q := Fintype.card (HypercubicCell D L (q + 1))
    let Z_primal := finitePartitionFun D L p G β F
    let Z_dual_gauge := gaugedDualPartitionFun D L q (AddChar G ℂ)
      (fun _ χ ↦ boltzmannFourier β F χ)
    let Z_landau := multiHsPartitionFun D L p G β F w k₀
    let Z_landau_dual := gaugedMultiHsPartitionFun D L q G β F w_hat k₀_hat
    -- Vertical 1 (HS): Z_primal = e^{-β F(0) |C_{p+1}|} Z_Landau
    Z_primal = Real.exp (-β * F 0 * (n_p : ℝ)) * Z_landau ∧
    -- Horizontal 1 (KW): Z_primal = Z_{dual/G^}
    (Z_primal : ℂ) = Z_dual_gauge ∧
    -- Vertical 2 (gauged HS): Z_{dual/G^} = f(0)^{|C_{q+1}|} Z_{Landau/G^}
    Z_dual_gauge = ((((boltzmannFourier β F 0).re ^ n_q) * Z_landau_dual : ℝ) : ℂ) ∧
    -- Horizontal 2 (Landau KW): commuting square
    Real.exp (-β * F 0 * (n_p : ℝ)) * Z_landau =
      ((boltzmannFourier β F 0).re ^ n_q) * Z_landau_dual := by
  intro q n_p n_q Z_primal Z_dual_gauge Z_landau Z_landau_dual
  have hv1 : Z_primal = Real.exp (-β * F 0 * (n_p : ℝ)) * Z_landau :=
    finitePartitionFun_eq_multiHs D L p G β hF hw hk₀
  have hh1 : (Z_primal : ℂ) = Z_dual_gauge :=
    finitePartitionFun_eq_gaugedDual_of_even hp2 G β hF
  have hv2 : Z_dual_gauge = ((((boltzmannFourier β F 0).re ^ n_q) * Z_landau_dual : ℝ) : ℂ) :=
    gaugedDualPartitionFun_eq_multiHs D L q G β hF hpos hw_hat hk₀_hat
  have hh2 : Real.exp (-β * F 0 * (n_p : ℝ)) * Z_landau =
      ((boltzmannFourier β F 0).re ^ n_q) * Z_landau_dual := by
    have hℂ : (Z_primal : ℂ) =
        ((((boltzmannFourier β F 0).re ^ n_q) * Z_landau_dual : ℝ) : ℂ) :=
      hh1.trans hv2
    have hℝ := Complex.ofReal_injective hℂ
    rw [hv1] at hℝ
    exact hℝ
  exact ⟨hv1, hh1, hv2, hh2⟩

/-- Non-`ZMod 2` non-vacuity witness for `kw_hs_duality_web` on `G = ZMod 3` with
`F θ = 1 - Re(χ₁ θ)` (`χ₁ = AddChar.zmodAddEquiv 1`), `β = 1`: verifies `∀ θ, F (-θ) = F θ` and
`∀ χ, 0 < (boltzmannFourier 1 F χ).re` unconditionally, closing all 4 commuting legs on `Λ_D(L)`. -/
theorem kw_hs_duality_web_zmod3_nonvacuous {D L p : ℕ} [NeZero L] (hp2 : p + 2 ≤ D)
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w)
    {w_hat : SelfAvoidingSurface D L (D - p - 2) → ℂ}
    (hw_hat : IsNormalizedWeight D L (D - p - 2) w_hat) {k₀ k₀_hat : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀)
    (hk₀_hat : (Fintype.card (OrientedPlaquette D L (D - p - 2)) : ℝ) < k₀_hat) :
    let F : ZMod 3 → ℝ := fun θ ↦ 1 - (AddChar.zmodAddEquiv (1 : ZMod 3) θ).re
    let q := D - p - 2
    let n_p := Fintype.card (HypercubicCell D L (p + 1))
    let n_q := Fintype.card (HypercubicCell D L (q + 1))
    let Z_primal := finitePartitionFun D L p (ZMod 3) 1 F
    let Z_dual_gauge := gaugedDualPartitionFun D L q (AddChar (ZMod 3) ℂ)
      (fun _ χ ↦ boltzmannFourier 1 F χ)
    let Z_landau := multiHsPartitionFun D L p (ZMod 3) 1 F w k₀
    let Z_landau_dual := gaugedMultiHsPartitionFun D L q (ZMod 3) 1 F w_hat k₀_hat
    (∀ θ, F (-θ) = F θ) ∧ (∀ χ : AddChar (ZMod 3) ℂ, 0 < (boltzmannFourier 1 F χ).re) ∧
    Z_primal = Real.exp (-1 * F 0 * (n_p : ℝ)) * Z_landau ∧
    (Z_primal : ℂ) = Z_dual_gauge ∧
    Z_dual_gauge = ((((boltzmannFourier 1 F 0).re ^ n_q) * Z_landau_dual : ℝ) : ℂ) ∧
    Real.exp (-1 * F 0 * (n_p : ℝ)) * Z_landau =
      ((boltzmannFourier 1 F 0).re ^ n_q) * Z_landau_dual := by
  let χ₁ : AddChar (ZMod 3) ℂ := AddChar.zmodAddEquiv (1 : ZMod 3)
  let F : ZMod 3 → ℝ := fun θ ↦ 1 - (χ₁ θ).re
  have hsum_zmod3 (f : ZMod 3 → ℂ) : ∑ θ : ZMod 3, f θ = f 0 + f 1 + f 2 := by
    have h012 : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [h012, sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  have hchar_nontriv (χ : AddChar (ZMod 3) ℂ) (hχ : χ ≠ 0) :
      (χ 1).re = -(1 / 2 : ℝ) ∧ (χ 2).re = -(1 / 2 : ℝ) := by
    have hsum0 : (∑ θ : ZMod 3, χ θ) = 0 := by rw [AddChar.sum_eq_ite]; simp [hχ]
    rw [hsum_zmod3, χ.map_zero_eq_one] at hsum0
    have h2 : χ 2 = star (χ 1) := by
      have hneg : (2 : ZMod 3) = -1 := by decide
      rw [hneg, AddChar.map_neg_eq_conj, Complex.star_def]
    have hre := congrArg Complex.re hsum0
    rw [Complex.add_re, Complex.add_re, Complex.one_re, h2, Complex.star_def,
      Complex.conj_re, Complex.zero_re] at hre
    exact ⟨by linarith, by rw [h2, Complex.star_def, Complex.conj_re]; linarith⟩
  have hχ₁_ne : χ₁ ≠ 0 := fun h ↦ by
    have heq : (AddChar.zmodAddEquiv : ZMod 3 ≃+ AddChar (ZMod 3) ℂ).symm χ₁ = 0 := by
      rw [h, map_zero]
    rw [AddEquiv.symm_apply_apply] at heq
    exact absurd heq (by decide)
  obtain ⟨hχ₁_1, hχ₁_2⟩ := hchar_nontriv χ₁ hχ₁_ne
  have hF0 : F 0 = 0 := by simp [F, χ₁]
  have hF1 : F 1 = 3 / 2 := by simp only [F]; rw [hχ₁_1]; norm_num
  have hF2 : F 2 = 3 / 2 := by simp only [F]; rw [hχ₁_2]; norm_num
  have hF_even : ∀ θ, F (-θ) = F θ := fun θ ↦ by
    fin_cases θ
    · change F (-0) = F 0; rw [neg_zero]
    · change F 2 = F 1; rw [hF1, hF2]
    · change F 1 = F 2; rw [hF1, hF2]
  have hpos : ∀ χ : AddChar (ZMod 3) ℂ, 0 < (boltzmannFourier 1 F χ).re := fun χ ↦ by
    rw [boltzmannFourier_def, ZMod.card, hsum_zmod3]
    have hre : (((3 : ℕ) : ℂ)⁻¹ * (star (χ 0) * (Real.exp (-1 * F 0) : ℂ) +
        star (χ 1) * (Real.exp (-1 * F 1) : ℂ) +
        star (χ 2) * (Real.exp (-1 * F 2) : ℂ))).re =
        (3 : ℝ)⁻¹ * (Real.exp 0 + (χ 1).re * Real.exp (-(3 / 2 : ℝ)) +
          (χ 2).re * Real.exp (-(3 / 2 : ℝ))) := by
      rw [χ.map_zero_eq_one, star_one, one_mul, hF0, hF1, hF2]
      have h3inv : (((3 : ℕ) : ℂ)⁻¹).re = (3 : ℝ)⁻¹ ∧ (((3 : ℕ) : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]; simp
      simp only [neg_mul, mul_zero, one_mul, Complex.mul_re, Complex.add_re, h3inv.1,
        h3inv.2, Complex.star_def, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
        zero_mul]
    rw [hre]
    have hexp_lt : Real.exp (-(3 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    by_cases hχ : χ = 0
    · subst hχ
      simp only [AddChar.zero_apply, Complex.one_re, one_mul, Real.exp_zero]
      positivity
    · obtain ⟨h1, h2⟩ := hchar_nontriv χ hχ
      rw [h1, h2, Real.exp_zero]
      linarith
  have hweb := kw_hs_duality_web hp2 (ZMod 3) 1 hF_even hpos hw hw_hat hk₀ hk₀_hat
  exact ⟨hF_even, hpos, hweb.1, hweb.2.1, hweb.2.2.1, hweb.2.2.2⟩

end GeneralDualityWeb

section NonlinearAreaDerivative

private lemma secondOrder_taylor_tendsto {f g : ℝ → ℂ} {x₀ : ℝ} {f'' : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ y ∈ Metric.ball x₀ r, HasDerivAt f (g y) y)
    (hg : HasDerivAt g f'' x₀) (w : ℝ) :
    Filter.Tendsto (fun h : ℝ ↦
        (f (x₀ + h * w) - f x₀ - ((h * w : ℝ) : ℂ) * g x₀) / (h ^ 2 : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (((w ^ 2 / 2 : ℝ) : ℂ) * f'')) := by
  by_cases hw : w = 0
  · subst hw
    have hfn : (fun h : ℝ ↦
        (f (x₀ + h * 0) - f x₀ - ((h * 0 : ℝ) : ℂ) * g x₀) / (h ^ 2 : ℂ)) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp
    rw [hfn]
    simp
  · let φ : ℝ → ℂ := fun t ↦
      f (x₀ + t) - f x₀ - (t : ℂ) * g x₀ - ((t ^ 2 / 2 : ℝ) : ℂ) * f''
    have hbase : Filter.Tendsto (fun t : ℝ ↦ φ t / (t ^ 2 : ℂ))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.mp hg).bound (by positivity : 0 < ε / 2)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlo
      refine ⟨min δ r, lt_min hδ_pos hr, fun {t} ht hmem ↦ ?_⟩
      have ht_ne : t ≠ 0 := by simpa using ht
      have hlt_δ : |t| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hmem) (min_le_left _ _)
      have hlt_r : |t| < r := lt_of_lt_of_le (by simpa [Real.dist_eq] using hmem) (min_le_right _ _)
      let s : Set ℝ := Metric.closedBall 0 |t|
      have hderiv : ∀ u ∈ s, HasDerivWithinAt φ (g (x₀ + u) - g x₀ - (u : ℂ) * f'') s u := by
        intro u hu
        have hu_abs : |u| ≤ |t| := by simpa [s, Metric.mem_closedBall, Real.dist_eq] using hu
        have hu_r : x₀ + u ∈ Metric.ball x₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
          exact lt_of_le_of_lt hu_abs hlt_r
        have hcomp : HasDerivAt (fun z : ℝ ↦ f (x₀ + z)) (g (x₀ + u)) u := by
          have hadd : HasDerivAt (fun z : ℝ ↦ x₀ + z) 1 u := (hasDerivAt_id' u).const_add x₀
          simpa [Function.comp_def] using HasDerivAt.scomp (𝕜 := ℝ) u (hf (x₀ + u) hu_r) hadd
        have hlin : HasDerivAt (fun z : ℝ ↦ (z : ℂ) * g x₀) (g x₀) u := by
          simpa using (hasDerivAt_id' u).ofReal_comp.mul_const (g x₀)
        have hsq : HasDerivAt (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : ℂ) * f'') ((u : ℂ) * f'') u := by
          have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) u u := by
            have h2 := ((hasDerivAt_id' u).pow 2).div_const 2
            simpa [mul_comm] using h2
          simpa using h1.ofReal_comp.mul_const f''
        exact (((hcomp.sub_const (f x₀)).sub hlin).sub hsq).hasDerivWithinAt
      have hbd : ∀ u ∈ s, ‖g (x₀ + u) - g x₀ - (u : ℂ) * f''‖ ≤ (ε / 2) * |t| := by
        intro u hu
        have hu_abs : |u| ≤ |t| := by simpa [s, Metric.mem_closedBall, Real.dist_eq] using hu
        have hu_δ : dist u 0 < δ := by
          simpa [Real.dist_eq] using lt_of_le_of_lt hu_abs hlt_δ
        have hle := hδ hu_δ
        rw [Real.norm_eq_abs, Complex.real_smul] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left hu_abs (by positivity))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
        (convex_closedBall 0 |t|) (Metric.mem_closedBall_self (abs_nonneg t))
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right, Real.norm_eq_abs]) : t ∈ s)
      have hφ0 : φ 0 = 0 := by simp [φ]
      rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq] at hmvt
      have ht2_pos : 0 < |t| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mpr ht_ne)
      rw [dist_zero_right, norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (div_lt_iff₀ ht2_pos).mpr (hmvt.trans_lt (by nlinarith))
    have hrem : Filter.Tendsto (fun t : ℝ ↦
        (f (x₀ + t) - f x₀ - (t : ℂ) * g x₀) / (t ^ 2 : ℂ))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 / 2 : ℂ) * f'')) := by
      have hadd := hbase.add (tendsto_const_nhds (x := (1 / 2 : ℂ) * f''))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := by simpa using ht
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
      dsimp only [φ]
      push_cast
      field_simp [htc]
      ring
    have hmul : Filter.Tendsto (fun h : ℝ ↦ h * w) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun h : ℝ ↦ h * w) := continuous_id.mul continuous_const
        have ht0 : Filter.Tendsto (fun h : ℝ ↦ h * w) (nhds 0) (nhds 0) := by
          simpa using hcont.tendsto 0
        exact ht0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact mul_ne_zero hh hw
    have hcomp := (tendsto_const_nhds (x := (w ^ 2 : ℂ))).mul (hrem.comp hmul)
    rw [show (w ^ 2 : ℂ) * ((1 / 2 : ℂ) * f'') = ((w ^ 2 / 2 : ℝ) : ℂ) * f'' by
      push_cast; ring] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_ne : h ≠ 0 := by simpa using hh
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_ne
    have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    simp only [Function.comp_apply]
    push_cast
    field_simp [hhc, hwc]

/-- First-order vanishing of the opposite-side transverse-neighbor plaquette pair for arbitrary
differentiable nonlinear functionals `f (x₀ + a^(p+1) * Φ C)` as `a → 0` under local
translation invariance `Φ (plaquette c₁⁺) = Φ (plaquette c₁⁻)`
(Section 3.2, `arXiv_ver1.tex:906-918`). -/
theorem transversePlaquettePair_nonlinear_firstOrder_tendsto {D L p : ℕ} [NeZero L] (hL : 2 ≤ L)
    (Φ : (HypercubicCell D L p → ℤ) →+ ℝ) {f : ℝ → ℂ} {x₀ : ℝ} {f' : ℂ}
    (hf : HasDerivAt f f' x₀) (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (hc₀ : C.1 c₀ ≠ 0) (μ : Fin D) (hμ : μ ∉ c₀.dirs)
    (h1 : IsSelfAvoidingSurface (C.1 + (transversePairPos C c₀ μ hμ).toChain))
    (h2 : IsSelfAvoidingSurface (C.1 + (transversePairNeg C c₀ μ hμ).toChain))
    (hΦ : Φ (plaquette (transverseCofacePos c₀ μ hμ)) =
      Φ (plaquette (transverseCofaceNeg c₀ μ hμ))) :
    Filter.Tendsto (fun a : ℝ ↦
        ((plaquetteTrans (transversePairPos C c₀ μ hμ)
            (fun C' ↦ f (x₀ + a ^ (p + 1) * Φ C'.1)) C -
          f (x₀ + a ^ (p + 1) * Φ C.1)) +
         (plaquetteTrans (transversePairNeg C c₀ μ hμ)
            (fun C' ↦ f (x₀ + a ^ (p + 1) * Φ C'.1)) C -
          f (x₀ + a ^ (p + 1) * Φ C.1))) / (a ^ (p + 1) : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
  have hslope : ∀ w : ℝ, Filter.Tendsto (fun t : ℝ ↦ (f (x₀ + t * w) - f x₀) / (t : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((w : ℂ) * f')) := by
    intro w
    by_cases hw : w = 0
    · subst hw
      have hfn : (fun t : ℝ ↦ (f (x₀ + t * 0) - f x₀) / (t : ℂ)) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp
      rw [hfn, Complex.ofReal_zero, zero_mul]
      exact tendsto_const_nhds
    · have ht : Filter.Tendsto (fun t : ℝ ↦ x₀ + t * w) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhdsWithin x₀ {x₀}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : Continuous (fun t : ℝ ↦ x₀ + t * w) :=
            continuous_const.add (continuous_id.mul continuous_const)
          have ht0 : Filter.Tendsto (fun t : ℝ ↦ x₀ + t * w) (nhds 0) (nhds x₀) := by
            simpa using hcont.tendsto 0
          exact ht0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact fun heq ↦ mul_ne_zero ht hw (by linarith)
      have h1_sl := (tendsto_const_nhds (x := (w : ℂ))).mul
        ((hasDerivAt_iff_tendsto_slope.mp hf).comp ht)
      refine h1_sl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change (w : ℂ) * (slope f x₀ (x₀ + t * w)) = _
      rw [slope_def_module, add_sub_cancel_left]
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr ht, Complex.ofReal_ne_zero.mpr hw]
  have hpow : Filter.Tendsto (fun a : ℝ ↦ a ^ (p + 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht0 : Filter.Tendsto (fun a : ℝ ↦ a ^ (p + 1)) (nhds 0) (nhds 0) := by
        simpa using (continuous_pow (p + 1)).tendsto (0 : ℝ)
      exact ht0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact pow_ne_zero (p + 1) ha
  let Φc : (HypercubicCell D L p → ℤ) →+ ℂ :=
    { toFun := fun D' ↦ (Φ D' : ℂ)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hcancel := (transversePlaquettePair_linear_cancel hL Φc C c₀ hc₀ μ hμ h1 h2
    (by simp [Φc, hΦ])).2.2.2
  have hsum_add : Φ (C.1 + (transversePairPos C c₀ μ hμ).toChain) +
      Φ (C.1 + (transversePairNeg C c₀ μ hμ).toChain) - 2 * Φ C.1 = 0 := by
    rw [plaquetteTrans_apply, dite_eq_left h1, plaquetteTrans_apply, dite_eq_left h2] at hcancel
    have hre := congrArg Complex.re hcancel
    simp only [Φc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hlim := ((hslope (Φ (C.1 + (transversePairPos C c₀ μ hμ).toChain))).add
    (hslope (Φ (C.1 + (transversePairNeg C c₀ μ hμ).toChain)))).sub
    ((tendsto_const_nhds (x := (2 : ℂ))).mul (hslope (Φ C.1)))
  have hzero : ((Φ (C.1 + (transversePairPos C c₀ μ hμ).toChain) : ℂ) * f' +
      (Φ (C.1 + (transversePairNeg C c₀ μ hμ).toChain) : ℂ) * f') -
      (2 : ℂ) * ((Φ C.1 : ℂ) * f') = 0 := by
    have hz : ((Φ (C.1 + (transversePairPos C c₀ μ hμ).toChain) : ℂ) +
        (Φ (C.1 + (transversePairNeg C c₀ μ hμ).toChain) : ℂ) - 2 * (Φ C.1 : ℂ)) = 0 := by
      exact_mod_cast hsum_add
    linear_combination f' * hz
  rw [hzero] at hlim
  refine (hlim.comp hpow).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a _
  rw [plaquetteTrans_apply, dite_eq_left h1, plaquetteTrans_apply, dite_eq_left h2]
  simp only [Function.comp_apply, Complex.ofReal_pow]
  ring

/-- Second-order surviving `O(a^{2(p+1)})` term of the opposite-side transverse-neighbor
plaquette pair for twice-differentiable nonlinear functionals `f (x₀ + a^(p+1) * Φ C)` under local
translation invariance `Φ (plaquette c₁⁺) = Φ (plaquette c₁⁻)`
(Section 3.2, `arXiv_ver1.tex:906-918`). -/
theorem transversePlaquettePair_nonlinear_secondOrder_tendsto {D L p : ℕ} [NeZero L]
    (hL : 2 ≤ L) (Φ : (HypercubicCell D L p → ℤ) →+ ℝ) {f g : ℝ → ℂ} {x₀ : ℝ} {f'' : ℂ}
    {r : ℝ} (hr : 0 < r) (hf : ∀ y ∈ Metric.ball x₀ r, HasDerivAt f (g y) y)
    (hg : HasDerivAt g f'' x₀) (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (hc₀ : C.1 c₀ ≠ 0) (μ : Fin D) (hμ : μ ∉ c₀.dirs)
    (h1 : IsSelfAvoidingSurface (C.1 + (transversePairPos C c₀ μ hμ).toChain))
    (h2 : IsSelfAvoidingSurface (C.1 + (transversePairNeg C c₀ μ hμ).toChain))
    (hΦ : Φ (plaquette (transverseCofacePos c₀ μ hμ)) =
      Φ (plaquette (transverseCofaceNeg c₀ μ hμ))) :
    Filter.Tendsto (fun a : ℝ ↦
        ((plaquetteTrans (transversePairPos C c₀ μ hμ)
            (fun C' ↦ f (x₀ + a ^ (p + 1) * Φ C'.1)) C -
          f (x₀ + a ^ (p + 1) * Φ C.1)) +
         (plaquetteTrans (transversePairNeg C c₀ μ hμ)
            (fun C' ↦ f (x₀ + a ^ (p + 1) * Φ C'.1)) C -
          f (x₀ + a ^ (p + 1) * Φ C.1))) / (a ^ (2 * (p + 1)) : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (((Φ (plaquette (transverseCofacePos c₀ μ hμ)) : ℂ) ^ 2) * f'')) := by
  have hpow : Filter.Tendsto (fun a : ℝ ↦ a ^ (p + 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht0 : Filter.Tendsto (fun a : ℝ ↦ a ^ (p + 1)) (nhds 0) (nhds 0) := by
        simpa using (continuous_pow (p + 1)).tendsto (0 : ℝ)
      exact ht0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact pow_ne_zero (p + 1) ha
  let Φc : (HypercubicCell D L p → ℤ) →+ ℂ :=
    { toFun := fun D' ↦ (Φ D' : ℂ)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hcancel := (transversePlaquettePair_linear_cancel hL Φc C c₀ hc₀ μ hμ h1 h2
    (by simp [Φc, hΦ])).2.2.2
  rw [plaquetteTrans_apply, dite_eq_left h1, plaquetteTrans_apply, dite_eq_left h2] at hcancel
  have hsum_add : Φ (transversePairPos C c₀ μ hμ).toChain +
      Φ (transversePairNeg C c₀ μ hμ).toChain = 0 := by
    have hre := congrArg Complex.re hcancel
    simp only [Φc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.zero_re, map_add] at hre
    linarith
  have hneg_pair : Φ (transversePairNeg C c₀ μ hμ).toChain =
      -Φ (transversePairPos C c₀ μ hμ).toChain := by linarith
  have hsq_pos : (Φ (transversePairPos C c₀ μ hμ).toChain) ^ 2 =
      (Φ (plaquette (transverseCofacePos c₀ μ hμ))) ^ 2 := by
    rw [transversePairPos_def]
    by_cases hc : C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀ <;>
      simp [hc, OrientedPlaquette.toChain_true, OrientedPlaquette.toChain_false]
  let w : ℝ := Φ (transversePairPos C c₀ μ hμ).toChain
  have hlim := ((secondOrder_taylor_tendsto hr hf hg (Φ C.1 + w)).add
    (secondOrder_taylor_tendsto hr hf hg (Φ C.1 - w))).sub
    ((tendsto_const_nhds (x := (2 : ℂ))).mul (secondOrder_taylor_tendsto hr hf hg (Φ C.1)))
  have hrhs : ((((Φ C.1 + w) ^ 2 / 2 : ℝ) : ℂ) * f'' +
      (((Φ C.1 - w) ^ 2 / 2 : ℝ) : ℂ) * f'') -
      (2 : ℂ) * (((Φ C.1 ^ 2 / 2 : ℝ) : ℂ) * f'') =
      ((Φ (plaquette (transverseCofacePos c₀ μ hμ)) : ℂ) ^ 2) * f'' := by
    have hcoeff : ((Φ C.1 + w) ^ 2 / 2 + (Φ C.1 - w) ^ 2 / 2 - 2 * (Φ C.1 ^ 2 / 2) : ℝ) =
        (Φ (plaquette (transverseCofacePos c₀ μ hμ))) ^ 2 := by
      rw [← hsq_pos]; dsimp only [w]; ring
    have hc : (((Φ C.1 + w) ^ 2 / 2 : ℝ) : ℂ) + (((Φ C.1 - w) ^ 2 / 2 : ℝ) : ℂ) -
        (2 : ℂ) * (((Φ C.1 ^ 2 / 2 : ℝ) : ℂ)) =
        ((Φ (plaquette (transverseCofacePos c₀ μ hμ)) : ℂ) ^ 2) := by
      exact_mod_cast hcoeff
    linear_combination f'' * hc
  rw [hrhs] at hlim
  refine (hlim.comp hpow).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha_ne : a ≠ 0 := by simpa using ha
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
  rw [plaquetteTrans_apply, dite_eq_left h1, plaquetteTrans_apply, dite_eq_left h2]
  simp only [Function.comp_apply, map_add, hneg_pair, ← sub_eq_add_neg, w]
  rw [show (a : ℂ) ^ (2 * (p + 1)) = ((a ^ (p + 1) : ℝ) : ℂ) ^ 2 by
    push_cast; rw [← pow_mul, mul_comm (p + 1) 2]]
  push_cast
  have hap : ((a : ℂ) ^ (p + 1)) ≠ 0 := pow_ne_zero (p + 1) hac
  field_simp [hap]
  ring

end NonlinearAreaDerivative

-- Suppress `defsWithUnderscore` triggered by the underscore in `Papers.arxiv_2507_06555`.
attribute [nolint defsWithUnderscore]
  realGroupFourier multiHsDualPotential PrimalFourierMode DualFourierMode
  primalCircleChar dualCircleChar multiHsPartitionFun gaugedMultiHsPartitionFun

end Papers.arxiv_2507_06555
