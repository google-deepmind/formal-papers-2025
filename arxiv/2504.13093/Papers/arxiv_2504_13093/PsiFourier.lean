module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Lazar, "A lattice point counting
   approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$",
   arXiv:2504.13093v2, https://arxiv.org/abs/2504.13093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BallFourier
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2504_13093.UnimodularTransform

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Fourier Transforms of the Annulus–Box Factors $\psi_{jk}^{(\delta)}$

Formalization under standard Lean axioms of Section 3.3 (Lemma `\ref{fourier}` and Proposition
`\ref{fourierprop}`), the multidimensional Fourier profile of Theorem `\ref{maind}`, and the
prefactor and global-maximum bounds of Sections 4.2–4.3 of Youssef Lazar's preprint
`arXiv:2504.13093v2` (*"A lattice point counting approach for the study of the number of
self-avoiding walks on $\mathbb{Z}^{d}$"*), generalized across arbitrary dimension $d \ge 2$,
walk length $n$, and dilation parameter $0 \le \delta < 1/2$.

## Main declarations

- `inner_eq_sum_sigmaSlice`, `fourierIntegral_boxIndicator`: slice decomposition of the inner
  product on `EuclideanLatticeConfig d n` and the $d$-dimensional symmetric box indicator Fourier
  transform $\prod_{a} 2 r \mathrm{sinc}(2\pi r \eta_a)$.
- `upperIndex`, `shiftedFreq`, `ballBoxFactor`, `closedBallBoxFactor`, `ballBoxFourierFormula`,
  `ballBoxFourierFormula_zero_left`, `ballBoxFourierFormula_succ_left`,
  `fourierIntegral_ballBoxFactor`, `fourierIntegral_closedBallBoxFactor`: ball–box indicator
  products and their exact Fourier transforms for arbitrary $d \ge 2$, $R > 0$, box radii
  $r_l \ge 0$, and $0 \le j < k \le n$ (Lemma `\ref{fourier}`).
- `psiFourierFormula`, `psiFactor_eq_closedBallBoxFactor_sub_ballBoxFactor`,
  `fourierIntegral_psiFactor`, `psiFourierFormula_zero_left`, `psiFourierFormula_succ_left`,
  `fourierIntegral_psiFactor_two`, `fourierIntegral_psiFactor_two_zero`,
  `fourierIntegral_psiFactor_of_ne_zero`, `fourierIntegral_psiFactor_at_zero`: exact Fourier
  transform of `psiFactor d n δ j k` (Proposition `\ref{fourierprop}` and Theorem `\ref{maind}`
  profile), with explicit $j = 0$, $j \ge 1$, $d = 2$, $\delta = 0$, nonzero-frequency, and
  origin evaluations.
- `prod_two_mul_box_width_eq_factorial`, `abs_sinc_le_one`, `norm_ballIndicatorFourier_le_zero`,
  `abs_besselJ_one_div_le_half`, `tendsto_besselJ_one_div_zero`, `isBigO_sinc_one`,
  `isBigO_besselJ_one_div_one`, `norm_fourierIntegral_psiFactor_le_zero`: Section 4.2 factorial
  prefactor identity, Section 4.3 $O(1)$ bounds and origin limit for $\mathrm{sinc}$ and
  $J_1(t)/t$, and global-maximum bounds at $\xi = 0$.

## Source correspondence

- **Section 3.3 (Lemma `\ref{fourier}`)**: `ballBoxFactor`, `closedBallBoxFactor`,
  `ballBoxFourierFormula`, `ballBoxFourierFormula_zero_left`, `ballBoxFourierFormula_succ_left`,
  `fourierIntegral_ballBoxFactor`, `fourierIntegral_closedBallBoxFactor`.
- **Section 3.3 (Proposition `\ref{fourierprop}`) & Section 1.3 (Theorem `\ref{maind}`)**:
  `psiFourierFormula`, `psiFactor_eq_closedBallBoxFactor_sub_ballBoxFactor`,
  `fourierIntegral_psiFactor`, `psiFourierFormula_zero_left`, `psiFourierFormula_succ_left`,
  `fourierIntegral_psiFactor_two`, `fourierIntegral_psiFactor_two_zero`,
  `fourierIntegral_psiFactor_of_ne_zero`, `fourierIntegral_psiFactor_at_zero`.
- **Sections 4.2–4.3 (Prefactor factorization and global-maximum / $O(1)$ bounds)**:
  `prod_two_mul_box_width_eq_factorial`, `abs_sinc_le_one`, `norm_ballIndicatorFourier_le_zero`,
  `abs_besselJ_one_div_le_half`, `tendsto_besselJ_one_div_zero`, `isBigO_sinc_one`,
  `isBigO_besselJ_one_div_one`, `norm_fourierIntegral_psiFactor_le_zero`.

## Formalization Notes

- In Section 3.3 of `arXiv:2504.13093v2` (Lemma `\ref{fourier}`, Proposition `\ref{fourierprop}`,
  and Section 4.2), the factor $2^d$ per box $[-l, l]^d$ is omitted, yielding $l^2$ instead of
  $4 l^2$ for $d = 2$ (and $(n!)^2 / k^2$ instead of $4^{n-1} (n!)^2 / k^2$), and the displayed
  formula writes a shifted $j^2 \mathrm{sinc}(2\pi j (\xi_j + \xi_k))\cdots$ factor even at
  $j = 0$, where no $\sigma_0$ integration variable or frequency shift exists.
- In Theorem `\ref{maind}` of `arXiv:2504.13093v2`, the general-$d$ radial factor omits the
  exponent $d/2$ on the ball radii $k - j$ and $1/2$ and keeps $l^2$ in place of $(2 l)^d$; the
  exact $R^{d/2}$ and $(2 l)^d$ factors appear in `fourierIntegral_psiFactor_of_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13093

open Filter MeasureTheory Metric Set Topology
open scoped FourierTransform Real RealInnerProductSpace

/-! ### Part 1: Slice Decomposition and $d$-Dimensional Box Fourier Transform -/

/-- The Euclidean inner product on `EuclideanLatticeConfig d n` splits as the sum of inner
products across the `n` coordinate slices `sigmaSlice`. -/
theorem inner_eq_sum_sigmaSlice {d n : ℕ} (σ ξ : EuclideanLatticeConfig d n) :
    ⟪σ, ξ⟫ = ∑ l : Fin n, ⟪sigmaSlice σ l, sigmaSlice ξ l⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sigmaSlice_apply]
  rw [Fintype.sum_prod_type_right]

private lemma fourierChar_sum_smul_prod {ι : Type*} [Fintype ι] (x : ι → ℝ) (z : ι → ℂ) :
    𝐞 (∑ i : ι, x i) • (∏ i : ι, z i) = ∏ i : ι, 𝐞 (x i) • z i := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul]
    simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul] at ih ⊢
    rw [← ih]; ring

/-- **Fourier transform of a $d$-dimensional symmetric box indicator**: for `r ≥ 0` and
`η : EuclideanSpace ℝ (Fin d)`,
`𝓕 (fun v ↦ ∏ a, indicator [-r, r] 1 (v a)) η = ∏ a, 2 * r * Real.sinc (2 * π * r * η a)`. -/
theorem fourierIntegral_boxIndicator (d : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (η : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∏ a : Fin d, (Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℂ)) (v a)) η =
      ∏ a : Fin d, ((2 * r * Real.sinc (2 * Real.pi * r * η a) : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let g : (Fin d → ℝ) → ℂ := fun w ↦
    ∏ a : Fin d, 𝐞 (-⟪w a, η a⟫) • (Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℂ)) (w a)
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin d),
      𝐞 (-⟪v, η⟫) • ∏ a : Fin d, (Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℂ)) (v a) =
        g ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v) := fun v ↦ by
    dsimp only [g, MeasurableEquiv.toLp_symm_apply]
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib, fourierChar_sum_smul_prod]
  simp_rw [hcomp]
  rw [hmp.integral_comp' g]
  dsimp only [g]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (a : Fin d) (x : ℝ) ↦
      𝐞 (-⟪x, η a⟫) • (Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℂ)) x)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Real.fourier_eq, MeasureTheory.fourierIntegral_indicator_Icc_eq_sinc hr]

/-! ### Part 2: Coordinate Splitting, Shear, and Lemma `\ref{fourier}` -/

private def sliceCoordEquiv (d n : ℕ) (k' : Fin n) :
    {p : Fin d × Fin n // p.2 = k'} ≃ Fin d where
  toFun p := p.1.1
  invFun a := ⟨(a, k'), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl

private def splitConfigEquiv (d n : ℕ) (k' : Fin n) :
    EuclideanLatticeConfig d n ≃ᵐ
      EuclideanSpace ℝ (Fin d) × ({p : Fin d × Fin n // p.2 ≠ k'} → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin d × Fin n → ℝ)).symm.trans
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d × Fin n ↦ ℝ) (fun p ↦ p.2 = k')).trans
      (MeasurableEquiv.prodCongr
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (sliceCoordEquiv d n k')).trans
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
        (MeasurableEquiv.refl _)))

private lemma volume_preserving_splitConfigEquiv (d n : ℕ) (k' : Fin n) :
    MeasurePreserving (splitConfigEquiv d n k') volume volume := by
  have h1 := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d × Fin n ↦ ℝ)
    (fun p ↦ p.2 = k')).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d × Fin n))
  have h2 := (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) (sliceCoordEquiv d n k'))).prod
    (MeasurePreserving.id (volume : Measure ({p : Fin d × Fin n // p.2 ≠ k'} → ℝ))))
  rw [Measure.volume_eq_prod] at h1 ⊢
  exact h2.comp h1

private lemma splitConfigEquiv_symm_self {d n : ℕ} (k' : Fin n)
    (v : EuclideanSpace ℝ (Fin d)) (rest : {p : Fin d × Fin n // p.2 ≠ k'} → ℝ) (a : Fin d) :
    (splitConfigEquiv d n k').symm (v, rest) (a, k') = v a := by
  simp [splitConfigEquiv, sliceCoordEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.piCongrLeft]

private lemma splitConfigEquiv_symm_of_ne {d n : ℕ} (k' : Fin n)
    (v : EuclideanSpace ℝ (Fin d)) (rest : {p : Fin d × Fin n // p.2 ≠ k'} → ℝ)
    {p : Fin d × Fin n} (hp : p.2 ≠ k') :
    (splitConfigEquiv d n k').symm (v, rest) p = rest ⟨p, hp⟩ := by
  simp [splitConfigEquiv, MeasurableEquiv.prodCongr, hp]

private def shearEquiv {d : ℕ} {β : Type*} [MeasurableSpace β]
    (u : β → EuclideanSpace ℝ (Fin d)) (hu : Measurable u) :
    EuclideanSpace ℝ (Fin d) × β ≃ᵐ EuclideanSpace ℝ (Fin d) × β where
  toFun p := (p.1 + u p.2, p.2)
  invFun p := (p.1 - u p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (measurable_fst.add (hu.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (hu.comp measurable_snd)).prodMk measurable_snd

private lemma volume_preserving_shear {d : ℕ} {β : Type*} [MeasureSpace β]
    [SigmaFinite (volume : Measure β)]
    (u : β → EuclideanSpace ℝ (Fin d)) (hu : Measurable u) :
    MeasurePreserving (shearEquiv u hu) volume volume := by
  refine ⟨(shearEquiv u hu).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (shearEquiv u hu).measurable hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((shearEquiv u hu).measurable hA), Measure.prod_apply_symm hA]
  exact lintegral_congr fun y ↦ measure_preimage_add_right volume (u y) ((fun x ↦ (x, y)) ⁻¹' A)

/-- Predecessor in `Fin n` of the upper index `k : Fin (n + 1)` when `j < k`. -/
def upperIndex {n : ℕ} {j k : Fin (n + 1)} (hjk : j < k) : Fin n :=
  k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hjk))

/-- Successor of `upperIndex hjk` recovers `k`. -/
@[simp, grind =]
theorem succ_upperIndex {n : ℕ} {j k : Fin (n + 1)} (hjk : j < k) :
    (upperIndex hjk).succ = k :=
  Fin.succ_pred k _

/-- For `k = k'.succ`, `upperIndex hjk` equals `k'`. -/
@[simp, grind =]
theorem upperIndex_succ {n : ℕ} (j : Fin (n + 1)) (k' : Fin n) (hjk : j < k'.succ) :
    upperIndex hjk = k' :=
  Fin.pred_succ k'

/-- Frequency coordinate shifted by `ξ (a, k')` at slice `l` whenever `j = l.succ` (and unchanged
when `j = 0` or `j ≠ l.succ`). -/
def shiftedFreq {d n : ℕ} (j : Fin (n + 1)) (k' : Fin n)
    (ξ : EuclideanLatticeConfig d n) (l : Fin n) (a : Fin d) : ℝ :=
  if j = l.succ then ξ (a, l) + ξ (a, k') else ξ (a, l)

/-- When `j = 0`, `shiftedFreq` has no shift: `shiftedFreq 0 k' ξ l a = ξ (a, l)`. -/
@[simp, grind =]
theorem shiftedFreq_zero {d n : ℕ} (k' : Fin n) (ξ : EuclideanLatticeConfig d n)
    (l : Fin n) (a : Fin d) :
    shiftedFreq 0 k' ξ l a = ξ (a, l) := by
  simp [shiftedFreq, (Fin.succ_ne_zero l).symm]

/-- At `j = j'.succ` and `l = j'`, `shiftedFreq` adds `ξ (a, k')`. -/
@[simp, grind =]
theorem shiftedFreq_succ_self {d n : ℕ} (j' k' : Fin n) (ξ : EuclideanLatticeConfig d n)
    (a : Fin d) :
    shiftedFreq j'.succ k' ξ j' a = ξ (a, j') + ξ (a, k') := by
  simp [shiftedFreq]

/-- At `j = j'.succ` and `l ≠ j'`, `shiftedFreq` is unshifted. -/
theorem shiftedFreq_succ_of_ne {d n : ℕ} {j' l : Fin n} (hl : l ≠ j') (k' : Fin n)
    (ξ : EuclideanLatticeConfig d n) (a : Fin d) :
    shiftedFreq j'.succ k' ξ l a = ξ (a, l) := by
  simp [shiftedFreq, Fin.succ_inj, hl.symm]

/-- At the zero frequency `ξ = 0`, `shiftedFreq` vanishes identically. -/
@[simp, grind =]
theorem shiftedFreq_apply_zero {d n : ℕ} (j : Fin (n + 1)) (k' : Fin n)
    (l : Fin n) (a : Fin d) :
    shiftedFreq j k' (0 : EuclideanLatticeConfig d n) l a = 0 := by
  simp [shiftedFreq]

private lemma prod_ite_succ_double_eq_subtype {d n : ℕ} {k : Fin (n + 1)} {k' : Fin n}
    (hk' : k'.succ = k) (f : Fin d × Fin n → ℂ) :
    (∏ l : Fin n, if l.succ = k then 1 else ∏ a : Fin d, f (a, l)) =
      ∏ p : {p : Fin d × Fin n // p.2 ≠ k'}, f p.1 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k'), ite_eq_left hk', one_mul]
  have h1 : (∏ l ∈ Finset.univ.erase k', if l.succ = k then 1 else ∏ a : Fin d, f (a, l)) =
      ∏ l ∈ Finset.univ.erase k', ∏ a : Fin d, f (a, l) :=
    Finset.prod_congr rfl fun l hl ↦ ite_eq_right fun h ↦
      (Finset.mem_erase.mp hl).1 (Fin.succ_inj.mp (h.trans hk'.symm))
  rw [h1, Finset.prod_comm, ← Finset.prod_product']
  refine Finset.prod_bij (fun p hp ↦ ⟨p, (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun p _ ↦ ⟨p.1, Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩, rfl⟩) fun _ _ ↦ rfl

private lemma fourierIntegral_radialBoxFactor (d n : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (radius : Fin n → ℝ) (hradius : ∀ l, 0 ≤ radius l)
    {j k : Fin (n + 1)} (hjk : j < k) (ξ : EuclideanLatticeConfig d n) :
    𝓕 (fun σ : EuclideanLatticeConfig d n ↦
        S.indicator (fun _ ↦ (1 : ℂ)) (sigmaVec σ k - sigmaVec σ j) *
          ∏ l : Fin n, if l.succ = k then 1 else
            ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ))
              (σ (a, l))) ξ =
      (∏ l : Fin n, if l.succ = k then 1 else
        ∏ a : Fin d, ((2 * radius l *
          Real.sinc (2 * Real.pi * radius l * shiftedFreq j (upperIndex hjk) ξ l a) : ℝ) : ℂ)) *
        𝓕 (S.indicator (fun _ ↦ (1 : ℂ))) (sigmaSlice ξ (upperIndex hjk)) := by
  let k' : Fin n := upperIndex hjk
  let u : ({p : Fin d × Fin n // p.2 ≠ k'} → ℝ) → EuclideanSpace ℝ (Fin d) := fun rest ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun a ↦
      if hj0 : j = 0 then 0
      else rest ⟨(a, j.pred hj0), fun h ↦ by
        have h' : j.pred hj0 = k' := h
        exact ne_of_lt hjk (by rw [← Fin.succ_pred j hj0, h', succ_upperIndex])⟩
  have hu : Measurable u := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun a ↦ ?_)
    by_cases hj0 : j = 0
    · simp [hj0]
    · have hj' : j.pred hj0 ≠ k' := fun h ↦
        ne_of_lt hjk (by rw [← Fin.succ_pred j hj0, h, succ_upperIndex])
      simpa [hj0] using (measurable_pi_apply (⟨(a, j.pred hj0), hj'⟩ :
        {p : Fin d × Fin n // p.2 ≠ k'}))
  let Φ : EuclideanSpace ℝ (Fin d) × ({p : Fin d × Fin n // p.2 ≠ k'} → ℝ) ≃ᵐ
      EuclideanLatticeConfig d n := (shearEquiv u hu).trans (splitConfigEquiv d n k').symm
  have hmp_Φ : MeasurePreserving Φ volume volume :=
    (volume_preserving_splitConfigEquiv d n k').symm.comp (volume_preserving_shear u hu)
  rw [Real.fourier_eq, ← hmp_Φ.integral_comp' (fun σ : EuclideanLatticeConfig d n ↦
    𝐞 (-⟪σ, ξ⟫) • (S.indicator (fun _ ↦ (1 : ℂ)) (sigmaVec σ k - sigmaVec σ j) *
      ∏ l : Fin n, if l.succ = k then 1 else
        ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ)) (σ (a, l))))]
  have hfactor : ∀ q : EuclideanSpace ℝ (Fin d) × ({p : Fin d × Fin n // p.2 ≠ k'} → ℝ),
      𝐞 (-⟪Φ q, ξ⟫) • (S.indicator (fun _ ↦ (1 : ℂ)) (sigmaVec (Φ q) k - sigmaVec (Φ q) j) *
        ∏ l : Fin n, if l.succ = k then 1 else
          ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ))
            (Φ q (a, l))) =
        (𝐞 (-⟪q.1, sigmaSlice ξ k'⟫) • S.indicator (fun _ ↦ (1 : ℂ)) q.1) *
          ∏ p : {p : Fin d × Fin n // p.2 ≠ k'},
            𝐞 (-⟪q.2 p, shiftedFreq j k' ξ p.1.2 p.1.1⟫) •
              (Set.Icc (-(radius p.1.2)) (radius p.1.2)).indicator (fun _ ↦ (1 : ℂ)) (q.2 p) := by
    rintro ⟨τ, rest⟩
    have hself : ∀ a : Fin d, Φ (τ, rest) (a, k') = τ a + u rest a := fun a ↦
      splitConfigEquiv_symm_self k' (τ + u rest) rest a
    have hne : ∀ {p : Fin d × Fin n} (hp : p.2 ≠ k'), Φ (τ, rest) p = rest ⟨p, hp⟩ := fun hp ↦
      splitConfigEquiv_symm_of_ne k' (τ + u rest) rest hp
    have hdiff : sigmaVec (Φ (τ, rest)) k - sigmaVec (Φ (τ, rest)) j = τ := by
      ext a
      have hvk : sigmaVec (Φ (τ, rest)) k a = τ a + u rest a := by
        rw [← succ_upperIndex hjk, sigmaVec_succ, sigmaSlice_apply]; exact hself a
      have hvj : sigmaVec (Φ (τ, rest)) j a = u rest a := by
        by_cases hj0 : j = 0
        · simp [u, hj0]
        · have hj' : j.pred hj0 ≠ k' := fun h ↦
            ne_of_lt hjk (by rw [← Fin.succ_pred j hj0, h, succ_upperIndex])
          conv_lhs => rw [← Fin.succ_pred j hj0]
          rw [sigmaVec_succ, sigmaSlice_apply, hne hj']; simp [u, hj0]
      simp [hvk, hvj]
    have hbox : (∏ l : Fin n, if l.succ = k then 1 else
        ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ))
          (Φ (τ, rest) (a, l))) =
        ∏ p : {p : Fin d × Fin n // p.2 ≠ k'},
          (Set.Icc (-(radius p.1.2)) (radius p.1.2)).indicator (fun _ ↦ (1 : ℂ)) (rest p) := by
      rw [prod_ite_succ_double_eq_subtype (succ_upperIndex hjk)
        (f := fun p : Fin d × Fin n ↦
          (Set.Icc (-(radius p.2)) (radius p.2)).indicator (fun _ ↦ (1 : ℂ)) (Φ (τ, rest) p))]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [hne p.2]
    have hinner : ⟪Φ (τ, rest), ξ⟫ =
        ⟪τ, sigmaSlice ξ k'⟫ +
          ∑ p : {p : Fin d × Fin n // p.2 ≠ k'}, ⟪rest p, shiftedFreq j k' ξ p.1.2 p.1.1⟫ := by
      rw [inner_eq_sum_sigmaSlice, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k')]
      have hk_in : ⟪sigmaSlice (Φ (τ, rest)) k', sigmaSlice ξ k'⟫ =
          ⟪τ, sigmaSlice ξ k'⟫ + ⟪u rest, sigmaSlice ξ k'⟫ := by
        rw [show sigmaSlice (Φ (τ, rest)) k' = τ + u rest from by ext a; exact hself a,
          inner_add_left]
      have hrest_in : (∑ l ∈ Finset.univ.erase k', ⟪sigmaSlice (Φ (τ, rest)) l, sigmaSlice ξ l⟫) =
          ∑ p : {p : Fin d × Fin n // p.2 ≠ k'}, ⟪rest p, ξ p.1⟫ := by
        simp_rw [PiLp.inner_apply, sigmaSlice_apply]
        rw [Finset.sum_comm, ← Finset.sum_product']
        refine Finset.sum_bij
          (fun p hp ↦ ⟨p, (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun p _ ↦ ⟨p.1, Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩, rfl⟩)
          fun p hp ↦ by rw [hne (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1]
      rw [hk_in, hrest_in, add_assoc]
      congr 1
      by_cases hj0 : j = 0
      · subst hj0
        have hu0 : u rest = 0 := by ext a; simp [u]
        rw [hu0, inner_zero_left, zero_add]
        exact Finset.sum_congr rfl fun p _ ↦ by simp
      · have hj' : j.pred hj0 ≠ k' := fun h ↦
          ne_of_lt hjk (by rw [← Fin.succ_pred j hj0, h, succ_upperIndex])
        have hterm : ∀ p : {p : Fin d × Fin n // p.2 ≠ k'},
            ⟪rest p, shiftedFreq j k' ξ p.1.2 p.1.1⟫ =
              ⟪rest p, ξ p.1⟫ +
                if p.1.2 = j.pred hj0 then ⟪rest p, ξ (p.1.1, k')⟫ else 0 := fun p ↦ by
          by_cases hpl : p.1.2 = j.pred hj0
          · have hj_eq : j = p.1.2.succ := by rw [hpl, Fin.succ_pred]
            rw [shiftedFreq, ite_eq_left hj_eq, inner_add_right, ite_eq_left hpl]
          · have hj_ne : j ≠ p.1.2.succ := fun h ↦ hpl (by
              rw [← Fin.succ_inj, Fin.succ_pred, h])
            rw [shiftedFreq, ite_eq_right hj_ne, ite_eq_right hpl, add_zero]
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        rw [PiLp.inner_apply, ← Finset.sum_filter]
        refine Finset.sum_bij (fun a _ ↦ ⟨(a, j.pred hj0), hj'⟩)
          (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h ↦ congrArg (fun p : {p : Fin d × Fin n // p.2 ≠ k'} ↦ p.1.1) h)
          (fun p hp ↦ ⟨p.1.1, Finset.mem_univ _,
            Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp hp).2.symm)⟩)
          fun a _ ↦ by simp [u, hj0]
    rw [hdiff, hbox, hinner, neg_add, AddChar.map_add_eq_mul, ← Finset.sum_neg_distrib]
    dsimp only
    rw [← fourierChar_sum_smul_prod]
    simp only [Circle.smul_def, Circle.coe_mul, smul_eq_mul]; ring
  simp_rw [hfactor]
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul
      (f := fun τ : EuclideanSpace ℝ (Fin d) ↦
        𝐞 (-⟪τ, sigmaSlice ξ k'⟫) • S.indicator (fun _ ↦ (1 : ℂ)) τ)
      (g := fun rest : {p : Fin d × Fin n // p.2 ≠ k'} → ℝ ↦
        ∏ p : {p : Fin d × Fin n // p.2 ≠ k'},
          𝐞 (-⟪rest p, shiftedFreq j k' ξ p.1.2 p.1.1⟫) •
            (Set.Icc (-(radius p.1.2)) (radius p.1.2)).indicator (fun _ ↦ (1 : ℂ)) (rest p)),
    mul_comm,
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (p : {p : Fin d × Fin n // p.2 ≠ k'}) (x : ℝ) ↦
        𝐞 (-⟪x, shiftedFreq j k' ξ p.1.2 p.1.1⟫) •
          (Set.Icc (-(radius p.1.2)) (radius p.1.2)).indicator (fun _ ↦ (1 : ℂ)) x)]
  congr 1
  rw [prod_ite_succ_double_eq_subtype (succ_upperIndex hjk)
    (f := fun p : Fin d × Fin n ↦
      ((2 * radius p.2 * Real.sinc (2 * Real.pi * radius p.2 *
        shiftedFreq j k' ξ p.2 p.1) : ℝ) : ℂ))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Real.fourier_eq, MeasureTheory.fourierIntegral_indicator_Icc_eq_sinc (hradius p.1.2)]

/-- Open-ball and symmetric-box product factor appearing in Lemma `\ref{fourier}` for radius `R`
and box half-widths `radius : Fin n → ℝ`. -/
noncomputable def ballBoxFactor (d n : ℕ) (R : ℝ) (radius : Fin n → ℝ)
    (j k : Fin (n + 1)) (σ : EuclideanLatticeConfig d n) : ℂ :=
  if j < k then
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℂ))
      (sigmaVec σ k - sigmaVec σ j) *
    ∏ l : Fin n, if l.succ = k then 1 else
      ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ)) (σ (a, l))
  else 1

/-- Definitional unfolding lemma for `ballBoxFactor`. -/
theorem ballBoxFactor_def (d n : ℕ) (R : ℝ) (radius : Fin n → ℝ)
    (j k : Fin (n + 1)) (σ : EuclideanLatticeConfig d n) :
    ballBoxFactor d n R radius j k σ =
      if j < k then
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℂ))
          (sigmaVec σ k - sigmaVec σ j) *
        ∏ l : Fin n, if l.succ = k then 1 else
          ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ)) (σ (a, l))
      else 1 :=
  rfl

/-- Closed-ball and symmetric-box product factor appearing in Lemma `\ref{fourier}` for radius `R`
and box half-widths `radius : Fin n → ℝ`. -/
noncomputable def closedBallBoxFactor (d n : ℕ) (R : ℝ) (radius : Fin n → ℝ)
    (j k : Fin (n + 1)) (σ : EuclideanLatticeConfig d n) : ℂ :=
  if j < k then
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℂ))
      (sigmaVec σ k - sigmaVec σ j) *
    ∏ l : Fin n, if l.succ = k then 1 else
      ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ)) (σ (a, l))
  else 1

/-- Definitional unfolding lemma for `closedBallBoxFactor`. -/
theorem closedBallBoxFactor_def (d n : ℕ) (R : ℝ) (radius : Fin n → ℝ)
    (j k : Fin (n + 1)) (σ : EuclideanLatticeConfig d n) :
    closedBallBoxFactor d n R radius j k σ =
      if j < k then
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℂ))
          (sigmaVec σ k - sigmaVec σ j) *
        ∏ l : Fin n, if l.succ = k then 1 else
          ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ)) (σ (a, l))
      else 1 :=
  rfl

/-- Closed-form Fourier transform formula for `ballBoxFactor` and `closedBallBoxFactor`
(Lemma `\ref{fourier}`). -/
noncomputable def ballBoxFourierFormula (d n : ℕ) (R : ℝ) (radius : Fin n → ℝ)
    (j k : Fin (n + 1)) (ξ : EuclideanLatticeConfig d n) : ℂ :=
  if hjk : j < k then
    (∏ l : Fin n, if l.succ = k then 1 else
      ∏ a : Fin d, ((2 * radius l *
        Real.sinc (2 * Real.pi * radius l * shiftedFreq j (upperIndex hjk) ξ l a) : ℝ) : ℂ)) *
      MeasureTheory.ballIndicatorFourier d R (sigmaSlice ξ (upperIndex hjk))
  else 0

/-- Definitional unfolding lemma for `ballBoxFourierFormula`. -/
theorem ballBoxFourierFormula_def (d n : ℕ) (R : ℝ) (radius : Fin n → ℝ)
    (j k : Fin (n + 1)) (ξ : EuclideanLatticeConfig d n) :
    ballBoxFourierFormula d n R radius j k ξ =
      if hjk : j < k then
        (∏ l : Fin n, if l.succ = k then 1 else
          ∏ a : Fin d, ((2 * radius l *
            Real.sinc (2 * Real.pi * radius l * shiftedFreq j (upperIndex hjk) ξ l a) : ℝ) : ℂ)) *
          MeasureTheory.ballIndicatorFourier d R (sigmaSlice ξ (upperIndex hjk))
      else 0 :=
  rfl

private lemma prod_shifted_box_succ_left (d n : ℕ) (radius : Fin n → ℝ)
    {j' k' : Fin n} (hjk' : j' < k') (ξ : EuclideanLatticeConfig d n) :
    (∏ l : Fin n, if l.succ = k'.succ then 1 else
      ∏ a : Fin d, ((2 * radius l *
        Real.sinc (2 * Real.pi * radius l * shiftedFreq j'.succ k' ξ l a) : ℝ) : ℂ)) =
      (∏ l : Fin n, if l = k' ∨ l = j' then 1 else
        ∏ a : Fin d, ((2 * radius l *
          Real.sinc (2 * Real.pi * radius l * ξ (a, l)) : ℝ) : ℂ)) *
      (∏ a : Fin d, ((2 * radius j' *
        Real.sinc (2 * Real.pi * radius j' * (ξ (a, j') + ξ (a, k'))) : ℝ) : ℂ)) := by
  have hne : j' ≠ k' := ne_of_lt hjk'
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j'), mul_comm]
  congr 1
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j')]
    simp only [or_true, reduceIte, one_mul]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hlj : l ≠ j' := (Finset.mem_erase.mp hl).1
    simp only [Fin.succ_inj, hlj, or_false]
    split_ifs
    · rfl
    · exact Finset.prod_congr rfl fun a _ ↦ by rw [shiftedFreq_succ_of_ne hlj]
  · simp [Fin.succ_inj, hne]

/-- Explicit `j = 0` form of `ballBoxFourierFormula` (no frequency shift). -/
theorem ballBoxFourierFormula_zero_left (d n : ℕ) (R : ℝ) (radius : Fin n → ℝ)
    (k' : Fin n) (ξ : EuclideanLatticeConfig d n) :
    ballBoxFourierFormula d n R radius 0 k'.succ ξ =
      (∏ l : Fin n, if l = k' then 1 else
        ∏ a : Fin d, ((2 * radius l *
          Real.sinc (2 * Real.pi * radius l * ξ (a, l)) : ℝ) : ℂ)) *
        MeasureTheory.ballIndicatorFourier d R (sigmaSlice ξ k') := by
  have h0k : (0 : Fin (n + 1)) < k'.succ := Fin.succ_pos k'
  simp only [ballBoxFourierFormula, h0k, reduceDIte, upperIndex_succ, shiftedFreq_zero,
    Fin.succ_inj]

/-- Explicit `j = j'.succ` (`1 ≤ j < k`) form of `ballBoxFourierFormula`, separating the shifted
`l = j'` slice factor. -/
theorem ballBoxFourierFormula_succ_left (d n : ℕ) (R : ℝ) (radius : Fin n → ℝ)
    {j' k' : Fin n} (hjk' : j' < k') (ξ : EuclideanLatticeConfig d n) :
    ballBoxFourierFormula d n R radius j'.succ k'.succ ξ =
      (∏ l : Fin n, if l = k' ∨ l = j' then 1 else
        ∏ a : Fin d, ((2 * radius l *
          Real.sinc (2 * Real.pi * radius l * ξ (a, l)) : ℝ) : ℂ)) *
      (∏ a : Fin d, ((2 * radius j' *
        Real.sinc (2 * Real.pi * radius j' * (ξ (a, j') + ξ (a, k'))) : ℝ) : ℂ)) *
        MeasureTheory.ballIndicatorFourier d R (sigmaSlice ξ k') := by
  have hjk : j'.succ < k'.succ := Fin.succ_lt_succ_iff.mpr hjk'
  simp only [ballBoxFourierFormula, hjk, reduceDIte, upperIndex_succ]
  rw [prod_shifted_box_succ_left d n radius hjk' ξ]

/-- **Lemma `\ref{fourier}` (open ball)**: exact Fourier transform of `ballBoxFactor` for
`d ≥ 2`, `R > 0`, `∀ l, 0 ≤ radius l`, and `j < k`. -/
theorem fourierIntegral_ballBoxFactor {d n : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {radius : Fin n → ℝ} (hradius : ∀ l, 0 ≤ radius l)
    {j k : Fin (n + 1)} (hjk : j < k) (ξ : EuclideanLatticeConfig d n) :
    𝓕 (ballBoxFactor d n R radius j k) ξ = ballBoxFourierFormula d n R radius j k ξ := by
  have hfun : ballBoxFactor d n R radius j k = fun σ ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℂ))
        (sigmaVec σ k - sigmaVec σ j) *
      ∏ l : Fin n, if l.succ = k then 1 else
        ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ)) (σ (a, l)) :=
    funext fun σ ↦ by simp [ballBoxFactor, hjk]
  rw [hfun, fourierIntegral_radialBoxFactor d n _ radius hradius hjk ξ,
    MeasureTheory.fourierIntegral_indicator_ball_eq_besselJ hd hR,
    ballBoxFourierFormula, dite_eq_left hjk]

/-- **Lemma `\ref{fourier}` (closed ball)**: exact Fourier transform of `closedBallBoxFactor` for
`d ≥ 2`, `R > 0`, `∀ l, 0 ≤ radius l`, and `j < k`. -/
theorem fourierIntegral_closedBallBoxFactor {d n : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {radius : Fin n → ℝ} (hradius : ∀ l, 0 ≤ radius l)
    {j k : Fin (n + 1)} (hjk : j < k) (ξ : EuclideanLatticeConfig d n) :
    𝓕 (closedBallBoxFactor d n R radius j k) ξ = ballBoxFourierFormula d n R radius j k ξ := by
  have hfun : closedBallBoxFactor d n R radius j k = fun σ ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℂ))
        (sigmaVec σ k - sigmaVec σ j) *
      ∏ l : Fin n, if l.succ = k then 1 else
        ∏ a : Fin d, (Set.Icc (-(radius l)) (radius l)).indicator (fun _ ↦ (1 : ℂ)) (σ (a, l)) :=
    funext fun σ ↦ by simp [closedBallBoxFactor, hjk]
  rw [hfun, fourierIntegral_radialBoxFactor d n _ radius hradius hjk ξ,
    MeasureTheory.fourierIntegral_indicator_closedBall_eq_besselJ hd hR,
    ballBoxFourierFormula, dite_eq_left hjk]

/-! ### Part 3: Proposition `\ref{fourierprop}` and Theorem `\ref{maind}` Profile -/

/-- Closed-form Fourier transform formula for `psiFactor d n δ j k` (Proposition
`\ref{fourierprop}` and Theorem `\ref{maind}`). -/
noncomputable def psiFourierFormula (d n : ℕ) (δ : ℝ)
    (j k : Fin (n + 1)) (ξ : EuclideanLatticeConfig d n) : ℂ :=
  if hjk : j < k then
    (∏ l : Fin n, if l.succ = k then 1 else
      ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
        Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) *
          shiftedFreq j (upperIndex hjk) ξ l a) : ℝ) : ℂ)) *
      (MeasureTheory.ballIndicatorFourier d ((k : ℝ) - j + δ) (sigmaSlice ξ (upperIndex hjk)) -
        MeasureTheory.ballIndicatorFourier d (1 / 2 - δ) (sigmaSlice ξ (upperIndex hjk)))
  else 0

/-- Definitional unfolding lemma for `psiFourierFormula`. -/
theorem psiFourierFormula_def (d n : ℕ) (δ : ℝ)
    (j k : Fin (n + 1)) (ξ : EuclideanLatticeConfig d n) :
    psiFourierFormula d n δ j k ξ =
      if hjk : j < k then
        (∏ l : Fin n, if l.succ = k then 1 else
          ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
            Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) *
              shiftedFreq j (upperIndex hjk) ξ l a) : ℝ) : ℂ)) *
          (MeasureTheory.ballIndicatorFourier d ((k : ℝ) - j + δ)
              (sigmaSlice ξ (upperIndex hjk)) -
            MeasureTheory.ballIndicatorFourier d (1 / 2 - δ) (sigmaSlice ξ (upperIndex hjk)))
      else 0 :=
  rfl

/-- Pointwise decomposition of `psiFactor d n δ j k` as a closed-ball factor minus an open-ball
factor for `0 ≤ δ` and `j < k`. -/
theorem psiFactor_eq_closedBallBoxFactor_sub_ballBoxFactor (d n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    {j k : Fin (n + 1)} (hjk : j < k) (σ : EuclideanLatticeConfig d n) :
    psiFactor d n δ j k σ =
      closedBallBoxFactor d n ((k : ℝ) - j + δ) (fun l ↦ (l : ℝ) + 1 + δ) j k σ -
        ballBoxFactor d n (1 / 2 - δ) (fun l ↦ (l : ℝ) + 1 + δ) j k σ := by
  simp only [psiFactor_def, closedBallBoxFactor, ballBoxFactor, hjk, reduceIte, ← sub_mul]
  congr 1
  have hkj : (1 : ℝ) ≤ (k : ℝ) - j := by
    have hreal : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (hjk : (j : ℕ) + 1 ≤ (k : ℕ))
    linarith
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 - δ) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) - j + δ) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  set v : EuclideanSpace ℝ (Fin d) := sigmaVec σ k - sigmaVec σ j
  by_cases hv1 : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2 - δ)
  · have hna : v ∉ annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ) := fun h ↦ by
      rw [mem_annulusSet_iff] at h
      rw [Metric.mem_ball, dist_zero_right] at hv1
      linarith
    rw [Set.indicator_of_notMem hna, Set.indicator_of_mem (hsub hv1), Set.indicator_of_mem hv1,
      sub_self]
  · by_cases hv2 : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) - j + δ)
    · have ha : v ∈ annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ) := by
        rw [mem_annulusSet_iff]
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hv1
        rw [Metric.mem_closedBall, dist_zero_right] at hv2
        exact ⟨hv1, hv2⟩
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hv2, Set.indicator_of_notMem hv1, sub_zero]
    · have hna : v ∉ annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ) := by
        rw [mem_annulusSet_iff]
        rw [Metric.mem_closedBall, dist_zero_right] at hv2
        exact fun h ↦ hv2 h.2
      rw [Set.indicator_of_notMem hna, Set.indicator_of_notMem hv2, Set.indicator_of_notMem hv1,
        sub_zero]

/-- **Proposition `\ref{fourierprop}` (general dimension $d \ge 2$ and dilation
$0 \le \delta < 1/2$)**: exact Fourier transform of `psiFactor d n δ j k`. -/
theorem fourierIntegral_psiFactor {d n : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {j k : Fin (n + 1)} (hjk : j < k) (ξ : EuclideanLatticeConfig d n) :
    𝓕 (psiFactor d n δ j k) ξ = psiFourierFormula d n δ j k ξ := by
  have hfun : psiFactor d n δ j k = fun σ ↦
      (annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ)).indicator (fun _ ↦ (1 : ℂ))
        (sigmaVec σ k - sigmaVec σ j) *
      ∏ l : Fin n, if l.succ = k then 1 else
        ∏ a : Fin d, (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
          (fun _ ↦ (1 : ℂ)) (σ (a, l)) :=
    funext fun σ ↦ by simp [psiFactor_def, hjk]
  have hann : annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ) =
      Metric.closedBall 0 ((k : ℝ) - j + δ) \ Metric.ball 0 (1 / 2 - δ) :=
    Set.ext fun v ↦ by
      simp [mem_annulusSet_iff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, and_comm]
  have hkj : (1 : ℝ) ≤ (k : ℝ) - j := by
    have hreal : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (hjk : (j : ℕ) + 1 ≤ (k : ℕ))
    linarith
  rw [hfun, fourierIntegral_radialBoxFactor d n _ (fun l ↦ (l : ℝ) + 1 + δ) (fun _ ↦ by positivity)
    hjk ξ, hann, MeasureTheory.fourierIntegral_indicator_annulus_eq_besselJ hd (by linarith)
    (by linarith), psiFourierFormula, dite_eq_left hjk]

/-- Explicit `j = 0` form of `psiFourierFormula` (no frequency shift). -/
theorem psiFourierFormula_zero_left (d n : ℕ) (δ : ℝ) (k' : Fin n)
    (ξ : EuclideanLatticeConfig d n) :
    psiFourierFormula d n δ 0 k'.succ ξ =
      (∏ l : Fin n, if l = k' then 1 else
        ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (a, l)) : ℝ) : ℂ)) *
        (MeasureTheory.ballIndicatorFourier d ((k' : ℝ) + 1 + δ) (sigmaSlice ξ k') -
          MeasureTheory.ballIndicatorFourier d (1 / 2 - δ) (sigmaSlice ξ k')) := by
  have h0k : (0 : Fin (n + 1)) < k'.succ := Fin.succ_pos k'
  simp only [psiFourierFormula, h0k, reduceDIte, upperIndex_succ, shiftedFreq_zero,
    Fin.succ_inj, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]

/-- Explicit `j = j'.succ` (`1 ≤ j < k`) form of `psiFourierFormula`, separating the shifted
`l = j'` slice factor. -/
theorem psiFourierFormula_succ_left (d n : ℕ) (δ : ℝ) {j' k' : Fin n} (hjk' : j' < k')
    (ξ : EuclideanLatticeConfig d n) :
    psiFourierFormula d n δ j'.succ k'.succ ξ =
      (∏ l : Fin n, if l = k' ∨ l = j' then 1 else
        ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (a, l)) : ℝ) : ℂ)) *
      (∏ a : Fin d, ((2 * ((j' : ℝ) + 1 + δ) *
        Real.sinc (2 * Real.pi * ((j' : ℝ) + 1 + δ) * (ξ (a, j') + ξ (a, k'))) : ℝ) : ℂ)) *
      (MeasureTheory.ballIndicatorFourier d ((k' : ℝ) - j' + δ) (sigmaSlice ξ k') -
        MeasureTheory.ballIndicatorFourier d (1 / 2 - δ) (sigmaSlice ξ k')) := by
  have hjk : j'.succ < k'.succ := Fin.succ_lt_succ_iff.mpr hjk'
  simp only [psiFourierFormula, hjk, reduceDIte, upperIndex_succ]
  rw [prod_shifted_box_succ_left d n (fun l ↦ (l : ℝ) + 1 + δ) hjk' ξ,
    show ((k'.succ : Fin (n + 1)) : ℝ) - ((j'.succ : Fin (n + 1)) : ℝ) + δ =
      (k' : ℝ) - j' + δ by simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring]

/-- **Two-dimensional specialization of Proposition `\ref{fourierprop}`**: explicit `Real.besselJ 1`
and origin formula for `𝓕 (psiFactor 2 n δ j k) ξ`. -/
theorem fourierIntegral_psiFactor_two (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {j k : Fin (n + 1)} (hjk : j < k) (ξ : EuclideanLatticeConfig 2 n) :
    𝓕 (psiFactor 2 n δ j k) ξ =
      (∏ l : Fin n, if l.succ = k then 1 else
        (((2 * ((l : ℝ) + 1 + δ)) ^ 2 *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) *
            shiftedFreq j (upperIndex hjk) ξ l 0) *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) *
            shiftedFreq j (upperIndex hjk) ξ l 1) : ℝ) : ℂ)) *
      if sigmaSlice ξ (upperIndex hjk) = 0 then
        ((Real.pi * (((k : ℝ) - j + δ) ^ 2 - (1 / 2 - δ) ^ 2) : ℝ) : ℂ)
      else
        ((((((k : ℝ) - j + δ) *
            Real.besselJ 1 (2 * Real.pi * ((k : ℝ) - j + δ) *
              ‖sigmaSlice ξ (upperIndex hjk)‖) -
          (1 / 2 - δ) *
            Real.besselJ 1 (2 * Real.pi * (1 / 2 - δ) *
              ‖sigmaSlice ξ (upperIndex hjk)‖)) /
          ‖sigmaSlice ξ (upperIndex hjk)‖) : ℝ) : ℂ) := by
  rw [fourierIntegral_psiFactor (le_refl 2) hδ0 hδ1 hjk ξ, psiFourierFormula, dite_eq_left hjk]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    split_ifs
    · rfl
    · rw [Fin.prod_univ_two, ← Complex.ofReal_mul]; congr 1; ring
  · rw [MeasureTheory.ballIndicatorFourier_two, MeasureTheory.ballIndicatorFourier_two]
    split_ifs
    · rw [← Complex.ofReal_sub]; congr 1; ring
    · rw [← Complex.ofReal_sub, ← sub_div]

/-- **Two-dimensional `δ = 0` specialization of Proposition `\ref{fourierprop}`**, exhibiting the
exact `4 * ((l : ℝ) + 1) ^ 2` box factor and `J_1` annulus profile. -/
theorem fourierIntegral_psiFactor_two_zero (n : ℕ) {j k : Fin (n + 1)} (hjk : j < k)
    (ξ : EuclideanLatticeConfig 2 n) :
    𝓕 (psiFactor 2 n 0 j k) ξ =
      (∏ l : Fin n, if l.succ = k then 1 else
        (((4 * ((l : ℝ) + 1) ^ 2 *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1) *
            shiftedFreq j (upperIndex hjk) ξ l 0) *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1) *
            shiftedFreq j (upperIndex hjk) ξ l 1) : ℝ) : ℂ))) *
      if sigmaSlice ξ (upperIndex hjk) = 0 then
        ((Real.pi * (((k : ℝ) - j) ^ 2 - 1 / 4) : ℝ) : ℂ)
      else
        ((((((k : ℝ) - j) *
            Real.besselJ 1 (2 * Real.pi * ((k : ℝ) - j) *
              ‖sigmaSlice ξ (upperIndex hjk)‖) -
          (1 / 2) *
            Real.besselJ 1 (Real.pi * ‖sigmaSlice ξ (upperIndex hjk)‖)) /
          ‖sigmaSlice ξ (upperIndex hjk)‖) : ℝ) : ℂ) := by
  rw [fourierIntegral_psiFactor_two n le_rfl (by norm_num) hjk ξ]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    split_ifs
    · rfl
    · congr 1; simp only [add_zero]; ring
  · split_ifs
    · congr 1; ring
    · congr 1; simp only [add_zero, sub_zero]
      rw [show 2 * Real.pi * (1 / 2 : ℝ) * ‖sigmaSlice ξ (upperIndex hjk)‖ =
        Real.pi * ‖sigmaSlice ξ (upperIndex hjk)‖ by ring]

/-- **Nonzero-frequency evaluation in general dimension $d \ge 2$** (Theorem `\ref{maind}`
profile), exposing the exact `R ^ (d / 2) * J_{d / 2}(2π R ‖ξ_{k'}‖) / ‖ξ_{k'}‖ ^ (d / 2)`
scaling. -/
theorem fourierIntegral_psiFactor_of_ne_zero {d n : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    {j k : Fin (n + 1)} (hjk : j < k) {ξ : EuclideanLatticeConfig d n}
    (hξk : sigmaSlice ξ (upperIndex hjk) ≠ 0) :
    𝓕 (psiFactor d n δ j k) ξ =
      (∏ l : Fin n, if l.succ = k then 1 else
        ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) *
            shiftedFreq j (upperIndex hjk) ξ l a) : ℝ) : ℂ)) *
      ((((((k : ℝ) - j + δ) ^ ((d : ℝ) / 2) *
            Real.besselJ ((d : ℝ) / 2)
              (2 * Real.pi * ((k : ℝ) - j + δ) * ‖sigmaSlice ξ (upperIndex hjk)‖) -
          (1 / 2 - δ) ^ ((d : ℝ) / 2) *
            Real.besselJ ((d : ℝ) / 2)
              (2 * Real.pi * (1 / 2 - δ) * ‖sigmaSlice ξ (upperIndex hjk)‖)) /
        ‖sigmaSlice ξ (upperIndex hjk)‖ ^ ((d : ℝ) / 2)) : ℝ) : ℂ) := by
  rw [fourierIntegral_psiFactor hd hδ0 hδ1 hjk ξ, psiFourierFormula, dite_eq_left hjk,
    MeasureTheory.ballIndicatorFourier_of_ne_zero _ hξk,
    MeasureTheory.ballIndicatorFourier_of_ne_zero _ hξk, ← Complex.ofReal_sub, ← sub_div]

/-- **Origin evaluation of `𝓕 (psiFactor d n δ j k)`**: exact real support volume at `ξ = 0`. -/
theorem fourierIntegral_psiFactor_at_zero {d n : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) {j k : Fin (n + 1)} (hjk : j < k) :
    𝓕 (psiFactor d n δ j k) 0 =
      (((∏ l : Fin n, if l.succ = k then (1 : ℝ) else (2 * ((l : ℝ) + 1 + δ)) ^ d) *
        ((((k : ℝ) - j + δ) ^ d - (1 / 2 - δ) ^ d) *
          Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) : ℝ) : ℂ) := by
  rw [fourierIntegral_psiFactor hd hδ0 hδ1 hjk 0, psiFourierFormula, dite_eq_left hjk]
  have hslice0 : sigmaSlice (0 : EuclideanLatticeConfig d n) (upperIndex hjk) = 0 := by
    ext a; rfl
  rw [hslice0, MeasureTheory.ballIndicatorFourier_zero, MeasureTheory.ballIndicatorFourier_zero,
    ← Complex.ofReal_sub, Complex.ofReal_mul]
  congr 1
  · rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    split_ifs
    · simp
    · simp only [shiftedFreq_apply_zero, mul_zero, Real.sinc_zero, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
  · congr 1; ring

/-! ### Part 4: Prefactor Factorization and Global-Maximum / $O(1)$ Bounds -/

private lemma prod_fin_add_one_eq_factorial (n : ℕ) :
    (∏ l : Fin n, ((l : ℝ) + 1)) = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]; push_cast; rfl

/-- **Section 4.2 prefactor factorization**: for `0 < (k : ℕ)` (`k : Fin (n + 1)`),
`∏ l : Fin n, (if l.succ = k then 1 else (2 * (l + 1)) ^ d) = (2 ^ (n - 1) * n! / k) ^ d`. -/
theorem prod_two_mul_box_width_eq_factorial (d n : ℕ) {k : Fin (n + 1)} (hk : 0 < (k : ℕ)) :
    (∏ l : Fin n, if l.succ = k then (1 : ℝ) else (2 * ((l : ℝ) + 1)) ^ d) =
      ((2 : ℝ) ^ (n - 1) * (Nat.factorial n : ℝ) / (k : ℝ)) ^ d := by
  have hpow : (∏ l : Fin n, if l.succ = k then (1 : ℝ) else (2 * ((l : ℝ) + 1)) ^ d) =
      (∏ l : Fin n, if l.succ = k then (1 : ℝ) else 2 * ((l : ℝ) + 1)) ^ d := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun l _ ↦ by split_ifs <;> simp
  rw [hpow]; congr 1
  have hn : 1 ≤ n := by omega
  have hk_ne : k ≠ 0 := Fin.ne_of_gt hk
  let k' : Fin n := k.pred hk_ne
  have hk'_succ : k'.succ = k := Fin.succ_pred k hk_ne
  have hk_real : (k : ℝ) = (k' : ℝ) + 1 := by
    rw [← hk'_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmul : (∏ l : Fin n, if l.succ = k then (1 : ℝ) else 2 * ((l : ℝ) + 1)) *
      (2 * (k : ℝ)) = (2 : ℝ) ^ n * (Nat.factorial n : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k'), ite_eq_left hk'_succ, one_mul,
      mul_comm _ (2 * (k : ℝ))]
    have hfull : (2 * (k : ℝ)) *
        (∏ l ∈ Finset.univ.erase k', if l.succ = k then (1 : ℝ) else 2 * ((l : ℝ) + 1)) =
        ∏ l : Fin n, (2 * ((l : ℝ) + 1)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin n ↦ 2 * ((l : ℝ) + 1))
        (Finset.mem_univ k'), ← hk_real]
      exact congrArg _ (Finset.prod_congr rfl fun l hl ↦ ite_eq_right fun h ↦
        (Finset.mem_erase.mp hl).1 (Fin.succ_inj.mp (h.trans hk'_succ.symm)))
    rw [hfull, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_fin_add_one_eq_factorial]
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  apply mul_right_cancel₀ (by positivity : (2 : ℝ) * (k : ℝ) ≠ 0)
  rw [hmul, h2pow]; field_simp [hk_pos.ne']

/-- Uniform global bound `|Real.sinc x| ≤ 1` (achieved at `x = 0`). -/
theorem abs_sinc_le_one (x : ℝ) : |Real.sinc x| ≤ 1 :=
  Real.abs_sinc_le_one x

/-- Global maximum of `MeasureTheory.ballIndicatorFourier d R` at the origin `ξ = 0`. -/
theorem norm_ballIndicatorFourier_le_zero {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖MeasureTheory.ballIndicatorFourier d R ξ‖ ≤
      (MeasureTheory.ballIndicatorFourier d R 0).re := by
  rw [← MeasureTheory.fourierIntegral_indicator_ball_eq_besselJ hd hR ξ,
    ← MeasureTheory.fourierIntegral_indicator_ball_eq_besselJ hd hR 0,
    Real.fourier_eq, Real.fourier_eq]
  have hint : Integrable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℂ))) volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  calc ‖∫ v : EuclideanSpace ℝ (Fin d),
        𝐞 (-⟪v, ξ⟫) • (Metric.ball 0 R).indicator (fun _ ↦ (1 : ℂ)) v‖
      ≤ ∫ v : EuclideanSpace ℝ (Fin d),
        ‖𝐞 (-⟪v, ξ⟫) • (Metric.ball 0 R).indicator (fun _ ↦ (1 : ℂ)) v‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ v : EuclideanSpace ℝ (Fin d),
        ((Metric.ball 0 R).indicator (fun _ ↦ (1 : ℂ)) v).re :=
          integral_congr_ae (Eventually.of_forall fun v ↦ by
            by_cases hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R <;> simp [hv])
    _ = (∫ v : EuclideanSpace ℝ (Fin d),
        (Metric.ball 0 R).indicator (fun _ ↦ (1 : ℂ)) v).re := by
          simpa using Complex.reCLM.integral_comp_comm hint
    _ = (∫ v : EuclideanSpace ℝ (Fin d),
        𝐞 (-⟪v, (0 : EuclideanSpace ℝ (Fin d))⟫) •
          (Metric.ball 0 R).indicator (fun _ ↦ (1 : ℂ)) v).re :=
          congrArg Complex.re (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp))

private lemma abs_besselJ_one_div_le_half_of_pos {t : ℝ} (ht : 0 < t) :
    |Real.besselJ 1 t / t| ≤ 1 / 2 := by
  let ξ : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t / (2 * Real.pi), 0]
  have hnorm : ‖ξ‖ = t / (2 * Real.pi) := by
    have hsq : ‖ξ‖ ^ 2 = (t / (2 * Real.pi)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ξ]
    nlinarith [norm_nonneg ξ, show 0 ≤ t / (2 * Real.pi) by positivity]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖ξ‖ = 0 := by simp [h0]
    rw [hnorm] at hnorm0; linarith [show 0 < t / (2 * Real.pi) by positivity]
  have hbound := norm_ballIndicatorFourier_le_zero (le_refl 2) zero_lt_one ξ
  rw [MeasureTheory.ballIndicatorFourier_two, ite_eq_right hξ_ne,
    MeasureTheory.ballIndicatorFourier_two, ite_eq_left rfl, Complex.norm_real, Complex.ofReal_re,
    Real.norm_eq_abs, hnorm] at hbound
  have harg : 2 * Real.pi * 1 * (t / (2 * Real.pi)) = t := by field_simp [Real.pi_ne_zero]
  have hdiv : 1 * Real.besselJ 1 t / (t / (2 * Real.pi)) =
      2 * Real.pi * (Real.besselJ 1 t / t) := by field_simp [Real.pi_ne_zero, ht.ne']
  rw [harg, hdiv, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hbound
  nlinarith [Real.pi_pos]

/-- Uniform global bound `|Real.besselJ 1 t / t| ≤ 1 / 2` for all `t : ℝ`. -/
theorem abs_besselJ_one_div_le_half (t : ℝ) : |Real.besselJ 1 t / t| ≤ 1 / 2 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hodd : Real.besselJ 1 (-t) = -Real.besselJ 1 t := by
      simpa using Real.besselJ_int_neg 1 t
    rw [show Real.besselJ 1 t / t = Real.besselJ 1 (-t) / (-t) by rw [hodd, neg_div_neg_eq]]
    exact abs_besselJ_one_div_le_half_of_pos (neg_pos.mpr ht)
  · simp
  · exact abs_besselJ_one_div_le_half_of_pos ht

/-- Sharpness of `abs_besselJ_one_div_le_half`: `Real.besselJ 1 t / t → 1 / 2` as `t → 0`
(`t ≠ 0`). -/
theorem tendsto_besselJ_one_div_zero :
    Tendsto (fun t : ℝ ↦ Real.besselJ 1 t / t) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hd : HasDerivAt (Real.besselJ 1) (1 / 2) 0 := by
    have hval : (Real.besselJ ((1 : ℤ) - 1 : ℝ) 0 - Real.besselJ ((1 : ℤ) + 1 : ℝ) 0) / 2 =
        1 / 2 := by norm_num [Real.besselJ_zero]
    simpa [hval] using Real.hasDerivAt_besselJ_int 1 0
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr'
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ _ ↦ ?_))
  have h0 : Real.besselJ 1 0 = 0 := by simp [Real.besselJ_zero]
  simp [slope, h0, smul_eq_mul, div_eq_inv_mul]

/-- Section 4.3 `O(1)` bound for `Real.sinc` (uniformly on `ℝ`, hence as `x → 0`). -/
theorem isBigO_sinc_one : (fun x : ℝ ↦ Real.sinc x) =O[⊤] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_sinc_le_one x⟩

/-- Section 4.3 `O(1)` bound for `Real.besselJ 1 |x| / x` (uniformly on `ℝ`, hence as `x → 0`). -/
theorem isBigO_besselJ_one_div_one :
    (fun x : ℝ ↦ Real.besselJ 1 |x| / x) =O[⊤] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_iff.mpr ⟨1 / 2, Eventually.of_forall fun x ↦ by
    have h := abs_besselJ_one_div_le_half |x|
    simpa [Real.norm_eq_abs, abs_div] using h⟩

/-- **Global maximum of `𝓕 (psiFactor d n δ j k)` at `ξ = 0`**: for `0 ≤ δ` and `j < k`,
`‖𝓕 (psiFactor d n δ j k) ξ‖ ≤ (𝓕 (psiFactor d n δ j k) 0).re`. -/
theorem norm_fourierIntegral_psiFactor_le_zero {d n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    {j k : Fin (n + 1)} (hjk : j < k) (ξ : EuclideanLatticeConfig d n) :
    ‖𝓕 (psiFactor d n δ j k) ξ‖ ≤ (𝓕 (psiFactor d n δ j k) 0).re := by
  have hint : Integrable (psiFactor d n δ j k) volume :=
    integrable_psiFactor d n δ hδ0 j k hjk
  rw [Real.fourier_eq, Real.fourier_eq]
  calc ‖∫ σ : EuclideanLatticeConfig d n, 𝐞 (-⟪σ, ξ⟫) • psiFactor d n δ j k σ‖
      ≤ ∫ σ : EuclideanLatticeConfig d n, ‖𝐞 (-⟪σ, ξ⟫) • psiFactor d n δ j k σ‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ σ : EuclideanLatticeConfig d n, (psiFactor d n δ j k σ).re :=
          integral_congr_ae (Eventually.of_forall fun σ ↦ by
            rcases psiFactor_eq_zero_or_one d n δ j k σ with h | h <;> simp [h])
    _ = (∫ σ : EuclideanLatticeConfig d n, psiFactor d n δ j k σ).re := by
          simpa using Complex.reCLM.integral_comp_comm hint
    _ = (∫ σ : EuclideanLatticeConfig d n,
        𝐞 (-⟪σ, (0 : EuclideanLatticeConfig d n)⟫) • psiFactor d n δ j k σ).re :=
          congrArg Complex.re (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp))

end Papers.arxiv_2504_13093
