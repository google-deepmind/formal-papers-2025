module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10967.HighDimensional
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Multidimensional Gaussian Random-Walk Proposals and Positive Definiteness

This module formalizes the isotropic $d$-dimensional Gaussian random-walk proposal setup of
Theorem 4.3 (`\label{0.23}`, `root.tex:489-519`) and establishes Equation (14) integrability
together with unconditional high-dimensional positive definiteness:

1. **Isotropic Gaussian random-walk proposal density** (`gaussianRWProposalDensity`) and
   product-measure density bridge (`pi_gaussianRW_eq_withDensity`, `integral_pi_gaussianRW`).
2. **Product-target and accepted-increment integrability** for arbitrary `IsTargetDensity`
   marginals (`integrable_mul_gaussianPDFReal_pow`, `integrable_productTargetDensity`,
   `integral_productTargetDensity_eq_one`, `integrable_acceptedIncrement_prod`, and Equation (14)
   specialization `mhProductUnitLagCovMatrix_gaussianRW_eq`).
3. **Unconditional high-dimensional positive definiteness**:
   `eventually_posDef_mhProductUnitLagCovMatrix` proves directly from Equation (14) that for *any*
   product target with component variances $\sigma_i^2 \ge \sigma_{\min}^2 > 0$ and any $\ell > 0$,
   the unit-lag covariance matrix is strictly positive definite (`Matrix.PosDef`) for every
   $d > \ell^2 / (2\sigma_{\min}^2)$.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal Matrix

namespace Papers.arxiv_2511_10967

/-! ### Multidimensional Gaussian random-walk proposal density and Equation (14) integrability -/

/-- Isotropic $d$-dimensional Gaussian random-walk proposal increment density
$\Phi_d(\boldsymbol{z}) = \prod_{i=1}^d \mathcal{N}(z_i \mid 0, \ell^2 / d)$
(Theorem 4.3, `root.tex:499-500`). -/
def gaussianRWProposalDensity (d : ℕ) (ℓ : ℝ) (z : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, gaussianPDFReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ))) (z i)

/-- Definitional formula for `gaussianRWProposalDensity`. -/
theorem gaussianRWProposalDensity_def (d : ℕ) (ℓ : ℝ) :
    gaussianRWProposalDensity d ℓ =
      fun z : Fin d → ℝ ↦
        ∏ i : Fin d, gaussianPDFReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ))) (z i) := by rfl

/-- Pointwise evaluation of `gaussianRWProposalDensity`. -/
@[simp, grind =]
theorem gaussianRWProposalDensity_apply (d : ℕ) (ℓ : ℝ) (z : Fin d → ℝ) :
    gaussianRWProposalDensity d ℓ z =
      ∏ i : Fin d, gaussianPDFReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ))) (z i) := by rfl

/-- Symmetry $\Phi_d(-\boldsymbol{z}) = \Phi_d(\boldsymbol{z})$ of
`gaussianRWProposalDensity`. -/
theorem gaussianRWProposalDensity_neg (d : ℕ) (ℓ : ℝ) (z : Fin d → ℝ) :
    gaussianRWProposalDensity d ℓ (-z) = gaussianRWProposalDensity d ℓ z := by
  simp only [gaussianRWProposalDensity_apply, Pi.neg_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [gaussianPDFReal, sub_zero, neg_sq]

/-- Nonnegativity of `gaussianRWProposalDensity`. -/
theorem gaussianRWProposalDensity_nonneg (d : ℕ) (ℓ : ℝ) (z : Fin d → ℝ) :
    0 ≤ gaussianRWProposalDensity d ℓ z :=
  Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _

/-- Strict positivity of `gaussianRWProposalDensity` when $d > 0$ and $\ell > 0$. -/
theorem gaussianRWProposalDensity_pos {d : ℕ} {ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (z : Fin d → ℝ) :
    0 < gaussianRWProposalDensity d ℓ z := by
  have hv : Real.toNNReal (ℓ ^ 2 / (d : ℝ)) ≠ 0 := by
    have hpos : 0 < ℓ ^ 2 / (d : ℝ) := div_pos (sq_pos_of_pos hℓ) (Nat.cast_pos.mpr hd)
    exact (Real.toNNReal_pos.mpr hpos).ne'
  exact Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos 0 _ (z i) hv

/-- Measurability of `gaussianRWProposalDensity`. -/
theorem measurable_gaussianRWProposalDensity (d : ℕ) (ℓ : ℝ) :
    Measurable (gaussianRWProposalDensity d ℓ) := by
  rw [gaussianRWProposalDensity_def]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_gaussianPDFReal 0 _).comp (measurable_pi_apply i)

/-- Product-measure Radon–Nikodym density representation for the isotropic Gaussian random-walk
proposal measure $\mathcal{N}(\boldsymbol{0}, (\ell^2 / d)\,\boldsymbol{I}_d)$. -/
theorem pi_gaussianRW_eq_withDensity {d : ℕ} {ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ)))) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun z ↦ ENNReal.ofReal (gaussianRWProposalDensity d ℓ z)) := by
  set v : ℝ≥0 := Real.toNNReal (ℓ ^ 2 / (d : ℝ))
  have hv : v ≠ 0 :=
    (Real.toNNReal_pos.mpr (div_pos (sq_pos_of_pos hℓ) (Nat.cast_pos.mpr hd))).ne'
  have h1 : (fun _ : Fin d ↦ gaussianReal 0 v) =
      fun _ : Fin d ↦ (volume : Measure ℝ).withDensity
        (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 v t)) := by
    funext _
    rw [gaussianReal_of_var_ne_zero 0 hv]
    rfl
  rw [h1]
  have hpi := TauCeti.pi_withDensity (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
    (f := fun _ t ↦ ENNReal.ofReal (gaussianPDFReal 0 v t))
    (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal 0 v))
  rw [hpi]
  have hvol : Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) =
      (volume : Measure (Fin d → ℝ)) := rfl
  rw [hvol]
  congr 1
  funext z
  rw [gaussianRWProposalDensity_apply,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 v (z i))]

/-- Integral bridge between the product Gaussian measure
$\mathcal{N}(\boldsymbol{0}, (\ell^2/d)\,\boldsymbol{I}_d)$ and Lebesgue integration against
`gaussianRWProposalDensity d ℓ`. -/
theorem integral_pi_gaussianRW {d : ℕ} {ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (f : (Fin d → ℝ) → ℝ) :
    (∫ z : Fin d → ℝ, f z ∂(Measure.pi fun _ : Fin d ↦
        gaussianReal 0 (Real.toNNReal (ℓ ^ 2 / (d : ℝ))))) =
      ∫ z : Fin d → ℝ, gaussianRWProposalDensity d ℓ z * f z := by
  rw [pi_gaussianRW_eq_withDensity hd hℓ]
  have hwd := integral_withDensity_eq_integral_toReal_smul
    (μ := (volume : Measure (Fin d → ℝ)))
    (f := fun z ↦ ENNReal.ofReal (gaussianRWProposalDensity d ℓ z))
    (ENNReal.measurable_ofReal.comp (measurable_gaussianRWProposalDensity d ℓ))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f
  rw [hwd]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianRWProposalDensity_nonneg d ℓ z), smul_eq_mul]

/-- Integrability of $x \mapsto x^k\,\phi_{0, v}(x)$ against Lebesgue measure for $v \neq 0$. -/
theorem integrable_mul_gaussianPDFReal_pow {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianPDFReal 0 v x) volume := by
  have hk : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) :=
    TauCeti.integrable_pow_gaussianReal 0 v k
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) hv).mp hk).congr (ae_of_all _ fun x ↦ by simp only [smul_eq_mul, mul_comm])

/-- Integrability of `productTargetDensity p` against product Lebesgue measure. -/
theorem integrable_productTargetDensity {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i, IsProbDensity (p i)) :
    Integrable (productTargetDensity p) volume := by
  rw [productTargetDensity_def]
  exact MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
    (fun i ↦ (hp i).integrable)

/-- Normalization $\int_{\mathbb{R}^d} \pi_d(\boldsymbol{x})\,\mathrm{d}\boldsymbol{x} = 1$. -/
theorem integral_productTargetDensity_eq_one {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i, IsProbDensity (p i)) :
    ∫ x : Fin d → ℝ, productTargetDensity p x = 1 := by
  rw [productTargetDensity_def]
  have h := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) (f := fun i x ↦ p i x)
  change ∫ x : Fin d → ℝ, ∏ i : Fin d, p i (x i) ∂(Measure.pi fun _ : Fin d ↦ volume) = 1
  rw [h]
  exact Finset.prod_eq_one fun i _ ↦ (hp i).integral_eq_one

private lemma integrable_abs_coord_mul_productTargetDensity {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i, IsTargetDensity (p i)) (i : Fin d) :
    Integrable (fun x : Fin d → ℝ ↦ |x i| * productTargetDensity p x) volume := by
  classical
  let g : Fin d → ℝ → ℝ := fun k u ↦ if k = i then |u| * p k u else p k u
  have hg : ∀ k, Integrable (g k) volume := fun k ↦ by
    dsimp only [g]
    split_ifs with hki
    · exact (hp k).integrable_mul_id.norm.congr (ae_of_all _ fun u ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hp k).nonneg u)])
    · exact (hp k).integrable
  have hprod := MeasureTheory.Integrable.fintype_prod
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) hg
  refine hprod.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [g]
  rw [productTargetDensity_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hk)]

private lemma integrable_abs_coord_mul_gaussianRW {d : ℕ} {ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (j : Fin d) :
    Integrable (fun z : Fin d → ℝ ↦ |z j| * gaussianRWProposalDensity d ℓ z) volume := by
  classical
  set v : ℝ≥0 := Real.toNNReal (ℓ ^ 2 / (d : ℝ))
  have hv : v ≠ 0 :=
    (Real.toNNReal_pos.mpr (div_pos (sq_pos_of_pos hℓ) (Nat.cast_pos.mpr hd))).ne'
  let g : Fin d → ℝ → ℝ := fun k u ↦
    if k = j then |u| * gaussianPDFReal 0 v u else gaussianPDFReal 0 v u
  have hg : ∀ k, Integrable (g k) volume := fun k ↦ by
    dsimp only [g]
    split_ifs
    · exact (integrable_mul_gaussianPDFReal_pow hv 1).norm.congr (ae_of_all _ fun u ↦ by
        dsimp only
        rw [pow_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v u)])
    · exact integrable_gaussianPDFReal 0 v
  have hprod := MeasureTheory.Integrable.fintype_prod
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) hg
  refine hprod.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [g]
  rw [gaussianRWProposalDensity_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hk)]

/-- Integrability of $z \mapsto z_j^2\,\Phi_d(z)$ against Lebesgue measure. -/
theorem integrable_sq_coord_mul_gaussianRW {d : ℕ} {ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (j : Fin d) :
    Integrable (fun z : Fin d → ℝ ↦ (z j) ^ 2 * gaussianRWProposalDensity d ℓ z) volume := by
  classical
  set v : ℝ≥0 := Real.toNNReal (ℓ ^ 2 / (d : ℝ))
  have hv : v ≠ 0 :=
    (Real.toNNReal_pos.mpr (div_pos (sq_pos_of_pos hℓ) (Nat.cast_pos.mpr hd))).ne'
  let g : Fin d → ℝ → ℝ := fun k u ↦
    if k = j then u ^ 2 * gaussianPDFReal 0 v u else gaussianPDFReal 0 v u
  have hg : ∀ k, Integrable (g k) volume := fun k ↦ by
    dsimp only [g]
    split_ifs
    · exact integrable_mul_gaussianPDFReal_pow hv 2
    · exact integrable_gaussianPDFReal 0 v
  have hprod := MeasureTheory.Integrable.fintype_prod
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) hg
  refine hprod.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [g]
  rw [gaussianRWProposalDensity_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hk)]

/-- Integrability of $z \mapsto |z_i z_j|\,\Phi_d(z)$ against Lebesgue measure. -/
theorem integrable_mul_coords_gaussianRW {d : ℕ} {ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (i j : Fin d) :
    Integrable (fun z : Fin d → ℝ ↦ |z i * z j| * gaussianRWProposalDensity d ℓ z) volume := by
  have hdom := (integrable_sq_coord_mul_gaussianRW hd hℓ i).add
    (integrable_sq_coord_mul_gaussianRW hd hℓ j)
  have hmeas : AEStronglyMeasurable
      (fun z : Fin d → ℝ ↦ |z i * z j| * gaussianRWProposalDensity d ℓ z) volume :=
    ((continuous_abs.measurable.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))).mul
      (measurable_gaussianRWProposalDensity d ℓ)).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  have hnn : 0 ≤ |z i * z j| * gaussianRWProposalDensity d ℓ z :=
    mul_nonneg (abs_nonneg _) (gaussianRWProposalDensity_nonneg d ℓ z)
  rw [Real.norm_of_nonneg hnn]
  have hab : |z i * z j| ≤ (z i) ^ 2 + (z j) ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
  have hΦ := gaussianRWProposalDensity_nonneg d ℓ z
  calc
    |z i * z j| * gaussianRWProposalDensity d ℓ z
      ≤ ((z i) ^ 2 + (z j) ^ 2) * gaussianRWProposalDensity d ℓ z :=
        mul_le_mul_of_nonneg_right hab hΦ
    _ = (z i) ^ 2 * gaussianRWProposalDensity d ℓ z +
          (z j) ^ 2 * gaussianRWProposalDensity d ℓ z := by ring

/-- Measurability of `productTargetDensity p`. -/
theorem measurable_productTargetDensity {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i, Measurable (p i)) :
    Measurable (productTargetDensity p) := by
  rw [productTargetDensity_def]
  exact Finset.measurable_prod Finset.univ fun i _ ↦ (hp i).comp (measurable_pi_apply i)

/-- Joint measurability of `Function.uncurry (mhProductAccept p)`. -/
theorem measurable_uncurry_mhProductAccept {d : ℕ} {p : Fin d → ℝ → ℝ}
    (hp : ∀ i, Measurable (p i)) :
    Measurable (Function.uncurry (mhProductAccept p)) := by
  have hπ := measurable_productTargetDensity hp
  have h1 : Measurable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦ productTargetDensity p xy.1) :=
    hπ.comp measurable_fst
  have h2 : Measurable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦ productTargetDensity p xy.2) :=
    hπ.comp measurable_snd
  have hset : MeasurableSet {xy : (Fin d → ℝ) × (Fin d → ℝ) | productTargetDensity p xy.1 = 0} :=
    h1 (measurableSet_singleton 0)
  have heq : Function.uncurry (mhProductAccept p) =
      fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        if productTargetDensity p xy.1 = 0 then (1 : ℝ)
        else min 1 (productTargetDensity p xy.2 / productTargetDensity p xy.1) := by
    ext ⟨x, y⟩
    exact mhProductAccept_def p x y
  rw [heq]
  exact Measurable.ite hset measurable_const (measurable_const.min (h2.div h1))

private lemma measurePreserving_shear_sub (d : ℕ) :
    MeasurePreserving (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦ (xy.1, xy.2 - xy.1))
      (volume.prod volume) (volume.prod volume) := by
  refine ⟨(measurable_fst.prodMk (measurable_snd.sub measurable_fst)), ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hmeas : Measurable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦ (xy.1, xy.2 - xy.1)) :=
    measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  rw [lintegral_map hf hmeas,
    lintegral_prod (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦ f (xy.1, xy.2 - xy.1))
      (hf.comp hmeas).aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  exact lintegral_sub_right_eq_self (fun y ↦ f (x, y)) x

/-- Joint product integrability of the accepted-increment integrand for
`acceptedIncrementMatrix`. -/
theorem integrable_acceptedIncrement_prod {d : ℕ} {p : Fin d → ℝ → ℝ} {ℓ : ℝ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hp : ∀ i, IsTargetDensity (p i)) (i j : Fin d) :
    Integrable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
      mhProductAccept p xz.1 (xz.1 + xz.2) * xz.2 i * xz.2 j *
        gaussianRWProposalDensity d ℓ xz.2 * productTargetDensity p xz.1)
      (volume.prod volume) := by
  have hdom : Integrable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
      productTargetDensity p xz.1 * (|xz.2 i * xz.2 j| * gaussianRWProposalDensity d ℓ xz.2))
      (volume.prod volume) :=
    (integrable_productTargetDensity fun k ↦ (hp k).toIsProbDensity).mul_prod
      (integrable_mul_coords_gaussianRW hd hℓ i j)
  have hα_meas : Measurable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
      mhProductAccept p xz.1 (xz.1 + xz.2)) :=
    (measurable_uncurry_mhProductAccept fun k ↦ (hp k).measurable).comp
      (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hmeas : AEStronglyMeasurable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
      mhProductAccept p xz.1 (xz.1 + xz.2) * xz.2 i * xz.2 j *
        gaussianRWProposalDensity d ℓ xz.2 * productTargetDensity p xz.1)
      (volume.prod volume) :=
    ((((hα_meas.mul ((measurable_pi_apply i).comp measurable_snd)).mul
      ((measurable_pi_apply j).comp measurable_snd)).mul
      ((measurable_gaussianRWProposalDensity d ℓ).comp measurable_snd)).mul
      ((measurable_productTargetDensity fun k ↦ (hp k).measurable).comp measurable_fst))
      |>.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun xz ↦ ?_)
  have hα0 : 0 ≤ mhProductAccept p xz.1 (xz.1 + xz.2) :=
    mhProductAccept_nonneg (fun k u ↦ (hp k).nonneg u) xz.1 (xz.1 + xz.2)
  have hα1 : mhProductAccept p xz.1 (xz.1 + xz.2) ≤ 1 := mhProductAccept_le_one p _ _
  have hΦ : 0 ≤ gaussianRWProposalDensity d ℓ xz.2 := gaussianRWProposalDensity_nonneg d ℓ xz.2
  have hπ : 0 ≤ productTargetDensity p xz.1 :=
    productTargetDensity_nonneg (fun k u ↦ (hp k).nonneg u) xz.1
  have hrew : mhProductAccept p xz.1 (xz.1 + xz.2) * xz.2 i * xz.2 j *
      gaussianRWProposalDensity d ℓ xz.2 * productTargetDensity p xz.1 =
      mhProductAccept p xz.1 (xz.1 + xz.2) *
        (xz.2 i * xz.2 j * (gaussianRWProposalDensity d ℓ xz.2 * productTargetDensity p xz.1)) := by
    ring
  rw [hrew, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hα0,
    abs_of_nonneg (mul_nonneg hΦ hπ)]
  have hbase : 0 ≤ |xz.2 i * xz.2 j| * (gaussianRWProposalDensity d ℓ xz.2 *
      productTargetDensity p xz.1) := mul_nonneg (abs_nonneg _) (mul_nonneg hΦ hπ)
  calc
    mhProductAccept p xz.1 (xz.1 + xz.2) *
        (|xz.2 i * xz.2 j| * (gaussianRWProposalDensity d ℓ xz.2 * productTargetDensity p xz.1))
      ≤ 1 * (|xz.2 i * xz.2 j| *
          (gaussianRWProposalDensity d ℓ xz.2 * productTargetDensity p xz.1)) :=
        mul_le_mul_of_nonneg_right hα1 hbase
    _ = productTargetDensity p xz.1 *
          (|xz.2 i * xz.2 j| * gaussianRWProposalDensity d ℓ xz.2) := by ring

/-- **Equation (14) specialized to isotropic Gaussian random-walk proposals**: for any product
target of `IsTargetDensity` marginals and any $d > 0$, $\ell > 0$,
$\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1})_{ij} =
(\boldsymbol{\Sigma}_\pi)_{ij} - \frac{1}{2}\,(\mathrm{acceptedIncrementMatrix})_{ij}$. -/
theorem mhProductUnitLagCovMatrix_gaussianRW_eq {d : ℕ} {p : Fin d → ℝ → ℝ} {ℓ : ℝ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hp : ∀ i, IsTargetDensity (p i)) (i j : Fin d) :
    mhProductUnitLagCovMatrix p (gaussianRWProposalDensity d ℓ) i j =
      targetCovMatrix p i j -
        (1 / 2 : ℝ) * acceptedIncrementMatrix p (gaussianRWProposalDensity d ℓ) i j := by
  have hmp := measurePreserving_shear_sub d
  have hint1 : ∀ a b : Fin d,
      Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        xy.1 a * (xy.2 b - xy.1 b) * mhProductAccept p xy.1 xy.2 *
          gaussianRWProposalDensity d ℓ (xy.2 - xy.1) * productTargetDensity p xy.1)
        (volume.prod volume) := fun a b ↦ by
    have hdom_xz : Integrable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (|xz.1 a| * productTargetDensity p xz.1) *
          (|xz.2 b| * gaussianRWProposalDensity d ℓ xz.2)) (volume.prod volume) :=
      (integrable_abs_coord_mul_productTargetDensity hp a).mul_prod
        (integrable_abs_coord_mul_gaussianRW hd hℓ b)
    have hdom := hmp.integrable_comp_of_integrable hdom_xz
    have hmeas : AEStronglyMeasurable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        xy.1 a * (xy.2 b - xy.1 b) * mhProductAccept p xy.1 xy.2 *
          gaussianRWProposalDensity d ℓ (xy.2 - xy.1) * productTargetDensity p xy.1)
        (volume.prod volume) :=
      ((((((measurable_pi_apply a).comp measurable_fst).mul
        (((measurable_pi_apply b).comp measurable_snd).sub
          ((measurable_pi_apply b).comp measurable_fst))).mul
        (measurable_uncurry_mhProductAccept fun k ↦ (hp k).measurable)).mul
        ((measurable_gaussianRWProposalDensity d ℓ).comp (measurable_snd.sub measurable_fst))).mul
        ((measurable_productTargetDensity fun k ↦ (hp k).measurable).comp measurable_fst))
        |>.aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun xy ↦ ?_)
    dsimp [Function.comp]
    have hα0 := mhProductAccept_nonneg (fun k u ↦ (hp k).nonneg u) xy.1 xy.2
    have hα1 := mhProductAccept_le_one p xy.1 xy.2
    have hΦ := gaussianRWProposalDensity_nonneg d ℓ (xy.2 - xy.1)
    have hπ := productTargetDensity_nonneg (fun k u ↦ (hp k).nonneg u) xy.1
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hα0, abs_of_nonneg hΦ, abs_of_nonneg hπ]
    have hbase : 0 ≤ (|xy.1 a| * productTargetDensity p xy.1) *
        (|xy.2 b - xy.1 b| * gaussianRWProposalDensity d ℓ (xy.2 - xy.1)) := by positivity
    calc
      |xy.1 a| * |xy.2 b - xy.1 b| * mhProductAccept p xy.1 xy.2 *
          gaussianRWProposalDensity d ℓ (xy.2 - xy.1) * productTargetDensity p xy.1
        = mhProductAccept p xy.1 xy.2 *
            ((|xy.1 a| * productTargetDensity p xy.1) *
              (|xy.2 b - xy.1 b| * gaussianRWProposalDensity d ℓ (xy.2 - xy.1))) := by ring
      _ ≤ 1 * ((|xy.1 a| * productTargetDensity p xy.1) *
            (|xy.2 b - xy.1 b| * gaussianRWProposalDensity d ℓ (xy.2 - xy.1))) :=
          mul_le_mul_of_nonneg_right hα1 hbase
      _ = (|xy.1 a| * productTargetDensity p xy.1) *
            (|(xy.2 - xy.1) b| * gaussianRWProposalDensity d ℓ (xy.2 - xy.1)) := by
          simp only [one_mul, Pi.sub_apply]
  have hint2 : ∀ a b : Fin d,
      Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        xy.2 a * (xy.2 b - xy.1 b) * mhProductAccept p xy.1 xy.2 *
          gaussianRWProposalDensity d ℓ (xy.2 - xy.1) * productTargetDensity p xy.1)
        (volume.prod volume) := fun a b ↦ by
    have hdiff_xz := integrable_acceptedIncrement_prod hd hℓ hp a b
    have hdiff : Integrable (fun xy : (Fin d → ℝ) × (Fin d → ℝ) ↦
        mhProductAccept p xy.1 xy.2 * (xy.2 a - xy.1 a) * (xy.2 b - xy.1 b) *
          gaussianRWProposalDensity d ℓ (xy.2 - xy.1) * productTargetDensity p xy.1)
        (volume.prod volume) :=
      (hmp.integrable_comp_of_integrable hdiff_xz).congr (ae_of_all _ fun xy ↦ by
        dsimp [Function.comp]
        simp only [add_sub_cancel])
    have hsum := (hint1 a b).add hdiff
    refine hsum.congr (ae_of_all _ fun xy ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  exact mhProductUnitLagCovMatrix_eq_sub_half_acceptedIncrementMatrix
    (fun k u ↦ (hp k).nonneg u) (gaussianRWProposalDensity_neg d ℓ) hint1 hint2 i j

/-! ### Unconditional high-dimensional positive definiteness -/

private lemma integral_sq_linear_gaussianRW {d : ℕ} {ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (v : Fin d → ℝ) :
    (∫ z : Fin d → ℝ, (∑ i : Fin d, v i * z i) ^ 2 * gaussianRWProposalDensity d ℓ z) =
      (ℓ ^ 2 / (d : ℝ)) * (v ⬝ᵥ v) := by
  set vr : ℝ≥0 := Real.toNNReal (ℓ ^ 2 / (d : ℝ))
  set μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 vr
  have hv_coe : (vr : ℝ) = ℓ ^ 2 / (d : ℝ) :=
    Real.coe_toNNReal _ (div_nonneg (sq_nonneg ℓ) (Nat.cast_nonneg d))
  have hbridge :
      (∫ z : Fin d → ℝ, (∑ i : Fin d, v i * z i) ^ 2 * gaussianRWProposalDensity d ℓ z) =
        ∫ z : Fin d → ℝ, (∑ i : Fin d, v i * z i) ^ 2 ∂μ := by
    rw [integral_pi_gaussianRW hd hℓ]
    refine integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
  rw [hbridge]
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun z : Fin d → ℝ ↦ (v i * v j) * (z i * z j)) μ := fun i j ↦ by
    have hi2 : Integrable (fun z : Fin d → ℝ ↦ (z i) ^ 2) μ :=
      (MeasureTheory.measurePreserving_eval
        (μ := fun _ : Fin d ↦ gaussianReal 0 vr) i).integrable_comp_of_integrable
        (TauCeti.integrable_pow_gaussianReal 0 vr 2)
    have hj2 : Integrable (fun z : Fin d → ℝ ↦ (z j) ^ 2) μ :=
      (MeasureTheory.measurePreserving_eval
        (μ := fun _ : Fin d ↦ gaussianReal 0 vr) j).integrable_comp_of_integrable
        (TauCeti.integrable_pow_gaussianReal 0 vr 2)
    refine ((hi2.add hj2).const_mul |v i * v j|).mono'
      ((measurable_const.mul ((measurable_pi_apply i).mul
        (measurable_pi_apply j))).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hab : |z i * z j| ≤ (z i) ^ 2 + (z j) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  have hexp : (fun z : Fin d → ℝ ↦ (∑ i : Fin d, v i * z i) ^ 2) =
      fun z : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * (z i * z j) := by
    ext z
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hterm : ∀ i j : Fin d,
      (∫ z : Fin d → ℝ, (v i * v j) * (z i * z j) ∂μ) =
        if j = i then (ℓ ^ 2 / (d : ℝ)) * (v i * v i) else 0 := fun i j ↦ by
    rw [integral_const_mul]
    split_ifs with hji
    · rw [hji]
      have hmp := MeasureTheory.measurePreserving_eval
        (μ := fun _ : Fin d ↦ gaussianReal 0 vr) i
      have hsq : (fun z : Fin d → ℝ ↦ z i * z i) = fun z : Fin d → ℝ ↦ (z i) ^ 2 := by
        ext z; ring
      rw [hsq]
      have hE : (∫ z : Fin d → ℝ, (z i) ^ 2 ∂μ) = ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 vr := by
        symm
        rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      rw [hE, TauCeti.Probability.integral_sq_gaussianReal]
      simp only [sq, zero_mul, add_zero, hv_coe]
      ring
    · have hmp := TauCeti.measurePreserving_eval_pair
        (μ := fun _ : Fin d ↦ gaussianReal 0 vr) (Ne.symm hji)
      have hcomp : (∫ z : Fin d → ℝ, z i * z j ∂μ) =
          ∫ p : ℝ × ℝ, p.1 * p.2 ∂((gaussianReal 0 vr).prod (gaussianReal 0 vr)) := by
        symm
        rw [← hmp.map_eq,
          integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
            (by fun_prop)]
      have hprod := integral_prod_mul (μ := gaussianReal 0 vr) (ν := gaussianReal 0 vr)
        (fun u : ℝ ↦ u) (fun u : ℝ ↦ u)
      rw [integral_id_gaussianReal, mul_zero] at hprod
      have hz : (∫ z : Fin d → ℝ, z i * z j ∂μ) = 0 := hcomp.trans hprod
      rw [hz, mul_zero]
  have hsum : ∀ i : Fin d,
      (∫ z : Fin d → ℝ, ∑ j : Fin d, (v i * v j) * (z i * z j) ∂μ) =
        (ℓ ^ 2 / (d : ℝ)) * (v i * v i) := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hsum, ← Finset.mul_sum, dotProduct]

/-- **Unconditional high-dimensional positive definiteness of the unit-lag covariance matrix**:
for *any* sequence of product target marginals $p_i$ (`IsTargetDensity (p i)`) with variances
uniformly bounded below by $\sigma_{\min}^2 > 0$ and *any* scaling parameter $\ell > 0$, the exact
unit-lag covariance matrix $\mathrm{Cov}(\boldsymbol{X}_t, \boldsymbol{X}_{t+1})$ under the
isotropic Gaussian random-walk proposal $\mathcal{N}(\boldsymbol{0}, (\ell^2/d)\,\boldsymbol{I}_d)$
is strictly positive definite (`Matrix.PosDef`) for every dimension
$d > \ell^2 / (2\sigma_{\min}^2)$ — without any $C^2$, Fisher-information, or Roberts et al.
asymptotic hypotheses. -/
theorem eventually_posDef_mhProductUnitLagCovMatrix {p : ℕ → ℝ → ℝ} {σMinSq ℓ : ℝ}
    (hp : ∀ i, IsTargetDensity (p i)) (hσMin : 0 < σMinSq)
    (hvar : ∀ i, σMinSq ≤ targetVar (p i)) (hℓ : 0 < ℓ)
    {d : ℕ} (hd : 0 < d) (hd_gt : ℓ ^ 2 / (2 * σMinSq) < (d : ℝ)) :
    (mhProductUnitLagCovMatrix (fun i : Fin d ↦ p i.val)
      (gaussianRWProposalDensity d ℓ)).PosDef := by
  set p_d : Fin d → ℝ → ℝ := fun i ↦ p i.val
  set Φ_d : (Fin d → ℝ) → ℝ := gaussianRWProposalDensity d ℓ
  have hpd : ∀ i : Fin d, IsTargetDensity (p_d i) := fun i ↦ hp i.val
  have heq14 : mhProductUnitLagCovMatrix p_d Φ_d =
      targetCovMatrix p_d - (1 / 2 : ℝ) • acceptedIncrementMatrix p_d Φ_d := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact mhProductUnitLagCovMatrix_gaussianRW_eq hd hℓ hpd i j
  have hherm : (mhProductUnitLagCovMatrix p_d Φ_d).IsHermitian := by
    rw [heq14, targetCovMatrix_def]
    exact (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)).sub
      (Matrix.isHermitian_iff_isSymm.mpr
        ((isSymm_acceptedIncrementMatrix p_d Φ_d).smul (1 / 2 : ℝ)))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  rw [heq14, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_trivial]
  have hdiag : σMinSq * (v ⬝ᵥ v) ≤ v ⬝ᵥ (targetCovMatrix p_d *ᵥ v) := by
    rw [targetCovMatrix_def, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.mulVec_diagonal]
    have hv2 : 0 ≤ v i * v i := mul_self_nonneg (v i)
    calc
      σMinSq * (v i * v i) ≤ targetVar (p i.val) * (v i * v i) :=
        mul_le_mul_of_nonneg_right (hvar i.val) hv2
      _ = v i * (targetVar (p i.val) * v i) := by ring
  have hacc_le : v ⬝ᵥ (acceptedIncrementMatrix p_d Φ_d *ᵥ v) ≤
      (ℓ ^ 2 / (d : ℝ)) * (v ⬝ᵥ v) := by
    have hquad_eq : v ⬝ᵥ (acceptedIncrementMatrix p_d Φ_d *ᵥ v) =
        ∫ xz : (Fin d → ℝ) × (Fin d → ℝ),
          mhProductAccept p_d xz.1 (xz.1 + xz.2) * (∑ i : Fin d, v i * xz.2 i) ^ 2 *
            Φ_d xz.2 * productTargetDensity p_d xz.1 ∂(volume.prod volume) := by
      have hint_term : ∀ i j : Fin d,
          Integrable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
            (v i * v j) * (mhProductAccept p_d xz.1 (xz.1 + xz.2) * xz.2 i * xz.2 j *
              Φ_d xz.2 * productTargetDensity p_d xz.1)) (volume.prod volume) := fun i j ↦
        (integrable_acceptedIncrement_prod hd hℓ hpd i j).const_mul (v i * v j)
      have hquad_sum : v ⬝ᵥ (acceptedIncrementMatrix p_d Φ_d *ᵥ v) =
          ∑ i : Fin d, ∑ j : Fin d,
            (v i * v j) * acceptedIncrementMatrix p_d Φ_d i j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad_sum]
      have hterm_eq : ∀ i j : Fin d,
          (v i * v j) * acceptedIncrementMatrix p_d Φ_d i j =
            ∫ xz : (Fin d → ℝ) × (Fin d → ℝ),
              (v i * v j) * (mhProductAccept p_d xz.1 (xz.1 + xz.2) * xz.2 i * xz.2 j *
                Φ_d xz.2 * productTargetDensity p_d xz.1) ∂(volume.prod volume) := fun i j ↦ by
        rw [acceptedIncrementMatrix_apply,
          ← integral_prod _ (integrable_acceptedIncrement_prod hd hℓ hpd i j),
          ← integral_const_mul]
      simp_rw [hterm_eq]
      have hinner : ∀ i : Fin d,
          (∑ j : Fin d, ∫ xz : (Fin d → ℝ) × (Fin d → ℝ),
            (v i * v j) * (mhProductAccept p_d xz.1 (xz.1 + xz.2) * xz.2 i * xz.2 j *
              Φ_d xz.2 * productTargetDensity p_d xz.1) ∂(volume.prod volume)) =
          ∫ xz : (Fin d → ℝ) × (Fin d → ℝ),
            ∑ j : Fin d, (v i * v j) *
              (mhProductAccept p_d xz.1 (xz.1 + xz.2) * xz.2 i * xz.2 j *
                Φ_d xz.2 * productTargetDensity p_d xz.1) ∂(volume.prod volume) := fun i ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hint_term i j).symm
      simp_rw [hinner]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j]
      refine integral_congr_ae (ae_of_all _ fun xz ↦ ?_)
      dsimp only
      have hsq : (∑ i : Fin d, v i * xz.2 i) ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * (xz.2 i * xz.2 j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_upper : Integrable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
        productTargetDensity p_d xz.1 * ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2))
        (volume.prod volume) := by
      have hint_z : Integrable (fun z : Fin d → ℝ ↦
          (∑ i : Fin d, v i * z i) ^ 2 * Φ_d z) volume := by
        have heq : (fun z : Fin d → ℝ ↦ (∑ i : Fin d, v i * z i) ^ 2 * Φ_d z) =
            fun z : Fin d → ℝ ↦
              ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * (z i * z j * Φ_d z) := by
          ext z
          rw [sq, Finset.sum_mul]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq]
        refine integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ ?_
        refine ((integrable_mul_coords_gaussianRW hd hℓ i j).const_mul |v i * v j|).mono'
          ((measurable_const.mul (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul
            (measurable_gaussianRWProposalDensity d ℓ))).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        dsimp only [Φ_d]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (gaussianRWProposalDensity_nonneg d ℓ z), ← abs_mul]
      exact (integrable_productTargetDensity fun i ↦ (hpd i).toIsProbDensity).mul_prod hint_z
    have hint_lhs : Integrable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
        mhProductAccept p_d xz.1 (xz.1 + xz.2) * (∑ i : Fin d, v i * xz.2 i) ^ 2 *
          Φ_d xz.2 * productTargetDensity p_d xz.1) (volume.prod volume) := by
      have hα_meas : Measurable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
          mhProductAccept p_d xz.1 (xz.1 + xz.2)) :=
        (measurable_uncurry_mhProductAccept fun k ↦ (hpd k).measurable).comp
          (measurable_fst.prodMk (measurable_fst.add measurable_snd))
      have hmeas : AEStronglyMeasurable (fun xz : (Fin d → ℝ) × (Fin d → ℝ) ↦
          mhProductAccept p_d xz.1 (xz.1 + xz.2) * (∑ i : Fin d, v i * xz.2 i) ^ 2 *
            Φ_d xz.2 * productTargetDensity p_d xz.1) (volume.prod volume) :=
        (((hα_meas.mul ((Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)).pow_const 2)).mul
          ((measurable_gaussianRWProposalDensity d ℓ).comp measurable_snd)).mul
          ((measurable_productTargetDensity fun k ↦ (hpd k).measurable).comp measurable_fst))
          |>.aestronglyMeasurable
      refine hint_upper.mono' hmeas (ae_of_all _ fun xz ↦ ?_)
      have hα0 := mhProductAccept_nonneg (fun k u ↦ (hpd k).nonneg u) xz.1 (xz.1 + xz.2)
      have hα1 := mhProductAccept_le_one p_d xz.1 (xz.1 + xz.2)
      have hΦ := gaussianRWProposalDensity_nonneg d ℓ xz.2
      have hπ := productTargetDensity_nonneg (fun k u ↦ (hpd k).nonneg u) xz.1
      have hnn : 0 ≤ mhProductAccept p_d xz.1 (xz.1 + xz.2) *
          (∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2 * productTargetDensity p_d xz.1 := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      have hbase : 0 ≤ productTargetDensity p_d xz.1 *
          ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2) := by positivity
      calc
        mhProductAccept p_d xz.1 (xz.1 + xz.2) * (∑ i : Fin d, v i * xz.2 i) ^ 2 *
            Φ_d xz.2 * productTargetDensity p_d xz.1
          = mhProductAccept p_d xz.1 (xz.1 + xz.2) *
              (productTargetDensity p_d xz.1 * ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2)) := by
            ring
        _ ≤ 1 * (productTargetDensity p_d xz.1 *
              ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2)) :=
            mul_le_mul_of_nonneg_right hα1 hbase
        _ = productTargetDensity p_d xz.1 * ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2) :=
            one_mul _
    rw [hquad_eq]
    calc
      (∫ xz : (Fin d → ℝ) × (Fin d → ℝ),
          mhProductAccept p_d xz.1 (xz.1 + xz.2) * (∑ i : Fin d, v i * xz.2 i) ^ 2 *
            Φ_d xz.2 * productTargetDensity p_d xz.1 ∂(volume.prod volume))
        ≤ ∫ xz : (Fin d → ℝ) × (Fin d → ℝ),
            productTargetDensity p_d xz.1 * ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2)
            ∂(volume.prod volume) := by
          refine integral_mono hint_lhs hint_upper fun xz ↦ ?_
          have hα1 := mhProductAccept_le_one p_d xz.1 (xz.1 + xz.2)
          have hΦ := gaussianRWProposalDensity_nonneg d ℓ xz.2
          have hπ := productTargetDensity_nonneg (fun k u ↦ (hpd k).nonneg u) xz.1
          have hbase : 0 ≤ productTargetDensity p_d xz.1 *
              ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2) := by positivity
          calc
            mhProductAccept p_d xz.1 (xz.1 + xz.2) * (∑ i : Fin d, v i * xz.2 i) ^ 2 *
                Φ_d xz.2 * productTargetDensity p_d xz.1
              = mhProductAccept p_d xz.1 (xz.1 + xz.2) *
                  (productTargetDensity p_d xz.1 *
                    ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2)) := by ring
            _ ≤ 1 * (productTargetDensity p_d xz.1 *
                  ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2)) :=
                mul_le_mul_of_nonneg_right hα1 hbase
            _ = productTargetDensity p_d xz.1 * ((∑ i : Fin d, v i * xz.2 i) ^ 2 * Φ_d xz.2) :=
                one_mul _
      _ = (∫ x : Fin d → ℝ, productTargetDensity p_d x) *
            (∫ z : Fin d → ℝ, (∑ i : Fin d, v i * z i) ^ 2 * Φ_d z) := by
          exact MeasureTheory.integral_prod_mul (μ := (volume : Measure (Fin d → ℝ)))
            (ν := (volume : Measure (Fin d → ℝ)))
            (fun x ↦ productTargetDensity p_d x)
            (fun z ↦ (∑ i : Fin d, v i * z i) ^ 2 * Φ_d z)
      _ = (ℓ ^ 2 / (d : ℝ)) * (v ⬝ᵥ v) := by
          rw [integral_productTargetDensity_eq_one fun i ↦ (hpd i).toIsProbDensity, one_mul,
            integral_sq_linear_gaussianRW hd hℓ v]
  have hv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hcoef : 0 < σMinSq - (1 / 2 : ℝ) * (ℓ ^ 2 / (d : ℝ)) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [div_lt_iff₀ (mul_pos two_pos hσMin)] at hd_gt
    have hdiv : ℓ ^ 2 / (2 * (d : ℝ)) < σMinSq := by
      rw [div_lt_iff₀ (mul_pos two_pos hd_pos)]
      linarith
    have hrew : (1 / 2 : ℝ) * (ℓ ^ 2 / (d : ℝ)) = ℓ ^ 2 / (2 * (d : ℝ)) := by ring
    linarith
  have hlow : (σMinSq - (1 / 2 : ℝ) * (ℓ ^ 2 / (d : ℝ))) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (targetCovMatrix p_d *ᵥ v) -
        (1 / 2 : ℝ) * (v ⬝ᵥ (acceptedIncrementMatrix p_d Φ_d *ᵥ v)) := by
    linarith
  exact (mul_pos hcoef hv_pos).trans_le hlow

end Papers.arxiv_2511_10967

end
