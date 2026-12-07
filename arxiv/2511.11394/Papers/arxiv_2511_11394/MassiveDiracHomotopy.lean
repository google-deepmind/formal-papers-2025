module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Relaxation
   toward an Ideal Chern Band through Coupling to a Markovian Bath", arXiv:2511.11394 (v2),
   https://arxiv.org/abs/2511.11394, DOI: https://doi.org/10.1103/d766-sns5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11394.Defs
public import Papers.arxiv_2511_11394.BandGeometry
public import Papers.arxiv_2511_11394.MassiveDiracLLG
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Massive Dirac Berry Curvature and Bloch-Sphere Homotopy Invariance

Formalizes the nonvanishing spectral gap, exact Berry curvature density, and Bloch-sphere
homotopy invariance of the Chern number for the two-band massive Dirac model in Bruno Mera and
Tomoki Ozawa, *Relaxation toward an Ideal Chern Band through Coupling to a Markovian Bath*
(`arXiv:2511.11394v2`, Paragraph 7, `arxiv_v2.tex:219-242`), using standard Lean axioms:

1. **Gap nonvanishing and Berry curvature**: nonvanishing gap for $M \notin \{-2, 0, 2\}$ and the
   exact normalized Bloch-vector Berry curvature formula
   $F_{12}(\mathbf{k}) = (M \cos k_0 \cos k_1 - \cos k_0 - \cos k_1) / |\vec{d}(\mathbf{k})|^3$.
2. **Bloch-sphere homotopy invariance**: exact divergence identity for smooth $2\pi$-periodic
   unit-vector homotopies on $\mathrm{BZ}^2$, yielding $\mathcal{C}(M) = 0$ for $M < -2$ and
   constancy of $\mathcal{C}(M)$ on $(-2, 0)$.
-/

public section

namespace Papers.arxiv_2511_11394

open Matrix Complex MeasureTheory Filter

/-! ### 1. Nonvanishing Gap and Exact Massive Dirac Berry Curvature -/

private lemma dotProduct_self_fin3 (v : Fin 3 → ℝ) :
    v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma dotProduct_self_nonneg_fin3 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_fin3]; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1),
    mul_self_nonneg (v 2)]

/-- For any mass parameter $M \notin \{-2, 0, 2\}$, the massive Dirac Bloch vector has strictly
positive squared norm everywhere on $\mathbb{R}^2$. -/
theorem dotProduct_massiveDiracVec_self_pos {M : ℝ} (hM : M ≠ -2 ∧ M ≠ 0 ∧ M ≠ 2)
    (k : Fin 2 → ℝ) : 0 < massiveDiracVec M k ⬝ᵥ massiveDiracVec M k := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg_fin3 _) fun hzero ↦ ?_
  have hexp : Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 +
      (M - Real.cos (k 0) - Real.cos (k 1)) ^ 2 = 0 := by
    simpa [sq] using (dotProduct_self_fin3 (massiveDiracVec M k)).symm.trans hzero.symm
  have hnn0 := sq_nonneg (Real.sin (k 0))
  have hnn1 := sq_nonneg (Real.sin (k 1))
  have hnn2 := sq_nonneg (M - Real.cos (k 0) - Real.cos (k 1))
  have hs0 : Real.sin (k 0) = 0 := sq_eq_zero_iff.mp (by linarith)
  have hs1 : Real.sin (k 1) = 0 := sq_eq_zero_iff.mp (by linarith)
  have hv2 : M - Real.cos (k 0) - Real.cos (k 1) = 0 := sq_eq_zero_iff.mp (by linarith)
  have hc0 : Real.cos (k 0) = 1 ∨ Real.cos (k 0) = -1 :=
    sq_eq_one_iff.mp (by linarith [Real.sin_sq_add_cos_sq (k 0), sq_eq_zero_iff.mpr hs0])
  have hc1 : Real.cos (k 1) = 1 ∨ Real.cos (k 1) = -1 :=
    sq_eq_one_iff.mp (by linarith [Real.sin_sq_add_cos_sq (k 1), sq_eq_zero_iff.mpr hs1])
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
  · exact hM.2.2 (by linarith)
  · exact hM.2.1 (by linarith)
  · exact hM.2.1 (by linarith)
  · exact hM.1 (by linarith)

/-- For all $M \in (-2, 0)$, the massive Dirac Bloch vector never vanishes. -/
theorem dotProduct_massiveDiracVec_self_pos_of_Ioo {M : ℝ} (hM : M ∈ Set.Ioo (-2 : ℝ) 0)
    (k : Fin 2 → ℝ) : 0 < massiveDiracVec M k ⬝ᵥ massiveDiracVec M k :=
  dotProduct_massiveDiracVec_self_pos ⟨by linarith [hM.1], by linarith [hM.2], by linarith [hM.2]⟩ k

/-- For all $M < -2$, the massive Dirac Bloch vector never vanishes. -/
theorem dotProduct_massiveDiracVec_self_pos_of_lt_neg_two {M : ℝ} (hM : M < -2) (k : Fin 2 → ℝ) :
    0 < massiveDiracVec M k ⬝ᵥ massiveDiracVec M k :=
  dotProduct_massiveDiracVec_self_pos ⟨by linarith, by linarith, by linarith⟩ k

private lemma dot_cross_smul_add (c a₀ a₁ : ℝ) (d v₀ v₁ : Fin 3 → ℝ) :
    (c • d) ⬝ᵥ ((a₀ • d + c • v₀) ⨯₃ (a₁ • d + c • v₁)) = c ^ 3 * (d ⬝ᵥ (v₀ ⨯₃ v₁)) := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring

private lemma hasDerivAt_dotProduct_self {v : ℝ → Fin 3 → ℝ} {dv : Fin 3 → ℝ} {t : ℝ}
    (hv : ∀ a, HasDerivAt (fun s ↦ v s a) (dv a) t) :
    HasDerivAt (fun s ↦ v s ⬝ᵥ v s) (2 * (v t ⬝ᵥ dv)) t := by
  rw [show (fun s ↦ v s ⬝ᵥ v s) = fun s ↦ v s 0 * v s 0 + v s 1 * v s 1 + v s 2 * v s 2 from
    funext fun s ↦ dotProduct_self_fin3 (v s)]
  refine ((((hv 0).fun_mul (hv 0)).fun_add ((hv 1).fun_mul (hv 1))).fun_add
    ((hv 2).fun_mul (hv 2))).congr_deriv ?_
  simp [dotProduct, Fin.sum_univ_three]; ring

private lemma differentiableAt_neg_inv_sqrt_dot {d : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {k : Fin 2 → ℝ} {i : Fin 2} (hpos : 0 < d k ⬝ᵥ d k)
    (hdiff : ∀ a : Fin 3, DifferentiableAt ℝ (fun s ↦ d (Function.update k i s) a) (k i)) :
    DifferentiableAt ℝ
      (fun s ↦ -(Real.sqrt (d (Function.update k i s) ⬝ᵥ d (Function.update k i s)))⁻¹) (k i) := by
  have hdot : DifferentiableAt ℝ
      (fun s ↦ d (Function.update k i s) ⬝ᵥ d (Function.update k i s)) (k i) :=
    (hasDerivAt_dotProduct_self (fun a ↦ (hdiff a).hasDerivAt)).differentiableAt
  have hne : d (Function.update k i (k i)) ⬝ᵥ d (Function.update k i (k i)) ≠ 0 := by
    rw [Function.update_eq_self]; exact hpos.ne'
  exact ((hdot.sqrt hne).inv
    (by rw [Function.update_eq_self]; exact (Real.sqrt_pos.mpr hpos).ne')).neg

/-- Exact Berry curvature formula for a normalized Bloch vector
$\vec{n}(\mathbf{k}) = -|\vec{d}(\mathbf{k})|^{-1} \vec{d}(\mathbf{k})$:
$-\vec{n} \cdot (\partial_0 \vec{n} \times \partial_1 \vec{n}) =
\vec{d} \cdot (\partial_0 \vec{d} \times \partial_1 \vec{d}) / |\vec{d}|^3$. -/
theorem berryCurvature_normalized_vec (d n : (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (hn : ∀ x, n x = (-(Real.sqrt (d x ⬝ᵥ d x))⁻¹) • d x) (k : Fin 2 → ℝ)
    (hpos : 0 < d k ⬝ᵥ d k)
    (hdiff : ∀ r : Fin 2, ∀ a : Fin 3,
      DifferentiableAt ℝ (fun s ↦ d (Function.update k r s) a) (k r)) :
    -(n k ⬝ᵥ (partialDeriv 0 n k ⨯₃ partialDeriv 1 n k)) =
      (d k ⬝ᵥ (partialDeriv 0 d k ⨯₃ partialDeriv 1 d k)) / (Real.sqrt (d k ⬝ᵥ d k)) ^ 3 := by
  let c : (Fin 2 → ℝ) → ℝ := fun x ↦ -(Real.sqrt (d x ⬝ᵥ d x))⁻¹
  have hpart : ∀ r : Fin 2, partialDeriv r n k =
      partialDeriv r c k • d k + c k • partialDeriv r d k := fun r ↦ by
    have hc : HasDerivAt (fun s ↦ c (Function.update k r s)) (partialDeriv r c k) (k r) := by
      rw [partialDeriv_def]; exact (differentiableAt_neg_inv_sqrt_dot hpos (hdiff r)).hasDerivAt
    have hd : HasDerivAt (fun s ↦ d (Function.update k r s)) (partialDeriv r d k) (k r) := by
      have hpi := hasDerivAt_pi.mpr fun a ↦ (hdiff r a).hasDerivAt
      rw [partialDeriv_def, hpi.deriv]; exact hpi
    have hsmul := hc.smul hd
    rw [Function.update_eq_self, add_comm] at hsmul
    rw [partialDeriv_def, show (fun s ↦ n (Function.update k r s)) =
      fun s ↦ c (Function.update k r s) • d (Function.update k r s) from funext fun s ↦ hn _]
    exact hsmul.deriv
  rw [hn k, hpart 0, hpart 1, dot_cross_smul_add]
  have hne : Real.sqrt (d k ⬝ᵥ d k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma partialDeriv_zero_massiveDiracVec (M : ℝ) (k : Fin 2 → ℝ) :
    partialDeriv 0 (massiveDiracVec M) k = ![Real.cos (k 0), 0, Real.sin (k 0)] := by
  have hpi : HasDerivAt (fun s ↦ massiveDiracVec M (Function.update k 0 s))
      ![Real.cos (k 0), 0, Real.sin (k 0)] (k 0) := by
    refine hasDerivAt_pi.mpr fun a ↦ ?_
    fin_cases a
    · simpa [massiveDiracVec_def] using Real.hasDerivAt_sin (k 0)
    · simpa [massiveDiracVec_def] using hasDerivAt_const (k 0) (Real.sin (k 1))
    · have h := ((hasDerivAt_const (k 0) M).fun_sub (Real.hasDerivAt_cos (k 0))).fun_sub
        (hasDerivAt_const (k 0) (Real.cos (k 1)))
      simpa [massiveDiracVec_def] using h.congr_deriv (by ring)
  rw [partialDeriv_def]; exact hpi.deriv

private lemma partialDeriv_one_massiveDiracVec (M : ℝ) (k : Fin 2 → ℝ) :
    partialDeriv 1 (massiveDiracVec M) k = ![0, Real.cos (k 1), Real.sin (k 1)] := by
  have hpi : HasDerivAt (fun s ↦ massiveDiracVec M (Function.update k 1 s))
      ![0, Real.cos (k 1), Real.sin (k 1)] (k 1) := by
    refine hasDerivAt_pi.mpr fun a ↦ ?_
    fin_cases a
    · simpa [massiveDiracVec_def] using hasDerivAt_const (k 1) (Real.sin (k 0))
    · simpa [massiveDiracVec_def] using Real.hasDerivAt_sin (k 1)
    · have h := ((hasDerivAt_const (k 1) M).fun_sub
        (hasDerivAt_const (k 1) (Real.cos (k 0)))).fun_sub (Real.hasDerivAt_cos (k 1))
      simpa [massiveDiracVec_def] using h.congr_deriv (by ring)
  rw [partialDeriv_def]; exact hpi.deriv

private lemma differentiableAt_massiveDiracVec_update (M : ℝ) (k : Fin 2 → ℝ) (r : Fin 2)
    (a : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ massiveDiracVec M (Function.update k r s) a) (k r) := by
  fin_cases r <;> fin_cases a <;> simp

private lemma differentiableAt_massiveDiracInitialVec_update {M : ℝ} {k : Fin 2 → ℝ}
    (hpos : 0 < massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) (r : Fin 2) (a : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ massiveDiracInitialVec M (Function.update k r s) a) (k r) := by
  rw [show (fun s ↦ massiveDiracInitialVec M (Function.update k r s) a) =
      fun s ↦ (-(Real.sqrt (massiveDiracVec M (Function.update k r s) ⬝ᵥ
          massiveDiracVec M (Function.update k r s)))⁻¹) *
        massiveDiracVec M (Function.update k r s) a from
    funext fun s ↦ by rw [massiveDiracInitialVec_def]; rfl]
  exact (differentiableAt_neg_inv_sqrt_dot hpos
    (differentiableAt_massiveDiracVec_update M k r)).mul
    (differentiableAt_massiveDiracVec_update M k r a)

/-- Exact triple product for the massive Dirac Bloch vector:
$\vec{d}(\mathbf{k}) \cdot (\partial_0 \vec{d}(\mathbf{k}) \times \partial_1 \vec{d}(\mathbf{k}))
= M \cos k_0 \cos k_1 - \cos k_0 - \cos k_1$. -/
theorem tripleProduct_massiveDiracVec (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracVec M k ⬝ᵥ
        (partialDeriv 0 (massiveDiracVec M) k ⨯₃ partialDeriv 1 (massiveDiracVec M) k) =
      M * Real.cos (k 0) * Real.cos (k 1) - Real.cos (k 0) - Real.cos (k 1) := by
  rw [partialDeriv_zero_massiveDiracVec, partialDeriv_one_massiveDiracVec]
  simp [massiveDiracVec_def, dotProduct, crossProduct, Fin.sum_univ_three]
  linear_combination -(Real.cos (k 1)) * Real.sin_sq_add_cos_sq (k 0) -
    Real.cos (k 0) * Real.sin_sq_add_cos_sq (k 1)

/-- Exact Berry curvature of the massive Dirac lower band whenever $|\vec{d}(\mathbf{k})|^2 > 0$. -/
theorem bzBerryCurvature_massiveDirac {M : ℝ} {k : Fin 2 → ℝ}
    (hpos : 0 < massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) :
    bzBerryCurvature (fun x ↦ blochProjector (massiveDiracInitialVec M x)) k =
      (M * Real.cos (k 0) * Real.cos (k 1) - Real.cos (k 0) - Real.cos (k 1)) /
        (Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k)) ^ 3 := by
  rw [bzBerryCurvature_blochProjector (massiveDiracInitialVec M) k
    (differentiableAt_massiveDiracInitialVec_update hpos),
    berryCurvature_normalized_vec (massiveDiracVec M) (massiveDiracInitialVec M)
      (massiveDiracInitialVec_def M) k hpos (differentiableAt_massiveDiracVec_update M k),
    tripleProduct_massiveDiracVec]

/-! ### 2. Homotopy Invariance of the Bloch-Sphere Chern Number -/

private lemma dot_self_mul_triple (n v w u : Fin 3 → ℝ) :
    (n ⬝ᵥ n) * (v ⬝ᵥ (w ⨯₃ u)) = (n ⬝ᵥ v) * (n ⬝ᵥ (w ⨯₃ u)) +
      (n ⬝ᵥ w) * (n ⬝ᵥ (u ⨯₃ v)) + (n ⬝ᵥ u) * (n ⬝ᵥ (v ⨯₃ w)) := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring

private lemma triple_eq_zero_of_orth_unit {n v w u : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hv : n ⬝ᵥ v = 0) (hw : n ⬝ᵥ w = 0) (hu : n ⬝ᵥ u = 0) : v ⬝ᵥ (w ⨯₃ u) = 0 := by
  have h := dot_self_mul_triple n v w u; rw [hn, hv, hw, hu] at h; linarith

private lemma hasDerivAt_dot_cross {a b c : ℝ → Fin 3 → ℝ} {da db dc : Fin 3 → ℝ} {t : ℝ}
    (ha : ∀ i, HasDerivAt (fun s ↦ a s i) (da i) t)
    (hb : ∀ i, HasDerivAt (fun s ↦ b s i) (db i) t)
    (hc : ∀ i, HasDerivAt (fun s ↦ c s i) (dc i) t) :
    HasDerivAt (fun s ↦ a s ⬝ᵥ (b s ⨯₃ c s))
      (da ⬝ᵥ (b t ⨯₃ c t) + a t ⬝ᵥ (db ⨯₃ c t) + a t ⬝ᵥ (b t ⨯₃ dc)) t := by
  have hcross : ∀ i, HasDerivAt (fun s ↦ (b s ⨯₃ c s) i) ((db ⨯₃ c t + b t ⨯₃ dc) i) t := by
    intro i; fin_cases i <;>
      simpa [crossProduct] using
        (((hb _).fun_mul (hc _)).fun_sub ((hb _).fun_mul (hc _))).congr_deriv (by ring)
  have hdot : HasDerivAt (fun s ↦ ∑ i : Fin 3, a s i * (b s ⨯₃ c s) i)
      (∑ i : Fin 3, (da i * (b t ⨯₃ c t) i + a t i * (db ⨯₃ c t + b t ⨯₃ dc) i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (ha i).fun_mul (hcross i)
  refine hdot.congr_deriv ?_; simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring

private lemma continuousOn_dot_cross {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b c : X → Fin 3 → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hc : ContinuousOn c s) : ContinuousOn (fun x ↦ a x ⬝ᵥ (b x ⨯₃ c x)) s := by
  have hpa : ∀ i : Fin 3, ContinuousOn (fun x ↦ a x i) s :=
    fun i ↦ (continuous_apply i).comp_continuousOn ha
  have hpb : ∀ i : Fin 3, ContinuousOn (fun x ↦ b x i) s :=
    fun i ↦ (continuous_apply i).comp_continuousOn hb
  have hpc : ∀ i : Fin 3, ContinuousOn (fun x ↦ c x i) s :=
    fun i ↦ (continuous_apply i).comp_continuousOn hc
  simp_rw [dotProduct, crossProduct, Fin.sum_univ_three]; fun_prop

private lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma hasDerivAt_intervalIntegral_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ}
    (ht₀ : t₀ ∈ U) {a b : ℝ} {f f' : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (U ×ˢ Set.univ))
    (hf' : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2) (U ×ˢ Set.univ))
    (hderiv : ∀ t ∈ U, ∀ x : ℝ, HasDerivAt (fun s ↦ f s x) (f' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in a..b, f t x) (∫ x in a..b, f' t₀ x) t₀ := by
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  have hcb : Metric.closedBall t₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrsub
  have hK : IsCompact (Metric.closedBall t₀ (r / 2) ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall t₀ (r / 2)).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hf'.mono (Set.prod_mono hcb (Set.subset_univ _)))
  have hslice : ∀ {g : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (U ×ˢ Set.univ) →
      ∀ t ∈ U, Continuous (fun x ↦ g t x) := fun hg t ht ↦
    continuous_iff_continuousAt.mpr fun x ↦
      (hg.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).comp
        (continuousAt_const.prodMk continuousAt_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.closedBall t₀ (r / 2)) (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds t₀ (half_pos hrpos))
    (by filter_upwards [hU.mem_nhds ht₀] with t ht; exact (hslice hf t ht).aestronglyMeasurable)
    ((hslice hf t₀ ht₀).intervalIntegrable a b) (hslice hf' t₀ ht₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx t ht ↦ hC (t, x) ⟨ht, Set.uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ t ht ↦ hderiv t (hcb ht) x)).2

private lemma hasDerivAt_bzIntegral_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ}
    (ht₀ : t₀ ∈ U) {F F' : ℝ → (Fin 2 → ℝ) → ℝ}
    (hF : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ F p.1 p.2) (U ×ˢ Set.univ))
    (hF' : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ F' p.1 p.2) (U ×ˢ Set.univ))
    (hderiv : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, HasDerivAt (fun s ↦ F s k) (F' t k) t) :
    HasDerivAt (fun t ↦ bzIntegral (F t)) (bzIntegral (F' t₀)) t₀ := by
  have hmk : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (![q.1.2, q.2] : Fin 2 → ℝ))) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_snd.comp continuous_fst; exact continuous_snd])
  have hparam : ∀ (G : ℝ → (Fin 2 → ℝ) → ℝ),
      ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ G p.1 p.2) (U ×ˢ Set.univ) →
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), G p.1 ![p.2, k₁])
        (U ×ˢ Set.univ) := fun G hG ↦ by
    have hComp : ContinuousOn (Function.uncurry fun (p : ℝ × ℝ) (k₁ : ℝ) ↦ G p.1 ![p.2, k₁])
        ((U ×ˢ Set.univ) ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
      hG.comp hmk.continuousOn fun q hq ↦ ⟨hq.1.1, trivial⟩
    exact contDiffOn_zero.mp
      ((contDiffOn_zero.mpr hComp : ContDiffOn ℝ (0 : WithTop ℕ∞) _ _).parametric_intervalIntegral
        (hU.prod isOpen_univ))
  have hinner : ∀ t ∈ U, ∀ k₀ : ℝ,
      HasDerivAt (fun s ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F s ![k₀, k₁])
        (∫ k₁ in (0 : ℝ)..(2 * Real.pi), F' t ![k₀, k₁]) t := fun t ht k₀ ↦ by
    have hslice : Continuous (fun p : ℝ × ℝ ↦ (p.1, (![k₀, p.2] : Fin 2 → ℝ))) :=
      continuous_fst.prodMk (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_const; exact continuous_snd])
    exact hasDerivAt_intervalIntegral_of_continuousOn hU ht
      (hF.comp (hslice.continuousOn (s := U ×ˢ Set.univ)) fun p hp ↦ ⟨hp.1, trivial⟩)
      (hF'.comp (hslice.continuousOn (s := U ×ˢ Set.univ)) fun p hp ↦ ⟨hp.1, trivial⟩)
      (fun s hs k₁ ↦ hderiv s hs ![k₀, k₁])
  simpa only [bzIntegral_def] using
    hasDerivAt_intervalIntegral_of_continuousOn hU ht₀ (hparam F hF) (hparam F' hF') hinner

private lemma hasDerivAt_fst_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × (Fin 2 → ℝ) → E} {t : ℝ} {k : Fin 2 → ℝ} (hg : DifferentiableAt ℝ g (t, k)) :
    HasDerivAt (fun s : ℝ ↦ g (s, k)) (fderiv ℝ g (t, k) (1, 0)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t k))

private lemma hasDerivAt_update_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × (Fin 2 → ℝ) → E} {t : ℝ} {k : Fin 2 → ℝ} (i : Fin 2)
    (hg : DifferentiableAt ℝ g (t, k)) :
    HasDerivAt (fun s : ℝ ↦ g (t, Function.update k i s))
      (fderiv ℝ g (t, k) (0, Pi.single i (1 : ℝ))) (k i) := by
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update k i s) (Pi.single i (1 : ℝ)) (k i) := by
    rw [show (fun s : ℝ ↦ Function.update k i s) = fun s ↦ k + (s - k i) • Pi.single i (1 : ℝ) from
      funext fun s ↦ funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]]
    simpa using (hasDerivAt_const (k i) k).fun_add
      (((hasDerivAt_id' (k i)).fun_sub (hasDerivAt_const (k i) (k i))).smul_const (Pi.single i 1))
  exact (show HasFDerivAt g (fderiv ℝ g (t, k)) (t, Function.update k i (k i)) by
    simpa using hg.hasFDerivAt).comp_hasDerivAt (k i) ((hasDerivAt_const (k i) t).prodMk hupd)

private lemma fderiv_clm_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℝ × (Fin 2 → ℝ) → E} {p v w : ℝ × (Fin 2 → ℝ)}
    (hd : DifferentiableAt ℝ (fderiv ℝ N) p) :
    fderiv ℝ (fun q ↦ fderiv ℝ N q v) p w = fderiv ℝ (fderiv ℝ N) p w v := by
  simpa using congrArg (fun L ↦ L w) (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv

private lemma hasDerivAt_bzChernNumber_homotopy_zero {U : Set ℝ} (hU : IsOpen U)
    {n : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hSmooth : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ n p.1 p.2) (U ×ˢ Set.univ))
    (hUnit : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, n t k ⬝ᵥ n t k = 1)
    (hPer : ∀ t ∈ U, IsBZPeriodic (n t)) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t ↦ bzIntegral (fun k ↦
      n t k ⬝ᵥ (partialDeriv 0 (n t) k ⨯₃ partialDeriv 1 (n t) k))) 0 t₀ := by
  let N : ℝ × (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun p ↦ n p.1 p.2
  let et : ℝ × (Fin 2 → ℝ) := (1, 0)
  let e0 : ℝ × (Fin 2 → ℝ) := (0, Pi.single 0 (1 : ℝ))
  let e1 : ℝ × (Fin 2 → ℝ) := (0, Pi.single 1 (1 : ℝ))
  have hUopen : IsOpen (U ×ˢ (Set.univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
  have hC2at : ∀ p ∈ U ×ˢ (Set.univ : Set (Fin 2 → ℝ)), ContDiffAt ℝ 2 N p :=
    fun p hp ↦ hSmooth.contDiffAt (hUopen.mem_nhds hp)
  have hDiffN : ∀ p ∈ U ×ˢ (Set.univ : Set (Fin 2 → ℝ)), DifferentiableAt ℝ N p :=
    fun p hp ↦ (hC2at p hp).differentiableAt (by norm_num)
  have hC1dN : ContDiffOn ℝ 1 (fderiv ℝ N) (U ×ˢ Set.univ) :=
    hSmooth.fderiv_of_isOpen hUopen (by norm_num)
  have hDiffdN : ∀ p ∈ U ×ˢ (Set.univ : Set (Fin 2 → ℝ)), DifferentiableAt ℝ (fderiv ℝ N) p :=
    fun p hp ↦ (hC1dN.contDiffAt (hUopen.mem_nhds hp)).differentiableAt one_ne_zero
  have hContN : ContinuousOn N (U ×ˢ Set.univ) := hSmooth.continuousOn
  have hContdN : ContinuousOn (fderiv ℝ N) (U ×ˢ Set.univ) := hC1dN.continuousOn
  have hContddN : ContinuousOn (fderiv ℝ (fderiv ℝ N)) (U ×ˢ Set.univ) :=
    (hC1dN.fderiv_of_isOpen hUopen (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hPartEq : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, ∀ i : Fin 2,
      partialDeriv i (n t) k = fderiv ℝ N (t, k) (0, Pi.single i (1 : ℝ)) := fun t ht k i ↦ by
    rw [partialDeriv_def]; exact (hasDerivAt_update_prod i (hDiffN (t, k) ⟨ht, trivial⟩)).deriv
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun t k ↦
    N (t, k) ⬝ᵥ (fderiv ℝ N (t, k) e0 ⨯₃ fderiv ℝ N (t, k) e1)
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun t k ↦
    fderiv ℝ N (t, k) et ⬝ᵥ (fderiv ℝ N (t, k) e0 ⨯₃ fderiv ℝ N (t, k) e1) +
      N (t, k) ⬝ᵥ (fderiv ℝ (fderiv ℝ N) (t, k) et e0 ⨯₃ fderiv ℝ N (t, k) e1) +
      N (t, k) ⬝ᵥ (fderiv ℝ N (t, k) e0 ⨯₃ fderiv ℝ (fderiv ℝ N) (t, k) et e1)
  have hEvEq : (fun t ↦ bzIntegral (fun k ↦
      n t k ⬝ᵥ (partialDeriv 0 (n t) k ⨯₃ partialDeriv 1 (n t) k))) =ᶠ[nhds t₀]
      fun t ↦ bzIntegral (F t) := by
    filter_upwards [hU.mem_nhds ht₀] with t ht
    congr 1; funext k; simp only [F, N, e0, e1, hPartEq t ht k 0, hPartEq t ht k 1]
  have hcd1 : ∀ v, ContinuousOn (fun p ↦ fderiv ℝ N p v) (U ×ˢ Set.univ) :=
    fun v ↦ hContdN.clm_apply continuousOn_const
  have hcd2 : ∀ v w, ContinuousOn (fun p ↦ fderiv ℝ (fderiv ℝ N) p v w) (U ×ˢ Set.univ) :=
    fun v w ↦ (hContddN.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hFcont : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ F p.1 p.2) (U ×ˢ Set.univ) :=
    continuousOn_dot_cross hContN (hcd1 e0) (hcd1 e1)
  have hF'cont : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ F' p.1 p.2) (U ×ˢ Set.univ) :=
    ((continuousOn_dot_cross (hcd1 et) (hcd1 e0) (hcd1 e1)).add
      (continuousOn_dot_cross hContN (hcd2 et e0) (hcd1 e1))).add
      (continuousOn_dot_cross hContN (hcd1 e0) (hcd2 et e1))
  have hdt_dN : ∀ t ∈ U, ∀ k v a,
      HasDerivAt (fun s ↦ fderiv ℝ N (s, k) v a) (fderiv ℝ (fderiv ℝ N) (t, k) et v a) t := by
    intro t ht k v a
    have hp : (t, k) ∈ U ×ˢ (Set.univ : Set (Fin 2 → ℝ)) := ⟨ht, trivial⟩
    have h1 := hasDerivAt_fst_of_fderiv ((hDiffdN (t, k) hp).clm_apply (differentiableAt_const v))
    rw [fderiv_clm_apply_const (hDiffdN (t, k) hp)] at h1
    exact (hasDerivAt_pi.mp h1) a
  have hFderiv : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, HasDerivAt (fun s ↦ F s k) (F' t k) t := fun t ht k ↦
    hasDerivAt_dot_cross
      (fun a ↦ (hasDerivAt_pi.mp (hasDerivAt_fst_of_fderiv (hDiffN (t, k) ⟨ht, trivial⟩))) a)
      (hdt_dN t ht k e0) (hdt_dN t ht k e1)
  have hMain := hasDerivAt_bzIntegral_of_continuousOn hU ht₀ hFcont hF'cont hFderiv
  let A0 : (Fin 2 → ℝ) → ℝ := fun k ↦ N (t₀, k) ⬝ᵥ (fderiv ℝ N (t₀, k) et ⨯₃ fderiv ℝ N (t₀, k) e1)
  let A1 : (Fin 2 → ℝ) → ℝ := fun k ↦ N (t₀, k) ⬝ᵥ (fderiv ℝ N (t₀, k) e0 ⨯₃ fderiv ℝ N (t₀, k) et)
  let dA0 : (Fin 2 → ℝ) → ℝ := fun k ↦
    fderiv ℝ N (t₀, k) e0 ⬝ᵥ (fderiv ℝ N (t₀, k) et ⨯₃ fderiv ℝ N (t₀, k) e1) +
      N (t₀, k) ⬝ᵥ (fderiv ℝ (fderiv ℝ N) (t₀, k) e0 et ⨯₃ fderiv ℝ N (t₀, k) e1) +
      N (t₀, k) ⬝ᵥ (fderiv ℝ N (t₀, k) et ⨯₃ fderiv ℝ (fderiv ℝ N) (t₀, k) e0 e1)
  let dA1 : (Fin 2 → ℝ) → ℝ := fun k ↦
    fderiv ℝ N (t₀, k) e1 ⬝ᵥ (fderiv ℝ N (t₀, k) e0 ⨯₃ fderiv ℝ N (t₀, k) et) +
      N (t₀, k) ⬝ᵥ (fderiv ℝ (fderiv ℝ N) (t₀, k) e1 e0 ⨯₃ fderiv ℝ N (t₀, k) et) +
      N (t₀, k) ⬝ᵥ (fderiv ℝ N (t₀, k) e0 ⨯₃ fderiv ℝ (fderiv ℝ N) (t₀, k) e1 et)
  have hOrth : ∀ k : Fin 2 → ℝ, N (t₀, k) ⬝ᵥ fderiv ℝ N (t₀, k) et = 0 ∧
      N (t₀, k) ⬝ᵥ fderiv ℝ N (t₀, k) e0 = 0 ∧ N (t₀, k) ⬝ᵥ fderiv ℝ N (t₀, k) e1 = 0 := by
    intro k
    have hp : (t₀, k) ∈ U ×ˢ (Set.univ : Set (Fin 2 → ℝ)) := ⟨ht₀, trivial⟩
    have hdt := (hasDerivAt_dotProduct_self fun a ↦
      (hasDerivAt_pi.mp (hasDerivAt_fst_of_fderiv (hDiffN (t₀, k) hp))) a).unique
      ((hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds ht₀] with s hs; exact hUnit s hs k))
    have hdi : ∀ i : Fin 2, N (t₀, k) ⬝ᵥ fderiv ℝ N (t₀, k) (0, Pi.single i (1 : ℝ)) = 0 := by
      intro i
      have h1 := hasDerivAt_dotProduct_self fun a ↦
        (hasDerivAt_pi.mp (hasDerivAt_update_prod i (hDiffN (t₀, k) hp))) a
      simp only [Function.update_eq_self] at h1
      have h0 : HasDerivAt (fun s ↦ N (t₀, Function.update k i s) ⬝ᵥ
          N (t₀, Function.update k i s)) 0 (k i) :=
        (hasDerivAt_const (k i) (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ hUnit t₀ ht₀ _)
      linarith [h1.unique h0]
    exact ⟨by linarith, hdi 0, hdi 1⟩
  have hDiv : ∀ k : Fin 2 → ℝ, F' t₀ k = dA0 k + dA1 k := by
    intro k
    have hsymm := (hC2at (t₀, k) ⟨ht₀, trivial⟩).isSymmSndFDerivAt (by simp)
    obtain ⟨hot, ho0, ho1⟩ := hOrth k
    have htr0 := triple_eq_zero_of_orth_unit (hUnit t₀ ht₀ k) hot ho0 ho1
    have htr1 := triple_eq_zero_of_orth_unit (hUnit t₀ ht₀ k) ho0 hot ho1
    have htr2 := triple_eq_zero_of_orth_unit (hUnit t₀ ht₀ k) ho1 ho0 hot
    dsimp only [F', dA0, dA1]
    rw [htr0, htr1, htr2, hsymm.eq et e0, hsymm.eq et e1, hsymm.eq e0 e1]
    simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring
  have hdu_dN : ∀ (i : Fin 2) (k : Fin 2 → ℝ) (v : ℝ × (Fin 2 → ℝ)) (a : Fin 3),
      HasDerivAt (fun s ↦ fderiv ℝ N (t₀, Function.update k i s) v a)
        (fderiv ℝ (fderiv ℝ N) (t₀, k) (0, Pi.single i (1 : ℝ)) v a) (k i) := by
    intro i k v a
    have hp : (t₀, k) ∈ U ×ˢ (Set.univ : Set (Fin 2 → ℝ)) := ⟨ht₀, trivial⟩
    have h1 := hasDerivAt_update_prod i ((hDiffdN (t₀, k) hp).clm_apply (differentiableAt_const v))
    rw [fderiv_clm_apply_const (hDiffdN (t₀, k) hp)] at h1
    exact (hasDerivAt_pi.mp h1) a
  have hHasD0 : ∀ k₀ k₁ : ℝ, HasDerivAt (fun x ↦ A0 ![x, k₁]) (dA0 ![k₀, k₁]) k₀ := by
    intro k₀ k₁
    have hu : ∀ x, Function.update (![k₀, k₁] : Fin 2 → ℝ) 0 x = ![x, k₁] := fun x ↦ by
      ext i; fin_cases i <;> simp
    refine hasDerivAt_dot_cross ?_ ?_ ?_
    · intro a; simpa only [Fin.isValue, hu, Matrix.cons_val_zero] using
        (hasDerivAt_pi.mp (hasDerivAt_update_prod 0 (hDiffN (t₀, ![k₀, k₁]) ⟨ht₀, trivial⟩))) a
    · intro a; simpa only [Fin.isValue, hu, Matrix.cons_val_zero] using hdu_dN 0 ![k₀, k₁] et a
    · intro a; simpa only [Fin.isValue, hu, Matrix.cons_val_zero] using hdu_dN 0 ![k₀, k₁] e1 a
  have hHasD1 : ∀ k₀ k₁ : ℝ, HasDerivAt (fun y ↦ A1 ![k₀, y]) (dA1 ![k₀, k₁]) k₁ := by
    intro k₀ k₁
    have hu : ∀ y, Function.update (![k₀, k₁] : Fin 2 → ℝ) 1 y = ![k₀, y] := fun y ↦ by
      ext i; fin_cases i <;> simp
    refine hasDerivAt_dot_cross ?_ ?_ ?_
    · intro a; simpa only [Fin.isValue, hu, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (hasDerivAt_pi.mp (hasDerivAt_update_prod 1 (hDiffN (t₀, ![k₀, k₁]) ⟨ht₀, trivial⟩))) a
    · intro a; simpa only [Fin.isValue, hu, Matrix.cons_val_one, Matrix.cons_val_zero] using
        hdu_dN 1 ![k₀, k₁] e0 a
    · intro a; simpa only [Fin.isValue, hu, Matrix.cons_val_one, Matrix.cons_val_zero] using
        hdu_dN 1 ![k₀, k₁] et a
  have hCont_slice : ∀ {g : ℝ × (Fin 2 → ℝ) → ℝ}, ContinuousOn g (U ×ˢ Set.univ) →
      Continuous (fun k : Fin 2 → ℝ ↦ g (t₀, k)) := fun hg ↦
    continuous_iff_continuousAt.mpr fun k ↦
      (hg.continuousAt (hUopen.mem_nhds ⟨ht₀, trivial⟩)).comp
        (continuousAt_const.prodMk continuousAt_id)
  have hCont_dA0 : Continuous dA0 :=
    hCont_slice (((continuousOn_dot_cross (hcd1 e0) (hcd1 et) (hcd1 e1)).add
      (continuousOn_dot_cross hContN (hcd2 e0 et) (hcd1 e1))).add
      (continuousOn_dot_cross hContN (hcd1 et) (hcd2 e0 e1)))
  have hCont_dA1 : Continuous dA1 :=
    hCont_slice (((continuousOn_dot_cross (hcd1 e1) (hcd1 e0) (hcd1 et)).add
      (continuousOn_dot_cross hContN (hcd2 e1 e0) (hcd1 et))).add
      (continuousOn_dot_cross hContN (hcd1 e0) (hcd2 e1 et)))
  have hPerA0 : ∀ k₁ : ℝ, A0 ![2 * Real.pi, k₁] = A0 ![0, k₁] := by
    intro k₁
    have hshift : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, N (t, ![k 0 + 2 * Real.pi, k 1]) = N (t, k) :=
      fun t ht k ↦ ((isBZPeriodic_iff _).mp (hPer t ht)).1 k
    have hN0 : N (t₀, ![2 * Real.pi, k₁]) = N (t₀, ![0, k₁]) := by
      simpa using hshift t₀ ht₀ ![0, k₁]
    have hNt : fderiv ℝ N (t₀, ![2 * Real.pi, k₁]) et = fderiv ℝ N (t₀, ![0, k₁]) et :=
      ((hasDerivAt_fst_of_fderiv (hDiffN (t₀, ![2 * Real.pi, k₁]) ⟨ht₀,
        trivial⟩)).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds ht₀] with s hs; simpa using (hshift s hs ![0,
          k₁]).symm)).unique
        (hasDerivAt_fst_of_fderiv (hDiffN (t₀, ![0, k₁]) ⟨ht₀, trivial⟩))
    have hN1 : fderiv ℝ N (t₀, ![2 * Real.pi, k₁]) e1 = fderiv ℝ N (t₀, ![0, k₁]) e1 := by
      have h1 := hasDerivAt_update_prod 1 (hDiffN (t₀, ![2 * Real.pi, k₁]) ⟨ht₀, trivial⟩)
      have h2 := hasDerivAt_update_prod 1 (hDiffN (t₀, ![0, k₁]) ⟨ht₀, trivial⟩)
      have heq : (fun y ↦ N (t₀, Function.update (![2 * Real.pi, k₁] : Fin 2 → ℝ) 1 y)) =
          fun y ↦ N (t₀, Function.update (![0, k₁] : Fin 2 → ℝ) 1 y) := funext fun y ↦ by
        have hu1 : Function.update (![2 * Real.pi, k₁] : Fin 2 → ℝ) 1 y = ![2 * Real.pi, y] := by
          ext i; fin_cases i <;> simp
        have hu2 : Function.update (![0, k₁] : Fin 2 → ℝ) 1 y = ![0, y] := by
          ext i; fin_cases i <;> simp
        rw [hu1, hu2]; simpa using hshift t₀ ht₀ ![0, y]
      rw [heq] at h1; exact h1.unique h2
    dsimp only [A0]; rw [hN0, hNt, hN1]
  have hPerA1 : ∀ k₀ : ℝ, A1 ![k₀, 2 * Real.pi] = A1 ![k₀, 0] := by
    intro k₀
    have hshift : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, N (t, ![k 0, k 1 + 2 * Real.pi]) = N (t, k) :=
      fun t ht k ↦ ((isBZPeriodic_iff _).mp (hPer t ht)).2 k
    have hN0 : N (t₀, ![k₀, 2 * Real.pi]) = N (t₀, ![k₀, 0]) := by
      simpa using hshift t₀ ht₀ ![k₀, 0]
    have hNt : fderiv ℝ N (t₀, ![k₀, 2 * Real.pi]) et = fderiv ℝ N (t₀, ![k₀, 0]) et :=
      ((hasDerivAt_fst_of_fderiv (hDiffN (t₀, ![k₀, 2 * Real.pi]) ⟨ht₀,
        trivial⟩)).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds ht₀] with s hs; simpa using (hshift s hs ![k₀,
          0]).symm)).unique
        (hasDerivAt_fst_of_fderiv (hDiffN (t₀, ![k₀, 0]) ⟨ht₀, trivial⟩))
    have hN0d : fderiv ℝ N (t₀, ![k₀, 2 * Real.pi]) e0 = fderiv ℝ N (t₀, ![k₀, 0]) e0 := by
      have h1 := hasDerivAt_update_prod 0 (hDiffN (t₀, ![k₀, 2 * Real.pi]) ⟨ht₀, trivial⟩)
      have h2 := hasDerivAt_update_prod 0 (hDiffN (t₀, ![k₀, 0]) ⟨ht₀, trivial⟩)
      have heq : (fun x ↦ N (t₀, Function.update (![k₀, 2 * Real.pi] : Fin 2 → ℝ) 0 x)) =
          fun x ↦ N (t₀, Function.update (![k₀, 0] : Fin 2 → ℝ) 0 x) := funext fun x ↦ by
        have hu1 : Function.update (![k₀, 2 * Real.pi] : Fin 2 → ℝ) 0 x = ![x, 2 * Real.pi] := by
          ext i; fin_cases i <;> simp
        have hu2 : Function.update (![k₀, 0] : Fin 2 → ℝ) 0 x = ![x, 0] := by
          ext i; fin_cases i <;> simp
        rw [hu1, hu2]; simpa using hshift t₀ ht₀ ![x, 0]
      rw [heq] at h1; exact h1.unique h2
    dsimp only [A1]; rw [hN0, hNt, hN0d]
  have hInt0 : bzIntegral dA0 = 0 := by
    rw [bzIntegral_def]
    have hcont2 : Continuous (fun p : ℝ × ℝ ↦ dA0 ![p.1, p.2]) :=
      hCont_dA0.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    rw [intervalIntegral_swap_of_continuousOn Real.two_pi_pos.le Real.two_pi_pos.le
      hcont2.continuousOn, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun k₁ _ ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hHasD0 x k₁)
          ((hcont2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _),
          hPerA0 k₁, sub_self]), intervalIntegral.integral_zero]
  have hInt1 : bzIntegral dA1 = 0 := by
    rw [bzIntegral_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun k₀ _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hHasD1 k₀ y)
        ((hCont_dA1.comp (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_const; exact continuous_id])).intervalIntegrable _ _),
        hPerA1 k₀, sub_self]), intervalIntegral.integral_zero]
  have hBzZero : bzIntegral (F' t₀) = 0 := by
    rw [show F' t₀ = fun k ↦ dA0 k + dA1 k from funext hDiv,
      bzIntegral_add hCont_dA0.continuousOn hCont_dA1.continuousOn, hInt0, hInt1, add_zero]
  rw [hBzZero] at hMain; exact hMain.congr_of_eventuallyEq hEvEq

/-- **Homotopy invariance of the Bloch-sphere Chern number**: along any $C^2$ family of
$2\pi$-periodic unit Bloch vector fields $\vec{n}(t, \mathbf{k})$ defined on an open interval
containing $[a, b]$, the Chern number $\mathcal{C}(P(\vec{n}(t, \cdot)))$ is constant. -/
theorem bzChernNumber_blochProjector_const_along_homotopy {U : Set ℝ} (hU : IsOpen U)
    {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ U)
    (n : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (hSmooth : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ n p.1 p.2) (U ×ˢ Set.univ))
    (hUnit : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, n t k ⬝ᵥ n t k = 1)
    (hPer : ∀ t ∈ U, IsBZPeriodic (n t)) :
    bzChernNumber (fun k ↦ blochProjector (n b k)) =
      bzChernNumber (fun k ↦ blochProjector (n a k)) := by
  have hChernEq : ∀ t ∈ U, bzChernNumber (fun k ↦ blochProjector (n t k)) =
      -(4 * Real.pi)⁻¹ * bzIntegral (fun k ↦
        n t k ⬝ᵥ (partialDeriv 0 (n t) k ⨯₃ partialDeriv 1 (n t) k)) := fun t ht ↦ by
    refine bzChernNumber_blochProjector (n t) fun k _ r c ↦ ?_
    have hd : DifferentiableAt ℝ (fun p : ℝ × (Fin 2 → ℝ) ↦ n p.1 p.2) (t, k) :=
      (hSmooth.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht,
        trivial⟩)).differentiableAt (by norm_num)
    exact (hasDerivAt_pi.mp (hasDerivAt_update_prod r hd) c).differentiableAt
  rw [hChernEq b (hsub ⟨hab, le_rfl⟩), hChernEq a (hsub ⟨le_rfl, hab⟩)]
  congr 1
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ bzIntegral (fun k ↦
      n t k ⬝ᵥ (partialDeriv 0 (n t) k ⨯₃ partialDeriv 1 (n t) k)))
    (f' := fun _ ↦ (0 : ℝ))
    (fun t ht ↦ hasDerivAt_bzChernNumber_homotopy_zero hU hSmooth hUnit hPer
      (hsub (by rwa [Set.uIcc_of_le hab] at ht))) intervalIntegrable_const
  simp at h0; linarith

private lemma contDiffOn_normalized_homotopy {U : Set ℝ}
    {d : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hd : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ d p.1 p.2) (U ×ˢ Set.univ))
    (hpos : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, 0 < d t k ⬝ᵥ d t k) :
    ContDiffOn ℝ 2
      (fun p : ℝ × (Fin 2 → ℝ) ↦ (-(Real.sqrt (d p.1 p.2 ⬝ᵥ d p.1 p.2))⁻¹) • d p.1 p.2)
      (U ×ˢ Set.univ) := by
  have hcomp : ∀ a : Fin 3, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ d p.1 p.2 a)
      (U ×ˢ Set.univ) := fun a ↦
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) a).contDiffOn.comp hd (Set.mapsTo_univ _ _)
  have hdot : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ d p.1 p.2 ⬝ᵥ d p.1 p.2)
      (U ×ˢ Set.univ) := by
    rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ d p.1 p.2 ⬝ᵥ d p.1 p.2) =
        fun p ↦ d p.1 p.2 0 * d p.1 p.2 0 + d p.1 p.2 1 * d p.1 p.2 1 +
          d p.1 p.2 2 * d p.1 p.2 2 from funext fun p ↦ dotProduct_self_fin3 (d p.1 p.2)]
    exact (((hcomp 0).mul (hcomp 0)).add ((hcomp 1).mul (hcomp 1))).add ((hcomp 2).mul (hcomp 2))
  have hsqrt : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.sqrt (d p.1 p.2 ⬝ᵥ d p.1 p.2))
      (U ×ˢ Set.univ) := hdot.sqrt fun p hp ↦ (hpos p.1 hp.1 p.2).ne'
  exact ((hsqrt.inv fun p hp ↦ (Real.sqrt_pos.mpr (hpos p.1 hp.1 p.2)).ne').neg).smul hd

/-- For any $M < -2$, the massive Dirac lower band has vanishing Chern number $\mathcal{C}(M) = 0$,
proved by linear homotopy to the constant Bloch vector $(0, 0, 1)$. -/
theorem bzChernNumber_massiveDirac_eq_zero_of_lt_neg_two {M : ℝ} (hM : M < -2) :
    bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec M k)) = 0 := by
  have h2M : (0 : ℝ) < 2 - M := by linarith
  let ε : ℝ := min (-(M + 2) / 2) (1 / (2 * (2 - M)))
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  let U : Set ℝ := Set.Ioo (-ε) (1 + ε)
  have hU : IsOpen U := isOpen_Ioo
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let d : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun t k ↦
    (1 - t) • massiveDiracVec M k + t • ![0, 0, -1]
  have hd2_neg : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, d t k 2 < 0 := by
    intro t ht k
    rw [show d t k 2 = (1 - t) * (M - Real.cos (k 0) - Real.cos (k 1)) - t by
      simp [d, massiveDiracVec_def]; ring]
    have hle : M - Real.cos (k 0) - Real.cos (k 1) ≤ M + 2 := by
      linarith [Real.neg_one_le_cos (k 0), Real.neg_one_le_cos (k 1)]
    have hge : M - 2 ≤ M - Real.cos (k 0) - Real.cos (k 1) := by
      linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1)]
    have hε1 : ε ≤ -(M + 2) / 2 := min_le_left _ _
    have hε2 : ε ≤ 1 / (2 * (2 - M)) := min_le_right _ _
    rcases le_or_gt t 0 with ht0 | ht0
    · have h1 : (1 - t) * (M - Real.cos (k 0) - Real.cos (k 1)) ≤ M + 2 := by nlinarith
      linarith [ht.1]
    · rcases le_or_gt t 1 with ht1 | ht1
      · have h1 : (1 - t) * (M - Real.cos (k 0) - Real.cos (k 1)) ≤ (1 - t) * (M + 2) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
        nlinarith
      · have hmul : (t - 1) * (2 - M) < 1 / 2 := by
          have h := mul_lt_mul_of_pos_right (by linarith [ht.2] : t - 1 < 1 / (2 * (2 - M))) h2M
          have hsimp : 1 / (2 * (2 - M)) * (2 - M) = 1 / 2 := by field_simp [h2M.ne']
          linarith
        nlinarith
  have hdpos : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, 0 < d t k ⬝ᵥ d t k := fun t ht k ↦ by
    rw [dotProduct_self_fin3]
    have h2 : 0 < d t k 2 * d t k 2 := mul_pos_of_neg_of_neg (hd2_neg t ht k) (hd2_neg t ht k)
    nlinarith [mul_self_nonneg (d t k 0), mul_self_nonneg (d t k 1)]
  have hdSmooth : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ d p.1 p.2) (U ×ˢ Set.univ) := by
    refine contDiffOn_pi.mpr fun a ↦ ?_
    have hk0 : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_snd
    have hk1 : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_snd
    have hc1 : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ 1 - p.1) :=
      (contDiff_const (c := (1 : ℝ))).sub contDiff_fst
    have h0 : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ d p.1 p.2 0) (U ×ˢ Set.univ) :=
      (hc1.mul (Real.contDiff_sin.comp hk0)).contDiffOn.congr fun p _ ↦ by
        simp [d, massiveDiracVec_def]
    have h1 : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ d p.1 p.2 1) (U ×ˢ Set.univ) :=
      (hc1.mul (Real.contDiff_sin.comp hk1)).contDiffOn.congr fun p _ ↦ by
        simp [d, massiveDiracVec_def]
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ d p.1 p.2 2) (U ×ˢ Set.univ) :=
      ((hc1.mul ((contDiff_const.sub (Real.contDiff_cos.comp hk0)).sub
        (Real.contDiff_cos.comp hk1))).sub contDiff_fst).contDiffOn.congr fun p _ ↦ by
        simp [d, massiveDiracVec_def]; ring
    fin_cases a <;> assumption
  let n : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun t k ↦
    (-(Real.sqrt (d t k ⬝ᵥ d t k))⁻¹) • d t k
  have hUnit : ∀ t ∈ U, ∀ k : Fin 2 → ℝ, n t k ⬝ᵥ n t k = 1 := fun t ht k ↦ by
    dsimp only [n]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hpos := hdpos t ht k
    have hne : Real.sqrt (d t k ⬝ᵥ d t k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq := Real.mul_self_sqrt hpos.le
    field_simp [hne]; linarith
  have hPer : ∀ t ∈ U, IsBZPeriodic (n t) := fun t _ ↦ by
    have hperD := (isBZPeriodic_iff _).mp (isBZPeriodic_massiveDiracVec M)
    rw [isBZPeriodic_iff]
    exact ⟨fun k ↦ by simp [n, d, hperD.1 k], fun k ↦ by simp [n, d, hperD.2 k]⟩
  have hhom := bzChernNumber_blochProjector_const_along_homotopy hU (by norm_num : (0 : ℝ) ≤ 1)
    hsub n (contDiffOn_normalized_homotopy hdSmooth hdpos) hUnit hPer
  have hn0 : n 0 = massiveDiracInitialVec M := by
    funext k; dsimp only [n, d]; rw [sub_zero, one_smul, zero_smul, add_zero,
      massiveDiracInitialVec_def]
  have hn1 : n 1 = fun _ ↦ ![0, 0, (1 : ℝ)] := by
    funext k
    have hd1 : d 1 k = ![0, 0, -1] := by simp [d]
    have hdot1 : d 1 k ⬝ᵥ d 1 k = 1 := by simp [hd1, dotProduct, Fin.sum_univ_three]
    dsimp only [n]; rw [hdot1, Real.sqrt_one, inv_one, hd1]; ext a; fin_cases a <;> simp
  rw [hn0, hn1] at hhom
  rw [← hhom, bzChernNumber_blochProjector _ (fun _ _ _ _ ↦ differentiableAt_const _)]
  have hpart0 : ∀ k : Fin 2 → ℝ,
      partialDeriv 0 (fun _ : Fin 2 → ℝ ↦ (![0, 0, (1 : ℝ)] : Fin 3 → ℝ)) k = 0 :=
    fun k ↦ by rw [partialDeriv_def]; simp
  simp [hpart0, bzIntegral_def]

/-- The Chern number of the massive Dirac lower band is constant on $M \in (-2, 0)$. -/
theorem bzChernNumber_massiveDirac_const_Ioo {M₁ M₂ : ℝ}
    (hM₁ : M₁ ∈ Set.Ioo (-2 : ℝ) 0) (hM₂ : M₂ ∈ Set.Ioo (-2 : ℝ) 0) :
    bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec M₁ k)) =
      bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec M₂ k)) := by
  have hle : ∀ a b : ℝ, a ∈ Set.Ioo (-2 : ℝ) 0 → b ∈ Set.Ioo (-2 : ℝ) 0 → a ≤ b →
      bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec b k)) =
        bzChernNumber (fun k ↦ blochProjector (massiveDiracInitialVec a k)) := by
    intro a b ha hb hab
    have hU : IsOpen (Set.Ioo (-2 : ℝ) 0) := isOpen_Ioo
    have hsub : Set.Icc a b ⊆ Set.Ioo (-2 : ℝ) 0 := fun t ht ↦
      ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
    have hdSmooth : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ massiveDiracVec p.1 p.2)
        (Set.Ioo (-2 : ℝ) 0 ×ˢ Set.univ) := by
      refine contDiffOn_pi.mpr fun i ↦ ?_
      have hk0 : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0) :=
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_snd
      have hk1 : ContDiff ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1) :=
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_snd
      have h0 : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ massiveDiracVec p.1 p.2 0)
          (Set.Ioo (-2 : ℝ) 0 ×ˢ Set.univ) :=
        (Real.contDiff_sin.comp hk0).contDiffOn.congr fun p _ ↦ by simp
      have h1 : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ massiveDiracVec p.1 p.2 1)
          (Set.Ioo (-2 : ℝ) 0 ×ˢ Set.univ) :=
        (Real.contDiff_sin.comp hk1).contDiffOn.congr fun p _ ↦ by simp
      have h2 : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ massiveDiracVec p.1 p.2 2)
          (Set.Ioo (-2 : ℝ) 0 ×ˢ Set.univ) :=
        ((contDiff_fst.sub (Real.contDiff_cos.comp hk0)).sub
          (Real.contDiff_cos.comp hk1)).contDiffOn.congr fun p _ ↦ by simp
      fin_cases i <;> assumption
    have hnSmooth : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) ↦ massiveDiracInitialVec p.1 p.2)
        (Set.Ioo (-2 : ℝ) 0 ×ˢ Set.univ) :=
      (contDiffOn_normalized_homotopy hdSmooth
        (fun t ht k ↦ dotProduct_massiveDiracVec_self_pos_of_Ioo ht k)).congr
        fun p _ ↦ massiveDiracInitialVec_def p.1 p.2
    exact bzChernNumber_blochProjector_const_along_homotopy hU hab hsub massiveDiracInitialVec
      hnSmooth
      (fun t ht k ↦ dotProduct_massiveDiracInitialVec_self
        (dotProduct_massiveDiracVec_self_pos_of_Ioo ht k).ne')
      (fun t _ ↦ isBZPeriodic_massiveDiracInitialVec t)
  rcases le_total M₁ M₂ with h | h
  · exact (hle M₁ M₂ hM₁ hM₂ h).symm
  · exact hle M₂ M₁ hM₂ hM₁ h


end Papers.arxiv_2511_11394
