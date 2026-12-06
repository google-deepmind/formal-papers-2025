module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.DNNKernelAsymptotics
public import Papers.arxiv_2509_12356.DNNHajekDominance

import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2509_12356.HoeffdingDecomp
import Papers.arxiv_2509_12356.HoeffdingVariance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# DNN Overlap Covariances and Uniform-in-Overlap Bound (`lem:omega_sc`)

Formalization of the single-scale distributional nearest-neighbor (DNN) overlap covariance
$\Omega_s^c(x) = \mathbb{E}[h_s(x; D_{[s]}) h_s(x; D'_{[s]})]$ for coupled samples sharing $c \le s$
observations, its finite-sample Cauchy--Schwarz bound, its exact $(A) + 2(B) + (C)$ decomposition
over shared, mixed, and disjoint index pairs, and the uniform-in-$c \le s$ asymptotic upper bound
$\Omega_s^c(x) \le \mu(x)^2 + \overline{\sigma}_\varepsilon^2 + o(1)$ (`lem:omega_sc`) under
standard Lean axioms.

## Main declarations

- `dnnKernelOverlapVar`, `dnnKernelOverlapVar_def`, `dnnKernelOverlapVar_of_le`,
  `dnnKernelOverlapVar_self`, `dnnKernelOverlapVar_zero`: overlap covariance $\Omega_s^c(x)$ and
  its boundary cases $c = s$ ($\Omega_s(x)$) and $c = 0$ ($\theta_s(x)^2$).
- `dnnKernelOverlapVar_le`: uniform finite-sample Cauchy--Schwarz bound
  $\Omega_s^c(x) \le M_\mu^2 + \overline{\sigma}_\varepsilon^2$ for $s \ge 1$ and $c \le s$.
- `integral_dnnKernel_coupled_eq`: exact decomposition of $\Omega_s^c(x)$ into shared (`A`),
  mixed (`B`), and disjoint (`C`) conditional product kernel integrals.
- `forall_dnnKernelOverlapVar_le`: uniform-in-$c \le s$ asymptotic upper bound
  $\Omega_s^c(x) \le \mu(x)^2 + \overline{\sigma}_\varepsilon^2 + \varepsilon$ (`lem:omega_sc`).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_DNN_Covariances.tex`) under standard Lean axioms:

- Lemma 15 (`Parts/Supp_DNN_Covariances.tex`, lines 55--148): `dnnKernelOverlapVar`,
  `dnnKernelOverlapVar_le`, `integral_dnnKernel_coupled_eq`, `forall_dnnKernelOverlapVar_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. DNN Overlap Covariance Definition and Boundary Identities -/

section OverlapCovariance

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

/-- Unnormalized overlap covariance $\Omega_s^c(x) = \mathbb{E}[h_s(x; D_{[s]})
h_s(x; D'_{[s]})]$ of two coupled single-scale DNN kernels sharing $c$ observations (`0` for
`s < c`). -/
noncomputable def dnnKernelOverlapVar {k : ℕ}
    (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if hcs : c ≤ s then
    ∫ W : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnKernel x (coupledLeftSample hcs W) () *
        dnnKernel x (coupledRightSample hcs W) () ∂(Measure.pi fun _ ↦ P_XY)
  else 0

/-- Unfolding lemma for `dnnKernelOverlapVar`. -/
lemma dnnKernelOverlapVar_def {k : ℕ}
    (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    dnnKernelOverlapVar P_XY s c x =
      if hcs : c ≤ s then
        ∫ W : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ,
          dnnKernel x (coupledLeftSample hcs W) () *
            dnnKernel x (coupledRightSample hcs W) () ∂(Measure.pi fun _ ↦ P_XY)
      else 0 := (rfl)

/-- Unfolding lemma for `dnnKernelOverlapVar` when `c ≤ s`. -/
lemma dnnKernelOverlapVar_of_le {k : ℕ}
    (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)) {s c : ℕ} (hcs : c ≤ s)
    (x : EuclideanSpace ℝ (Fin k)) :
    dnnKernelOverlapVar P_XY s c x =
      ∫ W : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ,
        dnnKernel x (coupledLeftSample hcs W) () *
          dnnKernel x (coupledRightSample hcs W) () ∂(Measure.pi fun _ ↦ P_XY) := by
  rw [dnnKernelOverlapVar_def]; split_ifs; rfl

/-- Full-overlap specialization $\Omega_s^s(x) = \Omega_s(x)$. -/
theorem dnnKernelOverlapVar_self (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ))
    [SigmaFinite P_XY] (s : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    dnnKernelOverlapVar P_XY s s x = dnnKernelVar P_XY s x := by
  rw [dnnKernelOverlapVar_of_le P_XY (le_refl s), dnnKernelVar_def]
  let f : Fin s ≃ Fin (2 * s - s) := finCongr (by omega)
  let e : (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) ≃ᵐ
      (Fin (2 * s - s) → EuclideanSpace ℝ (Fin k) × ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin k) × ℝ) f
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin s ↦ P_XY)
      (Measure.pi fun _ : Fin (2 * s - s) ↦ P_XY) :=
    measurePreserving_piCongrLeft (fun _ ↦ P_XY) f
  have hrew : ∀ W : Fin (2 * s - s) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnKernel x (coupledLeftSample (le_refl s) W) () *
        dnnKernel x (coupledRightSample (le_refl s) W) () =
        dnnKernel x (e.symm W) () ^ 2 := fun W ↦ by
    have hL : coupledLeftSample (le_refl s) W = e.symm W := by
      funext i
      rw [coupledLeftSample_apply, sharedLeftEmb_apply]
      rfl
    have hR : coupledRightSample (le_refl s) W = e.symm W := by
      funext i
      rw [coupledRightSample_eq_left_of_lt (le_refl s) W i.isLt, hL]
    rw [hL, hR, sq]
  simp_rw [hrew]
  exact hmp.symm.integral_comp' (fun D ↦ dnnKernel x D () ^ 2)

/-- Zero-overlap specialization $\Omega_s^0(x) = \theta_s(x)^2$. -/
theorem dnnKernelOverlapVar_zero (P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ))
    [SigmaFinite P_XY] (s : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    dnnKernelOverlapVar P_XY s 0 x =
      genKernelMean P_XY (Measure.dirac ()) s (dnnKernel x) ^ 2 := by
  rw [dnnKernelOverlapVar_of_le P_XY (Nat.zero_le s)]
  let α := EuclideanSpace ℝ (Fin k) × ℝ
  let p : Fin (2 * s - 0) → Prop := fun m ↦ m.1 < s
  let eL : Fin s ≃ {m : Fin (2 * s - 0) // p m} :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
      invFun := fun m ↦ ⟨m.1.1, m.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  let eR : Fin s ≃ {m : Fin (2 * s - 0) // ¬ p m} :=
    { toFun := fun i ↦ ⟨⟨i.1 + s, by omega⟩, by dsimp only [p]; omega⟩
      invFun := fun m ↦ ⟨m.1.1 - s, by have := m.1.isLt; have := m.2; dsimp only [p] at *; omega⟩
      left_inv := fun _ ↦ Fin.ext (by simp)
      right_inv := fun m ↦ Subtype.ext (Fin.ext (by
        have := m.2; dsimp only [p] at *; simp; omega)) }
  let eSplit : (Fin (2 * s - 0) → α) ≃ᵐ ((Fin s → α) × (Fin s → α)) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * s - 0) ↦ α) p).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : {m // p m} ↦ α) eL).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {m // ¬ p m} ↦ α) eR).symm)
  let π_s : Measure (Fin s → α) := Measure.pi fun _ ↦ P_XY
  have hmp : MeasurePreserving eSplit (Measure.pi fun _ : Fin (2 * s - 0) ↦ P_XY)
      (π_s.prod π_s) :=
    (((measurePreserving_piCongrLeft (fun _ : {m // p m} ↦ P_XY) eL).symm).prod
      ((measurePreserving_piCongrLeft (fun _ : {m // ¬ p m} ↦ P_XY) eR).symm)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (2 * s - 0) ↦ P_XY) p)
  have heSplit : ∀ W : Fin (2 * s - 0) → α,
      eSplit W = (coupledLeftSample (Nat.zero_le s) W,
        coupledRightSample (Nat.zero_le s) W) := fun W ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only; rw [coupledLeftSample_apply, sharedLeftEmb_apply]; rfl
    · dsimp only
      rw [coupledRightSample_apply, sharedRightEmb_of_le (Nat.zero_le s) (Nat.zero_le i.1)]; rfl
  have hrew : ∀ W : Fin (2 * s - 0) → α,
      dnnKernel x (coupledLeftSample (Nat.zero_le s) W) () *
          dnnKernel x (coupledRightSample (Nat.zero_le s) W) () =
        (fun q : (Fin s → α) × (Fin s → α) ↦
          dnnKernel x q.1 () * dnnKernel x q.2 ()) (eSplit W) := fun W ↦ by
    simp only [heSplit W]
  simp_rw [hrew]
  rw [hmp.integral_comp' (fun q : (Fin s → α) × (Fin s → α) ↦
      dnnKernel x q.1 () * dnnKernel x q.2 ()),
    integral_prod_mul (fun D ↦ dnnKernel x D ()) (fun D ↦ dnnKernel x D ()), ← sq]
  congr 1
  rw [genKernelMean_def]
  have hunit : (fun q : (Fin s → α) × Unit ↦ dnnKernel x q.1 q.2) =
      fun q ↦ dnnKernel x q.1 () := by
    ext ⟨D, ⟨⟩⟩; rfl
  rw [hunit, integral_fun_fst (fun D ↦ dnnKernel x D ()), probReal_univ, one_smul]

/-- Uniform finite-sample Cauchy--Schwarz bound $\Omega_s^c(x) \le M_\mu^2 +
\overline{\sigma}_\varepsilon^2$ for all $s \ge 1$ and $c \le s$. -/
theorem dnnKernelOverlapVar_le (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s c : ℕ} (hs : 1 ≤ s) (hcs : c ≤ s) :
    dnnKernelOverlapVar P_XY s c x ≤ M_mu ^ 2 + hD.σSqHi := by
  have := hM.prob_P_XY
  rw [dnnKernelOverlapVar_of_le P_XY hcs]
  let π_c : Measure (Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  have hL : MemLp (fun W ↦ dnnKernel x (coupledLeftSample hcs W) ()) 2 π_c :=
    (memLp_dnnKernel_pi hM x s).comp_measurePreserving
      (measurePreserving_coupledLeftSample P_XY hcs)
  have hR : MemLp (fun W ↦ dnnKernel x (coupledRightSample hcs W) ()) 2 π_c :=
    (memLp_dnnKernel_pi hM x s).comp_measurePreserving
      (measurePreserving_coupledRightSample P_XY hcs)
  have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hL hR
  have hsq_meas : Measurable (fun D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnKernel x D () ^ 2) := (measurable_dnnKernel x).pow_const 2
  have hL_eq : ∫ W, dnnKernel x (coupledLeftSample hcs W) () ^ 2 ∂π_c =
      dnnKernelVar P_XY s x := by
    rw [dnnKernelVar_def]
    exact (measurePreserving_coupledLeftSample P_XY hcs).hasLaw.integral_comp
      hsq_meas.aestronglyMeasurable
  have hR_eq : ∫ W, dnnKernel x (coupledRightSample hcs W) () ^ 2 ∂π_c =
      dnnKernelVar P_XY s x := by
    rw [dnnKernelVar_def]
    exact (measurePreserving_coupledRightSample P_XY hcs).hasLaw.integral_comp
      hsq_meas.aestronglyMeasurable
  rw [hL_eq, hR_eq, ← sq] at hcs_sq
  have hvar_nn : 0 ≤ dnnKernelVar P_XY s x := by
    rw [dnnKernelVar_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hle_var : ∫ W, dnnKernel x (coupledLeftSample hcs W) () *
      dnnKernel x (coupledRightSample hcs W) () ∂π_c ≤ dnnKernelVar P_XY s x := by
    by_contra hgt
    push Not at hgt
    nlinarith
  exact hle_var.trans (integral_dnnKernel_sq_le hM hD hM_nn hmu_bdd x hs)

end OverlapCovariance

/-! ### 2. Coupled Decomposition and Uniform Asymptotic Bound (`lem:omega_sc`) -/

section CoupledDecompositionAndOmegaSc

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

private lemma dnnSelector_coupled_mul_eq_zero_of_lt_ne {c s : ℕ} (hcs : c ≤ s)
    (x : EuclideanSpace ℝ (Fin k)) (w : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ)
    {i j : Fin s} (hi : i.1 < c) (hj : j.1 < c) (hij : i ≠ j) :
    dnnSelector x (coupledLeftSample hcs w) i *
      dnnSelector x (coupledRightSample hcs w) j = 0 := by
  rw [dnnSelector_eq_ite_lt, dnnSelector_eq_ite_lt]
  split_ifs with hL hR
  · have h1 := hL j hij.symm
    have h2 := hR i hij
    rw [coupledRightSample_eq_left_of_lt hcs w hi,
      coupledRightSample_eq_left_of_lt hcs w hj] at h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)
  all_goals ring

private def swapSamplesEquiv (c s : ℕ) (hcs : c ≤ s) :
    Fin (2 * s - c) ≃ Fin (2 * s - c) where
  toFun m :=
    if hm1 : m.1 < c then m
    else if hm2 : m.1 < s then ⟨m.1 + (s - c), by omega⟩
    else ⟨m.1 - (s - c), by have := m.isLt; omega⟩
  invFun m :=
    if hm1 : m.1 < c then m
    else if hm2 : m.1 < s then ⟨m.1 + (s - c), by omega⟩
    else ⟨m.1 - (s - c), by have := m.isLt; omega⟩
  left_inv m := by
    ext
    dsimp only
    by_cases h1 : m.1 < c
    · simp [h1]
    · by_cases h2 : m.1 < s
      · have h3 : ¬ (m.1 + (s - c) < c) := by omega
        have h4 : ¬ (m.1 + (s - c) < s) := by omega
        simp [h1, h2, h3, h4]
      · have := m.isLt
        have h3 : ¬ (m.1 - (s - c) < c) := by omega
        have h4 : m.1 - (s - c) < s := by omega
        simp [h1, h2, h3, h4]
        omega
  right_inv m := by
    ext
    dsimp only
    by_cases h1 : m.1 < c
    · simp [h1]
    · by_cases h2 : m.1 < s
      · have h3 : ¬ (m.1 + (s - c) < c) := by omega
        have h4 : ¬ (m.1 + (s - c) < s) := by omega
        simp [h1, h2, h3, h4]
      · have := m.isLt
        have h3 : ¬ (m.1 - (s - c) < c) := by omega
        have h4 : m.1 - (s - c) < s := by omega
        simp [h1, h2, h3, h4]
        omega

private lemma swapSamplesEquiv_sharedLeftEmb {c s : ℕ} (hcs : c ≤ s) (i : Fin s) :
    swapSamplesEquiv c s hcs (sharedLeftEmb c s hcs i) = sharedRightEmb c s hcs i := by
  ext
  dsimp only [swapSamplesEquiv, Equiv.coe_fn_mk]
  rw [sharedLeftEmb_apply, sharedRightEmb_apply]
  by_cases hi : i.1 < c
  · simp [hi]
  · simp [hi, i.isLt]

private lemma swapSamplesEquiv_sharedRightEmb {c s : ℕ} (hcs : c ≤ s) (i : Fin s) :
    swapSamplesEquiv c s hcs (sharedRightEmb c s hcs i) = sharedLeftEmb c s hcs i := by
  rw [← swapSamplesEquiv_sharedLeftEmb hcs i]
  exact (swapSamplesEquiv c s hcs).left_inv (sharedLeftEmb c s hcs i)

private lemma coupledLeftSample_comp_swapSamplesEquiv {α : Type*} {c s : ℕ} (hcs : c ≤ s)
    (w : Fin (2 * s - c) → α) :
    coupledLeftSample hcs (w ∘ swapSamplesEquiv c s hcs) = coupledRightSample hcs w := by
  funext i
  simp only [coupledLeftSample_apply, coupledRightSample_apply, Function.comp_apply,
    swapSamplesEquiv_sharedLeftEmb]

private lemma coupledRightSample_comp_swapSamplesEquiv {α : Type*} {c s : ℕ} (hcs : c ≤ s)
    (w : Fin (2 * s - c) → α) :
    coupledRightSample hcs (w ∘ swapSamplesEquiv c s hcs) = coupledLeftSample hcs w := by
  funext i
  simp only [coupledLeftSample_apply, coupledRightSample_apply, Function.comp_apply,
    swapSamplesEquiv_sharedRightEmb]

/-- Exact coupled decomposition of $\Omega_s^c(x)$ into shared (`A`), mixed (`B`), and disjoint
(`C`) conditional product kernel integrals for all $c \le s$. -/
theorem integral_dnnKernel_coupled_eq (hM : IsNprModel φ f μ σSq P_XY)
    {s c : ℕ} (hcs : c ≤ s) (x : EuclideanSpace ℝ (Fin k)) :
    dnnKernelOverlapVar P_XY s c x =
      (c : ℝ) * ∫ u, (μ u ^ 2 + σSq u) * condProdKernelA φ s c x u ∂φ +
      2 * (c : ℝ) * ((s - c : ℕ) : ℝ) *
        ∫ p, (μ p.1 * μ p.2) * condProdKernelB φ s c x p.1 p.2 ∂(φ.prod φ) +
      ((s - c : ℕ) : ℝ) ^ 2 *
        ∫ p, (μ p.1 * μ p.2) * condProdKernelC φ s c x p.1 p.2 ∂(φ.prod φ) := by
  classical
  have := hM.prob_φ; have := hM.prob_P_XY
  let π_c : Measure (Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ) := Measure.pi fun _ ↦ P_XY
  let W : Fin (2 * s - c) → (Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ) →
      EuclideanSpace ℝ (Fin k) × ℝ := fun m w ↦ w m
  have hW_indep : iIndepFun W π_c := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hW_law : ∀ m, HasLaw (W m) P_XY π_c := fun m ↦
    (measurePreserving_eval (fun _ ↦ P_XY) m).hasLaw
  let term : Fin s → Fin s → (Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun i j w ↦ (coupledLeftSample hcs w i).2 * (coupledRightSample hcs w j).2 *
      (dnnSelector x (coupledLeftSample hcs w) i * dnnSelector x (coupledRightSample hcs w) j)
  have hterm_meas : ∀ i j : Fin s, Measurable (term i j) := fun i j ↦
    ((measurable_snd.comp ((measurable_pi_apply i).comp (measurable_coupledLeftSample hcs))).mul
      (measurable_snd.comp
        ((measurable_pi_apply j).comp (measurable_coupledRightSample hcs)))).mul
      (((measurable_dnnSelector x i).comp (measurable_coupledLeftSample hcs)).mul
        ((measurable_dnnSelector x j).comp (measurable_coupledRightSample hcs)))
  have hterm_int : ∀ i j : Fin s, Integrable (term i j) π_c := fun i j ↦ by
    have hYL : MemLp (fun w : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        (coupledLeftSample hcs w i).2) 2 π_c :=
      hM.memLp_Y.comp_measurePreserving
        ((measurePreserving_eval (fun _ ↦ P_XY) i).comp
          (measurePreserving_coupledLeftSample P_XY hcs))
    have hYR : MemLp (fun w : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        (coupledRightSample hcs w j).2) 2 π_c :=
      hM.memLp_Y.comp_measurePreserving
        ((measurePreserving_eval (fun _ ↦ P_XY) j).comp
          (measurePreserving_coupledRightSample P_XY hcs))
    refine ((hYL.integrable_mul hYR).bdd_mul (c := (1 : ℝ))
      (((measurable_dnnSelector x i).comp (measurable_coupledLeftSample hcs)).mul
        ((measurable_dnnSelector x j).comp
          (measurable_coupledRightSample hcs))).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)).congr
      (Eventually.of_forall fun w ↦ by
        dsimp only [term, Pi.mul_apply, Function.comp_apply]; ring)
    have h01 := dnnSelector_nonneg x (coupledLeftSample hcs w) i
    have h02 := dnnSelector_nonneg x (coupledRightSample hcs w) j
    have h11 := dnnSelector_le_one x (coupledLeftSample hcs w) i
    have h21 := dnnSelector_le_one x (coupledRightSample hcs w) j
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [Real.norm_of_nonneg (mul_nonneg h01 h02)]
    exact (mul_le_mul_of_nonneg_right h11 h02).trans ((one_mul _).trans_le h21)
  have hrow_int : ∀ i : Fin s,
      Integrable (fun w ↦ ∑ j : Fin s, term i j w) π_c := fun i ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦ hterm_int i j
  have hprod_sum : ∀ w : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnKernel x (coupledLeftSample hcs w) () *
        dnnKernel x (coupledRightSample hcs w) () =
        ∑ i : Fin s, ∑ j : Fin s, term i j w := fun w ↦ by
    rw [dnnKernel_eq_sum, dnnKernel_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term]; ring
  rw [dnnKernelOverlapVar_of_le P_XY hcs]
  simp_rw [hprod_sum]
  rw [integral_finset_sum_fun Finset.univ fun i _ ↦ hrow_int i]
  have hsum_ij : (∑ i : Fin s, ∫ w, ∑ j : Fin s, term i j w ∂π_c) =
      ∑ i : Fin s, ∑ j : Fin s, ∫ w, term i j w ∂π_c :=
    Finset.sum_congr rfl fun i _ ↦
      integral_finset_sum_fun Finset.univ fun j _ ↦ hterm_int i j
  rw [hsum_ij]
  let I_A : ℝ := ∫ u, (μ u ^ 2 + σSq u) * condProdKernelA φ s c x u ∂φ
  let I_B : ℝ := ∫ p, (μ p.1 * μ p.2) * condProdKernelB φ s c x p.1 p.2 ∂(φ.prod φ)
  let I_C : ℝ := ∫ p, (μ p.1 * μ p.2) * condProdKernelC φ s c x p.1 p.2 ∂(φ.prod φ)
  have hA : ∀ {i : Fin s}, i.1 < c → ∫ w, term i i w ∂π_c = I_A := fun {i} hi ↦ by
    have heq : (fun w ↦ term i i w) = fun w ↦
        (coupledLeftSample hcs w i).2 ^ 2 *
          (dnnSelector x (coupledLeftSample hcs w) i *
            dnnSelector x (coupledRightSample hcs w) i) := by
      ext w
      dsimp only [term]
      rw [coupledRightSample_eq_left_of_lt hcs w hi, sq]
    rw [heq]
    exact integral_Y_sq_mul_dnnSelector_coupled_same hM hcs hW_indep hW_law x hi
  have hB : ∀ {i j : Fin s}, i.1 < c → c ≤ j.1 → ∫ w, term i j w ∂π_c = I_B :=
    fun hi hj ↦ integral_Y_mul_Y_mul_dnnSelector_coupled_mixed hM hcs hW_indep hW_law x hi hj
  have hB_swap : ∀ {i j : Fin s}, c ≤ i.1 → j.1 < c → ∫ w, term i j w ∂π_c = I_B := by
    intro i j hi hj
    let e := swapSamplesEquiv c s hcs
    have hmp : MeasurePreserving (fun w : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ ↦
        w ∘ e) π_c π_c :=
      TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ P_XY) e.toEmbedding
    have hsymm : ∫ w, term i j (w ∘ e) ∂π_c = ∫ w, term i j w ∂π_c :=
      hmp.hasLaw.integral_comp (hterm_meas i j).aestronglyMeasurable
    have hswap_pt : ∀ w, term i j (w ∘ e) = term j i w := fun w ↦ by
      dsimp only [term]
      rw [coupledLeftSample_comp_swapSamplesEquiv, coupledRightSample_comp_swapSamplesEquiv]
      ring
    simp_rw [hswap_pt] at hsymm
    rw [← hsymm]
    exact hB hj hi
  have hC : ∀ {i j : Fin s}, c ≤ i.1 → c ≤ j.1 → ∫ w, term i j w ∂π_c = I_C :=
    fun hi hj ↦ integral_Y_mul_Y_mul_dnnSelector_coupled_disjoint hM hcs hW_indep hW_law x hi hj
  let S_lt : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ i.1 < c
  let S_ge : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ ¬ i.1 < c
  have hcard_lt : S_lt.card = c := by
    refine Finset.card_nbij (fun i ↦ i.1) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) |>.trans (Finset.card_range c)
    · rw [Finset.mem_coe, Finset.mem_filter] at hi
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
    · rw [Finset.mem_coe, Finset.mem_range] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm hcs⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩), rfl⟩
  have hcard_ge : S_ge.card = s - c := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s))) (fun i ↦ i.1 < c)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change S_lt.card + S_ge.card = s at htot
    omega
  have hsplit_outer : ∀ f : Fin s → ℝ,
      ∑ i : Fin s, f i = ∑ i ∈ S_lt, f i + ∑ i ∈ S_ge, f i := fun f ↦
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ i.1 < c) f).symm
  rw [hsplit_outer]
  have h1 : ∑ i ∈ S_lt, ∑ j : Fin s, ∫ w, term i j w ∂π_c =
      (c : ℝ) * I_A + (c : ℝ) * ((s - c : ℕ) : ℝ) * I_B := by
    have hrow : ∀ i ∈ S_lt, ∑ j : Fin s, ∫ w, term i j w ∂π_c =
        I_A + ((s - c : ℕ) : ℝ) * I_B := fun i hi ↦ by
      have hi_lt : i.1 < c := (Finset.mem_filter.mp hi).2
      rw [hsplit_outer]
      have hdiag : ∑ j ∈ S_lt, ∫ w, term i j w ∂π_c = I_A := by
        rw [Finset.sum_eq_single i]
        · exact hA hi_lt
        · intro j hj hij
          have hj_lt : j.1 < c := (Finset.mem_filter.mp hj).2
          have h0 : ∀ w, term i j w = 0 := fun w ↦ by
            dsimp only [term]
            rw [dnnSelector_coupled_mul_eq_zero_of_lt_ne hcs x w hi_lt hj_lt hij.symm, mul_zero]
          simp_rw [h0, integral_zero]
        · intro hiS; exact absurd hi hiS
      have hmix : ∑ j ∈ S_ge, ∫ w, term i j w ∂π_c = ((s - c : ℕ) : ℝ) * I_B := by
        have hcon : ∑ j ∈ S_ge, ∫ w, term i j w ∂π_c = ∑ _ ∈ S_ge, I_B :=
          Finset.sum_congr rfl fun j hj ↦
            hB hi_lt (not_lt.mp (Finset.mem_filter.mp hj).2)
        rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_ge]
      rw [hdiag, hmix]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcard_lt]
    ring
  have h2 : ∑ i ∈ S_ge, ∑ j : Fin s, ∫ w, term i j w ∂π_c =
      ((s - c : ℕ) : ℝ) * (c : ℝ) * I_B + ((s - c : ℕ) : ℝ) ^ 2 * I_C := by
    have hrow : ∀ i ∈ S_ge, ∑ j : Fin s, ∫ w, term i j w ∂π_c =
        (c : ℝ) * I_B + ((s - c : ℕ) : ℝ) * I_C := fun i hi ↦ by
      have hi_ge : c ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
      rw [hsplit_outer]
      have hmix : ∑ j ∈ S_lt, ∫ w, term i j w ∂π_c = (c : ℝ) * I_B := by
        have hcon : ∑ j ∈ S_lt, ∫ w, term i j w ∂π_c = ∑ _ ∈ S_lt, I_B :=
          Finset.sum_congr rfl fun j hj ↦ hB_swap hi_ge (Finset.mem_filter.mp hj).2
        rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_lt]
      have hdisj : ∑ j ∈ S_ge, ∫ w, term i j w ∂π_c = ((s - c : ℕ) : ℝ) * I_C := by
        have hcon : ∑ j ∈ S_ge, ∫ w, term i j w ∂π_c = ∑ _ ∈ S_ge, I_C :=
          Finset.sum_congr rfl fun j hj ↦
            hC hi_ge (not_lt.mp (Finset.mem_filter.mp hj).2)
        rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_ge]
      rw [hmix, hdisj]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcard_ge]
    ring
  rw [h1, h2]
  ring

/-- Uniform-in-overlap asymptotic upper bound `lem:omega_sc`:
for every $\varepsilon > 0$, $\Omega_s^c(x) \le \mu(x)^2 + \overline{\sigma}_\varepsilon^2 +
\varepsilon$ for all sufficiently large $s$ and all $0 \le c \le s$. -/
theorem forall_dnnKernelOverlapVar_le (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ Measure.support φ) :
    ∀ ε : ℝ, 0 < ε → ∃ S₀ : ℕ, ∀ s ≥ S₀, ∀ c ≤ s,
      dnnKernelOverlapVar P_XY s c x ≤ μ x ^ 2 + hD.σSqHi + ε := by
  intro ε hε
  have := hM.prob_φ; have := hM.prob_P_XY
  have hσ_bd := hD.σSq_bounds x hx
  have hσ_pos : 0 < σSq x := lt_of_lt_of_le hD.hσSq_lo hσ_bd.1
  have hμ_cwa : ContinuousWithinAt μ (Measure.support φ) x :=
    hD.continuousOn_mu.continuousWithinAt hx
  have hσ_cwa : ContinuousWithinAt σSq (Measure.support φ) x :=
    hD.continuousOn_σSq.continuousWithinAt hx
  have hself := Metric.tendsto_atTop.mp (tendsto_integral_dnnKernel_sq hM hx hμ_cwa hσ_cwa) ε hε
  obtain ⟨S_self, hS_self⟩ := hself
  obtain ⟨S_A, hS_A⟩ := forall_abs_integral_mu_sq_add_σSq_condProdKernelA_sub_lt hM hx
    hμ_cwa hσ_cwa (by positivity : 0 < ε / 4)
  obtain ⟨S_B, hS_B⟩ := forall_abs_integral_mu_mul_condProdKernelB_sub_lt hM hx
    hμ_cwa (by positivity : 0 < ε / 4)
  obtain ⟨S_C, hS_C⟩ := forall_abs_integral_mu_mul_condProdKernelC_sub_lt hM hx
    hμ_cwa (by positivity : 0 < ε / 4)
  refine ⟨max S_self (max S_A (max S_B S_C)), fun s hs c hcs ↦ ?_⟩
  rcases eq_or_lt_of_le hcs with hcs_eq | hlt
  · rw [hcs_eq, dnnKernelOverlapVar_self P_XY s x]
    have hdist := hS_self s (le_trans (le_max_left _ _) hs)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hσ_bd.2]
  · have hs_A : S_A ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)
    have hs_B : S_B ≤ s := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs))
    have hs_C : S_C ≤ s := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs))
    have hA_bd := hS_A s hs_A c hcs
    have hB_bd := hS_B s hs_B c hlt
    have hC_bd := hS_C s hs_C c hlt
    let C_A : ℝ := ((2 * s - c : ℕ) : ℝ)
    let C_B : ℝ := (s : ℝ) * C_A
    let C_C : ℝ := C_B / 2
    let I_A : ℝ := ∫ u, (μ u ^ 2 + σSq u) * condProdKernelA φ s c x u ∂φ
    let I_B : ℝ := ∫ p, (μ p.1 * μ p.2) * condProdKernelB φ s c x p.1 p.2 ∂(φ.prod φ)
    let I_C : ℝ := ∫ p, (μ p.1 * μ p.2) * condProdKernelC φ s c x p.1 p.2 ∂(φ.prod φ)
    have hA_eq : ∫ u, (μ u ^ 2 + σSq u) * (C_A * condProdKernelA φ s c x u) ∂φ = C_A * I_A := by
      have hfun : (fun u ↦ (μ u ^ 2 + σSq u) * (C_A * condProdKernelA φ s c x u)) =
          fun u ↦ C_A * ((μ u ^ 2 + σSq u) * condProdKernelA φ s c x u) := by
        ext u; ring
      rw [hfun, integral_const_mul]
    have hB_eq : ∫ p, (μ p.1 * μ p.2) * (C_B * condProdKernelB φ s c x p.1 p.2) ∂(φ.prod φ) =
        C_B * I_B := by
      have hfun : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
            (μ p.1 * μ p.2) * (C_B * condProdKernelB φ s c x p.1 p.2)) =
          fun p ↦ C_B * ((μ p.1 * μ p.2) * condProdKernelB φ s c x p.1 p.2) := by
        ext p; ring
      rw [hfun, integral_const_mul]
    have hC_eq : ∫ p, (μ p.1 * μ p.2) * (C_C * condProdKernelC φ s c x p.1 p.2) ∂(φ.prod φ) =
        C_C * I_C := by
      have hfun : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
            (μ p.1 * μ p.2) * (C_C * condProdKernelC φ s c x p.1 p.2)) =
          fun p ↦ C_C * ((μ p.1 * μ p.2) * condProdKernelC φ s c x p.1 p.2) := by
        ext p; ring
      rw [hfun, integral_const_mul]
    rw [hA_eq] at hA_bd
    rw [hB_eq] at hB_bd
    rw [hC_eq] at hC_bd
    have hA_le : C_A * I_A ≤ μ x ^ 2 + σSq x + ε / 4 := by linarith [(abs_lt.mp hA_bd).2]
    have hB_le : C_B * I_B ≤ μ x ^ 2 + ε / 4 := by linarith [(abs_lt.mp hB_bd).2]
    have hC_le : C_C * I_C ≤ μ x ^ 2 + ε / 4 := by linarith [(abs_lt.mp hC_bd).2]
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have h2sc_pos : (0 : ℝ) < C_A := Nat.cast_pos.mpr (by omega)
    have hCB_pos : (0 : ℝ) < C_B := mul_pos hs_pos h2sc_pos
    have hCC_pos : (0 : ℝ) < C_C := div_pos hCB_pos zero_lt_two
    let r : ℝ := ((s - c : ℕ) : ℝ)
    let α : ℝ := (c : ℝ) / C_A
    let β : ℝ := 2 * (c : ℝ) * r / C_B
    let γ : ℝ := 2 * r ^ 2 / C_B
    have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg c) h2sc_pos.le
    have hβ_nn : 0 ≤ β := div_nonneg (by positivity) hCB_pos.le
    have hγ_nn : 0 ≤ γ := div_nonneg (by positivity) hCB_pos.le
    have hα_le : α ≤ 1 := (div_le_one h2sc_pos).mpr (by
      dsimp only [C_A]; exact_mod_cast (by omega : c ≤ 2 * s - c))
    have hs_sum : (s : ℝ) = (c : ℝ) + r := by
      dsimp only [r]; exact_mod_cast (Nat.add_sub_cancel' hcs).symm
    have hCA_sum : C_A = (c : ℝ) + 2 * r := by
      dsimp only [C_A, r]; exact_mod_cast (by omega : 2 * s - c = c + 2 * (s - c))
    have hweight_sum : α + β + γ = 1 := by
      dsimp only [α, β, γ, C_B]
      rw [hCA_sum, hs_sum]
      have hs_ne : (c : ℝ) + r ≠ 0 := by rw [← hs_sum]; exact hs_pos.ne'
      have hCA_ne : (c : ℝ) + 2 * r ≠ 0 := by rw [← hCA_sum]; exact h2sc_pos.ne'
      field_simp [hs_ne, hCA_ne]
      ring
    have hdecomp : dnnKernelOverlapVar P_XY s c x =
        α * (C_A * I_A) + β * (C_B * I_B) + γ * (C_C * I_C) := by
      rw [integral_dnnKernel_coupled_eq hM hcs x]
      change (c : ℝ) * I_A + 2 * (c : ℝ) * r * I_B + r ^ 2 * I_C =
        α * (C_A * I_A) + β * (C_B * I_B) + γ * (C_C * I_C)
      dsimp only [α, β, γ, C_C]
      have hCA_ne : C_A ≠ 0 := h2sc_pos.ne'
      have hCB_ne : C_B ≠ 0 := hCB_pos.ne'
      field_simp [hCA_ne, hCB_ne]
    have hbound : dnnKernelOverlapVar P_XY s c x ≤
        α * (μ x ^ 2 + σSq x + ε / 4) + β * (μ x ^ 2 + ε / 4) + γ * (μ x ^ 2 + ε / 4) := by
      rw [hdecomp]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hA_le hα_nn)
        (mul_le_mul_of_nonneg_left hB_le hβ_nn))
        (mul_le_mul_of_nonneg_left hC_le hγ_nn)
    have hcomb : α * (μ x ^ 2 + σSq x + ε / 4) + β * (μ x ^ 2 + ε / 4) + γ * (μ x ^ 2 + ε / 4) =
        (α + β + γ) * (μ x ^ 2 + ε / 4) + α * σSq x := by ring
    have hασ : α * σSq x ≤ hD.σSqHi :=
      (mul_le_of_le_one_left hσ_pos.le hα_le).trans hσ_bd.2
    rw [hcomb, hweight_sum, one_mul] at hbound
    linarith

end CoupledDecompositionAndOmegaSc

end Papers.arxiv_2509_12356
