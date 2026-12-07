module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique de Amo, José Juan Quesada-Molina,
   Manuel Úbeda-Flores, "Total positivity and dependence of order statistics", arXiv:2501.08939,
   https://arxiv.org/abs/2501.08939, DOI: https://doi.org/10.3934/math.20231570. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Statistics.Dependence.TotalPositivityClosure
public import Papers.arxiv_2501_08939.DirectionalMTP2Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Structural Properties of Directional Multivariate Total Positivity (`MTPP₂(α)` and `MTP₂(α)`)

Formalization of Propositions 5–10 of Section 3 of de Amo, Quesada-Molina, and Úbeda-Flores
(2023/2025), *"Total positivity and dependence of order statistics"* (`arXiv:2501.08939`):

- `Papers.arxiv_2501_08939.dirJointSurvival`: upper-orthant joint survival function
  $\overline{H}(x_0, \dots, x_{d-1}) = \int_{\prod_{i=0}^{d-1} (x_i, \infty)} f(\alpha z)\,dz$
  of the directionally scaled vector $\alpha \mathbf{X}$ (`Total_positivity.tex:190`).
- `Papers.arxiv_2501_08939.isMTP2Dir_implies_dirJointSurvival_isMTPP2One`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_pos`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_prodSupport`:
  joint survival function of an $\mathrm{MTP}_2(\alpha)$ (or strictly positive / product-supported
  $\mathrm{MTPP}_2(\alpha)$) density is $\mathrm{MTP}_2(\mathbf{1})$ and
  $\mathrm{MTPP}_2(\mathbf{1})$ (Proposition 5 / `Total_positivity.tex:192-193`).
- `Papers.arxiv_2501_08939.marginalDrop`, `Papers.arxiv_2501_08939.marginalSubvec`,
  `Papers.arxiv_2501_08939.isMTP2Dir_marginalSubvec`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_marginalSubvec_of_pos`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_marginalSubvec_of_prodSupport`: preservation of directional
  total positivity under coordinate marginalization / subvectors (Proposition 6 /
  `Total_positivity.tex:223-224`).
- `Papers.arxiv_2501_08939.isMTP2Dir_append_mul`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_append_mul`: preservation under independent concatenation
  (Proposition 7 / `Total_positivity.tex:267-268`).
- `Papers.arxiv_2501_08939.isMTP2Dir_pi_prod`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_pi_prod`: every independent product density is
  $\mathrm{MTP}_2(\alpha)$ and $\mathrm{MTPP}_2(\alpha)$ for every direction $\alpha$
  (Proposition 8 / `Total_positivity.tex:287-288`).
- `Papers.arxiv_2501_08939.isMTP2Dir_comp_monotone`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_comp_monotone`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_comp_monotone'`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_dir_orderIso_pullback`,
  `Papers.arxiv_2501_08939.map_pi_comp_orderIso_withDensity`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_pushforward_orderIso`,
  `Papers.arxiv_2501_08939.isMTP2Dir_pushforward_orderIso`,
  `Papers.arxiv_2501_08939.map_pi_comp_strictMono_withDensity`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_pushforward_strictMono`,
  `Papers.arxiv_2501_08939.isMTP2Dir_pushforward_strictMono`: preservation under coordinatewise
  monotone transformations, both at the density-pullback level and for pushforward random vectors
  with coordinatewise Jacobian densities (Proposition 9 / `Total_positivity.tex:290-296`).
- `Papers.arxiv_2501_08939.isMTP2Dir_kernelMixture`,
  `Papers.arxiv_2501_08939.isMTPP2Dir_kernelMixture`: conditional-independence mixtures of
  bivariate $\mathrm{MTPP}_2(\alpha_i, 1)$ densities are $\mathrm{MTP}_2(\alpha)$ and
  $\mathrm{MTPP}_2(\alpha)$ (Proposition 10 / `Total_positivity.tex:298-299`).
-/

public section

namespace Papers.arxiv_2501_08939

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### 1. Joint Survival Function and Proposition 5 -/

section JointSurvival

variable {d : ℕ}

/-- Joint upper-orthant survival function $\overline{H}(x_0, \dots, x_{d-1}) =
\mathbb{P}[\bigcap_{i=0}^{d-1} (\alpha_i X_i > x_i)] =
\int_{\prod_{i=0}^{d-1} (x_i, \infty)} f(\alpha z)\,dz$ for a joint density
$f : \mathbb{R}^d \to \mathbb{R}$ (`Total_positivity.tex:190,196`). -/
@[expose] noncomputable def dirJointSurvival (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ z in Set.pi Set.univ fun i ↦ Set.Ioi (x i), f (dirMul α z)

/-- Definitional expansion of `dirJointSurvival`. -/
theorem dirJointSurvival_def (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    dirJointSurvival α f x =
      ∫ z in Set.pi Set.univ fun i ↦ Set.Ioi (x i), f (dirMul α z) :=
  rfl

/-- **Proposition 5 (`Total_positivity.tex:192-193`, $\mathrm{MTP}_2(\alpha)$ forward)**:
If $f$ is nonnegative, measurable, Lebesgue-integrable, and $\mathrm{MTP}_2(\alpha)$, then the
joint survival function $\overline{H}$ of $\alpha \mathbf{X}$ is $\mathrm{MTP}_2(\mathbf{1})$
and $\mathrm{MTPP}_2(\mathbf{1})$. -/
theorem isMTP2Dir_implies_dirJointSurvival_isMTPP2One {α : Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_mtp2 : IsMTP2Dir α f)
    (hf_int : Integrable (fun z : Fin d → ℝ ↦ f (dirMul α z)) volume) :
    IsMTP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) ∧
      IsMTPP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) := by
  have hg_meas : Measurable fun z : Fin d → ℝ ↦ f (dirMul α z) :=
    hf_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i))
  have hsurv : IsMultivariateTP2 (dirJointSurvival α f) :=
    IsMultivariateTP2.jointSurvival_pi hg_meas (fun z ↦ hf_nonneg (dirMul α z))
      ((isMTP2Dir_iff_isMultivariateTP2_dirMul α f).mp hf_mtp2) hf_int
  have hmtp2_one : IsMTP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) :=
    isMTP2Dir_iff.mpr fun x y ↦ by simpa only [dirMul_one] using hsurv x y
  exact ⟨hmtp2_one, isMTP2Dir_implies_isMTPP2Dir isSignDirection_one hmtp2_one⟩

/-- **Proposition 5 (`Total_positivity.tex:192-193`, strictly positive $\mathrm{MTPP}_2(\alpha)$
forward)**: If $f$ is strictly positive, measurable, Lebesgue-integrable, and
$\mathrm{MTPP}_2(\alpha)$ for a sign direction $\alpha$, then $\overline{H}$ is
$\mathrm{MTPP}_2(\mathbf{1})$. -/
theorem isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_pos {α : Fin d → ℝ}
    (hα : IsSignDirection α) {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ z, 0 < f z) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : Integrable (fun z : Fin d → ℝ ↦ f (dirMul α z)) volume) :
    IsMTPP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) :=
  (isMTP2Dir_implies_dirJointSurvival_isMTPP2One hf_meas (fun z ↦ (hf_pos z).le)
    ((isMTP2Dir_iff_isMTPP2Dir_of_pos hα hf_pos).mpr hf_mtpp2) hf_int).2

/-- **Proposition 5 (`Total_positivity.tex:192-193`, product-supported $\mathrm{MTPP}_2(\alpha)$
forward)**: If $f$ is nonnegative, measurable, Lebesgue-integrable, and $\mathrm{MTPP}_2(\alpha)$
with Cartesian-product positivity set $\{z \mid 0 < f(z)\} = \prod_i S_i$, then $\overline{H}$ is
$\mathrm{MTPP}_2(\mathbf{1})$. -/
theorem isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_prodSupport {α : Fin d → ℝ}
    (hα : IsSignDirection α) {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ z, 0 ≤ f z) (S : Fin d → Set ℝ)
    (hsupp : ∀ z, 0 < f z ↔ ∀ i, z i ∈ S i) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : Integrable (fun z : Fin d → ℝ ↦ f (dirMul α z)) volume) :
    IsMTPP2Dir (fun _ : Fin d ↦ (1 : ℝ)) (dirJointSurvival α f) :=
  (isMTP2Dir_implies_dirJointSurvival_isMTPP2One hf_meas hf_nonneg
    ((isMTP2Dir_iff_isMTPP2Dir_of_prodSupport hα hf_nonneg S hsupp).mpr hf_mtpp2) hf_int).2

end JointSurvival

/-! ### 2. Marginalization / Subvectors (Proposition 6) -/

section Subvectors

/-- Single-coordinate marginal density obtained by integrating out coordinate
$i \in \mathrm{Fin}(d + 1)$ against Lebesgue measure (`Total_positivity.tex:226`). -/
@[expose] noncomputable def marginalDrop {d : ℕ} (i : Fin (d + 1)) (f : (Fin (d + 1) → ℝ) → ℝ)
    (x' : Fin d → ℝ) : ℝ :=
  ∫ t : ℝ, f (i.insertNth t x')

/-- Definitional expansion of `marginalDrop`. -/
theorem marginalDrop_def {d : ℕ} (i : Fin (d + 1)) (f : (Fin (d + 1) → ℝ) → ℝ)
    (x' : Fin d → ℝ) :
    marginalDrop i f x' = ∫ t : ℝ, f (i.insertNth t x') :=
  rfl

private theorem measurePreserving_neg_volume_real :
    MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := by
  refine ⟨measurable_neg, (Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_neg measurableSet_Ioc]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  congr 1; ring

/-- Directionally scaled single-coordinate marginal satisfies
`marginalDrop i f (dirMul (Fin.removeNth i α) x') = ∫ t, f (dirMul α (i.insertNth t x'))`
for a sign direction $\alpha$. -/
theorem marginalDrop_dirMul_eq {d : ℕ} (i : Fin (d + 1)) {α : Fin (d + 1) → ℝ}
    (hα : IsSignDirection α) (f : (Fin (d + 1) → ℝ) → ℝ) (x' : Fin d → ℝ) :
    marginalDrop i f (dirMul (Fin.removeNth i α) x') =
      ∫ t : ℝ, f (dirMul α (i.insertNth t x')) := by
  have h1 : ∀ t : ℝ,
      i.insertNth (α i * t) (dirMul (Fin.removeNth i α) x') =
        dirMul α (i.insertNth t x') := by
    intro t; ext k
    refine Fin.succAboveCases i ?_ ?_ k
    · simp
    · intro j; simp [Fin.removeNth_apply]
  have hmul : ∫ t : ℝ, f (i.insertNth (α i * t) (dirMul (Fin.removeNth i α) x')) =
      ∫ t : ℝ, f (i.insertNth t (dirMul (Fin.removeNth i α) x')) := by
    rcases IsSignDirection.eq_one_or_neg_one hα i with hi | hi
    · simp [hi]
    · simp only [hi, neg_one_mul]
      exact measurePreserving_neg_volume_real.integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t ↦ f (i.insertNth t (dirMul (Fin.removeNth i α) x')))
  calc marginalDrop i f (dirMul (Fin.removeNth i α) x')
      = ∫ t : ℝ, f (i.insertNth t (dirMul (Fin.removeNth i α) x')) := rfl
    _ = ∫ t : ℝ, f (i.insertNth (α i * t) (dirMul (Fin.removeNth i α) x')) := hmul.symm
    _ = ∫ t : ℝ, f (dirMul α (i.insertNth t x')) := by simp_rw [h1]

/-- **Proposition 6 (`Total_positivity.tex:223-224`, single-coordinate step)**: Integrating out
coordinate $i$ of a nonnegative integrable $\mathrm{MTP}_2(\alpha)$ density preserves
$\mathrm{MTP}_2(\alpha^{(i)})$ and $\mathrm{MTPP}_2(\alpha^{(i)})$. -/
theorem isMTP2Dir_marginalDrop {d : ℕ} (i : Fin (d + 1)) {α : Fin (d + 1) → ℝ}
    (hα : IsSignDirection α) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mtp2 : IsMTP2Dir α f)
    (hf_int : ∀ x' : Fin d → ℝ, Integrable (fun t ↦ f (dirMul α (i.insertNth t x'))) volume) :
    IsMTP2Dir (Fin.removeNth i α) (marginalDrop i f) ∧
      IsMTPP2Dir (Fin.removeNth i α) (marginalDrop i f) := by
  have hg_meas : Measurable fun z : Fin (d + 1) → ℝ ↦ f (dirMul α z) :=
    hf_meas.comp (measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k))
  have hdrop := IsMultivariateTP2.integral_drop i volume hg_meas
    (fun z ↦ hf_nonneg (dirMul α z)) ((isMTP2Dir_iff_isMultivariateTP2_dirMul α f).mp hf_mtp2)
    hf_int
  have hmtp2' : IsMTP2Dir (Fin.removeNth i α) (marginalDrop i f) :=
    isMTP2Dir_iff.mpr fun x' y' ↦ by
      simp only [marginalDrop_dirMul_eq i hα]
      exact hdrop x' y'
  have hα' : IsSignDirection (Fin.removeNth i α) :=
    isSignDirection_iff.mpr fun j ↦ isSignDirection_iff.mp hα (i.succAbove j)
  exact ⟨hmtp2', isMTP2Dir_implies_isMTPP2Dir hα' hmtp2'⟩

/-- **Proposition 6 (`Total_positivity.tex:223-224`, strictly positive single-coordinate step)**:
For a strictly positive integrable $\mathrm{MTPP}_2(\alpha)$ density, integrating out coordinate
$i$ yields an $\mathrm{MTPP}_2(\alpha^{(i)})$ marginal density. -/
theorem isMTPP2Dir_marginalDrop_of_pos {d : ℕ} (i : Fin (d + 1)) {α : Fin (d + 1) → ℝ}
    (hα : IsSignDirection α) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : ∀ x' : Fin d → ℝ, Integrable (fun t ↦ f (dirMul α (i.insertNth t x'))) volume) :
    IsMTPP2Dir (Fin.removeNth i α) (marginalDrop i f) :=
  (isMTP2Dir_marginalDrop i hα hf_meas (fun x ↦ (hf_pos x).le)
    ((isMTP2Dir_iff_isMTPP2Dir_of_pos hα hf_pos).mpr hf_mtpp2) hf_int).2

/-- **Proposition 6 (`Total_positivity.tex:223-224`, product-supported single-coordinate step)**:
For a nonnegative integrable $\mathrm{MTPP}_2(\alpha)$ density whose positivity set is a Cartesian
product $\prod_k S_k$, integrating out coordinate $i$ yields an $\mathrm{MTPP}_2(\alpha^{(i)})$
marginal density. -/
theorem isMTPP2Dir_marginalDrop_of_prodSupport {d : ℕ} (i : Fin (d + 1)) {α : Fin (d + 1) → ℝ}
    (hα : IsSignDirection α) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (S : Fin (d + 1) → Set ℝ)
    (hsupp : ∀ z, 0 < f z ↔ ∀ k, z k ∈ S k) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : ∀ x' : Fin d → ℝ, Integrable (fun t ↦ f (dirMul α (i.insertNth t x'))) volume) :
    IsMTPP2Dir (Fin.removeNth i α) (marginalDrop i f) :=
  (isMTP2Dir_marginalDrop i hα hf_meas hf_nonneg
    ((isMTP2Dir_iff_isMTPP2Dir_of_prodSupport hα hf_nonneg S hsupp).mpr hf_mtpp2) hf_int).2

/-- Marginal density of a strictly monotone coordinate subvector
$e : \mathrm{Fin}\,k \hookrightarrow_o \mathrm{Fin}\,d$ obtained by integrating out the
complementary coordinates $\{0, \dots, d - 1\} \setminus \mathrm{range}(e)$. -/
@[expose] noncomputable def marginalSubvec {k d : ℕ} (e : Fin k ↪o Fin d) (f : (Fin d → ℝ) → ℝ)
    (y : Fin k → ℝ) : ℝ :=
  ∫ z : {j : Fin d // j ∉ Set.range e} → ℝ,
    f (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)

/-- Definitional expansion of `marginalSubvec`. -/
theorem marginalSubvec_def {k d : ℕ} (e : Fin k ↪o Fin d) (f : (Fin d → ℝ) → ℝ)
    (y : Fin k → ℝ) :
    marginalSubvec e f y =
      ∫ z : {j : Fin d // j ∉ Set.range e} → ℝ,
        f (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩) :=
  rfl

/-- **Proposition 6 (`Total_positivity.tex:223-224`, general subvector)**: If $f$ is nonnegative,
measurable, integrable, and $\mathrm{MTP}_2(\alpha)$, then for any strictly increasing selection
of coordinates $e : \mathrm{Fin}\,k \hookrightarrow_o \mathrm{Fin}\,d$, the marginal density
of $(X_{e(0)}, \dots, X_{e(k-1)})$ is $\mathrm{MTP}_2(\alpha \circ e)$ and
$\mathrm{MTPP}_2(\alpha \circ e)$. -/
theorem isMTP2Dir_marginalSubvec {k d : ℕ} (e : Fin k ↪o Fin d) {α : Fin d → ℝ}
    (hα : IsSignDirection α) {f : (Fin d → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mtp2 : IsMTP2Dir α f)
    (hf_int : ∀ y : Fin k → ℝ, Integrable
      (fun z : {j : Fin d // j ∉ Set.range e} → ℝ ↦
        f (dirMul α (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)))
      volume) :
    IsMTP2Dir (α ∘ e) (marginalSubvec e f) ∧ IsMTPP2Dir (α ∘ e) (marginalSubvec e f) := by
  let C := {j : Fin d // j ∉ Set.range e}
  let eSum : Fin k ⊕ C ≃ Fin d :=
    { toFun := Sum.elim e (fun c ↦ c.1)
      invFun := fun j ↦
        if hj : j ∈ Set.range e then Sum.inl (Classical.choose hj) else Sum.inr ⟨j, hj⟩
      left_inv := by
        rintro (i | ⟨j, hj⟩)
        · have hmem : e i ∈ Set.range e := ⟨i, rfl⟩
          simp only [Sum.elim_inl, hmem, ↓reduceDIte]
          exact congrArg Sum.inl (e.injective (Classical.choose_spec hmem))
        · simp [hj]
      right_inv := by
        intro j
        by_cases hj : j ∈ Set.range e
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]
          exact Classical.choose_spec hj
        · simp [hj] }
  let splitEquiv : (Fin d → ℝ) ≃ᵐ (Fin k → ℝ) × (C → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) eSum).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ C ↦ ℝ))
  let volC : Measure (C → ℝ) := Measure.pi fun _ : C ↦ volume
  have hsymm_eq (y : Fin k → ℝ) (z : C → ℝ) :
      splitEquiv.symm (y, z) =
        fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩ := by
    ext j
    have h0 : splitEquiv.symm (y, z) j =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) eSum)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ C ↦ ℝ)).symm (y, z)) j := rfl
    rw [h0, MeasurableEquiv.coe_piCongrLeft]
    by_cases hj : j ∈ Set.range e
    · have hj_eq : eSum (Sum.inl (Classical.choose hj)) = j := Classical.choose_spec hj
      conv_lhs => rw [← hj_eq, Equiv.piCongrLeft_apply_apply]
      simp only [hj, ↓reduceDIte]
      rfl
    · have hj_eq : eSum (Sum.inr ⟨j, hj⟩) = j := rfl
      conv_lhs => rw [← hj_eq, Equiv.piCongrLeft_apply_apply]
      simp only [hj, ↓reduceDIte]
      rfl
  have hdir_symm (y : Fin k → ℝ) (z : C → ℝ) :
      splitEquiv.symm (dirMul (α ∘ e) y, z) =
        dirMul α (splitEquiv.symm (y, fun c : C ↦ α c.1 * z c)) := by
    ext j
    rw [hsymm_eq, dirMul_apply, hsymm_eq]
    by_cases hj : j ∈ Set.range e
    · simp only [hj, ↓reduceDIte, dirMul_apply, Function.comp_apply]
      rw [Classical.choose_spec hj]
    · simp [hj, ← mul_assoc, IsSignDirection.mul_self hα j]
  have hmpC_fn : MeasurePreserving (fun (z : C → ℝ) (c : C) ↦ α c.1 * z c) volC volC := by
    refine measurePreserving_pi (fun _ : C ↦ (volume : Measure ℝ))
      (fun _ : C ↦ (volume : Measure ℝ)) (f := fun (c : C) (t : ℝ) ↦ α c.1 * t) fun c ↦ ?_
    by_cases hc : α c.1 = 1
    · have hid : (fun t : ℝ ↦ α c.1 * t) = id := by ext t; simp [hc]
      rw [hid]; exact MeasurePreserving.id volume
    · have hneg : α c.1 = -1 :=
        (IsSignDirection.eq_one_or_neg_one hα c.1).resolve_left hc
      have hfn : (fun t : ℝ ↦ α c.1 * t) = Neg.neg := by ext t; simp [hneg]
      rw [hfn]
      exact measurePreserving_neg_volume_real
  let eC : (C → ℝ) ≃ᵐ (C → ℝ) :=
    { toFun := fun z c ↦ α c.1 * z c
      invFun := fun z c ↦ α c.1 * z c
      left_inv := fun z ↦ by ext c; simp [← mul_assoc, IsSignDirection.mul_self hα c.1]
      right_inv := fun z ↦ by ext c; simp [← mul_assoc, IsSignDirection.mul_self hα c.1]
      measurable_toFun := hmpC_fn.measurable
      measurable_invFun := hmpC_fn.measurable }
  have hmpC : MeasurePreserving eC volC volC := hmpC_fn
  have hmarg_dir (y : Fin k → ℝ) :
      marginalSubvec e f (dirMul (α ∘ e) y) =
        ∫ z : C → ℝ, f (dirMul α (splitEquiv.symm (y, z))) ∂volC := by
    calc marginalSubvec e f (dirMul (α ∘ e) y)
        = ∫ z : C → ℝ, f (splitEquiv.symm (dirMul (α ∘ e) y, z)) ∂volC := by
            dsimp only [marginalSubvec, volC]; rw [← volume_pi]; simp_rw [hsymm_eq]; rfl
      _ = ∫ z : C → ℝ, f (dirMul α (splitEquiv.symm (y, eC z))) ∂volC := by
            simp_rw [hdir_symm]; rfl
      _ = ∫ z : C → ℝ, f (dirMul α (splitEquiv.symm (y, z))) ∂volC :=
            hmpC.integral_comp' fun z ↦ f (dirMul α (splitEquiv.symm (y, z)))
  -- Apply multivariate Ahlswede–Daykin on `volC`
  have hmtp2_sub : IsMTP2Dir (α ∘ e) (marginalSubvec e f) := by
    refine isMTP2Dir_iff.mpr fun y₁ y₂ ↦ ?_
    rw [hmarg_dir y₁, hmarg_dir y₂, hmarg_dir (y₁ ⊔ y₂), hmarg_dir (y₁ ⊓ y₂)]
    let φ : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
    let eφ : (C → ℝ) ≃ᵐ (Fin (Fintype.card C) → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card C) ↦ ℝ) φ
    let volFC : Measure (Fin (Fintype.card C) → ℝ) := Measure.pi fun _ ↦ volume
    have hmpφ : MeasurePreserving eφ volC volFC :=
      measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card C) ↦ volume) φ
    let G : (Fin k → ℝ) → (Fin (Fintype.card C) → ℝ) → ℝ :=
      fun y w ↦ f (dirMul α (splitEquiv.symm (y, eφ.symm w)))
    have hG_meas (y : Fin k → ℝ) : Measurable (G y) := by
      have h1 : Measurable fun w : Fin (Fintype.card C) → ℝ ↦
          splitEquiv.symm (y, eφ.symm w) :=
        splitEquiv.symm.measurable.comp (measurable_const.prodMk eφ.symm.measurable)
      exact hf_meas.comp ((measurable_pi_iff.mpr fun j ↦
        measurable_const.mul (measurable_pi_apply j)).comp h1)
    have hG_nn (y : Fin k → ℝ) (w : Fin (Fintype.card C) → ℝ) : 0 ≤ G y w := hf_nonneg _
    have hG_four : ∀ w₁ w₂ : Fin (Fintype.card C) → ℝ,
        ENNReal.ofReal (G y₁ w₁) * ENNReal.ofReal (G y₂ w₂) ≤
          ENNReal.ofReal (G (y₁ ⊔ y₂) (w₁ ⊔ w₂)) * ENNReal.ofReal (G (y₁ ⊓ y₂) (w₁ ⊓ w₂)) := by
      intro w₁ w₂
      rw [← ENNReal.ofReal_mul (hG_nn y₁ w₁), ← ENNReal.ofReal_mul (hG_nn (y₁ ⊔ y₂) (w₁ ⊔ w₂))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsup : splitEquiv.symm (y₁ ⊔ y₂, eφ.symm (w₁ ⊔ w₂)) =
          splitEquiv.symm (y₁, eφ.symm w₁) ⊔ splitEquiv.symm (y₂, eφ.symm w₂) := by
        ext j; simp only [hsymm_eq, Pi.sup_apply]; split_ifs <;> rfl
      have hinf : splitEquiv.symm (y₁ ⊓ y₂, eφ.symm (w₁ ⊓ w₂)) =
          splitEquiv.symm (y₁, eφ.symm w₁) ⊓ splitEquiv.symm (y₂, eφ.symm w₂) := by
        ext j; simp only [hsymm_eq, Pi.inf_apply]; split_ifs <;> rfl
      dsimp [G]; rw [hsup, hinf]
      exact isMTP2Dir_iff.mp hf_mtp2 _ _
    have had := lintegral_pi_mul_le_of_four_functions
      (fun _ : Fin (Fintype.card C) ↦ (volume : Measure ℝ))
      (hG_meas y₁).ennreal_ofReal (hG_meas y₂).ennreal_ofReal
      (hG_meas (y₁ ⊔ y₂)).ennreal_ofReal (hG_meas (y₁ ⊓ y₂)).ennreal_ofReal hG_four
    have hint_rewrite (y : Fin k → ℝ) :
        ∫ z : C → ℝ, f (dirMul α (splitEquiv.symm (y, z))) ∂volC =
          ∫ w : Fin (Fintype.card C) → ℝ, G y w ∂volFC := by
      rw [← hmpφ.integral_comp' (G y)]
      congr 1 with z
      simp [G]
    have hIntG (y : Fin k → ℝ) : Integrable (G y) volFC := by
      have hC_int : Integrable (fun z : C → ℝ ↦ f (dirMul α (splitEquiv.symm (y, z)))) volC := by
        have heq_fn : (fun z : C → ℝ ↦ f (dirMul α (splitEquiv.symm (y, z)))) =
            fun z : C → ℝ ↦ f (dirMul α (fun j ↦
              if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)) := by
          ext z; rw [hsymm_eq]
        rw [heq_fn]
        have hvol : volC = (volume : Measure (C → ℝ)) := volume_pi.symm
        rw [hvol]
        exact hf_int y
      have hcomp : (G y) ∘ eφ = fun z : C → ℝ ↦ f (dirMul α (splitEquiv.symm (y, z))) := by
        ext z; simp [G]
      exact (hmpφ.integrable_comp_emb eφ.measurableEmbedding).mp (hcomp ▸ hC_int)
    have heq (y : Fin k → ℝ) :
        ENNReal.ofReal (∫ w, G y w ∂volFC) = ∫⁻ w, ENNReal.ofReal (G y w) ∂volFC :=
      ofReal_integral_eq_lintegral_ofReal (hIntG y) (Filter.Eventually.of_forall (hG_nn y))
    rw [hint_rewrite y₁, hint_rewrite y₂, hint_rewrite (y₁ ⊔ y₂), hint_rewrite (y₁ ⊓ y₂),
      ← ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (a := ∫ w, G (y₁ ⊔ y₂) w ∂volFC) (b := ∫ w, G (y₁ ⊓ y₂) w ∂volFC)
          (integral_nonneg (μ := volFC) fun w ↦ hG_nn (y₁ ⊔ y₂) w)
          (integral_nonneg (μ := volFC) fun w ↦ hG_nn (y₁ ⊓ y₂) w)),
      ENNReal.ofReal_mul (integral_nonneg (μ := volFC) fun w ↦ hG_nn y₁ w),
      ENNReal.ofReal_mul (integral_nonneg (μ := volFC) fun w ↦ hG_nn (y₁ ⊔ y₂) w),
      heq y₁, heq y₂, heq (y₁ ⊔ y₂), heq (y₁ ⊓ y₂)]
    exact had
  have hαe : IsSignDirection (α ∘ e) :=
    isSignDirection_iff.mpr fun i ↦ isSignDirection_iff.mp hα (e i)
  exact ⟨hmtp2_sub, isMTP2Dir_implies_isMTPP2Dir hαe hmtp2_sub⟩

/-- **Proposition 6 (`Total_positivity.tex:223-224`, strictly positive subvector)**: Any subvector
of a strictly positive integrable $\mathrm{MTPP}_2(\alpha)$ random vector is
$\mathrm{MTPP}_2(\alpha \circ e)$. -/
theorem isMTPP2Dir_marginalSubvec_of_pos {k d : ℕ} (e : Fin k ↪o Fin d) {α : Fin d → ℝ}
    (hα : IsSignDirection α) {f : (Fin d → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : ∀ y : Fin k → ℝ, Integrable
      (fun z : {j : Fin d // j ∉ Set.range e} → ℝ ↦
        f (dirMul α (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)))
      volume) :
    IsMTPP2Dir (α ∘ e) (marginalSubvec e f) :=
  (isMTP2Dir_marginalSubvec e hα hf_meas (fun x ↦ (hf_pos x).le)
    ((isMTP2Dir_iff_isMTPP2Dir_of_pos hα hf_pos).mpr hf_mtpp2) hf_int).2

/-- **Proposition 6 (`Total_positivity.tex:223-224`, product-supported subvector)**: Any subvector
of a nonnegative integrable $\mathrm{MTPP}_2(\alpha)$ random vector with Cartesian-product
positivity set $\{z \mid 0 < f(z)\} = \prod_i S_i$ is $\mathrm{MTPP}_2(\alpha \circ e)$. -/
theorem isMTPP2Dir_marginalSubvec_of_prodSupport {k d : ℕ} (e : Fin k ↪o Fin d) {α : Fin d → ℝ}
    (hα : IsSignDirection α) {f : (Fin d → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (S : Fin d → Set ℝ)
    (hsupp : ∀ z, 0 < f z ↔ ∀ i, z i ∈ S i) (hf_mtpp2 : IsMTPP2Dir α f)
    (hf_int : ∀ y : Fin k → ℝ, Integrable
      (fun z : {j : Fin d // j ∉ Set.range e} → ℝ ↦
        f (dirMul α (fun j ↦ if hj : j ∈ Set.range e then y (Classical.choose hj) else z ⟨j, hj⟩)))
      volume) :
    IsMTPP2Dir (α ∘ e) (marginalSubvec e f) :=
  (isMTP2Dir_marginalSubvec e hα hf_meas hf_nonneg
    ((isMTP2Dir_iff_isMTPP2Dir_of_prodSupport hα hf_nonneg S hsupp).mpr hf_mtpp2) hf_int).2

end Subvectors

/-! ### 3. Concatenation, Independence, Monotone Maps, and Kernel Mixtures (Props. 7–10) -/

section FurtherProperties

/-- **Proposition 7 (`Total_positivity.tex:267-268`, $\mathrm{MTP}_2(\alpha, \beta)$)**:
If $f$ is nonnegative $\mathrm{MTP}_2(\alpha)$ and $g$ is nonnegative $\mathrm{MTP}_2(\beta)$,
then their independent concatenation $z \mapsto f(z^{(1)}) g(z^{(2)})$ is
$\mathrm{MTP}_2(\alpha, \beta)$. -/
theorem isMTP2Dir_append_mul {d₁ d₂ : ℕ} {α : Fin d₁ → ℝ} {β : Fin d₂ → ℝ}
    {f : (Fin d₁ → ℝ) → ℝ} {g : (Fin d₂ → ℝ) → ℝ}
    (hf : IsMTP2Dir α f) (hg : IsMTP2Dir β g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    IsMTP2Dir (Fin.append α β) (fun z : Fin (d₁ + d₂) → ℝ ↦
      f (fun i ↦ z (Fin.castAdd d₂ i)) * g (fun j ↦ z (Fin.natAdd d₁ j))) := by
  have h1 : (fun z : Fin (d₁ + d₂) → ℝ ↦
      f (fun i ↦ dirMul (Fin.append α β) z (Fin.castAdd d₂ i)) *
      g (fun j ↦ dirMul (Fin.append α β) z (Fin.natAdd d₁ j))) =
      fun z : Fin (d₁ + d₂) → ℝ ↦
        f (dirMul α (fun i ↦ z (Fin.castAdd d₂ i))) *
        g (dirMul β (fun j ↦ z (Fin.natAdd d₁ j))) := by
    ext z; congr 1
    · congr 1; ext i; simp [dirMul_apply, Fin.append_left]
    · congr 1; ext j; simp [dirMul_apply, Fin.append_right]
  rw [isMTP2Dir_iff_isMultivariateTP2_dirMul, h1]
  exact isMultivariateTP2_append_mul
    ((isMTP2Dir_iff_isMultivariateTP2_dirMul α f).mp hf)
    ((isMTP2Dir_iff_isMultivariateTP2_dirMul β g).mp hg)
    (fun x ↦ hf₀ (dirMul α x)) (fun y ↦ hg₀ (dirMul β y))

/-- **Proposition 7 (`Total_positivity.tex:267-268`, $\mathrm{MTPP}_2(\alpha, \beta)$)**:
If $f$ is nonnegative $\mathrm{MTPP}_2(\alpha)$ and $g$ is nonnegative $\mathrm{MTPP}_2(\beta)$
for sign directions $\alpha, \beta$, then their independent concatenation is
$\mathrm{MTPP}_2(\alpha, \beta)$. -/
theorem isMTPP2Dir_append_mul {d₁ d₂ : ℕ} {α : Fin d₁ → ℝ} {β : Fin d₂ → ℝ}
    (hα : IsSignDirection α) (hβ : IsSignDirection β)
    {f : (Fin d₁ → ℝ) → ℝ} {g : (Fin d₂ → ℝ) → ℝ}
    (hf : IsMTPP2Dir α f) (hg : IsMTPP2Dir β g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    IsMTPP2Dir (Fin.append α β) (fun z : Fin (d₁ + d₂) → ℝ ↦
      f (fun i ↦ z (Fin.castAdd d₂ i)) * g (fun j ↦ z (Fin.natAdd d₁ j))) := by
  have hαβ : IsSignDirection (Fin.append α β) := by
    refine isSignDirection_iff.mpr fun k ↦ Fin.addCases ?_ ?_ k
    · intro i; simp [Fin.append_left, isSignDirection_iff.mp hα i]
    · intro j; simp [Fin.append_right, isSignDirection_iff.mp hβ j]
  have h1 : (fun z : Fin (d₁ + d₂) → ℝ ↦
      f (fun i ↦ dirMul (Fin.append α β) z (Fin.castAdd d₂ i)) *
      g (fun j ↦ dirMul (Fin.append α β) z (Fin.natAdd d₁ j))) =
      fun z : Fin (d₁ + d₂) → ℝ ↦
        f (dirMul α (fun i ↦ z (Fin.castAdd d₂ i))) *
        g (dirMul β (fun j ↦ z (Fin.natAdd d₁ j))) := by
    ext z; congr 1
    · congr 1; ext i; simp [dirMul_apply, Fin.append_left]
    · congr 1; ext j; simp [dirMul_apply, Fin.append_right]
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul hαβ, h1]
  exact isPairwiseTP2_append_mul
    ((isMTPP2Dir_iff_isPairwiseTP2_dirMul hα f).mp hf)
    ((isMTPP2Dir_iff_isPairwiseTP2_dirMul hβ g).mp hg)
    (fun x ↦ hf₀ (dirMul α x)) (fun y ↦ hg₀ (dirMul β y))

/-- **Proposition 8 (`Total_positivity.tex:287-288`, $\mathrm{MTP}_2(\alpha)$)**: Every separable
product density $x \mapsto \prod_{i=0}^{d-1} g_i(x_i)$ of independent random variables is
$\mathrm{MTP}_2(\alpha)$ for every direction $\alpha \in \mathbb{R}^d$. -/
theorem isMTP2Dir_pi_prod {d : ℕ} (α : Fin d → ℝ) (g : Fin d → ℝ → ℝ) :
    IsMTP2Dir α (fun x : Fin d → ℝ ↦ ∏ i, g i (x i)) :=
  isMTP2Dir_iff.mpr fun x y ↦ by
    simpa only [dirMul_apply] using isMultivariateTP2_pi_prod (fun i t ↦ g i (α i * t)) x y

/-- **Proposition 8 (`Total_positivity.tex:287-288`, $\mathrm{MTPP}_2(\alpha)$)**: Every separable
product density $x \mapsto \prod_{i=0}^{d-1} g_i(x_i)$ of independent random variables is
$\mathrm{MTPP}_2(\alpha)$ for every sign direction $\alpha$. -/
theorem isMTPP2Dir_pi_prod {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    (g : Fin d → ℝ → ℝ) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ ∏ i, g i (x i)) :=
  isMTP2Dir_implies_isMTPP2Dir hα (isMTP2Dir_pi_prod α g)

/-- **Proposition 9 (`Total_positivity.tex:290-291`, density pullback under order isomorphisms)**:
If $f$ is $\mathrm{MTPP}_2(\alpha)$ for a sign direction $\alpha$ and
$\varphi_0, \dots, \varphi_{d-1} : \mathbb{R} \simeq_o \mathbb{R}$ are monotone bijections, then
the transformed density $g(x) = f(\alpha_0 \varphi_0^{-1}(\alpha_0 x_0), \dots,
\alpha_{d-1} \varphi_{d-1}^{-1}(\alpha_{d-1} x_{d-1}))$ (`Total_positivity.tex:294`) is
$\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_dir_orderIso_pullback {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : (Fin d → ℝ) → ℝ} (hf : IsMTPP2Dir α f) (φ : Fin d → ℝ ≃o ℝ) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ f (fun i ↦ α i * (φ i).symm (α i * x i))) := by
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul hα] at hf ⊢
  intro i j hij z u u' v v' hu hv
  have h_eval (a b : ℝ) :
      f (fun k ↦ α k * (φ k).symm
        (α k * dirMul α (Function.update (Function.update z i a) j b) k)) =
      f (dirMul α (Function.update (Function.update (fun k ↦ (φ k).symm (z k)) i ((φ i).symm a))
        j ((φ j).symm b))) := by
    congr 1; ext k
    simp only [dirMul_apply, ← mul_assoc, IsSignDirection.mul_self hα k, one_mul,
      Function.update_apply]
    split_ifs with hk1 hk2
    · subst hk1; rfl
    · subst hk2; rfl
    · rfl
  dsimp only
  rw [h_eval u' v, h_eval u v', h_eval u v, h_eval u' v']
  exact hf i j hij (fun k ↦ (φ k).symm (z k)) ((φ i).symm.monotone hu) ((φ j).symm.monotone hv)

/-- **Proposition 9 (`Total_positivity.tex:290-291`, coordinatewise monotone precomposition)**:
If $H$ is $\mathrm{MTPP}_2(\alpha)$ for a sign direction $\alpha$ and
$\psi_0, \dots, \psi_{d-1} : \mathbb{R} \to \mathbb{R}$ are arbitrary nondecreasing functions
satisfying $\alpha_i \psi_i(\alpha_i t)$ nondecreasing in $t$, then
$x \mapsto H(\psi_0(x_0), \dots, \psi_{d-1}(x_{d-1}))$ is $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_comp_monotone {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {H : (Fin d → ℝ) → ℝ} (hH : IsMTPP2Dir α H) {ψ : Fin d → ℝ → ℝ}
    (hψ : ∀ i, Monotone fun t ↦ α i * ψ i (α i * t)) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ H (fun i ↦ ψ i (x i))) := by
  rw [isMTPP2Dir_iff_isPairwiseTP2_dirMul hα] at hH ⊢
  intro i j hij z u u' v v' hu hv
  have h_eval (a b : ℝ) :
      H (fun k ↦ ψ k (dirMul α (Function.update (Function.update z i a) j b) k)) =
      H (dirMul α (Function.update
        (Function.update (fun k ↦ α k * ψ k (α k * z k)) i (α i * ψ i (α i * a)))
        j (α j * ψ j (α j * b)))) := by
    congr 1; ext k
    simp only [dirMul_apply, Function.update_apply]
    split_ifs with hk1 hk2
    · subst hk1; simp [← mul_assoc, IsSignDirection.mul_self hα k]
    · subst hk2; simp [← mul_assoc, IsSignDirection.mul_self hα k]
    · simp [← mul_assoc, IsSignDirection.mul_self hα k]
  dsimp only
  rw [h_eval u' v, h_eval u v', h_eval u v, h_eval u' v']
  exact hH i j hij (fun k ↦ α k * ψ k (α k * z k)) (hψ i hu) (hψ j hv)

private theorem monotone_conj_sign {α : ℝ} (hα : α = 1 ∨ α = -1) {ψ : ℝ → ℝ}
    (hψ : Monotone ψ) : Monotone fun t ↦ α * ψ (α * t) := by
  intro t₁ t₂ ht
  rcases hα with rfl | rfl
  · simpa only [one_mul] using hψ ht
  · simp only [neg_one_mul, neg_le_neg_iff]
    exact hψ (neg_le_neg ht)

/-- **Proposition 9 (`Total_positivity.tex:290-291`, arbitrary nondecreasing coordinatewise
precomposition)**: If $H$ is $\mathrm{MTPP}_2(\alpha)$ for a sign direction $\alpha$ and
$\psi_0, \dots, \psi_{d-1} : \mathbb{R} \to \mathbb{R}$ are nondecreasing, then
$x \mapsto H(\psi_0(x_0), \dots, \psi_{d-1}(x_{d-1}))$ is $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_comp_monotone' {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {H : (Fin d → ℝ) → ℝ} (hH : IsMTPP2Dir α H) {ψ : Fin d → ℝ → ℝ}
    (hψ : ∀ i, Monotone (ψ i)) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ H (fun i ↦ ψ i (x i))) :=
  isMTPP2Dir_comp_monotone hα hH fun i ↦ monotone_conj_sign (hα.eq_one_or_neg_one i) (hψ i)

/-- **Proposition 9 (`Total_positivity.tex:290-291`, $\mathrm{MTP}_2(\alpha)$ coordinatewise
monotone precomposition)**: If $H$ is $\mathrm{MTP}_2(\alpha)$ for a sign direction $\alpha$ and
$\psi_0, \dots, \psi_{d-1} : \mathbb{R} \to \mathbb{R}$ are nondecreasing, then
$x \mapsto H(\psi_0(x_0), \dots, \psi_{d-1}(x_{d-1}))$ is $\mathrm{MTP}_2(\alpha)$. -/
theorem isMTP2Dir_comp_monotone {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {H : (Fin d → ℝ) → ℝ} (hH : IsMTP2Dir α H) {ψ : Fin d → ℝ → ℝ}
    (hψ : ∀ i, Monotone (ψ i)) :
    IsMTP2Dir α (fun x : Fin d → ℝ ↦ H (fun i ↦ ψ i (x i))) := by
  rw [isMTP2Dir_iff] at hH ⊢
  intro x y
  let g : Fin d → ℝ → ℝ := fun i t ↦ α i * ψ i (α i * t)
  have hg : ∀ i, Monotone (g i) := fun i ↦ monotone_conj_sign (hα.eq_one_or_neg_one i) (hψ i)
  have hsup : (fun i ↦ g i (x i)) ⊔ (fun i ↦ g i (y i)) = fun i ↦ g i ((x ⊔ y) i) := by
    ext i; simp only [Pi.sup_apply]; exact ((hg i).map_sup (x i) (y i)).symm
  have hinf : (fun i ↦ g i (x i)) ⊓ (fun i ↦ g i (y i)) = fun i ↦ g i ((x ⊓ y) i) := by
    ext i; simp only [Pi.inf_apply]; exact ((hg i).map_inf (x i) (y i)).symm
  have hrew (z : Fin d → ℝ) :
      (fun i ↦ ψ i (dirMul α z i)) = dirMul α (fun i ↦ g i (z i)) := by
    ext i
    simp only [dirMul_apply, g, ← mul_assoc, hα.mul_self i, one_mul]
  rw [hrew x, hrew y, hrew (x ⊔ y), hrew (x ⊓ y), ← hsup, ← hinf]
  exact hH (fun i ↦ g i (x i)) (fun i ↦ g i (y i))

/-- Multiplying an $\mathrm{MTP}_2(\alpha)$ function by a nonnegative separable product
$x \mapsto \prod_i w_i(x_i)$ preserves $\mathrm{MTP}_2(\alpha)$. -/
theorem isMTP2Dir_mul_pi_prod {d : ℕ} {α : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsMTP2Dir α f) {w : Fin d → ℝ → ℝ} (hw : ∀ i t, 0 ≤ w i t) :
    IsMTP2Dir α (fun x : Fin d → ℝ ↦ f x * ∏ i, w i (x i)) := by
  rw [isMTP2Dir_iff] at hf ⊢
  intro x y
  have hprod_nonneg : 0 ≤ ∏ i : Fin d, w i (dirMul α x i) * w i (dirMul α y i) :=
    Finset.prod_nonneg fun i _ ↦ mul_nonneg (hw i _) (hw i _)
  have hprod_eq :
      (∏ i : Fin d, w i (dirMul α (x ⊔ y) i)) * (∏ i : Fin d, w i (dirMul α (x ⊓ y) i)) =
        (∏ i : Fin d, w i (dirMul α x i)) * (∏ i : Fin d, w i (dirMul α y i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [dirMul_apply, Pi.sup_apply, Pi.inf_apply]
    rcases le_total (x i) (y i) with hxy | hyx
    · rw [sup_of_le_right hxy, inf_of_le_left hxy, mul_comm]
    · rw [sup_of_le_left hyx, inf_of_le_right hyx]
  calc (f (dirMul α x) * ∏ i, w i (dirMul α x i)) *
        (f (dirMul α y) * ∏ i, w i (dirMul α y i))
      = (f (dirMul α x) * f (dirMul α y)) *
          ((∏ i, w i (dirMul α x i)) * (∏ i, w i (dirMul α y i))) := by ring
    _ ≤ (f (dirMul α (x ⊔ y)) * f (dirMul α (x ⊓ y))) *
          ((∏ i, w i (dirMul α x i)) * (∏ i, w i (dirMul α y i))) := by
        refine mul_le_mul_of_nonneg_right (hf x y) ?_
        rwa [← Finset.prod_mul_distrib]
    _ = (f (dirMul α (x ⊔ y)) * ∏ i, w i (dirMul α (x ⊔ y) i)) *
          (f (dirMul α (x ⊓ y)) * ∏ i, w i (dirMul α (x ⊓ y) i)) := by
        rw [← hprod_eq]; ring

/-- Multiplying an $\mathrm{MTPP}_2(\alpha)$ function by a nonnegative separable product
$x \mapsto \prod_i w_i(x_i)$ preserves $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_mul_pi_prod {d : ℕ} {α : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsMTPP2Dir α f) {w : Fin d → ℝ → ℝ} (hw : ∀ i t, 0 ≤ w i t) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ f x * ∏ i, w i (x i)) := by
  rw [isMTPP2Dir_iff] at hf ⊢
  intro x i j hij u u' v v' hu hv
  have hprod_eq :
      (∏ k : Fin d, w k (Function.update (Function.update x i (α i * u')) j (α j * v) k)) *
        (∏ k : Fin d, w k (Function.update (Function.update x i (α i * u)) j (α j * v') k)) =
      (∏ k : Fin d, w k (Function.update (Function.update x i (α i * u)) j (α j * v) k)) *
        (∏ k : Fin d, w k (Function.update (Function.update x i (α i * u')) j (α j * v') k)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Function.update_apply]
    by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · by_cases hki : k = i
      · subst hki; simp [hkj, mul_comm]
      · simp [hkj, hki]
  have hprod_nn :
      0 ≤ (∏ k : Fin d, w k (Function.update (Function.update x i (α i * u)) j (α j * v) k)) *
        (∏ k : Fin d, w k (Function.update (Function.update x i (α i * u')) j (α j * v') k)) :=
    mul_nonneg (Finset.prod_nonneg fun k _ ↦ hw k _) (Finset.prod_nonneg fun k _ ↦ hw k _)
  calc (f (Function.update (Function.update x i (α i * u')) j (α j * v)) *
          ∏ k, w k (Function.update (Function.update x i (α i * u')) j (α j * v) k)) *
        (f (Function.update (Function.update x i (α i * u)) j (α j * v')) *
          ∏ k, w k (Function.update (Function.update x i (α i * u)) j (α j * v') k))
      = (f (Function.update (Function.update x i (α i * u')) j (α j * v)) *
          f (Function.update (Function.update x i (α i * u)) j (α j * v'))) *
        ((∏ k, w k (Function.update (Function.update x i (α i * u')) j (α j * v) k)) *
          (∏ k, w k (Function.update (Function.update x i (α i * u)) j (α j * v') k))) := by
        ring
    _ = (f (Function.update (Function.update x i (α i * u')) j (α j * v)) *
          f (Function.update (Function.update x i (α i * u)) j (α j * v'))) *
        ((∏ k, w k (Function.update (Function.update x i (α i * u)) j (α j * v) k)) *
          (∏ k, w k (Function.update (Function.update x i (α i * u')) j (α j * v') k))) := by
        rw [hprod_eq]
    _ ≤ (f (Function.update (Function.update x i (α i * u)) j (α j * v)) *
          f (Function.update (Function.update x i (α i * u')) j (α j * v'))) *
        ((∏ k, w k (Function.update (Function.update x i (α i * u)) j (α j * v) k)) *
          (∏ k, w k (Function.update (Function.update x i (α i * u')) j (α j * v') k))) :=
        mul_le_mul_of_nonneg_right (hf x i j hij hu hv) hprod_nn
    _ = _ := by ring

private lemma lintegral_pi_comp_orderIso_mul_deriv {d : ℕ}
    (φ : Fin d → ℝ ≃o ℝ) (w : Fin d → ℝ → ℝ)
    (hw : ∀ i y, HasDerivAt (φ i).symm (w i y) y)
    (h : (Fin d → ℝ) → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y : Fin d → ℝ, h y * ∏ i : Fin d, ENNReal.ofReal (w i (y i))
        ∂(Measure.pi fun _ : Fin d ↦ volume) =
      ∫⁻ x : Fin d → ℝ, h (fun i ↦ φ i (x i)) ∂(Measure.pi fun _ : Fin d ↦ volume) := by
  induction d with
  | zero =>
    have h1 : (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) = Measure.dirac ![] := by
      convert Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure ℝ))
    simp only [h1, lintegral_dirac, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    congr 2; ext i; exact Fin.elim0 i
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (d + 1) ↦ volume)
        (volume.prod (Measure.pi fun _ : Fin d ↦ volume)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ volume) 0
    have hw_nn : ∀ i y, 0 ≤ w i y := fun i y ↦
      (hw i y).deriv ▸ (φ i).symm.monotone.deriv_nonneg
    have hw_meas : ∀ i, Measurable (w i) := fun i ↦ by
      have heq : w i = deriv (φ i).symm := funext fun y ↦ (hw i y).deriv.symm
      rw [heq]; exact measurable_deriv _
    have hlhs_prod :
        ∫⁻ y : Fin (d + 1) → ℝ, h y * ∏ i : Fin (d + 1), ENNReal.ofReal (w i (y i))
            ∂(Measure.pi fun _ : Fin (d + 1) ↦ volume) =
          ∫⁻ y₀ : ℝ, ENNReal.ofReal (w 0 y₀) *
            (∫⁻ y' : Fin d → ℝ, h (Fin.cons y₀ y') *
              ∏ j : Fin d, ENNReal.ofReal (w j.succ (y' j))
                ∂(Measure.pi fun _ : Fin d ↦ volume)) ∂volume := by
      have hmeas_lhs : Measurable fun y : Fin (d + 1) → ℝ ↦
          h y * ∏ i : Fin (d + 1), ENNReal.ofReal (w i (y i)) :=
        hh.mul (Finset.measurable_prod _ fun i _ ↦
          (hw_meas i).ennreal_ofReal.comp (measurable_pi_apply i))
      have hint_meas : Measurable fun p : ℝ × (Fin d → ℝ) ↦
          h (Fin.cons p.1 p.2) *
            (ENNReal.ofReal (w 0 p.1) * ∏ j : Fin d, ENNReal.ofReal (w j.succ (p.2 j))) := by
        have hcons :
            Measurable fun p : ℝ × (Fin d → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) := by
          have : (fun p : ℝ × (Fin d → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) = ⇑e.symm := by
            ext ⟨y₀, y'⟩ k; refine Fin.cases ?_ ?_ k <;> simp [e]
          rw [this]; exact e.symm.measurable
        refine (hh.comp hcons).mul ((hw_meas 0).ennreal_ofReal.comp measurable_fst |>.mul ?_)
        exact Finset.measurable_prod _ fun j _ ↦
          (hw_meas j.succ).ennreal_ofReal.comp ((measurable_pi_apply j).comp measurable_snd)
      rw [← hmp.symm.lintegral_comp' hmeas_lhs.aemeasurable]
      have hrew : (fun p : ℝ × (Fin d → ℝ) ↦
          h (e.symm p) * ∏ i : Fin (d + 1), ENNReal.ofReal (w i (e.symm p i))) =
          fun p : ℝ × (Fin d → ℝ) ↦
            h (Fin.cons p.1 p.2) *
              (ENNReal.ofReal (w 0 p.1) * ∏ j : Fin d, ENNReal.ofReal (w j.succ (p.2 j))) := by
        ext ⟨y₀, y'⟩
        have hsymm : e.symm (y₀, y') = Fin.cons y₀ y' := by
          ext k; refine Fin.cases ?_ ?_ k <;> simp [e]
        rw [hsymm, Fin.prod_univ_succ]; rfl
      rw [hrew, lintegral_prod _ hint_meas.aemeasurable]
      refine lintegral_congr fun y₀ ↦ ?_
      have hinner_meas : Measurable fun y' : Fin d → ℝ ↦
          h (Fin.cons y₀ y') * ∏ j : Fin d, ENNReal.ofReal (w j.succ (y' j)) := by
        have hcons : Measurable fun y' : Fin d → ℝ ↦ (Fin.cons y₀ y' : Fin (d + 1) → ℝ) := by
          have : (fun y' : Fin d → ℝ ↦ (Fin.cons y₀ y' : Fin (d + 1) → ℝ)) =
              fun y' ↦ e.symm (y₀, y') := by
            ext y' k; refine Fin.cases ?_ ?_ k <;> simp [e]
          rw [this]; exact e.symm.measurable.comp (measurable_const.prodMk measurable_id)
        exact (hh.comp hcons).mul (Finset.measurable_prod _ fun j _ ↦
          (hw_meas j.succ).ennreal_ofReal.comp (measurable_pi_apply j))
      rw [← lintegral_const_mul _ hinner_meas]
      refine lintegral_congr fun y' ↦ ?_; ring
    have hrhs_prod :
        ∫⁻ x : Fin (d + 1) → ℝ, h (fun i ↦ φ i (x i))
            ∂(Measure.pi fun _ : Fin (d + 1) ↦ volume) =
          ∫⁻ x₀ : ℝ,
            (∫⁻ x' : Fin d → ℝ, h (Fin.cons (φ 0 x₀) (fun j ↦ φ j.succ (x' j)))
              ∂(Measure.pi fun _ : Fin d ↦ volume)) ∂volume := by
      have hφ_meas : Measurable fun x : Fin (d + 1) → ℝ ↦ fun i ↦ φ i (x i) :=
        measurable_pi_iff.mpr fun i ↦ (φ i).monotone.measurable.comp (measurable_pi_apply i)
      have hint_meas : Measurable fun p : ℝ × (Fin d → ℝ) ↦
          h (Fin.cons (φ 0 p.1) (fun j ↦ φ j.succ (p.2 j))) := by
        have hcomp : (fun p : ℝ × (Fin d → ℝ) ↦
            h (Fin.cons (φ 0 p.1) (fun j ↦ φ j.succ (p.2 j)))) =
            fun p ↦ h (fun i ↦ φ i (e.symm p i)) := by
          ext ⟨x₀, x'⟩
          congr 1; ext k
          have hsymm : e.symm (x₀, x') = Fin.cons x₀ x' := by
            ext m; refine Fin.cases ?_ ?_ m <;> simp [e]
          rw [hsymm]; refine Fin.cases ?_ ?_ k <;> simp
        rw [hcomp]
        exact hh.comp (hφ_meas.comp e.symm.measurable)
      have hmp_eq :
          ∫⁻ x : Fin (d + 1) → ℝ, h (fun i ↦ φ i (x i))
              ∂(Measure.pi fun _ : Fin (d + 1) ↦ volume) =
            ∫⁻ p : ℝ × (Fin d → ℝ), h (fun i ↦ φ i (e.symm p i))
              ∂(volume.prod (Measure.pi fun _ : Fin d ↦ volume)) :=
        (hmp.symm.lintegral_comp (hh.comp hφ_meas)).symm
      rw [hmp_eq]
      have hrew : (fun p : ℝ × (Fin d → ℝ) ↦ h (fun i ↦ φ i (e.symm p i))) =
          fun p : ℝ × (Fin d → ℝ) ↦ h (Fin.cons (φ 0 p.1) (fun j ↦ φ j.succ (p.2 j))) := by
        ext ⟨x₀, x'⟩
        have hsymm : e.symm (x₀, x') = Fin.cons x₀ x' := by
          ext m; refine Fin.cases ?_ ?_ m <;> simp [e]
        rw [hsymm]; congr 1; ext k; refine Fin.cases ?_ ?_ k <;> simp
      rw [hrew, lintegral_prod _ hint_meas.aemeasurable]
    rw [hlhs_prod, hrhs_prod]
    have h_inner_ih : ∀ y₀ : ℝ,
        ∫⁻ y' : Fin d → ℝ, h (Fin.cons y₀ y') *
            ∏ j : Fin d, ENNReal.ofReal (w j.succ (y' j))
            ∂(Measure.pi fun _ : Fin d ↦ volume) =
          ∫⁻ x' : Fin d → ℝ, h (Fin.cons y₀ (fun j ↦ φ j.succ (x' j)))
            ∂(Measure.pi fun _ : Fin d ↦ volume) := by
      intro y₀
      have hh₀ : Measurable fun y' : Fin d → ℝ ↦ h (Fin.cons y₀ y') := by
        have hcons : (fun y' : Fin d → ℝ ↦ (Fin.cons y₀ y' : Fin (d + 1) → ℝ)) =
            fun y' ↦ e.symm (y₀, y') := by
          ext y' k; refine Fin.cases ?_ ?_ k <;> simp [e]
        have hcons_meas : Measurable fun y' : Fin d → ℝ ↦ (Fin.cons y₀ y' : Fin (d + 1) → ℝ) := by
          rw [hcons]; exact e.symm.measurable.comp (measurable_const.prodMk measurable_id)
        exact hh.comp hcons_meas
      exact ih (fun j ↦ φ j.succ) (fun j ↦ w j.succ) (fun j ↦ hw j.succ)
        (fun y' ↦ h (Fin.cons y₀ y')) hh₀
    simp_rw [h_inner_ih]
    let H : ℝ → ℝ≥0∞ := fun x₀ ↦
      ∫⁻ x' : Fin d → ℝ, h (Fin.cons x₀ (fun j ↦ φ j.succ (x' j)))
        ∂(Measure.pi fun _ : Fin d ↦ volume)
    change ∫⁻ y₀ : ℝ, ENNReal.ofReal (w 0 y₀) * H y₀ ∂volume =
      ∫⁻ x₀ : ℝ, H (φ 0 x₀) ∂volume
    have himg : (φ 0).symm '' Set.univ = Set.univ :=
      Set.image_univ_of_surjective (φ 0).symm.surjective
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.univ) MeasurableSet.univ
      (fun y₀ _ ↦ (hw 0 y₀).hasDerivWithinAt) (φ 0).symm.injective.injOn (fun x ↦ H (φ 0 x))
    rw [himg, setLIntegral_univ, setLIntegral_univ] at hcov
    have hrew_abs : ∀ y₀ : ℝ,
        ENNReal.ofReal |w 0 y₀| * H (φ 0 ((φ 0).symm y₀)) =
          ENNReal.ofReal (w 0 y₀) * H y₀ := fun y₀ ↦ by
      rw [abs_of_nonneg (hw_nn 0 y₀), OrderIso.apply_symm_apply]
    simp_rw [hrew_abs] at hcov
    exact hcov.symm

/-- **Proposition 9 (`Total_positivity.tex:290-296`, pushforward Jacobian density)**:
For coordinatewise order isomorphisms
$\varphi_0, \dots, \varphi_{d-1} : \mathbb{R} \simeq_o \mathbb{R}$
whose inverses have derivatives $w_i = (\varphi_i^{-1})'$ everywhere, pushing forward a measure
on $\mathbb{R}^d$ with nonnegative measurable Lebesgue density $f$ along
$x \mapsto (\varphi_0(x_0), \dots, \varphi_{d-1}(x_{d-1}))$ produces the Lebesgue density
$y \mapsto f(\varphi_0^{-1}(y_0), \dots, \varphi_{d-1}^{-1}(y_{d-1}))
\prod_{i=0}^{d-1} w_i(y_i)$. -/
theorem map_pi_comp_orderIso_withDensity {d : ℕ}
    (φ : Fin d → ℝ ≃o ℝ) (w : Fin d → ℝ → ℝ)
    (hw : ∀ i y, HasDerivAt (φ i).symm (w i y) y)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    ((Measure.pi fun _ : Fin d ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x)).map
        (fun x i ↦ φ i (x i)) =
      (Measure.pi fun _ : Fin d ↦ volume).withDensity fun y ↦
        ENNReal.ofReal (f (fun i ↦ (φ i).symm (y i)) * ∏ i, w i (y i)) := by
  have hw_nn : ∀ i y, 0 ≤ w i y := fun i y ↦
    (hw i y).deriv ▸ (φ i).symm.monotone.deriv_nonneg
  have hT_meas : Measurable fun x : Fin d → ℝ ↦ fun i ↦ φ i (x i) :=
    measurable_pi_iff.mpr fun i ↦ (φ i).monotone.measurable.comp (measurable_pi_apply i)
  ext S hS
  rw [Measure.map_apply hT_meas hS, withDensity_apply _ (hT_meas hS), withDensity_apply _ hS,
    ← lintegral_indicator (hT_meas hS), ← lintegral_indicator hS]
  have hf_rew :
      ∫⁻ x : Fin d → ℝ, (S.indicator fun y ↦ ENNReal.ofReal (f (fun i ↦ (φ i).symm (y i))))
          (fun i ↦ φ i (x i)) ∂(Measure.pi fun _ : Fin d ↦ volume) =
        ∫⁻ x : Fin d → ℝ, ((fun x i ↦ φ i (x i)) ⁻¹' S).indicator
          (fun x ↦ ENNReal.ofReal (f x)) x ∂(Measure.pi fun _ : Fin d ↦ volume) := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (fun i ↦ φ i (x i)) ∈ S
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (show x ∈ (fun x i ↦ φ i (x i)) ⁻¹' S from hx)]
      congr 2; ext i; simp
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show x ∉ (fun x i ↦ φ i (x i)) ⁻¹' S from hx)]
  have hh_meas : Measurable (S.indicator fun y : Fin d → ℝ ↦
      ENNReal.ofReal (f (fun i ↦ (φ i).symm (y i)))) := by
    refine (hf_meas.comp (measurable_pi_iff.mpr fun i ↦
      (φ i).symm.monotone.measurable.comp (measurable_pi_apply i))).ennreal_ofReal.indicator hS
  have hid := lintegral_pi_comp_orderIso_mul_deriv φ w hw
    (S.indicator fun y ↦ ENNReal.ofReal (f (fun i ↦ (φ i).symm (y i)))) hh_meas
  rw [hf_rew] at hid
  rw [← hid]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      ENNReal.ofReal_mul (hf_nn _), ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hw_nn i (y i)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

/-- **Proposition 9 (`Total_positivity.tex:290-296`, pushforward random-vector
$\mathrm{MTPP}_2(\alpha)$)**: If $\mathbf{X}$ is a $d$-dimensional random vector with
$\mathrm{MTPP}_2(\alpha)$ joint Lebesgue density $f$, and $\varphi_0, \dots, \varphi_{d-1} :
\mathbb{R} \simeq_o \mathbb{R}$ are coordinatewise monotone bijections with inverse derivatives
$w_i = (\varphi_i^{-1})'$, then $(\varphi_0(X_0), \dots, \varphi_{d-1}(X_{d-1}))$ admits the
Jacobian-adjusted joint Lebesgue density $g(y) = f(\varphi_0^{-1}(y_0), \dots,
\varphi_{d-1}^{-1}(y_{d-1})) \prod_{i=0}^{d-1} w_i(y_i)$ and $g$ is $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_pushforward_orderIso {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {X : Ω → Fin d → ℝ} (hX_meas : AEMeasurable X P)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_mtpp2 : IsMTPP2Dir α f)
    (hX_law : P.map X =
      (Measure.pi fun _ : Fin d ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x))
    (φ : Fin d → ℝ ≃o ℝ) (w : Fin d → ℝ → ℝ)
    (hw : ∀ i y, HasDerivAt (φ i).symm (w i y) y) :
    let g : (Fin d → ℝ) → ℝ := fun y ↦ f (fun i ↦ (φ i).symm (y i)) * ∏ i, w i (y i)
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      P.map (fun ω i ↦ φ i (X ω i)) =
        (Measure.pi fun _ : Fin d ↦ volume).withDensity (fun y ↦ ENNReal.ofReal (g y)) ∧
      IsMTPP2Dir α g := by
  have hw_nn : ∀ i y, 0 ≤ w i y := fun i y ↦
    (hw i y).deriv ▸ (φ i).symm.monotone.deriv_nonneg
  have hw_meas : ∀ i, Measurable (w i) := fun i ↦ by
    have heq : w i = deriv (φ i).symm := funext fun y ↦ (hw i y).deriv.symm
    rw [heq]; exact measurable_deriv _
  have hT_meas : Measurable fun x : Fin d → ℝ ↦ fun i ↦ φ i (x i) :=
    measurable_pi_iff.mpr fun i ↦ (φ i).monotone.measurable.comp (measurable_pi_apply i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hf_meas.comp (measurable_pi_iff.mpr fun i ↦
      (φ i).symm.monotone.measurable.comp (measurable_pi_apply i))).mul
      (Finset.measurable_prod _ fun i _ ↦ (hw_meas i).comp (measurable_pi_apply i))
  · exact fun y ↦ mul_nonneg (hf_nn _) (Finset.prod_nonneg fun i _ ↦ hw_nn i (y i))
  · change P.map ((fun x i ↦ φ i (x i)) ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable hX_meas, hX_law]
    exact map_pi_comp_orderIso_withDensity φ w hw hf_meas hf_nn
  · exact isMTPP2Dir_mul_pi_prod
      (isMTPP2Dir_comp_monotone' hα hf_mtpp2 fun i ↦ (φ i).symm.monotone) hw_nn

/-- **Proposition 9 (`Total_positivity.tex:290-296`, pushforward random-vector
$\mathrm{MTP}_2(\alpha)$)**: If $\mathbf{X}$ is a $d$-dimensional random vector with
$\mathrm{MTP}_2(\alpha)$ joint Lebesgue density $f$, and $\varphi_0, \dots, \varphi_{d-1} :
\mathbb{R} \simeq_o \mathbb{R}$ are coordinatewise monotone bijections with inverse derivatives
$w_i = (\varphi_i^{-1})'$, then $(\varphi_0(X_0), \dots, \varphi_{d-1}(X_{d-1}))$ admits the
Jacobian-adjusted joint Lebesgue density $g(y) = f(\varphi_0^{-1}(y_0), \dots,
\varphi_{d-1}^{-1}(y_{d-1})) \prod_{i=0}^{d-1} w_i(y_i)$ and $g$ is $\mathrm{MTP}_2(\alpha)$. -/
theorem isMTP2Dir_pushforward_orderIso {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {X : Ω → Fin d → ℝ} (hX_meas : AEMeasurable X P)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_mtp2 : IsMTP2Dir α f)
    (hX_law : P.map X =
      (Measure.pi fun _ : Fin d ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x))
    (φ : Fin d → ℝ ≃o ℝ) (w : Fin d → ℝ → ℝ)
    (hw : ∀ i y, HasDerivAt (φ i).symm (w i y) y) :
    let g : (Fin d → ℝ) → ℝ := fun y ↦ f (fun i ↦ (φ i).symm (y i)) * ∏ i, w i (y i)
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      P.map (fun ω i ↦ φ i (X ω i)) =
        (Measure.pi fun _ : Fin d ↦ volume).withDensity (fun y ↦ ENNReal.ofReal (g y)) ∧
      IsMTP2Dir α g := by
  have hw_nn : ∀ i y, 0 ≤ w i y := fun i y ↦
    (hw i y).deriv ▸ (φ i).symm.monotone.deriv_nonneg
  have h1 := isMTPP2Dir_pushforward_orderIso hα hX_meas hf_meas hf_nn
    (isMTP2Dir_implies_isMTPP2Dir hα hf_mtp2) hX_law φ w hw
  exact ⟨h1.1, h1.2.1, h1.2.2.1,
    isMTP2Dir_mul_pi_prod (isMTP2Dir_comp_monotone hα hf_mtp2 fun i ↦ (φ i).symm.monotone) hw_nn⟩

private lemma strictMono_of_hasDerivAt_pos {φ₀ φ₀' : ℝ → ℝ}
    (hφ₀ : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₀' : ∀ x, 0 < φ₀' x) : StrictMono φ₀ :=
  strictMono_of_deriv_pos fun x ↦ (hφ₀ x).deriv.symm ▸ hφ₀' x

private lemma isOpen_range_of_hasDerivAt_pos {φ₀ φ₀' : ℝ → ℝ}
    (hφ₀ : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₀' : ∀ x, 0 < φ₀' x) : IsOpen (Set.range φ₀) := by
  have hcont : Continuous φ₀ := continuous_iff_continuousAt.mpr fun x ↦ (hφ₀ x).continuousAt
  have hsm : StrictMono φ₀ := strictMono_of_hasDerivAt_pos hφ₀ hφ₀'
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, rfl⟩
  refine Filter.mem_of_superset (Ioo_mem_nhds (hsm (sub_one_lt x)) (hsm (lt_add_one x)))
    fun z hz ↦ ?_
  obtain ⟨u, _, rfl⟩ := intermediate_value_Icc (by linarith) hcont.continuousOn ⟨hz.1.le, hz.2.le⟩
  exact ⟨u, rfl⟩

private lemma measurable_invFun_indicator_of_hasDerivAt_pos {φ₀ φ₀' : ℝ → ℝ}
    (hφ₀ : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₀' : ∀ x, 0 < φ₀' x) :
    Measurable ((Set.range φ₀).indicator (Function.invFun φ₀)) := by
  have hsm : StrictMono φ₀ := strictMono_of_hasDerivAt_pos hφ₀ hφ₀'
  have hopen : IsOpen (Set.range φ₀) := isOpen_range_of_hasDerivAt_pos hφ₀ hφ₀'
  refine measurable_of_Iio fun a ↦ ?_
  have hpre : ((Set.range φ₀).indicator (Function.invFun φ₀)) ⁻¹' Set.Iio a =
      (Set.range φ₀ ∩ Set.Iio (φ₀ a)) ∪ if 0 < a then (Set.range φ₀)ᶜ else ∅ := by
    ext y
    by_cases hy : y ∈ Set.range φ₀
    · obtain ⟨x, rfl⟩ := hy
      simp [Set.indicator_of_mem, Function.leftInverse_invFun hsm.injective x, hsm.lt_iff_lt]
    · simp [hy]
  rw [hpre]
  exact (hopen.measurableSet.inter measurableSet_Iio).union <| by
    split_ifs
    · exact hopen.measurableSet.compl
    · exact MeasurableSet.empty

private lemma lintegral_pi_comp_strictMono_mul_inv_deriv {d : ℕ}
    (φ φ' : Fin d → ℝ → ℝ)
    (hφ : ∀ i x, HasDerivAt (φ i) (φ' i x) x) (hφ' : ∀ i x, 0 < φ' i x)
    (h : (Fin d → ℝ) → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y : Fin d → ℝ,
        h y * ∏ i : Fin d,
          (Set.range (φ i)).indicator (fun t ↦ ENNReal.ofReal (φ' i (Function.invFun (φ i) t))⁻¹)
            (y i) ∂(Measure.pi fun _ : Fin d ↦ volume) =
      ∫⁻ x : Fin d → ℝ, h (fun i ↦ φ i (x i)) ∂(Measure.pi fun _ : Fin d ↦ volume) := by
  induction d with
  | zero =>
    have h1 : (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) = Measure.dirac ![] := by
      convert Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure ℝ))
    simp only [h1, lintegral_dirac, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    congr 2; ext i; exact Fin.elim0 i
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (d + 1) ↦ volume)
        (volume.prod (Measure.pi fun _ : Fin d ↦ volume)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ volume) 0
    have hsm : ∀ i, StrictMono (φ i) := fun i ↦ strictMono_of_hasDerivAt_pos (hφ i) (hφ' i)
    have hopen : ∀ i, IsOpen (Set.range (φ i)) := fun i ↦
      isOpen_range_of_hasDerivAt_pos (hφ i) (hφ' i)
    have hφ'_meas : ∀ i, Measurable (φ' i) := fun i ↦ by
      have heq : φ' i = deriv (φ i) := funext fun x ↦ (hφ i x).deriv.symm
      rw [heq]; exact measurable_deriv _
    let jac : Fin (d + 1) → ℝ → ℝ≥0∞ := fun i ↦
      (Set.range (φ i)).indicator fun t ↦ ENNReal.ofReal (φ' i (Function.invFun (φ i) t))⁻¹
    have hjac_meas : ∀ i, Measurable (jac i) := fun i ↦ by
      have heq : jac i = (Set.range (φ i)).indicator fun t ↦
          ENNReal.ofReal (φ' i ((Set.range (φ i)).indicator (Function.invFun (φ i)) t))⁻¹ := by
        ext t; by_cases ht : t ∈ Set.range (φ i) <;> simp [jac, ht]
      rw [heq]
      exact (((hφ'_meas i).comp (measurable_invFun_indicator_of_hasDerivAt_pos (hφ i)
        (hφ' i))).inv.ennreal_ofReal).indicator (hopen i).measurableSet
    have hsymm_eq : ∀ y₀ y', e.symm (y₀, y') = Fin.cons y₀ y' := fun y₀ y' ↦ by
      ext k; refine Fin.cases ?_ ?_ k <;> simp [e]
    have hcons_meas :
        Measurable fun p : ℝ × (Fin d → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) := by
      have : (fun p : ℝ × (Fin d → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) = ⇑e.symm :=
        funext fun ⟨y₀, y'⟩ ↦ (hsymm_eq y₀ y').symm
      rw [this]; exact e.symm.measurable
    have hlhs_prod :
        ∫⁻ y : Fin (d + 1) → ℝ, h y * ∏ i : Fin (d + 1), jac i (y i)
            ∂(Measure.pi fun _ : Fin (d + 1) ↦ volume) =
          ∫⁻ y₀ : ℝ, jac 0 y₀ *
            (∫⁻ y' : Fin d → ℝ, h (Fin.cons y₀ y') * ∏ j : Fin d, jac j.succ (y' j)
              ∂(Measure.pi fun _ : Fin d ↦ volume)) ∂volume := by
      have hmeas_lhs : Measurable fun y : Fin (d + 1) → ℝ ↦
          h y * ∏ i : Fin (d + 1), jac i (y i) :=
        hh.mul (Finset.measurable_prod _ fun i _ ↦ (hjac_meas i).comp (measurable_pi_apply i))
      have hint_meas : Measurable fun p : ℝ × (Fin d → ℝ) ↦
          h (Fin.cons p.1 p.2) * (jac 0 p.1 * ∏ j : Fin d, jac j.succ (p.2 j)) :=
        (hh.comp hcons_meas).mul (((hjac_meas 0).comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ ↦
            (hjac_meas j.succ).comp ((measurable_pi_apply j).comp measurable_snd)))
      rw [← hmp.symm.lintegral_comp' hmeas_lhs.aemeasurable]
      have hrew : (fun p : ℝ × (Fin d → ℝ) ↦
          h (e.symm p) * ∏ i : Fin (d + 1), jac i (e.symm p i)) =
          fun p : ℝ × (Fin d → ℝ) ↦
            h (Fin.cons p.1 p.2) * (jac 0 p.1 * ∏ j : Fin d, jac j.succ (p.2 j)) := by
        ext ⟨y₀, y'⟩; rw [hsymm_eq, Fin.prod_univ_succ]; rfl
      rw [hrew, lintegral_prod _ hint_meas.aemeasurable]
      refine lintegral_congr fun y₀ ↦ ?_
      have hinner_meas : Measurable fun y' : Fin d → ℝ ↦
          h (Fin.cons y₀ y') * ∏ j : Fin d, jac j.succ (y' j) :=
        (hh.comp (hcons_meas.comp (measurable_const.prodMk measurable_id))).mul
          (Finset.measurable_prod _ fun j _ ↦ (hjac_meas j.succ).comp (measurable_pi_apply j))
      rw [← lintegral_const_mul _ hinner_meas]; exact lintegral_congr fun _ ↦ by ring
    have hrhs_prod :
        ∫⁻ x : Fin (d + 1) → ℝ, h (fun i ↦ φ i (x i))
            ∂(Measure.pi fun _ : Fin (d + 1) ↦ volume) =
          ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin d → ℝ, h (Fin.cons (φ 0 x₀) (fun j ↦ φ j.succ (x' j)))
              ∂(Measure.pi fun _ : Fin d ↦ volume) ∂volume := by
      have hφ_meas : Measurable fun x : Fin (d + 1) → ℝ ↦ fun i ↦ φ i (x i) :=
        measurable_pi_iff.mpr fun i ↦ (hsm i).monotone.measurable.comp (measurable_pi_apply i)
      have hrew : (fun p : ℝ × (Fin d → ℝ) ↦ h (fun i ↦ φ i (e.symm p i))) =
          fun p : ℝ × (Fin d → ℝ) ↦ h (Fin.cons (φ 0 p.1) (fun j ↦ φ j.succ (p.2 j))) := by
        ext ⟨x₀, x'⟩; rw [hsymm_eq]; congr 1; ext k; refine Fin.cases ?_ ?_ k <;> simp
      have hint_meas : Measurable fun p : ℝ × (Fin d → ℝ) ↦
          h (Fin.cons (φ 0 p.1) (fun j ↦ φ j.succ (p.2 j))) :=
        hrew ▸ hh.comp (hφ_meas.comp e.symm.measurable)
      have hmeas_rhs : Measurable fun x : Fin (d + 1) → ℝ ↦ h (fun i ↦ φ i (x i)) :=
        hh.comp hφ_meas
      rw [← hmp.symm.lintegral_comp' hmeas_rhs.aemeasurable, hrew,
        lintegral_prod _ hint_meas.aemeasurable]
    change ∫⁻ y : Fin (d + 1) → ℝ, h y * ∏ i : Fin (d + 1), jac i (y i)
      ∂(Measure.pi fun _ : Fin (d + 1) ↦ volume) = _
    rw [hlhs_prod, hrhs_prod]
    have h_inner_ih : ∀ y₀ : ℝ,
        (∫⁻ y' : Fin d → ℝ, h (Fin.cons y₀ y') * ∏ j : Fin d, jac j.succ (y' j)
          ∂(Measure.pi fun _ : Fin d ↦ volume)) =
        ∫⁻ x' : Fin d → ℝ, h (Fin.cons y₀ (fun j ↦ φ j.succ (x' j)))
          ∂(Measure.pi fun _ : Fin d ↦ volume) := fun y₀ ↦
      ih (fun j ↦ φ j.succ) (fun j ↦ φ' j.succ) (fun j ↦ hφ j.succ)
        (fun j ↦ hφ' j.succ) (fun y' ↦ h (Fin.cons y₀ y'))
        (hh.comp (hcons_meas.comp (measurable_const.prodMk measurable_id)))
    simp_rw [h_inner_ih]
    let H : ℝ → ℝ≥0∞ := fun y₀ ↦
      ∫⁻ x' : Fin d → ℝ, h (Fin.cons y₀ (fun j ↦ φ j.succ (x' j)))
        ∂(Measure.pi fun _ : Fin d ↦ volume)
    change ∫⁻ y₀ : ℝ, jac 0 y₀ * H y₀ ∂volume = ∫⁻ x₀ : ℝ, H (φ 0 x₀) ∂volume
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.univ) MeasurableSet.univ
      (fun x _ ↦ (hφ 0 x).hasDerivWithinAt) (hsm 0).injective.injOn
      (fun y₀ ↦ ENNReal.ofReal (φ' 0 (Function.invFun (φ 0) y₀))⁻¹ * H y₀)
    rw [Set.image_univ, setLIntegral_univ] at hcov
    have h_ind : ∫⁻ y₀ : ℝ, jac 0 y₀ * H y₀ ∂volume =
        ∫⁻ y₀ in Set.range (φ 0),
          ENNReal.ofReal (φ' 0 (Function.invFun (φ 0) y₀))⁻¹ * H y₀ ∂volume := by
      rw [← lintegral_indicator (hopen 0).measurableSet]
      refine lintegral_congr fun y₀ ↦ ?_
      by_cases hy₀ : y₀ ∈ Set.range (φ 0) <;> simp [jac, hy₀]
    rw [h_ind, hcov]
    refine lintegral_congr fun x₀ ↦ ?_
    rw [abs_of_pos (hφ' 0 x₀), Function.leftInverse_invFun (hsm 0).injective x₀, ← mul_assoc,
      ← ENNReal.ofReal_mul (hφ' 0 x₀).le, mul_inv_cancel₀ (hφ' 0 x₀).ne', ENNReal.ofReal_one,
      one_mul]

/-- **Proposition 9 (`Total_positivity.tex:290-296`, general strictly increasing differentiable
pushforward Jacobian density)**: For coordinatewise strictly increasing differentiable maps
$\varphi_i : \mathbb{R} \to \mathbb{R}$ with strictly positive derivatives $\varphi_i' > 0$
(not necessarily surjective—covering e.g. $\exp$, $\arctan$, and affine maps), pushing forward a
measure with nonnegative measurable Lebesgue density $f$ yields the Lebesgue density
$\mathbf{1}_{\prod_i \mathrm{range}(\varphi_i)}(y)\,
f(\varphi_0^{-1}(y_0), \dots, \varphi_{d-1}^{-1}(y_{d-1}))
\prod_{i=0}^{d-1} (\varphi_i'(\varphi_i^{-1}(y_i)))^{-1}$. -/
theorem map_pi_comp_strictMono_withDensity {d : ℕ}
    (φ φ' : Fin d → ℝ → ℝ)
    (hφ : ∀ i x, HasDerivAt (φ i) (φ' i x) x) (hφ' : ∀ i x, 0 < φ' i x)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    ((Measure.pi fun _ : Fin d ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x)).map
        (fun x i ↦ φ i (x i)) =
      (Measure.pi fun _ : Fin d ↦ volume).withDensity fun y ↦
        ENNReal.ofReal ((Set.pi Set.univ fun i ↦ Set.range (φ i)).indicator
          (fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i)) *
            ∏ i, (φ' i (Function.invFun (φ i) (y i)))⁻¹) y) := by
  have hsm : ∀ i, StrictMono (φ i) := fun i ↦ strictMono_of_hasDerivAt_pos (hφ i) (hφ' i)
  have hT_meas : Measurable fun x : Fin d → ℝ ↦ fun i ↦ φ i (x i) :=
    measurable_pi_iff.mpr fun i ↦ (hsm i).monotone.measurable.comp (measurable_pi_apply i)
  ext S hS
  rw [Measure.map_apply hT_meas hS, withDensity_apply _ (hT_meas hS), withDensity_apply _ hS,
    ← lintegral_indicator (hT_meas hS), ← lintegral_indicator hS]
  let ψ : Fin d → ℝ → ℝ := fun i ↦ (Set.range (φ i)).indicator (Function.invFun (φ i))
  have hψ_meas : Measurable fun y : Fin d → ℝ ↦ fun i ↦ ψ i (y i) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_invFun_indicator_of_hasDerivAt_pos (hφ i) (hφ' i)).comp (measurable_pi_apply i)
  have hh_meas : Measurable (S.indicator fun y : Fin d → ℝ ↦
      ENNReal.ofReal (f (fun i ↦ ψ i (y i)))) :=
    (hf_meas.comp hψ_meas).ennreal_ofReal.indicator hS
  have hid := lintegral_pi_comp_strictMono_mul_inv_deriv φ φ' hφ hφ'
    (S.indicator fun y ↦ ENNReal.ofReal (f (fun i ↦ ψ i (y i)))) hh_meas
  have hf_rew :
      ∫⁻ x : Fin d → ℝ, (S.indicator fun y ↦ ENNReal.ofReal (f (fun i ↦ ψ i (y i))))
          (fun i ↦ φ i (x i)) ∂(Measure.pi fun _ : Fin d ↦ volume) =
        ∫⁻ x : Fin d → ℝ, ((fun x i ↦ φ i (x i)) ⁻¹' S).indicator
          (fun x ↦ ENNReal.ofReal (f x)) x ∂(Measure.pi fun _ : Fin d ↦ volume) := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (fun i ↦ φ i (x i)) ∈ S
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (show x ∈ (fun x i ↦ φ i (x i)) ⁻¹' S from hx)]
      congr 2; ext i; dsimp only [ψ]
      rw [Set.indicator_of_mem (Set.mem_range_self (x i)),
        Function.leftInverse_invFun (hsm i).injective]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show x ∉ (fun x i ↦ φ i (x i)) ⁻¹' S from hx)]
  rw [hf_rew] at hid; rw [← hid]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    by_cases hr : y ∈ Set.pi Set.univ fun i ↦ Set.range (φ i)
    · rw [Set.indicator_of_mem hr, ENNReal.ofReal_mul (hf_nn _),
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ inv_nonneg.mpr (hφ' i _).le]
      congr 1
      · congr 2; ext i; dsimp only [ψ]
        exact Set.indicator_of_mem (show y i ∈ Set.range (φ i) from hr i trivial) _
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact Set.indicator_of_mem (show y i ∈ Set.range (φ i) from hr i trivial) _
    · rw [Set.indicator_of_notMem hr, ENNReal.ofReal_zero]
      simp only [Set.mem_univ_pi, not_forall] at hr
      obtain ⟨i₀, hi₀⟩ := hr
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _), mul_zero]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

private lemma strictMono_inv_conj_le {φ₀ φ₀' : ℝ → ℝ}
    (hφ₀ : ∀ x, HasDerivAt φ₀ (φ₀' x) x) (hφ₀' : ∀ x, 0 < φ₀' x)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {a b : ℝ}
    (ha : s * a ∈ Set.range φ₀) (hb : s * b ∈ Set.range φ₀) (hab : a ≤ b) :
    s * Function.invFun φ₀ (s * a) ≤ s * Function.invFun φ₀ (s * b) := by
  have hsm := strictMono_of_hasDerivAt_pos hφ₀ hφ₀'
  have hle : ∀ {u v : ℝ}, u ∈ Set.range φ₀ → v ∈ Set.range φ₀ → u ≤ v →
      Function.invFun φ₀ u ≤ Function.invFun φ₀ v := by
    rintro u v ⟨xu, rfl⟩ ⟨xv, rfl⟩ huv
    rw [Function.leftInverse_invFun hsm.injective, Function.leftInverse_invFun hsm.injective]
    exact hsm.le_iff_le.mp huv
  rcases hs with rfl | rfl
  · simp only [one_mul]; exact hle (by simpa using ha) (by simpa using hb) hab
  · simp only [neg_one_mul, neg_le_neg_iff]
    exact hle (by simpa using hb) (by simpa using ha) (neg_le_neg hab)

private lemma pushforward_strictMono_density_split {d : ℕ}
    (φ φ' : Fin d → ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    (Set.pi Set.univ fun i ↦ Set.range (φ i)).indicator
        (fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i)) *
          ∏ i, (φ' i (Function.invFun (φ i) (y i)))⁻¹) =
      fun y ↦
        (Set.pi Set.univ fun i ↦ Set.range (φ i)).indicator
          (fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i))) y *
        ∏ i, (Set.range (φ i)).indicator
          (fun t ↦ (φ' i (Function.invFun (φ i) t))⁻¹) (y i) := by
  ext y
  by_cases hr : y ∈ Set.pi Set.univ fun i ↦ Set.range (φ i)
  · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦
      (Set.indicator_of_mem (show y i ∈ Set.range (φ i) from hr i trivial)
        (fun t ↦ (φ' i (Function.invFun (φ i) t))⁻¹)).symm
  · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, zero_mul]

/-- **Proposition 9 (`Total_positivity.tex:290-296`, general strictly increasing differentiable
pushforward $\mathrm{MTPP}_2(\alpha)$)**: If $\mathbf{X}$ has $\mathrm{MTPP}_2(\alpha)$ joint
Lebesgue density $f$ and $\varphi_0, \dots, \varphi_{d-1} : \mathbb{R} \to \mathbb{R}$ are
strictly increasing differentiable maps with $\varphi_i' > 0$ everywhere (including non-surjective
maps such as $\exp$ or $\arctan$), then $(\varphi_0(X_0), \dots, \varphi_{d-1}(X_{d-1}))$ admits
the Jacobian-adjusted joint Lebesgue density supported on $\prod_i \mathrm{range}(\varphi_i)$ and
that density is $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_pushforward_strictMono {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {X : Ω → Fin d → ℝ} (hX_meas : AEMeasurable X P)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_mtpp2 : IsMTPP2Dir α f)
    (hX_law : P.map X =
      (Measure.pi fun _ : Fin d ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x))
    (φ φ' : Fin d → ℝ → ℝ)
    (hφ : ∀ i x, HasDerivAt (φ i) (φ' i x) x) (hφ' : ∀ i x, 0 < φ' i x) :
    let g : (Fin d → ℝ) → ℝ := (Set.pi Set.univ fun i ↦ Set.range (φ i)).indicator
      fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i)) *
        ∏ i, (φ' i (Function.invFun (φ i) (y i)))⁻¹
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      P.map (fun ω i ↦ φ i (X ω i)) =
        (Measure.pi fun _ : Fin d ↦ volume).withDensity (fun y ↦ ENNReal.ofReal (g y)) ∧
      IsMTPP2Dir α g := by
  have hsm : ∀ i, StrictMono (φ i) := fun i ↦ strictMono_of_hasDerivAt_pos (hφ i) (hφ' i)
  have hopen : ∀ i, IsOpen (Set.range (φ i)) := fun i ↦
    isOpen_range_of_hasDerivAt_pos (hφ i) (hφ' i)
  have hφ'_meas : ∀ i, Measurable (φ' i) := fun i ↦ by
    have heq : φ' i = deriv (φ i) := funext fun x ↦ (hφ i x).deriv.symm
    rw [heq]; exact measurable_deriv _
  have hT_meas : Measurable fun x : Fin d → ℝ ↦ fun i ↦ φ i (x i) :=
    measurable_pi_iff.mpr fun i ↦ (hsm i).monotone.measurable.comp (measurable_pi_apply i)
  let R : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.range (φ i)
  have hR_meas : MeasurableSet R := MeasurableSet.univ_pi fun i ↦ (hopen i).measurableSet
  let ψ : Fin d → ℝ → ℝ := fun i ↦ (Set.range (φ i)).indicator (Function.invFun (φ i))
  have hψ_meas : Measurable fun y : Fin d → ℝ ↦ fun i ↦ ψ i (y i) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_invFun_indicator_of_hasDerivAt_pos (hφ i) (hφ' i)).comp (measurable_pi_apply i)
  have hbase_nn : ∀ y, 0 ≤ R.indicator (fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i))) y :=
    fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) y
  have hw_nn : ∀ (i : Fin d) (t : ℝ),
      0 ≤ (Set.range (φ i)).indicator (fun t ↦ (φ' i (Function.invFun (φ i) t))⁻¹) t :=
    fun i t ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (hφ' i _).le) t
  have hbase_mtpp2 : IsMTPP2Dir α
      (R.indicator fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i))) := by
    rw [isMTPP2Dir_iff]
    intro x i j hij u u' v v' hu hv
    by_cases h1 : Function.update (Function.update x i (α i * u')) j (α j * v) ∈ R
    · by_cases h2 : Function.update (Function.update x i (α i * u)) j (α j * v') ∈ R
      · have hu_mem : α i * u ∈ Set.range (φ i) := by simpa [R, hij] using h2 i trivial
        have hu'_mem : α i * u' ∈ Set.range (φ i) := by simpa [R, hij] using h1 i trivial
        have hv_mem : α j * v ∈ Set.range (φ j) := by simpa [R] using h1 j trivial
        have hv'_mem : α j * v' ∈ Set.range (φ j) := by simpa [R] using h2 j trivial
        have h3 : Function.update (Function.update x i (α i * u)) j (α j * v) ∈ R := fun k _ ↦ by
          by_cases hkj : k = j
          · subst hkj; simpa using hv_mem
          · by_cases hki : k = i
            · subst hki; simpa [hkj] using hu_mem
            · simpa [hkj, hki] using h1 k trivial
        have h4 : Function.update (Function.update x i (α i * u')) j (α j * v') ∈ R := fun k _ ↦ by
          by_cases hkj : k = j
          · subst hkj; simpa using hv'_mem
          · by_cases hki : k = i
            · subst hki; simpa [hkj] using hu'_mem
            · simpa [hkj, hki] using h2 k trivial
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem h3, Set.indicator_of_mem h4]
        let x0 : Fin d → ℝ := fun k ↦ Function.invFun (φ k) (x k)
        have hrew (a b : ℝ) :
            (fun k ↦ Function.invFun (φ k)
              (Function.update (Function.update x i (α i * a)) j (α j * b) k)) =
            Function.update
              (Function.update x0 i (α i * (α i * Function.invFun (φ i) (α i * a))))
              j (α j * (α j * Function.invFun (φ j) (α j * b))) := by
          ext k; simp only [Function.update_apply, x0]
          split_ifs with hkj hki
          · subst hkj; simp [← mul_assoc, hα.mul_self]
          · subst hki; simp [← mul_assoc, hα.mul_self]
          · rfl
        rw [hrew u' v, hrew u v', hrew u v, hrew u' v']
        exact (isMTPP2Dir_iff.mp hf_mtpp2) x0 i j hij
          (strictMono_inv_conj_le (hφ i) (hφ' i) (hα.eq_one_or_neg_one i) hu_mem hu'_mem hu)
          (strictMono_inv_conj_le (hφ j) (hφ' j) (hα.eq_one_or_neg_one j) hv_mem hv'_mem hv)
      · rw [Set.indicator_of_notMem h2, mul_zero]; exact mul_nonneg (hbase_nn _) (hbase_nn _)
    · rw [Set.indicator_of_notMem h1, zero_mul]; exact mul_nonneg (hbase_nn _) (hbase_nn _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmeas_eq : R.indicator (fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i)) *
        ∏ i, (φ' i (Function.invFun (φ i) (y i)))⁻¹) =
        R.indicator fun y ↦ f (fun i ↦ ψ i (y i)) * ∏ i, (φ' i (ψ i (y i)))⁻¹ := by
      ext y; by_cases hy : y ∈ R
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        congr 1
        · congr 1; ext i; dsimp only [ψ]
          exact (Set.indicator_of_mem (show y i ∈ Set.range (φ i) from hy i trivial) _).symm
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          dsimp only [ψ]
          rw [Set.indicator_of_mem (show y i ∈ Set.range (φ i) from hy i trivial)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    rw [hmeas_eq]
    exact ((hf_meas.comp hψ_meas).mul (Finset.measurable_prod _ fun i _ ↦
      ((hφ'_meas i).comp ((measurable_invFun_indicator_of_hasDerivAt_pos (hφ i) (hφ' i)).comp
        (measurable_pi_apply i))).inv)).indicator hR_meas
  · exact fun y ↦ Set.indicator_nonneg (fun _ _ ↦
      mul_nonneg (hf_nn _) (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hφ' i _).le)) y
  · change P.map ((fun x i ↦ φ i (x i)) ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable hX_meas, hX_law]
    exact map_pi_comp_strictMono_withDensity φ φ' hφ hφ' hf_meas hf_nn
  · rw [pushforward_strictMono_density_split]
    exact isMTPP2Dir_mul_pi_prod hbase_mtpp2 hw_nn

/-- **Proposition 9 (`Total_positivity.tex:290-296`, general strictly increasing differentiable
pushforward $\mathrm{MTP}_2(\alpha)$)**: If $\mathbf{X}$ has $\mathrm{MTP}_2(\alpha)$ joint
Lebesgue density $f$ and $\varphi_0, \dots, \varphi_{d-1} : \mathbb{R} \to \mathbb{R}$ are
strictly increasing differentiable maps with $\varphi_i' > 0$ everywhere, then
$(\varphi_0(X_0), \dots, \varphi_{d-1}(X_{d-1}))$ admits the Jacobian-adjusted joint Lebesgue
density supported on $\prod_i \mathrm{range}(\varphi_i)$ and that density is
$\mathrm{MTP}_2(\alpha)$. -/
theorem isMTP2Dir_pushforward_strictMono {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {X : Ω → Fin d → ℝ} (hX_meas : AEMeasurable X P)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_mtp2 : IsMTP2Dir α f)
    (hX_law : P.map X =
      (Measure.pi fun _ : Fin d ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x))
    (φ φ' : Fin d → ℝ → ℝ)
    (hφ : ∀ i x, HasDerivAt (φ i) (φ' i x) x) (hφ' : ∀ i x, 0 < φ' i x) :
    let g : (Fin d → ℝ) → ℝ := (Set.pi Set.univ fun i ↦ Set.range (φ i)).indicator
      fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i)) *
        ∏ i, (φ' i (Function.invFun (φ i) (y i)))⁻¹
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      P.map (fun ω i ↦ φ i (X ω i)) =
        (Measure.pi fun _ : Fin d ↦ volume).withDensity (fun y ↦ ENNReal.ofReal (g y)) ∧
      IsMTP2Dir α g := by
  have h1 := isMTPP2Dir_pushforward_strictMono hα hX_meas hf_meas hf_nn
    (isMTP2Dir_implies_isMTPP2Dir hα hf_mtp2) hX_law φ φ' hφ hφ'
  let R : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.range (φ i)
  have hbase_nn : ∀ y, 0 ≤ R.indicator (fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i))) y :=
    fun y ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) y
  have hw_nn : ∀ (i : Fin d) (t : ℝ),
      0 ≤ (Set.range (φ i)).indicator (fun t ↦ (φ' i (Function.invFun (φ i) t))⁻¹) t :=
    fun i t ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (hφ' i _).le) t
  have hbase_mtp2 : IsMTP2Dir α
      (R.indicator fun y ↦ f (fun i ↦ Function.invFun (φ i) (y i))) := by
    rw [isMTP2Dir_iff]
    intro x y
    by_cases hx : dirMul α x ∈ R
    · by_cases hy : dirMul α y ∈ R
      · have hsup : dirMul α (x ⊔ y) ∈ R := fun k _ ↦ by
          simp only [dirMul_apply, Pi.sup_apply]
          rcases le_total (x k) (y k) with hxy | hyx
          · rw [sup_of_le_right hxy]; exact hy k trivial
          · rw [sup_of_le_left hyx]; exact hx k trivial
        have hinf : dirMul α (x ⊓ y) ∈ R := fun k _ ↦ by
          simp only [dirMul_apply, Pi.inf_apply]
          rcases le_total (x k) (y k) with hxy | hyx
          · rw [inf_of_le_left hxy]; exact hx k trivial
          · rw [inf_of_le_right hyx]; exact hy k trivial
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
          Set.indicator_of_mem hsup, Set.indicator_of_mem hinf]
        let x' : Fin d → ℝ := fun k ↦ α k * Function.invFun (φ k) (α k * x k)
        let y' : Fin d → ℝ := fun k ↦ α k * Function.invFun (φ k) (α k * y k)
        have hfx : (fun k ↦ Function.invFun (φ k) (dirMul α x k)) = dirMul α x' := by
          ext k; simp [x', dirMul_apply, ← mul_assoc, hα.mul_self]
        have hfy : (fun k ↦ Function.invFun (φ k) (dirMul α y k)) = dirMul α y' := by
          ext k; simp [y', dirMul_apply, ← mul_assoc, hα.mul_self]
        have hfsup :
            (fun k ↦ Function.invFun (φ k) (dirMul α (x ⊔ y) k)) = dirMul α (x' ⊔ y') := by
          ext k; simp only [dirMul_apply, Pi.sup_apply]
          rcases le_total (x k) (y k) with hxy | hyx
          · rw [sup_of_le_right hxy, sup_of_le_right (strictMono_inv_conj_le (hφ k) (hφ' k)
              (hα.eq_one_or_neg_one k) (hx k trivial) (hy k trivial) hxy)]
            simp [← mul_assoc, hα.mul_self]
          · rw [sup_of_le_left hyx, sup_of_le_left (strictMono_inv_conj_le (hφ k) (hφ' k)
              (hα.eq_one_or_neg_one k) (hy k trivial) (hx k trivial) hyx)]
            simp [← mul_assoc, hα.mul_self]
        have hfinf :
            (fun k ↦ Function.invFun (φ k) (dirMul α (x ⊓ y) k)) = dirMul α (x' ⊓ y') := by
          ext k; simp only [dirMul_apply, Pi.inf_apply]
          rcases le_total (x k) (y k) with hxy | hyx
          · rw [inf_of_le_left hxy, inf_of_le_left (strictMono_inv_conj_le (hφ k) (hφ' k)
              (hα.eq_one_or_neg_one k) (hx k trivial) (hy k trivial) hxy)]
            simp [← mul_assoc, hα.mul_self]
          · rw [inf_of_le_right hyx, inf_of_le_right (strictMono_inv_conj_le (hφ k) (hφ' k)
              (hα.eq_one_or_neg_one k) (hy k trivial) (hx k trivial) hyx)]
            simp [← mul_assoc, hα.mul_self]
        rw [hfx, hfy, hfsup, hfinf]
        exact (isMTP2Dir_iff.mp hf_mtp2) x' y'
      · rw [Set.indicator_of_notMem hy, mul_zero]; exact mul_nonneg (hbase_nn _) (hbase_nn _)
    · rw [Set.indicator_of_notMem hx, zero_mul]; exact mul_nonneg (hbase_nn _) (hbase_nn _)
  refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
  rw [pushforward_strictMono_density_split]
  exact isMTP2Dir_mul_pi_prod hbase_mtp2 hw_nn

private theorem witness_prop9_pushforward :
    let f : (Fin 2 → ℝ) → ℝ := fun z ↦
      if 0 ≤ z 0 ∧ z 0 ≤ z 1 then 2 * Real.exp (-z 0 - z 1) else 0
    let P : Measure (Fin 2 → ℝ) :=
      (Measure.pi fun _ : Fin 2 ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x)
    ∃ g : (Fin 2 → ℝ) → ℝ,
      Measurable g ∧ (∀ y, 0 ≤ g y) ∧
        P.map (fun x i ↦ Real.exp (x i)) =
          (Measure.pi fun _ : Fin 2 ↦ volume).withDensity (fun y ↦ ENNReal.ofReal (g y)) ∧
        IsMTP2Dir (fun _ : Fin 2 ↦ (1 : ℝ)) g ∧
        IsMTPP2Dir (fun _ : Fin 2 ↦ (1 : ℝ)) g := by
  let f : (Fin 2 → ℝ) → ℝ := fun z ↦
    if 0 ≤ z 0 ∧ z 0 ≤ z 1 then 2 * Real.exp (-z 0 - z 1) else 0
  let P : Measure (Fin 2 → ℝ) :=
    (Measure.pi fun _ : Fin 2 ↦ volume).withDensity fun x ↦ ENNReal.ofReal (f x)
  have hf_meas : Measurable f :=
    (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_pi_apply 0).neg.sub (measurable_pi_apply 1)))).ite
      ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1)))
      measurable_const
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by
    dsimp [f]; split_ifs
    · exact mul_nonneg (by norm_num) (Real.exp_pos _).le
    · exact le_rfl
  have hf_mtp2 : IsMTP2Dir (fun _ : Fin 2 ↦ (1 : ℝ)) f := by
    rw [isMTP2Dir_iff]; intro x y; simp only [dirMul_one, f]
    by_cases hx : 0 ≤ x 0 ∧ x 0 ≤ x 1
    · by_cases hy : 0 ≤ y 0 ∧ y 0 ≤ y 1
      · have hsup : 0 ≤ (x ⊔ y) 0 ∧ (x ⊔ y) 0 ≤ (x ⊔ y) 1 :=
          ⟨le_max_of_le_left hx.1, max_le_max hx.2 hy.2⟩
        have hinf : 0 ≤ (x ⊓ y) 0 ∧ (x ⊓ y) 0 ≤ (x ⊓ y) 1 :=
          ⟨le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩
        simp only [hx, hy, hsup, hinf, and_self, ↓reduceIte]
        have heq0 : (x ⊔ y) 0 + (x ⊓ y) 0 = x 0 + y 0 := max_add_min (x 0) (y 0)
        have heq1 : (x ⊔ y) 1 + (x ⊓ y) 1 = x 1 + y 1 := max_add_min (x 1) (y 1)
        refine le_of_eq ?_
        calc (2 * Real.exp (-x 0 - x 1)) * (2 * Real.exp (-y 0 - y 1))
            = 4 * (Real.exp (-x 0 - x 1) * Real.exp (-y 0 - y 1)) := by ring
          _ = 4 * Real.exp ((-x 0 - x 1) + (-y 0 - y 1)) := by rw [← Real.exp_add]
          _ = 4 * Real.exp ((-(x ⊔ y) 0 - (x ⊔ y) 1) + (-(x ⊓ y) 0 - (x ⊓ y) 1)) := by
              congr 2; linarith
          _ = 4 * (Real.exp (-(x ⊔ y) 0 - (x ⊔ y) 1) * Real.exp (-(x ⊓ y) 0 - (x ⊓ y) 1)) := by
              rw [Real.exp_add]
          _ = _ := by ring
      · simp only [hy, ↓reduceIte, mul_zero]; exact mul_nonneg (hf_nn _) (hf_nn _)
    · simp only [hx, ↓reduceIte, zero_mul]; exact mul_nonneg (hf_nn _) (hf_nn _)
  have hpush := isMTP2Dir_pushforward_strictMono (P := P) (X := id) isSignDirection_one
    aemeasurable_id hf_meas hf_nn hf_mtp2 (by simp [P])
    (fun _ ↦ Real.exp) (fun _ ↦ Real.exp) (fun _ ↦ Real.hasDerivAt_exp) (fun _ ↦ Real.exp_pos)
  exact ⟨_, hpush.1, hpush.2.1, hpush.2.2.1, hpush.2.2.2,
    isMTP2Dir_implies_isMTPP2Dir isSignDirection_one hpush.2.2.2⟩

/-- **Proposition 10 (`Total_positivity.tex:298-299`)**: Let $X_0, \dots, X_{d-1}, Y$ be
conditionally independent given $Y$ with conditional/joint densities $f_i(x_i, y)$ and mixing
measure $\nu$ (e.g., $g(y)\,dy$). If each pair $(X_i, Y)$ is $\mathrm{MTPP}_2(\alpha_i, 1)$
with $|\alpha_i| = 1$, then the marginal density $x \mapsto \int \prod_{i=0}^{d-1} f_i(x_i, y)
\, d\nu(y)$ is both $\mathrm{MTP}_2(\alpha)$ and $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTP2Dir_kernelMixture {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : Fin d → ℝ → ℝ → ℝ}
    (hf_nonneg : ∀ i u y, 0 ≤ f i u y)
    (hf_meas : ∀ i, Measurable (Function.uncurry (f i)))
    (hf_pair : ∀ i, IsMTPP2Dir ![α i, 1] (fun p : Fin 2 → ℝ ↦ f i (p 0) (p 1)))
    (ν : Measure ℝ) [SigmaFinite ν]
    (hf_int : ∀ x : Fin d → ℝ, Integrable (fun y ↦ ∏ i, f i (x i) y) ν) :
    IsMTP2Dir α (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν) ∧
      IsMTPP2Dir α (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν) := by
  let q : Fin d → ℝ → ℝ → ℝ := fun i u y ↦ f i (α i * u) y
  have hq_nonneg : ∀ i u y, 0 ≤ q i u y := fun i u y ↦ hf_nonneg i (α i * u) y
  have hq_meas : ∀ i, Measurable (Function.uncurry (q i)) := fun i ↦
    (hf_meas i).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hq_tp2 : ∀ i, IsTotallyPositiveTwo (q i) := by
    intro i x x' hx y y' hy
    have hαi : IsSignDirection (![α i, 1] : Fin 2 → ℝ) := by
      refine isSignDirection_iff.mpr fun k ↦ ?_; fin_cases k
      · exact isSignDirection_iff.mp hα i
      · exact abs_one
    have hpw := (isMTPP2Dir_iff_isPairwiseTP2_dirMul hαi _).mp (hf_pair i)
      0 1 (by decide) ![x, y] hx hy
    simpa [q, dirMul_apply, Function.update_apply, mul_comm] using hpw
  have hq_int : ∀ x : Fin d → ℝ, Integrable (fun y ↦ ∏ i, q i (x i) y) ν :=
    fun x ↦ hf_int (dirMul α x)
  have hmtp2 : IsMTP2Dir α (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν) :=
    (isMTP2Dir_iff_isMultivariateTP2_dirMul α
      (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν)).mpr
      (IsMultivariateTP2.kernelMixture hq_nonneg hq_meas hq_tp2 ν hq_int)
  exact ⟨hmtp2, isMTP2Dir_implies_isMTPP2Dir hα hmtp2⟩

/-- **Proposition 10 (`Total_positivity.tex:298-299`, $\mathrm{MTPP}_2(\alpha)$ conclusion)**:
Under conditional independence given $Y$, pairwise directional positivity
$\mathrm{MTPP}_2(\alpha_i, 1)$ for all $i$ implies $\mathrm{MTPP}_2(\alpha)$. -/
theorem isMTPP2Dir_kernelMixture {d : ℕ} {α : Fin d → ℝ} (hα : IsSignDirection α)
    {f : Fin d → ℝ → ℝ → ℝ}
    (hf_nonneg : ∀ i u y, 0 ≤ f i u y)
    (hf_meas : ∀ i, Measurable (Function.uncurry (f i)))
    (hf_pair : ∀ i, IsMTPP2Dir ![α i, 1] (fun p : Fin 2 → ℝ ↦ f i (p 0) (p 1)))
    (ν : Measure ℝ) [SigmaFinite ν]
    (hf_int : ∀ x : Fin d → ℝ, Integrable (fun y ↦ ∏ i, f i (x i) y) ν) :
    IsMTPP2Dir α (fun x : Fin d → ℝ ↦ ∫ y, (∏ i, f i (x i) y) ∂ν) :=
  (isMTP2Dir_kernelMixture hα hf_nonneg hf_meas hf_pair ν hf_int).2

end FurtherProperties

end Papers.arxiv_2501_08939
