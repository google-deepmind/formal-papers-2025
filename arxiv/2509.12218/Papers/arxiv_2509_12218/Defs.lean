module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "Parametric General
   Fractional Calculus: Nonlocal Operators Acting on Function with Respect to Another Function",
   arXiv:2509.12218 (v1), https://arxiv.org/abs/2509.12218, DOI:
   https://doi.org/10.1007/s40314-024-02725-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiCaputo
public import PaperLib.Analysis.FractionalCalculus.SoninLuchko
public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.SpecialFunctions.MittagLefflerFractional
import PaperLib.Analysis.SpecialFunctions.MittagLefflerKernel

/-!
# Definitions, Substitution Operator, and Special Cases of Parametric GFC

Formalizes Sections 2.1–2.3, 3.1, and 3.2 of Vasily E. Tarasov, *Parametric General Fractional
Calculus: Nonlocal Operators Acting on Function with Respect to Another Function*
(`arXiv:2509.12218v1`, Computational and Applied Mathematics 43 (2024) 183):

- Section 2.1: Parametric scale class `IsParametricScale` (building on canonical
  `MeasureTheory.IsPsiScale`) and parametric Luchko weighted spaces $C_{-1, g}(a, b]$,
  $C_{-1, g}[a, b)$, $C^1_{-1, g}(a, b]$, and $C^1_{-1, g}[a, b)$, together with their exact
  characterizations under the inverse substitution operator $Q_g^{-1}$.
- Section 2.2: Sonin and Luchko kernel sets (`IsSoninPairOn`, `IsLuchkoPair`), power-law kernel
  pair example, tempered incomplete-gamma kernel pair (Eq. (4)), Mittag-Leffler
  kernel pair (Eq. (5) with repaired $\Gamma(1 - \beta)$ denominator and literal
  counterexample), and scaled swap symmetry.
- Section 2.3: Substitution operators $Q_g$ (`substOp`) and $Q_g^{-1}$ (`substInvOp`), shift
  operator example, and Proposition 1.
- Section 3.1: Left- and right-sided parametric general fractional integrals (`paramLeftGFI`,
  `paramRightGFI`), Riemann–Liouville parametric general fractional derivatives (`paramLeftGFDRL`,
  `paramRightGFDRL`), Caputo parametric general fractional derivatives (`paramLeftGFDCaputo`,
  `paramRightGFDCaputo`), and their integral representations.
- Section 3.2: Special cases for $g(x) = x$, power-law kernels (bridging to canonical
  `MeasureTheory.psiRiemannLiouvilleIntegral` and `MeasureTheory.psiCaputoDeriv`), Hadamard
  logarithmic scale $g(x) = \ln(x / a)$, and Erdélyi–Kober power scale $g(x) = x^\sigma$ and
  finite-interval Erdélyi–Kober operators (`erdelyiKoberLeftIntegral`, `erdelyiKoberLeftDeriv`).

## Main declarations

- `Papers.arxiv_2509_12218.IsParametricScale`
- `Papers.arxiv_2509_12218.MemParamLuchkoLeft`,
  `Papers.arxiv_2509_12218.MemParamLuchkoRight`,
  `Papers.arxiv_2509_12218.MemParamLuchkoC1Left`,
  `Papers.arxiv_2509_12218.MemParamLuchkoC1Right`
- `Papers.arxiv_2509_12218.temperedSoninM`, `Papers.arxiv_2509_12218.temperedSoninK`,
  `Papers.arxiv_2509_12218.isLuchkoPair_temperedSonin`
- `Papers.arxiv_2509_12218.mittagLefflerSoninM`, `Papers.arxiv_2509_12218.mittagLefflerSoninK`,
  `Papers.arxiv_2509_12218.isLuchkoPair_mittagLefflerSonin`,
  `Papers.arxiv_2509_12218.mk_example_3_literal_counterexample`
- `Papers.arxiv_2509_12218.substOp`, `Papers.arxiv_2509_12218.substInvOp`,
  `Papers.arxiv_2509_12218.paramDeriv_substOp_eq_substOp_deriv`
- `Papers.arxiv_2509_12218.paramLeftGFI`, `Papers.arxiv_2509_12218.paramRightGFI`,
  `Papers.arxiv_2509_12218.paramLeftGFDRL`, `Papers.arxiv_2509_12218.paramRightGFDRL`,
  `Papers.arxiv_2509_12218.paramLeftGFDCaputo`,
  `Papers.arxiv_2509_12218.paramRightGFDCaputo`
- `Papers.arxiv_2509_12218.erdelyiKoberLeftIntegral`,
  `Papers.arxiv_2509_12218.erdelyiKoberLeftDeriv`,
  `Papers.arxiv_2509_12218.erdelyiKoberLeftIntegral_eq_paramLeftGFI`,
  `Papers.arxiv_2509_12218.erdelyiKoberLeftDeriv_eq_paramLeftGFDRL`

## Source correspondence

* `arXiv:2509.12218v1`:
  - Section 2.1: `IsParametricScale`, `MemParamLuchkoLeft`, `MemParamLuchkoRight`,
    `MemParamLuchkoC1Left`, `MemParamLuchkoC1Right`.
  - Section 2.2, Definitions 1–2: bridged to `MeasureTheory.IsSoninPairOn`,
    `MeasureTheory.IsLuchkoPair`, `MeasureTheory.soninPowerKernel`,
    `MeasureTheory.isLuchkoPair_soninPowerKernel`, and `MeasureTheory.IsLuchkoPair.swap_scale`;
    Examples 2–3: `isLuchkoPair_temperedSonin`, `isLuchkoPair_mittagLefflerSonin`,
    `mk_example_3_literal_counterexample`.
  - Section 2.3, Definition 3 and Proposition 1: `substOp`, `substInvOp`, `substInvOp_substOp`,
    `substOp_substInvOp`, `paramDeriv_substOp_eq_substOp_deriv`.
  - Section 3.1, Definitions 4–7: `paramLeftGFI`, `paramRightGFI`, `paramLeftGFDRL`,
    `paramRightGFDRL`, `paramLeftGFDCaputo`, `paramRightGFDCaputo`,
    `paramLeftGFDCaputo_eq_paramLeftGFI`, `paramRightGFDCaputo_eq_paramRightGFI`.
  - Section 3.2: `paramLeftGFDRL_id`, `paramRightGFDRL_id`,
    `paramLeftGFI_powerKernel_eq_psiRiemannLiouvilleIntegral`,
    `paramLeftGFDCaputo_powerKernel_eq_psiCaputoDeriv`, `isPsiScale_hadamardLog`,
    `isPsiScale_erdelyiKoberPower`, `erdelyiKoberLeftIntegral_eq_paramLeftGFI`,
    `erdelyiKoberLeftDeriv_eq_paramLeftGFDRL`.
-/

public section

open Filter Set MeasureTheory PaperLib.MeasureTheory
open scoped Topology

namespace Papers.arxiv_2509_12218

/-! ### Section 2.1: Parametric Scale Functions and Weighted Function Spaces -/

section Spaces

/-- Positive increasing $C^1$ parametric scale function $g \in \mathcal{G}(a, b]$ (or
$\mathcal{G}[a, b)$): $g$ satisfies `MeasureTheory.IsPsiScale g a b` (strictly positive
continuous derivative on $[a, b]$ with $a < b$) and is positive on $(a, b)$. Note that
canonical `MeasureTheory.IsPsiScale` strengthens the paper's half-open endpoint continuity of
$g'$ on $(a, b]$ or $[a, b)$ (Section 2.1, L323–325) to closed $[a, b]$. -/
def IsParametricScale (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  IsPsiScale g a b ∧ ∀ x ∈ Ioo a b, 0 < g x

lemma isParametricScale_def (g : ℝ → ℝ) (a b : ℝ) :
    IsParametricScale g a b = (IsPsiScale g a b ∧ ∀ x ∈ Ioo a b, 0 < g x) := by
  rw [IsParametricScale]

@[simp, grind =] theorem isParametricScale_iff {g : ℝ → ℝ} {a b : ℝ} :
    IsParametricScale g a b ↔ IsPsiScale g a b ∧ ∀ x ∈ Ioo a b, 0 < g x := by
  rw [IsParametricScale]

/-- Underlying `MeasureTheory.IsPsiScale` of a positive parametric scale. -/
theorem IsParametricScale.isPsiScale {g : ℝ → ℝ} {a b : ℝ} (hg : IsParametricScale g a b) :
    IsPsiScale g a b := hg.1

/-- Left-endpoint parametric Luchko space $C_{-1, g}(a, b]$: there exist $p > -1$ and
$m \in C[a, b]$ such that $f(x) = (g(x) - g(a))^p m(x)$ for all $x \in (a, b]$. -/
def MemParamLuchkoLeft (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
    ∀ x ∈ Ioc a b, f x = (g x - g a) ^ p * m x

lemma memParamLuchkoLeft_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    MemParamLuchkoLeft g a b f =
      (∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ioc a b, f x = (g x - g a) ^ p * m x) := by
  rw [MemParamLuchkoLeft]

@[simp, grind =] theorem memParamLuchkoLeft_iff {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    MemParamLuchkoLeft g a b f ↔
      ∃ p : ℝ, -1 < p ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ioc a b, f x = (g x - g a) ^ p * m x := by
  rw [MemParamLuchkoLeft]

/-- Right-endpoint parametric Luchko space $C_{-1, g}[a, b)$: there exist $q > -1$ and
$m \in C[a, b]$ such that $f(x) = (g(b) - g(x))^q m(x)$ for all $x \in [a, b)$. -/
def MemParamLuchkoRight (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
    ∀ x ∈ Ico a b, f x = (g b - g x) ^ q * m x

lemma memParamLuchkoRight_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    MemParamLuchkoRight g a b f =
      (∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ico a b, f x = (g b - g x) ^ q * m x) := by
  rw [MemParamLuchkoRight]

@[simp, grind =] theorem memParamLuchkoRight_iff {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    MemParamLuchkoRight g a b f ↔
      ∃ q : ℝ, -1 < q ∧ ∃ m : ℝ → ℝ, ContinuousOn m (Icc a b) ∧
        ∀ x ∈ Ico a b, f x = (g b - g x) ^ q * m x := by
  rw [MemParamLuchkoRight]

/-- Left-endpoint parametric differentiable Luchko space $C^1_{-1, g}(a, b]$: $f$ is continuous
on $[a, b]$, differentiable on $(a, b)$, and $f'(x) = (g(x) - g(a))^p v(x)$ on $(a, b)$ for some
$p > -1$ and $v \in C[a, b]$. -/
def MemParamLuchkoC1Left (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧
    (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
    ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
      ∀ x ∈ Ioo a b, deriv f x = (g x - g a) ^ p * v x

lemma memParamLuchkoC1Left_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    MemParamLuchkoC1Left g a b f =
      (ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (g x - g a) ^ p * v x) := by
  rw [MemParamLuchkoC1Left]

@[simp, grind =] theorem memParamLuchkoC1Left_iff {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    MemParamLuchkoC1Left g a b f ↔
      ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ p : ℝ, -1 < p ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (g x - g a) ^ p * v x := by
  rw [MemParamLuchkoC1Left]

/-- Right-endpoint parametric differentiable Luchko space $C^1_{-1, g}[a, b)$: $f$ is continuous
on $[a, b]$, differentiable on $(a, b)$, and $f'(x) = (g(b) - g(x))^q v(x)$ on $(a, b)$ for some
$q > -1$ and $v \in C[a, b]$. -/
def MemParamLuchkoC1Right (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧
    (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
    ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
      ∀ x ∈ Ioo a b, deriv f x = (g b - g x) ^ q * v x

lemma memParamLuchkoC1Right_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    MemParamLuchkoC1Right g a b f =
      (ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (g b - g x) ^ q * v x) := by
  rw [MemParamLuchkoC1Right]

@[simp, grind =] theorem memParamLuchkoC1Right_iff {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    MemParamLuchkoC1Right g a b f ↔
      ContinuousOn f (Icc a b) ∧
        (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧
        ∃ q : ℝ, -1 < q ∧ ∃ v : ℝ → ℝ, ContinuousOn v (Icc a b) ∧
          ∀ x ∈ Ioo a b, deriv f x = (g b - g x) ^ q * v x := by
  rw [MemParamLuchkoC1Right]

/-- Every $f \in C^1_{-1, g}(a, b]$ belongs to $C_{-1, g}(a, b]$. -/
theorem MemParamLuchkoC1Left.to_memParamLuchkoLeft {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : MemParamLuchkoC1Left g a b f) : MemParamLuchkoLeft g a b f :=
  ⟨0, by norm_num, f, hf.1, fun _ _ ↦ by simp⟩

/-- Every $f \in C^1_{-1, g}[a, b)$ belongs to $C_{-1, g}[a, b)$. -/
theorem MemParamLuchkoC1Right.to_memParamLuchkoRight {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : MemParamLuchkoC1Right g a b f) : MemParamLuchkoRight g a b f :=
  ⟨0, by norm_num, f, hf.1, fun _ _ ↦ by simp⟩

/-- Bridge to canonical `MeasureTheory.MemPsiWeightedContinuousOn`. -/
theorem memParamLuchkoLeft_iff_exists_memPsiWeightedContinuousOn {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoLeft g a b f ↔ ∃ μ : ℝ, μ < 1 ∧ MemPsiWeightedContinuousOn g μ a b f := by
  constructor
  · rintro ⟨p, hp, m, hm, hfm⟩
    refine ⟨-p, by linarith, memPsiWeightedContinuousOn_iff.mpr ⟨m, hm, fun x hx ↦ ?_⟩⟩
    have hpos : 0 < g x - g a :=
      sub_pos.mpr (hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioc_subset_Icc_self hx) hx.1)
    rw [hfm x hx, smul_eq_mul, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
      one_mul]
  · rintro ⟨μ, hμ, hmem⟩
    rcases memPsiWeightedContinuousOn_iff.mp hmem with ⟨m, hm, hfm⟩
    refine ⟨-μ, by linarith, m, hm, fun x hx ↦ ?_⟩
    have hpos : 0 < g x - g a :=
      sub_pos.mpr (hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioc_subset_Icc_self hx) hx.1)
    rw [hfm x hx, smul_eq_mul, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero,
      one_mul]

end Spaces

/-! ### Section 2.2: Additional Sonin and Luchko Kernel Pair Examples -/

section KernelExamples

/-- Second Luchko kernel pair (Section 2.2, Example 2, Eq. (4), L425–437):
$M(x) = h_{\alpha, \lambda}(\lambda x) = \frac{(\lambda x)^{\alpha - 1}}{\Gamma(\alpha)}
e^{-\lambda x}$. -/
noncomputable def temperedSoninM (α lam x : ℝ) : ℝ :=
  soninPowerKernel α lam x * Real.exp (-lam * x)

lemma temperedSoninM_def (α lam x : ℝ) :
    temperedSoninM α lam x = soninPowerKernel α lam x * Real.exp (-lam * x) := by
  rw [temperedSoninM]

/-- Partner kernel in the second Luchko kernel pair (Section 2.2, Example 2, Eq. (4), L432–437):
$K(x) = \lambda h_{1 - \alpha, \lambda}(\lambda x) +
\frac{\lambda}{\Gamma(1 - \alpha)} \gamma(1 - \alpha, \lambda x)$. -/
noncomputable def temperedSoninK (α lam x : ℝ) : ℝ :=
  lam * soninPowerKernel (1 - α) lam x * Real.exp (-lam * x) +
    lam / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * x)

lemma temperedSoninK_def (α lam x : ℝ) :
    temperedSoninK α lam x =
      lam * soninPowerKernel (1 - α) lam x * Real.exp (-lam * x) +
        lam / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * x) := by
  rw [temperedSoninK]

private lemma memLuchkoPos_temperedSoninM {α lam : ℝ} (hα0 : 0 < α) (hlam : 0 < lam) :
    MemLuchkoPos (temperedSoninM α lam) := by
  rw [memLuchkoPos_iff]
  refine ⟨α - 1, by linarith,
    fun x ↦ lam ^ (α - 1) / Real.Gamma α * Real.exp (-lam * x), ?_, fun x hx ↦ ?_⟩
  · exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · simp only [temperedSoninM_def, soninPowerKernel_apply, smul_eq_mul]
    rw [Real.mul_rpow hlam.le hx.le]
    ring

private lemma memLuchkoPos_temperedSoninK {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    MemLuchkoPos (temperedSoninK α lam) := by
  rw [memLuchkoPos_iff]
  refine ⟨-α, by linarith,
    fun x ↦ lam ^ (1 - α) / Real.Gamma (1 - α) * Real.exp (-lam * x) +
      x ^ α * (lam / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * x)),
    ?_, fun x hx ↦ ?_⟩
  · refine ContinuousOn.add ?_ ?_
    · exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · refine (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le).mul ?_
      exact continuousOn_const.mul
        ((TauCeti.continuous_lowerIncompleteGamma (1 - α)).comp
          (continuous_const.mul continuous_id)).continuousOn
  · simp only [temperedSoninK_def, soninPowerKernel_apply, smul_eq_mul,
      show 1 - α - 1 = -α by ring]
    rw [Real.mul_rpow hlam.le hx.le]
    have hlam_pow : lam * lam ^ (-α) = lam ^ (1 - α) := by
      conv_lhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam, show (1 : ℝ) + -α = 1 - α by ring]
    have hx_pow : x ^ (-α) * x ^ α = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    have hpart1 : x ^ (-α) * (lam ^ (1 - α) / Real.Gamma (1 - α) * Real.exp (-lam * x)) =
        lam * (lam ^ (-α) * x ^ (-α) / Real.Gamma (1 - α)) * Real.exp (-lam * x) := by
      rw [← hlam_pow]; ring
    have hpart2 : x ^ (-α) * (x ^ α * (lam / Real.Gamma (1 - α) *
          TauCeti.lowerIncompleteGamma (1 - α) (lam * x))) =
        lam / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * x) := by
      rw [← mul_assoc, hx_pow, one_mul]
    rw [mul_add, hpart1, hpart2]

/-- **Section 2.2, Example 2** (Eq. (4), L425–437): for $0 < \alpha < 1$ and
$\lambda > 0$, $(M, K)$ belongs to $\mathcal{L}_1(\mathbb{R}_+)$. -/
theorem isLuchkoPair_temperedSonin {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    IsLuchkoPair (temperedSoninM α lam) (temperedSoninK α lam) := by
  have hM_pos : MemLuchkoPos (temperedSoninM α lam) := memLuchkoPos_temperedSoninM hα0 hlam
  have hK_pos : MemLuchkoPos (temperedSoninK α lam) := memLuchkoPos_temperedSoninK hα0 hα1 hlam
  rw [isLuchkoPair_iff]
  refine ⟨hM_pos, hK_pos, fun x hx ↦ ?_⟩
  let K₁ : ℝ → ℝ := fun z ↦ lam * soninPowerKernel (1 - α) lam z * Real.exp (-lam * z)
  let K₂ : ℝ → ℝ := fun z ↦
    lam / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * z)
  have hK₁_pos : MemLuchkoPos K₁ := by
    rw [memLuchkoPos_iff]
    refine ⟨-α, by linarith,
      fun z ↦ lam ^ (1 - α) / Real.Gamma (1 - α) * Real.exp (-lam * z),
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn,
      fun z hz ↦ ?_⟩
    simp only [K₁, soninPowerKernel_apply, smul_eq_mul, show 1 - α - 1 = -α by ring]
    rw [Real.mul_rpow hlam.le hz.le]
    have hlam_pow : lam * lam ^ (-α) = lam ^ (1 - α) := by
      conv_lhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam, show (1 : ℝ) + -α = 1 - α by ring]
    rw [← hlam_pow]; ring
  have hK₂_cont : Continuous K₂ :=
    continuous_const.mul
      ((TauCeti.continuous_lowerIncompleteGamma (1 - α)).comp
        (continuous_const.mul continuous_id))
  have hK₂_pos : MemLuchkoPos K₂ :=
    memLuchkoPos_iff.mpr ⟨0, by norm_num, K₂, hK₂_cont.continuousOn, fun z _ ↦ by simp⟩
  have hI1 : IntervalIntegrable (fun z ↦ temperedSoninM α lam (x - z) * K₁ z) volume 0 x := by
    have h := intervalIntegrable_leftGFI (hM_pos.to_memLuchkoLeft (x - 0))
      (hK₁_pos.to_memLuchkoLeft x) (⟨hx.le, le_rfl⟩ : x ∈ Icc 0 x)
    simpa [smul_eq_mul] using h
  have hI2 : IntervalIntegrable (fun z ↦ temperedSoninM α lam (x - z) * K₂ z) volume 0 x := by
    have h := intervalIntegrable_leftGFI (hM_pos.to_memLuchkoLeft (x - 0))
      (hK₂_pos.to_memLuchkoLeft x) (⟨hx.le, le_rfl⟩ : x ∈ Icc 0 x)
    simpa [smul_eq_mul] using h
  have hsplit : laplaceConv (temperedSoninM α lam) (temperedSoninK α lam) x =
      (∫ z in (0 : ℝ)..x, temperedSoninM α lam (x - z) * K₁ z) +
        (∫ z in (0 : ℝ)..x, temperedSoninM α lam (x - z) * K₂ z) := by
    rw [laplaceConv_apply, ← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [temperedSoninK_def, K₁, K₂]
    ring
  have hpow_pair := isLuchkoPair_soninPowerKernel hα0 hα1 hlam
  have hPart1 : (∫ z in (0 : ℝ)..x, temperedSoninM α lam (x - z) * K₁ z) = Real.exp (-lam * x) := by
    have hcongr : EqOn (fun z ↦ temperedSoninM α lam (x - z) * K₁ z)
        (fun z ↦ Real.exp (-lam * x) *
          (soninPowerKernel α lam (x - z) * (lam * soninPowerKernel (1 - α) lam z)))
        (Ioo 0 x) := fun z _ ↦ by
      simp only [temperedSoninM_def, K₁]
      have hexp : Real.exp (-lam * (x - z)) * Real.exp (-lam * z) = Real.exp (-lam * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc soninPowerKernel α lam (x - z) * Real.exp (-lam * (x - z)) *
            (lam * soninPowerKernel (1 - α) lam z * Real.exp (-lam * z))
          = (Real.exp (-lam * (x - z)) * Real.exp (-lam * z)) *
              (soninPowerKernel α lam (x - z) * (lam * soninPowerKernel (1 - α) lam z)) := by ring
        _ = Real.exp (-lam * x) *
              (soninPowerKernel α lam (x - z) * (lam * soninPowerKernel (1 - α) lam z)) := by
            rw [hexp]
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
      ← laplaceConv_apply, (isLuchkoPair_iff.mp hpow_pair).2.2 x hx, mul_one]
  have hK₂_rep : ∀ z, 0 ≤ z → K₂ z = lam * ∫ w in Ioo 0 z, K₁ w := fun z hz ↦ by
    simp only [K₂, K₁]
    rw [TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hlam.le hz)]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ s ^ (-α) * Real.exp (-s)) hlam.ne' (a := 0) (b := z)
    simp only [mul_zero, smul_eq_mul] at hsub
    have hsub' : ∫ s in (0 : ℝ)..lam * z, s ^ (-α) * Real.exp (-s) =
        lam * ∫ w in (0 : ℝ)..z, (lam * w) ^ (-α) * Real.exp (-lam * w) := by
      have : (fun w : ℝ ↦ (lam * w) ^ (-α) * Real.exp (-lam * w)) =
          fun w ↦ (lam * w) ^ (-α) * Real.exp (-(lam * w)) := by
        ext w; ring_nf
      rw [this, hsub]
      field_simp [hlam.ne']
    have hEq : ∫ s in (0 : ℝ)..lam * z, s ^ (1 - α - 1) * Real.exp (-s) =
        lam * ∫ w in Ioo 0 z, (lam * w) ^ (-α) * Real.exp (-lam * w) := by
      rw [show 1 - α - 1 = -α by ring, hsub', intervalIntegral.integral_of_le hz,
        integral_Ioc_eq_integral_Ioo]
    rw [hEq]
    simp_rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
    simp only [soninPowerKernel_apply, show 1 - α - 1 = -α by ring]
    ring
  have hM_int : IntegrableOn (fun z ↦ temperedSoninM α lam (x - z)) (Ioo 0 x) := by
    have h := (hM_pos.to_memLuchkoLeft x).intervalIntegrable (⟨hx.le, le_rfl⟩ : x ∈ Icc 0 x)
    have hrefl : IntervalIntegrable (fun z ↦ temperedSoninM α lam (x - z)) volume 0 x := by
      simpa [sub_zero, sub_self] using (h.comp_sub_left x).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp hrefl
  have hK₁_int : IntegrableOn K₁ (Ioo 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp
      ((hK₁_pos.to_memLuchkoLeft x).intervalIntegrable (⟨hx.le, le_rfl⟩ : x ∈ Icc 0 x))
  let F : ℝ × ℝ → ℝ :=
    Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < x}
      (fun p ↦ temperedSoninM α lam (x - p.1) * K₁ p.2)
  have hF_int : Integrable F (volume.prod volume) := by
    have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ temperedSoninM α lam (x - p.1) * K₁ p.2)
        (Ioo 0 x ×ˢ Ioo 0 x) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hM_int.mul_prod hK₁_int
    have hmeas : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < x} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_snd measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const))
    have hsub : {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < x} ⊆ Ioo 0 x ×ˢ Ioo 0 x :=
      fun p hp ↦ ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
    exact (integrable_indicator_iff hmeas).mpr (hprod.mono_set hsub)
  have hPart2 : (∫ z in (0 : ℝ)..x, temperedSoninM α lam (x - z) * K₂ z) =
      1 - Real.exp (-lam * x) := by
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
    have hcongr_z : EqOn (fun z ↦ temperedSoninM α lam (x - z) * K₂ z)
        (fun z ↦ lam * ∫ w, F (z, w)) (Ioo 0 x) := fun z hz ↦ by
      dsimp only
      rw [hK₂_rep z hz.1.le, mul_left_comm, ← integral_const_mul]
      congr 1
      have hsub_w : (∫ w in Ioo 0 z, temperedSoninM α lam (x - z) * K₁ w) =
          ∫ w, (Ioo 0 z).indicator (fun w ↦ temperedSoninM α lam (x - z) * K₁ w) w :=
        (integral_indicator measurableSet_Ioo).symm
      rw [hsub_w]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw : w ∈ Ioo 0 z
      · have hcond : (z, w) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < x} :=
          ⟨hw.1, hw.2, hz.2⟩
        simp only [F]
        rw [Set.indicator_of_mem hcond, Set.indicator_of_mem hw]
      · have hcond : (z, w) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < x} := fun h ↦
          hw ⟨h.1, h.2.1⟩
        simp only [F]
        rw [Set.indicator_of_notMem hcond, Set.indicator_of_notMem hw]
    have hzero_out : ∀ z ∉ Ioo 0 x, (∫ w, F (z, w)) = 0 := fun z hz ↦ by
      have : (fun w ↦ F (z, w)) = 0 := by
        ext w
        simp only [F, Pi.zero_apply, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq]
        rintro ⟨h1, h2, h3⟩
        exact (hz ⟨h1.trans h2, h3⟩).elim
      simp [this]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_z, integral_const_mul]
    have hwhole_z : ∫ z in Ioo 0 x, (∫ w, F (z, w)) = ∫ z, ∫ w, F (z, w) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ Ioo 0 x
      · simp [hz]
      · simp [hz, hzero_out z hz]
    rw [hwhole_z, integral_integral_swap (f := fun z w ↦ F (z, w)) hF_int]
    have hshift : (∫ w, ∫ z, F (z, w)) = ∫ w, ∫ y, F (y + w, w) := by
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      exact (integral_add_right_eq_self (fun z ↦ F (z, w)) w).symm
    let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      ⟨⟨fun p ↦ (p.1 + p.2, p.2), fun p ↦ (p.1 - p.2, p.2),
        fun ⟨a, b⟩ ↦ by simp, fun ⟨a, b⟩ ↦ by simp⟩,
       (measurable_fst.add measurable_snd).prodMk measurable_snd,
       (measurable_fst.sub measurable_snd).prodMk measurable_snd⟩
    have hT_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      refine ⟨e.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e.measurable hs, Measure.prod_apply_symm hs,
        Measure.prod_apply_symm (hs.preimage e.measurable)]
      refine lintegral_congr fun y ↦ ?_
      exact (measurePreserving_add_right volume y).measure_preimage
        (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
    have hFT_int : Integrable (fun p : ℝ × ℝ ↦ F (p.1 + p.2, p.2)) (volume.prod volume) :=
      (hT_mp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
    have hFT_swap : Integrable (fun p : ℝ × ℝ ↦ F (p.2 + p.1, p.1)) (volume.prod volume) :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hFT_int
    rw [hshift, integral_integral_swap (f := fun w y ↦ F (y + w, w)) hFT_swap]
    have hinner_y : EqOn (fun y ↦ ∫ w, F (y + w, w))
        (fun y ↦ Real.exp (-lam * (x - y))) (Ioo 0 x) := fun y hy ↦ by
      have hcongr_w : (fun w ↦ F (y + w, w)) =
          (Ioo 0 (x - y)).indicator
            (fun w ↦ Real.exp (-lam * (x - y)) *
              (soninPowerKernel α lam ((x - y) - w) * (lam * soninPowerKernel (1 - α) lam w))) := by
        ext w
        by_cases hw : w ∈ Ioo 0 (x - y)
        · have hcond : (y + w, w) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < x} :=
            ⟨hw.1, by linarith [hy.1], by linarith [hw.2]⟩
          simp only [F]
          rw [Set.indicator_of_mem hcond, Set.indicator_of_mem hw]
          dsimp only
          rw [temperedSoninM_def]
          have hexp : Real.exp (-lam * (x - (y + w))) * Real.exp (-lam * w) =
              Real.exp (-lam * (x - y)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hsub : x - (y + w) = (x - y) - w := by ring
          rw [hsub]
          calc soninPowerKernel α lam (x - y - w) * Real.exp (-lam * (x - y - w)) *
                (lam * soninPowerKernel (1 - α) lam w * Real.exp (-lam * w))
              = (Real.exp (-lam * (x - y - w)) * Real.exp (-lam * w)) *
                  (soninPowerKernel α lam (x - y - w) *
                    (lam * soninPowerKernel (1 - α) lam w)) := by
                ring
            _ = Real.exp (-lam * (x - y)) *
                  (soninPowerKernel α lam (x - y - w) *
                    (lam * soninPowerKernel (1 - α) lam w)) := by
                rw [hsub] at hexp; rw [hexp]
        · have hcond : (y + w, w) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < x} := fun h ↦
            hw ⟨h.1, by linarith [h.2.2]⟩
          simp only [F]
          rw [Set.indicator_of_notMem hcond, Set.indicator_of_notMem hw]
      dsimp only
      rw [hcongr_w, integral_indicator measurableSet_Ioo, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sub_pos.mpr hy.2).le,
        ← laplaceConv_apply, (isLuchkoPair_iff.mp hpow_pair).2.2 (x - y) (sub_pos.mpr hy.2),
        mul_one]
    have hzero_y : ∀ y ∉ Ioo 0 x, (∫ w, F (y + w, w)) = 0 := fun y hy ↦ by
      have : (fun w ↦ F (y + w, w)) = 0 := by
        ext w
        simp only [F, Pi.zero_apply, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq]
        rintro ⟨h1, h2, h3⟩
        exact (hy ⟨by linarith, by linarith⟩).elim
      simp [this]
    have hwhole_y : (∫ y, ∫ w, F (y + w, w)) = ∫ y in Ioo 0 x, (∫ w, F (y + w, w)) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ Ioo 0 x
      · simp [hy]
      · simp [hy, hzero_y y hy]
    rw [hwhole_y, setIntegral_congr_fun measurableSet_Ioo hinner_y,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
    have hanti : ∫ y in (0 : ℝ)..x, Real.exp (-lam * (x - y)) =
        (Real.exp (-lam * (x - x)) - Real.exp (-lam * (x - 0))) / lam := by
      have hderiv : ∀ y ∈ uIcc 0 x,
          HasDerivAt (fun t ↦ Real.exp (-lam * (x - t)) / lam) (Real.exp (-lam * (x - y))) y :=
        fun y _ ↦ by
          have hd1 : HasDerivAt (fun t ↦ -lam * (x - t)) lam y := by
            have := ((hasDerivAt_id y).const_sub x).const_mul (-lam)
            simpa using this
          have hd2 := ((Real.hasDerivAt_exp _).comp y hd1).div_const lam
          refine hd2.congr_deriv ?_
          rw [mul_div_cancel_right₀ _ hlam.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 x)]
      ring
    rw [hanti]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    field_simp [hlam.ne']
  rw [hsplit, hPart1, hPart2]
  ring

/-- Third Luchko kernel pair (Section 2.2, Example 3, Eq. (5), L439–450):
$M(x) = (\lambda x)^{\beta - 1} E_{\alpha, \beta}(-(\lambda x)^\alpha)$. -/
noncomputable def mittagLefflerSoninM (α β lam x : ℝ) : ℝ :=
  (lam * x) ^ (β - 1) * Real.mittagLeffler α β (-(lam * x) ^ α)

lemma mittagLefflerSoninM_def (α β lam x : ℝ) :
    mittagLefflerSoninM α β lam x =
      (lam * x) ^ (β - 1) * Real.mittagLeffler α β (-(lam * x) ^ α) := by
  rw [mittagLefflerSoninM]

/-- Partner kernel in the third Luchko kernel pair (Section 2.2, Example 3, Eq. (5), L446–450,
repairing the printed denominator $\Gamma(1 - \beta + 1)$ to $\Gamma(1 - \beta)$):
$K(x) = \frac{\lambda (\lambda x)^{\alpha - \beta}}{\Gamma(\alpha - \beta + 1)} +
\frac{\lambda (\lambda x)^{-\beta}}{\Gamma(1 - \beta)}$. -/
noncomputable def mittagLefflerSoninK (α β lam x : ℝ) : ℝ :=
  lam * soninPowerKernel (α - β + 1) lam x + lam * soninPowerKernel (1 - β) lam x

lemma mittagLefflerSoninK_def (α β lam x : ℝ) :
    mittagLefflerSoninK α β lam x =
      lam * soninPowerKernel (α - β + 1) lam x + lam * soninPowerKernel (1 - β) lam x := by
  rw [mittagLefflerSoninK]

private lemma mittagLefflerOne_add_mul_mittagLeffler_add_one {α w : ℝ} (hα : 0 < α) :
    Real.mittagLeffler α 1 (-w) + w * Real.mittagLeffler α (α + 1) (-w) = 1 := by
  have hC := Complex.mul_mittagLeffler_add_left (show 0 < (α : ℂ).re by simpa using hα)
    (1 : ℂ) (-(w : ℂ))
  have h1 := congrArg Complex.re hC
  have hml1 : (Complex.mittagLeffler (α : ℂ) (1 : ℂ) (-(w : ℂ))).re =
      Real.mittagLeffler α 1 (-w) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_mittagLeffler,
      Complex.ofReal_re]
  have hml2 : (Complex.mittagLeffler (α : ℂ) ((α : ℂ) + 1) (-(w : ℂ))).re =
      Real.mittagLeffler α (α + 1) (-w) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_mittagLeffler, Complex.ofReal_re]
  have hml2_im : (Complex.mittagLeffler (α : ℂ) ((α : ℂ) + 1) (-(w : ℂ))).im = 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_mittagLeffler, Complex.ofReal_im]
  simp only [Complex.Gamma_one, inv_one, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, hml2, hml2_im, mul_zero, sub_zero,
    Complex.sub_re, hml1, Complex.one_re] at h1
  linarith

private lemma memLuchkoPos_mittagLefflerSoninM {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hlam : 0 < lam) :
    MemLuchkoPos (mittagLefflerSoninM α β lam) := by
  rw [memLuchkoPos_iff]
  refine ⟨β - 1, by linarith,
    fun x ↦ lam ^ (β - 1) * Real.mittagLeffler α β (-(lam * x) ^ α), ?_, fun x hx ↦ ?_⟩
  · refine continuousOn_const.mul ?_
    refine (Real.contDiff_mittagLeffler hα β).continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
    exact ContinuousOn.neg
      ((continuousOn_const.mul continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα.le)
  · simp only [mittagLefflerSoninM_def, smul_eq_mul]
    rw [Real.mul_rpow hlam.le hx.le]
    ring

private lemma memLuchkoPos_mittagLefflerSoninK {α β lam : ℝ} (hα : 0 < α)
    (hβ : β < 1) (hlam : 0 < lam) :
    MemLuchkoPos (mittagLefflerSoninK α β lam) := by
  rw [memLuchkoPos_iff]
  refine ⟨-β, by linarith,
    fun x ↦ lam ^ (α - β + 1) / Real.Gamma (α - β + 1) * x ^ α +
      lam ^ (1 - β) / Real.Gamma (1 - β),
    ?_, fun x hx ↦ ?_⟩
  · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le)).add
      continuousOn_const)
  · simp only [mittagLefflerSoninK_def, soninPowerKernel_apply, smul_eq_mul]
    rw [show (α - β + 1) - 1 = α - β by ring, show (1 - β) - 1 = -β by ring,
      Real.mul_rpow hlam.le hx.le, Real.mul_rpow hlam.le hx.le]
    have h1 : lam * lam ^ (α - β) = lam ^ (α - β + 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam, show (1 : ℝ) + (α - β) = α - β + 1 by ring]
    have h2 : lam * lam ^ (-β) = lam ^ (1 - β) := by
      conv_lhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam, show (1 : ℝ) + -β = 1 - β by ring]
    have h3 : x ^ (-β) * x ^ α = x ^ (α - β) := by
      rw [← Real.rpow_add hx, show -β + α = α - β by ring]
    rw [← h1, ← h2, ← h3]
    ring

/-- **Section 2.2, Example 3** (Eq. (5), L439–450, with the printed denominator
$\Gamma(1 - \beta + 1)$ repaired to $\Gamma(1 - \beta)$): for $0 < \alpha \le \beta < 1$ and
$\lambda > 0$, $(M, K)$ belongs to $\mathcal{L}_1(\mathbb{R}_+)$. -/
theorem isLuchkoPair_mittagLefflerSonin {α β lam : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1) (hlam : 0 < lam) :
    IsLuchkoPair (mittagLefflerSoninM α β lam) (mittagLefflerSoninK α β lam) := by
  have hβ0 : 0 < β := hα.trans_le hαβ
  have hM_pos : MemLuchkoPos (mittagLefflerSoninM α β lam) :=
    memLuchkoPos_mittagLefflerSoninM hα hβ0 hlam
  have hK_pos : MemLuchkoPos (mittagLefflerSoninK α β lam) :=
    memLuchkoPos_mittagLefflerSoninK hα hβ hlam
  rw [isLuchkoPair_iff]
  refine ⟨hM_pos, hK_pos, fun x hx ↦ ?_⟩
  let K₁ : ℝ → ℝ := fun z ↦ lam * soninPowerKernel (α - β + 1) lam z
  let K₂ : ℝ → ℝ := fun z ↦ lam * soninPowerKernel (1 - β) lam z
  have hK₁_pos : MemLuchkoPos K₁ := by
    rw [memLuchkoPos_iff]
    refine ⟨α - β, by linarith, fun _ ↦ lam ^ (α - β + 1) / Real.Gamma (α - β + 1),
      continuousOn_const, fun z hz ↦ ?_⟩
    simp only [K₁, soninPowerKernel_apply, smul_eq_mul, show (α - β + 1) - 1 = α - β by ring]
    rw [Real.mul_rpow hlam.le hz.le]
    have h1 : lam * lam ^ (α - β) = lam ^ (α - β + 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam, show (1 : ℝ) + (α - β) = α - β + 1 by ring]
    rw [← h1]; ring
  have hK₂_pos : MemLuchkoPos K₂ := by
    rw [memLuchkoPos_iff]
    refine ⟨-β, by linarith, fun _ ↦ lam ^ (1 - β) / Real.Gamma (1 - β),
      continuousOn_const, fun z hz ↦ ?_⟩
    simp only [K₂, soninPowerKernel_apply, smul_eq_mul, show (1 - β) - 1 = -β by ring]
    rw [Real.mul_rpow hlam.le hz.le]
    have h2 : lam * lam ^ (-β) = lam ^ (1 - β) := by
      conv_lhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam, show (1 : ℝ) + -β = 1 - β by ring]
    rw [← h2]; ring
  have hI1 : IntervalIntegrable (fun z ↦ K₁ (x - z) * mittagLefflerSoninM α β lam z)
      volume 0 x := by
    have h := intervalIntegrable_leftGFI (hK₁_pos.to_memLuchkoLeft (x - 0))
      (hM_pos.to_memLuchkoLeft x) (⟨hx.le, le_rfl⟩ : x ∈ Icc 0 x)
    simpa [smul_eq_mul] using h
  have hI2 : IntervalIntegrable (fun z ↦ K₂ (x - z) * mittagLefflerSoninM α β lam z)
      volume 0 x := by
    have h := intervalIntegrable_leftGFI (hK₂_pos.to_memLuchkoLeft (x - 0))
      (hM_pos.to_memLuchkoLeft x) (⟨hx.le, le_rfl⟩ : x ∈ Icc 0 x)
    simpa [smul_eq_mul] using h
  have hsplit : laplaceConv (mittagLefflerSoninM α β lam) (mittagLefflerSoninK α β lam) x =
      (∫ z in (0 : ℝ)..x, K₁ (x - z) * mittagLefflerSoninM α β lam z) +
        (∫ z in (0 : ℝ)..x, K₂ (x - z) * mittagLefflerSoninM α β lam z) := by
    rw [laplaceConv_comm, laplaceConv_apply, ← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [mittagLefflerSoninK_def, K₁, K₂]
    ring
  have hcongrM : EqOn (mittagLefflerSoninM α β lam)
      (fun z ↦ lam ^ (β - 1) * (z ^ (β - 1) * Real.prabhakar α β 1 ((-(lam ^ α)) * z ^ α)))
      (Ioo 0 x) := fun z hz ↦ by
    simp only [mittagLefflerSoninM_def, Real.prabhakar_one_gamma]
    rw [Real.mul_rpow hlam.le hz.1.le, Real.mul_rpow hlam.le hz.1.le]
    ring_nf
  have hPart1 : (∫ z in (0 : ℝ)..x, K₁ (x - z) * mittagLefflerSoninM α β lam z) =
      (lam * x) ^ α * Real.mittagLeffler α (α + 1) (-(lam * x) ^ α) := by
    have hcongr1 : EqOn (fun z ↦ K₁ (x - z) * mittagLefflerSoninM α β lam z)
        (fun z ↦ lam ^ α * (((x - z) ^ ((α - β + 1) - 1) / Real.Gamma (α - β + 1)) *
          (z ^ (β - 1) * Real.prabhakar α β 1 ((-(lam ^ α)) * z ^ α))))
        (Ioo 0 x) := fun z hz ↦ by
      have hxz : 0 < x - z := sub_pos.mpr hz.2
      simp only [K₁, soninPowerKernel_apply, hcongrM hz]
      rw [Real.mul_rpow hlam.le hxz.le]
      have hlam_pow : lam * lam ^ (α - β + 1 - 1) * lam ^ (β - 1) = lam ^ α := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one lam]
        rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
        congr 1; ring
      calc lam * (lam ^ (α - β + 1 - 1) * (x - z) ^ (α - β + 1 - 1) / Real.Gamma (α - β + 1)) *
            (lam ^ (β - 1) * (z ^ (β - 1) * Real.prabhakar α β 1 (-(lam ^ α) * z ^ α)))
          = (lam * lam ^ (α - β + 1 - 1) * lam ^ (β - 1)) *
              (((x - z) ^ (α - β + 1 - 1) / Real.Gamma (α - β + 1)) *
                (z ^ (β - 1) * Real.prabhakar α β 1 (-(lam ^ α) * z ^ α))) := by ring
        _ = lam ^ α * (((x - z) ^ (α - β + 1 - 1) / Real.Gamma (α - β + 1)) *
              (z ^ (β - 1) * Real.prabhakar α β 1 (-(lam ^ α) * z ^ α))) := by rw [hlam_pow]
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr1, integral_const_mul]
    have hRL := Real.riemannLiouvilleIntegral_rpow_mul_prabhakar (ν := α - β + 1) (α := α)
      (β := β) (x := x) 1 (-(lam ^ α)) (by linarith) hα hβ0 hx
    rw [riemannLiouvilleIntegral_def] at hRL
    simp only [smul_eq_mul] at hRL
    rw [hRL, Real.prabhakar_one_gamma, Real.mul_rpow hlam.le hx.le]
    have h1 : β + (α - β + 1) - 1 = α := by ring
    have h2 : β + (α - β + 1) = α + 1 := by ring
    rw [h1, h2]
    ring_nf
  have hPart2 : (∫ z in (0 : ℝ)..x, K₂ (x - z) * mittagLefflerSoninM α β lam z) =
      Real.mittagLeffler α 1 (-(lam * x) ^ α) := by
    have hcongr2 : EqOn (fun z ↦ K₂ (x - z) * mittagLefflerSoninM α β lam z)
        (fun z ↦ ((x - z) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
          (z ^ (β - 1) * Real.prabhakar α β 1 ((-(lam ^ α)) * z ^ α)))
        (Ioo 0 x) := fun z hz ↦ by
      have hxz : 0 < x - z := sub_pos.mpr hz.2
      simp only [K₂, soninPowerKernel_apply, hcongrM hz]
      rw [Real.mul_rpow hlam.le hxz.le]
      have hlam_pow : lam * lam ^ (1 - β - 1) * lam ^ (β - 1) = 1 := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one lam]
        rw [← Real.rpow_add hlam, ← Real.rpow_add hlam,
          show 1 + (1 - β - 1) + (β - 1) = (0 : ℝ) by ring, Real.rpow_zero]
      calc lam * (lam ^ (1 - β - 1) * (x - z) ^ (1 - β - 1) / Real.Gamma (1 - β)) *
            (lam ^ (β - 1) * (z ^ (β - 1) * Real.prabhakar α β 1 (-(lam ^ α) * z ^ α)))
          = (lam * lam ^ (1 - β - 1) * lam ^ (β - 1)) *
              (((x - z) ^ (1 - β - 1) / Real.Gamma (1 - β)) *
                (z ^ (β - 1) * Real.prabhakar α β 1 (-(lam ^ α) * z ^ α))) := by ring
        _ = ((x - z) ^ (1 - β - 1) / Real.Gamma (1 - β)) *
              (z ^ (β - 1) * Real.prabhakar α β 1 (-(lam ^ α) * z ^ α)) := by
            rw [hlam_pow, one_mul]
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr2]
    have hRL := Real.riemannLiouvilleIntegral_rpow_mul_prabhakar (ν := 1 - β) (α := α)
      (β := β) (x := x) 1 (-(lam ^ α)) (by linarith) hα hβ0 hx
    rw [riemannLiouvilleIntegral_def] at hRL
    simp only [smul_eq_mul] at hRL
    rw [hRL, Real.prabhakar_one_gamma, Real.mul_rpow hlam.le hx.le]
    have h1 : β + (1 - β) - 1 = 0 := by ring
    have h2 : β + (1 - β) = 1 := by ring
    rw [h1, h2, Real.rpow_zero, one_mul]
    ring_nf
  rw [hsplit, hPart1, hPart2, add_comm]
  exact mittagLefflerOne_add_mul_mittagLeffler_add_one hα

/-- Genuine counterexample refuting the literal printed denominator $\Gamma(1 - \beta + 1)$ in
Section 2.2, Example 3 (Eq. (5), L449): at $\alpha = \beta = 1 / 2$,
$\lambda = 1$, $x = 1$, the printed kernel evaluates $(M * K_{\mathrm{printed}})(1) =
1 + E_{1/2, 1}(-1) > 1$. -/
theorem mk_example_3_literal_counterexample :
    ∃ (α β lam x : ℝ),
      0 < α ∧ α ≤ β ∧ β < 1 ∧ 0 < lam ∧ 0 < x ∧
      laplaceConv (mittagLefflerSoninM α β lam)
        (fun y ↦ lam * ((lam * y) ^ (α - β) / Real.Gamma (α - β + 1)) +
          lam * ((lam * y) ^ (-β) / Real.Gamma (1 - β + 1))) x ≠ 1 := by
  refine ⟨1 / 2, 1 / 2, 1, 1, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  have hpair := isLuchkoPair_iff.mp
    (isLuchkoPair_mittagLefflerSonin (α := 1 / 2) (β := 1 / 2) (lam := 1)
      (by norm_num) le_rfl (by norm_num) (by norm_num))
  have hM_pos : MemLuchkoPos (mittagLefflerSoninM (1 / 2) (1 / 2) 1) := hpair.1
  have hK2_pos : MemLuchkoPos (fun y : ℝ ↦ (1 : ℝ) * soninPowerKernel (1 - 1 / 2) 1 y) := by
    rw [memLuchkoPos_iff]
    refine ⟨-(1 / 2 : ℝ), by norm_num, fun _ ↦ 1 / Real.Gamma (1 / 2), continuousOn_const,
      fun y _ ↦ ?_⟩
    simp only [soninPowerKernel_apply, one_mul, smul_eq_mul, div_eq_mul_inv]
    norm_num
  have hI_rep : IntervalIntegrable
      (fun z ↦ mittagLefflerSoninM (1 / 2) (1 / 2) 1 (1 - z) *
        mittagLefflerSoninK (1 / 2) (1 / 2) 1 z) volume 0 1 := by
    have h := intervalIntegrable_leftGFI (hM_pos.to_memLuchkoLeft (1 - 0))
      (hpair.2.1.to_memLuchkoLeft 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    simpa [smul_eq_mul] using h
  have hI_k2 : IntervalIntegrable
      (fun z ↦ mittagLefflerSoninM (1 / 2) (1 / 2) 1 (1 - z) *
        ((1 : ℝ) * soninPowerKernel (1 - 1 / 2) 1 z)) volume 0 1 := by
    have h := intervalIntegrable_leftGFI (hM_pos.to_memLuchkoLeft (1 - 0))
      (hK2_pos.to_memLuchkoLeft 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    simpa [smul_eq_mul] using h
  have hGamma : Real.Gamma (1 - (1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 - 1 / 2) := by
    rw [show 1 - (1 / 2 : ℝ) + 1 = (1 - 1 / 2) + 1 by ring, Real.Gamma_add_one (by norm_num)]
    ring
  have hK_eq : (fun y : ℝ ↦ 1 * ((1 * y) ^ (1 / 2 - 1 / 2 : ℝ) / Real.Gamma (1 / 2 - 1 / 2 + 1)) +
      1 * ((1 * y) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2 + 1))) =
      fun y ↦ mittagLefflerSoninK (1 / 2) (1 / 2) 1 y +
        1 * soninPowerKernel (1 - 1 / 2) 1 y := by
    ext y
    rw [hGamma]
    simp only [mittagLefflerSoninK_def, soninPowerKernel_apply, one_mul]
    rw [show (1 / 2 : ℝ) - 1 / 2 + 1 - 1 = (0 : ℝ) by ring,
      show (1 / 2 : ℝ) - 1 / 2 = (0 : ℝ) by ring,
      show (1 - 1 / 2 : ℝ) - 1 = -(1 / 2) by ring, Real.rpow_zero]
    ring
  rw [hK_eq, laplaceConv_apply]
  have hsplit : (∫ z in (0 : ℝ)..1, mittagLefflerSoninM (1 / 2) (1 / 2) 1 (1 - z) *
      (mittagLefflerSoninK (1 / 2) (1 / 2) 1 z + 1 * soninPowerKernel (1 - 1 / 2) 1 z)) =
      laplaceConv (mittagLefflerSoninM (1 / 2) (1 / 2) 1)
        (mittagLefflerSoninK (1 / 2) (1 / 2) 1) 1 +
      ∫ z in (0 : ℝ)..1, mittagLefflerSoninM (1 / 2) (1 / 2) 1 (1 - z) *
        (1 * soninPowerKernel (1 - 1 / 2) 1 z) := by
    rw [laplaceConv_apply, ← intervalIntegral.integral_add hI_rep hI_k2]
    refine intervalIntegral.integral_congr fun z _ ↦ by ring
  rw [hsplit, hpair.2.2 1 one_pos]
  have hval : (∫ z in (0 : ℝ)..1, mittagLefflerSoninM (1 / 2) (1 / 2) 1 (1 - z) *
      (1 * soninPowerKernel (1 - 1 / 2) 1 z)) = Real.mittagLeffler (1 / 2) 1 (-1) := by
    have hcomm : (∫ z in (0 : ℝ)..1, mittagLefflerSoninM (1 / 2) (1 / 2) 1 (1 - z) *
        (1 * soninPowerKernel (1 - 1 / 2) 1 z)) =
        ∫ z in (0 : ℝ)..1, (1 * soninPowerKernel (1 - 1 / 2) 1 (1 - z)) *
          mittagLefflerSoninM (1 / 2) (1 / 2) 1 z := by
      simpa [laplaceConv_apply] using laplaceConv_comm (mittagLefflerSoninM (1 / 2) (1 / 2) 1)
        (fun z ↦ 1 * soninPowerKernel (1 - 1 / 2) 1 z) 1
    rw [hcomm, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn
        (fun z ↦ (1 * soninPowerKernel (1 - 1 / 2) 1 (1 - z)) *
          mittagLefflerSoninM (1 / 2) (1 / 2) 1 z)
        (fun z ↦ ((1 - z) ^ ((1 - (1 / 2 : ℝ)) - 1) / Real.Gamma (1 - 1 / 2)) *
          (z ^ ((1 / 2 : ℝ) - 1) * Real.prabhakar (1 / 2) (1 / 2) 1 ((-1 : ℝ) * z ^ (1 / 2 : ℝ))))
        (Ioo 0 1) := fun z _ ↦ by
      simp [mittagLefflerSoninM_def, soninPowerKernel_apply, Real.prabhakar_one_gamma]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hRL := Real.riemannLiouvilleIntegral_rpow_mul_prabhakar (ν := 1 - 1 / 2) (α := 1 / 2)
      (β := 1 / 2) (x := 1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) one_pos
    rw [riemannLiouvilleIntegral_def] at hRL
    simp only [smul_eq_mul, Real.one_rpow, one_mul, mul_one,
      show (1 / 2 : ℝ) + (1 - 1 / 2) = 1 by ring] at hRL
    rwa [← Real.prabhakar_one_gamma]
  rw [hval]
  have hpos : 0 < Real.mittagLeffler (1 / 2) 1 (-1) := by
    have hlo := Real.inv_one_add_gamma_mul_le_mittagLefflerOne_neg (α := 1 / 2) (x := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hden : 0 < (1 + Real.Gamma (1 - 1 / 2) * 1)⁻¹ :=
      inv_pos.mpr (by positivity)
    rw [Real.mittagLefflerOne_def] at hlo
    linarith
  linarith

end KernelExamples

/-! ### Section 2.3: Substitution Operator and Proposition 1 -/

section Substitution

/-- Substitution operator $(Q_g f)(x) = f(g(x))$ (Definition 3). -/
def substOp (g : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (g x)

lemma substOp_def (g f : ℝ → ℝ) : substOp g f = fun x ↦ f (g x) := by
  ext x; rw [substOp]

@[simp, grind =] theorem substOp_apply (g f : ℝ → ℝ) (x : ℝ) : substOp g f x = f (g x) := by
  rw [substOp]

/-- Inverse substitution operator $(Q_g^{-1} f)(y) = f(g^{-1}(y))$ on $[g(a), g(b)]$
(Definition 3), using `MeasureTheory.IsPsiScale.invFun`. -/
noncomputable def substInvOp (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  f (IsPsiScale.invFun g a b y)

lemma substInvOp_def (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    substInvOp g a b f = fun y ↦ f (IsPsiScale.invFun g a b y) := by
  ext y; rw [substInvOp]

@[simp, grind =] theorem substInvOp_apply (g : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    substInvOp g a b f y = f (IsPsiScale.invFun g a b y) := by
  rw [substInvOp]

/-- Left-inverse law $(Q_g^{-1} Q_g f)(y) = f(y)$ on $[g(a), g(b)]$. -/
theorem substInvOp_substOp {g : ℝ → ℝ} {a b y : ℝ} (hg : IsPsiScale g a b)
    (hy : y ∈ Icc (g a) (g b)) (f : ℝ → ℝ) :
    substInvOp g a b (substOp g f) y = f y := by
  rw [substInvOp_apply, substOp_apply, hg.apply_invFun hy]

/-- Right-inverse law $(Q_g Q_g^{-1} f)(x) = f(x)$ on $[a, b]$. -/
theorem substOp_substInvOp {g : ℝ → ℝ} {a b x : ℝ} (hg : IsPsiScale g a b)
    (hx : x ∈ Icc a b) (f : ℝ → ℝ) :
    substOp g (substInvOp g a b f) x = f x := by
  rw [substOp_apply, substInvOp_apply, hg.invFun_apply hx]

/-- Exact characterization of $C_{-1, g}(a, b]$ via $Q_g^{-1}$:
$f \in C_{-1, g}(a, b] \iff Q_g^{-1} f \in C_{-1}(g(a), g(b)]$. -/
theorem memParamLuchkoLeft_iff_substInvOp {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoLeft g a b f ↔ MemLuchkoLeft (g a) (g b) (substInvOp g a b f) := by
  rw [memParamLuchkoLeft_iff_exists_memPsiWeightedContinuousOn hg,
    memLuchkoLeft_iff_exists_memWeightedContinuousOn]
  constructor <;> rintro ⟨μ, hμ, h⟩
  · exact ⟨μ, hμ, (memPsiWeightedContinuousOn_iff_comp_invFun hg).mp h⟩
  · exact ⟨μ, hμ, (memPsiWeightedContinuousOn_iff_comp_invFun hg).mpr h⟩

/-- Exact characterization of $C_{-1, g}[a, b)$ via $Q_g^{-1}$:
$f \in C_{-1, g}[a, b) \iff Q_g^{-1} f \in C_{-1}[g(a), g(b))$. -/
theorem memParamLuchkoRight_iff_substInvOp {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoRight g a b f ↔ MemLuchkoRight (g a) (g b) (substInvOp g a b f) := by
  rw [memLuchkoRight_iff]
  constructor
  · rintro ⟨q, hq, m, hm, hfm⟩
    refine ⟨q, hq, substInvOp g a b m,
      hm.comp hg.continuousOn_invFun (fun y hy ↦ hg.invFun_mem_Icc hy), fun y hy ↦ ?_⟩
    have hy' : IsPsiScale.invFun g a b y ∈ Ico a b := by
      have hmem := hg.invFun_mem_Icc (Ico_subset_Icc_self hy)
      refine ⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩
      intro heq
      have := hg.apply_invFun (Ico_subset_Icc_self hy)
      rw [heq] at this
      exact hy.2.ne this.symm
    rw [substInvOp_apply, substInvOp_apply, hfm _ hy', hg.apply_invFun (Ico_subset_Icc_self hy),
      smul_eq_mul]
  · rintro ⟨q, hq, m, hm, hfm⟩
    refine ⟨q, hq, substOp g m,
      hm.comp hg.continuousOn (fun x hx ↦ hg.image_Icc ▸ mem_image_of_mem g hx), fun x hx ↦ ?_⟩
    have hx' : g x ∈ Ico (g a) (g b) :=
      ⟨hg.strictMonoOn.monotoneOn ⟨le_rfl, hg.lt.le⟩ (Ico_subset_Icc_self hx) hx.1,
        hg.strictMonoOn (Ico_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
    have h := hfm (g x) hx'
    rw [substInvOp_apply, hg.invFun_apply (Ico_subset_Icc_self hx), smul_eq_mul] at h
    exact h

/-- Exact characterization of $C^1_{-1, g}(a, b]$ via $Q_g^{-1}$:
$f \in C^1_{-1, g}(a, b] \iff Q_g^{-1} f \in C^1_{-1}(g(a), g(b)]$. -/
theorem memParamLuchkoC1Left_iff_substInvOp {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoC1Left g a b f ↔ MemLuchkoC1Left (g a) (g b) (substInvOp g a b f) := by
  rw [memLuchkoC1Left_iff]
  have hmaps_inv : MapsTo (IsPsiScale.invFun g a b) (Icc (g a) (g b)) (Icc a b) :=
    fun _ hy ↦ hg.invFun_mem_Icc hy
  have hmaps_g : MapsTo g (Icc a b) (Icc (g a) (g b)) :=
    fun x hx ↦ hg.image_Icc ▸ mem_image_of_mem g hx
  constructor
  · rintro ⟨hcont, hdiff, p, hp, v, hv, hfv⟩
    have hcont' : ContinuousOn (substInvOp g a b f) (Icc (g a) (g b)) :=
      hcont.comp hg.continuousOn_invFun hmaps_inv
    have hderiv_inv : ∀ y ∈ Ioo (g a) (g b),
        HasDerivAt (substInvOp g a b f)
          (deriv f (IsPsiScale.invFun g a b y) * (deriv g (IsPsiScale.invFun g a b y))⁻¹) y :=
      fun y hy ↦ by
        have hy_oo : IsPsiScale.invFun g a b y ∈ Ioo a b :=
          hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy
        exact (hdiff _ hy_oo).hasDerivAt.comp y (hg.hasDerivAt_invFun hy)
    refine ⟨hcont', fun y hy ↦ (hderiv_inv y hy).differentiableAt,
      p, hp, fun y ↦ v (IsPsiScale.invFun g a b y) * (deriv g (IsPsiScale.invFun g a b y))⁻¹,
      (hv.comp hg.continuousOn_invFun hmaps_inv).mul
        ((hg.continuousOn_deriv.comp hg.continuousOn_invFun hmaps_inv).inv₀ fun y hy ↦
          (hg.deriv_pos _ (hg.invFun_mem_Icc hy)).ne'),
      fun y hy ↦ ?_⟩
    have hy_oo : IsPsiScale.invFun g a b y ∈ Ioo a b :=
      hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy
    rw [(hderiv_inv y hy).deriv, hfv _ hy_oo, hg.apply_invFun (Ioo_subset_Icc_self hy), smul_eq_mul]
    ring
  · rintro ⟨hcont, hdiff, p, hp, v, hv, hfv⟩
    have hcont' : ContinuousOn f (Icc a b) :=
      (hcont.comp hg.continuousOn hmaps_g).congr fun x hx ↦ (substOp_substInvOp hg hx f).symm
    have hderiv_f : ∀ x ∈ Ioo a b,
        HasDerivAt f (deriv (substInvOp g a b f) (g x) * deriv g x) x := fun x hx ↦ by
      have hgx : g x ∈ Ioo (g a) (g b) :=
        ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
          hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
      have hd := (hdiff (g x) hgx).hasDerivAt.comp x (hg.hasDerivAt_of_mem_Ioo hx)
      have heq : f =ᶠ[𝓝 x] (substInvOp g a b f ∘ g) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
        exact (substOp_substInvOp hg (Ioo_subset_Icc_self hu) f).symm
      exact hd.congr_of_eventuallyEq heq
    refine ⟨hcont', fun x hx ↦ (hderiv_f x hx).differentiableAt,
      p, hp, fun x ↦ v (g x) * deriv g x,
      (hv.comp hg.continuousOn hmaps_g).mul hg.continuousOn_deriv, fun x hx ↦ ?_⟩
    have hgx : g x ∈ Ioo (g a) (g b) :=
      ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
        hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
    rw [(hderiv_f x hx).deriv, hfv (g x) hgx, smul_eq_mul]; ring

/-- Exact characterization of $C^1_{-1, g}[a, b)$ via $Q_g^{-1}$:
$f \in C^1_{-1, g}[a, b) \iff Q_g^{-1} f \in C^1_{-1}[g(a), g(b))$. -/
theorem memParamLuchkoC1Right_iff_substInvOp {g : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hg : IsPsiScale g a b) :
    MemParamLuchkoC1Right g a b f ↔ MemLuchkoC1Right (g a) (g b) (substInvOp g a b f) := by
  rw [memLuchkoC1Right_iff]
  have hmaps_inv : MapsTo (IsPsiScale.invFun g a b) (Icc (g a) (g b)) (Icc a b) :=
    fun _ hy ↦ hg.invFun_mem_Icc hy
  have hmaps_g : MapsTo g (Icc a b) (Icc (g a) (g b)) :=
    fun x hx ↦ hg.image_Icc ▸ mem_image_of_mem g hx
  constructor
  · rintro ⟨hcont, hdiff, q, hq, v, hv, hfv⟩
    have hcont' : ContinuousOn (substInvOp g a b f) (Icc (g a) (g b)) :=
      hcont.comp hg.continuousOn_invFun hmaps_inv
    have hderiv_inv : ∀ y ∈ Ioo (g a) (g b),
        HasDerivAt (substInvOp g a b f)
          (deriv f (IsPsiScale.invFun g a b y) * (deriv g (IsPsiScale.invFun g a b y))⁻¹) y :=
      fun y hy ↦ by
        have hy_oo : IsPsiScale.invFun g a b y ∈ Ioo a b :=
          hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy
        exact (hdiff _ hy_oo).hasDerivAt.comp y (hg.hasDerivAt_invFun hy)
    refine ⟨hcont', fun y hy ↦ (hderiv_inv y hy).differentiableAt,
      q, hq, fun y ↦ v (IsPsiScale.invFun g a b y) * (deriv g (IsPsiScale.invFun g a b y))⁻¹,
      (hv.comp hg.continuousOn_invFun hmaps_inv).mul
        ((hg.continuousOn_deriv.comp hg.continuousOn_invFun hmaps_inv).inv₀ fun y hy ↦
          (hg.deriv_pos _ (hg.invFun_mem_Icc hy)).ne'),
      fun y hy ↦ ?_⟩
    have hy_oo : IsPsiScale.invFun g a b y ∈ Ioo a b :=
      hg.invFun_mem_Ioo ⟨hg.lt.le, le_rfl⟩ hy
    rw [(hderiv_inv y hy).deriv, hfv _ hy_oo, hg.apply_invFun (Ioo_subset_Icc_self hy), smul_eq_mul]
    ring
  · rintro ⟨hcont, hdiff, q, hq, v, hv, hfv⟩
    have hcont' : ContinuousOn f (Icc a b) :=
      (hcont.comp hg.continuousOn hmaps_g).congr fun x hx ↦ (substOp_substInvOp hg hx f).symm
    have hderiv_f : ∀ x ∈ Ioo a b,
        HasDerivAt f (deriv (substInvOp g a b f) (g x) * deriv g x) x := fun x hx ↦ by
      have hgx : g x ∈ Ioo (g a) (g b) :=
        ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
          hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
      have hd := (hdiff (g x) hgx).hasDerivAt.comp x (hg.hasDerivAt_of_mem_Ioo hx)
      have heq : f =ᶠ[𝓝 x] (substInvOp g a b f ∘ g) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
        exact (substOp_substInvOp hg (Ioo_subset_Icc_self hu) f).symm
      exact hd.congr_of_eventuallyEq heq
    refine ⟨hcont', fun x hx ↦ (hderiv_f x hx).differentiableAt,
      q, hq, fun x ↦ v (g x) * deriv g x,
      (hv.comp hg.continuousOn hmaps_g).mul hg.continuousOn_deriv, fun x hx ↦ ?_⟩
    have hgx : g x ∈ Ioo (g a) (g b) :=
      ⟨hg.strictMonoOn ⟨le_rfl, hg.lt.le⟩ (Ioo_subset_Icc_self hx) hx.1,
        hg.strictMonoOn (Ioo_subset_Icc_self hx) ⟨hg.lt.le, le_rfl⟩ hx.2⟩
    rw [(hderiv_f x hx).deriv, hfv (g x) hgx, smul_eq_mul]; ring

/-- **Proposition 1**:
for an increasing $C^1$ scale $g$ on $[a, b]$, $u \in (a, b)$, and $F$ differentiable at $g(u)$,
$\frac{1}{g'(u)} \frac{\mathrm{d}}{\mathrm{d}u} (Q_g F)(u) = (Q_g F')(u)$. -/
theorem paramDeriv_substOp_eq_substOp_deriv {g F : ℝ → ℝ} {a b u : ℝ}
    (hg : IsPsiScale g a b) (hu : u ∈ Ioo a b) (hF : DifferentiableAt ℝ F (g u)) :
    (deriv g u)⁻¹ * deriv (substOp g F) u = substOp g (deriv F) u := by
  have hd : HasDerivAt (substOp g F) (deriv F (g u) * deriv g u) u :=
    hF.hasDerivAt.comp u (hg.hasDerivAt_of_mem_Ioo hu)
  have hpos : deriv g u ≠ 0 := (hg.deriv_pos u (Ioo_subset_Icc_self hu)).ne'
  rw [hd.deriv, substOp_apply]
  field_simp [hpos]

end Substitution

/-! ### Section 3.1: Parametric General Fractional Operators -/

section ParametricOperators

/-- Left-sided parametric general fractional integral of $f$ with respect to $g$ (Definition 4):
$(I_{a+, g}^{(M)} f)(x) = \int_a^x M(g(x) - g(u))\,f(u)\,g'(u)\,\mathrm{d}u$. -/
noncomputable def paramLeftGFI (M : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in a..x, M (g x - g u) * f u * deriv g u

lemma paramLeftGFI_def (M : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) :
    paramLeftGFI M a g f = fun x ↦ ∫ u in a..x, M (g x - g u) * f u * deriv g u := by
  ext x; rw [paramLeftGFI]

@[simp, grind =] theorem paramLeftGFI_apply (M : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramLeftGFI M a g f x = ∫ u in a..x, M (g x - g u) * f u * deriv g u := by
  rw [paramLeftGFI]

@[grind =] theorem paramLeftGFI_same (M : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) :
    paramLeftGFI M a g f a = 0 := by simp

/-- Right-sided parametric general fractional integral of $f$ with respect to $g$ (Definition 5):
$(I_{b-, g}^{(M)} f)(x) = \int_x^b M(g(u) - g(x))\,f(u)\,g'(u)\,\mathrm{d}u$. -/
noncomputable def paramRightGFI (M : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in x..b, M (g u - g x) * f u * deriv g u

lemma paramRightGFI_def (M : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) :
    paramRightGFI M b g f = fun x ↦ ∫ u in x..b, M (g u - g x) * f u * deriv g u := by
  ext x; rw [paramRightGFI]

@[simp, grind =] theorem paramRightGFI_apply (M : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramRightGFI M b g f x = ∫ u in x..b, M (g u - g x) * f u * deriv g u := by
  rw [paramRightGFI]

@[grind =] theorem paramRightGFI_same (M : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) :
    paramRightGFI M b g f b = 0 := by simp

/-- Left-sided parametric Riemann–Liouville GFD (Definition 6):
$(D_{a+, g}^{(K)} f)(x) = \frac{1}{g'(x)} \frac{\mathrm{d}}{\mathrm{d}x}
(I_{a+, g}^{(K)} f)(x)$. -/
noncomputable def paramLeftGFDRL (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv g x)⁻¹ * deriv (paramLeftGFI K a g f) x

lemma paramLeftGFDRL_def (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) :
    paramLeftGFDRL K a g f = fun x ↦ (deriv g x)⁻¹ * deriv (paramLeftGFI K a g f) x := by
  ext x; rw [paramLeftGFDRL]

@[simp, grind =] theorem paramLeftGFDRL_apply (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramLeftGFDRL K a g f x = (deriv g x)⁻¹ * deriv (paramLeftGFI K a g f) x := by
  rw [paramLeftGFDRL]

/-- Right-sided parametric Riemann–Liouville GFD (Definition 6):
$(D_{b-, g}^{(K)} f)(x) = -\frac{1}{g'(x)} \frac{\mathrm{d}}{\mathrm{d}x}
(I_{b-, g}^{(K)} f)(x)$. -/
noncomputable def paramRightGFDRL (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv g x)⁻¹ * deriv (paramRightGFI K b g f) x

lemma paramRightGFDRL_def (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) :
    paramRightGFDRL K b g f = fun x ↦ -(deriv g x)⁻¹ * deriv (paramRightGFI K b g f) x := by
  ext x; rw [paramRightGFDRL]

@[simp, grind =] theorem paramRightGFDRL_apply (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramRightGFDRL K b g f x = -(deriv g x)⁻¹ * deriv (paramRightGFI K b g f) x := by
  rw [paramRightGFDRL]

/-- Left-sided parametric Caputo GFD (Definition 7):
$(D_{a+, g}^{(K),*} f)(x) = \int_a^x K(g(x) - g(u))\,f'(u)\,\mathrm{d}u$. -/
noncomputable def paramLeftGFDCaputo (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in a..x, K (g x - g u) * deriv f u

lemma paramLeftGFDCaputo_def (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) :
    paramLeftGFDCaputo K a g f = fun x ↦ ∫ u in a..x, K (g x - g u) * deriv f u := by
  ext x; rw [paramLeftGFDCaputo]

@[simp, grind =] theorem paramLeftGFDCaputo_apply (K : ℝ → ℝ) (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramLeftGFDCaputo K a g f x = ∫ u in a..x, K (g x - g u) * deriv f u := by
  rw [paramLeftGFDCaputo]

/-- Right-sided parametric Caputo GFD (Definition 7):
$(D_{b-, g}^{(K),*} f)(x) = -\int_x^b K(g(u) - g(x))\,f'(u)\,\mathrm{d}u$. -/
noncomputable def paramRightGFDCaputo (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ u in x..b, K (g u - g x) * deriv f u

lemma paramRightGFDCaputo_def (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) :
    paramRightGFDCaputo K b g f = fun x ↦ -∫ u in x..b, K (g u - g x) * deriv f u := by
  ext x; rw [paramRightGFDCaputo]

@[simp, grind =] theorem paramRightGFDCaputo_apply (K : ℝ → ℝ) (b : ℝ) (g f : ℝ → ℝ) (x : ℝ) :
    paramRightGFDCaputo K b g f x = -∫ u in x..b, K (g u - g x) * deriv f u := by
  rw [paramRightGFDCaputo]

/-- Representation of the left-sided parametric Caputo GFD via the parametric GFI
(Section 3.1, L658–660):
$(D_{a+, g}^{(K),*} f)(x) = (I_{a+, g}^{(K)} (u \mapsto (g'(u))^{-1} f'(u)))(x)$. -/
theorem paramLeftGFDCaputo_eq_paramLeftGFI {K g f : ℝ → ℝ} {a b x : ℝ}
    (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    paramLeftGFDCaputo K a g f x =
      paramLeftGFI K a g (fun u ↦ (deriv g u)⁻¹ * deriv f u) x := by
  rw [paramLeftGFDCaputo_apply, paramLeftGFI_apply,
    intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hpos : deriv g u ≠ 0 := (hg.deriv_pos u ⟨hu.1.le, hu.2.le.trans hx.2⟩).ne'
  field_simp [hpos]

/-- Representation of the right-sided parametric Caputo GFD via the parametric GFI
(Section 3.1, L663–665):
$(D_{b-, g}^{(K),*} f)(x) = -(I_{b-, g}^{(K)} (u \mapsto (g'(u))^{-1} f'(u)))(x)$. -/
theorem paramRightGFDCaputo_eq_paramRightGFI {K g f : ℝ → ℝ} {a b x : ℝ}
    (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    paramRightGFDCaputo K b g f x =
      -paramRightGFI K b g (fun u ↦ (deriv g u)⁻¹ * deriv f u) x := by
  rw [paramRightGFDCaputo_apply, paramRightGFI_apply,
    intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hpos : deriv g u ≠ 0 := (hg.deriv_pos u ⟨hx.1.trans hu.1.le, hu.2.le⟩).ne'
  field_simp [hpos]

end ParametricOperators

/-! ### Section 3.2: Special Cases of Parametric GF Operators -/

section SpecialCases

/-- Example A (left-sided): for $g = \mathrm{id}$, `paramLeftGFDRL` reduces to `leftGFDRL`. -/
theorem paramLeftGFDRL_id (K : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    paramLeftGFDRL K a id f x = leftGFDRL K a f x := by
  have hI : paramLeftGFI K a id f = leftGFI K a f := by
    ext y; simp [paramLeftGFI_apply, leftGFI_apply]
  rw [paramLeftGFDRL_apply, leftGFDRL_apply, hI, deriv_id, inv_one, one_mul]

/-- Example A (right-sided): for $g = \mathrm{id}$, `paramRightGFDRL` reduces to `rightGFDRL`. -/
theorem paramRightGFDRL_id (K : ℝ → ℝ) (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    paramRightGFDRL K b id f x = rightGFDRL K b f x := by
  have hI : paramRightGFI K b id f = rightGFI K b f := by
    ext y; simp [paramRightGFI_apply, rightGFI_apply]
  rw [paramRightGFDRL_apply, rightGFDRL_apply, hI, deriv_id, inv_one, neg_one_mul]

/-- Example B (integral bridge): for the power-law kernel $M(t) = h_\alpha(t)$ ($\lambda = 1$)
and $a \le x$, `paramLeftGFI` coincides with `MeasureTheory.psiRiemannLiouvilleIntegral`. -/
theorem paramLeftGFI_powerKernel_eq_psiRiemannLiouvilleIntegral {α a x : ℝ} (hax : a ≤ x)
    (g f : ℝ → ℝ) :
    paramLeftGFI (soninPowerKernel α 1) a g f x = psiRiemannLiouvilleIntegral g α a f x := by
  rw [paramLeftGFI_apply, psiRiemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hax,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  simp only [soninPowerKernel_apply, one_mul, smul_eq_mul]
  ring

/-- Example B (Caputo bridge): for $0 < \alpha < 1$, $K(t) = h_{1-\alpha}(t)$,
$g \in \mathrm{IsPsiScale}(a, b)$, and $x \in [a, b]$, `paramLeftGFDCaputo` coincides with
canonical `MeasureTheory.psiCaputoDeriv`. -/
theorem paramLeftGFDCaputo_powerKernel_eq_psiCaputoDeriv {α a b x : ℝ} {g f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hg : IsPsiScale g a b) (hx : x ∈ Icc a b) :
    paramLeftGFDCaputo (soninPowerKernel (1 - α) 1) a g f x = psiCaputoDeriv α a g f x := by
  rw [psiCaputoDeriv_of_mem_Ioo_zero_one hα0 hα1, paramLeftGFDCaputo_eq_paramLeftGFI hg hx,
    paramLeftGFI_powerKernel_eq_psiRiemannLiouvilleIntegral hx.1]
  refine psiRiemannLiouvilleIntegral_congr fun u _ ↦ ?_
  rw [psiDeriv_def, smul_eq_mul]

/-- Example C (Hadamard logarithmic scale): for $0 < a < b$, $g(x) = \ln(x / a)$ satisfies
`MeasureTheory.IsPsiScale`. -/
theorem isPsiScale_hadamardLog {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsPsiScale (fun x ↦ Real.log (x / a)) a b := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun x ↦ Real.log (x / a)) t⁻¹ t := fun t ht ↦ by
    have ht0 : 0 < t := ha.trans_le ht.1
    have h1 : HasDerivAt (fun x : ℝ ↦ x / a) (1 / a) t := (hasDerivAt_id t).div_const a
    have h2 : HasDerivAt (fun x ↦ Real.log (x / a)) ((1 / a) / (t / a)) t :=
      h1.log (div_pos ht0 ha).ne'
    have hEq : (1 / a) / (t / a) = t⁻¹ := by field_simp [ha.ne', ht0.ne']
    exact hEq ▸ h2
  refine IsPsiScale.of_hasDerivAt hab (fun t ht ↦ (hd t ht).differentiableAt) ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc a b) :=
      continuousOn_id.inv₀ fun t ht ↦ (ha.trans_le ht.1).ne'
    exact hc.congr fun t ht ↦ (hd t ht).deriv
  · intro t ht
    rw [(hd t ht).deriv]
    exact inv_pos.mpr (ha.trans_le ht.1)

/-- Example D (Erdélyi–Kober power scale): for $0 < a < b$ and $\sigma > 0$,
$g(x) = x^\sigma$ satisfies `MeasureTheory.IsPsiScale`. -/
theorem isPsiScale_erdelyiKoberPower {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hab : a < b) :
    IsPsiScale (fun x ↦ x ^ σ) a b := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun x : ℝ ↦ x ^ σ) (σ * t ^ (σ - 1)) t := fun t ht ↦ by
    have ht0 : 0 < t := ha.trans_le ht.1
    simpa using (hasDerivAt_id t).rpow_const (Or.inl ht0.ne')
  refine IsPsiScale.of_hasDerivAt hab (fun t ht ↦ (hd t ht).differentiableAt) ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ ↦ σ * t ^ (σ - 1)) (Icc a b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (ha.trans_le ht.1).ne')
    exact hc.congr fun t ht ↦ (hd t ht).deriv
  · intro t ht
    rw [(hd t ht).deriv]
    exact mul_pos hσ (Real.rpow_pos_of_pos (ha.trans_le ht.1) _)

/-- Left-sided finite-interval Erdélyi–Kober fractional integral (Kilbas–Srivastava–Trujillo
2006, §2.6):
$({}^{EK}I^{\alpha}_{a+, \sigma, \eta} f)(x) =
\frac{\sigma\, x^{-\sigma(\alpha + \eta)}}{\Gamma(\alpha)}
\int_a^x \frac{u^{\sigma(\eta + 1) - 1} f(u)}{(x^\sigma - u^\sigma)^{1 - \alpha}}\,\mathrm{d}u$. -/
noncomputable def erdelyiKoberLeftIntegral (α a σ η : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ * x ^ (-σ * (α + η)) / Real.Gamma α *
    ∫ u in a..x, (x ^ σ - u ^ σ) ^ (α - 1) * u ^ (σ * (η + 1) - 1) * f u

lemma erdelyiKoberLeftIntegral_def (α a σ η : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    erdelyiKoberLeftIntegral α a σ η f x =
      σ * x ^ (-σ * (α + η)) / Real.Gamma α *
        ∫ u in a..x, (x ^ σ - u ^ σ) ^ (α - 1) * u ^ (σ * (η + 1) - 1) * f u := by
  rw [erdelyiKoberLeftIntegral]

/-- Left-sided finite-interval Erdélyi–Kober fractional derivative (Section 3.2, Example D,
L748–750):
$({}^{EK}D^{\alpha}_{a+, \sigma, \eta} f)(x) =
x^{-\sigma \eta} \frac{x^{1 - \sigma}}{\sigma} \frac{\mathrm{d}}{\mathrm{d}x}
\Bigl(x^{\sigma(\eta + 1)} ({}^{EK}I^{1 - \alpha}_{a+, \sigma, \eta + \alpha} f)(x)\Bigr)$. -/
noncomputable def erdelyiKoberLeftDeriv (α a σ η : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ (-σ * η) * ((σ * x ^ (σ - 1))⁻¹ *
    deriv (fun t ↦ t ^ (σ * (η + 1)) * erdelyiKoberLeftIntegral (1 - α) a σ (η + α) f t) x)

lemma erdelyiKoberLeftDeriv_def (α a σ η : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    erdelyiKoberLeftDeriv α a σ η f x =
      x ^ (-σ * η) * ((σ * x ^ (σ - 1))⁻¹ *
        deriv (fun t ↦
          t ^ (σ * (η + 1)) * erdelyiKoberLeftIntegral (1 - α) a σ (η + α) f t) x) := by
  rw [erdelyiKoberLeftDeriv]

/-- **Section 3.2, Example D** (integral identity, L742–746): for $0 < a \le x$,
$({}^{EK}I^{\alpha}_{a+, \sigma, \eta} f)(x) =
x^{-\sigma(\alpha + \eta)} (I^{(\alpha)}_{a+, x^\sigma} (u \mapsto u^{\sigma \eta} f(u)))(x)$. -/
theorem erdelyiKoberLeftIntegral_eq_paramLeftGFI {α a σ η x : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (f : ℝ → ℝ) :
    erdelyiKoberLeftIntegral α a σ η f x =
      x ^ (-σ * (α + η)) *
        paramLeftGFI (soninPowerKernel α 1) a (fun u ↦ u ^ σ) (fun u ↦ u ^ (σ * η) * f u) x := by
  rw [erdelyiKoberLeftIntegral_def, paramLeftGFI_apply,
    intervalIntegral.integral_of_le hax, intervalIntegral.integral_of_le hax,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn
      (fun u ↦ soninPowerKernel α 1 (x ^ σ - u ^ σ) * (u ^ (σ * η) * f u) *
        deriv (fun t : ℝ ↦ t ^ σ) u)
      (fun u ↦ (σ / Real.Gamma α) *
        ((x ^ σ - u ^ σ) ^ (α - 1) * u ^ (σ * (η + 1) - 1) * f u)) (Ioo a x) := fun u hu ↦ by
    have hu0 : 0 < u := ha.trans hu.1
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ σ) (σ * u ^ (σ - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (Or.inl hu0.ne')
    dsimp only
    rw [hd.deriv, soninPowerKernel_apply, one_mul]
    have hpow : u ^ (σ * η) * u ^ (σ - 1) = u ^ (σ * (η + 1) - 1) := by
      rw [← Real.rpow_add hu0]
      congr 1; ring
    calc ((x ^ σ - u ^ σ) ^ (α - 1) / Real.Gamma α) * (u ^ (σ * η) * f u) *
          (σ * u ^ (σ - 1))
        = (σ / Real.Gamma α) *
            ((x ^ σ - u ^ σ) ^ (α - 1) * (u ^ (σ * η) * u ^ (σ - 1)) * f u) := by ring
      _ = (σ / Real.Gamma α) *
            ((x ^ σ - u ^ σ) ^ (α - 1) * u ^ (σ * (η + 1) - 1) * f u) := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
  ring

/-- **Section 3.2, Example D** (derivative identity, L747–751): for $0 < a < x$,
$({}^{EK}D^{\alpha}_{a+, \sigma, \eta} f)(x) =
x^{-\sigma \eta} (D^{(h_{1-\alpha})}_{a+, x^\sigma}
(u \mapsto u^{\sigma(\alpha + \eta)} f(u)))(x)$. -/
theorem erdelyiKoberLeftDeriv_eq_paramLeftGFDRL {α a σ η x : ℝ} (ha : 0 < a) (hax : a < x)
    (f : ℝ → ℝ) :
    erdelyiKoberLeftDeriv α a σ η f x =
      x ^ (-σ * η) *
        paramLeftGFDRL (soninPowerKernel (1 - α) 1) a (fun u ↦ u ^ σ)
          (fun u ↦ u ^ (σ * (α + η)) * f u) x := by
  have hx0 : 0 < x := ha.trans hax
  have hd_g : HasDerivAt (fun t : ℝ ↦ t ^ σ) (σ * x ^ (σ - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx0.ne')
  have hev : (fun t ↦ t ^ (σ * (η + 1)) * erdelyiKoberLeftIntegral (1 - α) a σ (η + α) f t) =ᶠ[𝓝 x]
      paramLeftGFI (soninPowerKernel (1 - α) 1) a (fun u ↦ u ^ σ)
        (fun u ↦ u ^ (σ * (α + η)) * f u) := by
    filter_upwards [Ioi_mem_nhds hax] with t ht
    have ht0 : 0 < t := ha.trans ht
    rw [erdelyiKoberLeftIntegral_eq_paramLeftGFI ha ht.le f, ← mul_assoc,
      ← Real.rpow_add ht0]
    have hexp : σ * (η + 1) + -σ * (1 - α + (η + α)) = 0 := by ring
    have hη : σ * (η + α) = σ * (α + η) := by ring
    rw [hexp, Real.rpow_zero, one_mul, hη]
  rw [erdelyiKoberLeftDeriv_def, paramLeftGFDRL_apply, hd_g.deriv, hev.deriv_eq]

end SpecialCases

end Papers.arxiv_2509_12218
