module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Comparing
   privacy notions for protection against reconstruction attacks in machine learning",
   arXiv:2502.04045 (v1), https://arxiv.org/abs/2502.04045. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04045.PrivacyAccounting
public import PaperLib.InformationTheory.DifferentialPrivacy.RenyiPrivacy

import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Privacy Accounting: Second Approach (Subsampled RDP, CGF Interpolation, and Composition)

Formalization of Section 3.1.2 (Second Approach) of `arXiv:2502.04045v1` under standard Lean
axioms, built on `Papers.arxiv_2502_04045.PrivacyAccounting` and
`PaperLib.InformationTheory.DifferentialPrivacy.{Renyi,RenyiPrivacy}`:

- **Repaired Zhu--Wang integer-order Poisson-subsampled RDP bound** (Theorem 3, Section 3.1.2):
  `secondApproach_subsampledRDP`, mechanism-level `secondApproach_subsampledRDP_mech`, and the
  genuine-carrier counterexample `counterexample_paperZhuWang_div_alpha` refuting the printed $1 /
  \alpha$ prefactor (`paperSubsampledRenyiUpper`).
- **KL divergence contraction at $\alpha = 1$**: `secondApproach_klSubsampling`.
- **Repaired Wang--Balle--Kasiviswanathan CGF convexity interpolation**: `cgfInterpolatedTau`,
  `secondApproach_cgfInterpolation` ($\alpha \ge 2$), `secondApproach_cgfInterpolation_Ioo`
  ($1 < \alpha < 2$), and the $3$-$4$-$5$ Pythagorean subsampled Bernoulli counterexample
  `counterexample_paperLinearInterp_nonInteger` refuting unweighted linear interpolation
  (`paperLinearInterpolatedTau`).
- **$N$-epoch RDP composition (adaptive and non-adaptive) and end-to-end target-$\delta$
  accounting**: `secondApproach_rdpComposition_adaptiveKernel`,
  `secondApproach_rdpComposition_adaptive`, `secondApproach_rdpComposition_adaptiveTranscript`,
  `secondApproach_rdpComposition`, `secondApproach_endToEnd_targetDelta`, and the direct VMF
  mechanism specialization `vmfMechMeasure_secondApproach_endToEnd`.

## Main declarations

- `Papers.arxiv_2502_04045.secondApproach_subsampledRDP`
- `Papers.arxiv_2502_04045.secondApproach_subsampledRDP_mech`
- `Papers.arxiv_2502_04045.paperSubsampledRenyiUpper`
- `Papers.arxiv_2502_04045.counterexample_paperZhuWang_div_alpha`
- `Papers.arxiv_2502_04045.secondApproach_klSubsampling`
- `Papers.arxiv_2502_04045.cgfInterpolatedTau`
- `Papers.arxiv_2502_04045.secondApproach_cgfInterpolation`
- `Papers.arxiv_2502_04045.secondApproach_cgfInterpolation_Ioo`
- `Papers.arxiv_2502_04045.paperLinearInterpolatedTau`
- `Papers.arxiv_2502_04045.counterexample_paperLinearInterp_nonInteger`
- `Papers.arxiv_2502_04045.secondApproach_rdpComposition`
- `Papers.arxiv_2502_04045.secondApproach_rdpComposition_adaptiveKernel`
- `Papers.arxiv_2502_04045.secondApproach_rdpComposition_adaptive`
- `Papers.arxiv_2502_04045.secondApproach_rdpComposition_adaptiveTranscript`
- `Papers.arxiv_2502_04045.secondApproach_endToEnd_targetDelta`
- `Papers.arxiv_2502_04045.vmfMechMeasure_secondApproach_endToEnd`

## Source correspondence

- Section 3.1.2 (Second Approach) and Theorem 3: `secondApproach_subsampledRDP`,
  `secondApproach_subsampledRDP_mech`, `counterexample_paperZhuWang_div_alpha`,
  `secondApproach_klSubsampling`, `secondApproach_cgfInterpolation`,
  `secondApproach_cgfInterpolation_Ioo`, `counterexample_paperLinearInterp_nonInteger`,
  `secondApproach_rdpComposition`, `secondApproach_rdpComposition_adaptiveKernel`,
  `secondApproach_rdpComposition_adaptive`, `secondApproach_rdpComposition_adaptiveTranscript`,
  `secondApproach_endToEnd_targetDelta`, `vmfMechMeasure_secondApproach_endToEnd`.

## Formalization notes

Two compiled statements in Section 3.1.2 of `arXiv:2502.04045v1` are mathematically false as
printed and are refuted here by genuine-carrier counterexamples alongside their sharp repairs:

1. **Zhu--Wang subsampled RDP (Section 3.1.2, Theorem 3)**: `paperSubsampledRenyiUpper` uses
   prefactor $1/\alpha$ instead of $1/(\alpha - 1)$; refuted on a binary Bernoulli mechanism at
   $\alpha = 2$, $\gamma = 1/2$ in `counterexample_paperZhuWang_div_alpha` and repaired in
   `secondApproach_subsampledRDP` and `secondApproach_subsampledRDP_mech`.
2. **Non-integer $\alpha$ RDP interpolation (Section 3.1.2)**: `paperLinearInterpolatedTau` omits
   the CGF weights $(\lfloor\alpha\rfloor - 1)/(\alpha - 1)$ and
   $\lfloor\alpha\rfloor/(\alpha - 1)$; refuted on a $3$-$4$-$5$ Pythagorean subsampled Bernoulli
   mechanism at $\alpha = 5/2$ in `counterexample_paperLinearInterp_nonInteger` and repaired in
   `secondApproach_cgfInterpolation` and `secondApproach_cgfInterpolation_Ioo`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_04045

section SecondApproach

private lemma subsampledRenyiUpper_nonneg {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ} (hτ : ∀ ℓ ∈ Finset.Icc 2 α, 0 ≤ τ ℓ) :
    0 ≤ InformationTheory.subsampledRenyiUpper γ α τ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.2 hγ.2
  have hbin : ∑ ℓ ∈ Finset.range (α + 1),
      (Nat.choose α ℓ : ℝ) * γ ^ ℓ * (1 - γ) ^ (α - ℓ) = 1 := by
    calc ∑ ℓ ∈ Finset.range (α + 1), (Nat.choose α ℓ : ℝ) * γ ^ ℓ * (1 - γ) ^ (α - ℓ)
        = ∑ ℓ ∈ Finset.range (α + 1), γ ^ ℓ * (1 - γ) ^ (α - ℓ) * (Nat.choose α ℓ : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (γ + (1 - γ)) ^ α := (add_pow γ (1 - γ) α).symm
      _ = 1 := by simp
  have hsplit : Finset.range (α + 1) = Finset.range 3 ∪ Finset.Icc 3 α := by
    ext ℓ; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range 3) (Finset.Icc 3 α) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hbin
  have h01 : (Nat.choose α 0 : ℝ) * γ ^ 0 * (1 - γ) ^ (α - 0) +
      (Nat.choose α 1 : ℝ) * γ ^ 1 * (1 - γ) ^ (α - 1) =
      (1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) := by
    have hpow : (1 - γ) ^ α = (1 - γ) ^ (α - 1) * (1 - γ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
      Nat.choose_one_right, pow_one, hpow]
    ring
  have h2 : (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) ≤
      (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) := by
    refine le_mul_of_one_le_right ?_ (Real.one_le_exp (hτ 2 (Finset.mem_Icc.2 ⟨le_rfl, hα⟩)))
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ.1 2)) (pow_nonneg h1γ _)
  have h3 : ∑ ℓ ∈ Finset.Icc 3 α, (Nat.choose α ℓ : ℝ) * γ ^ ℓ * (1 - γ) ^ (α - ℓ) ≤
      3 * ∑ ℓ ∈ Finset.Icc 3 α, (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ *
        Real.exp (((ℓ : ℝ) - 1) * τ ℓ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
    have hℓ_mem : ℓ ∈ Finset.Icc 2 α := Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hℓ).2⟩
    have hwt : 0 ≤ (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1γ _)) (pow_nonneg hγ.1 _)
    have hℓ1 : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
      linarith
    have hexp : 1 ≤ Real.exp (((ℓ : ℝ) - 1) * τ ℓ) :=
      Real.one_le_exp (mul_nonneg hℓ1 (hτ ℓ hℓ_mem))
    have h1x : (Nat.choose α ℓ : ℝ) * γ ^ ℓ * (1 - γ) ^ (α - ℓ) =
        (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ := by ring
    have hle1 : (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ ≤
        (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ * Real.exp (((ℓ : ℝ) - 1) * τ ℓ) :=
      le_mul_of_one_le_right hwt hexp
    have hnn : 0 ≤ (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ *
        Real.exp (((ℓ : ℝ) - 1) * τ ℓ) :=
      mul_nonneg hwt (Real.exp_pos _).le
    rw [h1x]
    linarith
  have hlog : 0 ≤ Real.log ((1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) +
      (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) +
      3 * ∑ ℓ ∈ Finset.Icc 3 α, (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ *
        Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) := by
    refine Real.log_nonneg ?_
    linarith
  rw [InformationTheory.subsampledRenyiUpper_apply]
  have hα1 : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  exact mul_nonneg (one_div_nonneg.2 hα1.le) hlog

/-- **Repaired Zhu--Wang integer-order subsampled RDP bound** (Zhu--Wang, 2019, Theorem 5):
for probability measures $P, Q$, subsampling probability $\gamma \in [0, 1]$, and integer order
$\alpha \ge 2$, the Poisson-subsampled mixture $M_\gamma = (1 - \gamma) Q + \gamma P$ satisfies
both $D_\alpha(M_\gamma \Vert Q) \le \mathrm{subsampledRenyiUpper}(\gamma, \alpha, \tau)$ and
$D_\alpha(Q \Vert M_\gamma) \le \mathrm{subsampledRenyiUpper}(\gamma, \alpha, \tau)$ with the
correct prefactor $1 / (\alpha - 1)$. -/
theorem secondApproach_subsampledRDP {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hτ : ∀ ℓ ∈ Finset.Icc 2 α, 0 ≤ τ ℓ ∧
      InformationTheory.renyiDiv (ℓ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ℓ) ∧
      InformationTheory.renyiDiv (ℓ : ℝ≥0∞) Q P ≤ ENNReal.ofReal (τ ℓ)) :
    InformationTheory.renyiDiv (α : ℝ≥0∞)
        (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) Q ≤
          ENNReal.ofReal (InformationTheory.subsampledRenyiUpper γ α τ) ∧
      InformationTheory.renyiDiv (α : ℝ≥0∞) Q
        (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) ≤
          ENNReal.ofReal (InformationTheory.subsampledRenyiUpper γ α τ) :=
  InformationTheory.renyiDiv_mixture_le_subsampledRenyiUpper hγ hα hτ

/-- **Mechanism-level Zhu--Wang integer-order subsampled RDP bound**: if a probability mechanism
$M : X \to \mathrm{Measure}\,Y$ under a symmetric adjacency relation satisfies $(\ell, \tau(\ell))$-
RDP for all integers $2 \le \ell \le \alpha$, then for any adjacent pair $x \sim x'$, its $\gamma$-
Poisson-subsampled mechanism satisfies $(\alpha, \mathrm{subsampledRenyiUpper}(\gamma, \alpha,
\tau))$-RDP. -/
theorem secondApproach_subsampledRDP_mech {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {α : ℕ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hRDP : ∀ ℓ ∈ Finset.Icc 2 α, isRenyiDP Adj M ℓ (τ ℓ))
    {x x' : X} (hAdj : Adj x x') :
    isRenyiDP (· ≠ ·)
      (fun b : Bool ↦ if b then ENNReal.ofReal (1 - γ) • M x' + ENNReal.ofReal γ • M x else M x')
      (α : ℝ) (InformationTheory.subsampledRenyiUpper γ α τ) := by
  have hτ : ∀ ℓ ∈ Finset.Icc 2 α, 0 ≤ τ ℓ ∧
      InformationTheory.renyiDiv (ℓ : ℝ≥0∞) (M x) (M x') ≤ ENNReal.ofReal (τ ℓ) ∧
      InformationTheory.renyiDiv (ℓ : ℝ≥0∞) (M x') (M x) ≤ ENNReal.ofReal (τ ℓ) := fun ℓ hℓ ↦ by
    obtain ⟨_, hτnn, hbound⟩ := (isRenyiDP_iff Adj M ℓ (τ ℓ)).1 (hRDP ℓ hℓ)
    refine ⟨hτnn, ?_, ?_⟩
    · simpa [ENNReal.ofReal_natCast] using hbound hAdj
    · simpa [ENNReal.ofReal_natCast] using hbound (hSymm.symm _ _ hAdj)
  have hsub := secondApproach_subsampledRDP hγ hα hτ
  have hα1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (show 1 < α by omega)
  have hU : 0 ≤ InformationTheory.subsampledRenyiUpper γ α τ :=
    subsampledRenyiUpper_nonneg hγ hα fun ℓ hℓ ↦ (hτ ℓ hℓ).1
  rw [isRenyiDP_iff]
  refine ⟨hα1, hU, fun b₁ b₂ hb ↦ ?_⟩
  cases b₁ <;> cases b₂ <;> simp at hb
  · simpa [ENNReal.ofReal_natCast] using hsub.2
  · simpa [ENNReal.ofReal_natCast] using hsub.1

/-- **Erroneous Zhu--Wang subsampled RDP formula printed in Section 3.1.2 of
`arXiv:2502.04045v1`**: uses prefactor $1 / \alpha$ instead of $1 / (\alpha - 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def paperSubsampledRenyiUpper (γ : ℝ) (α : ℕ) (τ : ℕ → ℝ) : ℝ :=
  (1 / (α : ℝ)) * Real.log ((1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) +
    (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) +
    3 * ∑ ℓ ∈ Finset.Icc 3 α,
      (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ * Real.exp (((ℓ : ℝ) - 1) * τ ℓ))

lemma paperSubsampledRenyiUpper_def :
    paperSubsampledRenyiUpper = fun (γ : ℝ) (α : ℕ) (τ : ℕ → ℝ) ↦
      (1 / (α : ℝ)) * Real.log ((1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) +
        (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) +
        3 * ∑ ℓ ∈ Finset.Icc 3 α,
          (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ *
            Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) := by rfl

@[simp, grind =]
lemma paperSubsampledRenyiUpper_apply (γ : ℝ) (α : ℕ) (τ : ℕ → ℝ) :
    paperSubsampledRenyiUpper γ α τ =
      (1 / (α : ℝ)) * Real.log ((1 - γ) ^ (α - 1) * ((α : ℝ) * γ - γ + 1) +
        (Nat.choose α 2 : ℝ) * γ ^ 2 * (1 - γ) ^ (α - 2) * Real.exp (τ 2) +
        3 * ∑ ℓ ∈ Finset.Icc 3 α,
          (Nat.choose α ℓ : ℝ) * (1 - γ) ^ (α - ℓ) * γ ^ ℓ *
            Real.exp (((ℓ : ℝ) - 1) * τ ℓ)) := by rfl

/-- Auxiliary Bernoulli measure on `Bool` assigning probability `a` to `true` and `1 - a` to
`false`. -/
private noncomputable def boolBernoulli (a : ℝ) : Measure Bool :=
  ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal (1 - a) • Measure.dirac false

private lemma isProbabilityMeasure_boolBernoulli {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsProbabilityMeasure (boolBernoulli a) := ⟨by
  simp only [boolBernoulli, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add ha0 (sub_nonneg.2 ha1), add_sub_cancel, ENNReal.ofReal_one]⟩

private lemma boolBernoulli_mix {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ENNReal.ofReal (1 - 1 / 2) • boolBernoulli a + ENNReal.ofReal (1 / 2) • boolBernoulli b =
      boolBernoulli ((a + b) / 2) := by
  dsimp [boolBernoulli]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    add_add_add_comm, ← add_smul, ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) ha0) (mul_nonneg (by norm_num) hb0),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (sub_nonneg.2 ha1))
      (mul_nonneg (by norm_num) (sub_nonneg.2 hb1))]
  congr 2 <;> exact congrArg ENNReal.ofReal (by ring)

private lemma renyiDiv_boolBernoulli {a b α : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hα : 1 < α) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (boolBernoulli a) (boolBernoulli b) =
      ENNReal.ofReal ((α - 1)⁻¹ *
        Real.log (a ^ α / b ^ (α - 1) + (1 - a) ^ α / (1 - b) ^ (α - 1))) := by
  classical
  have _ : IsProbabilityMeasure (boolBernoulli a) :=
    isProbabilityMeasure_boolBernoulli ha0.le ha1.le
  have _ : IsProbabilityMeasure (boolBernoulli b) :=
    isProbabilityMeasure_boolBernoulli hb0.le hb1.le
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  let d : Bool → ℝ≥0∞ := fun x ↦
    if x then ENNReal.ofReal (a / b) else ENNReal.ofReal ((1 - a) / (1 - b))
  have hd_meas : Measurable d := measurable_of_finite d
  have hwd : (boolBernoulli b).withDensity d = boolBernoulli a := by
    refine Measure.ext fun s _ ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.of_discrete),
      ← lintegral_indicator (MeasurableSet.of_discrete)]
    dsimp [boolBernoulli]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hd_meas.indicator (MeasurableSet.of_discrete)),
      lintegral_dirac' _ (hd_meas.indicator (MeasurableSet.of_discrete)),
      smul_eq_mul, smul_eq_mul]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    have hT : ENNReal.ofReal b * d true = ENNReal.ofReal a := by
      simp [d, ← ENNReal.ofReal_mul hb0.le, mul_div_cancel₀ _ hb0.ne']
    have hF : ENNReal.ofReal (1 - b) * d false = ENNReal.ofReal (1 - a) := by
      simp [d, ← ENNReal.ofReal_mul h1b.le, mul_div_cancel₀ _ h1b.ne']
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [ht, hf, Set.indicator_of_mem, Set.indicator_of_notMem, hT, hF]
  have hAC : boolBernoulli a ≪ boolBernoulli b := by
    rw [← hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (boolBernoulli a).rnDeriv (boolBernoulli b) =ᵐ[boolBernoulli b] d := by
    rw [← hwd]; exact Measure.rnDeriv_withDensity (boolBernoulli b) hd_meas
  have hH : InformationTheory.hellingerIntegral α (boolBernoulli a) (boolBernoulli b) =
      ENNReal.ofReal (a ^ α / b ^ (α - 1) + (1 - a) ^ α / (1 - b) ^ (α - 1)) := by
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα hAC]
    have hae : (fun x ↦ ((boolBernoulli a).rnDeriv (boolBernoulli b) x) ^ α) =ᵐ[boolBernoulli b]
        fun x ↦ d x ^ α := hrn.mono fun _ hx ↦ by dsimp only; rw [hx]
    rw [lintegral_congr_ae hae]
    dsimp [boolBernoulli]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hd_meas.pow_const α), lintegral_dirac' _ (hd_meas.pow_const α),
      smul_eq_mul, smul_eq_mul]
    simp only [d, ↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.ofReal_rpow_of_pos (div_pos ha0 hb0),
      ENNReal.ofReal_rpow_of_pos (div_pos h1a h1b),
      ← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_mul h1b.le,
      ← ENNReal.ofReal_add (mul_nonneg hb0.le (Real.rpow_nonneg (div_nonneg ha0.le hb0.le) _))
        (mul_nonneg h1b.le (Real.rpow_nonneg (div_nonneg h1a.le h1b.le) _))]
    congr 1
    have ht1 : b * (a / b) ^ α = a ^ α / b ^ (α - 1) := by
      rw [Real.div_rpow ha0.le hb0.le,
        show b ^ α = b * b ^ (α - 1) by
          conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [Real.rpow_add hb0, Real.rpow_one]]
      field_simp [hb0.ne', (Real.rpow_pos_of_pos hb0 (α - 1)).ne']
    have ht2 : (1 - b) * ((1 - a) / (1 - b)) ^ α = (1 - a) ^ α / (1 - b) ^ (α - 1) := by
      rw [Real.div_rpow h1a.le h1b.le,
        show (1 - b) ^ α = (1 - b) * (1 - b) ^ (α - 1) by
          conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [Real.rpow_add h1b, Real.rpow_one]]
      field_simp [h1b.ne', (Real.rpow_pos_of_pos h1b (α - 1)).ne']
    rw [ht1, ht2]
  have hval_pos : 0 < a ^ α / b ^ (α - 1) + (1 - a) ^ α / (1 - b) ^ (α - 1) :=
    add_pos (div_pos (Real.rpow_pos_of_pos ha0 _) (Real.rpow_pos_of_pos hb0 _))
      (div_pos (Real.rpow_pos_of_pos h1a _) (Real.rpow_pos_of_pos h1b _))
  rw [InformationTheory.renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', hH,
    ENNReal.log_ofReal_of_pos hval_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal]

/-- **Counterexample to the printed Zhu--Wang subsampled RDP formula (Discrepancy #2)**: for the
symmetric Bernoulli mechanism $M(\mathrm{true}) = P = \mathrm{Bern}(3/4)$,
$M(\mathrm{false}) = Q = \mathrm{Bern}(1/4)$ at subsampling rate $\gamma = 1/2$ and integer order
$\alpha = 2$ with exact budget $\tau_2 = \log(7/3)$, $M$ satisfies $(2, \tau_2)$-RDP, yet its
Poisson-subsampled mechanism fails $(2, \tau^s_{\mathrm{paper}})$-RDP and
$\tau^s_{\mathrm{paper}} = \frac{1}{2}\log(4/3) < D_2((1 - \gamma) Q + \gamma P \Vert Q)
= \log(4/3)$. -/
theorem counterexample_paperZhuWang_div_alpha :
    let P : Measure Bool :=
      ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false
    let Q : Measure Bool :=
      ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false
    let M : Bool → Measure Bool := fun b ↦ if b then P else Q
    let Msub : Bool → Measure Bool := fun b ↦
      if b then ENNReal.ofReal (1 - 1 / 2) • M false + ENNReal.ofReal (1 / 2) • M true else M false
    let τ : ℕ → ℝ := fun _ ↦ Real.log (7 / 3)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      isRenyiDP (· ≠ ·) M 2 (τ 2) ∧
      (∀ ℓ ∈ Finset.Icc 2 2, 0 ≤ τ ℓ ∧
        InformationTheory.renyiDiv (ℓ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ℓ) ∧
        InformationTheory.renyiDiv (ℓ : ℝ≥0∞) Q P ≤ ENNReal.ofReal (τ ℓ)) ∧
      ¬ isRenyiDP (· ≠ ·) Msub 2 (paperSubsampledRenyiUpper (1 / 2) 2 τ) ∧
      ENNReal.ofReal (paperSubsampledRenyiUpper (1 / 2) 2 τ) <
        InformationTheory.renyiDiv (2 : ℝ≥0∞)
          (ENNReal.ofReal (1 - 1 / 2) • Q + ENNReal.ofReal (1 / 2) • P) Q := by
  intro P Q M Msub τ
  have hP_eq : P = boolBernoulli (3 / 4) := by
    dsimp [P, boolBernoulli]; rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
  have hQ_eq : Q = boolBernoulli (1 / 4) := by
    dsimp [Q, boolBernoulli]; rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
  have hP : IsProbabilityMeasure P :=
    hP_eq ▸ isProbabilityMeasure_boolBernoulli (by norm_num) (by norm_num)
  have hQ : IsProbabilityMeasure Q :=
    hQ_eq ▸ isProbabilityMeasure_boolBernoulli (by norm_num) (by norm_num)
  have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hDPQ : InformationTheory.renyiDiv (2 : ℝ≥0∞) P Q = ENNReal.ofReal (Real.log (7 / 3)) := by
    rw [hP_eq, hQ_eq, h2_eq, renyiDiv_boolBernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_lt_two]
    congr 1; norm_num
  have hDQP : InformationTheory.renyiDiv (2 : ℝ≥0∞) Q P = ENNReal.ofReal (Real.log (7 / 3)) := by
    rw [hP_eq, hQ_eq, h2_eq, renyiDiv_boolBernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_lt_two]
    congr 1; norm_num
  have hmix_eq : ENNReal.ofReal (1 - 1 / 2) • Q + ENNReal.ofReal (1 / 2) • P =
      boolBernoulli (1 / 2) := by
    rw [hQ_eq, hP_eq, boolBernoulli_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hDmix : InformationTheory.renyiDiv (2 : ℝ≥0∞)
      (ENNReal.ofReal (1 - 1 / 2) • Q + ENNReal.ofReal (1 / 2) • P) Q =
      ENNReal.ofReal (Real.log (4 / 3)) := by
    rw [hmix_eq, hQ_eq, h2_eq, renyiDiv_boolBernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_lt_two]
    congr 1; norm_num
  have hpaper_eq : paperSubsampledRenyiUpper (1 / 2) 2 τ = (1 / 2) * Real.log (4 / 3) := by
    rw [paperSubsampledRenyiUpper_apply]
    have hempty : Finset.Icc 3 2 = ∅ := by decide
    rw [hempty, Finset.sum_empty, mul_zero, add_zero]
    dsimp [τ]
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 7 / 3)]
    norm_num
  have hRDP : isRenyiDP (· ≠ ·) M 2 (τ 2) := by
    rw [isRenyiDP_iff]
    refine ⟨one_lt_two, Real.log_nonneg (by norm_num), fun x y hxy ↦ ?_⟩
    cases x <;> cases y
    · exact False.elim (hxy rfl)
    · simp only [M, τ, ↓reduceIte, Bool.false_eq_true]; rw [← h2_eq]; exact hDQP.le
    · simp only [M, τ, ↓reduceIte, Bool.false_eq_true]; rw [← h2_eq]; exact hDPQ.le
    · exact False.elim (hxy rfl)
  have hlt : ENNReal.ofReal (paperSubsampledRenyiUpper (1 / 2) 2 τ) <
      InformationTheory.renyiDiv (2 : ℝ≥0∞)
        (ENNReal.ofReal (1 - 1 / 2) • Q + ENNReal.ofReal (1 / 2) • P) Q := by
    rw [hDmix, hpaper_eq]
    have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    exact (ENNReal.ofReal_lt_ofReal_iff hlog_pos).2 (by linarith)
  refine ⟨hP, hQ, hRDP, fun ℓ hℓ ↦ ?_, ?_, hlt⟩
  · have hℓ2 : ℓ = 2 := by rw [Finset.mem_Icc] at hℓ; omega
    subst hℓ2
    exact ⟨Real.log_nonneg (by norm_num), hDPQ.le, hDQP.le⟩
  · intro hbad
    have hle := ((isRenyiDP_iff _ _ _ _).1 hbad).2.2 (show (true : Bool) ≠ false by decide)
    simp only [Msub, M, ↓reduceIte, Bool.false_eq_true, ← h2_eq] at hle
    exact (not_le_of_gt hlt) hle

/-- **Special case $\alpha = 1$ KL contraction under Poisson subsampling** (Section 3.1.2):
for probability measures $P, Q$ and $\gamma \in [0, 1]$, both forward and backward KL divergences
contract by $\gamma$: $D_{\mathrm{KL}}((1 - \gamma) Q + \gamma P \Vert Q) \le \gamma \tau_1$
and $D_{\mathrm{KL}}(Q \Vert (1 - \gamma) Q + \gamma P) \le \gamma \tau_1$. -/
theorem secondApproach_klSubsampling {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ τ₁ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hPQ : InformationTheory.klDiv P Q ≤ ENNReal.ofReal τ₁)
    (hQP : InformationTheory.klDiv Q P ≤ ENNReal.ofReal τ₁) :
    InformationTheory.klDiv (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) Q ≤
        ENNReal.ofReal (γ * τ₁) ∧
      InformationTheory.klDiv Q (ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P) ≤
        ENNReal.ofReal (γ * τ₁) := by
  have hmul : ENNReal.ofReal γ * ENNReal.ofReal τ₁ = ENNReal.ofReal (γ * τ₁) :=
    (ENNReal.ofReal_mul hγ.1).symm
  exact ⟨(InformationTheory.klDiv_mixture_left_le P Q hγ).trans
      ((mul_le_mul_of_nonneg_left hPQ zero_le).trans_eq hmul),
    (InformationTheory.klDiv_mixture_right_le P Q hγ).trans
      ((mul_le_mul_of_nonneg_left hQP zero_le).trans_eq hmul)⟩

/-- Repaired CGF convexity interpolation for real order $\alpha > 1$ between integer orders
$\lfloor \alpha \rfloor$ and $\lfloor \alpha \rfloor + 1$ (Wang--Balle--Kasiviswanathan, 2019,
Corollary 10):
$\frac{(1 - (\alpha - \lfloor\alpha\rfloor))(\lfloor\alpha\rfloor - 1)\tau_{\lfloor\alpha\rfloor}
+ (\alpha - \lfloor\alpha\rfloor)\lfloor\alpha\rfloor\tau_{\lfloor\alpha\rfloor + 1}}
{\alpha - 1}$. -/
@[nolint defsWithUnderscore]
noncomputable def cgfInterpolatedTau (α : ℝ) (τ : ℕ → ℝ) : ℝ :=
  ((1 - (α - (⌊α⌋₊ : ℝ))) * ((⌊α⌋₊ : ℝ) - 1) * τ ⌊α⌋₊ +
    (α - (⌊α⌋₊ : ℝ)) * (⌊α⌋₊ : ℝ) * τ (⌊α⌋₊ + 1)) / (α - 1)

lemma cgfInterpolatedTau_def :
    cgfInterpolatedTau = fun (α : ℝ) (τ : ℕ → ℝ) ↦
      ((1 - (α - (⌊α⌋₊ : ℝ))) * ((⌊α⌋₊ : ℝ) - 1) * τ ⌊α⌋₊ +
        (α - (⌊α⌋₊ : ℝ)) * (⌊α⌋₊ : ℝ) * τ (⌊α⌋₊ + 1)) / (α - 1) := by rfl

@[simp, grind =]
lemma cgfInterpolatedTau_apply (α : ℝ) (τ : ℕ → ℝ) :
    cgfInterpolatedTau α τ =
      ((1 - (α - (⌊α⌋₊ : ℝ))) * ((⌊α⌋₊ : ℝ) - 1) * τ ⌊α⌋₊ +
        (α - (⌊α⌋₊ : ℝ)) * (⌊α⌋₊ : ℝ) * τ (⌊α⌋₊ + 1)) / (α - 1) := by rfl

/-- Nonnegativity of `cgfInterpolatedTau α τ` for $\alpha \ge 2$ and nonnegative integer-order
budgets $\tau(\lfloor\alpha\rfloor), \tau(\lfloor\alpha\rfloor + 1) \ge 0$. -/
lemma cgfInterpolatedTau_nonneg {α : ℝ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hτ0 : 0 ≤ τ ⌊α⌋₊) (hτ1 : 0 ≤ τ (⌊α⌋₊ + 1)) :
    0 ≤ cgfInterpolatedTau α τ := by
  have hfl : 2 ≤ ⌊α⌋₊ := Nat.le_floor hα
  have hfl_r : (2 : ℝ) ≤ (⌊α⌋₊ : ℝ) := by exact_mod_cast hfl
  have hθ0 : 0 ≤ α - (⌊α⌋₊ : ℝ) := sub_nonneg.2 (Nat.floor_le (by linarith))
  have hθ1 : α - (⌊α⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one α]
  rw [cgfInterpolatedTau_apply]
  refine div_nonneg (add_nonneg ?_ ?_) (by linarith)
  · exact mul_nonneg (mul_nonneg (sub_nonneg.2 hθ1) (by linarith)) hτ0
  · exact mul_nonneg (mul_nonneg hθ0 (by linarith)) hτ1

/-- **Repaired non-integer $\alpha \ge 2$ RDP interpolation** (Wang--Balle--Kasiviswanathan, 2019,
Corollary 10): integer-order bounds at $\lfloor\alpha\rfloor$ and $\lfloor\alpha\rfloor + 1$ yield
$D_\alpha(P \Vert Q) \le \mathrm{cgfInterpolatedTau}(\alpha, \tau)$. -/
theorem secondApproach_cgfInterpolation {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : 2 ≤ α) {τ : ℕ → ℝ}
    (hτ_floor : 0 ≤ τ ⌊α⌋₊) (hτ_succ : 0 ≤ τ (⌊α⌋₊ + 1))
    (hd_floor : InformationTheory.renyiDiv (⌊α⌋₊ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ⌊α⌋₊))
    (hd_succ : InformationTheory.renyiDiv ((⌊α⌋₊ + 1 : ℕ) : ℝ≥0∞) P Q ≤
      ENNReal.ofReal (τ (⌊α⌋₊ + 1))) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≤
      ENNReal.ofReal (cgfInterpolatedTau α τ) :=
  InformationTheory.renyiDiv_ofReal_le_of_nat_floor hα hτ_floor hτ_succ hd_floor hd_succ

/-- **Non-integer $\alpha \in (1, 2)$ CGF interpolation**: when $1 < \alpha < 2$, $\lfloor \alpha
\rfloor = 1$, so `cgfInterpolatedTau α τ` reduces to $\tau(2)$ and monotonicity of Rényi divergence
yields $D_\alpha(P \Vert Q) \le \mathrm{cgfInterpolatedTau}(\alpha, \tau)$ directly from order $2$.
-/
theorem secondApproach_cgfInterpolation_Ioo {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {τ : ℕ → ℝ}
    (hd2 : InformationTheory.renyiDiv (2 : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ 2)) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≤
      ENNReal.ofReal (cgfInterpolatedTau α τ) := by
  have hfl : ⌊α⌋₊ = 1 := by rw [Nat.floor_eq_iff (by linarith)]; norm_num; exact ⟨hα1.le, hα2⟩
  have hcgf : cgfInterpolatedTau α τ = τ 2 := by
    rw [cgfInterpolatedTau_apply, hfl]; norm_num
    have hα1_ne : α - 1 ≠ 0 := (sub_pos.2 hα1).ne'
    field_simp [hα1_ne]
  have h2_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hmono := InformationTheory.renyiDiv_mono (μ := P) (ν := Q) (ENNReal.ofReal_le_ofReal hα2.le)
  rw [h2_eq] at hmono
  rw [hcgf]
  exact hmono.trans hd2

/-- **Erroneous unweighted linear RDP interpolation printed in Section 3.1.2 of
`arXiv:2502.04045v1`**: omits the CGF weights $(\lfloor\alpha\rfloor - 1)/(\alpha - 1)$ and
$\lfloor\alpha\rfloor/(\alpha - 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def paperLinearInterpolatedTau (α : ℝ) (τ : ℕ → ℝ) : ℝ :=
  (1 - α + (⌊α⌋₊ : ℝ)) * τ ⌊α⌋₊ + (α - (⌊α⌋₊ : ℝ)) * τ ⌈α⌉₊

lemma paperLinearInterpolatedTau_def :
    paperLinearInterpolatedTau = fun (α : ℝ) (τ : ℕ → ℝ) ↦
      (1 - α + (⌊α⌋₊ : ℝ)) * τ ⌊α⌋₊ + (α - (⌊α⌋₊ : ℝ)) * τ ⌈α⌉₊ := by rfl

@[simp, grind =]
lemma paperLinearInterpolatedTau_apply (α : ℝ) (τ : ℕ → ℝ) :
    paperLinearInterpolatedTau α τ =
      (1 - α + (⌊α⌋₊ : ℝ)) * τ ⌊α⌋₊ + (α - (⌊α⌋₊ : ℝ)) * τ ⌈α⌉₊ := by rfl

/-- **Counterexample to unweighted linear interpolation of subsampled RDP (Discrepancy #3)**:
using the $3$-$4$-$5$ Pythagorean subsampled Bernoulli mechanism with $Q = \mathrm{Bern}(9/25)$,
$P = \mathrm{Bern}(23/25)$, $\gamma = 1/2$, and $M_{1/2} = (1/2) Q + (1/2) P =
\mathrm{Bern}(16/25)$, the symmetric mechanism $M(\mathrm{true}) = M_{1/2}$,
$M(\mathrm{false}) = Q$ satisfies exact $(2, \tau_2)$-RDP and $(3, \tau_3)$-RDP with
$\tau_2 = \log(193/144)$ and $\tau_3 = \frac{1}{2}\log(44305/20736)$, yet at $\alpha = 5/2$
fails the paper's printed unweighted linear interpolation bound
`paperLinearInterpolatedTau (5 / 2) τ`. -/
theorem counterexample_paperLinearInterp_nonInteger :
    let Q : Measure Bool :=
      ENNReal.ofReal (9 / 25) • Measure.dirac true +
        ENNReal.ofReal (16 / 25) • Measure.dirac false
    let P : Measure Bool :=
      ENNReal.ofReal (23 / 25) • Measure.dirac true +
        ENNReal.ofReal (2 / 25) • Measure.dirac false
    let Msub : Measure Bool := ENNReal.ofReal (1 - 1 / 2) • Q + ENNReal.ofReal (1 / 2) • P
    let M : Bool → Measure Bool := fun b ↦ if b then Msub else Q
    let τ : ℕ → ℝ := fun n ↦
      if n = 2 then Real.log (193 / 144) else (1 / 2) * Real.log (44305 / 20736)
    (∀ b, IsProbabilityMeasure (M b)) ∧
      isRenyiDP (· ≠ ·) M 2 (τ 2) ∧ isRenyiDP (· ≠ ·) M 3 (τ 3) ∧
      ¬ isRenyiDP (· ≠ ·) M (5 / 2) (paperLinearInterpolatedTau (5 / 2) τ) := by
  intro Q P Msub M τ
  have hQ_eq : Q = boolBernoulli (9 / 25) := by
    dsimp [Q, boolBernoulli]; rw [show (1 - 9 / 25 : ℝ) = 16 / 25 by norm_num]
  have hP_eq : P = boolBernoulli (23 / 25) := by
    dsimp [P, boolBernoulli]; rw [show (1 - 23 / 25 : ℝ) = 2 / 25 by norm_num]
  have hMsub_eq : Msub = boolBernoulli (16 / 25) := by
    dsimp [Msub]
    rw [hQ_eq, hP_eq, boolBernoulli_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hProb : ∀ b, IsProbabilityMeasure (M b) := fun b ↦ by
    cases b
    · simpa only [M, Bool.false_eq_true, ↓reduceIte, hQ_eq] using
        isProbabilityMeasure_boolBernoulli (by norm_num) (by norm_num)
    · simpa only [M, ↓reduceIte, hMsub_eq] using
        isProbabilityMeasure_boolBernoulli (by norm_num) (by norm_num)
  have hD2_tf : InformationTheory.renyiDiv (ENNReal.ofReal 2) Msub Q =
      ENNReal.ofReal (Real.log (193 / 144)) := by
    rw [hMsub_eq, hQ_eq, renyiDiv_boolBernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_lt_two]
    congr 1; norm_num
  have hD2_ft : InformationTheory.renyiDiv (ENNReal.ofReal 2) Q Msub =
      ENNReal.ofReal (Real.log (193 / 144)) := by
    rw [hMsub_eq, hQ_eq, renyiDiv_boolBernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) one_lt_two]
    congr 1; norm_num
  have hD3_tf : InformationTheory.renyiDiv (ENNReal.ofReal 3) Msub Q =
      ENNReal.ofReal ((1 / 2) * Real.log (44305 / 20736)) := by
    rw [hMsub_eq, hQ_eq, renyiDiv_boolBernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : (1 : ℝ) < 3)]
    congr 1; norm_num
  have hD3_ft : InformationTheory.renyiDiv (ENNReal.ofReal 3) Q Msub =
      ENNReal.ofReal ((1 / 2) * Real.log (44305 / 20736)) := by
    rw [hMsub_eq, hQ_eq, renyiDiv_boolBernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : (1 : ℝ) < 3)]
    congr 1; norm_num
  have hrpow_half : ∀ r : ℝ, 0 ≤ r → (r ^ 2) ^ ((5 : ℝ) / 2) = r ^ 5 ∧
      (r ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 := fun r hr ↦ by
    have h1 : (r ^ 2) ^ ((5 : ℝ) / 2) = r ^ 5 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_num
    have h2 : (r ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_num
    exact ⟨h1, h2⟩
  have hD25_tf : InformationTheory.renyiDiv (ENNReal.ofReal (5 / 2)) Msub Q =
      ENNReal.ofReal ((2 / 3) * Real.log (72097 / 43200)) := by
    rw [hMsub_eq, hQ_eq, renyiDiv_boolBernoulli (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : (1 : ℝ) < 5 / 2)]
    congr 1
    have h4 : (16 / 25 : ℝ) = (4 / 5 : ℝ) ^ 2 := by norm_num
    have h3 : (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ 2 := by norm_num
    have hsub1 : (1 - 16 / 25 : ℝ) = (3 / 5 : ℝ) ^ 2 := by norm_num
    have hsub2 : (1 - 9 / 25 : ℝ) = (4 / 5 : ℝ) ^ 2 := by norm_num
    have hexp1 : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    rw [hexp1, hsub1, hsub2, h4, h3, (hrpow_half (4 / 5) (by norm_num)).1,
      (hrpow_half (3 / 5) (by norm_num)).2, (hrpow_half (3 / 5) (by norm_num)).1,
      (hrpow_half (4 / 5) (by norm_num)).2]
    norm_num
  have hRDP2 : isRenyiDP (· ≠ ·) M 2 (τ 2) := by
    rw [isRenyiDP_iff]
    refine ⟨one_lt_two, by dsimp [τ]; exact Real.log_nonneg (by norm_num), fun x y hxy ↦ ?_⟩
    cases x <;> cases y
    · exact False.elim (hxy rfl)
    · simpa [M, τ] using hD2_ft.le
    · simpa [M, τ] using hD2_tf.le
    · exact False.elim (hxy rfl)
  have hRDP3 : isRenyiDP (· ≠ ·) M 3 (τ 3) := by
    rw [isRenyiDP_iff]
    refine ⟨by norm_num, by dsimp [τ]; positivity, fun x y hxy ↦ ?_⟩
    cases x <;> cases y
    · exact False.elim (hxy rfl)
    · simpa [M, τ] using hD3_ft.le
    · simpa [M, τ] using hD3_tf.le
    · exact False.elim (hxy rfl)
  refine ⟨hProb, hRDP2, hRDP3, ?_⟩
  intro hbad
  have hle := ((isRenyiDP_iff _ _ _ _).1 hbad).2.2 (show (true : Bool) ≠ false by decide)
  simp only [M, ↓reduceIte, Bool.false_eq_true, hD25_tf] at hle
  have hfl : ⌊(5 : ℝ) / 2⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hcl : ⌈(5 : ℝ) / 2⌉₊ = 3 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hpaper : paperLinearInterpolatedTau (5 / 2) τ =
      (1 / 2) * Real.log (193 / 144) + (1 / 4) * Real.log (44305 / 20736) := by
    rw [paperLinearInterpolatedTau_apply, hfl, hcl]
    dsimp [τ]; norm_num; ring
  rw [hpaper] at hle
  have hlin_nn : 0 ≤ (1 / 2) * Real.log (193 / 144) + (1 / 4) * Real.log (44305 / 20736) := by
    have h1 : 0 ≤ Real.log (193 / 144) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (44305 / 20736) := Real.log_nonneg (by norm_num)
    linarith
  have hreal_le : (2 / 3) * Real.log (72097 / 43200) ≤
      (1 / 2) * Real.log (193 / 144) + (1 / 4) * Real.log (44305 / 20736) :=
    (ENNReal.ofReal_le_ofReal_iff hlin_nn).1 hle
  have h12 : 8 * Real.log (72097 / 43200) ≤
      6 * Real.log (193 / 144) + 3 * Real.log (44305 / 20736) := by linarith
  have hlog_cmp : Real.log ((193 / 144 : ℝ) ^ 6 * (44305 / 20736 : ℝ) ^ 3) <
      Real.log ((72097 / 43200 : ℝ) ^ 8) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    at hlog_cmp
  norm_num at hlog_cmp
  linarith

/-- **$N$-epoch RDP composition** (Mironov, 2017): composing $N$ independent $(\alpha, \tau)$-RDP
probability mechanisms yields $(\alpha, N \tau)$-RDP. -/
theorem secondApproach_rdpComposition {X : Type*} {N : ℕ}
    {Y : Fin N → Type*} [∀ i, MeasurableSpace (Y i)]
    {Adj : X → X → Prop} {M : ∀ i, X → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)]
    {α τ : ℝ} (hRDP : ∀ i, isRenyiDP Adj (M i) α τ) (hα : 1 < α) (hτ : 0 ≤ τ) :
    isRenyiDP Adj (fun x ↦ Measure.pi fun i ↦ M i x) α ((N : ℝ) * τ) := by
  rw [isRenyiDP_iff_informationTheory]
  refine ⟨hα, by positivity,
    InformationTheory.IsMeasureRenyiDP.pi_fin (zero_lt_one.trans hα) hτ fun i ↦
      ((isRenyiDP_iff_informationTheory Adj (M i) α τ).1 (hRDP i)).2.2⟩

private lemma isRelationRenyiDP_adaptiveKernelCompose {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} {α : ℝ≥0∞} (hα : 1 ≤ α) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ (N : ℕ) (K : (i : Fin N) → X → Kernel (Fin i → Y) Y) [∀ i x, IsMarkovKernel (K i x)],
      (∀ i h, InformationTheory.IsRelationRenyiDP Adj α τ (fun x ↦ K i x h)) →
      InformationTheory.IsRelationRenyiDP Adj α ((N : ℝ) * τ)
        (fun x ↦ PaperLib.InformationTheory.adaptiveKernelCompose N fun i ↦ K i x)
  | 0, _, _, _ => by
    simp [PaperLib.InformationTheory.adaptiveKernelCompose_zero]
  | N + 1, K, hK, hDP => by
    let K_pre : (i : Fin N) → X → Kernel (Fin i → Y) Y := fun i x ↦ K i.castSucc x
    have _ : ∀ i x, IsMarkovKernel (K_pre i x) := fun i x ↦ hK i.castSucc x
    have ih := isRelationRenyiDP_adaptiveKernelCompose hα hτ N K_pre
      fun i h ↦ hDP i.castSucc h
    have _ : ∀ x, IsMarkovKernel (K (Fin.last N) x) := fun x ↦ hK (Fin.last N) x
    have hprod := ih.compProd_kernel hα (mul_nonneg (Nat.cast_nonneg N) hτ) hτ
      (M₂ := fun x ↦ K (Fin.last N) x) fun h ↦ hDP (Fin.last N) h
    have hmap := hprod.map (PaperLib.InformationTheory.finSnocMeasurableEquiv Y N).measurable
    rw [show (((N + 1 : ℕ) : ℝ) * τ) = (N : ℝ) * τ + τ by push_cast; ring]
    simpa only [PaperLib.InformationTheory.adaptiveKernelCompose_succ] using hmap

/-- **Interactive adaptive $N$-epoch RDP composition (Markov-kernel form)** (Mironov, 2017,
Proposition 1 / adaptive sequential composition): if each adaptive step kernel
$K_i(x) : \mathrm{Kernel}(\mathrm{Fin}\,i \to Y, Y)$ satisfies $(\alpha, \tau)$-RDP at every
history $h : \mathrm{Fin}\,i \to Y$ ($\alpha > 1$, $\tau \ge 0$), then the $N$-step adaptive
transcript `adaptiveKernelCompose N (fun i ↦ K i x)` satisfies $(\alpha, N \tau)$-RDP. -/
theorem secondApproach_rdpComposition_adaptiveKernel {X Y : Type*} [MeasurableSpace Y] {N : ℕ}
    {Adj : X → X → Prop} {K : (i : Fin N) → X → Kernel (Fin i → Y) Y}
    [∀ i x, IsMarkovKernel (K i x)] {α τ : ℝ}
    (hRDP : ∀ i h, isRenyiDP Adj (fun x ↦ K i x h) α τ) (hα : 1 < α) (hτ : 0 ≤ τ) :
    isRenyiDP Adj
      (fun x ↦ PaperLib.InformationTheory.adaptiveKernelCompose N fun i ↦ K i x)
      α ((N : ℝ) * τ) := by
  rw [isRenyiDP_iff]
  have hα1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := ENNReal.one_le_ofReal.mpr hα.le
  have hrel : ∀ i h, InformationTheory.IsRelationRenyiDP Adj (ENNReal.ofReal α) τ
      (fun x ↦ K i x h) := fun i h ↦
    (InformationTheory.isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hAdj ↦
      ((isRenyiDP_iff Adj _ α τ).1 (hRDP i h)).2.2 hAdj
  exact ⟨hα, mul_nonneg (Nat.cast_nonneg N) hτ,
    fun _ _ hAdj ↦ (isRelationRenyiDP_adaptiveKernelCompose hα1 hτ N K hrel).apply hAdj⟩

/-- **Interactive adaptive $N$-epoch RDP composition (measurable-family form)** (Mironov, 2017):
if an adaptive sequence of mechanisms $M_i(h, \cdot) : X \to \mathrm{Measure}\,Y$ satisfies
$(\alpha, \tau)$-RDP at every prefix $h : \mathrm{Fin}\,i \to Y$ ($\alpha > 1$, $\tau \ge 0$), then
the $N$-step adaptive transcript `adaptiveCompose N (fun i h ↦ M i h x) (fun i ↦ hM i x)`
satisfies $(\alpha, N \tau)$-RDP. -/
theorem secondApproach_rdpComposition_adaptive {X Y : Type*} [MeasurableSpace Y] {N : ℕ}
    {Adj : X → X → Prop} {M : (i : Fin N) → (Fin i → Y) → X → Measure Y}
    (hM : ∀ i x, Measurable (fun h ↦ M i h x))
    (hProb : ∀ i h x, IsProbabilityMeasure (M i h x))
    {α τ : ℝ} (hRDP : ∀ i h, isRenyiDP Adj (M i h) α τ) (hα : 1 < α) (hτ : 0 ≤ τ) :
    isRenyiDP Adj
      (fun x ↦ PaperLib.InformationTheory.adaptiveCompose N
        (fun i h ↦ M i h x) (fun i ↦ hM i x))
      α ((N : ℝ) * τ) := by
  let K : (i : Fin N) → X → Kernel (Fin i → Y) Y := fun i x ↦ ⟨fun h ↦ M i h x, hM i x⟩
  have _ : ∀ i x, IsMarkovKernel (K i x) := fun i x ↦ ⟨fun h ↦ hProb i h x⟩
  have hRDP_K : ∀ i h, isRenyiDP Adj (fun x ↦ K i x h) α τ := hRDP
  simpa [PaperLib.InformationTheory.adaptiveCompose_def, K] using
    secondApproach_rdpComposition_adaptiveKernel hRDP_K hα hτ

/-- **Interactive adaptive $N$-epoch RDP composition (heterogeneous transcript form)** (Mironov,
2017, Proposition 2): composing an adaptive sequence of Markov kernels `step t x` with epoch
budgets $\tau(t) \ge 0$ yields $(\alpha, \sum_{t < N} \tau(t))$-RDP on
`InformationTheory.adaptiveTranscriptMeasure N step`. -/
theorem secondApproach_rdpComposition_adaptiveTranscript {X Y : Type*} [MeasurableSpace Y]
    (N : ℕ) {Adj : X → X → Prop} {step : ∀ t : ℕ, X → Kernel (Fin t → Y) Y}
    (hMarkov : ∀ t < N, ∀ x : X, IsMarkovKernel (step t x))
    {α : ℝ} (hα : 1 < α) {τ : ℕ → ℝ} (hτ : ∀ t < N, 0 ≤ τ t)
    (hRDP : ∀ t < N, ∀ hist : Fin t → Y, isRenyiDP Adj (fun x ↦ step t x hist) α (τ t)) :
    isRenyiDP Adj (InformationTheory.adaptiveTranscriptMeasure N step)
      α (∑ t ∈ Finset.range N, τ t) := by
  rw [isRenyiDP_iff]
  have hα1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := ENNReal.one_le_ofReal.mpr hα.le
  have hrel : ∀ t < N, ∀ hist : Fin t → Y,
      InformationTheory.IsRelationRenyiDP Adj (ENNReal.ofReal α) (τ t)
        (fun x ↦ step t x hist) := fun t ht hist ↦
    (InformationTheory.isRelationRenyiDP_iff _ _ _ _).mpr fun _ _ hAdj ↦
      ((isRenyiDP_iff Adj _ α (τ t)).1 (hRDP t ht hist)).2.2 hAdj
  have hsum := InformationTheory.isRelationRenyiDP_adaptiveTranscriptMeasure N hα1 hτ hMarkov hrel
  exact ⟨hα, Finset.sum_nonneg fun t ht ↦ hτ t (Finset.mem_range.mp ht),
    fun _ _ hAdj ↦ hsum.apply hAdj⟩

/-- **End-to-end Second Approach accounting (target-$\delta$ form)**: given integer-order
two-sided RDP budgets $\tau(\ell)$ for $2 \le \ell \le \lfloor\alpha\rfloor + 1$ ($\alpha \ge 2$)
and subsampling probability $\gamma \in [0, 1]$, Poisson subsampling (`subsampledRenyiUpper`),
CGF interpolation (`cgfInterpolatedTau`), $N$-epoch product composition, and target-$\delta$
conversion (`rdpEps`) yield $(\varepsilon(\alpha, N \tau^s_\alpha, \delta), \delta)$-DP. -/
theorem secondApproach_endToEnd_targetDelta {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ α δ : ℝ} (N : ℕ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hα : 2 ≤ α)
    {τ : ℕ → ℝ}
    (hτ : ∀ ℓ ∈ Finset.Icc 2 (⌊α⌋₊ + 1), 0 ≤ τ ℓ ∧
      InformationTheory.renyiDiv (ℓ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ℓ) ∧
      InformationTheory.renyiDiv (ℓ : ℝ≥0∞) Q P ≤ ENNReal.ofReal (τ ℓ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ rdpEps α ((N : ℝ) *
      cgfInterpolatedTau α (fun k ↦ InformationTheory.subsampledRenyiUpper γ k τ)) δ) :
    let Mγ : Measure Y := ENNReal.ofReal (1 - γ) • Q + ENNReal.ofReal γ • P
    let Mprod : Bool → Measure (Fin N → Y) :=
      fun b ↦ Measure.pi fun (_ : Fin N) ↦ if b then Mγ else Q
    isApproxDP (· ≠ ·) Mprod
      (rdpEps α ((N : ℝ) *
        cgfInterpolatedTau α (fun k ↦ InformationTheory.subsampledRenyiUpper γ k τ)) δ)
      δ := by
  intro Mγ Mprod
  have _ : IsProbabilityMeasure Mγ := InformationTheory.isProbabilityMeasure_subsampled_mixture hγ
  have _ : ∀ b, IsProbabilityMeasure (Mprod b) := fun b ↦ by cases b <;> infer_instance
  have hfl : 2 ≤ ⌊α⌋₊ := Nat.le_floor hα
  have hτ_fl : ∀ ℓ ∈ Finset.Icc 2 ⌊α⌋₊, 0 ≤ τ ℓ ∧
      InformationTheory.renyiDiv (ℓ : ℝ≥0∞) P Q ≤ ENNReal.ofReal (τ ℓ) ∧
      InformationTheory.renyiDiv (ℓ : ℝ≥0∞) Q P ≤ ENNReal.ofReal (τ ℓ) := fun ℓ hℓ ↦
    hτ ℓ (Finset.mem_Icc.2
      ⟨(Finset.mem_Icc.1 hℓ).1, (Finset.mem_Icc.1 hℓ).2.trans (Nat.le_succ _)⟩)
  have hsub_fl := secondApproach_subsampledRDP hγ hfl hτ_fl
  have hsub_sc := secondApproach_subsampledRDP hγ (by omega : 2 ≤ ⌊α⌋₊ + 1) hτ
  have hτs0 : 0 ≤ InformationTheory.subsampledRenyiUpper γ ⌊α⌋₊ τ :=
    subsampledRenyiUpper_nonneg hγ hfl fun ℓ hℓ ↦ (hτ_fl ℓ hℓ).1
  have hτs1 : 0 ≤ InformationTheory.subsampledRenyiUpper γ (⌊α⌋₊ + 1) τ :=
    subsampledRenyiUpper_nonneg hγ (by omega : 2 ≤ ⌊α⌋₊ + 1) fun ℓ hℓ ↦ (hτ ℓ hℓ).1
  let τs : ℕ → ℝ := fun k ↦ InformationTheory.subsampledRenyiUpper γ k τ
  have hstep_fwd := secondApproach_cgfInterpolation (τ := τs) hα hτs0 hτs1 hsub_fl.1 hsub_sc.1
  have hstep_bwd := secondApproach_cgfInterpolation (τ := τs) hα hτs0 hτs1 hsub_fl.2 hsub_sc.2
  have hα1 : 1 < α := by linarith
  have hτ_nn : 0 ≤ cgfInterpolatedTau α τs := cgfInterpolatedTau_nonneg hα hτs0 hτs1
  have hstep_rdp : isRenyiDP (· ≠ ·) (fun b : Bool ↦ if b then Mγ else Q) α
      (cgfInterpolatedTau α τs) := by
    rw [isRenyiDP_iff]
    refine ⟨hα1, hτ_nn, fun x y hxy ↦ ?_⟩
    cases x <;> cases y <;> simp at hxy
    · simpa using hstep_bwd
    · simpa using hstep_fwd
  have hcomp_rdp : isRenyiDP (· ≠ ·) Mprod α ((N : ℝ) * cgfInterpolatedTau α τs) :=
    secondApproach_rdpComposition (M := fun (_ : Fin N) (b : Bool) ↦ if b then Mγ else Q)
      (fun _ ↦ hstep_rdp) hα1 hτ_nn
  have hSymm : Std.Symm (· ≠ · : Bool → Bool → Prop) := ⟨fun _ _ h ↦ h.symm⟩
  exact prop_rdp_to_approxDP_targetDelta hSymm hcomp_rdp hδ0 hδ1 hε0

/-- **End-to-end Second Approach accounting specialized to the VMF mechanism**: applying
Proposition 1 (`vmfTau`), Zhu--Wang subsampling, CGF interpolation, $N$-epoch RDP composition,
and target-$\delta$ conversion to any pair of unit-sphere inputs $x, x' \in \mathbb{S}^{p-1}$. -/
theorem vmfMechMeasure_secondApproach_endToEnd {p : ℕ} (hp : 2 ≤ p) {κ γ α δ : ℝ} (N : ℕ)
    (hκ : 0 ≤ κ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hα : 2 ≤ α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (hε0 : 0 ≤ rdpEps α ((N : ℝ) * cgfInterpolatedTau α
      (fun k ↦ InformationTheory.subsampledRenyiUpper γ k (fun ℓ ↦ vmfTau p κ ℓ))) δ) :
    let Mγ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :=
      ENNReal.ofReal (1 - γ) • vmfMechMeasure p κ x' +
        ENNReal.ofReal γ • vmfMechMeasure p κ x
    let Mprod : Bool → Measure (Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :=
      fun b ↦ Measure.pi fun (_ : Fin N) ↦ if b then Mγ else vmfMechMeasure p κ x'
    isApproxDP (· ≠ ·) Mprod
      (rdpEps α ((N : ℝ) * cgfInterpolatedTau α
        (fun k ↦ InformationTheory.subsampledRenyiUpper γ k (fun ℓ ↦ vmfTau p κ ℓ))) δ)
      δ := by
  have _ := isProbabilityMeasure_vmfMechMeasure p hκ x
  have _ := isProbabilityMeasure_vmfMechMeasure p hκ x'
  refine secondApproach_endToEnd_targetDelta N hγ hα (τ := fun ℓ ↦ vmfTau p κ ℓ)
    (fun ℓ hℓ ↦ ?_) hδ0 hδ1 hε0
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by
    have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
    exact_mod_cast (show 1 < ℓ by omega)
  refine ⟨vmfTau_nonneg hp hκ hℓ1, ?_, ?_⟩
  · simpa [ENNReal.ofReal_natCast] using renyiDiv_vmfMechMeasure_le hp hκ hℓ1 x x'
  · simpa [ENNReal.ofReal_natCast] using renyiDiv_vmfMechMeasure_le hp hκ hℓ1 x' x

end SecondApproach

end Papers.arxiv_2502_04045
