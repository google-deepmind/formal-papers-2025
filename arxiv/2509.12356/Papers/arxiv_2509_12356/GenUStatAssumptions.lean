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

public import Papers.arxiv_2509_12356.BinomialCountBounds
public import Papers.arxiv_2509_12356.HoeffdingDecomp

import PaperLib.Probability.Martingale.VonBahrEsseen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Nat.Choose.Basic
import Papers.arxiv_2509_12356.HoeffdingOrthogonality
import Papers.arxiv_2509_12356.HoeffdingVariance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Asymptotic Assumptions, Hájek Dominance, and Square-LLN Preliminaries

Row-wise convergence in probability (`TendstoInProbAtTop`), asymptotic Hájek dominance
(`asm:hajek_dominance`, `lem:Hajek_Dominance`), row-wise $L^r$ square-LLN condition
(`asm:row_Lr` and the $(2 + \eta)$-moment remark), asymptotically-sufficient sampling
(`asm:AS_Sampling`), Peng's $L^2$ perturbation lemma (`lem:peng1`), and the first-projection
square-LLN via the von Bahr--Esseen inequality (`lem:first_proj_square_lln`).

## Main declarations

- `TendstoInProbAtTop`: convergence in probability to a constant along varying probability spaces,
  together with arithmetic, Slutsky, `sqrt`, and `IsBigOInProbabilityAt` helpers.
- `IsAsymptoticHajekDominance`, `tendsto_variance_completeGenUStat_div`: Hájek-dominance
  assumption and variance ratio convergence (`asm:hajek_dominance`, `lem:Hajek_Dominance`).
- `IsRowLrCondition`, `isRowLrCondition_of_standardized_moment_bound`: row-wise $L^r$ square-LLN
  assumption and $(2 + \eta)$-moment sufficient condition (`asm:row_Lr`).
- `IsAsymptoticallySufficientSampling`: Bernoulli sampling density condition (`asm:AS_Sampling`).
- `tendstoInProbAtTop_sum_add_sq`: Peng's Lemma C.1 (`lem:peng1`).
- `firstProjSquareLLN`: normalized first-projection square-LLN (`lem:first_proj_square_lln`).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_GenUStat.tex`, `Parts/Supp_VarEst_Prelim.tex`) under
standard Lean axioms:

- `Parts/Main_GenUStat.tex` (140--159): `IsAsymptoticHajekDominance`,
  `tendsto_variance_completeGenUStat_div`.
- `Parts/Main_GenUStat.tex` (164--193): `IsRowLrCondition`,
  `isRowLrCondition_of_standardized_moment_bound`.
- `Parts/Main_GenUStat.tex` (198--205): `IsAsymptoticallySufficientSampling`.
- `Parts/Supp_VarEst_Prelim.tex` (3--50): `tendstoInProbAtTop_sum_add_sq`.
- `Parts/Supp_VarEst_Prelim.tex` (52--132): `firstProjSquareLLN`,
  `eventually_variance_completeGenUStat_bounds`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Asymptotics Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Row-Wise Convergence in Probability (`TendstoInProbAtTop`) and Slutsky Helpers -/

section TendstoInProbAtTop

/-- Convergence in probability $X_n \xrightarrow{\mathbb{P}} c$ along a sequence of measurable
spaces $(\Omega_n, P_n)$. -/
def TendstoInProbAtTop {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)

/-- Unfolding lemma for `TendstoInProbAtTop`. -/
lemma tendstoInProbAtTop_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) :
    TendstoInProbAtTop P X c =
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)) :=
  (rfl)

/-- Equivalence characterization for `TendstoInProbAtTop`. -/
@[simp, grind =]
lemma tendstoInProbAtTop_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) :
    TendstoInProbAtTop P X c ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0) :=
  Iff.rfl

lemma tendstoInProbAtTop_zero_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) :
    TendstoInProbAtTop P X 0 ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω|}) atTop (𝓝 0) := by
  simp only [tendstoInProbAtTop_iff, sub_zero]

lemma tendstoInProbAtTop_iff_sub_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) :
    TendstoInProbAtTop P X c ↔ TendstoInProbAtTop P (fun n ω ↦ X n ω - c) 0 := by
  simp only [tendstoInProbAtTop_iff, sub_zero]

lemma tendstoInProbAtTop_iff_tendstoInMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (X : ℕ → Ω₀ → ℝ) (c : ℝ) :
    TendstoInProbAtTop (fun _ ↦ P₀) X c ↔ TendstoInMeasure P₀ X atTop (fun _ ↦ c) := by
  rw [tendstoInProbAtTop_iff, tendstoInMeasure_iff_measureReal_norm]
  simp only [Real.norm_eq_abs]

lemma tendstoInProbAtTop_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (c : ℝ) : TendstoInProbAtTop P (fun _ _ ↦ c) c := fun ε hε ↦ by
  have hempty : ∀ n, {ω : Ω n | ε ≤ |c - c|} = ∅ := fun _ ↦ by ext; simp [hε]
  simp only [hempty, measureReal_empty, tendsto_const_nhds]

lemma tendstoInProbAtTop_of_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInProbAtTop P (fun n _ ↦ a n) c := fun ε hε ↦ by
  refine tendsto_const_nhds.congr' ((Metric.tendsto_nhds.mp ha ε hε).mono fun n hn ↦ ?_)
  rw [Real.dist_eq] at hn; dsimp only
  rw [show {ω : Ω n | ε ≤ |a n - c|} = ∅ from by ext; simp [not_le.mpr hn], measureReal_empty]

lemma TendstoInProbAtTop.congr {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) (hXY : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) :
    TendstoInProbAtTop P Y c := fun ε hε ↦ (hX ε hε).congr' (hXY.mono fun n hn ↦ by
  congr 1; ext ω; simp only [mem_ofPred_eq, hn ω])

lemma TendstoInProbAtTop.congr_ae {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) (hXY : ∀ᶠ n in atTop, X n =ᵐ[P n] Y n) :
    TendstoInProbAtTop P Y c := fun ε hε ↦ (hX ε hε).congr' (hXY.mono fun _ hn ↦
  measureReal_congr (hn.mono fun _ hω ↦ iff_of_eq (congrArg (fun v ↦ ε ≤ |v - c|) hω)))

lemma TendstoInProbAtTop.congr_lim {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProbAtTop P X c₁) (hc : c₁ = c₂) : TendstoInProbAtTop P X c₂ :=
  hc ▸ hX

lemma tendstoInProbAtTop_zero_of_tendsto_integral_abs {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ}
    (hInt : ∀ᶠ n in atTop, Integrable (X n) (P n))
    (hTend : Tendsto (fun n ↦ ∫ ω, |X n ω| ∂(P n)) atTop (𝓝 0)) :
    TendstoInProbAtTop P X 0 :=
  (tendstoInProbAtTop_zero_iff P X).mpr (tendsto_measureReal_ge_zero_of_tendsto_integral_abs hInt
    hTend)

lemma tendstoInProbAtTop_zero_of_tendsto_integral_sq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → ℝ} (hInt : ∀ᶠ n in atTop, Integrable (fun ω ↦ (X n ω) ^ 2) (P n))
    (hTend : Tendsto (fun n ↦ ∫ ω, (X n ω) ^ 2 ∂(P n)) atTop (𝓝 0)) :
    TendstoInProbAtTop P X 0 :=
  (tendstoInProbAtTop_zero_iff P X).mpr (tendsto_measureReal_ge_zero_of_tendsto_integral_sq hInt
    hTend)

lemma tendstoInProbAtTop_of_tendsto_integral_abs_sub {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hInt : ∀ᶠ n in atTop, Integrable (fun ω ↦ X n ω - c) (P n))
    (hTend : Tendsto (fun n ↦ ∫ ω, |X n ω - c| ∂(P n)) atTop (𝓝 0)) :
    TendstoInProbAtTop P X c :=
  (tendstoInProbAtTop_iff_sub_zero P X c).mpr
    (tendstoInProbAtTop_zero_of_tendsto_integral_abs hInt hTend)

lemma tendstoInProbAtTop_of_tendsto_integral_sq_sub {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hInt : ∀ᶠ n in atTop, Integrable (fun ω ↦ (X n ω - c) ^ 2) (P n))
    (hTend : Tendsto (fun n ↦ ∫ ω, (X n ω - c) ^ 2 ∂(P n)) atTop (𝓝 0)) :
    TendstoInProbAtTop P X c :=
  (tendstoInProbAtTop_iff_sub_zero P X c).mpr
    (tendstoInProbAtTop_zero_of_tendsto_integral_sq hInt hTend)

lemma TendstoInProbAtTop.of_eventually_abs_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hXY : ∀ᶠ n in atTop, ∀ ω, |X n ω - c| ≤ |Y n ω|) (hY : TendstoInProbAtTop P Y 0) :
    TendstoInProbAtTop P X c :=
  (tendstoInProbAtTop_iff_sub_zero P X c).mpr <| (tendstoInProbAtTop_zero_iff P _).mpr <|
    tendsto_measureReal_of_eventually_abs_le hXY ((tendstoInProbAtTop_zero_iff P Y).mp hY)

lemma TendstoInProbAtTop.neg {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) : TendstoInProbAtTop P (fun n ω ↦ -X n ω) (-c) := fun ε hε ↦
  (hX ε hε).congr fun n ↦ congrArg (P n).real <| Set.ext fun ω ↦ by
    simp only [mem_ofPred_eq, sub_neg_eq_add, show -X n ω + c = -(X n ω - c) by ring, abs_neg]

lemma TendstoInProbAtTop.add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProbAtTop P X c₁) (hY : TendstoInProbAtTop P Y c₂) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω + Y n ω) (c₁ + c₂) := by
  rw [tendstoInProbAtTop_iff_sub_zero, tendstoInProbAtTop_zero_iff]
  have hsub := tendsto_measureReal_add_ge_zero
    ((tendstoInProbAtTop_zero_iff P _).mp ((tendstoInProbAtTop_iff_sub_zero P X c₁).mp hX))
    ((tendstoInProbAtTop_zero_iff P _).mp ((tendstoInProbAtTop_iff_sub_zero P Y c₂).mp hY))
  exact fun ε hε ↦ (hsub ε hε).congr fun n ↦ congrArg (P n).real <| Set.ext fun ω ↦ by
    simp only [mem_ofPred_eq, show X n ω - c₁ + (Y n ω - c₂) = X n ω + Y n ω - (c₁ + c₂) by ring]

lemma TendstoInProbAtTop.sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProbAtTop P X c₁) (hY : TendstoInProbAtTop P Y c₂) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω - Y n ω) (c₁ - c₂) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

lemma TendstoInProbAtTop.add_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) (hY : TendstoInProbAtTop P Y 0) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω + Y n ω) c :=
  (hX.add hY).congr_lim (_root_.add_zero c)

lemma TendstoInProbAtTop.sub_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) (hY : TendstoInProbAtTop P Y 0) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω - Y n ω) c :=
  (hX.sub hY).congr_lim (_root_.sub_zero c)

lemma TendstoInProbAtTop.const_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {c : ℝ} (a : ℝ)
    (hX : TendstoInProbAtTop P X c) :
    TendstoInProbAtTop P (fun n ω ↦ a * X n ω) (a * c) := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul]; exact tendstoInProbAtTop_const P 0
  · refine fun ε hε ↦ (hX (ε / |a|) (div_pos hε (abs_pos.mpr ha))).congr fun n ↦
      congrArg (P n).real <| Set.ext fun ω ↦ by
        simp only [mem_ofPred_eq, ← mul_sub, abs_mul, div_le_iff₀' (abs_pos.mpr ha)]

lemma TendstoInProbAtTop.mul_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {c : ℝ} (a : ℝ)
    (hX : TendstoInProbAtTop P X c) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω * a) (c * a) := by
  simpa only [mul_comm] using hX.const_mul a

lemma TendstoInProbAtTop.isBigOInProbabilityAt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) :
    IsBigOInProbabilityAt atTop P X (fun _ ↦ 1) := fun ε hε ↦ by
  refine ⟨|c| + 1, by positivity, ?_⟩
  filter_upwards [(hX 1 zero_lt_one).eventually (gt_mem_nhds hε)] with n hn
  refine (measureReal_mono fun ω hω ↦ ?_).trans hn.le
  simp only [mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  linarith [abs_sub_abs_le_abs_sub (X n ω) c]

lemma tendstoInProbAtTop_zero_mul_isBigOInProbabilityAt {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : ∀ n, Ω n → ℝ} (hX : TendstoInProbAtTop P X 0)
    (hY : IsBigOInProbabilityAt atTop P Y (fun _ ↦ 1)) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω * Y n ω) 0 := by
  rw [tendstoInProbAtTop_zero_iff]
  have hmul := tendsto_measureReal_mul_ge_zero_of_isBigOInProbabilityAt hY
    ((tendstoInProbAtTop_zero_iff P X).mp hX)
  exact fun ε hε ↦ (hmul ε hε).congr fun n ↦ congrArg (P n).real <| Set.ext fun ω ↦ by
    simp only [mem_ofPred_eq, mul_comm (Y n ω) (X n ω)]

lemma isBigOInProbabilityAt_mul_tendstoInProbAtTop_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : ∀ n, Ω n → ℝ} (hX : IsBigOInProbabilityAt atTop P X (fun _ ↦ 1))
    (hY : TendstoInProbAtTop P Y 0) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω * Y n ω) 0 :=
  (tendstoInProbAtTop_zero_mul_isBigOInProbabilityAt hY hX).congr
    (Eventually.of_forall fun _ _ ↦ mul_comm _ _)

lemma TendstoInProbAtTop.mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hX : TendstoInProbAtTop P X c₁) (hY : TendstoInProbAtTop P Y c₂) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω * Y n ω) (c₁ * c₂) := by
  have h1 := tendstoInProbAtTop_zero_mul_isBigOInProbabilityAt
    ((tendstoInProbAtTop_iff_sub_zero P X c₁).mp hX) hY.isBigOInProbabilityAt
  have h2 : TendstoInProbAtTop P (fun n ω ↦ c₁ * (Y n ω - c₂)) 0 := by
    simpa only [mul_zero] using ((tendstoInProbAtTop_iff_sub_zero P Y c₂).mp hY).const_mul c₁
  rw [tendstoInProbAtTop_iff_sub_zero]
  exact (h1.add_zero h2).congr (Eventually.of_forall fun n ω ↦ by ring)

lemma TendstoInProbAtTop.mul_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {a : ℕ → ℝ}
    {c a₀ : ℝ} (hX : TendstoInProbAtTop P X c) (ha : Tendsto a atTop (𝓝 a₀)) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω * a n) (c * a₀) :=
  hX.mul (tendstoInProbAtTop_of_tendsto P ha)

lemma TendstoInProbAtTop.tendsto_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {a : ℕ → ℝ} {X : ∀ n, Ω n → ℝ}
    {a₀ c : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hX : TendstoInProbAtTop P X c) :
    TendstoInProbAtTop P (fun n ω ↦ a n * X n ω) (a₀ * c) :=
  (tendstoInProbAtTop_of_tendsto P ha).mul hX

lemma TendstoInProbAtTop.abs {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) : TendstoInProbAtTop P (fun n ω ↦ |X n ω|) |c| := fun ε hε ↦
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX ε hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦
      hω.trans (abs_abs_sub_abs_le_abs_sub (X n ω) c))

lemma TendstoInProbAtTop.sqrt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hX : TendstoInProbAtTop P X c) :
    TendstoInProbAtTop P (fun n ω ↦ Real.sqrt (X n ω)) (Real.sqrt c) := fun ε hε ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hX (ε ^ 2) (sq_pos_of_pos hε)) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_)
  change ε ≤ |Real.sqrt (X n ω) - Real.sqrt c| at hω
  have hsq : |Real.sqrt (X n ω) - Real.sqrt c| ^ 2 ≤ |X n ω - c| := by
    by_cases hx : 0 ≤ X n ω
    · have hsum : |Real.sqrt (X n ω) - Real.sqrt c| ≤ Real.sqrt (X n ω) + Real.sqrt c :=
        abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (X n ω), Real.sqrt_nonneg c],
          by linarith [Real.sqrt_nonneg (X n ω), Real.sqrt_nonneg c]⟩
      calc |Real.sqrt (X n ω) - Real.sqrt c| ^ 2
          = |Real.sqrt (X n ω) - Real.sqrt c| * |Real.sqrt (X n ω) - Real.sqrt c| := sq _
        _ ≤ |Real.sqrt (X n ω) - Real.sqrt c| * (Real.sqrt (X n ω) + Real.sqrt c) :=
            mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = |(Real.sqrt (X n ω) - Real.sqrt c) * (Real.sqrt (X n ω) + Real.sqrt c)| := by
            rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        _ = |X n ω - c| := by
            rw [show (Real.sqrt (X n ω) - Real.sqrt c) * (Real.sqrt (X n ω) + Real.sqrt c) =
              Real.sqrt (X n ω) ^ 2 - Real.sqrt c ^ 2 by ring, Real.sq_sqrt hx, Real.sq_sqrt hc]
    · have hx_lt : X n ω < 0 := not_le.mp hx
      rw [Real.sqrt_eq_zero_of_nonpos hx_lt.le, zero_sub, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc, abs_of_nonpos (by linarith)]
      linarith
  exact (pow_le_pow_left₀ hε.le hω 2).trans hsq

/-- Function-style wrapper for `TendstoInProbAtTop.sqrt`. -/
lemma sqrt_tendstoInProbAtTop {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hX : TendstoInProbAtTop P X c) :
    TendstoInProbAtTop P (fun n ω ↦ Real.sqrt (X n ω)) (Real.sqrt c) :=
  hX.sqrt hc

lemma TendstoInProbAtTop.inv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hX : TendstoInProbAtTop P X c) :
    TendstoInProbAtTop P (fun n ω ↦ (X n ω)⁻¹) c⁻¹ := fun ε hε ↦ by
  let δ : ℝ := min (|c| / 2) (ε * c ^ 2 / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hX δ (lt_min (half_pos (abs_pos.mpr hc)) (by positivity)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_)
  by_contra hlt; simp only [mem_ofPred_eq, not_le] at hlt
  have h1 : |X n ω - c| < |c| / 2 := hlt.trans_le (min_le_left _ _)
  have h2 : |X n ω - c| < ε * c ^ 2 / 2 := hlt.trans_le (min_le_right _ _)
  have hx_abs : |c| / 2 < |X n ω| := by
    linarith [abs_sub_abs_le_abs_sub c (X n ω), abs_sub_comm c (X n ω)]
  have hx_ne : X n ω ≠ 0 := abs_pos.mp (lt_trans (half_pos (abs_pos.mpr hc)) hx_abs)
  have hden : c ^ 2 / 2 < |X n ω| * |c| := by
    calc c ^ 2 / 2 = |c| / 2 * |c| := by rw [← sq_abs c, sq, div_mul_eq_mul_div]
      _ < |X n ω| * |c| := mul_lt_mul_of_pos_right hx_abs (abs_pos.mpr hc)
  have hbound : |X n ω - c| / (|X n ω| * |c|) < ε := by
    rw [div_lt_iff₀ (mul_pos (abs_pos.mpr hx_ne) (abs_pos.mpr hc))]
    calc |X n ω - c| < ε * c ^ 2 / 2 := h2
      _ = ε * (c ^ 2 / 2) := by ring
      _ < ε * (|X n ω| * |c|) := mul_lt_mul_of_pos_left hden hε
  simp only [mem_ofPred_eq] at hω
  rw [inv_sub_inv hx_ne hc, abs_div, abs_sub_comm, abs_mul] at hω
  exact not_lt.mpr hω hbound

lemma TendstoInProbAtTop.div {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ≠ 0) (hX : TendstoInProbAtTop P X c₁) (hY : TendstoInProbAtTop P Y c₂) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω / Y n ω) (c₁ / c₂) := by
  simpa only [div_eq_mul_inv] using hX.mul (hY.inv hc₂)

lemma TendstoInProbAtTop.div_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) (hY : TendstoInProbAtTop P Y 1) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω / Y n ω) c :=
  (hX.div one_ne_zero hY).congr_lim (_root_.div_one c)

/-- Continuous-mapping Slutsky ratio $X_n / Y_n \xrightarrow{\mathbb{P}} c$ when
$X_n \xrightarrow{\mathbb{P}} c$ and $Y_n \xrightarrow{\mathbb{P}} 1$. -/
lemma div_tendstoInProbAtTop_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : TendstoInProbAtTop P X c) (hY : TendstoInProbAtTop P Y 1) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω / Y n ω) c :=
  hX.div_one hY

lemma TendstoInProbAtTop.div_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {a : ℕ → ℝ}
    {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (hX : TendstoInProbAtTop P X c₁) (ha : Tendsto a atTop (𝓝 c₂)) :
    TendstoInProbAtTop P (fun n ω ↦ X n ω / a n) (c₁ / c₂) :=
  hX.div hc₂ (tendstoInProbAtTop_of_tendsto P ha)

lemma tendsto_div_tendstoInProbAtTop {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {a : ℕ → ℝ} {Y : ∀ n, Ω n → ℝ}
    {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (ha : Tendsto a atTop (𝓝 c₁)) (hY : TendstoInProbAtTop P Y c₂) :
    TendstoInProbAtTop P (fun n ω ↦ a n / Y n ω) (c₁ / c₂) :=
  (tendstoInProbAtTop_of_tendsto P ha).div hc₂ hY

end TendstoInProbAtTop

/-! ### 2. Asymptotic Hájek Dominance (`asm:hajek_dominance`, `lem:Hajek_Dominance`) -/

section HajekDominance

/-- Asymptotic Hájek dominance condition (`asm:hajek_dominance`):
eventually $1 \le s_n$, $s_n / n \to 0$, $\zeta_{s,\omega}^1 > 0$ eventually, and
$\frac{s_n}{n}(\frac{\zeta_{s_n}^{s_n}}{s_n \zeta_{s,\omega}^1} - 1) \to 0$. -/
def IsAsymptoticHajekDominance {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ s n) ∧
    Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
    Tendsto (fun n : ℕ ↦ ((s n : ℝ) / (n : ℝ)) *
      (zetaFullVar (μ n) (ν n) (s n) (h n) /
        ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1)) atTop (𝓝 0)

/-- Unfolding lemma for `IsAsymptoticHajekDominance`. -/
lemma isAsymptoticHajekDominance_def {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) :
    IsAsymptoticHajekDominance s μ ν h =
      ((∀ᶠ n in atTop, 1 ≤ s n) ∧
        Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
        Tendsto (fun n : ℕ ↦ ((s n : ℝ) / (n : ℝ)) *
          (zetaFullVar (μ n) (ν n) (s n) (h n) /
            ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1)) atTop (𝓝 0)) :=
  (rfl)

/-- Equivalence characterization for `IsAsymptoticHajekDominance`. -/
@[grind =]
lemma isAsymptoticHajekDominance_iff {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) :
    IsAsymptoticHajekDominance s μ ν h ↔
      (∀ᶠ n in atTop, 1 ≤ s n) ∧
        Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
        Tendsto (fun n : ℕ ↦ ((s n : ℝ) / (n : ℝ)) *
          (zetaFullVar (μ n) (ν n) (s n) (h n) /
            ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1)) atTop (𝓝 0) :=
  Iff.rfl

/-- Equivalent formulation of `IsAsymptoticHajekDominance` with `zetaOverlapCov ... 1` when
$2 \le s_n$ eventually. -/
theorem isAsymptoticHajekDominance_iff_zetaOverlapCov {α β : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ)
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n))) :
    IsAsymptoticHajekDominance s μ ν h ↔
      Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, 0 < zetaOverlapCov (μ n) (ν n) (s n) 1 (h n)) ∧
        Tendsto (fun n : ℕ ↦ ((s n : ℝ) / (n : ℝ)) *
          (zetaFullVar (μ n) (ν n) (s n) (h n) /
            ((s n : ℝ) * zetaOverlapCov (μ n) (ν n) (s n) 1 (h n)) - 1)) atTop (𝓝 0) := by
  have heq : ∀ᶠ n in atTop,
      zetaOverlapCov (μ n) (ν n) (s n) 1 (h n) = hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
    filter_upwards [hμ, hν, hs2, hh_meas, hh2] with n _ _ hsn hm h2
    exact zetaOverlapCov_one_eq_hoeffdingProjVar (μ n) (ν n) hsn hm h2
  rw [isAsymptoticHajekDominance_iff]
  constructor
  · rintro ⟨_, hso, hv, ht⟩
    refine ⟨hso, heq.and hv |>.mono fun _ ⟨hqn, hvn⟩ ↦ hqn ▸ hvn, ?_⟩
    exact ht.congr' (heq.mono fun n hqn ↦ by dsimp only; rw [hqn])
  · rintro ⟨hso, hv, ht⟩
    refine ⟨hs2.mono fun _ hsn ↦ by omega, hso,
      heq.and hv |>.mono fun _ ⟨hqn, hvn⟩ ↦ hqn.symm ▸ hvn, ?_⟩
    exact ht.congr' (heq.mono fun n hqn ↦ by dsimp only; rw [← hqn])

lemma IsAsymptoticHajekDominance.eventually_le_sampleSize {α β : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] {s : ℕ → ℕ}
    {μ : ∀ n, Measure (α n)} {ν : ∀ n, Measure (β n)}
    {h : ∀ n, (Fin (s n) → α n) → β n → ℝ} (hH : IsAsymptoticHajekDominance s μ ν h) :
    ∀ᶠ n in atTop, s n ≤ n := by
  filter_upwards [eventually_ge_atTop 1,
    (Metric.tendsto_nhds.mp hH.2.1) 1 zero_lt_one] with n hn hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact_mod_cast ((div_lt_one (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp hlt).le

private lemma prod_range_nonneg_le_one {g : ℕ → ℝ} {m : ℕ}
    (hg : ∀ k < m, 0 ≤ g k ∧ g k ≤ 1) :
    0 ≤ (∏ k ∈ Finset.range m, g k) ∧ (∏ k ∈ Finset.range m, g k) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rcases ih (fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)) with ⟨h0, h1⟩
      rcases hg m (Nat.lt_succ_self m) with ⟨hm0, hm1⟩
      rw [Finset.prod_range_succ]
      exact ⟨mul_nonneg h0 hm0,
        ((mul_le_mul_of_nonneg_right h1 hm0).trans_eq (one_mul _)).trans hm1⟩

private lemma choose_div_choose_le_sq_div_sq {j s n : ℕ} (hj : 2 ≤ j) (hjs : j ≤ s)
    (hsn : s ≤ n) :
    (s.choose j : ℝ) / (n.choose j : ℝ) ≤ (s : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hjf_pos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
  let f : ℕ → ℝ := fun k ↦ ((s : ℝ) - k) / ((n : ℝ) - k)
  have hdesc_eq : ∀ a, j ≤ a →
      (a.choose j : ℝ) * j.factorial = ∏ k ∈ Finset.range j, ((a : ℝ) - k) := fun a hja ↦ by
    have h1 : ((a.descFactorial j : ℕ) : ℝ) = (a.choose j : ℝ) * j.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
    rw [← h1, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun k hk ↦ Nat.cast_sub ((Finset.mem_range.mp hk).le.trans hja)
  have hdesc : (s.choose j : ℝ) / (n.choose j : ℝ) = ∏ k ∈ Finset.range j, f k := by
    rw [← mul_div_mul_right _ _ hjf_pos.ne', hdesc_eq s hjs, hdesc_eq n (hjs.trans hsn),
      Finset.prod_div_distrib]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hterm : ∀ k < m + 2, 0 ≤ f k ∧ f k ≤ 1 := fun k hk ↦ by
    have hks : (k : ℝ) ≤ s := by exact_mod_cast hk.le.trans hjs
    have hkn : (k : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hk (hjs.trans hsn)
    have hden : 0 < (n : ℝ) - k := sub_pos.mpr hkn
    exact ⟨div_nonneg (sub_nonneg.mpr hks) hden.le,
      (div_le_one hden).mpr (sub_le_sub_right (by exact_mod_cast hsn) _)⟩
  have htail := prod_range_nonneg_le_one (g := fun x ↦ f (x + 1 + 1)) (m := m)
    fun x hx ↦ hterm (x + 1 + 1) (by omega)
  have h1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hf1 : f (0 + 1) ≤ (s : ℝ) / (n : ℝ) := by
    dsimp only [f]; push_cast
    rw [div_le_div_iff₀ h1_pos hn_pos]
    have hsn_r : (s : ℝ) ≤ n := by exact_mod_cast hsn
    linarith
  have h12 : (∏ x ∈ Finset.range m, f (x + 1 + 1)) * f (0 + 1) ≤ (s : ℝ) / (n : ℝ) :=
    ((mul_le_mul_of_nonneg_right htail.2 (hterm (0 + 1) (by omega)).1).trans_eq
      (one_mul _)).trans hf1
  have hf0 : f 0 = (s : ℝ) / (n : ℝ) := by dsimp only [f]; simp
  rw [hdesc, Finset.prod_range_succ', Finset.prod_range_succ']
  calc (∏ x ∈ Finset.range m, f (x + 1 + 1)) * f (0 + 1) * f 0
      ≤ ((s : ℝ) / (n : ℝ)) * f 0 := mul_le_mul_of_nonneg_right h12 (hterm 0 (by omega)).1
    _ = (s : ℝ) ^ 2 / (n : ℝ) ^ 2 := by rw [hf0]; ring

/-- Finite-sample sandwich inequality for the variance of a complete generalized $U$-statistic
when $2 \le s_n \le n$ and $\zeta_{s,\omega}^1 > 0$. -/
theorem eventually_variance_completeGenUStat_bounds {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hsn : ∀ᶠ n in atTop, s n ≤ n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hζ₁ : ∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) :
    ∀ᶠ n in atTop,
      0 < Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] ∧
      1 ≤ (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
      (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ≤
        1 + ((s n : ℝ) / (n : ℝ)) *
          (zetaFullVar (μ n) (ν n) (s n) (h n) /
            ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1) := by
  filter_upwards [hD, hs2, hsn, hh_meas, hh_sym, hh2, hζ₁] with n hDn hs2n hsn_n hm hsym h2 hζ1n
  have := hDn.prob_P; have := hDn.prob_μ; have := hDn.prob_ν
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s n := Nat.cast_pos.mpr (by omega)
  have hvar := variance_completeGenUStat_eq_decomp hDn hsn_n hm hsym h2
  have hzeta := zetaFullVar_eq_sum_hoeffdingProjVar (μ n) (ν n) (s n) hm hsym h2
  have hico : Finset.Ico 1 2 = {1} := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.Ico_succ_singleton]
  have hsplit_v : ∑ j ∈ Finset.Ico 1 (s n),
      ((s n).choose j : ℝ) ^ 2 * (n.choose j : ℝ)⁻¹ * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j =
      (s n : ℝ) ^ 2 / (n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 +
      ∑ j ∈ Finset.Ico 2 (s n), ((s n).choose j : ℝ) ^ 2 * (n.choose j : ℝ)⁻¹ *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) j := by
    rw [← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 2) hs2n, hico]
    simp [Nat.choose_one_right, div_eq_mul_inv]
  have hsplit_z : ∑ j ∈ Finset.Ico 1 (s n),
      ((s n).choose j : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j =
      (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 +
      ∑ j ∈ Finset.Ico 2 (s n),
        ((s n).choose j : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j := by
    rw [← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 2) hs2n, hico]
    simp [Nat.choose_one_right]
  have hV_nn : ∀ j, 0 ≤ hoeffdingProjVar (μ n) (ν n) (s n) (h n) j := fun j ↦ by
    rw [hoeffdingProjVar_def]; exact variance_nonneg _ _
  have hT_nn : 0 ≤ hoeffdingTopVar (μ n) (ν n) (s n) (h n) := by
    rw [hoeffdingTopVar_def]; exact variance_nonneg _ _
  have hscale_pos :
      0 < (s n : ℝ) ^ 2 / (n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by positivity
  have hlb : (s n : ℝ) ^ 2 / (n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ≤
      Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] := by
    rw [hvar, hsplit_v, add_assoc]
    exact le_add_of_nonneg_right <| add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hV_nn j))
      (mul_nonneg (by positivity) hT_nn)
  have hub_sum : ∑ j ∈ Finset.Ico 2 (s n), ((s n).choose j : ℝ) ^ 2 * (n.choose j : ℝ)⁻¹ *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) j ≤
      (s n : ℝ) ^ 2 / (n : ℝ) ^ 2 * ∑ j ∈ Finset.Ico 2 (s n),
        ((s n).choose j : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_mem := Finset.mem_Ico.mp hj
    have hch := choose_div_choose_le_sq_div_sq hj_mem.1 hj_mem.2.le hsn_n
    rw [show ((s n).choose j : ℝ) ^ 2 * (n.choose j : ℝ)⁻¹ *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) j =
      (((s n).choose j : ℝ) / (n.choose j : ℝ)) *
        (((s n).choose j : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j) from by ring]
    exact mul_le_mul_of_nonneg_right hch (mul_nonneg (Nat.cast_nonneg _) (hV_nn j))
  have hub_top : (n.choose (s n) : ℝ)⁻¹ * hoeffdingTopVar (μ n) (ν n) (s n) (h n) ≤
      (s n : ℝ) ^ 2 / (n : ℝ) ^ 2 * hoeffdingTopVar (μ n) (ν n) (s n) (h n) := by
    have hch := choose_div_choose_le_sq_div_sq hs2n le_rfl hsn_n
    rw [Nat.choose_self, Nat.cast_one, one_div] at hch
    exact mul_le_mul_of_nonneg_right hch hT_nn
  have hub : Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω)
        (fun e ↦ W n e ω); P n] ≤
      (s n : ℝ) ^ 2 / (n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 +
      (s n : ℝ) ^ 2 / (n : ℝ) ^ 2 * (zetaFullVar (μ n) (ν n) (s n) (h n) -
        (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) := by
    rw [hvar, hsplit_v, add_assoc]
    refine add_le_add le_rfl ?_
    calc (∑ j ∈ Finset.Ico 2 (s n), ((s n).choose j : ℝ) ^ 2 * (n.choose j : ℝ)⁻¹ *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) j) +
          (n.choose (s n) : ℝ)⁻¹ * hoeffdingTopVar (μ n) (ν n) (s n) (h n)
        ≤ (s n : ℝ) ^ 2 / (n : ℝ) ^ 2 * (∑ j ∈ Finset.Ico 2 (s n),
            ((s n).choose j : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j) +
          (s n : ℝ) ^ 2 / (n : ℝ) ^ 2 * hoeffdingTopVar (μ n) (ν n) (s n) (h n) :=
            add_le_add hub_sum hub_top
      _ = (s n : ℝ) ^ 2 / (n : ℝ) ^ 2 * (zetaFullVar (μ n) (ν n) (s n) (h n) -
            (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) := by
          rw [← mul_add, hzeta, hsplit_z]; ring
  have hratio_eq : (n : ℝ) / (s n : ℝ) ^ 2 *
      (Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) =
      Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] /
        ((s n : ℝ) ^ 2 / (n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) := by
    field_simp [hn_pos.ne', hs_pos.ne', hζ1n.ne']
  refine ⟨lt_of_lt_of_le hscale_pos hlb, ?_, ?_⟩
  · rw [hratio_eq]; exact (one_le_div hscale_pos).mpr hlb
  · rw [hratio_eq, div_le_iff₀ hscale_pos]
    refine hub.trans_eq (by field_simp [hn_pos.ne', hs_pos.ne', hζ1n.ne'])

/-- Dominance of the Hájek projection variance (`lem:Hajek_Dominance`):
under `IsAsymptoticHajekDominance` and $2 \le s_n$ eventually, the variance of the complete
generalized $U$-statistic is positive eventually and asymptotically equals
$(s_n^2 / n) \zeta_{s,\omega}^1$. -/
theorem tendsto_variance_completeGenUStat_div {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h) :
    (∀ᶠ n in atTop,
        0 < Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n]) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) atTop (𝓝 1) := by
  have hb := eventually_variance_completeGenUStat_bounds P μ ν s Z W h hD hs2
    hH.eventually_le_sampleSize hh_meas hh_sym hh2 hH.2.2.1
  refine ⟨hb.mono fun _ h ↦ h.1, ?_⟩
  have htop : Tendsto (fun n : ℕ ↦ 1 + ((s n : ℝ) / (n : ℝ)) *
      (zetaFullVar (μ n) (ν n) (s n) (h n) /
        ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1)) atTop (𝓝 1) := by
    simpa only [_root_.add_zero] using tendsto_const_nhds.add hH.2.2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hb.mono fun _ h ↦ h.2.1) (hb.mono fun _ h ↦ h.2.2)

/-- Equivalent `zetaOverlapCov` form of `tendsto_variance_completeGenUStat_div`. -/
theorem tendsto_variance_completeGenUStat_div_zetaOverlapCov {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
      (Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] /
        zetaOverlapCov (μ n) (ν n) (s n) 1 (h n))) atTop (𝓝 1) := by
  refine (tendsto_variance_completeGenUStat_div P μ ν s Z W h hD hs2 hh_meas hh_sym hh2 hH).2.congr'
    ?_
  filter_upwards [hD, hs2, hh_meas, hh2] with n hDn hsn hm h2
  have := hDn.prob_μ; have := hDn.prob_ν
  rw [zetaOverlapCov_one_eq_hoeffdingProjVar (μ n) (ν n) hsn hm h2]

end HajekDominance

/-! ### 3. Row-wise $L^r$ Square-LLN Condition (`asm:row_Lr`) and Moment-Bound Remark -/

section RowLrCondition

/-- Row-wise $L^r$ square-LLN condition (`asm:row_Lr`):
eventually $\zeta_{s,\omega}^1 > 0$, and there exists $r \in (1, 2]$ such that
$W_{n,1}^r = (h_s^{(1)}(Z_1)^2 / \zeta_{s,\omega}^1)^r$ is integrable eventually and
$\mathbb{E}[W_{n,1}^r] / n^{r - 1} \to 0$. -/
def IsRowLrCondition {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
    ∃ r : ℝ, 1 < r ∧ r ≤ 2 ∧
      (∀ᶠ n in atTop, Integrable (fun z : α n ↦
        (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r) (μ n)) ∧
      Tendsto (fun n : ℕ ↦ (∫ z : α n,
        (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r ∂(μ n)) /
        (n : ℝ) ^ (r - 1)) atTop (𝓝 0)

/-- Unfolding lemma for `IsRowLrCondition`. -/
lemma isRowLrCondition_def {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) :
    IsRowLrCondition s μ ν h =
      ((∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
        ∃ r : ℝ, 1 < r ∧ r ≤ 2 ∧
          (∀ᶠ n in atTop, Integrable (fun z : α n ↦
            (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r) (μ n)) ∧
          Tendsto (fun n : ℕ ↦ (∫ z : α n,
            (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r ∂(μ n)) /
            (n : ℝ) ^ (r - 1)) atTop (𝓝 0)) :=
  (rfl)

/-- Equivalence characterization for `IsRowLrCondition`. -/
@[grind =]
lemma isRowLrCondition_iff {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) :
    IsRowLrCondition s μ ν h ↔
      (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
        ∃ r : ℝ, 1 < r ∧ r ≤ 2 ∧
          (∀ᶠ n in atTop, Integrable (fun z : α n ↦
            (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r) (μ n)) ∧
          Tendsto (fun n : ℕ ↦ (∫ z : α n,
            (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r ∂(μ n)) /
            (n : ℝ) ^ (r - 1)) atTop (𝓝 0) :=
  Iff.rfl

private lemma rpow_sq_div_eq {x v η : ℝ} (hv : 0 < v) :
    (x ^ 2 / v) ^ (1 + η / 2) = |x| ^ (2 + η) / v ^ (1 + η / 2) := by
  rw [Real.div_rpow (sq_nonneg x) hv.le, ← sq_abs x, ← Real.rpow_two |x|,
    ← Real.rpow_mul (abs_nonneg x), show (2 : ℝ) * (1 + η / 2) = 2 + η by ring]

/-- Sufficient standardized $(2 + \eta)$-moment condition for `IsRowLrCondition` with
$\eta \in (0, 2]$ and $r = 1 + \eta / 2$. -/
theorem isRowLrCondition_of_standardized_moment_bound {α β : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ)
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) {η C : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 2)
    (hζ₁ : ∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
    (hInt : ∀ᶠ n in atTop, Integrable (fun z : α n ↦
      |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + η) /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ^ (1 + η / 2)) (μ n))
    (hBound : ∀ᶠ n in atTop, (∫ z : α n,
      |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + η) /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ^ (1 + η / 2) ∂(μ n)) ≤ C) :
    IsRowLrCondition s μ ν h := by
  refine ⟨hζ₁, 1 + η / 2, by linarith, by linarith, ?_, ?_⟩
  · filter_upwards [hζ₁, hInt] with n hζn hIn
    exact hIn.congr (Eventually.of_forall fun z ↦ (rpow_sq_div_eq hζn).symm)
  · have hC_tend : Tendsto (fun n : ℕ ↦ max C 0 / (n : ℝ) ^ ((1 + η / 2 : ℝ) - 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by linarith : 0 < (1 + η / 2 : ℝ) - 1)).comp
          tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tend ?_ ?_
    · filter_upwards [hζ₁] with n hζn
      exact div_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (div_nonneg (sq_nonneg _) hζn.le) _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · filter_upwards [hζ₁, hBound] with n hζn hbn
      have heq : (∫ z : α n, (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ (1 + η / 2) ∂(μ n)) =
          ∫ z : α n, |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + η) /
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ^ (1 + η / 2) ∂(μ n) :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ rpow_sq_div_eq hζn)
      rw [heq]
      exact div_le_div_of_nonneg_right (hbn.trans (le_max_left C 0))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Corollary of `isRowLrCondition_of_standardized_moment_bound` stated via `BddAbove (Set.range _)`
for $\sup_n < \infty$. -/
theorem isRowLrCondition_of_standardized_moment_bddAbove {α β : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ)
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 2)
    (hζ₁ : ∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
    (hInt : ∀ᶠ n in atTop, Integrable (fun z : α n ↦
      |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + η) /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ^ (1 + η / 2)) (μ n))
    (hBdd : BddAbove (Set.range fun n ↦ ∫ z : α n,
      |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + η) /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ^ (1 + η / 2) ∂(μ n))) :
    IsRowLrCondition s μ ν h := by
  obtain ⟨C, hC⟩ := hBdd
  exact isRowLrCondition_of_standardized_moment_bound s μ ν h hη0 hη2 hζ₁ hInt
    (Eventually.of_forall fun n ↦ hC ⟨n, rfl⟩)

/-- Extension of `isRowLrCondition_of_standardized_moment_bound` to arbitrary $\eta > 0$ using
$r = \min(1 + \eta / 2, 2)$ and $t^r \le 1 + t^{1 + \eta / 2}$. -/
theorem isRowLrCondition_of_standardized_moment_bound_pos {α β : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ)
    (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) {η C : ℝ} (hη0 : 0 < η)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hζ₁ : ∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
    (hInt : ∀ᶠ n in atTop, Integrable (fun z : α n ↦
      |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + η) /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ^ (1 + η / 2)) (μ n))
    (hBound : ∀ᶠ n in atTop, (∫ z : α n,
      |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + η) /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ^ (1 + η / 2) ∂(μ n)) ≤ C) :
    IsRowLrCondition s μ ν h := by
  let r : ℝ := min (1 + η / 2) 2
  have hr1 : 1 < r := lt_min (by linarith) (by norm_num)
  have hr2 : r ≤ 2 := min_le_right _ _
  have hr_le : r ≤ 1 + η / 2 := min_le_left _ _
  have hpt_le : ∀ t : ℝ, 0 ≤ t → t ^ r ≤ 1 + t ^ (1 + η / 2) := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · exact ((Real.rpow_le_rpow ht ht1 (by linarith)).trans_eq (Real.one_rpow r)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ht _))
    · exact (Real.rpow_le_rpow_of_exponent_le (not_le.mp ht1).le hr_le).trans
        (le_add_of_nonneg_left zero_le_one)
  have hr_int : ∀ᶠ n in atTop, Integrable (fun z : α n ↦
      (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r) (μ n) := by
    filter_upwards [hμ, hν, hh_meas, hζ₁, hInt] with n _ _ hm hζn hIn
    have hk_meas : Measurable (fun z : α n ↦
        (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r) :=
      ((((measurable_hoeffdingKernel (μ n) (ν n) hm 1).comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_id)).pow_const 2).div_const _).pow
        measurable_const
    refine ((integrable_const (1 : ℝ)).add hIn).mono' hk_meas.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hnn := div_nonneg (sq_nonneg (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)))
      hζn.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn r)]
    exact (hpt_le _ hnn).trans_eq (by rw [rpow_sq_div_eq hζn]; rfl)
  refine ⟨hζ₁, r, hr1, hr2, hr_int, ?_⟩
  have hC_tend : Tendsto (fun n : ℕ ↦ (1 + max C 0) / (n : ℝ) ^ (r - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (sub_pos.mpr hr1)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tend ?_ ?_
  · filter_upwards [hζ₁] with n hζn
    exact div_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (div_nonneg (sq_nonneg _) hζn.le) _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · filter_upwards [hμ, hζ₁, hInt, hr_int, hBound] with n _ hζn hIn hrIn hbn
    have hint_le : ∫ z : α n, (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r ∂(μ n) ≤ 1 + max C 0 := by
      have hmono := integral_mono hrIn ((integrable_const (1 : ℝ)).add hIn) fun z ↦
        (hpt_le _ (div_nonneg (sq_nonneg _) hζn.le)).trans_eq (by rw [rpow_sq_div_eq hζn]; rfl)
      have hadd := integral_add (integrable_const (1 : ℝ)) hIn
      dsimp only [Pi.add_apply] at hmono hadd
      rw [hadd, integral_const, probReal_univ, one_smul] at hmono
      exact hmono.trans (add_le_add le_rfl (hbn.trans (le_max_left C 0)))
    exact div_le_div_of_nonneg_right hint_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end RowLrCondition

/-! ### 4. Asymptotically-Sufficient Sampling Condition (`asm:AS_Sampling`) -/

section AsymptoticallySufficientSampling

/-- Asymptotically-sufficient sampling condition (`asm:AS_Sampling`):
eventually $1 \le s_n$, $0 < N_n \le \binom{n}{s_n}$, $\zeta_{s,\omega}^1 > 0$ eventually, and
$\frac{n}{N_n s_n \zeta_{s,\omega}^1} \to 0$. -/
def IsAsymptoticallySufficientSampling {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) (N : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ s n) ∧
    (∀ᶠ n in atTop, 0 < N n) ∧
    (∀ᶠ n in atTop, N n ≤ (n.choose (s n) : ℝ)) ∧
    (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
    Tendsto (fun n : ℕ ↦
      (n : ℝ) / (N n * (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) atTop (𝓝 0)

/-- Unfolding lemma for `IsAsymptoticallySufficientSampling`. -/
lemma isAsymptoticallySufficientSampling_def {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) (N : ℕ → ℝ) :
    IsAsymptoticallySufficientSampling s μ ν h N =
      ((∀ᶠ n in atTop, 1 ≤ s n) ∧
        (∀ᶠ n in atTop, 0 < N n) ∧
        (∀ᶠ n in atTop, N n ≤ (n.choose (s n) : ℝ)) ∧
        (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
        Tendsto (fun n : ℕ ↦
          (n : ℝ) / (N n * (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1))
          atTop (𝓝 0)) :=
  (rfl)

/-- Equivalence characterization for `IsAsymptoticallySufficientSampling`. -/
@[grind =]
lemma isAsymptoticallySufficientSampling_iff {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ) (N : ℕ → ℝ) :
    IsAsymptoticallySufficientSampling s μ ν h N ↔
      (∀ᶠ n in atTop, 1 ≤ s n) ∧
        (∀ᶠ n in atTop, 0 < N n) ∧
        (∀ᶠ n in atTop, N n ≤ (n.choose (s n) : ℝ)) ∧
        (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
        Tendsto (fun n : ℕ ↦
          (n : ℝ) / (N n * (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1))
          atTop (𝓝 0) :=
  Iff.rfl

/-- `IsAsymptoticallySufficientSampling` gives $(\zeta_{s,\omega}^1)^{-1} = o(N_n s_n / n)$,
matching `hζ₁_littleO` in `BinomialCountBounds.incomplZeroCountCenteringTransfer`. -/
theorem IsAsymptoticallySufficientSampling.inv_hoeffdingProjVar_isLittleO {α β : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] {s : ℕ → ℕ}
    {μ : ∀ n, Measure (α n)} {ν : ∀ n, Measure (β n)}
    {h : ∀ n, (Fin (s n) → α n) → β n → ℝ} {N : ℕ → ℝ}
    (hAS : IsAsymptoticallySufficientSampling s μ ν h N) :
    (fun n ↦ (hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)⁻¹) =o[atTop]
      (fun n ↦ N n * (s n : ℝ) / (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine hAS.2.2.2.2.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hAS.1, hAS.2.1, hAS.2.2.2.1] with
        n hn hsn hNn hζn
    field_simp [(Nat.cast_pos.mpr hn).ne', (Nat.cast_pos.mpr hsn).ne', hNn.ne', hζn.ne']
  · filter_upwards [eventually_ge_atTop 1, hAS.1, hAS.2.1] with n hn hsn hNn heq
    have hpos : 0 < N n * (s n : ℝ) / (n : ℝ) :=
      div_pos (mul_pos hNn (Nat.cast_pos.mpr hsn)) (Nat.cast_pos.mpr hn)
    linarith

/-- When $s_n \zeta_{s,\omega}^1$ is bounded above, `IsAsymptoticallySufficientSampling` implies
$N_n / n \to \infty$. -/
theorem IsAsymptoticallySufficientSampling.tendsto_div_natCast_atTop_of_eventually_le
    {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] {s : ℕ → ℕ}
    {μ : ∀ n, Measure (α n)} {ν : ∀ n, Measure (β n)}
    {h : ∀ n, (Fin (s n) → α n) → β n → ℝ} {N : ℕ → ℝ}
    (hAS : IsAsymptoticallySufficientSampling s μ ν h N) {C : ℝ}
    (hC : ∀ᶠ n in atTop, (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ≤ C) :
    Tendsto (fun n : ℕ ↦ N n / (n : ℝ)) atTop atTop := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / N n) atTop (𝓝 0) := by
    let C' := max C 1
    have htop : Tendsto (fun n : ℕ ↦ C' * ((n : ℝ) /
        (N n * (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hAS.2.2.2.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (hAS.2.1.mono fun _ hNn ↦ by positivity) ?_
    filter_upwards [hAS.1, hAS.2.1, hAS.2.2.2.1, hC] with n hsn hNn hζn hCn
    have hs_pos : 0 < (s n : ℝ) := Nat.cast_pos.mpr hsn
    have hq_nn : 0 ≤ (n : ℝ) /
        (N n * (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) :=
      div_nonneg (Nat.cast_nonneg n) (mul_pos (mul_pos hNn hs_pos) hζn).le
    calc (n : ℝ) / N n
        = ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) *
            ((n : ℝ) / (N n * (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) := by
            field_simp [hNn.ne', hs_pos.ne', hζn.ne']
      _ ≤ C' * ((n : ℝ) / (N n * (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) :=
            mul_le_mul_of_nonneg_right (hCn.trans (le_max_left _ _)) hq_nn
  refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hinv, ?_⟩)).congr' ?_
  · filter_upwards [eventually_ge_atTop 1, hAS.2.1] with n hn hNn
    exact div_pos (Nat.cast_pos.mpr hn) hNn
  · filter_upwards with n; simp [inv_div]

/-- When $2 \le s_n$ and $\zeta_{s_n}^{s_n}$ is bounded above, `IsAsymptoticallySufficientSampling`
implies $N_n / n \to \infty$, matching `hN_div_n` in
`BinomialCountBounds.incomplZeroCountCenteringTransfer`. -/
theorem IsAsymptoticallySufficientSampling.tendsto_div_natCast_atTop_of_zetaFullVar_le
    {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)] {s : ℕ → ℕ}
    {μ : ∀ n, Measure (α n)} {ν : ∀ n, Measure (β n)}
    {h : ∀ n, (Fin (s n) → α n) → β n → ℝ} {N : ℕ → ℝ}
    (hAS : IsAsymptoticallySufficientSampling s μ ν h N)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    {C : ℝ} (hC : ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) :
    Tendsto (fun n : ℕ ↦ N n / (n : ℝ)) atTop atTop := by
  refine hAS.tendsto_div_natCast_atTop_of_eventually_le (C := C) ?_
  filter_upwards [hμ, hν, hs2, hh_meas, hh_sym, hh2, hC] with n _ _ hs2n hm hsym h2 hCn
  have hzeta := zetaFullVar_eq_sum_hoeffdingProjVar (μ n) (ν n) (s n) hm hsym h2
  have hico : Finset.Ico 1 2 = {1} := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.Ico_succ_singleton]
  have hsplit : ∑ j ∈ Finset.Ico 1 (s n),
      ((s n).choose j : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j =
      (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 +
      ∑ j ∈ Finset.Ico 2 (s n),
        ((s n).choose j : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j := by
    rw [← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 2) hs2n, hico]
    simp [Nat.choose_one_right]
  have hrem_nn : 0 ≤ (∑ j ∈ Finset.Ico 2 (s n),
      ((s n).choose j : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) j) +
      hoeffdingTopVar (μ n) (ν n) (s n) (h n) :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (by rw [hoeffdingProjVar_def]; exact variance_nonneg _ _))
      (by rw [hoeffdingTopVar_def]; exact variance_nonneg _ _)
  exact ((by rw [hzeta, hsplit, add_assoc]; exact le_add_of_nonneg_right hrem_nn :
    (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ≤
      zetaFullVar (μ n) (ν n) (s n) (h n))).trans hCn

end AsymptoticallySufficientSampling

/-! ### 5. Peng's Lemma C.1 (`lem:peng1`) -/

section PengLemma

/-- Peng's $L^2$ perturbation lemma (`lem:peng1`): if $\sum_{\alpha \in I_n} X_{n,\alpha}^2
\xrightarrow{\mathbb{P}} 1$, $\sum_{\alpha \in I_n} \mathbb{E}[X_{n,\alpha}^2] \to 1$, and
$\sum_{\alpha \in I_n} \mathbb{E}[Y_{n,\alpha}^2] \to 0$, then
$\sum_{\alpha \in I_n} (X_{n,\alpha} + Y_{n,\alpha})^2 \xrightarrow{\mathbb{P}} 1$ and
$\mathbb{E}[\sum_{\alpha \in I_n} (X_{n,\alpha} + Y_{n,\alpha})^2] \to 1$. -/
theorem tendstoInProbAtTop_sum_add_sq {Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)] (I : ∀ n, Finset (ι n))
    (X Y : ∀ n, ι n → Ω n → ℝ)
    (hX_mem : ∀ᶠ n in atTop, ∀ α ∈ I n, MemLp (X n α) 2 (P n))
    (hY_mem : ∀ᶠ n in atTop, ∀ α ∈ I n, MemLp (Y n α) 2 (P n))
    (hX_prob : TendstoInProbAtTop P (fun n ω ↦ ∑ α ∈ I n, (X n α ω) ^ 2) 1)
    (hX_exp : Tendsto (fun n ↦ ∑ α ∈ I n, ∫ ω, (X n α ω) ^ 2 ∂(P n)) atTop (𝓝 1))
    (hY_exp : Tendsto (fun n ↦ ∑ α ∈ I n, ∫ ω, (Y n α ω) ^ 2 ∂(P n)) atTop (𝓝 0)) :
    TendstoInProbAtTop P (fun n ω ↦ ∑ α ∈ I n, (X n α ω + Y n α ω) ^ 2) 1 ∧
      Tendsto (fun n ↦ ∫ ω, ∑ α ∈ I n, (X n α ω + Y n α ω) ^ 2 ∂(P n)) atTop (𝓝 1) := by
  let SX : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ α ∈ I n, (X n α ω) ^ 2
  let SY : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ α ∈ I n, (Y n α ω) ^ 2
  let SXY : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ α ∈ I n, X n α ω * Y n α ω
  have hSY_int : ∀ᶠ n in atTop, Integrable (SY n) (P n) :=
    hY_mem.mono fun n hYn ↦ integrable_finset_sum_fun (I n) fun α hα ↦ (hYn α hα).integrable_sq
  have hSY_exp : Tendsto (fun n ↦ ∫ ω, |SY n ω| ∂(P n)) atTop (𝓝 0) := by
    refine hY_exp.congr' (hY_mem.mono fun n hYn ↦ ?_)
    rw [← integral_finset_sum_fun (I n) fun α hα ↦ (hYn α hα).integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦
      (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm)
  have hSY_prob : TendstoInProbAtTop P SY 0 :=
    tendstoInProbAtTop_zero_of_tendsto_integral_abs hSY_int hSY_exp
  have hSX_sqrt : TendstoInProbAtTop P (fun n ω ↦ Real.sqrt (SX n ω)) 1 :=
    Real.sqrt_one ▸ hX_prob.sqrt zero_le_one
  have hSY_sqrt : TendstoInProbAtTop P (fun n ω ↦ Real.sqrt (SY n ω)) 0 :=
    Real.sqrt_zero ▸ hSY_prob.sqrt le_rfl
  have hprod_prob : TendstoInProbAtTop P
      (fun n ω ↦ 2 * Real.sqrt (SX n ω) * Real.sqrt (SY n ω)) 0 := by
    simpa only [mul_assoc] using isBigOInProbabilityAt_mul_tendstoInProbAtTop_zero
      (hSX_sqrt.const_mul 2).isBigOInProbabilityAt hSY_sqrt
  have hcross_prob : TendstoInProbAtTop P (fun n ω ↦ 2 * SXY n ω) 0 := by
    refine TendstoInProbAtTop.of_eventually_abs_le (Eventually.of_forall fun n ω ↦ ?_) hprod_prob
    rw [sub_zero, abs_mul, abs_two]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (I n) (fun α ↦ |X n α ω|) (fun α ↦ |Y n α ω|)
    simp_rw [sq_abs] at hsq
    have hcs_fin : ∑ α ∈ I n, |X n α ω| * |Y n α ω| ≤ Real.sqrt (SX n ω) * Real.sqrt (SY n ω) :=
      (Real.le_sqrt_of_sq_le hsq).trans_eq
        (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    have hpt : 2 * |SXY n ω| ≤ 2 * Real.sqrt (SX n ω) * Real.sqrt (SY n ω) := by
      calc 2 * |SXY n ω|
          ≤ 2 * ∑ α ∈ I n, |X n α ω * Y n α ω| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
        _ = 2 * ∑ α ∈ I n, |X n α ω| * |Y n α ω| := by
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ 2 * (Real.sqrt (SX n ω) * Real.sqrt (SY n ω)) := mul_le_mul_of_nonneg_left hcs_fin
            zero_le_two
        _ = 2 * Real.sqrt (SX n ω) * Real.sqrt (SY n ω) := by ring
    exact hpt.trans (le_abs_self _)
  have hprob : TendstoInProbAtTop P (fun n ω ↦ ∑ α ∈ I n, (X n α ω + Y n α ω) ^ 2) 1 := by
    refine ((hX_prob.add_zero hcross_prob).add_zero hSY_prob).congr
      (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only [SX, SY, SXY]
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hcross_exp : Tendsto (fun n ↦ ∑ α ∈ I n, ∫ ω, X n α ω * Y n α ω ∂(P n)) atTop (𝓝 0) := by
    have hrhs_tend : Tendsto (fun n ↦ Real.sqrt ((∑ α ∈ I n, ∫ ω, (X n α ω) ^ 2 ∂(P n)) *
        (∑ α ∈ I n, ∫ ω, (Y n α ω) ^ 2 ∂(P n)))) atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using (hX_exp.mul hY_exp).sqrt
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hX_mem, hY_mem] with n hXn hYn
    have hcs_each : ∀ α ∈ I n, |∫ ω, X n α ω * Y n α ω ∂(P n)| ≤
        Real.sqrt (∫ ω, (X n α ω) ^ 2 ∂(P n)) * Real.sqrt (∫ ω, (Y n α ω) ^ 2 ∂(P n)) := by
      intro α hα
      have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hXn α hα) (hYn α hα)
      rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (I n)
      (fun α ↦ Real.sqrt (∫ ω, (X n α ω) ^ 2 ∂(P n)))
      (fun α ↦ Real.sqrt (∫ ω, (Y n α ω) ^ 2 ∂(P n)))
    simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcs_each)).trans
      (Real.le_sqrt_of_sq_le hsq)
  have hexp : Tendsto (fun n ↦ ∫ ω, ∑ α ∈ I n, (X n α ω + Y n α ω) ^ 2 ∂(P n)) atTop (𝓝 1) := by
    have hsum_tend : Tendsto (fun n ↦ (∑ α ∈ I n, ∫ ω, (X n α ω) ^ 2 ∂(P n)) +
        2 * (∑ α ∈ I n, ∫ ω, X n α ω * Y n α ω ∂(P n)) +
        (∑ α ∈ I n, ∫ ω, (Y n α ω) ^ 2 ∂(P n))) atTop (𝓝 1) := by
      simpa only [mul_zero, _root_.add_zero] using
        (hX_exp.add (tendsto_const_nhds.mul hcross_exp)).add hY_exp
    refine hsum_tend.congr' ?_
    filter_upwards [hX_mem, hY_mem] with n hXn hYn
    have h_eq : ∀ ω, ∑ α ∈ I n, (X n α ω + Y n α ω) ^ 2 =
        ∑ α ∈ I n, ((X n α ω) ^ 2 + 2 * (X n α ω * Y n α ω) + (Y n α ω) ^ 2) := fun ω ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h_int : ∀ α ∈ I n, Integrable
        (fun ω ↦ (X n α ω) ^ 2 + 2 * (X n α ω * Y n α ω) + (Y n α ω) ^ 2) (P n) := fun α hα ↦
      ((hXn α hα).integrable_sq.add (((hXn α hα).integrable_mul (hYn α hα)).const_mul 2)).add
        (hYn α hα).integrable_sq
    simp_rw [h_eq]
    rw [integral_finset_sum_fun (I n) h_int]
    have hsum_split : ∑ α ∈ I n, ∫ ω, ((X n α ω) ^ 2 + 2 * (X n α ω * Y n α ω) +
          (Y n α ω) ^ 2) ∂(P n) =
        ∑ α ∈ I n, (∫ ω, (X n α ω) ^ 2 ∂(P n) + 2 * ∫ ω, X n α ω * Y n α ω ∂(P n) +
          ∫ ω, (Y n α ω) ^ 2 ∂(P n)) := Finset.sum_congr rfl fun α hα ↦ by
      have h1 : Integrable (fun ω ↦ (X n α ω) ^ 2) (P n) := (hXn α hα).integrable_sq
      have h2 : Integrable (fun ω ↦ 2 * (X n α ω * Y n α ω)) (P n) :=
        ((hXn α hα).integrable_mul (hYn α hα)).const_mul 2
      have h3 : Integrable (fun ω ↦ (Y n α ω) ^ 2) (P n) := (hYn α hα).integrable_sq
      rw [integral_add (f := fun ω ↦ (X n α ω) ^ 2 + 2 * (X n α ω * Y n α ω))
          (g := fun ω ↦ (Y n α ω) ^ 2) (h1.add h2) h3,
        integral_add (f := fun ω ↦ (X n α ω) ^ 2) (g := fun ω ↦ 2 * (X n α ω * Y n α ω)) h1 h2,
        integral_const_mul (2 : ℝ) (fun ω ↦ X n α ω * Y n α ω)]
    rw [hsum_split]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact ⟨hprob, hexp⟩

/-- Variant of `tendstoInProbAtTop_sum_add_sq` taking expectations of summed squares directly. -/
theorem tendstoInProbAtTop_sum_add_sq_of_integral_sum {Ω ι : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    (I : ∀ n, Finset (ι n)) (X Y : ∀ n, ι n → Ω n → ℝ)
    (hX_mem : ∀ᶠ n in atTop, ∀ α ∈ I n, MemLp (X n α) 2 (P n))
    (hY_mem : ∀ᶠ n in atTop, ∀ α ∈ I n, MemLp (Y n α) 2 (P n))
    (hX_prob : TendstoInProbAtTop P (fun n ω ↦ ∑ α ∈ I n, (X n α ω) ^ 2) 1)
    (hX_exp : Tendsto (fun n ↦ ∫ ω, ∑ α ∈ I n, (X n α ω) ^ 2 ∂(P n)) atTop (𝓝 1))
    (hY_exp : Tendsto (fun n ↦ ∫ ω, ∑ α ∈ I n, (Y n α ω) ^ 2 ∂(P n)) atTop (𝓝 0)) :
    TendstoInProbAtTop P (fun n ω ↦ ∑ α ∈ I n, (X n α ω + Y n α ω) ^ 2) 1 ∧
      Tendsto (fun n ↦ ∫ ω, ∑ α ∈ I n, (X n α ω + Y n α ω) ^ 2 ∂(P n)) atTop (𝓝 1) := by
  refine tendstoInProbAtTop_sum_add_sq P I X Y hX_mem hY_mem hX_prob ?_ ?_
  · exact hX_exp.congr' (hX_mem.mono fun n hXn ↦
      integral_finset_sum_fun (I n) fun α hα ↦ (hXn α hα).integrable_sq)
  · exact hY_exp.congr' (hY_mem.mono fun n hYn ↦
      integral_finset_sum_fun (I n) fun α hα ↦ (hYn α hα).integrable_sq)

end PengLemma

/-! ### 6. Square-LLN for First Projection (`lem:first_proj_square_lln`) -/

section FirstProjSquareLLN

private lemma abs_sub_one_rpow_le {r : ℝ} (hr : 1 ≤ r) (x : ℝ) :
    |x - 1| ^ r ≤ (2 : ℝ) ^ (r - 1) * (|x| ^ r + 1) := by
  have hconv := (convexOn_rpow hr).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
  have h2pow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    rw [← Real.rpow_one_add' (by positivity : (0 : ℝ) ≤ 2) (by linarith)]; congr 1; ring
  have hpow : |x - 1| ^ r ≤ (|x| + 1) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) (by simpa only [abs_one] using abs_sub x 1) (by linarith)
  have hscale : (|x| + 1) ^ r = (2 : ℝ) ^ r * (1 / 2 * |x| + 1 / 2) ^ r := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  calc |x - 1| ^ r ≤ (2 : ℝ) ^ r * (1 / 2 * |x| + 1 / 2) ^ r := hpow.trans_eq hscale
    _ ≤ (2 : ℝ) ^ r * (1 / 2 * |x| ^ r + 1 / 2) := mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = (2 : ℝ) ^ (r - 1) * (|x| ^ r + 1) := by rw [h2pow]; ring

private lemma abs_sum_rpow_le_card_rpow_mul_sum {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (f : Fin n → ℝ) :
    |∑ i : Fin n, f i| ^ r ≤ (n : ℝ) ^ r * ∑ i : Fin n, |f i| ^ r := by
  obtain ⟨j, _, hj_max⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty) (fun i ↦ |f i|)
  have hsum_le : |∑ i : Fin n, f i| ≤ (n : ℝ) * |f j| := by
    calc |∑ i : Fin n, f i| ≤ ∑ i : Fin n, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, |f j| :=
          Finset.sum_le_sum fun i _ ↦ hj_max ▸ Finset.le_sup' (fun k ↦ |f k|) (Finset.mem_univ i)
      _ = (n : ℝ) * |f j| := by simp [Finset.card_univ, nsmul_eq_mul]
  calc |∑ i : Fin n, f i| ^ r
      ≤ ((n : ℝ) * |f j|) ^ r := Real.rpow_le_rpow (abs_nonneg _) hsum_le hr
    _ = (n : ℝ) ^ r * |f j| ^ r := Real.mul_rpow (Nat.cast_nonneg n) (abs_nonneg _)
    _ ≤ (n : ℝ) ^ r * ∑ i : Fin n, |f i| ^ r := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (f i)) r)
          (Finset.mem_univ j)) (Real.rpow_nonneg (Nat.cast_nonneg n) r)

/-- Second moment of the first-order Hoeffding projection evaluated at $Z_{n,i}$ equals
$\zeta_{s,\omega}^1$. -/
theorem integral_hoeffdingKernel_one_sq_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (i : Fin n) :
    ∫ ω, (hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i ω)) ^ 2 ∂P = hoeffdingProjVar μ ν s h 1 := by
  have := hD.prob_μ; have := hD.prob_ν
  let ι : Fin 1 ↪o Fin n :=
    { toFun := fun _ ↦ i, inj' := fun a b _ ↦ Subsingleton.elim a b,
      map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }
  have hk2 := memLp_hoeffdingKernel μ ν hh_meas hh2 1
  have hcomp := integral_comp_hasLaw (hD.hasLaw_Z_comp ι) hk2.integrable_sq.aestronglyMeasurable
  change ∫ ω, (hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i ω)) ^ 2 ∂P = _ at hcomp
  have hvar := variance_of_integral_eq_zero hk2.aestronglyMeasurable.aemeasurable
    (integral_hoeffdingKernel_eq_zero μ ν (hh2.integrable one_le_two) 1)
  rw [hcomp, ← hvar, hoeffdingProjVar_def]

/-- Square-LLN for the first Hoeffding projection (`lem:first_proj_square_lln`): under
`IsRowLrCondition`,
$\frac{1}{n\zeta_{s,\omega}^1}\sum_{i=1}^n h_s^{(1)}(Z_i)^2 \xrightarrow{\mathbb{P}} 1$. -/
theorem firstProjSquareLLN {Ω α β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hLr : IsRowLrCondition s μ ν h) :
    TendstoInProbAtTop P (fun n ω ↦
      ((n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)⁻¹ *
        ∑ i : Fin n, (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)) ^ 2) 1 := by
  rcases hLr with ⟨hζ₁, r, hr1, hr2, hW_int, hW_tend⟩
  let S : ∀ n, Ω n → ℝ := fun n ω ↦
    ((n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)⁻¹ *
      ∑ i : Fin n, (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)) ^ 2
  have hS_step : ∀ᶠ n in atTop, Integrable (fun ω ↦ |S n ω - 1| ^ r) (P n) ∧
      ∫ ω, |S n ω - 1| ^ r ∂(P n) ≤ 2 * ((∫ z : α n,
        (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r ∂(μ n)) / (n : ℝ) ^ (r - 1) +
        1 / (n : ℝ) ^ (r - 1)) := by
    filter_upwards [eventually_ge_atTop 1, hD, hh_meas, hh2, hζ₁, hW_int] with
        n hn1 hDn hm h2 hζn hWn
    have := hDn.prob_P; have := hDn.prob_μ; have := hDn.prob_ν
    let ζ₁ : ℝ := hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1
    let h₁ : (Fin 1 → α n) → ℝ := hoeffdingKernel (μ n) (ν n) (s n) (h n) 1
    let W₁ : α n → ℝ := fun z ↦ h₁ (fun _ ↦ z) ^ 2 / ζ₁
    let g : α n → ℝ := fun z ↦ W₁ z - 1
    have hg_meas : Measurable g :=
      ((((measurable_hoeffdingKernel (μ n) (ν n) hm 1).comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_id)).pow_const 2).div_const ζ₁).sub
        measurable_const
    have hdom_g : Integrable (fun z : α n ↦ (2 : ℝ) ^ (r - 1) * (W₁ z ^ r + 1)) (μ n) :=
      (hWn.add (integrable_const 1)).const_mul _
    have hpt_g : ∀ z : α n, |g z| ^ r ≤ (2 : ℝ) ^ (r - 1) * (W₁ z ^ r + 1) := fun z ↦
      (abs_sub_one_rpow_le hr1.le _).trans_eq <| by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hζn.le)]
    have hg_r_meas : Measurable (fun z : α n ↦ |g z| ^ r) :=
      (continuous_abs.measurable.comp hg_meas).pow measurable_const
    have hg_r_int : Integrable (fun z : α n ↦ |g z| ^ r) (μ n) :=
      hdom_g.mono' hg_r_meas.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]; exact hpt_g z)
    let X : Fin n → Ω n → ℝ := fun i ω ↦ g (Z n i ω)
    have hX_meas : ∀ i ∈ Finset.univ, AEMeasurable (X i) (P n) := fun i _ ↦
      hg_meas.comp_aemeasurable (hDn.hasLaw_Z i).aemeasurable
    have hX_r_int : ∀ i ∈ Finset.univ, Integrable (fun ω ↦ |X i ω| ^ r) (P n) := fun i _ ↦
      (hDn.hasLaw_Z i).integrable_comp hg_r_int
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hS_eq : ∀ ω, |S n ω - 1| ^ r = (n : ℝ) ^ (-r) * |∑ i : Fin n, X i ω| ^ r := fun ω ↦ by
      have hdiff : S n ω - 1 = (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω := by
        dsimp only [S, X, g, W₁, h₁, ζ₁]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, div_eq_mul_inv, ← Finset.sum_mul]
        field_simp [hn_pos.ne', hζn.ne']
      rw [hdiff, abs_mul, abs_inv, Nat.abs_cast,
        Real.mul_rpow (inv_nonneg.mpr hn_pos.le) (abs_nonneg _), Real.inv_rpow hn_pos.le,
        Real.rpow_neg hn_pos.le]
    have hS_int : Integrable (fun ω ↦ |S n ω - 1| ^ r) (P n) := by
      rw [show (fun ω ↦ |S n ω - 1| ^ r) = fun ω ↦ (n : ℝ) ^ (-r) * |∑ i : Fin n, X i ω| ^ r from
        funext hS_eq]
      refine ((integrable_finset_sum_fun Finset.univ fun i hi ↦ hX_r_int i hi).const_mul
        ((n : ℝ) ^ r * (n : ℝ) ^ (-r))).mono'
        (((continuous_abs.measurable.comp_aemeasurable
          (Finset.aemeasurable_fun_sum Finset.univ hX_meas)).pow aemeasurable_const).const_mul
          _).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
        (Real.rpow_nonneg (abs_nonneg _) r))]
      calc (n : ℝ) ^ (-r) * |∑ i : Fin n, X i ω| ^ r
          ≤ (n : ℝ) ^ (-r) * ((n : ℝ) ^ r * ∑ i : Fin n, |X i ω| ^ r) := mul_le_mul_of_nonneg_left
            (abs_sum_rpow_le_card_rpow_mul_sum hn1 (by linarith : 0 ≤ r) _)
            (Real.rpow_nonneg hn_pos.le _)
        _ = ((n : ℝ) ^ r * (n : ℝ) ^ (-r)) * ∑ i : Fin n, |X i ω| ^ r := by ring
    have hk2 := memLp_hoeffdingKernel (μ n) (ν n) hm h2 1
    have mp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (α n)).symm (μ n)
        (Measure.pi fun _ : Fin 1 ↦ μ n) := (measurePreserving_funUnique (μ n) (Fin 1)).symm
    have h1_sq_val : ∫ z : α n, h₁ (fun _ ↦ z) ^ 2 ∂(μ n) = ζ₁ := by
      have hc := mp1.integral_comp' (g := fun x : Fin 1 → α n ↦ h₁ x ^ 2)
      have hvar := variance_of_integral_eq_zero hk2.aestronglyMeasurable.aemeasurable
        (integral_hoeffdingKernel_eq_zero (μ n) (ν n) (h2.integrable one_le_two) 1)
      change ∫ z : α n, h₁ (fun _ ↦ z) ^ 2 ∂(μ n) = _ at hc
      rw [hc, ← hvar]; exact (hoeffdingProjVar_def _ _ _ _ _).symm
    have h1_sq_int : Integrable (fun z : α n ↦ h₁ (fun _ ↦ z) ^ 2) (μ n) :=
      mp1.integrable_comp_of_integrable hk2.integrable_sq
    have hg_int0 : ∫ z : α n, g z ∂(μ n) = 0 := by
      dsimp only [g, W₁]
      rw [integral_sub (h1_sq_int.div_const ζ₁) (integrable_const 1), integral_div, h1_sq_val,
        div_self hζn.ne', integral_const, probReal_univ, one_smul, sub_self]
    have hX_mean : ∀ i ∈ Finset.univ, ∫ ω, X i ω ∂(P n) = 0 := fun i _ ↦ by
      rw [show (fun ω ↦ X i ω) = g ∘ Z n i from rfl,
        (hDn.hasLaw_Z i).integral_comp hg_meas.aestronglyMeasurable, hg_int0]
    have hg_r_le : ∫ z : α n, |g z| ^ r ∂(μ n) ≤
        (2 : ℝ) ^ (r - 1) * (∫ z : α n, W₁ z ^ r ∂(μ n) + 1) := by
      have hmono := integral_mono hg_r_int hdom_g hpt_g
      rwa [integral_const_mul, integral_add hWn (integrable_const 1), integral_const,
        probReal_univ, one_smul] at hmono
    have hsum_X : ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂(P n) ≤
        (n : ℝ) * ((2 : ℝ) ^ (r - 1) * (∫ z : α n, W₁ z ^ r ∂(μ n) + 1)) := by
      calc ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂(P n)
          ≤ ∑ _ : Fin n, (2 : ℝ) ^ (r - 1) * (∫ z : α n, W₁ z ^ r ∂(μ n) + 1) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [show (fun ω ↦ |X i ω| ^ r) = (fun z ↦ |g z| ^ r) ∘ Z n i from rfl,
                (hDn.hasLaw_Z i).integral_comp hg_r_meas.aestronglyMeasurable]; exact hg_r_le
        _ = (n : ℝ) * ((2 : ℝ) ^ (r - 1) * (∫ z : α n, W₁ z ^ r ∂(μ n) + 1)) := by
            simp [Finset.card_univ, nsmul_eq_mul]
    have hvbe := (hDn.indep_Z.comp (fun _ ↦ g) (fun _ ↦ hg_meas)).integral_abs_sum_rpow_le
      (s := Finset.univ) hr1 hr2 hX_meas hX_r_int hX_mean
    have h2_mul : (2 : ℝ) ^ (2 - r) * (2 : ℝ) ^ (r - 1) = 2 := by
      rw [← Real.rpow_add zero_lt_two, show (2 - r) + (r - 1) = 1 by ring, Real.rpow_one]
    have hn_mul : (n : ℝ) ^ (-r) * (n : ℝ) = ((n : ℝ) ^ (r - 1))⁻¹ := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; congr 1; ring
    refine ⟨hS_int, ?_⟩
    calc ∫ ω, |S n ω - 1| ^ r ∂(P n)
        = (n : ℝ) ^ (-r) * ∫ ω, |∑ i : Fin n, X i ω| ^ r ∂(P n) := by
          simp_rw [hS_eq]; exact integral_const_mul _ _
      _ ≤ (n : ℝ) ^ (-r) * ((2 : ℝ) ^ (2 - r) * ∑ i : Fin n, ∫ ω, |X i ω| ^ r ∂(P n)) :=
          mul_le_mul_of_nonneg_left hvbe (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ (-r) * ((2 : ℝ) ^ (2 - r) *
            ((n : ℝ) * ((2 : ℝ) ^ (r - 1) * (∫ z : α n, W₁ z ^ r ∂(μ n) + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_X (by positivity))
            (Real.rpow_nonneg hn_pos.le _)
      _ = ((2 : ℝ) ^ (2 - r) * (2 : ℝ) ^ (r - 1)) * ((n : ℝ) ^ (-r) * (n : ℝ)) *
            (∫ z : α n, W₁ z ^ r ∂(μ n) + 1) := by ring
      _ = 2 * ((∫ z : α n, W₁ z ^ r ∂(μ n)) / (n : ℝ) ^ (r - 1) + 1 / (n : ℝ) ^ (r - 1)) := by
          rw [h2_mul, hn_mul, div_eq_mul_inv, div_eq_mul_inv]; ring
  have h1_tend : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ (r - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (sub_pos.mpr hr1)).comp tendsto_natCast_atTop_atTop)
  have hrhs_tend : Tendsto (fun n : ℕ ↦ 2 * ((∫ z : α n,
      (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z) ^ 2 /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ^ r ∂(μ n)) / (n : ℝ) ^ (r - 1) +
      1 / (n : ℝ) ^ (r - 1))) atTop (𝓝 0) := by
    simpa only [_root_.add_zero, mul_zero] using tendsto_const_nhds.mul (hW_tend.add h1_tend)
  have hint_tend : Tendsto (fun n ↦ ∫ ω, |(|S n ω - 1| ^ r)| ∂(P n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hS_step] with n hn
    exact (integral_congr_ae (Eventually.of_forall fun _ ↦
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r))).trans_le hn.2
  have hmarkov := tendsto_measureReal_ge_zero_of_tendsto_integral_abs
    (hS_step.mono fun _ h ↦ h.1) hint_tend
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hmarkov (ε ^ r) (Real.rpow_pos_of_pos hε r))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hD] with n hDn
  have := hDn.prob_P
  refine measureReal_mono fun ω hω ↦ ?_
  change ε ≤ |S n ω - 1| at hω
  change ε ^ r ≤ |(|S n ω - 1| ^ r)|
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  exact Real.rpow_le_rpow hε.le hω (by linarith)

/-- Equivalent `zetaOverlapCov` form of `firstProjSquareLLN` when $2 \le s_n$ eventually. -/
theorem firstProjSquareLLN_zetaOverlapCov {Ω α β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hLr : IsRowLrCondition s μ ν h) :
    TendstoInProbAtTop P (fun n ω ↦
      ((n : ℝ) * zetaOverlapCov (μ n) (ν n) (s n) 1 (h n))⁻¹ *
        ∑ i : Fin n, (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)) ^ 2) 1 := by
  refine (firstProjSquareLLN P μ ν s Z W h hD hh_meas hh2 hLr).congr ?_
  filter_upwards [hD, hs2, hh_meas, hh2] with n hDn hsn hm h2 ω
  have := hDn.prob_μ; have := hDn.prob_ν
  rw [zetaOverlapCov_one_eq_hoeffdingProjVar (μ n) (ν n) hsn hm h2]

end FirstProjSquareLLN

end Papers.arxiv_2509_12356
