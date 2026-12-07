module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hartman, Vidhata Jayaraman, Moulik
   Choraria, Akhil Bhimaraju, Lav R. Varshney, "Skip-It? Theoretical Conditions for Layer
   Skipping in Vision-Language Models", arXiv:2509.25584 (v2), https://arxiv.org/abs/2509.25584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.PartialInformation
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Order.WithBot

/-!
# Core Definitions for Layer Skipping and Redundancy in Vision-Language Models

Formal definitions from Hartman, Jayaraman, Choraria, Bhimaraju, and Varshney,
"Skip-It? Theoretical Conditions for Layer Skipping in Vision-Language Models"
(`arXiv:2509.25584v2`): cosine distance, the four redundancy notions (geometric, proximal,
functional, informational), layered vision-language models with Late Entry and Early Exit forward
passes, empirical layerwise redundancy and visual attention ratio metrics, the layer-selection
algorithm, and partial information decomposition (including the BROJA unique-information
optimization problem).

## Main declarations

- `Papers.arxiv_2509_25584.cosineDist`: cosine distance on a real inner product space, with
  symmetry, range `[0, 2]`, unit-sphere simplification, and joint measurability lemmas.
- `Papers.arxiv_2509_25584.IsGeometricRedundant`,
  `Papers.arxiv_2509_25584.IsProximalRedundant`,
  `Papers.arxiv_2509_25584.IsFunctionalRedundant`,
  `Papers.arxiv_2509_25584.IsInformationalRedundant`: the four notions of redundancy.
- `Papers.arxiv_2509_25584.VlmLayer`, `Papers.arxiv_2509_25584.vlmForward`,
  `Papers.arxiv_2509_25584.vlmTail`, `Papers.arxiv_2509_25584.vlmLateEntryOutput`,
  `Papers.arxiv_2509_25584.vlmEarlyExitOutput`: multimodal layer architecture and skipping maps.
- `Papers.arxiv_2509_25584.avgAdjCosineDist`, `Papers.arxiv_2509_25584.proximalProb`,
  `Papers.arxiv_2509_25584.visualAttentionRatio`,
  `Papers.arxiv_2509_25584.findLateEntryLayer`, `Papers.arxiv_2509_25584.findEarlyExitLayer`:
  empirical metrics and label-free layer selection.
- `Papers.arxiv_2509_25584.PidDecomposition`, `Papers.arxiv_2509_25584.brojaMarginals`,
  `Papers.arxiv_2509_25584.brojaUni`: partial information decomposition and BROJA unique
  information.

## Source correspondence

- Definition 1 (`example_paper.tex:170–172`): `IsGeometricRedundant`
- Definition 2 (`example_paper.tex:174–176`): `IsProximalRedundant`
- Definition 3 (`example_paper.tex:180–182`): `IsFunctionalRedundant`
- Definition 4 (`example_paper.tex:183–185`): `IsInformationalRedundant`
- Section 4.1: `VlmLayer`, `vlmForward`, `vlmTail`,
  `vlmLateEntryText`, `vlmLateEntryOutput`, `vlmEarlyExitText`, `vlmEarlyExitOutput`
- Section 4.2.1 and 4.2.4: `avgAdjCosineDist`, `proximalProb`, `visualAttentionRatio`
- Algorithm 1 (`example_paper.tex:563–590`): `findLateEntryLayer`, `findEarlyExitLayer`
- Definition 5 (`example_paper.tex:959–965`) and BROJA definition (`example_paper.tex:978–983`):
  `PidDecomposition`, `brojaMarginals`, `brojaUni`

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2509_25584

/-! ### Cosine distance and four notions of redundancy -/

section CosineAndRedundancy

/-- The cosine distance `1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)` on a real inner product space. When
`‖x‖ * ‖y‖ = 0`, division by zero evaluates to `0`, giving `1`. -/
@[nolint defsWithUnderscore]
noncomputable def cosineDist {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) : ℝ :=
  1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)

/-- Definitional unfolding of `cosineDist`. -/
theorem cosineDist_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : cosineDist x y = 1 - ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := by
  rfl

/-- Cosine distance is symmetric in its two vector arguments. -/
@[grind =]
theorem cosineDist_symm {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : cosineDist x y = cosineDist y x := by
  simp only [cosineDist_def, real_inner_comm, mul_comm]

/-- On unit-norm vectors, cosine distance simplifies to `1 - ⟪x, y⟫_ℝ`. -/
@[simp, grind =]
theorem cosineDist_of_norm_one {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : cosineDist x y = 1 - ⟪x, y⟫_ℝ := by
  simp [cosineDist_def, hx, hy]

/-- Cosine distance is nonnegative on any real inner product space. -/
theorem cosineDist_nonneg {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : 0 ≤ cosineDist x y := by
  rw [cosineDist_def, sub_nonneg]
  by_cases h0 : ‖x‖ * ‖y‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖x‖ * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (Ne.symm h0)
    exact (div_le_one hpos).2 (real_inner_le_norm x y)

/-- Cosine distance is bounded above by `2` on any real inner product space. -/
theorem cosineDist_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : cosineDist x y ≤ 2 := by
  rw [cosineDist_def]
  by_cases h0 : ‖x‖ * ‖y‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖x‖ * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (Ne.symm h0)
    have hcs : -(‖x‖ * ‖y‖) ≤ ⟪x, y⟫_ℝ := by
      have habs : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      exact (abs_le.1 habs).1
    have hdiv : -1 ≤ ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith

/-- On a second-countable real inner product space with the Borel σ-algebra, `cosineDist` is
jointly measurable as a map on `H × H`. -/
@[fun_prop]
theorem measurable_cosineDist {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] :
    Measurable (fun p : H × H ↦ cosineDist p.1 p.2) := by
  have hnum : Measurable (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) := continuous_inner.measurable
  have hden : Measurable (fun p : H × H ↦ ‖p.1‖ * ‖p.2‖) :=
    ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd)).measurable
  exact measurable_const.sub (hnum.div hden)

/-- **Geometric `ε`-redundancy**: `ρ(X_{ℓ-1}, X_ℓ)` is `P`-integrable and
`E[ρ(X_{ℓ-1}, X_ℓ)] < ε`. -/
@[nolint defsWithUnderscore]
def IsGeometricRedundant {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (ρ : 𝓧 → 𝓧 → ℝ) (Xprev Xcurr : Ω → 𝓧) (P : Measure Ω) (ε : ℝ) : Prop :=
  Integrable (fun ω ↦ ρ (Xprev ω) (Xcurr ω)) P ∧
    ∫ ω, ρ (Xprev ω) (Xcurr ω) ∂P < ε

/-- Definitional unfolding of `IsGeometricRedundant`. -/
@[simp, grind =]
theorem isGeometricRedundant_iff {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (ρ : 𝓧 → 𝓧 → ℝ) (Xprev Xcurr : Ω → 𝓧) (P : Measure Ω) (ε : ℝ) :
    IsGeometricRedundant ρ Xprev Xcurr P ε ↔
      Integrable (fun ω ↦ ρ (Xprev ω) (Xcurr ω)) P ∧
        ∫ ω, ρ (Xprev ω) (Xcurr ω) ∂P < ε := by
  rfl

/-- **Proximal redundancy**: random variables `X_{ℓ-1}` and `X_ℓ` are `t`-proximal with
probability at least `1 - ε`, i.e., `P[ρ(X_ℓ, X_{ℓ-1}) < t] ≥ 1 - ε`. -/
@[nolint defsWithUnderscore]
def IsProximalRedundant {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (ρ : 𝓧 → 𝓧 → ℝ) (Xprev Xcurr : Ω → 𝓧) (P : Measure Ω) (t ε : ℝ) : Prop :=
  1 - ε ≤ P.real {ω | ρ (Xcurr ω) (Xprev ω) < t}

/-- Definitional unfolding of `IsProximalRedundant`. -/
@[simp, grind =]
theorem isProximalRedundant_iff {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (ρ : 𝓧 → 𝓧 → ℝ) (Xprev Xcurr : Ω → 𝓧) (P : Measure Ω) (t ε : ℝ) :
    IsProximalRedundant ρ Xprev Xcurr P t ε ↔ 1 - ε ≤ P.real {ω | ρ (Xcurr ω) (Xprev ω) < t} := by
  rfl

/-- **Functional `ε`-redundancy**: relative to an integrable task variable `Z`, the squared
conditional-expectation discrepancy `‖E[Z | X_ℓ] - E[Z | X_{ℓ-1}]‖²` is `P`-integrable and
`E[‖E[Z | X_ℓ] - E[Z | X_{ℓ-1}]‖²] < ε`. -/
@[nolint defsWithUnderscore]
def IsFunctionalRedundant {Ω E 𝓧₁ 𝓧₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : Ω → E) (Xprev : Ω → 𝓧₁) (Xcurr : Ω → 𝓧₂) (P : Measure Ω) (ε : ℝ) : Prop :=
  Integrable Z P ∧
    Integrable (fun ω ↦ ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) P ∧
    ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P < ε

/-- Definitional unfolding of `IsFunctionalRedundant`. -/
@[simp, grind =]
theorem isFunctionalRedundant_iff {Ω E 𝓧₁ 𝓧₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : Ω → E) (Xprev : Ω → 𝓧₁) (Xcurr : Ω → 𝓧₂) (P : Measure Ω) (ε : ℝ) :
    IsFunctionalRedundant Z Xprev Xcurr P ε ↔
      Integrable Z P ∧
        Integrable (fun ω ↦ ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
          P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) P ∧
        ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
          P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P < ε := by
  rfl

/-- **Informational `ε`-redundancy** for discrete random variables: `H(X_ℓ | X_{ℓ-1}) < ε`. -/
@[nolint defsWithUnderscore]
def IsInformationalRedundant {Ω 𝓧₁ 𝓧₂ : Type*} [MeasurableSpace Ω]
    [Fintype 𝓧₁] [Fintype 𝓧₂] [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    (Xprev : Ω → 𝓧₁) (Xcurr : Ω → 𝓧₂) (P : Measure Ω) (ε : ℝ) : Prop :=
  condEntropyRVReal Xcurr Xprev P < ε

/-- Definitional unfolding of `IsInformationalRedundant`. -/
@[simp, grind =]
theorem isInformationalRedundant_iff {Ω 𝓧₁ 𝓧₂ : Type*} [MeasurableSpace Ω]
    [Fintype 𝓧₁] [Fintype 𝓧₂] [MeasurableSpace 𝓧₁] [MeasurableSpace 𝓧₂]
    (Xprev : Ω → 𝓧₁) (Xcurr : Ω → 𝓧₂) (P : Measure Ω) (ε : ℝ) :
    IsInformationalRedundant Xprev Xcurr P ε ↔ condEntropyRVReal Xcurr Xprev P < ε := by
  rfl

end CosineAndRedundancy

/-! ### Vision-language model layers, Late Entry, and Early Exit -/

section VlmSkipping

variable {V T : Type*}

/-- A single layer of a vision-language model updating visual state `V` and textual state `T`
jointly via `(v, t) ↦ (vis v t, text v t)`. -/
@[ext]
structure VlmLayer (V T : Type*) where
  /-- Visual representation update `f_vis^l(v, t)`. -/
  vis : V → T → V
  /-- Textual representation update `f_text^l(v, t)`. -/
  text : V → T → T

attribute [nolint defsWithUnderscore] VlmLayer.vis VlmLayer.text

/-- Action of a `VlmLayer` on the `WithLp 2 (V × T)` joint state space. -/
@[nolint defsWithUnderscore]
def VlmLayer.step (layer : VlmLayer V T) (x : WithLp 2 (V × T)) : WithLp 2 (V × T) :=
  WithLp.toLp 2 (layer.vis x.fst x.snd, layer.text x.fst x.snd)

/-- Definitional unfolding of `VlmLayer.step`. -/
theorem VlmLayer.step_def (layer : VlmLayer V T) (x : WithLp 2 (V × T)) :
    layer.step x = WithLp.toLp 2 (layer.vis x.fst x.snd, layer.text x.fst x.snd) := by rfl

/-- Evaluates the first component of `VlmLayer.step`. -/
@[simp, grind =]
theorem VlmLayer.step_fst (layer : VlmLayer V T) (x : WithLp 2 (V × T)) :
    (layer.step x).fst = layer.vis x.fst x.snd := by rfl

/-- Evaluates the second component of `VlmLayer.step`. -/
@[simp, grind =]
theorem VlmLayer.step_snd (layer : VlmLayer V T) (x : WithLp 2 (V × T)) :
    (layer.step x).snd = layer.text x.fst x.snd := by rfl

/-- Full forward pass applying layers `0, ..., k - 1` to initial input `x₀`. So `vlmForward layers
x₀ l` represents `X_l = (V_l, T_l)`. -/
@[nolint defsWithUnderscore]
def vlmForward (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) : ℕ → WithLp 2 (V × T)
  | 0 => x₀
  | l + 1 => (layers l).step (vlmForward layers x₀ l)

@[simp, grind =]
theorem vlmForward_zero (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) :
    vlmForward layers x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem vlmForward_succ (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T)) (l : ℕ) :
    vlmForward layers x₀ (l + 1) = (layers l).step (vlmForward layers x₀ l) := by
  rfl

/-- Tail composition `f^n ∘ ⋯ ∘ f^{L+1}` applying layers `L, ..., n - 1` (for `L ≤ n`) starting
from an intermediate joint state `x`. When `n ≤ L`, returns `x`. -/
@[nolint defsWithUnderscore]
def vlmTail (layers : ℕ → VlmLayer V T) (L : ℕ) : ℕ → WithLp 2 (V × T) → WithLp 2 (V × T)
  | 0, x => x
  | k + 1, x => if k < L then x else (layers k).step (vlmTail layers L k x)

/-- Definitional recursion of `vlmTail`. -/
theorem vlmTail_def (layers : ℕ → VlmLayer V T) (L n : ℕ) (x : WithLp 2 (V × T)) :
    vlmTail layers L n x = match n with
      | 0 => x
      | k + 1 => if k < L then x else (layers k).step (vlmTail layers L k x) := by
  cases n <;> rfl

@[simp, grind =]
theorem vlmTail_le (layers : ℕ → VlmLayer V T) {L n : ℕ} (h : n ≤ L) (x : WithLp 2 (V × T)) :
    vlmTail layers L n x = x := by
  cases n with
  | zero => rfl
  | succ k => simp [vlmTail, Nat.lt_of_succ_le h]

@[simp, grind =]
theorem vlmTail_succ_of_le (layers : ℕ → VlmLayer V T) {L k : ℕ} (h : L ≤ k)
    (x : WithLp 2 (V × T)) :
    vlmTail layers L (k + 1) x = (layers k).step (vlmTail layers L k x) := by
  simp [vlmTail, not_lt_of_ge h]

/-- Full `n`-layer forward pass factors through the tail `vlmTail layers L n` after layer `L`
whenever `L ≤ n`. -/
theorem vlmTail_vlmForward (layers : ℕ → VlmLayer V T) (x₀ : WithLp 2 (V × T))
    {L n : ℕ} (hLn : L ≤ n) :
    vlmTail layers L n (vlmForward layers x₀ L) = vlmForward layers x₀ n := by
  induction n with
  | zero =>
    have hL0 : L = 0 := Nat.eq_zero_of_le_zero hLn
    subst hL0; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hLn with rfl | hlt
    · simp
    · have hk : L ≤ k := Nat.le_of_lt_succ hlt
      rw [vlmTail_succ_of_le layers hk, ih hk, vlmForward_succ]

/-- Approximated text trajectory `T̃_l` under **Late Entry** without visual input (`V` zeroed):
`T̃_0 = t₀` and `T̃_{l+1} = f_text^{l+1}(0, T̃_l)`. -/
@[nolint defsWithUnderscore]
def vlmLateEntryText [Zero V] (layers : ℕ → VlmLayer V T) (t₀ : T) : ℕ → T
  | 0 => t₀
  | l + 1 => (layers l).text 0 (vlmLateEntryText layers t₀ l)

@[simp, grind =]
theorem vlmLateEntryText_zero [Zero V] (layers : ℕ → VlmLayer V T) (t₀ : T) :
    vlmLateEntryText layers t₀ 0 = t₀ := by
  rfl

@[simp, grind =]
theorem vlmLateEntryText_succ [Zero V] (layers : ℕ → VlmLayer V T) (t₀ : T) (l : ℕ) :
    vlmLateEntryText layers t₀ (l + 1) = (layers l).text 0 (vlmLateEntryText layers t₀ l) := by
  rfl

/-- **Late Entry output** `Y_skip` injecting the first-layer visual state `V_1` together with the
vision-free text state `T̃_L` into the tail `f^n ∘ ⋯ ∘ f^{L+1}`. -/
@[nolint defsWithUnderscore]
def vlmLateEntryOutput [Zero V] (layers : ℕ → VlmLayer V T) (L n : ℕ)
    (x₀ : WithLp 2 (V × T)) : WithLp 2 (V × T) :=
  vlmTail layers L n (WithLp.toLp 2 ((vlmForward layers x₀ 1).fst,
    vlmLateEntryText layers x₀.snd L))

/-- Definitional unfolding of `vlmLateEntryOutput`. -/
theorem vlmLateEntryOutput_def [Zero V] (layers : ℕ → VlmLayer V T) (L n : ℕ)
    (x₀ : WithLp 2 (V × T)) :
    vlmLateEntryOutput layers L n x₀ = vlmTail layers L n (WithLp.toLp 2
      ((vlmForward layers x₀ 1).fst, vlmLateEntryText layers x₀.snd L)) := by
  rfl

/-- Approximated text trajectory `T̃_l` under **Early Exit** after layer `L`, freezing the visual
state at `vL = V_L`: `T̃_l = tL` for `l ≤ L`, and `T̃_{l+1} = f_text^{l+1}(vL, T̃_l)` for
`l ≥ L`. -/
@[nolint defsWithUnderscore]
def vlmEarlyExitText (layers : ℕ → VlmLayer V T) (vL : V) (tL : T) (L : ℕ) : ℕ → T
  | 0 => tL
  | l + 1 => if l < L then tL else (layers l).text vL (vlmEarlyExitText layers vL tL L l)

/-- Definitional recursion of `vlmEarlyExitText`. -/
theorem vlmEarlyExitText_def (layers : ℕ → VlmLayer V T) (vL : V) (tL : T) (L l : ℕ) :
    vlmEarlyExitText layers vL tL L l = match l with
      | 0 => tL
      | k + 1 => if k < L then tL else (layers k).text vL (vlmEarlyExitText layers vL tL L k) := by
  cases l <;> rfl

@[simp, grind =]
theorem vlmEarlyExitText_le (layers : ℕ → VlmLayer V T) (vL : V) (tL : T) {L l : ℕ}
    (h : l ≤ L) : vlmEarlyExitText layers vL tL L l = tL := by
  cases l with
  | zero => rfl
  | succ k => simp [vlmEarlyExitText, Nat.lt_of_succ_le h]

@[simp, grind =]
theorem vlmEarlyExitText_succ_of_le (layers : ℕ → VlmLayer V T) (vL : V) (tL : T) {L k : ℕ}
    (h : L ≤ k) :
    vlmEarlyExitText layers vL tL L (k + 1) =
      (layers k).text vL (vlmEarlyExitText layers vL tL L k) := by
  simp [vlmEarlyExitText, not_lt_of_ge h]

/-- **Early Exit output** `Y_skip = (V_L, T̃_n)` after freezing visual updates at layer `L`. -/
@[nolint defsWithUnderscore]
def vlmEarlyExitOutput (layers : ℕ → VlmLayer V T) (L n : ℕ)
    (x₀ : WithLp 2 (V × T)) : WithLp 2 (V × T) :=
  let xL := vlmForward layers x₀ L
  WithLp.toLp 2 (xL.fst, vlmEarlyExitText layers xL.fst xL.snd L n)

/-- Definitional unfolding of `vlmEarlyExitOutput`. -/
theorem vlmEarlyExitOutput_def (layers : ℕ → VlmLayer V T) (L n : ℕ)
    (x₀ : WithLp 2 (V × T)) :
    vlmEarlyExitOutput layers L n x₀ =
      let xL := vlmForward layers x₀ L
      WithLp.toLp 2 (xL.fst, vlmEarlyExitText layers xL.fst xL.snd L n) := by
  rfl

@[simp, grind =]
theorem vlmEarlyExitOutput_fst (layers : ℕ → VlmLayer V T) (L n : ℕ)
    (x₀ : WithLp 2 (V × T)) :
    (vlmEarlyExitOutput layers L n x₀).fst = (vlmForward layers x₀ L).fst := by
  rfl

@[simp, grind =]
theorem vlmEarlyExitOutput_snd (layers : ℕ → VlmLayer V T) (L n : ℕ)
    (x₀ : WithLp 2 (V × T)) :
    (vlmEarlyExitOutput layers L n x₀).snd =
      vlmEarlyExitText layers (vlmForward layers x₀ L).fst (vlmForward layers x₀ L).snd L n := by
  rfl

end VlmSkipping

/-! ### Empirical metrics and skippable-layer selection -/

section EmpiricalMetrics

/-- Average adjacent-layer cosine distance `D_ℓ^{(M)} = (1/N_M) ∑_i ρ(h_{ℓ, i}^M, h_{ℓ-1, i}^M)`
over `N` tokens (`N = 0` yields `0`). -/
@[nolint defsWithUnderscore]
noncomputable def avgAdjCosineDist {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (h : ℕ → Fin N → H) (l : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, cosineDist (h l i) (h (l - 1) i)

/-- Definitional unfolding of `avgAdjCosineDist`. -/
theorem avgAdjCosineDist_def {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (h : ℕ → Fin N → H) (l : ℕ) :
    avgAdjCosineDist h l = (N : ℝ)⁻¹ * ∑ i : Fin N, cosineDist (h l i) (h (l - 1) i) := by
  rfl

/-- Empirical `t`-proximal fraction `p_ℓ(t; H_M) = (1/N_M) ∑_i 1{ρ(h_{ℓ, i}^M, h_{ℓ-1, i}^M) < t}`
over `N` tokens (`N = 0` yields `0`). -/
@[nolint defsWithUnderscore]
noncomputable def proximalProb {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (h : ℕ → Fin N → H) (t : ℝ) (l : ℕ) : ℝ := by
  classical
  exact (N : ℝ)⁻¹ *
    ((Finset.univ.filter fun i : Fin N ↦ cosineDist (h l i) (h (l - 1) i) < t).card : ℝ)

/-- Definitional unfolding of `proximalProb`. -/
theorem proximalProb_def {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (h : ℕ → Fin N → H) (t : ℝ) (l : ℕ) :
    proximalProb h t l = (by
      classical
      exact (N : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : Fin N ↦ cosineDist (h l i) (h (l - 1) i) < t).card : ℝ)) := by
  rfl

/-- Visual Attention Ratio `VAR^{(ℓ)}(y_k) = ∑_j ∑_i A_k^{(ℓ, j)}(a_k, i)` summing attention
weights from text token `y_k` to all image tokens across all attention heads. -/
@[nolint defsWithUnderscore]
def visualAttentionRatio {h n : ℕ} (A : Fin h → Fin n → ℝ) : ℝ :=
  ∑ j : Fin h, ∑ i : Fin n, A j i

/-- Definitional unfolding of `visualAttentionRatio`. -/
theorem visualAttentionRatio_def {h n : ℕ} (A : Fin h → Fin n → ℝ) :
    visualAttentionRatio A = ∑ j : Fin h, ∑ i : Fin n, A j i := by
  rfl

/-- Prefix condition for Late Entry at layer `l ∈ {1, ..., N}`: every layer `k ∈ {1, ..., l}`
satisfies `D_k < ε_g` and `P_k ≥ α`. -/
@[nolint defsWithUnderscore]
def lateEntryEligible (N : ℕ) (D_g P_p : ℕ → ℝ) (ε_g α : ℝ) (l : ℕ) : Prop :=
  1 ≤ l ∧ l ≤ N ∧ ∀ k ∈ Finset.Icc 1 l, D_g k < ε_g ∧ α ≤ P_p k

@[simp, grind =]
theorem lateEntryEligible_iff (N : ℕ) (D_g P_p : ℕ → ℝ) (ε_g α : ℝ) (l : ℕ) :
    lateEntryEligible N D_g P_p ε_g α l ↔
      1 ≤ l ∧ l ≤ N ∧ ∀ k ∈ Finset.Icc 1 l, D_g k < ε_g ∧ α ≤ P_p k := by
  rfl

/-- Suffix condition for Early Exit at layer `l ∈ {1, ..., N}`: every layer `k ∈ {l, ..., N}`
satisfies `D_k < ε_g`, `P_k ≥ α`, and `V_k < τ`. -/
@[nolint defsWithUnderscore]
def earlyExitEligible (N : ℕ) (D_g P_p V_var : ℕ → ℝ) (ε_g α τ : ℝ) (l : ℕ) : Prop :=
  1 ≤ l ∧ l ≤ N ∧ ∀ k ∈ Finset.Icc l N, D_g k < ε_g ∧ α ≤ P_p k ∧ V_var k < τ

@[simp, grind =]
theorem earlyExitEligible_iff (N : ℕ) (D_g P_p V_var : ℕ → ℝ) (ε_g α τ : ℝ) (l : ℕ) :
    earlyExitEligible N D_g P_p V_var ε_g α τ l ↔
      1 ≤ l ∧ l ≤ N ∧ ∀ k ∈ Finset.Icc l N, D_g k < ε_g ∧ α ≤ P_p k ∧ V_var k < τ := by
  rfl

/-- Label-free **Late Entry** layer selection (`find_layers` step 2): largest `l ∈ {1, ..., N}`
satisfying `lateEntryEligible`, or `none` if no layer is eligible. -/
@[nolint defsWithUnderscore]
noncomputable def findLateEntryLayer (N : ℕ) (D_g P_p : ℕ → ℝ) (ε_g α : ℝ) : Option ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun l ↦
    ∀ k ∈ Finset.Icc 1 l, D_g k < ε_g ∧ α ≤ P_p k).max

/-- Label-free **Early Exit** layer selection (`find_layers` step 3): smallest `l ∈ {1, ..., N}`
satisfying `earlyExitEligible`, or `none` if no layer is eligible. -/
@[nolint defsWithUnderscore]
noncomputable def findEarlyExitLayer (N : ℕ) (D_g P_p V_var : ℕ → ℝ) (ε_g α τ : ℝ) :
    Option ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun l ↦
    ∀ k ∈ Finset.Icc l N, D_g k < ε_g ∧ α ≤ P_p k ∧ V_var k < τ).min

private lemma finset_max_eq_some_iff (s : Finset ℕ) (L : ℕ) :
    s.max = some L ↔ L ∈ s ∧ ∀ l ∈ s, l ≤ L := by
  rw [WithBot.some_eq_coe]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [WithBot.bot_ne_coe]
  · obtain ⟨a, ha_eq⟩ := Finset.max_of_nonempty hne
    have ha : a ∈ s := Finset.mem_of_max ha_eq
    have hle : ∀ l ∈ s, l ≤ a := fun l hl ↦ by
      have h1 : (l : WithBot ℕ) ≤ s.max := Finset.le_max hl
      rw [ha_eq] at h1
      exact WithBot.coe_le_coe.1 h1
    rw [ha_eq, WithBot.coe_eq_coe]
    exact ⟨fun h ↦ h ▸ ⟨ha, hle⟩, fun ⟨hL, hLmax⟩ ↦ le_antisymm (hLmax a ha) (hle L hL)⟩

private lemma finset_min_eq_some_iff (s : Finset ℕ) (j : ℕ) :
    s.min = some j ↔ j ∈ s ∧ ∀ l ∈ s, j ≤ l := by
  rw [WithTop.some_eq_coe]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨a, ha_eq⟩ := Finset.min_of_nonempty hne
    have ha : a ∈ s := Finset.mem_of_min ha_eq
    have hle : ∀ l ∈ s, a ≤ l := fun l hl ↦ by
      have h1 : s.min ≤ (l : WithTop ℕ) := Finset.min_le hl
      rw [ha_eq] at h1
      exact WithTop.coe_le_coe.1 h1
    rw [ha_eq, WithTop.coe_eq_coe]
    exact ⟨fun h ↦ h ▸ ⟨ha, hle⟩, fun ⟨hj, hjmin⟩ ↦ le_antisymm (hle j hj) (hjmin a ha)⟩

/-- `findLateEntryLayer` returns `some L` iff `L` is the greatest layer in `{1, ..., N}`
satisfying the Late Entry prefix condition. -/
theorem findLateEntryLayer_eq_some_iff (N : ℕ) (D_g P_p : ℕ → ℝ) (ε_g α : ℝ) (L : ℕ) :
    findLateEntryLayer N D_g P_p ε_g α = some L ↔
      lateEntryEligible N D_g P_p ε_g α L ∧
        ∀ l, lateEntryEligible N D_g P_p ε_g α l → l ≤ L := by
  classical
  change ((Finset.Icc 1 N).filter fun m ↦
    ∀ k ∈ Finset.Icc 1 m, D_g k < ε_g ∧ α ≤ P_p k).max = some L ↔ _
  rw [finset_max_eq_some_iff]
  simp only [Finset.mem_filter, Finset.mem_Icc, lateEntryEligible, and_assoc]

/-- `findEarlyExitLayer` returns `some j` iff `j` is the least layer in `{1, ..., N}`
satisfying the Early Exit suffix condition. -/
theorem findEarlyExitLayer_eq_some_iff (N : ℕ) (D_g P_p V_var : ℕ → ℝ) (ε_g α τ : ℝ) (j : ℕ) :
    findEarlyExitLayer N D_g P_p V_var ε_g α τ = some j ↔
      earlyExitEligible N D_g P_p V_var ε_g α τ j ∧
        ∀ l, earlyExitEligible N D_g P_p V_var ε_g α τ l → j ≤ l := by
  classical
  change ((Finset.Icc 1 N).filter fun m ↦
    ∀ k ∈ Finset.Icc m N, D_g k < ε_g ∧ α ≤ P_p k ∧ V_var k < τ).min = some j ↔ _
  rw [finset_min_eq_some_iff]
  simp only [Finset.mem_filter, Finset.mem_Icc, earlyExitEligible, and_assoc]

end EmpiricalMetrics

/-! ### Partial Information Decomposition (PID) and BROJA optimization -/

section PartialInfoDecomp

/-- Nonnegative Partial Information Decomposition (PID) of mutual information `I(X; Y, Z)`,
`I(X; Y)`, and `I(X; Z)` into unique, redundant, and synergistic atoms. -/
@[ext]
structure PidDecomposition {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) where
  /-- Unique information `Uni(X : Y \ Z)` carried by `Y`. -/
  uniY : ℝ
  /-- Unique information `Uni(X : Z \ Y)` carried by `Z`. -/
  uniZ : ℝ
  /-- Redundant information `Red(X : Y, Z)` shared by `Y` and `Z`. -/
  red : ℝ
  /-- Synergistic information `Syn(X : Y, Z)` joint to `Y` and `Z`. -/
  syn : ℝ
  /-- Nonnegativity of `Uni(X : Y \ Z)`. -/
  uniY_nonneg : 0 ≤ uniY
  /-- Nonnegativity of `Uni(X : Z \ Y)`. -/
  uniZ_nonneg : 0 ≤ uniZ
  /-- Nonnegativity of `Red(X : Y, Z)`. -/
  red_nonneg : 0 ≤ red
  /-- Nonnegativity of `Syn(X : Y, Z)`. -/
  syn_nonneg : 0 ≤ syn
  /-- Total mutual information identity `I(X; (Y, Z)) = Uni(Y) + Uni(Z) + Red + Syn`. -/
  joint_eq : (mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P).toReal = uniY + uniZ + red + syn
  /-- First marginal identity `I(X; Y) = Uni(X : Y \ Z) + Red(X : Y, Z)`. -/
  fst_eq : (mutualInfoRV X Y P).toReal = uniY + red
  /-- Second marginal identity `I(X; Z) = Uni(X : Z \ Y) + Red(X : Y, Z)`. -/
  snd_eq : (mutualInfoRV X Z P).toReal = uniZ + red

attribute [nolint defsWithUnderscore] PidDecomposition.uniY PidDecomposition.uniZ
attribute [nolint defsWithUnderscore] PidDecomposition.red PidDecomposition.syn

/-- Marginal-preserving joint distribution family `Δ_P` in the BROJA formulation of unique
information, instantiated via the canonical carrier `InformationTheory.brojaCouplings`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev brojaMarginals {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    Set (Measure (α × β × γ)) :=
  InformationTheory.brojaCouplings (P.map fun ω ↦ (X ω, Y ω, Z ω))

/-- Definitional unfolding of `brojaMarginals`. -/
theorem brojaMarginals_def {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    brojaMarginals X Y Z P =
      InformationTheory.brojaCouplings (P.map fun ω ↦ (X ω, Y ω, Z ω)) := by
  rfl

/-- BROJA unique information `Uni(X : Y \ Z) = inf_{Q ∈ Δ_P} I_Q(X; Y | Z)`, instantiated via
the canonical carrier `InformationTheory.brojaUniqueInfoRVReal`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev brojaUni {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : ℝ :=
  InformationTheory.brojaUniqueInfoRVReal X Y Z P

/-- Definitional unfolding of `brojaUni`. -/
theorem brojaUni_def {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    brojaUni X Y Z P = InformationTheory.brojaUniqueInfoRVReal X Y Z P := by
  rfl

end PartialInfoDecomp

end Papers.arxiv_2509_25584
