module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadi Abbaszadehpeivasti and Moslem Zamani, "On the convergence rate of the Douglas-Rachford
splitting algorithm", arXiv:2509.06676v2 (preprint dated 2025-09-13),
https://arxiv.org/abs/2509.06676v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2509_06676.Defs

import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# Convex Composite Optimization, Silver Stepsize, and Accelerated DRS (`arXiv:2509.06676v2`)

Complete formalization of Section 5, Section 5.1 (*Silver Stepsize Schedule*),
and Section 5.2 (*Accelerated DRS algorithm*) of Hadi Abbaszadehpeivasti and Moslem Zamani,
*"On the convergence rate of the Douglas-Rachford splitting algorithm"* (`arXiv:2509.06676v2`,
2025-09-13):

1. **Composite optimality bridge**:
   equivalence between global minimization of `f + g` and the monotone inclusion
   `0 ∈ ∂ g(x) + ∂ f(x)` (`isMinOn_composite_iff_mem_zeroSet`), global optimality of
   `xStar = prox_{γ f}(wStar)` for fixed points `wStar` (`composite_xStar_isMinOn_of_fixedPt`), and
   nonnegativity of the real-valued composite objective gap
   (`composite_toReal_sub_nonneg_of_fixedPt`).
2. **Constant-relaxation composite DRS conjecture (`\label{Conjecture_2}`, lines 594–599)**:
   `Conjecture2` (`conjecture2_def`, `conjecture2_iff`) stating the exact `O(1 / N)` objective-gap
   bound `1 / (4 * γ * ((N - 1) * λ + 1)) * ‖w₁ - wStar‖ ^ 2` for Algorithm 2,
   together with a non-degenerate quadratic witness on `EuclideanSpace ℝ (Fin 2)` across all
   horizons `N ≥ 1` (`conjecture2_quadratic_witness`).
3. **Silver Stepsize Schedule for gradient descent (`\label{P_P}`, Theorem, Huber tightness)**:
   inductive Lyapunov inequality (`silver_gd_lyapunov_nonneg`), exact `1 / (4 * ρ ^ k - 2)` rate for
   `1`-smooth convex minimization (`silver_gd_rate`), rescaled `L / (4 * ρ ^ k - 2)` rate for
   `L`-smooth convex minimization (`silver_gd_rate_of_L_smooth`), and tightness via a lifted Huber
   objective on `EuclideanSpace ℝ (Fin n)` for all `n ≥ 1` and `k ≥ 1` (`silver_gd_tight_huber`).
4. **Silver-scheduled composite DRS (`\label{Conjecture_2}`, lines 742–750)**:
   variable-relaxation iterates `drsSilverW`, `drsSilverX`, `drsSilverY` driven by `λ = (π_k, 1)`,
   fixed-point invariance, finiteness of `g(y^i)`, `ConjectureSilverDRS` (`conjectureSilverDRS_def`,
   `conjectureSilverDRS_iff`), and a non-degenerate quadratic witness
   (`conjectureSilverDRS_quadratic_witness`).
5. **Accelerated DRS (`\label{ADRS_O}`, lines 753–785)**:
   finiteness of `g(y^k)` and fixed-point invariance for Algorithm 3, `Conjecture4`
   (`conjecture4_def`, `conjecture4_iff`) stating the `O(1 / N ^ 2)` objective-gap bound
   `2 / (γ * ((N ^ 2 + 7 * N - 8) * λ + 8)) * ‖w₁ - wStar‖ ^ 2`, and a non-degenerate quadratic
   witness with active momentum (`conjecture4_quadratic_witness`).

All paper-specific declarations live in `namespace Papers.arxiv_2509_06676`.

## Main declarations

- **Composite optimality**: `isMinOn_composite_iff_mem_zeroSet`,
  `composite_xStar_isMinOn_of_fixedPt`, `composite_toReal_sub_nonneg_of_fixedPt`.
- **Constant-relaxation composite DRS conjecture**: `Conjecture2`, `conjecture2_def`,
  `conjecture2_iff`, `conjecture2_quadratic_witness`.
- **Silver Stepsize gradient descent**: `silver_gd_lyapunov_nonneg`, `silver_gd_rate`,
  `silver_gd_rate_of_L_smooth`, `silver_gd_tight_huber`.
- **Silver-scheduled composite DRS**: `drsSilverW`, `drsSilverW_def`, `drsSilverW_one`,
  `drsSilverW_succ`, `drsSilverX`, `drsSilverX_def`, `drsSilverY`, `drsSilverY_def`,
  `apply_drsSilverY_ne_bot_and_ne_top`, `drsSilverW_of_mem_fixedPoints`, `ConjectureSilverDRS`,
  `conjectureSilverDRS_def`, `conjectureSilverDRS_iff`, `conjectureSilverDRS_quadratic_witness`.
- **Accelerated DRS conjecture**: `apply_adrsY_ne_bot_and_ne_top`, `adrsPair_of_mem_fixedPoints`,
  `Conjecture4`, `conjecture4_def`, `conjecture4_iff`, `conjecture4_quadratic_witness`.

## Source correspondence

- `\label{Comp_S}`, `\label{assumption2}` (lines 546–592):
  `isMinOn_composite_iff_mem_zeroSet`, `composite_xStar_isMinOn_of_fixedPt`,
  `composite_toReal_sub_nonneg_of_fixedPt`.
- `\label{DRS_O}`, `\label{Conjecture_2}` (first occurrence, lines 594–599): `Conjecture2`,
  `conjecture2_def`, `conjecture2_iff`, `conjecture2_quadratic_witness`.
- `\label{P_P}`, `\label{M.I}` (lines 604–721):
  `silver_gd_lyapunov_nonneg`.
- Unlabelled Theorem & Huber tightness remark (lines 723–735): `silver_gd_rate`,
  `silver_gd_rate_of_L_smooth`, `silver_gd_tight_huber`.
- `\label{Conjecture_2}` (second occurrence, lines 742–750): `drsSilverW`, `drsSilverX`,
  `drsSilverY`, `ConjectureSilverDRS`, `conjectureSilverDRS_def`, `conjectureSilverDRS_iff`,
  `conjectureSilverDRS_quadratic_witness`.
- `\label{ADRS_O}`, `\label{Conjecture_4}` (lines 753–785): `apply_adrsY_ne_bot_and_ne_top`,
  `adrsPair_of_mem_fixedPoints`, `Conjecture4`, `conjecture4_def`, `conjecture4_iff`,
  `conjecture4_quadratic_witness`.

## Formalization Notes

None. (Note: in `INFORMS-IJOC-Template.tex`, both the
constant-relaxation conjecture at line 594 and the Silver-schedule conjecture at line 742 carry the
duplicate LaTeX label `\label{Conjecture_2}`; they are formalized distinctly as `Conjecture2` and
`ConjectureSilverDRS`.)
-/

public section

namespace Papers.arxiv_2509_06676

open Filter MonotoneOperator Optimization Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Composite Optimality Bridge and Constant-Relaxation Conjecture -/

section CompositeOptimality

/-- Equivalence between unconstrained composite convex minimization and monotone inclusion on
`EuclideanSpace ℝ (Fin n)`: when `f` is `L`-smooth closed proper convex and `g` is closed proper
convex, `xStar` globally minimizes `x ↦ f x + g x` if and only if `0 ∈ ∂ g(xStar) + ∂ f(xStar)`. -/
theorem isMinOn_composite_iff_mem_zeroSet {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EReal} {L : ℝ}
    (hf : IsLSmoothConvex L f) (hg : IsClosedProperConvex g)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsMinOn (fun x ↦ f x + g x) Set.univ xStar ↔
      xStar ∈ zeroSet (opAdd
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f)) := by
  obtain ⟨hfin, grad, hsmooth, _⟩ := hf.exists_hasLipschitzGrad
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  have hprop : IsProperPotential (fun x ↦ f x + g x) :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨(hfin z).1, hg.ne_bot z⟩,
      x₀, EReal.add_ne_top (hfin x₀).2 hx₀⟩
  rw [← zero_mem_subdifferential_iff_isMinOn (innerₗ (EuclideanSpace ℝ (Fin n))) hprop]
  have hcomm : (fun x ↦ f x + g x) = g + f := funext fun x ↦ add_comm (f x) (g x)
  have hqual : ∃ z₀ : EuclideanSpace ℝ (Fin n),
      g z₀ ≠ ⊤ ∧ f z₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, f w ≤ (M : EReal) := by
    refine ⟨x₀, hx₀, (hfin x₀).2, (f x₀).toReal + 1, ?_⟩
    have hev : ∀ᶠ w in 𝓝 x₀, (f w).toReal < (f x₀).toReal + 1 :=
      hsmooth.continuous.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one _))
    refine hev.mono fun w hw ↦ ?_
    rw [← EReal.coe_toReal (hfin w).2 (hfin w).1]
    exact EReal.coe_le_coe_iff.mpr hw.le
  rw [hcomm, TauCeti.subdifferential_innerₗ_add_eq hg.convex_epigraph
    hf.isClosedProperConvex.convex_epigraph hg.ne_bot hf.isClosedProperConvex.ne_bot hqual xStar,
    mem_zeroSet_iff, mem_opAdd_iff, Set.mem_add]

/-- Under `Assumption2` (`γ > 0`, `lam ≠ 0`), every fixed point `wStar` of the Douglas–Rachford
operator for `(∂ g, ∂ f)` yields a finite global minimizer `xStar = prox_{γ f}(wStar)` of `f + g`
solving `0 ∈ ∂ g(xStar) + ∂ f(xStar)`. -/
theorem composite_xStar_isMinOn_of_fixedPt {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EReal} {L γ lam : ℝ}
    (hA : Assumption2 f g L γ lam) (hγ : 0 < γ) (hlam : lam ≠ 0)
    {wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ Function.fixedPoints
      (drOperator
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ lam)) :
    let xStar := proximalOp f γ.toNNReal wStar
    f xStar ≠ ⊥ ∧ f xStar ≠ ⊤ ∧ g xStar ≠ ⊥ ∧ g xStar ≠ ⊤ ∧
      IsMinOn (fun x ↦ f x + g x) Set.univ xStar ∧
      xStar ∈ zeroSet (opAdd
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f)) := by
  obtain ⟨hf_bot, hf_top, hg_bot, hg_top, hmin⟩ :=
    isMinOn_add_of_mem_fixedPoints_subdifferential hA.isLSmoothConvex.isClosedProperConvex
      hA.isClosedProperConvex hγ hlam hwStar
  exact ⟨hf_bot, hf_top, hg_bot, hg_top, hmin,
    (isMinOn_composite_iff_mem_zeroSet hA.isLSmoothConvex hA.isClosedProperConvex).mp hmin⟩

/-- Nonnegativity of the real-valued composite suboptimality gap `(f y).toReal + (g y).toReal -
(f xStar).toReal - (g xStar).toReal` at any feasible point `y` (`g y ≠ ⊤`) under `Assumption2`. -/
theorem composite_toReal_sub_nonneg_of_fixedPt {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EReal} {L γ lam : ℝ}
    (hA : Assumption2 f g L γ lam) (hγ : 0 < γ) (hlam : lam ≠ 0)
    {wStar y : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ Function.fixedPoints
      (drOperator
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ lam))
    (hgy : g y ≠ ⊤) :
    let xStar := proximalOp f γ.toNNReal wStar
    0 ≤ (f y).toReal + (g y).toReal - (f xStar).toReal - (g xStar).toReal := by
  intro xStar
  obtain ⟨hfin_f, _⟩ := hA.1.exists_hasLipschitzGrad
  obtain ⟨hf_bot, hf_top, hg_bot, hg_top, hmin, _⟩ :=
    composite_xStar_isMinOn_of_fixedPt hA hγ hlam hwStar
  have hle : f xStar + g xStar ≤ f y + g y := hmin (mem_univ y)
  rw [← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_toReal hg_top hg_bot,
    ← EReal.coe_toReal (hfin_f y).2 (hfin_f y).1,
    ← EReal.coe_toReal hgy (hA.isClosedProperConvex.ne_bot y), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  linarith

/-- Conjectured exact `O(1 / N)` objective-gap convergence rate for constant-relaxation composite
Douglas–Rachford splitting under `Assumption2` with stepsize `γ ∈ (0, (2√2 - 1) / L)` and
relaxation parameter `lam ∈ (0, (1 + √5) / 2)`. -/
def Conjecture2 : Prop :=
  ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ lam : ℝ) (N : ℕ)
    (w₁ wStar : EuclideanSpace ℝ (Fin n)),
    1 ≤ N →
    Assumption2 f g L γ lam →
    γ ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / L) →
    lam ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) →
    wStar ∈ Function.fixedPoints
      (drOperator
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ lam) →
    let xStar := proximalOp f γ.toNNReal wStar
    let yN := drsCompositeY f g γ lam w₁ N
    (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
      (1 / (4 * γ * (((N : ℝ) - 1) * lam + 1))) * ‖w₁ - wStar‖ ^ 2

/-- Definitional equation for `Conjecture2`. -/
theorem conjecture2_def :
    Conjecture2 =
      (∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ lam : ℝ) (N : ℕ)
        (w₁ wStar : EuclideanSpace ℝ (Fin n)),
        1 ≤ N →
        Assumption2 f g L γ lam →
        γ ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / L) →
        lam ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) →
        wStar ∈ Function.fixedPoints
          (drOperator
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ lam) →
        let xStar := proximalOp f γ.toNNReal wStar
        let yN := drsCompositeY f g γ lam w₁ N
        (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
          (1 / (4 * γ * (((N : ℝ) - 1) * lam + 1))) * ‖w₁ - wStar‖ ^ 2) := by rfl

/-- Unfolding equivalence for `Conjecture2`. -/
@[simp, grind =] theorem conjecture2_iff :
    Conjecture2 ↔
      ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ lam : ℝ) (N : ℕ)
        (w₁ wStar : EuclideanSpace ℝ (Fin n)),
        1 ≤ N →
        Assumption2 f g L γ lam →
        γ ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / L) →
        lam ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) →
        wStar ∈ Function.fixedPoints
          (drOperator
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ lam) →
        let xStar := proximalOp f γ.toNNReal wStar
        let yN := drsCompositeY f g γ lam w₁ N
        (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
          (1 / (4 * γ * (((N : ℝ) - 1) * lam + 1))) * ‖w₁ - wStar‖ ^ 2 := by exact Iff.rfl

end CompositeOptimality

/-! ### Silver Stepsize Schedule for Gradient Descent -/

section SilverGradientDescent

/-- Inductive Lyapunov nonnegativity inequality for gradient descent on a convex `1`-smooth
function `F : EuclideanSpace ℝ (Fin n) → ℝ` with the Silver Stepsize Schedule `h = silverStep k`
at horizon `N = 2 ^ k - 1` (`1 ≤ k`). -/
theorem silver_gd_lyapunov_nonneg {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad 1 F g)
    (hmin : IsMinOn F Set.univ xStar) :
    let N := 2 ^ k - 1
    0 ≤ (2 * silverRatio ^ k - 1) * (F xStar - F (gdIter g (silverStep k) x₀ N))
      + (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2
      - ∑ i ∈ Finset.range N, silverStep k i *
          (F xStar - F (gdIter g (silverStep k) x₀ i)
            - ⟪g (gdIter g (silverStep k) x₀ i),
                xStar - gdIter g (silverStep k) x₀ i⟫_ℝ
            - (1 / 2 : ℝ) * ‖g (gdIter g (silverStep k) x₀ i)‖ ^ 2)
      - silverRatio ^ k *
          (F xStar - F (gdIter g (silverStep k) x₀ N)
            - ⟪g (gdIter g (silverStep k) x₀ N),
                xStar - gdIter g (silverStep k) x₀ N⟫_ℝ
            - (1 / 2 : ℝ) * ‖g (gdIter g (silverStep k) x₀ N)‖ ^ 2)
      - (1 / 2 : ℝ) *
          ‖gdIter g (silverStep k) x₀ N
            - silverRatio ^ k • g (gdIter g (silverStep k) x₀ N) - xStar‖ ^ 2 :=
  silverStepsize_lyapunov_nonneg hk hconv hsmooth hmin

/-- Exact suboptimality rate `1 / (4 * silverRatio ^ k - 2)` for gradient descent with the Silver
Stepsize Schedule on a convex `1`-smooth function `F : EuclideanSpace ℝ (Fin n) → ℝ` at horizon
`N = 2 ^ k - 1` (`1 ≤ k`). -/
theorem silver_gd_rate {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad 1 F g)
    (hmin : IsMinOn F Set.univ xStar) :
    F (gdIter g (silverStep k) x₀ (2 ^ k - 1)) - F xStar ≤
      (1 / (4 * silverRatio ^ k - 2)) * ‖x₀ - xStar‖ ^ 2 :=
  silverStepsize_gd_sub_le hk hconv hsmooth hmin

/-- Rescaled Silver Stepsize gradient-descent convergence bound `L / (4 * silverRatio ^ k - 2)` on
`EuclideanSpace ℝ (Fin n)` for a convex `L`-smooth function (`0 < L`, `1 ≤ k`) with stepsizes
`i ↦ silverStep k i / L`. -/
theorem silver_gd_rate_of_L_smooth {n : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hL : 0 < L) (hk : 1 ≤ k)
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hmin : IsMinOn F Set.univ xStar) :
    F (gdIter g (fun i ↦ silverStep k i / L) x₀ (2 ^ k - 1)) - F xStar ≤
      (L / (4 * silverRatio ^ k - 2)) * ‖x₀ - xStar‖ ^ 2 :=
  silverStepsize_gd_sub_le_of_hasLipschitzGrad hL hk hconv hsmooth hmin

/-- Tightness of `silver_gd_rate` on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) for every schedule
level `k ≥ 1`: lifting the scalar Huber function with threshold
`d = 1 / (2 * silverRatio ^ k - 1)` along the first coordinate yields a convex `1`-smooth
objective attaining exact equality in `1 / (4 * silverRatio ^ k - 2) * ‖x₀ - xStar‖ ^ 2` at
horizon `N = 2 ^ k - 1` from a non-minimizing initial point `x₀ ≠ xStar`. -/
theorem silver_gd_tight_huber {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ (F : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x₀ xStar : EuclideanSpace ℝ (Fin n)),
      x₀ ≠ xStar ∧
      ConvexOn ℝ Set.univ F ∧
      TauCeti.HasLipschitzGrad 1 F g ∧
      IsMinOn F Set.univ xStar ∧
      F (gdIter g (silverStep k) x₀ (2 ^ k - 1)) - F xStar =
        (1 / (4 * silverRatio ^ k - 2)) * ‖x₀ - xStar‖ ^ 2 := by
  set r : ℝ := silverRatio ^ k
  have hr_gt : 2 < r := by
    have h1 : silverRatio ≤ r := le_self_pow₀ (by linarith [two_lt_silverRatio]) (by omega)
    linarith [two_lt_silverRatio]
  have hden_pos : 0 < 2 * r - 1 := by linarith
  set d : ℝ := 1 / (2 * r - 1)
  have hd_pos : 0 < d := by positivity
  have hd : 0 ≤ d := hd_pos.le
  have hconv1 : ConvexOn ℝ Set.univ (huber d) := convexOn_huber hd
  have hsmooth1 : TauCeti.HasLipschitzGrad 1 (huber d) (huberDeriv d) :=
    hasLipschitzGrad_huber hd
  have hmin1 : IsMinOn (huber d) Set.univ 0 := isMinOn_huber_zero hd
  let i₀ : Fin n := ⟨0, hn⟩
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ huber d (π x)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ EuclideanSpace.single i₀ (huberDeriv d (π x))
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h0
    simp [x₀] at hc
  have hconv : ConvexOn ℝ Set.univ F := hconv1.comp_linearMap π.toLinearMap
  have hsmooth : TauCeti.HasLipschitzGrad 1 F g := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd_comp : HasFDerivAt F ((huberDeriv d (π x)) • π) x := by
        have hcomp := (hasDerivAt_huber hd (π x)).hasFDerivAt.comp x π.hasFDerivAt
        refine hcomp.congr_fderiv ?_
        ext v
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul, mul_comm]
      refine hd_comp.congr_fderiv ?_
      ext v
      simp [g, π, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    · rw [one_mul]
      have h1d := hsmooth1.lipschitz (π x) (π y)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h1d
      have hnorm_single : ‖g x - g y‖ = |huberDeriv d (π x) - huberDeriv d (π y)| := by
        dsimp only [g]
        rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
      have hcoord : |π x - π y| ≤ ‖x - y‖ := by
        simpa [π, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i₀
      exact (hnorm_single.trans_le h1d).trans hcoord
  have hmin : IsMinOn F Set.univ 0 := fun x _ ↦ by
    dsimp only [F]
    rw [map_zero]
    exact hmin1 (mem_univ (π x))
  set N : ℕ := 2 ^ k - 1
  have hhd : (2 * r - 1) * d = 1 := mul_one_div_cancel hden_pos.ne'
  have hcoord_ge : ∀ m ≤ N, d ≤ 1 - d * ∑ i ∈ Finset.range m, silverStep k i := by
    intro m hm
    have hsum_le : ∑ i ∈ Finset.range m, silverStep k i ≤ r - 1 := by
      calc ∑ i ∈ Finset.range m, silverStep k i
          ≤ ∑ i ∈ Finset.range N, silverStep k i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
              fun i _ _ ↦ silverStep_nonneg k i
        _ = r - 1 := sum_silverStep_range hk
    have hmul_le : d * ∑ i ∈ Finset.range m, silverStep k i ≤ d * (r - 1) :=
      mul_le_mul_of_nonneg_left hsum_le hd
    have hrd : 1 - d * (r - 1) = r * d := by
      calc 1 - d * (r - 1) = (2 * r - 1) * d - d * (r - 1) := by rw [hhd]
        _ = r * d := by ring
    have hd_le_rd : d ≤ r * d := by
      calc d = 1 * d := (one_mul d).symm
        _ ≤ r * d := mul_le_mul_of_nonneg_right (by linarith) hd
    linarith
  have htraj : ∀ m ≤ N,
      gdIter g (silverStep k) x₀ m =
        EuclideanSpace.single i₀ (1 - d * ∑ i ∈ Finset.range m, silverStep k i) := by
    intro m hm
    induction m with
    | zero => simp [x₀]
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      rw [gdIter_succ, ih hm_le]
      set tm : ℝ := 1 - d * ∑ i ∈ Finset.range m, silverStep k i
      have hπm : π (EuclideanSpace.single i₀ tm) = tm := by
        dsimp only [π]
        rw [PiLp.proj_apply, PiLp.single_eq_same]
      have hgm : g (EuclideanSpace.single i₀ tm) = EuclideanSpace.single i₀ d := by
        dsimp only [g]
        rw [hπm, huberDeriv_of_le hd (hcoord_ge m hm_le)]
      have hsm : silverStep k m • EuclideanSpace.single i₀ d =
          EuclideanSpace.single i₀ (silverStep k m * d) := by
        ext j
        simp [PiLp.single_apply, mul_ite, mul_zero]
      rw [hgm, hsm, ← PiLp.single_sub, Finset.sum_range_succ]
      congr 1
      ring
  have hnorm_x₀ : ‖x₀ - (0 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    rw [sub_zero, PiLp.norm_single, norm_one]
  refine ⟨F, g, x₀, 0, hx₀_ne, hconv, hsmooth, hmin, ?_⟩
  have htN_eq : 1 - d * ∑ i ∈ Finset.range N, silverStep k i = r * d := by
    rw [sum_silverStep_range hk]
    calc 1 - d * (r - 1) = (2 * r - 1) * d - d * (r - 1) := by rw [hhd]
      _ = r * d := by ring
  have hd_lt_tN : d < r * d := by
    calc d = 1 * d := (one_mul d).symm
      _ < r * d := mul_lt_mul_of_pos_right (by linarith) hd_pos
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [map_zero, huber_zero hd]
  rw [htraj N le_rfl, htN_eq, hF0, sub_zero, hnorm_x₀, one_pow, mul_one]
  dsimp only [F, π]
  rw [PiLp.proj_apply, PiLp.single_eq_same,
    huber_of_lt_abs (hd_lt_tN.trans_le (le_abs_self _)),
    abs_of_pos (hd_pos.trans hd_lt_tN)]
  have hden4 : 4 * r - 2 ≠ 0 := by linarith
  rw [eq_div_iff hden4]
  calc (d * (r * d) - (1 / 2 : ℝ) * d ^ 2) * (4 * r - 2)
      = ((2 * r - 1) * d) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hhd]
    _ = 1 := one_pow 2

end SilverGradientDescent

/-! ### Composite DRS with Silver Stepsize Relaxation Schedule -/

section SilverDRS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Iterated composite Douglas–Rachford sequence `w^i` (`1`-based: `w^1 = w₁`,
`w^{i+1} = w^i + λ_i • (y^i - x^i)`) with Silver Stepsize relaxation schedule `λ = (π_k, 1)`
(`λ_i = silverStep k (i - 1)` for `1 ≤ i < 2 ^ k`, and `λ_i = 1` for `i ≥ 2 ^ k`). -/
noncomputable def drsSilverW (f g : H → EReal) (γ : ℝ) (k : ℕ) (w₁ : H) : ℕ → H
  | 0 => w₁
  | 1 => w₁
  | i + 2 =>
      let wi := drsSilverW f g γ k w₁ (i + 1)
      let xi := proximalOp f γ.toNNReal wi
      let yi := proximalOp g γ.toNNReal ((2 : ℝ) • xi - wi)
      let lami := if i + 1 < 2 ^ k then silverStep k i else 1
      wi + lami • (yi - xi)

/-- Pattern-matching defining equation for `drsSilverW`. -/
theorem drsSilverW_def (f g : H → EReal) (γ : ℝ) (k : ℕ) (w₁ : H) (i : ℕ) :
    drsSilverW f g γ k w₁ i =
      match i with
      | 0 => w₁
      | 1 => w₁
      | m + 2 =>
          let wm := drsSilverW f g γ k w₁ (m + 1)
          let xm := proximalOp f γ.toNNReal wm
          let ym := proximalOp g γ.toNNReal ((2 : ℝ) • xm - wm)
          let lamm := if m + 1 < 2 ^ k then silverStep k m else 1
          wm + lamm • (ym - xm) := by
  cases i with
  | zero => rfl
  | succ j => cases j <;> rfl

/-- Initial iterate `drsSilverW f g γ k w₁ 1 = w₁`. -/
@[simp, grind =] theorem drsSilverW_one (f g : H → EReal) (γ : ℝ) (k : ℕ) (w₁ : H) :
    drsSilverW f g γ k w₁ 1 = w₁ := by rfl

/-- First proximal iterate `x^i = prox_{γ f}(w^i)` of Silver-scheduled composite DRS. -/
noncomputable def drsSilverX (f g : H → EReal) (γ : ℝ) (k : ℕ) (w₁ : H) (i : ℕ) : H :=
  proximalOp f γ.toNNReal (drsSilverW f g γ k w₁ i)

/-- Definitional equation for `drsSilverX`. -/
theorem drsSilverX_def (f g : H → EReal) (γ : ℝ) (k : ℕ) (w₁ : H) (i : ℕ) :
    drsSilverX f g γ k w₁ i = proximalOp f γ.toNNReal (drsSilverW f g γ k w₁ i) := by rfl

/-- Second proximal iterate `y^i = prox_{γ g}(2 x^i - w^i)` of Silver-scheduled composite DRS. -/
noncomputable def drsSilverY (f g : H → EReal) (γ : ℝ) (k : ℕ) (w₁ : H) (i : ℕ) : H :=
  proximalOp g γ.toNNReal ((2 : ℝ) • drsSilverX f g γ k w₁ i - drsSilverW f g γ k w₁ i)

/-- Definitional equation for `drsSilverY`. -/
theorem drsSilverY_def (f g : H → EReal) (γ : ℝ) (k : ℕ) (w₁ : H) (i : ℕ) :
    drsSilverY f g γ k w₁ i =
      proximalOp g γ.toNNReal ((2 : ℝ) • drsSilverX f g γ k w₁ i - drsSilverW f g γ k w₁ i) := by
  rfl

/-- One-step recurrence of Silver-scheduled composite DRS for `1 ≤ i`:
`w^{i+1} = w^i + (if i < 2 ^ k then silverStep k (i - 1) else 1) • (y^i - x^i)`. -/
theorem drsSilverW_succ (f g : H → EReal) (γ : ℝ) (k : ℕ) (w₁ : H) {i : ℕ} (hi : 1 ≤ i) :
    drsSilverW f g γ k w₁ (i + 1) =
      drsSilverW f g γ k w₁ i +
        (if i < 2 ^ k then silverStep k (i - 1) else 1) •
          (drsSilverY f g γ k w₁ i - drsSilverX f g γ k w₁ i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

end SilverDRS

section SilverDRSHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toNNReal_coe_eq_of_pos {γ : ℝ} (hγ : 0 < γ) : γ.toNNReal = ⟨γ, hγ.le⟩ :=
  Subtype.ext (Real.coe_toNNReal γ hγ.le)

/-- At every step `i` of Silver-scheduled composite DRS (`γ > 0`), `g (drsSilverY ... i)` is
finite. -/
theorem apply_drsSilverY_ne_bot_and_ne_top {f g : H → EReal} (hg : IsClosedProperConvex g)
    {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (w₁ : H) (i : ℕ) :
    g (drsSilverY f g γ k w₁ i) ≠ ⊥ ∧ g (drsSilverY f g γ k w₁ i) ≠ ⊤ := by
  have hτ : (0 : ℝ≥0) < γ.toNNReal := Real.toNNReal_pos.mpr hγ
  exact ⟨hg.ne_bot _, apply_proximalOp_ne_top
    (isProperPotential_of_isClosedProperConvex hg) hg.convex_epigraph
    hg.lowerSemicontinuous hτ _⟩

private lemma prox_sub_eq_zero_of_mem_fixedPoints {f g : H → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g) {γ lam : ℝ} (hγ : 0 < γ)
    (hlam : lam ≠ 0) {wStar : H}
    (hwStar : wStar ∈ Function.fixedPoints
      (drOperator (TauCeti.subdifferential (innerₗ H) g)
        (TauCeti.subdifferential (innerₗ H) f) γ lam)) :
    proximalOp g γ.toNNReal ((2 : ℝ) • proximalOp f γ.toNNReal wStar - wStar) -
      proximalOp f γ.toNNReal wStar = 0 := by
  have hpf : proximalOp f γ.toNNReal wStar =
      resolvent (TauCeti.subdifferential (innerₗ H) f) γ wStar := by
    rw [toNNReal_coe_eq_of_pos hγ]
    exact (resolvent_subdifferential_eq_proximalOp_of_pos
      (isProperPotential_of_isClosedProperConvex hf) hf.convex_epigraph
      hf.lowerSemicontinuous hγ wStar).symm
  have hpg : proximalOp g γ.toNNReal ((2 : ℝ) • proximalOp f γ.toNNReal wStar - wStar) =
      resolvent (TauCeti.subdifferential (innerₗ H) g) γ
        ((2 : ℝ) • resolvent (TauCeti.subdifferential (innerₗ H) f) γ wStar - wStar) := by
    rw [hpf, toNNReal_coe_eq_of_pos hγ]
    exact (resolvent_subdifferential_eq_proximalOp_of_pos
      (isProperPotential_of_isClosedProperConvex hg) hg.convex_epigraph
      hg.lowerSemicontinuous hγ _).symm
  have hpr : resolvent (TauCeti.subdifferential (innerₗ H) g) γ
      ((2 : ℝ) • resolvent (TauCeti.subdifferential (innerₗ H) f) γ wStar - wStar) =
      resolvent (TauCeti.subdifferential (innerₗ H) f) γ wStar :=
    (mem_fixedPoints_peacemanRachfordOp_iff _ _ γ wStar).mp
      ((mem_fixedPoints_drOperator_iff _ _ γ hlam).mp hwStar)
  rw [hpg, hpf, hpr, sub_self]

/-- Every fixed point `wStar` of `drOperator (∂ g) (∂ f) γ 1` (`γ > 0`) is stationary under
`drsSilverW` at all steps `i`. -/
theorem drsSilverW_of_mem_fixedPoints {f g : H → EReal} (hf : IsClosedProperConvex f)
    (hg : IsClosedProperConvex g) {γ : ℝ} (hγ : 0 < γ) (k : ℕ) {wStar : H}
    (hwStar : wStar ∈ Function.fixedPoints
      (drOperator (TauCeti.subdifferential (innerₗ H) g)
        (TauCeti.subdifferential (innerₗ H) f) γ 1))
    (i : ℕ) :
    drsSilverW f g γ k wStar i = wStar := by
  have hzero := prox_sub_eq_zero_of_mem_fixedPoints hf hg hγ one_ne_zero hwStar
  induction i with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | r
    · rfl
    · rw [drsSilverW_succ f g γ k wStar (Nat.succ_pos r)]
      dsimp only [drsSilverY, drsSilverX]
      rw [ih, hzero, smul_zero, add_zero]

/-- Conjectured exact objective-gap convergence rate
`1 / (4 * γ * silverRatio ^ k) * ‖w₁ - wStar‖ ^ 2` at horizon `N = 2 ^ k` (`1 ≤ k`) for
composite Douglas–Rachford splitting driven by the Silver Stepsize relaxation schedule
`λ = (π_k, 1)` under `Assumption2` and `γ ∈ (0, (2√2 - 1) / L)`. -/
def ConjectureSilverDRS : Prop :=
  ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ : ℝ) (k : ℕ)
    (w₁ wStar : EuclideanSpace ℝ (Fin n)),
    1 ≤ k →
    Assumption2 f g L γ 1 →
    γ ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / L) →
    wStar ∈ Function.fixedPoints
      (drOperator
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ 1) →
    let N := 2 ^ k
    let xStar := proximalOp f γ.toNNReal wStar
    let yN := drsSilverY f g γ k w₁ N
    (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
      (1 / (4 * γ * silverRatio ^ k)) * ‖w₁ - wStar‖ ^ 2

/-- Definitional equation for `ConjectureSilverDRS`. -/
theorem conjectureSilverDRS_def :
    ConjectureSilverDRS =
      (∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ : ℝ) (k : ℕ)
        (w₁ wStar : EuclideanSpace ℝ (Fin n)),
        1 ≤ k →
        Assumption2 f g L γ 1 →
        γ ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / L) →
        wStar ∈ Function.fixedPoints
          (drOperator
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ 1) →
        let N := 2 ^ k
        let xStar := proximalOp f γ.toNNReal wStar
        let yN := drsSilverY f g γ k w₁ N
        (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
          (1 / (4 * γ * silverRatio ^ k)) * ‖w₁ - wStar‖ ^ 2) := by rfl

/-- Unfolding equivalence for `ConjectureSilverDRS`. -/
@[simp, grind =] theorem conjectureSilverDRS_iff :
    ConjectureSilverDRS ↔
      ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ : ℝ) (k : ℕ)
        (w₁ wStar : EuclideanSpace ℝ (Fin n)),
        1 ≤ k →
        Assumption2 f g L γ 1 →
        γ ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / L) →
        wStar ∈ Function.fixedPoints
          (drOperator
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ 1) →
        let N := 2 ^ k
        let xStar := proximalOp f γ.toNNReal wStar
        let yN := drsSilverY f g γ k w₁ N
        (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
          (1 / (4 * γ * silverRatio ^ k)) * ‖w₁ - wStar‖ ^ 2 := by exact Iff.rfl

end SilverDRSHilbert

/-! ### Accelerated DRS Algorithm and Rate Conjecture -/

section AcceleratedDRS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At every step `k` of accelerated composite DRS (`γ > 0`), `g (adrsY f g γ lam w₁ k)` is
finite. -/
theorem apply_adrsY_ne_bot_and_ne_top {f g : H → EReal} (hg : IsClosedProperConvex g)
    {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) (w₁ : H) (k : ℕ) :
    g (adrsY f g γ lam w₁ k) ≠ ⊥ ∧ g (adrsY f g γ lam w₁ k) ≠ ⊤ := by
  have hτ : (0 : ℝ≥0) < γ.toNNReal := Real.toNNReal_pos.mpr hγ
  rw [adrsY_def]
  exact ⟨hg.ne_bot _, apply_proximalOp_ne_top
    (isProperPotential_of_isClosedProperConvex hg) hg.convex_epigraph
    hg.lowerSemicontinuous hτ _⟩

/-- Every fixed point `wStar` of `drOperator (∂ g) (∂ f) γ lam` (`γ > 0`, `lam ≠ 0`) is stationary
under the accelerated DRS state pair `(adrsW, adrsU)` at all steps `k`. -/
theorem adrsPair_of_mem_fixedPoints {f g : H → EReal} (hf : IsClosedProperConvex f)
    (hg : IsClosedProperConvex g) {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam ≠ 0) {wStar : H}
    (hwStar : wStar ∈ Function.fixedPoints
      (drOperator (TauCeti.subdifferential (innerₗ H) g)
        (TauCeti.subdifferential (innerₗ H) f) γ lam))
    (k : ℕ) :
    adrsPair f g γ lam wStar k = (wStar, wStar) := by
  have hzero := prox_sub_eq_zero_of_mem_fixedPoints hf hg hγ hlam hwStar
  induction k with
  | zero => exact adrsPair_zero f g γ lam wStar
  | succ m ih =>
    rcases m with _ | r
    · exact adrsPair_one f g γ lam wStar
    · rw [adrsPair_succ_succ, ih]
      dsimp only
      rw [hzero, smul_zero, add_zero, sub_self, smul_zero, add_zero]

/-- Conjectured `O(1 / N ^ 2)` objective-gap convergence rate
`2 / (γ * ((N ^ 2 + 7 * N - 8) * lam + 8)) * ‖w₁ - wStar‖ ^ 2` for momentum-accelerated composite
Douglas–Rachford splitting under `Assumption2` with `γ ∈ (0, 1 / L]` and `lam ∈ (0, 1]`. -/
def Conjecture4 : Prop :=
  ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ lam : ℝ) (N : ℕ)
    (w₁ wStar : EuclideanSpace ℝ (Fin n)),
    1 ≤ N →
    Assumption2 f g L γ lam →
    γ ∈ Set.Ioc 0 (1 / L) →
    lam ∈ Set.Ioc 0 1 →
    wStar ∈ Function.fixedPoints
      (drOperator
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ lam) →
    let xStar := proximalOp f γ.toNNReal wStar
    let yN := adrsY f g γ lam w₁ N
    (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
      (2 / (γ * (((N : ℝ) ^ 2 + 7 * (N : ℝ) - 8) * lam + 8))) * ‖w₁ - wStar‖ ^ 2

/-- Definitional equation for `Conjecture4`. -/
theorem conjecture4_def :
    Conjecture4 =
      (∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ lam : ℝ) (N : ℕ)
        (w₁ wStar : EuclideanSpace ℝ (Fin n)),
        1 ≤ N →
        Assumption2 f g L γ lam →
        γ ∈ Set.Ioc 0 (1 / L) →
        lam ∈ Set.Ioc 0 1 →
        wStar ∈ Function.fixedPoints
          (drOperator
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ lam) →
        let xStar := proximalOp f γ.toNNReal wStar
        let yN := adrsY f g γ lam w₁ N
        (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
          (2 / (γ * (((N : ℝ) ^ 2 + 7 * (N : ℝ) - 8) * lam + 8))) * ‖w₁ - wStar‖ ^ 2) := by rfl

/-- Unfolding equivalence for `Conjecture4`. -/
@[simp, grind =] theorem conjecture4_iff :
    Conjecture4 ↔
      ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → EReal) (L γ lam : ℝ) (N : ℕ)
        (w₁ wStar : EuclideanSpace ℝ (Fin n)),
        1 ≤ N →
        Assumption2 f g L γ lam →
        γ ∈ Set.Ioc 0 (1 / L) →
        lam ∈ Set.Ioc 0 1 →
        wStar ∈ Function.fixedPoints
          (drOperator
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g)
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) γ lam) →
        let xStar := proximalOp f γ.toNNReal wStar
        let yN := adrsY f g γ lam w₁ N
        (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ≤
          (2 / (γ * (((N : ℝ) ^ 2 + 7 * (N : ℝ) - 8) * lam + 8))) * ‖w₁ - wStar‖ ^ 2 := by
  exact Iff.rfl

end AcceleratedDRS

/-! ### Non-Degenerate Quadratic Sanity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section QuadraticWitnesses

private noncomputable def halfNormSqE2 (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)

private lemma isLSmoothConvex_halfNormSqE2 : IsLSmoothConvex 1 halfNormSqE2 := by
  let fℝ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hf_conv : ConvexOn ℝ Set.univ fℝ :=
    (TauCeti.strongConvexOn_half_mul_norm_sq (1 : ℝ)).convexOn fun _ ↦ by positivity
  have hf_smooth : TauCeti.HasLipschitzGrad 1 fℝ id := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) = fℝ := by
      ext x; dsimp [fℝ]; ring
    exact heq ▸ TauCeti.hasLipschitzGrad_half_norm_sq
  exact isLSmoothConvex_coe_of_hasLipschitzGrad zero_lt_one hf_conv hf_smooth

private lemma self_mem_subdiff_halfNormSqE2 (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2 p := by
  change p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) p
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply]
  have hsq : 0 ≤ ‖z - p‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have hid : ⟪z - p, p⟫_ℝ = ⟪z, p⟫_ℝ - ‖p‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

private lemma proximalOp_halfNormSqE2_half (w : EuclideanSpace ℝ (Fin 2)) :
    proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal w = (2 / 3 : ℝ) • w := by
  have hc := isLSmoothConvex_halfNormSqE2.isClosedProperConvex
  have hτ : (0 : ℝ≥0) < (1 / 2 : ℝ).toNNReal := Real.toNNReal_pos.mpr (by norm_num)
  symm
  rw [eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_of_isClosedProperConvex hc) hc.convex_epigraph
    hc.lowerSemicontinuous hτ]
  have hcoe : (((1 / 2 : ℝ).toNNReal : ℝ))⁻¹ = (2 : ℝ) := by
    rw [Real.coe_toNNReal (1 / 2 : ℝ) (by norm_num)]; norm_num
  have hvec : ((2 : ℝ) • (w - (2 / 3 : ℝ) • w)) = (2 / 3 : ℝ) • w := by module
  rw [hcoe, hvec]
  exact self_mem_subdiff_halfNormSqE2 ((2 / 3 : ℝ) • w)

private lemma drOperator_halfNormSqE2_half_one (w : EuclideanSpace ℝ (Fin 2)) :
    drOperator
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
        (1 / 2) 1 w = (5 / 9 : ℝ) • w := by
  have hc := isLSmoothConvex_halfNormSqE2.isClosedProperConvex
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hres : ∀ z : EuclideanSpace ℝ (Fin 2),
      resolvent (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
        (1 / 2) z = (2 / 3 : ℝ) • z := fun z ↦ by
    have hp := resolvent_subdifferential_eq_proximalOp_of_pos
      (isProperPotential_of_isClosedProperConvex hc) hc.convex_epigraph
      hc.lowerSemicontinuous hγ z
    rw [← toNNReal_coe_eq_of_pos hγ, proximalOp_halfNormSqE2_half] at hp
    exact hp
  rw [drOperator_eq_add_smul_sub, hres w, hres ((2 : ℝ) • ((2 / 3 : ℝ) • w) - w)]
  module

private lemma assumption2_halfNormSqE2_setup :
    let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Assumption2 halfNormSqE2 halfNormSqE2 1 (1 / 2) 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints
        (drOperator
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
          (1 / 2) 1) ∧
      w₁ ∉ Function.fixedPoints
        (drOperator
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
          (1 / 2) 1) ∧
      ‖w₁‖ ^ 2 = 1 := by
  intro w₁
  have hL := isLSmoothConvex_halfNormSqE2
  have hfix0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints
      (drOperator
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
        (1 / 2) 1) := by
    rw [Function.mem_fixedPoints_iff, drOperator_halfNormSqE2_half_one, smul_zero]
  have hw₁_not : w₁ ∉ Function.fixedPoints
      (drOperator
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) halfNormSqE2)
        (1 / 2) 1) := by
    rw [Function.mem_fixedPoints_iff, drOperator_halfNormSqE2_half_one]
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hw10 : w₁ 0 = 1 := rfl
    simp only [PiLp.smul_apply, smul_eq_mul, hw10] at hc
    linarith
  have hnorm : ‖w₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, w₁]
  exact ⟨⟨hL, hL.2.1, ⟨0, hfix0⟩⟩, hfix0, hw₁_not, hnorm⟩

private lemma gamma_half_mem_silver_interval :
    (1 / 2 : ℝ) ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / 1) := by
  refine ⟨by norm_num, ?_⟩
  rw [div_one]
  have h1 : (5 / 4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma toReal_halfNormSqE2 (z : EuclideanSpace ℝ (Fin 2)) :
    (halfNormSqE2 z).toReal = (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
  EReal.toReal_coe _

private lemma compositeY_halfNormSqE2 (w : EuclideanSpace ℝ (Fin 2)) :
    proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal
        ((2 : ℝ) • proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal w - w) =
      (2 / 9 : ℝ) • w := by
  have h1 := proximalOp_halfNormSqE2_half w
  have harg : (2 : ℝ) • ((2 / 3 : ℝ) • w) - w = (1 / 3 : ℝ) • w := by module
  rw [h1, harg, proximalOp_halfNormSqE2_half]
  module

private lemma drsStep_halfNormSqE2 (w : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    w + c • (proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal
        ((2 : ℝ) • proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal w - w) -
      proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal w) =
      (1 - (4 / 9 : ℝ) * c) • w := by
  rw [compositeY_halfNormSqE2, proximalOp_halfNormSqE2_half]
  module

/-- Concrete non-degenerate quadratic witness for `Conjecture2` on `EuclideanSpace ℝ (Fin 2)`:
for `f(x) = g(x) = (1/2)‖x‖^2`, `L = 1`, `γ = 1/2`, `lam = 1`, `w₁ = !₂[1, 0] ∉ Fix T`, and
`wStar = 0 ∈ Fix T`, all hypotheses of `Conjecture2` hold and for every `N ≥ 1` the composite
objective gap at `y^N` is strictly positive and strictly below the conjectured bound. -/
theorem conjecture2_quadratic_witness :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → EReal) (L γ lam : ℝ)
      (w₁ wStar : EuclideanSpace ℝ (Fin 2)),
      Assumption2 f g L γ lam ∧
      γ ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / L) ∧
      lam ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) ∧
      wStar ∈ Function.fixedPoints
        (drOperator
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) γ lam) ∧
      w₁ ∉ Function.fixedPoints
        (drOperator
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) γ lam) ∧
      ∀ N : ℕ, 1 ≤ N →
        let xStar := proximalOp f γ.toNNReal wStar
        let yN := drsCompositeY f g γ lam w₁ N
        0 < (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ∧
        (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal <
          (1 / (4 * γ * (((N : ℝ) - 1) * lam + 1))) * ‖w₁ - wStar‖ ^ 2 := by
  obtain ⟨hA, hfix0, hw₁_not, hnorm⟩ := assumption2_halfNormSqE2_setup
  let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hlam : (1 : ℝ) ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) := by
    refine ⟨zero_lt_one, ?_⟩
    have h2 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hw_iter : ∀ N : ℕ, 1 ≤ N →
      drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ N =
        ((5 / 9 : ℝ) ^ (N - 1)) • w₁ := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [drsCompositeW_succ _ _ _ _ _ hm]
      have hsucc : drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ m +
            (1 : ℝ) •
              (drsCompositeY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ m -
                drsCompositeX halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ m) =
          (1 - (4 / 9 : ℝ) * 1) •
            drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ m := by
        rw [drsCompositeY_def, drsCompositeX_def]
        exact drsStep_halfNormSqE2 (drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ m) 1
      rw [hsucc, ih, smul_smul, Nat.add_sub_cancel]
      have hpow : (1 - (4 / 9 : ℝ) * 1) * (5 / 9 : ℝ) ^ (m - 1) = (5 / 9 : ℝ) ^ m := by
        calc (1 - (4 / 9 : ℝ) * 1) * (5 / 9 : ℝ) ^ (m - 1)
            = (5 / 9 : ℝ) * (5 / 9 : ℝ) ^ (m - 1) := by ring
          _ = (5 / 9 : ℝ) ^ ((m - 1) + 1) := (pow_succ' _ _).symm
          _ = (5 / 9 : ℝ) ^ m := by congr 1; omega
      rw [hpow]
  refine ⟨halfNormSqE2, halfNormSqE2, 1, 1 / 2, 1, w₁, 0, hA,
    gamma_half_mem_silver_interval, hlam, hfix0, hw₁_not, fun N hN ↦ ?_⟩
  dsimp only
  have hyN : drsCompositeY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ N =
      ((2 / 9 : ℝ) * (5 / 9 : ℝ) ^ (N - 1)) • w₁ := by
    have hy0 : drsCompositeY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ N =
        (2 / 9 : ℝ) • drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ N := by
      rw [drsCompositeY_def, drsCompositeX_def]
      exact compositeY_halfNormSqE2 _
    rw [hy0, hw_iter N hN, smul_smul]
  have hxStar : proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal 0 = 0 := by
    rw [proximalOp_halfNormSqE2_half, smul_zero]
  have hgap : (halfNormSqE2 (drsCompositeY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ N)).toReal +
        (halfNormSqE2 (drsCompositeY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ N)).toReal -
        (halfNormSqE2 (proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal 0)).toReal -
        (halfNormSqE2 (proximalOp halfNormSqE2 (1 / 2 : ℝ).toNNReal 0)).toReal =
      (4 / 81 : ℝ) * (25 / 81 : ℝ) ^ (N - 1) := by
    rw [hyN, hxStar, toReal_halfNormSqE2, toReal_halfNormSqE2, norm_zero, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, hnorm, mul_pow]
    have hpow2 : ((5 / 9 : ℝ) ^ (N - 1)) ^ 2 = (25 / 81 : ℝ) ^ (N - 1) := by
      rw [← pow_mul, mul_comm (N - 1) 2, pow_mul]
      norm_num
    rw [hpow2]
    ring
  rw [hgap, sub_zero, hnorm, mul_one]
  refine ⟨by positivity, ?_⟩
  have hpow_ge : (N : ℝ) ≤ (81 / 25 : ℝ) ^ (N - 1) := by
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    have hbern := one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 81 / 25) (N - 1)
    rw [hcast] at hbern
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrhs_eq : 1 / (4 * (1 / 2 : ℝ) * (((N : ℝ) - 1) * 1 + 1)) = 1 / (2 * (N : ℝ)) := by
    congr 1; ring
  rw [hrhs_eq, lt_div_iff₀ (by positivity)]
  have hprod : (25 / 81 : ℝ) ^ (N - 1) * (81 / 25 : ℝ) ^ (N - 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hle1 : (25 / 81 : ℝ) ^ (N - 1) * (N : ℝ) ≤ 1 := by
    calc (25 / 81 : ℝ) ^ (N - 1) * (N : ℝ)
        ≤ (25 / 81 : ℝ) ^ (N - 1) * (81 / 25 : ℝ) ^ (N - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = 1 := hprod
  linarith

/-- Concrete non-degenerate quadratic witness for `ConjectureSilverDRS` on
`EuclideanSpace ℝ (Fin 2)` at `k = 2` (`N = 4`, exercising the full recursive schedule
`silverStep 2 = [√2, 2, √2]`): all hypotheses of `ConjectureSilverDRS` hold with `w₁ ∉ Fix T`, and
the composite objective gap at `y^4` is strictly positive and strictly below
`1 / (4 * γ * silverRatio ^ 2) * ‖w₁ - wStar‖ ^ 2`. -/
theorem conjectureSilverDRS_quadratic_witness :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → EReal) (L γ : ℝ) (k : ℕ)
      (w₁ wStar : EuclideanSpace ℝ (Fin 2)),
      1 ≤ k ∧ 2 ≤ k ∧
      Assumption2 f g L γ 1 ∧
      γ ∈ Set.Ioo 0 ((2 * Real.sqrt 2 - 1) / L) ∧
      wStar ∈ Function.fixedPoints
        (drOperator
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) γ 1) ∧
      w₁ ∉ Function.fixedPoints
        (drOperator
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) γ 1) ∧
      let N := 2 ^ k
      let xStar := proximalOp f γ.toNNReal wStar
      let yN := drsSilverY f g γ k w₁ N
      0 < (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ∧
      (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal <
        (1 / (4 * γ * silverRatio ^ k)) * ‖w₁ - wStar‖ ^ 2 := by
  obtain ⟨hA, hfix0, hw₁_not, hnorm⟩ := assumption2_halfNormSqE2_setup
  let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hstep : ∀ (i : ℕ) (c : ℝ), 1 ≤ i → i < 4 →
      drsSilverW halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ i = c • w₁ →
      drsSilverW halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ (i + 1) =
        ((1 - (4 / 9 : ℝ) * silverStep 2 (i - 1)) * c) • w₁ := by
    intro i c hi hlt hc
    have h4 : i < 2 ^ 2 := by norm_num; exact hlt
    rw [drsSilverW_succ _ _ _ _ _ hi, ite_eq_left_iff.mpr fun hnot ↦ absurd h4 hnot]
    have hs : drsSilverW halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ i +
        silverStep 2 (i - 1) •
          (drsSilverY halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ i -
            drsSilverX halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ i) =
        (1 - (4 / 9 : ℝ) * silverStep 2 (i - 1)) •
          drsSilverW halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ i :=
      drsStep_halfNormSqE2 _ _
    rw [hs, hc, smul_smul]
  have hs0 : silverStep 2 0 = Real.sqrt 2 := by
    rw [silverStep_succ_lt le_rfl (by norm_num), silverStep_one_zero]
  have hs1 : silverStep 2 1 = 2 := by
    have hm := silverStep_succ_mid (k := 1) le_rfl
    norm_num at hm
    exact hm
  have hs2 : silverStep 2 2 = Real.sqrt 2 := by
    have hm := silverStep_succ_shift (k := 1) (i := 0) le_rfl (by norm_num)
    simpa using hm
  have hw2 := hstep 1 1 le_rfl (by norm_num) (by simp)
  rw [Nat.sub_self, hs0, mul_one] at hw2
  have hw3 := hstep 2 (1 - (4 / 9 : ℝ) * Real.sqrt 2) (by norm_num) (by norm_num) hw2
  rw [show 2 - 1 = 1 by rfl, hs1] at hw3
  have hw4 := hstep 3 ((1 - (4 / 9 : ℝ) * 2) * (1 - (4 / 9 : ℝ) * Real.sqrt 2))
    (by norm_num) (by norm_num) hw3
  rw [show 3 - 1 = 2 by rfl, hs2] at hw4
  set α : ℝ := (1 - (4 / 9 : ℝ) * Real.sqrt 2) * ((1 / 9 : ℝ) * (1 - (4 / 9 : ℝ) * Real.sqrt 2))
  have hw4' : drsSilverW halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ 4 = α • w₁ := by
    rw [hw4]; dsimp only [α]; module
  have hy4 : drsSilverY halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ 4 = ((2 / 9 : ℝ) * α) • w₁ := by
    have hy0 : drsSilverY halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ 4 =
        (2 / 9 : ℝ) • drsSilverW halfNormSqE2 halfNormSqE2 (1 / 2) 2 w₁ 4 :=
      compositeY_halfNormSqE2 _
    rw [hy0, hw4', smul_smul]
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfac_pos : 0 < 1 - (4 / 9 : ℝ) * Real.sqrt 2 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    linarith
  have hfac_lt1 : 1 - (4 / 9 : ℝ) * Real.sqrt 2 < 1 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt : α < 1 / 9 := by
    dsimp only [α]
    nlinarith
  refine ⟨halfNormSqE2, halfNormSqE2, 1, 1 / 2, 2, w₁, 0, by norm_num, le_rfl, hA,
    gamma_half_mem_silver_interval, hfix0, hw₁_not, ?_⟩
  dsimp only
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hy4, proximalOp_halfNormSqE2_half, smul_zero,
    toReal_halfNormSqE2, toReal_halfNormSqE2, norm_zero, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow, sub_zero, hnorm, mul_one]
  have hlhs_eq : (1 / 2 : ℝ) * ((2 / 9 : ℝ) * α) ^ 2 +
      (1 / 2 : ℝ) * ((2 / 9 : ℝ) * α) ^ 2 - (1 / 2 : ℝ) * 0 ^ 2 - (1 / 2 : ℝ) * 0 ^ 2 =
      (4 / 81 : ℝ) * α ^ 2 := by ring
  rw [hlhs_eq]
  refine ⟨mul_pos (by norm_num) (sq_pos_of_pos hα_pos), ?_⟩
  have hα2 : (4 / 81 : ℝ) * α ^ 2 < 4 / 6561 := by nlinarith
  have hrho2 : 4 * (1 / 2 : ℝ) * silverRatio ^ 2 < 12 := by
    rw [silverRatio_sq, silverRatio_def]
    linarith
  have hrhs_gt : (1 / 12 : ℝ) < 1 / (4 * (1 / 2 : ℝ) * silverRatio ^ 2) := by
    have hpos : 0 < 4 * (1 / 2 : ℝ) * silverRatio ^ 2 :=
      mul_pos (by norm_num) (pow_pos silverRatio_pos 2)
    exact one_div_lt_one_div_of_lt hpos hrho2
  linarith

/-- Concrete non-degenerate quadratic witness for `Conjecture4` on `EuclideanSpace ℝ (Fin 2)` at
`N = 2`: all hypotheses of `Conjecture4` hold with `w₁ ∉ Fix T`, the momentum extrapolation step is
strictly active (`adrsW ... 2 ≠ drsCompositeW ... 2`), and the composite objective gap at `y^2` is
strictly positive and strictly below the conjectured `O(1 / N ^ 2)` bound. -/
theorem conjecture4_quadratic_witness :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → EReal) (L γ lam : ℝ) (N : ℕ)
      (w₁ wStar : EuclideanSpace ℝ (Fin 2)),
      2 ≤ N ∧
      Assumption2 f g L γ lam ∧
      γ ∈ Set.Ioc 0 (1 / L) ∧
      lam ∈ Set.Ioc 0 1 ∧
      wStar ∈ Function.fixedPoints
        (drOperator
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) γ lam) ∧
      w₁ ∉ Function.fixedPoints
        (drOperator
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) γ lam) ∧
      adrsW f g γ lam w₁ N ≠ drsCompositeW f g γ lam w₁ N ∧
      let xStar := proximalOp f γ.toNNReal wStar
      let yN := adrsY f g γ lam w₁ N
      0 < (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal ∧
      (f yN).toReal + (g yN).toReal - (f xStar).toReal - (g xStar).toReal <
        (2 / (γ * (((N : ℝ) ^ 2 + 7 * (N : ℝ) - 8) * lam + 8))) * ‖w₁ - wStar‖ ^ 2 := by
  obtain ⟨hA, hfix0, hw₁_not, hnorm⟩ := assumption2_halfNormSqE2_setup
  let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hu2 : adrsU halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 2 = (5 / 9 : ℝ) • w₁ := by
    rw [adrsU_succ _ _ _ _ _ le_rfl]
    have hstep : adrsW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 1 +
          (1 : ℝ) •
            (adrsY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 1 -
              adrsX halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 1) =
        (1 - (4 / 9 : ℝ) * 1) • adrsW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 1 := by
      rw [adrsY_def, adrsX_def]
      exact drsStep_halfNormSqE2 _ _
    rw [hstep, adrsW_one]
    norm_num
  have hw2 : adrsW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 2 = (4 / 9 : ℝ) • w₁ := by
    rw [adrsW_succ _ _ _ _ _ le_rfl, hu2, adrsU_one]
    norm_num
    module
  have hdrs2 : drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 2 = (5 / 9 : ℝ) • w₁ := by
    rw [drsCompositeW_succ _ _ _ _ _ le_rfl]
    have hstep : drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 1 +
          (1 : ℝ) •
            (drsCompositeY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 1 -
              drsCompositeX halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 1) =
        (1 - (4 / 9 : ℝ) * 1) • drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 1 := by
      rw [drsCompositeY_def, drsCompositeX_def]
      exact drsStep_halfNormSqE2 _ _
    rw [hstep, drsCompositeW_one]
    norm_num
  have hmom_ne : adrsW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 2 ≠
      drsCompositeW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 2 := by
    rw [hw2, hdrs2]
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hw10 : w₁ 0 = 1 := rfl
    simp only [PiLp.smul_apply, smul_eq_mul, hw10] at hc
    linarith
  have hy2 : adrsY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 2 = (8 / 81 : ℝ) • w₁ := by
    have hy0 : adrsY halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 2 =
        (2 / 9 : ℝ) • adrsW halfNormSqE2 halfNormSqE2 (1 / 2) 1 w₁ 2 := by
      rw [adrsY_def, adrsX_def]
      exact compositeY_halfNormSqE2 _
    rw [hy0, hw2, smul_smul]
    norm_num
  refine ⟨halfNormSqE2, halfNormSqE2, 1, 1 / 2, 1, 2, w₁, 0, le_rfl, hA,
    ⟨by norm_num, by norm_num⟩, ⟨zero_lt_one, le_rfl⟩, hfix0, hw₁_not, hmom_ne, ?_⟩
  dsimp only
  rw [hy2, proximalOp_halfNormSqE2_half, smul_zero, toReal_halfNormSqE2, toReal_halfNormSqE2,
    norm_zero, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, sub_zero, hnorm]
  norm_num

end QuadraticWitnesses

end Papers.arxiv_2509_06676
