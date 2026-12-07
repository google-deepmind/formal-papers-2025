module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thor Catteau, Benjamin Glancy, Allen
   Holder, Angela Milkowski, Alexa Renner, Connor Tasik, Rebecca Testa, "Central Path Art",
   arXiv:2510.01933 (v1), https://arxiv.org/abs/2510.01933v1, DOI:
   https://doi.org/10.1080/17513472.2026.2713542. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Analytic Central Path: Well-Posedness, Concavity, and KKT Equivalence

Formalization of Section 2 of Catteau, Glancy, Holder, Milkowski, Renner,
Tasik, and Testa, *Central Path Art* (`arXiv:2510.01933v1`):

1. **Logarithmic barrier problem & standing assumptions (`(1)`)**:
   `jac`, `SmoothConvexSystem`, `barrierFeasibleSet`, `barrierObj`, `kktSystem`, and
   `centralPath`.
2. **Well-posedness & concavity (Theorem 1)**:
   `upperSemicontinuousOn_barrierObj`, `isCompact_barrierFeasibleSet`,
   `exists_isMaxOn_barrierObj`, and `concavity_barrierObj`.
3. **First-order KKT equivalence (`(2)`, `(3)`)**:
   `isMaxOn_barrierObj_iff_kkt`.

## Main declarations

- `Papers.arxiv_2510_01933.jac`, `Papers.arxiv_2510_01933.SmoothConvexSystem`
- `Papers.arxiv_2510_01933.barrierFeasibleSet`, `Papers.arxiv_2510_01933.barrierObj`
- `Papers.arxiv_2510_01933.kktSystem`, `Papers.arxiv_2510_01933.centralPath`
- `Papers.arxiv_2510_01933.exists_isMaxOn_barrierObj`,
  `Papers.arxiv_2510_01933.concavity_barrierObj`
- `Papers.arxiv_2510_01933.isMaxOn_barrierObj_iff_kkt`
-/

public section

namespace Papers.arxiv_2510_01933

open Filter Set
open scoped Matrix Topology BigOperators

/-! ### 1. Jacobian, Standing Assumptions, and Barrier Formulation -/

section Definitions

variable {m n : ℕ}

/-- The Jacobian matrix $\nabla G(x) \in \mathbb{R}^{m \times n}$ of a map
`G : (Fin n → ℝ) → (Fin m → ℝ)` at `x`, whose `(i, j)` entry is
$\partial g_i / \partial x_j (x)$. -/
@[expose]
noncomputable def jac (G : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ G y i) x (Pi.single j 1)

/-- Definitional unfolding of `jac`. -/
theorem jac_def (G : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    jac G x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ G y i) x (Pi.single j 1) := rfl

@[simp]
theorem jac_apply (G : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    jac G x i j = fderiv ℝ (fun y ↦ G y i) x (Pi.single j 1) := rfl

/-- Standing assumptions of Section 2 on $G : \mathbb{R}^n \to \mathbb{R}^m$: twice continuous
differentiability, full column rank of $\nabla G(x)$ everywhere, componentwise convexity,
compactness of $\{x \mid G(x) \le 0\}$, and nonemptiness of $\{x \mid G(x) < 0\}$. -/
@[ext]
structure SmoothConvexSystem (m n : ℕ) where
  /-- Constraint mapping $G(x) = (g_1(x), \dots, g_m(x))^T$. -/
  G : (Fin n → ℝ) → (Fin m → ℝ)
  /-- Twice continuous differentiability of $G$. -/
  contDiff_G : ContDiff ℝ 2 G
  /-- Full column rank of $\nabla G(x)$ at every $x \in \mathbb{R}^n$. -/
  fullColumnRank : ∀ x, Function.Injective (jac G x).mulVec
  /-- Componentwise convexity of each constraint $g_i$. -/
  convex_component : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ G x i)
  /-- Compactness of the feasible region $\{x \mid G(x) \le 0\}$. -/
  isCompact_feasible : IsCompact {x | ∀ i, G x i ≤ 0}
  /-- Nonemptiness of the strict interior $\{x \mid G(x) < 0\}$. -/
  nonempty_strictInterior : Set.Nonempty {x | ∀ i, G x i < 0}

/-- The inequality-constrained feasible region $\{x \in \mathbb{R}^n \mid G(x) \le 0\}$. -/
@[expose]
def SmoothConvexSystem.feasibleSet (S : SmoothConvexSystem m n) : Set (Fin n → ℝ) :=
  {x | ∀ i, S.G x i ≤ 0}

@[simp]
theorem SmoothConvexSystem.mem_feasibleSet_iff (S : SmoothConvexSystem m n) (x : Fin n → ℝ) :
    x ∈ S.feasibleSet ↔ ∀ i, S.G x i ≤ 0 := by rfl

/-- The strict interior $\{x \in \mathbb{R}^n \mid G(x) < 0\}$. -/
def SmoothConvexSystem.strictInterior (S : SmoothConvexSystem m n) : Set (Fin n → ℝ) :=
  {x | ∀ i, S.G x i < 0}

/-- The primal-slack feasible set $\{(x, s) \in \mathbb{R}^n \times \mathbb{R}^m \mid
G(x) + s = 0,\ s \ge 0\}$ of `(1)`. -/
@[expose]
def barrierFeasibleSet (G : (Fin n → ℝ) → (Fin m → ℝ)) :
    Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {p | G p.1 + p.2 = 0 ∧ ∀ i, 0 ≤ p.2 i}

/-- Definitional unfolding of `barrierFeasibleSet`. -/
theorem barrierFeasibleSet_def (G : (Fin n → ℝ) → (Fin m → ℝ)) :
    barrierFeasibleSet G = {p | G p.1 + p.2 = 0 ∧ ∀ i, 0 ≤ p.2 i} := rfl

@[simp]
theorem mem_barrierFeasibleSet_iff {G : (Fin n → ℝ) → (Fin m → ℝ)}
    {p : (Fin n → ℝ) × (Fin m → ℝ)} :
    p ∈ barrierFeasibleSet G ↔ G p.1 + p.2 = 0 ∧ ∀ i, 0 ≤ p.2 i := Iff.rfl

/-- Extended-real logarithmic barrier objective
$f_\mu(x, s) = c^T x + \mu \sum_{i=1}^m \ln(s_i)$ (`⊥` if some $s_i \le 0$) in `(1)`. -/
noncomputable def barrierObj (c : Fin n → ℝ) (μ : ℝ)
    (p : (Fin n → ℝ) × (Fin m → ℝ)) : EReal := by
  classical
  exact if ∀ i, 0 < p.2 i then ((c ⬝ᵥ p.1 + μ * ∑ i, Real.log (p.2 i) : ℝ) : EReal) else ⊥

/-- Evaluation of `barrierObj` when all slack components are strictly positive. -/
@[simp]
theorem barrierObj_of_pos {c : Fin n → ℝ} {μ : ℝ} {p : (Fin n → ℝ) × (Fin m → ℝ)}
    (hs : ∀ i, 0 < p.2 i) :
    barrierObj c μ p = ((c ⬝ᵥ p.1 + μ * ∑ i, Real.log (p.2 i) : ℝ) : EReal) := by
  unfold barrierObj
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Evaluation of `barrierObj` when some slack component is nonpositive. -/
theorem barrierObj_of_not_pos {c : Fin n → ℝ} {μ : ℝ} {p : (Fin n → ℝ) × (Fin m → ℝ)}
    (hs : ¬ ∀ i, 0 < p.2 i) :
    barrierObj c μ p = ⊥ := by
  unfold barrierObj
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hs

/-- First-order primal-dual KKT optimality system `(2)` / `(3)` for parameter $\mu > 0$. -/
@[expose]
def kktSystem (G : (Fin n → ℝ) → (Fin m → ℝ)) (c : Fin n → ℝ) (μ : ℝ)
    (x : Fin n → ℝ) (s y : Fin m → ℝ) : Prop :=
  (jac G x)ᵀ *ᵥ y = c ∧ G x + s = 0 ∧ (∀ i, s i * y i = μ) ∧
    (∀ i, 0 < s i) ∧ (∀ i, 0 < y i)

/-- Definitional unfolding of `kktSystem`. -/
theorem kktSystem_def (G : (Fin n → ℝ) → (Fin m → ℝ)) (c : Fin n → ℝ) (μ : ℝ)
    (x : Fin n → ℝ) (s y : Fin m → ℝ) :
    kktSystem G c μ x s y =
      ((jac G x)ᵀ *ᵥ y = c ∧ G x + s = 0 ∧ (∀ i, s i * y i = μ) ∧
        (∀ i, 0 < s i) ∧ (∀ i, 0 < y i)) := rfl

/-- The analytic central path $\mathbf{P}(G(x), c) = \{ x(\mu) \mid \mu > 0 \}$ projected onto the
primal $x$-variables. -/
@[expose]
def centralPath (G : (Fin n → ℝ) → (Fin m → ℝ)) (c : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ μ > 0, ∃ s y, kktSystem G c μ x s y}

/-- Definitional unfolding of `centralPath`. -/
theorem centralPath_def (G : (Fin n → ℝ) → (Fin m → ℝ)) (c : Fin n → ℝ) :
    centralPath G c = {x | ∃ μ > 0, ∃ s y, kktSystem G c μ x s y} := rfl

@[simp]
theorem mem_centralPath_iff {G : (Fin n → ℝ) → (Fin m → ℝ)} {c : Fin n → ℝ} {x : Fin n → ℝ} :
    x ∈ centralPath G c ↔ ∃ μ > 0, ∃ s y, kktSystem G c μ x s y := Iff.rfl

end Definitions

/-! ### 2. Jacobian Calculus Helpers -/

section JacHelpers

variable {m n : ℕ}

private lemma fderiv_component_apply {G : (Fin n → ℝ) → (Fin m → ℝ)} {x v : Fin n → ℝ}
    (hG : DifferentiableAt ℝ G x) (i : Fin m) :
    fderiv ℝ (fun y ↦ G y i) x v = ((jac G x) *ᵥ v) i := by
  have hi : DifferentiableAt ℝ (fun y ↦ G y i) x := (differentiableAt_pi.mp hG) i
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, jac_apply, mul_comm]

/-- For an affine map $G(x) = A x - b$, the Jacobian $\nabla G(x)$ equals $A$. -/
@[simp]
theorem jac_affine_sub (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    jac (fun y ↦ A *ᵥ y - b) x = A := by
  ext i j
  rw [jac_apply]
  have hlin : (fun y : Fin n → ℝ ↦ (A *ᵥ y - b) i) =
      (fun y : Fin n → ℝ ↦ (A *ᵥ y) i - b i) := rfl
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp A.mulVecLin
  have hf : HasFDerivAt (fun y : Fin n → ℝ ↦ (A *ᵥ y) i - b i) L.toContinuousLinearMap x := by
    simpa [L] using L.toContinuousLinearMap.hasFDerivAt.sub_const (b i)
  rw [hlin, hf.fderiv]
  simp [L, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Convexity of a $C^1$ function $g : \mathbb{R}^n \to \mathbb{R}$ gives the first-order
supporting hyperplane inequality $g(x) - g(x_0) \ge \nabla g(x_0) \cdot (x - x_0)$. -/
private lemma convexOn_sub_ge_fderiv {g : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    (hdiff : Differentiable ℝ g) (x₀ x : Fin n → ℝ) :
    fderiv ℝ g x₀ (x - x₀) ≤ g x - g x₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • (x - x₀))) (fderiv ℝ g x₀ (x - x₀)) 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x - x₀)) (x - x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - x₀)).const_add x₀
    have hdx0 : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • (x - x₀)) := by
      simpa using (hdiff x₀).hasFDerivAt
    exact hdx0.comp_hasDerivAt 0 hc
  have hlim : Tendsto (fun t : ℝ ↦ (g (x₀ + t • (x - x₀)) - g x₀) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ g x₀ (x - x₀))) := by
    have hs := h1.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope] at hs
    have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 :=
      Set.sdiff_singleton_eq_self (lt_irrefl 0)
    rw [hset] at hs
    exact hs.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ by
      simp [slope_def_field])
  refine le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2.le
  have hcomb : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by
    ext j; simp; ring
  have hcv := hconv.2 (Set.mem_univ x₀) (Set.mem_univ x) (sub_nonneg.mpr ht1) ht0.le (by ring)
  simp only [smul_eq_mul] at hcv
  rw [hcomb, div_le_iff₀ ht0]
  have hcv' : g ((1 - t) • x₀ + t • x) - g x₀ ≤ (g x - g x₀) * t := by
    have : (1 - t) * g x₀ + t * g x - g x₀ = (g x - g x₀) * t := by ring
    linarith
  exact hcv'

private lemma continuousAt_sum_fin {ι : Type*} [Fintype ι] {α : Type*} [TopologicalSpace α]
    (f : ι → α → ℝ) (a : α) (hf : ∀ i, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i, f i x) a := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = (fun x ↦ f i x + ∑ j ∈ s, f j x) := by
      ext x; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i).add ih

end JacHelpers

/-! ### 3. Well-Posedness, Concavity, and KKT Equivalence (Theorem 1) -/

section WellPosedness

variable {m n : ℕ}

/-- The primal-slack feasible set `barrierFeasibleSet S.G` is compact for any
`S : SmoothConvexSystem m n`. -/
theorem isCompact_barrierFeasibleSet (S : SmoothConvexSystem m n) :
    IsCompact (barrierFeasibleSet S.G) := by
  have heq : barrierFeasibleSet S.G = (fun x ↦ (x, -S.G x)) '' S.feasibleSet := by
    ext ⟨x, s⟩
    simp only [mem_barrierFeasibleSet_iff, Set.mem_image, SmoothConvexSystem.feasibleSet,
      Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hGs, hs⟩
      have hs' : s = -S.G x := eq_neg_of_add_eq_zero_right hGs
      refine ⟨x, fun i ↦ ?_, rfl, hs'.symm⟩
      have := hs i
      rw [hs', Pi.neg_apply, Left.nonneg_neg_iff] at this
      exact this
    · rintro ⟨y, hy, rfl, rfl⟩
      refine ⟨add_neg_cancel _, fun i ↦ ?_⟩
      simpa using hy i
  rw [heq]
  exact S.isCompact_feasible.image (continuous_id.prodMk S.contDiff_G.continuous.neg)

/-- The primal-slack feasible set `barrierFeasibleSet S.G` is nonempty and contains a strictly
positive slack point. -/
theorem nonempty_barrierFeasibleSet (S : SmoothConvexSystem m n) :
    (barrierFeasibleSet S.G).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := S.nonempty_strictInterior
  refine ⟨(x₀, -S.G x₀), add_neg_cancel _, fun i ↦ ?_⟩
  have := hx₀ i
  simp only [Pi.neg_apply, Left.nonneg_neg_iff]
  exact this.le

/-- Upper semicontinuity of `barrierObj c μ` on `barrierFeasibleSet G` for `μ > 0`. -/
theorem upperSemicontinuousOn_barrierObj (G : (Fin n → ℝ) → (Fin m → ℝ))
    (c : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    UpperSemicontinuousOn (barrierObj c μ) (barrierFeasibleSet G) := by
  intro p hp y hy
  by_cases hpos : ∀ i, 0 < p.2 i
  · rw [barrierObj_of_pos hpos] at hy
    have hopen : IsOpen {q : (Fin n → ℝ) × (Fin m → ℝ) | ∀ i, 0 < q.2 i} := by
      have heq : {q : (Fin n → ℝ) × (Fin m → ℝ) | ∀ i, 0 < q.2 i} =
          ⋂ i : Fin m, {q : (Fin n → ℝ) × (Fin m → ℝ) | 0 < q.2 i} := by
        ext q; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const
          ((continuous_apply (A := fun _ : Fin m ↦ ℝ) i).comp continuous_snd)
    have hnhds : {q : (Fin n → ℝ) × (Fin m → ℝ) | ∀ i, 0 < q.2 i} ∈ 𝓝[barrierFeasibleSet G] p :=
      nhdsWithin_le_nhds (hopen.mem_nhds hpos)
    have hcont : ContinuousAt
        (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ ((c ⬝ᵥ q.1 + μ * ∑ i, Real.log (q.2 i) : ℝ) : EReal))
        p := by
      have hcoe : Continuous (fun r : ℝ ↦ (r : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
      refine hcoe.continuousAt.comp (ContinuousAt.add ?_ (continuousAt_const.mul ?_))
      · exact continuousAt_sum_fin (fun j (q : (Fin n → ℝ) × (Fin m → ℝ)) ↦ c j * q.1 j) p
          fun j ↦ continuousAt_const.mul
            ((continuous_apply (A := fun _ : Fin n ↦ ℝ) j).comp continuous_fst).continuousAt
      · exact continuousAt_sum_fin (fun i (q : (Fin n → ℝ) × (Fin m → ℝ)) ↦ Real.log (q.2 i)) p
          fun i ↦
            (((continuous_apply (A := fun _ : Fin m ↦ ℝ) i).comp continuous_snd).continuousAt
              (x := p)).log (hpos i).ne'
    have hev : ∀ᶠ q in 𝓝[barrierFeasibleSet G] p,
        ((c ⬝ᵥ q.1 + μ * ∑ i, Real.log (q.2 i) : ℝ) : EReal) < y :=
      (hcont.continuousWithinAt.tendsto.eventually (gt_mem_nhds hy))
    filter_upwards [hnhds, hev] with q hq1 hq2
    rwa [barrierObj_of_pos hq1]
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have hi₀_eq : p.2 i₀ = 0 := le_antisymm hi₀ (hp.2 i₀)
    cases y using EReal.rec with
    | bot =>
      exfalso
      rw [barrierObj_of_not_pos (by push Not; exact ⟨i₀, hi₀⟩)] at hy
      exact lt_irrefl ⊥ hy
    | top =>
      refine Filter.Eventually.of_forall fun q ↦ ?_
      dsimp only
      by_cases hq : ∀ i, 0 < q.2 i
      · rw [barrierObj_of_pos hq]; exact EReal.coe_lt_top _
      · rw [barrierObj_of_not_pos hq]; exact bot_lt_top
    | coe r =>
      have hB_ex : ∃ B : ℝ, ∀ᶠ q in 𝓝[barrierFeasibleSet G] p,
          (∀ i, 0 < q.2 i) →
          c ⬝ᵥ q.1 + μ * ∑ i ∈ Finset.univ.erase i₀, Real.log (q.2 i) ≤ B := by
        let B : ℝ := (|c ⬝ᵥ p.1| + 1) +
          μ * ∑ i ∈ Finset.univ.erase i₀, max 0 (Real.log (p.2 i + 1))
        refine ⟨B, ?_⟩
        have hc_nhds : ∀ᶠ q : (Fin n → ℝ) × (Fin m → ℝ) in 𝓝 p,
            c ⬝ᵥ q.1 ≤ |c ⬝ᵥ p.1| + 1 := by
          have hcont_c : ContinuousAt (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ c ⬝ᵥ q.1) p :=
            continuousAt_sum_fin (fun j (q : (Fin n → ℝ) × (Fin m → ℝ)) ↦ c j * q.1 j) p
              fun j ↦ continuousAt_const.mul
                ((continuous_apply (A := fun _ : Fin n ↦ ℝ) j).comp continuous_fst).continuousAt
          have hlt_b : c ⬝ᵥ p.1 < |c ⬝ᵥ p.1| + 1 := by linarith [le_abs_self (c ⬝ᵥ p.1)]
          exact (hcont_c.tendsto.eventually (gt_mem_nhds hlt_b)).mono fun _ hq ↦ hq.le
        have hs_nhds : ∀ i, ∀ᶠ q : (Fin n → ℝ) × (Fin m → ℝ) in 𝓝 p, q.2 i < p.2 i + 1 := fun i ↦
          ((continuous_apply (A := fun _ : Fin m ↦ ℝ) i).comp
            continuous_snd).continuousAt.tendsto.eventually
            (gt_mem_nhds (lt_add_one (p.2 i)))
        have hall_s : ∀ᶠ q : (Fin n → ℝ) × (Fin m → ℝ) in 𝓝 p, ∀ i, q.2 i < p.2 i + 1 :=
          eventually_all.mpr hs_nhds
        filter_upwards [nhdsWithin_le_nhds (hc_nhds.and hall_s)] with q ⟨hqc, hqs⟩ hqpos
        have hsum_le : ∑ i ∈ Finset.univ.erase i₀, Real.log (q.2 i) ≤
            ∑ i ∈ Finset.univ.erase i₀, max 0 (Real.log (p.2 i + 1)) :=
          Finset.sum_le_sum fun i _ ↦
            (Real.log_le_log (hqpos i) (hqs i).le).trans (le_max_right _ _)
        have hmul_le := mul_le_mul_of_nonneg_left hsum_le hμ.le
        dsimp [B]
        linarith
      obtain ⟨B, hB⟩ := hB_ex
      let δ : ℝ := Real.exp ((r - B - 1) / μ)
      have hδ : 0 < δ := Real.exp_pos _
      have hs0_nhds : ∀ᶠ q : (Fin n → ℝ) × (Fin m → ℝ) in 𝓝 p, q.2 i₀ < δ := by
        have hcont_i₀ : ContinuousAt (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ q.2 i₀) p :=
          ((continuous_apply (A := fun _ : Fin m ↦ ℝ) i₀).comp continuous_snd).continuousAt
        have hlt_d : p.2 i₀ < δ := by rw [hi₀_eq]; exact hδ
        exact hcont_i₀.tendsto.eventually (gt_mem_nhds hlt_d)
      filter_upwards [hB, nhdsWithin_le_nhds hs0_nhds] with q hqB hqδ
      by_cases hqpos : ∀ i, 0 < q.2 i
      · have hqB' := hqB hqpos
        rw [barrierObj_of_pos hqpos, EReal.coe_lt_coe_iff]
        have hsplit : ∑ i : Fin m, Real.log (q.2 i) =
            Real.log (q.2 i₀) + ∑ i ∈ Finset.univ.erase i₀, Real.log (q.2 i) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have hlog_lt : Real.log (q.2 i₀) < (r - B - 1) / μ := by
          rw [Real.log_lt_iff_lt_exp (hqpos i₀)]
          exact hqδ
        have hmul_lt : μ * Real.log (q.2 i₀) < r - B - 1 := by
          have := mul_lt_mul_of_pos_left hlog_lt hμ
          rwa [mul_div_cancel₀ _ hμ.ne'] at this
        rw [hsplit, mul_add]
        linarith
      · rw [barrierObj_of_not_pos hqpos]
        exact EReal.bot_lt_coe r

/-- **Theorem 1** (Section 2, lines 207–210): Under the standing assumptions of Section 2,
for every $\mu > 0$, the logarithmic barrier problem `(1)` attains its maximum on
`barrierFeasibleSet S.G` at a strictly feasible point $(x^*, s^*)$ with $s^* > 0$. -/
theorem exists_isMaxOn_barrierObj (S : SmoothConvexSystem m n) {c : Fin n → ℝ}
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ x s, (x, s) ∈ barrierFeasibleSet S.G ∧ (∀ i, 0 < s i) ∧
      IsMaxOn (barrierObj c μ) (barrierFeasibleSet S.G) (x, s) := by
  obtain ⟨⟨x, s⟩, hmem, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (nonempty_barrierFeasibleSet S) (isCompact_barrierFeasibleSet S)
    (upperSemicontinuousOn_barrierObj S.G c hμ)
  obtain ⟨x₀, hx₀⟩ := S.nonempty_strictInterior
  have hmem₀ : (x₀, -S.G x₀) ∈ barrierFeasibleSet S.G := ⟨add_neg_cancel _, fun i ↦ by
    have := hx₀ i; simp only [Pi.neg_apply, Left.nonneg_neg_iff]; exact this.le⟩
  have hpos₀ : ∀ i, 0 < (-S.G x₀) i := fun i ↦ by
    have := hx₀ i; simp only [Pi.neg_apply, Left.neg_pos_iff]; exact this
  have hle : barrierObj c μ (x₀, -S.G x₀) ≤ barrierObj c μ (x, s) := hmax hmem₀
  have hs : ∀ i, 0 < s i := by
    by_contra hnot
    rw [barrierObj_of_pos (p := (x₀, -S.G x₀)) hpos₀,
      barrierObj_of_not_pos (p := (x, s)) hnot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe _) hle
  exact ⟨x, s, hmem, hs, hmax⟩

/-- Concavity of the logarithmic barrier objective `barrierObj c μ` on `barrierFeasibleSet G` for
`μ > 0` (Section 2, lines 247–257). -/
theorem concavity_barrierObj (c : Fin n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {p₁ p₂ : (Fin n → ℝ) × (Fin m → ℝ)}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ : ℝ) : EReal) * barrierObj c μ p₁ + ((θ : ℝ) : EReal) * barrierObj c μ p₂ ≤
      barrierObj c μ ((1 - θ) • p₁ + θ • p₂) := by
  by_cases h1 : ∀ i, 0 < p₁.2 i
  · by_cases h2 : ∀ i, 0 < p₂.2 i
    · by_cases hθ0' : θ = 0
      · subst hθ0'; simp
      · by_cases hθ1' : θ = 1
        · subst hθ1'; simp
        · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ0')
          have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ1 hθ1')
          have h12 : ∀ i, 0 < ((1 - θ) • p₁ + θ • p₂).2 i := fun i ↦ by
            simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_pos (mul_pos h1θ_pos (h1 i)) (mul_pos hθ_pos (h2 i))
          rw [barrierObj_of_pos (p := p₁) h1, barrierObj_of_pos (p := p₂) h2,
            barrierObj_of_pos (p := (1 - θ) • p₁ + θ • p₂) h12]
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
          have hdot : c ⬝ᵥ ((1 - θ) • p₁ + θ • p₂).1 =
              (1 - θ) * (c ⬝ᵥ p₁.1) + θ * (c ⬝ᵥ p₂.1) := by
            simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have hlog : ∑ i, Real.log (((1 - θ) • p₁ + θ • p₂).2 i) ≥
              (1 - θ) * ∑ i, Real.log (p₁.2 i) + θ * ∑ i, Real.log (p₂.2 i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            set m_i := ((1 - θ) • p₁ + θ • p₂).2 i
            have hm_pos : 0 < m_i := h12 i
            have h1_le := Real.log_le_sub_one_of_pos (div_pos (h1 i) hm_pos)
            have h2_le := Real.log_le_sub_one_of_pos (div_pos (h2 i) hm_pos)
            rw [Real.log_div (h1 i).ne' hm_pos.ne'] at h1_le
            rw [Real.log_div (h2 i).ne' hm_pos.ne'] at h2_le
            have hcomb_m : (1 - θ) * (p₁.2 i / m_i - 1) + θ * (p₂.2 i / m_i - 1) = 0 := by
              have h_ne : (1 - θ) * p₁.2 i + θ * p₂.2 i ≠ 0 := by
                change m_i ≠ 0; exact hm_pos.ne'
              change (1 - θ) * (p₁.2 i / ((1 - θ) * p₁.2 i + θ * p₂.2 i) - 1) +
                θ * (p₂.2 i / ((1 - θ) * p₁.2 i + θ * p₂.2 i) - 1) = 0
              field_simp [h_ne]
              ring
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hlog hμ.le
          linarith
    · rw [barrierObj_of_not_pos (p := p₂) h2]
      by_cases hθ0' : θ = 0
      · subst hθ0'; simp
      · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ0')
        have hbot : ((θ : ℝ) : EReal) * (⊥ : EReal) = ⊥ := EReal.coe_mul_bot_of_pos hθ_pos
        rw [hbot, EReal.add_bot]
        exact bot_le
  · rw [barrierObj_of_not_pos (p := p₁) h1]
    by_cases hθ1' : θ = 1
    · subst hθ1'; simp
    · have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ1 hθ1')
      have hbot : (((1 - θ : ℝ)) : EReal) * (⊥ : EReal) = ⊥ := EReal.coe_mul_bot_of_pos h1θ_pos
      rw [hbot, EReal.bot_add]
      exact bot_le

/-- First-order KKT equivalence (equations `(2)` and `(3)` in Section 2):
for any $C^1$ componentwise-convex map $G$ with nonempty strict interior and any $\mu > 0$,
$(x^*, s^*) \in \text{barrierFeasibleSet } G$ maximizes `barrierObj c μ` if and only if there
exists $y^* \in \mathbb{R}^m$ satisfying `kktSystem G c μ x* s* y*`. -/
theorem isMaxOn_barrierObj_iff_kkt {G : (Fin n → ℝ) → (Fin m → ℝ)}
    (hdiff : Differentiable ℝ G) (hconv : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ G x i))
    (hint : Set.Nonempty {x | ∀ i, G x i < 0}) {c : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x_star : Fin n → ℝ} {s_star : Fin m → ℝ} (hfeas : (x_star, s_star) ∈ barrierFeasibleSet G) :
    IsMaxOn (barrierObj c μ) (barrierFeasibleSet G) (x_star, s_star) ↔
      ∃ y_star, kktSystem G c μ x_star s_star y_star := by
  constructor
  · intro hmax
    obtain ⟨x₀, hx₀⟩ := hint
    have hmem₀ : (x₀, -G x₀) ∈ barrierFeasibleSet G := ⟨add_neg_cancel _, fun i ↦ by
      have := hx₀ i; simp only [Pi.neg_apply, Left.nonneg_neg_iff]; exact this.le⟩
    have hpos₀ : ∀ i, 0 < (-G x₀) i := fun i ↦ by
      have := hx₀ i; simp only [Pi.neg_apply, Left.neg_pos_iff]; exact this
    have hs_pos : ∀ i, 0 < s_star i := by
      by_contra hnot
      have hle : barrierObj c μ (x₀, -G x₀) ≤ barrierObj c μ (x_star, s_star) := hmax hmem₀
      rw [barrierObj_of_pos (p := (x₀, -G x₀)) hpos₀,
        barrierObj_of_not_pos (p := (x_star, s_star)) hnot] at hle
      exact not_le_of_gt (EReal.bot_lt_coe _) hle
    let U : Set (Fin n → ℝ) := {x | ∀ i, G x i < 0}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ i : Fin m, {x : Fin n → ℝ | G x i < 0} := by
        ext x; simp [U]
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt ((differentiable_pi.mp hdiff) i).continuous continuous_const
    have hx_star_U : x_star ∈ U := fun i ↦ by
      have h1 : G x_star i + s_star i = 0 := congr_fun hfeas.1 i
      linarith [hs_pos i]
    let φ : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + μ * ∑ i, Real.log (-G x i)
    have hloc : IsLocalMax φ x_star := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hx_star_U) fun x hxU ↦ ?_
      have hx_mem : (x, -G x) ∈ barrierFeasibleSet G := ⟨add_neg_cancel _, fun i ↦ by
        simp only [Pi.neg_apply, Left.nonneg_neg_iff]; exact (hxU i).le⟩
      have hx_pos : ∀ i, 0 < (-G x) i := fun i ↦ by
        simp only [Pi.neg_apply, Left.neg_pos_iff]; exact hxU i
      have hle : barrierObj c μ (x, -G x) ≤ barrierObj c μ (x_star, s_star) := hmax hx_mem
      rw [barrierObj_of_pos (p := (x, -G x)) hx_pos,
        barrierObj_of_pos (p := (x_star, s_star)) hs_pos, EReal.coe_le_coe_iff] at hle
      have hs_eq : s_star = -G x_star := eq_neg_of_add_eq_zero_right hfeas.1
      simpa [φ, hs_eq] using hle
    have hφ_diff : DifferentiableAt ℝ φ x_star := by
      refine (Differentiable.differentiableAt ?_).add (DifferentiableAt.const_mul ?_ μ)
      · exact Differentiable.fun_sum fun j _ ↦ (differentiable_pi.mp differentiable_id
          j).const_mul _
      · refine DifferentiableAt.fun_sum fun i _ ↦ ?_
        have hgi : DifferentiableAt ℝ (fun x ↦ -G x i) x_star :=
          ((differentiable_pi.mp hdiff) i x_star).neg
        exact hgi.log (by have := hx_star_U i; linarith)
    have hfd_zero : fderiv ℝ φ x_star = 0 := hloc.fderiv_eq_zero
    let y_star : Fin m → ℝ := fun i ↦ μ / s_star i
    refine ⟨y_star, ?_, hfeas.1, fun i ↦ ?_, hs_pos, fun i ↦ div_pos hμ (hs_pos i)⟩
    · ext j
      have h0 : fderiv ℝ φ x_star (Pi.single j 1) = 0 := by rw [hfd_zero]; rfl
      have hlin_c : HasFDerivAt (fun x : Fin n → ℝ ↦ c ⬝ᵥ x)
          (∑ k : Fin n, c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)
          x_star := by
        convert HasFDerivAt.sum fun k _ ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt.const_mul
            (c k) using 1
        ext x; simp [dotProduct]
      have hlog_sum : HasFDerivAt (fun x : Fin n → ℝ ↦ ∑ i : Fin m, Real.log (-G x i))
          (∑ i : Fin m, (-G x_star i)⁻¹ • (-fderiv ℝ (fun x ↦ G x i) x_star)) x_star := by
        have hsum_raw : HasFDerivAt (∑ i : Fin m, fun x : Fin n → ℝ ↦ Real.log (-G x i))
            (∑ i : Fin m, (-G x_star i)⁻¹ • (-fderiv ℝ (fun x ↦ G x i) x_star)) x_star := by
          refine HasFDerivAt.sum fun i _ ↦ ?_
          have hgi := ((differentiable_pi.mp hdiff) i x_star).hasFDerivAt.neg
          refine hgi.log ?_
          dsimp only [Pi.neg_apply]
          have := hx_star_U i
          linarith
        convert hsum_raw using 1
        ext x; simp
      have hφ_fd : HasFDerivAt φ
          ((∑ k : Fin n, c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) +
            μ • ∑ i : Fin m, (-G x_star i)⁻¹ • (-fderiv ℝ (fun x ↦ G x i) x_star)) x_star :=
        hlin_c.add (hlog_sum.const_mul μ)
      rw [hφ_fd.fderiv] at h0
      simp only [add_apply, smul_apply, sum_apply, neg_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul] at h0
      have hsum_c : (∑ k : Fin n, c k * if k = j then (1 : ℝ) else 0) = c j := by
        simp
      rw [hsum_c] at h0
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, jac_apply, y_star]
      have hterm : ∀ i : Fin m, μ * ((-G x_star i)⁻¹ * -fderiv ℝ (fun x ↦ G x i) x_star
          (Pi.single j 1)) =
          -(fderiv ℝ (fun x ↦ G x i) x_star (Pi.single j 1) * (μ / s_star i)) := fun i ↦ by
        have hGi : -G x_star i = s_star i := by
          have := congr_fun hfeas.1 i
          simp only [Pi.add_apply, Pi.zero_apply] at this
          linarith
        rw [hGi, div_eq_mul_inv]; ring
      have hsum_term : (∑ i : Fin m, μ * ((-G x_star i)⁻¹ *
          -fderiv ℝ (fun x ↦ G x i) x_star (Pi.single j 1))) =
          -∑ i : Fin m, fderiv ℝ (fun x ↦ G x i) x_star (Pi.single j 1) * (μ / s_star i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hterm i
      rw [Finset.mul_sum, hsum_term] at h0
      linarith
    · dsimp [y_star]
      exact mul_div_cancel₀ μ (hs_pos i).ne'
  · rintro ⟨y_star, hstat, hGs_star, hsy, hs_pos, hy_pos⟩ ⟨x, s⟩ hmem
    change barrierObj c μ (x, s) ≤ barrierObj c μ (x_star, s_star)
    by_cases hs : ∀ i, 0 < s i
    · rw [barrierObj_of_pos (p := (x, s)) hs,
        barrierObj_of_pos (p := (x_star, s_star)) hs_pos, EReal.coe_le_coe_iff]
      have hconv_sum : c ⬝ᵥ (x - x_star) ≤ ∑ i : Fin m, y_star i * (G x i - G x_star i) := by
        have h1 : c ⬝ᵥ (x - x_star) = y_star ⬝ᵥ ((jac G x_star) *ᵥ (x - x_star)) := by
          rw [← hstat, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        rw [h1, dotProduct]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hgi := convexOn_sub_ge_fderiv (hconv i) ((differentiable_pi.mp hdiff) i) x_star x
        rw [fderiv_component_apply (hdiff x_star) i] at hgi
        exact mul_le_mul_of_nonneg_left hgi (hy_pos i).le
      have hGs_eq : ∀ i, G x i - G x_star i = s_star i - s i := fun i ↦ by
        have h1 := congr_fun hmem.1 i
        have h2 := congr_fun hGs_star i
        simp only [Pi.add_apply, Pi.zero_apply] at h1 h2
        linarith
      have hlog_sum : μ * ∑ i, Real.log (s i) - μ * ∑ i, Real.log (s_star i) ≤
          ∑ i, y_star i * (s i - s_star i) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlog_le : Real.log (s i) - Real.log (s_star i) ≤ s i / s_star i - 1 := by
          rw [← Real.log_div (hs i).ne' (hs_pos i).ne']
          exact Real.log_le_sub_one_of_pos (div_pos (hs i) (hs_pos i))
        have hmul := mul_le_mul_of_nonneg_left hlog_le hμ.le
        have hcalc : μ * (s i / s_star i - 1) = y_star i * (s i - s_star i) := by
          have hyi : y_star i = μ / s_star i :=
            eq_div_of_mul_eq (hs_pos i).ne' (mul_comm (y_star i) (s_star i) ▸ hsy i)
          rw [hyi]; field_simp [(hs_pos i).ne']
        linarith
      have hdot_sub : c ⬝ᵥ x - c ⬝ᵥ x_star = c ⬝ᵥ (x - x_star) := by
        simp [dotProduct, Finset.sum_sub_distrib, mul_sub]
      simp only [hGs_eq] at hconv_sum
      have hzero : ∑ i, y_star i * (s_star i - s i) + ∑ i, y_star i * (s i - s_star i) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun i _ ↦ by ring
      linarith
    · rw [barrierObj_of_not_pos (p := (x, s)) hs]
      exact bot_le

end WellPosedness

end Papers.arxiv_2510_01933
