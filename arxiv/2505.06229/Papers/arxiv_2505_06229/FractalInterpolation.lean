module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, M. Mursaleen,
   "Neural Network Operator-Based Fractal Approximation: Smoothness Preservation and Convergence
   Analysis", arXiv:2505.06229 (v2), https://arxiv.org/abs/2505.06229. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractal Interpolation Functions and $\alpha$-Fractal Approximation

Formalizes Sections 2 and 3 of Bhat, Khan, and Mursaleen (`arXiv:2505.06229v2`), developing:
1. From Section 2 (Eqs. (2)–(5)): the complete metric subspaces
   $X_{y_0}^{y_N} \subseteq C([a, b], \mathbb{R})$
   (`Papers.arxiv_2505_06229.endpointInterpSpace`) and
   $X_{y_0}^{y_N}(\mathbf{C}) \subseteq C([a, b], \mathbb{R})$ taking values in a
   closed/compact target $\mathbf{C} \subseteq \mathbb{R}$
   (`Papers.arxiv_2505_06229.endpointInterpSpaceIn`).
2. Families of horizontal homeomorphisms $\pounds_i : [p_0, p_N] \to [p_i, p_{i+1}]$
   (`Papers.arxiv_2505_06229.IsHorizontalHomeoFamily`), the general Read–Bajraktarević
   operator $T$ (`Papers.arxiv_2505_06229.generalRBOp`), and its bundled contraction
   `Papers.arxiv_2505_06229.generalRBEndo` on $X_{y_0}^{y_N}(\mathbf{C})$, yielding the nonlinear
   fractal interpolation function `Papers.arxiv_2505_06229.generalFIF`, node interpolation,
   functional equation, and planar graph union invariance
   (`Papers.arxiv_2505_06229.generalFIFGraph_eq_iUnion`).
3. From Section 3 (Eqs. (6)–(10) and Theorem 3.1): general Barnsley–Navascués $\alpha$-fractal
   interpolation functions $f^\alpha = f_{\Delta, \ss}^\alpha$
   (`Papers.arxiv_2505_06229.alphaFractalFun`,
   `Papers.arxiv_2505_06229.alphaFractalMap`) built via `Dynamics.univariateFIF`, together with
   the characterization, graph invariance, uniform error bound
   (`Papers.arxiv_2505_06229.norm_alphaFractalMap_sub_le`), and uniform convergence as
   $|\alpha|_\infty \to 0$.

## Main declarations

- `Papers.arxiv_2505_06229.endpointInterpSpace`,
  `Papers.arxiv_2505_06229.mem_endpointInterpSpace_iff`,
  `Papers.arxiv_2505_06229.isClosed_endpointInterpSpace`,
  `Papers.arxiv_2505_06229.instCompleteSpaceEndpointInterpSpace`,
  `Papers.arxiv_2505_06229.nonempty_endpointInterpSpace`,
  `Papers.arxiv_2505_06229.endpointInterpSpaceIn`,
  `Papers.arxiv_2505_06229.mem_endpointInterpSpaceIn_iff`,
  `Papers.arxiv_2505_06229.isClosed_endpointInterpSpaceIn`,
  `Papers.arxiv_2505_06229.completeSpace_endpointInterpSpaceIn`,
  `Papers.arxiv_2505_06229.nonempty_endpointInterpSpaceIn_of_convex`.
- `Papers.arxiv_2505_06229.IsHorizontalHomeoFamily`,
  `Papers.arxiv_2505_06229.isHorizontalHomeoFamily_fifSubMap`,
  `Papers.arxiv_2505_06229.generalRBOp`, `Papers.arxiv_2505_06229.continuousOn_generalRBOp`,
  `Papers.arxiv_2505_06229.generalRBEndo`,
  `Papers.arxiv_2505_06229.contractingWith_generalRBEndo`,
  `Papers.arxiv_2505_06229.generalFIF`, `Papers.arxiv_2505_06229.generalFIFMap`,
  `Papers.arxiv_2505_06229.generalFIF_mem_C`,
  `Papers.arxiv_2505_06229.generalFIF_node`,
  `Papers.arxiv_2505_06229.generalFIF_eq_on_Icc`,
  `Papers.arxiv_2505_06229.generalFIF_L_eq`,
  `Papers.arxiv_2505_06229.generalIFSSkewMap`, `Papers.arxiv_2505_06229.generalFIFGraph`,
  `Papers.arxiv_2505_06229.generalFIFGraph_subset`,
  `Papers.arxiv_2505_06229.generalFIFGraph_eq_iUnion`.
- `Papers.arxiv_2505_06229.isFIFEndpointJoined_alphaFractal`,
  `Papers.arxiv_2505_06229.alphaFractalFun`, `Papers.arxiv_2505_06229.alphaFractalMap`,
  `Papers.arxiv_2505_06229.alphaFractalMap_apply`,
  `Papers.arxiv_2505_06229.alphaFractalFun_node`,
  `Papers.arxiv_2505_06229.alphaFractalFun_fifSubMap_eq`,
  `Papers.arxiv_2505_06229.alphaFractalFun_eq_on_Icc`,
  `Papers.arxiv_2505_06229.eqOn_alphaFractalFun_iff`,
  `Papers.arxiv_2505_06229.alphaFractalGraph`,
  `Papers.arxiv_2505_06229.alphaFractalGraph_eq_iUnion`,
  `Papers.arxiv_2505_06229.norm_alphaFractalMap_sub_le`,
  `Papers.arxiv_2505_06229.abs_alphaFractalFun_sub_le`,
  `Papers.arxiv_2505_06229.tendsto_alphaFractalMap_of_maxScale_tendsto_zero`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`):
  - Section 2 (lines 132–188, Eqs. (2)–(5)): endpoint
    interpolation spaces $X_{y_0}^{y_N}$ and $X_{y_0}^{y_N}(\mathbf{C})$, horizontal
    homeomorphisms $\pounds_i$, general RB operator $T$, nonlinear FIF, and graph invariance:
    `Papers.arxiv_2505_06229.endpointInterpSpace`,
    `Papers.arxiv_2505_06229.endpointInterpSpaceIn`,
    `Papers.arxiv_2505_06229.IsHorizontalHomeoFamily`,
    `Papers.arxiv_2505_06229.generalRBOp`, `Papers.arxiv_2505_06229.generalRBEndo`,
    `Papers.arxiv_2505_06229.contractingWith_generalRBEndo`,
    `Papers.arxiv_2505_06229.generalFIF`, `Papers.arxiv_2505_06229.generalFIF_node`,
    `Papers.arxiv_2505_06229.generalFIF_eq_on_Icc`,
    `Papers.arxiv_2505_06229.generalFIF_L_eq`,
    `Papers.arxiv_2505_06229.generalFIFGraph_eq_iUnion`
  - Section 3 (Eqs. (6)–(10), lines 196–216, and Theorem 3.1,
    lines 290–303): general $\alpha$-fractal function $f^\alpha$, uniform error
    bound (cf. Eq. (17)), and uniform convergence as $|\alpha|_\infty \to 0$:
    `Papers.arxiv_2505_06229.isFIFEndpointJoined_alphaFractal`,
    `Papers.arxiv_2505_06229.alphaFractalFun`, `Papers.arxiv_2505_06229.alphaFractalMap`,
    `Papers.arxiv_2505_06229.alphaFractalFun_node`,
    `Papers.arxiv_2505_06229.alphaFractalFun_eq_on_Icc`,
    `Papers.arxiv_2505_06229.eqOn_alphaFractalFun_iff`,
    `Papers.arxiv_2505_06229.alphaFractalGraph_eq_iUnion`,
    `Papers.arxiv_2505_06229.norm_alphaFractalMap_sub_le`,
    `Papers.arxiv_2505_06229.tendsto_alphaFractalMap_of_maxScale_tendsto_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06229

section EndpointInterpSpace

open Set

/-- Closed affine subspace $X_{y_0}^{y_N} := \{\phi \in C([a, b], \mathbb{R}) \mid
\phi(a) = y_0 \text{ and } \phi(b) = y_N\}$. -/
@[expose] def endpointInterpSpace (a b y₀ yN : ℝ) : Set C(Set.Icc a b, ℝ) :=
  {φ : C(Set.Icc a b, ℝ) |
    (∀ ha : a ∈ Set.Icc a b, φ ⟨a, ha⟩ = y₀) ∧
    (∀ hb : b ∈ Set.Icc a b, φ ⟨b, hb⟩ = yN)}
lemma endpointInterpSpace_def (a b y₀ yN : ℝ) :
    endpointInterpSpace a b y₀ yN =
      {φ : C(Set.Icc a b, ℝ) |
        (∀ ha : a ∈ Set.Icc a b, φ ⟨a, ha⟩ = y₀) ∧
        (∀ hb : b ∈ Set.Icc a b, φ ⟨b, hb⟩ = yN)} := rfl
@[simp, grind =]
lemma mem_endpointInterpSpace_iff {a b y₀ yN : ℝ} {φ : C(Set.Icc a b, ℝ)} :
    φ ∈ endpointInterpSpace a b y₀ yN ↔
      (∀ ha : a ∈ Set.Icc a b, φ ⟨a, ha⟩ = y₀) ∧
      (∀ hb : b ∈ Set.Icc a b, φ ⟨b, hb⟩ = yN) := Iff.rfl

/-- Characterization of `endpointInterpSpace` when $a \le b$. -/
lemma mem_endpointInterpSpace_iff_of_le {a b y₀ yN : ℝ} (hab : a ≤ b)
    {φ : C(Set.Icc a b, ℝ)} :
    φ ∈ endpointInterpSpace a b y₀ yN ↔
      φ ⟨a, left_mem_Icc.mpr hab⟩ = y₀ ∧ φ ⟨b, right_mem_Icc.mpr hab⟩ = yN :=
  ⟨fun h ↦ ⟨h.1 _, h.2 _⟩, fun ⟨h0, h1⟩ ↦ ⟨fun _ ↦ h0, fun _ ↦ h1⟩⟩
lemma endpointInterpSpace_left_eq {a b y₀ yN : ℝ} {φ : C(Set.Icc a b, ℝ)}
    (hφ : φ ∈ endpointInterpSpace a b y₀ yN) (ha : a ∈ Set.Icc a b) : φ ⟨a, ha⟩ = y₀ :=
  hφ.1 ha
lemma endpointInterpSpace_right_eq {a b y₀ yN : ℝ} {φ : C(Set.Icc a b, ℝ)}
    (hφ : φ ∈ endpointInterpSpace a b y₀ yN) (hb : b ∈ Set.Icc a b) : φ ⟨b, hb⟩ = yN :=
  hφ.2 hb

/-- $X_{y_0}^{y_N}$ is closed in $C([a, b], \mathbb{R})$. -/
theorem isClosed_endpointInterpSpace (a b y₀ yN : ℝ) :
    IsClosed (endpointInterpSpace a b y₀ yN) := by
  have h_eq : endpointInterpSpace a b y₀ yN =
      (⋂ ha : a ∈ Set.Icc a b, {φ : C(Set.Icc a b, ℝ) | φ ⟨a, ha⟩ = y₀}) ∩
      (⋂ hb : b ∈ Set.Icc a b, {φ : C(Set.Icc a b, ℝ) | φ ⟨b, hb⟩ = yN}) := by
    ext φ
    simp
  rw [h_eq]
  exact (isClosed_iInter fun ha ↦
    isClosed_eq (by fun_prop : Continuous fun φ : C(Set.Icc a b, ℝ) ↦ φ ⟨a, ha⟩)
      continuous_const).inter
    (isClosed_iInter fun hb ↦
      isClosed_eq (by fun_prop : Continuous fun φ : C(Set.Icc a b, ℝ) ↦ φ ⟨b, hb⟩)
        continuous_const)

/-- $X_{y_0}^{y_N}$ is a complete metric space under the uniform metric inherited from
$C([a, b], \mathbb{R})$. -/
instance instCompleteSpaceEndpointInterpSpace (a b y₀ yN : ℝ) :
    CompleteSpace (endpointInterpSpace a b y₀ yN) :=
  (isClosed_endpointInterpSpace a b y₀ yN).completeSpace_coe

/-- When $a < b$, $X_{y_0}^{y_N}$ is nonempty (witnessed by the affine interpolant). -/
theorem nonempty_endpointInterpSpace {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) :
    (endpointInterpSpace a b y₀ yN).Nonempty := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  refine ⟨⟨fun x : Set.Icc a b ↦ y₀ + (yN - y₀) / (b - a) * (x.1 - a), by fun_prop⟩,
    fun ha ↦ ?_, fun hb ↦ ?_⟩
  · simp
  · simp [div_mul_cancel₀ _ hne]

/-- Subtype nonemptiness of `endpointInterpSpace` when $a < b$. -/
lemma nonempty_coe_endpointInterpSpace {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) :
    Nonempty (endpointInterpSpace a b y₀ yN) :=
  (nonempty_endpointInterpSpace hab y₀ yN).coe_sort

/-- Closed subspace $X_{y_0}^{y_N}(C) := \{\phi \in X_{y_0}^{y_N} \mid \forall x, \phi(x) \in C\}$
of continuous endpoint-interpolating functions taking values in a target subset
$C \subseteq \mathbb{R}$. -/
@[expose] def endpointInterpSpaceIn (a b y₀ yN : ℝ) (C : Set ℝ) : Set C(Set.Icc a b, ℝ) :=
  {φ ∈ endpointInterpSpace a b y₀ yN | ∀ x, φ x ∈ C}

lemma endpointInterpSpaceIn_def (a b y₀ yN : ℝ) (C : Set ℝ) :
    endpointInterpSpaceIn a b y₀ yN C =
      {φ ∈ endpointInterpSpace a b y₀ yN | ∀ x, φ x ∈ C} := rfl

@[simp, grind =]
lemma mem_endpointInterpSpaceIn_iff {a b y₀ yN : ℝ} {C : Set ℝ} {φ : C(Set.Icc a b, ℝ)} :
    φ ∈ endpointInterpSpaceIn a b y₀ yN C ↔
      φ ∈ endpointInterpSpace a b y₀ yN ∧ ∀ x, φ x ∈ C := Iff.rfl

/-- $X_{y_0}^{y_N}(C)$ is closed in $C([a, b], \mathbb{R})$ whenever $C$ is closed in
$\mathbb{R}$. -/
theorem isClosed_endpointInterpSpaceIn (a b y₀ yN : ℝ) {C : Set ℝ} (hC : IsClosed C) :
    IsClosed (endpointInterpSpaceIn a b y₀ yN C) := by
  have h_eq : endpointInterpSpaceIn a b y₀ yN C =
      endpointInterpSpace a b y₀ yN ∩
        ⋂ x : Set.Icc a b, (fun φ : C(Set.Icc a b, ℝ) ↦ φ x) ⁻¹' C := by
    ext φ
    simp
  rw [h_eq]
  exact (isClosed_endpointInterpSpace a b y₀ yN).inter
    (isClosed_iInter fun x ↦
      hC.preimage (by fun_prop : Continuous fun φ : C(Set.Icc a b, ℝ) ↦ φ x))

/-- $X_{y_0}^{y_N}(C)$ is a complete metric space under the uniform metric whenever $C$ is
closed in $\mathbb{R}$. -/
theorem completeSpace_endpointInterpSpaceIn (a b y₀ yN : ℝ) {C : Set ℝ} (hC : IsClosed C) :
    CompleteSpace (endpointInterpSpaceIn a b y₀ yN C) :=
  (isClosed_endpointInterpSpaceIn a b y₀ yN hC).completeSpace_coe

/-- When $a < b$ and $C \subseteq \mathbb{R}$ is convex containing $y_0$ and $y_N$,
$X_{y_0}^{y_N}(C)$ is nonempty (witnessed by the affine interpolant). -/
theorem nonempty_endpointInterpSpaceIn_of_convex {a b y₀ yN : ℝ} {C : Set ℝ}
    (hab : a < b) (hC : Convex ℝ C) (hy₀ : y₀ ∈ C) (hyN : yN ∈ C) :
    (endpointInterpSpaceIn a b y₀ yN C).Nonempty := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hne : b - a ≠ 0 := hpos.ne'
  refine ⟨⟨fun x : Set.Icc a b ↦ ((b - x.1) / (b - a)) * y₀ + ((x.1 - a) / (b - a)) * yN,
      by fun_prop⟩, ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩, fun x ↦ ?_⟩
  · simp [div_self hne]
  · simp [div_self hne]
  · have ht0 : 0 ≤ (b - x.1) / (b - a) := div_nonneg (sub_nonneg.mpr x.2.2) hpos.le
    have ht1 : 0 ≤ (x.1 - a) / (b - a) := div_nonneg (sub_nonneg.mpr x.2.1) hpos.le
    have hsum : (b - x.1) / (b - a) + (x.1 - a) / (b - a) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hne]
    exact hC hy₀ hyN ht0 ht1 hsum

end EndpointInterpSpace

section GeneralReadBajraktarevic

open Dynamics Set
open scoped NNReal

/-- On a strictly monotone partition, $S_i^{-1}$ maps $[p_i, p_{i+1}]$ into $[p_0, p_N]$. -/
lemma fifSubInvMap_mem_Icc {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : StrictMono p) (i : Fin N)
    {x : ℝ} (hx : x ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    fifSubInvMap p i x ∈ Set.Icc (p 0) (p (Fin.last N)) := by
  obtain ⟨t, ht, rfl⟩ := (image_fifSubMap_Icc hp i).symm ▸ hx
  rw [fifSubInvMap_fifSubMap hp i t]
  exact ht

/-- Clamps a real number `x` to `[a, b]` via `min (max x a) b`. -/
@[expose] def clampIcc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : Set.Icc a b :=
  ⟨min (max x a) b, le_min (le_max_right x a) hab, min_le_right _ _⟩
lemma clampIcc_def {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc hab x = ⟨min (max x a) b, le_min (le_max_right x a) hab, min_le_right _ _⟩ := rfl
@[fun_prop] lemma continuous_clampIcc {a b : ℝ} (hab : a ≤ b) : Continuous (clampIcc hab) :=
  ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
lemma clampIcc_of_mem {a b : ℝ} (hab : a ≤ b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampIcc hab x = ⟨x, hx⟩ := by
  ext; simp [clampIcc, max_eq_left hx.1, min_eq_left hx.2]

/-- Family of horizontal homeomorphisms $\mathcal{L}_i : [p_0, p_N] \to [p_i, p_{i+1}]$ with
inverses $\mathcal{L}_i^{-1}$ satisfying the endpoint conditions
$\mathcal{L}_i(p_0) = p_i$ and $\mathcal{L}_i(p_N) = p_{i+1}$. -/
structure IsHorizontalHomeoFamily {N : ℕ} (p : Fin (N + 1) → ℝ)
    (L Linv : Fin N → ℝ → ℝ) : Prop where
  continuousOn_L : ∀ i : Fin N, ContinuousOn (L i) (Set.Icc (p 0) (p (Fin.last N)))
  continuousOn_Linv : ∀ i : Fin N, ContinuousOn (Linv i) (Set.Icc (p i.castSucc) (p i.succ))
  mapsTo_L : ∀ i : Fin N,
    MapsTo (L i) (Set.Icc (p 0) (p (Fin.last N))) (Set.Icc (p i.castSucc) (p i.succ))
  mapsTo_Linv : ∀ i : Fin N,
    MapsTo (Linv i) (Set.Icc (p i.castSucc) (p i.succ)) (Set.Icc (p 0) (p (Fin.last N)))
  leftInvOn : ∀ i : Fin N, LeftInvOn (Linv i) (L i) (Set.Icc (p 0) (p (Fin.last N)))
  rightInvOn : ∀ i : Fin N, RightInvOn (Linv i) (L i) (Set.Icc (p i.castSucc) (p i.succ))
  map_left : ∀ i : Fin N, L i (p 0) = p i.castSucc
  map_right : ∀ i : Fin N, L i (p (Fin.last N)) = p i.succ

/-- Left endpoint inverse identity $\mathcal{L}_i^{-1}(p_i) = p_0$. -/
lemma IsHorizontalHomeoFamily.inv_left {N : ℕ} {p : Fin (N + 1) → ℝ}
    {L Linv : Fin N → ℝ → ℝ} (hL : IsHorizontalHomeoFamily p L Linv)
    (hp : StrictMono p) (i : Fin N) :
    Linv i (p i.castSucc) = p 0 := by
  rw [← hL.map_left i]
  exact hL.leftInvOn i (left_mem_Icc.mpr (hp.monotone (Fin.zero_le _)))

/-- Right endpoint inverse identity $\mathcal{L}_i^{-1}(p_{i+1}) = p_N$. -/
lemma IsHorizontalHomeoFamily.inv_right {N : ℕ} {p : Fin (N + 1) → ℝ}
    {L Linv : Fin N → ℝ → ℝ} (hL : IsHorizontalHomeoFamily p L Linv)
    (hp : StrictMono p) (i : Fin N) :
    Linv i (p i.succ) = p (Fin.last N) := by
  rw [← hL.map_right i]
  exact hL.leftInvOn i (right_mem_Icc.mpr (hp.monotone (Fin.zero_le _)))

/-- The standard affine subinterval maps `Dynamics.fifSubMap` and `Dynamics.fifSubInvMap` form a
horizontal homeomorphism family on any strictly monotone partition. -/
theorem isHorizontalHomeoFamily_fifSubMap {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : StrictMono p) :
    IsHorizontalHomeoFamily p (fifSubMap p) (fifSubInvMap p) where
  continuousOn_L i := (continuous_fifSubMap p i).continuousOn
  continuousOn_Linv i := (continuous_fifSubInvMap p i).continuousOn
  mapsTo_L i _ ht := (image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ ht
  mapsTo_Linv i _ hx := fifSubInvMap_mem_Icc hp i hx
  leftInvOn i t _ := fifSubInvMap_fifSubMap hp i t
  rightInvOn i x _ := fifSubMap_fifSubInvMap hp i x
  map_left i := fifSubMap_zero p i
  map_right i := fifSubMap_last hp i

/-- General Read–Bajraktarević operator $T$ gluing the branches
$x \mapsto F_i(\mathcal{L}_i^{-1}(x), \varphi(\mathcal{L}_i^{-1}(x)))$ across $[p_i, p_{i+1}]$,
with fallback $\varphi$ outside $\bigcup_{i \in \mathrm{Fin}\,N} [p_i, p_{i+1}]$. -/
@[expose] noncomputable def generalRBOp {N : ℕ} (p : Fin (N + 1) → ℝ) (Linv : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Set.piecewiseCover (fun i : Fin N ↦ Set.Icc (p i.castSucc) (p i.succ))
    (fun i x ↦ F i (Linv i x) (φ (Linv i x))) φ x
lemma generalRBOp_def {N : ℕ} (p : Fin (N + 1) → ℝ) (Linv : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    generalRBOp p Linv F φ x =
      Set.piecewiseCover (fun i : Fin N ↦ Set.Icc (p i.castSucc) (p i.succ))
        (fun i x ↦ F i (Linv i x) (φ (Linv i x))) φ x := rfl

/-- Skew-product IFS map $\lambda_i(x, z) := (\mathcal{L}_i(x), F_i(x, z))$ on
$\mathbb{R} \times \mathbb{R}$ for the general Read–Bajraktarević scheme. -/
@[expose] def generalIFSSkewMap {N : ℕ} (L : Fin N → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) (u : ℝ × ℝ) : ℝ × ℝ :=
  (L i u.1, F i u.1 u.2)
lemma generalIFSSkewMap_def {N : ℕ} (L : Fin N → ℝ → ℝ) (F : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) :
    generalIFSSkewMap L F i = fun u ↦ (L i u.1, F i u.1 u.2) := rfl
@[simp, grind =] lemma generalIFSSkewMap_apply {N : ℕ} (L : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (u : ℝ × ℝ) :
    generalIFSSkewMap L F i u = (L i u.1, F i u.1 u.2) := rfl

private lemma generalRBOp_branch_left {N : ℕ} {p y : Fin (N + 1) → ℝ}
    {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ}
    (hp : StrictMono p) (hL : IsHorizontalHomeoFamily p L Linv)
    (hF_left : ∀ i : Fin N, F i (p 0) (y 0) = y i.castSucc)
    {φ : ℝ → ℝ} (h0 : φ (p 0) = y 0) (i : Fin N) :
    F i (Linv i (p i.castSucc)) (φ (Linv i (p i.castSucc))) = y i.castSucc := by
  rw [hL.inv_left hp i, h0, hF_left i]

private lemma generalRBOp_branch_right {N : ℕ} {p y : Fin (N + 1) → ℝ}
    {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ}
    (hp : StrictMono p) (hL : IsHorizontalHomeoFamily p L Linv)
    (hF_right : ∀ i : Fin N, F i (p (Fin.last N)) (y (Fin.last N)) = y i.succ)
    {φ : ℝ → ℝ} (hN : φ (p (Fin.last N)) = y (Fin.last N)) (i : Fin N) :
    F i (Linv i (p i.succ)) (φ (Linv i (p i.succ))) = y i.succ := by
  rw [hL.inv_right hp i, hN, hF_right i]

/-- Well-definedness on overlaps: when $\varphi(p_0) = y_0$, $\varphi(p_N) = y_N$, and $F$
satisfies the endpoint join conditions, the $i$-th and $j$-th branches of
`generalRBOp` agree on $[p_i, p_{i+1}] \cap [p_j, p_{j+1}]$. -/
theorem generalRBOp_branch_overlap {N : ℕ} {p y : Fin (N + 1) → ℝ}
    {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ}
    (hp : StrictMono p) (hL : IsHorizontalHomeoFamily p L Linv)
    (hF_left : ∀ i : Fin N, F i (p 0) (y 0) = y i.castSucc)
    (hF_right : ∀ i : Fin N, F i (p (Fin.last N)) (y (Fin.last N)) = y i.succ)
    {φ : ℝ → ℝ} (h0 : φ (p 0) = y 0) (hN : φ (p (Fin.last N)) = y (Fin.last N))
    {i j : Fin N} {x : ℝ} (hi : x ∈ Set.Icc (p i.castSucc) (p i.succ))
    (hj : x ∈ Set.Icc (p j.castSucc) (p j.succ)) :
    F i (Linv i x) (φ (Linv i x)) = F j (Linv j x) (φ (Linv j x)) := by
  have hlt : ∀ {a b : Fin N}, a < b → x ∈ Set.Icc (p a.castSucc) (p a.succ) →
      x ∈ Set.Icc (p b.castSucc) (p b.succ) →
      F a (Linv a x) (φ (Linv a x)) = F b (Linv b x) (φ (Linv b x)) := by
    intro a b hab ha hb
    have hpa_le : p a.succ ≤ p b.castSucc := hp.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hab
    have hxa : x = p a.succ := le_antisymm ha.2 (hpa_le.trans hb.1)
    have hxb : x = p b.castSucc := le_antisymm (ha.2.trans hpa_le) hb.1
    rw [hxa, generalRBOp_branch_right hp hL hF_right hN a, hp.injective (hxa.symm.trans hxb),
      ← hxb, hxb, generalRBOp_branch_left hp hL hF_left h0 b]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

/-- On $[p_i, p_{i+1}]$, `generalRBOp p Linv F φ` agrees with the $i$-th branch
$x \mapsto F_i(\mathcal{L}_i^{-1}(x), \varphi(\mathcal{L}_i^{-1}(x)))$. -/
theorem generalRBOp_eq_of_mem {N : ℕ} {p y : Fin (N + 1) → ℝ}
    {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ}
    (hp : StrictMono p) (hL : IsHorizontalHomeoFamily p L Linv)
    (hF_left : ∀ i : Fin N, F i (p 0) (y 0) = y i.castSucc)
    (hF_right : ∀ i : Fin N, F i (p (Fin.last N)) (y (Fin.last N)) = y i.succ)
    {φ : ℝ → ℝ} (h0 : φ (p 0) = y 0) (hN : φ (p (Fin.last N)) = y (Fin.last N))
    {i : Fin N} {x : ℝ} (hx : x ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    generalRBOp p Linv F φ x = F i (Linv i x) (φ (Linv i x)) := by
  rw [generalRBOp_def]
  exact Set.piecewiseCover_of_mem
    (fun _ _ _ hm hn ↦ generalRBOp_branch_overlap hp hL hF_left hF_right h0 hN hm hn) hx

/-- Evaluating `generalRBOp p Linv F φ` at $\mathcal{L}_i(t)$ ($t \in [p_0, p_N]$) yields
$F_i(t, \varphi(t))$. -/
theorem generalRBOp_L {N : ℕ} {p y : Fin (N + 1) → ℝ}
    {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ}
    (hp : StrictMono p) (hL : IsHorizontalHomeoFamily p L Linv)
    (hF_left : ∀ i : Fin N, F i (p 0) (y 0) = y i.castSucc)
    (hF_right : ∀ i : Fin N, F i (p (Fin.last N)) (y (Fin.last N)) = y i.succ)
    {φ : ℝ → ℝ} (h0 : φ (p 0) = y 0) (hN : φ (p (Fin.last N)) = y (Fin.last N))
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (p 0) (p (Fin.last N))) :
    generalRBOp p Linv F φ (L i t) = F i t (φ t) := by
  rw [generalRBOp_eq_of_mem hp hL hF_left hF_right h0 hN (hL.mapsTo_L i ht), hL.leftInvOn i ht]

/-- Node interpolation for `generalRBOp`: $(T\varphi)(p_k) = y_k$ for all
$k \in \mathrm{Fin}\,(N + 1)$ whenever $\varphi(p_0) = y_0$ and $\varphi(p_N) = y_N$. -/
theorem generalRBOp_node {N : ℕ} [NeZero N] {p y : Fin (N + 1) → ℝ}
    {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ}
    (hp : StrictMono p) (hL : IsHorizontalHomeoFamily p L Linv)
    (hF_left : ∀ i : Fin N, F i (p 0) (y 0) = y i.castSucc)
    (hF_right : ∀ i : Fin N, F i (p (Fin.last N)) (y (Fin.last N)) = y i.succ)
    {φ : ℝ → ℝ} (h0 : φ (p 0) = y 0) (hN : φ (p (Fin.last N)) = y (Fin.last N))
    (k : Fin (N + 1)) :
    generalRBOp p Linv F φ (p k) = y k := by
  refine k.lastCases ?_ fun i ↦ ?_
  · let iLast : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
    have hi_succ : iLast.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
    have hmem : p (Fin.last N) ∈ Set.Icc (p iLast.castSucc) (p iLast.succ) := by
      rw [← hi_succ]
      exact ⟨(hp iLast.castSucc_lt_succ).le, le_rfl⟩
    rw [generalRBOp_eq_of_mem hp hL hF_left hF_right h0 hN hmem, ← hi_succ,
      generalRBOp_branch_right hp hL hF_right hN iLast]
  · rw [generalRBOp_eq_of_mem hp hL hF_left hF_right h0 hN ⟨le_rfl, (hp i.castSucc_lt_succ).le⟩,
      generalRBOp_branch_left hp hL hF_left h0 i]

private lemma continuousOn_comp_vert {D C : Set ℝ} {f : ℝ → ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hc : 0 ≤ c)
    (hf_cont : ∀ z ∈ C, ContinuousOn (fun x ↦ f x z) D)
    (hf_lip : ∀ x ∈ D, ∀ u ∈ C, ∀ v ∈ C, |f x u - f x v| ≤ c * |u - v|)
    (hφ : ContinuousOn φ D) (hφ_mem : ∀ x ∈ D, φ x ∈ C) :
    ContinuousOn (fun u ↦ f u (φ u)) D := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.continuousOn_iff.mp (hf_cont (φ u) (hφ_mem u hu)) u hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousOn_iff.mp hφ u hu (ε / (2 * (c + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1' := h₁ v hv (by simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_left _ _))
  have h2' := h₂ v hv (by simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_right _ _))
  rw [Real.dist_eq] at h1' h2'
  have htri : |f v (φ v) - f u (φ u)| ≤ |f v (φ v) - f v (φ u)| + |f v (φ u) - f u (φ u)| := by
    simpa using abs_add_le (f v (φ v) - f v (φ u)) (f v (φ u) - f u (φ u))
  have hmul : c * |φ v - φ u| ≤ ε / 2 := by
    calc c * |φ v - φ u| ≤ (c + 1) * |φ v - φ u| :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ ≤ (c + 1) * (ε / (2 * (c + 1))) :=
          mul_le_mul_of_nonneg_left h2'.le (by positivity)
      _ = ε / 2 := by field_simp
  linarith [hf_lip v hv (φ v) (hφ_mem v hv) (φ u) (hφ_mem u hu)]

/-- Continuity of `generalRBOp p Linv F φ` on $[p_0, p_N]$ whenever $\varphi$ is
continuous on $[p_0, p_N]$, maps $[p_0, p_N]$ into $C$, and matches the endpoint values
$y_0, y_N$. -/
theorem continuousOn_generalRBOp {N : ℕ} [NeZero N] {p y : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {C : Set ℝ}
    (hp : StrictMono p) (hL : IsHorizontalHomeoFamily p L Linv)
    (hF_cont : ∀ i : Fin N, ∀ z ∈ C,
      ContinuousOn (fun x ↦ F i x z) (Set.Icc (p 0) (p (Fin.last N))))
    (hF_lip : ∀ i : Fin N, ∀ x ∈ Set.Icc (p 0) (p (Fin.last N)), ∀ u ∈ C, ∀ v ∈ C,
      |F i x u - F i x v| ≤ |α i| * |u - v|)
    (hF_left : ∀ i : Fin N, F i (p 0) (y 0) = y i.castSucc)
    (hF_right : ∀ i : Fin N, F i (p (Fin.last N)) (y (Fin.last N)) = y i.succ)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (p 0) (p (Fin.last N))))
    (hφ_mem : ∀ x ∈ Set.Icc (p 0) (p (Fin.last N)), φ x ∈ C)
    (h0 : φ (p 0) = y 0) (hN : φ (p (Fin.last N)) = y (Fin.last N)) :
    ContinuousOn (generalRBOp p Linv F φ) (Set.Icc (p 0) (p (Fin.last N))) := by
  have hcov : ContinuousOn
      (Set.piecewiseCover (fun i : Fin N ↦ Set.Icc (p i.castSucc) (p i.succ))
        (fun i x ↦ F i (Linv i x) (φ (Linv i x))) φ)
      (⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ)) := by
    refine Set.continuousOn_piecewiseCover_iUnion
      (S := fun i : Fin N ↦ Set.Icc (p i.castSucc) (p i.succ))
      (g := fun i x ↦ F i (Linv i x) (φ (Linv i x)))
      (fun _ ↦ isClosed_Icc)
      (fun _ _ _ hm hn ↦ generalRBOp_branch_overlap hp hL hF_left hF_right h0 hN hm hn)
      fun i ↦ ?_
    exact (continuousOn_comp_vert (abs_nonneg (α i)) (hF_cont i) (hF_lip i) hφ hφ_mem).comp
      (hL.continuousOn_Linv i) (hL.mapsTo_Linv i)
  change ContinuousOn
    (Set.piecewiseCover (fun i : Fin N ↦ Set.Icc (p i.castSucc) (p i.succ))
      (fun i x ↦ F i (Linv i x) (φ (Linv i x))) φ)
    (Set.Icc (p 0) (p (Fin.last N)))
  simpa only [iUnion_Icc_eq_Icc hp.monotone] using hcov

section GeneralRBEndo

variable {N : ℕ} [NeZero N] {p y : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
  {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {C : Set ℝ}
  (hp : StrictMono p) (hL : IsHorizontalHomeoFamily p L Linv)
  (hF_maps : ∀ i : Fin N, ∀ x ∈ Set.Icc (p 0) (p (Fin.last N)), ∀ z ∈ C, F i x z ∈ C)
  (hF_cont : ∀ i : Fin N, ∀ z ∈ C,
    ContinuousOn (fun x ↦ F i x z) (Set.Icc (p 0) (p (Fin.last N))))
  (hF_lip : ∀ i : Fin N, ∀ x ∈ Set.Icc (p 0) (p (Fin.last N)), ∀ u ∈ C, ∀ v ∈ C,
    |F i x u - F i x v| ≤ |α i| * |u - v|)
  (hF_left : ∀ i : Fin N, F i (p 0) (y 0) = y i.castSucc)
  (hF_right : ∀ i : Fin N, F i (p (Fin.last N)) (y (Fin.last N)) = y i.succ)

/-- Bundled Read–Bajraktarević operator mapping $X_{y_0}^{y_N}(C)$ into itself. -/
@[expose] noncomputable def generalRBEndo
    (φ : endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :
    endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C :=
  let hab : p 0 ≤ p (Fin.last N) := hp.monotone (Fin.zero_le _)
  let φ_ext : ℝ → ℝ := fun t ↦ φ.1 (clampIcc hab t)
  have hφ_cont : ContinuousOn φ_ext (Set.Icc (p 0) (p (Fin.last N))) :=
    (φ.1.continuous.comp (continuous_clampIcc hab)).continuousOn
  have hφ_mem : ∀ x ∈ Set.Icc (p 0) (p (Fin.last N)), φ_ext x ∈ C := fun x _ ↦ φ.2.2 _
  have h0 : φ_ext (p 0) = y 0 := by
    change φ.1 (clampIcc hab (p 0)) = y 0
    rw [clampIcc_of_mem hab (left_mem_Icc.mpr hab)]
    exact φ.2.1.1 _
  have hN : φ_ext (p (Fin.last N)) = y (Fin.last N) := by
    change φ.1 (clampIcc hab (p (Fin.last N))) = y (Fin.last N)
    rw [clampIcc_of_mem hab (right_mem_Icc.mpr hab)]
    exact φ.2.1.2 _
  ⟨⟨(Set.Icc (p 0) (p (Fin.last N))).domRestrict (generalRBOp p Linv F φ_ext),
      (continuousOn_generalRBOp hp hL hF_cont hF_lip hF_left hF_right
        hφ_cont hφ_mem h0 hN).domRestrict⟩,
    ⟨fun ha ↦ by simpa using generalRBOp_node hp hL hF_left hF_right h0 hN 0,
     fun hb ↦ by simpa using generalRBOp_node hp hL hF_left hF_right h0 hN (Fin.last N)⟩,
    fun x ↦ by
      have hx_u : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) := by
        rw [iUnion_Icc_eq_Icc hp.monotone]
        exact x.2
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx_u
      change generalRBOp p Linv F φ_ext x.1 ∈ C
      rw [generalRBOp_eq_of_mem hp hL hF_left hF_right h0 hN hi]
      exact hF_maps i (Linv i x.1) (hL.mapsTo_Linv i hi) _ (φ.2.2 _)⟩

@[simp, grind =]
lemma generalRBEndo_apply
    (φ : endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C)
    (x : Set.Icc (p 0) (p (Fin.last N))) :
    (generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right φ).1 x =
      generalRBOp p Linv F (fun t ↦ φ.1 (clampIcc (hp.monotone (Fin.zero_le _)) t)) x.1 := rfl

lemma generalRBEndo_apply_of_mem
    (φ : endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C)
    {i : Fin N} {x : Set.Icc (p 0) (p (Fin.last N))}
    (hx : x.1 ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    (generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right φ).1 x =
      F i (Linv i x.1) (φ.1 ⟨Linv i x.1, hL.mapsTo_Linv i hx⟩) := by
  have hab : p 0 ≤ p (Fin.last N) := hp.monotone (Fin.zero_le _)
  let φ_ext : ℝ → ℝ := fun t ↦ φ.1 (clampIcc hab t)
  have h0 : φ_ext (p 0) = y 0 := by
    change φ.1 (clampIcc hab (p 0)) = y 0
    rw [clampIcc_of_mem hab (left_mem_Icc.mpr hab)]
    exact φ.2.1.1 _
  have hN : φ_ext (p (Fin.last N)) = y (Fin.last N) := by
    change φ.1 (clampIcc hab (p (Fin.last N))) = y (Fin.last N)
    rw [clampIcc_of_mem hab (right_mem_Icc.mpr hab)]
    exact φ.2.1.2 _
  change generalRBOp p Linv F φ_ext x.1 = _
  rw [generalRBOp_eq_of_mem hp hL hF_left hF_right h0 hN hx]
  have hinv_mem : Linv i x.1 ∈ Set.Icc (p 0) (p (Fin.last N)) := hL.mapsTo_Linv i hx
  change F i (Linv i x.1) (φ.1 (clampIcc hab (Linv i x.1))) = _
  rw [clampIcc_of_mem hab hinv_mem]

/-- Uniform Lipschitz distance bound $d(T\varphi, T\psi) \le |\alpha|_\infty d(\varphi, \psi)$
for `generalRBEndo`. -/
theorem dist_generalRBEndo_le
    (φ ψ : endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :
    dist (generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right φ)
        (generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right ψ) ≤
      (rbMaxScale α : ℝ) * dist φ ψ := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (ContinuousMap.dist_le (mul_nonneg (rbMaxScale α).coe_nonneg dist_nonneg)).mpr fun x ↦ ?_
  have hx_u : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) :=
    (iUnion_Icc_eq_Icc hp.monotone).symm ▸ x.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx_u
  rw [generalRBEndo_apply_of_mem hp hL hF_maps hF_cont hF_lip hF_left hF_right φ hi,
    generalRBEndo_apply_of_mem hp hL hF_maps hF_cont hF_lip hF_left hF_right ψ hi, Real.dist_eq]
  let u : Set.Icc (p 0) (p (Fin.last N)) := ⟨Linv i x.1, hL.mapsTo_Linv i hi⟩
  have h1 : |F i u.1 (φ.1 u) - F i u.1 (ψ.1 u)| ≤ |α i| * dist (φ.1 u) (ψ.1 u) := by
    rw [Real.dist_eq]
    exact hF_lip i u.1 u.2 (φ.1 u) (φ.2.2 u) (ψ.1 u) (ψ.2.2 u)
  exact h1.trans <|
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist u) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (abs_le_rbMaxScale α i) dist_nonneg)

/-- `generalRBEndo` is `Dynamics.rbMaxScale α`-Lipschitz on $X_{y_0}^{y_N}(C)$. -/
theorem lipschitzWith_generalRBEndo :
    LipschitzWith (rbMaxScale α)
      (generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right) :=
  LipschitzWith.of_dist_le_mul
    (dist_generalRBEndo_le hp hL hF_maps hF_cont hF_lip hF_left hF_right)

/-- When $\alpha$ is vertically contractive, `generalRBEndo` is a strict contraction
on $X_{y_0}^{y_N}(C)$ with factor `Dynamics.rbMaxScale α < 1`. -/
theorem contractingWith_generalRBEndo (hα : IsRBVerticallyContractive α) :
    ContractingWith (rbMaxScale α)
      (generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right) :=
  ⟨rbMaxScale_lt_one hα,
    lipschitzWith_generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right⟩

/-- Unique fixed point of `generalRBEndo` in $X_{y_0}^{y_N}(C)$. -/
noncomputable def generalFIFFixedPt (hC : IsCompact C)
    (hC_ne : (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C).Nonempty)
    (hα : IsRBVerticallyContractive α) :
    endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C :=
  let : CompleteSpace (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :=
    completeSpace_endpointInterpSpaceIn _ _ _ _ hC.isClosed
  let : Nonempty (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :=
    hC_ne.coe_sort
  ContractingWith.fixedPoint (generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right)
    (contractingWith_generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right hα)

/-- Existence and uniqueness of the fixed point of `generalRBEndo` in $X_{y_0}^{y_N}(C)$. -/
theorem existsUnique_generalRBEndo_fixedPoint (hC : IsCompact C)
    (hC_ne : (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C).Nonempty)
    (hα : IsRBVerticallyContractive α) :
    ∃! φ : endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C,
      generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right φ = φ := by
  let : CompleteSpace (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :=
    completeSpace_endpointInterpSpaceIn _ _ _ _ hC.isClosed
  let : Nonempty (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :=
    hC_ne.coe_sort
  have hc := contractingWith_generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right hα
  exact ⟨generalFIFFixedPt hp hL hF_maps hF_cont hF_lip hF_left hF_right hC hC_ne hα,
    ContractingWith.fixedPoint_isFixedPt hc,
    fun _ hfix ↦ ContractingWith.fixedPoint_unique hc hfix⟩

end GeneralRBEndo

section GeneralFIF

variable {N : ℕ} [NeZero N] {p y : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
  {L Linv : Fin N → ℝ → ℝ} {F : Fin N → ℝ → ℝ → ℝ} {C : Set ℝ}
  (hp : StrictMono p) (hC : IsCompact C)
  (hC_ne : (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C).Nonempty)
  (hL : IsHorizontalHomeoFamily p L Linv) (hα : IsRBVerticallyContractive α)
  (hF_maps : ∀ i : Fin N, ∀ x ∈ Set.Icc (p 0) (p (Fin.last N)), ∀ z ∈ C, F i x z ∈ C)
  (hF_cont : ∀ i : Fin N, ∀ z ∈ C,
    ContinuousOn (fun x ↦ F i x z) (Set.Icc (p 0) (p (Fin.last N))))
  (hF_lip : ∀ i : Fin N, ∀ x ∈ Set.Icc (p 0) (p (Fin.last N)), ∀ u ∈ C, ∀ v ∈ C,
    |F i x u - F i x v| ≤ |α i| * |u - v|)
  (hF_left : ∀ i : Fin N, F i (p 0) (y 0) = y i.castSucc)
  (hF_right : ∀ i : Fin N, F i (p (Fin.last N)) (y (Fin.last N)) = y i.succ)

/-- Unique nonlinear fractal interpolation function $\phi^\alpha \in C([p_0, p_N], \mathbb{R})$
taking values in $C$ for the general Read–Bajraktarević scheme. -/
@[expose] noncomputable def generalFIFMap : C(Set.Icc (p 0) (p (Fin.last N)), ℝ) :=
  (generalFIFFixedPt hp hL hF_maps hF_cont hF_lip hF_left hF_right hC hC_ne hα).1

/-- Unique nonlinear fractal interpolation function $\phi^\alpha : \mathbb{R} \to \mathbb{R}$,
clamped to $[p_0, p_N]$. -/
@[expose] noncomputable def generalFIF (x : ℝ) : ℝ :=
  generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right
    (clampIcc (hp.monotone (Fin.zero_le _)) x)

lemma generalFIF_def (x : ℝ) :
    generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x =
      generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right
        (clampIcc (hp.monotone (Fin.zero_le _)) x) := rfl

@[simp, grind =]
lemma generalFIFMap_apply (x : Set.Icc (p 0) (p (Fin.last N))) :
    generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x =
      generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x.1 :=
  congrArg (generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right)
    (clampIcc_of_mem (hp.monotone (Fin.zero_le _)) x.2).symm

lemma generalFIFMap_mem_endpointInterpSpaceIn :
    generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right ∈
      endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C :=
  (generalFIFFixedPt hp hL hF_maps hF_cont hF_lip hF_left hF_right hC hC_ne hα).2

lemma generalFIFMap_mem_endpointInterpSpace :
    generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right ∈
      endpointInterpSpace (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) :=
  (generalFIFMap_mem_endpointInterpSpaceIn hp hC hC_ne hL hα
    hF_maps hF_cont hF_lip hF_left hF_right).1

/-- `generalFIF` takes values in the compact target subset $C$. -/
theorem generalFIF_mem_C (x : ℝ) :
    generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x ∈ C :=
  (generalFIFMap_mem_endpointInterpSpaceIn hp hC hC_ne hL hα
    hF_maps hF_cont hF_lip hF_left hF_right).2 _

/-- Global continuity of `generalFIF` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_generalFIF :
    Continuous (generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right) :=
  (generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right).continuous.comp
    (continuous_clampIcc (hp.monotone (Fin.zero_le _)))

/-- Subinterval functional equation
$\phi^\alpha(x) = F_i(\mathcal{L}_i^{-1}(x), \phi^\alpha(\mathcal{L}_i^{-1}(x)))$ for
$x \in [p_i, p_{i+1}]$. -/
theorem generalFIF_eq_on_Icc (i : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x =
      F i (Linv i x)
        (generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right (Linv i x)) := by
  have hx_dom : x ∈ Set.Icc (p 0) (p (Fin.last N)) :=
    Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _)) hx
  let : CompleteSpace (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :=
    completeSpace_endpointInterpSpaceIn _ _ _ _ hC.isClosed
  let : Nonempty (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :=
    hC_ne.coe_sort
  have hfix : generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right
      (generalFIFFixedPt hp hL hF_maps hF_cont hF_lip hF_left hF_right hC hC_ne hα) =
      generalFIFFixedPt hp hL hF_maps hF_cont hF_lip hF_left hF_right hC hC_ne hα :=
    ContractingWith.fixedPoint_isFixedPt
      (contractingWith_generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right hα)
  have hval := congrArg
    (fun g : endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C ↦
      g.1 ⟨x, hx_dom⟩) hfix
  rw [generalRBEndo_apply_of_mem hp hL hF_maps hF_cont hF_lip hF_left hF_right _ hx] at hval
  change F i (Linv i x)
    (generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right
      ⟨Linv i x, hL.mapsTo_Linv i hx⟩) =
    generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right ⟨x, hx_dom⟩ at hval
  simpa only [generalFIFMap_apply] using hval.symm

/-- Domain functional equation $\phi^\alpha(\mathcal{L}_i(t)) = F_i(t, \phi^\alpha(t))$ for
$t \in [p_0, p_N]$. -/
theorem generalFIF_L_eq (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc (p 0) (p (Fin.last N))) :
    generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right (L i t) =
      F i t (generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right t) := by
  rw [generalFIF_eq_on_Icc hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right i
      (hL.mapsTo_L i ht),
    hL.leftInvOn i ht]

/-- Node interpolation: `generalFIF` satisfies $\phi^\alpha(p_k) = y_k$ for all
$k \in \mathrm{Fin}\,(N + 1)$. -/
@[simp]
theorem generalFIF_node (k : Fin (N + 1)) :
    generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right (p k) = y k := by
  have hmem_space := generalFIFMap_mem_endpointInterpSpace hp hC hC_ne hL hα
    hF_maps hF_cont hF_lip hF_left hF_right
  have hab : p 0 ≤ p (Fin.last N) := hp.monotone (Fin.zero_le _)
  have h0 : generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right (p 0) = y 0 := by
    rw [← generalFIFMap_apply hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right
      ⟨p 0, left_mem_Icc.mpr hab⟩]
    exact hmem_space.1 _
  have hN : generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right
      (p (Fin.last N)) = y (Fin.last N) := by
    rw [← generalFIFMap_apply hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right
      ⟨p (Fin.last N), right_mem_Icc.mpr hab⟩]
    exact hmem_space.2 _
  refine k.lastCases ?_ fun i ↦ ?_
  · let iLast : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
    have hi_succ : iLast.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
    have hmem : p (Fin.last N) ∈ Set.Icc (p iLast.castSucc) (p iLast.succ) := by
      rw [← hi_succ]
      exact ⟨(hp iLast.castSucc_lt_succ).le, le_rfl⟩
    rw [generalFIF_eq_on_Icc hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right iLast hmem,
      ← hi_succ, hL.inv_right hp iLast, hi_succ, hN]
    exact (hF_right iLast).trans (congrArg y hi_succ)
  · rw [generalFIF_eq_on_Icc hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right i
        ⟨le_rfl, (hp i.castSucc_lt_succ).le⟩,
      hL.inv_left hp i, h0, hF_left i]

/-- Uniqueness of `generalFIF` on $[p_0, p_N]$ among functions continuous on $[p_0, p_N]$,
taking values in $C$, matching $y_0, y_N$ at the endpoints, and satisfying the subinterval
functional equations. -/
theorem eqOn_generalFIF_of_functional_eq {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (p 0) (p (Fin.last N))))
    (hφ_mem : ∀ x ∈ Set.Icc (p 0) (p (Fin.last N)), φ x ∈ C)
    (h0 : φ (p 0) = y 0) (hN : φ (p (Fin.last N)) = y (Fin.last N))
    (hfunc : ∀ i : Fin N, ∀ x ∈ Set.Icc (p i.castSucc) (p i.succ),
      φ x = F i (Linv i x) (φ (Linv i x))) :
    EqOn φ (generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right)
      (Set.Icc (p 0) (p (Fin.last N))) := by
  let φ_int : endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C :=
    ⟨⟨_, hφ.domRestrict⟩, ⟨fun _ ↦ h0, fun _ ↦ hN⟩, fun x ↦ hφ_mem x.1 x.2⟩
  have hfix : generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right φ_int = φ_int := by
    ext x
    have hx_u : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) :=
      (iUnion_Icc_eq_Icc hp.monotone).symm ▸ x.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx_u
    rw [generalRBEndo_apply_of_mem hp hL hF_maps hF_cont hF_lip hF_left hF_right φ_int hi]
    exact (hfunc i x.1 hi).symm
  let : CompleteSpace (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :=
    completeSpace_endpointInterpSpaceIn _ _ _ _ hC.isClosed
  let : Nonempty (endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C) :=
    hC_ne.coe_sort
  have heq : φ_int = generalFIFFixedPt hp hL hF_maps hF_cont hF_lip hF_left hF_right hC hC_ne hα :=
    ContractingWith.fixedPoint_unique
      (contractingWith_generalRBEndo hp hL hF_maps hF_cont hF_lip hF_left hF_right hα) hfix
  intro x hx
  have hval := congrArg
    (fun g : endpointInterpSpaceIn (p 0) (p (Fin.last N)) (y 0) (y (Fin.last N)) C ↦
      g.1 ⟨x, hx⟩) heq
  change φ x =
    generalFIFMap hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right ⟨x, hx⟩ at hval
  rwa [generalFIFMap_apply] at hval

/-- Planar graph $G(\phi^\alpha) := \{(x, \phi^\alpha(x)) \mid x \in [p_0, p_N]\}$ of
`generalFIF`. -/
@[expose] noncomputable def generalFIFGraph : Set (ℝ × ℝ) :=
  (fun x : ℝ ↦ (x, generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x)) ''
    Set.Icc (p 0) (p (Fin.last N))
lemma generalFIFGraph_def :
    generalFIFGraph hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right =
      (fun x : ℝ ↦ (x, generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x)) ''
        Set.Icc (p 0) (p (Fin.last N)) := rfl
@[simp, grind =]
lemma mem_generalFIFGraph_iff {u : ℝ × ℝ} :
    u ∈ generalFIFGraph hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right ↔
      ∃ x ∈ Set.Icc (p 0) (p (Fin.last N)),
        (x, generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x) = u :=
  mem_image _ _ _

/-- The planar graph of `generalFIF` lies inside $[p_0, p_N] \times C$. -/
theorem generalFIFGraph_subset :
    generalFIFGraph hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right ⊆
      Set.Icc (p 0) (p (Fin.last N)) ×ˢ C := by
  rintro u hu
  obtain ⟨x, hx, rfl⟩ :=
    (mem_generalFIFGraph_iff hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right).mp hu
  exact ⟨hx, generalFIF_mem_C hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right x⟩

/-- Self-referential graph invariance
$G(\phi^\alpha) = \bigcup_{i \in \mathrm{Fin}\,N} \lambda_i(G(\phi^\alpha))$. -/
theorem generalFIFGraph_eq_iUnion :
    (⋃ i : Fin N,
        generalIFSSkewMap L F i ''
          generalFIFGraph hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right) =
      generalFIFGraph hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right := by
  ext ⟨x, z⟩
  simp only [mem_iUnion, mem_image, generalFIFGraph_def, generalIFSSkewMap_apply, Prod.exists,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, _, ⟨t, ht, rfl, rfl⟩, rfl, rfl⟩
    have hmem : L i t ∈ Set.Icc (p 0) (p (Fin.last N)) :=
      Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
        (hL.mapsTo_L i ht)
    exact ⟨L i t, hmem, rfl,
      generalFIF_L_eq hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right i ht⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_Icc_eq_Icc hp.monotone).symm ▸ hx)
    refine ⟨i, Linv i x,
      generalFIF hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right (Linv i x),
      ⟨Linv i x, hL.mapsTo_Linv i hi, rfl, rfl⟩,
      hL.rightInvOn i hi, ?_⟩
    exact (generalFIF_eq_on_Icc hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right i hi).symm

end GeneralFIF

end GeneralReadBajraktarevic

section AlphaFractal

open Dynamics Filter Set
open scoped NNReal Topology

/-- Endpoint join condition `Dynamics.IsFIFEndpointJoined` for the $\alpha$-fractal vertical
perturbation $V_i(t) := f(S_i(t)) - \alpha_i \ss(t)$ when $\ss(p_0) = f(p_0)$ and
$\ss(p_N) = f(p_N)$. -/
theorem isFIFEndpointJoined_alphaFractal {N : ℕ} (p : Fin (N + 1) → ℝ) (α : Fin N → ℝ)
    {s f : ℝ → ℝ} (hp : StrictMono p) (h0 : s (p 0) = f (p 0))
    (hN : s (p (Fin.last N)) = f (p (Fin.last N))) :
    IsFIFEndpointJoined p (f ∘ p) α (fun i t ↦ f (fifSubMap p i t) - α i * s t) := by
  rw [isFIFEndpointJoined_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Function.comp_apply, fifSubMap_zero, h0]
    ring
  · simp only [Function.comp_apply, fifSubMap_last hp i, hN]
    ring

/-- Continuity of the vertical perturbation $V_i(t) := f(S_i(t)) - \alpha_i \ss(t)$ on
$[p_0, p_N]$. -/
lemma continuousOn_alphaFractalVertical {N : ℕ} {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {s f : ℝ → ℝ} (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N)))) (hp : StrictMono p) (i : Fin N) :
    ContinuousOn (fun t ↦ f (fifSubMap p i t) - α i * s t) (Set.Icc (p 0) (p (Fin.last N))) := by
  have hmaps : MapsTo (fifSubMap p i) (Set.Icc (p 0) (p (Fin.last N)))
      (Set.Icc (p 0) (p (Fin.last N))) := fun t ht ↦
    Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
      ((image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ ht)
  exact (hf.comp (continuous_fifSubMap p i).continuousOn hmaps).sub (continuousOn_const.mul hs)

section AlphaFractalTheory

variable {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {s f : ℝ → ℝ}
  (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
  (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
  (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
  (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))

/-- The $\alpha$-fractal interpolation function $f^\alpha = f_{\Delta, \ss}^\alpha : \mathbb{R} \to
\mathbb{R}$ associated with $f$, base function $\ss$, partition $p$, and scaling vector $\alpha$,
defined via `Dynamics.univariateFIF`. -/
@[expose] noncomputable def alphaFractalFun : ℝ → ℝ :=
  univariateFIF hp hα (continuousOn_alphaFractalVertical hs hf hp)
    (isFIFEndpointJoined_alphaFractal p α hp h0 hN)
lemma alphaFractalFun_def :
    alphaFractalFun hp hα hs hf h0 hN =
      univariateFIF hp hα (continuousOn_alphaFractalVertical hs hf hp)
        (isFIFEndpointJoined_alphaFractal p α hp h0 hN) := rfl

/-- Global continuity of `alphaFractalFun` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_alphaFractalFun : Continuous (alphaFractalFun hp hα hs hf h0 hN) :=
  continuous_univariateFIF hp hα (continuousOn_alphaFractalVertical hs hf hp)
    (isFIFEndpointJoined_alphaFractal p α hp h0 hN)

/-- Continuity of `alphaFractalFun` on $[p_0, p_N]$. -/
theorem continuousOn_alphaFractalFun :
    ContinuousOn (alphaFractalFun hp hα hs hf h0 hN) (Set.Icc (p 0) (p (Fin.last N))) :=
  (continuous_alphaFractalFun hp hα hs hf h0 hN).continuousOn

/-- Bundled $\alpha$-fractal interpolation function $f^\alpha \in C([p_0, p_N], \mathbb{R})$. -/
@[expose] noncomputable def alphaFractalMap : C(Set.Icc (p 0) (p (Fin.last N)), ℝ) :=
  ⟨(Set.Icc (p 0) (p (Fin.last N))).domRestrict (alphaFractalFun hp hα hs hf h0 hN),
    (continuousOn_alphaFractalFun hp hα hs hf h0 hN).domRestrict⟩
lemma alphaFractalMap_def :
    alphaFractalMap hp hα hs hf h0 hN =
      ⟨(Set.Icc (p 0) (p (Fin.last N))).domRestrict (alphaFractalFun hp hα hs hf h0 hN),
        (continuousOn_alphaFractalFun hp hα hs hf h0 hN).domRestrict⟩ := rfl
@[simp, grind =]
lemma alphaFractalMap_apply (x : Set.Icc (p 0) (p (Fin.last N))) :
    alphaFractalMap hp hα hs hf h0 hN x = alphaFractalFun hp hα hs hf h0 hN x.1 := rfl

/-- Node interpolation: $f^\alpha(p_k) = f(p_k)$ for all $k \in \mathrm{Fin}\,(N + 1)$. -/
@[simp]
theorem alphaFractalFun_node (k : Fin (N + 1)) :
    alphaFractalFun hp hα hs hf h0 hN (p k) = f (p k) :=
  univariateFIF_node hp hα (continuousOn_alphaFractalVertical hs hf hp)
    (isFIFEndpointJoined_alphaFractal p α hp h0 hN) k

/-- Membership of `alphaFractalMap` in $X_{f(p_0)}^{f(p_N)}$. -/
theorem alphaFractalMap_mem_endpointInterpSpace :
    alphaFractalMap hp hα hs hf h0 hN ∈
      endpointInterpSpace (p 0) (p (Fin.last N)) (f (p 0)) (f (p (Fin.last N))) :=
  ⟨fun _ ↦ alphaFractalFun_node hp hα hs hf h0 hN 0,
    fun _ ↦ alphaFractalFun_node hp hα hs hf h0 hN (Fin.last N)⟩

/-- Domain self-referential equation
$f^\alpha(S_i(t)) = \alpha_i f^\alpha(t) + f(S_i(t)) - \alpha_i \ss(t)$ for
$t \in [p_0, p_N]$. -/
theorem alphaFractalFun_fifSubMap_eq (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc (p 0) (p (Fin.last N))) :
    alphaFractalFun hp hα hs hf h0 hN (fifSubMap p i t) =
      α i * alphaFractalFun hp hα hs hf h0 hN t + f (fifSubMap p i t) - α i * s t := by
  rw [alphaFractalFun_def,
    univariateFIF_fifSubMap_eq hp hα (continuousOn_alphaFractalVertical hs hf hp)
      (isFIFEndpointJoined_alphaFractal p α hp h0 hN) i ht]
  ring

/-- Subinterval self-referential equation
$f^\alpha(x) = \alpha_i f^\alpha(S_i^{-1}(x)) + f(x) - \alpha_i \ss(S_i^{-1}(x))$ for
$x \in [p_i, p_{i+1}]$. -/
theorem alphaFractalFun_eq_on_Icc (i : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    alphaFractalFun hp hα hs hf h0 hN x =
      α i * alphaFractalFun hp hα hs hf h0 hN (fifSubInvMap p i x) +
        f x - α i * s (fifSubInvMap p i x) := by
  rw [alphaFractalFun_def,
    univariateFIF_eq_on_Icc hp hα (continuousOn_alphaFractalVertical hs hf hp)
      (isFIFEndpointJoined_alphaFractal p α hp h0 hN) i hx,
    fifSubMap_fifSubInvMap hp i x]
  ring

/-- Characterization of `alphaFractalFun` on $[p_0, p_N]$ among functions
continuous on $[p_0, p_N]$ via the self-referential functional equation on $[p_0, p_N]$. -/
theorem eqOn_alphaFractalFun_iff {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (p 0) (p (Fin.last N)))) :
    EqOn φ (alphaFractalFun hp hα hs hf h0 hN) (Set.Icc (p 0) (p (Fin.last N))) ↔
      ∀ i : Fin N, ∀ t ∈ Set.Icc (p 0) (p (Fin.last N)),
        φ (fifSubMap p i t) = α i * φ t + f (fifSubMap p i t) - α i * s t := by
  rw [alphaFractalFun_def,
    eqOn_univariateFIF_iff hp hα (continuousOn_alphaFractalVertical hs hf hp)
      (isFIFEndpointJoined_alphaFractal p α hp h0 hN) hφ]
  refine forall₂_congr fun i t ↦ forall_congr' fun _ ↦ ?_
  ring_nf

/-- Subinterval characterization of `alphaFractalFun` on $[p_0, p_N]$ among
functions continuous on $[p_0, p_N]$. -/
theorem eqOn_alphaFractalFun_iff_Icc {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (p 0) (p (Fin.last N)))) :
    EqOn φ (alphaFractalFun hp hα hs hf h0 hN) (Set.Icc (p 0) (p (Fin.last N))) ↔
      ∀ i : Fin N, ∀ x ∈ Set.Icc (p i.castSucc) (p i.succ),
        φ x = α i * φ (fifSubInvMap p i x) + f x - α i * s (fifSubInvMap p i x) := by
  rw [eqOn_alphaFractalFun_iff hp hα hs hf h0 hN hφ]
  refine ⟨fun h i x hx ↦ ?_, fun h i t ht ↦ ?_⟩
  · have hi := h i (fifSubInvMap p i x) (fifSubInvMap_mem_Icc hp i hx)
    rwa [fifSubMap_fifSubInvMap hp i x] at hi
  · have hmem : fifSubMap p i t ∈ Set.Icc (p i.castSucc) (p i.succ) :=
      (image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ ht
    have hi := h i (fifSubMap p i t) hmem
    rwa [fifSubInvMap_fifSubMap hp i t] at hi

/-- Planar graph $G(f^\alpha) := \{(x, f^\alpha(x)) \mid x \in [p_0, p_N]\}$ of
`alphaFractalFun`. -/
@[expose] noncomputable def alphaFractalGraph : Set (ℝ × ℝ) :=
  univariateFIFGraph hp hα (continuousOn_alphaFractalVertical hs hf hp)
    (isFIFEndpointJoined_alphaFractal p α hp h0 hN)

lemma alphaFractalGraph_def :
    alphaFractalGraph hp hα hs hf h0 hN =
      univariateFIFGraph hp hα (continuousOn_alphaFractalVertical hs hf hp)
        (isFIFEndpointJoined_alphaFractal p α hp h0 hN) := rfl

@[simp, grind =]
lemma mem_alphaFractalGraph_iff {u : ℝ × ℝ} :
    u ∈ alphaFractalGraph hp hα hs hf h0 hN ↔
      ∃ x ∈ Set.Icc (p 0) (p (Fin.last N)),
        (x, alphaFractalFun hp hα hs hf h0 hN x) = u := by
  rw [alphaFractalGraph_def, mem_univariateFIFGraph_iff]
  rfl

/-- Self-referential planar graph invariance
$G(f^\alpha) = \bigcup_{i \in \mathrm{Fin}\,N} w_i(G(f^\alpha))$ for
$w_i(x, z) = (S_i(x), \alpha_i z + f(S_i(x)) - \alpha_i \ss(x))$. -/
theorem alphaFractalGraph_eq_iUnion :
    (⋃ i : Fin N,
        rbSkewMap (fifSubMap p i) (α i) (fun t ↦ f (fifSubMap p i t) - α i * s t) ''
          alphaFractalGraph hp hα hs hf h0 hN) =
      alphaFractalGraph hp hα hs hf h0 hN :=
  iUnion_rbSkewMap_univariateFIFGraph_eq hp hα (continuousOn_alphaFractalVertical hs hf hp)
    (isFIFEndpointJoined_alphaFractal p α hp h0 hN)

/-- Uniform approximation error bound
$\|f^\alpha - f\|_\infty \le \frac{|\alpha|_\infty}{1 - |\alpha|_\infty} \|f - \ss\|_\infty$
(Theorem 3.1, cf. Eq. (17)). -/
theorem norm_alphaFractalMap_sub_le :
    ‖alphaFractalMap hp hα hs hf h0 hN - ⟨_, hf.domRestrict⟩‖ ≤
      (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
        ‖(⟨_, hf.domRestrict⟩ : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
          ⟨_, hs.domRestrict⟩‖ := by
  let fC : C(Set.Icc (p 0) (p (Fin.last N)), ℝ) := ⟨_, hf.domRestrict⟩
  let sC : C(Set.Icc (p 0) (p (Fin.last N)), ℝ) := ⟨_, hs.domRestrict⟩
  let fαC := alphaFractalMap hp hα hs hf h0 hN
  let M : ℝ := (rbMaxScale α : ℝ)
  have hM_nonneg : 0 ≤ M := (rbMaxScale α).coe_nonneg
  have hM_lt : M < 1 := rbMaxScale_lt_one hα
  have h1M_pos : 0 < 1 - M := sub_pos.mpr hM_lt
  have hpt : ∀ x : Set.Icc (p 0) (p (Fin.last N)),
      ‖(fαC - fC) x‖ ≤ M * (‖fαC - fC‖ + ‖fC - sC‖) := by
    intro x
    have hx_u : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) :=
      (iUnion_Icc_eq_Icc hp.monotone).symm ▸ x.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx_u
    let t : Set.Icc (p 0) (p (Fin.last N)) := ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hi⟩
    have hself := alphaFractalFun_eq_on_Icc hp hα hs hf h0 hN i hi
    have hsub : alphaFractalFun hp hα hs hf h0 hN x.1 - f x.1 =
        α i * ((alphaFractalFun hp hα hs hf h0 hN t.1 - f t.1) + (f t.1 - s t.1)) := by
      rw [hself]
      ring
    have hnorm1 : ‖(fαC - fC) t‖ ≤ ‖fαC - fC‖ := (fαC - fC).norm_coe_le_norm t
    have hnorm2 : ‖(fC - sC) t‖ ≤ ‖fC - sC‖ := (fC - sC).norm_coe_le_norm t
    rw [Real.norm_eq_abs] at hnorm1 hnorm2 ⊢
    change |alphaFractalFun hp hα hs hf h0 hN x.1 - f x.1| ≤ M * (‖fαC - fC‖ + ‖fC - sC‖)
    rw [hsub, abs_mul]
    have habs_tri : |(alphaFractalFun hp hα hs hf h0 hN t.1 - f t.1) + (f t.1 - s t.1)| ≤
        ‖fαC - fC‖ + ‖fC - sC‖ :=
      (abs_add_le _ _).trans (add_le_add hnorm1 hnorm2)
    exact (mul_le_mul_of_nonneg_left habs_tri (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (abs_le_rbMaxScale α i) (by positivity))
  have hnorm_le : ‖fαC - fC‖ ≤ M * (‖fαC - fC‖ + ‖fC - sC‖) :=
    (ContinuousMap.norm_le (fαC - fC) (by positivity)).mpr hpt
  have hmul : (1 - M) * ‖fαC - fC‖ ≤ M * ‖fC - sC‖ := by linarith
  calc ‖fαC - fC‖ = (1 - M) * ‖fαC - fC‖ / (1 - M) := by
        rw [mul_div_cancel_left₀ _ h1M_pos.ne']
    _ ≤ (M * ‖fC - sC‖) / (1 - M) :=
        div_le_div_of_nonneg_right hmul h1M_pos.le
    _ = M / (1 - M) * ‖fC - sC‖ := by ring

/-- Pointwise uniform error bound
$|f^\alpha(x) - f(x)| \le \frac{|\alpha|_\infty}{1 - |\alpha|_\infty} \|f - \ss\|_\infty$
for all $x \in [p_0, p_N]$. -/
theorem abs_alphaFractalFun_sub_le {x : ℝ} (hx : x ∈ Set.Icc (p 0) (p (Fin.last N))) :
    |alphaFractalFun hp hα hs hf h0 hN x - f x| ≤
      (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
        ‖(⟨_, hf.domRestrict⟩ : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
          ⟨_, hs.domRestrict⟩‖ := by
  have hpt : |alphaFractalFun hp hα hs hf h0 hN x - f x| ≤
      ‖alphaFractalMap hp hα hs hf h0 hN - ⟨_, hf.domRestrict⟩‖ := by
    simpa [Real.norm_eq_abs] using
      (alphaFractalMap hp hα hs hf h0 hN - ⟨_, hf.domRestrict⟩).norm_coe_le_norm ⟨x, hx⟩
  exact hpt.trans (norm_alphaFractalMap_sub_le hp hα hs hf h0 hN)

end AlphaFractalTheory

/-- Uniform convergence $f^\alpha \to f$ in $C([p_0, p_N], \mathbb{R})$ as
$|\alpha|_\infty \to 0$ for fixed partition $p$ and base function $\ss$
(Theorem 3.1). -/
theorem tendsto_alphaFractalMap_of_maxScale_tendsto_zero {ι : Type*} {l : Filter ι}
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} {α : ι → Fin N → ℝ}
    {s f : ℝ → ℝ} (hp : StrictMono p) (hα : ∀ n, IsRBVerticallyContractive (α n))
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    (htend : Tendsto (fun n ↦ (rbMaxScale (α n) : ℝ)) l (𝓝 0)) :
    Tendsto (fun n ↦ alphaFractalMap hp (hα n) hs hf h0 hN) l (𝓝 ⟨_, hf.domRestrict⟩) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := ‖(⟨_, hf.domRestrict⟩ : C(Set.Icc (p 0) (p (Fin.last N)), ℝ)) -
    ⟨_, hs.domRestrict⟩‖
  have hbound : Tendsto (fun n ↦ (rbMaxScale (α n) : ℝ) / (1 - (rbMaxScale (α n) : ℝ)) * C)
      l (𝓝 0) := by
    have hden : Tendsto (fun n ↦ 1 - (rbMaxScale (α n) : ℝ)) l (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub htend
    have hdiv : Tendsto (fun n ↦ (rbMaxScale (α n) : ℝ) / (1 - (rbMaxScale (α n) : ℝ)))
        l (𝓝 (0 / (1 - 0))) := htend.div hden (by norm_num)
    simpa using hdiv.mul_const C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_alphaFractalMap_sub_le hp (hα n) hs hf h0 hN)

/-- Pointwise uniform convergence `TendstoUniformlyOn` of `alphaFractalFun` to
$f$ on $[p_0, p_N]$ as $|\alpha|_\infty \to 0$. -/
theorem tendstoUniformlyOn_alphaFractalFun_of_maxScale_tendsto_zero {ι : Type*} {l : Filter ι}
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} {α : ι → Fin N → ℝ}
    {s f : ℝ → ℝ} (hp : StrictMono p) (hα : ∀ n, IsRBVerticallyContractive (α n))
    (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last N))))
    (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last N))))
    (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last N)) = f (p (Fin.last N)))
    (htend : Tendsto (fun n ↦ (rbMaxScale (α n) : ℝ)) l (𝓝 0)) :
    TendstoUniformlyOn (fun n ↦ alphaFractalFun hp (hα n) hs hf h0 hN) f l
      (Set.Icc (p 0) (p (Fin.last N))) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim := (Metric.tendsto_nhds.mp
    (tendsto_alphaFractalMap_of_maxScale_tendsto_zero hp hα hs hf h0 hN htend)) ε hε
  refine hlim.mono fun n hn x hx ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]
  have hpt : |alphaFractalFun hp (hα n) hs hf h0 hN x - f x| ≤
      dist (alphaFractalMap hp (hα n) hs hf h0 hN) ⟨_, hf.domRestrict⟩ := by
    simpa [Real.dist_eq] using
      ContinuousMap.dist_apply_le_dist (f := alphaFractalMap hp (hα n) hs hf h0 hN)
        (g := ⟨_, hf.domRestrict⟩) ⟨x, hx⟩
  exact hpt.trans_lt hn

end AlphaFractal

section Witnesses

open Dynamics Set

private def witnessNodes : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

private lemma strictMono_witnessNodes : StrictMono witnessNodes := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [witnessNodes]; norm_num at *

private noncomputable def witnessScales : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 3
  | ⟨1, _⟩ => -(1 / 4)
  | ⟨2, _⟩ => 1 / 3

private lemma isRBVerticallyContractive_witnessScales :
    IsRBVerticallyContractive witnessScales := by
  intro i
  fin_cases i <;> norm_num [witnessScales]

/-- Non-degenerate 3-subinterval witness ($N = 3$, $[0, 3]$) verifying joint consistency of
`alphaFractalFun`, node interpolation, and the uniform error bound with
$\ss(x) = x \ne f(x) = x(4 - x)$. -/
theorem exists_nondegenerate_alphaFractal_witness :
    ∃ (p : Fin 4 → ℝ) (α : Fin 3 → ℝ) (s f : ℝ → ℝ)
      (hp : StrictMono p) (hα : IsRBVerticallyContractive α)
      (hs : ContinuousOn s (Set.Icc (p 0) (p (Fin.last 3))))
      (hf : ContinuousOn f (Set.Icc (p 0) (p (Fin.last 3))))
      (h0 : s (p 0) = f (p 0)) (hN : s (p (Fin.last 3)) = f (p (Fin.last 3))),
      s 1 ≠ f 1 ∧
      alphaFractalFun hp hα hs hf h0 hN (p 1) = f (p 1) ∧
      ‖alphaFractalMap hp hα hs hf h0 hN - ⟨_, hf.domRestrict⟩‖ ≤
        (rbMaxScale α : ℝ) / (1 - (rbMaxScale α : ℝ)) *
          ‖(⟨_, hf.domRestrict⟩ : C(Set.Icc (p 0) (p (Fin.last 3)), ℝ)) -
            ⟨_, hs.domRestrict⟩‖ := by
  let s : ℝ → ℝ := fun x ↦ x
  let f : ℝ → ℝ := fun x ↦ x * (4 - x)
  have hs : ContinuousOn s (Set.Icc (witnessNodes 0) (witnessNodes (Fin.last 3))) := by fun_prop
  have hf : ContinuousOn f (Set.Icc (witnessNodes 0) (witnessNodes (Fin.last 3))) := by fun_prop
  have h0 : s (witnessNodes 0) = f (witnessNodes 0) := by norm_num [witnessNodes, s, f]
  have hN : s (witnessNodes (Fin.last 3)) = f (witnessNodes (Fin.last 3)) := by
    norm_num [witnessNodes, Fin.last, s, f]
  refine ⟨witnessNodes, witnessScales, s, f, strictMono_witnessNodes,
    isRBVerticallyContractive_witnessScales, hs, hf, h0, hN, ?_, ?_, ?_⟩
  · norm_num [s, f]
  · exact alphaFractalFun_node strictMono_witnessNodes isRBVerticallyContractive_witnessScales
      hs hf h0 hN 1
  · exact norm_alphaFractalMap_sub_le strictMono_witnessNodes
      isRBVerticallyContractive_witnessScales hs hf h0 hN

/-- Negative witness: when $\ss(p_0) \ne f(p_0)$, the endpoint join condition
`Dynamics.IsFIFEndpointJoined` for the $\alpha$-fractal vertical perturbation fails. -/
theorem not_isFIFEndpointJoined_alphaFractal_of_endpoint_mismatch :
    ¬ IsFIFEndpointJoined (fun k : Fin 4 ↦ (k : ℝ))
        ((fun x : ℝ ↦ x ^ 2) ∘ fun k : Fin 4 ↦ (k : ℝ))
        (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
        (fun i t ↦ (fifSubMap (fun k : Fin 4 ↦ (k : ℝ)) i t) ^ 2 - (1 / 3 : ℝ) * (t + 1)) := by
  intro hjoin
  have hleft := hjoin.left_eq 0
  rw [fifSubMap_zero] at hleft
  norm_num at hleft

private noncomputable def nonlinNodes : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 3
  | ⟨2, _⟩ => 2 / 3
  | ⟨3, _⟩ => 1

private lemma strictMono_nonlinNodes : StrictMono nonlinNodes := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [nonlinNodes] <;> norm_num at *

private noncomputable def quadL (i : Fin 3) (t : ℝ) : ℝ :=
  nonlinNodes i.castSucc + (nonlinNodes i.succ - nonlinNodes i.castSucc) * t ^ 2

private noncomputable def quadLinv (i : Fin 3) (x : ℝ) : ℝ :=
  Real.sqrt ((x - nonlinNodes i.castSucc) / (nonlinNodes i.succ - nonlinNodes i.castSucc))

private lemma isHorizontalHomeoFamily_quad :
    IsHorizontalHomeoFamily nonlinNodes quadL quadLinv where
  continuousOn_L i := by
    unfold quadL
    fun_prop
  continuousOn_Linv i := by
    unfold quadLinv
    fun_prop
  mapsTo_L i t ht := by
    have hp0 : nonlinNodes 0 = 0 := rfl
    have hp3 : nonlinNodes (Fin.last 3) = 1 := rfl
    rw [hp0, hp3] at ht
    have hgap : 0 ≤ nonlinNodes i.succ - nonlinNodes i.castSucc :=
      sub_nonneg.mpr (strictMono_nonlinNodes i.castSucc_lt_succ).le
    have ht2_ge : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    refine ⟨?_, ?_⟩
    · dsimp [quadL]
      nlinarith
    · dsimp [quadL]
      nlinarith
  mapsTo_Linv i x hx := by
    have hp0 : nonlinNodes 0 = 0 := rfl
    have hp3 : nonlinNodes (Fin.last 3) = 1 := rfl
    rw [hp0, hp3]
    have hgap : 0 < nonlinNodes i.succ - nonlinNodes i.castSucc :=
      sub_pos.mpr (strictMono_nonlinNodes i.castSucc_lt_succ)
    have hq_ge : 0 ≤ (x - nonlinNodes i.castSucc) / (nonlinNodes i.succ - nonlinNodes i.castSucc) :=
      div_nonneg (sub_nonneg.mpr hx.1) hgap.le
    have hq_le : (x - nonlinNodes i.castSucc) / (nonlinNodes i.succ - nonlinNodes i.castSucc) ≤ 1 :=
      (div_le_one hgap).mpr (sub_le_sub_right hx.2 _)
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    exact (Real.sqrt_le_sqrt hq_le).trans_eq Real.sqrt_one
  leftInvOn i t ht := by
    have hp0 : nonlinNodes 0 = 0 := rfl
    have hp3 : nonlinNodes (Fin.last 3) = 1 := rfl
    rw [hp0, hp3] at ht
    have hne : nonlinNodes i.succ - nonlinNodes i.castSucc ≠ 0 :=
      (sub_pos.mpr (strictMono_nonlinNodes i.castSucc_lt_succ)).ne'
    dsimp [quadL, quadLinv]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
    exact Real.sqrt_sq ht.1
  rightInvOn i x hx := by
    have hgap : 0 < nonlinNodes i.succ - nonlinNodes i.castSucc :=
      sub_pos.mpr (strictMono_nonlinNodes i.castSucc_lt_succ)
    have hq_ge : 0 ≤ (x - nonlinNodes i.castSucc) / (nonlinNodes i.succ - nonlinNodes i.castSucc) :=
      div_nonneg (sub_nonneg.mpr hx.1) hgap.le
    dsimp [quadL, quadLinv]
    rw [Real.sq_sqrt hq_ge, mul_div_cancel₀ _ hgap.ne', add_sub_cancel]
  map_left i := by
    have hp0 : nonlinNodes 0 = 0 := rfl
    dsimp [quadL]
    rw [hp0]
    ring
  map_right i := by
    have hp3 : nonlinNodes 3 = 1 := rfl
    dsimp [quadL, Fin.last]
    rw [hp3]
    ring

private noncomputable def nonlinY : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 1 / 2

private noncomputable def nonlinF (i : Fin 3) (x z : ℝ) : ℝ :=
  nonlinY i.castSucc + (nonlinY i.succ - nonlinY i.castSucc) * x +
    (1 / 4 : ℝ) * (z - (nonlinY 0 + (nonlinY (Fin.last 3) - nonlinY 0) * x))

/-- Non-degenerate nonlinear FIF witness ($N = 3$, $[0, 1]$, compact target $C = [-2, 2]$)
with non-affine quadratic horizontal homeomorphisms $\mathcal{L}_i(t) = p_i + (p_{i+1} - p_i)t^2$,
verifying `generalFIFGraph_eq_iUnion` and `L 0 (1 / 2) ≠ fifSubMap p 0 (1 / 2)`. -/
theorem exists_nondegenerate_generalFIF_witness :
    ∃ (p y : Fin 4 → ℝ) (α : Fin 3 → ℝ) (L Linv : Fin 3 → ℝ → ℝ)
      (F : Fin 3 → ℝ → ℝ → ℝ) (C : Set ℝ)
      (hp : StrictMono p) (hC : IsCompact C)
      (hC_ne : (endpointInterpSpaceIn (p 0) (p (Fin.last 3)) (y 0) (y (Fin.last 3)) C).Nonempty)
      (hL : IsHorizontalHomeoFamily p L Linv) (hα : IsRBVerticallyContractive α)
      (hF_maps : ∀ i : Fin 3, ∀ x ∈ Set.Icc (p 0) (p (Fin.last 3)), ∀ z ∈ C, F i x z ∈ C)
      (hF_cont : ∀ i : Fin 3, ∀ z ∈ C,
        ContinuousOn (fun x ↦ F i x z) (Set.Icc (p 0) (p (Fin.last 3))))
      (hF_lip : ∀ i : Fin 3, ∀ x ∈ Set.Icc (p 0) (p (Fin.last 3)), ∀ u ∈ C, ∀ v ∈ C,
        |F i x u - F i x v| ≤ |α i| * |u - v|)
      (hF_left : ∀ i : Fin 3, F i (p 0) (y 0) = y i.castSucc)
      (hF_right : ∀ i : Fin 3, F i (p (Fin.last 3)) (y (Fin.last 3)) = y i.succ),
      L 0 (1 / 2) ≠ fifSubMap p 0 (1 / 2) ∧
      (⋃ i : Fin 3, generalIFSSkewMap L F i ''
        generalFIFGraph hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right) =
        generalFIFGraph hp hC hC_ne hL hα hF_maps hF_cont hF_lip hF_left hF_right := by
  let α : Fin 3 → ℝ := fun _ ↦ 1 / 4
  let C : Set ℝ := Set.Icc (-2) 2
  have hp0 : nonlinNodes 0 = 0 := rfl
  have hp3 : nonlinNodes (Fin.last 3) = 1 := rfl
  have hC : IsCompact C := isCompact_Icc
  have hC_ne :
      (endpointInterpSpaceIn (nonlinNodes 0) (nonlinNodes (Fin.last 3))
        (nonlinY 0) (nonlinY (Fin.last 3)) C).Nonempty := by
    refine nonempty_endpointInterpSpaceIn_of_convex ?_ (convex_Icc (-2) 2) ?_ ?_
    · rw [hp0, hp3]; norm_num
    · change nonlinY 0 ∈ Set.Icc (-2 : ℝ) 2
      norm_num [nonlinY]
    · change nonlinY (Fin.last 3) ∈ Set.Icc (-2 : ℝ) 2
      norm_num [nonlinY, Fin.last]
  have hα : IsRBVerticallyContractive α := fun _ ↦ by norm_num [α]
  have hF_maps : ∀ i : Fin 3, ∀ x ∈ Set.Icc (nonlinNodes 0) (nonlinNodes (Fin.last 3)),
      ∀ z ∈ C, nonlinF i x z ∈ C := by
    intro i x hx z hz
    rw [hp0, hp3] at hx
    have hy0 : nonlinY 0 = 0 := rfl
    have hy3 : nonlinY 3 = 1 / 2 := rfl
    have hy_lo : -1 ≤ nonlinY i.castSucc ∧ nonlinY i.castSucc ≤ 1 := by
      fin_cases i <;> norm_num [nonlinY]
    have hy_hi : -1 ≤ nonlinY i.succ ∧ nonlinY i.succ ≤ 1 := by
      fin_cases i <;> norm_num [nonlinY]
    dsimp [nonlinF, Fin.last]
    rw [hy0, hy3]
    have hbase_lo : 0 ≤ (1 / 2 - (0 : ℝ)) * x := by nlinarith [hx.1]
    have hbase_hi : (1 / 2 - (0 : ℝ)) * x ≤ 1 / 2 := by nlinarith [hx.2]
    have hlin_lo : -1 ≤ nonlinY i.castSucc + (nonlinY i.succ - nonlinY i.castSucc) * x := by
      nlinarith [hx.1, hx.2, hy_lo.1, hy_hi.1]
    have hlin_hi : nonlinY i.castSucc + (nonlinY i.succ - nonlinY i.castSucc) * x ≤ 1 := by
      nlinarith [hx.1, hx.2, hy_lo.2, hy_hi.2]
    refine ⟨?_, ?_⟩ <;> nlinarith [hz.1, hz.2]
  have hF_cont : ∀ i : Fin 3, ∀ z ∈ C,
      ContinuousOn (fun x ↦ nonlinF i x z)
        (Set.Icc (nonlinNodes 0) (nonlinNodes (Fin.last 3))) := by
    intro i z _
    unfold nonlinF
    fun_prop
  have hF_lip : ∀ i : Fin 3, ∀ x ∈ Set.Icc (nonlinNodes 0) (nonlinNodes (Fin.last 3)),
      ∀ u ∈ C, ∀ v ∈ C, |nonlinF i x u - nonlinF i x v| ≤ |α i| * |u - v| := by
    intro i x _ u _ v _
    have hsub : nonlinF i x u - nonlinF i x v = (1 / 4 : ℝ) * (u - v) := by
      dsimp [nonlinF]
      ring
    rw [hsub, abs_mul]
  have hF_left : ∀ i : Fin 3, nonlinF i (nonlinNodes 0) (nonlinY 0) = nonlinY i.castSucc := by
    intro i
    dsimp [nonlinF]
    rw [hp0]
    ring
  have hF_right : ∀ i : Fin 3,
      nonlinF i (nonlinNodes (Fin.last 3)) (nonlinY (Fin.last 3)) = nonlinY i.succ := by
    intro i
    have hp3' : nonlinNodes 3 = 1 := rfl
    dsimp [nonlinF, Fin.last]
    rw [hp3']
    ring
  refine ⟨nonlinNodes, nonlinY, α, quadL, quadLinv, nonlinF, C,
    strictMono_nonlinNodes, hC, hC_ne, isHorizontalHomeoFamily_quad, hα,
    hF_maps, hF_cont, hF_lip, hF_left, hF_right, ?_, ?_⟩
  · dsimp only [quadL]
    rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply]
    norm_num [nonlinNodes, Fin.last]
  · exact generalFIFGraph_eq_iUnion strictMono_nonlinNodes hC hC_ne
      isHorizontalHomeoFamily_quad hα hF_maps hF_cont hF_lip hF_left hF_right

end Witnesses

end Papers.arxiv_2505_06229
