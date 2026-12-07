module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Sun, Alex Markham, Pratik Misra,
   Carsten Marr, "Addressing pitfalls in implicit unobserved confounding synthesis using
   explicit block hierarchical ancestral sampling", arXiv:2503.09194 (v2),
   https://arxiv.org/abs/2503.09194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09194.CausalGraphSemantics
public import TauCeti.Probability.Distributions.Wishart.Nonsingular
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import PaperLib.Statistics.Causal.AncestralGraph
public import PaperLib.Statistics.Causal.DSeparation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Block-Hierarchical Unobserved Confounding Synthesis and Ancestral Transformation

This module formalizes Section 4 of `arXiv:2503.09194v2` under standard Lean axioms (re-exporting
Appendices A–C from `Papers.arxiv_2503_09194.CausalGraphSemantics`):

- Block-hierarchical DAG synthesis & acyclicity (`blockHierarchicalDigraph`,
  `isAcyclic_blockHierarchicalDigraph`, `fig1MacroDAG`, `fig1GlobalDAG`).
- Normalized Wishart edge-weight density bridging to `TauCeti.multivariateGamma` and
  `TauCeti.Probability.nonsingularWishartPDFReal` (`wishartKernel`, `multivariateGamma`,
  `wishartDensity`, `wishartDensity_eq_nonsingularWishartPDFReal`, `wishartDensity_pos`,
  `wishartDensity_eq_at_dim_add_one`, Eq. (32)).
- Latent-elimination DAG-to-ancestral-ADMG transformation (`HasLatentMediatedPath`,
  `HasCommonLatentAncestor`, `dagToAncestralADMG`, `isAncestral_dagToAncestralADMG`), stepwise and
  iterated elimination invariance (`elimHiddenStep`, `isAncestral_elimHiddenStep`,
  `elimHiddenList`, `isAncestral_elimHiddenList`,
  `elimHiddenStep_pureDirected_eq_dagToAncestralADMG`), the literal reversed-orientation
  counterexample (`dagToAncestralADMG_reversed`,
  `algo1_literal_reversed_not_isAncestral_counterexample`), standing-hypothesis witness
  (`algo1_standing_nonempty`), and Figures 2–5 (`fig2DAG`, `fig3DAG`, `fig45DAG`,
  `dagToAncestralADMG_fig45DAG_root_properties`,
  `dagToAncestralADMG_fig45DAG_intermediate_properties`).

## Formalization Notes

- In `algorithm_dag2ancestral.tex` lines 17–18, the branch for children
  $d_1, d_2 \in \mathrm{ch}(h)$ states: "If $d_1 \notin \mathrm{an}(d_2)$ but
  $d_2 \in \mathrm{an}(d_1)$, add edge $d_1 \rightarrow d_2$", which orients the edge from
  descendant to ancestor and produces a cycle, whereas Figures 2–3 orient $C \rightarrow A$ from
  ancestor to descendant. Both orientations are formalized (`dagToAncestralADMG`, `elimHiddenStep`
  vs. `dagToAncestralADMG_reversed`, `algo1_literal_reversed_not_isAncestral_counterexample`).
- In `sec_illustration_block_hierarchy.tex` line 12 (Figure 4 caption), the text writes `$X_0$`
  while the rendered `ancestral`/`subDAG` panels hide root vertex `1` ($X_1$).
-/

public section

open Relation Statistics

namespace Papers.arxiv_2503_09194

/-! ### Block-Hierarchical DAG Synthesis and Wishart Edge-Weight Density -/

section BlockHierarchicalAndAlgorithm1

/-- The global micro-node digraph constructed by the block-hierarchical data generation protocol
from a macronode digraph `D_macro : Digraph M`, a family of local intra-block micro-node digraphs
`D_local : ∀ m : M, Digraph (V_micro m)`, and an inter-block directed edge predicate
`E_inter : (Σ m, V_micro m) → (Σ m, V_micro m) → Prop` gated by directed macronode edges
`D_macro.Adj x.1 y.1`. -/
def blockHierarchicalDigraph {M : Type*} {V_micro : M → Type*}
    (D_macro : Digraph M) (D_local : ∀ m : M, Digraph (V_micro m))
    (E_inter : (Σ m, V_micro m) → (Σ m, V_micro m) → Prop) :
    Digraph (Σ m, V_micro m) where
  Adj x y :=
    (∃ h : x.1 = y.1, (D_local x.1).Adj x.2 (h ▸ y.2)) ∨ (D_macro.Adj x.1 y.1 ∧ E_inter x y)
/-- Definitional equation for `blockHierarchicalDigraph`. -/
lemma blockHierarchicalDigraph_def {M : Type*} {V_micro : M → Type*}
    (D_macro : Digraph M) (D_local : ∀ m : M, Digraph (V_micro m))
    (E_inter : (Σ m, V_micro m) → (Σ m, V_micro m) → Prop) :
    blockHierarchicalDigraph D_macro D_local E_inter =
      ⟨fun x y ↦ (∃ h : x.1 = y.1, (D_local x.1).Adj x.2 (h ▸ y.2)) ∨
        (D_macro.Adj x.1 y.1 ∧ E_inter x y)⟩ := by rfl
/-- Adjacency characterization for `blockHierarchicalDigraph`. -/
@[simp, grind =] theorem blockHierarchicalDigraph_adj {M : Type*} {V_micro : M → Type*}
    (D_macro : Digraph M) (D_local : ∀ m : M, Digraph (V_micro m))
    (E_inter : (Σ m, V_micro m) → (Σ m, V_micro m) → Prop)
    (x y : Σ m, V_micro m) :
    (blockHierarchicalDigraph D_macro D_local E_inter).Adj x y ↔
      (∃ h : x.1 = y.1, (D_local x.1).Adj x.2 (h ▸ y.2)) ∨
        (D_macro.Adj x.1 y.1 ∧ E_inter x y) := by rfl
private lemma blockHierarchical_transGen_dichotomy {M : Type*} {V_micro : M → Type*}
    {D_macro : Digraph M} {D_local : ∀ m : M, Digraph (V_micro m)}
    {E_inter : (Σ m, V_micro m) → (Σ m, V_micro m) → Prop} :
    ∀ {x y : Σ m, V_micro m},
      TransGen (blockHierarchicalDigraph D_macro D_local E_inter).Adj x y →
      (∃ h : x.1 = y.1, TransGen (D_local x.1).Adj x.2 (h ▸ y.2)) ∨
        TransGen D_macro.Adj x.1 y.1 := by
  intro x y hxy; induction hxy with
  | single hadj =>
    rcases hadj with ⟨h, hloc⟩ | ⟨hmac, _⟩
    exacts [.inl ⟨h, .single hloc⟩, .inr (.single hmac)]
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hxb, hloc₁⟩ | hmac₁
    · rcases hbc with ⟨hbc_eq, hloc₂⟩ | ⟨hmac, _⟩
      · refine .inl ⟨hxb.trans hbc_eq, ?_⟩
        rcases b with ⟨mb, vb⟩; rcases c with ⟨mc, vc⟩
        dsimp at hxb hbc_eq hloc₁ hloc₂; subst hxb hbc_eq
        exact hloc₁.tail hloc₂
      · exact .inr (.single (hxb ▸ hmac))
    · rcases hbc with ⟨hbc_eq, _⟩ | ⟨hmac, _⟩
      exacts [.inr (hbc_eq ▸ hmac₁), .inr (hmac₁.tail hmac)]
/-- **Block-hierarchical acyclicity preservation theorem**: if the macronode digraph `D_macro` is
acyclic and every local micro-node digraph `D_local m` is acyclic, then the global micro-node
digraph `blockHierarchicalDigraph D_macro D_local E_inter` is acyclic. -/
theorem isAcyclic_blockHierarchicalDigraph {M : Type*} {V_micro : M → Type*}
    {D_macro : Digraph M} {D_local : ∀ m : M, Digraph (V_micro m)}
    {E_inter : (Σ m, V_micro m) → (Σ m, V_micro m) → Prop}
    (h_macro : D_macro.IsAcyclic) (h_local : ∀ m : M, (D_local m).IsAcyclic) :
    (blockHierarchicalDigraph D_macro D_local E_inter).IsAcyclic := by
  intro x hxx
  rcases blockHierarchical_transGen_dichotomy hxx with ⟨h, hloc⟩ | hmac
  · have hrfl : h = rfl := Subsingleton.elim h rfl
    subst hrfl; exact h_local x.1 x.2 hloc
  · exact h_macro x.1 hmac
/-- The 4-node macronode DAG on `Fin 4` (`{A = 0, B = 1, C = 2, D = 3}`) from the block-hierarchy
scheme, with edges `A → B` (`0 → 1`), `A → C` (`0 → 2`), `B → D` (`1 → 3`), and `C → D` (`2 → 3`).
-/
def fig1MacroDAG : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)
/-- Definitional equation for `fig1MacroDAG`. -/
lemma fig1MacroDAG_def :
    fig1MacroDAG =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩ := by rfl
/-- Adjacency characterization for `fig1MacroDAG`. -/
@[simp, grind =] theorem fig1MacroDAG_adj (u v : Fin 4) :
    fig1MacroDAG.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := .rfl
/-- `fig1MacroDAG` is acyclic. -/
theorem isAcyclic_fig1MacroDAG : fig1MacroDAG.IsAcyclic :=
  isAcyclic_of_rank (fun i ↦ i.val)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
/-- The macroblock assignment `Fin 12 → Fin 4` mapping micro nodes `{1..12}` (indexed `0..11`) to
their macroblocks `A = 0` (`{0, 1, 2}`), `B = 1` (`{3, 4}`), `C = 2` (`{5, 6, 7}`), and `D = 3`
(`{8, 9, 10, 11}`). -/
def fig1MacroBlock (i : Fin 12) : Fin 4 :=
  if i.val < 3 then 0 else if i.val < 5 then 1 else if i.val < 8 then 2 else 3
/-- Definitional equation for `fig1MacroBlock`. -/
lemma fig1MacroBlock_def (i : Fin 12) :
    fig1MacroBlock i =
      if i.val < 3 then 0 else if i.val < 5 then 1 else if i.val < 8 then 2 else 3 := by rfl
/-- The 12-node global micro-node DAG on `Fin 12` (where index `i` represents node `i + 1` in the
block-hierarchical scheme). -/
def fig1GlobalDAG : Digraph (Fin 12) where
  Adj u v :=
    (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨
    (u = 5 ∧ v = 6) ∨ (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 6) ∨ (u = 8 ∧ v = 10) ∨
    (u = 8 ∧ v = 11) ∨ (u = 9 ∧ v = 11) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 6) ∨
    (u = 3 ∧ v = 9) ∨ (u = 6 ∧ v = 11)
/-- Definitional equation for `fig1GlobalDAG`. -/
lemma fig1GlobalDAG_def :
    fig1GlobalDAG =
      ⟨fun u v ↦
        (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨
        (u = 5 ∧ v = 6) ∨ (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 6) ∨ (u = 8 ∧ v = 10) ∨
        (u = 8 ∧ v = 11) ∨ (u = 9 ∧ v = 11) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 6) ∨
        (u = 3 ∧ v = 9) ∨ (u = 6 ∧ v = 11)⟩ := by rfl
/-- Adjacency characterization for `fig1GlobalDAG`. -/
@[simp, grind =] theorem fig1GlobalDAG_adj (u v : Fin 12) :
    fig1GlobalDAG.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨
      (u = 5 ∧ v = 6) ∨ (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 6) ∨ (u = 8 ∧ v = 10) ∨
      (u = 8 ∧ v = 11) ∨ (u = 9 ∧ v = 11) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 6) ∨
      (u = 3 ∧ v = 9) ∨ (u = 6 ∧ v = 11) := .rfl
/-- The set of unobserved confounders `{2, 4, 6, 9}` (0-indexed `{1, 3, 5, 8} : Set (Fin 12)`) in
`fig1GlobalDAG`. -/
def fig1UnobservedSet : Set (Fin 12) := {1, 3, 5, 8}
/-- Definitional equation for `fig1UnobservedSet`. -/
lemma fig1UnobservedSet_def : fig1UnobservedSet = {1, 3, 5, 8} := by rfl
/-- Every edge of `fig1GlobalDAG` either stays within the same macroblock or follows a directed
edge of `fig1MacroDAG`. -/
theorem fig1GlobalDAG_respects_fig1MacroDAG {u v : Fin 12} (h : fig1GlobalDAG.Adj u v) :
    fig1MacroBlock u = fig1MacroBlock v ∨
      fig1MacroDAG.Adj (fig1MacroBlock u) (fig1MacroBlock v) := by
  revert u v h; simp only [fig1GlobalDAG_adj, fig1MacroBlock_def, fig1MacroDAG_adj]; decide
/-- `fig1GlobalDAG` is acyclic, and unobserved confounder node `4` (index `3 : Fin 12`) is both a
child of observed node `1` (index `0 : Fin 12`) and a parent of two distinct observed nodes `5`
(index `4 : Fin 12`) and `10` (index `9 : Fin 12`). -/
theorem isAcyclic_and_intermediate_confounder_fig1GlobalDAG :
    fig1GlobalDAG.IsAcyclic ∧
      (3 : Fin 12) ∈ fig1UnobservedSet ∧
      (0 : Fin 12) ∉ fig1UnobservedSet ∧
      (4 : Fin 12) ∉ fig1UnobservedSet ∧
      (9 : Fin 12) ∉ fig1UnobservedSet ∧
      fig1GlobalDAG.Adj 0 3 ∧ fig1GlobalDAG.Adj 3 4 ∧ fig1GlobalDAG.Adj 3 9 := by
  refine ⟨isAcyclic_of_rank
    (fun | 1 => 0 | 0 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
         | 7 => 6 | 6 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11)
    (by simp only [fig1GlobalDAG_adj]; decide),
    by simp [fig1UnobservedSet_def], by simp [fig1UnobservedSet_def],
    by simp [fig1UnobservedSet_def], by simp [fig1UnobservedSet_def],
    by simp, by simp, by simp⟩

/-- The unnormalized Wishart edge-weight density kernel
$|\mathbf{W}|^{(d - p - 1)/2} \exp\bigl(-\tfrac{1}{2}\mathrm{tr}(\mathbf{S}^{-1}\mathbf{W})\bigr)$
for a $p \times p$ weight matrix `W` and scale matrix `S` with degrees-of-freedom parameter `d`. -/
noncomputable def wishartKernel (p : ℕ) (d : ℝ) (S W : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  W.det ^ ((d - (p : ℝ) - 1) / 2) * Real.exp (-(1 / 2) * (S⁻¹ * W).trace)
/-- Definitional equation for `wishartKernel`. -/
lemma wishartKernel_def (p : ℕ) (d : ℝ) (S W : Matrix (Fin p) (Fin p) ℝ) :
    wishartKernel p d S W =
      W.det ^ ((d - (p : ℝ) - 1) / 2) * Real.exp (-(1 / 2) * (S⁻¹ * W).trace) := by rfl
/-- At $d = p + 1$, the Wishart density kernel simplifies to the exponential trace factor
$\exp\bigl(-\tfrac{1}{2}\mathrm{tr}(\mathbf{S}^{-1}\mathbf{W})\bigr)$ and is strictly positive. -/
theorem wishartKernel_at_dim_add_one (p : ℕ) (S W : Matrix (Fin p) (Fin p) ℝ) :
    wishartKernel p ((p : ℝ) + 1) S W = Real.exp (-(1 / 2) * (S⁻¹ * W).trace) ∧
      0 < wishartKernel p ((p : ℝ) + 1) S W := by
  have hexp : wishartKernel p ((p : ℝ) + 1) S W = Real.exp (-(1 / 2) * (S⁻¹ * W).trace) := by
    simp [wishartKernel_def]
  exact ⟨hexp, hexp ▸ Real.exp_pos _⟩
/-- At the default identity scale matrix $S = I$ and $d = p + 1$, the Wishart density kernel
simplifies to $\exp\bigl(-\tfrac{1}{2}\mathrm{tr}(\mathbf{W})\bigr)$. -/
@[simp] theorem wishartKernel_one_scale (p : ℕ) (W : Matrix (Fin p) (Fin p) ℝ) :
    wishartKernel p ((p : ℝ) + 1) 1 W = Real.exp (-(1 / 2) * W.trace) := by
  simp [wishartKernel_def]
/-- The multivariate Gamma function $\Gamma_p(a)$, reusing `TauCeti.multivariateGamma`. -/
noncomputable abbrev multivariateGamma : ℕ → ℝ → ℝ := TauCeti.multivariateGamma
/-- Definitional formula for `multivariateGamma`, bridging to `TauCeti.multivariateGamma_def`. -/
theorem multivariateGamma_def (p : ℕ) (a : ℝ) :
    multivariateGamma p a =
      Real.pi ^ (((p : ℝ) * ((p : ℝ) - 1)) / 4) *
        ∏ j : Fin p, Real.Gamma (a - (j.val : ℝ) / 2) :=
  TauCeti.multivariateGamma_def p a
/-- The multivariate Gamma function $\Gamma_p(a)$ is strictly positive whenever $(p - 1)/2 < a$. -/
theorem multivariateGamma_pos {p : ℕ} {a : ℝ} (ha : ((p : ℝ) - 1) / 2 < a) :
    0 < multivariateGamma p a :=
  TauCeti.multivariateGamma_pos ha
/-- The full normalized Wishart probability density function
$f_{\mathbf{W}, \mathbf{S}}(\mathbf{W}, \mathbf{S}) =
\frac{|\mathbf{W}|^{(d - p - 1)/2} \exp(-\frac{1}{2}\mathrm{tr}(\mathbf{S}^{-1}\mathbf{W}))}
     {2^{dp/2} |\mathbf{S}|^{d/2} \Gamma_p(d/2)}$
for $p \times p$ scale matrix `V`, weight matrix `X`, and degrees of freedom `d`. -/
noncomputable def wishartDensity {p : ℕ} (V X : Matrix (Fin p) (Fin p) ℝ) (d : ℝ) : ℝ :=
  wishartKernel p d V X /
    ((2 : ℝ) ^ (d * (p : ℝ) / 2) * V.det ^ (d / 2) * multivariateGamma p (d / 2))
/-- Definitional equation for `wishartDensity`. -/
lemma wishartDensity_def {p : ℕ} (V X : Matrix (Fin p) (Fin p) ℝ) (d : ℝ) :
    wishartDensity V X d =
      wishartKernel p d V X /
        ((2 : ℝ) ^ (d * (p : ℝ) / 2) * V.det ^ (d / 2) * multivariateGamma p (d / 2)) := by rfl
/-- On the positive-definite cone, `wishartDensity V X d` agrees identically with the canonical
`TauCeti.Probability.nonsingularWishartPDFReal` density. -/
theorem wishartDensity_eq_nonsingularWishartPDFReal {p : ℕ}
    {V X : Matrix (Fin p) (Fin p) ℝ} (d : ℝ) (hX : X.PosDef) :
    wishartDensity V X d =
      TauCeti.Probability.nonsingularWishartPDFReal d V ⟨X, hX.isHermitian⟩ := by
  rw [wishartDensity_def, wishartKernel_def,
    TauCeti.Probability.nonsingularWishartPDFReal_of_posDef d V (A := ⟨X, hX.isHermitian⟩) hX]
  congr 3; ring
/-- For positive definite scale matrix `V` and weight matrix `X` with degrees of freedom
`p - 1 < d`, the normalized Wishart density `wishartDensity V X d` is strictly positive. -/
theorem wishartDensity_pos {p : ℕ} {V X : Matrix (Fin p) (Fin p) ℝ} {d : ℝ}
    (hV : V.PosDef) (hX : X.PosDef) (hd : (p : ℝ) - 1 < d) :
    0 < wishartDensity V X d := by
  rw [wishartDensity_eq_nonsingularWishartPDFReal d hX]
  exact (TauCeti.Probability.nonsingularWishartPDFReal_pos_iff hV hd).mpr hX
/-- At degrees of freedom $d = p + 1$, the determinant power $|\mathbf{X}|^{(d - p - 1)/2}$ in the
normalized Wishart density simplifies to `1`. -/
theorem wishartDensity_eq_at_dim_add_one {p : ℕ} (V X : Matrix (Fin p) (Fin p) ℝ) :
    wishartDensity V X ((p : ℝ) + 1) =
      Real.exp (-(1 / 2) * (V⁻¹ * X).trace) /
        ((2 : ℝ) ^ (((p : ℝ) + 1) * (p : ℝ) / 2) *
          V.det ^ (((p : ℝ) + 1) / 2) *
          multivariateGamma p (((p : ℝ) + 1) / 2)) := by
  rw [wishartDensity_def, (wishartKernel_at_dim_add_one p V X).1]

/-! ### Algorithm 1: Latent Elimination, Stepwise Invariance, and Illustrations -/

/-- Inductive predicate asserting that `u` reaches `v` in a digraph `D` via a directed path of one
or more steps whose interior vertices all belong to the hidden node set `U : Set V` (resulting from
iterated parent-to-child latent elimination $a \in \mathrm{pa}(h), d \in \mathrm{ch}(h) \implies
a \to d$ for $h \in U$). -/
inductive HasLatentMediatedPath {V : Type*} (D : Digraph V) (U : Set V) : V → V → Prop
  | /-- A direct edge `u → v` in `D`. -/
    direct {u v : V} (h : D.Adj u v) : HasLatentMediatedPath D U u v
  | /-- A step from `u` into a hidden node `h ∈ U` followed by a latent-mediated path from `h` to
    `v`. -/
    step {u h v : V} (hh : h ∈ U) (huh : D.Adj u h) (hrest : HasLatentMediatedPath D U h v) :
      HasLatentMediatedPath D U u v
/-- Every latent-mediated path from `u` to `v` in `D` is a positive-length directed walk
(`TransGen D.Adj u v`). -/
theorem HasLatentMediatedPath.to_transGen {V : Type*} {D : Digraph V} {U : Set V} {u v : V}
    (hp : HasLatentMediatedPath D U u v) : TransGen D.Adj u v := by
  induction hp with | direct h => exact .single h | step _ huh _ ih => exact .head huh ih
/-- Two vertices `u` and `v` share a common latent ancestor in `U` if there exists a hidden node
`h ∈ U` that reaches both `u` and `v` via latent-mediated directed paths (in particular when
$u, v \in \mathrm{ch}(h)$ for $h \in U$). -/
def HasCommonLatentAncestor {V : Type*} (D : Digraph V) (U : Set V) (u v : V) : Prop :=
  ∃ h ∈ U, HasLatentMediatedPath D U h u ∧ HasLatentMediatedPath D U h v
/-- Definitional equation for `HasCommonLatentAncestor`. -/
lemma hasCommonLatentAncestor_def {V : Type*} (D : Digraph V) (U : Set V) (u v : V) :
    HasCommonLatentAncestor D U u v =
      ∃ h ∈ U, HasLatentMediatedPath D U h u ∧ HasLatentMediatedPath D U h v := by rfl
/-- `HasCommonLatentAncestor D U` is symmetric in `u` and `v`. -/
theorem HasCommonLatentAncestor.symm {V : Type*} {D : Digraph V} {U : Set V} {u v : V}
    (h : HasCommonLatentAncestor D U u v) : HasCommonLatentAncestor D U v u :=
  let ⟨w, hwU, hwu, hwv⟩ := h; ⟨w, hwU, hwv, hwu⟩
/-- The latent-elimination DAG-to-Ancestral-ADMG transformation on observables $O = V \setminus U$:
- A directed edge `u → v` (`u, v ∉ U`, `u ≠ v`) is present if either `u` reaches `v` via a
  latent-mediated directed path (`HasLatentMediatedPath D U u v`), or `u` and `v` share a common
  latent ancestor in `U` and `u` is a strict directed ancestor of `v` in `D`
  (`TransGen D.Adj u v`, orienting the confounder edge from ancestor to descendant to prevent
  almost-directed cycles);
- A bidirected edge `u ↔ v` (`u, v ∉ U`, `u ≠ v`) is present if `u` and `v` share a common latent
  ancestor in `U` and neither is a directed ancestor of the other in `D`
  (`¬ TransGen D.Adj u v ∧ ¬ TransGen D.Adj v u`). -/
def dagToAncestralADMG {V : Type*} (D : Digraph V) (U : Set V) : DirectedMixedGraph V where
  directed :=
    { Adj u v := u ∉ U ∧ v ∉ U ∧ u ≠ v ∧
        (HasLatentMediatedPath D U u v ∨
          (HasCommonLatentAncestor D U u v ∧ TransGen D.Adj u v)) }
  bidirected :=
    { Adj u v := u ∉ U ∧ v ∉ U ∧ u ≠ v ∧
        HasCommonLatentAncestor D U u v ∧ ¬ TransGen D.Adj u v ∧ ¬ TransGen D.Adj v u
      symm := ⟨fun _ _ ⟨hu, hv, hne, hcom, hnuv, hnvu⟩ ↦
        ⟨hv, hu, hne.symm, hcom.symm, hnvu, hnuv⟩⟩
      loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ }
/-- Directed adjacency characterization in `dagToAncestralADMG D U`. -/
@[simp, grind =] theorem dagToAncestralADMG_directed_adj {V : Type*}
    (D : Digraph V) (U : Set V) (u v : V) :
    (dagToAncestralADMG D U).directed.Adj u v ↔
      u ∉ U ∧ v ∉ U ∧ u ≠ v ∧
        (HasLatentMediatedPath D U u v ∨
          (HasCommonLatentAncestor D U u v ∧ TransGen D.Adj u v)) := .rfl
/-- Bidirected adjacency characterization in `dagToAncestralADMG D U`. -/
@[simp, grind =] theorem dagToAncestralADMG_bidirected_adj {V : Type*}
    (D : Digraph V) (U : Set V) (u v : V) :
    (dagToAncestralADMG D U).bidirected.Adj u v ↔
      u ∉ U ∧ v ∉ U ∧ u ≠ v ∧
        HasCommonLatentAncestor D U u v ∧
        ¬ TransGen D.Adj u v ∧ ¬ TransGen D.Adj v u := .rfl
/-- Every directed edge in `dagToAncestralADMG D U` witnesses positive-length directed reachability
`TransGen D.Adj u v` in the underlying digraph `D`. -/
theorem transGen_of_dagToAncestralADMG_directed_adj {V : Type*} {D : Digraph V} {U : Set V}
    {u v : V} (h : (dagToAncestralADMG D U).directed.Adj u v) : TransGen D.Adj u v := by
  rcases h.2.2.2 with hmed | ⟨_, htr⟩; exacts [hmed.to_transGen, htr]
/-- Positive-length directed reachability in `(dagToAncestralADMG D U).directed` implies
positive-length directed reachability in `D`. -/
theorem transGen_of_transGen_dagToAncestralADMG {V : Type*} {D : Digraph V} {U : Set V} {u v : V}
    (h : TransGen (dagToAncestralADMG D U).directed.Adj u v) : TransGen D.Adj u v := by
  induction h with
  | single hadj => exact transGen_of_dagToAncestralADMG_directed_adj hadj
  | tail _ hadj ih => exact ih.trans (transGen_of_dagToAncestralADMG_directed_adj hadj)
/-- **Ancestral soundness of `dagToAncestralADMG`**: for every acyclic digraph `D` and every hidden
node set `U : Set V`, `dagToAncestralADMG D U` is an ancestral graph (its directed part is acyclic
and it has no almost-directed cycles). -/
theorem isAncestral_dagToAncestralADMG {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) (U : Set V) : (dagToAncestralADMG D U).IsAncestral := by
  rw [DirectedMixedGraph.isAncestral_iff, DirectedMixedGraph.isADMG_iff,
    DirectedMixedGraph.hasAlmostDirectedCycle_iff]
  refine ⟨fun v hvv ↦ hD v (transGen_of_transGen_dagToAncestralADMG hvv), ?_⟩
  rintro ⟨u, v, hbidir, htr⟩
  exact hbidir.2.2.2.2.1
    (transGen_of_transGen_dagToAncestralADMG (DirectedMixedGraph.mem_strictAncestors_iff.mp htr))

/-- One iteration of the latent-elimination loop (Algorithm 1): eliminate a single hidden vertex
`h` from a `DirectedMixedGraph V` by removing all edges incident to `h`, replacing parent-child
pairs `a → h → d` with `a → d`, and connecting distinct children `d₁, d₂` of `h` with `d₁ → d₂`
when `d₁` is a strict directed ancestor of `d₂` in `G` and with `d₁ ↔ d₂` when neither is a strict
ancestor of the other in `G`. -/
def elimHiddenStep {V : Type*} (G : DirectedMixedGraph V) (h : V) : DirectedMixedGraph V where
  directed :=
    { Adj u v := u ≠ h ∧ v ≠ h ∧ u ≠ v ∧
        (G.directed.Adj u v ∨
          (G.directed.Adj u h ∧ G.directed.Adj h v) ∨
          (G.directed.Adj h u ∧ G.directed.Adj h v ∧ u ∈ G.strictAncestors v)) }
  bidirected :=
    { Adj u v := u ≠ h ∧ v ≠ h ∧ u ≠ v ∧
        (G.bidirected.Adj u v ∨
          (G.directed.Adj h u ∧ G.directed.Adj h v ∧
            u ∉ G.strictAncestors v ∧ v ∉ G.strictAncestors u))
      symm := ⟨fun _ _ ⟨hu, hv, hne, hcase⟩ ↦
        ⟨hv, hu, hne.symm, hcase.imp (fun hb ↦ hb.symm)
          (fun ⟨hhu, hhv, hnuv, hnvu⟩ ↦ ⟨hhv, hhu, hnvu, hnuv⟩)⟩⟩
      loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ }
/-- Definitional equation for `elimHiddenStep`. -/
lemma elimHiddenStep_def {V : Type*} (G : DirectedMixedGraph V) (h : V) :
    elimHiddenStep G h =
      { directed :=
          { Adj u v := u ≠ h ∧ v ≠ h ∧ u ≠ v ∧
              (G.directed.Adj u v ∨
                (G.directed.Adj u h ∧ G.directed.Adj h v) ∨
                (G.directed.Adj h u ∧ G.directed.Adj h v ∧ u ∈ G.strictAncestors v)) }
        bidirected :=
          { Adj u v := u ≠ h ∧ v ≠ h ∧ u ≠ v ∧
              (G.bidirected.Adj u v ∨
                (G.directed.Adj h u ∧ G.directed.Adj h v ∧
                  u ∉ G.strictAncestors v ∧ v ∉ G.strictAncestors u))
            symm := ⟨fun _ _ ⟨hu, hv, hne, hcase⟩ ↦
              ⟨hv, hu, hne.symm, hcase.imp (fun hb ↦ hb.symm)
                (fun ⟨hhu, hhv, hnuv, hnvu⟩ ↦ ⟨hhv, hhu, hnvu, hnuv⟩)⟩⟩
            loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ } } := by rfl
/-- Directed adjacency characterization in `elimHiddenStep G h`. -/
@[simp, grind =] theorem elimHiddenStep_directed_adj {V : Type*} (G : DirectedMixedGraph V)
    (h u v : V) :
    (elimHiddenStep G h).directed.Adj u v ↔
      u ≠ h ∧ v ≠ h ∧ u ≠ v ∧
        (G.directed.Adj u v ∨
          (G.directed.Adj u h ∧ G.directed.Adj h v) ∨
          (G.directed.Adj h u ∧ G.directed.Adj h v ∧ u ∈ G.strictAncestors v)) := .rfl
/-- Bidirected adjacency characterization in `elimHiddenStep G h`. -/
@[simp, grind =] theorem elimHiddenStep_bidirected_adj {V : Type*} (G : DirectedMixedGraph V)
    (h u v : V) :
    (elimHiddenStep G h).bidirected.Adj u v ↔
      u ≠ h ∧ v ≠ h ∧ u ≠ v ∧
        (G.bidirected.Adj u v ∨
          (G.directed.Adj h u ∧ G.directed.Adj h v ∧
            u ∉ G.strictAncestors v ∧ v ∉ G.strictAncestors u)) := .rfl
/-- Every directed edge of `elimHiddenStep G h` witnesses strict directed ancestry in `G`. -/
theorem mem_strictAncestors_of_elimHiddenStep_directed_adj {V : Type*} {G : DirectedMixedGraph V}
    {h u v : V} (hadj : (elimHiddenStep G h).directed.Adj u v) : u ∈ G.strictAncestors v := by
  rw [DirectedMixedGraph.mem_strictAncestors_iff]
  rcases hadj.2.2.2 with huv | ⟨huh, hhv⟩ | ⟨_, _, hanc⟩
  · exact .single huv
  · exact (TransGen.single huh).tail hhv
  · exact DirectedMixedGraph.mem_strictAncestors_iff.mp hanc
/-- Positive-length directed reachability in `elimHiddenStep G h` implies strict directed ancestry
in `G`. -/
theorem mem_strictAncestors_of_transGen_elimHiddenStep {V : Type*} {G : DirectedMixedGraph V}
    {h u v : V} (htr : TransGen (elimHiddenStep G h).directed.Adj u v) :
    u ∈ G.strictAncestors v := by
  induction htr with
  | single hadj => exact mem_strictAncestors_of_elimHiddenStep_directed_adj hadj
  | tail _ hadj ih =>
    exact DirectedMixedGraph.mem_strictAncestors_iff.mpr
      ((DirectedMixedGraph.mem_strictAncestors_iff.mp ih).trans
        (DirectedMixedGraph.mem_strictAncestors_iff.mp
          (mem_strictAncestors_of_elimHiddenStep_directed_adj hadj)))
/-- **Stepwise ancestral invariance of Algorithm 1**: eliminating any single hidden vertex `h` from
an ancestral `DirectedMixedGraph V` always produces an ancestral `DirectedMixedGraph V`. -/
theorem isAncestral_elimHiddenStep {V : Type*} {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) (h : V) : (elimHiddenStep G h).IsAncestral := by
  rw [DirectedMixedGraph.isAncestral_iff, DirectedMixedGraph.isADMG_iff,
    DirectedMixedGraph.hasAlmostDirectedCycle_iff]
  refine ⟨fun v hvv ↦ (DirectedMixedGraph.isADMG_iff.mp hG.isADMG) v
      (DirectedMixedGraph.mem_strictAncestors_iff.mp
        (mem_strictAncestors_of_transGen_elimHiddenStep hvv)), ?_⟩
  rintro ⟨u, v, hbidir, htr⟩
  have hanc : u ∈ G.strictAncestors v :=
    mem_strictAncestors_of_transGen_elimHiddenStep
      (DirectedMixedGraph.mem_strictAncestors_iff.mp htr)
  rcases hbidir.2.2.2 with hb | ⟨_, _, hnuv, _⟩
  · exact hG.not_hasAlmostDirectedCycle
      (DirectedMixedGraph.hasAlmostDirectedCycle_iff.mpr ⟨u, v, hb, hanc⟩)
  · exact hnuv hanc
/-- Iterated elimination of a finite list `hs : List V` of hidden vertices via `elimHiddenStep`. -/
def elimHiddenList {V : Type*} (G : DirectedMixedGraph V) (hs : List V) : DirectedMixedGraph V :=
  hs.foldl elimHiddenStep G
/-- Definitional equation for `elimHiddenList`. -/
lemma elimHiddenList_def {V : Type*} (G : DirectedMixedGraph V) (hs : List V) :
    elimHiddenList G hs = hs.foldl elimHiddenStep G := by rfl
/-- **Iterated ancestral invariance of Algorithm 1**: sequentially eliminating any list `hs` of
hidden vertices from an ancestral `DirectedMixedGraph V` preserves `IsAncestral`. -/
theorem isAncestral_elimHiddenList {V : Type*} {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    (hs : List V) : (elimHiddenList G hs).IsAncestral := by
  rw [elimHiddenList_def]
  induction hs generalizing G with
  | nil => exact hG
  | cons h rest ih => exact ih (isAncestral_elimHiddenStep hG h)
/-- On any acyclic digraph `D` and singleton hidden set `{h}`, one step of `elimHiddenStep` on
`DirectedMixedGraph.pureDirected D` agrees identically with `dagToAncestralADMG D {h}`. -/
theorem elimHiddenStep_pureDirected_eq_dagToAncestralADMG {V : Type*} {D : Digraph V}
    (hD : D.IsAcyclic) (h : V) :
    elimHiddenStep (DirectedMixedGraph.pureDirected D) h = dagToAncestralADMG D {h} := by
  have hmed_from_h : ∀ x : V, HasLatentMediatedPath D {h} h x ↔ D.Adj h x := fun x ↦ by
    refine ⟨fun hp ↦ ?_, .direct⟩
    cases hp with
    | direct hadj => exact hadj
    | @step _ m _ hm hhm _ =>
      rw [Set.mem_singleton_iff] at hm; rw [hm] at hhm
      exact (hD.isLoopless.not_adj_self h hhm).elim
  have hmed_iff : ∀ u v : V,
      HasLatentMediatedPath D {h} u v ↔ D.Adj u v ∨ (D.Adj u h ∧ D.Adj h v) := fun u v ↦ by
    refine ⟨fun hp ↦ ?_,
      fun hcase ↦ hcase.elim .direct fun ⟨huh, hhv⟩ ↦ .step rfl huh (.direct hhv)⟩
    cases hp with
    | direct hadj => exact .inl hadj
    | @step _ m _ hm hum hrest =>
      rw [Set.mem_singleton_iff] at hm; rw [hm] at hum hrest
      exact .inr ⟨hum, (hmed_from_h v).mp hrest⟩
  have hcom_iff : ∀ u v : V,
      HasCommonLatentAncestor D {h} u v ↔ D.Adj h u ∧ D.Adj h v := fun u v ↦ by
    rw [hasCommonLatentAncestor_def]
    refine ⟨fun ⟨w, hw, hwu, hwv⟩ ↦ ?_, fun ⟨hhu, hhv⟩ ↦ ⟨h, rfl, .direct hhu, .direct hhv⟩⟩
    rw [Set.mem_singleton_iff] at hw; rw [hw] at hwu hwv
    exact ⟨(hmed_from_h u).mp hwu, (hmed_from_h v).mp hwv⟩
  ext u v
  · simp only [elimHiddenStep_directed_adj, dagToAncestralADMG_directed_adj,
      Set.mem_singleton_iff, DirectedMixedGraph.pureDirected_directed,
      DirectedMixedGraph.mem_strictAncestors_iff, hmed_iff, hcom_iff]
    tauto
  · simp only [elimHiddenStep_bidirected_adj, dagToAncestralADMG_bidirected_adj,
      Set.mem_singleton_iff, DirectedMixedGraph.pureDirected_directed,
      DirectedMixedGraph.pureDirected_bidirected, SimpleGraph.bot_adj,
      DirectedMixedGraph.mem_strictAncestors_iff, hcom_iff, false_or]
    tauto

/-- The literal reversed-branch variant of the latent-elimination procedure where, when `u` and `v`
share a common latent ancestor and `v` is a strict directed ancestor of `u` in `D`
(`¬ TransGen D.Adj u v ∧ TransGen D.Adj v u`), the directed edge `u → v` is oriented from
descendant to ancestor. -/
def dagToAncestralADMG_reversed {V : Type*} (D : Digraph V) (U : Set V) :
    DirectedMixedGraph V where
  directed :=
    { Adj u v := u ∉ U ∧ v ∉ U ∧ u ≠ v ∧
        (HasLatentMediatedPath D U u v ∨
          (HasCommonLatentAncestor D U u v ∧ ¬ TransGen D.Adj u v ∧ TransGen D.Adj v u)) }
  bidirected :=
    { Adj u v := u ∉ U ∧ v ∉ U ∧ u ≠ v ∧
        HasCommonLatentAncestor D U u v ∧ ¬ TransGen D.Adj u v ∧ ¬ TransGen D.Adj v u
      symm := ⟨fun _ _ ⟨hu, hv, hne, hcom, hnuv, hnvu⟩ ↦
        ⟨hv, hu, hne.symm, hcom.symm, hnvu, hnuv⟩⟩
      loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ }
/-- Directed adjacency characterization in `dagToAncestralADMG_reversed D U`. -/
@[simp, grind =] theorem dagToAncestralADMG_reversed_directed_adj {V : Type*}
    (D : Digraph V) (U : Set V) (u v : V) :
    (dagToAncestralADMG_reversed D U).directed.Adj u v ↔
      u ∉ U ∧ v ∉ U ∧ u ≠ v ∧
        (HasLatentMediatedPath D U u v ∨
          (HasCommonLatentAncestor D U u v ∧ ¬ TransGen D.Adj u v ∧ TransGen D.Adj v u)) := .rfl
/-- The 5-vertex DAG of the first latent-elimination example on `Fin 5`
(`{U = 0, A = 1, B = 2, C = 3, D = 4}`) with edges `U → A` (`0 → 1`), `U → C` (`0 → 3`),
`C → D` (`3 → 4`), `D → B` (`4 → 2`), and `B → A` (`2 → 1`). -/
def fig2DAG : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
/-- Adjacency characterization for `fig2DAG`. -/
@[simp, grind =] theorem fig2DAG_adj (u v : Fin 5) :
    fig2DAG.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) := .rfl
/-- `fig2DAG` is acyclic. -/
theorem isAcyclic_fig2DAG : fig2DAG.IsAcyclic :=
  isAcyclic_of_rank (fun | 0 => 0 | 3 => 1 | 4 => 2 | 2 => 3 | 1 => 4)
    (by simp only [fig2DAG_adj]; decide)
private lemma fig2DAG_latentMediated_from_zero {x : Fin 5}
    (hx : HasLatentMediatedPath fig2DAG {0} 0 x) : x = 1 ∨ x = 3 := by
  have h0 : ∀ y : Fin 5, fig2DAG.Adj 0 y → y = 1 ∨ y = 3 := by simp only [fig2DAG_adj]; decide
  cases hx with
  | direct hadj => exact h0 x hadj
  | @step _ m _ hm h0m _ =>
    rw [Set.mem_singleton_iff] at hm; subst hm
    exact (isAcyclic_fig2DAG.isLoopless.not_adj_self 0 h0m).elim
/-- In `fig2DAG`, `C` (`3`) is a strict directed ancestor of `A` (`1`) via `C → D → B → A`, so
`dagToAncestralADMG fig2DAG {0}` adds the ancestor-to-descendant edge `C → A` (`3 → 1`), has no
bidirected edges, and is an ancestral graph. -/
theorem dagToAncestralADMG_fig2DAG_properties :
    (dagToAncestralADMG fig2DAG {0}).IsAncestral ∧
      (dagToAncestralADMG fig2DAG {0}).directed.Adj 3 1 ∧
      (dagToAncestralADMG fig2DAG {0}).directed.Adj 3 4 ∧
      (dagToAncestralADMG fig2DAG {0}).directed.Adj 4 2 ∧
      (dagToAncestralADMG fig2DAG {0}).directed.Adj 2 1 ∧
      ∀ u v : Fin 5, ¬ (dagToAncestralADMG fig2DAG {0}).bidirected.Adj u v := by
  have htr31 : TransGen fig2DAG.Adj 3 1 :=
    ((TransGen.single (b := 4) (by simp)).tail (c := 2) (by simp)).tail (by simp)
  refine ⟨isAncestral_dagToAncestralADMG isAcyclic_fig2DAG {0},
    ⟨by decide, by decide, by decide,
      .inr ⟨⟨0, rfl, .direct (by simp), .direct (by simp)⟩, htr31⟩⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩, ?_⟩
  intro u v ⟨_, _, hne, ⟨h, hh, hhu, hhv⟩, hnuv, hnvu⟩
  rw [Set.mem_singleton_iff] at hh; subst hh
  rcases fig2DAG_latentMediated_from_zero hhu with rfl | rfl <;>
    rcases fig2DAG_latentMediated_from_zero hhv with rfl | rfl
  exacts [hne rfl, hnvu htr31, hnuv htr31, hne rfl]
/-- **Counterexample to the literal descendant-to-ancestor branch**: applying
`dagToAncestralADMG_reversed` to `fig2DAG` with hidden node `{0}` adds `A → C` (`1 → 3`), forming
the directed 4-cycle `C → D → B → A → C`, so the output is not an ancestral graph. -/
theorem algo1_literal_reversed_not_isAncestral_counterexample :
    ¬ (dagToAncestralADMG_reversed fig2DAG {0}).IsAncestral := by
  intro hanc
  have htr31 : TransGen fig2DAG.Adj 3 1 :=
    ((TransGen.single (b := 4) (by simp)).tail (c := 2) (by simp)).tail (by simp)
  have e34 : (dagToAncestralADMG_reversed fig2DAG {0}).directed.Adj 3 4 :=
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩
  have e42 : (dagToAncestralADMG_reversed fig2DAG {0}).directed.Adj 4 2 :=
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩
  have e21 : (dagToAncestralADMG_reversed fig2DAG {0}).directed.Adj 2 1 :=
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩
  have e13 : (dagToAncestralADMG_reversed fig2DAG {0}).directed.Adj 1 3 :=
    ⟨by decide, by decide, by decide,
      .inr ⟨⟨0, rfl, .direct (by simp), .direct (by simp)⟩,
        fun h13 ↦ isAcyclic_fig2DAG 3 (htr31.trans h13), htr31⟩⟩
  exact (DirectedMixedGraph.isADMG_iff.mp hanc.isADMG) 3
    (((TransGen.single e34).tail e42).tail e21 |>.tail e13)
/-- Standing-hypothesis non-vacuity witness for Algorithm 1: `fig2DAG : Digraph (Fin 5)` and
`U = {0}` satisfy `fig2DAG.IsAcyclic`, `U.Nonempty`, and
`(dagToAncestralADMG fig2DAG U).IsAncestral`. -/
theorem algo1_standing_nonempty :
    ∃ (D : Digraph (Fin 5)) (U : Set (Fin 5)),
      D.IsAcyclic ∧ U.Nonempty ∧ (dagToAncestralADMG D U).IsAncestral :=
  ⟨fig2DAG, {0}, isAcyclic_fig2DAG, ⟨0, rfl⟩,
    isAncestral_dagToAncestralADMG isAcyclic_fig2DAG {0}⟩
/-- In `fig2DAG`, $B$ (`2`) and $C$ (`3`) are $d$-separated given $D$ (`{4}`), since the path
$C \to D \to B$ is blocked at $D = 4$ and any path entering $A = 1$ via $B \to A \leftarrow U \to C$
is blocked at the unconditioned sink collider $A = 1 \notin \mathrm{an}(\{D\})$. -/
theorem isDSeparated_fig2DAG_B_C_given_D : fig2DAG.IsDSeparated {2} {3} {4} := by
  have h1out : ∀ u : Fin 5, ¬ fig2DAG.Adj 1 u := by simp only [fig2DAG_adj]; decide
  have h2in : ∀ u : Fin 5, fig2DAG.Adj u 2 → u = 4 := by simp only [fig2DAG_adj]; decide
  have h2out : ∀ u : Fin 5, fig2DAG.Adj 2 u → u = 1 := by simp only [fig2DAG_adj]; decide
  rintro ⟨x, hx, y, hy, w, hw⟩; rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  cases w with
  | consBwd h₁ _ => rcases h2in _ h₁ with rfl; exact hw.2.start_notMem rfl
  | @consFwd _ m _ h₁ rest =>
    rcases h2out m h₁ with rfl
    cases rest with
    | consFwd h₂ _ => exact h1out _ h₂
    | consBwd _ _ =>
      obtain ⟨z, hz, h1z⟩ := hw.2.1; rw [Set.mem_singleton_iff] at hz; subst hz
      rcases h1z.cases_head with h14 | ⟨u, h1u, _⟩
      · exact absurd h14 (by decide)
      · exact h1out u h1u
/-- In `fig2DAG`, $C$ (`3`) and $B$ (`2`) are $d$-separated given $D$ (`{4}`). -/
theorem isDSeparated_fig2DAG_C_B_given_D : fig2DAG.IsDSeparated {3} {2} {4} :=
  isDSeparated_fig2DAG_B_C_given_D.symm
private lemma not_active_fig2DAG_four_one {u v : Fin 5} (w : Digraph.SignedWalk fig2DAG u v) :
    w.IsActive {2, 3} → u = 4 → v = 1 → False := by
  have h4out : ∀ m : Fin 5, fig2DAG.Adj 4 m → m = 2 := by simp only [fig2DAG_adj]; decide
  have h4in : ∀ m : Fin 5, fig2DAG.Adj m 4 → m = 3 := by simp only [fig2DAG_adj]; decide
  have h2in : ∀ m : Fin 5, fig2DAG.Adj m 2 → m = 4 := by simp only [fig2DAG_adj]; decide
  induction w using Digraph.SignedWalk.IsActive.induct with
  | case1 => intro _ hu hv; exact absurd (hu.symm.trans hv) (by decide)
  | case2 _ _ h₁ => rintro _ rfl rfl; exact absurd (h4out 1 h₁) (by decide)
  | case3 _ _ m h₁ _ _ _ _ =>
    rintro hw rfl _; rcases h4out m h₁ with rfl; exact hw.2.start_notMem (by simp)
  | case4 _ _ m h₁ v₁ h₂ _ ih =>
    rintro hw rfl hv; rcases h4out m h₁ with rfl; exact ih hw.2.2 (h2in v₁ h₂) hv
  | case5 _ _ m h₁ _ _ =>
    rintro hw rfl _; rcases h4in m h₁ with rfl; exact hw.2.start_notMem (by simp)
/-- In `fig2DAG`, $A$ (`1`) and $D$ (`4`) are $d$-separated given $\{B, C\}$ (`{2, 3}`). -/
theorem isDSeparated_fig2DAG_A_D_given_BC : fig2DAG.IsDSeparated {1} {4} {2, 3} := by
  refine Digraph.IsDSeparated.symm ?_
  rintro ⟨x, hx, y, hy, w, hw⟩; rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  exact not_active_fig2DAG_four_one w hw rfl rfl
private lemma fig2Ancestral_dir_adj {u v : Fin 5}
    (h : (dagToAncestralADMG fig2DAG {0}).directed.Adj u v) :
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) := by
  have h0in : ∀ m : Fin 5, ¬ fig2DAG.Adj m 0 := by simp only [fig2DAG_adj]; decide
  have h1out : ∀ m : Fin 5, ¬ fig2DAG.Adj 1 m := by simp only [fig2DAG_adj]; decide
  rcases h with ⟨hu0, _, hne, hmed | ⟨⟨w, hw, hwu, hwv⟩, htr⟩⟩
  · cases hmed with
    | direct hadj =>
      rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hu0 rfl).elim, (hu0 rfl).elim, .inl ⟨rfl, rfl⟩,
        .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩))]
    | @step _ m _ hm hum _ => rw [Set.mem_singleton_iff] at hm; subst hm; exact (h0in _ hum).elim
  · rw [Set.mem_singleton_iff] at hw; subst hw
    rcases fig2DAG_latentMediated_from_zero hwu with rfl | rfl <;>
      rcases fig2DAG_latentMediated_from_zero hwv with rfl | rfl
    · exact (hne rfl).elim
    · rcases TransGen.head'_iff.mp htr with ⟨m, h1m, _⟩; exact (h1out m h1m).elim
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
    · exact (hne rfl).elim
private lemma fig2Ancestral_no_out_one {v : Fin 5}
    (h : (dagToAncestralADMG fig2DAG {0}).directed.Adj 1 v) : False := by
  rcases fig2Ancestral_dir_adj h with ⟨h₀, _⟩ | ⟨h₀, _⟩ | ⟨h₀, _⟩ | ⟨h₀, _⟩ <;>
    exact absurd h₀ (by decide)
private lemma fig2Ancestral_isDAG : (dagToAncestralADMG fig2DAG {0}).IsDAG := by
  rw [DirectedMixedGraph.isDAG_iff]
  refine ⟨dagToAncestralADMG_fig2DAG_properties.1.isADMG, ?_⟩
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]
  exact dagToAncestralADMG_fig2DAG_properties.2.2.2.2.2 u v
/-- In the transformed ancestral graph `dagToAncestralADMG fig2DAG {0}`, `{C}` (`{3}`) and `{B}`
(`{2}`) remain $m$-separated given `{D}` (`{4}`). -/
theorem isMSeparated_fig2Ancestral_C_B_given_D :
    (dagToAncestralADMG fig2DAG {0}).IsMSeparated {3} {2} {4} := by
  rw [fig2Ancestral_isDAG.isMSeparated_iff_isDSeparated]
  have h2out : ∀ m : Fin 5, (dagToAncestralADMG fig2DAG {0}).directed.Adj 2 m → m = 1 :=
    fun m h ↦ by
      rcases fig2Ancestral_dir_adj h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ <;>
        first | exact absurd h' (by decide) | rfl
  have h2in : ∀ m : Fin 5, (dagToAncestralADMG fig2DAG {0}).directed.Adj m 2 → m = 4 :=
    fun m h ↦ by
      rcases fig2Ancestral_dir_adj h with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        first | exact absurd h' (by decide) | rfl
  refine Digraph.IsDSeparated.symm ?_
  rintro ⟨x, hx, y, hy, w, hw⟩; rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  cases w with
  | consBwd h₁ _ => rcases h2in _ h₁ with rfl; exact hw.2.start_notMem rfl
  | @consFwd _ m _ h₁ rest =>
    rcases h2out m h₁ with rfl
    cases rest with
    | consFwd h₂ _ => exact fig2Ancestral_no_out_one h₂
    | consBwd _ _ =>
      obtain ⟨z, hz, h1z⟩ := hw.2.1; rw [Set.mem_singleton_iff] at hz; subst hz
      rcases h1z.cases_head with h14 | ⟨u, h1u, _⟩
      · exact absurd h14 (by decide)
      · exact fig2Ancestral_no_out_one h1u
private lemma not_active_fig2Ancestral_four_one {u v : Fin 5}
    (w : Digraph.SignedWalk (dagToAncestralADMG fig2DAG {0}).directed u v) :
    w.IsActive {2, 3} → u = 4 → v = 1 → False := by
  have h4out : ∀ m : Fin 5, (dagToAncestralADMG fig2DAG {0}).directed.Adj 4 m → m = 2 :=
    fun m h ↦ by
      rcases fig2Ancestral_dir_adj h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
        first | exact absurd h' (by decide) | rfl
  have h4in : ∀ m : Fin 5, (dagToAncestralADMG fig2DAG {0}).directed.Adj m 4 → m = 3 :=
    fun m h ↦ by
      rcases fig2Ancestral_dir_adj h with ⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        first | exact absurd h' (by decide) | rfl
  have h2in : ∀ m : Fin 5, (dagToAncestralADMG fig2DAG {0}).directed.Adj m 2 → m = 4 :=
    fun m h ↦ by
      rcases fig2Ancestral_dir_adj h with ⟨_, h'⟩ | ⟨rfl, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        first | exact absurd h' (by decide) | rfl
  induction w using Digraph.SignedWalk.IsActive.induct with
  | case1 => intro _ hu hv; exact absurd (hu.symm.trans hv) (by decide)
  | case2 _ _ h₁ => rintro _ rfl rfl; exact absurd (h4out 1 h₁) (by decide)
  | case3 _ _ m h₁ _ _ _ _ =>
    rintro hw rfl _; rcases h4out m h₁ with rfl; exact hw.2.start_notMem (by simp)
  | case4 _ _ m h₁ v₁ h₂ _ ih =>
    rintro hw rfl hv; rcases h4out m h₁ with rfl; exact ih hw.2.2 (h2in v₁ h₂) hv
  | case5 _ _ m h₁ _ _ =>
    rintro hw rfl _; rcases h4in m h₁ with rfl; exact hw.2.start_notMem (by simp)
/-- In the transformed ancestral graph `dagToAncestralADMG fig2DAG {0}`, `{A}` (`{1}`) and `{D}`
(`{4}`) remain $m$-separated given `{B, C}` (`{2, 3}`). -/
theorem isMSeparated_fig2Ancestral_A_D_given_BC :
    (dagToAncestralADMG fig2DAG {0}).IsMSeparated {1} {4} {2, 3} := by
  rw [fig2Ancestral_isDAG.isMSeparated_iff_isDSeparated]
  refine Digraph.IsDSeparated.symm ?_
  rintro ⟨x, hx, y, hy, w, hw⟩; rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  exact not_active_fig2Ancestral_four_one w hw rfl rfl
/-- The digraph obtained on `Fin 5` if one instead adds the literal descendant-to-ancestor edge
`A → C` (`1 → 3`, for $d_1 = A \notin \mathrm{an}(C)$ and $d_2 = C \in \mathrm{an}(A)$) to the
observable edges `C → D → B → A` of `fig2DAG`. -/
def fig2LiteralReversedDigraph : Digraph (Fin 5) where
  Adj u v := (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
/-- Adjacency characterization for `fig2LiteralReversedDigraph`. -/
@[simp, grind =] theorem fig2LiteralReversedDigraph_adj (u v : Fin 5) :
    fig2LiteralReversedDigraph.Adj u v ↔
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := .rfl
/-- Adding the literal descendant-to-ancestor edge `A → C` (`1 → 3`) creates the directed 4-cycle
`C → D → B → A → C` (`3 → 4 → 2 → 1 → 3`) and destroys acyclicity. -/
theorem not_isAcyclic_fig2LiteralReversedDigraph : ¬ fig2LiteralReversedDigraph.IsAcyclic :=
  fun hacyc ↦ hacyc 3
    (((TransGen.single (b := 4) (by simp)).tail (c := 2) (by simp)).tail (c := 1) (by simp)
      |>.tail (by simp))
/-- The 6-vertex DAG on `Fin 6` (`{F = 0, U = 1, A = 2, B = 3, C = 4, D = 5}`) where the latent
confounder `U` (`1`) is a child of an observable variable `F` (`0`), with directed edges
`F → U` (`0 → 1`), `U → A` (`1 → 2`), `U → C` (`1 → 4`), `C → D` (`4 → 5`), `D → B` (`5 → 3`), and
`B → A` (`3 → 2`). -/
def fig3DAG : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
/-- Adjacency characterization for `fig3DAG`. -/
@[simp, grind =] theorem fig3DAG_adj (u v : Fin 6) :
    fig3DAG.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := .rfl
/-- `fig3DAG` is acyclic. -/
theorem isAcyclic_fig3DAG : fig3DAG.IsAcyclic :=
  isAcyclic_of_rank (fun | 0 => 0 | 1 => 1 | 4 => 2 | 5 => 3 | 3 => 4 | 2 => 5)
    (by simp only [fig3DAG_adj]; decide)
/-- In `dagToAncestralADMG fig3DAG {1}` (marginalizing over the intermediate latent confounder
`U = 1`), the resulting ancestral ADMG has directed edges `F → A` (`0 → 2`), `F → C` (`0 → 4`),
`C → A` (`4 → 2`), `C → D` (`4 → 5`), `D → B` (`5 → 3`), and `B → A` (`3 → 2`), and contains zero
bidirected edges. -/
theorem dagToAncestralADMG_fig3DAG_properties :
    (dagToAncestralADMG fig3DAG {1}).IsAncestral ∧
      (dagToAncestralADMG fig3DAG {1}).directed.Adj 0 2 ∧
      (dagToAncestralADMG fig3DAG {1}).directed.Adj 0 4 ∧
      (dagToAncestralADMG fig3DAG {1}).directed.Adj 4 2 ∧
      (dagToAncestralADMG fig3DAG {1}).directed.Adj 4 5 ∧
      (dagToAncestralADMG fig3DAG {1}).directed.Adj 5 3 ∧
      (dagToAncestralADMG fig3DAG {1}).directed.Adj 3 2 ∧
      ∀ u v : Fin 6, ¬ (dagToAncestralADMG fig3DAG {1}).bidirected.Adj u v := by
  have htr42 : TransGen fig3DAG.Adj 4 2 :=
    ((TransGen.single (b := 5) (by simp)).tail (c := 3) (by simp)).tail (by simp)
  have h1out : ∀ x : Fin 6, fig3DAG.Adj 1 x → x = 2 ∨ x = 4 := by simp only [fig3DAG_adj]; decide
  refine ⟨isAncestral_dagToAncestralADMG isAcyclic_fig3DAG {1},
    ⟨by decide, by decide, by decide, .inl (.step (h := 1) rfl (by simp) (.direct (by simp)))⟩,
    ⟨by decide, by decide, by decide, .inl (.step (h := 1) rfl (by simp) (.direct (by simp)))⟩,
    ⟨by decide, by decide, by decide,
      .inr ⟨⟨1, rfl, .direct (by simp), .direct (by simp)⟩, htr42⟩⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩, ?_⟩
  intro u v ⟨_, _, hne, ⟨h, hh, hhu, hhv⟩, hnuv, hnvu⟩
  rw [Set.mem_singleton_iff] at hh; subst hh
  have hmem : ∀ {x : Fin 6}, HasLatentMediatedPath fig3DAG {1} 1 x → x = 2 ∨ x = 4 := by
    intro x hx; cases hx with
    | direct hadj => exact h1out x hadj
    | @step _ m _ hm h1m _ =>
      rw [Set.mem_singleton_iff] at hm; subst hm
      exact (isAcyclic_fig3DAG.isLoopless.not_adj_self 1 h1m).elim
  rcases hmem hhu with rfl | rfl <;> rcases hmem hhv with rfl | rfl
  exacts [hne rfl, hnvu htr42, hnuv htr42, hne rfl]

/-- The 7-vertex illustration DAG on `Fin 7` (`X₀ = 0, …, X₆ = 6`) shared by the root-confounder
and intermediate-confounder examples, with directed edges `1 → 0`, `1 → 2`, `1 → 5`, `2 → 0`,
`2 → 4`, `0 → 4`, `5 → 3`, `5 → 4`, `6 → 3`, `6 → 4`, and `3 → 4`. -/
def fig45DAG : Digraph (Fin 7) where
  Adj u v :=
    (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 4) ∨ (u = 0 ∧ v = 4) ∨ (u = 5 ∧ v = 3) ∨ (u = 5 ∧ v = 4) ∨
    (u = 6 ∧ v = 3) ∨ (u = 6 ∧ v = 4) ∨ (u = 3 ∧ v = 4)
/-- Definitional equation for `fig45DAG`. -/
lemma fig45DAG_def :
    fig45DAG =
      ⟨fun u v ↦
        (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 0) ∨
        (u = 2 ∧ v = 4) ∨ (u = 0 ∧ v = 4) ∨ (u = 5 ∧ v = 3) ∨ (u = 5 ∧ v = 4) ∨
        (u = 6 ∧ v = 3) ∨ (u = 6 ∧ v = 4) ∨ (u = 3 ∧ v = 4)⟩ := by rfl
/-- Adjacency characterization for `fig45DAG`. -/
@[simp, grind =] theorem fig45DAG_adj (u v : Fin 7) :
    fig45DAG.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 4) ∨ (u = 0 ∧ v = 4) ∨ (u = 5 ∧ v = 3) ∨ (u = 5 ∧ v = 4) ∨
      (u = 6 ∧ v = 3) ∨ (u = 6 ∧ v = 4) ∨ (u = 3 ∧ v = 4) := .rfl
/-- `fig45DAG` is acyclic. -/
theorem isAcyclic_fig45DAG : fig45DAG.IsAcyclic :=
  isAcyclic_of_rank (fun | 1 => 0 | 6 => 1 | 2 => 2 | 5 => 3 | 0 => 4 | 3 => 5 | 4 => 6)
    (by simp only [fig45DAG_adj]; decide)
/-- Vertex `1` is a root (source) variable of `fig45DAG`. -/
theorem isSourceVertex_fig45DAG_one : IsSourceVertex fig45DAG 1 :=
  isSourceVertex_iff.mpr (by simp only [fig45DAG_adj]; decide)
private lemma fig45DAG_reach_invariant {P : Fin 7 → Prop}
    (hP : ∀ u v : Fin 7, fig45DAG.Adj u v → P u → P v) {u v : Fin 7}
    (h : TransGen fig45DAG.Adj u v) (hu : P u) : P v := by
  induction h with | single hadj => exact hP _ _ hadj hu | tail _ hadj ih => exact hP _ _ hadj ih
/-- **Root-confounder illustration (Figure 4)**: hiding the root variable `1` (`X₁`; note that the
source caption writes `$X_0$` while the rendered `ancestral` and `subDAG` panels hide `1`) in
`fig45DAG` yields an ancestral ADMG with bidirected edges `0 ↔ 5` and `2 ↔ 5`, directed edges
`2 → 0`, `2 → 4`, `0 → 4`, `5 → 3`, `5 → 4`, `6 → 3`, `6 → 4`, `3 → 4`, no bidirected edge
`0 ↔ 2`, and `1` completely marginalized out. -/
theorem dagToAncestralADMG_fig45DAG_root_properties :
    (dagToAncestralADMG fig45DAG {1}).IsAncestral ∧
      (dagToAncestralADMG fig45DAG {1}).bidirected.Adj 0 5 ∧
      (dagToAncestralADMG fig45DAG {1}).bidirected.Adj 2 5 ∧
      ¬ (dagToAncestralADMG fig45DAG {1}).bidirected.Adj 0 2 ∧
      (dagToAncestralADMG fig45DAG {1}).directed.Adj 2 0 ∧
      (dagToAncestralADMG fig45DAG {1}).directed.Adj 2 4 ∧
      (dagToAncestralADMG fig45DAG {1}).directed.Adj 0 4 ∧
      (dagToAncestralADMG fig45DAG {1}).directed.Adj 5 3 ∧
      (dagToAncestralADMG fig45DAG {1}).directed.Adj 5 4 ∧
      (dagToAncestralADMG fig45DAG {1}).directed.Adj 6 3 ∧
      (dagToAncestralADMG fig45DAG {1}).directed.Adj 6 4 ∧
      (dagToAncestralADMG fig45DAG {1}).directed.Adj 3 4 ∧
      ∀ u : Fin 7,
        ¬ (dagToAncestralADMG fig45DAG {1}).directed.Adj 1 u ∧
        ¬ (dagToAncestralADMG fig45DAG {1}).directed.Adj u 1 ∧
        ¬ (dagToAncestralADMG fig45DAG {1}).bidirected.Adj 1 u := by
  have hL : ∀ u v : Fin 7, fig45DAG.Adj u v →
      (u = 2 ∨ u = 0 ∨ u = 4) → (v = 2 ∨ v = 0 ∨ v = 4) := by simp only [fig45DAG_adj]; decide
  have hR : ∀ u v : Fin 7, fig45DAG.Adj u v →
      (u = 5 ∨ u = 3 ∨ u = 4) → (v = 5 ∨ v = 3 ∨ v = 4) := by simp only [fig45DAG_adj]; decide
  refine ⟨isAncestral_dagToAncestralADMG isAcyclic_fig45DAG {1},
    ⟨by decide, by decide, by decide, ⟨1, rfl, .direct (by simp), .direct (by simp)⟩,
      fun h ↦ by have := fig45DAG_reach_invariant hL h (by decide); revert this; decide,
      fun h ↦ by have := fig45DAG_reach_invariant hR h (by decide); revert this; decide⟩,
    ⟨by decide, by decide, by decide, ⟨1, rfl, .direct (by simp), .direct (by simp)⟩,
      fun h ↦ by have := fig45DAG_reach_invariant hL h (by decide); revert this; decide,
      fun h ↦ by have := fig45DAG_reach_invariant hR h (by decide); revert this; decide⟩,
    fun h ↦ h.2.2.2.2.2 (.single (by simp)),
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    ⟨by decide, by decide, by decide, .inl (.direct (by simp))⟩,
    fun u ↦ ⟨fun h ↦ h.1 rfl, fun h ↦ h.2.1 rfl, fun h ↦ h.1 rfl⟩⟩
/-- **Intermediate-confounder illustration (Figure 5)**: hiding the intermediate confounders `2`
and `5` (`{X₂, X₅}`, both children of observed `X₁ = 1`) in `fig45DAG` yields an ancestral ADMG
with directed edges `1 → 0`, `1 → 3`, `1 → 4`, `0 → 4`, `3 → 4`, `6 → 3`, `6 → 4`, zero bidirected
edges, and `{2, 5}` marginalized out. -/
theorem dagToAncestralADMG_fig45DAG_intermediate_properties :
    (dagToAncestralADMG fig45DAG {2, 5}).IsAncestral ∧
      (dagToAncestralADMG fig45DAG {2, 5}).directed.Adj 1 0 ∧
      (dagToAncestralADMG fig45DAG {2, 5}).directed.Adj 1 3 ∧
      (dagToAncestralADMG fig45DAG {2, 5}).directed.Adj 1 4 ∧
      (dagToAncestralADMG fig45DAG {2, 5}).directed.Adj 0 4 ∧
      (dagToAncestralADMG fig45DAG {2, 5}).directed.Adj 3 4 ∧
      (dagToAncestralADMG fig45DAG {2, 5}).directed.Adj 6 3 ∧
      (dagToAncestralADMG fig45DAG {2, 5}).directed.Adj 6 4 ∧
      ∀ u v : Fin 7, ¬ (dagToAncestralADMG fig45DAG {2, 5}).bidirected.Adj u v := by
  have h2 : ∀ w : Fin 7, fig45DAG.Adj 2 w → w = 0 ∨ w = 4 := by simp only [fig45DAG_adj]; decide
  have h5 : ∀ w : Fin 7, fig45DAG.Adj 5 w → w = 3 ∨ w = 4 := by simp only [fig45DAG_adj]; decide
  have h2_out : ∀ {x : Fin 7}, HasLatentMediatedPath fig45DAG {2, 5} 2 x → x = 0 ∨ x = 4 := by
    intro x hx; cases hx with
    | direct hadj => exact h2 x hadj
    | @step _ m _ hm h2m _ => rcases h2 m h2m with rfl | rfl <;> simp at hm
  have h5_out : ∀ {x : Fin 7}, HasLatentMediatedPath fig45DAG {2, 5} 5 x → x = 3 ∨ x = 4 := by
    intro x hx; cases hx with
    | direct hadj => exact h5 x hadj
    | @step _ m _ hm h5m _ => rcases h5 m h5m with rfl | rfl <;> simp at hm
  refine ⟨isAncestral_dagToAncestralADMG isAcyclic_fig45DAG {2, 5},
    ⟨by simp, by simp, by decide, .inl (.direct (by simp))⟩,
    ⟨by simp, by simp, by decide, .inl (.step (h := 5) (by simp) (by simp) (.direct (by simp)))⟩,
    ⟨by simp, by simp, by decide, .inl (.step (h := 5) (by simp) (by simp) (.direct (by simp)))⟩,
    ⟨by simp, by simp, by decide, .inl (.direct (by simp))⟩,
    ⟨by simp, by simp, by decide, .inl (.direct (by simp))⟩,
    ⟨by simp, by simp, by decide, .inl (.direct (by simp))⟩,
    ⟨by simp, by simp, by decide, .inl (.direct (by simp))⟩, ?_⟩
  intro u v ⟨_, _, hne, ⟨h, hh, hhu, hhv⟩, hnuv, hnvu⟩
  rcases hh with rfl | rfl
  · rcases h2_out hhu with rfl | rfl <;> rcases h2_out hhv with rfl | rfl
    exacts [hne rfl, hnuv (.single (by simp)), hnvu (.single (by simp)), hne rfl]
  · rcases h5_out hhu with rfl | rfl <;> rcases h5_out hhv with rfl | rfl
    exacts [hne rfl, hnuv (.single (by simp)), hnvu (.single (by simp)), hne rfl]

end BlockHierarchicalAndAlgorithm1

end Papers.arxiv_2503_09194
