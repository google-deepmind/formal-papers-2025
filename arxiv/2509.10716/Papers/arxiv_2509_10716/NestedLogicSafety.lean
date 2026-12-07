module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Haejoon Lee, Tamas G. Molnar,
   Dimitra Panagou, Aaron D. Ames, "Combinatorial Control Barrier Functions: Nested Boolean and
   p-choose-r Compositions of Safety Constraints", arXiv:2509.10716 (v2),
   https://arxiv.org/abs/2509.10716, DOI: https://doi.org/10.1109/LCSYS.2025.3640191. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10716.CombinatorialCBFQP

/-!
# Section IV: Nested Combinatorial Logic (Theorem 2) and MCBF Eigenvalue Composition

Formalizes Section IV (Nested Logic for Safety Constraints) of Ong, Lee, Molnar, Panagou, and Ames
(`arXiv:2509.10716v2`), proved under standard Lean axioms:

1. **Two-Level Nested Combinatorial CBFs (Eq. (19)) and Example 3 (L-Shaped Region, Eq. (20),
   Fig. 2(d))**:
   - First-level group operators
     $h_i^1(\mathbf{x}) = \max^{r_i^1} \{h_k(\mathbf{x})\}_{k \in \mathcal{I}_i}$
     (`firstLevelNestedCBF`) and second-level combination
     $h(\mathbf{x}) = \max^{r^2} \{h_i^1(\mathbf{x})\}_{i=1}^{p^2}$ (`twoLevelNestedCBF`,
     Eq. (19)), with exact two-level counting characterization `mem_safeSet_twoLevelNestedCBF_iff`.
   - Example 3 (`planarLShapePrimBarriers`, `planarLShapeLevel1`, `planarLShapeCBF`, Eq. (20),
     Fig. 2(d)): $2$-choose-$2$ (AND) combination of a $4$-choose-$4$ rectangle and a $2$-choose-$1$
     corner, bridged explicitly to `twoLevelNestedCBF` via `planarLShapeCBF_eq_twoLevelNestedCBF`,
     with exact safe-set equivalence `mem_safeSet_planarLShapeCBF_iff` and strict inclusion
     witnesses `planarLShape_nonempty_and_strictSubset_rectangle`.
2. **Multi-Level ($M$-Level) Nested Logic (Eq. (21)) and Theorem 2 (Nested Logic Safety)**:
   - Inductive representation `NestedLogicTree p` and level-indexed hierarchy `NestedLevelStep` /
     `NestedLevelTower` (Eq. (21), with index subsets $I_i^\ell \subseteq [p^{\ell-1}]$ of size
     $p_i^\ell \le p^{\ell-1}$), bridged by `NestedLevelTower.evalLevel_eq_toTrees_eval` and
     `NestedLevelTower.topCBF_eq_evalFn`.
   - Structural induction properties of `NestedLogicTree.eval`: monotonicity (`eval_mono`),
     primitive attainment (`exists_prim_eq_eval`), continuity (`continuous_evalFn`), and the 3-part
     local active-primitive separation sandwich lemma (`eval_active_sandwich`).
   - Right Dini derivative chain rule `dini_evalFn_comp_sandwich`, classical trajectory derivative
     convex-hull inclusion `deriv_evalFn_comp_mem_convexHull_barrierDeriv`, and **Theorem 2 (Nested
     Logic Safety)** (`nestedLogicSafety_isForwardInvariantOn`,
     `nestedLogicSafety_slater_and_cbfQP`, `NestedLevelTower.isForwardInvariantOn_topCBF`,
     `NestedLevelTower.slater_and_cbfQP_topCBF`): any continuous state-feedback controller
     satisfying the $p$ primitive barrier conditions (16) with pivot $h = h_1^M$ renders
     $\mathcal{C} = \{h_1^M \ge 0\}$ forward invariant, and the combinatorial CBF-QP (18) is
     continuous and renders $\mathcal{C}$ forward invariant on the open Slater neighborhood.
3. **Remark 2 (Logical Composition of MCBFs via Eigenvalue Sorting, p. 4)**:
   - Eigenvalue sorting of primitive MCBFs $\{\mathbf{H}_k\}_{k=1}^p$: standard MCBF as minimum
     eigenvalue ($\max^d = \min$, AND) and Indefinite-MCBF as maximum eigenvalue ($\max^1 = \max$,
     OR) at the first level of a nested combinatorial CBF (`mcbfFirstLevelAnd`,
     `mcbfFirstLevelOr`, `mem_safeSet_maxR_mcbfFirstLevelAnd_iff`,
     `mem_safeSet_maxR_mcbfFirstLevelOr_iff`).
-/

public section

namespace Papers.arxiv_2509_10716

noncomputable section

open Filter Finset Function Metric Set Topology
open scoped InnerProductSpace Matrix

/-! ## 1. Two-Level Nested Logic (Eq. (19)) and Example 3 (L-Shaped Region, Eq. (20)) -/

section TwoLevelNestedLogic

variable {n p p₂ : ℕ}

/-- First-level combinatorial CBF
$h_i^1(\mathbf{x}) = \max^{r_i^1} \{h_k(\mathbf{x})\}_{k \in \mathcal{I}_i}$
in a two-level nested composition (Eq. (19)). -/
def firstLevelNestedCBF {p₁ : Fin p₂ → ℕ}
    (I₁ : ∀ i : Fin p₂, Fin (p₁ i) ↪ Fin p)
    (r₁ : ∀ i : Fin p₂, Fin (p₁ i))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin p₂) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  maxR (r₁ i) (fun k ↦ h (I₁ i k)) x

theorem firstLevelNestedCBF_def {p₁ : Fin p₂ → ℕ}
    (I₁ : ∀ i : Fin p₂, Fin (p₁ i) ↪ Fin p)
    (r₁ : ∀ i : Fin p₂, Fin (p₁ i))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin p₂) (x : EuclideanSpace ℝ (Fin n)) :
    firstLevelNestedCBF I₁ r₁ h i x = maxR (r₁ i) (fun k ↦ h (I₁ i k)) x := by
  rfl

/-- Two-level nested combinatorial CBF
$h(\mathbf{x}) = \max^{r^2} \{h_i^1(\mathbf{x})\}_{i=1}^{p^2}$ combining $p^2$ first-level
$p_i^1$-choose-$r_i^1$ combinations of primitive CBFs $\{h_k\}_{k=1}^p$ (Eq. (19)). -/
def twoLevelNestedCBF {p₁ : Fin p₂ → ℕ}
    (I₁ : ∀ i : Fin p₂, Fin (p₁ i) ↪ Fin p)
    (r₁ : ∀ i : Fin p₂, Fin (p₁ i))
    (r₂ : Fin p₂)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  maxR r₂ (firstLevelNestedCBF I₁ r₁ h) x

theorem twoLevelNestedCBF_def {p₁ : Fin p₂ → ℕ}
    (I₁ : ∀ i : Fin p₂, Fin (p₁ i) ↪ Fin p)
    (r₁ : ∀ i : Fin p₂, Fin (p₁ i))
    (r₂ : Fin p₂)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    twoLevelNestedCBF I₁ r₁ r₂ h x = maxR r₂ (firstLevelNestedCBF I₁ r₁ h) x := by
  rfl

/-- **Exact safe-set characterization for two-level nested logic (Eq. (19))**:
$\mathbf{x} \in \{h \ge 0\}$ if and only if at least $r^2 + 1$ of the $p^2$ first-level
groups $\mathcal{I}_i$ have at least $r_i^1 + 1$ satisfied primitive constraints
$h_k(\mathbf{x}) \ge 0$. -/
theorem mem_safeSet_twoLevelNestedCBF_iff {p₁ : Fin p₂ → ℕ}
    (I₁ : ∀ i : Fin p₂, Fin (p₁ i) ↪ Fin p)
    (r₁ : ∀ i : Fin p₂, Fin (p₁ i))
    (r₂ : Fin p₂)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ODE.superlevelSafeSet (twoLevelNestedCBF I₁ r₁ r₂ h) ↔
      r₂.val + 1 ≤
        (Finset.univ.filter fun i : Fin p₂ ↦
          (r₁ i).val + 1 ≤
            (Finset.univ.filter fun k : Fin (p₁ i) ↦ 0 ≤ h (I₁ i k) x).card).card := by
  have heq : twoLevelNestedCBF I₁ r₁ r₂ h = maxR r₂ (firstLevelNestedCBF I₁ r₁ h) := by
    funext y; exact twoLevelNestedCBF_def I₁ r₁ r₂ h y
  rw [heq, mem_safeSet_maxR_iff]
  suffices (Finset.univ.filter fun i : Fin p₂ ↦ 0 ≤ firstLevelNestedCBF I₁ r₁ h i x) =
      Finset.univ.filter (fun i : Fin p₂ ↦
        (r₁ i).val + 1 ≤
          (Finset.univ.filter fun k : Fin (p₁ i) ↦ 0 ≤ h (I₁ i k) x).card) by
    rw [this]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, firstLevelNestedCBF_def]
  exact le_maxR_iff_card_ge (r₁ i) (fun k ↦ h (I₁ i k)) x 0

/-- Six primitive planar barriers $\{h_k\}_{k=1}^6$ for Example 3 (L-shaped region, Eq. (20),
Fig. 2(d)):
- $h_1, \dots, h_4$ are the four rectangle walls of `planarBoxBarriers` (Fig. 2(b)),
- $h_5, h_6$ are the two inner corner half-plane barriers of `planarCornerBarriers` (Fig. 2(a)). -/
def planarLShapePrimBarriers : Fin 6 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![planarBoxBarriers 0, planarBoxBarriers 1, planarBoxBarriers 2, planarBoxBarriers 3,
    planarCornerBarriers 0, planarCornerBarriers 1]

theorem planarLShapePrimBarriers_def :
    planarLShapePrimBarriers =
      ![planarBoxBarriers 0, planarBoxBarriers 1, planarBoxBarriers 2, planarBoxBarriers 3,
        planarCornerBarriers 0, planarCornerBarriers 1] := by
  rfl

/-- First-level CBFs $h_1^1(\mathbf{x}) = \max^4 \{h_k(\mathbf{x})\}_{k=1}^4$ (rectangle) and
$h_2^1(\mathbf{x}) = \max^1 \{h_k(\mathbf{x})\}_{k=5}^6$ (corner) in Example 3 (Eq. (20)). -/
def planarLShapeLevel1 : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![maxR (3 : Fin 4) planarBoxBarriers, maxR (0 : Fin 2) planarCornerBarriers]

theorem planarLShapeLevel1_def :
    planarLShapeLevel1 =
      ![maxR (3 : Fin 4) planarBoxBarriers, maxR (0 : Fin 2) planarCornerBarriers] := by
  rfl

/-- **Example 3 (Two-Level Nested L-Shaped CBF, Eq. (20), Fig. 2(d))**:
$h(\mathbf{x}) = \max^2 \{h_1^1(\mathbf{x}), h_2^1(\mathbf{x})\}$, a $2$-choose-$2$ (AND)
combination of the $4$-choose-$4$ rectangle and the $2$-choose-$1$ corner. -/
def planarLShapeCBF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  maxR (1 : Fin 2) planarLShapeLevel1 x

theorem planarLShapeCBF_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarLShapeCBF x = maxR (1 : Fin 2) planarLShapeLevel1 x := by
  rfl

/-- **Faithfulness bridge for Example 3 (Eq. (20) as an instance of Eq. (19))**:
`planarLShapeCBF` equals `twoLevelNestedCBF I₁ r₁ (1 : Fin 2) planarLShapePrimBarriers` for the
explicit group embeddings $\mathcal{I}_1 = \{1, 2, 3, 4\} \hookrightarrow [6]$,
$\mathcal{I}_2 = \{5, 6\} \hookrightarrow [6]$ and ranks $r_1^1 = 4$ (`3 : Fin 4`),
$r_2^1 = 1$ (`0 : Fin 2`), $r^2 = 2$ (`1 : Fin 2`). -/
theorem planarLShapeCBF_eq_twoLevelNestedCBF :
    let I₁ : ∀ i : Fin 2, Fin (![4, 2] i) ↪ Fin 6 := fun i ↦
      match i with
      | ⟨0, _⟩ =>
        ⟨fun k ↦ ⟨k.val, by have := k.isLt; simp at this; omega⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      | ⟨1, _⟩ =>
        ⟨fun k ↦ ⟨k.val + 4, by have := k.isLt; simp at this; omega⟩,
          fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let r₁ : ∀ i : Fin 2, Fin (![4, 2] i) := fun i ↦
      match i with
      | ⟨0, _⟩ => (3 : Fin 4)
      | ⟨1, _⟩ => (0 : Fin 2)
    planarLShapeCBF = twoLevelNestedCBF I₁ r₁ (1 : Fin 2) planarLShapePrimBarriers := by
  intro I₁ r₁
  funext x
  rw [planarLShapeCBF_def, twoLevelNestedCBF_def]
  congr 1
  funext i y
  fin_cases i
  · rw [planarLShapeLevel1_def, firstLevelNestedCBF_def]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    congr 1
    funext k
    fin_cases k <;> (rw [planarLShapePrimBarriers_def]; rfl)
  · rw [planarLShapeLevel1_def, firstLevelNestedCBF_def]
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    funext k
    fin_cases k <;> (rw [planarLShapePrimBarriers_def]; rfl)

/-- **Exact characterization of the L-shaped safe set in Example 3 (Eq. (20), Fig. 2(d))**:
$\mathbf{x} \in \{\mathrm{planarLShapeCBF} \ge 0\}$ if and only if $\mathbf{x}$ lies in the
intersection of the rectangle $[-1, 1]^2$ and the corner $\{x_1 \le 0\} \cup \{x_2 \le 0\}$. -/
theorem mem_safeSet_planarLShapeCBF_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ODE.superlevelSafeSet planarLShapeCBF ↔
      (|x.ofLp 0| ≤ 1 ∧ |x.ofLp 1| ≤ 1) ∧ (x.ofLp 0 ≤ 0 ∨ x.ofLp 1 ≤ 0) := by
  rw [ODE.mem_superlevelSafeSet_iff, planarLShapeCBF_def, maxR_fin2_one_eq_min, le_min_iff]
  simp only [planarLShapeLevel1_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← ODE.mem_superlevelSafeSet_iff, mem_safeSet_planarRectangle_iff,
    mem_safeSet_planarCorner_iff]

/-- Non-emptiness and strict inclusion of the L-shaped safe set inside the rectangle (Fig. 2(d) vs
Fig. 2(b)): the three L-arms $(-1/2, -1/2)$, $(-1/2, 1/2)$, and $(1/2, -1/2)$ lie in the L-shaped
safe set, whereas $(1/2, 1/2)$ lies in the rectangle but outside the L-shape. -/
theorem planarLShape_nonempty_and_strictSubset_rectangle :
    ODE.superlevelSafeSet planarLShapeCBF ⊆
      ODE.superlevelSafeSet (maxR (3 : Fin 4) planarBoxBarriers) ∧
    WithLp.toLp 2 ![-1 / 2, -1 / 2] ∈ ODE.superlevelSafeSet planarLShapeCBF ∧
    WithLp.toLp 2 ![-1 / 2, 1 / 2] ∈ ODE.superlevelSafeSet planarLShapeCBF ∧
    WithLp.toLp 2 ![1 / 2, -1 / 2] ∈ ODE.superlevelSafeSet planarLShapeCBF ∧
    (WithLp.toLp 2 ![1 / 2, 1 / 2] ∈
        ODE.superlevelSafeSet (maxR (3 : Fin 4) planarBoxBarriers) ∧
      WithLp.toLp 2 ![1 / 2, 1 / 2] ∉ ODE.superlevelSafeSet planarLShapeCBF) := by
  refine ⟨fun x hx ↦ (mem_safeSet_planarRectangle_iff x).mpr
    ((mem_safeSet_planarLShapeCBF_iff x).mp hx).1, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · rw [mem_safeSet_planarLShapeCBF_iff]; norm_num
  · rw [mem_safeSet_planarLShapeCBF_iff]; norm_num
  · rw [mem_safeSet_planarLShapeCBF_iff]; norm_num
  · rw [mem_safeSet_planarRectangle_iff]; norm_num
  · rw [mem_safeSet_planarLShapeCBF_iff]; norm_num

end TwoLevelNestedLogic

/-! ## 2. $M$-Level Nested Logic (Eq. (21)) and Theorem 2 (Nested Logic Safety) -/

section MultiLevelNestedLogic

/-- Inductive syntax tree of an arbitrary multi-level nested $p_i^\ell$-choose-$r_i^\ell$ logical
combination over $p$ primitive constraints $\{h_k\}_{k=1}^p$ (Eq. (21)):
- `prim k` evaluates the primitive constraint $h_k^0 = h_k$,
- `pChooseR r children` evaluates $\max^{r+1} \{h_j^{\ell-1}\}_{j=1}^q$ across $q$
  sub-constraints. -/
inductive NestedLogicTree (p : ℕ) : Type
  | prim (k : Fin p) : NestedLogicTree p
  | pChooseR {q : ℕ} (r : Fin q) (children : Fin q → NestedLogicTree p) : NestedLogicTree p

namespace NestedLogicTree

variable {n m p : ℕ}

/-- Pointwise evaluation of a `NestedLogicTree p` on a tuple of primitive constraint values
$v : \mathrm{Fin}\ p \to \mathbb{R}$ (Eq. (21)). -/
def eval : NestedLogicTree p → (Fin p → ℝ) → ℝ
  | .prim k, v => v k
  | .pChooseR r children, v => TauCeti.decSort (fun i ↦ eval (children i) v) r

@[simp]
theorem eval_prim (k : Fin p) (v : Fin p → ℝ) :
    (NestedLogicTree.prim k).eval v = v k := by
  rfl

@[simp]
theorem eval_pChooseR {q : ℕ} (r : Fin q) (children : Fin q → NestedLogicTree p)
    (v : Fin p → ℝ) :
    (NestedLogicTree.pChooseR r children).eval v =
      TauCeti.decSort (fun i ↦ (children i).eval v) r := by
  rfl

/-- State-space function $h(\mathbf{x})$ obtained by evaluating a `NestedLogicTree p` on $p$
primitive functions $h : \mathrm{Fin}\ p \to \mathbb{R}^n \to \mathbb{R}$ (Eq. (21)). -/
def evalFn (T : NestedLogicTree p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  T.eval (fun k ↦ h k x)

theorem evalFn_def (T : NestedLogicTree p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    T.evalFn h x = T.eval (fun k ↦ h k x) := by
  rfl

@[simp]
theorem evalFn_prim (k : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (NestedLogicTree.prim k).evalFn h x = h k x := by
  rfl

@[simp]
theorem evalFn_pChooseR {q : ℕ} (r : Fin q) (children : Fin q → NestedLogicTree p)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (NestedLogicTree.pChooseR r children).evalFn h x =
      maxR r (fun i ↦ (children i).evalFn h) x := by
  rw [evalFn_def, eval_pChooseR, maxR_def]
  rfl

/-- Coordinatewise monotonicity of `NestedLogicTree.eval` in the primitive values. -/
theorem eval_mono (T : NestedLogicTree p) {u v : Fin p → ℝ} (hle : ∀ k, u k ≤ v k) :
    T.eval u ≤ T.eval v := by
  induction T with
  | prim k => exact hle k
  | pChooseR r children ih => exact TauCeti.decSort_mono (fun i ↦ ih i) r

/-- At every primitive value tuple $v : \mathrm{Fin}\ p \to \mathbb{R}$, the nested value
`T.eval v` is attained by at least one primitive coordinate $v(k)$ ($k \in [p]$). -/
theorem exists_prim_eq_eval (T : NestedLogicTree p) (v : Fin p → ℝ) :
    ∃ k : Fin p, v k = T.eval v := by
  induction T with
  | prim k => exact ⟨k, rfl⟩
  | pChooseR r children ih =>
    let i₀ := Tuple.sortDesc (fun i ↦ (children i).eval v) r
    obtain ⟨k, hk⟩ := ih i₀
    refine ⟨k, hk.trans ?_⟩
    simp only [eval_pChooseR, TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply, i₀]

/-- Active primitive index set $\{k \in [p] \mid h_k(\mathbf{x}) = h(\mathbf{x})\}$ at state
$\mathbf{x}$ for a multi-level nested CBF $T$. -/
def activePrimIndices (T : NestedLogicTree p)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin p) :=
  Finset.univ.filter fun k : Fin p ↦ h k x = T.evalFn h x

theorem activePrimIndices_def (T : NestedLogicTree p)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    T.activePrimIndices h x = Finset.univ.filter fun k : Fin p ↦ h k x = T.evalFn h x := by
  rfl

@[simp, grind =]
theorem mem_activePrimIndices_iff {T : NestedLogicTree p}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {k : Fin p} :
    k ∈ T.activePrimIndices h x ↔ h k x = T.evalFn h x := by
  simp [activePrimIndices_def]

/-- By `exists_prim_eq_eval`, `T.activePrimIndices h x` is nonempty at every state $\mathbf{x}$. -/
theorem activePrimIndices_nonempty (T : NestedLogicTree p)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (T.activePrimIndices h x).Nonempty := by
  obtain ⟨k, hk⟩ := T.exists_prim_eq_eval (fun k ↦ h k x)
  exact ⟨k, mem_activePrimIndices_iff.mpr hk⟩

/-- If every primitive function $h_k$ is continuous, then the nested function `T.evalFn h` is
continuous. -/
theorem continuous_evalFn (T : NestedLogicTree p)
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ k, Continuous (h k)) :
    Continuous (T.evalFn h) := by
  induction T with
  | prim k =>
    have heq : (NestedLogicTree.prim k).evalFn h = h k := funext fun x ↦ evalFn_prim k h x
    rw [heq]; exact hh k
  | pChooseR r children ih =>
    have heq : (NestedLogicTree.pChooseR r children).evalFn h =
        maxR r (fun i ↦ (children i).evalFn h) :=
      funext fun x ↦ evalFn_pChooseR r children h x
    rw [heq]; exact continuous_maxR r ih

private lemma le_decSort_iff_card_ge {q : ℕ} (r : Fin q) (a : Fin q → ℝ) (t : ℝ) :
    t ≤ TauCeti.decSort a r ↔ r.val + 1 ≤ (Finset.univ.filter fun i : Fin q ↦ t ≤ a i).card := by
  simpa [maxR_def] using
    le_maxR_iff_card_ge r (fun i _ ↦ a i) (0 : EuclideanSpace ℝ (Fin 1)) t

/-- **Inductive Active-Primitive Separation Sandwich Lemma (Key step in the proof of Theorem 2,
p. 4)**:
Fix a reference tuple $v_0 : \mathrm{Fin}\ p \to \mathbb{R}$, a level value $c \in \mathbb{R}$, and
any perturbation $v : \mathrm{Fin}\ p \to \mathbb{R}$ and bounds $m \le M$ such that:
1. For all $k \in [p]$ with $v_0(k) = c$, $m \le v(k) \le M$;
2. For all $i \in [p]$ with $c < v_0(i)$, $M < v(i)$;
3. For all $l \in [p]$ with $v_0(l) < c$, $v(l) < m$.
Then for **every** nested logic tree `T : NestedLogicTree p`:
- If $c < T.\mathrm{eval}\ v_0$, then $M < T.\mathrm{eval}\ v$;
- If $T.\mathrm{eval}\ v_0 < c$, then $T.\mathrm{eval}\ v < m$;
- If $T.\mathrm{eval}\ v_0 = c$, then $m \le T.\mathrm{eval}\ v \le M$. -/
theorem eval_active_sandwich (T : NestedLogicTree p)
    {v₀ v : Fin p → ℝ} {c m M : ℝ} (hmM : m ≤ M)
    (hEq : ∀ k : Fin p, v₀ k = c → m ≤ v k ∧ v k ≤ M)
    (hGt : ∀ i : Fin p, c < v₀ i → M < v i)
    (hLt : ∀ l : Fin p, v₀ l < c → v l < m) :
    (c < T.eval v₀ → M < T.eval v) ∧
    (T.eval v₀ < c → T.eval v < m) ∧
    (T.eval v₀ = c → m ≤ T.eval v ∧ T.eval v ≤ M) := by
  induction T with
  | prim k =>
    exact ⟨hGt k, hLt k, hEq k⟩
  | @pChooseR q r children ih =>
    let a₀ : Fin q → ℝ := fun i ↦ (children i).eval v₀
    let a : Fin q → ℝ := fun i ↦ (children i).eval v
    have hge_m : ∀ i : Fin q, c ≤ a₀ i → m ≤ a i := fun i hi ↦ by
      rcases hi.lt_or_eq with hgt | heq
      · exact hmM.trans ((ih i).1 hgt).le
      · exact ((ih i).2.2 heq.symm).1
    have hle_M : ∀ i : Fin q, a₀ i ≤ c → a i ≤ M := fun i hi ↦ by
      rcases hi.lt_or_eq with hlt | heq
      · exact ((ih i).2.1 hlt).le.trans hmM
      · exact ((ih i).2.2 heq).2
    refine ⟨fun hgt_root ↦ ?_, fun hlt_root ↦ ?_, fun heq_root ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin q, TauCeti.decSort a₀ r = a₀ k₀ :=
        ⟨Tuple.sortDesc a₀ r, by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl⟩
      have hcard₀ : r.val + 1 ≤ (Finset.univ.filter fun i : Fin q ↦ a₀ k₀ ≤ a₀ i).card :=
        (le_decSort_iff_card_ge r a₀ (a₀ k₀)).mp hk₀.symm.le
      have hne_S : (Finset.univ.filter fun i : Fin q ↦ a₀ k₀ ≤ a₀ i).Nonempty :=
        Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos r.val) hcard₀)
      let μ := (Finset.univ.filter fun i : Fin q ↦ a₀ k₀ ≤ a₀ i).inf' hne_S a
      obtain ⟨i_min, hi_min, hμ_eq⟩ := Finset.exists_mem_eq_inf' hne_S a
      have hgt_dec : c < TauCeti.decSort a₀ r := hgt_root
      have hi_min_gt : c < a₀ i_min :=
        (hgt_dec.trans_eq hk₀).trans_le (Finset.mem_filter.mp hi_min).2
      have hM_lt_μ : M < μ := by
        rw [show μ = a i_min from hμ_eq]; exact (ih i_min).1 hi_min_gt
      have hsub : (Finset.univ.filter fun i : Fin q ↦ a₀ k₀ ≤ a₀ i) ⊆
          Finset.univ.filter (fun i : Fin q ↦ μ ≤ a i) :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.inf'_le a hi⟩
      have hμ_le_dec : μ ≤ TauCeti.decSort a r :=
        (le_decSort_iff_card_ge r a μ).mpr (hcard₀.trans (Finset.card_le_card hsub))
      exact hM_lt_μ.trans_le hμ_le_dec
    · by_contra hnot
      push Not at hnot
      have hcard_a : r.val + 1 ≤ (Finset.univ.filter fun i : Fin q ↦ m ≤ a i).card :=
        (le_decSort_iff_card_ge r a m).mp hnot
      have hsub : (Finset.univ.filter fun i : Fin q ↦ m ≤ a i) ⊆
          Finset.univ.filter (fun i : Fin q ↦ c ≤ a₀ i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hlt_i
        push Not at hlt_i
        exact not_lt_of_ge hi ((ih i).2.1 hlt_i)
      have h_le_a₀ : c ≤ TauCeti.decSort a₀ r :=
        (le_decSort_iff_card_ge r a₀ c).mpr (hcard_a.trans (Finset.card_le_card hsub))
      exact not_lt_of_ge h_le_a₀ hlt_root
    · have hcard₀ : r.val + 1 ≤ (Finset.univ.filter fun i : Fin q ↦ c ≤ a₀ i).card :=
        (le_decSort_iff_card_ge r a₀ c).mp heq_root.symm.le
      have hsub : (Finset.univ.filter fun i : Fin q ↦ c ≤ a₀ i) ⊆
          Finset.univ.filter (fun i : Fin q ↦ m ≤ a i) :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge_m i (Finset.mem_filter.mp hi).2⟩
      exact (le_decSort_iff_card_ge r a m).mpr (hcard₀.trans (Finset.card_le_card hsub))
    · by_contra hnot
      push Not at hnot
      have hcard_a : r.val + 1 ≤
          (Finset.univ.filter fun i : Fin q ↦ TauCeti.decSort a r ≤ a i).card :=
        (le_decSort_iff_card_ge r a (TauCeti.decSort a r)).mp le_rfl
      have hsub : (Finset.univ.filter fun i : Fin q ↦ TauCeti.decSort a r ≤ a i) ⊆
          VariationalAnalysis.activeGtIdx r (WithLp.toLp 2 a₀) := by
        intro i hi
        rw [VariationalAnalysis.mem_activeGtIdx_iff, VariationalAnalysis.kthLargest_def]
        change (pChooseR r children).eval v₀ < a₀ i
        rw [heq_root]
        by_contra hle_c
        push Not at hle_c
        have hai_le : a i ≤ M := hle_M i hle_c
        have hai_ge : TauCeti.decSort a r ≤ a i := (Finset.mem_filter.mp hi).2
        have hnot' : M < TauCeti.decSort a r := hnot
        linarith
      have hcard_gt := (Finset.card_le_card hsub).trans
        (VariationalAnalysis.activeGtIdx_card_le r (WithLp.toLp 2 a₀))
      omega

private lemma eventually_evalFn_slope_sandwich (T : NestedLogicTree p)
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {d : Fin p → ℝ} {t : ℝ}
    (hd : ∀ k : Fin p, HasDerivWithinAt (h k ∘ x) (d k) (Set.Ici t) t) :
    ∀ᶠ y in 𝓝[>] t,
      (T.activePrimIndices h (x t)).inf' (T.activePrimIndices_nonempty h (x t))
        (fun k ↦ slope (h k ∘ x) t y) ≤ slope (T.evalFn h ∘ x) t y ∧
      slope (T.evalFn h ∘ x) t y ≤
        (T.activePrimIndices h (x t)).sup' (T.activePrimIndices_nonempty h (x t))
          (fun k ↦ slope (h k ∘ x) t y) := by
  set c := T.evalFn h (x t)
  have hne := T.activePrimIndices_nonempty h (x t)
  have hcont : ∀ k : Fin p, Tendsto (h k ∘ x) (𝓝[>] t) (𝓝 (h k (x t))) :=
    fun k ↦ ((hd k).mono Set.Ioi_subset_Ici_self).continuousWithinAt.tendsto
  have h1 : ∀ᶠ y in 𝓝[>] t,
      ∀ i ∈ Finset.univ.filter (fun i : Fin p ↦ c < h i (x t)),
        ∀ k ∈ T.activePrimIndices h (x t), h k (x y) < h i (x y) := by
    rw [Filter.eventually_all_finset]; intro i hi
    rw [Filter.eventually_all_finset]; intro k hk
    have hlt : h k (x t) < h i (x t) := by
      rw [mem_activePrimIndices_iff.mp hk]; exact (Finset.mem_filter.mp hi).2
    exact (hcont k).eventually_lt (hcont i) hlt
  have h2 : ∀ᶠ y in 𝓝[>] t,
      ∀ l ∈ Finset.univ.filter (fun l : Fin p ↦ h l (x t) < c),
        ∀ k ∈ T.activePrimIndices h (x t), h l (x y) < h k (x y) := by
    rw [Filter.eventually_all_finset]; intro l hl
    rw [Filter.eventually_all_finset]; intro k hk
    have hlt : h l (x t) < h k (x t) := by
      rw [mem_activePrimIndices_iff.mp hk]; exact (Finset.mem_filter.mp hl).2
    exact (hcont l).eventually_lt (hcont k) hlt
  filter_upwards [h1, h2, self_mem_nhdsWithin] with y hy1 hy2 (hyt : t < y)
  set m := (T.activePrimIndices h (x t)).inf' hne (fun k ↦ h k (x y))
  set M := (T.activePrimIndices h (x t)).sup' hne (fun k ↦ h k (x y))
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ h k (x y))
  obtain ⟨k₂, hk₂, hk₂_eq⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ h k (x y))
  have hmM : m ≤ M := (Finset.inf'_le _ hk₁).trans (Finset.le_sup' (fun k ↦ h k (x y)) hk₁)
  have hsand := (T.eval_active_sandwich (v₀ := fun k ↦ h k (x t)) (v := fun k ↦ h k (x y))
    (c := c) (m := m) (M := M) hmM
    (fun k hk ↦ ⟨Finset.inf'_le _ (mem_activePrimIndices_iff.mpr hk),
      Finset.le_sup' (fun j ↦ h j (x y)) (mem_activePrimIndices_iff.mpr hk)⟩)
    (fun i hi ↦ by
      rw [show M = h k₂ (x y) from hk₂_eq]
      exact hy1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) k₂ hk₂)
    (fun l hl ↦ by
      rw [show m = h k₁ (x y) from hk₁_eq]
      exact hy2 l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩) k₁ hk₁)).2.2 rfl
  have hpos : 0 < y - t := sub_pos.mpr hyt
  constructor
  · refine (Finset.inf'_le (fun k ↦ slope (h k ∘ x) t y) hk₁).trans ?_
    rw [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right hpos]
    simp only [Function.comp_apply, mem_activePrimIndices_iff.mp hk₁, ← hk₁_eq]
    exact sub_le_sub_right hsand.1 _
  · refine le_trans ?_ (Finset.le_sup' (fun k ↦ slope (h k ∘ x) t y) hk₂)
    rw [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right hpos]
    simp only [Function.comp_apply, mem_activePrimIndices_iff.mp hk₂, ← hk₂_eq]
    exact sub_le_sub_right hsand.2 _

/-- **Right Dini derivative chain rule for multi-level nested logic (Proof of Theorem 2, p. 4)**:
Along any trajectory $\mathbf{x}(t)$ where each primitive $h_k \circ \mathbf{x}$ has right
derivative $d_k$ at $t$, the lower and upper right Dini derivatives of $s \mapsto
T.\mathrm{evalFn}\ h\ (\mathbf{x}(s))$ are sandwiched by the minimum and maximum of $d_k$ over the
active primitive indices $k \in T.\mathrm{activePrimIndices}\ h\ (\mathbf{x}(t))$. -/
theorem dini_evalFn_comp_sandwich (T : NestedLogicTree p)
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {d : Fin p → ℝ} {t : ℝ}
    (hd : ∀ k : Fin p, HasDerivWithinAt (h k ∘ x) (d k) (Set.Ici t) t) :
    (((T.activePrimIndices h (x t)).inf'
        (T.activePrimIndices_nonempty h (x t)) d : ℝ) : EReal) ≤
      Real.lowerRightDini (T.evalFn h ∘ x) t ∧
    Real.upperRightDini (T.evalFn h ∘ x) t ≤
      (((T.activePrimIndices h (x t)).sup'
        (T.activePrimIndices_nonempty h (x t)) d : ℝ) : EReal) := by
  have hne := T.activePrimIndices_nonempty h (x t)
  set m := (T.activePrimIndices h (x t)).inf' hne d
  set M := (T.activePrimIndices h (x t)).sup' hne d
  have hslope : ∀ k : Fin p, Tendsto (slope (h k ∘ x) t) (𝓝[>] t) (𝓝 (d k)) := fun k ↦
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp ((hd k).mono Set.Ioi_subset_Ici_self)
  constructor
  · suffices ∀ ε > (0 : ℝ), ((m - ε : ℝ) : EReal) ≤ Real.lowerRightDini (T.evalFn h ∘ x) t by
      generalize hL : Real.lowerRightDini (T.evalFn h ∘ x) t = L at this
      induction L using EReal.rec with
      | bot =>
        exact False.elim (not_le.mpr (EReal.bot_lt_coe (m - 1)) (this 1 zero_lt_one))
      | top => exact le_top
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        exact le_of_forall_pos_le_add fun ε hε ↦ by
          have h1 := EReal.coe_le_coe_iff.mp (this ε hε)
          linarith
    intro ε hε
    have hall : ∀ᶠ y in 𝓝[>] t, ∀ k ∈ T.activePrimIndices h (x t),
        m - ε < slope (h k ∘ x) t y := by
      rw [Filter.eventually_all_finset]; intro k hk
      have hmk : m - ε < d k := by have := Finset.inf'_le d hk; linarith
      exact (hslope k).eventually (Ioi_mem_nhds hmk)
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_evalFn_slope_sandwich T hd, hall] with y hsand hy
    rw [EReal.coe_le_coe_iff]
    exact (Finset.le_inf' hne _ fun k hk ↦ (hy k hk).le).trans hsand.1
  · suffices ∀ ε > (0 : ℝ), Real.upperRightDini (T.evalFn h ∘ x) t ≤ ((M + ε : ℝ) : EReal) by
      generalize hU : Real.upperRightDini (T.evalFn h ∘ x) t = U at this
      induction U using EReal.rec with
      | bot => exact bot_le
      | top =>
        exact False.elim (not_le.mpr (EReal.coe_lt_top (M + 1)) (this 1 zero_lt_one))
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (this ε hε)
    intro ε hε
    have hall : ∀ᶠ y in 𝓝[>] t, ∀ k ∈ T.activePrimIndices h (x t),
        slope (h k ∘ x) t y < M + ε := by
      rw [Filter.eventually_all_finset]; intro k hk
      have hkM : d k < M + ε := by have := Finset.le_sup' d hk; linarith
      exact (hslope k).eventually (Iio_mem_nhds hkM)
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_evalFn_slope_sandwich T hd, hall] with y hsand hy
    rw [EReal.coe_le_coe_iff]
    exact hsand.2.trans (Finset.sup'_le hne _ fun k hk ↦ (hy k hk).le)

/-- **Classical trajectory derivative convex-hull inclusion for multi-level nested logic (Proof of
Theorem 2, p. 4)**:
Along any trajectory $\mathbf{x}(t)$ where each primitive $h_k \circ \mathbf{x}$ has right
derivative $d_k$ at $t$ and the nested barrier $T.\mathrm{evalFn}\ h \circ \mathbf{x}$ has right
derivative $v$ at $t$, $v$ lies in the convex hull of the active primitive derivatives
$\{d_k \mid k \in T.\mathrm{activePrimIndices}\ h\ (\mathbf{x}(t))\}$. -/
theorem deriv_evalFn_comp_mem_convexHull_barrierDeriv (T : NestedLogicTree p)
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {d : Fin p → ℝ} {t v : ℝ}
    (hd : ∀ k : Fin p, HasDerivWithinAt (h k ∘ x) (d k) (Set.Ici t) t)
    (hv : HasDerivWithinAt (T.evalFn h ∘ x) v (Set.Ici t) t) :
    v ∈ convexHull ℝ (d '' (T.activePrimIndices h (x t) : Set (Fin p))) := by
  have hsand := T.dini_evalFn_comp_sandwich hd
  have hdini := Real.hasDerivWithinAt_Ioi_iff_dini.mp (hv.mono Set.Ioi_subset_Ici_self)
  rw [hdini.2, EReal.coe_le_coe_iff] at hsand
  have hup : v ≤ (T.activePrimIndices h (x t)).sup'
      (T.activePrimIndices_nonempty h (x t)) d := by
    have h2 := hsand.2; rwa [hdini.1, EReal.coe_le_coe_iff] at h2
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf' (T.activePrimIndices_nonempty h (x t)) d
  obtain ⟨k₂, hk₂, hk₂_eq⟩ := Finset.exists_mem_eq_sup' (T.activePrimIndices_nonempty h (x t)) d
  have hseg : v ∈ segment ℝ (d k₁) (d k₂) := by
    rw [segment_eq_Icc (by linarith [hsand.1])]
    exact ⟨by linarith [hsand.1], by linarith [hup]⟩
  have hmem₁ : d k₁ ∈ d '' (T.activePrimIndices h (x t) : Set (Fin p)) := ⟨k₁, hk₁, rfl⟩
  have hmem₂ : d k₂ ∈ d '' (T.activePrimIndices h (x t) : Set (Fin p)) := ⟨k₂, hk₂, rfl⟩
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hmem₁) (subset_convexHull ℝ _ hmem₂) hseg

/-- **Theorem 2 (Nested Logic Safety — Forward Invariance, p. 4)**:
Let $h = T.\mathrm{evalFn}\ h_{\rm prim}$ be constructed from a multi-level nested logical
combination of primitive $C^1$ functions $\{h_k\}_{k=1}^p$ as in (21) and let
$\alpha \in \mathcal{K}^{\rm e}$. Any state-feedback controller
$\mathbf{k} : \mathbb{R}^n \to \mathbb{R}^m$ satisfying the $p$ primitive combinatorial barrier
inequalities (16) on a domain $\mathcal{D}$ with pivot $h$:
$$\dot{h}_k(\mathbf{x}, \mathbf{k}(\mathbf{x})) \ge -\alpha(h(\mathbf{x}) +
|h_k(\mathbf{x}) - h(\mathbf{x})|), \quad \forall k \in [p],$$
renders the nested safe set $\mathcal{C} = \{h \ge 0\}$ forward invariant on $\mathcal{D}$. -/
theorem nestedLogicSafety_isForwardInvariantOn
    (T : NestedLogicTree p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hh : ∀ k, ContDiff ℝ 1 (h k)) (hα : ODE.IsExtendedClassK α)
    (hBC : SatisfiesCombinatorialBarrierCondOn f g h (T.evalFn h) α k_ctrl D) :
    ODE.IsForwardInvariantOn (closedLoopField f g k_ctrl) D
      (ODE.superlevelSafeSet (T.evalFn h)) := by
  intro x₀ hx₀ x hx t ht
  rw [ODE.mem_superlevelSafeSet_iff] at hx₀ ⊢
  have hBC' := (satisfiesCombinatorialBarrierCondOn_def f g h (T.evalFn h) α k_ctrl D).mp hBC
  have hcont : ContinuousOn (T.evalFn h ∘ x) (Set.Ici 0) :=
    (T.continuous_evalFn fun k ↦ (hh k).continuous).continuousOn.comp hx.continuousOn
      (mapsTo_univ _ _)
  refine nonneg_of_lowerRightDini_ge_neg_extendedClassK hcont hα
    (by simpa [hx.apply_zero] using hx₀) (fun s hs _ ↦ ?_) ht
  have hxs : x s ∈ D := hx.mem_domain hs
  have hderiv_x : HasDerivWithinAt x (ctrlAffineSys f g (x s) (k_ctrl (x s))) (Set.Ici s) s := by
    rw [ctrlAffineSys_def, ← closedLoopField_def]
    exact (hx.hasDerivWithinAt hs).mono (Set.Ici_subset_Ici.mpr hs)
  have hd : ∀ k : Fin p,
      HasDerivWithinAt (h k ∘ x) (barrierDeriv f g (h k) (x s) (k_ctrl (x s))) (Set.Ici s) s :=
    fun k ↦ hasDerivWithinAt_comp_of_ctrlAffineSys f g
      ((hh k).differentiable one_ne_zero (x s)) hderiv_x
  have hsand := (T.dini_evalFn_comp_sandwich hd).1
  have hle_inf : -α (T.evalFn h (x s)) ≤
      (T.activePrimIndices h (x s)).inf' (T.activePrimIndices_nonempty h (x s))
        (fun k ↦ barrierDeriv f g (h k) (x s) (k_ctrl (x s))) := by
    refine Finset.le_inf' (T.activePrimIndices_nonempty h (x s)) _ fun k hk ↦ ?_
    have hkeq : h k (x s) = T.evalFn h (x s) := mem_activePrimIndices_iff.mp hk
    have hpiv : pivotShift (T.evalFn h) (h k) (x s) = T.evalFn h (x s) :=
      pivotShift_of_eq hkeq
    simpa only [hpiv] using hBC' (x s) hxs k
  exact (EReal.coe_le_coe_iff.mpr hle_inf).trans hsand

/-- **Theorem 2 (Nested Logic Safety — CBF-QP Slater Neighborhood, Continuity, and Closed-Loop
Invariance, p. 4)**:
If $h = T.\mathrm{evalFn}\ h_{\rm prim}$ is a Combinatorial CBF for the continuous control-affine
system (1) with respect to the $p$ primitive $C^1$ functions $\{h_k\}_{k=1}^p$, and the desired
controller $\mathbf{k}_{\rm d}$ is continuous, then the Slater domain
$\mathcal{D} = \mathrm{combinatorialSlaterSet}\ f\ g\ h\ (T.\mathrm{evalFn}\ h)\ \alpha$
is an open neighborhood of $\mathcal{C} = \{T.\mathrm{evalFn}\ h \ge 0\}$ on which the CBF-QP
controller (18) (with only $p$ primitive constraints) is everywhere feasible, **continuous**,
satisfies (16), and renders $\mathcal{C}$ forward invariant. -/
theorem nestedLogicSafety_slater_and_cbfQP
    (T : NestedLogicTree p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hCBF : IsCombinatorialCBFWithPivot f g h (T.evalFn h) α)
    (hk_des : Continuous k_des) :
    let h_piv := T.evalFn h
    let D := combinatorialSlaterSet f g h h_piv α
    let k_qp := combinatorialCBFQP f g h h_piv α k_des
    IsOpen D ∧
    ODE.superlevelSafeSet h_piv ⊆ D ∧
    ContinuousOn k_qp D ∧
    SatisfiesCombinatorialBarrierCondOn f g h h_piv α k_qp D ∧
    ODE.IsForwardInvariantOn (closedLoopField f g k_qp) D (ODE.superlevelSafeSet h_piv) := by
  intro h_piv D k_qp
  have hCBF' := (isCombinatorialCBFWithPivot_def f g h h_piv α).mp hCBF
  have hpiv_cont : Continuous h_piv := T.continuous_evalFn fun k ↦ (hCBF'.1 k).continuous
  obtain ⟨hop, _, hBC, hsub⟩ := isOpen_combinatorialSlaterSet_and_satisfiesBarrierCond
    hf hg hCBF'.1 hpiv_cont hCBF'.2.1 k_des
  have hcont : ContinuousOn k_qp D :=
    continuousOn_combinatorialCBFQP hf hg hCBF'.1 hpiv_cont hCBF'.2.1 hk_des
  exact ⟨hop, hsub hCBF, hcont, hBC,
    nestedLogicSafety_isForwardInvariantOn T hCBF'.1 hCBF'.2.1 hBC⟩

end NestedLogicTree

/-- Single level step $\ell$ in the level-indexed nested specification (Eq. (21)):
combines $p_{\rm prev} = p^{\ell-1}$ constraints from level $\ell - 1$ into $p_{\rm cur} = p^\ell$
constraints at level $\ell$ via index subsets $I_i^\ell \subseteq [p^{\ell-1}]$ of cardinality
$|I_i^\ell| = p_i^\ell \le p^{\ell-1}$ (`I i : Fin (subSize i) ↪ Fin p_prev`) and ranks
$r_i^\ell \in [p_i^\ell]$ (`r i : Fin (subSize i)`). -/
structure NestedLevelStep (p_prev p_cur : ℕ) where
  /-- Number $p_i^\ell = |I_i^\ell|$ of level-$(\ell-1)$ constraints grouped by node $i$. -/
  subSize : Fin p_cur → ℕ
  /-- Subset cardinality bound $p_i^\ell \le p^{\ell-1}$ (Eq. (21)). -/
  subSize_le : ∀ i : Fin p_cur, subSize i ≤ p_prev
  /-- Injection enumerating the index subset $I_i^\ell \subseteq [p^{\ell-1}]$. -/
  I : ∀ i : Fin p_cur, Fin (subSize i) ↪ Fin p_prev
  /-- Target order-statistic rank $r_i^\ell \in [p_i^\ell]$ for node $i \in [p^\ell]$. -/
  r : ∀ i : Fin p_cur, Fin (subSize i)

namespace NestedLevelStep

variable {p p_prev p_cur : ℕ}

/-- One-step evaluation of level $\ell$:
$h_i^\ell(\mathbf{x}) = \max^{r_i^\ell} \{h_k^{\ell-1}(\mathbf{x})\}_{k \in I_i^\ell}$
(Eq. (21)). -/
def evalStep (step : NestedLevelStep p_prev p_cur) (v_prev : Fin p_prev → ℝ) :
    Fin p_cur → ℝ :=
  fun i ↦ TauCeti.decSort (fun k ↦ v_prev (step.I i k)) (step.r i)

theorem evalStep_def (step : NestedLevelStep p_prev p_cur) (v_prev : Fin p_prev → ℝ)
    (i : Fin p_cur) :
    step.evalStep v_prev i = TauCeti.decSort (fun k ↦ v_prev (step.I i k)) (step.r i) := by
  rfl

/-- One-step tree lifting of level $\ell$. -/
def liftTrees (step : NestedLevelStep p_prev p_cur)
    (trees_prev : Fin p_prev → NestedLogicTree p) :
    Fin p_cur → NestedLogicTree p :=
  fun i ↦ .pChooseR (step.r i) (fun k ↦ trees_prev (step.I i k))

theorem liftTrees_def (step : NestedLevelStep p_prev p_cur)
    (trees_prev : Fin p_prev → NestedLogicTree p) (i : Fin p_cur) :
    step.liftTrees trees_prev i = .pChooseR (step.r i) (fun k ↦ trees_prev (step.I i k)) := by
  rfl

theorem eval_liftTrees (step : NestedLevelStep p_prev p_cur)
    (trees_prev : Fin p_prev → NestedLogicTree p) (v : Fin p → ℝ) (i : Fin p_cur) :
    (step.liftTrees trees_prev i).eval v =
      step.evalStep (fun k ↦ (trees_prev k).eval v) i := by
  rfl

end NestedLevelStep

/-- $M$-level nested logical tower combining $p$ primitive constraints $\{h_k\}_{k=1}^p$ through $M$
levels $\ell \in [M]$ into a single top-level constraint $h(\mathbf{x}) = h_1^M(\mathbf{x})$
(Eq. (21)). -/
inductive NestedLevelTower (p : ℕ) : ℕ → ℕ → Type
  | level0 : NestedLevelTower p 0 p
  | succ {M p_prev p_cur : ℕ} (prev : NestedLevelTower p M p_prev)
      (step : NestedLevelStep p_prev p_cur) : NestedLevelTower p (M + 1) p_cur

namespace NestedLevelTower

variable {n m p : ℕ}

/-- Level-by-level evaluation $h_i^\ell(\mathbf{x})$ of an $M$-level tower on primitive values
$v : \mathrm{Fin}\ p \to \mathbb{R}$, exactly following Eq. (21):
$h_i^0 = h_i$ and $h_i^\ell = \max^{r_i^\ell} \{h_k^{\ell-1}\}_{k \in I_i^\ell}$. -/
def evalLevel {M p_top : ℕ} : NestedLevelTower p M p_top → (Fin p → ℝ) → (Fin p_top → ℝ)
  | .level0, v => v
  | .succ prev step, v => step.evalStep (prev.evalLevel v)

@[simp]
theorem evalLevel_level0 (v : Fin p → ℝ) :
    (NestedLevelTower.level0 (p := p)).evalLevel v = v := by
  rfl

@[simp]
theorem evalLevel_succ {M p_prev p_cur : ℕ} (prev : NestedLevelTower p M p_prev)
    (step : NestedLevelStep p_prev p_cur) (v : Fin p → ℝ) :
    (NestedLevelTower.succ prev step).evalLevel v = step.evalStep (prev.evalLevel v) := by
  rfl

/-- Conversion of each node $i \in [p^M]$ at level $M$ of an Eq. (21) tower into its equivalent
`NestedLogicTree p`. -/
def toTrees {M p_top : ℕ} : NestedLevelTower p M p_top → (Fin p_top → NestedLogicTree p)
  | .level0 => NestedLogicTree.prim
  | .succ prev step => step.liftTrees prev.toTrees

@[simp]
theorem toTrees_level0 :
    (NestedLevelTower.level0 (p := p)).toTrees = NestedLogicTree.prim := by
  rfl

@[simp]
theorem toTrees_succ {M p_prev p_cur : ℕ} (prev : NestedLevelTower p M p_prev)
    (step : NestedLevelStep p_prev p_cur) :
    (NestedLevelTower.succ prev step).toTrees = step.liftTrees prev.toTrees := by
  rfl

/-- Exact agreement between the level-by-level recursion Eq. (21) (`evalLevel`) and
`NestedLogicTree.eval`. -/
theorem evalLevel_eq_toTrees_eval {M p_top : ℕ} (tower : NestedLevelTower p M p_top)
    (v : Fin p → ℝ) (i : Fin p_top) :
    tower.evalLevel v i = (tower.toTrees i).eval v := by
  induction tower with
  | level0 => rfl
  | succ prev step ih =>
    simp only [evalLevel_succ, toTrees_succ, NestedLevelStep.eval_liftTrees]
    have hfun : prev.evalLevel v = fun k ↦ (prev.toTrees k).eval v := funext ih
    rw [hfun]

/-- Top-level function $h(\mathbf{x}) = h_1^M(\mathbf{x})$ of an $M$-level tower with $p^M = 1$
(Eq. (21)). -/
def topCBF {M : ℕ} (tower : NestedLevelTower p M 1)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tower.evalLevel (fun k ↦ h k x) 0

theorem topCBF_def {M : ℕ} (tower : NestedLevelTower p M 1)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tower.topCBF h x = tower.evalLevel (fun k ↦ h k x) 0 := by
  rfl

theorem topCBF_eq_evalFn {M : ℕ} (tower : NestedLevelTower p M 1)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    tower.topCBF h = (tower.toTrees 0).evalFn h := by
  ext x; exact tower.evalLevel_eq_toTrees_eval (fun k ↦ h k x) 0

/-- **Theorem 2 (Nested Logic Safety in Level-Indexed Eq. (21) Form, p. 4)**:
For any $M$-level nested specification `tower : NestedLevelTower p M 1` defined by Eq. (21) with
$h(\mathbf{x}) = h_1^M(\mathbf{x})$, any controller $\mathbf{k}$ satisfying the $p$ primitive
combinatorial barrier inequalities (16) on $\mathcal{D}$ with pivot $h_1^M$ renders the safe set
$\mathcal{C} = \{h_1^M \ge 0\}$ forward invariant on $\mathcal{D}$. -/
theorem isForwardInvariantOn_topCBF {M : ℕ} (tower : NestedLevelTower p M 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hh : ∀ k, ContDiff ℝ 1 (h k)) (hα : ODE.IsExtendedClassK α)
    (hBC : SatisfiesCombinatorialBarrierCondOn f g h (tower.topCBF h) α k_ctrl D) :
    ODE.IsForwardInvariantOn (closedLoopField f g k_ctrl) D
      (ODE.superlevelSafeSet (tower.topCBF h)) := by
  rw [tower.topCBF_eq_evalFn] at hBC ⊢
  exact (tower.toTrees 0).nestedLogicSafety_isForwardInvariantOn hh hα hBC

/-- **Theorem 2 (Full CBF-QP Safety Package in Level-Indexed Eq. (21) Form, p. 4)**:
For any $M$-level nested specification `tower : NestedLevelTower p M 1` whose top-level function
$h(\mathbf{x}) = h_1^M(\mathbf{x})$ is a Combinatorial CBF for the continuous control-affine
system (1) and any continuous desired controller $\mathbf{k}_{\rm d}$, the Slater set
$\mathcal{D} = \mathrm{combinatorialSlaterSet}\ f\ g\ h\ h_1^M\ \alpha$ is an open neighborhood of
$\mathcal{C} = \{h_1^M \ge 0\}$ on which the combinatorial CBF-QP controller (18) is continuous,
satisfies (16), and renders $\mathcal{C}$ forward invariant. -/
theorem slater_and_cbfQP_topCBF {M : ℕ} (tower : NestedLevelTower p M 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {k_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hCBF : IsCombinatorialCBFWithPivot f g h (tower.topCBF h) α)
    (hk_des : Continuous k_des) :
    let h_piv := tower.topCBF h
    let D := combinatorialSlaterSet f g h h_piv α
    let k_qp := combinatorialCBFQP f g h h_piv α k_des
    IsOpen D ∧
    ODE.superlevelSafeSet h_piv ⊆ D ∧
    ContinuousOn k_qp D ∧
    SatisfiesCombinatorialBarrierCondOn f g h h_piv α k_qp D ∧
    ODE.IsForwardInvariantOn (closedLoopField f g k_qp) D (ODE.superlevelSafeSet h_piv) := by
  dsimp only
  rw [tower.topCBF_eq_evalFn] at hCBF ⊢
  exact (tower.toTrees 0).nestedLogicSafety_slater_and_cbfQP hf hg hCBF hk_des

end NestedLevelTower

end MultiLevelNestedLogic

/-! ## 3. Remark 2: Logical Composition of Matrix CBFs via Eigenvalue Sorting (p. 4) -/

section MatrixCBFComposition

variable {n p d : ℕ} [NeZero d]

/-- First-level scalar function induced by a standard MCBF
$\mathbf{H}_k(\mathbf{x}) \in \mathbb{S}^d$ (Remark 2, p. 4): corresponds to enforcing the minimum
($\max^d = \min$, AND) over the eigenvalues of $\mathbf{H}_k(\mathbf{x})$. -/
def mcbfFirstLevelAnd {H : Fin p → EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ k x, (H k x).IsHermitian)
    (k : Fin p) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (hSymm k x).minEigenvalue

theorem mcbfFirstLevelAnd_def {H : Fin p → EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ k x, (H k x).IsHermitian)
    (k : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    mcbfFirstLevelAnd hSymm k x = (hSymm k x).minEigenvalue := by
  rfl

/-- First-level scalar function induced by an Indefinite-MCBF
$\mathbf{H}_k(\mathbf{x}) \in \mathbb{S}^d$ (Remark 2, p. 4): corresponds to enforcing the maximum
($\max^1 = \max$, OR) over the eigenvalues of $\mathbf{H}_k(\mathbf{x})$. -/
def mcbfFirstLevelOr {H : Fin p → EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ k x, (H k x).IsHermitian)
    (k : Fin p) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (hSymm k x).maxEigenvalue

theorem mcbfFirstLevelOr_def {H : Fin p → EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ k x, (H k x).IsHermitian)
    (k : Fin p) (x : EuclideanSpace ℝ (Fin n)) :
    mcbfFirstLevelOr hSymm k x = (hSymm k x).maxEigenvalue := by
  rfl

/-- **Remark 2 ($p$-choose-$r$ composition of standard MCBFs, p. 4)**:
Sorting the minimal eigenvalues of $p$ primitive MCBFs $\{\mathbf{H}_k\}_{k=1}^p$ via $\max^r$
characterizes the exact set of states where at least $r + 1$ matrices satisfy
$\mathbf{H}_k(\mathbf{x}) \succeq 0$. -/
theorem mem_safeSet_maxR_mcbfFirstLevelAnd_iff
    {H : Fin p → EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ k x, (H k x).IsHermitian) (r : Fin p)
    (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun k : Fin p ↦ (H k x).PosSemidef] :
    x ∈ ODE.superlevelSafeSet (maxR r (mcbfFirstLevelAnd hSymm)) ↔
      r.val + 1 ≤ (Finset.univ.filter fun k : Fin p ↦ (H k x).PosSemidef).card := by
  rw [mem_safeSet_maxR_iff, Finset.filter_congr (q := fun k : Fin p ↦ (H k x).PosSemidef)]
  intro k _
  rw [mcbfFirstLevelAnd_def]
  exact (hSymm k x).posSemidef_iff_minEigenvalue_nonneg.symm

/-- **Remark 2 ($p$-choose-$r$ composition of Indefinite-MCBFs, p. 4)**:
Sorting the maximal eigenvalues of $p$ primitive Indefinite-MCBFs $\{\mathbf{H}_k\}_{k=1}^p$ via
$\max^r$ characterizes the exact set of states where at least $r + 1$ matrices satisfy
$\mathbf{H}_k(\mathbf{x}) \not\prec 0$. -/
theorem mem_safeSet_maxR_mcbfFirstLevelOr_iff
    {H : Fin p → EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hSymm : ∀ k x, (H k x).IsHermitian) (r : Fin p)
    (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun k : Fin p ↦ ¬ (-H k x).PosDef] :
    x ∈ ODE.superlevelSafeSet (maxR r (mcbfFirstLevelOr hSymm)) ↔
      r.val + 1 ≤ (Finset.univ.filter fun k : Fin p ↦ ¬ (-H k x).PosDef).card := by
  rw [mem_safeSet_maxR_iff, Finset.filter_congr (q := fun k : Fin p ↦ ¬ (-H k x).PosDef)]
  intro k _
  rw [mcbfFirstLevelOr_def, ← mem_matrixSafeSetOr_iff_maxEigenvalue_nonneg (hSymm k x),
    mem_matrixSafeSetOr_iff]

end MatrixCBFComposition

end

end Papers.arxiv_2509_10716
