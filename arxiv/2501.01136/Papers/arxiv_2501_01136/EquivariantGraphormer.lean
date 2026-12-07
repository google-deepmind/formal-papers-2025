module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Bousias, Stefanos Pertigkiozoglou,
   Kostas Daniilidis, George Pappas, "Symmetries-enhanced Multi-Agent Reinforcement Learning",
   arXiv:2501.01136 (v2), https://arxiv.org/abs/2501.01136. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2501_01136.Defs

/-!
# Group Canonicalization and Equivariant Graphormer

Formalizes Sections 5.1–5.2 (`files/SE3_Transformer.tex:1-25`), the canonicalization proof in
Appendix I (`files/Appendix.tex:77-93`), and the equivariant policy readout and `SE(3)`
proximity neighborhood invariance in Section 6 (`files/Experiments.tex:14-17`) of Nikolaos Bousias,
Stefanos Pertigkiozoglou, Kostas Daniilidis, and George Pappas, *Symmetries-enhanced Multi-Agent
Reinforcement Learning* (`arXiv:2501.01136v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Group canonicalization and local frame transitions**: extended left action on `G × X`,
   `canonicalizeMap`, equivalence between `G`-equivariant maps `G × X → Y` and unconstrained maps
   `X → Y` (`isEquivariant_prod_iff_canonicalize`, `canonicalizeEquiv`), and the tensorial
   local-frame transition identity `changeLocalFrame_eq`.
2. **Equivariant Graph Transformer (`Graphormer`)**: local dot-product softmax attention layers
   (`GraphAttentionLayer`, `attnLogit`, `attnDenom`, `attnWeight`, `localGraphAttention`,
   `graphTransformerUpdate`), canonicalized single-layer and multi-layer updates
   (`equivariantGraphormerLayer`, `equivariantGraphormerStack`), locality on closed neighborhoods
   (`equivariantGraphormerStack_congr_on`), and end-to-end `G`-equivariance together with
   `Equiv.Perm V` node-relabeling equivariance (`TensorialGraph` joint
   `G × Equiv.Perm V`-equivariance).
3. **Section 6 equivariant policy readout and `SE(3)` proximity invariance**: canonicalized mean
   neighbor aggregation (`graphormerMeanNeighborFeature`), full compositional Graphormer readout
   (`graphormerPolicyReadout`), its `G`-equivariance (`isEquivariant_graphormerPolicyReadout`) and
   `Equiv.Perm V` relabeling equivariance (`graphormerPolicyReadout_permuteNodes`), and rigid-motion
   invariance of Euclidean proximity neighborhoods (`proximityNeighbors_rigidMotion`).

## Main declarations

* `Papers.arxiv_2501_01136.isGroupActionMap_extendedProd`,
  `Papers.arxiv_2501_01136.canonicalizeMap`,
  `Papers.arxiv_2501_01136.isEquivariant_prod_iff_canonicalize`,
  `Papers.arxiv_2501_01136.canonicalizeEquiv`,
  `Papers.arxiv_2501_01136.changeLocalFrame_eq`.
* `Papers.arxiv_2501_01136.GraphAttentionLayer`,
  `Papers.arxiv_2501_01136.localGraphAttention`,
  `Papers.arxiv_2501_01136.graphTransformerUpdate`,
  `Papers.arxiv_2501_01136.equivariantGraphormerLayer`,
  `Papers.arxiv_2501_01136.equivariantGraphormerStack`,
  `Papers.arxiv_2501_01136.isEquivariant_equivariantGraphormerLayer`,
  `Papers.arxiv_2501_01136.isEquivariant_equivariantGraphormerStack`,
  `Papers.arxiv_2501_01136.equivariantGraphormerStack_permuteNodes`,
  `Papers.arxiv_2501_01136.equivariantGraphormerStack_congr_on`,
  `Papers.arxiv_2501_01136.isEquivariant_tensorialGraphStack`.
* `Papers.arxiv_2501_01136.graphormerMeanNeighborFeature`,
  `Papers.arxiv_2501_01136.graphormerPolicyReadout`,
  `Papers.arxiv_2501_01136.isEquivariant_graphormerPolicyReadout`,
  `Papers.arxiv_2501_01136.graphormerPolicyReadout_permuteNodes`,
  `Papers.arxiv_2501_01136.proximityNeighbors_rigidMotion`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`:
* `files/SE3_Transformer.tex:3-14` and
  `files/Appendix.tex:77-93`: `extendedProdAction_apply`, `isGroupActionMap_extendedProd`,
  `canonicalizeMap`, `isEquivariant_canonicalizeMap`, `isEquivariant_prod_iff_canonicalize`,
  `canonicalizeEquiv`.
* `files/SE3_Transformer.tex:15-25`:
  `changeLocalFrame_eq`, `GraphAttentionLayer`, `attnLogit`, `attnDenom`, `attnWeight`,
  `localGraphAttention`, `graphTransformerUpdate`, `equivariantGraphormerLayer`,
  `equivariantGraphormerStack`, `permuteNodes`, `permuteNbr`, `TensorialGraph`,
  `isEquivariant_tensorialGraphStack`, `equivariantGraphormerStack_congr_on`.
* `files/Experiments.tex:14-17`: `graphormerMeanNeighborFeature`, `graphormerPolicyReadout`,
  `isEquivariant_graphormerPolicyReadout`, `graphormerPolicyReadout_permuteNodes`,
  `proximityNeighbors_rigidMotion`.
-/

public section

namespace Papers.arxiv_2501_01136

open scoped InnerProductSpace

/-! ### 1. Group Canonicalization and Local Frame Change -/

/-- Under Mathlib's product action on `G × X`, `g : G` acts by left multiplication on the group
frame coordinate and by the given `MulAction` on `X`. -/
theorem extendedProdAction_apply {G X : Type*} [Group G] [MulAction G X] (g p : G) (x : X) :
    g • (p, x) = (g * p, g • x) := by
  rfl

/-- The extended transformation `(g, (p, x)) ↦ (g * p, g • x)` on `G × X` satisfies the explicit
group-action axioms `IsGroupActionMap`. -/
theorem isGroupActionMap_extendedProd (G X : Type*) [Group G] [MulAction G X] :
    IsGroupActionMap (fun (g : G) (px : G × X) ↦ (g * px.1, g • px.2)) := by
  rw [isGroupActionMap_iff]
  refine ⟨fun ⟨p, x⟩ ↦ ?_, fun g h ⟨p, x⟩ ↦ ?_⟩
  · simp
  · simp [mul_assoc, mul_smul]

/-- Canonicalization operator mapping an unconstrained function `h : X → Y` to the map
`(g, x) ↦ g • h (g⁻¹ • x)` on `G × X`. -/
def canonicalizeMap (G : Type*) {X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (h : X → Y) : G × X → Y :=
  fun p ↦ p.1 • h (p.1⁻¹ • p.2)

theorem canonicalizeMap_def (G : Type*) {X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (h : X → Y) :
    canonicalizeMap G h = fun p ↦ p.1 • h (p.1⁻¹ • p.2) := by
  rfl

@[simp]
theorem canonicalizeMap_apply (G : Type*) {X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (h : X → Y) (g : G) (x : X) :
    canonicalizeMap G h (g, x) = g • h (g⁻¹ • x) := by
  rfl

/-- At the identity frame `1 : G`, `canonicalizeMap G h (1, x)` recovers `h x`. -/
theorem canonicalizeMap_one (G : Type*) {X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (h : X → Y) (x : X) :
    canonicalizeMap G h (1, x) = h x := by
  simp

/-- For every unconstrained map `h : X → Y`, `canonicalizeMap G h : G × X → Y` is
`G`-equivariant with respect to the extended action on `G × X`. -/
theorem isEquivariant_canonicalizeMap (G : Type*) {X Y : Type*}
    [Group G] [MulAction G X] [MulAction G Y] (h : X → Y) :
    IsEquivariant G (canonicalizeMap G h) := by
  rw [isEquivariant_iff]
  rintro q ⟨g, x⟩
  simp [mul_inv_rev, mul_smul]

/-- Any `G`-equivariant map `f : G × X → Y` satisfies `f (g, x) = g • f (1, g⁻¹ • x)`. -/
theorem IsEquivariant.eq_canonicalizeMap {G X Y : Type*}
    [Group G] [MulAction G X] [MulAction G Y] {f : G × X → Y}
    (hf : IsEquivariant G f) (g : G) (x : X) :
    f (g, x) = g • f (1, g⁻¹ • x) := by
  have hq := hf.apply g⁻¹ (g, x)
  simp only [Prod.smul_mk, smul_eq_mul, inv_mul_cancel] at hq
  rw [hq, smul_inv_smul]

/-- Group canonicalization characterization: a map `f : G × X → Y` is `G`-equivariant if and only
if there exists an unconstrained map `h : X → Y` with `h x = f (1, x)` and
`f (g, x) = g • h (g⁻¹ • x)` for all `g : G` and `x : X`. -/
theorem isEquivariant_prod_iff_canonicalize (G : Type*) {X Y : Type*}
    [Group G] [MulAction G X] [MulAction G Y] (f : G × X → Y) :
    IsEquivariant G f ↔
      ∃ h : X → Y, (∀ x, h x = f (1, x)) ∧ ∀ g x, f (g, x) = g • h (g⁻¹ • x) := by
  constructor
  · intro hf
    exact ⟨fun x ↦ f (1, x), fun _ ↦ rfl, hf.eq_canonicalizeMap⟩
  · rintro ⟨h, -, hf⟩
    have heq : f = canonicalizeMap G h := by
      ext ⟨g, x⟩
      exact hf g x
    rw [heq]
    exact isEquivariant_canonicalizeMap G h

/-- Canonical bijection between unconstrained functions `X → Y` and `G`-equivariant functions
`G × X → Y`. -/
def canonicalizeEquiv (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y] :
    (X → Y) ≃ { f : G × X → Y // IsEquivariant G f } where
  toFun h := ⟨canonicalizeMap G h, isEquivariant_canonicalizeMap G h⟩
  invFun f x := f.1 (1, x)
  left_inv h := by ext x; simp
  right_inv f := by
    ext ⟨g, x⟩
    exact (f.2.eq_canonicalizeMap g x).symm

@[simp]
theorem canonicalizeEquiv_apply_coe (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (h : X → Y) :
    ((canonicalizeEquiv G X Y h : { f : G × X → Y // IsEquivariant G f }) : G × X → Y) =
      canonicalizeMap G h := by
  rfl

@[simp]
theorem canonicalizeEquiv_symm_apply (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (f : { f : G × X → Y // IsEquivariant G f }) (x : X) :
    (canonicalizeEquiv G X Y).symm f x = f.1 (1, x) := by
  rfl

/-- Applying the extended action of `g_n * g_v⁻¹` transports a tensorial feature `(g_v, f_v)`
from local frame `g_v` into local frame `g_n`. -/
theorem changeLocalFrame_eq {G X : Type*} [Group G] [MulAction G X]
    (g_n g_v : G) (f_v : X) :
    (g_n * g_v⁻¹) • (g_v, f_v) = (g_n, (g_n * g_v⁻¹) • f_v) := by
  simp

/-! ### 2. Equivariant Graph Transformer and Permutation Symmetry -/

/-- Parameters of a local Graph Transformer update layer from `X_in` to `X_out` with key/query
inner-product dimension `d_k`. -/
structure GraphAttentionLayer (d_k : ℕ) (X_in X_out : Type*)
    [AddCommGroup X_in] [Module ℝ X_in] : Type _ where
  /-- Linear query projection `W_Q : X_in →ₗ[ℝ] EuclideanSpace ℝ (Fin d_k)`. -/
  W_Q : X_in →ₗ[ℝ] EuclideanSpace ℝ (Fin d_k)
  /-- Linear key projection `W_K : X_in →ₗ[ℝ] EuclideanSpace ℝ (Fin d_k)`. -/
  W_K : X_in →ₗ[ℝ] EuclideanSpace ℝ (Fin d_k)
  /-- Linear value projection `W_V : X_in →ₗ[ℝ] X_in`. -/
  W_V : X_in →ₗ[ℝ] X_in
  /-- Feedforward update map `μ : X_in → X_out` applied after the residual attention sum. -/
  μ : X_in → X_out

/-- Pairwise dot-product attention score `⟪W_Q f_v, W_K f_p⟫_ℝ` between query node feature `f_v`
and key node feature `f_p`. -/
noncomputable def attnLogit {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (f_v f_p : X_in) : ℝ :=
  ⟪L.W_Q f_v, L.W_K f_p⟫_ℝ

theorem attnLogit_def {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (f_v f_p : X_in) :
    attnLogit L f_v f_p = ⟪L.W_Q f_v, L.W_K f_p⟫_ℝ := by
  rfl

/-- Coordinate expansion `∑ k, (W_Q f_v)_k (W_K f_p)_k` matching `f_v^T W_Q^T W_K f_p`. -/
theorem attnLogit_eq_sum {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (f_v f_p : X_in) :
    attnLogit L f_v f_p = ∑ k : Fin d_k, L.W_Q f_v k * L.W_K f_p k := by
  rw [attnLogit_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Softmax normalizing denominator `∑ p ∈ S, exp (attnLogit L (F v) (F p))` over a finite
neighbor set `S`. -/
noncomputable def attnDenom {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (S : Finset V) (F : V → X_in) (v : V) : ℝ :=
  ∑ p ∈ S, Real.exp (attnLogit L (F v) (F p))

theorem attnDenom_def {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (S : Finset V) (F : V → X_in) (v : V) :
    attnDenom L S F v = ∑ p ∈ S, Real.exp (attnLogit L (F v) (F p)) := by
  rfl

/-- The softmax denominator is nonnegative on every finite set `S`. -/
theorem attnDenom_nonneg {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (S : Finset V) (F : V → X_in) (v : V) :
    0 ≤ attnDenom L S F v :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- On any nonempty neighbor set `S`, the softmax denominator is strictly positive. -/
theorem attnDenom_pos {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) {S : Finset V} (hS : S.Nonempty)
    (F : V → X_in) (v : V) :
    0 < attnDenom L S F v :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS

theorem attnDenom_ne_zero {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) {S : Finset V} (hS : S.Nonempty)
    (F : V → X_in) (v : V) :
    attnDenom L S F v ≠ 0 :=
  (attnDenom_pos L hS F v).ne'

/-- Normalized softmax attention weight assigned by query node `v` to neighbor `p ∈ S`. -/
noncomputable def attnWeight {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (S : Finset V) (F : V → X_in) (v p : V) : ℝ :=
  Real.exp (attnLogit L (F v) (F p)) / attnDenom L S F v

theorem attnWeight_def {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (S : Finset V) (F : V → X_in) (v p : V) :
    attnWeight L S F v p = Real.exp (attnLogit L (F v) (F p)) / attnDenom L S F v := by
  rfl

/-- Softmax attention weights are always nonnegative. -/
theorem attnWeight_nonneg {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (S : Finset V) (F : V → X_in) (v p : V) :
    0 ≤ attnWeight L S F v p :=
  div_nonneg (Real.exp_pos _).le (attnDenom_nonneg L S F v)

/-- On any nonempty neighbor set `S`, the softmax attention weights sum to `1`. -/
theorem sum_attnWeight_eq_one {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) {S : Finset V} (hS : S.Nonempty)
    (F : V → X_in) (v : V) :
    ∑ p ∈ S, attnWeight L S F v p = 1 := by
  simp only [attnWeight_def, ← Finset.sum_div, ← attnDenom_def]
  exact div_self (attnDenom_ne_zero L hS F v)

/-- Every attention weight on a member `p ∈ S` is bounded above by `1`. -/
theorem attnWeight_le_one {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) {S : Finset V} {p : V} (hp : p ∈ S)
    (F : V → X_in) (v : V) :
    attnWeight L S F v p ≤ 1 := by
  rw [← sum_attnWeight_eq_one L ⟨p, hp⟩ F v]
  exact Finset.single_le_sum (fun q _ ↦ attnWeight_nonneg L S F v q) hp

/-- Local graph attention `attn(F)_v = ∑ p ∈ Nbr v, attnWeight L (Nbr v) F v p • W_V (F p)`. -/
noncomputable def localGraphAttention {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V) (F : V → X_in) (v : V) :
    X_in :=
  ∑ p ∈ Nbr v, attnWeight L (Nbr v) F v p • L.W_V (F p)

theorem localGraphAttention_def {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V) (F : V → X_in) (v : V) :
    localGraphAttention L Nbr F v =
      ∑ p ∈ Nbr v, attnWeight L (Nbr v) F v p • L.W_V (F p) := by
  rfl

/-- Explicit softmax-quotient expansion of `localGraphAttention`. -/
theorem localGraphAttention_eq_sum_div {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V) (F : V → X_in) (v : V) :
    localGraphAttention L Nbr F v =
      ∑ p ∈ Nbr v,
        (Real.exp (attnLogit L (F v) (F p)) /
          ∑ q ∈ Nbr v, Real.exp (attnLogit L (F v) (F q))) • L.W_V (F p) := by
  rfl

/-- Single-layer non-equivariant Graph Transformer update `M_v(F) = μ(f_v + attn(F)_v)`. -/
noncomputable def graphTransformerUpdate {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V) (F : V → X_in) (v : V) :
    X_out :=
  L.μ (F v + localGraphAttention L Nbr F v)

theorem graphTransformerUpdate_def {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V) (F : V → X_in) (v : V) :
    graphTransformerUpdate L Nbr F v = L.μ (F v + localGraphAttention L Nbr F v) := by
  rfl

@[simp]
theorem graphTransformerUpdate_apply {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V) (F : V → X_in) (v : V) :
    graphTransformerUpdate L Nbr F v = L.μ (F v + localGraphAttention L Nbr F v) := by
  rfl

/-- Group-canonicalized Graphormer update layer
`M^eq_v(g_v, F) = g_v • M_v(fun u ↦ g_v⁻¹ • F u)`. -/
noncomputable def equivariantGraphormerLayer (G : Type*) {V : Type*} {d_k : ℕ}
    {X_in X_out : Type*} [Group G] [AddCommGroup X_in] [Module ℝ X_in]
    [MulAction G X_in] [MulAction G X_out]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V)
    (frames : V → G) (F : V → X_in) (v : V) : X_out :=
  frames v • graphTransformerUpdate L Nbr (fun u ↦ (frames v)⁻¹ • F u) v

theorem equivariantGraphormerLayer_def (G : Type*) {V : Type*} {d_k : ℕ}
    {X_in X_out : Type*} [Group G] [AddCommGroup X_in] [Module ℝ X_in]
    [MulAction G X_in] [MulAction G X_out]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V)
    (frames : V → G) (F : V → X_in) (v : V) :
    equivariantGraphormerLayer G L Nbr frames F v =
      frames v • graphTransformerUpdate L Nbr (fun u ↦ (frames v)⁻¹ • F u) v := by
  rfl

/-- At each node `v`, `equivariantGraphormerLayer` is obtained directly by applying
`canonicalizeMap G` to `(frames v, F)`. -/
theorem equivariantGraphormerLayer_eq_canonicalizeMap (G : Type*) {V : Type*} {d_k : ℕ}
    {X_in X_out : Type*} [Group G] [AddCommGroup X_in] [Module ℝ X_in]
    [MulAction G X_in] [MulAction G X_out]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V)
    (frames : V → G) (F : V → X_in) (v : V) :
    equivariantGraphormerLayer G L Nbr frames F v =
      canonicalizeMap G (fun F' : V → X_in ↦ graphTransformerUpdate L Nbr F' v) (frames v, F) := by
  rfl

/-- Pointwise `G`-equivariance of `equivariantGraphormerLayer` for arbitrary unconstrained layer
weights `L`. -/
theorem equivariantGraphormerLayer_smul (G : Type*) {V : Type*} {d_k : ℕ}
    {X_in X_out : Type*} [Group G] [AddCommGroup X_in] [Module ℝ X_in]
    [MulAction G X_in] [MulAction G X_out]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V)
    (g : G) (frames : V → G) (F : V → X_in) (v : V) :
    equivariantGraphormerLayer G L Nbr (g • frames) (g • F) v =
      g • equivariantGraphormerLayer G L Nbr frames F v := by
  have hcanon : (fun u ↦ (g * frames v)⁻¹ • g • F u) = fun u ↦ (frames v)⁻¹ • F u := by
    ext u
    simp [mul_inv_rev, mul_smul]
  simp only [equivariantGraphormerLayer_def, Pi.smul_apply, smul_eq_mul, mul_smul, hcanon]

/-- Bundled `IsEquivariant G` statement for a single `equivariantGraphormerLayer` on
`(V → G) × (V → X_in)`. -/
theorem isEquivariant_equivariantGraphormerLayer (G : Type*) {V : Type*} {d_k : ℕ}
    {X_in X_out : Type*} [Group G] [AddCommGroup X_in] [Module ℝ X_in]
    [MulAction G X_in] [MulAction G X_out]
    (L : GraphAttentionLayer d_k X_in X_out) (Nbr : V → Finset V) :
    IsEquivariant G
      (fun p : (V → G) × (V → X_in) ↦ equivariantGraphormerLayer G L Nbr p.1 p.2) := by
  rw [isEquivariant_iff]
  rintro g ⟨frames, F⟩
  ext v
  exact equivariantGraphormerLayer_smul G L Nbr g frames F v

/-- Multi-layer sequential composition of `m` edge- and frame-preserving
`equivariantGraphormerLayer` blocks. -/
noncomputable def equivariantGraphormerStack (G : Type*) {V : Type*} {d_k : ℕ} {X : Type*}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X] :
    {m : ℕ} → (Fin m → GraphAttentionLayer d_k X X) →
      (V → Finset V) → (V → G) → (V → X) → (V → X)
  | 0, _, _, _, F => F
  | _ + 1, layers, Nbr, frames, F =>
      equivariantGraphormerStack G (Fin.tail layers) Nbr frames
        (equivariantGraphormerLayer G (layers 0) Nbr frames F)

@[simp]
theorem equivariantGraphormerStack_zero (G : Type*) {V : Type*} {d_k : ℕ} {X : Type*}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (layers : Fin 0 → GraphAttentionLayer d_k X X)
    (Nbr : V → Finset V) (frames : V → G) (F : V → X) :
    equivariantGraphormerStack G layers Nbr frames F = F := by
  rfl

@[simp]
theorem equivariantGraphormerStack_succ (G : Type*) {V : Type*} {d_k m : ℕ} {X : Type*}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (layers : Fin (m + 1) → GraphAttentionLayer d_k X X)
    (Nbr : V → Finset V) (frames : V → G) (F : V → X) :
    equivariantGraphormerStack G layers Nbr frames F =
      equivariantGraphormerStack G (Fin.tail layers) Nbr frames
        (equivariantGraphormerLayer G (layers 0) Nbr frames F) := by
  rfl

/-- End-to-end `G`-equivariance of `equivariantGraphormerStack` for arbitrary depth `m : ℕ` and
arbitrary unconstrained layer parameters `layers`. -/
theorem equivariantGraphormerStack_smul (G : Type*) {V : Type*} {d_k m : ℕ} {X : Type*}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (layers : Fin m → GraphAttentionLayer d_k X X)
    (Nbr : V → Finset V) (g : G) (frames : V → G) (F : V → X) :
    equivariantGraphormerStack G layers Nbr (g • frames) (g • F) =
      g • equivariantGraphormerStack G layers Nbr frames F := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [equivariantGraphormerStack_succ]
    have hlayer :
        equivariantGraphormerLayer G (layers 0) Nbr (g • frames) (g • F) =
          g • equivariantGraphormerLayer G (layers 0) Nbr frames F := by
      ext v
      exact equivariantGraphormerLayer_smul G (layers 0) Nbr g frames F v
    rw [hlayer]
    exact ih (Fin.tail layers) (equivariantGraphormerLayer G (layers 0) Nbr frames F)

/-- Bundled `IsEquivariant G` statement for an `m`-layer `equivariantGraphormerStack`. -/
theorem isEquivariant_equivariantGraphormerStack (G : Type*) {V : Type*} {d_k m : ℕ} {X : Type*}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (layers : Fin m → GraphAttentionLayer d_k X X) (Nbr : V → Finset V) :
    IsEquivariant G
      (fun p : (V → G) × (V → X) ↦ equivariantGraphormerStack G layers Nbr p.1 p.2) := by
  rw [isEquivariant_iff]
  rintro g ⟨frames, F⟩
  exact equivariantGraphormerStack_smul G layers Nbr g frames F

/-- Left relabeling action `(permuteNodes σ F) v = F (σ⁻¹ v)` of node permutations
`σ : Equiv.Perm V` on node-indexed fields `V → α`. -/
def permuteNodes {V α : Type*} (σ : Equiv.Perm V) (F : V → α) : V → α :=
  fun v ↦ F (σ⁻¹ v)

theorem permuteNodes_def {V α : Type*} (σ : Equiv.Perm V) (F : V → α) :
    permuteNodes σ F = fun v ↦ F (σ⁻¹ v) := by
  rfl

@[simp]
theorem permuteNodes_apply {V α : Type*} (σ : Equiv.Perm V) (F : V → α) (v : V) :
    permuteNodes σ F v = F (σ⁻¹ v) := by
  rfl

@[simp]
theorem permuteNodes_one {V α : Type*} (F : V → α) :
    permuteNodes (1 : Equiv.Perm V) F = F := by
  rfl

theorem permuteNodes_mul {V α : Type*} (σ τ : Equiv.Perm V) (F : V → α) :
    permuteNodes (σ * τ) F = permuteNodes σ (permuteNodes τ F) := by
  ext v
  simp

/-- `permuteNodes` satisfies the group-action axioms `IsGroupActionMap`. -/
theorem isGroupActionMap_permuteNodes (V α : Type*) :
    IsGroupActionMap (permuteNodes (V := V) (α := α)) := by
  rw [isGroupActionMap_iff]
  exact ⟨permuteNodes_one, fun σ τ F ↦ (permuteNodes_mul σ τ F).symm⟩

/-- Pointwise `G`-action and node permutation `permuteNodes` commute. -/
theorem permuteNodes_smul {G V α : Type*} [SMul G α] (g : G) (σ : Equiv.Perm V) (F : V → α) :
    permuteNodes σ (g • F) = g • permuteNodes σ F := by
  rfl

/-- Left relabeling action `(permuteNbr σ Nbr) v = (Nbr (σ⁻¹ v)).map σ.toEmbedding` of
`σ : Equiv.Perm V` on neighborhood maps `V → Finset V`. -/
def permuteNbr {V : Type*} (σ : Equiv.Perm V) (Nbr : V → Finset V) : V → Finset V :=
  fun v ↦ (Nbr (σ⁻¹ v)).map σ.toEmbedding

theorem permuteNbr_def {V : Type*} (σ : Equiv.Perm V) (Nbr : V → Finset V) :
    permuteNbr σ Nbr = fun v ↦ (Nbr (σ⁻¹ v)).map σ.toEmbedding := by
  rfl

@[simp]
theorem permuteNbr_apply {V : Type*} (σ : Equiv.Perm V) (Nbr : V → Finset V) (v : V) :
    permuteNbr σ Nbr v = (Nbr (σ⁻¹ v)).map σ.toEmbedding := by
  rfl

@[simp]
theorem permuteNbr_one {V : Type*} (Nbr : V → Finset V) :
    permuteNbr (1 : Equiv.Perm V) Nbr = Nbr := by
  ext v p
  simp [Equiv.Perm.one_def]

theorem permuteNbr_mul {V : Type*} (σ τ : Equiv.Perm V) (Nbr : V → Finset V) :
    permuteNbr (σ * τ) Nbr = permuteNbr σ (permuteNbr τ Nbr) := by
  ext v p
  simp [Equiv.Perm.mul_def, ← Equiv.eq_symm_apply]

/-- `permuteNbr` satisfies the group-action axioms `IsGroupActionMap`. -/
theorem isGroupActionMap_permuteNbr (V : Type*) :
    IsGroupActionMap (permuteNbr (V := V)) := by
  rw [isGroupActionMap_iff]
  exact ⟨permuteNbr_one, fun σ τ Nbr ↦ (permuteNbr_mul σ τ Nbr).symm⟩

private lemma attnDenom_map_perm {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (σ : Equiv.Perm V) (S : Finset V)
    (F : V → X_in) (v : V) :
    attnDenom L (S.map σ.toEmbedding) (permuteNodes σ F) v =
      attnDenom L S F (σ⁻¹ v) := by
  simp [attnDenom_def]

private lemma attnWeight_map_perm {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (σ : Equiv.Perm V) (S : Finset V)
    (F : V → X_in) (v p : V) :
    attnWeight L (S.map σ.toEmbedding) (permuteNodes σ F) v (σ p) =
      attnWeight L S F (σ⁻¹ v) p := by
  simp [attnWeight_def, attnDenom_map_perm]

/-- Permutation equivariance of `localGraphAttention` under `Equiv.Perm V`. -/
theorem localGraphAttention_permuteNodes {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (σ : Equiv.Perm V)
    (Nbr : V → Finset V) (F : V → X_in) :
    localGraphAttention L (permuteNbr σ Nbr) (permuteNodes σ F) =
      permuteNodes σ (localGraphAttention L Nbr F) := by
  ext v
  simp [localGraphAttention_def, attnWeight_map_perm]

/-- Permutation equivariance of `graphTransformerUpdate` under `Equiv.Perm V`. -/
theorem graphTransformerUpdate_permuteNodes {V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [AddCommGroup X_in] [Module ℝ X_in]
    (L : GraphAttentionLayer d_k X_in X_out) (σ : Equiv.Perm V)
    (Nbr : V → Finset V) (F : V → X_in) :
    graphTransformerUpdate L (permuteNbr σ Nbr) (permuteNodes σ F) =
      permuteNodes σ (graphTransformerUpdate L Nbr F) := by
  ext v
  have hatt := congrFun (localGraphAttention_permuteNodes L σ Nbr F) v
  simp [hatt]

/-- Permutation equivariance of `equivariantGraphormerLayer` under `Equiv.Perm V`. -/
theorem equivariantGraphormerLayer_permuteNodes (G : Type*) {V : Type*} {d_k : ℕ}
    {X_in X_out : Type*} [Group G] [AddCommGroup X_in] [Module ℝ X_in]
    [MulAction G X_in] [MulAction G X_out]
    (L : GraphAttentionLayer d_k X_in X_out) (σ : Equiv.Perm V)
    (Nbr : V → Finset V) (frames : V → G) (F : V → X_in) :
    equivariantGraphormerLayer G L (permuteNbr σ Nbr)
        (permuteNodes σ frames) (permuteNodes σ F) =
      permuteNodes σ (equivariantGraphormerLayer G L Nbr frames F) := by
  ext v
  have hsub : (fun u ↦ (frames (σ⁻¹ v))⁻¹ • F (σ⁻¹ u)) =
      permuteNodes σ (fun u ↦ (frames (σ⁻¹ v))⁻¹ • F u) := rfl
  have hupd :=
    congrFun (graphTransformerUpdate_permuteNodes L σ Nbr (fun u ↦ (frames (σ⁻¹ v))⁻¹ • F u)) v
  simp only [equivariantGraphormerLayer_def, permuteNodes_apply, hsub, hupd]

/-- End-to-end permutation equivariance of `equivariantGraphormerStack` under `Equiv.Perm V`. -/
theorem equivariantGraphormerStack_permuteNodes (G : Type*) {V : Type*} {d_k m : ℕ} {X : Type*}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (layers : Fin m → GraphAttentionLayer d_k X X) (σ : Equiv.Perm V)
    (Nbr : V → Finset V) (frames : V → G) (F : V → X) :
    equivariantGraphormerStack G layers (permuteNbr σ Nbr)
        (permuteNodes σ frames) (permuteNodes σ F) =
      permuteNodes σ (equivariantGraphormerStack G layers Nbr frames F) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [equivariantGraphormerStack_succ,
      equivariantGraphormerLayer_permuteNodes G (layers 0) σ Nbr frames F]
    exact ih (Fin.tail layers) (equivariantGraphormerLayer G (layers 0) Nbr frames F)

/-- Tensorial graph representation `(V, E, F_tens)` bundling neighborhood edges `Nbr`, local group
frames `frames : V → G`, and node features `feat : V → X`. -/
@[ext]
structure TensorialGraph (V G X : Type*) where
  /-- Directed neighborhood finsets `Nbr v` encoding the graph edges incident to `v`. -/
  Nbr : V → Finset V
  /-- Local group frame `g_v ∈ G` attached to each node `v : V`. -/
  frames : V → G
  /-- Node feature `f_v ∈ X` attached to each node `v : V`. -/
  feat : V → X

/-- Joint action of `(g, σ) : G × Equiv.Perm V` on `TensorialGraph V G X` transforming frames and
features by `g` while relabeling nodes and edges by `σ`. -/
instance instMulActionProdPermTensorialGraph {V G X : Type*} [Group G] [MulAction G X] :
    MulAction (G × Equiv.Perm V) (TensorialGraph V G X) where
  smul p Γ :=
    { Nbr := permuteNbr p.2 Γ.Nbr
      frames := p.1 • permuteNodes p.2 Γ.frames
      feat := p.1 • permuteNodes p.2 Γ.feat }
  one_smul Γ := by
    change TensorialGraph.mk (permuteNbr (1 : Equiv.Perm V) Γ.Nbr)
      ((1 : G) • permuteNodes (1 : Equiv.Perm V) Γ.frames)
      ((1 : G) • permuteNodes (1 : Equiv.Perm V) Γ.feat) = Γ
    simp
  mul_smul p q Γ := by
    change TensorialGraph.mk (permuteNbr (p.2 * q.2) Γ.Nbr)
      ((p.1 * q.1) • permuteNodes (p.2 * q.2) Γ.frames)
      ((p.1 * q.1) • permuteNodes (p.2 * q.2) Γ.feat) =
      TensorialGraph.mk (permuteNbr p.2 (permuteNbr q.2 Γ.Nbr))
        (p.1 • permuteNodes p.2 (q.1 • permuteNodes q.2 Γ.frames))
        (p.1 • permuteNodes p.2 (q.1 • permuteNodes q.2 Γ.feat))
    simp [permuteNbr_mul, permuteNodes_mul, permuteNodes_smul, mul_smul]

/-- Edge- and frame-preserving update of a `TensorialGraph` through an `m`-layer
`equivariantGraphormerStack`. -/
noncomputable def tensorialGraphStack {V G X : Type*} {d_k m : ℕ}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (layers : Fin m → GraphAttentionLayer d_k X X) (Γ : TensorialGraph V G X) :
    TensorialGraph V G X :=
  { Nbr := Γ.Nbr
    frames := Γ.frames
    feat := equivariantGraphormerStack G layers Γ.Nbr Γ.frames Γ.feat }

/-- Joint `G × Equiv.Perm V`-equivariance of the edge-preserving `tensorialGraphStack` operator. -/
theorem isEquivariant_tensorialGraphStack (G V : Type*) {d_k m : ℕ} {X : Type*}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (layers : Fin m → GraphAttentionLayer d_k X X) :
    IsEquivariant (G × Equiv.Perm V) (tensorialGraphStack (V := V) (G := G) layers) := by
  rw [isEquivariant_iff]
  rintro ⟨g, σ⟩ Γ
  have hfeat :
      equivariantGraphormerStack G layers (permuteNbr σ Γ.Nbr)
          (g • permuteNodes σ Γ.frames) (g • permuteNodes σ Γ.feat) =
        g • permuteNodes σ (equivariantGraphormerStack G layers Γ.Nbr Γ.frames Γ.feat) := by
    rw [equivariantGraphormerStack_smul, equivariantGraphormerStack_permuteNodes]
  ext v
  · rfl
  · rfl
  · exact congrFun hfeat v

private lemma equivariantGraphormerLayer_congr_on {G V : Type*} {d_k : ℕ} {X_in X_out : Type*}
    [Group G] [AddCommGroup X_in] [Module ℝ X_in] [MulAction G X_in] [MulAction G X_out]
    (L : GraphAttentionLayer d_k X_in X_out) {S : Finset V}
    {Nbr₁ Nbr₂ : V → Finset V} {frames₁ frames₂ : V → G} {F₁ F₂ : V → X_in}
    (hsub : ∀ j ∈ S, Nbr₁ j ⊆ S)
    (hNbr : ∀ j ∈ S, Nbr₁ j = Nbr₂ j)
    (hfr : ∀ j ∈ S, frames₁ j = frames₂ j)
    (hF : ∀ j ∈ S, F₁ j = F₂ j) :
    ∀ j ∈ S,
      equivariantGraphormerLayer G L Nbr₁ frames₁ F₁ j =
        equivariantGraphormerLayer G L Nbr₂ frames₂ F₂ j := by
  intro j hj
  have hden :
      attnDenom L (Nbr₁ j) (fun u ↦ (frames₁ j)⁻¹ • F₁ u) j =
        attnDenom L (Nbr₂ j) (fun u ↦ (frames₂ j)⁻¹ • F₂ u) j := by
    rw [attnDenom_def, attnDenom_def, ← hNbr j hj]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpS : p ∈ S := hsub j hj hp
    rw [hfr j hj, hF j hj, hF p hpS]
  have hatt :
      localGraphAttention L Nbr₁ (fun u ↦ (frames₁ j)⁻¹ • F₁ u) j =
        localGraphAttention L Nbr₂ (fun u ↦ (frames₂ j)⁻¹ • F₂ u) j := by
    rw [localGraphAttention_def, localGraphAttention_def, ← hNbr j hj]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpS : p ∈ S := hsub j hj hp
    rw [attnWeight_def, attnWeight_def, hden, ← hNbr j hj, hfr j hj, hF j hj, hF p hpS]
  rw [equivariantGraphormerLayer_def, equivariantGraphormerLayer_def,
    graphTransformerUpdate_apply, graphTransformerUpdate_apply, hatt, hfr j hj, hF j hj]

/-- Locality of `equivariantGraphormerStack`: when neighborhoods of nodes in `S` remain inside `S`,
the multi-layer output on `S` depends only on the edges, frames, and features on `S`. -/
theorem equivariantGraphormerStack_congr_on (G : Type*) {V : Type*} {d_k m : ℕ} {X : Type*}
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (layers : Fin m → GraphAttentionLayer d_k X X) {S : Finset V}
    {Nbr₁ Nbr₂ : V → Finset V} {frames₁ frames₂ : V → G} {F₁ F₂ : V → X}
    (hsub : ∀ j ∈ S, Nbr₁ j ⊆ S)
    (hNbr : ∀ j ∈ S, Nbr₁ j = Nbr₂ j)
    (hfr : ∀ j ∈ S, frames₁ j = frames₂ j)
    (hF : ∀ j ∈ S, F₁ j = F₂ j) :
    ∀ j ∈ S,
      equivariantGraphormerStack G layers Nbr₁ frames₁ F₁ j =
        equivariantGraphormerStack G layers Nbr₂ frames₂ F₂ j := by
  induction m generalizing F₁ F₂ with
  | zero => exact hF
  | succ m ih =>
    intro j hj
    simp only [equivariantGraphormerStack_succ]
    exact ih (Fin.tail layers)
      (equivariantGraphormerLayer_congr_on (layers 0) hsub hNbr hfr hF) j hj

/-! ### 3. Section 6 Equivariant Policy Readout and SE(3) Proximity Neighborhood -/

/-- Canonicalized mean aggregation `(|Nbr i| + 1)⁻¹ • ∑ j ∈ insert i (Nbr i), g_i⁻¹ • f_j^L`
over the closed neighborhood `insert i (Nbr i)` in agent `i`'s local frame (`Experiments.tex:17`).
-/
noncomputable def graphormerMeanNeighborFeature (G : Type*) {V X : Type*} [DecidableEq V]
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (Nbr : V → Finset V) (frames : V → G) (featL : V → X) (i : V) : X :=
  (((Nbr i).card : ℝ) + 1)⁻¹ • ∑ j ∈ insert i (Nbr i), (frames i)⁻¹ • featL j

theorem graphormerMeanNeighborFeature_def (G : Type*) {V X : Type*} [DecidableEq V]
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (Nbr : V → Finset V) (frames : V → G) (featL : V → X) (i : V) :
    graphormerMeanNeighborFeature G Nbr frames featL i =
      (((Nbr i).card : ℝ) + 1)⁻¹ • ∑ j ∈ insert i (Nbr i), (frames i)⁻¹ • featL j := by
  rfl

theorem graphormerMeanNeighborFeature_smul (G : Type*) {V X : Type*} [DecidableEq V]
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (Nbr : V → Finset V) (g : G) (frames : V → G) (featL : V → X) (i : V) :
    graphormerMeanNeighborFeature G Nbr (g • frames) (g • featL) i =
      graphormerMeanNeighborFeature G Nbr frames featL i := by
  simp only [graphormerMeanNeighborFeature_def, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul,
    inv_smul_smul]

theorem graphormerMeanNeighborFeature_permuteNodes (G : Type*) {V X : Type*} [DecidableEq V]
    [Group G] [AddCommGroup X] [Module ℝ X] [MulAction G X]
    (Nbr : V → Finset V) (σ : Equiv.Perm V) (frames : V → G) (featL : V → X) :
    graphormerMeanNeighborFeature G (permuteNbr σ Nbr) (permuteNodes σ frames)
        (permuteNodes σ featL) =
      permuteNodes σ (graphormerMeanNeighborFeature G Nbr frames featL) := by
  ext i
  have hins : insert i ((Nbr (σ⁻¹ i)).map σ.toEmbedding) =
      (insert (σ⁻¹ i) (Nbr (σ⁻¹ i))).map σ.toEmbedding := by
    rw [Finset.map_insert, Equiv.coe_toEmbedding]
    simp
  simp only [graphormerMeanNeighborFeature_def, permuteNodes_apply, permuteNbr_apply,
    Finset.card_map]
  rw [hins, Finset.sum_map]
  simp

/-- Compositional Section 6 Graphormer policy readout
`π̂_θ(s_i, o_i) = g_i • ζ(g_i⁻¹ • s_i, μ_i)` (`files/Experiments.tex:17`). -/
noncomputable def graphormerPolicyReadout (G : Type*) {V : Type*} [DecidableEq V]
    {d_k m : ℕ} {S X Y : Type*} [Group G] [AddCommGroup X] [Module ℝ X]
    [MulAction G S] [MulAction G X] [MulAction G Y]
    (layers : Fin m → GraphAttentionLayer d_k X X) (ζ : S → X → Y)
    (Nbr : V → Finset V) (frames : V → G) (states : V → S) (feat : V → X) (i : V) : Y :=
  frames i • ζ ((frames i)⁻¹ • states i)
    (graphormerMeanNeighborFeature G Nbr frames
      (equivariantGraphormerStack G layers Nbr frames feat) i)

theorem graphormerPolicyReadout_smul (G : Type*) {V : Type*} [DecidableEq V]
    {d_k m : ℕ} {S X Y : Type*} [Group G] [AddCommGroup X] [Module ℝ X]
    [MulAction G S] [MulAction G X] [MulAction G Y]
    (layers : Fin m → GraphAttentionLayer d_k X X) (ζ : S → X → Y)
    (Nbr : V → Finset V) (g : G) (frames : V → G) (states : V → S) (feat : V → X) (i : V) :
    graphormerPolicyReadout G layers ζ Nbr (g • frames) (g • states) (g • feat) i =
      g • graphormerPolicyReadout G layers ζ Nbr frames states feat i := by
  simp only [graphormerPolicyReadout, equivariantGraphormerStack_smul,
    graphormerMeanNeighborFeature_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul,
    inv_smul_smul]

/-- End-to-end `G`-equivariance of the full compositional Graphormer policy readout `π̂_θ`. -/
theorem isEquivariant_graphormerPolicyReadout (G : Type*) {V : Type*} [DecidableEq V]
    {d_k m : ℕ} {S X Y : Type*} [Group G] [AddCommGroup X] [Module ℝ X]
    [MulAction G S] [MulAction G X] [MulAction G Y]
    (layers : Fin m → GraphAttentionLayer d_k X X) (ζ : S → X → Y) (Nbr : V → Finset V) :
    IsEquivariant G (fun p : (V → G) × (V → S) × (V → X) ↦
      graphormerPolicyReadout G layers ζ Nbr p.1 p.2.1 p.2.2) := by
  rw [isEquivariant_iff]
  rintro g ⟨frames, states, feat⟩
  ext i
  exact graphormerPolicyReadout_smul G layers ζ Nbr g frames states feat i

/-- Permutation equivariance (invariance under neighbor relabeling) of `graphormerPolicyReadout`.
-/
theorem graphormerPolicyReadout_permuteNodes (G : Type*) {V : Type*} [DecidableEq V]
    {d_k m : ℕ} {S X Y : Type*} [Group G] [AddCommGroup X] [Module ℝ X]
    [MulAction G S] [MulAction G X] [MulAction G Y]
    (layers : Fin m → GraphAttentionLayer d_k X X) (ζ : S → X → Y)
    (σ : Equiv.Perm V) (Nbr : V → Finset V)
    (frames : V → G) (states : V → S) (feat : V → X) :
    graphormerPolicyReadout G layers ζ (permuteNbr σ Nbr)
        (permuteNodes σ frames) (permuteNodes σ states) (permuteNodes σ feat) =
      permuteNodes σ (graphormerPolicyReadout G layers ζ Nbr frames states feat) := by
  ext i
  simp only [graphormerPolicyReadout, equivariantGraphormerStack_permuteNodes,
    graphormerMeanNeighborFeature_permuteNodes, permuteNodes_apply]

/-- `SE(3)`-invariance of Euclidean relative-distance proximity neighborhoods
(`files/Experiments.tex:14-17`): rigid motions `p ↦ R p + t` preserve `proximityNeighbors dist ε`.
-/
theorem proximityNeighbors_rigidMotion {N : ℕ}
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    proximityNeighbors dist ε (fun i ↦ R (x i) + t) = proximityNeighbors dist ε x := by
  ext i j
  simp [dist_add_right, R.dist_map]

end Papers.arxiv_2501_01136
