module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claus Kadelka, "On the number of
   non-degenerate canalizing Boolean functions", arXiv:2510.26556 (v1),
   https://arxiv.org/abs/2510.26556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import Papers.arxiv_2510_26556.Definitions

/-!
# Extended Monomial Layers, Validity Predicate, and First-Layer Characterization

Formalizes the nested extended monomial layer structures, the validity predicate for Theorem 2.5
(`thm:he`, Equation 2.2 `eq:matts_theorem`), Remark 2.6 (`rem:layer_output`), and structural
layer-peeling and subcube-lifting lemmas for Claus Kadelka,
*"On the number of non-degenerate canalizing Boolean functions"* (`arXiv:2510.26556v1`).

## Main declarations

- `Papers.«arxiv-2510.26556».CanalizingLayer`: a canalizing layer
  $M_i = \prod_{j \in V_i} (x_j + a_j)$ over $\mathbb{F}_2$ with nonempty variable support
  $V_i$ and normalized shift vector $a_j \in \{0, 1\}$.
- `Papers.«arxiv-2510.26556».evalNestedLayers`, `Papers.«arxiv-2510.26556».layerVarsUnion`,
  `Papers.«arxiv-2510.26556».IsValidExtendedMonomialForm`: the nested extended monomial expression
  $M_1(M_2(\cdots(M_{r-1}(M_r p_C + 1) + 1)\cdots) + 1) + q$ together with variable-layer
  disjointness, core support, non-canalizing core, and the exceptional cases (i)–(ii).
- `Papers.«arxiv-2510.26556».firstLayer_characterization`: **Remark 2.6** (`rem:layer_output`),
  showing that the first layer $M_1$ consists precisely of all canalizing variables of $f$ and
  that distinct variables in the same layer share the same canalized output.
- Structural base cases (`validForm_of_not_isCanalizing`, `validForm_singleVar_twoOutputs`) and
  coordinate lifting/restriction (`liftLayer`, `restrictLayer`, `liftLayer_eval`,
  `liftLayer_restrictLayer`, `restrictLayer_liftLayer`) used in
  `Papers.«arxiv-2510.26556».ExtendedMonomialForm`.
-/

public section

namespace Papers.arxiv_2510_26556

open BooleanFunction

/-! ### Extended Monomial Layers and Nested Representation -/

/-- A single canalizing layer $M_i = \prod_{j \in V_i} (x_j + a_j)$ over $\mathbb{F}_2$,
represented by a nonempty variable set `vars` and a shift function `shift` supported on `vars`. -/
structure CanalizingLayer (n : ℕ) where
  /-- The nonempty set of variables appearing in this layer. -/
  vars : Finset (Fin n)
  /-- The $\mathbb{F}_2$-shifts $a_j \in \{0, 1\}$, normalized to `0` outside `vars`. -/
  shift : Fin n → ZMod 2
  /-- Each layer $M_i$ is non-constant, i.e., $k_i = |V_i| \ge 1$. -/
  nonempty : vars.Nonempty
  /-- Normalization of `shift` outside `vars` for canonical uniqueness. -/
  support_shift : ∀ j, j ∉ vars → shift j = 0

attribute [nolint defsWithUnderscore] CanalizingLayer.vars CanalizingLayer.shift

@[ext]
lemma CanalizingLayer.ext {n : ℕ} {L₁ L₂ : CanalizingLayer n}
    (hvars : L₁.vars = L₂.vars) (hshift : L₁.shift = L₂.shift) : L₁ = L₂ := by
  cases L₁
  cases L₂
  simp only [mk.injEq]
  exact ⟨hvars, hshift⟩

/-- Evaluation of a canalizing layer $M_i(x) = \prod_{j \in V_i} (x_j + a_j)$ in `ZMod 2`. -/
@[expose, nolint defsWithUnderscore]
def CanalizingLayer.eval {n : ℕ} (L : CanalizingLayer n) (x : Fin n → Bool) : ZMod 2 :=
  ∏ j ∈ L.vars, (boolEquivZMod2 (x j) + L.shift j)

/-- Evaluation of the nested extended monomial expression
$M_1(M_2(\cdots(M_{r-1}(M_r p_C + 1) + 1)\cdots) + 1) + q$ over `ZMod 2`.
For $r = 0$ (`layers = []`), this evaluates to $p_C(x) + q$. -/
@[expose, nolint defsWithUnderscore] def evalNestedLayers {n : ℕ} :
    List (CanalizingLayer n) → ((Fin n → Bool) → ZMod 2) → ZMod 2 → (Fin n → Bool) → ZMod 2
  | [], pC, q, x => pC x + q
  | [L], pC, q, x => L.eval x * pC x + q
  | L₁ :: L₂ :: rest, pC, q, x =>
    L₁.eval x * evalNestedLayers (L₂ :: rest) pC 1 x + q

@[simp]
lemma evalNestedLayers_nil {n : ℕ} (pC : (Fin n → Bool) → ZMod 2) (q : ZMod 2) (x : Fin n → Bool) :
    evalNestedLayers [] pC q x = pC x + q := rfl

@[simp]
lemma evalNestedLayers_singleton {n : ℕ} (L : CanalizingLayer n)
    (pC : (Fin n → Bool) → ZMod 2) (q : ZMod 2) (x : Fin n → Bool) :
    evalNestedLayers [L] pC q x = L.eval x * pC x + q := rfl

/-- The union of variable sets across all canalizing layers $M_1, \dots, M_r$. -/
@[expose, nolint defsWithUnderscore]
def layerVarsUnion {n : ℕ} (layers : List (CanalizingLayer n)) : Finset (Fin n) :=
  layers.foldr (fun L acc ↦ L.vars ∪ acc) ∅

@[simp]
lemma layerVarsUnion_nil {n : ℕ} :
    layerVarsUnion ([] : List (CanalizingLayer n)) = ∅ := rfl

@[simp]
lemma layerVarsUnion_cons {n : ℕ} (L : CanalizingLayer n) (rest : List (CanalizingLayer n)) :
    layerVarsUnion (L :: rest) = L.vars ∪ layerVarsUnion rest := rfl

/-- Validity predicate for the extended monomial representation `(layers, core, q)` of a
non-identically-zero Boolean function $f : (\text{Fin } n \to \text{Bool}) \to \text{Bool}$
(Theorem 2.5, Equation 2.2), including variable partition, non-canalizing core, and the
exceptional cases (i)–(ii). -/
@[expose, nolint defsWithUnderscore]
def IsValidExtendedMonomialForm {n : ℕ} (f : (Fin n → Bool) → Bool)
    (layers : List (CanalizingLayer n)) (core : (Fin n → Bool) → Bool) (q : ZMod 2) : Prop :=
  (∀ x, boolEquivZMod2 (f x) = evalNestedLayers layers (fun y ↦ boolEquivZMod2 (core y)) q x) ∧
  (layers.map CanalizingLayer.vars).Pairwise Disjoint ∧
  (∀ i, i ∈ essentialVars core → i ∉ layerVarsUnion layers) ∧
  ¬IsCanalizing core ∧
  (∃ x, core x = true) ∧
  (core = (fun _ ↦ true) → layers.length ≠ 1 →
    ∀ h : layers ≠ [], 2 ≤ (layers.getLast h).vars.card) ∧
  (core = (fun _ ↦ true) → (∃ L, layers = [L] ∧ L.vars.card = 1) → q = 0) ∧
  (layers = [] → q = 0)

/-! ### Remark 2.6: First Canalizing Layer and Shared Canalized Output -/

/-- **Remark 2.6** (`rem:layer_output`): A variable belongs to the first canalizing layer $M_1$
if and only if it is canalizing for $f$ (independent of other variables). Every variable in $M_1$
canalizes $f$ to the common canalized output `layerOutput f`, and any two distinct canalizing
variables of $f$ must have the same canalized output. -/
theorem firstLayer_characterization {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∀ i a b, IsCanalizingVar f i a b → i ∈ canalizingLayerSet f) ∧
    (∀ i ∈ canalizingLayerSet f, IsCanalizingVar f i (layerInput f i) (layerOutput f)) ∧
    (∀ i₁ i₂ a₁ b₁ a₂ b₂, i₁ ≠ i₂ →
      IsCanalizingVar f i₁ a₁ b₁ → IsCanalizingVar f i₂ a₂ b₂ → b₁ = b₂) :=
  ⟨fun _ a b hiab ↦ mem_canalizingLayerSet_iff.mpr ⟨a, b, hiab⟩,
   fun _ hi ↦ isCanalizingVar_layerInput_layerOutput hi,
   fun _ _ _ _ _ _ hne h₁ h₂ ↦ h₁.output_eq_of_ne hne h₂⟩

/-! ### Helper Lemmas for Theorem 2.5 -/

/-- Two inputs agreeing on all essential variables of `g` produce equal outputs. -/
lemma eq_of_eqOn_essentialVars {n : ℕ} (g : (Fin n → Bool) → Bool)
    {x y : Fin n → Bool} (h : ∀ i ∈ essentialVars g, x i = y i) : g x = g y :=
  eq_of_eq_on_essential fun i hi ↦ h i (mem_essentialVars_iff.mpr hi)

/-- Addition of an element with itself in `ZMod 2` is `0`. -/
lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

/-- Adding `1` in `ZMod 2` produces a distinct element. -/
lemma zmod2_add_one_ne (z : ZMod 2) : z + 1 ≠ z := by
  rw [← boolEquivZMod2.apply_symm_apply z]
  cases boolEquivZMod2.symm z <;> decide

/-- Exhaustive dichotomy `z = 0 ∨ z = 1` in `ZMod 2`. -/
lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rw [← boolEquivZMod2.apply_symm_apply z]
  cases boolEquivZMod2.symm z <;> simp

/-- Equivalence characterizing when `boolEquivZMod2 b + s = 0` in `ZMod 2`. -/
lemma boolEquivZMod2_add_eq_zero_iff (b : Bool) (s : ZMod 2) :
    boolEquivZMod2 b + s = 0 ↔ b = boolEquivZMod2.symm s := by
  cases b <;> (fin_cases s <;> decide)

/-- A canalizing layer evaluates to `0` iff some layer variable matches its canalizing input. -/
lemma layer_eval_eq_zero_iff {n : ℕ} (L : CanalizingLayer n) (x : Fin n → Bool) :
    L.eval x = 0 ↔ ∃ j ∈ L.vars, x j = boolEquivZMod2.symm (L.shift j) := by
  dsimp only [CanalizingLayer.eval]
  constructor
  · intro hprod
    by_contra hall
    push Not at hall
    have hone : ∀ j ∈ L.vars, boolEquivZMod2 (x j) + L.shift j = 1 := by
      intro j hj
      have hne0 : boolEquivZMod2 (x j) + L.shift j ≠ 0 :=
        fun h0 ↦ hall j hj ((boolEquivZMod2_add_eq_zero_iff (x j) (L.shift j)).mp h0)
      rcases zmod2_eq_zero_or_one (boolEquivZMod2 (x j) + L.shift j) with h0 | h1
      · exact False.elim (hne0 h0)
      · exact h1
    rw [Finset.prod_eq_one hone] at hprod
    exact absurd hprod (by decide)
  · rintro ⟨j, hj, hxj⟩
    exact Finset.prod_eq_zero hj ((boolEquivZMod2_add_eq_zero_iff (x j) (L.shift j)).mpr hxj)

/-- A canalizing layer evaluates to `1` iff every layer variable takes its non-canalizing value. -/
lemma layer_eval_eq_one_iff {n : ℕ} (L : CanalizingLayer n) (x : Fin n → Bool) :
    L.eval x = 1 ↔ ∀ j ∈ L.vars, x j = !(boolEquivZMod2.symm (L.shift j)) := by
  constructor
  · intro h1 j hj
    have hne0 : L.eval x ≠ 0 := by rw [h1]; decide
    have hne : x j ≠ boolEquivZMod2.symm (L.shift j) :=
      fun heq ↦ hne0 ((layer_eval_eq_zero_iff L x).mpr ⟨j, hj, heq⟩)
    cases hxj : x j <;> cases hs : boolEquivZMod2.symm (L.shift j) <;> simp_all
  · intro hall
    have hne0 : L.eval x ≠ 0 := by
      intro h0
      obtain ⟨j, hj, heq⟩ := (layer_eval_eq_zero_iff L x).mp h0
      have h1 := hall j hj
      rw [heq] at h1
      cases boolEquivZMod2.symm (L.shift j) <;> simp at h1
    rcases zmod2_eq_zero_or_one (L.eval x) with h0 | h1
    · exact False.elim (hne0 h0)
    · exact h1

/-- When the first canalizing layer evaluates to `0`, `evalNestedLayers` collapses to `q`. -/
lemma evalNestedLayers_of_head_eq_zero {n : ℕ} {L : CanalizingLayer n}
    {rest : List (CanalizingLayer n)} {x : Fin n → Bool} (h0 : L.eval x = 0)
    (pC : (Fin n → Bool) → ZMod 2) (q : ZMod 2) :
    evalNestedLayers (L :: rest) pC q x = q := by
  cases rest <;> simp [evalNestedLayers, h0]

/-- Recursive evaluation step for `evalNestedLayers` when at least two layers remain. -/
lemma evalNestedLayers_cons {n : ℕ} (L₁ L₂ : CanalizingLayer n)
    (rest : List (CanalizingLayer n)) (pC : (Fin n → Bool) → ZMod 2) (q : ZMod 2)
    (x : Fin n → Bool) :
    evalNestedLayers (L₁ :: L₂ :: rest) pC q x =
      if L₁.eval x = 0 then q else evalNestedLayers (L₂ :: rest) pC 1 x + q := by
  dsimp only [evalNestedLayers]
  rcases zmod2_eq_zero_or_one (L₁.eval x) with h0 | h1
  · rw [h0]; simp
  · rw [h1, one_mul]
    split_ifs with h0
    · exfalso; revert h0; decide
    · ring

/-- Membership characterization for `layerVarsUnion`. -/
lemma mem_layerVarsUnion_iff {n : ℕ} (layers : List (CanalizingLayer n)) (i : Fin n) :
    i ∈ layerVarsUnion layers ↔ ∃ L ∈ layers, i ∈ L.vars := by
  induction layers with
  | nil => simp [layerVarsUnion]
  | cons L rest ih =>
    simp only [layerVarsUnion, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

/-- Every variable in the first layer of a valid extended monomial form canalizes `f` to `q`. -/
lemma head_isCanalizingVar_of_validForm {n : ℕ} {f : (Fin n → Bool) → Bool}
    {L : CanalizingLayer n} {rest : List (CanalizingLayer n)}
    {core : (Fin n → Bool) → Bool} {q : ZMod 2}
    (hvalid : IsValidExtendedMonomialForm f (L :: rest) core q)
    {i : Fin n} (hi : i ∈ L.vars) :
    IsCanalizingVar f i (boolEquivZMod2.symm (L.shift i)) (boolEquivZMod2.symm q) := by
  rcases hvalid with ⟨heval, hpair, hcore_supp, _, hcore_one, _, _, _⟩
  rw [isCanalizingVar_def]
  refine ⟨fun x hxi ↦ ?_, ?_⟩
  · have hL0 : L.eval x = 0 := (layer_eval_eq_zero_iff L x).mpr ⟨i, hi, hxi⟩
    have hfx := heval x
    rw [evalNestedLayers_of_head_eq_zero hL0] at hfx
    exact boolEquivZMod2.injective (hfx.trans (boolEquivZMod2.apply_symm_apply q).symm)
  · cases rest with
    | nil =>
      obtain ⟨x₀, hx₀⟩ := hcore_one
      let x : Fin n → Bool := fun j ↦
        if j ∈ L.vars then !(boolEquivZMod2.symm (L.shift j)) else x₀ j
      have hxi : x i ≠ boolEquivZMod2.symm (L.shift i) := by
        simp only [x, hi, ↓reduceIte]
        cases boolEquivZMod2.symm (L.shift i) <;> decide
      have hL1 : L.eval x = 1 := by
        refine (layer_eval_eq_one_iff L x).mpr fun j hj ↦ ?_
        simp [x, hj]
      have hcore_x : core x = true := by
        rw [← hx₀]
        refine eq_of_eqOn_essentialVars core fun j hj ↦ ?_
        have hnot_u : j ∉ layerVarsUnion [L] := hcore_supp j hj
        have hnot_L : j ∉ L.vars := fun hmem ↦
          hnot_u ((mem_layerVarsUnion_iff [L] j).mpr ⟨L, List.mem_singleton.mpr rfl, hmem⟩)
        simp [x, hnot_L]
      have hfx := heval x
      dsimp only [evalNestedLayers] at hfx
      rw [hL1, hcore_x, one_mul] at hfx
      refine ⟨x, hxi, fun hfb ↦ ?_⟩
      rw [hfb, boolEquivZMod2.apply_symm_apply, add_comm] at hfx
      exact zmod2_add_one_ne q hfx.symm
    | cons L₂ rest₂ =>
      obtain ⟨i₂, hi₂⟩ := L₂.nonempty
      have hdisj : Disjoint L.vars L₂.vars :=
        (List.pairwise_cons.mp hpair).1 L₂.vars
          (List.mem_map.mpr ⟨L₂, List.mem_cons_self, rfl⟩)
      let x : Fin n → Bool := fun j ↦
        if j ∈ L.vars then !(boolEquivZMod2.symm (L.shift j))
        else boolEquivZMod2.symm (L₂.shift j)
      have hxi : x i ≠ boolEquivZMod2.symm (L.shift i) := by
        simp only [x, hi, ↓reduceIte]
        cases boolEquivZMod2.symm (L.shift i) <;> decide
      have hL1 : L.eval x = 1 := by
        refine (layer_eval_eq_one_iff L x).mpr fun j hj ↦ ?_
        simp [x, hj]
      have hL2 : L₂.eval x = 0 := by
        refine (layer_eval_eq_zero_iff L₂ x).mpr ⟨i₂, hi₂, ?_⟩
        simp [x, Finset.disjoint_right.mp hdisj hi₂]
      have hfx := heval x
      rw [evalNestedLayers_cons, ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL1] at h0; cases h0),
        evalNestedLayers_of_head_eq_zero hL2] at hfx
      refine ⟨x, hxi, fun hfb ↦ ?_⟩
      rw [hfb, boolEquivZMod2.apply_symm_apply, add_comm] at hfx
      exact zmod2_add_one_ne q hfx.symm

/-- Base case of Theorem 2.5 when `f` is non-canalizing and not identically `false`. -/
lemma validForm_of_not_isCanalizing {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hnc : ¬IsCanalizing f) (hf0 : f ≠ (fun _ ↦ false)) :
    (IsValidExtendedMonomialForm f [] f 0) ∧
    (∀ layers core q, IsValidExtendedMonomialForm f layers core q →
      layers = [] ∧ core = f ∧ q = 0) := by
  refine ⟨⟨fun x ↦ by simp [evalNestedLayers], List.Pairwise.nil,
    fun _ _ ↦ by simp [layerVarsUnion], hnc, ?_, ?_, ?_, fun _ ↦ rfl⟩, ?_⟩
  · by_contra hall
    push Not at hall
    exact hf0 (funext fun x ↦ Bool.eq_false_iff.mpr (hall x))
  · intro _ _ hne
    exact False.elim (hne rfl)
  · rintro _ ⟨_, hL, _⟩
    cases hL
  · intro layers core q hvalid
    have hlayers_nil : layers = [] := by
      cases layers with
      | nil => rfl
      | cons L rest =>
        obtain ⟨i, hi⟩ := L.nonempty
        exact False.elim (hnc ((isCanalizing_iff f).mpr
          ⟨i, _, _, head_isCanalizingVar_of_validForm hvalid hi⟩))
    subst hlayers_nil
    have hq0 : q = 0 := hvalid.2.2.2.2.2.2.2 rfl
    subst hq0
    have hcore_eq : core = f := by
      funext x
      have hx := hvalid.1 x
      dsimp only [evalNestedLayers] at hx
      rw [add_zero] at hx
      exact (boolEquivZMod2.injective hx).symm
    exact ⟨rfl, hcore_eq, rfl⟩

/-- Exceptional case (ii) of Theorem 2.5: a single variable canalizes `f` to `false` on `a` and to
`true` on `!a`, yielding the unique extended monomial form `([L₀], fun _ ↦ true, 0)`. -/
lemma validForm_singleVar_twoOutputs {n : ℕ} {f : (Fin n → Bool) → Bool}
    (i : Fin n) (a : Bool) (h0 : IsCanalizingVar f i a false) (h1 : IsCanalizingVar f i (!a) true) :
    ∃! p : List (CanalizingLayer n) × ((Fin n → Bool) → Bool) × ZMod 2,
      IsValidExtendedMonomialForm f p.1 p.2.1 p.2.2 := by
  let L₀ : CanalizingLayer n :=
    { vars := {i}
      shift := Pi.single i (boolEquivZMod2 a)
      nonempty := Finset.singleton_nonempty i
      support_shift := fun j hj ↦ Pi.single_eq_of_ne (Finset.notMem_singleton.mp hj) _ }
  have hf_val : ∀ x : Fin n → Bool, boolEquivZMod2 (f x) = L₀.eval x := by
    intro x
    by_cases hxa : x i = a
    · have hfx : f x = false := (isCanalizingVar_def f i a false).mp h0 |>.1 x hxa
      have hL : L₀.eval x = 0 :=
        (layer_eval_eq_zero_iff L₀ x).mpr ⟨i, Finset.mem_singleton_self i, by
          cases a <;> simp [L₀, hxa]⟩
      rw [hfx, hL]; rfl
    · have hxna : x i = !a := by
        cases hxi : x i <;> cases ha : a <;> simp_all
      have hfx : f x = true := (isCanalizingVar_def f i (!a) true).mp h1 |>.1 x hxna
      have hL : L₀.eval x = 1 := by
        refine (layer_eval_eq_one_iff L₀ x).mpr fun j hj ↦ ?_
        rw [Finset.mem_singleton.mp hj]
        cases a <;> simp [L₀, hxna]
      rw [hfx, hL]; rfl
  refine ⟨([L₀], fun _ ↦ true, 0), ?_, ?_⟩
  · refine ⟨fun x ↦ ?_, by simp [L₀], fun j hj ↦ ?_,
      not_isCanalizing_const true, ⟨fun _ ↦ false, rfl⟩,
      fun _ hlen _ ↦ absurd rfl hlen,
      fun _ _ ↦ rfl,
      fun hnil ↦ by cases hnil⟩
    · dsimp only [evalNestedLayers]
      rw [hf_val x]
      change L₀.eval x = L₀.eval x * 1 + 0
      ring
    · rw [essentialVars_const] at hj
      exact False.elim (Finset.notMem_empty j hj)
  · rintro ⟨layers, core, q⟩ hvalid
    have hcan_f : IsCanalizing f := (isCanalizing_iff f).mpr ⟨i, a, false, h0⟩
    obtain ⟨L, rest, rfl⟩ : ∃ L rest, layers = L :: rest := by
      cases layers with
      | nil =>
        have hnc : ¬IsCanalizing f := by
          have hcore_eq : core = f := by
            funext x
            have hx := hvalid.1 x
            have hq0 : q = 0 := hvalid.2.2.2.2.2.2.2 rfl
            dsimp only [evalNestedLayers] at hx
            rw [hq0, add_zero] at hx
            exact (boolEquivZMod2.injective hx).symm
          rw [← hcore_eq]; exact hvalid.2.2.2.1
        exact False.elim (hnc hcan_f)
      | cons L rest => exact ⟨L, rest, rfl⟩
    have hvars : L.vars = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      refine ⟨fun hj ↦ ?_, fun hji ↦ hji ▸ ?_⟩
      · by_contra hji
        have hcan_j := head_isCanalizingVar_of_validForm hvalid hj
        have hq0 : boolEquivZMod2.symm q = false := hcan_j.output_eq_of_ne hji h0
        have hq1 : boolEquivZMod2.symm q = true := hcan_j.output_eq_of_ne hji h1
        rw [hq0] at hq1
        exact Bool.noConfusion hq1
      · obtain ⟨k, hk⟩ := L.nonempty
        have hki : k = i := by
          by_contra hki
          have hcan_k := head_isCanalizingVar_of_validForm hvalid hk
          have hq0 : boolEquivZMod2.symm q = false := hcan_k.output_eq_of_ne hki h0
          have hq1 : boolEquivZMod2.symm q = true := hcan_k.output_eq_of_ne hki h1
          rw [hq0] at hq1
          exact Bool.noConfusion hq1
        exact hki ▸ hk
    have hrest_nil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons L₂ rest₂ =>
        obtain ⟨j₂, hj₂⟩ := L₂.nonempty
        have hdisj12 : Disjoint L.vars L₂.vars :=
          (List.pairwise_cons.mp hvalid.2.1).1 L₂.vars
            (List.mem_map.mpr ⟨L₂, List.mem_cons_self, rfl⟩)
        have hj₂_ne : j₂ ≠ i := by
          rw [hvars] at hdisj12
          exact fun heq ↦
            Finset.disjoint_left.mp hdisj12 (Finset.mem_singleton_self i) (heq ▸ hj₂)
        let sL := boolEquivZMod2.symm (L.shift i)
        -- `x_ne` sets `x i = !sL`, `L₂.eval = 0`, so `boolEquivZMod2 (f x_ne) = 1 + q`.
        let x_ne : Fin n → Bool := fun k ↦ if k = i then !sL else boolEquivZMod2.symm (L₂.shift k)
        have hL_ne : L.eval x_ne = 1 := by
          refine (layer_eval_eq_one_iff L x_ne).mpr fun k hk ↦ ?_
          rw [hvars, Finset.mem_singleton] at hk
          subst hk; simp [x_ne, sL]
        have hL2_ne : L₂.eval x_ne = 0 :=
          (layer_eval_eq_zero_iff L₂ x_ne).mpr ⟨j₂, hj₂, by simp [x_ne, hj₂_ne]⟩
        have hfne := hvalid.1 x_ne
        rw [evalNestedLayers_cons,
          ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL_ne] at h0; cases h0),
          evalNestedLayers_of_head_eq_zero hL2_ne] at hfne
        -- `x_ne2` sets `x i = !sL`, `L₂.eval = 1`, and next layer / core = `1`,
        -- so `boolEquivZMod2 (f x_ne2) = q`.
        have hex_q : ∃ x_ne2 : Fin n → Bool, x_ne2 i = !sL ∧ boolEquivZMod2 (f x_ne2) = q := by
          cases rest₂ with
          | nil =>
            obtain ⟨x₀, hx₀⟩ := hvalid.2.2.2.2.1
            let x_ne2 : Fin n → Bool := fun k ↦
              if k = i then !sL
              else if k ∈ L₂.vars then !(boolEquivZMod2.symm (L₂.shift k))
              else x₀ k
            refine ⟨x_ne2, by simp [x_ne2], ?_⟩
            have hL1' : L.eval x_ne2 = 1 := by
              refine (layer_eval_eq_one_iff L x_ne2).mpr fun k hk ↦ ?_
              rw [hvars, Finset.mem_singleton] at hk
              subst hk; simp [x_ne2, sL]
            have hL2' : L₂.eval x_ne2 = 1 := by
              refine (layer_eval_eq_one_iff L₂ x_ne2).mpr fun k hk ↦ ?_
              have hki : k ≠ i := fun heq ↦
                Finset.disjoint_left.mp (hvars ▸ hdisj12) (Finset.mem_singleton_self i) (heq ▸ hk)
              simp [x_ne2, hki, hk]
            have hcore' : core x_ne2 = true := by
              rw [← hx₀]
              refine eq_of_eqOn_essentialVars core fun k hk ↦ ?_
              have hnot_u := hvalid.2.2.1 k hk
              have hki : k ≠ i := fun heq ↦
                hnot_u ((mem_layerVarsUnion_iff [L, L₂] k).mpr
                  ⟨L, by simp, hvars ▸ Finset.mem_singleton.mpr heq⟩)
              have hkL2 : k ∉ L₂.vars := fun hm ↦
                hnot_u ((mem_layerVarsUnion_iff [L, L₂] k).mpr ⟨L₂, by simp, hm⟩)
              simp [x_ne2, hki, hkL2]
            have hf2 := hvalid.1 x_ne2
            rw [evalNestedLayers_cons,
              ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL1'] at h0; cases h0)] at hf2
            dsimp only [evalNestedLayers] at hf2
            rw [hL2', hcore', one_mul] at hf2
            change boolEquivZMod2 (f x_ne2) = 1 + 1 + q at hf2
            have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
            rw [h11, zero_add] at hf2
            exact hf2
          | cons L₃ rest₃ =>
            obtain ⟨j₃, hj₃⟩ := L₃.nonempty
            have hdisj23 : Disjoint L₂.vars L₃.vars :=
              (List.pairwise_cons.mp (List.pairwise_cons.mp hvalid.2.1).2).1 L₃.vars
                (List.mem_map.mpr ⟨L₃, List.mem_cons_self, rfl⟩)
            have hdisj13 : Disjoint L.vars L₃.vars :=
              (List.pairwise_cons.mp hvalid.2.1).1 L₃.vars
                (List.mem_map.mpr ⟨L₃, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
            let x_ne2 : Fin n → Bool := fun k ↦
              if k = i then !sL
              else if k ∈ L₂.vars then !(boolEquivZMod2.symm (L₂.shift k))
              else boolEquivZMod2.symm (L₃.shift k)
            refine ⟨x_ne2, by simp [x_ne2], ?_⟩
            have hL1' : L.eval x_ne2 = 1 := by
              refine (layer_eval_eq_one_iff L x_ne2).mpr fun k hk ↦ ?_
              rw [hvars, Finset.mem_singleton] at hk
              subst hk; simp [x_ne2, sL]
            have hL2' : L₂.eval x_ne2 = 1 := by
              refine (layer_eval_eq_one_iff L₂ x_ne2).mpr fun k hk ↦ ?_
              have hki : k ≠ i := fun heq ↦
                Finset.disjoint_left.mp (hvars ▸ hdisj12) (Finset.mem_singleton_self i) (heq ▸ hk)
              simp [x_ne2, hki, hk]
            have hL3' : L₃.eval x_ne2 = 0 := by
              refine (layer_eval_eq_zero_iff L₃ x_ne2).mpr ⟨j₃, hj₃, ?_⟩
              have hj3_i : j₃ ≠ i := fun heq ↦
                Finset.disjoint_left.mp (hvars ▸ hdisj13) (Finset.mem_singleton_self i) (heq ▸ hj₃)
              simp [x_ne2, hj3_i, Finset.disjoint_right.mp hdisj23 hj₃]
            have hf2 := hvalid.1 x_ne2
            rw [evalNestedLayers_cons,
              ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL1'] at h0; cases h0),
              evalNestedLayers_cons,
              ite_eq_right_iff.mpr (fun h0 ↦ by rw [hL2'] at h0; cases h0),
              evalNestedLayers_of_head_eq_zero hL3'] at hf2
            have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
            rw [h11, zero_add] at hf2
            exact hf2
        obtain ⟨x_ne2, hx_ne2_i, hf2⟩ := hex_q
        have hfx_ne_diff : f x_ne ≠ f x_ne2 := by
          intro heq
          have h12 : (1 : ZMod 2) + q = q :=
            hfne.symm.trans ((congrArg boolEquivZMod2 heq).trans hf2)
          rw [add_comm] at h12
          exact zmod2_add_one_ne q h12
        by_cases hsa : sL = a
        · have hf1' : f x_ne = true :=
            (isCanalizingVar_def f i (!a) true).mp h1 |>.1 x_ne (by simp [x_ne, hsa])
          have hf2' : f x_ne2 = true :=
            (isCanalizingVar_def f i (!a) true).mp h1 |>.1 x_ne2 (by simp [hx_ne2_i, hsa])
          exact False.elim (hfx_ne_diff (hf1'.trans hf2'.symm))
        · have hsna : sL = !a := by cases hs : sL <;> cases ha : a <;> simp_all
          have hf1' : f x_ne = false :=
            (isCanalizingVar_def f i a false).mp h0 |>.1 x_ne (by simp [x_ne, hsna])
          have hf2' : f x_ne2 = false :=
            (isCanalizingVar_def f i a false).mp h0 |>.1 x_ne2 (by simp [hx_ne2_i, hsna])
          exact False.elim (hfx_ne_diff (hf1'.trans hf2'.symm))
    subst hrest_nil
    have hcore_true : core = (fun _ ↦ true) := by
      funext y
      by_contra hfalse
      have hy0 : core y = false := Bool.eq_false_iff.mpr hfalse
      let sL := boolEquivZMod2.symm (L.shift i)
      let x_eq : Fin n → Bool := fun k ↦ if k = i then sL else y k
      let x_ne : Fin n → Bool := fun k ↦ if k = i then !sL else y k
      have hcore_ne : core x_ne = false := by
        rw [← hy0]
        refine eq_of_eqOn_essentialVars core fun j hj ↦ ?_
        have hji : j ≠ i := by
          intro heq
          have hnot_u := hvalid.2.2.1 j hj
          exact hnot_u ((mem_layerVarsUnion_iff [L] j).mpr
            ⟨L, List.mem_singleton.mpr rfl, hvars ▸ Finset.mem_singleton.mpr heq⟩)
        simp [x_ne, hji]
      have hL_eq : L.eval x_eq = 0 :=
        (layer_eval_eq_zero_iff L x_eq).mpr
          ⟨i, hvars ▸ Finset.mem_singleton_self i, by simp [x_eq, sL]⟩
      have hL_ne : L.eval x_ne = 1 := by
        refine (layer_eval_eq_one_iff L x_ne).mpr fun k hk ↦ ?_
        rw [hvars, Finset.mem_singleton] at hk
        subst hk; simp [x_ne, sL]
      have hfeq := hvalid.1 x_eq
      dsimp only [evalNestedLayers] at hfeq
      rw [hL_eq, zero_mul, zero_add] at hfeq
      have hfne := hvalid.1 x_ne
      dsimp only [evalNestedLayers] at hfne
      rw [hL_ne, hcore_ne] at hfne
      change boolEquivZMod2 (f x_ne) = 1 * 0 + q at hfne
      rw [one_mul, zero_add] at hfne
      have hsame : f x_eq = f x_ne := boolEquivZMod2.injective (hfeq.trans hfne.symm)
      by_cases hsa : sL = a
      · have hf0' : f x_eq = false :=
          (isCanalizingVar_def f i a false).mp h0 |>.1 x_eq (by simp [x_eq, hsa])
        have hf1' : f x_ne = true :=
          (isCanalizingVar_def f i (!a) true).mp h1 |>.1 x_ne (by simp [x_ne, hsa])
        rw [hf0', hf1'] at hsame
        exact Bool.noConfusion hsame
      · have hsna : sL = !a := by cases hs : sL <;> cases ha : a <;> simp_all
        have hf1' : f x_eq = true :=
          (isCanalizingVar_def f i (!a) true).mp h1 |>.1 x_eq (by simp [x_eq, hsna])
        have hf0' : f x_ne = false :=
          (isCanalizingVar_def f i a false).mp h0 |>.1 x_ne (by simp [x_ne, hsna])
        rw [hf1', hf0'] at hsame
        exact Bool.noConfusion hsame
    have hq0 : q = 0 :=
      hvalid.2.2.2.2.2.2.1 hcore_true ⟨L, rfl, by rw [hvars, Finset.card_singleton]⟩
    have hL_eq_L0 : L = L₀ := by
      refine CanalizingLayer.ext hvars (funext fun j ↦ ?_)
      by_cases hji : j = i
      · subst hji
        have hcan_j :=
          head_isCanalizingVar_of_validForm hvalid (hvars ▸ Finset.mem_singleton_self j)
        rw [hq0] at hcan_j
        change IsCanalizingVar f j (boolEquivZMod2.symm (L.shift j)) false at hcan_j
        have hshift_eq : boolEquivZMod2.symm (L.shift j) = a := by
          by_contra hne
          have hna : boolEquivZMod2.symm (L.shift j) = !a := by
            cases h1' : boolEquivZMod2.symm (L.shift j) <;> cases ha : a <;> simp_all
          rw [hna] at hcan_j
          obtain ⟨x, _, hxb⟩ := (isCanalizingVar_def f j a false).mp h0 |>.2
          have hxa_ne : x j = !a := by
            cases hxj : x j <;> cases ha : a <;> simp_all
          exact hxb ((isCanalizingVar_def f j (!a) false).mp hcan_j |>.1 x hxa_ne)
        have hL_s : L.shift j = boolEquivZMod2 a :=
          boolEquivZMod2.symm.injective (hshift_eq.trans (boolEquivZMod2.symm_apply_apply a).symm)
        simp [L₀, hL_s]
      · rw [L.support_shift j (by rw [hvars]; exact Finset.notMem_singleton.mpr hji),
          L₀.support_shift j (Finset.notMem_singleton.mpr hji)]
    simp only [Prod.mk.injEq, List.cons.injEq, and_true]
    exact ⟨hL_eq_L0, hcore_true, hq0⟩

/-- Lift a canalizing layer from `Fin m` to `Fin n` along an equivalence
`e : Fin m ≃ {u : Fin n // u ∉ S}`. -/
@[expose, nolint defsWithUnderscore]
def liftLayer {n m : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ {u : Fin n // u ∉ S})
    (L : CanalizingLayer m) : CanalizingLayer n where
  vars := L.vars.map ⟨fun k ↦ (e k).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  shift := fun u ↦ if hu : u ∈ S then 0 else L.shift (e.symm ⟨u, hu⟩)
  nonempty := L.nonempty.map
  support_shift := fun u hu ↦ by
    by_cases huS : u ∈ S
    · simp [huS]
    · simp only [huS, ↓reduceDIte]
      refine L.support_shift _ fun hmem ↦ hu ?_
      refine Finset.mem_map.mpr ⟨e.symm ⟨u, huS⟩, hmem, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨u, huS⟩)

/-- Restrict a canalizing layer on `Fin n` disjoint from `S` to `Fin m` along
`e : Fin m ≃ {u : Fin n // u ∉ S}`. -/
@[expose, nolint defsWithUnderscore]
def restrictLayer {n m : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ {u : Fin n // u ∉ S})
    (L : CanalizingLayer n) (hdisj : Disjoint L.vars S) : CanalizingLayer m where
  vars := Finset.univ.filter (fun k ↦ (e k).1 ∈ L.vars)
  shift := fun k ↦ L.shift (e k).1
  nonempty := by
    obtain ⟨u, hu⟩ := L.nonempty
    have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
    refine ⟨e.symm ⟨u, huS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have heq : (e (e.symm ⟨u, huS⟩)).1 = u :=
      congrArg Subtype.val (e.apply_symm_apply ⟨u, huS⟩)
    rwa [heq]
  support_shift := fun k hk ↦
    L.support_shift (e k).1 (fun hmem ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩))

/-- Lifting a layer preserves the cardinality of its variable set. -/
lemma liftLayer_vars_card {n m : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ {u : Fin n // u ∉ S})
    (L : CanalizingLayer m) :
    (liftLayer e L).vars.card = L.vars.card :=
  Finset.card_map _ (s := L.vars)

/-- The variable set of `liftLayer e L` is disjoint from `S`. -/
lemma disjoint_liftLayer_vars {n m : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ {u : Fin n // u ∉ S})
    (L : CanalizingLayer m) :
    Disjoint (liftLayer e L).vars S := by
  rw [Finset.disjoint_left]
  intro u hu
  rcases Finset.mem_map.mp hu with ⟨k, _, rfl⟩
  exact (e k).2

/-- Evaluation of `liftLayer e L` on `x` agrees with evaluation of `L` on `fun k ↦ x (e k).1`. -/
lemma liftLayer_eval {n m : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ {u : Fin n // u ∉ S})
    (L : CanalizingLayer m) (x : Fin n → Bool) :
    (liftLayer e L).eval x = L.eval (fun k ↦ x (e k).1) := by
  dsimp only [CanalizingLayer.eval, liftLayer]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  change boolEquivZMod2 (x (e k).1) +
      (if hu : (e k).1 ∈ S then 0 else L.shift (e.symm ⟨(e k).1, hu⟩)) =
    boolEquivZMod2 (x (e k).1) + L.shift k
  simp [(e k).2]

/-- Lifting a restricted layer recovers the original layer. -/
lemma liftLayer_restrictLayer {n m : ℕ} {S : Finset (Fin n)}
    (e : Fin m ≃ {u : Fin n // u ∉ S}) (L : CanalizingLayer n) (hdisj : Disjoint L.vars S) :
    liftLayer e (restrictLayer e L hdisj) = L := by
  refine CanalizingLayer.ext ?_ (funext fun u ↦ ?_)
  · ext u
    simp only [liftLayer, restrictLayer, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨k, hk, hku⟩ ↦ hku ▸ hk, fun hu ↦ ?_⟩
    have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
    refine ⟨e.symm ⟨u, huS⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨u, huS⟩)⟩
    have heq : (e (e.symm ⟨u, huS⟩)).1 = u :=
      congrArg Subtype.val (e.apply_symm_apply ⟨u, huS⟩)
    rwa [heq]
  · dsimp only [liftLayer, restrictLayer]
    split_ifs with huS
    · exact (L.support_shift u (Finset.disjoint_right.mp hdisj huS)).symm
    · have heq : (e (e.symm ⟨u, huS⟩)).1 = u :=
        congrArg Subtype.val (e.apply_symm_apply ⟨u, huS⟩)
      rw [heq]

/-- Restricting a lifted layer recovers the original layer. -/
lemma restrictLayer_liftLayer {n m : ℕ} {S : Finset (Fin n)}
    (e : Fin m ≃ {u : Fin n // u ∉ S}) (L : CanalizingLayer m) :
    restrictLayer e (liftLayer e L) (disjoint_liftLayer_vars e L) = L := by
  refine CanalizingLayer.ext ?_ (funext fun k ↦ ?_)
  · ext k
    simp only [restrictLayer, liftLayer, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    exact ⟨fun ⟨k', hk', hkk'⟩ ↦ (e.injective (Subtype.ext hkk')) ▸ hk',
      fun hk ↦ ⟨k, hk, rfl⟩⟩
  · simp [restrictLayer, liftLayer, (e k).2]

end Papers.arxiv_2510_26556
