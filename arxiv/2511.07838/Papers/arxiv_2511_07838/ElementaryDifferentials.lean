module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.OscillatoryIntegrals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decorated Tree Spaces, Elementary Differentials $\Upsilon$, and Planar Shapes

This module formalizes the foundational Section 2 structures of `arXiv:2511.07838`:
concrete integer Fourier wavevectors `SymFreq (Fin d) ≃+ (Fin d → ℤ)`, the monomial decorated
tree spaces $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_j^k, \mathcal{T}_j^{m,k},
\mathcal{T}_j^{\le r, k}$ (`\eqref{space_deco}`), elementary differentials $\Upsilon(T)(v)$
(`\eqref{def_Upsilon}`, `\eqref{mid_point_rule}`), Section 2 cubic NLS examples for $\Upsilon$
and $\Pi$, and planar Duhamel shapes `PlanarShape`.

## Main declarations

- `symToFreq`, `freqToSym`, `liftPhase`, `liftMult`: canonical identification
  `SymFreq (Fin d) ≃+ (Fin d → ℤ)` and lifts of dispersion phases and Fourier multipliers.
- `InDuhamelTrees`, `InDuhamelTreesAt`, `InDuhamelTreesOrd`, `InDuhamelTreesLe`: decorated tree
  spaces $\mathcal{T}_j, \mathcal{T}_j^k, \mathcal{T}_j^{m,k}, \mathcal{T}_j^{\le r, k}$
  (`\eqref{space_deco}`).
- `monomDerivCoeff`, `elemDiff`: elementary differentials $\Upsilon(T)(v)$ (`\eqref{def_Upsilon}`,
  `\eqref{mid_point_rule}`), with cubic NLS formulas `elemDiff_nlsT0`..`elemDiff_nlsT3` and
  `treeOsc_nlsT0`, `treeOsc_nlsCorolla`, `treeOsc_nlsT1`.
- `PlanarShape`, `PlanarShape.ord`, `PlanarShape.Leaf`, `PlanarShape.rootFreq`,
  `PlanarShape.leafProd`, `PlanarShape.toErasedTree`, `PlanarShape.decorate`,
  `PlanarShape.elemDiff_decorate`: planar Duhamel shapes and their elementary differentials.

## Source correspondence

- Decorated tree spaces `\eqref{space_deco}` (`arXiv:2511.07838`, Section 2):
  `InDuhamelTrees`, `InDuhamelTreesAt`, `InDuhamelTreesOrd`, `InDuhamelTreesLe`.
- Elementary differentials `\eqref{def_Upsilon}`, `\eqref{mid_point_rule}` (`arXiv:2511.07838`,
  Section 2): `monomDerivCoeff`, `elemDiff`.
- Section 2 cubic NLS $\Upsilon$ and $\Pi$ examples (`arXiv:2511.07838`, Section 2):
  `elemDiff_nlsT0`..`elemDiff_nlsT3`, `treeOsc_nlsT0`, `treeOsc_nlsCorolla`, `treeOsc_nlsT1`.
  Note: in the display immediately following the symmetry-factor computation for $T_0, \dots, T_3$,
  the paper prints $\Upsilon[T_3](v) = 4 \bar{v}_{k_1} v_{k_2} v_{k_3} \bar{v}_{k_4} v_{k_5}$,
  which equals $\Upsilon[T_2](v)$ (`elemDiff_nlsT2`); for the depicted tree $T_3$, the leaf
  parities yield $\Upsilon[T_3](v) = 4 v_{k_1} \bar{v}_{k_2} \bar{v}_{k_3} v_{k_4} v_{k_5}$
  (`elemDiff_nlsT3`, counterexample `elemDiff_nlsT3_paper_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Concrete frequencies, decorated tree spaces $\mathcal{T}_j^{\le r,k}$, and $\Upsilon$ -/

/-- Canonical additive equivalence `SymFreq (Fin d) ≃+ (Fin d → ℤ)` identifying symbolic
frequency combinations on `Fin d` with concrete Fourier wavevectors $k \in \mathbb{Z}^d$. -/
noncomputable def symToFreq {d : ℕ} : SymFreq (Fin d) ≃+ (Fin d → ℤ) where
  toEquiv := Finsupp.equivFunOnFinite
  map_add' _ _ := rfl

/-- Inverse additive equivalence `(Fin d → ℤ) ≃+ SymFreq (Fin d)`. -/
noncomputable def freqToSym {d : ℕ} : (Fin d → ℤ) ≃+ SymFreq (Fin d) :=
  symToFreq.symm

@[simp, grind =]
theorem symToFreq_apply {d : ℕ} (ℓ : SymFreq (Fin d)) (r : Fin d) :
    symToFreq ℓ r = ℓ r := by rfl

@[simp, grind =]
theorem freqToSym_apply {d : ℕ} (k : Fin d → ℤ) (r : Fin d) :
    freqToSym k r = k r := by rfl

@[simp]
theorem symToFreq_freqToSym {d : ℕ} (k : Fin d → ℤ) : symToFreq (freqToSym k) = k :=
  symToFreq.apply_symm_apply k

@[simp]
theorem freqToSym_symToFreq {d : ℕ} (ℓ : SymFreq (Fin d)) : freqToSym (symToFreq ℓ) = ℓ :=
  symToFreq.symm_apply_apply ℓ

/-- Lift a concrete edge-phase function `ω : EdgeLabel → (Fin d → ℤ) → ℝ` to `SymFreq (Fin d)`. -/
noncomputable def liftPhase {d : ℕ} (ω : EdgeLabel → (Fin d → ℤ) → ℝ) :
    EdgeLabel → SymFreq (Fin d) → ℝ :=
  fun o ℓ ↦ ω o (symToFreq ℓ)

/-- Lift a concrete Fourier multiplier `μ : EdgeParity → (Fin d → ℤ) → ℂ` to `SymFreq (Fin d)`. -/
noncomputable def liftMult {d : ℕ} (μ : EdgeParity → (Fin d → ℤ) → ℂ) :
    EdgeParity → SymFreq (Fin d) → ℂ :=
  fun p ℓ ↦ μ p (symToFreq ℓ)

@[simp, grind =]
theorem liftPhase_apply {d : ℕ} (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (o : EdgeLabel)
    (ℓ : SymFreq (Fin d)) : liftPhase ω o ℓ = ω o (symToFreq ℓ) := by rfl

@[simp, grind =]
theorem liftMult_apply {d : ℕ} (μ : EdgeParity → (Fin d → ℤ) → ℂ) (p : EdgeParity)
    (ℓ : SymFreq (Fin d)) : liftMult μ p ℓ = μ p (symToFreq ℓ) := by rfl

/-- Recursive decorated tree spaces $\mathcal{T}_0$ (`a = .pos`) and $\mathcal{T}_1$ (`a = .conj`)
associated with the monomial nonlinearity $p(v, \bar{v}) = v^{n_+} \bar{v}^{n_-}$
(`\eqref{space_deco}`). -/
inductive InDuhamelTrees {ι : Type*} (nPos nNeg : ℕ) : EdgeParity → DecTree ι → Prop where
  | leaf (a : EdgeParity) (k : SymFreq ι) :
      InDuhamelTrees nPos nNeg a (leaf a k)
  | node (a : EdgeParity) (k : SymFreq ι)
      (posCh : Fin nPos → DecTree ι) (negCh : Fin nNeg → DecTree ι)
      (hpos : ∀ i, InDuhamelTrees nPos nNeg a (posCh i))
      (hneg : ∀ j, InDuhamelTrees nPos nNeg a.flip (negCh j))
      (hbal : k = (∑ i, (posCh i).rootFreq) - (∑ j, (negCh j).rootFreq)) :
      InDuhamelTrees nPos nNeg a
        (plantT1 a k
          {plantT2 a k ((Finset.univ.val.map posCh) + (Finset.univ.val.map negCh))})

/-- Subspace $\mathcal{T}_a^k \subseteq \mathcal{T}_a$ of Duhamel trees with root frequency `k`. -/
def InDuhamelTreesAt {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (k : SymFreq ι)
    (T : DecTree ι) : Prop :=
  InDuhamelTrees nPos nNeg a T ∧ T.rootFreq = k

/-- Graded slice $\mathcal{T}_a^{m, k} = \{T \in \mathcal{T}_a^k : |T|_{\mathrm{ord}} = m\}$
(`\eqref{space_deco}`). -/
def InDuhamelTreesOrd {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (m : ℕ) (k : SymFreq ι)
    (T : DecTree ι) : Prop :=
  InDuhamelTreesAt nPos nNeg a k T ∧ treeOrd T = m

/-- Truncated space $\mathcal{T}_a^{\le r, k} = \bigcup_{m=0}^r \mathcal{T}_a^{m, k}$
(`\eqref{space_deco}`). -/
def InDuhamelTreesLe {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (r : ℕ) (k : SymFreq ι)
    (T : DecTree ι) : Prop :=
  InDuhamelTreesAt nPos nNeg a k T ∧ treeOrd T ≤ r

@[simp]
theorem inDuhamelTreesAt_iff {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (k : SymFreq ι)
    (T : DecTree ι) :
    InDuhamelTreesAt nPos nNeg a k T ↔ InDuhamelTrees nPos nNeg a T ∧ T.rootFreq = k := by rfl

@[simp]
theorem inDuhamelTreesOrd_iff {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (m : ℕ)
    (k : SymFreq ι) (T : DecTree ι) :
    InDuhamelTreesOrd nPos nNeg a m k T ↔
      InDuhamelTreesAt nPos nNeg a k T ∧ treeOrd T = m := by rfl

@[simp]
theorem inDuhamelTreesLe_iff {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (r : ℕ)
    (k : SymFreq ι) (T : DecTree ι) :
    InDuhamelTreesLe nPos nNeg a r k T ↔
      InDuhamelTreesAt nPos nNeg a k T ∧ treeOrd T ≤ r := by rfl

/-- Every tree in $\mathcal{T}_a$ has root edge decoration $(\mathfrak{t}_1, a)$. -/
theorem InDuhamelTrees.rootLabel_eq {ι : Type*} {nPos nNeg : ℕ} {a : EdgeParity} {T : DecTree ι}
    (h : InDuhamelTrees nPos nNeg a T) : T.rootLabel = (.t1, a) := by
  cases h <;> simp [leaf_def, plantT1_def]

/-- Every tree in $\mathcal{T}_a$ satisfies the frequency conservation law
`\eqref{frequencies_identity}` at every inner node. -/
theorem InDuhamelTrees.isFreqBalanced {ι : Type*} {nPos nNeg : ℕ} {a : EdgeParity} {T : DecTree ι}
    (h : InDuhamelTrees nPos nNeg a T) : IsFreqBalanced T := by
  induction h with
  | leaf a k =>
    rw [leaf_def, isFreqBalanced_plant]
    exact ⟨fun h0 ↦ (h0 rfl).elim, fun c hc ↦ by simp at hc⟩
  | node a k posCh negCh hpos hneg hbal ihpos ihneg =>
    rw [plantT1_def, isFreqBalanced_plant]
    refine ⟨fun _ ↦ by simp [plantT2_def], fun c hc ↦ ?_⟩
    rw [Multiset.mem_singleton] at hc
    subst hc
    rw [plantT2_def, isFreqBalanced_plant]
    refine ⟨fun _ ↦ ?_, fun u hu ↦ ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
      have h1 : (Finset.univ.val.map
            ((fun c : DecTree ι ↦ c.rootLabel.2.sign • c.rootFreq) ∘ posCh)).sum =
          ∑ i : Fin nPos, a.sign • (posCh i).rootFreq := by
        change ∑ i : Fin nPos, (posCh i).rootLabel.2.sign • (posCh i).rootFreq = _
        exact Finset.sum_congr rfl fun i _ ↦ by rw [(hpos i).rootLabel_eq]
      have h2 : (Finset.univ.val.map
            ((fun c : DecTree ι ↦ c.rootLabel.2.sign • c.rootFreq) ∘ negCh)).sum =
          ∑ j : Fin nNeg, (-a.sign) • (negCh j).rootFreq := by
        change ∑ j : Fin nNeg, (negCh j).rootLabel.2.sign • (negCh j).rootFreq = _
        exact Finset.sum_congr rfl fun j _ ↦ by rw [(hneg j).rootLabel_eq, EdgeParity.sign_flip]
      rw [h1, h2, hbal, smul_sub, Finset.smul_sum, Finset.smul_sum]
      simp [neg_smul, sub_eq_add_neg]
    · rcases Multiset.mem_add.mp hu with h1 | h2
      · rcases Multiset.mem_map.mp h1 with ⟨i, _, rfl⟩; exact ihpos i
      · rcases Multiset.mem_map.mp h2 with ⟨j, _, rfl⟩; exact ihneg j

/-- Monomial partial-derivative coefficient $\partial_v^n \partial_{\bar{v}}^m p_a(0, 0)$ for
$p_0(v, \bar{v}) = v^{n_+} \bar{v}^{n_-}$ and $p_1(v, \bar{v}) = v^{n_-} \bar{v}^{n_+}$. -/
def monomDerivCoeff (nPos nNeg : ℕ) (a : EdgeParity) (nPosCh nNegCh : ℕ) : ℕ :=
  match a with
  | .pos => if nPosCh = nPos ∧ nNegCh = nNeg then nPos.factorial * nNeg.factorial else 0
  | .conj => if nPosCh = nNeg ∧ nNegCh = nPos then nPos.factorial * nNeg.factorial else 0

@[simp]
theorem monomDerivCoeff_pos (nPos nNeg nPosCh nNegCh : ℕ) :
    monomDerivCoeff nPos nNeg .pos nPosCh nNegCh =
      if nPosCh = nPos ∧ nNegCh = nNeg then nPos.factorial * nNeg.factorial else 0 := by rfl

@[simp]
theorem monomDerivCoeff_conj (nPos nNeg nPosCh nNegCh : ℕ) :
    monomDerivCoeff nPos nNeg .conj nPosCh nNegCh =
      if nPosCh = nNeg ∧ nNegCh = nPos then nPos.factorial * nNeg.factorial else 0 := by rfl

/-- Elementary differential $\Upsilon(T)(v)$ (`\eqref{def_Upsilon}`, `\eqref{mid_point_rule}`) for
a monomial nonlinearity $p(v, \bar{v}) = v^{n_+} \bar{v}^{n_-}$. -/
noncomputable def elemDiff {ι : Type*} (nPos nNeg : ℕ) (T : DecTree ι)
    (v : SymFreq ι → ℂ) : ℂ := by
  classical
  exact DecTree.fold
    (fun o k cs ↦
      match o.1 with
      | .t1 =>
        if cs = 0 then
          match o.2 with
          | .pos => v k
          | .conj => star (v k)
        else
          (cs.map Prod.snd).prod
      | .t2 =>
        let nP := (cs.filter fun p ↦ p.1.rootLabel.2 = .pos).card
        let nN := (cs.filter fun p ↦ p.1.rootLabel.2 = .conj).card
        (monomDerivCoeff nPos nNeg o.2 nP nN : ℂ) * (cs.map Prod.snd).prod)
    T

@[simp]
theorem elemDiff_leaf_pos {ι : Type*} (nPos nNeg : ℕ) (k : SymFreq ι) (v : SymFreq ι → ℂ) :
    elemDiff nPos nNeg (leaf .pos k) v = v k := by
  classical rw [elemDiff, leaf_def, DecTree.fold_plant]; simp

@[simp]
theorem elemDiff_leaf_conj {ι : Type*} (nPos nNeg : ℕ) (k : SymFreq ι) (v : SymFreq ι → ℂ) :
    elemDiff nPos nNeg (leaf .conj k) v = star (v k) := by
  classical rw [elemDiff, leaf_def, DecTree.fold_plant]; simp

theorem elemDiff_plantT1_singleton {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (k : SymFreq ι)
    (T : DecTree ι) (v : SymFreq ι → ℂ) :
    elemDiff nPos nNeg (plantT1 a k {T}) v = elemDiff nPos nNeg T v := by
  classical rw [elemDiff, plantT1_def, DecTree.fold_plant]; simp [elemDiff]

theorem elemDiff_plantT2 {ι : Type*} (nPos nNeg : ℕ) (a : EdgeParity) (k : SymFreq ι)
    (F : Forest ι) (v : SymFreq ι → ℂ) :
    elemDiff nPos nNeg (plantT2 a k F) v = by
      classical
      exact (monomDerivCoeff nPos nNeg a
        (F.filter fun c ↦ c.rootLabel.2 = .pos).card
        (F.filter fun c ↦ c.rootLabel.2 = .conj).card : ℂ) *
        (F.map fun c ↦ elemDiff nPos nNeg c v).prod := by
  classical
  rw [elemDiff, plantT2_def, DecTree.fold_plant]
  have hcard : ∀ b : EdgeParity,
      ((F.map fun c ↦ (c, elemDiff nPos nNeg c v)).filter fun p ↦ p.1.rootLabel.2 = b).card =
        (F.filter fun c ↦ c.rootLabel.2 = b).card := fun b ↦ by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  have hprod : ((F.map fun c ↦ (c, elemDiff nPos nNeg c v)).map Prod.snd).prod =
      (F.map fun c ↦ elemDiff nPos nNeg c v).prod := by
    rw [Multiset.map_map]; rfl
  change (monomDerivCoeff nPos nNeg a
    ((F.map fun c ↦ (c, elemDiff nPos nNeg c v)).filter fun p ↦ p.1.rootLabel.2 = .pos).card
    ((F.map fun c ↦ (c, elemDiff nPos nNeg c v)).filter fun p ↦ p.1.rootLabel.2 = .conj).card :
      ℂ) * ((F.map fun c ↦ (c, elemDiff nPos nNeg c v)).map Prod.snd).prod = _
  rw [hcard .pos, hcard .conj, hprod]

/-! ### 2. Section 2 cubic NLS examples for $\Upsilon$ and $\Pi$ -/

private lemma rootLabel_leaf {ι : Type*} (p : EdgeParity) (k : SymFreq ι) :
    (leaf p k).rootLabel = (.t1, p) := by simp [leaf_def]

private lemma filter_parity_triple {ι : Type*} (T₁ T₂ T₃ : DecTree ι) (b : EdgeParity) :
    (({T₁, T₂, T₃} : Forest ι).filter fun c ↦ c.rootLabel.2 = b).card =
      (if T₁.rootLabel.2 = b then 1 else 0) + (if T₂.rootLabel.2 = b then 1 else 0) +
        (if T₃.rootLabel.2 = b then 1 else 0) := by
  classical
  have h : ({T₁, T₂, T₃} : Forest ι) = T₁ ::ₘ T₂ ::ₘ T₃ ::ₘ 0 := rfl
  rw [h]
  simp only [Multiset.filter_cons, Multiset.filter_zero]
  split_ifs <;> simp

/-- Section 2 cubic NLS elementary differential $\Upsilon[T_0](v) = v_k$. -/
theorem elemDiff_nlsT0 {ι : Type*} (k : SymFreq ι) (v : SymFreq ι → ℂ) :
    elemDiff 2 1 (nlsT0 k) v = v k := by
  rw [nlsT0_def, elemDiff_leaf_pos]

/-- Section 2 cubic NLS elementary differential
$\Upsilon[T_1](v) = 2 \bar{v}_{k_1} v_{k_2} v_{k_3}$. -/
theorem elemDiff_nlsT1 {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) (v : SymFreq ι → ℂ) :
    elemDiff 2 1 (nlsT1 k₁ k₂ k₃) v = 2 * star (v k₁) * v k₂ * v k₃ := by
  classical
  rw [nlsT1_def, elemDiff_plantT1_singleton, nlsCorolla_def, elemDiff_plantT2,
    filter_parity_triple, filter_parity_triple]
  simp only [rootLabel_leaf, reduceCtorEq, ↓reduceIte, zero_add, Nat.reduceAdd, add_zero,
    monomDerivCoeff_pos, and_self, Nat.factorial_two, Nat.factorial_one, mul_one, Nat.cast_ofNat,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, elemDiff_leaf_conj, elemDiff_leaf_pos]
  ring

/-- Section 2 cubic NLS elementary differential for $T_2$:
$\Upsilon[T_2](v) = 4 \bar{v}_{k_1} v_{k_2} v_{k_3} \bar{v}_{k_4} v_{k_5}$. -/
theorem elemDiff_nlsT2 {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) (v : SymFreq ι → ℂ) :
    elemDiff 2 1 (nlsT2 k₁ k₂ k₃ k₄ k₅) v =
      4 * star (v k₁) * v k₂ * v k₃ * star (v k₄) * v k₅ := by
  classical
  have hinner : elemDiff 2 1 (plantT1 .pos (-k₁ + k₂ + k₃) {nlsCorolla k₁ k₂ k₃}) v =
      2 * star (v k₁) * v k₂ * v k₃ := by
    simpa [nlsT1_def] using elemDiff_nlsT1 k₁ k₂ k₃ v
  rw [nlsT2_def, elemDiff_plantT1_singleton, elemDiff_plantT2, filter_parity_triple,
    filter_parity_triple]
  have hr2 : (plantT1 .pos (-k₁ + k₂ + k₃) {nlsCorolla k₁ k₂ k₃}).rootLabel.2 = .pos := by
    simp [plantT1_def]
  simp only [rootLabel_leaf, hr2, reduceCtorEq, ↓reduceIte, zero_add, Nat.reduceAdd, add_zero,
    monomDerivCoeff_pos, and_self, Nat.factorial_two, Nat.factorial_one, mul_one, Nat.cast_ofNat,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, elemDiff_leaf_conj, elemDiff_leaf_pos, hinner]
  ring

/-- Section 2 cubic NLS elementary differential for $T_3$:
$\Upsilon[T_3](v) = 4 v_{k_1} \bar{v}_{k_2} \bar{v}_{k_3} v_{k_4} v_{k_5}$. -/
theorem elemDiff_nlsT3 {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) (v : SymFreq ι → ℂ) :
    elemDiff 2 1 (nlsT3 k₁ k₂ k₃ k₄ k₅) v =
      4 * v k₁ * star (v k₂) * star (v k₃) * v k₄ * v k₅ := by
  classical
  have hinner : elemDiff 2 1 (plantT1 .conj (-k₁ + k₂ + k₃) {nlsCorollaConj k₁ k₂ k₃}) v =
      2 * v k₁ * star (v k₂) * star (v k₃) := by
    rw [elemDiff_plantT1_singleton, nlsCorollaConj_def, elemDiff_plantT2, filter_parity_triple,
      filter_parity_triple]
    simp only [rootLabel_leaf, reduceCtorEq, ↓reduceIte, zero_add, Nat.reduceAdd, add_zero,
      monomDerivCoeff_conj, and_self, Nat.factorial_two, Nat.factorial_one, mul_one,
      Nat.cast_ofNat, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, elemDiff_leaf_conj, elemDiff_leaf_pos]
    ring
  rw [nlsT3_def, elemDiff_plantT1_singleton, elemDiff_plantT2, filter_parity_triple,
    filter_parity_triple]
  have hr2 : (plantT1 .conj (-k₁ + k₂ + k₃) {nlsCorollaConj k₁ k₂ k₃}).rootLabel.2 = .conj := by
    simp [plantT1_def]
  simp only [rootLabel_leaf, hr2, reduceCtorEq, ↓reduceIte, zero_add, Nat.reduceAdd, add_zero,
    monomDerivCoeff_pos, and_self, Nat.factorial_two, Nat.factorial_one, mul_one, Nat.cast_ofNat,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, elemDiff_leaf_pos, hinner]
  ring

/-- Counterexample witnessing that the printed Section 2 formula
`4 * star (v k₁) * v k₂ * v k₃ * star (v k₄) * v k₅` does not equal $\Upsilon[T_3](v)$
(it matches $\Upsilon[T_2](v)$ instead). -/
theorem elemDiff_nlsT3_paper_typo_counterexample :
    let v : SymFreq (Fin 5) → ℂ := fun ℓ ↦ if ℓ = symVar 0 then Complex.I else 1
    elemDiff 2 1 (nlsT3 (symVar 0) (symVar 1) (symVar 2) (symVar 3) (symVar 4)) v ≠
      4 * star (v (symVar 0)) * v (symVar 1) * v (symVar 2) *
        star (v (symVar 3)) * v (symVar 4) := by
  intro v
  rw [elemDiff_nlsT3]
  have hne : ∀ i : Fin 5, i ≠ 0 → symVar i ≠ symVar (0 : Fin 5) := fun i hi heq ↦ by
    have := congrArg (· i) heq
    rw [symVar_apply_self, symVar_apply_of_ne hi.symm] at this
    exact one_ne_zero this
  have h0 : v (symVar 0) = Complex.I := by simp [v]
  have hv : ∀ i : Fin 5, i ≠ 0 → v (symVar i) = 1 := fun i hi ↦ by
    simp [v, hne i hi]
  rw [h0, hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide)]
  simp only [Complex.star_def, Complex.conj_I, map_one, mul_one]
  intro heq
  have him := congrArg Complex.im heq
  norm_num at him

private lemma treeOsc_nls_leaf {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (p : EdgeParity) (k : SymFreq ι) (t : ℝ) :
    treeOsc (fun o ℓ ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion d)) o ℓ)) μ
        (leaf p k) t =
      Complex.exp (Complex.I * (t : ℂ) *
        ((-(p.sign : ℝ) * freqVecPow 2 (evalSymFreq κ k) : ℝ) : ℂ)) := by
  rw [leaf_def, ← plantT1_def, treeOsc_plantT1, forestOsc_zero, mul_one]
  cases p <;> simp [edgePoly_def, nlsDispersion_evalSym, evalFreqPoly_symFreqPow, freqVecPow_def]

/-- Section 2 cubic NLS oscillatory integral $(\Pi T_0)(t) = e^{-i t k^2}$. -/
theorem treeOsc_nlsT0 {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (μ : EdgeParity → SymFreq ι → ℂ)
    (k : SymFreq ι) (t : ℝ) :
    treeOsc (fun o ℓ ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion d)) o ℓ)) μ
        (nlsT0 k) t =
      Complex.exp (-Complex.I * (t : ℂ) * (freqVecPow 2 (evalSymFreq κ k) : ℂ)) := by
  rw [nlsT0_def, treeOsc_nls_leaf]
  congr 1; simp

/-- Section 2 cubic NLS oscillatory integral for the order-1 corolla `nlsCorolla`. -/
theorem treeOsc_nlsCorolla {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (hμ : ∀ ℓ, μ .pos ℓ = 1) (k₁ k₂ k₃ : SymFreq ι) (t : ℝ) :
    let ω : EdgeLabel → SymFreq ι → ℝ :=
      fun o ℓ ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion d)) o ℓ)
    treeOsc ω μ (nlsCorolla k₁ k₂ k₃) t =
      -Complex.I * ∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (s : ℂ) *
            (freqVecPow 2 (evalSymFreq κ (-k₁ + k₂ + k₃)) : ℂ)) *
          Complex.exp (Complex.I * (s : ℂ) *
            ((freqVecPow 2 (evalSymFreq κ k₁) - freqVecPow 2 (evalSymFreq κ k₂) -
              freqVecPow 2 (evalSymFreq κ k₃) : ℝ) : ℂ)) := by
  intro ω
  rw [nlsCorolla_def, treeOsc_plantT2, hμ, mul_one]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h1 : ω (.t2, .pos) (-k₁ + k₂ + k₃) = freqVecPow 2 (evalSymFreq κ (-k₁ + k₂ + k₃)) := by
    simp [ω, edgePoly_def, nlsDispersion_evalSym, evalFreqPoly_symFreqPow]
  have hsplit : ({leaf .conj k₁, leaf .pos k₂, leaf .pos k₃} : Forest ι) =
      {leaf .conj k₁} + ({leaf .pos k₂} + {leaf .pos k₃}) := rfl
  rw [h1, hsplit, forestOsc_add, forestOsc_add, forestOsc_singleton, forestOsc_singleton,
    forestOsc_singleton, treeOsc_nls_leaf, treeOsc_nls_leaf, treeOsc_nls_leaf]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 2; simp; ring

/-- Section 2 cubic NLS oscillatory integral for $T_1$:
$(\Pi T_1)(t) = -i e^{-i t k^2} \int_0^t e^{i s (-k_1+k_2+k_3)^2}
e^{i s (k_1^2 - k_2^2 - k_3^2)}\,ds$. -/
theorem treeOsc_nlsT1 {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (hμ : ∀ ℓ, μ .pos ℓ = 1) (k₁ k₂ k₃ : SymFreq ι) (t : ℝ) :
    let ω : EdgeLabel → SymFreq ι → ℝ :=
      fun o ℓ ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion d)) o ℓ)
    treeOsc ω μ (nlsT1 k₁ k₂ k₃) t =
      -Complex.I *
        Complex.exp (-Complex.I * (t : ℂ) *
          (freqVecPow 2 (evalSymFreq κ (-k₁ + k₂ + k₃)) : ℂ)) *
        ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (s : ℂ) *
              (freqVecPow 2 (evalSymFreq κ (-k₁ + k₂ + k₃)) : ℂ)) *
            Complex.exp (Complex.I * (s : ℂ) *
              ((freqVecPow 2 (evalSymFreq κ k₁) - freqVecPow 2 (evalSymFreq κ k₂) -
                freqVecPow 2 (evalSymFreq κ k₃) : ℝ) : ℂ)) := by
  intro ω
  rw [nlsT1_def, treeOsc_plantT1, forestOsc_singleton, treeOsc_nlsCorolla κ μ hμ k₁ k₂ k₃ t]
  have h0 : ω (.t1, .pos) (-k₁ + k₂ + k₃) = -freqVecPow 2 (evalSymFreq κ (-k₁ + k₂ + k₃)) := by
    simp [ω, edgePoly_def, nlsDispersion_evalSym, evalFreqPoly_symFreqPow]
  rw [h0]
  have hexp :
      Complex.exp (Complex.I * (t : ℂ) *
          ((-freqVecPow 2 (evalSymFreq κ (-k₁ + k₂ + k₃)) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) *
          (freqVecPow 2 (evalSymFreq κ (-k₁ + k₂ + k₃)) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp]; ring

/-! ### 3. Planar Duhamel shapes and exact orbit-stabilizer multinomial identity -/

/-- Planar Duhamel tree shapes for the monomial nonlinearity $v^{n_+} \bar{v}^{n_-}$.
The root parity `a : EdgeParity` determines all internal edge parities recursively:
`posCh` inherit parity `a` and `negCh` receive the flipped parity `a.flip`. -/
inductive PlanarShape (nPos nNeg : ℕ) : Type where
  | single : PlanarShape nPos nNeg
  | node (posCh : Fin nPos → PlanarShape nPos nNeg)
      (negCh : Fin nNeg → PlanarShape nPos nNeg) :
      PlanarShape nPos nNeg

/-- Order $|\pi|_{\mathrm{ord}}$ of a planar Duhamel shape (number of internal nodes). -/
def PlanarShape.ord {nPos nNeg : ℕ} : PlanarShape nPos nNeg → ℕ
  | .single => 0
  | .node posCh negCh => 1 + (∑ i, (posCh i).ord) + (∑ j, (negCh j).ord)

@[simp]
theorem PlanarShape.ord_single {nPos nNeg : ℕ} :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).ord = 0 := by rfl

@[simp]
theorem PlanarShape.ord_node {nPos nNeg : ℕ} (posCh : Fin nPos → PlanarShape nPos nNeg)
    (negCh : Fin nNeg → PlanarShape nPos nNeg) :
    (PlanarShape.node posCh negCh).ord = 1 + (∑ i, (posCh i).ord) + (∑ j, (negCh j).ord) := by
  rfl

/-- Canonical finite leaf-index type of a planar Duhamel shape. -/
@[expose]
def PlanarShape.Leaf {nPos nNeg : ℕ} : PlanarShape nPos nNeg → Type
  | .single => PUnit
  | .node posCh negCh => (Σ i : Fin nPos, (posCh i).Leaf) ⊕ (Σ j : Fin nNeg, (negCh j).Leaf)

/-- `Fintype` instance on `PlanarShape.Leaf π`. -/
scoped instance instFintypePlanarLeaf {nPos nNeg : ℕ} :
    ∀ π : PlanarShape nPos nNeg, Fintype π.Leaf
  | .single => inferInstanceAs (Fintype PUnit)
  | .node posCh negCh =>
    have := fun i ↦ instFintypePlanarLeaf (posCh i)
    have := fun j ↦ instFintypePlanarLeaf (negCh j)
    inferInstanceAs (Fintype ((Σ i : Fin nPos, (posCh i).Leaf) ⊕
      (Σ j : Fin nNeg, (negCh j).Leaf)))

/-- Root Fourier frequency $k \in \mathbb{Z}^d$ determined from leaf frequencies
`κ : π.Leaf → Fin d → ℤ` by frequency conservation `\eqref{frequencies_identity}`. -/
def PlanarShape.rootFreq {nPos nNeg d : ℕ} :
    ∀ (π : PlanarShape nPos nNeg), (π.Leaf → Fin d → ℤ) → (Fin d → ℤ)
  | .single, κ => κ PUnit.unit
  | .node posCh negCh, κ =>
      (∑ i, (posCh i).rootFreq fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) -
        (∑ j, (negCh j).rootFreq fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩))

/-- Product of initial Fourier modes over all leaves of `π` with root parity `a`. -/
def PlanarShape.leafProd {nPos nNeg d : ℕ} :
    EdgeParity → ∀ (π : PlanarShape nPos nNeg),
      (π.Leaf → Fin d → ℤ) → ((Fin d → ℤ) → ℂ) → ℂ
  | a, .single, κ, v =>
      match a with
      | .pos => v (κ PUnit.unit)
      | .conj => star (v (κ PUnit.unit))
  | a, .node posCh negCh, κ, v =>
      (∏ i, (posCh i).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) v) *
        (∏ j, (negCh j).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) v)

/-- Unordered edge-only tree $\mathcal{P}^0(T) \in \mathrm{DecTree}\,\iota$ obtained by forgetting
the planar child order and setting all node frequencies to `0`. -/
noncomputable def PlanarShape.toErasedTree {ι : Type*} {nPos nNeg : ℕ} :
    EdgeParity → PlanarShape nPos nNeg → DecTree ι
  | a, .single => leaf a 0
  | a, .node posCh negCh =>
      plantT1 a 0
        {plantT2 a 0
          ((Finset.univ.val.map fun i ↦ (posCh i).toErasedTree a) +
            (Finset.univ.val.map fun j ↦ (negCh j).toErasedTree a.flip))}

/-- Concrete frequency-decorated tree $T \in \mathcal{T}_a$ in `DecTree (Fin d)`
obtained from a planar shape `π` and leaf frequencies `κ : π.Leaf → Fin d → ℤ`. -/
noncomputable def PlanarShape.decorate {nPos nNeg d : ℕ} :
    EdgeParity → ∀ (π : PlanarShape nPos nNeg), (π.Leaf → Fin d → ℤ) → DecTree (Fin d)
  | a, .single, κ => leaf a (freqToSym (κ PUnit.unit))
  | a, .node posCh negCh, κ =>
      let k := freqToSym ((PlanarShape.node posCh negCh).rootFreq κ)
      plantT1 a k
        {plantT2 a k
          ((Finset.univ.val.map fun i ↦ (posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) +
            (Finset.univ.val.map fun j ↦ (negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)))}

@[simp]
theorem PlanarShape.toErasedTree_rootLabel {ι : Type*} {nPos nNeg : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) :
    (π.toErasedTree (ι := ι) a).rootLabel = (.t1, a) := by
  cases π <;> simp [PlanarShape.toErasedTree, leaf_def, plantT1_def]

@[simp]
theorem PlanarShape.decorate_rootLabel {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    (π.decorate a κ).rootLabel = (.t1, a) := by
  cases π <;> simp [PlanarShape.decorate, leaf_def, plantT1_def]

@[simp]
theorem PlanarShape.decorate_rootFreq {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    (π.decorate a κ).rootFreq = freqToSym (π.rootFreq κ) := by
  cases π <;> simp [PlanarShape.decorate, PlanarShape.rootFreq, leaf_def, plantT1_def]

@[simp]
theorem PlanarShape.eraseFreq_decorate {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    eraseFreq (π.decorate a κ) = π.toErasedTree a := by
  induction π generalizing a with
  | single => simp [PlanarShape.decorate, PlanarShape.toErasedTree, leaf_def]
  | node posCh negCh ihpos ihneg =>
    simp only [PlanarShape.decorate, PlanarShape.toErasedTree, plantT1_def, plantT2_def,
      eraseFreq_plant, Multiset.map_singleton, Multiset.map_add, Multiset.map_map,
      Function.comp_def]
    congr 2; congr 1; congr 1
    · exact Multiset.map_congr rfl fun i _ ↦ ihpos i a _
    · exact Multiset.map_congr rfl fun j _ ↦ ihneg j a.flip _

@[simp]
theorem PlanarShape.eraseFreq_toErasedTree {ι : Type*} {nPos nNeg : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) :
    eraseFreq (π.toErasedTree (ι := ι) a) = π.toErasedTree a := by
  induction π generalizing a with
  | single => simp [PlanarShape.toErasedTree, leaf_def]
  | node posCh negCh ihpos ihneg =>
    simp only [PlanarShape.toErasedTree, plantT1_def, plantT2_def, eraseFreq_plant,
      Multiset.map_singleton, Multiset.map_add, Multiset.map_map, Function.comp_def]
    congr 2; congr 1; congr 1
    · exact Multiset.map_congr rfl fun i _ ↦ ihpos i a
    · exact Multiset.map_congr rfl fun j _ ↦ ihneg j a.flip

@[simp]
theorem PlanarShape.treeOrd_toErasedTree {ι : Type*} {nPos nNeg : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) :
    treeOrd (π.toErasedTree (ι := ι) a) = π.ord := by
  induction π generalizing a with
  | single => simp [PlanarShape.toErasedTree]
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.toErasedTree, plantT1_def, treeOrd_plant, forestOrd_singleton, plantT2_def,
      treeOrd_plant, forestOrd_add, forestOrd_def, forestOrd_def, Multiset.map_map,
      Multiset.map_map, PlanarShape.ord_node]
    simp only [reduceCtorEq, ↓reduceIte, zero_add]
    have h1 : (Finset.univ.val.map
        (treeOrd ∘ fun i ↦ (posCh i).toErasedTree (ι := ι) a)).sum = ∑ i, (posCh i).ord := by
      change ∑ i : Fin nPos, treeOrd ((posCh i).toErasedTree (ι := ι) a) = _
      exact Finset.sum_congr rfl fun i _ ↦ ihpos i a
    have h2 : (Finset.univ.val.map
        (treeOrd ∘ fun j ↦ (negCh j).toErasedTree (ι := ι) a.flip)).sum = ∑ j, (negCh j).ord := by
      change ∑ j : Fin nNeg, treeOrd ((negCh j).toErasedTree (ι := ι) a.flip) = _
      exact Finset.sum_congr rfl fun j _ ↦ ihneg j a.flip
    rw [h1, h2, add_assoc]

@[simp]
theorem PlanarShape.treeOrd_decorate {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    treeOrd (π.decorate a κ) = π.ord := by
  induction π generalizing a with
  | single => simp [PlanarShape.decorate]
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.decorate, plantT1_def, treeOrd_plant, forestOrd_singleton, plantT2_def,
      treeOrd_plant, forestOrd_add, forestOrd_def, forestOrd_def, Multiset.map_map,
      Multiset.map_map, PlanarShape.ord_node]
    simp only [reduceCtorEq, ↓reduceIte, zero_add]
    have h1 : (Finset.univ.val.map (treeOrd ∘ fun i ↦
        (posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩))).sum = ∑ i, (posCh i).ord := by
      change ∑ i : Fin nPos, _ = _
      exact Finset.sum_congr rfl fun i _ ↦ ihpos i a _
    have h2 : (Finset.univ.val.map (treeOrd ∘ fun j ↦
        (negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩))).sum = ∑ j, (negCh j).ord := by
      change ∑ j : Fin nNeg, _ = _
      exact Finset.sum_congr rfl fun j _ ↦ ihneg j a.flip _
    rw [h1, h2, add_assoc]

/-- Every decorated planar tree belongs to $\mathcal{T}_a$. -/
theorem PlanarShape.decorate_inDuhamelTrees {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    InDuhamelTrees nPos nNeg a (π.decorate a κ) := by
  induction π generalizing a with
  | single => exact InDuhamelTrees.leaf a _
  | node posCh negCh ihpos ihneg =>
    refine InDuhamelTrees.node a _ _ _ (fun i ↦ ihpos i a _) (fun j ↦ ihneg j a.flip _) ?_
    simp only [PlanarShape.rootFreq, map_sub, map_sum, PlanarShape.decorate_rootFreq]

/-- Elementary differential $\Upsilon(\pi.\mathrm{decorate}(a, \kappa))(v \circ \mathrm{symToFreq})$
factors as $(n_+!\,n_-!)^{|\pi|_{\mathrm{ord}}}$ times the leaf mode product. -/
theorem PlanarShape.elemDiff_decorate {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) (v : (Fin d → ℤ) → ℂ) :
    elemDiff nPos nNeg (π.decorate a κ) (fun ℓ ↦ v (symToFreq ℓ)) =
      (((nPos.factorial * nNeg.factorial) ^ π.ord : ℕ) : ℂ) * π.leafProd a κ v := by
  classical
  induction π generalizing a with
  | single => cases a <;> simp [PlanarShape.decorate, PlanarShape.leafProd]
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.decorate, elemDiff_plantT1_singleton, elemDiff_plantT2]
    set Fpos : Forest (Fin d) :=
      Finset.univ.val.map fun i ↦ (posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)
    set Fneg : Forest (Fin d) :=
      Finset.univ.val.map fun j ↦ (negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)
    have hcount_eq : ∀ b : EdgeParity,
        ((Fpos + Fneg).filter fun c ↦ c.rootLabel.2 = b).card =
          (if a = b then nPos else 0) + (if a.flip = b then nNeg else 0) := fun b ↦ by
      rw [Multiset.filter_add, Multiset.card_add]
      have h1 : (Fpos.filter fun c ↦ c.rootLabel.2 = b).card = if a = b then nPos else 0 := by
        split_ifs with hab
        · rw [Multiset.filter_eq_self.mpr fun c hc ↦ by
            rcases Multiset.mem_map.mp hc with ⟨i, _, rfl⟩; simp [hab]]
          simp [Fpos]
        · rw [Multiset.filter_eq_nil.mpr fun c hc ↦ by
            rcases Multiset.mem_map.mp hc with ⟨i, _, rfl⟩; simp [hab]]
          simp
      have h2 : (Fneg.filter fun c ↦ c.rootLabel.2 = b).card =
          if a.flip = b then nNeg else 0 := by
        split_ifs with hab
        · rw [Multiset.filter_eq_self.mpr fun c hc ↦ by
            rcases Multiset.mem_map.mp hc with ⟨j, _, rfl⟩; simp [hab]]
          simp [Fneg]
        · rw [Multiset.filter_eq_nil.mpr fun c hc ↦ by
            rcases Multiset.mem_map.mp hc with ⟨j, _, rfl⟩; simp [hab]]
          simp
      rw [h1, h2]
    have hcoeff : monomDerivCoeff nPos nNeg a
        ((Fpos + Fneg).filter fun c ↦ c.rootLabel.2 = .pos).card
        ((Fpos + Fneg).filter fun c ↦ c.rootLabel.2 = .conj).card =
        nPos.factorial * nNeg.factorial := by
      rw [hcount_eq .pos, hcount_eq .conj]
      cases a <;> simp
    rw [hcoeff, Multiset.map_add, Multiset.prod_add]
    have hp1 : (Fpos.map fun c ↦ elemDiff nPos nNeg c fun ℓ ↦ v (symToFreq ℓ)).prod =
        ∏ i : Fin nPos, (((nPos.factorial * nNeg.factorial) ^ (posCh i).ord : ℕ) : ℂ) *
          (posCh i).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) v := by
      rw [Multiset.map_map]
      change ∏ i : Fin nPos, _ = _
      exact Finset.prod_congr rfl fun i _ ↦ ihpos i a _
    have hp2 : (Fneg.map fun c ↦ elemDiff nPos nNeg c fun ℓ ↦ v (symToFreq ℓ)).prod =
        ∏ j : Fin nNeg, (((nPos.factorial * nNeg.factorial) ^ (negCh j).ord : ℕ) : ℂ) *
          (negCh j).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) v := by
      rw [Multiset.map_map]
      change ∏ j : Fin nNeg, _ = _
      exact Finset.prod_congr rfl fun j _ ↦ ihneg j a.flip _
    rw [hp1, hp2, Finset.prod_mul_distrib, Finset.prod_mul_distrib, PlanarShape.ord_node,
      PlanarShape.leafProd]
    push_cast
    rw [pow_add, pow_add, pow_one, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    ring


@[simp]
theorem PlanarShape.rootFreq_single {nPos nNeg d : ℕ} (κ : PlanarShape.single.Leaf → Fin d → ℤ) :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).rootFreq κ = κ PUnit.unit := by rfl

@[simp]
theorem PlanarShape.rootFreq_node {nPos nNeg d : ℕ}
    (posCh : Fin nPos → PlanarShape nPos nNeg) (negCh : Fin nNeg → PlanarShape nPos nNeg)
    (κ : (PlanarShape.node posCh negCh).Leaf → Fin d → ℤ) :
    (PlanarShape.node posCh negCh).rootFreq κ =
      (∑ i, (posCh i).rootFreq fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) -
        (∑ j, (negCh j).rootFreq fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) := by rfl

@[simp]
theorem PlanarShape.leafProd_single_pos {nPos nNeg d : ℕ}
    (κ : PlanarShape.single.Leaf → Fin d → ℤ) (v : (Fin d → ℤ) → ℂ) :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).leafProd .pos κ v =
      v (κ PUnit.unit) := by rfl

@[simp]
theorem PlanarShape.leafProd_single_conj {nPos nNeg d : ℕ}
    (κ : PlanarShape.single.Leaf → Fin d → ℤ) (v : (Fin d → ℤ) → ℂ) :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).leafProd .conj κ v =
      star (v (κ PUnit.unit)) := by rfl

@[simp]
theorem PlanarShape.leafProd_node {nPos nNeg d : ℕ} (a : EdgeParity)
    (posCh : Fin nPos → PlanarShape nPos nNeg) (negCh : Fin nNeg → PlanarShape nPos nNeg)
    (κ : (PlanarShape.node posCh negCh).Leaf → Fin d → ℤ) (v : (Fin d → ℤ) → ℂ) :
    (PlanarShape.node posCh negCh).leafProd a κ v =
      (∏ i, (posCh i).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) v) *
        (∏ j, (negCh j).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) v) := by rfl

@[simp]
theorem PlanarShape.toErasedTree_single {ι : Type*} {nPos nNeg : ℕ} (a : EdgeParity) :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).toErasedTree (ι := ι) a = leaf a 0 := by
  rfl

@[simp]
theorem PlanarShape.toErasedTree_node {ι : Type*} {nPos nNeg : ℕ} (a : EdgeParity)
    (posCh : Fin nPos → PlanarShape nPos nNeg) (negCh : Fin nNeg → PlanarShape nPos nNeg) :
    (PlanarShape.node posCh negCh).toErasedTree (ι := ι) a =
      plantT1 a 0
        {plantT2 a 0
          ((Finset.univ.val.map fun i ↦ (posCh i).toErasedTree a) +
            (Finset.univ.val.map fun j ↦ (negCh j).toErasedTree a.flip))} := by rfl

@[simp]
theorem PlanarShape.decorate_single {nPos nNeg d : ℕ} (a : EdgeParity)
    (κ : PlanarShape.single.Leaf → Fin d → ℤ) :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).decorate a κ =
      leaf a (freqToSym (κ PUnit.unit)) := by rfl

@[simp]
theorem PlanarShape.decorate_node {nPos nNeg d : ℕ} (a : EdgeParity)
    (posCh : Fin nPos → PlanarShape nPos nNeg) (negCh : Fin nNeg → PlanarShape nPos nNeg)
    (κ : (PlanarShape.node posCh negCh).Leaf → Fin d → ℤ) :
    (PlanarShape.node posCh negCh).decorate a κ =
      let k := freqToSym ((PlanarShape.node posCh negCh).rootFreq κ)
      plantT1 a k
        {plantT2 a k
          ((Finset.univ.val.map fun i ↦ (posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) +
            (Finset.univ.val.map fun j ↦
              (negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)))} := by rfl

end Papers.arxiv_2511_07838
