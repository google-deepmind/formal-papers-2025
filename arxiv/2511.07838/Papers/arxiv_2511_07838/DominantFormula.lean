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

public import Papers.arxiv_2511_07838.AdaptiveSplitting
public import Papers.arxiv_2511_07838.Arborification
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tree-Recursive Dominant Phase, Assumption `Assumption_1`, and Dispersion Dominant Formula

This module formalizes the tree-recursive dominant phase $\mathscr{F}_{\mathrm{dom}}(T)$
(`\eqref{def_dom_T}`), Assumption `Assumption_1` (`\eqref{condition_dominant_parts}`) asserting
arborification invariance of dominant parts, the structural tree invariants and pure-power
dispersion expansion lemmas, and the sharp tree-recursive dominant phase formula
(`treeDom_eq_dominant_formula` and `dominant_formula_eq_root_sub_leaves`) for general dispersive
equations `\eqref{dis}` of order $\sigma \ge 2$ in dimension $d \ge 1$.

## Main declarations

- `size_lt_of_mem_upperForest`, `treeDom`, `treeDom_eq_projDom`, `treeDom_eq_zero_of_t1`,
  `rootCorolla_of_isLetter`, `upperForest_of_isLetter`, `treeDom_of_isLetter`:
  tree-recursive dominant phase $\mathscr{F}_{\mathrm{dom}}(T)$ (`\eqref{def_dom_T}`).
- `SatisfiesAssumption1`, `satisfiesAssumption1_iff`, `satisfiesAssumption1_of_isLetter`:
  Assumption `Assumption_1` (`\eqref{condition_dominant_parts}`).
- `IsParityMatched`, `HasT1Leaves`, `treeLeaves`, `leavesWithParity`, `HasDistinctLeafVars`,
  `HasDisjointUnitLeaves`, `HasAlignedOppSubtrees`, `oppLeaves`, `oppSum`, `domCoeff`,
  `leafVarSet`, `oppVarSet`, `IsHomogTotal`: structural tree predicates, leaf frequency variable
  sets, homogeneity helpers, and opposite-parity frequency sums.
- `treeDom_eq_dominant_formula`, `rootFreq_sub_sum_leaves_eq_neg_two_oppSum`,
  `dominant_formula_eq_root_sub_leaves`: sharp tree-recursive dominant phase formula for all
  dispersion orders $\sigma \ge 2$ and dimensions $d \ge 1$.

## Source correspondence

- Tree-recursive dominant phase `\eqref{def_dom_T}` and Assumption `Assumption_1`
  (`\eqref{condition_dominant_parts}`, `arXiv:2511.07838`, Section 5):
  `treeDom`, `treeDom_eq_projDom`, `SatisfiesAssumption1`.
- Proposition `proof_dis` (tree-recursive dominant phase formula, `arXiv:2511.07838`, Section 5):
  `treeDom_eq_dominant_formula`, `rootFreq_sub_sum_leaves_eq_neg_two_oppSum`,
  `dominant_formula_eq_root_sub_leaves`.
  See `Papers/arxiv_2511_07838/README.md` (`## Formalization Notes`) for the sign factor
  $(-1)^{a_r (1 + \sigma)}$ and `oppLeaves T ≠ 0 ∨ L.lowerPart = 0` sharpness conditions on
  Proposition `proof_dis`.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Tree-recursive dominant phase $\mathscr{F}_{\mathrm{dom}}(T)$ and Assumption 1 -/

/-- Every tree in `upperForest T` has strictly smaller size than `T`. -/
theorem size_lt_of_mem_upperForest {ι : Type*} {T c : DecTree ι} (hc : c ∈ upperForest T) :
    c.size < T.size := by
  rw [upperForest_def, Multiset.mem_bind] at hc
  rcases hc with ⟨u, hu, hcu⟩
  exact (DecTree.size_lt_of_mem_children hcu).trans (DecTree.size_lt_of_mem_children hu)

/-- Tree-recursive dominant phase $\mathscr{F}_{\mathrm{dom}}(T)$ (`\eqref{def_dom_T}`):
on a $\mathfrak{t}_2$-rooted tree $T = \prod_j T_j \star T_r$, returns
$\mathcal{P}_{\mathrm{dom}}(\mathscr{F}(T_r) + \sum_j \mathscr{F}_{\mathrm{dom}}(T_j))$;
on $\mathfrak{t}_1$-rooted trees, returns `0`. -/
noncomputable def treeDom {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (T : DecTree ι) : FreqPoly ι d :=
  if T.rootLabel.1 = .t2 then
    projDom (treePhase P (rootCorolla T) +
      ((upperForest T).attach.map fun c ↦ treeDom P c.1).sum)
  else 0
termination_by T.size
decreasing_by exact size_lt_of_mem_upperForest c.2

/-- Recursive characterization `\eqref{def_dom_T}` of `treeDom` on $\mathfrak{t}_2$-rooted trees. -/
theorem treeDom_eq_projDom {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) {T : DecTree ι} (ht2 : T.rootLabel.1 = .t2) :
    treeDom P T =
      projDom (treePhase P (rootCorolla T) + ((upperForest T).map (treeDom P)).sum) := by
  conv_lhs => unfold treeDom
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht2 h)]
  congr 2
  have hmap : ((upperForest T).attach.map fun c ↦ treeDom P c.1) =
      ((upperForest T).attach.map Subtype.val).map (treeDom P) := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Multiset.attach_map_val]

/-- On any $\mathfrak{t}_1$-rooted tree, `treeDom` vanishes. -/
theorem treeDom_eq_zero_of_t1 {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) {T : DecTree ι} (ht1 : T.rootLabel.1 = .t1) :
    treeDom P T = 0 := by
  conv_lhs => unfold treeDom
  exact ite_eq_right_iff.mpr fun h ↦ by rw [ht1] at h; cases h

/-- On a corolla letter $T \in A$, `rootCorolla T = T`. -/
theorem rootCorolla_of_isLetter {ι : Type*} {T : DecTree ι} (hT : IsLetter T) :
    rootCorolla T = T := by
  rw [rootCorolla_def]
  have hmap : (T.children.map fun c ↦ leaf c.rootLabel.2 c.rootFreq) = T.children := by
    conv_rhs => rw [← Multiset.map_id' T.children]
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    obtain ⟨hc1, hc0⟩ := ((isLetter_iff T).mp hT).2 c hc
    rw [leaf_def]
    have hlab : c.rootLabel = (.t1, c.rootLabel.2) := Prod.ext hc1 rfl
    conv_rhs => rw [← DecTree.plant_eta c, hlab, hc0]
  rw [hmap, DecTree.plant_eta]

/-- On a corolla letter $T \in A$, `upperForest T = 0`. -/
theorem upperForest_of_isLetter {ι : Type*} {T : DecTree ι} (hT : IsLetter T) :
    upperForest T = 0 := by
  rw [upperForest_def, Multiset.eq_zero_iff_forall_notMem]
  intro u hu
  rcases Multiset.mem_bind.mp hu with ⟨c, hc, huc⟩
  rw [(((isLetter_iff T).mp hT).2 c hc).2] at huc
  simp at huc

/-- On a corolla letter $T \in A$, `treeDom P T = projDom (treePhase P T)`. -/
theorem treeDom_of_isLetter {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) {T : DecTree ι} (hT : IsLetter T) :
    treeDom P T = projDom (treePhase P T) := by
  rw [treeDom_eq_projDom P ((isLetter_iff T).mp hT).1, rootCorolla_of_isLetter hT,
    upperForest_of_isLetter hT, Multiset.map_zero, Multiset.sum_zero, add_zero]

/-- Assumption `Assumption_1` (`\eqref{condition_dominant_parts}`): every word $w$ appearing in
the arborification $\mathfrak{a}(T)$ of a decorated tree $T$ has the same dominant phase as the
tree-recursive dominant phase $\mathscr{F}_{\mathrm{dom}}(T)$. -/
def SatisfiesAssumption1 {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (T : DecTree ι) : Prop :=
  ∀ w ∈ (arbo (treeBasis T)).support, wordDom (treePhase P) w = treeDom P T

/-- Unfolding characterization of `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_iff {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (T : DecTree ι) :
    SatisfiesAssumption1 P T ↔
      ∀ w ∈ (arbo (treeBasis T)).support, wordDom (treePhase P) w = treeDom P T := by rfl

/-- Every corolla letter $T \in A$ automatically satisfies `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_of_isLetter {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) {T : DecTree ι} (hT : IsLetter T) :
    SatisfiesAssumption1 P T := by
  intro w hw
  rw [arbo_of_isLetter hT, wordBasis_def] at hw
  have hweq : w = [T] := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst hweq
  rw [wordDom_cons, wordDom_nil, add_zero, treeDom_of_isLetter P hT]

/-! ### 2. Structural tree predicates, leaf multisets, and dispersion pure-power expansion -/

/-- Every non-leaf $\mathfrak{t}_1$-edge matches the conjugation parity of its children
($\mathcal{I}_{(\mathfrak{t}_1, a)}(\lambda_k \mathcal{I}_{(\mathfrak{t}_2, a)}(\lambda_k \cdot))$).
-/
def IsParityMatched {ι : Type*} (T : DecTree ι) : Prop :=
  DecTree.fold
    (fun o _ cs ↦ (o.1 = .t1 → ∀ p ∈ cs, p.1.rootLabel.2 = o.2) ∧ ∀ p ∈ cs, p.2)
    T

/-- Planted-tree characterization of `IsParityMatched`. -/
theorem isParityMatched_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    IsParityMatched (DecTree.plant o k F) ↔
      (o.1 = .t1 → ∀ c ∈ F, c.rootLabel.2 = o.2) ∧ ∀ c ∈ F, IsParityMatched c := by
  rw [IsParityMatched, DecTree.fold_plant]
  simp only [Multiset.mem_map]
  constructor
  · rintro ⟨hm, hall⟩
    exact ⟨fun ht1 c hc ↦ hm ht1 (c, IsParityMatched c) ⟨c, hc, rfl⟩,
      fun c hc ↦ hall (c, IsParityMatched c) ⟨c, hc, rfl⟩⟩
  · rintro ⟨hm, hall⟩
    refine ⟨fun ht1 p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rcases hp with ⟨c, hc, rfl⟩; exact hm ht1 c hc
    · rcases hp with ⟨c, hc, rfl⟩; exact hall c hc

/-- Every leaf (childless node) of `T` has edge type $\mathfrak{t}_1$, equivalently every
$\mathfrak{t}_2$-node has nonempty children. -/
def HasT1Leaves {ι : Type*} (T : DecTree ι) : Prop :=
  DecTree.fold (fun o _ cs ↦ (cs = 0 → o.1 = .t1) ∧ ∀ p ∈ cs, p.2) T

/-- Planted-tree characterization of `HasT1Leaves`. -/
theorem hasT1Leaves_plant {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    HasT1Leaves (DecTree.plant o k F) ↔ (F = 0 → o.1 = .t1) ∧ ∀ c ∈ F, HasT1Leaves c := by
  rw [HasT1Leaves, DecTree.fold_plant]
  simp only [Multiset.map_eq_zero, Multiset.mem_map]
  constructor
  · rintro ⟨h0, hall⟩
    exact ⟨h0, fun c hc ↦ hall (c, HasT1Leaves c) ⟨c, hc, rfl⟩⟩
  · rintro ⟨h0, hall⟩
    exact ⟨h0, fun p hp ↦ by rcases hp with ⟨c, hc, rfl⟩; exact hall c hc⟩

/-- Multiset of `(parity, frequency)` pairs at the childless leaves of a decorated tree `T`. -/
noncomputable def treeLeaves {ι : Type*} (T : DecTree ι) : Multiset (EdgeParity × SymFreq ι) :=
  DecTree.fold
    (fun o k cs ↦ by classical exact if cs = 0 then {(o.2, k)} else (cs.map Prod.snd).join)
    T

/-- Leaves of a childless planted node form the singleton multiset `{(o.2, k)}`. -/
theorem treeLeaves_plant_zero {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) :
    treeLeaves (DecTree.plant o k 0) = {(o.2, k)} := by
  classical rw [treeLeaves, DecTree.fold_plant]; simp

/-- Leaves of a planted node with nonempty child forest `F` equal `F.bind treeLeaves`. -/
theorem treeLeaves_plant_of_ne_zero {ι : Type*} (o : EdgeLabel) (k : SymFreq ι)
    {F : Forest ι} (hF : F ≠ 0) :
    treeLeaves (DecTree.plant o k F) = F.bind treeLeaves := by
  classical
  have hne : (F.map fun c ↦ (c, treeLeaves c)) ≠ 0 := by simpa using hF
  have haux :
      (if (F.map fun c ↦ (c, treeLeaves c)) = 0 then {(o.2, k)}
        else ((F.map fun c ↦ (c, treeLeaves c)).map Prod.snd).join) = F.bind treeLeaves := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Multiset.map_map]
    rfl
  rw [← haux, treeLeaves, DecTree.fold_plant]
  rfl

@[simp]
theorem treeLeaves_leaf {ι : Type*} (p : EdgeParity) (k : SymFreq ι) :
    treeLeaves (leaf p k) = {(p, k)} := by
  rw [leaf_def, treeLeaves_plant_zero]

/-- Multiset of `(parity, variable)` pairs extracted from the leaf frequency supports of `T`. -/
noncomputable def leavesWithParity {ι : Type*} (T : DecTree ι) : Multiset (EdgeParity × ι) :=
  (treeLeaves T).bind fun p ↦ p.2.support.val.map fun i ↦ (p.1, i)

/-- Unfolding formula for `leavesWithParity`. -/
theorem leavesWithParity_def {ι : Type*} (T : DecTree ι) :
    leavesWithParity T =
      (treeLeaves T).bind fun p ↦ p.2.support.val.map fun i ↦ (p.1, i) := by rfl

@[simp]
theorem leavesWithParity_leaf_symVar {ι : Type*} (p : EdgeParity) (i : ι) :
    leavesWithParity (leaf p (symVar i)) = {(p, i)} := by
  rw [leavesWithParity_def, treeLeaves_leaf, Multiset.singleton_bind, symVar_def,
    Finsupp.support_single _ one_ne_zero]
  rfl

/-- Leaf-parity pairs of a planted node with nonempty children `F` equal `F.bind leavesWithParity`.
-/
theorem leavesWithParity_plant_of_ne_zero {ι : Type*} (o : EdgeLabel) (k : SymFreq ι)
    {F : Forest ι} (hF : F ≠ 0) :
    leavesWithParity (DecTree.plant o k F) = F.bind leavesWithParity := by
  rw [leavesWithParity_def, treeLeaves_plant_of_ne_zero o k hF, Multiset.bind_assoc]
  rfl

/-- Every leaf of `T` carries a single-variable frequency `symVar i` and distinct leaves carry
pairwise distinct indices `i : ι`. -/
def HasDistinctLeafVars {ι : Type*} (T : DecTree ι) : Prop :=
  (∀ p ∈ treeLeaves T, ∃ i : ι, p.2 = symVar i) ∧ ((leavesWithParity T).map Prod.snd).Nodup

/-- Unfolding characterization of `HasDistinctLeafVars`. -/
theorem hasDistinctLeafVars_iff {ι : Type*} (T : DecTree ι) :
    HasDistinctLeafVars T ↔
      (∀ p ∈ treeLeaves T, ∃ i : ι, p.2 = symVar i) ∧
        ((leavesWithParity T).map Prod.snd).Nodup := by rfl

/-- Generalized disjoint unit-coefficient leaf invariant preserved by single-letter cuts in
arborification: every leaf frequency has `±1` coefficients on its support and distinct leaves
have pairwise disjoint supports. -/
def HasDisjointUnitLeaves {ι : Type*} (T : DecTree ι) : Prop :=
  (∀ p ∈ treeLeaves T, ∀ i ∈ p.2.support, p.2 i = 1 ∨ p.2 i = -1) ∧
    ((treeLeaves T).bind fun p ↦ p.2.support.val).Nodup

/-- Unfolding characterization of `HasDisjointUnitLeaves`. -/
theorem hasDisjointUnitLeaves_iff {ι : Type*} (T : DecTree ι) :
    HasDisjointUnitLeaves T ↔
      (∀ p ∈ treeLeaves T, ∀ i ∈ p.2.support, p.2 i = 1 ∨ p.2 i = -1) ∧
        ((treeLeaves T).bind fun p ↦ p.2.support.val).Nodup := by rfl

/-- Distinct single-variable leaves imply `HasDisjointUnitLeaves`. -/
theorem hasDisjointUnitLeaves_of_distinct {ι : Type*} {T : DecTree ι}
    (h : HasDistinctLeafVars T) : HasDisjointUnitLeaves T := by
  rcases h with ⟨hvar, hnodup⟩
  refine ⟨fun p hp i hi ↦ ?_, ?_⟩
  · rcases hvar p hp with ⟨j, hj⟩
    rw [hj, symVar_def, Finsupp.mem_support_iff] at hi
    have hij : i = j := by
      by_contra hne; exact hi (Finsupp.single_eq_of_ne hne)
    subst hij; left; rw [hj, symVar_apply_self]
  · have hmap : ((leavesWithParity T).map Prod.snd) =
        (treeLeaves T).bind fun p ↦ p.2.support.val := by
      rw [leavesWithParity_def, Multiset.map_bind]
      congr 1; ext p; simp [Multiset.map_map]
    rwa [← hmap]

/-- Alignment condition for odd-order dispersion: every leaf `(a, ℓ)` located at or inside a node
whose conjugation parity differs from `a_r` satisfies `a.sign * ℓ i = -a_r.sign` on its support.
On single-variable trees, this means every subtree rooted by an opposite-parity edge has all its
leaves of parity opposite to `a_r`. -/
def HasAlignedOppSubtrees {ι : Type*} (a_r : EdgeParity) (T : DecTree ι) : Prop :=
  DecTree.fold
    (fun o k cs ↦
      (o.2 ≠ a_r →
        ∀ p ∈ treeLeaves (DecTree.plant o k (cs.map Prod.fst)),
          ∀ i ∈ p.2.support, p.1.sign * p.2 i = -a_r.sign) ∧
      ∀ p ∈ cs, p.2)
    T

/-- Planted-tree characterization of `HasAlignedOppSubtrees`. -/
theorem hasAlignedOppSubtrees_plant {ι : Type*} (a_r : EdgeParity) (o : EdgeLabel)
    (k : SymFreq ι) (F : Forest ι) :
    HasAlignedOppSubtrees a_r (DecTree.plant o k F) ↔
      (o.2 ≠ a_r → ∀ p ∈ treeLeaves (DecTree.plant o k F),
        ∀ i ∈ p.2.support, p.1.sign * p.2 i = -a_r.sign) ∧
      ∀ c ∈ F, HasAlignedOppSubtrees a_r c := by
  rw [HasAlignedOppSubtrees, DecTree.fold_plant]
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_id', Multiset.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc ↦ h2 (c, HasAlignedOppSubtrees a_r c) ⟨c, hc, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp ↦ by rcases hp with ⟨c, hc, rfl⟩; exact h2 c hc⟩

/-- Multiset of leaves `(a_j, i_j)` whose conjugation parity differs from the root parity of `T`. -/
noncomputable def oppLeaves {ι : Type*} (T : DecTree ι) : Multiset (EdgeParity × ι) :=
  (leavesWithParity T).filter fun p ↦ p.1 ≠ T.rootLabel.2

/-- Unfolding formula for `oppLeaves`. -/
theorem oppLeaves_def {ι : Type*} (T : DecTree ι) :
    oppLeaves T = (leavesWithParity T).filter fun p ↦ p.1 ≠ T.rootLabel.2 := by rfl

/-- Sum $\sum_{a_j \ne a_r} k_{i_j}$ of leaf frequency variables with parity opposite to the root.
-/
noncomputable def oppSum {ι : Type*} (T : DecTree ι) : SymFreq ι :=
  ((oppLeaves T).map fun p ↦ symVar p.2).sum

/-- Unfolding formula for `oppSum`. -/
theorem oppSum_def {ι : Type*} (T : DecTree ι) :
    oppSum T = ((oppLeaves T).map fun p ↦ symVar p.2).sum := by rfl

/-- Integer dominant coefficient $c(a_r, \sigma) = 2 \cdot (-1)^{a_r + \sigma (1 - a_r)} \in
\{2, -2\}$ in the dispersion dominant-phase formula (`2 * (-1)^σ` for `pos` and `-2` for `conj`).
-/
def domCoeff (a : EdgeParity) (σ : ℕ) : ℤ :=
  2 * a.sign * (-a.sign) ^ σ

/-- Unfolding formula for `domCoeff`. -/
theorem domCoeff_def (a : EdgeParity) (σ : ℕ) :
    domCoeff a σ = 2 * a.sign * (-a.sign) ^ σ := by rfl

@[simp]
theorem domCoeff_pos (σ : ℕ) : domCoeff .pos σ = 2 * (-1 : ℤ) ^ σ := by
  simp [domCoeff_def]

@[simp]
theorem domCoeff_conj (σ : ℕ) : domCoeff .conj σ = -2 := by
  simp [domCoeff_def]

/-- The dominant coefficient `domCoeff a σ` is always nonzero. -/
theorem domCoeff_ne_zero (a : EdgeParity) (σ : ℕ) : domCoeff a σ ≠ 0 := by
  cases a
  · simp [domCoeff_pos]
  · simp [domCoeff_conj]

/-- Parity-difference power identity `(a_r.sign - a.sign) * a.sign ^ σ = domCoeff a_r σ` for
opposite parities `a ≠ a_r`, and `0` when `a = a_r`. -/
theorem parity_diff_mul_pow_eq (a_r a : EdgeParity) (σ : ℕ) :
    (a_r.sign - a.sign) * (a.sign) ^ σ = if a ≠ a_r then domCoeff a_r σ else 0 := by
  cases a_r <;> cases a <;> simp [domCoeff_def]

/-- Distinct edge parities have opposite signs. -/
theorem sign_mul_neg_self (a b : EdgeParity) (h : b ≠ a) : b.sign = -a.sign := by
  cases a <;> cases b <;> simp_all

/-- Homogeneous total-degree predicate for pure-power dispersion polynomials (`L.lowerPart = 0`). -/
def IsHomogTotal {ι : Type*} {d : ℕ} (σ : ℕ) (P : FreqPoly ι d) : Prop :=
  ∀ μ ∈ P.support, (μ.sum fun _ e ↦ e) = σ

/-- Unfolding characterization of `IsHomogTotal`. -/
theorem isHomogTotal_iff {ι : Type*} {d : ℕ} (σ : ℕ) (P : FreqPoly ι d) :
    IsHomogTotal σ P ↔ ∀ μ ∈ P.support, (μ.sum fun _ e ↦ e) = σ := by rfl

/-- The zero polynomial is homogeneous of every total degree `σ`. -/
theorem isHomogTotal_zero {ι : Type*} {d : ℕ} (σ : ℕ) :
    IsHomogTotal σ (0 : FreqPoly ι d) := fun _ h ↦ by simp at h

/-- Sums of homogeneous polynomials of total degree `σ` are homogeneous of total degree `σ`. -/
theorem isHomogTotal_add {ι : Type*} {d σ : ℕ} {P Q : FreqPoly ι d}
    (hP : IsHomogTotal σ P) (hQ : IsHomogTotal σ Q) : IsHomogTotal σ (P + Q) := by
  classical
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
  · exact hP μ h
  · exact hQ μ h

private lemma isHomogTotal_neg {ι : Type*} {d σ : ℕ} {P : FreqPoly ι d}
    (hP : IsHomogTotal σ P) : IsHomogTotal σ (-P) := fun μ hμ ↦ by
  rw [MvPolynomial.support_neg] at hμ; exact hP μ hμ

/-- Scalar multiples of homogeneous polynomials preserve total degree `σ`. -/
theorem isHomogTotal_C_mul {ι : Type*} {d σ : ℕ} (a : ℝ) {P : FreqPoly ι d}
    (hP : IsHomogTotal σ P) : IsHomogTotal σ (MvPolynomial.C a * P) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hμ
  exact hP μ (MvPolynomial.mem_support_iff.mpr fun h0 ↦ hμ (by simp [h0]))

private lemma isHomogTotal_mul {ι : Type*} {d σ₁ σ₂ : ℕ} {P Q : FreqPoly ι d}
    (hP : IsHomogTotal σ₁ P) (hQ : IsHomogTotal σ₂ Q) : IsHomogTotal (σ₁ + σ₂) (P * Q) := by
  classical
  intro μ hμ
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hμ) with ⟨μ₁, h₁, μ₂, h₂, rfl⟩
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hP μ₁ h₁, hQ μ₂ h₂]

private lemma isHomogTotal_pow {ι : Type*} {d : ℕ} {P : FreqPoly ι d}
    (hP : IsHomogTotal 1 P) (k : ℕ) : IsHomogTotal k (P ^ k) := by
  induction k with
  | zero =>
    intro μ hμ
    rw [pow_zero] at hμ
    have h1 : (1 : FreqPoly ι d) = MvPolynomial.monomial 0 1 := rfl
    rw [h1] at hμ
    obtain rfl : μ = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
    simp
  | succ k ih =>
    rw [pow_succ]
    exact isHomogTotal_mul ih hP

private lemma isHomogTotal_sum {ι α : Type*} {d σ : ℕ} (s : Finset α)
    (f : α → FreqPoly ι d) (hf : ∀ a ∈ s, IsHomogTotal σ (f a)) :
    IsHomogTotal σ (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isHomogTotal_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomogTotal_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isHomogTotal_multiset_sum {ι : Type*} {d σ : ℕ} (m : Multiset (FreqPoly ι d))
    (hm : ∀ P ∈ m, IsHomogTotal σ P) : IsHomogTotal σ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [isHomogTotal_zero]
  | cons P m ih =>
    rw [Multiset.sum_cons]
    exact isHomogTotal_add (hm P (Multiset.mem_cons_self P m))
      (ih fun Q hQ ↦ hm Q (Multiset.mem_cons_of_mem hQ))

private lemma isHomogTotal_symFreqCoord {ι : Type*} (d : ℕ) (ℓ : SymFreq ι) (r : Fin d) :
    IsHomogTotal 1 (symFreqCoord d ℓ r) := by
  rw [symFreqCoord_def, Finsupp.sum]
  refine isHomogTotal_sum _ _ fun i _ ↦ isHomogTotal_C_mul _ ?_
  intro μ hμ
  rw [MvPolynomial.X] at hμ
  obtain rfl : μ = Finsupp.single (i, r) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
  simp

/-- The pure dispersion power `symFreqPow d σ ℓ` is homogeneous of total degree `σ`. -/
theorem isHomogTotal_symFreqPow {ι : Type*} (d σ : ℕ) (ℓ : SymFreq ι) :
    IsHomogTotal σ (symFreqPow d σ ℓ) := by
  rw [symFreqPow_def]
  exact isHomogTotal_sum _ _ fun r _ ↦ isHomogTotal_pow (isHomogTotal_symFreqCoord d ℓ r) σ

private lemma isHomogTotal_edgePoly_of_lowerPart_zero {ι : Type*} {d σ : ℕ}
    {L : DispersionSymbol d σ} (h0 : L.lowerPart = 0) (o : EdgeLabel) (k : SymFreq ι) :
    IsHomogTotal σ (edgePoly (dispBasePoly L) o k) := by
  rw [edgePoly_def]
  refine isHomogTotal_C_mul _ ?_
  cases o.1 with
  | t1 =>
    rw [dispBasePoly_t1, DispersionSymbol.evalSym_eq, h0, map_zero, add_zero]
    exact isHomogTotal_neg (isHomogTotal_symFreqPow d σ _)
  | t2 =>
    rw [dispBasePoly_t2, DispersionSymbol.evalSym_eq, h0, map_zero, add_zero]
    exact isHomogTotal_symFreqPow d σ _

/-- When `L.lowerPart = 0`, `treePhase (dispBasePoly L) T` is homogeneous of total degree `σ`. -/
theorem isHomogTotal_treePhase_of_lowerPart_zero {ι : Type*} {d σ : ℕ}
    {L : DispersionSymbol d σ} (h0 : L.lowerPart = 0) (T : DecTree ι) :
    IsHomogTotal σ (treePhase (dispBasePoly L) T) := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [treePhase_plant, forestPhase_def]
    refine isHomogTotal_add (isHomogTotal_edgePoly_of_lowerPart_zero h0 o k) ?_
    refine isHomogTotal_multiset_sum _ fun Q hQ ↦ ?_
    rcases Multiset.mem_map.mp hQ with ⟨c, hc, rfl⟩
    exact ih c hc

/-- A homogeneous polynomial of total degree `σ` with `freqDeg P < σ` has vanishing dominant
projection `projDom P = 0`. -/
theorem projDom_eq_zero_of_isHomogTotal_of_freqDeg_lt {ι : Type*} {d σ : ℕ}
    {P : FreqPoly ι d} (hhom : IsHomogTotal σ P) (hlt : freqDeg P < σ) :
    projDom P = 0 :=
  projDom_eq_zero_of_all_monom_total_gt fun μ hμ ↦
    (le_freqDeg_of_mem_support hμ).trans_lt (hhom μ hμ ▸ hlt)

/-- Frequency conservation summed down to all leaves of a frequency-balanced tree with
$\mathfrak{t}_1$-leaves: `o.2.sign • k = ∑_{(a, ℓ) ∈ treeLeaves T} a.sign • ℓ`. -/
theorem signed_rootFreq_eq_sum_treeLeaves {ι : Type*} {T : DecTree ι}
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) :
    T.rootLabel.2.sign • T.rootFreq =
      ((treeLeaves T).map fun p ↦ p.1.sign • p.2).sum := by
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rw [hasT1Leaves_plant] at ht1
    rw [isFreqBalanced_plant] at hbal
    by_cases hF : F = 0
    · subst hF
      rw [DecTree.rootLabel_plant, DecTree.rootFreq_plant, treeLeaves_plant_zero,
        Multiset.map_singleton, Multiset.sum_singleton]
    · rw [DecTree.rootLabel_plant, DecTree.rootFreq_plant, hbal.1 hF,
        treeLeaves_plant_of_ne_zero o k hF, Multiset.map_bind, Multiset.sum_bind]
      congr 1
      exact Multiset.map_congr rfl fun c hc ↦ ih c hc (ht1.2 c hc) (hbal.2 c hc)

/-- Support-sum identity decomposing `ℓ : SymFreq ι` into individual symbolic variables. -/
private lemma symFreq_eq_sum_support {ι : Type*} (ℓ : SymFreq ι) :
    ℓ = ∑ i ∈ ℓ.support, ℓ i • symVar i := by
  ext j
  classical
  change ℓ j = (∑ i ∈ ℓ.support, ℓ i • symVar i) j
  rw [Finset.sum_apply']
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, symVar_def]
  by_cases hj : j ∈ ℓ.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    · intro hnot; exact absurd hj hnot
  · rw [Finsupp.notMem_support_iff.mp hj, Finset.sum_eq_zero]
    intro i hi
    have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [Finsupp.single_eq_of_ne hij]

/-- Pure-power expansion of `edgePoly (dispBasePoly L) o k` for any `o : EdgeLabel` and
`k : SymFreq ι` when `2 ≤ σ`. -/
theorem edgePoly_dispBasePoly_eq_purePow_add_lower {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ)
    (L : DispersionSymbol d σ) (o : EdgeLabel) (k : SymFreq ι) :
    ∃ R : FreqPoly ι d,
      freqDeg R < σ ∧
        edgePoly (dispBasePoly L) o k =
          (∑ i ∈ k.support,
            MvPolynomial.C (((if o.1 = .t2 then o.2.sign else -o.2.sign) *
              (o.2.sign * k i) ^ σ : ℤ) : ℝ) * symFreqPow d σ (symVar i)) + R := by
  have hσpos : 0 < σ := by omega
  let c : ι → ℤ := fun i ↦ o.2.sign * k i
  have hksum : o.2.sign • k = ∑ i ∈ k.support, c i • symVar i := by
    conv_lhs => rw [symFreq_eq_sum_support k]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  obtain ⟨Rpow, hRpow_deg, hRpow_eq⟩ :=
    symFreqPow_sum_eq_purePow_add_lower (d := d) hσ k.support c
  have hlow_deg : freqDeg (MvPolynomial.aeval (symFreqCoord d (o.2.sign • k)) L.lowerPart) < σ :=
    freqDeg_lowerPart_evalSym_lt hσpos L (o.2.sign • k)
  let sgn : ℤ := if o.1 = .t2 then o.2.sign else -o.2.sign
  have hedge : edgePoly (dispBasePoly L) o k =
      MvPolynomial.C (sgn : ℝ) * L.evalSym (o.2.sign • k) := by
    rw [edgePoly_def]
    rcases o with ⟨ty, p⟩
    cases ty
    · simp only [dispBasePoly_t1, mul_neg, sgn, reduceCtorEq, ↓reduceIte, Int.cast_neg, map_neg,
        neg_mul]
    · simp only [dispBasePoly_t2, sgn, ↓reduceIte]
  refine ⟨MvPolynomial.C (sgn : ℝ) *
    (Rpow + MvPolynomial.aeval (symFreqCoord d (o.2.sign • k)) L.lowerPart), ?_, ?_⟩
  · exact (freqDeg_C_mul_le _ _).trans_lt
      ((freqDeg_add_le _ _).trans_lt (max_lt hRpow_deg hlow_deg))
  · rw [hedge, DispersionSymbol.evalSym_eq, hksum, hRpow_eq, ← hksum]
    rw [mul_add, mul_add, Finset.mul_sum]
    have hsum :
        ∑ i ∈ k.support,
            MvPolynomial.C (sgn : ℝ) *
              (MvPolynomial.C ((c i : ℝ) ^ σ) * symFreqPow d σ (symVar i)) =
          ∑ i ∈ k.support,
            MvPolynomial.C ((sgn * c i ^ σ : ℤ) : ℝ) * symFreqPow d σ (symVar i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← map_mul]
      push_cast; rfl
    rw [hsum]; ring

/-- Given a multiset `M : Multiset (EdgeParity × SymFreq ι)` whose frequency supports are
pairwise disjoint, the support of the signed sum `∑_{(a, ℓ) ∈ M} a.sign • ℓ` equals the disjoint
union of the supports, and at each `i ∈ ℓ.support` its coefficient equals `a.sign * ℓ i`. -/
theorem support_sum_disjoint_leaves {ι : Type*}
    {M : Multiset (EdgeParity × SymFreq ι)}
    (hnodup : (M.bind fun p ↦ p.2.support.val).Nodup) :
    let K : SymFreq ι := (M.map fun p ↦ p.1.sign • p.2).sum
    K.support.val = (M.bind fun p ↦ p.2.support.val) ∧
      ∀ p ∈ M, ∀ i ∈ p.2.support, K i = p.1.sign * p.2 i := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons q M ih =>
    simp only [Multiset.cons_bind, Multiset.nodup_add] at hnodup
    obtain ⟨hq_nd, hM_nd, hdisj⟩ := hnodup
    obtain ⟨hsuppM, hcoeffM⟩ := ih hM_nd
    set KM : SymFreq ι := (M.map fun p ↦ p.1.sign • p.2).sum
    set K : SymFreq ι := q.1.sign • q.2 + KM
    have hKeq : ((q ::ₘ M).map fun p ↦ p.1.sign • p.2).sum = K := by
      simp [K, KM]
    rw [hKeq]
    have hdisj_supp : Disjoint q.2.support KM.support := by
      rw [Finset.disjoint_left]
      intro i hiq hiM
      have hiM' : i ∈ M.bind fun p ↦ p.2.support.val := by
        rw [← hsuppM]; exact hiM
      exact (Multiset.disjoint_left.mp hdisj) hiq hiM'
    have hq_sign_ne : q.1.sign ≠ 0 := by cases q.1 <;> norm_num
    have hK_supp : K.support = q.2.support ∪ KM.support := by
      ext i
      simp only [K, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finset.mem_union]
      constructor
      · intro hne
        by_contra hboth
        push Not at hboth
        exact hne (by simp [hboth.1, hboth.2])
      · rintro (hq | hM)
        · have hKM0 : KM i = 0 := Finsupp.notMem_support_iff.mp
            (Finset.disjoint_left.mp hdisj_supp (Finsupp.mem_support_iff.mpr hq))
          rw [hKM0, add_zero]
          exact mul_ne_zero hq_sign_ne hq
        · have hq0 : q.2 i = 0 := Finsupp.notMem_support_iff.mp
            (Finset.disjoint_right.mp hdisj_supp (Finsupp.mem_support_iff.mpr hM))
          rw [hq0, mul_zero, zero_add]
          exact hM
    refine ⟨?_, ?_⟩
    · rw [hK_supp, ← Finset.disjUnion_eq_union _ _ hdisj_supp, Finset.disjUnion_val, hsuppM,
        Multiset.cons_bind]
    · intro p hp i hi
      rcases Multiset.mem_cons.mp hp with rfl | hpM
      · have hKM0 : KM i = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_supp hi)
        simp [K, hKM0]
      · have hiM : i ∈ KM.support := by
          have : i ∈ KM.support.val := by
            rw [hsuppM, Multiset.mem_bind]
            exact ⟨p, hpM, hi⟩
          exact this
        have hq0 : q.2 i = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_supp hiM)
        simp [K, hq0, hcoeffM p hpM i hi]

/-- If the frequency supports of leaves in `M` are pairwise disjoint, any variable `i` belongs
to the support of at most one leaf in `M`. -/
theorem eq_of_mem_support_of_nodup_bind {ι : Type*}
    {M : Multiset (EdgeParity × SymFreq ι)}
    (hnd : (M.bind fun p ↦ p.2.support.val).Nodup)
    {p q : EdgeParity × SymFreq ι} (hp : p ∈ M) (hq : q ∈ M)
    {i : ι} (hip : i ∈ p.2.support) (hiq : i ∈ q.2.support) :
    q = p := by
  by_contra hne
  obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hq
  have hpM : p ∈ M' := by
    rw [hM', Multiset.mem_cons] at hp
    exact hp.resolve_left (Ne.symm hne)
  obtain ⟨M'', hM''⟩ := Multiset.exists_cons_of_mem hpM
  rw [hM', hM'', Multiset.cons_bind, Multiset.cons_bind, Multiset.nodup_add] at hnd
  have hi_rest : i ∈ p.2.support.val + M''.bind fun r ↦ r.2.support.val :=
    Multiset.mem_add.mpr (Or.inl hip)
  exact Multiset.disjoint_left.mp hnd.2.2 hiq hi_rest

/-- Support finset of all variables occurring at the leaves of `T`. -/
noncomputable def leafVarSet {ι : Type*} (T : DecTree ι) : Finset ι := by
  classical exact ((treeLeaves T).bind fun p ↦ p.2.support.val).toFinset

/-- Unfolding formula for `leafVarSet` with any `DecidableEq ι` instance. -/
theorem leafVarSet_def {ι : Type*} [DecidableEq ι] (T : DecTree ι) :
    leafVarSet T = ((treeLeaves T).bind fun p ↦ p.2.support.val).toFinset := by
  ext i; classical simp [leafVarSet]

/-- Membership characterization of `leafVarSet`. -/
theorem mem_leafVarSet {ι : Type*} {T : DecTree ι} {i : ι} :
    i ∈ leafVarSet T ↔ ∃ p ∈ treeLeaves T, i ∈ p.2.support := by
  classical
  simp [leafVarSet]

/-- Underlying multiset of `leafVarSet T` when leaf supports are pairwise disjoint. -/
theorem leafVarSet_val_of_nodup {ι : Type*} {T : DecTree ι}
    (hnd : ((treeLeaves T).bind fun p ↦ p.2.support.val).Nodup) :
    (leafVarSet T).val = (treeLeaves T).bind fun p ↦ p.2.support.val := by
  classical
  rw [leafVarSet_def, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

/-- Support finset of variables occurring at leaves of `T` whose parity differs from
`T.rootLabel.2`. -/
noncomputable def oppVarSet {ι : Type*} (T : DecTree ι) : Finset ι := by
  classical
  exact (((treeLeaves T).filter fun p ↦ p.1 ≠ T.rootLabel.2).bind
    fun p ↦ p.2.support.val).toFinset

/-- Unfolding formula for `oppVarSet` with any `DecidableEq ι` instance. -/
theorem oppVarSet_def {ι : Type*} [DecidableEq ι] (T : DecTree ι) :
    oppVarSet T =
      (((treeLeaves T).filter fun p ↦ p.1 ≠ T.rootLabel.2).bind
        fun p ↦ p.2.support.val).toFinset := by
  ext i; classical simp [oppVarSet]

/-- Membership characterization of `oppVarSet`. -/
theorem mem_oppVarSet {ι : Type*} {T : DecTree ι} {i : ι} :
    i ∈ oppVarSet T ↔ ∃ p ∈ treeLeaves T, p.1 ≠ T.rootLabel.2 ∧ i ∈ p.2.support := by
  classical
  simp only [oppVarSet, Multiset.mem_toFinset, Multiset.mem_bind, Multiset.mem_filter,
    Finset.mem_val]
  exact ⟨fun ⟨p, ⟨hp, hne⟩, hi⟩ ↦ ⟨p, hp, hne, hi⟩, fun ⟨p, hp, hne, hi⟩ ↦ ⟨p, ⟨hp, hne⟩, hi⟩⟩

/-- On a tree with disjoint leaf supports, a variable in the support of leaf `p` belongs to
`oppVarSet T` if and only if `p.1 ≠ T.rootLabel.2`. -/
theorem mem_oppVarSet_iff_of_disjoint {ι : Type*} {T : DecTree ι}
    (hdisj : HasDisjointUnitLeaves T) {p : EdgeParity × SymFreq ι} (hp : p ∈ treeLeaves T)
    {i : ι} (hip : i ∈ p.2.support) :
    i ∈ oppVarSet T ↔ p.1 ≠ T.rootLabel.2 := by
  rw [mem_oppVarSet]
  constructor
  · rintro ⟨q, hq, hqne, hiq⟩
    exact (eq_of_mem_support_of_nodup_bind hdisj.2 hp hq hip hiq) ▸ hqne
  · intro hne
    exact ⟨p, hp, hne, hip⟩

/-- Every opposite-parity leaf variable is a leaf variable of `T`. -/
theorem oppVarSet_subset_leafVarSet {ι : Type*} (T : DecTree ι) :
    oppVarSet T ⊆ leafVarSet T := by
  intro i hi
  rw [mem_oppVarSet] at hi
  rw [mem_leafVarSet]
  rcases hi with ⟨p, hp, _, hip⟩
  exact ⟨p, hp, hip⟩

/-- On a tree with distinct leaf variables, `(oppVarSet T).val = (oppLeaves T).map Prod.snd`. -/
theorem oppVarSet_eq_of_distinct {ι : Type*} {T : DecTree ι} (hdist : HasDistinctLeafVars T) :
    (oppVarSet T).val = (oppLeaves T).map Prod.snd := by
  classical
  have hmap : (((treeLeaves T).filter fun p ↦ p.1 ≠ T.rootLabel.2).bind fun p ↦ p.2.support.val) =
      (oppLeaves T).map Prod.snd := by
    rw [oppLeaves_def, leavesWithParity_def, Multiset.filter_bind]
    have hflt : (treeLeaves T).bind
        (fun p ↦ (p.2.support.val.map fun i ↦ (p.1, i)).filter (fun q ↦ q.1 ≠ T.rootLabel.2)) =
        ((treeLeaves T).filter fun p ↦ p.1 ≠ T.rootLabel.2).bind
          fun p ↦ p.2.support.val.map fun i ↦ (p.1, i) := by
      induction treeLeaves T using Multiset.induction_on with
      | empty => simp
      | cons p M ih =>
        rw [Multiset.cons_bind, Multiset.filter_cons]
        split_ifs with hp
        · rw [Multiset.add_bind, Multiset.singleton_bind, ih]
          congr 1
          rw [Multiset.filter_eq_self]
          intro q hq
          rcases Multiset.mem_map.mp hq with ⟨i, _, rfl⟩
          exact hp
        · have h0 : (p.2.support.val.map fun i ↦ (p.1, i)).filter (fun q ↦ q.1 ≠ T.rootLabel.2) =
              0 := by
            rw [Multiset.filter_eq_nil]
            intro q hq
            rcases Multiset.mem_map.mp hq with ⟨i, _, rfl⟩
            exact hp
          rw [h0, zero_add, zero_add, ih]
    rw [hflt, Multiset.map_bind]
    congr 1; ext p; simp [Multiset.map_map]
  have hnd : ((oppLeaves T).map Prod.snd).Nodup := by
    rw [oppLeaves_def]
    have hsub : ((leavesWithParity T).filter fun p ↦ p.1 ≠ T.rootLabel.2).map Prod.snd ≤
        (leavesWithParity T).map Prod.snd :=
      Multiset.map_le_map (Multiset.filter_le _ _)
    exact Multiset.nodup_of_le hsub hdist.2
  rw [oppVarSet_def, Multiset.toFinset_val, hmap, Multiset.dedup_eq_self.mpr hnd]

/-- Sum of `symVar i` over `oppVarSet T` equals `oppSum T` when leaf variables are distinct. -/
theorem sum_oppVarSet_eq_oppSum {ι : Type*} {T : DecTree ι} (hdist : HasDistinctLeafVars T) :
    ∑ i ∈ oppVarSet T, symVar i = oppSum T := by
  rw [oppSum_def, Finset.sum_eq_multiset_sum, oppVarSet_eq_of_distinct hdist, Multiset.map_map]
  rfl

/-- `oppVarSet T` is nonempty if and only if `oppLeaves T ≠ 0` when leaf variables are distinct. -/
theorem oppVarSet_nonempty_iff {ι : Type*} {T : DecTree ι} (hdist : HasDistinctLeafVars T) :
    (oppVarSet T).Nonempty ↔ oppLeaves T ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.val_eq_zero, oppVarSet_eq_of_distinct hdist,
    Multiset.map_eq_zero]

/-- On any tree with `HasT1Leaves`, `IsFreqBalanced`, and `HasDisjointUnitLeaves`, the support of
`T.rootFreq` equals `leafVarSet T`, and for every leaf `p ∈ treeLeaves T` and `i ∈ p.2.support`,
`T.rootLabel.2.sign * T.rootFreq i = p.1.sign * p.2 i`. -/
theorem rootFreq_support_and_coeff {ι : Type*} {T : DecTree ι}
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdisj : HasDisjointUnitLeaves T) :
    T.rootFreq.support = leafVarSet T ∧
      ∀ p ∈ treeLeaves T, ∀ i ∈ p.2.support,
        T.rootLabel.2.sign * T.rootFreq i = p.1.sign * p.2 i := by
  classical
  have hbal_eq := signed_rootFreq_eq_sum_treeLeaves ht1 hbal
  obtain ⟨hsupp, hcoeff⟩ := support_sum_disjoint_leaves hdisj.2
  rw [← hbal_eq] at hsupp hcoeff
  have hsgn_ne : T.rootLabel.2.sign ≠ 0 := by cases T.rootLabel.2 <;> norm_num
  have hsupp_eq : (T.rootLabel.2.sign • T.rootFreq).support = T.rootFreq.support := by
    ext i
    simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsgn_ne, h⟩⟩
  refine ⟨?_, fun p hp i hi ↦ ?_⟩
  · apply Finset.val_injective
    rw [← hsupp_eq, hsupp, leafVarSet_val_of_nodup hdisj.2]
  · simpa [Finsupp.smul_apply, smul_eq_mul] using hcoeff p hp i hi

/-- Pure-power decomposition of `forestPhase (dispBasePoly L) F` over a multiset of leaves
whose supports are pairwise disjoint. -/
theorem forestPhase_leaves_purePow {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ)
    (L : DispersionSymbol d σ) (F : Forest ι)
    (hch : ∀ c ∈ F, c.rootLabel.1 = .t1 ∧ c.children = 0)
    (hnd : (F.bind fun c ↦ c.rootFreq.support.val).Nodup) :
    ∃ R : FreqPoly ι d,
      freqDeg R < σ ∧
        forestPhase (dispBasePoly L) F =
          (F.map fun c ↦ ∑ i ∈ c.rootFreq.support,
            MvPolynomial.C (((-c.rootLabel.2.sign * (c.rootLabel.2.sign * c.rootFreq i) ^ σ :
              ℤ) : ℝ)) * symFreqPow d σ (symVar i)).sum + R := by
  have hσpos : 0 < σ := by omega
  induction F using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    simpa using hσpos
  | cons c F ih =>
    simp only [Multiset.cons_bind, Multiset.nodup_add] at hnd
    obtain ⟨Rc, hRc_deg, hRc_eq⟩ :=
      edgePoly_dispBasePoly_eq_purePow_add_lower hσ L c.rootLabel c.rootFreq
    obtain ⟨hc1, hc0⟩ := hch c (Multiset.mem_cons_self c F)
    have hce : treePhase (dispBasePoly L) c = edgePoly (dispBasePoly L) c.rootLabel c.rootFreq := by
      conv_lhs => rw [← DecTree.plant_eta c, hc0, treePhase_plant, forestPhase_zero, add_zero]
    rw [hc1] at hRc_eq
    simp only [reduceCtorEq, ↓reduceIte] at hRc_eq
    rw [← hce] at hRc_eq
    obtain ⟨RF, hRF_deg, hRF_eq⟩ :=
      ih (fun x hx ↦ hch x (Multiset.mem_cons_of_mem hx)) hnd.2.1
    refine ⟨Rc + RF, (freqDeg_add_le _ _).trans_lt (max_lt hRc_deg hRF_deg), ?_⟩
    rw [← Multiset.singleton_add, forestPhase_add, forestPhase_singleton, hRc_eq, hRF_eq,
      Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
    ring

/-! ### 3. Sharp tree-recursive dominant phase theorem (`treeDom_eq_dominant_formula`) -/

/-- Summing a function `g : ι → M` over a disjoint family of `Finset`s indexed by a multiset
equals the sum over their union `Finset`. -/
theorem multiset_sum_finset_sum_of_nodup {α ι M : Type*} [AddCommMonoid M] [DecidableEq ι]
    (s : Multiset α) (S : α → Finset ι) (g : ι → M)
    (hnd : (s.bind fun a ↦ (S a).val).Nodup) :
    (s.map fun a ↦ ∑ i ∈ S a, g i).sum =
      ∑ i ∈ (s.bind fun a ↦ (S a).val).toFinset, g i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.cons_bind, Multiset.nodup_add] at hnd
    have hdisj : Disjoint (S a) (s.bind fun b ↦ (S b).val).toFinset := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact Multiset.disjoint_left.mp hnd.2.2 hi₁ (Multiset.mem_toFinset.mp hi₂)
    have htoFinset : ((S a).val + s.bind fun b ↦ (S b).val).toFinset =
        S a ∪ (s.bind fun b ↦ (S b).val).toFinset := by
      ext i; simp
    rw [Multiset.map_cons, Multiset.sum_cons, ih hnd.2.1, Multiset.cons_bind, htoFinset,
      Finset.sum_union hdisj]

private lemma le_bind_of_mem {α β : Type*} {s : Multiset α} {f : α → Multiset β}
    {a : α} (ha : a ∈ s) : f a ≤ s.bind f := by
  obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem ha
  rw [hs', Multiset.cons_bind]
  exact Multiset.le_add_right _ _

/-- Pad a `Finset` sum over a subset `s ⊆ t` by zero to a sum over `t`. -/
theorem sum_subset_eq_sum_ite {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    {s t : Finset α} (h : s ⊆ t) (f : α → M) :
    ∑ i ∈ s, f i = ∑ i ∈ t, if i ∈ s then f i else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext i; simp only [Finset.mem_filter]; exact
    ⟨fun hi ↦ ⟨h hi, hi⟩, fun hi ↦ hi.2⟩) fun _ _ ↦ rfl

private lemma exists_rem_multiset_sum {α ι : Type*} {d σ : ℕ} (hσ : 0 < σ)
    (F : Multiset α) (f g : α → FreqPoly ι d)
    (h : ∀ c ∈ F, ∃ Rc : FreqPoly ι d, freqDeg Rc < σ ∧ f c = g c + Rc) :
    ∃ RF : FreqPoly ι d, freqDeg RF < σ ∧ (F.map f).sum = (F.map g).sum + RF := by
  induction F using Multiset.induction_on with
  | empty => exact ⟨0, by simpa using hσ, by simp⟩
  | cons c F ih =>
    obtain ⟨Rc, hRc_deg, hRc_eq⟩ := h c (Multiset.mem_cons_self c F)
    obtain ⟨RF, hRF_deg, hRF_eq⟩ := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    refine ⟨Rc + RF, (freqDeg_add_le _ _).trans_lt (max_lt hRc_deg hRF_deg), ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, hRc_eq, hRF_eq]
    ring

/-- Combining the root pure powers and child pure powers on a single-variable alternating tree. -/
private lemma treeDom_inductive_core {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ) (hd : 0 < d)
    (L : DispersionSymbol d σ) :
    ∀ n (T : DecTree ι), T.size ≤ n →
      T.rootLabel.1 = .t2 → IsAlternatingTree T → IsParityMatched T →
      HasT1Leaves T → IsFreqBalanced T → HasDistinctLeafVars T →
      ((oppLeaves T ≠ 0 →
          treeDom (dispBasePoly L) T =
            MvPolynomial.C (domCoeff T.rootLabel.2 σ : ℝ) *
              symFreqPow d σ (oppSum T)) ∧
        (oppLeaves T = 0 →
          freqDeg (treeDom (dispBasePoly L) T) < σ ∧
            (L.lowerPart = 0 → treeDom (dispBasePoly L) T = 0))) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hsz
    have hpos : 0 < T.size := by rw [← DecTree.plant_eta T, DecTree.size_plant]; omega
    omega
  | succ n ih =>
    intro T hsz ht2 halt hpm ht1 hbal hdist
    have hσ1 : 1 ≤ σ := by omega
    have hT_eq : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
      rw [plantT2_def]
      have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
      conv_lhs => rw [← DecTree.plant_eta T, hlab]
    have hch_alt : ∀ c ∈ T.children, c.rootLabel.1 = .t1 ∧ IsAlternatingTree c := by
      have h := halt; rw [hT_eq, isAlternatingTree_plantT2] at h; exact h
    have hch_t1 : T.children ≠ 0 ∧ ∀ c ∈ T.children, HasT1Leaves c := by
      have h := (hasT1Leaves_plant T.rootLabel T.rootFreq T.children).mp
        (by rwa [DecTree.plant_eta])
      refine ⟨fun h0 ↦ ?_, h.2⟩
      have := h.1 h0; rw [ht2] at this; cases this
    have hch_bal : ∀ c ∈ T.children, IsFreqBalanced c :=
      ((isFreqBalanced_plant T.rootLabel T.rootFreq T.children).mp (by rwa [DecTree.plant_eta])).2
    have hch_pm : ∀ c ∈ T.children, IsParityMatched c :=
      ((isParityMatched_plant T.rootLabel T.rootFreq T.children).mp (by rwa [DecTree.plant_eta])).2
    have hleaves_T : treeLeaves T = T.children.bind treeLeaves := by
      conv_lhs => rw [← DecTree.plant_eta T]
      exact treeLeaves_plant_of_ne_zero T.rootLabel T.rootFreq hch_t1.1
    have hdisj_T := hasDisjointUnitLeaves_of_distinct hdist
    let sT : ι → ℤ := fun i ↦ T.rootLabel.2.sign * T.rootFreq i
    -- Step 1: Decompose each child `c ∈ T.children`: either a leaf or `plantT1 c.2 c.freq {u}`
    have hchild_dichot : ∀ c ∈ T.children,
        c.children = 0 ∨
          ∃ u : DecTree ι, c.children = {u} ∧ u.rootLabel = (.t2, c.rootLabel.2) ∧
            u.rootFreq = c.rootFreq ∧ u.size ≤ n ∧ IsAlternatingTree u ∧ IsParityMatched u ∧
            HasT1Leaves u ∧ IsFreqBalanced u ∧ HasDistinctLeafVars u ∧
            treeLeaves c = treeLeaves u := by
      intro c hc
      obtain ⟨hc1, hcalt⟩ := hch_alt c hc
      have hc_eq : c = plantT1 c.rootLabel.2 c.rootFreq c.children := by
        rw [plantT1_def]
        have hlab : c.rootLabel = (.t1, c.rootLabel.2) := Prod.ext hc1 rfl
        conv_lhs => rw [← DecTree.plant_eta c, hlab]
      rw [hc_eq, isAlternatingTree_plantT1] at hcalt
      rcases hcalt with h0 | ⟨u, hcu, hut2, hualt⟩
      · exact Or.inl h0
      · right
        have hu_mem : u ∈ c.children := by rw [hcu]; exact Multiset.mem_singleton_self u
        have hpm_c := (isParityMatched_plant c.rootLabel c.rootFreq c.children).mp
          (by rw [DecTree.plant_eta]; exact hch_pm c hc)
        have hup : u.rootLabel.2 = c.rootLabel.2 := hpm_c.1 hc1 u hu_mem
        have hbal_c := (isFreqBalanced_plant c.rootLabel c.rootFreq c.children).mp
          (by rw [DecTree.plant_eta]; exact hch_bal c hc)
        have hufreq : u.rootFreq = c.rootFreq := by
          have hbf := hbal_c.1 (by rw [hcu]; exact Multiset.singleton_ne_zero u)
          rw [hcu, Multiset.map_singleton, Multiset.sum_singleton, hup] at hbf
          have hmul := congrArg (c.rootLabel.2.sign • ·) hbf
          simp only [smul_smul, EdgeParity.sign_mul_self, one_smul] at hmul
          exact hmul.symm
        have ht1_c := (hasT1Leaves_plant c.rootLabel c.rootFreq c.children).mp
          (by rw [DecTree.plant_eta]; exact hch_t1.2 c hc)
        have hleaves_cu : treeLeaves c = treeLeaves u := by
          conv_lhs => rw [← DecTree.plant_eta c]
          rw [treeLeaves_plant_of_ne_zero _ _ (by rw [hcu]; exact Multiset.singleton_ne_zero u),
            hcu, Multiset.singleton_bind]
        have husz : u.size ≤ n := by
          have hlt := size_lt_of_mem_upperForest
            (by rw [upperForest_def, Multiset.mem_bind]; exact ⟨c, hc, hu_mem⟩)
          omega
        have hsub_leaves : treeLeaves u ≤ treeLeaves T := by
          rw [← hleaves_cu, hleaves_T]; exact le_bind_of_mem hc
        have hdist_u : HasDistinctLeafVars u := by
          refine ⟨fun p hp ↦ hdist.1 p (Multiset.mem_of_le hsub_leaves hp), ?_⟩
          have hsub_lp : leavesWithParity u ≤ leavesWithParity T := by
            rw [leavesWithParity_def, leavesWithParity_def]
            obtain ⟨M', hM'⟩ := Multiset.le_iff_exists_add.mp hsub_leaves
            rw [hM', Multiset.add_bind]; exact Multiset.le_add_right _ _
          exact Multiset.nodup_of_le (Multiset.map_le_map hsub_lp) hdist.2
        exact ⟨u, hcu, Prod.ext hut2 hup, hufreq, husz, hualt,
          hpm_c.2 u hu_mem, ht1_c.2 u hu_mem, hbal_c.2 u hu_mem, hdist_u, hleaves_cu⟩
    -- Step 2: Pure-power contribution of each child `c ∈ T.children`
    have hchild_contrib : ∀ c ∈ T.children,
        ∃ Rc : FreqPoly ι d,
          freqDeg Rc < σ ∧
            edgePoly (dispBasePoly L) (.t1, c.rootLabel.2) c.rootFreq +
                (c.children.map (treeDom (dispBasePoly L))).sum =
              (∑ i ∈ leafVarSet c,
                MvPolynomial.C (((-sT i * sT i ^ σ) : ℤ) : ℝ) *
                  symFreqPow d σ (symVar i)) + Rc := by
      intro c hc
      have hsub_c : treeLeaves c ≤ treeLeaves T := by
        rw [hleaves_T]; exact le_bind_of_mem hc
      have hdisj_c : HasDisjointUnitLeaves c := by
        refine ⟨fun p hp ↦ hdisj_T.1 p (Multiset.mem_of_le hsub_c hp), ?_⟩
        obtain ⟨M', hM'⟩ := Multiset.le_iff_exists_add.mp hsub_c
        exact Multiset.nodup_of_le
          (by rw [hM', Multiset.add_bind]; exact Multiset.le_add_right _ _) hdisj_T.2
      obtain ⟨hcsupp, hccoeff⟩ :=
        rootFreq_support_and_coeff (hch_t1.2 c hc) (hch_bal c hc) hdisj_c
      obtain ⟨hTsupp, hTcoeff⟩ := rootFreq_support_and_coeff ht1 hbal hdisj_T
      have hcsign_eq : ∀ i ∈ leafVarSet c, c.rootLabel.2.sign * c.rootFreq i = sT i := by
        intro i hi
        rcases mem_leafVarSet.mp hi with ⟨p, hp, hip⟩
        exact (hccoeff p hp i hip).trans (hTcoeff p (Multiset.mem_of_le hsub_c hp) i hip).symm
      obtain ⟨Re, hRe_deg, hRe_eq⟩ :=
        edgePoly_dispBasePoly_eq_purePow_add_lower hσ L (.t1, c.rootLabel.2) c.rootFreq
      simp only [reduceCtorEq, ↓reduceIte, hcsupp] at hRe_eq
      rcases hchild_dichot c hc with h0 |
        ⟨u, hcu, hulab, hufreq, husz, hualt, hupm, hut1, hubal, hudist, hleaves_cu⟩
      · -- `c` is a leaf of `T`
        have hvar_c : ∀ i ∈ leafVarSet c, c.rootLabel.2.sign = sT i := by
          intro i hi
          have hlc : treeLeaves c = {(c.rootLabel.2, c.rootFreq)} := by
            conv_lhs => rw [← DecTree.plant_eta c, h0]
            exact treeLeaves_plant_zero c.rootLabel c.rootFreq
          have hc_mem : (c.rootLabel.2, c.rootFreq) ∈ treeLeaves T :=
            Multiset.mem_of_le hsub_c (by rw [hlc]; exact Multiset.mem_singleton_self _)
          rcases hdist.1 _ hc_mem with ⟨j, hj⟩
          dsimp only at hj
          have hij : i = j := by
            rw [← hcsupp, hj, symVar_def, Finsupp.support_single _ one_ne_zero,
              Finset.mem_singleton] at hi
            exact hi
          subst hij
          rw [← hcsign_eq i hi, hj, symVar_apply_self, mul_one]
        refine ⟨Re, hRe_deg, ?_⟩
        rw [h0, Multiset.map_zero, Multiset.sum_zero, add_zero, hRe_eq]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hcsign_eq i hi, hvar_c i hi]
      · -- `c = plantT1 c.2 c.freq {u}`
        have hih := ih u husz (by rw [hulab]) hualt hupm hut1 hubal hudist
        have hleaf_eq : leafVarSet u = leafVarSet c := by
          ext i; simp only [mem_leafVarSet, hleaves_cu]
        have hcoeff_u : ∀ i ∈ leafVarSet c,
            sT i = if i ∈ oppVarSet u then -c.rootLabel.2.sign else c.rootLabel.2.sign := by
          intro i hi
          rcases mem_leafVarSet.mp (hleaf_eq ▸ hi) with ⟨p, hp, hip⟩
          have hpT : p ∈ treeLeaves T := Multiset.mem_of_le hsub_c (hleaves_cu ▸ hp)
          rcases hdist.1 p hpT with ⟨j, hj⟩
          have hij : i = j := by
            rw [hj, symVar_def, Finsupp.support_single _ one_ne_zero] at hip
            exact Finset.mem_singleton.mp hip
          subst hij
          have hval : sT i = p.1.sign := by
            rw [show sT i = T.rootLabel.2.sign * T.rootFreq i from rfl,
              hTcoeff p hpT i hip, hj, symVar_apply_self, mul_one]
          rw [hval]
          have hiff :=
            mem_oppVarSet_iff_of_disjoint (hasDisjointUnitLeaves_of_distinct hudist) hp hip
          rw [hulab] at hiff
          split_ifs with hopp
          · exact sign_mul_neg_self c.rootLabel.2 p.1 (hiff.mp hopp)
          · have hpeq : p.1 = c.rootLabel.2 := by
              by_contra hne; exact hopp (hiff.mpr hne)
            rw [hpeq]
        rw [hcu, Multiset.map_singleton, Multiset.sum_singleton]
        by_cases hopp_u : oppLeaves u = 0
        · have hno_opp : ∀ i, i ∉ oppVarSet u := fun i hi ↦
            ((oppVarSet_nonempty_iff hudist).mp ⟨i, hi⟩) hopp_u
          refine ⟨Re + treeDom (dispBasePoly L) u,
            (freqDeg_add_le _ _).trans_lt (max_lt hRe_deg (hih.2 hopp_u).1), ?_⟩
          rw [hRe_eq]
          have hsum_eq :
              ∑ i ∈ leafVarSet c,
                  MvPolynomial.C
                    (((-c.rootLabel.2.sign * (c.rootLabel.2.sign * c.rootFreq i) ^ σ) : ℤ) : ℝ) *
                    symFreqPow d σ (symVar i) =
                ∑ i ∈ leafVarSet c,
                  MvPolynomial.C (((-sT i * sT i ^ σ) : ℤ) : ℝ) *
                    symFreqPow d σ (symVar i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hcsign_eq i hi, hcoeff_u i hi,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (hno_opp i))]
          rw [hsum_eq]; ring
        · have hdom_u := hih.1 hopp_u
          rw [hulab, ← sum_oppVarSet_eq_oppSum hudist] at hdom_u
          obtain ⟨Ru, hRu_deg, hRu_eq⟩ :=
            symFreqPow_sum_eq_purePow_add_lower (d := d) hσ (oppVarSet u) (fun _ ↦ 1)
          simp only [one_zsmul, Int.cast_one, one_pow, map_one, one_mul] at hRu_eq
          rw [hRu_eq] at hdom_u
          have hsub_opp : oppVarSet u ⊆ leafVarSet c := by
            rw [← hleaf_eq]; exact oppVarSet_subset_leafVarSet u
          refine ⟨Re + MvPolynomial.C (domCoeff c.rootLabel.2 σ : ℝ) * Ru,
            (freqDeg_add_le _ _).trans_lt
              (max_lt hRe_deg ((freqDeg_C_mul_le _ _).trans_lt hRu_deg)), ?_⟩
          rw [hRe_eq, hdom_u, mul_add, Finset.mul_sum, add_add_add_comm]
          congr 1
          rw [sum_subset_eq_sum_ite hsub_opp, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hcsign_eq i hi, hcoeff_u i hi]
          split_ifs with hop
          · rw [← add_mul, ← map_add]
            congr 2
            have hint : (-c.rootLabel.2.sign * (-c.rootLabel.2.sign) ^ σ +
                domCoeff c.rootLabel.2 σ : ℤ) =
                -(-c.rootLabel.2.sign) * (-c.rootLabel.2.sign) ^ σ := by
              rw [domCoeff_def]; ring
            exact_mod_cast hint
          · rw [add_zero]
    -- Step 3: Sum `hchild_contrib` across `T.children` and add the root `edgePoly`
    have hsum_children :
        ∃ Rch : FreqPoly ι d,
          freqDeg Rch < σ ∧
            (T.children.map fun c ↦
              edgePoly (dispBasePoly L) (.t1, c.rootLabel.2) c.rootFreq +
                (c.children.map (treeDom (dispBasePoly L))).sum).sum =
              (∑ i ∈ leafVarSet T,
                MvPolynomial.C (((-sT i * sT i ^ σ) : ℤ) : ℝ) *
                  symFreqPow d σ (symVar i)) + Rch := by
      obtain ⟨Rch, hRch_deg, hRch_eq⟩ :=
        exists_rem_multiset_sum (by omega : 0 < σ) T.children _ _ hchild_contrib
      refine ⟨Rch, hRch_deg, ?_⟩
      rw [hRch_eq]
      congr 1
      have hnd_bind : (T.children.bind fun c ↦ (leafVarSet c).val).Nodup := by
        have heq_bind : (T.children.bind fun c ↦ (leafVarSet c).val) =
            (treeLeaves T).bind fun p ↦ p.2.support.val := by
          rw [hleaves_T, Multiset.bind_assoc]
          refine Multiset.bind_congr fun c hc ↦ ?_
          have hsub_c : treeLeaves c ≤ treeLeaves T := by
            rw [hleaves_T]; exact le_bind_of_mem hc
          have hnd_c : ((treeLeaves c).bind fun p ↦ p.2.support.val).Nodup := by
            obtain ⟨M', hM'⟩ := Multiset.le_iff_exists_add.mp hsub_c
            exact Multiset.nodup_of_le
              (by rw [hM', Multiset.add_bind]; exact Multiset.le_add_right _ _) hdisj_T.2
          exact leafVarSet_val_of_nodup hnd_c
        rw [heq_bind]; exact hdisj_T.2
      rw [multiset_sum_finset_sum_of_nodup T.children leafVarSet _ hnd_bind]
      congr 1
      ext i
      simp only [Multiset.mem_toFinset, Multiset.mem_bind, Finset.mem_val, mem_leafVarSet,
        hleaves_T]
      exact ⟨fun ⟨c, hc, p, hp, hip⟩ ↦ ⟨p, ⟨c, hc, hp⟩, hip⟩,
        fun ⟨p, ⟨c, hc, hpc⟩, hip⟩ ↦ ⟨c, hc, p, hpc, hip⟩⟩
    -- Step 4: Combine root edge phase with `hsum_children` to evaluate `treeDom (dispBasePoly L) T`
    have hphase_split :
        treePhase (dispBasePoly L) (rootCorolla T) +
            ((upperForest T).map (treeDom (dispBasePoly L))).sum =
          edgePoly (dispBasePoly L) T.rootLabel T.rootFreq +
            (T.children.map fun c ↦
              edgePoly (dispBasePoly L) (.t1, c.rootLabel.2) c.rootFreq +
                (c.children.map (treeDom (dispBasePoly L))).sum).sum := by
      rw [rootCorolla_def, treePhase_plant, forestPhase_def, upperForest_def, Multiset.map_bind,
        Multiset.sum_bind, Multiset.map_map, add_assoc]
      congr 1
      have hleaf_ep : (T.children.map (treePhase (dispBasePoly L) ∘
          fun c ↦ leaf c.rootLabel.2 c.rootFreq)) =
          T.children.map fun c ↦ edgePoly (dispBasePoly L) (.t1, c.rootLabel.2) c.rootFreq :=
        Multiset.map_congr rfl fun c _ ↦ by simp [leaf_def]
      rw [hleaf_ep, ← Multiset.sum_map_add]
    obtain ⟨hTsupp, hTcoeff⟩ := rootFreq_support_and_coeff ht1 hbal hdisj_T
    obtain ⟨R0, hR0_deg, hR0_eq⟩ :=
      edgePoly_dispBasePoly_eq_purePow_add_lower hσ L T.rootLabel T.rootFreq
    rw [ht2, ite_eq_left rfl, hTsupp] at hR0_eq
    obtain ⟨Rch, hRch_deg, hRch_eq⟩ := hsum_children
    have htotal_eq :
        treePhase (dispBasePoly L) (rootCorolla T) +
            ((upperForest T).map (treeDom (dispBasePoly L))).sum =
          MvPolynomial.C (domCoeff T.rootLabel.2 σ : ℝ) *
              (∑ i ∈ oppVarSet T, symFreqPow d σ (symVar i)) + (R0 + Rch) := by
      rw [hphase_split, hR0_eq, hRch_eq, add_add_add_comm]
      congr 1
      rw [← Finset.sum_add_distrib, Finset.mul_sum,
        sum_subset_eq_sum_ite (oppVarSet_subset_leafVarSet T)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases mem_leafVarSet.mp hi with ⟨p, hp, hip⟩
      rcases hdist.1 p hp with ⟨j, hj⟩
      have hij : i = j := by
        rw [hj, symVar_def, Finsupp.support_single _ one_ne_zero] at hip
        exact Finset.mem_singleton.mp hip
      subst hij
      have hval : sT i = p.1.sign := by
        rw [show sT i = T.rootLabel.2.sign * T.rootFreq i from rfl,
          hTcoeff p hp i hip, hj, symVar_apply_self, mul_one]
      change MvPolynomial.C ((T.rootLabel.2.sign * sT i ^ σ : ℤ) : ℝ) *
          symFreqPow d σ (symVar i) +
        MvPolynomial.C ((-sT i * sT i ^ σ : ℤ) : ℝ) * symFreqPow d σ (symVar i) = _
      rw [hval, ← add_mul, ← map_add]
      have hiff := mem_oppVarSet_iff_of_disjoint hdisj_T hp hip
      have hcalc : ((T.rootLabel.2.sign * p.1.sign ^ σ : ℤ) : ℝ) +
          ((-p.1.sign * p.1.sign ^ σ : ℤ) : ℝ) =
          (((T.rootLabel.2.sign - p.1.sign) * p.1.sign ^ σ : ℤ) : ℝ) := by
        push_cast; ring
      rw [hcalc, parity_diff_mul_pow_eq T.rootLabel.2 p.1 σ]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mpr h1) h2
      · exact absurd (hiff.mp h2) h1
      · simp
    have hRdeg : freqDeg (R0 + Rch) < σ := (freqDeg_add_le _ _).trans_lt (max_lt hR0_deg hRch_deg)
    rw [treeDom_eq_projDom (dispBasePoly L) ht2, htotal_eq]
    refine ⟨fun hopp ↦ ?_, fun hopp ↦ ?_⟩
    · have hne : (oppVarSet T).Nonempty := (oppVarSet_nonempty_iff hdist).mpr hopp
      rw [projDom_of_purePow_add_lower hσ1 hd (domCoeff_ne_zero T.rootLabel.2 σ) hne hRdeg,
        sum_oppVarSet_eq_oppSum hdist]
    · have hempty : oppVarSet T = ∅ := by
        by_contra hne
        exact ((oppVarSet_nonempty_iff hdist).mp (Finset.nonempty_iff_ne_empty.mpr hne)) hopp
      rw [hempty, Finset.sum_empty, mul_zero, zero_add]
      refine ⟨(freqDeg_projDom_le _).trans_lt hRdeg, fun hlow0 ↦ ?_⟩
      have hhom : IsHomogTotal σ (R0 + Rch) := by
        have harg : R0 + Rch = treePhase (dispBasePoly L) (rootCorolla T) +
            ((upperForest T).map (treeDom (dispBasePoly L))).sum := by
          rw [htotal_eq, hempty, Finset.sum_empty, mul_zero, zero_add]
        rw [harg]
        refine isHomogTotal_add (isHomogTotal_treePhase_of_lowerPart_zero hlow0 _) ?_
        refine isHomogTotal_multiset_sum _ fun Q hQ ↦ ?_
        rcases Multiset.mem_map.mp hQ with ⟨u, hu, rfl⟩
        rw [upperForest_def, Multiset.mem_bind] at hu
        rcases hu with ⟨c, hc, huc⟩
        rcases hchild_dichot c hc with h0 |
          ⟨u', hcu, hulab, _, husz, hualt, hupm, hut1, hubal, hudist, _⟩
        · rw [h0] at huc; simp at huc
        · rw [hcu, Multiset.mem_singleton] at huc
          subst huc
          have hih := ih u husz (by rw [hulab]) hualt hupm hut1 hubal hudist
          by_cases hopp_u : oppLeaves u = 0
          · rw [(hih.2 hopp_u).2 hlow0]; exact isHomogTotal_zero σ
          · rw [hih.1 hopp_u]
            exact isHomogTotal_C_mul _ (isHomogTotal_symFreqPow d σ _)
      exact projDom_eq_zero_of_isHomogTotal_of_freqDeg_lt hhom hRdeg

/-- **Sharp Tree-Recursive Dominant Phase Formula** (repaired Proposition `proof_dis`, tree part):
for any dispersion symbol `L : DispersionSymbol d σ` with `2 ≤ σ`, `0 < d`, and any alternating,
parity-matched, frequency-balanced $\mathfrak{t}_2$-rooted tree with distinct leaf variables,
$$\mathscr{F}_{\mathrm{dom}}(T) = c(a_r, \sigma) \left(\sum_{a_j \neq a_r} k_j\right)^\sigma$$
whenever either `oppLeaves T ≠ 0` or `L.lowerPart = 0`. -/
theorem treeDom_eq_dominant_formula {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ) (hd : 0 < d)
    (L : DispersionSymbol d σ) {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) (hpm : IsParityMatched T)
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdist : HasDistinctLeafVars T)
    (hcond : oppLeaves T ≠ 0 ∨ L.lowerPart = 0) :
    treeDom (dispBasePoly L) T =
      MvPolynomial.C (domCoeff T.rootLabel.2 σ : ℝ) * symFreqPow d σ (oppSum T) := by
  have hcore := treeDom_inductive_core hσ hd L T.size T le_rfl ht2 halt hpm ht1 hbal hdist
  rcases hcond with hopp | hlow0
  · exact hcore.1 hopp
  · by_cases hopp : oppLeaves T = 0
    · rw [(hcore.2 hopp).2 hlow0, oppSum_def, hopp, Multiset.map_zero, Multiset.sum_zero,
        symFreqPow_zero_of_ne_zero (by omega), mul_zero]
    · exact hcore.1 hopp

/-- Algebraic identity relating the root-minus-leaves sum $k_r - \sum_j \ell_j$ to
$-2\,\mathrm{oppSum}(T)$ for both root parities $a_r \in \{\mathrm{pos}, \mathrm{conj}\}$. -/
theorem rootFreq_sub_sum_leaves_eq_neg_two_oppSum {ι : Type*} {T : DecTree ι}
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdist : HasDistinctLeafVars T) :
    T.rootFreq - ((leavesWithParity T).map fun p ↦ symVar p.2).sum = (-2 : ℤ) • oppSum T := by
  classical
  have hbal_eq := signed_rootFreq_eq_sum_treeLeaves ht1 hbal
  have hleaf_sum : ((treeLeaves T).map fun p ↦ p.1.sign • p.2).sum =
      ((leavesWithParity T).map fun p ↦ p.1.sign • symVar p.2).sum := by
    have aux : ∀ (M : Multiset (EdgeParity × SymFreq ι)),
        (∀ p ∈ M, ∃ i : ι, p.2 = symVar i) →
        (M.map fun p ↦ p.1.sign • p.2).sum =
          ((M.bind fun p ↦ p.2.support.val.map fun i ↦ (p.1, i)).map
            fun q ↦ q.1.sign • symVar q.2).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons p M ih =>
        intro hM
        rcases hM p (Multiset.mem_cons_self p M) with ⟨i, hi⟩
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind, Multiset.map_add,
          Multiset.sum_add, ih fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq)]
        congr 1
        rw [hi, symVar_def, Finsupp.support_single _ one_ne_zero]
        simp [symVar_def]
    exact aux (treeLeaves T) hdist.1
  have hkr : T.rootFreq =
      ((leavesWithParity T).map fun p ↦ (T.rootLabel.2.sign * p.1.sign) • symVar p.2).sum := by
    have hmul := congrArg (T.rootLabel.2.sign • ·) (hbal_eq.trans hleaf_sum)
    rw [smul_smul, EdgeParity.sign_mul_self, one_smul] at hmul
    rw [hmul]
    have hsm : ∀ (M : Multiset (EdgeParity × ι)),
        T.rootLabel.2.sign • (M.map fun p ↦ p.1.sign • symVar p.2).sum =
          (M.map fun p ↦ (T.rootLabel.2.sign * p.1.sign) • symVar p.2).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons p M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, smul_add, ih, smul_smul]; simp
    exact hsm (leavesWithParity T)
  rw [hkr, oppSum_def, oppLeaves_def]
  have aux2 : ∀ (M : Multiset (EdgeParity × ι)),
      (M.map fun p ↦ (T.rootLabel.2.sign * p.1.sign) • symVar p.2).sum -
          (M.map fun p ↦ symVar p.2).sum =
        (-2 : ℤ) • (((M.filter fun p ↦ p.1 ≠ T.rootLabel.2).map fun p ↦ symVar p.2).sum) := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons p M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.filter_cons]
      have hsub : ((T.rootLabel.2.sign * p.1.sign) • symVar p.2 +
            (M.map fun q ↦ (T.rootLabel.2.sign * q.1.sign) • symVar q.2).sum) -
          (symVar p.2 + (M.map fun q ↦ symVar q.2).sum) =
          ((T.rootLabel.2.sign * p.1.sign - 1) • symVar p.2) +
            ((M.map fun q ↦ (T.rootLabel.2.sign * q.1.sign) • symVar q.2).sum -
              (M.map fun q ↦ symVar q.2).sum) := by
        rw [sub_smul, one_zsmul]; abel
      rw [hsub, ih]
      split_ifs with hp
      · rw [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
          smul_add]
        have hs : T.rootLabel.2.sign * p.1.sign - 1 = -2 := by
          cases ha : T.rootLabel.2 <;> cases hb : p.1 <;> simp_all
        rw [hs]
      · have hs : T.rootLabel.2.sign * p.1.sign - 1 = 0 := by
          have heq : p.1 = T.rootLabel.2 := by tauto
          rw [heq]; simp
        rw [hs, zero_zsmul, zero_add, zero_add]
  exact aux2 (leavesWithParity T)

/-- Equivalence between the opposite-parity dominant formula and the signed root-minus-leaves
form $(-1)^{a_r (1 + \sigma)} \cdot 2^{1 - \sigma} (k_r - \sum_{j=1}^m \ell_j)^\sigma$. -/
theorem dominant_formula_eq_root_sub_leaves {ι : Type*} {d σ : ℕ} {T : DecTree ι}
    (ht1 : HasT1Leaves T) (hbal : IsFreqBalanced T) (hdist : HasDistinctLeafVars T) :
    MvPolynomial.C (domCoeff T.rootLabel.2 σ : ℝ) * symFreqPow d σ (oppSum T) =
      MvPolynomial.C ((-1 : ℝ) ^ (T.rootLabel.2.toNat * (1 + σ)) * (2 : ℝ) ^ (1 - (σ : ℤ))) *
        symFreqPow d σ (T.rootFreq - ((leavesWithParity T).map fun p ↦ symVar p.2).sum) := by
  rw [rootFreq_sub_sum_leaves_eq_neg_two_oppSum ht1 hbal hdist, symFreqPow_zsmul, ← mul_assoc,
    ← map_mul]
  congr 2
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow : (2 : ℝ) ^ (1 - (σ : ℤ)) * (-2 : ℝ) ^ σ = 2 * (-1 : ℝ) ^ σ := by
    have hneg2 : (-2 : ℝ) ^ σ = (-1 : ℝ) ^ σ * (2 : ℝ) ^ σ := by
      rw [show (-2 : ℝ) = (-1) * 2 by ring, mul_pow]
    rw [hneg2, zpow_sub₀ h2ne, zpow_one, zpow_natCast]
    field_simp [h2ne]
  cases ha : T.rootLabel.2
  · simp only [domCoeff_pos, EdgeParity.toNat_pos, zero_mul, pow_zero, one_mul, Int.cast_mul,
      Int.cast_ofNat, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact hpow.symm
  · simp only [domCoeff_conj, EdgeParity.toNat_conj, one_mul, Int.cast_neg, Int.cast_ofNat]
    rw [mul_assoc, hpow, pow_add, pow_one]
    have hsq : (-1 : ℝ) ^ σ * (-1 : ℝ) ^ σ = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-2 : ℝ) = (-1 : ℝ) * (2 * 1) := by ring
      _ = (-1 : ℝ) * (2 * ((-1 : ℝ) ^ σ * (-1 : ℝ) ^ σ)) := by rw [hsq]
      _ = (-1 : ℝ) * (-1 : ℝ) ^ σ * (2 * (-1 : ℝ) ^ σ) := by ring

end Papers.arxiv_2511_07838
