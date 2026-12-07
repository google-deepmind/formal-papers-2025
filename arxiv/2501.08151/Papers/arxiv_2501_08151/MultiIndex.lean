module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.FeynmanDiagram
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Indices, Counting Map, Symmetry Factors, and the Lifting Map `P`

Combinatorial correspondence between Feynman diagrams (`\mathbf{F}`) and populated multi-indices
(`\mathbf{M}`), their forest algebras (`\langle \mathcal{M} \rangle`), symmetry factors
(`S_\mathbf{M}`, `\hat{S}_\mathbf{M}`), inner products, and the adjoint lifting map
`\mathcal{P}`, following Bruned and Hou (`arXiv:2501.08151v3`, Sections 3.1 and 4.1).

## Main declarations

- `RawMultiIndex`, `countingMapRaw`, `IsPopulatedMultiIndex`, `MultiIndex`, `countingMap`:
  multi-indices `z^\beta` and the counting map `\Phi : \mathbf{F} \to \mathbf{M}` (`eq:Phi_map`).
- `multiNorm`, `multiEdgeSum`, `fiberFinset`: vertex count, total arity, and finiteness of
  `\Phi`-fibers.
- `multiDegRaw`, `multiDeg`, `IsNegDegMultiIndex`, `diagramDeg_eq_multiDeg`: degree of
  multi-indices and agreement `\deg \Gamma = \deg \Phi(\Gamma)` (`eq:deg`).
- `MultiIndexForest`, `MultiIndexSpan`, `MultiIndexForestAlg`, `forestCountingMap`,
  `countingMapAlg`: forest algebras and multiplicative extension of `\Phi`.
- `rawSymmFactorM`, `rawHatSymmFactorM`, `symmFactorM`, `hatSymmFactorM`, `forestSymmFactorM`:
  symmetry factors (`eq:SF_multiindices`, `symmetry_factor_2`, `\hat{S}_\mathbf{M}`) and
  multiplicativity of `\hat{S}_\mathbf{M} / S_\mathbf{M}`.
- `rawInnerM`, `innerM`, `forestInnerM`, `tensorInnerM`: symmetry-factor inner products and
  non-degeneracy (`eq:inner_multiindices`).
- `mapP`, `mapPLin`, `mapPAlg`, `mapPAlg_forestMonomialM`, `prop_injective_P`,
  `mapPAlg_injective`, `prop_adjoint_P_Phi`, `forestInnerM_countingMapAlg`,
  `tensorInnerM_map_countingMapAlg`: lifting map `\mathcal{P}` (`def:map_P`), exact forest formula,
  injectivity (`prop:injective_P`), and `\Phi`–`\mathcal{P}` adjointness (`prop:adjoint_P_Phi`).

## Source correspondence

- Multi-indices and counting map (`def:multi_indices`, `eq:Phi_map`, L1939–1967)
- Multi-index norm, symmetry factors, and inner products (`eq:SF_multiindices`,
  `symmetry_factor_2`, `eq:inner_multiindices`, L1970–1997; `\hat{S}_\mathbf{M}`, L2870)
- Lifting map `\mathcal{P}`, injectivity, and adjointness (`def:map_P`, `prop:injective_P`,
  `prop:adjoint_P_Phi`, L1998–2030; forest extension, L2297–2304)
- Multi-index degree (`eq:deg`, L2033–2043)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

/-! ### Raw Multi-Indices, Counting Map, and Populated Multi-Indices -/

@[expose] public section

/-- A raw multi-index `\beta : \mathbb{N} \to_0 \mathbb{N}`, encoding the monomial
`z^\beta = \prod_k z_k^{\beta(k)}` in `MvPolynomial ℕ ℝ` (`def:multi_indices`). -/
abbrev RawMultiIndex := ℕ →₀ ℕ

end

public section

/-- The counting map `\Phi` on a concrete Feynman diagram: records the multiplicity of each vertex
arity (`eq:Phi_map`). -/
noncomputable def ConcreteDiagram.countingMapRaw (Γ : ConcreteDiagram) : RawMultiIndex :=
  ∑ v : Fin Γ.nv, Finsupp.single (Γ.arity v) 1

/-- Unfolding lemma for `ConcreteDiagram.countingMapRaw`. -/
theorem ConcreteDiagram.countingMapRaw_def (Γ : ConcreteDiagram) :
    Γ.countingMapRaw = ∑ v : Fin Γ.nv, Finsupp.single (Γ.arity v) 1 := by rfl

/-- Graph isomorphisms preserve the raw counting map. -/
theorem DiagramIso.countingMapRaw_eq {Γ₁ Γ₂ : ConcreteDiagram} (φ : DiagramIso Γ₁ Γ₂) :
    Γ₁.countingMapRaw = Γ₂.countingMapRaw := by
  simp only [ConcreteDiagram.countingMapRaw_def]
  exact Fintype.sum_equiv (DiagramIso.vEquiv φ) _ _ fun v ↦ by
    rw [DiagramIso.arity_map φ v]

/-- The raw counting map `\Phi : \mathbf{F} \to (\mathbb{N} \to_0 \mathbb{N})` (`eq:Phi_map`). -/
noncomputable def countingMapRaw : FeynmanDiagram → RawMultiIndex :=
  FeynmanDiagram.lift ConcreteDiagram.countingMapRaw fun _ _ ⟨φ⟩ ↦ DiagramIso.countingMapRaw_eq φ

@[simp]
theorem countingMapRaw_mk (Γ : ConcreteDiagram) :
    countingMapRaw Γ.toFeynmanDiagram = Γ.countingMapRaw := by
  simp [countingMapRaw]

/-- The norm `|z^\beta| = \sum_k \beta(k)` of a raw multi-index (L1972). -/
def multiNorm (β : RawMultiIndex) : ℕ :=
  β.sum fun _ c ↦ c

/-- Unfolding lemma for `multiNorm`. -/
theorem multiNorm_def (β : RawMultiIndex) : multiNorm β = β.sum fun _ c ↦ c := by rfl

@[simp]
theorem multiNorm_zero : multiNorm 0 = 0 := by
  simp [multiNorm]

@[simp]
theorem multiNorm_single (k c : ℕ) : multiNorm (Finsupp.single k c) = c := by
  simp [multiNorm]

@[simp]
theorem multiNorm_add (β₁ β₂ : RawMultiIndex) :
    multiNorm (β₁ + β₂) = multiNorm β₁ + multiNorm β₂ := by
  simp only [multiNorm]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Additivity of `multiNorm` over finite sums. -/
theorem multiNorm_sum {ι : Type*} (s : Finset ι) (f : ι → RawMultiIndex) :
    multiNorm (∑ i ∈ s, f i) = ∑ i ∈ s, multiNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Monotonicity of `multiNorm`. -/
theorem multiNorm_mono {β₁ β₂ : RawMultiIndex} (h : β₁ ≤ β₂) :
    multiNorm β₁ ≤ multiNorm β₂ := by
  have hadd : β₁ + (β₂ - β₁) = β₂ := add_tsub_cancel_of_le h
  rw [← hadd, multiNorm_add]
  exact Nat.le_add_right _ _

/-- A raw multi-index has norm `0` if and only if it is `0`. -/
theorem multiNorm_eq_zero_iff (β : RawMultiIndex) : multiNorm β = 0 ↔ β = 0 := by
  constructor
  · intro h
    ext k
    rw [Finsupp.zero_apply]
    by_contra hk
    have hmem : k ∈ β.support := Finsupp.mem_support_iff.mpr hk
    have hle : β k ≤ multiNorm β :=
      Finset.single_le_sum (f := fun i ↦ β i) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  · rintro rfl; simp

/-- Total half-edge count `\sum_k k \beta(k)` of a raw multi-index. -/
def multiEdgeSum (β : RawMultiIndex) : ℕ :=
  β.sum fun k c ↦ k * c

/-- Unfolding lemma for `multiEdgeSum`. -/
theorem multiEdgeSum_def (β : RawMultiIndex) : multiEdgeSum β = β.sum fun k c ↦ k * c := by rfl

@[simp]
theorem multiEdgeSum_zero : multiEdgeSum 0 = 0 := by
  simp [multiEdgeSum]

@[simp]
theorem multiEdgeSum_single (k c : ℕ) : multiEdgeSum (Finsupp.single k c) = k * c := by
  simp [multiEdgeSum]

@[simp]
theorem multiEdgeSum_add (β₁ β₂ : RawMultiIndex) :
    multiEdgeSum (β₁ + β₂) = multiEdgeSum β₁ + multiEdgeSum β₂ := by
  simp only [multiEdgeSum]
  exact Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)

/-- Additivity of `multiEdgeSum` over finite sums. -/
theorem multiEdgeSum_sum {ι : Type*} (s : Finset ι) (f : ι → RawMultiIndex) :
    multiEdgeSum (∑ i ∈ s, f i) = ∑ i ∈ s, multiEdgeSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Monotonicity of `multiEdgeSum`. -/
theorem multiEdgeSum_mono {β₁ β₂ : RawMultiIndex} (h : β₁ ≤ β₂) :
    multiEdgeSum β₁ ≤ multiEdgeSum β₂ := by
  have hadd : β₁ + (β₂ - β₁) = β₂ := add_tsub_cancel_of_le h
  rw [← hadd, multiEdgeSum_add]
  exact Nat.le_add_right _ _

/-- The norm of `\Phi(\Gamma)` equals the number of vertices of `\Gamma`. -/
theorem multiNorm_countingMapRaw (Γ : FeynmanDiagram) :
    multiNorm (countingMapRaw Γ) = Γ.numVertices := by
  refine FeynmanDiagram.ind (p := fun Γ ↦ multiNorm (countingMapRaw Γ) = Γ.numVertices)
    (fun G ↦ ?_) Γ
  rw [countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def, FeynmanDiagram.numVertices_mk,
    multiNorm_sum]
  simp

/-- The total arity `\sum_k k \Phi(\Gamma)(k)` equals `2 * |\mathcal{E}(\Gamma)|`. -/
theorem multiEdgeSum_countingMapRaw (Γ : FeynmanDiagram) :
    multiEdgeSum (countingMapRaw Γ) = 2 * Γ.numEdges := by
  refine FeynmanDiagram.ind (p := fun Γ ↦ multiEdgeSum (countingMapRaw Γ) = 2 * Γ.numEdges)
    (fun G ↦ ?_) Γ
  rw [countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def, FeynmanDiagram.numEdges_mk,
    multiEdgeSum_sum]
  simpa using G.sum_arity_eq_two_mul_ne

/-- No vertex of a vacuum Feynman diagram has arity `0`. -/
theorem countingMapRaw_apply_zero (Γ : FeynmanDiagram) : countingMapRaw Γ 0 = 0 := by
  refine FeynmanDiagram.ind (p := fun Γ ↦ countingMapRaw Γ 0 = 0) (fun G ↦ ?_) Γ
  rw [countingMapRaw_mk, ConcreteDiagram.countingMapRaw_def]
  change (Finsupp.applyAddHom (0 : ℕ)) (∑ v : Fin G.nv, Finsupp.single (G.arity v) 1) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hne : G.arity v ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (G.one_le_arity v))
  exact Finsupp.single_eq_of_ne hne.symm

/-- Every diagram's multi-index has norm at least `2`. -/
theorem two_le_multiNorm_countingMapRaw (Γ : FeynmanDiagram) :
    2 ≤ multiNorm (countingMapRaw Γ) := by
  rw [multiNorm_countingMapRaw]
  exact Γ.two_le_numVertices

/-- Every diagram's multi-index has positive total arity. -/
theorem multiEdgeSum_countingMapRaw_pos (Γ : FeynmanDiagram) :
    0 < multiEdgeSum (countingMapRaw Γ) := by
  rw [multiEdgeSum_countingMapRaw]
  have := Γ.numEdges_pos
  omega

/-- A raw multi-index is populated (`\in \mathbf{M}`) iff it lies in the image of `\Phi` (L1948). -/
def IsPopulatedMultiIndex (β : RawMultiIndex) : Prop :=
  ∃ Γ : FeynmanDiagram, countingMapRaw Γ = β

@[simp]
theorem isPopulatedMultiIndex_iff (β : RawMultiIndex) :
    IsPopulatedMultiIndex β ↔ ∃ Γ : FeynmanDiagram, countingMapRaw Γ = β := by rfl

end

@[expose] public section

/-- The set `\mathbf{M}` of populated multi-indices (L1948). -/
abbrev MultiIndex := { β : RawMultiIndex // IsPopulatedMultiIndex β }

end

public section

/-- Every populated multi-index has norm at least `2`. -/
theorem MultiIndex.two_le_multiNorm (β : MultiIndex) : 2 ≤ multiNorm β.1 := by
  obtain ⟨Γ, hΓ⟩ := β.2
  rw [← hΓ]
  exact two_le_multiNorm_countingMapRaw Γ

/-- Every populated multi-index vanishes at arity `0`. -/
theorem MultiIndex.apply_zero (β : MultiIndex) : β.1 0 = 0 := by
  obtain ⟨Γ, hΓ⟩ := β.2
  rw [← hΓ]
  exact countingMapRaw_apply_zero Γ

/-- Every populated multi-index is nonzero. -/
theorem MultiIndex.ne_zero (β : MultiIndex) : β.1 ≠ 0 := by
  intro h
  have := β.two_le_multiNorm
  rw [h, multiNorm_zero] at this
  omega

/-- Every populated multi-index has positive total arity. -/
theorem MultiIndex.multiEdgeSum_pos (β : MultiIndex) : 0 < multiEdgeSum β.1 := by
  obtain ⟨Γ, hΓ⟩ := β.2
  rw [← hΓ]
  exact multiEdgeSum_countingMapRaw_pos Γ

/-- The counting map `\Phi : \mathbf{F} \to \mathbf{M}` (`eq:Phi_map`). -/
noncomputable def countingMap (Γ : FeynmanDiagram) : MultiIndex :=
  ⟨countingMapRaw Γ, ⟨Γ, rfl⟩⟩

@[simp]
theorem countingMap_val (Γ : FeynmanDiagram) : (countingMap Γ).1 = countingMapRaw Γ := by rfl

/-! ### Finiteness of Fibers and Bounded Multi-Index Sets -/

/-- Only finitely many isomorphism classes of Feynman diagrams have fixed vertex and edge counts. -/
theorem finite_feynmanDiagram_of_numVertices_numEdges (nv ne : ℕ) :
    Set.Finite { Γ : FeynmanDiagram | Γ.numVertices = nv ∧ Γ.numEdges = ne } := by
  let S := { Γ : FeynmanDiagram // Γ.numVertices = nv ∧ Γ.numEdges = ne }
  let enc : S → (Fin ne → Fin nv → Fin nv → Prop) := fun x e u v ↦
    let G := x.1.out
    have hG : G.toFeynmanDiagram = x.1 := x.1.out_eq
    have hnv : G.nv = nv := by rw [← FeynmanDiagram.numVertices_mk, hG]; exact x.2.1
    have hne : G.ne = ne := by rw [← FeynmanDiagram.numEdges_mk, hG]; exact x.2.2
    G.graph.IsLink (e.cast hne.symm) (u.cast hnv.symm) (v.cast hnv.symm)
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    set G₁ := x.1.out
    set G₂ := y.1.out
    have hG₁ : G₁.toFeynmanDiagram = x.1 := x.1.out_eq
    have hG₂ : G₂.toFeynmanDiagram = y.1 := y.1.out_eq
    have hnv₁ : G₁.nv = nv := by rw [← FeynmanDiagram.numVertices_mk, hG₁]; exact x.2.1
    have hne₁ : G₁.ne = ne := by rw [← FeynmanDiagram.numEdges_mk, hG₁]; exact x.2.2
    have hnv₂ : G₂.nv = nv := by rw [← FeynmanDiagram.numVertices_mk, hG₂]; exact y.2.1
    have hne₂ : G₂.ne = ne := by rw [← FeynmanDiagram.numEdges_mk, hG₂]; exact y.2.2
    have hiso : DiagramIso G₁ G₂ :=
      DiagramIso.mkFin (finCongr (hnv₁.trans hnv₂.symm)) (finCongr (hne₁.trans hne₂.symm))
        fun e u v ↦ by
          have h := congrFun (congrFun (congrFun hxy (e.cast hne₁)) (u.cast hnv₁)) (v.cast hnv₁)
          exact propext_iff.mp (by simpa [enc, G₁, G₂] using h)
    rw [← hG₁, ← hG₂, ConcreteDiagram.toFeynmanDiagram_eq_iff]
    exact ⟨hiso⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective enc henc_inj)

/-- Every fiber `\{\Gamma \in \mathbf{F} : \Phi(\Gamma) = z^\beta\}` is finite. -/
theorem finite_countingMap_fiber (β : MultiIndex) :
    Set.Finite { Γ : FeynmanDiagram | countingMap Γ = β } := by
  refine (finite_feynmanDiagram_of_numVertices_numEdges (multiNorm β.1)
    (multiEdgeSum β.1 / 2)).subset fun Γ hΓ ↦ ?_
  have hraw : countingMapRaw Γ = β.1 := congrArg Subtype.val hΓ
  refine ⟨?_, ?_⟩
  · rw [← multiNorm_countingMapRaw, hraw]
  · have he := multiEdgeSum_countingMapRaw Γ
    rw [hraw] at he
    omega

/-- Finite fiber `\{\Gamma \in \mathbf{F} : \Phi(\Gamma) = z^\beta\}` as a `Finset`. -/
noncomputable def fiberFinset (β : MultiIndex) : Finset FeynmanDiagram :=
  (finite_countingMap_fiber β).toFinset

@[simp]
theorem mem_fiberFinset {β : MultiIndex} {Γ : FeynmanDiagram} :
    Γ ∈ fiberFinset β ↔ countingMap Γ = β := by
  simp [fiberFinset]

/-- Every populated multi-index has a nonempty fiber in `\mathbf{F}`. -/
theorem fiberFinset_nonempty (β : MultiIndex) : (fiberFinset β).Nonempty := by
  obtain ⟨Γ, hΓ⟩ := β.2
  exact ⟨Γ, mem_fiberFinset.mpr (Subtype.ext hΓ)⟩

/-- Only finitely many raw multi-indices have bounded norm and bounded total arity. -/
theorem finite_rawMultiIndex_le (N E : ℕ) :
    Set.Finite { β : RawMultiIndex | multiNorm β ≤ N ∧ multiEdgeSum β ≤ E } := by
  let S := { β : RawMultiIndex // multiNorm β ≤ N ∧ multiEdgeSum β ≤ E }
  let enc : S → (Fin (E + 1) → Fin (N + 1)) := fun x k ↦
    ⟨x.1 k.1, Nat.lt_succ_of_le (by
      by_cases hk : x.1 k.1 = 0
      · omega
      · have hmem : k.1 ∈ x.1.support := Finsupp.mem_support_iff.mpr hk
        exact le_trans (Finset.single_le_sum (f := fun i ↦ x.1 i) (fun _ _ ↦ Nat.zero_le _) hmem)
          x.2.1)⟩
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    ext k
    by_cases hk : k ≤ E
    · have := congrArg Fin.val (congrFun hxy ⟨k, Nat.lt_succ_of_le hk⟩)
      simpa [enc] using this
    · have hzero : ∀ z : S, z.1 k = 0 := by
        intro z
        by_contra hzk
        have hmem : k ∈ z.1.support := Finsupp.mem_support_iff.mpr hzk
        have hle : k * z.1 k ≤ multiEdgeSum z.1 :=
          Finset.single_le_sum (f := fun i ↦ i * z.1 i) (fun _ _ ↦ Nat.zero_le _) hmem
        have hpos : 1 ≤ z.1 k := Nat.one_le_iff_ne_zero.mpr hzk
        have hkE : k ≤ E := le_trans (Nat.le_mul_of_pos_right k hpos) (le_trans hle z.2.2)
        exact hk hkE
      rw [hzero x, hzero y]
  exact Set.finite_coe_iff.mp (Finite.of_injective enc henc_inj)

/-- Only finitely many populated multi-indices have bounded norm and bounded total arity. -/
theorem finite_multiIndex_le (N E : ℕ) :
    Set.Finite { β : MultiIndex | multiNorm β.1 ≤ N ∧ multiEdgeSum β.1 ≤ E } :=
  (finite_rawMultiIndex_le N E).preimage (fun _ _ _ _ h ↦ Subtype.ext h)

/-! ### Degree of Multi-Indices (`eq:deg`) -/

/-- Degree of a raw multi-index:
`\deg z^\beta = \frac{\ell}{2} \sum_k k \beta(k) + d (|z^\beta| - 1)` (L2037). -/
noncomputable def multiDegRaw (d : ℕ) (ℓ : ℝ) (β : RawMultiIndex) : ℝ :=
  (ℓ / 2) * (multiEdgeSum β : ℝ) + (d : ℝ) * ((multiNorm β - 1 : ℕ) : ℝ)

/-- Unfolding lemma for `multiDegRaw`. -/
theorem multiDegRaw_def (d : ℕ) (ℓ : ℝ) (β : RawMultiIndex) :
    multiDegRaw d ℓ β =
      (ℓ / 2) * (multiEdgeSum β : ℝ) + (d : ℝ) * ((multiNorm β - 1 : ℕ) : ℝ) := by rfl

/-- Degree of a populated multi-index `z^\beta \in \mathbf{M}` (L2037). -/
noncomputable def multiDeg (d : ℕ) (ℓ : ℝ) (β : MultiIndex) : ℝ :=
  multiDegRaw d ℓ β.1

/-- Unfolding lemma for `multiDeg`. -/
theorem multiDeg_def (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    multiDeg d ℓ β =
      (ℓ / 2) * (multiEdgeSum β.1 : ℝ) + (d : ℝ) * ((multiNorm β.1 - 1 : ℕ) : ℝ) := by rfl

/-- Predicate characterizing divergent (non-positive degree) multi-indices
`\mathbf{M}_-` (L2043). -/
def IsNegDegMultiIndex (d : ℕ) (ℓ : ℝ) (β : MultiIndex) : Prop :=
  multiDeg d ℓ β ≤ 0

@[simp]
theorem isNegDegMultiIndex_iff (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    IsNegDegMultiIndex d ℓ β ↔ multiDeg d ℓ β ≤ 0 := by rfl

/-- Agreement of Feynman diagram and multi-index degrees: `\deg \Gamma = \deg \Phi(\Gamma)`
(`eq:deg`, L2041). -/
theorem diagramDeg_eq_multiDeg (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    diagramDeg d ℓ Γ = multiDeg d ℓ (countingMap Γ) := by
  rw [diagramDeg_def, multiDeg_def, countingMap_val, multiEdgeSum_countingMapRaw,
    multiNorm_countingMapRaw]
  push_cast
  ring

/-- A Feynman diagram has non-positive degree iff its multi-index does. -/
theorem isNegDegDiagram_iff_multiIndex (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    IsNegDegDiagram d ℓ Γ ↔ IsNegDegMultiIndex d ℓ (countingMap Γ) := by
  simp only [isNegDegDiagram_iff, isNegDegMultiIndex_iff, diagramDeg_eq_multiDeg]

/-! ### Forests of Multi-Indices, Forest Algebra, and Counting Map Extension -/

end

@[expose] public section

/-- A forest of populated multi-indices (`\mathcal{M}`), represented as `MultiIndex →₀ ℕ`. -/
abbrev MultiIndexForest := MultiIndex →₀ ℕ

/-- The linear span `\langle \mathbf{M} \rangle` of populated multi-indices over `ℝ`. -/
abbrev MultiIndexSpan := MultiIndex →₀ ℝ

/-- The commutative symmetric algebra `\langle \mathcal{M} \rangle` of forests of multi-indices
over `ℝ` (L1958). -/
abbrev MultiIndexForestAlg := MvPolynomial MultiIndex ℝ

end

public section

/-- Basis monomial in `MultiIndexForestAlg` corresponding to a forest `M \in \mathcal{M}`. -/
noncomputable def forestMonomialM (M : MultiIndexForest) : MultiIndexForestAlg :=
  MvPolynomial.monomial M (1 : ℝ)

/-- Unfolding lemma for `forestMonomialM`. -/
theorem forestMonomialM_def (M : MultiIndexForest) :
    forestMonomialM M = MvPolynomial.monomial M (1 : ℝ) := by rfl

@[simp]
theorem forestMonomialM_zero : forestMonomialM 0 = 1 := by
  simp [forestMonomialM, MvPolynomial.monomial_zero']

@[simp]
theorem forestMonomialM_single_one (β : MultiIndex) :
    forestMonomialM (Finsupp.single β 1) = MvPolynomial.X β := by
  simp [forestMonomialM, MvPolynomial.X]

@[simp]
theorem forestMonomialM_add (M₁ M₂ : MultiIndexForest) :
    forestMonomialM (M₁ + M₂) = forestMonomialM M₁ * forestMonomialM M₂ := by
  simp [forestMonomialM]

/-- The norm of a forest of multi-indices `|\tilde{\prod}_i z^{\beta_i}| = \sum_i |z^{\beta_i}|`
(L1981). -/
def forestMultiNorm (M : MultiIndexForest) : ℕ :=
  M.sum fun β c ↦ c * multiNorm β.1

/-- Unfolding lemma for `forestMultiNorm`. -/
theorem forestMultiNorm_def (M : MultiIndexForest) :
    forestMultiNorm M = M.sum fun β c ↦ c * multiNorm β.1 := by rfl

@[simp]
theorem forestMultiNorm_zero : forestMultiNorm 0 = 0 := by
  simp [forestMultiNorm]

@[simp]
theorem forestMultiNorm_single (β : MultiIndex) (c : ℕ) :
    forestMultiNorm (Finsupp.single β c) = c * multiNorm β.1 := by
  simp [forestMultiNorm]

@[simp]
theorem forestMultiNorm_add (M₁ M₂ : MultiIndexForest) :
    forestMultiNorm (M₁ + M₂) = forestMultiNorm M₁ + forestMultiNorm M₂ := by
  simp only [forestMultiNorm]
  exact Finsupp.sum_add_index' (fun _ ↦ Nat.zero_mul _) (fun _ _ _ ↦ Nat.add_mul _ _ _)

/-- Non-empty forests of non-positive degree multi-indices (`\mathcal{M}_-`, L2043). -/
def IsNegDegMultiForest (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) : Prop :=
  M ≠ 0 ∧ ∀ β ∈ M.support, IsNegDegMultiIndex d ℓ β

@[simp]
theorem isNegDegMultiForest_iff (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) :
    IsNegDegMultiForest d ℓ M ↔ M ≠ 0 ∧ ∀ β ∈ M.support, IsNegDegMultiIndex d ℓ β := by rfl

/-- Forests (possibly empty) of non-positive degree multi-indices
(`\mathcal{M}_- \cup \{\emptyset_\mathbf{M}\}`). -/
def IsNegDegMultiForestOrEmpty (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) : Prop :=
  ∀ β ∈ M.support, IsNegDegMultiIndex d ℓ β

@[simp]
theorem isNegDegMultiForestOrEmpty_iff (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) :
    IsNegDegMultiForestOrEmpty d ℓ M ↔ ∀ β ∈ M.support, IsNegDegMultiIndex d ℓ β := by rfl

/-- Multiplicative extension `\Phi : \mathcal{F} \to \mathcal{M}` of the counting map to forests
(L1966). -/
noncomputable def forestCountingMap : DiagramForest →+ MultiIndexForest :=
  Finsupp.mapDomain.addMonoidHom countingMap

@[simp]
theorem forestCountingMap_single (Γ : FeynmanDiagram) (n : ℕ) :
    forestCountingMap (Finsupp.single Γ n) = Finsupp.single (countingMap Γ) n := by
  simp [forestCountingMap]

/-- Entry of `forestCountingMap F` at `β` equals the sum of multiplicities of diagrams in the
fiber of `β`. -/
theorem forestCountingMap_apply (F : DiagramForest) (β : MultiIndex) :
    forestCountingMap F β = ∑ Γ ∈ fiberFinset β, F Γ := by
  classical
  simp only [forestCountingMap, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain,
    Finsupp.sum]
  change (Finsupp.applyAddHom β) (∑ x ∈ F.support, Finsupp.single (countingMap x) (F x)) =
    ∑ Γ ∈ fiberFinset β, F Γ
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]
  have h1 : (∑ Γ ∈ F.support, if countingMap Γ = β then F Γ else 0) =
      ∑ Γ ∈ F.support ∪ fiberFinset β, if countingMap Γ = β then F Γ else 0 := by
    refine Finset.sum_subset Finset.subset_union_left fun Γ _ hΓ ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hΓ]
  have h2 : (∑ Γ ∈ fiberFinset β, F Γ) =
      ∑ Γ ∈ F.support ∪ fiberFinset β, if countingMap Γ = β then F Γ else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Γ
    simp only [Finset.mem_filter, Finset.mem_union, mem_fiberFinset]
    tauto
  rw [h1, h2]

/-- `forestCountingMap F = 0` iff `F = 0`. -/
theorem forestCountingMap_eq_zero_iff (F : DiagramForest) :
    forestCountingMap F = 0 ↔ F = 0 := by
  constructor
  · intro h
    ext Γ
    have hβ := congrArg (fun M : MultiIndexForest ↦ M (countingMap Γ)) h
    rw [forestCountingMap_apply, Finsupp.zero_apply, Finset.sum_eq_zero_iff] at hβ
    exact hβ Γ (mem_fiberFinset.mpr rfl)
  · rintro rfl; simp

/-- Support membership under `forestCountingMap`. -/
theorem mem_support_forestCountingMap {F : DiagramForest} {β : MultiIndex} :
    β ∈ (forestCountingMap F).support ↔ ∃ Γ ∈ F.support, countingMap Γ = β := by
  classical
  rw [Finsupp.mem_support_iff, forestCountingMap_apply, ne_eq, Finset.sum_eq_zero_iff]
  push Not
  simp only [mem_fiberFinset, Finsupp.mem_support_iff, ne_eq]
  tauto

/-- A diagram forest belongs to `\mathcal{F}_-` iff its image under `\Phi` belongs to
`\mathcal{M}_-`. -/
theorem isNegDegForest_iff_forestCountingMap (d : ℕ) (ℓ : ℝ) (F : DiagramForest) :
    IsNegDegForest d ℓ F ↔ IsNegDegMultiForest d ℓ (forestCountingMap F) := by
  simp only [isNegDegForest_iff, isNegDegMultiForest_iff, ne_eq, forestCountingMap_eq_zero_iff,
    mem_support_forestCountingMap]
  constructor
  · rintro ⟨hF, hdeg⟩
    refine ⟨hF, fun β ⟨Γ, hΓ, hEq⟩ ↦ ?_⟩
    rw [← hEq, ← isNegDegDiagram_iff_multiIndex]
    exact hdeg Γ hΓ
  · rintro ⟨hF, hdeg⟩
    refine ⟨hF, fun Γ hΓ ↦ ?_⟩
    rw [isNegDegDiagram_iff_multiIndex]
    exact hdeg (countingMap Γ) ⟨Γ, hΓ, rfl⟩

/-- Algebra homomorphism `\Phi : \langle \mathcal{F} \rangle \to \langle \mathcal{M} \rangle`. -/
noncomputable def countingMapAlg : DiagramForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval fun Γ ↦ MvPolynomial.X (countingMap Γ)

@[simp]
theorem countingMapAlg_X (Γ : FeynmanDiagram) :
    countingMapAlg (MvPolynomial.X Γ) = MvPolynomial.X (countingMap Γ) := by
  simp [countingMapAlg]

/-- `countingMapAlg` maps basis forest monomials via `forestCountingMap`. -/
theorem countingMapAlg_forestMonomialF (F : DiagramForest) :
    countingMapAlg (forestMonomialF F) = forestMonomialM (forestCountingMap F) := by
  classical
  rw [forestMonomialF_def, MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul]
  rw [Finsupp.prod, map_prod]
  simp only [map_pow, countingMapAlg_X]
  rw [forestMonomialM_def, MvPolynomial.monomial_eq, map_one, one_mul]
  have hM : forestCountingMap F = ∑ Γ ∈ F.support, Finsupp.single (countingMap Γ) (F Γ) := by
    have hF : F = ∑ Γ ∈ F.support, Finsupp.single Γ (F Γ) := (Finsupp.sum_single F).symm
    conv_lhs => rw [hF]
    rw [map_sum]
    refine Finset.sum_congr rfl fun Γ _ ↦ forestCountingMap_single Γ (F Γ)
  have hprod : ∀ G : MultiIndexForest,
      (G.prod fun β n ↦ (MvPolynomial.X β : MultiIndexForestAlg) ^ n) =
        MvPolynomial.monomial G (1 : ℝ) := by
    intro G
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
  rw [hprod, hM]
  induction F.support using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert Γ s hΓ ih =>
    rw [Finset.prod_insert hΓ, Finset.sum_insert hΓ, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-! ### Symmetry Factors (`eq:SF_multiindices`, `symmetry_factor_2`, `\hat{S}_M`) -/

/-- Symmetry factor `S_\mathbf{M}(z^\beta) = \prod_k \beta(k)! (k!)^{\beta(k)}` on raw
multi-indices (`eq:SF_multiindices`, L1976). -/
def rawSymmFactorM (β : RawMultiIndex) : ℕ :=
  ∏ k ∈ β.support, (β k).factorial * (k.factorial) ^ (β k)

/-- Unfolding lemma for `rawSymmFactorM`. -/
theorem rawSymmFactorM_def (β : RawMultiIndex) :
    rawSymmFactorM β = ∏ k ∈ β.support, (β k).factorial * (k.factorial) ^ (β k) := by rfl

@[simp]
theorem rawSymmFactorM_zero : rawSymmFactorM 0 = 1 := by
  simp [rawSymmFactorM]

@[simp]
theorem rawSymmFactorM_single (k c : ℕ) :
    rawSymmFactorM (Finsupp.single k c) = c.factorial * (k.factorial) ^ c := by
  by_cases hc : c = 0
  · subst hc; simp [rawSymmFactorM]
  · simp [rawSymmFactorM, Finsupp.support_single, hc]

/-- `rawSymmFactorM` is strictly positive. -/
theorem rawSymmFactorM_pos (β : RawMultiIndex) : 0 < rawSymmFactorM β := by
  rw [rawSymmFactorM_def]
  exact Finset.prod_pos fun k _ ↦
    Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.factorial_pos _))

/-- Vertex-permutation factor `\hat{S}_\mathbf{M}(z^\beta) = \prod_k \beta(k)!` (L2870). -/
def rawHatSymmFactorM (β : RawMultiIndex) : ℕ :=
  ∏ k ∈ β.support, (β k).factorial

/-- Unfolding lemma for `rawHatSymmFactorM`. -/
theorem rawHatSymmFactorM_def (β : RawMultiIndex) :
    rawHatSymmFactorM β = ∏ k ∈ β.support, (β k).factorial := by rfl

@[simp]
theorem rawHatSymmFactorM_zero : rawHatSymmFactorM 0 = 1 := by
  simp [rawHatSymmFactorM]

@[simp]
theorem rawHatSymmFactorM_single (k c : ℕ) :
    rawHatSymmFactorM (Finsupp.single k c) = c.factorial := by
  by_cases hc : c = 0
  · subst hc; simp [rawHatSymmFactorM]
  · simp [rawHatSymmFactorM, Finsupp.support_single, hc]

/-- `rawHatSymmFactorM` is strictly positive. -/
theorem rawHatSymmFactorM_pos (β : RawMultiIndex) : 0 < rawHatSymmFactorM β := by
  rw [rawHatSymmFactorM_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Factorization `S_\mathbf{M}(z^\beta) = \hat{S}_\mathbf{M}(z^\beta) \prod_k (k!)^{\beta(k)}`. -/
theorem rawSymmFactorM_eq_hat_mul (β : RawMultiIndex) :
    rawSymmFactorM β = rawHatSymmFactorM β * ∏ k ∈ β.support, (k.factorial) ^ (β k) := by
  rw [rawSymmFactorM_def, rawHatSymmFactorM_def, Finset.prod_mul_distrib]

/-- The half-edge permutation factor `\prod_k (k!)^{\beta(k)}` is multiplicative in `\beta`. -/
theorem prod_factorial_pow_add (β₁ β₂ : RawMultiIndex) :
    (∏ k ∈ (β₁ + β₂).support, (k.factorial) ^ ((β₁ + β₂) k)) =
      (∏ k ∈ β₁.support, (k.factorial) ^ (β₁ k)) *
        (∏ k ∈ β₂.support, (k.factorial) ^ (β₂ k)) := by
  classical
  have h1 : (∏ k ∈ (β₁ + β₂).support, (k.factorial) ^ ((β₁ + β₂) k)) =
      ∏ k ∈ β₁.support ∪ β₂.support, (k.factorial) ^ (β₁ k + β₂ k) := by
    refine Finset.prod_subset Finsupp.support_add fun k _ hk ↦ ?_
    have h0 : (β₁ + β₂) k = 0 := Finsupp.notMem_support_iff.mp hk
    simp only [Finsupp.add_apply] at h0 ⊢
    rw [h0, pow_zero]
  have h2 : (∏ k ∈ β₁.support, (k.factorial) ^ (β₁ k)) =
      ∏ k ∈ β₁.support ∪ β₂.support, (k.factorial) ^ (β₁ k) := by
    refine Finset.prod_subset Finset.subset_union_left fun k _ hk ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
  have h3 : (∏ k ∈ β₂.support, (k.factorial) ^ (β₂ k)) =
      ∏ k ∈ β₁.support ∪ β₂.support, (k.factorial) ^ (β₂ k) := by
    refine Finset.prod_subset Finset.subset_union_right fun k _ hk ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
  rw [h1, h2, h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ pow_add _ _ _

/-- Multiplicativity of `\hat{S}_\mathbf{M} / S_\mathbf{M}` (used in `prop:exponential`,
L2919). -/
theorem rawHatSymmFactorM_div_rawSymmFactorM_add (β₁ β₂ : RawMultiIndex) :
    (rawHatSymmFactorM (β₁ + β₂) : ℝ) / (rawSymmFactorM (β₁ + β₂) : ℝ) =
      ((rawHatSymmFactorM β₁ : ℝ) / (rawSymmFactorM β₁ : ℝ)) *
        ((rawHatSymmFactorM β₂ : ℝ) / (rawSymmFactorM β₂ : ℝ)) := by
  have hfac : ∀ β : RawMultiIndex,
      (rawHatSymmFactorM β : ℝ) / (rawSymmFactorM β : ℝ) =
        ((∏ k ∈ β.support, (k.factorial) ^ (β k) : ℕ) : ℝ)⁻¹ := by
    intro β
    rw [rawSymmFactorM_eq_hat_mul β, Nat.cast_mul]
    have hhat : (rawHatSymmFactorM β : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (rawHatSymmFactorM_pos β).ne'
    rw [div_mul_eq_div_div, div_self hhat, one_div]
  rw [hfac (β₁ + β₂), hfac β₁, hfac β₂, prod_factorial_pow_add, Nat.cast_mul, mul_inv]

/-- Reciprocal multiplicativity of `S_\mathbf{M} / \hat{S}_\mathbf{M}`. -/
theorem rawSymmFactorM_div_rawHatSymmFactorM_add (β₁ β₂ : RawMultiIndex) :
    (rawSymmFactorM (β₁ + β₂) : ℝ) / (rawHatSymmFactorM (β₁ + β₂) : ℝ) =
      ((rawSymmFactorM β₁ : ℝ) / (rawHatSymmFactorM β₁ : ℝ)) *
        ((rawSymmFactorM β₂ : ℝ) / (rawHatSymmFactorM β₂ : ℝ)) := by
  have h := congrArg Inv.inv (rawHatSymmFactorM_div_rawSymmFactorM_add β₁ β₂)
  simpa [inv_div, mul_inv, mul_comm] using h

/-- Symmetry factor `S_\mathbf{M}(z^\beta)` on populated multi-indices (`eq:SF_multiindices`). -/
def symmFactorM (β : MultiIndex) : ℕ :=
  rawSymmFactorM β.1

/-- Unfolding lemma for `symmFactorM`. -/
theorem symmFactorM_def (β : MultiIndex) : symmFactorM β = rawSymmFactorM β.1 := by rfl

/-- Vertex-permutation factor `\hat{S}_\mathbf{M}(z^\beta)` on populated multi-indices (L2870). -/
def hatSymmFactorM (β : MultiIndex) : ℕ :=
  rawHatSymmFactorM β.1

/-- Unfolding lemma for `hatSymmFactorM`. -/
theorem hatSymmFactorM_def (β : MultiIndex) : hatSymmFactorM β = rawHatSymmFactorM β.1 := by rfl

/-- `symmFactorM` is strictly positive. -/
theorem symmFactorM_pos (β : MultiIndex) : 0 < symmFactorM β :=
  rawSymmFactorM_pos β.1

/-- `hatSymmFactorM` is strictly positive. -/
theorem hatSymmFactorM_pos (β : MultiIndex) : 0 < hatSymmFactorM β :=
  rawHatSymmFactorM_pos β.1

/-- Symmetry factor of a forest of multi-indices (`symmetry_factor_2`, L1985):
`S_\mathbf{M}(\tilde{\prod}_i (z^{\beta_i})^{r_i}) = \prod_i r_i! S_\mathbf{M}(z^{\beta_i})^{r_i}`.
-/
def forestSymmFactorM (M : MultiIndexForest) : ℕ :=
  ∏ β ∈ M.support, (M β).factorial * (symmFactorM β) ^ (M β)

/-- Unfolding lemma for `forestSymmFactorM`. -/
theorem forestSymmFactorM_def (M : MultiIndexForest) :
    forestSymmFactorM M = ∏ β ∈ M.support, (M β).factorial * (symmFactorM β) ^ (M β) := by rfl

@[simp]
theorem forestSymmFactorM_zero : forestSymmFactorM 0 = 1 := by
  simp [forestSymmFactorM]

@[simp]
theorem forestSymmFactorM_single_one (β : MultiIndex) :
    forestSymmFactorM (Finsupp.single β 1) = symmFactorM β := by
  classical
  simp [forestSymmFactorM]

/-- `forestSymmFactorM` is strictly positive. -/
theorem forestSymmFactorM_pos (M : MultiIndexForest) : 0 < forestSymmFactorM M := by
  rw [forestSymmFactorM_def]
  exact Finset.prod_pos fun β _ ↦
    Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (symmFactorM_pos β))

private theorem forestSymmFactor_add_single_aux {ι : Type*} (w : ι → ℕ)
    (F : ι →₀ ℕ) (a : ι) :
    (∏ x ∈ (F + Finsupp.single a (1 : ℕ)).support,
        ((F + Finsupp.single a (1 : ℕ)) x).factorial *
          (w x) ^ ((F + Finsupp.single a (1 : ℕ)) x)) =
      (F a + 1) * (∏ x ∈ F.support, (F x).factorial * (w x) ^ (F x)) * w a := by
  classical
  have hsup : (F + Finsupp.single a (1 : ℕ)).support = insert a F.support := by
    ext x
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hax : a ≠ x := fun h ↦ hxa h.symm
      simp [hxa, hax]
  rw [hsup]
  by_cases ha : a ∈ F.support
  · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
      ← Finset.mul_prod_erase F.support _ ha]
    have hrest :
        (∏ x ∈ F.support.erase a, ((F + Finsupp.single a (1 : ℕ)) x).factorial *
            (w x) ^ ((F + Finsupp.single a (1 : ℕ)) x)) =
          ∏ x ∈ F.support.erase a, (F x).factorial * (w x) ^ (F x) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : a ≠ x := (Finset.ne_of_mem_erase hx).symm
      simp only [Finsupp.add_apply, Finsupp.single_apply, hne, ↓reduceIte, add_zero]
    rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, pow_succ]
    ring
  · have hFa : F a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [Finset.prod_insert ha, Finsupp.add_apply, Finsupp.single_eq_same, hFa]
    have hrest :
        (∏ x ∈ F.support, ((F + Finsupp.single a (1 : ℕ)) x).factorial *
            (w x) ^ ((F + Finsupp.single a (1 : ℕ)) x)) =
          ∏ x ∈ F.support, (F x).factorial * (w x) ^ (F x) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : a ≠ x := fun h ↦ ha (h ▸ hx)
      simp only [Finsupp.add_apply, Finsupp.single_apply, hne, ↓reduceIte, add_zero]
    rw [hrest]
    simp [mul_comm]

/-- Adding one diagram to a diagram forest scales `forestSymmFactorF` by `(F Γ + 1) * S_F(Γ)`. -/
theorem forestSymmFactorF_add_single (F : DiagramForest) (Γ : FeynmanDiagram) :
    forestSymmFactorF (F + Finsupp.single Γ 1) =
      (F Γ + 1) * forestSymmFactorF F * symmFactorF Γ := by
  rw [forestSymmFactorF_def, forestSymmFactorF_def]
  exact forestSymmFactor_add_single_aux symmFactorF F Γ

/-- Adding one multi-index to a multi-index forest scales `forestSymmFactorM` by
`(M β + 1) * S_M(β)`. -/
theorem forestSymmFactorM_add_single (M : MultiIndexForest) (β : MultiIndex) :
    forestSymmFactorM (M + Finsupp.single β 1) =
      (M β + 1) * forestSymmFactorM M * symmFactorM β :=
  forestSymmFactor_add_single_aux symmFactorM M β

/-! ### Inner Products on Raw Polynomials, Multi-Indices, Forests, and Tensor Products -/

/-- Symmetry-factor inner product on raw multi-index polynomials `MvPolynomial ℕ ℝ`. -/
noncomputable def rawInnerM (p q : MvPolynomial ℕ ℝ) : ℝ :=
  ∑ β ∈ p.support, p.coeff β * q.coeff β * (rawSymmFactorM β : ℝ)

/-- Unfolding lemma for `rawInnerM`. -/
theorem rawInnerM_def (p q : MvPolynomial ℕ ℝ) :
    rawInnerM p q = ∑ β ∈ p.support, p.coeff β * q.coeff β * (rawSymmFactorM β : ℝ) := by rfl

/-- Symmetry of `rawInnerM`. -/
theorem rawInnerM_comm (p q : MvPolynomial ℕ ℝ) : rawInnerM p q = rawInnerM q p := by
  classical
  simp only [rawInnerM_def]
  have hp : (∑ β ∈ p.support, p.coeff β * q.coeff β * (rawSymmFactorM β : ℝ)) =
      ∑ β ∈ p.support ∪ q.support, p.coeff β * q.coeff β * (rawSymmFactorM β : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_left fun β _ hβ ↦ ?_
    simp [MvPolynomial.notMem_support_iff.mp hβ]
  have hq : (∑ β ∈ q.support, q.coeff β * p.coeff β * (rawSymmFactorM β : ℝ)) =
      ∑ β ∈ p.support ∪ q.support, q.coeff β * p.coeff β * (rawSymmFactorM β : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_right fun β _ hβ ↦ ?_
    simp [MvPolynomial.notMem_support_iff.mp hβ]
  rw [hp, hq]
  exact Finset.sum_congr rfl fun β _ ↦ by ring

@[simp]
theorem rawInnerM_monomial_right (p : MvPolynomial ℕ ℝ) (β : RawMultiIndex) :
    rawInnerM p (MvPolynomial.monomial β 1) = p.coeff β * (rawSymmFactorM β : ℝ) := by
  classical
  rw [rawInnerM_comm, rawInnerM_def]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

@[simp]
theorem rawInnerM_monomial_left (β : RawMultiIndex) (q : MvPolynomial ℕ ℝ) :
    rawInnerM (MvPolynomial.monomial β 1) q = q.coeff β * (rawSymmFactorM β : ℝ) := by
  rw [rawInnerM_comm, rawInnerM_monomial_right]

/-- Self inner product of a raw monomial `z^\beta` equals `S_\mathbf{M}(z^\beta)`. -/
theorem rawInnerM_monomial_self (β : RawMultiIndex) :
    rawInnerM (MvPolynomial.monomial β 1) (MvPolynomial.monomial β 1) = (rawSymmFactorM β : ℝ) := by
  classical
  rw [rawInnerM_monomial_left, MvPolynomial.coeff_monomial]
  simp

/-- Inner product on `\langle \mathbf{M} \rangle` (`eq:inner_multiindices`). -/
noncomputable def innerM (x y : MultiIndexSpan) : ℝ :=
  x.sum fun β a ↦ a * y β * (symmFactorM β : ℝ)

/-- Unfolding lemma for `innerM`. -/
theorem innerM_def (x y : MultiIndexSpan) :
    innerM x y = x.sum fun β a ↦ a * y β * (symmFactorM β : ℝ) := by rfl

/-- Symmetry of `innerM`. -/
theorem innerM_comm (x y : MultiIndexSpan) : innerM x y = innerM y x := by
  classical
  simp only [innerM, Finsupp.sum]
  have hx : (∑ β ∈ x.support, x β * y β * (symmFactorM β : ℝ)) =
      ∑ β ∈ x.support ∪ y.support, x β * y β * (symmFactorM β : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_left fun β _ hβ ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hβ]
  have hy : (∑ β ∈ y.support, y β * x β * (symmFactorM β : ℝ)) =
      ∑ β ∈ x.support ∪ y.support, y β * x β * (symmFactorM β : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_right fun β _ hβ ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hβ]
  rw [hx, hy]
  exact Finset.sum_congr rfl fun β _ ↦ by ring

@[simp]
theorem innerM_single_right (x : MultiIndexSpan) (β : MultiIndex) :
    innerM x (Finsupp.single β 1) = x β * (symmFactorM β : ℝ) := by
  rw [innerM_comm, innerM_def, Finsupp.sum_single_index (by simp)]
  simp [mul_comm]

@[simp]
theorem innerM_single_left (β : MultiIndex) (y : MultiIndexSpan) :
    innerM (Finsupp.single β 1) y = y β * (symmFactorM β : ℝ) := by
  rw [innerM_comm, innerM_single_right]

/-- Self inner product of a basis multi-index equals `S_\mathbf{M}(z^\beta)`. -/
theorem innerM_single_self (β : MultiIndex) :
    innerM (Finsupp.single β 1) (Finsupp.single β 1) = (symmFactorM β : ℝ) := by
  rw [innerM_single_left, Finsupp.single_eq_same, one_mul]

/-- Distinct basis multi-indices are orthogonal under `innerM`. -/
theorem innerM_single_ne {β₁ β₂ : MultiIndex} (h : β₁ ≠ β₂) :
    innerM (Finsupp.single β₁ 1) (Finsupp.single β₂ 1) = 0 := by
  rw [innerM_single_left, Finsupp.single_eq_of_ne h, zero_mul]

/-- Non-degeneracy of `innerM`. -/
theorem eq_of_innerM_single_eq {x y : MultiIndexSpan}
    (h : ∀ β : MultiIndex, innerM x (Finsupp.single β 1) = innerM y (Finsupp.single β 1)) :
    x = y := by
  ext β
  have hβ := h β
  simp only [innerM_single_right] at hβ
  have hpos : (symmFactorM β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symmFactorM_pos β).ne'
  exact mul_right_cancel₀ hpos hβ

/-- Inner product on the forest algebra `\langle \mathcal{M} \rangle` (`eq:inner_multiindices`). -/
noncomputable def forestInnerM (x y : MultiIndexForestAlg) : ℝ :=
  ∑ M ∈ x.support, x.coeff M * y.coeff M * (forestSymmFactorM M : ℝ)

/-- Unfolding lemma for `forestInnerM`. -/
theorem forestInnerM_def (x y : MultiIndexForestAlg) :
    forestInnerM x y = ∑ M ∈ x.support, x.coeff M * y.coeff M * (forestSymmFactorM M : ℝ) := by
  rfl

/-- Symmetry of `forestInnerM`. -/
theorem forestInnerM_comm (x y : MultiIndexForestAlg) : forestInnerM x y = forestInnerM y x := by
  classical
  simp only [forestInnerM]
  have hx : (∑ M ∈ x.support, x.coeff M * y.coeff M * (forestSymmFactorM M : ℝ)) =
      ∑ M ∈ x.support ∪ y.support, x.coeff M * y.coeff M * (forestSymmFactorM M : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_left fun M _ hM ↦ ?_
    simp [MvPolynomial.notMem_support_iff.mp hM]
  have hy : (∑ M ∈ y.support, y.coeff M * x.coeff M * (forestSymmFactorM M : ℝ)) =
      ∑ M ∈ x.support ∪ y.support, y.coeff M * x.coeff M * (forestSymmFactorM M : ℝ) := by
    refine Finset.sum_subset Finset.subset_union_right fun M _ hM ↦ ?_
    simp [MvPolynomial.notMem_support_iff.mp hM]
  rw [hx, hy]
  exact Finset.sum_congr rfl fun M _ ↦ by ring

@[simp]
theorem forestInnerM_monomial_right (x : MultiIndexForestAlg) (M : MultiIndexForest) :
    forestInnerM x (forestMonomialM M) = x.coeff M * (forestSymmFactorM M : ℝ) := by
  classical
  rw [forestInnerM_comm, forestInnerM_def, forestMonomialM_def]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

@[simp]
theorem forestInnerM_monomial_left (M : MultiIndexForest) (y : MultiIndexForestAlg) :
    forestInnerM (forestMonomialM M) y = y.coeff M * (forestSymmFactorM M : ℝ) := by
  rw [forestInnerM_comm, forestInnerM_monomial_right]

/-- Self inner product of a forest monomial equals `S_\mathbf{M}(M)`. -/
theorem forestInnerM_monomial_self (M : MultiIndexForest) :
    forestInnerM (forestMonomialM M) (forestMonomialM M) = (forestSymmFactorM M : ℝ) := by
  classical
  rw [forestInnerM_monomial_left, forestMonomialM_def, MvPolynomial.coeff_monomial]
  simp

/-- Distinct forest monomials are orthogonal under `forestInnerM`. -/
theorem forestInnerM_monomial_ne {M₁ M₂ : MultiIndexForest} (h : M₁ ≠ M₂) :
    forestInnerM (forestMonomialM M₁) (forestMonomialM M₂) = 0 := by
  classical
  rw [forestInnerM_monomial_left, forestMonomialM_def, MvPolynomial.coeff_monomial]
  simp [h.symm]

/-- Additivity of `forestInnerM` in the right argument. -/
theorem forestInnerM_add_right (x y₁ y₂ : MultiIndexForestAlg) :
    forestInnerM x (y₁ + y₂) = forestInnerM x y₁ + forestInnerM x y₂ := by
  simp only [forestInnerM_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by ring

/-- Homogeneity of `forestInnerM` in the right argument. -/
theorem forestInnerM_smul_right (x : MultiIndexForestAlg) (r : ℝ) (y : MultiIndexForestAlg) :
    forestInnerM x (r • y) = r * forestInnerM x y := by
  simp only [forestInnerM_def, MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ ↦ by ring

/-- Additivity of `forestInnerM` in the left argument. -/
theorem forestInnerM_add_left (x₁ x₂ y : MultiIndexForestAlg) :
    forestInnerM (x₁ + x₂) y = forestInnerM x₁ y + forestInnerM x₂ y := by
  rw [forestInnerM_comm, forestInnerM_add_right, forestInnerM_comm y x₁, forestInnerM_comm y x₂]

/-- Homogeneity of `forestInnerM` in the left argument. -/
theorem forestInnerM_smul_left (r : ℝ) (x y : MultiIndexForestAlg) :
    forestInnerM (r • x) y = r * forestInnerM x y := by
  rw [forestInnerM_comm, forestInnerM_smul_right, forestInnerM_comm y x]

/-- Bilinearity of `forestInnerM` as an `ℝ`-bilinear map. -/
noncomputable def forestInnerMBilin :
    MultiIndexForestAlg →ₗ[ℝ] MultiIndexForestAlg →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ forestInnerM x y
      map_add' := fun y₁ y₂ ↦ forestInnerM_add_right x y₁ y₂
      map_smul' := fun r y ↦ by simpa [smul_eq_mul] using forestInnerM_smul_right x r y }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; exact forestInnerM_add_left x₁ x₂ y
  map_smul' r x := by
    apply LinearMap.ext; intro y; exact forestInnerM_smul_left r x y

@[simp]
theorem forestInnerMBilin_apply (x y : MultiIndexForestAlg) :
    forestInnerMBilin x y = forestInnerM x y := by rfl

/-- Tensor-product inner product on
`\langle \mathcal{M} \rangle \otimes \langle \mathcal{M} \rangle`. -/
noncomputable def tensorInnerM :
    (MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg) →ₗ[ℝ]
      (MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    { toFun := fun a₁ ↦
        { toFun := fun b₁ ↦
            TensorProduct.lift
              { toFun := fun a₂ ↦
                  { toFun := fun b₂ ↦ forestInnerM a₁ a₂ * forestInnerM b₁ b₂
                    map_add' := fun y₁ y₂ ↦ by rw [forestInnerM_add_right, mul_add]
                    map_smul' := fun r y ↦ by
                      rw [forestInnerM_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
                map_add' := fun x₁ x₂ ↦ by
                  apply LinearMap.ext; intro b₂
                  change forestInnerM a₁ (x₁ + x₂) * forestInnerM b₁ b₂ = _
                  rw [forestInnerM_add_right, add_mul]; rfl
                map_smul' := fun r x ↦ by
                  apply LinearMap.ext; intro b₂
                  change forestInnerM a₁ (r • x) * forestInnerM b₁ b₂ =
                    r * (forestInnerM a₁ x * forestInnerM b₁ b₂)
                  rw [forestInnerM_smul_right]; ring }
          map_add' := fun b₁ b₁' ↦ by
            apply TensorProduct.ext'; intro a₂ b₂
            change forestInnerM a₁ a₂ * forestInnerM (b₁ + b₁') b₂ =
              forestInnerM a₁ a₂ * forestInnerM b₁ b₂ + forestInnerM a₁ a₂ * forestInnerM b₁' b₂
            rw [forestInnerM_add_left, mul_add]
          map_smul' := fun r b₁ ↦ by
            apply TensorProduct.ext'; intro a₂ b₂
            change forestInnerM a₁ a₂ * forestInnerM (r • b₁) b₂ =
              r * (forestInnerM a₁ a₂ * forestInnerM b₁ b₂)
            rw [forestInnerM_smul_left]; ring }
      map_add' := fun a₁ a₁' ↦ by
        apply LinearMap.ext; intro b₁
        apply TensorProduct.ext'; intro a₂ b₂
        change forestInnerM (a₁ + a₁') a₂ * forestInnerM b₁ b₂ =
          forestInnerM a₁ a₂ * forestInnerM b₁ b₂ + forestInnerM a₁' a₂ * forestInnerM b₁ b₂
        rw [forestInnerM_add_left, add_mul]
      map_smul' := fun r a₁ ↦ by
        apply LinearMap.ext; intro b₁
        apply TensorProduct.ext'; intro a₂ b₂
        change forestInnerM (r • a₁) a₂ * forestInnerM b₁ b₂ =
          r * (forestInnerM a₁ a₂ * forestInnerM b₁ b₂)
        rw [forestInnerM_smul_left]; ring }

@[simp]
theorem tensorInnerM_tmul (a₁ b₁ a₂ b₂ : MultiIndexForestAlg) :
    tensorInnerM (a₁ ⊗ₜ[ℝ] b₁) (a₂ ⊗ₜ[ℝ] b₂) = forestInnerM a₁ a₂ * forestInnerM b₁ b₂ := by rfl

/-- Non-degeneracy of `forestInnerM` on `MultiIndexForestAlg`. -/
theorem eq_of_forestInnerM_monomial_eq {x y : MultiIndexForestAlg}
    (h : ∀ M : MultiIndexForest,
      forestInnerM x (forestMonomialM M) = forestInnerM y (forestMonomialM M)) :
    x = y := by
  ext M
  have hM := h M
  simp only [forestInnerM_monomial_right] at hM
  have hpos : (forestSymmFactorM M : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne'
  exact mul_right_cancel₀ hpos hM

/-- Non-degeneracy of `tensorInnerM` on `MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg`. -/
theorem eq_of_tensorInnerM_monomial_eq {t₁ t₂ : MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg}
    (h : ∀ M₁ M₂ : MultiIndexForest,
      tensorInnerM t₁ (forestMonomialM M₁ ⊗ₜ[ℝ] forestMonomialM M₂) =
        tensorInnerM t₂ (forestMonomialM M₁ ⊗ₜ[ℝ] forestMonomialM M₂)) :
    t₁ = t₂ := by
  classical
  have hdiff : ∀ M₁ M₂ : MultiIndexForest,
      tensorInnerM (t₁ - t₂) (forestMonomialM M₁ ⊗ₜ[ℝ] forestMonomialM M₂) = 0 := by
    intro M₁ M₂
    rw [map_sub, LinearMap.sub_apply, h M₁ M₂, sub_self]
  suffices hzero : t₁ - t₂ = 0 from sub_eq_zero.mp hzero
  set t := t₁ - t₂
  let b : Module.Basis MultiIndexForest ℝ MultiIndexForestAlg :=
    AddMonoidAlgebra.basis MultiIndexForest ℝ
  let c : MultiIndexForest × MultiIndexForest → ℝ := fun p ↦ ((b.tensorProduct b).repr t) p
  have hb : ∀ M : MultiIndexForest, b M = forestMonomialM M := fun _ ↦ by
    rw [AddMonoidAlgebra.basis_apply]; rfl
  have ht : t = ∑ p ∈ ((b.tensorProduct b).repr t).support,
      c p • (forestMonomialM p.1 ⊗ₜ[ℝ] forestMonomialM p.2) := by
    conv_lhs => rw [← (b.tensorProduct b).linearCombination_repr t]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun ⟨G₁, G₂⟩ _ ↦ ?_
    simp [c, Module.Basis.tensorProduct_apply, hb]
  have hc : ∀ p, c p = 0 := by
    intro ⟨M₁, M₂⟩
    have h0 := hdiff M₁ M₂
    rw [ht, map_sum, LinearMap.sum_apply] at h0
    have hterm : ∀ p ∈ ((b.tensorProduct b).repr t).support,
        tensorInnerM (c p • (forestMonomialM p.1 ⊗ₜ[ℝ] forestMonomialM p.2))
          (forestMonomialM M₁ ⊗ₜ[ℝ] forestMonomialM M₂) =
        if p = (M₁, M₂) then
          c (M₁, M₂) * ((forestSymmFactorM M₁ : ℝ) * (forestSymmFactorM M₂ : ℝ))
        else 0 := by
      intro ⟨G₁, G₂⟩ _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, tensorInnerM_tmul]
      by_cases h1 : G₁ = M₁ <;> by_cases h2 : G₂ = M₂
      · subst h1; subst h2
        rw [forestInnerM_monomial_self, forestInnerM_monomial_self]; simp
      · simp [forestInnerM_monomial_ne h2, h2]
      · simp [forestInnerM_monomial_ne h1, h1]
      · simp [forestInnerM_monomial_ne h1, h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
    split_ifs at h0 with hmem
    · have hpos : (forestSymmFactorM M₁ : ℝ) * (forestSymmFactorM M₂ : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M₁).ne')
          (Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M₂).ne')
      exact (mul_eq_zero.mp h0).resolve_right hpos
    · exact Finsupp.notMem_support_iff.mp hmem
  rw [ht]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [hc p, zero_smul]

/-! ### The Lifting Map `\mathcal{P}`, Injectivity, Adjointness, and Forest Formula -/

/-- Every fiber `\{F \in \mathcal{F} : \Phi(F) = M\}` of `forestCountingMap` is finite. -/
theorem finite_forestFiber (M : MultiIndexForest) :
    Set.Finite { F : DiagramForest | forestCountingMap F = M } := by
  classical
  let S : Finset FeynmanDiagram := M.support.biUnion fiberFinset
  let T := { F : DiagramForest // forestCountingMap F = M }
  let enc : T → (∀ Γ : S, Fin (M (countingMap Γ.1) + 1)) := fun x Γ ↦
    ⟨x.1 Γ.1, Nat.lt_succ_of_le (by
      have hM := congrArg (fun N : MultiIndexForest ↦ N (countingMap Γ.1)) x.2
      rw [forestCountingMap_apply] at hM
      rw [← hM]
      exact Finset.single_le_sum (f := fun Δ ↦ x.1 Δ) (fun _ _ ↦ Nat.zero_le _)
        (mem_fiberFinset.mpr rfl))⟩
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    ext Γ
    by_cases hΓ : Γ ∈ S
    · have := congrArg Fin.val (congrFun hxy ⟨Γ, hΓ⟩)
      simpa [enc] using this
    · have hzero : ∀ z : T, z.1 Γ = 0 := by
        intro z
        by_contra hz
        have hmem : countingMap Γ ∈ M.support := by
          rw [← z.2]
          exact mem_support_forestCountingMap.mpr ⟨Γ, Finsupp.mem_support_iff.mpr hz, rfl⟩
        exact hΓ (Finset.mem_biUnion.mpr ⟨countingMap Γ, hmem, mem_fiberFinset.mpr rfl⟩)
      rw [hzero x, hzero y]
  exact Set.finite_coe_iff.mp (Finite.of_injective enc henc_inj)

/-- Finite fiber `\{F \in \mathcal{F} : \Phi(F) = M\}` as a `Finset`. -/
noncomputable def forestFiberFinset (M : MultiIndexForest) : Finset DiagramForest :=
  (finite_forestFiber M).toFinset

@[simp]
theorem mem_forestFiberFinset {M : MultiIndexForest} {F : DiagramForest} :
    F ∈ forestFiberFinset M ↔ forestCountingMap F = M := by
  simp [forestFiberFinset]

/-- Every multi-index forest has a nonempty preimage under `forestCountingMap`. -/
theorem forestFiberFinset_nonempty (M : MultiIndexForest) :
    (forestFiberFinset M).Nonempty := by
  let rep : MultiIndex → FeynmanDiagram := fun β ↦ (fiberFinset_nonempty β).choose
  have hrep : ∀ β : MultiIndex, countingMap (rep β) = β := fun β ↦
    mem_fiberFinset.mp (fiberFinset_nonempty β).choose_spec
  refine ⟨M.sum fun β c ↦ Finsupp.single (rep β) c, mem_forestFiberFinset.mpr ?_⟩
  rw [Finsupp.sum, map_sum]
  calc
    ∑ β ∈ M.support, forestCountingMap (Finsupp.single (rep β) (M β))
      = ∑ β ∈ M.support, Finsupp.single β (M β) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [forestCountingMap_single, hrep β]
    _ = M := Finsupp.sum_single M

/-- The lifting map `\mathcal{P} : \mathbf{M} \to \langle \mathbf{F} \rangle` (`def:map_P`,
L1998–2002). -/
noncomputable def mapP (β : MultiIndex) : DiagramSpan :=
  ∑ Γ ∈ fiberFinset β, Finsupp.single Γ ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ))

/-- Entry of `mapP β` at a diagram `Γ`. -/
theorem mapP_apply (β : MultiIndex) (Γ : FeynmanDiagram) :
    mapP β Γ = if countingMap Γ = β then (symmFactorM β : ℝ) / (symmFactorF Γ : ℝ) else 0 := by
  classical
  change (Finsupp.applyAddHom Γ)
    (∑ x ∈ fiberFinset β, Finsupp.single x ((symmFactorM β : ℝ) / (symmFactorF x : ℝ))) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]
  have h : (∑ x ∈ fiberFinset β, if x = Γ then (symmFactorM β : ℝ) / (symmFactorF x : ℝ) else 0) =
      if Γ ∈ fiberFinset β then (symmFactorM β : ℝ) / (symmFactorF Γ : ℝ) else 0 := by
    rw [Finset.sum_ite_eq']
  rw [h]
  simp only [mem_fiberFinset]

/-- Linear extension `\mathcal{P} : \langle \mathbf{M} \rangle \to \langle \mathbf{F} \rangle`. -/
noncomputable def mapPLin : MultiIndexSpan →ₗ[ℝ] DiagramSpan :=
  Finsupp.linearCombination ℝ mapP

@[simp]
theorem mapPLin_single (β : MultiIndex) : mapPLin (Finsupp.single β 1) = mapP β := by
  simp [mapPLin]

/-- Entry of `mapPLin x` at a diagram `Γ`. -/
theorem mapPLin_apply (x : MultiIndexSpan) (Γ : FeynmanDiagram) :
    mapPLin x Γ =
      x (countingMap Γ) * ((symmFactorM (countingMap Γ) : ℝ) / (symmFactorF Γ : ℝ)) := by
  classical
  simp only [mapPLin, Finsupp.linearCombination_apply, Finsupp.sum]
  change (Finsupp.applyAddHom Γ) (∑ β ∈ x.support, x β • mapP β) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul, mapP_apply, mul_ite,
    mul_zero]
  have h : (∑ β ∈ x.support,
      if countingMap Γ = β then x β * ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) else 0) =
      if countingMap Γ ∈ x.support then
        x (countingMap Γ) * ((symmFactorM (countingMap Γ) : ℝ) / (symmFactorF Γ : ℝ))
      else 0 := by
    rw [Finset.sum_ite_eq]
  rw [h]
  split_ifs with hmem
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]

/-- Proposition `prop:injective_P` (L2006): the linear lifting map `\mathcal{P}` is injective. -/
theorem prop_injective_P : Function.Injective (Finsupp.linearCombination ℝ mapP) := by
  intro x y hxy
  ext β
  obtain ⟨Γ, hΓ⟩ := fiberFinset_nonempty β
  have hΓeq : countingMap Γ = β := mem_fiberFinset.mp hΓ
  have hval := congrArg (fun f : DiagramSpan ↦ f Γ) hxy
  change mapPLin x Γ = mapPLin y Γ at hval
  rw [mapPLin_apply, mapPLin_apply, hΓeq] at hval
  have hne : (symmFactorM β : ℝ) / (symmFactorF Γ : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (symmFactorM_pos β).ne')
      (Nat.cast_ne_zero.mpr (symmFactorF_pos Γ).ne')
  exact mul_right_cancel₀ hne hval

/-- Proposition `prop:adjoint_P_Phi` (L2012): `\langle \Phi(\Gamma), z^\beta \rangle =
\langle \Gamma, \mathcal{P}(z^\beta) \rangle`. -/
theorem prop_adjoint_P_Phi (Γ : FeynmanDiagram) (β : MultiIndex) :
    innerM (Finsupp.single (countingMap Γ) 1) (Finsupp.single β 1) =
      innerF (Finsupp.single Γ 1) (mapP β) := by
  classical
  rw [innerM_single_left, innerF_single_left, mapP_apply, Finsupp.single_apply]
  by_cases h : countingMap Γ = β
  · subst h
    have hpos : (symmFactorF Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symmFactorF_pos Γ).ne'
    simp [div_mul_cancel₀ _ hpos]
  · have h' : β ≠ countingMap Γ := fun heq ↦ h heq.symm
    simp [h, h']

/-- Algebra homomorphism extension `\mathcal{P} : \langle \mathcal{M} \rangle \to
\langle \mathcal{F} \rangle` (L2297–2304). -/
noncomputable def mapPAlg : MultiIndexForestAlg →ₐ[ℝ] DiagramForestAlg :=
  MvPolynomial.aeval fun β ↦
    ∑ Γ ∈ fiberFinset β, ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) • MvPolynomial.X Γ

@[simp]
theorem mapPAlg_X (β : MultiIndex) :
    mapPAlg (MvPolynomial.X β) =
      ∑ Γ ∈ fiberFinset β, ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) • MvPolynomial.X Γ := by
  simp [mapPAlg]

/-- Exact forest lifting formula (L2301): for every `M \in \mathcal{M}`,
`\mathcal{P}(\tilde{z}^{\tilde{\beta}}) =
\sum_{\Phi(F) = M} \frac{S_\mathbf{M}(M)}{S_\mathbf{F}(F)} F`. -/
theorem mapPAlg_forestMonomialM (M : MultiIndexForest) :
    mapPAlg (forestMonomialM M) =
      ∑ F ∈ forestFiberFinset M,
        ((forestSymmFactorM M : ℝ) / (forestSymmFactorF F : ℝ)) • forestMonomialF F := by
  classical
  suffices ∀ n : ℕ, ∀ M : MultiIndexForest, (M.sum fun _ c ↦ c) = n →
      mapPAlg (forestMonomialM M) =
        ∑ F ∈ forestFiberFinset M,
          ((forestSymmFactorM M : ℝ) / (forestSymmFactorF F : ℝ)) • forestMonomialF F from
    this (M.sum fun _ c ↦ c) M rfl
  intro n
  induction n with
  | zero =>
    intro M hM
    have hM0 : M = 0 := by
      ext β
      rw [Finsupp.zero_apply]
      by_contra hβ
      have hmem : β ∈ M.support := Finsupp.mem_support_iff.mpr hβ
      have hle : M β ≤ M.sum fun _ c ↦ c :=
        Finset.single_le_sum (f := fun b ↦ M b) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    subst hM0
    have hfib : forestFiberFinset 0 = {0} := by
      ext F
      simp [mem_forestFiberFinset, forestCountingMap_eq_zero_iff]
    simp [hfib]
  | succ n ih =>
    intro M hM
    have hMne : M ≠ 0 := by
      intro h0; rw [h0, Finsupp.sum_zero_index] at hM; omega
    obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.mpr hMne
    let M₀ : MultiIndexForest := M - Finsupp.single β 1
    have hle : Finsupp.single β 1 ≤ M := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hβ)
    have hMsplit : M₀ + Finsupp.single β 1 = M := tsub_add_cancel_of_le hle
    have hM₀_sum : (M₀.sum fun _ c ↦ c) = n := by
      have hadd : (M₀ + Finsupp.single β 1).sum (fun _ c ↦ c) =
          M₀.sum (fun _ c ↦ c) + (Finsupp.single β 1).sum (fun _ c ↦ c) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hMsplit, hM, Finsupp.sum_single_index rfl] at hadd
      omega
    rw [← hMsplit, forestMonomialM_add, forestMonomialM_single_one, map_mul, ih M₀ hM₀_sum,
      mapPAlg_X]
    ext F'
    rw [Finset.sum_mul_sum, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      ← forestMonomialF_single_one, MvPolynomial.coeff_smul, forestMonomialF_def,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial, smul_eq_mul,
      mul_ite, mul_zero]
    rw [Finset.sum_comm]
    have hinner : ∀ Γ ∈ fiberFinset β,
        (∑ F ∈ forestFiberFinset M₀,
          if F + Finsupp.single Γ 1 = F' then
            ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) *
              ((forestSymmFactorM M₀ : ℝ) / (forestSymmFactorF F : ℝ))
          else 0) =
        if forestCountingMap F' = M₀ + Finsupp.single β 1 then
          ((forestSymmFactorM M₀ : ℝ) * (symmFactorM β : ℝ) / (forestSymmFactorF F' : ℝ)) *
            (F' Γ : ℝ)
        else 0 := by
      intro Γ hΓ
      have hΓβ : countingMap Γ = β := mem_fiberFinset.mp hΓ
      by_cases hcond : forestCountingMap F' = M₀ + Finsupp.single β 1
      · simp only [hcond, ↓reduceIte]
        by_cases hΓsupp : Γ ∈ F'.support
        · let F₀ : DiagramForest := F' - Finsupp.single Γ 1
          have hFle : Finsupp.single Γ 1 ≤ F' := by
            rw [Finsupp.single_le_iff]
            exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hΓsupp)
          have hFsplit : F₀ + Finsupp.single Γ 1 = F' := tsub_add_cancel_of_le hFle
          have hF₀mem : F₀ ∈ forestFiberFinset M₀ := by
            rw [mem_forestFiberFinset]
            have h1 := congrArg forestCountingMap hFsplit
            rw [map_add, forestCountingMap_single, hΓβ, hcond] at h1
            exact add_right_cancel h1
          rw [Finset.sum_eq_single F₀]
          · simp only [hFsplit, ↓reduceIte]
            have hSF : forestSymmFactorF F' =
                (F₀ Γ + 1) * forestSymmFactorF F₀ * symmFactorF Γ := by
              conv_lhs => rw [← hFsplit]
              exact forestSymmFactorF_add_single F₀ Γ
            have hF'Γ : F' Γ = F₀ Γ + 1 := by
              conv_lhs => rw [← hFsplit]
              simp
            have hpos₀ : (forestSymmFactorF F₀ : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (forestSymmFactorF_pos F₀).ne'
            have hposΓ : (symmFactorF Γ : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (symmFactorF_pos Γ).ne'
            have hpos' : (forestSymmFactorF F' : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (forestSymmFactorF_pos F').ne'
            have hSF_r : (forestSymmFactorF F' : ℝ) =
                (F' Γ : ℝ) * (forestSymmFactorF F₀ : ℝ) * (symmFactorF Γ : ℝ) := by
              rw [hSF, ← hF'Γ]; push_cast; ring
            field_simp [hpos₀, hposΓ, hpos']
            rw [hSF_r]; ring
          · intro F _ hFne
            have hne : F + Finsupp.single Γ 1 ≠ F' := fun hFeq ↦
              hFne (add_right_cancel (hFeq.trans hFsplit.symm))
            simp [hne]
          · intro hnot; exact absurd hF₀mem hnot
        · have hF'Γ : F' Γ = 0 := Finsupp.notMem_support_iff.mp hΓsupp
          rw [hF'Γ, Nat.cast_zero, mul_zero]
          refine Finset.sum_eq_zero fun F _ ↦ ?_
          have hne : F + Finsupp.single Γ 1 ≠ F' := by
            intro hFeq
            have hval := congrArg (fun G : DiagramForest ↦ G Γ) hFeq
            simp [hF'Γ] at hval
          simp [hne]
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun F hF ↦ ?_
        have hne : F + Finsupp.single Γ 1 ≠ F' := by
          intro hFeq
          have h1 := congrArg forestCountingMap hFeq
          rw [map_add, mem_forestFiberFinset.mp hF, forestCountingMap_single, hΓβ] at h1
          exact hcond h1.symm
        simp [hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp only [mem_forestFiberFinset]
    by_cases hcond : forestCountingMap F' = M₀ + Finsupp.single β 1
    · simp only [hcond, ↓reduceIte, ← Finset.mul_sum, ← Nat.cast_sum, ← forestCountingMap_apply]
      rw [Finsupp.add_apply, Finsupp.single_eq_same, forestSymmFactorM_add_single]
      push_cast
      ring
    · simp [hcond]

/-- Coefficient of `mapPAlg x` at a diagram forest `F`. -/
theorem mapPAlg_coeff (x : MultiIndexForestAlg) (F : DiagramForest) :
    (mapPAlg x).coeff F =
      x.coeff (forestCountingMap F) *
        ((forestSymmFactorM (forestCountingMap F) : ℝ) / (forestSymmFactorF F : ℝ)) := by
  classical
  have hx : x = ∑ M ∈ x.support, x.coeff M • forestMonomialM M := by
    conv_lhs => rw [x.as_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [forestMonomialM_def, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ M ∈ x.support,
      (mapPAlg (x.coeff M • forestMonomialM M)).coeff F =
        if forestCountingMap F = M then
          x.coeff M * ((forestSymmFactorM M : ℝ) / (forestSymmFactorF F : ℝ))
        else 0 := by
    intro M _
    rw [map_smul, mapPAlg_forestMonomialM, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum,
      smul_eq_mul]
    simp only [MvPolynomial.coeff_smul, forestMonomialF_def, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [mem_forestFiberFinset]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]

/-- Forest algebra extension of Proposition `prop:injective_P` (L2303): `mapPAlg` is injective. -/
theorem mapPAlg_injective : Function.Injective mapPAlg := by
  intro x y hxy
  ext M
  obtain ⟨F, hF⟩ := forestFiberFinset_nonempty M
  have hFM : forestCountingMap F = M := mem_forestFiberFinset.mp hF
  have hval := congrArg (fun p : DiagramForestAlg ↦ p.coeff F) hxy
  rw [mapPAlg_coeff, mapPAlg_coeff, hFM] at hval
  have hne : (forestSymmFactorM M : ℝ) / (forestSymmFactorF F : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne')
      (Nat.cast_ne_zero.mpr (forestSymmFactorF_pos F).ne')
  exact mul_right_cancel₀ hne hval

/-- Forest algebra extension of Proposition `prop:adjoint_P_Phi` (L2303):
`\langle \Phi(x), y \rangle = \langle x, \mathcal{P}(y) \rangle` on forest algebras. -/
theorem forestInnerM_countingMapAlg (x : DiagramForestAlg) (y : MultiIndexForestAlg) :
    forestInnerM (countingMapAlg x) y = forestInnerF x (mapPAlg y) := by
  classical
  have hx : x = ∑ F ∈ x.support, x.coeff F • forestMonomialF F := by
    conv_lhs => rw [x.as_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [forestMonomialF_def, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hx, map_sum]
  conv_rhs => rw [hx]
  rw [← forestInnerMBilin_apply, ← forestInnerFBilin_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    forestInnerMBilin_apply, forestInnerFBilin_apply]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [countingMapAlg_forestMonomialF, forestInnerM_monomial_left, forestInnerF_monomial_left,
    mapPAlg_coeff]
  have hpos : (forestSymmFactorF F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (forestSymmFactorF_pos F).ne'
  field_simp [hpos]

/-- Tensor-product adjointness between `\Phi \otimes \Phi` and `\mathcal{P} \otimes \mathcal{P}`
(used in `them:main2`, L2757). -/
theorem tensorInnerM_map_countingMapAlg
    (t : DiagramForestAlg ⊗[ℝ] DiagramForestAlg)
    (s : MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg) :
    tensorInnerM (TensorProduct.map countingMapAlg.toLinearMap countingMapAlg.toLinearMap t) s =
      tensorInnerF t (TensorProduct.map mapPAlg.toLinearMap mapPAlg.toLinearMap s) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    induction s using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, tensorInnerM_tmul,
        tensorInnerF_tmul, forestInnerM_countingMapAlg]
    | add s₁ s₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ih₁, ih₂]

end

end Papers.arxiv_2501_08151
