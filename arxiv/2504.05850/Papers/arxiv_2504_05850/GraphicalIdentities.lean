module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.GraphicalFunctions
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Identities for Graphical Functions (`sectextedge`, `sectpermute`, `sectproduct`)

Section 7 of `arXiv:2504.05850v2` (`gft2.tex:798--915`):
* Section 7.1 (`\label{sectextedge}`): adding external edges `addExternalEdge`, factorization of
  three-point integrals and graphical functions, and Example `\label{exextedge}` ($1 \times 2$
  contraction and $5 \times 2$ extension matrices for an external spin-1 edge from $1$ to $z$).
* Section 7.2 (`\label{sectpermute}`): external-vertex permutations `permuteExternal`, the
  $0 \leftrightarrow 1$ involution $z \mapsto 1 - z$ and its spin-1 matrix, the
  $1 \leftrightarrow z$ inversion $z \mapsto z^{-1}$ with factor $(z\bar z)^{-\lambda N_G - |I|/2}$,
  Example `\label{expermext}` ($5 \times 5$ spin-2 matrix), and $S_3$ generation by
  `(0, 1)` and `(1, 2)`.
* Section 7.3 (`\label{sectproduct}`): product factorization of graphical functions under disjoint
  union across external vertices (with index contraction).

## Main declarations

* `addExternalEdge`, `threePointIntegral_addExternalEdge`, `graphicalFunction_addExternalEdge`,
  `numPropagator_frameZ1_frameZ2_fin1`, `exExtEdgeContractMat`, `exExtEdgeExtendMat`,
  `exExtEdge_contract_spin1`, `fin2Basis0`..`fin2Basis4`, `exExtEdge_extend_spin2`.
* `permuteExternal`, `threePointIntegral_permuteExternal`, `threePointIntegral_swap01_shift`,
  `graphicalFunction_swap01`, `swap01Spin1Mat`, `swap01Spin1Mat_sq`,
  `pairTensor2_linearIsometryEquiv`, `pairTensor2_smul_both`,
  `graphicalFunction_swap12`, `swap12Spin1Mat`, `swap12Spin2Mat`, `graphicalFunction_swap12_spin2`,
  `perm_fin3_eq_closure_swap01_swap12`.
* `graphicalFunction_disjointUnionGraph`, `graphicalFunction_disjointUnion_contract`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 7
(`\label{sectextedge}`, `\label{exextedge}`, `\label{sectpermute}`, `\label{expermext}`,
`\label{sectproduct}`, lines 798--915).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix

/-! ### Spin-2 pair-partition basis on `Fin 2` -/

/-- Metric pairing component `( {0, 1}, ∅, ∅ )` in `PairPartition2 (Fin 2)`. -/
def fin2Basis0 : PairPartition2 (Fin 2) where
  pair := Equiv.swap 0 1; pair_involutive x := by fin_cases x <;> simp
  slot _ := none; slot_isSome_iff x := by fin_cases x <;> simp
/-- Component `( ∅, {0, 1}, ∅ )` ($\hat z_1^{\alpha_1}\hat z_1^{\alpha_2}$). -/
def fin2Basis1 : PairPartition2 (Fin 2) where
  pair := 1; pair_involutive _ := rfl; slot _ := some 0; slot_isSome_iff _ := by simp
/-- Component `( ∅, {0}, {1} )` ($\hat z_1^{\alpha_1}\hat z_2^{\alpha_2}$). -/
def fin2Basis2 : PairPartition2 (Fin 2) where
  pair := 1; pair_involutive _ := rfl; slot i := if i = 0 then some 0 else some 1
  slot_isSome_iff i := by fin_cases i <;> simp
/-- Component `( ∅, {1}, {0} )` ($\hat z_2^{\alpha_1}\hat z_1^{\alpha_2}$). -/
def fin2Basis3 : PairPartition2 (Fin 2) where
  pair := 1; pair_involutive _ := rfl; slot i := if i = 0 then some 1 else some 0
  slot_isSome_iff i := by fin_cases i <;> simp
/-- Component `( ∅, ∅, {0, 1} )` ($\hat z_2^{\alpha_1}\hat z_2^{\alpha_2}$). -/
def fin2Basis4 : PairPartition2 (Fin 2) where
  pair := 1; pair_involutive _ := rfl; slot _ := some 1; slot_isSome_iff _ := by simp

@[simp] theorem fin2Basis0_pair : fin2Basis0.pair = Equiv.swap 0 1 := by
  unfold fin2Basis0; rfl
@[simp] theorem fin2Basis0_slot (i : Fin 2) : fin2Basis0.slot i = none := by
  unfold fin2Basis0; rfl
@[simp] theorem fin2Basis1_pair : fin2Basis1.pair = 1 := by unfold fin2Basis1; rfl
@[simp] theorem fin2Basis1_slot (i : Fin 2) : fin2Basis1.slot i = some 0 := by
  unfold fin2Basis1; rfl
@[simp] theorem fin2Basis2_pair : fin2Basis2.pair = 1 := by unfold fin2Basis2; rfl
@[simp] theorem fin2Basis2_slot (i : Fin 2) :
    fin2Basis2.slot i = if i = 0 then some 0 else some 1 := by unfold fin2Basis2; rfl
@[simp] theorem fin2Basis3_pair : fin2Basis3.pair = 1 := by unfold fin2Basis3; rfl
@[simp] theorem fin2Basis3_slot (i : Fin 2) :
    fin2Basis3.slot i = if i = 0 then some 1 else some 0 := by unfold fin2Basis3; rfl
@[simp] theorem fin2Basis4_pair : fin2Basis4.pair = 1 := by unfold fin2Basis4; rfl
@[simp] theorem fin2Basis4_slot (i : Fin 2) : fin2Basis4.slot i = some 1 := by
  unfold fin2Basis4; rfl

private lemma fin2Basis_pairTensor2 {D : ℕ} (v : Fin 2 → EuclideanSpace ℝ (Fin D))
    (α : Fin 2 → Fin D) :
    pairTensor2 ℝ v fin2Basis1 α = v 0 (α 0) * v 0 (α 1) ∧
    pairTensor2 ℝ v fin2Basis2 α = v 0 (α 0) * v 1 (α 1) ∧
    pairTensor2 ℝ v fin2Basis3 α = v 1 (α 0) * v 0 (α 1) ∧
    pairTensor2 ℝ v fin2Basis4 α = v 1 (α 0) * v 1 (α 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpt : pairTensor ℝ fin2Basis1.pair fin2Basis1.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp
    have hf : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis1.pair x = x) = Finset.univ := by
      ext x; simp
    rw [pairTensor2_def, hpt, one_mul, hf, Fin.prod_univ_two]
    simp [fixedSlot_def]
  · have hpt : pairTensor ℝ fin2Basis2.pair fin2Basis2.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp
    have hf : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis2.pair x = x) = Finset.univ := by
      ext x; simp
    rw [pairTensor2_def, hpt, one_mul, hf, Fin.prod_univ_two]
    simp [fixedSlot_def]
  · have hpt : pairTensor ℝ fin2Basis3.pair fin2Basis3.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp
    have hf : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis3.pair x = x) = Finset.univ := by
      ext x; simp
    rw [pairTensor2_def, hpt, one_mul, hf, Fin.prod_univ_two]
    simp [fixedSlot_def]
  · have hpt : pairTensor ℝ fin2Basis4.pair fin2Basis4.involutive D α = 1 := by
      rw [pairTensor_eq_ite]; simp
    have hf : (Finset.univ.filter fun x : Fin 2 ↦ fin2Basis4.pair x = x) = Finset.univ := by
      ext x; simp
    rw [pairTensor2_def, hpt, one_mul, hf, Fin.prod_univ_two]
    simp [fixedSlot_def]

/-! ### Section 7.1: External edges (`\label{sectextedge}`, `\label{exextedge}`) -/

private def addExtEdge {Vext Vint E I C : Type*} (u v : Vext) (ν : ℝ)
    (kind : PropagatorKind) (k : ℕ) (G : SpinFeynmanGraph Vext Vint E I C) :
    E ⊕ Unit → SpinEdge (Vext ⊕ Vint)
  | Sum.inl e => G.edge e
  | Sum.inr () => ⟨Sum.inl u, Sum.inl v, ν, kind, k⟩

private def addExtWiring {Vext Vint E I C : Type*} (u v : Vext) (ν : ℝ)
    (kind : PropagatorKind) (k : ℕ) (G : SpinFeynmanGraph Vext Vint E I C) :
    (Σ e : E ⊕ Unit, Fin ((addExtEdge u v ν kind k G e).spin)) ≃ (I ⊕ Fin k) ⊕ (C × Bool) where
  toFun s := match s with
    | ⟨Sum.inl e, j⟩ => match G.wiring ⟨e, j⟩ with
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr p => Sum.inr p
    | ⟨Sum.inr (), j⟩ => Sum.inl (Sum.inr j)
  invFun s := match s with
    | Sum.inl (Sum.inl i) => ⟨Sum.inl (G.wiring.symm (Sum.inl i)).1,
        (G.wiring.symm (Sum.inl i)).2⟩
    | Sum.inl (Sum.inr j) => ⟨Sum.inr (), j⟩
    | Sum.inr p => ⟨Sum.inl (G.wiring.symm (Sum.inr p)).1, (G.wiring.symm (Sum.inr p)).2⟩
  left_inv s := by
    rcases s with ⟨e | _, j⟩
    · dsimp only
      rcases h : G.wiring ⟨e, j⟩ with i | p
      · dsimp only
        have hp := G.wiring.symm_apply_eq.mpr h.symm
        rcases q : G.wiring.symm (Sum.inl i) with ⟨e', j'⟩; rw [q] at hp
        have he' : e' = e := congrArg Sigma.fst hp
        subst he'
        have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp hp).2
        subst hj'; rfl
      · dsimp only
        have hp := G.wiring.symm_apply_eq.mpr h.symm
        rcases q : G.wiring.symm (Sum.inr p) with ⟨e', j'⟩; rw [q] at hp
        have he' : e' = e := congrArg Sigma.fst hp
        subst he'
        have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp hp).2
        subst hj'; rfl
    · rfl
  right_inv s := by
    rcases s with (i | j) | p
    · dsimp only; simp [G.wiring.apply_symm_apply]
    · rfl
    · dsimp only; simp [G.wiring.apply_symm_apply]

/-- Adjoins a new external edge `u ↦ v` of weight `ν`, kind `kind`, and spin `k` (`gft2.tex:800`).
-/
def addExternalEdge {Vext Vint E I C : Type*} (G : SpinFeynmanGraph Vext Vint E I C)
    (u v : Vext) (ν : ℝ) (kind : PropagatorKind) (k : ℕ) :
    SpinFeynmanGraph Vext Vint (E ⊕ Unit) (I ⊕ Fin k) C where
  edge := addExtEdge u v ν kind k G
  wiring := addExtWiring u v ν kind k G

@[simp] theorem addExternalEdge_edge_inl {Vext Vint E I C : Type*}
    (G : SpinFeynmanGraph Vext Vint E I C) (u v : Vext) (ν : ℝ) (kind : PropagatorKind) (k : ℕ)
    (e : E) : (addExternalEdge G u v ν kind k).edge (Sum.inl e) = G.edge e := by
  unfold addExternalEdge; rfl

@[simp] theorem addExternalEdge_edge_inr {Vext Vint E I C : Type*}
    (G : SpinFeynmanGraph Vext Vint E I C) (u v : Vext) (ν : ℝ) (kind : PropagatorKind) (k : ℕ)
    (x : Unit) : (addExternalEdge G u v ν kind k).edge (Sum.inr x) =
      ⟨Sum.inl u, Sum.inl v, ν, kind, k⟩ := by
  unfold addExternalEdge; rfl

/-- Superficial scaling weight increases by `ν` upon adding an external edge. -/
theorem scalingWeight_addExternalEdge {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] (G : SpinFeynmanGraph Vext Vint E I C) (u v : Vext) (ν : ℝ)
    (kind : PropagatorKind) (k : ℕ) :
    scalingWeight D (addExternalEdge G u v ν kind k) = scalingWeight D G + ν := by
  simp only [scalingWeight_def, Fintype.sum_sum_type, Fintype.sum_unique,
    addExternalEdge_edge_inl, addExternalEdge_edge_inr]
  ring

/-- Three-point integral factors out an external-edge propagator (`gft2.tex:801`). -/
theorem threePointIntegral_addExternalEdge {Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (u v : Fin 3) (ν : ℝ) (kind : PropagatorKind) (k : ℕ)
    (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) (β : Fin k → Fin D) :
    threePointIntegral D (addExternalEdge G u v ν kind k) z₀ z₁ z₂ (Sum.elim α β) =
      edgePropagator kind D ν β (![z₀, z₁, z₂] u) (![z₀, z₁, z₂] v) *
        threePointIntegral D G z₀ z₁ z₂ α := by
  rw [threePointIntegral_def, threePointIntegral_def, feynmanIntegral_def, feynmanIntegral_def]
  have hint : ∀ x : Vint → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand D (addExternalEdge G u v ν kind k) ![z₀, z₁, z₂] (Sum.elim α β) x =
        edgePropagator kind D ν β (![z₀, z₁, z₂] u) (![z₀, z₁, z₂] v) *
          feynmanIntegrand D G ![z₀, z₁, z₂] α x := fun x ↦ by
    rw [feynmanIntegrand_def, feynmanIntegrand_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Fintype.prod_sum_type, mul_comm, Fintype.prod_unique]
    congr 1
    · have hsp : edgeSpinIndices (addExternalEdge G u v ν kind k) (Sum.elim α β) γ
          (Sum.inr default) = β := by
        dsimp only [addExternalEdge, addExtWiring]
        funext j; rw [edgeSpinIndices_def]; rfl
      change edgePropagator kind D ν (edgeSpinIndices (addExternalEdge G u v ν kind k)
        (Sum.elim α β) γ (Sum.inr default)) (![z₀, z₁, z₂] u) (![z₀, z₁, z₂] v) = _
      rw [hsp]; rfl
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      have hsp : edgeSpinIndices (addExternalEdge G u v ν kind k) (Sum.elim α β) γ (Sum.inl e) =
          edgeSpinIndices G α γ e := by
        funext j
        have hG : (addExternalEdge G u v ν kind k).wiring ⟨Sum.inl e, j⟩ =
            match G.wiring ⟨e, (j : Fin (G.edge e).spin)⟩ with
            | Sum.inl i => Sum.inl (Sum.inl i)
            | Sum.inr p => Sum.inr p := rfl
        have hr : edgeSpinIndices G α γ e (j : Fin (G.edge e).spin) =
            match G.wiring ⟨e, (j : Fin (G.edge e).spin)⟩ with
            | Sum.inl i => α i
            | Sum.inr (c, _) => γ c := edgeSpinIndices_def G α γ e j
        change edgeSpinIndices (addExternalEdge G u v ν kind k) (Sum.elim α β) γ (Sum.inl e) j =
          edgeSpinIndices G α γ e (j : Fin (G.edge e).spin)
        rw [edgeSpinIndices_def, hG, hr]
        rcases G.wiring ⟨e, (j : Fin (G.edge e).spin)⟩ with i | p <;> rfl
      change edgePropagator (G.edge e).kind D (G.edge e).weight
        (edgeSpinIndices (addExternalEdge G u v ν kind k) (Sum.elim α β) γ (Sum.inl e))
        (Sum.elim ![z₀, z₁, z₂] x (G.edge e).src)
        (Sum.elim ![z₀, z₁, z₂] x (G.edge e).dst) = _
      rw [hsp]; rfl
  simp_rw [hint, MeasureTheory.integral_const_mul]; ring

/-- Graphical function factorization under adjoining an external edge (`gft2.tex:801`). -/
theorem graphicalFunction_addExternalEdge {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D)
    [Fintype Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (u v : Fin 3) (ν : ℝ)
    (kind : PropagatorKind) (k : ℕ) (z : ℂ) (α : I → Fin D) (β : Fin k → Fin D) :
    graphicalFunction D hD (addExternalEdge G u v ν kind k) z (Sum.elim α β) =
      edgePropagator kind D ν β (![0, frameZ1 D hD, frameZ2 D hD z] u)
        (![0, frameZ1 D hD, frameZ2 D hD z] v) * graphicalFunction D hD G z α := by
  rw [graphicalFunction_def, graphicalFunction_def]
  exact threePointIntegral_addExternalEdge D G u v ν kind k 0 (frameZ1 D hD) (frameZ2 D hD z) α β

/-- Frame propagator for an external spin-1 edge from `1` to `z` (`\label{exextedge}`,
`gft2.tex:807`). -/
theorem numPropagator_frameZ1_frameZ2_fin1 {D : ℕ} (hD : 2 ≤ D) (ν : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (β : Fin D) :
    numPropagator D ν (fun _ : Fin 1 ↦ β) (frameZ1 D hD) (frameZ2 D hD z) =
      (frameZ2 D hD z β - frameZ1 D hD β) *
        (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ (-(lambdaDim D * ν + 1 / 2)) := by
  have hne : frameZ1 D hD ≠ frameZ2 D hD z := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v ⟨1, by omega⟩) h
    simp at h1; exact hz h1.symm
  rw [numPropagator_of_ne D ν _ hne, Fin.prod_univ_one]
  have hnorm : ‖frameZ2 D hD z - frameZ1 D hD‖ =
      Real.sqrt (((z - 1) * (starRingEnd ℂ z - 1)).re) := by
    have hsq := norm_sq_frameZ2_sub_frameZ1 D hD z
    rw [norm_frameZ1, one_pow, div_one] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hpos : 0 ≤ ((z - 1) * (starRingEnd ℂ z - 1)).re := by
    have hsq := norm_sq_frameZ2_sub_frameZ1 D hD z
    rw [norm_frameZ1, one_pow, div_one] at hsq
    rw [← hsq]; exact sq_nonneg _
  rw [hnorm, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos]
  congr 2; push_cast; ring

/-- $1 \times 2$ contraction matrix for an external spin-1 edge (`\label{exextedge}`,
`gft2.tex:820`). -/
def exExtEdgeContractMat (D : ℕ) (ν : ℝ) (z : ℂ) : Matrix (Fin 1) (Fin 2) ℝ :=
  let den := 2 * (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ (lambdaDim D * ν + 1 / 2)
  !![((z + starRingEnd ℂ z - 2).re) / den,
     ((2 * z * starRingEnd ℂ z - z - starRingEnd ℂ z).re) / den]

/-- $5 \times 2$ extension matrix for an external spin-1 edge on spin-1 graphical functions
(`gft2.tex:832`). -/
def exExtEdgeExtendMat (D : ℕ) (ν : ℝ) (z : ℂ) : Matrix (Fin 5) (Fin 2) ℝ :=
  let pre := (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ (-(lambdaDim D * ν + 1 / 2))
  !![0, 0; -pre, 0; pre, 0; 0, -pre; 0, pre]

/-- Contraction of a spin-1 graphical function with external spin-1 edge $Q_\nu^\beta(1, z)$
(`gft2.tex:816--821`). -/
theorem exExtEdge_contract_spin1 {D : ℕ} (hD : 2 ≤ D) (ν : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (f₁ f₂ : ℝ) :
    (∑ β : Fin D, (f₁ * frameZ1 D hD β + f₂ * frameZ2 D hD z β) *
        numPropagator D ν (fun _ : Fin 1 ↦ β) (frameZ1 D hD) (frameZ2 D hD z)) =
      exExtEdgeContractMat D ν z 0 0 * f₁ + exExtEdgeContractMat D ν z 0 1 * f₂ := by
  have hpos : 0 < ((z - 1) * (starRingEnd ℂ z - 1)).re := by
    have hsq : ((z - 1) * (starRingEnd ℂ z - 1)).re = (z.re - 1) ^ 2 + z.im ^ 2 := by
      simp; ring
    rw [hsq]; positivity
  have hc : (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ (-(lambdaDim D * ν + 1 / 2)) =
      ((((z - 1) * (starRingEnd ℂ z - 1)).re) ^ (lambdaDim D * ν + 1 / 2))⁻¹ :=
    Real.rpow_neg hpos.le (lambdaDim D * ν + 1 / 2)
  simp_rw [numPropagator_frameZ1_frameZ2_fin1 hD ν hz]
  have hs11 : (∑ β : Fin D, frameZ1 D hD β * frameZ1 D hD β) = 1 := by
    have h := inner_frameZ1 D hD
    rwa [PiLp.inner_apply, Finset.sum_congr rfl (fun μ _ ↦ by
      rw [RCLike.inner_apply, conj_trivial])] at h
  have hs12 : (∑ β : Fin D, frameZ1 D hD β * frameZ2 D hD z β) =
      ((z + starRingEnd ℂ z) / 2).re := by
    have h := inner_frameZ1_frameZ2 D hD z
    rwa [PiLp.inner_apply, Finset.sum_congr rfl (fun μ _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, mul_comm])] at h
  have hs22 : (∑ β : Fin D, frameZ2 D hD z β * frameZ2 D hD z β) =
      (z * starRingEnd ℂ z).re := by
    have h := inner_frameZ2 D hD z
    rwa [PiLp.inner_apply, Finset.sum_congr rfl (fun μ _ ↦ by
      rw [RCLike.inner_apply, conj_trivial])] at h
  have hsum : (∑ β : Fin D, (f₁ * frameZ1 D hD β + f₂ * frameZ2 D hD z β) *
        ((frameZ2 D hD z β - frameZ1 D hD β) *
          (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ (-(lambdaDim D * ν + 1 / 2)))) =
      (f₁ * ((∑ β : Fin D, frameZ1 D hD β * frameZ2 D hD z β) -
          (∑ β : Fin D, frameZ1 D hD β * frameZ1 D hD β)) +
        f₂ * ((∑ β : Fin D, frameZ2 D hD z β * frameZ2 D hD z β) -
          (∑ β : Fin D, frameZ1 D hD β * frameZ2 D hD z β))) *
          (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ (-(lambdaDim D * ν + 1 / 2)) := by
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
    simp_rw [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; ring
  rw [hsum, hs11, hs12, hs22, hc]
  have hr1 : (z + starRingEnd ℂ z - 2).re = 2 * (((z + starRingEnd ℂ z) / 2).re - 1) := by
    simp; ring
  have hr2 : (2 * z * starRingEnd ℂ z - z - starRingEnd ℂ z).re =
      2 * ((z * starRingEnd ℂ z).re - ((z + starRingEnd ℂ z) / 2).re) := by
    simp; ring
  simp only [exExtEdgeContractMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hr1, hr2]; ring

/-- Extension of a spin-1 graphical function by external spin-1 edge $Q_\nu^{\alpha_1}(1, z)$ in
the spin-2 pair-partition basis `fin2Basis0..fin2Basis4` (`gft2.tex:824--837`). -/
theorem exExtEdge_extend_spin2 {D : ℕ} (hD : 2 ≤ D) (ν : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (f₁ f₂ : ℝ) (α : Fin 2 → Fin D) :
    (f₁ * frameZ1 D hD (α 0) + f₂ * frameZ2 D hD z (α 0)) *
        numPropagator D ν (fun _ : Fin 1 ↦ α 1) (frameZ1 D hD) (frameZ2 D hD z) =
      (exExtEdgeExtendMat D ν z 0 0 * f₁ + exExtEdgeExtendMat D ν z 0 1 * f₂) *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis0 α +
        (exExtEdgeExtendMat D ν z 1 0 * f₁ + exExtEdgeExtendMat D ν z 1 1 * f₂) *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis1 α +
        (exExtEdgeExtendMat D ν z 2 0 * f₁ + exExtEdgeExtendMat D ν z 2 1 * f₂) *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis2 α +
        (exExtEdgeExtendMat D ν z 3 0 * f₁ + exExtEdgeExtendMat D ν z 3 1 * f₂) *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis3 α +
        (exExtEdgeExtendMat D ν z 4 0 * f₁ + exExtEdgeExtendMat D ν z 4 1 * f₂) *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] fin2Basis4 α := by
  let pre := (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ (-(lambdaDim D * ν + 1 / 2))
  have h00 : exExtEdgeExtendMat D ν z 0 0 = 0 := rfl
  have h01 : exExtEdgeExtendMat D ν z 0 1 = 0 := rfl
  have h10 : exExtEdgeExtendMat D ν z 1 0 = -pre := rfl
  have h11 : exExtEdgeExtendMat D ν z 1 1 = 0 := rfl
  have h20 : exExtEdgeExtendMat D ν z 2 0 = pre := rfl
  have h21 : exExtEdgeExtendMat D ν z 2 1 = 0 := rfl
  have h30 : exExtEdgeExtendMat D ν z 3 0 = 0 := rfl
  have h31 : exExtEdgeExtendMat D ν z 3 1 = -pre := rfl
  have h40 : exExtEdgeExtendMat D ν z 4 0 = 0 := rfl
  have h41 : exExtEdgeExtendMat D ν z 4 1 = pre := rfl
  obtain ⟨hp1, hp2, hp3, hp4⟩ := fin2Basis_pairTensor2 ![frameZ1 D hD, frameZ2 D hD z] α
  rw [numPropagator_frameZ1_frameZ2_fin1 hD ν hz (α 1), hp1, hp2, hp3, hp4,
    h00, h01, h10, h11, h20, h21, h30, h31, h40, h41]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change (f₁ * frameZ1 D hD (α 0) + f₂ * frameZ2 D hD z (α 0)) *
      ((frameZ2 D hD z (α 1) - frameZ1 D hD (α 1)) * pre) = _
  ring

/-! ### Section 7.2: Permutation of external vertices (`\label{sectpermute}`, `\label{expermext}`)
-/

private def permuteExtWiring {Vext Vint E I C : Type*} (_σ : Equiv.Perm Vext)
    (G : SpinFeynmanGraph Vext Vint E I C) :
    (Σ e : E, Fin (G.edge e).spin) ≃ I ⊕ (C × Bool) := G.wiring

/-- Relabeling external vertices of a spin Feynman graph by `σ : Equiv.Perm Vext`. -/
def permuteExternal {Vext Vint E I C : Type*} (G : SpinFeynmanGraph Vext Vint E I C)
    (σ : Equiv.Perm Vext) : SpinFeynmanGraph Vext Vint E I C where
  edge e := ⟨Sum.map σ id (G.edge e).src, Sum.map σ id (G.edge e).dst,
    (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩
  wiring := permuteExtWiring σ G

@[simp] theorem permuteExternal_edge {Vext Vint E I C : Type*}
    (G : SpinFeynmanGraph Vext Vint E I C) (σ : Equiv.Perm Vext) (e : E) :
    (permuteExternal G σ).edge e =
      ⟨Sum.map σ id (G.edge e).src, Sum.map σ id (G.edge e).dst,
        (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩ := by
  unfold permuteExternal; rfl

@[simp] theorem scalingWeight_permuteExternal {Vext Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] (G : SpinFeynmanGraph Vext Vint E I C) (σ : Equiv.Perm Vext) :
    scalingWeight D (permuteExternal G σ) = scalingWeight D G := by
  rw [scalingWeight_def, scalingWeight_def]; unfold permuteExternal; rfl

/-- Relabeling external vertices permutes the evaluation points inversely (`gft2.tex:843--872`).
-/
theorem threePointIntegral_permuteExternal {Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    feynmanIntegral D (permuteExternal G σ) (z ∘ σ.symm) α = feynmanIntegral D G z α := by
  rw [feynmanIntegral_def, feynmanIntegral_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [feynmanIntegrand_def, feynmanIntegrand_def]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  have hpos : ∀ u : Fin 3 ⊕ Vint,
      Sum.elim (z ∘ σ.symm) x (Sum.map σ id u) = Sum.elim z x u := by
    rintro (v | w) <;> simp
  have hsp : edgeSpinIndices (permuteExternal G σ) α γ e = edgeSpinIndices G α γ e := by
    dsimp only [permuteExternal, permuteExtWiring]
    funext j; rw [edgeSpinIndices_def, edgeSpinIndices_def]
  change edgePropagator (G.edge e).kind D (G.edge e).weight
    (edgeSpinIndices (permuteExternal G σ) α γ e)
    (Sum.elim (z ∘ σ.symm) x (Sum.map σ id (G.edge e).src))
    (Sum.elim (z ∘ σ.symm) x (Sum.map σ id (G.edge e).dst)) = _
  rw [hpos, hpos, hsp]; rfl

/-- Shift-reflection identity for swapping external vertices $0$ and $1$ (`gft2.tex:843`):
$A_G^\alpha(0, z_1, z_2) = (-1)^{|I|} A_G^\alpha(z_1, 0, z_1 - z_2)$. -/
theorem threePointIntegral_swap01_shift {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype I] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    threePointIntegral D G 0 z₁ z₂ α =
      (-1 : ℝ) ^ Fintype.card I * threePointIntegral D G z₁ 0 (z₁ - z₂) α := by
  have hvec : (![0, z₁, z₂] : Fin 3 → EuclideanSpace ℝ (Fin D)) =
      fun v ↦ z₁ - ![z₁, 0, z₁ - z₂] v := by
    ext v μ; fin_cases v <;> simp
  rw [threePointIntegral_def, threePointIntegral_def, hvec, feynmanIntegral_sub_left]

/-- External label swap $0 \leftrightarrow 1$ transforms graphical functions by $z \mapsto 1 - z$
and $(-1)^{|I|}$ (`gft2.tex:849`). -/
theorem graphicalFunction_swap01 {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D) [Fintype Vint]
    [Fintype E] [Fintype I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (z : ℂ) (α : I → Fin D) :
    graphicalFunction D hD G z α =
      (-1 : ℝ) ^ Fintype.card I *
        graphicalFunction D hD (permuteExternal G (Equiv.swap 0 1)) (1 - z) α := by
  rw [graphicalFunction_def, graphicalFunction_def, threePointIntegral_swap01_shift]
  congr 1
  have hsub : frameZ1 D hD - frameZ2 D hD z = frameZ2 D hD (1 - z) := by
    ext μ; rw [PiLp.sub_apply, frameZ1_apply, frameZ2_apply, frameZ2_apply]; simp
    split_ifs <;> ring
  have hs0 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
  have hs1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
  have hs2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
  have hperm : (![0, frameZ1 D hD, frameZ2 D hD (1 - z)] : Fin 3 → EuclideanSpace ℝ (Fin D)) =
      (![frameZ1 D hD, 0, frameZ2 D hD (1 - z)] ∘ (Equiv.swap (0 : Fin 3) 1).symm) := by
    funext v; fin_cases v
    · exact show _ = ![frameZ1 D hD, 0, frameZ2 D hD (1 - z)] ((Equiv.swap (0 : Fin 3) 1).symm 0) by
        rw [hs0]; rfl
    · exact show _ = ![frameZ1 D hD, 0, frameZ2 D hD (1 - z)] ((Equiv.swap (0 : Fin 3) 1).symm 1) by
        rw [hs1]; rfl
    · exact show _ = ![frameZ1 D hD, 0, frameZ2 D hD (1 - z)] ((Equiv.swap (0 : Fin 3) 1).symm 2) by
        rw [hs2]; rfl
  rw [threePointIntegral_def, threePointIntegral_def, hsub, hperm,
    threePointIntegral_permuteExternal]

/-- Spin-1 $0 \leftrightarrow 1$ involution matrix $\begin{pmatrix}-1 & -1 \\ 0 & 1\end{pmatrix}$
(`gft2.tex:861`). -/
def swap01Spin1Mat : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 0, 1]

@[simp] theorem swap01Spin1Mat_sq : swap01Spin1Mat * swap01Spin1Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap01Spin1Mat, Matrix.mul_apply]

/-- Explicit spin-1 `0 ↔ 1` graphical-function transformation (`gft2.tex:857--865`). -/
theorem graphicalFunction_swap01_spin1 {D : ℕ} (hD : 2 ≤ D) (z : ℂ) (f₁ f₂ : ℂ → ℝ)
    (α : Fin 1 → Fin D) :
    -(f₁ (1 - z) * frameZ1 D hD (α 0) +
        f₂ (1 - z) * (frameZ1 D hD (α 0) - frameZ2 D hD z (α 0))) =
      (swap01Spin1Mat 0 0 * f₁ (1 - z) + swap01Spin1Mat 0 1 * f₂ (1 - z)) * frameZ1 D hD (α 0) +
        (swap01Spin1Mat 1 0 * f₁ (1 - z) + swap01Spin1Mat 1 1 * f₂ (1 - z)) *
          frameZ2 D hD z (α 0) := by
  simp only [swap01Spin1Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end Papers.arxiv_2504_05850
end
