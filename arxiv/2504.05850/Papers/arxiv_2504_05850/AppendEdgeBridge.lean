module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.GraphicalSymmetries
public import Papers.arxiv_2504_05850.LaplaceInversion
public import Papers.arxiv_2504_05850.PropagatorIdentities

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appending a Weight-1 Edge, Green's Identity, and Coordinate Derivatives

Formalizes the graph operation and first-order coordinate correspondences from Section 8.1
(`gft2.tex:917--1011`, Figure 1 `axofig4`) of `arXiv:2504.05850v2`:

* `appendWeightOneEdgeGraph`: converts external vertex `z` (`2 : Fin 3`) into an internal vertex
  and attaches a scalar weight-1 edge to the new external vertex `z` (`axofig4`), shifting
  `scalingWeight` by `-1 / λ` and factoring `threePointIntegral`.
* Distributional Green's identity (`\label{Qdelta}`, `gft2.tex:932`) pairing
  `threePointIntegral D (appendWeightOneEdgeGraph G)` with `euclidLaplacian D φ`.
* Complex Laplacian `euclidLaplacianC`, invariant tensor ansatz `tensorAnsatz` /
  `threePointAnsatz`, and the coordinate-derivative formulas `\label{pz2}` (`gft2.tex:994`) and
  `\label{pz0}` (`gft2.tex:1010`).

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 8.1
(`\label{fig:append}`, `\label{pz2}`, `\label{pz0}`, lines 917--1011).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set Complex
open scoped RealInnerProductSpace Topology BigOperators ContDiff

/-! ### 1. Appending a scalar weight-1 edge (`\label{fig:append}`, `axofig4`) -/

/-- Vertex map sending old external vertex `2` (`z`) to internal `none` and old internal vertices
`v` to `some v`. -/
def appendVtxMap {Vint : Type*} : Fin 3 ⊕ Vint → Fin 3 ⊕ Option Vint
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inl 1
  | Sum.inl 2 => Sum.inr none
  | Sum.inr v => Sum.inr (some v)

@[simp] theorem appendVtxMap_inl_zero {Vint : Type*} :
    appendVtxMap (Vint := Vint) (Sum.inl 0) = Sum.inl 0 := by unfold appendVtxMap; rfl

@[simp] theorem appendVtxMap_inl_one {Vint : Type*} :
    appendVtxMap (Vint := Vint) (Sum.inl 1) = Sum.inl 1 := by unfold appendVtxMap; rfl

@[simp] theorem appendVtxMap_inl_two {Vint : Type*} :
    appendVtxMap (Vint := Vint) (Sum.inl 2) = Sum.inr none := by unfold appendVtxMap; rfl

@[simp] theorem appendVtxMap_inr {Vint : Type*} (v : Vint) :
    appendVtxMap (Sum.inr v) = Sum.inr (some v) := by unfold appendVtxMap; rfl

private def appendEdgeFun {Vint E I C : Type*}
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    E ⊕ Unit → SpinEdge (Fin 3 ⊕ Option Vint)
  | Sum.inl e => ⟨appendVtxMap (G.edge e).src, appendVtxMap (G.edge e).dst,
      (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩
  | Sum.inr () => ⟨Sum.inr none, Sum.inl 2, 1, .numerator, 0⟩

private def appendWiring {Vint E I C : Type*}
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    (Σ e : E ⊕ Unit, Fin ((appendEdgeFun G e).spin)) ≃ I ⊕ (C × Bool) where
  toFun s := match s with
    | ⟨Sum.inl e, j⟩ => G.wiring ⟨e, j⟩
    | ⟨Sum.inr (), j⟩ => Fin.elim0 j
  invFun s := ⟨Sum.inl (G.wiring.symm s).1, (G.wiring.symm s).2⟩
  left_inv s := by
    rcases s with ⟨e | _, j⟩
    · dsimp only
      rcases q : G.wiring.symm (G.wiring ⟨e, j⟩) with ⟨e', j'⟩
      have h' : (⟨e', j'⟩ : Σ e : E, Fin (G.edge e).spin) = ⟨e, j⟩ := by
        simpa [q] using G.wiring.symm_apply_apply ⟨e, j⟩
      have he' : e' = e := congrArg Sigma.fst h'
      subst he'
      have hj' : j' = j := eq_of_heq (Sigma.ext_iff.mp h').2
      subst hj'; rfl
    · exact Fin.elim0 j
  right_inv s := by dsimp only; exact G.wiring.apply_symm_apply s

/-- Graph $G_1$ obtained by converting external vertex `z` (`2 : Fin 3`) into an internal vertex
and attaching a new scalar weight-1 edge to the new external vertex `z` (`\label{fig:append}`,
`gft2.tex:920--929`). -/
def appendWeightOneEdgeGraph {Vint E I C : Type*}
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    SpinFeynmanGraph (Fin 3) (Option Vint) (E ⊕ Unit) I C where
  edge := appendEdgeFun G
  wiring := appendWiring G

@[simp] theorem appendWeightOneEdgeGraph_edge_inl {Vint E I C : Type*}
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (e : E) :
    (appendWeightOneEdgeGraph G).edge (Sum.inl e) =
      ⟨appendVtxMap (G.edge e).src, appendVtxMap (G.edge e).dst,
        (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩ := by
  unfold appendWeightOneEdgeGraph; rfl

@[simp] theorem appendWeightOneEdgeGraph_edge_inr {Vint E I C : Type*}
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (u : Unit) :
    (appendWeightOneEdgeGraph G).edge (Sum.inr u) =
      ⟨Sum.inr none, Sum.inl 2, 1, .numerator, 0⟩ := by
  unfold appendWeightOneEdgeGraph; rfl

/-- Appending a weight-1 edge shifts the superficial scaling weight by `-1 / λ`
(`gft2.tex:926--932`). -/
theorem scalingWeight_appendWeightOneEdgeGraph {Vint E I C : Type*} {D : ℕ} (hD : D ≠ 2)
    [Fintype Vint] [Fintype E] (G : SpinFeynmanGraph (Fin 3) Vint E I C) :
    scalingWeight D (appendWeightOneEdgeGraph G) = scalingWeight D G - 1 / lambdaDim D := by
  have hlam : lambdaDim D ≠ 0 := lambdaDim_ne_zero hD
  rw [scalingWeight_def, scalingWeight_def, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), Fintype.card_option]
  simp only [appendWeightOneEdgeGraph_edge_inl, appendWeightOneEdgeGraph_edge_inr, Nat.cast_add,
    Nat.cast_one]
  field_simp [hlam]; ring

private def optionVtxEquiv (Vint : Type*) : Unit ⊕ Vint ≃ Option Vint where
  toFun s := match s with | Sum.inl () => none | Sum.inr v => some v
  invFun o := match o with | none => Sum.inl () | some v => Sum.inr v
  left_inv s := by rcases s with _ | _ <;> rfl
  right_inv o := by cases o <;> rfl

private def optionArrowMeasEquiv (Vint E' : Type*) [MeasurableSpace E'] :
    (Option Vint → E') ≃ᵐ E' × (Vint → E') :=
  (MeasurableEquiv.piCongrLeft (fun _ : Option Vint ↦ E') (optionVtxEquiv Vint)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Vint ↦ E')).trans
      ((MeasurableEquiv.funUnique Unit E').prodCongr (MeasurableEquiv.refl _)))

private lemma optionArrow_measurePreserving {Vint : Type*} [Fintype Vint] {D : ℕ} :
    MeasurePreserving (optionArrowMeasEquiv Vint (EuclideanSpace ℝ (Fin D)))
      volume (volume.prod volume) := by
  classical
  have mp1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Option Vint ↦ EuclideanSpace ℝ (Fin D))
        (optionVtxEquiv Vint)).symm volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Option Vint ↦ EuclideanSpace ℝ (Fin D)) (optionVtxEquiv Vint)).symm
  have mp2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Vint ↦ EuclideanSpace ℝ (Fin D)))
      volume volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
      (fun _ : Unit ⊕ Vint ↦ EuclideanSpace ℝ (Fin D))
  have mp3 : MeasurePreserving
      ((MeasurableEquiv.funUnique Unit (EuclideanSpace ℝ (Fin D))).prodCongr
        (MeasurableEquiv.refl (Vint → EuclideanSpace ℝ (Fin D))))
      volume (volume.prod volume) := by
    have h := (MeasureTheory.volume_preserving_funUnique Unit (EuclideanSpace ℝ (Fin D))).prod
      (MeasurePreserving.id (volume : Measure (Vint → EuclideanSpace ℝ (Fin D))))
    rwa [← Measure.volume_eq_prod] at h
  exact mp3.comp (mp2.comp mp1)

private lemma edgePropagator_cast_eq {kind : PropagatorKind} {D : ℕ} {w : ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (α₁ : Fin k₁ → Fin D) (α₂ : Fin k₂ → Fin D)
    (hα : ∀ (j₁ : Fin k₁) (j₂ : Fin k₂), j₁.1 = j₂.1 → α₁ j₁ = α₂ j₂)
    (x y : EuclideanSpace ℝ (Fin D)) :
    edgePropagator kind D w α₁ x y = edgePropagator kind D w α₂ x y := by
  subst hk
  exact congrArg (fun idx ↦ edgePropagator kind D w idx x y) (funext fun j ↦ hα j j rfl)

private lemma feynmanIntegrand_appendWeightOneEdgeGraph {Vint E I C : Type*} {D : ℕ}
    [Fintype E] [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D)
    (y : EuclideanSpace ℝ (Fin D)) (x : Vint → EuclideanSpace ℝ (Fin D)) :
    feynmanIntegrand D (appendWeightOneEdgeGraph G) ![z₀, z₁, z₂] α
        (fun o ↦ match o with | none => y | some v => x v) =
      numPropagator D 1 Fin.elim0 y z₂ * feynmanIntegrand D G ![z₀, z₁, y] α x := by
  rw [feynmanIntegrand_def, feynmanIntegrand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), mul_comm]
  congr 1
  · have hinr := appendWeightOneEdgeGraph_edge_inr G default
    have hkind : ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).kind = .numerator := by
      rw [hinr]
    have hw : ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).weight = 1 := by
      rw [hinr]
    have hsp : ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).spin = 0 := by
      rw [hinr]
    have hsrc : Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
        ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).src = y := by
      rw [hinr]; rfl
    have hdst : Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
        ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).dst = z₂ := by
      rw [hinr]; rfl
    change edgePropagator ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).kind D
        ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).weight
        (edgeSpinIndices (appendWeightOneEdgeGraph G) α γ (Sum.inr default))
        (Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
          ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).src)
        (Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
          ((appendWeightOneEdgeGraph G).edge (Sum.inr default)).dst) =
      numPropagator D 1 Fin.elim0 y z₂
    rw [hkind, hw, hsrc, hdst, edgePropagator_numerator]
    exact congrArg (fun p ↦ numPropagator D 1 p y z₂)
      (funext fun j ↦ False.elim (Nat.not_lt_zero j.1 (hsp ▸ j.2)))
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hinl := appendWeightOneEdgeGraph_edge_inl G e
    have hkind : ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).kind = (G.edge e).kind := by
      rw [hinl]
    have hw : ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).weight = (G.edge e).weight := by
      rw [hinl]
    have hsp : ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).spin = (G.edge e).spin := by
      rw [hinl]
    have hvtx : ∀ u : Fin 3 ⊕ Vint,
        Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
          (appendVtxMap u) = Sum.elim ![z₀, z₁, y] x u := fun u ↦ by
      rcases u with v | w
      · fin_cases v <;> rfl
      · rfl
    have hsrc : Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
        ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).src =
        Sum.elim ![z₀, z₁, y] x (G.edge e).src := by
      rw [hinl]; exact hvtx (G.edge e).src
    have hdst : Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
        ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).dst =
        Sum.elim ![z₀, z₁, y] x (G.edge e).dst := by
      rw [hinl]; exact hvtx (G.edge e).dst
    change edgePropagator ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).kind D
        ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).weight
        (edgeSpinIndices (appendWeightOneEdgeGraph G) α γ (Sum.inl e))
        (Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
          ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).src)
        (Sum.elim ![z₀, z₁, z₂] (fun o ↦ match o with | none => y | some v => x v)
          ((appendWeightOneEdgeGraph G).edge (Sum.inl e)).dst) =
      edgePropagator (G.edge e).kind D (G.edge e).weight (edgeSpinIndices G α γ e)
        (Sum.elim ![z₀, z₁, y] x (G.edge e).src) (Sum.elim ![z₀, z₁, y] x (G.edge e).dst)
    rw [hkind, hw, hsrc, hdst]
    refine edgePropagator_cast_eq hsp _ _ (fun j₁ j₂ hj ↦ ?_) _ _
    have hfin : (⟨j₁.1, by rw [← hsp]; exact j₁.2⟩ : Fin (G.edge e).spin) = j₂ :=
      Fin.ext hj
    rw [edgeSpinIndices_def, edgeSpinIndices_def, ← hfin]
    rfl

/-- Three-point integral representation of appending a weight-1 edge (`gft2.tex:926--932`):
$A_{G_1}^\alpha(z_0, z_1, z_2) = \pi^{-D/2} \int_{\mathbb{R}^D} Q^\emptyset_1(y, z_2)
A_G^\alpha(z_0, z_1, y) \, \mathrm{d}^D y$. -/
theorem threePointIntegral_appendWeightOneEdgeGraph {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin D))
    (α : I → Fin D)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin D) × (Vint → EuclideanSpace ℝ (Fin D)) ↦
      numPropagator D 1 Fin.elim0 p.1 z₂ * feynmanIntegrand D G ![z₀, z₁, p.1] α p.2)
      (volume.prod volume)) :
    threePointIntegral D (appendWeightOneEdgeGraph G) z₀ z₁ z₂ α =
      (Real.pi : ℝ) ^ (-(D : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin D),
          numPropagator D 1 Fin.elim0 y z₂ * threePointIntegral D G z₀ z₁ y α := by
  rw [threePointIntegral_def, feynmanIntegral_def, Fintype.card_option]
  have hmp : (∫ x : Option Vint → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand D (appendWeightOneEdgeGraph G) ![z₀, z₁, z₂] α x) =
      ∫ p : EuclideanSpace ℝ (Fin D) × (Vint → EuclideanSpace ℝ (Fin D)),
        numPropagator D 1 Fin.elim0 p.1 z₂ * feynmanIntegrand D G ![z₀, z₁, p.1] α p.2
        ∂(volume.prod volume) := by
    rw [← (optionArrow_measurePreserving (Vint := Vint) (D := D)).symm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hsymm : (optionArrowMeasEquiv Vint (EuclideanSpace ℝ (Fin D))).symm p =
        fun o ↦ match o with | none => p.1 | some v => p.2 v := by
      funext o
      change (Equiv.piCongrLeft (fun _ : Option Vint ↦ EuclideanSpace ℝ (Fin D))
          (optionVtxEquiv Vint))
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Vint ↦
          EuclideanSpace ℝ (Fin D))).symm
          ((MeasurableEquiv.funUnique Unit (EuclideanSpace ℝ (Fin D))).symm p.1, p.2)) o = _
      cases o with
      | none =>
        exact Equiv.piCongrLeft_apply_apply (fun _ : Option Vint ↦ EuclideanSpace ℝ (Fin D))
          (optionVtxEquiv Vint) _ (Sum.inl ())
      | some v =>
        exact Equiv.piCongrLeft_apply_apply (fun _ : Option Vint ↦ EuclideanSpace ℝ (Fin D))
          (optionVtxEquiv Vint) _ (Sum.inr v)
    dsimp only; rw [hsymm]
    exact feynmanIntegrand_appendWeightOneEdgeGraph G z₀ z₁ z₂ α p.1 p.2
  rw [hmp, integral_prod _ hint]
  simp_rw [threePointIntegral_def, feynmanIntegral_def, integral_const_mul]
  have hpi : (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * ((Fintype.card Vint + 1 : ℕ) : ℝ)) =
      (Real.pi : ℝ) ^ (-(D : ℝ) / 2) *
        (Real.pi : ℝ) ^ (-(D : ℝ) / 2 * (Fintype.card Vint : ℝ)) := by
    push_cast; rw [mul_add, mul_one, Real.rpow_add Real.pi_pos, mul_comm]
  rw [hpi]
  simp_rw [mul_left_comm (numPropagator D 1 Fin.elim0 _ z₂), integral_const_mul]
  ring

/-- Distributional Green's identity (`\label{Qdelta}`, `gft2.tex:932`):
$\int A_{G_1}^\alpha(z_0, z_1, z_2) \Delta\varphi(z_2) = -\frac{4}{\Gamma(\lambda)}
\int A_G^\alpha(z_0, z_1, z_2) \varphi(z_2)$ for all smooth compactly supported $\varphi$. -/
theorem integral_threePointIntegral_appendWeightOneEdgeGraph_mul_laplacian
    {Vint E I C : Type*} {D : ℕ} (hD : 3 ≤ D)
    [Fintype Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) (z₀ z₁ : EuclideanSpace ℝ (Fin D))
    (α : I → Fin D) {φ : EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ)
    (hint_y : ∀ z₂ ∈ tsupport φ,
      Integrable (fun p : EuclideanSpace ℝ (Fin D) × (Vint → EuclideanSpace ℝ (Fin D)) ↦
        numPropagator D 1 Fin.elim0 p.1 z₂ * feynmanIntegrand D G ![z₀, z₁, p.1] α p.2)
        (volume.prod volume))
    (hswap : Integrable (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      (numPropagator D 1 Fin.elim0 p.2 p.1 * threePointIntegral D G z₀ z₁ p.2 α) *
        euclidLaplacian D φ p.1)) :
    (∫ z₂ : EuclideanSpace ℝ (Fin D),
      threePointIntegral D (appendWeightOneEdgeGraph G) z₀ z₁ z₂ α * euclidLaplacian D φ z₂) =
      -(4 / Real.Gamma (lambdaDim D)) *
        ∫ z₂ : EuclideanSpace ℝ (Fin D), threePointIntegral D G z₀ z₁ z₂ α * φ z₂ := by
  have h1 : ∀ z₂, threePointIntegral D (appendWeightOneEdgeGraph G) z₀ z₁ z₂ α *
      euclidLaplacian D φ z₂ = (Real.pi : ℝ) ^ (-(D : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin D),
          (numPropagator D 1 Fin.elim0 y z₂ * threePointIntegral D G z₀ z₁ y α) *
            euclidLaplacian D φ z₂ := fun z₂ ↦ by
    by_cases hz₂ : z₂ ∈ tsupport φ
    · rw [threePointIntegral_appendWeightOneEdgeGraph G z₀ z₁ z₂ α (hint_y z₂ hz₂), mul_assoc,
        ← integral_mul_const]
    · have hΔ : euclidLaplacian D φ z₂ = 0 := by
        rw [euclidLaplacian_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : z₂ ∉ tsupport (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))) :=
          fun h ↦ hz₂ (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ)) h)
        rw [fderiv_of_notMem_tsupport ℝ hi]
        rfl
      simp [hΔ]
  simp_rw [h1, integral_const_mul]
  rw [integral_integral_swap hswap]
  have h2 : ∀ y : EuclideanSpace ℝ (Fin D),
      (Real.pi : ℝ) ^ (-(D : ℝ) / 2) * ∫ z₂ : EuclideanSpace ℝ (Fin D),
        (numPropagator D 1 Fin.elim0 y z₂ * threePointIntegral D G z₀ z₁ y α) *
          euclidLaplacian D φ z₂ =
      threePointIntegral D G z₀ z₁ y α *
        (-(4 / Real.Gamma (lambdaDim D)) * φ y) := fun y ↦ by
    have hr : (∫ z₂ : EuclideanSpace ℝ (Fin D),
        (numPropagator D 1 Fin.elim0 y z₂ * threePointIntegral D G z₀ z₁ y α) *
          euclidLaplacian D φ z₂) =
        threePointIntegral D G z₀ z₁ y α *
          ∫ z₂ : EuclideanSpace ℝ (Fin D),
            numPropagator D 1 Fin.elim0 y z₂ * euclidLaplacian D φ z₂ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z₂ ↦ by ring)
    rw [hr, mul_left_comm, integral_numPropagator_one_mul_laplacian hD hφ hsupp y]
  rw [← integral_const_mul]
  simp_rw [h2, mul_left_comm _ (-(4 / Real.Gamma (lambdaDim D))), integral_const_mul]

/-! ### 2. Complex Euclidean Laplacian and Invariant Tensor Ansatz -/

/-- Complex-valued Euclidean Laplacian $\Delta_{\mathbb{R}^D} f(y) = \sum_{\mu=0}^{D-1}
\partial_\mu^2 f(y)$. -/
def euclidLaplacianC (D : ℕ) (f : EuclideanSpace ℝ (Fin D) → ℂ)
    (y : EuclideanSpace ℝ (Fin D)) : ℂ :=
  ∑ i : Fin D,
    fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) y
      (EuclideanSpace.single i (1 : ℝ))

theorem euclidLaplacianC_def (D : ℕ) (f : EuclideanSpace ℝ (Fin D) → ℂ)
    (y : EuclideanSpace ℝ (Fin D)) :
    euclidLaplacianC D f y =
      ∑ i : Fin D,
        fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) y
          (EuclideanSpace.single i (1 : ℝ)) := by
  unfold euclidLaplacianC; rfl

/-- Real-to-complex compatibility of `euclidLaplacian` and `euclidLaplacianC`. -/
theorem ofReal_euclidLaplacian {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    {y : EuclideanSpace ℝ (Fin D)} (hg : ContDiffAt ℝ 2 g y) :
    (euclidLaplacian D g y : ℂ) = euclidLaplacianC D (fun w ↦ (g w : ℂ)) y := by
  rw [euclidLaplacian_def, euclidLaplacianC_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let v := EuclideanSpace.single i (1 : ℝ)
  have h1 : ∀ᶠ w in 𝓝 y, fderiv ℝ (fun u ↦ (g u : ℂ)) w v = ((fderiv ℝ g w v : ℝ) : ℂ) := by
    filter_upwards [hg.eventually (by norm_num)] with w (hw : ContDiffAt ℝ 2 g w)
    have hc : HasFDerivAt (fun u ↦ (g u : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g w)) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hw.differentiableAt (by norm_num)).hasFDerivAt
    rw [hc.fderiv]; rfl
  have hdiff : DifferentiableAt ℝ (fun u ↦ fderiv ℝ g u v) y :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have h2 : HasFDerivAt (fun u ↦ ((fderiv ℝ g u v : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun u ↦ fderiv ℝ g u v) y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hdiff.hasFDerivAt
  rw [Filter.EventuallyEq.fderiv_eq h1, h2.fderiv]; rfl

/-- Complexified `PairPartition2` tensor basis element. -/
def pairTensor2C (D : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (v : Fin 2 → EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) : ℂ :=
  (pairTensor2 ℝ v π α : ℂ)

theorem pairTensor2C_def (D : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (v : Fin 2 → EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    pairTensor2C D v π α = (pairTensor2 ℝ v π α : ℂ) := by
  unfold pairTensor2C; rfl

/-- Euclidean three-point cross-ratio invariant pair $(\|z_2\|^2/\|z_1\|^2,
\|z_2 - z_1\|^2/\|z_1\|^2)$ (`\label{eqinvs}`, `gft2.tex:706`). -/
def euclidInvPair {D : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin D)) : ℝ × ℝ :=
  (‖z₂‖ ^ 2 / ‖z₁‖ ^ 2, ‖z₂ - z₁‖ ^ 2 / ‖z₁‖ ^ 2)

theorem euclidInvPair_def {D : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin D)) :
    euclidInvPair z₁ z₂ = (‖z₂‖ ^ 2 / ‖z₁‖ ^ 2, ‖z₂ - z₁‖ ^ 2 / ‖z₁‖ ^ 2) := by
  unfold euclidInvPair; rfl

@[simp] theorem euclidInvPair_frame {D : ℕ} (hD : 2 ≤ D) (z : ℂ) :
    euclidInvPair (frameZ1 D hD) (frameZ2 D hD z) = invPair z := by
  rw [euclidInvPair_def, invPair_def, norm_sq_frameZ2_sub_frameZ1, norm_frameZ1, one_pow,
    div_one, ← real_inner_self_eq_norm_sq, inner_frameZ2]

/-- Homogeneously scaled tensor ansatz built from invariant scalar coefficient functions
$F_\pi(z\bar z, (z-1)(\bar z-1))$ (`gft2.tex:973`):
$A(z_1, z_2) = \|z_1\|^{-2\lambda N_G} \sum_\pi F_\pi(\mathrm{inv}(z_1, z_2))
g^{\pi^0} \hat z_1^{\pi^1} \hat z_2^{\pi^2}$ with $\hat z_i = \|z_1\|^{-1} z_i$. -/
def tensorAnsatz {I : Type*} [Fintype I] [DecidableEq I] (D : ℕ) (N_G : ℝ)
    (F : PairPartition2 I → ℝ × ℝ → ℂ) (z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) : ℂ :=
  ((‖z₁‖ ^ (-(2 * lambdaDim D * N_G)) : ℝ) : ℂ) *
    ∑ π : PairPartition2 I,
      F π (euclidInvPair z₁ z₂) *
        pairTensor2C D ![‖z₁‖⁻¹ • z₁, ‖z₁‖⁻¹ • z₂] π α

theorem tensorAnsatz_def {I : Type*} [Fintype I] [DecidableEq I] (D : ℕ) (N_G : ℝ)
    (F : PairPartition2 I → ℝ × ℝ → ℂ) (z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    tensorAnsatz D N_G F z₁ z₂ α =
      ((‖z₁‖ ^ (-(2 * lambdaDim D * N_G)) : ℝ) : ℂ) *
        ∑ π : PairPartition2 I,
          F π (euclidInvPair z₁ z₂) *
            pairTensor2C D ![‖z₁‖⁻¹ • z₁, ‖z₁‖⁻¹ • z₂] π α := by
  unfold tensorAnsatz; rfl

@[simp] theorem tensorAnsatz_frame {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 2 ≤ D) (N_G : ℝ) (F : PairPartition2 I → ℝ × ℝ → ℂ) (z : ℂ) (α : I → Fin D) :
    tensorAnsatz D N_G F (frameZ1 D hD) (frameZ2 D hD z) α =
      ∑ π : PairPartition2 I,
        F π (invPair z) * pairTensor2C D ![frameZ1 D hD, frameZ2 D hD z] π α := by
  simp only [tensorAnsatz_def, norm_frameZ1, Real.one_rpow, Complex.ofReal_one, one_mul,
    inv_one, one_smul, euclidInvPair_frame]

/-- Three-point translation-invariant ansatz $A(z_0, z_1, z_2) = A(z_1 - z_0, z_2 - z_0)$
(`gft2.tex:1007--1010`). -/
def threePointAnsatz {I : Type*} [Fintype I] [DecidableEq I] (D : ℕ) (N_G : ℝ)
    (F : PairPartition2 I → ℝ × ℝ → ℂ) (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) : ℂ :=
  tensorAnsatz D N_G F (z₁ - z₀) (z₂ - z₀) α

theorem threePointAnsatz_def {I : Type*} [Fintype I] [DecidableEq I] (D : ℕ) (N_G : ℝ)
    (F : PairPartition2 I → ℝ × ℝ → ℂ) (z₀ z₁ z₂ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    threePointAnsatz D N_G F z₀ z₁ z₂ α = tensorAnsatz D N_G F (z₁ - z₀) (z₂ - z₀) α := by
  unfold threePointAnsatz; rfl

/-! ### 3. Tensor-slot derivatives and coordinate laws (`\label{pz2}`, `\label{pz0}`) -/

/-- First directional derivative of `pairTensor2` with respect to slot vector `s ∈ {0, 1}` in
direction `e_β` (`gft2.tex:978`). -/
def pairTensor2SlotDeriv {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v : Fin 2 → EuclideanSpace ℝ (Fin D)) (s : Fin 2)
    (π : PairPartition2 I) (α : I → Fin D) (β : Fin D) : ℝ :=
  pairTensor ℝ π.pair π.involutive D α *
    ∑ x ∈ Finset.univ.filter (fun x : I ↦ π.slot x = some s),
      (if α x = β then 1 else 0) *
      ∏ y ∈ (Finset.univ.filter (fun y : I ↦ π.pair y = y)).erase x,
        if hy : π.pair y = y then (v (fixedSlot π ⟨y, hy⟩)) (α y) else 1

theorem pairTensor2SlotDeriv_def {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v : Fin 2 → EuclideanSpace ℝ (Fin D)) (s : Fin 2)
    (π : PairPartition2 I) (α : I → Fin D) (β : Fin D) :
    pairTensor2SlotDeriv v s π α β =
      pairTensor ℝ π.pair π.involutive D α *
        ∑ x ∈ Finset.univ.filter (fun x : I ↦ π.slot x = some s),
          (if α x = β then 1 else 0) *
          ∏ y ∈ (Finset.univ.filter (fun y : I ↦ π.pair y = y)).erase x,
            if hy : π.pair y = y then (v (fixedSlot π ⟨y, hy⟩)) (α y) else 1 := by
  unfold pairTensor2SlotDeriv; rfl

private lemma fixedSlot_eq_of_slot {I : Type*} (π : PairPartition2 I) {x : I} {s : Fin 2}
    (hx : π.slot x = some s) :
    fixedSlot π ⟨x, π.pair_eq_self_of_slot_eq_some hx⟩ = s := by
  rw [fixedSlot_def]; simp [hx]

private lemma hasFDerivAt_finset_sum_aux {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → E → F}
    {f' : ι → E →L[ℝ] F} {x : E} (h : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x
  | insert a t ha ih =>
    have ha' := h a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hsum : (fun w ↦ ∑ i ∈ insert a t, f i w) = fun w ↦ f a w + ∑ i ∈ t, f i w :=
      funext fun w ↦ Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]; exact ha'.add ht'

private lemma hasFDerivAt_finset_prod_aux {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x : E}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun w ↦ ∏ i ∈ s, f i w) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | insert a t ha ih =>
    have ha' := h a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hm := ha'.mul ht'
    have hprod : (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w :=
      funext fun w ↦ Finset.prod_insert ha
    rw [hprod]; refine hm.congr_fderiv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h0 ↦ ha (h0 ▸ hi)
    have hanot : a ∉ t.erase i := fun hmem ↦ ha (Finset.mem_erase.mp hmem).2
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hanot, mul_smul]

/-- Directional derivative of `pairTensor2` with respect to slot `1`. -/
theorem fderiv_pairTensor2_slot1 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) (β : Fin D) :
    fderiv ℝ (fun w ↦ pairTensor2 ℝ ![v₀, w] π α) v₁ (EuclideanSpace.single β (1 : ℝ)) =
      pairTensor2SlotDeriv ![v₀, v₁] 1 π α β := by
  classical
  let F := Finset.univ.filter fun y : I ↦ π.pair y = y
  let g : I → EuclideanSpace ℝ (Fin D) → ℝ := fun y w ↦
    if hy : π.pair y = y then (![v₀, w] (fixedSlot π ⟨y, hy⟩)) (α y) else 1
  have hg_fd : ∀ y ∈ F, HasFDerivAt (g y)
      (if π.slot y = some 1 then EuclideanSpace.proj (𝕜 := ℝ) (α y) else 0) v₁ := fun y hy ↦ by
    have hy' : π.pair y = y := (Finset.mem_filter.mp hy).2
    by_cases hs : π.slot y = some 1
    · rw [ite_eq_left hs]
      have hfs := fixedSlot_eq_of_slot π hs
      have heq : g y = fun w ↦ w (α y) := funext fun w ↦ by simp [g, hy', hfs]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (α y)).hasFDerivAt
    · rw [ite_eq_right hs]
      rcases π.slot_eq_some_zero_or_one hy' with hs0 | hs1
      · have hfs := fixedSlot_eq_of_slot π hs0
        have heq : g y = fun _ ↦ v₀ (α y) := funext fun w ↦ by simp [g, hy', hfs]
        rw [heq]; exact hasFDerivAt_const _ _
      · exact False.elim (hs hs1)
  have hprod := hasFDerivAt_finset_prod_aux F hg_fd
  have hfull : HasFDerivAt (fun w ↦ pairTensor2 ℝ ![v₀, w] π α)
      (pairTensor ℝ π.pair π.involutive D α •
        ∑ x ∈ F, (∏ y ∈ F.erase x, g y v₁) •
          (if π.slot x = some 1 then EuclideanSpace.proj (𝕜 := ℝ) (α x) else 0)) v₁ := by
    have heq : (fun w ↦ pairTensor2 ℝ ![v₀, w] π α) =
        fun w ↦ pairTensor ℝ π.pair π.involutive D α • ∏ y ∈ F, g y w :=
      funext fun w ↦ pairTensor2_def ℝ ![v₀, w] π α
    rw [heq]; exact hprod.const_smul (pairTensor ℝ π.pair π.involutive D α)
  rw [hfull.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    pairTensor2SlotDeriv_def]
  congr 1
  have hfilt : (Finset.univ.filter fun x : I ↦ π.slot x = some 1) =
      F.filter (fun x : I ↦ π.slot x = some 1) := by
    ext x; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨π.pair_eq_self_of_slot_eq_some hx, hx⟩, fun hx ↦ hx.2⟩
  conv_rhs => rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hs : π.slot x = some 1
  · rw [ite_eq_left hs, ite_eq_left hs]
    have hx_pair : π.pair x = x := π.pair_eq_self_of_slot_eq_some hs
    have hprod_eq : (∏ y ∈ F.erase x, g y v₁) =
        ∏ y ∈ (Finset.univ.filter fun y : I ↦ π.pair y = y).erase x,
          if hy : π.pair y = y then (![v₀, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1 := rfl
    rw [hprod_eq]
    by_cases hα : α x = β
    · rw [ite_eq_left hα]
      simp [EuclideanSpace.proj, hα]
    · rw [ite_eq_right hα]
      simp [EuclideanSpace.proj, Ne.symm hα]
  · rw [ite_eq_right hs, ite_eq_right hs]
    simp

/-- Directional derivative of `pairTensor2` with respect to slot `0`. -/
theorem fderiv_pairTensor2_slot0 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) (β : Fin D) :
    fderiv ℝ (fun w ↦ pairTensor2 ℝ ![w, v₁] π α) v₀ (EuclideanSpace.single β (1 : ℝ)) =
      pairTensor2SlotDeriv ![v₀, v₁] 0 π α β := by
  classical
  let F := Finset.univ.filter fun y : I ↦ π.pair y = y
  let g : I → EuclideanSpace ℝ (Fin D) → ℝ := fun y w ↦
    if hy : π.pair y = y then (![w, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1
  have hg_fd : ∀ y ∈ F, HasFDerivAt (g y)
      (if π.slot y = some 0 then EuclideanSpace.proj (𝕜 := ℝ) (α y) else 0) v₀ := fun y hy ↦ by
    have hy' : π.pair y = y := (Finset.mem_filter.mp hy).2
    by_cases hs : π.slot y = some 0
    · rw [ite_eq_left hs]
      have hfs := fixedSlot_eq_of_slot π hs
      have heq : g y = fun w ↦ w (α y) := funext fun w ↦ by simp [g, hy', hfs]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (α y)).hasFDerivAt
    · rw [ite_eq_right hs]
      rcases π.slot_eq_some_zero_or_one hy' with hs0 | hs1
      · exact False.elim (hs hs0)
      · have hfs := fixedSlot_eq_of_slot π hs1
        have heq : g y = fun _ ↦ v₁ (α y) := funext fun w ↦ by simp [g, hy', hfs]
        rw [heq]; exact hasFDerivAt_const _ _
  have hprod := hasFDerivAt_finset_prod_aux F hg_fd
  have hfull : HasFDerivAt (fun w ↦ pairTensor2 ℝ ![w, v₁] π α)
      (pairTensor ℝ π.pair π.involutive D α •
        ∑ x ∈ F, (∏ y ∈ F.erase x, g y v₀) •
          (if π.slot x = some 0 then EuclideanSpace.proj (𝕜 := ℝ) (α x) else 0)) v₀ := by
    have heq : (fun w ↦ pairTensor2 ℝ ![w, v₁] π α) =
        fun w ↦ pairTensor ℝ π.pair π.involutive D α • ∏ y ∈ F, g y w :=
      funext fun w ↦ pairTensor2_def ℝ ![w, v₁] π α
    rw [heq]; exact hprod.const_smul (pairTensor ℝ π.pair π.involutive D α)
  rw [hfull.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    pairTensor2SlotDeriv_def]
  congr 1
  have hfilt : (Finset.univ.filter fun x : I ↦ π.slot x = some 0) =
      F.filter (fun x : I ↦ π.slot x = some 0) := by
    ext x; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨π.pair_eq_self_of_slot_eq_some hx, hx⟩, fun hx ↦ hx.2⟩
  conv_rhs => rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hs : π.slot x = some 0
  · rw [ite_eq_left hs, ite_eq_left hs]
    have hprod_eq : (∏ y ∈ F.erase x, g y v₀) =
        ∏ y ∈ (Finset.univ.filter fun y : I ↦ π.pair y = y).erase x,
          if hy : π.pair y = y then (![v₀, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1 := rfl
    rw [hprod_eq]
    by_cases hα : α x = β
    · rw [ite_eq_left hα]
      simp [EuclideanSpace.proj, hα]
    · rw [ite_eq_right hα]
      simp [EuclideanSpace.proj, Ne.symm hα]
  · rw [ite_eq_right hs, ite_eq_right hs]
    simp

/-- Derivative of `euclidInvPair z₁ ·` in `z₂`. -/
theorem hasFDerivAt_euclidInvPair_z2 {D : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fun w ↦ euclidInvPair z₁ w)
      ((2 / ‖z₁‖ ^ 2) • (innerSL ℝ z₂).smulRight ((1, 0) : ℝ × ℝ) +
        (2 / ‖z₁‖ ^ 2) • (innerSL ℝ (z₂ - z₁)).smulRight ((0, 1) : ℝ × ℝ)) z₂ := by
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2 / ‖z₁‖ ^ 2)
      ((2 / ‖z₁‖ ^ 2) • innerSL ℝ z₂) z₂ := by
    have hs := ((hasFDerivAt_id z₂).norm_sq).mul_const (‖z₁‖ ^ 2)⁻¹
    refine hs.congr_fderiv ?_
    ext v; simp [div_eq_mul_inv]; ring
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w - z₁‖ ^ 2 / ‖z₁‖ ^ 2)
      ((2 / ‖z₁‖ ^ 2) • innerSL ℝ (z₂ - z₁)) z₂ := by
    have hs := (((hasFDerivAt_id z₂).sub_const z₁).norm_sq).mul_const (‖z₁‖ ^ 2)⁻¹
    refine hs.congr_fderiv ?_
    ext v; simp [div_eq_mul_inv]; ring
  have hinv : (fun w ↦ euclidInvPair z₁ w) =
      fun w ↦ (‖w‖ ^ 2 / ‖z₁‖ ^ 2, ‖w - z₁‖ ^ 2 / ‖z₁‖ ^ 2) :=
    funext fun w ↦ euclidInvPair_def z₁ w
  rw [hinv]
  exact (h0.prodMk h1).congr_fderiv (by ext v <;> simp)

/-- Differentiability of `pairTensor2 ℝ ![v₀, ·] π α`. -/
theorem differentiableAt_pairTensor2_slot1 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    DifferentiableAt ℝ (fun w ↦ pairTensor2 ℝ ![v₀, w] π α) v₁ := by
  classical
  let F := Finset.univ.filter fun y : I ↦ π.pair y = y
  let g : I → EuclideanSpace ℝ (Fin D) → ℝ := fun y w ↦
    if hy : π.pair y = y then (![v₀, w] (fixedSlot π ⟨y, hy⟩)) (α y) else 1
  have hg_fd : ∀ y ∈ F, HasFDerivAt (g y)
      (if π.slot y = some 1 then EuclideanSpace.proj (𝕜 := ℝ) (α y) else 0) v₁ := fun y hy ↦ by
    have hy' : π.pair y = y := (Finset.mem_filter.mp hy).2
    by_cases hs : π.slot y = some 1
    · rw [ite_eq_left hs]
      have hfs := fixedSlot_eq_of_slot π hs
      have heq : g y = fun w ↦ w (α y) := funext fun w ↦ by simp [g, hy', hfs]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (α y)).hasFDerivAt
    · rw [ite_eq_right hs]
      rcases π.slot_eq_some_zero_or_one hy' with hs0 | hs1
      · have hfs := fixedSlot_eq_of_slot π hs0
        have heq : g y = fun _ ↦ v₀ (α y) := funext fun w ↦ by simp [g, hy', hfs]
        rw [heq]; exact hasFDerivAt_const _ _
      · exact False.elim (hs hs1)
  have heq : (fun w ↦ pairTensor2 ℝ ![v₀, w] π α) =
      fun w ↦ pairTensor ℝ π.pair π.involutive D α • ∏ y ∈ F, g y w :=
    funext fun w ↦ pairTensor2_def ℝ ![v₀, w] π α
  rw [heq]
  exact ((hasFDerivAt_finset_prod_aux F hg_fd).const_smul
    (pairTensor ℝ π.pair π.involutive D α)).differentiableAt

/-- Coordinate derivative correspondence `\label{pz2}` (`gft2.tex:994`):
$\partial_{z_2}^\beta A(z_0, \hat z_1, \hat z_2) \to
(2\hat z_1^\beta \delta_1 - 2\hat z_2^\beta \delta_0 + \partial_{\hat z_2^\beta}) f^\alpha(z)$. -/
theorem fderiv_z2_tensorAnsatz {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ} (hD : 2 ≤ D)
    (N_G : ℝ) {F : PairPartition2 I → ℝ × ℝ → ℂ} {z : ℂ} (hz : z.im ≠ 0)
    (hF : ∀ π, DifferentiableAt ℝ (F π) (invPair z)) (α : I → Fin D) (β : Fin D) :
    fderiv ℝ (fun w ↦ tensorAnsatz D N_G F (frameZ1 D hD) w α) (frameZ2 D hD z)
        (EuclideanSpace.single β (1 : ℝ)) =
      ∑ π : PairPartition2 I,
        (2 * (frameZ1 D hD β : ℂ) * deltaOp 1 (fun w ↦ F π (invPair w)) z -
          2 * (frameZ2 D hD z β : ℂ) * deltaOp 0 (fun w ↦ F π (invPair w)) z) *
            pairTensor2C D ![frameZ1 D hD, frameZ2 D hD z] π α +
        ∑ π : PairPartition2 I, F π (invPair z) *
          (pairTensor2SlotDeriv ![frameZ1 D hD, frameZ2 D hD z] 1 π α β : ℂ) := by
  have hcomp_eq : (fun w ↦ tensorAnsatz D N_G F (frameZ1 D hD) w α) =
      fun w ↦ ∑ π : PairPartition2 I, (pairTensor2 ℝ ![frameZ1 D hD, w] π α) •
        F π (euclidInvPair (frameZ1 D hD) w) := by
    ext w
    simp only [tensorAnsatz_def, norm_frameZ1, Real.one_rpow, Complex.ofReal_one, one_mul,
      inv_one, one_smul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [pairTensor2C_def, Complex.real_smul, mul_comm]
  rw [hcomp_eq]
  have hterm : ∀ π : PairPartition2 I, HasFDerivAt
      (fun w ↦ (pairTensor2 ℝ ![frameZ1 D hD, w] π α) • F π (euclidInvPair (frameZ1 D hD) w))
      ((pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] π α) •
          (fderiv ℝ (fun w ↦ F π (euclidInvPair (frameZ1 D hD) w)) (frameZ2 D hD z)) +
        ((fderiv ℝ (fun w ↦ pairTensor2 ℝ ![frameZ1 D hD, w] π α)
          (frameZ2 D hD z)).smulRight (F π (invPair z))))
      (frameZ2 D hD z) := by
    intro π
    have hF' : DifferentiableAt ℝ (F π) (euclidInvPair (frameZ1 D hD) (frameZ2 D hD z)) := by
      simpa using hF π
    have hd1 : DifferentiableAt ℝ (fun w ↦ F π (euclidInvPair (frameZ1 D hD) w))
        (frameZ2 D hD z) :=
      hF'.comp _ (hasFDerivAt_euclidInvPair_z2 (frameZ1 D hD) (frameZ2 D hD z)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun w ↦ pairTensor2 ℝ ![frameZ1 D hD, w] π α)
        (frameZ2 D hD z) :=
      differentiableAt_pairTensor2_slot1 (frameZ1 D hD) (frameZ2 D hD z) π α
    have heq_f : F π (euclidInvPair (frameZ1 D hD) (frameZ2 D hD z)) = F π (invPair z) := by
      simp
    convert hd2.hasFDerivAt.smul hd1.hasFDerivAt using 1
    rw [heq_f, add_comm]
  have hsum_fd := hasFDerivAt_finset_sum_aux Finset.univ fun π _ ↦ hterm π
  rw [hsum_fd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hF' : DifferentiableAt ℝ (F π) (euclidInvPair (frameZ1 D hD) (frameZ2 D hD z)) := by
      simpa using hF π
    have hinv_fd := (hF'.hasFDerivAt.comp (frameZ2 D hD z)
      (hasFDerivAt_euclidInvPair_z2 (frameZ1 D hD) (frameZ2 D hD z))).fderiv
    change (pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] π α : ℂ) *
      (fderiv ℝ (fun w ↦ F π (euclidInvPair (frameZ1 D hD) w)) (frameZ2 D hD z))
        (EuclideanSpace.single β (1 : ℝ)) = _
    rw [show (fun w ↦ F π (euclidInvPair (frameZ1 D hD) w)) =
      F π ∘ euclidInvPair (frameZ1 D hD) from rfl, hinv_fd]
    have h_dot1 : (innerSL ℝ (frameZ2 D hD z)) (EuclideanSpace.single β (1 : ℝ)) =
        frameZ2 D hD z β := by
      change ⟪frameZ2 D hD z, EuclideanSpace.single β (1 : ℝ)⟫ = _
      rw [EuclideanSpace.inner_single_right]; simp
    have h_dot2 : (innerSL ℝ (frameZ2 D hD z - frameZ1 D hD))
        (EuclideanSpace.single β (1 : ℝ)) = frameZ2 D hD z β - frameZ1 D hD β := by
      change ⟪frameZ2 D hD z - frameZ1 D hD, EuclideanSpace.single β (1 : ℝ)⟫ = _
      rw [EuclideanSpace.inner_single_right]; simp
    simp only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, norm_frameZ1, one_pow, div_one, smul_smul]
    rw [h_dot1, h_dot2]
    have hlin : fderiv ℝ (F π) (invPair z)
        ((2 * frameZ2 D hD z β) • (1, 0) +
          (2 * (frameZ2 D hD z β - frameZ1 D hD β)) • (0, 1)) =
        (2 * (frameZ2 D hD z β : ℂ)) * partialInv0 (F π) (invPair z) +
          (2 * ((frameZ2 D hD z β : ℂ) - (frameZ1 D hD β : ℂ))) *
            partialInv1 (F π) (invPair z) := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
        partialInv0_def, partialInv1_def]
      push_cast; ring
    have hpa : euclidInvPair (frameZ1 D hD) (frameZ2 D hD z) = invPair z := by simp
    rw [hpa, hlin, partialInv0_eq_deltaOp (hF π) hz, partialInv1_eq_deltaOp (hF π) hz,
      pairTensor2C_def]
    ring
  · refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [fderiv_pairTensor2_slot1, mul_comm]

/-- Translation invariance `\label{pz0}` (`gft2.tex:1010`):
$\partial_{z_0}^\beta + \partial_{z_1}^\beta + \partial_{z_2}^\beta = 0$ on `threePointAnsatz`. -/
theorem fderiv_z0_add_z1_add_z2_threePointAnsatz {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℕ} (N_G : ℝ) {F : PairPartition2 I → ℝ × ℝ → ℂ} (α : I → Fin D)
    {z₀ z₁ z₂ : EuclideanSpace ℝ (Fin D)} (hdiff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
        tensorAnsatz D N_G F p.1 p.2 α) (z₁ - z₀, z₂ - z₀))
    (β : Fin D) :
    let v := EuclideanSpace.single β (1 : ℝ)
    fderiv ℝ (fun w ↦ threePointAnsatz D N_G F w z₁ z₂ α) z₀ v +
      fderiv ℝ (fun w ↦ threePointAnsatz D N_G F z₀ w z₂ α) z₁ v +
      fderiv ℝ (fun w ↦ threePointAnsatz D N_G F z₀ z₁ w α) z₂ v = 0 := by
  let L := fderiv ℝ (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
    tensorAnsatz D N_G F p.1 p.2 α) (z₁ - z₀, z₂ - z₀)
  have hg₀ : HasFDerivAt (fun w ↦ threePointAnsatz D N_G F w z₁ z₂ α)
      (L.comp ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))).prod
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))))) z₀ := by
    have hp : HasFDerivAt (fun w ↦ (z₁ - w, z₂ - w))
        ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))).prod
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)))) z₀ :=
      (((hasFDerivAt_const z₁ z₀).sub (hasFDerivAt_id z₀)).prodMk
        ((hasFDerivAt_const z₂ z₀).sub (hasFDerivAt_id z₀))).congr_fderiv (by ext <;> simp)
    convert hdiff.hasFDerivAt.comp z₀ hp using 1
    funext w; exact threePointAnsatz_def D N_G F w z₁ z₂ α
  have hg₁ : HasFDerivAt (fun w ↦ threePointAnsatz D N_G F z₀ w z₂ α)
      (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin D))
        (EuclideanSpace ℝ (Fin D)))) z₁ := by
    have hp : HasFDerivAt (fun w ↦ (w - z₀, z₂ - z₀))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))) z₁ := by
      refine (((hasFDerivAt_id z₁).sub_const z₀).prodMk (hasFDerivAt_const _ z₁)).congr_fderiv ?_
      ext x <;> rfl
    convert hdiff.hasFDerivAt.comp z₁ hp using 1
    funext w; exact threePointAnsatz_def D N_G F z₀ w z₂ α
  have hg₂ : HasFDerivAt (fun w ↦ threePointAnsatz D N_G F z₀ z₁ w α)
      (L.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin D))
        (EuclideanSpace ℝ (Fin D)))) z₂ := by
    have hp : HasFDerivAt (fun w ↦ (z₁ - z₀, w - z₀))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))) z₂ := by
      refine ((hasFDerivAt_const _ z₂).prodMk ((hasFDerivAt_id z₂).sub_const z₀)).congr_fderiv ?_
      ext x <;> rfl
    convert hdiff.hasFDerivAt.comp z₂ hp using 1
    funext w; exact threePointAnsatz_def D N_G F z₀ z₁ w α
  rw [hg₀.fderiv, hg₁.fderiv, hg₂.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    neg_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  have hneg : L (-(EuclideanSpace.single β (1 : ℝ)), -(EuclideanSpace.single β (1 : ℝ))) =
      -L (EuclideanSpace.single β (1 : ℝ), EuclideanSpace.single β (1 : ℝ)) := by
    rw [← Prod.neg_mk, map_neg]
  have hsplit : (EuclideanSpace.single β (1 : ℝ), EuclideanSpace.single β (1 : ℝ)) =
      (EuclideanSpace.single β (1 : ℝ), 0) + (0, EuclideanSpace.single β (1 : ℝ)) := by
    ext <;> simp
  rw [hneg, hsplit, map_add]; ring

end Papers.arxiv_2504_05850
end
