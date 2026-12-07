module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.FeynmanGraphs
public import Papers.arxiv_2504_05850.BilinearNondegeneracy
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# One-Point Feynman Integrals, Period Invariance, and `Π₀` Duals

Section 4 of `arXiv:2504.05850v2` (`gft2.tex`): period graphs `PeriodSpinGraph`, vertex
promotion `promoteVertex`, one-point period integrals $P_G^\alpha$ (`\label{Pdef}`), period
invariance (`\label{lem:period}`, `\label{PGG'}`), `O(D)`-invariant tensor expansion into
`PairPartition0` metric tensors (`\label{PGP}`), dual extraction `onePointDualCoeff`
(`\label{PGpi}`), and scalar contraction graphs `contractPeriodGraph0` (`\label{PGpihat0}`,
`\label{PGP1}`).

## Main declarations

* `PeriodSpinGraph`, `onePointGraph`, `promoteVertex`, `scalingWeight_onePointGraph_eq`,
  `scalingWeight_promoteVertex`, `onePointIntegral`.
* `onePointIntegral_eq_one`, `onePointIntegral_eq_of_odd`, `onePointIntegral_swap_vertices`,
  `onePointIntegral_promote_indep`, `onePointIntegral_ext_indep`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(`\\label{NG0}`, `\\label{Pdef}`, Lemma `\\label{lem:period}`, `\\label{PGG'}`, lines 423--470).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2504_05850
open MeasureTheory Set
open Metric (sphere)
open scoped RealInnerProductSpace Topology Matrix

/-! ### Period graphs, vertex promotion, and radial/parity invariance -/

/-- Spin Feynman graph on a finite vertex set `V` prior to designating external vertices
(`gft2.tex:424--432`). -/
structure PeriodSpinGraph (V E I C : Type*) where
  /-- Directed spin-weighted edge assignment on `V`. -/ edge : E → SpinEdge V
  /-- Bijection wiring every edge spin slot to `I` or contracted pair in `C`. -/
  wiring : (Σ e : E, Fin (edge e).spin) ≃ I ⊕ (C × Bool)

/-- Map `V` into `Fin 1 ⊕ {u : V // u ≠ v₀}` sending `v₀` to external `0`. -/
private def onePointMapV {V : Type*} [DecidableEq V] (v₀ v : V) :
    Fin 1 ⊕ {u : V // u ≠ v₀} :=
  if h : v = v₀ then Sum.inl 0 else Sum.inr ⟨v, h⟩

/-- Designate `v₀ : V` as the single external vertex `0` (`gft2.tex:424`). -/
def onePointGraph {V E I C : Type*} [DecidableEq V] (G : PeriodSpinGraph V E I C) (v₀ : V) :
    SpinFeynmanGraph (Fin 1) {v : V // v ≠ v₀} E I C where
  edge e := ⟨onePointMapV v₀ (G.edge e).src, onePointMapV v₀ (G.edge e).dst,
    (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩
  wiring := G.wiring

theorem onePointGraph_def {V E I C : Type*} [DecidableEq V] (G : PeriodSpinGraph V E I C)
    (v₀ : V) : (onePointGraph G v₀).edge = fun e ↦
      ⟨if h : (G.edge e).src = v₀ then Sum.inl 0 else Sum.inr ⟨_, h⟩,
       if h : (G.edge e).dst = v₀ then Sum.inl 0 else Sum.inr ⟨_, h⟩,
       (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩ := by
  unfold onePointGraph onePointMapV; rfl

/-- Map `V` into `Fin 2 ⊕ {u : V // u ≠ v₀ ∧ u ≠ v₁}` sending `v₀, v₁` to `0, 1`. -/
private def promoteMapV {V : Type*} [DecidableEq V] (v₀ v₁ v : V) :
    Fin 2 ⊕ {u : V // u ≠ v₀ ∧ u ≠ v₁} :=
  if h₀ : v = v₀ then Sum.inl 0 else if h₁ : v = v₁ then Sum.inl 1 else Sum.inr ⟨v, ⟨h₀, h₁⟩⟩

/-- Promote `v₀` to external vertex `0` and `v₁` to external vertex `1`, producing $G_{z_1}$
(`gft2.tex:428`). -/
def promoteVertex {V E I C : Type*} [DecidableEq V] (G : PeriodSpinGraph V E I C)
    (v₀ v₁ : V) : SpinFeynmanGraph (Fin 2) {v : V // v ≠ v₀ ∧ v ≠ v₁} E I C where
  edge e := ⟨promoteMapV v₀ v₁ (G.edge e).src, promoteMapV v₀ v₁ (G.edge e).dst,
    (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩
  wiring := G.wiring

theorem promoteVertex_def {V E I C : Type*} [DecidableEq V] (G : PeriodSpinGraph V E I C)
    (v₀ v₁ : V) : (promoteVertex G v₀ v₁).edge = fun e ↦
      ⟨if h₀ : (G.edge e).src = v₀ then Sum.inl 0 else if h₁ : (G.edge e).src = v₁ then Sum.inl 1
         else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩,
       if h₀ : (G.edge e).dst = v₀ then Sum.inl 0 else if h₁ : (G.edge e).dst = v₁ then Sum.inl 1
         else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩,
       (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩ := by
  unfold promoteVertex promoteMapV; rfl

/-- Edge propagator evaluation along a promoted period graph `promoteVertex G v₀ v₁`. -/
theorem edgePropagator_promoteVertex {V E I C : Type*} {D : ℕ} [DecidableEq V]
    (G : PeriodSpinGraph V E I C) (v₀ v₁ : V) (α : I → Fin D) (γ : C → Fin D)
    (e : E) (x : Fin 2 ⊕ {u : V // u ≠ v₀ ∧ u ≠ v₁} → EuclideanSpace ℝ (Fin D)) :
    edgePropagator ((promoteVertex G v₀ v₁).edge e).kind D
        ((promoteVertex G v₀ v₁).edge e).weight
        (edgeSpinIndices (promoteVertex G v₀ v₁) α γ e)
        (x ((promoteVertex G v₀ v₁).edge e).src)
        (x ((promoteVertex G v₀ v₁).edge e).dst) =
      edgePropagator (G.edge e).kind D (G.edge e).weight
        (fun j ↦ match G.wiring ⟨e, j⟩ with | Sum.inl i => α i | Sum.inr (c, _) => γ c)
        (x (if h₀ : (G.edge e).src = v₀ then Sum.inl 0 else if h₁ : (G.edge e).src = v₁
          then Sum.inl 1 else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩))
        (x (if h₀ : (G.edge e).dst = v₀ then Sum.inl 0 else if h₁ : (G.edge e).dst = v₁
          then Sum.inl 1 else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩)) := by
  have hidx : edgeSpinIndices (promoteVertex G v₀ v₁) α γ e =
      fun j ↦ match G.wiring ⟨e, j⟩ with | Sum.inl i => α i | Sum.inr (c, _) => γ c := by
    funext j; rw [edgeSpinIndices_def]; rfl
  unfold promoteVertex promoteMapV
  exact congrArg (fun idx ↦ edgePropagator (G.edge e).kind D (G.edge e).weight idx _ _) hidx

/-- Choosing a different external label `v₀'` preserves `scalingWeight` (`gft2.tex:445, 452`). -/
theorem scalingWeight_onePointGraph_eq {V E I C : Type*} (D : ℕ) [Fintype V] [DecidableEq V]
    [Fintype E] (G : PeriodSpinGraph V E I C) (v₀ v₀' : V) :
    scalingWeight D (onePointGraph G v₀) = scalingWeight D (onePointGraph G v₀') := by
  have hc : Fintype.card {v : V // v ≠ v₀} = Fintype.card {v : V // v ≠ v₀'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_subtype_eq]
  simp only [scalingWeight_def, onePointGraph_def, hc]

/-- Promoting an internal vertex `v₁ ≠ v₀` increases `scalingWeight` by $(\lambda + 1)/\lambda$
(`gft2.tex:454`). -/
theorem scalingWeight_promoteVertex {V E I C : Type*} (D : ℕ) [Fintype V] [DecidableEq V]
    [Fintype E] (G : PeriodSpinGraph V E I C) {v₀ v₁ : V} (hv : v₁ ≠ v₀) :
    scalingWeight D (promoteVertex G v₀ v₁) =
      scalingWeight D (onePointGraph G v₀) + (lambdaDim D + 1) / lambdaDim D := by
  have hc : Fintype.card {v : V // v ≠ v₀} = Fintype.card {v : V // v ≠ v₀ ∧ v ≠ v₁} + 1 := by
    let e : Option {v : V // v ≠ v₀ ∧ v ≠ v₁} ≃ {v : V // v ≠ v₀} :=
      { toFun := fun o ↦ o.elim ⟨v₁, hv⟩ fun u ↦ ⟨u.1, u.2.1⟩
        invFun := fun u ↦ if h : u.1 = v₁ then none else some ⟨u.1, u.2, h⟩
        left_inv := by
          rintro (_ | ⟨u, hu₀, hu₁⟩)
          · simp
          · simp [hu₁]
        right_inv := fun ⟨u, hu₀⟩ ↦ by by_cases h : u = v₁ <;> simp [h] }
    simpa using (Fintype.card_congr e).symm
  rw [scalingWeight_def, scalingWeight_def, hc]
  simp only [promoteVertex_def, onePointGraph_def, Nat.cast_add, Nat.cast_one]; ring

/-- One-point spin Feynman period integral
$P_G^\alpha = r^D \int_{S^{D-1}} A_{G_{z_1}}^\alpha(0, r \hat z_1) \, \mathrm{d}^{D-1}\hat z_1$
(`gft2.tex:431`, `\label{Pdef}`). -/
def onePointIntegral {V E I C : Type*} (D : ℕ) [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype C] [DecidableEq C] (G : PeriodSpinGraph V E I C) (v₀ v₁ : V) (r : ℝ)
    (α : I → Fin D) : ℝ := r ^ D * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
  feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : EuclideanSpace ℝ (Fin D))] α
    ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))

theorem onePointIntegral_def {V E I C : Type*} (D : ℕ) [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype C] [DecidableEq C] (G : PeriodSpinGraph V E I C) (v₀ v₁ : V) (r : ℝ)
    (α : I → Fin D) : onePointIntegral D G v₀ v₁ r α =
      r ^ D * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : EuclideanSpace ℝ (Fin D))] α
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  unfold onePointIntegral; rfl

private def sphereIso {D : ℕ}
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ≃ᵐ sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
  (Homeomorph.subtype U.toHomeomorph fun x ↦ by simp [U.norm_map]).toMeasurableEquiv

private lemma measurePreserving_sphereIso {D : ℕ}
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    MeasurePreserving (sphereIso U)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
  ⟨(sphereIso U).measurable, U.map_uniformSphereMeasure⟩

/-- Lemma 3(a) (`\label{lem:period}`, `gft2.tex:454--456`): when $N_G = 0$ and $D \neq 2$,
`onePointIntegral` is independent of the radius $r = \|z_1\| > 0$. -/
theorem onePointIntegral_eq_one {V E I C : Type*} {D : ℕ} (hD : D ≠ 2) [Fintype V]
    [DecidableEq V] [Fintype E] [Fintype C] [DecidableEq C] (G : PeriodSpinGraph V E I C)
    {v₀ v₁ : V} (hv : v₁ ≠ v₀) (hN : scalingWeight D (onePointGraph G v₀) = 0)
    {r : ℝ} (hr : 0 < r) (α : I → Fin D) :
    onePointIntegral D G v₀ v₁ r α = onePointIntegral D G v₀ v₁ 1 α := by
  rw [onePointIntegral_def, onePointIntegral_def, one_pow, one_mul]
  have hexp : -(2 * lambdaDim D * scalingWeight D (promoteVertex G v₀ v₁)) = -(D : ℝ) := by
    rw [scalingWeight_promoteVertex D G hv, hN, zero_add]
    have hlam := lambdaDim_ne_zero hD
    have hDlam : 2 * (lambdaDim D + 1) = (D : ℝ) := by linarith [two_mul_lambdaDim_add_two D]
    calc -(2 * lambdaDim D * ((lambdaDim D + 1) / lambdaDim D))
        = -(2 * (lambdaDim D * ((lambdaDim D + 1) / lambdaDim D))) := by ring
      _ = -(D : ℝ) := by rw [mul_div_cancel₀ _ hlam, hDlam]
  have hpt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : EuclideanSpace ℝ (Fin D))] α =
        r ^ (-(D : ℝ)) * feynmanIntegral D (promoteVertex G v₀ v₁)
          ![0, (u : EuclideanSpace ℝ (Fin D))] α := fun u ↦ by
    have hvec : (![0, r • (u : EuclideanSpace ℝ (Fin D))] : Fin 2 → _) =
        fun j ↦ r • ![0, (u : EuclideanSpace ℝ (Fin D))] j := by ext j μ; fin_cases j <;> simp
    rw [hvec, feynmanIntegral_smul hD _ hr, hexp]
  simp_rw [one_smul, hpt, integral_const_mul, ← mul_assoc]
  rw [show r ^ D * r ^ (-(D : ℝ)) = 1 by
    rw [← Real.rpow_natCast r D, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero], one_mul]

/-- Lemma 3(d) (`\label{lem:period}`, `gft2.tex:449, 464--465`): if the total spin $|I|$ is odd,
the one-point integral vanishes identically. -/
theorem onePointIntegral_eq_of_odd {V E I C : Type*} (D : ℕ) [Fintype V] [DecidableEq V]
    [Fintype E] [Fintype I] [Fintype C] [DecidableEq C] (G : PeriodSpinGraph V E I C)
    (v₀ v₁ : V) (r : ℝ) (hodd : Odd (Fintype.card I)) (α : I → Fin D) :
    onePointIntegral D G v₀ v₁ r α = 0 := by
  rw [onePointIntegral_def]
  set f : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 → ℝ := fun u ↦
    feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : EuclideanSpace ℝ (Fin D))] α
  have hinv := (measurePreserving_sphereIso
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin D)))).integral_comp' f
  have hneg : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      f (sphereIso (LinearIsometryEquiv.neg ℝ) u) = -f u := fun u ↦ by
    have hvec : (![0, r • ((sphereIso (LinearIsometryEquiv.neg ℝ) u :
        sphere (0 : EuclideanSpace ℝ (Fin D)) 1) : EuclideanSpace ℝ (Fin D))] : Fin 2 → _) =
        fun j ↦ -![0, r • (u : EuclideanSpace ℝ (Fin D))] j := by
      ext j μ; fin_cases j <;> simp [sphereIso]
    dsimp only [f]; rw [hvec, feynmanIntegral_neg, hodd.neg_one_pow, neg_one_mul]
  simp_rw [hneg, integral_neg] at hinv; rw [show ∫ u, f u ∂_ = 0 by linarith, mul_zero]

/-- Swapping `v₀` and `v₁` in `onePointIntegral` picks up $(-1)^{|I|}$ (`gft2.tex:467`). -/
theorem onePointIntegral_swap_vertices {V E I C : Type*} (D : ℕ) [Fintype V] [DecidableEq V]
    [Fintype E] [Fintype I] [Fintype C] [DecidableEq C] (G : PeriodSpinGraph V E I C)
    {v₀ v₁ : V} (hv : v₁ ≠ v₀) (r : ℝ) (α : I → Fin D) :
    onePointIntegral D G v₀ v₁ r α =
      (-1 : ℝ) ^ Fintype.card I * onePointIntegral D G v₁ v₀ r α := by
  rw [onePointIntegral_def, onePointIntegral_def]
  have hpt : ∀ z₁ : EuclideanSpace ℝ (Fin D),
      feynmanIntegral D (promoteVertex G v₀ v₁) ![0, z₁] α =
        (-1 : ℝ) ^ Fintype.card I * feynmanIntegral D (promoteVertex G v₁ v₀) ![0, z₁] α :=
    fun z₁ ↦ by
      let eW : {v : V // v ≠ v₀ ∧ v ≠ v₁} ≃ {v : V // v ≠ v₁ ∧ v ≠ v₀} :=
        ⟨fun u ↦ ⟨u.1, u.2.symm⟩, fun u ↦ ⟨u.1, u.2.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let ePi := MeasurableEquiv.arrowCongr' eW (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin D)))
      have hmp : MeasurePreserving ePi.symm volume volume :=
        volume_preserving_arrowCongr' eW.symm (MeasurableEquiv.refl _) (MeasurePreserving.id _)
      have hint_eq : feynmanIntegral D (promoteVertex G v₀ v₁) ![0, z₁] α =
          feynmanIntegral D (promoteVertex G v₁ v₀) ![z₁, 0] α := by
        rw [feynmanIntegral_def, feynmanIntegral_def, Fintype.card_congr eW, ← hmp.integral_comp']
        congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
        rw [feynmanIntegrand_def, feynmanIntegrand_def]
        refine Finset.sum_congr rfl fun γ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
        have hpos : ∀ v : V, Sum.elim (![0, z₁] : Fin 2 → _) (ePi.symm y)
              (if h₀ : v = v₀ then Sum.inl 0
               else if h₁ : v = v₁ then Sum.inl 1 else Sum.inr ⟨v, ⟨h₀, h₁⟩⟩) =
            Sum.elim (![z₁, 0] : Fin 2 → _) y
              (if h₁ : v = v₁ then Sum.inl 0
               else if h₀ : v = v₀ then Sum.inl 1 else Sum.inr ⟨v, ⟨h₁, h₀⟩⟩) := fun v ↦ by
          by_cases h₀ : v = v₀
          · subst h₀; simp [hv.symm]
          · by_cases h₁ : v = v₁
            · subst h₁; simp [h₀]
            · simp [h₀, h₁]; rfl
        have hed : (promoteVertex G v₀ v₁).edge e =
            ⟨if h₀ : (G.edge e).src = v₀ then Sum.inl 0
               else if h₁ : (G.edge e).src = v₁ then Sum.inl 1
               else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩,
             if h₀ : (G.edge e).dst = v₀ then Sum.inl 0
               else if h₁ : (G.edge e).dst = v₁ then Sum.inl 1
               else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩,
             (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩ := by
          rw [promoteVertex_def]
        have hed' : (promoteVertex G v₁ v₀).edge e =
            ⟨if h₁ : (G.edge e).src = v₁ then Sum.inl 0
               else if h₀ : (G.edge e).src = v₀ then Sum.inl 1
               else Sum.inr ⟨_, ⟨h₁, h₀⟩⟩,
             if h₁ : (G.edge e).dst = v₁ then Sum.inl 0
               else if h₀ : (G.edge e).dst = v₀ then Sum.inl 1
               else Sum.inr ⟨_, ⟨h₁, h₀⟩⟩,
             (G.edge e).weight, (G.edge e).kind, (G.edge e).spin⟩ := by
          rw [promoteVertex_def]
        have hidx : edgeSpinIndices (promoteVertex G v₀ v₁) α γ e =
            edgeSpinIndices (promoteVertex G v₁ v₀) α γ e := by
          funext j
          rw [edgeSpinIndices_def,
            show edgeSpinIndices (promoteVertex G v₁ v₀) α γ e j =
              match (promoteVertex G v₁ v₀).wiring ⟨e, j⟩ with
              | Sum.inl i => α i
              | Sum.inr (c, _) => γ c from edgeSpinIndices_def _ _ _ _ _]
          rfl
        change edgePropagator (G.edge e).kind D (G.edge e).weight
            (edgeSpinIndices (promoteVertex G v₀ v₁) α γ e)
            (Sum.elim (![0, z₁] : Fin 2 → _) (ePi.symm y)
              (if h₀ : (G.edge e).src = v₀ then Sum.inl 0
               else if h₁ : (G.edge e).src = v₁ then Sum.inl 1 else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩))
            (Sum.elim (![0, z₁] : Fin 2 → _) (ePi.symm y)
              (if h₀ : (G.edge e).dst = v₀ then Sum.inl 0
               else if h₁ : (G.edge e).dst = v₁ then Sum.inl 1 else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩)) =
          edgePropagator (G.edge e).kind D (G.edge e).weight
            (edgeSpinIndices (promoteVertex G v₁ v₀) α γ e)
            (Sum.elim (![z₁, 0] : Fin 2 → _) y
              (if h₁ : (G.edge e).src = v₁ then Sum.inl 0
               else if h₀ : (G.edge e).src = v₀ then Sum.inl 1 else Sum.inr ⟨_, ⟨h₁, h₀⟩⟩))
            (Sum.elim (![z₁, 0] : Fin 2 → _) y
              (if h₁ : (G.edge e).dst = v₁ then Sum.inl 0
               else if h₀ : (G.edge e).dst = v₀ then Sum.inl 1 else Sum.inr ⟨_, ⟨h₁, h₀⟩⟩))
        rw [hpos (G.edge e).src, hpos (G.edge e).dst]
        exact congrArg (fun idx ↦ edgePropagator (G.edge e).kind D (G.edge e).weight idx _ _) hidx
      have hsub : (![z₁, 0] : Fin 2 → EuclideanSpace ℝ (Fin D)) = fun j ↦ z₁ - ![0, z₁] j := by
        ext j μ; fin_cases j <;> simp
      rw [hint_eq, hsub, feynmanIntegral_sub_left]
  simp_rw [hpt, integral_const_mul]; ring

/-! ### Polar change of variables and independence of promoted internal vertex -/

private lemma toSphere_eq_smul_uniformSphere {D : ℕ} (hD : 1 ≤ D) :
    (volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere =
      ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) •
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)) := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  have hfin : Module.finrank ℝ E_sp = D := finrank_euclideanSpace_fin
  have hω : 0 < TauCeti.roundSphereVolume (D - 1) := TauCeti.roundSphereVolume_pos (D - 1)
  have huniv : (volume : Measure E_sp).toSphere univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) := by
    have hmap := congrArg (fun μ : Measure E_sp ↦ μ univ)
      (TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E_sp))
    rw [Measure.restrict_apply_univ,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, hfin,
      TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
        (by rw [hfin]; omega)] at hmap
    exact hmap.symm
  rw [TauCeti.Probability.uniformSphereMeasure_def, huniv, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hω).ne' ENNReal.ofReal_ne_top, one_smul]

private lemma polar_lintegral_sphere {D : ℕ} (hD : 1 ≤ D)
    {h : EuclideanSpace ℝ (Fin D) → ENNReal} (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin D), h x =
      ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (D - 1)) *
          ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            h (ρ • (u : EuclideanSpace ℝ (Fin D)))
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  have hfin : Module.finrank ℝ E_sp = D := finrank_euclideanSpace_fin
  have _ : Nontrivial E_sp := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfin]; omega)
  rw [TauCeti.lintegral_eq_lintegral_Ioi_setLIntegral_sphere (0 : E_sp) hh,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := mem_Ioi.mp hρ
  rw [TauCeti.setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one _ 0 hρ_pos h,
    TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).lintegral_map,
    toSphere_eq_smul_uniformSphere hD, lintegral_smul_measure, hfin, ENNReal.ofReal_pow hρ_pos.le]
  simp only [zero_add, smul_eq_mul]; ring

private lemma polar_integral_sphere {D : ℕ} (hD : 1 ≤ D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Integrable f) :
    ∫ x : EuclideanSpace ℝ (Fin D), f x =
      TauCeti.roundSphereVolume (D - 1) * ∫ ρ in Ioi (0 : ℝ), ρ ^ (D - 1) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1, f (ρ • (u : EuclideanSpace ℝ (Fin D)))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  have hfin : Module.finrank ℝ E_sp = D := finrank_euclideanSpace_fin
  have _ : Nontrivial E_sp := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfin]; omega)
  have hω : 0 < TauCeti.roundSphereVolume (D - 1) := TauCeti.roundSphereVolume_pos (D - 1)
  rw [TauCeti.integral_eq_integral_Ioi_setIntegral_sphere (0 : E_sp) hf, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := mem_Ioi.mp hρ
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one _ 0 hρ_pos f,
    TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).integral_map,
    toSphere_eq_smul_uniformSphere hD, integral_smul_measure,
    ENNReal.toReal_ofReal hω.le, hfin]
  simp only [zero_add, smul_eq_mul]; ring

private lemma inv_rpow_jacobian {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : 0 < ρ) :
    |-(ρ ^ 2)⁻¹| * (ρ⁻¹ ^ (D - 1)) = ρ ^ (D - 1) * ρ ^ (-(2 * (D : ℝ))) := by
  rw [abs_neg, abs_inv, abs_of_pos (pow_pos hρ 2), ← Real.rpow_natCast ρ 2,
    ← Real.rpow_neg hρ.le, ← Real.rpow_natCast ρ⁻¹ (D - 1), Real.inv_rpow hρ.le,
    ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ, ← Real.rpow_natCast ρ (D - 1), ← Real.rpow_add hρ]
  congr 1; rw [Nat.cast_sub hD]; ring

private lemma image_inv_Ioi : (Inv.inv '' Ioi (0 : ℝ)) = Ioi (0 : ℝ) := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ inv_pos.mpr hy, fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩

private lemma inv_Ioi_lintegral {D : ℕ} (hD : 1 ≤ D) (φ : ℝ → ENNReal) :
    (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (D - 1) * ρ ^ (-(2 * (D : ℝ)))) * φ ρ⁻¹) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) * φ r := by
  have himg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r hr ↦ (hasDerivAt_inv (mem_Ioi.mp hr).ne').hasDerivWithinAt)
    inv_injective.injOn (fun r ↦ ENNReal.ofReal (r ^ (D - 1)) * φ r)
  rw [image_inv_Ioi] at himg; rw [himg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), inv_rpow_jacobian hD (mem_Ioi.mp hρ)]

private lemma inv_Ioi_integral {D : ℕ} (hD : 1 ≤ D) (φ : ℝ → ℝ) :
    (∫ ρ in Ioi (0 : ℝ), ρ ^ (D - 1) * (ρ ^ (-(2 * (D : ℝ))) * φ ρ⁻¹)) =
      ∫ r in Ioi (0 : ℝ), r ^ (D - 1) * φ r := by
  have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r hr ↦ (hasDerivAt_inv (mem_Ioi.mp hr).ne').hasDerivWithinAt)
    inv_injective.injOn (fun r ↦ r ^ (D - 1) * φ r)
  rw [image_inv_Ioi] at himg; rw [himg]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  simp only [smul_eq_mul]; rw [← mul_assoc, ← mul_assoc, inv_rpow_jacobian hD (mem_Ioi.mp hρ)]

private def splitPiAt {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] (i₀ : ι) :
    (ι → α) ≃ᵐ α × ({i : ι // i ≠ i₀} → α) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α)
    ((Equiv.sumComm Unit {i : ι // i ≠ i₀}).trans
      ((Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i₀)))).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {i : ι // i ≠ i₀} ↦ α)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit α) (MeasurableEquiv.refl _)))

private lemma measurePreserving_splitPiAt {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasureSpace α] [SigmaFinite (volume : Measure α)] (i₀ : ι) :
    MeasurePreserving (splitPiAt (α := α) i₀) volume volume := by
  let e : Unit ⊕ {i : ι // i ≠ i₀} ≃ ι := (Equiv.sumComm Unit {i : ι // i ≠ i₀}).trans
    ((Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i₀))
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ α) e).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ {i : ι // i ≠ i₀} ↦ α)
  have h3 := (volume_preserving_funUnique Unit α).prod
    (MeasurePreserving.id (volume : Measure ({i : ι // i ≠ i₀} → α)))
  rw [← Measure.volume_eq_prod] at h3
  exact h3.comp (h2.comp h1)

private lemma splitPiAt_symm_apply {ι α : Type*} [DecidableEq ι]
    [MeasurableSpace α] (i₀ : ι) (p : α × ({i : ι // i ≠ i₀} → α)) (i : ι) :
    (splitPiAt i₀).symm p i = if h : i = i₀ then p.1 else p.2 ⟨i, h⟩ := by
  let e : Unit ⊕ {i : ι // i ≠ i₀} ≃ ι := (Equiv.sumComm Unit {i : ι // i ≠ i₀}).trans
    ((Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i₀))
  change (Equiv.piCongrLeft (fun _ : ι ↦ α) e)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {i : ι // i ≠ i₀} ↦ α)).symm
      ((MeasurableEquiv.funUnique Unit α).symm p.1, p.2)) i = _
  by_cases h : i = i₀
  · subst h; simp only [↓reduceDIte]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ α) e _ (Sum.inl ())
  · simp only [h, ↓reduceDIte]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ι ↦ α) e _ (Sum.inr ⟨i, h⟩)

private lemma lintegral_scale_enorm {W : Type*} [Fintype W] {D : ℕ}
    (K : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →
      (W → EuclideanSpace ℝ (Fin D)) → ℝ)
    (hmeasK : Measurable (fun q : EuclideanSpace ℝ (Fin D) ×
        EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D)) ↦ K q.1 q.2.1 q.2.2))
    (hK_scale : ∀ {ρ : ℝ} (_hρ : 0 < ρ) (z₁ z₂ : EuclideanSpace ℝ (Fin D))
        (w : W → EuclideanSpace ℝ (Fin D)),
      K (ρ • z₁) (ρ • z₂) (ρ • w) =
        ρ ^ (-(↑(Fintype.card W * D) + 2 * (D : ℝ))) * K z₁ z₂ w)
    {ρ : ℝ} (hρ : 0 < ρ) (z₁ u₂ : EuclideanSpace ℝ (Fin D)) :
    (∫⁻ w : W → EuclideanSpace ℝ (Fin D), ‖K z₁ (ρ • u₂) w‖ₑ) =
      ENNReal.ofReal (ρ ^ (-(2 * (D : ℝ)))) *
        ∫⁻ w : W → EuclideanSpace ℝ (Fin D), ‖K (ρ⁻¹ • z₁) u₂ w‖ₑ := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  have hfinW : Module.finrank ℝ (W → E_sp) = Fintype.card W * D := by
    rw [Module.finrank_pi_fintype ℝ]; simp [E_sp]
  have hsmul_mp : MeasurePreserving (fun w : W → E_sp ↦ ρ • w)
      ((ENNReal.ofReal (ρ ^ (Fintype.card W * D))) • (volume : Measure (W → E_sp))) volume := by
    have hm_smul : Measurable (fun w : W → E_sp ↦ ρ • w) :=
      (continuous_const_smul ρ).measurable
    refine ⟨hm_smul, ?_⟩
    rw [Measure.map_smul (ENNReal.ofReal (ρ ^ (Fintype.card W * D))) hm_smul.aemeasurable,
      Measure.map_addHaar_smul (volume : Measure (W → E_sp)) hρ.ne', hfinW, abs_inv,
      abs_of_pos (pow_pos hρ _), smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hρ.le _),
      mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), ENNReal.ofReal_one, one_smul]
  let φ : (W → E_sp) → ENNReal := fun w ↦ ‖K z₁ (ρ • u₂) w‖ₑ
  have hφ : Measurable φ :=
    (hmeasK.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).eNorm
  rw [← hsmul_mp.lintegral_comp hφ, lintegral_smul_measure]
  have hpt : ∀ w : W → E_sp, φ (ρ • w) =
      ENNReal.ofReal (ρ ^ (-(↑(Fintype.card W * D) + 2 * (D : ℝ)))) *
        ‖K (ρ⁻¹ • z₁) u₂ w‖ₑ := fun w ↦ by
    dsimp only [φ]; conv_lhs => rw [(smul_inv_smul₀ hρ.ne' z₁).symm]
    rw [hK_scale hρ (ρ⁻¹ • z₁) u₂ w, eNorm_mul,
      Real.eNorm_of_nonneg (Real.rpow_nonneg hρ.le _)]
  simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ.le _)]
  refine congrArg (· * _) (congrArg ENNReal.ofReal ?_)
  rw [← Real.rpow_natCast ρ (Fintype.card W * D), ← Real.rpow_add hρ]
  congr 1; ring

private lemma lintegral_polar_sphere_scale {W : Type*} [Fintype W] {D : ℕ} (hD : 1 ≤ D)
    (K : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →
      (W → EuclideanSpace ℝ (Fin D)) → ℝ)
    (hmeasK : Measurable (fun q : EuclideanSpace ℝ (Fin D) ×
        EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D)) ↦ K q.1 q.2.1 q.2.2))
    (hK_scale : ∀ {ρ : ℝ} (_hρ : 0 < ρ) (z₁ z₂ : EuclideanSpace ℝ (Fin D))
        (w : W → EuclideanSpace ℝ (Fin D)),
      K (ρ • z₁) (ρ • z₂) (ρ • w) =
        ρ ^ (-(↑(Fintype.card W * D) + 2 * (D : ℝ))) * K z₁ z₂ w)
    (u₁ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    (∫⁻ x₂ : EuclideanSpace ℝ (Fin D), ∫⁻ w : W → EuclideanSpace ℝ (Fin D),
        ‖K (u₁ : EuclideanSpace ℝ (Fin D)) x₂ w‖ₑ) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₂ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            (∫⁻ w : W → EuclideanSpace ℝ (Fin D),
              ‖K (r • (u₁ : EuclideanSpace ℝ (Fin D))) (u₂ : EuclideanSpace ℝ (Fin D)) w‖ₑ)
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  let H : E_sp → E_sp → ENNReal := fun z₁ z₂ ↦ ∫⁻ w : W → E_sp, ‖K z₁ z₂ w‖ₑ
  have hmeasH : Measurable (fun p : E_sp × E_sp ↦ H p.1 p.2) :=
    (hmeasK.eNorm.comp (MeasurableEquiv.prodAssoc :
      (E_sp × E_sp) × (W → E_sp) ≃ᵐ _).measurable).lintegral_prod_right'
  have hp := polar_lintegral_sphere hD (show Measurable (fun x₂ : E_sp ↦ H (u₁ : E_sp) x₂) from
    hmeasH.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ x₂ : E_sp, H (u₁ : E_sp) x₂) = _
  rw [hp]; congr 1
  have hstep : ∀ ρ ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (ρ ^ (D - 1)) *
          (∫⁻ u₂ : sphere (0 : E_sp) 1, H (u₁ : E_sp) (ρ • (u₂ : E_sp))
            ∂(TauCeti.Probability.uniformSphereMeasure E_sp)) =
        ENNReal.ofReal (ρ ^ (D - 1) * ρ ^ (-(2 * (D : ℝ)))) *
          ∫⁻ u₂ : sphere (0 : E_sp) 1, H (ρ⁻¹ • (u₁ : E_sp)) (u₂ : E_sp)
            ∂(TauCeti.Probability.uniformSphereMeasure E_sp) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := mem_Ioi.mp hρ
    simp_rw [show ∀ z₁ u₂, H z₁ (ρ • u₂) = ENNReal.ofReal (ρ ^ (-(2 * (D : ℝ)))) *
      H (ρ⁻¹ • z₁) u₂ from fun z₁ u₂ ↦ lintegral_scale_enorm K hmeasK hK_scale hρ_pos z₁ u₂]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep]
  exact inv_Ioi_lintegral hD
    (fun r ↦ ∫⁻ u₂ : sphere (0 : E_sp) 1, H (r • (u₁ : E_sp)) (u₂ : E_sp)
      ∂(TauCeti.Probability.uniformSphereMeasure E_sp))

private lemma lintegral_swap_sphere_kernel {D : ℕ} (H : EuclideanSpace ℝ (Fin D) →
      EuclideanSpace ℝ (Fin D) → ENNReal)
    (hmeasH : Measurable
      (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦ H p.1 p.2)) :
    (∫⁻ u₁ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₂ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            H (r • (u₁ : EuclideanSpace ℝ (Fin D))) (u₂ : EuclideanSpace ℝ (Fin D))
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) =
      ∫⁻ u₂ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₁ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            H (r • (u₁ : EuclideanSpace ℝ (Fin D))) (u₂ : EuclideanSpace ℝ (Fin D))
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  let S := sphere (0 : E_sp) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E_sp
  let μR := volume.restrict (Ioi (0 : ℝ))
  have hm1 : Measurable (fun q : S × ℝ ↦ ENNReal.ofReal (q.2 ^ (D - 1)) *
      ∫⁻ u₂ : S, H (q.2 • (q.1 : E_sp)) (u₂ : E_sp) ∂μS) :=
    (continuous_snd.pow (D - 1)).measurable.ennreal_ofReal.mul
      (hmeasH.comp (((continuous_snd.smul
        (continuous_subtype_val.comp continuous_fst)).measurable.comp
        measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))).lintegral_prod_right'
  have hm2 : Measurable (fun q : S × ℝ ↦ ENNReal.ofReal (q.2 ^ (D - 1)) *
      ∫⁻ u₁ : S, H (q.2 • (u₁ : E_sp)) (q.1 : E_sp) ∂μS) :=
    (continuous_snd.pow (D - 1)).measurable.ennreal_ofReal.mul
      (hmeasH.comp (((continuous_snd.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)).measurable.prodMk
        (measurable_subtype_coe.comp
          (measurable_fst.comp measurable_fst)))).lintegral_prod_right'
  change (∫⁻ u₁ : S, ∫⁻ r : ℝ, ENNReal.ofReal (r ^ (D - 1)) *
      ∫⁻ u₂ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS ∂μR ∂μS) =
    ∫⁻ u₂ : S, ∫⁻ r : ℝ, ENNReal.ofReal (r ^ (D - 1)) *
      ∫⁻ u₁ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS ∂μR ∂μS
  rw [lintegral_lintegral_swap hm1.aemeasurable]
  have hswap2 : ∀ r : ℝ, (∫⁻ u₁ : S, ENNReal.ofReal (r ^ (D - 1)) *
      (∫⁻ u₂ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS) =
      ∫⁻ u₂ : S, ENNReal.ofReal (r ^ (D - 1)) *
        (∫⁻ u₁ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS := fun r ↦ by
    have hL : (∫⁻ u₁ : S, ENNReal.ofReal (r ^ (D - 1)) *
        (∫⁻ u₂ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS) =
        ∫⁻ u₁ : S, (∫⁻ u₂ : S, ENNReal.ofReal (r ^ (D - 1)) *
          H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS :=
      lintegral_congr fun u₁ ↦ (lintegral_const_mul' (ENNReal.ofReal (r ^ (D - 1)))
        (fun u₂ : S ↦ H (r • (u₁ : E_sp)) (u₂ : E_sp)) ENNReal.ofReal_ne_top).symm
    have hR : (∫⁻ u₂ : S, ENNReal.ofReal (r ^ (D - 1)) *
        (∫⁻ u₁ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS) =
        ∫⁻ u₂ : S, (∫⁻ u₁ : S, ENNReal.ofReal (r ^ (D - 1)) *
          H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS :=
      lintegral_congr fun u₂ ↦ (lintegral_const_mul' (ENNReal.ofReal (r ^ (D - 1)))
        (fun u₁ : S ↦ H (r • (u₁ : E_sp)) (u₂ : E_sp)) ENNReal.ofReal_ne_top).symm
    rw [hL, hR]
    have hm_pair : Measurable (fun p : S × S ↦
        ENNReal.ofReal (r ^ (D - 1)) * H (r • (p.1 : E_sp)) (p.2 : E_sp)) :=
      (ENNReal.measurable_ofReal.comp measurable_const).mul
        (hmeasH.comp ((((continuous_const_smul r).comp continuous_subtype_val).measurable.comp
          measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)))
    exact lintegral_lintegral_swap hm_pair.aemeasurable
  refine (lintegral_congr hswap2).trans ?_
  exact lintegral_lintegral_swap (hm2.comp measurable_swap).aemeasurable

private lemma lintegral_swap_sphere_enorm {W : Type*} [Fintype W] {D : ℕ} (hD : 1 ≤ D)
    (K : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →
      (W → EuclideanSpace ℝ (Fin D)) → ℝ)
    (hmeasK : Measurable (fun q : EuclideanSpace ℝ (Fin D) ×
        EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D)) ↦ K q.1 q.2.1 q.2.2))
    (hK_scale : ∀ {ρ : ℝ} (_hρ : 0 < ρ) (z₁ z₂ : EuclideanSpace ℝ (Fin D))
        (w : W → EuclideanSpace ℝ (Fin D)),
      K (ρ • z₁) (ρ • z₂) (ρ • w) =
        ρ ^ (-(↑(Fintype.card W * D) + 2 * (D : ℝ))) * K z₁ z₂ w)
    (hintK : Integrable
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
          (EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D))) ↦
        K (q.1 : EuclideanSpace ℝ (Fin D)) q.2.1 q.2.2)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod
        (volume.prod volume))) :
    (∫⁻ u₁ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₂ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            (∫⁻ w : W → EuclideanSpace ℝ (Fin D),
              ‖K (r • (u₁ : EuclideanSpace ℝ (Fin D))) (u₂ : EuclideanSpace ℝ (Fin D)) w‖ₑ)
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) < ⊤ ∧
      Integrable
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
            (EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D))) ↦
          K q.2.1 (q.1 : EuclideanSpace ℝ (Fin D)) q.2.2)
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod
          (volume.prod volume)) := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  let S := sphere (0 : E_sp) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E_sp
  let μR := volume.restrict (Ioi (0 : ℝ))
  let H : E_sp → E_sp → ENNReal := fun z₁ z₂ ↦ ∫⁻ w : W → E_sp, ‖K z₁ z₂ w‖ₑ
  have hmeasH : Measurable (fun p : E_sp × E_sp ↦ H p.1 p.2) :=
    (hmeasK.eNorm.comp (MeasurableEquiv.prodAssoc :
      (E_sp × E_sp) × (W → E_sp) ≃ᵐ _).measurable).lintegral_prod_right'
  have hH_polar₁ : ∀ u₁ : S, (∫⁻ x₂ : E_sp, H (u₁ : E_sp) x₂) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₂ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS :=
    lintegral_polar_sphere_scale hD K hmeasK hK_scale
  have hH_polar₂ : ∀ u₂ : S, (∫⁻ x₁ : E_sp, H x₁ (u₂ : E_sp)) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₁ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS := fun u₂ ↦
    polar_lintegral_sphere hD (show Measurable (fun x₁ : E_sp ↦ H x₁ (u₂ : E_sp)) from
      hmeasH.comp (measurable_id.prodMk measurable_const))
  have hlin₁_lt : (∫⁻ u₁ : S, (∫⁻ x₂ : E_sp, H (u₁ : E_sp) x₂) ∂μS) < ⊤ := by
    have hfin_prod := hintK.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_prod (fun q : S × (E_sp × (W → E_sp)) ↦ ‖K (q.1 : E_sp) q.2.1 q.2.2‖ₑ)
        (hmeasK.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
          measurable_snd)).eNorm.aemeasurable] at hfin_prod
    refine lt_of_eq_of_lt (lintegral_congr fun u₁ ↦ ?_) hfin_prod
    change _ = ∫⁻ p : E_sp × (W → E_sp), ‖K (u₁ : E_sp) p.1 p.2‖ₑ ∂(volume.prod volume)
    rw [lintegral_prod (fun p : E_sp × (W → E_sp) ↦ ‖K (u₁ : E_sp) p.1 p.2‖ₑ)
      (hmeasK.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable]
  have hm1 : Measurable (fun q : S × ℝ ↦ ENNReal.ofReal (q.2 ^ (D - 1)) *
      ∫⁻ u₂ : S, H (q.2 • (q.1 : E_sp)) (u₂ : E_sp) ∂μS) :=
    (continuous_snd.pow (D - 1)).measurable.ennreal_ofReal.mul
      (hmeasH.comp (((continuous_snd.smul
        (continuous_subtype_val.comp continuous_fst)).measurable.comp
        measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))).lintegral_prod_right'
  have hω := TauCeti.roundSphereVolume_pos (D - 1)
  have hlt_inner : (∫⁻ u₁ : S, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
      ∫⁻ u₂ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS) < ⊤ := by
    have hmul_lt : ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) *
        (∫⁻ u₁ : S, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₂ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS) < ⊤ := by
      have heq_p : ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) *
          (∫⁻ u₁ : S, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
            ∫⁻ u₂ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS) =
          ∫⁻ u₁ : S, (∫⁻ x₂ : E_sp, H (u₁ : E_sp) x₂) ∂μS := by
        simp_rw [hH_polar₁]
        exact (lintegral_const_mul _ (hm1.lintegral_prod_right' (ν := μR))).symm
      rw [heq_p]; exact hlin₁_lt
    rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact False.elim ((ENNReal.ofReal_pos.mpr hω).ne' h0)
    · simp [h0]
  refine ⟨hlt_inner, ?_⟩
  have hlin_eq : (∫⁻ u₁ : S, (∫⁻ x₂ : E_sp, H (u₁ : E_sp) x₂) ∂μS) =
      ∫⁻ u₂ : S, (∫⁻ x₁ : E_sp, H x₁ (u₂ : E_sp)) ∂μS := by
    simp_rw [hH_polar₁, hH_polar₂]
    have hm2 : Measurable (fun q : S × ℝ ↦ ENNReal.ofReal (q.2 ^ (D - 1)) *
        ∫⁻ u₁ : S, H (q.2 • (u₁ : E_sp)) (q.1 : E_sp) ∂μS) :=
      (continuous_snd.pow (D - 1)).measurable.ennreal_ofReal.mul
        (hmeasH.comp (((continuous_snd.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd)).measurable.prodMk
          (measurable_subtype_coe.comp
            (measurable_fst.comp measurable_fst)))).lintegral_prod_right'
    rw [lintegral_const_mul _ (hm1.lintegral_prod_right' (ν := μR)),
      lintegral_const_mul _ (hm2.lintegral_prod_right' (ν := μR))]
    exact congrArg (ENNReal.ofReal (TauCeti.roundSphereVolume (D - 1)) * ·)
      (lintegral_swap_sphere_kernel H hmeasH)
  refine ⟨(hmeasK.comp (measurable_snd.fst.prodMk
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd.snd))).aestronglyMeasurable,
    ?_⟩
  have hmK₂ : Measurable
      (fun q : S × (E_sp × (W → E_sp)) ↦ ‖K q.2.1 (q.1 : E_sp) q.2.2‖ₑ) :=
    (hmeasK.comp (measurable_snd.fst.prodMk
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd.snd))).eNorm
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_prod (fun q : S × (E_sp × (W → E_sp)) ↦ ‖K q.2.1 (q.1 : E_sp) q.2.2‖ₑ)
      hmK₂.aemeasurable]
  have heq₂ : (∫⁻ u₂ : S, (∫⁻ p : E_sp × (W → E_sp), ‖K p.1 (u₂ : E_sp) p.2‖ₑ
      ∂(volume.prod volume)) ∂μS) =
      ∫⁻ u₂ : S, (∫⁻ x₁ : E_sp, H x₁ (u₂ : E_sp)) ∂μS := by
    refine lintegral_congr fun u₂ ↦ ?_
    rw [lintegral_prod (fun p : E_sp × (W → E_sp) ↦ ‖K p.1 (u₂ : E_sp) p.2‖ₑ)
      (hmeasK.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).eNorm.aemeasurable]
  rw [heq₂, ← hlin_eq]; exact hlin₁_lt

private lemma swap_sphere_polar_double_integral {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (H : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ENNReal)
    (hmeas_g : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦ g p.1 p.2))
    (hleH : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin D), ‖g z₁ z₂‖ₑ ≤ H z₁ z₂)
    (hH_lt : (∫⁻ u₁ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₂ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            H (r • (u₁ : EuclideanSpace ℝ (Fin D))) (u₂ : EuclideanSpace ℝ (Fin D))
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) < ⊤) :
    (∫ u₁ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (D - 1) *
          ∫ u₂ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            g (r • (u₁ : EuclideanSpace ℝ (Fin D))) (u₂ : EuclideanSpace ℝ (Fin D))
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) =
      ∫ u₂ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (D - 1) *
          ∫ u₁ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            g (r • (u₁ : EuclideanSpace ℝ (Fin D))) (u₂ : EuclideanSpace ℝ (Fin D))
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  let S := sphere (0 : E_sp) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E_sp
  let μR := volume.restrict (Ioi (0 : ℝ))
  have hint_triple : Integrable (fun q : (S × S) × ℝ ↦
      q.2 ^ (D - 1) * g (q.2 • (q.1.1 : E_sp)) (q.1.2 : E_sp)) ((μS.prod μS).prod μR) := by
    have hsm : StronglyMeasurable (fun q : (S × S) × ℝ ↦
        q.2 ^ (D - 1) * g (q.2 • (q.1.1 : E_sp)) (q.1.2 : E_sp)) :=
      (continuous_snd.pow (D - 1)).stronglyMeasurable.mul (hmeas_g.comp_measurable
        (((continuous_snd.smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).measurable).prodMk
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))))
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hsm.measurable.eNorm.aemeasurable]
    have hle : (∫⁻ p : S × S, (∫⁻ r : ℝ,
        ‖r ^ (D - 1) * g (r • (p.1 : E_sp)) (p.2 : E_sp)‖ₑ ∂μR) ∂μS.prod μS) ≤
        ∫⁻ u₁ : S, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (D - 1)) *
          ∫⁻ u₂ : S, H (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS := by
      rw [lintegral_prod _ (hsm.measurable.eNorm.lintegral_prod_right').aemeasurable]
      refine lintegral_mono fun u₁ ↦ ?_
      have hswap_sm : Measurable
          (fun q : S × ℝ ↦ ‖q.2 ^ (D - 1) * g (q.2 • (u₁ : E_sp)) (q.1 : E_sp)‖ₑ) :=
        hsm.measurable.eNorm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      rw [lintegral_lintegral_swap
        (f := fun (u₂ : S) (r : ℝ) ↦ ‖r ^ (D - 1) * g (r • (u₁ : E_sp)) (u₂ : E_sp)‖ₑ)
        hswap_sm.aemeasurable]
      refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
      have hcm := lintegral_const_mul' (ENNReal.ofReal (r ^ (D - 1)))
        (fun u₂ : S ↦ H (r • (u₁ : E_sp)) (u₂ : E_sp)) ENNReal.ofReal_ne_top (μ := μS)
      rw [← hcm]
      refine lintegral_mono fun u₂ ↦ ?_
      rw [eNorm_mul, Real.eNorm_of_nonneg (pow_nonneg (mem_Ioi.mp hr).le _)]
      gcongr; exact hleH _ _
    exact lt_of_le_of_lt hle hH_lt
  let mp_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (S × S) × ℝ ≃ᵐ S × (S × ℝ))
      ((μS.prod μS).prod μR) (μS.prod (μS.prod μR)) :=
    measurePreserving_prodAssoc μS μS μR
  have h_assoc := mp_assoc.symm.integrable_comp_of_integrable hint_triple
  have h_r12 :=
    ((MeasurePreserving.id μS).prod Measure.measurePreserving_swap).integrable_comp_of_integrable
      h_assoc
  have h_swap :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id μR)).integrable_comp_of_integrable
      hint_triple
  have h_assoc₂ := mp_assoc.symm.integrable_comp_of_integrable h_swap
  have h_r21 :=
    ((MeasurePreserving.id μS).prod Measure.measurePreserving_swap).integrable_comp_of_integrable
      h_assoc₂
  let F : (S × S) × ℝ → ℝ := fun q ↦ q.2 ^ (D - 1) * g (q.2 • (q.1.1 : E_sp)) (q.1.2 : E_sp)
  let mp_swap : MeasurePreserving (MeasurableEquiv.prodComm : S × ℝ ≃ᵐ ℝ × S)
      (μS.prod μR) (μR.prod μS) := Measure.measurePreserving_swap
  have h1 : (∫ u₁ : S, (∫ r : ℝ, r ^ (D - 1) *
      (∫ u₂ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μR) ∂μS) =
      ∫ p : S × S, (∫ r : ℝ, r ^ (D - 1) * g (r • (p.1 : E_sp)) (p.2 : E_sp) ∂μR)
        ∂μS.prod μS := by
    have hcongr : (∫ u₁ : S, (∫ r : ℝ, r ^ (D - 1) *
        (∫ u₂ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μR) ∂μS) =
        ∫ u₁ : S, (∫ p : S × ℝ, (F ∘ MeasurableEquiv.prodAssoc.symm) (u₁, p)
          ∂μS.prod μR) ∂μS := by
      refine integral_congr_ae ?_; filter_upwards [h_r12.prod_right_ae] with u₁ hr12
      have hcr : (∫ r : ℝ, r ^ (D - 1) * (∫ u₂ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μR) =
          ∫ r : ℝ, (∫ u₂ : S, r ^ (D - 1) * g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μR :=
        integral_congr_ae (ae_of_all _ fun r ↦ (integral_const_mul _ _).symm)
      have hint_u₁ : Integrable
          (fun p : ℝ × S ↦ p.1 ^ (D - 1) * g (p.1 • (u₁ : E_sp)) (p.2 : E_sp)) (μR.prod μS) :=
        hr12
      rw [hcr, ← integral_prod _ hint_u₁, ← mp_swap.integral_comp']
      rfl
    rw [hcongr, ← integral_prod _ h_assoc, ← mp_assoc.integral_comp',
      ← integral_prod _ hint_triple]
    rfl
  have h2 : (∫ u₂ : S, (∫ r : ℝ, r ^ (D - 1) *
      (∫ u₁ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μR) ∂μS) =
      ∫ p : S × S, (∫ r : ℝ, r ^ (D - 1) * g (r • (p.1 : E_sp)) (p.2 : E_sp) ∂μR)
        ∂μS.prod μS := by
    have hcongr₂ : (∫ u₂ : S, (∫ r : ℝ, r ^ (D - 1) *
        (∫ u₁ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μR) ∂μS) =
        ∫ u₂ : S, (∫ p : S × ℝ,
          ((F ∘ Prod.map Prod.swap id) ∘ MeasurableEquiv.prodAssoc.symm) (u₂, p)
          ∂μS.prod μR) ∂μS := by
      refine integral_congr_ae ?_; filter_upwards [h_r21.prod_right_ae] with u₂ hr21
      have hcr : (∫ r : ℝ, r ^ (D - 1) * (∫ u₁ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μR) =
          ∫ r : ℝ, (∫ u₁ : S, r ^ (D - 1) * g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μR :=
        integral_congr_ae (ae_of_all _ fun r ↦ (integral_const_mul _ _).symm)
      have hint_u₂ : Integrable
          (fun p : ℝ × S ↦ p.1 ^ (D - 1) * g (p.1 • (p.2 : E_sp)) (u₂ : E_sp)) (μR.prod μS) :=
        hr21
      rw [hcr, ← integral_prod _ hint_u₂, ← mp_swap.integral_comp']
      rfl
    let mp_swapR : MeasurePreserving
        ((MeasurableEquiv.prodComm : S × S ≃ᵐ S × S).prodCongr (MeasurableEquiv.refl ℝ))
        ((μS.prod μS).prod μR) ((μS.prod μS).prod μR) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id μR)
    rw [hcongr₂, ← integral_prod _ h_assoc₂, ← mp_assoc.integral_comp', ← mp_swapR.integral_comp',
      ← integral_prod _ hint_triple]
    rfl
  rw [h1, h2]

private lemma swap_polar_lintegral_eq {W : Type*} [Fintype W] {D : ℕ} (hD : 1 ≤ D)
    (K : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →
      (W → EuclideanSpace ℝ (Fin D)) → ℝ)
    (hmeasK : Measurable (fun q : EuclideanSpace ℝ (Fin D) ×
        EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D)) ↦ K q.1 q.2.1 q.2.2))
    (hK_scale : ∀ {ρ : ℝ} (_hρ : 0 < ρ) (z₁ z₂ : EuclideanSpace ℝ (Fin D))
        (w : W → EuclideanSpace ℝ (Fin D)),
      K (ρ • z₁) (ρ • z₂) (ρ • w) =
        ρ ^ (-(↑(Fintype.card W * D) + 2 * (D : ℝ))) * K z₁ z₂ w)
    (hintK : Integrable
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
          (EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D))) ↦
        K (q.1 : EuclideanSpace ℝ (Fin D)) q.2.1 q.2.2)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod
        (volume.prod volume))) :
    Integrable
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
          (EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D))) ↦
        K q.2.1 (q.1 : EuclideanSpace ℝ (Fin D)) q.2.2)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod
        (volume.prod volume)) ∧
      (∫ u₁ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
          (∫ p : EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D)),
            K (u₁ : EuclideanSpace ℝ (Fin D)) p.1 p.2)
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) =
        ∫ u₂ : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
          (∫ p : EuclideanSpace ℝ (Fin D) × (W → EuclideanSpace ℝ (Fin D)),
            K p.1 (u₂ : EuclideanSpace ℝ (Fin D)) p.2)
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  let E_sp := EuclideanSpace ℝ (Fin D)
  let S := sphere (0 : E_sp) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E_sp
  have hfinW : Module.finrank ℝ (W → E_sp) = Fintype.card W * D := by
    rw [Module.finrank_pi_fintype ℝ]; simp [E_sp]
  obtain ⟨hH_lt, hintK₂⟩ := lintegral_swap_sphere_enorm hD K hmeasK hK_scale hintK
  refine ⟨hintK₂, ?_⟩
  let g : E_sp → E_sp → ℝ := fun z₁ z₂ ↦ ∫ w : W → E_sp, K z₁ z₂ w
  let H : E_sp → E_sp → ENNReal := fun z₁ z₂ ↦ ∫⁻ w : W → E_sp, ‖K z₁ z₂ w‖ₑ
  have hg_scale : ∀ {ρ : ℝ} (hρ : 0 < ρ) (z₁ u₂ : E_sp),
      g z₁ (ρ • u₂) = ρ ^ (-(2 * (D : ℝ))) * g (ρ⁻¹ • z₁) u₂ := fun {ρ} hρ z₁ u₂ ↦ by
    dsimp only [g]
    have hcomp := Measure.integral_comp_smul (μ := (volume : Measure (W → E_sp)))
      (fun w : W → E_sp ↦ K z₁ (ρ • u₂) w) ρ
    rw [hfinW, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hρ _))] at hcomp
    have hint_w : (∫ w : W → E_sp, K z₁ (ρ • u₂) w) =
        ρ ^ (Fintype.card W * D) * ∫ w : W → E_sp, K z₁ (ρ • u₂) (ρ • w) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul]
    have hpt : ∀ w : W → E_sp, K z₁ (ρ • u₂) (ρ • w) =
        ρ ^ (-(↑(Fintype.card W * D) + 2 * (D : ℝ))) * K (ρ⁻¹ • z₁) u₂ w := fun w ↦ by
      conv_lhs => rw [(smul_inv_smul₀ hρ.ne' z₁).symm]
      exact hK_scale hρ (ρ⁻¹ • z₁) u₂ w
    rw [hint_w]; simp_rw [hpt, integral_const_mul, ← mul_assoc]
    rw [← Real.rpow_natCast ρ (Fintype.card W * D), ← Real.rpow_add hρ]; congr 2; ring
  have hlhs_polar : (∫ u₁ : S, (∫ p : E_sp × (W → E_sp), K (u₁ : E_sp) p.1 p.2) ∂μS) =
      TauCeti.roundSphereVolume (D - 1) * ∫ u₁ : S, (∫ r in Ioi (0 : ℝ), r ^ (D - 1) *
        ∫ u₂ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hintK.prod_right_ae] with u₁ hu₁
    change (∫ z : E_sp × (W → E_sp), K (u₁ : E_sp) z.1 z.2 ∂(volume.prod volume)) = _
    rw [integral_prod _ hu₁, polar_integral_sphere hD hu₁.integral_prod_left]; congr 1
    have hstep : ∀ ρ ∈ Ioi (0 : ℝ), ρ ^ (D - 1) * (∫ u₂ : S, g (u₁ : E_sp) (ρ • (u₂ : E_sp)) ∂μS) =
        ρ ^ (D - 1) * (ρ ^ (-(2 * (D : ℝ))) *
          ∫ u₂ : S, g (ρ⁻¹ • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) := fun ρ hρ ↦ by
      simp_rw [hg_scale (mem_Ioi.mp hρ) (u₁ : E_sp)]; rw [integral_const_mul]
    change (∫ r in Ioi (0 : ℝ), r ^ (D - 1) * ∫ u₂ : S, g (u₁ : E_sp) (r • (u₂ : E_sp)) ∂μS) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hstep]
    exact inv_Ioi_integral hD (fun r ↦ ∫ u₂ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS)
  have hrhs_polar : (∫ u₂ : S, (∫ p : E_sp × (W → E_sp), K p.1 (u₂ : E_sp) p.2) ∂μS) =
      TauCeti.roundSphereVolume (D - 1) * ∫ u₂ : S, (∫ r in Ioi (0 : ℝ), r ^ (D - 1) *
        ∫ u₁ : S, g (r • (u₁ : E_sp)) (u₂ : E_sp) ∂μS) ∂μS := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hintK₂.prod_right_ae] with u₂ hu₂
    change (∫ z : E_sp × (W → E_sp), K z.1 (u₂ : E_sp) z.2 ∂(volume.prod volume)) = _
    rw [integral_prod _ hu₂, polar_integral_sphere hD hu₂.integral_prod_left]
  rw [hlhs_polar, hrhs_polar]; congr 1
  have hmeas_g : StronglyMeasurable (fun p : E_sp × E_sp ↦ g p.1 p.2) :=
    (hmeasK.comp
      (MeasurableEquiv.prodAssoc : (E_sp × E_sp) × (W → E_sp) ≃ᵐ _).measurable
    ).stronglyMeasurable.integral_prod_right'
  exact swap_sphere_polar_double_integral g H hmeas_g
    (fun z₁ z₂ ↦ eNorm_integral_le_lintegral_eNorm _) hH_lt

/-- Lemma 3(b) (`\label{lem:period}`, `gft2.tex:458--463`): for $D \ge 3$ and $N_G = 0$,
`onePointIntegral` (and joint sphere-internal integrability) is independent of the choice of
promoted internal vertex $v_1 \neq v_0$ vs $v_2 \neq v_0$. -/
theorem onePointIntegral_promote_indep {V E I C : Type*} {D : ℕ} (hD : 3 ≤ D)
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype C] [DecidableEq C]
    (G : PeriodSpinGraph V E I C) {v₀ v₁ v₂ : V} (hv₁ : v₁ ≠ v₀) (hv₂ : v₂ ≠ v₀)
    (hN : scalingWeight D (onePointGraph G v₀) = 0) (α : I → Fin D)
    (hint : Integrable
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
          ({v : V // v ≠ v₀ ∧ v ≠ v₁} → EuclideanSpace ℝ (Fin D)) ↦
        feynmanIntegrand D (promoteVertex G v₀ v₁)
          ![0, (p.1 : EuclideanSpace ℝ (Fin D))] α p.2)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod volume)) :
    Integrable
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
          ({v : V // v ≠ v₀ ∧ v ≠ v₂} → EuclideanSpace ℝ (Fin D)) ↦
        feynmanIntegrand D (promoteVertex G v₀ v₂)
          ![0, (p.1 : EuclideanSpace ℝ (Fin D))] α p.2)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod volume) ∧
      onePointIntegral D G v₀ v₁ 1 α = onePointIntegral D G v₀ v₂ 1 α := by
  rcases eq_or_ne v₁ v₂ with rfl | h12; · exact ⟨hint, rfl⟩
  have hD1 : 1 ≤ D := by omega
  have hD2 : D ≠ 2 := by omega
  let E_sp := EuclideanSpace ℝ (Fin D)
  let S := sphere (0 : E_sp) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E_sp
  let W₁ := {v : V // v ≠ v₀ ∧ v ≠ v₁}; let W₂ := {v : V // v ≠ v₀ ∧ v ≠ v₂}
  let W := {v : V // v ≠ v₀ ∧ v ≠ v₁ ∧ v ≠ v₂}
  let eqW₁ : {u : W₁ // u ≠ ⟨v₂, hv₂, h12.symm⟩} ≃ W :=
    ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, u.2.1, u.2.2, fun h ↦ hu (Subtype.ext h)⟩,
     fun w ↦ ⟨⟨w.1, w.2.1, w.2.2.1⟩, fun h ↦ w.2.2.2 (congrArg Subtype.val h)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqW₂ : {u : W₂ // u ≠ ⟨v₁, hv₁, h12⟩} ≃ W :=
    ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, u.2.1, fun h ↦ hu (Subtype.ext h), u.2.2⟩,
     fun w ↦ ⟨⟨w.1, w.2.1, w.2.2.2⟩, fun h ↦ w.2.2.1 (congrArg Subtype.val h)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₁ : E_sp × (W → E_sp) ≃ᵐ (W₁ → E_sp) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl E_sp)
      (MeasurableEquiv.arrowCongr' eqW₁.symm (MeasurableEquiv.refl E_sp))).trans
      (splitPiAt (α := E_sp) (⟨v₂, hv₂, h12.symm⟩ : W₁)).symm
  let e₂ : E_sp × (W → E_sp) ≃ᵐ (W₂ → E_sp) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl E_sp)
      (MeasurableEquiv.arrowCongr' eqW₂.symm (MeasurableEquiv.refl E_sp))).trans
      (splitPiAt (α := E_sp) (⟨v₁, hv₁, h12⟩ : W₂)).symm
  have hmp₁ : MeasurePreserving e₁ volume volume :=
    (measurePreserving_splitPiAt (α := E_sp) (⟨v₂, hv₂, h12.symm⟩ : W₁)).symm.comp
      ((MeasurePreserving.id volume).prod
        (volume_preserving_arrowCongr' eqW₁.symm (MeasurableEquiv.refl E_sp)
          (MeasurePreserving.id volume)))
  have hmp₂ : MeasurePreserving e₂ volume volume :=
    (measurePreserving_splitPiAt (α := E_sp) (⟨v₁, hv₁, h12⟩ : W₂)).symm.comp
      ((MeasurePreserving.id volume).prod
        (volume_preserving_arrowCongr' eqW₂.symm (MeasurableEquiv.refl E_sp)
          (MeasurePreserving.id volume)))
  have he₁ : ∀ (p : E_sp × (W → E_sp)) (w₁ : W₁),
      e₁ p w₁ = if h : w₁ = ⟨v₂, hv₂, h12.symm⟩ then p.1 else p.2 (eqW₁ ⟨w₁, h⟩) :=
    fun ⟨x₂, w⟩ w₁ ↦ by
      dsimp only [e₁]; rw [MeasurableEquiv.coe_trans, Function.comp_apply, splitPiAt_symm_apply]
      split_ifs <;> rfl
  have he₂ : ∀ (p : E_sp × (W → E_sp)) (w₂ : W₂),
      e₂ p w₂ = if h : w₂ = ⟨v₁, hv₁, h12⟩ then p.1 else p.2 (eqW₂ ⟨w₂, h⟩) :=
    fun ⟨x₁, w⟩ w₂ ↦ by
      dsimp only [e₂]; rw [MeasurableEquiv.coe_trans, Function.comp_apply, splitPiAt_symm_apply]
      split_ifs <;> rfl
  let posK : E_sp → E_sp → (W → E_sp) → V → E_sp := fun z₁ z₂ w v ↦
    if h₀ : v = v₀ then 0 else if h₁ : v = v₁ then z₁
    else if h₂ : v = v₂ then z₂ else w ⟨v, h₀, h₁, h₂⟩
  let K : E_sp → E_sp → (W → E_sp) → ℝ := fun z₁ z₂ w ↦ ∑ γ : C → Fin D, ∏ e : E,
    edgePropagator (G.edge e).kind D (G.edge e).weight
      (edgeSpinIndices (onePointGraph G v₀) α γ e)
      (posK z₁ z₂ w (G.edge e).src) (posK z₁ z₂ w (G.edge e).dst)
  have hK₁ : ∀ (z₁ : E_sp) (p : E_sp × (W → E_sp)),
      feynmanIntegrand D (promoteVertex G v₀ v₁) ![0, z₁] α (e₁ p) = K z₁ p.1 p.2 :=
    fun z₁ ⟨x₂, w⟩ ↦ by
      rw [feynmanIntegrand_def]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
      have hv_eq : ∀ v : V, Sum.elim (![0, z₁] : Fin 2 → E_sp) (e₁ (x₂, w))
            (if h₀ : v = v₀ then Sum.inl 0
             else if h₁ : v = v₁ then Sum.inl 1 else Sum.inr ⟨v, ⟨h₀, h₁⟩⟩) =
          posK z₁ x₂ w v := fun v ↦ by
        by_cases h₀ : v = v₀
        · simp [posK, h₀]
        · by_cases h₁ : v = v₁
          · subst h₁; simp [posK, h₀]
          · by_cases h₂ : v = v₂
            · subst h₂; simp [posK, h₀, h₁, he₁]
            · have hne : (⟨v, h₀, h₁⟩ : W₁) ≠ ⟨v₂, hv₂, h12.symm⟩ :=
                fun h ↦ h₂ (congrArg Subtype.val h)
              simp only [h₀, h₁, ↓reduceDIte, Sum.elim_inr, he₁,
                dite_eq_right_of_eq_false (eq_false hne), posK, h₂]; rfl
      have hidx : edgeSpinIndices (promoteVertex G v₀ v₁) α γ e =
          edgeSpinIndices (onePointGraph G v₀) α γ e := by
        funext j
        rw [edgeSpinIndices_def,
          show edgeSpinIndices (onePointGraph G v₀) α γ e j =
            match (onePointGraph G v₀).wiring ⟨e, j⟩ with
            | Sum.inl i => α i | Sum.inr (c, _) => γ c from edgeSpinIndices_def _ _ _ _ _]
        rfl
      change edgePropagator (G.edge e).kind D (G.edge e).weight
          (edgeSpinIndices (promoteVertex G v₀ v₁) α γ e)
          (Sum.elim (![0, z₁] : Fin 2 → E_sp) (e₁ (x₂, w))
            (if h₀ : (G.edge e).src = v₀ then Sum.inl 0
             else if h₁ : (G.edge e).src = v₁ then Sum.inl 1 else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩))
          (Sum.elim (![0, z₁] : Fin 2 → E_sp) (e₁ (x₂, w))
            (if h₀ : (G.edge e).dst = v₀ then Sum.inl 0
             else if h₁ : (G.edge e).dst = v₁ then Sum.inl 1 else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩)) = _
      rw [hv_eq (G.edge e).src, hv_eq (G.edge e).dst]
      exact congrArg (fun idx ↦ edgePropagator (G.edge e).kind D (G.edge e).weight idx _ _) hidx
  have hK₂ : ∀ (z₂ : E_sp) (p : E_sp × (W → E_sp)),
      feynmanIntegrand D (promoteVertex G v₀ v₂) ![0, z₂] α (e₂ p) = K p.1 z₂ p.2 :=
    fun z₂ ⟨x₁, w⟩ ↦ by
      rw [feynmanIntegrand_def]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
      have hv_eq : ∀ v : V, Sum.elim (![0, z₂] : Fin 2 → E_sp) (e₂ (x₁, w))
            (if h₀ : v = v₀ then Sum.inl 0
             else if h₂ : v = v₂ then Sum.inl 1 else Sum.inr ⟨v, ⟨h₀, h₂⟩⟩) =
          posK x₁ z₂ w v := fun v ↦ by
        by_cases h₀ : v = v₀
        · simp [posK, h₀]
        · by_cases h₂ : v = v₂
          · subst h₂; simp [posK, h₀, h12.symm]
          · by_cases h₁ : v = v₁
            · subst h₁; simp [posK, h₀, h₂, he₂]
            · have hne : (⟨v, h₀, h₂⟩ : W₂) ≠ ⟨v₁, hv₁, h12⟩ :=
                fun h ↦ h₁ (congrArg Subtype.val h)
              simp only [h₀, h₂, ↓reduceDIte, Sum.elim_inr, he₂,
                dite_eq_right_of_eq_false (eq_false hne), posK, h₁]; rfl
      have hidx : edgeSpinIndices (promoteVertex G v₀ v₂) α γ e =
          edgeSpinIndices (onePointGraph G v₀) α γ e := by
        funext j
        rw [edgeSpinIndices_def,
          show edgeSpinIndices (onePointGraph G v₀) α γ e j =
            match (onePointGraph G v₀).wiring ⟨e, j⟩ with
            | Sum.inl i => α i | Sum.inr (c, _) => γ c from edgeSpinIndices_def _ _ _ _ _]
        rfl
      change edgePropagator (G.edge e).kind D (G.edge e).weight
          (edgeSpinIndices (promoteVertex G v₀ v₂) α γ e)
          (Sum.elim (![0, z₂] : Fin 2 → E_sp) (e₂ (x₁, w))
            (if h₀ : (G.edge e).src = v₀ then Sum.inl 0
             else if h₂ : (G.edge e).src = v₂ then Sum.inl 1 else Sum.inr ⟨_, ⟨h₀, h₂⟩⟩))
          (Sum.elim (![0, z₂] : Fin 2 → E_sp) (e₂ (x₁, w))
            (if h₀ : (G.edge e).dst = v₀ then Sum.inl 0
             else if h₂ : (G.edge e).dst = v₂ then Sum.inl 1 else Sum.inr ⟨_, ⟨h₀, h₂⟩⟩)) = _
      rw [hv_eq (G.edge e).src, hv_eq (G.edge e).dst]
      exact congrArg (fun idx ↦ edgePropagator (G.edge e).kind D (G.edge e).weight idx _ _) hidx
  have hmeasK : Measurable (fun q : E_sp × E_sp × (W → E_sp) ↦ K q.1 q.2.1 q.2.2) := by
    have heq : (fun q : E_sp × E_sp × (W → E_sp) ↦ K q.1 q.2.1 q.2.2) =
        (fun p : (Fin 2 → E_sp) × (W₁ → E_sp) ↦
          feynmanIntegrand D (promoteVertex G v₀ v₁) p.1 α p.2) ∘
        fun q : E_sp × E_sp × (W → E_sp) ↦ (![0, q.1], e₁ q.2) := by
      ext ⟨z₁, x₂, w⟩; exact (hK₁ z₁ (x₂, w)).symm
    rw [heq]; refine (measurable_feynmanIntegrand D (promoteVertex G v₀ v₁) α).comp
      (Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_) (e₁.measurable.comp measurable_snd))
    fin_cases j <;> [exact measurable_const; exact measurable_fst]
  have hcardW : Fintype.card {v : V // v ≠ v₀} = Fintype.card W + 2 := by
    have hc1 : Fintype.card W₁ = Fintype.card W + 1 := by
      rw [← Fintype.card_congr eqW₁, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have : 0 < Fintype.card W₁ := Fintype.card_pos_iff.mpr ⟨⟨v₂, hv₂, h12.symm⟩⟩; omega
    have hsub : Fintype.card {u : {v : V // v ≠ v₀} // u ≠ ⟨v₁, hv₁⟩} =
        Fintype.card {v : V // v ≠ v₀} - 1 := by
      rw [Fintype.card_subtype_compl (p := fun u : {v : V // v ≠ v₀} ↦ u = ⟨v₁, hv₁⟩),
        Fintype.card_subtype_eq]
    have eq0 : {u : {v : V // v ≠ v₀} // u ≠ ⟨v₁, hv₁⟩} ≃ W₁ :=
      ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, u.2, fun h ↦ hu (Subtype.ext h)⟩,
       fun w ↦ ⟨⟨w.1, w.2.1⟩, fun h ↦ w.2.2 (congrArg Subtype.val h)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eq0] at hsub
    have : 0 < Fintype.card {v : V // v ≠ v₀} := Fintype.card_pos_iff.mpr ⟨⟨v₁, hv₁⟩⟩
    omega
  have hweight_sum : 2 * lambdaDim D * (∑ e : E, (G.edge e).weight) =
      (↑(Fintype.card W * D) : ℝ) + 2 * (D : ℝ) := by
    have h0 := two_mul_lambdaDim_mul_scalingWeight hD2 (onePointGraph G v₀)
    rw [hN, mul_zero, hcardW] at h0
    simp only [onePointGraph_def, Nat.cast_add, Nat.cast_ofNat] at h0
    push_cast; linarith
  have hK_scale : ∀ {ρ : ℝ} (hρ : 0 < ρ) (z₁ z₂ : E_sp) (w : W → E_sp),
      K (ρ • z₁) (ρ • z₂) (ρ • w) =
        ρ ^ (-(↑(Fintype.card W * D) + 2 * (D : ℝ))) * K z₁ z₂ w :=
    fun {ρ} hρ z₁ z₂ w ↦ by
      rw [← hweight_sum]
      dsimp only [K]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hpos_smul : ∀ v : V, posK (ρ • z₁) (ρ • z₂) (ρ • w) v = ρ • posK z₁ z₂ w v :=
        fun v ↦ by dsimp only [posK]; split_ifs <;> simp
      have hedge : ∀ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
            (edgeSpinIndices (onePointGraph G v₀) α γ e)
            (posK (ρ • z₁) (ρ • z₂) (ρ • w) (G.edge e).src)
            (posK (ρ • z₁) (ρ • z₂) (ρ • w) (G.edge e).dst) =
          ρ ^ (-(2 * lambdaDim D * (G.edge e).weight)) * edgePropagator (G.edge e).kind D
            (G.edge e).weight (edgeSpinIndices (onePointGraph G v₀) α γ e)
            (posK z₁ z₂ w (G.edge e).src) (posK z₁ z₂ w (G.edge e).dst) := fun e ↦ by
        rw [hpos_smul, hpos_smul, edgePropagator_smul _ D _ _ hρ]
      simp_rw [hedge, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hρ,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hintK : Integrable (fun q : S × (E_sp × (W → E_sp)) ↦ K (q.1 : E_sp) q.2.1 q.2.2)
      (μS.prod (volume.prod volume)) :=
    (((MeasurePreserving.id μS).prod hmp₁).integrable_comp_of_integrable hint).congr
      (ae_of_all _ fun ⟨u₁, x₂, w⟩ ↦ hK₁ (u₁ : E_sp) (x₂, w))
  obtain ⟨hintK₂, hswap_eq⟩ := swap_polar_lintegral_eq hD1 K hmeasK hK_scale hintK
  have hint₂ : Integrable
      (fun p : S × (W₂ → E_sp) ↦
        feynmanIntegrand D (promoteVertex G v₀ v₂) ![0, (p.1 : E_sp)] α p.2)
      (μS.prod volume) := by
    refine ((((MeasurePreserving.id μS).prod hmp₂.symm).integrable_comp_of_integrable
      hintK₂)).congr (ae_of_all _ fun ⟨u₂, y₂⟩ ↦ ?_)
    have h := hK₂ (u₂ : E_sp) (e₂.symm y₂); rw [e₂.apply_symm_apply] at h; exact h.symm
  refine ⟨hint₂, ?_⟩
  have hcard12 : Fintype.card W₁ = Fintype.card W₂ := by
    have h1 : Fintype.card W₁ = Fintype.card W + 1 := by
      rw [← Fintype.card_congr eqW₁, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have : 0 < Fintype.card W₁ := Fintype.card_pos_iff.mpr ⟨⟨v₂, hv₂, h12.symm⟩⟩; omega
    have h2 : Fintype.card W₂ = Fintype.card W + 1 := by
      rw [← Fintype.card_congr eqW₂, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have : 0 < Fintype.card W₂ := Fintype.card_pos_iff.mpr ⟨⟨v₁, hv₁, h12⟩⟩; omega
    omega
  rw [onePointIntegral_def, onePointIntegral_def, one_pow, one_mul, one_mul]
  simp only [one_smul]
  simp_rw [feynmanIntegral_def, integral_const_mul]
  rw [show Fintype.card {v : V // v ≠ v₀ ∧ v ≠ v₁} =
    Fintype.card {v : V // v ≠ v₀ ∧ v ≠ v₂} from hcard12]
  congr 1
  have hL : (∫ u₁ : S, (∫ y : W₁ → E_sp,
      feynmanIntegrand D (promoteVertex G v₀ v₁) ![0, (u₁ : E_sp)] α y) ∂μS) =
      ∫ u₁ : S, (∫ p : E_sp × (W → E_sp), K (u₁ : E_sp) p.1 p.2) ∂μS := by
    refine integral_congr_ae (ae_of_all _ fun u₁ ↦ ?_)
    dsimp only
    rw [← hmp₁.integral_comp']; exact integral_congr_ae (ae_of_all _ fun p ↦ hK₁ (u₁ : E_sp) p)
  have hR : (∫ u₂ : S, (∫ y : W₂ → E_sp,
      feynmanIntegrand D (promoteVertex G v₀ v₂) ![0, (u₂ : E_sp)] α y) ∂μS) =
      ∫ u₂ : S, (∫ p : E_sp × (W → E_sp), K p.1 (u₂ : E_sp) p.2) ∂μS := by
    refine integral_congr_ae (ae_of_all _ fun u₂ ↦ ?_)
    dsimp only
    rw [← hmp₂.integral_comp']; exact integral_congr_ae (ae_of_all _ fun p ↦ hK₂ (u₂ : E_sp) p)
  rw [hL, hR, hswap_eq]

/-- Lemma 3(c) (`\label{lem:period}`, `\label{PGG'}`, `gft2.tex:444--448, 467--468`): for $D \ge 3$
and $N_G = 0$, changing $v_0 \mapsto v_0'$, $v_1 \mapsto v_1'$, and $r \mapsto r'$ preserves
$N_{G'} = 0$ and leaves `onePointIntegral` unchanged. -/
theorem onePointIntegral_ext_indep {V E I C : Type*} {D : ℕ} (hD : 3 ≤ D)
    [Fintype V] [DecidableEq V] [Fintype E] [Finite I] [Fintype C] [DecidableEq C]
    (G : PeriodSpinGraph V E I C) {v₀ v₁ v₀' v₁' : V} (hv₁ : v₁ ≠ v₀) (hv₁' : v₁' ≠ v₀')
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hN : scalingWeight D (onePointGraph G v₀) = 0) (α : I → Fin D)
    (hint : Integrable
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
          ({v : V // v ≠ v₀ ∧ v ≠ v₁} → EuclideanSpace ℝ (Fin D)) ↦
        feynmanIntegrand D (promoteVertex G v₀ v₁)
          ![0, (p.1 : EuclideanSpace ℝ (Fin D))] α p.2)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod volume)) :
    scalingWeight D (onePointGraph G v₀') = 0 ∧
      onePointIntegral D G v₀ v₁ r α = onePointIntegral D G v₀' v₁' r' α := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hN' : scalingWeight D (onePointGraph G v₀') = 0 := by
    rw [← scalingWeight_onePointGraph_eq D G v₀ v₀', hN]
  refine ⟨hN', ?_⟩
  rcases Nat.even_or_odd (Fintype.card I) with heven | hodd
  · have hD2 : D ≠ 2 := by omega
    rw [onePointIntegral_eq_one hD2 G hv₁ hN hr, onePointIntegral_eq_one hD2 G hv₁' hN' hr']
    rcases eq_or_ne v₀ v₀' with rfl | h00'
    · exact (onePointIntegral_promote_indep hD G hv₁ hv₁' hN α hint).2
    · obtain ⟨hint_00', heq1⟩ := onePointIntegral_promote_indep hD G hv₁ h00'.symm hN α hint
      have hswap := onePointIntegral_swap_vertices D G h00'.symm 1 α
      rw [heven.neg_one_pow, one_mul] at hswap
      have hint_swap : Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ×
            ({v : V // v ≠ v₀' ∧ v ≠ v₀} → EuclideanSpace ℝ (Fin D)) ↦
          feynmanIntegrand D (promoteVertex G v₀' v₀)
            ![0, (p.1 : EuclideanSpace ℝ (Fin D))] α p.2)
          ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).prod volume) := by
        let E_sp := EuclideanSpace ℝ (Fin D); let S := sphere (0 : E_sp) 1
        let W₀ := {v : V // v ≠ v₀ ∧ v ≠ v₀'}
        let W' := {v : V // v ≠ v₀' ∧ v ≠ v₀}
        let eW : W₀ ≃ W' :=
          ⟨fun u ↦ ⟨u.1, u.2.symm⟩, fun u ↦ ⟨u.1, u.2.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hmeas_p : ∀ {u₀ u₁ : V},
            Measurable (fun p : S × ({v : V // v ≠ u₀ ∧ v ≠ u₁} → E_sp) ↦
              feynmanIntegrand D (promoteVertex G u₀ u₁) ![0, (p.1 : E_sp)] α p.2) :=
          fun {u₀ u₁} ↦ (measurable_feynmanIntegrand D (promoteVertex G u₀ u₁) α).comp
            ((Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ by
              fin_cases j <;> [exact measurable_const;
                exact measurable_subtype_coe.comp measurable_fst])
              measurable_snd))
        refine ⟨(@hmeas_p v₀' v₀).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ (@hmeas_p v₀' v₀).eNorm.aemeasurable]
        have hfin0 := hint_00'.hasFiniteIntegral
        rw [hasFiniteIntegral_iff_eNorm,
          lintegral_prod _ (@hmeas_p v₀ v₀').eNorm.aemeasurable] at hfin0
        refine lt_of_eq_of_lt (lintegral_congr fun u ↦ ?_) hfin0
        let eShift : (W₀ → E_sp) → (W' → E_sp) := fun y w ↦ (u : E_sp) - y (eW.symm w)
        have hmp_shift : MeasurePreserving eShift volume volume := by
          have hadd : MeasurePreserving (fun z : W' → E_sp ↦ z + (fun _ ↦ (u : E_sp)))
              volume volume :=
            measurePreserving_add_right volume (fun _ ↦ (u : E_sp))
          have hneg : MeasurePreserving (fun z : W' → E_sp ↦ -z) volume volume :=
            volume_preserving_pi fun _ : W' ↦
              (LinearIsometryEquiv.neg ℝ (E := E_sp)).measurePreserving
          have heq_shift : eShift = (fun z : W' → E_sp ↦ z + (fun _ ↦ (u : E_sp))) ∘
              (fun z : W' → E_sp ↦ -z) ∘
                ⇑(MeasurableEquiv.arrowCongr' eW (MeasurableEquiv.refl E_sp)) := by
            ext y w; simp [eShift, sub_eq_add_neg, add_comm]; rfl
          rw [heq_shift]
          exact hadd.comp (hneg.comp (volume_preserving_arrowCongr' eW
            (MeasurableEquiv.refl E_sp) (MeasurePreserving.id _)))
        have hg : Measurable (fun y' : W' → E_sp ↦
            ‖feynmanIntegrand D (promoteVertex G v₀' v₀) ![0, (u : E_sp)] α y'‖ₑ) :=
          ((@hmeas_p v₀' v₀).comp (measurable_const.prodMk measurable_id)).eNorm
        rw [← hmp_shift.lintegral_comp hg]
        refine lintegral_congr fun y ↦ ?_
        have hfe : feynmanIntegrand D (promoteVertex G v₀' v₀) ![0, (u : E_sp)] α (eShift y) =
            (-1 : ℝ) ^ Fintype.card I *
              feynmanIntegrand D (promoteVertex G v₀ v₀') ![0, (u : E_sp)] α y := by
          rw [feynmanIntegrand_def, feynmanIntegrand_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          have hpos : ∀ v : V,
              Sum.elim (![0, (u : E_sp)] : Fin 2 → _) (eShift y)
                (if h₀ : v = v₀' then Sum.inl 0
                 else if h₁ : v = v₀ then Sum.inl 1 else Sum.inr ⟨v, ⟨h₀, h₁⟩⟩) =
              (u : E_sp) - Sum.elim (![0, (u : E_sp)] : Fin 2 → _) y
                (if h₀ : v = v₀ then Sum.inl 0
                 else if h₁ : v = v₀' then Sum.inl 1 else Sum.inr ⟨v, ⟨h₀, h₁⟩⟩) := fun v ↦ by
            by_cases h₀' : v = v₀'
            · subst h₀'; simp [h00'.symm]
            · by_cases h₀ : v = v₀
              · subst h₀; simp [h00']
              · simp [h₀', h₀, eShift]; rfl
          have hidx : ∀ e : E, edgeSpinIndices (promoteVertex G v₀' v₀) α γ e =
              edgeSpinIndices (promoteVertex G v₀ v₀') α γ e := fun e ↦ by
            funext j
            rw [edgeSpinIndices_def,
              show edgeSpinIndices (promoteVertex G v₀ v₀') α γ e j =
                match (promoteVertex G v₀ v₀').wiring ⟨e, j⟩ with
                | Sum.inl i => α i
                | Sum.inr (c, _) => γ c from edgeSpinIndices_def _ _ _ _ _]
            rfl
          have hedge : ∀ e : E,
              edgePropagator ((promoteVertex G v₀' v₀).edge e).kind D
                ((promoteVertex G v₀' v₀).edge e).weight
                (edgeSpinIndices (promoteVertex G v₀' v₀) α γ e)
                (Sum.elim (![0, (u : E_sp)] : Fin 2 → _) (eShift y)
                  ((promoteVertex G v₀' v₀).edge e).src)
                (Sum.elim (![0, (u : E_sp)] : Fin 2 → _) (eShift y)
                  ((promoteVertex G v₀' v₀).edge e).dst) =
              (-1 : ℝ) ^ (G.edge e).spin *
                edgePropagator ((promoteVertex G v₀ v₀').edge e).kind D
                  ((promoteVertex G v₀ v₀').edge e).weight
                  (edgeSpinIndices (promoteVertex G v₀ v₀') α γ e)
                  (Sum.elim (![0, (u : E_sp)] : Fin 2 → _) y
                    ((promoteVertex G v₀ v₀').edge e).src)
                  (Sum.elim (![0, (u : E_sp)] : Fin 2 → _) y
                    ((promoteVertex G v₀ v₀').edge e).dst) := fun e ↦ by
            change edgePropagator (G.edge e).kind D (G.edge e).weight
                (edgeSpinIndices (promoteVertex G v₀' v₀) α γ e)
                (Sum.elim (![0, (u : E_sp)] : Fin 2 → _) (eShift y)
                  (if h₀ : (G.edge e).src = v₀' then Sum.inl 0
                   else if h₁ : (G.edge e).src = v₀ then Sum.inl 1
                   else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩))
                (Sum.elim (![0, (u : E_sp)] : Fin 2 → _) (eShift y)
                  (if h₀ : (G.edge e).dst = v₀' then Sum.inl 0
                   else if h₁ : (G.edge e).dst = v₀ then Sum.inl 1
                   else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩)) =
              (-1 : ℝ) ^ (G.edge e).spin *
                edgePropagator (G.edge e).kind D (G.edge e).weight
                  (edgeSpinIndices (promoteVertex G v₀ v₀') α γ e)
                  (Sum.elim (![0, (u : E_sp)] : Fin 2 → _) y
                    (if h₀ : (G.edge e).src = v₀ then Sum.inl 0
                     else if h₁ : (G.edge e).src = v₀' then Sum.inl 1
                     else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩))
                  (Sum.elim (![0, (u : E_sp)] : Fin 2 → _) y
                    (if h₀ : (G.edge e).dst = v₀ then Sum.inl 0
                     else if h₁ : (G.edge e).dst = v₀' then Sum.inl 1
                     else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩))
            rw [hpos (G.edge e).src, hpos (G.edge e).dst, edgePropagator_sub_left]
            exact congrArg (fun idx ↦ (-1 : ℝ) ^ (G.edge e).spin *
              edgePropagator (G.edge e).kind D (G.edge e).weight idx _ _) (hidx e)
          simp_rw [hedge, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          have hspin : (∑ e : E, (G.edge e).spin) = Fintype.card I + 2 * Fintype.card C := by
            simpa [promoteVertex_def] using sum_edge_spin_eq_card (promoteVertex G v₀ v₀')
          rw [hspin, pow_add, pow_mul]; norm_num
        dsimp only
        rw [hfe, heven.neg_one_pow, one_mul]
      exact heq1.trans (hswap.trans
        (onePointIntegral_promote_indep hD G h00' hv₁' hN' α hint_swap).2)
  · rw [onePointIntegral_eq_of_odd D G v₀ v₁ r hodd, onePointIntegral_eq_of_odd D G v₀' v₁' r' hodd]

end Papers.arxiv_2504_05850

