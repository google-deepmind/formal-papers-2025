module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.TwoPointFunctions
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Two-Point Sphere Integration, Moments, and Period Coefficients

Section 5 of `arXiv:2504.05850v2` (`gft2.tex:590--613`): closing a two-point graph $G$ by
appending the weight-$\nu_{01}$ edge $01$ to form a scale-invariant period graph $G_0$
(`\label{nu01}`, repaired), uniform sphere $2$- and $4$-moments via `TauCeti.Probability`, and the
relation between one-point and two-point period coefficients (`\label{ex2pt}`, repaired at spin 4).

## Main declarations

* `nu01`, `closeTwoPointGraph`, `scalingWeight_onePointGraph_closeTwoPointGraph`,
  `onePointIntegral_closeTwoPointGraph_eq_integral`.
* `integral_uniformSphereMeasure_mul_two`, `integral_uniformSphereMeasure_mul_four`.
* `onePointIntegral_closeTwoPointGraph_eq_sum_pairTensor1`, `twoPointSpherePeriodCoeff_fin2`.
* `p01_23`, ..., `pSing4`, `sum_pairPartition1_fin4`, `twoPointSpherePeriodCoeff_fin4`,
  `twoPointSpherePeriodCoeff_fin4_of_p23_s01_zero`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 5
(`\label{nu01}`, `\label{ex2pt}`, lines 590--613).

## Formalization notes

* `gft2.tex:592` (`\label{nu01}`): prints $\nu_{01} = -N_G + \lambda/(\lambda+1)$; sharp value
  for $N(G_0) = 0$ is `-N_G + (lambdaDim D + 1) / lambdaDim D`.
* `gft2.tex:600` (`\label{ex2pt}`): omits $g^{\alpha_1,\alpha_2}$ on the sphere $2$-moment RHS;
  sharp formula is `(if α 0 = α 1 then 1 else 0) / D`.
* `gft2.tex:610` (`\label{ex2pt}`): omits $+ P_{G, (\{34\}, 12)} / D$ on the spin-4 sphere period
  coefficient $P_{G_0, \{12,34\}}$; repaired in `twoPointSpherePeriodCoeff_fin4` (with the
  special case `twoPointSpherePeriodCoeff_fin4_of_p23_s01_zero` when that term vanishes).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set ProbabilityTheory
open scoped RealInnerProductSpace Topology Matrix

/-! ### Closing two-point graphs into scale-invariant period graphs (`\label{nu01}`) -/

/-- Repaired closing edge weight $\nu_{01} = -N_G + (\lambda + 1)/\lambda$ so that the closed
one-point graph $G_0 = G \cup 01$ satisfies $N(G_0) = 0$ (`\label{nu01}`, `gft2.tex:592`). -/
def nu01 (D : ℕ) (N_G : ℝ) : ℝ :=
  -N_G + (lambdaDim D + 1) / lambdaDim D

theorem nu01_def (D : ℕ) (N_G : ℝ) :
    nu01 D N_G = -N_G + (lambdaDim D + 1) / lambdaDim D := by
  unfold nu01; rfl

/-- Close a two-point spin Feynman graph `G` into a period spin graph $G_0$ by adding the scalar
edge `01` of weight `nu01 D (scalingWeight D G)` (`gft2.tex:590--594`). -/
def closeTwoPointGraph {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) :
    PeriodSpinGraph (Fin 2 ⊕ Vint) (Option E) I C where
  edge := Option.elim'
    ⟨Sum.inl 0, Sum.inl 1, nu01 D (scalingWeight D G), .numerator, 0⟩ G.edge
  wiring :=
    { toFun := fun ⟨e, j⟩ ↦ match e with
        | none => Fin.elim0 j
        | some e' => G.wiring ⟨e', j⟩
      invFun := fun s ↦ ⟨some (G.wiring.symm s).1, (G.wiring.symm s).2⟩
      left_inv := fun ⟨e, j⟩ ↦ match e with
        | none => Fin.elim0 j
        | some e' =>
          congrArg (fun p : Σ e : E, Fin (G.edge e).spin ↦
            (⟨some p.1, p.2⟩ : Σ e : Option E, Fin ((Option.elim'
              ⟨Sum.inl 0, Sum.inl 1, nu01 D (scalingWeight D G), .numerator, 0⟩
              G.edge) e).spin))
            (G.wiring.symm_apply_apply ⟨e', j⟩)
      right_inv := fun s ↦ by simp }

theorem closeTwoPointGraph_edge_none {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) :
    (closeTwoPointGraph D G).edge none =
      ⟨Sum.inl 0, Sum.inl 1, nu01 D (scalingWeight D G), .numerator, 0⟩ := by
  unfold closeTwoPointGraph; rfl

theorem closeTwoPointGraph_edge_some {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (e : E) :
    (closeTwoPointGraph D G).edge (some e) = G.edge e := by
  unfold closeTwoPointGraph; rfl

/-- Repaired scaling weight identity (`\label{nu01}`, `gft2.tex:594`):
closing $G$ with weight `nu01 D (scalingWeight D G)` gives $N(G_0) = 0$. -/
theorem scalingWeight_onePointGraph_closeTwoPointGraph {Vint E I C : Type*} (D : ℕ)
    [Fintype Vint] [DecidableEq Vint] [Fintype E]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) :
    scalingWeight D (onePointGraph (closeTwoPointGraph D G) (Sum.inl 0)) = 0 := by
  have hcard : Fintype.card {v : Fin 2 ⊕ Vint // v ≠ Sum.inl 0} = Fintype.card Vint + 1 := by
    let e : {v : Fin 2 ⊕ Vint // v ≠ Sum.inl 0} ≃ Option Vint :=
      { toFun := fun ⟨v, hv⟩ ↦ match v with
          | Sum.inl 0 => False.elim (hv rfl)
          | Sum.inl 1 => none
          | Sum.inr w => some w
        invFun := fun o ↦ match o with
          | none => ⟨Sum.inl 1, by simp⟩
          | some w => ⟨Sum.inr w, by simp⟩
        left_inv := by
          rintro ⟨v, hv⟩
          match v with
          | Sum.inl 0 => exact False.elim (hv rfl)
          | Sum.inl 1 => rfl
          | Sum.inr w => rfl
        right_inv := by
          rintro (_ | w) <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_option]
  have hesum :
      (∑ e : Option E, ((onePointGraph (closeTwoPointGraph D G) (Sum.inl 0)).edge e).weight) =
      nu01 D (scalingWeight D G) + ∑ e : E, (G.edge e).weight := by
    rw [Fintype.sum_option, onePointGraph_def]
    simp only [closeTwoPointGraph_edge_none, closeTwoPointGraph_edge_some]
  rw [scalingWeight_def, hesum, hcard, scalingWeight_def, nu01_def]
  push_cast
  ring

private lemma feynmanIntegral_promoteVertex_closeTwoPointGraph {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [DecidableEq Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 2) Vint E I C)
    (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (α : I → Fin D) :
    feynmanIntegral D (promoteVertex (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1))
        ![0, (u : EuclideanSpace ℝ (Fin D))] α =
      twoPointIntegral D G 0 (u : EuclideanSpace ℝ (Fin D)) α := by
  let V' := {v : Fin 2 ⊕ Vint // v ≠ Sum.inl 0 ∧ v ≠ Sum.inl 1}
  let eV : Vint ≃ V' :=
    { toFun := fun v ↦ ⟨Sum.inr v, by simp, by simp⟩
      invFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl 0 => False.elim (hv.1 rfl)
        | Sum.inl 1 => False.elim (hv.2 rfl)
        | Sum.inr w => w
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨v, hv⟩
        match v with
        | Sum.inl 0 => exact False.elim (hv.1 rfl)
        | Sum.inl 1 => exact False.elim (hv.2 rfl)
        | Sum.inr w => rfl }
  let ePi := MeasurableEquiv.arrowCongr' eV (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin D)))
  have hp_pres : MeasurePreserving ePi.symm volume volume :=
    volume_preserving_arrowCongr' eV.symm (MeasurableEquiv.refl _) (MeasurePreserving.id _)
  rw [twoPointIntegral_def, feynmanIntegral_def, feynmanIntegral_def, Fintype.card_congr eV.symm]
  congr 1
  have hint_eq : ∀ x : V' → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand D (promoteVertex (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1))
        ![0, (u : EuclideanSpace ℝ (Fin D))] α x =
      feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α (ePi.symm x) := fun x ↦ by
    simp only [feynmanIntegrand_def]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Fintype.prod_option]
    simp_rw [edgePropagator_promoteVertex]
    rw [show (∏ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
          (edgeSpinIndices G α γ e)
          (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).src)
          (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).dst)) =
        1 * ∏ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
          (edgeSpinIndices G α γ e)
          (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).src)
          (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).dst) from
      (one_mul _).symm]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun e _ ↦ ?_)
    · have hsrc : Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
          (if h₀ : ((closeTwoPointGraph D G).edge none).src = Sum.inl 0 then Sum.inl 0
           else if h₁ : ((closeTwoPointGraph D G).edge none).src = Sum.inl 1 then Sum.inl 1
           else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩) = 0 := by
        rw [closeTwoPointGraph_edge_none]; simp
      have hdst : Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
          (if h₀ : ((closeTwoPointGraph D G).edge none).dst = Sum.inl 0 then Sum.inl 0
           else if h₁ : ((closeTwoPointGraph D G).edge none).dst = Sum.inl 1 then Sum.inl 1
           else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩) = (u : EuclideanSpace ℝ (Fin D)) := by
        rw [closeTwoPointGraph_edge_none]; simp
      rw [hsrc, hdst]
      have hu1 : ‖(u : EuclideanSpace ℝ (Fin D))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hne : (0 : EuclideanSpace ℝ (Fin D)) ≠ (u : EuclideanSpace ℝ (Fin D)) := by
        intro h; rw [← h, norm_zero] at hu1; exact zero_ne_one hu1
      change edgePropagator (.numerator) D (nu01 D (scalingWeight D G)) _
        0 (u : EuclideanSpace ℝ (Fin D)) = 1
      rw [edgePropagator_numerator, numPropagator_of_ne _ _ _ hne,
        sub_zero, hu1, Real.one_rpow, mul_one]
      exact Finset.prod_eq_one fun j _ ↦ Fin.elim0 j
    · have he_src : Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
          (if h₀ : ((closeTwoPointGraph D G).edge (some e)).src = Sum.inl 0 then Sum.inl 0
           else if h₁ : ((closeTwoPointGraph D G).edge (some e)).src = Sum.inl 1 then Sum.inl 1
           else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩) =
          Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).src := by
        rw [closeTwoPointGraph_edge_some]
        cases h : (G.edge e).src with
        | inl i => fin_cases i <;> simp
        | inr w => simp only [Sum.elim_inr]; rfl
      have he_dst : Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
          (if h₀ : ((closeTwoPointGraph D G).edge (some e)).dst = Sum.inl 0 then Sum.inl 0
           else if h₁ : ((closeTwoPointGraph D G).edge (some e)).dst = Sum.inl 1 then Sum.inl 1
           else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩) =
          Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).dst := by
        rw [closeTwoPointGraph_edge_some]
        cases h : (G.edge e).dst with
        | inl i => fin_cases i <;> simp
        | inr w => simp only [Sum.elim_inr]; rfl
      rw [he_src, he_dst]
      have hidx : (fun j : Fin (G.edge e).spin ↦
          match (closeTwoPointGraph D G).wiring ⟨some e, j⟩ with
          | Sum.inl i => α i
          | Sum.inr (c, _) => γ c) = edgeSpinIndices G α γ e := by
        funext j; rw [edgeSpinIndices_def]; rfl
      exact congrArg (fun idx ↦ edgePropagator (G.edge e).kind D (G.edge e).weight idx _ _)
        hidx
  simp_rw [hint_eq]
  exact hp_pres.integral_comp' (fun y : Vint → EuclideanSpace ℝ (Fin D) ↦
    feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α y)

/-- For $N(G_0) = 0$ (`\label{nu01}`), `onePointIntegral` of `closeTwoPointGraph D G` equals
the unit-sphere average of `twoPointIntegral D G 0 u α` for every radius $r > 0$. -/
theorem onePointIntegral_closeTwoPointGraph_eq_integral {Vint E I C : Type*} {D : ℕ}
    (hD : D ≠ 2) [Fintype Vint] [DecidableEq Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 2) Vint E I C)
    {r : ℝ} (hr : 0 < r) (α : I → Fin D) :
    onePointIntegral D (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1) r α =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        twoPointIntegral D G 0 (u : EuclideanSpace ℝ (Fin D)) α
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  have hv : (Sum.inl 1 : Fin 2 ⊕ Vint) ≠ Sum.inl 0 := by simp
  rw [onePointIntegral_eq_one hD _ hv (scalingWeight_onePointGraph_closeTwoPointGraph D G) hr,
    onePointIntegral_def, one_pow, one_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have h1u : (![0, (1 : ℝ) • (u : EuclideanSpace ℝ (Fin D))] : Fin 2 → _) =
      ![0, (u : EuclideanSpace ℝ (Fin D))] := by simp
  rw [h1u, feynmanIntegral_promoteVertex_closeTwoPointGraph]

/-! ### Uniform sphere $2$- and $4$-moments (`\label{ex2pt}`) -/

private lemma integrable_uniformSphere_fn {D : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : ∀ u, ‖f u‖ ≤ C) :
    Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- Sphere $2$-moment (`\label{ex2pt}`, `gft2.tex:600` repaired):
$\int_{S^{D-1}} \hat z_1^{\alpha_1} \hat z_1^{\alpha_2} \, \mathrm{d}^{D-1}\hat z_1 =
\frac{g^{\alpha_1,\alpha_2}}{D}$ for $1 \le D$. -/
theorem integral_uniformSphereMeasure_mul_two {D : ℕ} (_hD : 1 ≤ D) (μ ν : Fin D) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (u : EuclideanSpace ℝ (Fin D)) μ * (u : EuclideanSpace ℝ (Fin D)) ν
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) =
      (if μ = ν then (1 : ℝ) else 0) / (D : ℝ) := by
  have h1 : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      (u : EuclideanSpace ℝ (Fin D)) μ * (u : EuclideanSpace ℝ (Fin D)) ν =
        ⟪EuclideanSpace.single μ (1 : ℝ), (u : EuclideanSpace ℝ (Fin D))⟫ *
        ⟪EuclideanSpace.single ν (1 : ℝ), (u : EuclideanSpace ℝ (Fin D))⟫ := fun u ↦ by
    simp [EuclideanSpace.inner_single_left]
  simp_rw [h1, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    finrank_euclideanSpace_fin, EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

private lemma integral_inner_pow_four_uniformSphereMeasure {D : ℕ} (hD : 2 ≤ D)
    (v : EuclideanSpace ℝ (Fin D)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        ⟪v, (u : EuclideanSpace ℝ (Fin D))⟫ ^ 4
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) =
      3 * ‖v‖ ^ 4 / ((D : ℝ) * ((D : ℝ) + 2)) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) := by
    simpa [finrank_euclideanSpace_fin] using hD
  have hmap := TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd v
  have hpow4 : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      ⟪v, (u : EuclideanSpace ℝ (Fin D))⟫ ^ 4 =
        (⟪v, (u : EuclideanSpace ℝ (Fin D))⟫ ^ 2) ^ 2 := fun u ↦ by ring
  simp_rw [hpow4]
  have hf_meas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      ⟪v, (u : EuclideanSpace ℝ (Fin D))⟫ ^ 2) :=
    ((continuous_const.inner continuous_subtype_val).pow 2).measurable
  have hg_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
      (μ.map (fun u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
        ⟪v, (u : EuclideanSpace ℝ (Fin D))⟫ ^ 2)) :=
    (continuous_pow 2).aestronglyMeasurable
  rw [← integral_map hf_meas.aemeasurable hg_meas, hmap]
  have hmul_meas : Measurable (fun x : ℝ ↦ ‖v‖ ^ 2 * x) :=
    (continuous_const.mul continuous_id).measurable
  have hsq_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
      ((betaMeasure (1 / 2) (((D : ℝ) - 1) / 2)).map
        (fun x : ℝ ↦ ‖v‖ ^ 2 * x)) :=
    (continuous_pow 2).aestronglyMeasurable
  simp only [finrank_euclideanSpace_fin]
  rw [integral_map hmul_meas.aemeasurable hsq_meas]
  have hsq : ∀ x : ℝ, (‖v‖ ^ 2 * x) ^ 2 = ‖v‖ ^ 4 * x ^ 2 := fun x ↦ by ring
  simp_rw [hsq, integral_const_mul]
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((D : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ 2]
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDp2 : (D : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hD0, hDp2]
  ring

private lemma four_bool_prod_sum (f : Bool × Bool × Bool × Bool → ℝ) :
    (∑ b : Bool × Bool × Bool × Bool, f b) =
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool, f (b₁, b₂, b₃, b₄) := by
  simp only [Fintype.sum_prod_type]

private lemma real_four_polar_id (a₀ a₁ a₂ a₃ : ℝ) :
    (∑ b : Bool × Bool × Bool × Bool,
      ((if b.1 then (1 : ℝ) else -1) * (if b.2.1 then 1 else -1) *
        (if b.2.2.1 then 1 else -1) * (if b.2.2.2 then 1 else -1)) *
      ((if b.1 then (1 : ℝ) else -1) * a₀ + (if b.2.1 then 1 else -1) * a₁ +
        (if b.2.2.1 then 1 else -1) * a₂ + (if b.2.2.2 then 1 else -1) * a₃) ^ 4) =
      384 * (a₀ * a₁ * a₂ * a₃) := by
  rw [four_bool_prod_sum]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
  ring

private lemma real_four_polar_gram (g00 g01 g02 g03 g11 g12 g13 g22 g23 g33 : ℝ) :
    (∑ b : Bool × Bool × Bool × Bool,
      ((if b.1 then (1 : ℝ) else -1) * (if b.2.1 then 1 else -1) *
        (if b.2.2.1 then 1 else -1) * (if b.2.2.2 then 1 else -1)) *
      (g00 + g11 + g22 + g33 +
        2 * (if b.1 then (1 : ℝ) else -1) * (if b.2.1 then 1 else -1) * g01 +
        2 * (if b.1 then (1 : ℝ) else -1) * (if b.2.2.1 then 1 else -1) * g02 +
        2 * (if b.1 then (1 : ℝ) else -1) * (if b.2.2.2 then 1 else -1) * g03 +
        2 * (if b.2.1 then (1 : ℝ) else -1) * (if b.2.2.1 then 1 else -1) * g12 +
        2 * (if b.2.1 then (1 : ℝ) else -1) * (if b.2.2.2 then 1 else -1) * g13 +
        2 * (if b.2.2.1 then (1 : ℝ) else -1) * (if b.2.2.2 then 1 else -1) * g23) ^ 2) =
      128 * (g01 * g23 + g02 * g13 + g03 * g12) := by
  rw [four_bool_prod_sum]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
  ring

private lemma integral_fintype_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    [Fintype ι] (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, ∑ i : ι, f i x ∂μ = ∑ i : ι, ∫ x, f i x ∂μ :=
  MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hf i

/-- Sphere $4$-moment (`\label{ex2pt}`, `gft2.tex:601--602`): for $1 \le D$,
$\int_{S^{D-1}} \hat z_1^{\alpha_1}\hat z_1^{\alpha_2}\hat z_1^{\alpha_3}\hat z_1^{\alpha_4}
\, \mathrm{d}^{D-1}\hat z_1 =
\frac{g^{\alpha_1,\alpha_2}g^{\alpha_3,\alpha_4} + g^{\alpha_1,\alpha_3}g^{\alpha_2,\alpha_4}
+ g^{\alpha_1,\alpha_4}g^{\alpha_2,\alpha_3}}{D(D+2)}$. -/
theorem integral_uniformSphereMeasure_mul_four {D : ℕ} (hD : 1 ≤ D) (α : Fin 4 → Fin D) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        (u : EuclideanSpace ℝ (Fin D)) (α 0) * (u : EuclideanSpace ℝ (Fin D)) (α 1) *
          (u : EuclideanSpace ℝ (Fin D)) (α 2) * (u : EuclideanSpace ℝ (Fin D)) (α 3)
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) =
      ((if α 0 = α 1 then (1 : ℝ) else 0) * (if α 2 = α 3 then 1 else 0) +
       (if α 0 = α 2 then 1 else 0) * (if α 1 = α 3 then 1 else 0) +
       (if α 0 = α 3 then 1 else 0) * (if α 1 = α 2 then 1 else 0)) /
        ((D : ℝ) * ((D : ℝ) + 2)) := by
  by_cases hD1 : D = 1
  · subst hD1
    have ha : ∀ i : Fin 4, α i = 0 := fun i ↦ Fin.eq_zero (α i)
    simp only [ha]
    have h4 : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (u : EuclideanSpace ℝ (Fin 1)) 0 * (u : EuclideanSpace ℝ (Fin 1)) 0 *
          (u : EuclideanSpace ℝ (Fin 1)) 0 * (u : EuclideanSpace ℝ (Fin 1)) 0 = 1 := fun u ↦ by
      have hu : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hsq : ((u : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1 := by
        have hin : ⟪(u : EuclideanSpace ℝ (Fin 1)), (u : EuclideanSpace ℝ (Fin 1))⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hu, one_pow]
        rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at hin
        linarith [sq ((u : EuclideanSpace ℝ (Fin 1)) 0)]
      nlinarith [sq ((u : EuclideanSpace ℝ (Fin 1)) 0)]
    simp_rw [h4, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    norm_num
  · have hD2 : 2 ≤ D := by omega
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))
    let v : Fin 4 → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
    let sg : Bool → ℝ := fun b ↦ if b then 1 else -1
    let w : Bool × Bool × Bool × Bool → EuclideanSpace ℝ (Fin D) := fun b ↦
      sg b.1 • v 0 + sg b.2.1 • v 1 + sg b.2.2.1 • v 2 + sg b.2.2.2 • v 3
    let c : Bool × Bool × Bool × Bool → ℝ := fun b ↦
      sg b.1 * sg b.2.1 * sg b.2.2.1 * sg b.2.2.2
    have hpolar_u : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        384 * ((u : EuclideanSpace ℝ (Fin D)) (α 0) * (u : EuclideanSpace ℝ (Fin D)) (α 1) *
          (u : EuclideanSpace ℝ (Fin D)) (α 2) * (u : EuclideanSpace ℝ (Fin D)) (α 3)) =
        ∑ b : Bool × Bool × Bool × Bool, c b * ⟪w b, (u : EuclideanSpace ℝ (Fin D))⟫ ^ 4 := by
      intro u
      have hin : ∀ i : Fin 4, ⟪v i, (u : EuclideanSpace ℝ (Fin D))⟫ =
          (u : EuclideanSpace ℝ (Fin D)) (α i) := fun i ↦ by
        simp [v, EuclideanSpace.inner_single_left]
      have hwb : ∀ b, ⟪w b, (u : EuclideanSpace ℝ (Fin D))⟫ =
          sg b.1 * (u : EuclideanSpace ℝ (Fin D)) (α 0) +
          sg b.2.1 * (u : EuclideanSpace ℝ (Fin D)) (α 1) +
          sg b.2.2.1 * (u : EuclideanSpace ℝ (Fin D)) (α 2) +
          sg b.2.2.2 * (u : EuclideanSpace ℝ (Fin D)) (α 3) := fun b ↦ by
        simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        simp_rw [hin]
      simp_rw [hwb]
      exact (real_four_polar_id _ _ _ _).symm
    have hint_b : ∀ b : Bool × Bool × Bool × Bool,
        Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
          c b * ⟪w b, (u : EuclideanSpace ℝ (Fin D))⟫ ^ 4) μ := fun b ↦ by
      refine integrable_uniformSphere_fn _
        (continuous_const.mul ((continuous_const.inner continuous_subtype_val).pow 4))
        (C := |c b| * ‖w b‖ ^ 4) fun u ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hu : ‖(u : EuclideanSpace ℝ (Fin D))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hle : |⟪w b, (u : EuclideanSpace ℝ (Fin D))⟫| ≤ ‖w b‖ := by
        rw [← Real.norm_eq_abs]
        exact (norm_inner_le_norm (w b) (u : EuclideanSpace ℝ (Fin D))).trans (by rw [hu, mul_one])
      exact pow_le_pow_left₀ (abs_nonneg _) hle 4
    have hnorm4 : ∀ b : Bool × Bool × Bool × Bool,
        ‖w b‖ ^ 4 =
          (⟪v 0, v 0⟫ + ⟪v 1, v 1⟫ + ⟪v 2, v 2⟫ + ⟪v 3, v 3⟫ +
            2 * sg b.1 * sg b.2.1 * ⟪v 0, v 1⟫ +
            2 * sg b.1 * sg b.2.2.1 * ⟪v 0, v 2⟫ +
            2 * sg b.1 * sg b.2.2.2 * ⟪v 0, v 3⟫ +
            2 * sg b.2.1 * sg b.2.2.1 * ⟪v 1, v 2⟫ +
            2 * sg b.2.1 * sg b.2.2.2 * ⟪v 1, v 3⟫ +
            2 * sg b.2.2.1 * sg b.2.2.2 * ⟪v 2, v 3⟫) ^ 2 := fun b ↦ by
      have hsq : ‖w b‖ ^ 2 = ⟪w b, w b⟫ := (real_inner_self_eq_norm_sq (w b)).symm
      rw [show ‖w b‖ ^ 4 = (‖w b‖ ^ 2) ^ 2 by ring, hsq]
      congr 1
      have hsg : ∀ x : Bool, sg x ^ 2 = 1 := fun x ↦ by cases x <;> norm_num [sg]
      have hsym : ∀ i j : Fin 4, ⟪v i, v j⟫ = ⟪v j, v i⟫ := fun i j ↦ real_inner_comm _ _
      simp only [w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      rw [hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
      have hmul : ∀ x : Bool, sg x * (sg x * ⟪v 0, v 0⟫) = sg x ^ 2 * ⟪v 0, v 0⟫ := by
        intro x; ring
      have hmul1 : ∀ x : Bool, sg x * (sg x * ⟪v 1, v 1⟫) = sg x ^ 2 * ⟪v 1, v 1⟫ := by
        intro x; ring
      have hmul2 : ∀ x : Bool, sg x * (sg x * ⟪v 2, v 2⟫) = sg x ^ 2 * ⟪v 2, v 2⟫ := by
        intro x; ring
      have hmul3 : ∀ x : Bool, sg x * (sg x * ⟪v 3, v 3⟫) = sg x ^ 2 * ⟪v 3, v 3⟫ := by
        intro x; ring
      have ha : sg b.1 * sg b.1 = 1 := by simpa [sq] using hsg b.1
      have hb : sg b.2.1 * sg b.2.1 = 1 := by simpa [sq] using hsg b.2.1
      have hc : sg b.2.2.1 * sg b.2.2.1 = 1 := by simpa [sq] using hsg b.2.2.1
      have hd : sg b.2.2.2 * sg b.2.2.2 = 1 := by simpa [sq] using hsg b.2.2.2
      calc
        _ = sg b.1 * (sg b.1 * ⟪v 0, v 0⟫) + sg b.2.1 * (sg b.2.1 * ⟪v 1, v 1⟫) +
              sg b.2.2.1 * (sg b.2.2.1 * ⟪v 2, v 2⟫) + sg b.2.2.2 * (sg b.2.2.2 * ⟪v 3, v 3⟫) +
              2 * sg b.1 * sg b.2.1 * ⟪v 0, v 1⟫ + 2 * sg b.1 * sg b.2.2.1 * ⟪v 0, v 2⟫ +
              2 * sg b.1 * sg b.2.2.2 * ⟪v 0, v 3⟫ + 2 * sg b.2.1 * sg b.2.2.1 * ⟪v 1, v 2⟫ +
              2 * sg b.2.1 * sg b.2.2.2 * ⟪v 1, v 3⟫ +
              2 * sg b.2.2.1 * sg b.2.2.2 * ⟪v 2, v 3⟫ := by ring
        _ = _ := by
          rw [hmul, hmul1, hmul2, hmul3, hsg b.1, hsg b.2.1, hsg b.2.2.1, hsg b.2.2.2]
          ring
    have hpol := real_four_polar_gram ⟪v 0, v 0⟫ ⟪v 0, v 1⟫ ⟪v 0, v 2⟫ ⟪v 0, v 3⟫
      ⟪v 1, v 1⟫ ⟪v 1, v 2⟫ ⟪v 1, v 3⟫ ⟪v 2, v 2⟫ ⟪v 2, v 3⟫ ⟪v 3, v 3⟫
    have hv_in : ∀ i j : Fin 4, ⟪v i, v j⟫ = if α i = α j then (1 : ℝ) else 0 := fun i j ↦ by
      simp [v, EuclideanSpace.inner_single_left, PiLp.single_apply]
    have hsum_gram :
        (∑ b : Bool × Bool × Bool × Bool, c b * ‖w b‖ ^ 4) =
          128 * (⟪v 0, v 1⟫ * ⟪v 2, v 3⟫ + ⟪v 0, v 2⟫ * ⟪v 1, v 3⟫ +
            ⟪v 0, v 3⟫ * ⟪v 1, v 2⟫) := by
      simp_rw [hnorm4]
      simpa [c, sg, mul_assoc] using hpol
    have hsum3 : (∑ b : Bool × Bool × Bool × Bool, c b * (3 * ‖w b‖ ^ 4)) =
        3 * ∑ b : Bool × Bool × Bool × Bool, c b * ‖w b‖ ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    have h4w : ∀ b : Bool × Bool × Bool × Bool,
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
          ⟪w b, (u : EuclideanSpace ℝ (Fin D))⟫ ^ 4 ∂μ =
        3 * ‖w b‖ ^ 4 / ((D : ℝ) * ((D : ℝ) + 2)) :=
      fun b ↦ integral_inner_pow_four_uniformSphereMeasure hD2 (w b)
    have h384 :
        384 * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
            (u : EuclideanSpace ℝ (Fin D)) (α 0) * (u : EuclideanSpace ℝ (Fin D)) (α 1) *
              (u : EuclideanSpace ℝ (Fin D)) (α 2) * (u : EuclideanSpace ℝ (Fin D)) (α 3) ∂μ =
          384 * ((⟪v 0, v 1⟫ * ⟪v 2, v 3⟫ + ⟪v 0, v 2⟫ * ⟪v 1, v 3⟫ +
            ⟪v 0, v 3⟫ * ⟪v 1, v 2⟫) / ((D : ℝ) * ((D : ℝ) + 2))) := by
      calc 384 * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
              (u : EuclideanSpace ℝ (Fin D)) (α 0) * (u : EuclideanSpace ℝ (Fin D)) (α 1) *
                (u : EuclideanSpace ℝ (Fin D)) (α 2) * (u : EuclideanSpace ℝ (Fin D)) (α 3) ∂μ
          = (∑ b : Bool × Bool × Bool × Bool, c b * (3 * ‖w b‖ ^ 4)) /
              ((D : ℝ) * ((D : ℝ) + 2)) := by
            rw [← integral_const_mul]
            simp_rw [hpolar_u]
            rw [integral_fintype_sum μ _ hint_b]
            simp_rw [integral_const_mul, h4w, ← mul_div_assoc, ← Finset.sum_div]
        _ = (3 * ∑ b : Bool × Bool × Bool × Bool, c b * ‖w b‖ ^ 4) /
              ((D : ℝ) * ((D : ℝ) + 2)) := by rw [hsum3]
        _ = 384 * ((⟪v 0, v 1⟫ * ⟪v 2, v 3⟫ + ⟪v 0, v 2⟫ * ⟪v 1, v 3⟫ +
              ⟪v 0, v 3⟫ * ⟪v 1, v 2⟫) / ((D : ℝ) * ((D : ℝ) + 2))) := by
            rw [hsum_gram]; ring
    rw [hv_in 0 1, hv_in 2 3, hv_in 0 2, hv_in 1 3, hv_in 0 3, hv_in 1 2] at h384
    linarith

/-! ### Relating `onePointCoeff` of $G_0$ to `twoPointCoeff` of $G$ (`\label{ex2pt}`) -/

private lemma integrable_pairTensor1_uniformSphere {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℕ} (π : PairPartition1 I) (α : I → Fin D) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) π α)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  have hprod_cont : ∀ s : Finset I,
      Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
        ∏ i ∈ s, (u : EuclideanSpace ℝ (Fin D)) (α i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((EuclideanSpace.proj (α a)).continuous.comp continuous_subtype_val).mul ih
  have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) π α) := by
    simp only [pairTensor1_def]
    exact continuous_const.mul (hprod_cont _)
  refine integrable_uniformSphere_fn _ hcont (C := 1) fun u ↦ ?_
  rw [pairTensor1_def, Real.norm_eq_abs, abs_mul]
  have hpt : |pairTensor ℝ π.pair π.involutive D α| ≤ 1 := by
    rw [pairTensor_eq_ite]; split_ifs <;> norm_num
  have hu : ‖(u : EuclideanSpace ℝ (Fin D))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hprod : |∏ i ∈ Finset.univ.filter (fun x : I ↦ π.pair x = x),
      (u : EuclideanSpace ℝ (Fin D)) (α i)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    exact (PiLp.norm_apply_le _ _).trans hu.le
  nlinarith [abs_nonneg (pairTensor ℝ π.pair π.involutive D α)]

/-- Sphere decomposition of `onePointIntegral` of `closeTwoPointGraph D G` into `twoPointCoeff`
multiplied by sphere averages of `pairTensor1` (`gft2.tex:590--612`). -/
theorem onePointIntegral_closeTwoPointGraph_eq_sum_pairTensor1 {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]
    (hD : 2 + Fintype.card I / 2 ≤ D) (hD2 : D ≠ 2)
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : ‖u₀‖ = 1)
    (hint : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      ∀ β : I → Fin D, Integrable (feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] β))
    {r : ℝ} (hr : 0 < r) (α : I → Fin D) :
    onePointIntegral D (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1) r α =
      ∑ π : PairPartition1 I, twoPointCoeff D G u₀ π *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
          pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) π α
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))
  have h01 : onePointIntegral D (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1) r α =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        twoPointIntegral D G 0 (u : EuclideanSpace ℝ (Fin D)) α ∂μ :=
    onePointIntegral_closeTwoPointGraph_eq_integral hD2 G hr α
  have hpt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      twoPointIntegral D G 0 (u : EuclideanSpace ℝ (Fin D)) α =
        ∑ π : PairPartition1 I, twoPointCoeff D G u₀ π *
          pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) π α := fun u ↦ by
    have hu : ‖(u : EuclideanSpace ℝ (Fin D))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hnz : (u : EuclideanSpace ℝ (Fin D)) ≠ 0 := by
      intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
    have h1 : ‖(u : EuclideanSpace ℝ (Fin D))‖⁻¹ • (u : EuclideanSpace ℝ (Fin D)) =
        (u : EuclideanSpace ℝ (Fin D)) := by simp [hu]
    have h1' : (1 : ℝ)⁻¹ • (u : EuclideanSpace ℝ (Fin D)) = (u : EuclideanSpace ℝ (Fin D)) := by
      simp
    have hint_u : ∀ β : I → Fin D, Integrable (feynmanIntegrand D G
        ![0, ‖(u : EuclideanSpace ℝ (Fin D))‖⁻¹ • (u : EuclideanSpace ℝ (Fin D))] β) := by
      simpa [h1] using hint u
    rw [twoPointIntegral_eq_sum_pairTensor1 hD hD2 G hnz hint_u α, hu, Real.one_rpow, one_mul, h1']
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [twoPointCoeff_eq_of_sphere G hu hu₀ (hint u) π]
  rw [h01]
  simp_rw [hpt]
  rw [integral_fintype_sum μ _ (fun π ↦
    (integrable_pairTensor1_uniformSphere π α).const_mul (twoPointCoeff D G u₀ π))]
  refine Finset.sum_congr rfl fun π _ ↦ integral_const_mul _ _

/-- Example 8 (`\label{ex2pt}`, `gft2.tex:606`): for spin $|\alpha| = 2$ ($I = \mathrm{Fin}\, 2$),
$P_{G_0, \{12\}} = P_{G, (\{12\}, \emptyset)} + P_{G, (\emptyset, 12)} / D$. -/
theorem twoPointSpherePeriodCoeff_fin2 {Vint E C : Type*} {D : ℕ} (hD : 3 ≤ D)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E (Fin 2) C) {u₀ : EuclideanSpace ℝ (Fin D)}
    (hu₀ : ‖u₀‖ = 1)
    (hint : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ∀ β : Fin 2 → Fin D,
      Integrable (feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] β))
    {r : ℝ} (hr : 0 < r) :
    onePointCoeff D (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1) r pairPartition0Fin2 =
      twoPointCoeff D G u₀ pPair + twoPointCoeff D G u₀ pSing / (D : ℝ) := by
  have hD' : 2 + Fintype.card (Fin 2) / 2 ≤ D := by simp; omega
  have hD2 : D ≠ 2 := by omega
  have h1D : 1 ≤ D := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
    ⟨⟨0, u₀, fun h ↦ by rw [← h, norm_zero] at hu₀; exact zero_ne_one hu₀⟩⟩
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))
  have hint_pair : ∀ α : Fin 2 → Fin D,
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) pPair α ∂μ) =
        pairTensor0 ℝ pairPartition0Fin2 D α := fun α ↦ by
    have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) pPair α =
          pairTensor0 ℝ pairPartition0Fin2 D α := fun u ↦ by
      rw [pairTensor1_def, pairTensor_eq_ite, pairTensor0_def, pairTensor_eq_ite]
      have hfix : Finset.univ.filter (fun x : Fin 2 ↦ pPair.pair x = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x _; simp only [pPair_def]; fin_cases x <;> decide
      have hcond : (∀ x : Fin 2, α (pPair.pair x) = α x) ↔
          ∀ x : Fin 2, α (pairPartition0Fin2.toPerfectMatching.val x) = α x := by
        rw [Fin.forall_fin_two, Fin.forall_fin_two]
        simp [pPair_def, pairPartition0Fin2_def, TauCeti.PerfectMatching.val_mk]
      simp [hfix, hcond]
    simp_rw [hconst]
    dsimp only [μ]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hint_sing : ∀ α : Fin 2 → Fin D,
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) pSing α ∂μ) =
        pairTensor0 ℝ pairPartition0Fin2 D α / (D : ℝ) := fun α ↦ by
    have hfun : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) pSing α =
          (u : EuclideanSpace ℝ (Fin D)) (α 0) * (u : EuclideanSpace ℝ (Fin D)) (α 1) :=
      fun u ↦ by
        rw [pairTensor1_def, pairTensor_eq_ite]
        have hall : ∀ x : Fin 2, α (pSing.pair x) = α x := fun x ↦ by simp [pSing_def]
        have hfix : Finset.univ.filter (fun x : Fin 2 ↦ pSing.pair x = x) = Finset.univ := by
          ext x; simp [pSing_def]
        rw [ite_eq_left hall, one_mul, hfix, Fin.prod_univ_two]
    simp_rw [hfun]
    dsimp only [μ]
    rw [integral_uniformSphereMeasure_mul_two h1D]
    congr 1
    have hpair2 : (∀ x : Fin 2, α (pairPartition0Fin2.toPerfectMatching.val x) = α x) ↔
        α 0 = α 1 := by
      have v0 : pairPartition0Fin2.toPerfectMatching.val 0 = 1 := by
        simp only [pairPartition0Fin2_def, TauCeti.PerfectMatching.val_mk]; decide
      have v1 : pairPartition0Fin2.toPerfectMatching.val 1 = 0 := by
        simp only [pairPartition0Fin2_def, TauCeti.PerfectMatching.val_mk]; decide
      rw [Fin.forall_fin_two, v0, v1]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩
    rw [pairTensor0_def, pairTensor_eq_ite]
    simp only [hpair2]
  have hexp : ∀ α : Fin 2 → Fin D,
      onePointIntegral D (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1) r α =
        ∑ π : PairPartition0 (Fin 2),
          (if π = pairPartition0Fin2 then
            twoPointCoeff D G u₀ pPair + twoPointCoeff D G u₀ pSing / (D : ℝ) else 0) *
            pairTensor0 ℝ π D α := fun α ↦ by
    rw [onePointIntegral_closeTwoPointGraph_eq_sum_pairTensor1 hD' hD2 G hu₀ hint hr α,
      univ_pairPartition1_fin2, Finset.sum_pair (by
        intro h
        have h0 := congrArg (fun π : PairPartition1 (Fin 2) ↦ π.pair 0) h
        rw [pPair_def, pSing_def] at h0
        revert h0; decide),
      hint_pair, hint_sing]
    have huniv0 : (Finset.univ : Finset (PairPartition0 (Fin 2))) = {pairPartition0Fin2} := by
      ext τ; simp [eq_pairPartition0Fin2 τ]
    rw [huniv0, Finset.sum_singleton, ite_eq_left rfl]
    ring
  simpa using onePointCoeff_unique hD' (closeTwoPointGraph D G)
    (v₀ := Sum.inl 0) (v₁ := Sum.inl 1) r _ hexp pairPartition0Fin2

/-! ### Explicit `PairPartition1 (Fin 4)` enumeration and repaired spin-4 `\label{ex2pt}` -/

/-- Partition `({01, 23}, ∅)` in `PairPartition1 (Fin 4)`. -/
def p01_23 : PairPartition1 (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun x ↦ by fin_cases x <;> decide⟩
/-- Partition `({02, 13}, ∅)` in `PairPartition1 (Fin 4)`. -/
def p02_13 : PairPartition1 (Fin 4) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun x ↦ by fin_cases x <;> decide⟩
/-- Partition `({03, 12}, ∅)` in `PairPartition1 (Fin 4)`. -/
def p03_12 : PairPartition1 (Fin 4) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun x ↦ by fin_cases x <;> decide⟩
/-- Partition `({01}, {2, 3})` in `PairPartition1 (Fin 4)`. -/
def p01_s23 : PairPartition1 (Fin 4) := ⟨Equiv.swap 0 1, fun x ↦ Equiv.swap_apply_self 0 1 x⟩
/-- Partition `({02}, {1, 3})` in `PairPartition1 (Fin 4)`. -/
def p02_s13 : PairPartition1 (Fin 4) := ⟨Equiv.swap 0 2, fun x ↦ Equiv.swap_apply_self 0 2 x⟩
/-- Partition `({03}, {1, 2})` in `PairPartition1 (Fin 4)`. -/
def p03_s12 : PairPartition1 (Fin 4) := ⟨Equiv.swap 0 3, fun x ↦ Equiv.swap_apply_self 0 3 x⟩
/-- Partition `({12}, {0, 3})` in `PairPartition1 (Fin 4)`. -/
def p12_s03 : PairPartition1 (Fin 4) := ⟨Equiv.swap 1 2, fun x ↦ Equiv.swap_apply_self 1 2 x⟩
/-- Partition `({13}, {0, 2})` in `PairPartition1 (Fin 4)`. -/
def p13_s02 : PairPartition1 (Fin 4) := ⟨Equiv.swap 1 3, fun x ↦ Equiv.swap_apply_self 1 3 x⟩
/-- Partition `({23}, {0, 1})` in `PairPartition1 (Fin 4)`. -/
def p23_s01 : PairPartition1 (Fin 4) := ⟨Equiv.swap 2 3, fun x ↦ Equiv.swap_apply_self 2 3 x⟩
/-- All-singleton partition `(∅, {0, 1, 2, 3})` in `PairPartition1 (Fin 4)`. -/
def pSing4 : PairPartition1 (Fin 4) := ⟨1, fun _ ↦ rfl⟩

theorem p01_23_pair (x : Fin 4) :
    p01_23.pair x = ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x) := by
  unfold p01_23; rfl
theorem p02_13_pair (x : Fin 4) :
    p02_13.pair x = ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) x) := by
  unfold p02_13; rfl
theorem p03_12_pair (x : Fin 4) :
    p03_12.pair x = ((Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) x) := by
  unfold p03_12; rfl
theorem p01_s23_pair (x : Fin 4) : p01_s23.pair x = Equiv.swap 0 1 x := by
  unfold p01_s23; rfl
theorem p02_s13_pair (x : Fin 4) : p02_s13.pair x = Equiv.swap 0 2 x := by
  unfold p02_s13; rfl
theorem p03_s12_pair (x : Fin 4) : p03_s12.pair x = Equiv.swap 0 3 x := by
  unfold p03_s12; rfl
theorem p12_s03_pair (x : Fin 4) : p12_s03.pair x = Equiv.swap 1 2 x := by
  unfold p12_s03; rfl
theorem p13_s02_pair (x : Fin 4) : p13_s02.pair x = Equiv.swap 1 3 x := by
  unfold p13_s02; rfl
theorem p23_s01_pair (x : Fin 4) : p23_s01.pair x = Equiv.swap 2 3 x := by
  unfold p23_s01; rfl
theorem pSing4_pair (x : Fin 4) : pSing4.pair x = x := by
  unfold pSing4; rfl

private lemma fin4_pairPartition1_mem (π : PairPartition1 (Fin 4)) :
    π = p01_23 ∨ π = p02_13 ∨ π = p03_12 ∨ π = p01_s23 ∨ π = p02_s13 ∨
      π = p03_s12 ∨ π = p12_s03 ∨ π = p13_s02 ∨ π = p23_s01 ∨ π = pSing4 := by
  have hinv := π.involutive
  have h01 := hinv 0; have h11 := hinv 1; have h21 := hinv 2; have h31 := hinv 3
  have hinj := π.pair.injective
  have heq : ∀ (π' : PairPartition1 (Fin 4)) (a b c d : Fin 4),
      π.pair 0 = a → π.pair 1 = b → π.pair 2 = c → π.pair 3 = d →
      π'.pair 0 = a → π'.pair 1 = b → π'.pair 2 = c → π'.pair 3 = d → π = π' :=
    fun π' a b c d h0 h1 h2 h3 h0' h1' h2' h3' ↦ by
      ext x
      have hp : ∀ i, π.pair i = π'.pair i := fun i ↦ by
        fin_cases i
        · exact h0.trans h0'.symm
        · exact h1.trans h1'.symm
        · exact h2.trans h2'.symm
        · exact h3.trans h3'.symm
      exact congrArg Fin.val (hp x)
  have hx0 : π.pair 0 = 0 ∨ π.pair 0 = 1 ∨ π.pair 0 = 2 ∨ π.pair 0 = 3 := by omega
  have hx1 : π.pair 1 = 0 ∨ π.pair 1 = 1 ∨ π.pair 1 = 2 ∨ π.pair 1 = 3 := by omega
  have hx2 : π.pair 2 = 0 ∨ π.pair 2 = 1 ∨ π.pair 2 = 2 ∨ π.pair 2 = 3 := by omega
  have hx3 : π.pair 3 = 0 ∨ π.pair 3 = 1 ∨ π.pair 3 = 2 ∨ π.pair 3 = 3 := by omega
  rcases hx0 with h0 | h0 | h0 | h0
  · rcases hx1 with h1 | h1 | h1 | h1
    · exfalso; exact absurd (hinj (h0.trans h1.symm)) (by decide)
    · rcases hx2 with h2 | h2 | h2 | h2
      · exfalso; exact absurd (hinj (h0.trans h2.symm)) (by decide)
      · exfalso; exact absurd (hinj (h1.trans h2.symm)) (by decide)
      · right; right; right; right; right; right; right; right; right
        exact heq pSing4 0 1 2 3 h0 h1 h2 (by
          rcases hx3 with h3 | h3 | h3 | h3
          · exfalso; exact absurd (hinj (h0.trans h3.symm)) (by decide)
          · exfalso; exact absurd (hinj (h1.trans h3.symm)) (by decide)
          · exfalso; exact absurd (hinj (h2.trans h3.symm)) (by decide)
          · exact h3)
          (by decide) (by decide) (by decide) (by decide)
      · right; right; right; right; right; right; right; right; left
        exact heq p23_s01 0 1 3 2 h0 h1 h2 (by rw [← h2]; exact h21)
          (by decide) (by decide) (by decide) (by decide)
    · have h2 : π.pair 2 = 1 := by rw [← h1]; exact h11
      right; right; right; right; right; right; left
      exact heq p12_s03 0 2 1 3 h0 h1 h2 (by
        rcases hx3 with h3 | h3 | h3 | h3
        · exfalso; exact absurd (hinj (h0.trans h3.symm)) (by decide)
        · exfalso; exact absurd (hinj (h2.trans h3.symm)) (by decide)
        · exfalso; exact absurd (hinj (h1.trans h3.symm)) (by decide)
        · exact h3)
        (by decide) (by decide) (by decide) (by decide)
    · have h3 : π.pair 3 = 1 := by rw [← h1]; exact h11
      right; right; right; right; right; right; right; left
      exact heq p13_s02 0 3 2 1 h0 h1 (by
        rcases hx2 with h2 | h2 | h2 | h2
        · exfalso; exact absurd (hinj (h0.trans h2.symm)) (by decide)
        · exfalso; exact absurd (hinj (h3.trans h2.symm)) (by decide)
        · exact h2
        · exfalso; exact absurd (hinj (h1.trans h2.symm)) (by decide))
        h3 (by decide) (by decide) (by decide) (by decide)
  · have h1 : π.pair 1 = 0 := by rw [← h0]; exact h01
    rcases hx2 with h2 | h2 | h2 | h2
    · exfalso; exact absurd (hinj (h2.trans h1.symm)) (by decide)
    · exfalso; exact absurd (hinj (h2.trans h0.symm)) (by decide)
    · right; right; right; left
      exact heq p01_s23 1 0 2 3 h0 h1 h2 (by
        rcases hx3 with h3 | h3 | h3 | h3
        · exfalso; exact absurd (hinj (h3.trans h1.symm)) (by decide)
        · exfalso; exact absurd (hinj (h3.trans h0.symm)) (by decide)
        · exfalso; exact absurd (hinj (h3.trans h2.symm)) (by decide)
        · exact h3)
        (by decide) (by decide) (by decide) (by decide)
    · left; exact heq p01_23 1 0 3 2 h0 h1 h2 (by rw [← h2]; exact h21)
        (by decide) (by decide) (by decide) (by decide)
  · have h2 : π.pair 2 = 0 := by rw [← h0]; exact h01
    rcases hx1 with h1 | h1 | h1 | h1
    · exfalso; exact absurd (hinj (h1.trans h2.symm)) (by decide)
    · right; right; right; right; left
      exact heq p02_s13 2 1 0 3 h0 h1 h2 (by
        rcases hx3 with h3 | h3 | h3 | h3
        · exfalso; exact absurd (hinj (h3.trans h2.symm)) (by decide)
        · exfalso; exact absurd (hinj (h3.trans h1.symm)) (by decide)
        · exfalso; exact absurd (hinj (h3.trans h0.symm)) (by decide)
        · exact h3)
        (by decide) (by decide) (by decide) (by decide)
    · exfalso; exact absurd (hinj (h1.trans h0.symm)) (by decide)
    · right; left; exact heq p02_13 2 3 0 1 h0 h1 h2 (by rw [← h1]; exact h11)
        (by decide) (by decide) (by decide) (by decide)
  · have h3 : π.pair 3 = 0 := by rw [← h0]; exact h01
    rcases hx1 with h1 | h1 | h1 | h1
    · exfalso; exact absurd (hinj (h1.trans h3.symm)) (by decide)
    · right; right; right; right; right; left
      exact heq p03_s12 3 1 2 0 h0 h1 (by
        rcases hx2 with h2 | h2 | h2 | h2
        · exfalso; exact absurd (hinj (h2.trans h3.symm)) (by decide)
        · exfalso; exact absurd (hinj (h2.trans h1.symm)) (by decide)
        · exact h2
        · exfalso; exact absurd (hinj (h2.trans h0.symm)) (by decide))
        h3 (by decide) (by decide) (by decide) (by decide)
    · right; right; left; exact heq p03_12 3 2 1 0 h0 h1 (by rw [← h1]; exact h11) h3
        (by decide) (by decide) (by decide) (by decide)
    · exfalso; exact absurd (hinj (h1.trans h0.symm)) (by decide)

private lemma univ_pairPartition1_fin4_list :
    [p01_23, p02_13, p03_12, p01_s23, p02_s13, p03_s12, p12_s03, p13_s02, p23_s01,
      pSing4].Nodup := by
  have hne : ∀ (a b : PairPartition1 (Fin 4)),
      (∃ i : Fin 4, a.pair i ≠ b.pair i) → a ≠ b := by
    rintro a b ⟨i, hi⟩ h; exact hi (congrArg (fun π : PairPartition1 (Fin 4) ↦ π.pair i) h)
  rw [List.nodup_iff_pairwise_ne]
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons (by simp) List.Pairwise.nil)))))))))
  all_goals
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hne _ _ ⟨0, by decide⟩
      | exact hne _ _ ⟨1, by decide⟩
      | exact hne _ _ ⟨2, by decide⟩

/-- Complete list of the 10 partitions in `PairPartition1 (Fin 4)`. -/
theorem sum_pairPartition1_fin4 {M : Type*} [AddCommMonoid M] (f : PairPartition1 (Fin 4) → M) :
    (∑ π : PairPartition1 (Fin 4), f π) =
      f p01_23 + f p02_13 + f p03_12 + f p01_s23 + f p02_s13 +
        f p03_s12 + f p12_s03 + f p13_s02 + f p23_s01 + f pSing4 := by
  have hfin : (Finset.univ : Finset (PairPartition1 (Fin 4))) =
      ([p01_23, p02_13, p03_12, p01_s23, p02_s13, p03_s12, p12_s03, p13_s02, p23_s01,
        pSing4] : List (PairPartition1 (Fin 4))).toFinset := by
    ext π; simp only [Finset.mem_univ, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false, true_iff]
    exact fin4_pairPartition1_mem π
  rw [hfin, List.sum_toFinset _ univ_pairPartition1_fin4_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  abel

private lemma forall_fin4 (P : Fin 4 → Prop) : (∀ x : Fin 4, P x) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ x ↦ by fin_cases x <;> assumption⟩

private lemma pairTensor0_fin4_eq {D : ℕ} (α : Fin 4 → Fin D) :
    (pairTensor0 ℝ π12_34 D α =
      (if α 0 = α 1 then (1 : ℝ) else 0) * (if α 2 = α 3 then 1 else 0)) ∧
    (pairTensor0 ℝ π13_24 D α =
      (if α 0 = α 2 then (1 : ℝ) else 0) * (if α 1 = α 3 then 1 else 0)) ∧
    (pairTensor0 ℝ π14_23 D α =
      (if α 0 = α 3 then (1 : ℝ) else 0) * (if α 1 = α 2 then 1 else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h12 : (∀ x : Fin 4, α (π12_34.toPerfectMatching.val x) = α x) ↔
        (α 0 = α 1 ∧ α 2 = α 3) := by
      have v0 : π12_34.toPerfectMatching.val 0 = 1 := by
        simp only [π12_34_def, TauCeti.PerfectMatching.val_mk]; decide
      have v1 : π12_34.toPerfectMatching.val 1 = 0 := by
        simp only [π12_34_def, TauCeti.PerfectMatching.val_mk]; decide
      have v2 : π12_34.toPerfectMatching.val 2 = 3 := by
        simp only [π12_34_def, TauCeti.PerfectMatching.val_mk]; decide
      have v3 : π12_34.toPerfectMatching.val 3 = 2 := by
        simp only [π12_34_def, TauCeti.PerfectMatching.val_mk]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨h0, _, h2, _⟩ ↦ ⟨h0.symm, h2.symm⟩,
        fun ⟨h01, h23⟩ ↦ ⟨h01.symm, h01, h23.symm, h23⟩⟩
    rw [pairTensor0_def, pairTensor_eq_ite]
    simp only [h12]
    by_cases h01 : α 0 = α 1 <;> by_cases h23 : α 2 = α 3 <;> simp [h01, h23]
  · have h13 : (∀ x : Fin 4, α (π13_24.toPerfectMatching.val x) = α x) ↔
        (α 0 = α 2 ∧ α 1 = α 3) := by
      have v0 : π13_24.toPerfectMatching.val 0 = 2 := by
        simp only [π13_24_def, TauCeti.PerfectMatching.val_mk]; decide
      have v1 : π13_24.toPerfectMatching.val 1 = 3 := by
        simp only [π13_24_def, TauCeti.PerfectMatching.val_mk]; decide
      have v2 : π13_24.toPerfectMatching.val 2 = 0 := by
        simp only [π13_24_def, TauCeti.PerfectMatching.val_mk]; decide
      have v3 : π13_24.toPerfectMatching.val 3 = 1 := by
        simp only [π13_24_def, TauCeti.PerfectMatching.val_mk]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨h0, h1, _, _⟩ ↦ ⟨h0.symm, h1.symm⟩,
        fun ⟨h02, h13⟩ ↦ ⟨h02.symm, h13.symm, h02, h13⟩⟩
    rw [pairTensor0_def, pairTensor_eq_ite]
    simp only [h13]
    by_cases h02 : α 0 = α 2 <;> by_cases h13 : α 1 = α 3 <;> simp [h02, h13]
  · have h14 : (∀ x : Fin 4, α (π14_23.toPerfectMatching.val x) = α x) ↔
        (α 0 = α 3 ∧ α 1 = α 2) := by
      have v0 : π14_23.toPerfectMatching.val 0 = 3 := by
        simp only [π14_23_def, TauCeti.PerfectMatching.val_mk]; decide
      have v1 : π14_23.toPerfectMatching.val 1 = 2 := by
        simp only [π14_23_def, TauCeti.PerfectMatching.val_mk]; decide
      have v2 : π14_23.toPerfectMatching.val 2 = 1 := by
        simp only [π14_23_def, TauCeti.PerfectMatching.val_mk]; decide
      have v3 : π14_23.toPerfectMatching.val 3 = 0 := by
        simp only [π14_23_def, TauCeti.PerfectMatching.val_mk]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨h0, h1, _, _⟩ ↦ ⟨h0.symm, h1.symm⟩,
        fun ⟨h03, h12⟩ ↦ ⟨h03.symm, h12.symm, h12, h03⟩⟩
    rw [pairTensor0_def, pairTensor_eq_ite]
    simp only [h14]
    by_cases h03 : α 0 = α 3 <;> by_cases h12 : α 1 = α 2 <;> simp [h03, h12]

private lemma integral_pairTensor1_fin4 {D : ℕ} (hD : 1 ≤ D) (α : Fin 4 → Fin D) :
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p01_23 α ∂μ =
      pairTensor0 ℝ π12_34 D α) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p02_13 α ∂μ =
      pairTensor0 ℝ π13_24 D α) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p03_12 α ∂μ =
      pairTensor0 ℝ π14_23 D α) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p01_s23 α ∂μ =
      pairTensor0 ℝ π12_34 D α / (D : ℝ)) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p23_s01 α ∂μ =
      pairTensor0 ℝ π12_34 D α / (D : ℝ)) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p02_s13 α ∂μ =
      pairTensor0 ℝ π13_24 D α / (D : ℝ)) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p13_s02 α ∂μ =
      pairTensor0 ℝ π13_24 D α / (D : ℝ)) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p03_s12 α ∂μ =
      pairTensor0 ℝ π14_23 D α / (D : ℝ)) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) p12_s03 α ∂μ =
      pairTensor0 ℝ π14_23 D α / (D : ℝ)) ∧
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) pSing4 α ∂μ =
      (pairTensor0 ℝ π12_34 D α + pairTensor0 ℝ π13_24 D α + pairTensor0 ℝ π14_23 D α) /
        ((D : ℝ) * ((D : ℝ) + 2))) := by
  intro μ
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v ⟨0, hD⟩) h
      simp at h0⟩⟩
  rcases pairTensor0_fin4_eq α with ⟨h12_34, h13_24, h14_23⟩
  have hconst_int : ∀ (π : PairPartition1 (Fin 4)) (τ : PairPartition0 (Fin 4)),
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) π α = pairTensor0 ℝ τ D α) →
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) π α ∂μ = pairTensor0 ℝ τ D α :=
    fun π τ h ↦ by
      simp_rw [h]
      dsimp only [μ]
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hpair_one_int : ∀ (π : PairPartition1 (Fin 4)) (a b c d : Fin 4),
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) π α =
          (if α a = α b then (1 : ℝ) else 0) *
            ((u : EuclideanSpace ℝ (Fin D)) (α c) *
              (u : EuclideanSpace ℝ (Fin D)) (α d))) →
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) π α ∂μ =
      (if α a = α b then (1 : ℝ) else 0) * (if α c = α d then (1 : ℝ) else 0) / (D : ℝ) :=
    fun π a b c d h ↦ by
      simp_rw [h, integral_const_mul]
      dsimp only [μ]
      rw [integral_uniformSphereMeasure_mul_two hD, mul_div_assoc']
  refine ⟨hconst_int _ _ fun u ↦ ?_, hconst_int _ _ fun u ↦ ?_, hconst_int _ _ fun u ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pairTensor1_def, pairTensor0_def, pairTensor_eq_ite, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p01_23.pair x = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x _; simp only [p01_23]; fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p01_23.pair x) = α x) ↔
        ∀ x : Fin 4, α (π12_34.toPerfectMatching.val x) = α x := by
      simp [p01_23, π12_34_def, TauCeti.PerfectMatching.val_mk]
    simp [hfix, hcond]
  · rw [pairTensor1_def, pairTensor0_def, pairTensor_eq_ite, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p02_13.pair x = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x _; simp only [p02_13]; fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p02_13.pair x) = α x) ↔
        ∀ x : Fin 4, α (π13_24.toPerfectMatching.val x) = α x := by
      simp [p02_13, π13_24_def, TauCeti.PerfectMatching.val_mk]
    simp [hfix, hcond]
  · rw [pairTensor1_def, pairTensor0_def, pairTensor_eq_ite, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p03_12.pair x = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x _; simp only [p03_12]; fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p03_12.pair x) = α x) ↔
        ∀ x : Fin 4, α (π14_23.toPerfectMatching.val x) = α x := by
      simp [p03_12, π14_23_def, TauCeti.PerfectMatching.val_mk]
    simp [hfix, hcond]
  · rw [h12_34]; refine hpair_one_int p01_s23 0 1 2 3 fun u ↦ ?_
    rw [pairTensor1_def, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p01_s23.pair x = x) = {2, 3} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, p01_s23]
      fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p01_s23.pair x) = α x) ↔ α 0 = α 1 := by
      have v0 : p01_s23.pair 0 = 1 := by simp only [p01_s23]; decide
      have v1 : p01_s23.pair 1 = 0 := by simp only [p01_s23]; decide
      have v2 : p01_s23.pair 2 = 2 := by simp only [p01_s23]; decide
      have v3 : p01_s23.pair 3 = 3 := by simp only [p01_s23]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨h0, _⟩ ↦ h0.symm, fun h ↦ ⟨h.symm, h, rfl, rfl⟩⟩
    rw [hfix, Finset.prod_pair (by decide)]
    simp only [hcond]
  · rw [h12_34, mul_comm (if α 0 = α 1 then (1 : ℝ) else 0) (if α 2 = α 3 then (1 : ℝ) else 0)]
    refine hpair_one_int p23_s01 2 3 0 1 fun u ↦ ?_
    rw [pairTensor1_def, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p23_s01.pair x = x) = {0, 1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, p23_s01]
      fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p23_s01.pair x) = α x) ↔ α 2 = α 3 := by
      have v0 : p23_s01.pair 0 = 0 := by simp only [p23_s01]; decide
      have v1 : p23_s01.pair 1 = 1 := by simp only [p23_s01]; decide
      have v2 : p23_s01.pair 2 = 3 := by simp only [p23_s01]; decide
      have v3 : p23_s01.pair 3 = 2 := by simp only [p23_s01]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨_, _, h2, _⟩ ↦ h2.symm, fun h ↦ ⟨rfl, rfl, h.symm, h⟩⟩
    rw [hfix, Finset.prod_pair (by decide)]
    simp only [hcond]
  · rw [h13_24]; refine hpair_one_int p02_s13 0 2 1 3 fun u ↦ ?_
    rw [pairTensor1_def, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p02_s13.pair x = x) = {1, 3} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, p02_s13]
      fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p02_s13.pair x) = α x) ↔ α 0 = α 2 := by
      have v0 : p02_s13.pair 0 = 2 := by simp only [p02_s13]; decide
      have v1 : p02_s13.pair 1 = 1 := by simp only [p02_s13]; decide
      have v2 : p02_s13.pair 2 = 0 := by simp only [p02_s13]; decide
      have v3 : p02_s13.pair 3 = 3 := by simp only [p02_s13]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨h0, _⟩ ↦ h0.symm, fun h ↦ ⟨h.symm, rfl, h, rfl⟩⟩
    rw [hfix, Finset.prod_pair (by decide)]
    simp only [hcond]
  · rw [h13_24, mul_comm (if α 0 = α 2 then (1 : ℝ) else 0) (if α 1 = α 3 then (1 : ℝ) else 0)]
    refine hpair_one_int p13_s02 1 3 0 2 fun u ↦ ?_
    rw [pairTensor1_def, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p13_s02.pair x = x) = {0, 2} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, p13_s02]
      fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p13_s02.pair x) = α x) ↔ α 1 = α 3 := by
      have v0 : p13_s02.pair 0 = 0 := by simp only [p13_s02]; decide
      have v1 : p13_s02.pair 1 = 3 := by simp only [p13_s02]; decide
      have v2 : p13_s02.pair 2 = 2 := by simp only [p13_s02]; decide
      have v3 : p13_s02.pair 3 = 1 := by simp only [p13_s02]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨_, h1, _⟩ ↦ h1.symm, fun h ↦ ⟨rfl, h.symm, rfl, h⟩⟩
    rw [hfix, Finset.prod_pair (by decide)]
    simp only [hcond]
  · rw [h14_23]; refine hpair_one_int p03_s12 0 3 1 2 fun u ↦ ?_
    rw [pairTensor1_def, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p03_s12.pair x = x) = {1, 2} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, p03_s12]
      fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p03_s12.pair x) = α x) ↔ α 0 = α 3 := by
      have v0 : p03_s12.pair 0 = 3 := by simp only [p03_s12]; decide
      have v1 : p03_s12.pair 1 = 1 := by simp only [p03_s12]; decide
      have v2 : p03_s12.pair 2 = 2 := by simp only [p03_s12]; decide
      have v3 : p03_s12.pair 3 = 0 := by simp only [p03_s12]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨h0, _⟩ ↦ h0.symm, fun h ↦ ⟨h.symm, rfl, rfl, h⟩⟩
    rw [hfix, Finset.prod_pair (by decide)]
    simp only [hcond]
  · rw [h14_23, mul_comm (if α 0 = α 3 then (1 : ℝ) else 0) (if α 1 = α 2 then (1 : ℝ) else 0)]
    refine hpair_one_int p12_s03 1 2 0 3 fun u ↦ ?_
    rw [pairTensor1_def, pairTensor_eq_ite]
    have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p12_s03.pair x = x) = {0, 3} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, p12_s03]
      fin_cases x <;> decide
    have hcond : (∀ x : Fin 4, α (p12_s03.pair x) = α x) ↔ α 1 = α 2 := by
      have v0 : p12_s03.pair 0 = 0 := by simp only [p12_s03]; decide
      have v1 : p12_s03.pair 1 = 2 := by simp only [p12_s03]; decide
      have v2 : p12_s03.pair 2 = 1 := by simp only [p12_s03]; decide
      have v3 : p12_s03.pair 3 = 3 := by simp only [p12_s03]; decide
      rw [forall_fin4, v0, v1, v2, v3]
      exact ⟨fun ⟨_, h1, _⟩ ↦ h1.symm, fun h ↦ ⟨rfl, h.symm, h, rfl⟩⟩
    rw [hfix, Finset.prod_pair (by decide)]
    simp only [hcond]
  · have hfun : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) pSing4 α =
          (u : EuclideanSpace ℝ (Fin D)) (α 0) * (u : EuclideanSpace ℝ (Fin D)) (α 1) *
            (u : EuclideanSpace ℝ (Fin D)) (α 2) * (u : EuclideanSpace ℝ (Fin D)) (α 3) :=
      fun u ↦ by
        rw [pairTensor1_def, pairTensor_eq_ite]
        have hall : ∀ x : Fin 4, α (pSing4.pair x) = α x := fun _ ↦ rfl
        have hfix : Finset.univ.filter (fun x : Fin 4 ↦ pSing4.pair x = x) = Finset.univ := by
          ext x; simp [pSing4]
        rw [ite_eq_left hall, one_mul, hfix, Fin.prod_univ_four]
    simp_rw [hfun]
    dsimp only [μ]
    rw [integral_uniformSphereMeasure_mul_four hD, h12_34, h13_24, h14_23]

/-- Repaired Example 8 (`\label{ex2pt}`, `gft2.tex:610`): for spin $|\alpha| = 4$
($I = \mathrm{Fin}\, 4$), the exact sphere identity is
$P_{G_0, \{12,34\}} = P_{G, (\{12,34\}, \emptyset)} + P_{G, (\{12\}, 34)} / D
+ P_{G, (\{34\}, 12)} / D + P_{G, (\emptyset, 1234)} / (D(D+2))$. -/
theorem twoPointSpherePeriodCoeff_fin4 {Vint E C : Type*} {D : ℕ} (hD : 4 ≤ D)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E (Fin 4) C) {u₀ : EuclideanSpace ℝ (Fin D)}
    (hu₀ : ‖u₀‖ = 1)
    (hint : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ∀ β : Fin 4 → Fin D,
      Integrable (feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] β))
    {r : ℝ} (hr : 0 < r) :
    onePointCoeff D (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1) r π12_34 =
      twoPointCoeff D G u₀ p01_23 +
        twoPointCoeff D G u₀ p01_s23 / (D : ℝ) +
        twoPointCoeff D G u₀ p23_s01 / (D : ℝ) +
        twoPointCoeff D G u₀ pSing4 / ((D : ℝ) * ((D : ℝ) + 2)) := by
  have hD' : 2 + Fintype.card (Fin 4) / 2 ≤ D := by simp; omega
  have hD2 : D ≠ 2 := by omega
  have h1D : 1 ≤ D := by omega
  let c₀ := twoPointCoeff D G u₀ p01_23 + twoPointCoeff D G u₀ p01_s23 / (D : ℝ) +
    twoPointCoeff D G u₀ p23_s01 / (D : ℝ) +
    twoPointCoeff D G u₀ pSing4 / ((D : ℝ) * ((D : ℝ) + 2))
  let c₁ := twoPointCoeff D G u₀ p02_13 + twoPointCoeff D G u₀ p02_s13 / (D : ℝ) +
    twoPointCoeff D G u₀ p13_s02 / (D : ℝ) +
    twoPointCoeff D G u₀ pSing4 / ((D : ℝ) * ((D : ℝ) + 2))
  let c₂ := twoPointCoeff D G u₀ p03_12 + twoPointCoeff D G u₀ p03_s12 / (D : ℝ) +
    twoPointCoeff D G u₀ p12_s03 / (D : ℝ) +
    twoPointCoeff D G u₀ pSing4 / ((D : ℝ) * ((D : ℝ) + 2))
  let c : PairPartition0 (Fin 4) → ℝ := fun τ ↦
    if τ = π12_34 then c₀ else if τ = π13_24 then c₁ else c₂
  have hexp : ∀ α : Fin 4 → Fin D,
      onePointIntegral D (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1) r α =
        ∑ τ : PairPartition0 (Fin 4), c τ * pairTensor0 ℝ τ D α := fun α ↦ by
    rw [onePointIntegral_closeTwoPointGraph_eq_sum_pairTensor1 hD' hD2 G hu₀ hint hr α,
      sum_pairPartition1_fin4]
    rcases integral_pairTensor1_fin4 h1D α with
      ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    rw [i1, i2, i3, i4, i5, i6, i7, i8, i9, i10]
    have h12 : π12_34 ≠ π13_24 := by
      intro h; have h0 := congrArg (fun τ : PairPartition0 (Fin 4) ↦ τ.toPerfectMatching.val 0) h
      simp only [π12_34_def, π13_24_def, TauCeti.PerfectMatching.val_mk] at h0
      revert h0; decide
    have h13 : π12_34 ≠ π14_23 := by
      intro h; have h0 := congrArg (fun τ : PairPartition0 (Fin 4) ↦ τ.toPerfectMatching.val 0) h
      simp only [π12_34_def, π14_23_def, TauCeti.PerfectMatching.val_mk] at h0
      revert h0; decide
    have h23 : π13_24 ≠ π14_23 := by
      intro h; have h0 := congrArg (fun τ : PairPartition0 (Fin 4) ↦ τ.toPerfectMatching.val 0) h
      simp only [π13_24_def, π14_23_def, TauCeti.PerfectMatching.val_mk] at h0
      revert h0; decide
    rw [univ_pairPartition0_fin4, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    simp only [c, ↓reduceIte, h12.symm, h13.symm, h23.symm]
    ring
  simpa [c] using onePointCoeff_unique hD' (closeTwoPointGraph D G)
    (v₀ := Sum.inl 0) (v₁ := Sum.inl 1) r c hexp π12_34

/-- Specialization of `twoPointSpherePeriodCoeff_fin4` when $P_{G, (\{34\}, 12)} = 0$, matching the
three-term formula printed at `gft2.tex:610`. -/
theorem twoPointSpherePeriodCoeff_fin4_of_p23_s01_zero {Vint E C : Type*} {D : ℕ} (hD : 4 ≤ D)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E (Fin 4) C) {u₀ : EuclideanSpace ℝ (Fin D)}
    (hu₀ : ‖u₀‖ = 1)
    (hint : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ∀ β : Fin 4 → Fin D,
      Integrable (feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] β))
    {r : ℝ} (hr : 0 < r) (hp23 : twoPointCoeff D G u₀ p23_s01 = 0) :
    onePointCoeff D (closeTwoPointGraph D G) (Sum.inl 0) (Sum.inl 1) r π12_34 =
      twoPointCoeff D G u₀ p01_23 +
        twoPointCoeff D G u₀ p01_s23 / (D : ℝ) +
        twoPointCoeff D G u₀ pSing4 / ((D : ℝ) * ((D : ℝ) + 2)) := by
  rw [twoPointSpherePeriodCoeff_fin4 hD G hu₀ hint hr, hp23, zero_div, add_zero]

end Papers.arxiv_2504_05850
end
