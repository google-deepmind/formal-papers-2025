module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.WeylInvariantTensors
public import Papers.arxiv_2504_05850.OnePointIntegrals
public import Papers.arxiv_2504_05850.GramDeterminants
public import Papers.arxiv_2504_05850.BilinearDuals

/-!
# One-Point Spin Expansions and Graph-Algebra Duals

Section 4 of `arXiv:2504.05850v2` (`gft2.tex:471--556`): $O(D)$-invariance of one-point spin
Feynman integrals `onePointIntegral`, metric-tensor decomposition (`\label{PGP}`), dual coordinate
extraction (`\label{PGpi}`), scalar graph-algebra lifts (`\label{PGpihat0}`, `\label{PGP1}`),
and explicit spin-2 / spin-4 formulas (`\label{ex1pt}`, `\label{ex1pta}`).

## Main declarations

* `onePointIntegral_isODInvariant`, `onePointDualReal`, `onePointDualReal_eq_of_biorthogonal`,
  `onePointCoeff`.
* `onePointIntegral_eq_sum_pairTensor0`, `onePointCoeff_unique`,
  `onePointDualLiftReal`, `onePointIntegral_eq_dualLift0`.
* `onePointCoeff_fin2`, `onePointCoeff_fin4_π12_34`, `dualLiftEval0_fin2_eq`,
  `dualLiftEval0_fin4_π12_34_eq`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(`\label{PGP}`, `\label{PGpi}`, `\label{ex1pt}`, `\label{PGpihat0}`, `\label{PGP1}`,
`\label{ex1pta}`, lines 471--556).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix

/-! ### Section 4: One-point expansion, dual extraction, and graph-algebra lift -/

/-- If $P_G^\alpha$ is integrable for all $\alpha$, then `onePointIntegral` is $O(D)$-invariant
(`gft2.tex:475--478`). -/
theorem onePointIntegral_isODInvariant {V E I C : Type*} {D : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]
    (G : PeriodSpinGraph V E I C) {v₀ v₁ : V} (r : ℝ)
    (hint : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (β : I → Fin D),
      Integrable (feynmanIntegrand D (promoteVertex G v₀ v₁)
        ![0, r • (u : EuclideanSpace ℝ (Fin D))] β))
    (hintS : ∀ β : I → Fin D, Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : EuclideanSpace ℝ (Fin D))] β)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) :
    IsODInvariant (onePointIntegral D G v₀ v₁ r) := by
  rw [isODInvariant_def]
  intro U α
  let E_sp := EuclideanSpace ℝ (Fin D)
  let S := sphere (0 : E_sp) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E_sp
  let φ : S ≃ᵐ S :=
    (Homeomorph.subtype U.toHomeomorph fun x ↦ by
      dsimp only [S]
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      change ‖x‖ = 1 ↔ ‖U x‖ = 1
      rw [U.norm_map]).toMeasurableEquiv
  have hmp : MeasurePreserving φ μS μS := ⟨φ.measurable, U.map_uniformSphereMeasure⟩
  have hsum_int : ∀ (s : Finset (I → Fin D)) (g : (I → Fin D) → S → ℝ),
      (∀ β ∈ s, Integrable (g β) μS) →
      (∑ β ∈ s, ∫ u : S, g β u ∂μS) = ∫ u : S, ∑ β ∈ s, g β u ∂μS := by
    classical
    have hgt : ∀ (t : Finset (I → Fin D)) (g : (I → Fin D) → S → ℝ),
        (∀ β ∈ t, Integrable (g β) μS) →
        Integrable (fun u ↦ ∑ β ∈ t, g β u) μS := fun t g htg ↦ by
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
      | insert b s hb ihs =>
        simp only [Finset.sum_insert hb]
        exact (htg b (Finset.mem_insert_self b s)).add
          (ihs fun β hβ ↦ htg β (Finset.mem_insert_of_mem hβ))
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rw [integral_zero]
    | insert a t ha ih =>
      have hga : Integrable (g a) μS := hg a (Finset.mem_insert_self a t)
      have hgt_t : Integrable (fun u ↦ ∑ β ∈ t, g β u) μS :=
        hgt t g fun β hβ ↦ hg β (Finset.mem_insert_of_mem hβ)
      simp only [Finset.sum_insert ha]
      rw [ih fun β hβ ↦ hg β (Finset.mem_insert_of_mem hβ), ← integral_add hga hgt_t]
  have hL : (∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
      onePointIntegral D G v₀ v₁ r β) =
      r ^ D * ∫ u : S, ∑ β : I → Fin D,
        (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : E_sp)] β ∂μS := by
    have hmul : ∀ β : I → Fin D,
        (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          onePointIntegral D G v₀ v₁ r β =
        r ^ D * ∫ u : S, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : E_sp)] β ∂μS := fun β ↦ by
      rw [onePointIntegral_def, integral_const_mul]; ring
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    exact hsum_int Finset.univ
      (fun β u ↦ (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
        feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : E_sp)] β)
      fun β _ ↦ (hintS β).const_mul _
  have hpt : ∀ u : S, (∑ β : I → Fin D,
      (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
        feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : E_sp)] β) =
      feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (φ u : E_sp)] α := fun u ↦ by
    have hcov := feynmanIntegral_comp_linearIsometryEquiv U (promoteVertex G v₀ v₁)
      ![0, r • (u : E_sp)] (hint u) α
    rw [← hcov]
    congr 1; ext j μ; fin_cases j
    · simp
    · change (U (r • (u : E_sp))) μ = (r • (φ u : E_sp)) μ
      rw [U.map_smul]; rfl
  rw [hL]; simp_rw [hpt]; rw [onePointIntegral_def]; congr 1
  exact hmp.integral_comp' (fun u : S ↦
    feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : E_sp)] α)

/-- Real-evaluated dual basis matrix $\langle \pi, \hat\sigma \rangle_0$ on `PairPartition0 I`
for $D \in \mathbb{N}$ (`\label{PGpi}`, `gft2.tex:505--516`). -/
def onePointDualReal (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) :
    Matrix (PairPartition0 I) (PairPartition0 I) ℝ :=
  (evalPairBilinMatrix0Real I D)⁻¹

theorem onePointDualReal_def (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) :
    onePointDualReal I D = (evalPairBilinMatrix0Real I D)⁻¹ := by
  unfold onePointDualReal; rfl

/-- Symmetry of the real dual Gram matrix `onePointDualReal`. -/
theorem onePointDualReal_symm (I : Type*) [Fintype I] [DecidableEq I]
    (π σ : PairPartition0 I) (D : ℕ) :
    onePointDualReal I D π σ = onePointDualReal I D σ π := by
  have hsym : (evalPairBilinMatrix0Real I D)ᵀ = evalPairBilinMatrix0Real I D := by
    ext a b
    rw [Matrix.transpose_apply, evalPairBilinMatrix0Real_apply, evalPairBilinMatrix0Real_apply,
      evalPairBilin0Real_symm]
  have hinv_symm :
      (evalPairBilinMatrix0Real I D)⁻¹ᵀ = (evalPairBilinMatrix0Real I D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym]
  rw [onePointDualReal_def]
  exact congrFun (congrFun hinv_symm σ) π

/-- Biorthogonality $\sum_{\sigma \in \Pi_0^I} \langle \tau, \sigma \rangle_0
\hat D(\pi, \sigma) = \delta_{\tau, \pi}$ for $2 + |I|/2 \le D$. -/
theorem sum_evalPairBilin0Real_mul_onePointDualReal (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) (τ π : PairPartition0 I) :
    (∑ σ : PairPartition0 I, evalPairBilin0Real (D : ℝ) τ σ * onePointDualReal I D π σ) =
      if τ = π then 1 else 0 := by
  have hunit : IsUnit (evalPairBilinMatrix0Real I D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (evalPairBilinMatrix0Real_posDef I hD).isUnit
  have hmul := Matrix.mul_nonsing_inv (evalPairBilinMatrix0Real I D) hunit
  have hent := congrFun (congrFun hmul τ) π
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hent
  rw [onePointDualReal_symm I π σ D, onePointDualReal_def, evalPairBilinMatrix0Real_apply]

/-- Uniqueness characterization of a column of `onePointDualReal` via biorthogonality. -/
theorem onePointDualReal_eq_of_biorthogonal {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 2 + Fintype.card I / 2 ≤ D) (π : PairPartition0 I) (v : PairPartition0 I → ℝ)
    (hv : ∀ τ : PairPartition0 I,
      (∑ σ : PairPartition0 I, evalPairBilin0Real (D : ℝ) τ σ * v σ) =
        if τ = π then 1 else 0) :
    ∀ σ : PairPartition0 I, onePointDualReal I D π σ = v σ := by
  have hunit : IsUnit (evalPairBilinMatrix0Real I D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (evalPairBilinMatrix0Real_posDef I hD).isUnit
  let M := evalPairBilinMatrix0Real I D
  have hmv : M *ᵥ v = fun τ ↦ (1 : Matrix (PairPartition0 I) (PairPartition0 I) ℝ) τ π := by
    ext τ
    simpa [M, Matrix.mulVec, dotProduct, Matrix.one_apply] using hv τ
  have hleft := congrArg (fun w ↦ M⁻¹ *ᵥ w) hmv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] at hleft
  intro σ
  have hcol : M⁻¹ σ π = v σ := by
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using (congr_fun hleft σ).symm
  rw [onePointDualReal_symm, onePointDualReal_def, hcol]

/-- Dual coordinate extraction $P_{G,\pi} = \sum_{\alpha} P_G^\alpha \, g^{\hat\pi(\alpha)}$
(`gft2.tex:515`, `\label{PGpi}`). -/
def onePointCoeff {V E I C : Type*} (D : ℕ) [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : PeriodSpinGraph V E I C) (v₀ v₁ : V) (r : ℝ) (π : PairPartition0 I) : ℝ :=
  ∑ σ : PairPartition0 I, onePointDualReal I D π σ *
    ∑ α : I → Fin D, onePointIntegral D G v₀ v₁ r α * pairTensor0 ℝ σ D α

theorem onePointCoeff_def {V E I C : Type*} (D : ℕ) [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : PeriodSpinGraph V E I C) (v₀ v₁ : V) (r : ℝ) (π : PairPartition0 I) :
    onePointCoeff D G v₀ v₁ r π =
      ∑ σ : PairPartition0 I, onePointDualReal I D π σ *
        ∑ α : I → Fin D, onePointIntegral D G v₀ v₁ r α * pairTensor0 ℝ σ D α := by
  unfold onePointCoeff; rfl

/-- Metric-tensor decomposition $P_G^\alpha = \sum_{\pi \in \Pi_0^I} P_{G,\pi} \, g^{\pi(\alpha)}$
(`gft2.tex:478`, `\label{PGP}`). -/
theorem onePointIntegral_eq_sum_pairTensor0 {V E I C : Type*} {D : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]
    (hD : 2 + Fintype.card I / 2 ≤ D)
    (G : PeriodSpinGraph V E I C) {v₀ v₁ : V} (r : ℝ)
    (hint : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) (β : I → Fin D),
      Integrable (feynmanIntegrand D (promoteVertex G v₀ v₁)
        ![0, r • (u : EuclideanSpace ℝ (Fin D))] β))
    (hintS : ∀ β : I → Fin D, Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      feynmanIntegral D (promoteVertex G v₀ v₁) ![0, r • (u : EuclideanSpace ℝ (Fin D))] β)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))))
    (α : I → Fin D) :
    onePointIntegral D G v₀ v₁ r α =
      ∑ π : PairPartition0 I, onePointCoeff D G v₀ v₁ r π * pairTensor0 ℝ π D α := by
  obtain ⟨c, hc⟩ := oDInvariant_eq_sum_pairTensor0
    (onePointIntegral_isODInvariant G r hint hintS)
  have hc_eq : ∀ π : PairPartition0 I, onePointCoeff D G v₀ v₁ r π = c π := fun π ↦ by
    rw [onePointCoeff_def]
    have hinner : ∀ σ : PairPartition0 I,
        (∑ β : I → Fin D, onePointIntegral D G v₀ v₁ r β * pairTensor0 ℝ σ D β) =
          ∑ τ : PairPartition0 I, c τ * evalPairBilin0Real (D : ℝ) τ σ := fun σ ↦ by
      simp_rw [hc, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_pairTensor0_mul_eq_real]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hτ : ∀ τ : PairPartition0 I,
        (∑ σ : PairPartition0 I, onePointDualReal I D π σ *
          (c τ * evalPairBilin0Real (D : ℝ) τ σ)) =
          c τ * if τ = π then 1 else 0 := fun τ ↦ by
      rw [← sum_evalPairBilin0Real_mul_onePointDualReal I hD τ π, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    simp_rw [hτ]; simp
  simp_rw [hc_eq]; exact hc α

/-- Uniqueness of the expansion coefficients $P_{G,\pi}$ for $2 + |I|/2 \le D$. -/
theorem onePointCoeff_unique {V E I C : Type*} {D : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]
    (hD : 2 + Fintype.card I / 2 ≤ D)
    (G : PeriodSpinGraph V E I C) {v₀ v₁ : V} (r : ℝ)
    (c : PairPartition0 I → ℝ)
    (hc : ∀ α : I → Fin D,
      onePointIntegral D G v₀ v₁ r α = ∑ π : PairPartition0 I, c π * pairTensor0 ℝ π D α)
    (π : PairPartition0 I) :
    onePointCoeff D G v₀ v₁ r π = c π := by
  rw [onePointCoeff_def]
  have hinner : ∀ σ : PairPartition0 I,
      (∑ β : I → Fin D, onePointIntegral D G v₀ v₁ r β * pairTensor0 ℝ σ D β) =
        ∑ τ : PairPartition0 I, c τ * evalPairBilin0Real (D : ℝ) τ σ := fun σ ↦ by
    simp_rw [hc, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_pairTensor0_mul_eq_real]
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  have hτ : ∀ τ : PairPartition0 I,
      (∑ σ : PairPartition0 I, onePointDualReal I D π σ *
        (c τ * evalPairBilin0Real (D : ℝ) τ σ)) = c τ * if τ = π then 1 else 0 := fun τ ↦ by
    rw [← sum_evalPairBilin0Real_mul_onePointDualReal I hD τ π, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [hτ]; simp

/-- Real dual lift $P_{G_{\hat\pi}}$ at fixed integer dimension $D$ (`\label{PGpihat0}`,
`gft2.tex:539--545`). -/
def onePointDualLiftReal (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ)
    (F : PairPartition0 I → ℝ) (π : PairPartition0 I) : ℝ :=
  ∑ σ : PairPartition0 I, onePointDualReal I D π σ * F σ

theorem onePointDualLiftReal_def (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ)
    (F : PairPartition0 I → ℝ) (π : PairPartition0 I) :
    onePointDualLiftReal I D F π = ∑ σ : PairPartition0 I, onePointDualReal I D π σ * F σ := by
  unfold onePointDualLiftReal; rfl

/-- Real and `RatFunc ℚ` graph-algebra lift consistency (`\label{PGpihat0}`, `\label{PGP1}`,
`gft2.tex:539--545`): real dual extraction of the contracted period integral equals
`onePointCoeff`, and over `RatFunc ℚ` evaluating `dualLiftEval0` on scalar contractions
reproduces the coefficient function. -/
theorem onePointIntegral_eq_dualLift0 {V E I C : Type*} (D : ℕ)
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]
    (G : PeriodSpinGraph V E I C) (v₀ v₁ : V) (r : ℝ)
    (P : PairPartition0 I → RatFunc ℚ) (π : PairPartition0 I) :
    onePointDualLiftReal I D
      (fun σ ↦ ∑ α : I → Fin D, onePointIntegral D G v₀ v₁ r α * pairTensor0 ℝ σ D α) π =
      onePointCoeff D G v₀ v₁ r π ∧
    dualLiftEval0 I (fun σ ↦ ∑ τ : PairPartition0 I, P τ * pairBilin0 τ σ) π = P π :=
  ⟨by rw [onePointDualLiftReal_def, onePointCoeff_def], dualLiftEval0_eq_coeff I P π⟩

/-- Example 5 (`\label{ex1pt}`, `gft2.tex:519--522`): for spin $|\alpha| = 2$
($I = \mathrm{Fin}\, 2$),
$P_{G,\{12\}} = \frac{1}{D}\sum_{\alpha_1,\alpha_2} P_G^{\alpha_1,\alpha_2}g^{\alpha_1,\alpha_2}$.
-/
theorem onePointCoeff_fin2 {V E C : Type*} {D : ℕ} (hD : 3 ≤ D)
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype C] [DecidableEq C]
    (G : PeriodSpinGraph V E (Fin 2) C) (v₀ v₁ : V) (r : ℝ) :
    onePointCoeff D G v₀ v₁ r pairPartition0Fin2 =
      (∑ α : Fin 2 → Fin D,
        onePointIntegral D G v₀ v₁ r α * pairTensor0 ℝ pairPartition0Fin2 D α) / (D : ℝ) := by
  have hD' : 2 + Fintype.card (Fin 2) / 2 ≤ D := by simp; omega
  have h1 := sum_evalPairBilin0Real_mul_onePointDualReal (Fin 2) hD'
    pairPartition0Fin2 pairPartition0Fin2
  have huniv : (Finset.univ : Finset (PairPartition0 (Fin 2))) = {pairPartition0Fin2} := by
    ext τ; simp [eq_pairPartition0Fin2 τ]
  rw [huniv, Finset.sum_singleton, ite_eq_left rfl] at h1
  have hb : evalPairBilin0Real (D : ℝ) pairPartition0Fin2 pairPartition0Fin2 = (D : ℝ) := by
    rw [evalPairBilin0Real_def, loopCount_self pairPartition0Fin2.involutive,
      ← PairPartition0.pairCount_def]
    have h2 : 2 * pairPartition0Fin2.pairCount = Fintype.card (Fin 2) :=
      pairPartition0Fin2.two_mul_pairCount
    rw [Fintype.card_fin] at h2
    rw [show pairPartition0Fin2.pairCount = 1 by omega, pow_one]
  rw [hb] at h1
  have hdual : onePointDualReal (Fin 2) D pairPartition0Fin2 pairPartition0Fin2 = (D : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right h1
  rw [onePointCoeff_def, huniv, Finset.sum_singleton, hdual, div_eq_inv_mul]

private lemma fin4_pairPartition0_ne :
    π12_34 ≠ π13_24 ∧ π12_34 ≠ π14_23 ∧ π13_24 ≠ π14_23 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun π : PairPartition0 (Fin 4) ↦ π.toPerfectMatching.val 0) h
    simp only [π12_34_def, π13_24_def, TauCeti.PerfectMatching.val_mk] at h0
    revert h0; decide
  · intro h
    have h0 := congrArg (fun π : PairPartition0 (Fin 4) ↦ π.toPerfectMatching.val 0) h
    simp only [π12_34_def, π14_23_def, TauCeti.PerfectMatching.val_mk] at h0
    revert h0; decide
  · intro h
    have h0 := congrArg (fun π : PairPartition0 (Fin 4) ↦ π.toPerfectMatching.val 0) h
    simp only [π13_24_def, π14_23_def, TauCeti.PerfectMatching.val_mk] at h0
    revert h0; decide

/-- Example 5 (`\label{ex1pt}`, `gft2.tex:523--531`): for spin $|\alpha| = 4$
($I = \mathrm{Fin}\, 4$),
$P_{G,\{12,34\}} = \frac{P_G^\alpha ((D+1)g^{\alpha_1,\alpha_2}g^{\alpha_3,\alpha_4}
- g^{\alpha_1,\alpha_3}g^{\alpha_2,\alpha_4} - g^{\alpha_1,\alpha_4}g^{\alpha_2,\alpha_3})}
{(D-1)D(D+2)}$. -/
theorem onePointCoeff_fin4_π12_34 {V E C : Type*} {D : ℕ} (hD : 4 ≤ D)
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype C] [DecidableEq C]
    (G : PeriodSpinGraph V E (Fin 4) C) (v₀ v₁ : V) (r : ℝ) :
    onePointCoeff D G v₀ v₁ r π12_34 =
      ((D : ℝ) + 1) / (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2)) *
        (∑ α : Fin 4 → Fin D, onePointIntegral D G v₀ v₁ r α * pairTensor0 ℝ π12_34 D α) +
      (-1) / (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2)) *
        (∑ α : Fin 4 → Fin D, onePointIntegral D G v₀ v₁ r α * pairTensor0 ℝ π13_24 D α) +
      (-1) / (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2)) *
        (∑ α : Fin 4 → Fin D, onePointIntegral D G v₀ v₁ r α * pairTensor0 ℝ π14_23 D α) := by
  rcases fin4_pairPartition0_ne with ⟨hne12, hne13, hne23⟩
  have hD' : 2 + Fintype.card (Fin 4) / 2 ≤ D := by simp; omega
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDm1 : (D : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hDp2 : (D : ℝ) + 2 ≠ 0 := by positivity
  have hden : ((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hDm1 hD0) hDp2
  have hloop_ne : ∀ (π₁ π₂ : PairPartition0 (Fin 4)), π₁ ≠ π₂ →
      loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val = 1 := by
    intro π₁ π₂ hne
    have hlt := pairBilinPoly0_natDegree_lt_of_ne hne
    rw [pairBilinPoly0_def, Polynomial.natDegree_X_pow, Fintype.card_fin] at hlt
    have hge : 1 ≤ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val := by
      classical
      rw [loopCount_eq_card]
      refine Finset.card_pos.mpr ⟨Quotient.mk'' (0 : Fin 4), ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun x _ ↦ ⟨π₁.apply_ne x, π₂.apply_ne x⟩⟩
    omega
  have hb_val : ∀ τ σ : PairPartition0 (Fin 4),
      evalPairBilin0Real (D : ℝ) τ σ = if τ = σ then (D : ℝ) ^ 2 else (D : ℝ) := fun τ σ ↦ by
    rw [evalPairBilin0Real_def]
    by_cases heq : τ = σ
    · subst heq
      rw [ite_eq_left rfl, loopCount_self τ.involutive, ← PairPartition0.pairCount_def]
      have h2 : 2 * τ.pairCount = Fintype.card (Fin 4) := τ.two_mul_pairCount
      rw [Fintype.card_fin] at h2
      rw [show τ.pairCount = 2 by omega]
    · rw [ite_eq_right heq, hloop_ne τ σ heq, pow_one]
  let v : PairPartition0 (Fin 4) → ℝ := fun σ ↦
    if σ = π12_34 then ((D : ℝ) + 1) / (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2))
    else (-1) / (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2))
  have hdual_eq : ∀ σ : PairPartition0 (Fin 4), onePointDualReal (Fin 4) D π12_34 σ = v σ :=
    onePointDualReal_eq_of_biorthogonal hD' π12_34 v fun τ ↦ by
      have hmem : τ ∈ ({π12_34, π13_24, π14_23} : Finset (PairPartition0 (Fin 4))) := by
        rw [← univ_pairPartition0_fin4]; exact Finset.mem_univ τ
      rw [univ_pairPartition0_fin4, Finset.sum_insert (by simp [hne12, hne13]),
        Finset.sum_pair hne23]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · simp only [hb_val, v, ↓reduceIte, hne12, hne13, hne12.symm, hne13.symm]
        calc (D : ℝ) ^ 2 * (((D : ℝ) + 1) / (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2))) +
              ((D : ℝ) * ((-1) / (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2))) +
                (D : ℝ) * ((-1) / (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2))))
            = ((D : ℝ) ^ 2 * ((D : ℝ) + 1) - 2 * (D : ℝ)) /
                (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2)) := by ring
          _ = (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2)) /
                (((D : ℝ) - 1) * (D : ℝ) * ((D : ℝ) + 2)) := by congr 1; ring
          _ = 1 := div_self hden
      · simp only [hb_val, v, ↓reduceIte, hne12.symm, hne23, hne13.symm]; ring
      · simp only [hb_val, v, ↓reduceIte, hne13.symm, hne23.symm, hne12.symm]; ring
  rw [onePointCoeff_def, univ_pairPartition0_fin4, Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_pair hne23]
  simp only [hdual_eq, v, ↓reduceIte, hne12.symm, hne13.symm]; ring

/-- Example 6 (`\label{ex1pta}`, `gft2.tex:550`): scalar graph-algebra lift $G_{\widehat{\{12\}}}$
for spin $|\alpha| = 2$. -/
theorem dualLiftEval0_fin2_eq {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (F : PairPartition0 (Fin 2) → W) :
    dualLiftEval0 (Fin 2) F pairPartition0Fin2 =
      (RatFunc.X : RatFunc ℚ)⁻¹ • F pairPartition0Fin2 := by
  have huniv : (Finset.univ : Finset (PairPartition0 (Fin 2))) = {pairPartition0Fin2} := by
    ext τ; simp [eq_pairPartition0Fin2 τ]
  rw [dualLiftEval0_def, huniv, Finset.sum_singleton, dualPartition0_fin2]

/-- Example 6 (`\label{ex1pta}`, `gft2.tex:551--552`): scalar graph-algebra lift
$G_{\widehat{\{12,34\}}}$ for spin $|\alpha| = 4$. -/
theorem dualLiftEval0_fin4_π12_34_eq {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (F : PairPartition0 (Fin 4) → W) :
    dualLiftEval0 (Fin 4) F π12_34 =
      (((RatFunc.X : RatFunc ℚ) + 1) /
          (((RatFunc.X : RatFunc ℚ) - 1) * (RatFunc.X : RatFunc ℚ) *
            ((RatFunc.X : RatFunc ℚ) + 2))) • F π12_34 +
      (((-1 : RatFunc ℚ) /
          (((RatFunc.X : RatFunc ℚ) - 1) * (RatFunc.X : RatFunc ℚ) *
            ((RatFunc.X : RatFunc ℚ) + 2))) • F π13_24 +
      ((-1 : RatFunc ℚ) /
          (((RatFunc.X : RatFunc ℚ) - 1) * (RatFunc.X : RatFunc ℚ) *
            ((RatFunc.X : RatFunc ℚ) + 2))) • F π14_23) := by
  rcases fin4_pairPartition0_ne with ⟨hne12, hne13, hne23⟩
  rw [dualLiftEval0_def, univ_pairPartition0_fin4, Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_pair hne23, dualPartition0_fin4_π12_34_self,
    dualPartition0_fin4_π12_34_π13_24, dualPartition0_fin4_π12_34_π14_23]

end Papers.arxiv_2504_05850
end
