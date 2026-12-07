module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01070.ExamplesCompositeMinimax
public import Papers.arxiv_2503_01070.ExamplesFractional
public import Papers.arxiv_2503_01070.StepsizeChoice1
public import Papers.arxiv_2503_01070.StepsizeChoice2

/-!
# End-to-End Convergence and Complexity Corollaries for Concrete Optimization Problems

Direct end-to-end bridges connecting the concrete composite, minimax, convex quadratically
constrained quadratic programming (QCQP), and fractional programming formulations of Section 3 to
the adaptive forward-backward-forward (AFBF) convergence and iteration-complexity theorems of
Section 4 (`arXiv:2503.01070v1`), proved under standard Lean axioms.

## Main declarations

- **Composite three-function minimization**:
  `afbf_compositeThreeTerms_convergence`, `afbf_compositeThreeTerms_holder_complexity`.
- **Nonlinear minimax and convex QCQP**:
  `afbf_minimaxCaseA_holder_complexity`, `afbf_minimaxCaseB_convergence`, `afbf_qcqp_convergence`.
- **Quadratic-over-linear and linear-fractional programming**:
  `afbf_quadFrac_convergence`, `afbf_linFrac_smul_left_convergence`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Section 3
  coupled with Section 4 and
  Section 6 (lines 1972–1973, $\mathcal{O}(\epsilon^{-2/\nu})$ rate when
  $\mu = 2\nu$).

## Formalization Notes

See `README.md#formalization-notes` for the repaired linear-fractional modulus used in
`afbf_linFrac_smul_left_convergence`.
-/

public section

namespace Papers.arxiv_2503_01070

open Filter MonotoneOperator Optimization Set Topology
open scoped InnerProductSpace

/-! ### Composite Three-Function Minimization Corollaries -/

section CompositeApplications
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [ProperSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- End-to-end Stepsize Choice 1 convergence for composite three-function minimization
$\min_{x \in D} f(x) + g(x) + (h_2(L x)).\mathrm{toReal}$ when $\nabla f$ is $(1, L_f)$-Hölder
(i.e. $L_f$-Lipschitz, $\mu = 2$): assuming a global minimizer exists on $D$, the AFBF iterates
$x_k$ and $p_k$ converge strongly to a global minimizer $\bar{x} \in D$ with $u_k \to 0$. -/
theorem afbf_compositeThreeTerms_convergence {D : Set H₁} (L : H₁ →L[ℝ] H₂)
    {h₂ : H₂ → EReal} {Lh₂ Lf Lg τ : ℝ} {f g : H₁ → ℝ} {gradF gradG : H₁ → H₁}
    (hh₂_bot : ∀ y, h₂ y ≠ ⊥) (hh₂_conv : Convex ℝ {q : H₂ × ℝ | h₂ q.1 ≤ q.2})
    (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤})
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh₂ * ‖y₁ - y₂‖)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : HasHolderGradOn 1 Lf f gradF Set.univ)
    (hg_conv : ConvexOn ℝ Set.univ g) (hLg_pos : 0 < Lg) (hg : TauCeti.HasLipschitzGrad Lg g gradG)
    (hLh₂ : 0 ≤ Lh₂) (hτ_pos : 0 < τ) (hτ : Lh₂ * ‖L‖ ≤ τ)
    (hmin_ex : ∃ xStar ∈ D, IsMinOn (fun x ↦ f x + g x + (h₂ (L x)).toReal) D xStar)
    {x₀ : H₁} (hx₀ : x₀ ∈ D) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 gradF gradG (compositeSubdiffOp D L h₂) Lg 1 τ 2 2
      (fun _ ↦ Lf ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) αMin αMax σ α γ x₀) :
    ∃ xBar ∈ D,
      IsMinOn (fun x ↦ f x + g x + (h₂ (L x)).toReal) D xBar ∧
      Tendsto (afbfIter gradF gradG (compositeSubdiffOp D L h₂) γ x₀) atTop (𝓝 xBar) ∧
      Tendsto (afbfPSeq gradF gradG (compositeSubdiffOp D L h₂) γ x₀) atTop (𝓝 xBar) ∧
      Tendsto (afbfResidualSeq gradF gradG (compositeSubdiffOp D L h₂) γ x₀) atTop (𝓝 0) := by
  have hStand : IsAFBFStandingSplitting gradF gradG (compositeSubdiffOp D L h₂) Lg 1 τ 2 2 2
      (fun _ ↦ Lf ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) := by
    simpa only [mul_one] using isAFBFStandingSplitting_compositeThreeTerms L hh₂_bot hh₂_conv
      hdom hlip ⟨x₀, hx₀⟩ hD_closed hD_conv hf_conv zero_lt_one hf hg_conv hLg_pos hg hLh₂
      hτ_pos hτ
  obtain ⟨xStar, hxStarD, hxStarMin⟩ := hmin_ex
  have hne : (zeroSet (threeOpSum gradF gradG (compositeSubdiffOp D L h₂))).Nonempty :=
    ⟨xStar, (mem_zeroSet_composite_iff_isMinOn L hh₂_bot hh₂_conv hdom hlip hD_conv hf_conv
      zero_lt_one hf hg_conv hg hLh₂).mpr ⟨hxStarD, hxStarMin⟩⟩
  have hx₀_dom : x₀ ∈ effectiveDomain (compositeSubdiffOp D L h₂) := by
    rwa [effectiveDomain_compositeSubdiffOp L hh₂_bot hh₂_conv hdom hlip hLh₂]
  obtain ⟨-, -, -, xBar, hxBarZero, hlimX, hlimP, hlimU⟩ :=
    afbfStepsize1_convergence hStand hne hx₀_dom hstep
  obtain ⟨hxBarD, hxBarMin⟩ := (mem_zeroSet_composite_iff_isMinOn L hh₂_bot hh₂_conv hdom hlip
    hD_conv hf_conv zero_lt_one hf hg_conv hg hLh₂).mp hxBarZero
  exact ⟨xBar, hxBarD, hxBarMin, hlimX, hlimP, hlimU⟩

/-- End-to-end Stepsize Choice 2 $\mathcal{O}(\epsilon^{-2/\nu})$ iteration complexity for
Hölder-smooth composite minimization ($\nu \in (0, 1)$, so $\mu = 2\nu \in (0, 2)$ and
$-4 / \mu = -2 / \nu$). -/
theorem afbf_compositeThreeTerms_holder_complexity {D : Set H₁} (L : H₁ →L[ℝ] H₂)
    {h₂ : H₂ → EReal} {Lh₂ ν Lf Lg τ : ℝ} {f g : H₁ → ℝ} {gradF gradG : H₁ → H₁}
    (hh₂_bot : ∀ y, h₂ y ≠ ⊥) (hh₂_conv : Convex ℝ {q : H₂ × ℝ | h₂ q.1 ≤ q.2})
    (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤})
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh₂ * ‖y₁ - y₂‖)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hf_conv : ConvexOn ℝ Set.univ f) (hν_pos : 0 < ν) (hν_lt : ν < 1)
    (hf : HasHolderGradOn ν Lf f gradF Set.univ)
    (hg_conv : ConvexOn ℝ Set.univ g) (hLg_pos : 0 < Lg) (hg : TauCeti.HasLipschitzGrad Lg g gradG)
    (hLh₂ : 0 ≤ Lh₂) (hτ_pos : 0 < τ) (hτ : Lh₂ * ‖L‖ ≤ τ)
    {xStar x₀ : H₁} (hxStarD : xStar ∈ D)
    (hxStarMin : IsMinOn (fun x ↦ f x + g x + (h₂ (L x)).toReal) D xStar) (hx₀ : x₀ ∈ D)
    {αMin αMax σ : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax) (hαMax : αMax < 1) (hσ : 0 < σ) :
    ∃ cScale : ℝ, 0 < cScale ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {α γ : ℕ → ℝ},
        IsStepsizeChoice2 gradF gradG (compositeSubdiffOp D L h₂) Lg 1 τ (2 * ν) 2 2
          (fun _ ↦ Lf ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) ε αMin αMax σ α γ x₀ →
        ∀ {K : ℕ}, 0 < K →
          ((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) *
              ‖x₀ - xStar‖ ^ 2 * ε ^ (-2 / ν) ≤ (K : ℝ) →
          ∃ k < K,
            afbfResidualSeq gradF gradG (compositeSubdiffOp D L h₂) γ x₀ k ∈
              threeOpSum gradF gradG (compositeSubdiffOp D L h₂)
                (afbfPSeq gradF gradG (compositeSubdiffOp D L h₂) γ x₀ k) ∧
            ‖afbfResidualSeq gradF gradG (compositeSubdiffOp D L h₂) γ x₀ k‖ ≤ ε := by
  have hStand := isAFBFStandingSplitting_compositeThreeTerms L hh₂_bot hh₂_conv hdom hlip
    ⟨x₀, hx₀⟩ hD_closed hD_conv hf_conv hν_pos hf hg_conv hLg_pos hg hLh₂ hτ_pos hτ
  have hxStarZero := (mem_zeroSet_composite_iff_isMinOn L hh₂_bot hh₂_conv hdom hlip hD_conv
    hf_conv hν_pos hf hg_conv hg hLh₂).mpr ⟨hxStarD, hxStarMin⟩
  have hx₀_dom : x₀ ∈ effectiveDomain (compositeSubdiffOp D L h₂) := by
    rwa [effectiveDomain_compositeSubdiffOp L hh₂_bot hh₂_conv hdom hlip hLh₂]
  obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, -, -, -, -, -, -, hcScale_pos, hcomp⟩ :=
    afbfStepsize2_iteration_complexity hStand (by linarith) hxStarZero hx₀_dom hαMin hαLe hαMax hσ
  refine ⟨stepsize2ScalingConst Lg τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ (2 * ν) 2 2 αMax,
    hcScale_pos, fun {ε} hε₀ hε₁ {α γ} hstep {K} hK hK_ge ↦ ?_⟩
  have hexp : (-4 : ℝ) / (2 * ν) = -2 / ν := by field_simp [hν_pos.ne']; ring
  exact ((hcomp hε₀ hε₁).2 hstep hK).2 (by rwa [hexp])

end CompositeApplications

/-! ### Nonlinear Minimax and Convex QCQP Corollaries -/

section MinimaxAndQCQPApplications

/-- End-to-end Stepsize Choice 2 $\mathcal{O}(\epsilon^{-2/\nu})$ iteration complexity for
single-constraint Hölder-coupled minimax problems ($\nu \in (0, 1)$, $\mu = 2\nu \in (0, 2)$) on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
theorem afbf_minimaxCaseA_holder_complexity {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₂ : EuclideanSpace ℝ (Fin n) → EReal}
    {Lt₂ ν Lg Lφ₁ Lψ₁ LB : ℝ} {g φ₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradG gradPhi1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ψ₁ gradPsi1 : ℝ → ℝ}
    (ht₂_bot : ∀ x, t₂ x ≠ ⊥)
    (ht₂_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t₂ q.1 ≤ q.2})
    (hdom : D ⊆ {x | t₂ x ≠ ⊤})
    (ht₂_lip : ∀ x₁ x₂, t₂ x₁ ≠ ⊤ → t₂ x₂ ≠ ⊤ →
      |(t₂ x₁).toReal - (t₂ x₂).toReal| ≤ Lt₂ * ‖x₁ - x₂‖)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hg_conv : ConvexOn ℝ Set.univ g) (hν_pos : 0 < ν) (hν_lt : ν < 1)
    (hg : HasHolderGradOn ν Lg g gradG Set.univ)
    (hφ₁_conv : ConvexOn ℝ Set.univ φ₁) (hφ₁_lip : TauCeti.HasLipschitzGrad Lφ₁ φ₁ gradPhi1)
    (hψ₁_conv : ConvexOn ℝ Set.univ ψ₁) (hψ₁_lip : TauCeti.HasLipschitzGrad Lψ₁ ψ₁ gradPsi1)
    (hLB_pos : 0 < LB) (hLB_ge : max Lφ₁ Lψ₁ ≤ LB) (hLt₂_pos : 0 < Lt₂)
    {zBar z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hzBar : zBar ∈ zeroSet (threeOpSum (minimaxCaseAOpA gradG g)
      (minimaxOpB gradPhi1 gradPsi1) (minimaxCaseAOpC D t₂)))
    (hz₀ : z₀.fst ∈ D ∧ 0 ≤ z₀.snd)
    {αMin αMax σ : ℝ} (hαMin : 0 < αMin) (hαLe : αMin ≤ αMax) (hαMax : αMax < 1) (hσ : 0 < σ) :
    ∃ cScale : ℝ, 0 < cScale ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {α γ : ℕ → ℝ},
        IsStepsizeChoice2 (minimaxCaseAOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
          (minimaxCaseAOpC D t₂) LB (Real.sqrt 2) (Real.sqrt 2 * Lt₂) (2 * ν) 2 (2 + 2 * ν)
          (fun z ↦ 4 * Lg ^ 2 * |z.snd| ^ 2) (fun z ↦ 2 * ‖gradG z.fst‖ ^ 2)
          (fun _ ↦ 4 * Lg ^ 2) ε αMin αMax σ α γ z₀ →
        ∀ {K : ℕ}, 0 < K →
          ((1 + Real.sqrt αMax) ^ 2 / (cScale ^ 2 * (1 - αMax))) *
              ‖z₀ - zBar‖ ^ 2 * ε ^ (-2 / ν) ≤ (K : ℝ) →
          ∃ k < K,
            afbfResidualSeq (minimaxCaseAOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
                (minimaxCaseAOpC D t₂) γ z₀ k ∈
              threeOpSum (minimaxCaseAOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
                (minimaxCaseAOpC D t₂)
                (afbfPSeq (minimaxCaseAOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
                  (minimaxCaseAOpC D t₂) γ z₀ k) ∧
            ‖afbfResidualSeq (minimaxCaseAOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
                (minimaxCaseAOpC D t₂) γ z₀ k‖ ≤ ε := by
  have hStand := isAFBFStandingSplitting_minimaxCaseA ht₂_bot ht₂_conv hdom ht₂_lip
    ⟨z₀.fst, hz₀.1⟩ hD_closed hD_conv hg_conv hν_pos hg hφ₁_conv hφ₁_lip hψ₁_conv hψ₁_lip
    hLB_pos hLB_ge hLt₂_pos
  have hz₀_dom : z₀ ∈ effectiveDomain (minimaxCaseAOpC D t₂) := by
    rwa [effectiveDomain_minimaxCaseAOpC ht₂_bot ht₂_conv hdom ht₂_lip hLt₂_pos.le]
  obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, -, -, -, -, -, -, hcScale_pos, hcomp⟩ :=
    afbfStepsize2_iteration_complexity hStand (by linarith) hzBar hz₀_dom hαMin hαLe hαMax hσ
  refine ⟨stepsize2ScalingConst LB (Real.sqrt 2 * Lt₂) αMin σ R₁ R₂ R₃ R₄ R₅ R₆
    (2 * ν) 2 (2 + 2 * ν) αMax, hcScale_pos, fun {ε} hε₀ hε₁ {α γ} hstep {K} hK hK_ge ↦ ?_⟩
  have hexp : (-4 : ℝ) / (2 * ν) = -2 / ν := by field_simp [hν_pos.ne']; ring
  exact ((hcomp hε₀ hε₁).2 hstep hK).2 (by rwa [hexp])

/-- End-to-end Stepsize Choice 1 strong convergence for multi-constraint minimax problems on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
theorem afbf_minimaxCaseB_convergence {n m mBar : ℕ} [NeZero m]
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₂ : EuclideanSpace ℝ (Fin n) → EReal}
    {Lt₂ Lφ₁ Lψ₁ LB : ℝ} {Lg : Fin m → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradPhi1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ψ₁ : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradPsi1 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (ht₂_bot : ∀ x, t₂ x ≠ ⊥)
    (ht₂_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t₂ q.1 ≤ q.2})
    (hdom : D ⊆ {x | t₂ x ≠ ⊤})
    (ht₂_lip : ∀ x₁ x₂, t₂ x₁ ≠ ⊤ → t₂ x₂ ≠ ⊤ →
      |(t₂ x₁).toReal - (t₂ x₂).toReal| ≤ Lt₂ * ‖x₁ - x₂‖)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hg_conv : ∀ i : Fin m, i.val < mBar → ConvexOn ℝ Set.univ (g i))
    (hg_aff : ∀ i : Fin m, mBar ≤ i.val →
      ∃ (l : EuclideanSpace ℝ (Fin n)) (r : ℝ), ∀ x, g i x = ⟪l, x⟫_ℝ - r)
    (hg_lip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (Lg i) (g i) (gradG i))
    (hφ₁_conv : ConvexOn ℝ Set.univ φ₁) (hφ₁_lip : TauCeti.HasLipschitzGrad Lφ₁ φ₁ gradPhi1)
    (hψ₁_conv : ConvexOn ℝ Set.univ ψ₁) (hψ₁_lip : TauCeti.HasLipschitzGrad Lψ₁ ψ₁ gradPsi1)
    (hLB_pos : 0 < LB) (hLB_ge : max Lφ₁ Lψ₁ ≤ LB) (hLt₂_pos : 0 < Lt₂)
    (hne : (zeroSet (threeOpSum (minimaxCaseBOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
      (minimaxCaseBOpC D t₂ m mBar))).Nonempty)
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz₀ : z₀.fst ∈ D ∧ z₀.snd ∈ partialNonnegOrthant m mBar)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 (minimaxCaseBOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
      (minimaxCaseBOpC D t₂ m mBar) LB (Real.sqrt 2) (Real.sqrt 2 * Lt₂) 4 4
      (fun z ↦ 2 * (minimaxCaseBRho gradG Lg z.fst z.snd + ∑ i : Fin m, ‖gradG i z.fst‖ ^ 2))
      (fun _ ↦ (5 / 2 : ℝ) * ∑ i : Fin m, Lg i ^ 2) (fun _ ↦ 0) αMin αMax σ α γ z₀) :
    ∃ zBar ∈ zeroSet (threeOpSum (minimaxCaseBOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
        (minimaxCaseBOpC D t₂ m mBar)),
      Tendsto (afbfIter (minimaxCaseBOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
        (minimaxCaseBOpC D t₂ m mBar) γ z₀) atTop (𝓝 zBar) ∧
      Tendsto (afbfPSeq (minimaxCaseBOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
        (minimaxCaseBOpC D t₂ m mBar) γ z₀) atTop (𝓝 zBar) ∧
      Tendsto (afbfResidualSeq (minimaxCaseBOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
        (minimaxCaseBOpC D t₂ m mBar) γ z₀) atTop (𝓝 0) := by
  have hStand := isAFBFStandingSplitting_minimaxCaseB (mBar := mBar) ht₂_bot ht₂_conv hdom ht₂_lip
    ⟨z₀.fst, hz₀.1⟩ hD_closed hD_conv hg_conv hg_aff hg_lip hφ₁_conv hφ₁_lip hψ₁_conv hψ₁_lip
    hLB_pos hLB_ge hLt₂_pos
  have hz₀_dom : z₀ ∈ effectiveDomain (minimaxCaseBOpC D t₂ m mBar) := by
    rwa [effectiveDomain_minimaxCaseBOpC ht₂_bot ht₂_conv hdom ht₂_lip hLt₂_pos.le]
  exact (afbfStepsize1_convergence hStand hne hz₀_dom hstep).2.2.2

/-- End-to-end Stepsize Choice 1 strong convergence for convex quadratically constrained quadratic
programming (QCQP): assuming a KKT zero exists, the primal-dual AFBF iterates converge strongly to
$\bar{z}$ whose primal component $\bar{z}_1$ is feasible and globally minimizes the quadratic
objective over the QCQP feasible set. -/
theorem afbf_qcqp_convergence {n m mBar : ℕ} [NeZero m]
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} {Q : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀.PosSemidef) (hQ : ∀ i : Fin m, (Q i).PosSemidef)
    (hQ_eq : ∀ i : Fin m, mBar ≤ i.val → Q i = 0)
    (b : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ)
    (l : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    {LB τ : ℝ} (hLB_pos : 0 < LB) (hLB_ge : ‖Q₀.toEuclideanLin.toContinuousLinearMap‖ ≤ LB)
    (hτ_pos : 0 < τ)
    (hne : (zeroSet (threeOpSum (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar))).Nonempty)
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz₀ : z₀.fst ∈ partialNonnegOrthant n n ∧ z₀.snd ∈ partialNonnegOrthant m mBar)
    {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar) LB 1 τ 4 4
      (fun z ↦ 2 * (minimaxCaseBRho (fun i ↦ qcqpGrad (Q i) (l i))
        (fun i ↦ ‖(Q i).toEuclideanLin.toContinuousLinearMap‖) z.fst z.snd +
          ∑ i : Fin m, ‖qcqpGrad (Q i) (l i) z.fst‖ ^ 2))
      (fun _ ↦ (5 / 2 : ℝ) * ∑ i : Fin m, ‖(Q i).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (fun _ ↦ 0) αMin αMax σ α γ z₀) :
    let F : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ j : Fin n, 0 ≤ x j) ∧
        (∀ i : Fin m, i.val < mBar → qcqpFun (Q i) (l i) (r i) x ≤ 0) ∧
        (∀ i : Fin m, mBar ≤ i.val → qcqpFun (Q i) (l i) (r i) x = 0)}
    ∃ zBar ∈ zeroSet (threeOpSum (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar)),
      zBar.fst ∈ F ∧ IsMinOn (fun x ↦ qcqpFun Q₀ b (-c₀) x) F zBar.fst ∧
      Tendsto (afbfIter (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar) γ z₀) atTop (𝓝 zBar) ∧
      Tendsto (afbfPSeq (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar) γ z₀) atTop (𝓝 zBar) ∧
      Tendsto (afbfResidualSeq (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar) γ z₀)
        atTop (𝓝 0) := by
  intro F
  have hStand := isAFBFStandingSplitting_qcqp hQ₀ hQ hQ_eq b l r hLB_pos hLB_ge hτ_pos
  have hz₀_dom : z₀ ∈ effectiveDomain (qcqpOpC n m mBar) := by
    rwa [effectiveDomain_qcqpOpC]
  obtain ⟨-, -, -, zBar, hzBar, hlimX, hlimP, hlimU⟩ :=
    afbfStepsize1_convergence hStand hne hz₀_dom hstep
  obtain ⟨hfeas, hmin⟩ := isMinOn_qcqp_of_mem_zeroSet hQ₀ hQ hQ_eq c₀ hzBar
  exact ⟨zBar, hzBar, hfeas, hmin, hlimX, hlimP, hlimU⟩

end MinimaxAndQCQPApplications

/-! ### Quadratic-Over-Linear and Linear-Fractional Programming Corollaries -/

section FractionalApplications
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- End-to-end Stepsize Choice 1 strong convergence for convex-over-linear quadratic fractional
programming $\min_{x \in \mathrm{fracHalfspace}(d)} \mathrm{quadFracObj}(Q, h, d, h_0, d_0, x)$:
assuming a global minimizer exists on $\mathrm{fracHalfspace}(d)$, the AFBF iterates $x_k$ and $p_k$
converge strongly to a global minimizer $\bar{x} \in \mathrm{fracHalfspace}(d)$. -/
theorem afbf_quadFrac_convergence {Q : H →L[ℝ] H} (hQ_sym : Q.IsSymmetric)
    (hQ_psd : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) (h d : H) (h₀ : ℝ) {d₀ LB τ : ℝ}
    (hd₀ : 0 < d₀) (hLB : 0 < LB) (hτ : 0 < τ)
    (hmin_ex : ∃ xStar ∈ fracHalfspace d, IsMinOn (quadFracObj Q h d h₀ d₀) (fracHalfspace d) xStar)
    {x₀ : H} (hx₀ : x₀ ∈ fracHalfspace d) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 (quadFracGrad Q h d h₀ d₀) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d)) LB 1 τ 4 6
      (quadFracModA Q h d h₀ d₀) (quadFracModB Q h d d₀) (quadFracModC Q d d₀)
      αMin αMax σ α γ x₀) :
    ∃ xBar ∈ fracHalfspace d,
      IsMinOn (quadFracObj Q h d h₀ d₀) (fracHalfspace d) xBar ∧
      Tendsto (afbfIter (quadFracGrad Q h d h₀ d₀) 0
        (VariationalAnalysis.convexNormalCone (fracHalfspace d)) γ x₀) atTop (𝓝 xBar) ∧
      Tendsto (afbfPSeq (quadFracGrad Q h d h₀ d₀) 0
        (VariationalAnalysis.convexNormalCone (fracHalfspace d)) γ x₀) atTop (𝓝 xBar) ∧
      Tendsto (afbfResidualSeq (quadFracGrad Q h d h₀ d₀) 0
        (VariationalAnalysis.convexNormalCone (fracHalfspace d)) γ x₀) atTop (𝓝 0) := by
  have hStand := isAFBFStandingSplitting_quadFrac hQ_sym hQ_psd h d h₀ hd₀ hLB hτ
  have hpc := isPseudoConvexWithGradOn_quadFracObj hQ_sym hQ_psd h d h₀ hd₀
  obtain ⟨xStar, hxStarD, hxStarMin⟩ := hmin_ex
  have hne : (zeroSet (threeOpSum (quadFracGrad Q h d h₀ d₀) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d)))).Nonempty :=
    ⟨xStar, (mem_zeroSet_threeOpSum_convexNormalCone_iff_isMinOn (convex_fracHalfspace d) hpc).mpr
      ⟨hxStarD, hxStarMin⟩⟩
  have hx₀_dom : x₀ ∈ effectiveDomain (VariationalAnalysis.convexNormalCone (fracHalfspace d)) := by
    rwa [effectiveDomain_convexNormalCone]
  obtain ⟨-, -, -, xBar, hxBarZero, hlimX, hlimP, hlimU⟩ :=
    afbfStepsize1_convergence hStand hne hx₀_dom hstep
  obtain ⟨hxBarD, hxBarMin⟩ :=
    (mem_zeroSet_threeOpSum_convexNormalCone_iff_isMinOn (convex_fracHalfspace d) hpc).mp hxBarZero
  exact ⟨xBar, hxBarD, hxBarMin, hlimX, hlimP, hlimU⟩

/-- End-to-end Stepsize Choice 1 strong convergence for pseudo-convex linear-plus-linear-fractional
programming ($r = \eta d$, $\eta \ge 0$) under the repaired modulus `linFracModA`. -/
theorem afbf_linFrac_smul_left_convergence {η : ℝ} (hη : 0 ≤ η) (h d : H) (h₀ : ℝ)
    {d₀ LB τ β : ℝ} (hd₀ : 0 < d₀) (hLB : 0 < LB) (hτ : 0 < τ) (hβ : 2 ≤ β)
    (hmin_ex : ∃ xStar ∈ fracHalfspace d,
      IsMinOn (linFracObj (η • d) h d h₀ d₀) (fracHalfspace d) xStar)
    {x₀ : H} (hx₀ : x₀ ∈ fracHalfspace d) {αMin αMax σ : ℝ} {α γ : ℕ → ℝ}
    (hstep : IsStepsizeChoice1 (linFracGrad (η • d) h d h₀ d₀) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d)) LB 1 τ 4 β
      (linFracModA h d h₀ d₀) (linFracModB h d d₀) (fun _ ↦ 0) αMin αMax σ α γ x₀) :
    ∃ xBar ∈ fracHalfspace d,
      IsMinOn (linFracObj (η • d) h d h₀ d₀) (fracHalfspace d) xBar ∧
      Tendsto (afbfIter (linFracGrad (η • d) h d h₀ d₀) 0
        (VariationalAnalysis.convexNormalCone (fracHalfspace d)) γ x₀) atTop (𝓝 xBar) ∧
      Tendsto (afbfPSeq (linFracGrad (η • d) h d h₀ d₀) 0
        (VariationalAnalysis.convexNormalCone (fracHalfspace d)) γ x₀) atTop (𝓝 xBar) ∧
      Tendsto (afbfResidualSeq (linFracGrad (η • d) h d h₀ d₀) 0
        (VariationalAnalysis.convexNormalCone (fracHalfspace d)) γ x₀) atTop (𝓝 0) := by
  have hStand := isAFBFStandingSplitting_linFrac_smul_left hη h d h₀ hd₀ hLB hτ hβ
  have hpc := isPseudoConvexWithGradOn_linFracObj_smul_left_halfspace hη h d h₀ hd₀
  obtain ⟨xStar, hxStarD, hxStarMin⟩ := hmin_ex
  have hne : (zeroSet (threeOpSum (linFracGrad (η • d) h d h₀ d₀) 0
      (VariationalAnalysis.convexNormalCone (fracHalfspace d)))).Nonempty :=
    ⟨xStar, (mem_zeroSet_threeOpSum_convexNormalCone_iff_isMinOn (convex_fracHalfspace d) hpc).mpr
      ⟨hxStarD, hxStarMin⟩⟩
  have hx₀_dom : x₀ ∈ effectiveDomain (VariationalAnalysis.convexNormalCone (fracHalfspace d)) := by
    rwa [effectiveDomain_convexNormalCone]
  obtain ⟨-, -, -, xBar, hxBarZero, hlimX, hlimP, hlimU⟩ :=
    afbfStepsize1_convergence hStand hne hx₀_dom hstep
  obtain ⟨hxBarD, hxBarMin⟩ :=
    (mem_zeroSet_threeOpSum_convexNormalCone_iff_isMinOn (convex_fracHalfspace d) hpc).mp hxBarZero
  exact ⟨xBar, hxBarD, hxBarMin, hlimX, hlimP, hlimU⟩

end FractionalApplications

end Papers.arxiv_2503_01070
