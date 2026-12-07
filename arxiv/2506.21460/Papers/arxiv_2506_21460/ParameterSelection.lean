module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21460.WildOptimismBound
public import Papers.arxiv_2506_21460.GeneralNoiseGuarantees

/-!
# Oracle and Wild-Risk Tuning Parameter Selection

This module formalizes, under standard Lean axioms, oracle tuning parameter selection and
wild-risk tuning parameter selection from Section 4.2
of Martin J. Wainwright, *"Wild refitting for black box prediction"* (`arXiv:2506.21460v2`):

1. **Oracle tuning parameter selection (`IsOracleTuningParam`)**: minimizing the true fixed-design
   population excess risk $\|\widehat{f}_\gamma - f^*\|_n^2$ over a candidate set $\Gamma$, with
   existence over finite candidate grids `Gammas : Finset Γ`.
2. **Wild-risk selection (`wildRiskEstimate`, `IsWildSelectedParam`)**: candidate-indexed pilot
   predictors $\widetilde{f}_\gamma$, finite-grid existence, deterministic oracle excess-risk
   comparison, and high-probability finite-grid guarantees both on `jointRademacherMeasure n` and on
   arbitrary probability spaces under `IsIndepSymmetricNoise μ w`.

## Main declarations

- Oracle and wild-risk tuning parameter selection (in `Papers.arxiv_2506_21460`):
  `IsOracleTuningParam`, `exists_isOracleTuningParam_finset`, `wildRiskEstimate`,
  `wildRiskEstimate_def`, `IsWildSelectedParam`, `exists_isWildSelectedParam_finset`,
  `popExcessRisk_le_wildRiskEstimate_sub_noise_add`, `popExcessRisk_wildSelected_le`,
  `popExcessRisk_wildSelected_le_oracle_add`, `measureReal_popExcessRisk_wildSelected_finset_le`,
  `measureReal_popExcessRisk_wildSelected_le_oracle_finset`,
  `measureReal_popExcessRisk_wildSelected_finset_le_of_isIndepSymmetricNoise`,
  `measureReal_popExcessRisk_wildSelected_le_oracle_finset_of_isIndepSymmetricNoise`,
  `measureReal_popExcessRisk_wildSelected_finset_le_clse_of_isIndepSymmetricNoise`,
  `measureReal_popExcessRisk_wildSelected_le_oracle_finset_clse_of_isIndepSymmetricNoise`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 4.2: oracle tuning parameter $\gamma^*$
    and wild-selected tuning parameter minimizing the wild risk surrogate over $\Gamma$.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2506_21460

/-! ### 1. Oracle and wild-selected tuning / smoothing parameter selection -/

/-- Oracle tuning parameter selection rule
$\gamma^* \in \arg\min_{\gamma \in \Gamma} \|\widehat{f}_\gamma - f^*\|_n^2$ minimizing the true
fixed-design population excess risk over a candidate set $\Gamma$. -/
def IsOracleTuningParam {X : Type*} {n : ℕ} {Γ : Type*} (x : Fin n → X) (Gammas : Set Γ)
    (fstar : X → ℝ) (fhat : Γ → (X → ℝ)) (γ_opt : Γ) : Prop :=
  γ_opt ∈ Gammas ∧
    ∀ γ ∈ Gammas, empNormSq x (fhat γ_opt - fstar) ≤ empNormSq x (fhat γ - fstar)

/-- Existence of an oracle tuning parameter $\gamma^* \in \mathrm{Gammas}$ over any non-empty
finite candidate grid `Gammas : Finset Γ`. -/
theorem exists_isOracleTuningParam_finset {X : Type*} {n : ℕ} {Γ : Type*} (x : Fin n → X)
    (Gammas : Finset Γ) (hGammas : Gammas.Nonempty) (fstar : X → ℝ) (fhat : Γ → (X → ℝ)) :
    ∃ γ_opt : Γ, IsOracleTuningParam x (Gammas : Set Γ) fstar fhat γ_opt := by
  obtain ⟨γ_opt, hmem, hmin⟩ :=
    Gammas.exists_min_image (fun γ ↦ empNormSq x (fhat γ - fstar)) hGammas
  exact ⟨γ_opt, hmem, fun γ hγ ↦ hmin γ hγ⟩

/-- Data-driven wild refitting risk estimate
$\frac{1}{n} \sum_{i=1}^n (y_i - \widehat{f}(x_i))^2 +
2 \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}})$ constructed by substituting the wild
optimism surrogate into the optimism decomposition of squared-error risk. -/
noncomputable def wildRiskEstimate {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - fhat (x i)) ^ 2 +
    2 * wildOptimism x y fhat ftil fwild ε

/-- Definitional expansion of `wildRiskEstimate`. -/
theorem wildRiskEstimate_def {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) :
    wildRiskEstimate x y fhat ftil fwild ε =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - fhat (x i)) ^ 2 +
        2 * wildOptimism x y fhat ftil fwild ε := by
  unfold wildRiskEstimate
  rfl

/-- Wild refitting tuning parameter selection rule
$\widehat{\gamma}_{\mathrm{wild}} \in \arg\min_{\gamma \in \Gamma}
\mathrm{wildRiskEstimate}(\widehat{f}_\gamma)$ with candidate-indexed pilot predictors
$\widetilde{f}_\gamma$ (covering self-recentering $\widetilde{f}_\gamma = \widehat{f}_\gamma$). -/
def IsWildSelectedParam {X : Type*} {n : ℕ} {Γ : Type*} (x : Fin n → X) (Gammas : Set Γ)
    (y : Fin n → ℝ) (fhat ftil fwild : Γ → (X → ℝ)) (ε : Fin n → Bool) (γ_wild : Γ) : Prop :=
  γ_wild ∈ Gammas ∧
    ∀ γ ∈ Gammas,
      wildRiskEstimate x y (fhat γ_wild) (ftil γ_wild) (fwild γ_wild) ε ≤
        wildRiskEstimate x y (fhat γ) (ftil γ) (fwild γ) ε

/-- Existence of a wild-selected tuning parameter $\widehat{\gamma}_{\mathrm{wild}} \in
\mathrm{Gammas}$ over any non-empty finite candidate grid `Gammas : Finset Γ`. -/
theorem exists_isWildSelectedParam_finset {X : Type*} {n : ℕ} {Γ : Type*} (x : Fin n → X)
    (Gammas : Finset Γ) (hGammas : Gammas.Nonempty) (y : Fin n → ℝ)
    (fhat ftil fwild : Γ → (X → ℝ)) (ε : Fin n → Bool) :
    ∃ γ_wild : Γ, IsWildSelectedParam x (Gammas : Set Γ) y fhat ftil fwild ε γ_wild := by
  obtain ⟨γ_wild, hmem, hmin⟩ :=
    Gammas.exists_min_image (fun γ ↦ wildRiskEstimate x y (fhat γ) (ftil γ) (fwild γ) ε) hGammas
  exact ⟨γ_wild, hmem, fun γ hγ ↦ hmin γ hγ⟩

/-- Identity relating the wild risk estimate centered by the empirical noise norm $\|w\|_n^2$ to
population excess risk plus twice the optimism discrepancy. -/
theorem wildRiskEstimate_sub_vecEmpNormSq_eq {X : Type*} {n : ℕ} (x : Fin n → X)
    (fstar : X → ℝ) (w : Fin n → ℝ) (g ftil gwild : X → ℝ) (ε : Fin n → Bool) :
    wildRiskEstimate x (fun i ↦ fstar (x i) + w i) g ftil gwild ε - vecEmpNormSq w =
      popExcessRisk x fstar g +
        2 * (wildOptimism x (fun i ↦ fstar (x i) + w i) g ftil gwild ε -
          trueOptimism x w fstar g) := by
  have hemp :
      empExcessRisk x (fun i ↦ fstar (x i) + w i) fstar g =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (fstar (x i) + w i - g (x i)) ^ 2) - vecEmpNormSq w := by
    change (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((fstar (x i) + w i - g (x i)) ^ 2 - (fstar (x i) + w i - fstar (x i)) ^ 2) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (fstar (x i) + w i - g (x i)) ^ 2) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, (w i) ^ 2
    rw [Finset.sum_sub_distrib, mul_sub]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hpop := popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism x fstar g w
  rw [wildRiskEstimate_def]
  linarith

/-- Whenever the true optimism of $\widehat{f}_\gamma$ is bounded above by its wild optimism plus a
remainder $\Delta$, the fixed-design population excess risk
$\overline{\mathcal{E}}(\widehat{f}_\gamma) = \|\widehat{f}_\gamma - f^*\|_n^2$ satisfies
$\overline{\mathcal{E}}(\widehat{f}_\gamma) \le
\mathrm{wildRiskEstimate}(\widehat{f}_\gamma) - \|w\|_n^2 + 2 \Delta$. -/
theorem popExcessRisk_le_wildRiskEstimate_sub_noise_add {X : Type*} {n : ℕ} {Γ : Type*}
    (x : Fin n → X) (fstar : X → ℝ) (w : Fin n → ℝ) (fhat ftil fwild : Γ → (X → ℝ))
    (ε : Fin n → Bool) (γ : Γ) {Δ : ℝ}
    (hopt : trueOptimism x w fstar (fhat γ) ≤
      wildOptimism x (fun i ↦ fstar (x i) + w i) (fhat γ) (ftil γ) (fwild γ) ε + Δ) :
    popExcessRisk x fstar (fhat γ) ≤
      wildRiskEstimate x (fun i ↦ fstar (x i) + w i) (fhat γ) (ftil γ) (fwild γ) ε -
        vecEmpNormSq w + 2 * Δ := by
  rw [wildRiskEstimate_sub_vecEmpNormSq_eq]
  linarith

/-- Deterministic excess-risk comparison for a wild-selected tuning parameter: if
$\widehat{\gamma}_{\mathrm{wild}}$ minimizes `wildRiskEstimate` over $\Gamma$ and its true optimism
is upper-bounded by its wild optimism plus $\Delta$, then for every candidate $\gamma \in \Gamma$,
$\overline{\mathcal{E}}(\widehat{f}_{\widehat{\gamma}_{\mathrm{wild}}}) \le
\mathrm{wildRiskEstimate}(\widehat{f}_\gamma) - \|w\|_n^2 + 2 \Delta$. -/
theorem popExcessRisk_wildSelected_le {X : Type*} {n : ℕ} {Γ : Type*}
    (x : Fin n → X) (Gammas : Set Γ) (fstar : X → ℝ) (w : Fin n → ℝ)
    (fhat ftil fwild : Γ → (X → ℝ)) (ε : Fin n → Bool) {γ_wild : Γ} {Δ : ℝ}
    (hsel : IsWildSelectedParam x Gammas (fun i ↦ fstar (x i) + w i) fhat ftil fwild ε γ_wild)
    (hopt : trueOptimism x w fstar (fhat γ_wild) ≤
      wildOptimism x (fun i ↦ fstar (x i) + w i) (fhat γ_wild) (ftil γ_wild) (fwild γ_wild) ε +
        Δ)
    {γ : Γ} (hγ : γ ∈ Gammas) :
    popExcessRisk x fstar (fhat γ_wild) ≤
      wildRiskEstimate x (fun i ↦ fstar (x i) + w i) (fhat γ) (ftil γ) (fwild γ) ε -
        vecEmpNormSq w + 2 * Δ := by
  have h1 := popExcessRisk_le_wildRiskEstimate_sub_noise_add x fstar w fhat ftil fwild ε
    γ_wild hopt
  have h2 := hsel.2 γ hγ
  linarith

/-- Direct oracle MSE comparison for a wild-selected tuning parameter: if $\gamma^*$ satisfies
`IsOracleTuningParam` on $\Gamma$ and $\widehat{\gamma}_{\mathrm{wild}}$ satisfies
`IsWildSelectedParam` on $\Gamma$, then
$\overline{\mathcal{E}}(\widehat{f}_{\widehat{\gamma}_{\mathrm{wild}}}) \le
\overline{\mathcal{E}}(\widehat{f}_{\gamma^*}) +
2 (\mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}_{\gamma^*}) -
\mathrm{Opt}^\star(\widehat{f}_{\gamma^*})) + 2 \Delta$, where
$\overline{\mathcal{E}}(\widehat{f}_{\gamma^*}) = \min_{\gamma \in \Gamma} \|\widehat{f}_\gamma -
f^*\|_n^2$. -/
theorem popExcessRisk_wildSelected_le_oracle_add {X : Type*} {n : ℕ} {Γ : Type*}
    (x : Fin n → X) (Gammas : Set Γ) (fstar : X → ℝ) (w : Fin n → ℝ)
    (fhat ftil fwild : Γ → (X → ℝ)) (ε : Fin n → Bool) {γ_opt γ_wild : Γ} {Δ : ℝ}
    (horacle : IsOracleTuningParam x Gammas fstar fhat γ_opt)
    (hsel : IsWildSelectedParam x Gammas (fun i ↦ fstar (x i) + w i) fhat ftil fwild ε γ_wild)
    (hopt : trueOptimism x w fstar (fhat γ_wild) ≤
      wildOptimism x (fun i ↦ fstar (x i) + w i) (fhat γ_wild) (ftil γ_wild) (fwild γ_wild) ε +
        Δ) :
    popExcessRisk x fstar (fhat γ_wild) ≤
      popExcessRisk x fstar (fhat γ_opt) +
        2 * (wildOptimism x (fun i ↦ fstar (x i) + w i) (fhat γ_opt) (ftil γ_opt) (fwild γ_opt) ε -
          trueOptimism x w fstar (fhat γ_opt)) +
        2 * Δ ∧
    ∀ γ ∈ Gammas, popExcessRisk x fstar (fhat γ_opt) ≤ popExcessRisk x fstar (fhat γ) := by
  refine ⟨?_, horacle.2⟩
  have h1 := popExcessRisk_wildSelected_le x Gammas fstar w fhat ftil fwild ε hsel hopt horacle.1
  rw [wildRiskEstimate_sub_vecEmpNormSq_eq] at h1
  linarith

private lemma measureReal_biInter_ge_of_compl_subset {Ω Γ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset Γ) (G Bad : Γ → Set Ω) {p : ℝ}
    (hsub : ∀ γ ∈ s, (G γ)ᶜ ⊆ Bad γ) (hBad : ∀ γ ∈ s, μ.real (Bad γ) ≤ p) :
    1 - (s.card : ℝ) * p ≤ μ.real (⋂ γ ∈ s, G γ) := by
  classical
  have hunion_le : μ.real (⋃ γ ∈ s, Bad γ) ≤ (s.card : ℝ) * p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hset : (⋃ γ ∈ insert a s, Bad γ) = Bad a ∪ ⋃ γ ∈ s, Bad γ := by
        ext ω
        simp
      have ha_le : μ.real (Bad a) ≤ p := hBad a (Finset.mem_insert_self a s)
      have hs_le : μ.real (⋃ γ ∈ s, Bad γ) ≤ (s.card : ℝ) * p :=
        ih (fun γ hγ ↦ hsub γ (Finset.mem_insert_of_mem hγ))
          (fun γ hγ ↦ hBad γ (Finset.mem_insert_of_mem hγ))
      rw [hset, Finset.card_insert_of_notMem ha]
      push_cast
      calc
        μ.real (Bad a ∪ ⋃ γ ∈ s, Bad γ)
            ≤ μ.real (Bad a) + μ.real (⋃ γ ∈ s, Bad γ) := measureReal_union_le _ _
        _ ≤ p + (s.card : ℝ) * p := add_le_add ha_le hs_le
        _ = ((s.card : ℝ) + 1) * p := by ring
  refine one_sub_le_measureReal_of_compl_subset ?_ hunion_le
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hω
  rcases hω with ⟨γ, hγ, hnot⟩
  exact Set.mem_biUnion hγ (hsub γ hγ hnot)

/-- High-probability excess-risk guarantee for wild tuning parameter selection over a finite
candidate grid `Gammas : Finset Γ` on `jointRademacherMeasure n` with candidate-dependent pilots
$\widetilde{f}_\gamma$. -/
theorem measureReal_popExcessRisk_wildSelected_finset_le {X : Type*} {n : ℕ} {Γ : Type*}
    (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ)) (wMag : Fin n → ℝ)
    (fstar : X → ℝ) (fproj : Γ → (X → ℝ))
    (fhat ftil : Γ → RademacherVec n → (X → ℝ))
    (fwild : Γ → RademacherVec n → RademacherVec n → (X → ℝ))
    (ρ : Γ → RademacherVec n → RademacherVec n → ℝ)
    (r : Γ → ℝ) (γ_wild : RademacherVec n → RademacherVec n → Γ)
    (hfproj : ∀ γ ∈ Gammas, fproj γ ∈ F γ)
    (hfhat : ∀ γ ∈ Gammas, ∀ εw, fhat γ εw ∈ F γ)
    (hshift : ∀ γ ∈ Gammas, ∀ εw, empNorm x (fhat γ εw - fproj γ) ≤ r γ)
    (hρ : ∀ γ ∈ Gammas, ∀ εw ε, 0 < ρ γ εw ε)
    (hwild : ∀ γ ∈ Gammas, ∀ εw ε, IsConstrainedLeastSquaresEst x (F γ)
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
        (fhat γ εw) (ftil γ εw) (ρ γ εw ε) ε)
      (fwild γ εw ε))
    (hnorm_wild : ∀ γ ∈ Gammas, ∀ εw ε, 2 * r γ ≤ empNorm x (fwild γ εw ε - fhat γ εw))
    (hsel : ∀ εw ε, IsWildSelectedParam x (Gammas : Set Γ)
      (fun i ↦ fstar (x i) + signedNoise wMag εw i)
      (fun γ ↦ fhat γ εw) (fun γ ↦ ftil γ εw) (fun γ ↦ fwild γ εw ε) ε (γ_wild εw ε))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | ∀ γ ∈ Gammas,
          popExcessRisk x fstar (fhat (γ_wild ω.1 ω.2) ω.1) ≤
            wildRiskEstimate x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
              (fhat γ ω.1) (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 -
              vecEmpNormSq (signedNoise wMag ω.1) +
              2 * (probDeviationTerm x (signedNoise wMag ω.1) fstar
                    (fproj (γ_wild ω.1 ω.2)) (r (γ_wild ω.1 ω.2)) t +
                  pilotError x (F (γ_wild ω.1 ω.2)) fstar
                    (fhat (γ_wild ω.1 ω.2) ω.1) (ftil (γ_wild ω.1 ω.2) ω.1) ω.2
                    (2 * r (γ_wild ω.1 ω.2)))} := by
  let G : Γ → Set (RademacherVec n × RademacherVec n) := fun γ ↦
    {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat γ ω.1) ≤
      wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
        (fhat γ ω.1) (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 +
        (probDeviationTerm x (signedNoise wMag ω.1) fstar (fproj γ) (r γ) t +
          pilotError x (F γ) fstar (fhat γ ω.1) (ftil γ ω.1) ω.2 (2 * r γ))}
  have hG_compl : ∀ γ ∈ Gammas,
      (jointRademacherMeasure n).real (G γ)ᶜ ≤ 4 * Real.exp (-(t ^ 2)) := fun γ hγ ↦ by
    refine (measureReal_compl_le_iff (μ := jointRademacherMeasure n)
      (Set.toFinite (G γ)).measurableSet).mpr ?_
    exact measureReal_trueOptimism_le_wildOptimism_add x (F γ) wMag fstar (hfproj γ hγ)
      (fhat γ) (ftil γ) (fwild γ) (ρ γ) (hfhat γ hγ) (hshift γ hγ) (hρ γ hγ)
      (hwild γ hγ) (hnorm_wild γ hγ) ht
  have hinter := measureReal_biInter_ge_of_compl_subset Gammas G (fun γ ↦ (G γ)ᶜ)
    (fun _ _ _ h ↦ h) hG_compl
  have hrew : 1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) =
      1 - (Gammas.card : ℝ) * (4 * Real.exp (-(t ^ 2))) := by ring
  rw [hrew]
  refine hinter.trans (measureReal_mono ?_)
  intro ω hω γ hγ
  have hsel_ω := hsel ω.1 ω.2
  have hopt_ω : ω ∈ G (γ_wild ω.1 ω.2) :=
    Set.mem_iInter₂.mp hω (γ_wild ω.1 ω.2) hsel_ω.1
  exact popExcessRisk_wildSelected_le x (Gammas : Set Γ) fstar (signedNoise wMag ω.1)
    (fun γ' ↦ fhat γ' ω.1) (fun γ' ↦ ftil γ' ω.1) (fun γ' ↦ fwild γ' ω.1 ω.2) ω.2
    hsel_ω hopt_ω hγ

/-- High-probability excess-risk comparison between the wild-selected tuning parameter
$\widehat{\gamma}_{\mathrm{wild}}$ and an oracle tuning parameter $\gamma^*$ over a finite grid
`Gammas : Finset Γ` on `jointRademacherMeasure n`. -/
theorem measureReal_popExcessRisk_wildSelected_le_oracle_finset {X : Type*} {n : ℕ} {Γ : Type*}
    (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ)) (wMag : Fin n → ℝ)
    (fstar : X → ℝ) (fproj : Γ → (X → ℝ))
    (fhat ftil : Γ → RademacherVec n → (X → ℝ))
    (fwild : Γ → RademacherVec n → RademacherVec n → (X → ℝ))
    (ρ : Γ → RademacherVec n → RademacherVec n → ℝ)
    (r : Γ → ℝ) (γ_opt : RademacherVec n → Γ) (γ_wild : RademacherVec n → RademacherVec n → Γ)
    (hfproj : ∀ γ ∈ Gammas, fproj γ ∈ F γ)
    (hfhat : ∀ γ ∈ Gammas, ∀ εw, fhat γ εw ∈ F γ)
    (hshift : ∀ γ ∈ Gammas, ∀ εw, empNorm x (fhat γ εw - fproj γ) ≤ r γ)
    (hρ : ∀ γ ∈ Gammas, ∀ εw ε, 0 < ρ γ εw ε)
    (hwild : ∀ γ ∈ Gammas, ∀ εw ε, IsConstrainedLeastSquaresEst x (F γ)
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
        (fhat γ εw) (ftil γ εw) (ρ γ εw ε) ε)
      (fwild γ εw ε))
    (hnorm_wild : ∀ γ ∈ Gammas, ∀ εw ε, 2 * r γ ≤ empNorm x (fwild γ εw ε - fhat γ εw))
    (horacle : ∀ εw, IsOracleTuningParam x (Gammas : Set Γ) fstar (fun γ ↦ fhat γ εw) (γ_opt εw))
    (hsel : ∀ εw ε, IsWildSelectedParam x (Gammas : Set Γ)
      (fun i ↦ fstar (x i) + signedNoise wMag εw i)
      (fun γ ↦ fhat γ εw) (fun γ ↦ ftil γ εw) (fun γ ↦ fwild γ εw ε) ε (γ_wild εw ε))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | popExcessRisk x fstar (fhat (γ_wild ω.1 ω.2) ω.1) ≤
          popExcessRisk x fstar (fhat (γ_opt ω.1) ω.1) +
            2 * (wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                  (fhat (γ_opt ω.1) ω.1) (ftil (γ_opt ω.1) ω.1)
                  (fwild (γ_opt ω.1) ω.1 ω.2) ω.2 -
                trueOptimism x (signedNoise wMag ω.1) fstar (fhat (γ_opt ω.1) ω.1)) +
            2 * (probDeviationTerm x (signedNoise wMag ω.1) fstar
                  (fproj (γ_wild ω.1 ω.2)) (r (γ_wild ω.1 ω.2)) t +
                pilotError x (F (γ_wild ω.1 ω.2)) fstar
                  (fhat (γ_wild ω.1 ω.2) ω.1) (ftil (γ_wild ω.1 ω.2) ω.1) ω.2
                  (2 * r (γ_wild ω.1 ω.2)))} := by
  refine (measureReal_popExcessRisk_wildSelected_finset_le x Gammas F wMag fstar fproj fhat ftil
    fwild ρ r γ_wild hfproj hfhat hshift hρ hwild hnorm_wild hsel ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 := hω (γ_opt ω.1) (horacle ω.1).1
  rw [wildRiskEstimate_sub_vecEmpNormSq_eq] at h1
  linarith

private lemma measurableSet_lt_prod_rademacher' {n : ℕ}
    {φ ψ : (Fin n → ℝ) → RademacherVec n → ℝ}
    (hφ : ∀ ε, Measurable (fun u ↦ φ u ε)) (hψ : ∀ ε, Measurable (fun u ↦ ψ u ε)) :
    MeasurableSet {p : (Fin n → ℝ) × RademacherVec n | φ p.1 p.2 < ψ p.1 p.2} := by
  have heq : {p : (Fin n → ℝ) × RademacherVec n | φ p.1 p.2 < ψ p.1 p.2} =
      ⋃ ε : RademacherVec n,
        {u : Fin n → ℝ | φ u ε < ψ u ε} ×ˢ ({ε} : Set (RademacherVec n)) := by
    ext ⟨u, ε⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun ε ↦
    (measurableSet_lt (hφ ε) (hψ ε)).prod (measurableSet_singleton ε)

private lemma exists_badEvent_wildOpt_of_meas
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (M : (Fin n → ℝ) → (X → ℝ))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (ftil : Ω → (X → ℝ)) (fwild : Ω → RademacherVec n → (X → ℝ))
    (ρ : Ω → RademacherVec n → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hg₀_mem : ∀ u : Fin n → ℝ, M (fun i ↦ fstar (x i) + u i) ∈ F)
    (hg_meas_eval : ∀ i : Fin n,
      Measurable (fun u : Fin n → ℝ ↦
        (if empNorm x (M (fun j ↦ fstar (x j) + u j) - fproj) ≤ r then
          M (fun j ↦ fstar (x j) + u j)
        else fproj) (x i)))
    (hmeas_ideal : ∀ ε : RademacherVec n,
      Measurable (fun u : Fin n → ℝ ↦
        idealWildComplexity x F u
          (if empNorm x (M (fun j ↦ fstar (x j) + u j) - fproj) ≤ r then
            M (fun j ↦ fstar (x j) + u j)
          else fproj)
          ε (2 * r))) :
    ∃ Bad : Set (Ω × RademacherVec n),
      (μ.prod (rademacherMeasure n)).real Bad ≤ 4 * Real.exp (-(t ^ 2)) ∧
      {ω : Ω × RademacherVec n |
        let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
        (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
          IsConstrainedLeastSquaresEst x F
            (wildResponse x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1) (ρ ω.1 ω.2) ω.2)
            (fwild ω.1 ω.2) ∧
          2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
        trueOptimism x (w ω.1) fstar fhat ≤
          wildOptimism x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
            (probDeviationTerm x (w ω.1) fstar fproj r t +
              pilotError x F fstar fhat (ftil ω.1) ω.2 (2 * r))}ᶜ ⊆ Bad := by
  classical
  let g₀ : (Fin n → ℝ) → (X → ℝ) := fun u ↦ M (fun i ↦ fstar (x i) + u i)
  let g : (Fin n → ℝ) → (X → ℝ) := fun u ↦
    if empNorm x (g₀ u - fproj) ≤ r then g₀ u else fproj
  have hg : ∀ u, g u ∈ F := fun u ↦ by
    dsimp [g]; split_ifs
    · exact hg₀_mem u
    · exact hfproj
  have hshift_g : ∀ u, empNorm x (g u - fproj) ≤ r := fun u ↦ by
    dsimp [g]; split_ifs with h
    · exact h
    · rw [sub_self, empNorm_zero]; exact hr
  have hmeas_opt : Measurable (fun u : Fin n → ℝ ↦ trueOptimism x u fstar (g u)) := by
    change Measurable (fun u : Fin n → ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, u i * (g u (x i) - fstar (x i)))
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
    exact (measurable_pi_apply i).mul ((hg_meas_eval i).sub measurable_const)
  let B : Set ((Fin n → ℝ) × RademacherVec n) :=
    {p | idealWildComplexity x F p.1 (g p.1) p.2 (2 * r) +
        probDeviationTerm x p.1 fstar fproj r t <
      trueOptimism x p.1 fstar (g p.1)}
  have hB : MeasurableSet B :=
    measurableSet_lt_prod_rademacher'
      (fun ε ↦ (hmeas_ideal ε).add (continuous_probDeviationTerm x fstar fproj r t).measurable)
      (fun _ ↦ hmeas_opt)
  refine ⟨{ω | (w ω.1, ω.2) ∈ B}, ?_, ?_⟩
  · refine measureReal_prod_rademacher_le_of_isIndepSymmetricNoise hw hB fun wMag ↦ ?_
    let S : Set (RademacherVec n × RademacherVec n) :=
      {ω | trueOptimism x (signedNoise wMag ω.1) fstar (g (signedNoise wMag ω.1)) ≤
        idealWildComplexity x F (signedNoise wMag ω.1) (g (signedNoise wMag ω.1)) ω.2 (2 * r) +
          probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t}
    have hset :
        {ω : RademacherVec n × RademacherVec n |
          ((fun i ↦ ProbabilityTheory.rademacherSign (ω.1 i) * wMag i), ω.2) ∈ B} = Sᶜ := by
      ext ω
      change (signedNoise wMag ω.1, ω.2) ∈ B ↔ ω ∈ Sᶜ
      simp [S, B]
    rw [hset, measureReal_compl_le_iff (Set.toFinite S).measurableSet]
    exact measureReal_trueOptimism_le_idealWildComplexity_add x F wMag fstar hfproj
      (fun εw ↦ g (signedNoise wMag εw)) (fun εw ↦ hg _) (fun εw ↦ hshift_g _) ht
  · intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
    rcases not_imp.mp hω with ⟨⟨hshift_ω, hρ_ω, hwild_ω, hnorm_ω⟩, hnot_le⟩
    have hgt := lt_of_not_ge hnot_le
    have hg_eq : g (w ω.1) = g₀ (w ω.1) := by
      dsimp [g, g₀]
      simp only [hshift_ω, ↓reduceIte]
    have hlem4 := idealWildComplexity_two_mul_le_wildOptimism_add_pilotError x F fstar
      (g₀ (w ω.1)) (ftil ω.1) (fwild ω.1 ω.2) (w ω.1) (ρ ω.1 ω.2) ω.2
      (hg₀_mem (w ω.1)) hρ_ω hwild_ω hr hnorm_ω
    change idealWildComplexity x F (w ω.1) (g (w ω.1)) ω.2 (2 * r) +
        probDeviationTerm x (w ω.1) fstar fproj r t <
      trueOptimism x (w ω.1) fstar (g (w ω.1))
    rw [hg_eq]
    linarith

private lemma measurable_comp_shift' {X : Type*} {n : ℕ} (x : Fin n → X)
    {M : (Fin n → ℝ) → (X → ℝ)}
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    (fstar : X → ℝ) (i : Fin n) :
    Measurable (fun u : Fin n → ℝ ↦ M (fun j ↦ fstar (x j) + u j) (x i)) :=
  (hM_meas i).comp (measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j))

private lemma measurable_empNorm_sub' {X : Type*} {n : ℕ} (x : Fin n → X)
    {g : (Fin n → ℝ) → (X → ℝ)} (hg_meas : ∀ i : Fin n, Measurable (fun u ↦ g u (x i)))
    (fproj : X → ℝ) :
    Measurable (fun u : Fin n → ℝ ↦ empNorm x (g u - fproj)) := by
  change Measurable (fun u : Fin n → ℝ ↦
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (g u (x i) - fproj (x i)) ^ 2))
  refine Measurable.sqrt (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _)
  exact ((hg_meas i).sub measurable_const).pow_const 2

private lemma exists_badEvent_wildOpt_of_isCompact
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ))
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    (M : (Fin n → ℝ) → (X → ℝ)) (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (ftil : Ω → (X → ℝ)) (fwild : Ω → RademacherVec n → (X → ℝ))
    (ρ : Ω → RademacherVec n → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∃ Bad : Set (Ω × RademacherVec n),
      (μ.prod (rademacherMeasure n)).real Bad ≤ 4 * Real.exp (-(t ^ 2)) ∧
      {ω : Ω × RademacherVec n |
        let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
        (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
          IsConstrainedLeastSquaresEst x F
            (wildResponse x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1) (ρ ω.1 ω.2) ω.2)
            (fwild ω.1 ω.2) ∧
          2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
        trueOptimism x (w ω.1) fstar fhat ≤
          wildOptimism x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
            (probDeviationTerm x (w ω.1) fstar fproj r t +
              pilotError x F fstar fhat (ftil ω.1) ω.2 (2 * r))}ᶜ ⊆ Bad := by
  classical
  let g₀ : (Fin n → ℝ) → (X → ℝ) := fun u ↦ M (fun i ↦ fstar (x i) + u i)
  let g : (Fin n → ℝ) → (X → ℝ) := fun u ↦
    if empNorm x (g₀ u - fproj) ≤ r then g₀ u else fproj
  have hg_mem : ∀ u, g u ∈ F := fun u ↦ by
    dsimp [g]; split_ifs
    · exact hM_mem _
    · exact hfproj
  have hg₀_meas : ∀ i : Fin n, Measurable (fun u : Fin n → ℝ ↦ g₀ u (x i)) :=
    fun i ↦ measurable_comp_shift' x hM_meas fstar i
  have hrhat_meas : Measurable (fun u : Fin n → ℝ ↦ empNorm x (g₀ u - fproj)) :=
    measurable_empNorm_sub' x hg₀_meas fproj
  have hg_meas_eval : ∀ i : Fin n, Measurable (fun u : Fin n → ℝ ↦ g u (x i)) := fun i ↦ by
    have heq : (fun u : Fin n → ℝ ↦ g u (x i)) =
        fun u ↦ if empNorm x (g₀ u - fproj) ≤ r then g₀ u (x i) else fproj (x i) := by
      ext u; dsimp [g]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_le hrhat_meas measurable_const)
      (hg₀_meas i) measurable_const
  exact exists_badEvent_wildOpt_of_meas x F M hw fstar hfproj ftil fwild ρ hr ht
    (fun _ ↦ hM_mem _) hg_meas_eval fun ε ↦
      measurable_idealWildComplexity_comp x F hK hg_mem hg_meas_eval measurable_id
        measurable_const (fun _ ↦ by positivity) ε

private lemma exists_badEvent_wildOpt_of_clse
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (M : (Fin n → ℝ) → (X → ℝ)) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (ftil : Ω → (X → ℝ)) (fwild : Ω → RademacherVec n → (X → ℝ))
    (ρ : Ω → RademacherVec n → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∃ Bad : Set (Ω × RademacherVec n),
      (μ.prod (rademacherMeasure n)).real Bad ≤ 4 * Real.exp (-(t ^ 2)) ∧
      {ω : Ω × RademacherVec n |
        let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
        (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
          IsConstrainedLeastSquaresEst x F
            (wildResponse x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1) (ρ ω.1 ω.2) ω.2)
            (fwild ω.1 ω.2) ∧
          2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
        trueOptimism x (w ω.1) fstar fhat ≤
          wildOptimism x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
            (probDeviationTerm x (w ω.1) fstar fproj r t +
              pilotError x F fstar fhat (ftil ω.1) ω.2 (2 * r))}ᶜ ⊆ Bad := by
  classical
  let g₀ : (Fin n → ℝ) → (X → ℝ) := fun u ↦ M (fun i ↦ fstar (x i) + u i)
  have hg₀_mem : ∀ u, g₀ u ∈ F := fun u ↦ (hM _).1
  have hg₀_cont : ∀ u₀ : Fin n → ℝ,
      Tendsto (fun u ↦ empNorm x (g₀ u - g₀ u₀)) (nhds u₀) (nhds 0) := fun u₀ ↦ by
    have hc := continuous_empNorm_constrainedLeastSquares x hF hM fstar (g₀ u₀)
    have hz : empNorm x (g₀ u₀ - g₀ u₀) = 0 := by simp [sub_self, empNorm_zero]
    simpa only [g₀, hz] using (hc.continuousAt (x := u₀)).tendsto
  have hrhat_cont : Continuous (fun u : Fin n → ℝ ↦ empNorm x (g₀ u - fproj)) :=
    continuous_empNorm_constrainedLeastSquares x hF hM fstar fproj
  have hg_meas_eval : ∀ i : Fin n,
      Measurable (fun u : Fin n → ℝ ↦
        (if empNorm x (g₀ u - fproj) ≤ r then g₀ u else fproj) (x i)) := fun i ↦ by
    have heq :
        (fun u : Fin n → ℝ ↦ (if empNorm x (g₀ u - fproj) ≤ r then g₀ u else fproj) (x i)) =
          fun u ↦ if empNorm x (g₀ u - fproj) ≤ r then g₀ u (x i) else fproj (x i) := by
      ext u; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_le hrhat_cont.measurable measurable_const)
      (continuous_eval_constrainedLeastSquares x hF hM fstar i).measurable measurable_const
  have hmeas_ideal : ∀ ε : RademacherVec n,
      Measurable (fun u : Fin n → ℝ ↦
        idealWildComplexity x F u (if empNorm x (g₀ u - fproj) ≤ r then g₀ u else fproj)
          ε (2 * r)) := fun ε ↦ by
    have heq :
        (fun u : Fin n → ℝ ↦
          idealWildComplexity x F u (if empNorm x (g₀ u - fproj) ≤ r then g₀ u else fproj)
            ε (2 * r)) =
          fun u ↦
            if empNorm x (g₀ u - fproj) ≤ r then
              idealWildComplexity x F u (g₀ u) ε (2 * r)
            else
              idealWildComplexity x F u fproj ε (2 * r) := by
      ext u; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_le hrhat_cont.measurable measurable_const)
      (continuous_idealWildComplexity_comp x F hF hg₀_mem hg₀_cont ε (by positivity)).measurable
      (continuous_projRademacherComplexity x F hfproj ε (by positivity)).measurable
  exact exists_badEvent_wildOpt_of_meas x F M hw fstar hfproj ftil fwild ρ hr ht
    hg₀_mem hg_meas_eval hmeas_ideal

/-- General-noise finite-grid excess-risk guarantee for wild tuning parameter selection under
`IsIndepSymmetricNoise μ w` for coordinatewise measurable estimators into classes
$\mathcal{F}_\gamma$ with compact design-point evaluation images (without convexity of
$\mathcal{F}_\gamma$ or constrained least-squares optimality of $\mathcal{M}_\gamma$). -/
theorem measureReal_popExcessRisk_wildSelected_finset_le_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Γ : Type*} (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ))
    (hK : ∀ γ ∈ Gammas, IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F γ))
    (M : Γ → (Fin n → ℝ) → (X → ℝ))
    (hM_mem : ∀ γ ∈ Gammas, ∀ y : Fin n → ℝ, M γ y ∈ F γ)
    (hM_meas : ∀ γ ∈ Gammas, ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M γ y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) (fproj : Γ → (X → ℝ)) (hfproj : ∀ γ ∈ Gammas, fproj γ ∈ F γ)
    (ftil : Γ → Ω → (X → ℝ)) (fwild : Γ → Ω → RademacherVec n → (X → ℝ))
    (ρ : Γ → Ω → RademacherVec n → ℝ) (r : Γ → ℝ) (hr : ∀ γ ∈ Gammas, 0 ≤ r γ)
    (γ_wild : Ω → RademacherVec n → Γ)
    (hsel : ∀ ω ε, IsWildSelectedParam x (Gammas : Set Γ)
      (fun i ↦ fstar (x i) + w ω i)
      (fun γ ↦ M γ (fun i ↦ fstar (x i) + w ω i))
      (fun γ ↦ ftil γ ω) (fun γ ↦ fwild γ ω ε) ε (γ_wild ω ε))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let gw := γ_wild ω.1 ω.2
          let y := fun i ↦ fstar (x i) + w ω.1 i
          let fhat_gw := M gw y
          (empNorm x (fhat_gw - fproj gw) ≤ r gw ∧ 0 < ρ gw ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x (F gw)
              (wildResponse x y fhat_gw (ftil gw ω.1) (ρ gw ω.1 ω.2) ω.2)
              (fwild gw ω.1 ω.2) ∧
            2 * r gw ≤ empNorm x (fwild gw ω.1 ω.2 - fhat_gw)) →
          ∀ γ ∈ Gammas,
            popExcessRisk x fstar fhat_gw ≤
              wildRiskEstimate x y (M γ y) (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 -
                vecEmpNormSq (w ω.1) +
                2 * (probDeviationTerm x (w ω.1) fstar (fproj gw) (r gw) t +
                  pilotError x (F gw) fstar fhat_gw (ftil gw ω.1) ω.2 (2 * r gw))} := by
  classical
  let G : Γ → Set (Ω × RademacherVec n) := fun γ ↦
    {ω | let y := fun i ↦ fstar (x i) + w ω.1 i
      let fhat := M γ y
      (empNorm x (fhat - fproj γ) ≤ r γ ∧ 0 < ρ γ ω.1 ω.2 ∧
        IsConstrainedLeastSquaresEst x (F γ)
          (wildResponse x y fhat (ftil γ ω.1) (ρ γ ω.1 ω.2) ω.2) (fwild γ ω.1 ω.2) ∧
        2 * r γ ≤ empNorm x (fwild γ ω.1 ω.2 - fhat)) →
      trueOptimism x (w ω.1) fstar fhat ≤
        wildOptimism x y fhat (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 +
          (probDeviationTerm x (w ω.1) fstar (fproj γ) (r γ) t +
            pilotError x (F γ) fstar fhat (ftil γ ω.1) ω.2 (2 * r γ))}
  have hbad : ∀ γ : Γ, ∃ Bad : Set (Ω × RademacherVec n),
      γ ∈ Gammas →
        (μ.prod (rademacherMeasure n)).real Bad ≤ 4 * Real.exp (-(t ^ 2)) ∧
          (G γ)ᶜ ⊆ Bad := fun γ ↦ by
    by_cases hγ : γ ∈ Gammas
    · obtain ⟨Bad, hmeas_le, hsub⟩ := exists_badEvent_wildOpt_of_isCompact x (F γ) (hK γ hγ)
        (M γ) (hM_mem γ hγ) (hM_meas γ hγ) hw fstar (hfproj γ hγ) (ftil γ) (fwild γ) (ρ γ)
        (hr γ hγ) ht
      exact ⟨Bad, fun _ ↦ ⟨hmeas_le, hsub⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hγ⟩
  choose Bad hBad_spec using hbad
  have hinter := measureReal_biInter_ge_of_compl_subset Gammas G Bad
    (fun γ hγ ↦ (hBad_spec γ hγ).2) (fun γ hγ ↦ (hBad_spec γ hγ).1)
  have hrew : 1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) =
      1 - (Gammas.card : ℝ) * (4 * Real.exp (-(t ^ 2))) := by ring
  rw [hrew]
  refine hinter.trans (measureReal_mono ?_)
  intro ω hω hcond γ hγ
  have hsel_ω := hsel ω.1 ω.2
  have hopt_ω : ω ∈ G (γ_wild ω.1 ω.2) := Set.mem_iInter₂.mp hω _ hsel_ω.1
  exact popExcessRisk_wildSelected_le x (Gammas : Set Γ) fstar (w ω.1)
    (fun γ' ↦ M γ' (fun i ↦ fstar (x i) + w ω.1 i)) (fun γ' ↦ ftil γ' ω.1)
    (fun γ' ↦ fwild γ' ω.1 ω.2) ω.2 hsel_ω (hopt_ω hcond) hγ

/-- General-noise finite-grid oracle excess-risk comparison under `IsIndepSymmetricNoise μ w`. -/
theorem measureReal_popExcessRisk_wildSelected_le_oracle_finset_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Γ : Type*} (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ))
    (hK : ∀ γ ∈ Gammas, IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F γ))
    (M : Γ → (Fin n → ℝ) → (X → ℝ))
    (hM_mem : ∀ γ ∈ Gammas, ∀ y : Fin n → ℝ, M γ y ∈ F γ)
    (hM_meas : ∀ γ ∈ Gammas, ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M γ y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) (fproj : Γ → (X → ℝ)) (hfproj : ∀ γ ∈ Gammas, fproj γ ∈ F γ)
    (ftil : Γ → Ω → (X → ℝ)) (fwild : Γ → Ω → RademacherVec n → (X → ℝ))
    (ρ : Γ → Ω → RademacherVec n → ℝ) (r : Γ → ℝ) (hr : ∀ γ ∈ Gammas, 0 ≤ r γ)
    (γ_opt : Ω → Γ) (γ_wild : Ω → RademacherVec n → Γ)
    (horacle : ∀ ω, IsOracleTuningParam x (Gammas : Set Γ) fstar
      (fun γ ↦ M γ (fun i ↦ fstar (x i) + w ω i)) (γ_opt ω))
    (hsel : ∀ ω ε, IsWildSelectedParam x (Gammas : Set Γ)
      (fun i ↦ fstar (x i) + w ω i)
      (fun γ ↦ M γ (fun i ↦ fstar (x i) + w ω i))
      (fun γ ↦ ftil γ ω) (fun γ ↦ fwild γ ω ε) ε (γ_wild ω ε))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let gw := γ_wild ω.1 ω.2
          let go := γ_opt ω.1
          let y := fun i ↦ fstar (x i) + w ω.1 i
          let fhat_gw := M gw y
          let fhat_go := M go y
          (empNorm x (fhat_gw - fproj gw) ≤ r gw ∧ 0 < ρ gw ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x (F gw)
              (wildResponse x y fhat_gw (ftil gw ω.1) (ρ gw ω.1 ω.2) ω.2)
              (fwild gw ω.1 ω.2) ∧
            2 * r gw ≤ empNorm x (fwild gw ω.1 ω.2 - fhat_gw)) →
          popExcessRisk x fstar fhat_gw ≤
            popExcessRisk x fstar fhat_go +
              2 * (wildOptimism x y fhat_go (ftil go ω.1) (fwild go ω.1 ω.2) ω.2 -
                trueOptimism x (w ω.1) fstar fhat_go) +
              2 * (probDeviationTerm x (w ω.1) fstar (fproj gw) (r gw) t +
                pilotError x (F gw) fstar fhat_gw (ftil gw ω.1) ω.2 (2 * r gw))} := by
  refine (measureReal_popExcessRisk_wildSelected_finset_le_of_isIndepSymmetricNoise
    x Gammas F hK M hM_mem hM_meas hw fstar fproj hfproj ftil fwild ρ r hr γ_wild hsel ht).trans
      (measureReal_mono ?_)
  intro ω hω hcond
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 := hω hcond (γ_opt ω.1) (horacle ω.1).1
  rw [wildRiskEstimate_sub_vecEmpNormSq_eq] at h1
  linarith

/-- Convex constrained least-squares specialization of
`measureReal_popExcessRisk_wildSelected_finset_le_of_isIndepSymmetricNoise`, requiring no explicit
compactness or measurability assumptions. -/
theorem measureReal_popExcessRisk_wildSelected_finset_le_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Γ : Type*} (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ))
    (hF : ∀ γ ∈ Gammas, Convex ℝ (F γ)) (M : Γ → (Fin n → ℝ) → (X → ℝ))
    (hM : ∀ γ ∈ Gammas, ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x (F γ) y (M γ y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) (fproj : Γ → (X → ℝ)) (hfproj : ∀ γ ∈ Gammas, fproj γ ∈ F γ)
    (ftil : Γ → Ω → (X → ℝ)) (fwild : Γ → Ω → RademacherVec n → (X → ℝ))
    (ρ : Γ → Ω → RademacherVec n → ℝ) (r : Γ → ℝ) (hr : ∀ γ ∈ Gammas, 0 ≤ r γ)
    (γ_wild : Ω → RademacherVec n → Γ)
    (hsel : ∀ ω ε, IsWildSelectedParam x (Gammas : Set Γ)
      (fun i ↦ fstar (x i) + w ω i)
      (fun γ ↦ M γ (fun i ↦ fstar (x i) + w ω i))
      (fun γ ↦ ftil γ ω) (fun γ ↦ fwild γ ω ε) ε (γ_wild ω ε))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let gw := γ_wild ω.1 ω.2
          let y := fun i ↦ fstar (x i) + w ω.1 i
          let fhat_gw := M gw y
          (empNorm x (fhat_gw - fproj gw) ≤ r gw ∧ 0 < ρ gw ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x (F gw)
              (wildResponse x y fhat_gw (ftil gw ω.1) (ρ gw ω.1 ω.2) ω.2)
              (fwild gw ω.1 ω.2) ∧
            2 * r gw ≤ empNorm x (fwild gw ω.1 ω.2 - fhat_gw)) →
          ∀ γ ∈ Gammas,
            popExcessRisk x fstar fhat_gw ≤
              wildRiskEstimate x y (M γ y) (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 -
                vecEmpNormSq (w ω.1) +
                2 * (probDeviationTerm x (w ω.1) fstar (fproj gw) (r gw) t +
                  pilotError x (F gw) fstar fhat_gw (ftil gw ω.1) ω.2 (2 * r gw))} := by
  classical
  let G : Γ → Set (Ω × RademacherVec n) := fun γ ↦
    {ω | let y := fun i ↦ fstar (x i) + w ω.1 i
      let fhat := M γ y
      (empNorm x (fhat - fproj γ) ≤ r γ ∧ 0 < ρ γ ω.1 ω.2 ∧
        IsConstrainedLeastSquaresEst x (F γ)
          (wildResponse x y fhat (ftil γ ω.1) (ρ γ ω.1 ω.2) ω.2) (fwild γ ω.1 ω.2) ∧
        2 * r γ ≤ empNorm x (fwild γ ω.1 ω.2 - fhat)) →
      trueOptimism x (w ω.1) fstar fhat ≤
        wildOptimism x y fhat (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 +
          (probDeviationTerm x (w ω.1) fstar (fproj γ) (r γ) t +
            pilotError x (F γ) fstar fhat (ftil γ ω.1) ω.2 (2 * r γ))}
  have hbad : ∀ γ : Γ, ∃ Bad : Set (Ω × RademacherVec n),
      γ ∈ Gammas →
        (μ.prod (rademacherMeasure n)).real Bad ≤ 4 * Real.exp (-(t ^ 2)) ∧
          (G γ)ᶜ ⊆ Bad := fun γ ↦ by
    by_cases hγ : γ ∈ Gammas
    · obtain ⟨Bad, hmeas_le, hsub⟩ := exists_badEvent_wildOpt_of_clse x (F γ) (hF γ hγ)
        (M γ) (hM γ hγ) hw fstar (hfproj γ hγ) (ftil γ) (fwild γ) (ρ γ) (hr γ hγ) ht
      exact ⟨Bad, fun _ ↦ ⟨hmeas_le, hsub⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hγ⟩
  choose Bad hBad_spec using hbad
  have hinter := measureReal_biInter_ge_of_compl_subset Gammas G Bad
    (fun γ hγ ↦ (hBad_spec γ hγ).2) (fun γ hγ ↦ (hBad_spec γ hγ).1)
  have hrew : 1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) =
      1 - (Gammas.card : ℝ) * (4 * Real.exp (-(t ^ 2))) := by ring
  rw [hrew]
  refine hinter.trans (measureReal_mono ?_)
  intro ω hω hcond γ hγ
  have hsel_ω := hsel ω.1 ω.2
  have hopt_ω : ω ∈ G (γ_wild ω.1 ω.2) := Set.mem_iInter₂.mp hω _ hsel_ω.1
  exact popExcessRisk_wildSelected_le x (Gammas : Set Γ) fstar (w ω.1)
    (fun γ' ↦ M γ' (fun i ↦ fstar (x i) + w ω.1 i)) (fun γ' ↦ ftil γ' ω.1)
    (fun γ' ↦ fwild γ' ω.1 ω.2) ω.2 hsel_ω (hopt_ω hcond) hγ

/-- Convex constrained least-squares oracle comparison over a finite candidate grid under
`IsIndepSymmetricNoise μ w`. -/
theorem measureReal_popExcessRisk_wildSelected_le_oracle_finset_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Γ : Type*} (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ))
    (hF : ∀ γ ∈ Gammas, Convex ℝ (F γ)) (M : Γ → (Fin n → ℝ) → (X → ℝ))
    (hM : ∀ γ ∈ Gammas, ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x (F γ) y (M γ y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) (fproj : Γ → (X → ℝ)) (hfproj : ∀ γ ∈ Gammas, fproj γ ∈ F γ)
    (ftil : Γ → Ω → (X → ℝ)) (fwild : Γ → Ω → RademacherVec n → (X → ℝ))
    (ρ : Γ → Ω → RademacherVec n → ℝ) (r : Γ → ℝ) (hr : ∀ γ ∈ Gammas, 0 ≤ r γ)
    (γ_opt : Ω → Γ) (γ_wild : Ω → RademacherVec n → Γ)
    (horacle : ∀ ω, IsOracleTuningParam x (Gammas : Set Γ) fstar
      (fun γ ↦ M γ (fun i ↦ fstar (x i) + w ω i)) (γ_opt ω))
    (hsel : ∀ ω ε, IsWildSelectedParam x (Gammas : Set Γ)
      (fun i ↦ fstar (x i) + w ω i)
      (fun γ ↦ M γ (fun i ↦ fstar (x i) + w ω i))
      (fun γ ↦ ftil γ ω) (fun γ ↦ fwild γ ω ε) ε (γ_wild ω ε))
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 4 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let gw := γ_wild ω.1 ω.2
          let go := γ_opt ω.1
          let y := fun i ↦ fstar (x i) + w ω.1 i
          let fhat_gw := M gw y
          let fhat_go := M go y
          (empNorm x (fhat_gw - fproj gw) ≤ r gw ∧ 0 < ρ gw ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x (F gw)
              (wildResponse x y fhat_gw (ftil gw ω.1) (ρ gw ω.1 ω.2) ω.2)
              (fwild gw ω.1 ω.2) ∧
            2 * r gw ≤ empNorm x (fwild gw ω.1 ω.2 - fhat_gw)) →
          popExcessRisk x fstar fhat_gw ≤
            popExcessRisk x fstar fhat_go +
              2 * (wildOptimism x y fhat_go (ftil go ω.1) (fwild go ω.1 ω.2) ω.2 -
                trueOptimism x (w ω.1) fstar fhat_go) +
              2 * (probDeviationTerm x (w ω.1) fstar (fproj gw) (r gw) t +
                pilotError x (F gw) fstar fhat_gw (ftil gw ω.1) ω.2 (2 * r gw))} := by
  refine (measureReal_popExcessRisk_wildSelected_finset_le_clse_of_isIndepSymmetricNoise
    x Gammas F hF M hM hw fstar fproj hfproj ftil fwild ρ r hr γ_wild hsel ht).trans
      (measureReal_mono ?_)
  intro ω hω hcond
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 := hω hcond (γ_opt ω.1) (horacle ω.1).1
  rw [wildRiskEstimate_sub_vecEmpNormSq_eq] at h1
  linarith

end Papers.arxiv_2506_21460
