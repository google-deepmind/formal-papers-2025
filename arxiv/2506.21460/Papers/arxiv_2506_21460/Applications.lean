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

public import Papers.arxiv_2506_21460.EstimationErrorBound
public import Papers.arxiv_2506_21460.GeneralNoiseGuarantees
public import Papers.arxiv_2506_21460.MasterBound
public import Papers.arxiv_2506_21460.NRSFM
public import Papers.arxiv_2506_21460.ParameterSelection

/-!
# Master-Bound Parameter Selection and NRSFM Radius Selection

This module formalizes, under standard Lean axioms, master-bound tuning parameter selection from
Section 4.2 and finite-grid NRSFM nuclear-norm radius
selection from Section 4.1 of Martin J. Wainwright, *"Wild refitting for black
box prediction"* (`arXiv:2506.21460v2`):

1. **Master-bound parameter selection (`IsMasterBoundSelectedParam`)**:
   selecting $\widehat{\gamma}_{\mathrm{wild}} \in \arg\min_{\gamma \in \Gamma} B_\rho(\gamma)$,
   deterministic oracle comparison across candidate parameters, and high-probability finite-grid
   estimation error bounds both on `jointRademacherMeasure n` and under `IsIndepSymmetricNoise μ w`.
2. **NRSFM nuclear-norm radius selection**: instantiation of Gaussian noise
   and finite-grid oracle excess-risk guarantees over candidate nuclear-norm radii.

## Main declarations

- Master-bound parameter selection (`\label{EqnWildChoice}`, in `Papers.arxiv_2506_21460`):
  `IsMasterBoundSelectedParam`, `isMasterBoundSelectedParam_def`,
  `exists_isMasterBoundSelectedParam_finset`, `estError_masterBoundSelected_le`,
  `measureReal_estError_masterBoundSelected_finset_le`,
  `measureReal_estError_masterBoundSelected_finset_le_of_isIndepSymmetricNoise`,
  `measureReal_estError_masterBoundSelected_finset_le_clse_of_isIndepSymmetricNoise`.
- NRSFM radius-grid selection (in `Papers.arxiv_2506_21460`):
  `measureReal_nrsfm_radiusSelected_le_oracle_finset`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 4.1: wild refitting radius selection for NRSFM under Gaussian
    noise over a finite grid of candidate nuclear-norm radii.
  - Section 4.2: wild-selected tuning parameter
    $\widehat{\gamma}_{\mathrm{wild}}$ via the computable master bound $B_\rho(\gamma)$.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2506_21460

/-! ### 1. Master-bound tuning parameter selection -/

/-- Master-bound tuning parameter selection rule:
$\widehat{\gamma}_{\mathrm{wild}} \in \arg\min_{\gamma \in \Gamma} B_\rho(\gamma)$ minimizing the
computable master bound `masterBoundB` over candidate parameters $\Gamma$. -/
def IsMasterBoundSelectedParam {X : Type*} {n : ℕ} {Γ : Type*} (x : Fin n → X) (Gammas : Set Γ)
    (F : Γ → Set (X → ℝ)) (y : Fin n → ℝ) (fhat ftil fwild : Γ → (X → ℝ))
    (ε : Fin n → Bool) (γ_wild : Γ) : Prop :=
  γ_wild ∈ Gammas ∧
    ∀ γ ∈ Gammas,
      masterBoundB x (F γ_wild) y (fhat γ_wild) (ftil γ_wild) (fwild γ_wild) ε ≤
        masterBoundB x (F γ) y (fhat γ) (ftil γ) (fwild γ) ε

/-- Definitional expansion of `IsMasterBoundSelectedParam`. -/
theorem isMasterBoundSelectedParam_def {X : Type*} {n : ℕ} {Γ : Type*} (x : Fin n → X)
    (Gammas : Set Γ) (F : Γ → Set (X → ℝ)) (y : Fin n → ℝ) (fhat ftil fwild : Γ → (X → ℝ))
    (ε : Fin n → Bool) (γ_wild : Γ) :
    IsMasterBoundSelectedParam x Gammas F y fhat ftil fwild ε γ_wild ↔
      γ_wild ∈ Gammas ∧
        ∀ γ ∈ Gammas,
          masterBoundB x (F γ_wild) y (fhat γ_wild) (ftil γ_wild) (fwild γ_wild) ε ≤
            masterBoundB x (F γ) y (fhat γ) (ftil γ) (fwild γ) ε := by
  unfold IsMasterBoundSelectedParam
  rfl

/-- Existence of a master-bound selected tuning parameter over any non-empty finite grid
`Gammas : Finset Γ`. -/
theorem exists_isMasterBoundSelectedParam_finset {X : Type*} {n : ℕ} {Γ : Type*} (x : Fin n → X)
    (Gammas : Finset Γ) (hGammas : Gammas.Nonempty) (F : Γ → Set (X → ℝ)) (y : Fin n → ℝ)
    (fhat ftil fwild : Γ → (X → ℝ)) (ε : Fin n → Bool) :
    ∃ γ_wild : Γ, IsMasterBoundSelectedParam x (Gammas : Set Γ) F y fhat ftil fwild ε γ_wild := by
  obtain ⟨γ_wild, hmem, hmin⟩ :=
    Gammas.exists_min_image (fun γ ↦ masterBoundB x (F γ) y (fhat γ) (ftil γ) (fwild γ) ε)
      hGammas
  exact ⟨γ_wild, hmem, fun γ hγ ↦ hmin γ hγ⟩

/-- Deterministic master-bound comparison across candidate parameters: if
$\widehat{\gamma}_{\mathrm{wild}}$ minimizes $B_\rho(\gamma)$ over $\Gamma$ and satisfies the
linear master bound, then its estimation error is simultaneously bounded by the master bound
$B_\rho(\gamma)$ of every candidate $\gamma \in \Gamma$. -/
theorem estError_masterBoundSelected_le {X : Type*} {n : ℕ} {Γ : Type*} (x : Fin n → X)
    (Gammas : Set Γ) (F : Γ → Set (X → ℝ)) (fstar : X → ℝ) (fproj fhat ftil fwild : Γ → (X → ℝ))
    (w : Fin n → ℝ) (ε : Fin n → Bool) {t : ℝ} (ht : 0 < t) (hnoise : 6 * vecInfNorm w < t)
    {γ_wild : Γ}
    (hsel : IsMasterBoundSelectedParam x Gammas F (fun i ↦ fstar (x i) + w i) fhat ftil fwild ε
      γ_wild)
    (hbound :
      let y := fun i ↦ fstar (x i) + w i
      let rhat := empNorm x (fhat γ_wild - fproj γ_wild)
      let α := 1 - 6 * vecInfNorm w / t
      rhat ≤ ((1 + 1 / (2 * t)) / α) *
          masterBoundB x (F γ_wild) y (fhat γ_wild) (ftil γ_wild) (fwild γ_wild) ε +
        Real.sqrt ((t ^ 4 / (n : ℝ) +
          pilotError x (F γ_wild) fstar (fhat γ_wild) (ftil γ_wild) ε ((2 + 1 / t) * rhat)) / α))
    {γ : Γ} (hγ : γ ∈ Gammas) :
    let y := fun i ↦ fstar (x i) + w i
    let rhat := empNorm x (fhat γ_wild - fproj γ_wild)
    let α := 1 - 6 * vecInfNorm w / t
    rhat ≤ ((1 + 1 / (2 * t)) / α) *
        masterBoundB x (F γ) y (fhat γ) (ftil γ) (fwild γ) ε +
      Real.sqrt ((t ^ 4 / (n : ℝ) +
        pilotError x (F γ_wild) fstar (fhat γ_wild) (ftil γ_wild) ε ((2 + 1 / t) * rhat)) / α) := by
  dsimp only at hbound ⊢
  have hα_pos : 0 < 1 - 6 * vecInfNorm w / t := sub_pos.mpr ((div_lt_one ht).mpr hnoise)
  have hcoeff : 0 ≤ (1 + 1 / (2 * t)) / (1 - 6 * vecInfNorm w / t) := by positivity
  have hle := mul_le_mul_of_nonneg_left (hsel.2 γ hγ) hcoeff
  linarith

private lemma measureReal_biInter_ge_of_compl_subset' {Ω Γ : Type*} [MeasurableSpace Ω]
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

/-- High-probability finite-grid guarantee for master-bound parameter selection on
`jointRademacherMeasure n`: with probability at least
$1 - 2 |\mathrm{Gammas}| e^{-t^2}$, for every candidate $\gamma \in \mathrm{Gammas}$, the
estimation error of the master-bound selected estimator satisfies the linear master bound evaluated
at $B_\rho(\gamma)$. -/
theorem measureReal_estError_masterBoundSelected_finset_le {X : Type*} {n : ℕ} {Γ : Type*}
    (hn : 0 < n) (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ))
    (hF : ∀ γ ∈ Gammas, Convex ℝ (F γ))
    (M : Γ → (Fin n → ℝ) → (X → ℝ)) (fstar : X → ℝ) (fproj : Γ → (X → ℝ))
    (fhat ftil : Γ → RademacherVec n → (X → ℝ))
    (fwild : Γ → RademacherVec n → RademacherVec n → (X → ℝ)) (wMag : Fin n → ℝ)
    (ρ : Γ → RademacherVec n → RademacherVec n → ℝ)
    (hM : ∀ γ ∈ Gammas, IsFirmlyNonExpansiveAround x (M γ) fstar)
    (hfproj_eq : ∀ γ ∈ Gammas, fproj γ = M γ (fun i ↦ fstar (x i)))
    (hfhat_eq : ∀ γ ∈ Gammas, ∀ εw, fhat γ εw = M γ (fun i ↦ fstar (x i) + signedNoise wMag εw i))
    (hfproj : ∀ γ ∈ Gammas, fproj γ ∈ F γ)
    (hfhat : ∀ γ ∈ Gammas, ∀ εw, fhat γ εw ∈ F γ)
    (hρ : ∀ γ ∈ Gammas, ∀ εw ε, 0 < ρ γ εw ε)
    (hwild : ∀ γ ∈ Gammas, ∀ εw ε, IsConstrainedLeastSquaresEst x (F γ)
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
        (fhat γ εw) (ftil γ εw) (ρ γ εw ε) ε)
      (fwild γ εw ε))
    (γ_wild : RademacherVec n → RademacherVec n → Γ)
    (hsel : ∀ εw ε, IsMasterBoundSelectedParam x (Gammas : Set Γ) F
      (fun i ↦ fstar (x i) + signedNoise wMag εw i)
      (fun γ ↦ fhat γ εw) (fun γ ↦ ftil γ εw) (fun γ ↦ fwild γ εw ε) ε (γ_wild εw ε))
    {t : ℝ} (ht : 3 ≤ t) (hnoise : 6 * vecInfNorm wMag < t) :
    1 - 2 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω : RademacherVec n × RademacherVec n | ∀ γ ∈ Gammas,
          let gw := γ_wild ω.1 ω.2
          let y := fun i ↦ fstar (x i) + signedNoise wMag ω.1 i
          let rhat := empNorm x (fhat gw ω.1 - fproj gw)
          let α := 1 - 6 * vecInfNorm wMag / t
          rhat ≤ ((1 + 1 / (2 * t)) / α) *
              masterBoundB x (F γ) y (fhat γ ω.1) (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 +
            Real.sqrt ((t ^ 4 / (n : ℝ) +
              pilotError x (F gw) fstar (fhat gw ω.1) (ftil gw ω.1) ω.2
                ((2 + 1 / t) * rhat)) / α)} := by
  have ht_pos : 0 < t := by linarith
  let G : Γ → Set (RademacherVec n × RademacherVec n) := fun γ ↦
    {ω : RademacherVec n × RademacherVec n |
      let y := fun i ↦ fstar (x i) + signedNoise wMag ω.1 i
      let rhat := empNorm x (fhat γ ω.1 - fproj γ)
      let α := 1 - 6 * vecInfNorm wMag / t
      rhat ≤ ((1 + 1 / (2 * t)) / α) *
          masterBoundB x (F γ) y (fhat γ ω.1) (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 +
        Real.sqrt ((t ^ 4 / (n : ℝ) +
          pilotError x (F γ) fstar (fhat γ ω.1) (ftil γ ω.1) ω.2 ((2 + 1 / t) * rhat)) / α)}
  have hG_compl : ∀ γ ∈ Gammas,
      (jointRademacherMeasure n).real (G γ)ᶜ ≤ 2 * Real.exp (-(t ^ 2)) := fun γ hγ ↦ by
    refine (measureReal_compl_le_iff (μ := jointRademacherMeasure n)
      (Set.toFinite (G γ)).measurableSet).mpr ?_
    exact measureReal_estError_le_masterBound hn x (F γ) (M γ) fstar (fproj γ) (fhat γ) (ftil γ)
      (fwild γ) wMag (ρ γ) (hF γ hγ) (hM γ hγ) (hfproj_eq γ hγ) (hfhat_eq γ hγ)
      (hfproj γ hγ) (hfhat γ hγ) (hρ γ hγ) (hwild γ hγ) ht hnoise
  have hinter := measureReal_biInter_ge_of_compl_subset' Gammas G (fun γ ↦ (G γ)ᶜ)
    (fun _ _ _ h ↦ h) hG_compl
  have hrew : 1 - 2 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) =
      1 - (Gammas.card : ℝ) * (2 * Real.exp (-(t ^ 2))) := by ring
  rw [hrew]
  refine hinter.trans (measureReal_mono ?_)
  intro ω hω γ hγ
  have hsel_ω := hsel ω.1 ω.2
  have hbound_ω : ω ∈ G (γ_wild ω.1 ω.2) := Set.mem_iInter₂.mp hω _ hsel_ω.1
  have hnoise_ω : 6 * vecInfNorm (signedNoise wMag ω.1) < t := by
    rwa [vecInfNorm_signedNoise]
  have hres := estError_masterBoundSelected_le x (Gammas : Set Γ) F fstar fproj
    (fun γ' ↦ fhat γ' ω.1) (fun γ' ↦ ftil γ' ω.1) (fun γ' ↦ fwild γ' ω.1 ω.2)
    (signedNoise wMag ω.1) ω.2 ht_pos hnoise_ω hsel_ω
    (by simpa only [G, Set.mem_ofPred_eq, vecInfNorm_signedNoise] using hbound_ω) hγ
  simpa only [vecInfNorm_signedNoise] using hres

private lemma measurableSet_lt_prod_rademacher_mb {n : ℕ}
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

private lemma measurable_comp_shift_mb {X : Type*} {n : ℕ} (x : Fin n → X)
    {M : (Fin n → ℝ) → (X → ℝ)}
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    (fstar : X → ℝ) (i : Fin n) :
    Measurable (fun u : Fin n → ℝ ↦ M (fun j ↦ fstar (x j) + u j) (x i)) :=
  (hM_meas i).comp (measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j))

private lemma measurable_empNorm_sub_mb {X : Type*} {n : ℕ} (x : Fin n → X)
    {g : (Fin n → ℝ) → (X → ℝ)} (hg_meas : ∀ i : Fin n, Measurable (fun u ↦ g u (x i)))
    (fproj : X → ℝ) :
    Measurable (fun u : Fin n → ℝ ↦ empNorm x (g u - fproj)) := by
  change Measurable (fun u : Fin n → ℝ ↦
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (g u (x i) - fproj (x i)) ^ 2))
  refine Measurable.sqrt (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _)
  exact ((hg_meas i).sub measurable_const).pow_const 2

private lemma exists_badEvent_estError_of_meas
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ))
    (M : (Fin n → ℝ) → (X → ℝ)) (fstar : X → ℝ)
    (hFirm : IsFirmlyNonExpansiveAround x M fstar)
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (ftil : Ω → (X → ℝ)) {t : ℝ} (ht : 3 ≤ t)
    (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hg₀_meas : ∀ i : Fin n,
      Measurable (fun u : Fin n → ℝ ↦ M (fun j ↦ fstar (x j) + u j) (x i)))
    (hrhat_meas : Measurable (fun u : Fin n → ℝ ↦
      empNorm x (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i)))))
    (hmeas_Z : Measurable (fun u : Fin n → ℝ ↦
      projNoiseComplexity x F u (M (fun i ↦ fstar (x i)))
        (empNorm x (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i))))))
    (hmeas_Zε : ∀ ε : RademacherVec n, Measurable (fun u : Fin n → ℝ ↦
      projRademacherComplexity x F u (M (fun i ↦ fstar (x i))) ε
        ((1 + 1 / (6 * t)) *
          empNorm x (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i)))))) :
    ∃ Bad : Set (Ω × RademacherVec n),
      (μ.prod (rademacherMeasure n)).real Bad ≤ 2 * Real.exp (-(t ^ 2)) ∧
      {ω : Ω × RademacherVec n |
        let fproj := M (fun i ↦ fstar (x i))
        let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
        let rhat := empNorm x (fhat - fproj)
        rhat ^ 2 ≤
          max (wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
                fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat))
              (t ^ 4 / (n : ℝ)) +
            (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
            pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)}ᶜ ⊆ Bad := by
  let fproj : X → ℝ := M (fun i ↦ fstar (x i))
  have hfproj : fproj ∈ F := hM_mem _
  let g₀ : (Fin n → ℝ) → (X → ℝ) := fun u ↦ M (fun i ↦ fstar (x i) + u i)
  have hg₀ : ∀ u, g₀ u ∈ F := fun u ↦ hM_mem _
  let rhat_u : (Fin n → ℝ) → ℝ := fun u ↦ empNorm x (g₀ u - fproj)
  have hrhat_nonneg : ∀ u, 0 ≤ rhat_u u := fun u ↦ empNorm_nonneg x _
  let r₀ : ℝ := t ^ 2 / Real.sqrt (n : ℝ)
  let α : ℝ := 1 + 1 / (6 * t)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hmeas_EZ : Measurable (fun u ↦
      ∫ ε', projRademacherComplexity x F u fproj ε' (α * rhat_u u) ∂(rademacherMeasure n)) := by
    have heq : (fun u : Fin n → ℝ ↦
        ∫ ε', projRademacherComplexity x F u fproj ε' (α * rhat_u u) ∂(rademacherMeasure n)) =
      fun u ↦ ∑ ε' : RademacherVec n,
        (rademacherMeasure n).real {ε'} *
          projRademacherComplexity x F u fproj ε' (α * rhat_u u) := by
      ext u; simp_rw [← smul_eq_mul]; exact integral_fintype Integrable.of_finite
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun ε' _ ↦ (hmeas_Zε ε').const_mul _
  have hmeas_lin : ∀ ε : RademacherVec n,
      Measurable (fun u ↦
        empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * u i)
          (g₀ u - fproj)) := fun ε ↦ by
    change Measurable (fun u : Fin n → ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (ProbabilityTheory.rademacherSign (ε i) * u i) * (g₀ u (x i) - fproj (x i)))
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
    exact (measurable_const.mul (measurable_pi_apply i)).mul ((hg₀_meas i).sub measurable_const)
  have hmeas_quad : ∀ c : ℝ,
      Measurable (fun u : Fin n → ℝ ↦ (c * vecInfNorm u / t) * (rhat_u u) ^ 2) := fun c ↦
    (((continuous_vecInfNorm.measurable.const_mul c).div_const t).mul (hrhat_meas.pow_const 2))
  let Hr₀ : Set ((Fin n → ℝ) × RademacherVec n) := {p | r₀ ≤ rhat_u p.1}
  have hHr₀ : MeasurableSet Hr₀ :=
    measurableSet_le measurable_const (hrhat_meas.comp measurable_fst)
  let Bad₁_u : Set ((Fin n → ℝ) × RademacherVec n) :=
    Hr₀ ∩ {p | (∫ ε, projRademacherComplexity x F p.1 fproj ε (α * rhat_u p.1)
          ∂(rademacherMeasure n)) +
        ((57 / 25 : ℝ) * vecInfNorm p.1 / t) * (rhat_u p.1) ^ 2 <
        projNoiseComplexity x F p.1 fproj (rhat_u p.1)}
  let Bad₂_u : Set ((Fin n → ℝ) × RademacherVec n) :=
    Hr₀ ∩ {p | projRademacherComplexity x F p.1 fproj p.2 (α * rhat_u p.1) +
        ((19 / 9 : ℝ) * vecInfNorm p.1 / t) * (rhat_u p.1) ^ 2 <
        ∫ ε', projRademacherComplexity x F p.1 fproj ε' (α * rhat_u p.1) ∂(rademacherMeasure n)}
  let Bad₃_u : Set ((Fin n → ℝ) × RademacherVec n) :=
    Hr₀ ∩ {p | ((153 / 100 : ℝ) * vecInfNorm p.1 / t) * (rhat_u p.1) ^ 2 <
        empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (p.2 i) * p.1 i)
          (g₀ p.1 - fproj)}
  have hB : MeasurableSet ((Bad₁_u ∪ Bad₂_u) ∪ Bad₃_u) :=
    ((hHr₀.inter (measurableSet_lt_prod_rademacher_mb
        (fun _ ↦ hmeas_EZ.add (hmeas_quad (57 / 25))) (fun _ ↦ hmeas_Z))).union
      (hHr₀.inter (measurableSet_lt_prod_rademacher_mb
        (fun ε ↦ (hmeas_Zε ε).add (hmeas_quad (19 / 9))) (fun _ ↦ hmeas_EZ)))).union
      (hHr₀.inter (measurableSet_lt_prod_rademacher_mb
        (fun _ ↦ hmeas_quad (153 / 100)) hmeas_lin))
  refine ⟨{ω | (w ω.1, ω.2) ∈ (Bad₁_u ∪ Bad₂_u) ∪ Bad₃_u}, ?_, ?_⟩
  · refine measureReal_prod_rademacher_le_of_isIndepSymmetricNoise hw hB fun wMag ↦ ?_
    let fhat_w : RademacherVec n → (X → ℝ) := fun εw ↦ g₀ (signedNoise wMag εw)
    let E₁ : Set (RademacherVec n × RademacherVec n) :=
      {ω | r₀ ≤ empNorm x (fhat_w ω.1 - fproj) ∧
        (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε
            (α * empNorm x (fhat_w ω.1 - fproj)) ∂(rademacherMeasure n)) +
          ((57 / 25 : ℝ) * vecInfNorm wMag / t) * (empNorm x (fhat_w ω.1 - fproj)) ^ 2 <
          projNoiseComplexity x F (signedNoise wMag ω.1) fproj (empNorm x (fhat_w ω.1 - fproj))}
    let E₂ : Set (RademacherVec n × RademacherVec n) :=
      {ω | r₀ ≤ empNorm x (fhat_w ω.1 - fproj) ∧
        projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2
            (α * empNorm x (fhat_w ω.1 - fproj)) +
          ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (empNorm x (fhat_w ω.1 - fproj)) ^ 2 <
          ∫ ε', projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε'
            (α * empNorm x (fhat_w ω.1 - fproj)) ∂(rademacherMeasure n)}
    let E₃ : Set (RademacherVec n × RademacherVec n) :=
      {ω | r₀ ≤ empNorm x (fhat_w ω.1 - fproj) ∧
        ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (empNorm x (fhat_w ω.1 - fproj)) ^ 2 <
          empInnerVec x
            (fun i ↦ ProbabilityTheory.rademacherSign (ω.2 i) * signedNoise wMag ω.1 i)
            (fhat_w ω.1 - fproj)}
    have hset :
        {ω : RademacherVec n × RademacherVec n |
          ((fun i ↦ ProbabilityTheory.rademacherSign (ω.1 i) * wMag i), ω.2) ∈
            (Bad₁_u ∪ Bad₂_u) ∪ Bad₃_u} = (E₁ ∪ E₂) ∪ E₃ := by
      ext ω
      change (signedNoise wMag ω.1, ω.2) ∈ (Bad₁_u ∪ Bad₂_u) ∪ Bad₃_u ↔ ω ∈ (E₁ ∪ E₂) ∪ E₃
      simp only [Set.mem_union, Bad₁_u, Bad₂_u, Bad₃_u, Hr₀, Set.mem_inter_iff, Set.mem_ofPred_eq,
        E₁, E₂, E₃, rhat_u, fhat_w, vecInfNorm_signedNoise]
    have hB1 := measureReal_peeling_step_thm2_le hn x F wMag fproj fhat_w hfproj ht
    have hB2 := measureReal_rademacher_conc_step_thm2_le hn x F wMag fproj fhat_w hfproj ht
    have hB3 := measureReal_centerShift_linear_step_thm2_le hn x wMag fproj fhat_w ht
    rw [hset]
    calc
      (jointRademacherMeasure n).real ((E₁ ∪ E₂) ∪ E₃)
          ≤ (jointRademacherMeasure n).real (E₁ ∪ E₂) + (jointRademacherMeasure n).real E₃ :=
            measureReal_union_le (E₁ ∪ E₂) E₃
      _ ≤ (jointRademacherMeasure n).real E₁ + (jointRademacherMeasure n).real E₂ +
            (jointRademacherMeasure n).real E₃ :=
            add_le_add (measureReal_union_le E₁ E₂) le_rfl
      _ ≤ (5 / 9 : ℝ) * Real.exp (-(t ^ 2)) + Real.exp (-(t ^ 2)) +
            (1 / 3 : ℝ) * Real.exp (-(t ^ 2)) :=
            add_le_add (add_le_add hB1 hB2) hB3
      _ ≤ 2 * Real.exp (-(t ^ 2)) := by linarith [Real.exp_nonneg (-(t ^ 2))]
  · intro ω hω
    by_contra hnot
    simp only [Set.mem_ofPred_eq, Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨h1, h2⟩, h3⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    apply hω
    have ht_pos : 0 < t := by linarith
    have hrhat_ω : 0 ≤ rhat_u (w ω.1) := hrhat_nonneg (w ω.1)
    have h2t_pos : 0 < 2 + 1 / t := by positivity
    have hR_nonneg : 0 ≤ (2 + 1 / t) * rhat_u (w ω.1) := mul_nonneg h2t_pos.le hrhat_ω
    have hpilot_nonneg :
        0 ≤ pilotError x F fstar (g₀ (w ω.1)) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat_u (w ω.1)) :=
      pilotError_nonneg (hg₀ (w ω.1)) hR_nonneg
    have hdev_nonneg : 0 ≤ (6 * vecInfNorm (w ω.1) / t) * (rhat_u (w ω.1)) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (vecInfNorm_nonneg _)) ht_pos.le)
        (sq_nonneg _)
    rcases lt_or_ge (rhat_u (w ω.1)) r₀ with hsmall | hlarge
    · have hsq : (rhat_u (w ω.1)) ^ 2 ≤ t ^ 4 / (n : ℝ) := by
        have hle : (rhat_u (w ω.1)) ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hrhat_ω hsmall.le 2
        refine hle.trans_eq ?_
        dsimp [r₀]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      have hmax : t ^ 4 / (n : ℝ) ≤
          max (wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
                (g₀ (w ω.1)) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat_u (w ω.1)))
              (t ^ 4 / (n : ℝ)) := le_max_right _ _
      change (rhat_u (w ω.1)) ^ 2 ≤ _
      linarith
    · simp only [Bad₁_u, Bad₂_u, Bad₃_u, Hr₀, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and,
        not_lt] at h1 h2 h3
      have h1' := h1 hlarge; have h2' := h2 hlarge; have h3' := h3 hlarge
      have hbasic : (rhat_u (w ω.1)) ^ 2 ≤
          projNoiseComplexity x F (w ω.1) fproj (rhat_u (w ω.1)) :=
        estError_sq_le_projNoiseComplexity (F := F) (w := w ω.1) hFirm (hg₀ (w ω.1))
      have hshift := projRademacherComplexity_le_idealWildComplexity_add
        (w := w ω.1) (ε := ω.2) hfproj (mul_nonneg hα_pos.le hrhat_ω)
        (le_rfl : empNorm x (g₀ (w ω.1) - fproj) ≤ rhat_u (w ω.1))
      have hrad_le : α * rhat_u (w ω.1) + rhat_u (w ω.1) ≤ (2 + 1 / t) * rhat_u (w ω.1) := by
        have hcoeff : α + 1 ≤ 2 + 1 / t := by
          dsimp [α]; linarith [one_div_le_one_div_of_le ht_pos (by linarith : t ≤ 6 * t)]
        calc
          α * rhat_u (w ω.1) + rhat_u (w ω.1) = (α + 1) * rhat_u (w ω.1) := by ring
          _ ≤ (2 + 1 / t) * rhat_u (w ω.1) := mul_le_mul_of_nonneg_right hcoeff hrhat_ω
      have hideal_mono :
          idealWildComplexity x F (w ω.1) (g₀ (w ω.1)) ω.2
            (α * rhat_u (w ω.1) + rhat_u (w ω.1)) ≤
          idealWildComplexity x F (w ω.1) (g₀ (w ω.1)) ω.2
            ((2 + 1 / t) * rhat_u (w ω.1)) :=
        idealWildComplexity_mono (hg₀ (w ω.1))
          (add_nonneg (mul_nonneg hα_pos.le hrhat_ω) hrhat_ω) hrad_le
      have hlem4 := idealWildComplexity_le_wildComplexity_add_pilotError
        x F fstar (g₀ (w ω.1)) (ftil ω.1) (w ω.1) ω.2 (hg₀ (w ω.1)) hR_nonneg
      have hcoeff_sum :
          ((57 / 25 : ℝ) * vecInfNorm (w ω.1) / t) * (rhat_u (w ω.1)) ^ 2 +
            ((19 / 9 : ℝ) * vecInfNorm (w ω.1) / t) * (rhat_u (w ω.1)) ^ 2 +
            ((153 / 100 : ℝ) * vecInfNorm (w ω.1) / t) * (rhat_u (w ω.1)) ^ 2 ≤
          (6 * vecInfNorm (w ω.1) / t) * (rhat_u (w ω.1)) ^ 2 := by
        have hsum_le : (57 / 25 : ℝ) + 19 / 9 + 153 / 100 ≤ 6 := by norm_num
        have heq_sum :
            ((57 / 25 : ℝ) * vecInfNorm (w ω.1) / t) * (rhat_u (w ω.1)) ^ 2 +
              ((19 / 9 : ℝ) * vecInfNorm (w ω.1) / t) * (rhat_u (w ω.1)) ^ 2 +
              ((153 / 100 : ℝ) * vecInfNorm (w ω.1) / t) * (rhat_u (w ω.1)) ^ 2 =
            (((57 / 25 : ℝ) + 19 / 9 + 153 / 100) * vecInfNorm (w ω.1) / t) *
              (rhat_u (w ω.1)) ^ 2 := by ring
        rw [heq_sum]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsum_le (vecInfNorm_nonneg _)) ht_pos.le)
          (sq_nonneg _)
      have hmax :
          wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
            (g₀ (w ω.1)) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat_u (w ω.1)) ≤
          max (wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
                (g₀ (w ω.1)) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat_u (w ω.1)))
              (t ^ 4 / (n : ℝ)) := le_max_left _ _
      change (rhat_u (w ω.1)) ^ 2 ≤ _
      linarith

/-- General-noise finite-grid guarantee for master-bound parameter selection under
`IsIndepSymmetricNoise μ w` for compact convex classes and
firmly non-expansive coordinatewise measurable estimators, localized on the event
$6 \|w\|_\infty < t$. -/
theorem measureReal_estError_masterBoundSelected_finset_le_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Γ : Type*} (hn : 0 < n) (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ))
    (hF : ∀ γ ∈ Gammas, Convex ℝ (F γ))
    (hK : ∀ γ ∈ Gammas, IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F γ))
    (M : Γ → (Fin n → ℝ) → (X → ℝ)) (fstar : X → ℝ)
    (hM : ∀ γ ∈ Gammas, IsFirmlyNonExpansiveAround x (M γ) fstar)
    (hM_mem : ∀ γ ∈ Gammas, ∀ y : Fin n → ℝ, M γ y ∈ F γ)
    (hM_meas : ∀ γ ∈ Gammas, ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M γ y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (ftil : Γ → Ω → (X → ℝ))
    (fwild : Γ → Ω → RademacherVec n → (X → ℝ)) (ρ : Γ → Ω → RademacherVec n → ℝ)
    (hρ : ∀ γ ∈ Gammas, ∀ ω ε, 0 < ρ γ ω ε)
    (hwild : ∀ γ ∈ Gammas, ∀ ω ε, IsConstrainedLeastSquaresEst x (F γ)
      (wildResponse x (fun i ↦ fstar (x i) + w ω i)
        (M γ (fun i ↦ fstar (x i) + w ω i)) (ftil γ ω) (ρ γ ω ε) ε)
      (fwild γ ω ε))
    (γ_wild : Ω → RademacherVec n → Γ)
    (hsel : ∀ ω ε, IsMasterBoundSelectedParam x (Gammas : Set Γ) F
      (fun i ↦ fstar (x i) + w ω i)
      (fun γ ↦ M γ (fun i ↦ fstar (x i) + w ω i))
      (fun γ ↦ ftil γ ω) (fun γ ↦ fwild γ ω ε) ε (γ_wild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | 6 * vecInfNorm (w ω.1) < t →
          ∀ γ ∈ Gammas,
            let gw := γ_wild ω.1 ω.2
            let y := fun i ↦ fstar (x i) + w ω.1 i
            let fproj_gw := M gw (fun i ↦ fstar (x i))
            let fhat_gw := M gw y
            let rhat := empNorm x (fhat_gw - fproj_gw)
            let α := 1 - 6 * vecInfNorm (w ω.1) / t
            rhat ≤ ((1 + 1 / (2 * t)) / α) *
                masterBoundB x (F γ) y (M γ y) (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 +
              Real.sqrt ((t ^ 4 / (n : ℝ) +
                pilotError x (F gw) fstar fhat_gw (ftil gw ω.1) ω.2
                  ((2 + 1 / t) * rhat)) / α)} := by
  classical
  have ht_pos : 0 < t := by linarith
  have hα_nonneg : 0 ≤ (1 : ℝ) + 1 / (6 * t) := by positivity
  let G : Γ → Set (Ω × RademacherVec n) := fun γ ↦
    {ω | let fproj := M γ (fun i ↦ fstar (x i))
      let fhat := M γ (fun i ↦ fstar (x i) + w ω.1 i)
      let rhat := empNorm x (fhat - fproj)
      rhat ^ 2 ≤
        max (wildComplexity x (F γ) (fun i ↦ fstar (x i) + w ω.1 i)
              fhat (ftil γ ω.1) ω.2 ((2 + 1 / t) * rhat))
            (t ^ 4 / (n : ℝ)) +
          (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
          pilotError x (F γ) fstar fhat (ftil γ ω.1) ω.2 ((2 + 1 / t) * rhat)}
  have hbad : ∀ γ : Γ, ∃ Bad : Set (Ω × RademacherVec n),
      γ ∈ Gammas →
        (μ.prod (rademacherMeasure n)).real Bad ≤ 2 * Real.exp (-(t ^ 2)) ∧ (G γ)ᶜ ⊆ Bad := by
    intro γ
    by_cases hγ : γ ∈ Gammas
    · have hg₀_meas : ∀ i : Fin n,
          Measurable (fun u : Fin n → ℝ ↦ M γ (fun j ↦ fstar (x j) + u j) (x i)) :=
        fun i ↦ measurable_comp_shift_mb x (hM_meas γ hγ) fstar i
      have hrhat_meas : Measurable (fun u : Fin n → ℝ ↦
          empNorm x (M γ (fun i ↦ fstar (x i) + u i) - M γ (fun i ↦ fstar (x i)))) :=
        measurable_empNorm_sub_mb x hg₀_meas (M γ (fun i ↦ fstar (x i)))
      have hrhat_nonneg : ∀ u : Fin n → ℝ,
          0 ≤ empNorm x (M γ (fun i ↦ fstar (x i) + u i) - M γ (fun i ↦ fstar (x i))) :=
        fun _ ↦ empNorm_nonneg x _
      obtain ⟨Bad, hmeas_le, hsub⟩ := exists_badEvent_estError_of_meas hn x (F γ) (M γ) fstar
        (hM γ hγ) hw (ftil γ) ht (hM_mem γ hγ) hg₀_meas hrhat_meas
        (measurable_projNoiseComplexity_comp x (F γ) (hK γ hγ) (hM_mem γ hγ _)
          measurable_id hrhat_meas hrhat_nonneg)
        (fun ε ↦ measurable_projRademacherComplexity_comp x (F γ) (hK γ hγ) (hM_mem γ hγ _) ε
          measurable_id (hrhat_meas.const_mul _) (fun u ↦ mul_nonneg hα_nonneg (hrhat_nonneg u)))
      exact ⟨Bad, fun _ ↦ ⟨hmeas_le, hsub⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hγ⟩
  choose Bad hBad_spec using hbad
  have hinter := measureReal_biInter_ge_of_compl_subset' Gammas G Bad
    (fun γ hγ ↦ (hBad_spec γ hγ).2) (fun γ hγ ↦ (hBad_spec γ hγ).1)
  have hrew : 1 - 2 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) =
      1 - (Gammas.card : ℝ) * (2 * Real.exp (-(t ^ 2))) := by ring
  rw [hrew]
  refine hinter.trans (measureReal_mono ?_)
  intro ω hω hnoise γ hγ
  have hsel_ω := hsel ω.1 ω.2
  have hgw := hsel_ω.1
  have hcomp_ω : ω ∈ G (γ_wild ω.1 ω.2) := Set.mem_iInter₂.mp hω _ hgw
  simp only [G, Set.mem_ofPred_eq] at hcomp_ω
  have hrefit_ω := estError_sq_le_max_wildRefit_of_le_max_wildComplexity hn x (F (γ_wild ω.1 ω.2))
    fstar (M (γ_wild ω.1 ω.2) (fun i ↦ fstar (x i)))
    (M (γ_wild ω.1 ω.2) (fun i ↦ fstar (x i) + w ω.1 i)) (ftil (γ_wild ω.1 ω.2) ω.1)
    (fwild (γ_wild ω.1 ω.2) ω.1 ω.2) (w ω.1) ω.2 (hF _ hgw) (hM_mem _ hgw _) (hρ _ hgw ω.1 ω.2)
    (hwild _ hgw ω.1 ω.2) ht_pos hcomp_ω
  have hlin_ω := estError_le_masterBound_of_sq_le_max_wildRefit x (F (γ_wild ω.1 ω.2)) fstar
    (M (γ_wild ω.1 ω.2) (fun i ↦ fstar (x i)))
    (M (γ_wild ω.1 ω.2) (fun i ↦ fstar (x i) + w ω.1 i)) (ftil (γ_wild ω.1 ω.2) ω.1)
    (fwild (γ_wild ω.1 ω.2) ω.1 ω.2) (w ω.1) ω.2 (hF _ hgw) (hM_mem _ hgw _) ht_pos hnoise
    hrefit_ω
  exact estError_masterBoundSelected_le x (Gammas : Set Γ) F fstar
    (fun γ' ↦ M γ' (fun i ↦ fstar (x i)))
    (fun γ' ↦ M γ' (fun i ↦ fstar (x i) + w ω.1 i))
    (fun γ' ↦ ftil γ' ω.1) (fun γ' ↦ fwild γ' ω.1 ω.2) (w ω.1) ω.2 ht_pos hnoise hsel_ω
    hlin_ω hγ

/-- Convex constrained least-squares specialization of
`measureReal_estError_masterBoundSelected_finset_le_of_isIndepSymmetricNoise`. -/
theorem measureReal_estError_masterBoundSelected_finset_le_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Γ : Type*} (hn : 0 < n) (x : Fin n → X) (Gammas : Finset Γ) (F : Γ → Set (X → ℝ))
    (hF : ∀ γ ∈ Gammas, Convex ℝ (F γ))
    (M : Γ → (Fin n → ℝ) → (X → ℝ))
    (hM : ∀ γ ∈ Gammas, ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x (F γ) y (M γ y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w) (fstar : X → ℝ)
    (ftil : Γ → Ω → (X → ℝ))
    (fwild : Γ → Ω → RademacherVec n → (X → ℝ)) (ρ : Γ → Ω → RademacherVec n → ℝ)
    (hρ : ∀ γ ∈ Gammas, ∀ ω ε, 0 < ρ γ ω ε)
    (hwild : ∀ γ ∈ Gammas, ∀ ω ε, IsConstrainedLeastSquaresEst x (F γ)
      (wildResponse x (fun i ↦ fstar (x i) + w ω i)
        (M γ (fun i ↦ fstar (x i) + w ω i)) (ftil γ ω) (ρ γ ω ε) ε)
      (fwild γ ω ε))
    (γ_wild : Ω → RademacherVec n → Γ)
    (hsel : ∀ ω ε, IsMasterBoundSelectedParam x (Gammas : Set Γ) F
      (fun i ↦ fstar (x i) + w ω i)
      (fun γ ↦ M γ (fun i ↦ fstar (x i) + w ω i))
      (fun γ ↦ ftil γ ω) (fun γ ↦ fwild γ ω ε) ε (γ_wild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | 6 * vecInfNorm (w ω.1) < t →
          ∀ γ ∈ Gammas,
            let gw := γ_wild ω.1 ω.2
            let y := fun i ↦ fstar (x i) + w ω.1 i
            let fproj_gw := M gw (fun i ↦ fstar (x i))
            let fhat_gw := M gw y
            let rhat := empNorm x (fhat_gw - fproj_gw)
            let α := 1 - 6 * vecInfNorm (w ω.1) / t
            rhat ≤ ((1 + 1 / (2 * t)) / α) *
                masterBoundB x (F γ) y (M γ y) (ftil γ ω.1) (fwild γ ω.1 ω.2) ω.2 +
              Real.sqrt ((t ^ 4 / (n : ℝ) +
                pilotError x (F gw) fstar fhat_gw (ftil gw ω.1) ω.2
                  ((2 + 1 / t) * rhat)) / α)} := by
  classical
  have ht_pos : 0 < t := by linarith
  have hα_pos : 0 < (1 : ℝ) + 1 / (6 * t) := by positivity
  let G : Γ → Set (Ω × RademacherVec n) := fun γ ↦
    {ω | let fproj := M γ (fun i ↦ fstar (x i))
      let fhat := M γ (fun i ↦ fstar (x i) + w ω.1 i)
      let rhat := empNorm x (fhat - fproj)
      rhat ^ 2 ≤
        max (wildComplexity x (F γ) (fun i ↦ fstar (x i) + w ω.1 i)
              fhat (ftil γ ω.1) ω.2 ((2 + 1 / t) * rhat))
            (t ^ 4 / (n : ℝ)) +
          (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
          pilotError x (F γ) fstar fhat (ftil γ ω.1) ω.2 ((2 + 1 / t) * rhat)}
  have hbad : ∀ γ : Γ, ∃ Bad : Set (Ω × RademacherVec n),
      γ ∈ Gammas →
        (μ.prod (rademacherMeasure n)).real Bad ≤ 2 * Real.exp (-(t ^ 2)) ∧ (G γ)ᶜ ⊆ Bad := by
    intro γ
    by_cases hγ : γ ∈ Gammas
    · let fproj := M γ (fun i ↦ fstar (x i))
      have hfproj : fproj ∈ F γ := (hM γ hγ _).1
      have hFirm := isFirmlyNonExpansiveAround_of_convex_constrainedLeastSquares fstar
        (hF γ hγ) (hM γ hγ)
      have hrhat_cont : Continuous (fun u : Fin n → ℝ ↦
          empNorm x (M γ (fun i ↦ fstar (x i) + u i) - fproj)) :=
        continuous_empNorm_constrainedLeastSquares x (hF γ hγ) (hM γ hγ) fstar fproj
      obtain ⟨Bad, hmeas_le, hsub⟩ := exists_badEvent_estError_of_meas hn x (F γ) (M γ) fstar
        hFirm hw (ftil γ) ht (fun _ ↦ (hM γ hγ _).1)
        (fun i ↦ (continuous_eval_constrainedLeastSquares x (hF γ hγ) (hM γ hγ) fstar i).measurable)
        hrhat_cont.measurable
        (continuous_projNoiseComplexity_comp x (F γ) (hF γ hγ) hfproj hrhat_cont
          (fun _ ↦ empNorm_nonneg x _)).measurable
        (fun ε ↦ (continuous_projRademacherComplexity_comp x (F γ) (hF γ hγ) hfproj ε
          (continuous_const.mul hrhat_cont)
          (fun _ ↦ mul_nonneg hα_pos.le (empNorm_nonneg x _))).measurable)
      exact ⟨Bad, fun _ ↦ ⟨hmeas_le, hsub⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hγ⟩
  choose Bad hBad_spec using hbad
  have hinter := measureReal_biInter_ge_of_compl_subset' Gammas G Bad
    (fun γ hγ ↦ (hBad_spec γ hγ).2) (fun γ hγ ↦ (hBad_spec γ hγ).1)
  have hrew : 1 - 2 * (Gammas.card : ℝ) * Real.exp (-(t ^ 2)) =
      1 - (Gammas.card : ℝ) * (2 * Real.exp (-(t ^ 2))) := by ring
  rw [hrew]
  refine hinter.trans (measureReal_mono ?_)
  intro ω hω hnoise γ hγ
  have hsel_ω := hsel ω.1 ω.2
  have hgw := hsel_ω.1
  have hcomp_ω : ω ∈ G (γ_wild ω.1 ω.2) := Set.mem_iInter₂.mp hω _ hgw
  simp only [G, Set.mem_ofPred_eq] at hcomp_ω
  have hrefit_ω := estError_sq_le_max_wildRefit_of_le_max_wildComplexity hn x (F (γ_wild ω.1 ω.2))
    fstar (M (γ_wild ω.1 ω.2) (fun i ↦ fstar (x i)))
    (M (γ_wild ω.1 ω.2) (fun i ↦ fstar (x i) + w ω.1 i)) (ftil (γ_wild ω.1 ω.2) ω.1)
    (fwild (γ_wild ω.1 ω.2) ω.1 ω.2) (w ω.1) ω.2 (hF _ hgw) (hM _ hgw _).1 (hρ _ hgw ω.1 ω.2)
    (hwild _ hgw ω.1 ω.2) ht_pos hcomp_ω
  have hlin_ω := estError_le_masterBound_of_sq_le_max_wildRefit x (F (γ_wild ω.1 ω.2)) fstar
    (M (γ_wild ω.1 ω.2) (fun i ↦ fstar (x i)))
    (M (γ_wild ω.1 ω.2) (fun i ↦ fstar (x i) + w ω.1 i)) (ftil (γ_wild ω.1 ω.2) ω.1)
    (fwild (γ_wild ω.1 ω.2) ω.1 ω.2) (w ω.1) ω.2 (hF _ hgw) (hM _ hgw _).1 ht_pos hnoise
    hrefit_ω
  exact estError_masterBoundSelected_le x (Gammas : Set Γ) F fstar
    (fun γ' ↦ M γ' (fun i ↦ fstar (x i)))
    (fun γ' ↦ M γ' (fun i ↦ fstar (x i) + w ω.1 i))
    (fun γ' ↦ ftil γ' ω.1) (fun γ' ↦ fwild γ' ω.1 ω.2) (w ω.1) ω.2 ht_pos hnoise hsel_ω
    hlin_ω hγ

/-! ### 2. NRSFM nuclear-norm radius selection -/

/-- End-to-end Gaussian NRSFM finite-grid radius selection guarantee: over a finite grid
`RGrid : Finset ℝ` of candidate nuclear-norm radii under independent centered Gaussian observation
noise $W_{ij} \sim \mathcal{N}(0, v_{ij})$, wild risk selection achieves the oracle MSE across
`RGrid` up to the oracle wild-optimism gap and deviation/pilot errors with probability at least
$1 - 4 |\mathrm{RGrid}| e^{-t^2}$. -/
theorem measureReal_nrsfm_radiusSelected_le_oracle_finset
    {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (R : Matrix (Fin (2 * m)) (Fin (3 * m)) ℝ)
    (RGrid : Finset ℝ)
    (SHatMap : ℝ → Matrix (Fin (2 * m)) (Fin p) ℝ → Matrix (Fin (3 * m)) (Fin p) ℝ)
    (hSHat : ∀ rNuc ∈ RGrid, ∀ Y, IsNrsfmNuclearNormEst R Y rNuc (SHatMap rNuc Y))
    (v : Fin (2 * m * p) → ℝ≥0) (SStar : Matrix (Fin (3 * m)) (Fin p) ℝ)
    (ftil : ℝ → (Fin (2 * m * p) → ℝ) → (Fin (2 * m) × Fin p → ℝ))
    (fwild : ℝ → (Fin (2 * m * p) → ℝ) → RademacherVec (2 * m * p) →
      (Fin (2 * m) × Fin p → ℝ))
    (ρ : ℝ → (Fin (2 * m * p) → ℝ) → RademacherVec (2 * m * p) → ℝ)
    (r : ℝ → ℝ) (hr : ∀ rNuc ∈ RGrid, 0 ≤ r rNuc)
    (r_opt : (Fin (2 * m * p) → ℝ) → ℝ)
    (r_wild : (Fin (2 * m * p) → ℝ) → RademacherVec (2 * m * p) → ℝ)
    (horacle : ∀ w,
      let x := nrsfmGrid m p
      let fstar := fun ij : Fin (2 * m) × Fin p ↦ (R * SStar) ij.1 ij.2
      IsOracleTuningParam x (RGrid : Set ℝ) fstar
        (fun rNuc ↦ nrsfmPredMap R (SHatMap rNuc) (fun k ↦ fstar (x k) + w k)) (r_opt w))
    (hsel : ∀ w ε,
      let x := nrsfmGrid m p
      let y := fun k ↦ (R * SStar) (x k).1 (x k).2 + w k
      IsWildSelectedParam x (RGrid : Set ℝ) y
        (fun rNuc ↦ nrsfmPredMap R (SHatMap rNuc) y)
        (fun rNuc ↦ ftil rNuc w) (fun rNuc ↦ fwild rNuc w ε) ε (r_wild w ε))
    {t : ℝ} (ht : 0 ≤ t) :
    let x := nrsfmGrid m p
    let fstar := fun ij : Fin (2 * m) × Fin p ↦ (R * SStar) ij.1 ij.2
    let fproj := fun rNuc ↦ nrsfmPredMap R (SHatMap rNuc) (fun k ↦ fstar (x k))
    1 - 4 * (RGrid.card : ℝ) * Real.exp (-(t ^ 2)) ≤
      ((Measure.pi fun i ↦ gaussianReal 0 (v i)).prod (rademacherMeasure (2 * m * p))).real
        {ω | let rw := r_wild ω.1 ω.2
          let ro := r_opt ω.1
          let y := fun k ↦ fstar (x k) + ω.1 k
          let fhat_rw := nrsfmPredMap R (SHatMap rw) y
          let fhat_ro := nrsfmPredMap R (SHatMap ro) y
          (empNorm x (fhat_rw - fproj rw) ≤ r rw ∧ 0 < ρ rw ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x (nrsfmPredClass R rw)
              (wildResponse x y fhat_rw (ftil rw ω.1) (ρ rw ω.1 ω.2) ω.2)
              (fwild rw ω.1 ω.2) ∧
            2 * r rw ≤ empNorm x (fwild rw ω.1 ω.2 - fhat_rw)) →
          popExcessRisk x fstar fhat_rw ≤
            popExcessRisk x fstar fhat_ro +
              2 * (wildOptimism x y fhat_ro (ftil ro ω.1) (fwild ro ω.1 ω.2) ω.2 -
                trueOptimism x ω.1 fstar fhat_ro) +
              2 * (probDeviationTerm x ω.1 fstar (fproj rw) (r rw) t +
                pilotError x (nrsfmPredClass R rw) fstar fhat_rw (ftil rw ω.1) ω.2
                  (2 * r rw))} := by
  dsimp only
  have hF : ∀ rNuc ∈ RGrid, Convex ℝ (nrsfmPredClass (p := p) R rNuc) :=
    fun rNuc _ ↦ convex_nrsfmPredClass (p := p) R rNuc
  have hM : ∀ rNuc ∈ RGrid, ∀ y : Fin (2 * m * p) → ℝ,
      IsConstrainedLeastSquaresEst (nrsfmGrid m p) (nrsfmPredClass R rNuc) y
        (nrsfmPredMap R (SHatMap rNuc) y) :=
    fun rNuc hrNuc y ↦
      isConstrainedLeastSquaresEst_nrsfmPredMap hm hp R rNuc (SHatMap rNuc) (hSHat rNuc hrNuc) y
  exact measureReal_popExcessRisk_wildSelected_le_oracle_finset_clse_of_isIndepSymmetricNoise
    (nrsfmGrid m p) RGrid (nrsfmPredClass R) hF (fun rNuc ↦ nrsfmPredMap R (SHatMap rNuc)) hM
    (isIndepSymmetricNoise_pi_gaussianReal v) (fun ij ↦ (R * SStar) ij.1 ij.2)
    (fun rNuc ↦ nrsfmPredMap R (SHatMap rNuc) (fun k ↦ (R * SStar) (nrsfmGrid m p k).1
      (nrsfmGrid m p k).2))
    (fun rNuc hrNuc ↦ (hM rNuc hrNuc _).1) ftil fwild ρ r hr r_opt r_wild horacle hsel ht

end Papers.arxiv_2506_21460
