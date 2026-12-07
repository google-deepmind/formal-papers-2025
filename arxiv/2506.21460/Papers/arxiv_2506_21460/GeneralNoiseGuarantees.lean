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

public import Papers.arxiv_2506_21460.Measurability
public import Papers.arxiv_2506_21460.WildOptimismBound
public import Papers.arxiv_2506_21460.EstimationErrorBound

/-!
# General-Noise Guarantees for Wild Optimism and Estimation Error

This module lifts the Rademacher conditional guarantees of Martin J. Wainwright, *"Wild refitting
for black box prediction"* (`arXiv:2506.21460v2`), from fixed-amplitude sign-randomization spaces to
arbitrary probability spaces $(\Omega, \mu)$ carrying independent, coordinatewise zero-symmetric
observation noise `IsIndepSymmetricNoise μ w` (allowing arbitrary heteroskedastic, Gaussian, or
heavy-tailed Student-$t$ distributions with zero moment assumptions).

Using the upper semicontinuity and Borel measurability developed in
`Papers.arxiv_2506_21460.Measurability`, Lemma 3(b), Theorem 1, and Theorem 2(a) hold for
arbitrary coordinatewise Borel-measurable estimators $\mathcal{M} : \mathbb{R}^n \to \mathcal{F}$
into classes $\mathcal{F}$ with compact design-point evaluation image without convexity of
$\mathcal{F}$ or constrained least-squares optimality of $\mathcal{M}$ (with Theorem 2(a)
requiring only `IsFirmlyNonExpansiveAround`, and Theorem 2(b) adding convexity of $\mathcal{F}$
with an explicit zero-radius guard at $r_{\mathrm{wild}} = 0$). Specialized
`*_clse_of_isIndepSymmetricNoise` corollaries remain available when $\mathcal{F}$ is convex and
$\mathcal{M}$ is everywhere constrained least-squares without explicit compactness or measurability
hypotheses.

## Main declarations

- General-noise lower Rademacher concentration of idealized wild complexity (Lemma 3, in
  `Papers.arxiv_2506_21460`):
  `measureReal_expected_idealWildComplexity_le_of_isIndepSymmetricNoise`,
  `measureReal_expected_idealWildComplexity_le_clse_of_isIndepSymmetricNoise`.
- General-noise wild optimism and fixed-design excess risk bounds (Theorem 1, in
  `Papers.arxiv_2506_21460`):
  `measureReal_trueOptimism_le_wildOptimism_on_event_of_isIndepSymmetricNoise`,
  `measureReal_trueOptimism_le_wildOptimism_on_event_clse_of_isIndepSymmetricNoise`,
  `measureReal_popExcessRisk_le_wildOptimism_on_event_of_isIndepSymmetricNoise`,
  `measureReal_popExcessRisk_le_wildOptimism_on_event_clse_of_isIndepSymmetricNoise`.
- General-noise statistical estimation error bounds via wild complexity and wild refitting
  (Theorem 2, in `Papers.arxiv_2506_21460`):
  `measureReal_estError_sq_le_max_wildComplexity_of_isIndepSymmetricNoise`,
  `measureReal_estError_sq_le_max_wildComplexity_clse_of_isIndepSymmetricNoise`,
  `measureReal_estError_sq_le_max_wildRefit_of_isIndepSymmetricNoise`,
  `measureReal_estError_sq_le_max_wildRefit_clse_of_isIndepSymmetricNoise`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 3.1.1: general independent, coordinatewise symmetric noise
    condition with arbitrary heteroskedastic / heavy-tailed marginals and compact constraint sets.
  - Section 3.2 and Section 5.1: Lemma 3 and Theorem 1 under general
    independent symmetric noise without convexity or constrained-LS assumptions on $\mathcal{M}$.
  - Section 3.3: Theorem 2
    under general independent symmetric noise (`IsFirmlyNonExpansiveAround` for (8a) and convexity
    for (8b)).

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2506_21460

private lemma measurableSet_of_finite' {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (s : Set Ω) : MeasurableSet s :=
  (Set.toFinite s).measurableSet

private lemma measurableSet_lt_prod_rademacher {n : ℕ}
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

private lemma measurable_comp_shift {X : Type*} {n : ℕ} (x : Fin n → X)
    {M : (Fin n → ℝ) → (X → ℝ)}
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    (fstar : X → ℝ) (i : Fin n) :
    Measurable (fun u : Fin n → ℝ ↦ M (fun j ↦ fstar (x j) + u j) (x i)) := by
  have hshift : Measurable (fun (u : Fin n → ℝ) (j : Fin n) ↦ fstar (x j) + u j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
  exact (hM_meas i).comp hshift

private lemma measurable_empNorm_sub {X : Type*} {n : ℕ} (x : Fin n → X)
    {g : (Fin n → ℝ) → (X → ℝ)} (hg_meas : ∀ i : Fin n, Measurable (fun u ↦ g u (x i)))
    (fproj : X → ℝ) :
    Measurable (fun u : Fin n → ℝ ↦ empNorm x (g u - fproj)) := by
  change Measurable (fun u : Fin n → ℝ ↦
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (g u (x i) - fproj (x i)) ^ 2))
  refine Measurable.sqrt (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _)
  exact ((hg_meas i).sub measurable_const).pow_const 2

/-! ### 1. General-noise Lemma 3(b) and Theorem 1 -/

private lemma measureReal_expected_idealWildComplexity_le_of_meas
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (M : (Fin n → ℝ) → (X → ℝ))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w) (fstar : X → ℝ)
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hg₀_mem : ∀ u : Fin n → ℝ, M (fun i ↦ fstar (x i) + u i) ∈ F)
    (hmeas_ideal : ∀ ε : RademacherVec n,
      Measurable (fun u : Fin n → ℝ ↦
        idealWildComplexity x F u (M (fun i ↦ fstar (x i) + u i)) ε R)) :
    1 - Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          ∫ ε', idealWildComplexity x F (w ω.1) fhat ε' R ∂(rademacherMeasure n) ≤
            idealWildComplexity x F (w ω.1) fhat ω.2 R +
              R * (2 * vecInfNorm (w ω.1) * t / Real.sqrt (n : ℝ))} := by
  let g₀ : (Fin n → ℝ) → (X → ℝ) := fun u ↦ M (fun i ↦ fstar (x i) + u i)
  have hmeas_exp : Measurable (fun u : Fin n → ℝ ↦
      ∫ ε', idealWildComplexity x F u (g₀ u) ε' R ∂(rademacherMeasure n)) := by
    have heq : (fun u : Fin n → ℝ ↦
        ∫ ε', idealWildComplexity x F u (g₀ u) ε' R ∂(rademacherMeasure n)) =
      fun u ↦ ∑ ε' : RademacherVec n,
        (rademacherMeasure n).real {ε'} * idealWildComplexity x F u (g₀ u) ε' R := by
      ext u
      simp_rw [← smul_eq_mul]
      exact integral_fintype Integrable.of_finite
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun ε' _ ↦ (hmeas_ideal ε').const_mul _
  let B : Set ((Fin n → ℝ) × RademacherVec n) :=
    {p | idealWildComplexity x F p.1 (g₀ p.1) p.2 R +
        R * (2 * vecInfNorm p.1 * t / Real.sqrt (n : ℝ)) <
      ∫ ε', idealWildComplexity x F p.1 (g₀ p.1) ε' R ∂(rademacherMeasure n)}
  have hB : MeasurableSet B :=
    measurableSet_lt_prod_rademacher
      (fun ε ↦ (hmeas_ideal ε).add
        (measurable_const.mul
          (((continuous_vecInfNorm.measurable.const_mul _).mul_const _).div_const _)))
      (fun _ ↦ hmeas_exp)
  have hprob : (μ.prod (rademacherMeasure n)).real {ω | (w ω.1, ω.2) ∈ B} ≤
      Real.exp (-(t ^ 2)) := by
    refine measureReal_prod_rademacher_le_of_isIndepSymmetricNoise hw hB fun wMag ↦ ?_
    let S : Set (RademacherVec n × RademacherVec n) :=
      {ω | ∫ ε', idealWildComplexity x F (signedNoise wMag ω.1)
            (g₀ (signedNoise wMag ω.1)) ε' R ∂(rademacherMeasure n) ≤
          idealWildComplexity x F (signedNoise wMag ω.1)
            (g₀ (signedNoise wMag ω.1)) ω.2 R +
            R * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}
    have hset :
        {ω : RademacherVec n × RademacherVec n |
          ((fun i ↦ ProbabilityTheory.rademacherSign (ω.1 i) * wMag i), ω.2) ∈ B} = Sᶜ := by
      ext ω
      change (signedNoise wMag ω.1, ω.2) ∈ B ↔ ω ∈ Sᶜ
      simp [S, B, vecInfNorm_signedNoise]
    rw [hset, measureReal_compl_le_iff (measurableSet_of_finite' S)]
    exact measureReal_joint_expected_idealWildComplexity_le x F wMag
      (fun εw ↦ g₀ (signedNoise wMag εw)) (fun εw ↦ hg₀_mem _) (fun _ ↦ R) (fun _ ↦ hR) ht
  refine one_sub_le_measureReal_of_compl_subset ?_ hprob
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
  exact hω

/-- Lower Rademacher concentration of $W_n^{\mathrm{ideal}}(R)$ under general independent symmetric
observation noise `IsIndepSymmetricNoise μ w` for any coordinatewise measurable estimator
$\mathcal{M} : \mathbb{R}^n \to \mathcal{F}$ into a class $\mathcal{F}$ with compact design-point
evaluation image (without convexity of $\mathcal{F}$ or constrained least-squares optimality): for
any $R \ge 0$ and $t \ge 0$, with probability at least $1 - e^{-t^2}$ under
$\mu \otimes \mathrm{rademacherMeasure}(n)$,
$\mathbb{E}_\varepsilon[W_n^{\mathrm{ideal}}(R)] \le W_n^{\mathrm{ideal}}(R) +
R \frac{2 \|w\|_\infty t}{\sqrt{n}}$. -/
theorem measureReal_expected_idealWildComplexity_le_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ))
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    (M : (Fin n → ℝ) → (X → ℝ)) (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w) (fstar : X → ℝ)
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          ∫ ε', idealWildComplexity x F (w ω.1) fhat ε' R ∂(rademacherMeasure n) ≤
            idealWildComplexity x F (w ω.1) fhat ω.2 R +
              R * (2 * vecInfNorm (w ω.1) * t / Real.sqrt (n : ℝ))} :=
  measureReal_expected_idealWildComplexity_le_of_meas x F M hw fstar hR ht
    (fun _ ↦ hM_mem _) fun ε ↦
      measurable_idealWildComplexity_comp x F hK (fun _ ↦ hM_mem _)
        (fun i ↦ measurable_comp_shift x hM_meas fstar i)
        measurable_id measurable_const (fun _ ↦ hR) ε

/-- Convex constrained least-squares specialization of
`measureReal_expected_idealWildComplexity_le_of_isIndepSymmetricNoise`, requiring no explicit
compactness or measurability assumptions beyond `Convex ℝ F` and global constrained least-squares
optimality of `M`. -/
theorem
    measureReal_expected_idealWildComplexity_le_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (M : (Fin n → ℝ) → (X → ℝ)) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w) (fstar : X → ℝ)
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          ∫ ε', idealWildComplexity x F (w ω.1) fhat ε' R ∂(rademacherMeasure n) ≤
            idealWildComplexity x F (w ω.1) fhat ω.2 R +
              R * (2 * vecInfNorm (w ω.1) * t / Real.sqrt (n : ℝ))} := by
  let g₀ : (Fin n → ℝ) → (X → ℝ) := fun u ↦ M (fun i ↦ fstar (x i) + u i)
  have hg₀ : ∀ u, g₀ u ∈ F := fun u ↦ (hM _).1
  have hg₀_cont : ∀ u₀ : Fin n → ℝ,
      Tendsto (fun u ↦ empNorm x (g₀ u - g₀ u₀)) (nhds u₀) (nhds 0) := fun u₀ ↦ by
    have hc := continuous_empNorm_constrainedLeastSquares x hF hM fstar (g₀ u₀)
    have hz : empNorm x (g₀ u₀ - g₀ u₀) = 0 := by simp [sub_self, empNorm_zero]
    simpa only [g₀, hz] using (hc.continuousAt (x := u₀)).tendsto
  exact measureReal_expected_idealWildComplexity_le_of_meas x F M hw fstar hR ht hg₀ fun ε ↦
    (continuous_idealWildComplexity_comp x F hF hg₀ hg₀_cont ε hR).measurable

private lemma measureReal_trueOptimism_le_wildOptimism_on_event_of_meas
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
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x F
              (wildResponse x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1)
                (ρ ω.1 ω.2) ω.2)
              (fwild ω.1 ω.2) ∧
            2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
          trueOptimism x (w ω.1) fstar fhat ≤
            wildOptimism x (fun i ↦ fstar (x i) + w ω.1 i)
              fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              (probDeviationTerm x (w ω.1) fstar fproj r t +
                pilotError x F fstar fhat (ftil ω.1) ω.2 (2 * r))} := by
  classical
  let g₀ : (Fin n → ℝ) → (X → ℝ) := fun u ↦ M (fun i ↦ fstar (x i) + u i)
  let g : (Fin n → ℝ) → (X → ℝ) := fun u ↦
    if empNorm x (g₀ u - fproj) ≤ r then g₀ u else fproj
  have hg : ∀ u, g u ∈ F := fun u ↦ by
    dsimp [g]
    split_ifs
    · exact hg₀_mem u
    · exact hfproj
  have hshift_g : ∀ u, empNorm x (g u - fproj) ≤ r := fun u ↦ by
    dsimp [g]
    split_ifs with h
    · exact h
    · rw [sub_self, empNorm_zero]
      exact hr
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
    measurableSet_lt_prod_rademacher
      (fun ε ↦ (hmeas_ideal ε).add (continuous_probDeviationTerm x fstar fproj r t).measurable)
      (fun _ ↦ hmeas_opt)
  have hprob : (μ.prod (rademacherMeasure n)).real {ω | (w ω.1, ω.2) ∈ B} ≤
      4 * Real.exp (-(t ^ 2)) := by
    refine measureReal_prod_rademacher_le_of_isIndepSymmetricNoise hw hB fun wMag ↦ ?_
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
    rw [hset, measureReal_compl_le_iff (measurableSet_of_finite' S)]
    exact measureReal_trueOptimism_le_idealWildComplexity_add x F wMag fstar hfproj
      (fun εw ↦ g (signedNoise wMag εw)) (fun εw ↦ hg _) (fun εw ↦ hshift_g _) ht
  refine one_sub_le_measureReal_of_compl_subset ?_ hprob
  intro ω hω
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

/-- General-noise Theorem 1 (event-localized wild optimism bound under `IsIndepSymmetricNoise`):
for any probability space $(\Omega, \mu)$ where $w$ satisfies `IsIndepSymmetricNoise μ w`, any
class $\mathcal{F}$ with compact design-point evaluation image and $f^\dagger \in \mathcal{F}$, any
coordinatewise Borel-measurable estimator $\mathcal{M} : \mathbb{R}^n \to \mathcal{F}$, and any
$r \ge 0$ and $t \ge 0$, with probability at least $1 - 4 e^{-t^2}$ under
$\mu \otimes \mathrm{rademacherMeasure}(n)$, on the event where $\|\widehat{f} - f^\dagger\|_n \le
r$, $\rho > 0$, $\widehat{f}^{\mathrm{wild}}$ is a constrained least-squares wild refit at scale
$\rho$, and $2 r \le \|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n$, one has
$\mathrm{Opt}^\star(\widehat{f}) \le \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) +
(H_n(t) + A_n(\widetilde{f}; 2 r))$. -/
theorem measureReal_trueOptimism_le_wildOptimism_on_event_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ))
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    (M : (Fin n → ℝ) → (X → ℝ)) (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (ftil : Ω → (X → ℝ)) (fwild : Ω → RademacherVec n → (X → ℝ))
    (ρ : Ω → RademacherVec n → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x F
              (wildResponse x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1)
                (ρ ω.1 ω.2) ω.2)
              (fwild ω.1 ω.2) ∧
            2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
          trueOptimism x (w ω.1) fstar fhat ≤
            wildOptimism x (fun i ↦ fstar (x i) + w ω.1 i)
              fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              (probDeviationTerm x (w ω.1) fstar fproj r t +
                pilotError x F fstar fhat (ftil ω.1) ω.2 (2 * r))} := by
  classical
  let g₀ : (Fin n → ℝ) → (X → ℝ) := fun u ↦ M (fun i ↦ fstar (x i) + u i)
  let g : (Fin n → ℝ) → (X → ℝ) := fun u ↦
    if empNorm x (g₀ u - fproj) ≤ r then g₀ u else fproj
  have hg_mem : ∀ u, g u ∈ F := fun u ↦ by
    dsimp [g]
    split_ifs
    · exact hM_mem _
    · exact hfproj
  have hg₀_meas : ∀ i : Fin n, Measurable (fun u : Fin n → ℝ ↦ g₀ u (x i)) :=
    fun i ↦ measurable_comp_shift x hM_meas fstar i
  have hrhat_meas : Measurable (fun u : Fin n → ℝ ↦ empNorm x (g₀ u - fproj)) :=
    measurable_empNorm_sub x hg₀_meas fproj
  have hg_meas_eval : ∀ i : Fin n, Measurable (fun u : Fin n → ℝ ↦ g u (x i)) := fun i ↦ by
    have heq : (fun u : Fin n → ℝ ↦ g u (x i)) =
        fun u ↦ if empNorm x (g₀ u - fproj) ≤ r then g₀ u (x i) else fproj (x i) := by
      ext u
      dsimp [g]
      split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_le hrhat_meas measurable_const)
      (hg₀_meas i) measurable_const
  exact measureReal_trueOptimism_le_wildOptimism_on_event_of_meas x F M hw fstar hfproj
    ftil fwild ρ hr ht (fun _ ↦ hM_mem _) hg_meas_eval fun ε ↦
      measurable_idealWildComplexity_comp x F hK hg_mem hg_meas_eval measurable_id
        measurable_const (fun _ ↦ by positivity) ε

/-- Convex constrained least-squares specialization of
`measureReal_trueOptimism_le_wildOptimism_on_event_of_isIndepSymmetricNoise`, requiring no explicit
compactness or measurability assumptions beyond `Convex ℝ F` and global constrained least-squares
optimality of `M`. -/
theorem
    measureReal_trueOptimism_le_wildOptimism_on_event_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (M : (Fin n → ℝ) → (X → ℝ)) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (ftil : Ω → (X → ℝ)) (fwild : Ω → RademacherVec n → (X → ℝ))
    (ρ : Ω → RademacherVec n → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x F
              (wildResponse x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1)
                (ρ ω.1 ω.2) ω.2)
              (fwild ω.1 ω.2) ∧
            2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
          trueOptimism x (w ω.1) fstar fhat ≤
            wildOptimism x (fun i ↦ fstar (x i) + w ω.1 i)
              fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              (probDeviationTerm x (w ω.1) fstar fproj r t +
                pilotError x F fstar fhat (ftil ω.1) ω.2 (2 * r))} := by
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
      ext u
      split_ifs <;> rfl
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
      ext u
      split_ifs <;> rfl
    rw [heq]
    have hcont_g₀ : Continuous (fun u : Fin n → ℝ ↦
        idealWildComplexity x F u (g₀ u) ε (2 * r)) :=
      continuous_idealWildComplexity_comp x F hF hg₀_mem hg₀_cont ε (by positivity)
    have hcont_fproj : Continuous (fun u : Fin n → ℝ ↦
        idealWildComplexity x F u fproj ε (2 * r)) :=
      continuous_projRademacherComplexity x F hfproj ε (by positivity)
    exact Measurable.ite (measurableSet_le hrhat_cont.measurable measurable_const)
      hcont_g₀.measurable hcont_fproj.measurable
  exact measureReal_trueOptimism_le_wildOptimism_on_event_of_meas x F M hw fstar hfproj
    ftil fwild ρ hr ht hg₀_mem hg_meas_eval hmeas_ideal

/-- General-noise fixed-design population excess risk upper bound via wild optimism under
`IsIndepSymmetricNoise μ w` for any coordinatewise measurable estimator
$\mathcal{M} : \mathbb{R}^n \to \mathcal{F}$ into a class $\mathcal{F}$ with compact design-point
evaluation image: with probability at least $1 - 4 e^{-t^2}$ under
$\mu \otimes \mathrm{rademacherMeasure}(n)$, on the wild-refit radius event one has
$\overline{\mathcal{E}}(\widehat{f}) \le \widehat{\mathcal{E}}_n(\widehat{f}) +
2 \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) +
2 (H_n(t) + A_n(\widetilde{f}; 2 r))$. -/
theorem measureReal_popExcessRisk_le_wildOptimism_on_event_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ))
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    (M : (Fin n → ℝ) → (X → ℝ)) (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (ftil : Ω → (X → ℝ)) (fwild : Ω → RademacherVec n → (X → ℝ))
    (ρ : Ω → RademacherVec n → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x F
              (wildResponse x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1)
                (ρ ω.1 ω.2) ω.2)
              (fwild ω.1 ω.2) ∧
            2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
          popExcessRisk x fstar fhat ≤
            empExcessRisk x (fun i ↦ fstar (x i) + w ω.1 i) fstar fhat +
              2 * wildOptimism x (fun i ↦ fstar (x i) + w ω.1 i)
                fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              2 * (probDeviationTerm x (w ω.1) fstar fproj r t +
                pilotError x F fstar fhat (ftil ω.1) ω.2 (2 * r))} := by
  refine (measureReal_trueOptimism_le_wildOptimism_on_event_of_isIndepSymmetricNoise
    x F hK M hM_mem hM_meas hw fstar hfproj ftil fwild ρ hr ht).trans (measureReal_mono ?_)
  intro ω hω hcond
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 := hω hcond
  rw [popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism x fstar
    (M (fun i ↦ fstar (x i) + w ω.1 i)) (w ω.1)]
  linarith

/-- Convex constrained least-squares specialization of
`measureReal_popExcessRisk_le_wildOptimism_on_event_of_isIndepSymmetricNoise`. -/
theorem
    measureReal_popExcessRisk_le_wildOptimism_on_event_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (M : (Fin n → ℝ) → (X → ℝ)) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (ftil : Ω → (X → ℝ)) (fwild : Ω → RademacherVec n → (X → ℝ))
    (ρ : Ω → RademacherVec n → ℝ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          (empNorm x (fhat - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x F
              (wildResponse x (fun i ↦ fstar (x i) + w ω.1 i) fhat (ftil ω.1)
                (ρ ω.1 ω.2) ω.2)
              (fwild ω.1 ω.2) ∧
            2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat)) →
          popExcessRisk x fstar fhat ≤
            empExcessRisk x (fun i ↦ fstar (x i) + w ω.1 i) fstar fhat +
              2 * wildOptimism x (fun i ↦ fstar (x i) + w ω.1 i)
                fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              2 * (probDeviationTerm x (w ω.1) fstar fproj r t +
                pilotError x F fstar fhat (ftil ω.1) ω.2 (2 * r))} := by
  refine (measureReal_trueOptimism_le_wildOptimism_on_event_clse_of_isIndepSymmetricNoise
    x F hF M hM hw fstar hfproj ftil fwild ρ hr ht).trans (measureReal_mono ?_)
  intro ω hω hcond
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 := hω hcond
  rw [popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism x fstar
    (M (fun i ↦ fstar (x i) + w ω.1 i)) (w ω.1)]
  linarith

/-! ### 2. General-noise Theorem 2 -/

private lemma measureReal_estError_sq_le_max_wildComplexity_of_meas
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
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fproj := M (fun i ↦ fstar (x i))
          let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          let rhat := empNorm x (fhat - fproj)
          rhat ^ 2 ≤
            max (wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
                  fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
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
      ext u
      simp_rw [← smul_eq_mul]
      exact integral_fintype Integrable.of_finite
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
  have hBad₁_meas : MeasurableSet Bad₁_u :=
    hHr₀.inter (measurableSet_lt_prod_rademacher
      (fun _ ↦ hmeas_EZ.add (hmeas_quad (57 / 25))) (fun _ ↦ hmeas_Z))
  have hBad₂_meas : MeasurableSet Bad₂_u :=
    hHr₀.inter (measurableSet_lt_prod_rademacher
      (fun ε ↦ (hmeas_Zε ε).add (hmeas_quad (19 / 9))) (fun _ ↦ hmeas_EZ))
  have hBad₃_meas : MeasurableSet Bad₃_u :=
    hHr₀.inter (measurableSet_lt_prod_rademacher
      (fun _ ↦ hmeas_quad (153 / 100)) hmeas_lin)
  let B : Set ((Fin n → ℝ) × RademacherVec n) := (Bad₁_u ∪ Bad₂_u) ∪ Bad₃_u
  have hB : MeasurableSet B := (hBad₁_meas.union hBad₂_meas).union hBad₃_meas
  have hprob : (μ.prod (rademacherMeasure n)).real {ω | (w ω.1, ω.2) ∈ B} ≤
      2 * Real.exp (-(t ^ 2)) := by
    refine measureReal_prod_rademacher_le_of_isIndepSymmetricNoise hw hB fun wMag ↦ ?_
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
          ((fun i ↦ ProbabilityTheory.rademacherSign (ω.1 i) * wMag i), ω.2) ∈ B} =
          (E₁ ∪ E₂) ∪ E₃ := by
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
      _ ≤ 2 * Real.exp (-(t ^ 2)) := by
            linarith [Real.exp_nonneg (-(t ^ 2))]
  refine one_sub_le_measureReal_of_compl_subset ?_ hprob
  intro ω hω
  by_contra hnot
  simp only [Set.mem_ofPred_eq, B, Set.mem_union, not_or] at hnot
  rcases hnot with ⟨⟨h1, h2⟩, h3⟩
  apply hω
  simp only [Set.mem_ofPred_eq]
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
        dsimp [α]
        have : 1 / (6 * t) ≤ 1 / t := one_div_le_one_div_of_le ht_pos (by linarith)
        linarith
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
            (rhat_u (w ω.1)) ^ 2 := by
        ring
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

/-- General-noise Theorem 2(a): high-probability statistical estimation error bound via wild
complexity under `IsIndepSymmetricNoise μ w` for any firmly non-expansive coordinatewise
measurable estimator $\mathcal{M} : \mathbb{R}^n \to \mathcal{F}$ into a class $\mathcal{F}$ with
compact design-point evaluation image (without convexity of $\mathcal{F}$). For any $n > 0$ and
$t \ge 3$, with probability at least $1 - 2 e^{-t^2}$ under
$\mu \otimes \mathrm{rademacherMeasure}(n)$,
$\widehat{r}_n^2 \le \max\left\{W_n\left((2 + 1/t) \widehat{r}_n\right), \frac{t^4}{n}\right\} +
\frac{6 \|w\|_\infty}{t} \widehat{r}_n^2 +
A_n\left(\widetilde{f}; (2 + 1/t) \widehat{r}_n\right)$. -/
theorem measureReal_estError_sq_le_max_wildComplexity_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ))
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    (M : (Fin n → ℝ) → (X → ℝ)) (fstar : X → ℝ)
    (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (ftil : Ω → (X → ℝ)) {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fproj := M (fun i ↦ fstar (x i))
          let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          let rhat := empNorm x (fhat - fproj)
          rhat ^ 2 ≤
            max (wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
                  fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
  have ht_pos : 0 < t := by linarith
  have hα_nonneg : 0 ≤ (1 : ℝ) + 1 / (6 * t) := by positivity
  have hg₀_meas : ∀ i : Fin n,
      Measurable (fun u : Fin n → ℝ ↦ M (fun j ↦ fstar (x j) + u j) (x i)) :=
    fun i ↦ measurable_comp_shift x hM_meas fstar i
  have hrhat_meas : Measurable (fun u : Fin n → ℝ ↦
      empNorm x (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i)))) :=
    measurable_empNorm_sub x hg₀_meas (M (fun i ↦ fstar (x i)))
  have hrhat_nonneg : ∀ u : Fin n → ℝ,
      0 ≤ empNorm x (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i))) :=
    fun _ ↦ empNorm_nonneg x _
  exact measureReal_estError_sq_le_max_wildComplexity_of_meas hn x F M fstar hM hw ftil ht
    hM_mem hg₀_meas hrhat_meas
    (measurable_projNoiseComplexity_comp x F hK (hM_mem _) measurable_id hrhat_meas hrhat_nonneg)
    fun ε ↦ measurable_projRademacherComplexity_comp x F hK (hM_mem _) ε measurable_id
      (hrhat_meas.const_mul _) (fun u ↦ mul_nonneg hα_nonneg (hrhat_nonneg u))

/-- Convex constrained least-squares specialization of
`measureReal_estError_sq_le_max_wildComplexity_of_isIndepSymmetricNoise`, requiring no explicit
compactness or measurability assumptions beyond `Convex ℝ F` and global constrained least-squares
optimality of `M`. -/
theorem
    measureReal_estError_sq_le_max_wildComplexity_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (M : (Fin n → ℝ) → (X → ℝ)) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) (ftil : Ω → (X → ℝ)) {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fproj := M (fun i ↦ fstar (x i))
          let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          let rhat := empNorm x (fhat - fproj)
          rhat ^ 2 ≤
            max (wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
                  fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
  let fproj : X → ℝ := M (fun i ↦ fstar (x i))
  have hfproj : fproj ∈ F := (hM _).1
  have hFirm : IsFirmlyNonExpansiveAround x M fstar :=
    isFirmlyNonExpansiveAround_of_convex_constrainedLeastSquares fstar hF hM
  have hrhat_cont : Continuous (fun u : Fin n → ℝ ↦
      empNorm x (M (fun i ↦ fstar (x i) + u i) - fproj)) :=
    continuous_empNorm_constrainedLeastSquares x hF hM fstar fproj
  have ht_pos : 0 < t := by linarith
  have hα_pos : 0 < (1 : ℝ) + 1 / (6 * t) := by positivity
  exact measureReal_estError_sq_le_max_wildComplexity_of_meas hn x F M fstar hFirm hw ftil ht
    (fun _ ↦ (hM _).1)
    (fun i ↦ (continuous_eval_constrainedLeastSquares x hF hM fstar i).measurable)
    hrhat_cont.measurable
    (continuous_projNoiseComplexity_comp x F hF hfproj hrhat_cont
      (fun _ ↦ empNorm_nonneg x _)).measurable
    fun ε ↦ (continuous_projRademacherComplexity_comp x F hF hfproj ε
      (continuous_const.mul hrhat_cont)
      (fun _ ↦ mul_nonneg hα_pos.le (empNorm_nonneg x _))).measurable

/-- General-noise Theorem 2(b): high-probability statistical estimation error bound via convex wild
refitting under `IsIndepSymmetricNoise μ w` for a firmly non-expansive coordinatewise measurable
estimator $\mathcal{M} : \mathbb{R}^n \to \mathcal{F}$ into a compact convex class $\mathcal{F}$.
For any $n > 0$ and $t \ge 3$, with probability at least $1 - 2 e^{-t^2}$ under
$\mu \otimes \mathrm{rademacherMeasure}(n)$,
$\widehat{r}_n^2 \le \max\left\{r_{\mathrm{wild}}^2, \frac{\widehat{r}_n}{r_{\mathrm{wild}}}
W_n\left((2 + 1/t) r_{\mathrm{wild}}\right), \frac{t^4}{n}\right\} +
\frac{6 \|w\|_\infty}{t} \widehat{r}_n^2 +
A_n\left(\widetilde{f}; (2 + 1/t) \widehat{r}_n\right)$ (guarded by $0$ when $r_{\mathrm{wild}} =
0$). -/
theorem measureReal_estError_sq_le_max_wildRefit_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    (M : (Fin n → ℝ) → (X → ℝ)) (fstar : X → ℝ)
    (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (ftil : Ω → (X → ℝ))
    (fwild : Ω → RademacherVec n → (X → ℝ)) (ρ : Ω → RademacherVec n → ℝ)
    (hρ : ∀ ω ε, 0 < ρ ω ε)
    (hwild : ∀ ω ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w ω i)
        (M (fun i ↦ fstar (x i) + w ω i)) (ftil ω) (ρ ω ε) ε)
      (fwild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fproj := M (fun i ↦ fstar (x i))
          let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          let rhat := empNorm x (fhat - fproj)
          let rwild := empNorm x (fwild ω.1 ω.2 - fhat)
          rhat ^ 2 ≤
            max (max (rwild ^ 2)
                  (if rwild = 0 then 0 else
                    (rhat / rwild) *
                      wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
                        fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rwild)))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildComplexity_of_isIndepSymmetricNoise
    hn x F hK M fstar hM hM_mem hM_meas hw ftil ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact estError_sq_le_max_wildRefit_of_le_max_wildComplexity hn x F fstar
    (M (fun i ↦ fstar (x i))) (M (fun i ↦ fstar (x i) + w ω.1 i)) (ftil ω.1) (fwild ω.1 ω.2)
    (w ω.1) ω.2 hF (hM_mem _) (hρ ω.1 ω.2) (hwild ω.1 ω.2) ht_pos hω

/-- Convex constrained least-squares specialization of
`measureReal_estError_sq_le_max_wildRefit_of_isIndepSymmetricNoise`, requiring no explicit
compactness or measurability assumptions beyond `Convex ℝ F` and global constrained least-squares
optimality of `M`. -/
theorem
    measureReal_estError_sq_le_max_wildRefit_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (M : (Fin n → ℝ) → (X → ℝ)) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) (ftil : Ω → (X → ℝ))
    (fwild : Ω → RademacherVec n → (X → ℝ)) (ρ : Ω → RademacherVec n → ℝ)
    (hρ : ∀ ω ε, 0 < ρ ω ε)
    (hwild : ∀ ω ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w ω i)
        (M (fun i ↦ fstar (x i) + w ω i)) (ftil ω) (ρ ω ε) ε)
      (fwild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let fproj := M (fun i ↦ fstar (x i))
          let fhat := M (fun i ↦ fstar (x i) + w ω.1 i)
          let rhat := empNorm x (fhat - fproj)
          let rwild := empNorm x (fwild ω.1 ω.2 - fhat)
          rhat ^ 2 ≤
            max (max (rwild ^ 2)
                  (if rwild = 0 then 0 else
                    (rhat / rwild) *
                      wildComplexity x F (fun i ↦ fstar (x i) + w ω.1 i)
                        fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rwild)))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildComplexity_clse_of_isIndepSymmetricNoise
    hn x F hF M hM hw fstar ftil ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact estError_sq_le_max_wildRefit_of_le_max_wildComplexity hn x F fstar
    (M (fun i ↦ fstar (x i))) (M (fun i ↦ fstar (x i) + w ω.1 i)) (ftil ω.1) (fwild ω.1 ω.2)
    (w ω.1) ω.2 hF (hM _).1 (hρ ω.1 ω.2) (hwild ω.1 ω.2) ht_pos hω

end Papers.arxiv_2506_21460
