module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Jochen Glück, Pavel
   Petrov, Stefan Tappe, "Square Root Operators and the Well-Posedness of Pseudodifferential
   Parabolic Models of Wave Phenomena", arXiv:2504.21396 (v1), https://arxiv.org/abs/2504.21396v1,
   DOI: https://doi.org/10.1016/j.aml.2025.109644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.Basic
public import PaperLib.Analysis.UnboundedOperator.Sectorial
public import Papers.arxiv_2504_21396.Basic

import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization

/-!
# Operator Squares, Scaling, and Resolvent Identities (`arxiv-2504.21396`)

Domain and action identities for `B.pow 2`, scaling transformations of resolvents and numerical
ranges, spectral mapping for `B ↦ B.pow 2`, and domain density for accretive operators.

## Main declarations

- `Papers.arxiv_2504_21396.pow_two_apply`, `mem_domain_pow_two_iff`: domain and application of
  operator squares `B.pow 2`.
- `Papers.arxiv_2504_21396.neg_pow_two`, `smul_pow_two`: scaling laws for `B.pow 2`.
- `Papers.arxiv_2504_21396.isResolventAt_smul_iff`, `mem_resolventSet_smul_iff`,
  `resolvent_smul`, `spectrum_smul`, `isClosed_smul`, `numericalRange_smul`: scaling laws for
  closedness, resolvents, spectra, and numerical ranges.
- `Papers.arxiv_2504_21396.mem_resolventSet_pow_two`, `pow_two_mem_resolventSet_iff`,
  `spectrum_pow_two_subset_openRightHalfPlane`, `zero_mem_resolventSet_of_isOperatorSquareRoot`:
  spectral mapping for `B.pow 2` and openness of square-root spectra into `openRightHalfPlane`.
- `Papers.arxiv_2504_21396.isAccretive_iff_numericalRange_subset_rightHalfPlane`,
  `Papers.arxiv_2504_21396.isSectorialWithAngle_pi_div_four_iff_quarterSector`,
  `Papers.arxiv_2504_21396.dense_domain_of_accretive`: numerical-range sector characterizations
  and dense domain of `m`-accretive operators.

## Source correspondence

- `arXiv_preprint-2.tex` (`arXiv:2504.21396v1`):
  - Section 3, Proposition 3.1 (proof line 232):
    `spectrum_pow_two_subset_openRightHalfPlane`, `zero_mem_resolventSet_of_isOperatorSquareRoot`.
  - Section 3, Proposition 3.3 (proof lines 317–331):
    `spectrum_smul`, `isClosed_smul`, `numericalRange_smul`, `smul_pow_two`,
    `dense_domain_of_accretive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21396

open Complex Filter Metric Set Topology
open PaperLib.LinearPMap (numericalRange)
open scoped InnerProductSpace LinearPMap

/-! ### Operator squares, scaling, and resolvent characterizations -/

section OperatorSquareAndResolvents

/-- Any element in the domain of `B.pow 2` lies in `B.domain`. -/
theorem mem_domain_of_mem_pow_two {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {B : E →ₗ.[R] E} {x : E} (hx : x ∈ (B.pow 2).domain) : x ∈ B.domain := by
  have hx' : x ∈ B.domainPow (1 + 1) := by rwa [← B.pow_domain 2]
  exact LinearPMap.domainPow_succ_le_domain B 1 hx'

/-- If `x ∈ (B.pow 2).domain`, then `B x ∈ B.domain`. -/
theorem apply_mem_domain_of_mem_pow_two {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {B : E →ₗ.[R] E} {x : E} (hx : x ∈ (B.pow 2).domain) :
    B ⟨x, mem_domain_of_mem_pow_two hx⟩ ∈ B.domain := by
  have hx' : x ∈ B.domainPow (1 + 1) := by rwa [← B.pow_domain 2]
  have happ := LinearPMap.apply_mem_domainPow hx'
  rwa [LinearPMap.domainPow_one B] at happ

/-- Application formula for `B.pow 2`. -/
theorem pow_two_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (B : E →ₗ.[R] E) (x : (B.pow 2).domain) :
    B.pow 2 x =
      B ⟨B ⟨(x : E), mem_domain_of_mem_pow_two x.2⟩,
        apply_mem_domain_of_mem_pow_two x.2⟩ := by
  rw [LinearPMap.pow_succ_apply]
  apply (LinearPMap.ext_iff.mp (LinearPMap.pow_one B)).2

/-- Characterization of `(B.pow 2).domain`. -/
theorem mem_domain_pow_two_iff {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (B : E →ₗ.[R] E) (x : E) :
    x ∈ (B.pow 2).domain ↔ ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ ∈ B.domain := by
  rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ, LinearPMap.domainPow_one]

/-- Squaring negates signs away: `(-B).pow 2 = B.pow 2`. -/
theorem neg_pow_two {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (B : E →ₗ.[R] E) : (-B).pow 2 = B.pow 2 := by
  have hdom : ((-B).pow 2).domain = (B.pow 2).domain := by
    ext x
    simp only [mem_domain_pow_two_iff, LinearPMap.neg_domain]
    constructor
    · rintro ⟨hx, hBx⟩
      refine ⟨hx, ?_⟩
      have heq : (-B) ⟨x, hx⟩ = -B ⟨x, hx⟩ := rfl
      rw [heq] at hBx
      simpa using B.domain.neg_mem hBx
    · rintro ⟨hx, hBx⟩
      refine ⟨hx, ?_⟩
      have heq : (-B) ⟨x, hx⟩ = -B ⟨x, hx⟩ := rfl
      rw [heq]
      exact B.domain.neg_mem hBx
  refine LinearPMap.ext hdom fun x hx hx' ↦ ?_
  rw [pow_two_apply, pow_two_apply]
  have h1 : (-B) ⟨x, mem_domain_of_mem_pow_two hx⟩ =
      -B ⟨x, mem_domain_of_mem_pow_two hx'⟩ := rfl
  have h2 : (⟨(-B) ⟨x, mem_domain_of_mem_pow_two hx⟩,
        apply_mem_domain_of_mem_pow_two hx⟩ : (-B).domain) =
      -⟨B ⟨x, mem_domain_of_mem_pow_two hx'⟩,
        apply_mem_domain_of_mem_pow_two hx'⟩ := by
    ext; exact h1
  rw [h2]
  change -B (-⟨B ⟨x, mem_domain_of_mem_pow_two hx'⟩,
    apply_mem_domain_of_mem_pow_two hx'⟩) = _
  rw [LinearPMap.map_neg, neg_neg]

/-- Scalar homogeneity of squaring for invertible scalars: `(c • B).pow 2 = c ^ 2 • B.pow 2`. -/
theorem smul_pow_two {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (c : R) (hc : IsUnit c) (B : E →ₗ.[R] E) :
    (c • B).pow 2 = c ^ 2 • B.pow 2 := by
  obtain ⟨u, rfl⟩ := hc
  have hdom : (((u : R) • B).pow 2).domain = ((u : R) ^ 2 • B.pow 2).domain := by
    ext x
    simp only [mem_domain_pow_two_iff, LinearPMap.smul_domain]
    constructor
    · rintro ⟨hx, hBx⟩
      refine ⟨hx, ?_⟩
      rw [LinearPMap.smul_apply] at hBx
      have hmem := B.domain.smul_mem ((u⁻¹ : Rˣ) : R) hBx
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hmem
    · rintro ⟨hx, hBx⟩
      refine ⟨hx, ?_⟩
      rw [LinearPMap.smul_apply]
      exact B.domain.smul_mem (u : R) hBx
  refine LinearPMap.ext hdom fun x hx hx' ↦ ?_
  rw [pow_two_apply, LinearPMap.smul_apply]
  conv_rhs => rw [LinearPMap.smul_apply, pow_two_apply]
  have h1 : (⟨((u : R) • B) ⟨x, mem_domain_of_mem_pow_two hx⟩,
        apply_mem_domain_of_mem_pow_two hx⟩ : ((u : R) • B).domain) =
      (u : R) • ⟨B ⟨x, mem_domain_of_mem_pow_two hx'⟩,
        apply_mem_domain_of_mem_pow_two hx'⟩ := by
    ext; simp [LinearPMap.smul_apply]
  rw [h1, LinearPMap.map_smul, smul_smul, sq]

/-- Resolvent predicate under nonzero scalar multiplication. -/
theorem isResolventAt_smul_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {A : X →ₗ.[𝕜] X} {c : 𝕜} (hc : c ≠ 0)
    {z : 𝕜} {R : X →L[𝕜] X} :
    LinearPMap.IsResolventAt (c • A) z R ↔
      LinearPMap.IsResolventAt A (c⁻¹ * z) (c • R) := by
  constructor
  · intro h
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hy := h.mem_domain y
      rw [LinearPMap.smul_domain] at hy
      exact A.domain.smul_mem c hy
    · have hsub := h.smul_sub_apply y
      have hdom : R y ∈ A.domain := by
        have hy := h.mem_domain y; rwa [LinearPMap.smul_domain] at hy
      change z • R y - c • A ⟨R y, hdom⟩ = y at hsub
      change (c⁻¹ * z) • (c • R y) - A ⟨c • R y, A.domain.smul_mem c hdom⟩ = y
      have harg : (⟨c • R y, A.domain.smul_mem c hdom⟩ : A.domain) = c • ⟨R y, hdom⟩ := rfl
      rw [harg, LinearPMap.map_smul, smul_smul, mul_assoc, mul_comm z c, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]
      exact hsub
    · change (c • R) ((c⁻¹ * z) • (x : X) - A x) = (x : X)
      rw [smul_apply, ← smul_smul, ← map_smul, smul_sub, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
      have hx : (x : X) ∈ (c • A).domain := by rw [LinearPMap.smul_domain]; exact x.2
      exact h.apply_smul_sub ⟨(x : X), hx⟩
  · intro h
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hy := h.mem_domain y
      change c • R y ∈ A.domain at hy
      rw [LinearPMap.smul_domain]
      simpa [smul_smul, inv_mul_cancel₀ hc] using A.domain.smul_mem c⁻¹ hy
    · have hdom : R y ∈ A.domain := by
        simpa [smul_smul, inv_mul_cancel₀ hc] using A.domain.smul_mem c⁻¹ (h.mem_domain y)
      rw [LinearPMap.smul_apply]
      have hsub := h.smul_sub_apply y
      simp only [smul_apply] at hsub
      have heq1 : (c⁻¹ * z) • (c • R y) = z • R y := by
        rw [smul_smul, mul_assoc, mul_comm z c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      have heq2 : A ⟨c • R y, h.mem_domain y⟩ = c • A ⟨R y, hdom⟩ := by
        have hx : (⟨c • R y, h.mem_domain y⟩ : A.domain) = c • ⟨R y, hdom⟩ := rfl
        rw [hx, LinearPMap.map_smul]
      rw [heq1, heq2] at hsub
      exact hsub
    · have hxA : (x : X) ∈ A.domain := by simp [LinearPMap.smul_domain]
      have hres := h.apply_smul_sub ⟨(x : X), hxA⟩
      simp only [smul_apply] at hres
      rw [LinearPMap.smul_apply]
      have harg : (c⁻¹ * z) • (x : X) - A ⟨(x : X), hxA⟩ =
          c⁻¹ • (z • (x : X) - c • A ⟨(x : X), hxA⟩) := by
        rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [harg, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul] at hres
      exact hres

/-- Resolvent set membership under nonzero scalar multiplication. -/
theorem mem_resolventSet_smul_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {A : X →ₗ.[𝕜] X} {c : 𝕜} (hc : c ≠ 0) {z : 𝕜} :
    z ∈ (c • A).resolventSet ↔ c⁻¹ * z ∈ A.resolventSet := by
  simp only [LinearPMap.mem_resolventSet_iff]
  constructor
  · rintro ⟨R, hR⟩; exact ⟨c • R, (isResolventAt_smul_iff hc).mp hR⟩
  · rintro ⟨R, hR⟩
    refine ⟨c⁻¹ • R, (isResolventAt_smul_iff hc).mpr ?_⟩
    simpa [smul_smul, mul_inv_cancel₀ hc] using hR

/-- Resolvent formula under nonzero scalar multiplication. -/
theorem resolvent_smul {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {A : X →ₗ.[𝕜] X} {c : 𝕜} (hc : c ≠ 0) {z : 𝕜}
    (hz : c⁻¹ * z ∈ A.resolventSet) :
    (c • A).resolvent z = c⁻¹ • A.resolvent (c⁻¹ * z) := by
  refine LinearPMap.resolvent_eq_of_isResolventAt ?_
  rw [isResolventAt_smul_iff hc, smul_smul, mul_inv_cancel₀ hc, one_smul]
  exact LinearPMap.isResolventAt_resolvent hz

/-- Spectrum under nonzero scalar multiplication. -/
theorem spectrum_smul {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (A : X →ₗ.[𝕜] X) {c : 𝕜} (hc : c ≠ 0) :
    (c • A).spectrum = (c * ·) '' A.spectrum := by
  ext z
  simp only [LinearPMap.mem_spectrum_iff, mem_resolventSet_smul_iff hc, Set.mem_image]
  constructor
  · intro hz; exact ⟨c⁻¹ * z, hz, by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩
  · rintro ⟨w, hw, rfl⟩; simpa [← mul_assoc, inv_mul_cancel₀ hc] using hw

/-- Scaling a closed operator by a nonzero scalar preserves closedness. -/
theorem isClosed_smul {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [Module 𝕜 X] [ContinuousSMul 𝕜 X]
    {A : X →ₗ.[𝕜] X} (hA : A.IsClosed) {c : 𝕜} (hc : c ≠ 0) :
    (c • A).IsClosed := by
  have heq : ((c • A).graph : Set (X × X)) =
      (fun p : X × X ↦ (p.1, c⁻¹ • p.2)) ⁻¹' (A.graph : Set (X × X)) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨x', hx'⟩, heq1, heq2⟩
      have hx_eq : x' = x := heq1
      subst hx_eq
      have hxA : x' ∈ A.domain := by rwa [LinearPMap.smul_domain] at hx'
      refine ⟨⟨x', hxA⟩, rfl, ?_⟩
      change (c • A) ⟨x', hx'⟩ = y at heq2
      rw [LinearPMap.smul_apply] at heq2
      rw [← heq2, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rintro ⟨⟨x', hx'⟩, heq1, heq2⟩
      have hx_eq : x' = x := heq1
      subst hx_eq
      have hxsmul : x' ∈ (c • A).domain := by rw [LinearPMap.smul_domain]; exact hx'
      refine ⟨⟨x', hxsmul⟩, rfl, ?_⟩
      rw [LinearPMap.smul_apply]
      change A ⟨x', hx'⟩ = c⁻¹ • y at heq2
      calc c • A ⟨x', hx'⟩ = c • (c⁻¹ • y) := by rw [heq2]
        _ = y := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  change IsClosed ((c • A).graph : Set (X × X))
  rw [heq]
  exact hA.preimage (continuous_fst.prodMk (continuous_const.smul continuous_snd))

/-- Numerical range under scalar multiplication. -/
theorem numericalRange_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (A : H →ₗ.[ℂ] H) :
    numericalRange (c • A) = (c * ·) '' numericalRange A := by
  ext z
  simp only [PaperLib.LinearPMap.mem_numericalRange_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hx⟩, hnorm, rfl⟩
    have hxA : x ∈ A.domain := by rwa [LinearPMap.smul_domain] at hx
    refine ⟨⟪x, A ⟨x, hxA⟩⟫_ℂ, ⟨⟨x, hxA⟩, hnorm, rfl⟩, ?_⟩
    rw [LinearPMap.smul_apply, inner_smul_right]
  · rintro ⟨w, ⟨⟨x, hx⟩, hnorm, rfl⟩, rfl⟩
    have hxsmul : x ∈ (c • A).domain := by rw [LinearPMap.smul_domain]; exact hx
    refine ⟨⟨x, hxsmul⟩, hnorm, ?_⟩
    rw [LinearPMap.smul_apply, inner_smul_right]

/-- Factorization of `(z² - B²)⁻¹` when both `z` and `-z` lie in `B.resolventSet`. -/
theorem mem_resolventSet_pow_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {B : X →ₗ.[ℂ] X} {z : ℂ} (hz : z ∈ B.resolventSet) (hnz : -z ∈ B.resolventSet) :
    z ^ 2 ∈ (B.pow 2).resolventSet ∧
      (B.pow 2).resolvent (z ^ 2) = -(B.resolvent z ∘L B.resolvent (-z)) := by
  let R : X →L[ℂ] X := -(B.resolvent z ∘L B.resolvent (-z))
  have hcomm : B.resolvent z ∘L B.resolvent (-z) = B.resolvent (-z) ∘L B.resolvent z :=
    LinearPMap.resolvent_comm hz hnz
  have hres : LinearPMap.IsResolventAt (B.pow 2) (z ^ 2) R := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [mem_domain_pow_two_iff]
      have hdom1 : B.resolvent (-z) y ∈ B.domain := LinearPMap.resolvent_mem_domain hnz y
      have hdom2 : R y ∈ B.domain := by
        change -(B.resolvent z (B.resolvent (-z) y)) ∈ B.domain
        exact B.domain.neg_mem (LinearPMap.resolvent_mem_domain hz _)
      refine ⟨hdom2, ?_⟩
      let u : B.domain := ⟨B.resolvent z (B.resolvent (-z) y),
        LinearPMap.resolvent_mem_domain hz _⟩
      have heq : (⟨R y, hdom2⟩ : B.domain) = -u := rfl
      rw [heq, LinearPMap.map_neg, LinearPMap.apply_resolvent hz]
      exact B.domain.neg_mem
        (B.domain.sub_mem (B.domain.smul_mem z (LinearPMap.resolvent_mem_domain hz _)) hdom1)
    · have hRy_pow : R y ∈ (B.pow 2).domain := by
        rw [mem_domain_pow_two_iff]
        have hdom2 : R y ∈ B.domain := B.domain.neg_mem (LinearPMap.resolvent_mem_domain hz _)
        refine ⟨hdom2, ?_⟩
        let u : B.domain := ⟨B.resolvent z (B.resolvent (-z) y),
          LinearPMap.resolvent_mem_domain hz _⟩
        have heq : (⟨R y, hdom2⟩ : B.domain) = -u := rfl
        rw [heq, LinearPMap.map_neg, LinearPMap.apply_resolvent hz]
        exact B.domain.neg_mem (B.domain.sub_mem
          (B.domain.smul_mem z (LinearPMap.resolvent_mem_domain hz _))
          (LinearPMap.resolvent_mem_domain hnz y))
      rw [pow_two_apply]
      have hR_eq : R y = -(B.resolvent z (B.resolvent (-z) y)) := rfl
      have hdom_R : R y ∈ B.domain := mem_domain_of_mem_pow_two hRy_pow
      have hdom_BR : B ⟨R y, hdom_R⟩ ∈ B.domain := apply_mem_domain_of_mem_pow_two hRy_pow
      have hB1 : B ⟨R y, hdom_R⟩ =
          -(z • B.resolvent z (B.resolvent (-z) y) - B.resolvent (-z) y) := by
        let u : B.domain := ⟨B.resolvent z (B.resolvent (-z) y),
          LinearPMap.resolvent_mem_domain hz _⟩
        have heq : (⟨R y, hdom_R⟩ : B.domain) = -u := rfl
        rw [heq, LinearPMap.map_neg, LinearPMap.apply_resolvent hz]
      have hB2_arg : (⟨B ⟨R y, hdom_R⟩, hdom_BR⟩ : B.domain) =
          ⟨B.resolvent (-z) y, LinearPMap.resolvent_mem_domain hnz y⟩ -
            z • ⟨B.resolvent z (B.resolvent (-z) y), LinearPMap.resolvent_mem_domain hz _⟩ := by
        ext
        change B ⟨R y, hdom_R⟩ = B.resolvent (-z) y - z • B.resolvent z (B.resolvent (-z) y)
        rw [hB1]
        module
      rw [hB2_arg, LinearPMap.map_sub, LinearPMap.map_smul, LinearPMap.apply_resolvent hnz,
        LinearPMap.apply_resolvent hz, hR_eq]
      rw [smul_neg, smul_sub, smul_smul, ← sq]
      module
    · have hx1 : (x : X) ∈ B.domain := mem_domain_of_mem_pow_two x.2
      have hx2 : B ⟨(x : X), hx1⟩ ∈ B.domain := apply_mem_domain_of_mem_pow_two x.2
      have hpow : B.pow 2 x = B ⟨B ⟨(x : X), hx1⟩, hx2⟩ := pow_two_apply B x
      rw [hpow]
      let v : X := (-z) • (x : X) - B ⟨(x : X), hx1⟩
      let hv_dom : B.domain := (-z) • ⟨(x : X), hx1⟩ - ⟨B ⟨(x : X), hx1⟩, hx2⟩
      have hfac : z ^ 2 • (x : X) - B ⟨B ⟨(x : X), hx1⟩, hx2⟩ = -(z • v - B hv_dom) := by
        change z ^ 2 • (x : X) - B ⟨B ⟨(x : X), hx1⟩, hx2⟩ =
          -(z • ((-z) • (x : X) - B ⟨(x : X), hx1⟩) -
            B ((-z) • ⟨(x : X), hx1⟩ - ⟨B ⟨(x : X), hx1⟩, hx2⟩))
        rw [LinearPMap.map_sub, LinearPMap.map_smul, smul_sub, smul_smul, mul_neg, ← sq]
        module
      have hres1 : B.resolvent z (z • v - B hv_dom) = v :=
        LinearPMap.resolvent_smul_sub_apply hz hv_dom
      have hcomm_apply : B.resolvent z (B.resolvent (-z) (z • v - B hv_dom)) =
          B.resolvent (-z) (B.resolvent z (z • v - B hv_dom)) :=
        congrArg (fun f : X →L[ℂ] X ↦ f (z • v - B hv_dom)) hcomm
      have hR_neg : R (-(z • v - B hv_dom)) =
          B.resolvent z (B.resolvent (-z) (z • v - B hv_dom)) := by
        change -(B.resolvent z (B.resolvent (-z) (-(z • v - B hv_dom)))) = _
        rw [map_neg, map_neg, neg_neg]
      rw [hfac, hR_neg, hcomm_apply, hres1]
      exact LinearPMap.resolvent_smul_sub_apply hnz ⟨(x : X), hx1⟩
  exact ⟨hres.mem_resolventSet, LinearPMap.resolvent_eq_of_isResolventAt hres⟩

private lemma pow_two_mem_resolventSet_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {B : X →ₗ.[ℂ] X} (hB : B.IsClosed) {w : ℂ}
    (hw : w ^ 2 ∈ (B.pow 2).resolventSet) : w ∈ B.resolventSet := by
  rw [hB.mem_resolventSet_iff_bijective]
  set R : X →L[ℂ] X := (B.pow 2).resolvent (w ^ 2)
  have hR_dom : ∀ y : X, R y ∈ B.domain := fun y ↦
    mem_domain_of_mem_pow_two (LinearPMap.resolvent_mem_domain hw y)
  have hBR_graph : IsClosed ({p : X × X | ∃ hx : R p.1 ∈ B.domain, B ⟨R p.1, hx⟩ = p.2} :
      Set (X × X)) := by
    have hpre : ({p : X × X | ∃ hx : R p.1 ∈ B.domain, B ⟨R p.1, hx⟩ = p.2} : Set (X × X)) =
        (fun p : X × X ↦ (R p.1, p.2)) ⁻¹' (B.graph : Set (X × X)) := by
      ext ⟨y, z⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨⟨R y, hx⟩, rfl, h⟩, fun ⟨⟨_, hx⟩, rfl, h⟩ ↦ ⟨hx, h⟩⟩
    rw [hpre]
    exact hB.preimage ((R.continuous.comp continuous_fst).prodMk continuous_snd)
  let BR_lin : X →ₗ[ℂ] X :=
    { toFun := fun y ↦ B ⟨R y, hR_dom y⟩
      map_add' := fun y₁ y₂ ↦ by
        have heq : (⟨R (y₁ + y₂), hR_dom (y₁ + y₂)⟩ : B.domain) =
            ⟨R y₁, hR_dom y₁⟩ + ⟨R y₂, hR_dom y₂⟩ := by
          ext; simp [map_add]
        rw [heq, LinearPMap.map_add]
      map_smul' := fun c y ↦ by
        have heq : (⟨R (c • y), hR_dom (c • y)⟩ : B.domain) =
            c • ⟨R y, hR_dom y⟩ := by
          ext; simp [map_smul]
        rw [heq, LinearPMap.map_smul, RingHom.id_apply] }
  have hBR_closed : IsClosed (BR_lin.graph : Set (X × X)) := by
    have heq : (BR_lin.graph : Set (X × X)) =
        {p : X × X | ∃ hx : R p.1 ∈ B.domain, B ⟨R p.1, hx⟩ = p.2} := by
      ext ⟨y, z⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq, BR_lin,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun hz ↦ ⟨hR_dom y, hz.symm⟩, fun ⟨hx, hz⟩ ↦ hz.symm⟩
    rw [heq]; exact hBR_graph
  let BR : X →L[ℂ] X := ContinuousLinearMap.ofIsClosedGraph hBR_closed
  have hBR_apply : ∀ y : X, BR y = B ⟨R y, hR_dom y⟩ := fun y ↦
    congrFun (ContinuousLinearMap.coeFn_ofIsClosedGraph hBR_closed) y
  constructor
  · intro x₁ x₂ hx
    have hdiff : B (x₁ - x₂) = w • ((x₁ : X) - (x₂ : X)) := by
      have hx' : (w • (x₁ : X) - B x₁) - (w • (x₂ : X) - B x₂) = 0 := sub_eq_zero.mpr hx
      rw [LinearPMap.map_sub]
      calc B x₁ - B x₂
          = w • ((x₁ : X) - (x₂ : X)) - ((w • (x₁ : X) - B x₁) - (w • (x₂ : X) - B x₂)) := by
              rw [smul_sub]; module
        _ = w • ((x₁ : X) - (x₂ : X)) := by rw [hx', sub_zero]
    have h2 : (x₁ : X) - (x₂ : X) ∈ (B.pow 2).domain := by
      rw [mem_domain_pow_two_iff]
      refine ⟨(x₁ - x₂).2, ?_⟩
      change B (x₁ - x₂) ∈ B.domain
      rw [hdiff]
      exact B.domain.smul_mem w (x₁ - x₂).2
    have heq0 : w ^ 2 • ((x₁ : X) - (x₂ : X)) - B.pow 2 ⟨(x₁ : X) - (x₂ : X), h2⟩ = 0 := by
      rw [pow_two_apply]
      let u1 : B.domain := ⟨(x₁ : X) - (x₂ : X), mem_domain_of_mem_pow_two h2⟩
      let u2 : B.domain := ⟨B u1, apply_mem_domain_of_mem_pow_two h2⟩
      have harg : u2 = w • (x₁ - x₂) := by
        ext; exact hdiff
      change w ^ 2 • ((x₁ : X) - (x₂ : X)) - B u2 = 0
      rw [harg, LinearPMap.map_smul, show B (x₁ - x₂) = w • ((x₁ : X) - (x₂ : X)) from hdiff,
        smul_smul, ← sq, sub_self]
    have hzero := LinearPMap.eq_zero_of_apply_eq_smul hw ⟨(x₁ : X) - (x₂ : X), h2⟩
      (eq_of_sub_eq_zero heq0).symm
    have hsub0 : (x₁ : X) - (x₂ : X) = 0 := congrArg Subtype.val hzero
    exact Subtype.ext (sub_eq_zero.mp hsub0)
  · intro y
    have hR2 : R y ∈ (B.pow 2).domain := LinearPMap.resolvent_mem_domain hw y
    have hR1 : R y ∈ B.domain := mem_domain_of_mem_pow_two hR2
    have hBR1 : BR y ∈ B.domain := by
      rw [hBR_apply]; exact apply_mem_domain_of_mem_pow_two hR2
    refine ⟨⟨w • R y + BR y, B.domain.add_mem (B.domain.smul_mem w hR1) hBR1⟩, ?_⟩
    have hsplit : (⟨w • R y + BR y, B.domain.add_mem (B.domain.smul_mem w hR1) hBR1⟩ : B.domain) =
        w • ⟨R y, hR1⟩ + ⟨BR y, hBR1⟩ := rfl
    change w • (w • R y + BR y) -
        B ⟨w • R y + BR y, B.domain.add_mem (B.domain.smul_mem w hR1) hBR1⟩ = y
    rw [hsplit, LinearPMap.map_add, LinearPMap.map_smul]
    have hB_BR : B ⟨BR y, hBR1⟩ = B.pow 2 ⟨R y, hR2⟩ := by
      rw [pow_two_apply]
      congr 1
    have hB_R : B ⟨R y, hR1⟩ = BR y := (hBR_apply y).symm
    rw [hB_BR, hB_R]
    have hres := LinearPMap.smul_sub_apply_resolvent hw y
    rw [smul_add, smul_smul, ← sq]
    calc w ^ 2 • R y + w • BR y - (w • BR y + B.pow 2 ⟨R y, hR2⟩)
        = w ^ 2 • R y - B.pow 2 ⟨R y, hR2⟩ := by module
      _ = y := hres

/-- Spectral mapping characterization of `(B.pow 2).resolventSet` for closed `B`. -/
theorem pow_two_mem_resolventSet_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {B : X →ₗ.[ℂ] X} (hB : B.IsClosed) {w : ℂ} :
    w ^ 2 ∈ (B.pow 2).resolventSet ↔ w ∈ B.resolventSet ∧ -w ∈ B.resolventSet := by
  refine ⟨fun hw ↦ ⟨pow_two_mem_resolventSet_left hB hw,
      pow_two_mem_resolventSet_left hB (by simpa [neg_sq] using hw)⟩,
    fun ⟨hw, hnw⟩ ↦ (mem_resolventSet_pow_two hw hnw).1⟩

/-- If `(-∞, 0] ⊆ A.resolventSet` and `IsOperatorSquareRoot A B`, then `B.spectrum` lies in the
open right half-plane `openRightHalfPlane`. -/
theorem spectrum_pow_two_subset_openRightHalfPlane {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A B : X →ₗ.[ℂ] X}
    (hneg : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ A.resolventSet)
    (hB : IsOperatorSquareRoot A B) :
    B.spectrum ⊆ openRightHalfPlane := by
  obtain ⟨hBcl, hBsq, hBspec⟩ := (isOperatorSquareRoot_iff A B).mp hB
  intro w hw
  rw [mem_openRightHalfPlane_iff]
  have hw_re : 0 ≤ w.re := mem_rightHalfPlane_iff.mp (hBspec hw)
  rcases eq_or_lt_of_le hw_re with h0 | hpos
  · exfalso
    have hw2 : w ^ 2 = ((-(w.im ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [sq, ← h0]
      · simp [sq, ← h0]
    have hmem : w ^ 2 ∈ (B.pow 2).resolventSet := by
      rw [hBsq, hw2]
      exact hneg (-(w.im ^ 2)) (by nlinarith [sq_nonneg w.im])
    have hw_res := (pow_two_mem_resolventSet_iff hBcl).mp hmem |>.1
    exact ((B.mem_spectrum_iff w).mp hw) hw_res
  · exact hpos

/-- In particular, `0 ∈ B.resolventSet` for any square root `B` of `A` with
`(-∞, 0] ⊆ A.resolventSet`. -/
theorem zero_mem_resolventSet_of_isOperatorSquareRoot {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A B : X →ₗ.[ℂ] X}
    (hneg : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ A.resolventSet)
    (hB : IsOperatorSquareRoot A B) :
    (0 : ℂ) ∈ B.resolventSet := by
  by_contra h0
  have hmem := spectrum_pow_two_subset_openRightHalfPlane hneg hB ((B.mem_spectrum_iff 0).mpr h0)
  simp at hmem

private lemma inner_unit_smul_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) {x : T.domain} (hx0 : (x : H) ≠ 0) :
    let u : T.domain := ((‖(x : H)‖⁻¹ : ℝ) : ℂ) • x
    ‖(u : H)‖ = 1 ∧ ⟪(u : H), T u⟫_ℂ = ((‖(x : H)‖⁻¹ ^ 2 : ℝ) : ℂ) * ⟪(x : H), T x⟫_ℂ := by
  have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
  let u : T.domain := ((‖(x : H)‖⁻¹ : ℝ) : ℂ) • x
  refine ⟨?_, ?_⟩
  · change ‖((‖(x : H)‖⁻¹ : ℝ) : ℂ) • (x : H)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  · change ⟪((‖(x : H)‖⁻¹ : ℝ) : ℂ) • (x : H), T (((‖(x : H)‖⁻¹ : ℝ) : ℂ) • x)⟫_ℂ = _
    rw [LinearPMap.map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast
    ring

/-- `LinearPMap.IsAccretive` is equivalent to `numericalRange T ⊆ rightHalfPlane`. -/
theorem isAccretive_iff_numericalRange_subset_rightHalfPlane {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) :
    T.IsAccretive ↔ numericalRange T ⊆ rightHalfPlane := by
  rw [LinearPMap.isAccretive_def]
  constructor
  · intro h z hz
    rw [PaperLib.LinearPMap.mem_numericalRange_iff] at hz
    obtain ⟨x, _, rfl⟩ := hz
    simpa [mem_rightHalfPlane_iff] using h x
  · intro h x
    by_cases hx0 : (x : H) = 0
    · have hx : x = 0 := Subtype.ext hx0
      simp [hx]
    · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
      obtain ⟨hu_norm, heq⟩ := inner_unit_smul_eq T hx0
      have hmem := h (PaperLib.LinearPMap.inner_apply_self_mem_numericalRange T hu_norm)
      rw [mem_rightHalfPlane_iff, heq] at hmem
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hmem
      have hsq_pos : 0 < ‖(x : H)‖⁻¹ ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right hmem hsq_pos

/-- `LinearPMap.IsSectorialWithAngle T (π / 4)` is equivalent to
`numericalRange T ⊆ quarterSector`. -/
theorem isSectorialWithAngle_pi_div_four_iff_quarterSector {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) :
    T.IsSectorialWithAngle (Real.pi / 4) ↔ numericalRange T ⊆ quarterSector := by
  have hpi : Real.pi / 4 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  rw [LinearPMap.isSectorialWithAngle_def]
  constructor
  · rintro ⟨_, h⟩ z hz
    rw [PaperLib.LinearPMap.mem_numericalRange_iff] at hz
    obtain ⟨x, _, rfl⟩ := hz
    simpa [mem_quarterSector_iff, hcot] using h x
  · intro h
    refine ⟨hpi, fun x ↦ ?_⟩
    rw [hcot, one_mul]
    by_cases hx0 : (x : H) = 0
    · have hx : x = 0 := Subtype.ext hx0
      simp [hx]
    · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
      obtain ⟨hu_norm, heq⟩ := inner_unit_smul_eq T hx0
      have hmem := h (PaperLib.LinearPMap.inner_apply_self_mem_numericalRange T hu_norm)
      rw [mem_quarterSector_iff, heq] at hmem
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero, abs_mul] at hmem
      have hsq_pos : 0 < ‖(x : H)‖⁻¹ ^ 2 := by positivity
      rw [abs_of_pos hsq_pos] at hmem
      exact le_of_mul_le_mul_left hmem hsq_pos

/-- Every accretive operator `T` with `-1 ∈ T.resolventSet` on a complex Hilbert space has
dense domain. -/
theorem dense_domain_of_accretive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hacc : T.IsAccretive)
    (hneg1 : (-1 : ℂ) ∈ T.resolventSet) :
    Dense (T.domain : Set H) := by
  rw [LinearPMap.isAccretive_def] at hacc
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  let u : T.domain := ⟨T.resolvent (-1) y, LinearPMap.resolvent_mem_domain hneg1 y⟩
  let ψ : T.domain := -u
  have hsum : (ψ : H) + T ψ = y := by
    have hψ : ψ = -u := rfl
    rw [hψ, LinearPMap.map_neg, LinearPMap.apply_resolvent hneg1 y]
    change -(T.resolvent (-1) y) + -((-1 : ℂ) • T.resolvent (-1) y - y) = y
    simp
  have hinner : ⟪(ψ : H), y⟫_ℂ = 0 := hy (ψ : H) ψ.2
  rw [← hsum, inner_add_right, inner_self_eq_norm_sq_to_K] at hinner
  have hre := congrArg Complex.re hinner
  simp only [Complex.add_re, Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.zero_re] at hre
  have haccψ : 0 ≤ (⟪(ψ : H), T ψ⟫_ℂ).re := hacc ψ
  have hψ0 : ‖(ψ : H)‖ = 0 := by nlinarith [haccψ, norm_nonneg (ψ : H), sq_nonneg ‖(ψ : H)‖]
  have hψ_eq : (ψ : H) = 0 := norm_eq_zero.mp hψ0
  have hsub : ψ = 0 := Subtype.ext hψ_eq
  rw [← hsum, hψ_eq, hsub, LinearPMap.map_zero, add_zero]

end OperatorSquareAndResolvents

end Papers.arxiv_2504_21396
