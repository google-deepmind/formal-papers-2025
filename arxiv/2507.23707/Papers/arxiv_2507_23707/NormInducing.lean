module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Luis Garrido Cavalcante, Tomasz
   Piotrowski, Slawomir Stanczak, "Cellular, Cell-less, and Everything in Between: A Unified
   Framework for Utility Region Analysis in Wireless Networks", arXiv:2507.23707 (v6),
   https://arxiv.org/abs/2507.23707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.LinearAlgebra.Matrix.InverseZMatrix
public import Papers.arxiv_2507_23707.SpectralTheory

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Norm-Inducing General Interference Mappings and Induced Minkowski Norms

Formalization of Section II.B (`proposition.qnorm` through `example.induced_norm`,
`scheduling.tex` lines 321–433) of Cavalcante, Piotrowski, and
Stanczak, `arXiv:2507.23707v6`.

## Main declarations

* `IsNormCoupledPair.spectralGauge_smul`, `IsNormCoupledPair.spectralGauge_pos_of_ne_zero`,
  `IsNormCoupledPair.spectralGauge_eq_zero_iff`, `IsNormCoupledPair.spectralGauge_mono`,
  `IsNormCoupledPair.continuousOn_spectralGauge`: Proposition 2 (`proposition.qnorm` (i)–(iv)),
  including the coordinate support-reduction argument proving strict positivity of
  $g_{T_{\|\cdot\|}}(x) = \rho(\mathrm{diag}(x) T_{\|\cdot\|})$ on $\mathbb{R}_+^N \setminus \{0\}$.
* `coneUnitBall`, `inducedBody`, `IsNormCoupledPair.isCompact_coneUnitBall`,
  `IsNormCoupledPair.convex_coneUnitBall`, `IsNormCoupledPair.inducedBody_eq_mix`,
  `IsNormCoupledPair.isCenteredSymmetricConvexBody_inducedBody`,
  `IsNormCoupledPair.inducedBody_inter_orthant`,
  `IsNormCoupledPair.gauge_inducedBody_eq_spectralGauge`: Proposition 3 (`prop.norm`,
  `eq.minkowski`, `eq.setc`, `eq.ineq1`, `eq.ineq2`).
* `IsNormInducing`, `inducedMinkowskiNorm`, `inducedMinkowskiNorm_apply_of_mem_orthant`:
  Definition 5 (`def.norm_inducing`).
* `isNormInducing_mulVec_of_pos_isInverseZMatrix`,
  `inducedMinkowskiNorm_mulVec_of_pos_isInverseZMatrix`: Example 4 (`example.M`).
* `perronRoot_diagonal_mul_convexOn_of_posSemidef`,
  `spectralGauge_mulVec_convexOn_of_posSemidef`,
  `perronRoot_diagonal_mul_of_triangular`,
  `perronRoot_diagonal_mul_convexOn_of_triangular`,
  `spectralGauge_mulVec_convexOn_of_triangular`: Remark 2 (`remark.triangular` (i)–(ii)).
* `spectralGauge_affine_polyhedral`, `isNormInducing_affine_polyhedral`,
  `inducedMinkowskiNorm_affine_polyhedral`: Example 5 (`example.induced_norm`, `eq.Gnorm`).

## Source correspondence

* Source: `scheduling.tex` (`arXiv:2507.23707v6`).
* Proposition 2 (`proposition.qnorm`), Proposition 3 (`prop.norm`), Eqs. (12)–(15) (`eq.minkowski`,
  `eq.setc`, `eq.ineq1`, `eq.ineq2`), Definition 5 (`def.norm_inducing`), Example 4 (`example.M`),
  Remark 2 (`remark.triangular`), Example 5 (`example.induced_norm`), Eq. (16) (`eq.Gnorm`).
-/

public section

namespace Papers.arxiv_2507_23707

open Filter Set
open scoped Matrix Pointwise Topology

section PrivateHelpers

variable {N : ℕ}

private lemma ort_at {x : Fin N → ℝ} (hx : x ∈ orthant N) (i : Fin N) : 0 ≤ x i :=
  mem_orthant_iff.mp hx i

private lemma mk_ort {x : Fin N → ℝ} (h : ∀ i, 0 ≤ x i) : x ∈ orthant N :=
  mem_orthant_iff.mpr h

private lemma zero_ort : (0 : Fin N → ℝ) ∈ orthant N :=
  mk_ort fun _ ↦ le_rfl

private lemma add_ort {x y : Fin N → ℝ} (hx : x ∈ orthant N) (hy : y ∈ orthant N) :
    x + y ∈ orthant N :=
  mk_ort fun i ↦ add_nonneg (ort_at hx i) (ort_at hy i)

private lemma smul_ort {c : ℝ} (hc : 0 ≤ c) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    c • x ∈ orthant N :=
  mk_ort fun i ↦ mul_nonneg hc (ort_at hx i)

private lemma pos_at {x : Fin N → ℝ} (hx : x ∈ posOrthant N) (i : Fin N) : 0 < x i :=
  mem_posOrthant_iff.mp hx i

private lemma mk_pos {x : Fin N → ℝ} (h : ∀ i, 0 < x i) : x ∈ posOrthant N :=
  mem_posOrthant_iff.mpr h

private lemma ones_pos (N : ℕ) : (fun _ : Fin N ↦ (1 : ℝ)) ∈ posOrthant N :=
  mk_pos fun _ ↦ zero_lt_one

private lemma pos_ne_zero [NeZero N] {x : Fin N → ℝ} (hx : x ∈ posOrthant N) : x ≠ 0 :=
  fun h0 ↦ by
    have h1 := pos_at hx ⟨0, NeZero.pos N⟩
    have h2 : x ⟨0, NeZero.pos N⟩ = 0 := by simpa using congrFun h0 ⟨0, NeZero.pos N⟩
    linarith

private def singleOne (i : Fin N) : Fin N → ℝ := Pi.single i 1

private lemma singleOne_mem_orthant (i : Fin N) : singleOne i ∈ orthant N :=
  mk_ort fun j ↦ by
    dsimp only [singleOne]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

private lemma singleOne_ne_zero (i : Fin N) : singleOne i ≠ 0 := fun h0 ↦ by
  have h1 : singleOne i i = 0 := congrFun h0 i
  simp [singleOne] at h1

private lemma smul_singleOne_le_of_mem_orthant {x : Fin N → ℝ} (hx : x ∈ orthant N) (i : Fin N) :
    x i • singleOne i ≤ x := fun j ↦ by
  dsimp only [singleOne]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, ort_at hx j]

private lemma isGeneralInterference_congr_orthant {G₁ G₂ : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG₁ : IsGeneralInterference G₁) (heq : ∀ x ∈ orthant N, G₂ x = G₁ x) :
    IsGeneralInterference G₂ := by
  rcases (isGeneralInterference_def G₁).mp hG₁ with ⟨hc, hnn, hmo, hsm⟩
  refine (isGeneralInterference_def G₂).mpr
    ⟨hc.congr heq, fun x hx ↦ heq x hx ▸ hnn x hx,
      fun x y hx hy hxy ↦ by rw [heq x hx, heq y hy]; exact hmo hx hy hxy,
      fun x hx α hα ↦ ?_⟩
  rw [heq (α • x) (smul_ort hα.le hx), heq x hx]
  exact hsm hx hα

end PrivateHelpers

/-! ### 1. Proposition 2 (`proposition.qnorm`): Cone-Norm Properties of `spectralGauge` -/

section PropositionQNorm

variable {N : ℕ}

/-- Congruence of `IsNormCoupledPair` under mappings agreeing on `orthant N`. -/
theorem IsNormCoupledPair.congr_orthant {T₁ T₂ TNorm₁ TNorm₂ : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T₁ TNorm₁ ν)
    (hT_congr : ∀ x ∈ orthant N, T₂ x = T₁ x)
    (hTNorm_congr : ∀ x ∈ orthant N, TNorm₂ x = TNorm₁ x) :
    IsNormCoupledPair T₂ TNorm₂ ν := by
  obtain ⟨hT₁, hTNorm₁, 𝒴, δ, hδ, hne, hq, hT_eq, hTNorm_eq⟩ :=
    (isNormCoupledPair_def T₁ TNorm₁ ν).mp hPair
  have hT₂ : IsStandardInterference T₂ := by
    rcases (isStandardInterference_def T₁).mp hT₁ with ⟨hc, hp, hm, hs⟩
    refine (isStandardInterference_def T₂).mpr
      ⟨hc.congr hT_congr, fun x hx ↦ hT_congr x hx ▸ hp x hx,
        fun x y hx hy hxy ↦ by rw [hT_congr x hx, hT_congr y hy]; exact hm hx hy hxy,
        fun x hx α hα i ↦ ?_⟩
    rw [hT_congr (α • x) (smul_ort (zero_lt_one.trans hα).le hx), hT_congr x hx]
    exact hs hx hα i
  have hTNorm₂ : IsGeneralInterference TNorm₂ :=
    isGeneralInterference_congr_orthant hTNorm₁ hTNorm_congr
  exact (isNormCoupledPair_def T₂ TNorm₂ ν).mpr ⟨hT₂, hTNorm₂, 𝒴, δ, hδ, hne, hq,
    fun n x hx ↦ by rw [congrFun (hT_congr x hx) n, hT_eq n x hx],
    fun n x hx ↦ by rw [congrFun (hTNorm_congr x hx) n, hTNorm_eq n x hx]⟩

/-- **Proposition 2 (i) (`proposition.qnorm` (i), `scheduling.tex:329`)**:
positive homogeneity of `spectralGauge TNorm` on `orthant N`. -/
theorem IsNormCoupledPair.spectralGauge_smul {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) {α : ℝ} (hα : 0 < α)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    spectralGauge TNorm (α • x) = α * spectralGauge TNorm x :=
  hPair.isGeneralInterference.spectralGauge_smul hα hx

/-- **Proposition 2 (ii), strict positivity (`proposition.qnorm` (ii), `scheduling.tex:330, 338`)**:
for any nonzero `x ∈ orthant N`, `0 < spectralGauge TNorm x`, proved via support reduction to the
strictly positive coordinates of `x`. -/
theorem IsNormCoupledPair.spectralGauge_pos_of_ne_zero {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) {x : Fin N → ℝ}
    (hx : x ∈ orthant N) (hx0 : x ≠ 0) : 0 < spectralGauge TNorm x := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun i ↦ 0 < x i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  have hi₀S : i₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, lt_of_le_of_ne (ort_at hx i₀) (Ne.symm hi₀)⟩
  have hS_ne : S.Nonempty := ⟨i₀, hi₀S⟩
  set M : ℕ := S.card
  have hM_pos : 0 < M := Finset.card_pos.mpr hS_ne
  have : NeZero M := ⟨hM_pos.ne'⟩
  let e : Fin M ≃ {i // i ∈ S} := (Finset.equivFin S).symm
  let embed : (Fin M → ℝ) → (Fin N → ℝ) :=
    fun y i ↦ if hi : i ∈ S then y (e.symm ⟨i, hi⟩) else 0
  let proj : (Fin N → ℝ) → (Fin M → ℝ) := fun z j ↦ z (e j).1
  have hproj_embed : ∀ y : Fin M → ℝ, proj (embed y) = y := fun y ↦ by
    ext j
    have hj : (e j).1 ∈ S := (e j).2
    simp only [proj, embed, hj, ↓reduceDIte]
    exact congrArg y (e.symm_apply_apply j)
  have hembed_add : ∀ y₁ y₂ : Fin M → ℝ, embed (y₁ + y₂) = embed y₁ + embed y₂ := fun y₁ y₂ ↦ by
    ext i; by_cases hi : i ∈ S <;> simp [embed, hi]
  have hembed_smul : ∀ (c : ℝ) (y : Fin M → ℝ), embed (c • y) = c • embed y := fun c y ↦ by
    ext i; by_cases hi : i ∈ S <;> simp [embed, hi]
  have hembed_ort : ∀ {y : Fin M → ℝ}, y ∈ orthant M → embed y ∈ orthant N := fun hy ↦
    mk_ort fun i ↦ by
      by_cases hi : i ∈ S
      · simp [embed, hi, ort_at hy _]
      · simp [embed, hi]
  have hembed_mono : ∀ {y₁ y₂ : Fin M → ℝ}, y₁ ≤ y₂ → embed y₁ ≤ embed y₂ := fun hle i ↦ by
    by_cases hi : i ∈ S
    · simp [embed, hi, hle _]
    · simp [embed, hi]
  have hembed_cont : Continuous embed := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ S
    · simpa [embed, hi] using continuous_apply (e.symm ⟨i, hi⟩)
    · simpa [embed, hi] using continuous_const
  have hproj_cont : Continuous proj :=
    continuous_pi fun j ↦ continuous_apply (e j).1
  let νStar : MonotoneNorm M :=
    { toFun := fun y ↦ ν (embed y)
      nonneg' := fun y ↦ ν.nonneg (embed y)
      add_le' := fun y₁ y₂ ↦ by rw [hembed_add]; exact ν.add_le _ _
      smul' := fun c y ↦ by rw [hembed_smul]; exact ν.smul c _
      eq_zero_of_map_eq_zero' := fun y hy ↦ by
        have h0 : embed y = 0 := ν.eq_zero_iff.mp hy
        ext j
        have hj := congrFun (hproj_embed y).symm j
        simpa [h0, proj] using hj
      mono' := fun _ _ hy₁ hy₂ hle ↦
        ν.mono (hembed_ort hy₁) (hembed_ort hy₂) (hembed_mono hle) }
  obtain ⟨hT, hTNorm, ι, hne, h, u, δ, hδ, hh, hu, hT_eq, hTNorm_eq⟩ :=
    (isNormCoupledPair_iff_exists_indexed.{0} T TNorm ν).mp hPair
  let TRed : (Fin M → ℝ) → (Fin M → ℝ) := fun y ↦ proj (T (embed y))
  let TNormRed : (Fin M → ℝ) → (Fin M → ℝ) := fun y ↦ proj (TNorm (embed y))
  have hcontTRed : ContinuousOn TRed (orthant M) :=
    hproj_cont.continuousOn.comp
      (hT.continuousOn.comp hembed_cont.continuousOn fun _ hy ↦ hembed_ort hy)
      (mapsTo_univ _ _)
  have hcontTNormRed : ContinuousOn TNormRed (orthant M) :=
    hproj_cont.continuousOn.comp
      (hTNorm.continuousOn.comp hembed_cont.continuousOn fun _ hy ↦ hembed_ort hy)
      (mapsTo_univ _ _)
  have hhRed : ∀ (j : Fin M) (k : ι (e j).1),
      IsGeneralInterferenceFn (fun y ↦ h (e j).1 k (embed y)) := fun j k ↦ by
    rcases (isGeneralInterferenceFn_def _).mp (hh (e j).1 k) with ⟨hc, hn, hm, hhom⟩
    refine (isGeneralInterferenceFn_def _).mpr
      ⟨hc.comp hembed_cont.continuousOn fun _ hy ↦ hembed_ort hy,
        fun y hy ↦ hn (embed y) (hembed_ort hy),
        fun y₁ y₂ hy₁ hy₂ hle ↦ hm (hembed_ort hy₁) (hembed_ort hy₂) (hembed_mono hle),
        fun y hy α hα ↦ ?_⟩
    rw [hembed_smul]
    exact hhom (hembed_ort hy) hα
  have hPairRed : IsNormCoupledPair TRed TNormRed νStar :=
    IsNormCoupledPair.of_continuousOn hcontTRed hcontTNormRed
      (fun j ↦ hne (e j).1) hδ hhRed (fun j k ↦ hu (e j).1 k)
      (fun j y hy ↦ hT_eq (e j).1 (embed y) (hembed_ort hy))
      (fun j y hy ↦ hTNorm_eq (e j).1 (embed y) (hembed_ort hy))
  have hxRed_pos : proj x ∈ posOrthant M :=
    mk_pos fun j ↦ (Finset.mem_filter.mp (e j).2).2
  have hPairD := hPairRed.diagonal_mul hxRed_pos
  set ρ : ℝ := nlSpectralRadius (fun y ↦ Matrix.diagonal (proj x) *ᵥ TNormRed y)
  have hρ_pos : 0 < ρ := hPairD.nlSpectralRadius_pos
  let uTilde : Fin M → ℝ := hPairD.isStandardInterference.conditionalEigenvector νStar
  have huTilde_pos : uTilde ∈ posOrthant M :=
    hPairD.isStandardInterference.conditionalEigenvector_mem_posOrthant νStar
  have huTilde_ort : uTilde ∈ orthant M := posOrthant_subset_orthant M huTilde_pos
  have huTilde_eig : Matrix.diagonal (proj x) *ᵥ TNormRed uTilde = ρ • uTilde := by
    rw [hPairD.apply_eq_of_norm_eq_one huTilde_ort
      (hPairD.isStandardInterference.norm_conditionalEigenvector νStar),
      hPairD.isStandardInterference.map_conditionalEigenvector νStar,
      ← hPairD.nlSpectralRadius_eq_conditionalEigenvalue]
  let w : Fin N → ℝ := embed uTilde
  have hw_ort : w ∈ orthant N := hembed_ort huTilde_ort
  have hw_ne : w ≠ 0 := fun hw0 ↦ pos_ne_zero huTilde_pos <| by
    ext j
    have hj := congrFun (hproj_embed uTilde).symm j
    simpa [w, hw0, proj] using hj
  have hw_eig : Matrix.diagonal x *ᵥ TNorm w = ρ • w := by
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ S
    · set j : Fin M := e.symm ⟨i, hi⟩
      have hej : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      have hj_eig := congrFun huTilde_eig j
      simp only [Matrix.mulVec_diagonal, TNormRed, proj, Pi.smul_apply, smul_eq_mul] at hj_eig
      have hw_i : w i = uTilde j := by simp [w, embed, hi, j]
      rw [hw_i, ← hej]
      exact hj_eig
    · have hxi : x i = 0 := by
        have hnot : ¬ 0 < x i := fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
        exact le_antisymm (not_lt.mp hnot) (ort_at hx i)
      have hwi : w i = 0 := by simp [w, embed, hi]
      rw [hxi, hwi, zero_mul, mul_zero]
  rw [spectralGauge_apply]
  exact hρ_pos.trans_le <|
    (hTNorm.diagonal_mul hx).le_nlSpectralRadius_of_eigenvector hw_ort hw_ne hρ_pos.le hw_eig

/-- **Proposition 2 (ii) (`proposition.qnorm` (ii), `scheduling.tex:330`)**:
for `x ∈ orthant N`, `spectralGauge TNorm x = 0` if and only if `x = 0`. -/
theorem IsNormCoupledPair.spectralGauge_eq_zero_iff {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) {x : Fin N → ℝ}
    (hx : x ∈ orthant N) :
    spectralGauge TNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ spectralGauge_zero TNorm⟩
  by_contra hne
  exact (hPair.spectralGauge_pos_of_ne_zero hx hne).ne' h0

/-- **Proposition 2 (iii) (`proposition.qnorm` (iii), `scheduling.tex:331`)**:
monotonicity of `spectralGauge TNorm` on `orthant N`. -/
theorem IsNormCoupledPair.spectralGauge_mono {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) {x y : Fin N → ℝ}
    (hx : x ∈ orthant N) (hy : y ∈ orthant N) (hxy : x ≤ y) :
    spectralGauge TNorm x ≤ spectralGauge TNorm y :=
  hPair.isGeneralInterference.spectralGauge_mono hx hy hxy

/-- **Proposition 2 (iv) (`proposition.qnorm` (iv), `scheduling.tex:332`)**:
continuity of `spectralGauge TNorm` on `orthant N`. -/
theorem IsNormCoupledPair.continuousOn_spectralGauge {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) :
    ContinuousOn (spectralGauge TNorm) (orthant N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hconst : spectralGauge TNorm = fun _ ↦ spectralGauge TNorm 0 :=
      funext fun x ↦ congrArg (spectralGauge TNorm) (Subsingleton.elim x 0)
    rw [hconst]
    exact continuousOn_const
  · have : NeZero N := ⟨hN.ne'⟩
    exact hPair.isGeneralInterference.continuousOn_spectralGauge

end PropositionQNorm

/-! ### 2. Proposition 3 (`prop.norm`): Cone Unit Ball, Induced Convex Body, and Gauge Identity -/

section PropositionNorm

variable {N : ℕ}

/-- The **cone unit ball** $C_G := \{x \in \mathbb{R}_+^N \mid g_G(x) \le 1\}$ (`prop.norm`,
`eq.setc` in `scheduling.tex:359, 370`). -/
def coneUnitBall (G : (Fin N → ℝ) → (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  {x ∈ orthant N | spectralGauge G x ≤ 1}

/-- Definitional expansion of `coneUnitBall`. -/
theorem coneUnitBall_def (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    coneUnitBall G = {x ∈ orthant N | spectralGauge G x ≤ 1} := by rfl

/-- Membership characterization for `coneUnitBall`. -/
@[simp, grind =]
theorem mem_coneUnitBall_iff {G : (Fin N → ℝ) → (Fin N → ℝ)} {x : Fin N → ℝ} :
    x ∈ coneUnitBall G ↔ x ∈ orthant N ∧ spectralGauge G x ≤ 1 := by rfl

/-- The origin always belongs to `coneUnitBall G`. -/
theorem zero_mem_coneUnitBall (G : (Fin N → ℝ) → (Fin N → ℝ)) : (0 : Fin N → ℝ) ∈ coneUnitBall G :=
  ⟨zero_ort, (spectralGauge_zero G).trans_le zero_le_one⟩

/-- `coneUnitBall G` is always nonempty. -/
theorem nonempty_coneUnitBall (G : (Fin N → ℝ) → (Fin N → ℝ)) : (coneUnitBall G).Nonempty :=
  ⟨0, zero_mem_coneUnitBall G⟩

/-- The **symmetrized induced convex body** $S_G := \mathrm{conv}(C_G \cup -C_G)$ (`prop.norm`,
`scheduling.tex:359`). -/
def inducedBody (G : (Fin N → ℝ) → (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  convexHull ℝ (coneUnitBall G ∪ -coneUnitBall G)

/-- Definitional expansion of `inducedBody`. -/
theorem inducedBody_def (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    inducedBody G = convexHull ℝ (coneUnitBall G ∪ -coneUnitBall G) := by rfl

/-- `inducedBody G` is convex. -/
theorem convex_inducedBody (G : (Fin N → ℝ) → (Fin N → ℝ)) : Convex ℝ (inducedBody G) :=
  convex_convexHull ℝ _

/-- `coneUnitBall G` is contained in `inducedBody G`. -/
theorem coneUnitBall_subset_inducedBody (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    coneUnitBall G ⊆ inducedBody G :=
  fun _ hx ↦ subset_convexHull ℝ _ (Or.inl hx)

/-- `-coneUnitBall G` is contained in `inducedBody G`. -/
theorem neg_coneUnitBall_subset_inducedBody (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    -coneUnitBall G ⊆ inducedBody G :=
  fun _ hx ↦ subset_convexHull ℝ _ (Or.inr hx)

/-- Closedness of `coneUnitBall TNorm` for any norm-coupled pair (without needing convexity). -/
theorem IsNormCoupledPair.isClosed_coneUnitBall {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) :
    IsClosed (coneUnitBall TNorm) :=
  hPair.continuousOn_spectralGauge.preimage_isClosed_of_isClosed (isClosed_orthant N) isClosed_Iic

/-- Boundedness of `coneUnitBall TNorm` for any norm-coupled pair (without needing convexity). -/
theorem IsNormCoupledPair.isBounded_coneUnitBall {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) :
    Bornology.IsBounded (coneUnitBall TNorm) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Set.Finite.isBounded (Set.toFinite _)
  · have : NeZero N := ⟨hN.ne'⟩
    have hg_pos : ∀ i : Fin N, 0 < spectralGauge TNorm (singleOne i) := fun i ↦
      hPair.spectralGauge_pos_of_ne_zero (singleOne_mem_orthant i) (singleOne_ne_zero i)
    set R : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin N ↦ (spectralGauge TNorm (singleOne i))⁻¹)
    have hR_nn : 0 ≤ R :=
      (inv_pos.mpr (hg_pos ⟨0, hN⟩)).le.trans
        (Finset.le_sup' (fun i : Fin N ↦ (spectralGauge TNorm (singleOne i))⁻¹)
          (Finset.mem_univ ⟨0, hN⟩))
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nn]
    intro i
    rw [Real.norm_of_nonneg (ort_at hx.1 i)]
    refine le_trans ?_ (Finset.le_sup'
      (fun j : Fin N ↦ (spectralGauge TNorm (singleOne j))⁻¹) (Finset.mem_univ i))
    rcases eq_or_lt_of_le (ort_at hx.1 i) with hxi0 | hxi_pos
    · rw [← hxi0]; exact (inv_pos.mpr (hg_pos i)).le
    · have hle : spectralGauge TNorm (x i • singleOne i) ≤ spectralGauge TNorm x :=
        hPair.spectralGauge_mono (smul_ort hxi_pos.le (singleOne_mem_orthant i)) hx.1
          (smul_singleOne_le_of_mem_orthant hx.1 i)
      rw [hPair.spectralGauge_smul hxi_pos (singleOne_mem_orthant i)] at hle
      rw [← one_div, le_div_iff₀ (hg_pos i)]
      exact hle.trans hx.2

/-- Compactness of `coneUnitBall TNorm` for any norm-coupled pair (without needing convexity). -/
theorem IsNormCoupledPair.isCompact_coneUnitBall {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) :
    IsCompact (coneUnitBall TNorm) :=
  Metric.isCompact_of_isClosed_isBounded hPair.isClosed_coneUnitBall hPair.isBounded_coneUnitBall

/-- Downward comprehensiveness of `coneUnitBall TNorm` on `orthant N` (`scheduling.tex:367`). -/
theorem IsNormCoupledPair.isDownwardComprehensive_coneUnitBall
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    IsDownwardComprehensive (coneUnitBall TNorm) :=
  isDownwardComprehensive_iff.mpr fun _ _ hx hy hyx ↦
    ⟨hy, (hPair.spectralGauge_mono hy hx.1 hyx).trans hx.2⟩

/-- `coneUnitBall TNorm` has nonempty interior in `Fin N → ℝ` (`scheduling.tex:367`). -/
theorem IsNormCoupledPair.interior_coneUnitBall_nonempty [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    (interior (coneUnitBall TNorm)).Nonempty := by
  let e : Fin N → ℝ := fun _ ↦ 1
  have he_ort : e ∈ orthant N := posOrthant_subset_orthant N (ones_pos N)
  have hc_pos : 0 < spectralGauge TNorm e :=
    hPair.spectralGauge_pos_of_ne_zero he_ort (pos_ne_zero (ones_pos N))
  let x₀ : Fin N → ℝ := (2 * spectralGauge TNorm e)⁻¹ • e
  let r : ℝ := (4 * spectralGauge TNorm e)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  refine ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ r, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr_pos⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hy_bounds : ∀ i : Fin N, 0 ≤ y i ∧ y i ≤ (spectralGauge TNorm e)⁻¹ := fun i ↦ by
    have hi0 : |y i - x₀ i| ≤ ‖y - x₀‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x₀) i
    have hi : |y i - (2 * spectralGauge TNorm e)⁻¹| ≤ r := by
      simpa [x₀, e] using hi0.trans hy.le
    have h1 := (abs_le.mp hi).1
    have h2 := (abs_le.mp hi).2
    have hrel1 : 0 ≤ (2 * spectralGauge TNorm e)⁻¹ - r := by
      dsimp only [r]; field_simp [hc_pos.ne']; norm_num
    have hrel2 : (2 * spectralGauge TNorm e)⁻¹ + r ≤ (spectralGauge TNorm e)⁻¹ := by
      dsimp only [r]; field_simp [hc_pos.ne']; norm_num
    exact ⟨by linarith, by linarith⟩
  have hy_ort : y ∈ orthant N := mk_ort fun i ↦ (hy_bounds i).1
  have hce_ort : (spectralGauge TNorm e)⁻¹ • e ∈ orthant N :=
    smul_ort (inv_pos.mpr hc_pos).le he_ort
  refine ⟨hy_ort, ?_⟩
  calc spectralGauge TNorm y
      ≤ spectralGauge TNorm ((spectralGauge TNorm e)⁻¹ • e) :=
        hPair.spectralGauge_mono hy_ort hce_ort fun i ↦ by simpa [e] using (hy_bounds i).2
    _ = 1 := by
        rw [hPair.spectralGauge_smul (inv_pos.mpr hc_pos) he_ort, inv_mul_cancel₀ hc_pos.ne']

/-- Convexity of `spectralGauge TNorm` on `orthant N` from convexity on `posOrthant N`
(`prop.norm`, `scheduling.tex:367`). -/
theorem IsNormCoupledPair.convexOn_orthant_spectralGauge [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm)) :
    ConvexOn ℝ (orthant N) (spectralGauge TNorm) :=
  hPair.isGeneralInterference.convexOn_orthant_spectralGauge_of_posOrthant hconv

/-- Subadditivity (triangle inequality) of `spectralGauge TNorm` on `orthant N` when convex on
`posOrthant N` (`prop.norm`, `scheduling.tex:367`). -/
theorem IsNormCoupledPair.spectralGauge_add_le [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm))
    {x y : Fin N → ℝ} (hx : x ∈ orthant N) (hy : y ∈ orthant N) :
    spectralGauge TNorm (x + y) ≤ spectralGauge TNorm x + spectralGauge TNorm y := by
  have hconv_ort := hPair.convexOn_orthant_spectralGauge hconv
  have hhalf : (0 : ℝ) < 1 / 2 := by positivity
  have hmid := hconv_ort.2 hx hy hhalf.le hhalf.le (by ring)
  have hsmul_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) :=
    (smul_add (1 / 2 : ℝ) x y).symm
  rw [hsmul_eq, hPair.spectralGauge_smul hhalf (add_ort hx hy)] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- Convexity of `coneUnitBall TNorm` when `spectralGauge TNorm` is convex on `posOrthant N`. -/
theorem IsNormCoupledPair.convex_coneUnitBall [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm)) :
    Convex ℝ (coneUnitBall TNorm) := by
  have hconv_ort := hPair.convexOn_orthant_spectralGauge hconv
  intro x hx y hy a b ha hb hab
  refine ⟨convex_orthant N hx.1 hy.1 ha hb hab, ?_⟩
  calc spectralGauge TNorm (a • x + b • y)
      ≤ a * spectralGauge TNorm x + b * spectralGauge TNorm y :=
        hconv_ort.2 hx.1 hy.1 ha hb hab
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

private lemma convexHull_union_neg_eq_mix {C : Set (Fin N → ℝ)}
    (h0 : (0 : Fin N → ℝ) ∈ C) (hC : Convex ℝ C) :
    convexHull ℝ (C ∪ -C) =
      {z : Fin N → ℝ | ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ C, ∃ v ∈ C, z = t • u - (1 - t) • v} := by
  let M : Set (Fin N → ℝ) :=
    {z : Fin N → ℝ | ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ C, ∃ v ∈ C, z = t • u - (1 - t) • v}
  have hsub_M : C ∪ -C ⊆ M := by
    rintro z (hz | hz)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, z, hz, 0, h0, by simp⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, h0, -z, hz, by simp⟩
  have hM_sub : M ⊆ convexHull ℝ (C ∪ -C) := by
    rintro _ ⟨t, ht, u, hu, v, hv, rfl⟩
    have hu' : u ∈ convexHull ℝ (C ∪ -C) := subset_convexHull ℝ _ (Or.inl hu)
    have hv' : -v ∈ convexHull ℝ (C ∪ -C) := subset_convexHull ℝ _ (Or.inr (by simpa using hv))
    simpa [smul_neg, sub_eq_add_neg] using
      (convex_convexHull ℝ (C ∪ -C)) hu' hv' ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  have hM_conv : Convex ℝ M := by
    rintro _ ⟨t₁, ht₁, u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨t₂, ht₂, u₂, hu₂, v₂, hv₂, rfl⟩ a b ha hb hab
    let t : ℝ := a * t₁ + b * t₂
    have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
    have ht1 : t ≤ 1 := by
      calc a * t₁ + b * t₂ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left ht₁.2 ha) (mul_le_mul_of_nonneg_left ht₂.2 hb)
        _ = 1 := by linarith
    have h1t_eq : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by
      dsimp only [t]; linarith
    have hex_u : ∃ u ∈ C, t • u = (a * t₁) • u₁ + (b * t₂) • u₂ := by
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have hat₁ : a * t₁ = 0 :=
          le_antisymm (by dsimp only [t] at ht_zero; linarith [mul_nonneg hb ht₂.1])
            (mul_nonneg ha ht₁.1)
        have hbt₂ : b * t₂ = 0 := by dsimp only [t] at ht_zero; linarith
        exact ⟨0, h0, by simp [← ht_zero, hat₁, hbt₂]⟩
      · refine ⟨(a * t₁ / t) • u₁ + (b * t₂ / t) • u₂,
          hC hu₁ hu₂ (div_nonneg (mul_nonneg ha ht₁.1) ht_pos.le)
            (div_nonneg (mul_nonneg hb ht₂.1) ht_pos.le)
            (by rw [← add_div, div_eq_one_iff_eq ht_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht_pos.ne',
          mul_div_cancel₀ _ ht_pos.ne']
    have hex_v : ∃ v ∈ C, (1 - t) • v = (a * (1 - t₁)) • v₁ + (b * (1 - t₂)) • v₂ := by
      have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      rcases eq_or_lt_of_le h1t_nn with h1t_zero | h1t_pos
      · have hat₁ : a * (1 - t₁) = 0 := le_antisymm
          (by linarith [mul_nonneg hb (sub_nonneg.mpr ht₂.2)])
          (mul_nonneg ha (sub_nonneg.mpr ht₁.2))
        have hbt₂ : b * (1 - t₂) = 0 := by linarith
        exact ⟨0, h0, by simp [← h1t_zero, hat₁, hbt₂]⟩
      · refine ⟨(a * (1 - t₁) / (1 - t)) • v₁ + (b * (1 - t₂) / (1 - t)) • v₂,
          hC hv₁ hv₂ (div_nonneg (mul_nonneg ha (sub_nonneg.mpr ht₁.2)) h1t_pos.le)
            (div_nonneg (mul_nonneg hb (sub_nonneg.mpr ht₂.2)) h1t_pos.le)
            (by rw [← add_div, ← h1t_eq, div_self h1t_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1t_pos.ne',
          mul_div_cancel₀ _ h1t_pos.ne']
    obtain ⟨u, hu, hu_eq⟩ := hex_u
    obtain ⟨v, hv, hv_eq⟩ := hex_v
    refine ⟨t, ⟨ht0, ht1⟩, u, hu, v, hv, ?_⟩
    rw [hu_eq, hv_eq]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact Subset.antisymm (convexHull_min hsub_M hM_conv) hM_sub

/-- Mixture characterization of `inducedBody TNorm` as
`{t • u - (1 - t) • v | t ∈ [0, 1], u, v ∈ coneUnitBall TNorm}` (`prop.norm`). -/
theorem IsNormCoupledPair.inducedBody_eq_mix [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm)) :
    inducedBody TNorm =
      {z : Fin N → ℝ | ∃ t ∈ Icc (0 : ℝ) 1,
        ∃ u ∈ coneUnitBall TNorm, ∃ v ∈ coneUnitBall TNorm, z = t • u - (1 - t) • v} :=
  convexHull_union_neg_eq_mix (zero_mem_coneUnitBall TNorm) (hPair.convex_coneUnitBall hconv)

/-- Compactness of `inducedBody TNorm` under `posOrthant N`-convexity of `spectralGauge TNorm`. -/
theorem IsNormCoupledPair.isCompact_inducedBody [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm)) :
    IsCompact (inducedBody TNorm) := by
  let Kprod := Icc (0 : ℝ) 1 ×ˢ (coneUnitBall TNorm ×ˢ coneUnitBall TNorm)
  have hK_comp : IsCompact Kprod :=
    isCompact_Icc.prod (hPair.isCompact_coneUnitBall.prod hPair.isCompact_coneUnitBall)
  let mix : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) → (Fin N → ℝ) :=
    fun p ↦ p.1 • p.2.1 - (1 - p.1) • p.2.2
  have hmix_cont : Continuous mix :=
    (continuous_fst.smul (continuous_fst.comp continuous_snd)).sub
      ((continuous_const.sub continuous_fst).smul (continuous_snd.comp continuous_snd))
  have himg : mix '' Kprod = inducedBody TNorm := by
    rw [hPair.inducedBody_eq_mix hconv]
    ext z
    constructor
    · rintro ⟨⟨t, u, v⟩, ⟨ht, hu, hv⟩, rfl⟩
      exact ⟨t, ht, u, hu, v, hv, rfl⟩
    · rintro ⟨t, ht, u, hu, v, hv, rfl⟩
      exact ⟨(t, u, v), ⟨ht, hu, hv⟩, rfl⟩
  exact himg ▸ hK_comp.image hmix_cont

/-- **Proposition 3, centered symmetric convex body (`prop.norm`, `scheduling.tex:359–368`)**:
`inducedBody TNorm` is a `Convex.IsCenteredSymmetricConvexBody`. -/
theorem IsNormCoupledPair.isCenteredSymmetricConvexBody_inducedBody [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm)) :
    Convex.IsCenteredSymmetricConvexBody (inducedBody TNorm) := by
  have hcomp := hPair.isCompact_inducedBody hconv
  refine ⟨convex_inducedBody TNorm, hcomp.isClosed, hcomp.isBounded, ?_, ?_⟩
  · let e : Fin N → ℝ := fun _ ↦ 1
    have he_ort : e ∈ orthant N := posOrthant_subset_orthant N (ones_pos N)
    have hc_pos : 0 < spectralGauge TNorm e :=
      hPair.spectralGauge_pos_of_ne_zero he_ort (pos_ne_zero (ones_pos N))
    let r : ℝ := (2 * spectralGauge TNorm e)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (mul_pos two_pos hc_pos)
    refine mem_interior.mpr ⟨Metric.ball 0 r, fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    let u : Fin N → ℝ := (2 : ℝ) • posPartVec y
    let v : Fin N → ℝ := (2 : ℝ) • posPartVec (-y)
    have hu_ort : u ∈ orthant N := smul_ort two_pos.le (posPartVec_mem_orthant y)
    have hv_ort : v ∈ orthant N := smul_ort two_pos.le (posPartVec_mem_orthant (-y))
    have hce_ort : (spectralGauge TNorm e)⁻¹ • e ∈ orthant N :=
      smul_ort (inv_pos.mpr hc_pos).le he_ort
    have hce_gauge : spectralGauge TNorm ((spectralGauge TNorm e)⁻¹ • e) = 1 := by
      rw [hPair.spectralGauge_smul (inv_pos.mpr hc_pos) he_ort, inv_mul_cancel₀ hc_pos.ne']
    have habs_le : ∀ i : Fin N, 2 * |y i| ≤ (spectralGauge TNorm e)⁻¹ := fun i ↦ by
      have hi0 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      have hi : |y i| ≤ r := hi0.trans hy.le
      calc 2 * |y i| ≤ 2 * r := mul_le_mul_of_nonneg_left hi two_pos.le
        _ = (spectralGauge TNorm e)⁻¹ := by dsimp only [r]; field_simp [hc_pos.ne']
    have hu_le : u ≤ (spectralGauge TNorm e)⁻¹ • e := fun i ↦ by
      simp only [u, e, Pi.smul_apply, posPartVec_apply, smul_eq_mul, mul_one]
      exact (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) two_pos.le).trans
        (habs_le i)
    have hv_le : v ≤ (spectralGauge TNorm e)⁻¹ • e := fun i ↦ by
      simp only [v, e, Pi.smul_apply, posPartVec_apply, Pi.neg_apply, smul_eq_mul, mul_one]
      exact (mul_le_mul_of_nonneg_left
        (max_le (neg_le_abs _) (abs_nonneg _)) two_pos.le).trans (habs_le i)
    have hu_mem : u ∈ coneUnitBall TNorm :=
      ⟨hu_ort, (hPair.spectralGauge_mono hu_ort hce_ort hu_le).trans_eq hce_gauge⟩
    have hv_mem : v ∈ coneUnitBall TNorm :=
      ⟨hv_ort, (hPair.spectralGauge_mono hv_ort hce_ort hv_le).trans_eq hce_gauge⟩
    rw [hPair.inducedBody_eq_mix hconv]
    refine ⟨1 / 2, ⟨by positivity, by norm_num⟩, u, hu_mem, v, hv_mem, ?_⟩
    ext i
    simp only [u, v, Pi.sub_apply, Pi.smul_apply, posPartVec_apply, Pi.neg_apply, smul_eq_mul]
    rcases le_or_gt 0 (y i) with hyi | hyi
    · rw [max_eq_left hyi, max_eq_right (neg_nonpos.mpr hyi)]; ring
    · rw [max_eq_right hyi.le, max_eq_left (neg_nonneg.mpr hyi.le)]; ring
  · intro z hz
    rw [hPair.inducedBody_eq_mix hconv] at hz ⊢
    rcases hz with ⟨t, ht, u, hu, v, hv, rfl⟩
    refine ⟨1 - t, ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩, v, hv, u, hu, ?_⟩
    ext i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Proposition 3, level-set recovery (`eq.setc`, `scheduling.tex:369–370`)**:
intersecting `inducedBody TNorm` with `orthant N` recovers `coneUnitBall TNorm` exactly. -/
theorem IsNormCoupledPair.inducedBody_inter_orthant [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm)) :
    inducedBody TNorm ∩ orthant N = coneUnitBall TNorm := by
  apply Subset.antisymm
  · rintro x ⟨hxS, hx_ort⟩
    rw [hPair.inducedBody_eq_mix hconv] at hxS
    rcases hxS with ⟨t, ht, u, hu, v, hv, hx_eq⟩
    have hle_tu : x ≤ t • u := fun i ↦ by
      rw [hx_eq]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg (sub_nonneg.mpr ht.2) (ort_at hv.1 i)]
    rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
    · have hx0 : x = 0 := by
        ext i
        have hi_le : x i ≤ 0 := by simpa [← ht0] using hle_tu i
        exact le_antisymm hi_le (ort_at hx_ort i)
      exact hx0 ▸ zero_mem_coneUnitBall TNorm
    · refine ⟨hx_ort, ?_⟩
      calc spectralGauge TNorm x
          ≤ spectralGauge TNorm (t • u) :=
            hPair.spectralGauge_mono hx_ort (smul_ort ht_pos.le hu.1) hle_tu
        _ = t * spectralGauge TNorm u := hPair.spectralGauge_smul ht_pos hu.1
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hu.2 ht_pos.le
        _ ≤ 1 := by linarith [ht.2]
  · exact fun x hx ↦ ⟨coneUnitBall_subset_inducedBody TNorm hx, hx.1⟩

/-- **Proposition 3, pointwise gauge agreement (`eq.ineq1`, `eq.ineq2`, `scheduling.tex:373–381`)**:
the Minkowski gauge `gauge (inducedBody TNorm)` agrees pointwise with `spectralGauge TNorm` on
`orthant N`. -/
theorem IsNormCoupledPair.gauge_inducedBody_eq_spectralGauge [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm))
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    gauge (inducedBody TNorm) x = spectralGauge TNorm x := by
  have hBody := hPair.isCenteredSymmetricConvexBody_inducedBody hconv
  by_cases hx0 : x = 0
  · subst hx0; rw [gauge_zero, spectralGauge_zero]
  · apply le_antisymm
    · -- `eq.ineq1`: `(g(x))⁻¹ • x ∈ C ⊆ S` implies `gauge S x ≤ g(x)`.
      have hg_pos : 0 < spectralGauge TNorm x := hPair.spectralGauge_pos_of_ne_zero hx hx0
      have hmem_C : (spectralGauge TNorm x)⁻¹ • x ∈ coneUnitBall TNorm := by
        refine ⟨smul_ort (inv_pos.mpr hg_pos).le hx, ?_⟩
        rw [hPair.spectralGauge_smul (inv_pos.mpr hg_pos) hx, inv_mul_cancel₀ hg_pos.ne']
      have hmem_S : (spectralGauge TNorm x)⁻¹ • x ∈ inducedBody TNorm :=
        coneUnitBall_subset_inducedBody TNorm hmem_C
      have hgle : gauge (inducedBody TNorm) ((spectralGauge TNorm x)⁻¹ • x) ≤ 1 :=
        hBody.mem_iff_gauge_le_one.mp hmem_S
      rw [hBody.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos)] at hgle
      exact ((inv_mul_le_iff₀ hg_pos).mp hgle).trans_eq (mul_one _)
    · -- `eq.ineq2`: `(gauge S x)⁻¹ • x ∈ S ∩ ℝ_+^N = C` implies `g(x) ≤ gauge S x`.
      have hγ_pos : 0 < gauge (inducedBody TNorm) x := hBody.pos_gauge_of_ne_zero hx0
      have hmem_S : (gauge (inducedBody TNorm) x)⁻¹ • x ∈ inducedBody TNorm := by
        rw [hBody.mem_iff_gauge_le_one, hBody.gauge_smul, abs_of_pos (inv_pos.mpr hγ_pos),
          inv_mul_cancel₀ hγ_pos.ne']
      have hmem_C : (gauge (inducedBody TNorm) x)⁻¹ • x ∈ coneUnitBall TNorm := by
        rw [← hPair.inducedBody_inter_orthant hconv]
        exact ⟨hmem_S, smul_ort (inv_pos.mpr hγ_pos).le hx⟩
      have hgle : spectralGauge TNorm ((gauge (inducedBody TNorm) x)⁻¹ • x) ≤ 1 := hmem_C.2
      rw [hPair.spectralGauge_smul (inv_pos.mpr hγ_pos) hx] at hgle
      exact ((inv_mul_le_iff₀ hγ_pos).mp hgle).trans_eq (mul_one _)

end PropositionNorm

/-! ### 3. Definition 5 (`def.norm_inducing`): Norm-Inducing Mappings and `inducedMinkowskiNorm` -/

section DefinitionNormInducing

variable {N : ℕ}

/-- **Definition 5 (`def.norm_inducing`, `scheduling.tex:386–389`)**:
a general interference mapping `G` is **norm-inducing** if it belongs to a norm-coupled pair
`(T, G, ν)` and its spectral gauge `spectralGauge G` is convex on `posOrthant N`. -/
def IsNormInducing (G : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  (∃ (T : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N), IsNormCoupledPair T G ν) ∧
    ConvexOn ℝ (posOrthant N) (spectralGauge G)

/-- Definitional expansion of `IsNormInducing`. -/
theorem isNormInducing_def (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsNormInducing G ↔
      (∃ (T : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N), IsNormCoupledPair T G ν) ∧
        ConvexOn ℝ (posOrthant N) (spectralGauge G) := by rfl

/-- Simp characterization of `IsNormInducing`. -/
@[simp, grind =]
theorem isNormInducing_iff {G : (Fin N → ℝ) → (Fin N → ℝ)} :
    IsNormInducing G ↔
      (∃ (T : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N), IsNormCoupledPair T G ν) ∧
        ConvexOn ℝ (posOrthant N) (spectralGauge G) := by rfl

/-- Constructor building `IsNormInducing TNorm` from `IsNormCoupledPair T TNorm ν` and convexity
of `spectralGauge TNorm` on `posOrthant N`. -/
theorem IsNormCoupledPair.isNormInducing {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν)
    (hconv : ConvexOn ℝ (posOrthant N) (spectralGauge TNorm)) :
    IsNormInducing TNorm :=
  ⟨⟨T, ν, hPair⟩, hconv⟩

/-- Every norm-inducing mapping is a general interference mapping. -/
theorem IsNormInducing.isGeneralInterference {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsNormInducing G) : IsGeneralInterference G := by
  obtain ⟨⟨_, _, hPair⟩, _⟩ := hG
  exact hPair.isGeneralInterference

/-- Convexity of `spectralGauge G` on `posOrthant N` for a norm-inducing mapping `G`. -/
theorem IsNormInducing.convexOn_posOrthant {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsNormInducing G) : ConvexOn ℝ (posOrthant N) (spectralGauge G) :=
  hG.2

/-- Convexity of `spectralGauge G` on `orthant N` for a norm-inducing mapping `G`. -/
theorem IsNormInducing.convexOn_orthant [NeZero N] {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsNormInducing G) : ConvexOn ℝ (orthant N) (spectralGauge G) :=
  hG.isGeneralInterference.convexOn_orthant_spectralGauge_of_posOrthant hG.2

/-- Compactness of `coneUnitBall G` for a norm-inducing mapping `G`. -/
theorem IsNormInducing.isCompact_coneUnitBall {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsNormInducing G) : IsCompact (coneUnitBall G) := by
  obtain ⟨⟨_, _, hPair⟩, _⟩ := hG
  exact hPair.isCompact_coneUnitBall

/-- Convexity of `coneUnitBall G` for a norm-inducing mapping `G`. -/
theorem IsNormInducing.convex_coneUnitBall [NeZero N] {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsNormInducing G) : Convex ℝ (coneUnitBall G) := by
  obtain ⟨⟨_, _, hPair⟩, hconv⟩ := hG
  exact hPair.convex_coneUnitBall hconv

/-- `inducedBody G` is a centered symmetric convex body when `G` is norm-inducing (`N ≥ 1`). -/
theorem IsNormInducing.isCenteredSymmetricConvexBody_inducedBody [NeZero N]
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsNormInducing G) :
    Convex.IsCenteredSymmetricConvexBody (inducedBody G) := by
  obtain ⟨⟨_, _, hPair⟩, hconv⟩ := hG
  exact hPair.isCenteredSymmetricConvexBody_inducedBody hconv

/-- **The Minkowski monotone norm induced by `G` (`eq.minkowski`, `def.norm_inducing`,
`scheduling.tex:361–364, 386–389`)**: the gauge functional `gauge (inducedBody G)` bundled as a
`MonotoneNorm N`. Note that the underlying norm function `gauge (inducedBody G)` depends solely on
`G` and not on the choice of coupled pair `(T, ν)`. -/
noncomputable def inducedMinkowskiNorm [NeZero N] (G : (Fin N → ℝ) → (Fin N → ℝ))
    (hG : IsNormInducing G) : MonotoneNorm N where
  toFun := gauge (inducedBody G)
  nonneg' x := gauge_nonneg x
  add_le' x y := hG.isCenteredSymmetricConvexBody_inducedBody.gauge_add_le x y
  smul' c x := hG.isCenteredSymmetricConvexBody_inducedBody.gauge_smul c x
  eq_zero_of_map_eq_zero' x hx :=
    hG.isCenteredSymmetricConvexBody_inducedBody.gauge_eq_zero_iff.mp hx
  mono' x y hx hy hxy := by
    obtain ⟨⟨_, _, hPair⟩, hconv⟩ := hG
    rw [hPair.gauge_inducedBody_eq_spectralGauge hconv hx,
      hPair.gauge_inducedBody_eq_spectralGauge hconv hy]
    exact hPair.spectralGauge_mono hx hy hxy

/-- Evaluation of `inducedMinkowskiNorm G hG` as `gauge (inducedBody G) x` (`eq.minkowski`). -/
theorem inducedMinkowskiNorm_apply [NeZero N] (G : (Fin N → ℝ) → (Fin N → ℝ))
    (hG : IsNormInducing G) (x : Fin N → ℝ) :
    inducedMinkowskiNorm G hG x = gauge (inducedBody G) x := by rfl

/-- On `orthant N`, `inducedMinkowskiNorm G hG` coincides with `spectralGauge G`
(`prop.norm`, `scheduling.tex:364`). -/
@[simp]
theorem inducedMinkowskiNorm_apply_of_mem_orthant [NeZero N] (G : (Fin N → ℝ) → (Fin N → ℝ))
    (hG : IsNormInducing G) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    inducedMinkowskiNorm G hG x = spectralGauge G x := by
  obtain ⟨⟨_, _, hPair⟩, hconv⟩ := hG
  exact hPair.gauge_inducedBody_eq_spectralGauge hconv hx

/-- Level-set identity `{x ∈ orthant N | inducedMinkowskiNorm G hG x ≤ 1} = coneUnitBall G`
(`eq.setc`, `scheduling.tex:370`). -/
theorem inducedMinkowskiNorm_orthant_le_one_eq_coneUnitBall [NeZero N]
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (hG : IsNormInducing G) :
    {x ∈ orthant N | inducedMinkowskiNorm G hG x ≤ 1} = coneUnitBall G := by
  ext x
  simp only [mem_sep_iff, mem_coneUnitBall_iff]
  exact and_congr_right fun hx ↦ by rw [inducedMinkowskiNorm_apply_of_mem_orthant G hG hx]

end DefinitionNormInducing

/-! ### 4. Example 4 (`example.M`): Strictly Positive Inverse Z-Matrices -/

section ExampleInverseZMatrix

variable {N : ℕ}

/-- **Example 4 (`example.M`, `scheduling.tex:393–399`)**:
for any strictly entrywise positive inverse Z-matrix `M : Matrix (Fin N) (Fin N) ℝ` (`N ≥ 1`), the
linear mapping `fun x ↦ M *ᵥ x` is norm-inducing via Perron–Frobenius rank-1 splitting and
Friedland's convexity theorem (`Matrix.perronRoot_diagonal_mul_convexOn`). -/
theorem isNormInducing_mulVec_of_pos_isInverseZMatrix [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM_pos : ∀ i j, 0 < M i j) (hM_inv : M.IsInverseZMatrix) :
    IsNormInducing (fun x ↦ M *ᵥ x) := by
  refine ⟨?_, ?_⟩
  · -- Extract Perron right and left eigenvectors `r, l ∈ posOrthant N` and rank-1 split `M`.
    obtain ⟨_, _, r, hr_pos, _⟩ := Matrix.exists_mulVec_eq_smul_of_pos hM_pos
    have hMT_pos : ∀ i j : Fin N, 0 < Mᵀ i j := fun i j ↦ hM_pos j i
    obtain ⟨_, _, l, hl_pos, _⟩ := Matrix.exists_mulVec_eq_smul_of_pos hMT_pos
    set ε : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ M p.1 p.2 / (l p.1 * r p.2))
    have hε_pos : 0 < ε :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦
        div_pos (hM_pos p.1 p.2) (mul_pos (hl_pos p.1) (hr_pos p.2))
    let M₁ : Matrix (Fin N) (Fin N) ℝ := M - ε • Matrix.vecMulVec l r
    have hM₁_nn : ∀ i j : Fin N, 0 ≤ M₁ i j := fun i j ↦ by
      have hinf := Finset.inf'_le (fun p : Fin N × Fin N ↦ M p.1 p.2 / (l p.1 * r p.2))
        (Finset.mem_univ (i, j))
      have hle : ε * (l i * r j) ≤ M i j :=
        (le_div_iff₀ (mul_pos (hl_pos i) (hr_pos j))).mp hinf
      simpa [M₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using
        sub_nonneg.mpr hle
    let ν : MonotoneNorm N := weightedL1Norm (mk_pos hr_pos)
    have hεl_pos : ε • l ∈ posOrthant N := mk_pos fun i ↦ mul_pos hε_pos (hl_pos i)
    have hPair₀ := isNormCoupledPair_affine hM₁_nn hεl_pos ν
    refine ⟨fun x ↦ M₁ *ᵥ x + ε • l, ν, hPair₀.congr_orthant (fun _ _ ↦ rfl) fun x hx ↦ ?_⟩
    ext i
    have hνx : ν x = ∑ j : Fin N, r j * x j := by
      simp only [ν, weightedL1Norm_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (ort_at hx j)]
    simp only [M₁, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hνx]
    rw [Finset.mul_sum]
    have hsum : (∑ j : Fin N, l i * r j * x j) = l i * ∑ j : Fin N, r j * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← Finset.mul_sum, hsum]
    ring
  · have hM_nn : M.IsEntrywiseNonneg := fun i j ↦ (hM_pos i j).le
    have hFriedland := (Matrix.perronRoot_diagonal_mul_convexOn hM_nn hM_inv).subset
      (fun x hx i ↦ (pos_at hx i).le) (convex_posOrthant N)
    exact hFriedland.congr fun x hx ↦
      (spectralGauge_mulVec (fun i j ↦ (hM_pos i j).le) (posOrthant_subset_orthant N hx)).symm

/-- **Example 4, induced norm formula (`example.M`, `scheduling.tex:395`)**:
for a strictly positive inverse Z-matrix `M`, the induced norm evaluates on `orthant N` to
`Matrix.perronRoot (Matrix.diagonal x * M)`. -/
theorem inducedMinkowskiNorm_mulVec_of_pos_isInverseZMatrix [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM_pos : ∀ i j, 0 < M i j) (hM_inv : M.IsInverseZMatrix)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    inducedMinkowskiNorm (fun y ↦ M *ᵥ y)
        (isNormInducing_mulVec_of_pos_isInverseZMatrix hM_pos hM_inv) x =
      Matrix.perronRoot (Matrix.diagonal x * M) := by
  rw [inducedMinkowskiNorm_apply_of_mem_orthant _ _ hx]
  exact spectralGauge_mulVec (fun i j ↦ (hM_pos i j).le) hx

end ExampleInverseZMatrix

/-! ### 5. Remark 2 (`remark.triangular`): Positive Semidefinite and Triangular Matrices -/

section RemarkTriangularAndPSD

variable {N : ℕ}

private lemma perronRoot_eq_of_charpoly_eq {A B : Matrix (Fin N) (Fin N) ℝ}
    (hchar : A.charpoly = B.charpoly) :
    Matrix.perronRoot A = Matrix.perronRoot B := by
  have hmap_char : (A.map Complex.ofReal).charpoly = (B.map Complex.ofReal).charpoly := by
    change (A.map (algebraMap ℝ ℂ)).charpoly = (B.map (algebraMap ℝ ℂ)).charpoly
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hchar]
  have hspec : spectrum ℂ (A.map Complex.ofReal) = spectrum ℂ (B.map Complex.ofReal) := by
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hmap_char]
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

/-- **Remark 2 (i) (`remark.triangular` (i), `scheduling.tex:402–403`)**:
for any symmetric positive semidefinite matrix `M : Matrix (Fin N) (Fin N) ℝ`, the map
`x ↦ Matrix.perronRoot (Matrix.diagonal x * M)` is convex on `orthant N` (in fact, on the entire
space `Fin N → ℝ` via the C*-algebra identity
$\rho(\mathrm{diag}(x) M) = \|M^{1/2} \mathrm{diag}(x) M^{1/2}\|_2$, without needing the
irreducibility hypothesis of Stanczak–Wiczanowski–Boche 2009, Theorem 1.51). -/
theorem perronRoot_diagonal_mul_convexOn_of_posSemidef {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) :
    ConvexOn ℝ (orthant N) (fun x ↦ Matrix.perronRoot (Matrix.diagonal x * M)) := by
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  let S : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt M
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let C : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun x ↦ (S * Matrix.diagonal x * S).map Complex.ofReal
  have hρ_eq : ∀ x : Fin N → ℝ, Matrix.perronRoot (Matrix.diagonal x * M) = ‖C x‖ := fun x ↦ by
    have hchar : (Matrix.diagonal x * M).charpoly = (S * Matrix.diagonal x * S).charpoly := by
      calc (Matrix.diagonal x * M).charpoly
          = ((Matrix.diagonal x * S) * S).charpoly := by rw [Matrix.mul_assoc, hS_sq]
        _ = (S * (Matrix.diagonal x * S)).charpoly := Matrix.charpoly_mul_comm _ _
        _ = (S * Matrix.diagonal x * S).charpoly := by rw [Matrix.mul_assoc]
    have hA_herm : (S * Matrix.diagonal x * S).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt M (Matrix.isHermitian_diagonal x)
    have hC_sa : IsSelfAdjoint (C x) := by
      change (C x)ᴴ = C x
      ext i j
      have hij : (S * Matrix.diagonal x * S) j i = (S * Matrix.diagonal x * S) i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA_herm i) j
      simp [C, Matrix.conjTranspose_apply, hij]
    rw [perronRoot_eq_of_charpoly_eq hchar, Matrix.perronRoot_def]
    exact hC_sa.toReal_spectralRadius_complex_eq_norm
  refine ⟨convex_orthant N, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, hρ_eq]
  have hdiag_lin :
      Matrix.diagonal (a • x + b • y) = a • Matrix.diagonal x + b • Matrix.diagonal y := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hA_lin : S * Matrix.diagonal (a • x + b • y) * S =
      a • (S * Matrix.diagonal x * S) + b • (S * Matrix.diagonal y * S) := by
    rw [hdiag_lin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hlin : C (a • x + b • y) = (a : ℂ) • C x + (b : ℂ) • C y := by
    ext i j
    simp [C, hA_lin]
  calc ‖C (a • x + b • y)‖
      = ‖(a : ℂ) • C x + (b : ℂ) • C y‖ := by rw [hlin]
    _ ≤ ‖(a : ℂ) • C x‖ + ‖(b : ℂ) • C y‖ := norm_add_le _ _
    _ = a * ‖C x‖ + b * ‖C y‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- **Remark 2 (i), spectral gauge form (`remark.triangular` (i), `scheduling.tex:402–403`)**:
for any entrywise nonnegative positive semidefinite matrix `M`, `spectralGauge (fun y ↦ M *ᵥ y)`
is convex on `orthant N`. -/
theorem spectralGauge_mulVec_convexOn_of_posSemidef {M : Matrix (Fin N) (Fin N) ℝ}
    (hM_nn : ∀ i j, 0 ≤ M i j) (hM_psd : M.PosSemidef) :
    ConvexOn ℝ (orthant N) (spectralGauge (fun y ↦ M *ᵥ y)) :=
  (perronRoot_diagonal_mul_convexOn_of_posSemidef hM_psd).congr
    fun _ hx ↦ (spectralGauge_mulVec hM_nn hx).symm

/-- **Remark 2 (ii), lower-triangular formula (`remark.triangular` (ii), `scheduling.tex:403`)**:
for an entrywise nonnegative lower-triangular matrix `M` (`N ≥ 1`) and `x ∈ orthant N`,
`Matrix.perronRoot (Matrix.diagonal x * M) = max_n (x n * M n n)`. -/
theorem perronRoot_diagonal_mul_of_isLowerTriangular [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (htri : M.IsLowerTriangular) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    Matrix.perronRoot (Matrix.diagonal x * M) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ x i * M i i) := by
  have hnn : (Matrix.diagonal x * M).IsEntrywiseNonneg := fun i j ↦ by
    simpa [Matrix.diagonal_mul] using mul_nonneg (ort_at hx i) (hM i j)
  have hlt : (Matrix.diagonal x * M).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp [Matrix.diagonal_mul, htri hij']
  simpa [Matrix.diagonal_mul] using Matrix.perronRoot_of_isLowerTriangular hnn hlt

/-- **Remark 2 (ii), upper-triangular formula (`remark.triangular` (ii), `scheduling.tex:403`)**:
for an entrywise nonnegative upper-triangular matrix `M` (`N ≥ 1`) and `x ∈ orthant N`,
`Matrix.perronRoot (Matrix.diagonal x * M) = max_n (x n * M n n)`. -/
theorem perronRoot_diagonal_mul_of_isUpperTriangular [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (htri : M.IsUpperTriangular) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    Matrix.perronRoot (Matrix.diagonal x * M) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ x i * M i i) := by
  have htr : (Matrix.diagonal x * M)ᵀ = Mᵀ * Matrix.diagonal x := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hnn : (Mᵀ * Matrix.diagonal x).IsEntrywiseNonneg := fun i j ↦ by
    simpa [Matrix.mul_diagonal] using mul_nonneg (hM j i) (ort_at hx j)
  have hlt : (Mᵀ * Matrix.diagonal x).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp [Matrix.mul_diagonal, Matrix.transpose_apply, htri hij']
  rw [← Matrix.perronRoot_transpose, htr, Matrix.perronRoot_of_isLowerTriangular hnn hlt]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by
    simp [Matrix.mul_diagonal, mul_comm]

/-- **Remark 2 (ii), unified triangular formula (`remark.triangular` (ii), `scheduling.tex:403`)**:
for any entrywise nonnegative upper- or lower-triangular matrix `M` (`N ≥ 1`) and `x ∈ orthant N`,
`Matrix.perronRoot (Matrix.diagonal x * M) = max_n (x n * M n n)`. -/
theorem perronRoot_diagonal_mul_of_triangular [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (htri : M.IsUpperTriangular ∨ M.IsLowerTriangular)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    Matrix.perronRoot (Matrix.diagonal x * M) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ x i * M i i) :=
  htri.elim (fun hU ↦ perronRoot_diagonal_mul_of_isUpperTriangular hM hU hx)
    (fun hL ↦ perronRoot_diagonal_mul_of_isLowerTriangular hM hL hx)

/-- **Remark 2 (ii), convexity (`remark.triangular` (ii), `scheduling.tex:403–404`)**:
for any entrywise nonnegative upper- or lower-triangular matrix `M`, the map
`x ↦ Matrix.perronRoot (Matrix.diagonal x * M)` is convex on `orthant N`. -/
theorem perronRoot_diagonal_mul_convexOn_of_triangular {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (htri : M.IsUpperTriangular ∨ M.IsLowerTriangular) :
    ConvexOn ℝ (orthant N) (fun x ↦ Matrix.perronRoot (Matrix.diagonal x * M)) := by
  refine ⟨convex_orthant N, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.perronRoot_eq_zero_of_isEmpty]
  · have : NeZero N := ⟨hN.ne'⟩
    have hxy : a • x + b • y ∈ orthant N := convex_orthant N hx hy ha hb hab
    dsimp only
    rw [perronRoot_diagonal_mul_of_triangular hM htri hxy,
      perronRoot_diagonal_mul_of_triangular hM htri hx,
      perronRoot_diagonal_mul_of_triangular hM htri hy]
    simp only [smul_eq_mul]
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
    calc (a • x + b • y) i * M i i
        = a * (x i * M i i) + b * (y i * M i i) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ a * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ x j * M j j) +
          b * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ y j * M j j) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j : Fin N ↦ x j * M j j) (Finset.mem_univ i)) ha)
            (mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j : Fin N ↦ y j * M j j) (Finset.mem_univ i)) hb)

/-- **Remark 2 (ii), spectral gauge form (`remark.triangular` (ii), `scheduling.tex:403–404`)**:
for any entrywise nonnegative upper- or lower-triangular matrix `M`,
`spectralGauge (fun y ↦ M *ᵥ y)` is convex on `orthant N`. -/
theorem spectralGauge_mulVec_convexOn_of_triangular {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (htri : M.IsUpperTriangular ∨ M.IsLowerTriangular) :
    ConvexOn ℝ (orthant N) (spectralGauge (fun y ↦ M *ᵥ y)) :=
  (perronRoot_diagonal_mul_convexOn_of_triangular hM htri).congr
    fun _ hx ↦ (spectralGauge_mulVec hM hx).symm

end RemarkTriangularAndPSD

/-! ### 6. Example 5 (`example.induced_norm`, `eq.Gnorm`): Polyhedral Affine Mappings -/

section ExamplePolyhedralAffine

variable {N K : ℕ}

private lemma continuousOn_finset_sup' [NeZero K] {α : Type*} [TopologicalSpace α] {S : Set α}
    {f : Fin K → α → ℝ} (hf : ∀ k, ContinuousOn (f k) S) :
    ContinuousOn (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ f k x)) S := by
  classical
  have h : ∀ (s : Finset (Fin K)) (hs : s.Nonempty),
      ContinuousOn (fun x ↦ s.sup' hs (fun k ↦ f k x)) S := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert j s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf j
      · have hmax : ContinuousOn
            (fun x ↦ max (f j x) (s.sup' hs' (fun k ↦ f k x))) S :=
          continuous_max.comp_continuousOn ((hf j).prodMk (ih hs'))
        exact hmax.congr fun x _ ↦ Finset.sup'_insert hs' (fun k ↦ f k x)
  exact h Finset.univ Finset.univ_nonempty

private lemma convexOn_finset_sup' [NeZero K] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {f : Fin K → E → ℝ} (hf : ∀ k, ConvexOn ℝ S (f k)) :
    ConvexOn ℝ S (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ f k x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_
  calc f k (a • x + b • y)
      ≤ a * f k x + b * f k y := (hf k).2 hx hy ha hb hab
    _ ≤ a * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ f j x) +
        b * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ f j y) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin K ↦ f j x) (Finset.mem_univ k)) ha)
          (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j : Fin K ↦ f j y) (Finset.mem_univ k)) hb)

/-- **Exact spectral-gauge formula for polyhedral affine mappings (`eq.Gnorm`, `eq.ineqa`,
`scheduling.tex:413–415, 429`)**:
for any entrywise nonnegative `M`, `u ∈ posOrthant N`, and polyhedral monotone norm `ν` with
weights `a : Fin K → Fin N → ℝ`, on the entire nonnegative cone `orthant N` we have
`spectralGauge (fun y ↦ M *ᵥ y + ν y • u) x = max_k perronRoot (diagonal x * (M + u (a k)ᵀ))`. -/
theorem spectralGauge_affine_polyhedral [NeZero N] [NeZero K]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j) {u : Fin N → ℝ} (hu : u ∈ posOrthant N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    spectralGauge (fun y ↦ M *ᵥ y + ν y • u) x =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦
        Matrix.perronRoot (Matrix.diagonal x * (M + Matrix.vecMulVec u (a k)))) := by
  let TNorm : (Fin N → ℝ) → (Fin N → ℝ) := fun y ↦ M *ᵥ y + ν y • u
  obtain ⟨_, ha, _⟩ := isPolyhedralMonotoneNorm_iff.mp hpoly
  have hMk_nn : ∀ k : Fin K, ∀ i j : Fin N, 0 ≤ (M + Matrix.vecMulVec u (a k)) i j :=
    fun k i j ↦ add_nonneg (hM i j) (mul_nonneg (pos_at hu i).le (ort_at (ha k).1 j))
  -- Step 1: exact identity on `posOrthant N` via `nlSpectralRadius_affine_polyhedral`.
  have hpos_eq : ∀ z ∈ posOrthant N, spectralGauge TNorm z =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦
        Matrix.perronRoot (Matrix.diagonal z * (M + Matrix.vecMulVec u (a k)))) := fun z hz ↦ by
    have hrewrite : (fun y ↦ Matrix.diagonal z *ᵥ TNorm y) =
        fun y ↦ (Matrix.diagonal z * M) *ᵥ y + ν y • (Matrix.diagonal z *ᵥ u) := by
      ext y i
      simp only [TNorm, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    have hMz_nn : ∀ i j : Fin N, 0 ≤ (Matrix.diagonal z * M) i j := fun i j ↦ by
      rw [Matrix.diagonal_mul]; exact mul_nonneg (pos_at hz i).le (hM i j)
    have huz_pos : Matrix.diagonal z *ᵥ u ∈ posOrthant N := mk_pos fun i ↦ by
      rw [Matrix.mulVec_diagonal]; exact mul_pos (pos_at hz i) (pos_at hu i)
    rw [spectralGauge_apply, hrewrite, nlSpectralRadius_affine_polyhedral hMz_nn huz_pos hpoly]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
    congr 1
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mulVec_diagonal, Matrix.vecMulVec_apply, mul_add, mul_assoc]
  -- Step 2: extend from `posOrthant N` to `orthant N` by continuity of both sides.
  have hPair := isNormCoupledPair_affine hM hu ν
  have hcont_lhs : ContinuousOn (spectralGauge TNorm) (orthant N) :=
    hPair.continuousOn_spectralGauge
  have hcont_rhs : ContinuousOn (fun z ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K ↦ Matrix.perronRoot (Matrix.diagonal z * (M + Matrix.vecMulVec u (a k)))))
      (orthant N) := by
    refine continuousOn_finset_sup' fun k ↦ ?_
    exact (isGeneralInterference_mulVec (hMk_nn k)).continuousOn_spectralGauge.congr
      fun z hz ↦ (spectralGauge_mulVec (hMk_nn k) hz).symm
  let e : Fin N → ℝ := fun _ ↦ 1
  let zSeq : ℕ → Fin N → ℝ := fun m ↦ x + ((m : ℝ) + 1)⁻¹ • e
  have hz_pos : ∀ m : ℕ, zSeq m ∈ posOrthant N := fun m ↦
    mk_pos fun i ↦ add_pos_of_nonneg_of_pos (ort_at hx i) (mul_pos (by positivity) zero_lt_one)
  have hinv0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hz_lim : Tendsto zSeq atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i ↦ by simpa [zSeq, e] using tendsto_const_nhds.add hinv0
  have hz_within : Tendsto zSeq atTop (𝓝[orthant N] x) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hz_lim, Eventually.of_forall fun m ↦ posOrthant_subset_orthant N (hz_pos m)⟩
  have hL : Tendsto (fun m ↦ spectralGauge TNorm (zSeq m)) atTop (𝓝 (spectralGauge TNorm x)) :=
    (hcont_lhs.continuousWithinAt hx).tendsto.comp hz_within
  have hR : Tendsto (fun m ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K ↦ Matrix.perronRoot
        (Matrix.diagonal (zSeq m) * (M + Matrix.vecMulVec u (a k)))))
      atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦
        Matrix.perronRoot (Matrix.diagonal x * (M + Matrix.vecMulVec u (a k)))))) :=
    (hcont_rhs.continuousWithinAt hx).tendsto.comp hz_within
  exact tendsto_nhds_unique hL (hR.congr fun m ↦ (hpos_eq (zSeq m) (hz_pos m)).symm)

/-- **Example 5 (`example.induced_norm`, `scheduling.tex:408–432`)**:
for an entrywise nonnegative matrix `M`, `u ∈ posOrthant N`, and polyhedral monotone norm `ν` with
weights `a : Fin K → Fin N → ℝ`, if every rank-1 perturbation `M + Matrix.vecMulVec u (a k)` is an
inverse Z-matrix, then `fun y ↦ M *ᵥ y + ν y • u` is norm-inducing. -/
theorem isNormInducing_affine_polyhedral [NeZero N] [NeZero K]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j) {u : Fin N → ℝ} (hu : u ∈ posOrthant N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hInv : ∀ k : Fin K, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix) :
    IsNormInducing (fun y ↦ M *ᵥ y + ν y • u) := by
  obtain ⟨_, ha, _⟩ := isPolyhedralMonotoneNorm_iff.mp hpoly
  have hMk_nn : ∀ k : Fin K, (M + Matrix.vecMulVec u (a k)).IsEntrywiseNonneg :=
    fun k i j ↦ add_nonneg (hM i j) (mul_nonneg (pos_at hu i).le (ort_at (ha k).1 j))
  refine ⟨⟨fun y ↦ M *ᵥ y + u, ν, isNormCoupledPair_affine hM hu ν⟩, ?_⟩
  have hconv_sup : ConvexOn ℝ (posOrthant N) (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K ↦ Matrix.perronRoot (Matrix.diagonal x * (M + Matrix.vecMulVec u (a k))))) :=
    convexOn_finset_sup' (convex_posOrthant N) fun k ↦
      (Matrix.perronRoot_diagonal_mul_convexOn (hMk_nn k) (hInv k)).subset
        (fun x hx i ↦ (pos_at hx i).le) (convex_posOrthant N)
  exact hconv_sup.congr fun x hx ↦
    (spectralGauge_affine_polyhedral hM hu hpoly (posOrthant_subset_orthant N hx)).symm

/-- **Example 5, induced norm formula (`eq.Gnorm`, `scheduling.tex:413–415`)**:
under the hypotheses of `isNormInducing_affine_polyhedral`, the induced Minkowski norm evaluates
for all `x ∈ orthant N` to `max_k perronRoot (diagonal x * (M + vecMulVec u (a k)))`. -/
theorem inducedMinkowskiNorm_affine_polyhedral [NeZero N] [NeZero K]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j) {u : Fin N → ℝ} (hu : u ∈ posOrthant N)
    {ν : MonotoneNorm N} {a : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K a)
    (hInv : ∀ k : Fin K, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    inducedMinkowskiNorm (fun y ↦ M *ᵥ y + ν y • u)
        (isNormInducing_affine_polyhedral hM hu hpoly hInv) x =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦
        Matrix.perronRoot (Matrix.diagonal x * (M + Matrix.vecMulVec u (a k)))) := by
  rw [inducedMinkowskiNorm_apply_of_mem_orthant _ _ hx]
  exact spectralGauge_affine_polyhedral hM hu hpoly hx

end ExamplePolyhedralAffine

/-! ### 7. Concrete `2 × 2` Instantiations of Examples 4 and 5 -/

section ConcreteFinTwoExamples

/-- Concrete `2 × 2` instantiation of Example 4 (`example.M`): `M = ![![2, 1], ![1, 2]]` is
strictly positive with determinant `3 > 0`, so `fun x ↦ M *ᵥ x` is norm-inducing. -/
theorem isNormInducing_finTwo_two_one :
    IsNormInducing (fun x : Fin 2 → ℝ ↦ Matrix.of ![![(2 : ℝ), 1], ![1, 2]] *ᵥ x) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  have hM_pos : ∀ i j : Fin 2, 0 < M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_nn : M.IsEntrywiseNonneg := fun i j ↦ (hM_pos i j).le
  have hdet : 0 < M.det := by rw [Matrix.det_fin_two]; norm_num [M]
  exact isNormInducing_mulVec_of_pos_isInverseZMatrix hM_pos
    ((Matrix.isInverseZMatrix_finTwo_iff_det_pos hM_nn).mpr hdet)

/-- Concrete `2 × 2` instantiation of Example 5 (`example.induced_norm`): for
`M = ![![1, 1/2], ![1/2, 1]]`, `u = ![1/2, 1/2] ∈ posOrthant 2`, and the `ℓ₁` polyhedral monotone
norm `ν = weightedL1Norm (fun _ ↦ 1)`, `fun y ↦ M *ᵥ y + ν y • u` is norm-inducing. -/
theorem isNormInducing_finTwo_affine_l1 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 1]]
    let u : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    let ν : MonotoneNorm 2 := weightedL1Norm (mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one)
    IsNormInducing (fun y : Fin 2 → ℝ ↦ M *ᵥ y + ν y • u) := by
  intro M u ν
  have hM : ∀ i j : Fin 2, 0 ≤ M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hu : u ∈ posOrthant 2 := mk_pos fun i ↦ by fin_cases i <;> norm_num [u]
  let a : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hpoly : IsPolyhedralMonotoneNorm ν 1 a := by
    refine isPolyhedralMonotoneNorm_iff.mpr ⟨Nat.one_pos, fun _ ↦
      ⟨posOrthant_subset_orthant 2 (ones_pos 2), pos_ne_zero (ones_pos 2)⟩, fun x ↦ ?_⟩
    simp [ν, weightedL1Norm_apply, a, dotProduct, Fin.sum_univ_two]
  have hInv : ∀ k : Fin 1, (M + Matrix.vecMulVec u (a k)).IsInverseZMatrix := fun k ↦ by
    fin_cases k
    have hnn : (M + Matrix.vecMulVec u (a 0)).IsEntrywiseNonneg := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, M, u, a] <;> norm_num
    have hdet : 0 < (M + Matrix.vecMulVec u (a 0)).det := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, M, u, a]
      norm_num
    exact (Matrix.isInverseZMatrix_finTwo_iff_det_pos hnn).mpr hdet
  exact isNormInducing_affine_polyhedral hM hu hpoly hInv

end ConcreteFinTwoExamples

attribute [nolint defsWithUnderscore]
  coneUnitBall inducedBody IsNormInducing inducedMinkowskiNorm

end Papers.arxiv_2507_23707
