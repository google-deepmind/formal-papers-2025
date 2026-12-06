module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_01900.Universe

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Rigged Hilbert Space Completion, Proposition 1, and Manifold Extension (`arXiv:2511.01900`)

This module formalizes finite-lattice Lipschitz interpolation, the Gelfand triple embedding
$\Phi_r(\infty) \hookrightarrow L^2(\mathbb{R}^r) \hookrightarrow \Phi_r(\infty)^*$, Proposition 1
(`label{Prop1}`), the manifold extension to locally compact Borel metric spaces (lines 695–702,
covering both closed and open definable submanifolds of $\mathbb{R}^m$), and the box-function
$L^2$-embedding regularity note (`\label{defHstr}`, lines 524–541) under standard Lean axioms,
following Boris Zilber, *Dirac - von Neumann axioms in the setting of Continuous Model Theory*
(`arXiv:2511.01900`, `afterDaxioms.tex`).

## Main declarations

* `Papers.arxiv_2511_01900.exists_contTestSubmodule_restrict_eq`: finite-set Lipschitz
  interpolation showing `restrictToDisc n` is surjective onto `DiscTestSpace n`.
* `Papers.arxiv_2511_01900.compactLipschitzToLp`,
  `Papers.arxiv_2511_01900.compactLipschitzLpSubmodule`,
  `Papers.arxiv_2511_01900.compactLipschitzLpSubmodule_topologicalClosure`: density of compactly
  supported globally Lipschitz functions in $L^2(M, \mu)$ on any locally compact Borel metric
  space $M$ equipped with a regular measure $\mu$.
* `Papers.arxiv_2511_01900.manifoldQuantifier`,
  `Papers.arxiv_2511_01900.manifoldQuantifier_mem_compactLipschitzSubmodule`,
  `Papers.arxiv_2511_01900.manifoldQuantifierLM`,
  `Papers.arxiv_2511_01900.lpToCompactLipschitzDual`,
  `Papers.arxiv_2511_01900.injective_lpToCompactLipschitzDual`: manifold quantifier
  $\mathrm{E}^{\mathbb{M}} : \Phi_{r+1}(\mathbb{M}) \to \Phi_r(\mathbb{M})$ and Gelfand triple
  dual embedding $L^2(\mathbb{M}, \mu) \hookrightarrow \Phi(\mathbb{M})^*$.
* `Papers.arxiv_2511_01900.dense_contTestLpSubmodule`,
  `Papers.arxiv_2511_01900.dense_testLpSubmodule`:
  density of $\Phi_r(\infty)$ in $L^2(\mathbb{R}^r)$.
* `Papers.arxiv_2511_01900.lpToContTestDual`,
  `Papers.arxiv_2511_01900.injective_lpToContTestDual`: Gelfand triple antilinear dual
  embedding $L^2(\mathbb{R}^r) \hookrightarrow \Phi_r(\infty)^*$ and its injectivity.
* `Papers.arxiv_2511_01900.riggedCompletionEquiv`,
  `Papers.arxiv_2511_01900.riggedCompletionEquiv_unique`,
  `Papers.arxiv_2511_01900.extendTestOp`,
  `Papers.arxiv_2511_01900.riggedCompletionEquiv_conj_extendTestOp`: unitary uniqueness of the
  Hilbert completion and continuous operator extensions.
* `Papers.arxiv_2511_01900.finrank_discTestSpace`,
  `Papers.arxiv_2511_01900.discTestSpaceEquivEuclidean`: $\dim_{\mathbb{C}} \Phi_1(n) = n$ and
  unitary equivalence with $\mathbb{C}^n$.
* `Papers.arxiv_2511_01900.exists_zero_norm_nonzero_testSubmodule`: nonzero element of
  `testSubmodule 1` mapping to $0$ in $L^2(\mathbb{R})$.

## Source correspondence

* `afterDaxioms.tex` (Sections 3–4):
  * `\label{rigged}` (lines 435–461) & `\label{defHstr}` (lines 524–541):
    `exists_contTestSubmodule_restrict_eq`, `lpToContTestDual`, `injective_lpToContTestDual`,
    `exists_zero_norm_nonzero_testSubmodule`.
  * `\label{Prop1}` (lines 687–694): `dense_contTestLpSubmodule`, `dense_testLpSubmodule`,
    `riggedCompletionEquiv`, `riggedCompletionEquiv_apply`, `riggedCompletionEquiv_unique`,
    `extendTestOp`, `extendTestOp_apply`, `riggedCompletionEquiv_conj_extendTestOp`,
    `finrank_discTestSpace`, `discTestSpaceEquivEuclidean`.
  * Manifold extension (lines 695–702): `compactLipschitzToLp`, `compactLipschitzLpSubmodule`,
    `compactLipschitzLpSubmodule_topologicalClosure`, `manifoldQuantifier`,
    `manifoldQuantifier_mem_compactLipschitzSubmodule`, `manifoldQuantifierLM`,
    `lpToCompactLipschitzDual`, `injective_lpToCompactLipschitzDual`.

## Formalization Notes

* Zero-extended box-Lipschitz predicates in `testSubmodule 1` (`\label{defHstr}`, lines 524–541)
  include functions nonzero only on box boundaries (`exists_zero_norm_nonzero_testSubmodule`), so
  `testToLp 1` has a nontrivial kernel unless one quotients almost everywhere or restricts to
  continuous compactly supported test functions (`injective_contTestToLp`).
-/

@[expose] public section

namespace Papers.arxiv_2511_01900

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

private lemma lipschitzWith_mul_cutoff {M : Type*} [PseudoMetricSpace M] {u : M → ℂ} {χ : M → ℝ}
    {s : Set M} {K L Kχ : ℝ≥0} (hu : LipschitzOnWith K u s) (hχ : LipschitzWith Kχ χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχs : ∀ x ∉ s, χ x = 0)
    (hbd : ∀ x ∈ s, ‖u x‖ ≤ (L : ℝ)) :
    LipschitzWith (K + Kχ * L) (fun x ↦ (χ x : ℂ) * u x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hχ_dist : |χ x - χ y| ≤ (Kχ : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hχ.dist_le_mul x y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · calc
      dist ((χ x : ℂ) * u x) ((χ y : ℂ) * u y) =
          ‖(χ x : ℂ) * (u x - u y) + ((χ x - χ y : ℝ) : ℂ) * u y‖ := by
        rw [Complex.dist_eq]
        congr 1
        push_cast
        ring
      _ ≤ ‖(χ x : ℂ)‖ * ‖u x - u y‖ + ‖((χ x - χ y : ℝ) : ℂ)‖ * ‖u y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * (K * dist x y) + (Kχ * dist x y) * L := by
        gcongr
        · rw [Complex.norm_real, Real.norm_of_nonneg (hχ0 x)]
          exact hχ1 x
        · simpa [Complex.dist_eq] using hu.dist_le_mul x hx y hy
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact hχ_dist
        · exact hbd y hy
      _ = ((K + Kχ * L : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  · rw [hχs y hy]
    simp only [Complex.ofReal_zero, zero_mul, dist_zero_right]
    calc
      ‖(χ x : ℂ) * u x‖ = |χ x - χ y| * ‖u x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hχs y hy, sub_zero]
      _ ≤ (Kχ * dist x y) * L := by gcongr; exact hbd x hx
      _ ≤ ((K + Kχ * L : ℝ≥0) : ℝ) * dist x y := by
        push_cast
        nlinarith [dist_nonneg (x := x) (y := y), K.coe_nonneg]
  · rw [hχs x hx]
    simp only [Complex.ofReal_zero, zero_mul, dist_zero_left]
    calc
      ‖(χ y : ℂ) * u y‖ = |χ x - χ y| * ‖u y‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hχs x hx, zero_sub, abs_neg]
      _ ≤ (Kχ * dist x y) * L := by gcongr; exact hbd y hy
      _ ≤ ((K + Kχ * L : ℝ≥0) : ℝ) * dist x y := by
        push_cast
        nlinarith [dist_nonneg (x := x) (y := y), K.coe_nonneg]
  · rw [hχs x hx, hχs y hy]
    simp only [Complex.ofReal_zero, zero_mul, dist_self]
    positivity

private lemma lipschitzWith_cutoff {M : Type*} [PseudoMetricSpace M] (x₀ : M) (R : ℝ) :
    LipschitzWith 1 (fun x : M ↦ max 0 (min 1 (R + 1 - dist x x₀))) := by
  have h1 : LipschitzWith 1 (fun x : M ↦ R + 1 - dist x x₀) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, show (R + 1 - dist x x₀) - (R + 1 - dist y x₀) = dist y x₀ - dist x x₀ by
      ring, abs_sub_comm]
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.dist_left x₀).dist_le_mul x y
  exact (h1.const_min 1).const_max 0

/-- Every discrete test vector `f : DiscTestSpace n` is the restriction along `latticeCoord n`
of a compactly supported globally Lipschitz function in `contTestSubmodule 1`. -/
theorem exists_contTestSubmodule_restrict_eq (n : ℕ) (f : DiscTestSpace n) :
    ∃ φ ∈ contTestSubmodule 1, (fun k ↦ φ (fun _ ↦ latticeCoord n k)) = f := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, (contTestSubmodule 1).zero_mem, ?_⟩
    ext k
    exfalso
    have h1 := k.lower_le
    have h2 := k.lt_upper
    omega
  · let pt : FiniteLattice n → (Fin 1 → ℝ) := fun k _ ↦ latticeCoord n k
    let g₀ : (Fin 1 → ℝ) → ℂ := fun x ↦ ∑ k : FiniteLattice n, if pt k = x then f k else 0
    have hg₀_pt : ∀ k : FiniteLattice n, g₀ (pt k) = f k := fun k ↦ by
      dsimp [g₀]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        have hne : pt k' ≠ pt k := fun h ↦ hk' (latticeCoord_injective hn (congrFun h 0))
        simp [hne]
      · simp
    let M : ℝ := ∑ k : FiniteLattice n, ‖f k‖
    have hg₀_bd : ∀ k : FiniteLattice n, ‖f k‖ ≤ M := fun k ↦
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ k)
    let K₀ : ℝ≥0 := Real.toNNReal (2 * M / latticeStep n)
    have hK₀_ge : 2 * M / latticeStep n ≤ K₀ := Real.le_coe_toNNReal _
    have hstep_pos : 0 < latticeStep n := latticeStep_pos hn
    have hlip_pt : ∀ c : ℂ → ℝ, LipschitzWith 1 c →
        LipschitzOnWith K₀ (fun x ↦ c (g₀ x)) (Set.range pt) := by
      intro c hc
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
      by_cases hk : k₁ = k₂
      · subst hk; simp
      have hdist_ge : latticeStep n ≤ dist (pt k₁) (pt k₂) := by
        have h1 : latticeStep n ≤ dist (latticeCoord n k₁) (latticeCoord n k₂) :=
          latticeCoord_dist_ge hk
        exact h1.trans (dist_le_pi_dist (pt k₁) (pt k₂) 0)
      calc
        dist (c (g₀ (pt k₁))) (c (g₀ (pt k₂))) ≤ 1 * dist (g₀ (pt k₁)) (g₀ (pt k₂)) :=
          hc.dist_le_mul _ _
        _ = ‖f k₁ - f k₂‖ := by rw [one_mul, hg₀_pt, hg₀_pt, Complex.dist_eq]
        _ ≤ ‖f k₁‖ + ‖f k₂‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hg₀_bd k₁) (hg₀_bd k₂)
        _ = (2 * M / latticeStep n) * latticeStep n := by field_simp [hstep_pos.ne']; ring
        _ ≤ K₀ * dist (pt k₁) (pt k₂) :=
          mul_le_mul hK₀_ge hdist_ge hstep_pos.le (NNReal.coe_nonneg K₀)
    have hre_lip : LipschitzWith 1 (fun z : ℂ ↦ z.re) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_re_le_norm (a - b)
    have him_lip : LipschitzWith 1 (fun z : ℂ ↦ z.im) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_im_le_norm (a - b)
    obtain ⟨uRe, huRe_lip, huRe_eq⟩ := (hlip_pt _ hre_lip).extend_real
    obtain ⟨uIm, huIm_lip, huIm_eq⟩ := (hlip_pt _ him_lip).extend_real
    let u : (Fin 1 → ℝ) → ℂ := fun x ↦ (uRe x : ℂ) + I * (uIm x : ℂ)
    have hu_pt : ∀ k : FiniteLattice n, u (pt k) = f k := fun k ↦ by
      apply Complex.ext
      · simp [u, ← huRe_eq ⟨k, rfl⟩, hg₀_pt]
      · simp [u, ← huIm_eq ⟨k, rfl⟩, hg₀_pt]
    have hu_lip : LipschitzWith (K₀ + K₀) u := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Complex.dist_eq]
      calc
        ‖u x - u y‖ = ‖((uRe x - uRe y : ℝ) : ℂ) + I * ((uIm x - uIm y : ℝ) : ℂ)‖ := by
          congr 1; simp [u]; ring
        _ ≤ ‖((uRe x - uRe y : ℝ) : ℂ)‖ + ‖I‖ * ‖((uIm x - uIm y : ℝ) : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        _ ≤ K₀ * dist x y + 1 * (K₀ * dist x y) := by
          gcongr
          · rw [Complex.norm_real, Real.norm_eq_abs]
            simpa [Real.dist_eq] using huRe_lip.dist_le_mul x y
          · simp
          · rw [Complex.norm_real, Real.norm_eq_abs]
            simpa [Real.dist_eq] using huIm_lip.dist_le_mul x y
        _ = ((K₀ + K₀ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    let R : ℝ := latticeStep n * n + 1
    let χ : (Fin 1 → ℝ) → ℝ := fun x ↦ max 0 (min 1 (R + 1 - dist x 0))
    have hpt_mem : ∀ k : FiniteLattice n, pt k ∈ closedBall (0 : Fin 1 → ℝ) R := fun k ↦ by
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Fin.fin_one_eq_zero i]
      have hk_abs : |k.val| < n := by
        have h1 := k.lower_le
        have h2 := k.lt_upper
        rw [abs_lt]
        constructor <;> omega
      have hk_real : |(k.val : ℝ)| ≤ n := by exact_mod_cast hk_abs.le
      change |latticeCoord n k| ≤ R
      rw [latticeCoord_def, abs_mul, abs_of_nonneg hstep_pos.le]
      nlinarith
    let s := closedBall (0 : Fin 1 → ℝ) (R + 1)
    have hs_compact : IsCompact s := isCompact_closedBall 0 (R + 1)
    obtain ⟨L, hL⟩ := hs_compact.bddAbove_image hu_lip.continuous.norm.continuousOn
    let L₀ : ℝ≥0 := Real.toNNReal L
    have hbd : ∀ x ∈ s, ‖u x‖ ≤ (L₀ : ℝ) := fun x hx ↦
      (mem_upperBounds.1 hL _ (Set.mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal L)
    let φ : (Fin 1 → ℝ) → ℂ := fun x ↦ (χ x : ℂ) * u x
    have hφ_lip : LipschitzWith ((K₀ + K₀) + 1 * L₀) φ := by
      refine lipschitzWith_mul_cutoff hu_lip.lipschitzOnWith (lipschitzWith_cutoff 0 R)
        (fun _ ↦ le_max_left _ _) (fun _ ↦ max_le zero_le_one (min_le_left _ _))
        (fun x hx ↦ ?_) hbd
      rw [mem_closedBall, not_le] at hx
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.intro hs_compact fun x hx ↦ ?_
      rw [mem_closedBall, not_le] at hx
      have hχ0 : χ x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [φ, hχ0]
    refine ⟨φ, ⟨hφ_supp, _, hφ_lip⟩, ?_⟩
    ext k
    have hdist_le : dist (pt k) 0 ≤ R := mem_closedBall.1 (hpt_mem k)
    have hχ1 : χ (pt k) = 1 := by
      change max 0 (min 1 (R + 1 - dist (pt k) 0)) = 1
      rw [min_eq_left (by linarith : 1 ≤ R + 1 - dist (pt k) 0)]
      norm_num
    change (χ (pt k) : ℂ) * u (pt k) = f k
    rw [hχ1, Complex.ofReal_one, one_mul, hu_pt k]

/-! ### 3. Proposition 1 and Manifold Extension -/

/-- Canonical embedding of compactly supported globally Lipschitz functions on a Borel metric space
into `Lp ℂ 2 μ`. -/
noncomputable def compactLipschitzToLp (M : Type*) [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    compactLipschitzSubmodule M →ₗ[ℂ] Lp ℂ 2 μ where
  toFun φ := (φ.2.2.choose_spec.continuous.memLp_of_hasCompactSupport φ.2.1).toLp φ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Submodule of `Lp ℂ 2 μ` spanned by compactly supported globally Lipschitz functions. -/
noncomputable def compactLipschitzLpSubmodule (M : Type*) [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    Submodule ℂ (Lp ℂ 2 μ) :=
  LinearMap.range (compactLipschitzToLp M μ)

/-- On any locally compact Borel metric space `M` equipped with a regular locally finite measure
`μ` (covering both closed and open definable submanifolds of `ℝ^m`), compactly supported globally
Lipschitz functions are dense in `Lp ℂ 2 μ`. -/
theorem compactLipschitzLpSubmodule_topologicalClosure (M : Type*) [MetricSpace M]
    [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.Regular] :
    (compactLipschitzLpSubmodule M μ).topologicalClosure = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro F
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  have hδ_ne : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨g, hg_supp, hg_err, hg_cont, hg_mem⟩ :=
    (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top hδ_ne
  have hdist_Fg : dist F (hg_mem.toLp g) ≤ ε / 3 := by
    rw [Lp.dist_def, ← ENNReal.toReal_ofReal hδ.le]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    refine (eLpNorm_congr_ae ?_).le.trans hg_err
    filter_upwards [hg_mem.coeFn_toLp] with x hxg
    simp [hxg]
  rcases (tsupport g).eq_empty_or_nonempty with hC_empty | hC_ne
  · refine ⟨0, (compactLipschitzLpSubmodule M μ).zero_mem, ?_⟩
    have hg0 : g = 0 := funext fun x ↦ by
      by_contra hne
      have hx : x ∈ tsupport g := subset_tsupport g (Function.mem_support.2 hne)
      rw [hC_empty] at hx
      exact hx
    have hto0 : hg_mem.toLp g = 0 := Lp.ext (by
      filter_upwards [hg_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with x hx hz
      rw [hx, hz, hg0])
    simpa [hto0] using hdist_Fg.trans_lt (by linarith)
  obtain ⟨δc, hδc_pos, hK_compact⟩ := IsCompact.exists_isCompact_cthickening hg_supp
  let K_set : Set M := cthickening δc (tsupport g)
  have : CompactSpace K_set := isCompact_iff_compactSpace.1 hK_compact
  let A : StarSubalgebra ℂ C(K_set, ℂ) :=
    { carrier := { f | ∃ C : ℝ≥0, LipschitzWith C f }
      one_mem' := ⟨0, LipschitzWith.const _⟩
      mul_mem' := by
        rintro f₁ f₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
        refine ⟨‖f₁‖₊ * C₂ + C₁ * ‖f₂‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
        calc
          dist (f₁ x * f₂ x) (f₁ y * f₂ y) =
              ‖f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y‖ := by
            rw [Complex.dist_eq]; congr 1; ring
          _ ≤ ‖f₁ x‖ * ‖f₂ x - f₂ y‖ + ‖f₁ x - f₁ y‖ * ‖f₂ y‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ ‖f₁‖ * (C₂ * dist x y) + (C₁ * dist x y) * ‖f₂‖ := by
            gcongr
            · exact ContinuousMap.norm_coe_le_norm f₁ x
            · simpa [Complex.dist_eq] using hC₂.dist_le_mul x y
            · simpa [Complex.dist_eq] using hC₁.dist_le_mul x y
            · exact ContinuousMap.norm_coe_le_norm f₂ y
          _ = ((‖f₁‖₊ * C₂ + C₁ * ‖f₂‖₊ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
      zero_mem' := ⟨0, LipschitzWith.const _⟩
      add_mem' := by
        rintro f₁ f₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
        exact ⟨C₁ + C₂, hC₁.add hC₂⟩
      algebraMap_mem' := fun c ↦ ⟨0, LipschitzWith.const _⟩
      star_mem' := by
        rintro f ⟨C, hC⟩
        refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
        simpa [Complex.dist_eq, ← map_sub, Complex.norm_conj] using hC.dist_le_mul x y }
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    let sep : C(K_set, ℂ) := ⟨fun z ↦ (dist (z : M) (y : M) : ℂ), by fun_prop⟩
    refine ⟨sep, ⟨sep, ⟨1, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩, rfl⟩, ?_⟩
    · dsimp [sep]
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact dist_dist_dist_le_left (a : M) (b : M) (y : M)
    · intro heq
      have hd : dist (x : M) (y : M) = 0 := by
        simpa [sep] using congrArg Complex.re heq
      exact hxy (Subtype.ext (eq_of_dist_eq_zero hd))
  have hA_dense :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  let g_res : C(K_set, ℂ) := ⟨fun x ↦ g x, hg_cont.comp continuous_subtype_val⟩
  have hg_clos : g_res ∈ A.topologicalClosure := hA_dense ▸ trivial
  have hμK_ne_top : μ K_set ≠ ⊤ := hK_compact.measure_lt_top.ne
  let δ' : ℝ := (ε / 3) / ((μ K_set).toReal ^ (1 / 2 : ℝ) + 1)
  have hδ' : 0 < δ' := by positivity
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe,
    Metric.mem_closure_iff] at hg_clos
  obtain ⟨h, hhA, hh_dist⟩ := hg_clos δ' hδ'
  rcases hhA with ⟨C_h, hC_h⟩
  let h₀ : M → ℂ := fun x ↦ if hx : x ∈ K_set then h ⟨x, hx⟩ else 0
  have hh₀_lip : LipschitzOnWith C_h h₀ K_set := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [h₀, dite_eq_left hx, dite_eq_left hy]
    exact hC_h.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hh₀_bd : ∀ x ∈ K_set, ‖h₀ x‖ ≤ (‖h‖₊ : ℝ) := fun x hx ↦ by
    simpa [h₀, hx] using ContinuousMap.norm_coe_le_norm h ⟨x, hx⟩
  let χ : M → ℝ := fun x ↦ max 0 (min 1 (1 - infDist x (tsupport g) / δc))
  have hχ_lip : LipschitzWith (Real.toNNReal δc⁻¹) χ := by
    have h1 : LipschitzWith (Real.toNNReal δc⁻¹) (fun x : M ↦ 1 - infDist x (tsupport g) / δc) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, show (1 - infDist x (tsupport g) / δc) -
        (1 - infDist y (tsupport g) / δc) =
        (infDist y (tsupport g) - infDist x (tsupport g)) / δc by ring,
        abs_div, abs_of_pos hδc_pos, abs_sub_comm, div_eq_inv_mul]
      have hinf : |infDist x (tsupport g) - infDist y (tsupport g)| ≤ dist x y := by
        simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
          (lipschitz_infDist_pt (tsupport g)).dist_le_mul x y
      exact (mul_le_mul_of_nonneg_left hinf (inv_nonneg.2 hδc_pos.le)).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
    exact (h1.const_min 1).const_max 0
  have hχ_not_mem : ∀ x ∉ K_set, χ x = 0 := fun x hx ↦ by
    have hlt : δc < infDist x (tsupport g) := by
      simpa [K_set, TauCeti.mem_cthickening_iff_infDist_le hC_ne hδc_pos.le] using hx
    have hneg : 1 - infDist x (tsupport g) / δc < 0 := sub_neg.2 ((one_lt_div hδc_pos).2 hlt)
    exact max_eq_left ((min_le_right _ _).trans hneg.le)
  let φ : M → ℂ := fun x ↦ (χ x : ℂ) * h₀ x
  have hφ_lip : LipschitzWith (C_h + Real.toNNReal δc⁻¹ * ‖h‖₊) φ :=
    lipschitzWith_mul_cutoff hh₀_lip hχ_lip (fun _ ↦ le_max_left _ _)
      (fun _ ↦ max_le zero_le_one (min_le_left _ _)) hχ_not_mem hh₀_bd
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.intro hK_compact fun x hx ↦ ?_
    simp [φ, hχ_not_mem x hx]
  let φ_sub : compactLipschitzSubmodule M := ⟨φ, hφ_supp, _, hφ_lip⟩
  let φ_Lp : Lp ℂ 2 μ := compactLipschitzToLp M μ φ_sub
  have h_ptwise : ∀ x, ‖φ x - g x‖ ≤ K_set.indicator (fun _ ↦ δ') x := by
    intro x
    by_cases hxK : x ∈ K_set
    · rw [indicator_of_mem hxK]
      have hhx : ‖h ⟨x, hxK⟩ - g x‖ < δ' := by
        have h1 : ‖h ⟨x, hxK⟩ - g x‖ ≤ ‖h - g_res‖ :=
          ContinuousMap.norm_coe_le_norm (h - g_res) ⟨x, hxK⟩
        have h2 : ‖h - g_res‖ < δ' := by
          simpa [dist_eq_norm, norm_sub_rev] using hh_dist
        exact h1.trans_lt h2
      by_cases hxR : x ∈ tsupport g
      · have hχ1 : χ x = 1 := by
          simp [χ, infDist_zero_of_mem hxR]
        simpa [φ, h₀, hxK, hχ1] using hhx.le
      · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxR
        have hχ0 : 0 ≤ χ x := le_max_left _ _
        have hχ1 : χ x ≤ 1 := max_le zero_le_one (min_le_left _ _)
        calc
          ‖φ x - g x‖ = χ x * ‖h ⟨x, hxK⟩‖ := by
            simp [φ, h₀, hxK, hg0, Complex.norm_real, Real.norm_of_nonneg hχ0]
          _ ≤ 1 * ‖h ⟨x, hxK⟩ - g x‖ := by
            gcongr; simp [hg0]
          _ ≤ δ' := by simpa using hhx.le
    · rw [indicator_of_notMem hxK]
      have hxR : x ∉ tsupport g := fun hxR ↦ hxK
        ((TauCeti.mem_cthickening_iff_infDist_le hC_ne hδc_pos.le).2
          (by rw [infDist_zero_of_mem hxR]; exact hδc_pos.le))
      have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxR
      simp [φ, hχ_not_mem x hxK, hg0]
  have hφ_mem : MemLp φ 2 μ := φ_sub.2.2.choose_spec.continuous.memLp_of_hasCompactSupport φ_sub.2.1
  have heLp_diff : eLpNorm (φ - g) 2 μ ≤ ENNReal.ofReal (ε / 3) := by
    have hmono : eLpNorm (φ - g) 2 μ ≤ eLpNorm (K_set.indicator (fun _ ↦ δ')) 2 μ := by
      refine eLpNorm_mono_ae ((hφ_mem.sub hg_mem).aestronglyMeasurable) (ae_of_all μ fun x ↦ ?_)
      change ‖φ x - g x‖ ≤ ‖K_set.indicator (fun _ ↦ δ') x‖
      exact (h_ptwise x).trans (Real.norm_of_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ hδ'.le) x)).symm.le
    refine hmono.trans ?_
    have hind_le : eLpNorm (K_set.indicator (fun _ ↦ δ')) 2 μ ≤
        ‖δ'‖ₑ * μ K_set ^ (1 / (2 : ℝ)) := by
      simpa using eLpNorm_indicator_const_le δ' (s := K_set) 2
        hK_compact.measurableSet.nullMeasurableSet
    refine hind_le.trans ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hδ'.le, ← ENNReal.ofReal_toReal hμK_ne_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul hδ'.le, ENNReal.ofReal_le_ofReal_iff hδ.le]
    dsimp [δ']
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hnonneg : 0 ≤ (μ K_set).toReal ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  have hdist_φg : dist φ_Lp (hg_mem.toLp g) ≤ ε / 3 := by
    rw [Lp.dist_def, ← ENNReal.toReal_ofReal hδ.le]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    refine (eLpNorm_congr_ae ?_).le.trans heLp_diff
    filter_upwards [hφ_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x hxφ hxg
    change φ_Lp x - (hg_mem.toLp g : M → ℂ) x = φ x - g x
    change (hφ_mem.toLp φ : M → ℂ) x = φ x at hxφ
    have hφ_eq : φ_Lp = hφ_mem.toLp φ := rfl
    rw [hφ_eq, hxφ, hxg]
  refine ⟨φ_Lp, ⟨φ_sub, rfl⟩, ?_⟩
  calc
    dist F φ_Lp ≤ dist F (hg_mem.toLp g) + dist (hg_mem.toLp g) φ_Lp := dist_triangle _ _ _
    _ = dist F (hg_mem.toLp g) + dist φ_Lp (hg_mem.toLp g) := by rw [dist_comm φ_Lp]
    _ ≤ ε / 3 + ε / 3 := add_le_add hdist_Fg hdist_φg
    _ < ε := by linarith

/-- Quantifier `E^M` integrating out the head variable on a metric measure space `(M, μ)`. -/
noncomputable def manifoldQuantifier (r : ℕ) {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (ψ : (Fin (r + 1) → M) → ℂ) (y : Fin r → M) : ℂ :=
  ∫ x : M, ψ (Fin.cons x y) ∂μ

@[simp] theorem manifoldQuantifier_apply (r : ℕ) {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (ψ : (Fin (r + 1) → M) → ℂ) (y : Fin r → M) :
    manifoldQuantifier r μ ψ y = ∫ x : M, ψ (Fin.cons x y) ∂μ := rfl

private lemma compactLipschitz_cons_integrable (r : ℕ) {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {ψ : (Fin (r + 1) → M) → ℂ} (hψ : ψ ∈ compactLipschitzSubmodule (Fin (r + 1) → M))
    (y : Fin r → M) : Integrable (fun x : M ↦ ψ (Fin.cons x y)) μ := by
  rcases hψ with ⟨hsupp, _, hK⟩
  have hC₀ : IsCompact ((fun w : Fin (r + 1) → M ↦ w 0) '' tsupport ψ) :=
    hsupp.isCompact.image (continuous_apply 0)
  have hlip : Continuous (fun x : M ↦ ψ (Fin.cons x y)) :=
    hK.continuous.comp (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
  refine hlip.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hC₀ fun x hx ↦ ?_)
  by_contra hne
  exact hx ⟨Fin.cons x y, subset_tsupport ψ (Function.mem_support.2 hne), rfl⟩

/-- The manifold quantifier `E^M` preserves compactly supported globally Lipschitz test functions
on any metric space `M` with locally finite Borel measure `μ`. -/
theorem manifoldQuantifier_mem_compactLipschitzSubmodule (r : ℕ) {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {ψ : (Fin (r + 1) → M) → ℂ} (hψ : ψ ∈ compactLipschitzSubmodule (Fin (r + 1) → M)) :
    manifoldQuantifier r μ ψ ∈ compactLipschitzSubmodule (Fin r → M) := by
  rcases hψ with ⟨hsupp, K, hK⟩
  let C₀ : Set M := (fun w : Fin (r + 1) → M ↦ w 0) '' tsupport ψ
  let C_tail : Set (Fin r → M) := Fin.tail '' tsupport ψ
  have hC₀ : IsCompact C₀ := hsupp.isCompact.image (continuous_apply 0)
  have hC_tail : IsCompact C_tail :=
    hsupp.isCompact.image (continuous_pi fun i ↦ continuous_apply i.succ)
  have hcs : HasCompactSupport (manifoldQuantifier r μ ψ) :=
    HasCompactSupport.intro hC_tail fun y hy ↦ by
      have hy0 : ∀ x : M, ψ (Fin.cons x y) = 0 := fun x ↦ by
        by_contra hne
        exact hy ⟨Fin.cons x y, subset_tsupport ψ (Function.mem_support.2 hne), by
          ext i; simp⟩
      simp [manifoldQuantifier_apply, hy0]
  have hz₀ : ∀ x ∉ C₀, ∀ y : Fin r → M, ψ (Fin.cons x y) = 0 := fun x hx y ↦ by
    by_contra hne
    exact hx ⟨Fin.cons x y, subset_tsupport ψ (Function.mem_support.2 hne), rfl⟩
  refine ⟨hcs, Real.toNNReal (μ.real C₀) * K, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have heq : ∀ y, manifoldQuantifier r μ ψ y = ∫ x in C₀, ψ (Fin.cons x y) ∂μ := fun y ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hz₀ x hx y).symm
  have hi₁ := (compactLipschitz_cons_integrable r μ ⟨hsupp, K, hK⟩ y₁).integrableOn (s := C₀)
  have hi₂ := (compactLipschitz_cons_integrable r μ ⟨hsupp, K, hK⟩ y₂).integrableOn (s := C₀)
  rw [heq y₁, heq y₂, Complex.dist_eq, ← integral_sub hi₁ hi₂]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi₁.sub hi₂).norm
    (integrableOn_const (C := (K : ℝ) * dist y₁ y₂) hC₀.measure_lt_top.ne)
    fun x ↦ ?_).trans ?_)
  · have hd := hK.dist_le_mul (Fin.cons x y₁ : Fin (r + 1) → M) (Fin.cons x y₂ : Fin (r + 1) → M)
    have hcons : dist (Fin.cons x y₁ : Fin (r + 1) → M) (Fin.cons x y₂ : Fin (r + 1) → M) ≤
        dist y₁ y₂ := (dist_pi_le_iff dist_nonneg).2 fun i ↦
      Fin.cases (by simp) (fun j ↦ by simpa using dist_le_pi_dist y₁ y₂ j) i
    exact (Complex.dist_eq _ _ ▸ hd).trans (mul_le_mul_of_nonneg_left hcons K.coe_nonneg)
  · rw [setIntegral_const, smul_eq_mul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (mul_nonneg K.coe_nonneg dist_nonneg)

/-- Linear manifold quantifier `E^M : compactLipschitzSubmodule (Fin (r + 1) → M) →ₗ[ℂ]
compactLipschitzSubmodule (Fin r → M)`. -/
noncomputable def manifoldQuantifierLM (r : ℕ) {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    compactLipschitzSubmodule (Fin (r + 1) → M) →ₗ[ℂ] compactLipschitzSubmodule (Fin r → M) where
  toFun ψ := ⟨manifoldQuantifier r μ ψ.1, manifoldQuantifier_mem_compactLipschitzSubmodule r μ ψ.2⟩
  map_add' φ ψ := by
    ext y
    exact integral_add (compactLipschitz_cons_integrable r μ φ.2 y)
      (compactLipschitz_cons_integrable r μ ψ.2 y)
  map_smul' c ψ := by
    ext y
    simpa [manifoldQuantifier_apply] using integral_const_mul c (fun x ↦ ψ.1 (Fin.cons x y))

@[simp] theorem manifoldQuantifierLM_coe_apply (r : ℕ) {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (ψ : compactLipschitzSubmodule (Fin (r + 1) → M)) (y : Fin r → M) :
    (manifoldQuantifierLM r μ ψ : (Fin r → M) → ℂ) y = manifoldQuantifier r μ ψ.1 y := rfl

/-- Canonical Gelfand triple antilinear embedding of `Lp ℂ 2 μ` into the algebraic dual
`Module.Dual ℂ (compactLipschitzSubmodule M)` on any Borel metric space `M`. -/
noncomputable def lpToCompactLipschitzDual (M : Type*) [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    Lp ℂ 2 μ →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (compactLipschitzSubmodule M) where
  toFun F := (innerSL ℂ F).toLinearMap.comp (compactLipschitzToLp M μ)
  map_add' F G := by ext φ; exact inner_add_left F G _
  map_smul' c F := by ext φ; exact inner_smul_left F _ c

@[simp] theorem lpToCompactLipschitzDual_apply (M : Type*) [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (F : Lp ℂ 2 μ)
    (φ : compactLipschitzSubmodule M) :
    lpToCompactLipschitzDual M μ F φ = inner ℂ F (compactLipschitzToLp M μ φ) := rfl

/-- On any locally compact Borel metric space `M` with regular measure `μ`, the Gelfand triple
embedding `lpToCompactLipschitzDual M μ` is injective. -/
theorem injective_lpToCompactLipschitzDual (M : Type*) [MetricSpace M] [LocallyCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.Regular] :
    Function.Injective (lpToCompactLipschitzDual M μ) := by
  intro F G hFG
  let D : Lp ℂ 2 μ := F - G
  have hsub : (compactLipschitzLpSubmodule M μ : Set (Lp ℂ 2 μ)) ⊆ { y | inner ℂ D y = 0 } := by
    rintro _ ⟨φ, rfl⟩
    have hφ := LinearMap.congr_fun (congrArg (fun u ↦ u) hFG) φ
    simp only [lpToCompactLipschitzDual_apply] at hφ
    change inner ℂ (F - G) (compactLipschitzToLp M μ φ) = 0
    rw [inner_sub_left, sub_eq_zero]
    exact hφ
  have hclosed : IsClosed { y : Lp ℂ 2 μ | inner ℂ D y = 0 } :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hdense : closure (compactLipschitzLpSubmodule M μ : Set (Lp ℂ 2 μ)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, compactLipschitzLpSubmodule_topologicalClosure M μ,
      Submodule.top_coe]
  have hD0 : inner ℂ D D = 0 := by
    have hmem : D ∈ closure (compactLipschitzLpSubmodule M μ : Set _) := by rw [hdense]; trivial
    exact closure_minimal hsub hclosed hmem
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hD0)

lemma compactLipschitzLpSubmodule_finPi_eq (r : ℕ) :
    compactLipschitzLpSubmodule (Fin r → ℝ) (volume : Measure (Fin r → ℝ)) =
      contTestLpSubmodule r := by
  ext x
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨⟨φ.1, φ.2⟩, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨⟨φ.1, φ.2⟩, rfl⟩

/-- Compactly supported globally Lipschitz test functions are dense in `Lp ℂ 2 volume` on
`Fin r → ℝ`. -/
theorem dense_contTestLpSubmodule (r : ℕ) :
    (contTestLpSubmodule r).topologicalClosure = ⊤ := by
  rw [← compactLipschitzLpSubmodule_finPi_eq]
  exact compactLipschitzLpSubmodule_topologicalClosure (Fin r → ℝ) volume

/-- The box-Lipschitz test-function space `testLpSubmodule r` (`Φ_r(∞)`) is dense in
`Lp ℂ 2 volume`. -/
theorem dense_testLpSubmodule (r : ℕ) :
    (testLpSubmodule r).topologicalClosure = ⊤ :=
  eq_top_iff.2 ((dense_contTestLpSubmodule r).symm.le.trans
    (Submodule.topologicalClosure_mono (contTestLpSubmodule_le_testLpSubmodule r)))

/-- Canonical Gelfand triple antilinear embedding of `Lp ℂ 2 volume` into the algebraic dual
`Module.Dual ℂ (contTestSubmodule r)` mapping `F` to `φ ↦ inner ℂ F (contTestToLp r φ)`. -/
noncomputable def lpToContTestDual (r : ℕ) :
    Lp ℂ 2 (volume : Measure (Fin r → ℝ)) →ₛₗ[starRingEnd ℂ]
      Module.Dual ℂ (contTestSubmodule r) where
  toFun F := (innerSL ℂ F).toLinearMap.comp
    ((testToLp r).comp (Submodule.inclusion (contTestSubmodule_le_testSubmodule r)))
  map_add' F G := by ext φ; exact inner_add_left F G _
  map_smul' c F := by ext φ; exact inner_smul_left F _ c

@[simp]
lemma lpToContTestDual_apply (r : ℕ) (F : Lp ℂ 2 (volume : Measure (Fin r → ℝ)))
    (φ : contTestSubmodule r) :
    lpToContTestDual r F φ =
      inner ℂ F (testToLp r ⟨φ.1, contTestSubmodule_le_testSubmodule r φ.2⟩) :=
  rfl

/-- The Gelfand triple dual embedding `lpToContTestDual r` is injective on `Lp ℂ 2 volume`. -/
theorem injective_lpToContTestDual (r : ℕ) :
    Function.Injective (lpToContTestDual r) := by
  intro F G hFG
  let D : Lp ℂ 2 (volume : Measure (Fin r → ℝ)) := F - G
  have hsub : (contTestLpSubmodule r : Set (Lp ℂ 2 (volume : Measure (Fin r → ℝ)))) ⊆
      { y | inner ℂ D y = 0 } := by
    rintro _ ⟨φ, rfl⟩
    have hφ := LinearMap.congr_fun (congrArg (fun u ↦ u) hFG) φ
    simp only [lpToContTestDual_apply] at hφ
    change inner ℂ (F - G) (testToLp r ⟨φ.1, contTestSubmodule_le_testSubmodule r φ.2⟩) = 0
    rw [inner_sub_left, sub_eq_zero]
    exact hφ
  have hclosed : IsClosed { y : Lp ℂ 2 (volume : Measure (Fin r → ℝ)) | inner ℂ D y = 0 } :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hdense : closure (contTestLpSubmodule r : Set (Lp ℂ 2 (volume : Measure (Fin r → ℝ)))) =
      Set.univ := by
    rw [← Submodule.topologicalClosure_coe, dense_contTestLpSubmodule r, Submodule.top_coe]
  have hD0 : inner ℂ D D = 0 := by
    have hmem : D ∈ closure (contTestLpSubmodule r : Set _) := by rw [hdense]; trivial
    exact closure_minimal hsub hclosed hmem
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hD0)

private lemma surjective_fromCompletion_of_denseRange {E F : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {f : E →ₗᵢ[ℂ] F} (hf : DenseRange f) :
    Function.Surjective f.fromCompletion := by
  have h_sub : Set.range f ⊆ Set.range f.fromCompletion := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, f.fromCompletion_apply_coe x⟩
  rw [← Set.range_eq_univ, ← f.fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq,
    (hf.mono h_sub).closure_eq]

private lemma denseRange_testLpSubmodule (r : ℕ) :
    DenseRange (testLpSubmodule r).subtypeₗᵢ := by
  rw [DenseRange, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Subtype.range_coe_subtype]
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 (dense_testLpSubmodule r)

/-- Any complete inner product space `H` receiving a dense-range linear isometry
`j : testLpSubmodule r →ₗᵢ[ℂ] H` is unitarily equivalent to `Lp ℂ 2 volume` via an isomorphism
extending `j`. -/
noncomputable def riggedCompletionEquiv {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : testLpSubmodule r →ₗᵢ[ℂ] H) (hj : DenseRange j) :
    H ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin r → ℝ)) :=
  let inc := (testLpSubmodule r).subtypeₗᵢ
  have hinc_dense : DenseRange inc := by
    rw [DenseRange, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Subtype.range_coe_subtype]
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 (dense_testLpSubmodule r)
  have hinc_surj : Function.Surjective inc.fromCompletion := by
    have h_sub : Set.range inc ⊆ Set.range inc.fromCompletion := by
      rintro _ ⟨x, rfl⟩
      exact ⟨x, inc.fromCompletion_apply_coe x⟩
    rw [← Set.range_eq_univ,
      ← inc.fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq,
      (hinc_dense.mono h_sub).closure_eq]
  have hj_surj : Function.Surjective j.fromCompletion := by
    have h_sub : Set.range j ⊆ Set.range j.fromCompletion := by
      rintro _ ⟨x, rfl⟩
      exact ⟨x, j.fromCompletion_apply_coe x⟩
    rw [← Set.range_eq_univ,
      ← j.fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq,
      (hj.mono h_sub).closure_eq]
  let e₁ : UniformSpace.Completion (testLpSubmodule r) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (Fin r → ℝ)) :=
    LinearIsometryEquiv.ofSurjective inc.fromCompletion hinc_surj
  let e₂ : UniformSpace.Completion (testLpSubmodule r) ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofSurjective j.fromCompletion hj_surj
  e₂.symm.trans e₁

/-- `riggedCompletionEquiv` restricts on the dense image `j x` to the canonical inclusion into
`Lp ℂ 2 volume`. -/
lemma riggedCompletionEquiv_apply {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : testLpSubmodule r →ₗᵢ[ℂ] H) (hj : DenseRange j) (x : testLpSubmodule r) :
    riggedCompletionEquiv j hj (j x) = (x : Lp ℂ 2 (volume : Measure (Fin r → ℝ))) := by
  dsimp [riggedCompletionEquiv]
  set e₂ := LinearIsometryEquiv.ofSurjective j.fromCompletion
    (surjective_fromCompletion_of_denseRange hj)
  have h1 : e₂.symm (j x) = (x : UniformSpace.Completion (testLpSubmodule r)) := by
    apply e₂.injective
    rw [e₂.apply_symm_apply]
    exact (j.fromCompletion_apply_coe x).symm
  rw [h1]
  exact (testLpSubmodule r).subtypeₗᵢ.fromCompletion_apply_coe x

/-- Uniqueness of the unitary completion equivalence extending `j : testLpSubmodule r →ₗᵢ[ℂ] H`. -/
lemma riggedCompletionEquiv_unique {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : testLpSubmodule r →ₗᵢ[ℂ] H) (hj : DenseRange j)
    (e : H ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin r → ℝ)))
    (he : ∀ x : testLpSubmodule r, e (j x) = (x : Lp ℂ 2 (volume : Measure (Fin r → ℝ)))) :
    e = riggedCompletionEquiv j hj := by
  apply LinearIsometryEquiv.ext
  intro y
  exact DenseRange.induction_on hj y
    (isClosed_eq e.continuous (riggedCompletionEquiv j hj).continuous)
    fun x ↦ (he x).trans (riggedCompletionEquiv_apply j hj x).symm

/-- Unitary equivalence `DiscTestSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)` for `0 < n`. -/
noncomputable def discTestSpaceEquivEuclidean {n : ℕ} (hn : 0 < n) :
    DiscTestSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun f := WithLp.toLp 2 fun i ↦
    ((Real.sqrt (latticeStep n) : ℂ)) * f ((finiteLatticeEquivFin n).symm i)
  invFun v := ⟨fun k ↦
    ((Real.sqrt (latticeStep n) : ℂ))⁻¹ * v (finiteLatticeEquivFin n k)⟩
  left_inv f := by
    have hsqrt : (Real.sqrt (latticeStep n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (latticeStep_pos hn)).ne'
    ext k
    simp [hsqrt]
  right_inv v := by
    have hsqrt : (Real.sqrt (latticeStep n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (latticeStep_pos hn)).ne'
    ext i
    simp [hsqrt]
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]
  norm_map' f := by
    have hstep_nonneg : 0 ≤ latticeStep n := latticeStep_nonneg n
    have hnorm_sq : ‖WithLp.toLp 2 (fun i : Fin n ↦
        (Real.sqrt (latticeStep n) : ℂ) * f ((finiteLatticeEquivFin n).symm i))‖ ^ 2 =
        ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hstep_nonneg, ← Finset.mul_sum]
      rw [Fintype.sum_equiv (finiteLatticeEquivFin n).symm _
        (fun k ↦ ‖f k‖ ^ 2) (fun _ ↦ rfl)]
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, discTestSpace_inner_def]
      simp [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hnorm_sq

/-- The complex vector space `DiscTestSpace n` has dimension `n`. -/
lemma finrank_discTestSpace (n : ℕ) : Module.finrank ℂ (DiscTestSpace n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (DiscTestSpace 0) := ⟨fun a b ↦ by
      ext k
      exfalso
      have h1 := k.lower_le
      have h2 := k.lt_upper
      omega⟩
    exact Module.finrank_zero_of_subsingleton
  · rw [(discTestSpaceEquivEuclidean hn).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Canonical extension of a continuous linear operator `T` on `testLpSubmodule r` to
`Lp ℂ 2 volume`. -/
noncomputable def extendTestOp (r : ℕ)
    (T : testLpSubmodule r →L[ℂ] Lp ℂ 2 (volume : Measure (Fin r → ℝ))) :
    Lp ℂ 2 (volume : Measure (Fin r → ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (Fin r → ℝ)) :=
  T.extend (testLpSubmodule r).subtypeL

/-- `extendTestOp r T` agrees with `T` on every element of `testLpSubmodule r`. -/
lemma extendTestOp_apply (r : ℕ)
    (T : testLpSubmodule r →L[ℂ] Lp ℂ 2 (volume : Measure (Fin r → ℝ)))
    (x : testLpSubmodule r) :
    extendTestOp r T (x : Lp ℂ 2 (volume : Measure (Fin r → ℝ))) = T x :=
  ContinuousLinearMap.extend_eq T (denseRange_testLpSubmodule r)
    isUniformEmbedding_subtype_val.isUniformInducing x

/-- If `A : H →L[ℂ] H` intertwines `j : testLpSubmodule r →ₗᵢ[ℂ] H` with `T`, then
`riggedCompletionEquiv j hj` conjugates `A` to `extendTestOp r T`. -/
theorem riggedCompletionEquiv_conj_extendTestOp {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : testLpSubmodule r →ₗᵢ[ℂ] H) (hj : DenseRange j)
    (T : testLpSubmodule r →L[ℂ] Lp ℂ 2 (volume : Measure (Fin r → ℝ)))
    (A : H →L[ℂ] H)
    (hAT : ∀ x : testLpSubmodule r,
      riggedCompletionEquiv j hj (A (j x)) = T x) :
    ∀ y : H, riggedCompletionEquiv j hj (A y) =
      extendTestOp r T (riggedCompletionEquiv j hj y) := by
  intro y
  exact DenseRange.induction_on hj y
    (isClosed_eq ((riggedCompletionEquiv j hj).continuous.comp A.continuous)
      ((extendTestOp r T).continuous.comp (riggedCompletionEquiv j hj).continuous))
    fun x ↦ by
      rw [hAT x, riggedCompletionEquiv_apply j hj x, extendTestOp_apply r T x]

/-! ### 4. Function-Space Regularity Erratum (`\label{defHstr}`, lines 524–541) -/

/-- Discontinuous zero-extended box predicates in `testSubmodule 1` (`Φ₁(∞)`) fail to embed
injectively into `L²(ℝ)`: `1_[0,1] - 1_[0,1/2] - 1_[1/2,1]` lies in `testSubmodule 1` and takes
value `-1 ≠ 0` at `1/2`, yet has image `0` under `testToLp 1`. -/
theorem exists_zero_norm_nonzero_testSubmodule :
    ∃ (φ : (Fin 1 → ℝ) → ℂ) (hφ : φ ∈ testSubmodule 1),
      φ ≠ 0 ∧ testToLp 1 ⟨φ, hφ⟩ = 0 := by
  let a₁ : Fin 1 → ℝ := fun _ ↦ 0
  let b₁ : Fin 1 → ℝ := fun _ ↦ 1
  let b₂ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let f₁ : (Fin 1 → ℝ) → ℂ := (boxSet a₁ b₁).indicator (fun _ ↦ 1)
  let f₂ : (Fin 1 → ℝ) → ℂ := (boxSet a₁ b₂).indicator (fun _ ↦ 1)
  let f₃ : (Fin 1 → ℝ) → ℂ := (boxSet b₂ b₁).indicator (fun _ ↦ 1)
  have hf₁ : f₁ ∈ testSubmodule 1 := Submodule.subset_span
    ⟨a₁, b₁, fun _ ↦ by norm_num [a₁, b₁], fun x hx ↦ Set.indicator_of_notMem hx _,
      0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by simp [f₁, hx, hy]⟩
  have hf₂ : f₂ ∈ testSubmodule 1 := Submodule.subset_span
    ⟨a₁, b₂, fun _ ↦ by norm_num [a₁, b₂], fun x hx ↦ Set.indicator_of_notMem hx _,
      0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by simp [f₂, hx, hy]⟩
  have hf₃ : f₃ ∈ testSubmodule 1 := Submodule.subset_span
    ⟨b₂, b₁, fun _ ↦ by norm_num [b₂, b₁], fun x hx ↦ Set.indicator_of_notMem hx _,
      0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by simp [f₃, hx, hy]⟩
  let φ : (Fin 1 → ℝ) → ℂ := f₁ - f₂ - f₃
  have hφ_mem : φ ∈ testSubmodule 1 :=
    (testSubmodule 1).sub_mem ((testSubmodule 1).sub_mem hf₁ hf₂) hf₃
  have hφ_at_half : φ (fun _ ↦ (1 / 2 : ℝ)) = -1 := by
    have hm₁ : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ boxSet a₁ b₁ := fun _ _ ↦ by
      norm_num [a₁, b₁]
    have hm₂ : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ boxSet a₁ b₂ := fun _ _ ↦ by
      norm_num [a₁, b₂]
    have hm₃ : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ boxSet b₂ b₁ := fun _ _ ↦ by
      norm_num [b₂, b₁]
    simp only [φ, f₁, f₂, f₃, Pi.sub_apply]
    rw [Set.indicator_of_mem hm₁, Set.indicator_of_mem hm₂, Set.indicator_of_mem hm₃]
    norm_num
  have hφ_ne : φ ≠ 0 := fun h ↦ by
    have h0 := congrFun h (fun _ ↦ (1 / 2 : ℝ))
    rw [hφ_at_half, Pi.zero_apply] at h0
    norm_num at h0
  have hae : φ =ᵐ[volume] (0 : (Fin 1 → ℝ) → ℂ) := by
    have hnull : (volume : Measure (Fin 1 → ℝ)) {x : Fin 1 → ℝ | x 0 = (1 / 2 : ℝ)} = 0 := by
      let S : Set (Fin 1 → ℝ) :=
        Set.pi Set.univ fun _ : Fin 1 ↦ ({(1 / 2 : ℝ)} : Set ℝ)
      have hS_eq : {x : Fin 1 → ℝ | x 0 = (1 / 2 : ℝ)} = S := by
        ext x
        simp [S, Fin.forall_fin_one]
      rw [hS_eq, MeasureTheory.volume_pi_pi]
      simp
    refine ae_iff.2 (measure_mono_null (fun x hx ↦ ?_) hnull)
    by_contra hx0
    simp only [Set.mem_ofPred, Pi.zero_apply] at hx hx0
    apply hx
    have h12 : x ∈ boxSet a₁ b₁ ↔ x ∈ boxSet a₁ b₂ ∨ x ∈ boxSet b₂ b₁ := by
      rw [boxSet_def, Set.mem_pi, boxSet_def, Set.mem_pi, boxSet_def, Set.mem_pi]
      simp only [Set.mem_univ, Set.mem_Icc, Fin.forall_fin_one, forall_true_left, a₁, b₁, b₂]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases le_total (x 0) (1 / 2 : ℝ) with h | h
        · exact Or.inl ⟨hlo, h⟩
        · exact Or.inr ⟨h, hhi⟩
      · rintro (⟨hlo, h⟩ | ⟨h, hhi⟩)
        · exact ⟨hlo, by linarith⟩
        · exact ⟨by linarith, hhi⟩
    have hdisj : ¬ (x ∈ boxSet a₁ b₂ ∧ x ∈ boxSet b₂ b₁) := by
      rintro ⟨h1, h2⟩
      have hle : x 0 ≤ 1 / 2 := (h1 0 trivial).2
      have hge : 1 / 2 ≤ x 0 := (h2 0 trivial).1
      exact hx0 (le_antisymm hle hge)
    by_cases hA : x ∈ boxSet a₁ b₂
    · have hB : x ∉ boxSet b₂ b₁ := fun hB ↦ hdisj ⟨hA, hB⟩
      have hU : x ∈ boxSet a₁ b₁ := h12.2 (Or.inl hA)
      simp [φ, f₁, f₂, f₃, Set.indicator_of_mem hU, Set.indicator_of_mem hA,
        Set.indicator_of_notMem hB]
    · by_cases hB : x ∈ boxSet b₂ b₁
      · have hU : x ∈ boxSet a₁ b₁ := h12.2 (Or.inr hB)
        simp [φ, f₁, f₂, f₃, Set.indicator_of_mem hU, Set.indicator_of_notMem hA,
          Set.indicator_of_mem hB]
      · have hU : x ∉ boxSet a₁ b₁ := fun hU ↦ (h12.1 hU).elim hA hB
        simp [φ, f₁, f₂, f₃, Set.indicator_of_notMem hU, Set.indicator_of_notMem hA,
          Set.indicator_of_notMem hB]
  refine ⟨φ, hφ_mem, hφ_ne, ?_⟩
  exact Lp.ext ((testToLp_ae_eq 1 ⟨φ, hφ_mem⟩).trans
    (hae.trans (MemLp.zero (p := 2) (μ := volume)).coeFn_toLp.symm))

end Papers.arxiv_2511_01900
