module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas A. Buchheit, Jonathan K. Busse,
   Torsten Keßler, Filipp N. Rybakov, "Zeta expansion for long-range interactions under
   periodic boundary conditions with applications to micromagnetics", arXiv:2509.26274,
   https://arxiv.org/abs/2509.26274, DOI: https://doi.org/10.1016/j.jcp.2026.114885. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26274.CrandallTheorem
public import Papers.arxiv_2509_26274.CuboidMellinIntegral
public import Papers.arxiv_2509_26274.MomentsAndIntegralRep

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PiBall
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Periodic Zeta Expansion and Complex-Cone Polydisc Counterexample

Formalization under standard Lean axioms of Definition 1.1 (`U`) and the general compact-domain
zeta expansion of Theorem 2.3 (`thm:sem`), together with the formal counterexample for Erratum 1a,
from Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, and Filipp N. Rybakov,
*Zeta expansion for long-range interactions under periodic boundary conditions with applications to
micromagnetics* (`arXiv:2509.26274v3`). Coordinatewise reflection-symmetric and cuboid zeta
expansions, truncation error scaling (Corollary 2.5, `cor:error`), Erratum 2, and the 3D
micromagnetic non-vacuity witness are proved in `Papers.«arxiv-2509.26274».ErrorScaling`.

## Main declarations

- **Definition 1.1 & Eq. 251**: `periodicPotentialSummand`, `periodicPotentialDirichlet`,
  `realSetZeta`, `zetaCorrectionIntegral`, `realZetaCorrectionIntegral`,
  `periodicPotentialZetaDecomp`, `periodicPotentialDirichlet_eq_near_add_realZetaCorrection`.
- **Theorem 2.3 (`thm:sem`) & Erratum 1a**: `closedBall_subset_farConeDomain_of_euclid_sep`,
  `farConeDomain_polydisc_counterexample`, `zetaCorrectionIntegral_eq_tsum_shapeMoment`.

## Source correspondence & errata

Corresponds to Definition 1.1 (`U`, lines 180–188) and Theorem 2.3 (`thm:sem`, lines 244–300) of
`main.tex`, including Erratum 1a (complex cone vs real $\ell^\infty$
separation, `farConeDomain_polydisc_counterexample`) and Erratum 1b (`IsCoordReflectSymm`).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix Pointwise Real

namespace Papers.arxiv_2509_26274

/-! ### 1. Multi-Index Derivative Composition, Coordinate Bridges, and Integral Exchange -/

private lemma mem_farConeDomain_apply {d : ℕ} {L : Set (Fin d → ℝ)} {u : Fin d → ℂ}
    (hu : u ∈ farConeDomain L) {z : Fin d → ℝ} (hz : z ∈ L) :
    Complex.inComplexCone (ofRealPi z - u) := by rw [farConeDomain_def] at hu; exact hu z hz

private lemma diamInf_nonneg' {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ diamInf Ω := by
  rw [diamInf_def]; exact Metric.diam_nonneg

private lemma norm_sub_ofLp_le_diamInf {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖(x - y).ofLp‖ ≤ diamInf Ω := by
  rw [diamInf_def]
  have hBdd := (hΩ.image (PiLp.continuous_ofLp 2 _)).isBounded
  simpa [dist_eq_norm, Pi.sub_apply] using
    Metric.dist_le_diam_of_mem hBdd (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

private lemma continuousOn_finset_sum' {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {W : Set α} {ι : Type*} (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, ContinuousOn (f i) W) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α β : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] {ι : Type*} (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma exists_pos_coord_of_degree_succ' {d : ℕ} {α : MultiIndex d} {k : ℕ}
    (h : α.degree = k + 1) :
    ∃ (i : Fin d) (β : MultiIndex d), α = Pi.single i 1 + β ∧ β.degree = k := by
  have hex : ∃ i : Fin d, 0 < α i := by
    by_contra! hall
    have h0 : α.degree = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (Nat.zero_le _)
    omega
  rcases hex with ⟨i, hi⟩
  let β : MultiIndex d := α - Pi.single (M := fun _ : Fin d ↦ ℕ) i 1
  have hα : α = Pi.single (M := fun _ : Fin d ↦ ℕ) i 1 + β := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [β]; omega
    · simp [β, hj]
  have hdeg : β.degree = k := by
    have hsum : α.degree = ∑ j : Fin d, (Pi.single (M := fun _ : Fin d ↦ ℕ) i 1 + β) j := by
      rw [← hα]; rfl
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hsum
    have hs1 : (∑ j : Fin d, (Pi.single (M := fun _ : Fin d ↦ ℕ) i 1) j) = 1 := by simp
    have hs2 : (∑ j : Fin d, β j) = β.degree := rfl
    omega
  exact ⟨i, β, hα, hdeg⟩

private lemma differentiableOn_partialDerivVec' {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) (α : MultiIndex d) :
    DifferentiableOn ℂ (partialDerivVec ℂ α g) U := by
  refine ((Complex.differentiableOn_holomorphicTaylorCoeff hU hg α).const_smul
    (α.factorial : ℂ)).congr fun u hu ↦ ?_
  exact partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff
    (hg.analyticAt_of_finiteDimensional (hU.mem_nhds hu)) α

/-- Composition of complex multi-index partial derivatives on an open domain:
$\partial^{\bm\alpha}(\partial^{\bm m} g)(\bm u) = \partial^{\bm m + \bm\alpha} g(\bm u)$. -/
theorem partialDerivVec_add_index {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) (m α : MultiIndex d)
    {u : Fin d → ℂ} (hu : u ∈ U) :
    partialDerivVec ℂ α (partialDerivVec ℂ m g) u = partialDerivVec ℂ (m + α) g u := by
  suffices ∀ (k : ℕ) (γ : MultiIndex d), γ.degree = k → ∀ w ∈ U,
      partialDerivVec ℂ γ (partialDerivVec ℂ m g) w = partialDerivVec ℂ (m + γ) g w from
    this α.degree α rfl u hu
  intro k; induction k with
  | zero =>
    intro γ hγ w _
    obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hγ
    rw [add_zero, partialDerivVec_zero]
  | succ k ih =>
    intro γ hγ w hw
    rcases exists_pos_coord_of_degree_succ' hγ with ⟨i, β, rfl, hβ⟩
    have hm_diff : DifferentiableOn ℂ (partialDerivVec ℂ m g) U :=
      differentiableOn_partialDerivVec' hU hg m
    have hm_cd : ContDiffAt ℂ (β.degree + 1 : ℕ) (partialDerivVec ℂ m g) w :=
      (hm_diff.analyticAt_of_finiteDimensional (hU.mem_nhds hw)).contDiffAt
    have hg_cd : ContDiffAt ℂ ((m + β).degree + 1 : ℕ) g w :=
      (hg.analyticAt_of_finiteDimensional (hU.mem_nhds hw)).contDiffAt
    rw [partialDerivVec_single_add i β hm_cd]
    have hev : partialDerivVec ℂ β (partialDerivVec ℂ m g) =ᶠ[𝓝 w]
        partialDerivVec ℂ (m + β) g := by
      filter_upwards [hU.mem_nhds hw] with y hy
      exact ih β hβ y hy
    rw [hev.fderiv_eq, ← partialDerivVec_single_add i (m + β) hg_cd, add_left_comm]

private lemma partialDerivVec_comp_add_const {d : ℕ} {W : Set (Fin d → ℂ)} (hW : IsOpen W)
    {G : (Fin d → ℂ) → ℂ} (hG : DifferentiableOn ℂ G W) (c : Fin d → ℂ)
    (m : MultiIndex d) {u : Fin d → ℂ} (hu : u + c ∈ W) :
    partialDerivVec ℂ m (fun w ↦ G (w + c)) u = partialDerivVec ℂ m G (u + c) := by
  suffices ∀ (k : ℕ) (γ : MultiIndex d), γ.degree = k → ∀ w : Fin d → ℂ, w + c ∈ W →
      partialDerivVec ℂ γ (fun y ↦ G (y + c)) w = partialDerivVec ℂ γ G (w + c) from
    this m.degree m rfl u hu
  intro k; induction k with
  | zero =>
    intro γ hγ w _
    obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hγ
    simp [partialDerivVec_zero]
  | succ k ih =>
    intro γ hγ w hw
    rcases exists_pos_coord_of_degree_succ' hγ with ⟨i, β, rfl, hβ⟩
    let V : Set (Fin d → ℂ) := (· + c) ⁻¹' W
    have hV_open : IsOpen V := hW.preimage (continuous_id.add continuous_const)
    have htr_diff : DifferentiableOn ℂ (fun y ↦ G (y + c)) V :=
      hG.comp (differentiable_id.add (differentiable_const c)).differentiableOn
        (mapsTo_preimage _ _)
    have htr_cd : ContDiffAt ℂ (β.degree + 1 : ℕ) (fun y ↦ G (y + c)) w :=
      (htr_diff.analyticAt_of_finiteDimensional (hV_open.mem_nhds hw)).contDiffAt
    have hG_cd : ContDiffAt ℂ (β.degree + 1 : ℕ) G (w + c) :=
      (hG.analyticAt_of_finiteDimensional (hW.mem_nhds hw)).contDiffAt
    rw [partialDerivVec_single_add i β htr_cd]
    have hev : partialDerivVec ℂ β (fun y ↦ G (y + c)) =ᶠ[𝓝 w]
        fun y ↦ partialDerivVec ℂ β G (y + c) := by
      filter_upwards [hV_open.mem_nhds hw] with y hy
      exact ih β hβ y hy
    rw [hev.fderiv_eq]
    have hβ_diff : DifferentiableAt ℂ (partialDerivVec ℂ β G) (w + c) :=
      (differentiableOn_partialDerivVec' hW hG β).differentiableAt (hW.mem_nhds hw)
    have hfd : HasFDerivAt (fun y ↦ partialDerivVec ℂ β G (y + c))
        ((fderiv ℂ (partialDerivVec ℂ β G) (w + c)).comp (ContinuousLinearMap.id ℂ _)) w :=
      (hβ_diff.hasFDerivAt.comp w ((hasFDerivAt_id w).add_const c)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hfd.fderiv]
    simp [partialDerivVec_single_add i β hG_cd]

private lemma ofReal_deriv_eq_of_eventuallyEq {h : ℝ → ℝ} {H : ℝ → ℂ} {s₀ : ℝ} {z : ℂ}
    (hH : HasDerivAt H z s₀) (hev : ∀ᶠ s in 𝓝 s₀, ((h s : ℝ) : ℂ) = H s) :
    ((deriv h s₀ : ℝ) : ℂ) = z := by
  have hh_c : HasDerivAt (fun s : ℝ ↦ ((h s : ℝ) : ℂ)) z s₀ := hH.congr_of_eventuallyEq hev
  have ho := hasDerivAt_iff_isLittleO.mp hh_c
  have hre : HasDerivAt h z.re s₀ := hasDerivAt_iff_isLittleO.mpr <|
    (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun s ↦ by
      have hb := Complex.abs_re_le_norm (((h s : ℝ) : ℂ) - ((h s₀ : ℝ) : ℂ) - (s - s₀) • z)
      simpa [Complex.real_smul] using hb⟩).trans_isLittleO ho
  rw [hre.deriv]
  exact hre.ofReal_comp.unique hh_c

private lemma ofReal_coordDeriv_eq_partialDerivVec {d : ℕ} {W : Set (Fin d → ℂ)} (hW : IsOpen W)
    {G : (Fin d → ℂ) → ℂ} (hG : DifferentiableOn ℂ G W)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgG : ∀ x : EuclideanSpace ℝ (Fin d), ofRealPi x.ofLp ∈ W →
      ((g x : ℝ) : ℂ) = G (ofRealPi x.ofLp))
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : ofRealPi x.ofLp ∈ W) :
    ((coordDeriv i g x : ℝ) : ℂ) = partialDerivVec ℂ (Pi.single i 1) G (ofRealPi x.ofLp) := by
  let s₀ : ℝ := x.ofLp i
  let e_i : Fin d → ℂ := Pi.single i 1
  let φ : ℝ → Fin d → ℂ := fun s ↦ ofRealPi x.ofLp + ((s - s₀ : ℝ) : ℂ) • e_i
  have hφ_eq : ∀ s : ℝ, φ s = ofRealPi (Function.update x.ofLp i s) := fun s ↦ by
    ext j
    by_cases hj : j = i
    · subst hj; simp [φ, e_i, s₀]
    · simp [φ, e_i, hj]
  have hφ_deriv : HasDerivAt φ e_i s₀ := by
    have hsub : HasDerivAt (fun s : ℝ ↦ ((s - s₀ : ℝ) : ℂ)) (1 : ℂ) s₀ := by
      have h1 := ((hasDerivAt_id s₀).sub_const s₀).ofReal_comp
      simpa only [id_eq, Complex.ofReal_one] using h1
    have hsmul : HasDerivAt (fun s : ℝ ↦ ((s - s₀ : ℝ) : ℂ) • e_i) ((1 : ℂ) • e_i) s₀ :=
      hsub.smul_const e_i
    have hadd := (hasDerivAt_const s₀ (ofRealPi x.ofLp)).add hsmul
    exact hadd.congr_deriv (by simp)
  have hφ_cont_all : Continuous φ :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).smul continuous_const)
  have hφ_s₀ : φ s₀ = ofRealPi x.ofLp := by simp [φ, s₀]
  have hG_diff : DifferentiableAt ℂ G (ofRealPi x.ofLp) := hG.differentiableAt (hW.mem_nhds hx)
  have hG_cd : ContDiffAt ℂ ((0 : MultiIndex d).degree + 1 : ℕ) G (ofRealPi x.ofLp) :=
    (hG.analyticAt_of_finiteDimensional (hW.mem_nhds hx)).contDiffAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ G (φ s))
      (fderiv ℂ G (ofRealPi x.ofLp) e_i) s₀ := by
    have hfd : HasFDerivAt G (fderiv ℂ G (φ s₀)) (φ s₀) := by
      rw [hφ_s₀]; exact hG_diff.hasFDerivAt
    have h1 := (hfd.restrictScalars ℝ).comp_hasDerivAt s₀ hφ_deriv
    rwa [hφ_s₀] at h1
  have hev : ∀ᶠ s in 𝓝 s₀,
      ((g (WithLp.toLp 2 (Function.update x.ofLp i s)) : ℝ) : ℂ) = G (φ s) := by
    have hmem : φ ⁻¹' W ∈ 𝓝 s₀ := (hW.preimage hφ_cont_all).mem_nhds (by simp [hφ_s₀, hx])
    filter_upwards [hmem] with s hs
    rw [Set.mem_preimage] at hs
    rw [hφ_eq] at hs ⊢
    exact hgG (WithLp.toLp 2 (Function.update x.ofLp i s)) hs
  rw [coordDeriv_def, ofReal_deriv_eq_of_eventuallyEq hcomp hev]
  have hp0 : Pi.single (M := fun _ : Fin d ↦ ℕ) i 1 = Pi.single i 1 + 0 := by simp
  rw [hp0, partialDerivVec_single_add i 0 hG_cd]
  have hz0 : partialDerivVec ℂ (0 : MultiIndex d) G = G := funext fun y ↦ partialDerivVec_zero G y
  rw [hz0]

private lemma ofReal_iterate_coordDeriv_eq_partialDerivVec {d : ℕ} {W : Set (Fin d → ℂ)}
    (hW : IsOpen W) (i : Fin d) :
    ∀ (k : ℕ) {G : (Fin d → ℂ) → ℂ}, DifferentiableOn ℂ G W →
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ x : EuclideanSpace ℝ (Fin d), ofRealPi x.ofLp ∈ W →
          ((g x : ℝ) : ℂ) = G (ofRealPi x.ofLp)) →
        ∀ {x : EuclideanSpace ℝ (Fin d)}, ofRealPi x.ofLp ∈ W →
          (((coordDeriv i)^[k] g x : ℝ) : ℂ) =
            partialDerivVec ℂ (k • Pi.single (M := fun _ : Fin d ↦ ℕ) i 1) G (ofRealPi x.ofLp)
  | 0, G, _, g, hgG, x, hx => by
    simp [hgG x hx]
  | k + 1, G, hG, g, hgG, x, hx => by
    rw [Function.iterate_succ_apply']
    have hstep := ofReal_coordDeriv_eq_partialDerivVec hW
      (differentiableOn_partialDerivVec' hW hG (k • Pi.single i 1))
      (fun y hy ↦ ofReal_iterate_coordDeriv_eq_partialDerivVec hW i k hG hgG hy) i hx
    rw [hstep, partialDerivVec_add_index hW hG _ _ hx]
    congr 2
    ext j; simp [Nat.succ_mul, add_comm]

private lemma multiCoordDeriv_eq_foldl_coordDeriv {d : ℕ} (m : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiCoordDeriv m g x =
      Fin.foldl d (fun h (i : Fin d) ↦ (coordDeriv i)^[m i] h) g x := by
  rw [multiCoordDeriv_def]
  have hc : ∀ i : Fin d, (fun (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (y : EuclideanSpace ℝ (Fin d)) ↦
        deriv (fun s ↦ f (WithLp.toLp 2 (Function.update y.ofLp i s))) (y.ofLp i)) =
      coordDeriv i := fun i ↦ funext fun f ↦ funext fun y ↦ (coordDeriv_def i f y).symm
  simp_rw [hc]

/-- **Bridge between Real `multiCoordDeriv` and Holomorphic `partialDerivVec`**: if a real-valued
function $g$ on $\mathbb{R}^d$ agrees with a holomorphic function $G$ on an open neighborhood $W
\subseteq \mathbb{C}^d$ of the real slice, then $\nabla^{\bm m} g(\bm x)$ equals
$(\partial^{\bm m} G)(\bm x)$ for all $\bm m \in \mathbb{N}^d$. -/
theorem multiCoordDeriv_eq_partialDerivVec_of_holomorphic {d : ℕ} {W : Set (Fin d → ℂ)}
    (hW : IsOpen W) {G : (Fin d → ℂ) → ℂ} (hG : DifferentiableOn ℂ G W)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgG : ∀ x : EuclideanSpace ℝ (Fin d), ofRealPi x.ofLp ∈ W →
      ((g x : ℝ) : ℂ) = G (ofRealPi x.ofLp))
    (m : MultiIndex d) {x : EuclideanSpace ℝ (Fin d)} (hx : ofRealPi x.ofLp ∈ W) :
    ((multiCoordDeriv m g x : ℝ) : ℂ) = partialDerivVec ℂ m G (ofRealPi x.ofLp) := by
  let truncIdx : ∀ n ≤ d, MultiIndex d := fun n _ j ↦ if j.1 < n then m j else 0
  have hfold : ∀ (n : ℕ) (hn : n ≤ d) (y : EuclideanSpace ℝ (Fin d)),
      ofRealPi y.ofLp ∈ W →
      ((Fin.foldl n (fun h (i : Fin n) ↦ (coordDeriv ⟨i.1, i.2.trans_le hn⟩)^[m ⟨i.1,
        i.2.trans_le hn⟩] h) g y : ℝ) : ℂ) =
        partialDerivVec ℂ (truncIdx n hn) G (ofRealPi y.ofLp) := by
    intro n; induction n with
    | zero =>
      intro hn y hy
      have h0 : truncIdx 0 hn = 0 := by ext j; simp [truncIdx]
      rw [Fin.foldl_zero, h0, partialDerivVec_zero]
      exact hgG y hy
    | succ n ih =>
      intro hn y hy
      have hn' : n ≤ d := Nat.le_of_succ_le hn
      let i_last : Fin d := ⟨n, hn⟩
      have hstep := ofReal_iterate_coordDeriv_eq_partialDerivVec hW i_last (m i_last)
        (differentiableOn_partialDerivVec' hW hG (truncIdx n hn'))
        (fun z hz ↦ ih hn' z hz) hy
      rw [Fin.foldl_succ_last]
      have hcongr_fold :
          Fin.foldl n (fun h (i : Fin n) ↦
            (coordDeriv ⟨i.castSucc.1, i.castSucc.2.trans_le hn⟩)^[
              m ⟨i.castSucc.1, i.castSucc.2.trans_le hn⟩] h) g =
          Fin.foldl n (fun h (i : Fin n) ↦
            (coordDeriv ⟨i.1, i.2.trans_le hn'⟩)^[m ⟨i.1, i.2.trans_le hn'⟩] h) g := rfl
      have hlast_eq : (⟨(Fin.last n).1, (Fin.last n).2.trans_le hn⟩ : Fin d) = i_last :=
        Fin.ext (Fin.val_last n)
      rw [hcongr_fold, hlast_eq, hstep,
        partialDerivVec_add_index hW hG (truncIdx n hn') _ hy]
      congr 2
      ext j
      simp only [truncIdx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hjn : j.1 < n
      · have hne : j ≠ i_last := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [i_last] at hv; omega
        have hjn1 : j.1 < n + 1 := Nat.lt_succ_of_lt hjn
        simp [hjn, hjn1, hne]
      · by_cases hjeq : j = i_last
        · subst hjeq
          simp [i_last]
        · have hnot1 : ¬ (j.1 < n + 1) := fun hlt ↦
            hjeq (Fin.ext (by dsimp [i_last]; omega))
          simp [hjn, hnot1, hjeq]
  have hd : truncIdx d le_rfl = m := by ext j; simp [truncIdx, j.2]
  rw [multiCoordDeriv_eq_foldl_coordDeriv]
  have hf := hfold d le_rfl x hx
  rwa [hd] at hf

/-- Translation invariance of `multiCoordDeriv`:
$\nabla^{\bm m}_{\bm w}(f(\bm w - \bm z_0))(\bm x) = (\nabla^{\bm m} f)(\bm x - \bm z_0)$. -/
theorem multiCoordDeriv_comp_sub_right {d : ℕ} (m : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z₀ x : EuclideanSpace ℝ (Fin d)) :
    multiCoordDeriv m (fun w ↦ f (w - z₀)) x = multiCoordDeriv m f (x - z₀) := by
  have h1 : ∀ (i : Fin d) (h : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)),
      coordDeriv i (fun w ↦ h (w - z₀)) y = coordDeriv i h (y - z₀) := fun i h y ↦ by
    rw [coordDeriv_def, coordDeriv_def]
    have hfun : (fun s : ℝ ↦ h (WithLp.toLp 2 (Function.update y.ofLp i s) - z₀)) =
        fun s ↦ h (WithLp.toLp 2 (Function.update (y - z₀).ofLp i (s - z₀.ofLp i))) := by
      ext s; congr 1; apply WithLp.ofLp_injective; ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hfun]
    simpa [Pi.sub_apply] using
      deriv_comp_sub_const (fun t ↦ h (WithLp.toLp 2 (Function.update (y - z₀).ofLp i t)))
        (z₀.ofLp i) (y.ofLp i)
  have hiter : ∀ (i : Fin d) (k : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (y : EuclideanSpace ℝ (Fin d)),
      (coordDeriv i)^[k] (fun w ↦ h (w - z₀)) y = (coordDeriv i)^[k] h (y - z₀) := by
    intro i k; induction k with
    | zero => intro h y; rfl
    | succ k ih =>
      intro h y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (coordDeriv i)^[k] (fun w ↦ h (w - z₀)) =
          fun w ↦ (coordDeriv i)^[k] h (w - z₀) := funext (ih h)
      rw [heq, h1]
  have hfold : ∀ (n : ℕ) (hn : n ≤ d) (y : EuclideanSpace ℝ (Fin d)),
      Fin.foldl n (fun h (i : Fin n) ↦
        (coordDeriv ⟨i.1, i.2.trans_le hn⟩)^[m ⟨i.1, i.2.trans_le hn⟩] h)
        (fun w ↦ f (w - z₀)) y =
      Fin.foldl n (fun h (i : Fin n) ↦
        (coordDeriv ⟨i.1, i.2.trans_le hn⟩)^[m ⟨i.1, i.2.trans_le hn⟩] h) f (y - z₀) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro hn y
      have hn' : n ≤ d := Nat.le_of_succ_le hn
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      have hprev : Fin.foldl n (fun h (i : Fin n) ↦
          (coordDeriv ⟨i.castSucc.1, i.castSucc.2.trans_le hn⟩)^[
            m ⟨i.castSucc.1, i.castSucc.2.trans_le hn⟩] h) (fun w ↦ f (w - z₀)) =
          fun w ↦ Fin.foldl n (fun h (i : Fin n) ↦
            (coordDeriv ⟨i.1, i.2.trans_le hn'⟩)^[m ⟨i.1, i.2.trans_le hn'⟩] h) f (w - z₀) :=
        funext (ih hn')
      rw [hprev]
      exact hiter ⟨n, hn⟩ (m ⟨n, hn⟩) _ y
  rw [multiCoordDeriv_eq_foldl_coordDeriv, multiCoordDeriv_eq_foldl_coordDeriv]
  exact hfold d le_rfl x

private lemma continuousOn_fderiv_of_differentiableOn {d : ℕ} {W : Set (Fin d → ℂ)}
    (hW : IsOpen W) {G : (Fin d → ℂ) → ℂ} (hG : DifferentiableOn ℂ G W) :
    ContinuousOn (fderiv ℂ G) W := by
  let L : (Fin d → ℂ) → ((Fin d → ℂ) →L[ℂ] ℂ) := fun w ↦
    ∑ i : Fin d, partialDerivVec ℂ (Pi.single i 1) G w • ContinuousLinearMap.proj i
  have hL_cont : ContinuousOn L W :=
    continuousOn_finset_sum' Finset.univ fun i _ ↦
      (differentiableOn_partialDerivVec' hW hG (Pi.single i 1)).continuousOn.smul continuousOn_const
  refine hL_cont.congr fun w hw ↦ ?_
  have hG_cd : ContDiffAt ℂ ((0 : MultiIndex d).degree + 1 : ℕ) G w :=
    (hG.analyticAt_of_finiteDimensional (hW.mem_nhds hw)).contDiffAt
  have hz0 : partialDerivVec ℂ (0 : MultiIndex d) G = G := funext fun y ↦ partialDerivVec_zero G y
  ext v
  have hv : v = ∑ i : Fin d, v i • Pi.single (M := fun _ : Fin d ↦ ℂ) i 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp0 : Pi.single (M := fun _ : Fin d ↦ ℕ) i 1 = Pi.single i 1 + 0 := by simp
  rw [hp0, partialDerivVec_single_add i 0 hG_cd, hz0, mul_comm]

private lemma partialDerivVec_setIntegral_add_shift {d : ℕ} {W : Set (Fin d → ℂ)}
    (hW : IsOpen W) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {c : Fin d → ℂ} {V : Set (Fin d → ℂ)} (hV : IsOpen V)
    (hVW : ∀ u ∈ V, ∀ y ∈ K, u + ofRealPi y.ofLp - c ∈ W) :
    ∀ (m : MultiIndex d) {G : (Fin d → ℂ) → ℂ}, DifferentiableOn ℂ G W →
      DifferentiableOn ℂ (fun u ↦ ∫ y in K, G (u + ofRealPi y.ofLp - c)) V ∧
        ∀ u ∈ V, partialDerivVec ℂ m (fun w ↦ ∫ y in K, G (w + ofRealPi y.ofLp - c)) u =
          ∫ y in K, partialDerivVec ℂ m G (u + ofRealPi y.ofLp - c) := by
  have hμK : (volume : Measure (EuclideanSpace ℝ (Fin d))) K ≠ ⊤ := hK.measure_lt_top.ne
  have h1step : ∀ {H : (Fin d → ℂ) → ℂ}, DifferentiableOn ℂ H W →
      ∀ u₀ ∈ V, HasFDerivAt (fun u ↦ ∫ y in K, H (u + ofRealPi y.ofLp - c))
        (∫ y in K, fderiv ℂ H (u₀ + ofRealPi y.ofLp - c)) u₀ := by
    intro H hH u₀ hu₀
    let F : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun u y ↦ H (u + ofRealPi y.ofLp - c)
    have hshift_cont : Continuous (fun p : (Fin d → ℂ) × EuclideanSpace ℝ (Fin d) ↦
        p.1 + ofRealPi p.2.ofLp - c) :=
      (continuous_fst.add ((continuous_ofRealPi d).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_snd))).sub continuous_const
    have hmaps : MapsTo (fun p : (Fin d → ℂ) × EuclideanSpace ℝ (Fin d) ↦
        p.1 + ofRealPi p.2.ofLp - c) (V ×ˢ K) W := fun p hp ↦ hVW p.1 hp.1 p.2 hp.2
    have hF_fd_pt : ∀ u ∈ V, ∀ y ∈ K,
        HasFDerivAt (fun w ↦ F w y) (fderiv ℂ H (u + ofRealPi y.ofLp - c)) u := fun u hu y hy ↦ by
      have hH_at : DifferentiableAt ℂ H (u + ofRealPi y.ofLp - c) :=
        hH.differentiableAt (hW.mem_nhds (hVW u hu y hy))
      have htr : HasFDerivAt (fun w : Fin d → ℂ ↦ w + ofRealPi y.ofLp - c)
          (ContinuousLinearMap.id ℂ (Fin d → ℂ)) u :=
        ((hasFDerivAt_id u).add_const (ofRealPi y.ofLp)).sub_const c
      exact (hH_at.hasFDerivAt.comp u htr).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hfderiv_eq : ∀ p ∈ V ×ˢ K,
        fderiv ℂ (fun w ↦ F w p.2) p.1 = fderiv ℂ H (p.1 + ofRealPi p.2.ofLp - c) :=
      fun p hp ↦ (hF_fd_pt p.1 hp.1 p.2 hp.2).fderiv
    have hF_cont : ContinuousOn (Function.uncurry F) (V ×ˢ K) :=
      hH.continuousOn.comp hshift_cont.continuousOn hmaps
    have hfd := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (𝕜 := ℂ) (F := F)
      (hV.mem_nhds hu₀) hK hμK Subset.rfl hF_cont
      (fun y hy u hu ↦ (hF_fd_pt u hu y hy).differentiableAt.differentiableWithinAt)
      (((continuousOn_fderiv_of_differentiableOn hW hH).comp hshift_cont.continuousOn hmaps).congr
        fun p hp ↦ hfderiv_eq p hp)
    refine hfd.congr_fderiv ?_
    exact setIntegral_congr_fun hK.isClosed.measurableSet fun y hy ↦ hfderiv_eq (u₀, y) ⟨hu₀, hy⟩
  intro m
  suffices ∀ (k : ℕ) (γ : MultiIndex d), γ.degree = k →
      ∀ {G : (Fin d → ℂ) → ℂ}, DifferentiableOn ℂ G W →
        DifferentiableOn ℂ (fun u ↦ ∫ y in K, G (u + ofRealPi y.ofLp - c)) V ∧
          ∀ u ∈ V, partialDerivVec ℂ γ (fun w ↦ ∫ y in K, G (w + ofRealPi y.ofLp - c)) u =
            ∫ y in K, partialDerivVec ℂ γ G (u + ofRealPi y.ofLp - c) from
    fun {G} hG ↦ this m.degree m rfl hG
  intro k; induction k with
  | zero =>
    intro γ hγ G hG
    obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hγ
    refine ⟨fun u hu ↦ (h1step hG u hu).differentiableAt.differentiableWithinAt, fun u _ ↦ ?_⟩
    simp [partialDerivVec_zero]
  | succ k ih =>
    intro γ hγ G hG
    rcases exists_pos_coord_of_degree_succ' hγ with ⟨i, β, rfl, hβ⟩
    have hdiff_int : DifferentiableOn ℂ (fun u ↦ ∫ y in K, G (u + ofRealPi y.ofLp - c)) V :=
      fun u hu ↦ (h1step hG u hu).differentiableAt.differentiableWithinAt
    refine ⟨hdiff_int, fun u hu ↦ ?_⟩
    have hcd_int : ContDiffAt ℂ (β.degree + 1 : ℕ)
        (fun w ↦ ∫ y in K, G (w + ofRealPi y.ofLp - c)) u :=
      (hdiff_int.analyticAt_of_finiteDimensional (hV.mem_nhds hu)).contDiffAt
    rw [partialDerivVec_single_add i β hcd_int]
    have ih_β := ih β hβ hG
    have hev : partialDerivVec ℂ β (fun w ↦ ∫ y in K, G (w + ofRealPi y.ofLp - c)) =ᶠ[𝓝 u]
        fun w ↦ ∫ y in K, partialDerivVec ℂ β G (w + ofRealPi y.ofLp - c) := by
      filter_upwards [hV.mem_nhds hu] with w hw
      exact ih_β.2 w hw
    rw [hev.fderiv_eq]
    have hβ_diff : DifferentiableOn ℂ (partialDerivVec ℂ β G) W :=
      differentiableOn_partialDerivVec' hW hG β
    have hfd_β := h1step hβ_diff u hu
    rw [hfd_β.fderiv]
    let evalCLM : ((Fin d → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)
    have hint_fd : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℂ (partialDerivVec ℂ β G) (u + ofRealPi y.ofLp - c)) K := by
      refine ContinuousOn.integrableOn_compact hK ?_
      exact (continuousOn_fderiv_of_differentiableOn hW hβ_diff).comp
        ((continuous_const.add ((continuous_ofRealPi d).comp (PiLp.continuous_ofLp 2 _))).sub
          continuous_const).continuousOn
        fun y hy ↦ hVW u hu y hy
    have hcomm := evalCLM.integral_comp_comm hint_fd
    change evalCLM (∫ y in K, fderiv ℂ (partialDerivVec ℂ β G) (u + ofRealPi y.ofLp - c)) = _
    rw [← hcomm]
    refine setIntegral_congr_fun hK.isClosed.measurableSet fun y hy ↦ ?_
    have hG_cd : ContDiffAt ℂ (β.degree + 1 : ℕ) G (u + ofRealPi y.ofLp - c) :=
      (hG.analyticAt_of_finiteDimensional (hW.mem_nhds (hVW u hu y hy))).contDiffAt
    exact (partialDerivVec_single_add i β hG_cd).symm

/-! ### 2. Generalized Periodic Potential (Definition 1.1) and Near/Far Decomposition -/

/-- Lattice-image summand of the periodic potential (`U`, `main.tex` line 184). -/
def periodicPotentialSummand {d : ℕ} (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℝ) : ℝ :=
  ∫ r'' in (WithLp.toLp 2 z + ·) '' Ω,
    multiCoordDeriv m (fun w ↦ ∫ r' in (w + ·) '' Ω, ‖r' - r''‖ ^ (-ν)) r

/-- Defining formula for `Papers.«arxiv-2509.26274».periodicPotentialSummand`. -/
theorem periodicPotentialSummand_def {d : ℕ} (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℝ) :
    periodicPotentialSummand ν m Ω r z = ∫ r'' in (WithLp.toLp 2 z + ·) '' Ω,
      multiCoordDeriv m (fun w ↦ ∫ r' in (w + ·) '' Ω, ‖r' - r''‖ ^ (-ν)) r := (rfl)

/-- Shift reduction identifying `periodicPotentialSummand` with $S^{(\bm m)}(\bm r - \bm z)$. -/
theorem periodicPotentialSummand_eq_interactionSummand_sub {d : ℕ} (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℝ) :
    periodicPotentialSummand ν m Ω r z = interactionSummand ν m Ω (r - WithLp.toLp 2 z) := by
  let z₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  rw [periodicPotentialSummand_def,
    (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
      z₀).setIntegral_image_emb (Homeomorph.addLeft z₀).measurableEmbedding,
    interactionSummand_eq_translated]
  refine congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ y in Ω, f y) (funext fun y ↦ ?_)
  have hin : (fun w : EuclideanSpace ℝ (Fin d) ↦ ∫ r' in (w + ·) '' Ω, ‖r' - (z₀ + y)‖ ^ (-ν)) =
      fun w ↦ ∫ x in Ω, ‖(w - z₀) + x - y‖ ^ (-ν) := by
    ext w
    rw [(measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
      w).setIntegral_image_emb (Homeomorph.addLeft w).measurableEmbedding]
    refine congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
    rw [show w + x - (z₀ + y) = w - z₀ + x - y by abel]
  rw [hin]
  exact multiCoordDeriv_comp_sub_right m (fun u ↦ ∫ x in Ω, ‖u + x - y‖ ^ (-ν)) z₀ r

/-- **Definition 1.1 (Generalized Potential with Periodic Boundary Conditions)** (`U`, `main.tex`
lines 180–186). -/
def periodicPotentialDirichlet {d n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' z : ↑(bravaisLattice (d := d) A), periodicPotentialSummand ν m Ω r z.1

/-- Defining formula for `Papers.«arxiv-2509.26274».periodicPotentialDirichlet`. -/
theorem periodicPotentialDirichlet_def {d n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ)
    (m : Fin d → ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) :
    periodicPotentialDirichlet A ν m Ω r =
      ∑' z : ↑(bravaisLattice (d := d) A), periodicPotentialSummand ν m Ω r z.1 := (rfl)

/-- Real-valued power-law set zeta function $Z_{L, \nu}(\bm r)$ for real exponents $\nu > n$. -/
def realSetZeta {d : ℕ} (L : Set (Fin d → ℝ)) (ν : ℝ) (r : Fin d → ℝ) : ℝ :=
  ∑' z : L, if (z : Fin d → ℝ) = r then 0 else ‖WithLp.toLp 2 ((z : Fin d → ℝ) - r)‖ ^ (-ν)

/-- Defining formula for `Papers.«arxiv-2509.26274».realSetZeta`. -/
theorem realSetZeta_def {d : ℕ} (L : Set (Fin d → ℝ)) (ν : ℝ) (r : Fin d → ℝ) :
    realSetZeta L ν r = ∑' z : L,
      if (z : Fin d → ℝ) = r then 0 else ‖WithLp.toLp 2 ((z : Fin d → ℝ) - r)‖ ^ (-ν) := (rfl)

/-- Compatibility of `realSetZeta` with `setZeta` at real exponents $\nu \in \mathbb{R}$. -/
theorem ofReal_realSetZeta_eq_setZeta {d : ℕ} (L : Set (Fin d → ℝ)) (ν : ℝ) (r : Fin d → ℝ) :
    ((realSetZeta L ν r : ℝ) : ℂ) = setZeta L (ν : ℂ) r := by
  rw [realSetZeta_def, setZeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : (z : Fin d → ℝ) = r
  · simp [hz]
  · rw [ite_eq_right hz, ite_eq_right hz,
      Complex.ofReal_cpow (norm_nonneg (WithLp.toLp 2 ((z : Fin d → ℝ) - r))), Complex.ofReal_neg]

/-- **Holomorphic/Meromorphic Far-Field Zeta Correction Integral**
($\mathcal{Z}_{L_{\mathrm{far}}}^{(\bm m)}(\bm r)$, `main.tex` lines 187, 251, and 286). -/
def zetaCorrectionIntegral {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (m : MultiIndex d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ p in Ω ×ˢ Ω,
    partialDerivVec ℂ m (crandallZeta hn A L_near lam ν) (ofRealPi (r + p.1 - p.2).ofLp)

/-- Defining formula for `Papers.«arxiv-2509.26274».zetaCorrectionIntegral`. -/
theorem zetaCorrectionIntegral_def {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (m : MultiIndex d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) :
    zetaCorrectionIntegral hn A L_near lam ν m Ω r = ∫ p in Ω ×ˢ Ω,
      partialDerivVec ℂ m (crandallZeta hn A L_near lam ν) (ofRealPi (r + p.1 - p.2).ofLp) := (rfl)

/-- **Real Far-Field Zeta Correction Integral** (`main.tex` Eq. 286 for real $\nu > n$):
$\iint_{\Omega \times \Omega} (\nabla^{\bm m} Z_{L_{\mathrm{far}}, \nu})(\bm r + \bm r' - \bm r'')\,
\mathrm{d}\bm r'\,\mathrm{d}\bm r''$. -/
def realZetaCorrectionIntegral {d : ℕ} (L_far : Set (Fin d → ℝ)) (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p in Ω ×ˢ Ω,
    multiCoordDeriv m (fun x ↦ realSetZeta L_far ν x.ofLp) (r + p.1 - p.2)

/-- Defining formula for `Papers.«arxiv-2509.26274».realZetaCorrectionIntegral`. -/
theorem realZetaCorrectionIntegral_def {d : ℕ} (L_far : Set (Fin d → ℝ)) (ν : ℝ) (m : Fin d → ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) :
    realZetaCorrectionIntegral L_far ν m Ω r =
      ∫ p in Ω ×ˢ Ω,
        multiCoordDeriv m (fun x ↦ realSetZeta L_far ν x.ofLp) (r + p.1 - p.2) := (rfl)

/-- **Near/Far-Field Meromorphic Potential Representation** (Definition 1.1 line 187 & Theorem 2.3
Eq. 251): $\sum_{\bm z \in L_{\mathrm{near}}} S^{(\bm m)}(\bm r + \bm z) +
\mathcal{Z}_{L_{\mathrm{far}}}^{(\bm m)}(\bm r)$. -/
def periodicPotentialZetaDecomp {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (m : MultiIndex d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (∑ z ∈ L_near, (interactionSummand ν.re m Ω (r + WithLp.toLp 2 z) : ℂ)) +
    zetaCorrectionIntegral hn A L_near lam ν m Ω r

/-- Defining formula for `Papers.«arxiv-2509.26274».periodicPotentialZetaDecomp`. -/
theorem periodicPotentialZetaDecomp_def {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (m : MultiIndex d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) :
    periodicPotentialZetaDecomp hn A L_near lam ν m Ω r =
      (∑ z ∈ L_near, (interactionSummand ν.re m Ω (r + WithLp.toLp 2 z) : ℂ)) +
        zetaCorrectionIntegral hn A L_near lam ν m Ω r := (rfl)

/-- Agreement of `realZetaCorrectionIntegral` and `zetaCorrectionIntegral` for real $\nu > n$ on a
compact domain $\Omega \subseteq \mathbb{R}^d$. -/
theorem ofReal_realZetaCorrectionIntegral_eq {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {L_near : Finset (Fin d → ℝ)}
    (hnear : (L_near : Set (Fin d → ℝ)) ⊆ bravaisLattice (d := d) A)
    {lam : ℝ} (hlam : 0 < lam) {ν : ℝ} (hν : (n : ℝ) < ν) (m : MultiIndex d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {r : EuclideanSpace ℝ (Fin d)}
    (hsep : ∀ p ∈ Ω ×ˢ Ω,
      (r + p.1 - p.2).ofLp ∉ bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) :
    ((realZetaCorrectionIntegral
        (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) ν m Ω r : ℝ) : ℂ) =
      zetaCorrectionIntegral hn A L_near lam (ν : ℂ) m Ω r := by
  set L_far := bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))
  have hν_pos : 0 < ν := (Nat.cast_pos.mpr hn_pos).trans hν
  have hp1 : ∀ j : ℕ, (ν : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j hj ↦ by
    have hre := congrArg Complex.re hj
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
      Complex.zero_re] at hre
    linarith
  have hp2 : n = d ∨ ∀ j : ℕ, (ν : ℂ) - (n : ℂ) + 2 * (j : ℂ) ≠ 0 := by
    right; intro j hj
    have hre := congrArg Complex.re hj
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
      Complex.zero_re] at hre
    linarith
  have hW_open : IsOpen (farConeDomain L_far) := isOpen_farConeDomain hn hA Set.sdiff_subset
  have hG_diff : DifferentiableOn ℂ (crandallZeta hn A L_near lam (ν : ℂ))
      (farConeDomain L_far) :=
    differentiableOn_crandallZeta hn hA L_near hlam hp1 hp2
  have hgG : ∀ x : EuclideanSpace ℝ (Fin d), ofRealPi x.ofLp ∈ farConeDomain L_far →
      ((realSetZeta L_far ν x.ofLp : ℝ) : ℂ) =
        crandallZeta hn A L_near lam (ν : ℂ) (ofRealPi x.ofLp) := by
    intro x hx
    have hx_not : x.ofLp ∉ L_far := fun hxL ↦ by
      rw [farConeDomain_def] at hx
      have hc := hx x.ofLp hxL
      rw [show ofRealPi x.ofLp - ofRealPi x.ofLp = 0 by simp] at hc
      exact Complex.not_inComplexCone_zero hc
    rw [ofReal_realSetZeta_eq_setZeta,
      crandallZeta_ofRealPi_eq_setZeta hn_pos hn hA hnear hlam (by simpa using hν) hx_not]
  rw [realZetaCorrectionIntegral_def, zetaCorrectionIntegral_def]
  change Complex.ofRealLI
      (∫ p in Ω ×ˢ Ω, multiCoordDeriv m (fun x ↦ realSetZeta L_far ν x.ofLp) (r + p.1 - p.2)) = _
  have hcomm := Complex.ofRealLI.integral_comp_comm
    (μ := volume.restrict (Ω ×ˢ Ω))
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      multiCoordDeriv m (fun x ↦ realSetZeta L_far ν x.ofLp) (r + p.1 - p.2))
  refine hcomm.symm.trans ?_
  refine setIntegral_congr_fun (hΩ.prod hΩ).isClosed.measurableSet fun p hp ↦ ?_
  exact multiCoordDeriv_eq_partialDerivVec_of_holomorphic hW_open hG_diff hgG m
    (ofRealPi_mem_farConeDomain (hsep p hp))


/-! ### 2b. Holomorphic Riesz Summands and Periodic Near/Far Decomposition -/

private def setEqEquiv' {α : Type*} {s t : Set α} (h : s = t) : ↑s ≃ ↑t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def rieszKernelC {d : ℕ} (s : ℂ) (z : Fin d → ℝ) (u : Fin d → ℂ) : ℂ :=
  (Complex.euclidSq (ofRealPi z - u)) ^ (-s / 2)

private lemma differentiableOn_rieszKernelC {d : ℕ} (s : ℂ) (z : Fin d → ℝ) :
    DifferentiableOn ℂ (rieszKernelC s z) {u | Complex.inComplexCone (ofRealPi z - u)} := by
  refine DifferentiableOn.cpow_const ?_ fun u hu ↦
    Or.inl (Complex.inComplexCone_iff_re_euclidSq_pos.mp hu)
  exact (Complex.differentiable_euclidSq.comp
    ((differentiable_const (ofRealPi z)).sub differentiable_id)).differentiableOn

private lemma norm_cpow_ofReal_exp {ζ : ℂ} (hζ : ζ ≠ 0) (a : ℝ) :
    ‖ζ ^ (a : ℂ)‖ = ‖ζ‖ ^ a := by
  rw [Complex.cpow_def_of_ne_zero hζ, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hζ) a]
  congr 1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]

private lemma ofReal_norm_sub_rpow_eq_rieszKernelC {d : ℕ} (ν : ℝ) {z : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x.ofLp ≠ z) :
    ((‖x - WithLp.toLp 2 z‖ ^ (-ν) : ℝ) : ℂ) = rieszKernelC (ν : ℂ) z (ofRealPi x.ofLp) := by
  have hne : WithLp.toLp 2 z - x ≠ 0 :=
    fun h0 ↦ hx (sub_eq_zero.mp (congrArg WithLp.ofLp h0)).symm
  have hpos : 0 < ‖WithLp.toLp 2 z - x‖ := norm_pos_iff.mpr hne
  have hsq : Complex.euclidSq (ofRealPi z - ofRealPi x.ofLp) =
      ((‖WithLp.toLp 2 z - x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := Complex.euclidSq_ofReal (WithLp.toLp 2 z - x)
    have harg : (ofRealPi z - ofRealPi x.ofLp) =
        fun i ↦ (((WithLp.toLp 2 z - x).ofLp i : ℝ) : ℂ) := by
      ext i; simp [ofRealPi_apply]
    rw [harg, h1, Complex.ofReal_pow]
  have hrpow : ‖WithLp.toLp 2 z - x‖ ^ (-ν) = (‖WithLp.toLp 2 z - x‖ ^ 2) ^ (-ν / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
    congr 1; push_cast; ring
  rw [rieszKernelC, hsq, norm_sub_rev x (WithLp.toLp 2 z), hrpow,
    Complex.ofReal_cpow (sq_nonneg _)]
  congr 1; push_cast; ring

private lemma periodicPotentialSummand_eq_integral_rieszKernelC {d : ℕ} (ν : ℝ)
    (m : MultiIndex d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {r : EuclideanSpace ℝ (Fin d)} {z : Fin d → ℝ} {V : Set (Fin d → ℂ)} (hV : IsOpen V)
    (hrV : ofRealPi r.ofLp ∈ V)
    (hcone : ∀ u ∈ V, ∀ x ∈ Ω, ∀ y ∈ Ω,
      Complex.inComplexCone (ofRealPi z - (u + ofRealPi x.ofLp - ofRealPi y.ofLp))) :
    ((periodicPotentialSummand ν m Ω r z : ℝ) : ℂ) =
      ∫ p in Ω ×ˢ Ω,
        partialDerivVec ℂ m (rieszKernelC (ν : ℂ) z) (ofRealPi (r + p.1 - p.2).ofLp) := by
  let W : Set (Fin d → ℂ) := {w | Complex.inComplexCone (ofRealPi z - w)}
  have hW_open : IsOpen W :=
    Complex.isOpen_inComplexCone.preimage (continuous_const.sub continuous_id)
  have hG_diff : DifferentiableOn ℂ (rieszKernelC (ν : ℂ) z) W :=
    differentiableOn_rieszKernelC (ν : ℂ) z
  let z₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  have hy_eq : ∀ y ∈ Ω,
      ((multiCoordDeriv m (fun w ↦ ∫ r' in (w + ·) '' Ω, ‖r' - (z₀ + y)‖ ^ (-ν)) r : ℝ) : ℂ) =
        ∫ x in Ω, partialDerivVec ℂ m (rieszKernelC (ν : ℂ) z)
          (ofRealPi (r + x - y).ofLp) := fun y hy ↦ by
    have hpar := partialDerivVec_setIntegral_add_shift hW_open hΩ (c := ofRealPi y.ofLp) hV
      (fun u hu x hx ↦ hcone u hu x hx y hy) m hG_diff
    have hgG : ∀ w : EuclideanSpace ℝ (Fin d), ofRealPi w.ofLp ∈ V →
        (((∫ r' in (w + ·) '' Ω, ‖r' - (z₀ + y)‖ ^ (-ν)) : ℝ) : ℂ) =
          ∫ x in Ω, rieszKernelC (ν : ℂ) z
            (ofRealPi w.ofLp + ofRealPi x.ofLp - ofRealPi y.ofLp) := fun w hw ↦ by
      rw [(measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
        w).setIntegral_image_emb (Homeomorph.addLeft w).measurableEmbedding]
      have hc1 := Complex.ofRealLI.integral_comp_comm
        (μ := volume.restrict Ω) (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖w + x - (z₀ + y)‖ ^ (-ν))
      refine hc1.symm.trans (setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_)
      have hsub_eq : w + x - (z₀ + y) = (w + x - y) - z₀ := by abel
      have hne_z : (w + x - y).ofLp ≠ z := fun heq ↦ by
        have hc := hcone (ofRealPi w.ofLp) hw x hx y hy
        have hzero : ofRealPi z - (ofRealPi w.ofLp + ofRealPi x.ofLp - ofRealPi y.ofLp) = 0 := by
          ext i
          have hi : w.ofLp i + x.ofLp i - y.ofLp i = z i := congr_fun heq i
          simp only [Pi.sub_apply, Pi.add_apply, ofRealPi_apply, Pi.zero_apply]
          exact_mod_cast (show z i - (w.ofLp i + x.ofLp i - y.ofLp i) = 0 by linarith)
        rw [hzero] at hc
        exact Complex.not_inComplexCone_zero hc
      change ((‖w + x - (z₀ + y)‖ ^ (-ν) : ℝ) : ℂ) = _
      rw [hsub_eq, ofReal_norm_sub_rpow_eq_rieszKernelC ν hne_z]
      congr 1; ext i; simp [ofRealPi_apply]
    rw [multiCoordDeriv_eq_partialDerivVec_of_holomorphic hV hpar.1 hgG m hrV, hpar.2 _ hrV]
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ ?_
    congr 1; ext i; simp [ofRealPi_apply]
  rw [periodicPotentialSummand_def,
    (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
      z₀).setIntegral_image_emb (Homeomorph.addLeft z₀).measurableEmbedding]
  have hc2 := Complex.ofRealLI.integral_comp_comm (μ := volume.restrict Ω)
    (fun y : EuclideanSpace ℝ (Fin d) ↦
      multiCoordDeriv m (fun w ↦ ∫ r' in (w + ·) '' Ω, ‖r' - (z₀ + y)‖ ^ (-ν)) r)
  refine hc2.symm.trans ?_
  have hcongr_y : (∫ y in Ω,
      ((multiCoordDeriv m (fun w ↦ ∫ r' in (w + ·) '' Ω, ‖r' - (z₀ + y)‖ ^ (-ν)) r : ℝ) : ℂ)) =
      ∫ y in Ω, ∫ x in Ω,
        partialDerivVec ℂ m (rieszKernelC (ν : ℂ) z) (ofRealPi (r + x - y).ofLp) :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet hy_eq
  change (∫ y in Ω,
      ((multiCoordDeriv m (fun w ↦ ∫ r' in (w + ·) '' Ω, ‖r' - (z₀ + y)‖ ^ (-ν)) r : ℝ) : ℂ)) = _
  rw [hcongr_y]
  let H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    partialDerivVec ℂ m (rieszKernelC (ν : ℂ) z) (ofRealPi (r + p.1 - p.2).ofLp)
  have hH_cont : ContinuousOn H (Ω ×ˢ Ω) := by
    refine (differentiableOn_partialDerivVec' hW_open hG_diff m).continuousOn.comp ?_ ?_
    · exact (continuous_ofRealPi d).comp ((PiLp.continuous_ofLp 2 _).comp
        ((continuous_const.add continuous_fst).sub continuous_snd)) |>.continuousOn
    · intro p hp
      have hc := hcone (ofRealPi r.ofLp) hrV p.1 hp.1 p.2 hp.2
      change Complex.inComplexCone (ofRealPi z - ofRealPi (r + p.1 - p.2).ofLp)
      convert hc using 2; ext i; simp [ofRealPi_apply]
  have hH_int_swap : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      H q.swap) (Ω ×ˢ Ω) := by
    refine (ContinuousOn.comp hH_cont continuous_swap.continuousOn ?_).integrableOn_compact
      (hΩ.prod hΩ)
    intro q (hq : q ∈ Ω ×ˢ Ω)
    exact (⟨hq.2, hq.1⟩ : q.swap ∈ Ω ×ˢ Ω)
  rw [Measure.volume_eq_prod] at hH_int_swap ⊢
  exact (setIntegral_prod (fun q ↦ H q.swap) hH_int_swap).symm.trans
    (setIntegral_prod_swap Ω Ω H (μ := volume) (ν := volume))

private lemma exists_summable_bound_rieszKernelC_far {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {L_far : Set (Fin d → ℝ)}
    (hL : L_far ⊆ bravaisLattice (d := d) A) {ν : ℝ} (hν : (n : ℝ) < ν)
    {S : Set (Fin d → ℂ)} (hS_comp : IsCompact S) (hS_sub : S ⊆ farConeDomain L_far) :
    ∃ B : ↑L_far → ℝ, Summable B ∧
      ∀ z : ↑L_far, ∀ u ∈ S, ‖rieszKernelC (ν : ℂ) z.1 u‖ ≤ B z := by
  classical
  have hν_pos : 0 < ν := (Nat.cast_pos.mpr hn_pos).trans hν
  obtain ⟨C_S, hC_S⟩ := hS_comp.exists_bound_of_continuousOn continuous_id.continuousOn
  let R_S : ℝ := max 1 C_S
  have hR_S_pos : 0 < R_S := zero_lt_one.trans_le (le_max_left 1 C_S)
  have hu_le : ∀ u ∈ S, ‖u‖ ≤ R_S := fun u hu ↦ (hC_S u hu).trans (le_max_right 1 C_S)
  let R_z : ℝ := 4 * (d : ℝ) * R_S + 2
  have hR_z_pos : 0 < R_z := by dsimp [R_z]; positivity
  have hdir0 := (summable_setZeta_bravais_far hn_pos hn hA hL (ν := (ν : ℂ))
    (by simpa using hν) 0).norm
  let g₀ : ↑L_far → ℝ := fun z ↦
    ‖if (z : Fin d → ℝ) = 0 then (0 : ℂ)
      else ((‖WithLp.toLp 2 ((z : Fin d → ℝ) - 0)‖ : ℝ) : ℂ) ^ (-(ν : ℂ))‖
  have hg₀_sum : Summable g₀ := hdir0
  have hfin_in : ({z : ↑L_far | ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ≤ R_z}).Finite := by
    have htend := Metric.tendsto_nhds.mp hg₀_sum.tendsto_cofinite_zero (R_z ^ (-ν))
      (Real.rpow_pos_of_pos hR_z_pos _)
    have hfin_ge : ({z : ↑L_far | R_z ^ (-ν) ≤ dist (g₀ z) 0}).Finite := by
      simpa [Filter.mem_cofinite, not_lt] using htend
    have hfin_zero : ({z : ↑L_far | (z : Fin d → ℝ) = 0}).Finite :=
      Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ ↦ Subtype.ext (hz₁.trans hz₂.symm)
    refine (hfin_ge.union hfin_zero).subset fun z hz ↦ ?_
    by_cases hz0 : (z : Fin d → ℝ) = 0
    · exact Or.inr hz0
    · left
      have hx_pos : 0 < ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ :=
        norm_pos_iff.mpr fun h0 ↦ hz0 (congrArg WithLp.ofLp h0)
      have hgz : g₀ z = ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ (-ν) := by
        dsimp only [g₀]
        rw [ite_eq_right hz0, sub_zero, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp
      change R_z ^ (-ν) ≤ dist (g₀ z) 0
      rw [Real.dist_0_eq_abs, hgz, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      exact Real.rpow_le_rpow_of_nonpos hx_pos hz (by linarith)
  have hcont_z : ∀ z : ↑L_far, ContinuousOn (rieszKernelC (ν : ℂ) z.1) S := fun z ↦
    (differentiableOn_rieszKernelC (ν : ℂ) z.1).continuousOn.mono fun u hu ↦
      mem_farConeDomain_apply (hS_sub hu) z.2
  let C_in : ↑L_far → ℝ := fun z ↦
    max 0 (Classical.choose (hS_comp.exists_bound_of_continuousOn (hcont_z z)))
  have hC_in_spec : ∀ z : ↑L_far, ∀ u ∈ S, ‖rieszKernelC (ν : ℂ) z.1 u‖ ≤ C_in z :=
    fun z u hu ↦
      (Classical.choose_spec (hS_comp.exists_bound_of_continuousOn (hcont_z z)) u hu).trans
        (le_max_right 0 _)
  let B : ↑L_far → ℝ := fun z ↦
    if ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ≤ R_z then C_in z else (2 : ℝ) ^ ν * g₀ z
  refine ⟨B, ?_, fun z u hu ↦ ?_⟩
  · refine summable_of_finite_diff (f := fun z ↦
      if ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ≤ R_z then C_in z - (2 : ℝ) ^ ν * g₀ z else 0)
      (hfin_in.subset fun z hz ↦ ?_) ?_
    · simp only [Function.mem_support, ne_eq] at hz
      by_contra hnot; exact hz (ite_eq_right hnot)
    · refine (hg₀_sum.mul_left ((2 : ℝ) ^ ν)).congr fun z ↦ ?_
      dsimp only [B]; split_ifs <;> ring
  · dsimp only [B]
    split_ifs with hle
    · exact hC_in_spec z u hu
    · push Not at hle
      have hu_norm : ‖u‖ ≤ R_S := hu_le u hu
      have hre_u : ∑ i : Fin d, (u i).re ^ 2 ≤ (d : ℝ) * R_S ^ 2 := by
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (u i).re ^ 2) (R_S ^ 2)
          fun i _ ↦ by
            have hi : |(u i).re| ≤ R_S :=
              (Complex.abs_re_le_norm (u i)).trans ((norm_le_pi_norm u i).trans hu_norm)
            nlinarith [sq_abs (u i).re, abs_nonneg (u i).re]
      have him_u : ∑ i : Fin d, (u i).im ^ 2 ≤ (d : ℝ) * R_S ^ 2 := by
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (u i).im ^ 2) (R_S ^ 2)
          fun i _ ↦ by
            have hi : |(u i).im| ≤ R_S :=
              (Complex.abs_im_le_norm (u i)).trans ((norm_le_pi_norm u i).trans hu_norm)
            nlinarith [sq_abs (u i).im, abs_nonneg (u i).im]
      have hz_sq : ∑ i : Fin d, ((z : Fin d → ℝ) i) ^ 2 =
          ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hRz_sq : 10 * (d : ℝ) * R_S ^ 2 < ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ 2 := by
        have h1 : R_z ^ 2 < ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ 2 :=
          (sq_lt_sq₀ hR_z_pos.le (norm_nonneg _)).mpr hle
        have h2 : 10 * (d : ℝ) * R_S ^ 2 ≤ R_z ^ 2 := by
          dsimp [R_z]
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · simp
          · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_pos
            nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sq_nonneg R_S), hR_S_pos.le]
        linarith
      have hre_cone : (1 / 4 : ℝ) * ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ 2 ≤
          (Complex.euclidSq (ofRealPi z.1 - u)).re := by
        rw [Complex.re_euclidSq]
        have hpt : (3 / 4 : ℝ) * (∑ i : Fin d, ((z : Fin d → ℝ) i) ^ 2) -
            4 * (∑ i : Fin d, (u i).re ^ 2) ≤
            ∑ i : Fin d, ((ofRealPi z.1 - u) i).re ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [Pi.sub_apply, ofRealPi_apply, Complex.sub_re, Complex.ofReal_re]
          nlinarith [sq_nonneg ((z : Fin d → ℝ) i / 2 - 2 * (u i).re)]
        have him_eq : (∑ i : Fin d, ((ofRealPi z.1 - u) i).im ^ 2) =
            ∑ i : Fin d, (u i).im ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Pi.sub_apply]
        rw [hz_sq] at hpt; linarith
      have hznorm_pos : 0 < ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ := hR_z_pos.trans hle
      have hz0 : (z : Fin d → ℝ) ≠ 0 := fun h0 ↦ by
        rw [h0, WithLp.toLp_zero, norm_zero] at hznorm_pos; exact lt_irrefl 0 hznorm_pos
      have hre_pos : 0 < (Complex.euclidSq (ofRealPi z.1 - u)).re :=
        (by positivity : 0 < (1 / 4 : ℝ) * ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ 2).trans_le hre_cone
      have hnorm_ge : (1 / 4 : ℝ) * ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ 2 ≤
          ‖Complex.euclidSq (ofRealPi z.1 - u)‖ :=
        hre_cone.trans (Complex.re_le_norm _)
      have hzeta_ne : Complex.euclidSq (ofRealPi z.1 - u) ≠ 0 :=
        fun h0 ↦ hre_pos.ne' (by simp [h0])
      have hexp_cast : -(ν : ℂ) / 2 = ((-ν / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [rieszKernelC, hexp_cast, norm_cpow_ofReal_exp hzeta_ne]
      have hgz : g₀ z = ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ (-ν) := by
        dsimp only [g₀]
        rw [ite_eq_right hz0, sub_zero, Complex.norm_cpow_eq_rpow_re_of_pos hznorm_pos]; simp
      rw [hgz]
      calc ‖Complex.euclidSq (ofRealPi z.1 - u)‖ ^ (-ν / 2)
          ≤ ((1 / 4 : ℝ) * ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ 2) ^ (-ν / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge (by linarith)
        _ = (2 : ℝ) ^ ν * ‖WithLp.toLp 2 (z : Fin d → ℝ)‖ ^ (-ν) := by
            rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul hznorm_pos.le]
            congr 1
            · have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
              rw [h4, ← Real.rpow_mul zero_le_two]; congr 1; ring
            · congr 1; push_cast; ring

/-- **Near/Far-Field Decomposition of the Periodic Potential** (Definition 1.1 & Theorem 2.3
Eq. 251 & Eq. 286, `main.tex` lines 249–256 and 284–290): for $L = A\mathbb{Z}^n \times
\{0\}^{d-n}$ with $\det A \neq 0$, real $\nu > n$, compact $\Omega \subseteq \mathbb{R}^d$,
symmetric finite $L_{\mathrm{near}} \subseteq L$ ($-L_{\mathrm{near}} = L_{\mathrm{near}}$), and
$\mathrm{diam}_\infty(\Omega) < \rho$ with $\overline{B}_\infty(\bm r, \rho) \subseteq
D_{L_{\mathrm{far}}}$, the Dirichlet series `periodicPotentialDirichlet` is summable and splits into
the finite near-field sum plus `realZetaCorrectionIntegral`. -/
theorem periodicPotentialDirichlet_eq_near_add_realZetaCorrection {d n : ℕ} (hn_pos : 0 < n)
    (hn : n ≤ d) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    {L_near : Finset (Fin d → ℝ)} (hnear : (L_near : Set (Fin d → ℝ)) ⊆ bravaisLattice (d := d) A)
    (hsymm : ∀ z ∈ L_near, -z ∈ L_near) {ν : ℝ} (hν : (n : ℝ) < ν) (m : MultiIndex d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) {r : EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ} (hdiam : diamInf Ω < ρ)
    (hsub : closedBall (ofRealPi r.ofLp) ρ ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) :
    Summable (fun z : ↑(bravaisLattice (d := d) A) ↦ periodicPotentialSummand ν m Ω r z.1) ∧
      periodicPotentialDirichlet A ν m Ω r =
        (∑ z ∈ L_near, interactionSummand ν m Ω (r + WithLp.toLp 2 z)) +
          realZetaCorrectionIntegral
            (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))) ν m Ω r := by
  set L_far := bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))
  have hbrav_cnt : (bravaisLattice (d := d) A).Countable := by
    rw [bravaisLattice_def]; exact Set.countable_range _
  have : Countable ↑L_far := (hbrav_cnt.mono Set.sdiff_subset).to_subtype
  have hdiam_nn : 0 ≤ diamInf Ω := diamInf_nonneg' Ω
  have hρ_pos : 0 < ρ := hdiam_nn.trans_lt hdiam
  let δ : ℝ := (ρ - diamInf Ω) / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hdiff_le : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖(x - y).ofLp‖ ≤ diamInf Ω :=
    fun _ hx _ hy ↦ norm_sub_ofLp_le_diamInf hΩ hx hy
  let V : Set (Fin d → ℂ) := ball (ofRealPi r.ofLp) δ
  have hrV : ofRealPi r.ofLp ∈ V := mem_ball_self hδ_pos
  have hV_sub : ∀ u ∈ V, ∀ x ∈ Ω, ∀ y ∈ Ω,
      u + ofRealPi x.ofLp - ofRealPi y.ofLp ∈ closedBall (ofRealPi r.ofLp) ρ := by
    intro u hu x hx y hy
    rw [mem_closedBall, dist_eq_norm]
    have hsplit : u + ofRealPi x.ofLp - ofRealPi y.ofLp - ofRealPi r.ofLp =
        (u - ofRealPi r.ofLp) + ofRealPi (x - y).ofLp := by
      ext i; simp [ofRealPi_apply]; ring
    rw [hsplit]
    have hu1 : ‖u - ofRealPi r.ofLp‖ < δ := mem_ball_iff_norm.mp hu
    have hxy1 : ‖ofRealPi (x - y).ofLp‖ ≤ diamInf Ω := by
      rw [norm_ofRealPi]; exact hdiff_le x hx y hy
    have htri := norm_add_le (u - ofRealPi r.ofLp) (ofRealPi (x - y).ofLp)
    dsimp [δ] at hu1; linarith
  obtain ⟨B, hB_sum, hB_le⟩ := exists_summable_bound_rieszKernelC_far hn_pos hn hA
    Set.sdiff_subset hν (isCompact_closedBall (ofRealPi r.ofLp) ρ) hsub
  have hpt_deriv_le : ∀ z : ↑L_far, ∀ p ∈ Ω ×ˢ Ω,
      ‖partialDerivVec ℂ m (rieszKernelC (ν : ℂ) z.1) (ofRealPi (r + p.1 - p.2).ofLp)‖ ≤
        B z * (m.factorial : ℝ) * δ⁻¹ ^ m.degree := by
    intro z p hp
    let c_p : Fin d → ℂ := ofRealPi (r + p.1 - p.2).ofLp
    have hball_sub : closedBall c_p δ ⊆ ball (ofRealPi r.ofLp) (ρ - δ / 2) := by
      intro w hw
      rw [mem_ball, dist_eq_norm]
      have hw1 : ‖w - c_p‖ ≤ δ := mem_closedBall_iff_norm.mp hw
      have hcp : c_p - ofRealPi r.ofLp = ofRealPi (p.1 - p.2).ofLp := by
        ext i; simp [c_p, ofRealPi_apply]; ring
      have hw2 : ‖c_p - ofRealPi r.ofLp‖ ≤ diamInf Ω := by
        rw [hcp, norm_ofRealPi]; exact hdiff_le p.1 hp.1 p.2 hp.2
      have htri : ‖w - ofRealPi r.ofLp‖ ≤ ‖w - c_p‖ + ‖c_p - ofRealPi r.ofLp‖ := by
        simpa using norm_add_le (w - c_p) (c_p - ofRealPi r.ofLp)
      dsimp [δ] at hw1 ⊢; linarith
    have hopen_sub : ball (ofRealPi r.ofLp) (ρ - δ / 2) ⊆ closedBall (ofRealPi r.ofLp) ρ :=
      fun w hw ↦ mem_closedBall.mpr ((mem_ball.mp hw).le.trans (by linarith))
    exact norm_partialDerivVec_le_of_bound isOpen_ball
      ((differentiableOn_rieszKernelC (ν : ℂ) z.1).mono fun w hw ↦
        mem_farConeDomain_apply (hsub (hopen_sub hw)) z.2)
      hδ_pos hball_sub (fun w hw ↦ hB_le z w (hopen_sub hw)) m
  let F_far : ↑L_far → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z p ↦ partialDerivVec ℂ m (rieszKernelC (ν : ℂ) z.1) (ofRealPi (r + p.1 - p.2).ofLp)
  have hF_int : ∀ z : ↑L_far, Integrable (F_far z) (volume.restrict (Ω ×ˢ Ω)) := fun z ↦ by
    refine ContinuousOn.integrableOn_compact (hΩ.prod hΩ) ?_
    refine (differentiableOn_partialDerivVec'
      (Complex.isOpen_inComplexCone.preimage (continuous_const.sub continuous_id))
      (differentiableOn_rieszKernelC (ν : ℂ) z.1) m).continuousOn.comp ?_ ?_
    · exact ((continuous_ofRealPi d).comp ((PiLp.continuous_ofLp 2 _).comp
        ((continuous_const.add continuous_fst).sub continuous_snd))).continuousOn
    · intro p hp
      have hc := mem_farConeDomain_apply (hsub (hV_sub (ofRealPi r.ofLp) hrV p.1 hp.1 p.2 hp.2)) z.2
      change Complex.inComplexCone (ofRealPi z.1 - ofRealPi (r + p.1 - p.2).ofLp)
      convert hc using 2; ext i; simp [ofRealPi_apply]
  have hF_sum_norm : Summable (fun z : ↑L_far ↦ ∫ p in Ω ×ˢ Ω, ‖F_far z p‖) := by
    have hfin_μ : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Ω ×ˢ Ω) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top hΩ.measure_lt_top hΩ.measure_lt_top
    let C_vol : ℝ := (m.factorial : ℝ) * δ⁻¹ ^ m.degree * volume.real (Ω ×ˢ Ω)
    refine (hB_sum.mul_right C_vol).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun z ↦ ?_
    have hb : ‖∫ p in Ω ×ˢ Ω, ‖F_far z p‖‖ ≤
        (B z * (m.factorial : ℝ) * δ⁻¹ ^ m.degree) * volume.real (Ω ×ˢ Ω) :=
      norm_setIntegral_le_of_norm_le_const hfin_μ fun p hp ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt_deriv_le z p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hb
    exact hb.trans_eq (by dsimp [C_vol]; ring)
  have hfar_summand : ∀ z : ↑L_far,
      ((periodicPotentialSummand ν m Ω r z.1 : ℝ) : ℂ) = ∫ p in Ω ×ˢ Ω, F_far z p :=
    fun z ↦ periodicPotentialSummand_eq_integral_rieszKernelC ν m hΩ isOpen_ball hrV
      fun u hu x hx y hy ↦ mem_farConeDomain_apply (hsub (hV_sub u hu x hx y hy)) z.2
  have hfar_sum_real : Summable (fun z : ↑L_far ↦ periodicPotentialSummand ν m Ω r z.1) := by
    refine Summable.of_norm_bounded hF_sum_norm fun z ↦ ?_
    rw [← Complex.norm_real, hfar_summand z]
    exact norm_integral_le_integral_norm _
  have hall_sum : Summable (fun z : ↑(bravaisLattice (d := d) A) ↦
      periodicPotentialSummand ν m Ω r z.1) := by
    let g_p : (Fin d → ℝ) → ℝ := periodicPotentialSummand ν m Ω r
    let ι : ↑L_far → ↑(bravaisLattice (d := d) A) := fun z ↦ ⟨z.1, z.2.1⟩
    have hι : Function.Injective ι :=
      fun z₁ z₂ h ↦ Subtype.ext (congrArg (Subtype.val : ↑(bravaisLattice (d := d) A) → _) h)
    let f₂ : ↑(bravaisLattice (d := d) A) → ℝ :=
      fun w ↦ if w.1 ∈ (L_near : Set (Fin d → ℝ)) then 0 else g_p w.1
    have hf₂_comp : f₂ ∘ ι = fun z : ↑L_far ↦ g_p z.1 := funext fun z ↦ ite_eq_right z.2.2
    have hf₂_sum : Summable f₂ := (hι.summable_iff fun w hw ↦ by
      by_cases hmem : w.1 ∈ (L_near : Set (Fin d → ℝ))
      · exact ite_eq_left hmem
      · exact False.elim (hw ⟨⟨w.1, w.2, hmem⟩, rfl⟩)).mp (hf₂_comp ▸ hfar_sum_real)
    have hfin_near : ({w : ↑(bravaisLattice (d := d) A) |
        w.1 ∈ (L_near : Set (Fin d → ℝ))}).Finite :=
      (Finset.finite_toSet L_near).preimage Subtype.val_injective.injOn
    refine summable_of_finite_diff
      (f := fun w : ↑(bravaisLattice (d := d) A) ↦
        if w.1 ∈ (L_near : Set (Fin d → ℝ)) then g_p w.1 else 0)
      (hfin_near.subset fun w hw ↦ by
        simp only [Function.mem_support, ne_eq] at hw
        by_contra hnot; exact hw (ite_eq_right hnot))
      (hf₂_sum.congr fun w ↦ by dsimp only [f₂]; split_ifs <;> ring)
  refine ⟨hall_sum, ?_⟩
  have hsep : ∀ p ∈ Ω ×ˢ Ω, (r + p.1 - p.2).ofLp ∉ L_far := fun p hp hmem ↦ by
    have hmem_cb : ofRealPi (r + p.1 - p.2).ofLp ∈ closedBall (ofRealPi r.ofLp) ρ := by
      have h1 := hV_sub (ofRealPi r.ofLp) hrV p.1 hp.1 p.2 hp.2
      convert h1 using 1; ext i; simp [ofRealPi_apply]
    have hc := mem_farConeDomain_apply (hsub hmem_cb) hmem
    rw [show ofRealPi (r + p.1 - p.2).ofLp - ofRealPi (r + p.1 - p.2).ofLp = 0 by simp] at hc
    exact Complex.not_inComplexCone_zero hc
  have hfar_eq_corr : (∑' z : ↑L_far, periodicPotentialSummand ν m Ω r z.1) =
      realZetaCorrectionIntegral L_far ν m Ω r := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, tsum_congr hfar_summand,
      integral_tsum_of_summable_integral_norm hF_int hF_sum_norm,
      ofReal_realZetaCorrectionIntegral_eq hn_pos hn hA hnear zero_lt_one hν m hΩ hsep,
      zetaCorrectionIntegral_def]
    refine setIntegral_congr_fun (hΩ.prod hΩ).isClosed.measurableSet fun p hp ↦ ?_
    let c_p : Fin d → ℂ := ofRealPi (r + p.1 - p.2).ofLp
    have hball_sub : ball c_p δ ⊆ closedBall (ofRealPi r.ofLp) ρ := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have hw1 : ‖w - c_p‖ < δ := mem_ball_iff_norm.mp hw
      have hcp : c_p - ofRealPi r.ofLp = ofRealPi (p.1 - p.2).ofLp := by
        ext i; simp [c_p, ofRealPi_apply]; ring
      have hw2 : ‖c_p - ofRealPi r.ofLp‖ ≤ diamInf Ω := by
        rw [hcp, norm_ofRealPi]; exact hdiff_le p.1 hp.1 p.2 hp.2
      have htri : ‖w - ofRealPi r.ofLp‖ ≤ ‖w - c_p‖ + ‖c_p - ofRealPi r.ofLp‖ := by
        simpa using norm_add_le (w - c_p) (c_p - ofRealPi r.ofLp)
      dsimp [δ] at hw1 ⊢; linarith
    have hts := Complex.hasSum_partialDerivVec_tsum hδ_pos
      (fun z ↦ (differentiableOn_rieszKernelC (ν : ℂ) z.1).mono fun w hw ↦
        mem_farConeDomain_apply (hsub (hball_sub hw)) z.2)
      hB_sum (fun z w hw ↦ hB_le z w (hball_sub hw)) m
    rw [hts.tsum_eq]
    have hp1 : ∀ j : ℕ, (ν : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j hj ↦ by
      have hre := congrArg Complex.re hj; simp at hre; linarith
    have hp2 : n = d ∨ ∀ j : ℕ, (ν : ℂ) - (n : ℂ) + 2 * (j : ℂ) ≠ 0 := by
      right; intro j hj; have hre := congrArg Complex.re hj; simp at hre; linarith
    have hS_riesz_an : AnalyticAt ℂ (fun w ↦ ∑' z : ↑L_far, rieszKernelC (ν : ℂ) z.1 w) c_p :=
      (Complex.differentiableOn_tsum_of_summable_norm_pi isOpen_ball
        (fun (z : ↑L_far) ↦ (differentiableOn_rieszKernelC (ν : ℂ) z.1).mono fun w hw ↦
          mem_farConeDomain_apply (hsub (hball_sub hw)) z.2)
        (fun u₀ hu₀ ↦ by
          obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_ball u₀ hu₀
          exact ⟨ε / 2, half_pos hε, B,
            (closedBall_subset_ball (half_lt_self hε)).trans hε_sub, hB_sum,
            fun z w hw ↦ hB_le z w (hball_sub ((closedBall_subset_ball (half_lt_self hε)).trans
              hε_sub hw))⟩)).analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds
        (mem_ball_self hδ_pos))
    have hcrand_diff := differentiableOn_crandallZeta hn hA L_near zero_lt_one hp1 hp2
    have hcrand_an : AnalyticAt ℂ (crandallZeta hn A L_near 1 (ν : ℂ)) c_p :=
      hcrand_diff.analyticAt_of_finiteDimensional
        ((isOpen_farConeDomain hn hA Set.sdiff_subset).mem_nhds
          (hsub (hball_sub (mem_ball_self hδ_pos))))
    have hreal_agree : ∀ᶠ y : Fin d → ℝ in 𝓝 (r + p.1 - p.2).ofLp,
        (∑' z : ↑L_far, rieszKernelC (ν : ℂ) z.1 (ofRealPi y)) =
          cplxEmbed ℝ (realSetZeta L_far ν y) ∧
        crandallZeta hn A L_near 1 (ν : ℂ) (ofRealPi y) =
          cplxEmbed ℝ (realSetZeta L_far ν y) := by
      have hopen_pre : IsOpen (ofRealPi ⁻¹' ball c_p δ) :=
        isOpen_ball.preimage (continuous_ofRealPi d)
      filter_upwards [hopen_pre.mem_nhds (mem_ball_self hδ_pos)] with y hy
      have hy_cone : ofRealPi y ∈ farConeDomain L_far := hsub (hball_sub hy)
      have hy_not : y ∉ L_far := fun hyL ↦ by
        have hc := mem_farConeDomain_apply hy_cone hyL
        rw [show ofRealPi y - ofRealPi y = 0 by simp] at hc
        exact Complex.not_inComplexCone_zero hc
      rw [show cplxEmbed ℝ (realSetZeta L_far ν y) = (realSetZeta L_far ν y : ℂ) by
        simp [cplxEmbed_apply], ofReal_realSetZeta_eq_setZeta]
      refine ⟨?_, crandallZeta_ofRealPi_eq_setZeta hn_pos hn hA hnear zero_lt_one
        (by simpa using hν) hy_not⟩
      rw [setZeta_of_notMem (ν : ℂ) hy_not]
      refine tsum_congr fun z ↦ ?_
      have hzy : y ≠ z.1 := fun heq ↦ hy_not (heq ▸ z.2)
      have heq1 := ofReal_norm_sub_rpow_eq_rieszKernelC ν (x := WithLp.toLp 2 y) hzy
      rw [← heq1, Complex.ofReal_cpow (norm_nonneg _), Complex.ofReal_neg]
      congr 2
      exact norm_sub_rev (WithLp.toLp 2 y) (WithLp.toLp 2 z.1)
    rw [partialDerivVec_eq_ofReal hS_riesz_an (hreal_agree.mono fun _ h ↦ h.1) m,
      partialDerivVec_eq_ofReal hcrand_an (hreal_agree.mono fun _ h ↦ h.2) m]
  let g_p : (Fin d → ℝ) → ℝ := periodicPotentialSummand ν m Ω r
  have hunion : (L_near : Set (Fin d → ℝ)) ∪ L_far = bravaisLattice (d := d) A :=
    Set.union_sdiff_cancel hnear
  have hs1 : Summable (g_p ∘ Subtype.val : ↑(L_near : Set (Fin d → ℝ)) → ℝ) :=
    (Finset.finite_toSet L_near).summable g_p
  have hs2 : Summable (g_p ∘ Subtype.val : ↑L_far → ℝ) := hfar_sum_real
  have hu := Summable.tsum_union_of_disjoint (f := g_p) disjoint_sdiff_self_right hs1 hs2
  have hfin_eq : (∑' z : ↑(L_near : Set (Fin d → ℝ)), g_p z.1) = ∑ z ∈ L_near, g_p z := by
    let e_fin : ↥L_near ≃ ↑(L_near : Set (Fin d → ℝ)) :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_coe.mpr x.2⟩, fun x ↦ ⟨x.1, Finset.mem_coe.mp x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e_fin.tsum_eq, tsum_fintype]
    exact Finset.sum_coe_sort L_near g_p
  rw [periodicPotentialDirichlet_def]
  change (∑' z : ↑(bravaisLattice (d := d) A), g_p z.1) = _
  rw [← (setEqEquiv' hunion).tsum_eq (fun z ↦ g_p z.1)]
  change (∑' z : ↑((L_near : Set (Fin d → ℝ)) ∪ L_far), g_p z.1) = _
  rw [hu, hfin_eq, hfar_eq_corr]
  congr 1
  dsimp only [g_p]
  simp_rw [periodicPotentialSummand_eq_interactionSummand_sub]
  exact Finset.sum_bij (fun z _ ↦ -z) (fun z hz ↦ hsymm z hz)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun z hz ↦ ⟨-z, hsymm z hz, neg_neg z⟩) fun _ _ ↦ rfl

/-! ### 3. Theorem 2.3 (`thm:sem`): Zeta Expansion and Complex-Cone Polydisc Counterexample -/

/-- **Euclidean Separation Sufficient Condition for Complex-Cone Inclusion**: if $0 \le \rho$ and
every $\bm z \in L_{\mathrm{far}}$ satisfies $2\sqrt{d}\,\rho < \|\bm z - \bm r\|_2$, then the
closed polydisc $\overline{B}_\infty(\bm r, \rho)$ lies inside $D_{L_{\mathrm{far}}}$. -/
theorem closedBall_subset_farConeDomain_of_euclid_sep {d : ℕ} {L_far : Set (Fin d → ℝ)}
    {r : Fin d → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsep : ∀ z ∈ L_far, 2 * Real.sqrt d * ρ < ‖WithLp.toLp 2 (z - r)‖) :
    closedBall (ofRealPi r) ρ ⊆ farConeDomain L_far := by
  intro u hu
  rw [mem_farConeDomain_iff_norm]
  intro z hz
  have hu_norm : ‖u - ofRealPi r‖ ≤ ρ := mem_closedBall_iff_norm.mp hu
  have him_le : ‖WithLp.toLp 2 (fun i ↦ (u i).im)‖ ≤ Real.sqrt d * ρ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hsum : (∑ i : Fin d, ‖(WithLp.toLp 2 fun j ↦ (u j).im).ofLp i‖ ^ 2) =
        ∑ i : Fin d, (u i).im ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsum]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (u i).im ^ 2) (ρ ^ 2) fun i _ ↦ by
      have hi : |(u i).im| ≤ ρ := by
        have h1 : |(u i - (r i : ℂ)).im| ≤ ‖(u - ofRealPi r) i‖ := Complex.abs_im_le_norm _
        simpa using h1.trans ((norm_le_pi_norm (u - ofRealPi r) i).trans hu_norm)
      nlinarith [sq_abs (u i).im, abs_nonneg (u i).im]
  have hre_le : ‖WithLp.toLp 2 (fun i ↦ (u i).re - r i)‖ ≤ Real.sqrt d * ρ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hsum : (∑ i : Fin d, ‖(WithLp.toLp 2 fun j ↦ (u j).re - r j).ofLp i‖ ^ 2) =
        ∑ i : Fin d, ((u i).re - r i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsum]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ ((u i).re - r i) ^ 2) (ρ ^ 2)
      fun i _ ↦ by
        have hi : |(u i).re - r i| ≤ ρ := by
          have h1 : |(u i - (r i : ℂ)).re| ≤ ‖(u - ofRealPi r) i‖ := Complex.abs_re_le_norm _
          simpa using h1.trans ((norm_le_pi_norm (u - ofRealPi r) i).trans hu_norm)
        nlinarith [sq_abs ((u i).re - r i), abs_nonneg ((u i).re - r i)]
  have htri : ‖WithLp.toLp 2 (z - r)‖ - ‖WithLp.toLp 2 (fun i ↦ (u i).re - r i)‖ ≤
      ‖WithLp.toLp 2 (fun i ↦ (u i).re - z i)‖ := by
    have heq : WithLp.toLp 2 (fun i ↦ (u i).re - z i) =
        WithLp.toLp 2 (fun i ↦ (u i).re - r i) - WithLp.toLp 2 (z - r) := by
      apply (WithLp.ofLp_injective 2); ext i
      change (u i).re - z i = ((u i).re - r i) - (z i - r i); ring
    rw [heq, norm_sub_rev]
    exact norm_sub_norm_le _ _
  linarith [hsep z hz]

/-- **Erratum 1a Counterexample (`thm:sem`, lines 247 & 291)**: in $d = n = 2$ with $L =
\mathbb{Z}^2$, $L_{\mathrm{near}} = \{\bm 0\}$, $L_{\mathrm{far}} = \mathbb{Z}^2 \setminus
\{\bm 0\}$, and $\Omega = [-3/8, 3/8]^2$, real $\ell^\infty$ separation holds ($\|\bm w\|_\infty
\ge 1/4 > 0$ for all $\bm w \in L_{\mathrm{far}} + 2\Omega$), yet $\bm u = (1/4, \frac{3}{4} i)
\in \overline{B}_\infty(\bm 0, \mathrm{diam}_\infty(\Omega))$ violates $\bm u \in
D_{L_{\mathrm{far}}}$ because $(\bm e_1 - \bm u)^2 = (3/4)^2 - (3/4)^2 = 0$. -/
theorem farConeDomain_polydisc_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := closedCuboid ![3 / 4, 3 / 4]
    let L_far : Set (Fin 2 → ℝ) :=
      bravaisLattice (d := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) \ ({0} : Set (Fin 2 → ℝ))
    let u : Fin 2 → ℂ := ![(1 / 4 : ℂ), (3 / 4 : ℂ) * Complex.I]
    (∀ z ∈ L_far, ∀ y₁ ∈ Ω, ∀ y₂ ∈ Ω, (1 / 4 : ℝ) ≤ ‖z + y₁.ofLp + y₂.ofLp‖) ∧
      u ∈ closedBall (ofRealPi 0) (diamInf Ω) ∧
      u ∉ farConeDomain L_far := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz y₁ hy₁ y₂ hy₂
    rw [Set.mem_sdiff, bravaisLattice_def] at hz
    rw [closedCuboid_def] at hy₁ hy₂
    rcases hz with ⟨⟨m, rfl⟩, hne0⟩
    have hm_ne : m ≠ 0 := fun hm0 ↦ hne0 (by ext i; simp [hm0, bravaisVec_def, embedPar_def])
    have hex : ∃ i : Fin 2, m i ≠ 0 := by
      by_contra! hall; exact hm_ne (funext hall)
    rcases hex with ⟨i, hmi⟩
    have hmi_abs : (1 : ℝ) ≤ |(m i : ℝ)| := by
      have : 1 ≤ |m i| := Int.one_le_abs hmi
      exact_mod_cast this
    have hc_eq : (![3 / 4, 3 / 4] : Fin 2 → ℝ) i = 3 / 4 := by fin_cases i <;> rfl
    have hy1_i : |y₁.ofLp i| ≤ 3 / 8 := by
      have h := hy₁ i; rw [Set.mem_Icc, hc_eq] at h
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hy2_i : |y₂.ofLp i| ≤ 3 / 8 := by
      have h := hy₂ i; rw [Set.mem_Icc, hc_eq] at h
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hvec_i : bravaisVec (d := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) m i = (m i : ℝ) := by
      simp [bravaisVec_def, embedPar_def, i.2]
    let w_sum : Fin 2 → ℝ := bravaisVec (d := 2) 1 m + y₁.ofLp + y₂.ofLp
    have hcoord : (1 / 4 : ℝ) ≤ |w_sum i| := by
      dsimp only [w_sum]
      simp only [Pi.add_apply, hvec_i]
      have htri := abs_sub_abs_le_abs_sub (m i : ℝ) (-(y₁.ofLp i + y₂.ofLp i))
      rw [sub_neg_eq_add, abs_neg, ← add_assoc] at htri
      have hsum_y : |y₁.ofLp i + y₂.ofLp i| ≤ 3 / 4 :=
        (abs_add_le _ _).trans (by linarith)
      linarith
    have hn := norm_le_pi_norm w_sum i
    rw [Real.norm_eq_abs] at hn
    exact hcoord.trans hn
  · have hdiam_ge : (3 / 4 : ℝ) ≤ diamInf (closedCuboid ![3 / 4, 3 / 4]) := by
      let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 8, 0]
      let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 8, 0]
      have hp₁ : p₁ ∈ closedCuboid ![3 / 4, 3 / 4] := by
        rw [closedCuboid_def]; intro i; fin_cases i <;> simp [p₁, Set.mem_Icc] <;> norm_num
      have hp₂ : p₂ ∈ closedCuboid ![3 / 4, 3 / 4] := by
        rw [closedCuboid_def]; intro i; fin_cases i <;> simp [p₂, Set.mem_Icc] <;> norm_num
      have hd0 : (3 / 4 : ℝ) ≤ ‖(p₁ - p₂).ofLp‖ := by
        have h0 := norm_le_pi_norm (p₁ - p₂).ofLp 0
        have heq : ‖(p₁ - p₂).ofLp 0‖ = (3 / 4 : ℝ) := by
          change ‖(3 / 8 : ℝ) - (-3 / 8 : ℝ)‖ = 3 / 4
          rw [Real.norm_eq_abs]; norm_num
        rwa [← heq]
      exact hd0.trans (norm_sub_ofLp_le_diamInf (isCompact_closedCuboid ![3 / 4, 3 / 4]) hp₁ hp₂)
    rw [mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)).mpr ?_ |>.trans hdiam_ge
    intro i; fin_cases i
    · simp; norm_num
    · simp [Complex.norm_I]
  · intro hu_cone
    have he1_mem : (![1, 0] : Fin 2 → ℝ) ∈
        bravaisLattice (d := 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) \ ({0} : Set (Fin 2 → ℝ)) := by
      rw [Set.mem_sdiff, bravaisLattice_def]
      refine ⟨⟨![1, 0], ?_⟩, ?_⟩
      · ext i; fin_cases i <;> simp [bravaisVec_def, embedPar_def]
      · intro h0
        have h10 : (![1, 0] : Fin 2 → ℝ) 0 = 0 := congr_fun h0 0
        norm_num at h10
    have hc := Complex.inComplexCone_iff_re_euclidSq_pos.mp
      (mem_farConeDomain_apply hu_cone he1_mem)
    rw [Complex.re_euclidSq, Fin.sum_univ_two, Fin.sum_univ_two] at hc
    simp only [Pi.sub_apply, ofRealPi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im] at hc
    norm_num at hc

/-- **Theorem 2.3 (Zeta Expansion for General Compact Domains $\Omega$)** (`thm:sem`, `main.tex`
lines 259–269 & 291–295): if $\mathrm{diam}_\infty(\Omega) < \rho$ and $\overline{B}_\infty(\bm r,
\rho) \subseteq D_{L_{\mathrm{far}}}$, then the Taylor-moment series
$\sum_{\bm\alpha \ge \bm 0} \frac{\mathcal{I}_{\bm\alpha}(\Omega)}{\bm\alpha!} \partial^{\bm m +
\bm\alpha} Z_{L_{\mathrm{far}}, \nu}(\bm r)$ is unconditionally summable and equals
`zetaCorrectionIntegral`. -/
theorem zetaCorrectionIntegral_eq_tsum_shapeMoment {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (m : MultiIndex d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {r : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hdiam : diamInf Ω < ρ)
    (hsub : closedBall (ofRealPi r.ofLp) ρ ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) :
    Summable (fun α : MultiIndex d ↦
        ((shapeMomentIntegral α Ω : ℂ) / (α.factorial : ℂ)) *
          partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp)) ∧
      zetaCorrectionIntegral hn A L_near lam ν m Ω r =
        ∑' α : MultiIndex d,
          ((shapeMomentIntegral α Ω : ℂ) / (α.factorial : ℂ)) *
            partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp) := by
  set L_far := bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))
  set U := farConeDomain L_far
  have hU_open : IsOpen U := isOpen_farConeDomain hn hA Set.sdiff_subset
  have hZ_diff : DifferentiableOn ℂ (crandallZeta hn A L_near lam ν) U :=
    differentiableOn_crandallZeta hn hA L_near hlam hν hν_dual
  let F : (Fin d → ℂ) → ℂ := partialDerivVec ℂ m (crandallZeta hn A L_near lam ν)
  have hF_diff : DifferentiableOn ℂ F U := differentiableOn_partialDerivVec' hU_open hZ_diff m
  let c₀ : Fin d → ℂ := ofRealPi r.ofLp
  have hdiam_nn : 0 ≤ diamInf Ω := diamInf_nonneg' Ω
  let r₁ : ℝ := (diamInf Ω + ρ) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hdiam_lt_r₁ : diamInf Ω < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_ρ : r₁ < ρ := by dsimp [r₁]; linarith
  have hsub_r₁ : (Set.univ.pi fun j : Fin d ↦ closedBall (c₀ j) r₁) ⊆ U := by
    rw [← closedBall_pi c₀ hr₁_pos.le]
    exact (closedBall_subset_closedBall hr₁_lt_ρ.le).trans hsub
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall c₀ r₁).exists_bound_of_continuousOn
    (hF_diff.continuousOn.mono ((closedBall_subset_closedBall hr₁_lt_ρ.le).trans hsub))
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hcoeff_le : ∀ α : MultiIndex d,
      ‖Complex.holomorphicTaylorCoeff F c₀ α‖ ≤ M * r₁⁻¹ ^ α.degree := fun α ↦ by
    have hc := Complex.norm_holomorphicTaylorCoeff_le hU_open hF_diff (R := fun _ ↦ r₁)
      (fun _ ↦ hr₁_pos) hsub_r₁ (fun ζ hζ ↦ by
        have hζ_cb : ζ ∈ closedBall c₀ r₁ := by
          rw [closedBall_pi c₀ hr₁_pos.le]
          exact fun j hj ↦ sphere_subset_closedBall (hζ j hj)
        exact (hM₀ ζ hζ_cb).trans (le_max_right 0 M₀)) α
    simpa [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum] using hc
  have hdiff_le : ∀ p ∈ Ω ×ˢ Ω, ‖(p.1 - p.2).ofLp‖ ≤ diamInf Ω :=
    fun _ hp ↦ norm_sub_ofLp_le_diamInf hΩ hp.1 hp.2
  have hc₀_mem : c₀ ∈ U := hsub_r₁ fun _ _ ↦ mem_closedBall_self hr₁_pos.le
  have hF_an : AnalyticAt ℂ F c₀ :=
    hF_diff.analyticAt_of_finiteDimensional (hU_open.mem_nhds hc₀_mem)
  have hcoeff_eq : ∀ α : MultiIndex d,
      Complex.holomorphicTaylorCoeff F c₀ α =
        ((α.factorial : ℂ)⁻¹) *
          partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) c₀ := fun α ↦ by
    have h1 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hF_an α
    have h2 : partialDerivVec ℂ α F c₀ =
        partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) c₀ :=
      partialDerivVec_add_index hU_open hZ_diff m α hc₀_mem
    have hfac_ne : (α.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.factorial_pos.ne'
    rw [smul_eq_mul, h2] at h1
    exact (eq_inv_mul_iff_mul_eq₀ hfac_ne).mpr h1.symm
  let q₀ : ℝ := diamInf Ω / r₁
  have hq₀_nn : 0 ≤ q₀ := div_nonneg hdiam_nn hr₁_pos.le
  have hq₀_lt1 : q₀ < 1 := (div_lt_one hr₁_pos).mpr hdiam_lt_r₁
  have hgeom_sum : Summable (fun α : MultiIndex d ↦ ∏ _i : Fin d, q₀ ^ α _i) :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hq₀_nn]; exact hq₀_lt1).summable
  let term_int : MultiIndex d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun α p ↦ (∏ j : Fin d, ((p.1.ofLp j - p.2.ofLp j : ℝ) : ℂ) ^ α j) *
      Complex.holomorphicTaylorCoeff F c₀ α
  have hterm_pt_le : ∀ α : MultiIndex d, ∀ p ∈ Ω ×ˢ Ω,
      ‖term_int α p‖ ≤ M * ∏ j : Fin d, q₀ ^ α j := fun α p hp ↦ by
    dsimp only [term_int]
    rw [norm_mul, norm_prod]
    have hmon_le : (∏ j : Fin d, ‖((p.1.ofLp j - p.2.ofLp j : ℝ) : ℂ) ^ α j‖) ≤
        (diamInf Ω) ^ α.degree := by
      rw [MultiIndex.degree_def, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hcoord_le : |p.1.ofLp j - p.2.ofLp j| ≤ diamInf Ω := by
        have hn := norm_le_pi_norm (p.1 - p.2).ofLp j
        change ‖p.1.ofLp j - p.2.ofLp j‖ ≤ ‖(p.1 - p.2).ofLp‖ at hn
        rw [Real.norm_eq_abs] at hn
        exact hn.trans (hdiff_le p hp)
      exact pow_le_pow_left₀ (abs_nonneg _) hcoord_le _
    calc (∏ j : Fin d, ‖((p.1.ofLp j - p.2.ofLp j : ℝ) : ℂ) ^ α j‖) *
          ‖Complex.holomorphicTaylorCoeff F c₀ α‖
        ≤ (diamInf Ω) ^ α.degree * (M * r₁⁻¹ ^ α.degree) :=
          mul_le_mul hmon_le (hcoeff_le α) (norm_nonneg _) (pow_nonneg hdiam_nn _)
      _ = M * (q₀ ^ α.degree) := by dsimp [q₀]; rw [div_eq_mul_inv, mul_pow]; ring
      _ = M * ∏ j : Fin d, q₀ ^ α j := by rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]
  have hterm_int_on : ∀ α : MultiIndex d,
      Integrable (term_int α) (volume.restrict (Ω ×ˢ Ω)) := fun α ↦ by
    refine ContinuousOn.integrableOn_compact (hΩ.prod hΩ) ?_
    dsimp only [term_int]
    refine (continuous_finset_prod' Finset.univ fun j _ ↦ ?_).continuousOn.mul continuousOn_const
    exact Complex.continuous_ofReal.comp
      (((PiLp.continuous_ofLp 2 _).comp continuous_fst |> (continuous_apply j).comp).sub
        ((PiLp.continuous_ofLp 2 _).comp continuous_snd |> (continuous_apply j).comp)) |>.pow
          (α j)
  have hfin_μ : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Ω ×ˢ Ω) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hΩ.measure_lt_top hΩ.measure_lt_top
  have hterm_sum_norm :
      Summable (fun α : MultiIndex d ↦ ∫ p in Ω ×ˢ Ω, ‖term_int α p‖) := by
    refine (hgeom_sum.mul_left (M * volume.real (Ω ×ˢ Ω))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun α ↦ ?_
    have hb : ‖∫ p in Ω ×ˢ Ω, ‖term_int α p‖‖ ≤
        (M * ∏ j : Fin d, q₀ ^ α j) * volume.real (Ω ×ˢ Ω) :=
      norm_setIntegral_le_of_norm_le_const hfin_μ fun p hp ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hterm_pt_le α p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), mul_right_comm] at hb
    exact hb
  have hint_eval : ∀ α : MultiIndex d,
      (∫ p in Ω ×ˢ Ω, term_int α p) =
        ((shapeMomentIntegral α Ω : ℂ) / (α.factorial : ℂ)) *
          partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) c₀ := fun α ↦ by
    dsimp only [term_int]
    rw [integral_mul_const, hcoeff_eq α]
    have hcast_mom : (∫ p in Ω ×ˢ Ω, ∏ j : Fin d, ((p.1.ofLp j - p.2.ofLp j : ℝ) : ℂ) ^ α j) =
        (shapeMomentIntegral α Ω : ℂ) := by
      rw [shapeMomentIntegral_def]
      have hc := Complex.ofRealLI.integral_comp_comm
        (μ := volume.restrict (Ω ×ˢ Ω))
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∏ j : Fin d, (p.1.ofLp j - p.2.ofLp j) ^ α j)
      refine hc.symm.trans ?_ |> Eq.symm
      refine setIntegral_congr_fun (hΩ.prod hΩ).isClosed.measurableSet fun p _ ↦ ?_
      change (((∏ j : Fin d, (p.1.ofLp j - p.2.ofLp j) ^ α j : ℝ) : ℂ)) = _
      push_cast; rfl
    rw [hcast_mom]; ring
  have hseries_sum : Summable (fun α : MultiIndex d ↦
      ((shapeMomentIntegral α Ω : ℂ) / (α.factorial : ℂ)) *
        partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) c₀) := by
    refine Summable.of_norm_bounded hterm_sum_norm fun α ↦ ?_
    rw [← hint_eval α]
    exact norm_integral_le_integral_norm _
  refine ⟨hseries_sum, ?_⟩
  rw [zetaCorrectionIntegral_def]
  have hpt_taylor : ∀ p ∈ Ω ×ˢ Ω,
      F (ofRealPi (r + p.1 - p.2).ofLp) = ∑' α : MultiIndex d, term_int α p := fun p hp ↦ by
    have hp_ball : ofRealPi (r + p.1 - p.2).ofLp ∈
        Set.univ.pi (fun j : Fin d ↦ ball (c₀ j) r₁) := by
      rw [← ball_pi c₀ hr₁_pos, mem_ball, dist_eq_norm]
      have hsub_c : ofRealPi (r + p.1 - p.2).ofLp - c₀ = ofRealPi (p.1 - p.2).ofLp := by
        ext j; simp [c₀, ofRealPi_apply]; ring
      rw [hsub_c, norm_ofRealPi]
      exact (hdiff_le p hp).trans_lt hdiam_lt_r₁
    have hts := Complex.hasSum_holomorphicTaylorCoeff hU_open hF_diff (fun _ ↦ hr₁_pos)
      hsub_r₁ hp_ball
    rw [← hts.tsum_eq]
    refine tsum_congr fun α ↦ ?_
    dsimp only [term_int]
    rw [smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    simp [c₀, ofRealPi_apply]; ring
  change (∫ p in Ω ×ˢ Ω, F (ofRealPi (r + p.1 - p.2).ofLp)) = _
  rw [setIntegral_congr_fun (hΩ.prod hΩ).isClosed.measurableSet hpt_taylor,
    ← integral_tsum_of_summable_integral_norm hterm_int_on hterm_sum_norm]
  exact tsum_congr hint_eval

end Papers.arxiv_2509_26274

end

