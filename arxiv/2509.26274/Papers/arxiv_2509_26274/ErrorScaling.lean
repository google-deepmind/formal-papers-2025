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

public import Papers.arxiv_2509_26274.ZetaExpansion

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PiBall
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Cuboid Zeta Expansions, Exponential Truncation Error Scaling, and Non-Vacuity

Formalization under standard Lean axioms of the coordinatewise reflection-symmetric and cuboid
specializations of Theorem 2.3 (`thm:sem`), the exponential truncation error scaling of
Corollary 2.5 (`cor:error`), the formal counterexample for Erratum 2 (zero-centered vs
$\bm r$-centered Cauchy polydisc in Corollary 2.5), and the unified 3D thin-film micromagnetic
non-vacuity theorem from Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, and Filipp N.
Rybakov, *Zeta expansion for long-range interactions under periodic boundary conditions with
applications to micromagnetics* (`arXiv:2509.26274v3`).

## Main declarations

- **Reflection-symmetric and cuboid zeta expansions (`thm:sem`, lines 270–281)**:
  `zetaCorrectionIntegral_coordReflectSymm_eq_tsum`,
  `zetaCorrectionIntegral_closedCuboid_eq_tsum`,
  `zetaCorrectionIntegral_openCuboid_eq_closedCuboid`,
  `zetaCorrectionIntegral_openCuboid_eq_tsum`,
  `periodicPotentialDirichlet_eq_near_add_zetaExpansion`.
- **Truncation remainder and exponential error scaling (`cor:error`)**:
  `multiIndexLeFinset`, `zetaExpansionRemainder`, `zetaCorrectionIntegral_eq_sum_add_remainder`,
  `norm_zetaExpansionRemainder_le_of_bddAbove`, `norm_zetaExpansionRemainder_le`,
  `norm_zetaExpansionRemainder_zero_le`.
- **Erratum 2 counterexample and 3D micromagnetic joint non-vacuity**:
  `zetaExpansionRemainder_zero_center_counterexample`, `joint_nonvacuity_cuboid_zeta_expansion`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix Pointwise Real

namespace Papers.arxiv_2509_26274

/-! ### 1. Coordinatewise Reflection-Symmetric and Cuboid Zeta Expansions (`thm:sem`) -/

private lemma differentiableOn_partialDerivVec_local {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) (α : MultiIndex d) :
    DifferentiableOn ℂ (partialDerivVec ℂ α g) U := by
  refine ((Complex.differentiableOn_holomorphicTaylorCoeff hU hg α).const_smul
    (α.factorial : ℂ)).congr fun u hu ↦ ?_
  exact partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff
    (hg.analyticAt_of_finiteDimensional (hU.mem_nhds hu)) α

private lemma openCuboid_ae_eq_closedCuboid_local {d : ℕ} (c : Fin d → ℝ) :
    (openCuboid c : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] closedCuboid c := by
  have hpi : (Set.univ.pi fun i : Fin d ↦ Set.Ioo (-c i / 2) (c i / 2)) =ᵐ[volume]
      Set.univ.pi fun i : Fin d ↦ Set.Icc (-c i / 2) (c i / 2) := by
    rw [MeasureTheory.volume_pi]; exact Measure.pi_Ioo_ae_eq_pi_Icc
  have ho : openCuboid c = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun i ↦ Set.Ioo (-c i / 2) (c i / 2)) := by
    ext r; simp [openCuboid_def]
  have hc : closedCuboid c = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun i ↦ Set.Icc (-c i / 2) (c i / 2)) := by
    ext r
    simp only [closedCuboid_def, mem_ofPred_eq, mem_preimage, MeasurableEquiv.coe_toLp_symm,
      mem_univ_pi]
  rw [ho, hc]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).quasiMeasurePreserving.preimage_ae_eq hpi

/-- **Theorem 2.3 (Reflection-Symmetric Specialization)** (`thm:sem`, repaired line 270): on any
compact domain $\Omega \subseteq \mathbb{R}^d$ invariant under coordinatewise reflections
(`IsCoordReflectSymm Ω`), odd-component moments vanish and `zetaCorrectionIntegral` reduces to the
even-order multi-index series over $2\bm\alpha$. -/
theorem zetaCorrectionIntegral_coordReflectSymm_eq_tsum {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (m : MultiIndex d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (hsymm_Ω : IsCoordReflectSymm Ω) {r : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hdiam : diamInf Ω < ρ)
    (hsub : closedBall (ofRealPi r.ofLp) ρ ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) :
    Summable (fun α : MultiIndex d ↦
        ((shapeMomentIntegral (2 • α) Ω : ℂ) / ((2 • α).factorial : ℂ)) *
          partialDerivVec ℂ (m + 2 • α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp)) ∧
      zetaCorrectionIntegral hn A L_near lam ν m Ω r =
        ∑' α : MultiIndex d,
          ((shapeMomentIntegral (2 • α) Ω : ℂ) / ((2 • α).factorial : ℂ)) *
            partialDerivVec ℂ (m + 2 • α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp) := by
  have hall := zetaCorrectionIntegral_eq_tsum_shapeMoment hn hA L_near hlam hν hν_dual m hΩ
    hdiam hsub
  let term : MultiIndex d → ℂ := fun γ ↦
    ((shapeMomentIntegral γ Ω : ℂ) / (γ.factorial : ℂ)) *
      partialDerivVec ℂ (m + γ) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp)
  let dbl : MultiIndex d → MultiIndex d := fun α ↦ 2 • α
  have hdbl : Function.Injective dbl := fun α β h ↦ funext fun i ↦ by
    have hi := congr_fun h i
    simp only [dbl, Pi.smul_apply, smul_eq_mul] at hi
    omega
  have hzero : ∀ γ ∉ Set.range dbl, term γ = 0 := fun γ hγ ↦ by
    have hodd : ∃ i : Fin d, Odd (γ i) := by
      by_contra! hall_not
      exact hγ ⟨γ / 2, ((MultiIndex.eq_two_smul_div_two_iff γ).mpr hall_not).symm⟩
    dsimp only [term]
    rw [shapeMomentIntegral_eq_zero_of_odd_coord hsymm_Ω hodd]
    simp
  have hhas : HasSum (term ∘ dbl) (∑' γ : MultiIndex d, term γ) :=
    (hdbl.hasSum_iff hzero).mpr hall.1.hasSum
  exact ⟨hhas.summable, hall.2.trans hhas.tsum_eq.symm⟩

/-- **Theorem 2.3 (Closed Cuboid Zeta Expansion)** (`thm:sem`, lines 273–281): for the closed
axis-aligned cuboid $\Omega = \prod_{i=1}^d [-c_i/2, c_i/2]$ with $c_i > 0$,
`zetaCorrectionIntegral` equals
$\sum_{\bm\alpha \ge \bm 0} \frac{2^d}{(2(\bm\alpha + \bm 1))!} \bm c^{2(\bm\alpha + \bm 1)}
\partial^{\bm m + 2\bm\alpha} Z_{L_{\mathrm{far}}, \nu}(\bm r)$. -/
theorem zetaCorrectionIntegral_closedCuboid_eq_tsum {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (m : MultiIndex d) {c : Fin d → ℝ} (hc : ∀ i, 0 < c i)
    {r : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hdiam : diamInf (closedCuboid c) < ρ)
    (hsub : closedBall (ofRealPi r.ofLp) ρ ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) :
    Summable (fun α : MultiIndex d ↦
        ((2 : ℂ) ^ d / (∏ i : Fin d, ((2 * (α i + 1)).factorial : ℂ)) *
          (∏ i : Fin d, (c i : ℂ) ^ (2 * (α i + 1)))) *
          partialDerivVec ℂ (m + 2 • α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp)) ∧
      zetaCorrectionIntegral hn A L_near lam ν m (closedCuboid c) r =
        ∑' α : MultiIndex d,
          ((2 : ℂ) ^ d / (∏ i : Fin d, ((2 * (α i + 1)).factorial : ℂ)) *
            (∏ i : Fin d, (c i : ℂ) ^ (2 * (α i + 1)))) *
            partialDerivVec ℂ (m + 2 • α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp) := by
  have href := zetaCorrectionIntegral_coordReflectSymm_eq_tsum hn hA L_near hlam hν hν_dual m
    (isCompact_closedCuboid c) (isCoordReflectSymm_closedCuboid c) hdiam hsub
  have hterm : ∀ α : MultiIndex d,
      ((shapeMomentIntegral (2 • α) (closedCuboid c) : ℂ) / ((2 • α).factorial : ℂ)) =
        (2 : ℂ) ^ d / (∏ i : Fin d, ((2 * (α i + 1)).factorial : ℂ)) *
          (∏ i : Fin d, (c i : ℂ) ^ (2 * (α i + 1))) := fun α ↦ by
    have hfac : ((2 • α : MultiIndex d).factorial : ℝ) =
        ∏ i : Fin d, ((2 * α i).factorial : ℝ) := by
      rw [MultiIndex.factorial_def, Nat.cast_prod]; rfl
    have hreal := shapeMomentIntegral_two_smul_closedCuboid_div_factorial α hc
    rw [← hfac] at hreal
    have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_prod, Complex.ofReal_natCast] using hcast
  refine ⟨href.1.congr fun α ↦ by rw [hterm α], href.2.trans (tsum_congr fun α ↦ by rw [hterm α])⟩

/-- Open and closed axis-aligned cuboids have identical `zetaCorrectionIntegral` by boundary
null-measure invariance. -/
theorem zetaCorrectionIntegral_openCuboid_eq_closedCuboid {d n : ℕ} (hn : n ≤ d)
    (A : Matrix (Fin n) (Fin n) ℝ) (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ)
    (m : MultiIndex d) (c : Fin d → ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    zetaCorrectionIntegral hn A L_near lam ν m (openCuboid c) r =
      zetaCorrectionIntegral hn A L_near lam ν m (closedCuboid c) r := by
  rw [zetaCorrectionIntegral_def, zetaCorrectionIntegral_def, Measure.volume_eq_prod]
  exact setIntegral_congr_set
    (Measure.set_prod_ae_eq (openCuboid_ae_eq_closedCuboid_local c)
      (openCuboid_ae_eq_closedCuboid_local c))

/-- **Theorem 2.3 (Open Cuboid Zeta Expansion)** (`thm:sem`, exact `main.tex` line 273 domain
$\Omega = \prod_{i=1}^d (-c_i/2, c_i/2)$). -/
theorem zetaCorrectionIntegral_openCuboid_eq_tsum {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (m : MultiIndex d) {c : Fin d → ℝ} (hc : ∀ i, 0 < c i)
    {r : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hdiam : diamInf (closedCuboid c) < ρ)
    (hsub : closedBall (ofRealPi r.ofLp) ρ ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) :
    zetaCorrectionIntegral hn A L_near lam ν m (openCuboid c) r =
      ∑' α : MultiIndex d,
        ((2 : ℂ) ^ d / (∏ i : Fin d, ((2 * (α i + 1)).factorial : ℂ)) *
          (∏ i : Fin d, (c i : ℂ) ^ (2 * (α i + 1)))) *
          partialDerivVec ℂ (m + 2 • α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp) := by
  rw [zetaCorrectionIntegral_openCuboid_eq_closedCuboid]
  exact (zetaCorrectionIntegral_closedCuboid_eq_tsum hn hA L_near hlam hν hν_dual m hc hdiam
    hsub).2

/-- **End-to-End Theorem 2.3 (`thm:sem`, lines 251 & 263–269)**: for real $\nu > n$ and symmetric
finite $L_{\mathrm{near}} \subseteq L$, the Dirichlet potential $U^{(\bm m)}(\bm r)$ equals the
near-field sum plus the unconditionally convergent shape-moment zeta expansion. -/
theorem periodicPotentialDirichlet_eq_near_add_zetaExpansion {d n : ℕ} (hn_pos : 0 < n)
    (hn : n ≤ d) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    {L_near : Finset (Fin d → ℝ)} (hnear : (L_near : Set (Fin d → ℝ)) ⊆ bravaisLattice (d := d) A)
    (hsymm : ∀ z ∈ L_near, -z ∈ L_near) {lam : ℝ} (hlam : 0 < lam)
    {ν : ℝ} (hν : (n : ℝ) < ν) (m : MultiIndex d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) {r : EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ} (hdiam : diamInf Ω < ρ)
    (hsub : closedBall (ofRealPi r.ofLp) ρ ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) :
    ((periodicPotentialDirichlet A ν m Ω r : ℝ) : ℂ) =
      (∑ z ∈ L_near, (interactionSummand ν m Ω (r + WithLp.toLp 2 z) : ℂ)) +
        ∑' α : MultiIndex d,
          ((shapeMomentIntegral α Ω : ℂ) / (α.factorial : ℂ)) *
            partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam (ν : ℂ))
              (ofRealPi r.ofLp) := by
  have hdec := periodicPotentialDirichlet_eq_near_add_realZetaCorrection hn_pos hn hA hnear hsymm
    hν m hΩ hdiam hsub
  have hν_pos : 0 < ν := (Nat.cast_pos.mpr hn_pos).trans hν
  have hp1 : ∀ j : ℕ, (ν : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j hj ↦ by
    have hre := congrArg Complex.re hj; simp at hre; linarith
  have hp2 : n = d ∨ ∀ j : ℕ, (ν : ℂ) - (n : ℂ) + 2 * (j : ℂ) ≠ 0 := by
    right; intro j hj; have hre := congrArg Complex.re hj; simp at hre; linarith
  have hsep : ∀ p ∈ Ω ×ˢ Ω,
      (r + p.1 - p.2).ofLp ∉ bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)) := by
    intro p hp hmem
    have hcb : ofRealPi (r + p.1 - p.2).ofLp ∈ closedBall (ofRealPi r.ofLp) ρ := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub_eq : ofRealPi (r + p.1 - p.2).ofLp - ofRealPi r.ofLp =
          ofRealPi (p.1 - p.2).ofLp := by
        ext i; simp [ofRealPi_apply]; ring
      rw [hsub_eq, norm_ofRealPi]
      have hBdd := (hΩ.image (PiLp.continuous_ofLp 2 _)).isBounded
      have hd_le : ‖(p.1 - p.2).ofLp‖ ≤ diamInf Ω := by
        rw [diamInf_def]
        simpa [dist_eq_norm, Pi.sub_apply] using
          Metric.dist_le_diam_of_mem hBdd (mem_image_of_mem _ hp.1) (mem_image_of_mem _ hp.2)
      exact hd_le.trans hdiam.le
    have hc := hsub hcb
    rw [farConeDomain_def] at hc
    have h0 := hc _ hmem
    rw [show ofRealPi (r + p.1 - p.2).ofLp - ofRealPi (r + p.1 - p.2).ofLp = 0 by simp] at h0
    exact Complex.not_inComplexCone_zero h0
  rw [hdec.2, Complex.ofReal_add, Complex.ofReal_sum,
    ofReal_realZetaCorrectionIntegral_eq hn_pos hn hA hnear hlam hν m hΩ hsep,
    (zetaCorrectionIntegral_eq_tsum_shapeMoment hn hA L_near hlam hp1 hp2 m hΩ hdiam hsub).2]

/-! ### 2. Truncation Remainder and Exponential Error Scaling (`cor:error`, lines 327–397) -/

/-- Finite set of multi-indices $\bm\alpha \in \mathbb{N}^d$ with total degree $|\bm\alpha| \le
\ell$. -/
def multiIndexLeFinset (d ℓ : ℕ) : Finset (MultiIndex d) :=
  (Finset.range (ℓ + 1)).biUnion (Finset.piAntidiag Finset.univ)

/-- Membership characterization for `Papers.«arxiv-2509.26274».multiIndexLeFinset`. -/
@[simp]
theorem mem_multiIndexLeFinset {d ℓ : ℕ} {α : MultiIndex d} :
    α ∈ multiIndexLeFinset d ℓ ↔ α.degree ≤ ℓ := by
  simp [multiIndexLeFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_piAntidiag,
    MultiIndex.degree_def]

/-- **Zeta Expansion Truncation Remainder** ($R_\ell$, Corollary 2.5, `cor:error`, `main.tex`
lines 339–341):
$R_\ell = \sum_{|\bm\alpha| > \ell} \frac{\mathcal{I}_{\bm\alpha}(\Omega)}{\bm\alpha!}
\partial^{\bm m + \bm\alpha} Z_{L_{\mathrm{far}}, \nu}(\bm r)$. -/
def zetaExpansionRemainder {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (m : MultiIndex d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) (ℓ : ℕ) : ℂ :=
  ∑' α : {α : MultiIndex d // ℓ < α.degree},
    ((shapeMomentIntegral α.1 Ω : ℂ) / (α.1.factorial : ℂ)) *
      partialDerivVec ℂ (m + α.1) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp)

/-- Defining formula for `Papers.«arxiv-2509.26274».zetaExpansionRemainder`. -/
theorem zetaExpansionRemainder_def {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (m : MultiIndex d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d)) (ℓ : ℕ) :
    zetaExpansionRemainder hn A L_near lam ν m Ω r ℓ =
      ∑' α : {α : MultiIndex d // ℓ < α.degree},
        ((shapeMomentIntegral α.1 Ω : ℂ) / (α.1.factorial : ℂ)) *
          partialDerivVec ℂ (m + α.1) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp) := (rfl)

private def setEqEquivLocal {α : Type*} {s t : Set α} (h : s = t) : ↑s ≃ ↑t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact decomposition of `zetaCorrectionIntegral` into the finite partial sum up to order $\ell$
plus `zetaExpansionRemainder`. -/
theorem zetaCorrectionIntegral_eq_sum_add_remainder {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (m : MultiIndex d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {r : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hdiam : diamInf Ω < ρ)
    (hsub : closedBall (ofRealPi r.ofLp) ρ ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) (ℓ : ℕ) :
    zetaCorrectionIntegral hn A L_near lam ν m Ω r =
      (∑ α ∈ multiIndexLeFinset d ℓ,
        ((shapeMomentIntegral α Ω : ℂ) / (α.factorial : ℂ)) *
          partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp)) +
        zetaExpansionRemainder hn A L_near lam ν m Ω r ℓ := by
  have hall := zetaCorrectionIntegral_eq_tsum_shapeMoment hn hA L_near hlam hν hν_dual m hΩ
    hdiam hsub
  let term : MultiIndex d → ℂ := fun α ↦
    ((shapeMomentIntegral α Ω : ℂ) / (α.factorial : ℂ)) *
      partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) (ofRealPi r.ofLp)
  let S_le : Set (MultiIndex d) := (multiIndexLeFinset d ℓ : Set (MultiIndex d))
  let S_gt : Set (MultiIndex d) := {α : MultiIndex d | ℓ < α.degree}
  have hunion : S_le ∪ S_gt = Set.univ := by
    ext α
    simp only [S_le, S_gt, Set.mem_union, Finset.mem_coe, mem_multiIndexLeFinset,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt α.degree ℓ
  have hdisj : Disjoint S_le S_gt := Set.disjoint_left.mpr fun α h1 h2 ↦ by
    simp only [S_le, Finset.mem_coe, mem_multiIndexLeFinset] at h1
    exact not_lt_of_ge h1 h2
  have hs1 : Summable (term ∘ Subtype.val : ↑S_le → ℂ) :=
    (Finset.finite_toSet (multiIndexLeFinset d ℓ)).summable term
  have hs2 : Summable (term ∘ Subtype.val : ↑S_gt → ℂ) :=
    hall.1.comp_injective Subtype.val_injective
  have hu := Summable.tsum_union_of_disjoint (f := term) hdisj hs1 hs2
  have huniv : (∑' α : ↑(Set.univ : Set (MultiIndex d)), term α.1) = ∑' α, term α :=
    (Equiv.Set.univ (MultiIndex d)).tsum_eq term
  have hfin : (∑' α : ↑S_le, term α.1) = ∑ α ∈ multiIndexLeFinset d ℓ, term α := by
    let e_fin : ↥(multiIndexLeFinset d ℓ) ≃ ↑S_le :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_coe.mpr x.2⟩, fun x ↦ ⟨x.1, Finset.mem_coe.mp x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e_fin.tsum_eq, tsum_fintype]
    exact Finset.sum_coe_sort (multiIndexLeFinset d ℓ) term
  rw [hall.2]
  change (∑' α : MultiIndex d, term α) = _
  rw [← huniv, ← (setEqEquivLocal hunion).tsum_eq (fun α ↦ term α.1)]
  change (∑' α : ↑(S_le ∪ S_gt), term α.1) = _
  rw [hu, hfin, zetaExpansionRemainder_def]; rfl

private lemma tsum_degree_gt_pow_le {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : 1 < η) (ℓ : ℕ) :
    (∑' α : {α : MultiIndex d // ℓ < α.degree}, ((η * (d : ℝ))⁻¹) ^ α.1.degree) ≤
      η ^ (-(ℓ : ℝ)) / (η - 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hη_pos : 0 < η := zero_lt_one.trans hη
  let q : ℝ := (η * (d : ℝ))⁻¹
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hη_inv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  have hη_inv_lt1 : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη
  have hfiber : ∀ k : ℕ,
      (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k, q ^ MultiIndex.degree α) ≤
        (η⁻¹) ^ k := by
    intro k
    have hdeg_eq : ∀ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k,
        q ^ MultiIndex.degree α = ∏ _i : Fin d, q ^ α _i := fun α _ ↦ by
      rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]
    calc ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k, q ^ MultiIndex.degree α
        = ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k, ∏ _i : Fin d, q ^ α _i :=
          Finset.sum_congr rfl hdeg_eq
      _ ≤ ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k,
            (Nat.multinomial Finset.univ α : ℝ) * ∏ _i : Fin d, q ^ α _i := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          have h1 : (1 : ℝ) ≤ (Nat.multinomial Finset.univ α : ℝ) :=
            Nat.one_le_cast.mpr (Nat.multinomial_pos Finset.univ α)
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq_nn _) h1
      _ = (∑ _i : Fin d, q) ^ k := by
          have hm := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin d))
            (fun _ : Fin d ↦ q) k
          simpa using hm.symm
      _ = (η⁻¹) ^ k := by
          congr 1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [q]; field_simp
  refine Real.tsum_le_of_sum_le (fun _ ↦ pow_nonneg hq_nn _) fun u ↦ ?_
  let N : ℕ := max (ℓ + 1) (u.sup fun x ↦ x.1.degree)
  let S_N : Finset (MultiIndex d) :=
    (Finset.Icc (ℓ + 1) N).biUnion (Finset.piAntidiag Finset.univ)
  have hu_map : u.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ S_N := by
    intro α hα
    rcases Finset.mem_map.mp hα with ⟨x, hx, rfl⟩
    simp only [S_N, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_piAntidiag, Finset.mem_univ,
      implies_true, and_true]
    refine ⟨x.1.degree, ⟨Nat.succ_le_of_lt x.2, ?_⟩, rfl⟩
    exact (Finset.le_sup (f := fun y : {α : MultiIndex d // ℓ < α.degree} ↦ y.1.degree) hx).trans
      (le_max_right _ _)
  have hdisj_bi : ((Finset.Icc (ℓ + 1) N : Set ℕ)).PairwiseDisjoint
      (Finset.piAntidiag (Finset.univ : Finset (Fin d))) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun α h1 h2 ↦ hne ?_
    rw [Finset.mem_piAntidiag] at h1 h2
    exact h1.1.symm.trans h2.1
  have hsum_u : (∑ x ∈ u, q ^ x.1.degree) ≤ ∑ k ∈ Finset.Icc (ℓ + 1) N, (η⁻¹) ^ k := by
    calc ∑ x ∈ u, q ^ x.1.degree
        = ∑ α ∈ u.map ⟨Subtype.val, Subtype.val_injective⟩, q ^ MultiIndex.degree α := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ α ∈ S_N, q ^ MultiIndex.degree α :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_map fun _ _ _ ↦ pow_nonneg hq_nn _
      _ = ∑ k ∈ Finset.Icc (ℓ + 1) N,
            ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k, q ^ MultiIndex.degree α :=
          Finset.sum_biUnion hdisj_bi
      _ ≤ ∑ k ∈ Finset.Icc (ℓ + 1) N, (η⁻¹) ^ k :=
          Finset.sum_le_sum fun k _ ↦ hfiber k
  have hgeom_fin : (∑ k ∈ Finset.Icc (ℓ + 1) N, (η⁻¹) ^ k) ≤ η ^ (-(ℓ : ℝ)) / (η - 1) := by
    let M : ℕ := N - ℓ
    have hIcc_eq : Finset.Icc (ℓ + 1) N =
        (Finset.range M).map ⟨fun m ↦ ℓ + 1 + m, fun a b h ↦ by dsimp at h; omega⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      constructor
      · intro hk
        have hleN : ℓ + 1 ≤ N := le_max_left _ _
        refine ⟨k - (ℓ + 1), by dsimp [M]; omega, ?_⟩
        change ℓ + 1 + (k - (ℓ + 1)) = k; omega
      · rintro ⟨m, hm, hmk⟩
        change ℓ + 1 + m = k at hmk
        dsimp [M] at hm; omega
    rw [hIcc_eq, Finset.sum_map]
    change (∑ m ∈ Finset.range M, (η⁻¹) ^ (ℓ + 1 + m)) ≤ η ^ (-(ℓ : ℝ)) / (η - 1)
    have hfac : (∑ m ∈ Finset.range M, (η⁻¹) ^ (ℓ + 1 + m)) =
        (η⁻¹) ^ (ℓ + 1) * ∑ m ∈ Finset.range M, (η⁻¹) ^ m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]
    rw [hfac, geom_sum_eq hη_inv_lt1.ne]
    have hnum_le : 1 - (η⁻¹) ^ M ≤ 1 := sub_le_self 1 (pow_nonneg hη_inv_nn M)
    have h1_sub_neg : η⁻¹ - 1 < 0 := sub_neg.mpr hη_inv_lt1
    have hgeom_le : ((η⁻¹) ^ M - 1) / (η⁻¹ - 1) ≤ 1 / (1 - η⁻¹) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right hnum_le (sub_pos.mpr hη_inv_lt1).le
    calc (η⁻¹) ^ (ℓ + 1) * (((η⁻¹) ^ M - 1) / (η⁻¹ - 1))
        ≤ (η⁻¹) ^ (ℓ + 1) * (1 / (1 - η⁻¹)) :=
          mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg hη_inv_nn _)
      _ = η ^ (-(ℓ : ℝ)) / (η - 1) := by
          rw [Real.rpow_neg hη_pos.le, Real.rpow_natCast, inv_pow, pow_succ]
          have hsub_ne : η - 1 ≠ 0 := sub_ne_zero.mpr hη.ne'
          have h1_ne : 1 - η⁻¹ ≠ 0 := sub_ne_zero.mpr hη_inv_lt1.ne'
          field_simp
  exact hsum_u.trans hgeom_fin

/-- **Corollary 2.5 (Repaired Exponential Truncation Error Scaling on Open Polydisc)**
(`cor:error`, `main.tex` lines 327–397, repaired to the $\bm r$-centered Cauchy polydisc
$\mathbb{D}_{\bm r} = \{\bm z \in \mathbb{C}^d : \|\bm z - \bm r\|_\infty < \eta d\,
\mathrm{diam}_\infty(\Omega)\}$): if $\eta > 1$, $\mathrm{diam}_\infty(\Omega) > 0$,
$\mathbb{D}_{\bm r} \subseteq D_{L_{\mathrm{far}}}$, and $Z^{(\bm m)}_{L_{\mathrm{far}}, \nu}$ is
bounded on $\mathbb{D}_{\bm r}$ with supremum $M$, then
$\|R_\ell\| \le M\,\mathrm{Vol}(\Omega)^2 \frac{\eta^{-\ell}}{\eta - 1}$ for all $\ell \in
\mathbb{N}$. -/
theorem norm_zetaExpansionRemainder_le_of_bddAbove {d n : ℕ} (hd : 0 < d) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (m : MultiIndex d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (hdiam_pos : 0 < diamInf Ω) {r : EuclideanSpace ℝ (Fin d)} {η : ℝ} (hη : 1 < η)
    (hball : ball (ofRealPi r.ofLp) (η * (d : ℝ) * diamInf Ω) ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))))
    (hbdd : BddAbove ((fun z ↦ ‖partialDerivVec ℂ m (crandallZeta hn A L_near lam ν) z‖) ''
      ball (ofRealPi r.ofLp) (η * (d : ℝ) * diamInf Ω))) (ℓ : ℕ) :
    let M := sSup ((fun z ↦ ‖partialDerivVec ℂ m (crandallZeta hn A L_near lam ν) z‖) ''
      ball (ofRealPi r.ofLp) (η * (d : ℝ) * diamInf Ω))
    ‖zetaExpansionRemainder hn A L_near lam ν m Ω r ℓ‖ ≤
      M * (volume.real Ω) ^ 2 * (η ^ (-(ℓ : ℝ)) / (η - 1)) := by
  intro M
  set L_far := bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))
  set U := farConeDomain L_far
  have hU_open : IsOpen U := isOpen_farConeDomain hn hA Set.sdiff_subset
  have hZ_diff : DifferentiableOn ℂ (crandallZeta hn A L_near lam ν) U :=
    differentiableOn_crandallZeta hn hA L_near hlam hν hν_dual
  let F : (Fin d → ℂ) → ℂ := partialDerivVec ℂ m (crandallZeta hn A L_near lam ν)
  have hF_diff : DifferentiableOn ℂ F U := differentiableOn_partialDerivVec_local hU_open hZ_diff m
  let c₀ : Fin d → ℂ := ofRealPi r.ofLp
  let ρ : ℝ := η * (d : ℝ) * diamInf Ω
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hdiam_lt_ρ : diamInf Ω < ρ := by
    dsimp [ρ]
    have hηd : 1 < η * (d : ℝ) := by nlinarith
    nlinarith
  have hc₀_mem_ball : c₀ ∈ ball c₀ ρ := mem_ball_self hρ_pos
  have hM_ge_c₀ : ‖F c₀‖ ≤ M :=
    le_csSup hbdd (mem_image_of_mem (fun z ↦ ‖F z‖) hc₀_mem_ball)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans hM_ge_c₀
  have hF_le_M : ∀ z ∈ ball c₀ ρ, ‖F z‖ ≤ M :=
    fun z hz ↦ le_csSup hbdd (mem_image_of_mem (fun w ↦ ‖F w‖) hz)
  have hderiv_bound : ∀ α : MultiIndex d,
      ‖partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) c₀‖ ≤
        M * (α.factorial : ℝ) * ρ⁻¹ ^ α.degree := fun α ↦ by
    have heq_add : partialDerivVec ℂ α F c₀ =
        partialDerivVec ℂ (m + α) (crandallZeta hn A L_near lam ν) c₀ :=
      partialDerivVec_add_index hU_open hZ_diff m α (hball hc₀_mem_ball)
    rw [← heq_add]
    have h_r' : ∀ r' ∈ Ioo (0 : ℝ) ρ,
        ‖partialDerivVec ℂ α F c₀‖ ≤ M * (α.factorial : ℝ) * (r')⁻¹ ^ α.degree := by
      intro r' hr'
      exact norm_partialDerivVec_le_of_bound isOpen_ball (hF_diff.mono hball) hr'.1
        (closedBall_subset_ball hr'.2) (fun z hz ↦ hF_le_M z hz) α
    have hne_bot : (𝓝[Ioo 0 ρ] ρ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hρ_pos.ne]
      exact ⟨hρ_pos.le, le_rfl⟩
    have htend : Tendsto (fun r' : ℝ ↦ M * (α.factorial : ℝ) * (r')⁻¹ ^ α.degree)
        (𝓝[Ioo 0 ρ] ρ) (𝓝 (M * (α.factorial : ℝ) * ρ⁻¹ ^ α.degree)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul ((tendsto_inv₀ hρ_pos.ne').pow α.degree)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall h_r')
  let ρ_mid : ℝ := (diamInf Ω + ρ) / 2
  have hdiam_lt_mid : diamInf Ω < ρ_mid := by dsimp [ρ_mid]; linarith
  have hmid_lt_ρ : ρ_mid < ρ := by dsimp [ρ_mid]; linarith
  have hcb_mid : closedBall c₀ ρ_mid ⊆ U := (closedBall_subset_ball hmid_lt_ρ).trans hball
  have hall_sum := (zetaCorrectionIntegral_eq_tsum_shapeMoment hn hA L_near hlam hν hν_dual m hΩ
    hdiam_lt_mid hcb_mid).1
  let term : {α : MultiIndex d // ℓ < α.degree} → ℂ := fun α ↦
    ((shapeMomentIntegral α.1 Ω : ℂ) / (α.1.factorial : ℂ)) *
      partialDerivVec ℂ (m + α.1) (crandallZeta hn A L_near lam ν) c₀
  have hterm_sum : Summable term := hall_sum.comp_injective Subtype.val_injective
  have hterm_norm_le : ∀ α : {α : MultiIndex d // ℓ < α.degree},
      ‖term α‖ ≤ M * (volume.real Ω) ^ 2 * ((η * (d : ℝ))⁻¹) ^ α.1.degree := fun α ↦ by
    dsimp only [term]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have hmom := abs_shapeMomentIntegral_le α.1 hΩ
    have hfac_pos : (0 : ℝ) < (α.1.factorial : ℝ) := Nat.cast_pos.mpr α.1.factorial_pos
    have hdiv_le : |shapeMomentIntegral α.1 Ω| / (α.1.factorial : ℝ) ≤
        ((diamInf Ω) ^ α.1.degree * (volume.real Ω) ^ 2) / (α.1.factorial : ℝ) := by
      rw [← MultiIndex.degree_def] at hmom
      exact div_le_div_of_nonneg_right hmom hfac_pos.le
    calc (|shapeMomentIntegral α.1 Ω| / (α.1.factorial : ℝ)) *
          ‖partialDerivVec ℂ (m + α.1) (crandallZeta hn A L_near lam ν) c₀‖
        ≤ (((diamInf Ω) ^ α.1.degree * (volume.real Ω) ^ 2) / (α.1.factorial : ℝ)) *
            (M * (α.1.factorial : ℝ) * ρ⁻¹ ^ α.1.degree) :=
          mul_le_mul hdiv_le (hderiv_bound α.1) (norm_nonneg _)
            (div_nonneg (mul_nonneg (pow_nonneg hdiam_pos.le _) (sq_nonneg _)) hfac_pos.le)
      _ = M * (volume.real Ω) ^ 2 * (diamInf Ω * ρ⁻¹) ^ α.1.degree := by
          have hf_ne : (α.1.factorial : ℝ) ≠ 0 := hfac_pos.ne'
          rw [mul_pow]; field_simp
      _ = M * (volume.real Ω) ^ 2 * ((η * (d : ℝ))⁻¹) ^ α.1.degree := by
          congr 2
          dsimp [ρ]
          have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
          have hη_ne : η ≠ 0 := (zero_lt_one.trans hη).ne'
          have hdm_ne : diamInf Ω ≠ 0 := hdiam_pos.ne'
          field_simp
  rw [zetaExpansionRemainder_def]
  calc ‖∑' α : {α : MultiIndex d // ℓ < α.degree}, term α‖
      ≤ ∑' α : {α : MultiIndex d // ℓ < α.degree}, ‖term α‖ :=
        norm_tsum_le_tsum_norm hterm_sum.norm
    _ ≤ M * (volume.real Ω) ^ 2 * (η ^ (-(ℓ : ℝ)) / (η - 1)) := by
        refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun u ↦ ?_
        calc ∑ α ∈ u, ‖term α‖
            ≤ ∑ α ∈ u, M * (volume.real Ω) ^ 2 * ((η * (d : ℝ))⁻¹) ^ α.1.degree :=
              Finset.sum_le_sum fun α _ ↦ hterm_norm_le α
          _ = M * (volume.real Ω) ^ 2 *
                ∑ α ∈ u, ((η * (d : ℝ))⁻¹) ^ α.1.degree := by
              rw [Finset.mul_sum]
          _ ≤ M * (volume.real Ω) ^ 2 *
                ∑' α : {α : MultiIndex d // ℓ < α.degree}, ((η * (d : ℝ))⁻¹) ^ α.1.degree := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM_nn (sq_nonneg _))
              have hq_sum : Summable (fun α : {α : MultiIndex d // ℓ < α.degree} ↦
                  ((η * (d : ℝ))⁻¹) ^ α.1.degree) := by
                have hq0 : 0 ≤ (η * (d : ℝ))⁻¹ := by positivity
                have hq1 : (η * (d : ℝ))⁻¹ < 1 :=
                  inv_lt_one_of_one_lt₀ (by nlinarith)
                have hg := (TauCeti.hasSum_prod_geometric_of_norm_lt_one (ι := Fin d)
                  (r := fun _ ↦ (η * (d : ℝ))⁻¹) fun _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1).summable
                have hg' : Summable (fun α : MultiIndex d ↦
                    ((η * (d : ℝ))⁻¹) ^ α.degree) :=
                  hg.congr fun α ↦ by rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]
                exact hg'.comp_injective Subtype.val_injective
              exact hq_sum.sum_le_tsum u fun _ _ ↦ by positivity
          _ ≤ M * (volume.real Ω) ^ 2 * (η ^ (-(ℓ : ℝ)) / (η - 1)) :=
              mul_le_mul_of_nonneg_left (tsum_degree_gt_pow_le hd hη ℓ)
                (mul_nonneg hM_nn (sq_nonneg _))

/-- **Corollary 2.5 (Closed-Polydisc Hypothesis-Free Form)**: if the compact closed polydisc
$\overline{B}_\infty(\bm r, \eta d\,\mathrm{diam}_\infty(\Omega))$ lies inside
$D_{L_{\mathrm{far}}}$, boundedness of $Z^{(\bm m)}_{L_{\mathrm{far}}, \nu}$ on the open polydisc
follows automatically from continuity and compactness. -/
theorem norm_zetaExpansionRemainder_le {d n : ℕ} (hd : 0 < d) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (m : MultiIndex d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (hdiam_pos : 0 < diamInf Ω) {r : EuclideanSpace ℝ (Fin d)} {η : ℝ} (hη : 1 < η)
    (hcb : closedBall (ofRealPi r.ofLp) (η * (d : ℝ) * diamInf Ω) ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) (ℓ : ℕ) :
    let M := sSup ((fun z ↦ ‖partialDerivVec ℂ m (crandallZeta hn A L_near lam ν) z‖) ''
      ball (ofRealPi r.ofLp) (η * (d : ℝ) * diamInf Ω))
    ‖zetaExpansionRemainder hn A L_near lam ν m Ω r ℓ‖ ≤
      M * (volume.real Ω) ^ 2 * (η ^ (-(ℓ : ℝ)) / (η - 1)) := by
  have hU_open := isOpen_farConeDomain hn hA
    (Set.sdiff_subset (t := (L_near : Set (Fin d → ℝ))))
  have hZ_diff := differentiableOn_crandallZeta hn hA L_near hlam hν hν_dual
  have hF_diff := differentiableOn_partialDerivVec_local hU_open hZ_diff m
  let ρ : ℝ := η * (d : ℝ) * diamInf Ω
  obtain ⟨B, hB⟩ := (isCompact_closedBall (ofRealPi r.ofLp) ρ).exists_bound_of_continuousOn
    (hF_diff.continuousOn.mono hcb)
  have hbdd : BddAbove ((fun z ↦ ‖partialDerivVec ℂ m (crandallZeta hn A L_near lam ν) z‖) ''
      ball (ofRealPi r.ofLp) ρ) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [Real.norm_eq_abs, abs_norm] using hB z (ball_subset_closedBall hz)
  exact norm_zetaExpansionRemainder_le_of_bddAbove hd hn hA L_near hlam hν hν_dual m hΩ hdiam_pos
    hη (ball_subset_closedBall.trans hcb) hbdd ℓ

/-- **Corollary 2.5 at $\bm r = \bm 0$** (`cor:error`, origin-centered polydisc
$\mathbb{D}_0 = \{\bm z \in \mathbb{C}^d : \|\bm z\|_\infty < \eta d\,
\mathrm{diam}_\infty(\Omega)\}$ when $\bm r = \bm 0$). -/
theorem norm_zetaExpansionRemainder_zero_le {d n : ℕ} (hd : 0 < d) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (m : MultiIndex d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    (hdiam_pos : 0 < diamInf Ω) {η : ℝ} (hη : 1 < η)
    (hcb : closedBall (0 : Fin d → ℂ) (η * (d : ℝ) * diamInf Ω) ⊆
      farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) (ℓ : ℕ) :
    let M := sSup ((fun z ↦ ‖partialDerivVec ℂ m (crandallZeta hn A L_near lam ν) z‖) ''
      ball (0 : Fin d → ℂ) (η * (d : ℝ) * diamInf Ω))
    ‖zetaExpansionRemainder hn A L_near lam ν m Ω 0 ℓ‖ ≤
      M * (volume.real Ω) ^ 2 * (η ^ (-(ℓ : ℝ)) / (η - 1)) := by
  have hz0 : ofRealPi (0 : EuclideanSpace ℝ (Fin d)).ofLp = (0 : Fin d → ℂ) := by simp
  rw [← hz0] at hcb ⊢
  exact norm_zetaExpansionRemainder_le hd hn hA L_near hlam hν hν_dual m hΩ hdiam_pos hη hcb ℓ

/-! ### 3. Erratum 2 Counterexample and 3D Micromagnetic Joint Non-Vacuity -/

private lemma partialDerivVec_inv_sub_pow_1d (k : ℤ) :
    ∀ (p : ℕ) {u : Fin 1 → ℂ}, (k : ℂ) - u 0 ≠ 0 →
      partialDerivVec ℂ ![p] (fun w : Fin 1 → ℂ ↦ (((k : ℂ) - w 0)⁻¹) ^ 2) u =
        ((p + 1).factorial : ℂ) * (((k : ℂ) - u 0)⁻¹) ^ (p + 2)
  | 0, u, _ => by
    have h0 : (![0] : MultiIndex 1) = 0 := by ext i; fin_cases i; rfl
    rw [h0, partialDerivVec_zero]; simp
  | p + 1, u, hne => by
    let g : (Fin 1 → ℂ) → ℂ := fun w ↦ (((k : ℂ) - w 0)⁻¹) ^ 2
    let W : Set (Fin 1 → ℂ) := {w | (k : ℂ) - w 0 ≠ 0}
    have hW_open : IsOpen W := isOpen_ne.preimage (continuous_const.sub (continuous_apply 0))
    have hg_diff : DifferentiableOn ℂ g W := fun w (hw : (k : ℂ) - w 0 ≠ 0) ↦
      ((((differentiableAt_const (k : ℂ)).sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).differentiableAt
          (x := w))).inv hw).pow 2).differentiableWithinAt.congr
        (fun _ _ ↦ rfl) rfl
    have hg_cd : ContDiffAt ℂ (MultiIndex.degree (![p] : MultiIndex 1)).succ g u :=
      (hg_diff.analyticAt_of_finiteDimensional (hW_open.mem_nhds hne)).contDiffAt
    have hidx : (![p + 1] : MultiIndex 1) = Pi.single 0 1 + ![p] := by
      ext i; fin_cases i; simp [add_comm]
    rw [hidx, partialDerivVec_single_add 0 ![p] hg_cd]
    have hev : partialDerivVec ℂ ![p] g =ᶠ[𝓝 u]
        fun w : Fin 1 → ℂ ↦ ((p + 1).factorial : ℂ) * (((k : ℂ) - w 0)⁻¹) ^ (p + 2) := by
      filter_upwards [hW_open.mem_nhds hne] with w hw
      exact partialDerivVec_inv_sub_pow_1d k p hw
    rw [hev.fderiv_eq]
    have h1d : HasDerivAt (fun z : ℂ ↦ ((p + 1).factorial : ℂ) * (((k : ℂ) - z)⁻¹) ^ (p + 2))
        (((p + 2).factorial : ℂ) * (((k : ℂ) - u 0)⁻¹) ^ (p + 3)) (u 0) := by
      have hsub : HasDerivAt (fun z : ℂ ↦ (k : ℂ) - z) (-1 : ℂ) (u 0) :=
        (((hasDerivAt_const (u 0) (k : ℂ)).sub (hasDerivAt_id (u 0))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      have hd_inv : HasDerivAt (fun z : ℂ ↦ ((k : ℂ) - z)⁻¹) ((((k : ℂ) - u 0) ^ 2)⁻¹) (u 0) :=
        ((hsub.inv hne).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by rw [neg_neg, one_div])
      have hd_pow := ((hd_inv.pow (p + 2)).const_mul ((p + 1).factorial : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine hd_pow.congr_deriv ?_
      rw [Nat.factorial_succ (p + 1), show p + 2 - 1 = p + 1 by omega, ← inv_pow,
        show p + 3 = (p + 1) + 2 by omega, pow_add]
      push_cast; ring
    have hfd : HasFDerivAt
        (fun w : Fin 1 → ℂ ↦ ((p + 1).factorial : ℂ) * (((k : ℂ) - w 0)⁻¹) ^ (p + 2))
        ((((p + 2).factorial : ℂ) * (((k : ℂ) - u 0)⁻¹) ^ (p + 3)) •
          ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)) u := by
      have hc := h1d.hasFDerivAt.comp u (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).hasFDerivAt
      refine hc.congr_fderiv ?_
      ext v; simp [mul_comm]
    rw [hfd.fderiv]; simp

private lemma re_div_natCast_mul_ofReal (a : ℝ) (n : ℕ) (b : ℝ) :
    (((a : ℂ) / (n : ℂ)) * (b : ℂ)).re = (a / (n : ℝ)) * b := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma summable_one_div_int_sq : Summable (fun n : ℤ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  refine (Real.summable_abs_int_rpow one_lt_two).congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; norm_num
  · have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, sq_abs, one_div]

private lemma tsum_inv_sq_ge_two_le :
    (∑' k : {k : ℤ // k ≠ 0}, if |k.1| = 1 then (0 : ℝ) else (1 : ℝ) / (k.1 : ℝ) ^ 2) ≤ 2 := by
  have hpos_le : ∀ M : ℕ,
      (∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) ≤ 1 := fun M ↦ by
    have hstep : ∀ n : ℕ,
        (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := fun n ↦ by
      have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have h1ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := h1.ne'
      have h2ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := h2.ne'
      rw [show (1 : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
          1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) by field_simp; push_cast; ring]
      exact one_div_le_one_div_of_le (mul_pos h1 h2) (by push_cast; nlinarith)
    have htel : ∀ K : ℕ,
        (∑ n ∈ Finset.range K, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) =
          1 - 1 / ((K + 1 : ℕ) : ℝ) := by
      intro K; induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    calc ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.range M, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = 1 - 1 / ((M + 1 : ℕ) : ℝ) := htel M
      _ ≤ 1 := sub_le_self 1 (by positivity)
  refine Real.tsum_le_of_sum_le (fun k ↦ by split_ifs <;> positivity) fun u ↦ ?_
  let M : ℕ := u.sup fun k ↦ k.1.natAbs
  let posSet : Finset ℤ := (Finset.range M).map ⟨fun n : ℕ ↦ (n + 2 : ℤ), fun a b h ↦ by
    dsimp at h; omega⟩
  let negSet : Finset ℤ := (Finset.range M).map ⟨fun n : ℕ ↦ -((n + 2 : ℤ)), fun a b h ↦ by
    dsimp at h; omega⟩
  have hdisj_pn : Disjoint posSet negSet := Finset.disjoint_left.mpr fun z hp hn ↦ by
    rcases Finset.mem_map.mp hp with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hn with ⟨b, _, hb⟩
    change -((b + 2 : ℤ)) = (a + 2 : ℤ) at hb; omega
  let u_nz : Finset {k : ℤ // k ≠ 0} := u.filter fun k ↦ |k.1| ≠ 1
  have hsum_eq : (∑ k ∈ u, if |k.1| = 1 then (0 : ℝ) else (1 : ℝ) / (k.1 : ℝ) ^ 2) =
      ∑ k ∈ u_nz, (1 : ℝ) / (k.1 : ℝ) ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk1 : |k.1| = 1 <;> simp [hk1]
  have hmap_sub : u_nz.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ posSet ∪ negSet := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨k, hk, rfl⟩
    simp only [u_nz, Finset.mem_filter] at hk
    have hk0 : k.1 ≠ 0 := k.2
    have hge2 : 2 ≤ k.1.natAbs := by
      have h1 : k.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
      have h2 : k.1.natAbs ≠ 1 := fun habs ↦ hk.2 (by
        have : (|k.1| : ℤ) = (k.1.natAbs : ℤ) := Int.abs_eq_natAbs k.1
        omega)
      omega
    have hleM : k.1.natAbs ≤ M :=
      Finset.le_sup (f := fun x : {k : ℤ // k ≠ 0} ↦ x.1.natAbs) hk.1
    rw [Finset.mem_union]
    rcases le_or_gt 0 k.1 with hnonneg | hneg
    · left
      rw [Finset.mem_map]
      have habs := Int.natAbs_of_nonneg hnonneg
      refine ⟨k.1.natAbs - 2, Finset.mem_range.mpr (by omega), ?_⟩
      change (((k.1.natAbs - 2 : ℕ) : ℤ) + 2) = k.1; omega
    · right
      rw [Finset.mem_map]
      have habs := Int.ofNat_natAbs_of_nonpos hneg.le
      refine ⟨k.1.natAbs - 2, Finset.mem_range.mpr (by omega), ?_⟩
      change -(((k.1.natAbs - 2 : ℕ) : ℤ) + 2) = k.1; omega
  rw [hsum_eq]
  calc ∑ k ∈ u_nz, (1 : ℝ) / (k.1 : ℝ) ^ 2
      = ∑ z ∈ u_nz.map ⟨Subtype.val, Subtype.val_injective⟩, (1 : ℝ) / (z : ℝ) ^ 2 := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ z ∈ posSet ∪ negSet, (1 : ℝ) / (z : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ by positivity
    _ = (∑ z ∈ posSet, (1 : ℝ) / (z : ℝ) ^ 2) + ∑ z ∈ negSet, (1 : ℝ) / (z : ℝ) ^ 2 :=
        Finset.sum_union hdisj_pn
    _ = 2 * ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_map, Finset.sum_map, two_mul]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
          (Finset.sum_congr rfl fun n _ ↦ ?_)
        · change (1 : ℝ) / (((n + 2 : ℤ) : ℝ) ^ 2) = _; push_cast; ring
        · change (1 : ℝ) / (((-((n + 2 : ℤ)) : ℤ) : ℝ) ^ 2) = _; push_cast; ring
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (hpos_le M) zero_le_two
    _ = 2 := mul_one 2

/-- **Erratum 2 Counterexample (`cor:error`, lines 335, 345–354, 360–366)**: in $d = n = 1$ with
$L = \mathbb{Z}$, $L_{\mathrm{near}} = \{0\}$, $L_{\mathrm{far}} = \mathbb{Z} \setminus \{0\}$,
$\Omega = [-1/20, 1/20]$, $\nu = 2$, $\lambda = 1$, $\bm m = 0$, $\eta = 7$, $\ell = 3$, and
$r_0 = 69/100$, all literal hypotheses of Corollary 2.5 hold ($M_0 \le 30$ on $\mathbb{D}_0$), yet
$\|R_3(r_0)\| > M_0\,\mathrm{Vol}(\Omega)^2 \frac{\eta^{-3}}{\eta - 1}$. -/
theorem zetaExpansionRemainder_zero_center_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := closedCuboid ![1 / 10]
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L_near : Finset (Fin 1 → ℝ) := {0}
    let L_far : Set (Fin 1 → ℝ) := bravaisLattice (d := 1) A₁ \ (L_near : Set (Fin 1 → ℝ))
    let r₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![69 / 100]
    let η : ℝ := 7
    let D₀ : Set (Fin 1 → ℂ) := ball (0 : Fin 1 → ℂ) (η * (1 : ℝ) * diamInf Ω)
    let M₀ : ℝ := sSup ((fun z ↦ ‖crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) z‖) '' D₀)
    1 < η ∧
      (∀ z ∈ L_far, ∀ y₁ ∈ Ω, ∀ y₂ ∈ Ω,
        η * (1 : ℝ) * diamInf Ω < ‖z + y₁.ofLp + y₂.ofLp‖) ∧
      ‖r₀.ofLp‖ < η * (1 : ℝ) * diamInf Ω ∧
      BddAbove ((fun z ↦ ‖crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) z‖) '' D₀) ∧
      M₀ * (volume.real Ω) ^ 2 * (η ^ (-(3 : ℝ)) / (η - 1)) <
        ‖zetaExpansionRemainder le_rfl A₁ L_near 1 (2 : ℂ) 0 Ω r₀ 3‖ := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := closedCuboid ![1 / 10]
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let L_near : Finset (Fin 1 → ℝ) := {0}
  let L_far : Set (Fin 1 → ℝ) := bravaisLattice (d := 1) A₁ \ (L_near : Set (Fin 1 → ℝ))
  let r₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![69 / 100]
  let η : ℝ := 7
  have hA₁ : A₁.det ≠ 0 := by simp [A₁]
  have hnear_sub : (L_near : Set (Fin 1 → ℝ)) ⊆ bravaisLattice (d := 1) A₁ := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_singleton] at hz; subst hz
    rw [bravaisLattice_def]
    exact ⟨0, by ext i; fin_cases i; simp [bravaisVec_def, embedPar_def, A₁]⟩
  have hdiam_Ω : diamInf Ω = 1 / 10 := by
    rw [diamInf_def]
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [Ω, mem_closedCuboid] at hx hy
      have hx0 := hx 0; have hy0 := hy 0
      simp only [Matrix.cons_val_zero, Set.mem_Icc] at hx0 hy0
      rw [dist_pi_le_iff (by positivity)]
      intro i
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 20]
      let p₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 20]
      have hp₁ : p₁ ∈ Ω := by
        simp only [Ω, mem_closedCuboid]; intro i; fin_cases i; simp [p₁]; norm_num
      have hp₂ : p₂ ∈ Ω := by
        simp only [Ω, mem_closedCuboid]; intro i; fin_cases i; simp [p₂]; norm_num
      have hBdd := ((isCompact_closedCuboid ![1 / 10]).image (PiLp.continuous_ofLp 2 _)).isBounded
      have hd0 : (1 / 10 : ℝ) ≤ dist p₁.ofLp p₂.ofLp := by
        have h0 := dist_le_pi_dist p₁.ofLp p₂.ofLp 0
        simpa [p₁, p₂, Real.dist_eq] using
          (by norm_num : (1 / 10 : ℝ) ≤ |(1 / 20 : ℝ) - -1 / 20|).trans h0
      exact hd0.trans (Metric.dist_le_diam_of_mem hBdd (mem_image_of_mem _ hp₁)
        (mem_image_of_mem _ hp₂))
  have hvol_Ω : volume.real Ω = 1 / 10 := by
    have h2 := setIntegral_closedCuboid_prod (![1 / 10] : Fin 1 → ℝ) fun _ _ ↦ (1 : ℝ)
    simp only [Finset.prod_const_one, setIntegral_const, smul_eq_mul, mul_one] at h2
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h2
    dsimp only [Ω]
    rw [h2, Matrix.cons_val_zero, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hρ₀_eq : η * (1 : ℝ) * diamInf Ω = 7 / 10 := by rw [hdiam_Ω]; dsimp [η]; norm_num
  have hsep_Ω : ∀ z ∈ L_far, ∀ y₁ ∈ Ω, ∀ y₂ ∈ Ω,
      η * (1 : ℝ) * diamInf Ω < ‖z + y₁.ofLp + y₂.ofLp‖ := by
    intro z hz y₁ hy₁ y₂ hy₂
    rw [hρ₀_eq]
    have hz' : z ∈ bravaisLattice (d := 1) A₁ ∧ z ∉ (L_near : Set (Fin 1 → ℝ)) := hz
    rw [bravaisLattice_def] at hz'
    rcases hz'.1 with ⟨m, rfl⟩
    have hm0 : m 0 ≠ 0 := fun h0 ↦ hz'.2 (by
      rw [Finset.mem_coe, Finset.mem_singleton]
      ext i; fin_cases i; simp [bravaisVec_def, embedPar_def, A₁, h0])
    have hm_abs : (1 : ℝ) ≤ |(m 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    simp only [Ω, mem_closedCuboid] at hy₁ hy₂
    have hy1 := hy₁ 0; have hy2 := hy₂ 0
    simp only [Matrix.cons_val_zero, Set.mem_Icc] at hy1 hy2
    have hvec0 : bravaisVec (d := 1) A₁ m 0 = (m 0 : ℝ) := by
      simp [bravaisVec_def, embedPar_def, A₁]
    let w : Fin 1 → ℝ := bravaisVec (d := 1) A₁ m + y₁.ofLp + y₂.ofLp
    have hw0 : (9 / 10 : ℝ) ≤ |w 0| := by
      dsimp only [w]; simp only [Pi.add_apply, hvec0]
      have htri := abs_sub_abs_le_abs_sub (m 0 : ℝ) (-(y₁.ofLp 0 + y₂.ofLp 0))
      rw [sub_neg_eq_add, abs_neg, ← add_assoc] at htri
      have hsum : |y₁.ofLp 0 + y₂.ofLp 0| ≤ 1 / 10 :=
        (abs_add_le _ _).trans (by
          have : |y₁.ofLp 0| ≤ 1 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
          have : |y₂.ofLp 0| ≤ 1 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith)
      linarith
    have hn0 := norm_le_pi_norm w 0
    rw [Real.norm_eq_abs] at hn0
    linarith [hw0.trans hn0]
  have hr₀_norm : ‖r₀.ofLp‖ < η * (1 : ℝ) * diamInf Ω := by
    rw [hρ₀_eq, pi_norm_lt_iff (by norm_num)]
    intro i; fin_cases i; simp [r₀]; norm_num
  -- Identify `crandallZeta` with the meromorphic lattice series `∑_{k ≠ 0} (k - u 0)⁻¹ ^ 2`:
  let f_k : {k : ℤ // k ≠ 0} → (Fin 1 → ℂ) → ℂ := fun k u ↦ (((k.1 : ℂ) - u 0)⁻¹) ^ 2
  let g_lat : (Fin 1 → ℂ) → ℂ := fun u ↦ ∑' k : {k : ℤ // k ≠ 0}, f_k k u
  let U_strip : Set (Fin 1 → ℂ) := {u | (u 0).re ∈ Ioo (-9 / 10 : ℝ) (9 / 10 : ℝ)}
  have hU_strip_open : IsOpen U_strip :=
    isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_apply 0))
  have hf_k_bound : ∀ k : {k : ℤ // k ≠ 0}, ∀ u ∈ U_strip,
      ‖f_k k u‖ ≤ if |k.1| = 1 then 100 else (1 : ℝ) / (k.1 : ℝ) ^ 2 * 25 := by
    intro k u hu
    dsimp only [f_k]
    rw [norm_pow, norm_inv]
    have hu_re : |(u 0).re| < 9 / 10 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
    have hre_ge : |(k.1 : ℝ) - (u 0).re| ≤ ‖(k.1 : ℂ) - u 0‖ := by
      simpa using Complex.abs_re_le_norm ((k.1 : ℂ) - u 0)
    have htri := abs_sub_abs_le_abs_sub (k.1 : ℝ) (u 0).re
    split_ifs with hk1
    · have hk_abs : |(k.1 : ℝ)| = 1 := by exact_mod_cast hk1
      have hge : (1 / 10 : ℝ) ≤ ‖(k.1 : ℂ) - u 0‖ := by linarith
      calc (‖(k.1 : ℂ) - u 0‖⁻¹) ^ 2 ≤ ((1 / 10 : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 2
        _ = 100 := by norm_num
    · have hk2 : 2 ≤ |k.1| := by
        have h1 : 1 ≤ |k.1| := Int.one_le_abs k.2
        omega
      have hk_real : (2 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast hk2
      have hge : (1 / 5 : ℝ) * |(k.1 : ℝ)| ≤ ‖(k.1 : ℂ) - u 0‖ := by linarith
      have hk_pos : 0 < |(k.1 : ℝ)| := by linarith
      calc (‖(k.1 : ℂ) - u 0‖⁻¹) ^ 2 ≤ (((1 / 5 : ℝ) * |(k.1 : ℝ)|)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 2
        _ = (1 : ℝ) / (k.1 : ℝ) ^ 2 * 25 := by
            rw [mul_inv, mul_pow, inv_pow, inv_pow, sq_abs]; field_simp; ring
  have hs_inv : Summable (fun k : {k : ℤ // k ≠ 0} ↦
      if |k.1| = 1 then (0 : ℝ) else (1 : ℝ) / (k.1 : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun k ↦ by
        dsimp only [Function.comp_apply]
        split_ifs
        · positivity
        · exact le_rfl)
      (summable_one_div_int_sq.comp_injective Subtype.val_injective)
  have hB_strip_sum : Summable (fun k : {k : ℤ // k ≠ 0} ↦
      if |k.1| = 1 then (100 : ℝ) else (1 : ℝ) / (k.1 : ℝ) ^ 2 * 25) := by
    have hfin1 : ({k : {k : ℤ // k ≠ 0} | |k.1| = 1}).Finite := by
      refine ({⟨1, one_ne_zero⟩, ⟨-1, neg_ne_zero.mpr one_ne_zero⟩} :
          Finset {k : ℤ // k ≠ 0}).finite_toSet.subset fun k hk ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      exact abs_eq (by positivity) |>.mp hk
    refine summable_of_finite_diff (f := fun k : {k : ℤ // k ≠ 0} ↦
      if |k.1| = 1 then (100 : ℝ) else 0)
      (hfin1.subset fun k hk ↦ by
        simp only [Function.mem_support, ne_eq] at hk
        by_contra hnot; exact hk (ite_eq_right hnot))
      ((hs_inv.mul_right 25).congr fun k ↦ by split_ifs <;> ring)
  have hf_k_diff : ∀ k : {k : ℤ // k ≠ 0}, DifferentiableOn ℂ (f_k k) U_strip := fun k u hu ↦ by
    have hne : (k.1 : ℂ) - u 0 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.intCast_re, Complex.zero_re] at hre
      have heq : (k.1 : ℝ) = (u 0).re := sub_eq_zero.mp hre
      have hk1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs k.2
      have hu1 : |(u 0).re| < 9 / 10 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
      rw [heq] at hk1; linarith
    exact ((((differentiableAt_const (k.1 : ℂ)).sub
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).differentiableAt
        (x := u))).inv hne).pow 2).differentiableWithinAt.congr
      (fun _ _ ↦ rfl) rfl
  have hg_lat_diff : DifferentiableOn ℂ g_lat U_strip :=
    Complex.differentiableOn_tsum_of_summable_norm_pi hU_strip_open hf_k_diff fun u₀ hu₀ ↦ by
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hU_strip_open u₀ hu₀
      exact ⟨ε / 2, half_pos hε, _, (closedBall_subset_ball (half_lt_self hε)).trans hε_sub,
        hB_strip_sum, fun k u hu ↦ hf_k_bound k u
          ((closedBall_subset_ball (half_lt_self hε)).trans hε_sub hu)⟩
  have hy_not_of_Ioo : ∀ y : Fin 1 → ℝ, y 0 ∈ Ioo (-9 / 10 : ℝ) (9 / 10 : ℝ) → y ∉ L_far :=
    fun y hy hyL ↦ by
      have hz' : y ∈ bravaisLattice (d := 1) A₁ ∧ y ∉ (L_near : Set (Fin 1 → ℝ)) := hyL
      rw [bravaisLattice_def] at hz'; rcases hz'.1 with ⟨m, rfl⟩
      have hm0 : m 0 ≠ 0 := fun h0 ↦ hz'.2 (by
        rw [Finset.mem_coe, Finset.mem_singleton]
        ext i; fin_cases i; simp [bravaisVec_def, embedPar_def, A₁, h0])
      have hm_abs : (1 : ℝ) ≤ |(m 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have hv0 : bravaisVec (d := 1) A₁ m 0 = (m 0 : ℝ) := by
        simp [bravaisVec_def, embedPar_def, A₁]
      rw [hv0] at hy; linarith [abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩]
  have hreal_agree : ∀ y : Fin 1 → ℝ, y 0 ∈ Ioo (-9 / 10 : ℝ) (9 / 10 : ℝ) →
      crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) (ofRealPi y) = g_lat (ofRealPi y) := by
    intro y hy
    have hy_not := hy_not_of_Ioo y hy
    rw [crandallZeta_ofRealPi_eq_setZeta zero_lt_one le_rfl hA₁ hnear_sub zero_lt_one
      (ν := (2 : ℂ)) (by norm_num) hy_not, setZeta_of_notMem (2 : ℂ) hy_not]
    let toL : {k : ℤ // k ≠ 0} → ↑L_far := fun k ↦
      ⟨![(k.1 : ℝ)], ⟨by
        rw [bravaisLattice_def]
        exact ⟨![k.1], by ext i; fin_cases i; simp [bravaisVec_def, embedPar_def, A₁]⟩, by
        rw [Finset.mem_coe, Finset.mem_singleton]
        intro h0; have h0' := congr_fun h0 0
        simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0'
        exact k.2 (by exact_mod_cast h0')⟩⟩
    have htoL_bij : Function.Bijective toL := by
      refine ⟨fun k₁ k₂ h ↦ ?_, fun z ↦ ?_⟩
      · ext; have h0 := congr_fun (congrArg Subtype.val h) 0
        simp only [toL, Matrix.cons_val_zero] at h0; exact_mod_cast h0
      · have hz1 : z.1 ∈ bravaisLattice (d := 1) A₁ := z.2.1
        rw [bravaisLattice_def] at hz1; rcases hz1 with ⟨m, hm⟩
        have hm0 : m 0 ≠ 0 := fun h0 ↦ z.2.2 (by
          rw [Finset.mem_coe, Finset.mem_singleton, ← hm]
          ext i; fin_cases i; simp [bravaisVec_def, embedPar_def, A₁, h0])
        refine ⟨⟨m 0, hm0⟩, Subtype.ext ?_⟩
        rw [← hm]; ext i; fin_cases i; simp [toL, bravaisVec_def, embedPar_def, A₁]
    rw [← (Equiv.ofBijective toL htoL_bij).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.ofBijective_apply, toL, f_k]
    have hnorm1 : ‖WithLp.toLp 2 (![(k.1 : ℝ)] - y)‖ = |(k.1 : ℝ) - y 0| := by
      rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change Real.sqrt (‖(k.1 : ℝ) - y 0‖ ^ 2) = |(k.1 : ℝ) - y 0|
      rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    have hne_ky : |(k.1 : ℝ) - y 0| ≠ 0 := by
      rw [abs_ne_zero, sub_ne_zero]; intro heq
      have hk1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs k.2
      rw [heq] at hk1; linarith [abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩]
    have hpos_ky : 0 < |(k.1 : ℝ) - y 0| := lt_of_le_of_ne (abs_nonneg _) hne_ky.symm
    have hrpow_inv : (|(k.1 : ℝ) - y 0|) ^ (-2 : ℝ) = (((k.1 : ℝ) - y 0)⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos_ky.le,
        Real.rpow_natCast, sq_abs, inv_pow]
    rw [hnorm1, show (-(2 : ℂ)) = ((-2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpos_ky.le, hrpow_inv]
    simp [ofRealPi_apply]
  let r_cb : ℝ := 705 / 1000
  have hcb_cone : closedBall (0 : Fin 1 → ℂ) r_cb ⊆ farConeDomain L_far := by
    intro u hu; rw [farConeDomain_def]; intro z hz
    have hz' : z ∈ bravaisLattice (d := 1) A₁ ∧ z ∉ (L_near : Set (Fin 1 → ℝ)) := hz
    rw [bravaisLattice_def] at hz'; rcases hz'.1 with ⟨m, rfl⟩
    have hm0 : m 0 ≠ 0 := fun h0 ↦ hz'.2 (by
      rw [Finset.mem_coe, Finset.mem_singleton]
      ext i; fin_cases i; simp [bravaisVec_def, embedPar_def, A₁, h0])
    have hm_sq : (1 : ℝ) ≤ (m 0 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(m 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      nlinarith [sq_abs (m 0 : ℝ)]
    have hu0_norm : ‖u 0‖ ≤ r_cb :=
      (norm_le_pi_norm u 0).trans (by simpa using mem_closedBall_iff_norm.mp hu)
    have hu0_sq : (u 0).re ^ 2 + (u 0).im ^ 2 ≤ r_cb ^ 2 := by
      have hnsq : (u 0).re ^ 2 + (u 0).im ^ 2 = ‖u 0‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hnsq]; exact pow_le_pow_left₀ (norm_nonneg _) hu0_norm 2
    rw [Complex.inComplexCone_iff_re_euclidSq_pos, Complex.re_euclidSq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Pi.sub_apply, ofRealPi_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, zero_sub, neg_sq]
    have hv0 : bravaisVec (d := 1) A₁ m 0 = (m 0 : ℝ) := by
      simp [bravaisVec_def, embedPar_def, A₁]
    rw [hv0]; dsimp [r_cb] at hu0_sq
    nlinarith [sq_nonneg ((m 0 : ℝ) - 2 * (u 0).re)]
  have hcb_strip : closedBall (0 : Fin 1 → ℂ) r_cb ⊆ U_strip := by
    intro u hu
    have hu0_re : |(u 0).re| ≤ r_cb :=
      (Complex.abs_re_le_norm (u 0)).trans
        ((norm_le_pi_norm u 0).trans (by simpa using mem_closedBall_iff_norm.mp hu))
    rcases abs_le.mp hu0_re with ⟨h1, h2⟩
    dsimp [U_strip, r_cb] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  have hp1_two : ∀ j : ℕ, (2 : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j hj ↦ by
    have hre := congrArg Complex.re hj; simp at hre
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hcrand_diff := differentiableOn_crandallZeta (d := 1) (n := 1) le_rfl hA₁ L_near
    zero_lt_one hp1_two (Or.inl rfl)
  have hU_far_open := isOpen_farConeDomain (d := 1) le_rfl hA₁
    (Set.sdiff_subset (t := (L_near : Set (Fin 1 → ℝ))))
  have heq_D₀ : ∀ z ∈ ball (0 : Fin 1 → ℂ) (7 / 10),
      crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) z = g_lat z := by
    intro z hz
    have hr_cb_pos : 0 < r_cb := by dsimp [r_cb]; positivity
    have hpi_cb1 : (Set.univ.pi fun j : Fin 1 ↦ closedBall ((0 : Fin 1 → ℂ) j) r_cb) ⊆
        farConeDomain L_far := by rw [← closedBall_pi 0 hr_cb_pos.le]; exact hcb_cone
    have hpi_cb2 : (Set.univ.pi fun j : Fin 1 ↦ closedBall ((0 : Fin 1 → ℂ) j) r_cb) ⊆
        U_strip := by rw [← closedBall_pi 0 hr_cb_pos.le]; exact hcb_strip
    have hz_pi : z ∈ Set.univ.pi (fun j : Fin 1 ↦ ball ((0 : Fin 1 → ℂ) j) r_cb) := by
      rw [← ball_pi 0 hr_cb_pos]; exact ball_subset_ball (by dsimp [r_cb]; norm_num) hz
    have hts1 := Complex.hasSum_holomorphicTaylorCoeff hU_far_open hcrand_diff
      (fun _ ↦ hr_cb_pos) hpi_cb1 hz_pi
    have hts2 := Complex.hasSum_holomorphicTaylorCoeff hU_strip_open hg_lat_diff
      (fun _ ↦ hr_cb_pos) hpi_cb2 hz_pi
    rw [← hts1.tsum_eq, ← hts2.tsum_eq]
    refine tsum_congr fun α ↦ ?_
    congr 1
    have h0_mem1 : ofRealPi (0 : Fin 1 → ℝ) ∈ farConeDomain L_far :=
      hcb_cone (by simp [hr_cb_pos.le])
    have h0_mem2 : ofRealPi (0 : Fin 1 → ℝ) ∈ U_strip := hcb_strip (by simp [hr_cb_pos.le])
    have han1 := hcrand_diff.analyticAt_of_finiteDimensional (hU_far_open.mem_nhds h0_mem1)
    have han2 := hg_lat_diff.analyticAt_of_finiteDimensional (hU_strip_open.mem_nhds h0_mem2)
    have hc1 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff han1 α
    have hc2 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff han2 α
    have hfac_ne : (MultiIndex.factorial α : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (MultiIndex.factorial_pos α).ne'
    have hev_real : ∀ᶠ y : Fin 1 → ℝ in 𝓝 0,
        crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) (ofRealPi y) =
          cplxEmbed ℝ (realSetZeta L_far 2 y) ∧
        g_lat (ofRealPi y) = cplxEmbed ℝ (realSetZeta L_far 2 y) := by
      have hop : IsOpen {y : Fin 1 → ℝ | y 0 ∈ Ioo (-9 / 10 : ℝ) (9 / 10 : ℝ)} :=
        isOpen_Ioo.preimage (continuous_apply 0)
      filter_upwards [hop.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-9 / 10) (9 / 10))] with y hy
      have hcr := crandallZeta_ofRealPi_eq_setZeta zero_lt_one le_rfl hA₁ hnear_sub zero_lt_one
        (ν := (2 : ℂ)) (by norm_num) (hy_not_of_Ioo y hy)
      rw [show cplxEmbed ℝ (realSetZeta L_far 2 y) = (realSetZeta L_far 2 y : ℂ) by
        simp [cplxEmbed_apply], ofReal_realSetZeta_eq_setZeta]
      exact ⟨hcr, (hreal_agree y hy).symm.trans hcr⟩
    have hp_eq : partialDerivVec ℂ α (crandallZeta le_rfl A₁ L_near 1 (2 : ℂ)) (ofRealPi 0) =
        partialDerivVec ℂ α g_lat (ofRealPi 0) := by
      rw [partialDerivVec_eq_ofReal han1 (hev_real.mono fun _ h ↦ h.1) α,
        partialDerivVec_eq_ofReal han2 (hev_real.mono fun _ h ↦ h.2) α]
    rw [ofRealPi_zero] at hc1 hc2 hp_eq
    rw [smul_eq_mul] at hc1 hc2
    exact mul_left_cancel₀ hfac_ne (hc1.symm.trans (hp_eq.trans hc2))
  have hbound_30 : ∀ z ∈ ball (0 : Fin 1 → ℂ) (7 / 10),
      ‖crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) z‖ ≤ 30 := by
    intro z hz
    rw [heq_D₀ z hz]
    have hz_norm : ‖z 0‖ < 7 / 10 :=
      (norm_le_pi_norm z 0).trans_lt (by simpa using mem_ball_iff_norm.mp hz)
    have hk_D₀ : ∀ k : {k : ℤ // k ≠ 0},
        ‖f_k k z‖ ≤ if |k.1| = 1 then 100 / 9 else (1 : ℝ) / (k.1 : ℝ) ^ 2 * 3 := fun k ↦ by
      dsimp only [f_k]; rw [norm_pow, norm_inv]
      have htri : |(k.1 : ℝ)| - ‖z 0‖ ≤ ‖(k.1 : ℂ) - z 0‖ := by
        simpa [Complex.norm_intCast] using norm_sub_norm_le (k.1 : ℂ) (z 0)
      split_ifs with hk1
      · have hk_abs : |(k.1 : ℝ)| = 1 := by exact_mod_cast hk1
        have hge : (3 / 10 : ℝ) ≤ ‖(k.1 : ℂ) - z 0‖ := by linarith
        calc (‖(k.1 : ℂ) - z 0‖⁻¹) ^ 2 ≤ ((3 / 10 : ℝ)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 2
          _ = 100 / 9 := by norm_num
      · have hk2 : 2 ≤ |k.1| := by have := Int.one_le_abs k.2; omega
        have hk_real : (2 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast hk2
        have hge : (13 / 20 : ℝ) * |(k.1 : ℝ)| ≤ ‖(k.1 : ℂ) - z 0‖ := by linarith
        calc (‖(k.1 : ℂ) - z 0‖⁻¹) ^ 2 ≤ (((13 / 20 : ℝ) * |(k.1 : ℝ)|)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 2
          _ = (1 : ℝ) / (k.1 : ℝ) ^ 2 * (400 / 169) := by
              rw [mul_inv, mul_pow, inv_pow, inv_pow, sq_abs]; field_simp; ring
          _ ≤ (1 : ℝ) / (k.1 : ℝ) ^ 2 * 3 :=
              mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have hz_strip : z ∈ U_strip := by
      have hre : |(z 0).re| < 7 / 10 := (Complex.abs_re_le_norm (z 0)).trans_lt hz_norm
      rcases abs_lt.mp hre with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have hfk_sum : Summable (fun k : {k : ℤ // k ≠ 0} ↦ ‖f_k k z‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hf_k_bound k z hz_strip)
        hB_strip_sum
    calc ‖g_lat z‖ ≤ ∑' k : {k : ℤ // k ≠ 0}, ‖f_k k z‖ := norm_tsum_le_tsum_norm hfk_sum
      _ ≤ 30 := by
          refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun u ↦ ?_
          let s1 : Finset {k : ℤ // k ≠ 0} :=
            {⟨1, one_ne_zero⟩, ⟨-1, neg_ne_zero.mpr one_ne_zero⟩}
          calc ∑ k ∈ u, ‖f_k k z‖
              ≤ ∑ k ∈ u, (if |k.1| = 1 then (100 / 9 : ℝ) else (1 : ℝ) / (k.1 : ℝ) ^ 2 * 3) :=
                Finset.sum_le_sum fun k _ ↦ hk_D₀ k
            _ = (∑ k ∈ u, if |k.1| = 1 then (100 / 9 : ℝ) else 0) +
                  (∑ k ∈ u, if |k.1| = 1 then (0 : ℝ) else (1 : ℝ) / (k.1 : ℝ) ^ 2) * 3 := by
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
            _ ≤ 200 / 9 + 2 * 3 := by
                refine add_le_add ?_ (mul_le_mul_of_nonneg_right
                  ((hs_inv.sum_le_tsum u fun _ _ ↦ by split_ifs <;> positivity).trans
                    tsum_inv_sq_ge_two_le) (by positivity))
                have hsub1 : (u.filter fun k ↦ |k.1| = 1) ⊆ s1 := by
                  intro k hk; simp only [Finset.mem_filter] at hk
                  simp only [s1, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
                  exact abs_eq (by positivity) |>.mp hk.2
                rw [← Finset.sum_filter]
                calc ∑ _k ∈ u.filter (fun k ↦ |k.1| = 1), (100 / 9 : ℝ)
                    ≤ ∑ _k ∈ s1, (100 / 9 : ℝ) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity
                  _ ≤ 200 / 9 := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                      have : (s1.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_insert_le _ _
                      nlinarith
            _ ≤ 30 := by norm_num
  let D₀ : Set (Fin 1 → ℂ) := ball (0 : Fin 1 → ℂ) (η * (1 : ℝ) * diamInf Ω)
  have hbdd_D₀ : BddAbove ((fun z ↦ ‖crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) z‖) '' D₀) := by
    refine ⟨30, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    dsimp only [D₀] at hz; rw [hρ₀_eq] at hz; exact hbound_30 z hz
  have hM₀_le : sSup ((fun z ↦ ‖crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) z‖) '' D₀) ≤ 30 := by
    refine csSup_le (Nonempty.image _ ⟨0, by dsimp [D₀]; rw [hρ₀_eq]; simp⟩) ?_
    rintro _ ⟨z, hz, rfl⟩; dsimp only [D₀] at hz; rw [hρ₀_eq] at hz; exact hbound_30 z hz
  have hr₀_cb_main : closedBall (ofRealPi r₀.ofLp) (3 / 20) ⊆ farConeDomain L_far := by
    refine closedBall_subset_farConeDomain_of_euclid_sep (by positivity) fun z hz ↦ ?_
    have hz' : z ∈ bravaisLattice (d := 1) A₁ ∧ z ∉ (L_near : Set (Fin 1 → ℝ)) := hz
    rw [bravaisLattice_def] at hz'; rcases hz'.1 with ⟨m, rfl⟩
    have hm0 : m 0 ≠ 0 := fun h0 ↦ hz'.2 (by
      rw [Finset.mem_coe, Finset.mem_singleton]
      ext i; fin_cases i; simp [bravaisVec_def, embedPar_def, A₁, h0])
    have hv0 : bravaisVec (d := 1) A₁ m 0 = (m 0 : ℝ) := by
      simp [bravaisVec_def, embedPar_def, A₁]
    have hnorm_ge : (31 / 100 : ℝ) ≤ ‖WithLp.toLp 2 (bravaisVec (d := 1) A₁ m - r₀.ofLp)‖ := by
      rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change (31 / 100 : ℝ) ≤ Real.sqrt (‖bravaisVec (d := 1) A₁ m 0 - 69 / 100‖ ^ 2)
      rw [hv0, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      rcases lt_trichotomy (m 0) 0 with hlt | h0 | hgt
      · have : (m 0 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · exact absurd h0 hm0
      · have : (1 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        rw [abs_of_pos (by linarith)]; linarith
    rw [Nat.cast_one, Real.sqrt_one]; linarith
  have hr₀_deriv_even : ∀ j : ℕ, 2 ≤ j →
      partialDerivVec ℂ ![2 * j] (crandallZeta le_rfl A₁ L_near 1 (2 : ℂ)) (ofRealPi r₀.ofLp) =
        (((∑' k : {k : ℤ // k ≠ 0},
          ((2 * j + 1).factorial : ℝ) * (((k.1 : ℝ) - 69 / 100)⁻¹) ^ (2 * j + 2)) : ℝ) : ℂ) := by
    intro j _
    let c_r₀ : Fin 1 → ℂ := ofRealPi r₀.ofLp
    have hball_r₀ : ball c_r₀ (1 / 10) ⊆ U_strip := by
      intro w hw
      have h1 : ‖(w - c_r₀) 0‖ < 1 / 10 :=
        (norm_le_pi_norm (w - c_r₀) 0).trans_lt (mem_ball_iff_norm.mp hw)
      have h1' : ‖w 0 - (69 / 100 : ℂ)‖ < 1 / 10 := by
        simpa [c_r₀, r₀, ofRealPi_apply] using h1
      have hw0 : |(w 0).re - 69 / 100| < 1 / 10 := by
        simpa using (Complex.abs_re_le_norm (w 0 - (69 / 100 : ℂ))).trans_lt h1'
      rcases abs_lt.mp hw0 with ⟨h1'', h2''⟩; exact ⟨by linarith, by linarith⟩
    have han_cr := hcrand_diff.analyticAt_of_finiteDimensional
      (hU_far_open.mem_nhds (hr₀_cb_main (mem_closedBall_self (by positivity))))
    have han_gl := hg_lat_diff.analyticAt_of_finiteDimensional
      (hU_strip_open.mem_nhds (hball_r₀ (mem_ball_self (by positivity))))
    have hev_r₀ : ∀ᶠ y : Fin 1 → ℝ in 𝓝 r₀.ofLp,
        crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) (ofRealPi y) =
          cplxEmbed ℝ (realSetZeta L_far 2 y) ∧
        g_lat (ofRealPi y) = cplxEmbed ℝ (realSetZeta L_far 2 y) := by
      have hop : IsOpen {y : Fin 1 → ℝ | y 0 ∈ Ioo (-9 / 10 : ℝ) (9 / 10 : ℝ)} :=
        isOpen_Ioo.preimage (continuous_apply 0)
      filter_upwards [hop.mem_nhds (by simp [r₀]; norm_num)] with y hy
      have hcr := crandallZeta_ofRealPi_eq_setZeta zero_lt_one le_rfl hA₁ hnear_sub zero_lt_one
        (ν := (2 : ℂ)) (by norm_num) (hy_not_of_Ioo y hy)
      rw [show cplxEmbed ℝ (realSetZeta L_far 2 y) = (realSetZeta L_far 2 y : ℂ) by
        simp [cplxEmbed_apply], ofReal_realSetZeta_eq_setZeta]
      exact ⟨hcr, (hreal_agree y hy).symm.trans hcr⟩
    have hp_eq : partialDerivVec ℂ ![2 * j] (crandallZeta le_rfl A₁ L_near 1 (2 : ℂ)) c_r₀ =
        partialDerivVec ℂ ![2 * j] g_lat c_r₀ := by
      rw [partialDerivVec_eq_ofReal han_cr (hev_r₀.mono fun _ h ↦ h.1) ![2 * j],
        partialDerivVec_eq_ofReal han_gl (hev_r₀.mono fun _ h ↦ h.2) ![2 * j]]
    have hts_d := Complex.hasSum_partialDerivVec_tsum (by positivity : (0 : ℝ) < 1 / 10)
      (fun (k : {k : ℤ // k ≠ 0}) ↦ (hf_k_diff k).mono hball_r₀) hB_strip_sum
      (fun k w hw ↦ hf_k_bound k w (hball_r₀ hw)) ![2 * j]
    rw [hp_eq, ← hts_d.tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hne_k : (k.1 : ℂ) - c_r₀ 0 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [c_r₀, r₀, ofRealPi_apply, Matrix.cons_val_zero, Complex.sub_re,
        Complex.intCast_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hm_abs : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs k.2
      have : |(k.1 : ℝ)| = 69 / 100 := by rw [show (k.1 : ℝ) = 69 / 100 by linarith]; norm_num
      linarith
    rw [partialDerivVec_inv_sub_pow_1d k.1 (2 * j) hne_k]
    simp [c_r₀, r₀, ofRealPi_apply]
  have hrem_sum : Summable (fun α : {α : MultiIndex 1 // 3 < α.degree} ↦
      ((shapeMomentIntegral α.1 Ω : ℂ) / (α.1.factorial : ℂ)) *
        partialDerivVec ℂ (0 + α.1) (crandallZeta le_rfl A₁ L_near 1 (2 : ℂ))
          (ofRealPi r₀.ofLp)) :=
    (zetaCorrectionIntegral_eq_tsum_shapeMoment le_rfl hA₁ L_near zero_lt_one hp1_two (Or.inl rfl)
      0 (isCompact_closedCuboid ![1 / 10]) (by rw [hdiam_Ω]; norm_num)
      hr₀_cb_main).1.comp_injective Subtype.val_injective
  have hterm_re_nn : ∀ α : {α : MultiIndex 1 // 3 < α.degree},
      0 ≤ (((shapeMomentIntegral α.1 Ω : ℂ) / (α.1.factorial : ℂ)) *
        partialDerivVec ℂ (0 + α.1) (crandallZeta le_rfl A₁ L_near 1 (2 : ℂ))
          (ofRealPi r₀.ofLp)).re := by
    intro α
    rw [zero_add]
    have hdeg_α : α.1 0 = α.1.degree := by
      rw [MultiIndex.degree_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rcases Nat.even_or_odd (α.1 0) with ⟨j, hj⟩ | hodd
    · have hj_ge2 : 2 ≤ j := by have := α.2; omega
      have hα_eq : α.1 = ![2 * j] := by ext i; fin_cases i; simp [hj]; ring
      have hα_smul : (![2 * j] : MultiIndex 1) = 2 • ![j] := by ext i; fin_cases i; simp
      rw [hα_eq, hr₀_deriv_even j hj_ge2]
      have hmom_pos : 0 ≤ shapeMomentIntegral (2 • (![j] : MultiIndex 1)) Ω := by
        dsimp only [Ω]
        rw [shapeMomentIntegral_two_smul_closedCuboid ![j] (fun i ↦ by fin_cases i; norm_num)]
        refine Finset.prod_nonneg fun i _ ↦ ?_
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        have hc0 : (![1 / 10] : Fin 1 → ℝ) 0 = 1 / 10 := rfl
        rw [hc0]; positivity
      rw [hα_smul]
      change 0 ≤ (((shapeMomentIntegral (2 • (![j] : MultiIndex 1)) Ω : ℂ) /
          (MultiIndex.factorial (2 • (![j] : MultiIndex 1)) : ℂ)) * _).re
      rw [re_div_natCast_mul_ofReal]
      refine mul_nonneg (div_nonneg hmom_pos (Nat.cast_nonneg _)) (tsum_nonneg fun k ↦ ?_)
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    · rw [shapeMomentIntegral_closedCuboid_eq_zero_of_odd_coord _ ⟨0, hodd⟩]; simp
  let α₄ : {α : MultiIndex 1 // 3 < α.degree} :=
    ⟨![4], by simp [MultiIndex.degree_def]⟩
  have hterm_α₄_ge : (1000000 : ℝ) / 2662511043 ≤
      (((shapeMomentIntegral α₄.1 Ω : ℂ) / (α₄.1.factorial : ℂ)) *
        partialDerivVec ℂ (0 + α₄.1) (crandallZeta le_rfl A₁ L_near 1 (2 : ℂ))
          (ofRealPi r₀.ofLp)).re := by
    dsimp only [α₄]
    rw [zero_add, show (![4] : MultiIndex 1) = ![2 * 2] by rfl, hr₀_deriv_even 2 le_rfl]
    have hsmul4 : (![2 * 2] : MultiIndex 1) = 2 • (![2] : MultiIndex 1) := by
      ext i; fin_cases i; simp
    have hmom4 : shapeMomentIntegral (![2 * 2] : MultiIndex 1) Ω /
        (MultiIndex.factorial (![2 * 2] : MultiIndex 1) : ℝ) =
          (2 : ℝ) / (6 : ℕ).factorial * (1 / 10) ^ 6 := by
      have hf : (MultiIndex.factorial (![2 * 2] : MultiIndex 1) : ℝ) =
          ∏ i : Fin 1, ((2 * (![2] : MultiIndex 1) i).factorial : ℝ) := by
        rw [MultiIndex.factorial_def, Nat.cast_prod]; rfl
      dsimp only [Ω]
      rw [hf, hsmul4, shapeMomentIntegral_two_smul_closedCuboid_div_factorial ![2]
        (fun i ↦ by fin_cases i; norm_num)]; simp
    change _ ≤ (((shapeMomentIntegral (![2 * 2] : MultiIndex 1) Ω : ℂ) /
        (MultiIndex.factorial (![2 * 2] : MultiIndex 1) : ℂ)) * _).re
    rw [re_div_natCast_mul_ofReal, hmom4]
    have hterm6_nn : ∀ k : {k : ℤ // k ≠ 0},
        0 ≤ ((2 * 2 + 1).factorial : ℝ) * (((k.1 : ℝ) - 69 / 100)⁻¹) ^ (2 * 2 + 2) := fun k ↦ by
      rw [show 2 * 2 + 2 = 2 * 3 by rfl, pow_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sq_nonneg _) 3)
    have hsum_k : Summable (fun k : {k : ℤ // k ≠ 0} ↦
        ((2 * 2 + 1).factorial : ℝ) * (((k.1 : ℝ) - 69 / 100)⁻¹) ^ (2 * 2 + 2)) := by
      have hdom : Summable (fun z : ℤ ↦ (120 * (100 / 31) ^ 6 : ℝ) * ((1 : ℝ) / (z : ℝ) ^ 2)) :=
        summable_one_div_int_sq.mul_left _
      refine Summable.of_nonneg_of_le hterm6_nn (fun k ↦ ?_)
        (hdom.comp_injective Subtype.val_injective)
      dsimp only [Function.comp_apply]
      have hk1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs k.2
      have hge : (31 / 100 : ℝ) * |(k.1 : ℝ)| ≤ |(k.1 : ℝ) - 69 / 100| := by
        have htri := abs_sub_abs_le_abs_sub (k.1 : ℝ) (69 / 100 : ℝ)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 69 / 100)] at htri; linarith
      have hinv6 : (((k.1 : ℝ) - 69 / 100)⁻¹) ^ 6 ≤
          ((100 / 31 : ℝ) ^ 6) * ((1 : ℝ) / (k.1 : ℝ) ^ 2) := by
        have h1 : (((k.1 : ℝ) - 69 / 100)⁻¹) ^ 6 = (|(k.1 : ℝ) - 69 / 100|⁻¹) ^ 6 := by
          rw [inv_pow, inv_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, ← sq_abs]
        have h2 : (|(k.1 : ℝ) - 69 / 100|⁻¹) ^ 6 ≤ (((31 / 100 : ℝ) * |(k.1 : ℝ)|)⁻¹) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 6
        have hpow6 : |(k.1 : ℝ)| ^ 2 ≤ |(k.1 : ℝ)| ^ 6 := pow_le_pow_right₀ hk1 (by omega)
        have h3 : (((31 / 100 : ℝ) * |(k.1 : ℝ)|)⁻¹) ^ 6 ≤
            ((100 / 31 : ℝ) ^ 6) * ((1 : ℝ) / |(k.1 : ℝ)| ^ 2) := by
          rw [mul_inv, mul_pow, show ((31 / 100 : ℝ)⁻¹) = 100 / 31 by norm_num, inv_pow]
          exact mul_le_mul_of_nonneg_left
            (by rw [one_div]; exact inv_anti₀ (by positivity) hpow6) (by positivity)
        rw [sq_abs] at h3; exact h1.trans_le (h2.trans h3)
      have hf5 : ((2 * 2 + 1).factorial : ℝ) = 120 := by norm_num
      change ((2 * 2 + 1).factorial : ℝ) * (((k.1 : ℝ) - 69 / 100)⁻¹) ^ 6 ≤
        (120 * (100 / 31) ^ 6) * (1 / (k.1 : ℝ) ^ 2)
      rw [hf5]; nlinarith
    let k1 : {k : ℤ // k ≠ 0} := ⟨1, one_ne_zero⟩
    have hk1_le : ((2 * 2 + 1).factorial : ℝ) * (((k1.1 : ℝ) - 69 / 100)⁻¹) ^ (2 * 2 + 2) ≤
        ∑' k : {k : ℤ // k ≠ 0},
          ((2 * 2 + 1).factorial : ℝ) * (((k.1 : ℝ) - 69 / 100)⁻¹) ^ (2 * 2 + 2) := by
      simpa using hsum_k.sum_le_tsum {k1} fun k _ ↦ hterm6_nn k
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk1_le (by positivity))
    dsimp [k1]; norm_num
  have hrem_ge : (1000000 : ℝ) / 2662511043 ≤
      ‖zetaExpansionRemainder le_rfl A₁ L_near 1 (2 : ℂ) 0 Ω r₀ 3‖ := by
    rw [zetaExpansionRemainder_def]
    have hre_sum : Summable (fun α : {α : MultiIndex 1 // 3 < α.degree} ↦
        (((shapeMomentIntegral α.1 Ω : ℂ) / (α.1.factorial : ℂ)) *
          partialDerivVec ℂ (0 + α.1) (crandallZeta le_rfl A₁ L_near 1 (2 : ℂ))
            (ofRealPi r₀.ofLp)).re) :=
      Complex.reCLM.summable hrem_sum
    have hre_tsum := Complex.re_tsum hrem_sum
    have h1 := hre_sum.sum_le_tsum {α₄} fun α _ ↦ hterm_re_nn α
    simp only [Finset.sum_singleton] at h1
    exact (hterm_α₄_ge.trans (h1.trans_eq hre_tsum.symm)).trans (Complex.re_le_norm _)
  refine ⟨by norm_num [η], hsep_Ω, hr₀_norm, hbdd_D₀, ?_⟩
  have hrhs_le : sSup ((fun z ↦ ‖crandallZeta le_rfl A₁ L_near 1 (2 : ℂ) z‖) '' D₀) *
      (volume.real Ω) ^ 2 * (η ^ (-(3 : ℝ)) / (η - 1)) ≤ 1 / 6860 := by
    rw [hvol_Ω]
    have hη_val : η ^ (-(3 : ℝ)) / (η - 1) = 1 / 2058 := by
      dsimp [η]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]; norm_num
    rw [hη_val]; nlinarith [hM₀_le]
  exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le (by norm_num) hrem_ge)

/-- **3D Thin-Film Micromagnetic Joint Non-Vacuity Certificate**: in $d = 3, n = 2$ with square
thin-film lattice $L = \mathbb{Z}^2 \times \{0\}$, symmetric finite near-field
$L_{\mathrm{near}} = \{\bm 0, \bm e_1, -\bm e_1\}$, cubic cell $\Omega = [-1/40, 1/40]^3$, dipolar
exponent $\nu = 3 > 2$, $\lambda = 1$, $\bm r = \bm 0$, and $\eta = 3/2 > 1$, the periodic
Dirichlet potential, cuboid even-order zeta expansion (Theorem 2.3), Crandall derivative
representation (Theorem 2.6), and exponential truncation bound (Corollary 2.5) all hold jointly. -/
theorem joint_nonvacuity_cuboid_zeta_expansion :
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hn₂₃ : 2 ≤ 3 := by decide
    let L_near : Finset (Fin 3 → ℝ) := {0, ![1, 0, 0], ![-1, 0, 0]}
    let L_far : Set (Fin 3 → ℝ) := bravaisLattice (d := 3) A₂ \ (L_near : Set (Fin 3 → ℝ))
    let c₃ : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := closedCuboid c₃
    let η : ℝ := 3 / 2
    Summable (fun z : ↑(bravaisLattice (d := 3) A₂) ↦ periodicPotentialSummand 3 0 Ω 0 z.1) ∧
      ((periodicPotentialDirichlet A₂ 3 0 Ω 0 : ℝ) : ℂ) =
        (∑ z ∈ L_near, (interactionSummand 3 0 Ω (WithLp.toLp 2 z) : ℂ)) +
          ∑' α : MultiIndex 3,
            ((2 : ℂ) ^ 3 / (∏ i : Fin 3, ((2 * (α i + 1)).factorial : ℂ)) *
              (∏ i : Fin 3, (c₃ i : ℂ) ^ (2 * (α i + 1)))) *
              partialDerivVec ℂ (2 • α) (crandallZeta hn₂₃ A₂ L_near 1 (3 : ℂ)) (ofRealPi 0) ∧
      (∀ α : MultiIndex 3,
        partialDerivVec ℂ (2 • α) (crandallZeta hn₂₃ A₂ L_near 1 (3 : ℂ)) (ofRealPi 0) =
          (((Real.pi / (1 : ℝ) ^ 2 : ℝ) : ℂ) ^ ((3 : ℂ) / 2) / Complex.Gamma ((3 : ℂ) / 2)) *
            ((∑' z : ↑L_far, (-1 : ℂ) ^ MultiIndex.degree (2 • α) *
                (((1 : ℝ) : ℂ) ^ MultiIndex.degree (2 • α))⁻¹ *
                partialDerivVec ℂ (2 • α) (Complex.upperCrandall (3 : ℂ))
                  (fun i ↦ ((z : Fin 3 → ℝ) i - (ofRealPi 0) i) / ((1 : ℝ) : ℂ))) -
              (∑ z ∈ L_near, (-1 : ℂ) ^ MultiIndex.degree (2 • α) *
                (((1 : ℝ) : ℂ) ^ MultiIndex.degree (2 • α))⁻¹ *
                partialDerivVec ℂ (2 • α) (Complex.lowerCrandall (3 : ℂ))
                  (fun i ↦ (z i - (ofRealPi 0) i) / ((1 : ℝ) : ℂ))) +
              (((1 : ℝ) ^ 2 / bravaisVolume A₂ : ℝ) : ℂ) *
                ∑' k : ↑(bravaisDualLattice A₂),
                  (∏ i : Fin 2,
                    (-2 * Real.pi * Complex.I * ((k : Fin 2 → ℝ) i : ℂ)) ^
                      (projPar hn₂₃ (2 • α) i)) *
                  Complex.exp (-2 * Real.pi * Complex.I *
                    ∑ i : Fin 2, ((k : Fin 2 → ℝ) i : ℂ) * projPar hn₂₃ (ofRealPi 0) i) *
                  (((1 : ℝ) : ℂ) ^ MultiIndex.degree (projPerp hn₂₃ (2 • α)))⁻¹ *
                  partialDerivVec ℂ (projPerp hn₂₃ (2 • α))
                    (Complex.incompleteBessel ((2 : ℂ) - (3 : ℂ))
                      (WithLp.toLp 2 ((1 : ℝ) • (k : Fin 2 → ℝ))))
                    (fun j ↦ projPerp hn₂₃ (ofRealPi 0) j / ((1 : ℝ) : ℂ)))) ∧
      (∀ ℓ : ℕ,
        let M := sSup ((fun z ↦ ‖partialDerivVec ℂ 0 (crandallZeta hn₂₃ A₂ L_near 1 (3 : ℂ)) z‖) ''
          ball (0 : Fin 3 → ℂ) (η * (3 : ℝ) * diamInf Ω))
        ‖zetaExpansionRemainder hn₂₃ A₂ L_near 1 (3 : ℂ) 0 Ω 0 ℓ‖ ≤
          M * (volume.real Ω) ^ 2 * (η ^ (-(ℓ : ℝ)) / (η - 1))) := by
  intro A₂ hn₂₃ L_near L_far c₃ Ω η
  have hA₂ : A₂.det ≠ 0 := by simp [A₂]
  have hc₃ : ∀ i : Fin 3, 0 < c₃ i := fun i ↦ by fin_cases i <;> norm_num [c₃]
  have hnear : (L_near : Set (Fin 3 → ℝ)) ⊆ bravaisLattice (d := 3) A₂ := by
    intro z hz
    simp only [L_near, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rw [bravaisLattice_def]
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, by ext i; fin_cases i <;> simp [bravaisVec_def, embedPar_def, A₂]⟩
    · exact ⟨![1, 0], by ext i; fin_cases i <;> simp [bravaisVec_def, embedPar_def, A₂]⟩
    · exact ⟨![-1, 0], by ext i; fin_cases i <;> simp [bravaisVec_def, embedPar_def, A₂]⟩
  have hsymm : ∀ z ∈ L_near, -z ∈ L_near := by
    intro z hz; simp only [L_near, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · left; ext i; simp
    · right; right; ext i; fin_cases i <;> simp
    · right; left; ext i; fin_cases i <;> simp
  have hdiam_Ω : diamInf Ω = 1 / 20 := by
    rw [diamInf_def]; apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [Ω, mem_closedCuboid] at hx hy
      rw [dist_pi_le_iff (by positivity)]
      intro i
      have hxi := hx i; have hyi := hy i
      have hci : c₃ i = 1 / 20 := by fin_cases i <;> rfl
      rw [Set.mem_Icc, hci] at hxi hyi
      rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 40, 0, 0]
      let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 40, 0, 0]
      have hp₁ : p₁ ∈ Ω := by
        simp only [Ω, mem_closedCuboid]; intro i; fin_cases i <;> simp [p₁, c₃] <;> norm_num
      have hp₂ : p₂ ∈ Ω := by
        simp only [Ω, mem_closedCuboid]; intro i; fin_cases i <;> simp [p₂, c₃] <;> norm_num
      have hBdd := ((isCompact_closedCuboid c₃).image (PiLp.continuous_ofLp 2 _)).isBounded
      have hd0 : (1 / 20 : ℝ) ≤ dist p₁.ofLp p₂.ofLp := by
        have h0 := dist_le_pi_dist p₁.ofLp p₂.ofLp 0
        simpa [p₁, p₂, Real.dist_eq] using
          (by norm_num : (1 / 20 : ℝ) ≤ |(1 / 40 : ℝ) - -1 / 40|).trans h0
      exact hd0.trans (Metric.dist_le_diam_of_mem hBdd (mem_image_of_mem _ hp₁)
        (mem_image_of_mem _ hp₂))
  have hcb_cone : closedBall (0 : Fin 3 → ℂ) (η * (3 : ℝ) * diamInf Ω) ⊆ farConeDomain L_far := by
    have hrad : η * (3 : ℝ) * diamInf Ω = 9 / 40 := by rw [hdiam_Ω]; dsimp [η]; norm_num
    rw [hrad, ← ofRealPi_zero]
    refine closedBall_subset_farConeDomain_of_euclid_sep (by positivity) fun z hz ↦ ?_
    have hz' : z ∈ bravaisLattice (d := 3) A₂ ∧ z ∉ (L_near : Set (Fin 3 → ℝ)) := hz
    rw [bravaisLattice_def] at hz'; rcases hz'.1 with ⟨m, rfl⟩
    have hm0 : m ≠ 0 := fun h0 ↦ hz'.2 (by
      simp only [L_near, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff]
      left; ext i; fin_cases i <;> simp [bravaisVec_def, embedPar_def, A₂, h0])
    obtain ⟨i, hmi⟩ : ∃ i : Fin 2, m i ≠ 0 := by by_contra! hall; exact hm0 (funext hall)
    have hmi_sq : (1 : ℝ) ≤ (m i : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hmi
      nlinarith [sq_abs (m i : ℝ)]
    have hnorm_ge1 : (1 : ℝ) ≤ ‖WithLp.toLp 2 (bravaisVec (d := 3) A₂ m - 0)‖ := by
      rw [sub_zero, ← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, EuclideanSpace.norm_sq_eq]
      let i₃ : Fin 3 := ⟨i.1, Nat.lt_trans i.2 (by decide)⟩
      have heq_i : ‖(WithLp.toLp 2 (bravaisVec (d := 3) A₂ m)).ofLp i₃‖ ^ 2 = (m i : ℝ) ^ 2 := by
        change ‖bravaisVec (d := 3) A₂ m i₃‖ ^ 2 = (m i : ℝ) ^ 2
        rw [Real.norm_eq_abs, sq_abs]; congr 1
        simp [i₃, bravaisVec_def, embedPar_def, A₂, i.2]
      exact hmi_sq.trans (heq_i ▸ Finset.single_le_sum
        (f := fun j : Fin 3 ↦ ‖(WithLp.toLp 2 (bravaisVec (d := 3) A₂ m)).ofLp j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₃))
    have hlt1 : 2 * Real.sqrt (3 : ℕ) * (9 / 40) < 1 := by
      rw [← sq_lt_sq₀ (by positivity) zero_le_one, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg 3)]; norm_num
    exact hlt1.trans_le hnorm_ge1
  have hp1_three : ∀ j : ℕ, (3 : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j hj ↦ by
    have hre := congrArg Complex.re hj; simp at hre
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hp2_three : (2 : ℕ) = 3 ∨ ∀ j : ℕ, (3 : ℂ) - (2 : ℂ) + 2 * (j : ℂ) ≠ 0 := by
    right; intro j hj; have hre := congrArg Complex.re hj; simp at hre; linarith
  have hdiam_lt : diamInf Ω < η * (3 : ℝ) * diamInf Ω := by rw [hdiam_Ω]; dsimp [η]; norm_num
  have hcb_r0 : closedBall (ofRealPi (0 : EuclideanSpace ℝ (Fin 3)).ofLp)
      (η * (3 : ℝ) * diamInf Ω) ⊆ farConeDomain L_far := by simpa using hcb_cone
  have hdec := periodicPotentialDirichlet_eq_near_add_realZetaCorrection (by decide) hn₂₃ hA₂
    hnear hsymm (by norm_num : (2 : ℝ) < 3) 0 (isCompact_closedCuboid c₃) hdiam_lt hcb_r0
  have hend := periodicPotentialDirichlet_eq_near_add_zetaExpansion (by decide) hn₂₃ hA₂ hnear
    hsymm zero_lt_one (by norm_num : (2 : ℝ) < 3) 0 (isCompact_closedCuboid c₃) hdiam_lt hcb_r0
  have hcub := zetaCorrectionIntegral_closedCuboid_eq_tsum hn₂₃ hA₂ L_near zero_lt_one hp1_three
    hp2_three 0 hc₃ hdiam_lt hcb_r0
  have hall_eq := zetaCorrectionIntegral_eq_tsum_shapeMoment hn₂₃ hA₂ L_near zero_lt_one hp1_three
    hp2_three 0 (isCompact_closedCuboid c₃) hdiam_lt hcb_r0
  refine ⟨hdec.1, ?_, ?_, ?_⟩
  · rw [hend, show (((3 : ℝ) : ℂ)) = (3 : ℂ) by norm_num]
    congr 1
    · refine Finset.sum_congr rfl fun z _ ↦ by rw [zero_add]
    · rw [← hall_eq.2, hcub.2]
      exact tsum_congr fun α ↦ by rw [zero_add]; rfl
  · intro α
    exact partialDerivVec_crandallZeta_eq hn₂₃ hA₂ L_near zero_lt_one hp1_three hp2_three (2 • α)
      (hcb_r0 (mem_closedBall_self (by rw [hdiam_Ω]; dsimp [η]; positivity)))
  · intro ℓ
    exact norm_zetaExpansionRemainder_zero_le (by decide) hn₂₃ hA₂ L_near zero_lt_one hp1_three
      hp2_three 0 (isCompact_closedCuboid c₃) (by rw [hdiam_Ω]; positivity)
      (by dsimp [η]; norm_num) hcb_cone ℓ

end Papers.arxiv_2509_26274

end
