module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.WaveUniqueness

import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

/-!
# Solution Space $H^1_{0;0,}(Q;\square)$, Wave-Operator Norm, and Bilinear Form $a(\cdot,\cdot)$

This module constructs the new space-time solution Hilbert space $H^1_{0;0,}(Q;\square)$ of Marco
Zank (`arXiv:2512.23807v2`, Section 3, lines 124–168), using the weak initial velocity condition
`HasZeroInitVelocity` from `WaveInitVelocity` and the unconditional Lions–Magenes uniqueness
theorem from `WaveUniqueness`, equips $H^1_{0;0,}(Q;\square)$ with both its graph inner product
and the wave-operator inner product $\langle \square v, \square w \rangle_{L^2(Q)}$, and defines
the continuous bilinear operator $a(\cdot,\cdot) : H^1_{0;0,}(Q;\square) \times L^2(Q) \to
\mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2512.23807».testWaveOp`: smooth wave operator $\partial_{tt}\varphi -
  \Delta_x\varphi$ on test functions $\varphi \in \mathcal{D}(Q)$.
* `Papers.«arxiv-2512.23807».HasDistributionalWaveOp`: distributional $\square v = f \in
  L^2(Q)$.
* `Papers.«arxiv-2512.23807».H1BoxSpace`, `Papers.«arxiv-2512.23807».squareOp`,
  `Papers.«arxiv-2512.23807».norm_sq_h1BoxSpace_eq`: Hilbert space $H^1_{0;0,}(Q;\square)$
  with graph norm $\|v\|_{H^1_{0;0,}(Q;\square)} = \sqrt{\|\partial_t v\|_{L^2(Q)}^2 +
  \|\nabla_x v\|_{L^2(Q)^d}^2 + \|\square v\|_{L^2(Q)}^2}$.
* `Papers.«arxiv-2512.23807».H1BoxWaveNormSpace`,
  `Papers.«arxiv-2512.23807».norm_h1BoxWaveNormSpace_eq`: $H^1_{0;0,}(Q;\square)$ equipped with
  the wave-operator norm $\|\square(\cdot)\|_{L^2(Q)}$.
* `Papers.«arxiv-2512.23807».aWave`, `Papers.«arxiv-2512.23807».abs_aWave_le`,
  `Papers.«arxiv-2512.23807».aWaveCLM`: bilinear form $a(v, w) = \langle \square v, w
  \rangle_{L^2(Q)}$ (`zank:VF:VF_0`).

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 3, definition of $H^1_{0;0,}(Q;\square)$ and graph inner product (lines 124–139)
* Section 3, wave-operator inner product and bilinear form $a(\cdot,\cdot)$ in `zank:VF:VF_0`
  (lines 156–168)

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section WaveBoxDefinitions

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Temporal coordinate unit vector $(0, 1) \in \mathbb{R}^{d+1}$. -/
def timeUnitVec (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  cylCoord 0 1

/-- Spatial coordinate unit vector $(e_j, 0) \in \mathbb{R}^{d+1}$. -/
def spaceUnitVec (d : ℕ) (j : Fin d) : EuclideanSpace ℝ (Fin (d + 1)) :=
  cylCoord (EuclideanSpace.single j 1) 0

/-- Smooth wave operator $\partial_{tt}\varphi - \Delta_x\varphi$ applied to a test function
$\varphi \in \mathcal{D}(Q)$. -/
def testWaveOp (φ : 𝓓(spaceTimeCylinder Omega T, ℝ))
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  lineDeriv ℝ (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (timeUnitVec d))
      p (timeUnitVec d) -
    ∑ j : Fin d,
      lineDeriv ℝ
        (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (spaceUnitVec d j))
        p (spaceUnitVec d j)

theorem timeUnitVec_def (d : ℕ) : timeUnitVec d = cylCoord 0 1 := by
  rw [timeUnitVec]

theorem spaceUnitVec_def (d : ℕ) (j : Fin d) :
    spaceUnitVec d j = cylCoord (EuclideanSpace.single j 1) 0 := by
  rw [spaceUnitVec]

theorem testWaveOp_def (φ : 𝓓(spaceTimeCylinder Omega T, ℝ))
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    testWaveOp φ p =
      lineDeriv ℝ (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (timeUnitVec d))
          p (timeUnitVec d) -
        ∑ j : Fin d,
          lineDeriv ℝ
            (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (spaceUnitVec d j))
            p (spaceUnitVec d j) := by
  rw [testWaveOp]

@[simp]
theorem cylCoord_add_smul_timeUnitVec (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    cylCoord x t + s • timeUnitVec d = cylCoord x (t + s) := by
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [timeUnitVec_def]

@[simp]
theorem cylCoord_add_smul_spaceUnitVec (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ) (j : Fin d) :
    cylCoord x t + s • spaceUnitVec d j = cylCoord (x + s • EuclideanSpace.single j 1) t := by
  ext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [spaceUnitVec_def]

private lemma contDiff_lineDeriv_testFunction
    (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q v) := by
  have heq : (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q v) =
      fun q ↦ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q) v := by
    ext q
    exact (φ.contDiff.differentiable (by simp) q).lineDeriv_eq_fderiv
  rw [heq]
  exact (φ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiff_const (c := v))

private lemma continuous_second_lineDeriv_testFunction
    (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    Continuous (fun p ↦ lineDeriv ℝ
      (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q v) p v) := by
  have hcd := contDiff_lineDeriv_testFunction φ v
  have heq : (fun p ↦ lineDeriv ℝ
      (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q v) p v) =
      fun p ↦ (fderiv ℝ
        (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q v) p) v := by
    ext p
    exact (hcd.differentiable (by simp) p).lineDeriv_eq_fderiv
  rw [heq]
  exact ((hcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    (contDiff_const (c := v))).continuous

private lemma continuous_testWaveOp (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) :
    Continuous (testWaveOp φ) := by
  unfold testWaveOp
  have ht := continuous_second_lineDeriv_testFunction φ (timeUnitVec d)
  have hs : Continuous (fun p ↦ ∑ j : Fin d, lineDeriv ℝ
      (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (spaceUnitVec d j))
      p (spaceUnitVec d j)) := by
    refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    exact (continuous_second_lineDeriv_testFunction φ (spaceUnitVec d a)).add ih
  exact ht.sub hs

private lemma lineDeriv_eq_zero_of_eventuallyEq_zero
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {U : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hU : IsOpen U) (hg : ∀ q ∈ U, g q = 0) (v : EuclideanSpace ℝ (Fin (d + 1)))
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ∈ U) :
    lineDeriv ℝ g p v = 0 := by
  have hev : (fun t : ℝ ↦ g (p + t • v)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ p + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ U := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using hU.mem_nhds hp
    exact hmem.mono fun t ht ↦ hg _ ht
  rw [lineDeriv, hev.deriv_eq, deriv_const]

private lemma hasCompactSupport_testWaveOp (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) :
    HasCompactSupport (testWaveOp φ) := by
  refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun p hp ↦ ?_
  by_contra hp_not
  have hU : IsOpen ((tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ))ᶜ) :=
    (isClosed_tsupport _).isOpen_compl
  have hg0 : ∀ q ∈ (tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ))ᶜ,
      (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q = 0 := fun _ hq ↦
    image_eq_zero_of_notMem_tsupport hq
  have h1 : ∀ (v : EuclideanSpace ℝ (Fin (d + 1)))
      (q : EuclideanSpace ℝ (Fin (d + 1))),
      q ∈ (tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ))ᶜ →
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q v = 0 := fun v _ hq ↦
    lineDeriv_eq_zero_of_eventuallyEq_zero hU hg0 v hq
  have ht0 : lineDeriv ℝ
      (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (timeUnitVec d))
      p (timeUnitVec d) = 0 :=
    lineDeriv_eq_zero_of_eventuallyEq_zero hU (h1 (timeUnitVec d)) (timeUnitVec d) hp_not
  have hs0 : ∑ j : Fin d, lineDeriv ℝ
      (fun q ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q (spaceUnitVec d j))
      p (spaceUnitVec d j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      lineDeriv_eq_zero_of_eventuallyEq_zero hU (h1 (spaceUnitVec d j)) (spaceUnitVec d j) hp_not
  apply hp
  simp only [testWaveOp, ht0, hs0, sub_zero]

private lemma memLp_testWaveOp (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) :
    MemLp (testWaveOp φ) 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  ((continuous_testWaveOp φ).memLp_of_hasCompactSupport
    (hasCompactSupport_testWaveOp φ)).restrict _

private lemma integrableOn_cylVal_mul_testWaveOp
    (v : H1Cylinder Omega T) (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) :
    IntegrableOn (fun p ↦ cylVal v p * testWaveOp φ p)
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  (Lp.memLp (cylVal v)).integrable_mul (memLp_testWaveOp φ)

private lemma integrableOn_l2_mul_testFunction
    (f : L2Cylinder Omega T) (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) :
    IntegrableOn (fun p ↦ f p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p)
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  (Lp.memLp f).integrable_mul (memLp_testFunction 2 φ)

/-- Distributional wave operator relation $\square v = f \in L^2(Q)$ (`zank.tex`, lines 126–129):
for every test function $\varphi \in \mathcal{D}(Q)$,
$\langle v, \partial_{tt}\varphi - \Delta_x\varphi \rangle_{L^2(Q)} = \langle f, \varphi
\rangle_{L^2(Q)}$. -/
def HasDistributionalWaveOp (v : H1Cylinder Omega T) (f : L2Cylinder Omega T) : Prop :=
  ∀ φ : 𝓓(spaceTimeCylinder Omega T, ℝ),
    ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      cylVal v p * testWaveOp φ p =
    ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      f p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p

theorem hasDistributionalWaveOp_iff (v : H1Cylinder Omega T) (f : L2Cylinder Omega T) :
    HasDistributionalWaveOp v f ↔
      ∀ φ : 𝓓(spaceTimeCylinder Omega T, ℝ),
        ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          cylVal v p * testWaveOp φ p =
        ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          f p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p :=
  Iff.rfl

theorem hasDistributionalWaveOp_zero :
    HasDistributionalWaveOp (0 : H1Cylinder Omega T) 0 := by
  intro φ
  have hv0 : (cylVal (0 : H1Cylinder Omega T) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))] 0 := by
    rw [cylVal_zero]; exact Lp.coeFn_zero ℝ 2 _
  have hf0 : ((0 : L2Cylinder Omega T) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))] 0 :=
    Lp.coeFn_zero ℝ 2 _
  have h1 : (fun p ↦ cylVal (0 : H1Cylinder Omega T) p * testWaveOp φ p) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] fun _ ↦ 0 := by
    filter_upwards [hv0] with p hp; rw [hp, Pi.zero_apply, zero_mul]
  have h2 : (fun p ↦ (0 : L2Cylinder Omega T) p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] fun _ ↦ 0 := by
    filter_upwards [hf0] with p hp; rw [hp, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_zero]

theorem HasDistributionalWaveOp.add {v₁ v₂ : H1Cylinder Omega T} {f₁ f₂ : L2Cylinder Omega T}
    (h₁ : HasDistributionalWaveOp v₁ f₁) (h₂ : HasDistributionalWaveOp v₂ f₂) :
    HasDistributionalWaveOp (v₁ + v₂) (f₁ + f₂) := by
  intro φ
  have hv : (fun p ↦ cylVal (v₁ + v₂) p * testWaveOp φ p) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ cylVal v₁ p * testWaveOp φ p + cylVal v₂ p * testWaveOp φ p := by
    rw [cylVal_add]
    filter_upwards [Lp.coeFn_add (cylVal v₁) (cylVal v₂)] with p hp
    simp only [Pi.add_apply, hp]; ring
  have hf : (fun p ↦ (f₁ + f₂) p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ f₁ p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p +
        f₂ p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p := by
    filter_upwards [Lp.coeFn_add f₁ f₂] with p hp
    simp only [Pi.add_apply, hp]; ring
  rw [integral_congr_ae hv, integral_congr_ae hf,
    integral_add (integrableOn_cylVal_mul_testWaveOp v₁ φ)
      (integrableOn_cylVal_mul_testWaveOp v₂ φ),
    integral_add (integrableOn_l2_mul_testFunction f₁ φ)
      (integrableOn_l2_mul_testFunction f₂ φ),
    h₁ φ, h₂ φ]

theorem HasDistributionalWaveOp.smul (c : ℝ) {v : H1Cylinder Omega T} {f : L2Cylinder Omega T}
    (h : HasDistributionalWaveOp v f) :
    HasDistributionalWaveOp (c • v) (c • f) := by
  intro φ
  have hv : (fun p ↦ cylVal (c • v) p * testWaveOp φ p) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ c * (cylVal v p * testWaveOp φ p) := by
    rw [cylVal_smul]
    filter_upwards [Lp.coeFn_smul c (cylVal v)] with p hp
    simp only [Pi.smul_apply, smul_eq_mul, hp]; ring
  have hf : (fun p ↦ (c • f) p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ c * (f p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p) := by
    filter_upwards [Lp.coeFn_smul c f] with p hp
    simp only [Pi.smul_apply, smul_eq_mul, hp]; ring
  rw [integral_congr_ae hv, integral_congr_ae hf,
    integral_const_mul, integral_const_mul, h φ]

/-- Uniqueness of the $L^2(Q)$ wave-operator representative $\square v \in L^2(Q)$ by density of
$\mathcal{D}(Q)$ in $L^2(Q)$. -/
theorem eq_of_hasDistributionalWaveOp {v : H1Cylinder Omega T} {f₁ f₂ : L2Cylinder Omega T}
    (h₁ : HasDistributionalWaveOp v f₁) (h₂ : HasDistributionalWaveOp v f₂) :
    f₁ = f₂ := by
  have horth : ∀ φ : 𝓓(spaceTimeCylinder Omega T, ℝ),
      ⟪f₁ - f₂, testFunctionLp (mu := volume) (Omega := spaceTimeCylinder Omega T) 2 φ⟫_ℝ = 0 := by
    intro φ
    rw [L2.inner_def]
    have hae : (fun p ↦ ⟪(f₁ - f₂) p,
        testFunctionLp (mu := volume) (Omega := spaceTimeCylinder Omega T) 2 φ p⟫_ℝ) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set _)]
        fun p ↦ f₁ p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p -
          f₂ p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p := by
      filter_upwards [Lp.coeFn_sub f₁ f₂,
        testFunctionLp_apply_ae (mu := volume) (Omega := spaceTimeCylinder Omega T) 2 φ]
        with p hp1 hp2
      simp only [Pi.sub_apply, hp1, hp2, RCLike.inner_apply, conj_trivial]
      ring
    rw [integral_congr_ae hae,
      integral_sub (integrableOn_l2_mul_testFunction f₁ φ)
        (integrableOn_l2_mul_testFunction f₂ φ),
      ← h₁ φ, ← h₂ φ, sub_self]
  have hzero_all : ∀ g : L2Cylinder Omega T, ⟪f₁ - f₂, g⟫_ℝ = 0 := by
    have hclosed : IsClosed {g : L2Cylinder Omega T | ⟪f₁ - f₂, g⟫_ℝ = 0} :=
      isClosed_singleton.preimage (continuous_const.inner continuous_id)
    have hrange : Set.range
        (testFunctionLpₗ (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
          (spaceTimeCylinder Omega T) 2) ⊆ {g : L2Cylinder Omega T | ⟪f₁ - f₂, g⟫_ℝ = 0} := by
      rintro _ ⟨φ, rfl⟩
      rw [Set.mem_ofPred_eq, testFunctionLpₗ_apply]
      exact horth φ
    have hcl := hclosed.closure_subset_iff.2 hrange
    rw [(denseRange_testFunctionLpₗ (spaceTimeCylinder Omega T)).closure_eq] at hcl
    exact fun g ↦ hcl (Set.mem_univ g)
  have hnorm0 : ‖f₁ - f₂‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hzero_all (f₁ - f₂)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))

/-- The linear subspace $H^1_{0;0,}(Q;\square) = \{v \in H^{1,1}_{0;0,}(Q) : \square v \in L^2(Q)
\text{ and } \partial_t v(\cdot, 0) = 0\} \subset H^1(Q)$ (`zank.tex`, line 132). -/
def h1BoxSubmodule (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    Submodule ℝ (H1Cylinder Omega T) where
  carrier := {v | v ∈ h11InitZeroSubmodule Omega T ∧
    ∃ f : L2Cylinder Omega T, HasDistributionalWaveOp v f ∧ HasZeroInitVelocity v f}
  zero_mem' := ⟨zero_mem _, 0, hasDistributionalWaveOp_zero, hasZeroInitVelocity_zero⟩
  add_mem' := by
    rintro v₁ v₂ ⟨hv₁, f₁, hw₁, hi₁⟩ ⟨hv₂, f₂, hw₂, hi₂⟩
    exact ⟨add_mem hv₁ hv₂, f₁ + f₂, hw₁.add hw₂, hi₁.add hi₂⟩
  smul_mem' := by
    rintro c v ⟨hv, f, hw, hi⟩
    exact ⟨Submodule.smul_mem _ c hv, c • f, hw.smul c, hi.smul c⟩

@[simp]
theorem mem_h1BoxSubmodule_iff (v : H1Cylinder Omega T) :
    v ∈ h1BoxSubmodule Omega T ↔
      v ∈ h11InitZeroSubmodule Omega T ∧
        ∃ f : L2Cylinder Omega T, HasDistributionalWaveOp v f ∧ HasZeroInitVelocity v f :=
  Iff.rfl

/-- The new space-time solution space (`zank.tex`, lines 132–139)
$H^1_{0;0,}(Q;\square) = \{v \in H^{1,1}_{0;0,}(Q) : \square v \in L^2(Q) \text{ and }
\partial_t v(\cdot, 0) = 0\}$ endowed with the graph inner product
$\langle v, w \rangle_{H^1_{0;0,}(Q;\square)} = \langle \partial_t v, \partial_t w \rangle_{L^2(Q)}
+ \langle \nabla_x v, \nabla_x w \rangle_{L^2(Q)^d} + \langle \square v, \square w
\rangle_{L^2(Q)}$. -/
structure H1BoxSpace (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) where
  /-- Underlying $H^1(Q)$ element of $v \in H^1_{0;0,}(Q;\square)$. -/
  toH1 : H1Cylinder Omega T
  /-- Membership in the subspace $H^1_{0;0,}(Q;\square) \subset H^1(Q)$. -/
  mem_box : toH1 ∈ h1BoxSubmodule Omega T

@[ext]
theorem H1BoxSpace.ext {u v : H1BoxSpace Omega T}
    (h : u.toH1 = v.toH1) : u = v := by
  cases u; cases v; congr 1

theorem H1BoxSpace.ext_toH1 {u v : H1BoxSpace Omega T}
    (h : u.toH1 = v.toH1) : u = v :=
  H1BoxSpace.ext h

@[simp]
theorem H1BoxSpace.toH1_mk (v : H1Cylinder Omega T) (hv : v ∈ h1BoxSubmodule Omega T) :
    (H1BoxSpace.mk v hv).toH1 = v :=
  rfl

/-- Underlying $H^{1,1}_{0;0,}(Q)$ element of $v \in H^1_{0;0,}(Q;\square)$. -/
def H1BoxSpace.toH11InitZero (v : H1BoxSpace Omega T) : H11InitZero Omega T :=
  ⟨⟨v.toH1, ((mem_h1BoxSubmodule_iff v.toH1).1 v.mem_box).1⟩⟩

@[simp]
theorem H1BoxSpace.toH11InitZero_toH1 (v : H1BoxSpace Omega T) :
    v.toH11InitZero.toH1 = v.toH1 :=
  H11InitZero.toH1_mk _

theorem H1BoxSpace.hasZeroLateralTrace (v : H1BoxSpace Omega T) :
    HasZeroLateralTrace v.toH1 := by
  rw [← v.toH11InitZero_toH1]
  exact v.toH11InitZero.hasZeroLateralTrace

theorem H1BoxSpace.hasZeroInitTrace (v : H1BoxSpace Omega T) :
    HasZeroInitTrace v.toH1 := by
  rw [← v.toH11InitZero_toH1]
  exact v.toH11InitZero.hasZeroInitTrace

/-- The distributional wave operator $\square v = \partial_{tt} v - \Delta_x v \in L^2(Q)$
for $v \in H^1_{0;0,}(Q;\square)$ (`zank.tex`, line 129). -/
def squareOp (v : H1BoxSpace Omega T) : L2Cylinder Omega T :=
  Classical.choose ((mem_h1BoxSubmodule_iff v.toH1).1 v.mem_box).2

theorem hasDistributionalWaveOp_squareOp (v : H1BoxSpace Omega T) :
    HasDistributionalWaveOp v.toH1 (squareOp v) :=
  (Classical.choose_spec ((mem_h1BoxSubmodule_iff v.toH1).1 v.mem_box).2).1

theorem hasZeroInitVelocity_squareOp (v : H1BoxSpace Omega T) :
    HasZeroInitVelocity v.toH1 (squareOp v) :=
  (Classical.choose_spec ((mem_h1BoxSubmodule_iff v.toH1).1 v.mem_box).2).2

theorem squareOp_eq_of_hasDistributionalWaveOp {v : H1BoxSpace Omega T} {f : L2Cylinder Omega T}
    (hf : HasDistributionalWaveOp v.toH1 f) :
    squareOp v = f :=
  eq_of_hasDistributionalWaveOp (hasDistributionalWaveOp_squareOp v) hf

private lemma squareOp_add_raw (u v : H1BoxSpace Omega T) :
    squareOp (⟨u.toH1 + v.toH1, add_mem u.mem_box v.mem_box⟩ : H1BoxSpace Omega T) =
      squareOp u + squareOp v :=
  squareOp_eq_of_hasDistributionalWaveOp
    ((hasDistributionalWaveOp_squareOp u).add (hasDistributionalWaveOp_squareOp v))

private lemma squareOp_smul_raw (c : ℝ) (u : H1BoxSpace Omega T) :
    squareOp (⟨c • u.toH1, Submodule.smul_mem _ c u.mem_box⟩ : H1BoxSpace Omega T) =
      c • squareOp u :=
  squareOp_eq_of_hasDistributionalWaveOp ((hasDistributionalWaveOp_squareOp u).smul c)

section GraphHilbert

/-- Additive commutative group structure on `H1BoxSpace Omega T`. -/
@[instance_reducible]
def h1BoxAddCommGroup : AddCommGroup (H1BoxSpace Omega T) where
  add u v := ⟨u.toH1 + v.toH1, add_mem u.mem_box v.mem_box⟩
  zero := ⟨0, zero_mem _⟩
  neg u := ⟨-u.toH1, neg_mem u.mem_box⟩
  sub u v := ⟨u.toH1 - v.toH1, sub_mem u.mem_box v.mem_box⟩
  nsmul n u := ⟨n • u.toH1, nsmul_mem u.mem_box n⟩
  zsmul n u := ⟨n • u.toH1, zsmul_mem u.mem_box n⟩
  add_assoc _ _ _ := H1BoxSpace.ext (add_assoc _ _ _)
  zero_add _ := H1BoxSpace.ext (zero_add _)
  add_zero _ := H1BoxSpace.ext (add_zero _)
  nsmul_zero _ := H1BoxSpace.ext (zero_nsmul _)
  nsmul_succ n _ := H1BoxSpace.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := H1BoxSpace.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := H1BoxSpace.ext (zero_zsmul _)
  zsmul_succ' n _ := H1BoxSpace.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := H1BoxSpace.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := H1BoxSpace.ext (neg_add_cancel _)
  add_comm _ _ := H1BoxSpace.ext (add_comm _ _)

/-- Real vector space structure on `H1BoxSpace Omega T`. -/
@[instance_reducible]
def h1BoxModule :
    @Module ℝ (H1BoxSpace Omega T) _ h1BoxAddCommGroup.toAddCommMonoid :=
  let _ := h1BoxAddCommGroup (Omega := Omega) (T := T)
  { smul := fun c u ↦ ⟨c • u.toH1, Submodule.smul_mem _ c u.mem_box⟩
    one_smul := fun _ ↦ H1BoxSpace.ext (one_smul ℝ _)
    mul_smul := fun c₁ c₂ _ ↦ H1BoxSpace.ext (mul_smul c₁ c₂ _)
    smul_zero := fun c ↦ H1BoxSpace.ext (smul_zero c)
    smul_add := fun c _ _ ↦ H1BoxSpace.ext (smul_add c _ _)
    add_smul := fun c₁ c₂ _ ↦ H1BoxSpace.ext (add_smul c₁ c₂ _)
    zero_smul := fun _ ↦ H1BoxSpace.ext (zero_smul ℝ _) }

/-- Pre-Hilbert graph inner product core on `H1BoxSpace Omega T`. -/
@[instance_reducible]
def h1BoxCore :
    @InnerProductSpace.Core ℝ (H1BoxSpace Omega T) _
      h1BoxAddCommGroup (h1BoxModule (Omega := Omega) (T := T)) :=
  let _ := h1BoxAddCommGroup (Omega := Omega) (T := T)
  let _ := h1BoxModule (Omega := Omega) (T := T)
  { inner := fun u v ↦
      ⟪cylDt u.toH1, cylDt v.toH1⟫_ℝ +
        ⟪cylGradX u.toH1, cylGradX v.toH1⟫_ℝ +
        ⟪squareOp u, squareOp v⟫_ℝ
    conj_inner_symm := fun _ _ ↦ by
      simp only [starRingEnd_apply, star_trivial, real_inner_comm]
    re_inner_nonneg := fun _ ↦ by
      simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
      exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    definite := fun u hu ↦ by
      change ⟪cylDt u.toH1, cylDt u.toH1⟫_ℝ +
        ⟪cylGradX u.toH1, cylGradX u.toH1⟫_ℝ +
        ⟪squareOp u, squareOp u⟫_ℝ = 0 at hu
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at hu
      have hdt0 : cylDt u.toH1 = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1
          (by linarith [sq_nonneg ‖cylDt u.toH1‖, sq_nonneg ‖cylGradX u.toH1‖,
            sq_nonneg ‖squareOp u‖]))
      have hgrad0 : cylGradX u.toH1 = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1
          (by linarith [sq_nonneg ‖cylDt u.toH1‖, sq_nonneg ‖cylGradX u.toH1‖,
            sq_nonneg ‖squareOp u‖]))
      have hval0 : cylVal u.toH1 = 0 := by
        have hp := norm_cylVal_sq_le_of_hasZeroInitTrace u.hasZeroInitTrace
        have hp0 : ‖cylVal u.toH1‖ ^ 2 ≤ 0 := by
          simpa only [hdt0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero] using hp
        have hnv : ‖cylVal u.toH1‖ ≤ 0 := by
          nlinarith [norm_nonneg (cylVal u.toH1)]
        exact norm_eq_zero.1 (le_antisymm hnv (norm_nonneg _))
      exact H1BoxSpace.ext_toH1 (eq_zero_of_cylVal_cylGradX_cylDt_eq_zero hval0 hgrad0 hdt0)
    add_left := fun u v w ↦ by
      change ⟪cylDt (u.toH1 + v.toH1), cylDt w.toH1⟫_ℝ +
          ⟪cylGradX (u.toH1 + v.toH1), cylGradX w.toH1⟫_ℝ +
          ⟪squareOp ⟨u.toH1 + v.toH1, _⟩, squareOp w⟫_ℝ =
        (⟪cylDt u.toH1, cylDt w.toH1⟫_ℝ +
          ⟪cylGradX u.toH1, cylGradX w.toH1⟫_ℝ +
          ⟪squareOp u, squareOp w⟫_ℝ) +
        (⟪cylDt v.toH1, cylDt w.toH1⟫_ℝ +
          ⟪cylGradX v.toH1, cylGradX w.toH1⟫_ℝ +
          ⟪squareOp v, squareOp w⟫_ℝ)
      rw [squareOp_add_raw, cylDt_add, cylGradX_add,
        inner_add_left, inner_add_left, inner_add_left]
      ring
    smul_left := fun u v c ↦ by
      change ⟪cylDt (c • u.toH1), cylDt v.toH1⟫_ℝ +
          ⟪cylGradX (c • u.toH1), cylGradX v.toH1⟫_ℝ +
          ⟪squareOp ⟨c • u.toH1, _⟩, squareOp v⟫_ℝ =
        starRingEnd ℝ c * (⟪cylDt u.toH1, cylDt v.toH1⟫_ℝ +
          ⟪cylGradX u.toH1, cylGradX v.toH1⟫_ℝ +
          ⟪squareOp u, squareOp v⟫_ℝ)
      rw [squareOp_smul_raw, cylDt_smul, cylGradX_smul,
        inner_smul_left, inner_smul_left, inner_smul_left, mul_add, mul_add] }

instance : NormedAddCommGroup (H1BoxSpace Omega T) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (H1BoxSpace Omega T) _
    h1BoxAddCommGroup (h1BoxModule (Omega := Omega) (T := T))
    (h1BoxCore (Omega := Omega) (T := T))

instance : Module ℝ (H1BoxSpace Omega T) :=
  h1BoxModule (Omega := Omega) (T := T)

instance : InnerProductSpace ℝ (H1BoxSpace Omega T) :=
  InnerProductSpace.ofCore
    (@InnerProductSpace.Core.toCore ℝ (H1BoxSpace Omega T) _
      h1BoxAddCommGroup (h1BoxModule (Omega := Omega) (T := T))
      (h1BoxCore (Omega := Omega) (T := T)))

@[simp]
theorem squareOp_zero : squareOp (0 : H1BoxSpace Omega T) = 0 :=
  squareOp_eq_of_hasDistributionalWaveOp hasDistributionalWaveOp_zero

@[simp]
theorem H1BoxSpace.toH1_add (u v : H1BoxSpace Omega T) :
    (u + v).toH1 = u.toH1 + v.toH1 := by
  change u.toH1 + v.toH1 = u.toH1 + v.toH1
  rfl

@[simp]
theorem H1BoxSpace.toH1_sub (u v : H1BoxSpace Omega T) :
    (u - v).toH1 = u.toH1 - v.toH1 := by
  change u.toH1 - v.toH1 = u.toH1 - v.toH1
  rfl

@[simp]
theorem H1BoxSpace.toH1_smul (c : ℝ) (u : H1BoxSpace Omega T) :
    (c • u).toH1 = c • u.toH1 := by
  change c • u.toH1 = c • u.toH1
  rfl

@[simp]
theorem squareOp_add (u v : H1BoxSpace Omega T) :
    squareOp (u + v) = squareOp u + squareOp v :=
  squareOp_add_raw u v

@[simp]
theorem squareOp_smul (c : ℝ) (u : H1BoxSpace Omega T) :
    squareOp (c • u) = c • squareOp u :=
  squareOp_smul_raw c u

@[simp]
theorem squareOp_sub (u v : H1BoxSpace Omega T) :
    squareOp (u - v) = squareOp u - squareOp v := by
  rw [sub_eq_add_neg, squareOp_add, show (-v : H1BoxSpace Omega T) = (-1 : ℝ) • v by
    exact (neg_one_smul ℝ v).symm, squareOp_smul, neg_one_smul, ← sub_eq_add_neg]

theorem norm_sq_h1BoxSpace_eq (v : H1BoxSpace Omega T) :
    ‖v‖ ^ 2 = ‖cylDt v.toH1‖ ^ 2 + ‖cylGradX v.toH1‖ ^ 2 + ‖squareOp v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪cylDt v.toH1, cylDt v.toH1⟫_ℝ +
    ⟪cylGradX v.toH1, cylGradX v.toH1⟫_ℝ +
    ⟪squareOp v, squareOp v⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem norm_h1BoxSpace_eq (v : H1BoxSpace Omega T) :
    ‖v‖ = √(‖cylDt v.toH1‖ ^ 2 + ‖cylGradX v.toH1‖ ^ 2 + ‖squareOp v‖ ^ 2) := by
  rw [← norm_sq_h1BoxSpace_eq, Real.sqrt_sq (norm_nonneg v)]

end GraphHilbert

section WaveNormAndBilinearForm

private lemma tendsto_cylDt_of_tendsto_h1
    {u_seq : ℕ → H1Cylinder Omega T} {u : H1Cylinder Omega T}
    (hu : Tendsto u_seq atTop (nhds u)) :
    Tendsto (fun n : ℕ ↦ cylDt (u_seq n)) atTop (nhds (cylDt u)) := by
  have h1 : Tendsto (fun n : ℕ ↦ W1p.gradient (u_seq n)) atTop (nhds (W1p.gradient u)) := by
    have h0 := (W1p.gradientL.continuous.tendsto u).comp hu
    simpa only [Function.comp_def, W1p.gradientL_apply] using h0
  have h2 := (((temporalDerivProjCLM d).compLpL 2 _).continuous.tendsto (W1p.gradient u)).comp h1
  simpa only [Function.comp_def, cylDt_def] using h2

private lemma tendsto_cylGradX_of_tendsto_h1
    {u_seq : ℕ → H1Cylinder Omega T} {u : H1Cylinder Omega T}
    (hu : Tendsto u_seq atTop (nhds u)) :
    Tendsto (fun n : ℕ ↦ cylGradX (u_seq n)) atTop (nhds (cylGradX u)) := by
  have h1 : Tendsto (fun n : ℕ ↦ W1p.gradient (u_seq n)) atTop (nhds (W1p.gradient u)) := by
    have h0 := (W1p.gradientL.continuous.tendsto u).comp hu
    simpa only [Function.comp_def, W1p.gradientL_apply] using h0
  have h2 := (((spatialGradProjCLM d).compLpL 2 _).continuous.tendsto (W1p.gradient u)).comp h1
  simpa only [Function.comp_def, cylGradX_def] using h2

private lemma norm_sq_toH11InitZero_sub
    (u : H1BoxSpace Omega T) (u₀ : H11InitZero Omega T) :
    ‖u.toH11InitZero - u₀‖ ^ 2 =
      ‖cylDt (u.toH1 - u₀.toH1)‖ ^ 2 + ‖cylGradX (u.toH1 - u₀.toH1)‖ ^ 2 := by
  have h := norm_sq_h11InitZero_eq (u.toH11InitZero - u₀)
  rw [H11InitZero.toH1_sub, H1BoxSpace.toH11InitZero_toH1] at h
  exact h

private lemma norm_sq_h1BoxSpace_sub_lim
    (u u_lim : H1BoxSpace Omega T) (u₀ : H11InitZero Omega T) (f₀ : L2Cylinder Omega T)
    (hu₀ : u_lim.toH1 = u₀.toH1) (hf₀ : squareOp u_lim = f₀) :
    ‖u - u_lim‖ ^ 2 = ‖u.toH11InitZero - u₀‖ ^ 2 + ‖squareOp u - f₀‖ ^ 2 := by
  rw [norm_sq_h1BoxSpace_eq, H1BoxSpace.toH1_sub, hu₀, squareOp_sub, hf₀,
    norm_sq_toH11InitZero_sub u u₀]

/-- Completeness of $H^1_{0;0,}(Q;\square)$ under its graph norm
$\|v\|_{H^1_{0;0,}(Q;\square)} = \sqrt{\|\partial_t v\|_{L^2(Q)}^2 + \|\nabla_x v\|_{L^2(Q)^d}^2
+ \|\square v\|_{L^2(Q)}^2}$ (`zank.tex`, lines 135–139). -/
instance instCompleteSpaceH1BoxSpace :
    CompleteSpace (H1BoxSpace Omega T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u_seq hu_cauchy ↦ ?_
  have hinit_cauchy : CauchySeq (fun n : ℕ ↦ (u_seq n).toH11InitZero) := by
    rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff := hN m hm n hn
    rw [dist_eq_norm] at hdiff ⊢
    have hsq : ‖(u_seq m).toH11InitZero - (u_seq n).toH11InitZero‖ ^ 2 ≤
        ‖u_seq m - u_seq n‖ ^ 2 := by
      have h1 : ‖(u_seq m).toH11InitZero - (u_seq n).toH11InitZero‖ ^ 2 =
          ‖cylDt ((u_seq m).toH1 - (u_seq n).toH1)‖ ^ 2 +
            ‖cylGradX ((u_seq m).toH1 - (u_seq n).toH1)‖ ^ 2 := by
        have h := norm_sq_h11InitZero_eq ((u_seq m).toH11InitZero - (u_seq n).toH11InitZero)
        rwa [H11InitZero.toH1_sub, H1BoxSpace.toH11InitZero_toH1,
          H1BoxSpace.toH11InitZero_toH1] at h
      have h2 : ‖u_seq m - u_seq n‖ ^ 2 =
          ‖cylDt ((u_seq m).toH1 - (u_seq n).toH1)‖ ^ 2 +
            ‖cylGradX ((u_seq m).toH1 - (u_seq n).toH1)‖ ^ 2 +
            ‖squareOp (u_seq m - u_seq n)‖ ^ 2 := by
        have h := norm_sq_h1BoxSpace_eq (u_seq m - u_seq n)
        rwa [H1BoxSpace.toH1_sub] at h
      rw [h1, h2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq).trans_lt hdiff
  have hsq_cauchy : CauchySeq (fun n : ℕ ↦ squareOp (u_seq n)) := by
    rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff := hN m hm n hn
    rw [dist_eq_norm] at hdiff ⊢
    have hsq : ‖squareOp (u_seq m) - squareOp (u_seq n)‖ ^ 2 ≤ ‖u_seq m - u_seq n‖ ^ 2 := by
      rw [← squareOp_sub, norm_sq_h1BoxSpace_eq]
      exact le_add_of_nonneg_left
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq).trans_lt hdiff
  obtain ⟨u_init, hu_init_lim⟩ := cauchySeq_tendsto_of_complete hinit_cauchy
  obtain ⟨f_lim, hf_lim⟩ := cauchySeq_tendsto_of_complete hsq_cauchy
  have hh1_tendsto : Tendsto (fun n : ℕ ↦ (u_seq n).toH1) atTop (nhds u_init.toH1) := by
    rw [Metric.tendsto_atTop] at hu_init_lim ⊢
    intro ε hε
    let C : ℝ := √(1 + T ^ 2 / 2)
    have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := hu_init_lim (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff := hN n hn
    rw [dist_eq_norm] at hdiff ⊢
    have hsq : ‖(u_seq n).toH1 - u_init.toH1‖ ^ 2 ≤
        (C * ‖(u_seq n).toH11InitZero - u_init‖) ^ 2 := by
      let a : ℝ := ‖cylVal ((u_seq n).toH1 - u_init.toH1)‖ ^ 2
      let b : ℝ := ‖cylGradX ((u_seq n).toH1 - u_init.toH1)‖ ^ 2
      let c : ℝ := ‖cylDt ((u_seq n).toH1 - u_init.toH1)‖ ^ 2
      have h1 : ‖(u_seq n).toH1 - u_init.toH1‖ ^ 2 = a + b + c :=
        norm_sq_h1Cylinder_eq _
      have h2 : a ≤ T ^ 2 / 2 * c := by
        have h := norm_cylVal_sq_le_of_hasZeroInitTrace
          ((u_seq n).toH11InitZero - u_init).hasZeroInitTrace
        rwa [H11InitZero.toH1_sub, H1BoxSpace.toH11InitZero_toH1] at h
      have h3 : ‖(u_seq n).toH11InitZero - u_init‖ ^ 2 = c + b := by
        have h := norm_sq_h11InitZero_eq ((u_seq n).toH11InitZero - u_init)
        rwa [H11InitZero.toH1_sub, H1BoxSpace.toH11InitZero_toH1] at h
      have hb_nn : 0 ≤ b := sq_nonneg _
      have hc_nn : 0 ≤ c := sq_nonneg _
      have h4 : a + b + c ≤ (1 + T ^ 2 / 2) * (c + b) := by
        have hmul : (1 + T ^ 2 / 2) * (c + b) = c + b + T ^ 2 / 2 * c + T ^ 2 / 2 * b := by ring
        have hb2 : 0 ≤ T ^ 2 / 2 * b := by positivity
        linarith [h2, hb2]
      have h3' : (C * ‖(u_seq n).toH11InitZero - u_init‖) ^ 2 = (1 + T ^ 2 / 2) * (c + b) := by
        dsimp only [C]
        rw [mul_pow, Real.sq_sqrt (by positivity), h3]
      linarith [h1, h3', h4]
    have hle : ‖(u_seq n).toH1 - u_init.toH1‖ ≤ C * ‖(u_seq n).toH11InitZero - u_init‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    calc ‖(u_seq n).toH1 - u_init.toH1‖
        ≤ C * ‖(u_seq n).toH11InitZero - u_init‖ := hle
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdiff hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hwave_lim : HasDistributionalWaveOp u_init.toH1 f_lim := by
    intro φ
    let wφ : L2Cylinder Omega T := (memLp_testWaveOp φ).toLp (testWaveOp φ)
    let fφ : L2Cylinder Omega T :=
      testFunctionLp (mu := volume) (Omega := spaceTimeCylinder Omega T) 2 φ
    have hlhs_eq : ∀ u : H1Cylinder Omega T,
        ∫ p in (spaceTimeCylinder Omega T : Set _), cylVal u p * testWaveOp φ p =
          ⟪cylVal u, wφ⟫_ℝ := by
      intro u
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_testWaveOp φ).coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial, mul_comm]
    have hrhs_eq : ∀ f : L2Cylinder Omega T,
        ∫ p in (spaceTimeCylinder Omega T : Set _),
          f p * (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p =
          ⟪f, fφ⟫_ℝ := by
      intro f
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards
        [testFunctionLp_apply_ae (mu := volume) (Omega := spaceTimeCylinder Omega T) 2 φ]
        with p hp
      rw [hp, RCLike.inner_apply, conj_trivial, mul_comm]
    have hval_tend : Tendsto (fun n : ℕ ↦ ⟪cylVal (u_seq n).toH1, wφ⟫_ℝ) atTop
        (nhds ⟪cylVal u_init.toH1, wφ⟫_ℝ) := by
      have h : Tendsto (fun n : ℕ ↦ cylVal (u_seq n).toH1) atTop (nhds (cylVal u_init.toH1)) := by
        have h0 := (W1p.valueL.continuous.tendsto u_init.toH1).comp hh1_tendsto
        simpa only [Function.comp_def, cylVal_def, W1p.valueL_apply] using h0
      exact h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := wφ))
    have hf_tend : Tendsto (fun n : ℕ ↦ ⟪squareOp (u_seq n), fφ⟫_ℝ) atTop
        (nhds ⟪f_lim, fφ⟫_ℝ) :=
      hf_lim.inner (𝕜 := ℝ) tendsto_const_nhds
    have hseq_eq : (fun n : ℕ ↦ ⟪cylVal (u_seq n).toH1, wφ⟫_ℝ) =
        fun n : ℕ ↦ ⟪squareOp (u_seq n), fφ⟫_ℝ := by
      ext n
      rw [← hlhs_eq, ← hrhs_eq]
      exact hasDistributionalWaveOp_squareOp (u_seq n) φ
    rw [hseq_eq] at hval_tend
    rw [hlhs_eq, hrhs_eq]
    exact tendsto_nhds_unique hval_tend hf_tend
  have hvel_lim : HasZeroInitVelocity u_init.toH1 f_lim := by
    rw [hasZeroInitVelocity_iff]
    intro ψ η hη hηT
    let w := ofSpatialTemporal (T := T) ψ η hη
    have hlhs_tend : Tendsto (fun n : ℕ ↦
        -⟪cylDt (u_seq n).toH1, cylDt w⟫_ℝ + ⟪cylGradX (u_seq n).toH1, cylGradX w⟫_ℝ) atTop
        (nhds (-⟪cylDt u_init.toH1, cylDt w⟫_ℝ + ⟪cylGradX u_init.toH1, cylGradX w⟫_ℝ)) := by
      have hdt_t := tendsto_cylDt_of_tendsto_h1 hh1_tendsto
      have hgx_t := tendsto_cylGradX_of_tendsto_h1 hh1_tendsto
      exact (hdt_t.inner (𝕜 := ℝ) (tendsto_const_nhds (x := cylDt w))).neg.add
        (hgx_t.inner (𝕜 := ℝ) (tendsto_const_nhds (x := cylGradX w)))
    have hrhs_tend : Tendsto (fun n : ℕ ↦ ⟪squareOp (u_seq n), cylVal w⟫_ℝ) atTop
        (nhds ⟪f_lim, cylVal w⟫_ℝ) :=
      hf_lim.inner (𝕜 := ℝ) tendsto_const_nhds
    have hseq_eq : (fun n : ℕ ↦
        -⟪cylDt (u_seq n).toH1, cylDt w⟫_ℝ + ⟪cylGradX (u_seq n).toH1, cylGradX w⟫_ℝ) =
        fun n : ℕ ↦ ⟪squareOp (u_seq n), cylVal w⟫_ℝ := by
      ext n
      exact (hasZeroInitVelocity_iff _ _).1 (hasZeroInitVelocity_squareOp (u_seq n)) ψ η hη hηT
    rw [hseq_eq] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  let u_lim : H1BoxSpace Omega T :=
    ⟨u_init.toH1,
      (mem_h1BoxSubmodule_iff u_init.toH1).2
        ⟨(mem_h11InitZeroSubmodule_iff u_init.toH1).2
          ⟨u_init.hasZeroLateralTrace, u_init.hasZeroInitTrace⟩,
          f_lim, hwave_lim, hvel_lim⟩⟩
  have hu_lim_h1 : u_lim.toH1 = u_init.toH1 := rfl
  have hsq_lim : squareOp u_lim = f_lim :=
    squareOp_eq_of_hasDistributionalWaveOp (by rw [hu_lim_h1]; exact hwave_lim)
  refine ⟨u_lim, ?_⟩
  rw [Metric.tendsto_atTop] at hu_init_lim hf_lim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hu_init_lim (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hf_lim (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖(u_seq n).toH11InitZero - u_init‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hN₁ n ((le_max_left _ _).trans hn)
  have h2 : ‖squareOp (u_seq n) - f_lim‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hN₂ n ((le_max_right _ _).trans hn)
  have hbox := norm_sq_h1BoxSpace_sub_lim (u_seq n) u_lim u_init f_lim hu_lim_h1 hsq_lim
  have hsq : ‖u_seq n - u_lim‖ ^ 2 < ε ^ 2 := by
    have hε2 : (ε / 2) ^ 2 + (ε / 2) ^ 2 < ε ^ 2 := by
      have hpos2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      linarith [show (ε / 2) ^ 2 + (ε / 2) ^ 2 = ε ^ 2 / 2 by ring]
    calc ‖u_seq n - u_lim‖ ^ 2
        = ‖(u_seq n).toH11InitZero - u_init‖ ^ 2 + ‖squareOp (u_seq n) - f_lim‖ ^ 2 := hbox
      _ < (ε / 2) ^ 2 + (ε / 2) ^ 2 :=
          add_lt_add ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).2 h1)
            ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).2 h2)
      _ < ε ^ 2 := hε2
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- The solution space $H^1_{0;0,}(Q;\square)$ equipped with the wave-operator inner product
$\langle \square v, \square w \rangle_{L^2(Q)}$ and induced norm $\|\square(\cdot)\|_{L^2(Q)}$
(`zank.tex`, lines 156–168). -/
structure H1BoxWaveNormSpace (Omega : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) where
  /-- Underlying element of $H^1_{0;0,}(Q;\square)$. -/
  toH1Box : H1BoxSpace Omega T

@[ext]
theorem H1BoxWaveNormSpace.ext {u v : H1BoxWaveNormSpace Omega T}
    (h : u.toH1Box = v.toH1Box) : u = v := by
  cases u; cases v; congr 1

section WaveInnerProduct

/-- Additive commutative group structure on `H1BoxWaveNormSpace Omega T`. -/
@[instance_reducible]
def h1BoxWaveAddCommGroup : AddCommGroup (H1BoxWaveNormSpace Omega T) where
  add u v := ⟨u.toH1Box + v.toH1Box⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toH1Box⟩
  sub u v := ⟨u.toH1Box - v.toH1Box⟩
  nsmul n u := ⟨n • u.toH1Box⟩
  zsmul n u := ⟨n • u.toH1Box⟩
  add_assoc _ _ _ := H1BoxWaveNormSpace.ext (add_assoc _ _ _)
  zero_add _ := H1BoxWaveNormSpace.ext (zero_add _)
  add_zero _ := H1BoxWaveNormSpace.ext (add_zero _)
  nsmul_zero _ := H1BoxWaveNormSpace.ext (zero_nsmul _)
  nsmul_succ n _ := H1BoxWaveNormSpace.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := H1BoxWaveNormSpace.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := H1BoxWaveNormSpace.ext (zero_zsmul _)
  zsmul_succ' n _ := H1BoxWaveNormSpace.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := H1BoxWaveNormSpace.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := H1BoxWaveNormSpace.ext (neg_add_cancel _)
  add_comm _ _ := H1BoxWaveNormSpace.ext (add_comm _ _)

/-- Real vector space structure on `H1BoxWaveNormSpace Omega T`. -/
@[instance_reducible]
def h1BoxWaveModule :
    @Module ℝ (H1BoxWaveNormSpace Omega T) _ h1BoxWaveAddCommGroup.toAddCommMonoid :=
  let _ := h1BoxWaveAddCommGroup (Omega := Omega) (T := T)
  { smul := fun c u ↦ ⟨c • u.toH1Box⟩
    one_smul := fun _ ↦ H1BoxWaveNormSpace.ext (one_smul ℝ _)
    mul_smul c₁ c₂ _ := H1BoxWaveNormSpace.ext (mul_smul c₁ c₂ _)
    smul_zero := fun c ↦ H1BoxWaveNormSpace.ext (smul_zero c)
    smul_add := fun c _ _ ↦ H1BoxWaveNormSpace.ext (smul_add c _ _)
    add_smul c₁ c₂ _ := H1BoxWaveNormSpace.ext (add_smul c₁ c₂ _)
    zero_smul := fun _ ↦ H1BoxWaveNormSpace.ext (zero_smul ℝ _) }

/-- Pre-Hilbert inner product core on `H1BoxWaveNormSpace Omega T` for
$\langle u, v \rangle = \langle \square u, \square v \rangle_{L^2(Q)}$. -/
@[instance_reducible]
def h1BoxWaveCore :
    @InnerProductSpace.Core ℝ (H1BoxWaveNormSpace Omega T) _
      h1BoxWaveAddCommGroup (h1BoxWaveModule (Omega := Omega) (T := T)) :=
  let _ := h1BoxWaveAddCommGroup (Omega := Omega) (T := T)
  let _ := h1BoxWaveModule (Omega := Omega) (T := T)
  { inner := fun u v ↦ ⟪squareOp u.toH1Box, squareOp v.toH1Box⟫_ℝ
    conj_inner_symm := fun _ _ ↦ by
      simp only [starRingEnd_apply, star_trivial, real_inner_comm]
    re_inner_nonneg := fun _ ↦ by
      simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
      positivity
    definite := fun u hu ↦ by
      change ⟪squareOp u.toH1Box, squareOp u.toH1Box⟫_ℝ = 0 at hu
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hu
      have hv0 : HasZeroInitVelocity u.toH1Box.toH1 0 := by
        rw [← hu]; exact hasZeroInitVelocity_squareOp u.toH1Box
      exact H1BoxWaveNormSpace.ext (H1BoxSpace.ext_toH1
        (eq_zero_of_hasZeroLateralTrace_hasZeroInitTrace_hasZeroInitVelocity_zero
          u.toH1Box.hasZeroLateralTrace u.toH1Box.hasZeroInitTrace hv0))
    add_left := fun u v w ↦ by
      change ⟪squareOp (u.toH1Box + v.toH1Box), squareOp w.toH1Box⟫_ℝ =
        ⟪squareOp u.toH1Box, squareOp w.toH1Box⟫_ℝ + ⟪squareOp v.toH1Box, squareOp w.toH1Box⟫_ℝ
      rw [squareOp_add, inner_add_left]
    smul_left := fun u v c ↦ by
      change ⟪squareOp (c • u.toH1Box), squareOp v.toH1Box⟫_ℝ =
        starRingEnd ℝ c * ⟪squareOp u.toH1Box, squareOp v.toH1Box⟫_ℝ
      rw [squareOp_smul, inner_smul_left] }

instance : NormedAddCommGroup (H1BoxWaveNormSpace Omega T) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (H1BoxWaveNormSpace Omega T) _
    h1BoxWaveAddCommGroup (h1BoxWaveModule (Omega := Omega) (T := T))
    (h1BoxWaveCore (Omega := Omega) (T := T))

instance : Module ℝ (H1BoxWaveNormSpace Omega T) :=
  h1BoxWaveModule (Omega := Omega) (T := T)

instance : InnerProductSpace ℝ (H1BoxWaveNormSpace Omega T) :=
  InnerProductSpace.ofCore
    (@InnerProductSpace.Core.toCore ℝ (H1BoxWaveNormSpace Omega T) _
      h1BoxWaveAddCommGroup (h1BoxWaveModule (Omega := Omega) (T := T))
      (h1BoxWaveCore (Omega := Omega) (T := T)))

@[simp]
theorem H1BoxWaveNormSpace.toH1Box_add (u v : H1BoxWaveNormSpace Omega T) :
    (u + v).toH1Box = u.toH1Box + v.toH1Box := by
  change u.toH1Box + v.toH1Box = u.toH1Box + v.toH1Box
  rfl

@[simp]
theorem H1BoxWaveNormSpace.toH1Box_sub (u v : H1BoxWaveNormSpace Omega T) :
    (u - v).toH1Box = u.toH1Box - v.toH1Box := by
  change u.toH1Box - v.toH1Box = u.toH1Box - v.toH1Box
  rfl

@[simp]
theorem H1BoxWaveNormSpace.toH1Box_smul (c : ℝ) (u : H1BoxWaveNormSpace Omega T) :
    (c • u).toH1Box = c • u.toH1Box := by
  change c • u.toH1Box = c • u.toH1Box
  rfl

theorem norm_sq_h1BoxWaveNormSpace_eq (v : H1BoxWaveNormSpace Omega T) :
    ‖v‖ ^ 2 = ‖squareOp v.toH1Box‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪squareOp v.toH1Box, squareOp v.toH1Box⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq]

theorem norm_h1BoxWaveNormSpace_eq (v : H1BoxWaveNormSpace Omega T) :
    ‖v‖ = ‖squareOp v.toH1Box‖ := by
  have h := norm_sq_h1BoxWaveNormSpace_eq v
  nlinarith [norm_nonneg v, norm_nonneg (squareOp v.toH1Box)]

/-- Space-time bilinear form (`zank:VF:VF_0`, lines 161–168)
$a(v, w) = \langle \square v, w \rangle_{L^2(Q)}$ for $v \in H^1_{0;0,}(Q;\square)$ and
$w \in L^2(Q)$. -/
def aWave (v : H1BoxWaveNormSpace Omega T) (w : L2Cylinder Omega T) : ℝ :=
  ⟪squareOp v.toH1Box, w⟫_ℝ

theorem aWave_def (v : H1BoxWaveNormSpace Omega T) (w : L2Cylinder Omega T) :
    aWave v w = ⟪squareOp v.toH1Box, w⟫_ℝ := by
  rw [aWave]

/-- Continuity bound (`zank:VF:VF_0`, condition 1, line 175):
$|a(v, w)| \le \|\square v\|_{L^2(Q)} \|w\|_{L^2(Q)}$. -/
theorem abs_aWave_le (v : H1BoxWaveNormSpace Omega T) (w : L2Cylinder Omega T) :
    |aWave v w| ≤ ‖v‖ * ‖w‖ := by
  rw [aWave, norm_h1BoxWaveNormSpace_eq]
  exact abs_real_inner_le_norm (squareOp v.toH1Box) w

/-- Continuous bilinear operator $a : H^1_{0;0,}(Q;\square) \to_L (L^2(Q) \to_L \mathbb{R})$
(`zank:VF:VF_0`, line 162). -/
def aWaveCLM : H1BoxWaveNormSpace Omega T →L[ℝ] L2Cylinder Omega T →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun w ↦ aWave v w
          map_add' := fun w₁ w₂ ↦ by
            simp only [aWave, inner_add_right]
          map_smul' := fun c w ↦ by
            simp only [aWave, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun v₁ v₂ ↦ by
        refine LinearMap.ext fun w ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, aWave,
          H1BoxWaveNormSpace.toH1Box_add, squareOp_add, inner_add_left]
      map_smul' := fun c v ↦ by
        refine LinearMap.ext fun w ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, aWave, H1BoxWaveNormSpace.toH1Box_smul, squareOp_smul,
          inner_smul_left, starRingEnd_apply, star_trivial] }
    1
    fun v w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      rw [one_mul]
      exact abs_aWave_le v w

end WaveInnerProduct

end WaveNormAndBilinearForm

end WaveBoxDefinitions

end Papers.arxiv_2512_23807

end
