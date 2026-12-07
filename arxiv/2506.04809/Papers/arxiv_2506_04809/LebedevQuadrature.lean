module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04809.Defs
public import Papers.arxiv_2506_04809.SphericalHarmonicInterp
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Hyperinterpolation

/-!
# Lebedev Quadrature Exactness, Octahedral Witness, and Section 2.2 Formalization Notes

Formalizes exactness of spherical harmonic interpolation under exact spherical quadrature rules
(Eqs. (10a)–(13), `Manuscript.tex:417–456`), proves an unconditional
6-point octahedral Lebedev quadrature witness ($N_S = 1$, $N_Q = 6$) with its canonical Cartesian
axial characterization on $\mathbb{S}^2$, and documents formalization-note counterexamples for
verbatim Eqs. (10a)–(10b), Eq. (13), and Algorithm 1 (`Manuscript.tex:965–985`).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped Real

namespace Papers.arxiv_2506_04809

/-! ### Exact spherical quadrature rules and exactness of spherical harmonic interpolation -/

/-- Exactness predicate for an $N_Q$-node spherical quadrature rule $(w, \theta, \phi)$ up to
spherical harmonic degree $N_S$ on all four pairwise pairings of `carleyHarmonicCos` and
`carleyHarmonicSin`. -/
@[expose] def IsExactSphericalQuadRule (NS NQ : ℕ) (w θ φ : Fin NQ → ℝ) : Prop :=
  ∀ {n₁ m₁ n₂ m₂ : ℕ}, m₁ ≤ n₁ → n₁ ≤ NS → m₂ ≤ n₂ → n₂ ≤ NS →
    (∑ i : Fin NQ, w i * carleyHarmonicCos n₁ m₁ (θ i) (φ i) *
        carleyHarmonicCos n₂ m₂ (θ i) (φ i) =
      ∫ t in (0 : ℝ)..Real.pi, (∫ s in (0 : ℝ)..(2 * Real.pi),
        carleyHarmonicCos n₁ m₁ t s * carleyHarmonicCos n₂ m₂ t s) * Real.sin t) ∧
    (∑ i : Fin NQ, w i * carleyHarmonicCos n₁ m₁ (θ i) (φ i) *
        carleyHarmonicSin n₂ m₂ (θ i) (φ i) =
      ∫ t in (0 : ℝ)..Real.pi, (∫ s in (0 : ℝ)..(2 * Real.pi),
        carleyHarmonicCos n₁ m₁ t s * carleyHarmonicSin n₂ m₂ t s) * Real.sin t) ∧
    (∑ i : Fin NQ, w i * carleyHarmonicSin n₁ m₁ (θ i) (φ i) *
        carleyHarmonicCos n₂ m₂ (θ i) (φ i) =
      ∫ t in (0 : ℝ)..Real.pi, (∫ s in (0 : ℝ)..(2 * Real.pi),
        carleyHarmonicSin n₁ m₁ t s * carleyHarmonicCos n₂ m₂ t s) * Real.sin t) ∧
    (∑ i : Fin NQ, w i * carleyHarmonicSin n₁ m₁ (θ i) (φ i) *
        carleyHarmonicSin n₂ m₂ (θ i) (φ i) =
      ∫ t in (0 : ℝ)..Real.pi, (∫ s in (0 : ℝ)..(2 * Real.pi),
        carleyHarmonicSin n₁ m₁ t s * carleyHarmonicSin n₂ m₂ t s) * Real.sin t)

private theorem lebedevAnalysisMatrix_mulVec_mode (NS NQ n m : ℕ) (w θq φq : Fin NQ → ℝ)
    (u : ℝ → ℝ → ℝ) (idx : ℕ) (hn : n ≤ NS) (hm : m ≤ n)
    (hu : ∀ n' m', m' ≤ n' → n' ≤ NS →
      (∑ i : Fin NQ, w i * carleyHarmonicCos n' m' (θq i) (φq i) * u (θq i) (φq i) =
        carleySphereInner (carleyHarmonicCos n' m') u) ∧
      (∑ i : Fin NQ, w i * carleyHarmonicSin n' m' (θq i) (φq i) * u (θq i) (φq i) =
        carleySphereInner (carleyHarmonicSin n' m') u))
    (hdiag : ∀ r : ℕ,
      (if r = 2 * sphericalModeIndex n m then carleyExactCoeffA n m u
       else if r = 2 * sphericalModeIndex n m + 1 then carleyExactCoeffB n m u else 0) =
      if r = idx then 1 else 0)
    (hoff : ∀ n' m', m' ≤ n' → (n' ≠ n ∨ m' ≠ m) →
      carleyExactCoeffA n' m' u = 0 ∧ carleyExactCoeffB n' m' u = 0) :
    (lebedevAnalysisMatrix NS NQ w θq φq).mulVec (fun i ↦ u (θq i) (φq i)) =
      fun r ↦ if r.1 = idx then 1 else 0 := by
  ext r
  have hmv : (lebedevAnalysisMatrix NS NQ w θq φq).mulVec (fun i ↦ u (θq i) (φq i)) r =
      ∑ n' ∈ Finset.range (NS + 1), ∑ m' ∈ Finset.range (n' + 1),
        if r.1 = 2 * sphericalModeIndex n' m' then carleyExactCoeffA n' m' u
        else if r.1 = 2 * sphericalModeIndex n' m' + 1 then carleyExactCoeffB n' m' u else 0 := by
    simp only [Matrix.mulVec, dotProduct, lebedevAnalysisMatrix_def, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    have hp := hu n' m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm'))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn'))
    by_cases h1 : r.1 = 2 * sphericalModeIndex n' m'
    · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      rw [carleyExactCoeffA_def, ← hp.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · by_cases h2 : r.1 = 2 * sphericalModeIndex n' m' + 1
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        rw [carleyExactCoeffB_def, ← hp.2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_mul, Finset.sum_const_zero]
  rw [hmv, Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · exact hdiag r.1
    · exact fun m' hm' hne ↦ by
        obtain ⟨ha, hb⟩ := hoff n m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')) (Or.inr hne)
        simp [ha, hb]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
  · exact fun n' _ hne ↦ Finset.sum_eq_zero fun m' hm' ↦ by
      obtain ⟨ha, hb⟩ := hoff n' m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')) (Or.inl hne)
      simp [ha, hb]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem

/-- Under an exact spherical quadrature rule of degree $N_S$, `lebedevAnalysisMatrix` maps
`carleyHarmonicCos n m` ($m \le n \le N_S$) to the unit indicator vector at $2 j(n, m)$. -/
theorem lebedevAnalysisMatrix_mulVec_harmonicCos {NS NQ n m : ℕ}
    {w θq φq : Fin NQ → ℝ} (hq : IsExactSphericalQuadRule NS NQ w θq φq)
    (hn : n ≤ NS) (hm : m ≤ n) :
    (lebedevAnalysisMatrix NS NQ w θq φq).mulVec
        (fun i ↦ carleyHarmonicCos n m (θq i) (φq i)) =
      fun r ↦ if r.1 = 2 * sphericalModeIndex n m then 1 else 0 :=
  lebedevAnalysisMatrix_mulVec_mode NS NQ n m w θq φq (carleyHarmonicCos n m)
    (2 * sphericalModeIndex n m) hn hm
    (fun n' m' hm' hn' ↦ ⟨(hq hm' hn' hm hn).1, (hq hm' hn' hm hn).2.2.1⟩)
    (fun r ↦ by simp [carleyExactCoeffA_harmonicCos hm hm, carleyExactCoeffB_harmonicCos hm hm])
    (fun n' m' hm' hne ↦ ⟨by rw [carleyExactCoeffA_harmonicCos hm' hm, ite_eq_right_iff]; tauto,
      carleyExactCoeffB_harmonicCos hm' hm⟩)

/-- Under an exact spherical quadrature rule of degree $N_S$, `lebedevAnalysisMatrix` maps
`carleyHarmonicSin n m` ($1 \le m \le n \le N_S$) to the unit indicator vector at
$2 j(n, m) + 1$. -/
theorem lebedevAnalysisMatrix_mulVec_harmonicSin {NS NQ n m : ℕ}
    {w θq φq : Fin NQ → ℝ} (hq : IsExactSphericalQuadRule NS NQ w θq φq)
    (hn : n ≤ NS) (hm : m ≤ n) (hm0 : 1 ≤ m) :
    (lebedevAnalysisMatrix NS NQ w θq φq).mulVec
        (fun i ↦ carleyHarmonicSin n m (θq i) (φq i)) =
      fun r ↦ if r.1 = 2 * sphericalModeIndex n m + 1 then 1 else 0 := by
  have hmne : m ≠ 0 := by omega
  exact lebedevAnalysisMatrix_mulVec_mode NS NQ n m w θq φq (carleyHarmonicSin n m)
    (2 * sphericalModeIndex n m + 1) hn hm
    (fun n' m' hm' hn' ↦ ⟨(hq hm' hn' hm hn).2.1, (hq hm' hn' hm hn).2.2.2⟩)
    (fun r ↦ by
      simp only [carleyExactCoeffA_harmonicSin hm hm, carleyExactCoeffB_harmonicSin hm hm hmne,
        and_self, ↓reduceIte]; split_ifs <;> first | rfl | omega)
    (fun n' m' hm' hne ↦ ⟨carleyExactCoeffA_harmonicSin hm' hm,
      by rw [carleyExactCoeffB_harmonicSin hm' hm hmne, ite_eq_right_iff]; tauto⟩)

private theorem dotProduct_indicator_eq {k : ℕ} (b : Fin k → ℝ) (idx : Fin k) :
    dotProduct b (fun r : Fin k ↦ if r.1 = idx.1 then (1 : ℝ) else 0) = b idx := by
  simp only [dotProduct, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single idx]
  · simp
  · exact fun r _ hne ↦ by simp [show r.1 ≠ idx.1 from fun h ↦ hne (Fin.ext h)]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Exact pointwise reproduction of `carleyHarmonicCos n m` ($m \le n \le N_S$) by
`sphericalHarmonicInterpolant` under an exact quadrature rule. -/
theorem sphericalHarmonicInterpolant_exact_harmonicCos {NS NQ n m : ℕ}
    {w θq φq : Fin NQ → ℝ} (hq : IsExactSphericalQuadRule NS NQ w θq φq)
    (hn : n ≤ NS) (hm : m ≤ n) (θ φ : ℝ) :
    sphericalHarmonicInterpolant NS NQ w θq φq
      (fun i ↦ carleyHarmonicCos n m (θq i) (φq i)) θ φ = carleyHarmonicCos n m θ φ := by
  rw [sphericalHarmonicInterpolant_def, lebedevAnalysisMatrix_mulVec_harmonicCos hq hn hm,
    dotProduct_indicator_eq _ ⟨2 * sphericalModeIndex n m, two_mul_sphericalModeIndex_lt hn hm⟩,
    sphericalHarmonicEvalVec_apply_even hn hm θ φ _ rfl]

/-- Exact pointwise reproduction of `carleyHarmonicSin n m` ($1 \le m \le n \le N_S$) by
`sphericalHarmonicInterpolant` under an exact quadrature rule. -/
theorem sphericalHarmonicInterpolant_exact_harmonicSin {NS NQ n m : ℕ}
    {w θq φq : Fin NQ → ℝ} (hq : IsExactSphericalQuadRule NS NQ w θq φq)
    (hn : n ≤ NS) (hm : m ≤ n) (hm0 : 1 ≤ m) (θ φ : ℝ) :
    sphericalHarmonicInterpolant NS NQ w θq φq
      (fun i ↦ carleyHarmonicSin n m (θq i) (φq i)) θ φ = carleyHarmonicSin n m θ φ := by
  rw [sphericalHarmonicInterpolant_def, lebedevAnalysisMatrix_mulVec_harmonicSin hq hn hm hm0,
    dotProduct_indicator_eq _
      ⟨2 * sphericalModeIndex n m + 1, two_mul_sphericalModeIndex_add_one_lt hn hm⟩,
    sphericalHarmonicEvalVec_apply_odd hn hm θ φ _ rfl]

/-- Exact reproduction of any finite real spherical harmonic expansion up to degree $N_S$
by `sphericalHarmonicInterpolant`
(Eqs. (10a)-(13), `Manuscript.tex:417-456`). -/
theorem sphericalHarmonicInterpolant_exact_linearComb {NS NQ : ℕ}
    {w θq φq : Fin NQ → ℝ} (hq : IsExactSphericalQuadRule NS NQ w θq φq)
    (a b : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    sphericalHarmonicInterpolant NS NQ w θq φq
      (fun i ↦ ∑ n ∈ Finset.range (NS + 1), ∑ m ∈ Finset.range (n + 1),
        (a n m * carleyHarmonicCos n m (θq i) (φq i) +
          b n m * carleyHarmonicSin n m (θq i) (φq i))) θ φ =
      ∑ n ∈ Finset.range (NS + 1), ∑ m ∈ Finset.range (n + 1),
        (a n m * carleyHarmonicCos n m θ φ + b n m * carleyHarmonicSin n m θ φ) := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → Fin NQ → ℝ),
      sphericalHarmonicInterpolant NS NQ w θq φq (fun i ↦ ∑ x ∈ s, g x i) θ φ =
        ∑ x ∈ s, sphericalHarmonicInterpolant NS NQ w θq φq (g x) θ φ := fun s g ↦ by
    simp only [sphericalHarmonicInterpolant_def, dotProduct, Matrix.mulVec]
    calc ∑ r : Fin (sphericalModeCount NS), sphericalHarmonicEvalVec NS θ φ r *
            ∑ i : Fin NQ, lebedevAnalysisMatrix NS NQ w θq φq r i * ∑ x ∈ s, g x i
        = ∑ r : Fin (sphericalModeCount NS), ∑ x ∈ s, sphericalHarmonicEvalVec NS θ φ r *
            ∑ i : Fin NQ, lebedevAnalysisMatrix NS NQ w θq φq r i * g x i :=
          Finset.sum_congr rfl fun r _ ↦ by simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  have hlin : ∀ (c d : ℝ) (f g : Fin NQ → ℝ),
      sphericalHarmonicInterpolant NS NQ w θq φq (fun i ↦ c * f i + d * g i) θ φ =
        c * sphericalHarmonicInterpolant NS NQ w θq φq f θ φ +
          d * sphericalHarmonicInterpolant NS NQ w θq φq g θ φ := fun c d f g ↦ by
    simp only [sphericalHarmonicInterpolant_def, dotProduct, Matrix.mulVec, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hsum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hnle : n ≤ NS := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [hlin, sphericalHarmonicInterpolant_exact_harmonicCos hq hnle hmle]
  by_cases hm0 : m = 0
  · subst hm0; simp [carleyHarmonicSin_def, sphericalHarmonicInterpolant_def, dotProduct,
      Matrix.mulVec]
  · rw [sphericalHarmonicInterpolant_exact_harmonicSin hq hnle hmle (Nat.pos_of_ne_zero hm0)]

/-! ### Unconditional 6-point octahedral Lebedev quadrature witness ($N_S = 1$, $N_Q = 6$) -/

/-- Polar angles $\theta_i$ of the 6-point octahedral Lebedev rule ($\pm\mathbf{e}_1$,
$\pm\mathbf{e}_2$, $\pm\mathbf{e}_3$). -/
@[expose] def octahedralLebedevTheta : Fin 6 → ℝ
  | 0 => Real.pi / 2 | 1 => Real.pi / 2 | 2 => Real.pi / 2
  | 3 => Real.pi / 2 | 4 => 0 | 5 => Real.pi

/-- Azimuthal angles $\phi_i$ of the 6-point octahedral Lebedev rule ($\pm\mathbf{e}_1$,
$\pm\mathbf{e}_2$, $\pm\mathbf{e}_3$). -/
@[expose] def octahedralLebedevPhi : Fin 6 → ℝ
  | 0 => 0 | 1 => Real.pi | 2 => Real.pi / 2 | 3 => 3 * Real.pi / 2 | 4 => 0 | 5 => 0

/-- Equal weights $w_i = 2\pi / 3$ (summing to $4\pi$) of the 6-point octahedral Lebedev rule. -/
@[expose] def octahedralLebedevWeights : Fin 6 → ℝ := fun _ ↦ 2 * Real.pi / 3

/-- Canonical Cartesian axial characterization of the 6-point octahedral Lebedev rule: the nodes
map under `PaperLib.SphericalHarmonic.sphereParam` to $\pm\mathbf{e}_0, \pm\mathbf{e}_1,
\pm\mathbf{e}_2$, and the weights sum to the surface area $4\pi$ of $\mathbb{S}^2$. -/
theorem octahedralLebedev_sphereParam_eq :
    (PaperLib.SphericalHarmonic.sphereParam (octahedralLebedevPhi 0)
        (Real.pi / 2 - octahedralLebedevTheta 0) = EuclideanSpace.single 0 1) ∧
    (PaperLib.SphericalHarmonic.sphereParam (octahedralLebedevPhi 1)
        (Real.pi / 2 - octahedralLebedevTheta 1) = EuclideanSpace.single 0 (-1)) ∧
    (PaperLib.SphericalHarmonic.sphereParam (octahedralLebedevPhi 2)
        (Real.pi / 2 - octahedralLebedevTheta 2) = EuclideanSpace.single 1 1) ∧
    (PaperLib.SphericalHarmonic.sphereParam (octahedralLebedevPhi 3)
        (Real.pi / 2 - octahedralLebedevTheta 3) = EuclideanSpace.single 1 (-1)) ∧
    (PaperLib.SphericalHarmonic.sphereParam (octahedralLebedevPhi 4)
        (Real.pi / 2 - octahedralLebedevTheta 4) = EuclideanSpace.single 2 1) ∧
    (PaperLib.SphericalHarmonic.sphereParam (octahedralLebedevPhi 5)
        (Real.pi / 2 - octahedralLebedevTheta 5) = EuclideanSpace.single 2 (-1)) ∧
    (∑ i : Fin 6, octahedralLebedevWeights i =
      (volume : Measure E3).toSphere.real Set.univ) ∧
    (∑ i : Fin 6, octahedralLebedevWeights i = 4 * Real.pi) := by
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hw : ∑ i : Fin 6, octahedralLebedevWeights i = 4 * Real.pi := by
    simp only [Fin.sum_univ_six, octahedralLebedevWeights]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hw, PaperLib.SphericalHarmonic.toSphere_volume_fin_three_real_univ], hw⟩ <;>
    (ext j; fin_cases j <;> simp [octahedralLebedevPhi, octahedralLebedevTheta,
      EuclideanSpace.single, hcos3, hsin3])

/-- Canonical $\mathbb{S}^2$ embedding of the 6-point octahedral Lebedev nodes. -/
@[expose] def octahedralLebedevNodesS2 (i : Fin 6) : S2 :=
  PaperLib.SphericalHarmonic.sphereParamSphere (octahedralLebedevPhi i)
    (Real.pi / 2 - octahedralLebedevTheta i)

theorem octahedralLebedevNodesS2_def (i : Fin 6) :
    octahedralLebedevNodesS2 i =
      PaperLib.SphericalHarmonic.sphereParamSphere (octahedralLebedevPhi i)
        (Real.pi / 2 - octahedralLebedevTheta i) := rfl

@[simp, grind =] theorem coe_octahedralLebedevNodesS2 (i : Fin 6) :
    (octahedralLebedevNodesS2 i : E3) =
      PaperLib.SphericalHarmonic.sphereParam (octahedralLebedevPhi i)
        (Real.pi / 2 - octahedralLebedevTheta i) := rfl

/-- Canonical degree-$\le 1$ linear harmonic basis $\{1, x_0, x_1, x_2\}$ on $\mathbb{S}^2$. -/
@[expose] def octahedralLinearBasis : Fin 4 → S2 → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun u ↦ (u : E3) 0 | 2 => fun u ↦ (u : E3) 1 | 3 => fun u ↦ (u : E3) 2

@[simp, grind =] theorem octahedralLinearBasis_zero (u : S2) : octahedralLinearBasis 0 u = 1 := rfl
@[simp, grind =] theorem octahedralLinearBasis_one (u : S2) :
    octahedralLinearBasis 1 u = (u : E3) 0 := rfl
@[simp, grind =] theorem octahedralLinearBasis_two (u : S2) :
    octahedralLinearBasis 2 u = (u : E3) 1 := rfl
@[simp, grind =] theorem octahedralLinearBasis_three (u : S2) :
    octahedralLinearBasis 3 u = (u : E3) 2 := rfl

private theorem quadIntegral_harmonicCos_harmonicCos {n₁ m₁ n₂ m₂ : ℕ}
    (hm₁ : m₁ ≤ n₁) (hm₂ : m₂ ≤ n₂) :
    carleySphereInner (carleyHarmonicCos n₁ m₁) (carleyHarmonicCos n₂ m₂) =
      if n₁ = n₂ ∧ m₁ = m₂ then (if m₁ = 0 then (2 : ℝ) else 1) * Real.pi else 0 := by
  have h := carleyExactCoeffA_harmonicCos hm₁ hm₂; rw [carleyExactCoeffA_def] at h
  have hc : ((if m₁ = 0 then (2 : ℝ) else 1) * Real.pi) ≠ 0 := by split_ifs <;> positivity
  have hm := congrArg (((if m₁ = 0 then (2 : ℝ) else 1) * Real.pi) * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hm; rw [hm]; split_ifs <;> ring

private theorem quadIntegral_table {n₁ m₁ n₂ m₂ : ℕ} (hm₁ : m₁ ≤ n₁) (hm₂ : m₂ ≤ n₂) :
    carleySphereInner (carleyHarmonicCos n₁ m₁) (carleyHarmonicSin n₂ m₂) = 0 ∧
    carleySphereInner (carleyHarmonicSin n₁ m₁) (carleyHarmonicCos n₂ m₂) = 0 ∧
    carleySphereInner (carleyHarmonicSin n₁ m₁) (carleyHarmonicSin n₂ m₂) =
      if m₂ = 0 then 0 else if n₁ = n₂ ∧ m₁ = m₂ then Real.pi else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := carleyExactCoeffA_harmonicSin hm₁ hm₂; rw [carleyExactCoeffA_def] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by split_ifs <;> positivity))
  · have h := carleyExactCoeffB_harmonicCos hm₁ hm₂; rw [carleyExactCoeffB_def] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero Real.pi_ne_zero)
  · by_cases hm₂0 : m₂ = 0
    · subst hm₂0; simp [carleySphereInner_def, carleyHarmonicSin_def]
    · simp only [hm₂0, ↓reduceIte]
      have h := carleyExactCoeffB_harmonicSin hm₁ hm₂ hm₂0; rw [carleyExactCoeffB_def] at h
      have hm := congrArg (Real.pi * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul] at hm; rw [hm]; split_ifs <;> ring

private theorem carleyHarmonic_octahedral_eval :
    (∀ θ φ, carleyHarmonicCos 0 0 θ φ = Real.sqrt (1 / 2)) ∧
    (∀ θ φ, carleyHarmonicCos 1 0 θ φ = Real.sqrt (3 / 2) * Real.cos θ) ∧
    (∀ θ φ, carleyHarmonicCos 1 1 θ φ =
      Real.sqrt (3 / 4) * (1 - Real.cos θ ^ 2) ^ (1 / 2 : ℝ) * Real.cos φ) ∧
    (∀ n θ φ, carleyHarmonicSin n 0 θ φ = 0) ∧
    (∀ θ φ, carleyHarmonicSin 1 1 θ φ =
      Real.sqrt (3 / 4) * (1 - Real.cos θ ^ 2) ^ (1 / 2 : ℝ) * Real.sin φ) := by
  refine ⟨fun θ φ ↦ ?_, fun θ φ ↦ ?_, fun θ φ ↦ ?_, fun n θ φ ↦ ?_, fun θ φ ↦ ?_⟩
  · rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Int.natCast_zero,
      Real.assocLegendreUnsigned_zero_right, Polynomial.legendre_zero]; simp [Nat.factorial]
  · rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Int.natCast_zero,
      Real.assocLegendreUnsigned_zero_right, Polynomial.legendre_one]; norm_num [Nat.factorial]
  · rw [carleyHarmonicCos_def, carleyAssocLegendreBar_def, Int.natCast_one,
      Real.assocLegendreUnsigned_one_one]; norm_num [Nat.factorial]
  · simp [carleyHarmonicSin_def]
  · rw [carleyHarmonicSin_def, carleyAssocLegendreBar_def, Int.natCast_one,
      Real.assocLegendreUnsigned_one_one]; norm_num [Nat.factorial]

/-- Unconditional proof that the 6-point octahedral Lebedev quadrature rule is exact up to
degree $N_S = 1$. -/
theorem isExactSphericalQuadRule_octahedralLebedev :
    IsExactSphericalQuadRule 1 6 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi := by
  intro n₁ m₁ n₂ m₂ hm₁ hn₁ hm₂ hn₂
  obtain ⟨hc00, hc10, hc11, hs0, hs11⟩ := carleyHarmonic_octahedral_eval
  obtain ⟨hcs, hsc, hss⟩ := quadIntegral_table hm₁ hm₂
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  change _ = carleySphereInner _ _ ∧ _ = carleySphereInner _ _ ∧
    _ = carleySphereInner _ _ ∧ _ = carleySphereInner _ _
  rw [quadIntegral_harmonicCos_harmonicCos hm₁ hm₂, hcs, hsc, hss]
  have hz : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have ho : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := Real.one_rpow _
  have h12 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h32 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h34 : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hcross : ∀ {a b c d : ℕ}, b ≤ a → a ≤ 1 → d ≤ c → c ≤ 1 →
      ∑ i : Fin 6, octahedralLebedevWeights i *
        carleyHarmonicCos a b (octahedralLebedevTheta i) (octahedralLebedevPhi i) *
        carleyHarmonicSin c d (octahedralLebedevTheta i) (octahedralLebedevPhi i) = 0 := by
    intro a b c d hb ha hd hc
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
      simp only [Fin.sum_univ_six, octahedralLebedevWeights, octahedralLebedevTheta,
        octahedralLebedevPhi, hc00, hc10, hc11, hs0, hs11, Real.sin_zero, Real.sin_pi,
        Real.sin_pi_div_two, hsin3, Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two, hcos3,
        zero_pow (by norm_num : 2 ≠ 0), one_pow, neg_sq, sub_zero, sub_self, hz, ho] <;> ring
  refine ⟨?_, hcross hm₁ hn₁ hm₂ hn₂, ?_, ?_⟩
  · interval_cases n₁ <;> interval_cases m₁ <;> interval_cases n₂ <;> interval_cases m₂ <;>
      simp only [Fin.sum_univ_six, octahedralLebedevWeights, octahedralLebedevTheta,
        octahedralLebedevPhi, hc00, hc10, hc11, Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two,
        hcos3, zero_pow (by norm_num : 2 ≠ 0), one_pow, neg_sq, sub_zero, sub_self, hz, ho,
        ↓reduceIte, and_self, and_false, false_and, Nat.one_ne_zero, Nat.zero_ne_one] <;>
      ring_nf <;> simp only [h12, h32, h34] <;> ring
  · rw [← hcross hm₂ hn₂ hm₁ hn₁]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · interval_cases n₁ <;> interval_cases m₁ <;> interval_cases n₂ <;> interval_cases m₂ <;>
      simp only [Fin.sum_univ_six, octahedralLebedevWeights, octahedralLebedevTheta,
        octahedralLebedevPhi, hs0, hs11, Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two, hsin3,
        Real.cos_zero, Real.cos_pi, Real.cos_pi_div_two, zero_pow (by norm_num : 2 ≠ 0), one_pow,
        neg_sq, sub_zero, sub_self, hz, ho, ↓reduceIte, and_self, and_false, Nat.one_ne_zero,
        Nat.zero_ne_one]
    all_goals ring_nf
    simp only [h34]; ring

/-- Unconditional non-vacuity witness for `sphericalHarmonicInterpolant_exact_linearComb`
($N_S = 1$). -/
theorem sphericalHarmonicInterpolant_octahedralLebedev_exact (a b : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    sphericalHarmonicInterpolant 1 6 octahedralLebedevWeights
      octahedralLebedevTheta octahedralLebedevPhi
      (fun i ↦ ∑ n ∈ Finset.range 2, ∑ m ∈ Finset.range (n + 1),
        (a n m * carleyHarmonicCos n m (octahedralLebedevTheta i) (octahedralLebedevPhi i) +
          b n m * carleyHarmonicSin n m (octahedralLebedevTheta i) (octahedralLebedevPhi i)))
      θ φ =
      ∑ n ∈ Finset.range 2, ∑ m ∈ Finset.range (n + 1),
        (a n m * carleyHarmonicCos n m θ φ + b n m * carleyHarmonicSin n m θ φ) :=
  sphericalHarmonicInterpolant_exact_linearComb isExactSphericalQuadRule_octahedralLebedev a b θ φ

/-- Quadrature-exactness of the 6-point octahedral Lebedev rule on
`Submodule.span ℝ (Set.range octahedralLinearBasis)` over $\mathbb{S}^2$. -/
theorem octahedralLebedev_isQuadratureExactOn_linear :
    Quadrature.IsQuadratureExactOn octahedralLebedevWeights octahedralLebedevNodesS2
      (volume : Measure E3).toSphere (Submodule.span ℝ (Set.range octahedralLinearBasis)) := by
  rw [Quadrature.isQuadratureExactOn_span_range_iff]
  let amb : Fin 4 → E3 → ℝ | 0 => fun _ ↦ 1 | 1 => (· 0) | 2 => (· 1) | 3 => (· 2)
  let H : Fin 4 → ℝ → ℝ → ℝ := fun k ↦ match k with
    | 0 => carleyHarmonicCos 0 0 | 1 => carleyHarmonicCos 1 1
    | 2 => carleyHarmonicSin 1 1 | 3 => carleyHarmonicCos 1 0
  let c : Fin 4 → ℝ := fun k ↦ match k with
    | 0 => (Real.sqrt (1 / 2))⁻¹ | 1 => (Real.sqrt (3 / 4))⁻¹
    | 2 => (Real.sqrt (3 / 4))⁻¹ | 3 => (Real.sqrt (3 / 2))⁻¹
  have hamb (k : Fin 4) (u : S2) : octahedralLinearBasis k u = amb k (u : E3) := by
    fin_cases k <;> rfl
  have hcont (k : Fin 4) : Continuous (amb k) := by fin_cases k <;> dsimp [amb] <;> fun_prop
  obtain ⟨hc00, hc10, hc11, -, hs11⟩ := carleyHarmonic_octahedral_eval
  have hmatch (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
      amb k (PaperLib.SphericalHarmonic.sphereParam φ (Real.pi / 2 - θ)) = c k * H k θ φ := by
    have hsin : (1 - Real.cos θ ^ 2) ^ (1 / 2 : ℝ) = Real.sin θ := by
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
    fin_cases k <;> dsimp [amb, c, H]
    · rw [hc00, inv_mul_cancel₀ (by positivity)]
    · rw [hc11, hsin]; simp [← mul_assoc, Real.cos_pi_div_two_sub]
    · rw [hs11, hsin]; simp [← mul_assoc, Real.cos_pi_div_two_sub]
    · rw [hc10]; simp [← mul_assoc, Real.sin_pi_div_two_sub]
  have hθq (q : Fin 6) : octahedralLebedevTheta q ∈ Set.Icc 0 Real.pi := by
    fin_cases q <;> constructor <;> simp only [octahedralLebedevTheta] <;> linarith [Real.pi_pos]
  intro i j
  refine ⟨Continuous.integrable_of_hasCompactSupport (by
    simp_rw [hamb]; exact ((hcont i).comp continuous_subtype_val).mul
      ((hcont j).comp continuous_subtype_val)) (HasCompactSupport.of_compactSpace _), ?_⟩
  have hquad : Quadrature.quadInner octahedralLebedevWeights octahedralLebedevNodesS2
      (octahedralLinearBasis i) (octahedralLinearBasis j) =
      c i * c j * ∑ q : Fin 6, octahedralLebedevWeights q *
        H i (octahedralLebedevTheta q) (octahedralLebedevPhi q) *
        H j (octahedralLebedevTheta q) (octahedralLebedevPhi q) := by
    rw [Quadrature.quadInner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by
      rw [hamb i, hamb j, coe_octahedralLebedevNodesS2, hmatch i (hθq q), hmatch j (hθq q)]; ring
  have hint : ∫ u : S2, octahedralLinearBasis i u * octahedralLinearBasis j u
      ∂(volume : Measure E3).toSphere = c i * c j * carleySphereInner (H i) (H j) := by
    simp_rw [hamb]
    rw [PaperLib.SphericalHarmonic.integral_toSphere_fin_three_mul_eq_sphericalInnerReal
      (hcont i) (hcont j), SphericalHarmonic.sphericalInnerReal_def, carleySphereInner_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    simp_rw [hmatch _ hθ, show ∀ φ, c i * H i θ φ * (c j * H j θ φ) =
      c i * c j * (H i θ φ * H j θ φ) from fun _ ↦ by ring, intervalIntegral.integral_const_mul]
    ring
  rw [hquad, hint, carleySphereInner_def]; congr 1
  let e := @isExactSphericalQuadRule_octahedralLebedev
  fin_cases i <;> fin_cases j <;> dsimp [H] <;>
    first | exact (e (by decide) (by decide) (by decide) (by decide)).1
          | exact (e (by decide) (by decide) (by decide) (by decide)).2.1
          | exact (e (by decide) (by decide) (by decide) (by decide)).2.2.1
          | exact (e (by decide) (by decide) (by decide) (by decide)).2.2.2

/-- Exact integration of degree-$\le 1$ linear harmonics on $\mathbb{S}^2$. -/
theorem octahedralLebedev_toSphere_integral_eq {f : S2 → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range octahedralLinearBasis)) :
    ∑ i : Fin 6, octahedralLebedevWeights i * f (octahedralLebedevNodesS2 i) =
      ∫ u : S2, f u ∂(volume : Measure E3).toSphere := by
  simpa using octahedralLebedev_isQuadratureExactOn_linear.quadInner_eq_integral hf
    (Submodule.subset_span ⟨0, rfl⟩)

/-! ### Section 2.2 and Algorithm 1 formalization-note counterexamples -/

private theorem double_sum_modeIndex_even {NS n m : ℕ} (hn : n ≤ NS) (hm : m ≤ n)
    (f g : ℕ → ℕ → ℝ) :
    (∑ n' ∈ Finset.range (NS + 1), ∑ m' ∈ Finset.range (n' + 1),
      if 2 * sphericalModeIndex n m = 2 * sphericalModeIndex n' m' then f n' m'
      else if 2 * sphericalModeIndex n m = 2 * sphericalModeIndex n' m' + 1 then g n' m'
      else 0) = f n m := by
  have hstep : ∀ n' m', m' ≤ n' → (n' ≠ n ∨ m' ≠ m) →
      (if 2 * sphericalModeIndex n m = 2 * sphericalModeIndex n' m' then f n' m'
       else if 2 * sphericalModeIndex n m = 2 * sphericalModeIndex n' m' + 1 then g n' m'
       else 0) = 0 := fun n' m' hm' hne ↦ by
    have hinj : sphericalModeIndex n m ≠ sphericalModeIndex n' m' := fun heq ↦ by
      rcases sphericalModeIndex_injective hm hm' heq with ⟨rfl, rfl⟩
      exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · simp
    · exact fun m' hm' hne ↦ hstep n m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')) (Or.inr hne)
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
  · exact fun n' _ hne ↦ Finset.sum_eq_zero fun m' hm' ↦
      hstep n' m' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')) (Or.inl hne)
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem

/-- Unnormalized analysis matrix printed verbatim in Algorithm 1, omitting $1/(1 + \delta_{m0})$
and $1/\pi$. -/
@[expose] def paperAlg1Matrix (NS NQ : ℕ) (w θ φ : Fin NQ → ℝ) :
    Matrix (Fin (sphericalModeCount NS)) (Fin NQ) ℝ :=
  Matrix.of fun r i ↦
    ∑ n ∈ Finset.range (NS + 1), ∑ m ∈ Finset.range (n + 1),
      if r.1 = 2 * sphericalModeIndex n m then w i * carleyHarmonicCos n m (θ i) (φ i)
      else if r.1 = 2 * sphericalModeIndex n m + 1 then
        w i * carleyHarmonicSin n m (θ i) (φ i) else 0

/-- Formalization note for Algorithm 1: no scalar rescaling
$c$ of the 6-point octahedral Lebedev weights recovers coefficient $1$ for both
`carleyHarmonicCos 1 0` and `carleyHarmonicCos 1 1` (diagonal ratio $2 : 1$). -/
theorem errata_alg1_missing_kronecker_factor_counterexample (c : ℝ) :
    ¬ ((paperAlg1Matrix 1 6 (fun i ↦ c * octahedralLebedevWeights i)
          octahedralLebedevTheta octahedralLebedevPhi).mulVec
            (fun i ↦ carleyHarmonicCos 1 0
              (octahedralLebedevTheta i) (octahedralLebedevPhi i))
            ⟨2 * sphericalModeIndex 1 0,
              two_mul_sphericalModeIndex_lt (by norm_num) (by norm_num)⟩ = 1 ∧
        (paperAlg1Matrix 1 6 (fun i ↦ c * octahedralLebedevWeights i)
          octahedralLebedevTheta octahedralLebedevPhi).mulVec
            (fun i ↦ carleyHarmonicCos 1 1
              (octahedralLebedevTheta i) (octahedralLebedevPhi i))
            ⟨2 * sphericalModeIndex 1 1,
              two_mul_sphericalModeIndex_lt (by norm_num) (by norm_num)⟩ = 1) := by
  have hdiag : ∀ (m : ℕ) (hm : m ≤ 1),
      (paperAlg1Matrix 1 6 (fun i ↦ c * octahedralLebedevWeights i)
        octahedralLebedevTheta octahedralLebedevPhi).mulVec
          (fun i ↦ carleyHarmonicCos 1 m (octahedralLebedevTheta i) (octahedralLebedevPhi i))
          ⟨2 * sphericalModeIndex 1 m, two_mul_sphericalModeIndex_lt le_rfl hm⟩ =
        c * ((if m = 0 then (2 : ℝ) else 1) * Real.pi) := fun m hm ↦ by
    simp only [Matrix.mulVec, dotProduct, paperAlg1Matrix, Matrix.of_apply]
    have hrow : ∀ i : Fin 6, (∑ n' ∈ Finset.range 2, ∑ m' ∈ Finset.range (n' + 1),
        if 2 * sphericalModeIndex 1 m = 2 * sphericalModeIndex n' m' then
          c * octahedralLebedevWeights i *
            carleyHarmonicCos n' m' (octahedralLebedevTheta i) (octahedralLebedevPhi i)
        else if 2 * sphericalModeIndex 1 m = 2 * sphericalModeIndex n' m' + 1 then
          c * octahedralLebedevWeights i *
            carleyHarmonicSin n' m' (octahedralLebedevTheta i) (octahedralLebedevPhi i) else 0) =
        c * octahedralLebedevWeights i *
          carleyHarmonicCos 1 m (octahedralLebedevTheta i) (octahedralLebedevPhi i) :=
      fun i ↦ double_sum_modeIndex_even (NS := 1) le_rfl hm _ _
    simp only [hrow]
    have hpull : (∑ i : Fin 6, c * octahedralLebedevWeights i *
        carleyHarmonicCos 1 m (octahedralLebedevTheta i) (octahedralLebedevPhi i) *
        carleyHarmonicCos 1 m (octahedralLebedevTheta i) (octahedralLebedevPhi i)) =
        c * ∑ i : Fin 6, octahedralLebedevWeights i *
          carleyHarmonicCos 1 m (octahedralLebedevTheta i) (octahedralLebedevPhi i) *
          carleyHarmonicCos 1 m (octahedralLebedevTheta i) (octahedralLebedevPhi i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hq := (isExactSphericalQuadRule_octahedralLebedev hm le_rfl hm le_rfl).1
    change _ = carleySphereInner _ _ at hq
    rw [hpull, hq, quadIntegral_harmonicCos_harmonicCos hm hm]; simp
  have h10 := hdiag 0 (by norm_num); have h11 := hdiag 1 (by norm_num)
  simp only [↓reduceIte, Nat.one_ne_zero, one_mul] at h10 h11
  rintro ⟨he10, he11⟩; linarith

/-- Formalization note for Eqs. (10a)-(10b) (`Manuscript.tex:417-430`): evaluating the unscaled
quadrature formula without $1/\pi$ on the exact 6-point octahedral Lebedev rule for $f \equiv 1$
reproduces $\pi \ne 1$ at every $(\theta, \phi)$. -/
theorem errata_interpolation_expansion_constant_one_counterexample (θ φ : ℝ) :
    carleyHarmonicCos 0 0 θ φ *
        ((1 / 2 : ℝ) * ∑ i : Fin 6, octahedralLebedevWeights i *
          carleyHarmonicCos 0 0 (octahedralLebedevTheta i) (octahedralLebedevPhi i) * 1) =
        Real.pi ∧
      carleyHarmonicCos 0 0 θ φ *
        ((1 / 2 : ℝ) * ∑ i : Fin 6, octahedralLebedevWeights i *
          carleyHarmonicCos 0 0 (octahedralLebedevTheta i) (octahedralLebedevPhi i) * 1) ≠ 1 := by
  have hc00 := carleyHarmonic_octahedral_eval.1
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hval : carleyHarmonicCos 0 0 θ φ *
      ((1 / 2 : ℝ) * ∑ i : Fin 6, octahedralLebedevWeights i *
        carleyHarmonicCos 0 0 (octahedralLebedevTheta i) (octahedralLebedevPhi i) * 1) =
      Real.pi := by
    simp only [Fin.sum_univ_six, octahedralLebedevWeights, hc00, mul_one]
    linear_combination 2 * Real.pi * hsq
  exact ⟨hval, by linarith [hval, Real.two_le_pi]⟩

/-- Unbarred evaluation vector printed verbatim in Eq. (13) (`Manuscript.tex:450-456`), using
unnormalized $P_n^m(\cos\theta)$ instead of normalized $\bar{P}_n^m(\theta)$ (Algorithm 2). -/
@[expose] def paperUnbarredEvalVec (NS : ℕ) (θ φ : ℝ) : Fin (sphericalModeCount NS) → ℝ :=
  fun r ↦
    ∑ n ∈ Finset.range (NS + 1), ∑ m ∈ Finset.range (n + 1),
      if r.1 = 2 * sphericalModeIndex n m then
        Real.assocLegendreUnsigned n (m : ℤ) (Real.cos θ) * Real.cos ((m : ℝ) * φ)
      else if r.1 = 2 * sphericalModeIndex n m + 1 then
        Real.assocLegendreUnsigned n (m : ℤ) (Real.cos θ) * Real.sin ((m : ℝ) * φ)
      else 0

/-- Formalization note for Eq. (13) (`Manuscript.tex:450-456`): replacing $\bar{P}_1^0(\theta)$ by
unbarred $P_1^0(\cos\theta) = (Polynomial.legendre\ 1).\mathrm{eval}(\cos\theta)$ in the
evaluation vector fails to reproduce `carleyHarmonicCos 1 0` at $\theta = 0, \phi = 0$
($1 \ne \sqrt{3/2}$). -/
theorem errata_interpolation_b_unbarred_counterexample :
    dotProduct (paperUnbarredEvalVec 1 0 0)
        ((lebedevAnalysisMatrix 1 6 octahedralLebedevWeights
          octahedralLebedevTheta octahedralLebedevPhi).mulVec
          (fun i ↦ carleyHarmonicCos 1 0
            (octahedralLebedevTheta i) (octahedralLebedevPhi i))) =
        (Polynomial.legendre 1).eval (Real.cos 0) ∧
      (Polynomial.legendre 1).eval (Real.cos 0) = 1 ∧
      carleyHarmonicCos 1 0 0 0 = Real.sqrt (3 / 2) ∧
      dotProduct (paperUnbarredEvalVec 1 0 0)
        ((lebedevAnalysisMatrix 1 6 octahedralLebedevWeights
          octahedralLebedevTheta octahedralLebedevPhi).mulVec
          (fun i ↦ carleyHarmonicCos 1 0
            (octahedralLebedevTheta i) (octahedralLebedevPhi i))) ≠
        carleyHarmonicCos 1 0 0 0 := by
  have hmv := lebedevAnalysisMatrix_mulVec_harmonicCos isExactSphericalQuadRule_octahedralLebedev
    (n := 1) (m := 0) le_rfl (by norm_num)
  have hdot : dotProduct (paperUnbarredEvalVec 1 0 0)
      ((lebedevAnalysisMatrix 1 6 octahedralLebedevWeights
        octahedralLebedevTheta octahedralLebedevPhi).mulVec
        (fun i ↦ carleyHarmonicCos 1 0
          (octahedralLebedevTheta i) (octahedralLebedevPhi i))) =
      (Polynomial.legendre 1).eval (Real.cos 0) := by
    rw [hmv, dotProduct_indicator_eq _
      ⟨2 * sphericalModeIndex 1 0, two_mul_sphericalModeIndex_lt le_rfl (by norm_num)⟩]
    simp only [paperUnbarredEvalVec]
    rw [double_sum_modeIndex_even (NS := 1) le_rfl (by norm_num)]
    simp [Real.assocLegendreUnsigned_zero_right]
  have hleg : (Polynomial.legendre 1).eval (Real.cos 0) = 1 := by
    rw [Polynomial.legendre_one]; simp
  have hbar : carleyHarmonicCos 1 0 0 0 = Real.sqrt (3 / 2) := by
    rw [carleyHarmonic_octahedral_eval.2.1]; simp
  refine ⟨hdot, hleg, hbar, ?_⟩
  rw [hdot, hleg, hbar]
  intro heq
  have hsq : (1 : ℝ) ^ 2 = Real.sqrt (3 / 2) ^ 2 := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

end Papers.arxiv_2506_04809
