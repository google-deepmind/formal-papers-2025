module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Manifold
public import PaperLib.AlgebraicTopology.ToricTopology.BosioMeersseman
public import Papers.arxiv_2503_00446.ComplexToCorners
public import Papers.arxiv_2503_00446.CornersCollar
public import Papers.arxiv_2503_00446.MomentAngleQuadrics

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Equivariant Smooth Uniqueness for Real Moment-Angle Manifolds (`arXiv:2503.00446`, §1 & §4)

Completes Section 4 and Section 1 of `arXiv:2503.00446`:
- Hadamard FTC $C^\infty$ upgrade (`TorusEquivC1Diffeo.contDiffOn_signedRadiusMap_top`,
  `TorusEquivC1Diffeo.contDiffOn_radiusMap_top`): when the $(S^1)^n$-equivariant diffeomorphism
  `D.f` is $C^\infty$ on `D.A`, both `signedRadiusMap D.f` on `realSlice D.A` and `radiusMap D.f`
  on `nonnegSlice D.A` are $C^\infty$;
- Smooth quadratic-corners upgrade `quadraticCornersSmoothDiffeomorphOfComplex` of Theorem 4.1(2);
- Theorem 4.1(3) (`\label{RPth}`, `main.tex:530–536`) and bundled Theorem 4.1
  (`equivariant_polar_and_real_diffeomorph_of_complex`): induced $(\mathbb{Z}^\times)$-equivariant
  diffeomorphism `realMomentAngleSmoothDiffeomorphOfComplex` ($C^\infty$) and
  `realMomentAngleC1DiffeomorphOfComplex` ($C^1$) between `P.QuadricRealMomentAngle` and
  `Q.QuadricRealMomentAngle`, plus bundled `realMomentAngleWeakEquivariantDiffeomorphOfComplex`;
- Theorem 1.1 (`main.tex:164–166`): combinatorial equivalence of compact simple $H$-polytopes
  `P` and `Q` implies existence of a weakly $(\mathbb{Z}^\times)$-equivariant $C^\infty$
  diffeomorphism between `P.QuadricRealMomentAngle` and `Q.QuadricRealMomentAngle`
  (`exists_equivariant_diffeomorph_quadricReal_of_geomNerve_equiv`,
  `exists_weakEquivariantDiffeomorph_quadricReal_of_geomNerve_equiv`,
  `exists_weakEquivariantDiffeomorph_quadricReal_of_isCombEquiv`);
- Corollary 4.2 (`main.tex:538–543`): combinatorially equivalent compact simple $H$-polytopes
  are $C^\infty$-diffeomorphic as manifolds with corners with their linear smooth structures
  (`exists_linearPolytopeCorners_diffeomorph_of_geomNerve_equiv`,
  `nonempty_linearPolytopeCorners_diffeomorph_of_isCombEquiv`);
- Joint non-vacuity witnesses (`witness_anisotropic_triangle_all_hypotheses`) strictly under
  standard Lean axioms on concrete compact simple triangles.

## Formalization notes

None in Theorem 1.1, Theorem 4.1, or Corollary 4.2 (see `README.md#formalization-notes` for
the star-convexity / simple-connectedness phase-lift note on Lemma 4.5(1)).
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function GeomHPolytope MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

section HadamardSmoothExtension

variable {n : ℕ}

private lemma contDiff_complexOfReal_top : ContDiff ℝ ∞ (complexOfReal (n := n)) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  have heq : (fun x : Fin n → ℝ ↦ complexOfReal x j) = fun x ↦ (x j : ℂ) :=
    funext fun x ↦ complexOfReal_apply x j
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)

private lemma contDiffAt_complex_norm {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖) w₀ := by
  have hsq_ne : ‖w₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw₀)
  have hcomp : ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.sqrt (‖w‖ ^ 2)) w₀ :=
    (Real.contDiffAt_sqrt hsq_ne).comp w₀ (contDiff_norm_sq ℝ).contDiffAt
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  exact (Real.sqrt_sq (norm_nonneg w)).symm

private lemma sign_mul_abs_eq_self (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

private lemma contDiffOn_dfDu_top (D : TorusEquivC1Diffeo n)
    (hD_top : ContDiffOn ℝ ∞ D.f D.A) (j k : Fin n) :
    ContDiffOn ℝ ∞ (dfDu D.f j k) D.A := by
  have hcoord : ContDiffOn ℝ ∞ (fun w ↦ D.f w j) D.A :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j).comp_contDiffOn hD_top
  have hfd_w : ContDiffOn ℝ ∞ (fderivWithin ℝ (fun w ↦ D.f w j) D.A) D.A :=
    hcoord.fderivWithin D.isOpen_A.uniqueDiffOn (m := ∞) (by simp)
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w ↦ D.f w j)) D.A :=
    hfd_w.congr fun z hz ↦ (fderivWithin_of_isOpen D.isOpen_A hz).symm
  have heq : dfDu D.f j k = fun z ↦ fderiv ℝ (fun w ↦ D.f w j) z (eRe k) :=
    funext fun z ↦ dfDu_def D.f j k z
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (eRe k)).contDiff.comp_contDiffOn hfd

/-- Hadamard FTC $C^\infty$ upgrade: if `(D : TorusEquivC1Diffeo n)` has `ContDiffOn ℝ ∞ D.f D.A`,
then `signedRadiusMap D.f` is $C^\infty$ on `realSlice D.A`. -/
theorem TorusEquivC1Diffeo.contDiffOn_signedRadiusMap_top (D : TorusEquivC1Diffeo n)
    (hD_top : ContDiffOn ℝ ∞ D.f D.A) :
    ContDiffOn ℝ ∞ (signedRadiusMap D.f) (realSlice D.A) := by
  have hopen : IsOpen (realSlice D.A) := isOpen_realSlice D.isOpen_A
  intro u₀ hu₀
  refine (contDiffAt_pi.mpr fun k ↦ ?_).contDiffWithinAt
  let F_k : (Fin n → ℝ) → ℂ := fun u ↦ D.f (complexOfReal u) k
  have hFk_diff : ContDiffOn ℝ ∞ F_k (realSlice D.A) :=
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) k).comp_contDiffOn hD_top).comp
      contDiff_complexOfReal_top.contDiffOn fun _ hu ↦ (mem_realSlice_iff D.A _).mp hu
  rcases lt_trichotomy (u₀ k) 0 with hneg | hu₀k | hpos
  · have hFk0 : F_k u₀ ≠ 0 := by
      intro h0
      have hc0 := (D.apply_eq_zero_iff ((mem_realSlice_iff D.A u₀).mp hu₀) k).mp h0
      rw [complexOfReal_apply, Complex.ofReal_eq_zero] at hc0
      exact hneg.ne hc0
    have hat : ContDiffAt ℝ ∞ (fun u ↦ -‖F_k u‖) u₀ :=
      ((contDiffAt_complex_norm hFk0).comp u₀ (hFk_diff.contDiffAt (hopen.mem_nhds hu₀))).neg
    refine hat.congr_of_eventuallyEq ?_
    have hV : realSlice D.A ∩ {u : Fin n → ℝ | u k < 0} ∈ 𝓝 u₀ :=
      (hopen.inter (isOpen_lt (continuous_apply k) continuous_const)).mem_nhds ⟨hu₀, hneg⟩
    filter_upwards [hV] with u ⟨hu, huk⟩
    rw [signedRadiusMap_apply, ← D.norm_apply_complexOfReal hu k, Real.sign_of_neg huk]
    dsimp only [F_k]; ring
  · obtain ⟨δ, hδ, hB_sub⟩ := Metric.isOpen_iff.mp hopen u₀ hu₀
    let B : Set (Fin n → ℝ) := Metric.ball u₀ δ
    let Φ_path : (Fin n → ℝ) × ℝ → Fin n → ℝ := fun p ↦ Function.update p.1 k (p.2 * p.1 k)
    have hΦ_diff : ContDiff ℝ (⊤ : ℕ∞) Φ_path := by
      refine contDiff_pi.mpr fun j ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        have heq : (fun p : (Fin n → ℝ) × ℝ ↦ Φ_path p j) = fun p ↦ p.2 * p.1 j :=
          funext fun p ↦ by simp [Φ_path]
        rw [heq]
        exact contDiff_snd.mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_fst)
      · have heq : (fun p : (Fin n → ℝ) × ℝ ↦ Φ_path p j) = fun p ↦ p.1 j :=
          funext fun p ↦ by simp [Φ_path, Function.update_of_ne hjk]
        rw [heq]
        exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_fst
    have hΦ_ball : ∀ u ∈ B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Function.update u k (s * u k) ∈ B := by
      intro u hu s hs
      rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hu ⊢
      intro j
      by_cases hjk : j = k
      · subst hjk
        rw [Function.update_self, Real.dist_eq, hu₀k, sub_zero, abs_mul, abs_of_nonneg hs.1]
        have hu_k : |u j| < δ := by simpa [Real.dist_eq, hu₀k] using hu j
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hu_k
      · rw [Function.update_of_ne hjk]
        exact hu j
    let g_int : (Fin n → ℝ) → ℝ → ℂ :=
      fun u s ↦ dfDu D.f k k (complexOfReal (Function.update u k (s * u k)))
    have hg_diff : ContDiffOn ℝ (⊤ : ℕ∞) g_int.uncurry (B ×ˢ ([[0, 1]] : Set ℝ)) := by
      have hdf_top : ContDiffOn ℝ (⊤ : ℕ∞) (dfDu D.f k k) D.A := contDiffOn_dfDu_top D hD_top k k
      have hc_top : ContDiff ℝ (⊤ : ℕ∞) (complexOfReal (n := n)) := contDiff_complexOfReal_top
      refine hdf_top.comp (hc_top.comp hΦ_diff).contDiffOn ?_
      rintro ⟨u, s⟩ ⟨huB, hs⟩
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact (mem_realSlice_iff D.A _).mp (hB_sub (hΦ_ball u huB s hs))
    let H_k : (Fin n → ℝ) → ℂ := fun u ↦ ∫ s in (0 : ℝ)..1, g_int u s
    have hHk_diff : ContDiffOn ℝ ∞ H_k B :=
      hg_diff.parametric_intervalIntegral Metric.isOpen_ball
    have hftc : ∀ u ∈ B, F_k u = (u k : ℂ) * H_k u := by
      intro u huB
      let γ : ℝ → ℂ := fun s ↦ F_k (Function.update u k (s * u k))
      have hγ_c1 : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1) := by
        have hline : ContDiff ℝ ∞ (fun s : ℝ ↦ Function.update u k (s * u k)) := by
          refine contDiff_pi.mpr fun j ↦ ?_
          by_cases hjk : j = k
          · subst hjk
            simpa [Function.update_self] using contDiff_id.mul contDiff_const
          · simpa [Function.update_of_ne hjk] using (contDiff_const : ContDiff ℝ ∞ fun _ ↦ u j)
        exact (hFk_diff.of_le (by simp)).comp (hline.of_le (by simp)).contDiffOn
          fun s hs ↦ hB_sub (hΦ_ball u huB s hs)
      have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv γ s = (u k : ℂ) * g_int u s := by
        intro s hs
        let w_s := Function.update u k (s * u k)
        have hws_A : complexOfReal w_s ∈ D.A :=
          (mem_realSlice_iff D.A w_s).mp (hB_sub (hΦ_ball u huB s hs))
        have hshift : γ = fun s' : ℝ ↦
            D.f (complexOfReal w_s + ((s' - s) * u k) • eRe k) k := by
          ext s'
          have hupd : Function.update u k (s' * u k) =
              w_s + ((s' - s) * u k) • Pi.single k (1 : ℝ) := by
            ext j
            by_cases hjk : j = k
            · subst hjk
              simp only [w_s, Function.update_self, Pi.add_apply, Pi.smul_apply,
                Pi.single_eq_same, smul_eq_mul, mul_one]
              ring
            · simp [w_s, Function.update_of_ne hjk, Pi.single_eq_of_ne hjk]
          dsimp only [γ, F_k]
          rw [hupd, complexOfReal_add_smul_eRe]
        have hlin : HasDerivAt (fun s' : ℝ ↦ (s' - s) * u k) (u k) s := by
          simpa [one_mul] using ((hasDerivAt_id s).sub_const s).mul_const (u k)
        have hcomp := HasDerivAt.scomp_of_eq s (D.hasDerivAt_f_eRe hws_A k k) hlin
          (by simp)
        rw [hshift]
        have hd : HasDerivAt (fun s' : ℝ ↦
            D.f (complexOfReal w_s + ((s' - s) * u k) • eRe k) k)
            ((u k : ℂ) * g_int u s) s := by
          simpa [Function.comp_def, Complex.real_smul, g_int, w_s] using hcomp
        exact hd.deriv
      have hint := intervalIntegral.integral_deriv_of_contDiffOn_Icc hγ_c1 zero_le_one
      have hint_eq : (∫ s in (0 : ℝ)..1, deriv γ s) = (u k : ℂ) * H_k u := by
        rw [intervalIntegral.integral_congr fun s hs ↦
          hγ_deriv s (by rwa [Set.uIcc_of_le zero_le_one] at hs),
          intervalIntegral.integral_const_mul]
      have hγ1 : γ 1 = F_k u := by
        dsimp only [γ]; rw [one_mul, Function.update_eq_self]
      have hγ0 : γ 0 = 0 := by
        dsimp only [γ, F_k]
        rw [zero_mul]
        have h0_mem : Function.update u k 0 ∈ realSlice D.A := by
          simpa [zero_mul] using hB_sub (hΦ_ball u huB 0 ⟨le_rfl, zero_le_one⟩)
        exact D.apply_eq_zero_of_eq_zero ((mem_realSlice_iff D.A _).mp h0_mem) (by simp)
      rw [hint_eq, hγ1, hγ0, sub_zero] at hint
      exact hint.symm
    have hHk_u0 : H_k u₀ = dfDu D.f k k (complexOfReal u₀) := by
      have hconst : ∀ s : ℝ, g_int u₀ s = dfDu D.f k k (complexOfReal u₀) := fun s ↦ by
        dsimp only [g_int]
        rw [hu₀k, mul_zero, ← hu₀k, Function.update_eq_self]
      simp_rw [H_k, hconst, intervalIntegral.integral_const, sub_zero, one_smul]
    have hHk_ne : H_k u₀ ≠ 0 := by
      rw [hHk_u0]
      exact D.dfDu_ne_zero_of_zero ((mem_realSlice_iff D.A u₀).mp hu₀) (by simp [hu₀k])
    have hat : ContDiffAt ℝ ∞ (fun u : Fin n → ℝ ↦ u k * ‖H_k u‖) u₀ :=
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).contDiffAt.mul
        ((contDiffAt_complex_norm hHk_ne).comp u₀
          (hHk_diff.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))))
    refine hat.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u huB
    have hu_A : u ∈ realSlice D.A := hB_sub huB
    rw [signedRadiusMap_apply, ← D.norm_apply_complexOfReal hu_A k]
    change Real.sign (u k) * ‖F_k u‖ = u k * ‖H_k u‖
    rw [hftc u huB, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc,
      sign_mul_abs_eq_self]
  · have hFk0 : F_k u₀ ≠ 0 := by
      intro h0
      have hc0 := (D.apply_eq_zero_iff ((mem_realSlice_iff D.A u₀).mp hu₀) k).mp h0
      rw [complexOfReal_apply, Complex.ofReal_eq_zero] at hc0
      exact hpos.ne' hc0
    have hat : ContDiffAt ℝ ∞ (fun u ↦ ‖F_k u‖) u₀ :=
      (contDiffAt_complex_norm hFk0).comp u₀ (hFk_diff.contDiffAt (hopen.mem_nhds hu₀))
    refine hat.congr_of_eventuallyEq ?_
    have hV : realSlice D.A ∩ {u : Fin n → ℝ | 0 < u k} ∈ 𝓝 u₀ :=
      (hopen.inter (isOpen_lt continuous_const (continuous_apply k))).mem_nhds ⟨hu₀, hpos⟩
    filter_upwards [hV] with u ⟨hu, huk⟩
    rw [signedRadiusMap_apply, ← D.norm_apply_complexOfReal hu k, Real.sign_of_pos huk, one_mul]

/-- Hadamard FTC $C^\infty$ upgrade on the nonnegative quadrant slice: if
`ContDiffOn ℝ ∞ D.f D.A`, then `radiusMap D.f` is $C^\infty$ on `nonnegSlice D.A`. -/
theorem TorusEquivC1Diffeo.contDiffOn_radiusMap_top (D : TorusEquivC1Diffeo n)
    (hD_top : ContDiffOn ℝ ∞ D.f D.A) :
    ContDiffOn ℝ ∞ (radiusMap D.f) (nonnegSlice D.A) :=
  ((D.contDiffOn_signedRadiusMap_top hD_top).mono (nonnegSlice_subset_realSlice D.A)).congr
    D.signedRadiusMap_eqOn_nonnegSlice

end HadamardSmoothExtension

section SmoothQuadraticCorners

universe u v
variable {F₁ : Type u} {F₂ : Type v} [Fintype F₁] [Fintype F₂] {n : ℕ}
variable (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
variable [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
variable (σ : F₁ ≃ F₂)
variable (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
  Q.QuadricComplexMomentAngle)

private lemma contMDiff_quadraticCornersMap_top
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    ContMDiff (𝓡c n) (𝓡c n) ∞ (fun x : P.QuadraticPolytopeCorners ↦
      (⟨orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier⟩ : Q.QuadraticPolytopeCorners)) := by
  let g_map : P.QuadraticPolytopeCorners → Q.QuadraticPolytopeCorners :=
    fun x ↦ ⟨orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier⟩
  intro x₀
  obtain ⟨v, hv, hx₀v⟩ := exists_vertex_mem_vertexOpen hP.out x₀.toCarrier
  let w := (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1
  have hw : w ∈ Q.vertices := orbitHomeomorph_vertex_mem P Q σ Φ hΦ hv
  let φ := P.quadraticVertexChart hP.out hv
  let ψ := Q.quadraticVertexChart hQ.out hw
  have hx₀_src : x₀ ∈ φ.source := by
    dsimp only [φ]; rw [P.quadraticVertexChart_source]; exact hx₀v
  have hmaps : Set.MapsTo g_map φ.source ψ.source := by
    intro x hx
    dsimp only [φ, ψ, g_map] at hx ⊢
    rw [P.quadraticVertexChart_source] at hx
    rw [Q.quadraticVertexChart_source]
    change orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier ∈ Q.vertexOpen w
    let z := P.realToComplexQuadric (P.canonicalSection x.toCarrier)
    have hzv : z ∈ complexVertexOpen P hv := by
      rw [mem_complexVertexOpen_iff, P.complexOrbitProj_realToComplexQuadric hP.out,
        P.realOrbitProj_canonicalSection hP.out]
      exact hx
    have hzw : Φ z ∈ complexVertexOpen Q hw :=
      (complexVertexOpen_preimage_eq P Q σ Φ hΦ hv hw rfl z).mp hzv
    rw [mem_complexVertexOpen_iff] at hzw
    rwa [orbitHomeomorphOfComplexDiffeo_apply]
  have hon : ContMDiffOn (𝓡c n) (𝓡c n) ∞ g_map φ.source := by
    rw [GeomHPolytope.contMDiffOn_quadraticPolytopeCorners_iff P Q hv hw le_rfl Subset.rfl hmaps]
    let D := sliceDiffeoOfComplex P Q σ Φ hΦ hv hw rfl
    let π := vertexActivePerm P Q σ Φ hΦ hv hw rfl
    let L_perm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ({ toFun := fun u ↦ WithLp.toLp 2 (fun t ↦ u (π.symm t))
         map_add' := fun u₁ u₂ ↦ by ext t; simp
         map_smul' := fun c u ↦ by ext t; simp } :
        (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap
    have hrad_top : ContDiffOn ℝ ∞ (radiusMap D.f) (nonnegSlice D.A) :=
      D.contDiffOn_radiusMap_top (contDiffOn_sliceDiffeoOfComplex_top P Q σ Φ hΦ hv hw rfl)
    have hchart_diff : ContDiffOn ℝ ∞
        (fun R_E : EuclideanSpace ℝ (Fin n) ↦
          L_perm (radiusMap D.f (EuclideanSpace.equiv (Fin n) ℝ R_E)))
        (φ.extend (𝓡c n) '' φ.source) := by
      refine L_perm.contDiff.comp_contDiffOn
        (hrad_top.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff.contDiffOn ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hxv : x.toCarrier ∈ P.vertexOpen v := by
        dsimp only [φ] at hx; rwa [P.quadraticVertexChart_source] at hx
      have hR_eq : EuclideanSpace.equiv (Fin n) ℝ (φ.extend (𝓡c n) x) =
          fun s ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1) := by
        ext s
        dsimp only [φ]
        rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
          modelWithCornersEuclideanQuadrant_apply]
        exact P.quadraticVertexChart_apply hP.out hv x s
      rw [hR_eq, sliceDiffeoOfComplex_A, mem_nonnegSlice_iff, mem_vertexComplexSlice_iff]
      refine ⟨fun _ ↦ Real.sqrt_nonneg _, fun j hj ↦ ?_⟩
      have hsq : (fun s ↦ ‖complexOfReal
          (fun s' ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s').1)) s‖ ^ 2) =
          fun s ↦ P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1 := by
        ext s
        rw [complexOfReal_apply, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (P.slack_nonneg_iff_mem_carrier.mpr x.toCarrier.2 _)]
      rw [hsq, P.vertexSlackExpr_slack]
      exact P.mem_vertexOpen_iff.mp hxv j hj
    refine hchart_diff.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_chart : x ∈ (P.quadraticVertexChart hP.out hv).source := hx
    have hxv : x.toCarrier ∈ P.vertexOpen v := by
      rwa [P.quadraticVertexChart_source] at hx_chart
    have hR_eq : EuclideanSpace.equiv (Fin n) ℝ (φ.extend (𝓡c n) x) =
        fun s ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1) := by
      ext s
      dsimp only [φ]
      rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        modelWithCornersEuclideanQuadrant_apply]
      exact P.quadraticVertexChart_apply hP.out hv x s
    simp only [Function.comp_apply]
    dsimp only [φ, ψ]
    rw [(P.quadraticVertexChart hP.out hv).extend_left_inv (I := 𝓡c n) hx_chart]
    ext t
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanQuadrant_apply, Q.quadraticVertexChart_apply]
    have hrhs : (L_perm (radiusMap D.f
        (EuclideanSpace.equiv (Fin n) ℝ ((P.quadraticVertexChart hP.out hv).extend (𝓡c n) x)))) t =
        radiusMap D.f (fun s ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1))
          (π.symm t) := by
      change (L_perm (radiusMap D.f (EuclideanSpace.equiv (Fin n) ℝ (φ.extend (𝓡c n) x)))) t = _
      rw [hR_eq]
      rfl
    rw [hrhs]
    change Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier).1
        (Q.vertexActiveEquiv hw t).1) =
      radiusMap D.f (fun s ↦ Real.sqrt (P.slack x.toCarrier.1 (P.vertexActiveEquiv hv s).1))
        (π.symm t)
    rw [radiusMap_sliceDiffeoOfComplex_canonicalSection P Q σ Φ hΦ hv hw rfl hxv (π.symm t),
      vertexActivePerm_symm_apply]
  exact hon.contMDiffAt (φ.open_source.mem_nhds hx₀_src)

/-- Full $C^\infty$ diffeomorphism between `P.QuadraticPolytopeCorners` and
`Q.QuadraticPolytopeCorners` induced by a weakly torus-equivariant $C^\infty$ diffeomorphism
`Φ : 𝒵_P ≃ₘ 𝒵_Q`. -/
def quadraticCornersSmoothDiffeomorphOfComplex
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    P.QuadraticPolytopeCorners ≃ₘ^∞⟮𝓡c n, 𝓡c n⟯ Q.QuadraticPolytopeCorners where
  toFun x := ⟨orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier⟩
  invFun y :=
    ⟨orbitHomeomorphOfComplexDiffeo Q P σ.symm Φ.symm
      (symm_smul_of_equivariant P Q σ Φ hΦ) y.toCarrier⟩
  left_inv x := QuadraticPolytopeCorners.ext <| by
    dsimp only
    rw [orbitHomeomorphOfComplexDiffeo_apply,
      ← orbitHomeomorphOfComplexDiffeo_symm_apply P Q σ Φ hΦ]
    exact Homeomorph.symm_apply_apply _ x.toCarrier
  right_inv y := QuadraticPolytopeCorners.ext <| by
    dsimp only
    rw [orbitHomeomorphOfComplexDiffeo_apply Q P σ.symm Φ.symm,
      ← orbitHomeomorphOfComplexDiffeo_symm_apply P Q σ Φ hΦ]
    exact Homeomorph.apply_symm_apply _ y.toCarrier
  contMDiff_toFun := contMDiff_quadraticCornersMap_top P Q σ Φ hΦ
  contMDiff_invFun :=
    contMDiff_quadraticCornersMap_top Q P σ.symm Φ.symm (symm_smul_of_equivariant P Q σ Φ hΦ)

@[simp]
theorem quadraticCornersSmoothDiffeomorphOfComplex_toCarrier
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (x : P.QuadraticPolytopeCorners) :
    (quadraticCornersSmoothDiffeomorphOfComplex P Q σ Φ hΦ x).toCarrier =
      orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier := by
  rfl

/-- `quadraticCornersSmoothDiffeomorphOfComplex` preserves active facets under `σ`. -/
theorem quadraticCornersSmoothDiffeomorphOfComplex_activeFacets
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (x : P.QuadraticPolytopeCorners) :
    Q.activeFacets (quadraticCornersSmoothDiffeomorphOfComplex P Q σ Φ hΦ x).toCarrier.1 =
      (P.activeFacets x.toCarrier.1).map σ.toEmbedding := by
  rw [quadraticCornersSmoothDiffeomorphOfComplex_toCarrier]
  exact activeFacets_orbitHomeomorph P Q σ Φ hΦ x.toCarrier

end SmoothQuadraticCorners

section RealMomentAngleFromComplex

universe u v
variable {F₁ : Type u} {F₂ : Type v}

/-- Topological group isomorphism `(F₁ → ℤˣ) ≃ₜ* (F₂ → ℤˣ)` induced by a facet bijection
`σ : F₁ ≃ F₂`, acting by `ε ↦ fun j ↦ ε (σ.symm j)`. -/
def signPermContinuousMulEquiv (σ : F₁ ≃ F₂) : (F₁ → ℤˣ) ≃ₜ* (F₂ → ℤˣ) where
  toFun ε j := ε (σ.symm j)
  invFun η i := η (σ i)
  left_inv ε := by ext i; simp
  right_inv η := by ext j; simp
  map_mul' _ _ := by ext j; rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_apply (σ.symm j)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ i)

@[simp]
theorem signPermContinuousMulEquiv_apply (σ : F₁ ≃ F₂) (ε : F₁ → ℤˣ) (j : F₂) :
    signPermContinuousMulEquiv σ ε j = ε (σ.symm j) := by rfl

@[simp]
theorem signPermContinuousMulEquiv_symm_apply (σ : F₁ ≃ F₂) (η : F₂ → ℤˣ) (i : F₁) :
    (signPermContinuousMulEquiv σ).symm η i = η (σ i) := by rfl

section RealMapConstruction

variable [Fintype F₁] [Fintype F₂] {n : ℕ}
variable (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
variable [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
variable (σ : F₁ ≃ F₂)
variable (Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
  Q.QuadricComplexMomentAngle)

private lemma realRawMap_mem
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (u : P.QuadricRealMomentAngle) :
    (fun j : F₂ ↦ Real.sign ((u : F₁ → ℝ) (σ.symm j)) *
      Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ
        (P.realOrbitProj hP.out u)).1 j)) ∈ Q.quadricRealMomentAngleSet := by
  let x := P.realOrbitProj hP.out u
  let y := orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x
  refine Q.mem_quadricRealMomentAngleSet_iff.mpr ⟨y.1, y.2, fun j ↦ ?_⟩
  rcases lt_trichotomy ((u : F₁ → ℝ) (σ.symm j)) 0 with hneg | hz | hpos
  · rw [Real.sign_of_neg hneg, mul_pow, neg_one_sq, one_mul,
      Real.sq_sqrt (Q.slack_nonneg_iff_mem_carrier.mpr y.2 j)]
  · have hslP : P.slack x.1 (σ.symm j) = 0 := by
      rw [P.slack_realOrbitProj hP.out u (σ.symm j), hz, sq, mul_zero]
    have hslQ : Q.slack y.1 j = 0 := by
      have h := (slack_eq_zero_iff_orbitHomeomorph P Q σ Φ hΦ x (σ.symm j)).mp hslP
      simpa [y] using h
    rw [hz, hslQ]; simp
  · rw [Real.sign_of_pos hpos, one_mul,
      Real.sq_sqrt (Q.slack_nonneg_iff_mem_carrier.mpr y.2 j)]

/-- Induced $(\mathbb{Z}^\times)$-equivariant map $\widehat{f} \colon \mathbb{R}\mathcal{Z}_P \to
\mathbb{R}\mathcal{Z}_Q$ defined coordinatewise by
`j ↦ sign(u_{σ⁻¹ j}) * √(slack_Q (g_P (π_P u)) j)`. -/
def realMapOfComplexDiffeo
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (u : P.QuadricRealMomentAngle) : Q.QuadricRealMomentAngle :=
  ⟨fun j ↦ Real.sign ((u : F₁ → ℝ) (σ.symm j)) *
    Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ
      (P.realOrbitProj hP.out u)).1 j),
    realRawMap_mem P Q σ Φ hΦ u⟩

@[simp]
theorem realMapOfComplexDiffeo_val
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (u : P.QuadricRealMomentAngle) (j : F₂) :
    (realMapOfComplexDiffeo P Q σ Φ hΦ u : F₂ → ℝ) j =
      Real.sign ((u : F₁ → ℝ) (σ.symm j)) *
        Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ
          (P.realOrbitProj hP.out u)).1 j) := by
  rfl

/-- Orbit projection of `realMapOfComplexDiffeo` commutes with `orbitHomeomorphOfComplexDiffeo`. -/
theorem realOrbitProj_realMapOfComplexDiffeo
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (u : P.QuadricRealMomentAngle) :
    Q.realOrbitProj hQ.out (realMapOfComplexDiffeo P Q σ Φ hΦ u) =
      orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ (P.realOrbitProj hP.out u) := by
  let x := P.realOrbitProj hP.out u
  let y := orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x
  apply Subtype.ext
  refine Q.injective_slack hQ.out (funext fun j ↦ ?_)
  rw [Q.slack_realOrbitProj hQ.out, realMapOfComplexDiffeo_val]
  rcases lt_trichotomy ((u : F₁ → ℝ) (σ.symm j)) 0 with hneg | hz | hpos
  · rw [Real.sign_of_neg hneg, mul_pow, neg_one_sq, one_mul,
      Real.sq_sqrt (Q.slack_nonneg_iff_mem_carrier.mpr y.2 j)]
  · have hslP : P.slack x.1 (σ.symm j) = 0 := by
      rw [P.slack_realOrbitProj hP.out u (σ.symm j), hz, sq, mul_zero]
    have hslQ : Q.slack y.1 j = 0 := by
      have h := (slack_eq_zero_iff_orbitHomeomorph P Q σ Φ hΦ x (σ.symm j)).mp hslP
      simpa [y] using h
    rw [hz, hslQ]; simp
  · rw [Real.sign_of_pos hpos, one_mul,
      Real.sq_sqrt (Q.slack_nonneg_iff_mem_carrier.mpr y.2 j)]

/-- Equivariance of `realMapOfComplexDiffeo` with respect to `(F₁ → ℤˣ)` and `(F₂ → ℤˣ)`. -/
theorem realMapOfComplexDiffeo_smul
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (ε : F₁ → ℤˣ) (u : P.QuadricRealMomentAngle) :
    realMapOfComplexDiffeo P Q σ Φ hΦ (ε • u) =
      (fun j ↦ ε (σ.symm j)) • realMapOfComplexDiffeo P Q σ Φ hΦ u := by
  ext j
  rw [realMapOfComplexDiffeo_val, Q.smul_quadricReal_val, realMapOfComplexDiffeo_val,
    P.realOrbitProj_smul hP.out, P.smul_quadricReal_val]
  rcases Int.units_eq_one_or (ε (σ.symm j)) with h1 | hm1
  · simp [h1]
  · simp [hm1, Real.sign_neg, neg_mul]

/-- Two-sided inverse identity for `realMapOfComplexDiffeo`. -/
theorem realMapOfComplexDiffeo_left_inv
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (u : P.QuadricRealMomentAngle) :
    realMapOfComplexDiffeo Q P σ.symm Φ.symm (symm_smul_of_equivariant P Q σ Φ hΦ)
        (realMapOfComplexDiffeo P Q σ Φ hΦ u) = u := by
  let x := P.realOrbitProj hP.out u
  let y := orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x
  have horb_inv : orbitHomeomorphOfComplexDiffeo Q P σ.symm Φ.symm
      (symm_smul_of_equivariant P Q σ Φ hΦ) y = x := by
    rw [orbitHomeomorphOfComplexDiffeo_apply,
      ← orbitHomeomorphOfComplexDiffeo_symm_apply P Q σ Φ hΦ]
    exact Homeomorph.symm_apply_apply _ x
  ext i
  rw [realMapOfComplexDiffeo_val, realOrbitProj_realMapOfComplexDiffeo P Q σ Φ hΦ u,
    horb_inv, Equiv.symm_symm_apply, realMapOfComplexDiffeo_val, Equiv.symm_apply_apply]
  have habs_i : Real.sqrt (P.slack x.1 i) = |(u : F₁ → ℝ) i| := by
    rw [P.slack_realOrbitProj hP.out u i, Real.sqrt_sq_eq_abs]
  rw [habs_i]
  by_cases hui : (u : F₁ → ℝ) i = 0
  · simp [hui]
  · have hslP_ne : P.slack x.1 i ≠ 0 := by
      rw [P.slack_realOrbitProj hP.out u i]
      exact pow_ne_zero 2 hui
    have hslQ_ne : Q.slack y.1 (σ i) ≠ 0 :=
      (slack_eq_zero_iff_orbitHomeomorph P Q σ Φ hΦ x i).not.mp hslP_ne
    have hslQ_pos : 0 < Q.slack y.1 (σ i) :=
      lt_of_le_of_ne (Q.slack_nonneg_iff_mem_carrier.mpr y.2 (σ i)) (Ne.symm hslQ_ne)
    have hsq_pos : 0 < Real.sqrt (Q.slack y.1 (σ i)) := Real.sqrt_pos.mpr hslQ_pos
    have hsign : Real.sign (Real.sign ((u : F₁ → ℝ) i) * Real.sqrt (Q.slack y.1 (σ i))) =
        Real.sign ((u : F₁ → ℝ) i) := by
      rcases lt_or_gt_of_ne hui with hneg | hpos
      · rw [Real.sign_of_neg hneg, neg_one_mul, Real.sign_neg, Real.sign_of_pos hsq_pos]
      · rw [Real.sign_of_pos hpos, one_mul, Real.sign_of_pos hsq_pos]
    rw [hsign, sign_mul_abs_eq_self]

private lemma contMDiff_realMapOfComplexDiffeo_top
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (realMapOfComplexDiffeo P Q σ Φ hΦ) := by
  intro u₀
  let x₀ := P.realOrbitProj hP.out u₀
  obtain ⟨v, hv, hx₀v⟩ := exists_vertex_mem_vertexOpen hP.out x₀
  let w := (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1
  have hw : w ∈ Q.vertices := orbitHomeomorph_vertex_mem P Q σ Φ hΦ hv
  let ε : F₁ → ℤˣ := fun i ↦ if 0 < (u₀ : F₁ → ℝ) i then 1 else -1
  let η : F₂ → ℤˣ := fun j ↦ ε (σ.symm j)
  have hu₀_open : u₀ ∈ realSignedChartSet P hv ε := by
    rw [mem_realSignedChartSet_iff]
    refine ⟨(mem_realVertexOpen_iff hv).mpr hx₀v, fun i hi ↦ ?_⟩
    have hsl_pos : 0 < P.slack x₀.1 i := P.mem_vertexOpen_iff.mp hx₀v i hi
    rw [P.slack_realOrbitProj hP.out u₀ i] at hsl_pos
    have hne : (u₀ : F₁ → ℝ) i ≠ 0 := fun h0 ↦ by rw [h0] at hsl_pos; norm_num at hsl_pos
    dsimp only [ε]
    split_ifs with hp
    · simp [Real.sign_of_pos hp]
    · simp [Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp hp) hne)]
  let u₀_op : realSignedChartOpens P hv ε :=
    ⟨u₀, (mem_realSignedChartOpens_iff hv ε).mpr hu₀_open⟩
  let D := sliceDiffeoOfComplex P Q σ Φ hΦ hv hw rfl
  let π := vertexActivePerm P Q σ Φ hΦ hv hw rfl
  have hrealSlice_A : realSlice D.A = vertexRealSlice P hP.out hv := by
    ext y
    rw [mem_realSlice_iff, sliceDiffeoOfComplex_A, mem_vertexComplexSlice_iff,
      mem_vertexRealSlice_iff]
    refine forall₂_congr fun j _ ↦ ?_
    have hsq : (fun s ↦ ‖complexOfReal y s‖ ^ 2) = fun s ↦ (y s) ^ 2 := by
      ext s; rw [complexOfReal_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsq]
  have hmaps_slice : ∀ y : vertexRealSliceOpens P hP.out hv,
      (fun t ↦ signedRadiusMap D.f y.1 (π.symm t)) ∈ vertexRealSlice Q hQ.out hw := by
    intro y
    have hy_mem : y.1 ∈ realSlice D.A := by
      rw [hrealSlice_A]; exact (mem_vertexRealSliceOpens_iff hP.out hv).mp y.2
    have himg : signedRadiusMap D.f y.1 ∈ realSlice D.B := D.signedRadiusMap_mapsTo hy_mem
    rw [mem_realSlice_iff, sliceDiffeoOfComplex_B, mem_alignedSliceTarget_iff] at himg
    have hw_cslice : (fun t ↦ complexOfReal (signedRadiusMap D.f y.1) (π.symm t)) ∈
        vertexComplexSlice Q hQ.out hw := himg
    rw [mem_vertexComplexSlice_iff] at hw_cslice
    rw [mem_vertexRealSlice_iff]
    intro j hj
    have hsq : (fun t ↦ (signedRadiusMap D.f y.1 (π.symm t)) ^ 2) =
        fun t ↦ ‖complexOfReal (signedRadiusMap D.f y.1) (π.symm t)‖ ^ 2 := by
      ext t; rw [complexOfReal_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsq]
    exact hw_cslice j hj
  let sliceRealMap : vertexRealSliceOpens P hP.out hv → vertexRealSliceOpens Q hQ.out hw :=
    fun y ↦ ⟨fun t ↦ signedRadiusMap D.f y.1 (π.symm t),
      (mem_vertexRealSliceOpens_iff hQ.out hw).mpr (hmaps_slice y)⟩
  have hslice_mdiff : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ sliceRealMap := by
    rw [← ContMDiff.subtypeVal_comp_iff (vertexRealSliceOpens Q hQ.out hw)]
    let L_perm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ({ toFun := fun z t ↦ z (π.symm t)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearMap
    have htop := D.contDiffOn_signedRadiusMap_top
      (contDiffOn_sliceDiffeoOfComplex_top P Q σ Φ hΦ hv hw rfl)
    intro y₀
    have hy₀_A : y₀.1 ∈ realSlice D.A := by
      rw [hrealSlice_A]; exact (mem_vertexRealSliceOpens_iff hP.out hv).mp y₀.2
    have hat_raw : ContDiffAt ℝ ∞ (fun z : Fin n → ℝ ↦ L_perm (signedRadiusMap D.f z)) y₀.1 :=
      L_perm.contDiff.contDiffAt.comp y₀.1
        (htop.contDiffAt ((isOpen_realSlice D.isOpen_A).mem_nhds hy₀_A))
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hat_raw)
  let chartComp : realSignedChartOpens P hv ε → Q.QuadricRealMomentAngle :=
    fun u_op ↦ ((realSignedChart_diffeomorph Q hw η).symm
      (sliceRealMap (realSignedChart_diffeomorph P hv ε u_op))).1
  have hchartComp_mdiff : ContMDiff (𝓡 n) (𝓡 n) ∞ chartComp :=
    contMDiff_subtype_val.comp ((realSignedChart_diffeomorph Q hw η).symm.contMDiff.comp
      (hslice_mdiff.comp (realSignedChart_diffeomorph P hv ε).contMDiff))
  have heq_chart : ∀ u_op : realSignedChartOpens P hv ε,
      realMapOfComplexDiffeo P Q σ Φ hΦ u_op.1 = chartComp u_op := by
    intro u_op
    have hu_mem := (mem_realSignedChartOpens_iff hv ε).mp u_op.2
    rw [mem_realSignedChartSet_iff] at hu_mem
    have hxu_v : P.realOrbitProj hP.out u_op.1 ∈ P.vertexOpen v :=
      (mem_realVertexOpen_iff hv).mp hu_mem.1
    have hmap_in_w : realMapOfComplexDiffeo P Q σ Φ hΦ u_op.1 ∈ realSignedChartSet Q hw η := by
      rw [mem_realSignedChartSet_iff]
      refine ⟨?_, fun j hjw ↦ ?_⟩
      · rw [mem_realVertexOpen_iff, realOrbitProj_realMapOfComplexDiffeo P Q σ Φ hΦ u_op.1]
        let z := P.realToComplexQuadric (P.canonicalSection (P.realOrbitProj hP.out u_op.1))
        have hzv : z ∈ complexVertexOpen P hv := by
          rw [mem_complexVertexOpen_iff, P.complexOrbitProj_realToComplexQuadric hP.out,
            P.realOrbitProj_canonicalSection hP.out]
          exact hxu_v
        have hzw := (complexVertexOpen_preimage_eq P Q σ Φ hΦ hv hw rfl z).mp hzv
        rw [mem_complexVertexOpen_iff] at hzw
        rwa [orbitHomeomorphOfComplexDiffeo_apply]
      · have hjv : σ.symm j ∉ P.activeFacets v := by
          intro hmem
          apply hjw
          change j ∈ Q.activeFacets
            (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ ⟨v, (mem_vertices_iff.mp hv).1⟩).1
          rw [activeFacets_orbitHomeomorph P Q σ Φ hΦ, Finset.mem_map]
          exact ⟨σ.symm j, hmem, σ.apply_symm_apply j⟩
        have hy_w : orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ (P.realOrbitProj hP.out u_op.1) ∈
            Q.vertexOpen w := by
          let z := P.realToComplexQuadric (P.canonicalSection (P.realOrbitProj hP.out u_op.1))
          have hzv : z ∈ complexVertexOpen P hv := by
            rw [mem_complexVertexOpen_iff, P.complexOrbitProj_realToComplexQuadric hP.out,
              P.realOrbitProj_canonicalSection hP.out]
            exact hxu_v
          have hzw := (complexVertexOpen_preimage_eq P Q σ Φ hΦ hv hw rfl z).mp hzv
          rw [mem_complexVertexOpen_iff] at hzw
          rwa [orbitHomeomorphOfComplexDiffeo_apply]
        have hsq_pos : 0 < Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ
            (P.realOrbitProj hP.out u_op.1)).1 j) :=
          Real.sqrt_pos.mpr (Q.mem_vertexOpen_iff.mp hy_w j hjw)
        rw [realMapOfComplexDiffeo_val, hu_mem.2 (σ.symm j) hjv]
        rcases Int.units_eq_one_or (ε (σ.symm j)) with h1 | hm1
        · dsimp only [η]
          rw [h1, Units.val_one, Int.cast_one, one_mul, Real.sign_of_pos hsq_pos]
        · dsimp only [η]
          rw [hm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
            Real.sign_neg, Real.sign_of_pos hsq_pos]
    let w_op : realSignedChartOpens Q hw η :=
      ⟨realMapOfComplexDiffeo P Q σ Φ hΦ u_op.1,
        (mem_realSignedChartOpens_iff hw η).mpr hmap_in_w⟩
    have hchart_eq : realSignedChart_diffeomorph Q hw η w_op =
        sliceRealMap (realSignedChart_diffeomorph P hv ε u_op) := by
      apply Subtype.ext; ext t
      rw [realSignedChart_diffeomorph_apply]
      change (realMapOfComplexDiffeo P Q σ Φ hΦ u_op.1 : F₂ → ℝ) (Q.vertexActiveEquiv hw t).1 =
        signedRadiusMap D.f ((realSignedChart_diffeomorph P hv ε u_op :
          vertexRealSliceOpens P hP.out hv) : Fin n → ℝ) (π.symm t)
      have habs_eq : (fun s ↦ |((realSignedChart_diffeomorph P hv ε u_op :
          vertexRealSliceOpens P hP.out hv) : Fin n → ℝ) s|) =
          fun s ↦ Real.sqrt (P.slack (P.realOrbitProj hP.out u_op.1).1
            (P.vertexActiveEquiv hv s).1) := by
        ext s
        rw [realSignedChart_diffeomorph_apply, P.slack_realOrbitProj hP.out u_op.1,
          Real.sqrt_sq_eq_abs]
      rw [signedRadiusMap_apply, realSignedChart_diffeomorph_apply, habs_eq,
        radiusMap_sliceDiffeoOfComplex_canonicalSection P Q σ Φ hΦ hv hw rfl hxu_v (π.symm t),
        vertexActivePerm_symm_apply, realMapOfComplexDiffeo_val,
        ← vertexActivePerm_symm_apply P Q σ Φ hΦ hv hw rfl t, Equiv.symm_apply_apply]
    exact congrArg Subtype.val
      ((realSignedChart_diffeomorph Q hw η).eq_symm_apply.mpr hchart_eq)
  have hat_sub : ContMDiffAt (𝓡 n) (𝓡 n) ∞
      (fun u_op : realSignedChartOpens P hv ε ↦ realMapOfComplexDiffeo P Q σ Φ hΦ u_op.1) u₀_op :=
    (hchartComp_mdiff.contMDiffAt (x := u₀_op)).congr_of_eventuallyEq
      (Eventually.of_forall heq_chart)
  exact contMDiffAt_subtype_iff.mp hat_sub

/-- Full $C^\infty$ $(\mathbb{Z}^\times)$-equivariant diffeomorphism
$\widehat{f} \colon \mathbb{R}\mathcal{Z}_P \simeq_{\mathrm{diff}}^\infty \mathbb{R}\mathcal{Z}_Q$
induced by a weakly torus-equivariant diffeomorphism `Φ : 𝒵_P ≃ₘ 𝒵_Q`. -/
def realMomentAngleSmoothDiffeomorphOfComplex
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    P.QuadricRealMomentAngle ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Q.QuadricRealMomentAngle where
  toFun := realMapOfComplexDiffeo P Q σ Φ hΦ
  invFun := realMapOfComplexDiffeo Q P σ.symm Φ.symm (symm_smul_of_equivariant P Q σ Φ hΦ)
  left_inv := realMapOfComplexDiffeo_left_inv P Q σ Φ hΦ
  right_inv :=
    realMapOfComplexDiffeo_left_inv Q P σ.symm Φ.symm (symm_smul_of_equivariant P Q σ Φ hΦ)
  contMDiff_toFun := contMDiff_realMapOfComplexDiffeo_top P Q σ Φ hΦ
  contMDiff_invFun :=
    contMDiff_realMapOfComplexDiffeo_top Q P σ.symm Φ.symm (symm_smul_of_equivariant P Q σ Φ hΦ)

@[simp]
theorem realMomentAngleSmoothDiffeomorphOfComplex_apply
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z)
    (u : P.QuadricRealMomentAngle) :
    realMomentAngleSmoothDiffeomorphOfComplex P Q σ Φ hΦ u =
      realMapOfComplexDiffeo P Q σ Φ hΦ u := by
  rfl

/-- $C^1$ diffeomorphism specialization of `realMomentAngleSmoothDiffeomorphOfComplex`. -/
def realMomentAngleC1DiffeomorphOfComplex
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    P.QuadricRealMomentAngle ≃ₘ^1⟮𝓡 n, 𝓡 n⟯ Q.QuadricRealMomentAngle where
  toFun := realMapOfComplexDiffeo P Q σ Φ hΦ
  invFun := realMapOfComplexDiffeo Q P σ.symm Φ.symm (symm_smul_of_equivariant P Q σ Φ hΦ)
  left_inv := realMapOfComplexDiffeo_left_inv P Q σ Φ hΦ
  right_inv :=
    realMapOfComplexDiffeo_left_inv Q P σ.symm Φ.symm (symm_smul_of_equivariant P Q σ Φ hΦ)
  contMDiff_toFun := (contMDiff_realMapOfComplexDiffeo_top P Q σ Φ hΦ).of_le (by simp)
  contMDiff_invFun :=
    (contMDiff_realMapOfComplexDiffeo_top Q P σ.symm Φ.symm
      (symm_smul_of_equivariant P Q σ Φ hΦ)).of_le (by simp)

/-- Bundled weakly equivariant $C^\infty$ diffeomorphism between `P.QuadricRealMomentAngle` and
`Q.QuadricRealMomentAngle` induced by `Φ : 𝒵_P ≃ₘ 𝒵_Q`. -/
def realMomentAngleWeakEquivariantDiffeomorphOfComplex
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph
      (F₁ → ℤˣ) (F₂ → ℤˣ) (𝓡 n) (𝓡 n)
      P.QuadricRealMomentAngle Q.QuadricRealMomentAngle where
  toDiffeomorph := realMomentAngleSmoothDiffeomorphOfComplex P Q σ Φ hΦ
  groupEquiv := signPermContinuousMulEquiv σ
  map_smul' ε u := realMapOfComplexDiffeo_smul P Q σ Φ hΦ ε u

/-- Complete three-part statement from a weakly torus-equivariant diffeomorphism
`Φ : 𝒵_P ≃ₘ 𝒵_Q`: (1) polar form with global continuous real-valued phases `ψ` on `P.carrier`,
(2) stratum-preserving diffeomorphism between `P.QuadraticPolytopeCorners` and
`Q.QuadraticPolytopeCorners` with vanishing off-diagonal boundary partial derivatives, and
(3) `(F₁ → ℤˣ)`-equivariant diffeomorphism between `P.QuadricRealMomentAngle` and
`Q.QuadricRealMomentAngle`. -/
theorem equivariant_polar_and_real_diffeomorph_of_complex
    (hΦ : ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
      Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z) :
    (∃ ψ : P.carrier → F₁ → ℝ,
      Continuous ψ ∧
      ∀ (x : P.carrier) (φ : F₁ → ℝ) (f : F₁),
        ((Φ ((fun i ↦ Circle.exp (φ i)) • P.realToComplexQuadric (P.canonicalSection x)) :
            Q.QuadricComplexMomentAngle) : F₂ → ℂ) (σ f) =
          (Circle.exp (φ f) : ℂ) *
            (Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x).1 (σ f)) : ℂ) *
            Complex.exp ((ψ x f : ℂ) * Complex.I)) ∧
    (∃ g : P.QuadraticPolytopeCorners ≃ₘ^∞⟮𝓡c n, 𝓡c n⟯ Q.QuadraticPolytopeCorners,
      (∀ x : P.QuadraticPolytopeCorners,
        (g x).toCarrier = orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ x.toCarrier) ∧
      (∀ x : P.QuadraticPolytopeCorners,
        Q.activeFacets (g x).toCarrier.1 = (P.activeFacets x.toCarrier.1).map σ.toEmbedding)) ∧
    (∃ fHat : P.QuadricRealMomentAngle ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Q.QuadricRealMomentAngle,
      (∀ (ε : F₁ → ℤˣ) (u : P.QuadricRealMomentAngle),
        fHat (ε • u) = (fun j ↦ ε (σ.symm j)) • fHat u) ∧
      (∀ (u : P.QuadricRealMomentAngle) (j : F₂),
        (fHat u : F₂ → ℝ) j =
          Real.sign ((u : F₁ → ℝ) (σ.symm j)) *
            Real.sqrt (Q.slack (orbitHomeomorphOfComplexDiffeo P Q σ Φ hΦ
              (P.realOrbitProj hP.out u)).1 j))) :=
  ⟨exists_polar_form_of_complexDiffeo P Q σ Φ hΦ,
    ⟨quadraticCornersSmoothDiffeomorphOfComplex P Q σ Φ hΦ,
      quadraticCornersSmoothDiffeomorphOfComplex_toCarrier P Q σ Φ hΦ,
      quadraticCornersSmoothDiffeomorphOfComplex_activeFacets P Q σ Φ hΦ⟩,
    ⟨realMomentAngleSmoothDiffeomorphOfComplex P Q σ Φ hΦ,
      fun ε u ↦ by
        rw [realMomentAngleSmoothDiffeomorphOfComplex_apply,
          realMomentAngleSmoothDiffeomorphOfComplex_apply]
        exact realMapOfComplexDiffeo_smul P Q σ Φ hΦ ε u,
      fun u j ↦ by
        rw [realMomentAngleSmoothDiffeomorphOfComplex_apply, realMapOfComplexDiffeo_val]⟩⟩

end RealMapConstruction

end RealMomentAngleFromComplex

section MainTheoremAndCorollary

universe u v

/-- If two compact simple $H$-polytopes `P` and `Q` of dimension `n` have combinatorially
equivalent geometric facet nerves via `σ : F₁ ≃ F₂`, then their real moment-angle manifolds
`P.QuadricRealMomentAngle` and `Q.QuadricRealMomentAngle` are equivariantly $C^\infty$-
diffeomorphic. -/
theorem exists_equivariant_diffeomorph_quadricReal_of_geomNerve_equiv
    {F₁ : Type u} {F₂ : Type v} [Fintype F₁] [Fintype F₂] {n : ℕ}
    (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    (σ : F₁ ≃ F₂)
    (hnerve : ∀ s : Finset F₁, s ∈ P.geomNerve ↔ s.map σ.toEmbedding ∈ Q.geomNerve) :
    ∃ Ψ : P.QuadricRealMomentAngle ≃ₘ⟮𝓡 n, 𝓡 n⟯ Q.QuadricRealMomentAngle,
      ∀ (ε : F₁ → ℤˣ) (u : P.QuadricRealMomentAngle),
        Ψ (ε • u) = (fun j ↦ ε (σ.symm j)) • Ψ u := by
  obtain ⟨Φ, hΦ⟩ := PaperLib.GeomHPolytope.bosio_meersseman_equivariant_diffeomorph P Q σ hnerve
  refine ⟨realMomentAngleSmoothDiffeomorphOfComplex P Q σ Φ hΦ, fun ε u ↦ ?_⟩
  rw [realMomentAngleSmoothDiffeomorphOfComplex_apply,
    realMomentAngleSmoothDiffeomorphOfComplex_apply]
  exact realMapOfComplexDiffeo_smul P Q σ Φ hΦ ε u

/-- Bundled weakly equivariant $C^\infty$ diffeomorphism between `P.QuadricRealMomentAngle` and
`Q.QuadricRealMomentAngle` for compact simple $H$-polytopes with isomorphic facet nerves. -/
theorem exists_weakEquivariantDiffeomorph_quadricReal_of_geomNerve_equiv
    {F₁ : Type u} {F₂ : Type v} [Fintype F₁] [Fintype F₂] {n : ℕ}
    (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    (σ : F₁ ≃ F₂)
    (hnerve : ∀ s : Finset F₁, s ∈ P.geomNerve ↔ s.map σ.toEmbedding ∈ Q.geomNerve) :
    Nonempty (PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph
      (F₁ → ℤˣ) (F₂ → ℤˣ) (𝓡 n) (𝓡 n)
      P.QuadricRealMomentAngle Q.QuadricRealMomentAngle) := by
  obtain ⟨Φ, hΦ⟩ := PaperLib.GeomHPolytope.bosio_meersseman_equivariant_diffeomorph P Q σ hnerve
  exact ⟨realMomentAngleWeakEquivariantDiffeomorphOfComplex P Q σ Φ hΦ⟩

/-- Combinatorially equivalent compact simple $H$-polytopes have weakly equivariantly $C^\infty$-
diffeomorphic real moment-angle manifolds. -/
theorem exists_weakEquivariantDiffeomorph_quadricReal_of_isCombEquiv
    {F₁ : Type u} {F₂ : Type v} [Fintype F₁] [Fintype F₂] {n : ℕ}
    (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    (hcomb : CombPolytope.IsCombEquiv
      (CombPolytope.mk n P.geomNerve) (CombPolytope.mk n Q.geomNerve)) :
    Nonempty (PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph
      (F₁ → ℤˣ) (F₂ → ℤˣ) (𝓡 n) (𝓡 n)
      P.QuadricRealMomentAngle Q.QuadricRealMomentAngle) := by
  obtain ⟨e⟩ := CombPolytope.isCombEquiv_iff.mp hcomb
  exact exists_weakEquivariantDiffeomorph_quadricReal_of_geomNerve_equiv P Q e.facetEquiv
    fun s ↦ e.map_mem_nerve_iff.symm

/-- Combinatorially equivalent compact simple $H$-polytopes are $C^\infty$-diffeomorphic as
manifolds with corners equipped with their linear smooth structures, preserving all face strata. -/
theorem exists_linearPolytopeCorners_diffeomorph_of_geomNerve_equiv
    {F₁ : Type u} {F₂ : Type v} [Fintype F₁] [Fintype F₂] {n : ℕ}
    (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    (σ : F₁ ≃ F₂)
    (hnerve : ∀ s : Finset F₁, s ∈ P.geomNerve ↔ s.map σ.toEmbedding ∈ Q.geomNerve) :
    ∃ Θ : P.LinearPolytopeCorners ≃ₘ^∞⟮𝓡c n, 𝓡c n⟯ Q.LinearPolytopeCorners,
      ∀ x : P.LinearPolytopeCorners,
        Q.activeFacets (Θ x).toCarrier.1 = (P.activeFacets x.toCarrier.1).map σ.toEmbedding := by
  obtain ⟨Φ, hΦ⟩ := PaperLib.GeomHPolytope.bosio_meersseman_equivariant_diffeomorph P Q σ hnerve
  let gQ := quadraticCornersSmoothDiffeomorphOfComplex P Q σ Φ hΦ
  let Θ : P.LinearPolytopeCorners ≃ₘ^∞⟮𝓡c n, 𝓡c n⟯ Q.LinearPolytopeCorners :=
    (linearToQuadraticDiffeomorph P).trans (gQ.trans (linearToQuadraticDiffeomorph Q).symm)
  refine ⟨Θ, fun x ↦ ?_⟩
  have hsymm_act : ∀ y : Q.QuadraticPolytopeCorners,
      Q.activeFacets ((linearToQuadraticDiffeomorph Q).symm y).toCarrier.1 =
        Q.activeFacets y.toCarrier.1 := fun y ↦ by
    have h := linearToQuadraticDiffeomorph_activeFacets Q ((linearToQuadraticDiffeomorph Q).symm y)
    rw [Diffeomorph.apply_symm_apply] at h
    exact h.symm
  change Q.activeFacets
    ((linearToQuadraticDiffeomorph Q).symm
      (gQ (linearToQuadraticDiffeomorph P x))).toCarrier.1 = _
  rw [hsymm_act, quadraticCornersSmoothDiffeomorphOfComplex_activeFacets,
    linearToQuadraticDiffeomorph_activeFacets]

/-- `CombPolytope.IsCombEquiv` formulation: combinatorially equivalent compact simple
$H$-polytopes have $C^\infty$-diffeomorphic linear manifold-with-corners structures. -/
theorem nonempty_linearPolytopeCorners_diffeomorph_of_isCombEquiv
    {F₁ : Type u} {F₂ : Type v} [Fintype F₁] [Fintype F₂] {n : ℕ}
    (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    (hcomb : CombPolytope.IsCombEquiv
      (CombPolytope.mk n P.geomNerve) (CombPolytope.mk n Q.geomNerve)) :
    Nonempty (P.LinearPolytopeCorners ≃ₘ^∞⟮𝓡c n, 𝓡c n⟯ Q.LinearPolytopeCorners) := by
  obtain ⟨e⟩ := CombPolytope.isCombEquiv_iff.mp hcomb
  obtain ⟨Θ, _⟩ := exists_linearPolytopeCorners_diffeomorph_of_geomNerve_equiv P Q e.facetEquiv
    fun s ↦ e.map_mem_nerve_iff.symm
  exact ⟨Θ⟩

end MainTheoremAndCorollary

section NonVacuityWitnesses

/-- Concrete joint non-vacuity witness on two distinct compact simple triangles in
$\mathbb{R}^2$ (`P = stdSimplex 2` and an anisotropically rescaled triangle `Q`) inhabiting all
hypotheses and conclusions of the equivariant smooth-structure theorems under standard Lean
axioms. -/
theorem witness_anisotropic_triangle_all_hypotheses :
    ∃ (P Q : GeomHPolytope (Fin 3) 2),
      P ≠ Q ∧
      P.IsCompactSimpleHPolytope ∧
      Q.IsCompactSimpleHPolytope ∧
      CombPolytope.IsCombEquiv
        (CombPolytope.mk 2 P.geomNerve) (CombPolytope.mk 2 Q.geomNerve) ∧
      (∀ [Fact P.IsCompactSimpleHPolytope] [Fact Q.IsCompactSimpleHPolytope],
        Nonempty (PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph
          (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) (𝓡 2) (𝓡 2)
          P.QuadricRealMomentAngle Q.QuadricRealMomentAngle) ∧
        Nonempty (P.LinearPolytopeCorners ≃ₘ^∞⟮𝓡c 2, 𝓡c 2⟯ Q.LinearPolytopeCorners)) := by
  let P : GeomHPolytope (Fin 3) 2 := GeomHPolytope.stdSimplex 2
  let lam : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ) + 2
  have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by dsimp only [lam]; positivity
  let Q : GeomHPolytope (Fin 3) 2 := P.rescale lam
  have hP_cs : P.IsCompactSimpleHPolytope :=
    GeomHPolytope.isCompactSimpleHPolytope_stdSimplex 2 (by decide)
  have hQ_cs : Q.IsCompactSimpleHPolytope := hP_cs.rescale hlam
  have hPQ_ne : P ≠ Q := by
    intro heq
    have hb2 : P.bound (Fin.last 2) = Q.bound (Fin.last 2) :=
      congrFun (congrArg GeomHPolytope.bound heq) (Fin.last 2)
    have hP2 : P.bound (Fin.last 2) = 1 := GeomHPolytope.stdSimplex_bound_last 2
    have hQ2 : Q.bound (Fin.last 2) = 4 := by
      rw [GeomHPolytope.rescale_bound, hP2]
      dsimp only [lam, Fin.last]
      norm_num
    linarith
  have hnerve_eq : Q.geomNerve = P.geomNerve := by
    ext s
    simp [Q, GeomHPolytope.mem_geomNerve_iff, GeomHPolytope.rescale_faceSet_eq hlam]
  have hcomb : CombPolytope.IsCombEquiv
      (CombPolytope.mk 2 P.geomNerve) (CombPolytope.mk 2 Q.geomNerve) := by
    rw [hnerve_eq]
    exact CombPolytope.isCombEquiv_iff.mpr ⟨CombPolytope.CombEquiv.refl _⟩
  refine ⟨P, Q, hPQ_ne, hP_cs, hQ_cs, hcomb,
    fun [Fact P.IsCompactSimpleHPolytope] [Fact Q.IsCompactSimpleHPolytope] ↦ ?_⟩
  obtain ⟨Φ₀, hΦ₀⟩ := PaperLib.GeomHPolytope.exists_equivariant_diffeomorph_rescale P lam hlam
  refine ⟨⟨realMomentAngleWeakEquivariantDiffeomorphOfComplex P Q (Equiv.refl (Fin 3)) Φ₀
      (fun t z ↦ hΦ₀ t z)⟩,
    ⟨(linearToQuadraticDiffeomorph P).trans
      ((quadraticCornersSmoothDiffeomorphOfComplex P Q (Equiv.refl (Fin 3)) Φ₀
        (fun t z ↦ hΦ₀ t z)).trans
        (linearToQuadraticDiffeomorph Q).symm)⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2503_00446
