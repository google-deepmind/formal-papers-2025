module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Cost-Free Personalization via Information-Geometric Projection
   in Bayesian Federated Learning", arXiv:2509.10132 (v2), https://arxiv.org/abs/2509.10132v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Papers.arxiv_2509_10132.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Analysis.Convex.Extrema
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
/-!
# Information-Geometric Projection–Barycenter Duality, Convex Divergences, and Asymptotics

Variational duality (`arXiv:2509.10132v2`) under standard Lean axioms: Lagrangian saddle-point and
KKT equivalence, extended-value `IsFirstArgConvex` projection–barycenter duality, convexity of
`f`-divergences and powered Wasserstein divergences, multiplier asymptotics, and errata witnesses.

## Source correspondence
* `main.tex:446-545` & `main.tex:239-251`: Sections 1–2; `main.tex:234-236, 257-259` &
  `README.md#formalization-notes`: Sections 3–5.
-/
public section
noncomputable section
namespace Papers.arxiv_2509_10132
open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Differentiable KKT and Lagrangian saddle-point equivalence on convex domains -/
section RealConvexKKT
/-- Identification of `realLocalSphere` with `TauCeti.ineqFeasibleSet` on `Unit`. -/
theorem realLocalSphere_eq_ineqFeasibleSet {E : Type*} (d : E → E → ℝ) (M : Set E) (p_k : E)
    (r_k : ℝ) : realLocalSphere d M p_k r_k =
      TauCeti.ineqFeasibleSet M (fun _ : Unit ↦ fun q ↦ d q p_k - r_k) := by
  ext q; simp [TauCeti.mem_ineqFeasibleSet_iff]
variable {E : Type*} {d : E → E → ℝ} {M : Set E} {p_g p_k pStar : E} {r_k lam : ℝ}
/-- Positive radius `0 < r_k` and `d p_k p_k = 0` at `p_k ∈ M` verify Slater's condition. -/
theorem hasSlaterCondition_realLocalSphere (hp_k : p_k ∈ M) (hd_kk : d p_k p_k = 0)
    (hr_k : 0 < r_k) : TauCeti.HasSlaterCondition M (fun _ : Unit ↦ fun q ↦ d q p_k - r_k) :=
  TauCeti.hasSlaterCondition_iff.mpr ⟨p_k, hp_k, fun _ ↦ by linarith⟩
/-- Equivalence between `IsLagrangianSaddleOn` and feasible complementary-slackness barycenters. -/
theorem isLagrangianSaddleOn_realLocalSphere_iff :
    TauCeti.IsLagrangianSaddleOn M (fun q ↦ d q p_g) (fun _ : Unit ↦ fun q ↦ d q p_k - r_k)
        pStar (fun _ ↦ lam) ↔ pStar ∈ realLocalSphere d M p_k r_k ∧ 0 ≤ lam ∧
      lam * (d pStar p_k - r_k) = 0 ∧
      IsRealTwoPointBarycenter d M p_g p_k (globalWeight lam) (localWeight lam) pStar := by
  rw [TauCeti.isLagrangianSaddleOn_iff_feasible_compl, ← realLocalSphere_eq_ineqFeasibleSet]
  simp only [forall_const, TauCeti.ineqLagrangian_def, Fintype.univ_punit, Finset.sum_singleton,
    mem_realLocalSphere_iff, isRealTwoPointBarycenter_iff, isMinOn_iff]
  have hw (x y : ℝ) :
      globalWeight lam * x + localWeight lam * y = globalWeight lam * (x + lam * y) := by
    simp only [globalWeight_apply, localWeight_apply, div_eq_inv_mul]; ring
  simp only [hw]
  refine ⟨fun ⟨hf, hl, hc, hm⟩ ↦ ⟨hf, hl, hc, hf.1, fun q hq ↦
      mul_le_mul_of_nonneg_left (by linarith [hm q hq]) (globalWeight_nonneg hl)⟩,
    fun ⟨hf, hl, hc, _, hb⟩ ↦ ⟨hf, hl, hc, fun q hq ↦ by
      linarith [(mul_le_mul_iff_right₀ (globalWeight_pos hl)).mp (hb q hq)]⟩⟩
/-- Strong duality (zero duality gap) at any Lagrangian saddle point `(pStar, fun _ ↦ lam)`. -/
theorem strongDuality_of_isLagrangianSaddleOn_realLocalSphere
    (hsad : TauCeti.IsLagrangianSaddleOn M (fun q ↦ d q p_g)
      (fun _ : Unit ↦ fun q ↦ d q p_k - r_k) pStar (fun _ ↦ lam)) :
    IsLeast ((fun q ↦ d q p_g) '' realLocalSphere d M p_k r_k) (d pStar p_g) ∧
      IsGreatest {v : ℝ | ∃ μ ≥ 0, ∀ q ∈ M, v ≤ d q p_g + μ * (d q p_k - r_k)} (d pStar p_g) := by
  have hmin := TauCeti.isMinOn_of_isLagrangianSaddleOn hsad
  rw [← realLocalSphere_eq_ineqFeasibleSet, isMinOn_iff] at hmin
  obtain ⟨hfeas, hlam, hcompl, _⟩ := isLagrangianSaddleOn_realLocalSphere_iff.mp hsad
  obtain ⟨hpM, hp_le⟩ := mem_realLocalSphere_iff.mp hfeas
  refine ⟨⟨⟨pStar, hfeas, rfl⟩, fun _ ⟨q, hq, heq⟩ ↦ heq ▸ hmin q hq⟩, ⟨⟨lam, hlam, fun q hq ↦ ?_⟩,
    fun _ ⟨_, hμ, hv⟩ ↦ by
      linarith [hv pStar hpM, mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hp_le)]⟩⟩
  have hq' := (TauCeti.isLagrangianSaddleOn_iff.mp hsad).2.2.2 q hq
  simp only [TauCeti.ineqLagrangian_def, Fintype.univ_punit, Finset.sum_singleton] at hq'; linarith
private lemma convexOn_sub_const [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ M f)
    (c : ℝ) : ConvexOn ℝ M (fun q ↦ f q - c) := ⟨hf.1, fun _ hx _ hy a b ha hb hab ↦ by
  have hxy := hf.2 hx hy ha hb hab; simp only [smul_eq_mul] at hxy ⊢
  linarith [show a * c + b * c = c by linear_combination c * hab]⟩
/-- Equivalence between `IsRealProjectionSolution` and a Lagrangian saddle point under `0 < r_k`. -/
theorem realProjection_iff_exists_lagrangianSaddle [AddCommGroup E] [Module ℝ E] (hM : Convex ℝ M)
    (hd_g : ConvexOn ℝ M (fun q ↦ d q p_g)) (hd_k : ConvexOn ℝ M (fun q ↦ d q p_k))
    (hp_k : p_k ∈ M) (hd_kk : d p_k p_k = 0) (hr_k : 0 < r_k) :
    IsRealProjectionSolution d M p_g p_k r_k pStar ↔ ∃ lam ≥ 0, TauCeti.IsLagrangianSaddleOn M
      (fun q ↦ d q p_g) (fun _ : Unit ↦ fun q ↦ d q p_k - r_k) pStar (fun _ ↦ lam) := by
  rw [isRealProjectionSolution_iff, realLocalSphere_eq_ineqFeasibleSet]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, fun ⟨_, _, hsad⟩ ↦
    ⟨(TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad).1,
      TauCeti.isMinOn_of_isLagrangianSaddleOn hsad⟩⟩
  obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition hM hd_g
    (fun _ ↦ convexOn_sub_const hd_k r_k) (hasSlaterCondition_realLocalSphere hp_k hd_kk hr_k)
    hfeas hmin
  exact ⟨lamBar (), (TauCeti.isLagrangianSaddleOn_iff.mp hsad).2.1 (),
    (show (fun _ : Unit ↦ lamBar ()) = lamBar from funext fun u ↦ by cases u; rfl).symm ▸ hsad⟩
/-- Every real projection solution on convex `M` with `0 < r_k` is a two-point barycenter. -/
theorem realProjection_imp_realTwoPointBarycenter [AddCommGroup E] [Module ℝ E] (hM : Convex ℝ M)
    (hd_g : ConvexOn ℝ M (fun q ↦ d q p_g)) (hd_k : ConvexOn ℝ M (fun q ↦ d q p_k))
    (hp_k : p_k ∈ M) (hd_kk : d p_k p_k = 0) (hr_k : 0 < r_k)
    (hproj : IsRealProjectionSolution d M p_g p_k r_k pStar) :
    ∃ lam ≥ 0, lam * (d pStar p_k - r_k) = 0 ∧
      IsRealTwoPointBarycenter d M p_g p_k (globalWeight lam) (localWeight lam) pStar :=
  let ⟨lam, _, hsad⟩ :=
    (realProjection_iff_exists_lagrangianSaddle hM hd_g hd_k hp_k hd_kk hr_k).mp hproj
  ⟨lam, (isLagrangianSaddleOn_realLocalSphere_iff.mp hsad).2⟩
/-- Differentiable KKT characterization of `IsRealProjectionSolution` on convex `M` at `0 < r_k`. -/
theorem realProjection_iff_exists_isKKTPairOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f_g' f_k' : StrongDual ℝ E} (hM : Convex ℝ M) (hd_g : ConvexOn ℝ M (fun q ↦ d q p_g))
    (hd_k : ConvexOn ℝ M (fun q ↦ d q p_k))
    (hf_g' : HasFDerivWithinAt (fun q ↦ d q p_g) f_g' M pStar)
    (hf_k' : HasFDerivWithinAt (fun q ↦ d q p_k) f_k' M pStar)
    (hp_k : p_k ∈ M) (hd_kk : d p_k p_k = 0) (hr_k : 0 < r_k) :
    IsRealProjectionSolution d M p_g p_k r_k pStar ↔ ∃ lam ≥ 0, TauCeti.IsKKTPairOn M
      (fun q ↦ d q p_g) (fun _ : Unit ↦ fun q ↦ d q p_k - r_k) f_g' (fun _ ↦ f_k') pStar
      (fun _ ↦ lam) := by
  rw [realProjection_iff_exists_lagrangianSaddle hM hd_g hd_k hp_k hd_kk hr_k]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    TauCeti.isLagrangianSaddleOn_iff_isKKTPairOn hM hd_g (fun _ ↦ convexOn_sub_const hd_k r_k)
      hf_g' (fun _ ↦ by simpa using hf_k'.sub_const r_k)
/-- Normalization of Fréchet stationarity by `1 + lam` for `0 ≤ lam`. -/
theorem stationarity_iff_weighted_stationarity [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f_g' f_k' : StrongDual ℝ E} (hlam : 0 ≤ lam) :
    f_g' + lam • f_k' = 0 ↔ globalWeight lam • f_g' + localWeight lam • f_k' = 0 := by
  have hpos : lam + 1 ≠ 0 := by linarith
  refine ⟨fun h ↦ by simpa [smul_add, smul_smul, globalWeight_apply, localWeight_apply,
    div_eq_inv_mul] using congrArg (fun L : StrongDual ℝ E ↦ globalWeight lam • L) h, fun h ↦ ?_⟩
  simpa [smul_add, smul_smul, globalWeight_apply, localWeight_apply, mul_inv_cancel₀ hpos,
    mul_div_cancel₀ _ hpos] using congrArg (fun L : StrongDual ℝ E ↦ (lam + 1) • L) h
private lemma forall_sub_nonneg_iff_eq_zero_of_mem_nhds [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hM_nhds : M ∈ 𝓝 pStar) (L : StrongDual ℝ E) : (∀ x ∈ M, 0 ≤ L (x - pStar)) ↔ L = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h x _ ↦ by simp [h]⟩
  simp only [zero_apply]; have hcont : Continuous (fun t : ℝ ↦ pStar + t • v) := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hM_nhds))
  have ht : 0 < δ / 2 := half_pos hδ
  have hpm (t : ℝ) (ht' : |t| < δ) : 0 ≤ t * L v := by
    simpa [add_sub_cancel_left, smul_eq_mul] using
      h (pStar + t • v) (hball (by simpa [Real.dist_eq] using ht'))
  nlinarith [ht, hpm (δ / 2) (by rw [abs_of_pos ht]; exact half_lt_self hδ),
    hpm (-(δ / 2)) (by rw [abs_neg, abs_of_pos ht]; exact half_lt_self hδ)]
/-- Interior equivalence between weighted Fréchet stationarity and `IsRealTwoPointBarycenter`. -/
theorem weighted_stationarity_iff_isRealTwoPointBarycenter [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f_g' f_k' : StrongDual ℝ E} (hM : Convex ℝ M) (hd_g : ConvexOn ℝ M (fun q ↦ d q p_g))
    (hd_k : ConvexOn ℝ M (fun q ↦ d q p_k)) (hM_nhds : M ∈ 𝓝 pStar)
    (hf_g' : HasFDerivAt (fun q ↦ d q p_g) f_g' pStar)
    (hf_k' : HasFDerivAt (fun q ↦ d q p_k) f_k' pStar) (hlam : 0 ≤ lam) :
    globalWeight lam • f_g' + localWeight lam • f_k' = 0 ↔
      IsRealTwoPointBarycenter d M p_g p_k (globalWeight lam) (localWeight lam) pStar := by
  have hpM : pStar ∈ M := mem_of_mem_nhds hM_nhds
  set B : E → ℝ := fun q ↦ globalWeight lam * d q p_g + localWeight lam * d q p_k
  set B' : StrongDual ℝ E := globalWeight lam • f_g' + localWeight lam • f_k'
  have hB_cvx : ConvexOn ℝ M B :=
    (hd_g.smul (globalWeight_nonneg hlam)).add (hd_k.smul (localWeight_nonneg hlam))
  have hB_fd : HasFDerivWithinAt B B' M pStar :=
    (hf_g'.hasFDerivWithinAt.const_smul (globalWeight lam)).add
      (hf_k'.hasFDerivWithinAt.const_smul (localWeight lam))
  rw [← forall_sub_nonneg_iff_eq_zero_of_mem_nhds hM_nhds B', isRealTwoPointBarycenter_iff,
    isMinOn_iff]
  refine ⟨fun h ↦ ⟨hpM, fun x hx ↦ ?_⟩, fun ⟨_, hmin⟩ x hx ↦ ?_⟩
  · linarith [hB_cvx.add_le_of_isLocalMinOn_sub hpM hB_fd
      (IsMinOn.isLocalMinOn (isMinOn_iff.mpr fun _ _ ↦ by simp)) x hx, h x hx]
  · have h0 := (convexOn_const (0 : ℝ) hM).add_le_of_isLocalMinOn_sub hpM hB_fd.neg
      (IsMinOn.isLocalMinOn (isMinOn_iff.mpr fun y hy ↦ by
        simp only [Pi.neg_apply, zero_sub, neg_neg]; exact hmin y hy)) x hx
    simp only [neg_apply] at h0; linarith
/-- Boundary activity `0 < lam ∧ d pStar p_k = r_k` when `r_k < d p_g p_k`. -/
theorem boundary_active_of_isLagrangianSaddleOn_realLocalSphere
    (hsad : TauCeti.IsLagrangianSaddleOn M (fun q ↦ d q p_g)
      (fun _ : Unit ↦ fun q ↦ d q p_k - r_k) pStar (fun _ ↦ lam))
    (hp_g : p_g ∈ M) (hd_gg : d p_g p_g = 0) (hident_g : ∀ q ∈ M, d q p_g = 0 → q = p_g)
    (hnn_g : ∀ q ∈ M, 0 ≤ d q p_g) (hr_lt : r_k < d p_g p_k) :
    0 < lam ∧ d pStar p_k = r_k := by
  obtain ⟨hfeas, hlam, hcompl, hbary⟩ := isLagrangianSaddleOn_realLocalSphere_iff.mp hsad
  obtain ⟨hpM, hp_le⟩ := mem_realLocalSphere_iff.mp hfeas
  have hpos : 0 < lam := lt_of_le_of_ne hlam fun h0 ↦ by
    subst h0; have hle := isMinOn_iff.mp (isRealTwoPointBarycenter_iff.mp hbary).2 p_g hp_g
    simp only [globalWeight_apply, localWeight_apply, zero_add, inv_one, one_mul, zero_div,
      zero_mul, add_zero, hd_gg] at hle
    linarith [hident_g pStar hpM (le_antisymm hle (hnn_g pStar hpM)) ▸ hp_le]
  exact ⟨hpos, by nlinarith⟩
end RealConvexKKT
/-! ### 2. General `IsFirstArgConvex` projection–barycenter theorem -/
private lemma ofReal_weighted_eq {lam : ℝ} (hlam : 0 ≤ lam) {x y : ℝ≥0∞} (hx : x ≠ ⊤)
    (hy : y ≠ ⊤) : ENNReal.ofReal (globalWeight lam * (x.toReal + lam * y.toReal)) =
      ENNReal.ofReal (globalWeight lam) * x + ENNReal.ofReal (localWeight lam) * y := by
  rw [show globalWeight lam * (x.toReal + lam * y.toReal) = globalWeight lam * x.toReal +
      localWeight lam * y.toReal by
      simp [globalWeight_apply, localWeight_apply, div_eq_inv_mul]; ring,
    ENNReal.ofReal_add (mul_nonneg (globalWeight_nonneg hlam) ENNReal.toReal_nonneg)
      (mul_nonneg (localWeight_nonneg hlam) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (globalWeight_nonneg hlam), ENNReal.ofReal_mul (localWeight_nonneg hlam),
    ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy]
private lemma weighted_le_iff_toReal {lam : ℝ} (hlam : 0 ≤ lam) {x y u v : ℝ≥0∞}
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
    ENNReal.ofReal (globalWeight lam) * x + ENNReal.ofReal (localWeight lam) * y ≤
        ENNReal.ofReal (globalWeight lam) * u + ENNReal.ofReal (localWeight lam) * v ↔
      x.toReal + lam * y.toReal ≤ u.toReal + lam * v.toReal := by
  rw [← ofReal_weighted_eq hlam hx hy, ← ofReal_weighted_eq hlam hu hv,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (globalWeight_nonneg hlam) (by positivity)),
    mul_le_mul_iff_right₀ (globalWeight_pos hlam)]
section ExtendedProjectionDuality
variable {α : Type*} {D : α → α → ℝ≥0∞} {M : Set α} {p_g p_k pStar : α} {r_k lam : ℝ}
/-- Forward projection-to-barycenter theorem for `IsFirstArgConvex D M` at `0 < r_k`. -/
theorem projection_imp_twoPointBarycenter [AddCommMonoid α] [Module ℝ≥0 α]
    (hconv : IsFirstArgConvex D M) (hp_g : p_g ∈ M) (hp_k : p_k ∈ M) (hD_gg : D p_g p_g = 0)
    (hD_kk : D p_k p_k = 0) (hfin_kg : D p_k p_g ≠ ⊤) (hfin_gk : D p_g p_k ≠ ⊤) (hr_k : 0 < r_k)
    (hproj : IsProjectionSolution D M p_g p_k r_k pStar) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * ((D pStar p_k).toReal - r_k) = 0 ∧
      IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) pStar := by
  obtain ⟨⟨hpStarM, hpStar_le⟩, hpStar_min⟩ :=
    (and_congr_left fun _ ↦ mem_localSphere_iff).mp (isProjectionSolution_iff.mp hproj)
  obtain ⟨hM_cvx, hD_cvx⟩ := isFirstArgConvex_iff.mp hconv
  by_cases hzero : D pStar p_g = 0
  · exact ⟨0, le_rfl, by simp, isTwoPointBarycenter_iff.mpr ⟨hpStarM, fun _ _ ↦ by simp [hzero]⟩⟩
  have hpStar_g_fin : D pStar p_g ≠ ⊤ := ne_top_of_le_ne_top hfin_kg
    (hpStar_min p_k (mem_localSphere_iff.mpr ⟨hp_k, by simp [hD_kk]⟩))
  have hpStar_k_fin : D pStar p_k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpStar_le
  have hpStar_g_pos : 0 < (D pStar p_g).toReal := ENNReal.toReal_pos hzero hpStar_g_fin
  let M_fin : Set α := {q ∈ M | D q p_g ≠ ⊤ ∧ D q p_k ≠ ⊤}
  let C : Set (ℝ × ℝ) := {z | ∃ q ∈ M_fin, (D q p_k).toReal ≤ z.1 ∧ (D q p_g).toReal ≤ z.2}
  have hC : Convex ℝ C := by
    rintro ⟨u₁, v₁⟩ ⟨q₁, ⟨hq₁M, hq₁g, hq₁k⟩, hu₁, hv₁⟩
      ⟨u₂, v₂⟩ ⟨q₂, ⟨hq₂M, hq₂g, hq₂k⟩, hu₂, hv₂⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩; have hab' : a' + b' = 1 := Subtype.ext hab
    have hcomb (p : α) (hp : p ∈ M) (h₁ : D q₁ p ≠ ⊤) (h₂ : D q₂ p ≠ ⊤) :
        D (a' • q₁ + b' • q₂) p ≠ ⊤ ∧
          (D (a' • q₁ + b' • q₂) p).toReal ≤ a * (D q₁ p).toReal + b * (D q₂ p).toReal := by
      have hc := hD_cvx p hp q₁ hq₁M q₂ hq₂M a' b' hab'
      have hm₁ := ENNReal.mul_ne_top (a := (a' : ℝ≥0∞)) ENNReal.coe_ne_top h₁
      have hm₂ := ENNReal.mul_ne_top (a := (b' : ℝ≥0∞)) ENNReal.coe_ne_top h₂
      have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm₁, hm₂⟩) hc
      rw [ENNReal.toReal_add hm₁ hm₂, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.coe_toReal] at hr
      exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hm₁, hm₂⟩) hc, hr⟩
    obtain ⟨hfg, hrg⟩ := hcomb p_g hp_g hq₁g hq₂g; obtain ⟨hfk, hrk⟩ := hcomb p_k hp_k hq₁k hq₂k
    exact ⟨a' • q₁ + b' • q₂, ⟨hM_cvx hq₁M hq₂M a'.2 b'.2 hab', hfg, hfk⟩,
      hrk.trans (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)),
      hrg.trans (add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb))⟩
  set zStar : ℝ × ℝ := ((D pStar p_k).toReal, (D pStar p_g).toReal)
  obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    (f₀ := Prod.snd) (g := fun _ : Unit ↦ fun z : ℝ × ℝ ↦ z.1 - r_k) (xBar := zStar) hC
    ⟨hC, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
    (fun _ ↦ convexOn_sub_const ⟨hC, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩ r_k)
    (TauCeti.hasSlaterCondition_iff.mpr ⟨(0, (D p_k p_g).toReal),
      ⟨p_k, ⟨hp_k, hfin_kg, by simp [hD_kk]⟩, by simp [hD_kk], le_rfl⟩, fun _ ↦ by linarith⟩)
    (TauCeti.mem_ineqFeasibleSet_iff.mpr ⟨⟨pStar, ⟨hpStarM, hpStar_g_fin, hpStar_k_fin⟩,
      le_rfl, le_rfl⟩, fun _ ↦ by linarith [ENNReal.toReal_le_of_le_ofReal hr_k.le hpStar_le]⟩)
    (isMinOn_iff.mpr fun ⟨_, _⟩ hz ↦ by
      obtain ⟨⟨q, ⟨hqM, hqg, hqk⟩, _, hqg_v⟩, hu_r⟩ := TauCeti.mem_ineqFeasibleSet_iff.mp hz
      have hq_le : D q p_k ≤ ENNReal.ofReal r_k :=
        ENNReal.ofReal_toReal hqk ▸ ENNReal.ofReal_le_ofReal (by linarith [hu_r ()])
      exact (ENNReal.toReal_mono hqg (hpStar_min q (mem_localSphere_iff.mpr ⟨hqM, hq_le⟩))).trans
        hqg_v)
  obtain ⟨_, hlam_u, hcompl_u, hlag⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad
  set lam : ℝ := lamBar (); have hlam_nn : 0 ≤ lam := hlam_u ()
  have hfin_ineq (q : α) (hq : q ∈ M_fin) :
      (D pStar p_g).toReal + lam * (D pStar p_k).toReal ≤
        (D q p_g).toReal + lam * (D q p_k).toReal := by
    have hq_le := hlag ((D q p_k).toReal, (D q p_g).toReal) ⟨q, hq, le_rfl, le_rfl⟩
    simp only [TauCeti.ineqLagrangian_def, Fintype.univ_punit, Finset.sum_singleton, zStar] at hq_le
    linarith
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn fun h0 ↦ by
    have hpg := hfin_ineq p_g ⟨hp_g, by simp [hD_gg], hfin_gk⟩
    rw [hD_gg, ENNReal.toReal_zero, zero_add, ← h0] at hpg; linarith
  refine ⟨lam, hlam_nn, hcompl_u (), isTwoPointBarycenter_iff.mpr ⟨hpStarM, fun q hqM ↦ ?_⟩⟩
  have hw0 := (ENNReal.ofReal_pos.mpr (globalWeight_pos hlam_nn)).ne'
  rcases eq_or_ne (D q p_g) ⊤ with hqg | hqg; · rw [hqg, ENNReal.mul_top hw0, top_add]; exact le_top
  have hw1 := (ENNReal.ofReal_pos.mpr (localWeight_pos hlam_pos)).ne'
  rcases eq_or_ne (D q p_k) ⊤ with hqk | hqk; · rw [hqk, ENNReal.mul_top hw1, add_top]; exact le_top
  exact (weighted_le_iff_toReal hlam_nn hpStar_g_fin hpStar_k_fin hqg hqk).mpr
    (hfin_ineq q ⟨hqM, hqg, hqk⟩)
/-- Boundary activity for extended-value divergences when `ENNReal.ofReal r_k < D p_g p_k`. -/
theorem boundary_active_of_twoPointBarycenter (hp_g : p_g ∈ M) (hD_gg : D p_g p_g = 0)
    (hident_g : ∀ q ∈ M, D q p_g = 0 → q = p_g) (hr_lt : ENNReal.ofReal r_k < D p_g p_k)
    (hfeas : pStar ∈ localSphere D M p_k r_k) (hlam : 0 ≤ lam)
    (hcompl : lam * ((D pStar p_k).toReal - r_k) = 0)
    (hbary : IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) pStar) :
    0 < lam ∧ D pStar p_k = ENNReal.ofReal r_k := by
  obtain ⟨hpM, hp_le⟩ := mem_localSphere_iff.mp hfeas
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam fun h0 ↦ by
    subst h0; have hle := (isTwoPointBarycenter_iff.mp hbary).2 p_g hp_g
    simp only [globalWeight_apply, localWeight_apply, zero_add, inv_one, ENNReal.ofReal_one,
      one_mul, zero_div, ENNReal.ofReal_zero, zero_mul, add_zero, hD_gg, nonpos_iff_eq_zero] at hle
    exact not_le_of_gt hr_lt ((hident_g pStar hpM hle) ▸ hp_le)
  exact ⟨hlam_pos, by rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp_le),
    show (D pStar p_k).toReal = r_k by nlinarith]⟩
/-- At `r_k = 0`, uniqueness of `D · p_k = 0` on `M` makes `p_k` the unique projection solution. -/
theorem isProjectionSolution_zero_iff (hp_k : p_k ∈ M) (hD_kk : D p_k p_k = 0)
    (hident_k : ∀ q ∈ M, D q p_k = 0 → q = p_k) :
    IsProjectionSolution D M p_g p_k 0 pStar ↔ pStar = p_k := by
  rw [isProjectionSolution_iff, mem_localSphere_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
  refine ⟨fun ⟨⟨hm, h0⟩, _⟩ ↦ hident_k pStar hm h0, ?_⟩; rintro rfl
  refine ⟨⟨hp_k, hD_kk⟩, fun q hq ↦ ?_⟩
  rw [mem_localSphere_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hq; rw [hident_k q hq.1 hq.2]
/-- Extended simplex-weight projection–barycenter theorem valid for all `0 ≤ r_k`. -/
theorem projection_imp_simplex_barycenter [AddCommMonoid α] [Module ℝ≥0 α]
    (hconv : IsFirstArgConvex D M) (hp_g : p_g ∈ M) (hp_k : p_k ∈ M) (hD_gg : D p_g p_g = 0)
    (hD_kk : D p_k p_k = 0) (hfin_kg : D p_k p_g ≠ ⊤) (hfin_gk : D p_g p_k ≠ ⊤) (hr_k : 0 ≤ r_k)
    (hproj : IsProjectionSolution D M p_g p_k r_k pStar) :
    ∃ w : Fin 2 → ℝ, IsSimplexWeights w ∧ IsTwoPointBarycenter D M p_g p_k (w 0) (w 1) pStar := by
  rcases eq_or_lt_of_le hr_k with rfl | hr_pos
  · obtain ⟨hpStarM, hle⟩ := mem_localSphere_iff.mp (isProjectionSolution_iff.mp hproj).1
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
    exact ⟨![0, 1], isSimplexWeights_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_two]; norm_num⟩,
      isTwoPointBarycenter_iff.mpr ⟨hpStarM, fun _ _ ↦ by simp [hle]⟩⟩
  · obtain ⟨lam, hlam, _, hbary⟩ :=
      projection_imp_twoPointBarycenter hconv hp_g hp_k hD_gg hD_kk hfin_kg hfin_gk hr_pos hproj
    exact ⟨![globalWeight lam, localWeight lam], isSimplexWeights_twoPointWeights hlam, hbary⟩
/-- Reverse barycenter-to-projection optimality without convexity. -/
theorem twoPointBarycenter_imp_projection (hlam : 0 ≤ lam) (hfin_k : D pStar p_k ≠ ⊤)
    (hbary : IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) pStar) :
    IsProjectionSolution D M p_g p_k (D pStar p_k).toReal pStar := by
  obtain ⟨hpStarM, hmin⟩ := isTwoPointBarycenter_iff.mp hbary
  refine isProjectionSolution_iff.mpr ⟨mem_localSphere_iff.mpr
    ⟨hpStarM, by rw [ENNReal.ofReal_toReal hfin_k]⟩, fun q hq ↦ ?_⟩
  obtain ⟨hqM, hq_le⟩ := mem_localSphere_iff.mp hq; rw [ENNReal.ofReal_toReal hfin_k] at hq_le
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (globalWeight_pos hlam)).ne'
    ENNReal.ofReal_ne_top).mp ((ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_k)).mp ((hmin q hqM).trans (by gcongr)))
/-- Singleton solution-set equivalence under unique two-point barycenters. -/
theorem projection_eq_twoPointBarycenter_of_unique [AddCommMonoid α] [Module ℝ≥0 α]
    (hconv : IsFirstArgConvex D M) (hp_g : p_g ∈ M) (hp_k : p_k ∈ M) (hD_gg : D p_g p_g = 0)
    (hD_kk : D p_k p_k = 0) (hfin_kg : D p_k p_g ≠ ⊤) (hfin_gk : D p_g p_k ≠ ⊤) (hr_k : 0 < r_k)
    (hproj : IsProjectionSolution D M p_g p_k r_k pStar)
    (huniq : ∀ lam ≥ 0, ∀ q₁ q₂,
      IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) q₁ →
      IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) q₂ → q₁ = q₂) :
    (∀ q, IsProjectionSolution D M p_g p_k r_k q ↔ q = pStar) ∧ ∃ lam ≥ 0, ∀ q,
      IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) q ↔ q = pStar := by
  obtain ⟨lam, hlam, hcompl, hbary⟩ :=
    projection_imp_twoPointBarycenter hconv hp_g hp_k hD_gg hD_kk hfin_kg hfin_gk hr_k hproj
  obtain ⟨hpSph, hpMin⟩ := isProjectionSolution_iff.mp hproj
  have hp_le := (mem_localSphere_iff.mp hpSph).2
  have hproj_bary (q : α) (hq : IsProjectionSolution D M p_g p_k r_k q) :
      IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) q := by
    obtain ⟨hqSph, hqMin⟩ := isProjectionSolution_iff.mp hq
    obtain ⟨hqM, hq_le⟩ := mem_localSphere_iff.mp hqSph
    have hdk : ENNReal.ofReal (localWeight lam) * D q p_k ≤
        ENNReal.ofReal (localWeight lam) * D pStar p_k := by
      rcases eq_or_lt_of_le hlam with rfl | _; · simp
      have : D q p_k ≤ D pStar p_k := hq_le.trans_eq (by
        rw [← show (D pStar p_k).toReal = r_k by nlinarith,
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp_le)])
      gcongr
    exact isTwoPointBarycenter_iff.mpr ⟨hqM, fun r hr ↦
      (add_le_add (by rw [le_antisymm (hqMin pStar hpSph) (hpMin q hqSph)]) hdk).trans
        ((isTwoPointBarycenter_iff.mp hbary).2 r hr)⟩
  exact ⟨fun q ↦ ⟨fun hq ↦ huniq lam hlam q pStar (hproj_bary q hq) hbary, fun hq ↦ hq ▸ hproj⟩,
    lam, hlam, fun q ↦ ⟨fun hq ↦ huniq lam hlam q pStar hq hbary, fun hq ↦ hq ▸ hbary⟩⟩
end ExtendedProjectionDuality
/-! ### 3. Convexity of `f`-divergences and powered Wasserstein divergences -/
section ConvexDivergences
variable {X : Type*} [MeasurableSpace X]
private lemma fDivIntegrand_convex_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f) (hf1 : f 1 = 0)
    {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    fDivIntegrand f (u * x + v * y) ≤
      ENNReal.ofReal u * fDivIntegrand f x + ENNReal.ofReal v * fDivIntegrand f y := by
  have ha : ∀ t > 0, fDivSubgrad f * (t - 1) ≤ f t := fun _ ht ↦ fDivSubgrad_spec hf hf1 ht
  rw [fDivIntegrand_def, fDivShifted_eq_iSup_affine hf hf1 ha (by positivity)]
  refine iSup_le fun q ↦ ?_
  set c := f q - fDivSubgrad f * ((q : ℝ) - 1); set m := fDivRightSlope f (fDivSubgrad f) q
  have haff : max 0 (c + m * (u * x + v * y - q)) ≤
      u * max 0 (c + m * (x - q)) + v * max 0 (c + m * (y - q)) := max_le (by positivity) (by
    have : c + m * (u * x + v * y - q) = u * (c + m * (x - q)) + v * (c + m * (y - q)) := by
      linear_combination (c - m * q) * huv.symm
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (c + m * (x - q))) hu,
      mul_le_mul_of_nonneg_left (le_max_right 0 (c + m * (y - q))) hv])
  have hle {z : ℝ} (hz : 0 ≤ z) : ENNReal.ofReal (max 0 (c + m * (z - q))) ≤ fDivIntegrand f z := by
    rw [fDivIntegrand_def, fDivShifted_eq_iSup_affine hf hf1 ha hz]
    exact le_iSup (fun r : {q : ℚ // (0 : ℝ) < q} ↦ ENNReal.ofReal (max 0
      (f r - fDivSubgrad f * ((r : ℝ) - 1) + fDivRightSlope f (fDivSubgrad f) r * (z - r)))) q
  refine (ENNReal.ofReal_le_ofReal haff).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hu,
    ENNReal.ofReal_mul hv]; have hx' := hle hx; have hy' := hle hy; gcongr
private lemma ac_smul_add {μ ν : Measure X} {a b : ℝ≥0} (ha : a ≠ 0) : μ ≪ a • μ + b • ν :=
  (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr ha)).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by rw [add_apply, Measure.coe_nnreal_smul]; simp)
/-- Joint convexity of Csiszár `f`-divergences on probability measures. -/
theorem fDiv_smul_add_smul_le_add {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f) (hf1 : f 1 = 0)
    {μ₁ μ₂ ν₁ ν₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {a b : ℝ≥0} (hab : a + b = 1) :
    fDiv f (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤
      (a : ℝ≥0∞) * fDiv f μ₁ ν₁ + (b : ℝ≥0∞) * fDiv f μ₂ ν₂ := by
  rcases eq_or_ne a 0 with rfl | ha; · simp [show b = 1 by simpa using hab]
  rcases eq_or_ne b 0 with rfl | hb; · simp [show a = 1 by simpa using hab]
  by_cases h₁ : fDiv f μ₁ ν₁ = ⊤; · simp [h₁, ha]
  by_cases h₂ : fDiv f μ₂ ν₂ = ⊤; · simp [h₂, hb]
  have hμν₁ : μ₁ ≪ ν₁ := by by_contra h; exact h₁ (fDiv_of_not_ac f h)
  have hμν₂ : μ₂ ≪ ν₂ := by by_contra h; exact h₂ (fDiv_of_not_ac f h)
  set ρ : Measure X := a • ν₁ + b • ν₂; have hν₁ρ : ν₁ ≪ ρ := ac_smul_add ha
  have hν₂ρ : ν₂ ≪ ρ := by rw [show ρ = b • ν₂ + a • ν₁ from add_comm _ _]; exact ac_smul_add hb
  have hm (μ ν : Measure X) : Measurable (fun x ↦ fDivIntegrand f ((μ.rnDeriv ν x).toReal)) :=
    (measurable_fDivIntegrand hf).comp ((μ.measurable_rnDeriv ν).ennreal_toReal)
  rw [fDiv_of_ac f (((hμν₁.trans hν₁ρ).smul_left a).add_left ((hμν₂.trans hν₂ρ).smul_left b)),
    fDiv_of_ac f hμν₁, fDiv_of_ac f hμν₂, ← lintegral_rnDeriv_mul hν₁ρ (hm μ₁ ν₁).aemeasurable,
    ← lintegral_rnDeriv_mul hν₂ρ (hm μ₂ ν₂).aemeasurable, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_; filter_upwards [Measure.rnDeriv_add' (a • μ₁) (b • μ₂) ρ,
    Measure.rnDeriv_smul_left' μ₁ ρ a, Measure.rnDeriv_smul_left' μ₂ ρ b,
    Measure.rnDeriv_add' (a • ν₁) (b • ν₂) ρ, Measure.rnDeriv_smul_left' ν₁ ρ a,
    Measure.rnDeriv_smul_left' ν₂ ρ b, ρ.rnDeriv_self, Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμν₁,
    Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμν₂, Measure.rnDeriv_lt_top ν₁ ρ,
    Measure.rnDeriv_lt_top ν₂ ρ, Measure.rnDeriv_lt_top μ₁ ρ, Measure.rnDeriv_lt_top μ₂ ρ] with
    x hμa hμ₁ hμ₂ hνa hν₁ hν₂ h1 hc₁ hc₂ hv₁ hv₂ hu₁ hu₂
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, ENNReal.smul_def, smul_eq_mul]
    at hμa hμ₁ hμ₂ hνa hν₁ hν₂ hc₁ hc₂
  simp only [Measure.coe_nnreal_smul] at hμa hμ₁ hμ₂ hνa hν₁ hν₂
  have hv : (a : ℝ) * (ν₁.rnDeriv ρ x).toReal + (b : ℝ) * (ν₂.rnDeriv ρ x).toReal = 1 := by
    simpa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hv₁.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hv₂.ne)] using congrArg ENNReal.toReal
      (show (a : ℝ≥0∞) * ν₁.rnDeriv ρ x + (b : ℝ≥0∞) * ν₂.rnDeriv ρ x = 1 by
        rw [← hν₁, ← hν₂, ← hνa]; exact h1)
  rw [show ((a • μ₁ + b • μ₂).rnDeriv ρ x).toReal = ((a : ℝ) * (ν₁.rnDeriv ρ x).toReal) *
      (μ₁.rnDeriv ν₁ x).toReal + ((b : ℝ) * (ν₂.rnDeriv ρ x).toReal) * (μ₂.rnDeriv ν₂ x).toReal by
    rw [hμa, hμ₁, hμ₂, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hu₁.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hu₂.ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, ← hc₁, ← hc₂, ENNReal.toReal_mul,
      ENNReal.toReal_mul]; ring]
  exact (fDivIntegrand_convex_Ici hf hf1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (by positivity) (by positivity) hv).trans_eq (by rw [ENNReal.ofReal_mul a.coe_nonneg,
      ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal hv₁.ne, ENNReal.ofReal_toReal hv₂.ne, mul_assoc, mul_assoc])
private lemma convex_probabilityMeasures : Convex ℝ≥0 {μ : Measure X | IsProbabilityMeasure μ} :=
  fun _ hμ₁ _ hμ₂ _ _ _ _ hab ↦ ⟨by
    rw [add_apply, smul_apply, smul_apply, hμ₁.measure_univ, hμ₂.measure_univ]
    simp [ENNReal.smul_def, ← ENNReal.coe_add, hab]⟩
/-- Csiszár `f`-divergences with `ConvexOn ℝ (Ioi 0) f` and `f 1 = 0` satisfy `IsFirstArgConvex`. -/
theorem isFirstArgConvex_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f) (hf1 : f 1 = 0) :
    IsFirstArgConvex (fDiv f) {μ : Measure X | IsProbabilityMeasure μ} :=
  isFirstArgConvex_iff.mpr ⟨convex_probabilityMeasures, fun p hp q₁ hq₁ q₂ hq₂ _ _ hab ↦ by
    have : IsProbabilityMeasure p := hp; have : IsProbabilityMeasure q₁ := hq₁
    have : IsProbabilityMeasure q₂ := hq₂
    simpa [← add_smul, hab] using fDiv_smul_add_smul_le_add hf hf1 (ν₁ := p) (ν₂ := p) hab⟩
/-- Relative entropy `InformationTheory.klDiv` satisfies `IsFirstArgConvex` on probability laws. -/
theorem isFirstArgConvex_klDiv : IsFirstArgConvex klDiv {μ : Measure X | IsProbabilityMeasure μ} :=
  isFirstArgConvex_iff.mpr ⟨convex_probabilityMeasures, fun p hp q₁ hq₁ q₂ hq₂ _ _ hab ↦ by
    have : IsProbabilityMeasure p := hp; have : IsProbabilityMeasure q₁ := hq₁
    have : IsProbabilityMeasure q₂ := hq₂; exact TauCeti.klDiv_smul_add_smul_le (mod_cast hab)⟩
/-- Joint convexity of powered Wasserstein divergences `W_p^p` for `0 < p < ∞`. -/
theorem wassersteinEDist_smul_add_smul_rpow_le_add [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (μ₁ μ₂ ν₁ ν₂ : Measure X) {a b : ℝ≥0} :
    TauCeti.wassersteinEDist p (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ^ p.toReal ≤
      (a : ℝ≥0∞) * TauCeti.wassersteinEDist p μ₁ ν₁ ^ p.toReal +
        (b : ℝ≥0∞) * TauCeti.wassersteinEDist p μ₂ ν₂ ^ p.toReal := by
  simpa [Fin.sum_univ_two, Measure.coe_nnreal_smul] using
    TauCeti.wassersteinEDist_finset_sum_smul_rpow_le hd hp0 hp (Finset.univ : Finset (Fin 2))
      (a := ![(a : ℝ≥0∞), (b : ℝ≥0∞)]) (fun i _ ↦ by fin_cases i <;> exact ENNReal.coe_ne_top)
      ![μ₁, μ₂] ![ν₁, ν₂]
/-- Powered Wasserstein divergences `W_p^p` (`0 < p < ∞`) satisfy `IsFirstArgConvex`. -/
theorem isFirstArgConvex_wassersteinEDist_rpow [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    IsFirstArgConvex (fun μ ν : Measure X ↦ TauCeti.wassersteinEDist p μ ν ^ p.toReal)
      {μ : Measure X | IsProbabilityMeasure μ} :=
  isFirstArgConvex_iff.mpr ⟨convex_probabilityMeasures, fun ν _ μ₁ _ μ₂ _ a b hab ↦ by
    simpa [← add_smul, hab] using
      wassersteinEDist_smul_add_smul_rpow_le_add hd hp0 hp μ₁ μ₂ ν ν (a := a) (b := b)⟩
/-- At `p = 1`, `TauCeti.wassersteinEDist 1` satisfies `IsFirstArgConvex` on probability laws. -/
theorem isFirstArgConvex_wassersteinEDist_one [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) :
    IsFirstArgConvex (TauCeti.wassersteinEDist 1) {μ : Measure X | IsProbabilityMeasure μ} := by
  simpa using isFirstArgConvex_wassersteinEDist_rpow hd (p := 1) one_ne_zero ENNReal.one_ne_top
end ConvexDivergences
/-! ### 4. Multiplier–radius monotonicity and asymptotic limits -/
section MultiplierRadiusAsymptotics
variable {α : Type*} {D : α → α → ℝ≥0∞} {M : Set α} {p_g p_k p₁ p₂ : α}
private lemma mul_ne_top' {w : ℝ} (hw : 0 < w) {x z : ℝ≥0∞} (hz : z ≠ ⊤)
    (hle : ENNReal.ofReal w * x ≤ z) : x ≠ ⊤ :=
  fun h ↦ ne_top_of_le_ne_top hz hle (by rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw).ne'])
/-- Monotonicity of two-point barycenter divergences in `λ` for `0 ≤ lam₁ < lam₂`. -/
theorem twoPointBarycenter_mono_lambda {lam₁ lam₂ : ℝ} (hp_g : p_g ∈ M) (hD_gg : D p_g p_g = 0)
    (hfin_gk : D p_g p_k ≠ ⊤) (hlam₁ : 0 ≤ lam₁) (hlt : lam₁ < lam₂)
    (hb₁ : IsTwoPointBarycenter D M p_g p_k (globalWeight lam₁) (localWeight lam₁) p₁)
    (hb₂ : IsTwoPointBarycenter D M p_g p_k (globalWeight lam₂) (localWeight lam₂) p₂) :
    D p₂ p_k ≤ D p₁ p_k ∧ D p₁ p_g ≤ D p₂ p_g := by
  have hlam₂ := hlam₁.trans_lt hlt; obtain ⟨hp₁M, hm₁⟩ := isTwoPointBarycenter_iff.mp hb₁
  obtain ⟨hp₂M, hm₂⟩ := isTwoPointBarycenter_iff.mp hb₂
  have hfin (l : ℝ) : ENNReal.ofReal (globalWeight l) * D p_g p_g +
      ENNReal.ofReal (localWeight l) * D p_g p_k ≠ ⊤ := by simp [hD_gg, ENNReal.mul_ne_top, hfin_gk]
  have hp₂g := mul_ne_top' (globalWeight_pos hlam₂.le) (hfin lam₂) (le_self_add.trans (hm₂ _ hp_g))
  have hp₂k := mul_ne_top' (localWeight_pos hlam₂) (hfin lam₂) (le_add_self.trans (hm₂ _ hp_g))
  by_cases hp₁k : D p₁ p_k = ⊤
  · have hlam₁_zero : lam₁ = 0 := by
      by_contra hne; exact mul_ne_top' (localWeight_pos (lt_of_le_of_ne hlam₁
        (Ne.symm hne))) (hfin lam₁) (le_add_self.trans (hm₁ p_g hp_g)) hp₁k
    subst hlam₁_zero; exact ⟨hp₁k ▸ le_top, by simpa using hm₁ p₂ hp₂M⟩
  have hp₁g := mul_ne_top' (globalWeight_pos hlam₁) (hfin lam₁) (le_self_add.trans (hm₁ _ hp_g))
  have h1 := (weighted_le_iff_toReal hlam₁ hp₁g hp₁k hp₂g hp₂k).mp (hm₁ p₂ hp₂M)
  have h2 := (weighted_le_iff_toReal hlam₂.le hp₂g hp₂k hp₁g hp₁k).mp (hm₂ p₁ hp₁M)
  exact ⟨ENNReal.ofReal_toReal hp₂k ▸ ENNReal.ofReal_toReal hp₁k ▸ ENNReal.ofReal_le_ofReal
    (by nlinarith), ENNReal.ofReal_toReal hp₁g ▸ ENNReal.ofReal_toReal hp₂g ▸
      ENNReal.ofReal_le_ofReal (by nlinarith)⟩
private lemma ne_top_and_toReal_le_of_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {x y : ℝ≥0∞}
    (hy : y ≠ ⊤) (hle : ENNReal.ofReal a * x ≤ ENNReal.ofReal b * y) :
    x ≠ ⊤ ∧ x.toReal ≤ b / a * y.toReal := by
  have htop := ENNReal.mul_ne_top (a := ENNReal.ofReal b) ENNReal.ofReal_ne_top hy
  have hr := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hb] at hr
  exact ⟨mul_ne_top' ha htop hle, by rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith⟩
/-- Inverse-proportional local radius bound `(D pStar p_k).toReal ≤ (D p_k p_g).toReal / lam`. -/
theorem toReal_local_div_le_div_lambda {pStar : α} {lam : ℝ} (hp_k : p_k ∈ M)
    (hD_kk : D p_k p_k = 0) (hfin_kg : D p_k p_g ≠ ⊤) (hlam : 0 < lam)
    (hbary : IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) pStar) :
    D pStar p_k ≠ ⊤ ∧ (D pStar p_k).toReal ≤ (D p_k p_g).toReal / lam := by
  have h := (isTwoPointBarycenter_iff.mp hbary).2 p_k hp_k; rw [hD_kk, mul_zero, add_zero] at h
  obtain ⟨hfin, hr⟩ := ne_top_and_toReal_le_of_mul_le (localWeight_pos hlam)
    (globalWeight_nonneg hlam.le) hfin_kg (le_add_self.trans h)
  have : lam + 1 ≠ 0 := by linarith
  exact ⟨hfin, hr.trans_eq (by rw [globalWeight_apply, localWeight_apply]; field_simp)⟩
/-- As `λ → ∞`, `(D (pStar lam) p_k).toReal` converges to `0`. -/
theorem tendsto_local_div_zero_atTop {pStar : ℝ → α} (hp_k : p_k ∈ M) (hD_kk : D p_k p_k = 0)
    (hfin_kg : D p_k p_g ≠ ⊤) (hbary : ∀ lam > 0,
      IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) (pStar lam)) :
    Tendsto (fun lam ↦ (D (pStar lam) p_k).toReal) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (D p_k p_g).toReal)).div_atTop tendsto_id)
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam using
    (toReal_local_div_le_div_lambda hp_k hD_kk hfin_kg hlam (hbary lam hlam)).2
/-- Linear global divergence bound `(D pStar p_g).toReal ≤ lam * (D p_g p_k).toReal`. -/
theorem toReal_global_div_le_mul_lambda {pStar : α} {lam : ℝ} (hp_g : p_g ∈ M)
    (hD_gg : D p_g p_g = 0) (hfin_gk : D p_g p_k ≠ ⊤) (hlam : 0 ≤ lam)
    (hbary : IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) pStar) :
    D pStar p_g ≠ ⊤ ∧ (D pStar p_g).toReal ≤ lam * (D p_g p_k).toReal := by
  have h := (isTwoPointBarycenter_iff.mp hbary).2 p_g hp_g; rw [hD_gg, mul_zero, zero_add] at h
  obtain ⟨hfin, hr⟩ := ne_top_and_toReal_le_of_mul_le (globalWeight_pos hlam)
    (localWeight_nonneg hlam) hfin_gk (le_self_add.trans h)
  have : lam + 1 ≠ 0 := by linarith
  exact ⟨hfin, hr.trans_eq (by rw [globalWeight_apply, localWeight_apply]; field_simp)⟩
/-- As `λ → 0` within `[0, ∞)`, `(D (pStar lam) p_g).toReal` converges to `0`. -/
theorem tendsto_global_div_zero_nhdsWithin {pStar : ℝ → α} (hp_g : p_g ∈ M) (hD_gg : D p_g p_g = 0)
    (hfin_gk : D p_g p_k ≠ ⊤) (hbary : ∀ lam ≥ 0,
      IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) (pStar lam)) :
    Tendsto (fun lam ↦ (D (pStar lam) p_g).toReal) (𝓝[≥] 0) (𝓝 0) := by
  have hc : Continuous (fun lam : ℝ ↦ lam * (D p_g p_k).toReal) := by fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 ≤ lam) using
    (toReal_global_div_le_mul_lambda hp_g hD_gg hfin_gk hlam (hbary lam hlam)).2
/-- Global optimality of `p_g` at `lam = 0` for inactive radii `(D p_g p_k).toReal ≤ r_k`. -/
theorem isProjectionSolution_global_of_le_radius {r_k : ℝ} (hp_g : p_g ∈ M) (hD_gg : D p_g p_g = 0)
    (hfin_gk : D p_g p_k ≠ ⊤) (hr : (D p_g p_k).toReal ≤ r_k) :
    IsProjectionSolution D M p_g p_k r_k p_g ∧
      IsTwoPointBarycenter D M p_g p_k (globalWeight 0) (localWeight 0) p_g :=
  ⟨isProjectionSolution_iff.mpr ⟨mem_localSphere_iff.mpr ⟨hp_g, ENNReal.ofReal_toReal hfin_gk ▸
    ENNReal.ofReal_le_ofReal hr⟩, fun _ _ ↦ by simp [hD_gg]⟩,
    isTwoPointBarycenter_iff.mpr ⟨hp_g, fun _ _ ↦ by simp [hD_gg]⟩⟩
end MultiplierRadiusAsymptotics
/-! ### 5. Genuine-carrier counterexamples for source discrepancies -/
private abbrev mfUnit (a : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  meanFieldGaussian (a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 1)
private lemma mfCov_one (ι : Type*) [DecidableEq ι] : meanFieldCov (fun _ : ι ↦ (1 : ℝ)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma norm_sq_one (c : ℝ) : ‖c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = c ^ 2 :=
  by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
private lemma klDiv_mfUnit (a b : ℝ) :
    klDiv (mfUnit a) (mfUnit b) = ENNReal.ofReal ((1 / 2) * (a - b) ^ 2) := by
  rw [mfUnit, mfUnit, meanFieldGaussian_def, meanFieldGaussian_def, mfCov_one,
    InformationTheory.klDiv_multivariateGaussian_same_cov _ _ Matrix.PosDef.one]
  congr 1; rw [inv_one, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq, ← sub_smul, norm_sq_one]; ring
private lemma w2Sq_mfUnit (a b : ℝ) :
    TauCeti.wassersteinEDist 2 (mfUnit a) (mfUnit b) ^ (2 : ℝ) = ENNReal.ofReal (1 * (a - b) ^ 2) :=
  by rw [mfUnit, mfUnit, meanFieldGaussian_def, meanFieldGaussian_def, mfCov_one,
      TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two .one .one]
     congr 1; rw [TauCeti.gaussianWassersteinSq_def, CFC.sqrt_one, one_mul, mul_one, CFC.sqrt_one,
       ← sub_smul, norm_sq_one]; ring
private lemma unit_meanField_zero_radius_counterexample
    {D : Measure (EuclideanSpace ℝ (Fin 1)) → Measure (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞} {c : ℝ}
    (hc : 0 < c) (hquad : ∀ a b : ℝ, D (mfUnit a) (mfUnit b) = ENNReal.ofReal (c * (a - b) ^ 2))
    (hident : ∀ r ∈ meanFieldFamily (Fin 1),
      D r (meanFieldGaussian 0 (fun _ ↦ 1)) = 0 → r = meanFieldGaussian 0 (fun _ ↦ 1)) :
    let p_k := meanFieldGaussian (0 : EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1)
    let p_g := meanFieldGaussian (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 1)
    p_k ∈ meanFieldFamily (Fin 1) ∧ p_g ∈ meanFieldFamily (Fin 1) ∧ p_g ≠ p_k ∧
      (∀ q, IsProjectionSolution D (meanFieldFamily (Fin 1)) p_g p_k 0 q ↔ q = p_k) ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧ IsTwoPointBarycenter D (meanFieldFamily (Fin 1)) p_g p_k
          (globalWeight lam) (localWeight lam) p_k := by
  intro p_k p_g; have hp_k : p_k ∈ meanFieldFamily (Fin 1) :=
    meanFieldGaussian_mem_meanFieldFamily _ fun _ ↦ one_pos
  refine ⟨hp_k, meanFieldGaussian_mem_meanFieldFamily _ fun _ ↦ one_pos, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (((meanFieldGaussian_inj (fun _ ↦ one_pos) (fun _ ↦ one_pos)).mp h).1); simp at h0,
    fun q ↦ isProjectionSolution_zero_iff hp_k (by simpa [p_k, mfUnit] using hquad 0 0) hident, ?_⟩
  rintro ⟨lam, hlam, hbary⟩; set t := globalWeight lam; have nt {r} := @ENNReal.ofReal_ne_top r
  have hineq := (isTwoPointBarycenter_iff.mp hbary).2 (mfUnit t)
    (meanFieldGaussian_mem_meanFieldFamily _ fun _ ↦ one_pos)
  rw [show p_k = mfUnit 0 by simp [p_k, mfUnit], show p_g = mfUnit 1 by simp [p_g, mfUnit],
    hquad, hquad, hquad, hquad, weighted_le_iff_toReal hlam nt nt nt nt] at hineq
  simp only [ENNReal.toReal_ofReal (mul_nonneg hc.le (sq_nonneg _))] at hineq
  have hr' := (mul_le_mul_iff_right₀ hc).mp (by linarith : c * 1 ≤ c * ((t - 1) ^ 2 + lam * t ^ 2))
  have ht := inv_mul_cancel₀ (by linarith : lam + 1 ≠ 0); rw [← globalWeight_apply] at ht
  nlinarith [globalWeight_pos hlam]
/-- Counterexample at `r_k = 0` for `InformationTheory.klDiv` on `meanFieldFamily (Fin 1)`. -/
theorem erratum_zero_radius_no_finite_lambda_klDiv :
    let p_k := meanFieldGaussian (0 : EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1)
    let p_g := meanFieldGaussian (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 1)
    p_k ∈ meanFieldFamily (Fin 1) ∧ p_g ∈ meanFieldFamily (Fin 1) ∧ p_g ≠ p_k ∧
      (∀ q, IsProjectionSolution klDiv (meanFieldFamily (Fin 1)) p_g p_k 0 q ↔ q = p_k) ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧ IsTwoPointBarycenter klDiv (meanFieldFamily (Fin 1)) p_g p_k
          (globalWeight lam) (localWeight lam) p_k :=
  unit_meanField_zero_radius_counterexample (by norm_num) klDiv_mfUnit fun _ hr h0 ↦ by
    obtain ⟨_, _, _, rfl⟩ := mem_meanFieldFamily_iff.mp hr; exact klDiv_eq_zero_iff.mp h0
/-- Counterexample at `r_k = 0` for squared Wasserstein divergence on `meanFieldFamily (Fin 1)`. -/
theorem erratum_zero_radius_no_finite_lambda_w2Sq :
    let D := fun μ ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)
    let p_k := meanFieldGaussian (0 : EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1)
    let p_g := meanFieldGaussian (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 1)
    p_k ∈ meanFieldFamily (Fin 1) ∧ p_g ∈ meanFieldFamily (Fin 1) ∧ p_g ≠ p_k ∧
      (∀ q, IsProjectionSolution D (meanFieldFamily (Fin 1)) p_g p_k 0 q ↔ q = p_k) ∧
      ¬ ∃ lam : ℝ, 0 ≤ lam ∧ IsTwoPointBarycenter D (meanFieldFamily (Fin 1)) p_g p_k
          (globalWeight lam) (localWeight lam) p_k :=
  unit_meanField_zero_radius_counterexample one_pos w2Sq_mfUnit fun _ hr h0 ↦ by
    obtain ⟨_, _, _, rfl⟩ := mem_meanFieldFamily_iff.mp hr
    exact (TauCeti.wassersteinEDist_eq_zero_iff two_ne_zero ENNReal.ofNat_ne_top _ _).mp
      ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right (by norm_num)).1
private lemma convexOn_abs_sub_one_div_two : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ |t - 1| / 2) :=
  ⟨convex_Ioi (0 : ℝ), fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]; have htri := (abs_add_le (a * (x - 1)) (b * (y - 1))).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    rw [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linarith] at htri; linarith⟩
private abbrev bern (a b : ℝ) : Measure Bool :=
  ENNReal.ofReal a • Measure.dirac false + ENNReal.ofReal b • Measure.dirac true
private lemma bern_t (a b : ℝ) (hb : 0 ≤ b) : (bern a b).real {true} = b := by
  simp [Measure.real, bern, hb]
private lemma isProb_bern {a b : ℝ} (h : 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1) :
    IsProbabilityMeasure (bern a b) := ⟨by
  rw [show (univ : Set Bool) = {false} ∪ {true} by ext x; cases x <;> simp,
    measure_union (by simp) (measurableSet_singleton true)]
  simp [bern, ← ENNReal.ofReal_add h.1 h.2.1, h.2.2]⟩
private lemma fDiv_tv_bool_bernoulli (q : Measure Bool) [IsProbabilityMeasure q] {a b : ℝ}
    (h : 0 < a ∧ 0 < b ∧ a + b = 1) :
    fDiv (fun t : ℝ ↦ |t - 1| / 2) q (bern a b) = ENNReal.ofReal |q.real {true} - b| := by
  have : IsProbabilityMeasure (bern a b) := isProb_bern ⟨h.1.le, h.2.1.le, h.2.2⟩
  have hqν : q ≪ bern a b := fun s hs ↦ by
    have h0 {x} (hx : x ∈ s) := measure_mono_null (singleton_subset_iff.mpr hx) hs
    have hf : false ∉ s := fun hm ↦ (by simp [bern, h.1] : bern a b {false} ≠ 0) (h0 hm)
    have ht : true ∉ s := fun hm ↦ (by simp [bern, h.2.1] : bern a b {true} ≠ 0) (h0 hm)
    rw [show s = ∅ by ext x; cases x <;> simp [hf, ht]]; simp
  have hqs : q.real {false} + q.real {true} = 1 := by
    rw [← measureReal_union (by simp) (measurableSet_singleton true),
      show ({false} ∪ {true} : Set Bool) = univ by ext x; cases x <;> simp, probReal_univ]
  rw [fDiv_abs_sub_one_div_two hqν, tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool]
  congr 1; have hνf : (bern a b).real {false} = a := by simp [Measure.real, bern, h.1.le]
  rw [bern_t a b h.2.1.le, hνf, show q.real {false} - a = -(q.real {true} - b) by
    linarith [h.2.2], abs_neg]; linarith
/-- Non-strictly-convex `f`-divergence witness with strict barycenter superset. -/
theorem erratum_nonstrict_convex_barycenter_strict_superset :
    let M : Set (Measure Bool) := {μ | IsProbabilityMeasure μ}; let D := fDiv (fun t ↦ |t - 1| / 2)
    let p_k := ENNReal.ofReal (3 / 4) • Measure.dirac false +
      ENNReal.ofReal (1 / 4) • Measure.dirac true
    let p_g := ENNReal.ofReal (1 / 4) • Measure.dirac false +
      ENNReal.ofReal (3 / 4) • Measure.dirac true
    let pStar := ENNReal.ofReal (1 / 2) • Measure.dirac false +
      ENNReal.ofReal (1 / 2) • Measure.dirac true
    IsFirstArgConvex D M ∧ p_g ∈ M ∧ p_k ∈ M ∧ D p_g p_k ≠ ⊤ ∧ D p_k p_g ≠ ⊤ ∧
      IsProjectionSolution D M p_g p_k (1 / 4) pStar ∧
      IsTwoPointBarycenter D M p_g p_k (globalWeight 1) (localWeight 1) pStar ∧
      IsTwoPointBarycenter D M p_g p_k (globalWeight 1) (localWeight 1) p_g ∧
      ¬ IsProjectionSolution D M p_g p_k (1 / 4) p_g ∧
      ∀ lam ≥ 0, IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) pStar →
        ∃ q, IsTwoPointBarycenter D M p_g p_k (globalWeight lam) (localWeight lam) q ∧
          ¬ IsProjectionSolution D M p_g p_k (1 / 4) q := by
  intro M D p_k p_g pStar; have nt {r} := @ENNReal.ofReal_ne_top r
  have hp_k : p_k ∈ M := isProb_bern (by norm_num); have hp_g : p_g ∈ M := isProb_bern (by norm_num)
  have hpStar : pStar ∈ M := isProb_bern (by norm_num)
  have hD_pk (q : Measure Bool) (hq : q ∈ M) : D q p_k = ENNReal.ofReal |q.real {true} - 1 / 4| :=
    @fDiv_tv_bool_bernoulli q hq (3 / 4) (1 / 4) (by norm_num)
  have hD_pg (q : Measure Bool) (hq : q ∈ M) : D q p_g = ENNReal.ofReal |q.real {true} - 3 / 4| :=
    @fDiv_tv_bool_bernoulli q hq (1 / 4) (3 / 4) (by norm_num)
  have hkt := bern_t (3 / 4) (1 / 4) (by norm_num); have hgt := bern_t (1 / 4) (3 / 4) (by norm_num)
  have hpStar_t : pStar.real {true} = 1 / 2 := bern_t _ _ (by norm_num)
  have hproj_pStar : IsProjectionSolution D M p_g p_k (1 / 4) pStar :=
    isProjectionSolution_iff.mpr ⟨mem_localSphere_iff.mpr
      ⟨hpStar, by rw [hD_pk pStar hpStar, hpStar_t]; norm_num⟩, fun q hq ↦ by
      obtain ⟨hqM, hq_le⟩ := mem_localSphere_iff.mp hq; rw [hD_pk q hqM] at hq_le
      have hle := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hq_le
      rw [hD_pg pStar hpStar, hD_pg q hqM, hpStar_t]; exact ENNReal.ofReal_le_ofReal
        (by rw [abs_le] at hle; cases abs_cases (q.real {true} - 3 / 4) <;> norm_num <;> linarith)⟩
  have hnot_proj_pg : ¬ IsProjectionSolution D M p_g p_k (1 / 4) p_g := fun h ↦ by
    have hle := (mem_localSphere_iff.mp (isProjectionSolution_iff.mp h).1).2
    rw [hD_pk p_g hp_g, hgt] at hle; norm_num [ENNReal.ofReal_le_ofReal_iff] at hle
  have hbary1 (r : Measure Bool) (hr : r ∈ M)
      (hval : |r.real {true} - 3 / 4| + |r.real {true} - 1 / 4| = 1 / 2) :
      IsTwoPointBarycenter D M p_g p_k (globalWeight 1) (localWeight 1) r :=
    isTwoPointBarycenter_iff.mpr ⟨hr, fun q hq ↦ by
      rw [hD_pg r hr, hD_pk r hr, hD_pg q hq, hD_pk q hq,
        weighted_le_iff_toReal zero_le_one nt nt nt nt]
      simp only [ENNReal.toReal_ofReal (abs_nonneg _), one_mul]
      have htri := abs_add_le (3 / 4 - q.real {true}) (q.real {true} - 1 / 4)
      rw [show 3 / 4 - q.real {true} + (q.real {true} - 1 / 4) = 1 / 2 by ring,
        abs_sub_comm (3 / 4) (q.real {true}), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
      linarith⟩
  have hbary_pg := hbary1 p_g hp_g (by rw [hgt]; norm_num)
  refine ⟨isFirstArgConvex_fDiv convexOn_abs_sub_one_div_two (by simp), hp_g, hp_k,
    by rw [hD_pk p_g hp_g]; exact nt, by rw [hD_pg p_k hp_k]; exact nt, hproj_pStar,
    hbary1 pStar hpStar (by rw [hpStar_t]; norm_num), hbary_pg, hnot_proj_pg, fun lam hlam hb ↦ ?_⟩
  have hb_real (q : Measure Bool) (hq : q ∈ M) :
      1 / 4 + lam * (1 / 4) ≤ |q.real {true} - 3 / 4| + lam * |q.real {true} - 1 / 4| := by
    have h := (isTwoPointBarycenter_iff.mp hb).2 q hq
    rw [hD_pg pStar hpStar, hD_pk pStar hpStar, hpStar_t, hD_pg q hq, hD_pk q hq,
      weighted_le_iff_toReal hlam nt nt nt nt] at h
    norm_num [ENNReal.toReal_ofReal (abs_nonneg _)] at h; exact h
  have h1 := hb_real p_g hp_g; have h2 := hb_real p_k hp_k; rw [hgt] at h1; rw [hkt] at h2
  exact ⟨p_g, (show lam = 1 by norm_num at h1 h2; linarith) ▸ hbary_pg, hnot_proj_pg⟩
/-- Unsquared quadratic Wasserstein distance fails `IsFirstArgConvex` on probability laws. -/
theorem erratum_wasserstein_two_not_firstArgConvex :
    ¬ IsFirstArgConvex (TauCeti.wassersteinEDist 2) {μ : Measure ℝ | IsProbabilityMeasure μ} := by
  intro hconv
  let q₁ : Measure ℝ := Measure.dirac 0; let q₂ : Measure ℝ := Measure.dirac 1; let a : ℝ≥0 := 1 / 2
  have hineq := (isFirstArgConvex_iff.mp hconv).2 q₁ (by infer_instance) q₁ (by infer_instance)
    q₂ (by infer_instance) a a (by norm_num [a])
  rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero,
    TauCeti.wassersteinEDist_dirac_dirac two_ne_zero] at hineq
  have hmeas : Measurable fun x : ℝ ↦ edist x 0 := measurable_id.edist measurable_const
  have : IsProbabilityMeasure (a • q₁ + a • q₂) :=
    convex_probabilityMeasures (by infer_instance) (by infer_instance) a.2 a.2 (by norm_num [a])
  have hlhs_sq : TauCeti.wassersteinEDist 2 (a • q₁ + a • q₂) q₁ ^ (2 : ℝ) = 1 / 2 := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 2 (a • q₁ + a • q₂) 0,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmeas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self]
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hmeas.pow_const _), lintegral_dirac' _ (hmeas.pow_const _)]
    simp [a, edist_dist]
  have hsq_le := ENNReal.rpow_le_rpow
    (hineq.trans_eq (by simp [a, edist_dist] : _ = (1 / 2 : ℝ≥0∞))) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hlhs_sq, ENNReal.rpow_two] at hsq_le
  have hr := ENNReal.toReal_mono (by norm_num) hsq_le; norm_num [ENNReal.toReal_mul] at hr
/-- Finite `λ → 0⁺` local-radius limit witness on `meanFieldFamily (Fin 1)`. -/
theorem erratum_barycenter_radius_limit_zero_finite :
    let D := fun μ ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)
    let p_k := meanFieldGaussian (0 : EuclideanSpace ℝ (Fin 1)) (fun _ ↦ 1)
    let p_g := meanFieldGaussian (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 1)
    let pStar := fun lam : ℝ ↦
      meanFieldGaussian (globalWeight lam • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 1)
    (∀ lam ≥ 0, IsTwoPointBarycenter D (meanFieldFamily (Fin 1)) p_g p_k
        (globalWeight lam) (localWeight lam) (pStar lam)) ∧
      Tendsto (fun lam ↦ (D (pStar lam) p_k).toReal) (𝓝[≥] 0) (𝓝 1) := by
  intro D p_k p_g pStar; have nt {r} := @ENNReal.ofReal_ne_top r
  rw [show p_k = mfUnit 0 by simp [p_k, mfUnit], show p_g = mfUnit 1 by simp [p_g, mfUnit]]
  refine ⟨fun lam hlam ↦ isTwoPointBarycenter_iff.mpr
    ⟨meanFieldGaussian_mem_meanFieldFamily _ fun _ ↦ one_pos, fun q hq ↦ ?_⟩, ?_⟩
  · obtain ⟨μ, σ, hσ, rfl⟩ := mem_meanFieldFamily_iff.mp hq
    have hS : (meanFieldCov σ).PosDef := posDef_meanFieldCov fun i ↦ (hσ i).ne'
    have hlb (b) : ENNReal.ofReal (1 * (μ 0 - b) ^ 2) ≤ D (meanFieldGaussian μ σ) (mfUnit b) := by
      dsimp only [D]; rw [mfUnit, meanFieldGaussian_def, meanFieldGaussian_def, mfCov_one,
        TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two hS .one]
      have h0 := TauCeti.gaussianWassersteinSq_nonneg hS Matrix.PosSemidef.one 0 0
      rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero] at h0
      rw [TauCeti.gaussianWassersteinSq_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      exact ENNReal.ofReal_le_ofReal (by simp [Real.norm_eq_abs, sq_abs] at h0 ⊢; linarith)
    dsimp only [D, pStar]; rw [w2Sq_mfUnit, w2Sq_mfUnit]
    refine le_trans (b := ENNReal.ofReal (globalWeight lam) * ENNReal.ofReal (1 * (μ 0 - 1) ^ 2) +
        ENNReal.ofReal (localWeight lam) * ENNReal.ofReal (1 * (μ 0 - 0) ^ 2)) ?_
      (add_le_add (by have := hlb 1; gcongr) (by have := hlb 0; gcongr))
    rw [weighted_le_iff_toReal hlam nt nt nt nt]
    simp only [one_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    have hw := inv_mul_cancel₀ (by linarith : lam + 1 ≠ 0); rw [← globalWeight_apply] at hw
    nlinarith [sq_nonneg (μ 0 - globalWeight lam)]
  · have hcont : ContinuousAt (fun lam : ℝ ↦ ((lam + 1)⁻¹) ^ 2) 0 := by fun_prop (disch := norm_num)
    have hd (lam : ℝ) : (D (pStar lam) (mfUnit 0)).toReal = (lam + 1)⁻¹ ^ 2 := by
      dsimp only [D]; rw [show pStar lam = mfUnit (globalWeight lam) from rfl, w2Sq_mfUnit]
      simp only [globalWeight_apply, sub_zero, inv_pow, one_mul, ENNReal.toReal_ofReal_eq_iff,
        inv_nonneg]; positivity
    simpa [hd] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### 6. Non-degenerate duality witnesses -/

section NonDegenerateWitnesses

private lemma convexOn_norm_sq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) : ConvexOn ℝ Set.univ (fun q : F ↦ ‖q - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖(a • x + b • y) - c‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    have hsplit : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hsplit]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have h2 : ‖(a • x + b • y) - c‖ ^ 2 ≤ (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by positivity
  have hid : a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 =
      a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by
    calc
      a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - (a * ‖x - c‖ + b * ‖y - c‖) ^ 2
          = a * (1 - a) * ‖x - c‖ ^ 2 + b * (1 - b) * ‖y - c‖ ^ 2 -
              2 * a * b * ‖x - c‖ * ‖y - c‖ := by ring
      _ = a * b * ‖x - c‖ ^ 2 + b * a * ‖y - c‖ ^ 2 - 2 * a * b * ‖x - c‖ * ‖y - c‖ := by
          rw [show (1 - a : ℝ) = b by linarith, show (1 - b : ℝ) = a by linarith]
      _ = a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by ring
  linarith

private lemma hasFDerivAt_norm_sq_sub' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (c x : F) :
    HasFDerivAt (fun q : F ↦ ‖q - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff (v : F) : ‖x + v - c‖ ^ 2 - ‖x - c‖ ^ 2 - (2 • innerSL ℝ (x - c)) v = ‖v‖ ^ 2 := by
    rw [show x + v - c = (x - c) + v by abel, norm_add_sq_real]
    simp only [smul_apply, innerSL_apply_apply]
    ring
  simp_rw [hdiff]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : F) hε] with v hv
  rw [mem_ball_zero_iff] at hv
  rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)

private lemma e2_norm_sq_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Non-degenerate joint witness for real convex KKT and Lagrangian projection–barycenter
duality on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_realConvexKKT_witness :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ ‖x - y‖ ^ 2
    let p_g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let p_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let r_k : ℝ := 2
    let lam : ℝ := 1
    let pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    p_g ≠ p_k ∧ pStar ≠ p_g ∧ pStar ≠ p_k ∧ 0 < r_k ∧ r_k < d p_g p_k ∧ 0 < lam ∧
      Convex ℝ M ∧ ConvexOn ℝ M (fun q ↦ d q p_g) ∧ ConvexOn ℝ M (fun q ↦ d q p_k) ∧ M ∈ 𝓝 pStar ∧
      ∃ (f_g' f_k' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
        HasFDerivAt (fun q ↦ d q p_g) f_g' pStar ∧
        HasFDerivAt (fun q ↦ d q p_k) f_k' pStar ∧
        IsRealProjectionSolution d M p_g p_k r_k pStar ∧
        TauCeti.IsLagrangianSaddleOn M (fun q ↦ d q p_g) (fun _ : Fin 2 ↦ fun q ↦ d q p_k - r_k)
          pStar (fun _ ↦ lam / 2) ∧
        TauCeti.IsKKTPairOn M (fun q ↦ d q p_g) (fun _ : Fin 2 ↦ fun q ↦ d q p_k - r_k)
          f_g' (fun _ ↦ f_k') pStar (fun _ ↦ lam / 2) ∧
        globalWeight lam • f_g' + localWeight lam • f_k' = 0 ∧
        IsRealTwoPointBarycenter d M p_g p_k (globalWeight lam) (localWeight lam) pStar ∧
        d pStar p_k = r_k := by
  intro M d p_g p_k r_k lam pStar
  have hne_gk : p_g ≠ p_k := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [p_g, p_k] at h0
  have hne_sg : pStar ≠ p_g := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [pStar, p_g] at h0
  have hne_sk : pStar ≠ p_k := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [pStar, p_k] at h0
  have hd_gk : d p_g p_k = 8 := by
    dsimp only [d]; rw [e2_norm_sq_sub]; simp [p_g, p_k]; norm_num
  have hd_sk : d pStar p_k = r_k := by
    dsimp only [d, r_k]; rw [e2_norm_sq_sub]; simp [pStar, p_k]; norm_num
  have hd_sg : d pStar p_g = 2 := by
    dsimp only [d]; rw [e2_norm_sq_sub]; simp [pStar, p_g]; norm_num
  have hM : Convex ℝ M := convex_univ
  have hd_g : ConvexOn ℝ M (fun q ↦ d q p_g) := convexOn_norm_sq_sub p_g
  have hd_k : ConvexOn ℝ M (fun q ↦ d q p_k) := convexOn_norm_sq_sub p_k
  have hM_nhds : M ∈ 𝓝 pStar := Filter.univ_mem
  have hbary : IsRealTwoPointBarycenter d M p_g p_k (globalWeight lam) (localWeight lam) pStar := by
    refine isRealTwoPointBarycenter_iff.mpr ⟨mem_univ pStar, isMinOn_iff.mpr fun q _ ↦ ?_⟩
    have hq : d q p_g + d q p_k = 2 * d q pStar + 4 := by
      dsimp only [d]; rw [e2_norm_sq_sub, e2_norm_sq_sub, e2_norm_sq_sub]
      simp only [p_g, p_k, pStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hnn : 0 ≤ d q pStar := sq_nonneg _
    simp only [globalWeight_apply, localWeight_apply, lam, hd_sg, hd_sk, r_k]
    linarith
  have hsad : TauCeti.IsLagrangianSaddleOn M (fun q ↦ d q p_g)
      (fun _ : Fin 2 ↦ fun q ↦ d q p_k - r_k) pStar (fun _ ↦ lam / 2) := by
    rw [TauCeti.isLagrangianSaddleOn_iff_feasible_compl, TauCeti.mem_ineqFeasibleSet_iff]
    refine ⟨⟨mem_univ pStar, fun _ ↦ by linarith [hd_sk]⟩, fun _ ↦ by norm_num [lam],
      fun _ ↦ by simp [hd_sk], fun q _ ↦ ?_⟩
    have hmin := (isMinOn_iff.mp (isRealTwoPointBarycenter_iff.mp hbary).2) q (mem_univ q)
    simp only [TauCeti.ineqLagrangian_def, Fin.sum_univ_two, globalWeight_apply, localWeight_apply,
      lam] at hmin ⊢
    linarith [hd_sk]
  have hproj : IsRealProjectionSolution d M p_g p_k r_k pStar := by
    refine isRealProjectionSolution_iff.mpr ⟨mem_realLocalSphere_iff.mpr ⟨mem_univ pStar, hd_sk.le⟩,
      isMinOn_iff.mpr fun q hq ↦ ?_⟩
    have hq_feas : q ∈ TauCeti.ineqFeasibleSet M (fun _ : Fin 2 ↦ fun q ↦ d q p_k - r_k) :=
      TauCeti.mem_ineqFeasibleSet_iff.mpr ⟨(mem_realLocalSphere_iff.mp hq).1,
        fun _ ↦ sub_nonpos.mpr (mem_realLocalSphere_iff.mp hq).2⟩
    exact (isMinOn_iff.mp (TauCeti.isMinOn_of_isLagrangianSaddleOn hsad)) q hq_feas
  let f_g' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := 2 • innerSL ℝ (pStar - p_g)
  let f_k' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := 2 • innerSL ℝ (pStar - p_k)
  have hf_g' : HasFDerivAt (fun q ↦ d q p_g) f_g' pStar := hasFDerivAt_norm_sq_sub' p_g pStar
  have hf_k' : HasFDerivAt (fun q ↦ d q p_k) f_k' pStar := hasFDerivAt_norm_sq_sub' p_k pStar
  have hstat : globalWeight lam • f_g' + localWeight lam • f_k' = 0 :=
    (weighted_stationarity_iff_isRealTwoPointBarycenter hM hd_g hd_k hM_nhds
      hf_g' hf_k' (by norm_num [lam])).mpr hbary
  have hkkt : TauCeti.IsKKTPairOn M (fun q ↦ d q p_g) (fun _ : Fin 2 ↦ fun q ↦ d q p_k - r_k)
      f_g' (fun _ ↦ f_k') pStar (fun _ ↦ lam / 2) :=
    (TauCeti.isLagrangianSaddleOn_iff_isKKTPairOn hM hd_g
      (fun _ ↦ convexOn_sub_const hd_k r_k) hf_g'.hasFDerivWithinAt
      (fun _ ↦ by simpa using hf_k'.hasFDerivWithinAt.sub_const r_k)).mp hsad
  exact ⟨hne_gk, hne_sg, hne_sk, by norm_num [r_k], by linarith [show (r_k : ℝ) =
    2 from rfl, hd_gk],
    by norm_num [lam], hM, hd_g, hd_k, hM_nhds,
    ⟨f_g', f_k', hf_g', hf_k', hproj, hsad, hkkt, hstat, hbary, hd_sk⟩⟩

private lemma klDiv_bool_bernoulli (q : Measure Bool) [IsProbabilityMeasure q] {a b : ℝ}
    (h : 0 < a ∧ 0 < b ∧ a + b = 1) :
    klDiv q (bern a b) = ENNReal.ofReal
      (q.real {false} * Real.log (q.real {false} / a) +
        q.real {true} * Real.log (q.real {true} / b)) := by
  have : IsProbabilityMeasure (bern a b) := isProb_bern ⟨h.1.le, h.2.1.le, h.2.2⟩
  have hqν : q ≪ bern a b := fun s hs ↦ by
    have h0 {x} (hx : x ∈ s) := measure_mono_null (singleton_subset_iff.mpr hx) hs
    have hf : false ∉ s := fun hm ↦ (by simp [bern, h.1] : bern a b {false} ≠ 0) (h0 hm)
    have ht : true ∉ s := fun hm ↦ (by simp [bern, h.2.1] : bern a b {true} ≠ 0) (h0 hm)
    rw [show s = ∅ by ext x; cases x <;> simp [hf, ht]]; simp
  have hrn (x : Bool) (c : ℝ) (hc : 0 < c) (hνx : bern a b {x} = ENNReal.ofReal c) :
      (q.rnDeriv (bern a b) x).toReal = q.real {x} / c := by
    have hx : (bern a b).withDensity (q.rnDeriv (bern a b)) {x} = q {x} := by
      rw [Measure.withDensity_rnDeriv_eq q (bern a b) hqν]
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, hνx] at hx
    have hto := congrArg ENNReal.toReal hx
    rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hto
    rw [Measure.real, ← hto, mul_div_cancel_left₀ _ hc.ne']
  have hint : Integrable (llr q (bern a b)) q := by
    refine Integrable.of_bound (measurable_llr q (bern a b)).aestronglyMeasurable
      (|llr q (bern a b) false| + |llr q (bern a b) true|)
      (Eventually.of_forall fun x ↦ ?_)
    cases x <;> simp only [Real.norm_eq_abs] <;> linarith [abs_nonneg (llr q (bern a b) false),
      abs_nonneg (llr q (bern a b) true)]
  rw [InformationTheory.klDiv_of_ac_of_integrable hqν hint]
  congr 1
  have h1 : (bern a b).real univ = 1 := probReal_univ
  have h2 : q.real univ = 1 := probReal_univ
  rw [h1, h2, add_sub_cancel_right, integral_fintype hint, Fintype.sum_bool, add_comm]
  simp only [smul_eq_mul, llr_def]
  rw [hrn false a h.1 (by simp [bern]), hrn true b h.2.1 (by simp [bern])]

private lemma mul_log_quarter_three_quarters {u : ℝ} (hu : 0 ≤ u) :
    u * Real.log (u / (1 / 4)) + u * Real.log (u / (3 / 4)) =
      2 * (u * Real.log (u / (1 / 2))) + u * Real.log (4 / 3) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rw [Real.log_div hu_pos.ne' (by norm_num), Real.log_div hu_pos.ne' (by norm_num),
      Real.log_div hu_pos.ne' (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

private lemma sub_le_mul_log_div {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    u - c ≤ u * Real.log (u / c) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_sub, zero_div, Real.log_zero, mul_zero, Left.neg_nonpos_iff]; exact hc.le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hc hu_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hu_pos.ne', mul_one, ← inv_div, Real.log_inv, mul_neg] at hmul
    linarith

private lemma bernoulli_kl_nonneg {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    0 ≤ (1 - t) * Real.log ((1 - t) / a) + t * Real.log (t / b) := by
  linarith [sub_le_mul_log_div (sub_nonneg.mpr ht1) ha, sub_le_mul_log_div ht0 hb]

/-- Non-degenerate joint witness for extended-value `klDiv` projection–barycenter duality on
probability measures over `Bool`. -/
theorem exists_extendedProjectionDuality_witness :
    let M : Set (Measure Bool) := {μ | IsProbabilityMeasure μ}
    let p_k : Measure Bool := ENNReal.ofReal (3 / 4) • Measure.dirac false +
      ENNReal.ofReal (1 / 4) • Measure.dirac true
    let p_g : Measure Bool := ENNReal.ofReal (1 / 4) • Measure.dirac false +
      ENNReal.ofReal (3 / 4) • Measure.dirac true
    let pStar : Measure Bool := ENNReal.ofReal (1 / 2) • Measure.dirac false +
      ENNReal.ofReal (1 / 2) • Measure.dirac true
    let r_k : ℝ := (1 / 2) * Real.log (4 / 3)
    IsFirstArgConvex klDiv M ∧ p_g ∈ M ∧ p_k ∈ M ∧ p_g ≠ p_k ∧ pStar ≠ p_g ∧ pStar ≠ p_k ∧
      0 < r_k ∧ ENNReal.ofReal r_k < klDiv p_g p_k ∧ klDiv p_g p_k ≠ ⊤ ∧ klDiv p_k p_g ≠ ⊤ ∧
      IsProjectionSolution klDiv M p_g p_k r_k pStar ∧
      IsTwoPointBarycenter klDiv M p_g p_k (globalWeight 1) (localWeight 1) pStar ∧
      klDiv pStar p_k = ENNReal.ofReal r_k := by
  intro M p_k p_g pStar r_k
  have nt {r} := @ENNReal.ofReal_ne_top r
  have hp_k : p_k ∈ M := isProb_bern (by norm_num)
  have hp_g : p_g ∈ M := isProb_bern (by norm_num)
  have hpStar : pStar ∈ M := isProb_bern (by norm_num)
  have hkt : p_k.real {true} = 1 / 4 := bern_t (3 / 4) (1 / 4) (by norm_num)
  have hgt : p_g.real {true} = 3 / 4 := bern_t (1 / 4) (3 / 4) (by norm_num)
  have hst : pStar.real {true} = 1 / 2 := bern_t (1 / 2) (1 / 2) (by norm_num)
  have hne_gk : p_g ≠ p_k := fun h ↦ by
    have h0 := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h; linarith
  have hne_sg : pStar ≠ p_g := fun h ↦ by
    have h0 := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h; linarith
  have hne_sk : pStar ≠ p_k := fun h ↦ by
    have h0 := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h; linarith
  have hr_pos : 0 < r_k := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hq_sum (q : Measure Bool) (hq : q ∈ M) : q.real {false} = 1 - q.real {true} := by
    have : IsProbabilityMeasure q := hq
    have h1 : q.real {false} + q.real {true} = 1 := by
      rw [← measureReal_union (by simp) (measurableSet_singleton true),
        show ({false} ∪ {true} : Set Bool) = univ by ext x; cases x <;> simp, probReal_univ]
    linarith
  have hkl_pk (q : Measure Bool) (hq : q ∈ M) : klDiv q p_k = ENNReal.ofReal
      ((1 - q.real {true}) * Real.log ((1 - q.real {true}) / (3 / 4)) +
        q.real {true} * Real.log (q.real {true} / (1 / 4))) := by
    have : IsProbabilityMeasure q := hq
    rw [@klDiv_bool_bernoulli q hq (3 / 4) (1 / 4) (by norm_num), hq_sum q hq]
  have hkl_pg (q : Measure Bool) (hq : q ∈ M) : klDiv q p_g = ENNReal.ofReal
      ((1 - q.real {true}) * Real.log ((1 - q.real {true}) / (1 / 4)) +
        q.real {true} * Real.log (q.real {true} / (3 / 4))) := by
    have : IsProbabilityMeasure q := hq
    rw [@klDiv_bool_bernoulli q hq (1 / 4) (3 / 4) (by norm_num), hq_sum q hq]
  have hkl_pStar (q : Measure Bool) (hq : q ∈ M) : klDiv q pStar = ENNReal.ofReal
      ((1 - q.real {true}) * Real.log ((1 - q.real {true}) / (1 / 2)) +
        q.real {true} * Real.log (q.real {true} / (1 / 2))) := by
    have : IsProbabilityMeasure q := hq
    rw [@klDiv_bool_bernoulli q hq (1 / 2) (1 / 2) (by norm_num), hq_sum q hq]
  have hkl_star_k : klDiv pStar p_k = ENNReal.ofReal r_k := by
    rw [hkl_pk pStar hpStar, hst]
    congr 1
    rw [show (1 - (1 / 2 : ℝ)) / (3 / 4) = 2 / 3 by norm_num,
      show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    dsimp only [r_k]
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hkl_star_g : klDiv pStar p_g = ENNReal.ofReal r_k := by
    rw [hkl_pg pStar hpStar, hst]
    congr 1
    rw [show (1 - (1 / 2 : ℝ)) / (1 / 4) = 2 by norm_num,
      show (1 / 2 : ℝ) / (3 / 4) = 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    dsimp only [r_k]
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hkl_gk : klDiv p_g p_k = ENNReal.ofReal ((1 / 2) * Real.log 3) := by
    rw [hkl_pk p_g hp_g, hgt]
    congr 1
    rw [show (1 - (3 / 4 : ℝ)) / (3 / 4) = 3⁻¹ by norm_num,
      show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num, Real.log_inv]
    ring
  have hkl_kg : klDiv p_k p_g = ENNReal.ofReal ((1 / 2) * Real.log 3) := by
    rw [hkl_pg p_k hp_k, hkt]
    congr 1
    rw [show (1 - (1 / 4 : ℝ)) / (1 / 4) = 3 by norm_num,
      show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
    ring
  have hr_lt : ENNReal.ofReal r_k < klDiv p_g p_k := by
    rw [hkl_gk, ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  have hbary : IsTwoPointBarycenter klDiv M p_g p_k (globalWeight 1) (localWeight 1) pStar := by
    refine isTwoPointBarycenter_iff.mpr ⟨hpStar, fun q hq ↦ ?_⟩
    rw [hkl_star_g, hkl_star_k, hkl_pg q hq, hkl_pk q hq,
      weighted_le_iff_toReal zero_le_one nt nt nt nt]
    have hq_nn : 0 ≤ q.real {true} := measureReal_nonneg
    have hq_le1 : q.real {true} ≤ 1 := by
      linarith [hq_sum q hq, (measureReal_nonneg : 0 ≤ q.real {false})]
    have hq_sub_nn : 0 ≤ 1 - q.real {true} := sub_nonneg.mpr hq_le1
    have hnn_star := bernoulli_kl_nonneg hq_nn hq_le1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hnn_pg := bernoulli_kl_nonneg hq_nn hq_le1 (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    have hnn_pk := bernoulli_kl_nonneg hq_nn hq_le1 (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    rw [ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal hnn_pg, ENNReal.toReal_ofReal hnn_pk]
    simp only [one_mul]
    have hid := congrArg₂ (· + ·) (mul_log_quarter_three_quarters hq_sub_nn)
      (mul_log_quarter_three_quarters hq_nn)
    have hsum : (1 - q.real {true}) * Real.log (4 / 3) + q.real {true} * Real.log (4 / 3) =
        2 * r_k := by dsimp only [r_k]; ring
    linarith
  have htoReal_star_k : (klDiv pStar p_k).toReal = r_k := by
    rw [hkl_star_k, ENNReal.toReal_ofReal hr_pos.le]
  have hproj : IsProjectionSolution klDiv M p_g p_k r_k pStar := by
    simpa [htoReal_star_k] using
      twoPointBarycenter_imp_projection zero_le_one (by rw [hkl_star_k]; exact nt) hbary
  have : IsProbabilityMeasure p_g := hp_g
  have hact := (boundary_active_of_twoPointBarycenter hp_g (klDiv_self p_g)
    (fun q hq h0 ↦ by have : IsProbabilityMeasure q := hq; exact klDiv_eq_zero_iff.mp h0)
    hr_lt (mem_localSphere_iff.mpr ⟨hpStar, hkl_star_k.le⟩) zero_le_one
    (by simp [htoReal_star_k]) hbary).2
  exact ⟨isFirstArgConvex_klDiv, hp_g, hp_k, hne_gk, hne_sg, hne_sk, hr_pos, hr_lt,
    by rw [hkl_gk]; exact nt, by rw [hkl_kg]; exact nt, hproj, hbary, hact⟩

end NonDegenerateWitnesses

end Papers.arxiv_2509_10132
end
