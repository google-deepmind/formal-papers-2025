module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Moujaes, Dmitri Kuzmin, and Christian Bäumer, "Realizability-preserving monolithic convex
limiting in continuous Galerkin discretizations of the M1 model of radiative transfer",
arXiv:2509.07689v1, https://arxiv.org/abs/2509.07689. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2509_07689.Model

/-!
# Hyperbolicity, Wave-Speed Bounds, and Boundary Structure of the $M_1$ Model

Formalization of the remaining Section 2 results of Paul Moujaes, Dmitri Kuzmin, and
Christian Bäumer, *Realizability-preserving monolithic convex limiting in continuous Galerkin
discretizations of the $M_1$ model of radiative transfer* (`arXiv:2509.07689v1`,
`main.tex`): Eddington factor bounds, smooth extension of the
$M_1$ flux to an open neighborhood of the realizable cone and its nonzero frontier, $d = 1$ moment
characterization on $S^0$, $2 \le d$ boundary $L^2$ rigidity, the directional flux Jacobian
Eq. (10), hyperbolicity with wave speeds bounded strictly below $1$ on
$\mathcal{R}_1$, and breakdown of diagonalizability on $\partial \mathcal{R}_1 \setminus \{0\}$.

## Main declarations

- **Eddington factor bounds & smooth flux extension**:
  `Papers.arxiv_2509_07689.eddingtonFactor_le_one`,
  `Papers.arxiv_2509_07689.sq_le_eddingtonFactor`,
  `Papers.arxiv_2509_07689.eddingtonTensor_eq_smooth_of_sq_le`,
  `Papers.arxiv_2509_07689.m1Flux_eq_smooth`,
  `Papers.arxiv_2509_07689.isOpen_m1FluxSmoothDomain`,
  `Papers.arxiv_2509_07689.realizableSet_subset_m1FluxSmoothDomain`,
  `Papers.arxiv_2509_07689.frontier_realizableSet_sdiff_zero_subset_m1FluxSmoothDomain`,
  `Papers.arxiv_2509_07689.contDiffOn_m1Flux`.
- **Boundary rigidity (`2 ≤ d`) and `d = 1` moment characterization**:
  `Papers.arxiv_2509_07689.ae_eq_zero_of_momentState_mem_frontier`,
  `Papers.arxiv_2509_07689.sphereMeasure_one_integral_eq`,
  `Papers.arxiv_2509_07689.momentState_mem_closedRealizableSet_fin_one`,
  `Papers.arxiv_2509_07689.momentState_mem_realizableSet_iff_fin_one`,
  `Papers.arxiv_2509_07689.momentState_mem_frontier_fin_one_iff`,
  `Papers.arxiv_2509_07689.exists_memLp_momentState_eq_fin_one`.
- **Directional flux Jacobian**: `Papers.arxiv_2509_07689.m1FluxJacobianCLM`,
  `Papers.arxiv_2509_07689.m1FluxJacobianMatrix`, `Papers.arxiv_2509_07689.hasFDerivAt_m1Flux`,
  `Papers.arxiv_2509_07689.fderiv_m1Flux`, `Papers.arxiv_2509_07689.differentiableAt_m1Flux`.
- **Hyperbolicity and wave-speed bound (`≤ 1`)**:
  `Papers.arxiv_2509_07689.exists_eigenbasis_fderiv_m1Flux`,
  `Papers.arxiv_2509_07689.iSup_eigenspace_fderiv_m1Flux_eq_top`,
  `Papers.arxiv_2509_07689.abs_eigenvalue_fderiv_m1Flux_lt_one`.
- **Breakdown of diagonalizability on `frontier (realizableSet d)`**:
  `Papers.arxiv_2509_07689.boundary_fderiv_m1Flux_sub_id_pow_three`,
  `Papers.arxiv_2509_07689.not_iSup_eigenspace_fderiv_m1Flux_eq_top_on_frontier`,
  `Papers.arxiv_2509_07689.not_exists_eigenbasis_fderiv_m1Flux_on_frontier`,
  `Papers.arxiv_2509_07689.jordan_witness_frontier_fin_one`.

## Source correspondence

- `main.tex` (`arXiv:2509.07689v1`), Section 2 (lines 186–340) and Section 3 (lines 348–373):
  - Line 302 (`f^2 ≤ χ(f) ≤ 1`): `eddingtonFactor_le_one`, `sq_le_eddingtonFactor`.
  - Lines 195–197, 307–318 (Eq. (9)), Remark 3 (lines 337–340):
    `ae_eq_zero_of_momentState_mem_frontier`, `sphereMeasure_one_integral_eq`,
    `momentState_mem_closedRealizableSet_fin_one`,
    `momentState_mem_realizableSet_iff_fin_one`, `momentState_mem_frontier_fin_one_iff`,
    `exists_memLp_momentState_eq_fin_one`.
  - Directional Jacobian Eq. (10) (lines 320–327, 371):
    `m1FluxJacobianCLM`, `m1FluxJacobianMatrix`, `hasFDerivAt_m1Flux`,
    `exists_eigenbasis_fderiv_m1Flux`, `iSup_eigenspace_fderiv_m1Flux_eq_top`,
    `abs_eigenvalue_fderiv_m1Flux_lt_one`.
  - Breakdown of diagonalizability on `∂R₁` (line 326):
    `boundary_fderiv_m1Flux_sub_id_pow_three`,
    `not_iSup_eigenspace_fderiv_m1Flux_eq_top_on_frontier`,
    `not_exists_eigenbasis_fderiv_m1Flux_on_frontier`, `jordan_witness_frontier_fin_one`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2509_07689

/-! ### 1. Eddington Factor Bounds and Smooth Flux Representation -/

/-- Upper bound `χ(f) ≤ 1` for `0 ≤ f ≤ 1`. -/
theorem eddingtonFactor_le_one {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    eddingtonFactor f ≤ 1 := by
  rcases eq_or_lt_of_le hf1 with rfl | hlt
  · simp
  · exact (eddingtonFactor_strict_bounds hf0 hlt).2.le

/-- Quadratic lower bound `f² ≤ χ(f)` for `0 ≤ f ≤ 1`. -/
theorem sq_le_eddingtonFactor {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    f ^ 2 ≤ eddingtonFactor f := by
  rcases eq_or_lt_of_le hf1 with rfl | hlt
  · simp
  · exact (eddingtonFactor_strict_bounds hf0 hlt).1.le

/-- Smooth form of `eddingtonTensor v` on `‖v‖ ^ 2 ≤ 4 / 3`, extending `eddingtonTensor_eq_smooth`
beyond the unit ball to a neighborhood of the closed unit ball. -/
theorem eddingtonTensor_eq_smooth_of_sq_le {d : ℕ} {v : Vec d} (hv : ‖v‖ ^ 2 ≤ 4 / 3) :
    eddingtonTensor v =
      ((Real.sqrt (4 - 3 * ‖v‖ ^ 2) - 1) / 3) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (3 / (2 + Real.sqrt (4 - 3 * ‖v‖ ^ 2))) •
          Matrix.of fun i j ↦ v.ofLp i * v.ofLp j := by
  have hχ : eddingtonFactor ‖v‖ = (5 - 2 * Real.sqrt (4 - 3 * ‖v‖ ^ 2)) / 3 :=
    eddingtonFactor_eq_sub hv
  ext i j
  simp only [eddingtonTensor_apply, eddingtonTensorWith_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, hχ]
  have hs_nn : 0 ≤ Real.sqrt (4 - 3 * ‖v‖ ^ 2) := Real.sqrt_nonneg _
  have hden : 2 + Real.sqrt (4 - 3 * ‖v‖ ^ 2) ≠ 0 := by linarith
  have hsq : Real.sqrt (4 - 3 * ‖v‖ ^ 2) ^ 2 = 4 - 3 * ‖v‖ ^ 2 :=
    Real.sq_sqrt (by linarith)
  by_cases hv0 : v = 0
  · subst hv0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, PiLp.zero_apply, add_zero]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    split_ifs <;> norm_num
  · have hn2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
    have hcoeff : (3 * ((5 - 2 * Real.sqrt (4 - 3 * ‖v‖ ^ 2)) / 3) - 1) / 2 / ‖v‖ ^ 2 =
        3 / (2 + Real.sqrt (4 - 3 * ‖v‖ ^ 2)) := by
      field_simp [hn2, hden]; nlinarith [hsq]
    rw [hcoeff]; ring

/-- Smooth singularity-free formula for `m1Flux u n` whenever `0 < u.1` and
`3 * ‖u.2‖ ^ 2 ≤ 4 * u.1 ^ 2`. -/
theorem m1Flux_eq_smooth {d : ℕ} {u : State d} (hu0 : 0 < u.1)
    (huR : 3 * ‖u.2‖ ^ 2 ≤ 4 * u.1 ^ 2) (n : Vec d) :
    m1Flux u n =
      (⟪u.2, n⟫_ℝ,
        ((Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2) - u.1) / 3) • n +
          (3 * ⟪u.2, n⟫_ℝ / (2 * u.1 + Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2))) • u.2) := by
  set v : Vec d := u.1⁻¹ • u.2
  have hu2_sq : 0 < u.1 ^ 2 := pow_pos hu0 2
  have hv_norm : ‖v‖ = u.1⁻¹ * ‖u.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le)]
  have hv_sq : ‖v‖ ^ 2 ≤ 4 / 3 := by
    rw [hv_norm, mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ hu2_sq (by norm_num)]
    linarith
  set R : ℝ := Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hsqrt_v : Real.sqrt (4 - 3 * ‖v‖ ^ 2) = R / u.1 := by
    have hsq : 4 - 3 * ‖v‖ ^ 2 = (R / u.1) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith), hv_norm, mul_pow, inv_pow]
      field_simp [hu0.ne']
    rw [hsq, Real.sqrt_sq (div_nonneg hR_nn hu0.le)]
  have hD := eddingtonTensor_eq_smooth_of_sq_le hv_sq
  rw [hsqrt_v] at hD
  have hS_pos : 0 < 2 * u.1 + R := by linarith
  have hden_v : 2 + R / u.1 ≠ 0 := by
    have : 2 + R / u.1 = (2 * u.1 + R) / u.1 := by field_simp [hu0.ne']
    rw [this]
    exact div_ne_zero hS_pos.ne' hu0.ne'
  refine Prod.ext (by simp only [m1Flux_fst]) ?_
  ext i
  rw [m1Flux_snd, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  change (secondMomentClosure u *ᵥ n.ofLp) i = _
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin d,
      secondMomentClosure u i j * n.ofLp j =
        (if i = j then ((R - u.1) / 3) * n.ofLp i else 0) +
          ((3 / (2 * u.1 + R)) * u.2.ofLp i) * (u.2.ofLp j * n.ofLp j) := fun j ↦ by
    rw [secondMomentClosure_apply, show u.1⁻¹ • u.2 = v from rfl, hD]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    have hvi : v.ofLp i = u.1⁻¹ * u.2.ofLp i := rfl
    have hvj : v.ofLp j = u.1⁻¹ * u.2.ofLp j := rfl
    rw [hvi, hvj]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [hu0.ne', hden_v, hS_pos.ne']
    · simp only [hij, ↓reduceIte, mul_zero, zero_add]
      field_simp [hu0.ne', hden_v, hS_pos.ne']
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i (fun _ ↦ ((R - u.1) / 3) * n.ofLp i)]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hinner : ∑ j : Fin d, u.2.ofLp j * n.ofLp j = ⟪u.2, n⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]; ring
  rw [hinner]
  field_simp [hS_pos.ne']

/-- The smooth-flux domain `{u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2}` is open. -/
theorem isOpen_m1FluxSmoothDomain (d : ℕ) :
    IsOpen {u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2} :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_const.mul (continuous_snd.norm.pow 2))
      (continuous_const.mul (continuous_fst.pow 2)))

/-- `realizableSet d` is contained in the open smooth-flux domain. -/
theorem realizableSet_subset_m1FluxSmoothDomain (d : ℕ) :
    realizableSet d ⊆ {u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2} := by
  intro u hu
  rw [mem_realizableSet] at hu
  refine ⟨hu.1, ?_⟩
  have hsq : ‖u.2‖ ^ 2 < u.1 ^ 2 := by nlinarith [norm_nonneg u.2, hu.1, hu.2]
  nlinarith [sq_nonneg u.1]

/-- The nonzero frontier `frontier (realizableSet d) \ {0}` is contained in the open smooth-flux
domain. -/
theorem frontier_realizableSet_sdiff_zero_subset_m1FluxSmoothDomain (d : ℕ) :
    frontier (realizableSet d) \ {0} ⊆ {u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2} := by
  intro u ⟨hufr, hne⟩
  rw [frontier_realizableSet] at hufr
  rcases hufr with ⟨hu0, hnorm⟩
  have hu0_pos : 0 < u.1 := by
    refine lt_of_le_of_ne hu0 fun h0 ↦ hne ?_
    have hn0 : ‖u.2‖ = 0 := by linarith
    exact Prod.ext h0.symm (norm_eq_zero.mp hn0)
  exact ⟨hu0_pos, by rw [hnorm]; nlinarith [hu0_pos]⟩

/-- `m1Flux (·) n` is `C^∞` (and analytic, `⊤`-smooth) on the open neighborhood
`{u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2}` of both `realizableSet d` and
`frontier (realizableSet d) \ {0}`. -/
theorem contDiffOn_m1Flux (d : ℕ) (n : Vec d) :
    ContDiffOn ℝ ⊤ (fun u ↦ m1Flux u n)
      {u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2} := by
  let U : Set (State d) := {u | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2}
  let g : State d → ℝ := fun u ↦ 4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2
  let R : State d → ℝ := fun u ↦ Real.sqrt (g u)
  let Φ : State d → State d := fun u ↦
    (⟪u.2, n⟫_ℝ, ((R u - u.1) / 3) • n + (3 * ⟪u.2, n⟫_ℝ / (2 * u.1 + R u)) • u.2)
  have hg_smooth : ContDiffOn ℝ ⊤ g U :=
    ((contDiff_const.mul (contDiff_fst.pow 2)).sub
      (contDiff_const.mul (contDiff_snd.norm_sq ℝ))).contDiffOn
  have hR_smooth : ContDiffOn ℝ ⊤ R U :=
    hg_smooth.sqrt fun u hu ↦ by dsimp [g]; linarith [hu.2]
  have hinner_smooth : ContDiffOn ℝ ⊤ (fun u : State d ↦ ⟪u.2, n⟫_ℝ) U :=
    (contDiff_snd.inner ℝ contDiff_const).contDiffOn
  have hS_smooth : ContDiffOn ℝ ⊤ (fun u : State d ↦ 2 * u.1 + R u) U :=
    (contDiff_const.mul contDiff_fst).contDiffOn.add hR_smooth
  have hS_ne : ∀ u ∈ U, 2 * u.1 + R u ≠ 0 := fun u hu ↦ by
    have hR_nn : 0 ≤ R u := Real.sqrt_nonneg _
    linarith [hu.1]
  have hΦ_smooth : ContDiffOn ℝ ⊤ Φ U := by
    refine hinner_smooth.prodMk ?_
    have ha : ContDiffOn ℝ ⊤ (fun u : State d ↦ (R u - u.1) / 3) U :=
      (hR_smooth.sub contDiff_fst.contDiffOn).div_const 3
    have hb : ContDiffOn ℝ ⊤ (fun u : State d ↦ 3 * ⟪u.2, n⟫_ℝ / (2 * u.1 + R u)) U :=
      (contDiffOn_const.mul hinner_smooth).div hS_smooth hS_ne
    exact (ha.smul contDiffOn_const).add (hb.smul contDiff_snd.contDiffOn)
  exact hΦ_smooth.congr fun u hu ↦ m1Flux_eq_smooth hu.1 hu.2.le n

/-! ### 2. Boundary Rigidity (`2 ≤ d`) and `d = 1` Moment Characterization -/

/-- For `2 ≤ d`, any nonnegative `L²(S^{d-1})` distribution whose moment state lies on
`frontier (realizableSet d)` must vanish almost everywhere (Remark 3 of `arXiv:2509.07689`). -/
theorem ae_eq_zero_of_momentState_mem_frontier {d : ℕ} (hd : 2 ≤ d)
    {ψ : KineticTransport.UnitSphere d → ℝ}
    (hL2 : MemLp ψ 2 (KineticTransport.sphereMeasure d))
    (hnn : ∀ᵐ Ω ∂KineticTransport.sphereMeasure d, 0 ≤ ψ Ω)
    (hfr : momentState ψ ∈ frontier (realizableSet d)) :
    ψ =ᵐ[KineticTransport.sphereMeasure d] 0 := by
  set μ := KineticTransport.sphereMeasure d
  have hnot : momentState ψ ∉ realizableSet d := by
    have hfr' := hfr
    rw [frontier, (isOpen_realizableSet d).interior_eq] at hfr'
    exact hfr'.2
  have hnot_pos : ¬ (0 < ∫ Ω, |ψ Ω| ∂μ) :=
    fun hpos ↦ hnot (momentState_mem_realizableSet hd hL2 hnn hpos)
  have hint : Integrable (fun Ω ↦ |ψ Ω|) μ := (hL2.integrable one_le_two).abs
  have h0 : ∫ Ω, |ψ Ω| ∂μ = 0 :=
    le_antisymm (not_lt.mp hnot_pos) (integral_nonneg fun _ ↦ abs_nonneg _)
  have habs_ae : (fun Ω ↦ |ψ Ω|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hint).mp h0
  exact habs_ae.mono fun Ω hΩ ↦ abs_eq_zero.mp hΩ

private lemma vec_one_norm_eq_abs (v : Vec 1) : ‖v‖ = |v.ofLp 0| := by
  have hsq : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rw [← Real.sqrt_sq (norm_nonneg v), hsq, Real.sqrt_sq_eq_abs]

private lemma unitSphere_one_eq_or_eq (u : KineticTransport.UnitSphere 1) :
    u = ⟨EuclideanSpace.single 0 1, by simp⟩ ∨
      u = ⟨-EuclideanSpace.single 0 1, by simp⟩ := by
  have h1 : |u.1.ofLp 0| = 1 := by
    rw [← vec_one_norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2]
  rcases (abs_eq zero_le_one).mp h1 with h1 | h1
  · left; exact Subtype.ext (by ext j; fin_cases j; simpa using h1)
  · right; exact Subtype.ext (by ext j; fin_cases j; simpa using h1)

private lemma unitSphere_one_univ_eq :
    (Set.univ : Set (KineticTransport.UnitSphere 1)) =
      {⟨EuclideanSpace.single 0 1, by simp⟩} ∪ {⟨-EuclideanSpace.single 0 1, by simp⟩} := by
  ext u
  simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]
  exact unitSphere_one_eq_or_eq u

private lemma unitSphere_one_pos_ne_neg :
    (⟨EuclideanSpace.single 0 1, by simp⟩ : KineticTransport.UnitSphere 1) ≠
      ⟨-EuclideanSpace.single 0 1, by simp⟩ := fun h ↦ by
  have := congrArg (fun x : KineticTransport.UnitSphere 1 ↦ x.1.ofLp 0) h
  norm_num at this

/-- Exact two-point evaluation of `sphereMeasure 1`-integrals on `S⁰ = {-1, 1} ⊆ ℝ¹`. -/
theorem sphereMeasure_one_integral_eq (g : KineticTransport.UnitSphere 1 → ℝ) :
    ∫ u, g u ∂KineticTransport.sphereMeasure 1 =
      g ⟨EuclideanSpace.single 0 1, by simp⟩ + g ⟨-EuclideanSpace.single 0 1, by simp⟩ := by
  let e₀ : KineticTransport.UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg_e₀ : KineticTransport.UnitSphere 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hne : e₀ ≠ neg_e₀ := unitSphere_one_pos_ne_neg
  have huniv : (Set.univ : Set (KineticTransport.UnitSphere 1)) = {e₀} ∪ {neg_e₀} :=
    unitSphere_one_univ_eq
  have hmeas_eq : KineticTransport.sphereMeasure 1 {e₀} =
      KineticTransport.sphereMeasure 1 {neg_e₀} := by
    let negE : Vec 1 ≃ₗᵢ[ℝ] Vec 1 := LinearIsometryEquiv.neg ℝ
    rw [← show negE.unitSphereEquiv ⁻¹' {neg_e₀} = {e₀} by
      ext u; simp [negE, e₀, neg_e₀, Subtype.ext_iff]]
    exact (KineticTransport.measurePreserving_unitSphereEquiv negE).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet
  have hmeas_e₀ : KineticTransport.sphereMeasure 1 {e₀} = 1 := by
    have htot : KineticTransport.sphereMeasure 1 Set.univ = 2 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
        show (KineticTransport.sphereMeasure 1 Set.univ).toReal = 2 by
          simpa [KineticTransport.sphereArea_def, Measure.real] using
            KineticTransport.sphereArea_one]
      norm_num
    rw [huniv, measure_union (disjoint_singleton.mpr hne) (measurableSet_singleton _),
      ← hmeas_eq, ← two_mul] at htot
    have hr := congrArg ENNReal.toReal htot
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
      show (KineticTransport.sphereMeasure 1 {e₀}).toReal = 1 by linarith, ENNReal.ofReal_one]
  rw [← setIntegral_univ, huniv,
    setIntegral_union (disjoint_singleton.mpr hne) (measurableSet_singleton _)
      integrableOn_singleton integrableOn_singleton,
    integral_singleton, integral_singleton, Measure.real, Measure.real, ← hmeas_eq, hmeas_e₀]
  simp [e₀, neg_e₀]

private lemma integrable_unitSphere_one (ψ : KineticTransport.UnitSphere 1 → ℝ) :
    Integrable ψ (KineticTransport.sphereMeasure 1) := by
  rw [← integrableOn_univ, unitSphere_one_univ_eq]
  exact IntegrableOn.union integrableOn_singleton integrableOn_singleton

private lemma memLp_unitSphere_one (ψ : KineticTransport.UnitSphere 1 → ℝ) :
    MemLp ψ 2 (KineticTransport.sphereMeasure 1) := by
  let e₀ : KineticTransport.UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg_e₀ : KineticTransport.UnitSphere 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  let aff : KineticTransport.UnitSphere 1 → ℝ :=
    fun Ω ↦ ((ψ e₀ + ψ neg_e₀) + (ψ e₀ - ψ neg_e₀) * Ω.1.ofLp 0) / 2
  have heq : ψ = aff := by
    ext Ω
    rcases unitSphere_one_eq_or_eq Ω with rfl | rfl
    · simp [aff, e₀]
    · simp [aff, neg_e₀]; ring
  have hcont : Continuous ψ := by
    rw [heq]
    have hcoord : Continuous fun Ω : KineticTransport.UnitSphere 1 ↦ Ω.1.ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val
    exact (continuous_const.add (continuous_const.mul hcoord)).div_const 2
  exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma ae_sphereMeasure_one_iff (P : KineticTransport.UnitSphere 1 → Prop) :
    (∀ᵐ Ω ∂KineticTransport.sphereMeasure 1, P Ω) ↔ ∀ Ω, P Ω := by
  refine ⟨fun h Ω ↦ ?_, fun h ↦ ae_of_all _ h⟩
  let e₀ : KineticTransport.UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg_e₀ : KineticTransport.UnitSphere 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hmeas_eq : KineticTransport.sphereMeasure 1 {e₀} =
      KineticTransport.sphereMeasure 1 {neg_e₀} := by
    let negE : Vec 1 ≃ₗᵢ[ℝ] Vec 1 := LinearIsometryEquiv.neg ℝ
    rw [← show negE.unitSphereEquiv ⁻¹' {neg_e₀} = {e₀} by
      ext u; simp [negE, e₀, neg_e₀, Subtype.ext_iff]]
    exact (KineticTransport.measurePreserving_unitSphereEquiv negE).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet
  have hmeas_pos : ∀ q : KineticTransport.UnitSphere 1,
      KineticTransport.sphereMeasure 1 {q} ≠ 0 := by
    intro q hq
    have hboth : KineticTransport.sphereMeasure 1 {e₀} = 0 ∧
        KineticTransport.sphereMeasure 1 {neg_e₀} = 0 := by
      rcases unitSphere_one_eq_or_eq q with rfl | rfl
      · exact ⟨hq, hmeas_eq.symm.trans hq⟩
      · exact ⟨hmeas_eq.trans hq, hq⟩
    have h0 : KineticTransport.sphereMeasure 1 Set.univ = 0 := by
      rw [unitSphere_one_univ_eq, measure_union
          (disjoint_singleton.mpr unitSphere_one_pos_ne_neg) (measurableSet_singleton _),
        hboth.1, hboth.2, add_zero]
    have harea := KineticTransport.sphereArea_one
    rw [KineticTransport.sphereArea_def, Measure.real, h0] at harea
    norm_num at harea
  by_contra hP
  have hsub : {Ω} ⊆ {u | ¬ P u} := fun u hu ↦ by rw [mem_singleton_iff.mp hu]; exact hP
  exact hmeas_pos Ω (measure_mono_null hsub (ae_iff.mp h))

private lemma momentState_fin_one_coords (ψ : KineticTransport.UnitSphere 1 → ℝ) :
    (momentState ψ).1 =
      ψ ⟨EuclideanSpace.single 0 1, by simp⟩ + ψ ⟨-EuclideanSpace.single 0 1, by simp⟩ ∧
    (momentState ψ).2.ofLp 0 =
      ψ ⟨EuclideanSpace.single 0 1, by simp⟩ - ψ ⟨-EuclideanSpace.single 0 1, by simp⟩ := by
  refine ⟨?_, ?_⟩
  · rw [momentState_fst, KineticTransport.sphereZerothMoment_def, sphereMeasure_one_integral_eq]
  · have hψ : Integrable ψ (KineticTransport.sphereMeasure 1) := integrable_unitSphere_one ψ
    have hcoord : (momentState ψ).2.ofLp 0 =
        ⟪KineticTransport.sphereFirstMoment ψ, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
      rw [momentState_snd]
      simp [EuclideanSpace.inner_single_right]
    rw [hcoord, KineticTransport.inner_sphereFirstMoment hψ, sphereMeasure_one_integral_eq]
    simp [sub_eq_add_neg]

/-- Every `a.e.` nonnegative distribution on `S⁰` has moment state in `closedRealizableSet 1`. -/
theorem momentState_mem_closedRealizableSet_fin_one {ψ : KineticTransport.UnitSphere 1 → ℝ}
    (hnn : ∀ᵐ Ω ∂KineticTransport.sphereMeasure 1, 0 ≤ ψ Ω) :
    momentState ψ ∈ closedRealizableSet 1 := by
  rw [ae_sphereMeasure_one_iff] at hnn
  have hc := momentState_fin_one_coords ψ
  have h0 : 0 ≤ ψ ⟨EuclideanSpace.single 0 1, by simp⟩ := hnn _
  have h1 : 0 ≤ ψ ⟨-EuclideanSpace.single 0 1, by simp⟩ := hnn _
  rw [mem_closedRealizableSet, vec_one_norm_eq_abs, hc.1, hc.2]
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Complete `d = 1` realizability characterization: `momentState ψ ∈ realizableSet 1` if and
only if `ψ` is strictly positive on both points of `S⁰`. -/
theorem momentState_mem_realizableSet_iff_fin_one (ψ : KineticTransport.UnitSphere 1 → ℝ) :
    momentState ψ ∈ realizableSet 1 ↔ ∀ Ω, 0 < ψ Ω := by
  let e₀ : KineticTransport.UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg_e₀ : KineticTransport.UnitSphere 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hc := momentState_fin_one_coords ψ
  rw [mem_realizableSet, vec_one_norm_eq_abs, hc.1, hc.2]
  constructor
  · rintro ⟨_, hlt⟩ Ω
    rcases abs_lt.mp hlt with ⟨hl, hr⟩
    have ha : 0 < ψ e₀ := by linarith
    have hb : 0 < ψ neg_e₀ := by linarith
    rcases unitSphere_one_eq_or_eq Ω with rfl | rfl <;> assumption
  · intro hpos
    have ha : 0 < ψ e₀ := hpos e₀
    have hb : 0 < ψ neg_e₀ := hpos neg_e₀
    exact ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Complete `d = 1` frontier characterization: `momentState ψ ∈ frontier (realizableSet 1)` if
and only if `ψ` is nonnegative on `S⁰` and vanishes on at least one point of `S⁰` (covering both
`ψ ≡ 0` and Dirac deltas on `S⁰`). -/
theorem momentState_mem_frontier_fin_one_iff (ψ : KineticTransport.UnitSphere 1 → ℝ) :
    momentState ψ ∈ frontier (realizableSet 1) ↔ (∀ Ω, 0 ≤ ψ Ω) ∧ ∃ Ω, ψ Ω = 0 := by
  let e₀ : KineticTransport.UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg_e₀ : KineticTransport.UnitSphere 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hc := momentState_fin_one_coords ψ
  rw [frontier_realizableSet, mem_ofPred_eq, vec_one_norm_eq_abs, hc.1, hc.2]
  constructor
  · rintro ⟨_, heq⟩
    have hle : |ψ e₀ - ψ neg_e₀| ≤ ψ e₀ + ψ neg_e₀ := le_of_eq heq
    rcases abs_le.mp hle with ⟨hl, hr⟩
    have ha : 0 ≤ ψ e₀ := by linarith
    have hb : 0 ≤ ψ neg_e₀ := by linarith
    refine ⟨fun Ω ↦ ?_, ?_⟩
    · rcases unitSphere_one_eq_or_eq Ω with rfl | rfl <;> assumption
    · rcases le_total (ψ neg_e₀) (ψ e₀) with hba | hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at heq
        exact ⟨neg_e₀, by linarith⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at heq
        exact ⟨e₀, by linarith⟩
  · rintro ⟨hnn, Ω₀, hΩ₀⟩
    have ha : 0 ≤ ψ e₀ := hnn e₀
    have hb : 0 ≤ ψ neg_e₀ := hnn neg_e₀
    refine ⟨by linarith, ?_⟩
    rcases unitSphere_one_eq_or_eq Ω₀ with rfl | rfl
    · rw [hΩ₀, zero_sub, abs_neg, abs_of_nonneg hb, zero_add]
    · rw [hΩ₀, sub_zero, abs_of_nonneg ha, add_zero]

/-- Closed-cone `d = 1` moment realization: every state in `closedRealizableSet 1` (including
boundary states) is realized by a nonnegative `L²(S⁰)` distribution. -/
theorem exists_memLp_momentState_eq_closed_fin_one {u : State 1}
    (hu : u ∈ closedRealizableSet 1) :
    ∃ ψ : KineticTransport.UnitSphere 1 → ℝ,
      MemLp ψ 2 (KineticTransport.sphereMeasure 1) ∧
      (∀ Ω, 0 ≤ ψ Ω) ∧
      momentState ψ = u := by
  rw [mem_closedRealizableSet, vec_one_norm_eq_abs] at hu
  let ψ : KineticTransport.UnitSphere 1 → ℝ := fun Ω ↦ (u.1 + u.2.ofLp 0 * Ω.1.ofLp 0) / 2
  have hnn : ∀ Ω, 0 ≤ ψ Ω := fun Ω ↦ by
    rcases abs_le.mp hu.2 with ⟨hl, hr⟩
    rcases unitSphere_one_eq_or_eq Ω with rfl | rfl <;> dsimp [ψ] <;> simp <;> linarith
  have hm : momentState ψ = u := by
    have hc := momentState_fin_one_coords ψ
    refine Prod.ext ?_ (by
      ext i; fin_cases i
      change (momentState ψ).2.ofLp 0 = u.2.ofLp 0
      rw [hc.2]; simp [ψ]; ring)
    rw [hc.1]; simp [ψ]; ring
  exact ⟨ψ, memLp_unitSphere_one ψ, hnn, hm⟩

/-- Converse `d = 1` moment realization: every state in `realizableSet 1` is the moment state
of a nonnegative `L²(S⁰)` distribution with positive `L¹` norm. -/
theorem exists_memLp_momentState_eq_fin_one {u : State 1} (hu : u ∈ realizableSet 1) :
    ∃ ψ : KineticTransport.UnitSphere 1 → ℝ,
      MemLp ψ 2 (KineticTransport.sphereMeasure 1) ∧
      (∀ Ω, 0 ≤ ψ Ω) ∧
      (0 < ∫ Ω, |ψ Ω| ∂KineticTransport.sphereMeasure 1) ∧
      momentState ψ = u := by
  obtain ⟨ψ, hLp, hnn, hm⟩ :=
    exists_memLp_momentState_eq_closed_fin_one (realizableSet_subset_closedRealizableSet 1 hu)
  refine ⟨ψ, hLp, hnn, ?_, hm⟩
  rw [show (fun Ω ↦ |ψ Ω|) = ψ from funext fun Ω ↦ abs_of_nonneg (hnn Ω),
    ← KineticTransport.sphereZerothMoment_def, ← momentState_fst, hm]
  exact (mem_realizableSet.mp hu).1

/-! ### 3. Directional Flux Jacobian -/

/-- Directional `M₁` flux Jacobian `f'_n(u) = ∂(f(u)·n)/∂u` as a continuous linear map on
`State d`, expressed in singularity-free form via `R = √(4 u₀² - 3 ‖u₁‖²)`. -/
@[nolint defsWithUnderscore]
def m1FluxJacobianCLM {d : ℕ} (u : State d) (n : Vec d) : State d →L[ℝ] State d :=
  let R : ℝ := Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)
  let S : ℝ := 2 * u.1 + R
  let fstCLM : State d →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec d)
  let sndCLM : State d →L[ℝ] Vec d := ContinuousLinearMap.snd ℝ ℝ (Vec d)
  let innerN : State d →L[ℝ] ℝ := (innerSL ℝ n).comp sndCLM
  let innerU : State d →L[ℝ] ℝ := (innerSL ℝ u.2).comp sndCLM
  let dR : State d →L[ℝ] ℝ := (4 * u.1 / R) • fstCLM - (3 / R) • innerU
  let dS : State d →L[ℝ] ℝ := (2 : ℝ) • fstCLM + dR
  let da : State d →L[ℝ] ℝ := (3 : ℝ)⁻¹ • (dR - fstCLM)
  let db : State d →L[ℝ] ℝ := (3 / S) • innerN - (3 * ⟪u.2, n⟫_ℝ / S ^ 2) • dS
  innerN.prod (da.smulRight n + db.smulRight u.2 + (3 * ⟪u.2, n⟫_ℝ / S) • sndCLM)

/-- Unfolding lemma for `m1FluxJacobianCLM`. -/
theorem m1FluxJacobianCLM_def {d : ℕ} (u : State d) (n : Vec d) :
    m1FluxJacobianCLM u n =
      let R : ℝ := Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)
      let S : ℝ := 2 * u.1 + R
      let fstCLM : State d →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec d)
      let sndCLM : State d →L[ℝ] Vec d := ContinuousLinearMap.snd ℝ ℝ (Vec d)
      let innerN : State d →L[ℝ] ℝ := (innerSL ℝ n).comp sndCLM
      let innerU : State d →L[ℝ] ℝ := (innerSL ℝ u.2).comp sndCLM
      let dR : State d →L[ℝ] ℝ := (4 * u.1 / R) • fstCLM - (3 / R) • innerU
      let dS : State d →L[ℝ] ℝ := (2 : ℝ) • fstCLM + dR
      let da : State d →L[ℝ] ℝ := (3 : ℝ)⁻¹ • (dR - fstCLM)
      let db : State d →L[ℝ] ℝ := (3 / S) • innerN - (3 * ⟪u.2, n⟫_ℝ / S ^ 2) • dS
      innerN.prod (da.smulRight n + db.smulRight u.2 + (3 * ⟪u.2, n⟫_ℝ / S) • sndCLM) := by rfl

@[simp, grind =]
theorem m1FluxJacobianCLM_fst {d : ℕ} (u : State d) (n : Vec d) (h : State d) :
    (m1FluxJacobianCLM u n h).1 = ⟪h.2, n⟫_ℝ := by
  rw [m1FluxJacobianCLM_def]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, real_inner_comm]

@[simp, grind =]
theorem m1FluxJacobianCLM_snd {d : ℕ} (u : State d) (n : Vec d) (h : State d) :
    (m1FluxJacobianCLM u n h).2 =
      (((((4 * u.1 / Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)) * h.1 -
          (3 / Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)) * ⟪u.2, h.2⟫_ℝ) - h.1) / 3) • n +
        ((3 / (2 * u.1 + Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2))) * ⟪h.2, n⟫_ℝ -
          (3 * ⟪u.2, n⟫_ℝ / (2 * u.1 + Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)) ^ 2) *
            (2 * h.1 + ((4 * u.1 / Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)) * h.1 -
              (3 / Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)) * ⟪u.2, h.2⟫_ℝ))) • u.2 +
        (3 * ⟪u.2, n⟫_ℝ / (2 * u.1 + Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2))) • h.2) := by
  rw [m1FluxJacobianCLM_def]
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm n h.2]
  congr 1; congr 1; congr 1; ring

/-- Componentwise evaluation formula for `m1FluxJacobianCLM`. -/
theorem m1FluxJacobianCLM_apply {d : ℕ} (u : State d) (n : Vec d) (h : State d) :
    m1FluxJacobianCLM u n h =
      ((m1FluxJacobianCLM u n h).1, (m1FluxJacobianCLM u n h).2) := by rfl

/-- Directional `M₁` flux Jacobian matrix in coordinates via `stateEquivVec d`. -/
@[nolint defsWithUnderscore]
def m1FluxJacobianMatrix {d : ℕ} (u : State d) (n : Vec d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  LinearMap.toMatrix'
    ((stateEquivVec d).toLinearMap.comp
      ((m1FluxJacobianCLM u n).toLinearMap.comp (stateEquivVec d).symm.toLinearMap))

/-- Unfolding lemma for `m1FluxJacobianMatrix`. -/
theorem m1FluxJacobianMatrix_def {d : ℕ} (u : State d) (n : Vec d) :
    m1FluxJacobianMatrix u n =
      LinearMap.toMatrix'
        ((stateEquivVec d).toLinearMap.comp
          ((m1FluxJacobianCLM u n).toLinearMap.comp (stateEquivVec d).symm.toLinearMap)) := by rfl

@[simp, grind =]
theorem m1FluxJacobianMatrix_apply {d : ℕ} (u : State d) (n : Vec d) (i j : Fin (d + 1)) :
    m1FluxJacobianMatrix u n i j =
      stateEquivVec d (m1FluxJacobianCLM u n ((stateEquivVec d).symm (Pi.single j 1))) i := by
  rw [m1FluxJacobianMatrix_def, LinearMap.toMatrix'_apply]; rfl

/-- Multiplying `stateEquivVec d h` by `m1FluxJacobianMatrix u n` computes the coordinate image of
`m1FluxJacobianCLM u n h`. -/
theorem m1FluxJacobianMatrix_mulVec_stateEquivVec {d : ℕ} (u : State d) (n : Vec d)
    (h : State d) :
    m1FluxJacobianMatrix u n *ᵥ stateEquivVec d h =
      stateEquivVec d (m1FluxJacobianCLM u n h) := by
  rw [m1FluxJacobianMatrix_def, LinearMap.toMatrix'_mulVec]
  simp

/-- Fréchet differentiability of the directional `M₁` flux `w ↦ m1Flux w n` on the open domain
`{u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2}`, with derivative `m1FluxJacobianCLM u n`.
-/
theorem hasFDerivAt_m1Flux {d : ℕ} {u : State d} (hu0 : 0 < u.1)
    (huR : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2) (n : Vec d) :
    HasFDerivAt (fun w ↦ m1Flux w n) (m1FluxJacobianCLM u n) u := by
  let U : Set (State d) := {w | 0 < w.1 ∧ 3 * ‖w.2‖ ^ 2 < 4 * w.1 ^ 2}
  let R : State d → ℝ := fun w ↦ Real.sqrt (4 * w.1 ^ 2 - 3 * ‖w.2‖ ^ 2)
  let Φ : State d → State d := fun w ↦
    (⟪w.2, n⟫_ℝ, ((R w - w.1) / 3) • n + (3 * ⟪w.2, n⟫_ℝ / (2 * w.1 + R w)) • w.2)
  have hU_nhds : U ∈ 𝓝 u := (isOpen_m1FluxSmoothDomain d).mem_nhds ⟨hu0, huR⟩
  have hev : (fun w ↦ m1Flux w n) =ᶠ[𝓝 u] Φ :=
    Filter.eventually_of_mem hU_nhds fun w hw ↦ m1Flux_eq_smooth hw.1 hw.2.le n
  let fstCLM : State d →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec d)
  let sndCLM : State d →L[ℝ] Vec d := ContinuousLinearMap.snd ℝ ℝ (Vec d)
  let innerN : State d →L[ℝ] ℝ := (innerSL ℝ n).comp sndCLM
  let innerU : State d →L[ℝ] ℝ := (innerSL ℝ u.2).comp sndCLM
  have hfst : HasFDerivAt (fun w : State d ↦ w.1) fstCLM u := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun w : State d ↦ w.2) sndCLM u := hasFDerivAt_snd
  have hinner_n : HasFDerivAt (fun w : State d ↦ ⟪w.2, n⟫_ℝ) innerN u := by
    have h1 := (innerSL ℝ n).hasFDerivAt.comp u hsnd
    have heq : (fun x : State d ↦ (innerSL ℝ n) x.2) = fun w : State d ↦ ⟪w.2, n⟫_ℝ :=
      funext fun w ↦ by rw [innerSL_apply_apply, real_inner_comm]
    exact heq ▸ h1
  have hnorm_sq : HasFDerivAt (fun w : State d ↦ ‖w.2‖ ^ 2) (2 • innerU) u := hsnd.norm_sq
  have hg : HasFDerivAt (fun w : State d ↦ 4 * w.1 ^ 2 - 3 * ‖w.2‖ ^ 2)
      ((8 * u.1) • fstCLM - (6 : ℝ) • innerU) u := by
    have h1_raw := (hfst.mul hfst).const_mul 4
    have h1_eq : (4 : ℝ) • (u.1 • fstCLM + u.1 • fstCLM) = (8 * u.1) • fstCLM :=
      ContinuousLinearMap.ext fun h ↦ by simp; ring
    have h2_raw := hnorm_sq.const_mul 3
    have h2_eq : (3 : ℝ) • ((2 : ℕ) • innerU) = (6 : ℝ) • innerU :=
      ContinuousLinearMap.ext fun h ↦ by simp; ring
    have hsq_fun : (fun w : State d ↦ 4 * (w.1 * w.1)) = fun w : State d ↦ 4 * w.1 ^ 2 :=
      funext fun w ↦ by ring
    exact (hsq_fun ▸ h1_eq ▸ h1_raw).sub (h2_eq ▸ h2_raw)
  have hg_pos : 0 < 4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2 := by linarith
  have hR_pos : 0 < R u := Real.sqrt_pos.mpr hg_pos
  let dR : State d →L[ℝ] ℝ := (4 * u.1 / R u) • fstCLM - (3 / R u) • innerU
  have hR : HasFDerivAt R dR u := by
    have hR_raw := hg.sqrt hg_pos.ne'
    have hR_eq : (1 / (2 * R u)) • ((8 * u.1) • fstCLM - (6 : ℝ) • innerU) = dR := by
      refine ContinuousLinearMap.ext fun h ↦ ?_
      simp only [dR, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hR_pos.ne']
      ring
    exact hR_eq ▸ hR_raw
  let dS : State d →L[ℝ] ℝ := (2 : ℝ) • fstCLM + dR
  have hS : HasFDerivAt (fun w : State d ↦ 2 * w.1 + R w) dS u := (hfst.const_mul 2).add hR
  have hS_pos : 0 < 2 * u.1 + R u := by linarith
  let da : State d →L[ℝ] ℝ := (3 : ℝ)⁻¹ • (dR - fstCLM)
  have ha : HasFDerivAt (fun w : State d ↦ (R w - w.1) / 3) da u := by
    have ha_raw := (hR.sub hfst).const_mul (3 : ℝ)⁻¹
    have heq : (fun w : State d ↦ (3 : ℝ)⁻¹ * (R w - w.1)) =
        fun w : State d ↦ (R w - w.1) / 3 := funext fun w ↦ by ring
    exact heq ▸ ha_raw
  let S : ℝ := 2 * u.1 + R u
  let db : State d →L[ℝ] ℝ := (3 / S) • innerN - (3 * ⟪u.2, n⟫_ℝ / S ^ 2) • dS
  have hSinv : HasFDerivAt (fun w : State d ↦ (2 * w.1 + R w)⁻¹) ((-(S ^ 2)⁻¹) • dS) u := by
    have hinv_raw := (hasFDerivAt_inv hS_pos.ne').comp u hS
    have hinv_eq : (ContinuousLinearMap.toSpanSingleton ℝ (-(S ^ 2)⁻¹)).comp dS =
        (-(S ^ 2)⁻¹) • dS := ContinuousLinearMap.ext fun h ↦ by simp; ring
    exact hinv_eq ▸ hinv_raw
  have hb : HasFDerivAt (fun w : State d ↦ 3 * ⟪w.2, n⟫_ℝ / (2 * w.1 + R w)) db u := by
    have hb_raw := (hinner_n.const_mul 3).mul hSinv
    have hb_fun : (fun w : State d ↦ (3 * ⟪w.2, n⟫_ℝ) * (2 * w.1 + R w)⁻¹) =
        fun w : State d ↦ 3 * ⟪w.2, n⟫_ℝ / (2 * w.1 + R w) :=
      funext fun w ↦ (div_eq_mul_inv _ _).symm
    have hb_eq : (3 * ⟪u.2, n⟫_ℝ) • (-(S ^ 2)⁻¹ • dS) + S⁻¹ • ((3 : ℝ) • innerN) = db := by
      refine ContinuousLinearMap.ext fun h ↦ ?_
      simp only [db, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerN,
        innerSL_apply_apply, smul_eq_mul]
      ring
    exact hb_fun ▸ hb_eq ▸ hb_raw
  have hΦ2 : HasFDerivAt
      (fun w : State d ↦ ((R w - w.1) / 3) • n + (3 * ⟪w.2, n⟫_ℝ / (2 * w.1 + R w)) • w.2)
      (da.smulRight n + db.smulRight u.2 + (3 * ⟪u.2, n⟫_ℝ / S) • sndCLM) u := by
    have h2_raw := (ha.smul_const n).add (hb.smul hsnd)
    have h2_eq : da.smulRight n + ((3 * ⟪u.2, n⟫_ℝ / S) • sndCLM + db.smulRight u.2) =
        da.smulRight n + db.smulRight u.2 + (3 * ⟪u.2, n⟫_ℝ / S) • sndCLM :=
      ContinuousLinearMap.ext fun h ↦ by simp; abel
    exact h2_eq ▸ h2_raw
  have hΦ : HasFDerivAt Φ (m1FluxJacobianCLM u n) u := by
    have h_raw := hinner_n.prodMk hΦ2
    rw [← m1FluxJacobianCLM_def] at h_raw
    exact h_raw
  exact hΦ.congr_of_eventuallyEq hev

/-- Exact formula `fderiv ℝ (fun w ↦ m1Flux w n) u = m1FluxJacobianCLM u n` on the smooth-flux
domain `{u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2}`. -/
theorem fderiv_m1Flux {d : ℕ} {u : State d} (hu0 : 0 < u.1)
    (huR : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2) (n : Vec d) :
    fderiv ℝ (fun w ↦ m1Flux w n) u = m1FluxJacobianCLM u n :=
  (hasFDerivAt_m1Flux hu0 huR n).fderiv

/-- Differentiability of `w ↦ m1Flux w n` on the smooth-flux domain
`{u : State d | 0 < u.1 ∧ 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2}`. -/
theorem differentiableAt_m1Flux {d : ℕ} {u : State d} (hu0 : 0 < u.1)
    (huR : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2) (n : Vec d) :
    DifferentiableAt ℝ (fun w ↦ m1Flux w n) u :=
  (hasFDerivAt_m1Flux hu0 huR n).differentiableAt

/-! ### 4. Hyperbolicity and Wave-Speed Bound on the Realizable Cone -/

private lemma m1FluxJacobianCLM_eq_scaled {d : ℕ} {u : State d} (hu0 : 0 < u.1)
    (huR : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2) (n : Vec d) (h : State d) :
    let v : Vec d := u.1⁻¹ • u.2
    let r : ℝ := Real.sqrt (4 - 3 * ‖v‖ ^ 2)
    let s : ℝ := 2 + r
    let c : ℝ := ⟪v, n⟫_ℝ
    m1FluxJacobianCLM u n h =
      (⟪h.2, n⟫_ℝ,
        (((4 - r) / (3 * r)) * h.1 - r⁻¹ * ⟪v, h.2⟫_ℝ) • n +
          ((3 / s) * ⟪h.2, n⟫_ℝ - (6 * c / (r * s)) * h.1 +
            (9 * c / (r * s ^ 2)) * ⟪v, h.2⟫_ℝ) • v +
          (3 * c / s) • h.2) := by
  intro v r s c
  set R : ℝ := Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2)
  set S : ℝ := 2 * u.1 + R
  have hv_norm : ‖v‖ = u.1⁻¹ * ‖u.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le)]
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
    rw [hv_norm, mul_pow, inv_pow]
    have : 4 - 3 * ((u.1 ^ 2)⁻¹ * ‖u.2‖ ^ 2) = (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2) / u.1 ^ 2 := by
      field_simp [hu0.ne']
    rw [this]
    exact div_pos (by linarith) (pow_pos hu0 2))
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hR_eq : R = u.1 * r := by
    have hsq : R ^ 2 = (u.1 * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hv2 : ‖v‖ ^ 2 = ‖u.2‖ ^ 2 / u.1 ^ 2 := by
        rw [hv_norm, mul_pow, inv_pow, div_eq_inv_mul]
      have hr2_pos : 0 ≤ 4 - 3 * ‖v‖ ^ 2 := by
        rw [hv2]; apply sub_nonneg.mpr
        rw [← mul_div_assoc, div_le_iff₀ (pow_pos hu0 2)]
        linarith
      rw [Real.sq_sqrt hr2_pos, hv2]
      field_simp [hu0.ne']
    nlinarith [hR_pos.le, mul_nonneg hu0.le hr_pos.le]
  have hS_eq : S = u.1 * s := by dsimp [S, s]; rw [hR_eq]; ring
  have hu2_eq : u.2 = u.1 • v := by simp [v, smul_smul, mul_inv_cancel₀ hu0.ne']
  have huc : ⟪u.2, n⟫_ℝ = u.1 * c := by rw [hu2_eq, inner_smul_left, RCLike.conj_to_real]
  have huh : ⟪u.2, h.2⟫_ℝ = u.1 * ⟪v, h.2⟫_ℝ := by
    rw [hu2_eq, inner_smul_left, RCLike.conj_to_real]
  refine Prod.ext (m1FluxJacobianCLM_fst u n h) ?_
  rw [m1FluxJacobianCLM_snd]
  rw [show Real.sqrt (4 * u.1 ^ 2 - 3 * ‖u.2‖ ^ 2) = R from rfl,
    show 2 * u.1 + R = S from rfl, huc, huh, hR_eq, hS_eq]
  have hu2_v : ∀ a : ℝ, a • u.2 = (a * u.1) • v := fun a ↦ by rw [hu2_eq, smul_smul]
  rw [hu2_v]
  congr 1
  · congr 1
    · congr 1; field_simp [hu0.ne', hr_pos.ne']; ring
    · congr 1; field_simp [hu0.ne', hr_pos.ne', hs_pos.ne']; ring
  · congr 1; field_simp [hu0.ne', hs_pos.ne']

private lemma m1FluxJacobianCLM_orth_eigenvector {d : ℕ} {u : State d} (hu0 : 0 < u.1)
    (huR : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2) {n w : Vec d}
    (hwn : ⟪w, n⟫_ℝ = 0) (hwv : ⟪u.1⁻¹ • u.2, w⟫_ℝ = 0) :
    let v : Vec d := u.1⁻¹ • u.2
    let r : ℝ := Real.sqrt (4 - 3 * ‖v‖ ^ 2)
    let s : ℝ := 2 + r
    let c : ℝ := ⟪v, n⟫_ℝ
    m1FluxJacobianCLM u n (0, w) = (3 * c / s) • (0, w) := by
  intro v r s c
  rw [m1FluxJacobianCLM_eq_scaled hu0 huR n (0, w)]
  change (⟪w, n⟫_ℝ, _) = _
  simp only [hwn, hwv, mul_zero, sub_zero, zero_smul, add_zero, zero_add]
  exact Prod.ext (by simp) (by dsimp [v, r, s, c])

private lemma m1FluxJacobianCLM_quad_eigenvector {d : ℕ} {u : State d} (hu0 : 0 < u.1)
    (huR : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2) {n : Vec d} (hn : ‖n‖ = 1) (lam : ℝ)
    (hQ : let v : Vec d := u.1⁻¹ • u.2
      let r : ℝ := Real.sqrt (4 - 3 * ‖v‖ ^ 2)
      let s : ℝ := 2 + r
      let c : ℝ := ⟪v, n⟫_ℝ
      lam ^ 2 = (2 * c / r) * lam - (-2 * (r - 1) / (3 * r) + 3 * c ^ 2 / (r * s))) :
    let v : Vec d := u.1⁻¹ • u.2
    let r : ℝ := Real.sqrt (4 - 3 * ‖v‖ ^ 2)
    let s : ℝ := 2 + r
    let c : ℝ := ⟪v, n⟫_ℝ
    let x : State d :=
      (s ^ 2 - 9 * c ^ 2, (s * (s * lam - 3 * c)) • n + (3 * (s - 3 * c * lam)) • v)
    m1FluxJacobianCLM u n x = lam • x := by
  intro v r s c x
  have hv_norm : ‖v‖ = u.1⁻¹ * ‖u.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le)]
  have hv2_lt : ‖v‖ ^ 2 < 4 / 3 := by
    rw [hv_norm, mul_pow, inv_pow, ← div_eq_inv_mul, div_lt_div_iff₀ (pow_pos hu0 2) (by norm_num)]
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_def : s = 2 + r := rfl
  have hr_sq : r ^ 2 = 4 - 3 * ‖v‖ ^ 2 := Real.sq_sqrt (by linarith)
  have h3v2 : 3 * ‖v‖ ^ 2 = (2 - r) * s := by rw [hs_def]; linear_combination hr_sq
  have hv2_eq : ‖v‖ ^ 2 = (2 - r) * s / 3 := by linarith [h3v2]
  have hQ' : lam ^ 2 = (2 * c / r) * lam - (-2 * (r - 1) / (3 * r) + 3 * c ^ 2 / (r * s)) := hQ
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hvn : ⟪v, n⟫_ℝ = c := rfl
  have hx_n : ⟪x.2, n⟫_ℝ = lam * x.1 := by
    dsimp [x]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hnn, hvn]
    ring
  have hx_v : ⟪v, x.2⟫_ℝ = s * (s * lam - 3 * c) * c + 3 * (s - 3 * c * lam) * ‖v‖ ^ 2 := by
    dsimp [x]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hvn, real_inner_self_eq_norm_sq]
  rw [m1FluxJacobianCLM_eq_scaled hu0 huR n x]
  refine Prod.ext hx_n ?_
  change _ = lam • x.2
  rw [hx_n, hx_v]
  have hlin1 : ∀ (a₁ a₂ b₁ b₂ d₁ : ℝ),
      a₁ • n + a₂ • v + d₁ • (b₁ • n + b₂ • v) = (a₁ + d₁ * b₁) • n + (a₂ + d₁ * b₂) • v :=
    fun _ _ _ _ _ ↦ by module
  have hlin2 : ∀ (b₁ b₂ : ℝ), lam • (b₁ • n + b₂ • v) = (lam * b₁) • n + (lam * b₂) • v :=
    fun _ _ ↦ by module
  dsimp [x]
  rw [hlin1, hlin2]
  have hcoeff_n : ((4 - r) / (3 * r)) * (s ^ 2 - 9 * c ^ 2) -
      r⁻¹ * (s * (s * lam - 3 * c) * c + 3 * (s - 3 * c * lam) * ‖v‖ ^ 2) +
      (3 * c / s) * (s * (s * lam - 3 * c)) = lam * (s * (s * lam - 3 * c)) := by
    rw [hv2_eq, show lam * (s * (s * lam - 3 * c)) = s ^ 2 * lam ^ 2 - 3 * c * s * lam by ring,
      hQ']
    field_simp [hr_pos.ne', hs_pos.ne']
    rw [hs_def]; ring
  have hcoeff_v : (3 / s) * (lam * (s ^ 2 - 9 * c ^ 2)) -
      (6 * c / (r * s)) * (s ^ 2 - 9 * c ^ 2) +
      (9 * c / (r * s ^ 2)) * (s * (s * lam - 3 * c) * c + 3 * (s - 3 * c * lam) * ‖v‖ ^ 2) +
      (3 * c / s) * (3 * (s - 3 * c * lam)) = lam * (3 * (s - 3 * c * lam)) := by
    rw [hv2_eq, show lam * (3 * (s - 3 * c * lam)) = 3 * s * lam - 9 * c * lam ^ 2 by ring, hQ']
    field_simp [hr_pos.ne', hs_pos.ne']
    rw [hs_def]; ring
  rw [hcoeff_n, hcoeff_v]

private lemma m1FluxJacobianCLM_perp_eigenvector {d : ℕ} {u : State d} (hu0 : 0 < u.1)
    (huR : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2) {n : Vec d} (hn : ‖n‖ = 1) :
    let v : Vec d := u.1⁻¹ • u.2
    let r : ℝ := Real.sqrt (4 - 3 * ‖v‖ ^ 2)
    let s : ℝ := 2 + r
    let c : ℝ := ⟪v, n⟫_ℝ
    let x₀ : State d :=
      (3 * s * (‖v‖ ^ 2 - c ^ 2), (2 * c * s * (1 - r)) • n + (s * (4 - r) - 9 * c ^ 2) • v)
    m1FluxJacobianCLM u n x₀ = (3 * c / s) • x₀ := by
  intro v r s c x₀
  have hv_norm : ‖v‖ = u.1⁻¹ * ‖u.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le)]
  have hv2_lt : ‖v‖ ^ 2 < 4 / 3 := by
    rw [hv_norm, mul_pow, inv_pow, ← div_eq_inv_mul, div_lt_div_iff₀ (pow_pos hu0 2) (by norm_num)]
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_def : s = 2 + r := rfl
  have hr_sq : r ^ 2 = 4 - 3 * ‖v‖ ^ 2 := Real.sq_sqrt (by linarith)
  have h3v2 : 3 * ‖v‖ ^ 2 = (2 - r) * s := by rw [hs_def]; linear_combination hr_sq
  have hv2_eq : ‖v‖ ^ 2 = (2 - r) * s / 3 := by linarith [h3v2]
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hvn : ⟪v, n⟫_ℝ = c := rfl
  have hx_n : ⟪x₀.2, n⟫_ℝ = (3 * c / s) * x₀.1 := by
    dsimp [x₀]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hnn, hvn, hv2_eq]
    field_simp [hs_pos.ne']; ring
  have hx_v : ⟪v, x₀.2⟫_ℝ = ((4 - r) / 3) * x₀.1 := by
    dsimp [x₀]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hvn, real_inner_self_eq_norm_sq,
      hv2_eq]
    ring
  rw [m1FluxJacobianCLM_eq_scaled hu0 huR n x₀]
  refine Prod.ext hx_n ?_
  change _ = (3 * c / s) • x₀.2
  rw [hx_n, hx_v]
  have hcoeff_n : ((4 - r) / (3 * r)) * x₀.1 - r⁻¹ * (((4 - r) / 3) * x₀.1) = 0 := by
    field_simp [hr_pos.ne']; ring
  have hcoeff_v : (3 / s) * ((3 * c / s) * x₀.1) - (6 * c / (r * s)) * x₀.1 +
      (9 * c / (r * s ^ 2)) * (((4 - r) / 3) * x₀.1) = 0 := by
    field_simp [hr_pos.ne', hs_pos.ne']
    rw [hs_def]; ring
  rw [hcoeff_n, hcoeff_v, zero_smul, zero_smul, add_zero, zero_add]

/-- **Hyperbolicity and wave-speed bound on `realizableSet d`**: for every dimension `d`,
every state `u ∈ realizableSet d`, and every unit direction `n ∈ S^{d-1}`, the directional flux
Jacobian admits a basis of `d + 1` eigenvectors with real eigenvalues strictly bounded by `1`
in absolute value. -/
theorem exists_eigenbasis_fderiv_m1Flux {d : ℕ} {u : State d} (hu : u ∈ realizableSet d)
    {n : Vec d} (hn : n ∈ Metric.sphere (0 : Vec d) 1) :
    ∃ (b : Module.Basis (Fin (d + 1)) ℝ (State d)) (μ : Fin (d + 1) → ℝ),
      (∀ i, (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap (b i) = μ i • b i) ∧
      (∀ i, |μ i| < 1) := by
  have hn_norm : ‖n‖ = 1 := mem_sphere_zero_iff_norm.mp hn
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have hn0 : n = 0 := Subsingleton.elim n 0
    rw [hn0, norm_zero] at hn_norm
    norm_num at hn_norm
  have hdom := realizableSet_subset_m1FluxSmoothDomain d hu
  have hu_mem := mem_realizableSet.mp hu
  have hu0 : 0 < u.1 := hu_mem.1
  have hfderiv : (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap =
      (m1FluxJacobianCLM u n).toLinearMap := by
    rw [fderiv_m1Flux hdom.1 hdom.2 n]
  set v : Vec d := u.1⁻¹ • u.2
  have hv_lt : ‖v‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_lt_one₀ hu0]
    exact hu_mem.2
  set r : ℝ := Real.sqrt (4 - 3 * ‖v‖ ^ 2)
  have hr_gt : 1 < r := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [norm_nonneg v, hv_lt])
  have hr_pos : 0 < r := by linarith
  have hr_sq : r ^ 2 = 4 - 3 * ‖v‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg v, hv_lt])
  set s : ℝ := 2 + r
  have hs_gt : 3 < s := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  set c : ℝ := ⟪v, n⟫_ℝ
  have hc_le_v : |c| ≤ ‖v‖ := by
    simpa [hn_norm, mul_one] using abs_real_inner_le_norm v n
  have hc_abs : |c| < 1 := hc_le_v.trans_lt hv_lt
  have hs2_sub : 0 < s ^ 2 - 9 * c ^ 2 := by
    rcases abs_lt.mp hc_abs with ⟨hcl, hcr⟩; nlinarith
  set q : ℝ := -2 * (r - 1) / (3 * r) + 3 * c ^ 2 / (r * s)
  set Δ4 : ℝ := (c / r) ^ 2 - q
  have hΔ4_eq : Δ4 = (2 * (r - 1) / (3 * r ^ 2 * s)) * (r * s - 3 * c ^ 2) := by
    dsimp [Δ4, q, s]; field_simp [hr_pos.ne', hs_pos.ne']; ring
  have hc2_le : 3 * c ^ 2 ≤ (2 - r) * s := by
    have hc2 : c ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hc_le_v 2
    have h3v2 : 3 * ‖v‖ ^ 2 = (2 - r) * s := by dsimp [s]; linear_combination hr_sq
    linarith
  have hrs_sub : 0 < r * s - 3 * c ^ 2 := by nlinarith
  have hΔ4_pos : 0 < Δ4 := by
    rw [hΔ4_eq]; exact mul_pos (div_pos (by linarith) (by positivity)) hrs_sub
  set lamP : ℝ := c / r + Real.sqrt Δ4
  set lamM : ℝ := c / r - Real.sqrt Δ4
  set lam0 : ℝ := 3 * c / s
  have hlamM_lt_P : lamM < lamP := by
    have hsq_pos : 0 < Real.sqrt Δ4 := Real.sqrt_pos.mpr hΔ4_pos
    dsimp [lamM, lamP]; linarith
  have hQ_P : lamP ^ 2 = (2 * c / r) * lamP - q := by
    dsimp [lamP]; have hsq := Real.sq_sqrt hΔ4_pos.le; dsimp [Δ4] at hsq; linear_combination hsq
  have hQ_M : lamM ^ 2 = (2 * c / r) * lamM - q := by
    dsimp [lamM]; have hsq := Real.sq_sqrt hΔ4_pos.le; dsimp [Δ4] at hsq; linear_combination hsq
  have hcr_abs : |c / r| < 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; exact hc_abs.trans hr_gt
  have hlamP_lt : lamP < 1 := by
    have hdiff : (1 - c / r) ^ 2 - Δ4 = (s - 3 * c) ^ 2 / (3 * r * s) := by
      dsimp [Δ4, q, s]; field_simp [hr_pos.ne', hs_pos.ne']; ring
    have hs_sub : 0 < s - 3 * c := by linarith [(abs_lt.mp hc_abs).2]
    have hrt : Real.sqrt Δ4 < 1 - c / r := (Real.sqrt_lt' (by linarith [(abs_lt.mp hcr_abs).2])).mpr
      (by have : 0 < (s - 3 * c) ^ 2 / (3 * r * s) := div_pos (pow_pos hs_sub 2) (by positivity)
          linarith)
    dsimp [lamP]; linarith
  have hlamM_gt : -1 < lamM := by
    have hdiff : (1 + c / r) ^ 2 - Δ4 = (s + 3 * c) ^ 2 / (3 * r * s) := by
      dsimp [Δ4, q, s]; field_simp [hr_pos.ne', hs_pos.ne']; ring
    have hs_add : 0 < s + 3 * c := by linarith [(abs_lt.mp hc_abs).1]
    have hrt : Real.sqrt Δ4 < 1 + c / r := (Real.sqrt_lt' (by linarith [(abs_lt.mp hcr_abs).1])).mpr
      (by have : 0 < (s + 3 * c) ^ 2 / (3 * r * s) := div_pos (pow_pos hs_add 2) (by positivity)
          linarith)
    dsimp [lamM]; linarith
  have hlamP_abs : |lamP| < 1 := abs_lt.mpr ⟨by linarith, hlamP_lt⟩
  have hlamM_abs : |lamM| < 1 := abs_lt.mpr ⟨hlamM_gt, by linarith⟩
  have hlam0_abs : |lam0| < 1 := by
    rw [show lam0 = 3 * c / s from rfl, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos hs_pos, div_lt_one hs_pos]; linarith
  have hlam0_ne : ∀ lam : ℝ, lam ^ 2 = (2 * c / r) * lam - q → lam0 ≠ lam := fun lam hQ heq ↦ by
    have hval : lam0 ^ 2 - (2 * c / r) * lam0 + q = 0 := by rw [heq]; linarith [hQ]
    have hfac : lam0 ^ 2 - (2 * c / r) * lam0 + q =
        -(2 * (r - 1) / (3 * r * s ^ 2)) * (s ^ 2 - 9 * c ^ 2) := by
      dsimp [lam0, q, s]; field_simp [hr_pos.ne', hs_pos.ne']; ring
    rw [hfac] at hval
    have hneg : 0 < (2 * (r - 1) / (3 * r * s ^ 2)) * (s ^ 2 - 9 * c ^ 2) :=
      mul_pos (div_pos (by linarith) (by positivity)) hs2_sub
    linarith
  let vp : State d :=
    (s ^ 2 - 9 * c ^ 2, (s * (s * lamP - 3 * c)) • n + (3 * (s - 3 * c * lamP)) • v)
  let vm : State d :=
    (s ^ 2 - 9 * c ^ 2, (s * (s * lamM - 3 * c)) • n + (3 * (s - 3 * c * lamM)) • v)
  have hvp_eig : m1FluxJacobianCLM u n vp = lamP • vp :=
    m1FluxJacobianCLM_quad_eigenvector hdom.1 hdom.2 hn_norm lamP hQ_P
  have hvm_eig : m1FluxJacobianCLM u n vm = lamM • vm :=
    m1FluxJacobianCLM_quad_eigenvector hdom.1 hdom.2 hn_norm lamM hQ_M
  have hvp_ne : vp ≠ 0 := fun h ↦ by have := congrArg Prod.fst h; dsimp [vp] at this; linarith
  have hvm_ne : vm ≠ 0 := fun h ↦ by have := congrArg Prod.fst h; dsimp [vm] at this; linarith
  have hfinrank : Fintype.card (Fin (d + 1)) = Module.finrank ℝ (State d) := by
    rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      Nat.add_comm 1 d]
  set wperp : Vec d := v - c • n
  by_cases hw0 : wperp = 0
  · have hv_eq : v = c • n := sub_eq_zero.mp hw0
    let i₀ : Fin d := ⟨0, hd_pos⟩
    have horth_fam : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict (fun _ : Fin d ↦ n)) :=
      ⟨fun _ ↦ hn_norm, fun {i j} hij ↦ absurd (Subtype.ext (i.2.trans j.2.symm)) hij⟩
    obtain ⟨e, he0⟩ := horth_fam.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have he_n : e i₀ = n := he0 i₀ (mem_singleton _)
    let vecs : Fin (d + 1) → State d :=
      Fin.cases vp (fun i : Fin d ↦ if i = i₀ then vm else (0, e i))
    let μ : Fin (d + 1) → ℝ := Fin.cases lamP (fun i : Fin d ↦ if i = i₀ then lamM else lam0)
    have hli : LinearIndependent ℝ vecs := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_succ] at ha
      have ha_tail : ∀ j : Fin d, j ≠ i₀ → a j.succ = 0 := fun j hj ↦ by
        have h2 := congrArg (fun x : State d ↦ ⟪e j, x.2⟫_ℝ) ha
        simp only [vecs, Fin.cases_zero, Fin.cases_succ, Prod.snd_add, Prod.snd_sum,
          Prod.smul_snd, Prod.snd_zero, inner_add_right, inner_zero_right, inner_sum,
          inner_smul_right] at h2
        have horth_c : ∀ a₁ a₂ : ℝ, ⟪e j, a₁ • n + a₂ • v⟫_ℝ = 0 := fun a₁ a₂ ↦ by
          rw [hv_eq, smul_smul, ← add_smul, inner_smul_right, ← he_n, e.orthonormal.2 hj,
            mul_zero]
        have hvp_j : ⟪e j, vp.2⟫_ℝ = 0 := horth_c _ _
        have hvm_j : ⟪e j, vm.2⟫_ℝ = 0 := horth_c _ _
        have hsum_j : ∑ i : Fin d, a i.succ *
            ⟪e j, (if i = i₀ then vm else (0, e i)).2⟫_ℝ = a j.succ := by
          rw [Finset.sum_eq_single j]
          · simp [hj, e.orthonormal.1 j]
          · intro i _ hij
            by_cases hi0 : i = i₀
            · simp only [hi0, ↓reduceIte, hvm_j, mul_zero]
            · simp only [hi0, ↓reduceIte, e.orthonormal.2 hij.symm, mul_zero]
          · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
        rw [hvp_j, mul_zero, zero_add, hsum_j] at h2
        exact h2
      have hpair : a 0 • vp + a i₀.succ • vm = 0 := by
        have hsum_eq : ∑ i : Fin d, a i.succ • vecs i.succ = a i₀.succ • vm := by
          rw [Finset.sum_eq_single i₀]
          · simp [vecs]
          · intro i _ hi0; rw [ha_tail i hi0, zero_smul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have h1 : a 0 • vp + ∑ i : Fin d, a i.succ • vecs i.succ = 0 := ha
        rw [hsum_eq] at h1
        exact h1
      let pairV : Fin 2 → State d := ![vp, vm]
      let pairM : Fin 2 → ℝ := ![lamP, lamM]
      have hpairM_inj : Function.Injective pairM := fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> dsimp [pairM] at hxy ⊢
        · exact absurd hxy hlamM_lt_P.ne'
        · exact absurd hxy hlamM_lt_P.ne
      have hpair_eig : ∀ k : Fin 2, Module.End.HasEigenvector
          (m1FluxJacobianCLM u n).toLinearMap (pairM k) (pairV k) := fun k ↦ by
        fin_cases k
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hvp_eig, hvp_ne⟩
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hvm_eig, hvm_ne⟩
      have hpair_li : LinearIndependent ℝ pairV :=
        Module.End.eigenvectors_linearIndependent' (m1FluxJacobianCLM u n).toLinearMap
          pairM hpairM_inj pairV hpair_eig
      rw [Fintype.linearIndependent_iff] at hpair_li
      have hcoeff := hpair_li ![a 0, a i₀.succ] (by simpa [Fin.sum_univ_two, pairV] using hpair)
      intro k
      refine Fin.cases (hcoeff 0) (fun i ↦ ?_) k
      by_cases hi0 : i = i₀
      · subst hi0; exact hcoeff 1
      · exact ha_tail i hi0
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hfinrank, μ, ?_, ?_⟩
    · intro k
      rw [coe_basisOfLinearIndependentOfCardEqFinrank, hfderiv]
      refine Fin.cases hvp_eig (fun i ↦ ?_) k
      by_cases hi0 : i = i₀
      · subst hi0; simp [vecs, μ, hvm_eig]
      · simp only [vecs, μ, Fin.cases_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
        have horth_n : ⟪e i, n⟫_ℝ = 0 := by rw [← he_n]; exact e.orthonormal.2 hi0
        have horth_v : ⟪v, e i⟫_ℝ = 0 := by
          rw [hv_eq, inner_smul_left, RCLike.conj_to_real, real_inner_comm, horth_n, mul_zero]
        exact m1FluxJacobianCLM_orth_eigenvector hdom.1 hdom.2 horth_n horth_v
    · intro k
      refine Fin.cases hlamP_abs (fun i ↦ ?_) k
      by_cases hi0 : i = i₀
      · subst hi0; simp [μ, hlamM_abs]
      · simp [μ, hi0, hlam0_abs]
  · have hd2 : 2 ≤ d := by
      by_contra hd1
      have hd_eq : d = 1 := by omega
      subst hd_eq
      apply hw0
      ext j
      fin_cases j
      have hn1 : n.ofLp 0 = 1 ∨ n.ofLp 0 = -1 := by
        have := hn_norm; rw [vec_one_norm_eq_abs] at this; exact (abs_eq zero_le_one).mp this
      change v.ofLp 0 - c * n.ofLp 0 = 0
      have hc1 : c = v.ofLp 0 * n.ofLp 0 := by
        dsimp [c]; rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [RCLike.inner_apply]; ring
      rw [hc1]
      rcases hn1 with h1 | h1 <;> rw [h1] <;> ring
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    let e₁ : Vec d := ‖wperp‖⁻¹ • wperp
    have he₁_norm : ‖e₁‖ = 1 := norm_smul_inv_norm hw0
    have horth_n_w : ⟪n, wperp⟫_ℝ = 0 := by
      have hncn : ⟪n, c • n⟫_ℝ = c := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hn_norm, one_pow, mul_one]
      have hnv : ⟪n, v⟫_ℝ = c := by rw [real_inner_comm]
      dsimp [wperp]; rw [inner_sub_right, hncn, hnv, sub_self]
    have horth_n_e1 : ⟪n, e₁⟫_ℝ = 0 := by dsimp [e₁]; rw [inner_smul_right, horth_n_w, mul_zero]
    let baseVec : Fin d → Vec d := fun i ↦ if i = i₀ then n else e₁
    have horth_fam : Orthonormal ℝ (({i₀, i₁} : Set (Fin d)).domRestrict baseVec) := by
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
      · rcases hi with rfl | rfl <;> [simpa [baseVec] using hn_norm; simpa [baseVec, hi01.symm]
          using he₁_norm]
      · have hij' : i ≠ j := fun h ↦ hij (Subtype.ext h)
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hij'
        · simpa [baseVec, hi01.symm] using horth_n_e1
        · simpa [baseVec, hi01.symm, real_inner_comm] using horth_n_e1
        · exact absurd rfl hij'
    obtain ⟨e, he_ext⟩ := horth_fam.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have he0 : e i₀ = n := by simpa [baseVec] using he_ext i₀ (by simp)
    have he1 : e i₁ = e₁ := by simpa [baseVec, hi01.symm] using he_ext i₁ (by simp)
    have hv_norm_sub_c2 : ‖v‖ ^ 2 - c ^ 2 ≠ 0 := by
      have hw_sq : ‖wperp‖ ^ 2 = ‖v‖ ^ 2 - c ^ 2 := by
        have hvc : ⟪v, c • n⟫_ℝ = c ^ 2 := by
          rw [inner_smul_right, show ⟪v, n⟫_ℝ = c from rfl]; ring
        have hcn_norm : ‖c • n‖ = |c| := by rw [norm_smul, Real.norm_eq_abs, hn_norm, mul_one]
        dsimp [wperp]; rw [norm_sub_sq_real, hvc, hcn_norm, sq_abs]; ring
      rw [← hw_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0)
    let v0 : State d :=
      (3 * s * (‖v‖ ^ 2 - c ^ 2), (2 * c * s * (1 - r)) • n + (s * (4 - r) - 9 * c ^ 2) • v)
    have hv0_eig : m1FluxJacobianCLM u n v0 = lam0 • v0 :=
      m1FluxJacobianCLM_perp_eigenvector hdom.1 hdom.2 hn_norm
    have hv0_ne : v0 ≠ 0 := fun h ↦ by
      have := congrArg Prod.fst h; dsimp [v0] at this
      exact hv_norm_sub_c2 ((mul_eq_zero.mp this).resolve_left (by linarith))
    let vecs : Fin (d + 1) → State d :=
      Fin.cases vp (fun i : Fin d ↦ if i = i₀ then vm else if i = i₁ then v0 else (0, e i))
    let μ : Fin (d + 1) → ℝ :=
      Fin.cases lamP (fun i : Fin d ↦ if i = i₀ then lamM else lam0)
    have hv_span : v = c • n + ‖wperp‖ • e₁ := by
      have h1 : wperp = ‖wperp‖ • e₁ := by
        simp [e₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      rw [← h1]; dsimp [wperp]; module
    have hli : LinearIndependent ℝ vecs := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_succ] at ha
      have ha_tail : ∀ j : Fin d, j ≠ i₀ → j ≠ i₁ → a j.succ = 0 := fun j hj0 hj1 ↦ by
        have hej_n : ⟪e j, n⟫_ℝ = 0 := by rw [← he0]; exact e.orthonormal.2 hj0
        have hej_e1 : ⟪e j, e₁⟫_ℝ = 0 := by rw [← he1]; exact e.orthonormal.2 hj1
        have hej_v : ⟪e j, v⟫_ℝ = 0 := by
          rw [hv_span, inner_add_right, inner_smul_right, inner_smul_right, hej_n, hej_e1]; ring
        have horth_lin : ∀ a₁ a₂ : ℝ, ⟪e j, a₁ • n + a₂ • v⟫_ℝ = 0 := fun a₁ a₂ ↦ by
          rw [inner_add_right, inner_smul_right, inner_smul_right, hej_n, hej_v]; ring
        have hvp_j : ⟪e j, vp.2⟫_ℝ = 0 := horth_lin _ _
        have hvm_j : ⟪e j, vm.2⟫_ℝ = 0 := horth_lin _ _
        have hv0_j : ⟪e j, v0.2⟫_ℝ = 0 := horth_lin _ _
        have h2 := congrArg (fun x : State d ↦ ⟪e j, x.2⟫_ℝ) ha
        simp only [vecs, Fin.cases_zero, Fin.cases_succ, Prod.snd_add, Prod.snd_sum,
          Prod.smul_snd, Prod.snd_zero, inner_add_right, inner_zero_right, inner_sum,
          inner_smul_right] at h2
        have hsum_j : ∑ i : Fin d, a i.succ *
            ⟪e j, (if i = i₀ then vm else if i = i₁ then v0 else (0, e i)).2⟫_ℝ = a j.succ := by
          rw [Finset.sum_eq_single j]
          · simp [hj0, hj1, e.orthonormal.1 j]
          · intro i _ hij
            by_cases hi0 : i = i₀
            · subst hi0; simp only [↓reduceIte, hvm_j, mul_zero]
            · by_cases hi1 : i = i₁
              · subst hi1; simp only [hi01.symm, ↓reduceIte, hv0_j, mul_zero]
              · simp only [hi0, hi1, ↓reduceIte, e.orthonormal.2 hij.symm, mul_zero]
          · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
        rw [hvp_j, mul_zero, zero_add, hsum_j] at h2
        exact h2
      have htriple : a 0 • vp + a i₀.succ • vm + a i₁.succ • v0 = 0 := by
        have hsum_eq : ∑ i : Fin d, a i.succ • vecs i.succ =
            a i₀.succ • vm + a i₁.succ • v0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i.succ • vecs i.succ)
              (Finset.mem_univ i₀),
            ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ a i.succ • vecs i.succ)
              (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩)]
          have hrem : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, a i.succ • vecs i.succ = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [Finset.mem_erase, Finset.mem_erase] at hi
              rw [ha_tail i hi.2.1 hi.1, zero_smul]
          rw [hrem, add_zero]
          simp [vecs, hi01.symm]
        rw [add_assoc, ← hsum_eq]
        exact ha
      let triV : Fin 3 → State d := ![vp, vm, v0]
      let triM : Fin 3 → ℝ := ![lamP, lamM, lam0]
      have htriM_inj : Function.Injective triM := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp [triM] at hab ⊢
        · exact absurd hab hlamM_lt_P.ne'
        · exact absurd hab (hlam0_ne lamP hQ_P).symm
        · exact absurd hab hlamM_lt_P.ne
        · exact absurd hab (hlam0_ne lamM hQ_M).symm
        · exact absurd hab (hlam0_ne lamP hQ_P)
        · exact absurd hab (hlam0_ne lamM hQ_M)
      have htri_eig : ∀ k : Fin 3, Module.End.HasEigenvector
          (m1FluxJacobianCLM u n).toLinearMap (triM k) (triV k) := fun k ↦ by
        fin_cases k
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hvp_eig, hvp_ne⟩
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hvm_eig, hvm_ne⟩
        · exact ⟨Module.End.mem_eigenspace_iff.mpr hv0_eig, hv0_ne⟩
      have htri_li : LinearIndependent ℝ triV :=
        Module.End.eigenvectors_linearIndependent' (m1FluxJacobianCLM u n).toLinearMap
          triM htriM_inj triV htri_eig
      rw [Fintype.linearIndependent_iff] at htri_li
      have hcoeff := htri_li ![a 0, a i₀.succ, a i₁.succ] (by
        simpa [Fin.sum_univ_three, triV, add_assoc] using htriple)
      intro k
      refine Fin.cases (hcoeff 0) (fun i ↦ ?_) k
      by_cases hi0 : i = i₀
      · subst hi0; exact hcoeff 1
      · by_cases hi1 : i = i₁
        · subst hi1; exact hcoeff 2
        · exact ha_tail i hi0 hi1
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hfinrank, μ, ?_, ?_⟩
    · intro k
      rw [coe_basisOfLinearIndependentOfCardEqFinrank, hfderiv]
      refine Fin.cases hvp_eig (fun i ↦ ?_) k
      by_cases hi0 : i = i₀
      · subst hi0; simp [vecs, μ, hvm_eig]
      · by_cases hi1 : i = i₁
        · subst hi1; simp [vecs, μ, hi0, hv0_eig]
        · simp only [vecs, μ, Fin.cases_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
          have horth_n : ⟪e i, n⟫_ℝ = 0 := by rw [← he0]; exact e.orthonormal.2 hi0
          have horth_e1 : ⟪e i, e₁⟫_ℝ = 0 := by rw [← he1]; exact e.orthonormal.2 hi1
          have hn_ei : ⟪n, e i⟫_ℝ = 0 := by rw [real_inner_comm, horth_n]
          have he1_ei : ⟪e₁, e i⟫_ℝ = 0 := by rw [real_inner_comm, horth_e1]
          have horth_v : ⟪v, e i⟫_ℝ = 0 := by
            rw [hv_span, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
              RCLike.conj_to_real, hn_ei, he1_ei]; ring
          exact m1FluxJacobianCLM_orth_eigenvector hdom.1 hdom.2 horth_n horth_v
    · intro k
      refine Fin.cases hlamP_abs (fun i ↦ ?_) k
      by_cases hi0 : i = i₀
      · subst hi0; simp [μ, hlamM_abs]
      · by_cases hi1 : i = i₁
        · subst hi1; simp [μ, hi0, hlam0_abs]
        · simp [μ, hi0, hlam0_abs]

/-- **Diagonalizability of the directional flux Jacobian**: for every `u ∈ realizableSet d` and
unit direction `n ∈ S^{d-1}`, the eigenspaces of the flux Jacobian span `State d`. -/
theorem iSup_eigenspace_fderiv_m1Flux_eq_top {d : ℕ} {u : State d} (hu : u ∈ realizableSet d)
    {n : Vec d} (hn : n ∈ Metric.sphere (0 : Vec d) 1) :
    ⨆ μ : ℝ, Module.End.eigenspace (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap μ = ⊤ := by
  obtain ⟨b, μ, heig, _⟩ := exists_eigenbasis_fderiv_m1Flux hu hn
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (μ i) (Module.End.mem_eigenspace_iff.mpr (heig i))

/-- **Wave-speed bound (`≤ 1`) on `realizableSet d`**: every real eigenvalue `μ` of the
directional flux Jacobian at `u ∈ realizableSet d`, `n ∈ S^{d-1}` satisfies `|μ| < 1`
(hence `|μ| ≤ 1`, justifying `λ_max = 1` in Lax–Friedrichs and graph-viscosity discretizations). -/
theorem abs_eigenvalue_fderiv_m1Flux_lt_one {d : ℕ} {u : State d} (hu : u ∈ realizableSet d)
    {n : Vec d} (hn : n ∈ Metric.sphere (0 : Vec d) 1) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap μ) :
    |μ| < 1 := by
  obtain ⟨b, eig, heig, hlt⟩ := exists_eigenbasis_fderiv_m1Flux hu hn
  obtain ⟨x, hx_mem, hx_ne⟩ := hμ.exists_hasEigenvector
  have hx_eq : (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap x = μ • x :=
    Module.End.mem_eigenspace_iff.mp hx_mem
  have hrep := b.sum_repr x
  have hdiff : ∑ i : Fin (d + 1), (b.repr x i * (eig i - μ)) • b i = 0 := by
    have hJx : (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap x =
        ∑ i : Fin (d + 1), (b.repr x i * eig i) • b i := by
      conv_lhs => rw [← hrep]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, heig i, smul_smul]
    have hμx : μ • x = ∑ i : Fin (d + 1), (b.repr x i * μ) • b i := by
      conv_lhs => rw [← hrep]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
    have hsub : (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap x - μ • x = 0 := sub_eq_zero.mpr hx_eq
    rw [hJx, hμx, ← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with i
    rw [← sub_smul, mul_sub]
  have hzero := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hdiff
  have hex : ∃ i : Fin (d + 1), b.repr x i ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hx_ne
    rw [← hrep]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hnone i, zero_smul]
  obtain ⟨i, hi⟩ := hex
  rw [← sub_eq_zero.mp ((mul_eq_zero.mp (hzero i)).resolve_left hi)]
  exact hlt i

/-! ### 5. Breakdown of Diagonalizability on the Realizable Frontier -/

private lemma m1FluxJacobianCLM_frontier_sub_id {d : ℕ} {u : State d}
    (hu : u ∈ frontier (realizableSet d)) (hu0 : 0 < u.1)
    {n : Vec d} (_hn : n ∈ Metric.sphere (0 : Vec d) 1) (h : State d) :
    let v : Vec d := u.1⁻¹ • u.2
    let c : ℝ := ⟪v, n⟫_ℝ
    m1FluxJacobianCLM u n h - c • h =
      (⟪h.2, n⟫_ℝ - c * h.1,
        (h.1 - ⟪v, h.2⟫_ℝ) • n + (⟪h.2, n⟫_ℝ - 2 * c * h.1 + c * ⟪v, h.2⟫_ℝ) • v) := by
  intro v c
  have hufr := (frontier_realizableSet d ▸ hu).2
  have hdom : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2 := by rw [hufr]; nlinarith [hu0]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), hufr, inv_mul_cancel₀ hu0.ne']
  have hr : Real.sqrt (4 - 3 * ‖v‖ ^ 2) = 1 := by rw [hv_norm]; norm_num
  rw [m1FluxJacobianCLM_eq_scaled hu0 hdom n h, hr]
  refine Prod.ext rfl ?_
  change _ - c • h.2 = _
  rw [show (4 - (1 : ℝ)) / (3 * 1) = 1 by norm_num, inv_one,
    show (3 : ℝ) / (2 + 1) = 1 by norm_num,
    show 6 * c / (1 * (2 + 1)) = 2 * c by ring,
    show 9 * c / (1 * (2 + 1) ^ 2) = c by ring,
    show 3 * c / (2 + 1) = c by ring]
  module

/-- **Jordan-block nilpotency on the nonzero frontier**: for every dimension `d`, every boundary
state `u ∈ frontier (realizableSet d)` with `0 < u.1`, and every unit direction `n ∈ S^{d-1}`,
letting `J = (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap` and `c = ⟪u.1⁻¹ • u.2, n⟫_ℝ`,
we have `(J - c • LinearMap.id) ^ 3 = 0` and `J - c • LinearMap.id ≠ 0`. -/
theorem boundary_fderiv_m1Flux_sub_id_pow_three {d : ℕ} {u : State d}
    (hu : u ∈ frontier (realizableSet d)) (hu0 : 0 < u.1)
    {n : Vec d} (hn : n ∈ Metric.sphere (0 : Vec d) 1) :
    ((fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap - ⟪u.1⁻¹ • u.2, n⟫_ℝ • LinearMap.id) ^ 3 = 0 ∧
      (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap - ⟪u.1⁻¹ • u.2, n⟫_ℝ • LinearMap.id ≠ 0 := by
  have hufr := (frontier_realizableSet d ▸ hu).2
  have hdom : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2 := by rw [hufr]; nlinarith [hu0]
  have hn_norm : ‖n‖ = 1 := mem_sphere_zero_iff_norm.mp hn
  set v : Vec d := u.1⁻¹ • u.2
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), hufr, inv_mul_cancel₀ hu0.ne']
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
  set c : ℝ := ⟪v, n⟫_ℝ
  let N : State d →ₗ[ℝ] State d :=
    (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap - c • LinearMap.id
  have hN_apply : ∀ h : State d, N h =
      (⟪h.2, n⟫_ℝ - c * h.1,
        (h.1 - ⟪v, h.2⟫_ℝ) • n + (⟪h.2, n⟫_ℝ - 2 * c * h.1 + c * ⟪v, h.2⟫_ℝ) • v) := fun h ↦ by
    dsimp [N]; rw [fderiv_m1Flux hu0 hdom n]; exact m1FluxJacobianCLM_frontier_sub_id hu hu0 hn h
  have hN1v : N (1, v) = 0 := by
    rw [hN_apply (1, v)]
    change (c - c * 1, (1 - ⟪v, v⟫_ℝ) • n + (c - 2 * c * 1 + c * ⟪v, v⟫_ℝ) • v) = (0, 0)
    rw [hvv]
    refine Prod.ext (by ring) ?_
    simp only [sub_self, zero_smul, zero_add]
    rw [show c - 2 * c * 1 + c * 1 = 0 by ring, zero_smul]
  have hN2 : ∀ h : State d, N (N h) = ((1 - c ^ 2) * (h.1 - ⟪v, h.2⟫_ℝ)) • (1, v) := fun h ↦ by
    set k0 : ℝ := ⟪h.2, n⟫_ℝ - c * h.1
    set α : ℝ := h.1 - ⟪v, h.2⟫_ℝ
    set β : ℝ := ⟪h.2, n⟫_ℝ - 2 * c * h.1 + c * ⟪v, h.2⟫_ℝ
    have hk_eq : N h = (k0, α • n + β • v) := hN_apply h
    have hk_n : ⟪α • n + β • v, n⟫_ℝ = (1 - c ^ 2) * α + c * k0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hnn]
      change α * 1 + β * c = (1 - c ^ 2) * α + c * k0
      dsimp [α, β, k0]; ring
    have hk_v : ⟪v, α • n + β • v⟫_ℝ = k0 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hvv]
      change α * c + β * 1 = k0
      dsimp [α, β, k0]; ring
    rw [hk_eq, hN_apply (k0, α • n + β • v)]
    change (⟪α • n + β • v, n⟫_ℝ - c * k0, _) = _
    rw [hk_n, hk_v]
    refine Prod.ext (by dsimp [α]; ring) ?_
    simp only [Prod.smul_snd]
    rw [sub_self, zero_smul, zero_add]
    congr 1; dsimp [α]; ring
  refine ⟨?_, ?_⟩
  · refine LinearMap.ext fun h ↦ ?_
    change (N ^ 3) h = 0
    have hpow : (N ^ 3) h = N (N (N h)) := rfl
    rw [hpow, hN2 h, map_smul, hN1v, smul_zero]
  · intro h0
    have h10 := LinearMap.congr_fun h0 (1, 0)
    rw [hN_apply (1, 0), LinearMap.zero_apply] at h10
    simp only [inner_zero_left, inner_zero_right, mul_one, mul_zero, sub_zero, zero_sub,
      add_zero, one_smul] at h10
    have hc0 : c = 0 := by
      have h1 : (-c : ℝ) = 0 := congrArg Prod.fst h10
      linarith
    have hn0 : n = 0 := by
      have h2 := congrArg Prod.snd h10
      simpa [hc0] using h2
    rw [hn0, norm_zero] at hn_norm
    norm_num at hn_norm

/-- **Breakdown of diagonalizability on `frontier (realizableSet d)`**: for every `d`, every
`u ∈ frontier (realizableSet d)` with `0 < u.1`, and every `n ∈ S^{d-1}`, the eigenspaces of the
directional flux Jacobian fail to span `State d`. -/
theorem not_iSup_eigenspace_fderiv_m1Flux_eq_top_on_frontier {d : ℕ} {u : State d}
    (hu : u ∈ frontier (realizableSet d)) (hu0 : 0 < u.1)
    {n : Vec d} (hn : n ∈ Metric.sphere (0 : Vec d) 1) :
    ⨆ μ : ℝ, Module.End.eigenspace (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap μ ≠ ⊤ := by
  obtain ⟨hpow3, hne0⟩ := boundary_fderiv_m1Flux_sub_id_pow_three hu hu0 hn
  set J : Module.End ℝ (State d) := (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap
  set c := ⟪u.1⁻¹ • u.2, n⟫_ℝ
  set N : Module.End ℝ (State d) := J - c • LinearMap.id
  have hle_ker : ∀ μ : ℝ, Module.End.eigenspace J μ ≤ LinearMap.ker N := fun μ x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx
    by_cases hμc : μ = c
    · subst hμc; rw [LinearMap.mem_ker]; simp [N, hx]
    · have hx0 : x = 0 := by
        have hNx : N x = (μ - c) • x := by simp [N, hx, sub_smul]
        have hN3x : (N ^ 3) x = (μ - c) ^ 3 • x := by
          change N (N (N x)) = (μ - c) ^ 3 • x
          rw [hNx, map_smul, hNx, map_smul, map_smul, hNx, smul_smul, smul_smul]
          ring_nf
        rw [hpow3, LinearMap.zero_apply] at hN3x
        exact (smul_eq_zero.mp hN3x.symm).resolve_left (pow_ne_zero 3 (sub_ne_zero.mpr hμc))
      rw [hx0, LinearMap.mem_ker, map_zero]
  intro htop
  have hker_top : LinearMap.ker N = ⊤ := eq_top_iff.mpr (htop ▸ iSup_le hle_ker)
  apply hne0
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ LinearMap.ker N := hker_top ▸ Submodule.mem_top
  exact LinearMap.mem_ker.mp hx

/-- **Nonexistence of an eigenbasis on `frontier (realizableSet d)`**: for every `d`, every
`u ∈ frontier (realizableSet d)` with `0 < u.1`, and every `n ∈ S^{d-1}`, the directional flux
Jacobian admits no basis of eigenvectors. -/
theorem not_exists_eigenbasis_fderiv_m1Flux_on_frontier {d : ℕ} {u : State d}
    (hu : u ∈ frontier (realizableSet d)) (hu0 : 0 < u.1)
    {n : Vec d} (hn : n ∈ Metric.sphere (0 : Vec d) 1) :
    ¬ ∃ (b : Module.Basis (Fin (d + 1)) ℝ (State d)) (μ : Fin (d + 1) → ℝ),
      ∀ i, (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap (b i) = μ i • b i := by
  rintro ⟨b, μ, heig⟩
  apply not_iSup_eigenspace_fderiv_m1Flux_eq_top_on_frontier hu hu0 hn
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (μ i) (Module.End.mem_eigenspace_iff.mpr (heig i))

/-- Concrete 1D Jordan-block witness at `u = (1, 1) ∈ frontier (realizableSet 1)` and `n = 1`:
the directional flux Jacobian has matrix `[[0, 1], [-1, 2]]` with `(J - id)^2 = 0`, `J - id ≠ 0`,
and non-spanning eigenspaces. -/
theorem jordan_witness_frontier_fin_one :
    let u : State 1 := (1, WithLp.toLp 2 (fun _ ↦ 1))
    let n : Vec 1 := WithLp.toLp 2 (fun _ ↦ 1)
    u ∈ frontier (realizableSet 1) ∧ 0 < u.1 ∧ n ∈ Metric.sphere (0 : Vec 1) 1 ∧
      m1FluxJacobianMatrix u n =
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 2)) ∧
      ((fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap - LinearMap.id) ^ 2 = 0 ∧
      (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap - LinearMap.id ≠ 0 ∧
      ⨆ μ : ℝ, Module.End.eigenspace (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap μ ≠ ⊤ := by
  intro u n
  have hu_fr : u ∈ frontier (realizableSet 1) := by
    rw [frontier_realizableSet, mem_ofPred_eq, vec_one_norm_eq_abs]; norm_num [u]
  have hu0 : 0 < u.1 := by norm_num [u]
  have hn_mem : n ∈ Metric.sphere (0 : Vec 1) 1 := by
    rw [mem_sphere_zero_iff_norm, vec_one_norm_eq_abs]; norm_num [n]
  have hdom : 3 * ‖u.2‖ ^ 2 < 4 * u.1 ^ 2 := by rw [vec_one_norm_eq_abs]; norm_num [u]
  have hc : ⟪u.1⁻¹ • u.2, n⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [u, n]
  have hCLM_apply : ∀ h : State 1, m1FluxJacobianCLM u n h =
      (h.2.ofLp 0, WithLp.toLp 2 (fun _ ↦ 2 * h.2.ofLp 0 - h.1)) := by
    intro h
    have hsub := m1FluxJacobianCLM_frontier_sub_id hu_fr hu0 hn_mem h
    dsimp only at hsub
    rw [hc, one_smul] at hsub
    have hfst : (m1FluxJacobianCLM u n h).1 = h.2.ofLp 0 := by
      have h1 := congrArg Prod.fst hsub
      simp only [Prod.fst_sub, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
        conj_trivial, one_mul, n] at h1
      linarith
    refine Prod.ext hfst (by
      ext i; fin_cases i
      change (m1FluxJacobianCLM u n h).2.ofLp 0 = 2 * h.2.ofLp 0 - h.1
      have h2 := congrArg (fun z : State 1 ↦ z.2.ofLp 0) hsub
      simp only [Prod.snd_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, one_mul, mul_one,
        u, n] at h2
      linarith)
  let N : State 1 →ₗ[ℝ] State 1 := (fderiv ℝ (fun w ↦ m1Flux w n) u).toLinearMap - LinearMap.id
  have hN_apply : ∀ h : State 1, N h =
      (h.2.ofLp 0 - h.1, WithLp.toLp 2 (fun _ ↦ h.2.ofLp 0 - h.1)) := fun h ↦ by
    dsimp [N]
    rw [fderiv_m1Flux hu0 hdom n, hCLM_apply h]
    refine Prod.ext rfl (by ext i; fin_cases i; simp; ring)
  refine ⟨hu_fr, hu0, hn_mem, ?_, ?_, ?_,
    not_iSup_eigenspace_fderiv_m1Flux_eq_top_on_frontier hu_fr hu0 hn_mem⟩
  · ext i j
    rw [m1FluxJacobianMatrix_apply, stateEquivVec_symm_apply, hCLM_apply]
    fin_cases i <;> fin_cases j <;> simp [stateEquivVec_apply, Fin.tail]
  · refine LinearMap.ext fun h ↦ ?_
    change (N ^ 2) h = (0, 0)
    change N (N h) = (0, 0)
    rw [hN_apply h, hN_apply]
    refine Prod.ext (by ring) (by ext i; fin_cases i; simp)
  · intro h0
    have h10 := LinearMap.congr_fun h0 (1, 0)
    change N (1, 0) = 0 at h10
    rw [hN_apply] at h10
    have := congrArg Prod.fst h10
    norm_num at this

end Papers.arxiv_2509_07689
