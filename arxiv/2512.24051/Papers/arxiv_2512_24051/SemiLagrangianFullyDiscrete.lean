module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.FiniteDifferenceFullyDiscrete
public import Papers.arxiv_2512_24051.SemiLagrangianAdjoint

/-!
# Fully Discrete Semi-Lagrangian Scheme and $L^1$ / $L^p$ Convergence Rates

Section 3.2 (lines 837–871) fully discrete semi-Lagrangian scheme `\eqref{HJhk}` on the periodic
Cartesian grid `\mathcal{G}` with piecewise-multilinear $\mathbb{Q}_1$ spatial interpolation
`\mathcal{I}[u_n^\varepsilon]`, semi-discrete vs. fully discrete $L^\infty$ comparison bound
`O(h / \Delta t)` (Proposition 3.7, `\label{prop:stima_semi_fully_semilag}`, lines 852–858), and
fully discrete $L^1$ and $L^p$ convergence rates (Corollary 3.8, lines 861–871) for Alessio Basti
and Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex Hamilton–Jacobi
equations"* (`arXiv:2512.24051v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Periodic multilinear interpolation and fully discrete SL scheme (`\eqref{HJhk}`)**:
  `gridMultilinearInterp`, `continuous_gridMultilinearInterp`,
  `isLatticePeriodic_gridMultilinearInterp`, `abs_gridMultilinearInterp_sub_le`,
  `gridSLStep`, `gridSLScheme`, `gridSLScheme_terminal`, `gridSLScheme_eq_gridSLStep`,
  `exists_gridSLStep_min`, `fullyDiscreteSL`, `fullyDiscreteSL_gridNode`,
  `continuous_fullyDiscreteSL`, and `isLatticePeriodic_fullyDiscreteSL`.
- **Proposition 3.7 (`\label{prop:stima_semi_fully_semilag}`)**:
  `prop_stima_semi_fully_semilag` and `prop_stima_semi_fully_semilag_eLpNorm`.
- **Corollary 3.8 (lines 861–871)**:
  `cor_stima_fully_sl_L1`, `cor_stima_fully_sl_L1_eLpNorm`, `cor_stima_fully_sl_Lp`, and
  `cor_stima_fully_sl`.

## Source correspondence

- `error_et_adjoint_6.tex` (`arXiv:2512.24051v2`), lines 837–871:
  - Fully discrete semi-Lagrangian scheme `\eqref{HJhk}` and `\tilde u_n^\varepsilon`
    (lines 838–848): `gridMultilinearInterp`, `gridSLStep`, `gridSLScheme`, `fullyDiscreteSL`,
    `exists_gridSLStep_min`, `fullyDiscreteSL_gridNode`.
  - Proposition 3.7 (`\label{prop:stima_semi_fully_semilag}`, lines 852–858):
    `prop_stima_semi_fully_semilag` and `prop_stima_semi_fully_semilag_eLpNorm`.
  - Corollary 3.8 (lines 861–871): `cor_stima_fully_sl_L1`, `cor_stima_fully_sl_L1_eLpNorm`,
    `cor_stima_fully_sl_Lp`, and `cor_stima_fully_sl`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Periodic Multilinear Interpolation and Fully Discrete SL Scheme `\eqref{HJhk}` -/

section FullyDiscreteSL

variable {d : ℕ}

/-- Piecewise-multilinear $\mathbb{Q}_1$ interpolant `\mathcal{I}[\varphi]` on `ℝ^d` of a periodic
grid function `φ : (Fin d → Fin I) → ℝ` at uniform grid spacing `h = 1 / I`. -/
def gridMultilinearInterp (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ) (WithLp.ofLp x)

lemma gridMultilinearInterp_def (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ) :
    gridMultilinearInterp I φ = fun x ↦
      NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ) (WithLp.ofLp x) := by
  ext x; rw [gridMultilinearInterp]

@[simp, grind =]
lemma gridMultilinearInterp_apply (I : ℕ) [NeZero I] (φ : (Fin d → Fin I) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridMultilinearInterp I φ x =
      NumericalAnalysis.gridTensorInterp ((I : ℝ)⁻¹) (gridLift I φ) (WithLp.ofLp x) := by
  rw [gridMultilinearInterp_def]

theorem continuous_gridMultilinearInterp {I : ℕ} [NeZero I] (φ : (Fin d → Fin I) → ℝ) :
    Continuous (gridMultilinearInterp I φ) := by
  rw [gridMultilinearInterp_def]
  exact continuous_gridTensorInterp_gridLift φ

theorem isLatticePeriodic_gridMultilinearInterp {I : ℕ} [NeZero I] (φ : (Fin d → Fin I) → ℝ) :
    Dynamics.IsLatticePeriodic (gridMultilinearInterp I φ) := by
  rw [gridMultilinearInterp_def]
  exact isLatticePeriodic_gridTensorInterp_gridLift φ

lemma gridMultilinearInterp_gridNode {I : ℕ} [NeZero I] (φ : (Fin d → Fin I) → ℝ)
    (idx : Fin d → Fin I) :
    gridMultilinearInterp I φ (gridNodeVec d I (fun j ↦ (idx j : ℤ))) = φ idx := by
  rw [gridMultilinearInterp_apply, gridTensorInterp_gridLift_fin]

/-- $L^\infty$ nonexpansiveness of the piecewise-multilinear grid interpolant
`gridMultilinearInterp I`. -/
theorem abs_gridMultilinearInterp_sub_le {I : ℕ} [NeZero I] {φ ψ : (Fin d → Fin I) → ℝ}
    {M : ℝ} (hM : ∀ idx, |φ idx - ψ idx| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    |gridMultilinearInterp I φ x - gridMultilinearInterp I ψ x| ≤ M := by
  have hh : 0 < (I : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos I))
  rw [gridMultilinearInterp_apply, gridMultilinearInterp_apply]
  refine NumericalAnalysis.abs_gridTensorInterp_sub_le hh (gridLift I φ) (gridLift I ψ)
    (WithLp.ofLp x) fun z _ ↦ ?_
  rw [gridLift_apply, gridLift_apply]
  exact hM _

private lemma abs_gridMultilinearInterp_sub_of_nodal_error {I : ℕ} [NeZero I]
    {φ : (Fin d → Fin I) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hf_per : Dynamics.IsLatticePeriodic f) (hf_lip : LipschitzWith K f)
    {E : ℝ} (hE : ∀ idx : Fin d → Fin I,
      |φ idx - f (gridNodeVec d I (fun j ↦ (idx j : ℤ)))| ≤ E)
    (x : EuclideanSpace ℝ (Fin d)) :
    |gridMultilinearInterp I φ x - f x| ≤ E + (K : ℝ) * Real.sqrt d * (I : ℝ)⁻¹ := by
  let φ_f : (Fin d → Fin I) → ℝ := fun idx ↦ f (gridNodeVec d I (fun j ↦ (idx j : ℤ)))
  have h1 : |gridMultilinearInterp I φ x - gridMultilinearInterp I φ_f x| ≤ E :=
    abs_gridMultilinearInterp_sub_le hE x
  have hlift : gridLift I φ_f = fun z ↦ f (gridNodeVec d I z) :=
    funext (gridLift_eval_gridNodeVec hf_per)
  have h2 : |gridMultilinearInterp I φ_f x - f x| ≤ (K : ℝ) * Real.sqrt d * (I : ℝ)⁻¹ := by
    rw [gridMultilinearInterp_apply, hlift]
    exact abs_gridTensorInterp_sub_le_of_lipschitzWith_euclid hf_lip x
  have htri := abs_sub_le (gridMultilinearInterp I φ x) (gridMultilinearInterp I φ_f x) (f x)
  linarith

/-- Single backward step of the fully discrete semi-Lagrangian scheme `\eqref{HJhk}` (line 842)
on the periodic Cartesian grid `\mathcal{G}` (`h = 1 / I`). -/
def gridSLStep (H₀ V : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ)
    (φ : (Fin d → Fin I) → ℝ) (idx : Fin d → Fin I) : ℝ :=
  slStep H₀ V dt (gridMultilinearInterp I φ) (gridNodeVec d I (fun j ↦ (idx j : ℤ)))

lemma gridSLStep_def (H₀ V : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ)
    (φ : (Fin d → Fin I) → ℝ) (idx : Fin d → Fin I) :
    gridSLStep H₀ V I dt φ idx =
      slStep H₀ V dt (gridMultilinearInterp I φ) (gridNodeVec d I (fun j ↦ (idx j : ℤ))) := by
  rw [gridSLStep]

/-- Attainment of an optimal control in the nodal minimization `\eqref{HJhk}` for every `0 < dt`
and every grid node `idx : Fin d → Fin I`. -/
theorem exists_gridSLStep_min {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_conv : ConvexOn ℝ Set.univ H₀) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : ℕ) [NeZero I] {dt : ℝ} (hdt : 0 < dt) (φ : (Fin d → Fin I) → ℝ)
    (idx : Fin d → Fin I) :
    ∃ α ∈ lagrangianDom H₀,
      gridSLStep H₀ V I dt φ idx =
        gridMultilinearInterp I φ (gridNodeVec d I (fun j ↦ (idx j : ℤ)) - dt • α) +
          dt * (lagrangianOf H₀ α + V (gridNodeVec d I (fun j ↦ (idx j : ℤ)))) := by
  obtain ⟨M, -, hM⟩ := (isLatticePeriodic_gridMultilinearInterp φ).exists_abs_le
    (continuous_gridMultilinearInterp φ)
  have hbdd : BddBelow (Set.range (gridMultilinearInterp I φ)) :=
    ⟨-M, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hM y)).1⟩
  rw [gridSLStep_def]
  exact exists_slStep_min_of_continuous hH₀_conv V (gridMultilinearInterp I φ)
    (continuous_gridMultilinearInterp φ) hbdd hdt _

/-- Grid iterates `u_n^\varepsilon : (Fin d → Fin I) → ℝ` of the fully discrete semi-Lagrangian
scheme `\eqref{HJhk}` (lines 840–846), defined backward from `u_N^\varepsilon(x_i) = g(x_i)`. -/
def gridSLScheme (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ)
    (N n : ℕ) : (Fin d → Fin I) → ℝ :=
  Nat.iterate (gridSLStep H₀ V I dt) (N - n)
    (fun idx ↦ g (gridNodeVec d I (fun j ↦ (idx j : ℤ))))

lemma gridSLScheme_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ)
    (N n : ℕ) :
    gridSLScheme H₀ V g I dt N n =
      Nat.iterate (gridSLStep H₀ V I dt) (N - n)
        (fun idx ↦ g (gridNodeVec d I (fun j ↦ (idx j : ℤ)))) := by
  rw [gridSLScheme]

theorem gridSLScheme_of_le (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ)
    {N n : ℕ} (hN : N ≤ n) (idx : Fin d → Fin I) :
    gridSLScheme H₀ V g I dt N n idx = g (gridNodeVec d I (fun j ↦ (idx j : ℤ))) := by
  rw [gridSLScheme_def, Nat.sub_eq_zero_of_le hN]; rfl

@[simp, grind =]
theorem gridSLScheme_terminal (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I] (dt : ℝ)
    (N : ℕ) (idx : Fin d → Fin I) :
    gridSLScheme H₀ V g I dt N N idx = g (gridNodeVec d I (fun j ↦ (idx j : ℤ))) :=
  gridSLScheme_of_le H₀ V g I dt le_rfl idx

theorem gridSLScheme_eq_gridSLStep (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I]
    (dt : ℝ) {N n : ℕ} (hn : n < N) (idx : Fin d → Fin I) :
    gridSLScheme H₀ V g I dt N n idx =
      gridSLStep H₀ V I dt (gridSLScheme H₀ V g I dt N (n + 1)) idx := by
  rw [gridSLScheme_def, show N - n = (N - (n + 1)) + 1 by omega, Function.iterate_succ_apply']; rfl

/-- Piecewise-multilinear extension `\tilde u_n^\varepsilon := \mathcal{I}[u_n^\varepsilon]`
(line 847) of the fully discrete semi-Lagrangian scheme onto `EuclideanSpace ℝ (Fin d)`. -/
def fullyDiscreteSL (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I]
    (dt : ℝ) (N n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gridMultilinearInterp I (gridSLScheme H₀ V g I dt N n) x

lemma fullyDiscreteSL_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I]
    (dt : ℝ) (N n : ℕ) :
    fullyDiscreteSL H₀ V g I dt N n =
      gridMultilinearInterp I (gridSLScheme H₀ V g I dt N n) := by
  ext x; rw [fullyDiscreteSL]

@[simp, grind =]
lemma fullyDiscreteSL_apply (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I]
    (dt : ℝ) (N n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    fullyDiscreteSL H₀ V g I dt N n x =
      gridMultilinearInterp I (gridSLScheme H₀ V g I dt N n) x := by
  rw [fullyDiscreteSL_def]

theorem fullyDiscreteSL_gridNode (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I]
    (dt : ℝ) (N n : ℕ) (idx : Fin d → Fin I) :
    fullyDiscreteSL H₀ V g I dt N n (gridNodeVec d I (fun j ↦ (idx j : ℤ))) =
      gridSLScheme H₀ V g I dt N n idx := by
  rw [fullyDiscreteSL_apply, gridMultilinearInterp_gridNode]

theorem continuous_fullyDiscreteSL (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (I : ℕ) [NeZero I]
    (dt : ℝ) (N n : ℕ) :
    Continuous (fullyDiscreteSL H₀ V g I dt N n) := by
  rw [fullyDiscreteSL_def]
  exact continuous_gridMultilinearInterp _

theorem isLatticePeriodic_fullyDiscreteSL (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : ℕ) [NeZero I] (dt : ℝ) (N n : ℕ) :
    Dynamics.IsLatticePeriodic (fullyDiscreteSL H₀ V g I dt N n) := by
  rw [fullyDiscreteSL_def]
  exact isLatticePeriodic_gridMultilinearInterp _

end FullyDiscreteSL

/-! ### Proposition 3.7 and Corollary 3.8 ($L^\infty$, $L^1$, and $L^p$ Convergence Rates) -/

section FullyDiscreteSLEstimates

variable {d : ℕ}

private lemma abs_slStep_sub_slStep_le {H₀ V v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (hv_bdd : BddBelow (Set.range v))
    (hw_bdd : BddBelow (Set.range w)) {dt E : ℝ} (hdt : 0 ≤ dt)
    (hvw : ∀ y, |v y - w y| ≤ E) (x : EuclideanSpace ℝ (Fin d)) :
    |slStep H₀ V dt v x - slStep H₀ V dt w x| ≤ E := by
  have hside : ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ),
      BddBelow (Set.range f₁) → (∀ y, f₁ y - f₂ y ≤ E) →
      slStep H₀ V dt f₁ x - slStep H₀ V dt f₂ x ≤ E := fun f₁ f₂ hf₁ hle ↦ by
    obtain ⟨m₁, hm₁⟩ := hf₁
    have hbdd₁ : BddBelow {r : ℝ | ∃ α ∈ lagrangianDom H₀,
        r = f₁ (x - dt • α) + dt * (lagrangianOf H₀ α + V x)} :=
      ⟨m₁ + dt * (-H₀ 0 + V x), fun _ ⟨α, hα, hr⟩ ↦ hr ▸ by
        linarith [hm₁ ⟨x - dt • α, rfl⟩,
          mul_le_mul_of_nonneg_left (neg_apply_zero_le_lagrangianOf hα) hdt]⟩
    rw [sub_le_comm, slStep_def, slStep_def]
    refine le_csInf ⟨_, ⟨0, zero_mem_lagrangianDom hH₀, rfl⟩⟩ fun _ ⟨α, hα, hr⟩ ↦ hr ▸ ?_
    have h1 := csInf_le hbdd₁ ⟨α, hα, rfl⟩
    linarith [hle (x - dt • α)]
  have h1 := hside v w hv_bdd (fun y ↦ (abs_le.mp (hvw y)).2)
  have h2 := hside w v hw_bdd (fun y ↦ by linarith [(abs_le.mp (hvw y)).1])
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma abs_gridSLScheme_sub_slValue_le {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T dt : ℝ} {I N : ℕ} [NeZero I]
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 ≤ T) (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) :
    ∀ n : ℕ, n ≤ N → ∀ idx : Fin d → Fin I,
      |gridSLScheme H₀ V g I dt N n idx -
          slValue H₀ V g dt N n (gridNodeVec d I (fun j ↦ (idx j : ℤ)))| ≤
        ((N - n : ℕ) : ℝ) * ((T * (Kv : ℝ) + (Kg : ℝ)) * Real.sqrt d * (I : ℝ)⁻¹) := by
  set Ksp : ℝ := T * (Kv : ℝ) + (Kg : ℝ)
  have hKsp_nn : 0 ≤ Ksp := by positivity
  suffices h : ∀ k n : ℕ, k = N - n → n ≤ N → ∀ idx : Fin d → Fin I,
      |gridSLScheme H₀ V g I dt N n idx -
          slValue H₀ V g dt N n (gridNodeVec d I (fun j ↦ (idx j : ℤ)))| ≤
        (k : ℝ) * (Ksp * Real.sqrt d * (I : ℝ)⁻¹) by
    intro n hn idx; exact h (N - n) n rfl hn idx
  intro k; induction k with
  | zero =>
    intro n hk _ idx
    have hNn : N ≤ n := by omega
    rw [gridSLScheme_of_le H₀ V g I dt hNn idx, slValue_of_le H₀ V g dt hNn, sub_self, abs_zero,
      Nat.cast_zero, zero_mul]
  | succ k ih =>
    intro n hk hn_le idx
    have hn_lt : n < N := by omega
    have hih : ∀ idx' : Fin d → Fin I,
        |gridSLScheme H₀ V g I dt N (n + 1) idx' -
            slValue H₀ V g dt N (n + 1) (gridNodeVec d I (fun j ↦ (idx' j : ℤ)))| ≤
          (k : ℝ) * (Ksp * Real.sqrt d * (I : ℝ)⁻¹) :=
      ih (n + 1) (by omega) hn_lt
    have hlip_next := lipschitzWith_slValue hH₀ hV hg hdt.le hNT hn_lt
    have hper_next := isLatticePeriodic_slValue (H₀ := H₀) hV.isLatticePeriodic
      hg.isLatticePeriodic dt N (n + 1)
    have hinterp : ∀ y : EuclideanSpace ℝ (Fin d),
        |gridMultilinearInterp I (gridSLScheme H₀ V g I dt N (n + 1)) y -
            slValue H₀ V g dt N (n + 1) y| ≤
          ((k + 1 : ℕ) : ℝ) * (Ksp * Real.sqrt d * (I : ℝ)⁻¹) := fun y ↦ by
      have h1 := abs_gridMultilinearInterp_sub_of_nodal_error hper_next hlip_next hih y
      rw [Real.coe_toNNReal Ksp hKsp_nn] at h1
      exact h1.trans_eq (by push_cast; ring)
    obtain ⟨M₁, -, hM₁⟩ :=
      (isLatticePeriodic_gridMultilinearInterp
        (gridSLScheme H₀ V g I dt N (n + 1))).exists_abs_le
        (continuous_gridMultilinearInterp _)
    obtain ⟨M₂, -, hM₂⟩ := hper_next.exists_abs_le hlip_next.continuous
    have hbdd₁ : BddBelow (Set.range (gridMultilinearInterp I
        (gridSLScheme H₀ V g I dt N (n + 1)))) :=
      ⟨-M₁, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hM₁ y)).1⟩
    have hbdd₂ : BddBelow (Set.range (slValue H₀ V g dt N (n + 1))) :=
      ⟨-M₂, by rintro _ ⟨y, rfl⟩; exact (abs_le.mp (hM₂ y)).1⟩
    have hstep_val : slValue H₀ V g dt N n (gridNodeVec d I (fun j ↦ (idx j : ℤ))) =
        slStep H₀ V dt (slValue H₀ V g dt N (n + 1))
          (gridNodeVec d I (fun j ↦ (idx j : ℤ))) := by
      rw [slValue_eq_slScheme hH₀ hV hg hdt hn_le, slScheme_eq_slStep H₀ V g dt hn_lt]
      congr 1; ext y; exact (slValue_eq_slScheme hH₀ hV hg hdt hn_lt y).symm
    rw [gridSLScheme_eq_gridSLStep H₀ V g I dt hn_lt idx, gridSLStep_def, hstep_val]
    exact abs_slStep_sub_slStep_le hH₀ hbdd₁ hbdd₂ hdt.le hinterp _

/-- **Proposition 3.7 (`\label{prop:stima_semi_fully_semilag}`, lines 852–858): Semi-Discrete vs.
Fully Discrete Semi-Lagrangian $L^\infty$ Bound `O(h / Δt)`**.
Under `(H1)`–`(H2)`, `(V1)`, `(G1)`, there exists `C > 0` independent of `I, dt, N` such that
`|u_n^{Δt}(x) - \tilde u_n^ε(x)| ≤ C * ((1 / I) / Δt)` uniformly for `n ≤ N` and `x ∈ ℝ^d`. -/
theorem prop_stima_semi_fully_semilag {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, 0 < dt → (N : ℝ) * dt = T →
        ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
          |slValue H₀ V g dt N n x - fullyDiscreteSL H₀ V g I dt N n x| ≤
            C * ((I : ℝ)⁻¹ / dt) := by
  let Ksp : ℝ := T * (Kv : ℝ) + (Kg : ℝ)
  have hKsp_nn : 0 ≤ Ksp := by positivity
  let C : ℝ := 2 * T * Ksp * Real.sqrt d + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {I N} _ {dt} hdt hNT n hn x ↦ ?_⟩
  have hN_pos : 1 ≤ N := by
    by_contra! hN0
    obtain rfl : N = 0 := by omega
    rw [Nat.cast_zero, zero_mul] at hNT
    linarith
  have hnodal := abs_gridSLScheme_sub_slValue_le (I := I) hH₀ hV hg hT.le hdt hNT n hn
  have hlip := lipschitzWith_slValue hH₀ hV hg hdt.le hNT hn
  have hper := isLatticePeriodic_slValue (H₀ := H₀) hV.isLatticePeriodic hg.isLatticePeriodic dt N n
  have hfull := abs_gridMultilinearInterp_sub_of_nodal_error hper hlip hnodal x
  rw [Real.coe_toNNReal Ksp hKsp_nn, ← fullyDiscreteSL_apply, abs_sub_comm] at hfull
  have hNn_le : ((N - n : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have h1 : ((N - n : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N n)
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    linarith
  have hN_eq : (N : ℝ) = T / dt := by field_simp [hdt.ne']; exact hNT
  have hh_nn : 0 ≤ (I : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg I)
  calc
    |slValue H₀ V g dt N n x - fullyDiscreteSL H₀ V g I dt N n x|
      ≤ (((N - n : ℕ) : ℝ) + 1) * (Ksp * Real.sqrt d * (I : ℝ)⁻¹) := by
        linarith
    _ ≤ (2 * (N : ℝ)) * (Ksp * Real.sqrt d * (I : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hNn_le (by positivity)
    _ = (2 * T * Ksp * Real.sqrt d) * ((I : ℝ)⁻¹ / dt) := by
        rw [hN_eq]; field_simp [hdt.ne']
    _ ≤ C * ((I : ℝ)⁻¹ / dt) := by
        dsimp only [C]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hh_nn hdt.le)

/-- `eLpNorm ... ⊤` version of Proposition 3.7 on `fundamentalCube d`. -/
theorem prop_stima_semi_fully_semilag_eLpNorm {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, 0 < dt → (N : ℝ) * dt = T →
        ∀ n : ℕ, n ≤ N →
          eLpNorm (fun x ↦ slValue H₀ V g dt N n x - fullyDiscreteSL H₀ V g I dt N n x) ⊤
              (volume.restrict (Dynamics.fundamentalCube d)) ≤
            ENNReal.ofReal (C * ((I : ℝ)⁻¹ / dt)) := by
  obtain ⟨C, hC_pos, hC⟩ := prop_stima_semi_fully_semilag hH₀ hV hg hT
  refine ⟨C, hC_pos, fun {I N} _ {dt} hdt hNT n hn ↦ ?_⟩
  have hcont : Continuous
      (fun x ↦ slValue H₀ V g dt N n x - fullyDiscreteSL H₀ V g I dt N n x) :=
    (lipschitzWith_slValue hH₀ hV hg hdt.le hNT hn).continuous.sub
      (continuous_fullyDiscreteSL H₀ V g I dt N n)
  exact (eLpNorm_le_of_ae_bound hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hC hdt hNT n hn x)).trans_eq (by simp)

private lemma continuous_fullyDiscreteSL_sub_visc {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T dt : ℝ} {I N n : ℕ} [NeZero I] (hdt : 0 < dt) (hNT : (N : ℝ) * dt = T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBackwardSeparableHJSolution H₀ V g T u)
    (hn : n ≤ N) :
    Continuous (fun x ↦ fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x) := by
  have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T :=
    ⟨by positivity, by rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le⟩
  exact (continuous_fullyDiscreteSL H₀ V g I dt N n).sub
    ((isBackwardSeparableHJSolution_iff.mp hu).1.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hn_mem, trivial⟩)

/-- **Corollary 3.8 ($L^1$ part, lines 861–865): Fully Discrete Semi-Lagrangian $L^1$ Rate
`O(Δt + h / Δt)`**. -/
theorem cor_stima_fully_sl_L1 {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, 0 < dt → (N : ℝ) * dt = T →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
          ∀ n : ℕ, n ≤ N →
            ∫ x in Dynamics.fundamentalCube d,
              |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x| ≤
                C * (dt + (I : ℝ)⁻¹ / dt) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := thm_stima_L1_semilag hH₀ hV hg hT
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := prop_stima_semi_fully_semilag hH₀ hV hg hT
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  refine ⟨C, hC_pos, fun {I N} _ {dt} hdt hNT u hu n hn ↦ ?_⟩
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ |fullyDiscreteSL H₀ V g I dt N n x - slValue H₀ V g dt N n x|
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x|
  have hc_sl : Continuous (slValue H₀ V g dt N n) :=
    (lipschitzWith_slValue hH₀ hV hg hdt.le hNT hn).continuous
  have hc_u : Continuous (u ((n : ℝ) * dt)) := by
    have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T :=
      ⟨by positivity, by rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le⟩
    exact (isBackwardSeparableHJSolution_iff.mp hu).1.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hn_mem, trivial⟩
  have hc_err : Continuous (fun x ↦ |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x|) :=
    (continuous_fullyDiscreteSL_sub_visc hdt hNT hu hn).abs
  have hc_f₁ : Continuous f₁ := ((continuous_fullyDiscreteSL H₀ V g I dt N n).sub hc_sl).abs
  have hc_f₂ : Continuous f₂ := (hc_sl.sub hc_u).abs
  have hint (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Continuous φ) :
      IntegrableOn φ (Dynamics.fundamentalCube d) volume := by
    rw [IntegrableOn, Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def,
      volume_restrict_unitCubeIco_eq]
    exact hφ.continuousOn.integrableOn_compact (isCompact_unitCube d)
  have hf₁_int : ∫ x in Dynamics.fundamentalCube d, f₁ x ≤ C₂ * ((I : ℝ)⁻¹ / dt) := by
    calc
      ∫ x in Dynamics.fundamentalCube d, f₁ x
        ≤ ∫ _x in Dynamics.fundamentalCube d, (C₂ * ((I : ℝ)⁻¹ / dt)) :=
          integral_mono (hint f₁ hc_f₁) (integrableOn_const (hs := by
            rw [Dynamics.volume_fundamentalCube]; exact ENNReal.one_ne_top)) fun x ↦ by
            dsimp only [f₁]; rw [abs_sub_comm]; exact hC₂ hdt hNT n hn x
      _ = C₂ * ((I : ℝ)⁻¹ / dt) := by
          rw [setIntegral_const, Measure.real_def, Dynamics.volume_fundamentalCube,
            ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hf₂_int : ∫ x in Dynamics.fundamentalCube d, f₂ x ≤ C₁ * dt := hC₁ hdt hNT u hu n hn
  have hle_sum : ∫ x in Dynamics.fundamentalCube d,
        |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x| ≤
      (∫ x in Dynamics.fundamentalCube d, f₁ x) + ∫ x in Dynamics.fundamentalCube d, f₂ x := by
    refine (integral_mono (hint _ hc_err) ((hint f₁ hc_f₁).add (hint f₂ hc_f₂)) fun x ↦
      abs_sub_le _ _ _).trans_eq (integral_add (hint f₁ hc_f₁) (hint f₂ hc_f₂))
  have hh_div_nn : 0 ≤ (I : ℝ)⁻¹ / dt :=
    div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg I)) hdt.le
  calc
    ∫ x in Dynamics.fundamentalCube d, |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x|
      ≤ C₂ * ((I : ℝ)⁻¹ / dt) + C₁ * dt := by linarith
    _ ≤ C * ((I : ℝ)⁻¹ / dt) + C * dt :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hh_div_nn)
          (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hdt.le)
    _ = C * (dt + (I : ℝ)⁻¹ / dt) := by ring

/-- `eLpNorm ... 1` version of Corollary 3.8 on `fundamentalCube d`. -/
theorem cor_stima_fully_sl_L1_eLpNorm {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, 0 < dt → (N : ℝ) * dt = T →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
          ∀ n : ℕ, n ≤ N →
            eLpNorm (fun x ↦ fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x) 1
                (volume.restrict (Dynamics.fundamentalCube d)) ≤
              ENNReal.ofReal (C * (dt + (I : ℝ)⁻¹ / dt)) := by
  obtain ⟨C, hC_pos, hC⟩ := cor_stima_fully_sl_L1 hH₀ hV hg hT
  refine ⟨C, hC_pos, fun {I N} _ {dt} hdt hNT u hu n hn ↦ ?_⟩
  have hcont := continuous_fullyDiscreteSL_sub_visc (I := I) hdt hNT hu hn
  have hint : IntegrableOn (fun x ↦ |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x|)
      (Dynamics.fundamentalCube d) volume := by
    rw [IntegrableOn, Dynamics.fundamentalCube_def, ← MeasureTheory.unitCubeIco_def,
      volume_restrict_unitCubeIco_eq]
    exact hcont.abs.continuousOn.integrableOn_compact (isCompact_unitCube d)
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
  have hlin : (∫⁻ x in Dynamics.fundamentalCube d,
        ‖fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x‖ₑ) =
      ENNReal.ofReal (∫ x in Dynamics.fundamentalCube d,
        |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x|) := by
    have heq : (fun x ↦ ‖fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x‖ₑ) =
        fun x ↦ ENNReal.ofReal |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x| := by
      ext x; exact Real.eNorm_eq_ofReal_abs _
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  rw [hlin]
  exact ENNReal.ofReal_le_ofReal (hC hdt hNT u hu n hn)

/-- **Corollary 3.8 ($L^p$ part, lines 866–871): Fully Discrete Semi-Lagrangian $L^p$ Rate**.
For all `p ∈ [1, ∞]`,
`‖\tilde u_n^ε - u(·, n Δt)‖_{L^p(𝕋^d)} ≤ C (Δt + h / Δt)^{1/p} (Δt^{1/2} + h / Δt)^{1 - 1/p}`
with `h = 1 / I`. -/
theorem cor_stima_fully_sl_Lp {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, 0 < dt → (N : ℝ) * dt = T →
          ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
            ∀ n : ℕ, n ≤ N →
              eLpNorm (fun x ↦ fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x) p
                  (volume.restrict (Dynamics.fundamentalCube d)) ≤
                ENNReal.ofReal (C * (dt + (I : ℝ)⁻¹ / dt) ^ p.toReal⁻¹ *
                  (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) ^ (1 - p.toReal⁻¹)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := cor_stima_fully_sl_L1 hH₀ hV hg hT
  obtain ⟨C_inf, hC_inf_pos, hC_inf⟩ := thm_stima_Linfty_semilag hH₀ hV hg hT
  obtain ⟨C_sf, hC_sf_pos, hC_sf⟩ := prop_stima_semi_fully_semilag hH₀ hV hg hT
  let C : ℝ := max C₁ (max C_inf C_sf)
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  refine ⟨C, hC_pos, fun p hp {I N} _ {dt} hdt hNT u hu n hn ↦ ?_⟩
  have hh_div_nn : 0 ≤ (I : ℝ)⁻¹ / dt :=
    div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg I)) hdt.le
  have hE₁_pos : 0 < dt + (I : ℝ)⁻¹ / dt := add_pos_of_pos_of_nonneg hdt hh_div_nn
  have hE₂_pos : 0 < dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hdt _) hh_div_nn
  have hcont := continuous_fullyDiscreteSL_sub_visc (I := I) hdt hNT hu hn
  have hl1 : ∫ x in Dynamics.fundamentalCube d,
      |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x| ≤
        C * (dt + (I : ℝ)⁻¹ / dt) :=
    (hC₁ hdt hNT u hu n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ _) hE₁_pos.le)
  have hlinf : ∀ x, |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x| ≤
      C * (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) := fun x ↦ by
    have htri := abs_sub_le (fullyDiscreteSL H₀ V g I dt N n x) (slValue H₀ V g dt N n x)
      (u ((n : ℝ) * dt) x)
    have h1 := hC_sf (I := I) hdt hNT n hn x
    rw [abs_sub_comm] at h1
    have h2 := hC_inf hdt hNT u hu n hn x
    rw [Real.sqrt_eq_rpow] at h2
    have hC_inf_le : C_inf ≤ C := (le_max_left C_inf C_sf).trans (le_max_right C₁ _)
    have hC_sf_le : C_sf ≤ C := (le_max_right C_inf C_sf).trans (le_max_right C₁ _)
    calc
      |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x|
        ≤ C_sf * ((I : ℝ)⁻¹ / dt) + C_inf * dt ^ (1 / 2 : ℝ) := by linarith
      _ ≤ C * ((I : ℝ)⁻¹ / dt) + C * dt ^ (1 / 2 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hC_sf_le hh_div_nn)
            (mul_le_mul_of_nonneg_right hC_inf_le (Real.rpow_nonneg hdt.le _))
      _ = C * (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) := by ring
  have hinterp := eLpNorm_fundamentalCube_le_of_l1_linf hp hcont.aestronglyMeasurable
    (mul_nonneg hC_pos.le hE₁_pos.le) (mul_nonneg hC_pos.le hE₂_pos.le) hl1 hlinf
  refine hinterp.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  set r : ℝ := p.toReal⁻¹
  rw [Real.mul_rpow hC_pos.le hE₁_pos.le, Real.mul_rpow hC_pos.le hE₂_pos.le]
  calc
    C ^ r * (dt + (I : ℝ)⁻¹ / dt) ^ r *
        (C ^ (1 - r) * (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) ^ (1 - r))
      = (C ^ r * C ^ (1 - r)) * (dt + (I : ℝ)⁻¹ / dt) ^ r *
          (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) ^ (1 - r) := by ring
    _ = C ^ (r + (1 - r)) * (dt + (I : ℝ)⁻¹ / dt) ^ r *
          (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) ^ (1 - r) := by
        rw [← Real.rpow_add hC_pos]
    _ = C * (dt + (I : ℝ)⁻¹ / dt) ^ r *
          (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) ^ (1 - r) := by
        rw [show r + (1 - r) = 1 by ring, Real.rpow_one]

/-- Combined statement of **Corollary 3.8** (lines 861–871) with a single uniform constant
`C > 0` for both the $L^1$ bound and all $L^p$ bounds (`1 ≤ p ≤ ∞`). -/
theorem cor_stima_fully_sl {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I N : ℕ} [NeZero I] {dt : ℝ}, 0 < dt → (N : ℝ) * dt = T →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
          ∀ n : ℕ, n ≤ N →
            (∫ x in Dynamics.fundamentalCube d,
                |fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x| ≤
              C * (dt + (I : ℝ)⁻¹ / dt)) ∧
            (∀ p : ℝ≥0∞, 1 ≤ p →
              eLpNorm (fun x ↦ fullyDiscreteSL H₀ V g I dt N n x - u ((n : ℝ) * dt) x) p
                  (volume.restrict (Dynamics.fundamentalCube d)) ≤
                ENNReal.ofReal (C * (dt + (I : ℝ)⁻¹ / dt) ^ p.toReal⁻¹ *
                  (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) ^ (1 - p.toReal⁻¹))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := cor_stima_fully_sl_L1 hH₀ hV hg hT
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := cor_stima_fully_sl_Lp hH₀ hV hg hT
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  refine ⟨C, hC_pos, fun {I N} _ {dt} hdt hNT u hu n hn ↦ ⟨?_, fun p hp ↦ ?_⟩⟩
  · have hh_div_nn : 0 ≤ (I : ℝ)⁻¹ / dt :=
      div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg I)) hdt.le
    exact (hC₁ hdt hNT u hu n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (add_nonneg hdt.le hh_div_nn))
  · have hh_div_nn : 0 ≤ (I : ℝ)⁻¹ / dt :=
      div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg I)) hdt.le
    refine (hC₂ p hp hdt hNT u hu n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ (dt + (I : ℝ)⁻¹ / dt) ^ p.toReal⁻¹ :=
      Real.rpow_nonneg (add_nonneg hdt.le hh_div_nn) _
    have h2 : 0 ≤ (dt ^ (1 / 2 : ℝ) + (I : ℝ)⁻¹ / dt) ^ (1 - p.toReal⁻¹) :=
      Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hdt.le _) hh_div_nn) _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) h1) h2

end FullyDiscreteSLEstimates

end Papers.arxiv_2512_24051
