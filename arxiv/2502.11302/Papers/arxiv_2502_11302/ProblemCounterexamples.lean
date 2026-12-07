module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ObliqueProjection
public import Papers.arxiv_2502_11302.Algorithm

/-!
# Problem, Cauchy Subproblem, and Oblique Projector Counterexamples (`arXiv:2502.11302v1`)

Compiling counterexamples and boundary benchmarks for `README.md#formalization-notes` items on
boundary slack
non-positivity, half-open Cauchy minimization on `[0, ω)`, linear `a = 0` Cauchy guard behavior,
and non-vanishing complementary oblique projectors `1 ≤ ‖P̄_k‖`.

## Main declarations

- `erratum1_nonpositive_slack_counterexample`
- `erratum2_prelimQuad_half_open_counterexample`
- `prelimBound_zero_guard_benchmark`
- `erratum3_oblique_proj_nonvanishing_counterexample`

## Source correspondence

* `body.tex` (`arXiv:2502.11302v1`):
  - Boundary slack positivity (`(7)`, `Algorithm 1`,
    `body.tex:98, 215, 291, 320`).
  - Closed vs half-open Cauchy interval (`Lemma 4.3`, `body.tex:367-371`).
  - Non-vanishing oblique projector (`Lemma 4.9`, `body.tex:627-631`).

## Formalization notes

Provides compiling `Fin 1` and `Fin 2` counterexamples referenced in
`README.md#formalization-notes`, together with a
division-by-zero guard benchmark for `prelimBound`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Boundary Slack `s_0 ≥ 0` vs Strict Positivity `∀ i, 0 < s_0 i` -/

section BoundarySlack

/-- With `J0 = 0`, `s0 = [0, 1]`, `ds = [-1, 0]`, and `cI1 = [1, -1]`, componentwise `s0 ≥ 0`
holds, yet `combinedJac J0 s0` lacks full row rank, its Gram matrix fails positive definiteness,
and even after a step `α = 1` obeying the `η_s = 1 / 2` fraction-to-the-boundary inequality
followed by `slackReset`, the updated slack `s1` satisfies `s1 0 = 0` (`¬ 0 < s1 0`) and
`combinedJac J0 s1` still lacks full row rank. -/
theorem erratum1_nonpositive_slack_counterexample :
    let O : NoisyOracle 2 2 := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ WithLp.toLp 2 ![1, -1], fun _ ↦ 0⟩
    let J0 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let s0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let ds : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let sTrial : EuclideanSpace ℝ (Fin 2) := s0 + (1 : ℝ) • (diagMat s0).toEuclideanLin ds
    let s1 : EuclideanSpace ℝ (Fin 2) := slackReset O 0 sTrial
    (∀ i, 0 ≤ s0 i) ∧
      ¬ (combinedJac J0 s0).HasFullRowRank ∧
      ¬ (combinedJac J0 s0 * (combinedJac J0 s0)ᵀ).PosDef ∧
      (∀ i, (1 - 1 / 2 : ℝ) * s0 i ≤ sTrial i) ∧
      (∀ i, 0 ≤ s1 i) ∧
      (∀ i, 0 ≤ O.barrierCon (mkPrimal 0 s1) i) ∧
      s1 0 = 0 ∧
      ¬ (0 : ℝ) < s1 0 ∧
      ¬ (combinedJac J0 s1).HasFullRowRank := by
  intro O J0 s0 ds sTrial s1
  have hs0_nn : ∀ i, 0 ≤ s0 i := fun i ↦ by fin_cases i <;> simp [s0]
  have hs1_eq : s1 = s0 := by
    ext i; rw [show s1 = slackReset O 0 sTrial from rfl, slackReset_apply]
    dsimp only [sTrial]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      diagMat_toEuclideanLin_apply]
    fin_cases i <;> simp [O, s0, ds]
  have hnot_rank : ¬ (combinedJac J0 s0).HasFullRowRank := by
    intro hrank; rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective] at hrank
    let y : Fin 2 → ℝ := ![1, 0]
    have hy_mul : (combinedJac J0 s0)ᵀ *ᵥ y = (combinedJac J0 s0)ᵀ *ᵥ 0 := by
      have hy_lin : (combinedJac J0 s0)ᵀ.toEuclideanLin (WithLp.toLp 2 y) = 0 := by
        rw [transpose_combinedJac_toEuclideanLin]; ext (i | j)
        · simp [mkPrimal_def, J0]
        · fin_cases j <;> simp [mkPrimal_def, diagMat_def, s0, y, Matrix.mulVec_diagonal]
      rw [Matrix.mulVec_zero]; ext k
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ v.ofLp k) hy_lin
    have hy0 := congrFun (hrank hy_mul) 0; simp [y] at hy0
  have hnot_pd : ¬ (combinedJac J0 s0 * (combinedJac J0 s0)ᵀ).PosDef := by
    intro hpd; rw [combinedJac_mul_transpose] at hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1, 0])
      (fun hx ↦ by have hx0 := congrFun hx 0; simp at hx0)
    simp [J0, s0, dotProduct, mulVec, Fin.sum_univ_two] at hpos
  refine ⟨hs0_nn, hnot_rank, hnot_pd,
    fun i ↦ by
      dsimp only [sTrial]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        diagMat_toEuclideanLin_apply]
      fin_cases i <;> simp [s0, ds],
    fun i ↦ by rw [hs1_eq]; exact hs0_nn i,
    fun i ↦ barrierCon_slackReset_nonneg O 0 sTrial i,
    by rw [hs1_eq]; simp [s0],
    by rw [hs1_eq]; simp [s0],
    by rwa [hs1_eq]⟩

end BoundarySlack

/-! ### 2. Closed `[0, ω]` Domain and `a = 0` Benchmark for `prelimQuad` / `prelimBound` -/

section CauchyDomain

/-- For `a = -1`, `b = 1`, and `ω = 1`, the concave quadratic `prelimQuad (-1) 1` admits no
minimizer on the half-open interval `Set.Ico 0 1`, whereas `1` attains its minimum on the closed
interval `Set.Icc 0 1`. -/
theorem erratum2_prelimQuad_half_open_counterexample :
    (¬ ∃ z ∈ Set.Ico (0 : ℝ) 1, IsMinOn (prelimQuad (-1) 1) (Set.Ico 0 1) z) ∧
      IsMinOn (prelimQuad (-1) 1) (Set.Icc 0 1) 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, hmin⟩
    rcases Set.mem_Ico.mp hz with ⟨hz0, hz1⟩
    let z' : ℝ := (z + 1) / 2
    have hle := hmin (show z' ∈ Set.Ico (0 : ℝ) 1 from
      ⟨show 0 ≤ (z + 1) / 2 by linarith, show (z + 1) / 2 < 1 by linarith⟩)
    change prelimQuad (-1) 1 z ≤ prelimQuad (-1) 1 z' at hle
    rw [prelimQuad_def, prelimQuad_def] at hle
    have hdiff : (1 / 2 : ℝ) * z' ^ 2 * (-1) - z' * 1 -
        ((1 / 2 : ℝ) * z ^ 2 * (-1) - z * 1) =
        -((1 - z) / 2) * ((z' + z) / 2 + 1) := by dsimp only [z']; ring
    linarith [mul_pos (show 0 < (1 - z) / 2 by linarith)
      (show 0 < (z' + z) / 2 + 1 by dsimp only [z']; linarith)]
  · intro z hz; rcases Set.mem_Icc.mp hz with ⟨hz0, hz1⟩
    change prelimQuad (-1) 1 1 ≤ prelimQuad (-1) 1 z
    rw [prelimQuad_def, prelimQuad_def]
    have hfactor : (1 / 2 : ℝ) * z ^ 2 * (-1) - z * 1 - ((1 / 2 : ℝ) * 1 ^ 2 * (-1) - 1 * 1) =
        (1 - z) * (1 + (1 + z) / 2) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hz1) (by linarith : 0 ≤ 1 + (1 + z) / 2)]

/-- Benchmark for the `a = 0` branch of `prelimBound`: at `a = 0`, `b = 1`, and `ω = 1`,
`prelimQuad 0 1 1 = -1 < 0` and `prelimBound 0 1 1 = -(1 / 2) < 0`. -/
theorem prelimBound_zero_guard_benchmark :
    prelimQuad 0 1 1 = -1 ∧ prelimQuad 0 1 1 < 0 ∧
      prelimBound 0 1 1 = -(1 / 2) ∧ prelimBound 0 1 1 < 0 ∧
      prelimQuad 0 1 1 ≤ prelimBound 0 1 1 := by
  have hquad : prelimQuad 0 1 1 = -1 := by rw [prelimQuad_def]; norm_num
  have hbnd : prelimBound 0 1 1 = -(1 / 2) := by rw [prelimBound_def]; norm_num
  exact ⟨hquad, by linarith, hbnd, by linarith, by linarith⟩

end CauchyDomain

/-! ### 3. Non-Vanishing Complementary Oblique Projector `1 ≤ ‖P̄_k‖` -/

section ObliqueProjector

/-- On `n = 1, q = 1` with `J0 = 0`, `s0 = onesVec 1`, `JBar = combinedJac J0 s0`, and `Γ = 1`,
the complementary oblique projector `PBar = Matrix.obliqueComplProj JBar (Γ⁻¹ * JBarᵀ)` is nonzero
and idempotent even at zero Jacobian noise, forcing `1 ≤ ‖PBar‖` and refuting any upper bound on
`‖PBar‖` that tends to `0` as `ε_J ↘ 0`. -/
theorem erratum3_oblique_proj_nonvanishing_counterexample :
    let J0 : Matrix (Fin 1) (Fin 1) ℝ := 0
    let s0 : EuclideanSpace ℝ (Fin 1) := onesVec 1
    let JBar : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := combinedJac J0 s0
    let Γ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let PBar : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.obliqueComplProj JBar (Γ⁻¹ * JBarᵀ)
    Γ.PosDef ∧ JBar.HasFullRowRank ∧ (JBar * JBarᵀ).PosDef ∧
      PBar * PBar = PBar ∧ PBar ≠ 0 ∧ 1 ≤ ‖PBar‖ ∧
      ∀ B : ℝ → ℝ, Tendsto B (𝓝[>] 0) (𝓝 0) → ∃ epsJ > 0, B epsJ < ‖PBar‖ := by
  intro J0 s0 JBar Γ PBar
  have hs0 : ∀ i, 0 < s0 i := fun _ ↦ by simp [s0, onesVec_apply]
  have hgram : (JBar * JBarᵀ).PosDef := posDef_combinedJac_mul_transpose J0 hs0
  have hidem : PBar * PBar = PBar := Matrix.obliqueComplProj_mul_self
    (by simpa only [Γ, inv_one, Matrix.one_mul] using hgram.isUnit)
  have hgram_eq : JBar * JBarᵀ = 1 := by
    rw [show JBar = combinedJac J0 s0 from rfl, combinedJac_mul_transpose]
    ext i j; fin_cases i; fin_cases j; simp [J0, s0, onesVec_apply]
  have hPBar_val : PBar (Sum.inl 0) (Sum.inl 0) = 1 := by
    rw [show PBar = Matrix.obliqueComplProj JBar (Γ⁻¹ * JBarᵀ) from rfl,
      Matrix.obliqueComplProj_def, Matrix.obliqueRangeProj_def]
    simp only [Γ, inv_one, Matrix.one_mul, hgram_eq, Matrix.mul_one,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_unique]
    simp [JBar, combinedJac_def, J0]
  have hne : PBar ≠ 0 := fun h0 ↦ by
    have h00 := congrArg
      (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦ M (Sum.inl 0) (Sum.inl 0)) h0
    simp [hPBar_val] at h00
  have hnorm : 1 ≤ ‖PBar‖ := Matrix.one_le_l2_opNorm_of_isIdempotentElem hidem hne
  exact ⟨Matrix.PosDef.one, hasFullRowRank_combinedJac_of_pos J0 hs0, hgram, hidem, hne, hnorm,
    fun B hB ↦ let ⟨epsJ, h1, h2⟩ :=
      (eventually_mem_nhdsWithin.and (hB.eventually (Iio_mem_nhds zero_lt_one))).exists
      ⟨epsJ, h1, h2.trans_le hnorm⟩⟩

end ObliqueProjector

end

end Papers.arxiv_2502_11302
