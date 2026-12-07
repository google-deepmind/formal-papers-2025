module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.SpectralBounds

/-!
# Refutation of Theorem `\label{TW.thm}` for Uncentered Erdős–Rényi Matrices

Standard-Lean-axiom refutation of the limiting Tracy–Widom claim (`\label{TW.thm}`,
`main.tex:266-274`) for the uncentered zero-diagonal scaled adjacency matrix `scaledAdjMatrix A p`.
On `G(N, 1 / 2)`, the standing density bound `N^(1/3) ≤ N / 2` holds for all `N ≥ 3`, yet
rank-one Cauchy–Weyl interlacing combined with the Wigner spectral edge bound produces a
`-N^(-1/2)` diagonal bias, driving `N^(2/3) (λ₂(M) - 2 - 1 / μ)` to `-∞` in probability and
precluding convergence in distribution to any probability law.

## Main results

* `Papers.arxiv_2507_15471.secondEigenvalue_congr`: matrix equality congruence for
  `secondEigenvalue`.
* `Papers.arxiv_2507_15471.scaledAdjMatrix_half_eq_centeredWigner`,
  `Papers.arxiv_2507_15471.secondEigenvalue_scaledAdjMatrix_half_le`,
  `Papers.arxiv_2507_15471.exists_N0_spectral_edge_half`: decomposition, rank-one interlacing
  bound, and centered Wigner spectral edge bound at `p = 1 / 2`.
* `Papers.arxiv_2507_15471.refutes_TW_thm`: refutation of Theorem `\label{TW.thm}`.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  Eq. (`\label{scale.M}`, lines 254–259) and Theorem `\label{TW.thm}` (lines 266–274).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2507_15471

/-- Congruence lemma for `secondEigenvalue` under matrix equality. -/
theorem secondEigenvalue_congr {V : Type*} [Fintype V] [DecidableEq V]
    {M₁ M₂ : Matrix V V ℝ} (h : M₁ = M₂) (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    secondEigenvalue M₁ hM₁ = secondEigenvalue M₂ hM₂ := by
  subst h
  rfl

/-- Canonical edge probability `1 / 2` as an element of `unitInterval`. -/
noncomputable def halfUnitProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional expansion of `halfUnitProb`. -/
theorem halfUnitProb_def :
    halfUnitProb = (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) := by
  unfold halfUnitProb; rfl

/-- Real coercion of `halfUnitProb`. -/
@[simp]
theorem coe_halfUnitProb : (halfUnitProb : ℝ) = 1 / 2 := by
  rw [halfUnitProb_def]

private lemma sqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Decomposition of the uncentered `p = 1 / 2` scaled adjacency matrix `scaledAdjMatrix A (1 / 2)`
into a centered Wigner matrix plus rank-1 all-ones spike minus `(1 / √N) • 1`. -/
theorem scaledAdjMatrix_half_eq_centeredWigner {N : ℕ} (hN : 1 ≤ N)
    (A : SimpleGraph (Fin N)) [DecidableRel A.Adj] :
    scaledAdjMatrix A (1 / 2) =
      (1 : ℝ) • centeredWignerMatrix (fun _ _ ↦ halfUnitProb) (fun _ ↦ 1 / 4) N A +
        (1 / Real.sqrt N) • Matrix.vecMulVec (fun _ : Fin N ↦ (1 : ℝ)) (fun _ : Fin N ↦ (1 : ℝ)) -
        0 - (1 / Real.sqrt N) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hsqrt_eq : Real.sqrt ((N : ℝ) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) = Real.sqrt N / 2 := by
    have hmul : (N : ℝ) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) = (N : ℝ) * (1 / 4 : ℝ) := by ring
    rw [hmul, Real.sqrt_mul (Nat.cast_nonneg N), sqrt_quarter]
    ring
  have hsqrt_scale : Real.sqrt ((N : ℝ) * (1 / 4 : ℝ)) = Real.sqrt N / 2 := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N), sqrt_quarter]
    ring
  ext i j
  simp only [scaledAdjMatrix_apply, Fintype.card_fin, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, one_mul, mul_one,
    centeredWignerMatrix_apply, coe_halfUnitProb, hsqrt_eq, hsqrt_scale, sub_zero]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte]
    by_cases hadj : A.Adj i j <;> simp [hadj] <;> field_simp [hsqrtN_pos.ne'] <;> ring

/-- Rank-one Cauchy–Weyl upper bound on `secondEigenvalue (scaledAdjMatrix A (1 / 2))` in terms of
the top eigenvalue of `centeredWignerMatrix` minus `1 / √N`. -/
theorem secondEigenvalue_scaledAdjMatrix_half_le {N : ℕ} (hN : 2 ≤ N)
    (A : SimpleGraph (Fin N)) [DecidableRel A.Adj] :
    secondEigenvalue (scaledAdjMatrix A (1 / 2)) (isHermitian_scaledAdjMatrix A (1 / 2)) ≤
      (isHermitian_centeredWignerMatrix (fun _ _ ↦ halfUnitProb) (fun _ ↦ 1 / 4) N A).eigenvalues₀
        ⟨0, by simpa using Nat.zero_lt_of_lt hN⟩ - 1 / Real.sqrt N := by
  have hV : 1 < Fintype.card (Fin N) := by simpa using Nat.lt_of_lt_of_le Nat.one_lt_two hN
  have h1 := secondEigenvalue_le_of_rank_one_sub_psd hV
    (isHermitian_scaledAdjMatrix A (1 / 2))
    (isHermitian_centeredWignerMatrix (fun _ _ ↦ halfUnitProb) (fun _ ↦ 1 / 4) N A)
    (Matrix.isHermitian_zero (n := Fin N) (α := ℝ))
    (c := 1) zero_le_one (1 / Real.sqrt N)
    (rank_smul_vecMulVec_le_one (1 / Real.sqrt N) (fun _ : Fin N ↦ (1 : ℝ)))
    Matrix.PosSemidef.zero
    (scaledAdjMatrix_half_eq_centeredWigner (by omega) A)
  simpa using h1

/-- Sharp two-sided Wigner spectral edge bound for `G(N, 1 / 2)` with exponent `-7 / 12` and
failure probability at most `1 / N`. -/
theorem exists_N0_spectral_edge_half :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      (SimpleGraph.binomialRandom (Fin N) halfUnitProb).real
        {A | ∃ k : Fin (Fintype.card (Fin N)),
          2 + (N : ℝ) ^ (-(7 : ℝ) / 12) <
            |(isHermitian_centeredWignerMatrix (fun _ _ ↦ halfUnitProb)
              (fun _ ↦ 1 / 4) N A).eigenvalues₀ k|} ≤ (N : ℝ) ^ (-1 : ℝ) := by
  have hbound := exists_N0_spectral_edge_bound_inhomogeneous
    (q := fun _ _ ↦ halfUnitProb) (scaleVar := fun _ ↦ 1 / 4)
    (fun _ _ ↦ by norm_num) (c₁ := 1) (c₂ := 1) (c₃ := 1) (C := 2)
    zero_lt_one le_rfl zero_le_one (by norm_num)
    (fun _ _ ↦ by rw [sqrt_quarter]; norm_num)
    (fun _ _ _ _ _ ↦ by simp; norm_num)
    (fun _ _ _ _ _ ↦ by simp; norm_num)
    (fun N hN1 i ↦ by
      have hsum : (∑ j : Fin N, if i = j then (0 : ℝ) else
          (halfUnitProb : ℝ) * (1 - (halfUnitProb : ℝ)) / ((N : ℝ) * (1 / 4))) =
          ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
        have hconst : ∀ j : Fin N,
            (if i = j then (0 : ℝ) else
              (halfUnitProb : ℝ) * (1 - (halfUnitProb : ℝ)) / ((N : ℝ) * (1 / 4))) =
              if j = i then 0 else (1 : ℝ) / (N : ℝ) := by
          intro j
          by_cases hij : j = i
          · subst hij; simp
          · have hji : i ≠ j := Ne.symm hij
            simp only [hij, hji, ↓reduceIte, coe_halfUnitProb]
            ring
        simp_rw [hconst, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
        have hcard : (Finset.univ.filter (fun j : Fin N ↦ j ≠ i)).card = N - 1 := by
          rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin]
        rw [hcard, nsmul_eq_mul, mul_one_div]
      rw [hsum]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      rw [show ((N - 1 : ℕ) : ℝ) / (N : ℝ) - 1 = -(1 : ℝ) / (N : ℝ) by
        rw [Nat.cast_sub hN1, Nat.cast_one]
        field_simp [hN_pos.ne']
        ring]
      rw [abs_div, abs_neg, abs_one, abs_of_pos hN_pos])
    (ε := 1 / 12) (D := 1) (by norm_num) zero_lt_one
  obtain ⟨N₀, hN₀⟩ := hbound
  refine ⟨N₀, fun N hN hN1 ↦ ?_⟩
  have h := hN₀ N hN hN1
  rw [SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom] at h
  simpa only [show -(2 : ℝ) / 3 + 1 / 12 = -(7 : ℝ) / 12 by norm_num] using h

/-- Refutation of Theorem `\label{TW.thm}` (`main.tex:266-274`): on `G(N, 1/2)`, the standing
density condition `N^(1/3) ≤ N / 2` holds for all `N ≥ 3`, yet the `N^(2/3)`-rescaled second
eigenvalue statistic diverges to `-∞` in probability and cannot converge in distribution to any
probability measure. -/
theorem refutes_TW_thm :
    let P : ∀ N : ℕ, Measure (SimpleGraph (Fin N)) :=
      fun N ↦ SimpleGraph.binomialRandom (Fin N) halfUnitProb
    let T_TW : ∀ N : ℕ, SimpleGraph (Fin N) → ℝ := fun N A ↦
      let _ := Classical.decRel A.Adj
      (N : ℝ) ^ ((2 : ℝ) / 3) *
        (secondEigenvalue (scaledAdjMatrix A (1 / 2)) (isHermitian_scaledAdjMatrix A (1 / 2)) -
          2 - 1 / ((N : ℝ) * (1 / 2)))
    (∀ N : ℕ, 3 ≤ N → (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) * (1 / 2 : ℝ)) ∧
      (∀ t : ℝ, Tendsto (fun N ↦ (P N).real {A | T_TW N A ≤ t}) atTop (𝓝 1)) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (Z : Ω' → ℝ), ¬ TendstoInDistribution T_TW atTop Z P ν) := by
  intro P T_TW
  have hP : P = fun N ↦ SimpleGraph.binomialRandom (Fin N) halfUnitProb := rfl
  have hstand : ∀ N : ℕ, 3 ≤ N → (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) * (1 / 2 : ℝ) := by
    intro N hN
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpow : (N : ℝ) ≤ ((N : ℝ) * (1 / 2 : ℝ)) ^ (3 : ℕ) := by
      have hsq : (8 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      calc (N : ℝ) = (N : ℝ) * 8 / 8 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 / 8 := by gcongr
        _ = ((N : ℝ) * (1 / 2 : ℝ)) ^ (3 : ℕ) := by ring
    have hr :
        (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (((N : ℝ) * (1 / 2 : ℝ)) ^ ((3 : ℝ))) ^ ((1 : ℝ) / 3) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg N) ?_ (by norm_num)
      simpa [Real.rpow_natCast] using hpow
    rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  have h_atBot : ∀ t : ℝ, Tendsto (fun N ↦ (P N).real {A | T_TW N A ≤ t}) atTop (𝓝 1) := by
    intro t
    obtain ⟨N_edge, hEdge⟩ := exists_N0_spectral_edge_half
    have hM_ev : ∀ᶠ N : ℕ in atTop, max 1 (1 - t) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := by
      have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 12)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      exact ht.eventually_ge_atTop (max 1 (1 - t))
    have hfail_tend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
    have hle : ∀ᶠ N : ℕ in atTop,
        1 - (N : ℝ) ^ (-1 : ℝ) ≤ (P N).real {A | T_TW N A ≤ t} := by
      filter_upwards [eventually_ge_atTop (max N_edge 2), hM_ev] with N hN hMx
      have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
      have hN1 : 1 ≤ N := by omega
      have hN0 : N_edge ≤ N := le_trans (le_max_left _ _) hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      let bad : Set (SimpleGraph (Fin N)) :=
        {A | ∃ k : Fin (Fintype.card (Fin N)),
          2 + (N : ℝ) ^ (-(7 : ℝ) / 12) <
            |(isHermitian_centeredWignerMatrix (fun _ _ ↦ halfUnitProb)
              (fun _ ↦ 1 / 4) N A).eigenvalues₀ k|}
      have hsub : badᶜ ⊆ {A | T_TW N A ≤ t} := by
        intro A hA
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_lt, bad] at hA
        have h0 := hA ⟨0, by simpa using Nat.zero_lt_of_lt hN2⟩
        have hle0 : (isHermitian_centeredWignerMatrix (fun _ _ ↦ halfUnitProb)
            (fun _ ↦ 1 / 4) N A).eigenvalues₀ ⟨0, by simpa using Nat.zero_lt_of_lt hN2⟩ ≤
            2 + (N : ℝ) ^ (-(7 : ℝ) / 12) := (le_abs_self _).trans h0
        let _ := Classical.decRel A.Adj
        have h2 := secondEigenvalue_scaledAdjMatrix_half_le hN2 A
        have hdiff : secondEigenvalue (scaledAdjMatrix A (1 / 2))
            (isHermitian_scaledAdjMatrix A (1 / 2)) - 2 - 1 / ((N : ℝ) * (1 / 2)) ≤
            (N : ℝ) ^ (-(7 : ℝ) / 12) - (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          have hinv : 1 / Real.sqrt N = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hN_pos.le]
            norm_num
          have hpos_mu : 0 ≤ 1 / ((N : ℝ) * (1 / 2)) := by positivity
          linarith
        have hmul : (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((N : ℝ) ^ (-(7 : ℝ) / 12) - (N : ℝ) ^ (-(1 : ℝ) / 2)) =
            (N : ℝ) ^ ((1 : ℝ) / 12) - (N : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [mul_sub, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          norm_num
        have hsq_x : (N : ℝ) ^ ((1 : ℝ) / 6) =
            (N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 12) := by
          rw [← Real.rpow_add hN_pos]
          norm_num
        have hx1 : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := le_trans (le_max_left _ _) hMx
        have hx_t : 1 - t ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := le_trans (le_max_right _ _) hMx
        have hpoly : (N : ℝ) ^ ((1 : ℝ) / 12) - (N : ℝ) ^ ((1 : ℝ) / 6) ≤ t := by
          rw [hsq_x]
          nlinarith
        change T_TW N A ≤ t
        dsimp only [T_TW]
        calc (N : ℝ) ^ ((2 : ℝ) / 3) *
              (secondEigenvalue (scaledAdjMatrix A (1 / 2))
                (isHermitian_scaledAdjMatrix A (1 / 2)) - 2 - 1 / ((N : ℝ) * (1 / 2)))
            ≤ (N : ℝ) ^ ((2 : ℝ) / 3) *
              ((N : ℝ) ^ (-(7 : ℝ) / 12) - (N : ℝ) ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ ((1 : ℝ) / 12) - (N : ℝ) ^ ((1 : ℝ) / 6) := hmul
          _ ≤ t := hpoly
      have hcomp : (P N).real badᶜ ≤ (P N).real {A | T_TW N A ≤ t} :=
        measureReal_mono hsub (measure_ne_top _ _)
      have hprob_compl : (P N).real badᶜ = 1 - (P N).real bad := by
        rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
      have hbad : (P N).real bad ≤ (N : ℝ) ^ (-1 : ℝ) := by
        simpa only [hP] using hEdge N hN0 hN1
      linarith
    have h_low : Tendsto (fun N : ℕ ↦ 1 - (N : ℝ) ^ (-1 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hfail_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds hle
      (Eventually.of_forall fun _ ↦
        (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  refine ⟨hstand, h_atBot, fun {Ω'} _ ν _ Z ↦ ?_⟩
  exact not_tendstoInDistribution_of_tendsto_prob_atBot h_atBot ν Z

end Papers.arxiv_2507_15471
