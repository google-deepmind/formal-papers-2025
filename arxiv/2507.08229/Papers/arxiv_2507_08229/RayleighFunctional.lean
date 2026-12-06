module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08229.SpectralPositivity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spectral Infima Identities and the Rayleigh Energy Functional $J_\lambda$ (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes Lemma 9 (`Manuscript.tex:444`) and the
Euler--Lagrange functional `J_\lambda` (Eq. (28) and its derivative display,
`Manuscript.tex:484–488`) from Section 3 of `arXiv:2507.08229v1`:
* Lemma 9 (i)–(iii) (`Manuscript.tex:444–450`): `0 < \lambda_q \le \Lambda_q`,
  `\tilde{\Lambda}_q = \Lambda_q` (both unconstrained and constrained to `\mathcal{C}`), and
  nonexistence of eigenvalues in `(-\infty, \Lambda_q]` over the unconstrained principal Rayleigh
  infimum `\Lambda_q`.
* The Euler--Lagrange functional `J_\lambda(u)` (Eq. (28), `Manuscript.tex:484`), its Fréchet
  derivative, `C^1` regularity, and equivalence of nontrivial critical points with eigenvalues of
  `(2)`.

## Main declarations

* `lambda_q_le_Lambda_q`, `lambda_q_constr_le_Lambda_q_constr`: Lemma 9 (i) (`Manuscript.tex:445`).
* `tildeLambda_q_eq_Lambda_q`, `tildeLambda_q_constr_eq_Lambda_q_constr`:
  Lemma 9 (ii) (`Manuscript.tex:447`).
* `not_isEigenvalue_of_le_Lambda_q`: Lemma 9 (iii) (repaired over `\Lambda_q`,
  `Manuscript.tex:449`).
* `rayleighFunctional`, `rayleighFunctional_def`, `rayleighFunctional_zero`,
  `rayleighFunctionalFDeriv`, `rayleighFunctionalFDeriv_apply`,
  `hasFDerivAt_rayleighFunctional`, `contDiff_rayleighFunctional`,
  `isEigenvalue_iff_exists_ne_zero_fderiv_eq_zero`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`):
* Lemma 9 (`Manuscript.tex:444–481`).
* Functional `J_\lambda` Eq. (28) and derivative display (`Manuscript.tex:483–494`).

## Formalization notes

In `Manuscript.tex:160–171`, `\Lambda_q` is defined as the infimum over the sign-change cone
`\mathcal{C} \setminus \{0\}`. Lemma 9 (iii) (`Manuscript.tex:449`) fails for the constrained
infimum `\Lambda_q^{\mathrm{constr}}` whenever a constant or positive eigenfunction exists with
eigenvalue `\lambda \le \Lambda_q^{\mathrm{constr}}` (refuted on `unitBallR2` in
`ErrataCounterexamples.lean`). Over the unconstrained principal Rayleigh infimum `\Lambda_q`,
Lemma 9 (iii) holds unconditionally.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

/-! ### 1. Properties of $\lambda_q$, $\Lambda_q$, and $\tilde{\Lambda}_q$ (Lemma 9) -/

section SpectralInfimaIdentities

/-- Lemma 9 (i) (`Manuscript.tex:445`, unconstrained): `0 < \lambda_q \le \Lambda_q` when
`N \ge 2` and `(C1)`, `(C2)` hold. -/
theorem lambda_q_le_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    0 < lambda_q hΩ c₂ m ρ q hq_top ∧
      lambda_q hΩ c₂ m ρ q hq_top ≤ Lambda_q hΩ c₂ m ρ p q hq_top := by
  have hpos := lambda_q_pos hΩ hconn hc2 q hq_top hc₂ hc₂_nn hc₂_pos
  refine ⟨hpos, ?_⟩
  obtain ⟨u₀, _, hu₀_nZ⟩ := exists_mem_coneC_diff_zeroWeightSet hN hΩ hc2 p q hp_top hq1 hq_top
  have hu₀_K : 0 < K_q_W hΩ m ρ p q hq_top u₀ :=
    lt_of_le_of_ne (K_q_W_nonneg hΩ hc2 p q hq_top u₀)
      (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top u₀).mpr hu₀_nZ))
  obtain ⟨hLam_top, _⟩ := Lambda_q_le_div_K_q_W hΩ hc₂_nn p q hq_top hu₀_K
  rw [lambda_q_def, Lambda_q_def]
  refine ENNReal.toReal_mono hLam_top ?_
  rw [lambda_q_ennreal_def, Lambda_q_ennreal_def]
  refine sInf_le_sInf ?_
  rintro r ⟨w, hw0, rfl⟩
  have hwq0 : toW1q hΩ p q w ≠ 0 :=
    fun h0 ↦ hw0 (injective_toW1q hΩ p q (h0.trans (map_zero _).symm))
  exact ⟨toW1q hΩ p q w, hwq0, by rw [K_q_W_def]⟩

/-- Lemma 9 (i) (`Manuscript.tex:445`, constrained): `0 < \lambda_q^{\mathrm{constr}} \le
\Lambda_q^{\mathrm{constr}}` when `N \ge 2` and `(C1)`, `(C2)` hold. -/
theorem lambda_q_constr_le_Lambda_q_constr {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (hc₂ : MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hc₂_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x)
    (hc₂_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) :
    0 < lambda_q_constr hΩ c₂ m ρ q hq_top ∧
      lambda_q_constr hΩ c₂ m ρ q hq_top ≤ Lambda_q_constr hΩ c₂ m ρ p q hq_top := by
  have hpos := lambda_q_constr_pos hN hΩ hconn hc2 q hq1 hq_top hc₂ hc₂_nn hc₂_pos
  refine ⟨hpos, ?_⟩
  obtain ⟨u₀, hu₀_C, hu₀_nZ⟩ := exists_mem_coneC_diff_zeroWeightSet hN hΩ hc2 p q hp_top hq1 hq_top
  have hu₀_K : 0 < K_q_W hΩ m ρ p q hq_top u₀ :=
    lt_of_le_of_ne (K_q_W_nonneg hΩ hc2 p q hq_top u₀)
      (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top u₀).mpr hu₀_nZ))
  obtain ⟨hLam_top, _⟩ := Lambda_q_constr_le_div_K_q_W hΩ hc₂_nn p q hq_top hu₀_C hu₀_K
  rw [lambda_q_constr_def, Lambda_q_constr_def]
  refine ENNReal.toReal_mono hLam_top ?_
  rw [lambda_q_constr_ennreal_def, Lambda_q_constr_ennreal_def]
  refine sInf_le_sInf ?_
  rintro r ⟨w, hw, rfl⟩
  rw [Set.mem_sdiff, mem_singleton_iff] at hw
  have hwq0 : toW1q hΩ p q w ≠ 0 :=
    fun h0 ↦ hw.2 (injective_toW1q hΩ p q (h0.trans (map_zero _).symm))
  have hwqC : toW1q hΩ p q w ∈ coneCTheta hΩ m ρ q hq_top := by
    have hpre := coneC_eq_preimage hΩ m ρ p q hq_top
    have hm := hw.1
    rw [hpre, mem_preimage] at hm
    exact hm
  exact ⟨toW1q hΩ p q w, ⟨hwqC, hwq0⟩, by rw [K_q_W_def]⟩

private lemma enndiv_rayleigh_le_tilde {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (w : W1p volume Ω (max p q)) (hw0 : w ≠ 0) :
    ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
        ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) ≤
      ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
            (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
        ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top w) := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  have hwp : toW1p hΩ p q w ≠ 0 :=
    fun h0 ↦ hw0 (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
  have hwq : toW1q hΩ p q w ≠ 0 :=
    fun h0 ↦ hw0 (injective_toW1q hΩ p q (h0.trans (map_zero _).symm))
  have hE1 := weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos hwp
  have hE2 := weightedEnergy_pos_of_ne_zero hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos hwq
  have hK_nn := K_q_W_nonneg hΩ hc2 p q hq_top w
  rcases eq_or_lt_of_le hK_nn with hK0 | hKpos
  · have hnum_pos : 0 < (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w) :=
      add_pos (mul_pos (by positivity) hE1) (mul_pos (by positivity) hE2)
    rw [← hK0, mul_zero, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hnum_pos)]
    exact le_top
  · have hq_inv_pos : 0 < 1 / q.toReal := one_div_pos.mpr hq_pos
    let E₁ : ℝ := weightedEnergy Ω c₁ p (toW1p hΩ p q w)
    let E₂ : ℝ := weightedEnergy Ω c₂ q (toW1q hΩ p q w)
    let K : ℝ := K_q_W hΩ m ρ p q hq_top w
    have h1 : ENNReal.ofReal E₂ / ENNReal.ofReal K = ENNReal.ofReal (E₂ / K) :=
      (ENNReal.ofReal_div_of_pos hKpos).symm
    have h2 : ENNReal.ofReal ((1 / p.toReal) * E₁ + (1 / q.toReal) * E₂) /
        ENNReal.ofReal ((1 / q.toReal) * K) =
        ENNReal.ofReal (((1 / p.toReal) * E₁ + (1 / q.toReal) * E₂) /
          ((1 / q.toReal) * K)) :=
      (ENNReal.ofReal_div_of_pos (mul_pos hq_inv_pos hKpos)).symm
    calc ENNReal.ofReal E₂ / ENNReal.ofReal K
        = ENNReal.ofReal (E₂ / K) := h1
      _ = ENNReal.ofReal (((1 / q.toReal) * E₂) / ((1 / q.toReal) * K)) := by
          rw [mul_div_mul_left _ _ hq_inv_pos.ne']
      _ ≤ ENNReal.ofReal (((1 / p.toReal) * E₁ + (1 / q.toReal) * E₂) /
            ((1 / q.toReal) * K)) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
            (le_add_of_nonneg_left (mul_nonneg (by positivity) hE1.le))
            (mul_pos hq_inv_pos hKpos).le)
      _ = ENNReal.ofReal ((1 / p.toReal) * E₁ + (1 / q.toReal) * E₂) /
            ENNReal.ofReal ((1 / q.toReal) * K) := h2.symm

private lemma rayleigh_scaling_algebra {a b E₁ E₂ K sp sq : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hK : K ≠ 0) (hsq : sq ≠ 0) :
    ((1 / a) * (sp * E₁) + (1 / b) * (sq * E₂)) / ((1 / b) * (sq * K)) =
      E₂ / K + ((b / a) * (E₁ / K)) * (sp / sq) := by
  field_simp [ha, hb, hK, hsq]
  ring

private lemma ofReal_tilde_rayleigh_eq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    {v : W1p volume Ω (max p q)} (hvK : 0 < K_q_W hΩ m ρ p q hq_top v)
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q (s • v)) +
          (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q (s • v))) /
        ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top (s • v)) =
      ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q v) / K_q_W hΩ m ρ p q hq_top v +
        ((q.toReal / p.toReal) *
          (weightedEnergy Ω c₁ p (toW1p hΩ p q v) / K_q_W hΩ m ρ p q hq_top v)) *
          s ^ (p.toReal - q.toReal)) := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨_, _, hc₁_nn, hc₂_nn, _, _⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  let E₁ : ℝ := weightedEnergy Ω c₁ p (toW1p hΩ p q v)
  let E₂ : ℝ := weightedEnergy Ω c₂ q (toW1q hΩ p q v)
  let K : ℝ := K_q_W hΩ m ρ p q hq_top v
  have hsm1 : weightedEnergy Ω c₁ p (toW1p hΩ p q (s • v)) = s ^ p.toReal * E₁ := by
    rw [(toW1p hΩ p q).map_smul s v, weightedEnergy_smul, abs_of_pos hs]
  have hsm2 : weightedEnergy Ω c₂ q (toW1q hΩ p q (s • v)) = s ^ q.toReal * E₂ := by
    rw [(toW1q hΩ p q).map_smul s v, weightedEnergy_smul, abs_of_pos hs]
  have hsmK : K_q_W hΩ m ρ p q hq_top (s • v) = s ^ q.toReal * K := by
    rw [K_q_W_smul, abs_of_pos hs]
  have hden_pos : 0 < (1 / q.toReal) * (s ^ q.toReal * K) :=
    mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos hs _) hvK)
  calc ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q (s • v)) +
          (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q (s • v))) /
        ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top (s • v))
      = ENNReal.ofReal ((1 / p.toReal) * (s ^ p.toReal * E₁) +
          (1 / q.toReal) * (s ^ q.toReal * E₂)) /
        ENNReal.ofReal ((1 / q.toReal) * (s ^ q.toReal * K)) := by
        rw [hsm1, hsm2, hsmK]
    _ = ENNReal.ofReal (((1 / p.toReal) * (s ^ p.toReal * E₁) +
          (1 / q.toReal) * (s ^ q.toReal * E₂)) /
        ((1 / q.toReal) * (s ^ q.toReal * K))) :=
        (ENNReal.ofReal_div_of_pos hden_pos).symm
    _ = ENNReal.ofReal (E₂ / K + ((q.toReal / p.toReal) * (E₁ / K)) * s ^ (p.toReal - q.toReal)) :=
        congrArg ENNReal.ofReal (by
          rw [rayleigh_scaling_algebra hp_pos.ne' hq_pos.ne' hvK.ne'
            (Real.rpow_pos_of_pos hs _).ne', ← Real.rpow_sub hs p.toReal q.toReal])

private lemma tilde_rayleigh_tendsto_of_ne {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (hpq : p ≠ q)
    {v : W1p volume Ω (max p q)} (hvK : 0 < K_q_W hΩ m ρ p q hq_top v) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧
      Tendsto (fun n ↦
        ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q (t n • v)) +
              (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q (t n • v))) /
          ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top (t n • v)))
        atTop
        (𝓝 (ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q v)) /
          ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top v))) := by
  have hpq_real : p.toReal ≠ q.toReal :=
    fun h ↦ hpq ((ENNReal.toReal_eq_toReal_iff' hp_top hq_top).mp h)
  let E₁ : ℝ := weightedEnergy Ω c₁ p (toW1p hΩ p q v)
  let E₂ : ℝ := weightedEnergy Ω c₂ q (toW1q hΩ p q v)
  let K : ℝ := K_q_W hΩ m ρ p q hq_top v
  let c₀ : ℝ := (q.toReal / p.toReal) * (E₁ / K)
  have htarget_eq : ENNReal.ofReal E₂ / ENNReal.ofReal K = ENNReal.ofReal (E₂ / K) :=
    (ENNReal.ofReal_div_of_pos hvK).symm
  have hnat_add : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  rcases lt_or_gt_of_ne hpq_real with hlt | hgt
  · refine ⟨fun n : ℕ ↦ (n : ℝ) + 1, fun n ↦ by positivity, ?_⟩
    have hpow0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (p.toReal - q.toReal)) atTop (𝓝 0) := by
      have hpow0' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(q.toReal - p.toReal))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp hnat_add
      have hsub_eq : -(q.toReal - p.toReal) = p.toReal - q.toReal := by ring
      simpa only [hsub_eq] using hpow0'
    have hlim_real : Tendsto (fun n : ℕ ↦ E₂ / K + c₀ * ((n : ℝ) + 1) ^ (p.toReal - q.toReal))
        atTop (𝓝 (E₂ / K)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hpow0.const_mul c₀)
    rw [htarget_eq]
    exact (ENNReal.tendsto_ofReal hlim_real).congr
      fun n ↦ (ofReal_tilde_rayleigh_eq hΩ hc1 hp_top hq_top hvK (by positivity)).symm
  · refine ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, fun n ↦ by positivity, ?_⟩
    have hpow0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ (p.toReal - q.toReal)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hnat_add
      simpa only [Function.comp_def, Real.zero_rpow (sub_pos.mpr hgt).ne'] using
        (Real.continuousAt_rpow_const 0 (p.toReal - q.toReal)
          (Or.inr (sub_pos.mpr hgt).le)).tendsto.comp h1
    have hlim_real : Tendsto (fun n : ℕ ↦ E₂ / K + c₀ * (((n : ℝ) + 1)⁻¹) ^ (p.toReal - q.toReal))
        atTop (𝓝 (E₂ / K)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hpow0.const_mul c₀)
    rw [htarget_eq]
    exact (ENNReal.tendsto_ofReal hlim_real).congr
      fun n ↦ (ofReal_tilde_rayleigh_eq hΩ hc1 hp_top hq_top hvK (by positivity)).symm

/-- Lemma 9 (ii) (`Manuscript.tex:447`, unconstrained): `\tilde{\Lambda}_q = \Lambda_q` whenever
`(C1)`, `(C2)` hold and `p \neq q`. -/
theorem tildeLambda_q_eq_Lambda_q {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (hpq : p ≠ q) :
    tildeLambda_q hΩ c₁ c₂ m ρ p q hq_top = Lambda_q hΩ c₂ m ρ p q hq_top := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have henn : tildeLambda_q_ennreal hΩ c₁ c₂ m ρ p q hq_top =
      Lambda_q_ennreal hΩ c₂ m ρ p q hq_top := by
    apply le_antisymm
    · rw [Lambda_q_ennreal_eq_sInf_diff_zeroWeightSet hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos]
      refine le_sInf ?_
      rintro r ⟨v, hvZ, rfl⟩
      have hvK : 0 < K_q_W hΩ m ρ p q hq_top v :=
        lt_of_le_of_ne (K_q_W_nonneg hΩ hc2 p q hq_top v)
          (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top v).mpr hvZ))
      have hv0 : v ≠ 0 := fun h0 ↦ hvK.ne' (h0 ▸ K_q_W_zero hΩ m ρ p q hq_top)
      obtain ⟨t, ht_pos, ht_lim⟩ := tilde_rayleigh_tendsto_of_ne hΩ hc1 hp_top hq_top hpq hvK
      refine ge_of_tendsto' ht_lim fun n ↦ ?_
      rw [tildeLambda_q_ennreal_def]
      exact sInf_le ⟨t n • v, smul_ne_zero (ht_pos n).ne' hv0, rfl⟩
    · rw [Lambda_q_ennreal_def, tildeLambda_q_ennreal_def]
      refine le_sInf ?_
      rintro r ⟨w, hw0, rfl⟩
      have h1 := enndiv_rayleigh_le_tilde hΩ hconn hc1 hc2 hp_top hq_top w hw0
      have h2 : sInf {r : ℝ≥0∞ | ∃ v : W1p volume Ω (max p q), v ≠ 0 ∧
            r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q v)) /
              ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top v)} ≤
          ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
            ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) :=
        sInf_le ⟨w, hw0, rfl⟩
      exact h2.trans h1
  rw [tildeLambda_q_def, Lambda_q_def, henn]

private lemma smul_mem_coneC_of_pos {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    {t : ℝ} (ht : 0 < t) {v : W1p volume Ω (max p q)}
    (hv : v ∈ coneC hΩ m ρ p q hq_top) :
    t • v ∈ coneC hΩ m ρ p q hq_top := by
  rw [mem_coneC_iff] at hv ⊢
  have ht_pow : t ^ (q.toReal - 2) * t = t ^ (q.toReal - 1) := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1; ring
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      m x * (|W1p.value (t • v) x| ^ (q.toReal - 2) * W1p.value (t • v) x) =
      t ^ (q.toReal - 1) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * (|W1p.value v x| ^ (q.toReal - 2) * W1p.value v x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_smul_ae t v] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht,
      Real.mul_rpow ht.le (abs_nonneg _)]
    calc m x * (t ^ (q.toReal - 2) * |W1p.value v x| ^ (q.toReal - 2) * (t * W1p.value v x))
        = (t ^ (q.toReal - 2) * t) *
            (m x * (|W1p.value v x| ^ (q.toReal - 2) * W1p.value v x)) := by ring
      _ = t ^ (q.toReal - 1) *
            (m x * (|W1p.value v x| ^ (q.toReal - 2) * W1p.value v x)) := by rw [ht_pow]
  have htr : (traceLq hΩ p q hq_top (t • v) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ t * traceLq hΩ p q hq_top v x := by
    rw [(traceLq hΩ p q hq_top).map_smul]
    exact (Lp.coeFn_smul t (traceLq hΩ p q hq_top v)).mono fun x hx ↦ by
      rw [hx, Pi.smul_apply, smul_eq_mul]
  have h2 : ∫ x, ρ x * (|traceLq hΩ p q hq_top (t • v) x| ^ (q.toReal - 2) *
        traceLq hΩ p q hq_top (t • v) x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      t ^ (q.toReal - 1) * ∫ x, ρ x * (|traceLq hΩ p q hq_top v x| ^ (q.toReal - 2) *
          traceLq hΩ p q hq_top v x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [htr] with x hx
    rw [hx, abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
    calc ρ x * (t ^ (q.toReal - 2) * |traceLq hΩ p q hq_top v x| ^ (q.toReal - 2) *
            (t * traceLq hΩ p q hq_top v x))
        = (t ^ (q.toReal - 2) * t) *
            (ρ x * (|traceLq hΩ p q hq_top v x| ^ (q.toReal - 2) *
              traceLq hΩ p q hq_top v x)) := by ring
      _ = t ^ (q.toReal - 1) *
            (ρ x * (|traceLq hΩ p q hq_top v x| ^ (q.toReal - 2) *
              traceLq hΩ p q hq_top v x)) := by rw [ht_pow]
  rw [h1, h2, ← mul_add, hv, mul_zero]

/-- Lemma 9 (ii) (`Manuscript.tex:447`, constrained):
`\tilde{\Lambda}_q^{\mathrm{constr}} = \Lambda_q^{\mathrm{constr}}` whenever `(C1)`, `(C2)`
hold and `p \neq q`. -/
theorem tildeLambda_q_constr_eq_Lambda_q_constr {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (hpq : p ≠ q) :
    tildeLambda_q_constr hΩ c₁ c₂ m ρ p q hq_top =
      Lambda_q_constr hΩ c₂ m ρ p q hq_top := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have henn : tildeLambda_q_constr_ennreal hΩ c₁ c₂ m ρ p q hq_top =
      Lambda_q_constr_ennreal hΩ c₂ m ρ p q hq_top := by
    apply le_antisymm
    · rw [Lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos]
      refine le_sInf ?_
      rintro r ⟨v, hv, rfl⟩
      rw [Set.mem_sdiff] at hv
      have hvK : 0 < K_q_W hΩ m ρ p q hq_top v :=
        lt_of_le_of_ne (K_q_W_nonneg hΩ hc2 p q hq_top v)
          (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top v).mpr hv.2))
      have hv0 : v ≠ 0 := fun h0 ↦ hvK.ne' (h0 ▸ K_q_W_zero hΩ m ρ p q hq_top)
      obtain ⟨t, ht_pos, ht_lim⟩ := tilde_rayleigh_tendsto_of_ne hΩ hc1 hp_top hq_top hpq hvK
      refine ge_of_tendsto' ht_lim fun n ↦ ?_
      rw [tildeLambda_q_constr_ennreal_def]
      exact sInf_le ⟨t n • v, ⟨smul_mem_coneC_of_pos hΩ m ρ p q hq_top (ht_pos n) hv.1,
        smul_ne_zero (ht_pos n).ne' hv0⟩, rfl⟩
    · rw [Lambda_q_constr_ennreal_def, tildeLambda_q_constr_ennreal_def]
      refine le_sInf ?_
      rintro r ⟨w, hw, rfl⟩
      rw [Set.mem_sdiff, mem_singleton_iff] at hw
      have h1 := enndiv_rayleigh_le_tilde hΩ hconn hc1 hc2 hp_top hq_top w hw.2
      have h2 : sInf {r : ℝ≥0∞ | ∃ v ∈ coneC hΩ m ρ p q hq_top \ {0},
            r = ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q v)) /
              ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top v)} ≤
          ENNReal.ofReal (weightedEnergy Ω c₂ q (toW1q hΩ p q w)) /
            ENNReal.ofReal (K_q_W hΩ m ρ p q hq_top w) :=
        sInf_le ⟨w, ⟨hw.1, hw.2⟩, rfl⟩
      exact h2.trans h1
  rw [tildeLambda_q_constr_def, Lambda_q_constr_def, henn]

/-- Lemma 9 (iii) (`Manuscript.tex:449`, repaired over unconstrained `\Lambda_q`): problem `(2)`
has no eigenvalues in `(-\infty, \Lambda_q]`. -/
theorem not_isEigenvalue_of_le_Lambda_q {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {lam : ℝ} (hlam : lam ≤ Lambda_q hΩ c₂ m ρ p q hq_top) :
    ¬ IsEigenvalue hΩ c₁ c₂ m ρ p q hq_top lam := by
  intro heig
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, _, hc₁_nn, hc₂_nn, hc₁_pos, _⟩
  obtain ⟨u, hu_ne, hu_eq⟩ := (isEigenvalue_iff hΩ c₁ c₂ m ρ p q hq_top lam).mp heig
  obtain ⟨_, hu_K⟩ :=
    eigenvalue_pos_and_K_q_W_pos hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hu_ne hu_eq
  have hself := hu_eq u
  rw [weakFormB_self hΩ c₁ c₂ hp1 hp_top hq1 hq_top u,
    eigen_rhs_self_eq_K_q_W hΩ m ρ hq1 hq_top u] at hself
  obtain ⟨_, hLam_le⟩ := Lambda_q_le_div_K_q_W hΩ hc₂_nn p q hq_top hu_K
  have hup : toW1p hΩ p q u ≠ 0 :=
    fun h0 ↦ hu_ne (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
  have hE1_pos := weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos hup
  have hE2_ge : lam * K_q_W hΩ m ρ p q hq_top u ≤ weightedEnergy Ω c₂ q (toW1q hΩ p q u) :=
    (le_div_iff₀ hu_K).mp (hlam.trans hLam_le)
  linarith

end SpectralInfimaIdentities

/-! ### 2. Rayleigh Energy Functional $J_\lambda$ (Eq. (28), `Manuscript.tex:484–488`) -/

section RayleighFunctional

/-- The Euler--Lagrange energy functional `J_\lambda : W \to \mathbb{R}`
(Eq. (28), `Manuscript.tex:484`). -/
@[nolint defsWithUnderscore]
def rayleighFunctional {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (lam : ℝ) (u : W1p volume Ω (max p q)) : ℝ :=
  (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) +
    (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u) -
    (lam / q.toReal) * K_q_W hΩ m ρ p q hq_top u

/-- Definitional unfolding of `rayleighFunctional`. -/
theorem rayleighFunctional_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (lam : ℝ) (u : W1p volume Ω (max p q)) :
    rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u =
      (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u) -
        (lam / q.toReal) * K_q_W hΩ m ρ p q hq_top u := by rfl

/-- `rayleighFunctional` vanishes at `0`. -/
@[simp]
theorem rayleighFunctional_zero {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (lam : ℝ) :
    rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam 0 = 0 := by
  rw [rayleighFunctional_def, map_zero, map_zero,
    weightedEnergy_zero Ω c₁ hp_top, weightedEnergy_zero Ω c₂ hq_top,
    K_q_W_zero]
  ring

private lemma scaled_pDirichlet_plus_lpPower {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤) (v : W1p volume Ω r) :
    r.toReal * (pDirichletEnergy v + weightedLpPower c r (W1p.valueL v)) =
      weightedEnergy Ω c r v := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans hr1).ne' hr_top
  rw [weightedEnergy_def, pDirichletEnergy_def, weightedLpPower_def, W1p.valueL_apply]
  field_simp [hr_pos.ne']

/-- Fréchet derivative of `weightedEnergy Ω c r` on `W1p volume Ω r`. -/
theorem hasFDerivAt_weightedEnergy_w1p {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) (w : W1p volume Ω r) :
    HasFDerivAt (weightedEnergy Ω c r)
      (r.toReal • (pLaplacePairingL hr1 hr_top w +
        ((weightedLpPowerFDeriv hr1 hr_top hc.aestronglyMeasurable
          (memLp_top_ae_abs_le hc) (W1p.valueL w)).comp W1p.valueL))) w :=
  (((hasFDerivAt_pDirichletEnergy_w1p Ω hr1 hr_top w).add
    ((hasFDerivAt_weightedLpPower_real hr1 hr_top hc (W1p.valueL w)).comp
      w W1p.valueL.hasFDerivAt)).const_mul r.toReal).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ (scaled_pDirichlet_plus_lpPower Ω c r hr1 hr_top v).symm)

/-- `C^1` regularity of `weightedEnergy Ω c r` on `W1p volume Ω r`. -/
theorem contDiff_weightedEnergy_w1p {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) :
    ContDiff ℝ 1 (weightedEnergy Ω c r) := by
  have heq : weightedEnergy Ω c r =
      fun v : W1p volume Ω r ↦
        r.toReal * (pDirichletEnergy v + weightedLpPower c r (W1p.valueL v)) :=
    funext fun v ↦ (scaled_pDirichlet_plus_lpPower Ω c r hr1 hr_top v).symm
  rw [heq]
  exact ((contDiff_pDirichletEnergy_w1p Ω hr1 hr_top).add
    ((contDiff_weightedLpPower_real hr1 hr_top hc).comp W1p.valueL.contDiff)).const_smul r.toReal

/-- Decomposition of `K_q_W` as `q.toReal` times the sum of interior and boundary
`weightedLpPower`. -/
theorem kqW_eq_weightedLpPower {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (v : W1p volume Ω (max p q)) :
    K_q_W hΩ m ρ p q hq_top v =
      q.toReal * (weightedLpPower m q (W1p.valueL (toW1q hΩ p q v)) +
        weightedLpPower ρ q (traceLq hΩ p q hq_top v)) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  rw [weightedLpPower_def, weightedLpPower_def, W1p.valueL_apply, K_q_W_def, K_q_def, traceLq_def]
  let a : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
    m x * |W1p.value (toW1q hΩ p q v) x| ^ q.toReal
  let b : ℝ := ∫ x, ρ x * |euclideanFrontierTraceLp hΩ hq_top (toW1q hΩ p q v) x| ^ q.toReal
    ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  change a + b = q.toReal * (a / q.toReal + b / q.toReal)
  field_simp [hq_pos.ne']

/-- The Fréchet derivative of `rayleighFunctional` at `u : W`. -/
@[nolint defsWithUnderscore]
def rayleighFunctionalFDeriv {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (lam : ℝ) (u : W1p volume Ω (max p q)) :
    W1p volume Ω (max p q) →L[ℝ] ℝ :=
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  have hm := (condC2_iff Ω m ρ).mp hc2 |>.1
  have hρ := (condC2_iff Ω m ρ).mp hc2 |>.2.1
  ((pLaplacePairingL hp1 hp_top (toW1p hΩ p q u) +
      ((weightedLpPowerFDeriv hp1 hp_top hc₁.aestronglyMeasurable
        (memLp_top_ae_abs_le hc₁) (W1p.valueL (toW1p hΩ p q u))).comp W1p.valueL)).comp
      (toW1p hΩ p q)) +
    ((pLaplacePairingL hq1 hq_top (toW1q hΩ p q u) +
      ((weightedLpPowerFDeriv hq1 hq_top hc₂.aestronglyMeasurable
        (memLp_top_ae_abs_le hc₂) (W1p.valueL (toW1q hΩ p q u))).comp W1p.valueL)).comp
      (toW1q hΩ p q)) -
    lam • (((weightedLpPowerFDeriv hq1 hq_top hm.aestronglyMeasurable
        (memLp_top_ae_abs_le hm) (W1p.valueL (toW1q hΩ p q u))).comp
        ((W1p.valueL).comp (toW1q hΩ p q))) +
      ((weightedLpPowerFDeriv hq1 hq_top hρ.aestronglyMeasurable
        (memLp_top_ae_abs_le hρ) (traceLq hΩ p q hq_top u)).comp (traceLq hΩ p q hq_top)))

/-- Evaluation of `rayleighFunctionalFDeriv` (derivative display, `Manuscript.tex:488`). -/
theorem rayleighFunctionalFDeriv_apply {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (lam : ℝ) (u w : W1p volume Ω (max p q)) :
    rayleighFunctionalFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u w =
      weakFormB hΩ c₁ c₂ p q u w -
        lam * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            m x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value w x) +
          ∫ x, ρ x * (|traceLq hΩ p q hq_top u x| ^ (q.toReal - 2) *
              traceLq hΩ p q hq_top u x) * traceLq hΩ p q hq_top w x
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  simp only [rayleighFunctionalFDeriv, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, pLaplacePairingL_apply, weightedLpPowerFDeriv_apply,
    W1p.valueL_apply, smul_eq_mul, weakFormB_def]
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₁ x * (|W1p.value (toW1p hΩ p q u) x| ^ (p.toReal - 2) *
        W1p.value (toW1p hΩ p q u) x) * W1p.value (toW1p hΩ p q w) x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c₁ x * (|W1p.value u x| ^ (p.toReal - 2) * W1p.value u x) * W1p.value w x := by
    refine integral_congr_ae ?_
    filter_upwards [value_toW1p_ae hΩ p q u, value_toW1p_ae hΩ p q w] with x hu hw
    rw [hu, hw]
  have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c₂ x * (|W1p.value (toW1q hΩ p q u) x| ^ (q.toReal - 2) *
        W1p.value (toW1q hΩ p q u) x) * W1p.value (toW1q hΩ p q w) x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c₂ x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value w x := by
    refine integral_congr_ae ?_
    filter_upwards [value_toW1q_ae hΩ p q u, value_toW1q_ae hΩ p q w] with x hu hw
    rw [hu, hw]
  have h3 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      m x * (|W1p.value (toW1q hΩ p q u) x| ^ (q.toReal - 2) *
        W1p.value (toW1q hΩ p q u) x) * W1p.value (toW1q hΩ p q w) x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * (|W1p.value u x| ^ (q.toReal - 2) * W1p.value u x) * W1p.value w x := by
    refine integral_congr_ae ?_
    filter_upwards [value_toW1q_ae hΩ p q u, value_toW1q_ae hΩ p q w] with x hu hw
    rw [hu, hw]
  refine congrArg₂ (· - ·) ?_ (congrArg (lam * ·) (congrArg₂ (· + ·) h3 rfl))
  linarith [h1, h2]

private lemma rayleighFunctional_eq_expanded {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hq1 : 1 < q) (hq_top : q ≠ ⊤) (lam : ℝ) (v : W1p volume Ω (max p q)) :
    (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q v) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q v) -
        lam * (weightedLpPower m q (W1p.valueL (toW1q hΩ p q v)) +
          weightedLpPower ρ q (traceLq hΩ p q hq_top v)) =
      rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam v := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  rw [rayleighFunctional_def, kqW_eq_weightedLpPower hΩ m ρ p q hq1 hq_top v]
  let E₁ : ℝ := weightedEnergy Ω c₁ p (toW1p hΩ p q v)
  let E₂ : ℝ := weightedEnergy Ω c₂ q (toW1q hΩ p q v)
  let A : ℝ := weightedLpPower m q (W1p.valueL (toW1q hΩ p q v))
  let B : ℝ := weightedLpPower ρ q (traceLq hΩ p q hq_top v)
  change (1 / p.toReal) * E₁ + (1 / q.toReal) * E₂ - lam * (A + B) =
    (1 / p.toReal) * E₁ + (1 / q.toReal) * E₂ - (lam / q.toReal) * (q.toReal * (A + B))
  field_simp [hq_pos.ne']

/-- Fréchet differentiability of `rayleighFunctional` (derivative display, `Manuscript.tex:488`). -/
theorem hasFDerivAt_rayleighFunctional {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (lam : ℝ) (u : W1p volume Ω (max p q)) :
    HasFDerivAt (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam)
      (rayleighFunctionalFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u) u := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  have hm := (condC2_iff Ω m ρ).mp hc2 |>.1
  have hρ := (condC2_iff Ω m ρ).mp hc2 |>.2.1
  let Tp : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω p := toW1p hΩ p q
  let Tq : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω q := toW1q hΩ p q
  let Ttr : W1p volume Ω (max p q) →L[ℝ]
      Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    traceLq hΩ p q hq_top
  have hd1 := ((hasFDerivAt_weightedEnergy_w1p Ω hc₁ hp1 hp_top (Tp u)).comp
    u Tp.hasFDerivAt).const_mul (1 / p.toReal)
  have hd2 := ((hasFDerivAt_weightedEnergy_w1p Ω hc₂ hq1 hq_top (Tq u)).comp
    u Tq.hasFDerivAt).const_mul (1 / q.toReal)
  have hd3 := (((hasFDerivAt_weightedLpPower_real hq1 hq_top hm
      (W1p.valueL (Tq u))).comp u (W1p.valueL.comp Tq).hasFDerivAt).add
    ((hasFDerivAt_weightedLpPower_real hq1 hq_top hρ (Ttr u)).comp
      u Ttr.hasFDerivAt)).const_mul lam
  refine ((hd1.add hd2).sub hd3).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦
      (rayleighFunctional_eq_expanded hΩ c₁ c₂ m ρ p q hq1 hq_top lam v).symm)
    |>.congr_fderiv ?_
  ext w
  dsimp only [Tp, Tq, Ttr]
  simp only [rayleighFunctionalFDeriv, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  let A₁ : ℝ := pLaplacePairingL hp1 hp_top (toW1p hΩ p q u) (toW1p hΩ p q w) +
    weightedLpPowerFDeriv hp1 hp_top hc₁.aestronglyMeasurable (memLp_top_ae_abs_le hc₁)
      (W1p.valueL (toW1p hΩ p q u)) (W1p.valueL (toW1p hΩ p q w))
  let A₂ : ℝ := pLaplacePairingL hq1 hq_top (toW1q hΩ p q u) (toW1q hΩ p q w) +
    weightedLpPowerFDeriv hq1 hq_top hc₂.aestronglyMeasurable (memLp_top_ae_abs_le hc₂)
      (W1p.valueL (toW1q hΩ p q u)) (W1p.valueL (toW1q hΩ p q w))
  let B₁ : ℝ := weightedLpPowerFDeriv hq1 hq_top hm.aestronglyMeasurable (memLp_top_ae_abs_le hm)
    (W1p.valueL (toW1q hΩ p q u)) (W1p.valueL (toW1q hΩ p q w))
  let B₂ : ℝ := weightedLpPowerFDeriv hq1 hq_top hρ.aestronglyMeasurable (memLp_top_ae_abs_le hρ)
    (traceLq hΩ p q hq_top u) (traceLq hΩ p q hq_top w)
  change (1 / p.toReal) * (p.toReal * A₁) + (1 / q.toReal) * (q.toReal * A₂) -
      lam * (B₁ + B₂) = A₁ + A₂ - lam * (B₁ + B₂)
  field_simp [hp_pos.ne', hq_pos.ne']

/-- `C^1` regularity of `rayleighFunctional` (derivative display, `Manuscript.tex:488`). -/
theorem contDiff_rayleighFunctional {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (lam : ℝ) :
    ContDiff ℝ 1 (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam) := by
  have hc₁ := (condC1_iff Ω c₁ c₂).mp hc1 |>.1
  have hc₂ := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.1
  have hm := (condC2_iff Ω m ρ).mp hc2 |>.1
  have hρ := (condC2_iff Ω m ρ).mp hc2 |>.2.1
  let Tp : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω p := toW1p hΩ p q
  let Tq : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω q := toW1q hΩ p q
  let Ttr : W1p volume Ω (max p q) →L[ℝ]
      Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    traceLq hΩ p q hq_top
  have heq_fun : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam =
      fun v : W1p volume Ω (max p q) ↦
        (1 / p.toReal) * weightedEnergy Ω c₁ p (Tp v) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (Tq v) -
        lam * (weightedLpPower m q (W1p.valueL (Tq v)) +
          weightedLpPower ρ q (Ttr v)) :=
    funext fun v ↦ (rayleighFunctional_eq_expanded hΩ c₁ c₂ m ρ p q hq1 hq_top lam v).symm
  rw [heq_fun]
  have hc_d1 := ((contDiff_weightedEnergy_w1p Ω hc₁ hp1 hp_top).comp
    Tp.contDiff).const_smul (1 / p.toReal)
  have hc_d2 := ((contDiff_weightedEnergy_w1p Ω hc₂ hq1 hq_top).comp
    Tq.contDiff).const_smul (1 / q.toReal)
  have hc_d3 := (((contDiff_weightedLpPower_real hq1 hq_top hm).comp
      (W1p.valueL.comp Tq).contDiff).add
    ((contDiff_weightedLpPower_real hq1 hq_top hρ).comp
      Ttr.contDiff)).const_smul lam
  exact (hc_d1.add hc_d2).sub hc_d3

/-- Eigenvalues of `(2)` coincide with values `\lambda` where `rayleighFunctional` has a
nontrivial critical point (lines 493–494). -/
theorem isEigenvalue_iff_exists_ne_zero_fderiv_eq_zero {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (lam : ℝ) :
    IsEigenvalue hΩ c₁ c₂ m ρ p q hq_top lam ↔
      ∃ u : W1p volume Ω (max p q), u ≠ 0 ∧
        fderiv ℝ (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam) u = 0 := by
  refine ⟨fun heig ↦ ?_, fun ⟨u, hu0, hf0⟩ ↦ ?_⟩
  · obtain ⟨u, hu0, hu_eq⟩ := (isEigenvalue_def hΩ c₁ c₂ m ρ p q hq_top lam).mp heig
    refine ⟨u, hu0, ?_⟩
    have hf := (hasFDerivAt_rayleighFunctional hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u).fderiv
    rw [hf]
    ext w
    rw [rayleighFunctionalFDeriv_apply hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u w,
      zero_apply, hu_eq w, sub_self]
  · refine (isEigenvalue_def hΩ c₁ c₂ m ρ p q hq_top lam).mpr ⟨u, hu0, fun w ↦ ?_⟩
    have h0 := congrArg (fun L : W1p volume Ω (max p q) →L[ℝ] ℝ ↦ L w) hf0
    have hf := (hasFDerivAt_rayleighFunctional hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u).fderiv
    have h1 := rayleighFunctionalFDeriv_apply hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u w
    rw [hf, zero_apply] at h0
    linarith only [h0, h1]

end RayleighFunctional

end Papers.arxiv_2507_08229
