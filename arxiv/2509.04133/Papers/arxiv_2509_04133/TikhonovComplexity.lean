module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Grigoriy
   Evseev, Egor Petrov, Aleksandr Beznosikov, "Shuffling Heuristic in Variational Inequalities:
   Establishing New Convergence Guarantees", arXiv:2509.04133, https://arxiv.org/abs/2509.04133.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04133.VarianceReduction

/-!
# Oracle Complexity and Tikhonov Regularization for Variance-Reduced Extragradient

Expected per-step component-operator oracle complexity, $\mathcal{O}(n (L^2 / \mu^2)
\log(1 / \varepsilon))$ iteration complexity, and monotone Tikhonov regularization reduction for
Random Reshuffling (RR) and Shuffle Once (SO) variance-reduced proximal extragradient in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2509_04133.vrStepOracleCalls`,
  `Papers.arxiv_2509_04133.pmfExpect_vrStepOracleCalls`,
  `Papers.arxiv_2509_04133.pmfExpect_vrStepOracleCalls_inv`: per-step component oracle cost and
  its expectation (`3` evaluations per step at `p = 1 / n`).
* `Papers.arxiv_2509_04133.rrVR_iteration_complexity`,
  `Papers.arxiv_2509_04133.soVR_iteration_complexity`,
  `Papers.arxiv_2509_04133.vr_complexity_ceil`: logarithmic epoch and iteration complexity bounds
  for strongly monotone finite-sum composite variational inequalities.
* `Papers.arxiv_2509_04133.tikhonov_rrVR_monotone_convergence`,
  `Papers.arxiv_2509_04133.tikhonov_soVR_monotone_convergence`,
  `Papers.arxiv_2509_04133.tikhonov_vr_monotone_complexity_general`,
  `Papers.arxiv_2509_04133.tikhonov_vr_monotone_complexity`: Tikhonov regularization reduction for
  monotone operators yielding $\widetilde{\mathcal{O}}(n (1 + LR/\varepsilon)^2)$ for all
  $\varepsilon > 0$ and $\widetilde{\mathcal{O}}(n L^2 R^2 / \varepsilon^2)$ for
  $\varepsilon \le L R$.

## Source correspondence

Read against `brainlab.tex` (`arXiv:2509.04133`):

* Corollary 2 (`brainlab.tex:315–322, 822–829`): `vrStepOracleCalls`,
  `pmfExpect_vrStepOracleCalls`, `pmfExpect_vrStepOracleCalls_inv`, `rrVR_iteration_complexity`,
  `soVR_iteration_complexity`, `vr_complexity_ceil`.
* Remark 2 (`brainlab.tex:324–326`): `tikhonov_rrVR_monotone_convergence`,
  `tikhonov_soVR_monotone_convergence`, `tikhonov_vr_monotone_complexity_general`,
  `tikhonov_vr_monotone_complexity`.

## Formalization Notes

* Corollary 2 (`brainlab.tex:315–322, 822–829`) inherits the parameter coupling
  $\alpha = 1 - p = 1 - 1 / n$ ($n \ge 2$) from Theorem 2 (`brainlab.tex:306–313`); see
  `Papers/arxiv_2509_04133/VarianceReduction.lean` and `README.md#formalization-notes`.
* Remark 2 (`brainlab.tex:324–326`) states $\widetilde{\mathcal{O}}(n L^2 / \varepsilon^2)$ in the
  small-accuracy regime $\varepsilon \le L R$ (`tikhonov_vr_monotone_complexity`, which assumes
  `ε ≤ L * R` so that $(L + \varepsilon / R)^2 \le 4 L^2$). The unrestricted version
  `tikhonov_vr_monotone_complexity_general` removes `ε ≤ L * R` by retaining the exact factor
  $(L + \varepsilon / R)^2 / (\varepsilon / R)^2$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04133

/-! ### Oracle complexity and monotone Tikhonov regularization reduction -/

section ComplexityAndTikhonov

/-- Component-operator oracle calls performed at one variance-reduced extragradient iteration:
`2` evaluations for `F_i(z^{t+1/2}) - F_i(ω)` plus `n` evaluations on `coin = true`. -/
@[expose] def vrStepOracleCalls (n : ℕ) (coin : Bool) : ℝ := if coin then 2 + (n : ℝ) else 2
/-- Defining formula for `vrStepOracleCalls`. -/
theorem vrStepOracleCalls_def (n : ℕ) (coin : Bool) :
    vrStepOracleCalls n coin = if coin then 2 + (n : ℝ) else 2 := rfl

/-- Expected component-operator oracle calls per iteration equal `2 + p * n`. -/
theorem pmfExpect_vrStepOracleCalls (n : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    pmfExpect (bernoulliBoolPMF p hp₀ hp₁) (vrStepOracleCalls n) = 2 + p * (n : ℝ) := by
  rw [pmfExpect_bernoulliBoolPMF, vrStepOracleCalls_def, vrStepOracleCalls_def]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- For `p = (n : ℝ)⁻¹` and `0 < n`, the expected oracle cost per iteration is `3`. -/
theorem pmfExpect_vrStepOracleCalls_inv {n : ℕ} (hn : 0 < n) :
    pmfExpect (bernoulliBoolPMF (n : ℝ)⁻¹ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hn))) (vrStepOracleCalls n) = 3 := by
  rw [pmfExpect_vrStepOracleCalls, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')]; norm_num

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma pow_one_sub_mul_le_eps {c V₀ ε : ℝ} {T : ℕ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hε : 0 < ε) (hV₀_nn : 0 ≤ V₀) (hT : c⁻¹ * Real.log (V₀ / ε) ≤ (T : ℝ)) :
    (1 - c) ^ T * V₀ ≤ ε := by
  rcases hV₀_nn.eq_or_lt with rfl | hV₀
  · simpa using hε.le
  have hexp_step : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
  have hpow : (1 - c) ^ T ≤ Real.exp (-(T : ℝ) * c) := by
    calc (1 - c) ^ T ≤ (Real.exp (-c)) ^ T := pow_le_pow_left₀ (sub_nonneg.2 hc_le) hexp_step T
      _ = Real.exp (-(T : ℝ) * c) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlog : -(T : ℝ) * c ≤ Real.log (ε / V₀) := by
    have hm := mul_le_mul_of_nonneg_right hT hc_pos.le
    have hcancel : c⁻¹ * Real.log (V₀ / ε) * c = Real.log (V₀ / ε) := by
      rw [mul_right_comm, inv_mul_cancel₀ hc_pos.ne', one_mul]
    rw [hcancel] at hm
    rw [Real.log_div hε.ne' hV₀.ne', ← neg_sub, ← Real.log_div hV₀.ne' hε.ne']; linarith
  calc (1 - c) ^ T * V₀
      ≤ Real.exp (-(T : ℝ) * c) * V₀ := mul_le_mul_of_nonneg_right hpow hV₀.le
    _ ≤ Real.exp (Real.log (ε / V₀)) * V₀ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hlog) hV₀.le
    _ = ε := by rw [Real.exp_log (div_pos hε hV₀), div_mul_cancel₀ _ hV₀.ne']

omit [CompleteSpace H] in
private lemma coupled_rate_le_eps [Nontrivial H] {n : ℕ} {F : Fin n → H → H} {L μ ε : ℝ}
    {zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ) (hε : 0 < ε) (S : ℕ) (st₀ : H × H)
    (hT : 24 * (n : ℝ) * (L ^ 2 / μ ^ 2) * Real.log (vrPotential zStar st₀ / ε) ≤ (S * n : ℝ)) :
    let γ : ℝ := μ / (6 * (n : ℝ) * L ^ 2)
    0 < γ ∧ γ ≤ (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * L ^ 2) ∧
      (1 - γ * μ / 4) ^ (S * n) * vrPotential zStar st₀ ≤ ε := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  set γ : ℝ := μ / (6 * (n : ℝ) * L ^ 2)
  have hγ_eq : γ = (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * L ^ 2) := by
    simp only [γ, sub_sub_cancel]; field_simp [hn_pos_r.ne', hL_pos.ne']
  have hμ_le_L : μ ≤ L := le_of_isComponentLipschitz_of_isComponentStronglyMonotone hn_pos hL hμ
  have hμ_sq_le : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ_pos.le hμ_le_L 2
  have hc_le : γ * μ / 4 ≤ 1 := by
    have h1 : γ * μ / 4 = μ ^ 2 / (24 * (n : ℝ) * L ^ 2) := by simp only [γ]; ring
    rw [h1, div_le_one (by positivity)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    nlinarith
  have hc_inv : (γ * μ / 4)⁻¹ = 24 * (n : ℝ) * (L ^ 2 / μ ^ 2) := by
    simp only [γ]; field_simp [hμ_pos.ne', hL_pos.ne', hn_pos_r.ne']; ring
  refine ⟨by positivity, hγ_eq.le, pow_one_sub_mul_le_eps (T := S * n) (by positivity) hc_le hε
    (vrPotential_nonneg zStar st₀) ?_⟩
  rwa [hc_inv, Nat.cast_mul]

/-- Iteration complexity of RR variance-reduced extragradient: with `p = (n : ℝ)⁻¹`, `α = 1 - p`,
and maximal stepsize `γ = μ / (6 * n * L ^ 2)`, whenever
`24 * n * (L ^ 2 / μ ^ 2) * Real.log (V_0^0 / ε) ≤ S * n`, we have `V_S^n ≤ ε`. -/
theorem rrVR_iteration_complexity {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ ε : ℝ}
    {zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hε : 0 < ε) (S : ℕ) (st₀ : H × H)
    (hT : 24 * (n : ℝ) * (L ^ 2 / μ ^ 2) * Real.log (vrPotential zStar st₀ / ε) ≤ (S * n : ℝ)) :
    let γ : ℝ := μ / (6 * (n : ℝ) * L ^ 2)
    pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
        (fun ωs ↦ vrPotential zStar (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) ≤ ε := by
  dsimp only
  rcases subsingleton_or_nontrivial H with _ | _
  · have hfun : (fun ωs ↦ vrPotential zStar
        (rrVRRunDet F g (μ / (6 * (n : ℝ) * L ^ 2)) (1 - (n : ℝ)⁻¹) S ωs st₀)) = fun _ ↦ 0 := by
      ext ωs
      have h1 : (rrVRRunDet F g (μ / (6 * (n : ℝ) * L ^ 2)) (1 - (n : ℝ)⁻¹) S ωs st₀).1 -
          zStar = 0 := Subsingleton.elim _ _
      have h2 : (rrVRRunDet F g (μ / (6 * (n : ℝ) * L ^ 2)) (1 - (n : ℝ)⁻¹) S ωs st₀).2 -
          zStar = 0 := Subsingleton.elim _ _
      simp [vrPotential_def, h1, h2]
    rw [hfun, pmfExpect_const]; exact hε.le
  obtain ⟨hγ_pos, hγ_lip, hrate⟩ := coupled_rate_le_eps hn hL_pos hL hμ_pos hμ hε S st₀ hT
  exact (rrVR_convergence hn hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar hγ_pos hγ_lip S
    st₀).trans hrate

/-- Iteration complexity of SO variance-reduced extragradient: with `p = (n : ℝ)⁻¹`, `α = 1 - p`,
and maximal stepsize `γ = μ / (6 * n * L ^ 2)`, whenever
`24 * n * (L ^ 2 / μ ^ 2) * Real.log (V_0^0 / ε) ≤ S * n`, we have `V_S^n ≤ ε`. -/
theorem soVR_iteration_complexity {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ ε : ℝ}
    {zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hε : 0 < ε) (S : ℕ) (st₀ : H × H)
    (hT : 24 * (n : ℝ) * (L ^ 2 / μ ^ 2) * Real.log (vrPotential zStar st₀ / ε) ≤ (S * n : ℝ)) :
    let γ : ℝ := μ / (6 * (n : ℝ) * L ^ 2)
    pmfExpect (soVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
        (fun ωs ↦ vrPotential zStar (soVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) ≤ ε := by
  dsimp only
  rcases subsingleton_or_nontrivial H with _ | _
  · have hfun : (fun ωs ↦ vrPotential zStar
        (soVRRunDet F g (μ / (6 * (n : ℝ) * L ^ 2)) (1 - (n : ℝ)⁻¹) S ωs st₀)) = fun _ ↦ 0 := by
      ext ωs
      have h1 : (soVRRunDet F g (μ / (6 * (n : ℝ) * L ^ 2)) (1 - (n : ℝ)⁻¹) S ωs st₀).1 -
          zStar = 0 := Subsingleton.elim _ _
      have h2 : (soVRRunDet F g (μ / (6 * (n : ℝ) * L ^ 2)) (1 - (n : ℝ)⁻¹) S ωs st₀).2 -
          zStar = 0 := Subsingleton.elim _ _
      simp [vrPotential_def, h1, h2]
    rw [hfun, pmfExpect_const]; exact hε.le
  obtain ⟨hγ_pos, hγ_lip, hrate⟩ := coupled_rate_le_eps hn hL_pos hL hμ_pos hμ hε S st₀ hT
  exact (soVR_convergence hn hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar hγ_pos hγ_lip S
    st₀).trans hrate

/-- Explicit `Nat.ceil` epoch-count specialization achieving `V_S^n ≤ ε` simultaneously for both
RR-VR and SO-VR. -/
theorem vr_complexity_ceil {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ ε : ℝ} {zStar : H}
    (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hε : 0 < ε) (st₀ : H × H) {S : ℕ}
    (hS : Nat.ceil (24 * (L ^ 2 / μ ^ 2) * Real.log (vrPotential zStar st₀ / ε)) ≤ S) :
    let γ : ℝ := μ / (6 * (n : ℝ) * L ^ 2)
    pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
        (fun ωs ↦ vrPotential zStar (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) ≤ ε ∧
      pmfExpect (soVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
        (fun ωs ↦ vrPotential zStar (soVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) ≤ ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt hn)
  have hS_real : 24 * (L ^ 2 / μ ^ 2) * Real.log (vrPotential zStar st₀ / ε) ≤ (S : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hS)
  have hT : 24 * (n : ℝ) * (L ^ 2 / μ ^ 2) * Real.log (vrPotential zStar st₀ / ε) ≤
      (S : ℝ) * (n : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hS_real hn_pos.le]
  exact ⟨rrVR_iteration_complexity hn hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar hε S st₀ hT,
    soVR_iteration_complexity hn hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar hε S st₀ hT⟩

omit [CompleteSpace H] in
private lemma inner_finiteSumOp_monotone {n : ℕ} {F : Fin n → H → H} (hn : 0 < n)
    (hmono : IsComponentMonotone F) (z₁ z₂ : H) :
    0 ≤ ⟪finiteSumOp F z₁ - finiteSumOp F z₂, z₁ - z₂⟫_ℝ := by
  have h0 : IsComponentStronglyMonotone F 0 := fun i x y ↦ by
    have hi := hmono i x y; simp only [zero_mul]; exact hi
  simpa using inner_finiteSumOp_sub_ge hn h0 z₁ z₂

private lemma tikhonov_rate_nonneg {n : ℕ} {L μ γ : ℝ} (hn : 2 ≤ n) (hL_pos : 0 < L)
    (hμ_pos : 0 < μ) (hγ_lip : γ ≤ (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * (L + μ) ^ 2)) (S : ℕ) :
    0 ≤ (1 - γ * μ / 4) ^ (S * n) := by
  have hLμ_pos : 0 < L + μ := add_pos hL_pos hμ_pos
  have hp_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)
  have hsq : μ ^ 2 ≤ (L + μ) ^ 2 := pow_le_pow_left₀ hμ_pos.le (by linarith) 2
  have h1 : γ * μ ≤ 1 / 6 := by
    have hm := mul_le_mul_of_nonneg_right hγ_lip hμ_pos.le
    rw [sub_sub_cancel] at hm
    calc γ * μ ≤ ((n : ℝ)⁻¹ * μ / (6 * (L + μ) ^ 2)) * μ := hm
      _ = (n : ℝ)⁻¹ * μ ^ 2 / (6 * (L + μ) ^ 2) := by ring
      _ ≤ 1 * (L + μ) ^ 2 / (6 * (L + μ) ^ 2) := by gcongr
      _ = 1 / 6 := by field_simp [hLμ_pos.ne']
  exact pow_nonneg (by linarith) _

omit [CompleteSpace H] in
private lemma dist_expect_of_pot_expect {Ω : Type*} [Fintype Ω] (μPMF : PMF Ω) (run : Ω → H × H)
    {z₀ zStar zMu : H} {q : ℝ} (hzMu_sq : ‖zMu - zStar‖ ^ 2 ≤ ‖z₀ - zStar‖ ^ 2)
    (hpot : pmfExpect μPMF (fun ωs ↦ vrPotential zMu (run ωs)) ≤ 2 * q * ‖z₀ - zStar‖ ^ 2) :
    pmfExpect μPMF (fun ωs ↦ ‖(run ωs).1 - zStar‖ ^ 2) ≤ 2 * (1 + 2 * q) * ‖z₀ - zStar‖ ^ 2 := by
  have hpt : ∀ ωs, ‖(run ωs).1 - zStar‖ ^ 2 ≤
      2 * vrPotential zMu (run ωs) + 2 * ‖z₀ - zStar‖ ^ 2 := fun ωs ↦ by
    have htri : ‖(run ωs).1 - zStar‖ ^ 2 ≤ 2 * ‖(run ωs).1 - zMu‖ ^ 2 + 2 * ‖zMu - zStar‖ ^ 2 := by
      simpa [sub_add_sub_cancel] using norm_add_sq_le_two_mul ((run ωs).1 - zMu) (zMu - zStar)
    have hle : ‖(run ωs).1 - zMu‖ ^ 2 ≤ vrPotential zMu (run ωs) := by
      rw [vrPotential_def]; linarith [sq_nonneg ‖(run ωs).2 - zMu‖]
    linarith
  calc pmfExpect μPMF (fun ωs ↦ ‖(run ωs).1 - zStar‖ ^ 2)
      ≤ pmfExpect μPMF (fun ωs ↦ 2 * vrPotential zMu (run ωs) + 2 * ‖z₀ - zStar‖ ^ 2) :=
        pmfExpect_mono _ hpt
    _ = 2 * pmfExpect μPMF (fun ωs ↦ vrPotential zMu (run ωs)) + 2 * ‖z₀ - zStar‖ ^ 2 := by
        rw [pmfExpect_add, pmfExpect_mul_left, pmfExpect_const]
    _ ≤ 2 * (1 + 2 * q) * ‖z₀ - zStar‖ ^ 2 := by linarith

/-- Monotone Tikhonov-regularized convergence for RR variance-reduced extragradient. -/
theorem tikhonov_rrVR_monotone_convergence {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ : ℝ} {z₀ zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hmono : IsComponentMonotone F) (hμ_pos : 0 < μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * (L + μ) ^ 2)) (S : ℕ) :
    let Fμ : Fin n → H → H := fun i ↦ tikhonovOp (F i) μ z₀
    ∃! zMu : H, IsCompositeVISol (tikhonovOp (finiteSumOp F) μ z₀) g zMu ∧
      pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
          (fun ωs ↦ vrPotential zMu (rrVRRunDet Fμ g γ (1 - (n : ℝ)⁻¹) S ωs (z₀, z₀))) ≤
        2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 ∧
      pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
          (fun ωs ↦ ‖(rrVRRunDet Fμ g γ (1 - (n : ℝ)⁻¹) S ωs (z₀, z₀)).1 - zStar‖ ^ 2) ≤
        2 * (1 + 2 * (1 - γ * μ / 4) ^ (S * n)) * ‖z₀ - zStar‖ ^ 2 := by
  dsimp only
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  set Fμ : Fin n → H → H := fun i ↦ tikhonovOp (F i) μ z₀
  have hLμ : IsComponentLipschitz Fμ (L + μ) := fun i x y ↦
    tikhonovOp_lipschitz (hL i) hμ_pos.le z₀ x y
  have hμμ : IsComponentStronglyMonotone Fμ μ := fun i x y ↦
    tikhonovOp_stronglyMonotone (hmono i) μ z₀ x y
  have hfs_eq : finiteSumOp Fμ = tikhonovOp (finiteSumOp F) μ z₀ :=
    funext (finiteSumOp_tikhonovOp F hn_pos μ z₀)
  obtain ⟨zMu, hzMu, hzMu_uniq⟩ := existsUnique_isCompositeVISol_finiteSumOp hn_pos hLμ hμ_pos
    hμμ hproper hconv hlsc
  rw [hfs_eq] at hzMu hzMu_uniq
  have hsol := norm_tikhonov_sol_sub_sq_add_le (inner_finiteSumOp_monotone hn_pos hmono)
    hμ_pos hzStar hzMu
  have hv0 : vrPotential zMu (z₀, z₀) ≤ 2 * ‖z₀ - zStar‖ ^ 2 := by
    rw [vrPotential_mk, norm_sub_rev z₀ zMu]; linarith [sq_nonneg ‖zMu - zStar‖]
  have hrr := rrVR_convergence hn (add_pos hL_pos hμ_pos) hLμ hμ_pos hμμ hproper hconv hlsc
    (hfs_eq.symm ▸ hzMu) hγ_pos hγ_lip S (z₀, z₀)
  have hq_nn := tikhonov_rate_nonneg hn hL_pos hμ_pos hγ_lip S
  have hpot_le : pmfExpect _ _ ≤ 2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 :=
    hrr.trans (by calc (1 - γ * μ / 4) ^ (S * n) * vrPotential zMu (z₀, z₀)
        ≤ (1 - γ * μ / 4) ^ (S * n) * (2 * ‖z₀ - zStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv0 hq_nn
      _ = 2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 := by ring)
  exact ⟨zMu, ⟨hzMu, hpot_le, dist_expect_of_pot_expect _ _ (by linarith [sq_nonneg ‖zMu - z₀‖])
    hpot_le⟩, fun z hz ↦ hzMu_uniq z hz.1⟩

/-- Monotone Tikhonov-regularized convergence for SO variance-reduced extragradient. -/
theorem tikhonov_soVR_monotone_convergence {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ : ℝ} {z₀ zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hmono : IsComponentMonotone F) (hμ_pos : 0 < μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * (L + μ) ^ 2)) (S : ℕ) :
    let Fμ : Fin n → H → H := fun i ↦ tikhonovOp (F i) μ z₀
    ∃! zMu : H, IsCompositeVISol (tikhonovOp (finiteSumOp F) μ z₀) g zMu ∧
      pmfExpect (soVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
          (fun ωs ↦ vrPotential zMu (soVRRunDet Fμ g γ (1 - (n : ℝ)⁻¹) S ωs (z₀, z₀))) ≤
        2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 ∧
      pmfExpect (soVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
          (fun ωs ↦ ‖(soVRRunDet Fμ g γ (1 - (n : ℝ)⁻¹) S ωs (z₀, z₀)).1 - zStar‖ ^ 2) ≤
        2 * (1 + 2 * (1 - γ * μ / 4) ^ (S * n)) * ‖z₀ - zStar‖ ^ 2 := by
  dsimp only
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  set Fμ : Fin n → H → H := fun i ↦ tikhonovOp (F i) μ z₀
  have hLμ : IsComponentLipschitz Fμ (L + μ) := fun i x y ↦
    tikhonovOp_lipschitz (hL i) hμ_pos.le z₀ x y
  have hμμ : IsComponentStronglyMonotone Fμ μ := fun i x y ↦
    tikhonovOp_stronglyMonotone (hmono i) μ z₀ x y
  have hfs_eq : finiteSumOp Fμ = tikhonovOp (finiteSumOp F) μ z₀ :=
    funext (finiteSumOp_tikhonovOp F hn_pos μ z₀)
  obtain ⟨zMu, hzMu, hzMu_uniq⟩ := existsUnique_isCompositeVISol_finiteSumOp hn_pos hLμ hμ_pos
    hμμ hproper hconv hlsc
  rw [hfs_eq] at hzMu hzMu_uniq
  have hsol := norm_tikhonov_sol_sub_sq_add_le (inner_finiteSumOp_monotone hn_pos hmono)
    hμ_pos hzStar hzMu
  have hv0 : vrPotential zMu (z₀, z₀) ≤ 2 * ‖z₀ - zStar‖ ^ 2 := by
    rw [vrPotential_mk, norm_sub_rev z₀ zMu]; linarith [sq_nonneg ‖zMu - zStar‖]
  have hso := soVR_convergence hn (add_pos hL_pos hμ_pos) hLμ hμ_pos hμμ hproper hconv hlsc
    (hfs_eq.symm ▸ hzMu) hγ_pos hγ_lip S (z₀, z₀)
  have hq_nn := tikhonov_rate_nonneg hn hL_pos hμ_pos hγ_lip S
  have hpot_le : pmfExpect _ _ ≤ 2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 :=
    hso.trans (by calc (1 - γ * μ / 4) ^ (S * n) * vrPotential zMu (z₀, z₀)
        ≤ (1 - γ * μ / 4) ^ (S * n) * (2 * ‖z₀ - zStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv0 hq_nn
      _ = 2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 := by ring)
  exact ⟨zMu, ⟨hzMu, hpot_le, dist_expect_of_pot_expect _ _ (by linarith [sq_nonneg ‖zMu - z₀‖])
    hpot_le⟩, fun z hz ↦ hzMu_uniq z hz.1⟩

/-- Unrestricted monotone Tikhonov-regularized VR complexity bound valid for all `0 < ε`
(without requiring `ε ≤ L * R`). -/
theorem tikhonov_vr_monotone_complexity_general {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L R ε : ℝ} {z₀ zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hmono : IsComponentMonotone F) (hR : 0 < R) (hε : 0 < ε)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (S : ℕ) (hT : 24 * (n : ℝ) * ((L + ε / R) ^ 2 / (ε / R) ^ 2) *
      Real.log (4 * ‖z₀ - zStar‖ ^ 2 / ε) ≤ (S * n : ℝ)) :
    let μ : ℝ := ε / R
    let Fμ : Fin n → H → H := fun i ↦ tikhonovOp (F i) μ z₀
    let γ : ℝ := μ / (6 * (n : ℝ) * (L + μ) ^ 2)
    ∃ zMu : H, IsCompositeVISol (tikhonovOp (finiteSumOp F) μ z₀) g zMu ∧
      (∀ u : H, g u ≠ ⊥ → g u ≠ ⊤ →
        ⟪finiteSumOp F zMu, zMu - u⟫_ℝ + (g zMu).toReal - (g u).toReal ≤
          (ε / (2 * R)) * ‖u - z₀‖ ^ 2) ∧
      pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
          (fun ωs ↦ vrPotential zMu (rrVRRunDet Fμ g γ (1 - (n : ℝ)⁻¹) S ωs (z₀, z₀))) ≤
        ε / 2 ∧
      pmfExpect (soVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
          (fun ωs ↦ vrPotential zMu (soVRRunDet Fμ g γ (1 - (n : ℝ)⁻¹) S ωs (z₀, z₀))) ≤
        ε / 2 := by
  dsimp only
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  set μ : ℝ := ε / R
  have hμ_pos : 0 < μ := div_pos hε hR
  set γ : ℝ := μ / (6 * (n : ℝ) * (L + μ) ^ 2)
  have hγ_pos : 0 < γ := by positivity
  have hγ_eq : γ = (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * (L + μ) ^ 2) := by
    simp only [γ, sub_sub_cancel]; field_simp [hn_pos_r.ne', (add_pos hL_pos hμ_pos).ne']
  obtain ⟨zMu, ⟨hzMu, hrr_pot, -⟩, -⟩ :=
    tikhonov_rrVR_monotone_convergence hn hL_pos hL hmono hμ_pos hproper hconv hlsc hzStar
      hγ_pos hγ_eq.le S
  obtain ⟨zMu', ⟨hzMu', hso_pot, -⟩, -⟩ :=
    tikhonov_soVR_monotone_convergence hn hL_pos hL hmono hμ_pos hproper hconv hlsc hzStar
      hγ_pos hγ_eq.le S
  have hzMu_eq : zMu' = zMu :=
    hzMu'.unique hμ_pos (tikhonovOp_stronglyMonotone (inner_finiteSumOp_monotone hn_pos hmono) μ z₀)
      hzMu
  subst hzMu_eq
  have hres : ∀ u : H, g u ≠ ⊥ → g u ≠ ⊤ →
      ⟪finiteSumOp F zMu', zMu' - u⟫_ℝ + (g zMu').toReal - (g u).toReal ≤
        (ε / (2 * R)) * ‖u - z₀‖ ^ 2 := fun u hubot hutop ↦ by
    have hr := tikhonov_sol_variational_residual_le hμ_pos.le hzMu' hubot hutop
    have hmu_div : μ / 2 = ε / (2 * R) := by simp only [μ]; ring
    rwa [hmu_div] at hr
  have htarget : 2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2 ≤ ε / 2 := by
    set V₀ : ℝ := 2 * ‖z₀ - zStar‖ ^ 2
    set ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    have hc_pos : 0 < γ * μ / 4 := by positivity
    have hc_le : γ * μ / 4 ≤ 1 := by
      have h1 : γ * μ / 4 = μ ^ 2 / (24 * (n : ℝ) * (L + μ) ^ 2) := by
        simp only [γ]
        field_simp [hn_pos_r.ne', (add_pos hL_pos hμ_pos).ne']
        ring
      rw [h1, div_le_one (by positivity)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      have hsq : μ ^ 2 ≤ (L + μ) ^ 2 := pow_le_pow_left₀ hμ_pos.le (by linarith) 2
      nlinarith
    rcases le_or_gt V₀ ε' with hV_le | hV_gt
    · have hpow_le : (1 - γ * μ / 4) ^ (S * n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hV_nn : 0 ≤ V₀ := by positivity
      calc 2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2
          = (1 - γ * μ / 4) ^ (S * n) * V₀ := by simp only [V₀]; ring
        _ ≤ 1 * V₀ := mul_le_mul_of_nonneg_right hpow_le hV_nn
        _ = V₀ := one_mul V₀
        _ ≤ ε' := hV_le
    · have hratio : V₀ / ε' = 4 * ‖z₀ - zStar‖ ^ 2 / ε := by
        simp only [V₀, ε']; field_simp [hε.ne']; ring
      have hc_inv_eq : (γ * μ / 4)⁻¹ = 24 * (n : ℝ) * ((L + ε / R) ^ 2 / (ε / R) ^ 2) := by
        simp only [γ, μ]
        field_simp [hε.ne', hR.ne', (add_pos hL_pos hμ_pos).ne', hn_pos_r.ne']; ring
      have hstep : (γ * μ / 4)⁻¹ * Real.log (V₀ / ε') ≤ ((S * n : ℕ) : ℝ) := by
        rw [Nat.cast_mul, hc_inv_eq, hratio]; exact hT
      have hpow := pow_one_sub_mul_le_eps hc_pos hc_le hε' (by positivity : 0 ≤ V₀) hstep
      calc 2 * (1 - γ * μ / 4) ^ (S * n) * ‖z₀ - zStar‖ ^ 2
          = (1 - γ * μ / 4) ^ (S * n) * V₀ := by simp only [V₀]; ring
        _ ≤ ε' := hpow
  exact ⟨zMu', hzMu', hres, hrr_pot.trans htarget, hso_pot.trans htarget⟩

/-- Explicit $\widetilde{\mathcal{O}}(n L^2 / \varepsilon^2)$ complexity bound for monotone
operators via Tikhonov regularization with `μ = ε / R` in the small-accuracy regime
`0 < ε ≤ L * R`. -/
theorem tikhonov_vr_monotone_complexity {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L R ε : ℝ} {z₀ zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hmono : IsComponentMonotone F) (hR : 0 < R) (hε : 0 < ε) (hε_le : ε ≤ L * R)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (S : ℕ) (hT : 96 * (n : ℝ) * (L ^ 2 * R ^ 2 / ε ^ 2) *
      Real.log (4 * ‖z₀ - zStar‖ ^ 2 / ε) ≤ (S * n : ℝ)) :
    let μ : ℝ := ε / R
    let Fμ : Fin n → H → H := fun i ↦ tikhonovOp (F i) μ z₀
    let γ : ℝ := μ / (6 * (n : ℝ) * (L + μ) ^ 2)
    ∃ zMu : H, IsCompositeVISol (tikhonovOp (finiteSumOp F) μ z₀) g zMu ∧
      (∀ u : H, g u ≠ ⊥ → g u ≠ ⊤ →
        ⟪finiteSumOp F zMu, zMu - u⟫_ℝ + (g zMu).toReal - (g u).toReal ≤
          (ε / (2 * R)) * ‖u - z₀‖ ^ 2) ∧
      pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
          (fun ωs ↦ vrPotential zMu (rrVRRunDet Fμ g γ (1 - (n : ℝ)⁻¹) S ωs (z₀, z₀))) ≤
        ε / 2 ∧
      pmfExpect (soVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
          (fun ωs ↦ vrPotential zMu (soVRRunDet Fμ g γ (1 - (n : ℝ)⁻¹) S ωs (z₀, z₀))) ≤
        ε / 2 := by
  have hT_gen : 24 * (n : ℝ) * ((L + ε / R) ^ 2 / (ε / R) ^ 2) *
      Real.log (4 * ‖z₀ - zStar‖ ^ 2 / ε) ≤ (S * n : ℝ) := by
    rcases le_or_gt (4 * ‖z₀ - zStar‖ ^ 2 / ε) 1 with hratio | hratio
    · have hlog_le : Real.log (4 * ‖z₀ - zStar‖ ^ 2 / ε) ≤ 0 := by
        rcases eq_or_lt_of_le (show 0 ≤ 4 * ‖z₀ - zStar‖ ^ 2 / ε by positivity) with h0 | hpos
        · rw [← h0, Real.log_zero]
        · exact Real.log_nonpos hpos.le hratio
      have hcoef_nn : 0 ≤ 24 * (n : ℝ) * ((L + ε / R) ^ 2 / (ε / R) ^ 2) := by positivity
      have hSn_nn : (0 : ℝ) ≤ S * n := by positivity
      exact (mul_nonpos_of_nonneg_of_nonpos hcoef_nn hlog_le).trans hSn_nn
    · have hlog_pos : 0 < Real.log (4 * ‖z₀ - zStar‖ ^ 2 / ε) := Real.log_pos hratio
      have hμ_le_L : ε / R ≤ L := (div_le_iff₀ hR).2 hε_le
      have hsq4 : (L + ε / R) ^ 2 ≤ 4 * L ^ 2 := by
        calc (L + ε / R) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * L ^ 2 := by ring
      have hmu_sq : 4 * L ^ 2 / (ε / R) ^ 2 = 4 * (L ^ 2 * R ^ 2 / ε ^ 2) := by
        field_simp [hε.ne', hR.ne']
      have hcoef : 24 * (n : ℝ) * ((L + ε / R) ^ 2 / (ε / R) ^ 2) ≤
          96 * (n : ℝ) * (L ^ 2 * R ^ 2 / ε ^ 2) := by
        calc 24 * (n : ℝ) * ((L + ε / R) ^ 2 / (ε / R) ^ 2)
            ≤ 24 * (n : ℝ) * (4 * L ^ 2 / (ε / R) ^ 2) := by gcongr
          _ = 96 * (n : ℝ) * (L ^ 2 * R ^ 2 / ε ^ 2) := by rw [hmu_sq]; ring
      exact (mul_le_mul_of_nonneg_right hcoef hlog_pos.le).trans hT
  exact tikhonov_vr_monotone_complexity_general hn hL_pos hL hmono hR hε hproper hconv hlsc
    hzStar S hT_gen

end ComplexityAndTikhonov

end Papers.arxiv_2509_04133
