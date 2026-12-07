module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romi Lifshitz, "Noise-Robust Self-Testing:
   Detecting Non-Locality in Noisy Non-Local Inputs", arXiv:2505.13537 (v1),
   https://arxiv.org/abs/2505.13537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13537.GappedScore

import PaperLib.Probability.AntiConcentration.PoissonBinomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Critical Visibilities, Monotonicity of Gaps, Asymptotic Crossings, and Noise-Tolerance

Formalization of Sections IV.C, VI.B, Appendix D (Lemma 3), and the repaired analytic
monotonicity and crossing theorems (Lemma 2, Theorem VI.6) of `arXiv:2505.13537v1` under
standard Lean axioms.

## Main declarations

1. **Exact critical visibilities (`Sec. IV.C`, `VI.B`)**: closed-form noise-tolerance thresholds
   `etaStarCHSH = √(1 / √2)`, `etaStarTwoChsh = √(√5 - √2)`, and
   `etaStarMSG = √((2√11 - 2) / 5)`, strict ordering `etaStarCHSH < etaStarTwoChsh < etaStarMSG`,
   compatible CPTP channel extensions onto `Fin 4 × Fin 4` (`twoChshDepolarizedChannel`,
   `msgDepolarizedChannel`), `NoiseTolerant` threshold equivalences, and explicit
   `CompareNoiseTolerance` evaluations at `η = 0.88` and `η = 0.93`.
2. **Repaired gap-monotonicity lemma (Lemma 2, `main.tex:1201–1211`)**: exact iff
   characterization of strict monotonicity for 2-qubit depolarizing strategies
   (`depolarizing2Qubit_gap_strictMono_iff`), general 4-qubit quartic monotonicity
   (`depolarizingGapPoly_strictMonoOn`, `fourQubitBernsteinPoly_strictMonoOn`), and strict
   monotonicity of `chshGap`, `twoChshGap`, and `msgGap` on `[0, 1]`.
3. **Asymptotic limit at `η*` and repaired crossing bound (Lemma 3, Theorem VI.6)**: exact `1 / 2`
   convergence `tendsto_convincingness_self_one_half` for `p ∈ (0, 1)`, finite-`n` strict crossing
   bound `etaStar_lt_sigCrossing` with Lord corollaries, and asymptotic guarantee
   `eventually_etaStar_lt_sigCrossing`.
4. **Concrete 4-axis game configurations (`Secs. III.B.4`, `IV.A`)**: `chshConfig`,
   `twoChshConfig`, and `msgConfig` inhabiting `GameConfiguration` on the three optimal games, with
   `withChannel` score and convincingness bridges to `chshDepolarizedScoreUnit`,
   `twoChshDepolarizedScoreUnit`, and `msgDepolarizedScoreUnit`.

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. III.B.4, IV.A, IV.C, VI.B, App. D):
  - Two-game comparison protocol (Definition III.35, lines 532–555).
  - 4-axis noise-robustness framework (Sec. III.B.4, lines 680–753) and analysis across noise
    levels (Sec. IV.A, lines 765–780).
  - Noise-tolerance analysis (Sec. VI.B, lines 1173–1185).
  - Crossing separation (Theorem VI.6, lines 1187–1199) and gap monotonicity (Lemma 2,
    lines 1201–1211).
  - Appendix D, Lemma 3 (`main.tex:1427–1437`).

## Formalization notes

See `Papers/arxiv_2505_13537/Errata.lean` and `README.md#formalization-notes` for missing hypotheses
in Lemma 2 (`main.tex:1201–1211`) and Theorem VI.6 (`main.tex:1187–1199`) and the `1 / 2` vs. `1`
limit in Lemma 3 (`main.tex:1429–1437`).
-/

public section

namespace Papers.arxiv_2505_13537

open Filter MeasureTheory ProbabilityTheory Set
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder ProbabilityTheory Topology
  unitInterval
open QuantumInformation

/-! ### Critical Visibilities and Gap Monotonicity -/

section CriticalVisibilitiesAndMonotonicity

private lemma sqrt2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt5_bounds : (2.23606 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23607 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt11_bounds : (3.31662 : ℝ) < Real.sqrt 11 ∧ Real.sqrt 11 < 3.31663 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Exact critical depolarizing visibility `η*_CHSH = √(1 / √2)` (`≈ 0.8409`) where
`chshGap η = 0`. -/
noncomputable def etaStarCHSH : ℝ :=
  Real.sqrt (1 / Real.sqrt 2)

/-- Definitional unfolding of `etaStarCHSH`. -/
theorem etaStarCHSH_def : etaStarCHSH = Real.sqrt (1 / Real.sqrt 2) := by rfl

/-- Positivity of `etaStarCHSH`. -/
theorem etaStarCHSH_pos : 0 < etaStarCHSH :=
  Real.sqrt_pos.mpr (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)))

/-- Upper bound `etaStarCHSH < 1`. -/
theorem etaStarCHSH_lt_one : etaStarCHSH < 1 := by
  rw [etaStarCHSH_def]
  refine (Real.sqrt_lt' one_pos).mpr ?_
  rw [one_pow, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Numerical enclosure `0.840 < etaStarCHSH < 0.841`. -/
theorem etaStarCHSH_bounds : (840 / 1000 : ℝ) < etaStarCHSH ∧ etaStarCHSH < 841 / 1000 := by
  obtain ⟨h2lo, h2hi⟩ := sqrt2_bounds
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [etaStarCHSH_def]
  refine ⟨Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_lt' (by norm_num)).mpr ?_⟩
  · rw [lt_div_iff₀ h2pos]; nlinarith
  · rw [div_lt_iff₀ h2pos]; nlinarith

/-- `etaStarCHSH` viewed as an element of `unitInterval`. -/
noncomputable def etaStarCHSHUnit : unitInterval :=
  ⟨etaStarCHSH, etaStarCHSH_pos.le, etaStarCHSH_lt_one.le⟩

/-- Underlying real value of `etaStarCHSHUnit`. -/
@[simp] theorem etaStarCHSHUnit_coe : (etaStarCHSHUnit : ℝ) = etaStarCHSH := by rfl

/-- `chshGap` vanishes at `etaStarCHSH`. -/
theorem chshGap_etaStarCHSH : chshGap etaStarCHSH = 0 := by
  have h2nn : (0 : ℝ) ≤ 1 / Real.sqrt 2 := (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))).le
  have hsq : etaStarCHSH ^ 2 = 1 / Real.sqrt 2 := Real.sq_sqrt h2nn
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [chshGap_def, hsq]
  field_simp [hne]
  ring

/-- Exact critical depolarizing visibility `η*_{2-CHSH} = √(√5 - √2)` (`≈ 0.9066`) where
`twoChshGap η = 0`. -/
noncomputable def etaStarTwoChsh : ℝ :=
  Real.sqrt (Real.sqrt 5 - Real.sqrt 2)

/-- Definitional unfolding of `etaStarTwoChsh`. -/
theorem etaStarTwoChsh_def : etaStarTwoChsh = Real.sqrt (Real.sqrt 5 - Real.sqrt 2) := by rfl

/-- Positivity of `etaStarTwoChsh`. -/
theorem etaStarTwoChsh_pos : 0 < etaStarTwoChsh := by
  rw [etaStarTwoChsh_def, Real.sqrt_pos]
  exact sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

/-- Upper bound `etaStarTwoChsh < 1`. -/
theorem etaStarTwoChsh_lt_one : etaStarTwoChsh < 1 := by
  obtain ⟨_, h5hi⟩ := sqrt5_bounds
  obtain ⟨h2lo, _⟩ := sqrt2_bounds
  rw [etaStarTwoChsh_def]
  exact (Real.sqrt_lt' one_pos).mpr (by linarith)

/-- Numerical enclosure `0.906 < etaStarTwoChsh < 0.907`. -/
theorem etaStarTwoChsh_bounds :
    (906 / 1000 : ℝ) < etaStarTwoChsh ∧ etaStarTwoChsh < 907 / 1000 := by
  obtain ⟨h5lo, h5hi⟩ := sqrt5_bounds
  obtain ⟨h2lo, h2hi⟩ := sqrt2_bounds
  rw [etaStarTwoChsh_def]
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith), (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

/-- `etaStarTwoChsh` viewed as an element of `unitInterval`. -/
noncomputable def etaStarTwoChshUnit : unitInterval :=
  ⟨etaStarTwoChsh, etaStarTwoChsh_pos.le, etaStarTwoChsh_lt_one.le⟩

/-- Underlying real value of `etaStarTwoChshUnit`. -/
@[simp] theorem etaStarTwoChshUnit_coe : (etaStarTwoChshUnit : ℝ) = etaStarTwoChsh := by rfl

/-- `twoChshGap` vanishes at `etaStarTwoChsh`. -/
theorem twoChshGap_etaStarTwoChsh : twoChshGap etaStarTwoChsh = 0 := by
  have hsub_nn : 0 ≤ Real.sqrt 5 - Real.sqrt 2 :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))
  have hsq : etaStarTwoChsh ^ 2 = Real.sqrt 5 - Real.sqrt 2 := Real.sq_sqrt hsub_nn
  have h4 : etaStarTwoChsh ^ 4 = (etaStarTwoChsh ^ 2) ^ 2 := by ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [twoChshGap_def, h4, hsq]
  nlinarith

/-- Exact critical depolarizing visibility `η*_MSG = √((2√11 - 2) / 5)` (`≈ 0.9626`) where
`msgGap η = 0`. -/
noncomputable def etaStarMSG : ℝ :=
  Real.sqrt ((2 * Real.sqrt 11 - 2) / 5)

/-- Definitional unfolding of `etaStarMSG`. -/
theorem etaStarMSG_def : etaStarMSG = Real.sqrt ((2 * Real.sqrt 11 - 2) / 5) := by rfl

/-- Positivity of `etaStarMSG`. -/
theorem etaStarMSG_pos : 0 < etaStarMSG := by
  obtain ⟨h11lo, _⟩ := sqrt11_bounds
  rw [etaStarMSG_def, Real.sqrt_pos]
  linarith

/-- Upper bound `etaStarMSG < 1`. -/
theorem etaStarMSG_lt_one : etaStarMSG < 1 := by
  obtain ⟨_, h11hi⟩ := sqrt11_bounds
  rw [etaStarMSG_def]
  exact (Real.sqrt_lt' one_pos).mpr (by linarith)

/-- Numerical enclosure `0.962 < etaStarMSG < 0.963`. -/
theorem etaStarMSG_bounds : (962 / 1000 : ℝ) < etaStarMSG ∧ etaStarMSG < 963 / 1000 := by
  obtain ⟨h11lo, h11hi⟩ := sqrt11_bounds
  rw [etaStarMSG_def]
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith), (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

/-- `etaStarMSG` viewed as an element of `unitInterval`. -/
noncomputable def etaStarMSGUnit : unitInterval :=
  ⟨etaStarMSG, etaStarMSG_pos.le, etaStarMSG_lt_one.le⟩

/-- Underlying real value of `etaStarMSGUnit`. -/
@[simp] theorem etaStarMSGUnit_coe : (etaStarMSGUnit : ℝ) = etaStarMSG := by rfl

/-- `msgGap` vanishes at `etaStarMSG`. -/
theorem msgGap_etaStarMSG : msgGap etaStarMSG = 0 := by
  have hnn : 0 ≤ (2 * Real.sqrt 11 - 2) / 5 := by linarith [sqrt11_bounds.1]
  have hsq : etaStarMSG ^ 2 = (2 * Real.sqrt 11 - 2) / 5 := Real.sq_sqrt hnn
  have h4 : etaStarMSG ^ 4 = (etaStarMSG ^ 2) ^ 2 := by ring
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  rw [msgGap_def, h4, hsq]
  nlinarith

/-- Strict critical-visibility ordering `η*_CHSH < η*_{2-CHSH}` (`0.8409 < 0.9066`). -/
theorem etaStarCHSH_lt_etaStarTwoChsh : etaStarCHSH < etaStarTwoChsh := by
  linarith [etaStarCHSH_bounds.2, etaStarTwoChsh_bounds.1]

/-- Strict critical-visibility ordering `η*_{2-CHSH} < η*_MSG` (`0.9066 < 0.9626`). -/
theorem etaStarTwoChsh_lt_etaStarMSG : etaStarTwoChsh < etaStarMSG := by
  linarith [etaStarTwoChsh_bounds.2, etaStarMSG_bounds.1]

/-- **Two-qubit depolarizing gap monotonicity**: for any score operator `S`, bound `ωc`, and
trace-1 reference matrix `ρ_ref`, `Re Tr(S · depolarizing2Qubit η ρ_ref) - ωc` is strictly
increasing on `unitInterval` iff `ρ_ref` strictly outperforms `maximallyMixed (Fin 2 × Fin 2)`. -/
theorem depolarizing2Qubit_gap_strictMono_iff
    (S : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ωc : ℝ)
    {ρ_ref : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : CStarMatrix.trace ρ_ref = 1) :
    StrictMono (fun η : unitInterval ↦
      (CStarMatrix.trace
        (S * depolarizing2Qubit η (unitInterval.nonneg η) (unitInterval.le_one η) ρ_ref)).re -
        ωc) ↔
      (CStarMatrix.trace (S * maximallyMixed (Fin 2 × Fin 2))).re <
        (CStarMatrix.trace (S * ρ_ref)).re := by
  let a : ℝ := (CStarMatrix.trace (S * ρ_ref)).re
  let b : ℝ := (CStarMatrix.trace (S * maximallyMixed (Fin 2 × Fin 2))).re
  have hval (η : unitInterval) :
      (CStarMatrix.trace
        (S * depolarizing2Qubit η (unitInterval.nonneg η) (unitInterval.le_one η) ρ_ref)).re -
        ωc =
        (η : ℝ) ^ 2 * a + (1 - (η : ℝ) ^ 2) * b - ωc := by
    rw [depolarizing2Qubit_apply (unitInterval.nonneg η) (unitInterval.le_one η) hρ,
      CStarMatrix.mul_add, CStarMatrix.trace_add, Complex.add_re,
      CStarMatrix.mul_smul, CStarMatrix.mul_smul, CStarMatrix.trace_smul,
      CStarMatrix.trace_smul, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  constructor
  · intro hmono
    have hlt : (0 : unitInterval) < (1 : unitInterval) := by change (0 : ℝ) < 1; norm_num
    have hstep := hmono hlt
    dsimp only at hstep
    rw [hval 0, hval 1] at hstep
    change (0 : ℝ) ^ 2 * a + (1 - (0 : ℝ) ^ 2) * b - ωc <
        (1 : ℝ) ^ 2 * a + (1 - (1 : ℝ) ^ 2) * b - ωc at hstep
    norm_num at hstep
    exact hstep
  · intro hab η₁ η₂ hη
    dsimp only
    rw [hval η₁, hval η₂]
    have hsq : (η₁ : ℝ) ^ 2 < (η₂ : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hη (unitInterval.nonneg η₁) (by norm_num)
    have hdiff : ((η₂ : ℝ) ^ 2 * a + (1 - (η₂ : ℝ) ^ 2) * b - ωc) -
        ((η₁ : ℝ) ^ 2 * a + (1 - (η₁ : ℝ) ^ 2) * b - ωc) =
        ((η₂ : ℝ) ^ 2 - (η₁ : ℝ) ^ 2) * (a - b) := by ring
    linarith [mul_pos (sub_pos.mpr hsq) (sub_pos.mpr hab)]

/-- **Four-qubit quartic gap monotonicity**: `depolarizingGapPoly c₁ c₂ d ωc` is strictly
increasing on `[0, 1]` whenever `0 ≤ c₁`, `0 ≤ c₁ + 2 * c₂`, and not both vanish. -/
theorem depolarizingGapPoly_strictMonoOn {c₁ c₂ d ωc : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₁ + 2 * c₂) (hne : 0 < c₁ ∨ 0 < c₁ + 2 * c₂) :
    StrictMonoOn (depolarizingGapPoly c₁ c₂ d ωc) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (by
      have hc : Continuous fun η : ℝ ↦ depolarizingGapPoly c₁ c₂ d ωc η := by
        simp only [depolarizingGapPoly_def]; fun_prop
      exact hc.continuousOn) fun η hη ↦ ?_
  rw [interior_Icc] at hη
  have hderiv : HasDerivAt (depolarizingGapPoly c₁ c₂ d ωc)
      (2 * η * (c₁ + 2 * c₂ * η ^ 2)) η := by
    have h1 := ((hasDerivAt_pow 2 η).const_mul c₁)
    have h2 := ((hasDerivAt_pow 4 η).const_mul c₂)
    refine (((h1.add h2).add_const d).sub_const ωc).congr_deriv ?_
    ring
  rw [hderiv.deriv]
  have hu0 : 0 < η ^ 2 := pow_pos hη.1 2
  have hu1 : η ^ 2 < 1 := by nlinarith [hη.1, hη.2]
  have hcomb : c₁ + 2 * c₂ * η ^ 2 = (1 - η ^ 2) * c₁ + η ^ 2 * (c₁ + 2 * c₂) := by ring
  have hpos_inner : 0 < c₁ + 2 * c₂ * η ^ 2 := by
    rw [hcomb]
    rcases hne with hc₁_pos | hc₂_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu1) hc₁_pos)
        (mul_nonneg hu0.le hc₂)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hu1).le hc₁)
        (mul_pos hu0 hc₂_pos)
  exact mul_pos (mul_pos two_pos hη.1) hpos_inner

/-- Bernstein parameterization of 4-qubit gap monotonicity:
`η ↦ fourQubitBernsteinPoly k_ideal k_part k_mixed η - ωc` is strictly increasing on `[0, 1]`
whenever `2 * k_mixed ≤ k_part ≤ 2 * k_ideal` and `k_mixed < k_ideal`. -/
theorem fourQubitBernsteinPoly_strictMonoOn {k_ideal k_part k_mixed ωc : ℝ}
    (h1 : 2 * k_mixed ≤ k_part) (h2 : k_part ≤ 2 * k_ideal) (hstrict : k_mixed < k_ideal) :
    StrictMonoOn (fun η ↦ fourQubitBernsteinPoly k_ideal k_part k_mixed η - ωc)
      (Set.Icc 0 1) := by
  have heq : (fun η ↦ fourQubitBernsteinPoly k_ideal k_part k_mixed η - ωc) =
      depolarizingGapPoly (k_part - 2 * k_mixed) (k_ideal - k_part + k_mixed) k_mixed ωc := by
    ext η; exact fourQubitBernsteinPoly_sub_eq_depolarizingGapPoly k_ideal k_part k_mixed ωc η
  rw [heq]
  have hc₁ : 0 ≤ k_part - 2 * k_mixed := sub_nonneg.mpr h1
  have hc₂ : 0 ≤ (k_part - 2 * k_mixed) + 2 * (k_ideal - k_part + k_mixed) := by linarith
  have hne : 0 < k_part - 2 * k_mixed ∨
      0 < (k_part - 2 * k_mixed) + 2 * (k_ideal - k_part + k_mixed) := by
    by_cases h : k_part = 2 * k_mixed
    · right; linarith
    · left; exact lt_of_le_of_ne hc₁ (Ne.symm (sub_ne_zero.mpr h))
  exact depolarizingGapPoly_strictMonoOn hc₁ hc₂ hne

/-- `chshGap` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_chshGap : StrictMonoOn chshGap (Set.Icc 0 1) := by
  have hpos : 0 < Real.sqrt 2 / 4 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  exact depolarizingGapPoly_strictMonoOn hpos.le (by linarith) (Or.inl hpos)

/-- `twoChshGap` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_twoChshGap : StrictMonoOn twoChshGap (Set.Icc 0 1) := by
  have hpos : 0 < Real.sqrt 2 / 4 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  exact depolarizingGapPoly_strictMonoOn hpos.le (by linarith) (Or.inl hpos)

/-- `msgGap` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_msgGap : StrictMonoOn msgGap (Set.Icc 0 1) :=
  depolarizingGapPoly_strictMonoOn (by norm_num) (by norm_num) (Or.inl (by norm_num))

end CriticalVisibilitiesAndMonotonicity

/-! ### Channel Compatibility, Noise-Tolerance Thresholds, and Protocol Comparison -/

section NoiseToleranceComparison

/-- Unitary coordinate-permutation quantum channel corresponding to `e : m ≃ n`, acting by
`X ↦ reindexCStar e X`. -/
noncomputable def reindexChannel {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) :
    QuantumChannel m n := by
  classical
  let K : PUnit.{1} → CStarMatrix n m ℂ := fun _ ↦
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if e.symm i = j then 1 else 0)
  have hK : ∑ s : PUnit.{1}, (K s).conjTranspose * K s = 1 := by
    ext a b
    rw [Fintype.sum_unique, CStarMatrix.mul_apply, Finset.sum_eq_single (e a)]
    · simp only [K, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
        Matrix.of_apply, e.symm_apply_apply, ↓reduceIte, star_one, one_mul, CStarMatrix.one_apply]
    · intro i _ hi
      have hne : e.symm i ≠ a := fun h ↦ hi (e.symm.injective (by simpa using h))
      simp [K, hne]
    · intro ha; exact absurd (Finset.mem_univ (e a)) ha
  exact QuantumChannel.ofSchrodingerKraus K hK

/-- Applying `reindexChannel e` recovers `reindexCStar e`. -/
@[simp] theorem reindexChannel_apply {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (X : CStarMatrix m m ℂ) : reindexChannel e X = reindexCStar e X := by
  classical
  ext i j
  change (∑ _ : PUnit.{1}, _) = reindexCStar e X i j
  rw [Fintype.sum_unique, CStarMatrix.mul_apply]
  let K : CStarMatrix n m ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun p q ↦ if e.symm p = q then 1 else 0)
  have hL (k : m) : (K * X) i k = X (e.symm i) k := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single (e.symm i)]
    · simp [K]
    · intro r _ hr; simp [K, hr.symm]
    · intro hi; exact absurd (Finset.mem_univ (e.symm i)) hi
  change ∑ k : m, (K * X) i k * K.conjTranspose k j = X (e.symm i) (e.symm j)
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [hL, CStarMatrix.conjTranspose_apply]; simp [K]
  · intro k _ hk; rw [hL, CStarMatrix.conjTranspose_apply]; simp [K, hk.symm]
  · intro hj; exact absurd (Finset.mem_univ (e.symm j)) hj

private lemma reindexChannel_comp_symm {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) :
    (reindexChannel e.symm).comp (reindexChannel e) = QuantumChannel.id m := by
  ext X i j; simp

private lemma isVisibilityChannelExtension_depol2_depol4 :
    IsVisibilityChannelExtension
      (fun η : unitInterval ↦ depolarizing2Qubit η η.2.1 η.2.2)
      (fun η : unitInterval ↦ depolarizing4Qubit η η.2.1 η.2.2) := by
  refine ⟨kronAppendChannel (Fin 2 × Fin 2) (Fin 2 × Fin 2) eprState isDensityMatrix_eprState,
    QuantumChannel.partialTraceRight (Fin 2 × Fin 2) (Fin 2 × Fin 2), ?_,
    fun η ↦ QuantumChannel.partialTraceRight_comp_kronecker _ _⟩
  ext X i j
  simp only [QuantumChannel.comp_apply, QuantumChannel.partialTraceRight_apply,
    CStarMatrix.partialTraceRightCP_apply, kronAppendChannel_apply, kron_apply,
    ← Finset.mul_sum, QuantumChannel.id_apply]
  rw [show ∑ k : Fin 2 × Fin 2, eprState k k = 1 from isDensityMatrix_eprState.trace_eq_one,
    mul_one]

private lemma isVisibilityChannelExtension_conjugate {H₁ H₂ H₃ : Type*} [Fintype H₁]
    [Fintype H₂] [Fintype H₃] (e : H₂ ≃ H₃)
    {Φ₁ : unitInterval → QuantumChannel H₁ H₁}
    {Φ₂ : unitInterval → QuantumChannel H₂ H₂}
    (hext : IsVisibilityChannelExtension Φ₁ Φ₂) :
    IsVisibilityChannelExtension Φ₁
      (fun η ↦ (reindexChannel e).comp ((Φ₂ η).comp (reindexChannel e.symm))) := by
  rcases hext with ⟨ι, proj, hid, hinter⟩
  refine ⟨(reindexChannel e).comp ι, proj.comp (reindexChannel e.symm), ?_, fun η ↦ ?_⟩
  · calc (proj.comp (reindexChannel e.symm)).comp ((reindexChannel e).comp ι)
        = proj.comp (((reindexChannel e.symm).comp (reindexChannel e)).comp ι) := by ext X; rfl
      _ = proj.comp ι := by rw [reindexChannel_comp_symm]; ext X; rfl
      _ = QuantumChannel.id H₁ := hid
  · calc (proj.comp (reindexChannel e.symm)).comp
          ((reindexChannel e).comp ((Φ₂ η).comp (reindexChannel e.symm)))
        = (proj.comp (((reindexChannel e.symm).comp (reindexChannel e)).comp (Φ₂ η))).comp
            (reindexChannel e.symm) := by ext X; rfl
      _ = (proj.comp (Φ₂ η)).comp (reindexChannel e.symm) := by
          rw [reindexChannel_comp_symm]; ext X; rfl
      _ = ((Φ₁ η).comp proj).comp (reindexChannel e.symm) := by rw [hinter η]
      _ = (Φ₁ η).comp (proj.comp (reindexChannel e.symm)) := by ext X; rfl

/-- Composite permutation mapping EPR-pair order `((Fin 2 × Fin 2) × (Fin 2 × Fin 2))` to
flattened Alice–Bob `Fin 4 × Fin 4` order for `twoChshGame`. -/
@[expose] def twoChshPermEquiv : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 4 × Fin 4 :=
  eprToAliceBobEquiv.trans toFin4ProdEquiv

/-- Definitional unfolding of `twoChshPermEquiv`. -/
theorem twoChshPermEquiv_def :
    twoChshPermEquiv = eprToAliceBobEquiv.trans toFin4ProdEquiv := by rfl

/-- Ideal two-EPR reference state for `twoChshGame` in `Fin 4 × Fin 4` coordinates. -/
@[expose] noncomputable def twoChshRefState : CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  reindexCStar twoChshPermEquiv (kron eprState eprState)

/-- Definitional unfolding of `twoChshRefState`. -/
theorem twoChshRefState_def :
    twoChshRefState = reindexCStar twoChshPermEquiv (kron eprState eprState) := by rfl

/-- `twoChshRefState` is a density matrix. -/
theorem isDensityMatrix_twoChshRefState : CStarMatrix.IsDensityMatrix twoChshRefState :=
  isDensityMatrix_reindexCStar twoChshPermEquiv
    (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState)

/-- 4-qubit depolarizing channel in flattened Alice–Bob `Fin 4 × Fin 4` coordinates for
`twoChshGame`. -/
noncomputable def twoChshDepolarizedChannel (η : unitInterval) :
    QuantumChannel (Fin 4 × Fin 4) (Fin 4 × Fin 4) :=
  (reindexChannel twoChshPermEquiv).comp
    ((depolarizing4Qubit η η.2.1 η.2.2).comp (reindexChannel twoChshPermEquiv.symm))

/-- Applying `twoChshDepolarizedChannel η` to `twoChshRefState` yields
`twoChshDepolarizedState η`. -/
@[simp] theorem twoChshDepolarizedChannel_refState (η : unitInterval) :
    twoChshDepolarizedChannel η twoChshRefState = twoChshDepolarizedState η η.2.1 η.2.2 := by
  have h1 : reindexCStar twoChshPermEquiv.symm twoChshRefState = kron eprState eprState := by
    ext i j; simp [twoChshRefState]
  have h2 : ∀ X, reindexCStar twoChshPermEquiv X =
      reindexCStar toFin4ProdEquiv (permute4Qubit X) := fun X ↦ by
    ext i j; rfl
  simp only [twoChshDepolarizedChannel, QuantumChannel.comp_apply, reindexChannel_apply, h1, h2,
    twoChshDepolarizedState_def]

/-- `depolarizing2Qubit` and `twoChshDepolarizedChannel` are compatible visibility channels. -/
theorem compatibleNoiseChannels_depolarizing2Qubit_twoChsh :
    CompatibleNoiseChannels
      (fun η : unitInterval ↦ depolarizing2Qubit η η.2.1 η.2.2)
      twoChshDepolarizedChannel :=
  Or.inl (isVisibilityChannelExtension_conjugate twoChshPermEquiv
    isVisibilityChannelExtension_depol2_depol4)

/-- Composite permutation mapping EPR-pair order `((Fin 2 × Fin 2) × (Fin 2 × Fin 2))` to
flattened Alice–Bob `Fin 4 × Fin 4` coordinates for `msgGame`. -/
@[expose] def msgPermEquiv : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 4 × Fin 4 :=
  msgQubitPerm.trans
    (Equiv.prodCongr (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2)))

/-- Definitional unfolding of `msgPermEquiv`. -/
theorem msgPermEquiv_def :
    msgPermEquiv = msgQubitPerm.trans
      (Equiv.prodCongr (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))) :=
  by rfl

/-- Ideal two-EPR reference state for `msgGame` in `Fin 4 × Fin 4` coordinates
(`msgFlattenState msgOptState`). -/
@[expose] noncomputable def msgRefState : CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  reindexCStar msgPermEquiv (kron eprState eprState)

/-- Definitional unfolding of `msgRefState`. -/
theorem msgRefState_def :
    msgRefState = reindexCStar msgPermEquiv (kron eprState eprState) := by rfl

/-- `msgRefState` is a density matrix. -/
theorem isDensityMatrix_msgRefState : CStarMatrix.IsDensityMatrix msgRefState :=
  isDensityMatrix_reindexCStar msgPermEquiv
    (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState)

/-- 4-qubit depolarizing channel in flattened Alice–Bob `Fin 4 × Fin 4` coordinates for
`msgGame`. -/
noncomputable def msgDepolarizedChannel (η : unitInterval) :
    QuantumChannel (Fin 4 × Fin 4) (Fin 4 × Fin 4) :=
  (reindexChannel msgPermEquiv).comp
    ((depolarizing4Qubit η η.2.1 η.2.2).comp (reindexChannel msgPermEquiv.symm))

/-- Applying `msgDepolarizedChannel η` to `msgRefState` yields
`msgFlattenState (msgDepolarizedState η)`. -/
@[simp] theorem msgDepolarizedChannel_refState (η : unitInterval) :
    msgDepolarizedChannel η msgRefState = msgFlattenState (msgDepolarizedState η η.2.1 η.2.2) := by
  have h1 : reindexCStar msgPermEquiv.symm msgRefState = kron eprState eprState := by
    ext i j; simp [msgRefState]
  have h2 : ∀ X, reindexCStar msgPermEquiv X = msgFlattenState (msgPermuteState X) := fun X ↦ by
    ext i j; rfl
  simp only [msgDepolarizedChannel, QuantumChannel.comp_apply, reindexChannel_apply, h1, h2,
    msgDepolarizedState_def]

/-- `depolarizing2Qubit` and `msgDepolarizedChannel` are compatible visibility channels. -/
theorem compatibleNoiseChannels_depolarizing2Qubit_msg :
    CompatibleNoiseChannels
      (fun η : unitInterval ↦ depolarizing2Qubit η η.2.1 η.2.2)
      msgDepolarizedChannel :=
  Or.inl (isVisibilityChannelExtension_conjugate msgPermEquiv
    isVisibilityChannelExtension_depol2_depol4)

/-- `twoChshDepolarizedChannel` and `msgDepolarizedChannel` are compatible visibility channels. -/
theorem compatibleNoiseChannels_twoChsh_msg :
    CompatibleNoiseChannels twoChshDepolarizedChannel msgDepolarizedChannel := by
  let e : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 := twoChshPermEquiv.symm.trans msgPermEquiv
  refine Or.inl ⟨reindexChannel e, reindexChannel e.symm, reindexChannel_comp_symm e, fun η ↦ ?_⟩
  ext X
  have harg : reindexCStar twoChshPermEquiv.symm (reindexCStar e.symm X) =
      reindexCStar msgPermEquiv.symm X := by
    ext i j
    simp [e]
  have hout : ∀ Y : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ,
      reindexCStar e.symm (reindexCStar msgPermEquiv Y) =
        reindexCStar twoChshPermEquiv Y := fun Y ↦ by
    ext i j
    simp [e]
  simp only [QuantumChannel.comp_apply, reindexChannel_apply, msgDepolarizedChannel,
    twoChshDepolarizedChannel, harg, hout]

/-- Exact noise-tolerance threshold for CHSH: CHSH is `(η, depolarizing2Qubit)`-noise-tolerant
on `eprState` iff `etaStarCHSH < η`. -/
theorem noiseTolerant_chsh_iff (η : unitInterval) :
    NoiseTolerant chshGame chshOptAlice chshOptBob
      (fun r ↦ depolarizing2Qubit r r.2.1 r.2.2) eprState isDensityMatrix_eprState η ↔
      etaStarCHSH < (η : ℝ) := by
  rw [noiseTolerant_def, violatesGame_iff, ← sub_pos, chshGap_eq_sub η.2.1 η.2.2,
    ← chshGap_etaStarCHSH]
  exact strictMonoOn_chshGap.lt_iff_lt ⟨etaStarCHSH_pos.le, etaStarCHSH_lt_one.le⟩ η.2

/-- Exact noise-tolerance threshold for 2-CHSH: 2-CHSH is
`(η, twoChshDepolarizedChannel)`-noise-tolerant on `twoChshRefState` iff `etaStarTwoChsh < η`. -/
theorem noiseTolerant_twoChsh_iff (η : unitInterval) :
    NoiseTolerant twoChshGame twoChshOptAlice twoChshOptBob
      twoChshDepolarizedChannel twoChshRefState isDensityMatrix_twoChshRefState η ↔
      etaStarTwoChsh < (η : ℝ) := by
  rw [noiseTolerant_def, violatesGame_iff, ← sub_pos]
  have hsub : gameScore twoChshGame
      (quantumCorrelation (twoChshDepolarizedChannel η twoChshRefState)
        ((twoChshDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_twoChshRefState)
        twoChshOptAlice twoChshOptBob) -
      classicalBound twoChshGame = twoChshGap (η : ℝ) := by
    have hcorr : quantumCorrelation (twoChshDepolarizedChannel η twoChshRefState)
        ((twoChshDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_twoChshRefState)
        twoChshOptAlice twoChshOptBob =
        quantumCorrelation (twoChshDepolarizedState η η.2.1 η.2.2)
          (isDensityMatrix_twoChshDepolarizedState η.2.1 η.2.2) twoChshOptAlice twoChshOptBob := by
      ext x y a b; simp [twoChshDepolarizedChannel_refState]
    rw [hcorr]
    exact twoChshGap_eq_sub η.2.1 η.2.2
  rw [hsub, ← twoChshGap_etaStarTwoChsh]
  exact strictMonoOn_twoChshGap.lt_iff_lt
    ⟨etaStarTwoChsh_pos.le, etaStarTwoChsh_lt_one.le⟩ η.2

/-- Exact noise-tolerance threshold for MSG: MSG is
`(η, msgDepolarizedChannel)`-noise-tolerant on `msgRefState` iff `etaStarMSG < η`. -/
theorem noiseTolerant_msg_iff (η : unitInterval) :
    NoiseTolerant msgGame msgAlicePOVM4 msgBobPOVM4
      msgDepolarizedChannel msgRefState isDensityMatrix_msgRefState η ↔
      etaStarMSG < (η : ℝ) := by
  rw [noiseTolerant_def, violatesGame_iff, ← sub_pos]
  have hsub : gameScore msgGame (quantumCorrelation (msgDepolarizedChannel η msgRefState)
      ((msgDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_msgRefState)
      msgAlicePOVM4 msgBobPOVM4) - classicalBound msgGame = msgGap (η : ℝ) := by
    have hcorr : quantumCorrelation (msgDepolarizedChannel η msgRefState)
        ((msgDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_msgRefState)
        msgAlicePOVM4 msgBobPOVM4 =
        quantumCorrelation (msgFlattenState (msgDepolarizedState η η.2.1 η.2.2))
          (isDensityMatrix_msgFlattenState (isDensityMatrix_msgDepolarizedState η.2.1 η.2.2))
          msgAlicePOVM4 msgBobPOVM4 := by
      ext x y a b; simp [msgDepolarizedChannel_refState]
    rw [hcorr]
    have hflat : quantumCorrelation (msgFlattenState (msgDepolarizedState η η.2.1 η.2.2))
        (isDensityMatrix_msgFlattenState (isDensityMatrix_msgDepolarizedState η.2.1 η.2.2))
        msgAlicePOVM4 msgBobPOVM4 =
        bipartiteQuantumCorrelation (msgDepolarizedState η η.2.1 η.2.2)
          (isDensityMatrix_msgDepolarizedState η.2.1 η.2.2) msgAlicePOVM msgBobPOVM :=
      (bipartiteQuantumCorrelation_eq_quantumCorrelation
        (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))
        (msgDepolarizedState η η.2.1 η.2.2)
        (isDensityMatrix_msgDepolarizedState η.2.1 η.2.2) msgAlicePOVM msgBobPOVM).symm
    rw [hflat]
    exact msgGap_eq_sub η.2.1 η.2.2
  rw [hsub, ← msgGap_etaStarMSG]
  exact strictMonoOn_msgGap.lt_iff_lt ⟨etaStarMSG_pos.le, etaStarMSG_lt_one.le⟩ η.2

/-- Explicit `CompareNoiseTolerance` evaluation at `η = 88 / 100`: CHSH is strictly more
noise-tolerant than 2-CHSH. -/
theorem compareNoiseTolerance_chsh_twoChsh_088 :
    let η : unitInterval := ⟨88 / 100, by norm_num, by norm_num⟩
    CompareNoiseTolerance
      (classicalBound chshGame) (scoreOperator chshGame chshOptAlice chshOptBob)
      (fun r ↦ depolarizing2Qubit r r.2.1 r.2.2) eprState
      (classicalBound twoChshGame) (scoreOperator twoChshGame twoChshOptAlice twoChshOptBob)
      twoChshDepolarizedChannel twoChshRefState η .gt := by
  intro η
  refine ⟨compatibleNoiseChannels_depolarizing2Qubit_twoChsh, ?_, ?_⟩
  · rw [← noiseTolerant_iff_noiseTolerantOp _ _ _ _ _ isDensityMatrix_eprState η,
      noiseTolerant_chsh_iff]
    change etaStarCHSH < (88 / 100 : ℝ)
    linarith [etaStarCHSH_bounds.2]
  · rw [← noiseTolerant_iff_noiseTolerantOp _ _ _ _ _ isDensityMatrix_twoChshRefState η,
      noiseTolerant_twoChsh_iff]
    change ¬ (etaStarTwoChsh < (88 / 100 : ℝ))
    linarith [etaStarTwoChsh_bounds.1]

/-- Explicit `CompareNoiseTolerance` evaluation at `η = 88 / 100`: CHSH is strictly more
noise-tolerant than MSG. -/
theorem compareNoiseTolerance_chsh_msg_088 :
    let η : unitInterval := ⟨88 / 100, by norm_num, by norm_num⟩
    CompareNoiseTolerance
      (classicalBound chshGame) (scoreOperator chshGame chshOptAlice chshOptBob)
      (fun r ↦ depolarizing2Qubit r r.2.1 r.2.2) eprState
      (classicalBound msgGame) (scoreOperator msgGame msgAlicePOVM4 msgBobPOVM4)
      msgDepolarizedChannel msgRefState η .gt := by
  intro η
  refine ⟨compatibleNoiseChannels_depolarizing2Qubit_msg, ?_, ?_⟩
  · rw [← noiseTolerant_iff_noiseTolerantOp _ _ _ _ _ isDensityMatrix_eprState η,
      noiseTolerant_chsh_iff]
    change etaStarCHSH < (88 / 100 : ℝ)
    linarith [etaStarCHSH_bounds.2]
  · rw [← noiseTolerant_iff_noiseTolerantOp _ _ _ _ _ isDensityMatrix_msgRefState η,
      noiseTolerant_msg_iff]
    change ¬ (etaStarMSG < (88 / 100 : ℝ))
    linarith [etaStarMSG_bounds.1]

/-- Explicit `CompareNoiseTolerance` evaluation at `η = 93 / 100`: 2-CHSH is strictly more
noise-tolerant than MSG. -/
theorem compareNoiseTolerance_twoChsh_msg_093 :
    let η : unitInterval := ⟨93 / 100, by norm_num, by norm_num⟩
    CompareNoiseTolerance
      (classicalBound twoChshGame) (scoreOperator twoChshGame twoChshOptAlice twoChshOptBob)
      twoChshDepolarizedChannel twoChshRefState
      (classicalBound msgGame) (scoreOperator msgGame msgAlicePOVM4 msgBobPOVM4)
      msgDepolarizedChannel msgRefState η .gt := by
  intro η
  refine ⟨compatibleNoiseChannels_twoChsh_msg, ?_, ?_⟩
  · rw [← noiseTolerant_iff_noiseTolerantOp _ _ _ _ _ isDensityMatrix_twoChshRefState η,
      noiseTolerant_twoChsh_iff]
    change etaStarTwoChsh < (93 / 100 : ℝ)
    linarith [etaStarTwoChsh_bounds.2]
  · rw [← noiseTolerant_iff_noiseTolerantOp _ _ _ _ _ isDensityMatrix_msgRefState η,
      noiseTolerant_msg_iff]
    change ¬ (etaStarMSG < (93 / 100 : ℝ))
    linarith [etaStarMSG_bounds.1]

end NoiseToleranceComparison

/-! ### Asymptotic `1 / 2` Limit at `η*` and Repaired Crossing Theorems -/

section AsymptoticCrossings

private lemma floor_le_roundHalfUp {x : ℝ} : ⌊x⌋₊ ≤ roundHalfUp x := by
  rw [roundHalfUp_def]
  exact Nat.floor_mono (by linarith)

private lemma roundHalfUp_le_ceil {x : ℝ} : roundHalfUp x ≤ ⌈x⌉₊ := by
  rw [roundHalfUp_def]
  have hlt : x + 1 / 2 < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil x]
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero _)).2 hlt)

private lemma ici_floor_subset_union {x : ℝ} :
    Set.Ici ⌊x⌋₊ ⊆ Set.Ici (roundHalfUp x) ∪ {⌊x⌋₊} := fun j hj ↦ by
  simp only [Set.mem_union, Set.mem_Ici, Set.mem_singleton_iff] at hj ⊢
  have h1 : roundHalfUp x ≤ ⌈x⌉₊ := roundHalfUp_le_ceil
  have h2 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le_floor_add_one x
  omega

private lemma iic_ceil_inter_ici_roundHalfUp_subset {x : ℝ} :
    Set.Iic ⌈x⌉₊ ∩ Set.Ici (roundHalfUp x) ⊆ {roundHalfUp x, ⌈x⌉₊} := fun j hj ↦ by
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hj ⊢
  have h1 : ⌊x⌋₊ ≤ roundHalfUp x := floor_le_roundHalfUp
  have h2 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le_floor_add_one x
  omega

private lemma binomial_real_singleton_le_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (k : ℕ) :
    Bin(n, p).real {k} ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / Real.sqrt ((n : ℝ) * ((p : ℝ) * (1 - p))) := by
  let q : Fin n → unitInterval := fun _ ↦ p
  have hpb : TauCeti.Probability.poissonBinomialMeasure q = Bin(n, p) := by
    simp [q, Fintype.card_fin]
  have hvar : poissonBinomialVar q = (n : ℝ) * ((p : ℝ) * (1 - p)) := by
    simp [poissonBinomialVar_def, q]
  have hσ : 0 < poissonBinomialStdDev q :=
    (poissonBinomialStdDev_pos_iff q).mpr ⟨⟨0, hn⟩, mul_pos hp0 (sub_pos.mpr hp1)⟩
  have hbound := poissonBinomialMeasure_real_singleton_le_div_stdDev hσ k
  rw [hpb, poissonBinomialStdDev_def, hvar] at hbound
  exact hbound

/-- **Asymptotic convincingness limit at the noise-tolerance threshold**: for any `p ∈ (0, 1)`,
`convincingness n p p` converges to `1 / 2` as `n → ∞`. -/
theorem tendsto_convincingness_self_one_half {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ convincingness n p p) atTop (𝓝 (1 / 2)) := by
  let v : ℝ := (p : ℝ) * (1 - p)
  have hv_pos : 0 < v := mul_pos hp0 (sub_pos.mpr hp1)
  let c : ℝ := Real.sqrt Real.pi / (2 * Real.sqrt 2)
  let b : ℕ → ℝ := fun n ↦ 2 * (c / Real.sqrt ((n : ℝ) * v))
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * v)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hv_pos)
    have hdiv : Tendsto (fun n : ℕ ↦ c / Real.sqrt ((n : ℝ) * v)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    simpa [b] using hdiv.const_mul 2
  have hlow_tend : Tendsto (fun n : ℕ ↦ 1 / 2 - b n) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub hb_tend
  have hhi_tend : Tendsto (fun n : ℕ ↦ 1 / 2 + b n) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add hb_tend
  have hev_lo : ∀ᶠ n : ℕ in atTop, 1 / 2 - b n ≤ convincingness n p p := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    set x : ℝ := (n : ℝ) * (p : ℝ)
    have hkb : 1 / 2 < Bin(n, p).real (Set.Ici ⌊x⌋₊) :=
      ProbabilityTheory.one_half_lt_binomial_real_Ici_floor n p
    have hmono : Bin(n, p).real (Set.Ici ⌊x⌋₊) ≤
        Bin(n, p).real (Set.Ici (roundHalfUp x) ∪ {⌊x⌋₊}) :=
      measureReal_mono ici_floor_subset_union
    have hunion := measureReal_union_le (μ := Bin(n, p)) (Set.Ici (roundHalfUp x)) {⌊x⌋₊}
    have hs1 : Bin(n, p).real {⌊x⌋₊} ≤ c / Real.sqrt ((n : ℝ) * v) :=
      binomial_real_singleton_le_of_mem_Ioo hn hp0 hp1 ⌊x⌋₊
    have hb_ge : c / Real.sqrt ((n : ℝ) * v) ≤ b n := by
      dsimp only [b]; linarith [div_nonneg (by positivity : 0 ≤ c) (Real.sqrt_nonneg ((n : ℝ) * v))]
    rw [convincingness_def]
    linarith
  have hev_hi : ∀ᶠ n : ℕ in atTop, convincingness n p p ≤ 1 / 2 + b n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    set x : ℝ := (n : ℝ) * (p : ℝ)
    set k : ℕ := roundHalfUp x
    have hkb : 1 / 2 < Bin(n, p).real (Set.Iic ⌈x⌉₊) :=
      ProbabilityTheory.one_half_lt_binomial_real_Iic_ceil n p
    have hadd := measureReal_union_add_inter (μ := Bin(n, p)) (s := Set.Iic ⌈x⌉₊)
      (t := Set.Ici k) .of_discrete
    have hunion_le : Bin(n, p).real (Set.Iic ⌈x⌉₊ ∪ Set.Ici k) ≤ 1 := measureReal_le_one
    have hinter_le : Bin(n, p).real (Set.Iic ⌈x⌉₊ ∩ Set.Ici k) ≤
        Bin(n, p).real {k} + Bin(n, p).real {⌈x⌉₊} := by
      calc Bin(n, p).real (Set.Iic ⌈x⌉₊ ∩ Set.Ici k)
          ≤ Bin(n, p).real ({k, ⌈x⌉₊} : Set ℕ) :=
            measureReal_mono iic_ceil_inter_ici_roundHalfUp_subset
        _ = Bin(n, p).real ({k} ∪ {⌈x⌉₊}) := by rfl
        _ ≤ Bin(n, p).real {k} + Bin(n, p).real {⌈x⌉₊} := measureReal_union_le _ _
    have hs1 : Bin(n, p).real {k} ≤ c / Real.sqrt ((n : ℝ) * v) :=
      binomial_real_singleton_le_of_mem_Ioo hn hp0 hp1 k
    have hs2 : Bin(n, p).real {⌈x⌉₊} ≤ c / Real.sqrt ((n : ℝ) * v) :=
      binomial_real_singleton_le_of_mem_Ioo hn hp0 hp1 ⌈x⌉₊
    rw [convincingness_def]
    change Bin(n, p).real (Set.Ici k) ≤ 1 / 2 + b n
    dsimp only [b]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhi_tend hev_lo hev_hi

/-- **Finite-`n` critical-crossing separation**: for a continuous score curve `ωfn`, if
`α < convincingness n ωc (ωfn ηstar)`, `ωfn` stays bounded above by `ωfn ηstar` on `[0, ηstar]`,
and `sigCrossingSet n ωc ωfn α` is nonempty, then `ηstar < sigCrossing n ωc ωfn α`. -/
theorem etaStar_lt_sigCrossing {n : ℕ} {ωc : unitInterval} {ωfn : unitInterval → unitInterval}
    (hcont : Continuous ωfn) {ηstar : unitInterval} {α : ℝ}
    (halpha : α < convincingness n ωc (ωfn ηstar))
    (hle : ∀ η : unitInterval, (η : ℝ) ≤ (ηstar : ℝ) → (ωfn η : ℝ) ≤ (ωfn ηstar : ℝ))
    (hne : (sigCrossingSet n ωc ωfn α).Nonempty) :
    (ηstar : ℝ) < sigCrossing n ωc ωfn α := by
  by_contra hnot
  push Not at hnot
  let ηdag : unitInterval := ⟨sigCrossing n ωc ωfn α, sigCrossing_mem_Icc hne⟩
  have hle_α : convincingness n ωc (ωfn ηdag) ≤ α :=
    convincingness_at_sigCrossing_le hcont hne
  have hanti : convincingness n ωc (ωfn ηstar) ≤ convincingness n ωc (ωfn ηdag) :=
    convincingness_antitone_right n ωc (hle ηdag hnot)
  linarith

/-- **Asymptotic critical-crossing separation**: for any `ωc ∈ (0, 1)`, threshold
`α ∈ (0, 1 / 2)`, and continuous score curve `ωfn` attaining `ωc` at `ηstar`, staying `≤ ωc` on
`[0, ηstar]`, and exceeding `ωc` at some `ηviol ∈ [0, 1]`, for all sufficiently large `n` the
crossing set is nonempty and `ηstar < sigCrossing n ωc ωfn α`. -/
theorem eventually_etaStar_lt_sigCrossing {ωc : unitInterval} (hωc0 : 0 < (ωc : ℝ))
    (hωc1 : (ωc : ℝ) < 1) {ωfn : unitInterval → unitInterval} (hcont : Continuous ωfn)
    {ηstar ηviol : unitInterval} (hstar : ωfn ηstar = ωc)
    (hle : ∀ η : unitInterval, (η : ℝ) ≤ (ηstar : ℝ) → (ωfn η : ℝ) ≤ (ωc : ℝ))
    (hviol : (ωc : ℝ) < (ωfn ηviol : ℝ)) {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (sigCrossingSet n ωc ωfn α).Nonempty ∧ (ηstar : ℝ) < sigCrossing n ωc ωfn α := by
  have htend_half : Tendsto (fun n : ℕ ↦ convincingness n ωc (ωfn ηstar)) atTop (𝓝 (1 / 2)) := by
    simpa [hstar] using tendsto_convincingness_self_one_half hωc0 hωc1
  have htend_zero : Tendsto (fun n : ℕ ↦ convincingness n ωc (ωfn ηviol)) atTop (𝓝 0) :=
    tendsto_convincingness_zero_of_lt hviol
  filter_upwards [htend_half.eventually (lt_mem_nhds hαhalf),
    htend_zero.eventually (gt_mem_nhds hα0)] with n hgt_α hlt_α
  have hne : (sigCrossingSet n ωc ωfn α).Nonempty := ⟨(ηviol : ℝ), ηviol, rfl, hlt_α.le⟩
  refine ⟨hne, etaStar_lt_sigCrossing hcont hgt_α (fun η hη ↦ ?_) hne⟩
  rw [hstar]
  exact hle η hη

/-- Canonical `unitInterval`-valued depolarized CHSH score curve `η ↦ ω_{η, CHSH}`. -/
noncomputable def chshDepolarizedScoreUnit (η : unitInterval) : unitInterval :=
  gameScoreUnit chshGame (quantumCorrelation (depolarizing2Qubit η η.2.1 η.2.2 eprState)
    ((depolarizing2Qubit η η.2.1 η.2.2).map_isDensityMatrix isDensityMatrix_eprState)
    chshOptAlice chshOptBob)

/-- Underlying real formula for `chshDepolarizedScoreUnit η`. -/
@[simp] theorem chshDepolarizedScoreUnit_coe (η : unitInterval) :
    (chshDepolarizedScoreUnit η : ℝ) = (Real.sqrt 2 / 4) * (η : ℝ) ^ 2 + 1 / 2 := by
  simpa [chshDepolarizedScoreUnit, gameScoreUnit_coe] using chsh_depolarized_score η.2.1 η.2.2

/-- `chshDepolarizedScoreUnit` is continuous and strictly monotone on `unitInterval`, and equals
`classicalBoundUnit chshGame` at `etaStarCHSHUnit`. -/
theorem chshDepolarizedScoreUnit_props :
    Continuous chshDepolarizedScoreUnit ∧ StrictMono chshDepolarizedScoreUnit ∧
      chshDepolarizedScoreUnit etaStarCHSHUnit = classicalBoundUnit chshGame := by
  refine ⟨?_, fun η₁ η₂ hη ↦ ?_, Subtype.ext ?_⟩
  · rw [continuous_induced_rng]
    have hcont : Continuous (fun η : unitInterval ↦ (Real.sqrt 2 / 4) * (η : ℝ) ^ 2 + 1 / 2) :=
      by fun_prop
    simpa only [Function.comp_def, chshDepolarizedScoreUnit_coe] using hcont
  · change (chshDepolarizedScoreUnit η₁ : ℝ) < (chshDepolarizedScoreUnit η₂ : ℝ)
    have h := strictMonoOn_chshGap η₁.2 η₂.2 hη
    simp only [chshDepolarizedScoreUnit_coe, chshGap_def] at h ⊢
    linarith
  · rw [chshDepolarizedScoreUnit_coe, classicalBoundUnit_coe, chsh_classicalBound]
    have hgap := chshGap_etaStarCHSH
    rw [chshGap_def] at hgap
    simp only [etaStarCHSHUnit_coe]
    linarith

/-- Canonical `unitInterval`-valued depolarized 2-CHSH score curve `η ↦ ω_{η, 2-CHSH}`. -/
noncomputable def twoChshDepolarizedScoreUnit (η : unitInterval) : unitInterval :=
  gameScoreUnit twoChshGame (quantumCorrelation (twoChshDepolarizedState η η.2.1 η.2.2)
    (isDensityMatrix_twoChshDepolarizedState η.2.1 η.2.2) twoChshOptAlice twoChshOptBob)

/-- Underlying real formula for `twoChshDepolarizedScoreUnit η`. -/
@[simp] theorem twoChshDepolarizedScoreUnit_coe (η : unitInterval) :
    (twoChshDepolarizedScoreUnit η : ℝ) =
      (1 / 8 : ℝ) * (η : ℝ) ^ 4 + (Real.sqrt 2 / 4) * (η : ℝ) ^ 2 + 1 / 4 := by
  simpa [twoChshDepolarizedScoreUnit, gameScoreUnit_coe] using
    twoChsh_depolarized_score_poly η.2.1 η.2.2

/-- `twoChshDepolarizedScoreUnit` is continuous and strictly monotone on `unitInterval`, and equals
`classicalBoundUnit twoChshGame` at `etaStarTwoChshUnit`. -/
theorem twoChshDepolarizedScoreUnit_props :
    Continuous twoChshDepolarizedScoreUnit ∧ StrictMono twoChshDepolarizedScoreUnit ∧
      twoChshDepolarizedScoreUnit etaStarTwoChshUnit = classicalBoundUnit twoChshGame := by
  refine ⟨?_, fun η₁ η₂ hη ↦ ?_, Subtype.ext ?_⟩
  · rw [continuous_induced_rng]
    have hcont : Continuous (fun η : unitInterval ↦
        (1 / 8 : ℝ) * (η : ℝ) ^ 4 + (Real.sqrt 2 / 4) * (η : ℝ) ^ 2 + 1 / 4) := by fun_prop
    simpa only [Function.comp_def, twoChshDepolarizedScoreUnit_coe] using hcont
  · change (twoChshDepolarizedScoreUnit η₁ : ℝ) < (twoChshDepolarizedScoreUnit η₂ : ℝ)
    have h := strictMonoOn_twoChshGap η₁.2 η₂.2 hη
    simp only [twoChshDepolarizedScoreUnit_coe, twoChshGap_def] at h ⊢
    linarith
  · rw [twoChshDepolarizedScoreUnit_coe, classicalBoundUnit_coe, twoChsh_classicalBound]
    have hgap := twoChshGap_etaStarTwoChsh
    rw [twoChshGap_def] at hgap
    simp only [etaStarTwoChshUnit_coe]
    linarith

/-- Canonical `unitInterval`-valued depolarized MSG score curve `η ↦ ω_{η, MSG}`. -/
noncomputable def msgDepolarizedScoreUnit (η : unitInterval) : unitInterval :=
  gameScoreUnit msgGame (bipartiteQuantumCorrelation (msgDepolarizedState η η.2.1 η.2.2)
    (isDensityMatrix_msgDepolarizedState η.2.1 η.2.2) msgAlicePOVM msgBobPOVM)

/-- Underlying real formula for `msgDepolarizedScoreUnit η`. -/
@[simp] theorem msgDepolarizedScoreUnit_coe (η : unitInterval) :
    (msgDepolarizedScoreUnit η : ℝ) =
      (5 / 18 : ℝ) * (η : ℝ) ^ 4 + (2 / 9 : ℝ) * (η : ℝ) ^ 2 + 1 / 2 := by
  simpa [msgDepolarizedScoreUnit, gameScoreUnit_coe] using
    msg_depolarized_score_expanded η.2.1 η.2.2

/-- `msgDepolarizedScoreUnit` is continuous and strictly monotone on `unitInterval`, and equals
`classicalBoundUnit msgGame` at `etaStarMSGUnit`. -/
theorem msgDepolarizedScoreUnit_props :
    Continuous msgDepolarizedScoreUnit ∧ StrictMono msgDepolarizedScoreUnit ∧
      msgDepolarizedScoreUnit etaStarMSGUnit = classicalBoundUnit msgGame := by
  refine ⟨?_, fun η₁ η₂ hη ↦ ?_, Subtype.ext ?_⟩
  · rw [continuous_induced_rng]
    have hcont : Continuous (fun η : unitInterval ↦
        (5 / 18 : ℝ) * (η : ℝ) ^ 4 + (2 / 9 : ℝ) * (η : ℝ) ^ 2 + 1 / 2) := by fun_prop
    simpa only [Function.comp_def, msgDepolarizedScoreUnit_coe] using hcont
  · change (msgDepolarizedScoreUnit η₁ : ℝ) < (msgDepolarizedScoreUnit η₂ : ℝ)
    have h := strictMonoOn_msgGap η₁.2 η₂.2 hη
    simp only [msgDepolarizedScoreUnit_coe, msgGap_def] at h ⊢
    linarith
  · rw [msgDepolarizedScoreUnit_coe, classicalBoundUnit_coe, msg_classicalBound]
    have hgap := msgGap_etaStarMSG
    rw [msgGap_def] at hgap
    simp only [etaStarMSGUnit_coe]
    linarith

/-- **Finite-`n` Lord corollary for CHSH**: for every `1 ≤ k` (`n = 4 * k`), any `α ≤ 1 / 2` with
nonempty crossing set satisfies `etaStarCHSH < sigCrossing (4 * k) ... α`. -/
theorem etaStarCHSH_lt_sigCrossing_mul_four {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : α ≤ 1 / 2)
    (hne : (sigCrossingSet (4 * k) (classicalBoundUnit chshGame)
      chshDepolarizedScoreUnit α).Nonempty) :
    etaStarCHSH <
      sigCrossing (4 * k) (classicalBoundUnit chshGame) chshDepolarizedScoreUnit α := by
  obtain ⟨hcont, hmono, hstar⟩ := chshDepolarizedScoreUnit_props
  have hlord : 1 / 2 < convincingness (4 * k) (classicalBoundUnit chshGame)
      (chshDepolarizedScoreUnit etaStarCHSHUnit) := by
    rw [hstar]
    refine one_half_lt_convincingness_at_eq (m := 3 * k) (by omega) (by omega) ?_
    rw [classicalBoundUnit_coe, chsh_classicalBound]
    push_cast; ring
  exact etaStar_lt_sigCrossing hcont (hα.trans_lt hlord)
    (fun η hη ↦ hmono.monotone hη) hne

/-- **Finite-`n` Lord corollary for 2-CHSH**: for every `1 ≤ k` (`n = 8 * k`), any `α ≤ 1 / 2` with
nonempty crossing set satisfies `etaStarTwoChsh < sigCrossing (8 * k) ... α`. -/
theorem etaStarTwoChsh_lt_sigCrossing_mul_eight {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : α ≤ 1 / 2)
    (hne : (sigCrossingSet (8 * k) (classicalBoundUnit twoChshGame)
      twoChshDepolarizedScoreUnit α).Nonempty) :
    etaStarTwoChsh <
      sigCrossing (8 * k) (classicalBoundUnit twoChshGame) twoChshDepolarizedScoreUnit α := by
  obtain ⟨hcont, hmono, hstar⟩ := twoChshDepolarizedScoreUnit_props
  have hlord : 1 / 2 < convincingness (8 * k) (classicalBoundUnit twoChshGame)
      (twoChshDepolarizedScoreUnit etaStarTwoChshUnit) := by
    rw [hstar]
    refine one_half_lt_convincingness_at_eq (m := 5 * k) (by omega) (by omega) ?_
    rw [classicalBoundUnit_coe, twoChsh_classicalBound]
    push_cast; ring
  exact etaStar_lt_sigCrossing hcont (hα.trans_lt hlord)
    (fun η hη ↦ hmono.monotone hη) hne

/-- **Finite-`n` Lord corollary for MSG**: for every `1 ≤ k` (`n = 18 * k`), any `α ≤ 1 / 2` with
nonempty crossing set satisfies `etaStarMSG < sigCrossing (18 * k) ... α`. -/
theorem etaStarMSG_lt_sigCrossing_mul_eighteen {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : α ≤ 1 / 2)
    (hne : (sigCrossingSet (18 * k) (classicalBoundUnit msgGame)
      msgDepolarizedScoreUnit α).Nonempty) :
    etaStarMSG <
      sigCrossing (18 * k) (classicalBoundUnit msgGame) msgDepolarizedScoreUnit α := by
  obtain ⟨hcont, hmono, hstar⟩ := msgDepolarizedScoreUnit_props
  have hlord : 1 / 2 < convincingness (18 * k) (classicalBoundUnit msgGame)
      (msgDepolarizedScoreUnit etaStarMSGUnit) := by
    rw [hstar]
    refine one_half_lt_convincingness_at_eq (m := 17 * k) (by omega) (by omega) ?_
    rw [classicalBoundUnit_coe, msg_classicalBound]
    push_cast; ring
  exact etaStar_lt_sigCrossing hcont (hα.trans_lt hlord)
    (fun η hη ↦ hmono.monotone hη) hne

/-- Asymptotic `η*_CHSH < η†_CHSH` for all sufficiently large `n` whenever `α ∈ (0, 1 / 2)`. -/
theorem eventually_etaStarCHSH_lt_sigCrossing {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (sigCrossingSet n (classicalBoundUnit chshGame) chshDepolarizedScoreUnit α).Nonempty ∧
        etaStarCHSH < sigCrossing n (classicalBoundUnit chshGame) chshDepolarizedScoreUnit α := by
  obtain ⟨hcont, hmono, hstar⟩ := chshDepolarizedScoreUnit_props
  refine eventually_etaStar_lt_sigCrossing
    (by rw [classicalBoundUnit_coe, chsh_classicalBound]; norm_num)
    (by rw [classicalBoundUnit_coe, chsh_classicalBound]; norm_num)
    hcont hstar (fun η hη ↦ hstar ▸ hmono.monotone hη) (ηviol := 1) ?_ hα0 hαhalf
  rw [classicalBoundUnit_coe, chsh_classicalBound, chshDepolarizedScoreUnit_coe,
    show ((1 : unitInterval) : ℝ) = 1 from rfl]
  nlinarith [sqrt2_bounds.1]

/-- Asymptotic `η*_{2-CHSH} < η†_{2-CHSH}` for all sufficiently large `n` when `α ∈ (0, 1 / 2)`. -/
theorem eventually_etaStarTwoChsh_lt_sigCrossing {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (sigCrossingSet n (classicalBoundUnit twoChshGame)
        twoChshDepolarizedScoreUnit α).Nonempty ∧
        etaStarTwoChsh <
          sigCrossing n (classicalBoundUnit twoChshGame) twoChshDepolarizedScoreUnit α := by
  obtain ⟨hcont, hmono, hstar⟩ := twoChshDepolarizedScoreUnit_props
  refine eventually_etaStar_lt_sigCrossing
    (by rw [classicalBoundUnit_coe, twoChsh_classicalBound]; norm_num)
    (by rw [classicalBoundUnit_coe, twoChsh_classicalBound]; norm_num)
    hcont hstar (fun η hη ↦ hstar ▸ hmono.monotone hη) (ηviol := 1) ?_ hα0 hαhalf
  rw [classicalBoundUnit_coe, twoChsh_classicalBound, twoChshDepolarizedScoreUnit_coe,
    show ((1 : unitInterval) : ℝ) = 1 from rfl]
  nlinarith [sqrt2_bounds.1]

/-- Asymptotic `η*_MSG < η†_MSG` for all sufficiently large `n` whenever `α ∈ (0, 1 / 2)`. -/
theorem eventually_etaStarMSG_lt_sigCrossing {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (sigCrossingSet n (classicalBoundUnit msgGame) msgDepolarizedScoreUnit α).Nonempty ∧
        etaStarMSG < sigCrossing n (classicalBoundUnit msgGame) msgDepolarizedScoreUnit α := by
  obtain ⟨hcont, hmono, hstar⟩ := msgDepolarizedScoreUnit_props
  refine eventually_etaStar_lt_sigCrossing
    (by rw [classicalBoundUnit_coe, msg_classicalBound]; norm_num)
    (by rw [classicalBoundUnit_coe, msg_classicalBound]; norm_num)
    hcont hstar (fun η hη ↦ hstar ▸ hmono.monotone hη) (ηviol := 1) ?_ hα0 hαhalf
  rw [classicalBoundUnit_coe, msg_classicalBound, msgDepolarizedScoreUnit_coe,
    show ((1 : unitInterval) : ℝ) = 1 from rfl]
  norm_num

end AsymptoticCrossings

/-! ### Concrete 4-Axis Game Configurations (`Secs. III.B.4 & IV.A`) -/

section ConcreteGameConfigurations

/-- Optimal 4-axis `GameConfiguration` for `chshGame` on `eprState` with
`(chshOptAlice, chshOptBob)`. -/
@[expose] noncomputable def chshConfig : GameConfiguration (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  game := chshGame
  dA := 2
  dB := 2
  state := eprState
  isDensity := isDensityMatrix_eprState
  aliceMeas := chshOptAlice
  bobMeas := chshOptBob

/-- `chshConfig` attains `quantumBound chshGame = 1 / 2 + Real.sqrt 2 / 4`. -/
theorem chshConfig_score : chshConfig.score = quantumBound chshGame := by
  rw [GameConfiguration.score_def, GameConfiguration.correlation_def, chsh_quantumBound]
  exact chsh_opt_score_epr

/-- Perturbing `chshConfig` by `depolarizing2Qubit η` along Axis II yields score
`chshDepolarizedScoreUnit η`. -/
theorem chshConfig_withChannel_score (η : unitInterval) :
    (chshConfig.withChannel (depolarizing2Qubit η η.2.1 η.2.2)).score =
      (chshDepolarizedScoreUnit η : ℝ) := by
  change gameScore chshGame (quantumCorrelation (depolarizing2Qubit η η.2.1 η.2.2 eprState)
    ((depolarizing2Qubit η η.2.1 η.2.2).map_isDensityMatrix isDensityMatrix_eprState)
    chshOptAlice chshOptBob) = (chshDepolarizedScoreUnit η : ℝ)
  rw [chshDepolarizedScoreUnit_coe]
  exact chsh_depolarized_score η.2.1 η.2.2

/-- Perturbing `chshConfig` by `depolarizing2Qubit η` yields binomial convincingness
`convincingness n (classicalBoundUnit chshGame) (chshDepolarizedScoreUnit η)`. -/
theorem chshConfig_withChannel_convincingness (η : unitInterval) (n : ℕ) :
    (chshConfig.withChannel (depolarizing2Qubit η η.2.1 η.2.2)).convincingness n =
      convincingness n (classicalBoundUnit chshGame) (chshDepolarizedScoreUnit η) := by
  change convincingness n (classicalBoundUnit chshGame)
    (gameScoreUnit chshGame
      (chshConfig.withChannel (depolarizing2Qubit η η.2.1 η.2.2)).correlation) =
    convincingness n (classicalBoundUnit chshGame) (chshDepolarizedScoreUnit η)
  exact congrArg (convincingness n (classicalBoundUnit chshGame))
    (Subtype.ext (chshConfig_withChannel_score η))

/-- Optimal 4-axis `GameConfiguration` for `twoChshGame` on `twoChshRefState` with
`(twoChshOptAlice, twoChshOptBob)`. -/
@[expose] noncomputable def twoChshConfig :
    GameConfiguration (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) where
  game := twoChshGame
  dA := 4
  dB := 4
  state := twoChshRefState
  isDensity := isDensityMatrix_twoChshRefState
  aliceMeas := twoChshOptAlice
  bobMeas := twoChshOptBob

/-- `twoChshConfig` attains `quantumBound twoChshGame = (1 / 2 + Real.sqrt 2 / 4) ^ 2`. -/
theorem twoChshConfig_score : twoChshConfig.score = quantumBound twoChshGame := by
  change gameScore twoChshGame (quantumCorrelation twoChshRefState isDensityMatrix_twoChshRefState
    twoChshOptAlice twoChshOptBob) = quantumBound twoChshGame
  have hcorr : quantumCorrelation twoChshRefState isDensityMatrix_twoChshRefState
      twoChshOptAlice twoChshOptBob =
      quantumCorrelation (reindexCStar toFin4ProdEquiv (permute4Qubit (kron eprState eprState)))
        (isDensityMatrix_reindexCStar toFin4ProdEquiv (isDensityMatrix_permute4Qubit
          (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState)))
        twoChshOptAlice twoChshOptBob := by
    have hs : twoChshRefState =
        reindexCStar toFin4ProdEquiv (permute4Qubit (kron eprState eprState)) := by
      ext i j; rfl
    ext x y a b; simp [hs]
  rw [hcorr, twoChsh_quantumBound]
  exact twoChsh_opt_score_epr

/-- Perturbing `twoChshConfig` by `twoChshDepolarizedChannel η` along Axis II yields score
`twoChshDepolarizedScoreUnit η`. -/
theorem twoChshConfig_withChannel_score (η : unitInterval) :
    (twoChshConfig.withChannel (twoChshDepolarizedChannel η)).score =
      (twoChshDepolarizedScoreUnit η : ℝ) := by
  change gameScore twoChshGame (quantumCorrelation (twoChshDepolarizedChannel η twoChshRefState)
    ((twoChshDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_twoChshRefState)
    twoChshOptAlice twoChshOptBob) = (twoChshDepolarizedScoreUnit η : ℝ)
  have hcorr : quantumCorrelation (twoChshDepolarizedChannel η twoChshRefState)
      ((twoChshDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_twoChshRefState)
      twoChshOptAlice twoChshOptBob =
      quantumCorrelation (twoChshDepolarizedState η η.2.1 η.2.2)
        (isDensityMatrix_twoChshDepolarizedState η.2.1 η.2.2)
        twoChshOptAlice twoChshOptBob := by
    ext x y a b; simp [twoChshDepolarizedChannel_refState]
  rw [hcorr, twoChshDepolarizedScoreUnit_coe]
  exact twoChsh_depolarized_score_poly η.2.1 η.2.2

/-- Perturbing `twoChshConfig` by `twoChshDepolarizedChannel η` yields binomial convincingness
`convincingness n (classicalBoundUnit twoChshGame) (twoChshDepolarizedScoreUnit η)`. -/
theorem twoChshConfig_withChannel_convincingness (η : unitInterval) (n : ℕ) :
    (twoChshConfig.withChannel (twoChshDepolarizedChannel η)).convincingness n =
      convincingness n (classicalBoundUnit twoChshGame) (twoChshDepolarizedScoreUnit η) := by
  change convincingness n (classicalBoundUnit twoChshGame)
    (gameScoreUnit twoChshGame
      (twoChshConfig.withChannel (twoChshDepolarizedChannel η)).correlation) =
    convincingness n (classicalBoundUnit twoChshGame) (twoChshDepolarizedScoreUnit η)
  exact congrArg (convincingness n (classicalBoundUnit twoChshGame))
    (Subtype.ext (twoChshConfig_withChannel_score η))

/-- Optimal 4-axis `GameConfiguration` for `msgGame` on `msgRefState` with
`(msgAlicePOVM4, msgBobPOVM4)`. -/
@[expose] noncomputable def msgConfig : GameConfiguration (Fin 6) (Fin 9) (Fin 3 → Bool) Bool where
  game := msgGame
  dA := 4
  dB := 4
  state := msgRefState
  isDensity := isDensityMatrix_msgRefState
  aliceMeas := msgAlicePOVM4
  bobMeas := msgBobPOVM4

/-- Perturbing `msgConfig` by `msgDepolarizedChannel η` along Axis II yields score
`msgDepolarizedScoreUnit η`. -/
theorem msgConfig_withChannel_score (η : unitInterval) :
    (msgConfig.withChannel (msgDepolarizedChannel η)).score =
      (msgDepolarizedScoreUnit η : ℝ) := by
  change gameScore msgGame (quantumCorrelation (msgDepolarizedChannel η msgRefState)
    ((msgDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_msgRefState)
    msgAlicePOVM4 msgBobPOVM4) = (msgDepolarizedScoreUnit η : ℝ)
  have hcorr : quantumCorrelation (msgDepolarizedChannel η msgRefState)
      ((msgDepolarizedChannel η).map_isDensityMatrix isDensityMatrix_msgRefState)
      msgAlicePOVM4 msgBobPOVM4 =
      quantumCorrelation (msgFlattenState (msgDepolarizedState η η.2.1 η.2.2))
        (isDensityMatrix_msgFlattenState (isDensityMatrix_msgDepolarizedState η.2.1 η.2.2))
        msgAlicePOVM4 msgBobPOVM4 := by
    ext x y a b; simp [msgDepolarizedChannel_refState]
  rw [hcorr, msg_depolarized_score_quantumCorrelation η.2.1 η.2.2, msgDepolarizedScoreUnit_coe]
  ring

/-- `msgConfig` attains `quantumBound msgGame = 1`. -/
theorem msgConfig_score : msgConfig.score = quantumBound msgGame := by
  change gameScore msgGame (quantumCorrelation msgRefState isDensityMatrix_msgRefState
    msgAlicePOVM4 msgBobPOVM4) = quantumBound msgGame
  have hcorr : quantumCorrelation msgRefState isDensityMatrix_msgRefState
      msgAlicePOVM4 msgBobPOVM4 =
      quantumCorrelation (msgFlattenState msgOptState)
        (isDensityMatrix_msgFlattenState isDensityMatrix_msgOptState)
        msgAlicePOVM4 msgBobPOVM4 := by
    have hs : msgRefState = msgFlattenState msgOptState := by
      ext i j
      rw [msgOptState_def]
      rfl
    ext x y a b; simp [hs]
  rw [hcorr, gameScore_msgGame_quantumCorrelation isDensityMatrix_msgOptState,
    ← gameScore_msgGame_bipartiteCorrelation isDensityMatrix_msgOptState, msg_quantumBound,
    ← msgOptCorrelation_def]
  exact gameScore_msgOptCorrelation

/-- Perturbing `msgConfig` by `msgDepolarizedChannel η` yields binomial convincingness
`convincingness n (classicalBoundUnit msgGame) (msgDepolarizedScoreUnit η)`. -/
theorem msgConfig_withChannel_convincingness (η : unitInterval) (n : ℕ) :
    (msgConfig.withChannel (msgDepolarizedChannel η)).convincingness n =
      convincingness n (classicalBoundUnit msgGame) (msgDepolarizedScoreUnit η) := by
  change convincingness n (classicalBoundUnit msgGame)
    (gameScoreUnit msgGame (msgConfig.withChannel (msgDepolarizedChannel η)).correlation) =
    convincingness n (classicalBoundUnit msgGame) (msgDepolarizedScoreUnit η)
  exact congrArg (convincingness n (classicalBoundUnit msgGame))
    (Subtype.ext (msgConfig_withChannel_score η))

end ConcreteGameConfigurations

end Papers.arxiv_2505_13537
