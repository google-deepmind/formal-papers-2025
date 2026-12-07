module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.CanonicalForm
public import Papers.arxiv_2511_07617.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2511_07617.Ordering
import Papers.arxiv_2511_07617.ReducedInvariants
import Papers.arxiv_2511_07617.TensorActions
import Papers.arxiv_2511_07617.TensorInvariants

/-!
# Entanglement Maximizations, Closure-of-W Bounds, and Superposition Families

Formalizes Result (iii) of the paper (maximal values and uniqueness up to local unitary
equivalence for $\tau$ on all normalized states, $\omega$ on the closure of class $\mathrm{W}$,
and $c_{b|ac}, c_{c|ab}$ on the closure of class $a|bc$), further bounds in the closure of
class $\mathrm{W}$ (simultaneous concurrence, average concurrence, and $\omega$ under
$c_{b|ac} = 1$), and the explicit superposition families of Figures 2 and 4.

## Main declarations

- GHZ maximization: `threeTangle_le_one_of_isNormalizedState`,
  `wMeasure_le_one_of_isNormalizedState`, `concurrence_le_one_of_isNormalizedState`,
  `threeTangle_eq_one_iff_luEquiv_psiGHZ`, `measures_eq_one_of_luEquiv_psiGHZ`,
  `max_threeTangle_is_psiGHZ`
- W maximization: `psiCStar`, `psiCStar_def`, `psiCStar_luEquiv_psiW`,
  `wMeasure_le_max_of_threeTangle_eq_zero`, `wMeasure_eq_max_of_threeTangle_eq_zero_iff`,
  `max_wMeasure_on_closure_W`
- Biseparable maximization: `max_concurrence_on_closure_bisep`,
  `concurrence_eq_one_on_closure_bisep_iff`,
  `concurrence_eq_one_of_ne_on_closure_bisep_iff`
- Closure-of-W equal-concurrence discrepancy, repair, and bounds:
  `not_canonical_equal_concurrences_iff_eta_eq`, `canonical_equal_concurrences_iff`,
  `canonical_equal_concurrences_of_pos_iff`, `simultaneous_concurrence_le_of_threeTangle_eq_zero`,
  `not_all_concurrence_eq_one_of_threeTangle_eq_zero`, `simultaneous_concurrence_eq_max_iff`,
  `avgConcurrence_le_of_threeTangle_eq_zero`, `avgConcurrence_eq_max_of_threeTangle_eq_zero_iff`,
  `wMeasure_le_of_threeTangle_eq_zero_and_concurrence_eq_one`,
  `exists_max_wMeasure_of_concurrence_eq_one`
- Superposition families: `superposGHZW`, `superposGHZW_def`, `isNormalizedState_superposGHZW`,
  `superposGHZW_at_one`, `superposGHZW_at_neg_one`, `superposGHZW_at_zero`,
  `superposGHZW_at_sqrt_two_fifths`, `superposGHZW_threeTangle_zero_point`,
  `psiBisepPrime`, `psiBisepPrime_zero_def`, `psiBisepPrime_one_def`, `psiBisepPrime_two_def`,
  `superposWBisep`, `superposWBisep_def`, `psiBisepPrime_luEquiv_psiBisep`,
  `isNormalizedState_superposWBisep`, `threeTangle_superposWBisep`

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`), Section 3
(lines 577--603, 785--827) and Appendix A.3 (lines 1155--1235), proved under standard Lean axioms.

## Formalization notes

Source discrepancy (`3qbW.tex:1222`): states that for normalized Acín canonical states with
$\eta_4 = 0$, the three squared concurrences coincide if and only if
$\eta_0 = \eta_2 = \eta_3 \le 1/3$, overlooking boundary zeros where at least two of
$\{\eta_0, \eta_2, \eta_3\}$ vanish (e.g. $\eta = (1, 0, 0, 0, 0)$). Refuted by
`not_canonical_equal_concurrences_iff_eta_eq` and repaired by `canonical_equal_concurrences_iff`
and `canonical_equal_concurrences_of_pos_iff`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2511_07617

/-! ### 1. Private Helpers for Canonical States, Permutations, and AM–GM -/

private lemma fin3_cases_max (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private def pauliXUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(0 : ℂ), 1], ![1, 0]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma coe_pauliXUnitary :
    (pauliXUnitary : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] :=
  rfl

private lemma acinCanonical_eq_of_vals {η : Fin 5 → ℝ} {θ a b c d e : ℝ}
    (h0 : η 0 = a) (h1 : η 1 = b) (h2 : η 2 = c) (h3 : η 3 = d) (h4 : η 4 = e) :
    acinCanonical η θ = acinCanonical ![a, b, c, d, e] θ := by
  have hvec : η = ![a, b, c, d, e] := by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
  rw [hvec]

private lemma acinCanonical_eta1_zero_theta (a c d e θ : ℝ) :
    acinCanonical ![a, 0, c, d, e] θ = acinCanonical ![a, 0, c, d, e] 0 := by
  simp [acinCanonical_def]

private lemma permAction_localAction_max (π : Equiv.Perm (Fin 3))
    (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    permAction π (localAction A ψ) = localAction (fun a ↦ A (π⁻¹ a)) (permAction π ψ) := by
  refine PiLp.ext fun σ ↦ ?_
  rw [permAction_apply, localAction_apply, localAction_apply]
  let e : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) :=
    ⟨(· ∘ ⇑π), (· ∘ ⇑π⁻¹), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg₂ (· * ·) ?_ (by rw [permAction_apply]; rfl)
  rw [← Equiv.prod_comp π (fun c ↦ A (π⁻¹ c) (σ c) (τ c))]
  exact Finset.prod_congr rfl fun a _ ↦ by simp [e]

private lemma luEquiv_permAction_iff (π : Equiv.Perm (Fin 3)) (ψ φ : ThreeQubitVec) :
    LUEquiv (permAction π ψ) (permAction π φ) ↔ LUEquiv ψ φ := by
  have fwd : ∀ (σ : Equiv.Perm (Fin 3)) {χ₁ χ₂ : ThreeQubitVec},
      LUEquiv χ₁ χ₂ → LUEquiv (permAction σ χ₁) (permAction σ χ₂) := by
    intro σ χ₁ χ₂ h
    obtain ⟨U, rfl⟩ := (lUEquiv_iff χ₁ χ₂).mp h
    exact (lUEquiv_iff _ _).mpr ⟨fun a ↦ U (σ⁻¹ a),
      permAction_localAction_max σ (fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)) χ₂⟩
  refine ⟨fun h ↦ ?_, fwd π⟩
  have h' := fwd π⁻¹ h
  rwa [← permAction_mul, ← permAction_mul, inv_mul_cancel, permAction_id, permAction_id] at h'

private lemma isNormalizedState_permAction_iff (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    QuantumInformation.IsNormalizedState (permAction π ψ) ↔
      QuantumInformation.IsNormalizedState ψ := by
  simp only [QuantumInformation.isNormalizedState_iff, norm_permAction]

private lemma psiGHZ_eq_acinCanonical (θ : ℝ) :
    psiGHZ = acinCanonical ![1 / 2, 0, 0, 0, 1 / 2] θ := by
  refine PiLp.ext fun σ ↦ ?_
  rw [idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiGHZ_def, acinCanonical_apply, funext_iff, Fin.forall_fin_succ]

private lemma psiGHZ_weights_nonneg :
    ∀ i : Fin 5, 0 ≤ (![1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma isNormalizedState_psiGHZ_aux : QuantumInformation.IsNormalizedState psiGHZ := by
  rw [psiGHZ_eq_acinCanonical 0]
  refine isNormalizedState_acinCanonical psiGHZ_weights_nonneg ?_ 0
  simp [Fin.sum_univ_five]; norm_num

private lemma threeTangle_psiGHZ_aux : threeTangle psiGHZ = 1 := by
  rw [psiGHZ_eq_acinCanonical 0, threeTangle_acinCanonical psiGHZ_weights_nonneg 0]
  norm_num

private lemma wMeasure_psiGHZ_aux : wMeasure psiGHZ = 1 := by
  have hsq : wMeasure psiGHZ ^ 2 = 1 ^ 2 := by
    rw [psiGHZ_eq_acinCanonical 0, wMeasure_sq_acinCanonical psiGHZ_weights_nonneg 0,
      norm_sq_acinCanonical psiGHZ_weights_nonneg 0]
    simp [Fin.sum_univ_five]; norm_num
  exact (sq_eq_sq₀ (wMeasure_nonneg _) zero_le_one).mp hsq

private lemma concurrence_psiGHZ_aux (a : Fin 3) : concurrence a psiGHZ = 1 := by
  have hsq : concurrence a psiGHZ ^ 2 = 1 ^ 2 := by
    rw [psiGHZ_eq_acinCanonical 0]
    rcases fin3_cases_max a with rfl | rfl | rfl
    · rw [concurrence_zero_sq_acinCanonical psiGHZ_weights_nonneg 0]; norm_num
    · rw [concurrence_one_sq_acinCanonical psiGHZ_weights_nonneg 0, acinDelta_def]; norm_num
    · rw [concurrence_two_sq_acinCanonical psiGHZ_weights_nonneg 0, acinDelta_def]; norm_num
  exact (sq_eq_sq₀ (concurrence_nonneg a _) zero_le_one).mp hsq

private lemma acinDelta_of_eta4_eq_zero {η : Fin 5 → ℝ} (h4 : η 4 = 0) (θ : ℝ) :
    acinDelta η θ = -((Real.sqrt (η 2 * η 3) : ℝ) : ℂ) := by
  simp [acinDelta_def, h4]

private lemma concurrence_sq_acinCanonical_of_eta4_eq_zero {η : Fin 5 → ℝ}
    (hη : ∀ i, 0 ≤ η i) (h4 : η 4 = 0) (θ : ℝ) :
    concurrence 0 (acinCanonical η θ) ^ 2 = 4 * η 0 * (η 2 + η 3) ∧
      concurrence 1 (acinCanonical η θ) ^ 2 = 4 * η 3 * (η 0 + η 2) ∧
      concurrence 2 (acinCanonical η θ) ^ 2 = 4 * η 2 * (η 0 + η 3) := by
  have hd : ‖acinDelta η θ‖ ^ 2 = η 2 * η 3 := by
    rw [acinDelta_of_eta4_eq_zero h4 θ, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg (hη 2) (hη 3))]
  refine ⟨?_, ?_, ?_⟩
  · rw [concurrence_zero_sq_acinCanonical hη θ, h4, add_zero]
  · rw [concurrence_one_sq_acinCanonical hη θ, h4, add_zero, hd]; ring
  · rw [concurrence_two_sq_acinCanonical hη θ, h4, add_zero, hd]; ring

private lemma wMeasure_sq_acinCanonical_of_eta4_eq_zero {η : Fin 5 → ℝ}
    (hη : ∀ i, 0 ≤ η i) (h4 : η 4 = 0) (θ : ℝ) :
    wMeasure (acinCanonical η θ) ^ 2 = 16 * η 0 * η 2 * η 3 := by
  rw [wMeasure_sq_acinCanonical hη θ, h4, acinDelta_of_eta4_eq_zero h4 θ]
  simp only [mul_zero, zero_mul, zero_sub, Complex.neg_re, Complex.ofReal_re, mul_neg, neg_neg]
  rw [mul_assoc (16 * η 0), Real.mul_self_sqrt (mul_nonneg (hη 2) (hη 3))]
  ring

private lemma exists_acinCanonical_of_threeTangle_eq_zero {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0) :
    ∃ (η : Fin 5 → ℝ) (θ : ℝ),
      (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 ∧ (η 0 = 0 ∨ η 4 = 0) ∧
        LUEquiv ψ (acinCanonical η θ) := by
  obtain ⟨η, θ, hη, _, _, hsum, hlu⟩ := exists_lu_acinCanonical_of_isNormalizedState hψ
  have htau_c : 4 * η 0 * η 4 = 0 := by
    rw [← threeTangle_acinCanonical hη θ, ← threeTangle_lu_invariant hlu, htau]
  have h0_or_4 : η 0 = 0 ∨ η 4 = 0 := by
    rcases mul_eq_zero.mp htau_c with h01 | h4
    · exact Or.inl ((mul_eq_zero.mp h01).resolve_left (by norm_num))
    · exact Or.inr h4
  exact ⟨η, θ, hη, hsum, h0_or_4, hlu⟩

private lemma three_var_am_gm_and_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 ∧ (27 * a * b * c = (a + b + c) ^ 3 → a = b ∧ b = c) := by
  let m := (a + b + c) / 3
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * c * m ≤ (c + m) ^ 2 := by nlinarith [sq_nonneg (c - m)]
  have h12 : 16 * a * b * c * m ≤ ((a + b) * (c + m)) ^ 2 := by
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have h3 : 4 * (a + b) * (c + m) ≤ 16 * m ^ 2 := by
    have hs : a + b + (c + m) = 4 * m := by dsimp [m]; ring
    nlinarith [sq_nonneg ((a + b) - (c + m))]
  have h3sq : ((a + b) * (c + m)) ^ 2 ≤ 16 * m ^ 4 := by
    have hmul := pow_le_pow_left₀ (by positivity) h3 2
    linarith
  have h4 : a * b * c * m ≤ m ^ 4 := by linarith
  have hcube : (a + b + c) ^ 3 = 27 * m ^ 3 := by dsimp [m]; ring
  have hineq : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
    by_cases hm0 : m = 0
    · have ha0 : a = 0 := by dsimp [m] at hm0; linarith
      have hb0 : b = 0 := by dsimp [m] at hm0; linarith
      have hc0 : c = 0 := by dsimp [m] at hm0; linarith
      rw [ha0, hb0, hc0]; norm_num
    · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      have habc : a * b * c ≤ m ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : a * b * c * m ≤ m ^ 3 * m)
          (inv_nonneg.mpr hmpos.le), mul_inv_cancel₀ hm0]
      linarith
  refine ⟨hineq, fun heq ↦ ?_⟩
  by_cases hm0 : m = 0
  · have ha0 : a = 0 := by dsimp [m] at hm0; linarith
    have hb0 : b = 0 := by dsimp [m] at hm0; linarith
    have hc0 : c = 0 := by dsimp [m] at hm0; linarith
    exact ⟨ha0.trans hb0.symm, hb0.trans hc0.symm⟩
  · have habcm : a * b * c * m = m ^ 4 := by
      calc a * b * c * m = (27 * a * b * c) * m / 27 := by ring
        _ = (27 * m ^ 3) * m / 27 := by rw [heq, hcube]
        _ = m ^ 4 := by ring
    have h3eq : 4 * (a + b) * (c + m) = 16 * m ^ 2 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
    have hab_cm : a + b = c + m := by
      have hs : a + b + (c + m) = 4 * m := by dsimp [m]; ring
      nlinarith [sq_nonneg ((a + b) - (c + m))]
    have h1eq : 4 * a * b = (a + b) ^ 2 := by
      by_cases hc0 : c = 0
      · exfalso
        exact hm0 (eq_zero_of_pow_eq_zero (by rw [hc0] at habcm; linarith : m ^ 4 = 0))
      · have hpos : 0 < 4 * c * m := by positivity
        by_contra hne
        have hmul := mul_lt_mul (lt_of_le_of_ne h1 hne) h2 hpos (by positivity)
        linarith
    have hab : a = b := by nlinarith [sq_nonneg (a - b)]
    have hbc : b = c := by linarith [show a + b + (c + m) = 4 * m by dsimp [m]; ring]
    exact ⟨hab, hbc⟩

/-! ### 2. Result (iii): GHZ Maximization -/

/-- Every normalized three-qubit state vector satisfies $\tau(\psi) \le 1$. -/
theorem threeTangle_le_one_of_isNormalizedState {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    threeTangle ψ ≤ 1 := by
  obtain ⟨_, h1, h2, h3⟩ := entanglement_ordering_normalized 0 hψ
  exact h1.trans (h2.trans h3)

/-- Every normalized three-qubit state vector satisfies $\omega(\psi) \le 1$. -/
theorem wMeasure_le_one_of_isNormalizedState {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    wMeasure ψ ≤ 1 := by
  obtain ⟨_, _, h2, h3⟩ := entanglement_ordering_normalized 0 hψ
  exact h2.trans h3

/-- Every normalized three-qubit state vector satisfies $c_{a|bc}(\psi) \le 1$. -/
theorem concurrence_le_one_of_isNormalizedState (a : Fin 3) {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    concurrence a ψ ≤ 1 :=
  (entanglement_ordering_normalized a hψ).2.2.2

/-- Every state on the $\mathrm{LU}$-orbit of $|\psi_{\mathrm{GHZ}}\rangle$ has
$\tau(\psi) = \omega(\psi) = c_{a|bc}(\psi) = 1$. -/
theorem measures_eq_one_of_luEquiv_psiGHZ {ψ : ThreeQubitVec} (h : LUEquiv ψ psiGHZ) :
    threeTangle ψ = 1 ∧ wMeasure ψ = 1 ∧ ∀ a : Fin 3, concurrence a ψ = 1 := by
  refine ⟨?_, ?_, fun a ↦ ?_⟩
  · rw [threeTangle_lu_invariant h, threeTangle_psiGHZ_aux]
  · rw [wMeasure_lu_invariant h, wMeasure_psiGHZ_aux]
  · rw [concurrence_lu_invariant a h, concurrence_psiGHZ_aux a]

/-- Among normalized three-qubit state vectors, $\tau(\psi) = 1$ holds if and only if
$\psi$ is $\mathrm{LU}$-equivalent to $|\psi_{\mathrm{GHZ}}\rangle$. -/
theorem threeTangle_eq_one_iff_luEquiv_psiGHZ {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    threeTangle ψ = 1 ↔ LUEquiv ψ psiGHZ := by
  constructor
  · intro htau
    obtain ⟨η, θ, hη, _, _, hsum, hlu⟩ := exists_lu_acinCanonical_of_isNormalizedState hψ
    have htau_c : 4 * η 0 * η 4 = 1 := by
      rw [← threeTangle_acinCanonical hη θ, ← threeTangle_lu_invariant hlu, htau]
    rw [Fin.sum_univ_five] at hsum
    have h04_le : η 0 + η 4 ≤ 1 := by linarith [hη 1, hη 2, hη 3]
    have h04_eq : η 0 = η 4 := by nlinarith [sq_nonneg (η 0 - η 4), hη 0, hη 4]
    have h0_eq : η 0 = 1 / 2 := by nlinarith [hη 0]
    have h4_eq : η 4 = 1 / 2 := by linarith
    have h1_eq : η 1 = 0 := by linarith [hη 1, hη 2, hη 3]
    have h2_eq : η 2 = 0 := by linarith [hη 1, hη 2, hη 3]
    have h3_eq : η 3 = 0 := by linarith [hη 1, hη 2, hη 3]
    rw [acinCanonical_eq_of_vals h0_eq h1_eq h2_eq h3_eq h4_eq,
      ← psiGHZ_eq_acinCanonical θ] at hlu
    exact hlu
  · intro hlu
    exact (measures_eq_one_of_luEquiv_psiGHZ hlu).1

/-- Result (iii) GHZ maximization: $|\psi_{\mathrm{GHZ}}\rangle$ is normalized, achieves
$\tau = \omega = c_{a|bc} = 1$, and maximizes $\tau$ over all normalized state vectors. -/
theorem max_threeTangle_is_psiGHZ :
    QuantumInformation.IsNormalizedState psiGHZ ∧
      threeTangle psiGHZ = 1 ∧
      wMeasure psiGHZ = 1 ∧
      (∀ a : Fin 3, concurrence a psiGHZ = 1) ∧
      (∀ ψ : ThreeQubitVec, QuantumInformation.IsNormalizedState ψ →
        threeTangle ψ ≤ threeTangle psiGHZ) :=
  ⟨isNormalizedState_psiGHZ_aux, threeTangle_psiGHZ_aux, wMeasure_psiGHZ_aux,
    concurrence_psiGHZ_aux, fun _ hψ ↦
      (threeTangle_le_one_of_isNormalizedState hψ).trans_eq threeTangle_psiGHZ_aux.symm⟩

/-! ### 3. Result (iii): W Maximization -/

/-- The Acín canonical representative
$|\psi_{\mathrm{C}*}\rangle = (|000\rangle + |101\rangle + |110\rangle)/\sqrt{3}$
of the $\mathrm{W}$ orbit. -/
def psiCStar : ThreeQubitVec :=
  acinCanonical ![1 / 3, 0, 1 / 3, 1 / 3, 0] 0

/-- Definitional unfolding of `psiCStar`. -/
lemma psiCStar_def : psiCStar = acinCanonical ![1 / 3, 0, 1 / 3, 1 / 3, 0] 0 := by
  rfl

/-- $|\psi_{\mathrm{C}*}\rangle$ is $\mathrm{LU}$-equivalent to $|\psi_{\mathrm{W}}\rangle$
via Pauli-$X$ on qubit $0$. -/
theorem psiCStar_luEquiv_psiW : LUEquiv psiCStar psiW := by
  let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ := ![pauliXUnitary, 1, 1]
  refine (lUEquiv_iff psiCStar psiW).mpr ⟨U, ?_⟩
  refine PiLp.ext fun σ ↦ ?_
  rw [idx₃_eta σ, localAction_idx₃]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiCStar_def, acinCanonical_apply, psiW_def, ket₃_apply, U, coe_pauliXUnitary,
      Fin.sum_univ_two, funext_iff, Fin.forall_fin_succ]

private lemma psiCStar_weights_nonneg :
    ∀ i : Fin 5, 0 ≤ (![1 / 3, 0, 1 / 3, 1 / 3, 0] : Fin 5 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma isNormalizedState_psiCStar : QuantumInformation.IsNormalizedState psiCStar := by
  rw [psiCStar_def]
  refine isNormalizedState_acinCanonical psiCStar_weights_nonneg ?_ 0
  simp [Fin.sum_univ_five]; norm_num

private lemma threeTangle_psiCStar : threeTangle psiCStar = 0 := by
  rw [psiCStar_def, threeTangle_acinCanonical psiCStar_weights_nonneg 0]
  norm_num

private lemma wMeasure_psiCStar_sq : wMeasure psiCStar ^ 2 = 16 / 27 := by
  rw [psiCStar_def, wMeasure_sq_acinCanonical_of_eta4_eq_zero psiCStar_weights_nonneg rfl 0]
  norm_num

private lemma wMeasure_psiCStar_eq_sqrt : wMeasure psiCStar = Real.sqrt (16 / 27) := by
  rw [← Real.sqrt_sq (wMeasure_nonneg psiCStar), wMeasure_psiCStar_sq]

private lemma wMeasure_psiCStar_eq_div : wMeasure psiCStar = 4 / (3 * Real.sqrt 3) := by
  have hsq : (4 / (3 * Real.sqrt 3)) ^ 2 = 16 / 27 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (sq_eq_sq₀ (wMeasure_nonneg psiCStar) (by positivity)).mp
    (wMeasure_psiCStar_sq.trans hsq.symm)

private lemma concurrence_psiCStar (a : Fin 3) : concurrence a psiCStar = Real.sqrt (8 / 9) := by
  have hc := concurrence_sq_acinCanonical_of_eta4_eq_zero psiCStar_weights_nonneg rfl 0
  have hsq : concurrence a psiCStar ^ 2 = 8 / 9 := by
    rw [psiCStar_def]
    rcases fin3_cases_max a with rfl | rfl | rfl
    · rw [hc.1]; norm_num
    · rw [hc.2.1]; norm_num
    · rw [hc.2.2]; norm_num
  rw [← Real.sqrt_sq (concurrence_nonneg a psiCStar), hsq]

private lemma isNormalizedState_psiW_aux : QuantumInformation.IsNormalizedState psiW := by
  rw [QuantumInformation.isNormalizedState_iff, ← lUEquiv_norm_eq psiCStar_luEquiv_psiW]
  exact (QuantumInformation.isNormalizedState_iff psiCStar).mp isNormalizedState_psiCStar

private lemma threeTangle_psiW_aux : threeTangle psiW = 0 := by
  rw [← threeTangle_lu_invariant psiCStar_luEquiv_psiW, threeTangle_psiCStar]

private lemma wMeasure_psiW_eq_div : wMeasure psiW = 4 / (3 * Real.sqrt 3) := by
  rw [← wMeasure_lu_invariant psiCStar_luEquiv_psiW, wMeasure_psiCStar_eq_div]

private lemma wMeasure_psiW_eq_sqrt : wMeasure psiW = Real.sqrt (16 / 27) := by
  rw [← wMeasure_lu_invariant psiCStar_luEquiv_psiW, wMeasure_psiCStar_eq_sqrt]

private lemma concurrence_psiW_aux (a : Fin 3) : concurrence a psiW = Real.sqrt (8 / 9) := by
  rw [← concurrence_lu_invariant a psiCStar_luEquiv_psiW, concurrence_psiCStar a]

/-- Every normalized non-GHZ state vector ($\tau(\psi) = 0$) satisfies
$\omega(\psi) \le 4 / (3\sqrt{3})$. -/
theorem wMeasure_le_max_of_threeTangle_eq_zero {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0) :
    wMeasure ψ ≤ 4 / (3 * Real.sqrt 3) := by
  obtain ⟨η, θ, hη, hsum, h0_or_4, hlu⟩ := exists_acinCanonical_of_threeTangle_eq_zero hψ htau
  rw [wMeasure_lu_invariant hlu]
  rcases h0_or_4 with h0 | h4
  · have hw0 : wMeasure (acinCanonical η θ) ^ 2 = 0 := by
      rw [wMeasure_sq_acinCanonical hη θ, h0]; ring
    rw [sq_eq_zero_iff.mp hw0]; positivity
  · have hwsq := wMeasure_sq_acinCanonical_of_eta4_eq_zero hη h4 θ
    obtain ⟨hamgm, _⟩ := three_var_am_gm_and_eq (hη 0) (hη 2) (hη 3)
    rw [Fin.sum_univ_five] at hsum
    have hcube_le : (η 0 + η 2 + η 3) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by linarith [hη 0, hη 2, hη 3])
        (by linarith [hη 1, hη 4] : η 0 + η 2 + η 3 ≤ 1) 3
    have hsq_le : wMeasure (acinCanonical η θ) ^ 2 ≤ (4 / (3 * Real.sqrt 3)) ^ 2 := by
      have hrhs : (4 / (3 * Real.sqrt 3)) ^ 2 = 16 / 27 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)

/-- Among normalized non-GHZ state vectors ($\tau(\psi) = 0$), $\omega(\psi) = 4 / (3\sqrt{3})$
holds if and only if $\psi$ is $\mathrm{LU}$-equivalent to $|\psi_{\mathrm{W}}\rangle$. -/
theorem wMeasure_eq_max_of_threeTangle_eq_zero_iff {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0) :
    wMeasure ψ = 4 / (3 * Real.sqrt 3) ↔ LUEquiv ψ psiW := by
  constructor
  · intro hw
    obtain ⟨η, θ, hη, hsum, h0_or_4, hlu⟩ := exists_acinCanonical_of_threeTangle_eq_zero hψ htau
    have hwsq_c : wMeasure (acinCanonical η θ) ^ 2 = 16 / 27 := by
      rw [← wMeasure_lu_invariant hlu, hw, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rcases h0_or_4 with h0 | h4
    · exfalso
      have hw0 : wMeasure (acinCanonical η θ) ^ 2 = 0 := by
        rw [wMeasure_sq_acinCanonical hη θ, h0]; ring
      linarith
    · have hprod : 27 * η 0 * η 2 * η 3 = 1 := by
        linarith [wMeasure_sq_acinCanonical_of_eta4_eq_zero hη h4 θ]
      obtain ⟨hamgm, heq_fn⟩ := three_var_am_gm_and_eq (hη 0) (hη 2) (hη 3)
      rw [Fin.sum_univ_five] at hsum
      have hcube_le : (η 0 + η 2 + η 3) ^ 3 ≤ 1 := by
        simpa using pow_le_pow_left₀ (by linarith [hη 0, hη 2, hη 3])
          (by linarith [hη 1, hη 4] : η 0 + η 2 + η 3 ≤ 1) 3
      have hcube_eq : (η 0 + η 2 + η 3) ^ 3 = 1 := le_antisymm hcube_le (by linarith)
      obtain ⟨h02, h23⟩ := heq_fn (by linarith)
      have hs_nn : 0 ≤ η 0 + η 2 + η 3 := by linarith [hη 0, hη 2, hη 3]
      have hs_pos : 0 < (η 0 + η 2 + η 3) ^ 2 + (η 0 + η 2 + η 3) + 1 := by positivity
      have hs_sub : (η 0 + η 2 + η 3 - 1) *
          ((η 0 + η 2 + η 3) ^ 2 + (η 0 + η 2 + η 3) + 1) = 0 := by
        linear_combination hcube_eq
      have hs_eq : η 0 + η 2 + η 3 = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hs_sub).resolve_right hs_pos.ne')
      have h0_eq : η 0 = 1 / 3 := by linarith
      have h2_eq : η 2 = 1 / 3 := by linarith
      have h3_eq : η 3 = 1 / 3 := by linarith
      have h1_eq : η 1 = 0 := by linarith
      rw [acinCanonical_eq_of_vals h0_eq h1_eq h2_eq h3_eq h4,
        acinCanonical_eta1_zero_theta, ← psiCStar_def] at hlu
      exact lUEquiv_equivalence.trans hlu psiCStar_luEquiv_psiW
  · intro hlu
    rw [wMeasure_lu_invariant hlu, wMeasure_psiW_eq_div]

/-- Result (iii) W maximization: $|\psi_{\mathrm{W}}\rangle$ is normalized, satisfies
$\tau = 0$, $\omega = 4/(3\sqrt{3}) = \sqrt{16/27} < c_{a|bc} = \sqrt{8/9} < 1$, and maximizes
$\omega$ among all normalized non-GHZ state vectors. -/
theorem max_wMeasure_on_closure_W :
    QuantumInformation.IsNormalizedState psiW ∧
      threeTangle psiW = 0 ∧
      wMeasure psiW = 4 / (3 * Real.sqrt 3) ∧
      wMeasure psiW = Real.sqrt (16 / 27) ∧
      (∀ a : Fin 3, concurrence a psiW = Real.sqrt (8 / 9)) ∧
      wMeasure psiW < concurrence 0 psiW ∧
      concurrence 0 psiW < 1 ∧
      (∀ ψ : ThreeQubitVec, QuantumInformation.IsNormalizedState ψ →
        threeTangle ψ = 0 → wMeasure ψ ≤ wMeasure psiW) := by
  have hlt1 : wMeasure psiW < concurrence 0 psiW := by
    rw [wMeasure_psiW_eq_sqrt, concurrence_psiW_aux 0]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : concurrence 0 psiW < 1 := by
    rw [concurrence_psiW_aux 0, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨isNormalizedState_psiW_aux, threeTangle_psiW_aux, wMeasure_psiW_eq_div,
    wMeasure_psiW_eq_sqrt, concurrence_psiW_aux, hlt1, hlt2, fun _ hψ htau ↦
      (wMeasure_le_max_of_threeTangle_eq_zero hψ htau).trans_eq wMeasure_psiW_eq_div.symm⟩

/-! ### 4. Result (iii): Biseparable Maximization -/

private lemma psiBisep_two_eq_acinCanonical (θ : ℝ) :
    psiBisep 2 = acinCanonical ![1 / 2, 0, 0, 1 / 2, 0] θ := by
  refine PiLp.ext fun σ ↦ ?_
  rw [idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiBisep_two_def, acinCanonical_apply, funext_iff, Fin.forall_fin_succ]

private lemma permAction_swap_two_psiBisep (a : Fin 3) :
    permAction (Equiv.swap a 2) (psiBisep a) = psiBisep 2 := by
  have h021 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
  have h120 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
  refine PiLp.ext fun σ ↦ ?_
  rw [permAction_apply, idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiBisep_zero_def, psiBisep_one_def, psiBisep_two_def, ket₃_apply, h021, h120,
      funext_iff, Fin.forall_fin_succ]

private lemma psiBisep_weights_nonneg :
    ∀ i : Fin 5, 0 ≤ (![1 / 2, 0, 0, 1 / 2, 0] : Fin 5 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma isNormalizedState_psiBisep_aux (a : Fin 3) :
    QuantumInformation.IsNormalizedState (psiBisep a) := by
  rw [← isNormalizedState_permAction_iff (Equiv.swap a 2), permAction_swap_two_psiBisep a,
    psiBisep_two_eq_acinCanonical 0]
  refine isNormalizedState_acinCanonical psiBisep_weights_nonneg ?_ 0
  simp [Fin.sum_univ_five]; norm_num

private lemma threeTangle_psiBisep_aux (a : Fin 3) : threeTangle (psiBisep a) = 0 := by
  rw [← threeTangle_permAction (Equiv.swap a 2), permAction_swap_two_psiBisep a,
    psiBisep_two_eq_acinCanonical 0, threeTangle_acinCanonical psiBisep_weights_nonneg 0]
  norm_num

private lemma wMeasure_psiBisep_aux (a : Fin 3) : wMeasure (psiBisep a) = 0 := by
  have hsq : wMeasure (psiBisep a) ^ 2 = 0 := by
    rw [← wMeasure_permAction (Equiv.swap a 2), permAction_swap_two_psiBisep a,
      psiBisep_two_eq_acinCanonical 0,
      wMeasure_sq_acinCanonical_of_eta4_eq_zero psiBisep_weights_nonneg rfl 0]
    norm_num
  exact sq_eq_zero_iff.mp hsq

private lemma concurrence_psiBisep_self_aux (a : Fin 3) : concurrence a (psiBisep a) = 0 := by
  have hsq : concurrence a (psiBisep a) ^ 2 = 0 := by
    have h2 : concurrence 2 (psiBisep 2) ^ 2 = 0 := by
      rw [psiBisep_two_eq_acinCanonical 0,
        (concurrence_sq_acinCanonical_of_eta4_eq_zero psiBisep_weights_nonneg rfl 0).2.2]
      norm_num
    have hp := concurrence_permAction (Equiv.swap a 2) a (psiBisep a)
    rw [Equiv.swap_apply_left, permAction_swap_two_psiBisep a] at hp
    rw [← hp, h2]
  exact sq_eq_zero_iff.mp hsq

private lemma concurrence_psiBisep_ne_aux {a b : Fin 3} (hba : b ≠ a) :
    concurrence b (psiBisep a) = 1 := by
  have hp := concurrence_permAction (Equiv.swap a 2) b (psiBisep a)
  rw [permAction_swap_two_psiBisep a] at hp
  have hne2 : Equiv.swap a 2 b ≠ 2 := fun heq ↦
    hba ((Equiv.swap a 2).injective (heq.trans (Equiv.swap_apply_left a 2).symm))
  have hsq : concurrence (Equiv.swap a 2 b) (psiBisep 2) ^ 2 = 1 ^ 2 := by
    rw [psiBisep_two_eq_acinCanonical 0]
    have hc := concurrence_sq_acinCanonical_of_eta4_eq_zero psiBisep_weights_nonneg rfl 0
    generalize Equiv.swap a 2 b = c at hne2 ⊢
    rcases fin3_cases_max c with rfl | rfl | rfl
    · rw [hc.1]; norm_num
    · rw [hc.2.1]; norm_num
    · exact absurd rfl hne2
  rw [← hp]
  exact (sq_eq_sq₀ (concurrence_nonneg _ _) zero_le_one).mp hsq

/-- Result (iii) biseparable maximization: $|\psi_{a|bc}\rangle$ is normalized, has
$\tau = \omega = c_{a|bc} = 0$ and $c_{b|ac} = c_{c|ab} = 1$, and maximizes $c_{b|ac}$ and
$c_{c|ab}$ among all normalized states in the closure of class $a|bc$. -/
theorem max_concurrence_on_closure_bisep (a : Fin 3) :
    QuantumInformation.IsNormalizedState (psiBisep a) ∧
      threeTangle (psiBisep a) = 0 ∧
      wMeasure (psiBisep a) = 0 ∧
      concurrence a (psiBisep a) = 0 ∧
      (∀ b : Fin 3, b ≠ a → concurrence b (psiBisep a) = 1) ∧
      (∀ ψ : ThreeQubitVec, QuantumInformation.IsNormalizedState ψ →
        threeTangle ψ = 0 → wMeasure ψ = 0 → concurrence a ψ = 0 →
          ∀ b : Fin 3, b ≠ a → concurrence b ψ ≤ 1) :=
  ⟨isNormalizedState_psiBisep_aux a, threeTangle_psiBisep_aux a, wMeasure_psiBisep_aux a,
    concurrence_psiBisep_self_aux a, fun _ hba ↦ concurrence_psiBisep_ne_aux hba,
    fun _ hψ _ _ _ b _ ↦ concurrence_le_one_of_isNormalizedState b hψ⟩

private lemma concurrence_eq_one_of_ne_on_closure_bisep_two {b : Fin 3} (hb2 : b ≠ 2)
    {ψ : ThreeQubitVec} (hψ : QuantumInformation.IsNormalizedState ψ)
    (h2 : concurrence 2 ψ = 0) (hb1 : concurrence b ψ = 1) :
    LUEquiv ψ (psiBisep 2) := by
  obtain ⟨η, θ, hη, _, _, hsum, hlu⟩ := exists_lu_acinCanonical_of_isNormalizedState hψ
  have hc2 : 4 * η 0 * (η 2 + η 4) + 4 * ‖acinDelta η θ‖ ^ 2 = 0 := by
    rw [← concurrence_two_sq_acinCanonical hη θ, ← concurrence_lu_invariant 2 hlu, h2]; norm_num
  have h024 : η 0 * (η 2 + η 4) = 0 := by
    nlinarith [hη 0, hη 2, hη 4, sq_nonneg ‖acinDelta η θ‖]
  have hdel : ‖acinDelta η θ‖ ^ 2 = 0 := by
    nlinarith [hη 0, hη 2, hη 4, sq_nonneg ‖acinDelta η θ‖]
  have h0_ne : η 0 ≠ 0 := by
    intro h0
    rcases fin3_cases_max b with rfl | rfl | rfl
    · have h0sq : concurrence 0 (acinCanonical η θ) ^ 2 = 0 := by
        rw [concurrence_zero_sq_acinCanonical hη θ, h0]; ring
      rw [← concurrence_lu_invariant 0 hlu, hb1] at h0sq; norm_num at h0sq
    · have h1sq : concurrence 1 (acinCanonical η θ) ^ 2 = 0 := by
        rw [concurrence_one_sq_acinCanonical hη θ, h0, hdel]; ring
      rw [← concurrence_lu_invariant 1 hlu, hb1] at h1sq; norm_num at h1sq
    · exact absurd rfl hb2
  have h24 : η 2 + η 4 = 0 := (mul_eq_zero.mp h024).resolve_left h0_ne
  have h2_eq : η 2 = 0 := by linarith [hη 2, hη 4]
  have h4_eq : η 4 = 0 := by linarith [hη 2, hη 4]
  have h03 : 4 * η 0 * η 3 = 1 := by
    rcases fin3_cases_max b with rfl | rfl | rfl
    · have h0sq := concurrence_zero_sq_acinCanonical hη θ
      rw [← concurrence_lu_invariant 0 hlu, hb1, h2_eq, h4_eq] at h0sq; linarith
    · have h1sq := concurrence_one_sq_acinCanonical hη θ
      rw [← concurrence_lu_invariant 1 hlu, hb1, h4_eq, hdel] at h1sq; linarith
    · exact absurd rfl hb2
  rw [Fin.sum_univ_five] at hsum
  have h03_le : η 0 + η 3 ≤ 1 := by linarith [hη 1, h2_eq, h4_eq]
  have h03_eq : η 0 = η 3 := by nlinarith [sq_nonneg (η 0 - η 3), hη 0, hη 3]
  have h0_eq : η 0 = 1 / 2 := by nlinarith [hη 0]
  have h3_eq : η 3 = 1 / 2 := by linarith
  have h1_eq : η 1 = 0 := by linarith
  rw [acinCanonical_eq_of_vals h0_eq h1_eq h2_eq h3_eq h4_eq,
    ← psiBisep_two_eq_acinCanonical θ] at hlu
  exact hlu

/-- For any distinct splits $b \ne a$ and normalized $\psi$ with $c_{a|bc}(\psi) = 0$,
$c_{b|ac}(\psi) = 1$ holds if and only if $\psi$ is $\mathrm{LU}$-equivalent to
$|\psi_{a|bc}\rangle$. -/
theorem concurrence_eq_one_of_ne_on_closure_bisep_iff (a b : Fin 3) (hba : b ≠ a)
    {ψ : ThreeQubitVec} (hψ : QuantumInformation.IsNormalizedState ψ)
    (ha : concurrence a ψ = 0) :
    concurrence b ψ = 1 ↔ LUEquiv ψ (psiBisep a) := by
  constructor
  · intro hb1
    let π := Equiv.swap a (2 : Fin 3)
    have hψ' := (isNormalizedState_permAction_iff π ψ).mpr hψ
    have ha' : concurrence 2 (permAction π ψ) = 0 := by
      rw [concurrence_permAction_apply, Equiv.swap_inv, Equiv.swap_apply_right, ha]
    have hb2 : π b ≠ 2 := fun heq ↦
      hba (π.injective (heq.trans (Equiv.swap_apply_left a 2).symm))
    have hb' : concurrence (π b) (permAction π ψ) = 1 := by
      rw [concurrence_permAction, hb1]
    have hlu' := concurrence_eq_one_of_ne_on_closure_bisep_two hb2 hψ' ha' hb'
    rw [← permAction_swap_two_psiBisep a] at hlu'
    exact (luEquiv_permAction_iff π ψ (psiBisep a)).mp hlu'
  · intro hlu
    rw [concurrence_lu_invariant b hlu, concurrence_psiBisep_ne_aux hba]

/-- Among normalized state vectors with $c_{a|bc}(\psi) = 0$, both remaining concurrences equal
$1$ if and only if $\psi$ is $\mathrm{LU}$-equivalent to $|\psi_{a|bc}\rangle$. -/
theorem concurrence_eq_one_on_closure_bisep_iff (a : Fin 3) {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (ha : concurrence a ψ = 0) :
    (∀ b : Fin 3, b ≠ a → concurrence b ψ = 1) ↔ LUEquiv ψ (psiBisep a) := by
  have hb : ∃ b : Fin 3, b ≠ a := by
    fin_cases a
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨b₀, hb₀⟩ := hb
  refine ⟨fun h ↦ (concurrence_eq_one_of_ne_on_closure_bisep_iff a b₀ hb₀ hψ ha).mp (h b₀ hb₀),
    fun h b hba ↦ (concurrence_eq_one_of_ne_on_closure_bisep_iff a b hba hψ ha).mpr h⟩

/-! ### 5. Further Findings in the Closure of Class W -/

/-- Counterexample refuting the literal equivalence in `3qbW.tex:1222` under all Acín canonical
hypotheses (`0 ≤ η i`, `0 ≤ θ ≤ π`, `∑ i, η i = 1`, `η 4 = 0`): all three concurrences can vanish
simultaneously (e.g. for $\eta = (1, 0, 0, 0, 0)$ and $\theta = 0$) without
$\eta_0 = \eta_2 = \eta_3 \le 1/3$. -/
theorem not_canonical_equal_concurrences_iff_eta_eq :
    ¬ (∀ (η : Fin 5 → ℝ) (θ : ℝ), (∀ i, 0 ≤ η i) → 0 ≤ θ → θ ≤ Real.pi →
      ∑ i, η i = 1 → η 4 = 0 →
      (concurrence 0 (acinCanonical η θ) ^ 2 = concurrence 1 (acinCanonical η θ) ^ 2 ∧
       concurrence 1 (acinCanonical η θ) ^ 2 = concurrence 2 (acinCanonical η θ) ^ 2 ↔
       η 0 = η 2 ∧ η 2 = η 3 ∧ η 0 ≤ 1 / 3)) := by
  intro hall
  let η : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
  have hη : ∀ i : Fin 5, 0 ≤ η i := fun i ↦ by fin_cases i <;> norm_num [η]
  have hsum : ∑ i, η i = 1 := by simp [η, Fin.sum_univ_five]
  have hc := concurrence_sq_acinCanonical_of_eta4_eq_zero hη rfl 0
  have heq : concurrence 0 (acinCanonical η 0) ^ 2 = concurrence 1 (acinCanonical η 0) ^ 2 ∧
      concurrence 1 (acinCanonical η 0) ^ 2 = concurrence 2 (acinCanonical η 0) ^ 2 := by
    rw [hc.1, hc.2.1, hc.2.2]; norm_num [η]
  have hrhs := (hall η 0 hη (le_refl 0) Real.pi_nonneg hsum rfl).mp heq
  norm_num [η] at hrhs

/-- Sharp repair of `3qbW.tex:1222`: for normalized Acín canonical states with $\eta_4 = 0$,
the three squared concurrences are equal if and only if either $\eta_0 = \eta_2 = \eta_3 \le 1/3$
or at least two of $\{\eta_0, \eta_2, \eta_3\}$ vanish. -/
theorem canonical_equal_concurrences_iff {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hsum : ∑ i, η i = 1) (h4 : η 4 = 0) (θ : ℝ) :
    concurrence 0 (acinCanonical η θ) ^ 2 = concurrence 1 (acinCanonical η θ) ^ 2 ∧
    concurrence 1 (acinCanonical η θ) ^ 2 = concurrence 2 (acinCanonical η θ) ^ 2 ↔
    (η 0 = η 2 ∧ η 2 = η 3 ∧ η 0 ≤ 1 / 3) ∨
      ((η 0 = 0 ∧ η 2 = 0) ∨ (η 0 = 0 ∧ η 3 = 0) ∨ (η 2 = 0 ∧ η 3 = 0)) := by
  have hc := concurrence_sq_acinCanonical_of_eta4_eq_zero hη h4 θ
  rw [hc.1, hc.2.1, hc.2.2]
  constructor
  · rintro ⟨h01, h12⟩
    have hdiff1 : η 2 * (η 0 - η 3) = 0 := by linarith
    have hdiff2 : η 0 * (η 3 - η 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff2 with h0 | h32
    · right
      rcases mul_eq_zero.mp hdiff1 with h2 | h03
      · exact Or.inl ⟨h0, h2⟩
      · exact Or.inr (Or.inl ⟨h0, by linarith⟩)
    · have h23 : η 2 = η 3 := by linarith
      rcases mul_eq_zero.mp hdiff1 with h2 | h03
      · exact Or.inr (Or.inr (Or.inr ⟨h2, by linarith⟩))
      · have h02 : η 0 = η 2 := by linarith
        rw [Fin.sum_univ_five] at hsum
        exact Or.inl ⟨h02, h23, by linarith [hη 1, h4]⟩
  · rintro (⟨h02, h23, _⟩ | ⟨h0, h2⟩ | ⟨h0, h3⟩ | ⟨h2, h3⟩)
    · rw [h02, h23]; exact ⟨rfl, rfl⟩
    · rw [h0, h2]; constructor <;> ring
    · rw [h0, h3]; constructor <;> ring
    · rw [h2, h3]; constructor <;> ring

/-- Under strict positivity $0 < c_{0|12}(\psi_{\mathrm{C}})$ (excluding boundary zeros),
equal concurrences in the $\eta_4 = 0$ slice hold if and only if
$\eta_0 = \eta_2 = \eta_3 \le 1/3$. -/
theorem canonical_equal_concurrences_of_pos_iff {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hsum : ∑ i, η i = 1) (h4 : η 4 = 0) (θ : ℝ)
    (hpos : 0 < concurrence 0 (acinCanonical η θ)) :
    concurrence 0 (acinCanonical η θ) ^ 2 = concurrence 1 (acinCanonical η θ) ^ 2 ∧
    concurrence 1 (acinCanonical η θ) ^ 2 = concurrence 2 (acinCanonical η θ) ^ 2 ↔
    η 0 = η 2 ∧ η 2 = η 3 ∧ η 0 ≤ 1 / 3 := by
  rw [canonical_equal_concurrences_iff hη hsum h4 θ]
  have hc0 : 0 < concurrence 0 (acinCanonical η θ) ^ 2 := sq_pos_of_pos hpos
  rw [(concurrence_sq_acinCanonical_of_eta4_eq_zero hη h4 θ).1] at hc0
  refine ⟨fun h ↦ h.resolve_right ?_, Or.inl⟩
  rintro (⟨h0, h2⟩ | ⟨h0, h3⟩ | ⟨h2, h3⟩)
  · rw [h0, h2] at hc0; linarith
  · rw [h0, h3] at hc0; linarith
  · rw [h2, h3] at hc0; linarith

/-- In the closure of class $\mathrm{W}$ ($\tau(\psi) = 0$), if all three concurrences are
equal, their common value is at most $\sqrt{8/9}$. -/
theorem simultaneous_concurrence_le_of_threeTangle_eq_zero (a : Fin 3) {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0)
    (heq : concurrence 0 ψ = concurrence 1 ψ ∧ concurrence 1 ψ = concurrence 2 ψ) :
    concurrence a ψ ≤ Real.sqrt (8 / 9) := by
  have ha0 : concurrence a ψ = concurrence 0 ψ := by
    rcases fin3_cases_max a with rfl | rfl | rfl
    · rfl
    · exact heq.1.symm
    · exact (heq.1.trans heq.2).symm
  obtain ⟨η, θ, hη, hsum, h0_or_4, hlu⟩ := exists_acinCanonical_of_threeTangle_eq_zero hψ htau
  rw [ha0, concurrence_lu_invariant 0 hlu]
  rcases h0_or_4 with h0 | h4
  · have hc0 : concurrence 0 (acinCanonical η θ) ^ 2 = 0 := by
      rw [concurrence_zero_sq_acinCanonical hη θ, h0]; ring
    rw [sq_eq_zero_iff.mp hc0]; positivity
  · have heq_sq : concurrence 0 (acinCanonical η θ) ^ 2 = concurrence 1 (acinCanonical η θ) ^ 2 ∧
        concurrence 1 (acinCanonical η θ) ^ 2 = concurrence 2 (acinCanonical η θ) ^ 2 := by
      rw [← concurrence_lu_invariant 0 hlu, ← concurrence_lu_invariant 1 hlu,
        ← concurrence_lu_invariant 2 hlu, heq.1, heq.2]
      exact ⟨rfl, rfl⟩
    have hcases := (canonical_equal_concurrences_iff hη hsum h4 θ).mp heq_sq
    have hc0 := (concurrence_sq_acinCanonical_of_eta4_eq_zero hη h4 θ).1
    have hsq_le : concurrence 0 (acinCanonical η θ) ^ 2 ≤ 8 / 9 := by
      rcases hcases with ⟨h02, h23, hle⟩ | ⟨h0, h2⟩ | ⟨h0, h3⟩ | ⟨h2, h3⟩
      · rw [hc0, ← h02, ← h23]; nlinarith [hη 0]
      · rw [hc0, h0, h2]; norm_num
      · rw [hc0, h0, h3]; norm_num
      · rw [hc0, h2, h3]; norm_num
    rw [← Real.sqrt_sq (concurrence_nonneg 0 _)]
    exact Real.sqrt_le_sqrt hsq_le

/-- No normalized non-GHZ state vector ($\tau(\psi) = 0$) can satisfy
$c_{a|bc}(\psi) = 1$ simultaneously for all three bipartitions $a \in \{0, 1, 2\}$. -/
theorem not_all_concurrence_eq_one_of_threeTangle_eq_zero {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0) :
    ¬ (∀ a : Fin 3, concurrence a ψ = 1) := by
  intro hall
  have hle := simultaneous_concurrence_le_of_threeTangle_eq_zero 0 hψ htau
    ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm⟩
  rw [hall 0] at hle
  have hlt : Real.sqrt (8 / 9) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Among normalized non-GHZ state vectors ($\tau(\psi) = 0$), all three concurrences equal
$\sqrt{8/9}$ if and only if $\psi$ is $\mathrm{LU}$-equivalent to $|\psi_{\mathrm{W}}\rangle$. -/
theorem simultaneous_concurrence_eq_max_iff {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0) :
    (concurrence 0 ψ = Real.sqrt (8 / 9) ∧
      concurrence 1 ψ = Real.sqrt (8 / 9) ∧
      concurrence 2 ψ = Real.sqrt (8 / 9)) ↔
    LUEquiv ψ psiW := by
  constructor
  · rintro ⟨hc0, hc1, hc2⟩
    obtain ⟨η, θ, hη, hsum, h0_or_4, hlu⟩ := exists_acinCanonical_of_threeTangle_eq_zero hψ htau
    have hc0_c : concurrence 0 (acinCanonical η θ) = Real.sqrt (8 / 9) := by
      rw [← concurrence_lu_invariant 0 hlu, hc0]
    rcases h0_or_4 with h0 | h4
    · exfalso
      have hsq : concurrence 0 (acinCanonical η θ) ^ 2 = 0 := by
        rw [concurrence_zero_sq_acinCanonical hη θ, h0]; ring
      rw [hc0_c, Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    · have hpos : 0 < concurrence 0 (acinCanonical η θ) := by rw [hc0_c]; positivity
      have heq_sq : concurrence 0 (acinCanonical η θ) ^ 2 = concurrence 1 (acinCanonical η θ) ^ 2 ∧
          concurrence 1 (acinCanonical η θ) ^ 2 = concurrence 2 (acinCanonical η θ) ^ 2 := by
        rw [← concurrence_lu_invariant 0 hlu, ← concurrence_lu_invariant 1 hlu,
          ← concurrence_lu_invariant 2 hlu, hc0, hc1, hc2]
        exact ⟨rfl, rfl⟩
      obtain ⟨h02, h23, _⟩ :=
        (canonical_equal_concurrences_of_pos_iff hη hsum h4 θ hpos).mp heq_sq
      have hsq0 : 4 * η 0 * (η 2 + η 3) = 8 / 9 := by
        rw [← (concurrence_sq_acinCanonical_of_eta4_eq_zero hη h4 θ).1, hc0_c,
          Real.sq_sqrt (by norm_num)]
      have h0_eq : η 0 = 1 / 3 :=
        (sq_eq_sq₀ (hη 0) (by norm_num)).mp (by nlinarith : η 0 ^ 2 = (1 / 3) ^ 2)
      have h2_eq : η 2 = 1 / 3 := by linarith
      have h3_eq : η 3 = 1 / 3 := by linarith
      rw [Fin.sum_univ_five] at hsum
      have h1_eq : η 1 = 0 := by linarith
      rw [acinCanonical_eq_of_vals h0_eq h1_eq h2_eq h3_eq h4,
        acinCanonical_eta1_zero_theta, ← psiCStar_def] at hlu
      exact lUEquiv_equivalence.trans hlu psiCStar_luEquiv_psiW
  · intro hlu
    refine ⟨?_, ?_, ?_⟩ <;> rw [concurrence_lu_invariant _ hlu, concurrence_psiW_aux]

private lemma avgConcurrence_acinCanonical_bound {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hsum : ∑ i, η i = 1) (h4 : η 4 = 0) (θ : ℝ) :
    (concurrence 0 (acinCanonical η θ) + concurrence 1 (acinCanonical η θ) +
      concurrence 2 (acinCanonical η θ)) / 3 ≤ Real.sqrt (8 / 9) ∧
    ((concurrence 0 (acinCanonical η θ) + concurrence 1 (acinCanonical η θ) +
      concurrence 2 (acinCanonical η θ)) / 3 = Real.sqrt (8 / 9) →
      η 0 = 1 / 3 ∧ η 1 = 0 ∧ η 2 = 1 / 3 ∧ η 3 = 1 / 3) := by
  rw [Fin.sum_univ_five] at hsum
  have hη1 : η 1 = 1 - (η 0 + η 2 + η 3) := by linarith
  have hc := concurrence_sq_acinCanonical_of_eta4_eq_zero hη h4 θ
  let u₀ := Real.sqrt (η 0 * (1 - η 0))
  let u₃ := Real.sqrt (η 3 * (1 - η 3))
  let u₂ := Real.sqrt (η 2 * (1 - η 2))
  have hu₀_sq : u₀ ^ 2 = η 0 * (1 - η 0) :=
    Real.sq_sqrt (mul_nonneg (hη 0) (by linarith [hη 1, hη 2, hη 3]))
  have hu₃_sq : u₃ ^ 2 = η 3 * (1 - η 3) :=
    Real.sq_sqrt (mul_nonneg (hη 3) (by linarith [hη 0, hη 1, hη 2]))
  have hu₂_sq : u₂ ^ 2 = η 2 * (1 - η 2) :=
    Real.sq_sqrt (mul_nonneg (hη 2) (by linarith [hη 0, hη 1, hη 3]))
  have htwo_sqrt (t : ℝ) : 2 * Real.sqrt t = Real.sqrt (4 * t) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hc0_le : concurrence 0 (acinCanonical η θ) ≤ 2 * u₀ := by
    rw [← Real.sqrt_sq (concurrence_nonneg 0 _), hc.1, htwo_sqrt]
    exact Real.sqrt_le_sqrt (by nlinarith [hη 0, hη 1])
  have hc1_le : concurrence 1 (acinCanonical η θ) ≤ 2 * u₃ := by
    rw [← Real.sqrt_sq (concurrence_nonneg 1 _), hc.2.1, htwo_sqrt]
    exact Real.sqrt_le_sqrt (by nlinarith [hη 3, hη 1])
  have hc2_le : concurrence 2 (acinCanonical η θ) ≤ 2 * u₂ := by
    rw [← Real.sqrt_sq (concurrence_nonneg 2 _), hc.2.2, htwo_sqrt]
    exact Real.sqrt_le_sqrt (by nlinarith [hη 2, hη 1])
  have hid : 2 - (u₀ + u₃ + u₂) ^ 2 =
      η 1 * (1 + η 1) +
      ((η 0 - η 3) ^ 2 + (η 3 - η 2) ^ 2 + (η 2 - η 0) ^ 2) +
      ((u₀ - u₃) ^ 2 + (u₃ - u₂) ^ 2 + (u₂ - u₀) ^ 2) := by
    have hsqsum : (u₀ + u₃ + u₂) ^ 2 =
        3 * (u₀ ^ 2 + u₃ ^ 2 + u₂ ^ 2) - ((u₀ - u₃) ^ 2 + (u₃ - u₂) ^ 2 + (u₂ - u₀) ^ 2) := by
      ring
    rw [hsqsum, hu₀_sq, hu₃_sq, hu₂_sq, hη1]
    ring
  have ht1 : 0 ≤ η 1 * (1 + η 1) := mul_nonneg (hη 1) (by linarith [hη 1])
  have ht2 : 0 ≤ (η 0 - η 3) ^ 2 + (η 3 - η 2) ^ 2 + (η 2 - η 0) ^ 2 := by positivity
  have ht3 : 0 ≤ (u₀ - u₃) ^ 2 + (u₃ - u₂) ^ 2 + (u₂ - u₀) ^ 2 := by positivity
  have hsq_le : (u₀ + u₃ + u₂) ^ 2 ≤ 2 := by linarith [hid, ht1, ht2, ht3]
  have husum_le : u₀ + u₃ + u₂ ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ u₀ + u₃ + u₂)]
    exact Real.sqrt_le_sqrt hsq_le
  have hsqrt_eq : (2 : ℝ) / 3 * Real.sqrt 2 = Real.sqrt (8 / 9) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3), ← Real.sqrt_mul (by norm_num)]
    norm_num
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have husum_ge : Real.sqrt 2 ≤ u₀ + u₃ + u₂ := by linarith
  have husum_sq : (u₀ + u₃ + u₂) ^ 2 = 2 :=
    le_antisymm hsq_le (by simpa using pow_le_pow_left₀ (Real.sqrt_nonneg 2) husum_ge 2)
  have ht2_zero : (η 0 - η 3) ^ 2 + (η 3 - η 2) ^ 2 + (η 2 - η 0) ^ 2 = 0 := by
    linarith [hid, ht1, ht2, ht3, husum_sq]
  have h03 : η 0 = η 3 := by
    have hsq : (η 0 - η 3) ^ 2 = 0 := by
      linarith [sq_nonneg (η 0 - η 3), sq_nonneg (η 3 - η 2), sq_nonneg (η 2 - η 0), ht2_zero]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have h32 : η 3 = η 2 := by
    have hsq : (η 3 - η 2) ^ 2 = 0 := by
      linarith [sq_nonneg (η 0 - η 3), sq_nonneg (η 3 - η 2), sq_nonneg (η 2 - η 0), ht2_zero]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have h1_eq : η 1 = 0 := by
    have hmul : η 1 * (1 + η 1) = 0 := by linarith [hid, ht1, ht2, ht3, husum_sq]
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith [hη 1])
  exact ⟨by linarith, h1_eq, by linarith, by linarith⟩

/-- Average concurrence bound in the closure of class $\mathrm{W}$: for every normalized state
vector $\psi$ with $\tau(\psi) = 0$,
$(c_{0|12}(\psi) + c_{1|02}(\psi) + c_{2|01}(\psi)) / 3 \le \sqrt{8/9}$. -/
theorem avgConcurrence_le_of_threeTangle_eq_zero {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0) :
    (concurrence 0 ψ + concurrence 1 ψ + concurrence 2 ψ) / 3 ≤ Real.sqrt (8 / 9) := by
  obtain ⟨η, θ, hη, hsum, h0_or_4, hlu⟩ := exists_acinCanonical_of_threeTangle_eq_zero hψ htau
  rw [concurrence_lu_invariant 0 hlu, concurrence_lu_invariant 1 hlu,
    concurrence_lu_invariant 2 hlu]
  rcases h0_or_4 with h0 | h4
  · have hc0_sq : concurrence 0 (acinCanonical η θ) ^ 2 = 0 := by
      rw [concurrence_zero_sq_acinCanonical hη θ, h0]; ring
    have hc0 : concurrence 0 (acinCanonical η θ) = 0 := sq_eq_zero_iff.mp hc0_sq
    have hc1 : concurrence 1 (acinCanonical η θ) ≤ 1 := by
      rw [← concurrence_lu_invariant 1 hlu]; exact concurrence_le_one_of_isNormalizedState 1 hψ
    have hc2 : concurrence 2 (acinCanonical η θ) ≤ 1 := by
      rw [← concurrence_lu_invariant 2 hlu]; exact concurrence_le_one_of_isNormalizedState 2 hψ
    have h23_lt : (2 : ℝ) / 3 < Real.sqrt (8 / 9) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · exact (avgConcurrence_acinCanonical_bound hη hsum h4 θ).1

/-- Among normalized non-GHZ state vectors ($\tau(\psi) = 0$), the average concurrence equals
$\sqrt{8/9}$ if and only if $\psi$ is $\mathrm{LU}$-equivalent to $|\psi_{\mathrm{W}}\rangle$. -/
theorem avgConcurrence_eq_max_of_threeTangle_eq_zero_iff {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0) :
    (concurrence 0 ψ + concurrence 1 ψ + concurrence 2 ψ) / 3 = Real.sqrt (8 / 9) ↔
    LUEquiv ψ psiW := by
  constructor
  · intro havg
    obtain ⟨η, θ, hη, hsum, h0_or_4, hlu⟩ := exists_acinCanonical_of_threeTangle_eq_zero hψ htau
    rw [concurrence_lu_invariant 0 hlu, concurrence_lu_invariant 1 hlu,
      concurrence_lu_invariant 2 hlu] at havg
    rcases h0_or_4 with h0 | h4
    · exfalso
      have hc0_sq : concurrence 0 (acinCanonical η θ) ^ 2 = 0 := by
        rw [concurrence_zero_sq_acinCanonical hη θ, h0]; ring
      have hc0 : concurrence 0 (acinCanonical η θ) = 0 := sq_eq_zero_iff.mp hc0_sq
      have hc1 : concurrence 1 (acinCanonical η θ) ≤ 1 := by
        rw [← concurrence_lu_invariant 1 hlu]; exact concurrence_le_one_of_isNormalizedState 1 hψ
      have hc2 : concurrence 2 (acinCanonical η θ) ≤ 1 := by
        rw [← concurrence_lu_invariant 2 hlu]; exact concurrence_le_one_of_isNormalizedState 2 hψ
      have h23_lt : (2 : ℝ) / 3 < Real.sqrt (8 / 9) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · obtain ⟨h0_eq, h1_eq, h2_eq, h3_eq⟩ :=
        (avgConcurrence_acinCanonical_bound hη hsum h4 θ).2 havg
      rw [acinCanonical_eq_of_vals h0_eq h1_eq h2_eq h3_eq h4,
        acinCanonical_eta1_zero_theta, ← psiCStar_def] at hlu
      exact lUEquiv_equivalence.trans hlu psiCStar_luEquiv_psiW
  · intro hlu
    rw [concurrence_lu_invariant 0 hlu, concurrence_lu_invariant 1 hlu,
      concurrence_lu_invariant 2 hlu, concurrence_psiW_aux 0, concurrence_psiW_aux 1,
      concurrence_psiW_aux 2]
    ring

private lemma wMeasure_le_of_threeTangle_eq_zero_and_concurrence_zero_eq_one {ψ : ThreeQubitVec}
    (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0)
    (hc0 : concurrence 0 ψ = 1) :
    wMeasure ψ ≤ 1 / Real.sqrt 2 := by
  obtain ⟨η, θ, hη, hsum, h0_or_4, hlu⟩ := exists_acinCanonical_of_threeTangle_eq_zero hψ htau
  rw [wMeasure_lu_invariant hlu]
  have hc0_c : 4 * η 0 * (η 2 + η 3 + η 4) = 1 := by
    rw [← concurrence_zero_sq_acinCanonical hη θ, ← concurrence_lu_invariant 0 hlu, hc0]; norm_num
  have h4 : η 4 = 0 := by
    rcases h0_or_4 with h0 | h4
    · rw [h0] at hc0_c; norm_num at hc0_c
    · exact h4
  have hprod : 4 * η 0 * (η 2 + η 3) = 1 := by rw [h4, add_zero] at hc0_c; exact hc0_c
  rw [Fin.sum_univ_five] at hsum
  have hle1 : η 0 + (η 2 + η 3) ≤ 1 := by linarith [hη 1, h4]
  have h23_le : η 2 + η 3 ≤ 1 / 2 := by nlinarith [sq_nonneg (η 0 - (η 2 + η 3))]
  have hwsq : wMeasure (acinCanonical η θ) ^ 2 ≤ 1 / 2 := by
    rw [wMeasure_sq_acinCanonical_of_eta4_eq_zero hη h4 θ]
    have h423 : 4 * η 2 * η 3 ≤ (η 2 + η 3) ^ 2 := by nlinarith [sq_nonneg (η 2 - η 3)]
    have hmul := mul_le_mul_of_nonneg_left h423 (by linarith [hη 0] : 0 ≤ 4 * η 0)
    have hstep1 : 16 * η 0 * η 2 * η 3 ≤ (4 * η 0 * (η 2 + η 3)) * (η 2 + η 3) := by linarith
    rw [hprod, one_mul] at hstep1
    exact hstep1.trans h23_le
  have hrhs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  exact le_of_sq_le_sq (hwsq.trans_eq hrhs.symm) (by positivity)

/-- In the closure of class $\mathrm{W}$ ($\tau(\psi) = 0$), if a particular bipartite concurrence
$c_{b|ac}(\psi)$ equals $1$, then $\omega(\psi) \le 1 / \sqrt{2}$. -/
theorem wMeasure_le_of_threeTangle_eq_zero_and_concurrence_eq_one (b : Fin 3)
    {ψ : ThreeQubitVec} (hψ : QuantumInformation.IsNormalizedState ψ) (htau : threeTangle ψ = 0)
    (hcb : concurrence b ψ = 1) :
    wMeasure ψ ≤ 1 / Real.sqrt 2 := by
  let π := Equiv.swap (0 : Fin 3) b
  have hψ' := (isNormalizedState_permAction_iff π ψ).mpr hψ
  have htau' : threeTangle (permAction π ψ) = 0 := by rw [threeTangle_permAction, htau]
  have hc0' : concurrence 0 (permAction π ψ) = 1 := by
    rw [concurrence_permAction_apply, Equiv.swap_inv, Equiv.swap_apply_left, hcb]
  rw [← wMeasure_permAction π ψ]
  exact wMeasure_le_of_threeTangle_eq_zero_and_concurrence_zero_eq_one hψ' htau' hc0'

/-- For every bipartition $b \in \{0, 1, 2\}$, the conditional maximum $\omega = 1/\sqrt{2}$ subject
to $\tau = 0$ and $c_{b|ac} = 1$ is attained by a permutation of
$|\psi_{\mathrm{C}}\rangle$ with $\eta = (1/2, 0, 1/4, 1/4, 0)$. -/
theorem exists_max_wMeasure_of_concurrence_eq_one (b : Fin 3) :
    ∃ ψ : ThreeQubitVec, QuantumInformation.IsNormalizedState ψ ∧
      threeTangle ψ = 0 ∧ concurrence b ψ = 1 ∧ wMeasure ψ = 1 / Real.sqrt 2 := by
  let η : Fin 5 → ℝ := ![1 / 2, 0, 1 / 4, 1 / 4, 0]
  have hη : ∀ i : Fin 5, 0 ≤ η i := fun i ↦ by fin_cases i <;> norm_num [η]
  let ψ₀ := acinCanonical η 0
  let π := Equiv.swap (0 : Fin 3) b
  refine ⟨permAction π ψ₀, ?_, ?_, ?_, ?_⟩
  · rw [isNormalizedState_permAction_iff]
    refine isNormalizedState_acinCanonical hη ?_ 0
    simp [η, Fin.sum_univ_five]; norm_num
  · rw [threeTangle_permAction, threeTangle_acinCanonical hη 0]; norm_num [η]
  · rw [concurrence_permAction_apply, Equiv.swap_inv, Equiv.swap_apply_right]
    have hsq : concurrence 0 ψ₀ ^ 2 = 1 ^ 2 := by
      rw [(concurrence_sq_acinCanonical_of_eta4_eq_zero hη rfl 0).1]; norm_num [η]
    exact (sq_eq_sq₀ (concurrence_nonneg 0 ψ₀) zero_le_one).mp hsq
  · rw [wMeasure_permAction]
    have hsq : wMeasure ψ₀ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [wMeasure_sq_acinCanonical_of_eta4_eq_zero hη rfl 0, div_pow, one_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num [η]
    exact (sq_eq_sq₀ (wMeasure_nonneg ψ₀) (by positivity)).mp hsq

/-! ### 6. Explicit Superposition Families in Figures 2 & 4 -/

/-- Superposition family between $|\psi_{\mathrm{W}}\rangle$ and $|\psi_{\mathrm{GHZ}}\rangle$
from Figure 2 (`fig:toc1`):
$|\psi_{x,\phi}\rangle := \sqrt{1-x^2} e^{i\phi}|\psi_{\mathrm{W}}\rangle +
x|\psi_{\mathrm{GHZ}}\rangle$. -/
def superposGHZW (x φ : ℝ) : ThreeQubitVec :=
  (((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • psiW +
    (x : ℂ) • psiGHZ

/-- Definitional unfolding of `superposGHZW`. -/
lemma superposGHZW_def (x φ : ℝ) :
    superposGHZW x φ =
      (((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • psiW +
        (x : ℂ) • psiGHZ := by
  rfl

private lemma sum_fin3_fin2_max (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ τ : Fin 3 → Fin 2, f τ) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, f (idx₃ i j k) := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    ⟨fun p ↦ idx₃ p.1 p.2.1 p.2.2, fun τ ↦ (τ 0, τ 1, τ 2), fun ⟨_, _, _⟩ ↦ rfl,
      fun τ ↦ funext fun a ↦ by fin_cases a <;> rfl⟩
  rw [← Equiv.sum_comp e f]; simp only [Fintype.sum_prod_type]; rfl

private lemma superposGHZW_apply (x φ : ℝ) (i j k : Fin 2) :
    (superposGHZW x φ).ofLp (idx₃ i j k) =
      let w : ℂ := ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ : ℂ)) * ((Real.sqrt 3 : ℂ)⁻¹)
      let g : ℂ := (x : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)
      if i = 0 ∧ j = 0 ∧ k = 0 then g
      else if i = 0 ∧ j = 0 ∧ k = 1 then w
      else if i = 0 ∧ j = 1 ∧ k = 0 then w
      else if i = 0 ∧ j = 1 ∧ k = 1 then 0
      else if i = 1 ∧ j = 0 ∧ k = 0 then w
      else if i = 1 ∧ j = 0 ∧ k = 1 then 0
      else if i = 1 ∧ j = 1 ∧ k = 0 then 0
      else g := by
  rw [superposGHZW_def, psiW_def, psiGHZ_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket₃_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [funext_iff, Fin.forall_fin_succ]

private lemma norm_sq_superpos_w_and_b {x : ℝ} (hx : |x| ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * z * ((Real.sqrt 3 : ℂ)⁻¹)‖ ^ 2 = (1 - x ^ 2) / 3 ∧
      ‖(x : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = x ^ 2 / 2 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
  refine ⟨?_, ?_⟩
  · simp only [norm_mul, Complex.norm_real, hz, mul_one, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (by linarith : 0 ≤ 1 - x ^ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · simp only [norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring

/-- For $|x| \le 1$ and $\phi \in \mathbb{R}$, `superposGHZW x φ` is a normalized three-qubit
state vector. -/
theorem isNormalizedState_superposGHZW {x : ℝ} (hx : |x| ≤ 1) (φ : ℝ) :
    QuantumInformation.IsNormalizedState (superposGHZW x φ) := by
  have hz : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨hw, hg⟩ := norm_sq_superpos_w_and_b hx _ hz
  have hsq : ‖superposGHZW x φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin3_fin2_max]
    simp only [Fin.sum_univ_two, superposGHZW_apply]
    norm_num
    have hw' : (|Real.sqrt (1 - x ^ 2)| * |Real.sqrt 3|⁻¹) ^ 2 = (1 - x ^ 2) / 3 := by
      simpa [hz] using hw
    have hg' : (|x| * |Real.sqrt 2|⁻¹) ^ 2 = x ^ 2 / 2 := by simpa using hg
    rw [hw', hg']
    ring
  rw [QuantumInformation.isNormalizedState_iff]
  nlinarith [norm_nonneg (superposGHZW x φ)]

/-- At $x = 1$, `superposGHZW 1 φ` reduces to $|\psi_{\mathrm{GHZ}}\rangle$ and satisfies
$\tau = \omega = c_{a|bc} = 1$. -/
theorem superposGHZW_at_one (φ : ℝ) :
    threeTangle (superposGHZW 1 φ) = 1 ∧
      wMeasure (superposGHZW 1 φ) = 1 ∧
      ∀ a : Fin 3, concurrence a (superposGHZW 1 φ) = 1 := by
  have heq : superposGHZW 1 φ = psiGHZ := by rw [superposGHZW_def]; simp
  rw [heq]
  exact ⟨threeTangle_psiGHZ_aux, wMeasure_psiGHZ_aux, concurrence_psiGHZ_aux⟩

/-- At $x = -1$, `superposGHZW (-1) φ` reduces to $-|\psi_{\mathrm{GHZ}}\rangle$ and satisfies
$\tau = \omega = c_{a|bc} = 1$. -/
theorem superposGHZW_at_neg_one (φ : ℝ) :
    threeTangle (superposGHZW (-1) φ) = 1 ∧
      wMeasure (superposGHZW (-1) φ) = 1 ∧
      ∀ a : Fin 3, concurrence a (superposGHZW (-1) φ) = 1 := by
  have heq : superposGHZW (-1) φ = (-1 : ℂ) • psiGHZ := by rw [superposGHZW_def]; simp
  rw [heq, threeTangle_smul, wMeasure_smul]
  simp only [concurrence_smul, norm_neg, norm_one, one_pow, one_mul]
  exact ⟨threeTangle_psiGHZ_aux, wMeasure_psiGHZ_aux, concurrence_psiGHZ_aux⟩

/-- At $x = 0$, `superposGHZW 0 φ` reduces to $e^{i\phi}|\psi_{\mathrm{W}}\rangle$ and satisfies
$\tau = 0$, $\omega = \sqrt{16/27}$, and $c_{a|bc} = \sqrt{8/9}$. -/
theorem superposGHZW_at_zero (φ : ℝ) :
    threeTangle (superposGHZW 0 φ) = 0 ∧
      wMeasure (superposGHZW 0 φ) = Real.sqrt (16 / 27) ∧
      ∀ a : Fin 3, concurrence a (superposGHZW 0 φ) = Real.sqrt (8 / 9) := by
  have heq : superposGHZW 0 φ = Complex.exp (Complex.I * (φ : ℂ)) • psiW := by
    rw [superposGHZW_def]; simp
  rw [heq, threeTangle_smul, wMeasure_smul]
  simp only [concurrence_smul, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I,
    one_pow, one_mul]
  exact ⟨threeTangle_psiW_aux, wMeasure_psiW_eq_sqrt, concurrence_psiW_aux⟩

private lemma quadTensor_zero_compact_max (ψ : ThreeQubitVec) (i i' : Fin 2) :
    (quadTensor 0 ψ).ofLp (i, i') =
      ψ.ofLp (idx₃ i 0 0) * ψ.ofLp (idx₃ i' 1 1) -
        ψ.ofLp (idx₃ i 0 1) * ψ.ofLp (idx₃ i' 1 0) -
        ψ.ofLp (idx₃ i 1 0) * ψ.ofLp (idx₃ i' 0 1) +
        ψ.ofLp (idx₃ i 1 1) * ψ.ofLp (idx₃ i' 0 0) := by
  rw [quadTensor_zero_apply]
  simp only [Fin.sum_univ_two, epsilon_zero_zero, epsilon_zero_one, epsilon_one_zero,
    epsilon_one_one]
  ring

private lemma cubicTensor_compact_max (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      -((quadTensor 0 ψ).ofLp (i, 0) * ψ.ofLp (idx₃ 1 j k) -
        (quadTensor 0 ψ).ofLp (i, 1) * ψ.ofLp (idx₃ 0 j k)) := by
  rw [cubicTensor_apply, quadTensor_zero_compact_max, quadTensor_zero_compact_max]
  simp only [Finset.sum_neg_distrib]
  congr 1
  simp only [mul_assoc, Fin.sum_univ_two, epsilon_zero_zero, epsilon_zero_one, epsilon_one_zero,
    epsilon_one_one]
  ring

private lemma superposGHZW_permAction (π : Equiv.Perm (Fin 3)) (x φ : ℝ) :
    permAction π (superposGHZW x φ) = superposGHZW x φ := by
  have hswap : ∀ u v : Fin 3, permAction (Equiv.swap u v) (superposGHZW x φ) =
      superposGHZW x φ := by
    intro u v
    refine PiLp.ext fun σ ↦ ?_
    rw [permAction_apply, idx₃_eta σ]
    generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
    rw [idx₃_eta (idx₃ i j k ∘ Equiv.swap u v), superposGHZW_apply, superposGHZW_apply]
    fin_cases u <;> fin_cases v <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Equiv.swap_apply_def]
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul π u v _ ih => rw [permAction_mul, ih, hswap u v]

/-- At $x = \sqrt{2/5}$ (Figure 2, `3qbW.tex:599`), $\omega(\psi_{x,0}) = 2/\sqrt{5}$ and
$c_{a|bc}(\psi_{x,\phi}) = 2/\sqrt{5}$ for every phase $\phi \in \mathbb{R}$ and every split
$a \in \{0, 1, 2\}$. -/
theorem superposGHZW_at_sqrt_two_fifths :
    wMeasure (superposGHZW (Real.sqrt (2 / 5)) 0) = 2 / Real.sqrt 5 ∧
      ∀ (φ : ℝ) (a : Fin 3),
        concurrence a (superposGHZW (Real.sqrt (2 / 5)) φ) = 2 / Real.sqrt 5 := by
  let x := Real.sqrt (2 / 5)
  have hx2 : x ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have h1x2 : 1 - x ^ 2 = 3 / 5 := by linarith
  let v : ℂ := ((Real.sqrt (2 / 5) : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹)
  have huv : ((Real.sqrt (3 / 5) : ℝ) : ℂ) * ((Real.sqrt 3 : ℂ)⁻¹) = v := by
    dsimp [v]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have h1 : Real.sqrt (3 / 5) * (Real.sqrt 3)⁻¹ = 1 / Real.sqrt 5 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, inv_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
    have h2 : Real.sqrt (2 / 5) * (Real.sqrt 2)⁻¹ = 1 / Real.sqrt 5 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, inv_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
    exact h1.trans h2.symm
  have hv_norm : ‖v‖ ^ 2 = 1 / 5 := by
    simp only [v, norm_mul, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hent : ∀ i j k : Fin 2, (superposGHZW x 0).ofLp (idx₃ i j k) =
      if i = 0 ∧ j = 1 ∧ k = 1 then 0
      else if i = 1 ∧ j = 0 ∧ k = 1 then 0
      else if i = 1 ∧ j = 1 ∧ k = 0 then 0
      else v := by
    intro i j k
    rw [superposGHZW_apply]
    have h1x_c : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * ((Real.sqrt 3 : ℂ)⁻¹) = v := by
      rw [h1x2, huv]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] <;>
      first | rfl | exact h1x_c
  have h1_base : ‖v * v * v - (-(v * v) - v * v) * v‖ = 3 * ‖v‖ ^ 3 := by
    rw [show v * v * v - (-(v * v) - v * v) * v = (3 : ℂ) * v ^ 3 by ring, norm_mul,
      Complex.norm_ofNat, norm_pow]
  have h2_base : ‖(v * v + v * v) * v - v * v * v‖ = ‖v‖ ^ 3 := by
    rw [show (v * v + v * v) * v - v * v * v = v ^ 3 by ring, norm_pow]
  have h3_base : ‖-(v * v) - v * v‖ = 2 * ‖v‖ ^ 2 := by
    rw [show -(v * v) - v * v = (-2 : ℂ) * v ^ 2 by ring, norm_mul, norm_neg,
      Complex.norm_ofNat, norm_pow]
  have h4_base : ‖v * v + v * v‖ = 2 * ‖v‖ ^ 2 := by
    rw [show v * v + v * v = (2 : ℂ) * v ^ 2 by ring, norm_mul, Complex.norm_ofNat, norm_pow]
  have hv_four : ‖v‖ ^ 4 = 1 / 25 := by
    rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, hv_norm]; norm_num
  have hw : wMeasure (superposGHZW x 0) = 2 / Real.sqrt 5 := by
    have hnormT : ‖cubicTensor (superposGHZW x 0)‖ ^ 2 = 1 / 5 := by
      rw [EuclideanSpace.norm_sq_eq, sum_fin3_fin2_max]
      simp only [Fin.sum_univ_two, cubicTensor_compact_max, quadTensor_zero_compact_max, hent]
      norm_num
      rw [h1_base, h2_base, h3_base, h4_base]
      trans 25 * (‖v‖ ^ 2) ^ 3
      · ring
      · rw [hv_norm]; norm_num
    have hsq : wMeasure (superposGHZW x 0) ^ 2 = (2 / Real.sqrt 5) ^ 2 := by
      rw [wMeasure_def, mul_pow, hnormT, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_eq_sq₀ (wMeasure_nonneg _) (by positivity)).mp hsq
  refine ⟨hw, fun φ a ↦ ?_⟩
  let z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let wφ : ℂ := z * v
  have hwφ_eq : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * z * ((Real.sqrt 3 : ℂ)⁻¹) = wφ := by
    dsimp [wφ]; rw [h1x2, ← huv]; ring
  have hwφ_norm : ‖wφ‖ = ‖v‖ := by simp [wφ, hz_norm]
  have hent_φ : ∀ i j k : Fin 2, (superposGHZW x φ).ofLp (idx₃ i j k) =
      if i = 0 ∧ j = 0 ∧ k = 0 then v
      else if i = 0 ∧ j = 0 ∧ k = 1 then wφ
      else if i = 0 ∧ j = 1 ∧ k = 0 then wφ
      else if i = 0 ∧ j = 1 ∧ k = 1 then 0
      else if i = 1 ∧ j = 0 ∧ k = 0 then wφ
      else if i = 1 ∧ j = 0 ∧ k = 1 then 0
      else if i = 1 ∧ j = 1 ∧ k = 0 then 0
      else v := by
    intro i j k
    rw [superposGHZW_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue] <;>
      first | rfl | exact hwφ_eq
  have hperm : concurrence a (superposGHZW x φ) = concurrence 0 (superposGHZW x φ) := by
    have hp := concurrence_permAction_apply (Equiv.swap 0 a) a (superposGHZW x φ)
    rwa [superposGHZW_permAction, Equiv.swap_inv, Equiv.swap_apply_right] at hp
  have h3_φ : ‖-(wφ * wφ) - wφ * wφ‖ = 2 * ‖v‖ ^ 2 := by
    rw [show -(wφ * wφ) - wφ * wφ = (-2 : ℂ) * wφ ^ 2 by ring, norm_mul, norm_neg,
      Complex.norm_ofNat, norm_pow, hwφ_norm]
  have h4_φ : ‖wφ * v + v * wφ‖ = 2 * ‖v‖ ^ 2 := by
    rw [show wφ * v + v * wφ = (2 : ℂ) * (wφ * v) by ring, norm_mul, Complex.norm_ofNat,
      norm_mul, hwφ_norm, sq]
  have hq0 : ‖quadTensor 0 (superposGHZW x φ)‖ ^ 2 = 2 / 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, quadTensor_zero_compact_max, hent_φ]
    norm_num
    rw [h3_φ, h4_φ]
    ring_nf
    rw [hv_four]
    norm_num
  have hq1 : ‖quadTensor 1 (superposGHZW x φ)‖ ^ 2 = 2 / 5 := by
    have hp := quadTensor_permAction (Equiv.swap 0 1) 0 (superposGHZW x φ)
    rw [Equiv.swap_apply_left, superposGHZW_permAction] at hp
    rw [hp, hq0]
  have hq2 : ‖quadTensor 2 (superposGHZW x φ)‖ ^ 2 = 2 / 5 := by
    have hp := quadTensor_permAction (Equiv.swap 0 2) 0 (superposGHZW x φ)
    rw [Equiv.swap_apply_left, superposGHZW_permAction] at hp
    rw [hp, hq0]
  rw [hperm, concurrence_def, otherPair_zero, hq1, hq2,
    ← Real.sqrt_sq (by positivity : 0 ≤ 2 / Real.sqrt 5), div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- At $x = -\sqrt{4 \cdot 2^{1/3} / (3 + 4 \cdot 2^{1/3})}$ and $\phi = 0$ (Figure 2),
the three-tangle vanishes: $\tau(\psi_{x,0}) = 0$. -/
theorem superposGHZW_threeTangle_zero_point :
    threeTangle (superposGHZW
      (-Real.sqrt (4 * (2 : ℝ) ^ ((1 : ℝ) / 3) / (3 + 4 * (2 : ℝ) ^ ((1 : ℝ) / 3)))) 0) = 0 := by
  let c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : c ^ 3 = 2 := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  let x : ℝ := -Real.sqrt (4 * c / (3 + 4 * c))
  have hx_nonpos : x ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hx2 : x ^ 2 = 4 * c / (3 + 4 * c) := by dsimp [x]; rw [neg_sq, Real.sq_sqrt (by positivity)]
  have hden : 3 + 4 * c ≠ 0 := by positivity
  have h1x2 : 1 - x ^ 2 = 3 / (3 + 4 * c) := by rw [hx2]; field_simp; ring
  let s : ℝ := Real.sqrt (1 - x ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 3 / (3 + 4 * c) := by
    dsimp [s]; rw [Real.sq_sqrt (by rw [h1x2]; positivity)]; exact h1x2
  have hdet_aux : cayleyHyperdet (superposGHZW x 0) =
      (x : ℂ) ^ 4 / 4 + 4 * (x : ℂ) * (s : ℂ) ^ 3 / (3 * (Real.sqrt 6 : ℂ)) := by
    rw [cayleyHyperdet_def]
    simp only [superposGHZW_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_true, and_false]
    have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq3 : (Real.sqrt 3 : ℂ)⁻¹ ^ 2 = (1 / 3 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq6 : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 6 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
    trans (x : ℂ) ^ 4 * ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) ^ 2 +
      4 * (x : ℂ) * (s : ℂ) ^ 3 * (Real.sqrt 3 : ℂ)⁻¹ ^ 2 *
        ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)
    · ring
    · rw [hsq2, hsq3, hsq6]; ring
  have hdet : cayleyHyperdet (superposGHZW x 0) =
      (((x ^ 4 / 4 + 4 * x * s ^ 3 / (3 * Real.sqrt 6)) : ℝ) : ℂ) := by
    rw [hdet_aux]; simp
  have hreal_zero : x ^ 4 / 4 + 4 * x * s ^ 3 / (3 * Real.sqrt 6) = 0 := by
    have hrhs_nonneg : 0 ≤ -4 * x * s ^ 3 / (3 * Real.sqrt 6) :=
      div_nonneg (by nlinarith [pow_nonneg hs_nonneg 3]) (by positivity)
    have hsq_eq : (x ^ 4 / 4) ^ 2 = (-4 * x * s ^ 3 / (3 * Real.sqrt 6)) ^ 2 := by
      have hden6 : (3 * Real.sqrt 6) ^ 2 = 54 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [div_pow, div_pow, hden6,
        show (x ^ 4) ^ 2 = (x ^ 2) ^ 4 by ring,
        show (-4 * x * s ^ 3) ^ 2 = 16 * x ^ 2 * (s ^ 2) ^ 3 by ring, hx2, hs2]
      field_simp
      calc 4 * c ^ 3 * 54 = 4 * 2 * 54 := by rw [hc3]
        _ = 3 ^ 3 * 16 := by norm_num
    have heq := (sq_eq_sq₀ (by positivity) hrhs_nonneg).mp hsq_eq
    rw [heq]
    ring
  rw [threeTangle_eq_four_norm_hyperdet, hdet, hreal_zero]
  simp

/-- Shifted biseparable representative
$|\psi'_{a|bc}\rangle := |1\rangle_a \otimes (|01\rangle + |10\rangle)_{bc} / \sqrt{2}$
used in Figure 4 (`fig:toc2`). -/
def psiBisepPrime (a : Fin 3) : ThreeQubitVec :=
  match a with
  | 0 => ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 1 0 1 + ket₃ 1 1 0)
  | 1 => ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 1 1 + ket₃ 1 1 0)
  | 2 => ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 1 1 + ket₃ 1 0 1)

/-- Definitional unfolding of `psiBisepPrime 0`. -/
lemma psiBisepPrime_zero_def :
    psiBisepPrime 0 = ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 1 0 1 + ket₃ 1 1 0) := by
  rfl

/-- Definitional unfolding of `psiBisepPrime 1`. -/
lemma psiBisepPrime_one_def :
    psiBisepPrime 1 = ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 1 1 + ket₃ 1 1 0) := by
  rfl

/-- Definitional unfolding of `psiBisepPrime 2`. -/
lemma psiBisepPrime_two_def :
    psiBisepPrime 2 = ((Real.sqrt 2 : ℂ)⁻¹) • (ket₃ 0 1 1 + ket₃ 1 0 1) := by
  rfl

/-- Superposition family between $|\psi_{\mathrm{W}}\rangle$ and $|\psi'_{a|bc}\rangle$
from Figure 4 (`fig:toc2`):
$|\psi_{a,x}\rangle := \sqrt{1-x^2}|\psi_{\mathrm{W}}\rangle - x|\psi'_{a|bc}\rangle$. -/
def superposWBisep (a : Fin 3) (x : ℝ) : ThreeQubitVec :=
  ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) • psiW - (x : ℂ) • psiBisepPrime a

/-- Definitional unfolding of `superposWBisep`. -/
lemma superposWBisep_def (a : Fin 3) (x : ℝ) :
    superposWBisep a x =
      ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) • psiW - (x : ℂ) • psiBisepPrime a := by
  rfl

/-- $|\psi'_{a|bc}\rangle$ is $\mathrm{LU}$-equivalent to $|\psi_{a|bc}\rangle$ for every
bipartition $a \in \{0, 1, 2\}$. -/
theorem psiBisepPrime_luEquiv_psiBisep (a : Fin 3) : LUEquiv (psiBisepPrime a) (psiBisep a) := by
  let U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ :=
    match a with
    | 0 => ![pauliXUnitary, pauliXUnitary, 1]
    | 1 => ![1, pauliXUnitary, pauliXUnitary]
    | 2 => ![1, pauliXUnitary, pauliXUnitary]
  refine (lUEquiv_iff (psiBisepPrime a) (psiBisep a)).mpr ⟨U, ?_⟩
  refine PiLp.ext fun σ ↦ ?_
  rw [idx₃_eta σ, localAction_idx₃]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiBisepPrime_zero_def, psiBisepPrime_one_def, psiBisepPrime_two_def,
      psiBisep_zero_def, psiBisep_one_def, psiBisep_two_def, ket₃_apply, U, coe_pauliXUnitary,
      Fin.sum_univ_two, funext_iff, Fin.forall_fin_succ]

private lemma superposWBisep_zero_apply (x : ℝ) (i j k : Fin 2) :
    (superposWBisep 0 x).ofLp (idx₃ i j k) =
      let w : ℂ := ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * ((Real.sqrt 3 : ℂ)⁻¹)
      let b : ℂ := -((x : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹))
      if i = 0 ∧ j = 0 ∧ k = 0 then 0
      else if i = 0 ∧ j = 0 ∧ k = 1 then w
      else if i = 0 ∧ j = 1 ∧ k = 0 then w
      else if i = 0 ∧ j = 1 ∧ k = 1 then 0
      else if i = 1 ∧ j = 0 ∧ k = 0 then w
      else if i = 1 ∧ j = 0 ∧ k = 1 then b
      else if i = 1 ∧ j = 1 ∧ k = 0 then b
      else 0 := by
  rw [superposWBisep_def, psiW_def, psiBisepPrime_zero_def]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [funext_iff, Fin.forall_fin_succ]

private lemma permAction_swap_zero_superposWBisep (a : Fin 3) (x : ℝ) :
    permAction (Equiv.swap 0 a) (superposWBisep 0 x) = superposWBisep a x := by
  have h021 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
  refine PiLp.ext fun σ ↦ ?_
  rw [permAction_apply, idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [superposWBisep_def, psiW_def, psiBisepPrime_zero_def, psiBisepPrime_one_def,
      psiBisepPrime_two_def, ket₃_apply, h021, funext_iff, Fin.forall_fin_succ]

/-- Because $|\psi_{\mathrm{W}}\rangle$ and $|\psi'_{a|bc}\rangle$ have disjoint computational-basis
supports and are therefore orthogonal, `superposWBisep a x` is normalized for every $|x| \le 1$. -/
theorem isNormalizedState_superposWBisep (a : Fin 3) {x : ℝ} (hx : |x| ≤ 1) :
    QuantumInformation.IsNormalizedState (superposWBisep a x) := by
  rw [← permAction_swap_zero_superposWBisep a x, isNormalizedState_permAction_iff]
  obtain ⟨hw, hb⟩ := norm_sq_superpos_w_and_b hx 1 norm_one
  have hw' : (|Real.sqrt (1 - x ^ 2)| * |Real.sqrt 3|⁻¹) ^ 2 = (1 - x ^ 2) / 3 := by
    simpa using hw
  have hb' : (|x| * |Real.sqrt 2|⁻¹) ^ 2 = x ^ 2 / 2 := by simpa using hb
  have hsq : ‖superposWBisep 0 x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin3_fin2_max]
    simp only [Fin.sum_univ_two, superposWBisep_zero_apply]
    norm_num
    rw [hw', hb']
    ring
  rw [QuantumInformation.isNormalizedState_iff]
  nlinarith [norm_nonneg (superposWBisep 0 x)]

/-- The superposition family `superposWBisep a x` remains in the closure of class $\mathrm{W}$
($\tau(\psi_{a,x}) = 0$) for every $a \in \{0, 1, 2\}$ and every $x \in \mathbb{R}$. -/
theorem threeTangle_superposWBisep (a : Fin 3) (x : ℝ) :
    threeTangle (superposWBisep a x) = 0 := by
  rw [← permAction_swap_zero_superposWBisep a x, threeTangle_permAction,
    threeTangle_eq_four_norm_hyperdet]
  have hdet : cayleyHyperdet (superposWBisep 0 x) = 0 := by
    rw [cayleyHyperdet_def]
    simp [superposWBisep_zero_apply]
    ring
  rw [hdet, norm_zero, mul_zero]

end Papers.arxiv_2511_07617

end

end
