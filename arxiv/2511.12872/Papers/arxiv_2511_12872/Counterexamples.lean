module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk between two arbitrary graphs with weakly connected bridge", arXiv:2511.12872
   (v2), https://arxiv.org/abs/2511.12872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2511_12872.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Effective Resistance, Exact `K₂ ⋈ K₂` Dynamics, and Peak-Time Counterexamples

Formalizes the parallel effective resistance and asymptotic peak-time floor formula
`asympPeakTime`, solves the exact discrete-time Grover walk dynamics on `K₂ ⋈ K₂`, and proves
both asymptotic and concrete rational counterexamples showing that `asympPeakTime` can fail to be
a local maximum of `t ↦ μ_t(H₂)` even for arbitrarily small `ε > 0`:

1. **Effective resistance and asymptotic peak-time formula**: `parallelResistance` and
   `asympPeakTime`, together with algebraic identities and specialization to `K₂ ⋈ K₂`.
2. **Exact closed-form dynamics and midpoint averaging on `K₂ ⋈ K₂`**: bipartite `(3 + 3)`
   decomposition of the 6-dart evolution operator, exact midpoint identity
   `μ_{2k}(H₂) = (μ_{2k-1}(H₂) + μ_{2k+1}(H₂)) / 2` for all `ε ≥ 0` and `k ≥ 1`, and exact
   trigonometric closed form for `μ_{2m+1}(H₂)` in terms of `θ = arccos (1 / (1 + ε))`.
3. **Strict monotonicity across positive even `asympPeakTime` and counterexamples**: proves
   `arccos (1 / (1 + ε)) < √(2 ε)` for all `ε > 0`, deduces `μ_{2k-1}(H₂) < μ_{2k}(H₂) <
   μ_{2k+1}(H₂)` whenever `asympPeakTime K₂ K₂ ε = 2 k` (`k ≥ 1`), constructs arbitrarily small
   `ε ∈ (0, δ)` where `μ_{τ(ε)}(H₂) < μ_{τ(ε)+1}(H₂)`, and verifies the concrete rational witness
   `ε = 400 / 9801` (`τ(ε) = 10`, `μ_{10}(H₂) < μ_{11}(H₂)`).

## Main declarations

- `Papers.arxiv_2511_12872.parallelResistance`,
  `Papers.arxiv_2511_12872.parallelResistance_def`,
  `Papers.arxiv_2511_12872.parallelResistance_inv`,
  `Papers.arxiv_2511_12872.parallelResistance_eq_mul_div`,
  `Papers.arxiv_2511_12872.parallelResistance_pos`,
  `Papers.arxiv_2511_12872.parallelResistance_self`.
- `Papers.arxiv_2511_12872.asympPeakTime`,
  `Papers.arxiv_2511_12872.asympPeakTime_def`,
  `Papers.arxiv_2511_12872.asympPeakTime_eq_div_sqrt`,
  `Papers.arxiv_2511_12872.asympPeakTime_k2_eq`.
- `Papers.arxiv_2511_12872.findingProb_k2_even_eq_avg`,
  `Papers.arxiv_2511_12872.findingProb_k2_odd_eq`.
- `Papers.arxiv_2511_12872.arccos_one_div_one_add_lt_sqrt`,
  `Papers.arxiv_2511_12872.findingProb_k2_strict_lt_of_even_asympPeakTime`,
  `Papers.arxiv_2511_12872.exists_lt_asympPeakTime_not_local_max`,
  `Papers.arxiv_2511_12872.asympPeakTime_k2_rational_counterexample`.

## Source correspondence

Corresponds to Theorem `\label{thm: periodicity}` (`main.tex:233-243`) of
`main.tex` (`arXiv:2511.12872v2`).

## Formalization Notes

Statement discrepancy in `\label{thm: periodicity}` (`arXiv:2511.12872v2`): the source equates the
exact discrete maximizer `τ(ε)` of `μ_t(H₂)` with the floor formula `asympPeakTime H₁ H₂ ε =
⌊(π / √2) √(R_eff(|A₁|, |A₂|)) ε^{-1/2}⌋` for sufficiently small `ε > 0`. Because both positive
higher-order `O(ε^{3/2})` frequency shifts in `θ(ε)` and discrete step parity affect the integer
maximizer by `O(1)` steps, on `K₂ ⋈ K₂` every `ε > 0` for which `asympPeakTime K₂ K₂ ε` is a
positive even integer `2k` satisfies `μ_{2k-1}(H₂) < μ_{2k}(H₂) < μ_{2k+1}(H₂)`
(`exists_lt_asympPeakTime_not_local_max`, with rational witness `ε = 400 / 9801` giving
`asympPeakTime = 10` and `μ_{10}(H₂) < μ_{11}(H₂)` in `asympPeakTime_k2_rational_counterexample`).
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2511_12872

/-! ### 1. Effective Resistance and Asymptotic Peak-Time Formula -/

section EffectiveResistance

/-- Parallel effective resistance `(a⁻¹ + b⁻¹)⁻¹` of two resistances `a, b : ℝ`. -/
noncomputable def parallelResistance (a b : ℝ) : ℝ :=
  (a⁻¹ + b⁻¹)⁻¹

/-- Definitional expansion of `parallelResistance`. -/
@[simp]
theorem parallelResistance_def (a b : ℝ) :
    parallelResistance a b = (a⁻¹ + b⁻¹)⁻¹ := rfl

/-- For nonzero `a` and `b`, `parallelResistance a b = a * b / (a + b)`. -/
theorem parallelResistance_eq_mul_div {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    parallelResistance a b = a * b / (a + b) := by
  rw [parallelResistance_def, inv_add_inv ha hb, inv_div]

/-- For nonzero `a` and `b` with `a + b ≠ 0`, `(parallelResistance a b)⁻¹ = a⁻¹ + b⁻¹`. -/
theorem parallelResistance_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    (parallelResistance a b)⁻¹ = a⁻¹ + b⁻¹ := by
  have hsum : a⁻¹ + b⁻¹ ≠ 0 := by
    rw [inv_add_inv ha hb]
    exact div_ne_zero hab (mul_ne_zero ha hb)
  rw [parallelResistance_def]
  exact inv_eq_of_mul_eq_one_right (inv_mul_cancel₀ hsum)

/-- Parallel effective resistance of strictly positive resistances is strictly positive. -/
theorem parallelResistance_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < parallelResistance a b := by
  rw [parallelResistance_def]
  exact inv_pos.mpr (add_pos (inv_pos.mpr ha) (inv_pos.mpr hb))

/-- Equal nonzero parallel resistances halve the resistance: `parallelResistance a a = a / 2`. -/
theorem parallelResistance_self {a : ℝ} (ha : a ≠ 0) :
    parallelResistance a a = a / 2 := by
  rw [parallelResistance_eq_mul_div ha ha, ← two_mul, mul_div_mul_right a 2 ha]

/-- Asymptotic peak-time floor formula
`⌊(π / √2) √(parallelResistance |A₁| |A₂|) ε^{-1/2}⌋` for the first pulsation peak on `H₂`. -/
noncomputable def asympPeakTime {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) [DecidableRel H₁.Adj]
    (H₂ : SimpleGraph V₂) [DecidableRel H₂.Adj] (ε : ℝ) : ℕ :=
  Nat.floor ((Real.pi / Real.sqrt 2) *
    Real.sqrt (parallelResistance (Fintype.card H₁.Dart : ℝ) (Fintype.card H₂.Dart : ℝ)) *
    ε ^ (-(1 / 2 : ℝ)))

/-- Definitional expansion of `asympPeakTime`. -/
theorem asympPeakTime_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) [DecidableRel H₁.Adj]
    (H₂ : SimpleGraph V₂) [DecidableRel H₂.Adj] (ε : ℝ) :
    asympPeakTime H₁ H₂ ε =
      Nat.floor ((Real.pi / Real.sqrt 2) *
        Real.sqrt (parallelResistance (Fintype.card H₁.Dart : ℝ) (Fintype.card H₂.Dart : ℝ)) *
        ε ^ (-(1 / 2 : ℝ))) := rfl

/-- For `0 < ε`, `asympPeakTime H₁ H₂ ε` rewrites `ε ^ (-1/2)` as division by `√(2 ε)`. -/
theorem asympPeakTime_eq_div_sqrt {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) [DecidableRel H₁.Adj]
    (H₂ : SimpleGraph V₂) [DecidableRel H₂.Adj] {ε : ℝ} (hε : 0 < ε) :
    asympPeakTime H₁ H₂ ε =
      Nat.floor (Real.pi *
        Real.sqrt (parallelResistance (Fintype.card H₁.Dart : ℝ) (Fintype.card H₂.Dart : ℝ)) /
        Real.sqrt (2 * ε)) := by
  rw [asympPeakTime_def, Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul zero_le_two]
  congr 1
  ring

private def dart01 : (⊤ : SimpleGraph (Fin 2)).Dart := ⟨(0, 1), by decide⟩
private def dart10 : (⊤ : SimpleGraph (Fin 2)).Dart := ⟨(1, 0), by decide⟩

private lemma dart_top_fin_two_cases (d : (⊤ : SimpleGraph (Fin 2)).Dart) :
    d = dart01 ∨ d = dart10 := by
  rcases d with ⟨⟨u, v⟩, hadj⟩
  fin_cases u <;> fin_cases v
  · exact False.elim (hadj rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hadj rfl)

private lemma dart01_ne_dart10 : dart01 ≠ dart10 := by
  intro h
  exact Fin.zero_ne_one (congrArg (fun d ↦ d.fst) h)

private lemma univ_dart_top_fin_two :
    (Finset.univ : Finset (⊤ : SimpleGraph (Fin 2)).Dart) = {dart01, dart10} := by
  ext d
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact dart_top_fin_two_cases d

private lemma sum_dart_top_fin_two {α : Type*} [AddCommMonoid α]
    (f : (⊤ : SimpleGraph (Fin 2)).Dart → α) :
    (∑ d : (⊤ : SimpleGraph (Fin 2)).Dart, f d) = f dart01 + f dart10 := by
  rw [univ_dart_top_fin_two, Finset.sum_pair dart01_ne_dart10]

private lemma card_dart_top_fin_two :
    Fintype.card (⊤ : SimpleGraph (Fin 2)).Dart = 2 := by
  rw [Fintype.card, univ_dart_top_fin_two, Finset.card_pair dart01_ne_dart10]

/-- On `K₂ ⋈ K₂`, `|A₁| = |A₂| = 2` gives `R_eff(2, 2) = 1` and
`asympPeakTime K₂ K₂ ε = ⌊π / √(2 ε)⌋` for every `0 < ε`. -/
theorem asympPeakTime_k2_eq {ε : ℝ} (hε : 0 < ε) :
    asympPeakTime (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) ε =
      Nat.floor (Real.pi / Real.sqrt (2 * ε)) := by
  rw [asympPeakTime_eq_div_sqrt _ _ hε, card_dart_top_fin_two, Nat.cast_ofNat]
  have hpr : parallelResistance (2 : ℝ) 2 = 1 := by
    rw [parallelResistance_self two_ne_zero, div_self two_ne_zero]
  rw [hpr, Real.sqrt_one, mul_one]

end EffectiveResistance

/-! ### 2. Exact Closed-Form Dynamics and Midpoint Identity on `K₂ ⋈ K₂` -/

section K2Dynamics

private abbrev k2Graph : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  bridgeGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0

private def k2Equiv : k2Graph.Dart ≃
    (⊤ : SimpleGraph (Fin 2)).Dart ⊕ (⊤ : SimpleGraph (Fin 2)).Dart ⊕ Bool :=
  bridgeDartEquiv (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0

private def da₁ : k2Graph.Dart := k2Equiv.symm (.inl dart01)
private def da₂ : k2Graph.Dart := k2Equiv.symm (.inl dart10)
private def db₁ : k2Graph.Dart := k2Equiv.symm (.inr (.inl dart01))
private def db₂ : k2Graph.Dart := k2Equiv.symm (.inr (.inl dart10))
private def de₁ : k2Graph.Dart := k2Equiv.symm (.inr (.inr true))
private def de₂ : k2Graph.Dart := k2Equiv.symm (.inr (.inr false))

private lemma sum_k2Dart {α : Type*} [AddCommMonoid α] (f : k2Graph.Dart → α) :
    (∑ d : k2Graph.Dart, f d) =
      f da₁ + f da₂ + (f db₁ + f db₂ + (f de₁ + f de₂)) := by
  rw [Fintype.sum_equiv k2Equiv f (fun y ↦ f (k2Equiv.symm y))
    (fun d ↦ by simp only [k2Equiv, Equiv.symm_apply_apply])]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool,
    sum_dart_top_fin_two, sum_dart_top_fin_two]
  rfl

private noncomputable def k2RealMat (ε : ℝ) : Matrix k2Graph.Dart k2Graph.Dart ℝ :=
  k2Graph.weightedGroverRealMatrix
    (bridgeWeight (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε)

private noncomputable def k2RealInit : k2Graph.Dart → ℝ :=
  fun a ↦
    match k2Equiv a with
    | .inl _ => (Real.sqrt 2)⁻¹
    | .inr _ => 0

private noncomputable def k2RealState (ε : ℝ) (t : ℕ) : k2Graph.Dart → ℝ :=
  (k2RealMat ε ^ t) *ᵥ k2RealInit

private lemma k2RealState_succ (ε : ℝ) (t : ℕ) :
    k2RealState ε (t + 1) = k2RealMat ε *ᵥ k2RealState ε t := by
  rw [k2RealState, pow_succ', ← Matrix.mulVec_mulVec]
  rfl

private lemma bridgeEvolution_pow_mulVec_k2 (ε : ℝ) (t : ℕ) (a : k2Graph.Dart) :
    ((bridgeEvolution (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε ^ t) *ᵥ
        (initialState (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).ofLp) a =
      (k2RealState ε t a : ℂ) := by
  induction t generalizing a with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, k2RealState, initialState_def, WithLp.ofLp_toLp,
      card_dart_top_fin_two, Nat.cast_ofNat, k2RealInit, k2Equiv]
    cases bridgeDartEquiv (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 a <;> simp
  | succ t ih =>
    have hih : (bridgeEvolution (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε ^ t) *ᵥ
        (initialState (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0).ofLp =
        fun b ↦ (k2RealState ε t b : ℂ) := funext ih
    rw [pow_succ', ← Matrix.mulVec_mulVec, hih, k2RealState_succ]
    simp only [Matrix.mulVec, dotProduct, bridgeEvolution_def,
      SimpleGraph.weightedGroverMatrix_apply, k2RealMat]
    push_cast
    rfl

private lemma findingProb_k2_two (ε : ℝ) (t : ℕ) :
    findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 t =
      k2RealState ε t db₁ ^ 2 + k2RealState ε t db₂ ^ 2 := by
  rw [findingProb_two_eq_sum, sum_dart_top_fin_two]
  simp only [bridgeEvolution_pow_mulVec_k2, Complex.normSq_ofReal, ← sq]
  rfl

private lemma degree_top_fin_two (u : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree u = 1 := by
  fin_cases u <;> decide

private lemma dart01_fst : dart01.fst = 0 := rfl
private lemma dart10_fst : dart10.fst = 1 := rfl

private lemma k2TransProb_da₁ (ε : ℝ) :
    k2Graph.weightedTransProb
      (bridgeWeight (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε) da₁ =
      1 / (1 + ε) := by
  rw [← bridgeTransProb_def, da₁, k2Equiv, bridgeTransProb_symm_inl, dart01_fst,
    degree_top_fin_two]
  simp

private lemma k2TransProb_da₂ (ε : ℝ) :
    k2Graph.weightedTransProb
      (bridgeWeight (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε) da₂ = 1 := by
  rw [← bridgeTransProb_def, da₂, k2Equiv, bridgeTransProb_symm_inl, dart10_fst,
    degree_top_fin_two]
  simp

private lemma k2TransProb_db₁ (ε : ℝ) :
    k2Graph.weightedTransProb
      (bridgeWeight (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε) db₁ =
      1 / (1 + ε) := by
  rw [← bridgeTransProb_def, db₁, k2Equiv, bridgeTransProb_symm_inr_inl, dart01_fst,
    degree_top_fin_two]
  simp

private lemma k2TransProb_db₂ (ε : ℝ) :
    k2Graph.weightedTransProb
      (bridgeWeight (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε) db₂ = 1 := by
  rw [← bridgeTransProb_def, db₂, k2Equiv, bridgeTransProb_symm_inr_inl, dart10_fst,
    degree_top_fin_two]
  simp

private lemma k2TransProb_de₁ (ε : ℝ) :
    k2Graph.weightedTransProb
      (bridgeWeight (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε) de₁ =
      ε / (1 + ε) := by
  rw [← bridgeTransProb_def, de₁, k2Equiv, bridgeTransProb_symm_inr_inr_true,
    degree_top_fin_two]
  simp

private lemma k2TransProb_de₂ (ε : ℝ) :
    k2Graph.weightedTransProb
      (bridgeWeight (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε) de₂ =
      ε / (1 + ε) := by
  rw [← bridgeTransProb_def, de₂, k2Equiv, bridgeTransProb_symm_inr_inr_false,
    degree_top_fin_two]
  simp

private lemma k2RealMat_zero_of_snd_ne {ε : ℝ}
    {a b : k2Graph.Dart} (hne : b.snd ≠ a.fst) :
    k2RealMat ε a b = 0 := by
  have hsymm : a ≠ b.symm := fun h ↦ hne (by rw [h]; rfl)
  rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply]
  simp only [hsymm, hne, ↓reduceIte]

private lemma two_sqrt_inv_sq {ε : ℝ} (hε : 0 ≤ ε) :
    2 * Real.sqrt (1 / (1 + ε)) * Real.sqrt (1 / (1 + ε)) - 1 = (1 - ε) / (1 + ε) := by
  have h1p : 0 < 1 + ε := by linarith
  rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

private lemma two_sqrt_eps_sq {ε : ℝ} (hε : 0 ≤ ε) :
    2 * Real.sqrt (ε / (1 + ε)) * Real.sqrt (ε / (1 + ε)) - 1 = -((1 - ε) / (1 + ε)) := by
  have h1p : 0 < 1 + ε := by linarith
  rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

private lemma two_sqrt_inv_mul_eps {ε : ℝ} (hε : 0 ≤ ε) :
    2 * Real.sqrt (1 / (1 + ε)) * Real.sqrt (ε / (1 + ε)) = 2 * Real.sqrt ε / (1 + ε) := by
  have h1p : 0 < 1 + ε := by linarith
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div hε]
  calc 2 * (1 / Real.sqrt (1 + ε)) * (Real.sqrt ε / Real.sqrt (1 + ε))
      = 2 * Real.sqrt ε / (Real.sqrt (1 + ε) * Real.sqrt (1 + ε)) := by ring
    _ = 2 * Real.sqrt ε / (1 + ε) := by rw [Real.mul_self_sqrt h1p.le]

private lemma k2RealMat_mulVec_da₂ (ε : ℝ) (v : k2Graph.Dart → ℝ) :
    (k2RealMat ε *ᵥ v) da₂ = v da₁ := by
  rw [Matrix.mulVec, dotProduct, sum_k2Dart,
    k2RealMat_zero_of_snd_ne (by decide : da₂.snd ≠ da₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₁.snd ≠ da₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₂.snd ≠ da₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : de₁.snd ≠ da₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : de₂.snd ≠ da₂.fst)]
  have hsymm : da₁.symm = da₂ := SimpleGraph.Dart.ext _ _ rfl
  have hentry : k2RealMat ε da₂ da₁ = 1 := by
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm]
    simp only [↓reduceIte, k2TransProb_da₂]
    norm_num
  rw [hentry]
  ring

private lemma k2RealMat_mulVec_db₂ (ε : ℝ) (v : k2Graph.Dart → ℝ) :
    (k2RealMat ε *ᵥ v) db₂ = v db₁ := by
  rw [Matrix.mulVec, dotProduct, sum_k2Dart,
    k2RealMat_zero_of_snd_ne (by decide : da₁.snd ≠ db₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : da₂.snd ≠ db₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₂.snd ≠ db₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : de₁.snd ≠ db₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : de₂.snd ≠ db₂.fst)]
  have hsymm : db₁.symm = db₂ := SimpleGraph.Dart.ext _ _ rfl
  have hentry : k2RealMat ε db₂ db₁ = 1 := by
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm]
    simp only [↓reduceIte, k2TransProb_db₂]
    norm_num
  rw [hentry]
  ring

private lemma k2RealMat_mulVec_da₁ {ε : ℝ} (hε : 0 ≤ ε) (v : k2Graph.Dart → ℝ) :
    (k2RealMat ε *ᵥ v) da₁ =
      ((1 - ε) / (1 + ε)) * v da₂ + (2 * Real.sqrt ε / (1 + ε)) * v de₂ := by
  rw [Matrix.mulVec, dotProduct, sum_k2Dart,
    k2RealMat_zero_of_snd_ne (by decide : da₁.snd ≠ da₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₁.snd ≠ da₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₂.snd ≠ da₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : de₁.snd ≠ da₁.fst)]
  have hsymm₁ : da₂.symm = da₁ := SimpleGraph.Dart.ext _ _ rfl
  have hsymm₂ : de₂.symm = de₁ := SimpleGraph.Dart.ext _ _ rfl
  have h1 : k2RealMat ε da₁ da₂ = (1 - ε) / (1 + ε) := by
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm₁]
    simp only [↓reduceIte, k2TransProb_da₁, two_sqrt_inv_sq hε]
  have h2 : k2RealMat ε da₁ de₂ = 2 * Real.sqrt ε / (1 + ε) := by
    have hsnd : de₂.snd = da₁.fst := rfl
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm₂]
    simp only [show da₁ ≠ de₁ by decide, hsnd, ↓reduceIte,
      k2TransProb_da₁, k2TransProb_de₁, two_sqrt_inv_mul_eps hε]
  rw [h1, h2]
  ring

private lemma k2RealMat_mulVec_de₁ {ε : ℝ} (hε : 0 ≤ ε) (v : k2Graph.Dart → ℝ) :
    (k2RealMat ε *ᵥ v) de₁ =
      (2 * Real.sqrt ε / (1 + ε)) * v da₂ - ((1 - ε) / (1 + ε)) * v de₂ := by
  rw [Matrix.mulVec, dotProduct, sum_k2Dart,
    k2RealMat_zero_of_snd_ne (by decide : da₁.snd ≠ de₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₁.snd ≠ de₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₂.snd ≠ de₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : de₁.snd ≠ de₁.fst)]
  have hsymm₁ : da₂.symm = da₁ := SimpleGraph.Dart.ext _ _ rfl
  have hsymm₂ : de₂.symm = de₁ := SimpleGraph.Dart.ext _ _ rfl
  have h1 : k2RealMat ε de₁ da₂ = 2 * Real.sqrt ε / (1 + ε) := by
    have hsnd : da₂.snd = de₁.fst := rfl
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm₁]
    simp only [show de₁ ≠ da₁ by decide, hsnd, ↓reduceIte, k2TransProb_de₁, k2TransProb_da₁]
    rw [mul_assoc, mul_comm (Real.sqrt (ε / (1 + ε))), ← mul_assoc, two_sqrt_inv_mul_eps hε]
  have h2 : k2RealMat ε de₁ de₂ = -((1 - ε) / (1 + ε)) := by
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm₂]
    simp only [↓reduceIte, k2TransProb_de₁, two_sqrt_eps_sq hε]
  rw [h1, h2]
  ring

private lemma k2RealMat_mulVec_db₁ {ε : ℝ} (hε : 0 ≤ ε) (v : k2Graph.Dart → ℝ) :
    (k2RealMat ε *ᵥ v) db₁ =
      (2 * Real.sqrt ε / (1 + ε)) * v de₁ + ((1 - ε) / (1 + ε)) * v db₂ := by
  rw [Matrix.mulVec, dotProduct, sum_k2Dart,
    k2RealMat_zero_of_snd_ne (by decide : da₁.snd ≠ db₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : da₂.snd ≠ db₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₁.snd ≠ db₁.fst),
    k2RealMat_zero_of_snd_ne (by decide : de₂.snd ≠ db₁.fst)]
  have hsymm₁ : db₂.symm = db₁ := SimpleGraph.Dart.ext _ _ rfl
  have hsymm₂ : de₁.symm = de₂ := SimpleGraph.Dart.ext _ _ rfl
  have h1 : k2RealMat ε db₁ db₂ = (1 - ε) / (1 + ε) := by
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm₁]
    simp only [↓reduceIte, k2TransProb_db₁, two_sqrt_inv_sq hε]
  have h2 : k2RealMat ε db₁ de₁ = 2 * Real.sqrt ε / (1 + ε) := by
    have hsnd : de₁.snd = db₁.fst := rfl
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm₂]
    simp only [show db₁ ≠ de₂ by decide, hsnd, ↓reduceIte,
      k2TransProb_db₁, k2TransProb_de₂, two_sqrt_inv_mul_eps hε]
  rw [h1, h2]
  ring

private lemma k2RealMat_mulVec_de₂ {ε : ℝ} (hε : 0 ≤ ε) (v : k2Graph.Dart → ℝ) :
    (k2RealMat ε *ᵥ v) de₂ =
      -((1 - ε) / (1 + ε)) * v de₁ + (2 * Real.sqrt ε / (1 + ε)) * v db₂ := by
  rw [Matrix.mulVec, dotProduct, sum_k2Dart,
    k2RealMat_zero_of_snd_ne (by decide : da₁.snd ≠ de₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : da₂.snd ≠ de₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : db₁.snd ≠ de₂.fst),
    k2RealMat_zero_of_snd_ne (by decide : de₂.snd ≠ de₂.fst)]
  have hsymm₁ : db₂.symm = db₁ := SimpleGraph.Dart.ext _ _ rfl
  have hsymm₂ : de₁.symm = de₂ := SimpleGraph.Dart.ext _ _ rfl
  have h1 : k2RealMat ε de₂ db₂ = 2 * Real.sqrt ε / (1 + ε) := by
    have hsnd : db₂.snd = de₂.fst := rfl
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm₁]
    simp only [show de₂ ≠ db₁ by decide, hsnd, ↓reduceIte, k2TransProb_de₂, k2TransProb_db₁]
    rw [mul_assoc, mul_comm (Real.sqrt (ε / (1 + ε))), ← mul_assoc, two_sqrt_inv_mul_eps hε]
  have h2 : k2RealMat ε de₂ de₁ = -((1 - ε) / (1 + ε)) := by
    rw [k2RealMat, SimpleGraph.weightedGroverRealMatrix_apply, hsymm₂]
    simp only [↓reduceIte, k2TransProb_de₂, two_sqrt_eps_sq hε]
  rw [h1, h2]
  ring

private noncomputable def k2EvenVec (ε : ℝ) (t : ℕ) : ℝ × ℝ × ℝ :=
  (k2RealState ε t da₁, k2RealState ε t de₁, k2RealState ε t db₂)

private noncomputable def k2OddVec (ε : ℝ) (t : ℕ) : ℝ × ℝ × ℝ :=
  (k2RealState ε t da₂, k2RealState ε t de₂, k2RealState ε t db₁)

private noncomputable def k2MapE (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (((1 - ε) / (1 + ε)) * p.1 + (2 * Real.sqrt ε / (1 + ε)) * p.2.1,
    (2 * Real.sqrt ε / (1 + ε)) * p.1 - ((1 - ε) / (1 + ε)) * p.2.1,
    p.2.2)

private noncomputable def k2MapO (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1,
    -((1 - ε) / (1 + ε)) * p.2.1 + (2 * Real.sqrt ε / (1 + ε)) * p.2.2,
    (2 * Real.sqrt ε / (1 + ε)) * p.2.1 + ((1 - ε) / (1 + ε)) * p.2.2)

private lemma k2EvenVec_succ {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) :
    k2EvenVec ε (t + 1) = k2MapE ε (k2OddVec ε t) := by
  simp only [k2EvenVec, k2RealState_succ, k2RealMat_mulVec_da₁ hε, k2RealMat_mulVec_de₁ hε,
    k2RealMat_mulVec_db₂, k2MapE, k2OddVec]

private lemma k2OddVec_succ {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) :
    k2OddVec ε (t + 1) = k2MapO ε (k2EvenVec ε t) := by
  simp only [k2OddVec, k2RealState_succ, k2RealMat_mulVec_da₂, k2RealMat_mulVec_de₂ hε,
    k2RealMat_mulVec_db₁ hε, k2MapO, k2EvenVec]

private lemma k2EvenVec_zero (ε : ℝ) :
    k2EvenVec ε 0 = ((Real.sqrt 2)⁻¹, 0, 0) := by
  simp [k2EvenVec, k2RealState, k2RealInit, da₁, de₁, db₂]

private lemma k2OddVec_zero (ε : ℝ) :
    k2OddVec ε 0 = ((Real.sqrt 2)⁻¹, 0, 0) := by
  simp [k2OddVec, k2RealState, k2RealInit, da₂, de₂, db₁]

private lemma k2_bipartite_stutter {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    k2OddVec ε (2 * k + 1) = k2OddVec ε (2 * k) ∧
      k2EvenVec ε (2 * k + 2) = k2EvenVec ε (2 * k + 1) := by
  induction k with
  | zero =>
    have h1 : k2OddVec ε 1 = k2OddVec ε 0 := by
      rw [k2OddVec_succ hε 0, k2EvenVec_zero, k2OddVec_zero, k2MapO]
      ext <;> simp
    exact ⟨h1, by rw [k2EvenVec_succ hε 1, h1, ← k2EvenVec_succ hε 0]⟩
  | succ k ih =>
    have h1 : k2OddVec ε (2 * (k + 1) + 1) = k2OddVec ε (2 * (k + 1)) := by
      calc k2OddVec ε (2 * k + 2 + 1)
          = k2MapO ε (k2EvenVec ε (2 * k + 2)) := k2OddVec_succ hε (2 * k + 2)
        _ = k2MapO ε (k2EvenVec ε (2 * k + 1)) := by rw [ih.2]
        _ = k2OddVec ε (2 * k + 2) := (k2OddVec_succ hε (2 * k + 1)).symm
    exact ⟨h1, by rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring,
      k2EvenVec_succ hε, h1, ← k2EvenVec_succ hε]⟩

private lemma findingProb_k2_two_odd {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * m + 1) =
      2 * k2RealState ε (2 * m) db₁ ^ 2 := by
  have hod : k2RealState ε (2 * m + 1) db₁ = k2RealState ε (2 * m) db₁ :=
    congrArg (fun p ↦ p.2.2) (k2_bipartite_stutter hε m).1
  have hev : k2RealState ε (2 * m + 1) db₂ = k2RealState ε (2 * m) db₁ :=
    congrArg (fun p ↦ p.2.2) (k2EvenVec_succ hε (2 * m))
  rw [findingProb_k2_two, hod, hev]
  ring

private lemma findingProb_k2_two_even_succ {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * m + 2) =
      k2RealState ε (2 * m) db₁ ^ 2 + k2RealState ε (2 * m + 2) db₁ ^ 2 := by
  have hod : k2RealState ε (2 * m + 1) db₁ = k2RealState ε (2 * m) db₁ :=
    congrArg (fun p ↦ p.2.2) (k2_bipartite_stutter hε m).1
  have hev : k2RealState ε (2 * m + 2) db₂ = k2RealState ε (2 * m + 1) db₁ :=
    congrArg (fun p ↦ p.2.2) (k2EvenVec_succ hε (2 * m + 1))
  rw [findingProb_k2_two, hev, hod, add_comm]

/-- Exact midpoint averaging identity on `K₂ ⋈ K₂`: for every `0 ≤ ε` and `1 ≤ k`,
`μ_{2k}(H₂) = (μ_{2k-1}(H₂) + μ_{2k+1}(H₂)) / 2`. -/
theorem findingProb_k2_even_eq_avg {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * k) =
      (findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * k - 1) +
        findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * k + 1)) /
        2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h_prev : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h_curr : 2 * (m + 1) = 2 * m + 2 := by ring
  have h_next : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by ring
  rw [h_prev, h_curr, h_next, findingProb_k2_two_even_succ hε m, findingProb_k2_two_odd hε m,
    findingProb_k2_two_odd hε (m + 1), ← h_curr]
  ring

private noncomputable def k2Step (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  k2MapO ε (k2MapE ε p)

private lemma k2OddVec_add_two {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) :
    k2OddVec ε (t + 2) = k2Step ε (k2OddVec ε t) := by
  rw [k2OddVec_succ hε (t + 1), k2EvenVec_succ hε t, k2Step]

private lemma k2Step_add (ε : ℝ) (p q : ℝ × ℝ × ℝ) :
    k2Step ε (p + q) = k2Step ε p + k2Step ε q := by
  ext <;> simp only [k2Step, k2MapO, k2MapE, Prod.fst_add, Prod.snd_add] <;> ring

private lemma k2Step_smul (ε r : ℝ) (p : ℝ × ℝ × ℝ) :
    k2Step ε (r • p) = r • k2Step ε p := by
  ext <;> simp only [k2Step, k2MapO, k2MapE, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma cos_arccos_k2 {ε : ℝ} (hε : 0 < ε) :
    Real.cos (Real.arccos (1 / (1 + ε))) = 1 / (1 + ε) :=
  Real.cos_arccos (by linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 1 + ε)])
    (div_le_self zero_le_one (by linarith))

private lemma sin_arccos_k2 {ε : ℝ} (hε : 0 < ε) :
    Real.sin (Real.arccos (1 / (1 + ε))) = Real.sqrt (ε * (2 + ε)) / (1 + ε) := by
  have h1p : 0 < 1 + ε := by linarith
  rw [Real.sin_arccos]
  have hsq : 1 - (1 / (1 + ε)) ^ 2 = ε * (2 + ε) / (1 + ε) ^ 2 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq h1p.le]

private lemma cos_two_arccos_k2 {ε : ℝ} (hε : 0 < ε) :
    Real.cos (2 * Real.arccos (1 / (1 + ε))) = (1 - 2 * ε - ε ^ 2) / (1 + ε) ^ 2 := by
  rw [Real.cos_two_mul, cos_arccos_k2 hε]
  field_simp
  ring

private lemma sin_two_arccos_k2 {ε : ℝ} (hε : 0 < ε) :
    Real.sin (2 * Real.arccos (1 / (1 + ε))) =
      2 * Real.sqrt ε * Real.sqrt (2 + ε) / (1 + ε) ^ 2 := by
  have h1p : (1 : ℝ) + ε ≠ 0 := by linarith
  rw [Real.sin_two_mul, sin_arccos_k2 hε, cos_arccos_k2 hε, Real.sqrt_mul hε.le]
  field_simp

private lemma k2Step_w0 {ε : ℝ} (hε : 0 < ε) :
    k2Step ε ((1 : ℝ), Real.sqrt ε, (1 : ℝ)) = ((1 : ℝ), Real.sqrt ε, (1 : ℝ)) := by
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have h1p : (1 : ℝ) + ε ≠ 0 := by linarith
  ext <;> simp only [k2Step, k2MapO, k2MapE] <;>
    field_simp <;> ring_nf <;> (repeat rw [hs2]) <;> ring

private lemma k2Step_w1 {ε : ℝ} (hε : 0 < ε) :
    let θ := Real.arccos (1 / (1 + ε))
    let r := Real.sqrt (2 + ε)
    k2Step ε ((1 : ℝ), (0 : ℝ), (-1 : ℝ)) =
      Real.cos (2 * θ) • ((1 : ℝ), (0 : ℝ), (-1 : ℝ)) +
        Real.sin (2 * θ) • (r⁻¹ • (Real.sqrt ε, (-2 : ℝ), Real.sqrt ε)) := by
  intro θ r
  have hcos := cos_two_arccos_k2 hε
  have hsin := sin_two_arccos_k2 hε
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hr_ne : Real.sqrt (2 + ε) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have h1p : (1 : ℝ) + ε ≠ 0 := by linarith
  ext <;>
    simp only [θ, r, k2Step, k2MapO, k2MapE, hcos, hsin, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> ring_nf <;> (repeat rw [hs2]) <;> ring

private lemma k2Step_w2 {ε : ℝ} (hε : 0 < ε) :
    let θ := Real.arccos (1 / (1 + ε))
    let r := Real.sqrt (2 + ε)
    k2Step ε (r⁻¹ • (Real.sqrt ε, (-2 : ℝ), Real.sqrt ε)) =
      (-Real.sin (2 * θ)) • ((1 : ℝ), (0 : ℝ), (-1 : ℝ)) +
        Real.cos (2 * θ) • (r⁻¹ • (Real.sqrt ε, (-2 : ℝ), Real.sqrt ε)) := by
  intro θ r
  have hcos := cos_two_arccos_k2 hε
  have hsin := sin_two_arccos_k2 hε
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hr_ne : Real.sqrt (2 + ε) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr2 : Real.sqrt (2 + ε) ^ 2 = 2 + ε := Real.sq_sqrt (by linarith)
  have h1p : (1 : ℝ) + ε ≠ 0 := by linarith
  ext <;>
    simp only [θ, r, k2Step, k2MapO, k2MapE, hcos, hsin, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> ring_nf <;> (repeat rw [hs2]) <;> (repeat rw [hr2]) <;> ring

private lemma k2OddVec_two_mul {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    let θ := Real.arccos (1 / (1 + ε))
    let r := Real.sqrt (2 + ε)
    let w₀ : ℝ × ℝ × ℝ := (1, Real.sqrt ε, 1)
    let w₁ : ℝ × ℝ × ℝ := (1, 0, -1)
    let w₂ : ℝ × ℝ × ℝ := r⁻¹ • (Real.sqrt ε, -2, Real.sqrt ε)
    let b := (2 * Real.sqrt 2)⁻¹
    let d := Real.sqrt ε / (2 * Real.sqrt 2 * r)
    k2OddVec ε (2 * m) =
      (Real.sqrt 2 * (2 + ε))⁻¹ • w₀ +
        (b * Real.cos (2 * m * θ) - d * Real.sin (2 * m * θ)) • w₁ +
        (b * Real.sin (2 * m * θ) + d * Real.cos (2 * m * θ)) • w₂ := by
  intro θ r w₀ w₁ w₂ b d
  induction m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero,
      k2OddVec_zero]
    have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hr_ne : Real.sqrt (2 + ε) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hr2 : Real.sqrt (2 + ε) ^ 2 = 2 + ε := Real.sq_sqrt (by linarith)
    have h2p : (2 : ℝ) + ε ≠ 0 := by linarith
    ext <;>
      simp only [r, w₀, w₁, w₂, b, d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
      field_simp <;> ring_nf <;> (repeat rw [hs2]) <;> (repeat rw [hr2]) <;> ring
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, k2OddVec_add_two hε.le, ih,
      k2Step_add, k2Step_add, k2Step_smul, k2Step_smul, k2Step_smul,
      k2Step_w0 hε, k2Step_w1 hε, k2Step_w2 hε]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show 2 * ((m : ℝ) + 1) * θ = 2 * (m : ℝ) * θ + 2 * θ by ring,
      Real.cos_add, Real.sin_add]
    ext <;>
      simp only [w₀, w₁, w₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
      ring

private lemma k2RealState_db₁_two_mul {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    k2RealState ε (2 * m) db₁ =
      (Real.sqrt 2 * (1 + ε) / (2 + ε)) * Real.sin (m * Real.arccos (1 / (1 + ε))) *
        Real.sin ((m + 1) * Real.arccos (1 / (1 + ε))) := by
  set θ := Real.arccos (1 / (1 + ε))
  have hvec := congrArg (fun p ↦ p.2.2) (k2OddVec_two_mul hε m)
  dsimp only [k2OddVec] at hvec
  rw [hvec]
  set r := Real.sqrt (2 + ε)
  set q := Real.sqrt ε
  have hq : q ^ 2 = ε := Real.sq_sqrt hε.le
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr_sq : r ^ 2 = 2 + ε := Real.sq_sqrt (by linarith)
  have hr3 : r ^ 3 = r * (2 + ε) := by rw [pow_succ, hr_sq, mul_comm]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h2p : (2 : ℝ) + ε ≠ 0 := by linarith
  have halg :
      (Real.sqrt 2 * (2 + ε))⁻¹ * 1 +
        (((2 * Real.sqrt 2)⁻¹ * Real.cos (2 * (m : ℝ) * θ) -
            q / (2 * Real.sqrt 2 * r) * Real.sin (2 * (m : ℝ) * θ)) * (-1)) +
        (((2 * Real.sqrt 2)⁻¹ * Real.sin (2 * (m : ℝ) * θ) +
            q / (2 * Real.sqrt 2 * r) * Real.cos (2 * (m : ℝ) * θ)) * (r⁻¹ * q)) =
      (1 - Real.cos (2 * (m : ℝ) * θ) + q * r * Real.sin (2 * (m : ℝ) * θ)) /
        (Real.sqrt 2 * (2 + ε)) := by
    field_simp
    ring_nf
    simp only [hq, hr_sq, hr3]
    ring
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  change (Real.sqrt 2 * (2 + ε))⁻¹ * 1 +
      (((2 * Real.sqrt 2)⁻¹ * Real.cos (2 * (m : ℝ) * θ) -
          q / (2 * Real.sqrt 2 * r) * Real.sin (2 * (m : ℝ) * θ)) * (-1)) +
      (((2 * Real.sqrt 2)⁻¹ * Real.sin (2 * (m : ℝ) * θ) +
          q / (2 * Real.sqrt 2 * r) * Real.cos (2 * (m : ℝ) * θ)) * (r⁻¹ * q)) = _
  rw [halg]
  have h1p : 0 < 1 + ε := by linarith
  have hcos : (1 + ε) * Real.cos θ = 1 := by
    rw [cos_arccos_k2 hε]
    exact mul_one_div_cancel h1p.ne'
  have hsin : (1 + ε) * Real.sin θ = q * r := by
    rw [sin_arccos_k2 hε, Real.sqrt_mul hε.le]
    exact mul_div_cancel₀ _ h1p.ne'
  have htrig :
      1 - Real.cos (2 * (m : ℝ) * θ) + q * r * Real.sin (2 * (m : ℝ) * θ) =
        2 * (1 + ε) * Real.sin ((m : ℝ) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
    have hdiff :
        Real.cos θ - Real.cos (2 * (m : ℝ) * θ + θ) =
          2 * Real.sin ((m : ℝ) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
      have h1 : Real.cos (((m : ℝ) + 1) * θ - (m : ℝ) * θ) = Real.cos θ :=
        congrArg Real.cos (by ring)
      have h2 :
          Real.cos (((m : ℝ) + 1) * θ + (m : ℝ) * θ) =
            Real.cos (2 * (m : ℝ) * θ + θ) :=
        congrArg Real.cos (by ring)
      rw [← h1, ← h2, Real.cos_sub, Real.cos_add]
      ring
    calc 1 - Real.cos (2 * (m : ℝ) * θ) + q * r * Real.sin (2 * (m : ℝ) * θ)
        = (1 + ε) * Real.cos θ -
            ((1 + ε) * Real.cos θ) * Real.cos (2 * (m : ℝ) * θ) +
            ((1 + ε) * Real.sin θ) * Real.sin (2 * (m : ℝ) * θ) := by
              rw [hcos, hsin]
              ring
      _ = (1 + ε) * (Real.cos θ -
            (Real.cos (2 * (m : ℝ) * θ) * Real.cos θ -
              Real.sin (2 * (m : ℝ) * θ) * Real.sin θ)) := by ring
      _ = (1 + ε) * (Real.cos θ - Real.cos (2 * (m : ℝ) * θ + θ)) := by rw [Real.cos_add]
      _ = 2 * (1 + ε) * Real.sin ((m : ℝ) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
            rw [hdiff]
            ring
  rw [htrig]
  field_simp
  ring_nf
  rw [Real.sq_sqrt zero_le_two]

/-- Exact closed-form finding probability at every odd time step `2m + 1` on `K₂ ⋈ K₂` for
`0 < ε`, in terms of `θ = arccos (1 / (1 + ε))`. -/
theorem findingProb_k2_odd_eq {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * m + 1) =
      4 * ((1 + ε) / (2 + ε)) ^ 2 *
        (Real.sin (m * Real.arccos (1 / (1 + ε))) *
          Real.sin ((m + 1) * Real.arccos (1 / (1 + ε)))) ^ 2 := by
  rw [findingProb_k2_two_odd hε.le m, k2RealState_db₁_two_mul hε m]
  have h2p : (2 : ℝ) + ε ≠ 0 := by linarith
  field_simp
  ring_nf
  rw [Real.sq_sqrt zero_le_two]
  ring

end K2Dynamics

/-! ### 3. Frequency Inequality, Strict Monotonicity at Even `asympPeakTime`, and Counterexamples -/

section Counterexamples

private lemma sin_sub_mul_cos_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 2) :
    0 < Real.sin x - x * Real.cos x := by
  let h : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t, HasDerivAt h (t * Real.sin t) t := fun t ↦ by
    have hd := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))
    convert hd using 1
    ring
  have hmono : StrictMonoOn h (Set.Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have hlt := hmono ⟨le_rfl, by positivity⟩ ⟨hx0.le, hx1⟩ hx0
  simpa [h] using hlt

private lemma one_sub_quad_mul_cos_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    0 < 1 - (1 + x ^ 2 / 2) * Real.cos x := by
  let g : ℝ → ℝ := fun t ↦ 1 - (1 + t * t / 2) * Real.cos t
  have hderiv : ∀ t, HasDerivAt g ((Real.sin t - t * Real.cos t) + t ^ 2 / 2 * Real.sin t) t :=
    fun t ↦ by
      have hpoly : HasDerivAt (fun u : ℝ ↦ 1 + u * u / 2) t t := by
        have hp := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const (2 : ℝ)).const_add
          (1 : ℝ)
        convert hp using 1
        ring
      have hd := (hasDerivAt_const t (1 : ℝ)).sub (hpoly.mul (Real.hasDerivAt_cos t))
      convert hd using 1
      ring
  have hmono : StrictMonoOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have h1 := sin_sub_mul_cos_pos ht.1 ht.2.le
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have h2 : 0 < t ^ 2 / 2 * Real.sin t :=
      mul_pos (div_pos (sq_pos_of_pos ht.1) zero_lt_two) hsin
    linarith
  have hlt := hmono ⟨le_rfl, by positivity⟩ ⟨hx0.le, hx1.le⟩ hx0
  simpa [g, sq] using hlt

/-- For every `0 < ε`, the exact oscillation declination `arccos (1 / (1 + ε))` on `K₂ ⋈ K₂`
is strictly smaller than the leading asymptotic approximation `√(2 ε)`. -/
theorem arccos_one_div_one_add_lt_sqrt {ε : ℝ} (hε : 0 < ε) :
    Real.arccos (1 / (1 + ε)) < Real.sqrt (2 * ε) := by
  set θ := Real.arccos (1 / (1 + ε))
  have h1p : 0 < 1 + ε := by linarith
  have hdiv_pos : 0 < 1 / (1 + ε) := div_pos one_pos h1p
  have hdiv_lt : 1 / (1 + ε) < 1 := (div_lt_one h1p).mpr (by linarith)
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hdiv_lt
  have hθ_lt : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hdiv_pos
  have hg := one_sub_quad_mul_cos_pos hθ_pos hθ_lt
  rw [cos_arccos_k2 hε] at hg
  have hmul : 0 < (1 + ε) * (1 - (1 + θ ^ 2 / 2) * (1 / (1 + ε))) := mul_pos h1p hg
  have hsimp : (1 + ε) * (1 - (1 + θ ^ 2 / 2) * (1 / (1 + ε))) = ε - θ ^ 2 / 2 := by
    field_simp
    ring
  rw [hsimp] at hmul
  have hsq : θ ^ 2 < Real.sqrt (2 * ε) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [Real.sqrt_nonneg (2 * ε)]

/-- On `K₂ ⋈ K₂`, at every `0 < ε` whose asymptotic peak-time floor `asympPeakTime K₂ K₂ ε` is a
positive even integer `2k` (`k ≥ 1`), the finding probability on `H₂` is strictly increasing across
`2k - 1 < 2k < 2k + 1`: `μ_{2k-1}(H₂) < μ_{2k}(H₂)` and `μ_{2k}(H₂) < μ_{2k+1}(H₂)`. -/
theorem findingProb_k2_strict_lt_of_even_asympPeakTime {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (heven : asympPeakTime (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) ε = 2 * k) :
    findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * k - 1) <
        findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * k) ∧
      findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * k) <
        findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2 (2 * k + 1) := by
  set θ := Real.arccos (1 / (1 + ε))
  have h1p : 0 < 1 + ε := by linarith
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr ((div_lt_one h1p).mpr (by linarith))
  have hθ_lt : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (div_pos one_pos h1p)
  have hθ_lt_sqrt : θ < Real.sqrt (2 * ε) := arccos_one_div_one_add_lt_sqrt hε
  have hfloor : Nat.floor (Real.pi / Real.sqrt (2 * ε)) = 2 * k := by
    rw [← asympPeakTime_k2_eq hε, heven]
  have h2k_le_div : (2 * (k : ℝ)) ≤ Real.pi / Real.sqrt (2 * ε) := by
    have hle := Nat.floor_le (by positivity : 0 ≤ Real.pi / Real.sqrt (2 * ε))
    rw [hfloor] at hle
    exact_mod_cast hle
  have hsqrt_pos : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
  have h2k_sqrt_le : 2 * (k : ℝ) * Real.sqrt (2 * ε) ≤ Real.pi :=
    (le_div_iff₀ hsqrt_pos).mp h2k_le_div
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2kθ_lt_pi : 2 * (k : ℝ) * θ < Real.pi := by
    calc 2 * (k : ℝ) * θ
        < 2 * (k : ℝ) * Real.sqrt (2 * ε) := by nlinarith
      _ ≤ Real.pi := h2k_sqrt_le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsin_θ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hsin_2kθ : 0 < Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) h2kθ_lt_pi
  have hsin_kθ : 0 < Real.sin (((m + 1 : ℕ) : ℝ) * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hsin_mθ_nonneg : 0 ≤ Real.sin ((m : ℝ) * θ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).le
  let P_prev := Real.sin ((m : ℝ) * θ) * Real.sin (((m : ℝ) + 1) * θ)
  let P_curr := Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin ((((m + 1 : ℕ) : ℝ) + 1) * θ)
  have hP_prev_nonneg : 0 ≤ P_prev := by
    dsimp only [P_prev]
    rw [← hm_cast]
    exact mul_nonneg hsin_mθ_nonneg hsin_kθ.le
  have hP_diff : P_curr - P_prev = Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
    dsimp only [P_curr, P_prev]
    rw [hm_cast]
    have ha : ((m : ℝ) + 1 + 1) * θ = ((m : ℝ) + 1) * θ + θ := by ring
    have hb : (m : ℝ) * θ = ((m : ℝ) + 1) * θ - θ := by ring
    have hc : 2 * ((m : ℝ) + 1) * θ = 2 * (((m : ℝ) + 1) * θ) := by ring
    rw [ha, hb, hc, Real.sin_add, Real.sin_sub, Real.sin_two_mul]
    ring
  have hP_lt : P_prev < P_curr := by linarith [mul_pos hsin_2kθ hsin_θ]
  let C := Real.sqrt 2 * (1 + ε) / (2 + ε)
  have hC_pos : 0 < C := by positivity
  have hy_prev : k2RealState ε (2 * m) db₁ = C * P_prev := by
    rw [k2RealState_db₁_two_mul hε m]
    dsimp only [C, P_prev, θ]
    ring
  have hy_curr : k2RealState ε (2 * (m + 1)) db₁ = C * P_curr := by
    rw [k2RealState_db₁_two_mul hε (m + 1)]
    dsimp only [C, P_curr, θ]
    ring
  have hy_sq_lt : k2RealState ε (2 * m) db₁ ^ 2 < k2RealState ε (2 * (m + 1)) db₁ ^ 2 := by
    rw [hy_prev, hy_curr]
    have h1 : 0 ≤ C * P_prev := mul_nonneg hC_pos.le hP_prev_nonneg
    have h2 : C * P_prev < C * P_curr := mul_lt_mul_of_pos_left hP_lt hC_pos
    nlinarith
  have h_idx1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h_idx2 : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [h_idx1, findingProb_k2_two_odd hε.le m,
    findingProb_k2_two_odd hε.le (m + 1)]
  nth_rw 1 [h_idx2]
  nth_rw 1 [h_idx2]
  rw [findingProb_k2_two_even_succ hε.le m, ← h_idx2]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic counterexample to the literal floor formula for `τ(ε)`: for every `δ > 0`, there
exists `ε ∈ (0, δ)` on `K₂ ⋈ K₂` with `asympPeakTime K₂ K₂ ε > 0` such that
`μ_{asympPeakTime}(H₂) < μ_{asympPeakTime + 1}(H₂)`. -/
theorem exists_lt_asympPeakTime_not_local_max {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      0 < asympPeakTime (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) ε ∧
      findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2
          (asympPeakTime (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) ε) <
        findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 ε 2
          (asympPeakTime (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) ε + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / Real.sqrt (2 * δ))
  let k : ℕ := n + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le n)
  let M : ℝ := 2 * (k : ℝ) + 1 / 2
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := Real.pi ^ 2 / (2 * M ^ 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hε_pos : 0 < ε := by positivity
  have h2ε : 2 * ε = (Real.pi / M) ^ 2 := by
    dsimp only [ε]
    field_simp
  have hsqrt_2ε : Real.sqrt (2 * ε) = Real.pi / M := by
    rw [h2ε, Real.sqrt_sq (div_pos hpi hM_pos).le]
  have hdiv : Real.pi / Real.sqrt (2 * ε) = M := by
    rw [hsqrt_2ε, div_div_cancel₀ hpi.ne']
  have hasymp : asympPeakTime (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) ε = 2 * k := by
    rw [asympPeakTime_k2_eq hε_pos, hdiv, Nat.floor_eq_iff hM_pos.le]
    push_cast
    exact ⟨by dsimp only [M]; linarith, by dsimp only [M]; linarith⟩
  have hε_lt : ε < δ := by
    have hsqrt_δ : 0 < Real.sqrt (2 * δ) := Real.sqrt_pos.mpr (by positivity)
    have hn_lt_M : (n : ℝ) < M := by
      dsimp only [M, k]
      push_cast
      linarith
    have hpi_lt : Real.pi < M * Real.sqrt (2 * δ) :=
      (div_lt_iff₀ hsqrt_δ).mp (hn.trans hn_lt_M)
    have hsq_lt : Real.pi ^ 2 < (M * Real.sqrt (2 * δ)) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq_lt
    exact (div_lt_iff₀ (by positivity : 0 < 2 * M ^ 2)).mpr (by linarith)
  have hlt := (findingProb_k2_strict_lt_of_even_asympPeakTime hε_pos hk hasymp).2
  refine ⟨ε, hε_pos, hε_lt, by omega, ?_⟩
  rw [hasymp]
  exact hlt

/-- Concrete rational counterexample on `K₂ ⋈ K₂`: at `ε = 400 / 9801` (`√ε = 20 / 99`), the
asymptotic floor formula evaluates to `asympPeakTime K₂ K₂ (400 / 9801) = 10`, whereas
`μ_{10}(H₂) < μ_{11}(H₂)`. -/
theorem asympPeakTime_k2_rational_counterexample :
    asympPeakTime (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) (400 / 9801) = 10 ∧
      findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 (400 / 9801) 2 10 <
        findingProb (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 0 0 (400 / 9801) 2 11 := by
  have hε : (0 : ℝ) < 400 / 9801 := by norm_num
  have hsqrt : Real.sqrt (2 * (400 / 9801 : ℝ)) = 20 / 99 * Real.sqrt 2 := by
    have heq : (2 : ℝ) * (400 / 9801) = (20 / 99) ^ 2 * 2 := by norm_num
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hasymp :
      asympPeakTime (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) (400 / 9801) = 10 := by
    rw [asympPeakTime_k2_eq hε, hsqrt, Nat.floor_eq_iff (by positivity)]
    have hdenom : 0 < 20 / 99 * Real.sqrt 2 := by positivity
    constructor
    · rw [le_div_iff₀ hdenom]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq : (10 * (20 / 99 * Real.sqrt 2)) ^ 2 < Real.pi ^ 2 := by
        nlinarith [hs2_sq]
      nlinarith [Real.pi_pos]
    · rw [div_lt_iff₀ hdenom]
      have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hsq : Real.pi ^ 2 < ((10 : ℝ) + 1) ^ 2 * (20 / 99 * Real.sqrt 2) ^ 2 := by
        nlinarith [hs2_sq, Real.pi_pos]
      have hprod : ((10 : ℝ) + 1) ^ 2 * (20 / 99 * Real.sqrt 2) ^ 2 =
          (((10 : ℝ) + 1) * (20 / 99 * Real.sqrt 2)) ^ 2 := by ring
      rw [hprod] at hsq
      nlinarith [Real.pi_pos]
  have hlt :=
    (findingProb_k2_strict_lt_of_even_asympPeakTime hε (by decide : 1 ≤ 5)
      (by simpa using hasymp)).2
  exact ⟨hasymp, by simpa using hlt⟩

end Counterexamples

end Papers.arxiv_2511_12872
