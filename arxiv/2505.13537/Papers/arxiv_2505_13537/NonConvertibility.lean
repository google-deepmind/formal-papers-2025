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

public import Papers.arxiv_2505_13537.ChshGame
public import Papers.arxiv_2505_13537.MsgGame

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Impossibility of DI-LOSR Conversion from the Magic-Square Box to the Tsirelson Box

Formalization of Appendix E (Theorem 7, contributed by Dr. Elie Wolfe in `main.tex`,
`arXiv:2505.13537v1`, lines 1440–1522), proved under standard Lean axioms.

## Main declarations

1. **DI local wirings and DI-LOSR operations**: `DetWiring`, `DetWiring.apply`, `DILOSRWiring`,
   quantum realizability preservation (`isQuantumCorrelation_detWiring`), and `gameScore`
   linearity (`DILOSRWiring.gameScore_apply`).
2. **Tsirelson box uniqueness (`chsh_tsirelson_unique`)**: explicit entries of `tsirelsonBox`
   (`tsirelsonBox_prob`) and an algebraic SOS proof that any quantum correlation achieving the
   CHSH Tsirelson bound `1 / 2 + Real.sqrt 2 / 4` equals `tsirelsonBox`.
3. **Magic-Square rationality (`msgOptCorrelation_rational`)**: closure of `IsGaussianRat` under
   complex arithmetic, Kronecker products, and traces.
4. **Non-convertibility (`not_exists_diLosr_msg_to_tsirelson`)**: rationality preservation
   (`detWiring_preserves_rational`), irrationality of `tsirelsonBox`
   (`irrational_tsirelsonBox_prob`), and extremal reduction yield impossibility of converting
   `msgOptCorrelation` into `tsirelsonBox` (or any CHSH-optimal quantum correlation).

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Appendix E, lines 1440–1522,
  and Sec. "Non-Local Reductions", line 1285).
-/

public section

namespace Papers.arxiv_2505_13537

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

/-! ### Device-independent local wirings and DI-LOSR operations -/

section DILOSR

/-- A deterministic device-independent local wiring converting bipartite boxes of type
`(X₁, Y₁, A₁, B₁)` into boxes of type `(X₂, Y₂, A₂, B₂)` via local input pre-processing
`preA, preB` and local output post-processing `postA, postB`. -/
structure DetWiring (X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*) where
  /-- Alice's local input pre-processing map `X₂ → X₁`. -/
  preA : X₂ → X₁
  /-- Bob's local input pre-processing map `Y₂ → Y₁`. -/
  preB : Y₂ → Y₁
  /-- Alice's local output post-processing map `X₂ → A₁ → A₂`. -/
  postA : X₂ → A₁ → A₂
  /-- Bob's local output post-processing map `Y₂ → B₁ → B₂`. -/
  postB : Y₂ → B₁ → B₂

/-- A device-independent local operations and shared randomness (DI-LOSR) wiring: a finite convex
combination of deterministic local wirings `wiring r` indexed by shared random seeds
`r : Fin numSeeds`. -/
structure DILOSRWiring (X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*) where
  /-- Number of shared random seed outcomes. -/
  numSeeds : ℕ
  /-- Shared randomness probability distribution over `Fin numSeeds`. -/
  prob : Fin numSeeds → ℝ
  /-- Nonnegativity of seed probabilities. -/
  prob_nonneg : ∀ r, 0 ≤ prob r
  /-- Normalization of seed probabilities. -/
  prob_sum : ∑ r, prob r = 1
  /-- Deterministic local wiring executed for each seed `r`. -/
  wiring : Fin numSeeds → DetWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂

private lemma sum_comm_two_one {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_comm_two_two {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d :=
  (sum_comm_two_one fun a b c ↦ ∑ d : δ, f a b c d).trans
    (Finset.sum_congr rfl fun _ _ ↦ sum_comm_two_one _)

private lemma kron_zero_right {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ) :
    kron A (0 : CStarMatrix m₂ m₂ ℂ) = 0 := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private noncomputable def postProcessPOVM {d : ℕ} {X₁ X₂ A₁ A₂ : Type*}
    [Fintype A₁] [Fintype A₂] [DecidableEq A₂] (pre : X₂ → X₁) (post : X₂ → A₁ → A₂)
    (M : X₁ → QuantumObservable (Fin d) A₁) : X₂ → QuantumObservable (Fin d) A₂ :=
  fun x ↦ QuantumObservable.mk
    (fun a₂ ↦ ∑ a₁ : A₁, if post x a₁ = a₂ then M (pre x) a₁ else 0)
    (fun _ ↦ Finset.sum_nonneg fun a₁ _ ↦ by
      split_ifs; exacts [(M (pre x)).nonneg a₁, le_rfl])
    (by
      rw [Finset.sum_comm]
      have hsingle (a₁ : A₁) :
          (∑ a₂ : A₂, if post x a₁ = a₂ then M (pre x) a₁ else 0) = M (pre x) a₁ :=
        (Finset.sum_eq_single (post x a₁) (fun _ _ ha ↦ by simp [ha.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
      simp_rw [hsingle]; exact (M (pre x)).sum_eq_one)

section WiringOps

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
  [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₂] [DecidableEq B₂]

/-- Action of a deterministic local wiring `w` on a bipartite correlation `P`. -/
def DetWiring.apply (w : DetWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂) (P : Correlation X₁ Y₁ A₁ B₁) :
    Correlation X₂ Y₂ A₂ B₂ where
  prob x₂ y₂ a₂ b₂ := ∑ a₁ : A₁, ∑ b₁ : B₁,
    if w.postA x₂ a₁ = a₂ ∧ w.postB y₂ b₁ = b₂ then
      P.prob (w.preA x₂) (w.preB y₂) a₁ b₁ else 0
  nonneg x₂ y₂ _ _ := Finset.sum_nonneg fun a₁ _ ↦ Finset.sum_nonneg fun b₁ _ ↦ by
    split_ifs; exacts [P.nonneg _ _ _ _, le_rfl]
  sum_eq_one x₂ y₂ := by
    rw [sum_comm_two_two (fun a₂ b₂ a₁ b₁ ↦ if w.postA x₂ a₁ = a₂ ∧ w.postB y₂ b₁ = b₂ then
      P.prob (w.preA x₂) (w.preB y₂) a₁ b₁ else 0)]
    have hinner (a₁ : A₁) (b₁ : B₁) :
        (∑ a₂ : A₂, ∑ b₂ : B₂, if w.postA x₂ a₁ = a₂ ∧ w.postB y₂ b₁ = b₂ then
          P.prob (w.preA x₂) (w.preB y₂) a₁ b₁ else 0) =
          P.prob (w.preA x₂) (w.preB y₂) a₁ b₁ := by
      rw [Finset.sum_eq_single (w.postA x₂ a₁)
        (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact (Finset.sum_eq_single (w.postB y₂ b₁) (fun _ _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
    simp_rw [hinner]; exact P.sum_eq_one (w.preA x₂) (w.preB y₂)

/-- Definitional unfolding of `(w.apply P).prob`. -/
theorem DetWiring.apply_def (w : DetWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂)
    (P : Correlation X₁ Y₁ A₁ B₁) :
    (w.apply P).prob = fun x₂ y₂ a₂ b₂ ↦ ∑ a₁ : A₁, ∑ b₁ : B₁,
      if w.postA x₂ a₁ = a₂ ∧ w.postB y₂ b₁ = b₂ then
        P.prob (w.preA x₂) (w.preB y₂) a₁ b₁ else 0 := by rfl

/-- Entrywise probability evaluation for `DetWiring.apply`. -/
@[simp] theorem DetWiring.apply_prob (w : DetWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂)
    (P : Correlation X₁ Y₁ A₁ B₁) (x₂ : X₂) (y₂ : Y₂) (a₂ : A₂) (b₂ : B₂) :
    (w.apply P).prob x₂ y₂ a₂ b₂ = ∑ a₁ : A₁, ∑ b₁ : B₁,
      if w.postA x₂ a₁ = a₂ ∧ w.postB y₂ b₁ = b₂ then
        P.prob (w.preA x₂) (w.preB y₂) a₁ b₁ else 0 := by rfl

/-- Action of a DI-LOSR wiring `Λ` on a bipartite correlation `P`. -/
def DILOSRWiring.apply (Λ : DILOSRWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂)
    (P : Correlation X₁ Y₁ A₁ B₁) : Correlation X₂ Y₂ A₂ B₂ where
  prob x₂ y₂ a₂ b₂ := ∑ r : Fin Λ.numSeeds, Λ.prob r * ((Λ.wiring r).apply P).prob x₂ y₂ a₂ b₂
  nonneg x₂ y₂ a₂ b₂ := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (Λ.prob_nonneg r) (((Λ.wiring r).apply P).nonneg x₂ y₂ a₂ b₂)
  sum_eq_one x₂ y₂ := by
    rw [sum_comm_two_one (fun a₂ b₂ r ↦ Λ.prob r * ((Λ.wiring r).apply P).prob x₂ y₂ a₂ b₂)]
    simp_rw [← Finset.mul_sum, ((Λ.wiring _).apply P).sum_eq_one, mul_one]; exact Λ.prob_sum

/-- Definitional unfolding of `(Λ.apply P).prob`. -/
theorem DILOSRWiring.apply_def (Λ : DILOSRWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂)
    (P : Correlation X₁ Y₁ A₁ B₁) :
    (Λ.apply P).prob = fun x₂ y₂ a₂ b₂ ↦
      ∑ r : Fin Λ.numSeeds, Λ.prob r * ((Λ.wiring r).apply P).prob x₂ y₂ a₂ b₂ := by rfl

/-- Entrywise probability evaluation for `DILOSRWiring.apply`. -/
@[simp] theorem DILOSRWiring.apply_prob (Λ : DILOSRWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂)
    (P : Correlation X₁ Y₁ A₁ B₁) (x₂ : X₂) (y₂ : Y₂) (a₂ : A₂) (b₂ : B₂) :
    (Λ.apply P).prob x₂ y₂ a₂ b₂ =
      ∑ r : Fin Λ.numSeeds, Λ.prob r * ((Λ.wiring r).apply P).prob x₂ y₂ a₂ b₂ := by rfl

/-- Deterministic device-independent local wirings preserve quantum realizability
(`IsQuantumCorrelation`), implemented by post-processing the local POVMs on the same state. -/
theorem isQuantumCorrelation_detWiring (w : DetWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂)
    {P : Correlation X₁ Y₁ A₁ B₁} (hP : IsQuantumCorrelation P) :
    IsQuantumCorrelation (w.apply P) := by
  rcases hP with ⟨dA, dB, ρ, hρ, M, N, rfl⟩
  refine ⟨dA, dB, ρ, hρ, postProcessPOVM w.preA w.postA M, postProcessPOVM w.preB w.postB N, ?_⟩
  ext x₂ y₂ a₂ b₂
  rw [DetWiring.apply_prob, quantumCorrelation_prob]
  change _ = (CStarMatrix.trace (ρ * kron
    (∑ a₁ : A₁, if w.postA x₂ a₁ = a₂ then M (w.preA x₂) a₁ else 0)
    (∑ b₁ : B₁, if w.postB y₂ b₁ = b₂ then N (w.preB y₂) b₁ else 0))).re
  rw [kron_sum_left]
  simp_rw [kron_sum_right, Finset.mul_sum, CStarMatrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
  by_cases ha : w.postA x₂ a₁ = a₂ <;> by_cases hb : w.postB y₂ b₁ = b₂ <;>
    simp [ha, hb, kron_zero_left, kron_zero_right]

/-- Linearity of `gameScore` under DI-LOSR wirings. -/
theorem DILOSRWiring.gameScore_apply [Fintype X₂] [Fintype Y₂]
    (G : NonLocalGame X₂ Y₂ A₂ B₂) (Λ : DILOSRWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂)
    (P : Correlation X₁ Y₁ A₁ B₁) :
    gameScore G (Λ.apply P) =
      ∑ r : Fin Λ.numSeeds, Λ.prob r * gameScore G ((Λ.wiring r).apply P) := by
  rw [gameScore_def]
  have hinner (x₂ : X₂) (y₂ : Y₂) : G.pi x₂ y₂ * ∑ a₂ : A₂, ∑ b₂ : B₂,
      (if G.win x₂ y₂ a₂ b₂ then (Λ.apply P).prob x₂ y₂ a₂ b₂ else 0) =
      ∑ r : Fin Λ.numSeeds, Λ.prob r * (G.pi x₂ y₂ * ∑ a₂ : A₂, ∑ b₂ : B₂,
        if G.win x₂ y₂ a₂ b₂ then ((Λ.wiring r).apply P).prob x₂ y₂ a₂ b₂ else 0) := by
    have hite (a₂ : A₂) (b₂ : B₂) : (if G.win x₂ y₂ a₂ b₂ then (Λ.apply P).prob x₂ y₂ a₂ b₂
        else 0) = ∑ r : Fin Λ.numSeeds, Λ.prob r *
          (if G.win x₂ y₂ a₂ b₂ then ((Λ.wiring r).apply P).prob x₂ y₂ a₂ b₂ else 0) := by
      by_cases hw : G.win x₂ y₂ a₂ b₂ <;> simp [hw]
    simp_rw [hite]
    rw [sum_comm_two_one (fun a₂ b₂ r ↦ Λ.prob r *
      (if G.win x₂ y₂ a₂ b₂ then ((Λ.wiring r).apply P).prob x₂ y₂ a₂ b₂ else 0)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; simp_rw [← Finset.mul_sum]; ring
  simp_rw [hinner]
  rw [sum_comm_two_one (fun x₂ y₂ r ↦ Λ.prob r * (G.pi x₂ y₂ * ∑ a₂ : A₂, ∑ b₂ : B₂,
    if G.win x₂ y₂ a₂ b₂ then ((Λ.wiring r).apply P).prob x₂ y₂ a₂ b₂ else 0))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [gameScore_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

end WiringOps

end DILOSR

/-! ### The Tsirelson box and algebraic uniqueness for CHSH -/

section TsirelsonUniqueness

/-- The Tsirelson box: the optimal CHSH quantum correlation realized by `eprState` with
`chshOptAlice` and `chshOptBob`. -/
noncomputable def tsirelsonBox : Correlation (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  quantumCorrelation eprState isDensityMatrix_eprState chshOptAlice chshOptBob

/-- Definitional unfolding of `tsirelsonBox`. -/
theorem tsirelsonBox_def :
    tsirelsonBox =
      quantumCorrelation eprState isDensityMatrix_eprState chshOptAlice chshOptBob := by rfl

/-- The Tsirelson box achieves the optimal CHSH score `1 / 2 + Real.sqrt 2 / 4`. -/
theorem gameScore_tsirelsonBox :
    gameScore chshGame tsirelsonBox = 1 / 2 + Real.sqrt 2 / 4 := chsh_opt_score_epr

private lemma fin2_sign_povm {d : ℕ} (M : QuantumObservable (Fin d) (Fin 2)) (a : Fin 2) :
    M a = (1 / 2 : ℂ) •
      (1 + ((if a = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) • signedObservable M) := by
  have hsum : M 0 + M 1 = 1 := by have h := M.sum_eq_one; rwa [Fin.sum_univ_two] at h
  rw [signedObservable_def]
  by_cases ha : a = 0
  · subst ha; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Complex.ofReal_one, one_smul,
      show (1 + (M 0 - M 1) : CStarMatrix (Fin d) (Fin d) ℂ) = (2 : ℂ) • M 0 by
        rw [← hsum, two_smul ℂ]; abel, smul_smul]; norm_num
  · obtain rfl := Fin.eq_one_of_ne_zero a ha
    rw [ite_eq_right_iff.mpr (by simp), Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
      show (1 + -(M 0 - M 1) : CStarMatrix (Fin d) (Fin d) ℂ) = (2 : ℂ) • M 1 by
        rw [← hsum, two_smul ℂ]; abel, smul_smul]; norm_num

private lemma kron_half_add_prob {dA dB : ℕ}
    {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (A : CStarMatrix (Fin dA) (Fin dA) ℂ) (B : CStarMatrix (Fin dB) (Fin dB) ℂ) (sa sb : ℝ) :
    (CStarMatrix.trace (ρ * kron ((1 / 2 : ℂ) • (1 + (sa : ℂ) • A))
        ((1 / 2 : ℂ) • (1 + (sb : ℂ) • B)))).re =
      (1 / 4 : ℝ) * (1 + sa * (CStarMatrix.trace (ρ * kron A 1)).re +
        sb * (CStarMatrix.trace (ρ * kron 1 B)).re +
        (sa * sb) * (CStarMatrix.trace (ρ * (kron A 1 * kron 1 B))).re) := by
  have hlin : kron ((1 / 2 : ℂ) • (1 + (sa : ℂ) • A)) ((1 / 2 : ℂ) • (1 + (sb : ℂ) • B)) =
      ((1 / 4 : ℝ) : ℂ) • (1 + (sa : ℂ) • kron A 1 + (sb : ℂ) • kron 1 B +
        ((sa * sb : ℝ) : ℂ) • (kron A 1 * kron 1 B)) := by
    rw [kron_smul_left, kron_smul_right, smul_smul, show (1 / 2 : ℂ) * (1 / 2 : ℂ) =
        ((1 / 4 : ℝ) : ℂ) by norm_num, kron_add_left, kron_add_right, kron_add_right,
      kron_one_one, kron_smul_left, kron_smul_right, kron_smul_left, kron_smul_right, smul_smul,
      show kron A B = kron A 1 * kron 1 B by simp only [kron_mul_kron, mul_one, one_mul],
      show (sa : ℂ) * (sb : ℂ) = ((sa * sb : ℝ) : ℂ) by push_cast; rfl]; congr 1; abel
  rw [hlin, CStarMatrix.mul_smul, ofReal_trace_mul_re, mul_add, mul_add, mul_add, mul_one,
    CStarMatrix.trace_add, CStarMatrix.trace_add, CStarMatrix.trace_add, CStarMatrix.mul_smul,
    CStarMatrix.mul_smul, CStarMatrix.mul_smul, Complex.add_re, Complex.add_re, Complex.add_re,
    hρ.trace_eq_one, Complex.one_re, ofReal_trace_mul_re, ofReal_trace_mul_re,
    ofReal_trace_mul_re]

private lemma fin2_prob_of_zero_marg_corr {dA dB : ℕ}
    {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {M : Fin 2 → QuantumObservable (Fin dA) (Fin 2)}
    {N : Fin 2 → QuantumObservable (Fin dB) (Fin 2)}
    (hX : ∀ x : Fin 2, (CStarMatrix.trace (ρ * kron (signedObservable (M x)) 1)).re = 0)
    (hY : ∀ y : Fin 2, (CStarMatrix.trace (ρ * kron 1 (signedObservable (N y)))).re = 0)
    (hXY : ∀ x y : Fin 2, (CStarMatrix.trace (ρ * (kron (signedObservable (M x)) 1 *
        kron 1 (signedObservable (N y))))).re =
        if x = 1 ∧ y = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹) (x y a b : Fin 2) :
    (quantumCorrelation ρ hρ M N).prob x y a b =
      if a + b = x * y then 1 / 4 + Real.sqrt 2 / 8 else 1 / 4 - Real.sqrt 2 / 8 := by
  have hwinSign : (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) *
      (if x = 1 ∧ y = 1 then (-1 : ℝ) else 1) = if a + b = x * y then 1 else -1 := by
    fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> norm_num
  rw [quantumCorrelation_prob, fin2_sign_povm (M x) a, fin2_sign_povm (N y) b,
    kron_half_add_prob hρ, hX x, hY y, hXY x y, mul_zero, mul_zero, add_zero, add_zero]
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp; exact (Real.sq_sqrt (by norm_num)).symm
  rw [show (if x = 1 ∧ y = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹) =
      (if x = 1 ∧ y = 1 then (-1 : ℝ) else 1) * (Real.sqrt 2)⁻¹ by split_ifs <;> ring,
    ← mul_assoc, hwinSign]
  by_cases hwin : a + b = x * y
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwin h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hwin h), one_mul, hinv]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwin),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hwin), neg_one_mul, hinv]; ring

private lemma trace_epr_pauli_comb (A : CStarMatrix (Fin 2) (Fin 2) ℂ) (s t u : ℂ) (v : ℝ)
    (hAZ : CStarMatrix.trace (A * pauliZMat) = t) (hAX : CStarMatrix.trace (A * pauliXMat) = u)
    (hv : t + s * u = ((2 * v : ℝ) : ℂ)) :
    (CStarMatrix.trace (eprState * (kron A 1 *
        kron 1 ((Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + s • pauliXMat))))).re =
      v * (Real.sqrt 2)⁻¹ := by
  have htr : CStarMatrix.trace (eprState * (kron A 1 *
      kron 1 ((Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + s • pauliXMat)))) =
      (((v * (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
    have htpZ : pauliZMat.transpose = pauliZMat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have htpX : pauliXMat.transpose = pauliXMat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hsm (c : ℂ) (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
        (c • M).transpose = c • M.transpose := by rfl
    have hadd (M N : CStarMatrix (Fin 2) (Fin 2) ℂ) :
        (M + N).transpose = M.transpose + N.transpose := by rfl
    rw [kron_mul_kron, mul_one, one_mul, trace_eprState_mul_kron, hsm, hadd, hsm, htpZ, htpX,
      CStarMatrix.mul_smul, mul_add, CStarMatrix.mul_smul, CStarMatrix.trace_smul,
      CStarMatrix.trace_add, CStarMatrix.trace_smul, hAZ, hAX, smul_eq_mul, smul_eq_mul, hv]
    push_cast; ring
  rw [htr, Complex.ofReal_re]

/-- Entrywise probability evaluation for `tsirelsonBox`:
`1 / 4 + Real.sqrt 2 / 8` on winning CHSH inputs/outputs `a + b = x * y`, and
`1 / 4 - Real.sqrt 2 / 8` otherwise. -/
theorem tsirelsonBox_prob (x y a b : Fin 2) :
    tsirelsonBox.prob x y a b =
      if a + b = x * y then 1 / 4 + Real.sqrt 2 / 8 else 1 / 4 - Real.sqrt 2 / 8 := by
  have hA0 : signedObservable (chshOptAlice 0) = pauliZMat :=
    signedObservable_ofInvolution pauliZMat star_pauliZMat pauliZMat_mul_self
  have hA1 : signedObservable (chshOptAlice 1) = pauliXMat :=
    signedObservable_ofInvolution pauliXMat star_pauliXMat pauliXMat_mul_self
  have hB0 : signedObservable (chshOptBob 0) =
      (Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + (1 : ℂ) • pauliXMat) :=
    signedObservable_ofInvolution _ (star_inv_sqrt2_smul_add 1 (by simp))
      (inv_sqrt2_smul_pm_sq 1 (by simp))
  have hB1 : signedObservable (chshOptBob 1) =
      (Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + (-1 : ℂ) • pauliXMat) :=
    signedObservable_ofInvolution _ (star_inv_sqrt2_smul_add (-1) (by simp))
      (inv_sqrt2_smul_pm_sq (-1) (by simp))
  have htp1 : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ).transpose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have htrT (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
      CStarMatrix.trace M.transpose = CStarMatrix.trace M := by rfl
  rw [tsirelsonBox_def]
  refine fin2_prob_of_zero_marg_corr isDensityMatrix_eprState ?_ ?_ ?_ x y a b
  · intro x'; rw [trace_eprState_mul_kron, htp1, mul_one]; by_cases hx : x' = 0
    · subst hx; rw [hA0, trace_pauliZMat]; simp
    · obtain rfl := Fin.eq_one_of_ne_zero x' hx; rw [hA1, trace_pauliXMat]; simp
  · intro y'; rw [trace_eprState_mul_kron, one_mul, htrT]; by_cases hy : y' = 0
    · subst hy; rw [hB0, CStarMatrix.trace_smul, CStarMatrix.trace_add, CStarMatrix.trace_smul,
        trace_pauliZMat, trace_pauliXMat]; simp
    · obtain rfl := Fin.eq_one_of_ne_zero y' hy; rw [hB1, CStarMatrix.trace_smul,
        CStarMatrix.trace_add, CStarMatrix.trace_smul, trace_pauliZMat, trace_pauliXMat]; simp
  · intro x' y'
    have hxz : CStarMatrix.trace (pauliZMat * pauliXMat) = 0 := by
      rw [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hzx : CStarMatrix.trace (pauliXMat * pauliZMat) = 0 := by
      rw [CStarMatrix.trace_mul_comm, hxz]
    have hzz : CStarMatrix.trace (pauliZMat * pauliZMat) = 2 := by
      rw [pauliZMat_mul_self, CStarMatrix.trace_one, Fintype.card_fin]; norm_num
    have hxx : CStarMatrix.trace (pauliXMat * pauliXMat) = 2 := by
      rw [pauliXMat_mul_self, CStarMatrix.trace_one, Fintype.card_fin]; norm_num
    obtain rfl | rfl : x' = 0 ∨ x' = 1 := by fin_cases x' <;> simp
    all_goals obtain rfl | rfl : y' = 0 ∨ y' = 1 := by fin_cases y' <;> simp
    · rw [hA0, hB0, trace_epr_pauli_comb pauliZMat 1 2 0 1 hzz hxz (by norm_num)]; simp
    · rw [hA0, hB1, trace_epr_pauli_comb pauliZMat (-1) 2 0 1 hzz hxz (by norm_num)]; simp
    · rw [hA1, hB0, trace_epr_pauli_comb pauliXMat 1 0 2 1 hzx hxx (by norm_num)]; simp
    · rw [hA1, hB1, trace_epr_pauli_comb pauliXMat (-1) 0 2 (-1) hzx hxx (by norm_num)]; simp

private lemma sub_smul_sq {m : Type*} [Fintype m]
    {X B : CStarMatrix m m ℂ} (hXB : X * B = B * X) (c : ℂ) :
    (X - c • B) * (X - c • B) = X * X - ((2 : ℂ) * c) • (X * B) + (c * c) • (B * B) := by
  rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, show X * X - c • (X * B) - (c • (B * X) - (c * c) • (B * B)) =
      X * X - (c • (X * B) + c • (B * X)) + (c * c) • (B * B) by abel,
    ← hXB, ← two_smul ℂ (c • (X * B)), smul_smul]

private lemma chsh_sos_eq {m : Type*} [Fintype m] [DecidableEq m]
    {X₀ X₁ Y₀ Y₁ : CStarMatrix m m ℂ} (hc₀₀ : X₀ * Y₀ = Y₀ * X₀) (hc₀₁ : X₀ * Y₁ = Y₁ * X₀)
    (hc₁₀ : X₁ * Y₀ = Y₀ * X₁) (hc₁₁ : X₁ * Y₁ = Y₁ * X₁) :
    (4 : ℂ) • (1 : CStarMatrix m m ℂ) -
        (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁) =
      (X₀ - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (Y₀ + Y₁)) *
          (X₀ - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (Y₀ + Y₁)) +
        (X₁ - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (Y₀ - Y₁)) *
          (X₁ - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (Y₀ - Y₁)) +
        (1 - X₀ * X₀) + (1 - X₁ * X₁) + (1 - Y₀ * Y₀) + (1 - Y₁ * Y₁) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc_sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, h2, one_div]
  have h2c : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
    rw [← h2, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hZ₀ := sub_smul_sq (X := X₀) (B := Y₀ + Y₁)
    (by rw [mul_add, add_mul, hc₀₀, hc₀₁]) (Real.sqrt 2 : ℂ)⁻¹
  have hZ₁ := sub_smul_sq (X := X₁) (B := Y₀ - Y₁)
    (by rw [mul_sub, sub_mul, hc₁₀, hc₁₁]) (Real.sqrt 2 : ℂ)⁻¹
  rw [h2c, hc_sq] at hZ₀ hZ₁
  have hY : (1 / 2 : ℂ) • ((Y₀ + Y₁) * (Y₀ + Y₁)) + (1 / 2 : ℂ) • ((Y₀ - Y₁) * (Y₀ - Y₁)) =
      Y₀ * Y₀ + Y₁ * Y₁ := by
    rw [← smul_add, show (Y₀ + Y₁) * (Y₀ + Y₁) + (Y₀ - Y₁) * (Y₀ - Y₁) =
        (2 : ℂ) • (Y₀ * Y₀ + Y₁ * Y₁) by
      simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul ℂ]; abel, smul_smul]; norm_num
  have h4 : (4 : ℂ) • (1 : CStarMatrix m m ℂ) = 1 + 1 + 1 + 1 := by
    rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  rw [hZ₀, hZ₁, h4]
  calc 1 + 1 + 1 + 1 - (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁)
      = (X₀ * X₀ - (Real.sqrt 2 : ℂ) • (X₀ * (Y₀ + Y₁))) +
          (X₁ * X₁ - (Real.sqrt 2 : ℂ) • (X₁ * (Y₀ - Y₁))) +
          (Y₀ * Y₀ + Y₁ * Y₁) + (1 - X₀ * X₀) + (1 - X₁ * X₁) + (1 - Y₀ * Y₀) +
          (1 - Y₁ * Y₁) := by
        rw [show X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁ =
          X₀ * (Y₀ + Y₁) + X₁ * (Y₀ - Y₁) by rw [mul_add, mul_sub]; abel, smul_add]
        abel
    _ = _ := by rw [← hY]; abel

private lemma eq_zero_of_star_mul_self_eq_zero {m : Type*} [Fintype m]
    {M : CStarMatrix m m ℂ} (hM : star M * M = 0) : M = 0 := by
  ext i j; rw [CStarMatrix.zero_apply]
  have hjj := congrArg (fun A : CStarMatrix m m ℂ ↦ (A j j).re) hM
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.zero_apply,
    Complex.zero_re, Complex.re_sum] at hjj
  have hterm (k : m) : 0 ≤ (star (M k j) * M k j).re := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm k).mp hjj i (Finset.mem_univ i)
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma mul_eq_zero_of_trace_mul_star_self_eq_zero {m : Type*} [Fintype m]
    {ρ B : CStarMatrix m m ℂ} (hρ : 0 ≤ ρ)
    (htr : CStarMatrix.trace (ρ * (star B * B)) = 0) : B * ρ = 0 ∧ ρ * star B = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ
  have htr0 : CStarMatrix.trace (star (B * star R) * (B * star R)) = 0 := by
    calc CStarMatrix.trace (star (B * star R) * (B * star R))
        = CStarMatrix.trace ((R * (star B * B)) * star R) := by
          rw [star_mul, star_star]; simp only [mul_assoc]
      _ = CStarMatrix.trace ((star R * R) * (star B * B)) := by
          rw [CStarMatrix.trace_mul_comm]; simp only [mul_assoc]
      _ = 0 := htr
  have hmat0 := (Matrix.PosSemidef.trace_eq_zero_iff
    (CStarMatrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg (B * star R)))).mp
    (by simpa [CStarMatrix.trace_def] using htr0)
  have hBR : B * star R = 0 :=
    eq_zero_of_star_mul_self_eq_zero (by ext i j; exact congrFun (congrFun hmat0 i) j)
  have hBρ : B * (star R * R) = 0 := by rw [← mul_assoc, hBR, zero_mul]
  exact ⟨hBρ, by have hs := congrArg star hBρ; simpa [star_mul, mul_assoc] using hs⟩

private lemma mul_sq_rho_of_trace_sub_sq_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {ρ U : CStarMatrix m m ℂ} (hρ : 0 ≤ ρ) (hU : 0 ≤ 1 - U * U)
    (htr : CStarMatrix.trace (ρ * (1 - U * U)) = 0) : U * U * ρ = ρ ∧ ρ * U * U = ρ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hU; rw [hB] at htr
  obtain ⟨h1, h2⟩ := mul_eq_zero_of_trace_mul_star_self_eq_zero hρ htr
  have hl : (1 - U * U) * ρ = 0 := by rw [hB, mul_assoc, h1, mul_zero]
  have hr : ρ * (1 - U * U) = 0 := by rw [hB, ← mul_assoc, h2, zero_mul]
  have h1' := (sub_eq_zero.mp (by simpa [sub_mul] using hl)).symm
  have h2' := sub_eq_zero.mp (by simpa [mul_sub, mul_assoc] using hr)
  rw [← mul_assoc] at h2'; exact ⟨h1', h2'.symm⟩

private lemma im_trace_mul_eq_zero_of_isSelfAdjoint {m : Type*} [Fintype m]
    {ρ A : CStarMatrix m m ℂ} (hρ : star ρ = ρ) (hA : star A = A) :
    (CStarMatrix.trace (ρ * A)).im = 0 := by
  have hconj : star (CStarMatrix.trace (ρ * A)) = CStarMatrix.trace (ρ * A) := by
    rw [← CStarMatrix.trace_conjTranspose]
    change CStarMatrix.trace (star (ρ * A)) = CStarMatrix.trace (ρ * A)
    rw [star_mul, hA, hρ, CStarMatrix.trace_mul_comm]
  have him := congrArg Complex.im hconj; rw [Complex.star_def, Complex.conj_im] at him; linarith

private lemma eq_zero_of_trace_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- **Uniqueness of the Tsirelson box**: any quantum-realizable correlation `P` that attains the
CHSH Tsirelson bound `1 / 2 + Real.sqrt 2 / 4` equals `tsirelsonBox`. -/
theorem chsh_tsirelson_unique {P : Correlation (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hP : IsQuantumCorrelation P) (hscore : gameScore chshGame P = 1 / 2 + Real.sqrt 2 / 4) :
    P = tsirelsonBox := by
  rcases hP with ⟨dA, dB, ρ, hρ, M, N, rfl⟩
  let X₀ := kron (signedObservable (M 0)) (1 : CStarMatrix (Fin dB) (Fin dB) ℂ)
  let X₁ := kron (signedObservable (M 1)) (1 : CStarMatrix (Fin dB) (Fin dB) ℂ)
  let Y₀ := kron (1 : CStarMatrix (Fin dA) (Fin dA) ℂ) (signedObservable (N 0))
  let Y₁ := kron (1 : CStarMatrix (Fin dA) (Fin dA) ℂ) (signedObservable (N 1))
  obtain ⟨hX₀s, hX₁s, hY₀s, hY₁s⟩ :
      star X₀ = X₀ ∧ star X₁ = X₁ ∧ star Y₀ = Y₀ ∧ star Y₁ = Y₁ := by simp [X₀, X₁, Y₀, Y₁]
  obtain ⟨hc₀₀, hc₀₁, hc₁₀, hc₁₁⟩ : X₀ * Y₀ = Y₀ * X₀ ∧ X₀ * Y₁ = Y₁ * X₀ ∧
      X₁ * Y₀ = Y₀ * X₁ ∧ X₁ * Y₁ = Y₁ * X₁ := by simp [X₀, X₁, Y₀, Y₁]
  have hbX (i : Fin 2) : 0 ≤ 1 - kron (signedObservable (M i))
      (1 : CStarMatrix (Fin dB) (Fin dB) ℂ) * kron (signedObservable (M i)) 1 :=
    one_sub_kron_left_sq_nonneg (one_sub_signedObservable_sq_nonneg (M i))
  have hbY (j : Fin 2) : 0 ≤ 1 - kron (1 : CStarMatrix (Fin dA) (Fin dA) ℂ)
      (signedObservable (N j)) * kron 1 (signedObservable (N j)) :=
    one_sub_kron_right_sq_nonneg (one_sub_signedObservable_sq_nonneg (N j))
  have hbX₀ : 0 ≤ 1 - X₀ * X₀ := hbX 0; have hbX₁ : 0 ≤ 1 - X₁ * X₁ := hbX 1
  have hbY₀ : 0 ≤ 1 - Y₀ * Y₀ := hbY 0; have hbY₁ : 0 ≤ 1 - Y₁ * Y₁ := hbY 1
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc_star : star c = c := by simp [c]
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    dsimp only [c]; rw [← mul_inv, h2, one_div]
  let Z₀ := X₀ - c • (Y₀ + Y₁); let Z₁ := X₁ - c • (Y₀ - Y₁)
  have hZ₀s : star Z₀ = Z₀ := by simp [Z₀, hX₀s, hY₀s, hY₁s, hc_star]
  have hZ₁s : star Z₁ = Z₁ := by simp [Z₁, hX₁s, hY₀s, hY₁s, hc_star]
  have hZ₀_nn : 0 ≤ Z₀ * Z₀ := by nth_rw 1 [← hZ₀s]; exact star_mul_self_nonneg Z₀
  have hZ₁_nn : 0 ≤ Z₁ * Z₁ := by nth_rw 1 [← hZ₁s]; exact star_mul_self_nonneg Z₁
  have htr_S : (CStarMatrix.trace (ρ * (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁))).re =
      2 * Real.sqrt 2 := by
    rw [gameScore_chsh_eq_trace_bellOperator] at hscore
    rw [show chshBellOperator M N = X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁ by
      simp only [chshBellOperator_def, X₀, X₁, Y₀, Y₁, kron_mul_kron, one_mul, mul_one]] at hscore
    linarith
  have hsum_re :
      (CStarMatrix.trace (ρ * (Z₀ * Z₀))).re + (CStarMatrix.trace (ρ * (Z₁ * Z₁))).re +
        (CStarMatrix.trace (ρ * (1 - X₀ * X₀))).re + (CStarMatrix.trace (ρ * (1 - X₁ * X₁))).re +
        (CStarMatrix.trace (ρ * (1 - Y₀ * Y₀))).re + (CStarMatrix.trace (ρ * (1 - Y₁ * Y₁))).re =
      0 := by
    have hlhs : (CStarMatrix.trace (ρ * ((4 : ℂ) • 1 -
        (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁)))).re = 0 := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [mul_sub, CStarMatrix.trace_sub, Complex.sub_re,
        show (4 : ℂ) • (1 : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) =
          ((4 : ℝ) : ℂ) • 1 from by norm_num, CStarMatrix.mul_smul, mul_one,
        ofReal_trace_mul_re, hρ.trace_eq_one, Complex.one_re, CStarMatrix.mul_smul,
        ofReal_trace_mul_re, htr_S]; linarith
    have hrhs := congrArg (fun M ↦ (CStarMatrix.trace (ρ * M)).re)
      (chsh_sos_eq hc₀₀ hc₀₁ hc₁₀ hc₁₁)
    rw [hlhs] at hrhs; simp only [mul_add, CStarMatrix.trace_add, Complex.add_re] at hrhs
    exact hrhs.symm
  have hre_nn {Q : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hQ : 0 ≤ Q) :
      0 ≤ (CStarMatrix.trace (ρ * Q)).re :=
    (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg hρ.nonneg hQ)).1
  have hQ0 {Q : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
      (hQ : 0 ≤ Q) (hle : (CStarMatrix.trace (ρ * Q)).re ≤ 0) : CStarMatrix.trace (ρ * Q) = 0 :=
    Complex.ext (le_antisymm hle (hre_nn hQ))
      (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg hρ.nonneg hQ)).2.symm
  have hZ₀_tr : CStarMatrix.trace (ρ * (star Z₀ * Z₀)) = 0 := by
    rw [hZ₀s]; exact hQ0 hZ₀_nn
      (by linarith [hre_nn hZ₁_nn, hre_nn hbX₀, hre_nn hbX₁, hre_nn hbY₀, hre_nn hbY₁])
  have hZ₁_tr : CStarMatrix.trace (ρ * (star Z₁ * Z₁)) = 0 := by
    rw [hZ₁s]; exact hQ0 hZ₁_nn
      (by linarith [hre_nn hZ₀_nn, hre_nn hbX₀, hre_nn hbX₁, hre_nn hbY₀, hre_nn hbY₁])
  have hbX₀_tr : CStarMatrix.trace (ρ * (1 - X₀ * X₀)) = 0 :=
    hQ0 hbX₀ (by linarith [hre_nn hZ₀_nn, hre_nn hZ₁_nn, hre_nn hbX₁, hre_nn hbY₀, hre_nn hbY₁])
  have hbY₀_tr : CStarMatrix.trace (ρ * (1 - Y₀ * Y₀)) = 0 :=
    hQ0 hbY₀ (by linarith [hre_nn hZ₀_nn, hre_nn hZ₁_nn, hre_nn hbX₀, hre_nn hbX₁, hre_nn hbY₁])
  have hbY₁_tr : CStarMatrix.trace (ρ * (1 - Y₁ * Y₁)) = 0 :=
    hQ0 hbY₁ (by linarith [hre_nn hZ₀_nn, hre_nn hZ₁_nn, hre_nn hbX₀, hre_nn hbX₁, hre_nn hbY₀])
  obtain ⟨hZ₀ρ, hρZ₀⟩ := mul_eq_zero_of_trace_mul_star_self_eq_zero hρ.nonneg hZ₀_tr
  obtain ⟨hZ₁ρ, hρZ₁⟩ := mul_eq_zero_of_trace_mul_star_self_eq_zero hρ.nonneg hZ₁_tr
  rw [hZ₀s] at hρZ₀; rw [hZ₁s] at hρZ₁
  obtain ⟨hX₀_sq_l, _⟩ := mul_sq_rho_of_trace_sub_sq_eq_zero hρ.nonneg hbX₀ hbX₀_tr
  obtain ⟨hY₀_sq_l, hY₀_sq_r⟩ := mul_sq_rho_of_trace_sub_sq_eq_zero hρ.nonneg hbY₀ hbY₀_tr
  obtain ⟨hY₁_sq_l, hY₁_sq_r⟩ := mul_sq_rho_of_trace_sub_sq_eq_zero hρ.nonneg hbY₁ hbY₁_tr
  have hX₀ρ : X₀ * ρ = c • (Y₀ * ρ + Y₁ * ρ) :=
    sub_eq_zero.mp (by simpa [Z₀, sub_mul, CStarMatrix.smul_mul, add_mul] using hZ₀ρ)
  have hρX₀ : ρ * X₀ = c • (ρ * Y₀ + ρ * Y₁) :=
    sub_eq_zero.mp (by simpa [Z₀, mul_sub, CStarMatrix.mul_smul, mul_add] using hρZ₀)
  have hX₁ρ : X₁ * ρ = c • (Y₀ * ρ - Y₁ * ρ) :=
    sub_eq_zero.mp (by simpa [Z₁, sub_mul, CStarMatrix.smul_mul] using hZ₁ρ)
  have hρX₁ : ρ * X₁ = c • (ρ * Y₀ - ρ * Y₁) :=
    sub_eq_zero.mp (by simpa [Z₁, mul_sub, CStarMatrix.mul_smul] using hρZ₁)
  have hc_l {U V : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
      (hUV : U * V = V * U) : U * (V * ρ) = V * (U * ρ) := by rw [← mul_assoc, hUV, mul_assoc]
  have hc_r {U V : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
      (hUV : U * V = V * U) : ρ * V * U = (ρ * U) * V := by rw [mul_assoc, ← hUV, ← mul_assoc]
  have hY_anti_l : Y₁ * Y₀ * ρ = -(Y₀ * Y₁ * ρ) := by
    have h1 : X₀ * X₀ * ρ = (1 / 2 : ℂ) • ((2 : ℂ) • ρ + (Y₀ * Y₁ * ρ + Y₁ * Y₀ * ρ)) := by
      rw [mul_assoc, hX₀ρ, CStarMatrix.mul_smul, mul_add, hc_l hc₀₀, hc_l hc₀₁, hX₀ρ]
      simp only [CStarMatrix.mul_smul, mul_add, ← smul_add, smul_smul]; simp only [← mul_assoc]
      rw [hc_sq, hY₀_sq_l, hY₁_sq_l]; congr 1; rw [two_smul ℂ]; abel
    have h2 : ρ = ρ + (1 / 2 : ℂ) • (Y₀ * Y₁ * ρ + Y₁ * Y₀ * ρ) := by
      calc ρ = X₀ * X₀ * ρ := hX₀_sq_l.symm
        _ = _ := by rw [h1, smul_add, smul_smul]; norm_num
    have h0 := congrArg (fun M ↦ (2 : ℂ) • (M - ρ)) h2.symm
    simp only [add_sub_cancel_left, smul_smul, sub_self, smul_zero] at h0; norm_num at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hY_anti_r : ρ * Y₀ * Y₁ = -(ρ * Y₁ * Y₀) := by
    simpa [star_mul, star_neg, star_of_nonneg hρ.nonneg, hY₀s, hY₁s, mul_assoc] using
      congrArg star hY_anti_l
  have hX₀X₁_l : X₀ * X₁ * ρ = Y₀ * Y₁ * ρ := by
    rw [mul_assoc, hX₁ρ, CStarMatrix.mul_smul, mul_sub, hc_l hc₀₀, hc_l hc₀₁, hX₀ρ]
    simp only [CStarMatrix.mul_smul, mul_add, ← smul_sub, smul_smul]; simp only [← mul_assoc]
    rw [hc_sq, hY₀_sq_l, hY₁_sq_l, hY_anti_l,
      show ρ + Y₀ * Y₁ * ρ - (-(Y₀ * Y₁ * ρ) + ρ) = (2 : ℂ) • (Y₀ * Y₁ * ρ) by
        rw [two_smul ℂ]; abel, smul_smul]; norm_num
  have hX₀X₁_r : ρ * X₀ * X₁ = ρ * Y₀ * Y₁ := by
    rw [hρX₀, CStarMatrix.smul_mul, add_mul, hc_r hc₁₀, hc_r hc₁₁, hρX₁]
    simp only [CStarMatrix.smul_mul, sub_mul, ← smul_add, smul_smul]
    rw [hc_sq, hY₀_sq_r, hY₁_sq_r,
      show ρ - ρ * Y₁ * Y₀ + (ρ * Y₀ * Y₁ - ρ) = -(ρ * Y₁ * Y₀) + ρ * Y₀ * Y₁ by abel,
      ← hY_anti_r, ← two_smul ℂ, smul_smul]; norm_num
  have hcyc_swap (U : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (hU₀ : X₀ * U = U * X₀) (hU₁ : X₁ * U = U * X₁) :
      CStarMatrix.trace (X₀ * X₁ * ρ * U) = CStarMatrix.trace (ρ * X₀ * X₁ * U) := by
    calc CStarMatrix.trace (X₀ * X₁ * ρ * U)
        = CStarMatrix.trace ((U * X₀ * X₁) * ρ) := by
          rw [CStarMatrix.trace_mul_comm]; simp only [mul_assoc]
      _ = CStarMatrix.trace (ρ * (X₀ * X₁ * U)) := by
          rw [← hU₀, mul_assoc X₀ U X₁, ← hU₁, ← mul_assoc, CStarMatrix.trace_mul_comm]
      _ = CStarMatrix.trace (ρ * X₀ * X₁ * U) := by simp only [mul_assoc]
  have htr_Y₀ : CStarMatrix.trace (ρ * Y₀) = 0 := eq_zero_of_trace_eq_neg <| by
    have hs : CStarMatrix.trace (ρ * Y₀) = CStarMatrix.trace ((ρ * Y₁) * (Y₁ * Y₀)) := by
      conv_lhs => rw [← hY₁_sq_r, mul_assoc (ρ * Y₁) Y₁ Y₀]
    conv_lhs =>
      rw [hs, CStarMatrix.trace_mul_comm, ← mul_assoc (Y₁ * Y₀) ρ Y₁, hY_anti_l, ← hX₀X₁_l,
        neg_mul, CStarMatrix.trace_neg, hcyc_swap Y₁ hc₀₁ hc₁₁, hX₀X₁_r,
        mul_assoc (ρ * Y₀) Y₁ Y₁, CStarMatrix.trace_mul_comm (ρ * Y₀), ← mul_assoc, hY₁_sq_l]
  have htr_Y₁ : CStarMatrix.trace (ρ * Y₁) = 0 := eq_zero_of_trace_eq_neg <| by
    have hs : CStarMatrix.trace (ρ * Y₁) = CStarMatrix.trace ((ρ * Y₀) * (Y₀ * Y₁)) := by
      conv_lhs => rw [← hY₀_sq_r, mul_assoc (ρ * Y₀) Y₀ Y₁]
    conv_lhs =>
      rw [hs, CStarMatrix.trace_mul_comm, ← mul_assoc (Y₀ * Y₁) ρ Y₀, ← hX₀X₁_l,
        hcyc_swap Y₀ hc₀₀ hc₁₀, hX₀X₁_r, hY_anti_r, neg_mul, CStarMatrix.trace_neg,
        mul_assoc (ρ * Y₁) Y₀ Y₀, CStarMatrix.trace_mul_comm (ρ * Y₁), ← mul_assoc, hY₀_sq_l]
  have htr_X₀ : CStarMatrix.trace (ρ * X₀) = 0 := by
    rw [hρX₀, CStarMatrix.trace_smul, CStarMatrix.trace_add, htr_Y₀, htr_Y₁, add_zero, smul_zero]
  have htr_X₁ : CStarMatrix.trace (ρ * X₁) = 0 := by
    rw [hρX₁, CStarMatrix.trace_smul, CStarMatrix.trace_sub, htr_Y₀, htr_Y₁, sub_zero, smul_zero]
  have htr_Y₀Y₁_re : (CStarMatrix.trace (Y₀ * Y₁ * ρ)).re = 0 := by
    have hconj : star (CStarMatrix.trace (Y₀ * Y₁ * ρ)) = -CStarMatrix.trace (Y₀ * Y₁ * ρ) := by
      rw [← CStarMatrix.trace_conjTranspose]
      change CStarMatrix.trace (star (Y₀ * Y₁ * ρ)) = -CStarMatrix.trace (Y₀ * Y₁ * ρ)
      rw [star_mul, star_mul, star_of_nonneg hρ.nonneg, hY₁s, hY₀s,
        CStarMatrix.trace_mul_comm ρ (Y₁ * Y₀), hY_anti_l, CStarMatrix.trace_neg]
    have hre := congrArg Complex.re hconj
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith
  have htr_X₀Y₀ : CStarMatrix.trace (ρ * (X₀ * Y₀)) =
      c * (1 - CStarMatrix.trace (Y₀ * Y₁ * ρ)) := by
    rw [← mul_assoc, hρX₀, CStarMatrix.smul_mul, add_mul, CStarMatrix.trace_smul,
      CStarMatrix.trace_add, smul_eq_mul, hY₀_sq_r, hρ.trace_eq_one, mul_assoc ρ Y₁ Y₀,
      CStarMatrix.trace_mul_comm ρ (Y₁ * Y₀), hY_anti_l, CStarMatrix.trace_neg, sub_eq_add_neg]
  have hc_re : c.re = (Real.sqrt 2)⁻¹ := by
    dsimp only [c]; rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have htr_Y₀Y₁ : CStarMatrix.trace (Y₀ * Y₁ * ρ) = 0 := by
    have him0 : (CStarMatrix.trace (ρ * (X₀ * Y₀))).im = 0 :=
      im_trace_mul_eq_zero_of_isSelfAdjoint (star_of_nonneg hρ.nonneg)
        (by rw [star_mul, hY₀s, hX₀s, hc₀₀])
    have hc_im : c.im = 0 := by dsimp only [c]; rw [← Complex.ofReal_inv, Complex.ofReal_im]
    rw [htr_X₀Y₀, Complex.mul_im] at him0
    simp only [hc_re, hc_im, Complex.sub_im, Complex.one_im, zero_sub, zero_mul, add_zero,
      mul_neg, neg_eq_zero] at him0
    exact Complex.ext htr_Y₀Y₁_re ((mul_eq_zero.mp him0).resolve_left
      (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'))
  have htr_00 : CStarMatrix.trace (ρ * (X₀ * Y₀)) = c := by rw [htr_X₀Y₀, htr_Y₀Y₁]; simp
  have htr_01 : CStarMatrix.trace (ρ * (X₀ * Y₁)) = c := by
    rw [← mul_assoc, hρX₀, CStarMatrix.smul_mul, add_mul, CStarMatrix.trace_smul,
      CStarMatrix.trace_add, smul_eq_mul, mul_assoc ρ Y₀ Y₁,
      CStarMatrix.trace_mul_comm ρ (Y₀ * Y₁), htr_Y₀Y₁, hY₁_sq_r, hρ.trace_eq_one]; simp
  have htr_10 : CStarMatrix.trace (ρ * (X₁ * Y₀)) = c := by
    rw [← mul_assoc, hρX₁, CStarMatrix.smul_mul, sub_mul, CStarMatrix.trace_smul,
      CStarMatrix.trace_sub, smul_eq_mul, hY₀_sq_r, hρ.trace_eq_one, mul_assoc ρ Y₁ Y₀,
      CStarMatrix.trace_mul_comm ρ (Y₁ * Y₀), hY_anti_l, CStarMatrix.trace_neg, htr_Y₀Y₁]; simp
  have htr_11 : CStarMatrix.trace (ρ * (X₁ * Y₁)) = -c := by
    rw [← mul_assoc, hρX₁, CStarMatrix.smul_mul, sub_mul, CStarMatrix.trace_smul,
      CStarMatrix.trace_sub, smul_eq_mul, mul_assoc ρ Y₀ Y₁,
      CStarMatrix.trace_mul_comm ρ (Y₀ * Y₁), htr_Y₀Y₁, hY₁_sq_r, hρ.trace_eq_one]; simp
  have hnc_re : (-c).re = -(Real.sqrt 2)⁻¹ := by rw [Complex.neg_re, hc_re]
  ext x y a b; rw [tsirelsonBox_prob x y a b]
  refine fin2_prob_of_zero_marg_corr hρ ?_ ?_ ?_ x y a b
  · intro x'; fin_cases x'
    · exact (congrArg Complex.re htr_X₀).trans Complex.zero_re
    · exact (congrArg Complex.re htr_X₁).trans Complex.zero_re
  · intro y'; fin_cases y'
    · exact (congrArg Complex.re htr_Y₀).trans Complex.zero_re
    · exact (congrArg Complex.re htr_Y₁).trans Complex.zero_re
  · intro x' y'; fin_cases x' <;> fin_cases y'
    · rw [ite_eq_right_iff.mpr (by simp)]; exact (congrArg Complex.re htr_00).trans hc_re
    · rw [ite_eq_right_iff.mpr (by simp)]; exact (congrArg Complex.re htr_01).trans hc_re
    · rw [ite_eq_right_iff.mpr (by simp)]; exact (congrArg Complex.re htr_10).trans hc_re
    · rw [ite_eq_left_iff.mpr (by simp)]; exact (congrArg Complex.re htr_11).trans hnc_re

end TsirelsonUniqueness

/-! ### Rationality of the Magic-Square box and non-convertibility -/

section RationalityAndImpossibility

/-- A complex number is a Gaussian rational `r + s * i` (`r, s : ℚ`) if both its real and
imaginary parts are rational numbers. -/
def IsGaussianRat (z : ℂ) : Prop := (∃ r : ℚ, z.re = r) ∧ (∃ s : ℚ, z.im = s)

/-- Characterization of `IsGaussianRat`. -/
theorem isGaussianRat_iff (z : ℂ) :
    IsGaussianRat z ↔ (∃ r : ℚ, z.re = r) ∧ (∃ s : ℚ, z.im = s) := by exact Iff.rfl

private lemma isGaussianRat_ratCast (q : ℚ) : IsGaussianRat (q : ℂ) :=
  ⟨⟨q, by simp⟩, ⟨0, by simp⟩⟩

private lemma isGaussianRat_zero : IsGaussianRat 0 := by simpa using isGaussianRat_ratCast 0
private lemma isGaussianRat_one : IsGaussianRat 1 := by simpa using isGaussianRat_ratCast 1
private lemma isGaussianRat_I : IsGaussianRat Complex.I := ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

private lemma isGaussianRat_neg {z : ℂ} (hz : IsGaussianRat z) : IsGaussianRat (-z) := by
  rcases hz with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩; exact ⟨⟨-r, by simp [hr]⟩, ⟨-s, by simp [hs]⟩⟩

private lemma isGaussianRat_add {z w : ℂ} (hz : IsGaussianRat z) (hw : IsGaussianRat w) :
    IsGaussianRat (z + w) := by
  rcases hz with ⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩; rcases hw with ⟨⟨r₂, hr₂⟩, ⟨s₂, hs₂⟩⟩
  exact ⟨⟨r₁ + r₂, by simp [hr₁, hr₂]⟩, ⟨s₁ + s₂, by simp [hs₁, hs₂]⟩⟩

private lemma isGaussianRat_mul {z w : ℂ} (hz : IsGaussianRat z) (hw : IsGaussianRat w) :
    IsGaussianRat (z * w) := by
  rcases hz with ⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩; rcases hw with ⟨⟨r₂, hr₂⟩, ⟨s₂, hs₂⟩⟩
  exact ⟨⟨r₁ * r₂ - s₁ * s₂, by simp [Complex.mul_re, hr₁, hr₂, hs₁, hs₂]⟩,
    ⟨r₁ * s₂ + s₁ * r₂, by simp [Complex.mul_im, hr₁, hr₂, hs₁, hs₂]⟩⟩

private lemma isGaussianRat_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsGaussianRat (f i)) : IsGaussianRat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGaussianRat_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact isGaussianRat_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def IsGaussianRatMatrix {m n : Type*} (A : CStarMatrix m n ℂ) : Prop :=
  ∀ i j, IsGaussianRat (A i j)

private lemma isGaussianRatMatrix_one {m : Type*} [DecidableEq m] :
    IsGaussianRatMatrix (1 : CStarMatrix m m ℂ) := fun i j ↦ by
  by_cases h : i = j
  · subst h; simpa using isGaussianRat_one
  · simpa [h] using isGaussianRat_zero

private lemma isGaussianRatMatrix_add {m n : Type*} {A B : CStarMatrix m n ℂ}
    (hA : IsGaussianRatMatrix A) (hB : IsGaussianRatMatrix B) : IsGaussianRatMatrix (A + B) :=
  fun i j ↦ isGaussianRat_add (hA i j) (hB i j)

private lemma isGaussianRatMatrix_smul {m n : Type*} {c : ℂ} (hc : IsGaussianRat c)
    {A : CStarMatrix m n ℂ} (hA : IsGaussianRatMatrix A) : IsGaussianRatMatrix (c • A) :=
  fun i j ↦ isGaussianRat_mul hc (hA i j)

private lemma isGaussianRatMatrix_mul {m : Type*} [Fintype m] {A B : CStarMatrix m m ℂ}
    (hA : IsGaussianRatMatrix A) (hB : IsGaussianRatMatrix B) : IsGaussianRatMatrix (A * B) :=
  fun i j ↦ isGaussianRat_sum Finset.univ _ fun k _ ↦ isGaussianRat_mul (hA i k) (hB k j)

private lemma isGaussianRatMatrix_kron {m₁ m₂ : Type*} {A : CStarMatrix m₁ m₁ ℂ}
    {B : CStarMatrix m₂ m₂ ℂ} (hA : IsGaussianRatMatrix A) (hB : IsGaussianRatMatrix B) :
    IsGaussianRatMatrix (kron A B) := by
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [kron_apply]; exact isGaussianRat_mul (hA i₁ j₁) (hB i₂ j₂)

private lemma isGaussianRatMatrix_eprState : IsGaussianRatMatrix eprState := by
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [eprState_apply]
  by_cases h : i₁ = i₂ ∧ j₁ = j₂
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]; simpa using isGaussianRat_ratCast (1 / 2)
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]; exact isGaussianRat_zero

private lemma isGaussianRatMatrix_merminPeresGrid (s : Fin 9) :
    IsGaussianRatMatrix (merminPeresGrid s) := by
  have hI : IsGaussianRatMatrix sigmaI := by rw [sigmaI_def]; exact isGaussianRatMatrix_one
  have hX : IsGaussianRatMatrix sigmaX := fun i j ↦ by
    rw [sigmaX_def]; change IsGaussianRat ((QuantumInformation.pauliXMat.map Complex.ofReal) i j)
    fin_cases i <;> fin_cases j <;> simp [isGaussianRat_zero, isGaussianRat_one]
  have hY : IsGaussianRatMatrix sigmaY := fun i j ↦ by
    rw [sigmaY_def]; change IsGaussianRat (QuantumInformation.pauliYMat i j)
    fin_cases i <;> fin_cases j <;> simp [isGaussianRat_zero, isGaussianRat_neg, isGaussianRat_I]
  have hZ : IsGaussianRatMatrix sigmaZ := fun i j ↦ by
    rw [sigmaZ_def]; change IsGaussianRat ((QuantumInformation.pauliZMat.map Complex.ofReal) i j)
    fin_cases i <;> fin_cases j <;>
      simp [isGaussianRat_zero, isGaussianRat_neg, isGaussianRat_one]
  rw [merminPeresGrid_apply]
  fin_cases s <;> apply isGaussianRatMatrix_kron <;>
    first | exact hI | exact hX | exact hY | exact hZ

private lemma isGaussianRatMatrix_halfSpinProj (s : Fin 9) (b : Bool) :
    IsGaussianRatMatrix ((1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • merminPeresGrid s)) := by
  have hb : IsGaussianRat (bitSpin b : ℂ) := by
    cases b <;> simp [bitSpin_false, bitSpin_true, isGaussianRat_one, isGaussianRat_neg]
  exact isGaussianRatMatrix_smul (by simpa using isGaussianRat_ratCast (1 / 2))
    (isGaussianRatMatrix_add isGaussianRatMatrix_one
      (isGaussianRatMatrix_smul hb (isGaussianRatMatrix_merminPeresGrid s)))

/-- **Rationality of the Magic-Square box**: every probability entry of `msgOptCorrelation` is a
rational number. -/
theorem msgOptCorrelation_rational (x : Fin 6) (z : Fin 9) (a : Fin 3 → Bool) (b : Bool) :
    ∃ q : ℚ, msgOptCorrelation.prob x z a b = (q : ℝ) := by
  have hA : IsGaussianRatMatrix (msgAlicePOVM x a) := by
    rw [msgAlicePOVM_apply]; exact isGaussianRatMatrix_mul (isGaussianRatMatrix_mul
      (isGaussianRatMatrix_halfSpinProj _ _) (isGaussianRatMatrix_halfSpinProj _ _))
      (isGaussianRatMatrix_halfSpinProj _ _)
  have hB : IsGaussianRatMatrix (msgBobPOVM z b) := by
    rw [msgBobPOVM_apply]; exact isGaussianRatMatrix_halfSpinProj z b
  have hρ : IsGaussianRatMatrix msgOptState := by
    rw [msgOptState_def]; intro i j
    change IsGaussianRat ((kron eprState eprState) (msgQubitPerm.symm i) (msgQubitPerm.symm j))
    exact isGaussianRatMatrix_kron isGaussianRatMatrix_eprState isGaussianRatMatrix_eprState _ _
  have hM := isGaussianRatMatrix_mul hρ (isGaussianRatMatrix_kron hA hB)
  rw [msgOptCorrelation_def, bipartiteQuantumCorrelation_prob, CStarMatrix.trace_def,
    Matrix.trace]
  exact (isGaussianRat_sum Finset.univ _ fun i _ ↦ hM i i).1

/-- The optimal Magic-Square correlation `msgOptCorrelation` is quantum-realizable. -/
theorem isQuantumCorrelation_msgOptCorrelation : IsQuantumCorrelation msgOptCorrelation := by
  rw [msgOptCorrelation_def]
  exact isQuantumCorrelation_bipartiteQuantumCorrelation msgOptState
    isDensityMatrix_msgOptState msgAlicePOVM msgBobPOVM

private lemma isRat_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, ∃ q : ℚ, f i = (q : ℝ)) : ∃ q : ℚ, ∑ i ∈ s, f i = (q : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨q₁, hq₁⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨q₂, hq₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact ⟨q₁ + q₂, by rw [Finset.sum_insert ha, hq₁, hq₂, Rat.cast_add]⟩

/-- **Deterministic wirings preserve rationality**: if every entry of `P` is rational, then every
entry of `w.apply P` is rational for any deterministic local wiring `w`. -/
theorem detWiring_preserves_rational {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₂] [DecidableEq B₂]
    (w : DetWiring X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂) {P : Correlation X₁ Y₁ A₁ B₁}
    (hP : ∀ x₁ y₁ a₁ b₁, ∃ q : ℚ, P.prob x₁ y₁ a₁ b₁ = (q : ℝ))
    (x₂ : X₂) (y₂ : Y₂) (a₂ : A₂) (b₂ : B₂) :
    ∃ q : ℚ, (w.apply P).prob x₂ y₂ a₂ b₂ = (q : ℝ) := by
  rw [DetWiring.apply_prob]
  refine isRat_finset_sum Finset.univ _ fun a₁ _ ↦ isRat_finset_sum Finset.univ _ fun b₁ _ ↦ ?_
  by_cases h : w.postA x₂ a₁ = a₂ ∧ w.postB y₂ b₁ = b₂
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]; exact hP (w.preA x₂) (w.preB y₂) a₁ b₁
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]; exact ⟨0, by simp⟩

/-- **Irrationality of the Tsirelson box**: no probability entry of `tsirelsonBox` equals a
rational number. -/
theorem irrational_tsirelsonBox_prob (x y a b : Fin 2) :
    ¬ ∃ q : ℚ, tsirelsonBox.prob x y a b = (q : ℝ) := by
  rintro ⟨q, hq⟩; rw [tsirelsonBox_prob] at hq
  have hdiv : Irrational (Real.sqrt 2 / ((8 : ℚ) : ℝ)) :=
    irrational_sqrt_two.div_ratCast (by norm_num)
  by_cases h : a + b = x * y
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)] at hq
    exact (hdiv.ratCast_add (1 / 4 : ℚ)).ne_rat q
      (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hq)
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)] at hq
    exact (hdiv.ratCast_sub (1 / 4 : ℚ)).ne_rat q
      (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hq)

/-- **Impossibility of DI-LOSR conversion from the Magic-Square box to the Tsirelson box**:
no `DILOSRWiring` maps `msgOptCorrelation` to `tsirelsonBox`. -/
theorem not_exists_diLosr_msg_to_tsirelson :
    ¬ ∃ Λ : DILOSRWiring (Fin 6) (Fin 9) (Fin 3 → Bool) Bool (Fin 2) (Fin 2) (Fin 2) (Fin 2),
      Λ.apply msgOptCorrelation = tsirelsonBox := by
  rintro ⟨Λ, hΛ⟩; let M : ℝ := 1 / 2 + Real.sqrt 2 / 4
  have hsum_eq : ∑ r : Fin Λ.numSeeds,
      Λ.prob r * gameScore chshGame ((Λ.wiring r).apply msgOptCorrelation) = M := by
    rw [← DILOSRWiring.gameScore_apply chshGame Λ msgOptCorrelation, hΛ, gameScore_tsirelsonBox]
  have hbound (r : Fin Λ.numSeeds) :
      gameScore chshGame ((Λ.wiring r).apply msgOptCorrelation) ≤ M :=
    chsh_tsirelson_bound (isQuantumCorrelation_detWiring (Λ.wiring r)
      isQuantumCorrelation_msgOptCorrelation)
  have hdiff_zero : ∑ r : Fin Λ.numSeeds,
      Λ.prob r * (M - gameScore chshGame ((Λ.wiring r).apply msgOptCorrelation)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Λ.prob_sum, one_mul, hsum_eq,
      sub_self]
  obtain ⟨r₀, hr₀⟩ : ∃ r : Fin Λ.numSeeds, 0 < Λ.prob r := by
    by_contra hnone; push Not at hnone
    linarith [Λ.prob_sum, show ∑ r : Fin Λ.numSeeds, Λ.prob r = 0 from
      Finset.sum_eq_zero fun r _ ↦ le_antisymm (hnone r) (Λ.prob_nonneg r)]
  have hr₀_prod := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    mul_nonneg (Λ.prob_nonneg r) (sub_nonneg.mpr (hbound r))).mp
      hdiff_zero r₀ (Finset.mem_univ r₀)
  have hdet_eq : (Λ.wiring r₀).apply msgOptCorrelation = tsirelsonBox := chsh_tsirelson_unique
    (isQuantumCorrelation_detWiring (Λ.wiring r₀) isQuantumCorrelation_msgOptCorrelation)
    (sub_eq_zero.mp ((mul_eq_zero.mp hr₀_prod).resolve_left hr₀.ne')).symm
  obtain ⟨q, hq⟩ := detWiring_preserves_rational (Λ.wiring r₀) msgOptCorrelation_rational 0 0 0 0
  rw [hdet_eq] at hq; exact irrational_tsirelsonBox_prob 0 0 0 0 ⟨q, hq⟩

/-- Corollary: no DI-LOSR wiring can convert `msgOptCorrelation` into any quantum-realizable
correlation that achieves the CHSH Tsirelson bound `1 / 2 + Real.sqrt 2 / 4`. -/
theorem not_exists_diLosr_msg_to_chshOpt
    {P : Correlation (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hP : IsQuantumCorrelation P) (hscore : gameScore chshGame P = 1 / 2 + Real.sqrt 2 / 4) :
    ¬ ∃ Λ : DILOSRWiring (Fin 6) (Fin 9) (Fin 3 → Bool) Bool (Fin 2) (Fin 2) (Fin 2) (Fin 2),
      Λ.apply msgOptCorrelation = P := by
  rw [chsh_tsirelson_unique hP hscore]; exact not_exists_diLosr_msg_to_tsirelson

end RationalityAndImpossibility

end Papers.arxiv_2505_13537
