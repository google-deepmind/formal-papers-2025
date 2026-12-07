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

public import Papers.arxiv_2505_13537.TwoChshGame

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Optimized 2-CHSH Non-Local Game (`2-CHSH-OPT`)

Formalization of `2-CHSH-OPT` from `arXiv:2505.13537v1` under standard Lean axioms.

## Main declarations

- `optAliceSingle`, `optBobSingle`, `twoChshOptAliceObs`, `twoChshOptBobObs`,
  `twoChshOptAliceProj`, `twoChshOptBobProj`: single-qubit observables and 16-projector arrays.
- `twoChshOptProbMatrix`, `normalizeBellMatrix`, `twoChshOptScore`, `twoChshOptBellOp`,
  `twoChshOptScore_depolarized_eq`: probability matrix, affine Bell-matrix normalization, and
  4-qubit depolarizing Bernstein decomposition.
- `twoChshOptLPObjective`, `twoChshOptLPFeasible`, `twoChshOptLocalBound`, `twoChshOptMaxDetScore`,
  `twoChshOpt_localBound_eq_max_det`, `twoChshLPWitness`: linear-program objective and
  feasibility, deterministic local-bound characterization, and analytical separation witness.

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. IV.B.1–IV.B.2, V.A, Apps. A & C):
  - 2-CHSH-OPT Strategy, Score, and Local/Quantum Bounds (Definitions IV.37–IV.39, Eqs. (23)–(24),
    lines 788–825).
  - Linear Program (Sec. IV.B.2, lines 827–836), score derivation (App. A, lines 1312–1334), and
    local-bound algorithm (App. C, Algorithm 2, lines 1384–1424).

## Formalization notes

- Because the numerical LP solver's tabulated `16 × 16` Bell matrices (`Sec. IV.B.2`,
  `main.tex:827–836`) are generated externally by Python/MATLAB scripts and omitted from `main.tex`,
  the LP framework, affine normalization, local-bound theorem, and depolarized score decomposition
  are formalized parametrically over arbitrary `16 × 16` real matrices `B`, paired with the
  explicit analytical LP-feasible separation witness `twoChshLPWitness`.
-/

public section

namespace Papers.arxiv_2505_13537

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

section Helpers

private lemma reindexCStar_add {m n : Type*} (e : m ≃ n) (A B : CStarMatrix m m ℂ) :
    reindexCStar e (A + B) = reindexCStar e A + reindexCStar e B := by ext i j; simp

private lemma reindexCStar_smul {m n : Type*} (e : m ≃ n) (c : ℂ) (A : CStarMatrix m m ℂ) :
    reindexCStar e (c • A) = c • reindexCStar e A := by ext i j; simp

private lemma trace_reindex_toFin4Prod_kron (ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
    ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) (M N : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    CStarMatrix.trace (reindexCStar toFin4ProdEquiv ρ *
      kron (reindexCStar fin2ProdEquivFin4 M) (reindexCStar fin2ProdEquivFin4 N)) =
      CStarMatrix.trace (ρ * kron M N) := by
  have hk : kron (reindexCStar fin2ProdEquivFin4 M) (reindexCStar fin2ProdEquivFin4 N) =
      reindexCStar toFin4ProdEquiv (kron M N) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [kron_apply, reindexCStar_apply, reindexCStar_apply, reindexCStar_apply]; rfl
  rw [hk, ← reindexCStar_mul, trace_reindexCStar]

private lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) : (∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]

private lemma sum_prod_swap_pairs {α : Type*} [Fintype α] (G : (α × α) → (α × α) → ℝ) :
    (∑ x : α, ∑ y : α, ∑ a : α, ∑ b : α, G (x, a) (y, b)) = ∑ p : α × α, ∑ q : α × α, G p q := by
  symm; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _]; exact Finset.sum_comm

private lemma sum_prod_margin_eq {Q : Type*} [Fintype Q] [DecidableEq Q] (pX : Q → Q → ℝ)
    (hsumX : ∀ x, ∑ a : Q, pX x a = 1) (x₀ a : Q) :
    (∑ f : Q → Q, if f x₀ = a then ∏ x, pX x (f x) else 0) = pX x₀ a := by
  have hF := Fintype.prod_sum fun x a' ↦
    if x = x₀ then (if a' = a then pX x a' else 0) else pX x a'
  have hL : (∏ x, ∑ a', if x = x₀ then (if a' = a then pX x a' else 0) else pX x a') =
      pX x₀ a := by rw [Finset.prod_eq_single x₀] <;> simp +contextual [hsumX]
  have hR : (∑ f : Q → Q, ∏ x, if x = x₀ then (if f x = a then pX x (f x) else 0)
      else pX x (f x)) = ∑ f : Q → Q, if f x₀ = a then ∏ x, pX x (f x) else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by
      by_cases hfx : f x₀ = a <;> simp only [hfx, ↓reduceIte]
      · exact Finset.prod_congr rfl fun x _ ↦ by by_cases hx : x = x₀ <;> simp [hx, hfx]
      · exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hfx])
  rw [← hR, ← hF, hL]

end Helpers

/-! ### Optimized 2-CHSH observables and 16-projector arrays -/

section TwoChshOptObservables

/-- Alice's single-qubit measurement observables for 2-CHSH-OPT (`x = 0 ↦ σ_x`, `x = 1 ↦ σ_z`). -/
noncomputable def optAliceSingle : Fin 2 → QuantumObservable (Fin 2) (Fin 2)
  | 0 => pauliXObs
  | 1 => pauliZObs
/-- Definitional unfolding of `optAliceSingle`. -/
theorem optAliceSingle_def : optAliceSingle = fun x ↦ if x = 0 then pauliXObs else pauliZObs := by
  funext x; fin_cases x <;> rfl
/-- Evaluation of `optAliceSingle` at input `0` (`σ_x`). -/
@[simp] theorem optAliceSingle_zero : optAliceSingle 0 = pauliXObs := by rfl
/-- Evaluation of `optAliceSingle` at input `1` (`σ_z`). -/
@[simp] theorem optAliceSingle_one : optAliceSingle 1 = pauliZObs := by rfl
/-- Pointwise evaluation of `optAliceSingle`. -/
theorem optAliceSingle_apply (x : Fin 2) :
    optAliceSingle x = if x = 0 then pauliXObs else pauliZObs := by fin_cases x <;> rfl
/-- Signed observable for `optAliceSingle 0` is `pauliXMat`. -/
theorem signedObservable_optAliceSingle_zero :
    signedObservable (optAliceSingle 0) = pauliXMat := by
  rw [optAliceSingle_zero, signedObservable_def, pauliXObs_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [CStarMatrix.sub_apply, pauliXMat_apply] <;> norm_num
/-- Signed observable for `optAliceSingle 1` is `pauliZMat`. -/
theorem signedObservable_optAliceSingle_one :
    signedObservable (optAliceSingle 1) = pauliZMat := by
  rw [optAliceSingle_one, signedObservable_def, pauliZObs_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [CStarMatrix.sub_apply, pauliZMat_apply]

/-- Self-adjointness of `(√2)⁻¹ • (σ_x - σ_z)`. -/
theorem star_inv_sqrt2_sub : star ((Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat)) =
    (Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat) := by
  rw [star_smul, star_sub, star_pauliXMat, star_pauliZMat, ← Complex.ofReal_inv,
    Complex.star_def, Complex.conj_ofReal]
/-- Involution identity `((√2)⁻¹ • (σ_x - σ_z))² = 1`. -/
theorem inv_sqrt2_sub_sq : ((Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat)) *
    ((Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat)) = 1 := by
  have h : (Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat) =
      (-1 : ℂ) • ((Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + (-1 : ℂ) • pauliXMat)) := by
    ext i j; simp [sub_eq_add_neg]; ring
  rw [h, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, one_mul, one_smul]
  exact inv_sqrt2_smul_pm_sq (-1) (by simp)

/-- Bob's single-qubit measurement observables for 2-CHSH-OPT
(`y = 0 ↦ (σ_x + σ_z)/√2`, `y = 1 ↦ (σ_x - σ_z)/√2`). -/
noncomputable def optBobSingle : Fin 2 → QuantumObservable (Fin 2) (Fin 2)
  | 0 => observableOfInvolution ((Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + (1 : ℂ) • pauliXMat))
      (star_inv_sqrt2_smul_add 1 (by simp)) (inv_sqrt2_smul_pm_sq 1 (by simp))
  | 1 => observableOfInvolution ((Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat))
      star_inv_sqrt2_sub inv_sqrt2_sub_sq
/-- Definitional unfolding of `optBobSingle`. -/
theorem optBobSingle_def : optBobSingle = fun
    | 0 => observableOfInvolution ((Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + (1 : ℂ) • pauliXMat))
        (star_inv_sqrt2_smul_add 1 (by simp)) (inv_sqrt2_smul_pm_sq 1 (by simp))
    | 1 => observableOfInvolution ((Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat))
        star_inv_sqrt2_sub inv_sqrt2_sub_sq := by funext y; fin_cases y <;> rfl
/-- Signed observable for `optBobSingle 0` is `(√2)⁻¹ • (σ_z + σ_x)`. -/
@[simp] theorem signedObservable_optBobSingle_zero :
    signedObservable (optBobSingle 0) = (Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + pauliXMat) := by
  rw [optBobSingle_def]; dsimp only; rw [signedObservable_ofInvolution, one_smul]
/-- Signed observable for `optBobSingle 1` is `(√2)⁻¹ • (σ_x - σ_z)`. -/
@[simp] theorem signedObservable_optBobSingle_one :
    signedObservable (optBobSingle 1) = (Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat) := by
  rw [optBobSingle_def]; dsimp only; rw [signedObservable_ofInvolution]
/-- Pointwise evaluation of `optBobSingle 0`. -/
@[simp] theorem optBobSingle_zero_apply (b : Fin 2) : optBobSingle 0 b = if b = 0 then
    (2 : ℂ)⁻¹ • (1 + (Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + pauliXMat)) else
    (2 : ℂ)⁻¹ • (1 - (Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + pauliXMat)) := by
  rw [optBobSingle_def]; dsimp only; rw [observableOfInvolution_apply, one_smul, one_div]
/-- Pointwise evaluation of `optBobSingle 1`. -/
@[simp] theorem optBobSingle_one_apply (b : Fin 2) : optBobSingle 1 b = if b = 0 then
    (2 : ℂ)⁻¹ • (1 + (Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat)) else
    (2 : ℂ)⁻¹ • (1 - (Real.sqrt 2 : ℂ)⁻¹ • (pauliXMat - pauliZMat)) := by
  rw [optBobSingle_def]; dsimp only; rw [observableOfInvolution_apply, one_div]
/-- Pointwise evaluation of `optBobSingle`. -/
theorem optBobSingle_apply (y b : Fin 2) :
    optBobSingle y b = if y = 0 then optBobSingle 0 b else optBobSingle 1 b := by
  fin_cases y <;> rfl

/-- `A₀⁺ = (I₂ + σ_x) / 2`. -/
noncomputable def optAlice0Plus : CStarMatrix (Fin 2) (Fin 2) ℂ := optAliceSingle 0 0
/-- Definitional unfolding of `optAlice0Plus`. -/
theorem optAlice0Plus_def : optAlice0Plus = optAliceSingle 0 0 := by rfl
/-- Entrywise evaluation of `optAlice0Plus`. -/
@[simp] theorem optAlice0Plus_apply (i j : Fin 2) : optAlice0Plus i j = (2 : ℂ)⁻¹ := by
  rw [optAlice0Plus_def, optAliceSingle_zero, pauliXObs_eq]; simp
/-- `A₀⁻ = (I₂ - σ_x) / 2`. -/
noncomputable def optAlice0Minus : CStarMatrix (Fin 2) (Fin 2) ℂ := optAliceSingle 0 1
/-- Definitional unfolding of `optAlice0Minus`. -/
theorem optAlice0Minus_def : optAlice0Minus = optAliceSingle 0 1 := by rfl
/-- Entrywise evaluation of `optAlice0Minus`. -/
@[simp] theorem optAlice0Minus_apply (i j : Fin 2) :
    optAlice0Minus i j = if i = j then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹ := by
  rw [optAlice0Minus_def, optAliceSingle_zero, pauliXObs_eq]; simp
/-- `A₁⁺ = (I₂ + σ_z) / 2`. -/
noncomputable def optAlice1Plus : CStarMatrix (Fin 2) (Fin 2) ℂ := optAliceSingle 1 0
/-- Definitional unfolding of `optAlice1Plus`. -/
theorem optAlice1Plus_def : optAlice1Plus = optAliceSingle 1 0 := by rfl
/-- Entrywise evaluation of `optAlice1Plus`. -/
@[simp] theorem optAlice1Plus_apply (i j : Fin 2) :
    optAlice1Plus i j = if i = 0 ∧ j = 0 then (1 : ℂ) else 0 := by
  rw [optAlice1Plus_def, optAliceSingle_one, pauliZObs_eq]; fin_cases i <;> fin_cases j <;> simp
/-- `A₁⁻ = (I₂ - σ_z) / 2`. -/
noncomputable def optAlice1Minus : CStarMatrix (Fin 2) (Fin 2) ℂ := optAliceSingle 1 1
/-- Definitional unfolding of `optAlice1Minus`. -/
theorem optAlice1Minus_def : optAlice1Minus = optAliceSingle 1 1 := by rfl
/-- Entrywise evaluation of `optAlice1Minus`. -/
@[simp] theorem optAlice1Minus_apply (i j : Fin 2) :
    optAlice1Minus i j = if i = 1 ∧ j = 1 then (1 : ℂ) else 0 := by
  rw [optAlice1Minus_def, optAliceSingle_one, pauliZObs_eq]; fin_cases i <;> fin_cases j <;> simp
/-- `B₀⁺ = (I₂ + (σ_x + σ_z)/√2) / 2`. -/
noncomputable def optBob0Plus : CStarMatrix (Fin 2) (Fin 2) ℂ := optBobSingle 0 0
/-- Definitional unfolding of `optBob0Plus`. -/
theorem optBob0Plus_def : optBob0Plus = optBobSingle 0 0 := by rfl
/-- Entrywise evaluation of `optBob0Plus`. -/
@[simp] theorem optBob0Plus_apply (i j : Fin 2) : optBob0Plus i j = (2 : ℂ)⁻¹ *
    ((if i = j then (1 : ℂ) else 0) + (Real.sqrt 2 : ℂ)⁻¹ * (pauliZMat i j + pauliXMat i j))
  := by rw [optBob0Plus_def, optBobSingle_zero_apply]; simp [CStarMatrix.one_apply]; ring
/-- `B₀⁻ = (I₂ - (σ_x + σ_z)/√2) / 2`. -/
noncomputable def optBob0Minus : CStarMatrix (Fin 2) (Fin 2) ℂ := optBobSingle 0 1
/-- Definitional unfolding of `optBob0Minus`. -/
theorem optBob0Minus_def : optBob0Minus = optBobSingle 0 1 := by rfl
/-- Entrywise evaluation of `optBob0Minus`. -/
@[simp] theorem optBob0Minus_apply (i j : Fin 2) : optBob0Minus i j = (2 : ℂ)⁻¹ *
    ((if i = j then (1 : ℂ) else 0) - (Real.sqrt 2 : ℂ)⁻¹ * (pauliZMat i j + pauliXMat i j))
  := by rw [optBob0Minus_def, optBobSingle_zero_apply]; simp [CStarMatrix.one_apply]; ring
/-- `B₁⁺ = (I₂ + (σ_x - σ_z)/√2) / 2`. -/
noncomputable def optBob1Plus : CStarMatrix (Fin 2) (Fin 2) ℂ := optBobSingle 1 0
/-- Definitional unfolding of `optBob1Plus`. -/
theorem optBob1Plus_def : optBob1Plus = optBobSingle 1 0 := by rfl
/-- Entrywise evaluation of `optBob1Plus`. -/
@[simp] theorem optBob1Plus_apply (i j : Fin 2) : optBob1Plus i j = (2 : ℂ)⁻¹ *
    ((if i = j then (1 : ℂ) else 0) + (Real.sqrt 2 : ℂ)⁻¹ * (pauliXMat i j - pauliZMat i j))
  := by rw [optBob1Plus_def, optBobSingle_one_apply]; simp [CStarMatrix.one_apply]
/-- `B₁⁻ = (I₂ - (σ_x - σ_z)/√2) / 2`. -/
noncomputable def optBob1Minus : CStarMatrix (Fin 2) (Fin 2) ℂ := optBobSingle 1 1
/-- Definitional unfolding of `optBob1Minus`. -/
theorem optBob1Minus_def : optBob1Minus = optBobSingle 1 1 := by rfl
/-- Entrywise evaluation of `optBob1Minus`. -/
@[simp] theorem optBob1Minus_apply (i j : Fin 2) : optBob1Minus i j = (2 : ℂ)⁻¹ *
    ((if i = j then (1 : ℂ) else 0) - (Real.sqrt 2 : ℂ)⁻¹ * (pauliXMat i j - pauliZMat i j))
  := by rw [optBob1Minus_def, optBobSingle_one_apply]; simp [CStarMatrix.one_apply]

/-- Equivalence `((x₁, x₂), (a₁, a₂)) ≃ Fin 16`. -/
def fin16Equiv : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 16 where
  toFun p := ⟨8 * p.1.1.1 + 4 * p.1.2.1 + 2 * p.2.1.1 + p.2.2.1, by omega⟩
  invFun i := ((⟨i.1 / 8, by omega⟩, ⟨(i.1 / 4) % 2, by omega⟩),
    (⟨(i.1 / 2) % 2, by omega⟩, ⟨i.1 % 2, by omega⟩))
  left_inv p := by rcases p with ⟨⟨⟨x₁, _⟩, ⟨x₂, _⟩⟩, ⟨⟨a₁, _⟩, ⟨a₂, _⟩⟩⟩; ext <;> simp <;> omega
  right_inv i := by rcases i with ⟨i, hi⟩; ext; simp; omega
/-- Pointwise evaluation of `fin16Equiv`. -/
theorem fin16Equiv_apply (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    fin16Equiv p = ⟨8 * p.1.1.1 + 4 * p.1.2.1 + 2 * p.2.1.1 + p.2.2.1, by omega⟩ := by rfl
/-- Pointwise evaluation of `fin16Equiv.symm`. -/
theorem fin16Equiv_symm_apply (i : Fin 16) : fin16Equiv.symm i =
    ((⟨i.1 / 8, by omega⟩, ⟨(i.1 / 4) % 2, by omega⟩),
      (⟨(i.1 / 2) % 2, by omega⟩, ⟨i.1 % 2, by omega⟩)) := by rfl

/-- Alice's 16-element two-qubit projector array. -/
noncomputable def twoChshOptAliceProj (i : Fin 16) :
    CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let p := fin16Equiv.symm i; kron (optAliceSingle p.1.1 p.2.1) (optAliceSingle p.1.2 p.2.2)
/-- Definitional unfolding of `twoChshOptAliceProj`. -/
theorem twoChshOptAliceProj_def : twoChshOptAliceProj = fun i ↦ let p := fin16Equiv.symm i
    kron (optAliceSingle p.1.1 p.2.1) (optAliceSingle p.1.2 p.2.2) := by rfl
/-- Entrywise evaluation of `twoChshOptAliceProj`. -/
@[simp] theorem twoChshOptAliceProj_apply (i : Fin 16) (u v : Fin 2 × Fin 2) :
    twoChshOptAliceProj i u v = optAliceSingle (fin16Equiv.symm i).1.1 (fin16Equiv.symm i).2.1
      u.1 v.1 * optAliceSingle (fin16Equiv.symm i).1.2 (fin16Equiv.symm i).2.2 u.2 v.2 := by rfl
/-- Evaluating `twoChshOptAliceProj` at `fin16Equiv (x, a)`. -/
theorem twoChshOptAliceProj_fin16Equiv (x a : Fin 2 × Fin 2) :
    twoChshOptAliceProj (fin16Equiv (x, a)) =
      kron (optAliceSingle x.1 a.1) (optAliceSingle x.2 a.2) := by
  rw [twoChshOptAliceProj_def]; simp only [Equiv.symm_apply_apply]
/-- Every element of `twoChshOptAliceProj` is positive semidefinite. -/
theorem twoChshOptAliceProj_nonneg (i : Fin 16) : 0 ≤ twoChshOptAliceProj i := by
  exact kron_nonneg ((optAliceSingle _).nonneg _) ((optAliceSingle _).nonneg _)
/-- For each question pair `x`, Alice's four outcome projectors sum to `1`. -/
theorem twoChshOptAliceProj_block_sum_eq_one (x : Fin 2 × Fin 2) :
    (∑ a : Fin 2 × Fin 2, twoChshOptAliceProj (fin16Equiv (x, a))) = 1 := by
  simp_rw [twoChshOptAliceProj_fin16Equiv, Fintype.sum_prod_type, ← kron_sum_right,
    (optAliceSingle x.2).sum_eq_one, ← kron_sum_left, (optAliceSingle x.1).sum_eq_one,
    kron_one_one]

/-- Bob's 16-element two-qubit projector array. -/
noncomputable def twoChshOptBobProj (j : Fin 16) :
    CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let p := fin16Equiv.symm j; kron (optBobSingle p.1.1 p.2.1) (optBobSingle p.1.2 p.2.2)
/-- Definitional unfolding of `twoChshOptBobProj`. -/
theorem twoChshOptBobProj_def : twoChshOptBobProj = fun j ↦ let p := fin16Equiv.symm j
    kron (optBobSingle p.1.1 p.2.1) (optBobSingle p.1.2 p.2.2) := by rfl
/-- Entrywise evaluation of `twoChshOptBobProj`. -/
@[simp] theorem twoChshOptBobProj_apply (j : Fin 16) (u v : Fin 2 × Fin 2) :
    twoChshOptBobProj j u v = optBobSingle (fin16Equiv.symm j).1.1 (fin16Equiv.symm j).2.1
      u.1 v.1 * optBobSingle (fin16Equiv.symm j).1.2 (fin16Equiv.symm j).2.2 u.2 v.2 := by rfl
/-- Evaluating `twoChshOptBobProj` at `fin16Equiv (y, b)`. -/
theorem twoChshOptBobProj_fin16Equiv (y b : Fin 2 × Fin 2) :
    twoChshOptBobProj (fin16Equiv (y, b)) = kron (optBobSingle y.1 b.1) (optBobSingle y.2 b.2) :=
  by rw [twoChshOptBobProj_def]; simp only [Equiv.symm_apply_apply]
/-- Every element of `twoChshOptBobProj` is positive semidefinite. -/
theorem twoChshOptBobProj_nonneg (j : Fin 16) : 0 ≤ twoChshOptBobProj j := by
  exact kron_nonneg ((optBobSingle _).nonneg _) ((optBobSingle _).nonneg _)
/-- For each question pair `y`, Bob's four outcome projectors sum to `1`. -/
theorem twoChshOptBobProj_block_sum_eq_one (y : Fin 2 × Fin 2) :
    (∑ b : Fin 2 × Fin 2, twoChshOptBobProj (fin16Equiv (y, b))) = 1 := by
  simp_rw [twoChshOptBobProj_fin16Equiv, Fintype.sum_prod_type, ← kron_sum_right,
    (optBobSingle y.2).sum_eq_one, ← kron_sum_left, (optBobSingle y.1).sum_eq_one, kron_one_one]

/-- Alice's 2-CHSH-OPT observables on `Fin 4` via `fin2ProdEquivFin4`. -/
noncomputable def twoChshOptAliceObs :
    (Fin 2 × Fin 2) → QuantumObservable (Fin 4) (Fin 2 × Fin 2) :=
  fun x ↦ reindexObservable fin2ProdEquivFin4
    (kronObservable (optAliceSingle x.1) (optAliceSingle x.2))
/-- Definitional unfolding of `twoChshOptAliceObs`. -/
theorem twoChshOptAliceObs_def : twoChshOptAliceObs = fun x ↦ reindexObservable fin2ProdEquivFin4
    (kronObservable (optAliceSingle x.1) (optAliceSingle x.2)) := by rfl
/-- Pointwise evaluation of `twoChshOptAliceObs`. -/
@[simp] theorem twoChshOptAliceObs_apply (x a : Fin 2 × Fin 2) : twoChshOptAliceObs x a =
    reindexCStar fin2ProdEquivFin4 (kron (optAliceSingle x.1 a.1) (optAliceSingle x.2 a.2)) := by
  rw [twoChshOptAliceObs_def, reindexObservable_apply, kronObservable_apply]

/-- Bob's 2-CHSH-OPT observables on `Fin 4` via `fin2ProdEquivFin4`. -/
noncomputable def twoChshOptBobObs :
    (Fin 2 × Fin 2) → QuantumObservable (Fin 4) (Fin 2 × Fin 2) :=
  fun y ↦ reindexObservable fin2ProdEquivFin4
    (kronObservable (optBobSingle y.1) (optBobSingle y.2))
/-- Definitional unfolding of `twoChshOptBobObs`. -/
theorem twoChshOptBobObs_def : twoChshOptBobObs = fun y ↦ reindexObservable fin2ProdEquivFin4
    (kronObservable (optBobSingle y.1) (optBobSingle y.2)) := by rfl
/-- Pointwise evaluation of `twoChshOptBobObs`. -/
@[simp] theorem twoChshOptBobObs_apply (y b : Fin 2 × Fin 2) : twoChshOptBobObs y b =
    reindexCStar fin2ProdEquivFin4 (kron (optBobSingle y.1 b.1) (optBobSingle y.2 b.2)) := by
  rw [twoChshOptBobObs_def, reindexObservable_apply, kronObservable_apply]

end TwoChshOptObservables

/-! ### Probability matrix, affine normalization, Bell score, and Appendix A expansion -/

section TwoChshOptScore

/-- Probability matrix `P_η ∈ Matrix (Fin 16) (Fin 16) ℝ`. -/
noncomputable def twoChshOptProbMatrix (ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
    ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun i j ↦
  (1 / 16 : ℝ) * (CStarMatrix.trace (ρ * kron (twoChshOptAliceProj i) (twoChshOptBobProj j))).re
/-- Definitional unfolding of `twoChshOptProbMatrix`. -/
theorem twoChshOptProbMatrix_def : twoChshOptProbMatrix = fun ρ ↦ Matrix.of fun i j ↦ (1 / 16 : ℝ)
    * (CStarMatrix.trace (ρ * kron (twoChshOptAliceProj i) (twoChshOptBobProj j))).re := by rfl
/-- Entrywise evaluation of `twoChshOptProbMatrix`. -/
@[simp] theorem twoChshOptProbMatrix_apply (ρ) (i j : Fin 16) : twoChshOptProbMatrix ρ i j =
    (1 / 16 : ℝ) *
      (CStarMatrix.trace (ρ * kron (twoChshOptAliceProj i) (twoChshOptBobProj j))).re := by rfl
/-- Every entry of `twoChshOptProbMatrix ρ` is nonnegative for a density matrix `ρ`. -/
theorem twoChshOptProbMatrix_nonneg {ρ} (hρ : CStarMatrix.IsDensityMatrix ρ) (i j : Fin 16) :
    0 ≤ twoChshOptProbMatrix ρ i j := by
  exact mul_nonneg (by norm_num) (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg hρ.nonneg
    (kron_nonneg (twoChshOptAliceProj_nonneg i) (twoChshOptBobProj_nonneg j)))).1
/-- Entries of `twoChshOptProbMatrix ρ` sum to `1` for any density matrix `ρ`. -/
theorem sum_twoChshOptProbMatrix {ρ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∑ i : Fin 16, ∑ j : Fin 16, twoChshOptProbMatrix ρ i j = 1 := by
  have hp {f : Fin 16 → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
      (hf : ∀ x, (∑ a, f (fin16Equiv (x, a))) = 1) : (∑ i : Fin 16, f i) = (4 : ℂ) • 1 := by
    rw [Fintype.sum_equiv fin16Equiv.symm _ (fun p ↦ f (fin16Equiv p)) (fun _ ↦ by simp),
      Fintype.sum_prod_type]; simp [hf, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [twoChshOptProbMatrix_apply, ← Finset.mul_sum]
  rw [show ∑ i : Fin 16, ∑ j : Fin 16,
      (CStarMatrix.trace (ρ * kron (twoChshOptAliceProj i) (twoChshOptBobProj j))).re = 16 by
    simp_rw [← Complex.re_sum, ← CStarMatrix.trace_sum, ← Finset.mul_sum, ← kron_sum_right,
      hp twoChshOptBobProj_block_sum_eq_one, ← kron_sum_left,
      hp twoChshOptAliceProj_block_sum_eq_one, kron_smul_left, kron_smul_right, kron_one_one,
      smul_smul, mul_smul_comm, mul_one, CStarMatrix.trace_smul, hρ.trace_eq_one, smul_eq_mul,
      mul_one]; norm_num]
  norm_num

/-- Minimum entry of a `16 × 16` real matrix. -/
@[irreducible] def bellMin (B : Matrix (Fin 16) (Fin 16) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 16 × Fin 16 ↦ B p.1 p.2)
/-- Definitional unfolding of `bellMin`. -/
theorem bellMin_def : bellMin = fun B : Matrix (Fin 16) (Fin 16) ℝ ↦
    Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 16 × Fin 16 ↦ B p.1 p.2) := by
  with_unfolding_all rfl
/-- Evaluation of `bellMin` at `B`. -/
theorem bellMin_apply (B : Matrix (Fin 16) (Fin 16) ℝ) : bellMin B =
    Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 16 × Fin 16 ↦ B p.1 p.2) := by
  rw [bellMin_def]
/-- `bellMin B` bounds every entry `B i j` from below. -/
theorem bellMin_le (B : Matrix (Fin 16) (Fin 16) ℝ) (i j : Fin 16) : bellMin B ≤ B i j := by
  rw [bellMin_apply]
  exact Finset.inf'_le (fun p : Fin 16 × Fin 16 ↦ B p.1 p.2) (Finset.mem_univ (i, j))
/-- Maximum entry of a `16 × 16` real matrix. -/
@[irreducible] def bellMax (B : Matrix (Fin 16) (Fin 16) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 16 × Fin 16 ↦ B p.1 p.2)
/-- Definitional unfolding of `bellMax`. -/
theorem bellMax_def : bellMax = fun B : Matrix (Fin 16) (Fin 16) ℝ ↦
    Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 16 × Fin 16 ↦ B p.1 p.2) := by
  with_unfolding_all rfl
/-- Evaluation of `bellMax` at `B`. -/
theorem bellMax_apply (B : Matrix (Fin 16) (Fin 16) ℝ) : bellMax B =
    Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 16 × Fin 16 ↦ B p.1 p.2) := by
  rw [bellMax_def]
/-- `bellMax B` bounds every entry `B i j` from above. -/
theorem le_bellMax (B : Matrix (Fin 16) (Fin 16) ℝ) (i j : Fin 16) : B i j ≤ bellMax B := by
  rw [bellMax_apply]
  exact Finset.le_sup' (fun p : Fin 16 × Fin 16 ↦ B p.1 p.2) (Finset.mem_univ (i, j))
/-- `bellMin B ≤ bellMax B` for every `16 × 16` real matrix `B`. -/
theorem bellMin_le_bellMax (B : Matrix (Fin 16) (Fin 16) ℝ) : bellMin B ≤ bellMax B :=
  (bellMin_le B 0 0).trans (le_bellMax B 0 0)

/-- Affine-normalized Bell matrix `(B - B^{min}) / (B^{max} - B^{min})`. -/
noncomputable def normalizeBellMatrix (B : Matrix (Fin 16) (Fin 16) ℝ) :
    Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun i j ↦
  if bellMin B < bellMax B then (B i j - bellMin B) / (bellMax B - bellMin B) else 0
/-- Definitional unfolding of `normalizeBellMatrix`. -/
theorem normalizeBellMatrix_def : normalizeBellMatrix = fun B ↦ Matrix.of fun i j ↦
  if bellMin B < bellMax B then (B i j - bellMin B) / (bellMax B - bellMin B) else 0 := by rfl
/-- Entrywise evaluation of `normalizeBellMatrix`. -/
@[simp] theorem normalizeBellMatrix_apply (B : Matrix (Fin 16) (Fin 16) ℝ) (i j : Fin 16) :
    normalizeBellMatrix B i j =
      if bellMin B < bellMax B then (B i j - bellMin B) / (bellMax B - bellMin B) else 0 := by rfl
/-- Simplified entry formula for `normalizeBellMatrix` when `bellMin B < bellMax B`. -/
theorem normalizeBellMatrix_apply_of_lt {B : Matrix (Fin 16) (Fin 16) ℝ}
    (hB : bellMin B < bellMax B) (i j : Fin 16) :
    normalizeBellMatrix B i j = (B i j - bellMin B) / (bellMax B - bellMin B) := by simp [hB]
/-- Every entry of `normalizeBellMatrix B` is nonnegative. -/
theorem normalizeBellMatrix_nonneg (B : Matrix (Fin 16) (Fin 16) ℝ) (i j : Fin 16) :
    0 ≤ normalizeBellMatrix B i j := by
  rw [normalizeBellMatrix_apply]; split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr (bellMin_le B i j)) (sub_nonneg.mpr h.le)
  · exact le_rfl
/-- Every entry of `normalizeBellMatrix B` is at most `1`. -/
theorem normalizeBellMatrix_le_one (B : Matrix (Fin 16) (Fin 16) ℝ) (i j : Fin 16) :
    normalizeBellMatrix B i j ≤ 1 := by
  rw [normalizeBellMatrix_apply]; split_ifs with h
  · exact (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right (le_bellMax B i j) _)
  · exact zero_le_one

/-- 2-CHSH-OPT score `Tr(P_η B̄ᵀ)`. -/
@[irreducible] noncomputable def twoChshOptScore
    (ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) (B : Matrix (Fin 16) (Fin 16) ℝ) : ℝ :=
  (twoChshOptProbMatrix ρ * (normalizeBellMatrix B).transpose).trace
/-- Definitional unfolding of `twoChshOptScore`. -/
theorem twoChshOptScore_def : twoChshOptScore = fun ρ B ↦
    (twoChshOptProbMatrix ρ * (normalizeBellMatrix B).transpose).trace := by
  with_unfolding_all rfl
/-- Evaluation of `twoChshOptScore` as the matrix trace `Tr(P_ρ B̄ᵀ)`. -/
theorem twoChshOptScore_apply (ρ) (B : Matrix (Fin 16) (Fin 16) ℝ) : twoChshOptScore ρ B =
    (twoChshOptProbMatrix ρ * (normalizeBellMatrix B).transpose).trace := by
  rw [twoChshOptScore_def]
/-- Sum expansion of `twoChshOptScore`. -/
theorem twoChshOptScore_eq_sum (ρ) (B : Matrix (Fin 16) (Fin 16) ℝ) : twoChshOptScore ρ B =
    ∑ i : Fin 16, ∑ j : Fin 16, twoChshOptProbMatrix ρ i j * normalizeBellMatrix B i j := by
  rw [twoChshOptScore_apply, Matrix.trace]; simp [Matrix.mul_apply]
/-- For any density matrix `ρ`, `twoChshOptScore ρ B ∈ [0, 1]`. -/
theorem twoChshOptScore_mem_Icc {ρ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (B : Matrix (Fin 16) (Fin 16) ℝ) : twoChshOptScore ρ B ∈ Set.Icc 0 1 := by
  rw [twoChshOptScore_eq_sum]
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (twoChshOptProbMatrix_nonneg hρ i j) (normalizeBellMatrix_nonneg B i j), ?_⟩
  calc _ ≤ ∑ i, ∑ j, twoChshOptProbMatrix ρ i j * 1 := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (normalizeBellMatrix_le_one B i j)
          (twoChshOptProbMatrix_nonneg hρ i j)
    _ = 1 := by simp_rw [mul_one, sum_twoChshOptProbMatrix hρ]

/-- Effective Bell operator `∑ B̄_{i,j} (A_i ⊗ B_j)`. -/
noncomputable def twoChshOptBellOp (B : Matrix (Fin 16) (Fin 16) ℝ) :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  ∑ i : Fin 16, ∑ j : Fin 16, ((normalizeBellMatrix B i j : ℝ) : ℂ) •
    kron (twoChshOptAliceProj i) (twoChshOptBobProj j)
/-- Definitional unfolding of `twoChshOptBellOp`. -/
theorem twoChshOptBellOp_def : twoChshOptBellOp = fun B ↦ ∑ i : Fin 16, ∑ j : Fin 16,
    ((normalizeBellMatrix B i j : ℝ) : ℂ) • kron (twoChshOptAliceProj i) (twoChshOptBobProj j) := by
  rfl
/-- Entrywise evaluation of `twoChshOptBellOp`. -/
theorem twoChshOptBellOp_apply (B : Matrix (Fin 16) (Fin 16) ℝ)
    (u v : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : twoChshOptBellOp B u v =
      ∑ i : Fin 16, ∑ j : Fin 16, (normalizeBellMatrix B i j : ℂ) *
        (twoChshOptAliceProj i u.1 v.1 * twoChshOptBobProj j u.2 v.2) := by
  rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩; rw [twoChshOptBellOp_def]
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, kron_apply]
/-- `twoChshOptBellOp B` is self-adjoint (Hermitian). -/
theorem isSelfAdjoint_twoChshOptBellOp (B : Matrix (Fin 16) (Fin 16) ℝ) :
    IsSelfAdjoint (twoChshOptBellOp B) := by
  rw [isSelfAdjoint_iff, twoChshOptBellOp_def]; simp_rw [star_sum, star_smul, Complex.star_def,
    Complex.conj_ofReal, star_kron, star_of_nonneg (twoChshOptAliceProj_nonneg _),
    star_of_nonneg (twoChshOptBobProj_nonneg _)]
/-- Trace formula `twoChshOptScore ρ B = (1 / 16) * Re Tr(ρ · twoChshOptBellOp B)`. -/
theorem twoChshOptScore_eq_trace_bellOp (ρ) (B : Matrix (Fin 16) (Fin 16) ℝ) :
    twoChshOptScore ρ B = (1 / 16 : ℝ) * (CStarMatrix.trace (ρ * twoChshOptBellOp B)).re := by
  rw [twoChshOptScore_eq_sum, twoChshOptBellOp_def]; dsimp only
  simp_rw [Finset.mul_sum, CStarMatrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, ofReal_trace_mul_re, twoChshOptProbMatrix_apply]; ring

/-- 4-qubit depolarized score splits into
`η⁴ k_ideal + η²(1 - η²) k_part + (1 - η²)² k_mixed`. -/
theorem twoChshOptScore_depolarized_eq {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (B : Matrix (Fin 16) (Fin 16) ℝ) :
    let O := twoChshOptBellOp B
    let ρ_ideal := permute4Qubit (kron eprState eprState)
    let ρ_p1 := permute4Qubit (kron eprState (maximallyMixed (Fin 2 × Fin 2)))
    let ρ_p2 := permute4Qubit (kron (maximallyMixed (Fin 2 × Fin 2)) eprState)
    let ρ_mix := permute4Qubit (kron (maximallyMixed (Fin 2 × Fin 2))
      (maximallyMixed (Fin 2 × Fin 2)))
    let k_ideal := (1 / 16 : ℝ) * (CStarMatrix.trace (ρ_ideal * O)).re
    let k_part := (1 / 16 : ℝ) *
      ((CStarMatrix.trace (ρ_p1 * O)).re + (CStarMatrix.trace (ρ_p2 * O)).re)
    let k_mixed := (1 / 16 : ℝ) * (CStarMatrix.trace (ρ_mix * O)).re
    twoChshOptScore (permute4Qubit (depolarizing4Qubit η hη0 hη1 (kron eprState eprState))) B =
      η ^ 4 * k_ideal + η ^ 2 * (1 - η ^ 2) * k_part + (1 - η ^ 2) ^ 2 * k_mixed := by
  intro O ρ_ideal ρ_p1 ρ_p2 ρ_mix k_ideal k_part k_mixed
  have h4 := depolarizing4Qubit_kron hη0 hη1
    isDensityMatrix_eprState.trace_eq_one isDensityMatrix_eprState.trace_eq_one
  rw [twoChshOptScore_eq_trace_bellOp, show permute4Qubit (depolarizing4Qubit η hη0 hη1
      (kron eprState eprState)) = ((η ^ 4 : ℝ) : ℂ) • ρ_ideal + ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ)
      • ρ_p1 + ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) • ρ_p2 + (((1 - η ^ 2) ^ 2 : ℝ) : ℂ) • ρ_mix from
    by simp only [ρ_ideal, ρ_p1, ρ_p2, ρ_mix, permute4Qubit_def, h4, reindexCStar_add,
      reindexCStar_smul, Complex.ofReal_pow]]
  simp only [CStarMatrix.add_mul, CStarMatrix.smul_mul, CStarMatrix.trace_add, Complex.add_re,
    ofReal_trace_mul_re]; dsimp only [k_ideal, k_part, k_mixed]; ring

end TwoChshOptScore

/-! ### Linear program, local bound, quantum score, and non-vacuity witness -/

section TwoChshOptBounds

/-- Bijection between 16-bit strings `s : Fin 16 → Fin 2` and deterministic 2-CHSH strategies. -/
def detStrategyEquiv : (Fin 16 → Fin 2) ≃
    ((Fin 2 × Fin 2 → Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Fin 2 × Fin 2)) where
  toFun s := (fun x ↦ let xi := 2 * x.1.1 + x.2.1; (s ⟨xi, by omega⟩, s ⟨xi + 4, by omega⟩),
    fun y ↦ let yi := 2 * y.1.1 + y.2.1; (s ⟨yi + 8, by omega⟩, s ⟨yi + 12, by omega⟩))
  invFun fg i :=
    if _ : i.1 < 4 then (fg.1 (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)).1
    else if _ : i.1 < 8 then (fg.1 (⟨(i.1 - 4) / 2, by omega⟩, ⟨(i.1 - 4) % 2, by omega⟩)).2
    else if _ : i.1 < 12 then (fg.2 (⟨(i.1 - 8) / 2, by omega⟩, ⟨(i.1 - 8) % 2, by omega⟩)).1
    else (fg.2 (⟨(i.1 - 12) / 2, by omega⟩, ⟨(i.1 - 12) % 2, by omega⟩)).2
  left_inv s := by ext i; fin_cases i <;> rfl
  right_inv fg := by
    rcases fg with ⟨f, g⟩; ext ⟨x₁, x₂⟩ <;> fin_cases x₁ <;> fin_cases x₂ <;> rfl
/-- Pointwise evaluation of `detStrategyEquiv`. -/
theorem detStrategyEquiv_apply (s : Fin 16 → Fin 2) : detStrategyEquiv s =
    (fun x ↦ let xi := 2 * x.1.1 + x.2.1; (s ⟨xi, by omega⟩, s ⟨xi + 4, by omega⟩),
     fun y ↦ let yi := 2 * y.1.1 + y.2.1; (s ⟨yi + 8, by omega⟩, s ⟨yi + 12, by omega⟩)) := by rfl
/-- Pointwise evaluation of `detStrategyEquiv.symm`. -/
theorem detStrategyEquiv_symm_apply
    (fg : (Fin 2 × Fin 2 → Fin 2 × Fin 2) × (Fin 2 × Fin 2 → Fin 2 × Fin 2)) (i : Fin 16) :
    detStrategyEquiv.symm fg i =
      if _ : i.1 < 4 then (fg.1 (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)).1
      else if _ : i.1 < 8 then (fg.1 (⟨(i.1 - 4) / 2, by omega⟩, ⟨(i.1 - 4) % 2, by omega⟩)).2
      else if _ : i.1 < 12 then (fg.2 (⟨(i.1 - 8) / 2, by omega⟩, ⟨(i.1 - 8) % 2, by omega⟩)).1
      else (fg.2 (⟨(i.1 - 12) / 2, by omega⟩, ⟨(i.1 - 12) % 2, by omega⟩)).2 := by rfl

/-- Deterministic score of a 16-bit local strategy `s : Fin 16 → Fin 2` for Bell matrix `B`. -/
noncomputable def twoChshOptDetScore (B : Matrix (Fin 16) (Fin 16) ℝ) (s : Fin 16 → Fin 2) : ℝ :=
  let fg := detStrategyEquiv s; (1 / 16 : ℝ) * ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
    normalizeBellMatrix B (fin16Equiv (x, fg.1 x)) (fin16Equiv (y, fg.2 y))
/-- Definitional unfolding of `twoChshOptDetScore`. -/
theorem twoChshOptDetScore_def : twoChshOptDetScore = fun B s ↦ let fg := detStrategyEquiv s
    (1 / 16 : ℝ) * ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
      normalizeBellMatrix B (fin16Equiv (x, fg.1 x)) (fin16Equiv (y, fg.2 y)) := by rfl
/-- Evaluation of `twoChshOptDetScore` at `(B, s)`. -/
theorem twoChshOptDetScore_apply (B : Matrix (Fin 16) (Fin 16) ℝ) (s : Fin 16 → Fin 2) :
    twoChshOptDetScore B s = (1 / 16 : ℝ) * ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
      normalizeBellMatrix B (fin16Equiv (x, (detStrategyEquiv s).1 x))
        (fin16Equiv (y, (detStrategyEquiv s).2 y)) := by rfl

/-- Linear-program objective `-∑ i j, P i j * c i j` from Sec. IV.B.2 (`main.tex:831`). -/
noncomputable def twoChshOptLPObjective (P c : Matrix (Fin 16) (Fin 16) ℝ) : ℝ :=
  -∑ i : Fin 16, ∑ j : Fin 16, P i j * c i j
/-- Definitional unfolding of `twoChshOptLPObjective`. -/
theorem twoChshOptLPObjective_def : twoChshOptLPObjective =
    fun P c ↦ -∑ i : Fin 16, ∑ j : Fin 16, P i j * c i j := by rfl
/-- Evaluation of `twoChshOptLPObjective` at `(P, c)`. -/
theorem twoChshOptLPObjective_apply (P c : Matrix (Fin 16) (Fin 16) ℝ) :
    twoChshOptLPObjective P c = -∑ i : Fin 16, ∑ j : Fin 16, P i j * c i j := by rfl

/-- Linear-program feasibility predicate on `16 × 16` Bell matrices. -/
def twoChshOptLPFeasible (c : Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  (∀ s : Fin 16 → Fin 2, 1 ≤ ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
    c (fin16Equiv (x, (detStrategyEquiv s).1 x)) (fin16Equiv (y, (detStrategyEquiv s).2 y))) ∧
    ∀ i j : Fin 16, -1 ≤ c i j ∧ c i j ≤ 1
/-- Definitional unfolding of `twoChshOptLPFeasible`. -/
theorem twoChshOptLPFeasible_def : twoChshOptLPFeasible = fun c ↦
    (∀ s : Fin 16 → Fin 2, 1 ≤ ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
      c (fin16Equiv (x, (detStrategyEquiv s).1 x)) (fin16Equiv (y, (detStrategyEquiv s).2 y))) ∧
      ∀ i j : Fin 16, -1 ≤ c i j ∧ c i j ≤ 1 := by rfl
/-- Characterization of `twoChshOptLPFeasible`. -/
theorem twoChshOptLPFeasible_iff (c : Matrix (Fin 16) (Fin 16) ℝ) : twoChshOptLPFeasible c ↔
    (∀ s : Fin 16 → Fin 2, 1 ≤ ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
      c (fin16Equiv (x, (detStrategyEquiv s).1 x)) (fin16Equiv (y, (detStrategyEquiv s).2 y))) ∧
      ∀ i j : Fin 16, -1 ≤ c i j ∧ c i j ≤ 1 := by rfl

/-- Correlation-level 2-CHSH-OPT score for any bipartite correlation `P`. -/
noncomputable def twoChshOptCorrScore (B : Matrix (Fin 16) (Fin 16) ℝ)
    (P : Correlation (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2)) : ℝ :=
  (1 / 16 : ℝ) * ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
    ∑ b : Fin 2 × Fin 2, normalizeBellMatrix B (fin16Equiv (x, a)) (fin16Equiv (y, b)) *
      P.prob x y a b
/-- Definitional unfolding of `twoChshOptCorrScore`. -/
theorem twoChshOptCorrScore_def : twoChshOptCorrScore = fun B P ↦ (1 / 16 : ℝ) *
    ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
      normalizeBellMatrix B (fin16Equiv (x, a)) (fin16Equiv (y, b)) * P.prob x y a b := by rfl
/-- Evaluation of `twoChshOptCorrScore` at `(B, P)`. -/
theorem twoChshOptCorrScore_apply (B : Matrix (Fin 16) (Fin 16) ℝ)
    (P : Correlation (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2)) :
    twoChshOptCorrScore B P = (1 / 16 : ℝ) * ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
      ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        normalizeBellMatrix B (fin16Equiv (x, a)) (fin16Equiv (y, b)) * P.prob x y a b := by rfl

/-- Correlation-level bridge: `twoChshOptCorrScore B` on the quantum correlation of
`reindexCStar toFin4ProdEquiv ρ` and `(twoChshOptAliceObs, twoChshOptBobObs)` equals
`twoChshOptScore ρ B`. -/
theorem twoChshOptCorrScore_quantumCorrelation {ρ}
    (hρ : CStarMatrix.IsDensityMatrix (reindexCStar toFin4ProdEquiv ρ))
    (B : Matrix (Fin 16) (Fin 16) ℝ) :
    twoChshOptCorrScore B (quantumCorrelation (reindexCStar toFin4ProdEquiv ρ) hρ
        twoChshOptAliceObs twoChshOptBobObs) = twoChshOptScore ρ B := by
  rw [twoChshOptCorrScore_apply, twoChshOptScore_eq_sum]
  simp_rw [quantumCorrelation_prob, twoChshOptAliceObs_apply, twoChshOptBobObs_apply,
    trace_reindex_toFin4Prod_kron, ← twoChshOptAliceProj_fin16Equiv,
    ← twoChshOptBobProj_fin16Equiv, Finset.mul_sum]
  rw [sum_prod_swap_pairs (fun p q ↦ (1 / 16 : ℝ) * (normalizeBellMatrix B (fin16Equiv p)
    (fin16Equiv q) * (CStarMatrix.trace (ρ * kron (twoChshOptAliceProj (fin16Equiv p))
      (twoChshOptBobProj (fin16Equiv q)))).re)),
    Fintype.sum_equiv fin16Equiv _ (fun i ↦ ∑ q, (1 / 16 : ℝ) * (normalizeBellMatrix B i
      (fin16Equiv q) * (CStarMatrix.trace (ρ * kron (twoChshOptAliceProj i)
        (twoChshOptBobProj (fin16Equiv q)))).re)) (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv fin16Equiv _
    (fun j ↦ twoChshOptProbMatrix ρ i j * normalizeBellMatrix B i j)
    (fun q ↦ by rw [twoChshOptProbMatrix_apply]; ring)

/-- Local (LHV) bound of a 2-CHSH-OPT configuration. -/
noncomputable def twoChshOptLocalBound (B : Matrix (Fin 16) (Fin 16) ℝ) : ℝ := sSup
  { r : ℝ | ∃ P : Correlation (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2),
    IsLHVCorrelation P ∧ twoChshOptCorrScore B P = r }
/-- Definitional unfolding of `twoChshOptLocalBound`. -/
theorem twoChshOptLocalBound_def : twoChshOptLocalBound = fun B ↦ sSup { r : ℝ |
    ∃ P : Correlation (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2),
      IsLHVCorrelation P ∧ twoChshOptCorrScore B P = r } := by rfl
/-- Evaluation of `twoChshOptLocalBound` at `B`. -/
theorem twoChshOptLocalBound_apply (B : Matrix (Fin 16) (Fin 16) ℝ) :
    twoChshOptLocalBound B = sSup { r : ℝ | ∃ P : Correlation (Fin 2 × Fin 2) (Fin 2 × Fin 2)
      (Fin 2 × Fin 2) (Fin 2 × Fin 2), IsLHVCorrelation P ∧ twoChshOptCorrScore B P = r } := by rfl

/-- Maximum deterministic score across all 16-bit local strategies `s : Fin 16 → Fin 2`. -/
noncomputable def twoChshOptMaxDetScore (B : Matrix (Fin 16) (Fin 16) ℝ) : ℝ :=
  (Finset.image (twoChshOptDetScore B) Finset.univ).max'
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ ↦ 0))⟩
/-- Definitional unfolding of `twoChshOptMaxDetScore`. -/
theorem twoChshOptMaxDetScore_def : twoChshOptMaxDetScore = fun B ↦
    (Finset.image (twoChshOptDetScore B) Finset.univ).max'
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ ↦ 0))⟩ := by rfl
/-- Evaluation of `twoChshOptMaxDetScore` at `B`. -/
theorem twoChshOptMaxDetScore_apply (B : Matrix (Fin 16) (Fin 16) ℝ) :
    twoChshOptMaxDetScore B = (Finset.image (twoChshOptDetScore B) Finset.univ).max'
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ ↦ 0))⟩ := by rfl
/-- Every deterministic 16-bit strategy scores at most `twoChshOptMaxDetScore B`. -/
theorem twoChshOptDetScore_le_maxDetScore (B : Matrix (Fin 16) (Fin 16) ℝ) (s : Fin 16 → Fin 2) :
    twoChshOptDetScore B s ≤ twoChshOptMaxDetScore B := by
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))

/-- `twoChshOptCorrScore` of a deterministic correlation equals `twoChshOptDetScore`. -/
theorem twoChshOptCorrScore_deterministic (B : Matrix (Fin 16) (Fin 16) ℝ)
    (f g : Fin 2 × Fin 2 → Fin 2 × Fin 2) :
    twoChshOptCorrScore B (deterministicCorrelation f g) =
      twoChshOptDetScore B (detStrategyEquiv.symm (f, g)) := by
  rw [twoChshOptCorrScore_apply, twoChshOptDetScore_apply, Equiv.apply_symm_apply]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  refine (Finset.sum_eq_single (f x) (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [deterministicCorrelation_prob, ha]) (by simp)).trans ?_
  exact (Finset.sum_eq_single (g y) (fun b _ hb ↦ by simp [deterministicCorrelation_prob, hb])
    (by simp)).trans (by simp [deterministicCorrelation_prob])

private lemma twoChshOptCorrScore_lhv_le_maxDet (B : Matrix (Fin 16) (Fin 16) ℝ)
    {P : Correlation (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2)}
    (hP : IsLHVCorrelation P) : twoChshOptCorrScore B P ≤ twoChshOptMaxDetScore B := by
  classical
  rcases hP with ⟨k, p, pA, pB, hp, hsum, hpA, hsumA, hpB, hsumB, hprob⟩
  let Q := Fin 2 × Fin 2; let M := twoChshOptMaxDetScore B
  have hid (i : Fin k) : (1 / 16 : ℝ) * ∑ x : Q, ∑ y : Q, ∑ a : Q, ∑ b : Q,
      normalizeBellMatrix B (fin16Equiv (x, a)) (fin16Equiv (y, b)) *
        (pA i x a * pB i y b) ≤ M := by
    let wA : (Q → Q) → ℝ := fun f ↦ ∏ x, pA i x (f x)
    let wB : (Q → Q) → ℝ := fun g ↦ ∏ y, pB i y (g y)
    have hsum_f : (∑ f, wA f) = 1 :=
      (Fintype.prod_sum (pA i)).symm.trans (Finset.prod_eq_one fun x _ ↦ hsumA i x)
    have hsum_g : (∑ g, wB g) = 1 :=
      (Fintype.prod_sum (pB i)).symm.trans (Finset.prod_eq_one fun y _ ↦ hsumB i y)
    have hxy (x y : Q) : (∑ a, ∑ b, normalizeBellMatrix B (fin16Equiv (x, a))
        (fin16Equiv (y, b)) * (pA i x a * pB i y b)) = ∑ f, ∑ g, wA f * wB g *
          normalizeBellMatrix B (fin16Equiv (x, f x)) (fin16Equiv (y, g y)) := by
      simp_rw [← sum_prod_margin_eq (pA i) (hsumA i) x, ← sum_prod_margin_eq (pB i) (hsumB i) y,
        Finset.sum_mul, Finset.mul_sum]; rw [sum4_swap]
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
      refine (Finset.sum_eq_single (f x) (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [ha.symm]) (by simp)).trans ?_
      exact (Finset.sum_eq_single (g y) (fun b _ hb ↦ by simp [hb.symm]) (by simp)).trans
        (by simp only [↓reduceIte]; ring)
    have hrew : (1 / 16 : ℝ) * ∑ x, ∑ y, ∑ a, ∑ b, normalizeBellMatrix B (fin16Equiv (x, a))
        (fin16Equiv (y, b)) * (pA i x a * pB i y b) =
        ∑ f, ∑ g, wA f * wB g * twoChshOptDetScore B (detStrategyEquiv.symm (f, g)) := by
      simp_rw [hxy]; rw [sum4_swap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ by
        rw [twoChshOptDetScore_apply, Equiv.apply_symm_apply]; simp_rw [← Finset.mul_sum]; ring
    rw [hrew]
    calc _ ≤ ∑ f, ∑ g, wA f * wB g * M := Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun g _ ↦
          mul_le_mul_of_nonneg_left (twoChshOptDetScore_le_maxDetScore B _)
            (mul_nonneg (Finset.prod_nonneg fun x _ ↦ hpA i x (f x))
              (Finset.prod_nonneg fun y _ ↦ hpB i y (g y)))
      _ = M := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_g, mul_one, hsum_f, one_mul]
  have hsum5 (F : Q → Q → Q → Q → Fin k → ℝ) : (∑ x, ∑ y, ∑ a, ∑ b, ∑ i, F x y a b i) =
      ∑ i, ∑ x, ∑ y, ∑ a, ∑ b, F x y a b i := by simp_rw [Finset.sum_comm
    (s := (Finset.univ : Finset Q)) (t := (Finset.univ : Finset (Fin k)))]
  calc twoChshOptCorrScore B P
      = ∑ i : Fin k, p i * ((1 / 16 : ℝ) * ∑ x, ∑ y, ∑ a, ∑ b, normalizeBellMatrix B
          (fin16Equiv (x, a)) (fin16Equiv (y, b)) * (pA i x a * pB i y b)) := by
        rw [twoChshOptCorrScore_apply]; simp_rw [hprob, Finset.mul_sum]; rw [hsum5]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Fin k, p i * M :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hid i) (hp i)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Characterization of the 2-CHSH-OPT local bound as the maximum over all deterministic
16-bit local strategies. -/
theorem twoChshOpt_localBound_eq_max_det (B : Matrix (Fin 16) (Fin 16) ℝ) :
    twoChshOptLocalBound B = twoChshOptMaxDetScore B := by
  rw [twoChshOptLocalBound_apply, twoChshOptMaxDetScore_apply]
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.image (twoChshOptDetScore B) Finset.univ)
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ ↦ 0))⟩)
  let fg := detStrategyEquiv s
  refine le_antisymm (csSup_le ⟨_, deterministicCorrelation fg.1 fg.2,
      isLHVCorrelation_deterministic _ _, rfl⟩ fun r ⟨P, hP, hr⟩ ↦ by
      rw [← hr, ← twoChshOptMaxDetScore_apply]; exact twoChshOptCorrScore_lhv_le_maxDet B hP)
    (hs ▸ le_csSup ⟨twoChshOptMaxDetScore B, fun r ⟨P, hP, hr⟩ ↦
      hr ▸ twoChshOptCorrScore_lhv_le_maxDet B hP⟩
      ⟨deterministicCorrelation fg.1 fg.2, isLHVCorrelation_deterministic _ _, by
        rw [twoChshOptCorrScore_deterministic, Equiv.symm_apply_apply]⟩)

/-- Quantum score of `B` on `permute4Qubit (kron eprState eprState)`. -/
noncomputable def twoChshOptQuantumScore (B : Matrix (Fin 16) (Fin 16) ℝ) : ℝ :=
  twoChshOptScore (permute4Qubit (kron eprState eprState)) B
/-- Definitional unfolding of `twoChshOptQuantumScore`. -/
theorem twoChshOptQuantumScore_def : twoChshOptQuantumScore =
    fun B ↦ twoChshOptScore (permute4Qubit (kron eprState eprState)) B := by rfl
/-- Evaluation of `twoChshOptQuantumScore` at `B`. -/
@[simp] theorem twoChshOptQuantumScore_apply (B : Matrix (Fin 16) (Fin 16) ℝ) :
    twoChshOptQuantumScore B = twoChshOptScore (permute4Qubit (kron eprState eprState)) B := by rfl

/-- Correlation score on `twoChshDepolarizedState` agrees with `twoChshOptScore` on the
un-reindexed permuted depolarized state. -/
theorem twoChshOptCorrScore_depolarized {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (B : Matrix (Fin 16) (Fin 16) ℝ) :
    twoChshOptCorrScore B (quantumCorrelation (twoChshDepolarizedState η hη0 hη1)
      (isDensityMatrix_twoChshDepolarizedState hη0 hη1) twoChshOptAliceObs twoChshOptBobObs) =
      twoChshOptScore
        (permute4Qubit (depolarizing4Qubit η hη0 hη1 (kron eprState eprState))) B := by
  have hρ := isDensityMatrix_reindexCStar toFin4ProdEquiv (isDensityMatrix_permute4Qubit
    ((depolarizing4Qubit η hη0 hη1).map_isDensityMatrix
      (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState)))
  rw [← twoChshOptCorrScore_quantumCorrelation hρ B]; rfl

/-- Explicit Pauli decomposition of `chshBellOperator optAliceSingle optBobSingle`. -/
theorem chshBellOperator_optSingle_eq : chshBellOperator optAliceSingle optBobSingle =
    (Real.sqrt 2 : ℂ) • (kron pauliZMat pauliZMat + kron pauliXMat pauliXMat) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [chshBellOperator_def, signedObservable_optAliceSingle_zero,
    signedObservable_optAliceSingle_one, signedObservable_optBobSingle_zero,
    signedObservable_optBobSingle_one]
  simp only [kron_smul_right, kron_add_right, kron_sub_right]
  rw [add_sub_assoc, ← smul_add, ← smul_sub, ← smul_add, show
      (kron pauliXMat pauliZMat + kron pauliXMat pauliXMat +
        (kron pauliXMat pauliXMat - kron pauliXMat pauliZMat)) +
      (kron pauliZMat pauliZMat + kron pauliZMat pauliXMat -
        (kron pauliZMat pauliXMat - kron pauliZMat pauliZMat)) =
      (2 : ℂ) • (kron pauliZMat pauliZMat + kron pauliXMat pauliXMat) by rw [two_smul ℂ]; abel,
    smul_smul, mul_comm _ (2 : ℂ), show (2 : ℂ) = Real.sqrt 2 * Real.sqrt 2 by
      exact_mod_cast (Real.mul_self_sqrt (by norm_num)).symm, mul_assoc, mul_inv_cancel₀ h2,
    mul_one]

/-- Single-pair 2-CHSH-OPT observables attain `1 / 2 + Real.sqrt 2 / 4` on `eprState`. -/
theorem chsh_optSingle_score_epr : gameScore chshGame
    (quantumCorrelation eprState isDensityMatrix_eprState optAliceSingle optBobSingle) =
    1 / 2 + Real.sqrt 2 / 4 := by
  rw [gameScore_chsh_eq_trace_bellOperator, chshBellOperator_optSingle_eq, mul_smul_comm,
    mul_add, ofReal_trace_mul_re, CStarMatrix.trace_add, Complex.add_re,
    trace_eprState_kron_pauliZ_pauliZ, trace_eprState_kron_pauliX_pauliX]; norm_num; ring

/-- Two-pair 2-CHSH-OPT observables `(twoChshOptAliceObs, twoChshOptBobObs)` attain
`(1 / 2 + Real.sqrt 2 / 4) ^ 2` on the reindexed two-EPR-pair state. -/
theorem twoChshOpt_score_epr :
    let ρ := reindexCStar toFin4ProdEquiv (permute4Qubit (kron eprState eprState))
    let hρ : CStarMatrix.IsDensityMatrix ρ := isDensityMatrix_reindexCStar toFin4ProdEquiv
      (isDensityMatrix_permute4Qubit (isDensityMatrix_kron isDensityMatrix_eprState
        isDensityMatrix_eprState))
    gameScore twoChshGame (quantumCorrelation ρ hρ twoChshOptAliceObs twoChshOptBobObs) =
      (1 / 2 + Real.sqrt 2 / 4) ^ 2 := by
  intro ρ hρ
  let P := quantumCorrelation ρ hρ twoChshOptAliceObs twoChshOptBobObs
  let P₁ := quantumCorrelation eprState isDensityMatrix_eprState optAliceSingle optBobSingle
  let w : Fin 2 → Fin 2 → ℝ := fun x₁ y₁ ↦
    ∑ a₁, ∑ b₁, if chshGame.win x₁ y₁ a₁ b₁ then P₁.prob x₁ y₁ a₁ b₁ else 0
  have hprob (x y a b : Fin 2 × Fin 2) :
      P.prob x y a b = P₁.prob x.1 y.1 a.1 b.1 * P₁.prob x.2 y.2 a.2 b.2 := by
    rw [quantumCorrelation_prob, quantumCorrelation_prob, quantumCorrelation_prob,
      twoChshOptAliceObs_apply, twoChshOptBobObs_apply]
    dsimp only [ρ]; rw [trace_reindex_toFin4Prod_kron, trace_permute4Qubit_kron_mul_kron]
    have him₁ : (CStarMatrix.trace (eprState * kron (optAliceSingle x.1 a.1)
        (optBobSingle y.1 b.1))).im = 0 := (Complex.nonneg_iff.mp (CStarMatrix.trace_mul_nonneg
      isDensityMatrix_eprState.nonneg (kron_nonneg ((optAliceSingle x.1).nonneg a.1)
        ((optBobSingle y.1).nonneg b.1)))).2.symm
    rw [Complex.mul_re, him₁, zero_mul, sub_zero]
  have hsum_pair (x y : Fin 2 × Fin 2) : (∑ a, ∑ b, if twoChshGame.win x y a b then
      P.prob x y a b else 0) = w x.1 y.1 * w x.2 y.2 := by
    simp only [twoChshGame_win, hprob, Fintype.sum_prod_type, w]
    simp_rw [show ∀ a₁ a₂ b₁ b₂ : Fin 2, (if chshGame.win x.1 y.1 a₁ b₁ &&
        chshGame.win x.2 y.2 a₂ b₂ then P₁.prob x.1 y.1 a₁ b₁ * P₁.prob x.2 y.2 a₂ b₂ else 0) =
        (if chshGame.win x.1 y.1 a₁ b₁ then P₁.prob x.1 y.1 a₁ b₁ else 0) *
        (if chshGame.win x.2 y.2 a₂ b₂ then P₁.prob x.2 y.2 a₂ b₂ else 0) from fun _ _ _ _ ↦ by
      cases chshGame.win x.1 y.1 _ _ <;> cases chshGame.win x.2 y.2 _ _ <;> simp]
    symm; simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  change gameScore twoChshGame P = _
  rw [gameScore_def]; simp only [twoChshGame_pi]; simp_rw [hsum_pair, Fintype.sum_prod_type]
  rw [show (∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, (1 / 16 : ℝ) * (w x₁ y₁ * w x₂ y₂)) =
      (∑ x₁, ∑ y₁, (1 / 4 : ℝ) * w x₁ y₁) ^ 2 by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [show (∑ x₁, ∑ y₁, (1 / 4 : ℝ) * w x₁ y₁) = 1 / 2 + Real.sqrt 2 / 4 by
    dsimp only [w, P₁]; rw [← chsh_optSingle_score_epr, gameScore_def]; simp only [chshGame_pi]]

/-- Explicit non-degenerate LP-feasible Bell matrix witness (`bellMin < bellMax`). -/
noncomputable def twoChshLPWitness : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j ↦ let p := fin16Equiv.symm i; let q := fin16Equiv.symm j
    if twoChshGame.win p.1 q.1 p.2 q.2 then 1 else 1 / 16
/-- Definitional unfolding of `twoChshLPWitness`. -/
theorem twoChshLPWitness_def : twoChshLPWitness = Matrix.of fun i j ↦ let p := fin16Equiv.symm i
    let q := fin16Equiv.symm j; if twoChshGame.win p.1 q.1 p.2 q.2 then 1 else 1 / 16 := by rfl
/-- Entrywise evaluation of `twoChshLPWitness`. -/
@[simp] theorem twoChshLPWitness_apply (i j : Fin 16) : twoChshLPWitness i j =
    if twoChshGame.win (fin16Equiv.symm i).1 (fin16Equiv.symm j).1
        (fin16Equiv.symm i).2 (fin16Equiv.symm j).2 then 1 else 1 / 16 := by rfl
/-- `twoChshLPWitness` satisfies the linear-program feasibility constraints. -/
theorem twoChshLPWitness_feasible : twoChshOptLPFeasible twoChshLPWitness := by
  rw [twoChshOptLPFeasible_iff]
  refine ⟨fun s ↦ ?_, fun i j ↦ by simp only [twoChshLPWitness_apply]; split_ifs <;> norm_num⟩
  calc (1 : ℝ) = ∑ _ : Fin 2 × Fin 2, ∑ _ : Fin 2 × Fin 2, (1 / 16 : ℝ) := by simp; norm_num
    _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
        simp only [twoChshLPWitness_apply]; split_ifs <;> norm_num
/-- Minimum entry of `twoChshLPWitness` equals `1 / 16`. -/
theorem bellMin_twoChshLPWitness : bellMin twoChshLPWitness = 1 / 16 :=
  le_antisymm ((bellMin_le twoChshLPWitness (fin16Equiv ((1, 1), (0, 0)))
    (fin16Equiv ((1, 1), (0, 0)))).trans_eq (by simp))
    (by rw [bellMin_apply]; exact Finset.le_inf' _ _ (fun ⟨i, j⟩ _ ↦ by
      simp only [twoChshLPWitness_apply]; split_ifs <;> norm_num))
/-- Maximum entry of `twoChshLPWitness` equals `1`. -/
theorem bellMax_twoChshLPWitness : bellMax twoChshLPWitness = 1 :=
  le_antisymm (by rw [bellMax_apply]; exact Finset.sup'_le _ _ (fun ⟨i, j⟩ _ ↦ by
      simp only [twoChshLPWitness_apply]; split_ifs <;> norm_num))
    ((by simp : (1 : ℝ) = twoChshLPWitness (fin16Equiv ((0, 0), (0, 0)))
      (fin16Equiv ((0, 0), (0, 0)))).trans_le (le_bellMax _ _ _))
/-- Non-degeneracy of `twoChshLPWitness`: `bellMin < bellMax`. -/
theorem bellMin_twoChshLPWitness_lt_bellMax :
    bellMin twoChshLPWitness < bellMax twoChshLPWitness := by
  rw [bellMin_twoChshLPWitness, bellMax_twoChshLPWitness]; norm_num
/-- Normalization of `twoChshLPWitness` is the `twoChshGame` win indicator matrix. -/
theorem normalizeBellMatrix_twoChshLPWitness_eq :
    normalizeBellMatrix twoChshLPWitness = Matrix.of fun i j ↦
      if twoChshGame.win (fin16Equiv.symm i).1 (fin16Equiv.symm j).1
          (fin16Equiv.symm i).2 (fin16Equiv.symm j).2 then 1 else 0 := by
  ext i j
  rw [Matrix.of_apply, normalizeBellMatrix_apply_of_lt bellMin_twoChshLPWitness_lt_bellMax,
    bellMin_twoChshLPWitness, bellMax_twoChshLPWitness, twoChshLPWitness_apply]
  split_ifs <;> norm_num
/-- Entrywise evaluation of `normalizeBellMatrix twoChshLPWitness`. -/
theorem normalizeBellMatrix_twoChshLPWitness_apply (i j : Fin 16) :
    normalizeBellMatrix twoChshLPWitness i j =
      if twoChshGame.win (fin16Equiv.symm i).1 (fin16Equiv.symm j).1
          (fin16Equiv.symm i).2 (fin16Equiv.symm j).2 then 1 else 0 := by
  rw [normalizeBellMatrix_twoChshLPWitness_eq, Matrix.of_apply]
/-- `twoChshOptCorrScore twoChshLPWitness P` coincides with `gameScore twoChshGame P`. -/
theorem twoChshOptCorrScore_twoChshLPWitness
    (P : Correlation (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2)) :
    twoChshOptCorrScore twoChshLPWitness P = gameScore twoChshGame P := by
  rw [twoChshOptCorrScore_apply twoChshLPWitness P, gameScore_def twoChshGame P]
  simp_rw [twoChshGame_pi, Finset.mul_sum, normalizeBellMatrix_twoChshLPWitness_apply,
    Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
/-- The local bound of `twoChshLPWitness` equals `10 / 16` (`5 / 8`). -/
theorem twoChshOptLocalBound_twoChshLPWitness :
    twoChshOptLocalBound twoChshLPWitness = 10 / 16 := by
  rw [twoChshOptLocalBound_apply]
  obtain ⟨f, g, hfg⟩ := exists_detScore_eq_classicalBound twoChshGame
  rw [twoChsh_classicalBound] at hfg
  refine le_antisymm (csSup_le ⟨_, deterministicCorrelation f g,
      isLHVCorrelation_deterministic _ _, rfl⟩ fun r ⟨P, hP, hr⟩ ↦ ?_) (le_csSup
    ⟨1, fun r ⟨P, _, hr⟩ ↦ hr ▸ (twoChshOptCorrScore_twoChshLPWitness P).symm ▸
      gameScore_le_one twoChshGame P⟩
    ⟨deterministicCorrelation f g, isLHVCorrelation_deterministic _ _, by
      rw [twoChshOptCorrScore_twoChshLPWitness, gameScore_deterministic, hfg]⟩)
  rw [← hr, twoChshOptCorrScore_twoChshLPWitness, ← twoChsh_classicalBound]
  exact gameScore_lhv_le_classicalBound twoChshGame hP
/-- Quantum score of `twoChshLPWitness` equals `(1 / 2 + Real.sqrt 2 / 4) ^ 2`. -/
theorem twoChshOptQuantumScore_twoChshLPWitness :
    twoChshOptQuantumScore twoChshLPWitness = (1 / 2 + Real.sqrt 2 / 4) ^ 2 := by
  have hρ := isDensityMatrix_reindexCStar toFin4ProdEquiv (isDensityMatrix_permute4Qubit
    (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState))
  rw [twoChshOptQuantumScore_apply, ← twoChshOptCorrScore_quantumCorrelation hρ twoChshLPWitness,
    twoChshOptCorrScore_twoChshLPWitness]; exact twoChshOpt_score_epr
/-- Non-vacuity witness for 2-CHSH-OPT: `twoChshLPWitness` exhibits strict quantum advantage
`10 / 16 < (1 / 2 + Real.sqrt 2 / 4) ^ 2`. -/
theorem twoChshOpt_witness_localBound_lt_quantumScore :
    twoChshOptLocalBound twoChshLPWitness < twoChshOptQuantumScore twoChshLPWitness := by
  rw [twoChshOptLocalBound_twoChshLPWitness, twoChshOptQuantumScore_twoChshLPWitness]
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end TwoChshOptBounds

end Papers.arxiv_2505_13537
