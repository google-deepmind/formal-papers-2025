module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Balázs, Ábel Garab, "Discrete
   Lyapunov functional for cyclic systems of differential equations with time-variable or
   state-dependent delay", arXiv:2502.03648, https://arxiv.org/abs/2502.03648, DOI:
   https://doi.org/10.1016/j.jde.2025.113768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03648.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Sign Changes, Splitting Identity, and Continuity of $V$

Basic properties of the sign-change counting functional $\mathrm{sc}$ and discrete Lyapunov
functional $V^\pm$, the splitting identity at nonzero points, and lower semi-continuity of $V$ on
$\mathcal{C}_{\mathbb{K}} \setminus \{0\}$.

## Main declarations

- `IsAltSeq.mono_set`, `IsAltSeq.strictAnti`, `IsAltSeq.ne_zero`, `signChanges_mono_set`,
  `natCast_le_signChanges_of_isAltSeq`, `exists_isAltSeq_of_natCast_le_signChanges`,
  `signChanges_eq_zero_iff`, `signChanges_congr_sign`: basic API for `signChanges`.
- `vPlus_mono`, `vMinus_mono`, `lyapunovV_mono`, `lyapunovV_lt_top_iff`: monotonicity, parity,
  and finiteness lemmas for $V^+$, $V^-$, and $V$.
- `signChanges_eq_add_of_ne_zero`: splitting identity
  $\mathrm{sc}(\varphi, A) = \mathrm{sc}(\varphi, A \cap (-\infty, a]) +
  \mathrm{sc}(\varphi, A \cap [a, \infty))$ when $a \in A$ and $\varphi(a) \ne 0$.
- `lyapunovVAt_le_liminf`: lower semi-continuity of $V(\varphi, a)$ on
  $\mathcal{C}_{\mathbb{K}} \setminus \{0\} \times [-r, 0)$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 2.2: `lyapunovVAt_le_liminf`.
  - Section 3.1: `signChanges_eq_add_of_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

/-! ### Basic API for `IsAltSeq` and `signChanges` -/

section SignChangesAPI

/-- Monotonicity of `IsAltSeq` with respect to the domain set $A$. -/
lemma IsAltSeq.mono_set {φ : ℝ → ℝ} {A B : Set ℝ} (hAB : A ⊆ B) {k : ℕ}
    {θ : Fin (k + 1) → ℝ} (h : IsAltSeq φ A k θ) :
    IsAltSeq φ B k θ :=
  ⟨fun i ↦ hAB (h.1 i), h.2.1, h.2.2⟩

/-- An alternating sequence $\theta_k < \dots < \theta_0$ is strictly antitone. -/
lemma IsAltSeq.strictAnti {φ : ℝ → ℝ} {A : Set ℝ} {k : ℕ} {θ : Fin (k + 1) → ℝ}
    (h : IsAltSeq φ A k θ) :
    StrictAnti θ :=
  Fin.strictAnti_iff_succ_lt.mpr fun i ↦ h.2.1 i

/-- Every node $\theta_i$ of an alternating sequence of length $k \ge 1$ has
$\varphi(\theta_i) \ne 0$. -/
lemma IsAltSeq.ne_zero {φ : ℝ → ℝ} {A : Set ℝ} {k : ℕ} (hk : 1 ≤ k)
    {θ : Fin (k + 1) → ℝ} (h : IsAltSeq φ A k θ) (i : Fin (k + 1)) :
    φ (θ i) ≠ 0 := by
  intro hzero
  cases i using Fin.cases with
  | zero =>
    have h0 := h.2.2 ⟨0, hk⟩
    simp [hzero] at h0
  | succ j =>
    have hj := h.2.2 j
    simp [hzero] at hj

/-- Restricting an alternating sequence of length $m \ge k$ to its first $k + 1$ nodes. -/
lemma IsAltSeq.take {φ : ℝ → ℝ} {A : Set ℝ} {m k : ℕ} (hkm : k ≤ m)
    {θ : Fin (m + 1) → ℝ} (h : IsAltSeq φ A m θ) :
    IsAltSeq φ A k (fun i ↦ θ (Fin.castLE (Nat.succ_le_succ hkm) i)) :=
  ⟨fun _ ↦ h.1 _,
   fun i ↦ h.2.1 (Fin.castLE hkm i),
   fun i ↦ h.2.2 (Fin.castLE hkm i)⟩

/-- Lower bound $(k : \mathbb{N}_\infty) \le \mathrm{sc}(\varphi, A)$ from an alternating
sequence of length $k$. -/
lemma natCast_le_signChanges_of_isAltSeq {φ : ℝ → ℝ} {A : Set ℝ} {k : ℕ}
    {θ : Fin (k + 1) → ℝ} (h : IsAltSeq φ A k θ) :
    (k : ℕ∞) ≤ signChanges φ A :=
  le_sSup ⟨k, θ, rfl, h⟩

/-- Monotonicity of `signChanges` with respect to the domain set $A$. -/
theorem signChanges_mono_set {φ : ℝ → ℝ} {A B : Set ℝ} (hAB : A ⊆ B) :
    signChanges φ A ≤ signChanges φ B := by
  refine sSup_le ?_
  rintro n ⟨k, θ, rfl, h⟩
  exact natCast_le_signChanges_of_isAltSeq (h.mono_set hAB)

/-- Existence of an alternating sequence of length $k \ge 1$ whenever
$(k : \mathbb{N}_\infty) \le \mathrm{sc}(\varphi, A)$. -/
theorem exists_isAltSeq_of_natCast_le_signChanges {φ : ℝ → ℝ} {A : Set ℝ} {k : ℕ}
    (hk : 1 ≤ k) (h : (k : ℕ∞) ≤ signChanges φ A) :
    ∃ θ : Fin (k + 1) → ℝ, IsAltSeq φ A k θ := by
  obtain ⟨_, ⟨m, θ, rfl, hm⟩, hkn⟩ :
      ∃ n ∈ {n : ℕ∞ | ∃ (m : ℕ) (θ : Fin (m + 1) → ℝ), n = m ∧ IsAltSeq φ A m θ},
        (k : ℕ∞) ≤ n := by
    by_contra hall
    push Not at hall
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have hle : signChanges φ A ≤ (k' : ℕ∞) := by
      refine sSup_le ?_
      rintro n ⟨m, θ, rfl, hm⟩
      have hlt : (m : ℕ∞) < ((k' + 1 : ℕ) : ℕ∞) := hall m ⟨m, θ, rfl, hm⟩
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
    have : ((k' + 1 : ℕ) : ℕ∞) ≤ (k' : ℕ∞) := h.trans hle
    exact not_lt_of_ge this (Nat.cast_lt.mpr (Nat.lt_succ_self k'))
  exact ⟨_, hm.take (Nat.cast_le.mp hkn)⟩

/-- Upper bound `signChanges φ A ≤ k` when no alternating sequence of length $k + 1$ exists. -/
theorem signChanges_le_natCast_of_not_isAltSeq {φ : ℝ → ℝ} {A : Set ℝ} {k : ℕ}
    (h : ∀ θ : Fin (k + 2) → ℝ, ¬ IsAltSeq φ A (k + 1) θ) :
    signChanges φ A ≤ (k : ℕ∞) := by
  refine sSup_le ?_
  rintro n ⟨m, θ, rfl, hm⟩
  by_contra hlt
  push Not at hlt
  have hm_ge : k + 1 ≤ m := Nat.cast_lt.mp hlt
  exact h _ (hm.take hm_ge)

/-- $\mathrm{sc}(\varphi, A) = 0$ if and only if $\varphi$ has no strict sign changes on $A$. -/
theorem signChanges_eq_zero_iff {φ : ℝ → ℝ} {A : Set ℝ} :
    signChanges φ A = 0 ↔ ∀ x ∈ A, ∀ y ∈ A, x < y → 0 ≤ φ x * φ y := by
  constructor
  · intro h0 x hx y hy hxy
    by_contra hneg
    push Not at hneg
    let θ : Fin 2 → ℝ := ![y, x]
    have halt : IsAltSeq φ A 1 θ := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> assumption
      · fin_cases i; exact hxy
      · fin_cases i; exact hneg
    have h1 : (1 : ℕ∞) ≤ signChanges φ A := natCast_le_signChanges_of_isAltSeq halt
    rw [h0] at h1
    exact not_lt_of_ge h1 zero_lt_one
  · intro hnonneg
    rw [← nonpos_iff_eq_zero]
    refine signChanges_le_natCast_of_not_isAltSeq fun θ halt ↦ ?_
    have h0 := halt.2.2 ⟨0, Nat.zero_lt_one⟩
    have hlt := halt.2.1 ⟨0, Nat.zero_lt_one⟩
    exact not_lt_of_ge (hnonneg _ (halt.1 ⟨1, by omega⟩) _ (halt.1 ⟨0, by omega⟩) hlt) h0

/-- Congruence of `signChanges` when $\varphi$ and $\psi$ have identical strict sign-change pairs
on $A$. -/
theorem signChanges_congr_sign {φ ψ : ℝ → ℝ} {A : Set ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, φ x * φ y < 0 ↔ ψ x * ψ y < 0) :
    signChanges φ A = signChanges ψ A := by
  have hiff : ∀ k (θ : Fin (k + 1) → ℝ), IsAltSeq φ A k θ ↔ IsAltSeq ψ A k θ := fun k θ ↦
    ⟨fun h1 ↦ ⟨h1.1, h1.2.1, fun i ↦ (h _ (h1.1 i.succ) _ (h1.1 i.castSucc)).mp (h1.2.2 i)⟩,
     fun h2 ↦ ⟨h2.1, h2.2.1, fun i ↦ (h _ (h2.1 i.succ) _ (h2.1 i.castSucc)).mpr (h2.2.2 i)⟩⟩
  simp only [signChanges_def, hiff]

end SignChangesAPI

/-! ### Properties of $V^+$, $V^-$, and $V$ -/

section VProperties

/-- Evaluation of `vPlus` on a natural number $k$. -/
@[simp]
lemma vPlus_coe (k : ℕ) :
    vPlus (k : ℕ∞) = if Even k then (k : ℕ∞) else ((k + 1 : ℕ) : ℕ∞) := rfl

/-- Evaluation of `vPlus` at $\infty$. -/
@[simp]
lemma vPlus_top : vPlus ⊤ = ⊤ := rfl

/-- Evaluation of `vMinus` on a natural number $k$. -/
@[simp]
lemma vMinus_coe (k : ℕ) :
    vMinus (k : ℕ∞) = if Odd k then (k : ℕ∞) else ((k + 1 : ℕ) : ℕ∞) := rfl

/-- Evaluation of `vMinus` at $\infty$. -/
@[simp]
lemma vMinus_top : vMinus ⊤ = ⊤ := rfl

/-- Monotonicity of $V^+$ on $\mathbb{N}_\infty$. -/
theorem vPlus_mono : Monotone vPlus := by
  intro a b hab
  cases a with
  | top =>
    rw [top_le_iff] at hab
    subst hab
    exact le_rfl
  | coe k =>
    cases b with
    | top => exact le_top
    | coe m =>
      have hkm : k ≤ m := Nat.cast_le.mp hab
      simp only [vPlus_coe]
      split_ifs with hk hm hm
      · exact Nat.cast_le.mpr hkm
      · exact Nat.cast_le.mpr (Nat.le_succ_of_le hkm)
      · have hne : k ≠ m := fun h ↦ hk (h ▸ hm)
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_le_of_ne hkm hne))
      · exact Nat.cast_le.mpr (Nat.succ_le_succ hkm)

/-- Monotonicity of $V^-$ on $\mathbb{N}_\infty$. -/
theorem vMinus_mono : Monotone vMinus := by
  intro a b hab
  cases a with
  | top =>
    rw [top_le_iff] at hab
    subst hab
    exact le_rfl
  | coe k =>
    cases b with
    | top => exact le_top
    | coe m =>
      have hkm : k ≤ m := Nat.cast_le.mp hab
      simp only [vMinus_coe]
      split_ifs with hk hm hm
      · exact Nat.cast_le.mpr hkm
      · exact Nat.cast_le.mpr (Nat.le_succ_of_le hkm)
      · have hne : k ≠ m := fun h ↦ hk (h ▸ hm)
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_le_of_ne hkm hne))
      · exact Nat.cast_le.mpr (Nat.succ_le_succ hkm)

/-- Monotonicity of `lyapunovV` with respect to the number of sign changes. -/
theorem lyapunovV_mono_of_signChanges_le {δ : ℝ} {φ₁ φ₂ : ℝ → ℝ} {A₁ A₂ : Set ℝ}
    (h : signChanges φ₁ A₁ ≤ signChanges φ₂ A₂) :
    lyapunovV δ φ₁ A₁ ≤ lyapunovV δ φ₂ A₂ := by
  simp only [lyapunovV_def]
  split_ifs
  · exact vPlus_mono h
  · exact vMinus_mono h

/-- `vPlus n < ⊤` if and only if `n < ⊤`. -/
@[simp]
lemma vPlus_lt_top_iff {n : ℕ∞} : vPlus n < ⊤ ↔ n < ⊤ := by
  cases n with
  | top => simp
  | coe k =>
    simp only [vPlus_coe, ENat.natCast_lt_top, iff_true]
    split_ifs <;> exact ENat.natCast_lt_top _

/-- `vMinus n < ⊤` if and only if `n < ⊤`. -/
@[simp]
lemma vMinus_lt_top_iff {n : ℕ∞} : vMinus n < ⊤ ↔ n < ⊤ := by
  cases n with
  | top => simp
  | coe k =>
    simp only [vMinus_coe, ENat.natCast_lt_top, iff_true]
    split_ifs <;> exact ENat.natCast_lt_top _

/-- `lyapunovV δ φ A < ⊤` if and only if `signChanges φ A < ⊤`. -/
@[simp]
lemma lyapunovV_lt_top_iff {δ : ℝ} {φ : ℝ → ℝ} {A : Set ℝ} :
    lyapunovV δ φ A < ⊤ ↔ signChanges φ A < ⊤ := by
  simp only [lyapunovV_def]
  split_ifs <;> simp

/-- For every $k \in \mathbb{N}$, $V^+(k) < V^+(k + 2)$. -/
lemma vPlus_lt_vPlus_add_two (k : ℕ) : vPlus (k : ℕ∞) < vPlus ((k + 2 : ℕ) : ℕ∞) := by
  simp only [vPlus_coe, Nat.even_iff]
  split_ifs <;> norm_cast <;> omega

/-- For every $k \in \mathbb{N}$, $V^-(k) < V^-(k + 2)$. -/
lemma vMinus_lt_vMinus_add_two (k : ℕ) : vMinus (k : ℕ∞) < vMinus ((k + 2 : ℕ) : ℕ∞) := by
  simp only [vMinus_coe, Nat.odd_iff]
  split_ifs <;> norm_cast <;> omega

/-- When $\delta = 1$ and $k$ is odd, $V^+(k + 1) = V^+(k)$. -/
lemma vPlus_succ_eq_of_odd {k : ℕ} (hk : Odd k) :
    vPlus ((k + 1 : ℕ) : ℕ∞) = vPlus (k : ℕ∞) := by
  have h1 : (k + 1) % 2 = 0 := by have := Nat.odd_iff.mp hk; omega
  have h2 : ¬ (k % 2 = 0) := by have := Nat.odd_iff.mp hk; omega
  simp only [vPlus_coe, Nat.even_iff, ite_eq_left h1, ite_eq_right h2]

/-- When $\delta = -1$ and $k$ is even, $V^-(k + 1) = V^-(k)$. -/
lemma vMinus_succ_eq_of_even {k : ℕ} (hk : Even k) :
    vMinus ((k + 1 : ℕ) : ℕ∞) = vMinus (k : ℕ∞) := by
  have h1 : (k + 1) % 2 = 1 := by have := Nat.even_iff.mp hk; omega
  have h2 : ¬ (k % 2 = 1) := by have := Nat.even_iff.mp hk; omega
  simp only [vMinus_coe, Nat.odd_iff, ite_eq_left h1, ite_eq_right h2]

/-- When $\delta = 1$ and $k$ is even, $V^+(k) < V^+(k + 1)$. -/
lemma vPlus_lt_vPlus_succ_of_even {k : ℕ} (hk : Even k) :
    vPlus (k : ℕ∞) < vPlus ((k + 1 : ℕ) : ℕ∞) := by
  have h1 : k % 2 = 0 := Nat.even_iff.mp hk
  have h2 : ¬ ((k + 1) % 2 = 0) := by omega
  simp only [vPlus_coe, Nat.even_iff, ite_eq_left h1, ite_eq_right h2]
  exact Nat.cast_lt.mpr (by omega)

/-- When $\delta = -1$ and $k$ is odd, $V^-(k) < V^-(k + 1)$. -/
lemma vMinus_lt_vMinus_succ_of_odd {k : ℕ} (hk : Odd k) :
    vMinus (k : ℕ∞) < vMinus ((k + 1 : ℕ) : ℕ∞) := by
  have h1 : k % 2 = 1 := Nat.odd_iff.mp hk
  have h2 : ¬ ((k + 1) % 2 = 1) := by omega
  simp only [vMinus_coe, Nat.odd_iff, ite_eq_left h1, ite_eq_right h2]
  exact Nat.cast_lt.mpr (by omega)

/-- $V^-(n) \ge 1$ for every $n \in \mathbb{N}_\infty$. -/
lemma one_le_vMinus (n : ℕ∞) : (1 : ℕ∞) ≤ vMinus n := by
  cases n with
  | top => exact le_top
  | coe k =>
    simp only [vMinus_coe]
    split_ifs with hk
    · exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr (Odd.pos hk).ne')
    · exact Nat.cast_le.mpr (Nat.le_add_left 1 k)

end VProperties

/-! ### Splitting identity for $\mathrm{sc}(\varphi, A)$ (Remark 3.1) -/

section SplittingIdentity

/-- Concatenating two alternating sequences `θ₂` (higher) and `θ₁` (lower) across a sign change
`φ (θ₁ 0) * φ (θ₂ (Fin.last k₂)) < 0`. -/
private def appendAltSeq {k₂ k₁ : ℕ} (θ₂ : Fin (k₂ + 1) → ℝ) (θ₁ : Fin (k₁ + 1) → ℝ)
    (idx : Fin (k₂ + k₁ + 2)) : ℝ :=
  if h : idx.val ≤ k₂ then θ₂ ⟨idx.val, Nat.lt_succ_of_le h⟩
  else θ₁ ⟨idx.val - (k₂ + 1), by omega⟩

private lemma isAltSeq_append {φ : ℝ → ℝ} {A : Set ℝ} {k₂ k₁ : ℕ}
    {θ₂ : Fin (k₂ + 1) → ℝ} (h₂ : IsAltSeq φ A k₂ θ₂)
    {θ₁ : Fin (k₁ + 1) → ℝ} (h₁ : IsAltSeq φ A k₁ θ₁)
    (hlt : θ₁ 0 < θ₂ (Fin.last k₂))
    (hsign : φ (θ₁ 0) * φ (θ₂ (Fin.last k₂)) < 0) :
    IsAltSeq φ A (k₂ + k₁ + 1) (appendAltSeq θ₂ θ₁) := by
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_, fun idx ↦ ?_⟩
  · dsimp only [appendAltSeq]
    split_ifs
    · exact h₂.1 _
    · exact h₁.1 _
  · dsimp only [appendAltSeq]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : idx.val + 1 ≤ k₂
    · have h0 : idx.val ≤ k₂ := by omega
      rw [dite_eq_left h1, dite_eq_left h0]
      exact h₂.2.1 ⟨idx.val, h1⟩
    · by_cases h0 : idx.val ≤ k₂
      · rw [dite_eq_right h1, dite_eq_left h0]
        have hsub : (⟨idx.val + 1 - (k₂ + 1), by omega⟩ : Fin (k₁ + 1)) = 0 := by
          ext; dsimp; omega
        have hlast : (⟨idx.val, Nat.lt_succ_of_le h0⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
          ext; dsimp; omega
        rw [hsub, hlast]
        exact hlt
      · rw [dite_eq_right h1, dite_eq_right h0]
        have hsub : idx.val - (k₂ + 1) < k₁ := by omega
        have heq1 : (⟨idx.val + 1 - (k₂ + 1), by omega⟩ : Fin (k₁ + 1)) =
            (⟨idx.val - (k₂ + 1), hsub⟩ : Fin k₁).succ := by ext; dsimp; omega
        have heq0 : (⟨idx.val - (k₂ + 1), by omega⟩ : Fin (k₁ + 1)) =
            (⟨idx.val - (k₂ + 1), hsub⟩ : Fin k₁).castSucc := rfl
        rw [heq1, heq0]
        exact h₁.2.1 ⟨idx.val - (k₂ + 1), hsub⟩
  · dsimp only [appendAltSeq]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : idx.val + 1 ≤ k₂
    · have h0 : idx.val ≤ k₂ := by omega
      rw [dite_eq_left h1, dite_eq_left h0]
      exact h₂.2.2 ⟨idx.val, h1⟩
    · by_cases h0 : idx.val ≤ k₂
      · rw [dite_eq_right h1, dite_eq_left h0]
        have hsub : (⟨idx.val + 1 - (k₂ + 1), by omega⟩ : Fin (k₁ + 1)) = 0 := by
          ext; dsimp; omega
        have hlast : (⟨idx.val, Nat.lt_succ_of_le h0⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
          ext; dsimp; omega
        rw [hsub, hlast]
        exact hsign
      · rw [dite_eq_right h1, dite_eq_right h0]
        have hsub : idx.val - (k₂ + 1) < k₁ := by omega
        have heq1 : (⟨idx.val + 1 - (k₂ + 1), by omega⟩ : Fin (k₁ + 1)) =
            (⟨idx.val - (k₂ + 1), hsub⟩ : Fin k₁).succ := by ext; dsimp; omega
        have heq0 : (⟨idx.val - (k₂ + 1), by omega⟩ : Fin (k₁ + 1)) =
            (⟨idx.val - (k₂ + 1), hsub⟩ : Fin k₁).castSucc := rfl
        rw [heq1, heq0]
        exact h₁.2.2 ⟨idx.val - (k₂ + 1), hsub⟩

private lemma appendAltSeq_last {k₂ k₁ : ℕ} (θ₂ : Fin (k₂ + 1) → ℝ) (θ₁ : Fin (k₁ + 1) → ℝ) :
    appendAltSeq θ₂ θ₁ (Fin.last (k₂ + k₁ + 1)) = θ₁ (Fin.last k₁) := by
  dsimp only [appendAltSeq, Fin.val_last]
  have hnot : ¬ (k₂ + k₁ + 1 ≤ k₂) := by omega
  rw [dite_eq_right hnot]
  congr 1; ext; dsimp; omega

private lemma mul_neg_of_neg_of_same_sign {u v w : ℝ} (hv : v ≠ 0)
    (h1 : u * v < 0) (h2 : 0 < v * w) :
    u * w < 0 := by
  have hprod : (u * v) * (v * w) < 0 := mul_neg_of_neg_of_pos h1 h2
  have heq : (u * v) * (v * w) = v ^ 2 * (u * w) := by ring
  rw [heq] at hprod
  have hsq : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  by_contra hnonneg
  push Not at hnonneg
  exact not_lt_of_ge (mul_nonneg hsq.le hnonneg) hprod

private lemma isAltSeq_glue_of_ne_zero {φ : ℝ → ℝ} {A : Set ℝ} {a : ℝ}
    (ha : a ∈ A) (hφa : φ a ≠ 0) {k₁ k₂ : ℕ}
    {θ₁ : Fin (k₁ + 1) → ℝ} (h₁ : IsAltSeq φ (A ∩ Iic a) k₁ θ₁)
    {θ₂ : Fin (k₂ + 1) → ℝ} (h₂ : IsAltSeq φ (A ∩ Ici a) k₂ θ₂) :
    ((k₁ + k₂ : ℕ) : ℕ∞) ≤ signChanges φ A := by
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simpa using (natCast_le_signChanges_of_isAltSeq h₂).trans
      (signChanges_mono_set inter_subset_left)
  rcases eq_or_ne k₂ 0 with rfl | hk₂
  · simpa using (natCast_le_signChanges_of_isAltSeq h₁).trans
      (signChanges_mono_set inter_subset_left)
  have h₁A := h₁.mono_set inter_subset_left
  have h₂A := h₂.mono_set inter_subset_left
  have htop1_le : θ₁ 0 ≤ a := (h₁.1 0).2
  have hbot2_ge : a ≤ θ₂ (Fin.last k₂) := (h₂.1 (Fin.last k₂)).2
  have hne0 : φ (θ₁ 0) ≠ 0 := h₁.ne_zero (Nat.one_le_iff_ne_zero.mpr hk₁) 0
  have hne2 : φ (θ₂ (Fin.last k₂)) ≠ 0 := h₂.ne_zero (Nat.one_le_iff_ne_zero.mpr hk₂) _
  let θa : Fin 1 → ℝ := fun _ ↦ a
  have haA : IsAltSeq φ A 0 θa := ⟨fun _ ↦ ha, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  by_cases hsign : φ a * φ (θ₂ (Fin.last k₂)) < 0
  · have hlt_a2 : a < θ₂ (Fin.last k₂) := lt_of_le_of_ne hbot2_ge fun heq ↦ by
      rw [← heq] at hsign; exact not_lt_of_ge (mul_self_nonneg _) hsign
    by_cases h0a : φ (θ₁ 0) * φ a < 0
    · have hlt0a : θ₁ 0 < a := lt_of_le_of_ne htop1_le fun heq ↦ by
        rw [heq] at h0a; exact not_lt_of_ge (mul_self_nonneg _) h0a
      have h2a := isAltSeq_append h₂A haA hlt_a2 hsign
      have hlast2a : appendAltSeq θ₂ θa (Fin.last (k₂ + 0 + 1)) = a := appendAltSeq_last θ₂ θa
      have h2a1 := isAltSeq_append h2a h₁A (hlast2a.symm ▸ hlt0a) (hlast2a.symm ▸ h0a)
      exact (Nat.cast_le.mpr (by omega)).trans (natCast_le_signChanges_of_isAltSeq h2a1)
    · have hpos0a : 0 < φ (θ₁ 0) * φ a :=
        lt_of_le_of_ne (not_lt.mp h0a) (mul_ne_zero hne0 hφa).symm
      have hjoin : φ (θ₁ 0) * φ (θ₂ (Fin.last k₂)) < 0 := by
        have h' := mul_neg_of_neg_of_same_sign hφa
          (show φ (θ₂ (Fin.last k₂)) * φ a < 0 by linarith [mul_comm (φ a) (φ (θ₂ (Fin.last k₂)))])
          (show 0 < φ a * φ (θ₁ 0) by linarith [mul_comm (φ (θ₁ 0)) (φ a)])
        linarith [mul_comm (φ (θ₁ 0)) (φ (θ₂ (Fin.last k₂)))]
      have hlt02 : θ₁ 0 < θ₂ (Fin.last k₂) := htop1_le.trans_lt hlt_a2
      have h21 := isAltSeq_append h₂A h₁A hlt02 hjoin
      exact (Nat.cast_le.mpr (by omega)).trans (natCast_le_signChanges_of_isAltSeq h21)
  · have hposa2 : 0 < φ a * φ (θ₂ (Fin.last k₂)) :=
      lt_of_le_of_ne (not_lt.mp hsign) (mul_ne_zero hφa hne2).symm
    by_cases h0a : φ (θ₁ 0) * φ a < 0
    · have hlt0a : θ₁ 0 < a := lt_of_le_of_ne htop1_le fun heq ↦ by
        rw [heq] at h0a; exact not_lt_of_ge (mul_self_nonneg _) h0a
      have hjoin : φ (θ₁ 0) * φ (θ₂ (Fin.last k₂)) < 0 :=
        mul_neg_of_neg_of_same_sign hφa h0a hposa2
      have hlt02 : θ₁ 0 < θ₂ (Fin.last k₂) := hlt0a.trans_le hbot2_ge
      have h21 := isAltSeq_append h₂A h₁A hlt02 hjoin
      exact (Nat.cast_le.mpr (by omega)).trans (natCast_le_signChanges_of_isAltSeq h21)
    · have hpos0a : 0 < φ (θ₁ 0) * φ a :=
        lt_of_le_of_ne (not_lt.mp h0a) (mul_ne_zero hne0 hφa).symm
      have hpos02 : 0 < φ (θ₁ 0) * φ (θ₂ (Fin.last k₂)) := by
        have hmul := mul_pos hpos0a hposa2
        have heq : (φ (θ₁ 0) * φ a) * (φ a * φ (θ₂ (Fin.last k₂))) =
            φ a ^ 2 * (φ (θ₁ 0) * φ (θ₂ (Fin.last k₂))) := by ring
        rw [heq] at hmul
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle) hmul
      obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₁
      let θ₁' : Fin (k₁' + 1) → ℝ := fun i ↦ θ₁ i.succ
      have h₁' : IsAltSeq φ A k₁' θ₁' :=
        ⟨fun i ↦ h₁A.1 i.succ, fun i ↦ h₁A.2.1 i.succ, fun i ↦ h₁A.2.2 i.succ⟩
      have hjoin : φ (θ₁' 0) * φ (θ₂ (Fin.last k₂)) < 0 :=
        mul_neg_of_neg_of_same_sign hne0 (h₁A.2.2 0) hpos02
      have hlt12 : θ₁' 0 < θ₂ (Fin.last k₂) := (h₁A.2.1 0).trans_le (htop1_le.trans hbot2_ge)
      have h21 := isAltSeq_append h₂A h₁' hlt12 hjoin
      exact (Nat.cast_le.mpr (by omega)).trans (natCast_le_signChanges_of_isAltSeq h21)

private lemma isAltSeq_split_of_ne_zero {φ : ℝ → ℝ} {A : Set ℝ} {a : ℝ}
    (ha : a ∈ A) (hφa : φ a ≠ 0) {k : ℕ} {θ : Fin (k + 1) → ℝ}
    (h : IsAltSeq φ A k θ) :
    (k : ℕ∞) ≤ signChanges φ (A ∩ Iic a) + signChanges φ (A ∩ Ici a) := by
  classical
  let S := Finset.univ.filter (fun i : Fin (k + 1) ↦ a ≤ θ i)
  have hS_prefix : ∀ i j : Fin (k + 1), j ≤ i → i ∈ S → j ∈ S := by
    intro i j hji hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (h.strictAnti.antitone hji)
  by_cases hS_empty : S = ∅
  · have hle : IsAltSeq φ (A ∩ Iic a) k θ :=
      ⟨fun i ↦ ⟨h.1 i, by
        have hnot : i ∉ S := by simp [hS_empty]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot.le⟩, h.2.1, h.2.2⟩
    exact (natCast_le_signChanges_of_isAltSeq hle).trans le_self_add
  · by_cases hS_full : S = Finset.univ
    · have hge : IsAltSeq φ (A ∩ Ici a) k θ :=
        ⟨fun i ↦ ⟨h.1 i, by
          have hmem : i ∈ S := by simp [hS_full]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem⟩, h.2.1, h.2.2⟩
      exact (natCast_le_signChanges_of_isAltSeq hge).trans le_add_self
    · let j := S.max' (Finset.nonempty_iff_ne_empty.mpr hS_empty)
      have hj_mem : j ∈ S := Finset.max'_mem S _
      have hj_lt : j.val < k := by
        by_contra hge_k
        have hj_last : j = Fin.last k := by ext; dsimp; omega
        have hall : S = Finset.univ := by
          ext i
          simp only [Finset.mem_univ, iff_true]
          exact hS_prefix (Fin.last k) i (Fin.le_last i) (hj_last ▸ hj_mem)
        exact hS_full hall
      have hj_ge_a : a ≤ θ j := (Finset.mem_filter.mp hj_mem).2
      have hj1_lt_a : θ ⟨j.val + 1, Nat.succ_lt_succ hj_lt⟩ < a := by
        by_contra hge_a
        push Not at hge_a
        have hj1_mem : (⟨j.val + 1, Nat.succ_lt_succ hj_lt⟩ : Fin (k + 1)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_a⟩
        exact Nat.not_succ_le_self j.val (Finset.le_max' S _ hj1_mem)
      let θ_hi : Fin (j.val + 1) → ℝ := fun idx ↦ θ ⟨idx.val, by omega⟩
      have halt_hi : IsAltSeq φ (A ∩ Ici a) j.val θ_hi := by
        refine ⟨fun idx ↦ ⟨h.1 _, ?_⟩, fun idx ↦ h.2.1 ⟨idx.val, by omega⟩,
          fun idx ↦ h.2.2 ⟨idx.val, by omega⟩⟩
        exact hj_ge_a.trans (h.strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ idx.2)))
      let m := k - j.val - 1
      let θ_lo : Fin (m + 1) → ℝ := fun idx ↦ θ ⟨j.val + 1 + idx.val, by omega⟩
      have halt_lo : IsAltSeq φ (A ∩ Iic a) m θ_lo := by
        refine ⟨fun idx ↦ ⟨h.1 _, ?_⟩, fun idx ↦ ?_, fun idx ↦ ?_⟩
        · exact (h.strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))).trans hj1_lt_a.le
        · have hlt := h.2.1 ⟨j.val + 1 + idx.val, by omega⟩
          have h1 : (⟨j.val + 1 + idx.val, by omega⟩ : Fin k).succ =
              ⟨j.val + 1 + idx.succ.val, by omega⟩ := by ext; dsimp; omega
          have h2 : (⟨j.val + 1 + idx.val, by omega⟩ : Fin k).castSucc =
              ⟨j.val + 1 + idx.castSucc.val, by omega⟩ := rfl
          rwa [h1, h2] at hlt
        · have hneg := h.2.2 ⟨j.val + 1 + idx.val, by omega⟩
          have h1 : (⟨j.val + 1 + idx.val, by omega⟩ : Fin k).succ =
              ⟨j.val + 1 + idx.succ.val, by omega⟩ := by ext; dsimp; omega
          have h2 : (⟨j.val + 1 + idx.val, by omega⟩ : Fin k).castSucc =
              ⟨j.val + 1 + idx.castSucc.val, by omega⟩ := rfl
          rwa [h1, h2] at hneg
      have hstep : φ (θ ⟨j.val + 1, Nat.succ_lt_succ hj_lt⟩) * φ (θ j) < 0 :=
        h.2.2 ⟨j.val, hj_lt⟩
      let θa : Fin 1 → ℝ := fun _ ↦ a
      by_cases hja : φ a * φ (θ j) < 0
      · have hlt_aj : a < θ j := lt_of_le_of_ne hj_ge_a fun heq ↦ by
          rw [heq] at hja; exact not_lt_of_ge (mul_self_nonneg _) hja
        have ha_hi : IsAltSeq φ (A ∩ Ici a) 0 θa :=
          ⟨fun _ ↦ ⟨ha, le_rfl⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
        have hlast_hi : θ_hi (Fin.last j.val) = θ j := by
          dsimp [θ_hi]
        have halt_hi' := isAltSeq_append halt_hi ha_hi (hlast_hi.symm ▸ hlt_aj)
          (hlast_hi.symm ▸ hja)
        have hhi_sc : ((j.val + 1 : ℕ) : ℕ∞) ≤ signChanges φ (A ∩ Ici a) :=
          natCast_le_signChanges_of_isAltSeq halt_hi'
        have hk_eq : (k : ℕ∞) = (m : ℕ∞) + ((j.val + 1 : ℕ) : ℕ∞) := by
          norm_cast; omega
        rw [hk_eq]
        exact add_le_add (natCast_le_signChanges_of_isAltSeq halt_lo) hhi_sc
      · have hnej : φ (θ j) ≠ 0 := h.ne_zero (by omega) j
        have hpos_aj : 0 < φ a * φ (θ j) :=
          lt_of_le_of_ne (not_lt.mp hja) (mul_ne_zero hφa hnej).symm
        have hj1a : φ (θ ⟨j.val + 1, Nat.succ_lt_succ hj_lt⟩) * φ a < 0 :=
          mul_neg_of_neg_of_same_sign hnej hstep
            (show 0 < φ (θ j) * φ a by linarith [mul_comm (φ a) (φ (θ j))])
        have ha_lo : IsAltSeq φ (A ∩ Iic a) 0 θa :=
          ⟨fun _ ↦ ⟨ha, le_rfl⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
        have halt_lo' := isAltSeq_append ha_lo halt_lo hj1_lt_a hj1a
        have hlo_sc : ((m + 1 : ℕ) : ℕ∞) ≤ signChanges φ (A ∩ Iic a) := by
          have h1 := natCast_le_signChanges_of_isAltSeq halt_lo'
          have heq : 0 + m + 1 = m + 1 := by omega
          rwa [heq] at h1
        have hk_eq : (k : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) + (j.val : ℕ∞) := by
          norm_cast; omega
        rw [hk_eq]
        exact add_le_add hlo_sc (natCast_le_signChanges_of_isAltSeq halt_hi)

/-- Splitting identity: if $a \in A$ and $\varphi(a) \ne 0$, then
$\mathrm{sc}(\varphi, A) = \mathrm{sc}(\varphi, A \cap (-\infty, a]) +
\mathrm{sc}(\varphi, A \cap [a, \infty))$. -/
theorem signChanges_eq_add_of_ne_zero {φ : ℝ → ℝ} {A : Set ℝ} {a : ℝ}
    (ha : a ∈ A) (hφa : φ a ≠ 0) :
    signChanges φ A = signChanges φ (A ∩ Iic a) + signChanges φ (A ∩ Ici a) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro n ⟨k, θ, rfl, h⟩
    exact isAltSeq_split_of_ne_zero ha hφa h
  · rcases eq_top_or_lt_top (signChanges φ (A ∩ Iic a)) with htop1 | hfin1
    · rw [htop1, top_add, top_le_iff, ← top_le_iff, ← htop1]
      exact signChanges_mono_set inter_subset_left
    rcases eq_top_or_lt_top (signChanges φ (A ∩ Ici a)) with htop2 | hfin2
    · rw [htop2, add_top, top_le_iff, ← top_le_iff, ← htop2]
      exact signChanges_mono_set inter_subset_left
    obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp hfin1.ne
    obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp hfin2.ne
    rw [← hk₁, ← hk₂]
    rcases eq_or_ne k₁ 0 with rfl | hk₁0
    · simpa [hk₂] using signChanges_mono_set (φ := φ) (inter_subset_left (s := A) (t := Ici a))
    rcases eq_or_ne k₂ 0 with rfl | hk₂0
    · simpa [hk₁] using signChanges_mono_set (φ := φ) (inter_subset_left (s := A) (t := Iic a))
    obtain ⟨θ₁, h₁⟩ := exists_isAltSeq_of_natCast_le_signChanges
      (Nat.one_le_iff_ne_zero.mpr hk₁0) hk₁.le
    obtain ⟨θ₂, h₂⟩ := exists_isAltSeq_of_natCast_le_signChanges
      (Nat.one_le_iff_ne_zero.mpr hk₂0) hk₂.le
    exact isAltSeq_glue_of_ne_zero ha hφa h₁ h₂

end SplittingIdentity

/-! ### Lower semi-continuity of $V$ (Lemma 2.1(i)) -/

section LowerSemiContinuity

/-- Interior-shifted alternating sequence in `truncKSet a N`: if $k \ge 1$ and
$(k : \mathbb{N}_\infty) \le \mathrm{sc}(\varphi, a)$ with $a \in [-r, 0)$, we can choose
$\theta_k < \dots < \theta_0$ in `truncKSet a N` with $a < \theta_k$. -/
lemma exists_strict_left_isAltSeq {r a : ℝ} (_hr : 0 < r) (ha : a ∈ Ico (-r) 0) {N : ℕ}
    {φ : PhaseSpace r N} {k : ℕ} (hk : 1 ≤ k)
    (h : (k : ℕ∞) ≤ signChangesAt r N φ a) :
    ∃ θ : Fin (k + 1) → ℝ, IsAltSeq (extendByZero r N φ) (truncKSet a N) k θ ∧
      a < θ (Fin.last k) := by
  obtain ⟨θ, halt⟩ := exists_isAltSeq_of_natCast_le_signChanges hk h
  have hge : a ≤ θ (Fin.last k) := by
    rcases halt.1 (Fin.last k) with hIcc | ⟨m, hm, hmeq⟩
    · exact hIcc.1
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm.1
      linarith [ha.2, hmeq]
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact ⟨θ, halt, hlt⟩
  · have hprev_gt : a < θ ⟨k - 1, by omega⟩ := by
      have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by ext; dsimp; omega
      have hcast : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := rfl
      have h2 := halt.2.1 ⟨k - 1, by omega⟩
      rw [hsucc, ← heq, hcast] at h2
      exact h2
    let b := min 0 (θ ⟨k - 1, by omega⟩)
    have hab : a < b := lt_min ha.2 hprev_gt
    have hprod_neg : extendByZero r N φ a * extendByZero r N φ (θ ⟨k - 1, by omega⟩) < 0 := by
      have hsucc : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by ext; dsimp; omega
      have hcast : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := rfl
      have h2 := halt.2.2 ⟨k - 1, by omega⟩
      rw [hsucc, ← heq, hcast] at h2
      exact h2
    have hcont : ContinuousOn (fun s ↦ extendByZero r N φ s *
        extendByZero r N φ (θ ⟨k - 1, by omega⟩)) (Icc a b) := by
      have hsub : Icc a b ⊆ KSet r N := fun s hs ↦
        mem_KSet_of_mem_Icc_sub ha.1 ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      have hcomp : ContinuousOn (extendByZero r N φ) (Icc a b) := by
        have hdom : Continuous ((Icc a b).domRestrict (extendByZero r N φ)) := by
          convert φ.continuous.comp (continuous_subtype_val.subtype_mk
            fun x : Icc a b ↦ hsub x.2) using 1
          ext x
          exact extendByZero_of_mem φ (hsub x.2)
        exact continuousOn_iff_continuous_domRestrict.mpr hdom
      exact hcomp.mul continuousOn_const
    let ε := -(extendByZero r N φ a * extendByZero r N φ (θ ⟨k - 1, by omega⟩))
    have hε : 0 < ε := neg_pos.mpr hprod_neg
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousWithinAt_iff.mp
      (hcont a ⟨le_rfl, hab.le⟩) ε hε
    let c := a + min ((b - a) / 2) (δ' / 2)
    have hca : a < c := by
      have h1 : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
      have h2 : 0 < δ' / 2 := half_pos hδ'
      have hmin : 0 < min ((b - a) / 2) (δ' / 2) := lt_min h1 h2
      dsimp [c]; linarith
    have hcb : c < b := by
      have h1 : min ((b - a) / 2) (δ' / 2) ≤ (b - a) / 2 := min_le_left _ _
      have h2 : (b - a) / 2 < b - a := half_lt_self (sub_pos.mpr hab)
      dsimp [c]; linarith
    have hcdist : dist c a < δ' := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hca)]
      have h1 : min ((b - a) / 2) (δ' / 2) ≤ δ' / 2 := min_le_right _ _
      have h2 : δ' / 2 < δ' := half_lt_self hδ'
      dsimp [c]; linarith
    have hc_dist := hball ⟨hca.le, hcb.le⟩ hcdist
    rw [Real.dist_eq, abs_lt] at hc_dist
    have hc_neg : extendByZero r N φ c * extendByZero r N φ (θ ⟨k - 1, by omega⟩) < 0 := by
      dsimp [ε] at hc_dist; linarith [hc_dist.2]
    let θ' : Fin (k + 1) → ℝ := Function.update θ (Fin.last k) c
    have halt' : IsAltSeq (extendByZero r N φ) (truncKSet a N) k θ' := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [θ']
        by_cases hi : i = Fin.last k
        · subst hi
          rw [Function.update_self]
          exact Or.inl ⟨hca.le, hcb.le.trans (min_le_left _ _)⟩
        · rw [Function.update_of_ne hi]
          exact halt.1 i
      · dsimp only [θ']
        by_cases hi : i.succ = Fin.last k
        · have hi_cast : i.castSucc ≠ Fin.last k := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hi_eq : i.castSucc = ⟨k - 1, by omega⟩ := by
            have := congrArg Fin.val hi; ext; dsimp at this ⊢; omega
          rw [hi, Function.update_self, Function.update_of_ne hi_cast, hi_eq]
          exact hcb.trans_le (min_le_right _ _)
        · have hi_cast : i.castSucc ≠ Fin.last k := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hi, Function.update_of_ne hi_cast]
          exact halt.2.1 i
      · dsimp only [θ']
        by_cases hi : i.succ = Fin.last k
        · have hi_cast : i.castSucc ≠ Fin.last k := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hi_eq : i.castSucc = ⟨k - 1, by omega⟩ := by
            have := congrArg Fin.val hi; ext; dsimp at this ⊢; omega
          rw [hi, Function.update_self, Function.update_of_ne hi_cast, hi_eq]
          exact hc_neg
        · have hi_cast : i.castSucc ≠ Fin.last k := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hi, Function.update_of_ne hi_cast]
          exact halt.2.2 i
    refine ⟨θ', halt', ?_⟩
    dsimp [θ']; rw [Function.update_self]; exact hca

/-- Lower semi-continuity of $V(\varphi, a)$ on $(\mathcal{C}_{\mathbb{K}} \setminus \{0\})
\times [-r, 0)$ ( (i)). -/
theorem lyapunovVAt_le_liminf {δ r a : ℝ} (hδ : δ = 1 ∨ δ = -1) (hr : 0 < r)
    (ha : a ∈ Ico (-r) 0) {N : ℕ} {φ : PhaseSpace r N}
    {φn : ℕ → PhaseSpace r N} {an : ℕ → ℝ}
    (_han : ∀ n, an n ∈ Ico (-r) 0)
    (hφ_lim : Tendsto φn atTop (𝓝 φ)) (ha_lim : Tendsto an atTop (𝓝 a)) :
    lyapunovVAt δ r N φ a ≤ Filter.liminf (fun n ↦ lyapunovVAt δ r N (φn n) (an n)) atTop := by
  rw [le_liminf_iff]
  intro b hb
  have hb_fin : b < ⊤ := lt_of_lt_of_le hb le_top
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb_fin.ne
  by_cases hsc0 : signChangesAt r N φ a = 0
  · rcases hδ with rfl | rfl
    · have h0 : lyapunovVAt 1 r N φ a = 0 := by
        change (if (1 : ℝ) = 1 then vPlus (signChangesAt r N φ a) else _) = 0
        rw [hsc0]
        split_ifs with h1
        · rfl
        · exact absurd rfl h1
      rw [h0] at hb
      exact absurd hb (not_lt_of_ge zero_le)
    · have hm0 : m = 0 := by
        have h1 : lyapunovVAt (-1) r N φ a = 1 := by
          change (if (-1 : ℝ) = 1 then _ else vMinus (signChangesAt r N φ a)) = 1
          rw [hsc0]
          split_ifs with h2
          · norm_num at h2
          · rfl
        rw [h1] at hb
        have : m < 1 := Nat.cast_lt.mp hb
        omega
      subst hm0
      refine Eventually.of_forall fun n ↦ ?_
      have h1 : (1 : ℕ∞) ≤ lyapunovVAt (-1) r N (φn n) (an n) := by
        simp only [lyapunovVAt_def, lyapunovV_def, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
        exact one_le_vMinus _
      exact lt_of_lt_of_le zero_lt_one h1
  · have hex_k : ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ signChangesAt r N φ a ∧
        ((m + 1 : ℕ) : ℕ∞) ≤ (if δ = 1 then vPlus (k : ℕ∞) else vMinus (k : ℕ∞)) := by
      rcases eq_top_or_lt_top (signChangesAt r N φ a) with htop | hfin
      · refine ⟨m + 1, by omega, by simp [htop], ?_⟩
        split_ifs <;> simp only [vPlus_coe, vMinus_coe] <;> split_ifs <;>
          exact Nat.cast_le.mpr (by omega)
      · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp hfin.ne
        have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun hs0 ↦ hsc0 (hs ▸ by simp [hs0])
        refine ⟨s, hs_pos, hs.le, ?_⟩
        have hV : lyapunovVAt δ r N φ a =
            if δ = 1 then vPlus (s : ℕ∞) else vMinus (s : ℕ∞) := by
          change (if δ = 1 then vPlus (signChangesAt r N φ a)
            else vMinus (signChangesAt r N φ a)) = _
          rw [← hs]
        rw [← hV]
        exact Order.add_one_le_of_lt hb
    obtain ⟨k, hk1, hk_le, hm_le_V⟩ := hex_k
    obtain ⟨θ, halt, hθ_gt⟩ := exists_strict_left_isAltSeq hr ha hk1 hk_le
    let α := Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (k + 1) ↦ |extendByZero r N φ (θ i)|)
    have hα_pos : 0 < α := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact abs_pos.mpr (halt.ne_zero hk1 i)
    have hev_φ := eventually_atTop.mpr (Metric.tendsto_atTop.mp hφ_lim (α / 2) (half_pos hα_pos))
    have hev_a := eventually_atTop.mpr
      (Metric.tendsto_atTop.mp ha_lim (θ (Fin.last k) - a) (sub_pos.mpr hθ_gt))
    filter_upwards [hev_φ, hev_a] with n hφn han_dist
    have han_lt : an n < θ (Fin.last k) := by
      rw [Real.dist_eq, abs_lt] at han_dist
      linarith [han_dist.2]
    have halt_n : IsAltSeq (extendByZero r N (φn n)) (truncKSet (an n) N) k θ := by
      refine ⟨fun i ↦ ?_, halt.2.1, fun i ↦ ?_⟩
      · rcases halt.1 i with hIcc | hNat
        · left
          exact ⟨han_lt.le.trans (halt.strictAnti.antitone (Fin.le_last i)), hIcc.2⟩
        · exact Or.inr hNat
      · have hsame : ∀ j : Fin (k + 1),
            0 < extendByZero r N (φn n) (θ j) * extendByZero r N φ (θ j) := by
          intro j
          have hdiff : |extendByZero r N (φn n) (θ j) - extendByZero r N φ (θ j)| ≤
              ‖φn n - φ‖ := by
            rw [← extendByZero_sub]
            exact abs_extendByZero_le_norm (φn n - φ) (θ j)
          have hnorm_lt : ‖φn n - φ‖ < α / 2 := by
            rwa [dist_eq_norm] at hφn
          have hα_le : α ≤ |extendByZero r N φ (θ j)| :=
            Finset.inf'_le _ (Finset.mem_univ j)
          have hlt_abs : |extendByZero r N (φn n) (θ j) - extendByZero r N φ (θ j)| <
              |extendByZero r N φ (θ j)| := by linarith
          rw [abs_lt] at hlt_abs
          rcases lt_trichotomy (extendByZero r N φ (θ j)) 0 with hneg | h0 | hpos
          · rw [abs_of_neg hneg] at hlt_abs
            exact mul_pos_of_neg_of_neg (by linarith) hneg
          · exact absurd h0 (halt.ne_zero hk1 j)
          · rw [abs_of_pos hpos] at hlt_abs
            exact mul_pos (by linarith) hpos
        have h1 := hsame i.succ
        have h2 := hsame i.castSucc
        have hmul := mul_pos h1 h2
        have horig := halt.2.2 i
        have hp := mul_neg_of_pos_of_neg hmul horig
        have heq : (extendByZero r N (φn n) (θ i.succ) * extendByZero r N φ (θ i.succ)) *
            (extendByZero r N (φn n) (θ i.castSucc) * extendByZero r N φ (θ i.castSucc)) *
            (extendByZero r N φ (θ i.succ) * extendByZero r N φ (θ i.castSucc)) =
            (extendByZero r N (φn n) (θ i.succ) * extendByZero r N (φn n) (θ i.castSucc)) *
            (extendByZero r N φ (θ i.succ) * extendByZero r N φ (θ i.castSucc)) ^ 2 := by ring
        rw [heq] at hp
        have hsq : 0 < (extendByZero r N φ (θ i.succ) * extendByZero r N φ (θ i.castSucc)) ^ 2 :=
          sq_pos_of_ne_zero
            (mul_ne_zero (halt.ne_zero hk1 i.succ) (halt.ne_zero hk1 i.castSucc))
        by_contra hnonneg
        push Not at hnonneg
        exact not_lt_of_ge (mul_nonneg hnonneg hsq.le) hp
    have hkn : (k : ℕ∞) ≤ signChangesAt r N (φn n) (an n) :=
      natCast_le_signChanges_of_isAltSeq halt_n
    have hle_succ : ((m + 1 : ℕ) : ℕ∞) ≤ lyapunovVAt δ r N (φn n) (an n) := by
      refine hm_le_V.trans ?_
      simp only [lyapunovVAt_def, lyapunovV_def]
      split_ifs
      · exact vPlus_mono hkn
      · exact vMinus_mono hkn
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hle_succ

end LowerSemiContinuity

end Papers.arxiv_2502_03648
