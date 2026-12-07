module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23703.TwoByTwo

import Mathlib.Data.Finset.Powerset

/-!
# Sharp Lower Bound and Tightness for $2 \times 2$ Generic Regular Systems

This module formalizes Section 4.2 of Grigoriev and Garay López, *Minimal solutions of tropical
linear differential systems* (`arXiv:2503.23703v1`), establishing under standard Lean axioms that
the upper bound $(k_0 + k_1)(k_0 + k_1 + 1) / 2$ of `Papers.arxiv_2503_23703.TwoByTwo` is attained
for every differential order $k = (k_0, k_1) \in \mathbb{N}^2$:

- Growth and monotonicity properties of the maps $j \mapsto A_j(P)$ under step inequalities on the
  coefficients of a univariate TLDE $P$ (Remark 4.9).
- Coefficient inequalities Eqs. (50)–(54) (`SysSatisfiesTwoByTwoIneqs`) and their strict-step
  variant (`SysSatisfiesStrictTwoByTwoIneqs`), which implies `SysIsRegular`.
- Construction of minimal solutions of all types $i)_{uv}$, $i)_{uu}$ (for all $0 \le i \le i_0 <
  k_0$, including the double-active case $i = i_0$), and $i)_{vv}$ (for all $0 \le p \le p_0 <
  k_1$), together with nonexistence of minimal solutions of types $i)_u$ and $i)_v$ and the exact
  minimal-solution count $(k_0 + k_1)(k_0 + k_1 + 1) / 2$ (Theorem 4.10).
- An explicit family `twoByTwoWitnessSys k` of regular generic $2 \times 2$ systems realizing the
  maximal count for all $k : \mathrm{Fin}\, 2 \to \mathbb{N}$ (Corollary 4.11).

## Main declarations

* `evalA1_eq_add_of_step_ge`, `evalA1_strictMono_of_step_ge`, `evalA1_eq_coeff_of_step_le_one`,
  `evalA1_strictAnti_of_step_lt`: Remark 4.9.
* `SysSatisfiesTwoByTwoIneqs`, `SysSatisfiesStrictTwoByTwoIneqs`,
  `sysIsRegular_of_strictTwoByTwoIneqs`: system inequalities and repaired regularity criterion.
* `twoByTwo_construction`, `ncard_sysMinSolSet_eq_of_twoByTwoIneqs`: Theorem 4.10.
* `twoByTwoWitnessSys`, `exists_twoByTwo_ncard_eq`, `max_ncard_sysMinSolSet_twoByTwo`:
  Corollary 4.11.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 4.2.

## Formalization Notes

In Theorem 4.10, the weak step inequalities Eqs. (50) and (53) with increment $\ge 1$ allow
$a_{i+1} = a_i + 1$, which places $P \in V(A_{i+1})$ and prevents regularity. Replacing the
increment $\ge 1$ by $\ge 2$ (`SysSatisfiesStrictTwoByTwoIneqs`) yields regularity
(`sysIsRegular_of_strictTwoByTwoIneqs`), while the minimal-solution construction itself holds under
`SysIsRegular`, `SysIsGeneric`, and the original inequalities `SysSatisfiesTwoByTwoIneqs`.
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Monotonicity of $A_j(P)$ (Remark 4.9) -/

section RemarkIncrease

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma coeff_sub_le_of_step_ge {k : ℕ} {P : TLDE1 k}
    (hstep : ∀ i : Fin k, P i.castSucc + 1 ≤ P i.succ) (i : Fin (k + 1)) :
    P 0 + (i.1 : ℤ) ≤ P i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
    rw [h0]; simp
  | succ m ih =>
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hs := hstep ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    have h1 : (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin k).castSucc =
        ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.ext rfl
    have h2 : (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin k).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
    rw [h1, h2] at hs
    dsimp only at hprev ⊢
    omega

/-- Remark 4.9 (part 1): if $a_{i+1} \ge a_i + 1$ for all $0 \le i < k$, then
$A_j(P) = a_0 + j$ for every $j \in \mathbb{N}$. -/
theorem evalA1_eq_add_of_step_ge {k : ℕ} {P : TLDE1 k}
    (hstep : ∀ i : Fin k, P i.castSucc + 1 ≤ P i.succ) (j : ℕ) :
    evalA1 P j = P 0 + (j : ℤ) := by
  apply le_antisymm
  · have h0 := evalA1_le P 0 (Nat.zero_le j)
    simpa using h0
  · refine le_evalA1_iff.mpr fun i _ ↦ ?_
    have hi := coeff_sub_le_of_step_ge hstep i
    omega

/-- Remark 4.9 (part 1, monotonicity): if $a_{i+1} \ge a_i + 1$ for all
$0 \le i < k$, then $j \mapsto A_j(P)$ is strictly increasing on $\mathbb{N}$. -/
theorem evalA1_strictMono_of_step_ge {k : ℕ} {P : TLDE1 k}
    (hstep : ∀ i : Fin k, P i.castSucc + 1 ≤ P i.succ) :
    StrictMono (evalA1 P) := fun a b hab ↦ by
  rw [evalA1_eq_add_of_step_ge hstep a, evalA1_eq_add_of_step_ge hstep b]
  omega

private lemma coeff_sub_anti_of_step_le_one {k : ℕ} {P : TLDE1 k}
    (hstep : ∀ i : Fin k, P i.succ ≤ P i.castSucc + 1) {a b : Fin (k + 1)} (hab : a.1 ≤ b.1) :
    P b - (b.1 : ℤ) ≤ P a - (a.1 : ℤ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    subst hba; exact le_rfl
  | succ d ih =>
    have hprev_lt : a.1 + d < k + 1 := by omega
    have hprev := ih (b := ⟨a.1 + d, hprev_lt⟩) (Nat.le_add_right a.1 d) rfl
    have hs := hstep ⟨a.1 + d, by omega⟩
    have h1 : (⟨a.1 + d, by omega⟩ : Fin k).castSucc = ⟨a.1 + d, hprev_lt⟩ := Fin.ext rfl
    have h2 : (⟨a.1 + d, by omega⟩ : Fin k).succ = b := Fin.ext (by simp; omega)
    rw [h1, h2] at hs
    dsimp only at hprev
    omega

/-- Remark 4.9 (part 2): if $a_{i+1} \le a_i + 1$ for all $0 \le i < k$, then
$A_j(P) = a_j$ for all $0 \le j \le k$. -/
theorem evalA1_eq_coeff_of_step_le_one {k : ℕ} {P : TLDE1 k}
    (hstep : ∀ i : Fin k, P i.succ ≤ P i.castSucc + 1) (j : Fin (k + 1)) :
    evalA1 P j.1 = P j := by
  apply le_antisymm
  · simpa using evalA1_le P j le_rfl
  · refine le_evalA1_iff.mpr fun i hi ↦ ?_
    have h := coeff_sub_anti_of_step_le_one hstep hi
    omega

private lemma coeff_strictAnti_of_step_lt {k : ℕ} {P : TLDE1 k}
    (hstep : ∀ i : Fin k, P i.succ < P i.castSucc) :
    StrictAnti P := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  induction d generalizing b with
  | zero =>
    have hs := hstep ⟨a.1, by omega⟩
    have h1 : (⟨a.1, by omega⟩ : Fin k).castSucc = a := Fin.ext rfl
    have h2 : (⟨a.1, by omega⟩ : Fin k).succ = b := Fin.ext (by simp; omega)
    rwa [h1, h2] at hs
  | succ d ih =>
    have hprev_lt : a.1 + 1 + d < k + 1 := by omega
    have hprev := ih (b := ⟨a.1 + 1 + d, hprev_lt⟩) (by change a.1 < a.1 + 1 + d; omega) rfl
    have hs := hstep ⟨a.1 + 1 + d, by omega⟩
    have h1 : (⟨a.1 + 1 + d, by omega⟩ : Fin k).castSucc = ⟨a.1 + 1 + d, hprev_lt⟩ := Fin.ext rfl
    have h2 : (⟨a.1 + 1 + d, by omega⟩ : Fin k).succ = b := Fin.ext (by simp; omega)
    rw [h1, h2] at hs
    exact lt_trans hs hprev

/-- Remark 4.9 (part 3): if $a_{i+1} < a_i$ for all $0 \le i < k$, then
$j \mapsto A_j(P)$ is strictly decreasing on $\{0, \dots, k\}$. -/
theorem evalA1_strictAnti_of_step_lt {k : ℕ} {P : TLDE1 k}
    (hstep : ∀ i : Fin k, P i.succ < P i.castSucc) :
    StrictAnti (fun j : Fin (k + 1) ↦ evalA1 P j.1) := by
  have hle : ∀ i : Fin k, P i.succ ≤ P i.castSucc + 1 := fun i ↦ by
    have := hstep i; omega
  intro a b hab
  dsimp only
  rw [evalA1_eq_coeff_of_step_le_one hle a, evalA1_eq_coeff_of_step_le_one hle b]
  exact coeff_strictAnti_of_step_lt hstep hab

end RemarkIncrease

/-! ### System inequalities and repaired regularity (Theorem 4.10) -/

section SystemInequalities

/-- The coefficient inequalities Eqs. (50)–(54) of Theorem 4.10 for a $2 \times 2$
TLDE system. -/
def SysSatisfiesTwoByTwoIneqs {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) : Prop :=
  (∀ i : Fin (k 0), sys 0 0 i.castSucc + 1 ≤ sys 0 0 i.succ) ∧
  (∀ i : Fin (k 1), sys 0 1 i.succ ≤ sys 0 1 i.castSucc - 1) ∧
  (∀ i : Fin (k 0), sys 1 0 i.succ ≤ sys 1 0 i.castSucc - 1) ∧
  (∀ i : Fin (k 1), sys 1 1 i.castSucc + 1 ≤ sys 1 1 i.succ) ∧
  (sys 0 1 0 < sys 0 0 0 ∧ sys 1 0 0 < sys 1 1 0)

/-- Definitional expansion of `SysSatisfiesTwoByTwoIneqs`. -/
theorem sysSatisfiesTwoByTwoIneqs_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    SysSatisfiesTwoByTwoIneqs sys ↔
      (∀ i : Fin (k 0), sys 0 0 i.castSucc + 1 ≤ sys 0 0 i.succ) ∧
      (∀ i : Fin (k 1), sys 0 1 i.succ ≤ sys 0 1 i.castSucc - 1) ∧
      (∀ i : Fin (k 0), sys 1 0 i.succ ≤ sys 1 0 i.castSucc - 1) ∧
      (∀ i : Fin (k 1), sys 1 1 i.castSucc + 1 ≤ sys 1 1 i.succ) ∧
      (sys 0 1 0 < sys 0 0 0 ∧ sys 1 0 0 < sys 1 1 0) :=
  Iff.rfl

/-- Strict-step variant of `SysSatisfiesTwoByTwoIneqs` replacing the step $\ge 1$ in Eqs. (50) and
(53) by $\ge 2$, which guarantees regularity (`sysIsRegular_of_strictTwoByTwoIneqs`). -/
def SysSatisfiesStrictTwoByTwoIneqs {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) : Prop :=
  (∀ i : Fin (k 0), sys 0 0 i.castSucc + 2 ≤ sys 0 0 i.succ) ∧
  (∀ i : Fin (k 1), sys 0 1 i.succ ≤ sys 0 1 i.castSucc - 1) ∧
  (∀ i : Fin (k 0), sys 1 0 i.succ ≤ sys 1 0 i.castSucc - 1) ∧
  (∀ i : Fin (k 1), sys 1 1 i.castSucc + 2 ≤ sys 1 1 i.succ) ∧
  (sys 0 1 0 < sys 0 0 0 ∧ sys 1 0 0 < sys 1 1 0)

/-- Definitional expansion of `SysSatisfiesStrictTwoByTwoIneqs`. -/
theorem sysSatisfiesStrictTwoByTwoIneqs_def {k : Fin 2 → ℕ} (sys : TLDESystem 2 k) :
    SysSatisfiesStrictTwoByTwoIneqs sys ↔
      (∀ i : Fin (k 0), sys 0 0 i.castSucc + 2 ≤ sys 0 0 i.succ) ∧
      (∀ i : Fin (k 1), sys 0 1 i.succ ≤ sys 0 1 i.castSucc - 1) ∧
      (∀ i : Fin (k 0), sys 1 0 i.succ ≤ sys 1 0 i.castSucc - 1) ∧
      (∀ i : Fin (k 1), sys 1 1 i.castSucc + 2 ≤ sys 1 1 i.succ) ∧
      (sys 0 1 0 < sys 0 0 0 ∧ sys 1 0 0 < sys 1 1 0) :=
  Iff.rfl

/-- Strict-step inequalities imply the weak inequalities `SysSatisfiesTwoByTwoIneqs`. -/
theorem SysSatisfiesStrictTwoByTwoIneqs.toWeak {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (h : SysSatisfiesStrictTwoByTwoIneqs sys) : SysSatisfiesTwoByTwoIneqs sys :=
  ⟨fun i ↦ by have := h.1 i; omega, h.2.1, h.2.2.1,
    fun i ↦ by have := h.2.2.2.1 i; omega, h.2.2.2.2⟩

private lemma coeff_sub_strictMono_of_step_ge_two {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.castSucc + 2 ≤ P i.succ) {a b : Fin (m + 1)} (hab : a.1 < b.1) :
    P a - (a.1 : ℤ) < P b - (b.1 : ℤ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  induction d generalizing b with
  | zero =>
    have hs := hstep ⟨a.1, by omega⟩
    have h1 : (⟨a.1, by omega⟩ : Fin m).castSucc = a := Fin.ext rfl
    have h2 : (⟨a.1, by omega⟩ : Fin m).succ = b := Fin.ext (by simp; omega)
    rw [h1, h2] at hs
    omega
  | succ d ih =>
    have hprev_lt : a.1 + 1 + d < m + 1 := by omega
    have hprev := ih (b := ⟨a.1 + 1 + d, hprev_lt⟩) (by dsimp only; omega) rfl
    have hs := hstep ⟨a.1 + 1 + d, by omega⟩
    have h1 : (⟨a.1 + 1 + d, by omega⟩ : Fin m).castSucc = ⟨a.1 + 1 + d, hprev_lt⟩ := Fin.ext rfl
    have h2 : (⟨a.1 + 1 + d, by omega⟩ : Fin m).succ = b := Fin.ext (by simp; omega)
    rw [h1, h2] at hs
    dsimp only at hprev
    omega

private lemma not_isInHyperplaneA1_of_step_ge_two {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.castSucc + 2 ≤ P i.succ) (α : Fin (m + 1)) :
    ¬ IsInHyperplaneA1 P α.1 := by
  have hge1 : ∀ i : Fin m, P i.castSucc + 1 ≤ P i.succ := fun i ↦ by have := hstep i; omega
  have heval := evalA1_eq_add_of_step_ge hge1 α.1
  intro hhyp
  obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := isInHyperplaneA1_iff.mp hhyp
  rw [heval] at h1 h2
  have hzero : ∀ i : Fin (m + 1), P i + (α.1 : ℤ) - (i.1 : ℤ) = P 0 + (α.1 : ℤ) → i = 0 :=
    fun i hi ↦ by
      by_contra hne
      have hpos : (0 : Fin (m + 1)).1 < i.1 := Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
      have hlt := coeff_sub_strictMono_of_step_ge_two hstep hpos
      have h0val : (0 : Fin (m + 1)).1 = 0 := rfl
      rw [h0val] at hlt
      omega
  exact h12 ((hzero i₁ h1).trans (hzero i₂ h2).symm)

private lemma not_isInHyperplaneA1_of_step_le_neg_one {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.succ ≤ P i.castSucc - 1) (α : Fin (m + 1)) :
    ¬ IsInHyperplaneA1 P α.1 := by
  have hlt : ∀ i : Fin m, P i.succ < P i.castSucc := fun i ↦ by have := hstep i; omega
  have hle1 : ∀ i : Fin m, P i.succ ≤ P i.castSucc + 1 := fun i ↦ by have := hstep i; omega
  have heval := evalA1_eq_coeff_of_step_le_one hle1 α
  intro hhyp
  obtain ⟨i₁, i₂, h12, hi₁, hi₂, h1, h2⟩ := isInHyperplaneA1_iff.mp hhyp
  rw [heval] at h1 h2
  have huniq : ∀ i : Fin (m + 1), i.1 ≤ α.1 → P i + (α.1 : ℤ) - (i.1 : ℤ) = P α → i = α :=
    fun i hi heq ↦ by
      by_contra hne
      have hilt : i < α := Fin.lt_def.mpr (lt_of_le_of_ne hi fun h ↦ hne (Fin.ext h))
      have hanti := coeff_strictAnti_of_step_lt hlt hilt
      omega
  exact h12 ((huniq i₁ hi₁ h1).trans (huniq i₂ hi₂ h2).symm)

/-- Repaired regularity part of Theorem 4.10: every $2 \times 2$ TLDE system
satisfying `SysSatisfiesStrictTwoByTwoIneqs` is regular. -/
theorem sysIsRegular_of_strictTwoByTwoIneqs {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (h : SysSatisfiesStrictTwoByTwoIneqs sys) : SysIsRegular sys := by
  obtain ⟨h32, h33, h34, h35, h37a, h37b⟩ := h
  have h32w : ∀ i : Fin (k 0), sys 0 0 i.castSucc + 1 ≤ sys 0 0 i.succ := fun i ↦ by
    have := h32 i; omega
  have h35w : ∀ i : Fin (k 1), sys 1 1 i.castSucc + 1 ≤ sys 1 1 i.succ := fun i ↦ by
    have := h35 i; omega
  have h33lt : ∀ i : Fin (k 1), sys 0 1 i.succ < sys 0 1 i.castSucc := fun i ↦ by
    have := h33 i; omega
  have h34lt : ∀ i : Fin (k 0), sys 1 0 i.succ < sys 1 0 i.castSucc := fun i ↦ by
    have := h34 i; omega
  rw [sysIsRegular_iff]
  intro l
  rw [isRegular_iff]
  rcases fin_two_cases l with rfl | rfl
  · refine ⟨fun j α ↦ ?_, fun ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ heq ↦ ?_⟩
    · rcases fin_two_cases j with rfl | rfl
      · exact not_isInHyperplaneA1_of_step_ge_two h32 α
      · exact not_isInHyperplaneA1_of_step_le_neg_one h33 α
    · dsimp only at heq
      rw [evalA_eq_evalA1, evalA_eq_evalA1] at heq
      rcases fin_two_cases j₁ with rfl | rfl <;> rcases fin_two_cases j₂ with rfl | rfl
      · rw [evalA1_eq_add_of_step_ge h32w α₁.1, evalA1_eq_add_of_step_ge h32w α₂.1] at heq
        exact congrArg (Sigma.mk 0) (Fin.ext (by omega))
      · exfalso
        rw [evalA1_eq_add_of_step_ge h32w α₁.1] at heq
        have hle0 : evalA1 (sys 0 1) α₂.1 ≤ sys 0 1 0 := by
          have h := (evalA1_strictAnti_of_step_lt h33lt).antitone (Fin.zero_le α₂.castSucc)
          rw [Fin.val_castSucc, Fin.val_zero, evalA1_zero] at h
          exact h.trans_eq (congrArg (sys 0 1) (Fin.ext rfl))
        omega
      · exfalso
        rw [evalA1_eq_add_of_step_ge h32w α₂.1] at heq
        have hle0 : evalA1 (sys 0 1) α₁.1 ≤ sys 0 1 0 := by
          have h := (evalA1_strictAnti_of_step_lt h33lt).antitone (Fin.zero_le α₁.castSucc)
          rw [Fin.val_castSucc, Fin.val_zero, evalA1_zero] at h
          exact h.trans_eq (congrArg (sys 0 1) (Fin.ext rfl))
        omega
      · have hinj := (evalA1_strictAnti_of_step_lt h33lt).injective
        have hcast : α₁.castSucc = α₂.castSucc := hinj heq
        exact congrArg (Sigma.mk 1) (Fin.castSucc_inj.mp hcast)
  · refine ⟨fun j α ↦ ?_, fun ⟨j₁, α₁⟩ ⟨j₂, α₂⟩ heq ↦ ?_⟩
    · rcases fin_two_cases j with rfl | rfl
      · exact not_isInHyperplaneA1_of_step_le_neg_one h34 α
      · exact not_isInHyperplaneA1_of_step_ge_two h35 α
    · dsimp only at heq
      rw [evalA_eq_evalA1, evalA_eq_evalA1] at heq
      rcases fin_two_cases j₁ with rfl | rfl <;> rcases fin_two_cases j₂ with rfl | rfl
      · have hinj := (evalA1_strictAnti_of_step_lt h34lt).injective
        have hcast : α₁.castSucc = α₂.castSucc := hinj heq
        exact congrArg (Sigma.mk 0) (Fin.castSucc_inj.mp hcast)
      · exfalso
        rw [evalA1_eq_add_of_step_ge h35w α₂.1] at heq
        have hle0 : evalA1 (sys 1 0) α₁.1 ≤ sys 1 0 0 := by
          have h := (evalA1_strictAnti_of_step_lt h34lt).antitone (Fin.zero_le α₁.castSucc)
          rw [Fin.val_castSucc, Fin.val_zero, evalA1_zero] at h
          exact h.trans_eq (congrArg (sys 1 0) (Fin.ext rfl))
        omega
      · exfalso
        rw [evalA1_eq_add_of_step_ge h35w α₁.1] at heq
        have hle0 : evalA1 (sys 1 0) α₂.1 ≤ sys 1 0 0 := by
          have h := (evalA1_strictAnti_of_step_lt h34lt).antitone (Fin.zero_le α₂.castSucc)
          rw [Fin.val_castSucc, Fin.val_zero, evalA1_zero] at h
          exact h.trans_eq (congrArg (sys 1 0) (Fin.ext rfl))
        omega
      · rw [evalA1_eq_add_of_step_ge h35w α₁.1, evalA1_eq_add_of_step_ge h35w α₂.1] at heq
        exact congrArg (Sigma.mk 1) (Fin.ext (by omega))

end SystemInequalities

/-! ### Minimal-solution construction and exact count (Theorem 4.10) -/

section Construction

/-- Sufficient condition for a tuple `S : Fin 2 → Set ℕ` to solve a single TLDE `P`: two
monomials in `S` (distinct, with `p < k j₁` if in the same coordinate) attain equal `evalA` value
which is minimal among all monomials of `S`. -/
private lemma isSol_of_min_pair {k : Fin 2 → ℕ} {P : TLDE k} {S : Fin 2 → Set ℕ}
    {j₁ j₂ : Fin 2} {p q : ℕ}
    (hp : p ∈ S j₁) (hq : q ∈ S j₂) (hne : j₁ ≠ j₂ ∨ p < q)
    (heq : evalA P j₁ p = evalA P j₂ q) (hno : j₁ = j₂ → p < k j₁)
    (hmin : ∀ j : Fin 2, ∀ α ∈ S j, evalA P j₁ p ≤ evalA P j α) :
    IsSol P S ∧ tropEval P S = ((evalA P j₁ p : ℤ) : WithTop ℤ) := by
  let T₀ := singleSol j₁ p ⊔ singleSol j₂ q
  have hT₀S : T₀ ≤ S := sup_le (singleSol_le_iff.mpr hp) (singleSol_le_iff.mpr hq)
  have hT₀sol : IsSol P T₀ := isSol_two_monomials_of_evalA_eq hne heq hno
  have hT₀eval : tropEval P T₀ = ((evalA P j₁ p : ℤ) : WithTop ℤ) := by
    rw [tropEval_sup, ← coe_evalA_eq_tropEval_singleSol, ← coe_evalA_eq_tropEval_singleSol,
      heq, min_self]
  have hSeval : tropEval P S = ((evalA P j₁ p : ℤ) : WithTop ℤ) := by
    apply le_antisymm
    · exact hT₀eval ▸ tropEval_anti hT₀S
    · rw [tropEval_eq_inf_tropEval1]
      refine Finset.le_inf fun j _ ↦ (tropEval1_isGLB_evalA1 (P j) (S j)).2 ?_
      rintro _ ⟨α, hα, rfl⟩
      exact WithTop.coe_le_coe.mpr (hmin j α hα)
  exact ⟨isSol_of_between_of_tropEval_eq hT₀sol hT₀S le_rfl (hT₀eval.trans hSeval.symm), hSeval⟩

private lemma evalA_le_zero_of_step_le_neg_one {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.succ ≤ P i.castSucc - 1) (α : Fin (m + 1)) :
    evalA1 P α.1 ≤ P 0 := by
  have hlt : ∀ i : Fin m, P i.succ < P i.castSucc := fun i ↦ by have := hstep i; omega
  have hanti := evalA1_strictAnti_of_step_lt hlt
  have h0le : (0 : Fin (m + 1)) ≤ α := Fin.zero_le α
  have h0eq_val : evalA1 P (0 : Fin (m + 1)).1 = P 0 := by
    rw [Fin.val_zero, evalA1_zero]; exact congrArg P (Fin.ext rfl)
  rcases eq_or_lt_of_le h0le with h0eq | h0lt
  · rw [← h0eq, h0eq_val]
  · exact le_trans (hanti h0lt).le h0eq_val.le

private lemma evalA_last_lt_of_step_le_neg_one {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.succ ≤ P i.castSucc - 1) (α : Fin m) :
    evalA1 P m < evalA1 P α.1 := by
  have hlt : ∀ i : Fin m, P i.succ < P i.castSucc := fun i ↦ by have := hstep i; omega
  have hanti := evalA1_strictAnti_of_step_lt hlt
  simpa only [Fin.val_last, Fin.val_castSucc] using hanti (show α.castSucc < Fin.last m from α.2)

private lemma evalA_anti_of_step_le_neg_one {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.succ ≤ P i.castSucc - 1) {a b : Fin (m + 1)} (hab : a ≤ b) :
    evalA1 P b.1 ≤ evalA1 P a.1 := by
  have hlt : ∀ i : Fin m, P i.succ < P i.castSucc := fun i ↦ by have := hstep i; omega
  exact (evalA1_strictAnti_of_step_lt hlt).antitone hab

private lemma evalA_strictAnti_of_step_le_neg_one {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.succ ≤ P i.castSucc - 1) {a b : Fin (m + 1)} (hab : a < b) :
    evalA1 P b.1 < evalA1 P a.1 := by
  have hlt : ∀ i : Fin m, P i.succ < P i.castSucc := fun i ↦ by have := hstep i; omega
  exact evalA1_strictAnti_of_step_lt hlt hab

/-- Simultaneous equation-and-variable swap preserves `SysSatisfiesTwoByTwoIneqs`. -/
private lemma sysSatisfiesTwoByTwoIneqs_swapEqs_swapVars {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hineq : SysSatisfiesTwoByTwoIneqs sys) :
    SysSatisfiesTwoByTwoIneqs (swapEqsSys (swapVarsSys sys)) := by
  simp only [sysSatisfiesTwoByTwoIneqs_def, swapEqsSys_apply, swapVarsSys_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply]
  exact ⟨hineq.2.2.2.1, hineq.2.2.1, hineq.2.1, hineq.1, hineq.2.2.2.2.2, hineq.2.2.2.2.1⟩

private lemma lowPart_swapVarsTuple_eq {k : Fin 2 → ℕ} (S : Fin 2 → Set ℕ) :
    lowPart (k ∘ ![(1 : Fin 2), 0]) (swapVarsTuple S) =
      (fun x : Σ j : Fin 2, Fin (k j) ↦
        (⟨![(1 : Fin 2), 0] x.1,
          Fin.cast (by rcases x with ⟨j, _⟩; fin_cases j <;> rfl) x.2⟩ :
          Σ j : Fin 2, Fin ((k ∘ ![(1 : Fin 2), 0]) j))) '' lowPart k S := by
  ext ⟨j, α⟩
  constructor
  · intro h
    rw [mem_lowPart_iff, swapVarsTuple_apply] at h
    rcases fin_two_cases j with rfl | rfl
    · exact ⟨⟨1, α⟩, mem_lowPart_iff.mpr h, rfl⟩
    · exact ⟨⟨0, α⟩, mem_lowPart_iff.mpr h, rfl⟩
  · rintro ⟨⟨j', α'⟩, h, heq⟩
    rw [mem_lowPart_iff] at h
    rcases fin_two_cases j' with rfl | rfl <;> cases heq
    · exact mem_lowPart_iff.mpr (by simpa [swapVarsTuple_apply] using h)
    · exact mem_lowPart_iff.mpr (by simpa [swapVarsTuple_apply] using h)

private lemma evalA_le_of_mem_activeSlice {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    {S : Fin 2 → Set ℕ} {l j₁ j₂ : Fin 2} {α₁ α₂ : ℕ}
    (h1 : α₁ ∈ activeSlice sys S l j₁) (h2 : α₂ ∈ S j₂) :
    evalA (sys l) j₁ α₁ ≤ evalA (sys l) j₂ α₂ :=
  WithTop.coe_le_coe.mp (h1.2.trans_le (tropEval_le_evalA_of_mem h2))

/-- Any minimal solution whose sole low exponent is `(0, i)` must have `i` active in both equations
under `SysSatisfiesTwoByTwoIneqs` (ruling out type $i)_u$). -/
private lemma active_both_of_lowPart_singleton_u {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    (hineq : SysSatisfiesTwoByTwoIneqs sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) {i : Fin (k 0)}
    (hlow : lowPart k S = {⟨0, i⟩}) :
    i.1 ∈ activeSlice sys S 0 0 ∧ i.1 ∈ activeSlice sys S 1 0 := by
  obtain ⟨h32, _, h34, h35, _, h37b⟩ := hineq
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  obtain ⟨qu, ⟨hquk, hquS⟩, hqu_uniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS 0
  obtain ⟨qv, ⟨hqvk, hqvS⟩, hqv_uniq⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hS 1
  have hiS : i.1 ∈ S 0 := by
    have : (⟨0, i⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S := by rw [hlow]; rfl
    exact this
  have hS0 : S 0 = {i.1, qu} := by
    ext α
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hα
      by_cases hαk : k 0 ≤ α
      · exact Or.inr (hqu_uniq α ⟨hαk, hα⟩)
      · have hm : (⟨0, ⟨α, lt_of_not_ge hαk⟩⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S := hα
        rw [hlow, Set.mem_singleton_iff] at hm
        exact Or.inl (congrArg (fun x : Σ j : Fin 2, Fin (k j) ↦ x.2.1) hm)
    · rintro (rfl | rfl); exacts [hiS, hquS]
  have hS1 : S 1 = {qv} := by
    ext α
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hα
      by_cases hαk : k 1 ≤ α
      · exact hqv_uniq α ⟨hαk, hα⟩
      · have hm : (⟨1, ⟨α, lt_of_not_ge hαk⟩⟩ : Σ j : Fin 2, Fin (k j)) ∈ lowPart k S := hα
        rw [hlow, Set.mem_singleton_iff] at hm
        exact absurd (show (1 : Fin 2) = 0 from congrArg Sigma.fst hm) (by decide)
    · rintro rfl; exact hqvS
  have hboth_high : ∀ l : Fin 2, i.1 ∉ activeSlice sys S l 0 →
      qu ∈ activeSlice sys S l 0 ∧ qv ∈ activeSlice sys S l 1 := fun l hni ↦ by
    obtain ⟨j₁, j₂, α₁, α₂, hne, h1, h2⟩ := minSol_exists_two_active_monomials hreg hS l
    have hmem : ∀ j α, α ∈ activeSlice sys S l j → (j, α) = (0, qu) ∨ (j, α) = (1, qv) := by
      intro j α hα
      rcases fin_two_cases j with rfl | rfl
      · have hα0 : α ∈ S 0 := hα.1
        rw [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hα0
        rcases hα0 with rfl | rfl
        · exact (hni hα).elim
        · exact Or.inl rfl
      · have hα1 : α ∈ S 1 := hα.1
        rw [hS1, Set.mem_singleton_iff] at hα1
        exact Or.inr (by rw [hα1])
    refine ⟨?_, ?_⟩
    · rcases hmem j₁ α₁ h1 with h1' | h1' <;> rcases hmem j₂ α₂ h2 with h2' | h2'
      · cases h1'; exact h1
      · cases h1'; exact h1
      · cases h2'; exact h2
      · exact (hne (h1'.trans h2'.symm)).elim
    · rcases hmem j₁ α₁ h1 with h1' | h1' <;> rcases hmem j₂ α₂ h2 with h2' | h2'
      · exact (hne (h1'.trans h2'.symm)).elim
      · cases h2'; exact h2
      · cases h1'; exact h1
      · cases h1'; exact h1
  constructor
  · by_contra hni0
    have hqu0 := (hboth_high 0 hni0).1
    have hle := evalA_le_of_mem_activeSlice hqu0 hiS
    simp only [evalA_eq_evalA1] at hle
    rw [evalA1_eq_add_of_step_ge h32 qu, evalA1_eq_add_of_step_ge h32 i.1] at hle
    omega
  · by_contra hni1
    have hqv1 := (hboth_high 1 hni1).2
    have hle := evalA_le_of_mem_activeSlice hqv1 hiS
    simp only [evalA_eq_evalA1] at hle
    rw [evalA1_eq_add_of_step_ge h35 qv] at hle
    have hi_le : evalA1 (sys 1 0) i.1 ≤ sys 1 0 0 :=
      evalA_le_zero_of_step_le_neg_one h34 i.castSucc
    omega

/-- Under `SysSatisfiesTwoByTwoIneqs`, a regular generic $2 \times 2$ system has no minimal
solutions of type $i)_u$. -/
theorem not_isTypeU_of_twoByTwoIneqs {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    (hineq : SysSatisfiesTwoByTwoIneqs sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) (i : Fin (k 0)) :
    ¬ IsTypeU sys S i := by
  intro hU
  obtain ⟨hlow, hxor⟩ := (isTypeU_def sys S i).mp hU
  obtain ⟨h0, h1⟩ := active_both_of_lowPart_singleton_u hreg hgen hineq hS hlow
  exact hxor.mp h0 h1

/-- Under `SysSatisfiesTwoByTwoIneqs`, a regular generic $2 \times 2$ system has no minimal
solutions of type $i)_v$. -/
theorem not_isTypeV_of_twoByTwoIneqs {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    (hineq : SysSatisfiesTwoByTwoIneqs sys)
    {S : Fin 2 → Set ℕ} (hS : S ∈ sysMinSolSet sys) (p : Fin (k 1)) :
    ¬ IsTypeV sys S p := by
  intro hV
  obtain ⟨hlow, hxor⟩ := (isTypeV_def sys S p).mp hV
  let sys' := swapEqsSys (swapVarsSys sys)
  have hreg' : SysIsRegular sys' :=
    (sysIsRegular_swapEqsSys _).mpr ((sysIsRegular_swapVarsSys sys).mpr hreg)
  have hgen' : SysIsGeneric sys' :=
    (sysIsGeneric_swapEqsSys _).mpr ((sysIsGeneric_swapVarsSys sys).mpr hgen)
  have hS' : swapVarsTuple S ∈ sysMinSolSet sys' := by
    rw [sysMinSolSet_swapEqsSys, mem_sysMinSolSet_swapVarsSys]; exact hS
  have hU' : IsTypeU sys' (swapVarsTuple S) p := by
    refine (isTypeU_def sys' (swapVarsTuple S) p).mpr ⟨?_, ?_⟩
    · rw [lowPart_swapVarsTuple_eq, hlow, Set.image_singleton]; rfl
    · simp only [sys', activeSlice_swapEqsSys, activeSlice_swapVarsSys, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨fun h1 h0 ↦ hxor.mp h0 h1, fun h0 ↦ by_contra fun h1 ↦ h0 (hxor.mpr h1)⟩
  exact not_isTypeU_of_twoByTwoIneqs hreg' hgen'
    (sysSatisfiesTwoByTwoIneqs_swapEqs_swapVars hineq) hS' p hU'

/-- Existence of a minimal solution of type $i)_{uv}$ for every $(i, p)$ under
`SysSatisfiesTwoByTwoIneqs`. -/
private lemma exists_minSol_isTypeUV {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    (hineq : SysSatisfiesTwoByTwoIneqs sys) (i : Fin (k 0)) (p : Fin (k 1)) :
    ∃ S ∈ sysMinSolSet sys, IsTypeUV sys S i p := by
  obtain ⟨h32, h33, h34, h35, h37a, h37b⟩ := hineq
  have hqu_lt : evalA1 (sys 1 0) (k 0) < evalA1 (sys 1 0) i.1 :=
    evalA_last_lt_of_step_le_neg_one h34 i
  have hqv_lt : evalA1 (sys 0 1) (k 1) < evalA1 (sys 0 1) p.1 :=
    evalA_last_lt_of_step_le_neg_one h33 p
  let qu : ℕ := k 0 + (evalA1 (sys 1 0) i.1 - evalA1 (sys 1 0) (k 0)).toNat
  let qv : ℕ := k 1 + (evalA1 (sys 0 1) p.1 - evalA1 (sys 0 1) (k 1)).toNat
  have hquk : k 0 ≤ qu := Nat.le_add_right _ _
  have hqvk : k 1 ≤ qv := Nat.le_add_right _ _
  have hqu_eq : evalA (sys 1) 0 qu = evalA (sys 1) 0 i.1 := by
    rw [evalA_eq_add_sub_of_ge (sys 1) 0 hquk, evalA_eq_evalA1, evalA_eq_evalA1]
    have hnn : 0 ≤ evalA1 (sys 1 0) i.1 - evalA1 (sys 1 0) (k 0) := by omega
    have hto := Int.toNat_of_nonneg hnn
    dsimp only [qu]; omega
  have hqv_eq : evalA (sys 0) 1 qv = evalA (sys 0) 1 p.1 := by
    rw [evalA_eq_add_sub_of_ge (sys 0) 1 hqvk, evalA_eq_evalA1, evalA_eq_evalA1]
    have hnn : 0 ≤ evalA1 (sys 0 1) p.1 - evalA1 (sys 0 1) (k 1) := by omega
    have hto := Int.toNat_of_nonneg hnn
    dsimp only [qv]; omega
  let S : Fin 2 → Set ℕ := ![{i.1, qu}, {p.1, qv}]
  have hS0 : S 0 = {i.1, qu} := rfl
  have hS1 : S 1 = {p.1, qv} := rfl
  have hp_le0 : evalA (sys 0) 1 p.1 ≤ sys 0 1 0 :=
    evalA_le_zero_of_step_le_neg_one h33 p.castSucc
  have hi_le1 : evalA (sys 1) 0 i.1 ≤ sys 1 0 0 :=
    evalA_le_zero_of_step_le_neg_one h34 i.castSucc
  have hSsol0 : IsSol (sys 0) S := by
    refine (isSol_of_min_pair (P := sys 0) (S := S) (j₁ := 1) (j₂ := 1) (p := p.1) (q := qv)
      (by simp [hS1]) (by simp [hS1]) (Or.inr (by omega)) hqv_eq.symm (fun _ ↦ p.2)
      fun j α hα ↦ ?_).1
    rcases fin_two_cases j with rfl | rfl
    · rw [evalA_eq_evalA1, evalA_eq_evalA1, evalA1_eq_add_of_step_ge h32 α]
      rw [evalA_eq_evalA1] at hp_le0
      omega
    · rw [hS1, Set.mem_insert_iff, Set.mem_singleton_iff] at hα
      rcases hα with rfl | rfl
      · exact le_rfl
      · exact hqv_eq.symm.le
  have hSsol1 : IsSol (sys 1) S := by
    refine (isSol_of_min_pair (P := sys 1) (S := S) (j₁ := 0) (j₂ := 0) (p := i.1) (q := qu)
      (by simp [hS0]) (by simp [hS0]) (Or.inr (by omega)) hqu_eq.symm (fun _ ↦ i.2)
      fun j α hα ↦ ?_).1
    rcases fin_two_cases j with rfl | rfl
    · rw [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hα
      rcases hα with rfl | rfl
      · exact le_rfl
      · exact hqu_eq.symm.le
    · rw [evalA_eq_evalA1, evalA_eq_evalA1, evalA1_eq_add_of_step_ge h35 α]
      rw [evalA_eq_evalA1] at hi_le1
      omega
  have hSsol : IsSysSol sys S := fun l ↦ by
    rcases fin_two_cases l with rfl | rfl; exacts [hSsol0, hSsol1]
  have hSne : S ≠ ⊥ := fun hbot ↦ by
    have : i.1 ∈ S 0 := by simp [hS0]
    rw [hbot] at this; exact this
  have hSfin : ∀ j : Fin 2, (S j).Finite := fun j ↦ by
    rcases fin_two_cases j with rfl | rfl
    · rw [hS0]; exact Set.toFinite _
    · rw [hS1]; exact Set.toFinite _
  obtain ⟨T, hTS, hTmin⟩ := exists_minimal_le_of_finite
    (P := fun X ↦ X ∈ sysSolSet sys ∧ X ≠ ⊥) ⟨hSsol, hSne⟩ hSfin
  have hTmem : T ∈ sysMinSolSet sys := hTmin
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  obtain ⟨q₀, ⟨hq₀k, hq₀T⟩, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hTmem 0
  obtain ⟨q₁, ⟨hq₁k, hq₁T⟩, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hTmem 1
  have hq₀_eq : q₀ = qu := by
    have hq₀S : q₀ ∈ S 0 := hTS 0 hq₀T
    rw [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hq₀S
    rcases hq₀S with h | h
    · omega
    · exact h
  have hq₁_eq : q₁ = qv := by
    have hq₁S : q₁ ∈ S 1 := hTS 1 hq₁T
    rw [hS1, Set.mem_insert_iff, Set.mem_singleton_iff] at hq₁S
    rcases hq₁S with h | h
    · omega
    · exact h
  subst hq₀_eq; subst hq₁_eq
  have hlowS : lowPart k S = {⟨0, i⟩, ⟨1, p⟩} := by
    ext ⟨j, α⟩
    simp only [mem_lowPart_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases fin_two_cases j with rfl | rfl
    · rw [hS0, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and,
        show (0 : Fin 2) ≠ 1 by decide, false_and, or_false]
      constructor
      · rintro (h | h)
        · exact Fin.ext h
        · omega
      · intro h; left; exact congrArg Fin.val h
    · rw [hS1, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and,
        show (1 : Fin 2) ≠ 0 by decide, false_and, false_or]
      constructor
      · rintro (h | h)
        · exact Fin.ext h
        · omega
      · intro h; left; exact congrArg Fin.val h
  have hlowT_sub : lowPart k T ⊆ {⟨0, i⟩, ⟨1, p⟩} := fun x hx ↦ hlowS ▸ hTS x.1 hx
  have hpos := minSol_twoByTwo_card_low_pos hreg hgen hTmem
  have hlowT_eq : lowPart k T = {⟨0, i⟩, ⟨1, p⟩} := by
    by_contra hne
    have hsubF : lowFinset k T ⊆ ({⟨0, i⟩, ⟨1, p⟩} : Finset (Σ j : Fin 2, Fin (k j))) := by
      intro x hx
      have := hlowT_sub (mem_lowFinset_iff.mp hx)
      simpa using this
    have hcard_lt : (lowFinset k T).card < 2 := by
      have hpair_ne : (⟨0, i⟩ : Σ j : Fin 2, Fin (k j)) ≠ ⟨1, p⟩ := fun h ↦
        absurd (show (0 : Fin 2) = 1 from congrArg Sigma.fst h) (by decide)
      have hpair_card : ({⟨0, i⟩, ⟨1, p⟩} : Finset (Σ j : Fin 2, Fin (k j))).card = 2 :=
        Finset.card_pair hpair_ne
      have hle2 : (lowFinset k T).card ≤ 2 :=
        le_trans (Finset.card_le_card hsubF) hpair_card.le
      refine lt_of_le_of_ne hle2 fun h2 ↦ hne ?_
      have heqF := Finset.eq_of_subset_of_card_le hsubF (by omega)
      rw [← coe_lowFinset, heqF, Finset.coe_pair]
    obtain ⟨x, hxF⟩ := Finset.card_eq_one.mp (show (lowFinset k T).card = 1 by omega)
    have hx_low : lowPart k T = {x} := by rw [← coe_lowFinset, hxF, Finset.coe_singleton]
    have hx_mem : x ∈ ({⟨0, i⟩, ⟨1, p⟩} : Set (Σ j : Fin 2, Fin (k j))) :=
      hlowT_sub (by rw [hx_low]; rfl)
    rcases hx_mem with rfl | rfl
    · have hi0 := (active_both_of_lowPart_singleton_u hreg hgen
        ⟨h32, h33, h34, h35, h37a, h37b⟩ hTmem hx_low).1
      have hle := evalA_le_of_mem_activeSlice hi0 hq₁T
      rw [hqv_eq, evalA_eq_evalA1, evalA1_eq_add_of_step_ge h32 i.1] at hle
      omega
    · let sys' := swapEqsSys (swapVarsSys sys)
      have hreg' : SysIsRegular sys' :=
        (sysIsRegular_swapEqsSys _).mpr ((sysIsRegular_swapVarsSys sys).mpr hreg)
      have hgen' : SysIsGeneric sys' :=
        (sysIsGeneric_swapEqsSys _).mpr ((sysIsGeneric_swapVarsSys sys).mpr hgen)
      have hT' : swapVarsTuple T ∈ sysMinSolSet sys' := by
        rw [sysMinSolSet_swapEqsSys, mem_sysMinSolSet_swapVarsSys]; exact hTmem
      have hlow' : lowPart (k ∘ ![(1 : Fin 2), 0]) (swapVarsTuple T) = {⟨0, p⟩} := by
        rw [lowPart_swapVarsTuple_eq, hx_low, Set.image_singleton]; rfl
      have hp0' := (active_both_of_lowPart_singleton_u hreg' hgen'
        (sysSatisfiesTwoByTwoIneqs_swapEqs_swapVars ⟨h32, h33, h34, h35, h37a, h37b⟩)
        hT' hlow').1
      simp only [sys', activeSlice_swapEqsSys, activeSlice_swapVarsSys,
        Matrix.cons_val_zero] at hp0'
      have hle := evalA_le_of_mem_activeSlice hp0' hq₀T
      rw [hqu_eq, evalA_eq_evalA1, evalA1_eq_add_of_step_ge h35 p.1] at hle
      omega
  exact ⟨T, hTmem, (isTypeUV_def sys T i p).mpr hlowT_eq⟩

/-- Existence of a minimal solution of type $i)_{uu}$ for every $0 \le i \le i_0 < k_0$ under
`SysSatisfiesTwoByTwoIneqs`. -/
private lemma exists_minSol_isTypeUU {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    (hineq : SysSatisfiesTwoByTwoIneqs sys) {i i₀ : Fin (k 0)} (hii₀ : i ≤ i₀) :
    ∃ S ∈ sysMinSolSet sys, IsTypeUU sys S i i₀ := by
  obtain ⟨h32, h33, h34, h35, h37a, h37b⟩ := hineq
  have hqv_lt : evalA1 (sys 0 1) (k 1) < evalA1 (sys 0 0) i.1 := by
    have h1 : evalA1 (sys 0 1) (k 1) ≤ sys 0 1 0 :=
      evalA_le_zero_of_step_le_neg_one h33 (Fin.last (k 1))
    rw [evalA1_eq_add_of_step_ge h32 i.1]
    omega
  have hqu_lt : evalA1 (sys 1 0) (k 0) < evalA1 (sys 1 0) i₀.1 :=
    evalA_last_lt_of_step_le_neg_one h34 i₀
  let qv : ℕ := k 1 + (evalA1 (sys 0 0) i.1 - evalA1 (sys 0 1) (k 1)).toNat
  let qu : ℕ := k 0 + (evalA1 (sys 1 0) i₀.1 - evalA1 (sys 1 0) (k 0)).toNat
  have hqvk : k 1 ≤ qv := Nat.le_add_right _ _
  have hquk : k 0 ≤ qu := Nat.le_add_right _ _
  have hqv_eq : evalA (sys 0) 1 qv = evalA (sys 0) 0 i.1 := by
    rw [evalA_eq_add_sub_of_ge (sys 0) 1 hqvk, evalA_eq_evalA1, evalA_eq_evalA1]
    have hnn : 0 ≤ evalA1 (sys 0 0) i.1 - evalA1 (sys 0 1) (k 1) := by omega
    have hto := Int.toNat_of_nonneg hnn
    dsimp only [qv]; omega
  have hqu_eq : evalA (sys 1) 0 qu = evalA (sys 1) 0 i₀.1 := by
    rw [evalA_eq_add_sub_of_ge (sys 1) 0 hquk, evalA_eq_evalA1, evalA_eq_evalA1]
    have hnn : 0 ≤ evalA1 (sys 1 0) i₀.1 - evalA1 (sys 1 0) (k 0) := by omega
    have hto := Int.toNat_of_nonneg hnn
    dsimp only [qu]; omega
  let S : Fin 2 → Set ℕ := ![{i.1, i₀.1, qu}, {qv}]
  have hS0 : S 0 = {i.1, i₀.1, qu} := rfl
  have hS1 : S 1 = {qv} := rfl
  have hSsol0 : IsSol (sys 0) S ∧ tropEval (sys 0) S = ((evalA (sys 0) 0 i.1 : ℤ) : WithTop ℤ) := by
    refine isSol_of_min_pair (P := sys 0) (S := S) (j₁ := 0) (j₂ := 1) (p := i.1) (q := qv)
      (by simp [hS0]) (by simp [hS1]) (Or.inl (by decide)) hqv_eq.symm
      (fun h ↦ absurd h (by decide)) fun j α hα ↦ ?_
    rcases fin_two_cases j with rfl | rfl
    · rw [hS0, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hα
      rw [evalA_eq_evalA1, evalA_eq_evalA1, evalA1_eq_add_of_step_ge h32 i.1,
        evalA1_eq_add_of_step_ge h32 α]
      rcases hα with rfl | rfl | rfl
      · exact le_rfl
      · have : i.1 ≤ i₀.1 := hii₀; omega
      · omega
    · rw [hS1, Set.mem_singleton_iff] at hα
      subst hα; exact hqv_eq.symm.le
  have hSsol1 : IsSol (sys 1) S ∧
      tropEval (sys 1) S = ((evalA (sys 1) 0 i₀.1 : ℤ) : WithTop ℤ) := by
    refine isSol_of_min_pair (P := sys 1) (S := S) (j₁ := 0) (j₂ := 0) (p := i₀.1) (q := qu)
      (by simp [hS0]) (by simp [hS0]) (Or.inr (by omega)) hqu_eq.symm (fun _ ↦ i₀.2)
      fun j α hα ↦ ?_
    rcases fin_two_cases j with rfl | rfl
    · rw [hS0, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hα
      rcases hα with rfl | rfl | rfl
      · rw [evalA_eq_evalA1, evalA_eq_evalA1]
        simpa only [Fin.val_castSucc] using
          evalA_anti_of_step_le_neg_one h34 (show i.castSucc ≤ i₀.castSucc from hii₀)
      · exact le_rfl
      · exact hqu_eq.symm.le
    · rw [hS1, Set.mem_singleton_iff] at hα
      subst hα
      have hi₀_le : evalA1 (sys 1 0) i₀.1 ≤ sys 1 0 0 := by
        simpa only [Fin.val_castSucc] using evalA_le_zero_of_step_le_neg_one h34 i₀.castSucc
      rw [evalA_eq_evalA1, evalA_eq_evalA1, evalA1_eq_add_of_step_ge h35 qv]
      omega
  have hSsol : IsSysSol sys S := fun l ↦ by
    rcases fin_two_cases l with rfl | rfl; exacts [hSsol0.1, hSsol1.1]
  have hSne : S ≠ ⊥ := fun hbot ↦ by
    have : qv ∈ S 1 := by simp [hS1]
    rw [hbot] at this; exact this
  have hSfin : ∀ j : Fin 2, (S j).Finite := fun j ↦ by
    rcases fin_two_cases j with rfl | rfl
    · rw [hS0]; exact Set.toFinite _
    · rw [hS1]; exact Set.toFinite _
  obtain ⟨T, hTS, hTmin⟩ := exists_minimal_le_of_finite
    (P := fun X ↦ X ∈ sysSolSet sys ∧ X ≠ ⊥) ⟨hSsol, hSne⟩ hSfin
  have hTmem : T ∈ sysMinSolSet sys := hTmin
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  obtain ⟨q₀, ⟨hq₀k, hq₀T⟩, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hTmem 0
  obtain ⟨q₁, ⟨hq₁k, hq₁T⟩, _⟩ := minSol_existsUnique_high_of_stronglyGeneric hreg hsg hTmem 1
  have hq₀_eq : q₀ = qu := by
    have hq₀S : q₀ ∈ S 0 := hTS 0 hq₀T
    rw [hS0, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq₀S
    rcases hq₀S with h | h | h
    · omega
    · omega
    · exact h
  have hq₁_eq : q₁ = qv := by
    have hq₁S : q₁ ∈ S 1 := hTS 1 hq₁T
    rw [hS1, Set.mem_singleton_iff] at hq₁S
    exact hq₁S
  subst hq₀_eq; subst hq₁_eq
  have hlowS : lowPart k S = {⟨0, i⟩, ⟨0, i₀⟩} := by
    ext ⟨j, α⟩
    simp only [mem_lowPart_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases fin_two_cases j with rfl | rfl
    · rw [hS0, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
        · omega
      · rintro (h | h)
        · exact Or.inl (congrArg Fin.val h)
        · exact Or.inr (Or.inl (congrArg Fin.val h))
    · rw [hS1, Set.mem_singleton_iff]
      simp only [Sigma.mk.inj_iff, show (1 : Fin 2) ≠ 0 by decide, false_and, or_self, iff_false]
      intro h; omega
  have hlowT_sub : lowPart k T ⊆ {⟨0, i⟩, ⟨0, i₀⟩} := fun x hx ↦ hlowS ▸ hTS x.1 hx
  have hpos := minSol_twoByTwo_card_low_pos hreg hgen hTmem
  refine ⟨T, hTmem, (isTypeUU_def sys T i i₀).mpr ⟨hii₀, ?_⟩⟩
  by_cases hlt : i < i₀
  · simp only [hlt, ite_true]
    by_contra hne
    have hsubF : lowFinset k T ⊆ ({⟨0, i⟩, ⟨0, i₀⟩} : Finset (Σ j : Fin 2, Fin (k j))) := by
      intro x hx
      have := hlowT_sub (mem_lowFinset_iff.mp hx)
      simpa using this
    have hcard_lt : (lowFinset k T).card < 2 := by
      have hpair_card : ({⟨0, i⟩, ⟨0, i₀⟩} : Finset (Σ j : Fin 2, Fin (k j))).card = 2 :=
        Finset.card_pair (fun h ↦ hlt.ne (eq_of_heq (Sigma.mk.inj h).2))
      have hle2 : (lowFinset k T).card ≤ 2 :=
        le_trans (Finset.card_le_card hsubF) hpair_card.le
      refine lt_of_le_of_ne hle2 fun h2 ↦ hne ?_
      have heqF := Finset.eq_of_subset_of_card_le hsubF (by omega)
      rw [← coe_lowFinset, heqF, Finset.coe_pair]
    obtain ⟨x, hxF⟩ := Finset.card_eq_one.mp (show (lowFinset k T).card = 1 by omega)
    have hx_low : lowPart k T = {x} := by rw [← coe_lowFinset, hxF, Finset.coe_singleton]
    have hx_mem : x ∈ ({⟨0, i⟩, ⟨0, i₀⟩} : Set (Σ j : Fin 2, Fin (k j))) :=
      hlowT_sub (by rw [hx_low]; rfl)
    rcases hx_mem with rfl | rfl
    · have hi1 := (active_both_of_lowPart_singleton_u hreg hgen
        ⟨h32, h33, h34, h35, h37a, h37b⟩ hTmem hx_low).2
      have hle := evalA_le_of_mem_activeSlice hi1 hq₀T
      rw [hqu_eq] at hle
      have hstrict : evalA1 (sys 1 0) i₀.1 < evalA1 (sys 1 0) i.1 := by
        simpa only [Fin.val_castSucc] using
          evalA_strictAnti_of_step_le_neg_one h34 (show i.castSucc < i₀.castSucc from hlt)
      simp only [evalA_eq_evalA1] at hle
      omega
    · have hi₀0 := (active_both_of_lowPart_singleton_u hreg hgen
        ⟨h32, h33, h34, h35, h37a, h37b⟩ hTmem hx_low).1
      have hle := evalA_le_of_mem_activeSlice hi₀0 hq₁T
      rw [hqv_eq, evalA_eq_evalA1, evalA_eq_evalA1, evalA1_eq_add_of_step_ge h32 i₀.1,
        evalA1_eq_add_of_step_ge h32 i.1] at hle
      have : i.1 < i₀.1 := hlt
      omega
  · simp only [hlt, ite_false]
    have hieq : i = i₀ := le_antisymm hii₀ (le_of_not_gt hlt)
    subst hieq
    have hlowT_eq : lowPart k T = {⟨0, i⟩} := by
      have hsubF : lowFinset k T ⊆ ({⟨0, i⟩} : Finset (Σ j : Fin 2, Fin (k j))) := by
        intro x hx
        have := hlowT_sub (mem_lowFinset_iff.mp hx)
        simpa using this
      have heqF := Finset.eq_of_subset_of_card_le hsubF (by simpa using hpos)
      rw [← coe_lowFinset, heqF, Finset.coe_singleton]
    have hboth := active_both_of_lowPart_singleton_u hreg hgen
      ⟨h32, h33, h34, h35, h37a, h37b⟩ hTmem hlowT_eq
    exact ⟨hlowT_eq, hboth⟩

/-- Existence of a minimal solution of type $i)_{vv}$ for every $0 \le p \le p_0 < k_1$ under
`SysSatisfiesTwoByTwoIneqs`, derived by equation-and-variable symmetry from
`exists_minSol_isTypeUU`. -/
private lemma exists_minSol_isTypeVV {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    (hineq : SysSatisfiesTwoByTwoIneqs sys) {p p₀ : Fin (k 1)} (hpp₀ : p ≤ p₀) :
    ∃ S ∈ sysMinSolSet sys, IsTypeVV sys S p p₀ := by
  let sys' := swapEqsSys (swapVarsSys sys)
  have hreg' : SysIsRegular sys' :=
    (sysIsRegular_swapEqsSys _).mpr ((sysIsRegular_swapVarsSys sys).mpr hreg)
  have hgen' : SysIsGeneric sys' :=
    (sysIsGeneric_swapEqsSys _).mpr ((sysIsGeneric_swapVarsSys sys).mpr hgen)
  obtain ⟨S', hS', hUU⟩ := exists_minSol_isTypeUU hreg' hgen'
    (sysSatisfiesTwoByTwoIneqs_swapEqs_swapVars hineq) hpp₀
  refine ⟨swapVarsTuple S', ?_, ?_⟩
  · rw [← mem_sysMinSolSet_swapVarsSys, swapVarsTuple_swapVarsTuple]
    rwa [sysMinSolSet_swapEqsSys] at hS'
  · obtain ⟨_, hbody⟩ := (isTypeUU_def sys' S' p p₀).mp hUU
    refine (isTypeVV_def sys (swapVarsTuple S') p p₀).mpr ⟨hpp₀, ?_⟩
    have hlow_eq : lowPart k (swapVarsTuple S') =
        (fun x : Σ j : Fin 2, Fin ((k ∘ ![(1 : Fin 2), 0]) j) ↦
          (⟨![(1 : Fin 2), 0] x.1,
            Fin.cast (by rcases x with ⟨j, _⟩; fin_cases j <;> rfl) x.2⟩ :
            Σ j : Fin 2, Fin (k j))) '' lowPart (k ∘ ![(1 : Fin 2), 0]) S' := by
      ext ⟨j, α⟩
      constructor
      · intro h
        rw [mem_lowPart_iff, swapVarsTuple_apply] at h
        rcases fin_two_cases j with rfl | rfl
        · exact ⟨⟨1, α⟩, mem_lowPart_iff.mpr h, rfl⟩
        · exact ⟨⟨0, α⟩, mem_lowPart_iff.mpr h, rfl⟩
      · rintro ⟨⟨j', α'⟩, h, heq⟩
        rw [mem_lowPart_iff] at h
        rcases fin_two_cases j' with rfl | rfl <;> cases heq
        · exact mem_lowPart_iff.mpr (by rw [swapVarsTuple_apply]; exact h)
        · exact mem_lowPart_iff.mpr (by rw [swapVarsTuple_apply]; exact h)
    split_ifs with hlt <;> split_ifs at hbody with hlt'
    · rw [hlow_eq, hbody, Set.image_pair]; rfl
    · exact (hlt' hlt).elim
    · exact (hlt hlt').elim
    · refine ⟨by rw [hlow_eq, hbody.1, Set.image_singleton]; rfl, ?_, ?_⟩
      · have h1 := hbody.2.2
        have hS'' : swapVarsTuple (swapVarsTuple S') = S' := swapVarsTuple_swapVarsTuple S'
        rw [← hS''] at h1
        simpa only [sys', activeSlice_swapEqsSys, activeSlice_swapVarsSys,
          Matrix.cons_val_zero, Matrix.cons_val_one] using h1
      · have h0 := hbody.2.1
        have hS'' : swapVarsTuple (swapVarsTuple S') = S' := swapVarsTuple_swapVarsTuple S'
        rw [← hS''] at h0
        simpa only [sys', activeSlice_swapEqsSys, activeSlice_swapVarsSys,
          Matrix.cons_val_zero, Matrix.cons_val_one] using h0

/-- Theorem 4.10: every regular generic $2 \times 2$ TLDE system satisfying
`SysSatisfiesTwoByTwoIneqs` realizes every configuration of types $i)_{uv}$, $i)_{uu}$
($0 \le i \le i_0 < k_0$), and $i)_{vv}$ ($0 \le p \le p_0 < k_1$) as a minimal solution, and has
no minimal solutions of types $i)_u$ or $i)_v$. -/
theorem twoByTwo_construction {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    (hineq : SysSatisfiesTwoByTwoIneqs sys) :
    (∀ (i : Fin (k 0)) (p : Fin (k 1)), ∃ S ∈ sysMinSolSet sys, IsTypeUV sys S i p) ∧
    (∀ (i i₀ : Fin (k 0)), i ≤ i₀ → ∃ S ∈ sysMinSolSet sys, IsTypeUU sys S i i₀) ∧
    (∀ (p p₀ : Fin (k 1)), p ≤ p₀ → ∃ S ∈ sysMinSolSet sys, IsTypeVV sys S p p₀) ∧
    (∀ S ∈ sysMinSolSet sys, (∀ i : Fin (k 0), ¬ IsTypeU sys S i) ∧
      ∀ p : Fin (k 1), ¬ IsTypeV sys S p) :=
  ⟨fun i p ↦ exists_minSol_isTypeUV hreg hgen hineq i p,
   fun _ _ hii₀ ↦ exists_minSol_isTypeUU hreg hgen hineq hii₀,
   fun _ _ hpp₀ ↦ exists_minSol_isTypeVV hreg hgen hineq hpp₀,
   fun _ hS ↦ ⟨not_isTypeU_of_twoByTwoIneqs hreg hgen hineq hS,
     not_isTypeV_of_twoByTwoIneqs hreg hgen hineq hS⟩⟩

/-- Exact minimal-solution count for Theorem 4.10: every regular generic
$2 \times 2$ TLDE system satisfying `SysSatisfiesTwoByTwoIneqs` has exactly
$(k_0 + k_1)(k_0 + k_1 + 1) / 2$ minimal solutions. -/
theorem ncard_sysMinSolSet_eq_of_twoByTwoIneqs {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys)
    (hineq : SysSatisfiesTwoByTwoIneqs sys) :
    (sysMinSolSet sys).ncard = (k 0 + k 1) * (k 0 + k 1 + 1) / 2 := by
  classical
  apply le_antisymm (ncard_sysMinSolSet_twoByTwo_le hreg hgen)
  let U := Σ j : Fin 2, Fin (k j)
  have hcardU : Fintype.card U = k 0 + k 1 := by
    simp [U, Fintype.card_sigma, Fin.sum_univ_two]
  let All : Finset (Finset U) :=
    (Finset.univ : Finset U).powersetCard 1 ∪ (Finset.univ : Finset U).powersetCard 2
  have hAll_card : All.card = (k 0 + k 1) * (k 0 + k 1 + 1) / 2 := by
    have hdisj : Disjoint ((Finset.univ : Finset U).powersetCard 1)
        ((Finset.univ : Finset U).powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro F h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, hcardU, Nat.choose_one_right, Nat.choose_two_right]
    have hmul : (k 0 + k 1) * (k 0 + k 1 + 1) =
        2 * (k 0 + k 1) + (k 0 + k 1) * (k 0 + k 1 - 1) := by
      cases h : k 0 + k 1 with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_add_div (by decide : 0 < 2)]
  have hsg := sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen
  have hfin : (sysMinSolSet sys).Finite :=
    isHolonomic_of_sysIsRegular_of_sysIsStronglyGeneric hreg hsg
  have hinj : Set.InjOn (lowFinset k) (sysMinSolSet sys) := fun S hS S' hS' h ↦
    minSol_eq_of_lowPart_eq hreg hsg hS hS' (lowFinset_eq_iff_lowPart_eq.mp h)
  obtain ⟨hUV, hUU, hVV, -⟩ := twoByTwo_construction hreg hgen hineq
  have hAll_sub : (All : Set (Finset U)) ⊆ lowFinset k '' sysMinSolSet sys := by
    intro F hF
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard] at hF
    rcases hF with ⟨_, h1⟩ | ⟨_, h2⟩
    · obtain ⟨⟨j, α⟩, rfl⟩ := Finset.card_eq_one.mp h1
      rcases fin_two_cases j with rfl | rfl
      · obtain ⟨S, hS, hT⟩ := hUU α α le_rfl
        have hlow : lowPart k S = {⟨0, α⟩} := by
          have h := ((isTypeUU_def sys S α α).mp hT).2
          simp only [lt_irrefl, ite_false] at h
          exact h.1
        refine ⟨S, hS, ?_⟩
        rw [← Finset.coe_inj, coe_lowFinset, hlow, Finset.coe_singleton]
      · obtain ⟨S, hS, hT⟩ := hVV α α le_rfl
        have hlow : lowPart k S = {⟨1, α⟩} := by
          have h := ((isTypeVV_def sys S α α).mp hT).2
          simp only [lt_irrefl, ite_false] at h
          exact h.1
        refine ⟨S, hS, ?_⟩
        rw [← Finset.coe_inj, coe_lowFinset, hlow, Finset.coe_singleton]
    · obtain ⟨⟨j₁, α₁⟩, ⟨j₂, α₂⟩, hne, rfl⟩ := Finset.card_eq_two.mp h2
      rcases fin_two_cases j₁ with rfl | rfl <;> rcases fin_two_cases j₂ with rfl | rfl
      · have hαne : α₁ ≠ α₂ := fun h ↦ hne (by rw [h])
        rcases lt_or_gt_of_ne hαne with hlt | hgt
        · obtain ⟨S, hS, hT⟩ := hUU α₁ α₂ hlt.le
          have hlow : lowPart k S = {⟨0, α₁⟩, ⟨0, α₂⟩} := by
            simpa [hlt] using ((isTypeUU_def sys S α₁ α₂).mp hT).2
          exact ⟨S, hS, by rw [← Finset.coe_inj, coe_lowFinset, hlow, Finset.coe_pair]⟩
        · obtain ⟨S, hS, hT⟩ := hUU α₂ α₁ hgt.le
          have hlow : lowPart k S = {⟨0, α₂⟩, ⟨0, α₁⟩} := by
            simpa [hgt] using ((isTypeUU_def sys S α₂ α₁).mp hT).2
          exact ⟨S, hS, by
            rw [← Finset.coe_inj, coe_lowFinset, hlow, Finset.coe_pair, Set.pair_comm]⟩
      · obtain ⟨S, hS, hT⟩ := hUV α₁ α₂
        exact ⟨S, hS, by rw [← Finset.coe_inj, coe_lowFinset,
          (isTypeUV_def sys S α₁ α₂).mp hT, Finset.coe_pair]⟩
      · obtain ⟨S, hS, hT⟩ := hUV α₂ α₁
        exact ⟨S, hS, by rw [← Finset.coe_inj, coe_lowFinset,
          (isTypeUV_def sys S α₂ α₁).mp hT, Finset.coe_pair, Set.pair_comm]⟩
      · have hαne : α₁ ≠ α₂ := fun h ↦ hne (by rw [h])
        rcases lt_or_gt_of_ne hαne with hlt | hgt
        · obtain ⟨S, hS, hT⟩ := hVV α₁ α₂ hlt.le
          have hlow : lowPart k S = {⟨1, α₁⟩, ⟨1, α₂⟩} := by
            simpa [hlt] using ((isTypeVV_def sys S α₁ α₂).mp hT).2
          exact ⟨S, hS, by rw [← Finset.coe_inj, coe_lowFinset, hlow, Finset.coe_pair]⟩
        · obtain ⟨S, hS, hT⟩ := hVV α₂ α₁ hgt.le
          have hlow : lowPart k S = {⟨1, α₂⟩, ⟨1, α₁⟩} := by
            simpa [hgt] using ((isTypeVV_def sys S α₂ α₁).mp hT).2
          exact ⟨S, hS, by
            rw [← Finset.coe_inj, coe_lowFinset, hlow, Finset.coe_pair, Set.pair_comm]⟩
  calc (k 0 + k 1) * (k 0 + k 1 + 1) / 2
      = All.card := hAll_card.symm
    _ = (All : Set (Finset U)).ncard := (Set.ncard_coe_finset All).symm
    _ ≤ (lowFinset k '' sysMinSolSet sys).ncard :=
        Set.ncard_le_ncard hAll_sub (hfin.image (lowFinset k))
    _ = (sysMinSolSet sys).ncard := hinj.ncard_image

end Construction

/-! ### Explicit witness family and maximal count (Corollary 4.11) -/

section CorollaryGap

/-- Explicit $2 \times 2$ TLDE witness system of order `k` satisfying
`SysSatisfiesStrictTwoByTwoIneqs` (hence `SysIsRegular`) and `SysIsGeneric`:
diagonal components have coefficients $2i$, off-diagonal components have coefficients $-1 - i$. -/
def twoByTwoWitnessSys (k : Fin 2 → ℕ) : TLDESystem 2 k :=
  fun l j i ↦ if l = j then 2 * (i.1 : ℤ) else -1 - (i.1 : ℤ)

/-- Evaluation of `twoByTwoWitnessSys` on component `(0, 0)`. -/
@[simp]
theorem twoByTwoWitnessSys_zero_zero (k : Fin 2 → ℕ) (i : Fin (k 0 + 1)) :
    twoByTwoWitnessSys k 0 0 i = 2 * (i.1 : ℤ) := by
  simp [twoByTwoWitnessSys]

/-- Evaluation of `twoByTwoWitnessSys` on component `(0, 1)`. -/
@[simp]
theorem twoByTwoWitnessSys_zero_one (k : Fin 2 → ℕ) (i : Fin (k 1 + 1)) :
    twoByTwoWitnessSys k 0 1 i = -1 - (i.1 : ℤ) := by
  simp [twoByTwoWitnessSys]

/-- Evaluation of `twoByTwoWitnessSys` on component `(1, 0)`. -/
@[simp]
theorem twoByTwoWitnessSys_one_zero (k : Fin 2 → ℕ) (i : Fin (k 0 + 1)) :
    twoByTwoWitnessSys k 1 0 i = -1 - (i.1 : ℤ) := by
  simp [twoByTwoWitnessSys]

/-- Evaluation of `twoByTwoWitnessSys` on component `(1, 1)`. -/
@[simp]
theorem twoByTwoWitnessSys_one_one (k : Fin 2 → ℕ) (i : Fin (k 1 + 1)) :
    twoByTwoWitnessSys k 1 1 i = 2 * (i.1 : ℤ) := by
  simp [twoByTwoWitnessSys]

/-- `twoByTwoWitnessSys k` satisfies `SysSatisfiesStrictTwoByTwoIneqs` for all `k`. -/
theorem twoByTwoWitnessSys_strictIneqs (k : Fin 2 → ℕ) :
    SysSatisfiesStrictTwoByTwoIneqs (twoByTwoWitnessSys k) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · simp only [twoByTwoWitnessSys_zero_zero, Fin.val_castSucc, Fin.val_succ]; omega
  · simp only [twoByTwoWitnessSys_zero_one, Fin.val_castSucc, Fin.val_succ]; omega
  · simp only [twoByTwoWitnessSys_one_zero, Fin.val_castSucc, Fin.val_succ]; omega
  · simp only [twoByTwoWitnessSys_one_one, Fin.val_castSucc, Fin.val_succ]; omega
  · simp only [twoByTwoWitnessSys_zero_one, twoByTwoWitnessSys_zero_zero, Fin.val_zero]; omega
  · simp only [twoByTwoWitnessSys_one_zero, twoByTwoWitnessSys_one_one, Fin.val_zero]; omega

/-- `twoByTwoWitnessSys k` is regular for all `k`. -/
theorem twoByTwoWitnessSys_isRegular (k : Fin 2 → ℕ) :
    SysIsRegular (twoByTwoWitnessSys k) :=
  sysIsRegular_of_strictTwoByTwoIneqs (twoByTwoWitnessSys_strictIneqs k)

private lemma evalA_twoByTwoWitnessSys_00 (k : Fin 2 → ℕ) (α : ℕ) :
    evalA (twoByTwoWitnessSys k 0) 0 α = (α : ℤ) := by
  have h := evalA1_eq_add_of_step_ge (twoByTwoWitnessSys_strictIneqs k).toWeak.1 α
  simpa only [evalA_eq_evalA1, twoByTwoWitnessSys_zero_zero, Fin.val_zero, Nat.cast_zero,
    mul_zero, zero_add] using h

private lemma evalA_twoByTwoWitnessSys_11 (k : Fin 2 → ℕ) (α : ℕ) :
    evalA (twoByTwoWitnessSys k 1) 1 α = (α : ℤ) := by
  have h := evalA1_eq_add_of_step_ge (twoByTwoWitnessSys_strictIneqs k).toWeak.2.2.2.1 α
  simpa only [evalA_eq_evalA1, twoByTwoWitnessSys_one_one, Fin.val_zero, Nat.cast_zero,
    mul_zero, zero_add] using h

private lemma evalA_twoByTwoWitnessSys_01 (k : Fin 2 → ℕ) (α : Fin (k 1 + 1)) :
    evalA (twoByTwoWitnessSys k 0) 1 α.1 = -1 - (α.1 : ℤ) := by
  have hstep : ∀ i : Fin (k 1),
      twoByTwoWitnessSys k 0 1 i.succ ≤ twoByTwoWitnessSys k 0 1 i.castSucc + 1 := fun i ↦ by
    have := (twoByTwoWitnessSys_strictIneqs k).2.1 i; omega
  have h := evalA1_eq_coeff_of_step_le_one hstep α
  simpa only [evalA_eq_evalA1, twoByTwoWitnessSys_zero_one] using h

private lemma evalA_twoByTwoWitnessSys_10 (k : Fin 2 → ℕ) (α : Fin (k 0 + 1)) :
    evalA (twoByTwoWitnessSys k 1) 0 α.1 = -1 - (α.1 : ℤ) := by
  have hstep : ∀ i : Fin (k 0),
      twoByTwoWitnessSys k 1 0 i.succ ≤ twoByTwoWitnessSys k 1 0 i.castSucc + 1 := fun i ↦ by
    have := (twoByTwoWitnessSys_strictIneqs k).2.2.1 i; omega
  have h := evalA1_eq_coeff_of_step_le_one hstep α
  simpa only [evalA_eq_evalA1, twoByTwoWitnessSys_one_zero] using h

private lemma evalA_twoByTwoWitnessSys_01_lt (k : Fin 2 → ℕ) (α : Fin (k 1)) :
    evalA (twoByTwoWitnessSys k 0) 1 α.1 = -1 - (α.1 : ℤ) := by
  simpa only [Fin.val_castSucc] using evalA_twoByTwoWitnessSys_01 k α.castSucc

private lemma evalA_twoByTwoWitnessSys_10_lt (k : Fin 2 → ℕ) (α : Fin (k 0)) :
    evalA (twoByTwoWitnessSys k 1) 0 α.1 = -1 - (α.1 : ℤ) := by
  simpa only [Fin.val_castSucc] using evalA_twoByTwoWitnessSys_10 k α.castSucc

private lemma perm_fin_two_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  match h0 : σ 0, h1 : σ 1 with
  | 0, 1 => left; apply Equiv.ext; intro x; fin_cases x <;> simp [h0, h1]
  | 1, 0 => right; apply Equiv.ext; intro x; fin_cases x <;> simp [h0, h1]
  | 0, 0 => exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  | 1, 1 => exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

/-- `twoByTwoWitnessSys k` is generic for all `k`. -/
theorem twoByTwoWitnessSys_isGeneric (k : Fin 2 → ℕ) :
    SysIsGeneric (twoByTwoWitnessSys k) := by
  have h00k : evalA (twoByTwoWitnessSys k 0) 0 (k 0) = (k 0 : ℤ) :=
    evalA_twoByTwoWitnessSys_00 k (k 0)
  have h11k : evalA (twoByTwoWitnessSys k 1) 1 (k 1) = (k 1 : ℤ) :=
    evalA_twoByTwoWitnessSys_11 k (k 1)
  have h01k : evalA (twoByTwoWitnessSys k 0) 1 (k 1) = -1 - (k 1 : ℤ) := by
    simpa only [Fin.val_last] using evalA_twoByTwoWitnessSys_01 k (Fin.last (k 1))
  have h10k : evalA (twoByTwoWitnessSys k 1) 0 (k 0) = -1 - (k 0 : ℤ) := by
    simpa only [Fin.val_last] using evalA_twoByTwoWitnessSys_10 k (Fin.last (k 0))
  refine (sysIsGeneric_def.mpr ⟨fun σ₁ σ₂ heq ↦ ?_, fun l₁ l₂ hne j j₁ j₂ α β ↦ ?_⟩)
  · dsimp only at heq
    rcases perm_fin_two_eq_one_or_swap σ₁ with rfl | rfl <;>
    rcases perm_fin_two_eq_one_or_swap σ₂ with rfl | rfl
    · rfl
    · simp only [Fin.sum_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, h00k, h11k, h01k, h10k] at heq
      omega
    · simp only [Fin.sum_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, h00k, h11k, h01k, h10k] at heq
      omega
    · rfl
  · rcases fin_two_cases l₁ with rfl | rfl <;> rcases fin_two_cases l₂ with rfl | rfl
    · exact (hne rfl).elim
    · rcases fin_two_cases j with rfl | rfl <;>
      rcases fin_two_cases j₁ with rfl | rfl <;>
      rcases fin_two_cases j₂ with rfl | rfl
      · rw [h00k, h10k, evalA_twoByTwoWitnessSys_00, evalA_twoByTwoWitnessSys_10_lt]
        have := α.2; have := β.2; omega
      · rw [h00k, h10k, evalA_twoByTwoWitnessSys_00, evalA_twoByTwoWitnessSys_11]
        have := α.2; omega
      · rw [h00k, h10k, evalA_twoByTwoWitnessSys_01_lt, evalA_twoByTwoWitnessSys_10_lt]
        have := β.2; omega
      · rw [h00k, h10k, evalA_twoByTwoWitnessSys_01_lt, evalA_twoByTwoWitnessSys_11]
        omega
      · rw [h01k, h11k, evalA_twoByTwoWitnessSys_00, evalA_twoByTwoWitnessSys_10_lt]
        omega
      · rw [h01k, h11k, evalA_twoByTwoWitnessSys_00, evalA_twoByTwoWitnessSys_11]
        have := β.2; omega
      · rw [h01k, h11k, evalA_twoByTwoWitnessSys_01_lt, evalA_twoByTwoWitnessSys_10_lt]
        have := α.2; omega
      · rw [h01k, h11k, evalA_twoByTwoWitnessSys_01_lt, evalA_twoByTwoWitnessSys_11]
        have := α.2; have := β.2; omega
    · rcases fin_two_cases j with rfl | rfl <;>
      rcases fin_two_cases j₁ with rfl | rfl <;>
      rcases fin_two_cases j₂ with rfl | rfl
      · rw [h10k, h00k, evalA_twoByTwoWitnessSys_10_lt, evalA_twoByTwoWitnessSys_00]
        have := α.2; have := β.2; omega
      · rw [h10k, h00k, evalA_twoByTwoWitnessSys_10_lt, evalA_twoByTwoWitnessSys_01_lt]
        have := α.2; omega
      · rw [h10k, h00k, evalA_twoByTwoWitnessSys_11, evalA_twoByTwoWitnessSys_00]
        have := β.2; omega
      · rw [h10k, h00k, evalA_twoByTwoWitnessSys_11, evalA_twoByTwoWitnessSys_01_lt]
        omega
      · rw [h11k, h01k, evalA_twoByTwoWitnessSys_10_lt, evalA_twoByTwoWitnessSys_00]
        omega
      · rw [h11k, h01k, evalA_twoByTwoWitnessSys_10_lt, evalA_twoByTwoWitnessSys_01_lt]
        have := β.2; omega
      · rw [h11k, h01k, evalA_twoByTwoWitnessSys_11, evalA_twoByTwoWitnessSys_00]
        have := α.2; omega
      · rw [h11k, h01k, evalA_twoByTwoWitnessSys_11, evalA_twoByTwoWitnessSys_01_lt]
        have := α.2; have := β.2; omega
    · exact (hne rfl).elim

/-- Corollary 4.11 (existence): for every order $k = (k_0, k_1)$, there exists a regular
generic $2 \times 2$ TLDE system with exactly $(k_0 + k_1)(k_0 + k_1 + 1) / 2$ minimal
solutions. -/
theorem exists_twoByTwo_ncard_eq (k : Fin 2 → ℕ) :
    ∃ sys : TLDESystem 2 k,
      SysIsRegular sys ∧ SysIsGeneric sys ∧
        (sysMinSolSet sys).ncard = (k 0 + k 1) * (k 0 + k 1 + 1) / 2 :=
  ⟨twoByTwoWitnessSys k, twoByTwoWitnessSys_isRegular k, twoByTwoWitnessSys_isGeneric k,
    ncard_sysMinSolSet_eq_of_twoByTwoIneqs (twoByTwoWitnessSys_isRegular k)
      (twoByTwoWitnessSys_isGeneric k) (twoByTwoWitnessSys_strictIneqs k).toWeak⟩

/-- Corollary 4.11: the maximal number of minimal solutions of a regular generic
$2 \times 2$ TLDE system of differential order $(k_0, k_1)$ is
$(k_0 + k_1)(k_0 + k_1 + 1) / 2$. -/
theorem max_ncard_sysMinSolSet_twoByTwo (k : Fin 2 → ℕ) :
    IsGreatest
      {N : ℕ | ∃ sys : TLDESystem 2 k,
        SysIsRegular sys ∧ SysIsGeneric sys ∧ (sysMinSolSet sys).ncard = N}
      ((k 0 + k 1) * (k 0 + k 1 + 1) / 2) := by
  refine ⟨exists_twoByTwo_ncard_eq k, ?_⟩
  rintro N ⟨sys, hreg, hgen, rfl⟩
  exact ncard_sysMinSolSet_twoByTwo_le hreg hgen

end CorollaryGap

end Papers.arxiv_2503_23703
