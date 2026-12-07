module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Santanu Tantubay,
   "Representations of Hamiltonian Lie algebras", arXiv:2503.00749,
   https://arxiv.org/abs/2503.00749, DOI: https://doi.org/10.1016/j.jalgebra.2026.03.026.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Lie.SymplecticFundamental
public import Papers.arxiv_2503_00749.ShenLarsson

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Reducibility of Shen–Larsson Extensions of Positive Fundamental Modules

This module formalizes Section 4.2 (`Theorem \label{cart}`, `Theorem \label{thm1kn}`, Claim 1, and
Claim 2) of Vyacheslav Futorny and Santanu Tantubay, *Representations of Hamiltonian Lie algebras*
(`arXiv:2503.00749v3`, `Type_H.tex`, lines 307–366), under standard
Lean axioms.

For `0 < n`, `α, β : Fin n ⊕ Fin n → ℂ`, and any `k` with `1 ≤ k ≤ n`, the Shen–Larsson
`HamiltonianLie n`-module `F^{α, β}(V(δ_k))` is reducible:

1. **Carter's realization (`Theorem \label{cart}`)**: `V(δ₁) ≃ stdSpace n ℂ` (`0 < n`) and
   `V(δ_k) ≃ (symplecticContractHom n ℂ k).ker` (`2 ≤ k ≤ n`) with exact kernel dimension
   `(2 * n).choose k - (2 * n).choose (k - 2)`.
2. **Standard module (`k = 1`)**: `stdLinearSubmodule n α β`, whose `r`-th weight slice is
   `ℂ ∙ (intToComplex r + α)`, is a nonzero proper `HamiltonianLie n`-submodule of
   `ShenLarsson n α β (stdSpace n ℂ)`.
3. **Claim 1 counterexample, sharp criterion, and unconditional strictness**: the strict
   inequality `(2 * n).choose k - (2 * n).choose (k - 2) > (2 * n - 1).choose (k - 1)` fails
   at `(n, k) = (6, 6)` (`429 ≤ 462`) and `(13, 12)` and holds precisely when
   `(2 * n - k) * (2 * n - k + 2) * (2 * n - k + 1) > 2 * n * k * (k - 1)`. Nevertheless,
   constructing an explicit isotropic `k`-tuple avoiding a nonzero coordinate of `r + α` proves
   unconditionally that `W_r^k ∩ ker(θ_k) < ker(θ_k)` for all `2 ≤ k ≤ n`.
4. **Claim 2 and `2 ≤ k ≤ n` reducibility (`Theorem \label{thm1kn}`)**: when `r + α ≠ 0`,
   inductively extending `{r + α}` inside symplectic orthogonal complements yields a nonzero
   isotropic decomposable wedge in `W_r^k ∩ ker(θ_k)`. Setting each weight slice to
   `W_r^k ∩ ker(θ_k)` when `r + α ≠ 0` and `⊤` when `r + α = 0` produces a nonzero proper
   `HamiltonianLie n`-submodule of `ShenLarsson n α β (symplecticContractHom n ℂ k).ker` in both
   Case I (`α ∉ ℤ^{2n}`) and Case II (`α ∈ ℤ^{2n}`).

## Main declarations

* `Papers.arxiv_2503_00749.cart_part_one`, `Papers.arxiv_2503_00749.cart_part_two`,
  `Papers.arxiv_2503_00749.finrank_ker_symplecticContract_eq`: Carter's realizations of
  `V(δ₁)` and `V(δ_k)` (`2 ≤ k ≤ n`) and dimension formula.
* `Papers.arxiv_2503_00749.stdLinearSubmodule`,
  `Papers.arxiv_2503_00749.stdLinearSubmodule_ne_bot`,
  `Papers.arxiv_2503_00749.stdLinearSubmodule_ne_top`,
  `Papers.arxiv_2503_00749.not_isIrreducible_shenLarsson_stdSpace`: `k = 1` reducibility.
* `Papers.arxiv_2503_00749.claim1_counterexample_six`,
  `Papers.arxiv_2503_00749.claim1_counterexample_thirteen_twelve`,
  `Papers.arxiv_2503_00749.claim1_binomial_gt_iff`,
  `Papers.arxiv_2503_00749.wedgeLeftSubspace`,
  `Papers.arxiv_2503_00749.wedgeLeftKernelSubspace`,
  `Papers.arxiv_2503_00749.wedgeLeftKernelSubspace_lt_top`: Claim 1 analysis and unconditional
  strict inclusion `W_r^k ∩ ker(θ_k) < ker(θ_k)`.
* `Papers.arxiv_2503_00749.wedgeLeftKernelSubspace_ne_bot`,
  `Papers.arxiv_2503_00749.fundamentalKernelSlice`,
  `Papers.arxiv_2503_00749.fundamentalKernelSubmodule`,
  `Papers.arxiv_2503_00749.fundamentalKernelSubmodule_ne_bot`,
  `Papers.arxiv_2503_00749.fundamentalKernelSubmodule_ne_top`: Claim 2 and submodules for
  Cases I and II.
* `Papers.arxiv_2503_00749.not_isIrreducible_shenLarsson_ker_symplecticContract`,
  `Papers.arxiv_2503_00749.not_isIrreducible_shenLarsson_fundWeightOrZero_pos`,
  `Papers.arxiv_2503_00749.not_isIrreducible_shenLarsson_of_equiv_fundWeightOrZero_pos`,
  `Papers.arxiv_2503_00749.not_isIrreducible_shenLarsson_fundWeight_nat`:
  Theorem `\label{thm1kn}` for all `1 ≤ k ≤ n`.

## Source correspondence

In `Type_H.tex` (`arXiv:2503.00749v3`), Section 4.2:
* Symplectic contraction `θ_j` and Theorem `\label{cart}` (lines 310–322): `cart_part_one`,
  `cart_part_two`, `finrank_ker_symplecticContract_eq` (building on `SymplecticContraction` and
  `SymplecticFundamental`).
* Theorem `\label{thm1kn}`, case `k = 1` (lines 329–334): `stdLinearSubmodule`,
  `stdLinearSubmodule_ne_bot`, `stdLinearSubmodule_ne_top`,
  `not_isIrreducible_shenLarsson_stdSpace`.
* Claim 1 (lines 336–350): `claim1_counterexample_six`, `claim1_counterexample_thirteen_twelve`,
  `claim1_binomial_gt_iff`, `wedgeLeftSubspace`, `wedgeLeftKernelSubspace`,
  `wedgeLeftKernelSubspace_lt_top`.
* Claim 2 and Cases I–II of Theorem `\label{thm1kn}` (lines 354–365):
  `wedgeLeftKernelSubspace_ne_bot`, `fundamentalKernelSlice`, `fundamentalKernelSubmodule`,
  `not_isIrreducible_shenLarsson_ker_symplecticContract`,
  `not_isIrreducible_shenLarsson_fundWeightOrZero_pos`,
  `not_isIrreducible_shenLarsson_of_equiv_fundWeightOrZero_pos`,
  `not_isIrreducible_shenLarsson_fundWeight_nat`.

## Formalization notes

In `Type_H.tex` lines 338–343, Claim 1 states `dim V(δ_k) > (2n - 1 choose k - 1)` for all
`2 ≤ k ≤ n`, writing `(2n)/(k - 1)` in place of `(2n)/k` for
`(2n choose k) / (2n - 1 choose k - 1)`.
The inequality is false at `(n, k) = (6, 6)` (`429 ≤ 462`, `claim1_counterexample_six`) and
`(n, k) = (13, 12)` (`claim1_counterexample_thirteen_twelve`), and holds iff
`(2n - k)(2n - k + 2)(2n - k + 1) > 2nk(k - 1)` (`claim1_binomial_gt_iff`). Nevertheless,
`W_r^k ∩ ker(θ_k) < ker(θ_k)` holds unconditionally for all `2 ≤ k ≤ n`
(`wedgeLeftKernelSubspace_lt_top`), preserving Theorem `\label{thm1kn}`.
See `Papers/arxiv_2503_00749/README.md`.
-/

public section

namespace Papers.arxiv_2503_00749

open Matrix LieAlgebra LieModule Module LieAlgebra.Symplectic
open scoped LieAlgebra.Symplectic

private lemma sympBar_eq_symplecticBar {n : ℕ} (r : stdSpace n ℂ) :
    sympBar r = symplecticBar n ℂ r := by
  ext (i | i) <;> simp

private def shenLarssonSliceSubmodule {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (S : (Fin n ⊕ Fin n → ℤ) → Submodule ℂ V) :
    Submodule ℂ (ShenLarsson n α β V) where
  carrier := {x | ∀ r : Fin n ⊕ Fin n → ℤ, shenLarssonCoord x r ∈ S r}
  zero_mem' := fun r ↦ by rw [shenLarssonCoord_zero]; exact Submodule.zero_mem _
  add_mem' := fun {x y} hx hy r ↦ by
    rw [shenLarssonCoord_add]; exact Submodule.add_mem _ (hx r) (hy r)
  smul_mem' := fun c {x} hx r ↦ by
    rw [shenLarssonCoord_smul]; exact Submodule.smul_mem _ c (hx r)

private noncomputable def shenLarssonSubmoduleOfSlices {n : ℕ} (α β : Fin n ⊕ Fin n → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (sp (Fin n) ℂ) V]
    [LieModule ℂ (sp (Fin n) ℂ) V]
    (S : (Fin n ⊕ Fin n → ℤ) → Submodule ℂ V)
    (hham : ∀ (s r : Fin n ⊕ Fin n → ℤ) {v : V}, v ∈ S r →
      (intToComplex (sympBar s) ⬝ᵥ (intToComplex r + α)) • v +
        ⁅spRankOne n (intToComplex s), v⁆ ∈ S (s + r)) :
    LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V) where
  toSubmodule := shenLarssonSliceSubmodule S
  lie_mem := fun {D x} hx ↦ by
    have hD : D ∈ Submodule.span ℂ (Set.range (hamiltonianBasis n)) := by
      rw [(hamiltonianBasis n).span_eq]; trivial
    refine Submodule.span_induction (p := fun D _ ↦
      ⁅D, x⁆ ∈ shenLarssonSliceSubmodule (α := α) (β := β) S) ?_ ?_ ?_ ?_ hD
    · rintro _ ⟨b, rfl⟩
      rw [← sum_tmulMonomial_shenLarssonCoord x, lie_sum]
      refine (shenLarssonSliceSubmodule S).sum_mem fun r _ ↦ ?_
      rcases b with ⟨s, _⟩ | i
      · rw [hamiltonianBasis_inl, lie_hamGen_tmulMonomial]
        intro q
        rw [shenLarssonCoord_tmulMonomial]
        by_cases hq : s + r = q
        · subst hq; simp only [↓reduceIte]; exact hham s r (hx r)
        · simp only [hq, ↓reduceIte]; exact Submodule.zero_mem _
      · rw [hamiltonianBasis_inr, lie_degGen_tmulMonomial]
        refine (shenLarssonSliceSubmodule S).smul_mem _ fun q ↦ ?_
        rw [shenLarssonCoord_tmulMonomial]
        by_cases hq : r = q
        · subst hq; simp only [↓reduceIte]; exact hx r
        · simp only [hq, ↓reduceIte]; exact Submodule.zero_mem _
    · simp only [zero_lie]; exact (shenLarssonSliceSubmodule S).zero_mem
    · intro _ _ _ _ h₁ h₂; rw [add_lie]; exact (shenLarssonSliceSubmodule S).add_mem h₁ h₂
    · intro c _ _ h₁; rw [smul_lie]; exact (shenLarssonSliceSubmodule S).smul_mem c h₁

/-! ### 1. Carter's Realization of Fundamental Modules (`Theorem \label{cart}`) -/

section CarterRealization

/-- **Theorem `\label{cart}` (i)** (cf. Carter, Thm. 13.28): for `0 < n`, the first fundamental
module `V(δ₁)` of `sp (Fin n) ℂ` is isomorphic to the standard `2n`-dimensional representation
`stdSpace n ℂ`. -/
theorem cart_part_one {n : ℕ} (hn : 0 < n) :
    Nonempty
      (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ ⟨1, by omega⟩) ≃ₗ⁅ℂ,
        sp (Fin n) ℂ⁆ stdSpace n ℂ) := by
  have heq : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ := Fin.ext rfl
  rw [heq, fundWeightOrZero_succ]
  exact nonempty_lieModuleEquiv_irreducibleQuotient_stdSpace n ℂ hn

/-- **Theorem `\label{cart}` (ii)** (cf. Carter, Thm. 13.28): for `2 ≤ k ≤ n`, the `k`-th
fundamental module `V(δ_k)` of `sp (Fin n) ℂ` is isomorphic to the contraction kernel
`(symplecticContractHom n ℂ k).ker`. -/
theorem cart_part_two {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Nonempty
      (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ ⟨k, by omega⟩) ≃ₗ⁅ℂ,
        sp (Fin n) ℂ⁆ (symplecticContractHom n ℂ k).ker) := by
  have heq : (⟨k, by omega⟩ : Fin (n + 1)) = (⟨k - 1, by omega⟩ : Fin n).succ :=
    Fin.ext (by simp; omega)
  rw [heq, fundWeightOrZero_succ]
  exact nonempty_lieModuleEquiv_irreducibleQuotient_ker_symplecticContract n ℂ hk2 hkn

/-- Dimension of the fundamental module kernel `(symplecticContractHom n ℂ k).ker` for
`2 ≤ k ≤ n`. -/
theorem finrank_ker_symplecticContract_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Module.finrank ℂ (symplecticContractHom n ℂ k).ker =
      (2 * n).choose k - (2 * n).choose (k - 2) :=
  finrank_ker_symplecticContract n ℂ hk2 (Nat.le_succ_of_le hkn)

end CarterRealization

/-! ### 2. Case `k = 1`: Reducibility of `F^{α, β}(V(δ₁))` -/

section CaseOne

private lemma mulVec_spRankOne_eq (n : ℕ) (u v : stdSpace n ℂ) :
    (spRankOne n u).1 *ᵥ v = (sympBar u ⬝ᵥ v) • u := by
  ext p
  simp only [val_spRankOne, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma lie_hamGen_tmulMonomial_stdLinear {n : ℕ} {α : Fin n ⊕ Fin n → ℂ}
    (s r : Fin n ⊕ Fin n → ℤ) (c : ℂ) :
    (intToComplex (sympBar s) ⬝ᵥ (intToComplex r + α)) • (c • (intToComplex r + α)) +
        ⁅spRankOne n (intToComplex s), c • (intToComplex r + α)⁆ =
      (c * (intToComplex (sympBar s) ⬝ᵥ (intToComplex r + α))) • (intToComplex (s + r) + α) := by
  rw [sp_lie_stdSpace, mulVec_spRankOne_eq, dotProduct_smul, ← intToComplex_sympBar, smul_eq_mul,
    smul_smul, mul_comm (intToComplex (sympBar s) ⬝ᵥ (intToComplex r + α)) c,
    ← smul_add, intToComplex_add]
  congr 1
  abel

/-- The `HamiltonianLie n`-submodule `ℂ{(r + α) ⊗ tʳ : r ∈ ℤ^{2n}}` of
`ShenLarsson n α β (stdSpace n ℂ)`. -/
noncomputable def stdLinearSubmodule (n : ℕ) (α β : Fin n ⊕ Fin n → ℂ) :
    LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β (stdSpace n ℂ)) :=
  shenLarssonSubmoduleOfSlices α β (fun r ↦ ℂ ∙ (intToComplex (n := n) r + α)) fun s r v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [lie_hamGen_tmulMonomial_stdLinear]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

@[simp] theorem mem_stdLinearSubmodule_iff {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ}
    {x : ShenLarsson n α β (stdSpace n ℂ)} :
    x ∈ stdLinearSubmodule n α β ↔
      ∀ r : Fin n ⊕ Fin n → ℤ, shenLarssonCoord x r ∈ ℂ ∙ (intToComplex r + α) :=
  Iff.rfl

/-- For `0 < n`, `stdLinearSubmodule n α β` is nonzero. -/
theorem stdLinearSubmodule_ne_bot {n : ℕ} (hn : 0 < n) (α β : Fin n ⊕ Fin n → ℂ) :
    stdLinearSubmodule n α β ≠ ⊥ := by
  let r₀ : Fin n ⊕ Fin n → ℤ := if α = 0 then Pi.single (.inl ⟨0, hn⟩) 1 else 0
  have hr₀ : intToComplex r₀ + α ≠ 0 := by
    by_cases hα : α = 0
    · subst hα
      simp only [r₀, ↓reduceIte, intToComplex_single, add_zero]
      intro hz
      have h0 := congrFun hz (.inl ⟨0, hn⟩)
      simp at h0
    · simp only [r₀, hα, ↓reduceIte, intToComplex_zero, zero_add]
      exact hα
  have hmem : tmulMonomial (n := n) (α := α) (β := β) (intToComplex r₀ + α) r₀ ∈
      stdLinearSubmodule n α β := by
    rw [mem_stdLinearSubmodule_iff]
    intro r
    rw [shenLarssonCoord_tmulMonomial]
    by_cases h : r₀ = r
    · subst h; simp only [↓reduceIte]; exact Submodule.mem_span_singleton_self _
    · simp only [h, ↓reduceIte]; exact Submodule.zero_mem _
  intro hbot
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have hc := congrArg (fun x ↦ shenLarssonCoord x r₀) hmem
  simp only [shenLarssonCoord_tmulMonomial, ↓reduceIte, shenLarssonCoord_zero] at hc
  exact hr₀ hc

/-- For `0 < n`, `stdLinearSubmodule n α β` is a proper submodule of
`ShenLarsson n α β (stdSpace n ℂ)`. -/
theorem stdLinearSubmodule_ne_top {n : ℕ} (hn : 0 < n) (α β : Fin n ⊕ Fin n → ℂ) :
    stdLinearSubmodule n α β ≠ ⊤ := by
  have hdim_std : Module.finrank ℂ (stdSpace n ℂ) = 2 * n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hdim_line :
      Module.finrank ℂ (ℂ ∙ (intToComplex (0 : Fin n ⊕ Fin n → ℤ) + α)) ≤ 1 := by
    by_cases h : intToComplex (0 : Fin n ⊕ Fin n → ℤ) + α = 0
    · rw [h, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · exact (finrank_span_singleton h).le
  have hnot_top : (ℂ ∙ (intToComplex (0 : Fin n ⊕ Fin n → ℤ) + α) :
      Submodule ℂ (stdSpace n ℂ)) ≠ ⊤ := fun htop ↦ by
    have := congrArg (fun S : Submodule ℂ (stdSpace n ℂ) ↦ Module.finrank ℂ S) htop
    rw [finrank_top, hdim_std] at this
    rw [this] at hdim_line
    omega
  have hex : ∃ w : stdSpace n ℂ, w ∉ (ℂ ∙ (intToComplex (0 : Fin n ⊕ Fin n → ℤ) + α)) := by
    by_contra hall; push Not at hall
    exact hnot_top (eq_top_iff.mpr fun w _ ↦ hall w)
  obtain ⟨w, hw⟩ := hex
  intro htop
  have hmem : tmulMonomial (n := n) (α := α) (β := β) w 0 ∈ stdLinearSubmodule n α β := by
    rw [htop]; trivial
  have hw' := (mem_stdLinearSubmodule_iff.mp hmem) 0
  simp only [shenLarssonCoord_tmulMonomial, ↓reduceIte] at hw'
  exact hw hw'

/-- For `0 < n` and all `α, β`, `ShenLarsson n α β (stdSpace n ℂ)` is reducible. -/
theorem not_isIrreducible_shenLarsson_stdSpace {n : ℕ} (hn : 0 < n) (α β : Fin n ⊕ Fin n → ℂ) :
    ¬ LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β (stdSpace n ℂ)) := by
  intro hirr
  rcases hirr.eq_bot_or_eq_top (stdLinearSubmodule n α β) with hb | ht
  · exact stdLinearSubmodule_ne_bot hn α β hb
  · exact stdLinearSubmodule_ne_top hn α β ht

end CaseOne

/-! ### 3. Claim 1 Counterexamples, Sharp Arithmetic Criterion, and Strict Inclusion -/

section ClaimOneAndWedge

/-- Counterexample to Claim 1 (`Type_H.tex:338-343`) at `(n, k) = (6, 6)`:
`dim ker(θ₆) = 429 ≤ 462 = (11 choose 5)`. -/
theorem claim1_counterexample_six :
    Module.finrank ℂ (symplecticContractHom 6 ℂ 6).ker = 429 ∧
      ¬ ((2 * 6).choose 6 - (2 * 6).choose (6 - 2) > (2 * 6 - 1).choose (6 - 1)) := by
  have hfin : Module.finrank ℂ (symplecticContractHom 6 ℂ 6).ker = 429 := by
    rw [finrank_ker_symplecticContract_eq (by norm_num) (by norm_num)]
    decide
  exact ⟨hfin, by decide⟩

/-- Sharp characterization of the binomial inequality in Claim 1 for `2 ≤ k ≤ n`:
`(2n choose k) - (2n choose (k - 2)) > (2n - 1 choose k - 1)` holds if and only if
`(2n - k)(2n - k + 2)(2n - k + 1) > 2nk(k - 1)`. -/
theorem claim1_binomial_gt_iff {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    (2 * n).choose k - (2 * n).choose (k - 2) > (2 * n - 1).choose (k - 1) ↔
      (2 * n - k) * (2 * n - k + 2) * (2 * n - k + 1) > 2 * n * k * (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  set N : ℕ := 2 * n
  have hNge : j + 2 ≤ N := by omega
  have hN1 : N - 1 + 1 = N := by omega
  have hCpos : 0 < (N - 1).choose (j + 1) := Nat.choose_pos (by omega)
  have hpos : 0 < (j + 2) * (N - j) * (N - (j + 1)) := by
    have h1 : 0 < N - j := by omega
    have h2 : 0 < N - (j + 1) := by omega
    positivity
  have hmul1 : N.choose (j + 2) * (j + 2) = N * (N - 1).choose (j + 1) := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (j + 1)
    rw [hN1] at h
    exact h.symm
  have hmul2 : N.choose (j + 1) * (N - (j + 1)) = N * (N - 1).choose (j + 1) := by
    have h := Nat.choose_succ_right_eq N (j + 1)
    exact h.symm.trans hmul1
  have hmul3 : (N - j) * (N - (j + 1)) * N.choose j =
      (j + 1) * N * (N - 1).choose (j + 1) := by
    have h := Nat.choose_succ_right_eq N j
    calc (N - j) * (N - (j + 1)) * N.choose j
        = (N - (j + 1)) * (N.choose j * (N - j)) := by ring
      _ = (N - (j + 1)) * (N.choose (j + 1) * (j + 1)) := by rw [h]
      _ = (j + 1) * (N.choose (j + 1) * (N - (j + 1))) := by ring
      _ = (j + 1) * (N * (N - 1).choose (j + 1)) := by rw [hmul2]
      _ = (j + 1) * N * (N - 1).choose (j + 1) := by ring
  rw [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega, gt_iff_lt,
    Nat.lt_sub_iff_add_lt, add_comm ((N - 1).choose (j + 1)) (N.choose j)]
  have hmul_iff : N.choose j + (N - 1).choose (j + 1) < N.choose (j + 2) ↔
      ((j + 2) * (N - j) * (N - (j + 1))) * (N.choose j + (N - 1).choose (j + 1)) <
        ((j + 2) * (N - j) * (N - (j + 1))) * N.choose (j + 2) :=
    (Nat.mul_lt_mul_left hpos).symm
  rw [hmul_iff]
  have hlhs : ((j + 2) * (N - j) * (N - (j + 1))) * (N.choose j + (N - 1).choose (j + 1)) =
      ((j + 2) * (j + 1) * N + (j + 2) * (N - j) * (N - (j + 1))) * (N - 1).choose (j + 1) := by
    rw [mul_add]
    have ht1 : (j + 2) * (N - j) * (N - (j + 1)) * N.choose j =
        ((j + 2) * (j + 1) * N) * (N - 1).choose (j + 1) := by
      calc (j + 2) * (N - j) * (N - (j + 1)) * N.choose j
          = (j + 2) * ((N - j) * (N - (j + 1)) * N.choose j) := by ring
        _ = (j + 2) * ((j + 1) * N * (N - 1).choose (j + 1)) := by rw [hmul3]
        _ = ((j + 2) * (j + 1) * N) * (N - 1).choose (j + 1) := by ring
    rw [ht1, ← add_mul]
  have hrhs : ((j + 2) * (N - j) * (N - (j + 1))) * N.choose (j + 2) =
      ((N - j) * (N - (j + 1)) * N) * (N - 1).choose (j + 1) := by
    calc (j + 2) * (N - j) * (N - (j + 1)) * N.choose (j + 2)
        = (N - j) * (N - (j + 1)) * (N.choose (j + 2) * (j + 2)) := by ring
      _ = (N - j) * (N - (j + 1)) * (N * (N - 1).choose (j + 1)) := by rw [hmul1]
      _ = ((N - j) * (N - (j + 1)) * N) * (N - 1).choose (j + 1) := by ring
  rw [hlhs, hrhs, Nat.mul_lt_mul_right hCpos]
  dsimp only [N]
  zify [show j ≤ 2 * n by omega, show j + 1 ≤ 2 * n by omega, show j + 2 ≤ 2 * n by omega]
  have hid :
      ((2 * (n : ℤ) - (j : ℤ)) * (2 * (n : ℤ) - ((j : ℤ) + 1)) * (2 * (n : ℤ)) -
        (((j : ℤ) + 2) * ((j : ℤ) + 1) * (2 * (n : ℤ)) +
          ((j : ℤ) + 2) * (2 * (n : ℤ) - (j : ℤ)) * (2 * (n : ℤ) - ((j : ℤ) + 1)))) =
      ((2 * (n : ℤ) - ((j : ℤ) + 2)) * (2 * (n : ℤ) - ((j : ℤ) + 2) + 2) *
          (2 * (n : ℤ) - ((j : ℤ) + 2) + 1) -
        2 * (n : ℤ) * ((j : ℤ) + 2) * ((j : ℤ) + 1)) := by
    ring
  constructor <;> intro h <;> linarith

/-- Claim 1 also fails for strict `k < n`, e.g. at `(n, k) = (13, 12)`. -/
theorem claim1_counterexample_thirteen_twelve :
    ¬ ((2 * 13).choose 12 - (2 * 13).choose (12 - 2) > (2 * 13 - 1).choose (12 - 1)) := by
  rw [claim1_binomial_gt_iff (by norm_num) (by norm_num)]
  norm_num

/-- The subspace `W_v^k := ℂ v ∧ (⋀^{k - 1} stdSpace n ℂ) ≤ ⋀^k stdSpace n ℂ`. -/
noncomputable def wedgeLeftSubspace (n : ℕ) (v : stdSpace n ℂ) (k : ℕ) :
    Submodule ℂ (⋀[ℂ]^k (stdSpace n ℂ)) :=
  Submodule.comap (⋀[ℂ]^k (stdSpace n ℂ)).subtype
    (Submodule.map (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)) (⋀[ℂ]^(k - 1) (stdSpace n ℂ)))

@[simp] theorem mem_wedgeLeftSubspace_iff {n k : ℕ} {v : stdSpace n ℂ}
    {x : ⋀[ℂ]^k (stdSpace n ℂ)} :
    x ∈ wedgeLeftSubspace n v k ↔
      ∃ y ∈ ⋀[ℂ]^(k - 1) (stdSpace n ℂ),
        (x : ExteriorAlgebra ℂ (stdSpace n ℂ)) = ExteriorAlgebra.ι ℂ v * y := by
  simp [wedgeLeftSubspace, eq_comm]

/-- Intersection `W_v^k ∩ ker(θ_k)` inside `(symplecticContractHom n ℂ k).ker`. -/
noncomputable def wedgeLeftKernelSubspace (n : ℕ) (v : stdSpace n ℂ) (k : ℕ) :
    Submodule ℂ (symplecticContractHom n ℂ k).ker :=
  Submodule.comap (symplecticContractHom n ℂ k).ker.toSubmodule.subtype (wedgeLeftSubspace n v k)

@[simp] theorem mem_wedgeLeftKernelSubspace_iff {n k : ℕ} {v : stdSpace n ℂ}
    {x : (symplecticContractHom n ℂ k).ker} :
    x ∈ wedgeLeftKernelSubspace n v k ↔ (x : ⋀[ℂ]^k (stdSpace n ℂ)) ∈ wedgeLeftSubspace n v k :=
  Iff.rfl

private lemma exteriorPower_ιMulti_mem_ker_of_isotropic {n k : ℕ} (hk2 : 2 ≤ k)
    {u : Fin k → stdSpace n ℂ}
    (hiso : ∀ p q : Fin k, u p ⬝ᵥ symplecticBar n ℂ (u q) = 0) :
    exteriorPower.ιMulti ℂ k u ∈ (symplecticContractHom n ℂ k).ker := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  rw [LieModuleHom.mem_ker, symplecticContractHom_apply, symplecticContract_ιMulti]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  simp [hiso p q]

private lemma notMem_wedgeLeftSubspace_of_isotropic_avoiding {n k : ℕ}
    {v : stdSpace n ℂ} {u : Fin k → stdSpace n ℂ}
    (hli : LinearIndependent ℂ u) (hv : v ∉ Submodule.span ℂ (Set.range u)) :
    exteriorPower.ιMulti ℂ k u ∉ wedgeLeftSubspace n v k := by
  rw [mem_wedgeLeftSubspace_iff]
  rintro ⟨y, _, hy⟩
  have hmul : ExteriorAlgebra.ι ℂ v *
      (exteriorPower.ιMulti ℂ k u : ExteriorAlgebra ℂ (stdSpace n ℂ)) = 0 := by
    rw [hy, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  exact hv ((TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hli v).mpr hmul)

/-- **Unconditional strict inclusion replacing Claim 1**: for every `2 ≤ k ≤ n` and every
`v : stdSpace n ℂ`, `W_v^k ∩ ker(θ_k)` is strictly smaller than `ker(θ_k)`. -/
theorem wedgeLeftKernelSubspace_lt_top {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (v : stdSpace n ℂ) :
    wedgeLeftKernelSubspace n v k < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  by_cases hv : v = 0
  · subst hv
    let w : (symplecticContractHom n ℂ k).ker :=
      ⟨topFundWedge n ℂ k hkn, topFundWedge_mem_ker_symplecticContract n ℂ hk2 hkn⟩
    have hw : w ∈ wedgeLeftKernelSubspace n 0 k := by rw [htop]; trivial
    rw [mem_wedgeLeftKernelSubspace_iff, mem_wedgeLeftSubspace_iff] at hw
    rcases hw with ⟨y, _, hy⟩
    rw [map_zero, zero_mul] at hy
    exact topFundWedge_ne_zero n ℂ k hkn (Subtype.ext hy)
  · obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv
    rcases p₀ with i₀ | i₀
    · let u : Fin k → stdSpace n ℂ := fun r ↦
        let j := Fin.castLE hkn r
        if j = i₀ then Pi.single (.inr i₀) 1 else Pi.single (.inl j) 1
      let idx : Fin k → Fin n ⊕ Fin n := fun r ↦
        let j := Fin.castLE hkn r
        if j = i₀ then .inr i₀ else .inl j
      have hidx_inj : Function.Injective idx := fun r₁ r₂ heq ↦ by
        dsimp only [idx] at heq
        by_cases h1 : Fin.castLE hkn r₁ = i₀ <;> by_cases h2 : Fin.castLE hkn r₂ = i₀ <;>
          simp only [h1, h2, ↓reduceIte] at heq
        · exact Fin.castLE_injective hkn (h1.trans h2.symm)
        · exact absurd heq (by simp)
        · exact absurd heq (by simp)
        · exact Fin.castLE_injective hkn (Sum.inl.inj heq)
      have hcomp : u = (Pi.basisFun ℂ (Fin n ⊕ Fin n)) ∘ idx := by
        funext r; dsimp only [u, idx, Function.comp_apply]; split_ifs <;> simp [Pi.basisFun_apply]
      have hli : LinearIndependent ℂ u := by
        rw [hcomp]
        exact LinearIndependent.comp (Pi.basisFun ℂ (Fin n ⊕ Fin n)).linearIndependent idx hidx_inj
      have hiso : ∀ p q : Fin k, u p ⬝ᵥ symplecticBar n ℂ (u q) = 0 := fun p q ↦ by
        rw [dotProduct, Fintype.sum_sum_type]
        dsimp only [u]
        by_cases hp : Fin.castLE hkn p = i₀
        · by_cases hq : Fin.castLE hkn q = i₀
          · simp [hp, hq, symplecticBar_inl, symplecticBar_inr]
          · simp only [hp, hq, ↓reduceIte, symplecticBar_inl, symplecticBar_inr, mul_neg,
              Finset.sum_neg_distrib]
            rw [Finset.sum_eq_zero (fun x _ ↦ by simp), zero_add, neg_eq_zero]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            by_cases hx : x = i₀ <;> simp [hx, Ne.symm hq]
        · by_cases hq : Fin.castLE hkn q = i₀
          · simp only [hp, hq, ↓reduceIte, symplecticBar_inl, symplecticBar_inr]
            rw [Finset.sum_eq_zero (fun x _ ↦ ?_), zero_add]
            · exact Finset.sum_eq_zero fun x _ ↦ by simp
            · by_cases hx : x = i₀ <;> simp [hx, Ne.symm hp]
          · simp [hp, hq, symplecticBar_inl, symplecticBar_inr]
      have hv_nmem : v ∉ Submodule.span ℂ (Set.range u) := fun hmem ↦ hp₀ <| by
        have hzero : ∀ x ∈ Submodule.span ℂ (Set.range u), (x : stdSpace n ℂ) (.inl i₀) = 0 := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨r, rfl⟩ := h
            dsimp only [u]
            split_ifs with hri
            · simp
            · simp [hri]
          | zero => simp
          | add a b _ _ ha hb => simp [ha, hb]
          | smul c a _ ha => simp [ha]
        exact hzero v hmem
      let w : (symplecticContractHom n ℂ k).ker :=
        ⟨exteriorPower.ιMulti ℂ k u, exteriorPower_ιMulti_mem_ker_of_isotropic hk2 hiso⟩
      have hw : w ∈ wedgeLeftKernelSubspace n v k := by rw [htop]; trivial
      exact notMem_wedgeLeftSubspace_of_isotropic_avoiding hli hv_nmem
        (mem_wedgeLeftKernelSubspace_iff.mp hw)
    · let u : Fin k → stdSpace n ℂ := fun r ↦ Pi.single (.inl (Fin.castLE hkn r)) 1
      have hli : LinearIndependent ℂ u := by
        have hcomp : u = (Pi.basisFun ℂ (Fin n ⊕ Fin n)) ∘ fun r ↦ .inl (Fin.castLE hkn r) := by
          funext r; simp [u, Pi.basisFun_apply]
        rw [hcomp]
        exact LinearIndependent.comp (Pi.basisFun ℂ (Fin n ⊕ Fin n)).linearIndependent _
          (fun _ _ h ↦ Fin.castLE_injective hkn (Sum.inl.inj h))
      have hiso : ∀ p q : Fin k, u p ⬝ᵥ symplecticBar n ℂ (u q) = 0 := fun p q ↦ by
        rw [dotProduct, Fintype.sum_sum_type]
        simp [u, symplecticBar_inl, symplecticBar_inr]
      have hv_nmem : v ∉ Submodule.span ℂ (Set.range u) := fun hmem ↦ hp₀ <| by
        have hzero : ∀ x ∈ Submodule.span ℂ (Set.range u), (x : stdSpace n ℂ) (.inr i₀) = 0 := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem _ h => obtain ⟨r, rfl⟩ := h; simp [u]
          | zero => simp
          | add a b _ _ ha hb => simp [ha, hb]
          | smul c a _ ha => simp [ha]
        exact hzero v hmem
      let w : (symplecticContractHom n ℂ k).ker :=
        ⟨exteriorPower.ιMulti ℂ k u, exteriorPower_ιMulti_mem_ker_of_isotropic hk2 hiso⟩
      have hw : w ∈ wedgeLeftKernelSubspace n v k := by rw [htop]; trivial
      exact notMem_wedgeLeftSubspace_of_isotropic_avoiding hli hv_nmem
        (mem_wedgeLeftKernelSubspace_iff.mp hw)

end ClaimOneAndWedge

/-! ### 4. Claim 2 and Reducibility for `2 ≤ k ≤ n` (`Theorem \label{thm1kn}`) -/

section ClaimTwoAndGeneralK

private lemma linearIndependent_cons_of_notMem {n m : ℕ} {u : Fin m → stdSpace n ℂ}
    (hu : LinearIndependent ℂ u) {w : stdSpace n ℂ} (hw : w ∉ Submodule.span ℂ (Set.range u)) :
    LinearIndependent ℂ (Fin.cons w u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ, Fin.cons_zero] at hc
  have hc0 : c 0 = 0 := by
    by_contra hc0
    have hw_eq : w = ∑ i : Fin m, (-(c 0)⁻¹ * c i.succ) • u i := by
      have h1 : c 0 • w = -∑ i : Fin m, c i.succ • u i := eq_neg_of_add_eq_zero_left hc
      have h2 := congrArg ((c 0)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at h2
      refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [smul_smul, neg_smul, neg_mul]
    rw [hw_eq] at hw
    exact hw (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [hc0, zero_smul, zero_add] at hc
  have hc_succ : ∀ i : Fin m, c i.succ = 0 :=
    (Fintype.linearIndependent_iff.mp hu) (fun i ↦ c i.succ)
      (by simpa only [Fin.cons_succ] using hc)
  intro j
  cases j using Fin.cases with
  | zero => exact hc0
  | succ i => exact hc_succ i

private lemma exists_isotropic_extension_step {n m : ℕ} (hmn : m < n)
    (u : Fin m → stdSpace n ℂ) (hu : LinearIndependent ℂ u)
    (hiso : ∀ p q : Fin m, u p ⬝ᵥ symplecticBar n ℂ (u q) = 0) :
    ∃ u' : Fin (m + 1) → stdSpace n ℂ,
      LinearIndependent ℂ u' ∧
      (∀ p q : Fin (m + 1), u' p ⬝ᵥ symplecticBar n ℂ (u' q) = 0) ∧
      (∀ i : Fin m, u' i.succ = u i) := by
  let L : stdSpace n ℂ →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun w i ↦ u i ⬝ᵥ symplecticBar n ℂ w
      map_add' := fun w₁ w₂ ↦ by
        ext i
        rw [← sympBar_eq_symplecticBar, sympBar_add, dotProduct_add]
        simp [sympBar_eq_symplecticBar]
      map_smul' := fun c w ↦ by
        ext i
        rw [← sympBar_eq_symplecticBar, sympBar_smul, dotProduct_smul]
        simp [sympBar_eq_symplecticBar] }
  have hker_lt : m < Module.finrank ℂ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hstd : Module.finrank ℂ (stdSpace n ℂ) = 2 * n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, two_mul]
    have hrange : Module.finrank ℂ (LinearMap.range L) ≤ m :=
      (Submodule.finrank_le (LinearMap.range L)).trans_eq (by simp)
    omega
  have hspan_le : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) ≤ m := by
    classical
    calc Module.finrank ℂ (Submodule.span ℂ (Set.range u))
        ≤ (Set.range u).toFinset.card := finrank_span_le_card (Set.range u)
      _ = Fintype.card (Set.range u) := Set.toFinset_card (Set.range u)
      _ ≤ m := (Fintype.card_range_le u).trans_eq (Fintype.card_fin m)
  have hnot_le : ¬ (LinearMap.ker L ≤ Submodule.span ℂ (Set.range u)) := fun hle ↦ by
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨w, hw_ker, hw_nmem⟩ : ∃ w ∈ LinearMap.ker L, w ∉ Submodule.span ℂ (Set.range u) := by
    by_contra hall; push Not at hall
    exact hnot_le fun x hx ↦ hall x hx
  have hw_orth : ∀ i : Fin m, u i ⬝ᵥ symplecticBar n ℂ w = 0 := fun i ↦
    congrFun (LinearMap.mem_ker.mp hw_ker) i
  refine ⟨Fin.cons w u, linearIndependent_cons_of_notMem hu hw_nmem, ?_, fun i ↦ rfl⟩
  intro p q
  cases p using Fin.cases <;> cases q using Fin.cases
  · rw [← sympBar_eq_symplecticBar, dotProduct_comm, dotProduct_sympBar_self]
  · rename_i q
    rw [← sympBar_eq_symplecticBar, dotProduct_comm, dotProduct_sympBar_skew,
      dotProduct_comm, sympBar_eq_symplecticBar]
    simp only [Fin.cons_succ, Fin.cons_zero]
    rw [hw_orth q, neg_zero]
  · rename_i p
    exact hw_orth p
  · exact hiso _ _

private lemma exists_isotropic_tuple_starting_with {n : ℕ} (v : stdSpace n ℂ) (hv : v ≠ 0) :
    ∀ k : ℕ, (hk1 : 1 ≤ k) → k ≤ n →
      ∃ u : Fin k → stdSpace n ℂ,
        u ⟨0, hk1⟩ = v ∧ LinearIndependent ℂ u ∧
          ∀ p q : Fin k, u p ⬝ᵥ symplecticBar n ℂ (u q) = 0
  | 0, hk1, _ => by omega
  | 1, _, _ =>
    ⟨fun _ ↦ v, rfl, Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        fin_cases i
        exact (smul_eq_zero.mp (by simpa using hc)).resolve_right hv,
      fun _ _ ↦ by rw [← sympBar_eq_symplecticBar, dotProduct_comm, dotProduct_sympBar_self]⟩
  | m + 2, _, hmn => by
    obtain ⟨u, hu0, hli, hiso⟩ :=
      exists_isotropic_tuple_starting_with v hv (m + 1) (by omega) (by omega)
    obtain ⟨u', hli', hiso', hsucc⟩ :=
      exists_isotropic_extension_step (by omega : m + 1 < n) u hli hiso
    let e : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
    have hu'1 : u' 1 = v := by
      have h1 : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
      rw [h1, hsucc]
      exact hu0
    refine ⟨u' ∘ e, ?_, hli'.comp e e.injective, fun p q ↦ hiso' (e p) (e q)⟩
    change u' (e 0) = v
    simp [e, hu'1]

/-- **Claim 2** (`Type_H.tex:354-357`): whenever `2 ≤ k ≤ n` and `v ≠ 0`,
`W_v^k ∩ ker(θ_k)` is nonzero. -/
theorem wedgeLeftKernelSubspace_ne_bot {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {v : stdSpace n ℂ} (hv : v ≠ 0) :
    wedgeLeftKernelSubspace n v k ≠ ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨u, hu0, hli, hiso⟩ := exists_isotropic_tuple_starting_with v hv (m + 1) (by omega) hkn
  let w_pow : ⋀[ℂ]^(m + 1) (stdSpace n ℂ) := exteriorPower.ιMulti ℂ (m + 1) u
  have hw_ne : w_pow ≠ 0 := (exteriorPower.ιMulti_ne_zero_iff u).mpr hli
  have hw_ker : w_pow ∈ (symplecticContractHom n ℂ (m + 1)).ker :=
    exteriorPower_ιMulti_mem_ker_of_isotropic hk2 hiso
  have hw_wedge : w_pow ∈ wedgeLeftSubspace n v (m + 1) := by
    rw [mem_wedgeLeftSubspace_iff, Nat.succ_sub_one]
    refine ⟨(exteriorPower.ιMulti ℂ m (Fin.tail u) : ExteriorAlgebra ℂ (stdSpace n ℂ)),
      (exteriorPower.ιMulti ℂ m (Fin.tail u)).2, ?_⟩
    have hcons := congrArg
      (fun z : ⋀[ℂ]^(m + 1) (stdSpace n ℂ) ↦ (z : ExteriorAlgebra ℂ (stdSpace n ℂ)))
      (TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti v m (Fin.tail u))
    rw [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply] at hcons
    have hcons_eq : Fin.cons v (Fin.tail u) = u := by
      funext i
      cases i using Fin.cases with
      | zero => exact hu0.symm
      | succ _ => rfl
    rw [hcons_eq] at hcons
    exact hcons.symm
  intro hbot
  have hmem : (⟨w_pow, hw_ker⟩ : (symplecticContractHom n ℂ (m + 1)).ker) ∈
      wedgeLeftKernelSubspace n v (m + 1) := hw_wedge
  rw [hbot, Submodule.mem_bot] at hmem
  exact hw_ne (congrArg Subtype.val hmem)

private noncomputable def sympBarDual (n : ℕ) (u : stdSpace n ℂ) :
    Module.Dual ℂ (stdSpace n ℂ) where
  toFun w := symplecticBar n ℂ u ⬝ᵥ w
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

private noncomputable def rankOneExtOp (n : ℕ) (u : stdSpace n ℂ) :
    ExteriorAlgebra ℂ (stdSpace n ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (stdSpace n ℂ) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ u) ∘ₗ
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (stdSpace n ℂ))) (sympBarDual n u)

private lemma rankOneExtOp_one (n : ℕ) (u : stdSpace n ℂ) : rankOneExtOp n u 1 = 0 := by
  simp [rankOneExtOp]

private lemma rankOneExtOp_ι (n : ℕ) (u w : stdSpace n ℂ) :
    rankOneExtOp n u (ExteriorAlgebra.ι ℂ w) =
      ExteriorAlgebra.ι ℂ ((spRankOne n u).1 *ᵥ w) := by
  have hι : ExteriorAlgebra.ι ℂ w = CliffordAlgebra.ι (0 : QuadraticForm ℂ (stdSpace n ℂ)) w := rfl
  rw [rankOneExtOp, LinearMap.comp_apply, LinearMap.mulLeft_apply, hι,
    CliffordAlgebra.contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def,
    mulVec_spRankOne_eq, LinearMap.map_smul]
  simp [sympBarDual, sympBar_eq_symplecticBar]

private lemma rankOneExtOp_mul (n : ℕ) (u : stdSpace n ℂ)
    (x y : ExteriorAlgebra ℂ (stdSpace n ℂ)) :
    rankOneExtOp n u (x * y) = rankOneExtOp n u x * y + x * rankOneExtOp n u y := by
  simp only [rankOneExtOp, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    CliffordAlgebra.contractLeft_mul, mul_add, ← mul_assoc]
  congr 1
  have h := ExteriorAlgebra.ι_mul_eq_involute_mul u
    (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (stdSpace n ℂ))) x)
  rw [CliffordAlgebra.involute_involute] at h
  rw [h, mul_assoc]

private lemma rankOneExtOp_ιMulti (n : ℕ) (u : stdSpace n ℂ) :
    ∀ (k : ℕ) (v : Fin k → stdSpace n ℂ),
      rankOneExtOp n u (ExteriorAlgebra.ιMulti ℂ k v) =
        ∑ i : Fin k, ExteriorAlgebra.ιMulti ℂ k
          (Function.update v i ((spRankOne n u).1 *ᵥ v i))
  | 0, v => by
    have h0 : ExteriorAlgebra.ιMulti ℂ 0 v = 1 := by simp [ExteriorAlgebra.ιMulti_apply]
    rw [h0, rankOneExtOp_one]; simp
  | k + 1, v => by
    have hcons : ∀ w : Fin (k + 1) → stdSpace n ℂ,
        ExteriorAlgebra.ιMulti ℂ (k + 1) w =
          ExteriorAlgebra.ι ℂ (w 0) * ExteriorAlgebra.ιMulti ℂ k (Fin.tail w) := fun w ↦ by
      have hw := congrArg
        (fun z : ⋀[ℂ]^(k + 1) (stdSpace n ℂ) ↦ (z : ExteriorAlgebra ℂ (stdSpace n ℂ)))
        (TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti (w 0) k (Fin.tail w))
      rw [Fin.cons_self_tail, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply] at hw
      exact hw.symm
    rw [hcons v, rankOneExtOp_mul, rankOneExtOp_ι, rankOneExtOp_ιMulti n u k (Fin.tail v),
      Finset.mul_sum, Fin.sum_univ_succ]
    congr 1
    · rw [hcons]
      have htail0 : Fin.tail (Function.update v 0 ((spRankOne n u).1 *ᵥ v 0)) = Fin.tail v := by
        ext r; simp [Fin.tail]
      rw [Function.update_self, htail0]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcons]
      have h0 : Function.update v j.succ ((spRankOne n u).1 *ᵥ v j.succ) 0 = v 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have htail : Fin.tail (Function.update v j.succ ((spRankOne n u).1 *ᵥ v j.succ)) =
          Function.update (Fin.tail v) j ((spRankOne n u).1 *ᵥ Fin.tail v j) := by
        ext r; simp [Fin.tail, Function.update_apply, Fin.succ_inj]
      rw [h0, htail]

private lemma coe_spRankOne_lie_extPower {n k : ℕ} (u : stdSpace n ℂ)
    (y : ⋀[ℂ]^k (stdSpace n ℂ)) :
    ((⁅spRankOne n u, y⁆ : ⋀[ℂ]^k (stdSpace n ℂ)) : ExteriorAlgebra ℂ (stdSpace n ℂ)) =
      rankOneExtOp n u (y : ExteriorAlgebra ℂ (stdSpace n ℂ)) := by
  have hmem :
      y ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k (M := stdSpace n ℂ))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [sp_lie_ιMulti, Submodule.coe_sum]
    change ∑ i : Fin k, ExteriorAlgebra.ιMulti ℂ k _ =
      rankOneExtOp n u (ExteriorAlgebra.ιMulti ℂ k v)
    exact (rankOneExtOp_ιMulti n u k v).symm
  | zero => simp
  | add a b _ _ ha hb => rw [lie_add, Submodule.coe_add, ha, hb, Submodule.coe_add, map_add]
  | smul c a _ ha =>
    rw [lie_smul, Submodule.coe_smul_of_tower, ha, Submodule.coe_smul_of_tower, map_smul]

/-- The `r`-th weight slice defining the proper invariant submodule of
`ShenLarsson n α β (symplecticContractHom n ℂ k).ker`: `⊤` when `intToComplex r + α = 0`, and
`W_{r + α}^k ∩ ker(θ_k)` otherwise. -/
noncomputable def fundamentalKernelSlice (n k : ℕ) (α : Fin n ⊕ Fin n → ℂ)
    (r : Fin n ⊕ Fin n → ℤ) : Submodule ℂ (symplecticContractHom n ℂ k).ker :=
  if intToComplex r + α = 0 then ⊤ else wedgeLeftKernelSubspace n (intToComplex r + α) k

private lemma rankOne_shift_mem_wedgeLeftSubspace {n k : ℕ} (hk1 : 1 ≤ k)
    (s r : Fin n ⊕ Fin n → ℤ) (α : Fin n ⊕ Fin n → ℂ)
    {y : ⋀[ℂ]^k (stdSpace n ℂ)}
    (hy : (intToComplex r + α = 0) ∨ y ∈ wedgeLeftSubspace n (intToComplex r + α) k) :
    (intToComplex (sympBar s) ⬝ᵥ (intToComplex r + α)) • y +
        ⁅spRankOne n (intToComplex s), y⁆ ∈
      wedgeLeftSubspace n (intToComplex (s + r) + α) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set u : stdSpace n ℂ := intToComplex s
  set v : stdSpace n ℂ := intToComplex r + α
  have huv : intToComplex (s + r) + α = u + v := by
    dsimp only [u, v]
    rw [intToComplex_add]
    abel
  rw [huv, mem_wedgeLeftSubspace_iff, Nat.succ_sub_one]
  have hbar : intToComplex (sympBar s) ⬝ᵥ v = sympBarDual n u v := by
    dsimp only [sympBarDual, u]
    rw [intToComplex_sympBar, sympBar_eq_symplecticBar]
    rfl
  rcases hy with hv0 | hyw
  · have hbar0 : intToComplex (sympBar s) ⬝ᵥ v = 0 := by rw [hv0, dotProduct_zero]
    rw [hbar0, zero_smul, zero_add, coe_spRankOne_lie_extPower, rankOneExtOp,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, hv0, add_zero]
    exact ⟨_, TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower (sympBarDual n u) y.2, rfl⟩
  · rw [mem_wedgeLeftSubspace_iff, Nat.succ_sub_one] at hyw
    obtain ⟨z, hz, hyz⟩ := hyw
    have hcl_mem :
        ExteriorAlgebra.ι ℂ v *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (stdSpace n ℂ)))
              (sympBarDual n u) z ∈
          ⋀[ℂ]^m (stdSpace n ℂ) := by
      rcases m with _ | m'
      · rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ hz,
          mul_zero]
        exact zero_mem _
      · exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower v
          (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hz)
    refine ⟨(sympBarDual n u v) • z -
        ExteriorAlgebra.ι ℂ v *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (stdSpace n ℂ)))
            (sympBarDual n u) z,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hz) hcl_mem, ?_⟩
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, coe_spRankOne_lie_extPower,
      rankOneExtOp, LinearMap.comp_apply, LinearMap.mulLeft_apply, hyz, hbar]
    have hιv : ExteriorAlgebra.ι ℂ v = CliffordAlgebra.ι (0 : QuadraticForm ℂ (stdSpace n ℂ)) v :=
      rfl
    have hcl_mul :
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (stdSpace n ℂ)))
            (sympBarDual n u) (ExteriorAlgebra.ι ℂ v * z) =
          sympBarDual n u v • z -
            ExteriorAlgebra.ι ℂ v *
              CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (stdSpace n ℂ)))
                (sympBarDual n u) z := by
      rw [hιv, CliffordAlgebra.contractLeft_ι_mul]
    have hι_add : ExteriorAlgebra.ι ℂ (u + v) = ExteriorAlgebra.ι ℂ u + ExteriorAlgebra.ι ℂ v :=
      LinearMap.map_add (ExteriorAlgebra.ι ℂ) u v
    rw [hcl_mul, mul_sub, mul_smul_comm, ← mul_assoc, ← hιv, hι_add, add_mul, mul_sub, mul_sub,
      mul_smul_comm (sympBarDual n u v) (ExteriorAlgebra.ι ℂ u),
      mul_smul_comm (sympBarDual n u v) (ExteriorAlgebra.ι ℂ v),
      ← mul_assoc (ExteriorAlgebra.ι ℂ v), ExteriorAlgebra.ι_sq_zero, zero_mul, sub_zero,
      ← mul_assoc (ExteriorAlgebra.ι ℂ u)]
    abel

/-- Proper nonzero `HamiltonianLie n`-submodule of
`ShenLarsson n α β (symplecticContractHom n ℂ k).ker` (`2 ≤ k ≤ n`) with `r`-th slice equal to
`W_{r + α}^k ∩ ker(θ_k)` when `r + α ≠ 0` and `ker(θ_k)` when `r + α = 0`. -/
noncomputable def fundamentalKernelSubmodule (n k : ℕ) (hk1 : 1 ≤ k) (α β : Fin n ⊕ Fin n → ℂ) :
    LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β (symplecticContractHom n ℂ k).ker) :=
  shenLarssonSubmoduleOfSlices α β (fundamentalKernelSlice n k α) fun s r v hv ↦ by
    dsimp only [fundamentalKernelSlice]
    split_ifs with hsr0
    · trivial
    · have hy : intToComplex r + α = 0 ∨
          ((v : ⋀[ℂ]^k (stdSpace n ℂ)) ∈ wedgeLeftSubspace n (intToComplex r + α) k) := by
        dsimp only [fundamentalKernelSlice] at hv
        split_ifs at hv with hr0
        · exact .inl hr0
        · exact .inr hv
      have hmem := rankOne_shift_mem_wedgeLeftSubspace hk1 s r α hy
      simpa [mem_wedgeLeftKernelSubspace_iff] using hmem

@[simp] theorem mem_fundamentalKernelSubmodule_iff {n k : ℕ} {hk1 : 1 ≤ k}
    {α β : Fin n ⊕ Fin n → ℂ} {x : ShenLarsson n α β (symplecticContractHom n ℂ k).ker} :
    x ∈ fundamentalKernelSubmodule n k hk1 α β ↔
      ∀ r : Fin n ⊕ Fin n → ℤ, shenLarssonCoord x r ∈ fundamentalKernelSlice n k α r :=
  Iff.rfl

/-- Explicit description in **Case I** (`α ∉ ℤ^{2n}`): every weight slice equals
`W_r^k ∩ ker(θ_k)`. -/
theorem fundamentalKernelSlice_of_notMem_range {n k : ℕ} {α : Fin n ⊕ Fin n → ℂ}
    (hα : α ∉ Set.range intToComplex) (r : Fin n ⊕ Fin n → ℤ) :
    fundamentalKernelSlice n k α r = wedgeLeftKernelSubspace n (intToComplex r + α) k := by
  have hr : intToComplex r + α ≠ 0 := fun h0 ↦
    hα ⟨-r, by rw [intToComplex_neg]; exact neg_eq_iff_add_eq_zero.mpr (add_comm α _ ▸ h0)⟩
  simp [fundamentalKernelSlice, hr]

/-- Explicit description in **Case II** (`α = intToComplex m`): the `-m`-th slice is `⊤` and
every slice with `r ≠ -m` is `W_r^k ∩ ker(θ_k)`. -/
theorem fundamentalKernelSlice_of_eq_intToComplex {n k : ℕ} {α : Fin n ⊕ Fin n → ℂ}
    {m : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) :
    fundamentalKernelSlice n k α (-m) = ⊤ ∧
      ∀ r ≠ -m,
        fundamentalKernelSlice n k α r = wedgeLeftKernelSubspace n (intToComplex r + α) k := by
  refine ⟨?_, fun r hr ↦ ?_⟩
  · have h0 : intToComplex (-m) + α = 0 := by
      rw [hα, ← intToComplex_add, neg_add_cancel, intToComplex_zero]
    simp only [fundamentalKernelSlice, h0, ↓reduceIte]
  · have hne : intToComplex r + α ≠ 0 := fun h0 ↦ hr <| eq_neg_of_add_eq_zero_left <|
      intToComplex_injective <| by rw [intToComplex_add, ← hα, h0, intToComplex_zero]
    simp only [fundamentalKernelSlice, hne, ↓reduceIte]

private lemma exists_shift_add_ne_zero {n : ℕ} (hn : 0 < n) (α : Fin n ⊕ Fin n → ℂ) :
    ∃ r : Fin n ⊕ Fin n → ℤ, intToComplex r + α ≠ 0 := by
  by_cases hα : α = 0
  · refine ⟨Pi.single (.inl ⟨0, hn⟩) 1, ?_⟩
    subst hα
    rw [add_zero, intToComplex_single]
    intro hz
    have h0 := congrFun hz (.inl ⟨0, hn⟩)
    simp at h0
  · exact ⟨0, by simpa using hα⟩

/-- For `2 ≤ k ≤ n`, `fundamentalKernelSubmodule` is nonzero. -/
theorem fundamentalKernelSubmodule_ne_bot {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (α β : Fin n ⊕ Fin n → ℂ) :
    fundamentalKernelSubmodule n k (by omega : 1 ≤ k) α β ≠ ⊥ := by
  obtain ⟨r₀, hr₀⟩ := exists_shift_add_ne_zero (by omega : 0 < n) α
  have hne := wedgeLeftKernelSubspace_ne_bot hk2 hkn hr₀
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmem : tmulMonomial (n := n) (α := α) (β := β) w r₀ ∈
      fundamentalKernelSubmodule n k (by omega : 1 ≤ k) α β := by
    rw [mem_fundamentalKernelSubmodule_iff]
    intro r
    rw [shenLarssonCoord_tmulMonomial]
    by_cases h : r₀ = r
    · subst h; simp [fundamentalKernelSlice, hr₀, hw]
    · simp [h]
  intro hbot
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have hc := congrArg (fun x ↦ shenLarssonCoord x r₀) hmem
  simp only [shenLarssonCoord_tmulMonomial, ↓reduceIte, shenLarssonCoord_zero] at hc
  exact hw0 hc

/-- For `2 ≤ k ≤ n`, `fundamentalKernelSubmodule` is a proper submodule. -/
theorem fundamentalKernelSubmodule_ne_top {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (α β : Fin n ⊕ Fin n → ℂ) :
    fundamentalKernelSubmodule n k (by omega : 1 ≤ k) α β ≠ ⊤ := by
  obtain ⟨r₀, hr₀⟩ := exists_shift_add_ne_zero (by omega : 0 < n) α
  have hlt := wedgeLeftKernelSubspace_lt_top hk2 hkn (intToComplex r₀ + α)
  have hex : ∃ w : (symplecticContractHom n ℂ k).ker,
      w ∉ wedgeLeftKernelSubspace n (intToComplex r₀ + α) k := by
    by_contra hall; push Not at hall
    exact hlt.ne (eq_top_iff.mpr fun w _ ↦ hall w)
  obtain ⟨w, hw⟩ := hex
  intro htop
  have hmem : tmulMonomial (n := n) (α := α) (β := β) w r₀ ∈
      fundamentalKernelSubmodule n k (by omega : 1 ≤ k) α β := by
    rw [htop]; trivial
  have hslice := (mem_fundamentalKernelSubmodule_iff.mp hmem) r₀
  simp only [shenLarssonCoord_tmulMonomial, ↓reduceIte, fundamentalKernelSlice, hr₀] at hslice
  exact hw hslice

/-- For `2 ≤ k ≤ n` and all `α, β`, `ShenLarsson n α β (symplecticContractHom n ℂ k).ker` is
reducible. -/
theorem not_isIrreducible_shenLarsson_ker_symplecticContract {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (α β : Fin n ⊕ Fin n → ℂ) :
    ¬ LieModule.IsIrreducible ℂ (HamiltonianLie n)
      (ShenLarsson n α β (symplecticContractHom n ℂ k).ker) := by
  intro hirr
  rcases hirr.eq_bot_or_eq_top (fundamentalKernelSubmodule n k (by omega : 1 ≤ k) α β) with
    hb | ht
  · exact fundamentalKernelSubmodule_ne_bot hk2 hkn α β hb
  · exact fundamentalKernelSubmodule_ne_top hk2 hkn α β ht

/-- **Theorem `\label{thm1kn}`** on `V(δ_{k+1})` (`1 ≤ k + 1 ≤ n`): for every `k : Fin n` and
every `α, β : Fin n ⊕ Fin n → ℂ`, `F^{α, β}(V(δ_{k+1}))` is reducible as a
`HamiltonianLie n`-module. -/
theorem not_isIrreducible_shenLarsson_fundWeightOrZero_pos {n : ℕ} (k : Fin n)
    (α β : Fin n ⊕ Fin n → ℂ) :
    ¬ LieModule.IsIrreducible ℂ (HamiltonianLie n)
      (ShenLarsson n α β
        (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k.succ))) := by
  have hk_ge : 1 ≤ k.val + 1 := Nat.succ_le_succ (Nat.zero_le k.val)
  have hkn : k.val + 1 ≤ n := k.isLt
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  rcases Nat.eq_or_lt_of_le hk_ge with hk1 | hk2
  · have hk0 : k = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    subst hk0
    obtain ⟨e⟩ := nonempty_lieModuleEquiv_irreducibleQuotient_stdSpace n ℂ hn
    rw [fundWeightOrZero_succ, isIrreducible_iff_of_lieModuleEquiv (shenLarssonEquivOfEquiv α β e)]
    exact not_isIrreducible_shenLarsson_stdSpace hn α β
  · obtain ⟨e⟩ := nonempty_lieModuleEquiv_irreducibleQuotient_ker_symplecticContract n ℂ hk2 hkn
    have hidx : (⟨k.val + 1 - 1, by omega⟩ : Fin n) = k := Fin.ext (by simp)
    rw [hidx] at e
    rw [fundWeightOrZero_succ, isIrreducible_iff_of_lieModuleEquiv (shenLarssonEquivOfEquiv α β e)]
    exact not_isIrreducible_shenLarsson_ker_symplecticContract hk2 hkn α β

/-- Transported form of **Theorem `\label{thm1kn}`**: for any `k : Fin n` and any
`sp (Fin n) ℂ`-module `V` isomorphic to `V(δ_{k+1})`, `ShenLarsson n α β V` is reducible. -/
theorem not_isIrreducible_shenLarsson_of_equiv_fundWeightOrZero_pos {n : ℕ} (k : Fin n)
    {α β : Fin n ⊕ Fin n → ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (hV : Nonempty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k.succ))) :
    ¬ LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) := by
  rcases hV with ⟨e⟩
  rw [isIrreducible_iff_of_lieModuleEquiv (shenLarssonEquivOfEquiv α β e)]
  exact not_isIrreducible_shenLarsson_fundWeightOrZero_pos k α β

/-- Natural-number indexed form of **Theorem `\label{thm1kn}`** (`1 ≤ k ≤ n`): for any
`1 ≤ k ≤ n` and `α, β : Fin n ⊕ Fin n → ℂ`, `F^{α, β}(V(δ_k))` is reducible. -/
theorem not_isIrreducible_shenLarsson_fundWeight_nat {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (α β : Fin n ⊕ Fin n → ℂ) :
    ¬ LieModule.IsIrreducible ℂ (HamiltonianLie n)
      (ShenLarsson n α β
        (TauCeti.irreducibleQuotient (spBase n ℂ)
          (fundWeightOrZero n ℂ ⟨k, by omega⟩))) := by
  have heq : (⟨k, by omega⟩ : Fin (n + 1)) = (⟨k - 1, by omega⟩ : Fin n).succ :=
    Fin.ext (by simp; omega)
  rw [heq]
  exact not_isIrreducible_shenLarsson_fundWeightOrZero_pos ⟨k - 1, by omega⟩ α β

end ClaimTwoAndGeneralK

end Papers.arxiv_2503_00749
