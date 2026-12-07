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

public import PaperLib.Algebra.Lie.SymplecticCartan
public import Papers.arxiv_2503_00749.FundamentalExtensions
public import Papers.arxiv_2503_00749.FundamentalZero
public import Papers.arxiv_2503_00749.Irreducibility

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Irreducible

/-!
# Main Irreducibility Classification and Generalized Jet Module Construction

This module completes the formalization of Vyacheslav Futorny and Santanu Tantubay,
*Representations of Hamiltonian Lie algebras* (`arXiv:2503.00749v3`,
`Type_H.tex`), combining Theorem `\label{thm1}`, Proposition
`\label{prop1}`, and Theorem `\label{thm1kn}` into the complete irreducibility classification
(Section 1 Main Theorem, `Type_H.tex:93-100`, `Type_H.tex:367`) together with the infinite-rank
irreducible generalized jet module family of Section 2.4 (`Type_H.tex:152-153`). All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Counterexample and refutation of the literal Section 1 Main Theorem (`(ii)` omitting
   `k = 0`)**: `literal_main_theorem_counterexample` shows that for `n = 1`, `V = V(δ₀)`, and
   `α = β = 0`, `FiniteDimensional ℂ V` and `∀ k : Fin 1, IsEmpty (V ≃ V(δ_{k+1}))` hold while
   `ShenLarsson 1 0 0 V` is reducible, and `not_literal_main_theorem` refutes the literal
   Introduction statement.
2. **Repaired Main Theorem (`isIrreducible_shenLarsson_main_iff`,
   `isIrreducible_shenLarsson_iff_cases`)**: for `0 < n` and any irreducible
   `sp (Fin n) ℂ`-module `V`, `ShenLarsson n α β V` is irreducible over `HamiltonianLie n` if and
   only if either:
   - (i) `¬ FiniteDimensional ℂ V`, or
   - (ii) `FiniteDimensional ℂ V` and `V` is not isomorphic to any fundamental module `V(δ_k)`
     (`0 ≤ k ≤ n`), or
   - (iii) `V ≃ V(δ₀)` (equivalently `IsTrivial (sp (Fin n) ℂ) V ∧ finrank ℂ V = 1`) and
     `α ∉ Set.range intToComplex`.
3. **Section 2.4 generalized jet modules (`irreducible_generalizedJet_of_not_finiteDimensional`,
   `not_module_finite_shenLarsson_of_not_finiteDimensional`,
   `irreducible_generalizedJet_neg_nsmul_fundWeight`)**: whenever `¬ FiniteDimensional ℂ V`,
   `ShenLarsson n α β V` is an irreducible `IsGeneralizedJetModule n` that is free of infinite rank
   over `LaurentRing n` (hence `¬ IsJetModule n`). In particular, `L(-m • ω_i)` (`0 < m`)
   yields an explicit infinite family of irreducible non-finite-rank generalized jet modules.
4. **Joint `n = 2` domain checks**: `nonvacuity_n2_jet_irreducible` (`V(δ₁ + δ₂)`),
   `nonvacuity_n2_generalizedJet_irreducible` (`L(-δ₁)`),
   `nonvacuity_n2_fundamental_and_trivial` (`V(δ₂)`, `V(δ₀)` at `α = 0` vs `α = 1/2`), and
   `nonvacuity_n2_main_iff_joint` verify all branches of the classification on the non-degenerate
   rank-2 symplectic algebra `sp (Fin 2) ℂ`.

## Main declarations

* `Papers.arxiv_2503_00749.isDominantIntegral_fundWeightOrZero`,
  `Papers.arxiv_2503_00749.finiteDimensional_irreducibleQuotient_fundWeightOrZero`.
* `Papers.arxiv_2503_00749.literal_main_theorem_counterexample`,
  `Papers.arxiv_2503_00749.not_literal_main_theorem`: counterexample at
  `n = 1, V = V(δ₀), α = 0, β = 0` and formal refutation of literal `(ii)` omitting `k = 0`.
* `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_main_iff`,
  `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_iff_cases`: complete necessary and
  sufficient irreducibility criterion (`Main Theorem`).
* `Papers.arxiv_2503_00749.not_module_finite_shenLarsson_of_not_finiteDimensional`,
  `Papers.arxiv_2503_00749.not_isJetModule_shenLarsson_of_not_finiteDimensional`,
  `Papers.arxiv_2503_00749.irreducible_generalizedJet_of_not_finiteDimensional`,
  `Papers.arxiv_2503_00749.not_isDominantIntegral_neg_nsmul_fundWeight`,
  `Papers.arxiv_2503_00749.not_finiteDimensional_irreducibleQuotient_of_not_isDominantIntegral`,
  `Papers.arxiv_2503_00749.irreducible_generalizedJet_neg_nsmul_fundWeight`: Section 2.4
  irreducible generalized jet modules of infinite rank over `A_{2n}`.
* `Papers.arxiv_2503_00749.nonvacuity_n2_jet_irreducible`,
  `Papers.arxiv_2503_00749.nonvacuity_n2_generalizedJet_irreducible`,
  `Papers.arxiv_2503_00749.nonvacuity_n2_fundamental_and_trivial`,
  `Papers.arxiv_2503_00749.nonvacuity_n2_main_iff_joint`: rank-2 non-vacuity checks.

## Source correspondence

In `Type_H.tex` (`arXiv:2503.00749v3`):
* Section 1, Main Theorem (lines 93–100) and Section 4.2 conclusion (line 367):
  `literal_main_theorem_counterexample`, `not_literal_main_theorem`,
  `isIrreducible_shenLarsson_main_iff`, `isIrreducible_shenLarsson_iff_cases`.
* Section 2.4, finite-rank jet modules vs irreducible generalized jet modules (lines 152–153):
  `not_module_finite_shenLarsson_of_not_finiteDimensional`,
  `not_isJetModule_shenLarsson_of_not_finiteDimensional`,
  `irreducible_generalizedJet_of_not_finiteDimensional`,
  `irreducible_generalizedJet_neg_nsmul_fundWeight`.

## Formalization notes

In `Type_H.tex` lines 97–98, item `(ii)` of the Introduction's Main Theorem writes
`V ≇ V(δ_k) for 1 ≤ k ≤ n`, omitting `k = 0`. Since `V(δ₀) ≃ ℂ` is finite-dimensional and not
isomorphic to `V(δ_k)` for any `1 ≤ k ≤ n`, literal `(ii)` holds for `V = V(δ₀)` even when
`α ∈ ℤ^{2n}` (e.g., `n = 1, α = β = 0`, `literal_main_theorem_counterexample`), where
`F^{α, β}(V(δ₀))` is reducible (`not_literal_main_theorem`). Replacing `1 ≤ k ≤ n` by
`0 ≤ k ≤ n` (`Fin (n + 1)`) yields `isIrreducible_shenLarsson_main_iff`. See
`Papers/arxiv_2503_00749/README.md`.
-/

public section

namespace Papers.arxiv_2503_00749

open Matrix LieAlgebra LieModule Module LieAlgebra.Symplectic

/-! ### 1. Fundamental Weights, Literal Counterexample, and Repaired Main Theorem -/

section MainTheorem

/-- Every fundamental weight `fundWeightOrZero n ℂ k` (`0 ≤ k ≤ n`) is dominant integral with
respect to `spBase n ℂ`. -/
theorem isDominantIntegral_fundWeightOrZero (n : ℕ) (k : Fin (n + 1)) :
    TauCeti.IsDominantIntegral (spBase n ℂ) (fundWeightOrZero n ℂ k) := by
  rw [isDominantIntegral_spBase_iff_exists_sum_fundWeight]
  cases k using Fin.cases with
  | zero =>
    refine ⟨0, ?_⟩
    rw [fundWeightOrZero_zero]
    simp
  | succ j =>
    refine ⟨Pi.single j 1, ?_⟩
    rw [fundWeightOrZero_succ, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp

/-- Every fundamental `sp (Fin n) ℂ`-module `V(δ_k)` (`0 ≤ k ≤ n`) is finite-dimensional over
`ℂ`. -/
theorem finiteDimensional_irreducibleQuotient_fundWeightOrZero (n : ℕ) (k : Fin (n + 1)) :
    FiniteDimensional ℂ
      (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k)) :=
  TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral
    (isDominantIntegral_fundWeightOrZero n k)

private lemma isEmpty_equiv_fundWeightOrZero_of_not_finiteDimensional {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (sp (Fin n) ℂ) V]
    (hinf : ¬ FiniteDimensional ℂ V) (k : Fin (n + 1)) :
    IsEmpty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k)) :=
  ⟨fun e ↦ hinf <|
    have _ := finiteDimensional_irreducibleQuotient_fundWeightOrZero n k
    Module.Finite.equiv e.symm.toLinearEquiv⟩

/-- **Counterexample to the literal Section 1 Main Theorem (`Type_H.tex:93-100`)**: for `n = 1`,
`V = V(δ₀)`, and `α = β = 0`, `V` is finite-dimensional and not isomorphic to `V(δ_k)` for any
`1 ≤ k ≤ 1`, so literal condition `(ii)` holds, yet `ShenLarsson 1 0 0 V` is reducible. -/
theorem literal_main_theorem_counterexample :
    let V₀ := TauCeti.irreducibleQuotient (spBase 1 ℂ) (fundWeightOrZero 1 ℂ 0)
    FiniteDimensional ℂ V₀ ∧
      (∀ k : Fin 1, IsEmpty (V₀ ≃ₗ⁅ℂ,sp (Fin 1) ℂ⁆
        TauCeti.irreducibleQuotient (spBase 1 ℂ) (fundWeightOrZero 1 ℂ k.succ))) ∧
      ¬ LieModule.IsIrreducible ℂ (HamiltonianLie 1)
        (ShenLarsson 1 (0 : Fin 1 ⊕ Fin 1 → ℂ) 0 V₀) := by
  dsimp only
  refine ⟨finiteDimensional_irreducibleQuotient_fundWeightOrZero 1 0, fun k ↦ ?_, ?_⟩
  · fin_cases k
    refine ⟨fun e ↦ ?_⟩
    obtain ⟨e₁⟩ := cart_part_one (n := 1) (by norm_num)
    have hcomp :
        TauCeti.irreducibleQuotient (spBase 1 ℂ) (fundWeightOrZero 1 ℂ 0) ≃ₗ[ℂ] stdSpace 1 ℂ :=
      e.toLinearEquiv.trans e₁.toLinearEquiv
    have h1 : Module.finrank ℂ
        (TauCeti.irreducibleQuotient (spBase 1 ℂ) (fundWeightOrZero 1 ℂ 0)) = 1 :=
      finrank_irreducibleQuotient_fundWeightZero 1
    have h2 : Module.finrank ℂ (stdSpace 1 ℂ) = 2 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    have heq := hcomp.finrank_eq
    omega
  · rw [isIrreducible_shenLarsson_fundWeightZero_iff (by norm_num)]
    exact not_not.mpr ⟨0, intToComplex_zero⟩

/-- Formal refutation of the literal Section 1 Main Theorem (`Type_H.tex:93-100`), whose clause
`(ii)` wrote `1 ≤ k ≤ n` instead of `0 ≤ k ≤ n`. -/
theorem not_literal_main_theorem :
    ¬ (∀ (n : ℕ), 0 < n → ∀ (α β : Fin n ⊕ Fin n → ℂ)
      (V : Type) [AddCommGroup V] [Module ℂ V]
      [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
      [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V],
      LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) ↔
        (¬ FiniteDimensional ℂ V) ∨
        (FiniteDimensional ℂ V ∧
          ∀ k : Fin n, IsEmpty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
            TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k.succ))) ∨
        (LieModule.IsTrivial (sp (Fin n) ℂ) V ∧ Module.finrank ℂ V = 1 ∧
          α ∉ Set.range intToComplex)) := by
  intro h
  obtain ⟨hfd, hnot, hirr⟩ := literal_main_theorem_counterexample
  exact hirr ((h 1 (by norm_num) 0 0
    (TauCeti.irreducibleQuotient (spBase 1 ℂ) (fundWeightOrZero 1 ℂ 0))).mpr
    (.inr (.inl ⟨hfd, hnot⟩)))

/-- **Main Theorem (repaired)** (`Type_H.tex:93-100`, `Type_H.tex:367`): for `0 < n`, `α, β ∈
ℂ^{2n}`, and an irreducible `sp (Fin n) ℂ`-module `V`, `ShenLarsson n α β V` is irreducible over
`HamiltonianLie n` if and only if:
- (i) `¬ FiniteDimensional ℂ V`, or
- (ii) `FiniteDimensional ℂ V` and `V ≇ V(δ_k)` for all `0 ≤ k ≤ n`, or
- (iii) `V ≃ V(δ₀)` and `α ∉ Set.range intToComplex`. -/
theorem isIrreducible_shenLarsson_main_iff {n : ℕ} (hn : 0 < n)
    (α β : Fin n ⊕ Fin n → ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V] :
    LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) ↔
      (¬ FiniteDimensional ℂ V) ∨
      (FiniteDimensional ℂ V ∧
        ∀ k : Fin (n + 1), IsEmpty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
          TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k))) ∨
      (Nonempty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
          TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0)) ∧
        α ∉ Set.range intToComplex) := by
  constructor
  · intro hirr
    by_cases hfd : FiniteDimensional ℂ V
    · by_cases hex : ∃ k : Fin (n + 1), Nonempty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
          TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k))
      · obtain ⟨k, hk⟩ := hex
        cases k using Fin.cases with
        | zero =>
          exact .inr (.inr
            ⟨hk, (isIrreducible_shenLarsson_of_equiv_fundWeightZero_iff hn hk).mp hirr⟩)
        | succ j =>
          exact absurd hirr (not_isIrreducible_shenLarsson_of_equiv_fundWeightOrZero_pos j hk)
      · exact .inr (.inl ⟨hfd, fun k ↦ not_nonempty_iff.mp fun hk ↦ hex ⟨k, hk⟩⟩)
    · exact .inl hfd
  · rintro (hinf | ⟨_, hnot⟩ | ⟨hV, hα⟩)
    · exact isIrreducible_shenLarsson α β
        (isEmpty_equiv_fundWeightOrZero_of_not_finiteDimensional hinf)
    · exact isIrreducible_shenLarsson α β hnot
    · exact (isIrreducible_shenLarsson_of_equiv_fundWeightZero_iff hn hV).mpr hα

/-- Equivalent form of the **Main Theorem** expressing `V ≃ V(δ₀)` in `(iii)` as
`LieModule.IsTrivial (sp (Fin n) ℂ) V ∧ Module.finrank ℂ V = 1` (i.e., `V ≃ ℂ` as a trivial
`sp (Fin n) ℂ`-module). -/
theorem isIrreducible_shenLarsson_iff_cases {n : ℕ} (hn : 0 < n)
    (α β : Fin n ⊕ Fin n → ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V] :
    LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) ↔
      (¬ FiniteDimensional ℂ V) ∨
      (FiniteDimensional ℂ V ∧
        ∀ k : Fin (n + 1), IsEmpty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
          TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k))) ∨
      (LieModule.IsTrivial (sp (Fin n) ℂ) V ∧ Module.finrank ℂ V = 1 ∧
        α ∉ Set.range intToComplex) := by
  rw [isIrreducible_shenLarsson_main_iff hn α β, nonempty_equiv_fundWeightZero_iff, and_assoc]

end MainTheorem

/-! ### 2. Infinite-Rank Irreducible Generalized Jet Modules (Section 2.4) -/

section GeneralizedJetModules

private noncomputable def laurentAugment (n : ℕ) : LaurentRing n →ₗ[ℂ] ℂ :=
  (laurentMonomialBasis n).constr ℂ fun _ ↦ (1 : ℂ)

private lemma laurentAugment_laurentMonomial (n : ℕ) (r : Fin n ⊕ Fin n → ℤ) :
    laurentAugment n (laurentMonomial n r) = 1 := by
  rw [← laurentMonomialBasis_apply, laurentAugment, Module.Basis.constr_basis]

private noncomputable def shenLarssonAugment {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] :
    ShenLarsson n α β V →ₗ[ℂ] V :=
  ((TensorProduct.rid ℂ V).toLinearMap.comp (LinearMap.lTensor V (laurentAugment n))).comp
    shenLarssonEquiv.toLinearMap

private lemma shenLarssonAugment_tmulMonomial {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V) (r : Fin n ⊕ Fin n → ℤ) :
    shenLarssonAugment (n := n) (α := α) (β := β) (tmulMonomial v r) = v := by
  simp [shenLarssonAugment, laurentAugment_laurentMonomial]

private lemma shenLarssonAugment_smul {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : LaurentRing n) (x : ShenLarsson n α β V) :
    shenLarssonAugment (f • x) = laurentAugment n f • shenLarssonAugment x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp [add_smul, hf₁, hf₂]
  | single s c =>
    have hsc : AddMonoidAlgebra.single s c = c • laurentMonomial n s := by
      simp [laurentMonomial_def]
    rw [hsc]
    refine shenLarsson_induction (p := fun x ↦
      shenLarssonAugment ((c • laurentMonomial n s) • x) =
        laurentAugment n (c • laurentMonomial n s) • shenLarssonAugment x)
      (by simp) ?_
      (fun _ _ hx₁ hx₂ ↦ by rw [smul_add, map_add, hx₁, hx₂, ← smul_add, ← map_add]) x
    intro v r
    rw [smul_assoc, laurentMonomial_smul_tmulMonomial, map_smul, map_smul,
      shenLarssonAugment_tmulMonomial, shenLarssonAugment_tmulMonomial,
      laurentAugment_laurentMonomial, smul_eq_mul, mul_one]

/-- If `V` is infinite-dimensional over `ℂ`, then `ShenLarsson n α β V` is not a finitely
generated module over `LaurentRing n`. -/
theorem not_module_finite_shenLarsson_of_not_finiteDimensional {n : ℕ}
    (α β : Fin n ⊕ Fin n → ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hinf : ¬ FiniteDimensional ℂ V) :
    ¬ Module.Finite (LaurentRing n) (ShenLarsson n α β V) := by
  classical
  intro hfin
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := LaurentRing n) (M := ShenLarsson n α β V)
  have hspan_top : Submodule.span ℂ (S.image (shenLarssonAugment (n := n) (α := α) (β := β)) :
      Set V) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hx : tmulMonomial (n := n) (α := α) (β := β) v 0 ∈ Submodule.span (LaurentRing n) S := by
      rw [hS]; trivial
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨f, _, hf⟩ := hx
    have haug := congrArg (shenLarssonAugment (n := n) (α := α) (β := β)) hf
    rw [shenLarssonAugment_tmulMonomial, map_sum] at haug
    rw [← haug]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    rw [shenLarssonAugment_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ hs)))
  exact hinf (Module.Finite.of_fg_top ⟨S.image (shenLarssonAugment (n := n) (α := α) (β := β)),
    hspan_top⟩)

/-- If `V` is infinite-dimensional over `ℂ`, then `ShenLarsson n α β V` is not a finite-rank jet
module (`IsJetModule n`). -/
theorem not_isJetModule_shenLarsson_of_not_finiteDimensional {n : ℕ}
    (α β : Fin n ⊕ Fin n → ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (HamiltonianLie n) (ShenLarsson n α β V)]
    [LieModule ℂ (HamiltonianLie n) (ShenLarsson n α β V)] :
    ¬ FiniteDimensional ℂ V → ¬ IsJetModule n (ShenLarsson n α β V) :=
  fun hinf hjet ↦
    not_module_finite_shenLarsson_of_not_finiteDimensional α β hinf hjet.finite_laurent

/-- For any `i : Fin n` and `0 < m`, the weight `-(m : ℂ) • ω_i` is not dominant integral for
`spBase n ℂ`. -/
theorem not_isDominantIntegral_neg_nsmul_fundWeight {n : ℕ} (i : Fin n) {m : ℕ} (hm : 0 < m) :
    ¬ TauCeti.IsDominantIntegral (spBase n ℂ) (-(m : ℂ) • fundWeight n ℂ i) := by
  rw [isDominantIntegral_spBase_iff]
  intro h
  obtain ⟨k, hk⟩ := h i
  simp only [LinearMap.smul_apply, neg_smul, LinearMap.neg_apply, fundWeight_simpleCoroot,
    ↓reduceIte, smul_eq_mul, mul_one] at hk
  have hk_sum : ((k + m : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination -hk
  have hzero : k + m = 0 := Nat.cast_eq_zero.mp hk_sum
  omega

/-- Whenever `lam` is not dominant integral for `spBase n ℂ`, the irreducible highest-weight
module `L(lam)` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_irreducibleQuotient_of_not_isDominantIntegral {n : ℕ}
    {lam : Module.Dual ℂ (diagCartan n ℂ)}
    (hnot : ¬ TauCeti.IsDominantIntegral (spBase n ℂ) lam) :
    ¬ FiniteDimensional ℂ (TauCeti.irreducibleQuotient (spBase n ℂ) lam) := by
  rw [TauCeti.finiteDimensional_iff_isDominantIntegral_of_isHighestWeightVector
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n ℂ) lam)]
  exact hnot

/-- General Section 2.4 construction (`Type_H.tex:152-153`): for any infinite-dimensional
irreducible `sp (Fin n) ℂ`-module `V` and any `α, β : Fin n ⊕ Fin n → ℂ`,
`ShenLarsson n α β V` is an irreducible `HamiltonianLie n`-module and a generalized jet
module that is free of infinite rank over `LaurentRing n` (hence not a finite-rank jet
module). -/
theorem irreducible_generalizedJet_of_not_finiteDimensional {n : ℕ}
    (α β : Fin n ⊕ Fin n → ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    [LieModule.IsIrreducible ℂ (sp (Fin n) ℂ) V] (hinf : ¬ FiniteDimensional ℂ V) :
    IsGeneralizedJetModule n (ShenLarsson n α β V) ∧
      Module.Free (LaurentRing n) (ShenLarsson n α β V) ∧
      ¬ Module.Finite (LaurentRing n) (ShenLarsson n α β V) ∧
      ¬ IsJetModule n (ShenLarsson n α β V) ∧
      LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) :=
  ⟨inferInstance, inferInstance,
    not_module_finite_shenLarsson_of_not_finiteDimensional α β hinf,
    not_isJetModule_shenLarsson_of_not_finiteDimensional α β hinf,
    isIrreducible_shenLarsson α β
      (isEmpty_equiv_fundWeightOrZero_of_not_finiteDimensional hinf)⟩

/-- **Section 2.4 generalized jet module construction** (`Type_H.tex:152-153`): for any `i : Fin n`,
`0 < m`, and `α, β : Fin n ⊕ Fin n → ℂ`, `ShenLarsson n α β (L(-m • ω_i))` is an irreducible
`HamiltonianLie n`-module and a generalized jet module that is free of infinite rank over
`LaurentRing n` (hence not a finite-rank jet module). -/
theorem irreducible_generalizedJet_neg_nsmul_fundWeight {n : ℕ} (i : Fin n) {m : ℕ} (hm : 0 < m)
    (α β : Fin n ⊕ Fin n → ℂ) :
    let V := TauCeti.irreducibleQuotient (spBase n ℂ) (-(m : ℂ) • fundWeight n ℂ i)
    IsGeneralizedJetModule n (ShenLarsson n α β V) ∧
      Module.Free (LaurentRing n) (ShenLarsson n α β V) ∧
      ¬ Module.Finite (LaurentRing n) (ShenLarsson n α β V) ∧
      ¬ IsJetModule n (ShenLarsson n α β V) ∧
      LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) :=
  irreducible_generalizedJet_of_not_finiteDimensional α β
    (not_finiteDimensional_irreducibleQuotient_of_not_isDominantIntegral
      (not_isDominantIntegral_neg_nsmul_fundWeight i hm))

end GeneralizedJetModules

/-! ### 3. Joint Intended-Domain Non-Vacuity Checks (`n = 2`, `sp₄(ℂ)`) -/

section NonVacuity

private lemma not_equiv_fundWeightOrZero_of_two_le_sum {n : ℕ}
    {lam : Module.Dual ℂ (diagCartan n ℂ)} {a : Fin n → ℕ}
    (ha : lam = ∑ i : Fin n, (a i : ℂ) • fundWeight n ℂ i) (hge : 2 ≤ ∑ i : Fin n, a i)
    (k : Fin (n + 1)) :
    IsEmpty (TauCeti.irreducibleQuotient (spBase n ℂ) lam ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ k)) := by
  refine ⟨fun e ↦ ?_⟩
  have hlam_eq : lam = fundWeightOrZero n ℂ k :=
    (TauCeti.nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n ℂ) lam)
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n ℂ)
        (fundWeightOrZero n ℂ k))).mp ⟨e⟩
  have hsum := congrArg (fun φ : Module.Dual ℂ (diagCartan n ℂ) ↦
    ∑ i : Fin n, φ (simpleCoroot n ℂ i)) hlam_eq
  have hlhs : ∑ i : Fin n, lam (simpleCoroot n ℂ i) = ((∑ i : Fin n, a i : ℕ) : ℂ) := by
    rw [ha, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [LinearMap.sum_apply]
  rw [hlhs] at hsum
  cases k using Fin.cases with
  | zero =>
    rw [fundWeightOrZero_zero] at hsum
    simp only [LinearMap.zero_apply, Finset.sum_const_zero] at hsum
    have h0 : ∑ i : Fin n, a i = 0 := Nat.cast_eq_zero.mp hsum
    omega
  | succ j =>
    rw [fundWeightOrZero_succ] at hsum
    simp only [fundWeight_simpleCoroot, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
    have h1 : ∑ i : Fin n, a i = 1 := Nat.cast_eq_one.mp hsum
    omega

private lemma not_mem_range_intToComplex_half :
    (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 / 2 : ℂ)) ∉ Set.range intToComplex := by
  rintro ⟨m, hm⟩
  have h0 := congrFun hm (.inl 0)
  simp only [intToComplex_apply] at h0
  have hmul : ((2 * m (.inl 0) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [h0]
    norm_num
  have hz : 2 * m (.inl 0) = 1 := Int.cast_injective hmul
  omega

/-- Joint non-vacuity on `sp (Fin 2) ℂ` (`n = 2`), finite-dimensional non-fundamental jet module
`V(δ₁ + δ₂)`: for every `α, β`, `ShenLarsson 2 α β (V(δ₁ + δ₂))` is both a finite-rank
`IsJetModule 2` and an irreducible `HamiltonianLie 2`-module. -/
theorem nonvacuity_n2_jet_irreducible (α β : Fin 2 ⊕ Fin 2 → ℂ) :
    let V := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeight 2 ℂ 0 + fundWeight 2 ℂ 1)
    FiniteDimensional ℂ V ∧
      IsJetModule 2 (ShenLarsson 2 α β V) ∧
      LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V) := by
  dsimp only
  have hdom : TauCeti.IsDominantIntegral (spBase 2 ℂ) (fundWeight 2 ℂ 0 + fundWeight 2 ℂ 1) := by
    rw [isDominantIntegral_spBase_iff_exists_sum_fundWeight]
    refine ⟨![1, 1], ?_⟩
    simp [Fin.sum_univ_two]
  have hfd : FiniteDimensional ℂ
      (TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeight 2 ℂ 0 + fundWeight 2 ℂ 1)) :=
    TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hdom
  refine ⟨hfd, inferInstance, ?_⟩
  rw [isIrreducible_shenLarsson_main_iff (by norm_num)]
  refine .inr (.inl ⟨hfd, not_equiv_fundWeightOrZero_of_two_le_sum (a := ![1, 1]) ?_ ?_⟩)
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-- Joint non-vacuity on `sp (Fin 2) ℂ` (`n = 2`), infinite-dimensional module `L(-δ₁)`: for every
`α, β`, `ShenLarsson 2 α β (L(-δ₁))` is an irreducible `IsGeneralizedJetModule 2` of infinite
rank over `LaurentRing 2`. -/
theorem nonvacuity_n2_generalizedJet_irreducible (α β : Fin 2 ⊕ Fin 2 → ℂ) :
    let V := TauCeti.irreducibleQuotient (spBase 2 ℂ) (-fundWeight 2 ℂ 0)
    ¬ FiniteDimensional ℂ V ∧
      IsGeneralizedJetModule 2 (ShenLarsson 2 α β V) ∧
      ¬ IsJetModule 2 (ShenLarsson 2 α β V) ∧
      LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V) := by
  dsimp only
  have hneg : (-fundWeight 2 ℂ 0) = -((1 : ℕ) : ℂ) • fundWeight 2 ℂ 0 := by simp
  have hgen := irreducible_generalizedJet_neg_nsmul_fundWeight (n := 2) (0 : Fin 2)
    (m := 1) (by norm_num) α β
  rw [← hneg] at hgen
  have hinf : ¬ FiniteDimensional ℂ
      (TauCeti.irreducibleQuotient (spBase 2 ℂ) (-fundWeight 2 ℂ 0)) := by
    refine not_finiteDimensional_irreducibleQuotient_of_not_isDominantIntegral ?_
    rw [hneg]
    exact not_isDominantIntegral_neg_nsmul_fundWeight (0 : Fin 2) (by norm_num)
  exact ⟨hinf, hgen.1, hgen.2.2.2.1, hgen.2.2.2.2⟩

/-- Joint non-vacuity on `sp (Fin 2) ℂ` (`n = 2`) for fundamental modules `V(δ₂)` (reducible for
all `α, β`) and `V(δ₀)` (reducible at `α = 0`, irreducible at `α = 1/2`). -/
theorem nonvacuity_n2_fundamental_and_trivial (α β : Fin 2 ⊕ Fin 2 → ℂ) :
    let V₂ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 2)
    let V₀ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 0)
    (IsJetModule 2 (ShenLarsson 2 α β V₂) ∧
        ¬ LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V₂)) ∧
      (¬ LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 0 β V₀) ∧
        LieModule.IsIrreducible ℂ (HamiltonianLie 2)
          (ShenLarsson 2 (fun _ ↦ (1 / 2 : ℂ)) β V₀)) := by
  dsimp only
  have _ := finiteDimensional_irreducibleQuotient_fundWeightOrZero 2 2
  refine ⟨⟨inferInstance, not_isIrreducible_shenLarsson_fundWeightOrZero_pos (1 : Fin 2) α β⟩,
    ?_, ?_⟩
  · rw [isIrreducible_shenLarsson_fundWeightZero_iff (by norm_num)]
    exact not_not.mpr ⟨0, intToComplex_zero⟩
  · rw [isIrreducible_shenLarsson_fundWeightZero_iff (by norm_num)]
    exact not_mem_range_intToComplex_half

private lemma nonvacuity_n2_branch_ii (α β : Fin 2 ⊕ Fin 2 → ℂ) :
    let V₁ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeight 2 ℂ 0 + fundWeight 2 ℂ 1)
    LieModule.IsIrreducible ℂ (sp (Fin 2) ℂ) V₁ ∧
      FiniteDimensional ℂ V₁ ∧
      (∀ k : Fin 3, IsEmpty (V₁ ≃ₗ⁅ℂ,sp (Fin 2) ℂ⁆
        TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ k))) ∧
      IsJetModule 2 (ShenLarsson 2 α β V₁) ∧
      LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V₁) := by
  dsimp only
  obtain ⟨hfd₁, hjet₁, hirr₁⟩ := nonvacuity_n2_jet_irreducible α β
  refine ⟨inferInstance, hfd₁, ?_, hjet₁, hirr₁⟩
  exact not_equiv_fundWeightOrZero_of_two_le_sum (a := ![1, 1])
    (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two])

private lemma nonvacuity_n2_branch_i (α β : Fin 2 ⊕ Fin 2 → ℂ) :
    let V₂ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (-fundWeight 2 ℂ 0)
    LieModule.IsIrreducible ℂ (sp (Fin 2) ℂ) V₂ ∧
      ¬ FiniteDimensional ℂ V₂ ∧
      IsGeneralizedJetModule 2 (ShenLarsson 2 α β V₂) ∧
      ¬ IsJetModule 2 (ShenLarsson 2 α β V₂) ∧
      LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V₂) := by
  dsimp only
  obtain ⟨hinf₂, hgen₂, hnjet₂, hirr₂⟩ := nonvacuity_n2_generalizedJet_irreducible α β
  exact ⟨inferInstance, hinf₂, hgen₂, hnjet₂, hirr₂⟩

private lemma nonvacuity_n2_branch_iii (β : Fin 2 ⊕ Fin 2 → ℂ) :
    let V₃ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 0)
    LieModule.IsIrreducible ℂ (sp (Fin 2) ℂ) V₃ ∧
      FiniteDimensional ℂ V₃ ∧
      LieModule.IsTrivial (sp (Fin 2) ℂ) V₃ ∧
      Module.finrank ℂ V₃ = 1 ∧
      (0 : Fin 2 ⊕ Fin 2 → ℂ) ∈ Set.range intToComplex ∧
      IsJetModule 2 (ShenLarsson 2 0 β V₃) ∧
      ¬ LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 0 β V₃) ∧
      (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 / 2 : ℂ)) ∉ Set.range intToComplex ∧
      IsJetModule 2 (ShenLarsson 2 (fun _ ↦ (1 / 2 : ℂ)) β V₃) ∧
      LieModule.IsIrreducible ℂ (HamiltonianLie 2)
        (ShenLarsson 2 (fun _ ↦ (1 / 2 : ℂ)) β V₃) := by
  dsimp only
  obtain ⟨_, hnirr₃₀, hirr₃half⟩ := nonvacuity_n2_fundamental_and_trivial 0 β
  have hfd₃ : FiniteDimensional ℂ
      (TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 0)) :=
    finiteDimensional_irreducibleQuotient_fundWeightOrZero 2 0
  exact ⟨inferInstance, hfd₃, inferInstance, finrank_irreducibleQuotient_fundWeightZero 2,
    ⟨0, intToComplex_zero⟩, inferInstance, hnirr₃₀, not_mem_range_intToComplex_half,
    inferInstance, hirr₃half⟩

private lemma nonvacuity_n2_excluded_fundamental (α β : Fin 2 ⊕ Fin 2 → ℂ) :
    let V₄ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 2)
    LieModule.IsIrreducible ℂ (sp (Fin 2) ℂ) V₄ ∧
      FiniteDimensional ℂ V₄ ∧
      IsEmpty (V₄ ≃ₗ⁅ℂ,sp (Fin 2) ℂ⁆
        TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 0)) ∧
      IsJetModule 2 (ShenLarsson 2 α β V₄) ∧
      ¬ LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V₄) := by
  dsimp only
  obtain ⟨⟨hjet₄, hnirr₄⟩, _⟩ := nonvacuity_n2_fundamental_and_trivial α β
  have hfd₄ : FiniteDimensional ℂ
      (TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 2)) :=
    finiteDimensional_irreducibleQuotient_fundWeightOrZero 2 2
  have hnempty₄ : IsEmpty
      (TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 2) ≃ₗ⁅ℂ,sp (Fin 2) ℂ⁆
        TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 0)) := by
    refine ⟨fun e ↦ ?_⟩
    have hlam := (TauCeti.nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase 2 ℂ)
        (fundWeightOrZero 2 ℂ 2))
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase 2 ℂ)
        (fundWeightOrZero 2 ℂ 0))).mp ⟨e⟩
    have hev := congrArg (fun φ : Module.Dual ℂ (diagCartan 2 ℂ) ↦
      φ (simpleCoroot 2 ℂ 1)) hlam
    have h2 : fundWeightOrZero 2 ℂ 2 (simpleCoroot 2 ℂ 1) = 1 := by
      have hsucc : (2 : Fin 3) = (1 : Fin 2).succ := rfl
      rw [hsucc, fundWeightOrZero_succ, fundWeight_simpleCoroot]
      simp
    have h0 : fundWeightOrZero 2 ℂ 0 (simpleCoroot 2 ℂ 1) = 0 := by
      rw [fundWeightOrZero_zero, LinearMap.zero_apply]
    rw [h2, h0] at hev
    exact one_ne_zero hev
  exact ⟨inferInstance, hfd₄, hnempty₄, hjet₄, hnirr₄⟩

/-- Joint intended-domain non-vacuity check on `sp (Fin 2) ℂ` (`n = 2`, `0 < 2`) across all
branches of `isIrreducible_shenLarsson_main_iff`, witnessing `sp (Fin 2) ℂ`-irreducibility for
`V₁ = V(δ₁ + δ₂)` (branch `(ii)` irreducible jet module), `V₂ = L(-δ₁)` (branch `(i)`
irreducible infinite-rank generalized jet module), `V₃ = V(δ₀)` (branch `(iii)` reducible at
`α = 0` and irreducible at `α = 1/2`), and `V₄ = V(δ₂)` (excluded positive fundamental module,
reducible for all `α, β`). -/
theorem nonvacuity_n2_main_iff_joint (α β : Fin 2 ⊕ Fin 2 → ℂ) :
    let V₁ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeight 2 ℂ 0 + fundWeight 2 ℂ 1)
    let V₂ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (-fundWeight 2 ℂ 0)
    let V₃ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 0)
    let V₄ := TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 2)
    0 < 2 ∧
      (LieModule.IsIrreducible ℂ (sp (Fin 2) ℂ) V₁ ∧
        FiniteDimensional ℂ V₁ ∧
        (∀ k : Fin 3, IsEmpty (V₁ ≃ₗ⁅ℂ,sp (Fin 2) ℂ⁆
          TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ k))) ∧
        IsJetModule 2 (ShenLarsson 2 α β V₁) ∧
        LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V₁)) ∧
      (LieModule.IsIrreducible ℂ (sp (Fin 2) ℂ) V₂ ∧
        ¬ FiniteDimensional ℂ V₂ ∧
        IsGeneralizedJetModule 2 (ShenLarsson 2 α β V₂) ∧
        ¬ IsJetModule 2 (ShenLarsson 2 α β V₂) ∧
        LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V₂)) ∧
      (LieModule.IsIrreducible ℂ (sp (Fin 2) ℂ) V₃ ∧
        FiniteDimensional ℂ V₃ ∧
        LieModule.IsTrivial (sp (Fin 2) ℂ) V₃ ∧
        Module.finrank ℂ V₃ = 1 ∧
        (0 : Fin 2 ⊕ Fin 2 → ℂ) ∈ Set.range intToComplex ∧
        IsJetModule 2 (ShenLarsson 2 0 β V₃) ∧
        ¬ LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 0 β V₃) ∧
        (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 / 2 : ℂ)) ∉ Set.range intToComplex ∧
        IsJetModule 2 (ShenLarsson 2 (fun _ ↦ (1 / 2 : ℂ)) β V₃) ∧
        LieModule.IsIrreducible ℂ (HamiltonianLie 2)
          (ShenLarsson 2 (fun _ ↦ (1 / 2 : ℂ)) β V₃)) ∧
      (LieModule.IsIrreducible ℂ (sp (Fin 2) ℂ) V₄ ∧
        FiniteDimensional ℂ V₄ ∧
        IsEmpty (V₄ ≃ₗ⁅ℂ,sp (Fin 2) ℂ⁆
          TauCeti.irreducibleQuotient (spBase 2 ℂ) (fundWeightOrZero 2 ℂ 0)) ∧
        IsJetModule 2 (ShenLarsson 2 α β V₄) ∧
        ¬ LieModule.IsIrreducible ℂ (HamiltonianLie 2) (ShenLarsson 2 α β V₄)) :=
  ⟨by norm_num, nonvacuity_n2_branch_ii α β, nonvacuity_n2_branch_i α β,
    nonvacuity_n2_branch_iii β, nonvacuity_n2_excluded_fundamental α β⟩

end NonVacuity

end Papers.arxiv_2503_00749
