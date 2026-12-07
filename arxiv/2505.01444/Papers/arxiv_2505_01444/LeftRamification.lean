module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444v1, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_01444.UniquenessOfNaturalBases

import PaperLib.Algebra.EvolutionAlgebra.Automorphism
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left-Multiplication Ramification of Natural Bases

This module formalizes left-multiplication ramification from Section 4.3 (`main.tex` lines
1178–1204) of Alejandro González Nevado's *Order Structures around Evolution Algebras*
(`arXiv:2505.01444v1`) under standard Lean axioms.

## Main declarations

- **Ramification definitions (`main.tex` L1178–1180)**: `RamifiesInOneStep`,
  `RamifiesInsideSelfInOneStep`, `leftIterMul`, `RamifiesInNSteps`, `RamifiesInsideSelfInNSteps`,
  `RamifiesHomogeneouslyInNSteps`, `RamifiesHomogeneouslyInsideSelfInNSteps`.
- **Proposition L1182 & Corollaries L1192, L1202 counterexamples and diagonal repairs**:
  `cyclicMatrix_two_ramifies_counterexample`, `cyclicMatrix_two_all_naturalBases_ramify`,
  `cor1192_cyclicMatrix_two_counterexample`, `monomial_equiv_of_hasUniqueNaturalBasis`,
  `isNaturalIdempotent_of_ramifiesInsideSelfInOneStep_of_diag`, `cor1192_repaired_of_diag`,
  `cor1202_cyclicMatrix_two_zmod2_counterexample`, `cor1202_repaired_of_diag`,
  `sq_eq_one_of_forall_ramifiesInsideSelfInOneStep`,
  `diagMatrix_all_naturalBases_ramify_of_sq_eq_one`, `cor1202_repaired_diagMatrix_zmod2_witness`,
  `cor1202_repaired_diagMatrix_zmod3_witness`, `cor1202_repaired_of_diag_orbit`,
  `diagMatrix_all_naturalBases_ramify_orbit`, `cor1202_repaired_diagMatrix_rat_witness`.

## Source correspondence

- `main.tex`, Section 4.3 (lines 1178–1204):
  - Definition L1178, Proposition L1182, Corollary L1192, and Corollary L1202.

## Formalization notes

- **Proposition 98 & Corollaries 99, 100 (lines 1182–1204)**:
  `OfMatrix (cyclicMatrix 2 K)` (`e₀² = e₁, e₁² = e₀`) satisfies `2`LI and has a unique natural
  basis over every field `K`, and every natural basis `c` ramifies inside itself towards the
  natural basis `b' i = c i * c i` in one step (with every natural basis over `ℤ₂` equal to `B`
  and ramifying towards `B`), yet `A` admits no natural idempotents at all. Requiring diagonal
  squares (`∀ i, ∃ r, b i * b i = r • b i`) repairs Proposition L1182 and Corollary L1192 (yielding
  scalar natural idempotents in Corollary L1192 and literal natural idempotents in Proposition
  L1182). For Corollary L1202, quantifying over *all* natural bases `c` ramifying towards the
  unscaled fixed set `Set.range b` forces `u ^ 2 = 1` for all `u ≠ 0` (i.e., `|K| ≤ 3`, inhabited
  over `ℤ₂` and `ℤ₃`), whereas ramifying towards a scalar rescaling orbit of `b` (or `b` ramifying
  towards itself) gives the general repair valid over every field including `ℚ`, `ℝ`, and `ℂ`.
-/

public section

namespace Papers.arxiv_2505_01444

/-! ### 1. Left-multiplication ramification definitions (`main.tex` L1178–1180) -/

section RamificationDefs

/-- `B` ramifies through left multiplication via multipliers `D` towards `C` in one iteration
(`main.tex` line 1179). -/
def RamifiesInOneStep {A : Type*} [Mul A] (B D C : Set A) : Prop :=
  ∀ c ∈ C, ∃ d ∈ D, ∃ b ∈ B, c = d * b

theorem ramifiesInOneStep_def {A : Type*} [Mul A] (B D C : Set A) :
    RamifiesInOneStep B D C = (∀ c ∈ C, ∃ d ∈ D, ∃ b ∈ B, c = d * b) := by rfl

@[grind =] theorem ramifiesInOneStep_iff {A : Type*} [Mul A] (B D C : Set A) :
    RamifiesInOneStep B D C ↔ ∀ c ∈ C, ∃ d ∈ D, ∃ b ∈ B, c = d * b := Iff.rfl

/-- `B` ramifies inside itself towards `C` in one iteration (`D ⊆ B`). -/
def RamifiesInsideSelfInOneStep {A : Type*} [Mul A] (B C : Set A) : Prop :=
  RamifiesInOneStep B B C

theorem ramifiesInsideSelfInOneStep_def {A : Type*} [Mul A] (B C : Set A) :
    RamifiesInsideSelfInOneStep B C = RamifiesInOneStep B B C := by rfl

@[grind =] theorem ramifiesInsideSelfInOneStep_iff {A : Type*} [Mul A] (B C : Set A) :
    RamifiesInsideSelfInOneStep B C ↔ ∀ c ∈ C, ∃ d ∈ B, ∃ b ∈ B, c = d * b := Iff.rfl

/-- Iterated left multiplication `leftIterMul [d_n, ..., d_1] b = d_n * (... * (d_1 * b))`. -/
def leftIterMul {A : Type*} [Mul A] : List A → A → A
  | [], b => b
  | d :: ds, b => d * leftIterMul ds b

/-- `B` ramifies via left multipliers `D 0, ..., D (n - 1)` towards `C` in `n` iterations
(`c = ds (n - 1) * (... * (ds 0 * b))` with `ds i ∈ D i`). -/
def RamifiesInNSteps {A : Type*} [Mul A] (n : ℕ) (B : Set A) (D : Fin n → Set A)
    (C : Set A) : Prop :=
  ∀ c ∈ C, ∃ (ds : Fin n → A) (b : A),
    (∀ i : Fin n, ds i ∈ D i) ∧ b ∈ B ∧ c = leftIterMul (List.ofFn ds).reverse b

/-- `B` ramifies inside itself (`D_i ⊆ B`) towards `C` in `n` iterations. -/
def RamifiesInsideSelfInNSteps {A : Type*} [Mul A] (n : ℕ) (B C : Set A) : Prop :=
  ∃ D : Fin n → Set A, (∀ i : Fin n, D i ⊆ B) ∧ RamifiesInNSteps n B D C

/-- `B` ramifies homogeneously via a single multiplier set `D` towards `C` in `n` iterations. -/
def RamifiesHomogeneouslyInNSteps {A : Type*} [Mul A] (n : ℕ) (B D C : Set A) : Prop :=
  RamifiesInNSteps n B (fun _ ↦ D) C

/-- `B` ramifies homogeneously inside itself towards `C` in `n` iterations. -/
def RamifiesHomogeneouslyInsideSelfInNSteps {A : Type*} [Mul A] (n : ℕ) (B C : Set A) : Prop :=
  ∃ D ⊆ B, RamifiesHomogeneouslyInNSteps n B D C

end RamificationDefs

/-! ### 2. Counterexamples and repaired Proposition L1182 & Corollaries L1192, L1202 -/

section RamificationResults

private lemma cyclicMatrix_two_stdBasis_zero_sq (K : Type*) [Field K] :
    let M := EvolutionAlgebra.cyclicMatrix 2 K
    (EvolutionAlgebra.stdBasis M 0 : EvolutionAlgebra.OfMatrix M) *
      EvolutionAlgebra.stdBasis M 0 = EvolutionAlgebra.stdBasis M 1 := by
  intro M
  funext j
  rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_apply]
  dsimp only [M]
  rw [EvolutionAlgebra.cyclicMatrix_apply, show (0 : ZMod 2) + 1 = 1 by decide]

private lemma cyclicMatrix_two_stdBasis_one_sq (K : Type*) [Field K] :
    let M := EvolutionAlgebra.cyclicMatrix 2 K
    (EvolutionAlgebra.stdBasis M 1 : EvolutionAlgebra.OfMatrix M) *
      EvolutionAlgebra.stdBasis M 1 = EvolutionAlgebra.stdBasis M 0 := by
  intro M
  funext j
  rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_apply]
  dsimp only [M]
  rw [EvolutionAlgebra.cyclicMatrix_apply, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Universal refutation of Proposition L1182 over every field `K`: on
`A = OfMatrix (cyclicMatrix 2 K)` (`e₀² = e₁, e₁² = e₀`), the standard natural basis `B = {e₀, e₁}`
ramifies inside itself towards `B` in one step (`e₀ = e₁ * e₁`, `e₁ = e₀ * e₀`), yet `A` admits
no natural idempotents at all. -/
theorem cyclicMatrix_two_ramifies_counterexample (K : Type*) [Field K] :
    let A := EvolutionAlgebra.OfMatrix (EvolutionAlgebra.cyclicMatrix 2 K)
    let B : Set A := Set.range (EvolutionAlgebra.stdBasis (EvolutionAlgebra.cyclicMatrix 2 K))
    RamifiesInsideSelfInOneStep B B ∧ ¬ ∃ e : A, IsNaturalIdempotent K e := by
  intro A B
  classical
  let M := EvolutionAlgebra.cyclicMatrix 2 K
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have he0_sq := cyclicMatrix_two_stdBasis_zero_sq K
  have he1_sq := cyclicMatrix_two_stdBasis_one_sq K
  have hram : RamifiesInsideSelfInOneStep B B := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨EvolutionAlgebra.stdBasis M 1, ⟨1, rfl⟩,
        EvolutionAlgebra.stdBasis M 1, ⟨1, rfl⟩, he1_sq.symm⟩
    · exact ⟨EvolutionAlgebra.stdBasis M 0, ⟨0, rfl⟩,
        EvolutionAlgebra.stdBasis M 0, ⟨0, rfl⟩, he0_sq.symm⟩
  have hno_idem : ¬ ∃ e : A, IsNaturalIdempotent K e := by
    rintro ⟨e, he⟩
    rw [isNaturalIdempotent_iff, isNaturalElement_iff] at he
    rcases he with ⟨hesq, s, c, hc, i₀, hi₀⟩
    have : FiniteDimensional K A := Module.Finite.of_basis (EvolutionAlgebra.stdBasis M)
    have hfin_s : Finite s := Module.Finite.finite_basis c
    have := Fintype.ofFinite s
    have hcard_s : Fintype.card s = 2 := by
      have h1 := Module.finrank_eq_card_basis c
      have h2 : Module.finrank K A = 2 := by simp [A, EvolutionAlgebra.finrank_ofMatrix]
      omega
    let eqv : ZMod 2 ≃ s := Fintype.equivOfCardEq (by simp [hcard_s])
    let c₀ : Module.Basis (ZMod 2) K A := c.reindex eqv.symm
    have hc₀ : EvolutionAlgebra.IsNaturalBasis c₀ := fun p q hpq ↦ by
      simp only [c₀, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hc (eqv p) (eqv q) (eqv.injective.ne hpq)
    obtain ⟨σ, t, hmon⟩ :=
      EvolutionAlgebra.exists_perm_units_of_isNaturalBasis_of_isPerfect
        (EvolutionAlgebra.stdBasis M) c₀ (EvolutionAlgebra.isNaturalBasis_stdBasis M) hc₀
        (EvolutionAlgebra.isPerfect_ofMatrix_cyclicMatrix 2)
    let p₀ : ZMod 2 := eqv.symm i₀
    have he_eq : e = (t p₀ : K) • EvolutionAlgebra.stdBasis M (σ p₀) := by
      have h1 := hmon p₀; simpa [c₀, p₀, hi₀] using h1
    rw [he_eq, smul_mul_smul_comm] at hesq
    have hidx : σ p₀ = 0 ∨ σ p₀ = 1 := by
      generalize hk : σ p₀ = k; fin_cases k <;> first | exact .inl rfl | exact .inr rfl
    rcases hidx with h0 | h1
    · rw [h0, he0_sq] at hesq
      have hz : ((t p₀ : K) * (t p₀ : K)) * EvolutionAlgebra.stdBasis M 1 0 =
          (t p₀ : K) * EvolutionAlgebra.stdBasis M 0 0 := congrFun hesq 0
      rw [EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.stdBasis_apply,
        ite_eq_right h01, ite_eq_left rfl, mul_zero, mul_one] at hz
      exact (t p₀).ne_zero hz.symm
    · rw [h1, he1_sq] at hesq
      have hz : ((t p₀ : K) * (t p₀ : K)) * EvolutionAlgebra.stdBasis M 0 1 =
          (t p₀ : K) * EvolutionAlgebra.stdBasis M 1 1 := congrFun hesq 1
      rw [EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.stdBasis_apply,
        ite_eq_right h10, ite_eq_left rfl, mul_zero, mul_one] at hz
      exact (t p₀).ne_zero hz.symm
  exact ⟨hram, hno_idem⟩

/-- On `A = OfMatrix (cyclicMatrix 2 K)`, *every* natural basis `c` ramifies inside itself towards
the natural basis `b' i = c i * c i` in one step. -/
theorem cyclicMatrix_two_all_naturalBases_ramify (K : Type*) [Field K]
    {s : Set (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.cyclicMatrix 2 K))}
    (c : Module.Basis s K (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.cyclicMatrix 2 K)))
    (hc : EvolutionAlgebra.IsNaturalBasis c) :
    ∃ b' : Module.Basis s K (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.cyclicMatrix 2 K)),
      EvolutionAlgebra.IsNaturalBasis b' ∧
        Set.range b' = Set.range (fun i : s ↦ c i * c i) ∧
        RamifiesInsideSelfInOneStep (Set.range c) (Set.range b') := by
  classical
  let M := EvolutionAlgebra.cyclicMatrix 2 K
  let A := EvolutionAlgebra.OfMatrix M
  have : FiniteDimensional K A := Module.Finite.of_basis (EvolutionAlgebra.stdBasis M)
  have hfin_s : Finite s := Module.Finite.finite_basis c
  have := Fintype.ofFinite s
  have hperf : NonAssocAlgebra.IsPerfect K A := EvolutionAlgebra.isPerfect_ofMatrix_cyclicMatrix 2
  have hli : LinearIndependent K (fun i : s ↦ c i * c i) :=
    EvolutionAlgebra.linearIndependent_mul_self_of_isPerfect c hc hperf
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i : s ↦ c i * c i) := by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hli, Module.finrank_eq_card_basis c]
  let b' : Module.Basis s K A := Module.Basis.mk hli hsp
  have hcard_s : Fintype.card s = 2 := by
    rw [← Module.finrank_eq_card_basis c]
    simp [EvolutionAlgebra.finrank_ofMatrix]
  let eqv : ZMod 2 ≃ s := Fintype.equivOfCardEq (by simp [hcard_s])
  let c₀ : Module.Basis (ZMod 2) K A := c.reindex eqv.symm
  have hc₀ : EvolutionAlgebra.IsNaturalBasis c₀ := fun p q hpq ↦ by
    simp only [c₀, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hc (eqv p) (eqv q) (eqv.injective.ne hpq)
  obtain ⟨σ, t, hmon⟩ :=
    EvolutionAlgebra.exists_perm_units_of_isNaturalBasis_of_isPerfect
      (EvolutionAlgebra.stdBasis M) c₀ (EvolutionAlgebra.isNaturalBasis_stdBasis M) hc₀ hperf
  have he0_sq := cyclicMatrix_two_stdBasis_zero_sq K
  have he1_sq := cyclicMatrix_two_stdBasis_one_sq K
  have hb' : EvolutionAlgebra.IsNaturalBasis b' := by
    intro i j hij
    simp only [b', Module.Basis.mk_apply]
    let p := eqv.symm i
    let q := eqv.symm j
    have hpq : p ≠ q := eqv.symm.injective.ne hij
    have hσpq : σ p ≠ σ q := σ.injective.ne hpq
    have hci : c i = (t p : K) • EvolutionAlgebra.stdBasis M (σ p) := by
      have h1 := hmon p; simpa [c₀, p] using h1
    have hcj : c j = (t q : K) • EvolutionAlgebra.stdBasis M (σ q) := by
      have h1 := hmon q; simpa [c₀, q] using h1
    rw [hci, hcj, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]
    have hzero : (EvolutionAlgebra.stdBasis M (σ p) * EvolutionAlgebra.stdBasis M (σ p)) *
        (EvolutionAlgebra.stdBasis M (σ q) * EvolutionAlgebra.stdBasis M (σ q)) = 0 := by
      have h_zmod2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
        fin_cases x <;> first | exact .inl rfl | exact .inr rfl
      rcases h_zmod2 (σ p) with hsp' | hsp' <;> rcases h_zmod2 (σ q) with hsq' | hsq'
      · exact (hσpq (hsp'.trans hsq'.symm)).elim
      · rw [hsp', hsq', he0_sq, he1_sq]
        exact EvolutionAlgebra.isNaturalBasis_stdBasis M 1 0 (by decide)
      · rw [hsp', hsq', he1_sq, he0_sq]
        exact EvolutionAlgebra.isNaturalBasis_stdBasis M 0 1 (by decide)
      · exact (hσpq (hsp'.trans hsq'.symm)).elim
    rw [hzero, smul_zero]
  refine ⟨b', hb', ?_, ?_⟩
  · ext x; simp [b']
  · rintro _ ⟨i, rfl⟩
    exact ⟨c i, ⟨i, rfl⟩, c i, ⟨i, rfl⟩, by simp [b', Module.Basis.mk_apply]⟩

/-- Universal refutation of Corollary L1192 over every field `K`: `OfMatrix (cyclicMatrix 2 K)`
satisfies property `2`LI, has a unique natural basis, and every natural basis `c` ramifies inside
itself towards a natural basis `b'` in one iteration, yet `A` admits no natural idempotents. -/
theorem cor1192_cyclicMatrix_two_counterexample (K : Type*) [Field K] :
    let A := EvolutionAlgebra.OfMatrix (EvolutionAlgebra.cyclicMatrix 2 K)
    HasPropTwoLI K A ∧
      HasUniqueNaturalBasis K A ∧
      (∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
        ∃ b' : Module.Basis s K A, EvolutionAlgebra.IsNaturalBasis b' ∧
          Set.range b' = Set.range (fun i : s ↦ c i * c i) ∧
          RamifiesInsideSelfInOneStep (Set.range c) (Set.range b')) ∧
      ¬ ∃ e : A, IsNaturalIdempotent K e := by
  intro A
  let M := EvolutionAlgebra.cyclicMatrix 2 K
  have : FiniteDimensional K A := Module.Finite.of_basis (EvolutionAlgebra.stdBasis M)
  have he0_sq := cyclicMatrix_two_stdBasis_zero_sq K
  have he1_sq := cyclicMatrix_two_stdBasis_one_sq K
  have h2 : HasPropTwoLI K A :=
    hasPropTwoLI_of_exists_naturalBasis_twoLI (EvolutionAlgebra.stdBasis M)
      (EvolutionAlgebra.isNaturalBasis_stdBasis M) fun i j hij ↦ by
        rw [Fintype.linearIndependent_iff]
        intro a ha k
        have heq : a 0 • (EvolutionAlgebra.stdBasis M i * EvolutionAlgebra.stdBasis M i) +
            a 1 • (EvolutionAlgebra.stdBasis M j * EvolutionAlgebra.stdBasis M j) = 0 := by
          simpa [Fin.sum_univ_two] using ha
        have h_zmod2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
          fin_cases x <;> first | exact .inl rfl | exact .inr rfl
        rcases h_zmod2 i with rfl | rfl <;> rcases h_zmod2 j with rfl | rfl
        · exact (hij rfl).elim
        · rw [he0_sq, he1_sq] at heq
          have hc0 := congrFun heq 0
          have hc1 := congrFun heq 1
          rw [EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.ofMatrix_smul_apply,
            EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply,
            EvolutionAlgebra.stdBasis_apply] at hc0 hc1
          simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
            ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at hc0 hc1
          fin_cases k <;> assumption
        · rw [he1_sq, he0_sq] at heq
          have hc0 := congrFun heq 0
          have hc1 := congrFun heq 1
          rw [EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.ofMatrix_smul_apply,
            EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply,
            EvolutionAlgebra.stdBasis_apply] at hc0 hc1
          simp only [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
            ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at hc0 hc1
          fin_cases k <;> assumption
        · exact (hij rfl).elim
  have huniq : HasUniqueNaturalBasis K A :=
    hasUniqueNaturalBasis_of_isPerfect (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix M)
      (EvolutionAlgebra.isPerfect_ofMatrix_cyclicMatrix 2)
  exact ⟨h2, huniq, fun _ c hc ↦ cyclicMatrix_two_all_naturalBases_ramify K c hc,
    (cyclicMatrix_two_ramifies_counterexample K).2⟩

private noncomputable def rangeBasisEquiv {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) : ι ≃ Set.range b :=
  Equiv.ofInjective b b.injective

private noncomputable def rangeBasis {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) : Module.Basis (Set.range b) K A :=
  b.reindex (rangeBasisEquiv b)

private lemma rangeBasis_apply {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) (u : Set.range b) :
    rangeBasis b u = b ((rangeBasisEquiv b).symm u) := by
  simp [rangeBasis, Module.Basis.reindex_apply]

private lemma rangeBasis_isNaturalBasis {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] (b : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b) :
    EvolutionAlgebra.IsNaturalBasis (rangeBasis b) := by
  intro u v huv
  rw [rangeBasis_apply, rangeBasis_apply]
  exact hb _ _ ((rangeBasisEquiv b).symm.injective.ne huv)

private lemma rangeBasis_range {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) : Set.range (rangeBasis b) = Set.range b := by
  ext x; constructor
  · rintro ⟨u, rfl⟩; exact ⟨(rangeBasisEquiv b).symm u, (rangeBasis_apply b u).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨rangeBasisEquiv b i, by simp [rangeBasis_apply]⟩

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Repaired Proposition L1182: if a natural basis `b : Module.Basis ι K A` has diagonal squares
(`∀ i : ι, ∃ r : K, b i * b i = r • b i`) and `Set.range b` ramifies inside itself towards
`Set.range b` in one iteration, then every basis vector `b i` is a natural idempotent. -/
theorem isNaturalIdempotent_of_ramifiesInsideSelfInOneStep_of_diag
    {ι : Type*} (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : RamifiesInsideSelfInOneStep (Set.range b) (Set.range b)) (i : ι) :
    IsNaturalIdempotent K (b i) := by
  classical
  obtain ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, heq⟩ := hram (b i) ⟨i, rfl⟩
  have hjk : j = k := by
    by_contra hne; rw [hb j k hne] at heq; exact b.ne_zero i heq
  subst hjk
  obtain ⟨r, hr⟩ := hdiag j
  rw [hr] at heq
  have hrep := congrArg (fun z ↦ b.repr z j) heq
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hrep
  have hj_eq_i : j = i := by
    by_contra hne
    rw [Finsupp.single_eq_of_ne hne] at hrep
    rw [hrep.symm, zero_smul] at heq; exact b.ne_zero i heq
  subst hj_eq_i
  have hr1 : r = 1 := by rw [Finsupp.single_eq_same] at hrep; exact hrep.symm
  refine (isNaturalIdempotent_iff _ _).mpr ⟨?_, isNaturalElement_of_basis b hb j⟩
  rw [hr, hr1, one_smul]

/-- Repaired Corollary L1192: if a finite-dimensional evolution algebra `A` satisfies property
`2`LI, has a natural basis `b` with diagonal squares (`∀ i, ∃ r, b i * b i = r • b i`), and every
natural basis `c` ramifies inside itself towards some natural basis `b'` in one step, then `A` has
a unique natural basis and every `b i` is a nonzero scalar multiple of a natural idempotent (so `b`
rescales to a natural basis consisting of natural idempotents). -/
theorem cor1192_repaired_of_diag [FiniteDimensional K A]
    (h2 : HasPropTwoLI K A) {ι : Type*} (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : ∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
      ∃ (s' : Set A) (b' : Module.Basis s' K A), EvolutionAlgebra.IsNaturalBasis b' ∧
        RamifiesInsideSelfInOneStep (Set.range c) (Set.range b')) :
    HasUniqueNaturalBasis K A ∧
      (∀ i : ι, ∃ r : K, r ≠ 0 ∧ IsNaturalIdempotent K (r • b i)) ∧
      (∃ e : Module.Basis ι K A, EvolutionAlgebra.IsNaturalBasis e ∧
        ∀ i : ι, IsNaturalIdempotent K (e i)) := by
  classical
  have huniq : HasUniqueNaturalBasis K A :=
    hasUniqueNaturalBasis_of_hasPropTwoLI (EvolutionAlgebra.IsEvolutionAlgebra.of_basis b hb) h2
  let eB : ι ≃ Set.range b := rangeBasisEquiv b
  let c : Module.Basis (Set.range b) K A := rangeBasis b
  have hc : EvolutionAlgebra.IsNaturalBasis c := rangeBasis_isNaturalBasis b hb
  obtain ⟨s', b', hb', hram'⟩ := hram (Set.range b) c hc
  have hfin_ι : Finite ι := Module.Finite.finite_basis b
  have hfin_s' : Finite s' := Module.Finite.finite_basis b'
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite s'
  let e₁ : ι ≃ Fin (Module.finrank K A) :=
    Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b])
  let e₂ : s' ≃ Fin (Module.finrank K A) :=
    Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b'])
  let b₀ : Module.Basis (Fin (Module.finrank K A)) K A := b.reindex e₁
  let b'₀ : Module.Basis (Fin (Module.finrank K A)) K A := b'.reindex e₂
  have hb₀ : EvolutionAlgebra.IsNaturalBasis b₀ := fun p q hpq ↦ by
    simp only [b₀, Module.Basis.reindex_apply]
    exact hb _ _ (e₁.symm.injective.ne hpq)
  have hb'₀ : EvolutionAlgebra.IsNaturalBasis b'₀ := fun p q hpq ↦ by
    simp only [b'₀, Module.Basis.reindex_apply]
    exact hb' _ _ (e₂.symm.injective.ne hpq)
  obtain ⟨σ, t, hmon⟩ := huniq.2.2 b₀ b'₀ hb₀ hb'₀
  have hscalar : ∀ i : ι, ∃ r : K, r ≠ 0 ∧ IsNaturalIdempotent K (r • b i) := by
    intro i
    let k := σ.symm (e₁ i)
    have hmon_k := hmon k
    simp only [b'₀, b₀, k, Module.Basis.reindex_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply] at hmon_k
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, heq⟩ := hram' (b' (e₂.symm k)) ⟨e₂.symm k, rfl⟩
    have hc_u : c u = b (eB.symm u) := rangeBasis_apply b u
    have hc_v : c v = b (eB.symm v) := rangeBasis_apply b v
    rw [hc_u, hc_v] at heq
    have huv : eB.symm u = eB.symm v := by
      by_contra hne
      rw [hb _ _ hne] at heq
      exact b'.ne_zero (e₂.symm k) heq
    obtain ⟨d, hd⟩ := hdiag (eB.symm u)
    dsimp only [k] at heq
    rw [← huv, hd, hmon_k] at heq
    have hrep := congrArg (fun z ↦ b.repr z i) heq
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at hrep
    have hui : eB.symm u = i := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hrep
      exact (t (σ.symm (e₁ i))).ne_zero hrep
    have hdt : d = (t (σ.symm (e₁ i)) : K) := by
      rw [hui, Finsupp.single_eq_same] at hrep
      exact hrep.symm
    have hd_ne : d ≠ 0 := hdt ▸ (t (σ.symm (e₁ i))).ne_zero
    have hsq : b i * b i = d • b i := hui ▸ hd
    let bUnit : Module.Basis ι K A :=
      b.unitsSMul (fun j ↦ if j = i then Units.mk0 d⁻¹ (inv_ne_zero hd_ne) else 1)
    have hbUnit_nat : EvolutionAlgebra.IsNaturalBasis bUnit := fun p q hpq ↦ by
      simp only [bUnit, Module.Basis.unitsSMul_apply, smul_mul_smul_comm, hb p q hpq, smul_zero]
    have hbUnit_i : bUnit i = d⁻¹ • b i := by simp [bUnit, Module.Basis.unitsSMul_apply]
    refine ⟨d⁻¹, inv_ne_zero hd_ne, (isNaturalIdempotent_iff _ _).mpr
      ⟨?_, hbUnit_i ▸ isNaturalElement_of_basis bUnit hbUnit_nat i⟩⟩
    rw [smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
  choose r hr_ne hr_idem using hscalar
  let e : Module.Basis ι K A := b.unitsSMul (fun i ↦ Units.mk0 (r i) (hr_ne i))
  have he_nat : EvolutionAlgebra.IsNaturalBasis e := fun p q hpq ↦ by
    simp only [e, Module.Basis.unitsSMul_apply, smul_mul_smul_comm, hb p q hpq, smul_zero]
  refine ⟨huniq, fun i ↦ ⟨r i, hr_ne i, hr_idem i⟩, e, he_nat, fun i ↦ ?_⟩
  simpa [e, Module.Basis.unitsSMul_apply] using hr_idem i

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Under `HasUniqueNaturalBasis K A`, any natural basis `c : Module.Basis s K A` is monomially
equivalent to any given natural basis `b : Module.Basis ι K A`. -/
theorem monomial_equiv_of_hasUniqueNaturalBasis {ι s : Type*}
    (huniq : HasUniqueNaturalBasis K A)
    (b : Module.Basis ι K A) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (c : Module.Basis s K A) (hc : EvolutionAlgebra.IsNaturalBasis c) :
    ∃ (σ : ι ≃ s) (u : ι → Kˣ), ∀ i : ι, c (σ i) = (u i : K) • b i := by
  classical
  have := huniq.1
  have hfin_ι : Finite ι := Module.Finite.finite_basis b
  have hfin_s : Finite s := Module.Finite.finite_basis c
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite s
  let e₁ : Fin (Module.finrank K A) ≃ ι :=
    Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b])
  let e₂ : Fin (Module.finrank K A) ≃ s :=
    Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis c])
  obtain ⟨σ₀, t₀, hmon⟩ := huniq.2.2 (b.reindex e₁.symm) (c.reindex e₂.symm)
    (fun p q hpq ↦ by
      simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hb (e₁ p) (e₁ q) (e₁.injective.ne hpq))
    (fun p q hpq ↦ by
      simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hc (e₂ p) (e₂ q) (e₂.injective.ne hpq))
  refine ⟨e₁.symm.trans (σ₀.symm.trans e₂), fun i ↦ t₀ (σ₀.symm (e₁.symm i)), fun i ↦ ?_⟩
  have h1 := hmon (σ₀.symm (e₁.symm i))
  dsimp only
  rw [Equiv.trans_apply, Equiv.trans_apply]
  simpa [Module.Basis.reindex_apply] using h1

/-- Universal refutation of Corollary L1202 over `ℤ₂`: on `OfMatrix (cyclicMatrix 2 (ZMod 2))`,
every natural basis `c` equals `B = Set.range (stdBasis M)` and ramifies inside itself towards
`B` in one step, yet `A` admits no natural idempotents. -/
theorem cor1202_cyclicMatrix_two_zmod2_counterexample :
    let M := EvolutionAlgebra.cyclicMatrix 2 (ZMod 2)
    let A := EvolutionAlgebra.OfMatrix M
    let B : Set A := Set.range (EvolutionAlgebra.stdBasis M)
    (∀ (s : Set A) (c : Module.Basis s (ZMod 2) A), EvolutionAlgebra.IsNaturalBasis c →
      Set.range c = B ∧ RamifiesInsideSelfInOneStep (Set.range c) B) ∧
      ¬ ∃ e : A, IsNaturalIdempotent (ZMod 2) e := by
  intro M A B
  obtain ⟨_, huniq, _, hno⟩ := cor1192_cyclicMatrix_two_counterexample (ZMod 2)
  have hram_B : RamifiesInsideSelfInOneStep B B :=
    (cyclicMatrix_two_ramifies_counterexample (ZMod 2)).1
  have hC_eq_B : ∀ (s : Set A) (c : Module.Basis s (ZMod 2) A),
      EvolutionAlgebra.IsNaturalBasis c → Set.range c = B := by
    intro s c hc
    obtain ⟨σ, u, hc_eq⟩ := monomial_equiv_of_hasUniqueNaturalBasis huniq
      (EvolutionAlgebra.stdBasis M) (EvolutionAlgebra.isNaturalBasis_stdBasis M) c hc
    ext x; constructor
    · rintro ⟨j, rfl⟩
      have h1 := hc_eq (σ.symm j)
      have hu1 : u (σ.symm j) = 1 := Subsingleton.elim _ _
      rw [Equiv.apply_symm_apply, hu1, Units.val_one, one_smul] at h1
      exact ⟨σ.symm j, h1.symm⟩
    · rintro ⟨i, rfl⟩
      have h1 := hc_eq i
      have hu1 : u i = 1 := Subsingleton.elim _ _
      rw [hu1, Units.val_one, one_smul] at h1
      exact ⟨σ i, h1⟩
  exact ⟨fun s c hc ↦ ⟨hC_eq_B s c hc, (hC_eq_B s c hc).symm ▸ hram_B⟩, hno⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- Repaired Corollary L1202 (literal fixed-set ramification under diagonal squares, valid for
`|K| ≤ 3`): if a natural basis `b : Module.Basis ι K A` has diagonal squares
(`∀ i : ι, ∃ r : K, b i * b i = r • b i`) and every natural basis `c` ramifies inside itself
towards the unscaled set `Set.range b` in one step, then every `b i` is a natural idempotent.
Note that for `Nonempty ι`, quantifying `∀ c` against the unscaled set `Set.range b` restricts `K`
to `∀ u ≠ 0, u ^ 2 = 1` (`|K| ≤ 3`; see `sq_eq_one_of_forall_ramifiesInsideSelfInOneStep`). -/
theorem cor1202_repaired_of_diag {ι : Type*} (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : ∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
      RamifiesInsideSelfInOneStep (Set.range c) (Set.range b)) :
    ∀ i : ι, IsNaturalIdempotent K (b i) := by
  have hram_self : RamifiesInsideSelfInOneStep (Set.range b) (Set.range b) := by
    have h := hram (Set.range b) (rangeBasis b) (rangeBasis_isNaturalBasis b hb)
    rwa [rangeBasis_range b] at h
  exact fun i ↦ isNaturalIdempotent_of_ramifiesInsideSelfInOneStep_of_diag b hb hdiag hram_self i

/-- Collapse theorem for literal Corollary L1202: on any nonzero algebra (`[Nonempty ι]`),
requiring every natural basis `c` to ramify inside itself towards the *unscaled* fixed set
`Set.range b` under diagonal squares forces `u ^ 2 = 1` for every `u ≠ 0` (i.e., `|K| ≤ 3`),
so `cor1202_repaired_of_diag` has no nonzero models over `ℚ`, `ℝ`, or `ℂ`. -/
theorem sq_eq_one_of_forall_ramifiesInsideSelfInOneStep
    {ι : Type*} [Nonempty ι] (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : ∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
      RamifiesInsideSelfInOneStep (Set.range c) (Set.range b))
    {u : K} (hu : u ≠ 0) : u ^ 2 = 1 := by
  classical
  have hidem : ∀ i : ι, IsNaturalIdempotent K (b i) :=
    cor1202_repaired_of_diag b hb hdiag hram
  let c₀ : Module.Basis ι K A := b.unitsSMul (fun _ ↦ Units.mk0 u hu)
  have hc₀ : EvolutionAlgebra.IsNaturalBasis c₀ := fun p q hpq ↦ by
    simp only [c₀, Module.Basis.unitsSMul_apply, smul_mul_smul_comm, hb p q hpq, smul_zero]
  have hram_c := hram (Set.range c₀) (rangeBasis c₀) (rangeBasis_isNaturalBasis c₀ hc₀)
  rw [rangeBasis_range c₀] at hram_c
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, heq⟩ := hram_c (b i₀) ⟨i₀, rfl⟩
  have hjk : j = k := by
    by_contra hne
    have hmul : c₀ j * c₀ k = 0 := by
      simp only [c₀, Module.Basis.unitsSMul_apply, smul_mul_smul_comm, hb j k hne, smul_zero]
    rw [hmul] at heq
    exact b.ne_zero i₀ heq
  subst hjk
  have hsq : c₀ j * c₀ j = (u * u) • b j := by
    simp only [c₀, Module.Basis.unitsSMul_apply, smul_mul_smul_comm,
      ((isNaturalIdempotent_iff _ _).mp (hidem j)).1, Units.smul_def, Units.val_mk0]
  rw [hsq] at heq
  have hrep := congrArg (fun z ↦ b.repr z i₀) heq
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hrep
  have hji : j = i₀ := by
    by_contra hne
    rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hrep
    exact one_ne_zero hrep
  subst hji
  rw [Finsupp.single_eq_same] at hrep
  simpa [sq] using hrep.symm

/-- General-field repair of Corollary L1202 (valid over every field `K`, including `ℚ`, `ℝ`, and
`ℂ`): if a natural basis `b : Module.Basis ι K A` has diagonal squares
(`∀ i : ι, ∃ r : K, b i * b i = r • b i`) and every natural basis `c` ramifies inside itself
towards a nonzero scalar rescaling `fun i ↦ (t i : K) • b i` of `b` in one iteration, then every
`b i` rescales to a natural idempotent (so `b` rescales to a natural basis of natural idempotents).
-/
theorem cor1202_repaired_of_diag_orbit {ι : Type*} (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hdiag : ∀ i : ι, ∃ r : K, b i * b i = r • b i)
    (hram : ∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
      ∃ t : ι → Kˣ, RamifiesInsideSelfInOneStep (Set.range c)
        (Set.range fun i : ι ↦ (t i : K) • b i)) :
    (∀ i : ι, ∃ r : K, r ≠ 0 ∧ IsNaturalIdempotent K (r • b i)) ∧
      (∃ e : Module.Basis ι K A, EvolutionAlgebra.IsNaturalBasis e ∧
        ∀ i : ι, IsNaturalIdempotent K (e i)) := by
  classical
  obtain ⟨t, hram_t⟩ := hram (Set.range b) (rangeBasis b) (rangeBasis_isNaturalBasis b hb)
  rw [rangeBasis_range b] at hram_t
  have hscalar : ∀ i : ι, IsNaturalIdempotent K ((t i : K)⁻¹ • b i) := by
    intro i
    obtain ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, heq⟩ := hram_t ((t i : K) • b i) ⟨i, rfl⟩
    have hjk : j = k := by
      by_contra hne
      rw [hb j k hne] at heq
      exact (t i).ne_zero (by simpa using congrArg (fun z ↦ b.repr z i) heq)
    subst hjk
    obtain ⟨d, hd⟩ := hdiag j
    rw [hd] at heq
    have hrep := congrArg (fun z ↦ b.repr z i) heq
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at hrep
    have hji : j = i := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hrep
      exact (t i).ne_zero hrep
    subst hji
    rw [Finsupp.single_eq_same] at hrep
    have hsq : b j * b j = (t j : K) • b j := by rw [hd, ← hrep]
    let bUnit : Module.Basis ι K A :=
      b.unitsSMul (fun m ↦ if m = j then (t j)⁻¹ else 1)
    have hbUnit_nat : EvolutionAlgebra.IsNaturalBasis bUnit := fun p q hpq ↦ by
      simp only [bUnit, Module.Basis.unitsSMul_apply, smul_mul_smul_comm, hb p q hpq, smul_zero]
    have hbUnit_j : bUnit j = (t j : K)⁻¹ • b j := by
      simp [bUnit, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_inv_eq_inv_val]
    refine (isNaturalIdempotent_iff _ _).mpr
      ⟨?_, hbUnit_j ▸ isNaturalElement_of_basis bUnit hbUnit_nat j⟩
    rw [smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ (t j).ne_zero, mul_one]
  let e : Module.Basis ι K A := b.unitsSMul (fun i ↦ (t i)⁻¹)
  have he_nat : EvolutionAlgebra.IsNaturalBasis e := fun p q hpq ↦ by
    simp only [e, Module.Basis.unitsSMul_apply, smul_mul_smul_comm, hb p q hpq, smul_zero]
  refine ⟨fun i ↦ ⟨(t i : K)⁻¹, inv_ne_zero (t i).ne_zero, hscalar i⟩, e, he_nat, fun i ↦ ?_⟩
  simpa [e, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_inv_eq_inv_val] using
    hscalar i

end RamificationResults

section DiagRamificationWitnesses

/-- Over any field `K` satisfying `∀ u ≠ 0, u ^ 2 = 1` (i.e., `|K| ≤ 3`), the diagonal evolution
algebra `OfMatrix (diagMatrix (Fin n) K)` satisfies every hypothesis of
`cor1202_repaired_of_diag`. -/
theorem diagMatrix_all_naturalBases_ramify_of_sq_eq_one (n : ℕ) (K : Type*) [Field K]
    (hsq_one : ∀ u : K, u ≠ 0 → u ^ 2 = 1) :
    let M := EvolutionAlgebra.diagMatrix (Fin n) K
    let A := EvolutionAlgebra.OfMatrix M
    let b := EvolutionAlgebra.stdBasis M
    (∀ i : Fin n, ∃ r : K, b i * b i = r • b i) ∧
      (∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
        RamifiesInsideSelfInOneStep (Set.range c) (Set.range b)) ∧
      (∀ i : Fin n, IsNaturalIdempotent K (b i)) := by
  intro M A b
  have huniq : HasUniqueNaturalBasis K A := diagMatrix_hasUniqueNaturalBasis n K
  have hbi_sq : ∀ i : Fin n, b i * b i = b i := fun i ↦ by
    funext j
    rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_apply]
    by_cases hij : i = j
    · subst hij; simp [M, EvolutionAlgebra.diagMatrix_apply]
    · simp [M, EvolutionAlgebra.diagMatrix_apply, hij, Ne.symm hij]
  refine ⟨fun i ↦ ⟨1, by rw [one_smul, hbi_sq i]⟩, ?_, fun i ↦
    (isNaturalIdempotent_iff _ _).mpr
      ⟨hbi_sq i, isNaturalElement_of_basis b (EvolutionAlgebra.isNaturalBasis_stdBasis M) i⟩⟩
  intro s c hc
  obtain ⟨σ, u, hc_eq⟩ := monomial_equiv_of_hasUniqueNaturalBasis huniq
    b (EvolutionAlgebra.isNaturalBasis_stdBasis M) c hc
  rintro _ ⟨i, rfl⟩
  refine ⟨c (σ i), ⟨σ i, rfl⟩, c (σ i), ⟨σ i, rfl⟩, ?_⟩
  rw [hc_eq i, smul_mul_smul_comm, hbi_sq i]
  have hu2 : (u i : K) * (u i : K) = 1 := by
    simpa [sq] using hsq_one (u i : K) (u i).ne_zero
  rw [hu2, one_smul]

/-- Non-vacuity witness for `cor1202_repaired_of_diag` over `ℤ₂`: `OfMatrix (diagMatrix (Fin 2)
(ZMod 2))` satisfies every hypothesis of `cor1202_repaired_of_diag`. -/
theorem cor1202_repaired_diagMatrix_zmod2_witness :
    let M := EvolutionAlgebra.diagMatrix (Fin 2) (ZMod 2)
    let A := EvolutionAlgebra.OfMatrix M
    let b := EvolutionAlgebra.stdBasis M
    (∀ i : Fin 2, ∃ r : ZMod 2, b i * b i = r • b i) ∧
      (∀ (s : Set A) (c : Module.Basis s (ZMod 2) A), EvolutionAlgebra.IsNaturalBasis c →
        RamifiesInsideSelfInOneStep (Set.range c) (Set.range b)) ∧
      (∀ i : Fin 2, IsNaturalIdempotent (ZMod 2) (b i)) :=
  diagMatrix_all_naturalBases_ramify_of_sq_eq_one 2 (ZMod 2) (by decide)

/-- Non-vacuity witness for `cor1202_repaired_of_diag` over `ℤ₃`: `OfMatrix (diagMatrix (Fin 2)
(ZMod 3))` satisfies every hypothesis of `cor1202_repaired_of_diag`. -/
theorem cor1202_repaired_diagMatrix_zmod3_witness :
    let M := EvolutionAlgebra.diagMatrix (Fin 2) (ZMod 3)
    let A := EvolutionAlgebra.OfMatrix M
    let b := EvolutionAlgebra.stdBasis M
    (∀ i : Fin 2, ∃ r : ZMod 3, b i * b i = r • b i) ∧
      (∀ (s : Set A) (c : Module.Basis s (ZMod 3) A), EvolutionAlgebra.IsNaturalBasis c →
        RamifiesInsideSelfInOneStep (Set.range c) (Set.range b)) ∧
      (∀ i : Fin 2, IsNaturalIdempotent (ZMod 3) (b i)) :=
  diagMatrix_all_naturalBases_ramify_of_sq_eq_one 2 (ZMod 3) (by decide)

/-- Over **every** field `K` (including `ℚ`, `ℝ`, and `ℂ`), `OfMatrix (diagMatrix (Fin n) K)`
satisfies diagonal squares, self-ramification of `stdBasis`, and full scalar-orbit ramification
over all natural bases `c`. -/
theorem diagMatrix_all_naturalBases_ramify_orbit (n : ℕ) (K : Type*) [Field K] :
    let M := EvolutionAlgebra.diagMatrix (Fin n) K
    let A := EvolutionAlgebra.OfMatrix M
    let b := EvolutionAlgebra.stdBasis M
    (∀ i : Fin n, ∃ r : K, b i * b i = r • b i) ∧
      RamifiesInsideSelfInOneStep (Set.range b) (Set.range b) ∧
      (∀ (s : Set A) (c : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis c →
        ∃ t : Fin n → Kˣ, RamifiesInsideSelfInOneStep (Set.range c)
          (Set.range fun i : Fin n ↦ (t i : K) • b i)) ∧
      (∀ i : Fin n, IsNaturalIdempotent K (b i)) := by
  intro M A b
  have huniq : HasUniqueNaturalBasis K A := diagMatrix_hasUniqueNaturalBasis n K
  have hbi_sq : ∀ i : Fin n, b i * b i = b i := fun i ↦ by
    funext j
    rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_apply]
    by_cases hij : i = j
    · subst hij; simp [M, EvolutionAlgebra.diagMatrix_apply]
    · simp [M, EvolutionAlgebra.diagMatrix_apply, hij, Ne.symm hij]
  refine ⟨fun i ↦ ⟨1, by rw [one_smul, hbi_sq i]⟩, ?_, ?_, fun i ↦
    (isNaturalIdempotent_iff _ _).mpr
      ⟨hbi_sq i, isNaturalElement_of_basis b (EvolutionAlgebra.isNaturalBasis_stdBasis M) i⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨b i, ⟨i, rfl⟩, b i, ⟨i, rfl⟩, (hbi_sq i).symm⟩
  · intro s c hc
    obtain ⟨σ, u, hc_eq⟩ := monomial_equiv_of_hasUniqueNaturalBasis huniq
      b (EvolutionAlgebra.isNaturalBasis_stdBasis M) c hc
    refine ⟨fun i ↦ u i * u i, ?_⟩
    rintro _ ⟨i, rfl⟩
    refine ⟨c (σ i), ⟨σ i, rfl⟩, c (σ i), ⟨σ i, rfl⟩, ?_⟩
    dsimp only
    rw [hc_eq i, smul_mul_smul_comm, hbi_sq i, Units.val_mul]

/-- Concrete `ℚ` non-vacuity witness for `cor1202_repaired_of_diag_orbit` and
`isNaturalIdempotent_of_ramifiesInsideSelfInOneStep_of_diag` on `OfMatrix (diagMatrix (Fin 2) ℚ)`.
-/
theorem cor1202_repaired_diagMatrix_rat_witness :
    let M := EvolutionAlgebra.diagMatrix (Fin 2) ℚ
    let A := EvolutionAlgebra.OfMatrix M
    let b := EvolutionAlgebra.stdBasis M
    (∀ i : Fin 2, ∃ r : ℚ, b i * b i = r • b i) ∧
      RamifiesInsideSelfInOneStep (Set.range b) (Set.range b) ∧
      (∀ (s : Set A) (c : Module.Basis s ℚ A), EvolutionAlgebra.IsNaturalBasis c →
        ∃ t : Fin 2 → ℚˣ, RamifiesInsideSelfInOneStep (Set.range c)
          (Set.range fun i : Fin 2 ↦ (t i : ℚ) • b i)) ∧
      (∀ i : Fin 2, IsNaturalIdempotent ℚ (b i)) :=
  diagMatrix_all_naturalBases_ramify_orbit 2 ℚ

end DiagRamificationWitnesses

end Papers.arxiv_2505_01444
