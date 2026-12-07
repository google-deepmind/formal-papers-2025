module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15074.AutomataFiltering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automata-Transformer Semantics of `ReDiP` (Section 4, Lemma 3, Theorem 1, Example 3)

This module formalizes Section 4 (`main.tex:792-1100`) of Geißler & Winkler (`arXiv:2509.15074`):

* **Table 2 (`tab:semantics`, `main.tex:820-830`)**: `evalProg P A`, the inductive PGA
  transformer semantics `⟦P⟧(𝒜)` for loop-free `ReDiP` programs.
* **Lemma 3 (`thm:endofunction`, `main.tex:801-807`)**: `evalProg_isNormalized`,
  `evalProg_mass_le`, and `evalProg_isPGA`, showing `⟦P⟧` is an endofunction on normalized PGAs.
* Exact coefficient equations `coeff_evalProg_*` characterizing `‖⟦P⟧(𝒜)‖(σ)` for every `ReDiP`
  instruction (used both for Example 3 and for Theorem 2 in `OperationalSemantics.lean`).
* **Theorem 1 (`thm:complexity-semantics`, `main.tex:1088-1097`)**:
  * `complexity_literal_false`: disproof of the literal `n^{|P|η}` asymptotic bound (even for
    positive-size normalized proper PGAs and `maxConst ≥ 2`), since `ℬ_{X < n}` has `n + 1` states.
  * `complexity_semantics`: repaired uniform complexity bound
    `|Q(⟦P⟧(𝒜))| + |⟦P⟧(𝒜)| ≤ (|Q(𝒜)| + |𝒜|) · (13 · S_D · (n + 1)^η)^{|P|}`.
* **Example 3 (`ex:semanticsMotivating`, `fig:motivatingExample`, `main.tex:448-510, 1058-1078`)**:
  exact posterior mass `11 / 40` and normalized high-risk posterior probability `2 / 11`.
-/

public section

namespace Papers.arxiv_2509_15074

open scoped ENNReal NNReal BigOperators

/-! ### Table 2: Inductive PGA Semantics `⟦P⟧(𝒜)` -/

/-- Table 2 (`tab:semantics`, `main.tex:820-830`): inductive translation from a prior normalized
PGA `A` and a loop-free `ReDiP` program `P` to the unnormalized posterior PGA `⟦P⟧(A)`. -/
@[expose] noncomputable def evalProg {V : Type} [DecidableEq V] :
    ReDiP V → FinLinAut V → FinLinAut V
  | .assignZero X, A => A.labelSubsOne X
  | .incrConst X n, A => A.concat (diracPGA n X)
  | .incrDist X D, A => A.concat (D.onVar X)
  | .incrVar X Y, A => A.transSubst Y (FinLinAut.twoStepAut Y X)
  | .incrIID X D Y, A => A.transSubst Y (FinLinAut.iidGadget Y X D)
  | .coinFlip P₁ p _ P₂, A =>
      FinLinAut.weightedUnion (evalProg P₁ A) (evalProg P₂ A) p (1 - p)
  | .ite φ P₁ P₂, A =>
      FinLinAut.weightedUnion
        (evalProg P₁ (A.prodDFA (guardDFA φ)))
        (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))) 1 1
  | .decr X, A => A.decrAut X
  | .observe φ, A => A.prodDFA (guardDFA φ)
  | .seq P₁ P₂, A => evalProg P₂ (evalProg P₁ A)

/-! ### Lemma 3 (`thm:endofunction`): Endofunction on Normalized PGAs -/

section SemanticsCore

variable {V : Type} [DecidableEq V]

/-- `evalProg P` preserves automaton normalization (`main.tex:803`). -/
theorem evalProg_isNormalized (P : ReDiP V) {A : FinLinAut V} (hA : A.IsNormalized) :
    (evalProg P A).IsNormalized := by
  induction P generalizing A with
  | assignZero X => exact FinLinAut.labelSubsOne_isNormalized hA X
  | incrConst X n => exact FinLinAut.concat_isNormalized hA (diracPGA_isNormalized n X)
  | incrDist X D => exact FinLinAut.concat_isNormalized hA (D.onVar_isNormalized X)
  | incrVar X Y =>
    exact FinLinAut.transSubst_isNormalized hA Y (FinLinAut.twoStepAut Y X)
  | incrIID X D Y =>
    exact FinLinAut.transSubst_isNormalized hA Y (FinLinAut.iidGadget Y X D)
  | coinFlip P₁ p hp P₂ ih₁ ih₂ =>
    exact FinLinAut.weightedUnion_isNormalized (ih₁ hA) (ih₂ hA) p (1 - p)
  | ite φ P₁ P₂ ih₁ ih₂ =>
    exact FinLinAut.weightedUnion_isNormalized
      (ih₁ (FinLinAut.prodDFA_isNormalized hA (guardDFA φ)))
      (ih₂ (FinLinAut.prodDFA_isNormalized hA (guardDFA (.not φ)))) 1 1
  | decr X => exact FinLinAut.decrAut_isNormalized hA X
  | observe φ => exact FinLinAut.prodDFA_isNormalized hA (guardDFA φ)
  | seq P₁ P₂ ih₁ ih₂ => exact ih₂ (ih₁ hA)

/-- `evalProg P` is non-increasing on total probability mass for normalized automata
(`main.tex:798-807`). -/
theorem evalProg_mass_le (P : ReDiP V) {A : FinLinAut V} (hA : A.IsNormalized) :
    (evalProg P A).mass ≤ A.mass := by
  induction P generalizing A with
  | assignZero X =>
    exact (FinLinAut.labelSubsOne_mass hA X).le
  | incrConst X n =>
    dsimp only [evalProg]
    rw [FinLinAut.concat_mass hA (diracPGA_isNormalized n X), diracPGA_mass, mul_one]
  | incrDist X D =>
    dsimp only [evalProg]
    rw [FinLinAut.concat_mass hA (D.onVar_isNormalized X), D.onVar_mass, mul_one]
  | incrVar X Y =>
    exact (FinLinAut.transSubst_mass hA (FinLinAut.twoStepAut_isNormalized Y X)
      (FinLinAut.twoStepAut_mass Y X) Y).le
  | incrIID X D Y =>
    exact (FinLinAut.transSubst_mass hA (FinLinAut.iidGadget_isNormalized Y X D)
      (FinLinAut.iidGadget_mass Y X D) Y).le
  | coinFlip P₁ p hp P₂ ih₁ ih₂ =>
    dsimp only [evalProg]
    rw [FinLinAut.weightedUnion_mass]
    calc (p : ℝ≥0∞) * (evalProg P₁ A).mass + ((1 - p : ℝ≥0) : ℝ≥0∞) * (evalProg P₂ A).mass
        ≤ (p : ℝ≥0∞) * A.mass + ((1 - p : ℝ≥0) : ℝ≥0∞) * A.mass := by
          gcongr
          · exact ih₁ hA
          · exact ih₂ hA
      _ = ((p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞)) * A.mass := (add_mul _ _ _).symm
      _ = 1 * A.mass := by
          rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
      _ = A.mass := one_mul _
  | ite φ P₁ P₂ ih₁ ih₂ =>
    dsimp only [evalProg]
    rw [FinLinAut.weightedUnion_mass, ENNReal.coe_one, one_mul, one_mul]
    calc (evalProg P₁ (A.prodDFA (guardDFA φ))).mass +
          (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).mass
        ≤ (A.prodDFA (guardDFA φ)).mass + (A.prodDFA (guardDFA (.not φ))).mass := by
          gcongr
          · exact ih₁ (FinLinAut.prodDFA_isNormalized hA _)
          · exact ih₂ (FinLinAut.prodDFA_isNormalized hA _)
      _ = A.mass := FinLinAut.prodDFA_guard_compl_mass hA φ
  | decr X =>
    exact (FinLinAut.decrAut_mass hA X).le
  | observe φ =>
    exact FinLinAut.prodDFA_mass_le hA (guardDFA φ)
      (fun _ _ huv => dfaModelsGuard_perm_closed (guardDFA_modelsGuard φ) huv)
  | seq P₁ P₂ ih₁ ih₂ =>
    exact (ih₂ (evalProg_isNormalized P₁ hA)).trans (ih₁ hA)

/-- Lemma 3 (`thm:endofunction`, `main.tex:801-807`): for every `ReDiP` program `P`, `evalProg P`
is an endofunction on the set of normalized PGAs over `V`. -/
theorem evalProg_isPGA (P : ReDiP V) {A : FinLinAut V} (hNorm : A.IsNormalized) (hPGA : A.IsPGA) :
    (evalProg P A).IsNormalized ∧ (evalProg P A).IsPGA :=
  ⟨evalProg_isNormalized P hNorm, (evalProg_mass_le P hNorm).trans hPGA⟩

/-! ### Exact Coefficient Semantics of Every `ReDiP` Instruction -/

/-- Exact coefficients of `(D.onVar X).behavior`. -/
theorem coeff_onVar_behavior (D : DistPGA) (X : V) (τ : V →₀ ℕ) :
    MvPowerSeries.coeff τ (D.onVar X).behavior =
      if τ = Finsupp.single X (τ X) then D.prob (τ X) else 0 := by
  have hinj : Function.Injective (fun _ : Unit => X) := fun () () _ => rfl
  by_cases hτ : τ = Finsupp.single X (τ X)
  · rw [show (if τ = Finsupp.single X (τ X) then D.prob (τ X) else 0) = D.prob (τ X) by
      split_ifs; rfl]
    have hmap : Finsupp.mapDomain (fun _ : Unit => X) (Finsupp.single () (τ X)) = τ :=
      Finsupp.mapDomain_single.trans hτ.symm
    calc MvPowerSeries.coeff τ (D.onVar X).behavior
        = MvPowerSeries.coeff (Finsupp.mapDomain (fun _ : Unit => X) (Finsupp.single () (τ X)))
            (FinLinAut.mapVars (fun _ : Unit => X) D.aut).behavior := by rw [hmap]; rfl
      _ = D.prob (τ X) :=
          FinLinAut.coeff_mapVars_behavior_of_injective hinj D.aut (Finsupp.single () (τ X))
  · simp only [hτ, ite_false]
    refine FinLinAut.coeff_mapVars_behavior_of_not_mem hinj D.aut fun μ hμ => hτ ?_
    have hμ_eq : μ = Finsupp.single () (μ ()) := Finsupp.ext fun u => by cases u; simp
    rw [hμ_eq, Finsupp.mapDomain_single] at hμ
    rw [← hμ, Finsupp.single_eq_same]

/-- Coefficient formula for `X := 0` (`§4.1`). -/
theorem coeff_evalProg_assignZero {A : FinLinAut V} (hA : A.IsNormalized) (X : V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.assignZero X) A).behavior =
      if σ X = 0 then ∑' k : ℕ, MvPowerSeries.coeff (σ + Finsupp.single X k) A.behavior else 0 := by
  dsimp only [evalProg]
  rw [FinLinAut.labelSubsOne_behavior hA X, coeff_substVar_one]

/-- Coefficient formula for `X += n` (`§4.2`). -/
theorem coeff_evalProg_incrConst {A : FinLinAut V} (hA : A.IsNormalized) (X : V) (n : ℕ)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.incrConst X n) A).behavior =
      if n ≤ σ X then MvPowerSeries.coeff (σ - Finsupp.single X n) A.behavior else 0 := by
  dsimp only [evalProg]
  rw [FinLinAut.concat_behavior hA (diracPGA_isNormalized n X), diracPGA_behavior,
    MvPowerSeries.coeff_mul]
  by_cases hle : n ≤ σ X
  · simp only [hle, ite_true]
    have hsub : (σ - Finsupp.single X n) + Finsupp.single X n = σ := by
      ext Y
      by_cases hY : Y = X
      · subst hY; simp; omega
      · simp [Finsupp.single_eq_of_ne hY]
    rw [Finset.sum_eq_single (σ - Finsupp.single X n, Finsupp.single X n)]
    · simp [MvPowerSeries.coeff_X_pow]
    · intro p hp hne
      rw [MvPowerSeries.coeff_X_pow]
      have hp2 : p.2 ≠ Finsupp.single X n := by
        intro h2
        apply hne
        have hsum : p.1 + p.2 = σ := Finset.mem_antidiagonal.mp hp
        rw [h2, ← hsub] at hsum
        exact Prod.ext (add_right_cancel hsum) h2
      simp [hp2]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr hsub) h
  · simp only [hle, ite_false]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPowerSeries.coeff_X_pow]
    have hp2 : p.2 ≠ Finsupp.single X n := by
      intro h2
      have hsum : p.1 + p.2 = σ := Finset.mem_antidiagonal.mp hp
      have hX := DFunLike.congr_fun hsum X
      rw [Finsupp.add_apply, h2, Finsupp.single_eq_same] at hX
      omega
    simp [hp2]

/-- Coefficient formula for `skip` (`X += 0`). -/
theorem coeff_evalProg_skip {A : FinLinAut V} (hA : A.IsNormalized) (X : V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (ReDiP.skip X) A).behavior =
      MvPowerSeries.coeff σ A.behavior := by
  rw [ReDiP.skip_eq, coeff_evalProg_incrConst hA]
  simp

/-- Coefficient formula for `X += D` (`§4.2`). -/
theorem coeff_evalProg_incrDist {A : FinLinAut V} (hA : A.IsNormalized) (X : V) (D : DistPGA)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.incrDist X D) A).behavior =
      ∑' k : ℕ, if k ≤ σ X then
        MvPowerSeries.coeff (σ - Finsupp.single X k) A.behavior * D.prob k
      else 0 := by
  dsimp only [evalProg]
  rw [FinLinAut.concat_behavior hA (D.onVar_isNormalized X), MvPowerSeries.coeff_mul]
  have htsum : (∑' k : ℕ, if k ≤ σ X then
        MvPowerSeries.coeff (σ - Finsupp.single X k) A.behavior * D.prob k else 0) =
      ∑ k ∈ Finset.range (σ X + 1),
        MvPowerSeries.coeff (σ - Finsupp.single X k) A.behavior * D.prob k := by
    rw [tsum_eq_sum (s := Finset.range (σ X + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ σ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [hle]
    · intro k hk
      have hnot : ¬ k ≤ σ X := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [hnot]
  rw [htsum]
  let g : ℕ → (V →₀ ℕ) × (V →₀ ℕ) := fun k => (σ - Finsupp.single X k, Finsupp.single X k)
  let S : Finset ((V →₀ ℕ) × (V →₀ ℕ)) := (Finset.range (σ X + 1)).image g
  have hsub_add : ∀ k : ℕ, k ≤ σ X → (σ - Finsupp.single X k) + Finsupp.single X k = σ := by
    intro k hk
    ext Y
    by_cases hY : Y = X
    · subst hY; simp; omega
    · simp [Finsupp.single_eq_of_ne hY]
  have hS_sub : S ⊆ Finset.antidiagonal σ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    exact Finset.mem_antidiagonal.mpr (hsub_add k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hzero_out : ∀ p ∈ Finset.antidiagonal σ, p ∉ S →
      MvPowerSeries.coeff p.1 A.behavior * MvPowerSeries.coeff p.2 (D.onVar X).behavior = 0 := by
    intro p hp hpS
    rw [coeff_onVar_behavior]
    have hne : p.2 ≠ Finsupp.single X (p.2 X) := by
      intro h2
      apply hpS
      have hsum : p.1 + p.2 = σ := Finset.mem_antidiagonal.mp hp
      have hle : p.2 X ≤ σ X := by
        have hX := DFunLike.congr_fun hsum X
        rw [Finsupp.add_apply] at hX
        omega
      have hp1 : p.1 = σ - Finsupp.single X (p.2 X) := by
        rw [h2, ← hsub_add (p.2 X) hle] at hsum
        exact add_right_cancel hsum
      exact Finset.mem_image.mpr
        ⟨p.2 X, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), Prod.ext hp1.symm h2.symm⟩
    simp [hne]
  rw [← Finset.sum_subset hS_sub hzero_out]
  rw [Finset.sum_image (fun k₁ _ k₂ _ h => by
    have h2 : Finsupp.single X k₁ = Finsupp.single X k₂ := congrArg Prod.snd h
    simpa using DFunLike.congr_fun h2 X)]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [g]
  rw [coeff_onVar_behavior]
  simp

/-- Coefficient formula for `X += Y` (`§4.3`). -/
theorem coeff_evalProg_incrVar {A : FinLinAut V} (hA : A.IsNormalized) (X Y : V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.incrVar X Y) A).behavior =
      ∑' τ : V →₀ ℕ, if τ + Finsupp.single X (τ Y) = σ then
        MvPowerSeries.coeff τ A.behavior
      else 0 := by
  dsimp only [evalProg]
  rw [FinLinAut.transSubst_behavior hA (FinLinAut.twoStepAut_isNormalized Y X) Y,
    FinLinAut.twoStepAut_behavior, coeff_substVar_incrVar]

/-- Coefficient formula for `{P₁}[p]{P₂}` (`§4.4`). -/
theorem coeff_evalProg_coinFlip (P₁ P₂ : ReDiP V) (p : ℝ≥0) (hp : p ≤ 1) (A : FinLinAut V)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.coinFlip P₁ p hp P₂) A).behavior =
      (p : ℝ≥0∞) * MvPowerSeries.coeff σ (evalProg P₁ A).behavior +
        ((1 - p : ℝ≥0) : ℝ≥0∞) * MvPowerSeries.coeff σ (evalProg P₂ A).behavior := by
  dsimp only [evalProg]
  rw [FinLinAut.weightedUnion_behavior (evalProg P₁ A) (evalProg P₂ A) p (1 - p), map_add,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]

/-- Coefficient formula for `if (φ) {P₁} else {P₂}` (`§4.5`). -/
theorem coeff_evalProg_ite (φ : Guard V) (P₁ P₂ : ReDiP V) (A : FinLinAut V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.ite φ P₁ P₂) A).behavior =
      MvPowerSeries.coeff σ (evalProg P₁ (A.prodDFA (guardDFA φ))).behavior +
        MvPowerSeries.coeff σ (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).behavior := by
  dsimp only [evalProg]
  rw [FinLinAut.weightedUnion_behavior (evalProg P₁ (A.prodDFA (guardDFA φ)))
      (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))) 1 1,
    map_add, ENNReal.coe_one, map_one, one_mul, one_mul]

/-- Coefficient formula for `X--` (`§4.5`). -/
theorem coeff_evalProg_decr {A : FinLinAut V} (hA : A.IsNormalized) (X : V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.decr X) A).behavior =
      if σ X = 0 then
        MvPowerSeries.coeff σ A.behavior + MvPowerSeries.coeff (σ + Finsupp.single X 1) A.behavior
      else
        MvPowerSeries.coeff (σ + Finsupp.single X 1) A.behavior :=
  FinLinAut.decrAut_coeff_behavior hA X σ

/-- Coefficient formula for `observe φ` (`§4.6`). -/
theorem coeff_evalProg_observe {A : FinLinAut V} (hA : A.IsNormalized) (φ : Guard V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.observe φ) A).behavior = by
      classical
      exact if φ.eval σ then MvPowerSeries.coeff σ A.behavior else 0 :=
  FinLinAut.prodDFA_guard_coeff_behavior hA (guardDFA_modelsGuard φ) σ

/-- Coefficient formula for `P₁ ; P₂`. -/
theorem coeff_evalProg_seq (P₁ P₂ : ReDiP V) (A : FinLinAut V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg (.seq P₁ P₂) A).behavior =
      MvPowerSeries.coeff σ (evalProg P₂ (evalProg P₁ A)).behavior := rfl

/-! ### Theorem 1 (`thm:complexity-semantics`): Disproof of Literal Bound & Sharp Repair -/

omit [DecidableEq V] in
/-- Exact transition count of `diracPGA n X`: `|𝒜_{Dirac_X(n)}| = n`. -/
theorem diracPGA_size (n : ℕ) (X : V) : (diracPGA n X).size = n := by
  classical
  rw [FinLinAut.size_eq_card]
  change (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
      ((diracPGA n X).trans p.1 p.2).weight ≠ 0).card = n
  calc (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
          ((diracPGA n X).trans p.1 p.2).weight ≠ 0).card
      = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun p hp => ⟨p.1.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [diracPGA_trans] at hp
            split_ifs at hp with h
            · omega
            · simp at hp⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          rw [diracPGA_trans] at hp₁ hp₂
          have h1 : q₁.1 + 1 = r₁.1 := by
            split_ifs at hp₁ with h; · exact h
            · simp at hp₁
          have h2 : q₂.1 + 1 = r₂.1 := by
            split_ifs at hp₂ with h; · exact h
            · simp at hp₂
          have hq : q₁.1 = q₂.1 := by simpa using congrArg (Fin.val (n := n)) heq
          have hr : r₁.1 = r₂.1 := by
            have h1' : q₁.1 + 1 = r₁.1 := h1
            have h2' : q₂.1 + 1 = r₂.1 := h2
            omega
          exact Prod.ext (Fin.ext hq) (Fin.ext hr)
        · intro i _
          refine ⟨(i.castSucc, i.succ), ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [diracPGA_trans]
          simp
    _ = n := by simp

/-- Base constant `13 · S_D · (n + 1)^η` appearing in the repaired complexity theorem. -/
private noncomputable def progBase {W : Type} (P : ReDiP W) : ℕ :=
  13 * P.maxDistFullSize * (P.maxConst + 1) ^ max P.maxGuardSize 1

private theorem thirteen_le_progBase {W : Type} (P : ReDiP W) : 13 ≤ progBase P := by
  unfold progBase
  have hD : 1 ≤ P.maxDistFullSize := P.one_le_maxDistFullSize
  have hK : 1 ≤ (P.maxConst + 1) ^ max P.maxGuardSize 1 :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

private theorem progBase_mono {W : Type} {P₁ P₂ : ReDiP W}
    (hD : P₁.maxDistFullSize ≤ P₂.maxDistFullSize)
    (hC : P₁.maxConst ≤ P₂.maxConst)
    (hG : P₁.maxGuardSize ≤ P₂.maxGuardSize) :
    progBase P₁ ≤ progBase P₂ := by
  unfold progBase
  have hpow : (P₁.maxConst + 1) ^ max P₁.maxGuardSize 1 ≤
      (P₂.maxConst + 1) ^ max P₂.maxGuardSize 1 :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hC 1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (max_le_max_right 1 hG))
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 13 hD) hpow

/-- Repaired Theorem 1 (`thm:complexity-semantics`, `main.tex:1088-1097`): for every `ReDiP`
program `P` and `FinLinAut` `A`, the combined state-and-transition size grows at most as
`(|Q(𝒜)| + |𝒜|) · (13 · S_D · (n + 1)^η)^{|P|}`, where `S_D = max (|Q(𝒜_D)| + |𝒜_D|, 1)`,
`n = maxConst P`, and `η = max (maxGuardSize P) 1`. -/
theorem complexity_semantics (P : ReDiP V) (A : FinLinAut V) :
    (evalProg P A).numStates + (evalProg P A).size ≤
      (A.numStates + A.size) *
        (13 * P.maxDistFullSize * (P.maxConst + 1) ^ max P.maxGuardSize 1) ^ P.size := by
  change (evalProg P A).numStates + (evalProg P A).size ≤
    (A.numStates + A.size) * progBase P ^ P.size
  induction P generalizing A with
  | assignZero X =>
    have hB : 1 ≤ progBase (.assignZero X : ReDiP V) :=
      le_trans (by decide) (thirteen_le_progBase _)
    dsimp only [evalProg]
    rw [ReDiP.size_assignZero, FinLinAut.labelSubsOne_numStates, FinLinAut.labelSubsOne_size,
      pow_one]
    exact Nat.le_mul_of_pos_right _ hB
  | incrConst X n =>
    dsimp only [evalProg]
    rw [ReDiP.size_incrConst, pow_one]
    have hst : (A.concat (diracPGA n X)).numStates = A.numStates + (n + 1) := rfl
    have hsz : (A.concat (diracPGA n X)).size ≤ A.size + n + A.numStates * (n + 1) := by
      have h1 := FinLinAut.concat_size_le A (diracPGA n X)
      rw [diracPGA_size] at h1
      exact h1
    have hB : progBase (.incrConst X n : ReDiP V) = 13 * (n + 1) := by
      simp [progBase]
    have hm : 1 ≤ A.numStates := A.numStates_pos
    rw [hst, hB]
    nlinarith
  | incrDist X D =>
    dsimp only [evalProg]
    rw [ReDiP.size_incrDist, pow_one]
    have hst : (A.concat (D.onVar X)).numStates = A.numStates + D.aut.numStates := rfl
    have hsz : (A.concat (D.onVar X)).size ≤
        A.size + D.aut.size + A.numStates * D.aut.numStates := by
      have h1 := FinLinAut.concat_size_le A (D.onVar X)
      rw [DistPGA.onVar_size] at h1
      exact h1
    have hB : progBase (.incrDist X D : ReDiP V) = 13 * max 1 (D.aut.numStates + D.aut.size) := by
      simp [progBase]
    have hSD1 : 1 ≤ max 1 (D.aut.numStates + D.aut.size) := le_max_left _ _
    have hSD : D.aut.numStates + D.aut.size ≤ max 1 (D.aut.numStates + D.aut.size) :=
      le_max_right _ _
    have hm : 1 ≤ A.numStates := A.numStates_pos
    rw [hst, hB]
    nlinarith
  | incrVar X Y =>
    dsimp only [evalProg]
    rw [ReDiP.size_incrVar, pow_one]
    have hst : (A.transSubst Y (FinLinAut.twoStepAut Y X)).numStates ≤ A.numStates + A.size * 3 :=
      FinLinAut.transSubst_numStates_le A Y (FinLinAut.twoStepAut Y X)
    have hsz : (A.transSubst Y (FinLinAut.twoStepAut Y X)).size ≤ A.size * (1 + 2 + 2 * 3) := by
      have h1 := FinLinAut.transSubst_size_le A Y (FinLinAut.twoStepAut Y X)
      rw [FinLinAut.twoStepAut_size, FinLinAut.twoStepAut_numStates] at h1
      exact h1
    have hB : 13 ≤ progBase (.incrVar X Y : ReDiP V) := thirteen_le_progBase _
    nlinarith
  | incrIID X D Y =>
    dsimp only [evalProg]
    rw [ReDiP.size_incrIID, pow_one]
    have hst : (A.transSubst Y (FinLinAut.iidGadget Y X D)).numStates ≤
        A.numStates + A.size * (2 + D.aut.numStates) :=
      FinLinAut.transSubst_numStates_le A Y (FinLinAut.iidGadget Y X D)
    have hsz : (A.transSubst Y (FinLinAut.iidGadget Y X D)).size ≤
        A.size * (1 + (1 + D.aut.size + 2 * D.aut.numStates) + 2 * (2 + D.aut.numStates)) := by
      have h1 := FinLinAut.transSubst_size_le A Y (FinLinAut.iidGadget Y X D)
      have h2 := FinLinAut.iidGadget_size_le Y X D
      have h3 := FinLinAut.iidGadget_numStates Y X D
      rw [h3] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    have hB : progBase (.incrIID X D Y : ReDiP V) =
        13 * max 1 (D.aut.numStates + D.aut.size) := by
      simp [progBase]
    have hSD1 : 1 ≤ max 1 (D.aut.numStates + D.aut.size) := le_max_left _ _
    have hSD2 : D.aut.numStates + D.aut.size ≤ max 1 (D.aut.numStates + D.aut.size) :=
      le_max_right _ _
    rw [hB]
    nlinarith
  | coinFlip P₁ p hp P₂ ih₁ ih₂ =>
    dsimp only [evalProg]
    rw [ReDiP.size_coinFlip, FinLinAut.weightedUnion_numStates, FinLinAut.weightedUnion_size]
    let B := progBase (.coinFlip P₁ p hp P₂)
    have hB1 : progBase P₁ ≤ B :=
      progBase_mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    have hB2 : progBase P₂ ≤ B :=
      progBase_mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    have hBpos : 1 ≤ B := le_trans (by decide) (thirteen_le_progBase _)
    have h2B : 2 ≤ B := le_trans (by decide) (thirteen_le_progBase _)
    have h1 : (evalProg P₁ A).numStates + (evalProg P₁ A).size ≤
        (A.numStates + A.size) * B ^ (P₁.size + P₂.size) :=
      (ih₁ A).trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hB1 _).trans (Nat.pow_le_pow_right hBpos (Nat.le_add_right _ _))))
    have h2 : (evalProg P₂ A).numStates + (evalProg P₂ A).size ≤
        (A.numStates + A.size) * B ^ (P₁.size + P₂.size) :=
      (ih₂ A).trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hB2 _).trans (Nat.pow_le_pow_right hBpos (Nat.le_add_left _ _))))
    have hexp : 1 + P₁.size + P₂.size = (P₁.size + P₂.size) + 1 := by omega
    rw [hexp, pow_succ]
    change (evalProg P₁ A).numStates + (evalProg P₂ A).numStates +
        ((evalProg P₁ A).size + (evalProg P₂ A).size) ≤
      (A.numStates + A.size) * (B ^ (P₁.size + P₂.size) * B)
    nlinarith
  | ite φ P₁ P₂ ih₁ ih₂ =>
    dsimp only [evalProg]
    rw [ReDiP.size_ite, FinLinAut.weightedUnion_numStates, FinLinAut.weightedUnion_size]
    let P := ReDiP.ite φ P₁ P₂
    let B := progBase P
    let G := (P.maxConst + 1) ^ max P.maxGuardSize 1
    have hG_bound : (guardDFA φ).numStates ≤ G := by
      have h1 := guardDFA_numStates_le φ
      have hC : φ.maxConst ≤ P.maxConst := le_max_left _ _
      have hGr : φ.size ≤ max P.maxGuardSize 1 := (le_max_left _ _).trans (le_max_left _ _)
      exact h1.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hC 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hGr))
    have hG_not : (guardDFA (.not φ)).numStates ≤ G := hG_bound
    have hA1 : (A.prodDFA (guardDFA φ)).numStates + (A.prodDFA (guardDFA φ)).size ≤
        (A.numStates + A.size) * G := by
      rw [FinLinAut.prodDFA_numStates]
      have hsz := FinLinAut.prodDFA_size_le A (guardDFA φ)
      calc A.numStates * (guardDFA φ).numStates + (A.prodDFA (guardDFA φ)).size
          ≤ A.numStates * (guardDFA φ).numStates + A.size * (guardDFA φ).numStates :=
            Nat.add_le_add_left hsz _
        _ = (A.numStates + A.size) * (guardDFA φ).numStates := (Nat.add_mul _ _ _).symm
        _ ≤ (A.numStates + A.size) * G := Nat.mul_le_mul_left _ hG_bound
    have hA2 : (A.prodDFA (guardDFA (.not φ))).numStates + (A.prodDFA (guardDFA (.not φ))).size ≤
        (A.numStates + A.size) * G := by
      rw [FinLinAut.prodDFA_numStates]
      have hsz := FinLinAut.prodDFA_size_le A (guardDFA (.not φ))
      calc A.numStates * (guardDFA (.not φ)).numStates + (A.prodDFA (guardDFA (.not φ))).size
          ≤ A.numStates * (guardDFA (.not φ)).numStates + A.size * (guardDFA (.not φ)).numStates :=
            Nat.add_le_add_left hsz _
        _ = (A.numStates + A.size) * (guardDFA (.not φ)).numStates := (Nat.add_mul _ _ _).symm
        _ ≤ (A.numStates + A.size) * G := Nat.mul_le_mul_left _ hG_not
    have hB1 : progBase P₁ ≤ B := progBase_mono
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
    have hB2 : progBase P₂ ≤ B := progBase_mono
      (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
    have hBpos : 1 ≤ B := le_trans (by decide) (thirteen_le_progBase P)
    have h2GB : 2 * G ≤ B := by
      have hD : 1 ≤ P.maxDistFullSize := P.one_le_maxDistFullSize
      change 2 * G ≤ 13 * P.maxDistFullSize * G
      nlinarith
    have h1 : (evalProg P₁ (A.prodDFA (guardDFA φ))).numStates +
        (evalProg P₁ (A.prodDFA (guardDFA φ))).size ≤
        (A.numStates + A.size) * G * B ^ (P₁.size + P₂.size) :=
      (ih₁ _).trans (Nat.mul_le_mul hA1
        ((Nat.pow_le_pow_left hB1 _).trans (Nat.pow_le_pow_right hBpos (Nat.le_add_right _ _))))
    have h2 : (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).numStates +
        (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).size ≤
        (A.numStates + A.size) * G * B ^ (P₁.size + P₂.size) :=
      (ih₂ _).trans (Nat.mul_le_mul hA2
        ((Nat.pow_le_pow_left hB2 _).trans (Nat.pow_le_pow_right hBpos (Nat.le_add_left _ _))))
    have hexp : 1 + P₁.size + P₂.size = (P₁.size + P₂.size) + 1 := by omega
    rw [hexp, pow_succ]
    change (evalProg P₁ (A.prodDFA (guardDFA φ))).numStates +
        (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).numStates +
        ((evalProg P₁ (A.prodDFA (guardDFA φ))).size +
          (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).size) ≤
      (A.numStates + A.size) * (B ^ (P₁.size + P₂.size) * B)
    calc (evalProg P₁ (A.prodDFA (guardDFA φ))).numStates +
          (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).numStates +
          ((evalProg P₁ (A.prodDFA (guardDFA φ))).size +
            (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).size)
        = ((evalProg P₁ (A.prodDFA (guardDFA φ))).numStates +
            (evalProg P₁ (A.prodDFA (guardDFA φ))).size) +
          ((evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).numStates +
            (evalProg P₂ (A.prodDFA (guardDFA (.not φ)))).size) := by omega
      _ ≤ (A.numStates + A.size) * G * B ^ (P₁.size + P₂.size) +
          (A.numStates + A.size) * G * B ^ (P₁.size + P₂.size) := Nat.add_le_add h1 h2
      _ = (A.numStates + A.size) * (B ^ (P₁.size + P₂.size) * (2 * G)) := by ring
      _ ≤ (A.numStates + A.size) * (B ^ (P₁.size + P₂.size) * B) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2GB)
  | decr X =>
    dsimp only [evalProg]
    rw [ReDiP.size_decr, FinLinAut.decrAut_numStates, pow_one]
    have hsz := FinLinAut.decrAut_size_le A X
    have hB : 13 ≤ progBase (.decr X : ReDiP V) := thirteen_le_progBase _
    nlinarith
  | observe φ =>
    dsimp only [evalProg]
    rw [ReDiP.size_observe, FinLinAut.prodDFA_numStates, pow_one]
    let P := ReDiP.observe φ
    let G := (P.maxConst + 1) ^ max P.maxGuardSize 1
    have hG_bound : (guardDFA φ).numStates ≤ G := by
      have h1 := guardDFA_numStates_le φ
      exact h1.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    have hGB : G ≤ progBase P := by
      have hD : 1 ≤ P.maxDistFullSize := P.one_le_maxDistFullSize
      change G ≤ 13 * P.maxDistFullSize * G
      nlinarith
    have hsz := FinLinAut.prodDFA_size_le A (guardDFA φ)
    calc A.numStates * (guardDFA φ).numStates + (A.prodDFA (guardDFA φ)).size
        ≤ A.numStates * (guardDFA φ).numStates + A.size * (guardDFA φ).numStates :=
          Nat.add_le_add_left hsz _
      _ = (A.numStates + A.size) * (guardDFA φ).numStates := (Nat.add_mul _ _ _).symm
      _ ≤ (A.numStates + A.size) * progBase P := Nat.mul_le_mul_left _ (hG_bound.trans hGB)
  | seq P₁ P₂ ih₁ ih₂ =>
    dsimp only [evalProg]
    rw [ReDiP.size_seq]
    let B := progBase (.seq P₁ P₂)
    have hB1 : progBase P₁ ≤ B :=
      progBase_mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    have hB2 : progBase P₂ ≤ B :=
      progBase_mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    calc (evalProg P₂ (evalProg P₁ A)).numStates + (evalProg P₂ (evalProg P₁ A)).size
        ≤ ((evalProg P₁ A).numStates + (evalProg P₁ A).size) * progBase P₂ ^ P₂.size := ih₂ _
      _ ≤ ((A.numStates + A.size) * progBase P₁ ^ P₁.size) * progBase P₂ ^ P₂.size :=
          Nat.mul_le_mul_right _ (ih₁ A)
      _ ≤ ((A.numStates + A.size) * B ^ P₁.size) * B ^ P₂.size :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB1 _))
            (Nat.pow_le_pow_left hB2 _)
      _ = (A.numStates + A.size) * B ^ (P₁.size + P₂.size) := by rw [mul_assoc, ← pow_add]

/-- Transition-size corollary of the repaired Theorem 1 (`thm:complexity-semantics`). -/
theorem complexity_semantics_size (P : ReDiP V) (A : FinLinAut V) :
    (evalProg P A).size ≤
      (A.numStates + A.size) *
        (13 * P.maxDistFullSize * (P.maxConst + 1) ^ max P.maxGuardSize 1) ^ P.size :=
  (Nat.le_add_left _ _).trans (complexity_semantics P A)

end SemanticsCore

/-! ### Disproof of the Literal Asymptotic Bound in Theorem 1 (`main.tex:1094`) -/

/-- Iterated `observe (X < 2)` program of size `k + 1`, with `maxConst = 2`, `maxDistSize = 1`,
and `maxGuardSize = 1`. -/
private def iterObserveLt2 : ℕ → ReDiP Unit
  | 0 => .observe (.lt () 2)
  | k + 1 => .seq (iterObserveLt2 k) (.observe (.lt () 2))

private theorem iterObserveLt2_size (k : ℕ) : (iterObserveLt2 k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterObserveLt2, ih]

private theorem iterObserveLt2_maxConst (k : ℕ) : (iterObserveLt2 k).maxConst = 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterObserveLt2, ih]

private theorem iterObserveLt2_maxGuardSize (k : ℕ) : (iterObserveLt2 k).maxGuardSize = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterObserveLt2, ih]

private theorem iterObserveLt2_maxDistSize (k : ℕ) : (iterObserveLt2 k).maxDistSize = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterObserveLt2, ih]

private theorem iterObserveLt2_hasNoIID (k : ℕ) : (iterObserveLt2 k).HasNoIID := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih, trivial⟩

/-- **Disproof of the literal asymptotic bound in Theorem 1 (`thm:complexity-semantics`,
`main.tex:1088-1097`)**: even restricted to normalized proper PGAs of positive transition size
and `iid`-free `ReDiP` programs with `maxConst ≥ 2`, `maxDistSize ≥ 1`, and `maxGuardSize ≥ 1`,
no constant `C : ℕ` satisfies
`|⟦P⟧(𝒜)| ≤ C · |𝒜| · |𝒜_D|^{|P|} · n^{|P| · η}`.
Witness: `𝒜 = geomPGA (1 / 2) ()` (`|𝒜| = 1`) and `P_k = (observe (X < 2))^{k+1}` (`|P_k| = k + 1`,
`n = 2`, `η = 1`), for which `|⟦P_k⟧(𝒜)| = 3^{k+1}` while the literal bound is `C · 2^{k+1}`. -/
theorem complexity_literal_false :
    ¬ ∃ C : ℕ, ∀ (P : ReDiP Unit) (A : FinLinAut Unit),
      A.IsNormalized → A.IsPGA → P.HasNoIID →
      0 < A.size → 1 ≤ P.maxDistSize → 2 ≤ P.maxConst → 1 ≤ P.maxGuardSize →
      (evalProg P A).size ≤
        C * A.size * P.maxDistSize ^ P.size * P.maxConst ^ (P.size * max P.maxGuardSize 1) := by
  rintro ⟨C, hC⟩
  let A : FinLinAut Unit := geomPGA (2⁻¹ : ℝ≥0) ()
  have hA_norm : A.IsNormalized := geomPGA_isNormalized _ ()
  have hA_pga : A.IsPGA := by
    rw [FinLinAut.isPGA_iff]
    have hmass : A.mass = 1 := geomPGA_mass (by norm_num) (by norm_num) ()
    rw [hmass]
  have hA_size : A.size = 1 := by
    classical
    rw [FinLinAut.size_eq_card]
    change (Finset.univ.filter fun p : Fin 1 × Fin 1 => (A.trans p.1 p.2).weight ≠ 0).card = 1
    have hne : ((1 : ℝ≥0) - 2⁻¹) ≠ 0 := by
      intro h
      have h' : ((1 : ℝ) - 2⁻¹) = 0 := by
        have hc := congrArg NNReal.toReal h
        rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)] at hc
        simpa using hc
      norm_num at h'
    have hfilt : (Finset.univ.filter fun p : Fin 1 × Fin 1 =>
        (A.trans p.1 p.2).weight ≠ 0) = {(0, 0)} := by
      ext ⟨q, r⟩
      fin_cases q; fin_cases r
      simp [A, geomPGA_trans, hne]
    rw [hfilt]
    decide
  have heval_size : ∀ k : ℕ, (evalProg (iterObserveLt2 k) A).size = 3 ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      dsimp only [iterObserveLt2, evalProg]
      rw [prodDFA_size_eq, hA_size]
      rfl
    | succ k ih =>
      dsimp only [iterObserveLt2, evalProg]
      rw [prodDFA_size_eq, ih]
      change 3 ^ (k + 1) * 3 = 3 ^ (k + 1 + 1)
      rw [← pow_succ]
  -- For every `C`, there exists `k` with `C * 2^(k + 1) < 3^(k + 1)`.
  have hex : ∀ m : ℕ, ∃ k : ℕ, m * 2 ^ (k + 1) < 3 ^ (k + 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, by decide⟩
    | succ m ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨k + 2, ?_⟩
      have h23 : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
      have h3pos : 0 < 3 ^ (k + 1) := by positivity
      calc (m + 1) * 2 ^ (k + 2 + 1)
          = 4 * (m * 2 ^ (k + 1)) + 4 * 2 ^ (k + 1) := by ring
        _ < 4 * 3 ^ (k + 1) + 4 * 3 ^ (k + 1) := by omega
        _ < 9 * 3 ^ (k + 1) := by omega
        _ = 3 ^ (k + 2 + 1) := by ring
  rcases hex C with ⟨k, hk⟩
  have hbound := hC (iterObserveLt2 k) A hA_norm hA_pga (iterObserveLt2_hasNoIID k)
    (by omega) (by rw [iterObserveLt2_maxDistSize])
    (by rw [iterObserveLt2_maxConst]) (by rw [iterObserveLt2_maxGuardSize])
  rw [heval_size k, hA_size, iterObserveLt2_size, iterObserveLt2_maxDistSize,
    iterObserveLt2_maxConst, iterObserveLt2_maxGuardSize] at hbound
  simp only [mul_one, one_pow, max_self] at hbound
  omega

/-- Iterated `X--` program of size `k + 1`, with `maxConst = 0`, `maxDistFullSize = 1`, and
`maxGuardSize = 0`. -/
private def iterDecr : ℕ → ReDiP Unit
  | 0 => .decr ()
  | k + 1 => .seq (iterDecr k) (.decr ())

private theorem iterDecr_maxConst (k : ℕ) : (iterDecr k).maxConst = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => change max (iterDecr k).maxConst 0 = 0; rw [ih]; rfl

private theorem iterDecr_maxGuardSize (k : ℕ) : (iterDecr k).maxGuardSize = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => change max (iterDecr k).maxGuardSize 0 = 0; rw [ih]; rfl

private theorem iterDecr_maxDistFullSize (k : ℕ) : (iterDecr k).maxDistFullSize = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => change max (iterDecr k).maxDistFullSize 1 = 1; rw [ih]; rfl

private theorem iterDecr_hasNoIID (k : ℕ) : (iterDecr k).HasNoIID := by
  induction k with | zero => trivial | succ k ih => exact ⟨ih, trivial⟩

/-- **Necessity of the inductive base factor and state-count term in `complexity_semantics`**:
even after replacing `n` by `n + 1`, `maxDistSize` by `maxDistFullSize`, and `maxGuardSize` by
`max maxGuardSize 1`,
(1) no constant `C` bounds `|⟦P⟧(𝒜)|` by `C · (|Q(𝒜)| + |𝒜|) · S_D^{|P|} · (n + 1)^{|P|·η}`
    (witnessed by `𝒜 = geomPGA (1 / 2) ()` and `P_k = (X--)^{k+1}`); and
(2) no constant `C` bounds `|⟦P⟧(𝒜)|` with `|𝒜|` alone in place of `|Q(𝒜)| + |𝒜|`
    (witnessed by `𝒜 = diracPGA 0 ()`, which has `|𝒜| = 0`, and `P = (X += 1)`). -/
theorem complexity_requires_base_and_states :
    (¬ ∃ C : ℕ, ∀ (P : ReDiP Unit) (A : FinLinAut Unit),
        A.IsNormalized → A.IsPGA → P.HasNoIID →
        (evalProg P A).size ≤
          C * (A.numStates + A.size) * P.maxDistFullSize ^ P.size *
            (P.maxConst + 1) ^ (P.size * max P.maxGuardSize 1)) ∧
    (¬ ∃ C : ℕ, ∀ (P : ReDiP Unit) (A : FinLinAut Unit),
        A.IsNormalized → A.IsPGA → P.HasNoIID →
        (evalProg P A).size ≤
          C * A.size *
            (13 * P.maxDistFullSize * (P.maxConst + 1) ^ max P.maxGuardSize 1) ^ P.size) := by
  constructor
  · rintro ⟨C, hC⟩
    let A : FinLinAut Unit := geomPGA (2⁻¹ : ℝ≥0) ()
    have hA_norm : A.IsNormalized := geomPGA_isNormalized _ ()
    have hA_pga : A.IsPGA := by
      rw [FinLinAut.isPGA_iff, geomPGA_mass (by norm_num) (by norm_num) ()]
    have hA_size : A.size = 1 := by
      classical
      rw [FinLinAut.size_eq_card]
      have hne : ((1 : ℝ≥0) - 2⁻¹) ≠ 0 := by
        intro h
        have hc := congrArg NNReal.toReal h
        rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)] at hc
        norm_num at hc
      have hfilt : (Finset.univ.filter fun p : Fin 1 × Fin 1 =>
          (A.trans p.1 p.2).weight ≠ 0) = {(0, 0)} := by
        ext ⟨q, r⟩; fin_cases q; fin_cases r; simp [A, geomPGA_trans, hne]
      exact (congrArg Finset.card hfilt).trans (by decide)
    have hdecr_le : ∀ B : FinLinAut Unit, 2 * B.size ≤ (B.decrAut ()).size :=
      fun B => FinLinAut.two_mul_le_decrAut_size B ()
    have heval_ge : ∀ k : ℕ, 2 ^ (k + 1) ≤ (evalProg (iterDecr k) A).size := by
      intro k
      induction k with
      | zero => simpa [iterDecr, evalProg, hA_size] using hdecr_le A
      | succ k ih =>
        calc 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
          _ ≤ 2 * (evalProg (iterDecr k) A).size := Nat.mul_le_mul_left 2 ih
          _ ≤ (evalProg (iterDecr (k + 1)) A).size := hdecr_le _
    have hbound := hC (iterDecr (2 * C)) A hA_norm hA_pga (iterDecr_hasNoIID (2 * C))
    rw [show A.numStates = 1 from rfl, hA_size, iterDecr_maxDistFullSize, iterDecr_maxConst,
      iterDecr_maxGuardSize] at hbound
    simp only [one_pow, mul_one, zero_add] at hbound
    have hpow : 2 * C + 1 < 2 ^ (2 * C + 1) := Nat.lt_pow_self (by decide : 1 < 2)
    have hge := heval_ge (2 * C)
    omega
  · rintro ⟨C, hC⟩
    let A : FinLinAut Unit := diracPGA 0 ()
    let P : ReDiP Unit := .incrConst () 1
    let B := evalProg P A
    have hA_norm : A.IsNormalized := diracPGA_isNormalized 0 ()
    have hA_pga : A.IsPGA := by rw [FinLinAut.isPGA_iff, diracPGA_mass 0 ()]
    have hB_norm : B.IsNormalized := evalProg_isNormalized P hA_norm
    have hbound := hC P A hA_norm hA_pga trivial
    rw [diracPGA_size 0 (), mul_zero, zero_mul] at hbound
    have hB0 : B.size = 0 := Nat.le_zero.mp hbound
    have htrans0 : B.toWeightedAutomaton.trans = 0 := by
      refine Matrix.ext fun q r => ?_
      rw [FinLinAut.toWeightedAutomaton_trans, Matrix.zero_apply, LinEntry.toSeries_eq_zero_iff]
      by_contra hne
      have hcard : 0 < B.size := by
        rw [FinLinAut.size_eq_card]
        exact Finset.card_pos.mpr ⟨(q, r), by simp [hne]⟩
      omega
    have hstar1 : matStar B.toWeightedAutomaton.trans = 1 := by
      rw [matStar_eq_one_add_mul, htrans0, Matrix.zero_mul, add_zero]
    have hcoeff1 : MvPowerSeries.coeff (Finsupp.single () 1) B.behavior = 1 := by
      rw [show B = evalProg (.incrConst () 1) A from rfl, coeff_evalProg_incrConst hA_norm]
      simp [A, diracPGA_behavior]
    have hcoeff0 : MvPowerSeries.coeff (Finsupp.single () 1) B.behavior = 0 := by
      rw [FinLinAut.behavior_eq_toWeightedAutomaton, WeightedAutomaton.behavior_eq_sum, hstar1]
      simp only [map_sum, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
      intro q r
      by_cases hqr : q = r
      · subst hqr
        simp only [Matrix.one_apply_eq, mul_one, FinLinAut.toWeightedAutomaton_init,
          FinLinAut.toWeightedAutomaton_final, MvPowerSeries.coeff_mul, Finset.sum_eq_zero_iff,
          Finset.mem_antidiagonal]
        intro ⟨a, b⟩ hab
        by_cases ha : a = 0
        · have hb : b ≠ 0 := by
            intro hb0; rw [ha, hb0, add_zero] at hab
            simpa using DFunLike.congr_fun hab ()
          rw [(LinEntry.isNormalized_iff_coeff _).mp (hB_norm.2 q) b hb, mul_zero]
        · rw [(LinEntry.isNormalized_iff_coeff _).mp (hB_norm.1 q) a ha, zero_mul]
      · simp [hqr]
    rw [hcoeff1] at hcoeff0
    exact one_ne_zero hcoeff0

/-! ### Example 3 (`ex:semanticsMotivating`, `fig:motivatingExample`, `main.tex:448-510, 1058-1078`)
-/

section MotivatingExample

/-- Negative binomial distribution `NegBin(1, 1/2) = Geom(1/2)` as a `DistPGA`. -/
noncomputable def negBin1Dist : DistPGA where
  aut := geomPGA (2⁻¹ : ℝ≥0) ()
  normalized := geomPGA_isNormalized _ ()
  mass_eq_one := geomPGA_mass (by norm_num) (by norm_num) ()

/-- Negative binomial distribution `NegBin(2, 1/2) = Geom(1/2) • Geom(1/2)` as a `DistPGA`. -/
noncomputable def negBin2Dist : DistPGA where
  aut := (geomPGA (2⁻¹ : ℝ≥0) ()).concat (geomPGA (2⁻¹ : ℝ≥0) ())
  normalized :=
    FinLinAut.concat_isNormalized (geomPGA_isNormalized _ ()) (geomPGA_isNormalized _ ())
  mass_eq_one := by
    rw [FinLinAut.concat_mass (geomPGA_isNormalized _ ()) (geomPGA_isNormalized _ ()),
      geomPGA_mass (by norm_num) (by norm_num) (), mul_one]

private theorem one_sub_half_nnreal : ((1 : ℝ≥0) - 2⁻¹ : ℝ≥0) = (2⁻¹ : ℝ≥0) := by
  ext
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  push_cast
  norm_num

private theorem coe_half_ennreal : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
  rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

private theorem coe_div_ennreal (a b : ℝ≥0) (hb : b ≠ 0) :
    ((a / b : ℝ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) / (b : ℝ≥0∞) :=
  ENNReal.coe_div hb

theorem negBin1Dist_prob (k : ℕ) : negBin1Dist.prob k = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
  rw [DistPGA.prob_eq_coeff]
  unfold negBin1Dist
  dsimp only
  rw [geomPGA_coeff_behavior]
  simp only [Finsupp.single_eq_same, ite_true, one_sub_half_nnreal, coe_half_ennreal, pow_succ]

theorem negBin2Dist_prob (k : ℕ) :
    negBin2Dist.prob k = ((k + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 2) := by
  rw [DistPGA.prob_eq_coeff]
  unfold negBin2Dist
  dsimp only
  rw [FinLinAut.concat_behavior (geomPGA_isNormalized _ ()) (geomPGA_isNormalized _ ()),
    MvPowerSeries.coeff_mul]
  let g : ℕ → (Unit →₀ ℕ) × (Unit →₀ ℕ) :=
    fun i => (Finsupp.single () i, Finsupp.single () (k - i))
  have hbij : Finset.antidiagonal (Finsupp.single () k) = (Finset.range (k + 1)).image g := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_image, Finset.mem_range, g]
    constructor
    · intro hab
      have hsum : a () + b () = k := by simpa using DFunLike.congr_fun hab ()
      refine ⟨a (), by omega, Prod.ext ?_ ?_⟩
      · exact Finsupp.ext fun () => by simp
      · exact Finsupp.ext fun () => by simp; omega
    · rintro ⟨i, hi, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact Finsupp.ext fun () => by simp; omega
  rw [hbij, Finset.sum_image (fun i₁ _ i₂ _ h => by
    have := DFunLike.congr_fun (congrArg Prod.fst h) ()
    simpa [g] using this)]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      MvPowerSeries.coeff (g i).1 (geomPGA (2⁻¹ : ℝ≥0) ()).behavior *
        MvPowerSeries.coeff (g i).2 (geomPGA (2⁻¹ : ℝ≥0) ()).behavior =
      (2⁻¹ : ℝ≥0∞) ^ (k + 2) := by
    intro i hi
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only [g]
    rw [geomPGA_coeff_behavior, geomPGA_coeff_behavior]
    simp only [Finsupp.single_eq_same, ite_true, one_sub_half_nnreal, coe_half_ennreal]
    calc ((2⁻¹ : ℝ≥0∞) ^ i * 2⁻¹) * ((2⁻¹ : ℝ≥0∞) ^ (k - i) * 2⁻¹)
        = (2⁻¹ : ℝ≥0∞) ^ i * (2⁻¹ : ℝ≥0∞) ^ (k - i) * ((2⁻¹ : ℝ≥0∞) * 2⁻¹) := by ring
      _ = (2⁻¹ : ℝ≥0∞) ^ (i + (k - i)) * (2⁻¹ : ℝ≥0∞) ^ 2 := by rw [← pow_add, sq]
      _ = (2⁻¹ : ℝ≥0∞) ^ k * (2⁻¹ : ℝ≥0∞) ^ 2 := by rw [add_tsub_cancel_of_le hle]
      _ = (2⁻¹ : ℝ≥0∞) ^ (k + 2) := (pow_add _ _ _).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Prior Dirac distribution on `(R, X) : Fin 2` where all variables are `0` with probability `1`
(`fig:motivatingExample`, `main.tex:452`). -/
@[expose] def motivatingPrior : FinLinAut (Fin 2) := diracPGA 0 (0 : Fin 2)

theorem motivatingPrior_isNormalized : motivatingPrior.IsNormalized :=
  diracPGA_isNormalized 0 (0 : Fin 2)

theorem motivatingPrior_coeff (σ : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff σ motivatingPrior.behavior = if σ = 0 then 1 else 0 := by
  unfold motivatingPrior
  rw [diracPGA_behavior, pow_zero, MvPowerSeries.coeff_one]

private theorem nine_tenths_le_one : ((9 : ℝ≥0) / 10 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- The high-risk policyholder inference program from Figure 1 / Example 3
(`fig:motivatingExample`, `ex:semanticsMotivating`, `main.tex:451-460`):
variable `0` is `R`, variable `1` is `X`. -/
noncomputable def motivatingProg : ReDiP (Fin 2) :=
  .seq
    (.coinFlip (.assignZero 0) ((9 : ℝ≥0) / 10) nine_tenths_le_one
      (.seq (.assignZero 0) (.incrConst 0 1)))
    (.seq
      (.ite (Guard.eq 0 0) (.incrDist 1 negBin1Dist) (.incrDist 1 negBin2Dist))
      (.observe (Guard.ge 1 2)))

/-- Exact unnormalized posterior coefficients of `motivatingProg` from `motivatingPrior`. -/
theorem motivatingProg_coeff (σ : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff σ (evalProg motivatingProg motivatingPrior).behavior =
      if 2 ≤ σ 1 then
        if σ 0 = 0 then ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ (σ 1 + 1)
        else if σ 0 = 1 then
          ((1 : ℝ≥0∞) / 10) * ((σ 1 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (σ 1 + 2)
        else 0
      else 0 := by
  let P₁ : ReDiP (Fin 2) :=
    .coinFlip (.assignZero 0) ((9 : ℝ≥0) / 10) nine_tenths_le_one
      (.seq (.assignZero 0) (.incrConst 0 1))
  let A₁ := evalProg P₁ motivatingPrior
  have hA₁_norm : A₁.IsNormalized := evalProg_isNormalized P₁ motivatingPrior_isNormalized
  have hsub9 : ((1 : ℝ≥0) - (9 : ℝ≥0) / 10 : ℝ≥0) = (1 : ℝ≥0) / 10 := by
    ext
    rw [NNReal.coe_sub nine_tenths_le_one]
    push_cast
    norm_num
  have hA₁_coeff : ∀ τ : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff τ A₁.behavior =
        if τ = 0 then (9 : ℝ≥0∞) / 10
        else if τ = Finsupp.single 0 1 then (1 : ℝ≥0∞) / 10
        else 0 := by
    intro τ
    dsimp only [A₁, P₁]
    rw [coeff_evalProg_coinFlip, coeff_evalProg_assignZero motivatingPrior_isNormalized,
      coeff_evalProg_seq, coeff_evalProg_incrConst
        (evalProg_isNormalized _ motivatingPrior_isNormalized),
      hsub9]
    have hzero_coeff : ∀ μ : Fin 2 →₀ ℕ,
        MvPowerSeries.coeff μ (evalProg (.assignZero (0 : Fin 2)) motivatingPrior).behavior =
          if μ = 0 then 1 else 0 := by
      intro μ
      rw [coeff_evalProg_assignZero motivatingPrior_isNormalized]
      simp_rw [motivatingPrior_coeff]
      by_cases hμ0 : μ 0 = 0
      · simp only [hμ0, ite_true]
        by_cases hμ : μ = 0
        · subst hμ
          have hterm : ∀ k : ℕ,
              (if (0 : Fin 2 →₀ ℕ) + Finsupp.single 0 k = 0 then (1 : ℝ≥0∞) else 0) =
              if k = 0 then 1 else 0 := fun k => by
            by_cases hk : k = 0
            · subst hk; simp
            · simp [hk]
          simp_rw [hterm, tsum_ite_eq]
          simp
        · simp only [hμ, ite_false]
          refine tsum_eq_zero_iff.mpr fun k => ?_
          have hne : μ + Finsupp.single (0 : Fin 2) k ≠ 0 := by
            intro h
            apply hμ
            ext i
            have hi := DFunLike.congr_fun h i
            rw [Finsupp.add_apply, Finsupp.zero_apply, Nat.add_eq_zero_iff] at hi
            exact hi.1
          simp [hne]
      · have hμ : μ ≠ 0 := fun h => hμ0 (by simp [h])
        simp [hμ0, hμ]
    have hL : (if τ 0 = 0 then ∑' k : ℕ,
          MvPowerSeries.coeff (τ + Finsupp.single (0 : Fin 2) k) motivatingPrior.behavior else 0) =
        if τ = 0 then 1 else 0 := by
      rw [← coeff_evalProg_assignZero motivatingPrior_isNormalized, hzero_coeff]
    rw [hL, hzero_coeff]
    have h9coe : (((9 : ℝ≥0) / 10 : ℝ≥0) : ℝ≥0∞) = (9 : ℝ≥0∞) / 10 := by
      rw [coe_div_ennreal 9 10 (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
    have h1coe : (((1 : ℝ≥0) / 10 : ℝ≥0) : ℝ≥0∞) = (1 : ℝ≥0∞) / 10 := by
      rw [coe_div_ennreal 1 10 (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
    rw [h9coe, h1coe]
    by_cases hτ0 : τ = 0
    · subst hτ0; simp
    · by_cases hτ1 : τ = Finsupp.single (0 : Fin 2) 1
      · subst hτ1
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by simp
        simp [hne]
      · have hsub_ne : ¬ (1 ≤ τ 0 ∧ τ - Finsupp.single (0 : Fin 2) 1 = 0) := by
          rintro ⟨hle, hsub⟩
          apply hτ1
          ext i
          have hi := DFunLike.congr_fun hsub i
          fin_cases i
          · change (τ - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = 0 at hi
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hi
            change τ 0 = (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0
            simp; omega
          · change (τ - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = 0 at hi
            simp only [Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero] at hi
            change τ 1 = (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1
            simp [hi]
        by_cases hle : 1 ≤ τ 0
        · have hne2 : τ - Finsupp.single (0 : Fin 2) 1 ≠ 0 := fun h => hsub_ne ⟨hle, h⟩
          simp [hτ0, hτ1, hle, hne2]
        · simp [hτ0, hτ1, hle]
  let P₂ : ReDiP (Fin 2) :=
    .ite (Guard.eq 0 0) (.incrDist 1 negBin1Dist) (.incrDist 1 negBin2Dist)
  have hA₂_coeff : ∀ τ : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff τ (evalProg P₂ A₁).behavior =
        if τ 0 = 0 then ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ (τ 1 + 1)
        else if τ 0 = 1 then
          ((1 : ℝ≥0∞) / 10) * ((τ 1 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (τ 1 + 2)
        else 0 := by
    intro τ
    dsimp only [P₂]
    rw [coeff_evalProg_ite,
      coeff_evalProg_incrDist (FinLinAut.prodDFA_isNormalized hA₁_norm _),
      coeff_evalProg_incrDist (FinLinAut.prodDFA_isNormalized hA₁_norm _)]
    have hfilt1 : ∀ μ : Fin 2 →₀ ℕ,
        MvPowerSeries.coeff μ (A₁.prodDFA (guardDFA (Guard.eq 0 0))).behavior =
          if μ = 0 then (9 : ℝ≥0∞) / 10 else 0 := by
      intro μ
      change MvPowerSeries.coeff μ (evalProg (.observe (Guard.eq 0 0)) A₁).behavior = _
      rw [coeff_evalProg_observe hA₁_norm, hA₁_coeff]
      simp only [Guard.eval_eq]
      by_cases hμ0 : μ = 0
      · subst hμ0; simp
      · by_cases hμ1 : μ = Finsupp.single (0 : Fin 2) 1
        · subst hμ1; simp
        · simp [hμ0, hμ1]
    have hfilt2 : ∀ μ : Fin 2 →₀ ℕ,
        MvPowerSeries.coeff μ (A₁.prodDFA (guardDFA (.not (Guard.eq 0 0)))).behavior =
          if μ = Finsupp.single 0 1 then (1 : ℝ≥0∞) / 10 else 0 := by
      intro μ
      change MvPowerSeries.coeff μ (evalProg (.observe (.not (Guard.eq 0 0))) A₁).behavior = _
      rw [coeff_evalProg_observe hA₁_norm, hA₁_coeff]
      simp only [Guard.eval_not, Guard.eval_eq]
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
          have := DFunLike.congr_fun h 0
          simp at this
        simp [hne]
      · by_cases hμ1 : μ = Finsupp.single (0 : Fin 2) 1
        · subst hμ1; simp
        · simp [hμ0, hμ1]
    simp_rw [hfilt1, hfilt2, negBin1Dist_prob, negBin2Dist_prob]
    have hbranch1 :
        (∑' k : ℕ, if k ≤ τ 1 then
            (if τ - Finsupp.single 1 k = 0 then (9 : ℝ≥0∞) / 10 else 0) * (2⁻¹ : ℝ≥0∞) ^ (k + 1)
          else 0) =
        if τ 0 = 0 then ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ (τ 1 + 1) else 0 := by
      by_cases h0 : τ 0 = 0
      · simp only [h0, ite_true]
        have hterm : ∀ k : ℕ,
            (if k ≤ τ 1 then
              (if τ - Finsupp.single (1 : Fin 2) k = 0 then (9 : ℝ≥0∞) / 10 else 0) *
                (2⁻¹ : ℝ≥0∞) ^ (k + 1)
            else 0) =
            if k = τ 1 then ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ (τ 1 + 1) else 0 := by
          intro k
          by_cases hk : k = τ 1
          · subst hk
            have hsub0 : τ - Finsupp.single (1 : Fin 2) (τ 1) = 0 := by
              ext i; fin_cases i
              · simp [h0]
              · simp
            simp [hsub0]
          · simp only [hk, ite_false]
            by_cases hle : k ≤ τ 1
            · have hne : τ - Finsupp.single (1 : Fin 2) k ≠ 0 := by
                intro h
                have h1 := DFunLike.congr_fun h 1
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
                  Pi.zero_apply] at h1
                omega
              simp [hle, hne]
            · simp [hle]
        simp_rw [hterm, tsum_ite_eq]
      · simp only [h0, ite_false]
        refine tsum_eq_zero_iff.mpr fun k => ?_
        have hne : τ - Finsupp.single (1 : Fin 2) k ≠ 0 := by
          intro h
          have h' := DFunLike.congr_fun h 0
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            tsub_zero, Finsupp.coe_zero, Pi.zero_apply] at h'
          exact h0 h'
        simp [hne]
    have hbranch2 :
        (∑' k : ℕ, if k ≤ τ 1 then
            (if τ - Finsupp.single 1 k = Finsupp.single 0 1 then (1 : ℝ≥0∞) / 10 else 0) *
              (((k + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 2))
          else 0) =
        if τ 0 = 1 then
          ((1 : ℝ≥0∞) / 10) * ((τ 1 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (τ 1 + 2)
        else 0 := by
      by_cases h1 : τ 0 = 1
      · simp only [h1, ite_true]
        have hterm : ∀ k : ℕ,
            (if k ≤ τ 1 then
              (if τ - Finsupp.single (1 : Fin 2) k = Finsupp.single 0 1 then (1 : ℝ≥0∞) / 10
                else 0) * (((k + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 2))
            else 0) =
            if k = τ 1 then
              ((1 : ℝ≥0∞) / 10) * ((τ 1 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (τ 1 + 2)
            else 0 := by
          intro k
          by_cases hk : k = τ 1
          · subst hk
            have hsub1 : τ - Finsupp.single (1 : Fin 2) (τ 1) = Finsupp.single 0 1 := by
              ext i; fin_cases i
              · simp [h1]
              · simp
            simp [hsub1, mul_assoc]
          · simp only [hk, ite_false]
            by_cases hle : k ≤ τ 1
            · have hne : τ - Finsupp.single (1 : Fin 2) k ≠ Finsupp.single 0 1 := by
                intro h
                have h' := DFunLike.congr_fun h 1
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h'
                omega
              simp [hle, hne]
            · simp [hle]
        simp_rw [hterm, tsum_ite_eq]
      · simp only [h1, ite_false]
        refine tsum_eq_zero_iff.mpr fun k => ?_
        have hne : τ - Finsupp.single (1 : Fin 2) k ≠ Finsupp.single 0 1 := by
          intro h
          have h' := DFunLike.congr_fun h 0
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            tsub_zero, Finsupp.single_eq_same] at h'
          exact h1 h'
        simp [hne]
    rw [hbranch1, hbranch2]
    by_cases h0 : τ 0 = 0
    · simp [h0]
    · by_cases h1 : τ 0 = 1 <;> simp [h0, h1]
  change MvPowerSeries.coeff σ
      (evalProg (.observe (Guard.ge 1 2)) (evalProg P₂ A₁)).behavior = _
  rw [coeff_evalProg_observe (evalProg_isNormalized P₂ hA₁_norm), Guard.eval_ge, hA₂_coeff]
  by_cases h2 : 2 ≤ σ 1 <;> simp [h2]

private theorem tsum_geom_half_shift2 :
    (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 3)) = (4⁻¹ : ℝ≥0∞) := by
  have hrew : (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 3)) =
      fun n => (2⁻¹ : ℝ≥0∞) ^ 3 * (2⁻¹ : ℝ≥0∞) ^ n :=
    funext fun n => by rw [pow_add, mul_comm]
  rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [← ENNReal.coe_one, ← coe_half_ennreal, ← ENNReal.coe_sub]
    congr 1; exact one_sub_half_nnreal
  rw [hsub, inv_inv]
  have hpow3 : (2⁻¹ : ℝ≥0∞) ^ 3 = (((8 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← coe_half_ennreal, ← ENNReal.coe_pow]
    congr 1; ext; push_cast; norm_num
  have h4 : (4 : ℝ≥0∞)⁻¹ = (((4 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  rw [hpow3, h4, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_ofNat], ← ENNReal.coe_mul]
  congr 1; ext; push_cast; norm_num

private theorem tsum_negBin2_shift2 :
    (∑' n : ℕ, ((n + 3 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 4)) = (2⁻¹ : ℝ≥0∞) := by
  have hhalf_geom : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.coe_one, ← coe_half_ennreal, ← ENNReal.coe_sub]
      congr 1; exact one_sub_half_nnreal
    rw [hsub, inv_inv]
  have hlin : (∑' n : ℕ, (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n) = 2 := by
    have hrew : (∑' n : ℕ, (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n) =
        ∑' k : ℕ, ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + m + 1) := by
      have h1 : ∀ n : ℕ, (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n =
          ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ n := fun n => by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp_rw [h1]
      have h2 : ∀ n : ℕ, (∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ n) =
          ∑' k : ℕ, if k < n then (2⁻¹ : ℝ≥0∞) ^ n else 0 := fun n => by
        rw [tsum_eq_sum (s := Finset.range n)]
        · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        · intro k hk; simp [Finset.mem_range.not.mp hk]
      simp_rw [h2]
      rw [tsum_comm]
      congr 1; funext k
      have hshift : (∑' n : ℕ, if k < n then (2⁻¹ : ℝ≥0∞) ^ n else 0) =
          ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + m + 1) := by
        let e : ℕ ≃ ↥{n : ℕ | k < n} :=
          { toFun := fun m => ⟨k + m + 1, show k < k + m + 1 by omega⟩
            invFun := fun n => n.1 - (k + 1)
            left_inv := fun m => by dsimp only; omega
            right_inv := fun ⟨n, hn⟩ =>
              Subtype.ext (by change k < n at hn; dsimp only; omega) }
        rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | k < n})]
        · rw [← Equiv.tsum_eq e]
          congr 1; funext m
          change (if k < k + m + 1 then (2⁻¹ : ℝ≥0∞) ^ (k + m + 1) else 0) = _
          have hlt : k < k + m + 1 := by omega
          simp [hlt]
        · intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          by_contra hnot
          change ¬ k < n at hnot
          exact hn (by simp [hnot])
      exact hshift
    rw [hrew]
    have hinner : ∀ k : ℕ, (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + m + 1)) = (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      have hp : ∀ m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + m + 1) =
          (2⁻¹ : ℝ≥0∞) ^ k * 2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ m := fun m => by
        rw [show k + m + 1 = k + 1 + m by omega, pow_add, pow_succ]
      simp_rw [hp, ENNReal.tsum_mul_left, hhalf_geom, mul_assoc,
        ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by simp) (by simp), mul_one]
    simp_rw [hinner]
    exact hhalf_geom
  have hsplit : ∀ n : ℕ, ((n + 3 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 4) =
      (2⁻¹ : ℝ≥0∞) ^ 4 * ((n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n) +
        (3 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 4 * (2⁻¹ : ℝ≥0∞) ^ n := fun n => by
    rw [Nat.cast_add, Nat.cast_ofNat, pow_add]
    ring
  simp_rw [hsplit]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hlin, hhalf_geom]
  have hpow4 : (2⁻¹ : ℝ≥0∞) ^ 4 = (((16 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← coe_half_ennreal, ← ENNReal.coe_pow]
    congr 1; ext; push_cast; norm_num
  rw [hpow4, ← coe_half_ennreal,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_ofNat],
    show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_ofNat],
    ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  congr 1; ext; push_cast; norm_num

private theorem motivatingProg_row1 :
    (∑' x : ℕ, MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 x)
        (evalProg motivatingProg motivatingPrior).behavior) = (1 : ℝ≥0∞) / 20 := by
  have hterm : ∀ x : ℕ,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 x)
        (evalProg motivatingProg motivatingPrior).behavior =
      if 2 ≤ x then
        ((1 : ℝ≥0∞) / 10) * (((x + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (x + 2))
      else 0 := fun x => by
    rw [motivatingProg_coeff]
    have h0 : ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) x : Fin 2 →₀ ℕ)) 0 = 1 :=
      by simp
    have h1 : ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) x : Fin 2 →₀ ℕ)) 1 = x :=
      by simp
    rw [h0, h1]
    simp [mul_assoc]
  simp_rw [hterm]
  let e2 : ℕ ≃ ↥{x : ℕ | 2 ≤ x} :=
    { toFun := fun n => ⟨n + 2, show 2 ≤ n + 2 by omega⟩
      invFun := fun x => x.1 - 2
      left_inv := fun n => by dsimp only; omega
      right_inv := fun ⟨x, hx⟩ => Subtype.ext (by change 2 ≤ x at hx; dsimp only; omega) }
  rw [← tsum_subtype_eq_of_support_subset (s := {x : ℕ | 2 ≤ x})]
  · rw [← Equiv.tsum_eq e2]
    have hsimp : ∀ n : ℕ,
        (if 2 ≤ n + 2 then
          ((1 : ℝ≥0∞) / 10) * (((n + 2 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 2 + 2))
        else 0) =
        ((1 : ℝ≥0∞) / 10) * (((n + 3 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 4)) := fun n => by
      have hle : 2 ≤ n + 2 := by omega
      simp only [hle, ite_true]
    change (∑' n : ℕ, if 2 ≤ n + 2 then
        ((1 : ℝ≥0∞) / 10) * (((n + 2 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + 2 + 2))
      else 0) = _
    simp_rw [hsimp, ENNReal.tsum_mul_left, tsum_negBin2_shift2]
    have h10 : (1 : ℝ≥0∞) / 10 = (((1 : ℝ≥0) / 10 : ℝ≥0) : ℝ≥0∞) := by
      rw [coe_div_ennreal 1 10 (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
    have h20 : (1 : ℝ≥0∞) / 20 = (((1 : ℝ≥0) / 20 : ℝ≥0) : ℝ≥0∞) := by
      rw [coe_div_ennreal 1 20 (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
    rw [h10, ← coe_half_ennreal, h20, ← ENNReal.coe_mul]
    congr 1; ext; push_cast; norm_num
  · intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    by_contra hnot
    change ¬ 2 ≤ x at hnot
    exact hx (by simp [hnot])

/-- Example 3 (`ex:semanticsMotivating`, `main.tex:1058-1078`): the unnormalized posterior mass
(normalizing constant) of the high-risk policyholder program is exactly `11 / 40`. -/
theorem motivatingProg_mass :
    (evalProg motivatingProg motivatingPrior).mass = (11 : ℝ≥0∞) / 40 := by
  rw [FinLinAut.mass_eq_tsum]
  let e : (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ) :=
    { toFun := fun ⟨r, x⟩ => Finsupp.single 0 r + Finsupp.single 1 x
      invFun := fun σ => (σ 0, σ 1)
      left_inv := fun ⟨r, x⟩ => by simp
      right_inv := fun σ => by ext i; fin_cases i <;> simp }
  rw [← Equiv.tsum_eq e, tsum_prod (f := fun r x =>
    MvPowerSeries.coeff (e (r, x)) (evalProg motivatingProg motivatingPrior).behavior)]
  have hrow0 : (∑' x : ℕ, MvPowerSeries.coeff (e (0, x))
      (evalProg motivatingProg motivatingPrior).behavior) = (9 : ℝ≥0∞) / 40 := by
    simp_rw [motivatingProg_coeff]
    have hterm : ∀ x : ℕ,
        (if 2 ≤ (e (0, x)) 1 then
          if (e (0, x)) 0 = 0 then ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ ((e (0, x)) 1 + 1)
          else if (e (0, x)) 0 = 1 then
            ((1 : ℝ≥0∞) / 10) * (((e (0, x)) 1 + 1 : ℕ) : ℝ≥0∞) *
              (2⁻¹ : ℝ≥0∞) ^ ((e (0, x)) 1 + 2)
          else 0
        else 0) =
        if 2 ≤ x then ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ (x + 1) else 0 := fun x => by
      have h0 : (e (0, x)) 0 = 0 := by simp [e]
      have h1 : (e (0, x)) 1 = x := by simp [e]
      rw [h0, h1]; simp
    simp_rw [hterm]
    let e2 : ℕ ≃ ↥{x : ℕ | 2 ≤ x} :=
      { toFun := fun n => ⟨n + 2, show 2 ≤ n + 2 by omega⟩
        invFun := fun x => x.1 - 2
        left_inv := fun n => by dsimp only; omega
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (by change 2 ≤ x at hx; dsimp only; omega) }
    rw [← tsum_subtype_eq_of_support_subset (s := {x : ℕ | 2 ≤ x})]
    · rw [← Equiv.tsum_eq e2]
      have hsimp : ∀ n : ℕ,
          (if 2 ≤ n + 2 then ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ (n + 2 + 1) else 0) =
          ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ (n + 3) := fun n => by
        have hle : 2 ≤ n + 2 := by omega
        simp only [hle, ite_true]
      change (∑' n : ℕ, if 2 ≤ n + 2 then
          ((9 : ℝ≥0∞) / 10) * (2⁻¹ : ℝ≥0∞) ^ (n + 2 + 1) else 0) = _
      simp_rw [hsimp, ENNReal.tsum_mul_left, tsum_geom_half_shift2]
      have h910 : (9 : ℝ≥0∞) / 10 = (((9 : ℝ≥0) / 10 : ℝ≥0) : ℝ≥0∞) := by
        rw [coe_div_ennreal 9 10 (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
      have h4 : (4⁻¹ : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
      have h940 : (9 : ℝ≥0∞) / 40 = (((9 : ℝ≥0) / 40 : ℝ≥0) : ℝ≥0∞) := by
        rw [coe_div_ennreal 9 40 (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
      rw [h910, h4, h940, ← ENNReal.coe_mul]
      congr 1; ext; push_cast; norm_num
    · intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      by_contra hnot
      change ¬ 2 ≤ x at hnot
      exact hx (by simp [hnot])
  have hrow1 : (∑' x : ℕ, MvPowerSeries.coeff (e (1, x))
      (evalProg motivatingProg motivatingPrior).behavior) = (1 : ℝ≥0∞) / 20 :=
    motivatingProg_row1
  have hrow_ge2 : ∀ r : ℕ, r ∉ Finset.range 2 →
      (∑' x : ℕ, MvPowerSeries.coeff (e (r, x))
        (evalProg motivatingProg motivatingPrior).behavior) = 0 := by
    intro r hr
    have hge : 2 ≤ r := by simp only [Finset.mem_range, not_lt] at hr; omega
    refine tsum_eq_zero_iff.mpr fun x => ?_
    rw [motivatingProg_coeff]
    have h0 : (e (r, x)) 0 = r := by simp [e]
    rw [h0]
    have hne0 : r ≠ 0 := by omega
    have hne1 : r ≠ 1 := by omega
    simp [hne0, hne1]
  rw [tsum_eq_sum (s := Finset.range 2) hrow_ge2, Finset.sum_range_succ, Finset.sum_range_one,
    hrow0, hrow1]
  have h940 : (9 : ℝ≥0∞) / 40 = (((9 : ℝ≥0) / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [coe_div_ennreal 9 40 (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  have h120 : (1 : ℝ≥0∞) / 20 = (((1 : ℝ≥0) / 20 : ℝ≥0) : ℝ≥0∞) := by
    rw [coe_div_ennreal 1 20 (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have h1140 : (11 : ℝ≥0∞) / 40 = (((11 : ℝ≥0) / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [coe_div_ennreal 11 40 (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [h940, h120, h1140, ← ENNReal.coe_add]
  congr 1; ext; push_cast; norm_num

/-- Example 3 (`main.tex:510, 1058-1078`): in the normalized posterior PGA of `motivatingProg`,
the exact probability that the policyholder is high-risk (`R = 1`) is `2 / 11`. -/
theorem motivatingProg_highRisk_prob :
    (∑' x : ℕ, MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 x)
        (evalProg motivatingProg motivatingPrior).normalizePGA.behavior) = (2 : ℝ≥0∞) / 11 := by
  have hpos : 0 < (evalProg motivatingProg motivatingPrior).mass := by
    rw [motivatingProg_mass]
    exact ENNReal.div_pos (by simp) (by simp)
  rw [FinLinAut.normalizePGA_behavior hpos, motivatingProg_mass]
  simp_rw [MvPowerSeries.coeff_C_mul, ENNReal.tsum_mul_left, motivatingProg_row1]
  have h1140 : (11 : ℝ≥0∞) / 40 = (((11 : ℝ≥0) / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [coe_div_ennreal 11 40 (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  have h120 : (1 : ℝ≥0∞) / 20 = (((1 : ℝ≥0) / 20 : ℝ≥0) : ℝ≥0∞) := by
    rw [coe_div_ennreal 1 20 (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  have h211 : (2 : ℝ≥0∞) / 11 = (((2 : ℝ≥0) / 11 : ℝ≥0) : ℝ≥0∞) := by
    rw [coe_div_ennreal 2 11 (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [h1140, h120, h211, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
  congr 1; ext; push_cast; norm_num

end MotivatingExample

end Papers.arxiv_2509_15074
