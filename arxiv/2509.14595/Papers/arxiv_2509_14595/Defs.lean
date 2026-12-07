module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keane Maverick Irawan (Keane Maverick),
   "Monochromatic 4-AP avoidance in 2-colorings of Z/pZ for primes p >= 5 and a computation of
   W_c(4,2)", arXiv:2509.14595 (v2), https://arxiv.org/abs/2509.14595. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.Abel

/-!
# Core Definitions for Monochromatic 4-AP Avoidance on Prime and Composite Cycles

This module defines the foundational objects, avoidance predicates, mixed van der Waerden
threshold, periodic residue lifting, and dihedral / color-swap actions for `arXiv:2509.14595v2`
(`false` = blue `B`, `true` = red `R`), all scoped inside `Papers.arxiv_2509_14595`.

## Main declarations

- `IsMonoFourAP`, `AvoidsMonoFourAPNondiv`, `AvoidsMixedFourAP`: integer `4`-AP monochromaticity,
  nondivisible-step avoidance, and mixed step-set avoidance.
- `IsMixedFourAPRamsey`, `mixedFourVanDerWaerden`: finite-interval mixed `4`-AP Ramsey predicate and
  `ℕ∞`-valued mixed van der Waerden quantity `W_{D_R, D_B}(2, 4)`.
- `periodicColoring`, `fourAPTuple`, `fourAPSet`, `ZModIsMonoFourAP`, `AvoidsNonzeroFourAP`,
  `AvoidsNondegFourAP`, `HasCyclicRun`, `wordOfList`: periodic lifting, cyclic residue `4`-AP
  windows, avoidance predicates, cyclic runs, and list-backed words.
- `rotWord`, `reflWord`, `swapColorWord`, `instMulActionDihedralZModBool`,
  `instMulActionDihedralProdPermZModBool`: dihedral (`D_M`) and global color-swap (`D_M × ⟨τ⟩`)
  actions on `ZMod M → Bool`.

## Source correspondence

- `\label{sec:setting}`: `fourAPTuple`, `fourAPSet`, `ZModIsMonoFourAP`, `AvoidsNonzeroFourAP`,
  `AvoidsNondegFourAP`, `wordOfList`.
- `\label{sec:defs}`: `IsMonoFourAP`, `AvoidsMonoFourAPNondiv`, `AvoidsMixedFourAP`,
  `IsMixedFourAPRamsey`, `mixedFourVanDerWaerden`, `periodicColoring`, `HasCyclicRun`,
  `rotWord`, `reflWord`, `swapColorWord`, `instMulActionDihedralZModBool`,
  `instMulActionDihedralProdPermZModBool`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14595

/-! ### 1. Integer `4`-APs, nondivisible-step avoidance, and mixed avoidance -/

section FourAP

variable {α : Type*}

/-- The `4`-term arithmetic progression `(a, a + d, a + 2 * d, a + 3 * d)` in `ℤ` is monochromatic
under `c : ℤ → α` if all four entries take the same value as `c a`. -/
@[expose] def IsMonoFourAP (c : ℤ → α) (a d : ℤ) : Prop :=
  c a = c (a + d) ∧ c a = c (a + 2 * d) ∧ c a = c (a + 3 * d)

/-- Definitional equality for `IsMonoFourAP`. -/
theorem isMonoFourAP_def (c : ℤ → α) (a d : ℤ) :
    IsMonoFourAP c a d = (c a = c (a + d) ∧ c a = c (a + 2 * d) ∧ c a = c (a + 3 * d)) := rfl

@[simp, grind =] theorem isMonoFourAP_iff {c : ℤ → α} {a d : ℤ} :
    IsMonoFourAP c a d ↔ c a = c (a + d) ∧ c a = c (a + 2 * d) ∧ c a = c (a + 3 * d) := Iff.rfl

/-- Decidability of `IsMonoFourAP` when equality in `α` is decidable. -/
instance instDecidableIsMonoFourAP [DecidableEq α] (c : ℤ → α) (a d : ℤ) :
    Decidable (IsMonoFourAP c a d) :=
  inferInstanceAs (Decidable (c a = c (a + d) ∧ c a = c (a + 2 * d) ∧ c a = c (a + 3 * d)))

/-- A coloring `c : ℤ → α` avoids monochromatic `4`-APs of all integer steps not divisible by
`p : ℕ`. -/
@[expose] def AvoidsMonoFourAPNondiv (p : ℕ) (c : ℤ → α) : Prop :=
  ∀ a d : ℤ, ¬ (p : ℤ) ∣ d → ¬ IsMonoFourAP c a d

/-- Definitional equality for `AvoidsMonoFourAPNondiv`. -/
theorem avoidsMonoFourAPNondiv_def (p : ℕ) (c : ℤ → α) :
    AvoidsMonoFourAPNondiv p c = ∀ a d : ℤ, ¬ (p : ℤ) ∣ d → ¬ IsMonoFourAP c a d := rfl

@[simp, grind =] theorem avoidsMonoFourAPNondiv_iff {p : ℕ} {c : ℤ → α} :
    AvoidsMonoFourAPNondiv p c ↔ ∀ a d : ℤ, ¬ (p : ℤ) ∣ d → ¬ IsMonoFourAP c a d := Iff.rfl

end FourAP

/-- For step sets `D_R, D_B ⊆ ℕ`, a `2`-coloring `c : ℤ → Bool` (`true` = red `R`, `false` =
blue `B`) avoids red `4`-APs with positive steps in `D_R` and blue `4`-APs with positive steps in
`D_B`. -/
@[expose] def AvoidsMixedFourAP (D_R D_B : Set ℕ) (c : ℤ → Bool) : Prop :=
  (∀ (a : ℤ), ∀ d ∈ D_R, 1 ≤ d → ¬ (c a = true ∧ IsMonoFourAP c a (d : ℤ))) ∧
    (∀ (a : ℤ), ∀ d ∈ D_B, 1 ≤ d → ¬ (c a = false ∧ IsMonoFourAP c a (d : ℤ)))

/-- Definitional equality for `AvoidsMixedFourAP`. -/
theorem avoidsMixedFourAP_def (D_R D_B : Set ℕ) (c : ℤ → Bool) :
    AvoidsMixedFourAP D_R D_B c =
      ((∀ (a : ℤ), ∀ d ∈ D_R, 1 ≤ d → ¬ (c a = true ∧ IsMonoFourAP c a (d : ℤ))) ∧
        (∀ (a : ℤ), ∀ d ∈ D_B, 1 ≤ d → ¬ (c a = false ∧ IsMonoFourAP c a (d : ℤ)))) := rfl

@[simp, grind =] theorem avoidsMixedFourAP_iff {D_R D_B : Set ℕ} {c : ℤ → Bool} :
    AvoidsMixedFourAP D_R D_B c ↔
      (∀ (a : ℤ), ∀ d ∈ D_R, 1 ≤ d → ¬ (c a = true ∧ IsMonoFourAP c a (d : ℤ))) ∧
        (∀ (a : ℤ), ∀ d ∈ D_B, 1 ≤ d → ¬ (c a = false ∧ IsMonoFourAP c a (d : ℤ))) := Iff.rfl

/-! ### 2. Mixed van der Waerden quantity `W_{D_R, D_B}(2, 4)` -/

/-- A positive integer `N` satisfies the mixed `4`-AP Ramsey property for step sets `D_R, D_B ⊆ ℕ`
if `1 ≤ N` and every `2`-coloring of `{1, ..., N}` admits either a red (`true`) `4`-AP in
`{1, ..., N}` with positive step `d ∈ D_R` or a blue (`false`) `4`-AP in `{1, ..., N}` with
positive step `d ∈ D_B`. -/
@[expose] def IsMixedFourAPRamsey (D_R D_B : Set ℕ) (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ f : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Bool,
    (∃ a : ℕ, ∃ d ∈ D_R, 1 ≤ d ∧
      ∀ u : Fin 4, ∃ h : 1 ≤ a + u.1 * d ∧ a + u.1 * d ≤ N, f ⟨a + u.1 * d, h⟩ = true) ∨
    (∃ a : ℕ, ∃ d ∈ D_B, 1 ≤ d ∧
      ∀ u : Fin 4, ∃ h : 1 ≤ a + u.1 * d ∧ a + u.1 * d ≤ N, f ⟨a + u.1 * d, h⟩ = false)

/-- Definitional equality for `IsMixedFourAPRamsey`. -/
theorem isMixedFourAPRamsey_def (D_R D_B : Set ℕ) (N : ℕ) :
    IsMixedFourAPRamsey D_R D_B N =
      (1 ≤ N ∧ ∀ f : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Bool,
        (∃ a : ℕ, ∃ d ∈ D_R, 1 ≤ d ∧
          ∀ u : Fin 4, ∃ h : 1 ≤ a + u.1 * d ∧ a + u.1 * d ≤ N, f ⟨a + u.1 * d, h⟩ = true) ∨
        (∃ a : ℕ, ∃ d ∈ D_B, 1 ≤ d ∧
          ∀ u : Fin 4, ∃ h : 1 ≤ a + u.1 * d ∧ a + u.1 * d ≤ N, f ⟨a + u.1 * d, h⟩ = false)) :=
  rfl

@[simp, grind =] theorem isMixedFourAPRamsey_iff {D_R D_B : Set ℕ} {N : ℕ} :
    IsMixedFourAPRamsey D_R D_B N ↔
      1 ≤ N ∧ ∀ f : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Bool,
        (∃ a : ℕ, ∃ d ∈ D_R, 1 ≤ d ∧
          ∀ u : Fin 4, ∃ h : 1 ≤ a + u.1 * d ∧ a + u.1 * d ≤ N, f ⟨a + u.1 * d, h⟩ = true) ∨
        (∃ a : ℕ, ∃ d ∈ D_B, 1 ≤ d ∧
          ∀ u : Fin 4, ∃ h : 1 ≤ a + u.1 * d ∧ a + u.1 * d ≤ N, f ⟨a + u.1 * d, h⟩ = false) :=
  Iff.rfl

/-- The mixed `2`-color `4`-term van der Waerden quantity `W_{D_R, D_B}(2, 4) : ℕ∞`, defined as the
infimum in `ℕ∞` of all positive interval lengths `N` having the mixed `4`-AP Ramsey property for
`D_R` and `D_B` (taking the value `⊤` when no such `N` exists). -/
@[expose] noncomputable def mixedFourVanDerWaerden (D_R D_B : Set ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | IsMixedFourAPRamsey D_R D_B N})

/-- Definitional equality for `mixedFourVanDerWaerden`. -/
theorem mixedFourVanDerWaerden_def (D_R D_B : Set ℕ) :
    mixedFourVanDerWaerden D_R D_B =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | IsMixedFourAPRamsey D_R D_B N}) := rfl

/-! ### 3. Periodic colorings and residue `4`-APs on `ZMod M` -/

section ResidueFourAP

variable {T M : ℕ} {α : Type*}

/-- The period-`T` integer coloring lifted from a residue word `w : ZMod T → α` by reducing
indices modulo `T`. -/
@[expose] def periodicColoring (w : ZMod T → α) (n : ℤ) : α := w (n : ZMod T)

/-- Definitional equality for `periodicColoring`. -/
theorem periodicColoring_def (w : ZMod T → α) (n : ℤ) :
    periodicColoring w n = w (n : ZMod T) := rfl

@[simp, grind =] theorem periodicColoring_apply (w : ZMod T → α) (n : ℤ) :
    periodicColoring w n = w (n : ZMod T) := rfl

/-- The residue `4`-term arithmetic progression tuple `(i, i + d, i + 2 • d, i + 3 • d)` in
`ZMod M` indexed by `Fin 4`. -/
@[expose] def fourAPTuple (i d : ZMod M) : Fin 4 → ZMod M := fun u ↦ i + (u.1 : ℕ) • d

/-- Definitional equality for `fourAPTuple`. -/
theorem fourAPTuple_def (i d : ZMod M) :
    fourAPTuple i d = fun u ↦ i + (u.1 : ℕ) • d := rfl

@[simp, grind =] theorem fourAPTuple_apply (i d : ZMod M) (u : Fin 4) :
    fourAPTuple i d u = i + (u.1 : ℕ) • d := rfl

/-- The finite set of residues `{i, i + d, i + 2 • d, i + 3 • d}` in `ZMod M` occupied by the
progression `fourAPTuple i d`. -/
@[expose] def fourAPSet (i d : ZMod M) : Finset (ZMod M) := Finset.univ.image (fourAPTuple i d)

/-- Definitional equality for `fourAPSet`. -/
theorem fourAPSet_def (i d : ZMod M) :
    fourAPSet i d = Finset.univ.image (fourAPTuple i d) := rfl

@[simp, grind =] theorem mem_fourAPSet {i d x : ZMod M} :
    x ∈ fourAPSet i d ↔ ∃ u : Fin 4, i + (u.1 : ℕ) • d = x := by simp [fourAPSet]

/-- A residue `4`-AP `(i, i + d, i + 2 • d, i + 3 • d)` in `ZMod M` is monochromatic under
`w : ZMod M → α` if all four entries equal `w i`. -/
@[expose] def ZModIsMonoFourAP (w : ZMod M → α) (i d : ZMod M) : Prop :=
  w i = w (i + d) ∧ w i = w (i + 2 • d) ∧ w i = w (i + 3 • d)

/-- Definitional equality for `ZModIsMonoFourAP`. -/
theorem zmodIsMonoFourAP_def (w : ZMod M → α) (i d : ZMod M) :
    ZModIsMonoFourAP w i d = (w i = w (i + d) ∧ w i = w (i + 2 • d) ∧ w i = w (i + 3 • d)) := rfl

@[grind =] theorem zmodIsMonoFourAP_iff {w : ZMod M → α} {i d : ZMod M} :
    ZModIsMonoFourAP w i d ↔ w i = w (i + d) ∧ w i = w (i + 2 • d) ∧ w i = w (i + 3 • d) := Iff.rfl

/-- Decidability of `ZModIsMonoFourAP` when equality in `α` is decidable. -/
instance instDecidableZModIsMonoFourAP [DecidableEq α] (w : ZMod M → α) (i d : ZMod M) :
    Decidable (ZModIsMonoFourAP w i d) :=
  inferInstanceAs (Decidable (w i = w (i + d) ∧ w i = w (i + 2 • d) ∧ w i = w (i + 3 • d)))

/-- A word `w : ZMod M → α` avoids monochromatic residue `4`-APs for every nonzero residue step
`d ≠ 0`. -/
@[expose] def AvoidsNonzeroFourAP (w : ZMod M → α) : Prop :=
  ∀ i d : ZMod M, d ≠ 0 → ¬ ZModIsMonoFourAP w i d

/-- Definitional equality for `AvoidsNonzeroFourAP`. -/
theorem avoidsNonzeroFourAP_def (w : ZMod M → α) :
    AvoidsNonzeroFourAP w = ∀ i d : ZMod M, d ≠ 0 → ¬ ZModIsMonoFourAP w i d := rfl

@[grind =] theorem avoidsNonzeroFourAP_iff {w : ZMod M → α} :
    AvoidsNonzeroFourAP w ↔ ∀ i d : ZMod M, d ≠ 0 → ¬ ZModIsMonoFourAP w i d := Iff.rfl

/-- Decidability of `AvoidsNonzeroFourAP` on finite `ZMod M`. -/
instance instDecidableAvoidsNonzeroFourAP [Fintype (ZMod M)] [DecidableEq α] (w : ZMod M → α) :
    Decidable (AvoidsNonzeroFourAP w) :=
  inferInstanceAs (Decidable (∀ i d : ZMod M, d ≠ 0 → ¬ ZModIsMonoFourAP w i d))

/-- A word `w : ZMod M → α` avoids monochromatic non-degenerate residue `4`-APs (those whose four
entries occupy four distinct residue classes modulo `M`). -/
@[expose] def AvoidsNondegFourAP (w : ZMod M → α) : Prop :=
  ∀ i d : ZMod M, (fourAPSet i d).card = 4 → ¬ ZModIsMonoFourAP w i d

/-- Definitional equality for `AvoidsNondegFourAP`. -/
theorem avoidsNondegFourAP_def (w : ZMod M → α) :
    AvoidsNondegFourAP w = ∀ i d : ZMod M, (fourAPSet i d).card = 4 → ¬ ZModIsMonoFourAP w i d :=
      rfl

@[grind =] theorem avoidsNondegFourAP_iff {w : ZMod M → α} :
    AvoidsNondegFourAP w ↔ ∀ i d : ZMod M, (fourAPSet i d).card = 4 → ¬ ZModIsMonoFourAP w i d :=
  Iff.rfl

/-- Decidability of `AvoidsNondegFourAP` on finite `ZMod M`. -/
instance instDecidableAvoidsNondegFourAP [Fintype (ZMod M)] [DecidableEq α] (w : ZMod M → α) :
    Decidable (AvoidsNondegFourAP w) :=
  inferInstanceAs (Decidable (∀ i d : ZMod M, (fourAPSet i d).card = 4 → ¬ ZModIsMonoFourAP w i d))

/-- A cyclic sequence `w : ZMod M → α` contains a run of `L` consecutive equal colors if there
exist a start `i : ZMod M` and color `b : α` such that `w (i + u) = b` for all `u : Fin L`. -/
@[expose] def HasCyclicRun (w : ZMod M → α) (L : ℕ) : Prop :=
  ∃ (i : ZMod M) (b : α), ∀ u : Fin L, w (i + (u.1 : ZMod M)) = b

/-- Definitional equality for `HasCyclicRun`. -/
theorem hasCyclicRun_def (w : ZMod M → α) (L : ℕ) :
    HasCyclicRun w L = ∃ (i : ZMod M) (b : α), ∀ u : Fin L, w (i + (u.1 : ZMod M)) = b := rfl

@[simp, grind =] theorem hasCyclicRun_iff {w : ZMod M → α} {L : ℕ} :
    HasCyclicRun w L ↔ ∃ (i : ZMod M) (b : α), ∀ u : Fin L, w (i + (u.1 : ZMod M)) = b := Iff.rfl

/-- Decidability of `HasCyclicRun` when `ZMod M` and `α` are finite with decidable equality. -/
instance instDecidableHasCyclicRun [Fintype (ZMod M)] [Fintype α] [DecidableEq α]
    (w : ZMod M → α) (L : ℕ) : Decidable (HasCyclicRun w L) :=
  inferInstanceAs (Decidable (∃ (i : ZMod M) (b : α), ∀ u : Fin L, w (i + (u.1 : ZMod M)) = b))

/-- Constructs a Boolean residue word `ZMod M → Bool` from an explicit list `l : List Bool` by
indexing at `i.val` with default `false`. -/
@[expose] def wordOfList (l : List Bool) (i : ZMod M) : Bool := l.getD i.val false

/-- Definitional equality for `wordOfList`. -/
theorem wordOfList_def (l : List Bool) (i : ZMod M) :
    wordOfList l i = l.getD i.val false := rfl

@[simp, grind =] theorem wordOfList_apply (l : List Bool) (i : ZMod M) :
    wordOfList l i = l.getD i.val false := rfl

end ResidueFourAP

/-! ### 4. Dihedral symmetries and global color swap -/

section Symmetries

variable {M : ℕ} {α : Type*}

/-- Cyclic rotation `ρ_k` of a word `w : ZMod M → α`, defined by `(rotWord k w) i = w (i - k)`. -/
@[expose] def rotWord (k : ZMod M) (w : ZMod M → α) : ZMod M → α := fun i ↦ w (i - k)

/-- Definitional equality for `rotWord`. -/
theorem rotWord_def (k : ZMod M) (w : ZMod M → α) :
    rotWord k w = fun i ↦ w (i - k) := rfl

@[simp, grind =] theorem rotWord_apply (k : ZMod M) (w : ZMod M → α) (i : ZMod M) :
    rotWord k w i = w (i - k) := rfl

@[simp] theorem rotWord_zero (w : ZMod M → α) : rotWord 0 w = w := by ext i; simp [rotWord]

/-- Reflection `σ_k` of a word `w : ZMod M → α`, defined by `(reflWord k w) i = w (k - i)`. -/
@[expose] def reflWord (k : ZMod M) (w : ZMod M → α) : ZMod M → α := fun i ↦ w (k - i)

/-- Definitional equality for `reflWord`. -/
theorem reflWord_def (k : ZMod M) (w : ZMod M → α) :
    reflWord k w = fun i ↦ w (k - i) := rfl

@[simp, grind =] theorem reflWord_apply (k : ZMod M) (w : ZMod M → α) (i : ZMod M) :
    reflWord k w i = w (k - i) := rfl

@[simp] theorem reflWord_reflWord (k : ZMod M) (w : ZMod M → α) :
    reflWord k (reflWord k w) = w := by ext i; simp [reflWord]

/-- Global color swap `τ` on `ZMod M → Bool`, interchanging `false` (`B`) and `true` (`R`). -/
@[expose] def swapColorWord (w : ZMod M → Bool) : ZMod M → Bool := fun i ↦ !w i

/-- Definitional equality for `swapColorWord`. -/
theorem swapColorWord_def (w : ZMod M → Bool) :
    swapColorWord w = fun i ↦ !w i := rfl

@[simp, grind =] theorem swapColorWord_apply (w : ZMod M → Bool) (i : ZMod M) :
    swapColorWord w i = !w i := rfl

@[simp] theorem swapColorWord_swapColorWord (w : ZMod M → Bool) :
    swapColorWord (swapColorWord w) = w := by ext i; simp [swapColorWord]

/-- Action of the dihedral group `DihedralGroup M` on cyclic `2`-colorings `ZMod M → Bool`, where
`DihedralGroup.r k` acts as the rotation `rotWord k` (`i ↦ w (i - k)`) and
`DihedralGroup.sr k` acts as the reflection `reflWord (-k)` (`i ↦ w (-k - i)`). -/
scoped instance instMulActionDihedralZModBool :
    MulAction (DihedralGroup M) (ZMod M → Bool) where
  smul g w := match g with
    | DihedralGroup.r k => rotWord k w
    | DihedralGroup.sr k => reflWord (-k) w
  one_smul w := rotWord_zero w
  mul_smul g₁ g₂ w := by
    rcases g₁ with k₁ | k₁ <;> rcases g₂ with k₂ | k₂ <;>
      ext i <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, HSMul.hSMul, SMul.smul, rotWord_apply, reflWord_apply] <;>
      congr 1 <;> abel

theorem r_smul_eq_rotWord (k : ZMod M) (w : ZMod M → Bool) :
    (DihedralGroup.r k : DihedralGroup M) • w = rotWord k w := rfl

theorem sr_smul_eq_reflWord (k : ZMod M) (w : ZMod M → Bool) :
    (DihedralGroup.sr k : DihedralGroup M) • w = reflWord (-k) w := rfl

@[simp, grind =] theorem r_smul_apply (k : ZMod M) (w : ZMod M → Bool) (i : ZMod M) :
    ((DihedralGroup.r k : DihedralGroup M) • w) i = w (i - k) := rfl

@[simp, grind =] theorem sr_smul_apply (k : ZMod M) (w : ZMod M → Bool) (i : ZMod M) :
    ((DihedralGroup.sr k : DihedralGroup M) • w) i = w (-k - i) := rfl

theorem sr_neg_smul_eq_reflWord (k : ZMod M) (w : ZMod M → Bool) :
    (DihedralGroup.sr (-k) : DihedralGroup M) • w = reflWord k w := by ext i; simp

theorem smul_comp_bool (g : DihedralGroup M) (f : Bool → Bool) (w : ZMod M → Bool) :
    g • (f ∘ w) = f ∘ (g • w) := by cases g <;> rfl

/-- Joint action of `DihedralGroup M × Equiv.Perm Bool` (`D_M × ⟨τ⟩`) on cyclic `2`-colorings
`ZMod M → Bool`, combining dihedral index symmetries with global color permutations. -/
scoped instance instMulActionDihedralProdPermZModBool :
    MulAction (DihedralGroup M × Equiv.Perm Bool) (ZMod M → Bool) where
  smul p w i := p.2 ((p.1 • w) i)
  one_smul w := by
    ext i
    change (1 : Equiv.Perm Bool) (((1 : DihedralGroup M) • w) i) = w i
    rw [one_smul, Equiv.Perm.one_apply]
  mul_smul p q w := by
    rcases p with ⟨g₁, τ₁⟩
    rcases q with ⟨g₂, τ₂⟩
    ext i
    change (τ₁ * τ₂) (((g₁ * g₂) • w) i) = τ₁ ((g₁ • (⇑τ₂ ∘ (g₂ • w))) i)
    rw [mul_smul, smul_comp_bool, Function.comp_apply, Equiv.Perm.mul_apply]

@[simp, grind =] theorem prod_smul_apply (p : DihedralGroup M × Equiv.Perm Bool)
    (w : ZMod M → Bool) (i : ZMod M) : (p • w) i = p.2 ((p.1 • w) i) := rfl

theorem one_swap_false_true_smul (w : ZMod M → Bool) :
    ((1, Equiv.swap false true) : DihedralGroup M × Equiv.Perm Bool) • w =
      swapColorWord w := by
  ext i
  change (Equiv.swap false true) (((1 : DihedralGroup M) • w) i) = !w i
  rw [one_smul]
  cases w i <;> rfl

end Symmetries

end Papers.arxiv_2509_14595
