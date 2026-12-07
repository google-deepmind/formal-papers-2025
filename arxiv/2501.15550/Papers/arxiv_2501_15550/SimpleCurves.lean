module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550 (v3), https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Set.Card
public import Papers.arxiv_2501_15550.MarkoffTreeBijection
public import Papers.arxiv_2501_15550.ModularTorusIsom
public import Papers.arxiv_2501_15550.SimpleCurveBridge
public import Papers.arxiv_2501_15550.WordNonLinkingForward

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple Closed Curves and the Buser–Semmler Classification

This module defines the homology/abelianization map `curveAb : ClosedCurve → ℤ × ℤ`, defines
`IsSimpleClosedCurve`, and establishes both directions of the Buser–Semmler classification
(`Theorem thm:bus`, `[BS88, Theorem 6.2]`) on the modular torus.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

public section
/-! ## 1. Homology / Abelianization Map `curveAb` -/

/-- The abelianization homomorphism `F₂ → ℤ × ℤ` (in multiplicative notation), sending the two
standard free generators to `(1, 0)` and `(0, 1)`. -/
def freeGroupAb : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift fun i ↦
    Fin.cases (Multiplicative.ofAdd (1, 0)) (fun _ ↦ Multiplicative.ofAdd (0, 1)) i

/-- Definitional equality for `freeGroupAb`. -/
theorem freeGroupAb_def :
    freeGroupAb =
      FreeGroup.lift fun i ↦
        Fin.cases (Multiplicative.ofAdd (1, 0)) (fun _ ↦ Multiplicative.ofAdd (0, 1)) i := by
  rfl

/-- Evaluation of `freeGroupAb` on the first generator. -/
@[simp]
theorem freeGroupAb_of_zero :
    freeGroupAb (FreeGroup.of (0 : Fin 2)) = Multiplicative.ofAdd (1, 0) := by
  rw [freeGroupAb_def, FreeGroup.lift_apply_of]; rfl

/-- Evaluation of `freeGroupAb` on the second generator. -/
@[simp]
theorem freeGroupAb_of_one :
    freeGroupAb (FreeGroup.of (1 : Fin 2)) = Multiplicative.ofAdd (0, 1) := by
  rw [freeGroupAb_def, FreeGroup.lift_apply_of]; rfl

/-- The abelianization map `modularTorusGroup → ℤ × ℤ` induced via `freeGroupEquivModularTorus`. -/
noncomputable def groupAb (γ : modularTorusGroup) : ℤ × ℤ :=
  Multiplicative.toAdd (freeGroupAb (freeGroupEquivModularTorus.symm γ))

/-- Definitional equality for `groupAb`. -/
theorem groupAb_def (γ : modularTorusGroup) :
    groupAb γ = Multiplicative.toAdd (freeGroupAb (freeGroupEquivModularTorus.symm γ)) := by
  rfl

/-- `groupAb` maps `1` to `(0, 0)`. -/
@[simp]
theorem groupAb_one : groupAb 1 = (0, 0) := by
  rw [groupAb_def, map_one, map_one]; rfl

/-- `groupAb` converts multiplication in `modularTorusGroup` into addition in `ℤ × ℤ`. -/
@[simp]
theorem groupAb_mul (γ₁ γ₂ : modularTorusGroup) :
    groupAb (γ₁ * γ₂) = groupAb γ₁ + groupAb γ₂ := by
  rw [groupAb_def, groupAb_def, groupAb_def, map_mul, map_mul, toAdd_mul]

/-- `groupAb` converts inversion in `modularTorusGroup` into negation in `ℤ × ℤ`. -/
@[simp]
theorem groupAb_inv (γ : modularTorusGroup) : groupAb γ⁻¹ = -groupAb γ := by
  rw [groupAb_def, groupAb_def, map_inv, map_inv, toAdd_inv]

/-- `groupAb` is invariant under conjugation. -/
theorem groupAb_conj (h γ : modularTorusGroup) : groupAb (h * γ * h⁻¹) = groupAb γ := by
  rw [groupAb_mul, groupAb_mul, groupAb_inv]
  ext <;> simp

/-- `groupAb` on integer powers. -/
@[simp]
theorem groupAb_zpow (γ : modularTorusGroup) (k : ℤ) : groupAb (γ ^ k) = k • groupAb γ := by
  rw [groupAb_def, groupAb_def, map_zpow, map_zpow, toAdd_zpow]

/-- `groupAb` on the first generator `a`. -/
@[simp]
theorem groupAb_genA : groupAb (freeGroupEquivModularTorus (FreeGroup.of 0)) = (1, 0) := by
  rw [groupAb_def, MulEquiv.symm_apply_apply, freeGroupAb_of_zero]; rfl

/-- `groupAb` on the second generator `b`. -/
@[simp]
theorem groupAb_genB : groupAb (freeGroupEquivModularTorus (FreeGroup.of 1)) = (0, 1) := by
  rw [groupAb_def, MulEquiv.symm_apply_apply, freeGroupAb_of_one]; rfl

/-- The puncture loop is a commutator and therefore lies in the kernel of `groupAb`. -/
@[simp]
theorem groupAb_punctureLoop : groupAb punctureLoop = (0, 0) := by
  rw [punctureLoop_def, map_mul, map_mul, map_mul, map_inv, map_inv,
    groupAb_mul, groupAb_mul, groupAb_mul, groupAb_inv, groupAb_inv,
    groupAb_genA, groupAb_genB]
  ext <;> simp

/-- The homology/abelianization map `ClosedCurve → ℤ × ℤ` descending `groupAb` to conjugacy
classes. -/
noncomputable def curveAb : ClosedCurve → ℤ × ℤ :=
  Quotient.lift groupAb fun a b hab ↦ by
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    exact (groupAb_conj c a).symm

/-- Evaluation of `curveAb` on `ConjClasses.mk γ`. -/
@[simp]
theorem curveAb_mk (γ : modularTorusGroup) : curveAb (ConjClasses.mk γ) = groupAb γ := by
  rw [curveAb, ← ConjClasses.quot_mk_eq_mk]

/-- The closed curve represented by a letter word `w : List Letter`. -/
noncomputable def curveOfWord (w : List Letter) : ClosedCurve :=
  ConjClasses.mk (freeGroupEquivModularTorus (evalFreeWord w))

/-- Definitional equality for `curveOfWord`. -/
theorem curveOfWord_def (w : List Letter) :
    curveOfWord w = ConjClasses.mk (freeGroupEquivModularTorus (evalFreeWord w)) := by
  rfl

private lemma isConj_evalFreeWord_of_isRotated {u v : List Letter} (h : u ~r v) :
    IsConj (evalFreeWord u) (evalFreeWord v) := by
  rcases h with ⟨k, rfl⟩
  rw [evalFreeWord_rotate, isConj_iff]
  exact ⟨(evalFreeWord (u.take (k % u.length)))⁻¹, by group⟩

/-- Cyclically rotated words represent the same closed curve. -/
theorem curveOfWord_eq_of_isRotated {u v : List Letter} (h : u ~r v) :
    curveOfWord u = curveOfWord v := by
  rw [curveOfWord_def, curveOfWord_def, ConjClasses.mk_eq_mk_iff_isConj]
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_evalFreeWord_of_isRotated h)
  exact isConj_iff.mpr ⟨freeGroupEquivModularTorus c, by
    rw [← map_inv, ← map_mul, ← map_mul, hc]⟩

private lemma evalFreeWord_singleton_letA : evalFreeWord [letA] = FreeGroup.of 0 := by
  rw [evalFreeWord_def, letA_def]; rfl

private lemma evalFreeWord_singleton_letAInv : evalFreeWord [letAInv] = (FreeGroup.of 0)⁻¹ := by
  rw [evalFreeWord_def, letAInv_def]; rfl

private lemma evalFreeWord_singleton_letB : evalFreeWord [letB] = FreeGroup.of 1 := by
  rw [evalFreeWord_def, letB_def]; rfl

private lemma evalFreeWord_singleton_letBInv : evalFreeWord [letBInv] = (FreeGroup.of 1)⁻¹ := by
  rw [evalFreeWord_def, letBInv_def]; rfl

private lemma evalFreeWord_cons (x : Letter) (w : List Letter) :
    evalFreeWord (x :: w) = evalFreeWord [x] * evalFreeWord w := by
  simpa using evalFreeWord_append [x] w

/-- Abelianization of a word in `{a, b, a⁻¹, b⁻¹}` counts signed occurrences of `a` and `b`. -/
theorem curveAb_evalFreeWord (w : List Letter) :
    curveAb (ConjClasses.mk (freeGroupEquivModularTorus (evalFreeWord w))) =
      ((w.count letA : ℤ) - (w.count letAInv : ℤ),
       (w.count letB : ℤ) - (w.count letBInv : ℤ)) := by
  induction w with
  | nil =>
    have hnil : evalFreeWord [] = 1 := by rw [evalFreeWord_def]; rfl
    simp [hnil]
  | cons x xs ih =>
    rw [evalFreeWord_cons, map_mul, curveAb_mk, groupAb_mul]
    rw [← curveAb_mk (freeGroupEquivModularTorus (evalFreeWord xs)), ih]
    rcases letter_cases x with rfl | rfl | rfl | rfl
    · rw [evalFreeWord_singleton_letA, groupAb_genA]
      ext
      · simp [letA_ne_letAInv]; ring
      · simp [letA_ne_letB, letA_ne_letBInv]
    · rw [evalFreeWord_singleton_letAInv, map_inv, groupAb_inv, groupAb_genA]
      ext
      · simp [letAInv_ne_letA]; ring
      · simp [letAInv_ne_letB, letAInv_ne_letBInv]
    · rw [evalFreeWord_singleton_letB, groupAb_genB]
      ext
      · simp [letB_ne_letA, letB_ne_letAInv]
      · simp [letB_ne_letBInv]; ring
    · rw [evalFreeWord_singleton_letBInv, map_inv, groupAb_inv, groupAb_genB]
      ext
      · simp [letBInv_ne_letA, letBInv_ne_letAInv]
      · simp [letBInv_ne_letB]; ring

private lemma groupAb_isomConjGroup_r_one (γ : modularTorusGroup) :
    groupAb (isomConjGroup (.r 1) γ) = ((groupAb γ).2, (groupAb γ).2 - (groupAb γ).1) := by
  set φ₁ : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
    freeGroupAb.comp
      ((freeGroupEquivModularTorus.symm.toMonoidHom.comp (isomConjGroup (.r 1)).toMonoidHom).comp
        freeGroupEquivModularTorus.toMonoidHom)
  set α : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).2,
        (Multiplicative.toAdd x).2 - (Multiplicative.toAdd x).1)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]
        congr 1
        ext
        · simp
        · simp; ring }
  set φ₂ : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) := α.comp freeGroupAb
  have heq : φ₁ = φ₂ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change freeGroupAb (freeGroupEquivModularTorus.symm
        (isomConjGroup (.r 1) (freeGroupEquivModularTorus (FreeGroup.of 0)))) = _
      rw [isomConjGroup_r_one_genA, map_inv, MulEquiv.symm_apply_apply, map_inv,
        freeGroupAb_of_one]
      simp [φ₂, α, ← ofAdd_neg]
    · change freeGroupAb (freeGroupEquivModularTorus.symm
        (isomConjGroup (.r 1) (freeGroupEquivModularTorus (FreeGroup.of 1)))) = _
      rw [isomConjGroup_r_one_genB, map_mul, MulEquiv.symm_apply_apply,
        MulEquiv.symm_apply_apply, map_mul, freeGroupAb_of_zero, freeGroupAb_of_one]
      simp [φ₂, α, ← ofAdd_add]
  have hval := congrArg (fun f : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) ↦
    Multiplicative.toAdd (f (freeGroupEquivModularTorus.symm γ))) heq
  simpa [φ₁, φ₂, α, groupAb_def] using hval

private lemma groupAb_isomConjGroup_sr_zero (γ : modularTorusGroup) :
    groupAb (isomConjGroup (.sr 0) γ) = ((groupAb γ).2, (groupAb γ).1) := by
  set φ₁ : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
    freeGroupAb.comp
      ((freeGroupEquivModularTorus.symm.toMonoidHom.comp (isomConjGroup (.sr 0)).toMonoidHom).comp
        freeGroupEquivModularTorus.toMonoidHom)
  set α : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).2,
        (Multiplicative.toAdd x).1)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]
        congr 1 }
  set φ₂ : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) := α.comp freeGroupAb
  have heq : φ₁ = φ₂ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change freeGroupAb (freeGroupEquivModularTorus.symm
        (isomConjGroup (.sr 0) (freeGroupEquivModularTorus (FreeGroup.of 0)))) = _
      rw [isomConjGroup_sr_zero_genA, MulEquiv.symm_apply_apply, freeGroupAb_of_one]
      simp [φ₂, α]
    · change freeGroupAb (freeGroupEquivModularTorus.symm
        (isomConjGroup (.sr 0) (freeGroupEquivModularTorus (FreeGroup.of 1)))) = _
      rw [isomConjGroup_sr_zero_genB, MulEquiv.symm_apply_apply, freeGroupAb_of_zero]
      simp [φ₂, α]
  have hval := congrArg (fun f : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) ↦
    Multiplicative.toAdd (f (freeGroupEquivModularTorus.symm γ))) heq
  simpa [φ₁, φ₂, α, groupAb_def] using hval

/-- Action of the order-6 rotation `.r 1` on homology `ℤ × ℤ`. -/
theorem curveAb_isomActCurve_r_one (c : ClosedCurve) :
    curveAb (isomActCurve (.r 1) c) = ((curveAb c).2, (curveAb c).2 - (curveAb c).1) := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  rw [isomActCurve_mk, curveAb_mk, curveAb_mk, groupAb_isomConjGroup_r_one]

/-- Action of the reflection `.sr 0` on homology `ℤ × ℤ`. -/
theorem curveAb_isomActCurve_sr_zero (c : ClosedCurve) :
    curveAb (isomActCurve (.sr 0) c) = ((curveAb c).2, (curveAb c).1) := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  rw [isomActCurve_mk, curveAb_mk, curveAb_mk, groupAb_isomConjGroup_sr_zero]

/-! ## 2. Simple Closed Curves and the Buser–Semmler Classification -/

/-- A simple closed curve on the modular torus is either a simple closed geodesic or one of the
two oriented peripheral loops around the puncture. -/
def IsSimpleClosedCurve (c : ClosedCurve) : Prop :=
  IsSimpleClosedGeodesic c ∨ c = ConjClasses.mk punctureLoop ∨ c = ConjClasses.mk punctureLoop⁻¹

/-- Definitional characterization of `IsSimpleClosedCurve`. -/
theorem isSimpleClosedCurve_def (c : ClosedCurve) :
    IsSimpleClosedCurve c ↔
      IsSimpleClosedGeodesic c ∨
        c = ConjClasses.mk punctureLoop ∨ c = ConjClasses.mk punctureLoop⁻¹ := by
  rfl

/-- Inverse of a `D_4` generator renaming `σ : GenRenaming`. -/
noncomputable def renSymm (σ : GenRenaming) : GenRenaming where
  toFun := (Equiv.ofBijective σ.toFun σ.bijective).symm
  map_inv x := by
    let e := Equiv.ofBijective σ.toFun σ.bijective
    apply e.injective
    change σ (e.symm (letterInv x)) = σ (letterInv (e.symm x))
    rw [σ.map_inv]
    have h1 : σ (e.symm (letterInv x)) = letterInv x := e.apply_symm_apply (letterInv x)
    have h2 : σ (e.symm x) = x := e.apply_symm_apply x
    rw [h1, h2]
  bijective := (Equiv.ofBijective σ.toFun σ.bijective).symm.bijective

/-- Definitional formula for `renSymm` as a function on `Letter`. -/
theorem renSymm_def (σ : GenRenaming) :
    (renSymm σ : Letter → Letter) = (Equiv.ofBijective σ.toFun σ.bijective).symm := by
  rfl

/-- Left-inverse property of `renSymm`. -/
theorem renSymm_apply_apply (σ : GenRenaming) (x : Letter) :
    renSymm σ (σ x) = x :=
  (Equiv.ofBijective σ.toFun σ.bijective).symm_apply_apply x

/-- Right-inverse property of `renSymm`. -/
theorem apply_renSymm_apply (σ : GenRenaming) (x : Letter) :
    σ (renSymm σ x) = x :=
  (Equiv.ofBijective σ.toFun σ.bijective).apply_symm_apply x

/-- Cyclic rotation equivalence is preserved under applying the inverse generator renaming. -/
theorem map_renSymm_isRotated {w u : List Letter} {σ : GenRenaming}
    (h : w.map σ ~r u) : w ~r u.map (renSymm σ) := by
  have h1 := h.map (renSymm σ)
  rw [List.map_map] at h1
  have hid : ((renSymm σ : Letter → Letter) ∘ (σ : Letter → Letter)) = id := by
    funext x; exact renSymm_apply_apply σ x
  simpa [hid] using h1

/-- The abelianization vector in `ℤ × ℤ` associated to a generator letter in `{a, a⁻¹, b, b⁻¹}`. -/
def letterAb : Letter → ℤ × ℤ
  | (0, true)  => (1, 0)
  | (0, false) => (-1, 0)
  | (1, true)  => (0, 1)
  | (1, false) => (0, -1)

/-- Definitional formula for `letterAb`. -/
theorem letterAb_def (x : Letter) :
    letterAb x = match x with
      | (0, true)  => (1, 0)
      | (0, false) => (-1, 0)
      | (1, true)  => (0, 1)
      | (1, false) => (0, -1) := by
  rfl

/-- Abelianization of `letA`. -/
theorem letterAb_letA : letterAb letA = (1, 0) := by rw [letA_def]; rfl

/-- Abelianization of `letAInv`. -/
theorem letterAb_letAInv : letterAb letAInv = (-1, 0) := by rw [letAInv_def]; rfl

/-- Abelianization of `letB`. -/
theorem letterAb_letB : letterAb letB = (0, 1) := by rw [letB_def]; rfl

/-- Abelianization of `letBInv`. -/
theorem letterAb_letBInv : letterAb letBInv = (0, -1) := by rw [letBInv_def]; rfl

/-- `letterAb` sends formal letter inversion to negation in `ℤ × ℤ`. -/
theorem letterAb_letterInv (x : Letter) : letterAb (letterInv x) = -letterAb x := by
  rcases letter_cases x with rfl | rfl | rfl | rfl <;>
    simp [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv,
      letterAb_letA, letterAb_letAInv, letterAb_letB, letterAb_letBInv]

/-- Abelianization of `curveOfWord w` equals the sum of `letterAb` along `w`. -/
theorem curveAb_curveOfWord_eq_sum (w : List Letter) :
    curveAb (curveOfWord w) = (w.map letterAb).sum := by
  induction w with
  | nil =>
    have hnil : evalFreeWord [] = 1 := by rw [evalFreeWord_def]; rfl
    simp [curveOfWord_def, hnil]
  | cons x xs ih =>
    rw [curveOfWord_def, evalFreeWord_cons, map_mul, curveAb_mk, groupAb_mul]
    rw [← curveAb_mk (freeGroupEquivModularTorus (evalFreeWord xs)), ← curveOfWord_def, ih,
      List.map_cons, List.sum_cons]
    rcases letter_cases x with rfl | rfl | rfl | rfl
    · rw [evalFreeWord_singleton_letA, groupAb_genA, letterAb_letA]
    · rw [evalFreeWord_singleton_letAInv, map_inv, groupAb_inv, groupAb_genA, letterAb_letAInv]
      rfl
    · rw [evalFreeWord_singleton_letB, groupAb_genB, letterAb_letB]
    · rw [evalFreeWord_singleton_letBInv, map_inv, groupAb_inv, groupAb_genB, letterAb_letBInv]
      rfl

/-- Linear action of a `D_4` generator renaming on homology `ℤ × ℤ`. -/
def renAb (σ : GenRenaming) (v : ℤ × ℤ) : ℤ × ℤ :=
  v.1 • letterAb (σ letA) + v.2 • letterAb (σ letB)

/-- Definitional formula for `renAb`. -/
theorem renAb_def (σ : GenRenaming) (v : ℤ × ℤ) :
    renAb σ v = v.1 • letterAb (σ letA) + v.2 • letterAb (σ letB) := by
  rfl

/-- Additivity of `renAb` on `ℤ × ℤ`. -/
theorem renAb_add (σ : GenRenaming) (u v : ℤ × ℤ) :
    renAb σ (u + v) = renAb σ u + renAb σ v := by
  simp only [renAb_def, Prod.fst_add, Prod.snd_add, add_smul]
  abel

/-- Compatibility of `renAb` with `letterAb`. -/
theorem renAb_letterAb (σ : GenRenaming) (x : Letter) :
    renAb σ (letterAb x) = letterAb (σ x) := by
  rcases letter_cases x with rfl | rfl | rfl | rfl
  · simp [renAb_def, letterAb_letA]
  · rw [letterAb_letAInv, ← letterInv_letA, σ.map_inv, letterAb_letterInv]
    simp [renAb_def]
  · simp [renAb_def, letterAb_letB]
  · rw [letterAb_letBInv, ← letterInv_letB, σ.map_inv, letterAb_letterInv]
    simp [renAb_def]

/-- Effect of a generator renaming on the homology class of `curveOfWord w`. -/
theorem curveAb_curveOfWord_map (σ : GenRenaming) (w : List Letter) :
    curveAb (curveOfWord (w.map σ)) = renAb σ (curveAb (curveOfWord w)) := by
  rw [curveAb_curveOfWord_eq_sum, curveAb_curveOfWord_eq_sum]
  induction w with
  | nil => simp [renAb_def]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, renAb_add, ← ih, renAb_letterAb]

/-- `renAb σ` is nonsingular on `ℤ × ℤ`. -/
theorem renAb_eq_zero_iff (σ : GenRenaming) (v : ℤ × ℤ) :
    renAb σ v = (0, 0) ↔ v = (0, 0) := by
  constructor
  · intro hv
    have hA_ne_B : σ letA ≠ σ letB := fun h ↦ letA_ne_letB (σ.bijective.1 h)
    have hA_ne_BInv : σ letA ≠ letterInv (σ letB) := fun h ↦ by
      rw [← σ.map_inv] at h
      have h1 := σ.bijective.1 h
      rw [letterInv_letB] at h1
      exact letA_ne_letBInv h1
    rcases letter_cases (σ letA) with hA | hA | hA | hA <;>
    rcases letter_cases (σ letB) with hB | hB | hB | hB
    all_goals
      first
      | exact absurd (hA.trans hB.symm) hA_ne_B
      | (exfalso; apply hA_ne_BInv
         rw [hA, hB]
         simp only [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv]
         done)
      | (simp only [renAb_def, hA, hB, letterAb_letA, letterAb_letAInv, letterAb_letB,
           letterAb_letBInv, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hv
         ext <;> simp <;> omega)
  · rintro rfl; simp [renAb_def]; rfl

/-- Homology class of the positive small-variation word `posSmallVarWord ns`. -/
theorem curveAb_posSmallVarWord (ns : List ℕ) :
    curveAb (curveOfWord (posSmallVarWord ns)) = ((ns.length : ℤ), (ns.sum : ℤ)) := by
  rw [curveAb_curveOfWord_eq_sum, posSmallVarWord_def]
  induction ns with
  | nil => simp; rfl
  | cons n ns ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_replicate,
      List.sum_append, List.sum_cons, List.sum_replicate, ih, letterAb_letA, letterAb_letB,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    ext
    · simp; ring
    · simp

private lemma isHyperbolic_of_curveAb_ne_zero {γ : modularTorusGroup}
    (hab : groupAb γ ≠ (0, 0)) :
    TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ)) := by
  have hne1 : γ ≠ 1 := fun h ↦ hab (h ▸ groupAb_one)
  rcases isHyperbolic_or_conj_zpow_punctureLoop hne1 with hhyp | ⟨h, k, _, rfl⟩
  · exact hhyp
  · exfalso; apply hab
    rw [groupAb_conj, groupAb_zpow, groupAb_punctureLoop]
    ext <;> simp

/-- Classification of simple closed geodesics on the modular torus: a closed curve is a simple
closed geodesic if and only if it is represented by a word that, up to a `D_4` generator renaming
and cyclic rotation, is either `a` or `posSmallVarWord ns` for a positive necklace in
`NecklaceN`. -/
theorem simpleClosedGeodesic_classification {c : ClosedCurve} :
    IsSimpleClosedGeodesic c ↔
      ∃ (w : List Letter) (σ : GenRenaming),
        c = ConjClasses.mk (freeGroupEquivModularTorus (evalFreeWord w)) ∧
        ((w.map σ ~r [letA]) ∨
          ∃ ns : List ℕ, (∀ n ∈ ns, 1 ≤ n) ∧
            ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN ∧
            w.map σ ~r posSmallVarWord ns) := by
  constructor
  · intro hc
    obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
    rw [isSimpleClosedGeodesic_mk] at hc
    have hne1 : γ ≠ 1 :=
      ((isPrimitiveElem_def γ).mp ((isSimpleHyperbolicElem_def γ).mp hc).1).1
    have hgne : freeGroupEquivModularTorus.symm γ ≠ 1 := fun h ↦
      hne1 (by simpa using congrArg freeGroupEquivModularTorus h)
    obtain ⟨w, hw, hconj⟩ := exists_isCycReduced_isConj_of_ne_one hgne
    have hmk : ConjClasses.mk γ =
        ConjClasses.mk (freeGroupEquivModularTorus (evalFreeWord w)) := by
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      obtain ⟨u, hu⟩ := isConj_iff.mp hconj
      refine isConj_iff.mpr ⟨freeGroupEquivModularTorus u, ?_⟩
      rw [← hu, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    have hsimp : IsSimpleHyperbolicElem (freeGroupEquivModularTorus (evalFreeWord w)) := by
      rw [← isSimpleClosedGeodesic_mk, ← hmk, isSimpleClosedGeodesic_mk]; exact hc
    obtain ⟨_, hhyp, _⟩ := (isSimpleHyperbolicElem_def _).mp hsimp
    have ⟨hprim, hnl⟩ := (isSimpleHyperbolicElem_iff_isPrimitive_and_isNonLinkingWord hw hhyp).mp
      hsimp
    obtain ⟨σ, h1 | h2 | h3⟩ := isPrimitive_and_isNonLinkingWord_iff.mp ⟨hprim, hnl⟩
    · exact ⟨w, σ, hmk, Or.inl h1⟩
    · exfalso
      have hrot : ([letA, letB, letAInv, letBInv].map (renSymm σ)) ~r w :=
        (map_renSymm_isRotated h2).symm
      rcases hrot with ⟨k, hk⟩
      exact not_isHyperbolic_evalFreeWord_punctureWord (renSymm σ) k (hk ▸ hhyp)
    · exact ⟨w, σ, hmk, Or.inr h3⟩
  · rintro ⟨w, σ, rfl, h1 | ⟨ns, hpos, hmem, hrot⟩⟩
    · have ⟨hprim, hnl⟩ := isPrimitive_and_isNonLinkingWord_iff.mpr ⟨σ, Or.inl h1⟩
      have hab : groupAb (freeGroupEquivModularTorus (evalFreeWord w)) ≠ (0, 0) := by
        intro h0
        have h1' : curveAb (curveOfWord (w.map σ)) = (1, 0) := by
          rw [curveOfWord_eq_of_isRotated h1, curveAb_curveOfWord_eq_sum]
          simp [letterAb_letA]
        rw [curveAb_curveOfWord_map, curveOfWord_def, curveAb_mk, h0,
          (renAb_eq_zero_iff σ (0, 0)).mpr rfl] at h1'
        exact absurd (congrArg Prod.fst h1') (by decide)
      have hhyp := isHyperbolic_of_curveAb_ne_zero hab
      rw [isSimpleClosedGeodesic_mk]
      exact (isSimpleHyperbolicElem_iff_isPrimitive_and_isNonLinkingWord
        hnl.isCycReduced hhyp).mpr ⟨hprim, hnl⟩
    · have ⟨hprim, hnl⟩ :=
        isPrimitive_and_isNonLinkingWord_iff.mpr ⟨σ, Or.inr (Or.inr ⟨ns, hpos, hmem, hrot⟩)⟩
      have hne : ns ≠ [] := by
        intro h0; exact ne_nil_of_mem_necklaceN hmem (by simp [h0])
      have hab : groupAb (freeGroupEquivModularTorus (evalFreeWord w)) ≠ (0, 0) := by
        intro h0
        have h1' : curveAb (curveOfWord (w.map σ)) = ((ns.length : ℤ), (ns.sum : ℤ)) := by
          rw [curveOfWord_eq_of_isRotated hrot, curveAb_posSmallVarWord]
        rw [curveAb_curveOfWord_map, curveOfWord_def, curveAb_mk, h0,
          (renAb_eq_zero_iff σ (0, 0)).mpr rfl] at h1'
        have hlen : ns.length = 0 := by
          have := congrArg Prod.fst h1'; omega
        exact hne (List.eq_nil_of_length_eq_zero hlen)
      have hhyp := isHyperbolic_of_curveAb_ne_zero hab
      rw [isSimpleClosedGeodesic_mk]
      exact (isSimpleHyperbolicElem_iff_isPrimitive_and_isNonLinkingWord
        hnl.isCycReduced hhyp).mpr ⟨hprim, hnl⟩

/-- Forward direction of the Buser–Semmler classification (`[BS88, Theorem 6.2]`): every simple
closed curve on the modular torus is represented, up to a `D_4` generator renaming and cyclic
rotation, by `a`, `aba⁻¹b⁻¹`, or `ab^{n_1}⋯ab^{n_r}` for a positive necklace with small
variation. -/
theorem buser_semmler_forward {c : ClosedCurve} (hc : IsSimpleClosedCurve c) :
    ∃ (w : List Letter) (σ : GenRenaming),
      c = ConjClasses.mk (freeGroupEquivModularTorus (evalFreeWord w)) ∧
      ((w.map σ ~r [letA]) ∨
        (w.map σ ~r [letA, letB, letAInv, letBInv]) ∨
        ∃ ns : List ℕ, (∀ n ∈ ns, 1 ≤ n) ∧
          HasSmallVariation ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∧
          w.map σ ~r posSmallVarWord ns) := by
  rcases hc with hgeo | rfl | rfl
  · obtain ⟨w, σ, hc, h1 | ⟨ns, hpos, hmem, hrot⟩⟩ := simpleClosedGeodesic_classification.mp hgeo
    · exact ⟨w, σ, hc, Or.inl h1⟩
    · exact ⟨w, σ, hc, Or.inr (Or.inr ⟨ns, hpos, (mem_necklaceN_iff.mp hmem).1, hrot⟩)⟩
  · let idRen : GenRenaming :=
      { toFun := _root_.id
        map_inv := fun _ ↦ rfl
        bijective := Function.bijective_id }
    refine ⟨[letA, letB, letAInv, letBInv], idRen, ?_, Or.inr (Or.inl ?_)⟩
    · rw [ConjClasses.mk_eq_mk_iff_isConj]
      exact evalFreeWord_commutator_isConj_punctureLoop.symm
    · have hid : (idRen : Letter → Letter) = _root_.id := rfl
      rw [hid, List.map_id]
  · let swapRen : GenRenaming :=
      { toFun := fun x ↦ (1 - x.1, x.2)
        map_inv := fun x ↦ by rcases x with ⟨i, s⟩; simp [letterInv_def]
        bijective := by
          have hinv : Function.Involutive (fun x : Letter ↦ (1 - x.1, x.2)) := by
            rintro ⟨i, s⟩; fin_cases i <;> rfl
          exact hinv.bijective }
    refine ⟨[letB, letA, letBInv, letAInv], swapRen, ?_, Or.inr (Or.inl ?_)⟩
    · rw [ConjClasses.mk_eq_mk_iff_isConj]
      have hinv : evalFreeWord [letB, letA, letBInv, letAInv] =
          (evalFreeWord [letA, letB, letAInv, letBInv])⁻¹ := by
        rw [← evalFreeWord_wordInv, wordInv_def]
        simp [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv]
      rw [hinv, map_inv]
      obtain ⟨u, hu⟩ := isConj_iff.mp evalFreeWord_commutator_isConj_punctureLoop
      exact isConj_iff.mpr ⟨u⁻¹, by
        have h1 := congrArg Inv.inv hu
        simp only [_root_.mul_inv_rev, inv_inv] at h1
        rw [← h1]; group⟩
    · have hmap : [letB, letA, letBInv, letAInv].map swapRen =
          [letA, letB, letAInv, letBInv] := by
        simp [swapRen, letA_def, letB_def, letAInv_def, letBInv_def]
      rw [hmap]

private lemma flatten_replicate_append_self {α : Type*} (x : List α) (k : ℕ) :
    (List.replicate k x).flatten ++ x = x ++ (List.replicate k x).flatten := by
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ihm, ← List.append_assoc]

private lemma flatten_replicate_mul {α : Type*} (u : List α) (a b : ℕ) :
    (List.replicate (a * b) u).flatten =
      (List.replicate a (List.replicate b u).flatten).flatten := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, List.replicate_add, List.flatten_append, ih, List.replicate_succ,
      List.flatten_cons, flatten_replicate_append_self]

private lemma exists_primitive_root {α : Type*} :
    ∀ (ns : List α), ns ≠ [] →
      ∃ (u : List α) (d : ℕ), 1 ≤ d ∧ u.IsPrimitive ∧ (List.replicate d u).flatten = ns := by
  intro ns
  induction hn : ns.length using Nat.strong_induction_on generalizing ns with
  | _ n ih =>
    intro hne
    by_cases hp : ns.IsPrimitive
    · exact ⟨ns, 1, le_rfl, hp, by simp⟩
    · rw [isPrimitive_iff_not_concat_pow] at hp
      push Not at hp
      obtain ⟨v, d', hd', hv⟩ := hp hne
      have hv_ne : v ≠ [] := by
        intro h0; subst h0
        have hlen : ns.length = 0 := by
          rw [← hv, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
            List.length_nil, mul_zero]
        exact hne (List.eq_nil_of_length_eq_zero hlen)
      have hv_len : v.length < n := by
        rw [← hn, ← hv, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
        nlinarith
      obtain ⟨u, d₁, hd₁, hu, hdu⟩ := ih v.length hv_len v rfl hv_ne
      refine ⟨u, d' * d₁, by nlinarith, hu, ?_⟩
      rw [← hv, ← hdu, flatten_replicate_mul]

private lemma getElem_flatten_replicate {α : Type*} (u : List α) (d : ℕ) (r : ℕ)
    (hr : r < ((List.replicate d u).flatten).length) :
    ((List.replicate d u).flatten)[r] =
      u[r % u.length]'(Nat.mod_lt _ (by
        by_contra h0
        have hu0 : u.length = 0 := by omega
        rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hu0,
          mul_zero] at hr
        omega)) := by
  induction d generalizing r with
  | zero => simp at hr
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : r < u.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · push Not at hlt
      rw [List.getElem_append_right hlt]
      have hr' : r - u.length < ((List.replicate k u).flatten).length := by
        simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hr
        omega
      rw [ih (r - u.length) hr']
      congr 1
      have hmod : (r - u.length) % u.length = r % u.length := by
        conv_rhs => rw [show r = (r - u.length) + u.length by omega]
        exact (Nat.add_mod_right _ _).symm
      exact hmod

private lemma hasSmallVariationList_of_flatten_replicate {u : List ℤ} {d : ℕ} (hd : 1 ≤ d)
    (h : HasSmallVariationList (List.replicate d u).flatten) : HasSmallVariationList u := by
  have hu_ne : u ≠ [] := by
    intro h0; subst h0; exact (hasSmallVariationList_iff.mp h).1 (by simp)
  have hlen : ((List.replicate d u).flatten).length = d * u.length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hsum : ∀ (i₀ s : ℕ),
      cyclicBlockSum (List.replicate d u).flatten i₀ s = cyclicBlockSum u i₀ s := by
    intro i₀ s
    rw [cyclicBlockSum_def, cyclicBlockSum_def]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    split_ifs
    · exfalso; exact hu_ne (List.eq_nil_of_length_eq_zero (by nlinarith))
    · exfalso; exact hu_ne (List.eq_nil_of_length_eq_zero (by nlinarith))
    · exfalso; exact hu_ne (List.eq_nil_of_length_eq_zero (by nlinarith))
    · apply Finset.sum_congr rfl
      intro k _
      have hpos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
      have hr : (i₀ + k) % (d * u.length) < ((List.replicate d u).flatten).length := by
        rw [hlen]; exact Nat.mod_lt _ (Nat.mul_pos (by omega) hpos)
      rw [getElem_flatten_replicate u d ((i₀ + k) % (d * u.length)) hr]
      congr 1
      exact Nat.mod_mul_left_mod (i₀ + k) d u.length
  refine hasSmallVariationList_iff.mpr ⟨hu_ne, fun s i₀ j₀ ↦ ?_⟩
  rw [← hsum i₀.1 s, ← hsum j₀.1 s]
  exact h.abs_sub_le_one s i₀.1 j₀.1

private lemma evalFreeWord_flatten_replicate (v : List Letter) (d : ℕ) :
    evalFreeWord (List.replicate d v).flatten = evalFreeWord v ^ d := by
  induction d with
  | zero => rw [List.replicate_zero, List.flatten_nil, pow_zero, evalFreeWord_def]; rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, evalFreeWord_append, ih, pow_succ']

private lemma posSmallVarWord_flatten_replicate (u : List ℕ) (d : ℕ) :
    posSmallVarWord (List.replicate d u).flatten =
      (List.replicate d (posSmallVarWord u)).flatten := by
  induction d with
  | zero => simp [posSmallVarWord_def]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, posSmallVarWord_append, ih,
      List.replicate_succ, List.flatten_cons]

/-- Converse direction of the Buser–Semmler classification (`[BS88, Theorem 6.2]`): every word
matching one of the three Buser–Semmler forms (up to a `D_4` generator renaming and cyclic
rotation) is freely homotopic to a positive power of a simple closed curve. -/
theorem buser_semmler_converse {w : List Letter} {σ : GenRenaming}
    (h : (w.map σ ~r [letA]) ∨
      (w.map σ ~r [letA, letB, letAInv, letBInv]) ∨
      ∃ ns : List ℕ, (∀ n ∈ ns, 1 ≤ n) ∧
        HasSmallVariation ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∧
        w.map σ ~r posSmallVarWord ns) :
    ∃ (γ : modularTorusGroup) (d : ℕ), 1 ≤ d ∧
      IsSimpleClosedCurve (ConjClasses.mk γ) ∧
      ConjClasses.mk (freeGroupEquivModularTorus (evalFreeWord w)) = ConjClasses.mk (γ ^ d) := by
  rcases h with h1 | h2 | ⟨ns, hpos, hsv, hrot⟩
  · refine ⟨freeGroupEquivModularTorus (evalFreeWord w), 1, le_rfl, ?_, by simp⟩
    exact Or.inl (simpleClosedGeodesic_classification.mpr ⟨w, σ, rfl, Or.inl h1⟩)
  · refine ⟨freeGroupEquivModularTorus (evalFreeWord w), 1, le_rfl, ?_, by simp⟩
    have hrot : ([letA, letB, letAInv, letBInv].map (renSymm σ)) ~r w :=
      (map_renSymm_isRotated h2).symm
    rcases hrot with ⟨k, hk⟩
    rcases evalFreeWord_punctureWord_isConj (renSymm σ) k with hconj | hconj
    · rw [hk] at hconj
      exact Or.inr (Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj))
    · rw [hk] at hconj
      exact Or.inr (Or.inr (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj))
  · have hne : ns ≠ [] := by
      intro h0
      have hsv' : HasSmallVariationList (ns.map Int.ofNat) := (hasSmallVariation_ofList _).mp hsv
      exact (hasSmallVariationList_iff.mp hsv').1 (by simp [h0])
    obtain ⟨u, d, hd, hu_prim, hdu⟩ := exists_primitive_root ns hne
    have hu_pos : ∀ n ∈ u, 1 ≤ n := by
      intro n hn
      apply hpos n
      rw [← hdu, List.mem_flatten]
      exact ⟨u, List.mem_replicate.mpr ⟨by omega, rfl⟩, hn⟩
    have hu_sv : HasSmallVariation ((u.map Int.ofNat : List ℤ) : Cycle ℤ) := by
      rw [hasSmallVariation_ofList]
      apply hasSmallVariationList_of_flatten_replicate hd
      have hmap : (List.replicate d (u.map Int.ofNat)).flatten = ns.map Int.ofNat := by
        rw [← hdu, List.map_flatten, List.map_replicate]
      rw [hmap]
      exact (hasSmallVariation_ofList _).mp hsv
    have hu_mem : ((u.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN := by
      rw [mem_necklaceN_iff]
      refine ⟨hu_sv, ?_, Or.inl ?_⟩
      · rw [isPrimitiveNecklace_ofList]
        exact (isPrimitive_map_of_injective (fun _ _ h ↦ Int.ofNat.inj h)).mpr hu_prim
      · intro x hx
        rw [Cycle.mem_coe_iff, List.mem_map] at hx
        rcases hx with ⟨n, hn, rfl⟩
        have := hu_pos n hn
        change (0 : ℤ) < (n : ℤ)
        omega
    set v : List Letter := (posSmallVarWord u).map (renSymm σ)
    refine ⟨freeGroupEquivModularTorus (evalFreeWord v), d, hd, ?_, ?_⟩
    · refine Or.inl (simpleClosedGeodesic_classification.mpr ⟨v, σ, rfl, Or.inr ⟨u, hu_pos, hu_mem,
      ?_⟩⟩)
      have hv_map : v.map σ = posSmallVarWord u := by
        simp only [v, List.map_map]
        have hid : ((σ : Letter → Letter) ∘ (renSymm σ : Letter → Letter)) = id := by
          funext x; exact apply_renSymm_apply σ x
        rw [hid, List.map_id]
      rw [hv_map]
    · have hw_rot : w ~r (List.replicate d v).flatten := by
        have h1 := map_renSymm_isRotated hrot
        rw [← hdu, posSmallVarWord_flatten_replicate, List.map_flatten, List.map_replicate] at h1
        exact h1
      rw [← curveOfWord_def, curveOfWord_eq_of_isRotated hw_rot, curveOfWord_def,
        evalFreeWord_flatten_replicate, map_pow]


end

end Papers.arxiv_2501_15550
