module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v1), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01904.CrossRatios
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Cross-Ratio Orbits, Klein Four-Group Stabilizers, and Repair of the Quadratic Orbit

Formalizes Appendix A ("Cross-ratio orbits", `Arxiv_1.tex`) of
Alkalaev and Mandrygin (`arXiv:2507.01904v2`) under standard Lean axioms:

1. Symmetric-group action of `Equiv.Perm (Fin n)` on `EdgeSig n` compatible with
   `CrossRatioDiagram.map`, `permConfig`, `quadCrossRatio`, and `cubicCrossRatio`.
2. Klein four-group stabilizers `kleinFour4 ≤ Equiv.Perm (Fin 4)` and
   `kleinFour5 ≤ Equiv.Perm (Fin 5)` (`\eqref{sym_UW}`), isomorphisms to
   $\mathbb{Z}_2 \times \mathbb{Z}_2$, and orbit sizes $4!/4 = 6$ and $5!/4 = 30$.
3. First $\mathcal{S}_5$-orbit block `\eqref{six_W}` (`fig:pentas`) and its $5$ cyclic rotations.
4. Sound first four entries of `\eqref{six_U}`, the disproof `disproof_sixU_sigma14`
   (coset collisions and image size $4$), and the sharp repair `six_U_repaired` (`fig:quadra`).
-/

public section

namespace Papers.arxiv_2507_01904

/-! ### 1. Symmetric-Group Actions on Edge Signatures and Index Tuples -/
section Actions

/-- Bicolored chord signature `(green, orange)` of a cross-ratio diagram on `Fin n`. -/
@[ext] structure EdgeSig (n : ℕ) where
  /-- Numerator (green) chords. -/
  green : Finset (Sym2 (Fin n))
  /-- Denominator (orange) chords. -/
  orange : Finset (Sym2 (Fin n))
  deriving DecidableEq

/-- Extract the `EdgeSig` of a `CrossRatioDiagram`. -/
def EdgeSig.ofDiagram {n : ℕ} (d : CrossRatioDiagram n) : EdgeSig n :=
  ⟨d.greenEdges, d.orangeEdges⟩

/-- Definitional unfolding of `EdgeSig.ofDiagram`. -/
theorem EdgeSig.ofDiagram_def {n : ℕ} (d : CrossRatioDiagram n) :
    EdgeSig.ofDiagram d = ⟨d.greenEdges, d.orangeEdges⟩ := by with_unfolding_all rfl
@[simp] theorem EdgeSig.ofDiagram_green {n : ℕ} (d : CrossRatioDiagram n) :
    (EdgeSig.ofDiagram d).green = d.greenEdges := by with_unfolding_all rfl
@[simp] theorem EdgeSig.ofDiagram_orange {n : ℕ} (d : CrossRatioDiagram n) :
    (EdgeSig.ofDiagram d).orange = d.orangeEdges := by with_unfolding_all rfl

/-- Swap the green and orange chord sets of an `EdgeSig`. -/
def EdgeSig.swapColors {n : ℕ} (s : EdgeSig n) : EdgeSig n := ⟨s.orange, s.green⟩

/-- Definitional unfolding of `EdgeSig.swapColors`. -/
theorem EdgeSig.swapColors_def {n : ℕ} (s : EdgeSig n) :
    s.swapColors = ⟨s.orange, s.green⟩ := by with_unfolding_all rfl
@[simp] theorem EdgeSig.swapColors_green {n : ℕ} (s : EdgeSig n) :
    s.swapColors.green = s.orange := by with_unfolding_all rfl
@[simp] theorem EdgeSig.swapColors_orange {n : ℕ} (s : EdgeSig n) :
    s.swapColors.orange = s.green := by with_unfolding_all rfl
@[simp] theorem EdgeSig.swapColors_swapColors {n : ℕ} (s : EdgeSig n) :
    s.swapColors.swapColors = s := by ext <;> simp

instance (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (EdgeSig n) where
  smul π s := ⟨s.green.image (Sym2.map π), s.orange.image (Sym2.map π)⟩
  one_smul _ := EdgeSig.ext (by dsimp only [HSMul.hSMul, SMul.smul]; simp)
    (by dsimp only [HSMul.hSMul, SMul.smul]; simp)
  mul_smul _ _ _ := EdgeSig.ext
    (by dsimp only [HSMul.hSMul, SMul.smul]
        simp [Finset.image_image, Equiv.Perm.coe_mul, Sym2.map_comp])
    (by dsimp only [HSMul.hSMul, SMul.smul]
        simp [Finset.image_image, Equiv.Perm.coe_mul, Sym2.map_comp])

/-- Definitional unfolding of the `Equiv.Perm (Fin n)` action on `EdgeSig n`. -/
theorem edgeSig_smul_def {n : ℕ} (π : Equiv.Perm (Fin n)) (s : EdgeSig n) :
    π • s = ⟨s.green.image (Sym2.map π), s.orange.image (Sym2.map π)⟩ := by
  with_unfolding_all rfl
@[simp] theorem edgeSig_smul_green {n : ℕ} (π : Equiv.Perm (Fin n)) (s : EdgeSig n) :
    (π • s).green = s.green.image (Sym2.map π) := by with_unfolding_all rfl
@[simp] theorem edgeSig_smul_orange {n : ℕ} (π : Equiv.Perm (Fin n)) (s : EdgeSig n) :
    (π • s).orange = s.orange.image (Sym2.map π) := by with_unfolding_all rfl
@[simp] theorem edgeSig_smul_ofDiagram {n : ℕ} (π : Equiv.Perm (Fin n)) (d : CrossRatioDiagram n) :
    π • EdgeSig.ofDiagram d = EdgeSig.ofDiagram (d.map π) := by ext e <;> simp

/-- Color inversion commutes with the `Equiv.Perm (Fin n)` action on `EdgeSig n`. -/
theorem edgeSig_smul_swapColors {n : ℕ} (π : Equiv.Perm (Fin n)) (s : EdgeSig n) :
    π • s.swapColors = (π • s).swapColors := by ext <;> simp

/-- Canonical quadratic cross-ratio diagram on `Fin 4`. -/
def baseQuadDiagram : CrossRatioDiagram 4 := .quad 0 1 2 3

/-- Definitional unfolding of `baseQuadDiagram`. -/
theorem baseQuadDiagram_def : baseQuadDiagram = CrossRatioDiagram.quad 0 1 2 3 := by
  with_unfolding_all rfl

/-- Canonical quadratic edge signature on `Fin 4`. -/
def baseQuadSig : EdgeSig 4 := EdgeSig.ofDiagram baseQuadDiagram

/-- Definitional unfolding of `baseQuadSig`. -/
theorem baseQuadSig_def : baseQuadSig = EdgeSig.ofDiagram baseQuadDiagram := by
  with_unfolding_all rfl
@[simp] theorem baseQuadSig_smul (π : Equiv.Perm (Fin 4)) :
    π • baseQuadSig = EdgeSig.ofDiagram (.quad (π 0) (π 1) (π 2) (π 3)) := by
  rw [baseQuadSig_def, edgeSig_smul_ofDiagram, baseQuadDiagram_def, CrossRatioDiagram.map_quad]

/-- Canonical cubic cross-ratio diagram on `Fin 5`. -/
def baseCubicDiagram : CrossRatioDiagram 5 := .cubic 0 1 2 3 4

/-- Definitional unfolding of `baseCubicDiagram`. -/
theorem baseCubicDiagram_def : baseCubicDiagram = CrossRatioDiagram.cubic 0 1 2 3 4 := by
  with_unfolding_all rfl

/-- Canonical cubic edge signature on `Fin 5`. -/
def baseCubicSig : EdgeSig 5 := EdgeSig.ofDiagram baseCubicDiagram

/-- Definitional unfolding of `baseCubicSig`. -/
theorem baseCubicSig_def : baseCubicSig = EdgeSig.ofDiagram baseCubicDiagram := by
  with_unfolding_all rfl
@[simp] theorem baseCubicSig_smul (π : Equiv.Perm (Fin 5)) :
    π • baseCubicSig = EdgeSig.ofDiagram (.cubic (π 0) (π 1) (π 2) (π 3) (π 4)) := by
  rw [baseCubicSig_def, edgeSig_smul_ofDiagram, baseCubicDiagram_def, CrossRatioDiagram.map_cubic]

/-- Compatibility between `permConfig` slot reindexing and `baseQuadDiagram.map` evaluation. -/
theorem quadCrossRatio_permConfig {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (v : Fin 4 → Fin n) (π : Equiv.Perm (Fin 4)) :
    quadCrossRatio x (permConfig π v 0) (permConfig π v 1) (permConfig π v 2)
        (permConfig π v 3) = (baseQuadDiagram.map π).eval (fun i ↦ x (v i)) := by
  simp [baseQuadDiagram_def, permConfig_apply]

/-- Compatibility between `permConfig` slot reindexing and `baseCubicDiagram.map` evaluation. -/
theorem cubicCrossRatio_permConfig {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (v : Fin 5 → Fin n) (π : Equiv.Perm (Fin 5)) :
    cubicCrossRatio x (permConfig π v 0) (permConfig π v 1) (permConfig π v 2)
        (permConfig π v 3) (permConfig π v 4) =
      (baseCubicDiagram.map π).eval (fun i ↦ x (v i)) := by
  simp [baseCubicDiagram_def, permConfig_apply]

/-- Equality of quadratic `EdgeSig`s implies equality of `quadCrossRatio` for every `x` and `v`. -/
theorem quadCrossRatio_eq_of_edgeSig_eq {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (v : Fin 4 → Fin n) {π₁ π₂ : Equiv.Perm (Fin 4)} (h : π₁ • baseQuadSig = π₂ • baseQuadSig) :
    quadCrossRatio x (v (π₁ 0)) (v (π₁ 1)) (v (π₁ 2)) (v (π₁ 3)) =
      quadCrossRatio x (v (π₂ 0)) (v (π₂ 1)) (v (π₂ 2)) (v (π₂ 3)) := by
  have hv (π : Equiv.Perm (Fin 4)) : (baseQuadDiagram.map π).IsValid := by
    rw [baseQuadDiagram_def]; exact CrossRatioDiagram.IsValid.map π.injective (by simp)
  simpa [baseQuadDiagram_def, ← CrossRatioDiagram.eval_map] using
    CrossRatioDiagram.eval_eq_of_edges_eq (hv π₁) (hv π₂)
      (by simpa only [← EdgeSig.ofDiagram_green, ← edgeSig_smul_ofDiagram, ← baseQuadSig_def]
        using congrArg EdgeSig.green h)
      (by simpa only [← EdgeSig.ofDiagram_orange, ← edgeSig_smul_ofDiagram, ← baseQuadSig_def]
        using congrArg EdgeSig.orange h) (fun i ↦ x (v i))

/-- Equality of cubic `EdgeSig`s implies equality of `cubicCrossRatio` for every `x` and `v`. -/
theorem cubicCrossRatio_eq_of_edgeSig_eq {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (v : Fin 5 → Fin n) {π₁ π₂ : Equiv.Perm (Fin 5)}
    (h : π₁ • baseCubicSig = π₂ • baseCubicSig) :
    cubicCrossRatio x (v (π₁ 0)) (v (π₁ 1)) (v (π₁ 2)) (v (π₁ 3)) (v (π₁ 4)) =
      cubicCrossRatio x (v (π₂ 0)) (v (π₂ 1)) (v (π₂ 2)) (v (π₂ 3)) (v (π₂ 4)) := by
  have hv (π : Equiv.Perm (Fin 5)) : (baseCubicDiagram.map π).IsValid := by
    rw [baseCubicDiagram_def]; exact CrossRatioDiagram.IsValid.map π.injective (by simp)
  simpa [baseCubicDiagram_def, ← CrossRatioDiagram.eval_map] using
    CrossRatioDiagram.eval_eq_of_edges_eq (hv π₁) (hv π₂)
      (by simpa only [← EdgeSig.ofDiagram_green, ← edgeSig_smul_ofDiagram, ← baseCubicSig_def]
        using congrArg EdgeSig.green h)
      (by simpa only [← EdgeSig.ofDiagram_orange, ← edgeSig_smul_ofDiagram, ← baseCubicSig_def]
        using congrArg EdgeSig.orange h) (fun i ↦ x (v i))

end Actions

/-! ### 2. Klein Four-Group Stabilizers and Orbit Lengths -/
section Stabilizers

private def pairHas {α : Type*} (u v a b : α) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

private instance {α : Type*} [DecidableEq α] (u v a b : α) : Decidable (pairHas u v a b) :=
  inferInstanceAs (Decidable ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))

private theorem quadSig_eq_iff (π₁ π₂ : Equiv.Perm (Fin 4)) :
    π₁ • baseQuadSig = π₂ • baseQuadSig ↔
      (∀ u v : Fin 4, (pairHas u v (π₁ 0) (π₁ 1) ∨ pairHas u v (π₁ 2) (π₁ 3)) ↔
        (pairHas u v (π₂ 0) (π₂ 1) ∨ pairHas u v (π₂ 2) (π₂ 3))) ∧
      (∀ u v : Fin 4, (pairHas u v (π₁ 0) (π₁ 2) ∨ pairHas u v (π₁ 1) (π₁ 3)) ↔
        (pairHas u v (π₂ 0) (π₂ 2) ∨ pairHas u v (π₂ 1) (π₂ 3))) := by
  rw [baseQuadSig_smul, baseQuadSig_smul, EdgeSig.ext_iff]
  simp only [EdgeSig.ofDiagram_green, EdgeSig.ofDiagram_orange, CrossRatioDiagram.greenEdges_quad,
    CrossRatioDiagram.orangeEdges_quad, Finset.ext_iff, Sym2.forall, Finset.mem_insert,
    Finset.mem_singleton, Sym2.eq_iff]; rfl

private theorem quadSig_eq_swapColors_iff (π₁ π₂ : Equiv.Perm (Fin 4)) :
    π₁ • baseQuadSig = (π₂ • baseQuadSig).swapColors ↔
      (∀ u v : Fin 4, (pairHas u v (π₁ 0) (π₁ 1) ∨ pairHas u v (π₁ 2) (π₁ 3)) ↔
        (pairHas u v (π₂ 0) (π₂ 2) ∨ pairHas u v (π₂ 1) (π₂ 3))) ∧
      (∀ u v : Fin 4, (pairHas u v (π₁ 0) (π₁ 2) ∨ pairHas u v (π₁ 1) (π₁ 3)) ↔
        (pairHas u v (π₂ 0) (π₂ 1) ∨ pairHas u v (π₂ 2) (π₂ 3))) := by
  rw [baseQuadSig_smul, baseQuadSig_smul, EdgeSig.ext_iff]
  simp only [EdgeSig.swapColors_green, EdgeSig.swapColors_orange, EdgeSig.ofDiagram_green,
    EdgeSig.ofDiagram_orange, CrossRatioDiagram.greenEdges_quad,
    CrossRatioDiagram.orangeEdges_quad, Finset.ext_iff, Sym2.forall, Finset.mem_insert,
    Finset.mem_singleton, Sym2.eq_iff]; rfl

private theorem cubicSig_eq_iff (π₁ π₂ : Equiv.Perm (Fin 5)) :
    π₁ • baseCubicSig = π₂ • baseCubicSig ↔
      (∀ u v : Fin 5, (pairHas u v (π₁ 0) (π₁ 1) ∨ pairHas u v (π₁ 1) (π₁ 2) ∨
          pairHas u v (π₁ 3) (π₁ 4)) ↔
        (pairHas u v (π₂ 0) (π₂ 1) ∨ pairHas u v (π₂ 1) (π₂ 2) ∨
          pairHas u v (π₂ 3) (π₂ 4))) ∧
      (∀ u v : Fin 5, (pairHas u v (π₁ 0) (π₁ 2) ∨ pairHas u v (π₁ 1) (π₁ 3) ∨
          pairHas u v (π₁ 1) (π₁ 4)) ↔
        (pairHas u v (π₂ 0) (π₂ 2) ∨ pairHas u v (π₂ 1) (π₂ 3) ∨
          pairHas u v (π₂ 1) (π₂ 4))) := by
  rw [baseCubicSig_smul, baseCubicSig_smul, EdgeSig.ext_iff]
  simp only [EdgeSig.ofDiagram_green, EdgeSig.ofDiagram_orange, CrossRatioDiagram.greenEdges_cubic,
    CrossRatioDiagram.orangeEdges_cubic, Finset.ext_iff, Sym2.forall, Finset.mem_insert,
    Finset.mem_singleton, Sym2.eq_iff]; rfl

private def kleinSubgroup {G : Type*} [Group G] (a b : G)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hcomm : a * b = b * a) : Subgroup G where
  carrier := {x | x = 1 ∨ x = a ∨ x = b ∨ x = a * b}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    have hba : b * a = a * b := hcomm.symm
    have haab : a * (a * b) = b := by rw [← mul_assoc, ha2, one_mul]
    have habb : a * b * b = a := by rw [mul_assoc, hb2, mul_one]
    have hbab : b * (a * b) = a := by rw [← mul_assoc, hba, mul_assoc, hb2, mul_one]
    have haba : a * b * a = b := by rw [mul_assoc, hba, ← mul_assoc, ha2, one_mul]
    have habab : (a * b) * (a * b) = 1 := by rw [mul_assoc a b _, hbab, ha2]
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [ha2, hb2, hba, haab, habb, hbab, haba, habab]
  inv_mem' {x} hx := by
    have ha1 : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
    have hb1 : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
    rcases hx with rfl | rfl | rfl | rfl <;> simp [ha1, hb1, hcomm]

private theorem z2_cases (u : Multiplicative (ZMod 2)) :
    u = 1 ∨ u = Multiplicative.ofAdd 1 := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u.toAdd with h | h
  · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h))
  · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h))

private def kleinEquiv {G : Type*} [Group G] [DecidableEq G] (a b : G)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hcomm : a * b = b * a)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) :
    kleinSubgroup a b ha2 hb2 hcomm ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  have he1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by rw [ne_eq, ofAdd_eq_one]; decide
  have he1sq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
    rw [← ofAdd_add]; exact congrArg Multiplicative.ofAdd (by decide)
  have hab1 : a * b ≠ 1 := fun h ↦ hab (by rw [← mul_one a, ← hb2, ← mul_assoc, h, one_mul])
  have haab : a * b ≠ a := fun h ↦ hb1 (mul_left_cancel (h.trans (mul_one a).symm))
  have hbab : a * b ≠ b := fun h ↦ ha1 (mul_right_cancel (h.trans (one_mul b).symm))
  have hba : b * a = a * b := hcomm.symm
  have haab' : a * (a * b) = b := by rw [← mul_assoc, ha2, one_mul]
  have habb : a * b * b = a := by rw [mul_assoc, hb2, mul_one]
  have hbab' : b * (a * b) = a := by rw [← mul_assoc, hba, mul_assoc, hb2, mul_one]
  have haba : a * b * a = b := by rw [mul_assoc, hba, ← mul_assoc, ha2, one_mul]
  have habab : (a * b) * (a * b) = 1 := by rw [mul_assoc a b _, hbab', ha2]
  MulEquiv.symm
    { toFun := fun (u, v) ↦ ⟨(if u = 1 then 1 else a) * (if v = 1 then 1 else b), by
        change _ ∈ ({x | x = 1 ∨ x = a ∨ x = b ∨ x = a * b} : Set G)
        rcases z2_cases u with rfl | rfl <;> rcases z2_cases v with rfl | rfl <;> simp [he1]⟩
      invFun := fun ⟨x, _⟩ ↦
        if x = 1 then (1, 1) else if x = a then (Multiplicative.ofAdd 1, 1)
        else if x = b then (1, Multiplicative.ofAdd 1)
        else (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
      left_inv := fun (u, v) ↦ by
        rcases z2_cases u with rfl | rfl <;> rcases z2_cases v with rfl | rfl <;>
          simp [he1, ha1, hb1, hab.symm, hab1, haab, hbab]
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [he1, ha1, hb1, hab.symm, hab1, haab, hbab])
      map_mul' := fun (u₁, v₁) (u₂, v₂) ↦ Subtype.ext (by
        rcases z2_cases u₁ with rfl | rfl <;> rcases z2_cases v₁ with rfl | rfl <;>
          rcases z2_cases u₂ with rfl | rfl <;> rcases z2_cases v₂ with rfl | rfl <;>
          simp only [Subgroup.coe_mul, he1, he1sq, ite_true, ite_false, one_mul, mul_one, ha2,
            hb2, hba, haab', habb, hbab', haba, habab]) }

private theorem card_orbit_of_stab {n m k : ℕ} {s : EdgeSig n}
    (hk : Nat.card (MulAction.stabilizer (Equiv.Perm (Fin n)) s) = k)
    (hdiv : k * m = Nat.factorial n) (hk0 : 0 < k) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin n)) s) = m := by
  have h := Subgroup.card_mul_index (MulAction.stabilizer (Equiv.Perm (Fin n)) s)
  rw [hk, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ s), ← Subgroup.index_eq_card]
  exact Nat.mul_left_cancel hk0 (h.trans hdiv.symm)

/-- The Klein four-group realization in `Equiv.Perm (Fin 4)` stabilizing `quadCrossRatio`. -/
def kleinFour4 : Subgroup (Equiv.Perm (Fin 4)) :=
  kleinSubgroup (Equiv.swap 0 1 * Equiv.swap 2 3) (Equiv.swap 0 2 * Equiv.swap 1 3)
    (by decide) (by decide) (by decide)

/-- Definitional characterization of `kleinFour4`. -/
theorem kleinFour4_def (π : Equiv.Perm (Fin 4)) :
    (π ∈ kleinFour4) = (π = 1 ∨ π = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      π = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ π = Equiv.swap 0 3 * Equiv.swap 1 2) := by
  have hm : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * (Equiv.swap 0 2 * Equiv.swap 1 3) =
      Equiv.swap 0 3 * Equiv.swap 1 2 := by decide
  with_unfolding_all (simp [kleinFour4, kleinSubgroup, hm])

@[simp] theorem mem_kleinFour4_iff (π : Equiv.Perm (Fin 4)) :
    π ∈ kleinFour4 ↔ π = 1 ∨ π = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      π = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ π = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  rw [kleinFour4_def]

/-- Explicit group isomorphism between `kleinFour4` and `ZMod 2 × ZMod 2` (multiplicatively). -/
def kleinFour4Equiv : kleinFour4 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  kleinEquiv _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp] theorem kleinFour4Equiv_symm_apply (u v : Multiplicative (ZMod 2)) :
    (kleinFour4Equiv.symm (u, v) : Equiv.Perm (Fin 4)) =
      (if u = 1 then 1 else Equiv.swap 0 1 * Equiv.swap 2 3) *
        (if v = 1 then 1 else Equiv.swap 0 2 * Equiv.swap 1 3) := by
  with_unfolding_all rfl

/-- Cardinality $|V| = 4$ of `kleinFour4`. -/
theorem card_kleinFour4 : Nat.card kleinFour4 = 4 := by
  rw [Nat.card_congr (kleinFour4Equiv.toEquiv.trans
    (Equiv.prodCongr Multiplicative.toAdd Multiplicative.toAdd)), Nat.card_prod, Nat.card_zmod]

/-- The stabilizer of `baseQuadSig` in `Equiv.Perm (Fin 4)` is `kleinFour4`. -/
theorem stabilizer_baseQuadSig :
    MulAction.stabilizer (Equiv.Perm (Fin 4)) baseQuadSig = kleinFour4 := by
  ext π; rw [MulAction.mem_stabilizer_iff, mem_kleinFour4_iff]; constructor
  · intro h
    conv at h => rhs; rw [← one_smul (Equiv.Perm (Fin 4)) baseQuadSig]
    have hq := (quadSig_eq_iff π 1).mp h
    have hg1 := (hq.1 (π 0) (π 1)).mp (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have hg2 := (hq.1 (π 2) (π 3)).mp (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have ho1 := (hq.2 (π 0) (π 2)).mp (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have h01 := π.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have h02 := π.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have h03 := π.injective.ne (by decide : (0 : Fin 4) ≠ 3)
    have h12 := π.injective.ne (by decide : (1 : Fin 4) ≠ 2)
    have h13 := π.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    have h23 := π.injective.ne (by decide : (2 : Fin 4) ≠ 3)
    have hmk (σ : Equiv.Perm (Fin 4)) (h0 : π 0 = σ 0) (h1 : π 1 = σ 1)
        (h2 : π 2 = σ 2) (h3 : π 3 = σ 3) : π = σ :=
      Equiv.Perm.ext fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
    simp only [pairHas, Equiv.Perm.one_apply] at hg1 hg2 ho1
    rcases hg1 with (⟨a0, a1⟩ | ⟨a0, a1⟩) | (⟨a0, a1⟩ | ⟨a0, a1⟩) <;>
      rcases hg2 with (⟨a2, a3⟩ | ⟨a2, a3⟩) | (⟨a2, a3⟩ | ⟨a2, a3⟩) <;>
      rcases ho1 with (⟨b0, b2⟩ | ⟨b0, b2⟩) | (⟨b0, b2⟩ | ⟨b0, b2⟩)
    all_goals first
      | (exfalso; omega)
      | exact Or.inl (hmk _ a0 a1 a2 a3)
      | exact Or.inr (Or.inl (hmk _ (a0.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide))))
      | exact Or.inr (Or.inr (Or.inl (hmk _ (a0.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide)))))
      | exact Or.inr (Or.inr (Or.inr (hmk _ (a0.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide)))))
  · rintro (rfl | rfl | rfl | rfl)
    · rw [one_smul]
    all_goals conv => rhs; rw [← one_smul (Equiv.Perm (Fin 4)) baseQuadSig]
    all_goals rw [quadSig_eq_iff]; decide

/-- The $\mathcal{S}_4$-orbit of `baseQuadSig` has cardinality $4!/4 = 6$. -/
theorem card_orbit_baseQuadSig :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 4)) baseQuadSig) = 6 :=
  card_orbit_of_stab (by rw [stabilizer_baseQuadSig, card_kleinFour4]) (by decide) (by decide)

/-- Algebraic invariance of `quadCrossRatio` under `kleinFour4`. -/
theorem quadCrossRatio_mem_kleinFour4 {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (v : Fin 4 → Fin n) {π : Equiv.Perm (Fin 4)} (hπ : π ∈ kleinFour4) :
    quadCrossRatio x (v (π 0)) (v (π 1)) (v (π 2)) (v (π 3)) =
      quadCrossRatio x (v 0) (v 1) (v 2) (v 3) := by
  have hstab : π • baseQuadSig = (1 : Equiv.Perm (Fin 4)) • baseQuadSig := by
    rw [one_smul, ← MulAction.mem_stabilizer_iff, stabilizer_baseQuadSig]; exact hπ
  simpa using quadCrossRatio_eq_of_edgeSig_eq x v hstab

/-- The Klein four-group realization in `Equiv.Perm (Fin 5)` stabilizing `cubicCrossRatio`. -/
def kleinFour5 : Subgroup (Equiv.Perm (Fin 5)) :=
  kleinSubgroup (Equiv.swap 0 2) (Equiv.swap 3 4) (by decide) (by decide) (by decide)

/-- Definitional characterization of `kleinFour5`. -/
theorem kleinFour5_def (π : Equiv.Perm (Fin 5)) :
    (π ∈ kleinFour5) = (π = 1 ∨ π = Equiv.swap 0 2 ∨ π = Equiv.swap 3 4 ∨
      π = Equiv.swap 0 2 * Equiv.swap 3 4) := by
  with_unfolding_all (simp [kleinFour5, kleinSubgroup])

@[simp] theorem mem_kleinFour5_iff (π : Equiv.Perm (Fin 5)) :
    π ∈ kleinFour5 ↔ π = 1 ∨ π = Equiv.swap 0 2 ∨ π = Equiv.swap 3 4 ∨
      π = Equiv.swap 0 2 * Equiv.swap 3 4 := by
  rw [kleinFour5_def]

/-- Explicit group isomorphism between `kleinFour5` and `ZMod 2 × ZMod 2` (multiplicatively). -/
def kleinFour5Equiv : kleinFour5 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  kleinEquiv _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp] theorem kleinFour5Equiv_symm_apply (u v : Multiplicative (ZMod 2)) :
    (kleinFour5Equiv.symm (u, v) : Equiv.Perm (Fin 5)) =
      (if u = 1 then 1 else Equiv.swap 0 2) * (if v = 1 then 1 else Equiv.swap 3 4) := by
  with_unfolding_all rfl

/-- Cardinality $|V| = 4$ of `kleinFour5`. -/
theorem card_kleinFour5 : Nat.card kleinFour5 = 4 := by
  rw [Nat.card_congr (kleinFour5Equiv.toEquiv.trans
    (Equiv.prodCongr Multiplicative.toAdd Multiplicative.toAdd)), Nat.card_prod, Nat.card_zmod]

/-- The stabilizer of `baseCubicSig` in `Equiv.Perm (Fin 5)` is `kleinFour5`. -/
theorem stabilizer_baseCubicSig :
    MulAction.stabilizer (Equiv.Perm (Fin 5)) baseCubicSig = kleinFour5 := by
  ext π; rw [MulAction.mem_stabilizer_iff, mem_kleinFour5_iff]; constructor
  · intro h
    conv at h => rhs; rw [← one_smul (Equiv.Perm (Fin 5)) baseCubicSig]
    have hc := (cubicSig_eq_iff π 1).mp h
    have hg1 := (hc.1 (π 0) (π 1)).mp (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have hg2 := (hc.1 (π 1) (π 2)).mp (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    have hg3 := (hc.1 (π 3) (π 4)).mp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h01 := π.injective.ne (by decide : (0 : Fin 5) ≠ 1)
    have h02 := π.injective.ne (by decide : (0 : Fin 5) ≠ 2)
    have h03 := π.injective.ne (by decide : (0 : Fin 5) ≠ 3)
    have h04 := π.injective.ne (by decide : (0 : Fin 5) ≠ 4)
    have h12 := π.injective.ne (by decide : (1 : Fin 5) ≠ 2)
    have h13 := π.injective.ne (by decide : (1 : Fin 5) ≠ 3)
    have h14 := π.injective.ne (by decide : (1 : Fin 5) ≠ 4)
    have h23 := π.injective.ne (by decide : (2 : Fin 5) ≠ 3)
    have h24 := π.injective.ne (by decide : (2 : Fin 5) ≠ 4)
    have h34 := π.injective.ne (by decide : (3 : Fin 5) ≠ 4)
    have hmk (σ : Equiv.Perm (Fin 5)) (h0 : π 0 = σ 0) (h1 : π 1 = σ 1) (h2 : π 2 = σ 2)
        (h3 : π 3 = σ 3) (h4 : π 4 = σ 4) : π = σ :=
      Equiv.Perm.ext fun | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4
    simp only [pairHas, Equiv.Perm.one_apply] at hg1 hg2 hg3
    rcases hg1 with (⟨a0, a1⟩ | ⟨a0, a1⟩) | (⟨a0, a1⟩ | ⟨a0, a1⟩) | (⟨a0, a1⟩ | ⟨a0, a1⟩) <;>
      rcases hg2 with (⟨b1, a2⟩ | ⟨b1, a2⟩) | (⟨b1, a2⟩ | ⟨b1, a2⟩) | (⟨b1, a2⟩ | ⟨b1, a2⟩) <;>
      rcases hg3 with (⟨a3, a4⟩ | ⟨a3, a4⟩) | (⟨a3, a4⟩ | ⟨a3, a4⟩) | (⟨a3, a4⟩ | ⟨a3, a4⟩)
    all_goals first
      | (exfalso; omega)
      | exact Or.inl (hmk _ a0 a1 a2 a3 a4)
      | exact Or.inr (Or.inl (hmk _ (a0.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide)) (a4.trans (by decide))))
      | exact Or.inr (Or.inr (Or.inl (hmk _ (a0.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide)) (a4.trans (by decide)))))
      | exact Or.inr (Or.inr (Or.inr (hmk _ (a0.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide)) (a4.trans (by decide)))))
  · rintro (rfl | rfl | rfl | rfl)
    · rw [one_smul]
    all_goals conv => rhs; rw [← one_smul (Equiv.Perm (Fin 5)) baseCubicSig]
    all_goals rw [cubicSig_eq_iff]; decide

/-- The $\mathcal{S}_5$-orbit of `baseCubicSig` has cardinality $5!/4 = 30$. -/
theorem card_orbit_baseCubicSig :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 5)) baseCubicSig) = 30 :=
  card_orbit_of_stab (by rw [stabilizer_baseCubicSig, card_kleinFour5]) (by decide) (by decide)

/-- Algebraic invariance of `cubicCrossRatio` under `kleinFour5`. -/
theorem cubicCrossRatio_mem_kleinFour5 {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (v : Fin 5 → Fin n) {π : Equiv.Perm (Fin 5)} (hπ : π ∈ kleinFour5) :
    cubicCrossRatio x (v (π 0)) (v (π 1)) (v (π 2)) (v (π 3)) (v (π 4)) =
      cubicCrossRatio x (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have hstab : π • baseCubicSig = (1 : Equiv.Perm (Fin 5)) • baseCubicSig := by
    rw [one_smul, ← MulAction.mem_stabilizer_iff, stabilizer_baseCubicSig]; exact hπ
  simpa using cubicCrossRatio_eq_of_edgeSig_eq x v hstab

end Stabilizers

/-! ### 3. First Six Elements of the Cubic Orbit and Cyclic Rotations -/
section CubicOrbit

/-- The six permutations in `Equiv.Perm (Fin 5)` fixing index `1` and generating the first
block of the cubic cross-ratio orbit: `1`, `σ₃₄`, `σ₁₅`, `σ₁₄σ₃₅`, `σ₃₅`, `σ₁₄`. -/
def sixWPerms : Fin 6 → Equiv.Perm (Fin 5)
  | 0 => 1 | 1 => Equiv.swap 2 3 | 2 => Equiv.swap 0 4
  | 3 => Equiv.swap 0 3 * Equiv.swap 2 4 | 4 => Equiv.swap 2 4 | 5 => Equiv.swap 0 3

/-- Definitional unfolding of `sixWPerms`. -/
theorem sixWPerms_def : sixWPerms = fun k : Fin 6 ↦ match k with
    | 0 => 1 | 1 => Equiv.swap 2 3 | 2 => Equiv.swap 0 4
    | 3 => Equiv.swap 0 3 * Equiv.swap 2 4 | 4 => Equiv.swap 2 4 | 5 => Equiv.swap 0 3 := by
  with_unfolding_all (funext k; fin_cases k <;> rfl)

@[simp] theorem sixWPerms_zero : sixWPerms 0 = 1 := by with_unfolding_all rfl
@[simp] theorem sixWPerms_one : sixWPerms 1 = Equiv.swap 2 3 := by with_unfolding_all rfl
@[simp] theorem sixWPerms_two : sixWPerms 2 = Equiv.swap 0 4 := by with_unfolding_all rfl
@[simp] theorem sixWPerms_three : sixWPerms 3 = Equiv.swap 0 3 * Equiv.swap 2 4 := by
  with_unfolding_all rfl
@[simp] theorem sixWPerms_four : sixWPerms 4 = Equiv.swap 2 4 := by with_unfolding_all rfl
@[simp] theorem sixWPerms_five : sixWPerms 5 = Equiv.swap 0 3 := by with_unfolding_all rfl

private theorem sixWPerms_fix_one (k : Fin 6) : sixWPerms k 1 = 1 := by
  rw [sixWPerms_def]; fin_cases k <;> decide

/-- All six explicit formulas of the first $\mathcal{S}_5$-orbit block for `cubicCrossRatio`. -/
theorem sixW_eval_eq {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : Fin 5 → Fin n) :
    (cubicCrossRatio x (v (sixWPerms 0 0)) (v (sixWPerms 0 1)) (v (sixWPerms 0 2))
        (v (sixWPerms 0 3)) (v (sixWPerms 0 4)) =
      cubicCrossRatio x (v 0) (v 1) (v 2) (v 3) (v 4)) ∧
    (cubicCrossRatio x (v (sixWPerms 1 0)) (v (sixWPerms 1 1)) (v (sixWPerms 1 2))
        (v (sixWPerms 1 3)) (v (sixWPerms 1 4)) =
      cubicCrossRatio x (v 0) (v 1) (v 3) (v 2) (v 4)) ∧
    (cubicCrossRatio x (v (sixWPerms 2 0)) (v (sixWPerms 2 1)) (v (sixWPerms 2 2))
        (v (sixWPerms 2 3)) (v (sixWPerms 2 4)) =
      cubicCrossRatio x (v 4) (v 1) (v 2) (v 3) (v 0)) ∧
    (cubicCrossRatio x (v (sixWPerms 3 0)) (v (sixWPerms 3 1)) (v (sixWPerms 3 2))
        (v (sixWPerms 3 3)) (v (sixWPerms 3 4)) =
      cubicCrossRatio x (v 3) (v 1) (v 4) (v 0) (v 2)) ∧
    (cubicCrossRatio x (v (sixWPerms 4 0)) (v (sixWPerms 4 1)) (v (sixWPerms 4 2))
        (v (sixWPerms 4 3)) (v (sixWPerms 4 4)) =
      cubicCrossRatio x (v 0) (v 1) (v 4) (v 3) (v 2)) ∧
    (cubicCrossRatio x (v (sixWPerms 5 0)) (v (sixWPerms 5 1)) (v (sixWPerms 5 2))
        (v (sixWPerms 5 3)) (v (sixWPerms 5 4)) =
      cubicCrossRatio x (v 3) (v 1) (v 2) (v 0) (v 4)) := by
  simp [Equiv.swap_apply_def, Fin.ext_iff]

/-- The six permutations `sixWPerms` yield six pairwise distinct elements in the
$\mathcal{S}_5$-orbit of `baseCubicSig`. -/
theorem sixW_edgeSig_injective :
    Function.Injective (fun k : Fin 6 ↦ sixWPerms k • baseCubicSig) := by
  intro k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> first
    | rfl | exact absurd h (by rw [sixWPerms_def, cubicSig_eq_iff]; decide)

/-- The $30$ permutations obtained by rotating `sixWPerms` by the five powers of `cycShift 5`. -/
def thirtyWPerms (p : Fin 5 × Fin 6) : Equiv.Perm (Fin 5) :=
  cycShift 5 ^ p.1.1 * sixWPerms p.2

/-- Definitional unfolding of `thirtyWPerms`. -/
theorem thirtyWPerms_def :
    thirtyWPerms = fun p : Fin 5 × Fin 6 ↦ cycShift 5 ^ p.1.1 * sixWPerms p.2 := by
  with_unfolding_all rfl
@[simp] theorem thirtyWPerms_apply (p : Fin 5 × Fin 6) :
    thirtyWPerms p = cycShift 5 ^ p.1.1 * sixWPerms p.2 := by with_unfolding_all rfl

private theorem cubicSig_green_hub_eq {π₁ π₂ : Equiv.Perm (Fin 5)}
    (h : π₁ • baseCubicSig = π₂ • baseCubicSig) : π₁ 1 = π₂ 1 := by
  have hg := (cubicSig_eq_iff π₁ π₂).mp h |>.1
  have h10 := (hg (π₁ 1) (π₁ 0)).mp (Or.inl (Or.inr ⟨rfl, rfl⟩))
  have h12 := (hg (π₁ 1) (π₁ 2)).mp (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
  have h02 : π₁ 0 ≠ π₁ 2 := π₁.injective.ne (by decide)
  rcases h10 with (⟨a1, a0⟩ | ⟨a1, a0⟩) | (⟨a1, a0⟩ | ⟨a1, a0⟩) | (⟨a1, a0⟩ | ⟨a1, a0⟩) <;>
    rcases h12 with (⟨b1, b2⟩ | ⟨b1, b2⟩) | (⟨b1, b2⟩ | ⟨b1, b2⟩) | (⟨b1, b2⟩ | ⟨b1, b2⟩)
  all_goals (
    first
    | exact a1
    | exact b1
    | exact absurd (a1.symm.trans b1) (π₂.injective.ne (by decide))
    | exact absurd (a0.trans b2.symm) h02)

/-- The $5 \times 6 = 30$ cyclically rotated permutations `thirtyWPerms` biject onto the full
$30$-element $\mathcal{S}_5$-orbit of `baseCubicSig`. -/
theorem thirtyWPerms_orbit_bijective :
    Function.Bijective (fun p : Fin 5 × Fin 6 ↦
      (⟨thirtyWPerms p • baseCubicSig, MulAction.mem_orbit _ _⟩ :
        MulAction.orbit (Equiv.Perm (Fin 5)) baseCubicSig)) := by
  classical
  have hinj : Function.Injective (fun p : Fin 5 × Fin 6 ↦
      (⟨thirtyWPerms p • baseCubicSig, MulAction.mem_orbit _ _⟩ :
        MulAction.orbit (Equiv.Perm (Fin 5)) baseCubicSig)) := by
    rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ h
    have hsig : thirtyWPerms (r₁, k₁) • baseCubicSig =
        thirtyWPerms (r₂, k₂) • baseCubicSig := congrArg Subtype.val h
    have hub := cubicSig_green_hub_eq hsig
    simp only [thirtyWPerms_apply, Equiv.Perm.mul_apply, sixWPerms_fix_one,
      Fin.ext_iff, val_cycShift_pow, Fin.val_one] at hub
    have hr : r₁ = r₂ := Fin.ext (by omega)
    subst hr; simp only [thirtyWPerms_apply, mul_smul] at hsig
    have hk_sig := congrArg ((cycShift 5 ^ r₁.1)⁻¹ • ·) hsig
    simp only [inv_smul_smul] at hk_sig
    exact Prod.ext rfl (sixW_edgeSig_injective hk_sig)
  have hfin : Finite (MulAction.orbit (Equiv.Perm (Fin 5)) baseCubicSig) :=
    Nat.finite_of_card_ne_zero (by rw [card_orbit_baseCubicSig]; decide)
  let _ : Fintype (MulAction.orbit (Equiv.Perm (Fin 5)) baseCubicSig) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, card_orbit_baseCubicSig]⟩

end CubicOrbit

/-! ### 4. Quadratic Orbit: Disproof and Sharp Repair -/
section QuadOrbitRepair

/-- The first four sound identities for `quadCrossRatio` under `{1, σ₁₂, σ₁₃, σ₂₃}`. -/
theorem sixU_first_four {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : Fin 4 → Fin n) :
    (quadCrossRatio x (v ((1 : Equiv.Perm (Fin 4)) 0)) (v ((1 : Equiv.Perm (Fin 4)) 1))
        (v ((1 : Equiv.Perm (Fin 4)) 2)) (v ((1 : Equiv.Perm (Fin 4)) 3)) =
      quadCrossRatio x (v 0) (v 1) (v 2) (v 3)) ∧
    (quadCrossRatio x (v (Equiv.swap (0 : Fin 4) 1 0)) (v (Equiv.swap 0 1 1))
        (v (Equiv.swap 0 1 2)) (v (Equiv.swap 0 1 3)) =
      quadCrossRatio x (v 1) (v 0) (v 2) (v 3)) ∧
    (quadCrossRatio x (v (Equiv.swap (0 : Fin 4) 2 0)) (v (Equiv.swap 0 2 1))
        (v (Equiv.swap 0 2 2)) (v (Equiv.swap 0 2 3)) =
      quadCrossRatio x (v 2) (v 1) (v 0) (v 3)) ∧
    (quadCrossRatio x (v (Equiv.swap (1 : Fin 4) 2 0)) (v (Equiv.swap 1 2 1))
        (v (Equiv.swap 1 2 2)) (v (Equiv.swap 1 2 3)) =
      quadCrossRatio x (v 0) (v 2) (v 1) (v 3)) := by
  simp [Equiv.swap_apply_def, Fin.ext_iff]

/-- The first four permutations `{1, σ₁₂, σ₁₃, σ₂₃}` give pairwise distinct `EdgeSig`s. -/
theorem sixU_first_four_distinct :
    Function.Injective (fun k : Fin 4 ↦
      (![(1 : Equiv.Perm (Fin 4)), Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2] k) •
        baseQuadSig) := by
  intro k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> first
    | rfl | exact absurd h (by dsimp only; rw [quadSig_eq_iff]; decide)

/-- Concrete $D = 1$, $n = 4$ Euclidean point configuration `![0, 1, 3, 7]` separating all six
elements of the $\mathcal{S}_4$-orbit of `baseQuadSig`. -/
noncomputable def quadOrbitWitness : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 (fun _ ↦ (![(0 : ℝ), 1, 3, 7] : Fin 4 → ℝ) i)

/-- Definitional unfolding of `quadOrbitWitness`. -/
theorem quadOrbitWitness_def :
    quadOrbitWitness =
      fun i : Fin 4 ↦ WithLp.toLp 2 (fun _ ↦ (![(0 : ℝ), 1, 3, 7] : Fin 4 → ℝ) i) := by
  with_unfolding_all rfl

/-- All four points in `quadOrbitWitness` are pairwise distinct. -/
theorem quadOrbitWitness_injective : Function.Injective quadOrbitWitness := by
  intro i j h
  have hv : (![(0 : ℝ), 1, 3, 7] : Fin 4 → ℝ) i = (![(0 : ℝ), 1, 3, 7] : Fin 4 → ℝ) j := by
    simpa [quadOrbitWitness_def] using congrFun (congrArg WithLp.ofLp h) 0
  fin_cases i <;> fin_cases j <;> first | rfl | (dsimp only at hv; norm_num at hv)

private theorem quadOrbitWitness_sqDist (i j : Fin 4) :
    sqDist quadOrbitWitness i j =
      ((![(0 : ℝ), 1, 3, 7] : Fin 4 → ℝ) i - (![(0 : ℝ), 1, 3, 7] : Fin 4 → ℝ) j) ^ 2 := by
  rw [sqDist_apply, quadOrbitWitness_def, EuclideanSpace.norm_sq_eq]; simp

/-- Disproof of the fifth identity and coset-enumeration claims in Appendix A under all standing
hypotheses ($D \ge 1$, $n \ge 4$, injective $x$, injective $v$): $\sigma_{14} \circ U = U_{4231}$
differs from $U_{1423}$ (with $81/4 \ne 49/4$ at `quadOrbitWitness`), $\sigma_{14}$ collides with
$\sigma_{23}$ modulo `kleinFour4`, $\sigma_{24}$ collides with $\sigma_{13}$ modulo `kleinFour4`,
and the six-element transposition list produces only four distinct orbit elements. -/
theorem disproof_sixU_sigma14 :
    (¬ ∀ (D n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : Fin 4 → Fin n),
      1 ≤ D → 4 ≤ n → Function.Injective x → Function.Injective v →
      quadCrossRatio x (v ((Equiv.swap (0 : Fin 4) 3) 0)) (v ((Equiv.swap 0 3) 1))
        (v ((Equiv.swap 0 3) 2)) (v ((Equiv.swap 0 3) 3)) =
        quadCrossRatio x (v 0) (v 3) (v 1) (v 2)) ∧
    (quadCrossRatio quadOrbitWitness 3 1 2 0 ≠ quadCrossRatio quadOrbitWitness 0 3 1 2) ∧
    ((Equiv.swap (0 : Fin 4) 3) • baseQuadSig ≠
      (Equiv.swap (2 : Fin 4) 3 * Equiv.swap 1 2) • baseQuadSig) ∧
    ((Equiv.swap (0 : Fin 4) 3) • baseQuadSig = (Equiv.swap (1 : Fin 4) 2) • baseQuadSig) ∧
    ((Equiv.swap (1 : Fin 4) 3) • baseQuadSig = (Equiv.swap (0 : Fin 4) 2) • baseQuadSig) ∧
    (Finset.image (fun π : Equiv.Perm (Fin 4) ↦ π • baseQuadSig)
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 3, Equiv.swap 1 3}).card = 4 := by
  have hnum : quadCrossRatio quadOrbitWitness 3 1 2 0 ≠
      quadCrossRatio quadOrbitWitness 0 3 1 2 := by
    simp only [quadCrossRatio_apply, quadOrbitWitness_sqDist]; norm_num
  have hdis : ¬ ∀ (D n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : Fin 4 → Fin n),
      1 ≤ D → 4 ≤ n → Function.Injective x → Function.Injective v →
      quadCrossRatio x (v ((Equiv.swap (0 : Fin 4) 3) 0)) (v ((Equiv.swap 0 3) 1))
        (v ((Equiv.swap 0 3) 2)) (v ((Equiv.swap 0 3) 3)) =
        quadCrossRatio x (v 0) (v 3) (v 1) (v 2) := fun h ↦ hnum (by
    simpa [Equiv.swap_apply_def, Fin.ext_iff] using
      h 1 4 quadOrbitWitness id le_rfl le_rfl quadOrbitWitness_injective Function.injective_id)
  have hc14 : (Equiv.swap (0 : Fin 4) 3) • baseQuadSig =
      (Equiv.swap (1 : Fin 4) 2) • baseQuadSig := by rw [quadSig_eq_iff]; decide
  have hc24 : (Equiv.swap (1 : Fin 4) 3) • baseQuadSig =
      (Equiv.swap (0 : Fin 4) 2) • baseQuadSig := by rw [quadSig_eq_iff]; decide
  have hne : (Equiv.swap (0 : Fin 4) 3) • baseQuadSig ≠
      (Equiv.swap (2 : Fin 4) 3 * Equiv.swap 1 2) • baseQuadSig := by
    rw [ne_eq, quadSig_eq_iff]; decide
  have hcard : (Finset.image (fun π : Equiv.Perm (Fin 4) ↦ π • baseQuadSig)
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 3, Equiv.swap 1 3}).card = 4 := by
    have himg : Finset.image (fun π : Equiv.Perm (Fin 4) ↦ π • baseQuadSig)
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
         Equiv.swap 0 3, Equiv.swap 1 3} =
        Finset.image (fun k : Fin 4 ↦
          (![(1 : Equiv.Perm (Fin 4)), Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2] k) •
            baseQuadSig) Finset.univ := by
      simp only [Finset.image_insert, Finset.image_singleton, hc14, hc24]
      ext s; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩, ⟨3, by simp⟩, ⟨2, by simp⟩]
      · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    rw [himg, Finset.card_image_of_injective _ sixU_first_four_distinct, Finset.card_fin]
  exact ⟨hdis, hnum, hne, hc14, hc24, hcard⟩

/-- Repaired six coset representatives in `Equiv.Perm (Fin 4)`: `1`, `σ₁₂`, `σ₁₃`, `σ₂₃`,
`(2 4 3) = σ₃₄σ₂₃`, and `(2 3 4) = σ₂₃σ₃₄`. -/
def sixURepairedPerms : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => 1 | 1 => Equiv.swap 0 1 | 2 => Equiv.swap 0 2 | 3 => Equiv.swap 1 2
  | 4 => Equiv.swap 2 3 * Equiv.swap 1 2 | 5 => Equiv.swap 1 2 * Equiv.swap 2 3

/-- Definitional unfolding of `sixURepairedPerms`. -/
theorem sixURepairedPerms_def : sixURepairedPerms = fun k : Fin 6 ↦ match k with
    | 0 => 1 | 1 => Equiv.swap 0 1 | 2 => Equiv.swap 0 2 | 3 => Equiv.swap 1 2
    | 4 => Equiv.swap 2 3 * Equiv.swap 1 2 | 5 => Equiv.swap 1 2 * Equiv.swap 2 3 := by
  with_unfolding_all (funext k; fin_cases k <;> rfl)

@[simp] theorem sixURepairedPerms_zero : sixURepairedPerms 0 = 1 := by with_unfolding_all rfl
@[simp] theorem sixURepairedPerms_one : sixURepairedPerms 1 = Equiv.swap 0 1 := by
  with_unfolding_all rfl
@[simp] theorem sixURepairedPerms_two : sixURepairedPerms 2 = Equiv.swap 0 2 := by
  with_unfolding_all rfl
@[simp] theorem sixURepairedPerms_three : sixURepairedPerms 3 = Equiv.swap 1 2 := by
  with_unfolding_all rfl
@[simp] theorem sixURepairedPerms_four :
    sixURepairedPerms 4 = Equiv.swap 2 3 * Equiv.swap 1 2 := by with_unfolding_all rfl
@[simp] theorem sixURepairedPerms_five :
    sixURepairedPerms 5 = Equiv.swap 1 2 * Equiv.swap 2 3 := by with_unfolding_all rfl

/-- Sharp repair of the $\mathcal{S}_4$-orbit enumeration: the six permutations
`sixURepairedPerms` evaluate to the six quadratic cross-ratios matching the six bicolored
diagrams, satisfy row-wise color inversion (`swapColors`), and biject onto the full six-element
$\mathcal{S}_4$-orbit of `baseQuadSig`. -/
theorem six_U_repaired :
    (∀ {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : Fin 4 → Fin n),
      (quadCrossRatio x (v (sixURepairedPerms 0 0)) (v (sixURepairedPerms 0 1))
          (v (sixURepairedPerms 0 2)) (v (sixURepairedPerms 0 3)) =
        quadCrossRatio x (v 0) (v 1) (v 2) (v 3)) ∧
      (quadCrossRatio x (v (sixURepairedPerms 1 0)) (v (sixURepairedPerms 1 1))
          (v (sixURepairedPerms 1 2)) (v (sixURepairedPerms 1 3)) =
        quadCrossRatio x (v 1) (v 0) (v 2) (v 3)) ∧
      (quadCrossRatio x (v (sixURepairedPerms 2 0)) (v (sixURepairedPerms 2 1))
          (v (sixURepairedPerms 2 2)) (v (sixURepairedPerms 2 3)) =
        quadCrossRatio x (v 2) (v 1) (v 0) (v 3)) ∧
      (quadCrossRatio x (v (sixURepairedPerms 3 0)) (v (sixURepairedPerms 3 1))
          (v (sixURepairedPerms 3 2)) (v (sixURepairedPerms 3 3)) =
        quadCrossRatio x (v 0) (v 2) (v 1) (v 3)) ∧
      (quadCrossRatio x (v (sixURepairedPerms 4 0)) (v (sixURepairedPerms 4 1))
          (v (sixURepairedPerms 4 2)) (v (sixURepairedPerms 4 3)) =
        quadCrossRatio x (v 0) (v 3) (v 1) (v 2)) ∧
      (quadCrossRatio x (v (sixURepairedPerms 5 0)) (v (sixURepairedPerms 5 1))
          (v (sixURepairedPerms 5 2)) (v (sixURepairedPerms 5 3)) =
        quadCrossRatio x (v 0) (v 2) (v 3) (v 1))) ∧
    (sixURepairedPerms 3 • baseQuadSig = (sixURepairedPerms 0 • baseQuadSig).swapColors ∧
      sixURepairedPerms 4 • baseQuadSig = (sixURepairedPerms 1 • baseQuadSig).swapColors ∧
      sixURepairedPerms 5 • baseQuadSig = (sixURepairedPerms 2 • baseQuadSig).swapColors) ∧
    Function.Bijective (fun k : Fin 6 ↦
      (⟨sixURepairedPerms k • baseQuadSig, MulAction.mem_orbit _ _⟩ :
        MulAction.orbit (Equiv.Perm (Fin 4)) baseQuadSig)) := by
  classical
  refine ⟨fun x v ↦ by simp [Equiv.swap_apply_def, Fin.ext_iff],
    ⟨by rw [sixURepairedPerms_three, sixURepairedPerms_zero, quadSig_eq_swapColors_iff]; decide,
     by rw [sixURepairedPerms_four, sixURepairedPerms_one, quadSig_eq_swapColors_iff]; decide,
     by rw [sixURepairedPerms_five, sixURepairedPerms_two, quadSig_eq_swapColors_iff]; decide⟩, ?_⟩
  have hinj : Function.Injective (fun k : Fin 6 ↦
      (⟨sixURepairedPerms k • baseQuadSig, MulAction.mem_orbit _ _⟩ :
        MulAction.orbit (Equiv.Perm (Fin 4)) baseQuadSig)) := by
    intro k₁ k₂ h
    have hsig : sixURepairedPerms k₁ • baseQuadSig = sixURepairedPerms k₂ • baseQuadSig :=
      congrArg Subtype.val h
    fin_cases k₁ <;> fin_cases k₂ <;> first
      | rfl | exact absurd hsig (by rw [sixURepairedPerms_def, quadSig_eq_iff]; decide)
  have hfin : Finite (MulAction.orbit (Equiv.Perm (Fin 4)) baseQuadSig) :=
    Nat.finite_of_card_ne_zero (by rw [card_orbit_baseQuadSig]; decide)
  let _ : Fintype (MulAction.orbit (Equiv.Perm (Fin 4)) baseQuadSig) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_orbit_baseQuadSig]⟩

/-- On `quadOrbitWitness`, the six repaired orbit elements take the six pairwise distinct
positive rational values `4/81`, `4/49`, `49/81`, `81/4`, `49/4`, `81/49`. -/
theorem six_U_repaired_witness_distinct :
    (quadCrossRatio quadOrbitWitness (sixURepairedPerms 0 0) (sixURepairedPerms 0 1)
        (sixURepairedPerms 0 2) (sixURepairedPerms 0 3) = 4 / 81) ∧
    (quadCrossRatio quadOrbitWitness (sixURepairedPerms 1 0) (sixURepairedPerms 1 1)
        (sixURepairedPerms 1 2) (sixURepairedPerms 1 3) = 4 / 49) ∧
    (quadCrossRatio quadOrbitWitness (sixURepairedPerms 2 0) (sixURepairedPerms 2 1)
        (sixURepairedPerms 2 2) (sixURepairedPerms 2 3) = 49 / 81) ∧
    (quadCrossRatio quadOrbitWitness (sixURepairedPerms 3 0) (sixURepairedPerms 3 1)
        (sixURepairedPerms 3 2) (sixURepairedPerms 3 3) = 81 / 4) ∧
    (quadCrossRatio quadOrbitWitness (sixURepairedPerms 4 0) (sixURepairedPerms 4 1)
        (sixURepairedPerms 4 2) (sixURepairedPerms 4 3) = 49 / 4) ∧
    (quadCrossRatio quadOrbitWitness (sixURepairedPerms 5 0) (sixURepairedPerms 5 1)
        (sixURepairedPerms 5 2) (sixURepairedPerms 5 3) = 81 / 49) ∧
    Function.Injective (fun k : Fin 6 ↦
      quadCrossRatio quadOrbitWitness (sixURepairedPerms k 0) (sixURepairedPerms k 1)
        (sixURepairedPerms k 2) (sixURepairedPerms k 3)) := by
  have hev (a b c d : Fin 4) : quadCrossRatio quadOrbitWitness a b c d =
      ((![(0 : ℝ), 1, 3, 7] a - ![(0 : ℝ), 1, 3, 7] b) ^ 2 *
        (![(0 : ℝ), 1, 3, 7] c - ![(0 : ℝ), 1, 3, 7] d) ^ 2) /
      ((![(0 : ℝ), 1, 3, 7] a - ![(0 : ℝ), 1, 3, 7] c) ^ 2 *
        (![(0 : ℝ), 1, 3, 7] b - ![(0 : ℝ), 1, 3, 7] d) ^ 2) := by
    simp only [quadCrossRatio_apply, quadOrbitWitness_sqDist]
  have hval : ∀ k : Fin 6, quadCrossRatio quadOrbitWitness (sixURepairedPerms k 0)
      (sixURepairedPerms k 1) (sixURepairedPerms k 2) (sixURepairedPerms k 3) =
      (![(4 / 81 : ℝ), 4 / 49, 49 / 81, 81 / 4, 49 / 4, 81 / 49] k) := by
    intro k; fin_cases k <;> rw [hev, sixURepairedPerms_def] <;>
      simp only [Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff] <;>
      norm_num
  refine ⟨by simpa using hval 0, by simpa using hval 1, by simpa using hval 2,
    by simpa using hval 3, by simpa using hval 4, by simpa using hval 5, fun k₁ k₂ hk ↦ ?_⟩
  dsimp only at hk; rw [hval k₁, hval k₂] at hk
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (dsimp only at hk; norm_num at hk)

end QuadOrbitRepair

end Papers.arxiv_2507_01904
