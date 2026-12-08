module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Properzi, Yufei Qin, "L-algebras and
   their ideals: from simplicity to semidirect products", arXiv:2512.08579,
   https://arxiv.org/abs/2512.08579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08579.Prerequisites.Logic.QuantumAlgebra.LAlgebra
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Unbounded Linear KL Claim (Lemma 4.1)

This module formalizes an infinite linear L-algebra failing the KL axiom `y ≤ lMul x y`,
demonstrating that finiteness or well-foundedness is required in Lemma 4.1
(`L-algebra_Silvia_and_Yufei.tex:1319-1328`, `\label{linear is KL}`) of Properzi and Qin
(`arXiv:2512.08579v1`):

- `AffNegLinearLAlg`: the negative cone of the right-ordered affine group `Aff^+(ℚ)` ordered
  lexicographically by `(b / a, a)`.
- `AffNegLinearLAlg.instLAlgebra`, `AffNegLinearLAlg.total`, `AffNegLinearLAlg.nontrivial`,
  `AffNegLinearLAlg.not_kl`: verifies that `AffNegLinearLAlg` is a nontrivial linearly ordered
  L-algebra violating `y ≤ lMul x y` at `x = (3, -3)`, `y = (1, -2)`.
- `linear_kl_not_forall`: universal disproof of literal Lemma 4.1 without a descending-chain or
  finiteness hypothesis, verified under standard Lean axioms (`0` sorry).
-/

public section

namespace Papers.arxiv_2512_08579

open QuantumAlgebra
open QuantumAlgebra.LAlgebra

section Lemma41Counterexample

@[ext]
private structure AffPos where
  a : ℚ
  b : ℚ
  ha : 0 < a

private def affOne : AffPos := ⟨1, 0, one_pos⟩
private def affMul (x y : AffPos) : AffPos := ⟨x.a * y.a, x.a * y.b + x.b, mul_pos x.ha y.ha⟩
private def affInv (x : AffPos) : AffPos := ⟨x.a⁻¹, -(x.b / x.a), inv_pos.mpr x.ha⟩

private lemma aff_mul_assoc (x y z : AffPos) :
    affMul (affMul x y) z = affMul x (affMul y z) := by ext <;> dsimp only [affMul] <;> ring

private lemma aff_one_mul (x : AffPos) : affMul affOne x = x := by
  ext <;> dsimp only [affOne, affMul] <;> ring

private lemma aff_mul_one (x : AffPos) : affMul x affOne = x := by
  ext <;> dsimp only [affOne, affMul] <;> ring

private lemma aff_mul_inv (x : AffPos) : affMul x (affInv x) = affOne := by
  ext <;> dsimp only [affOne, affMul, affInv]
  · exact mul_inv_cancel₀ x.ha.ne'
  · rw [mul_neg, mul_div_cancel₀ _ x.ha.ne', neg_add_cancel]

private lemma aff_inv_mul (x : AffPos) : affMul (affInv x) x = affOne := by
  ext <;> dsimp only [affOne, affMul, affInv]
  · exact inv_mul_cancel₀ x.ha.ne'
  · rw [div_eq_inv_mul, add_neg_cancel]

private lemma aff_inv_eq {u v : AffPos} (h : affMul u v = affOne) : u = affInv v := by
  rw [← aff_mul_one u, ← aff_mul_inv v, ← aff_mul_assoc, h, aff_one_mul]

private lemma aff_mul_inv_mul_inv (x y z : AffPos) :
    affMul (affMul y (affInv x)) (affInv (affMul z (affInv x))) = affMul y (affInv z) := by
  have hrev : affInv (affMul z (affInv x)) = affMul x (affInv z) := (aff_inv_eq (by
    rw [aff_mul_assoc x, ← aff_mul_assoc (affInv z), aff_inv_mul, aff_one_mul, aff_mul_inv])).symm
  rw [hrev, aff_mul_assoc, ← aff_mul_assoc (affInv x), aff_inv_mul, aff_one_mul]

private def affLe (x y : AffPos) : Prop :=
  x.b * y.a < y.b * x.a ∨ (x.b * y.a = y.b * x.a ∧ x.a ≤ y.a)

private lemma affLe_refl (x : AffPos) : affLe x x := Or.inr ⟨rfl, le_rfl⟩

private lemma affLe_total (x y : AffPos) : affLe x y ∨ affLe y x := by
  rcases lt_trichotomy (x.b * y.a) (y.b * x.a) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact (le_total x.a y.a).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
      (fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩))
  · exact Or.inr (Or.inl hgt)

private lemma affLe_antisymm {x y : AffPos} (hxy : affLe x y) (hyx : affLe y x) : x = y := by
  rcases hxy with h1 | ⟨heq, ha1⟩ <;> rcases hyx with h2 | ⟨heq2, ha2⟩
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd (heq2 ▸ h1) (lt_irrefl _)
  · exact absurd (heq ▸ h2) (lt_irrefl _)
  · have ha : x.a = y.a := le_antisymm ha1 ha2
    exact AffPos.ext ha (mul_right_cancel₀ x.ha.ne' (by rw [← ha] at heq; exact heq))

private lemma affLe_trans {x y z : AffPos} (hxy : affLe x y) (hyz : affLe y z) : affLe x z := by
  rcases hxy with h1 | ⟨heq1, ha1⟩
  · have h2 : y.b * z.a ≤ z.b * y.a := hyz.elim le_of_lt fun h ↦ h.1.le
    left; refine lt_of_mul_lt_mul_right ?_ y.ha.le
    calc
      x.b * z.a * y.a = (x.b * y.a) * z.a := by ring
      _ < (y.b * x.a) * z.a := mul_lt_mul_of_pos_right h1 z.ha
      _ = (y.b * z.a) * x.a := by ring
      _ ≤ (z.b * y.a) * x.a := mul_le_mul_of_nonneg_right h2 x.ha.le
      _ = z.b * x.a * y.a := by ring
  · rcases hyz with h2 | ⟨heq2, ha2⟩
    · left; refine lt_of_mul_lt_mul_right ?_ y.ha.le
      calc
        x.b * z.a * y.a = (x.b * y.a) * z.a := by ring
        _ = (y.b * z.a) * x.a := by rw [heq1]; ring
        _ < (z.b * y.a) * x.a := mul_lt_mul_of_pos_right h2 x.ha
        _ = z.b * x.a * y.a := by ring
    · right; refine ⟨mul_right_cancel₀ y.ha.ne' ?_, le_trans ha1 ha2⟩
      calc
        x.b * z.a * y.a = (x.b * y.a) * z.a := by ring
        _ = (y.b * z.a) * x.a := by rw [heq1]; ring
        _ = z.b * x.a * y.a := by rw [heq2]; ring

private lemma affLe_mul_right {x y : AffPos} (h : affLe x y) (z : AffPos) :
    affLe (affMul x z) (affMul y z) := by
  have h1 : (affMul x z).b * (affMul y z).a =
      x.a * y.a * z.b * z.a + x.b * y.a * z.a := by dsimp only [affMul]; ring
  have h2 : (affMul y z).b * (affMul x z).a =
      x.a * y.a * z.b * z.a + y.b * x.a * z.a := by dsimp only [affMul]; ring
  rcases h with hlt | ⟨heq, ha⟩
  · left; rw [h1, h2]; exact (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_right hlt z.ha)
  · right; exact ⟨by rw [h1, h2, heq], mul_le_mul_of_nonneg_right ha z.ha.le⟩

private lemma affLe_mul_right_iff (x y z : AffPos) :
    affLe (affMul x z) (affMul y z) ↔ affLe x y :=
  ⟨fun h ↦ by
    have h' := affLe_mul_right h (affInv z)
    rwa [aff_mul_assoc, aff_mul_inv, aff_mul_one, aff_mul_assoc, aff_mul_inv, aff_mul_one] at h',
    fun h ↦ affLe_mul_right h z⟩

/-- Carrier of an infinite linear L-algebra failing the KL property: the negative cone of the
right-ordered affine group of `ℚ` with lexicographic order on `(b / a, a)`. -/
@[ext]
structure AffNegLinearLAlg where
  /-- Affine scaling parameter `a > 0`. -/
  a : ℚ
  /-- Affine translation parameter `b`. -/
  b : ℚ
  /-- Positivity witness `0 < a`. -/
  ha : 0 < a
  /-- Negative-cone bound `(a, b) ≤ (1, 0)`. -/
  hneg : b < 0 ∨ (b = 0 ∧ a ≤ 1)

namespace AffNegLinearLAlg

private def toAffPos (x : AffNegLinearLAlg) : AffPos := ⟨x.a, x.b, x.ha⟩
private lemma toAffPos_inj : Function.Injective toAffPos :=
  fun _ _ h ↦ AffNegLinearLAlg.ext (congrArg AffPos.a h) (congrArg AffPos.b h)
private lemma toAffPos_le_one (x : AffNegLinearLAlg) : affLe x.toAffPos affOne := by
  simpa [toAffPos, affLe, affOne] using x.hneg

/-- Top element `(1, 0)` of `AffNegLinearLAlg`. -/
instance instOne : One AffNegLinearLAlg := ⟨⟨1, 0, one_pos, Or.inr ⟨rfl, le_rfl⟩⟩⟩

/-- Lexicographic order on `(b / a, a)` in `AffNegLinearLAlg`. -/
instance instLE : LE AffNegLinearLAlg :=
  ⟨fun x y ↦ x.b * y.a < y.b * x.a ∨ (x.b * y.a = y.b * x.a ∧ x.a ≤ y.a)⟩

/-- Left multiplication `lMul` on `AffNegLinearLAlg` (`1` if `x ≤ y`, else `y * x⁻¹`). -/
noncomputable def negLMul (x y : AffNegLinearLAlg) : AffNegLinearLAlg := by
  classical
  exact if h : affLe x.toAffPos y.toAffPos then 1
  else
    let z := affMul y.toAffPos (affInv x.toAffPos)
    ⟨z.a, z.b, z.ha, by
      have hz := affLe_mul_right ((affLe_total _ _).resolve_left h) (affInv x.toAffPos)
      rw [aff_mul_inv] at hz; simpa [z, affLe, affOne] using hz⟩

private lemma toAffPos_one : (1 : AffNegLinearLAlg).toAffPos = affOne := rfl

private lemma toAffPos_negLMul_pos {x y : AffNegLinearLAlg}
    (h : affLe x.toAffPos y.toAffPos) : (negLMul x y).toAffPos = affOne := by
  classical
  simp [negLMul, h, toAffPos_one]

private lemma toAffPos_negLMul_neg {x y : AffNegLinearLAlg}
    (h : ¬ affLe x.toAffPos y.toAffPos) :
    (negLMul x y).toAffPos = affMul y.toAffPos (affInv x.toAffPos) := by
  classical
  simp [negLMul, h]
  rfl

private lemma negLMul_eq_one_iff (x y : AffNegLinearLAlg) :
    negLMul x y = 1 ↔ affLe x.toAffPos y.toAffPos := by
  refine ⟨fun h ↦ ?_, fun h ↦ toAffPos_inj ((toAffPos_negLMul_pos h).trans toAffPos_one.symm)⟩
  by_contra hnot
  have hmul : affMul y.toAffPos (affInv x.toAffPos) = affOne :=
    ((congrArg toAffPos h).symm.trans (toAffPos_negLMul_neg hnot)).symm.trans toAffPos_one
  have hyx : y.toAffPos = x.toAffPos := by
    rw [← aff_mul_one y.toAffPos, ← aff_inv_mul x.toAffPos, ← aff_mul_assoc, hmul, aff_one_mul]
  exact hnot (hyx ▸ affLe_refl _)

/-- Left unit law for `negLMul` on `AffNegLinearLAlg`. -/
lemma negLMul_one_left (w : AffNegLinearLAlg) : negLMul 1 w = w := toAffPos_inj <| by
  by_cases h1 : affLe (1 : AffNegLinearLAlg).toAffPos w.toAffPos
  · rw [toAffPos_negLMul_pos h1]
    exact (affLe_antisymm (toAffPos_le_one w) (toAffPos_one ▸ h1)).symm
  · rw [toAffPos_negLMul_neg h1, toAffPos_one,
      show affInv affOne = affOne from (aff_inv_eq (aff_one_mul affOne)).symm, aff_mul_one]

/-- Right absorption of `1` for `negLMul` on `AffNegLinearLAlg`. -/
lemma negLMul_one_right (x : AffNegLinearLAlg) : negLMul x 1 = 1 :=
  (negLMul_eq_one_iff x 1).2 (toAffPos_le_one x)

/-- Self-annihilation law for `negLMul` on `AffNegLinearLAlg`. -/
lemma negLMul_self (x : AffNegLinearLAlg) : negLMul x x = 1 :=
  (negLMul_eq_one_iff x x).2 (affLe_refl _)

/-- Antisymmetry for `negLMul` on `AffNegLinearLAlg`. -/
lemma negLMul_antisymm {x y : AffNegLinearLAlg}
    (h1 : negLMul x y = 1) (h2 : negLMul y x = 1) : x = y :=
  toAffPos_inj (affLe_antisymm ((negLMul_eq_one_iff x y).1 h1) ((negLMul_eq_one_iff y x).1 h2))

/-- Order characterization for `negLMul` on `AffNegLinearLAlg`. -/
lemma le_iff_negLMul_eq_one (x y : AffNegLinearLAlg) : x ≤ y ↔ negLMul x y = 1 :=
  (negLMul_eq_one_iff x y).symm

/-- Cycloid equation for `negLMul` on `AffNegLinearLAlg`. -/
lemma negLMul_cycloid (x y z : AffNegLinearLAlg) :
    negLMul (negLMul x y) (negLMul x z) = negLMul (negLMul y x) (negLMul y z) := by
  apply toAffPos_inj
  by_cases hxy : affLe x.toAffPos y.toAffPos <;> by_cases hxz : affLe x.toAffPos z.toAffPos
  · rw [toAffPos_negLMul_pos ((toAffPos_negLMul_pos hxy).symm ▸ (toAffPos_negLMul_pos hxz).symm ▸
      affLe_refl _)]; symm
    by_cases hyx : affLe y.toAffPos x.toAffPos
    · exact toAffPos_negLMul_pos ((toAffPos_negLMul_pos hyx).symm ▸
        (toAffPos_negLMul_pos (affLe_trans hyx hxz)).symm ▸ affLe_refl _)
    · by_cases hyz : affLe y.toAffPos z.toAffPos
      · exact toAffPos_negLMul_pos ((toAffPos_negLMul_pos hyz).symm ▸ toAffPos_le_one _)
      · exact toAffPos_negLMul_pos (by
          rw [toAffPos_negLMul_neg hyx, toAffPos_negLMul_neg hyz, affLe_mul_right_iff]; exact hxz)
  · have hyz : ¬ affLe y.toAffPos z.toAffPos := fun h ↦ hxz (affLe_trans hxy h)
    rw [(negLMul_eq_one_iff x y).2 hxy, negLMul_one_left, toAffPos_negLMul_neg hxz]; symm
    by_cases hyx : affLe y.toAffPos x.toAffPos
    · obtain rfl : x = y := toAffPos_inj (affLe_antisymm hxy hyx)
      rw [(negLMul_eq_one_iff x x).2 (affLe_refl _), negLMul_one_left, toAffPos_negLMul_neg hxz]
    · have hnot : ¬ affLe (negLMul y x).toAffPos (negLMul y z).toAffPos := by
        rw [toAffPos_negLMul_neg hyx, toAffPos_negLMul_neg hyz, affLe_mul_right_iff]; exact hxz
      rw [toAffPos_negLMul_neg hnot, toAffPos_negLMul_neg hyx, toAffPos_negLMul_neg hyz,
        aff_mul_inv_mul_inv]
  · have hyx : affLe y.toAffPos x.toAffPos := (affLe_total _ _).resolve_left hxy
    rw [toAffPos_negLMul_pos ((toAffPos_negLMul_pos hxz).symm ▸ toAffPos_le_one _),
      toAffPos_negLMul_pos ((toAffPos_negLMul_pos hyx).symm ▸
        (toAffPos_negLMul_pos (affLe_trans hyx hxz)).symm ▸ affLe_refl _)]
  · have hyx : affLe y.toAffPos x.toAffPos := (affLe_total _ _).resolve_left hxy
    rw [(negLMul_eq_one_iff y x).2 hyx, negLMul_one_left]
    by_cases hyz : affLe y.toAffPos z.toAffPos
    · rw [(negLMul_eq_one_iff y z).2 hyz, toAffPos_one]
      exact toAffPos_negLMul_pos (by
        rw [toAffPos_negLMul_neg hxy, toAffPos_negLMul_neg hxz, affLe_mul_right_iff]; exact hyz)
    · have hnot : ¬ affLe (negLMul x y).toAffPos (negLMul x z).toAffPos := by
        rw [toAffPos_negLMul_neg hxy, toAffPos_negLMul_neg hxz, affLe_mul_right_iff]; exact hyz
      rw [toAffPos_negLMul_neg hnot, toAffPos_negLMul_neg hxy, toAffPos_negLMul_neg hxz,
        aff_mul_inv_mul_inv, toAffPos_negLMul_neg hyz]

/-- Canonical `LAlgebra` structure on `AffNegLinearLAlg`. -/
noncomputable instance instLAlgebra : LAlgebra AffNegLinearLAlg where
  toOne := instOne
  toLE := instLE
  lMul := negLMul
  one_lMul := negLMul_one_left
  lMul_one := negLMul_one_right
  lMul_self := negLMul_self
  cycloid := negLMul_cycloid
  lMul_antisymm := negLMul_antisymm
  le_iff_lMul_eq_one := le_iff_negLMul_eq_one

/-- `AffNegLinearLAlg` is linearly ordered. -/
theorem total (x y : AffNegLinearLAlg) : x ≤ y ∨ y ≤ x :=
  affLe_total x.toAffPos y.toAffPos

/-- `AffNegLinearLAlg` is nontrivial (`x = (3, -3)` and `y = (1, -2)` are distinct). -/
theorem nontrivial : Nontrivial AffNegLinearLAlg :=
  ⟨⟨⟨3, -3, by norm_num, Or.inl (by norm_num)⟩,
    ⟨1, -2, by norm_num, Or.inl (by norm_num)⟩, fun h ↦ by
    have h0 : (3 : ℚ) = 1 := congrArg AffNegLinearLAlg.a h
    norm_num at h0⟩⟩

/-- `AffNegLinearLAlg` violates the KL inequality `y ≤ lMul x y` at `x = (3, -3)`, `y = (1, -2)`. -/
theorem not_kl : ∃ x y : AffNegLinearLAlg, ¬ y ≤ lMul x y := by
  let x : AffNegLinearLAlg := ⟨3, -3, by norm_num, Or.inl (by norm_num)⟩
  let y : AffNegLinearLAlg := ⟨1, -2, by norm_num, Or.inl (by norm_num)⟩
  refine ⟨x, y, fun h ↦ ?_⟩
  have hnot : ¬ affLe x.toAffPos y.toAffPos := by
    change ¬ ((-3 : ℚ) * 1 < (-2) * 3 ∨ ((-3 : ℚ) * 1 = (-2) * 3 ∧ (3 : ℚ) ≤ 1))
    norm_num
  have hle : affLe y.toAffPos (negLMul x y).toAffPos := h
  rw [toAffPos_negLMul_neg hnot] at hle
  change ((-2 : ℚ) * (1 * (3 : ℚ)⁻¹) < (1 * -((-3 : ℚ) / 3) + (-2)) * 1) ∨
    ((-2 : ℚ) * (1 * (3 : ℚ)⁻¹) = (1 * -((-3 : ℚ) / 3) + (-2)) * 1 ∧
      (1 : ℚ) ≤ 1 * (3 : ℚ)⁻¹) at hle
  norm_num at hle

end AffNegLinearLAlg

/-- Literal Lemma 4.1 without finiteness or well-foundedness is false: `AffNegLinearLAlg` is a
linear L-algebra violating `y ≤ lMul x y`. -/
theorem linear_kl_not_forall :
    ¬ ∀ (X : Type) [LAlgebra X], (∀ x y : X, x ≤ y ∨ y ≤ x) → ∀ x y : X, y ≤ lMul x y := fun h ↦
  let ⟨x, y, hxy⟩ := AffNegLinearLAlg.not_kl
  hxy (h AffNegLinearLAlg AffNegLinearLAlg.total x y)

end Lemma41Counterexample

end Papers.arxiv_2512_08579
