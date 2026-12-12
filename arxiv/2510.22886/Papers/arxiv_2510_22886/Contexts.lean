/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Factorization
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.FreeMonoid.Basic

/-! # Imaginary parts and syntactic monoids -/

public section

namespace Papers.arxiv_2510_22886

/-- Is the sum real? Its imaginary coordinate vanishes. -/
def isReal (z : Multiplicative ℂ) : Prop := z.toAdd.im = 0

/-- The imaginary part is a homomorphism of additive monoids. -/
def imaginary : Multiplicative ℂ →* Multiplicative ℝ where
  toFun z := Multiplicative.ofAdd z.toAdd.im
  map_one' := rfl
  map_mul' _ _ := rfl

theorem imaginary_context (x y : Multiplicative ℂ) :
    contextCon isReal x y ↔ imaginary x = imaginary y := by
  constructor
  · intro h
    have e := h 1 (Multiplicative.ofAdd (-x.toAdd))
    simp only [one_mul, isReal, toAdd_mul, toAdd_ofAdd] at e
    have hy : y.toAdd.im + -x.toAdd.im = 0 := e.mp (by simp)
    have hxy : y.toAdd.im = x.toAdd.im := eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    exact congrArg Multiplicative.ofAdd hxy.symm
  · intro h l r
    have he : x.toAdd.im = y.toAdd.im := congrArg Multiplicative.toAdd h
    simp only [isReal, toAdd_mul, Complex.add_im, he]

/-- Example A.2. The minimum for testing reality under addition is the imaginary coordinate. -/
noncomputable def imaginaryQuotientEquiv : (contextCon isReal).Quotient ≃* Multiplicative ℝ := by
  let c := contextCon isReal
  let q := c.lift imaginary (fun _ _ h => (imaginary_context _ _).mp h)
  refine MulEquiv.ofBijective q ⟨?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := c.mk'_surjective a
    obtain ⟨y, rfl⟩ := c.mk'_surjective b
    exact fun h => c.eq.mpr ((imaginary_context x y).mpr h)
  · intro y
    exact ⟨c.mk' (Multiplicative.ofAdd (⟨0, y.toAdd⟩ : ℂ)), rfl⟩

/-- Example A.3. The syntactic monoid identifies words interchangeable in every context. -/
abbrev syntacticMonoid {α : Type*} (L : Set (FreeMonoid α)) := (contextCon (· ∈ L)).Quotient

theorem syntactic_eq {α : Type*} (L : Set (FreeMonoid α)) (x y : FreeMonoid α) :
    (contextCon (· ∈ L)).mk' x = (contextCon (· ∈ L)).mk' y ↔
      ∀ l r, (l * x * r ∈ L ↔ l * y * r ∈ L) := by
  exact (contextCon (· ∈ L)).eq.trans (forall₂_congr (fun _ _ => eq_iff_iff))

end Papers.arxiv_2510_22886
