module

/-
Source paper attribution (adapted work):
Title: L-algebras and their ideals: from simplicity to semidirect products
Authors: Silvia Properzi, Yufei Qin
Copyright © 2025 Silvia Properzi, Yufei Qin
Source: https://arxiv.org/abs/2512.08579 (arXiv:2512.08579v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation notice: AI-generated Lean 4 formalization adapted from the arXiv preprint.
Disclaimer: Provided "as is" without warranty of any kind (CC BY 4.0 §5).
No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2512_08579.Prerequisites.Logic.QuantumAlgebra.LAlgebraSemidirect
public import Papers.arxiv_2512_08579.Prerequisites.Logic.QuantumAlgebra.SelfSimilarClosure

/-!
# Semidirect Products and Self-Similarity of L-Algebras

This module formalizes Section 2 and the corrected Example 1.22 of Properzi and Qin
(`arXiv:2512.08579v1`), establishing the compatibility of semidirect products of L-algebras with
self-similarity and the self-similar closure functor.

## Main declarations

- `Papers.«arxiv-2512.08579».ThreeElemCKL`,
  `Papers.«arxiv-2512.08579».selfSimilarClosure_threeElemCKL_not_ckl`: genuine 3-element
  CKL-algebra (the linear Hilbert chain of size 3) whose self-similar closure fails the CKL
  exchange identity (repaired Example 1.22).
- `Papers.«arxiv-2512.08579».semidirect_mem_Iic_iff`,
  `Papers.«arxiv-2512.08579».semidirect_mem_Iic_one_snd`,
  `Papers.«arxiv-2512.08579».semidirect_leftMul_one_snd`,
  `Papers.«arxiv-2512.08579».semidirect_mem_Iic_fst_one`,
  `Papers.«arxiv-2512.08579».semidirect_leftMul_fst_one`,
  `Papers.«arxiv-2512.08579».semidirect_lMul_one_snd`: order-downset and left-multiplication
  characterizations inside `Semidirect ρ` (Lemma 2.1).
- `Papers.«arxiv-2512.08579».semidirect_isSelfSimilar_iff`,
  `Papers.«arxiv-2512.08579».semidirect_mul_eq`: characterization of self-similarity for
  `Semidirect ρ` and the explicit monoid law $(z, t)(x, u) = (z \rho_t(x), t u)$
  (Proposition 2.2).
- `Papers.«arxiv-2512.08579».selfSimilarClosureOperation`,
  `Papers.«arxiv-2512.08579».selfSimilarClosureOperation_ofHom`: canonical extension of an
  L-algebra operation `ρ : Operation X Y` to `Operation (SelfSimilarClosure X)
  (SelfSimilarClosure Y)` (Proposition 2.3).
- `Papers.«arxiv-2512.08579».inlSemidirectClosureHom`,
  `Papers.«arxiv-2512.08579».semidirect_selfSimilarClosure_isSelfSimilarClosure`,
  `Papers.«arxiv-2512.08579».selfSimilarClosureSemidirectEquiv`,
  `Papers.«arxiv-2512.08579».selfSimilarClosureSemidirectMulEquiv`: proof that
  `Semidirect (selfSimilarClosureOperation ρ)` is a self-similar closure of `Semidirect ρ`
  together with the canonical L-algebra and monoid isomorphisms (Theorem 2.4).
- `Papers.«arxiv-2512.08579».semidirectSelfSimilarClosureKLAlgebra`,
  `Papers.«arxiv-2512.08579».semidirect_selfSimilarClosure_isKL`: preservation of the KL-algebra
  property for `Semidirect (selfSimilarClosureOperation ρ.toOperation)` (Corollary 2.5).
-/

public section

namespace Papers.arxiv_2512_08579

open QuantumAlgebra
open QuantumAlgebra.LAlgebra

section RepairedExample122

/-- A genuine 3-element CKL-algebra (in fact a linear Hilbert algebra with `one > mid > bot`),
providing a repaired witness for Example 1.22 whose self-similar closure is not a CKL-algebra. -/
inductive ThreeElemCKL : Type
  /-- Top element `1`. -/
  | one
  /-- Middle element. -/
  | mid
  /-- Bottom element. -/
  | bot
  deriving DecidableEq

namespace ThreeElemCKL

/-- Implication operation for `ThreeElemCKL` (the 3-element linear Hilbert algebra
`one > mid > bot`, with `mid · bot = bot` and `bot · mid = one`). -/
def mulOp : ThreeElemCKL → ThreeElemCKL → ThreeElemCKL
  | .one, y => y
  | _, .one => .one
  | .mid, .mid => .one
  | .mid, .bot => .bot
  | .bot, .mid => .one
  | .bot, .bot => .one

/-- Canonical Hilbert-algebra (hence CKL-algebra) structure on `ThreeElemCKL` with
`mid · bot = bot` and `bot · mid = one`. -/
instance instHilbertAlgebra : HilbertAlgebra ThreeElemCKL where
  one := .one
  le a b := mulOp a b = .one
  lMul := mulOp
  one_lMul x := by cases x <;> rfl
  lMul_one x := by cases x <;> rfl
  lMul_self x := by cases x <;> rfl
  cycloid x y z := by cases x <;> cases y <;> cases z <;> rfl
  lMul_antisymm {x y} := by cases x <;> cases y <;> decide
  le_iff_lMul_eq_one _ _ := Iff.rfl
  lMul_lMul_self x y := by cases x <;> cases y <;> rfl
  lMul_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  lMul_self_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- The top element `ThreeElemCKL.one` equals `1`. -/
lemma one_eq : ThreeElemCKL.one = (1 : ThreeElemCKL) := by rfl

/-- In `ThreeElemCKL`, `mid · bot = bot`. -/
@[simp]
lemma lMul_mid_bot : lMul ThreeElemCKL.mid .bot = .bot := by rfl

/-- In `ThreeElemCKL`, `bot · mid = 1`. -/
@[simp]
lemma lMul_bot_mid : lMul ThreeElemCKL.bot .mid = 1 := by rfl

/-- Explicit `CKLAlgebra` structure on `ThreeElemCKL`. -/
@[instance_reducible]
def asCKLAlgebra : CKLAlgebra ThreeElemCKL := inferInstance

end ThreeElemCKL

/-- Any L-algebra containing `x ≠ 1` and `y` with `x · y = y · x = x` fails the KL axiom,
showing why the literal relation in Example 1.22 cannot form a CKL-algebra. -/
theorem not_kl_of_lMul_pair_eq_fst {X : Type*} [LAlgebra X] {x y : X} (hx : x ≠ 1)
    (hxy : lMul x y = x) (hyx : lMul y x = x) : ¬ ∀ a b : X, lMul a (lMul b a) = 1 := by
  intro hkl
  have h := hkl y x
  rw [hxy, hyx] at h
  exact hx h

/-- Proof that `ThreeElemCKL.mid ≠ 1`. -/
lemma threeElemCKL_mid_ne_one : ThreeElemCKL.mid ≠ (1 : ThreeElemCKL) := by decide

/-- Proof that `ThreeElemCKL.bot ≠ 1`. -/
lemma threeElemCKL_bot_ne_one : ThreeElemCKL.bot ≠ (1 : ThreeElemCKL) := by decide

/-- In `SelfSimilarClosure ThreeElemCKL`, `ofWord [.mid, .bot]` equals `ofHom .mid * ofHom .bot`. -/
theorem threeElemCKL_ofWord_mid_bot :
    SelfSimilarClosure.ofWord
      (FreeMonoid.ofList
        [⟨ThreeElemCKL.mid, threeElemCKL_mid_ne_one⟩,
         ⟨ThreeElemCKL.bot, threeElemCKL_bot_ne_one⟩]) =
      SelfSimilarClosure.ofHom ThreeElemCKL.mid * SelfSimilarClosure.ofHom ThreeElemCKL.bot := by
  rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_singleton, map_mul,
    SelfSimilarClosure.ofHom_apply, SelfSimilarClosure.ofHom_apply,
    wordOf_ne threeElemCKL_mid_ne_one, wordOf_ne threeElemCKL_bot_ne_one]

/-- Witness that the CKL exchange law fails in `SelfSimilarClosure ThreeElemCKL`:
`mid · (bot · (mid * bot)) = 1 ≠ mid = bot · (mid · (mid * bot))`. -/
theorem selfSimilarClosure_threeElemCKL_lMul_left_comm_ne :
    lMul (SelfSimilarClosure.ofHom ThreeElemCKL.mid)
        (lMul (SelfSimilarClosure.ofHom ThreeElemCKL.bot)
          (SelfSimilarClosure.ofWord
            (FreeMonoid.ofList
              [⟨ThreeElemCKL.mid, threeElemCKL_mid_ne_one⟩,
               ⟨ThreeElemCKL.bot, threeElemCKL_bot_ne_one⟩]))) ≠
      lMul (SelfSimilarClosure.ofHom ThreeElemCKL.bot)
        (lMul (SelfSimilarClosure.ofHom ThreeElemCKL.mid)
          (SelfSimilarClosure.ofWord
            (FreeMonoid.ofList
              [⟨ThreeElemCKL.mid, threeElemCKL_mid_ne_one⟩,
               ⟨ThreeElemCKL.bot, threeElemCKL_bot_ne_one⟩]))) := by
  rw [threeElemCKL_ofWord_mid_bot]
  let m : SelfSimilarClosure ThreeElemCKL := SelfSimilarClosure.ofHom ThreeElemCKL.mid
  let b : SelfSimilarClosure ThreeElemCKL := SelfSimilarClosure.ofHom ThreeElemCKL.bot
  have h1 : lMul b (m * b) = m := SelfSimilarClosure.lMul_mul_self m b
  have hlhs : lMul m (lMul b (m * b)) = 1 := by rw [h1, lMul_self]
  have h2 : lMul m (m * b) = m * b := by
    have hm : m = SelfSimilarClosure.ofWord (wordOf ThreeElemCKL ThreeElemCKL.mid) :=
      SelfSimilarClosure.ofHom_apply ThreeElemCKL.mid
    have hb : b = SelfSimilarClosure.ofWord (wordOf ThreeElemCKL ThreeElemCKL.bot) :=
      SelfSimilarClosure.ofHom_apply ThreeElemCKL.bot
    change lMul m (m * b) = m * b
    rw [hm, hb, ← map_mul SelfSimilarClosure.ofWord, ← SelfSimilarClosure.ofWord_wordMul,
      wordMul_mul_right, wordMul_wordOf, ThreeElemCKL.lMul_bot_mid, wordOf_one, one_wordMul,
      wordMul_wordOf, ThreeElemCKL.lMul_mid_bot, map_mul]
  have hrhs : lMul b (lMul m (m * b)) = m := by rw [h2, SelfSimilarClosure.lMul_mul_self m b]
  rw [hlhs, hrhs]
  intro h
  have hhom : SelfSimilarClosure.ofHom (1 : ThreeElemCKL) =
      SelfSimilarClosure.ofHom ThreeElemCKL.mid := by
    rw [(SelfSimilarClosure.ofHom (X := ThreeElemCKL)).map_one]
    exact h
  exact threeElemCKL_mid_ne_one (SelfSimilarClosure.ofHom_injective hhom).symm

/-- `SelfSimilarClosure ThreeElemCKL` does not satisfy the CKL exchange identity, even though
`ThreeElemCKL` is a CKL-algebra (repaired Example 1.22). -/
theorem selfSimilarClosure_threeElemCKL_not_ckl :
    ¬ ∀ a b c : SelfSimilarClosure ThreeElemCKL, lMul a (lMul b c) = lMul b (lMul a c) := by
  intro h
  exact selfSimilarClosure_threeElemCKL_lMul_left_comm_ne
    (h (SelfSimilarClosure.ofHom ThreeElemCKL.mid)
      (SelfSimilarClosure.ofHom ThreeElemCKL.bot) _)

end RepairedExample122

section Lemma21

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

/-- Lemma 2.1(1): order characterization in `Semidirect ρ`:
$(y, v) \le (x, u) \iff v \le u \land y \le \rho_{u \cdot v}(x)$. -/
theorem semidirect_mem_Iic_iff (ρ : Operation X Y) (x y : X) (u v : Y) :
    (⟨y, v⟩ : Semidirect ρ) ≤ ⟨x, u⟩ ↔ v ≤ u ∧ y ≤ ρ (lMul u v) x :=
  Semidirect.le_iff ⟨y, v⟩ ⟨x, u⟩

/-- Lemma 2.1(2a): downset of `(1, u)` in `Semidirect ρ`:
$(y, v) \le (1, u) \iff v \le u$. -/
theorem semidirect_mem_Iic_one_snd (ρ : Operation X Y) (y : X) (u v : Y) :
    (⟨y, v⟩ : Semidirect ρ) ≤ ⟨1, u⟩ ↔ v ≤ u := by
  rw [semidirect_mem_Iic_iff, Operation.apply_self_one]
  exact and_iff_left (LAlgebra.le_one y)

/-- Lemma 2.1(2b): action of `leftMul (1, u)` on `(y, v) ≤ (1, u)`:
$\sigma_{(1, u)}(y, v) = (y, u \cdot v)$. -/
theorem semidirect_leftMul_one_snd (ρ : Operation X Y) {y : X} {u v : Y}
    (h : (⟨y, v⟩ : Semidirect ρ) ≤ ⟨1, u⟩) :
    leftMul (⟨1, u⟩ : Semidirect ρ) ⟨y, v⟩ = ⟨y, lMul u v⟩ := by
  have hvu : lMul v u = 1 :=
    (le_iff_lMul_eq_one v u).1 ((semidirect_mem_Iic_one_snd ρ y u v).1 h)
  rw [leftMul_apply]
  apply Semidirect.ext
  · rw [Semidirect.fst_lMul, Operation.apply_self_one, one_lMul, hvu, Operation.apply_one]
  · exact Semidirect.snd_lMul ⟨1, u⟩ ⟨y, v⟩

/-- Lemma 2.1(3a): downset of `(x, 1)` in `Semidirect ρ`:
$(y, v) \le (x, 1) \iff y \le \rho_v(x)$. -/
theorem semidirect_mem_Iic_fst_one (ρ : Operation X Y) (x y : X) (v : Y) :
    (⟨y, v⟩ : Semidirect ρ) ≤ ⟨x, 1⟩ ↔ y ≤ ρ v x := by
  rw [semidirect_mem_Iic_iff, one_lMul]
  exact and_iff_right (LAlgebra.le_one v)

/-- Lemma 2.1(3b): action of `leftMul (x, 1)` on `(y, v)` in `Semidirect ρ`:
$\sigma_{(x, 1)}(y, v) = (\rho_v(x) \cdot y, v)$. -/
theorem semidirect_leftMul_fst_one (ρ : Operation X Y) (x y : X) (v : Y) :
    leftMul (⟨x, 1⟩ : Semidirect ρ) ⟨y, v⟩ = ⟨lMul (ρ v x) y, v⟩ := by
  rw [leftMul_apply]
  apply Semidirect.ext
  · rw [Semidirect.fst_lMul, one_lMul, lMul_one, Operation.apply_one]
  · rw [Semidirect.snd_lMul, one_lMul]

/-- Lemma 2.1(4a): $(1, u) \cdot (x, u) = (x, 1)$ in `Semidirect ρ`. -/
theorem semidirect_lMul_one_snd (ρ : Operation X Y) (x : X) (u : Y) :
    lMul (⟨1, u⟩ : Semidirect ρ) ⟨x, u⟩ = ⟨x, 1⟩ := by
  apply Semidirect.ext
  · rw [Semidirect.fst_lMul, lMul_self, Operation.apply_one, Operation.apply_one, one_lMul]
  · rw [Semidirect.snd_lMul, lMul_self]

/-- Factorisation $(x, 1) * (1, u) = (x, u)$ inside `SelfSimilarClosure (Semidirect ρ)` for
arbitrary L-algebras `X` and `Y`. -/
theorem semidirect_ofHom_inl_mul_inr (ρ : Operation X Y) (x : X) (u : Y) :
    SelfSimilarClosure.ofHom (⟨x, 1⟩ : Semidirect ρ) *
        SelfSimilarClosure.ofHom (⟨1, u⟩ : Semidirect ρ) =
      SelfSimilarClosure.ofHom (⟨x, u⟩ : Semidirect ρ) := by
  have hcomp : ∀ a b : SelfSimilarClosure (Semidirect ρ), a * b ≤ b ∧ lMul b (a * b) = a :=
    fun a b ↦ ⟨SelfSimilarClosure.mul_le_right a b, SelfSimilarClosure.lMul_mul_self a b⟩
  rw [IsSelfSimilar.monoid_mul_eq_selfSimilarMul hcomp]
  let _ : IsSelfSimilar (SelfSimilarClosure (Semidirect ρ)) := SelfSimilarClosure.instIsSelfSimilar
  refine mul_eq_iff.2 ⟨?_, ?_⟩
  · refine (SelfSimilarClosure.ofHom (X := Semidirect ρ)).map_le ?_
    exact (semidirect_mem_Iic_one_snd ρ x u u).2 (LAlgebra.le_refl u)
  · rw [← (SelfSimilarClosure.ofHom (X := Semidirect ρ)).map_lMul, semidirect_lMul_one_snd]

end Lemma21

section Proposition22

open scoped QuantumAlgebra.SelfSimilar

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

/-- Proposition 2.2(1): `Semidirect ρ` is self-similar if and only if both `X` and `Y` are
self-similar. -/
theorem semidirect_isSelfSimilar_iff (ρ : Operation X Y) :
    IsSelfSimilar (Semidirect ρ) ↔ IsSelfSimilar X ∧ IsSelfSimilar Y := by
  constructor
  · intro hXY
    have hsurj := isSelfSimilar_iff_surjective.1 hXY
    refine ⟨isSelfSimilar_iff_surjective.2 fun x z ↦ ?_,
        isSelfSimilar_iff_surjective.2 fun u t ↦ ?_⟩
    · obtain ⟨⟨⟨y, v⟩, hp⟩, heq⟩ := hsurj ⟨x, 1⟩ ⟨z, 1⟩
      have hle : y ≤ ρ v x := (semidirect_mem_Iic_fst_one ρ x y v).1 hp
      have hact : leftMul (⟨x, 1⟩ : Semidirect ρ) ⟨y, v⟩ = ⟨z, 1⟩ := by
        rw [leftMul_apply]; exact heq
      rw [semidirect_leftMul_fst_one] at hact
      have hv : v = 1 := congrArg Semidirect.snd hact
      have hy : lMul (ρ v x) y = z := congrArg Semidirect.fst hact
      subst hv
      rw [Operation.apply_one] at hle hy
      exact ⟨⟨y, hle⟩, hy⟩
    · obtain ⟨⟨⟨y, v⟩, hp⟩, heq⟩ := hsurj ⟨1, u⟩ ⟨1, t⟩
      have hv : v ≤ u := (semidirect_mem_Iic_one_snd ρ y u v).1 hp
      have hact : leftMul (⟨1, u⟩ : Semidirect ρ) ⟨y, v⟩ = ⟨1, t⟩ := by
        rw [leftMul_apply]; exact heq
      rw [semidirect_leftMul_one_snd ρ hp] at hact
      exact ⟨⟨v, hv⟩, congrArg Semidirect.snd hact⟩
  · rintro ⟨hX, hY⟩
    refine isSelfSimilar_iff_surjective.2 fun ⟨x, u⟩ ⟨z, t⟩ ↦ ?_
    obtain ⟨⟨v, hv⟩, huv⟩ := isSelfSimilar_iff_surjective.1 hY u t
    have hvu1 : lMul v u = 1 := (le_iff_lMul_eq_one v u).1 hv
    obtain ⟨⟨y, hy⟩, hxy⟩ := isSelfSimilar_iff_surjective.1 hX (ρ t x) z
    have hy' : y ≤ ρ (lMul u v) x := by
      dsimp only at huv
      rwa [huv]
    have hp : (⟨y, v⟩ : Semidirect ρ) ≤ ⟨x, u⟩ :=
      (semidirect_mem_Iic_iff ρ x y u v).2 ⟨hv, hy'⟩
    refine ⟨⟨⟨y, v⟩, hp⟩, ?_⟩
    apply Semidirect.ext
    · rw [Semidirect.fst_lMul, huv, hvu1, Operation.apply_one, hxy]
    · rw [Semidirect.snd_lMul, huv]

/-- Local `IsSelfSimilar` instance on `Semidirect ρ` when `X` and `Y` are self-similar. -/
local instance instIsSelfSimilarSemidirect [IsSelfSimilar X] [IsSelfSimilar Y]
    (ρ : Operation X Y) : IsSelfSimilar (Semidirect ρ) :=
  (semidirect_isSelfSimilar_iff ρ).2 ⟨inferInstance, inferInstance⟩

/-- Proposition 2.2(2): when `X` and `Y` are self-similar, the canonical monoid operation on
`Semidirect ρ` is given by $(z, t) * (x, u) = (z * \rho_t(x), t * u)$. -/
theorem semidirect_mul_eq [IsSelfSimilar X] [IsSelfSimilar Y]
    (ρ : Operation X Y) (z x : X) (t u : Y) :
    (⟨z, t⟩ : Semidirect ρ) * ⟨x, u⟩ = ⟨z * ρ t x, t * u⟩ := by
  refine mul_eq_iff.2 ⟨(semidirect_mem_Iic_iff ρ x _ u _).2 ⟨mul_le_right t u, ?_⟩, ?_⟩
  · rw [lMul_mul_self t u]
    exact mul_le_right z (ρ t x)
  · apply Semidirect.ext
    · have htu : lMul (t * u) u = 1 := (le_iff_lMul_eq_one (t * u) u).1 (mul_le_right t u)
      rw [Semidirect.fst_lMul, lMul_mul_self t u, htu, Operation.apply_one, lMul_mul_self]
    · rw [Semidirect.snd_lMul, lMul_mul_self t u]

/-- Lemma 2.1(4b) for self-similar factors: $(x, 1) * (1, u) = (x, u)$ in `Semidirect ρ`. -/
theorem semidirect_inl_mul_inr [IsSelfSimilar X] [IsSelfSimilar Y]
    (ρ : Operation X Y) (x : X) (u : Y) :
    (⟨x, 1⟩ : Semidirect ρ) * ⟨1, u⟩ = ⟨x, u⟩ := by
  rw [semidirect_mul_eq, Operation.apply_self_one, selfSimilarMonoid_mul_one,
    selfSimilarMonoid_one_mul]

/-- Every element of a self-similar semidirect product factors as $(x, 1) * (1, u)$. -/
theorem semidirect_eq_inl_mul_inr [IsSelfSimilar X] [IsSelfSimilar Y]
    (ρ : Operation X Y) (p : Semidirect ρ) :
    ∃ x : X, ∃ u : Y, p = ⟨x, 1⟩ * ⟨1, u⟩ :=
  ⟨p.fst, p.snd, (semidirect_inl_mul_inr ρ p.fst p.snd).symm⟩

end Proposition22

section Proposition23

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

private noncomputable def liftSingleEnd (ρ : Operation X Y) (u : Y) :
    Hom (SelfSimilarClosure X) (SelfSimilarClosure X) :=
  SelfSimilarClosure.lift (SelfSimilarClosure.ofHom.comp (ρ u))

private lemma liftSingleEnd_ofHom (ρ : Operation X Y) (u : Y) (x : X) :
    liftSingleEnd ρ u (SelfSimilarClosure.ofHom x) = SelfSimilarClosure.ofHom (ρ u x) := by
  rw [liftSingleEnd, SelfSimilarClosure.lift_ofHom, Hom.comp_apply]

private lemma liftSingleEnd_one (ρ : Operation X Y) :
    liftSingleEnd ρ 1 = Hom.id (SelfSimilarClosure X) := by
  symm
  refine SelfSimilarClosure.lift_unique _ _ fun x ↦ ?_
  rw [Hom.id_apply, Hom.comp_apply, Operation.apply_one]

private lemma liftSingleEnd_lMul_comp (ρ : Operation X Y) (u v : Y) :
    (liftSingleEnd ρ (lMul u v)).comp (liftSingleEnd ρ u) =
      (liftSingleEnd ρ (lMul v u)).comp (liftSingleEnd ρ v) := by
  have h1 : (liftSingleEnd ρ (lMul u v)).comp (liftSingleEnd ρ u) =
      SelfSimilarClosure.lift (SelfSimilarClosure.ofHom.comp
        ((ρ (lMul u v)).comp (ρ u))) := by
    refine SelfSimilarClosure.lift_unique _ _ fun x ↦ ?_
    rw [Hom.comp_apply, Hom.comp_apply, Hom.comp_apply,
      liftSingleEnd_ofHom, liftSingleEnd_ofHom]
  have h2 : (liftSingleEnd ρ (lMul v u)).comp (liftSingleEnd ρ v) =
      SelfSimilarClosure.lift (SelfSimilarClosure.ofHom.comp
        ((ρ (lMul v u)).comp (ρ v))) := by
    refine SelfSimilarClosure.lift_unique _ _ fun x ↦ ?_
    rw [Hom.comp_apply, Hom.comp_apply, Hom.comp_apply,
      liftSingleEnd_ofHom, liftSingleEnd_ofHom]
  rw [h1, h2]
  congr 1
  ext x
  rw [Hom.comp_apply, Hom.comp_apply, Hom.comp_apply, Hom.comp_apply,
    ρ.apply_lMul_apply u v x]

private noncomputable def freeMonoidEnd (ρ : Operation X Y)
    (a : FreeMonoid {u : Y // u ≠ 1}) : Hom (SelfSimilarClosure X) (SelfSimilarClosure X) :=
  a.toList.foldr (fun u acc ↦ (liftSingleEnd ρ u.1).comp acc) (Hom.id (SelfSimilarClosure X))

private lemma freeMonoidEnd_one (ρ : Operation X Y) :
    freeMonoidEnd ρ 1 = Hom.id (SelfSimilarClosure X) := rfl

private lemma freeMonoidEnd_mul (ρ : Operation X Y) (a b : FreeMonoid {u : Y // u ≠ 1}) :
    freeMonoidEnd ρ (a * b) = (freeMonoidEnd ρ a).comp (freeMonoidEnd ρ b) := by
  simp only [freeMonoidEnd, FreeMonoid.toList_mul, List.foldr_append]
  induction a.toList with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldr_cons, ih]
    rw [Hom.comp_assoc]

private lemma freeMonoidEnd_wordOf (ρ : Operation X Y) (u : Y) :
    freeMonoidEnd ρ (wordOf Y u) = liftSingleEnd ρ u := by
  classical
  by_cases hu : u = 1
  · subst hu
    rw [wordOf_one, freeMonoidEnd_one, liftSingleEnd_one]
  · rw [wordOf_ne hu]
    simp [freeMonoidEnd]

private lemma wordMul_wordOf_eq_wordOf (a : FreeMonoid {u : Y // u ≠ 1}) (y : Y) :
    ∃ z : Y, wordMul a (wordOf Y y) = wordOf Y z := by
  obtain ⟨l, rfl⟩ : ∃ l, FreeMonoid.ofList l = a := ⟨a.toList, FreeMonoid.ofList_toList a⟩
  induction l with
  | nil => exact ⟨y, one_wordMul _⟩
  | cons x xs ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨lMul x.1 z, ?_⟩
    rw [FreeMonoid.ofList_cons, wordMul_mul_left, hz, ← wordOf_ne x.2, wordMul_wordOf]

private lemma freeMonoidEnd_wordMul_wordOf (ρ : Operation X Y)
    (l : List {u : Y // u ≠ 1}) (y : Y) :
    (freeMonoidEnd ρ (wordMul (FreeMonoid.ofList l) (wordOf Y y))).comp
        (freeMonoidEnd ρ (FreeMonoid.ofList l)) =
      (freeMonoidEnd ρ (wordMul (wordOf Y y) (FreeMonoid.ofList l))).comp
        (freeMonoidEnd ρ (wordOf Y y)) := by
  induction l with
  | nil =>
    rw [FreeMonoid.ofList_nil, one_wordMul, wordMul_one, freeMonoidEnd_one, Hom.comp_id,
      Hom.id_comp]
  | cons x xs ih =>
    obtain ⟨y', hy'⟩ := wordMul_wordOf_eq_wordOf (FreeMonoid.ofList xs) y
    have hbase :
        (freeMonoidEnd ρ (wordMul (FreeMonoid.of x) (wordOf Y y'))).comp
            (freeMonoidEnd ρ (FreeMonoid.of x)) =
          (freeMonoidEnd ρ (wordMul (wordOf Y y') (FreeMonoid.of x))).comp
            (freeMonoidEnd ρ (wordOf Y y')) := by
      rw [← wordOf_ne x.2, wordMul_wordOf, wordMul_wordOf,
        freeMonoidEnd_wordOf, freeMonoidEnd_wordOf, freeMonoidEnd_wordOf, freeMonoidEnd_wordOf]
      exact liftSingleEnd_lMul_comp ρ x.1 y'
    calc
      (freeMonoidEnd ρ (wordMul (FreeMonoid.ofList (x :: xs)) (wordOf Y y))).comp
          (freeMonoidEnd ρ (FreeMonoid.ofList (x :: xs)))
        = (freeMonoidEnd ρ (wordMul (FreeMonoid.of x) (wordOf Y y'))).comp
            ((freeMonoidEnd ρ (FreeMonoid.of x)).comp
              (freeMonoidEnd ρ (FreeMonoid.ofList xs))) := by
            rw [FreeMonoid.ofList_cons, wordMul_mul_left, hy', freeMonoidEnd_mul]
      _ = ((freeMonoidEnd ρ (wordMul (FreeMonoid.of x) (wordOf Y y'))).comp
            (freeMonoidEnd ρ (FreeMonoid.of x))).comp
            (freeMonoidEnd ρ (FreeMonoid.ofList xs)) := (Hom.comp_assoc _ _ _).symm
      _ = ((freeMonoidEnd ρ (wordMul (wordOf Y y') (FreeMonoid.of x))).comp
            (freeMonoidEnd ρ (wordOf Y y'))).comp
            (freeMonoidEnd ρ (FreeMonoid.ofList xs)) := by rw [hbase]
      _ = (freeMonoidEnd ρ (wordMul (wordOf Y y') (FreeMonoid.of x))).comp
            ((freeMonoidEnd ρ (wordMul (FreeMonoid.ofList xs) (wordOf Y y))).comp
              (freeMonoidEnd ρ (FreeMonoid.ofList xs))) := by
            rw [← hy', Hom.comp_assoc]
      _ = (freeMonoidEnd ρ (wordMul (wordOf Y y') (FreeMonoid.of x))).comp
            ((freeMonoidEnd ρ (wordMul (wordOf Y y) (FreeMonoid.ofList xs))).comp
              (freeMonoidEnd ρ (wordOf Y y))) := by rw [ih]
      _ = (freeMonoidEnd ρ (wordMul (wordOf Y y) (FreeMonoid.ofList (x :: xs)))).comp
            (freeMonoidEnd ρ (wordOf Y y)) := by
            rw [FreeMonoid.ofList_cons, wordMul_mul_right, hy', freeMonoidEnd_mul, Hom.comp_assoc]

private lemma freeMonoidEnd_wordMul_comp (ρ : Operation X Y)
    (a b : FreeMonoid {u : Y // u ≠ 1}) :
    (freeMonoidEnd ρ (wordMul a b)).comp (freeMonoidEnd ρ a) =
      (freeMonoidEnd ρ (wordMul b a)).comp (freeMonoidEnd ρ b) := by
  obtain ⟨lb, rfl⟩ : ∃ l, FreeMonoid.ofList l = b := ⟨b.toList, FreeMonoid.ofList_toList b⟩
  induction lb generalizing a with
  | nil =>
    rw [FreeMonoid.ofList_nil, wordMul_one, one_wordMul, freeMonoidEnd_one, Hom.comp_id,
      Hom.id_comp]
  | cons x xs ih =>
    have hstep :
        (freeMonoidEnd ρ (wordMul (FreeMonoid.of x) (wordMul (FreeMonoid.ofList xs) a))).comp
            (freeMonoidEnd ρ (FreeMonoid.of x)) =
          (freeMonoidEnd ρ (wordMul (wordMul (FreeMonoid.ofList xs) a) (FreeMonoid.of x))).comp
            (freeMonoidEnd ρ (wordMul (FreeMonoid.ofList xs) a)) := by
      have h := freeMonoidEnd_wordMul_wordOf ρ (wordMul (FreeMonoid.ofList xs) a).toList x.1
      rw [FreeMonoid.ofList_toList, wordOf_ne x.2] at h
      exact h.symm
    calc
      (freeMonoidEnd ρ (wordMul a (FreeMonoid.ofList (x :: xs)))).comp (freeMonoidEnd ρ a)
        = (freeMonoidEnd ρ (wordMul (wordMul (FreeMonoid.ofList xs) a) (FreeMonoid.of x) *
            wordMul a (FreeMonoid.ofList xs))).comp (freeMonoidEnd ρ a) := by
            rw [FreeMonoid.ofList_cons, wordMul_mul_right]
      _ = (freeMonoidEnd ρ (wordMul (wordMul (FreeMonoid.ofList xs) a) (FreeMonoid.of x))).comp
            ((freeMonoidEnd ρ (wordMul a (FreeMonoid.ofList xs))).comp (freeMonoidEnd ρ a)) := by
            rw [freeMonoidEnd_mul, Hom.comp_assoc]
      _ = (freeMonoidEnd ρ (wordMul (wordMul (FreeMonoid.ofList xs) a) (FreeMonoid.of x))).comp
            ((freeMonoidEnd ρ (wordMul (FreeMonoid.ofList xs) a)).comp
              (freeMonoidEnd ρ (FreeMonoid.ofList xs))) := by rw [ih a]
      _ = ((freeMonoidEnd ρ (wordMul (wordMul (FreeMonoid.ofList xs) a) (FreeMonoid.of x))).comp
            (freeMonoidEnd ρ (wordMul (FreeMonoid.ofList xs) a))).comp
            (freeMonoidEnd ρ (FreeMonoid.ofList xs)) := (Hom.comp_assoc _ _ _).symm
      _ = ((freeMonoidEnd ρ (wordMul (FreeMonoid.of x) (wordMul (FreeMonoid.ofList xs) a))).comp
            (freeMonoidEnd ρ (FreeMonoid.of x))).comp
            (freeMonoidEnd ρ (FreeMonoid.ofList xs)) := by rw [← hstep]
      _ = (freeMonoidEnd ρ (wordMul (FreeMonoid.ofList (x :: xs)) a)).comp
            (freeMonoidEnd ρ (FreeMonoid.ofList (x :: xs))) := by
            rw [FreeMonoid.ofList_cons, wordMul_mul_left, freeMonoidEnd_mul, Hom.comp_assoc]

private lemma freeMonoidEnd_respects_rumpRel (ρ : Operation X Y)
    {a b : FreeMonoid {u : Y // u ≠ 1}} (h : rumpRel Y a b) :
    freeMonoidEnd ρ a = freeMonoidEnd ρ b := by
  obtain ⟨hab, hba⟩ := rumpRel_iff.1 h
  calc
    freeMonoidEnd ρ a
      = (freeMonoidEnd ρ 1).comp (freeMonoidEnd ρ a) := (Hom.id_comp _).symm
    _ = (freeMonoidEnd ρ (wordMul a b)).comp (freeMonoidEnd ρ a) := by rw [hab]
    _ = (freeMonoidEnd ρ (wordMul b a)).comp (freeMonoidEnd ρ b) :=
        freeMonoidEnd_wordMul_comp ρ a b
    _ = (freeMonoidEnd ρ 1).comp (freeMonoidEnd ρ b) := by rw [hba]
    _ = freeMonoidEnd ρ b := Hom.id_comp _

private noncomputable def closureEnd (ρ : Operation X Y) (u : SelfSimilarClosure Y) :
    Hom (SelfSimilarClosure X) (SelfSimilarClosure X) :=
  freeMonoidEnd ρ (Classical.choose (SelfSimilarClosure.ofWord_surjective u))

private lemma closureEnd_ofWord (ρ : Operation X Y) (u : FreeMonoid {y : Y // y ≠ 1}) :
    closureEnd ρ (SelfSimilarClosure.ofWord u) = freeMonoidEnd ρ u := by
  refine freeMonoidEnd_respects_rumpRel ρ ?_
  exact SelfSimilarClosure.ofWord_eq_iff.1
    (Classical.choose_spec (SelfSimilarClosure.ofWord_surjective (SelfSimilarClosure.ofWord u)))

/-- Proposition 2.3: canonical extension of an L-algebra operation `ρ : Operation X Y` to an
operation of `SelfSimilarClosure Y` on `SelfSimilarClosure X`. -/
noncomputable def selfSimilarClosureOperation (ρ : Operation X Y) :
    Operation (SelfSimilarClosure X) (SelfSimilarClosure Y) where
  toFun := closureEnd ρ
  map_one' := by
    rw [← map_one (SelfSimilarClosure.ofWord (X := Y)), closureEnd_ofWord, freeMonoidEnd_one]
  map_lMul_comp' u v a := by
    obtain ⟨u₀, rfl⟩ := SelfSimilarClosure.ofWord_surjective u
    obtain ⟨v₀, rfl⟩ := SelfSimilarClosure.ofWord_surjective v
    rw [← SelfSimilarClosure.ofWord_wordMul, ← SelfSimilarClosure.ofWord_wordMul,
      closureEnd_ofWord, closureEnd_ofWord, closureEnd_ofWord, closureEnd_ofWord]
    simpa only [Hom.comp_apply] using
      congrArg (fun f : Hom (SelfSimilarClosure X) (SelfSimilarClosure X) ↦ f a)
        (freeMonoidEnd_wordMul_comp ρ u₀ v₀)

private lemma selfSimilarClosureOperation_ofWord (ρ : Operation X Y)
    (u : FreeMonoid {y : Y // y ≠ 1}) :
    selfSimilarClosureOperation ρ (SelfSimilarClosure.ofWord u) = freeMonoidEnd ρ u :=
  closureEnd_ofWord ρ u

/-- Evaluation of `selfSimilarClosureOperation ρ` at `ofHom u` coincides with
`SelfSimilarClosure.lift (ofHom.comp (ρ u))`. -/
theorem selfSimilarClosureOperation_ofHom_eq_lift (ρ : Operation X Y) (u : Y) :
    selfSimilarClosureOperation ρ (SelfSimilarClosure.ofHom u) =
      SelfSimilarClosure.lift (SelfSimilarClosure.ofHom.comp (ρ u)) := by
  rw [SelfSimilarClosure.ofHom_apply, selfSimilarClosureOperation_ofWord, freeMonoidEnd_wordOf]
  rfl

/-- Proposition 2.3 (extension property): for all $u \in Y$ and $x \in X$,
$\tilde{\rho}_{u}(x) = \rho_{u}(x)$ inside `SelfSimilarClosure X`. -/
@[simp]
theorem selfSimilarClosureOperation_ofHom (ρ : Operation X Y) (u : Y) (x : X) :
    selfSimilarClosureOperation ρ (SelfSimilarClosure.ofHom u) (SelfSimilarClosure.ofHom x) =
      SelfSimilarClosure.ofHom (ρ u x) := by
  rw [selfSimilarClosureOperation_ofHom_eq_lift, SelfSimilarClosure.lift_ofHom, Hom.comp_apply]

end Proposition23

section Theorem24

open scoped QuantumAlgebra.SelfSimilar

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

local instance instIsSelfSimilarSemidirect' [IsSelfSimilar X] [IsSelfSimilar Y]
    (ρ : Operation X Y) : IsSelfSimilar (Semidirect ρ) :=
  (semidirect_isSelfSimilar_iff ρ).2 ⟨inferInstance, inferInstance⟩

/-- Monoid multiplication law in `Semidirect (selfSimilarClosureOperation ρ)` using the
`SelfSimilarClosure` monoid operations on each component. -/
theorem semidirect_selfSimilarClosure_mul_eq (ρ : Operation X Y)
    (z x : SelfSimilarClosure X) (t u : SelfSimilarClosure Y) :
    (⟨z, t⟩ : Semidirect (selfSimilarClosureOperation ρ)) * ⟨x, u⟩ =
      ⟨z * selfSimilarClosureOperation ρ t x, t * u⟩ := by
  rw [semidirect_mul_eq]
  have hX : ∀ a b : SelfSimilarClosure X, a * b ≤ b ∧ lMul b (a * b) = a :=
    fun a b ↦ ⟨SelfSimilarClosure.mul_le_right a b, SelfSimilarClosure.lMul_mul_self a b⟩
  have hY : ∀ a b : SelfSimilarClosure Y, a * b ≤ b ∧ lMul b (a * b) = a :=
    fun a b ↦ ⟨SelfSimilarClosure.mul_le_right a b, SelfSimilarClosure.lMul_mul_self a b⟩
  congr 1
  · exact (IsSelfSimilar.monoid_mul_eq_selfSimilarMul hX _ _).symm
  · exact (IsSelfSimilar.monoid_mul_eq_selfSimilarMul hY _ _).symm

/-- Canonical L-algebra homomorphism `Semidirect ρ → Semidirect (selfSimilarClosureOperation ρ)`,
mapping $(x, u) \mapsto (\iota_X(x), \iota_Y(u))$. -/
noncomputable def inlSemidirectClosureHom (ρ : Operation X Y) :
    Hom (Semidirect ρ) (Semidirect (selfSimilarClosureOperation ρ)) where
  toFun p := ⟨SelfSimilarClosure.ofHom p.fst, SelfSimilarClosure.ofHom p.snd⟩
  map_lMul' p q := by
    apply Semidirect.ext
    · simp only [Semidirect.fst_lMul, ← (SelfSimilarClosure.ofHom (X := Y)).map_lMul,
        selfSimilarClosureOperation_ofHom, ← (SelfSimilarClosure.ofHom (X := X)).map_lMul]
    · simp only [Semidirect.snd_lMul, Hom.map_lMul]

@[simp]
lemma inlSemidirectClosureHom_apply (ρ : Operation X Y) (p : Semidirect ρ) :
    inlSemidirectClosureHom ρ p =
      ⟨SelfSimilarClosure.ofHom p.fst, SelfSimilarClosure.ofHom p.snd⟩ := by
  rfl

/-- The canonical embedding `inlSemidirectClosureHom ρ` is injective. -/
theorem inlSemidirectClosureHom_injective (ρ : Operation X Y) :
    Function.Injective (inlSemidirectClosureHom ρ) := by
  intro p q h
  exact Semidirect.ext
    (SelfSimilarClosure.ofHom_injective (congrArg Semidirect.fst h))
    (SelfSimilarClosure.ofHom_injective (congrArg Semidirect.snd h))

/-- The image of `inlSemidirectClosureHom ρ` generates
`Semidirect (selfSimilarClosureOperation ρ)` as a monoid. -/
theorem submonoid_closure_range_inlSemidirectClosureHom (ρ : Operation X Y) :
    Submonoid.closure (Set.range (inlSemidirectClosureHom ρ)) = ⊤ := by
  let S : Submonoid (Semidirect (selfSimilarClosureOperation ρ)) :=
    Submonoid.closure (Set.range (inlSemidirectClosureHom ρ))
  let f₁ : SelfSimilarClosure X →* Semidirect (selfSimilarClosureOperation ρ) :=
    { toFun := fun a ↦ ⟨a, 1⟩
      map_one' := Semidirect.mk_one.trans (selfSimilarMonoid_one _).symm
      map_mul' := fun a b ↦ by
        rw [semidirect_selfSimilarClosure_mul_eq, Operation.apply_one, mul_one] }
  let f₂ : SelfSimilarClosure Y →* Semidirect (selfSimilarClosureOperation ρ) :=
    { toFun := fun u ↦ ⟨1, u⟩
      map_one' := Semidirect.mk_one.trans (selfSimilarMonoid_one _).symm
      map_mul' := fun u v ↦ by
        rw [semidirect_selfSimilarClosure_mul_eq, Operation.apply_self_one, one_mul] }
  have hf₁ : ∀ a : SelfSimilarClosure X,
      (⟨a, 1⟩ : Semidirect (selfSimilarClosureOperation ρ)) ∈ S := by
    intro a
    have hle : Submonoid.closure (Set.range (SelfSimilarClosure.ofHom (X := X))) ≤ S.comap f₁ := by
      rw [Submonoid.closure_le]
      rintro _ ⟨x, rfl⟩
      exact Submonoid.subset_closure ⟨⟨x, 1⟩, by simp [f₁]⟩
    rw [SelfSimilarClosure.submonoid_closure_range_ofHom] at hle
    exact hle (Submonoid.mem_top a)
  have hf₂ : ∀ u : SelfSimilarClosure Y,
      (⟨1, u⟩ : Semidirect (selfSimilarClosureOperation ρ)) ∈ S := by
    intro u
    have hle : Submonoid.closure (Set.range (SelfSimilarClosure.ofHom (X := Y))) ≤ S.comap f₂ := by
      rw [Submonoid.closure_le]
      rintro _ ⟨v, rfl⟩
      exact Submonoid.subset_closure ⟨⟨1, v⟩, by simp [f₂]⟩
    rw [SelfSimilarClosure.submonoid_closure_range_ofHom] at hle
    exact hle (Submonoid.mem_top u)
  refine eq_top_iff.2 fun ⟨a, b⟩ _ ↦ ?_
  have hprod : (⟨a, b⟩ : Semidirect (selfSimilarClosureOperation ρ)) = ⟨a, 1⟩ * ⟨1, b⟩ := by
    rw [semidirect_selfSimilarClosure_mul_eq, Operation.apply_self_one, mul_one, one_mul]
  rw [hprod]
  exact Submonoid.mul_mem S (hf₁ a) (hf₂ b)

/-- Theorem 2.4 (`Thm: Gothere`, closure characterization):
`(Semidirect (selfSimilarClosureOperation ρ), inlSemidirectClosureHom ρ)` is a self-similar
closure of `Semidirect ρ`. -/
theorem semidirect_selfSimilarClosure_isSelfSimilarClosure (ρ : Operation X Y) :
    IsSelfSimilarClosure (inlSemidirectClosureHom ρ) :=
  (isSelfSimilarClosure_iff _).2
    ⟨inferInstance,
     inlSemidirectClosureHom_injective ρ,
     submonoid_closure_range_inlSemidirectClosureHom ρ,
     fun a b ↦ ⟨mul_le_right a b, lMul_mul_self a b⟩⟩

/-- Theorem 2.4 (`Thm: Gothere`, L-algebra isomorphism): canonical L-algebra isomorphism
$S(X \rtimes_\rho Y) \cong S(X) \rtimes_{\tilde{\rho}} S(Y)$. -/
noncomputable def selfSimilarClosureSemidirectEquiv (ρ : Operation X Y) :
    LAlgebra.Equiv (SelfSimilarClosure (Semidirect ρ))
      (Semidirect (selfSimilarClosureOperation ρ)) :=
  IsSelfSimilarClosure.equiv (semidirect_selfSimilarClosure_isSelfSimilarClosure ρ)

@[simp]
theorem selfSimilarClosureSemidirectEquiv_ofHom (ρ : Operation X Y) (p : Semidirect ρ) :
    selfSimilarClosureSemidirectEquiv ρ (SelfSimilarClosure.ofHom p) =
      inlSemidirectClosureHom ρ p :=
  IsSelfSimilarClosure.equiv_ofHom (semidirect_selfSimilarClosure_isSelfSimilarClosure ρ) p

/-- Theorem 2.4 (`Thm: Gothere`, monoid isomorphism): canonical monoid isomorphism
$S(X \rtimes_\rho Y) \cong S(X) \rtimes_{\tilde{\rho}} S(Y)$. -/
noncomputable def selfSimilarClosureSemidirectMulEquiv (ρ : Operation X Y) :
    SelfSimilarClosure (Semidirect ρ) ≃* Semidirect (selfSimilarClosureOperation ρ) :=
  IsSelfSimilarClosure.mulEquiv (semidirect_selfSimilarClosure_isSelfSimilarClosure ρ)

@[simp]
theorem selfSimilarClosureSemidirectMulEquiv_ofHom (ρ : Operation X Y) (p : Semidirect ρ) :
    selfSimilarClosureSemidirectMulEquiv ρ (SelfSimilarClosure.ofHom p) =
      inlSemidirectClosureHom ρ p :=
  IsSelfSimilarClosure.mulEquiv_ofHom (semidirect_selfSimilarClosure_isSelfSimilarClosure ρ) p

end Theorem24

section Corollary25

variable {X Y : Type*} [KLAlgebra X] [KLAlgebra Y]

/-- Corollary 2.5 (KL identity): if `X` and `Y` are KL-algebras and `ρ : KLAlgebra.Operation X Y`
is a KL-operation, then `Semidirect (selfSimilarClosureOperation ρ.toOperation)` satisfies the KL
identity $p \cdot (q \cdot p) = 1$. -/
theorem semidirect_selfSimilarClosure_isKL (ρ : KLAlgebra.Operation X Y)
    (p q : Semidirect (selfSimilarClosureOperation ρ.toOperation)) :
    lMul p (lMul q p) = 1 := by
  let _ : KLAlgebra (Semidirect ρ.toOperation) := KLAlgebra.Semidirect.instKLAlgebra ρ
  let e := selfSimilarClosureSemidirectEquiv ρ.toOperation
  calc
    lMul p (lMul q p)
      = lMul (e (e.symm p)) (lMul (e (e.symm q)) (e (e.symm p))) := by
          rw [e.apply_symm_apply, e.apply_symm_apply]
    _ = e (lMul (e.symm p) (lMul (e.symm q) (e.symm p))) := by
          rw [← e.map_lMul, ← e.map_lMul]
    _ = e 1 := by rw [KLAlgebra.lMul_lMul_self]
    _ = 1 := e.map_one

/-- Corollary 2.5: for KL-algebras `X` and `Y` and a KL-operation `ρ : KLAlgebra.Operation X Y`,
`Semidirect (selfSimilarClosureOperation ρ.toOperation)` is a `KLAlgebra`. -/
@[instance_reducible]
noncomputable def semidirectSelfSimilarClosureKLAlgebra (ρ : KLAlgebra.Operation X Y) :
    KLAlgebra (Semidirect (selfSimilarClosureOperation ρ.toOperation)) where
  toLAlgebra := inferInstance
  lMul_lMul_self := semidirect_selfSimilarClosure_isKL ρ

end Corollary25

end Papers.arxiv_2512_08579
