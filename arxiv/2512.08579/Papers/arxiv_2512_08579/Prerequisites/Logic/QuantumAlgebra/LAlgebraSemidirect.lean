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
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Operations and Semidirect Products of L-Algebras

This module formalizes Rump's theory of L-algebra operations and semidirect products across the
L-, KL-, CKL-, and Hilbert-algebra hierarchy, together with Rump's characterization of KL
semidirect products, symmetric subalgebras and symmetric semidirect products for CKL- and
Hilbert-algebra operations, the canonical self-operation on a Hilbert algebra, and concrete finite
Boolean models.

## Main declarations

- `QuantumAlgebra.LAlgebra.Operation`: L-algebra operations $\rho : Y \to \mathrm{End}(X)$
  satisfying $\rho_1 = \mathrm{id}_X$ and $\rho_{u \cdot v} \circ \rho_u =
  \rho_{v \cdot u} \circ \rho_v$, together with `Operation.triv` and `Operation.compHom`.
- `QuantumAlgebra.LAlgebra.Prod`, `QuantumAlgebra.LAlgebra.Semidirect`,
  `QuantumAlgebra.LAlgebra.Semidirect.equivProd`: direct products and semidirect products
  $X \rtimes_\rho Y$ of L-algebras, canonical homomorphisms `inlHom`, `inrHom`, `sndHom`, and the
  equivalence with `LAlgebra.Prod` for the trivial operation.
- `QuantumAlgebra.LAlgebra.Semidirect.isKL_iff`, `QuantumAlgebra.KLAlgebra.Operation`,
  `QuantumAlgebra.KLAlgebra.Semidirect.instKLAlgebra`: Rump's characterization of when a
  semidirect product is a KL-algebra (`x ≤ ρ u x` for all `x, u`).
- `QuantumAlgebra.CKLAlgebra.Operation`, `QuantumAlgebra.CKLAlgebra.Operation.apply_apply`,
  `QuantumAlgebra.CKLAlgebra.symSubalgebra`, `QuantumAlgebra.CKLAlgebra.SymSemidirect`: CKL
  operations, idempotence $\rho_u(\rho_u(x)) = \rho_u(x)$, and the symmetric semidirect CKL
  subalgebra $\{ (x, u) \mid \rho_u(x) = x \}$.
- `QuantumAlgebra.HilbertAlgebra.Operation`, `QuantumAlgebra.HilbertAlgebra.selfOperation`,
  `QuantumAlgebra.HilbertAlgebra.SymSemidirect`: Hilbert operations, the self-operation
  $u \mapsto (x \mapsto u \cdot x)$, and the Hilbert algebra structure on the symmetric semidirect
  product.
- Concrete models on `Bool` and `BooleanAsLAlgebra (Fin 2 → Bool)` verifying non-triviality and
  sharpness across the hierarchy.
-/

public section

namespace QuantumAlgebra

open LAlgebra

section LAlgebraOperations

/-- An *L-algebra operation* of an L-algebra `Y` on an L-algebra `X` is a map
$\rho : Y \to \mathrm{Hom}(X, X)$ satisfying $\rho_1 = \mathrm{id}_X$ and
$\rho_{u \cdot v}(\rho_u(x)) = \rho_{v \cdot u}(\rho_v(x))$ for all $u, v \in Y$ and $x \in X$. -/
structure LAlgebra.Operation (X Y : Type*) [LAlgebra X] [LAlgebra Y] where
  /-- Underlying family of L-algebra endomorphisms of `X` indexed by `Y`. -/
  toFun : Y → LAlgebra.Hom X X
  /-- Unit axiom: $\rho_1 = \mathrm{id}_X$. -/
  map_one' : toFun 1 = LAlgebra.Hom.id X
  /-- Cycloid-like compatibility: $\rho_{u \cdot v}(\rho_u(x)) = \rho_{v \cdot u}(\rho_v(x))$. -/
  map_lMul_comp' : ∀ u v : Y, ∀ x : X,
    toFun (lMul u v) (toFun u x) = toFun (lMul v u) (toFun v x)

namespace LAlgebra.Operation

variable {X Y Z : Type*} [LAlgebra X] [LAlgebra Y] [LAlgebra Z]

/-- `FunLike` instance for L-algebra operations. -/
instance instFunLike : FunLike (Operation X Y) Y (Hom X X) where
  coe ρ := ρ.toFun
  coe_injective ρ₁ ρ₂ h := by cases ρ₁; cases ρ₂; congr

/-- Extensionality for `LAlgebra.Operation`: two operations are equal if they agree on all
elements of `Y`. -/
@[ext]
theorem ext {ρ₁ ρ₂ : Operation X Y} (h : ∀ u : Y, ρ₁ u = ρ₂ u) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

/-- Pointwise extensionality for `LAlgebra.Operation`. -/
theorem ext_apply {ρ₁ ρ₂ : Operation X Y} (h : ∀ u : Y, ∀ x : X, ρ₁ u x = ρ₂ u x) : ρ₁ = ρ₂ :=
  ext fun u ↦ Hom.ext (h u)

@[simp]
lemma toFun_eq_coe (ρ : Operation X Y) : ρ.toFun = ρ := by rfl

/-- The identity endomorphism property $\rho_1 = \mathrm{id}_X$. -/
lemma map_one (ρ : Operation X Y) : ρ 1 = Hom.id X :=
  ρ.map_one'

/-- Applying $\rho_1$ acts as the identity on `X`. -/
@[simp, grind =]
lemma apply_one (ρ : Operation X Y) (x : X) : ρ 1 x = x := by
  rw [← toFun_eq_coe, ρ.map_one', Hom.id_apply]

/-- Compatibility identity $\rho_{u \cdot v}(\rho_u(x)) = \rho_{v \cdot u}(\rho_v(x))$. -/
lemma apply_lMul_apply (ρ : Operation X Y) (u v : Y) (x : X) :
    ρ (lMul u v) (ρ u x) = ρ (lMul v u) (ρ v x) :=
  ρ.map_lMul_comp' u v x

/-- Every $\rho_u$ preserves L-algebra multiplication on `X`. -/
lemma apply_lMul (ρ : Operation X Y) (u : Y) (x y : X) :
    ρ u (lMul x y) = lMul (ρ u x) (ρ u y) :=
  (ρ u).map_lMul x y

/-- Every $\rho_u$ fixes $1 \in X$. -/
lemma apply_self_one (ρ : Operation X Y) (u : Y) : ρ u 1 = 1 :=
  (ρ u).map_one

/-- Every $\rho_u$ is monotone with respect to the induced partial order on `X`. -/
lemma apply_le (ρ : Operation X Y) (u : Y) {x y : X} (h : x ≤ y) : ρ u x ≤ ρ u y :=
  (ρ u).map_le h

variable (X Y) in
/-- Trivial L-algebra operation sending every $u \in Y$ to $\mathrm{id}_X$. -/
def triv : Operation X Y where
  toFun _ := Hom.id X
  map_one' := rfl
  map_lMul_comp' _ _ _ := rfl

lemma triv_def (u : Y) : triv X Y u = Hom.id X := by rfl

@[simp, grind =]
lemma triv_apply (u : Y) (x : X) : triv X Y u x = x := by
  rw [triv_def, Hom.id_apply]

/-- Pullback of an L-algebra operation `ρ : Operation X Z` along a homomorphism `f : Hom Y Z`. -/
def compHom (ρ : Operation X Z) (f : Hom Y Z) : Operation X Y where
  toFun u := ρ (f u)
  map_one' := by rw [f.map_one, ρ.map_one]
  map_lMul_comp' u v x := by
    rw [f.map_lMul, f.map_lMul]
    exact ρ.apply_lMul_apply (f u) (f v) x

lemma compHom_def (ρ : Operation X Z) (f : Hom Y Z) (u : Y) :
    ρ.compHom f u = ρ (f u) := by rfl

@[simp, grind =]
lemma compHom_apply (ρ : Operation X Z) (f : Hom Y Z) (u : Y) (x : X) :
    (ρ.compHom f) u x = ρ (f u) x := by rfl

end LAlgebra.Operation

end LAlgebraOperations

section DirectAndSemidirectProducts

/-- Direct product of two L-algebras `X` and `Y` with componentwise unit `(1, 1)`, multiplication,
and partial order, wrapped as a dedicated structure to avoid `One`/`LE` typeclass diamonds on
`_root_.Prod`. -/
@[ext]
structure LAlgebra.Prod (X Y : Type*) where
  /-- First component in `X`. -/
  fst : X
  /-- Second component in `Y`. -/
  snd : Y
  deriving DecidableEq

namespace LAlgebra.Prod

section Basic

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

instance instOne : One (Prod X Y) := ⟨⟨1, 1⟩⟩

instance instLE : LE (Prod X Y) := ⟨fun p q ↦ p.fst ≤ q.fst ∧ p.snd ≤ q.snd⟩

/-- Componentwise L-algebra structure on `LAlgebra.Prod X Y`. -/
instance instLAlgebra : LAlgebra (Prod X Y) where
  lMul p q := ⟨lMul p.fst q.fst, lMul p.snd q.snd⟩
  one_lMul p := Prod.ext (one_lMul p.fst) (one_lMul p.snd)
  lMul_one p := Prod.ext (lMul_one p.fst) (lMul_one p.snd)
  lMul_self p := Prod.ext (lMul_self p.fst) (lMul_self p.snd)
  cycloid p q r := Prod.ext (cycloid p.fst q.fst r.fst) (cycloid p.snd q.snd r.snd)
  lMul_antisymm {p q} h1 h2 := Prod.ext
    (lMul_antisymm (congrArg fst h1) (congrArg fst h2))
    (lMul_antisymm (congrArg snd h1) (congrArg snd h2))
  le_iff_lMul_eq_one p q := by
    refine ⟨fun ⟨h1, h2⟩ ↦
        Prod.ext ((le_iff_lMul_eq_one _ _).1 h1) ((le_iff_lMul_eq_one _ _).1 h2),
      fun h ↦ ⟨(le_iff_lMul_eq_one _ _).2 (congrArg fst h),
        (le_iff_lMul_eq_one _ _).2 (congrArg snd h)⟩⟩

@[simp, grind =]
lemma fst_one : (1 : Prod X Y).fst = 1 := by rfl

@[simp, grind =]
lemma snd_one : (1 : Prod X Y).snd = 1 := by rfl

@[simp]
lemma mk_one : (⟨1, 1⟩ : Prod X Y) = 1 := by rfl

@[simp, grind =]
lemma fst_lMul (p q : Prod X Y) : (lMul p q).fst = lMul p.fst q.fst := by rfl

@[simp, grind =]
lemma snd_lMul (p q : Prod X Y) : (lMul p q).snd = lMul p.snd q.snd := by rfl

@[simp]
lemma mk_lMul (x y : X) (u v : Y) :
    lMul (⟨x, u⟩ : Prod X Y) ⟨y, v⟩ = ⟨lMul x y, lMul u v⟩ := by rfl

@[simp]
lemma le_iff (p q : Prod X Y) : p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd := by rfl

/-- Underlying bijection between `LAlgebra.Prod X Y` and `X × Y`. -/
def toProdEquiv : Prod X Y ≃ X × Y where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Basic

instance instKLAlgebra {X Y : Type*} [KLAlgebra X] [KLAlgebra Y] : KLAlgebra (Prod X Y) where
  lMul_lMul_self p q :=
    Prod.ext (KLAlgebra.lMul_lMul_self p.fst q.fst) (KLAlgebra.lMul_lMul_self p.snd q.snd)

instance instCKLAlgebra {X Y : Type*} [CKLAlgebra X] [CKLAlgebra Y] : CKLAlgebra (Prod X Y) where
  lMul_left_comm p q r :=
    Prod.ext (CKLAlgebra.lMul_left_comm p.fst q.fst r.fst)
      (CKLAlgebra.lMul_left_comm p.snd q.snd r.snd)

instance instHilbertAlgebra {X Y : Type*} [HilbertAlgebra X] [HilbertAlgebra Y] :
    HilbertAlgebra (Prod X Y) where
  lMul_self_distrib p q r :=
    Prod.ext (HilbertAlgebra.lMul_self_distrib p.fst q.fst r.fst)
      (HilbertAlgebra.lMul_self_distrib p.snd q.snd r.snd)

end LAlgebra.Prod

/-- Semidirect product $X \rtimes_\rho Y$ of L-algebras `X` and `Y` along an L-algebra operation
$\rho : Y \to \mathrm{Hom}(X, X)$, with multiplication
$(x, u) \cdot (y, v) = (\rho_{u \cdot v}(x) \cdot \rho_{v \cdot u}(y), u \cdot v)$. -/
@[ext]
structure LAlgebra.Semidirect {X Y : Type*} [LAlgebra X] [LAlgebra Y] (ρ : Operation X Y) where
  /-- First component in `X`. -/
  fst : X
  /-- Second component in `Y`. -/
  snd : Y
  deriving DecidableEq

namespace LAlgebra.Semidirect

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y] {ρ : Operation X Y}

/-- Distinguished top element `(1, 1)` of `Semidirect ρ`. -/
instance instOne : One (Semidirect ρ) := ⟨⟨1, 1⟩⟩

/-- Order on `Semidirect ρ`: $(x, u) \le (y, v) \iff u \le v \land x \le \rho_{v \cdot u}(y)$. -/
instance instLE : LE (Semidirect ρ) :=
  ⟨fun p q ↦ p.snd ≤ q.snd ∧ p.fst ≤ ρ (lMul q.snd p.snd) q.fst⟩

private lemma semidirect_cycloid (ρ : Operation X Y) (p q r : Semidirect ρ) :
    lMul (ρ (lMul (lMul p.snd q.snd) (lMul p.snd r.snd))
        (lMul (ρ (lMul p.snd q.snd) p.fst) (ρ (lMul q.snd p.snd) q.fst)))
      (ρ (lMul (lMul p.snd r.snd) (lMul p.snd q.snd))
        (lMul (ρ (lMul p.snd r.snd) p.fst) (ρ (lMul r.snd p.snd) r.fst))) =
    lMul (ρ (lMul (lMul q.snd p.snd) (lMul q.snd r.snd))
        (lMul (ρ (lMul q.snd p.snd) q.fst) (ρ (lMul p.snd q.snd) p.fst)))
      (ρ (lMul (lMul q.snd r.snd) (lMul q.snd p.snd))
        (lMul (ρ (lMul q.snd r.snd) q.fst) (ρ (lMul r.snd q.snd) r.fst))) := by
  let a := ρ (lMul (lMul p.snd q.snd) (lMul p.snd r.snd)) (ρ (lMul p.snd q.snd) p.fst)
  let b := ρ (lMul (lMul p.snd q.snd) (lMul p.snd r.snd)) (ρ (lMul q.snd p.snd) q.fst)
  let c := ρ (lMul (lMul p.snd r.snd) (lMul p.snd q.snd)) (ρ (lMul r.snd p.snd) r.fst)
  have h1 : ρ (lMul (lMul p.snd r.snd) (lMul p.snd q.snd)) (ρ (lMul p.snd r.snd) p.fst) = a :=
    ρ.apply_lMul_apply (lMul p.snd r.snd) (lMul p.snd q.snd) p.fst
  have h2 : ρ (lMul (lMul q.snd p.snd) (lMul q.snd r.snd)) (ρ (lMul q.snd p.snd) q.fst) = b := by
    rw [cycloid q.snd p.snd r.snd]
  have h3 : ρ (lMul (lMul q.snd p.snd) (lMul q.snd r.snd)) (ρ (lMul p.snd q.snd) p.fst) = a := by
    rw [cycloid q.snd p.snd r.snd]
  have h4 : ρ (lMul (lMul q.snd r.snd) (lMul q.snd p.snd)) (ρ (lMul q.snd r.snd) q.fst) = b := by
    rw [ρ.apply_lMul_apply (lMul q.snd r.snd) (lMul q.snd p.snd) q.fst, cycloid q.snd p.snd r.snd]
  have h5 : ρ (lMul (lMul q.snd r.snd) (lMul q.snd p.snd)) (ρ (lMul r.snd q.snd) r.fst) = c := by
    calc ρ (lMul (lMul q.snd r.snd) (lMul q.snd p.snd)) (ρ (lMul r.snd q.snd) r.fst)
      _ = ρ (lMul (lMul r.snd q.snd) (lMul r.snd p.snd)) (ρ (lMul r.snd q.snd) r.fst) := by
          rw [cycloid q.snd r.snd p.snd]
      _ = ρ (lMul (lMul r.snd p.snd) (lMul r.snd q.snd)) (ρ (lMul r.snd p.snd) r.fst) :=
          ρ.apply_lMul_apply (lMul r.snd q.snd) (lMul r.snd p.snd) r.fst
      _ = c := by rw [cycloid r.snd p.snd q.snd]
  simp only [Operation.apply_lMul]
  change lMul (lMul a b) (lMul _ c) = lMul (lMul _ _) (lMul _ _)
  rw [h1, h2, h3, h4, h5]
  exact cycloid a b c

/-- L-algebra structure on the semidirect product `Semidirect ρ`. -/
instance instLAlgebra : LAlgebra (Semidirect ρ) where
  lMul p q := ⟨lMul (ρ (lMul p.snd q.snd) p.fst) (ρ (lMul q.snd p.snd) q.fst), lMul p.snd q.snd⟩
  one_lMul p := by
    apply Semidirect.ext <;> dsimp only
    · change lMul (ρ (lMul 1 p.snd) 1) (ρ (lMul p.snd 1) p.fst) = p.fst
      rw [Operation.apply_self_one, lMul_one, Operation.apply_one, one_lMul]
    · exact one_lMul p.snd
  lMul_one p := by
    apply Semidirect.ext <;> dsimp only
    · change lMul (ρ (lMul p.snd 1) p.fst) (ρ (lMul 1 p.snd) 1) = 1
      rw [Operation.apply_self_one, lMul_one]
    · exact lMul_one p.snd
  lMul_self p := by
    apply Semidirect.ext <;> dsimp only
    · change lMul (ρ (lMul p.snd p.snd) p.fst) (ρ (lMul p.snd p.snd) p.fst) = 1
      rw [lMul_self]
    · exact lMul_self p.snd
  cycloid p q r := by
    apply Semidirect.ext <;> dsimp only
    · exact semidirect_cycloid ρ p q r
    · exact cycloid p.snd q.snd r.snd
  lMul_antisymm {p q} h1 h2 := by
    have hsnd : p.snd = q.snd := lMul_antisymm (congrArg snd h1) (congrArg snd h2)
    have h1' := congrArg fst h1
    have h2' := congrArg fst h2
    dsimp only at h1' h2'
    rw [hsnd, lMul_self, Operation.apply_one, Operation.apply_one] at h1' h2'
    exact Semidirect.ext (lMul_antisymm h1' h2') hsnd
  le_iff_lMul_eq_one p q := by
    constructor
    · rintro ⟨hsnd, hfst⟩
      have hsnd1 : lMul p.snd q.snd = 1 := (le_iff_lMul_eq_one p.snd q.snd).1 hsnd
      have hfst1 : lMul p.fst (ρ (lMul q.snd p.snd) q.fst) = 1 :=
        (le_iff_lMul_eq_one _ _).1 hfst
      apply Semidirect.ext <;> dsimp only
      · rw [hsnd1, Operation.apply_one, hfst1]; rfl
      · exact hsnd1
    · intro h
      have hsnd1 : lMul p.snd q.snd = 1 := congrArg snd h
      have hfst1 : lMul (ρ (lMul p.snd q.snd) p.fst) (ρ (lMul q.snd p.snd) q.fst) = 1 :=
        congrArg fst h
      rw [hsnd1, Operation.apply_one] at hfst1
      exact ⟨(le_iff_lMul_eq_one _ _).2 hsnd1, (le_iff_lMul_eq_one _ _).2 hfst1⟩

@[simp, grind =]
lemma fst_one : (1 : Semidirect ρ).fst = 1 := by rfl

@[simp, grind =]
lemma snd_one : (1 : Semidirect ρ).snd = 1 := by rfl

@[simp]
lemma mk_one : (⟨1, 1⟩ : Semidirect ρ) = 1 := by rfl

@[simp, grind =]
lemma fst_lMul (p q : Semidirect ρ) :
    (lMul p q).fst = lMul (ρ (lMul p.snd q.snd) p.fst) (ρ (lMul q.snd p.snd) q.fst) := by rfl

@[simp, grind =]
lemma snd_lMul (p q : Semidirect ρ) : (lMul p q).snd = lMul p.snd q.snd := by rfl

@[simp]
lemma mk_lMul (x y : X) (u v : Y) :
    lMul (⟨x, u⟩ : Semidirect ρ) ⟨y, v⟩ =
      ⟨lMul (ρ (lMul u v) x) (ρ (lMul v u) y), lMul u v⟩ := by rfl

@[simp]
lemma le_iff (p q : Semidirect ρ) :
    p ≤ q ↔ p.snd ≤ q.snd ∧ p.fst ≤ ρ (lMul q.snd p.snd) q.fst := by rfl

variable (ρ) in
/-- Canonical left inclusion $x \mapsto (x, 1)$ from `X` into `Semidirect ρ`. -/
def inlHom : Hom X (Semidirect ρ) where
  toFun x := ⟨x, 1⟩
  map_lMul' x y := by
    apply Semidirect.ext <;> simp

lemma inlHom_def : ⇑(inlHom ρ) = fun x ↦ (⟨x, 1⟩ : Semidirect ρ) := by rfl

@[simp, grind =]
lemma inlHom_apply (x : X) : inlHom ρ x = ⟨x, 1⟩ := by rfl

lemma inlHom_injective : Function.Injective (inlHom ρ) :=
  fun _ _ h ↦ congrArg fst h

variable (ρ) in
/-- Canonical right inclusion $u \mapsto (1, u)$ from `Y` into `Semidirect ρ`. -/
def inrHom : Hom Y (Semidirect ρ) where
  toFun u := ⟨1, u⟩
  map_lMul' u v := by
    apply Semidirect.ext <;> simp

lemma inrHom_def : ⇑(inrHom ρ) = fun u ↦ (⟨1, u⟩ : Semidirect ρ) := by rfl

@[simp, grind =]
lemma inrHom_apply (u : Y) : inrHom ρ u = ⟨1, u⟩ := by rfl

lemma inrHom_injective : Function.Injective (inrHom ρ) :=
  fun _ _ h ↦ congrArg snd h

variable (ρ) in
/-- Canonical projection $(x, u) \mapsto u$ from `Semidirect ρ` onto `Y`. -/
def sndHom : Hom (Semidirect ρ) Y where
  toFun p := p.snd
  map_lMul' _ _ := rfl

lemma sndHom_def : ⇑(sndHom ρ) = snd := by rfl

@[simp, grind =]
lemma sndHom_apply (p : Semidirect ρ) : sndHom ρ p = p.snd := by rfl

@[simp]
lemma sndHom_comp_inrHom : (sndHom ρ).comp (inrHom ρ) = Hom.id Y := by
  ext u; simp

lemma sndHom_inrHom (u : Y) : sndHom ρ (inrHom ρ u) = u := by rfl

variable (X Y) in
/-- For the trivial operation, `Semidirect (Operation.triv X Y)` is isomorphic as an L-algebra to
the direct product `LAlgebra.Prod X Y`. -/
def equivProd : Equiv (Semidirect (Operation.triv X Y)) (Prod X Y) where
  toFun p := ⟨p.fst, p.snd⟩
  invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_lMul' p q := by
    apply Prod.ext <;> simp [fst_lMul, snd_lMul]

lemma equivProd_def (p : Semidirect (Operation.triv X Y)) :
    equivProd X Y p = ⟨p.fst, p.snd⟩ := by rfl

@[simp, grind =]
lemma equivProd_apply (p : Semidirect (Operation.triv X Y)) :
    equivProd X Y p = ⟨p.fst, p.snd⟩ := by rfl

@[simp, grind =]
lemma equivProd_symm_apply (p : Prod X Y) :
    (equivProd X Y).symm p = ⟨p.fst, p.snd⟩ := by
  rw [Equiv.symm_def]
  rfl

end LAlgebra.Semidirect

end DirectAndSemidirectProducts

section KLSemidirect

/-- Rump's characterization of KL semidirect products: `Semidirect ρ` is a KL-algebra if and only
if both `X` and `Y` are KL-algebras and $x \le \rho_u(x)$ for all $x \in X$ and $u \in Y$. -/
theorem LAlgebra.Semidirect.isKL_iff {X Y : Type*} [LAlgebra X] [LAlgebra Y]
    (ρ : LAlgebra.Operation X Y) :
    (∀ p q : Semidirect ρ, lMul p (lMul q p) = 1) ↔
      (∀ x y : X, lMul x (lMul y x) = 1) ∧
      (∀ u v : Y, lMul u (lMul v u) = 1) ∧
      (∀ x : X, ∀ u : Y, x ≤ ρ u x) := by
  constructor
  · intro hKL
    refine ⟨fun x y ↦ ?_, fun u v ↦ ?_, fun x u ↦ ?_⟩
    · have h := hKL (Semidirect.inlHom ρ x) (Semidirect.inlHom ρ y)
      rw [← (Semidirect.inlHom ρ).map_lMul, ← (Semidirect.inlHom ρ).map_lMul] at h
      exact Semidirect.inlHom_injective (h.trans (Semidirect.inlHom ρ).map_one.symm)
    · have h := hKL (Semidirect.inrHom ρ u) (Semidirect.inrHom ρ v)
      rw [← (Semidirect.inrHom ρ).map_lMul, ← (Semidirect.inrHom ρ).map_lMul] at h
      exact Semidirect.inrHom_injective (h.trans (Semidirect.inrHom ρ).map_one.symm)
    · have h := hKL ⟨x, 1⟩ ⟨1, u⟩
      have hfst := congrArg Semidirect.fst h
      simp only [Semidirect.mk_lMul, lMul_one, one_lMul, Operation.apply_self_one,
        Operation.apply_one, Semidirect.fst_one] at hfst
      exact (le_iff_lMul_eq_one x (ρ u x)).2 hfst
  · rintro ⟨hX, hY, hρ⟩ ⟨x, u⟩ ⟨y, v⟩
    rw [← le_iff_lMul_eq_one, Semidirect.le_iff]
    refine ⟨(le_iff_lMul_eq_one _ _).2 (hY u v), ?_⟩
    simp only [Semidirect.snd_lMul, Semidirect.fst_lMul, Operation.apply_lMul]
    have hx1 : x ≤ ρ (lMul u v) x := hρ x (lMul u v)
    have hx2 : ρ (lMul u v) x ≤ ρ (lMul (lMul v u) u) (ρ (lMul u v) x) :=
      hρ (ρ (lMul u v) x) (lMul (lMul v u) u)
    have hx3 : ρ (lMul (lMul v u) u) (ρ (lMul u v) x) ≤
        lMul (ρ (lMul (lMul v u) u) (ρ (lMul v u) y))
          (ρ (lMul (lMul v u) u) (ρ (lMul u v) x)) :=
      (le_iff_lMul_eq_one _ _).2 (hX _ _)
    exact LAlgebra.le_trans hx1 (LAlgebra.le_trans hx2 hx3)

/-- A *KL-operation* of a KL-algebra `Y` on a KL-algebra `X` is an L-algebra operation satisfying
$x \le \rho_u(x)$ for all $u \in Y$ and $x \in X$. -/
structure KLAlgebra.Operation (X Y : Type*) [KLAlgebra X] [KLAlgebra Y]
    extends LAlgebra.Operation X Y where
  /-- Extensivity axiom: $x \le \rho_u(x)$ for all $u \in Y$ and $x \in X$. -/
  le_apply' (u : Y) (x : X) : x ≤ toFun u x

namespace KLAlgebra.Operation

variable {X Y Z : Type*} [KLAlgebra X] [KLAlgebra Y] [KLAlgebra Z]

/-- `FunLike` instance for KL-operations. -/
instance instFunLike : FunLike (Operation X Y) Y (Hom X X) where
  coe ρ := ρ.toFun
  coe_injective ρ₁ ρ₂ h := by
    cases ρ₁; cases ρ₂
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for `KLAlgebra.Operation`. -/
@[ext]
theorem ext {ρ₁ ρ₂ : Operation X Y} (h : ∀ u : Y, ρ₁ u = ρ₂ u) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

theorem ext_apply {ρ₁ ρ₂ : Operation X Y} (h : ∀ u : Y, ∀ x : X, ρ₁ u x = ρ₂ u x) : ρ₁ = ρ₂ :=
  ext fun u ↦ Hom.ext (h u)

@[simp]
lemma toOperation_apply (ρ : Operation X Y) (u : Y) : ρ.toOperation u = ρ u := by rfl

/-- In a KL-operation, $x \le \rho_u(x)$ for all $u \in Y$ and $x \in X$. -/
@[simp]
lemma le_apply (ρ : Operation X Y) (u : Y) (x : X) : x ≤ ρ u x :=
  ρ.le_apply' u x

@[simp, grind =]
lemma apply_one (ρ : Operation X Y) (x : X) : ρ 1 x = x :=
  ρ.toOperation.apply_one x

lemma apply_lMul_apply (ρ : Operation X Y) (u v : Y) (x : X) :
    ρ (lMul u v) (ρ u x) = ρ (lMul v u) (ρ v x) :=
  ρ.toOperation.apply_lMul_apply u v x

lemma apply_lMul (ρ : Operation X Y) (u : Y) (x y : X) :
    ρ u (lMul x y) = lMul (ρ u x) (ρ u y) :=
  ρ.toOperation.apply_lMul u x y

lemma apply_self_one (ρ : Operation X Y) (u : Y) : ρ u 1 = 1 :=
  ρ.toOperation.apply_self_one u

/-- Upward persistence of fixed points: if $u \le v$ and $\rho_u(x) = x$, then $\rho_v(x) = x$. -/
lemma apply_eq_of_le (ρ : Operation X Y) {u v : Y} {x : X}
    (huv : u ≤ v) (hx : ρ u x = x) : ρ v x = x := by
  have huv1 : lMul u v = 1 := (le_iff_lMul_eq_one u v).1 huv
  have hle1 : x ≤ ρ v x := ρ.le_apply v x
  have hle2 : ρ v x ≤ ρ (lMul v u) (ρ v x) := ρ.le_apply (lMul v u) (ρ v x)
  rw [ρ.apply_lMul_apply v u x, huv1, ρ.apply_one, hx] at hle2
  exact LAlgebra.le_antisymm hle2 hle1

variable (X Y) in
/-- Trivial KL-operation sending every $u \in Y$ to $\mathrm{id}_X$. -/
def triv : Operation X Y where
  toOperation := LAlgebra.Operation.triv X Y
  le_apply' u x := by
    change x ≤ (LAlgebra.Operation.triv X Y) u x
    rw [LAlgebra.Operation.triv_apply]
    exact LAlgebra.le_refl x

@[simp, grind =]
lemma triv_apply (u : Y) (x : X) : triv X Y u x = x := by
  change (LAlgebra.Operation.triv X Y) u x = x
  exact LAlgebra.Operation.triv_apply u x

/-- Pullback of a KL-operation along a homomorphism `f : Hom Y Z`. -/
def compHom (ρ : Operation X Z) (f : Hom Y Z) : Operation X Y where
  toOperation := ρ.toOperation.compHom f
  le_apply' u x := ρ.le_apply (f u) x

@[simp, grind =]
lemma compHom_apply (ρ : Operation X Z) (f : Hom Y Z) (u : Y) (x : X) :
    (ρ.compHom f) u x = ρ (f u) x := by rfl

end KLAlgebra.Operation

namespace KLAlgebra.Semidirect

/-- KL-algebra structure on `LAlgebra.Semidirect ρ.toOperation` for a KL-operation `ρ`. -/
instance instKLAlgebra {X Y : Type*} [KLAlgebra X] [KLAlgebra Y]
    (ρ : KLAlgebra.Operation X Y) : KLAlgebra (LAlgebra.Semidirect ρ.toOperation) where
  lMul_lMul_self :=
    (LAlgebra.Semidirect.isKL_iff ρ.toOperation).2
      ⟨KLAlgebra.lMul_lMul_self, KLAlgebra.lMul_lMul_self, fun x u ↦ ρ.le_apply u x⟩

end KLAlgebra.Semidirect

end KLSemidirect

section CKLSemidirect

/-- A *CKL-operation* of a CKL-algebra `Y` on a CKL-algebra `X` is a KL-operation satisfying
commutativity $\rho_u(\rho_v(x)) = \rho_v(\rho_u(x))$ and
$\rho_u(x \cdot y) = x \cdot \rho_u(y)$. -/
structure CKLAlgebra.Operation (X Y : Type*) [CKLAlgebra X] [CKLAlgebra Y]
    extends toKLOperation : KLAlgebra.Operation X Y where
  /-- Commutativity of action maps: $\rho_u(\rho_v(x)) = \rho_v(\rho_u(x))$. -/
  comm_apply' (u v : Y) (x : X) : toFun u (toFun v x) = toFun v (toFun u x)
  /-- Right-factor compatibility: $\rho_u(x \cdot y) = x \cdot \rho_u(y)$. -/
  apply_lMul' (u : Y) (x y : X) : toFun u (lMul x y) = lMul x (toFun u y)

namespace CKLAlgebra.Operation

variable {X Y Z : Type*} [CKLAlgebra X] [CKLAlgebra Y] [CKLAlgebra Z]

/-- Underlying `LAlgebra.Operation` of a `CKLAlgebra.Operation`. -/
abbrev toLAlgebraOperation (ρ : Operation X Y) : LAlgebra.Operation X Y :=
  ρ.toOperation

/-- `FunLike` instance for CKL-operations. -/
instance instFunLike : FunLike (Operation X Y) Y (Hom X X) where
  coe ρ := ρ.toFun
  coe_injective ρ₁ ρ₂ h := by
    cases ρ₁; cases ρ₂
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for `CKLAlgebra.Operation`. -/
@[ext]
theorem ext {ρ₁ ρ₂ : Operation X Y} (h : ∀ u : Y, ρ₁ u = ρ₂ u) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

theorem ext_apply {ρ₁ ρ₂ : Operation X Y} (h : ∀ u : Y, ∀ x : X, ρ₁ u x = ρ₂ u x) : ρ₁ = ρ₂ :=
  ext fun u ↦ Hom.ext (h u)

@[simp]
lemma toKLOperation_apply (ρ : Operation X Y) (u : Y) : ρ.toKLOperation u = ρ u := by rfl

lemma toLAlgebraOperation_apply (ρ : Operation X Y) (u : Y) :
    ρ.toLAlgebraOperation u = ρ u := by rfl

/-- Commutativity of action maps: $\rho_u(\rho_v(x)) = \rho_v(\rho_u(x))$. -/
lemma comm_apply (ρ : Operation X Y) (u v : Y) (x : X) :
    ρ u (ρ v x) = ρ v (ρ u x) :=
  ρ.comm_apply' u v x

/-- Right-factor compatibility: $\rho_u(x \cdot y) = x \cdot \rho_u(y)$. -/
lemma apply_lMul (ρ : Operation X Y) (u : Y) (x y : X) :
    ρ u (lMul x y) = lMul x (ρ u y) :=
  ρ.apply_lMul' u x y

/-- Diagonal compatibility $\rho_u(x) \cdot \rho_u(y) = x \cdot \rho_u(y)$. -/
lemma lMul_apply_left (ρ : Operation X Y) (u : Y) (x y : X) :
    lMul (ρ u x) (ρ u y) = lMul x (ρ u y) := by
  rw [← (ρ u).map_lMul, ρ.apply_lMul]

@[simp]
lemma le_apply (ρ : Operation X Y) (u : Y) (x : X) : x ≤ ρ u x :=
  ρ.toKLOperation.le_apply u x

@[simp, grind =]
lemma apply_one (ρ : Operation X Y) (x : X) : ρ 1 x = x :=
  ρ.toKLOperation.apply_one x

lemma apply_lMul_apply (ρ : Operation X Y) (u v : Y) (x : X) :
    ρ (lMul u v) (ρ u x) = ρ (lMul v u) (ρ v x) :=
  ρ.toKLOperation.apply_lMul_apply u v x

lemma apply_self_one (ρ : Operation X Y) (u : Y) : ρ u 1 = 1 :=
  ρ.toKLOperation.apply_self_one u

lemma apply_eq_of_le (ρ : Operation X Y) {u v : Y} {x : X}
    (huv : u ≤ v) (hx : ρ u x = x) : ρ v x = x :=
  ρ.toKLOperation.apply_eq_of_le huv hx

/-- Every CKL-operation satisfies idempotence $\rho_u(\rho_u(x)) = \rho_u(x)$, derived
automatically from `apply_lMul` and `le_apply`. -/
@[simp, grind =]
lemma apply_apply (ρ : Operation X Y) (u : Y) (x : X) : ρ u (ρ u x) = ρ u x := by
  have h1 : ρ u x ≤ ρ u (ρ u x) := ρ.le_apply u (ρ u x)
  have h2 : lMul (ρ u (ρ u x)) (ρ u x) = 1 := by
    calc lMul (ρ u (ρ u x)) (ρ u x)
      _ = ρ u (lMul (ρ u x) x) := ((ρ u).map_lMul (ρ u x) x).symm
      _ = lMul (ρ u x) (ρ u x) := ρ.apply_lMul u (ρ u x) x
      _ = 1 := lMul_self (ρ u x)
  exact LAlgebra.le_antisymm ((le_iff_lMul_eq_one _ _).2 h2) h1

variable (X Y) in
/-- Trivial CKL-operation sending every $u \in Y$ to $\mathrm{id}_X$. -/
def triv : Operation X Y where
  toKLOperation := KLAlgebra.Operation.triv X Y
  comm_apply' _ _ _ := rfl
  apply_lMul' u x y := by
    change (KLAlgebra.Operation.triv X Y) u (lMul x y) =
      lMul x ((KLAlgebra.Operation.triv X Y) u y)
    rw [KLAlgebra.Operation.triv_apply, KLAlgebra.Operation.triv_apply]

@[simp, grind =]
lemma triv_apply (u : Y) (x : X) : triv X Y u x = x := by
  change (KLAlgebra.Operation.triv X Y) u x = x
  exact KLAlgebra.Operation.triv_apply u x

/-- Pullback of a CKL-operation along a homomorphism `f : Hom Y Z`. -/
def compHom (ρ : Operation X Z) (f : Hom Y Z) : Operation X Y where
  toKLOperation := ρ.toKLOperation.compHom f
  comm_apply' u v x := ρ.comm_apply (f u) (f v) x
  apply_lMul' u x y := ρ.apply_lMul (f u) x y

@[simp, grind =]
lemma compHom_apply (ρ : Operation X Z) (f : Hom Y Z) (u : Y) (x : X) :
    (ρ.compHom f) u x = ρ (f u) x := by rfl

end CKLAlgebra.Operation

namespace CKLAlgebra

variable {X Y : Type*} [CKLAlgebra X] [CKLAlgebra Y]

private lemma sym_lMul_fst_eq (ρ : Operation X Y) {x y : X} {u v : Y} (hy : ρ v y = y) :
    lMul (ρ (lMul u v) x) (ρ (lMul v u) y) = lMul x (ρ (lMul v u) y) := by
  calc lMul (ρ (lMul u v) x) (ρ (lMul v u) y)
    _ = lMul (ρ (lMul u v) x) (ρ (lMul v u) (ρ v y)) := by rw [hy]
    _ = lMul (ρ (lMul u v) x) (ρ (lMul u v) (ρ u y)) := by rw [ρ.apply_lMul_apply v u y]
    _ = lMul x (ρ (lMul u v) (ρ u y)) := ρ.lMul_apply_left (lMul u v) x (ρ u y)
    _ = lMul x (ρ (lMul v u) (ρ v y)) := by rw [ρ.apply_lMul_apply u v y]
    _ = lMul x (ρ (lMul v u) y) := by rw [hy]

/-- Symmetric subalgebra $\{ (x, u) \in X \rtimes_\rho Y \mid \rho_u(x) = x \}$ for a
CKL-operation `ρ`. -/
def symSubalgebra (ρ : Operation X Y) :
    LAlgebra.Subalgebra (Semidirect ρ.toLAlgebraOperation) where
  carrier := {p | ρ p.snd p.fst = p.fst}
  one_mem' := ρ.apply_one 1
  lMul_mem' {p q} _ hq := by
    change ρ (lMul p.snd q.snd)
      (lMul (ρ (lMul p.snd q.snd) p.fst) (ρ (lMul q.snd p.snd) q.fst)) =
      lMul (ρ (lMul p.snd q.snd) p.fst) (ρ (lMul q.snd p.snd) q.fst)
    rw [sym_lMul_fst_eq ρ hq, ρ.apply_lMul]
    congr 1
    calc ρ (lMul p.snd q.snd) (ρ (lMul q.snd p.snd) q.fst)
      _ = ρ (lMul p.snd q.snd) (ρ (lMul q.snd p.snd) (ρ q.snd q.fst)) := by rw [hq]
      _ = ρ (lMul p.snd q.snd) (ρ (lMul p.snd q.snd) (ρ p.snd q.fst)) := by
          rw [ρ.apply_lMul_apply q.snd p.snd q.fst]
      _ = ρ (lMul p.snd q.snd) (ρ p.snd q.fst) := ρ.apply_apply _ _
      _ = ρ (lMul q.snd p.snd) (ρ q.snd q.fst) := ρ.apply_lMul_apply p.snd q.snd q.fst
      _ = ρ (lMul q.snd p.snd) q.fst := by rw [hq]

@[simp]
lemma mem_symSubalgebra (ρ : Operation X Y) (p : Semidirect ρ.toLAlgebraOperation) :
    p ∈ symSubalgebra ρ ↔ ρ p.snd p.fst = p.fst := by rfl

/-- Symmetric semidirect product of CKL-algebras `X` and `Y` along a CKL-operation `ρ`,
realized as `{p : Semidirect ρ.toLAlgebraOperation // ρ p.snd p.fst = p.fst}`. -/
abbrev SymSemidirect (ρ : Operation X Y) : Type _ :=
  ↥(symSubalgebra ρ)

namespace SymSemidirect

lemma prop_eq (ρ : Operation X Y) (p : SymSemidirect ρ) : ρ p.1.snd p.1.fst = p.1.fst :=
  p.2

/-- Simplified multiplication law on `SymSemidirect ρ`:
`((x, u) · (y, v)).1 = (x · ρ_{v · u}(y), u · v)`. -/
lemma lMul_val (ρ : Operation X Y) (p q : SymSemidirect ρ) :
    ((lMul p q : SymSemidirect ρ) : Semidirect ρ.toLAlgebraOperation) =
      ⟨lMul p.1.fst (ρ (lMul q.1.snd p.1.snd) q.1.fst), lMul p.1.snd q.1.snd⟩ := by
  apply Semidirect.ext
  · dsimp only [Subalgebra.coe_lMul, Semidirect.fst_lMul, Semidirect.snd_lMul]
    exact sym_lMul_fst_eq ρ q.2
  · rfl

private lemma sym_lMul_left_comm (ρ : Operation X Y) (p q r : SymSemidirect ρ) :
    lMul p (lMul q r) = lMul q (lMul p r) := by
  apply Subtype.ext
  rw [lMul_val ρ p (lMul q r), lMul_val ρ q r, lMul_val ρ q (lMul p r), lMul_val ρ p r]
  apply Semidirect.ext <;> dsimp only
  · rw [ρ.apply_lMul, ρ.apply_lMul, CKLAlgebra.lMul_left_comm p.1.fst q.1.fst]
    congr 2
    calc ρ (lMul (lMul q.1.snd r.1.snd) p.1.snd) (ρ (lMul r.1.snd q.1.snd) r.1.fst)
      _ = ρ (lMul (lMul q.1.snd r.1.snd) p.1.snd)
            (ρ (lMul r.1.snd q.1.snd) (ρ r.1.snd r.1.fst)) := by rw [r.2]
      _ = ρ (lMul (lMul q.1.snd r.1.snd) p.1.snd)
            (ρ (lMul q.1.snd r.1.snd) (ρ q.1.snd r.1.fst)) := by
          rw [ρ.apply_lMul_apply r.1.snd q.1.snd r.1.fst]
      _ = ρ (lMul p.1.snd (lMul q.1.snd r.1.snd)) (ρ p.1.snd (ρ q.1.snd r.1.fst)) :=
          ρ.apply_lMul_apply (lMul q.1.snd r.1.snd) p.1.snd (ρ q.1.snd r.1.fst)
      _ = ρ (lMul q.1.snd (lMul p.1.snd r.1.snd)) (ρ q.1.snd (ρ p.1.snd r.1.fst)) := by
          rw [CKLAlgebra.lMul_left_comm p.1.snd q.1.snd r.1.snd, ρ.comm_apply p.1.snd]
      _ = ρ (lMul (lMul p.1.snd r.1.snd) q.1.snd)
            (ρ (lMul p.1.snd r.1.snd) (ρ p.1.snd r.1.fst)) :=
          ρ.apply_lMul_apply q.1.snd (lMul p.1.snd r.1.snd) (ρ p.1.snd r.1.fst)
      _ = ρ (lMul (lMul p.1.snd r.1.snd) q.1.snd)
            (ρ (lMul r.1.snd p.1.snd) (ρ r.1.snd r.1.fst)) := by
          rw [ρ.apply_lMul_apply p.1.snd r.1.snd r.1.fst]
      _ = ρ (lMul (lMul p.1.snd r.1.snd) q.1.snd) (ρ (lMul r.1.snd p.1.snd) r.1.fst) := by
          rw [r.2]
  · exact CKLAlgebra.lMul_left_comm p.1.snd q.1.snd r.1.snd

/-- CKL-algebra structure on the symmetric semidirect product `SymSemidirect ρ`. -/
instance instCKLAlgebra (ρ : Operation X Y) : CKLAlgebra (SymSemidirect ρ) where
  toLAlgebra := (symSubalgebra ρ).instLAlgebra
  lMul_lMul_self x y := by
    rw [sym_lMul_left_comm, lMul_self, lMul_one]
  lMul_left_comm p q r := by exact sym_lMul_left_comm ρ p q r

/-- Subtype inclusion homomorphism from `SymSemidirect ρ` to
`Semidirect ρ.toLAlgebraOperation`. -/
def valHom (ρ : Operation X Y) : Hom (SymSemidirect ρ) (Semidirect ρ.toLAlgebraOperation) :=
  (symSubalgebra ρ).subtypeHom

lemma valHom_def (ρ : Operation X Y) : ⇑(valHom ρ) = Subtype.val :=
  (symSubalgebra ρ).subtypeHom_def

@[simp, grind =]
lemma valHom_apply (ρ : Operation X Y) (p : SymSemidirect ρ) : valHom ρ p = p.1 :=
  (symSubalgebra ρ).subtypeHom_apply p

lemma valHom_injective (ρ : Operation X Y) : Function.Injective (valHom ρ) :=
  (symSubalgebra ρ).subtypeHom_injective

/-- Canonical left inclusion $x \mapsto (x, 1)$ from `X` into `SymSemidirect ρ`. -/
def inlHom (ρ : Operation X Y) : Hom X (SymSemidirect ρ) where
  toFun x := ⟨⟨x, 1⟩, ρ.apply_one x⟩
  map_lMul' x y := by
    apply Subtype.ext
    have h := (Semidirect.inlHom ρ.toLAlgebraOperation).map_lMul x y
    simpa only [Subalgebra.coe_lMul, Semidirect.inlHom_apply] using h

lemma inlHom_def (ρ : Operation X Y) (x : X) :
    (inlHom ρ x : Semidirect ρ.toLAlgebraOperation) = ⟨x, 1⟩ := by rfl

@[simp, grind =]
lemma val_inlHom (ρ : Operation X Y) (x : X) :
    (inlHom ρ x : Semidirect ρ.toLAlgebraOperation) = ⟨x, 1⟩ := by rfl

lemma inlHom_injective (ρ : Operation X Y) : Function.Injective (inlHom ρ) :=
  fun _ _ h ↦ congrArg (fun p : SymSemidirect ρ ↦ p.1.fst) h

/-- Canonical right inclusion $u \mapsto (1, u)$ from `Y` into `SymSemidirect ρ`. -/
def inrHom (ρ : Operation X Y) : Hom Y (SymSemidirect ρ) where
  toFun u := ⟨⟨1, u⟩, ρ.apply_self_one u⟩
  map_lMul' u v := by
    apply Subtype.ext
    have h := (Semidirect.inrHom ρ.toLAlgebraOperation).map_lMul u v
    simpa only [Subalgebra.coe_lMul, Semidirect.inrHom_apply] using h

lemma inrHom_def (ρ : Operation X Y) (u : Y) :
    (inrHom ρ u : Semidirect ρ.toLAlgebraOperation) = ⟨1, u⟩ := by rfl

@[simp, grind =]
lemma val_inrHom (ρ : Operation X Y) (u : Y) :
    (inrHom ρ u : Semidirect ρ.toLAlgebraOperation) = ⟨1, u⟩ := by rfl

lemma inrHom_injective (ρ : Operation X Y) : Function.Injective (inrHom ρ) :=
  fun _ _ h ↦ congrArg (fun p : SymSemidirect ρ ↦ p.1.snd) h

end SymSemidirect

end CKLAlgebra

end CKLSemidirect

section HilbertSemidirect

/-- A *Hilbert operation* of a Hilbert algebra `Y` on a Hilbert algebra `X` is a CKL-operation
satisfying idempotence $\rho_u(\rho_u(x)) = \rho_u(x)$ explicitly. -/
structure HilbertAlgebra.Operation (X Y : Type*) [HilbertAlgebra X] [HilbertAlgebra Y]
    extends toCKLOperation : CKLAlgebra.Operation X Y where
  /-- Idempotence of action maps: $\rho_u(\rho_u(x)) = \rho_u(x)$. -/
  apply_apply' (u : Y) (x : X) : toFun u (toFun u x) = toFun u x

namespace HilbertAlgebra.Operation

variable {X Y Z : Type*} [HilbertAlgebra X] [HilbertAlgebra Y] [HilbertAlgebra Z]

/-- Underlying `LAlgebra.Operation` of a `HilbertAlgebra.Operation`. -/
abbrev toLAlgebraOperation (ρ : Operation X Y) : LAlgebra.Operation X Y :=
  ρ.toOperation

/-- Construct a `HilbertAlgebra.Operation` from any `CKLAlgebra.Operation` between Hilbert
algebras, deriving `apply_apply'` automatically. -/
def ofCKLOperation (ρ : CKLAlgebra.Operation X Y) : Operation X Y where
  toCKLOperation := ρ
  apply_apply' u x := ρ.apply_apply u x

/-- `FunLike` instance for Hilbert operations. -/
instance instFunLike : FunLike (Operation X Y) Y (Hom X X) where
  coe ρ := ρ.toFun
  coe_injective ρ₁ ρ₂ h := by
    cases ρ₁; cases ρ₂
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for `HilbertAlgebra.Operation`. -/
@[ext]
theorem ext {ρ₁ ρ₂ : Operation X Y} (h : ∀ u : Y, ρ₁ u = ρ₂ u) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

theorem ext_apply {ρ₁ ρ₂ : Operation X Y} (h : ∀ u : Y, ∀ x : X, ρ₁ u x = ρ₂ u x) : ρ₁ = ρ₂ :=
  ext fun u ↦ Hom.ext (h u)

@[simp]
lemma toCKLOperation_apply (ρ : Operation X Y) (u : Y) : ρ.toCKLOperation u = ρ u := by rfl

lemma toLAlgebraOperation_apply (ρ : Operation X Y) (u : Y) :
    ρ.toLAlgebraOperation u = ρ u := by rfl

@[simp, grind =]
lemma apply_apply (ρ : Operation X Y) (u : Y) (x : X) : ρ u (ρ u x) = ρ u x :=
  ρ.apply_apply' u x

lemma comm_apply (ρ : Operation X Y) (u v : Y) (x : X) : ρ u (ρ v x) = ρ v (ρ u x) :=
  ρ.toCKLOperation.comm_apply u v x

lemma apply_lMul (ρ : Operation X Y) (u : Y) (x y : X) :
    ρ u (lMul x y) = lMul x (ρ u y) :=
  ρ.toCKLOperation.apply_lMul u x y

@[simp]
lemma le_apply (ρ : Operation X Y) (u : Y) (x : X) : x ≤ ρ u x :=
  ρ.toCKLOperation.le_apply u x

@[simp, grind =]
lemma apply_one (ρ : Operation X Y) (x : X) : ρ 1 x = x :=
  ρ.toCKLOperation.apply_one x

lemma apply_lMul_apply (ρ : Operation X Y) (u v : Y) (x : X) :
    ρ (lMul u v) (ρ u x) = ρ (lMul v u) (ρ v x) :=
  ρ.toCKLOperation.apply_lMul_apply u v x

lemma apply_self_one (ρ : Operation X Y) (u : Y) : ρ u 1 = 1 :=
  ρ.toCKLOperation.apply_self_one u

lemma apply_eq_of_le (ρ : Operation X Y) {u v : Y} {x : X}
    (huv : u ≤ v) (hx : ρ u x = x) : ρ v x = x :=
  ρ.toCKLOperation.apply_eq_of_le huv hx

variable (X Y) in
/-- Trivial Hilbert operation sending every $u \in Y$ to $\mathrm{id}_X$. -/
def triv : Operation X Y :=
  ofCKLOperation (CKLAlgebra.Operation.triv X Y)

@[simp, grind =]
lemma triv_apply (u : Y) (x : X) : triv X Y u x = x := by
  change (CKLAlgebra.Operation.triv X Y) u x = x
  exact CKLAlgebra.Operation.triv_apply u x

/-- Pullback of a Hilbert operation along a homomorphism `f : Hom Y Z`. -/
def compHom (ρ : Operation X Z) (f : Hom Y Z) : Operation X Y :=
  ofCKLOperation (ρ.toCKLOperation.compHom f)

@[simp, grind =]
lemma compHom_apply (ρ : Operation X Z) (f : Hom Y Z) (u : Y) (x : X) :
    (ρ.compHom f) u x = ρ (f u) x := by rfl

end HilbertAlgebra.Operation

namespace HilbertAlgebra

/-- Canonical self-operation of a Hilbert algebra `X` on itself, defined by
`selfOperation X u x = lMul u x`. -/
def selfOperation (X : Type*) [HilbertAlgebra X] : Operation X X where
  toFun u := ⟨fun x ↦ lMul u x, fun x y ↦ lMul_self_distrib u x y⟩
  map_one' := by ext x; rw [Hom.id_apply]; exact one_lMul x
  map_lMul_comp' u v x := cycloid u v x
  le_apply' u x := KLAlgebra.le_lMul_left x u
  comm_apply' u v x := CKLAlgebra.lMul_left_comm u v x
  apply_lMul' u x y := CKLAlgebra.lMul_left_comm u x y
  apply_apply' u x := lMul_lMul_eq u x

lemma selfOperation_def (X : Type*) [HilbertAlgebra X] (u : X) :
    ⇑(selfOperation X u) = lMul u := by rfl

@[simp, grind =]
lemma selfOperation_apply (X : Type*) [HilbertAlgebra X] (u x : X) :
    selfOperation X u x = lMul u x := by rfl

/-- Symmetric semidirect product associated to a Hilbert operation `ρ`. -/
abbrev SymSemidirect {X Y : Type*} [HilbertAlgebra X] [HilbertAlgebra Y]
    (ρ : Operation X Y) : Type _ :=
  CKLAlgebra.SymSemidirect ρ.toCKLOperation

namespace SymSemidirect

variable {X Y : Type*} [HilbertAlgebra X] [HilbertAlgebra Y]

/-- Hilbert algebra structure on `HilbertAlgebra.SymSemidirect ρ`. -/
instance instHilbertAlgebra (ρ : Operation X Y) : HilbertAlgebra (SymSemidirect ρ) where
  toCKLAlgebra := CKLAlgebra.SymSemidirect.instCKLAlgebra ρ.toCKLOperation
  lMul_self_distrib p q r := by
    apply Subtype.ext
    rw [CKLAlgebra.SymSemidirect.lMul_val ρ.toCKLOperation p (lMul q r),
      CKLAlgebra.SymSemidirect.lMul_val ρ.toCKLOperation q r,
      CKLAlgebra.SymSemidirect.lMul_val ρ.toCKLOperation (lMul p q) (lMul p r),
      CKLAlgebra.SymSemidirect.lMul_val ρ.toCKLOperation p q,
      CKLAlgebra.SymSemidirect.lMul_val ρ.toCKLOperation p r]
    simp only [Operation.toCKLOperation_apply]
    apply Semidirect.ext <;> dsimp only
    · have hq2 : ρ q.1.snd q.1.fst = q.1.fst := q.2
      have hr2 : ρ r.1.snd r.1.fst = r.1.fst := r.2
      let t := ρ (lMul p.1.snd (lMul q.1.snd r.1.snd)) (ρ p.1.snd r.1.fst)
      have ht : ρ p.1.snd t = t := by
        dsimp only [t]
        rw [ρ.comm_apply, ρ.apply_apply]
      have hlhs : ρ (lMul (lMul q.1.snd r.1.snd) p.1.snd) (ρ (lMul r.1.snd q.1.snd) r.1.fst) =
          ρ q.1.snd t := by
        calc ρ (lMul (lMul q.1.snd r.1.snd) p.1.snd) (ρ (lMul r.1.snd q.1.snd) r.1.fst)
          _ = ρ (lMul (lMul q.1.snd r.1.snd) p.1.snd)
                (ρ (lMul r.1.snd q.1.snd) (ρ r.1.snd r.1.fst)) := by rw [hr2]
          _ = ρ (lMul (lMul q.1.snd r.1.snd) p.1.snd)
                (ρ (lMul q.1.snd r.1.snd) (ρ q.1.snd r.1.fst)) := by
              rw [ρ.apply_lMul_apply r.1.snd q.1.snd r.1.fst]
          _ = ρ (lMul p.1.snd (lMul q.1.snd r.1.snd)) (ρ p.1.snd (ρ q.1.snd r.1.fst)) :=
              ρ.apply_lMul_apply (lMul q.1.snd r.1.snd) p.1.snd (ρ q.1.snd r.1.fst)
          _ = ρ q.1.snd t := by rw [ρ.comm_apply p.1.snd q.1.snd r.1.fst, ρ.comm_apply]
      have hrhs1 : ρ (lMul q.1.snd p.1.snd) q.1.fst =
          ρ (lMul p.1.snd q.1.snd) (ρ p.1.snd q.1.fst) := by
        calc ρ (lMul q.1.snd p.1.snd) q.1.fst
          _ = ρ (lMul q.1.snd p.1.snd) (ρ q.1.snd q.1.fst) := by rw [hq2]
          _ = ρ (lMul p.1.snd q.1.snd) (ρ p.1.snd q.1.fst) :=
              ρ.apply_lMul_apply q.1.snd p.1.snd q.1.fst
      have hrhs2 : ρ (lMul (lMul p.1.snd r.1.snd) (lMul p.1.snd q.1.snd))
          (ρ (lMul r.1.snd p.1.snd) r.1.fst) = ρ (lMul p.1.snd q.1.snd) t := by
        calc ρ (lMul (lMul p.1.snd r.1.snd) (lMul p.1.snd q.1.snd))
              (ρ (lMul r.1.snd p.1.snd) r.1.fst)
          _ = ρ (lMul (lMul p.1.snd r.1.snd) (lMul p.1.snd q.1.snd))
                (ρ (lMul r.1.snd p.1.snd) (ρ r.1.snd r.1.fst)) := by rw [hr2]
          _ = ρ (lMul (lMul p.1.snd r.1.snd) (lMul p.1.snd q.1.snd))
                (ρ (lMul p.1.snd r.1.snd) (ρ p.1.snd r.1.fst)) := by
              rw [ρ.apply_lMul_apply r.1.snd p.1.snd r.1.fst]
          _ = ρ (lMul (lMul p.1.snd q.1.snd) (lMul p.1.snd r.1.snd))
                (ρ (lMul p.1.snd q.1.snd) (ρ p.1.snd r.1.fst)) :=
              ρ.apply_lMul_apply (lMul p.1.snd r.1.snd) (lMul p.1.snd q.1.snd) (ρ p.1.snd r.1.fst)
          _ = ρ (lMul p.1.snd (lMul q.1.snd r.1.snd))
                (ρ (lMul p.1.snd q.1.snd) (ρ p.1.snd r.1.fst)) := by
              rw [HilbertAlgebra.lMul_self_distrib p.1.snd q.1.snd r.1.snd]
          _ = ρ (lMul p.1.snd q.1.snd) t := ρ.comm_apply _ _ _
      have hfix : ρ (lMul q.1.snd p.1.snd) (ρ q.1.snd t) = ρ q.1.snd t := by
        apply ρ.apply_eq_of_le (KLAlgebra.le_lMul_left p.1.snd q.1.snd)
        rw [ρ.comm_apply, ht]
      rw [ρ.apply_lMul, hlhs, ρ.apply_lMul, hrhs1, hrhs2]
      symm
      rw [← HilbertAlgebra.lMul_self_distrib]
      calc lMul p.1.fst (lMul (ρ (lMul p.1.snd q.1.snd) (ρ p.1.snd q.1.fst))
            (ρ (lMul p.1.snd q.1.snd) t))
        _ = lMul p.1.fst (ρ (lMul p.1.snd q.1.snd) (lMul (ρ p.1.snd q.1.fst) t)) := by
            rw [← (ρ (lMul p.1.snd q.1.snd)).map_lMul]
        _ = lMul p.1.fst (ρ (lMul p.1.snd q.1.snd) (lMul (ρ p.1.snd q.1.fst) (ρ p.1.snd t))) := by
            rw [ht]
        _ = lMul p.1.fst (ρ (lMul p.1.snd q.1.snd) (ρ p.1.snd (lMul q.1.fst t))) := by
            rw [← (ρ p.1.snd).map_lMul]
        _ = lMul p.1.fst (ρ (lMul q.1.snd p.1.snd) (ρ q.1.snd (lMul q.1.fst t))) := by
            rw [ρ.apply_lMul_apply p.1.snd q.1.snd]
        _ = lMul p.1.fst (ρ (lMul q.1.snd p.1.snd) (lMul q.1.fst (ρ q.1.snd t))) := by
            rw [ρ.apply_lMul]
        _ = lMul p.1.fst (lMul q.1.fst (ρ (lMul q.1.snd p.1.snd) (ρ q.1.snd t))) := by
            rw [ρ.apply_lMul]
        _ = lMul p.1.fst (lMul q.1.fst (ρ q.1.snd t)) := by rw [hfix]
    · exact HilbertAlgebra.lMul_self_distrib p.1.snd q.1.snd r.1.snd

end SymSemidirect

end HilbertAlgebra

end HilbertSemidirect

section ConcreteModels

namespace Bool

/-- Non-triviality of `HilbertAlgebra.selfOperation Bool`:
`false` acts differently from `true`. -/
theorem selfOperation_nontrivial :
    HilbertAlgebra.selfOperation Bool false false ≠
      HilbertAlgebra.selfOperation Bool true false := by
  decide

/-- The semidirect product `Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation` is
a genuine KL-algebra (by `instKLAlgebra`) that fails the CKL exchange law, whereas its
`SymSemidirect` subalgebra is a 3-element Hilbert algebra. -/
theorem semidirect_selfOperation_not_ckl :
    ∃ p q r : Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation,
      lMul p (lMul q r) ≠ lMul q (lMul p r) :=
  ⟨⟨true, false⟩, ⟨false, true⟩, ⟨false, false⟩, by decide⟩

/-- The element `⟨false, false⟩` does not belong to `SymSemidirect`, showing `SymSemidirect` is a
proper subalgebra of `Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation`. -/
theorem symSubalgebra_selfOperation_strict :
    (⟨false, false⟩ : Semidirect (HilbertAlgebra.selfOperation Bool).toLAlgebraOperation) ∉
      CKLAlgebra.symSubalgebra (HilbertAlgebra.selfOperation Bool).toCKLOperation := by
  rw [CKLAlgebra.mem_symSubalgebra]
  decide

end Bool

/-- Non-trivial `HilbertAlgebra.Operation` of `Bool` on `BooleanAsLAlgebra (Fin 2 → Bool)`,
fixing `true` as `id` and mapping `false` to left multiplication by `fun i ↦ i == 0`. -/
def boolOnFinTwoHilbertOp :
    HilbertAlgebra.Operation (BooleanAsLAlgebra (Fin 2 → Bool)) Bool :=
  (HilbertAlgebra.selfOperation (BooleanAsLAlgebra (Fin 2 → Bool))).compHom
    ⟨fun b ↦ if b then 1 else ⟨fun i ↦ i == 0⟩, by
      intro x y
      have h1 : (1 : Bool) = true := by decide
      cases x <;> cases y
      · simp [h1]
      · simp
      · simp
      · simp [h1]⟩

@[simp]
lemma boolOnFinTwoHilbertOp_apply (b : Bool) (x : BooleanAsLAlgebra (Fin 2 → Bool)) :
    boolOnFinTwoHilbertOp b x =
      lMul (if b then 1 else (⟨fun i ↦ i == 0⟩ : BooleanAsLAlgebra (Fin 2 → Bool))) x := by
  rfl

/-- `boolOnFinTwoHilbertOp` acts non-trivially on `BooleanAsLAlgebra (Fin 2 → Bool)`. -/
theorem boolOnFinTwoHilbertOp_nontrivial :
    boolOnFinTwoHilbertOp false ⟨fun _ ↦ false⟩ ≠ ⟨fun _ ↦ false⟩ := by
  intro h
  have h1 := congrArg (fun x : BooleanAsLAlgebra (Fin 2 → Bool) ↦ x.val 1) h
  simp [BooleanAsLAlgebra.lMul_val] at h1

/-- Non-trivial L-algebra operation of `Bool` on `BooleanAsLAlgebra (Fin 2 → Bool)` where `false`
swaps the two coordinates. This operation is not a KL-operation, witnessing sharpness of
`LAlgebra.Semidirect.isKL_iff`. -/
def boolSwapFinTwoOp :
    LAlgebra.Operation (BooleanAsLAlgebra (Fin 2 → Bool)) Bool where
  toFun b := if b then Hom.id _ else
    ⟨fun x ↦ ⟨fun i ↦ x.val (1 - i)⟩, fun x y ↦ by
      apply BooleanAsLAlgebra.ext
      funext i
      simp [BooleanAsLAlgebra.lMul_val]⟩
  map_one' := rfl
  map_lMul_comp' u v x := by
    cases u <;> cases v
    · simp only [Bool.lMul_eq, Bool.not_false, Bool.true_or, ite_true]
    · simp only [Bool.lMul_eq, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or,
        ite_true, Hom.id_apply]
    · simp only [Bool.lMul_eq, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or,
        ite_true, Hom.id_apply]
    · simp only [Bool.lMul_eq, Bool.not_true, Bool.false_or, ite_true]

@[simp]
lemma boolSwapFinTwoOp_true (x : BooleanAsLAlgebra (Fin 2 → Bool)) :
    boolSwapFinTwoOp true x = x :=
  LAlgebra.Operation.apply_one boolSwapFinTwoOp x

@[simp]
lemma boolSwapFinTwoOp_false_val (x : BooleanAsLAlgebra (Fin 2 → Bool)) (i : Fin 2) :
    (boolSwapFinTwoOp false x).val i = x.val (1 - i) := by
  rfl

/-- `boolSwapFinTwoOp` fails the KL extensivity condition `x ≤ ρ u x`, so its semidirect product
is an L-algebra that is not a KL-algebra even though both factors are Hilbert algebras. -/
theorem semidirect_boolSwapFinTwoOp_not_kl :
    ∃ p q : Semidirect boolSwapFinTwoOp, lMul p (lMul q p) ≠ 1 := by
  refine ⟨⟨⟨fun i ↦ i == 0⟩, true⟩, ⟨1, false⟩, ?_⟩
  intro h
  have h0 := congrArg (fun r : Semidirect boolSwapFinTwoOp ↦ r.fst.val 0) h
  simp [BooleanAsLAlgebra.lMul_val, BooleanAsLAlgebra.val_one] at h0

end ConcreteModels

end QuantumAlgebra
