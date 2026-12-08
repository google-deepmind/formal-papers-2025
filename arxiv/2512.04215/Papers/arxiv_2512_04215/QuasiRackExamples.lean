module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Paola Stefanelli,
   Magdalena Wiertel, "Quasi racks, quasi bijective and quasi non-degenerate set-theoretic
   solutions of the Yang-Baxter equation", arXiv:2512.04215 (v2),
   https://arxiv.org/abs/2512.04215, DOI: https://doi.org/10.1142/s0219498827501982. Original
   paper copyright (c) 2026 Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04215.Defs
public import Papers.arxiv_2512_04215.Prerequisites.Algebra.YangBaxter.DualWeakBrace
public import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Group

/-!
# Quasi Solutions, Examples of Quasi Racks, Cocycle Construction, and Operator Identities

Section 2, Part 1 (lines 543–820) of Mazzotta, Stefanelli, and Wiertel (`arXiv:2512.04215v2`):
Remark 2.2, Remark 2.4, Lemma 2.5, Example 2.6, Example 2.7, Remark 2.9, Example 2.10, Examples
2.11, Example 2.12, and Lemma 2.13. See
`README.md#formalization-notes` for Remark 2.2 and Example 2.12.
-/

public section
open scoped Quandles
namespace Papers.arxiv_2512_04215
open YangBaxter
/-- Explicit YBE solution on `Fin 4` whose commuting relative inverse fails the YBE. -/
def rem22Sol : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 0) => (0, 0) | (0, 1) => (1, 0) | (0, 2) => (2, 0) | (0, 3) => (3, 0) | (1, _) => (2, 1)
  | (2, 0) => (0, 3) | (2, 1) => (1, 0) | (2, 2) => (2, 2) | (2, 3) => (3, 2)
  | (3, 0) => (0, 2) | (3, 1) => (1, 0) | (3, 2) => (2, 3) | (3, 3) => (3, 3)
/-- Explicit commuting relative inverse of `rem22Sol` on `Fin 4`. -/
def rem22RelInv : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 0) => (0, 0) | (0, 1) => (1, 0) | (0, 2) => (3, 0) | (0, 3) => (2, 0) | (1, _) => (2, 1)
  | (2, 0) => (0, 2) | (2, 1) => (1, 0) | (2, 2) => (2, 2) | (2, 3) => (3, 2)
  | (3, 0) => (0, 3) | (3, 1) => (1, 0) | (3, 2) => (2, 3) | (3, 3) => (3, 3)
/-- `rem22Sol` satisfies the set-theoretic Yang--Baxter equation on `Fin 4` (`64` triples). -/
theorem isYBESolution_rem22Sol : IsYBESolution rem22Sol := by rw [isYBESolution_iff_forall]; decide
/-- `rem22RelInv` is the commuting relative inverse of `rem22Sol` (`16` pairs). -/
theorem isRelInv_rem22Sol_rem22RelInv : Function.IsRelInv rem22Sol rem22RelInv := by
  refine ⟨funext ?_, funext ?_, funext ?_⟩ <;> decide
/-- `rem22Sol` admits a commuting relative inverse. -/
theorem hasRelInv_rem22Sol : Function.HasRelInv rem22Sol :=
  ⟨rem22RelInv, isRelInv_rem22Sol_rem22RelInv⟩
/-- `Function.relInv rem22Sol` equals `rem22RelInv`. -/
theorem relInv_rem22Sol_eq : Function.relInv rem22Sol = rem22RelInv :=
  isRelInv_rem22Sol_rem22RelInv.eq_relInv.symm
/-- `rem22RelInv` fails the YBE at `(0, 1, 0)` (`(2, 1, 0)` vs `(3, 1, 0)`). -/
theorem not_isYBESolution_rem22RelInv : ¬ IsYBESolution rem22RelInv := by
  intro h; have h010 := (isYBESolution_iff_forall rem22RelInv).mp h 0 1 0; revert h010; decide
/-- Counterexample to Remark 2.2: `Function.relInv r` can fail `IsYBESolution`. -/
theorem exists_ybeSolution_hasRelInv_not_isYBESolution_relInv :
    ∃ (X : Type) (_ : Fintype X) (r : X × X → X × X),
      IsYBESolution r ∧ Function.HasRelInv r ∧ ¬ IsYBESolution (Function.relInv r) :=
  ⟨Fin 4, inferInstance, rem22Sol, isYBESolution_rem22Sol, hasRelInv_rem22Sol, by
    rw [relInv_rem22Sol_eq]; exact not_isYBESolution_rem22RelInv⟩
/-- Remark 2.2 (line 562): $(r \times \mathrm{id}_X)^- = r^- \times \mathrm{id}_X$. -/
theorem isRelInv_map12 {X : Type*} {r r' : X × X → X × X} (h : Function.IsRelInv r r') :
    Function.IsRelInv (map12 r) (map12 r') :=
  ⟨funext fun ⟨x, y, z⟩ ↦ congrArg (fun p : X × X ↦ (p.1, p.2, z)) (congrFun h.1 (x, y)),
    funext fun ⟨x, y, z⟩ ↦ congrArg (fun p : X × X ↦ (p.1, p.2, z)) (congrFun h.2.1 (x, y)),
    funext fun ⟨x, y, z⟩ ↦ congrArg (fun p : X × X ↦ (p.1, p.2, z)) (congrFun h.2.2 (x, y))⟩
/-- Remark 2.2 (line 562): $(\mathrm{id}_X \times r)^- = \mathrm{id}_X \times r^-$. -/
theorem isRelInv_map23 {X : Type*} {r r' : X × X → X × X} (h : Function.IsRelInv r r') :
    Function.IsRelInv (map23 r) (map23 r') :=
  ⟨funext fun ⟨x, y, z⟩ ↦ congrArg (Prod.mk x) (congrFun h.1 (y, z)),
    funext fun ⟨x, y, z⟩ ↦ congrArg (Prod.mk x) (congrFun h.2.1 (y, z)),
    funext fun ⟨x, y, z⟩ ↦ congrArg (Prod.mk x) (congrFun h.2.2 (y, z))⟩
private lemma triple_relInv_of_comm {T : Type*} {a b a' b' : T → T}
    (ha : Function.IsRelInv a a') (hb : Function.IsRelInv b b')
    (hab : Function.relIdem a ∘ b = b ∘ Function.relIdem a)
    (hba : Function.relIdem b ∘ a = a ∘ Function.relIdem b) :
    Function.relInv (a ∘ (b ∘ a)) = a' ∘ b' ∘ a' := by
  have hha : Function.HasRelInv a := ⟨a', ha⟩; have hhb : Function.HasRelInv b := ⟨b', hb⟩
  have hcba := hhb.comp_of_comm_relIdem hha hba hab
  have hc1 : Function.relIdem a ∘ (b ∘ a) = (b ∘ a) ∘ Function.relIdem a := by
    rw [← Function.comp_assoc, hab, Function.comp_assoc, hha.relIdem_comp, Function.comp_assoc,
      hha.comp_relIdem]
  have hc2 : Function.relIdem (b ∘ a) ∘ a = a ∘ Function.relIdem (b ∘ a) := by
    rw [hcba.2.2, Function.comp_assoc, hha.relIdem_comp, hba,
      ← (hha.comm_relIdem_of_comm hba.symm), ← Function.comp_assoc, hha.comp_relIdem]
  have h3 := (hha.comp_of_comm_relIdem ⟨_, hcba.1⟩ hc1 hc2).2.1
  rwa [hcba.2.1, ha.eq_relInv.symm, hb.eq_relInv.symm, Function.comp_assoc] at h3
/-- Sharp repaired theorem for Remark 2.2. -/
theorem isYBESolution_of_isRelInv_of_comm_map_idem {X : Type*} {r r' : X × X → X × X}
    (hr : IsYBESolution r) (hrel : Function.IsRelInv r r')
    (h12 : Function.relIdem (map12 r) ∘ map23 r = map23 r ∘ Function.relIdem (map12 r))
    (h23 : Function.relIdem (map23 r) ∘ map12 r = map12 r ∘ Function.relIdem (map23 r)) :
    IsYBESolution r' ∧ IsQuasiBijective r :=
  let hr' := (isYBESolution_iff r').mpr <|
    (triple_relInv_of_comm (isRelInv_map12 hrel) (isRelInv_map23 hrel) h12 h23).symm.trans
      ((congrArg Function.relInv ((isYBESolution_iff r).mp hr)).trans
        (triple_relInv_of_comm (isRelInv_map23 hrel) (isRelInv_map12 hrel) h23 h12))
  ⟨hr', (isQuasiBijective_iff r).mpr ⟨hr, r', hr', hrel⟩⟩
/-- Left-projection solution $r(x, y) = (x, x)$ of Remark 2.4. -/
def leftProjSol {X : Type*} (p : X × X) : X × X := (p.1, p.1)
lemma leftProjSol_def {X : Type*} (p : X × X) : leftProjSol p = (p.1, p.1) := by rfl
@[simp, grind =] lemma leftProjSol_apply {X : Type*} (x y : X) :
    leftProjSol (x, y) = (x, x) := by rfl
/-- `leftProjSol` satisfies the set-theoretic Yang--Baxter equation on any type `X`. -/
theorem isYBESolution_leftProjSol {X : Type*} : IsYBESolution (leftProjSol (X := X)) :=
  (isYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl
/-- Every left map $\lambda_x(y) = x$ of `leftProjSol` admits a commuting relative inverse. -/
theorem hasRelInv_ybeLeft_leftProjSol {X : Type*} (x : X) :
    Function.HasRelInv (ybeLeft (leftProjSol (X := X)) x) := ⟨_, .of_idem rfl⟩
/-- Remark 2.4: on `[Nontrivial X]`, `leftProjSol` fails $\lambda_x^0 \circ \lambda_y =
\lambda_y \circ \lambda_x^0$ for $x \neq y$. -/
theorem not_isQuasiLeftNondegenerate_leftProjSol {X : Type*} [Nontrivial X] :
    ∃ x y : X, Function.relIdem (ybeLeft (leftProjSol (X := X)) x) ∘ ybeLeft leftProjSol y ≠
      ybeLeft leftProjSol y ∘ Function.relIdem (ybeLeft leftProjSol x) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hidem : Function.relIdem (ybeLeft (leftProjSol (X := X)) x) = ybeLeft leftProjSol x :=
    (Function.IsRelInv.of_idem (f := ybeLeft leftProjSol x) rfl).comp_eq_relIdem.symm
  exact ⟨x, y, fun h ↦ hxy (by have hx := congrFun h x; rw [hidem] at hx; exact hx)⟩
/-- Corollary of Remark 2.4: `¬ IsQuasiLeftNondegenerate (leftProjSol (X := X))`. -/
theorem not_quasiLeftNondegenerate_leftProjSol {X : Type*} [Nontrivial X] :
    ¬ IsQuasiLeftNondegenerate (leftProjSol (X := X)) :=
  fun h ↦ let ⟨x, y, hne⟩ := not_isQuasiLeftNondegenerate_leftProjSol (X := X)
    hne (h.comm_ybeLeft x y)
/-- Lemma 2.5: commuting relative inverses in any semigroup are unique. -/
theorem relInv_unique {S : Type*} [Semigroup S] {a x y : S}
    (hx : Semigroup.IsRelInv a x) (hy : Semigroup.IsRelInv a y) : x = y := hx.unique hy
/-- Example 2.6: `WeakBrace.toBraidSolution S` is quasi non-degenerate (as well as quasi bijective,
see `WeakBraceSolutions.lean`) for any dual weak brace. -/
theorem isQuasiNondegenerate_toBraidSolution (S : Type*) [DualWeakBrace S] :
    IsQuasiNondegenerate (WeakBrace.toBraidSolution S) := by
  rw [isQuasiNondegenerate_iff, isQuasiLeftNondegenerate_iff, isQuasiRightNondegenerate_iff]
  refine ⟨⟨WeakBrace.isYBESolution_toBraidSolution,
      fun x ↦ by rw [WeakBrace.ybeLeft_toBraidSolution]; exact DualWeakBrace.hasRelInv_lambdaFun x,
      fun x y ↦ ?_⟩,
    ⟨WeakBrace.isYBESolution_toBraidSolution,
      fun x ↦ by rw [WeakBrace.ybeRight_toBraidSolution]; exact DualWeakBrace.hasRelInv_rhoFun x,
      fun x y ↦ ?_⟩⟩
  · rw [WeakBrace.ybeLeft_toBraidSolution, WeakBrace.ybeLeft_toBraidSolution,
      ← (DualWeakBrace.isRelInv_lambdaFun x).comp_eq_relIdem,
      show WeakBrace.lambdaFun x ∘ WeakBrace.lambdaFun (star x) =
        WeakBrace.lambdaFun (DualWeakBrace.idem x) from
          funext fun z ↦ (WeakBrace.lambdaFun_mul x (star x) z).symm]
    exact DualWeakBrace.lambdaFun_idem_comm x y
  · rw [WeakBrace.ybeRight_toBraidSolution, WeakBrace.ybeRight_toBraidSolution,
      ← (DualWeakBrace.isRelInv_rhoFun x).comp_eq_relIdem,
      show WeakBrace.rhoFun x ∘ WeakBrace.rhoFun (star x) =
        WeakBrace.rhoFun (DualWeakBrace.idem x) from funext fun z ↦ by
          change WeakBrace.rhoFun x (WeakBrace.rhoFun (star x) z) = _
          rw [← WeakBrace.rhoFun_mul, ← DualWeakBrace.idem_eq_star_mul]]
    exact DualWeakBrace.rhoFun_idem_comm x y
/-- Quasi-Lyubashenko map $r(x, y) = (f(y), g(x))$ of Example 2.7. -/
def quasiLyubashenkoSol {X : Type*} (f g : X → X) (p : X × X) : X × X := (f p.2, g p.1)
lemma quasiLyubashenkoSol_def {X : Type*} (f g : X → X) (p : X × X) :
    quasiLyubashenkoSol f g p = (f p.2, g p.1) := by rfl
@[simp, grind =] lemma quasiLyubashenkoSol_apply {X : Type*} (f g : X → X) (x y : X) :
    quasiLyubashenkoSol f g (x, y) = (f y, g x) := by rfl
/-- When $f$ and $g$ commute, `quasiLyubashenkoSol f g` satisfies the YBE. -/
theorem isYBESolution_quasiLyubashenkoSol {X : Type*} {f g : X → X} (hcomm : f ∘ g = g ∘ f) :
    IsYBESolution (quasiLyubashenkoSol f g) :=
  (isYBESolution_iff_forall _).mpr fun _ y _ ↦ Prod.ext rfl (Prod.ext (congrFun hcomm y).symm rfl)
/-- Example 2.7: commuting $f, g$ with commuting relative inverses
yield a quasi non-degenerate YBE solution. -/
theorem isQuasiNondegenerate_quasiLyubashenkoSol {X : Type*} {f g : X → X}
    (hcomm : f ∘ g = g ∘ f) (hf : Function.HasRelInv f) (hg : Function.HasRelInv g) :
    IsQuasiNondegenerate (quasiLyubashenkoSol f g) := by
  have hybe := isYBESolution_quasiLyubashenkoSol hcomm
  have hL : ∀ x : X, ybeLeft (quasiLyubashenkoSol f g) x = f := fun _ ↦ rfl
  have hR : ∀ y : X, ybeRight (quasiLyubashenkoSol f g) y = g := fun _ ↦ rfl
  rw [isQuasiNondegenerate_iff, isQuasiLeftNondegenerate_iff, isQuasiRightNondegenerate_iff]
  exact ⟨⟨hybe, fun x ↦ by rw [hL]; exact hf,
      fun x y ↦ by rw [hL, hL]; exact hf.comm_relIdem_of_comm rfl⟩,
    ⟨hybe, fun x ↦ by rw [hR]; exact hg,
      fun x y ↦ by rw [hR, hR]; exact hg.comm_relIdem_of_comm rfl⟩⟩
/-- Cubic law $r^3 = r$ for $r(x, y) = (f(y), f^-(x))$ in Example 2.7. -/
theorem iterate_three_quasiLyubashenkoSol_relInv {X : Type*} {f : X → X}
    (hf : Function.HasRelInv f) :
    (quasiLyubashenkoSol f (Function.relInv f))^[3] = quasiLyubashenkoSol f (Function.relInv f) :=
  funext fun ⟨x, y⟩ ↦ Prod.ext (congrFun hf.comp_relInv_comp_self y)
    (congrFun hf.relInv_comp_self_comp_relInv x)
/-- Specializing Example 2.7 to $g = f^-$: $r(x, y) = (f(y), f^-(x))$ is both quasi non-degenerate
and quasi bijective ($r^- = r$). -/
theorem isQuasiNondegenerate_and_quasiBijective_quasiLyubashenkoSol_relInv {X : Type*} {f : X → X}
    (hf : Function.HasRelInv f) :
    IsQuasiNondegenerate (quasiLyubashenkoSol f (Function.relInv f)) ∧
      IsQuasiBijective (quasiLyubashenkoSol f (Function.relInv f)) :=
  let hybe := isYBESolution_quasiLyubashenkoSol hf.isRelInv_relInv.2.2
  let hcube := iterate_three_quasiLyubashenkoSol_relInv hf
  ⟨isQuasiNondegenerate_quasiLyubashenkoSol hf.isRelInv_relInv.2.2 hf
      ⟨f, hf.isRelInv_relInv.symm⟩,
    (isQuasiBijective_iff _).mpr ⟨hybe, _, hybe, hcube, hcube, rfl⟩⟩
/-- Bijective case of Example 2.7: if $r(x, y) = (f(y), f^-(x))$ is bijective, it is involutive. -/
theorem isInvolutiveYBESolution_quasiLyubashenkoSol_relInv {X : Type*} {f : X → X}
    (hf : Function.HasRelInv f)
    (hbij : Function.Bijective (quasiLyubashenkoSol f (Function.relInv f))) :
    IsInvolutiveYBESolution (quasiLyubashenkoSol f (Function.relInv f)) :=
  ⟨isYBESolution_quasiLyubashenkoSol hf.isRelInv_relInv.2.2,
    fun p ↦ hbij.1 (congrFun (iterate_three_quasiLyubashenkoSol_relInv hf) p)⟩
/-- Left-zero shelf wrapper $x \triangleright y = x$ of Remark 2.9. -/
@[ext] structure LeftZeroShelf (X : Type*) where
  /-- Underlying element of $X$. -/
  val : X
namespace LeftZeroShelf
/-- Left-zero shelf instance $x \triangleright y = x$. -/
instance instShelf {X : Type*} : Shelf (LeftZeroShelf X) where act x _ := x; self_distrib := rfl
@[simp, grind =] lemma act_eq {X : Type*} (x y : LeftZeroShelf X) : x ◃ y = x := by rfl
/-- `LeftZeroShelf X` inherits `Nontrivial` from `X`. -/
instance instNontrivial {X : Type*} [Nontrivial X] : Nontrivial (LeftZeroShelf X) :=
  let ⟨a, b, hab⟩ := exists_pair_ne X; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩
/-- Every left multiplication $L_x$ in `LeftZeroShelf X` is its own commuting relative inverse. -/
theorem isRelInv_leftMul {X : Type*} (x : LeftZeroShelf X) :
    Function.IsRelInv (Shelf.leftMul x) (Shelf.leftMul x) := .of_idem rfl
/-- Remark 2.9: on `[Nontrivial X]`, `LeftZeroShelf X` fails $L_x^0 \circ L_y = L_y \circ L_x^0$. -/
theorem exists_leftMulIdem_not_comm {X : Type*} [Nontrivial X] :
    ∃ x y : LeftZeroShelf X, (Shelf.leftMul x ∘ Shelf.leftMul x) ∘ Shelf.leftMul y ≠
      Shelf.leftMul y ∘ (Shelf.leftMul x ∘ Shelf.leftMul x) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne (LeftZeroShelf X); ⟨x, y, fun h ↦ hxy (congrFun h x)⟩
end LeftZeroShelf
/-- Idempotent-map quasi rack wrapper $x \triangleright y = f(y)$ of Example 2.10. -/
@[ext] structure IdemMapQuasiRack {X : Type*} (f : X → X) (_hf : f ∘ f = f) where
  /-- Underlying element of $X$. -/
  val : X
namespace IdemMapQuasiRack
/-- Shelf structure $x \triangleright y = f(y)$ on `IdemMapQuasiRack f hf`. -/
instance instShelf {X : Type*} {f : X → X} {hf : f ∘ f = f} :
    Shelf (IdemMapQuasiRack f hf) where act _ y := ⟨f y.val⟩; self_distrib := rfl
@[simp, grind =] lemma act_val {X : Type*} {f : X → X} {hf : f ∘ f = f}
    (x y : IdemMapQuasiRack f hf) : (x ◃ y).val = f y.val := by rfl
/-- Example 2.10: `IdemMapQuasiRack f hf` is a quasi rack. -/
instance instQuasiRack {X : Type*} {f : X → X} {hf : f ∘ f = f} :
    QuasiRack (IdemMapQuasiRack f hf) where
  leftMulInv _ y := ⟨f y.val⟩
  isRelInv_leftMul _ :=
    ⟨funext fun y ↦ congrArg mk ((congrFun hf (f y.val)).trans (congrFun hf y.val)),
      funext fun y ↦ congrArg mk ((congrFun hf (f y.val)).trans (congrFun hf y.val)), rfl⟩
  leftMulIdem_comm _ _ := rfl
@[simp, grind =] lemma leftMulInv_val {X : Type*} {f : X → X} {hf : f ∘ f = f}
    (x y : IdemMapQuasiRack f hf) : (QuasiRack.leftMulInv x y).val = f y.val := by rfl
/-- In `IdemMapQuasiRack f hf`, $(L_x^0(y)).\mathrm{val} = f(y.\mathrm{val})$. -/
@[grind =] theorem leftMulIdem_val {X : Type*} {f : X → X} {hf : f ∘ f = f}
    (x y : IdemMapQuasiRack f hf) : (QuasiRack.leftMulIdem x y).val = f y.val := by
  rw [QuasiRack.leftMulIdem_apply, act_val, leftMulInv_val]; exact congrFun hf y.val
/-- `IdemMapQuasiRack f hf` satisfies condition ($\ast$) (Remark 4.4 / Example 2.10). -/
theorem condStar {X : Type*} {f : X → X} {hf : f ∘ f = f} :
    QuasiRack.CondStar (IdemMapQuasiRack f hf) :=
  (QuasiRack.condStar_iff _).mpr fun _ _ ↦ funext fun z ↦ IdemMapQuasiRack.ext <| by
    simp only [Function.comp_apply, leftMulIdem_val]; exact (congrFun hf z.val).symm
/-- `IdemMapQuasiRack f hf` satisfies condition ($\ast\ast$) (Remark 4.4 / Example 2.10). -/
theorem condDoubleStar {X : Type*} {f : X → X} {hf : f ∘ f = f} :
    QuasiRack.CondDoubleStar (IdemMapQuasiRack f hf) :=
  (QuasiRack.condDoubleStar_iff _).mpr fun _ _ ↦
    IdemMapQuasiRack.ext (by simp only [act_val])
end IdemMapQuasiRack
/-- Constant-`false` quasi rack wrapper on `Bool`, witnessing a nontrivial non-rack quasi rack. -/
@[ext] structure QuasiRack.ConstBool where
  /-- Underlying Boolean value. -/
  val : Bool
namespace QuasiRack.ConstBool
/-- `QuasiRack.ConstBool` is nontrivial. -/
instance instNontrivial : Nontrivial ConstBool := ⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ by cases h⟩⟩
/-- Constant-`false` shelf structure on `QuasiRack.ConstBool`. -/
instance instShelf : Shelf ConstBool where act _ _ := ⟨false⟩; self_distrib := rfl
/-- Quasi rack structure on `QuasiRack.ConstBool` with `leftMulInv _ _ = ⟨false⟩`. -/
instance instQuasiRack : QuasiRack ConstBool where
  leftMulInv _ _ := ⟨false⟩; isRelInv_leftMul _ := ⟨rfl, rfl, rfl⟩; leftMulIdem_comm _ _ := rfl
/-- Left multiplication on `QuasiRack.ConstBool` is not bijective. -/
theorem not_bijective_leftMul : ¬ Function.Bijective (Shelf.leftMul (⟨false⟩ : ConstBool)) := by
  intro h; have hEq : (⟨false⟩ : ConstBool) = ⟨true⟩ := h.1 rfl; cases hEq
end QuasiRack.ConstBool
/-- There exists a nontrivial quasi rack whose left multiplications are not bijective. -/
theorem QuasiRack.exists_nontrivial_not_rack :
    ∃ (X : Type) (_ : QuasiRack X),
      Nontrivial X ∧ ∃ x : X, ¬ Function.Bijective (Shelf.leftMul x) :=
  ⟨ConstBool, inferInstance, inferInstance, ⟨false⟩, ConstBool.not_bijective_leftMul⟩
private lemma clifford_conj_idem_left {X : Type*} [InverseSemigroup X]
    (hC : Semigroup.IsCliffordSemigroup X) (x y : X) :
    star x * (x * y * star x) * x = (x * star x) * y := by
  have hex : IsIdempotentElem (x * star x) := InverseSemigroup.mul_star_self_mem_idempotents x
  calc star x * (x * y * star x) * x = (star x * x) * (y * (star x * x)) := by simp only [mul_assoc]
    _ = (x * star x) * y := by rw [← hC.mul_star_eq_star_mul x, ← hC _ hex y, ← mul_assoc, hex.eq]
private lemma clifford_conj_idem_right {X : Type*} [InverseSemigroup X]
    (hC : Semigroup.IsCliffordSemigroup X) (x y : X) :
    x * (star x * y * x) * star x = (x * star x) * y := by
  have hex : IsIdempotentElem (x * star x) := InverseSemigroup.mul_star_self_mem_idempotents x
  calc x * (star x * y * x) * star x = (x * star x) * (y * (x * star x)) := by simp only [mul_assoc]
    _ = (x * star x) * y := by rw [← hC _ hex y, ← mul_assoc, hex.eq]
private lemma clifford_conj_distrib {X : Type*} [InverseSemigroup X]
    (hC : Semigroup.IsCliffordSemigroup X) (x y z : X) :
    star x * (star y * z * y) * x =
      star (star x * y * x) * (star x * z * x) * (star x * y * x) := by
  have hex : IsIdempotentElem (x * star x) := InverseSemigroup.mul_star_self_mem_idempotents x
  calc star x * (star y * z * y) * x
      = (star x * star y * z) * (y * (x * star x)) * x := by
        nth_rw 2 [← InverseSemigroup.mul_star_mul_self x]; simp only [mul_assoc]
    _ = (star x * star y) * (z * ((x * star x) * (x * star x))) * y * x := by
        rw [← hC _ hex y, hex.eq]; simp only [mul_assoc]
    _ = star (star x * y * x) * (star x * z * x) * (star x * y * x) := by
        rw [← mul_assoc z, ← hC _ hex z]; simp only [star_mul, star_star, mul_assoc]
/-- Conjugation quasi quandle wrapper $x \triangleright y = x^* y x$ (Example 2.11(1)). -/
@[ext] structure CliffordConjQuasiQuandle (X : Type*) where
  /-- Underlying semigroup element. -/
  val : X
namespace CliffordConjQuasiQuandle
section InverseSemigroup
variable {X : Type*} [InverseSemigroup X]
/-- Shelf structure $x \triangleright y = x^* y x$ on `CliffordConjQuasiQuandle X`. -/
@[instance_reducible] def shelf (hC : Semigroup.IsCliffordSemigroup X) :
    Shelf (CliffordConjQuasiQuandle X) where
  act x y := ⟨star x.val * y.val * x.val⟩
  self_distrib := congrArg mk (clifford_conj_distrib hC _ _ _)
/-- Example 2.11(1): `CliffordConjQuasiQuandle X` is a quasi quandle. -/
@[instance_reducible] def quasiQuandle (hC : Semigroup.IsCliffordSemigroup X) :
    QuasiQuandle (CliffordConjQuasiQuandle X) :=
  let _ := shelf hC
  { toShelf := shelf hC, leftMulInv := fun x y ↦ ⟨x.val * y.val * star x.val⟩
    isRelInv_leftMul := fun x ↦
      ⟨funext fun y ↦ congrArg mk <| by
          change star x.val * (x.val * (star x.val * y.val * x.val) * star x.val) * x.val = _
          rw [clifford_conj_idem_right hC, ← mul_assoc (star x.val) (x.val * star x.val),
            ← mul_assoc (star x.val), InverseSemigroup.star_mul_self_mul_star],
        funext fun y ↦ congrArg mk <| by
          change x.val * (star x.val * (x.val * y.val * star x.val) * x.val) * star x.val = _
          rw [clifford_conj_idem_left hC, hC.mul_star_eq_star_mul x.val,
            ← mul_assoc x.val (star x.val * x.val), ← mul_assoc x.val,
            InverseSemigroup.mul_star_mul_self],
        funext fun y ↦ congrArg mk ((clifford_conj_idem_left hC x.val y.val).trans
          (clifford_conj_idem_right hC x.val y.val).symm)⟩
    leftMulIdem_comm := fun x y ↦ funext fun z ↦ congrArg mk <| by
      have hex : IsIdempotentElem (x.val * star x.val) :=
        InverseSemigroup.mul_star_self_mem_idempotents x.val
      change star x.val * (x.val * (star y.val * z.val * y.val) * star x.val) * x.val =
        star y.val * (star x.val * (x.val * z.val * star x.val) * x.val) * y.val
      rw [clifford_conj_idem_left hC, clifford_conj_idem_left hC,
        ← mul_assoc (star y.val), ← hC _ hex (star y.val)]; simp only [mul_assoc]
    fix := fun x ↦ congrArg mk <| by
      rw [← hC.mul_star_eq_star_mul x.val, InverseSemigroup.mul_star_mul_self] }
/-- Explicit formula $(x \triangleright y).\mathrm{val} = x^* y x$ in
`CliffordConjQuasiQuandle X`. -/
@[simp, grind =] theorem act_val (hC : Semigroup.IsCliffordSemigroup X)
    (x y : CliffordConjQuasiQuandle X) :
    (@Shelf.act _ (quasiQuandle hC).toShelf x y).val = star x.val * y.val * x.val := by rfl
/-- Explicit formula $(L_x^-(y)).\mathrm{val} = x y x^*$ in `CliffordConjQuasiQuandle X`. -/
@[simp, grind =] theorem leftMulInv_val (hC : Semigroup.IsCliffordSemigroup X)
    (x y : CliffordConjQuasiQuandle X) :
    (@QuasiRack.leftMulInv _ (quasiQuandle hC).toQuasiRack x y).val =
      x.val * y.val * star x.val := by rfl
/-- Explicit formula $L_x^0(y) = (x x^*) y$ in `CliffordConjQuasiQuandle X`. -/
theorem leftMulIdem_val (hC : Semigroup.IsCliffordSemigroup X)
    (x y : CliffordConjQuasiQuandle X) :
    (@QuasiRack.leftMulIdem _ (quasiQuandle hC).toQuasiRack x y).val =
      (x.val * star x.val) * y.val := by
  let _ := quasiQuandle hC; rw [QuasiRack.leftMulIdem_apply]
  exact clifford_conj_idem_left hC x.val y.val
end InverseSemigroup
/-- When $G$ is a group, `CliffordConjQuasiQuandle` is isomorphic (`≃◃`) to `Quandle.Conj G`. -/
def groupConjEquiv (G : Type*) [Group G] :
    @ShelfEquiv (CliffordConjQuasiQuandle (Semigroup.GroupAsInverseSemigroup G)) (Quandle.Conj G)
      (shelf (Semigroup.GroupAsInverseSemigroup.isCliffordSemigroup G)) inferInstance := by
  let _ := shelf (Semigroup.GroupAsInverseSemigroup.isCliffordSemigroup G)
  refine ⟨⟨fun x ↦ (x.val.val⁻¹ : G), fun y ↦ ⟨⟨(y : G)⁻¹⟩⟩,
    fun x ↦ congrArg mk (Semigroup.GroupAsInverseSemigroup.ext (inv_inv _)),
    fun y ↦ inv_inv (y : G)⟩, fun {x y} ↦ ?_⟩
  rw [Quandle.conj_act_eq_conj]
  change (x.val.val⁻¹ * y.val.val * x.val.val)⁻¹ = x.val.val⁻¹ * y.val.val⁻¹ * (x.val.val⁻¹)⁻¹
  group
end CliffordConjQuasiQuandle
/-- Idempotent-deformed conjugation quasi rack wrapper $x \triangleright y = x^* y x e$
(Example 2.11(2)). -/
@[ext] structure CliffordDeformedQuasiRack (X : Type*) (e : X) where
  /-- Underlying semigroup element. -/
  val : X
namespace CliffordDeformedQuasiRack
variable {X : Type*} [InverseSemigroup X]
private lemma deform_idem_left (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (x y : X) :
    star x * (x * y * star x * e) * x * e = (x * star x) * y * e := by
  rw [mul_assoc (star x), mul_assoc (x * y * star x) e x, hC e he x]
  simpa only [mul_assoc, he.eq] using congrArg (· * e) (clifford_conj_idem_left hC x y)
private lemma deform_idem_right (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (x y : X) :
    x * (star x * y * x * e) * star x * e = (x * star x) * y * e := by
  rw [mul_assoc x, mul_assoc (star x * y * x) e (star x), hC e he (star x)]
  simpa only [mul_assoc, he.eq] using congrArg (· * e) (clifford_conj_idem_right hC x y)
/-- Shelf structure $x \triangleright y = x^* y x e$ on `CliffordDeformedQuasiRack X e`. -/
@[instance_reducible] def shelf (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) : Shelf (CliffordDeformedQuasiRack X e) where
  act x y := ⟨star x.val * y.val * x.val * e⟩
  self_distrib {x y z} := congrArg mk <| by
    have hse : star e = e := InverseSemigroup.star_eq_self_of_mem_idempotents he
    rw [show star x.val * (star y.val * z.val * y.val * e) * x.val * e =
          (star x.val * (star y.val * z.val * y.val) * x.val) * e by
          rw [mul_assoc (star x.val), mul_assoc (_ * y.val) e x.val, hC e he x.val]
          simp only [mul_assoc, he.eq],
      show star (star x.val * y.val * x.val * e) = star (star x.val * y.val * x.val) * e by
        rw [star_mul, hse, hC e he _],
      ← hC.mul_mul_idem he, ← hC.mul_mul_idem he, mul_assoc _ e e, he.eq,
      clifford_conj_distrib hC]
/-- Example 2.11(2): `CliffordDeformedQuasiRack X e` is a quasi rack. -/
@[instance_reducible] def quasiRack (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) : QuasiRack (CliffordDeformedQuasiRack X e) :=
  let _ := shelf hC he
  { toShelf := shelf hC he, leftMulInv := fun x y ↦ ⟨x.val * y.val * star x.val * e⟩
    isRelInv_leftMul := fun x ↦
      ⟨funext fun y ↦ congrArg mk <| by
          change star x.val * (x.val * (star x.val * y.val * x.val * e) * star x.val * e) *
              x.val * e = _
          rw [deform_idem_right hC he, ← mul_assoc (star x.val) (x.val * star x.val * y.val),
            ← mul_assoc (star x.val), ← mul_assoc (star x.val),
            InverseSemigroup.star_mul_self_mul_star, mul_assoc _ e x.val, hC e he x.val]
          simp only [mul_assoc, he.eq],
        funext fun y ↦ congrArg mk <| by
          change x.val * (star x.val * (x.val * y.val * star x.val * e) * x.val * e) *
              star x.val * e = _
          rw [deform_idem_left hC he, hC.mul_star_eq_star_mul x.val,
            ← mul_assoc x.val (star x.val * x.val * y.val), ← mul_assoc x.val, ← mul_assoc x.val,
            InverseSemigroup.mul_star_mul_self, mul_assoc _ e (star x.val), hC e he (star x.val)]
          simp only [mul_assoc, he.eq],
        funext fun y ↦ congrArg mk
          ((deform_idem_left hC he x.val y.val).trans (deform_idem_right hC he x.val y.val).symm)⟩
    leftMulIdem_comm := fun x y ↦ funext fun z ↦ congrArg mk <| by
      have hex : IsIdempotentElem (x.val * star x.val) :=
        InverseSemigroup.mul_star_self_mem_idempotents x.val
      change star x.val * (x.val * (star y.val * z.val * y.val * e) * star x.val * e) * x.val * e =
        star y.val * (star x.val * (x.val * z.val * star x.val * e) * x.val * e) * y.val * e
      rw [deform_idem_left hC he, deform_idem_left hC he]
      calc (x.val * star x.val) * (star y.val * z.val * y.val * e) * e
          = ((x.val * star x.val) * star y.val) * z.val * (y.val * (e * e)) := by
            simp only [mul_assoc]
        _ = star y.val * ((x.val * star x.val) * z.val * e) * y.val * e := by
            rw [hC _ hex (star y.val), ← mul_assoc y.val e e, ← hC e he y.val]
            simp only [mul_assoc] }
/-- In `CliffordDeformedQuasiRack X e`, $L_x^- = L_{x^*}$. -/
theorem leftMulInv_eq_leftMul_star (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (x : CliffordDeformedQuasiRack X e) :
    @QuasiRack.leftMulInv _ (quasiRack hC he) x = @Shelf.leftMul _ (shelf hC he) ⟨star x.val⟩ :=
  funext fun y ↦ congrArg mk (by
    change x.val * y.val * star x.val * e = star (star x.val) * y.val * star x.val * e
    rw [star_star])
/-- Explicit formula $(x \triangleright y).\mathrm{val} = x^* y x e$ in
`CliffordDeformedQuasiRack X e`. -/
@[simp, grind =] theorem act_val (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (x y : CliffordDeformedQuasiRack X e) :
    (@Shelf.act _ (quasiRack hC he).toShelf x y).val = star x.val * y.val * x.val * e := by rfl
/-- Explicit formula $(L_x^-(y)).\mathrm{val} = x y x^* e$ in `CliffordDeformedQuasiRack X e`. -/
@[simp, grind =] theorem leftMulInv_val (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (x y : CliffordDeformedQuasiRack X e) :
    (@QuasiRack.leftMulInv _ (quasiRack hC he) x y).val =
      x.val * y.val * star x.val * e := by rfl
/-- Explicit formula $L_x^0(y) = (x x^*) y e$ in `CliffordDeformedQuasiRack X e`. -/
theorem leftMulIdem_val (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (x y : CliffordDeformedQuasiRack X e) :
    (@QuasiRack.leftMulIdem _ (quasiRack hC he) x y).val = (x.val * star x.val) * y.val * e := by
  let _ := quasiRack hC he; rw [QuasiRack.leftMulIdem_apply]; exact deform_idem_left hC he _ _
end CliffordDeformedQuasiRack
/-- Core quasi quandle wrapper $x \triangleright y = x y^* x$ (Example 2.11(3)). -/
@[ext] structure CliffordCoreQuasiQuandle (X : Type*) where
  /-- Underlying semigroup element. -/
  val : X
namespace CliffordCoreQuasiQuandle
variable {X : Type*} [InverseSemigroup X]
private lemma clifford_core_sq (hC : Semigroup.IsCliffordSemigroup X) (x y : X) :
    x * star (x * star y * x) * x = (x * star x) * y := by
  have hex : IsIdempotentElem (x * star x) := InverseSemigroup.mul_star_self_mem_idempotents x
  calc x * star (x * star y * x) * x
      = (x * star x) * (y * (star x * x)) := by simp only [star_mul, star_star, mul_assoc]
    _ = (x * star x) * y := by rw [← hC.mul_star_eq_star_mul x, ← hC _ hex y, ← mul_assoc, hex.eq]
/-- Shelf structure $x \triangleright y = x y^* x$ on `CliffordCoreQuasiQuandle X`. -/
@[instance_reducible] def shelf (hC : Semigroup.IsCliffordSemigroup X) :
    Shelf (CliffordCoreQuasiQuandle X) where
  act x y := ⟨x.val * star y.val * x.val⟩
  self_distrib {x y z} := congrArg mk <| by
    have hex : IsIdempotentElem (x.val * star x.val) :=
      InverseSemigroup.mul_star_self_mem_idempotents x.val
    calc x.val * star (y.val * star z.val * y.val) * x.val
        = x.val * star y.val * z.val * (star y.val * (x.val * star x.val)) * x.val := by
          nth_rw 2 [← InverseSemigroup.mul_star_mul_self x.val]
          simp only [star_mul, star_star, mul_assoc]
      _ = x.val * star y.val * (z.val * ((x.val * star x.val) * (x.val * star x.val))) *
            star y.val * x.val := by rw [← hC _ hex (star y.val), hex.eq]; simp only [mul_assoc]
      _ = x.val * star y.val * ((z.val * (x.val * star x.val)) * (star x.val * x.val)) *
            star y.val * x.val := by rw [← mul_assoc z.val, hC.mul_star_eq_star_mul x.val]
      _ = (x.val * star y.val * x.val) * star (x.val * star z.val * x.val) *
            (x.val * star y.val * x.val) := by
          rw [← hC _ hex z.val]; simp only [star_mul, star_star, mul_assoc]
/-- Example 2.11(3): `CliffordCoreQuasiQuandle X` is a quasi quandle. -/
@[instance_reducible] def quasiQuandle (hC : Semigroup.IsCliffordSemigroup X) :
    QuasiQuandle (CliffordCoreQuasiQuandle X) :=
  let _ := shelf hC
  { toShelf := shelf hC, leftMulInv := fun x y ↦ ⟨x.val * star y.val * x.val⟩
    isRelInv_leftMul := fun x ↦ by
      have hex : IsIdempotentElem (x.val * star x.val) :=
        InverseSemigroup.mul_star_self_mem_idempotents x.val
      have hcube : ∀ y : X, x.val * star (x.val * star (x.val * star y * x.val) * x.val) * x.val =
          x.val * star y * x.val := fun y ↦ by
        rw [clifford_core_sq hC x.val y, star_mul,
          InverseSemigroup.star_eq_self_of_mem_idempotents hex,
          ← mul_assoc x.val (star y), mul_assoc (x.val * star y),
          InverseSemigroup.mul_star_mul_self]
      exact ⟨funext fun y ↦ congrArg mk (hcube y.val),
        funext fun y ↦ congrArg mk (hcube y.val), rfl⟩
    leftMulIdem_comm := fun x y ↦ funext fun z ↦ congrArg mk <| by
      have hex : IsIdempotentElem (x.val * star x.val) :=
        InverseSemigroup.mul_star_self_mem_idempotents x.val
      change x.val * star (x.val * star (y.val * star z.val * y.val) * x.val) * x.val =
        y.val * star (x.val * star (x.val * star z.val * x.val) * x.val) * y.val
      rw [clifford_core_sq hC, clifford_core_sq hC, star_mul,
        InverseSemigroup.star_eq_self_of_mem_idempotents hex,
        ← mul_assoc (x.val * star x.val) (y.val * star z.val), hC _ hex (y.val * star z.val)]
      simp only [mul_assoc]
    fix := fun x ↦ congrArg mk (InverseSemigroup.mul_star_mul_self x.val) }
/-- Explicit formula $(x \triangleright y).\mathrm{val} = x y^* x$ in
`CliffordCoreQuasiQuandle X`. -/
@[simp, grind =] theorem act_val (hC : Semigroup.IsCliffordSemigroup X)
    (x y : CliffordCoreQuasiQuandle X) :
    (@Shelf.act _ (quasiQuandle hC).toShelf x y).val = x.val * star y.val * x.val := by rfl
/-- Explicit formula $(L_x^-(y)).\mathrm{val} = x y^* x$ in `CliffordCoreQuasiQuandle X`. -/
@[simp, grind =] theorem leftMulInv_val (hC : Semigroup.IsCliffordSemigroup X)
    (x y : CliffordCoreQuasiQuandle X) :
    (@QuasiRack.leftMulInv _ (quasiQuandle hC).toQuasiRack x y).val =
      x.val * star y.val * x.val := by rfl
/-- Explicit formula $L_x^0(y) = (x x^*) y$ in `CliffordCoreQuasiQuandle X`. -/
theorem leftMulIdem_val (hC : Semigroup.IsCliffordSemigroup X)
    (x y : CliffordCoreQuasiQuandle X) :
    (@QuasiRack.leftMulIdem _ (quasiQuandle hC).toQuasiRack x y).val =
      (x.val * star x.val) * y.val := by
  let _ := quasiQuandle hC; rw [QuasiRack.leftMulIdem_apply]; exact clifford_core_sq hC x.val y.val
/-- On a group $G$, `CliffordCoreQuasiQuandle` gives $(x \triangleright y) = x y^{-1} x$. -/
theorem group_act_val {G : Type*} [Group G]
    (x y : CliffordCoreQuasiQuandle (Semigroup.GroupAsInverseSemigroup G)) :
    (@Shelf.act _ (shelf (Semigroup.GroupAsInverseSemigroup.isCliffordSemigroup G)) x y).val.val =
      x.val.val * y.val.val⁻¹ * x.val.val := by rfl
end CliffordCoreQuasiQuandle
/-- Conditions (1), (2), (3) of Example 2.12 (lines 700–703) for a cocycle $\alpha$ over a rack. -/
def IsCocycleQuasiRackData {X S : Type*} [Rack X] (α : X → X → S → S → S) : Prop :=
  (∀ i j : X, ∀ s : S, Function.HasRelInv (α i j s)) ∧
  (∀ i j k : X, ∀ s t : S, α i (j ◃ k) s ∘ α j k t = α (i ◃ j) (i ◃ k) (α i j s t) ∘ α i k s) ∧
  (∀ i j k : X, ∀ s t u : S,
    α j k t (Function.relIdem (α i k s) u) = Function.relIdem (α i (j ◃ k) s) (α j k t u))
lemma isCocycleQuasiRackData_def {X S : Type*} [Rack X] (α : X → X → S → S → S) :
    IsCocycleQuasiRackData α = ((∀ i j : X, ∀ s : S, Function.HasRelInv (α i j s)) ∧
      (∀ i j k : X, ∀ s t : S, α i (j ◃ k) s ∘ α j k t = α (i ◃ j) (i ◃ k) (α i j s t) ∘ α i k s) ∧
      (∀ i j k : X, ∀ s t u : S, α j k t (Function.relIdem (α i k s) u) =
        Function.relIdem (α i (j ◃ k) s) (α j k t u))) := by rfl
@[simp, grind =] lemma isCocycleQuasiRackData_iff {X S : Type*} [Rack X] (α : X → X → S → S → S) :
    IsCocycleQuasiRackData α ↔ (∀ i j : X, ∀ s : S, Function.HasRelInv (α i j s)) ∧
      (∀ i j k : X, ∀ s t : S, α i (j ◃ k) s ∘ α j k t = α (i ◃ j) (i ◃ k) (α i j s t) ∘ α i k s) ∧
      (∀ i j k : X, ∀ s t u : S, α j k t (Function.relIdem (α i k s) u) =
        Function.relIdem (α i (j ◃ k) s) (α j k t u)) := by rfl
/-- Carrier wrapper for $X \times S$ with $L_{(i,s)}(j, t) = (i \triangleright j,
\alpha_{i,j}(s)(t))$ in Example 2.12. -/
@[ext] structure CocycleShelf (X S : Type*) (_α : X → X → S → S → S) where
  /-- Rack coordinate in $X$. -/
  fst : X
  /-- Fiber coordinate in $S$. -/
  snd : S
namespace CocycleShelf
/-- Canonical equivalence between `CocycleShelf X S α` and `X × S`. -/
def equiv (X S : Type*) (α : X → X → S → S → S) : CocycleShelf X S α ≃ X × S :=
  ⟨fun p ↦ (p.fst, p.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `CocycleShelf X S α` is finite whenever `X` and `S` are finite. -/
instance instFinite {X S : Type*} {α : X → X → S → S → S} [Finite X] [Finite S] :
    Finite (CocycleShelf X S α) := Finite.of_equiv (X × S) (equiv X S α).symm
/-- For ANY rack $X$ and cocycle satisfying condition (2), `CocycleShelf X S α` is a left shelf. -/
@[instance_reducible] def shelf {X S : Type*} [Rack X] {α : X → X → S → S → S}
    (h2 : ∀ i j k : X, ∀ s t : S,
      α i (j ◃ k) s ∘ α j k t = α (i ◃ j) (i ◃ k) (α i j s t) ∘ α i k s) :
    Shelf (CocycleShelf X S α) where
  act p q := ⟨p.fst ◃ q.fst, α p.fst q.fst p.snd q.snd⟩
  self_distrib {p q r} := CocycleShelf.ext Shelf.self_distrib
    (congrFun (h2 p.fst q.fst r.fst p.snd q.snd) r.snd)
private lemma hasRelInv_and_relIdem_of_finite {X S : Type*} [Rack X] [Finite X] [Finite S]
    {α : X → X → S → S → S} (hα : IsCocycleQuasiRackData α) (p : CocycleShelf X S α) :
    Function.HasRelInv (@Shelf.leftMul _ (shelf ((isCocycleQuasiRackData_iff α).mp hα).2.1) p) ∧
      Function.relIdem (@Shelf.leftMul _ (shelf ((isCocycleQuasiRackData_iff α).mp hα).2.1) p) =
      fun q ↦ ⟨q.fst, Function.relIdem (α p.fst q.fst p.snd) q.snd⟩ := by
  rcases (isCocycleQuasiRackData_iff α).mp hα with ⟨h1, h2, h3⟩; let _ := shelf h2
  let E : CocycleShelf X S α → CocycleShelf X S α :=
    fun q ↦ ⟨q.fst, Function.relIdem (α p.fst q.fst p.snd) q.snd⟩
  have hL_E : ∀ q, Shelf.leftMul p (E q) = Shelf.leftMul p q := fun q ↦
    CocycleShelf.ext rfl (congrFun (h1 p.fst q.fst p.snd).comp_relIdem q.snd)
  have hE_L : ∀ q, E (Shelf.leftMul p q) = Shelf.leftMul p q := fun q ↦
    CocycleShelf.ext rfl ((h3 p.fst p.fst q.fst p.snd p.snd q.snd).symm.trans
      (congrFun (h1 p.fst q.fst p.snd).comp_relIdem q.snd))
  let L_res : Set.range E → Set.range E :=
    fun q ↦ ⟨Shelf.leftMul p q.1, ⟨Shelf.leftMul p q.1, hE_L q.1⟩⟩
  have hinj : Function.Injective L_res := by
    rintro ⟨_, ⟨j₁, t₁⟩, rfl⟩ ⟨_, ⟨j₂, t₂⟩, rfl⟩ heq
    have hL := congrArg Subtype.val heq
    have hfst : j₁ = j₂ := (Rack.left_cancel p.fst).mp (congrArg CocycleShelf.fst hL); subst hfst
    have hsnd : α p.fst j₁ p.snd t₁ = α p.fst j₁ p.snd t₂ :=
      (congrFun (h1 p.fst j₁ p.snd).comp_relIdem t₁).symm.trans
        ((congrArg CocycleShelf.snd hL).trans (congrFun (h1 p.fst j₁ p.snd).comp_relIdem t₂))
    refine Subtype.ext (CocycleShelf.ext rfl ?_)
    change Function.relIdem (α p.fst j₁ p.snd) t₁ = Function.relIdem (α p.fst j₁ p.snd) t₂
    rw [(h1 p.fst j₁ p.snd).relIdem_eq_relInv_comp, Function.comp_apply, Function.comp_apply, hsnd]
  have hbij : Function.Bijective L_res := Finite.injective_iff_bijective.mp hinj
  have hrange : Set.range (Shelf.leftMul p) = Set.range E := by
    ext y; refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ ⟨Shelf.leftMul p q, hE_L q⟩, fun hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩; exact ⟨x.1, congrArg Subtype.val hx⟩
  have hhas : Function.HasRelInv (Shelf.leftMul p) := .of_bijOn_range <| by
    rw [hrange]; exact ⟨fun x hx ↦ (L_res ⟨x, hx⟩).2,
      fun x₁ hx₁ x₂ hx₂ heq ↦
        congrArg Subtype.val (hinj (a₁ := ⟨x₁, hx₁⟩) (a₂ := ⟨x₂, hx₂⟩) (Subtype.ext heq)),
      fun y hy ↦ let ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩; ⟨x.1, x.2, congrArg Subtype.val hx⟩⟩
  refine ⟨hhas, funext fun q ↦ ?_⟩
  have hmem : Function.relIdem (Shelf.leftMul p) q ∈ Set.range E := by
    rw [← hrange]; exact ⟨Function.relInv (Shelf.leftMul p) q, rfl⟩
  have hEq : Shelf.leftMul p (Function.relIdem (Shelf.leftMul p) q) = Shelf.leftMul p (E q) :=
    (congrFun hhas.comp_relIdem q).trans (hL_E q).symm
  exact congrArg Subtype.val (hinj (a₁ := ⟨_, hmem⟩) (a₂ := ⟨E q, q, rfl⟩) (Subtype.ext hEq))
/-- Sharp repaired theorem for Example 2.12: for finite $X$ and $S$, `CocycleShelf X S α` is a
quasi rack. -/
@[instance_reducible] noncomputable def quasiRackOfFinite {X S : Type*} [Rack X] [Finite X]
    [Finite S] {α : X → X → S → S → S} (hα : IsCocycleQuasiRackData α) :
    QuasiRack (CocycleShelf X S α) :=
  let _ := shelf ((isCocycleQuasiRackData_iff α).mp hα).2.1
  { toShelf := shelf ((isCocycleQuasiRackData_iff α).mp hα).2.1
    leftMulInv := fun p ↦ Function.relInv (Shelf.leftMul p)
    isRelInv_leftMul := fun p ↦ (hasRelInv_and_relIdem_of_finite hα p).1.isRelInv_relInv
    leftMulIdem_comm := fun p q ↦ by
      change Function.relIdem (Shelf.leftMul p) ∘ Shelf.leftMul q =
        Shelf.leftMul q ∘ Function.relIdem (Shelf.leftMul p)
      rw [(hasRelInv_and_relIdem_of_finite hα p).2]
      exact funext fun r ↦ CocycleShelf.ext rfl
        (((isCocycleQuasiRackData_iff α).mp hα).2.2 p.fst q.fst r.fst p.snd q.snd r.snd).symm }
/-- Explicit idempotent formula $L_{(i,s)}^0(j, t) = (j, (\alpha_{i,j}(s))^0(t))$ (line 708). -/
theorem leftMulIdem_ofFinite {X S : Type*} [Rack X] [Finite X] [Finite S]
    {α : X → X → S → S → S} (hα : IsCocycleQuasiRackData α) (p q : CocycleShelf X S α) :
    @QuasiRack.leftMulIdem _ (quasiRackOfFinite hα) p q =
      ⟨q.fst, Function.relIdem (α p.fst q.fst p.snd) q.snd⟩ := by
  let _ := quasiRackOfFinite hα
  rw [QuasiRack.leftMulIdem_eq_relIdem]; exact congrFun (hasRelInv_and_relIdem_of_finite hα p).2 q
end CocycleShelf
/-- Shift rack on $\mathbb{Z}$ with $i \triangleright j = j + 1$ for Example 2.12. -/
@[ext] structure ShiftRackInt where
  /-- Underlying integer. -/
  val : ℤ
namespace ShiftRackInt
/-- Rack instance on `ShiftRackInt` with $i \triangleright j = j + 1$. -/
instance instRack : Rack ShiftRackInt where
  act _ j := ⟨j.val + 1⟩; self_distrib := rfl; invAct _ j := ⟨j.val - 1⟩
  left_inv _ j := ShiftRackInt.ext (Int.add_sub_cancel j.val 1)
  right_inv _ j := ShiftRackInt.ext (Int.sub_add_cancel j.val 1)
@[simp, grind =] lemma act_val (i j : ShiftRackInt) : (i ◃ j).val = j.val + 1 := by rfl
@[simp, grind =] lemma invAct_val (i j : ShiftRackInt) : (i ◃⁻¹ j).val = j.val - 1 := by rfl
end ShiftRackInt
/-- Cocycle on `ShiftRackInt` and `Fin 2` equal to `const 0` for $k \le 0$ and `id` for $k > 0$. -/
def shiftCocycle (_i k : ShiftRackInt) (_s t : Fin 2) : Fin 2 := if k.val ≤ 0 then 0 else t
/-- `shiftCocycle` satisfies all three cocycle axioms of Example 2.12. -/
theorem isCocycleQuasiRackData_shiftCocycle : IsCocycleQuasiRackData shiftCocycle := by
  have hidem0 : Function.relIdem (fun _ : Fin 2 ↦ (0 : Fin 2)) = fun _ ↦ 0 :=
    (Function.IsRelInv.of_idem (f := fun _ : Fin 2 ↦ (0 : Fin 2)) rfl).comp_eq_relIdem.symm
  have hidem1 : Function.relIdem (id : Fin 2 → Fin 2) = id :=
    (Function.IsRelInv.of_idem (f := (id : Fin 2 → Fin 2)) rfl).comp_eq_relIdem.symm
  rw [isCocycleQuasiRackData_iff]
  refine ⟨fun i j s ↦ ?_, fun i j k s t ↦ funext fun u ↦ ?_, fun i j k s t u ↦ ?_⟩
  · rw [show shiftCocycle i j s = if j.val ≤ 0 then (fun _ ↦ 0) else id from
      funext fun w ↦ by simp only [shiftCocycle]; split_ifs <;> rfl]
    split_ifs <;> [exact ⟨fun _ ↦ 0, .of_idem rfl⟩; exact ⟨id, .of_idem rfl⟩]
  · change shiftCocycle i (j ◃ k) s (shiftCocycle j k t u) =
      shiftCocycle (i ◃ j) (i ◃ k) (shiftCocycle i j s t) (shiftCocycle i k s u)
    simp only [shiftCocycle, ShiftRackInt.act_val]
  · rw [show shiftCocycle i k s = if k.val ≤ 0 then (fun _ ↦ 0) else id from
        funext fun w ↦ by simp only [shiftCocycle]; split_ifs <;> rfl,
      show shiftCocycle i (j ◃ k) s = if k.val + 1 ≤ 0 then (fun _ ↦ 0) else id from
        funext fun w ↦ by simp only [ShiftRackInt.act_val, shiftCocycle]; split_ifs <;> rfl]
    by_cases h1 : k.val ≤ 0
    · by_cases h2 : k.val + 1 ≤ 0 <;>
        simp only [shiftCocycle, h1, h2, ↓reduceIte, hidem0, hidem1, id_eq]
    · simp only [shiftCocycle, h1, show ¬ k.val + 1 ≤ 0 by omega, ↓reduceIte, hidem1, id_eq]
/-- Counterexample to Example 2.12 without finiteness of $X$: $L_{(0, 0)}$ has no relative
inverse. -/
theorem not_hasRelInv_leftMul_shiftCocycle :
    ¬ Function.HasRelInv (@Shelf.leftMul _
      (CocycleShelf.shelf
        ((isCocycleQuasiRackData_iff shiftCocycle).mp isCocycleQuasiRackData_shiftCocycle).2.1)
      ⟨⟨0⟩, 0⟩) := by
  let _ := CocycleShelf.shelf
    ((isCocycleQuasiRackData_iff shiftCocycle).mp isCocycleQuasiRackData_shiftCocycle).2.1
  intro hrel
  obtain ⟨q, ⟨r, hr⟩, hq⟩ := hrel.bijective_restrict_range.2.2
    ⟨⟨⟨1⟩, 1⟩, CocycleShelf.ext rfl (by change shiftCocycle ⟨0⟩ ⟨1⟩ 0 1 = 1; decide)⟩
  have hq_fst : q.fst.val = 1 := by
    have h1 : q.fst.val + 1 = 2 := congrArg (fun z ↦ z.fst.val) hq; omega
  have hq_snd : q.snd = 1 := by
    have h2 : shiftCocycle ⟨0⟩ q.fst 0 q.snd = 1 := congrArg CocycleShelf.snd hq
    simpa only [shiftCocycle, hq_fst, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte] using h2
  have hr_fst : r.fst.val = 0 := by
    have h3 : r.fst.val + 1 = q.fst.val := congrArg (fun z ↦ z.fst.val) hr; omega
  have hr_snd : q.snd = 0 := by
    have h4 : shiftCocycle ⟨0⟩ r.fst 0 r.snd = q.snd := congrArg CocycleShelf.snd hr
    simpa only [shiftCocycle, hr_fst, le_refl, ↓reduceIte] using h4.symm
  exact absurd (hq_snd.symm.trans hr_snd) (by decide)
/-- The constant quasi-rack action $\alpha_{i,j}(s, t) = s \triangleright t$ satisfies the cocycle
axioms of Example 2.12, recovering the direct product $X \times S$ (line 720). -/
theorem isCocycleQuasiRackData_const_act {X S : Type*} [Rack X] [QuasiRack S] :
    IsCocycleQuasiRackData (fun (_ _ : X) (s t : S) ↦ s ◃ t) :=
  (isCocycleQuasiRackData_iff _).mpr
    ⟨fun _ _ s ↦ QuasiRack.hasRelInv_leftMul s,
      fun _ _ _ _ _ ↦ funext fun _ ↦ Shelf.self_distrib,
      fun _ _ _ s t u ↦ by
        change (Shelf.leftMul t ∘ Function.relIdem (Shelf.leftMul s)) u =
          (Function.relIdem (Shelf.leftMul s) ∘ Shelf.leftMul t) u
        rw [← QuasiRack.leftMulIdem_eq_relIdem, QuasiRack.leftMulIdem_comm_leftMul]⟩
/-- Direct product specialization of Example 2.12 (line 720): $X \times S$ is a quasi rack for any
rack $X$ and quasi rack $S$. -/
instance Prod.instQuasiRackRackLeft {X S : Type*} [Rack X] [QuasiRack S] :
    QuasiRack (X × S) where
  leftMulInv p q := (p.1 ◃⁻¹ q.1, QuasiRack.leftMulInv p.2 q.2)
  isRelInv_leftMul p :=
    ⟨funext fun q ↦ Prod.ext
        (by change p.1 ◃ (p.1 ◃⁻¹ (p.1 ◃ q.1)) = p.1 ◃ q.1; rw [Rack.act_invAct_eq])
        (congrFun (QuasiRack.isRelInv_leftMul p.2).1 q.2),
      funext fun q ↦ Prod.ext
        (by change p.1 ◃⁻¹ (p.1 ◃ (p.1 ◃⁻¹ q.1)) = p.1 ◃⁻¹ q.1; rw [Rack.invAct_act_eq])
        (congrFun (QuasiRack.isRelInv_leftMul p.2).2.1 q.2),
      funext fun q ↦ Prod.ext
        (by change p.1 ◃ (p.1 ◃⁻¹ q.1) = p.1 ◃⁻¹ (p.1 ◃ q.1)
            rw [Rack.act_invAct_eq, Rack.invAct_act_eq])
        (congrFun (QuasiRack.isRelInv_leftMul p.2).2.2 q.2)⟩
  leftMulIdem_comm p q := funext fun r ↦ Prod.ext
    (by change p.1 ◃ (p.1 ◃⁻¹ (q.1 ◃ r.1)) = q.1 ◃ (p.1 ◃ (p.1 ◃⁻¹ r.1))
        rw [Rack.act_invAct_eq, Rack.act_invAct_eq])
    (congrFun (QuasiRack.leftMulIdem_comm p.2 q.2) r.2)
namespace QuasiRack
variable {X : Type*} [QuasiRack X]
/-- Auxiliary identity (line 753): $L_x \circ L_y = L_x \circ L_{L_x^0(y)}$. -/
theorem leftMul_comp_leftMul_eq_idem (x y : X) :
    Shelf.leftMul x ∘ Shelf.leftMul y = Shelf.leftMul x ∘ Shelf.leftMul (leftMulIdem x y) := by
  calc Shelf.leftMul x ∘ Shelf.leftMul y
      = Shelf.leftMul (x ◃ y) ∘ Shelf.leftMul x := Shelf.leftMul_comp_leftMul x y
    _ = Shelf.leftMul (x ◃ leftMulIdem x y) ∘ Shelf.leftMul x := by
        rw [show x ◃ y = (Shelf.leftMul x ∘ leftMulIdem x) y by rw [leftMul_comp_idem]; rfl]; rfl
    _ = Shelf.leftMul x ∘ Shelf.leftMul (leftMulIdem x y) :=
        (Shelf.leftMul_comp_leftMul x (leftMulIdem x y)).symm
/-- Lemma 2.13(1): $L_x^0 \circ L_y = L_x^0 \circ L_{L_x^0(y)}$. -/
theorem leftMulIdem_comp_leftMul_eq (x y : X) :
    leftMulIdem x ∘ Shelf.leftMul y = leftMulIdem x ∘ Shelf.leftMul (leftMulIdem x y) := by
  rw [leftMulIdem_eq_inv_comp, Function.comp_assoc, leftMul_comp_leftMul_eq_idem,
    ← Function.comp_assoc, ← leftMulIdem_eq_inv_comp]
/-- Lemma 2.13(2): $L_x \circ L_y = L_{L_y^0(x)} \circ L_y$. -/
theorem leftMul_comp_leftMul_eq (x y : X) :
    Shelf.leftMul x ∘ Shelf.leftMul y = Shelf.leftMul (leftMulIdem y x) ∘ Shelf.leftMul y := by
  calc Shelf.leftMul x ∘ Shelf.leftMul y
      = (leftMulIdem y ∘ Shelf.leftMul x) ∘ Shelf.leftMul y := by
        rw [leftMulIdem_comm_leftMul y x, Function.comp_assoc, idem_comp_leftMul]
    _ = Shelf.leftMul (leftMulIdem y x) ∘ Shelf.leftMul y := by
        rw [leftMulIdem_comp_leftMul_eq y x, leftMulIdem_comm_leftMul y (leftMulIdem y x),
          Function.comp_assoc, idem_comp_leftMul]
/-- Lemma 2.13(3): $L_x^0 \circ L_y = L_{y \triangleright x}^0 \circ
L_y$. -/
theorem leftMulIdem_comp_leftMul_eq_act (x y : X) :
    leftMulIdem x ∘ Shelf.leftMul y = leftMulIdem (y ◃ x) ∘ Shelf.leftMul y := by
  calc leftMulIdem x ∘ Shelf.leftMul y
      = Function.relIdem (Shelf.leftMul y ∘ Shelf.leftMul x) ∘ Shelf.leftMul y := by
        rw [relIdem_leftMul_comp, leftMulIdem_comm_idem, Function.comp_assoc, idem_comp_leftMul]
    _ = leftMulIdem (y ◃ x) ∘ Shelf.leftMul y := by
        rw [Shelf.leftMul_comp_leftMul y x, relIdem_leftMul_comp, Function.comp_assoc,
          idem_comp_leftMul]
/-- Lemma 2.13(4): $L_x^0 \circ L_{L_x^-(y)}^0 = L_x^0 \circ L_y^0$. -/
theorem leftMulIdem_comp_leftMulIdem_inv (x y : X) :
    leftMulIdem x ∘ leftMulIdem (QuasiRack.leftMulInv x y) = leftMulIdem x ∘ leftMulIdem y := by
  have h1 : QuasiRack.leftMulInv x ∘ (Shelf.leftMul y ∘ Shelf.leftMul x) =
      leftMulIdem x ∘ Shelf.leftMul (QuasiRack.leftMulInv x y) := by
    rw [leftMul_comp_leftMul_eq y x, leftMulIdem_apply, ← Shelf.leftMul_comp_leftMul,
      ← Function.comp_assoc, ← leftMulIdem_eq_inv_comp]
  have hidem : Function.relIdem (leftMulIdem x) = leftMulIdem x :=
    ((Function.IsRelInv.of_idem (leftMulIdem_idem x)).comp_eq_relIdem).symm.trans
      (leftMulIdem_idem x)
  have hhas_idem : Function.HasRelInv (leftMulIdem x) := ⟨_, .of_idem (leftMulIdem_idem x)⟩
  have hrhs := (hhas_idem.comp_of_comm_relIdem (hasRelInv_leftMul (QuasiRack.leftMulInv x y))
    (by rw [hidem]; exact leftMulIdem_comm_leftMul x _)
    (by rw [← leftMulIdem_eq_relIdem]; exact leftMulIdem_comm_idem _ x)).2.2
  rw [hidem, ← leftMulIdem_eq_relIdem] at hrhs
  have hrel_inv : Function.relIdem (QuasiRack.leftMulInv x) = leftMulIdem x := by
    rw [leftMulInv_eq_relInv, (hasRelInv_leftMul x).relIdem_relInv, ← leftMulIdem_eq_relIdem]
  have hcomm1 :
      Function.relIdem (QuasiRack.leftMulInv x) ∘ (Shelf.leftMul y ∘ Shelf.leftMul x) =
        (Shelf.leftMul y ∘ Shelf.leftMul x) ∘ Function.relIdem (QuasiRack.leftMulInv x) := by
    rw [hrel_inv, ← Function.comp_assoc, leftMulIdem_comm_leftMul, Function.comp_assoc,
      idem_comp_leftMul, Function.comp_assoc, leftMul_comp_idem]
  have hcomm2 :
      Function.relIdem (Shelf.leftMul y ∘ Shelf.leftMul x) ∘ QuasiRack.leftMulInv x =
        QuasiRack.leftMulInv x ∘ Function.relIdem (Shelf.leftMul y ∘ Shelf.leftMul x) := by
    rw [relIdem_leftMul_comp, Function.comp_assoc, idem_comp_leftMulInv, leftMulIdem_comm_inv y x,
      ← leftMulInv_comp_idem x, Function.comp_assoc, leftMulIdem_comm_idem, ← Function.comp_assoc,
      leftMulInv_comp_idem, Function.comp_assoc]
  have hhas_inv : Function.HasRelInv (QuasiRack.leftMulInv x) := ⟨_, (isRelInv_leftMul x).symm⟩
  have hhas_yx : Function.HasRelInv (Shelf.leftMul y ∘ Shelf.leftMul x) :=
    ⟨_, ((hasRelInv_leftMul y).comp_of_comm_relIdem (hasRelInv_leftMul x)
      (by rw [← leftMulIdem_eq_relIdem]; exact leftMulIdem_comm_leftMul y x)
      (by rw [← leftMulIdem_eq_relIdem]; exact leftMulIdem_comm_leftMul x y)).1⟩
  have hlhs := (hhas_inv.comp_of_comm_relIdem hhas_yx hcomm1 hcomm2).2.2
  rw [hrel_inv, relIdem_leftMul_comp] at hlhs
  rw [← hrhs, ← h1, hlhs, leftMulIdem_comm_idem y x, ← Function.comp_assoc, leftMulIdem_idem]
end QuasiRack
end Papers.arxiv_2512_04215
