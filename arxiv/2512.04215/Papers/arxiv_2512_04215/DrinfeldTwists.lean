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

/-!
# Preliminaries on Shelves, Racks, Quandles, Drinfel'd Twists, and Left Non-Degenerate Solutions

This module formalizes Section 1.2 (*Basics on shelves*, lines 454–538) of Mazzotta,
Stefanelli, and Wiertel, *Quasi racks, quasi bijective and quasi non-degenerate set-theoretic
solutions of the Yang--Baxter equation* (`arXiv:2512.04215v2`).

## Main declarations

- `Papers.arxiv_2512_04215.leftMulHom`,
  `Papers.arxiv_2512_04215.exists_shelf_iff_forall_leftMul_map`,
  `Papers.arxiv_2512_04215.rackOfBijectiveLeftMul`,
  `Papers.arxiv_2512_04215.exists_rack_iff_bijective_leftMul`,
  `Papers.arxiv_2512_04215.quandleOfBijectiveLeftMul`,
  `Papers.arxiv_2512_04215.exists_quandle_iff_bijective_leftMul_and_fix`: left translations as
  shelf endomorphisms and rack/quandle characterizations via bijective left translations.
- `Papers.arxiv_2512_04215.shelfDerivedSol`,
  `Papers.arxiv_2512_04215.isYBESolution_shelfDerivedSol`,
  `Papers.arxiv_2512_04215.isLeftNondegenerate_shelfDerivedSol`,
  `Papers.arxiv_2512_04215.isQuasiLeftNondegenerate_of_isLeftNondegenerate`,
  `Papers.arxiv_2512_04215.derivedShelfOp_self_distrib_of_isLeftNondegenerate`,
  `Papers.arxiv_2512_04215.LndDerivedShelf`, `Papers.arxiv_2512_04215.shelfOfLeftNondegenerate`,
  `Papers.arxiv_2512_04215.leftDerivedSol`,
  `Papers.arxiv_2512_04215.isYBESolution_and_isLeftNondegenerate_leftDerivedSol`: shelves and
  left non-degenerate YBE solutions.
- `Papers.arxiv_2512_04215.twistMap`, `Papers.arxiv_2512_04215.IsTwist`,
  `Papers.arxiv_2512_04215.isYBESolution_twistMap_iff`, `Papers.arxiv_2512_04215.leftPerm`,
  `Papers.arxiv_2512_04215.isTwist_leftPerm`, `Papers.arxiv_2512_04215.eq_twistMap_leftPerm`:
  Drinfel'd twist characterization of left non-degenerate solutions
  (Doikou--Rybołowicz--Stefanelli).
- `Papers.arxiv_2512_04215.bijective_iff_bijective_derivedShelfOp`,
  `Papers.arxiv_2512_04215.bijective_iff_exists_rack_derivedShelf`,
  `Papers.arxiv_2512_04215.isRightNondegenerate_and_bijective_iff_of_finite`,
  `Papers.arxiv_2512_04215.isRightNondegenerate_and_bijective_iff_exists_rack_of_finite`: rack
  characterization of bijective left non-degenerate solutions and automatic right non-degeneracy on
  finite sets.
- `Papers.arxiv_2512_04215.exists_nontrivial_twist_rack_witness`: intended-domain non-vacuity
  witness on `Quandle.Dihedral 3`.

## Source correspondence

- `arXiv:2512.04215v2`, Section 1.2 (`Basics on shelves`, lines 454–538):
  - Line 475: `leftMulHom`, `exists_shelf_iff_forall_leftMul_map`.
  - Definition 1.6 (line 478): `rackOfBijectiveLeftMul`, `exists_rack_iff_bijective_leftMul`,
    `quandleOfBijectiveLeftMul`, `exists_quandle_iff_bijective_leftMul_and_fix`.
  - Proposition 1.7 (lines 489–504): `shelfDerivedSol`,
    `isYBESolution_shelfDerivedSol`, `isLeftNondegenerate_shelfDerivedSol`,
    `derivedShelfOp_self_distrib_of_isLeftNondegenerate`, `LndDerivedShelf`,
    `shelfOfLeftNondegenerate`, `leftDerivedSol`,
    `isYBESolution_and_isLeftNondegenerate_leftDerivedSol`.
  - Theorem 1.8 (lines 514–528): `twistMap`, `IsTwist`,
    `isYBESolution_twistMap_iff`, `leftPerm`, `isTwist_leftPerm`, `eq_twistMap_leftPerm`.
  - Proposition 1.9 (lines 532–536):
    `bijective_iff_bijective_derivedShelfOp`, `bijective_iff_exists_rack_derivedShelf`,
    `isRightNondegenerate_and_bijective_iff_of_finite`,
    `isRightNondegenerate_and_bijective_iff_exists_rack_of_finite`.

## Formalization Notes

None in Section 1.2.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2512_04215

open YangBaxter

/-! ### 1. Left Translations, Racks, Quandles, and Shelf Derived Solutions -/

section LeftMulAndRack
variable {X : Type*}

/-- Bundled left-multiplication shelf endomorphism $L_x : X \to_{\triangleright} X$,
$y \mapsto x \triangleright y$, of a shelf $X$ (`arXiv:2512.04215v2`, line 475). -/
def leftMulHom [Shelf X] (x : X) : X →◃ X :=
  { toFun := Shelf.leftMul x, map_act' := Shelf.self_distrib }

lemma leftMulHom_def [Shelf X] (x : X) :
    leftMulHom x = { toFun := Shelf.leftMul x, map_act' := Shelf.self_distrib } := by rfl

@[simp, grind =] theorem leftMulHom_apply [Shelf X] (x y : X) : leftMulHom x y = x ◃ y := by rfl
@[simp] theorem coe_leftMulHom [Shelf X] (x : X) : ⇑(leftMulHom x) = Shelf.leftMul x := by rfl

/-- A binary operation `op : X → X → X` defines a `Shelf` structure on $X$ iff every left
translation `op x` preserves `op` (`arXiv:2512.04215v2`, line 475). -/
theorem exists_shelf_iff_forall_leftMul_map (op : X → X → X) :
    (∃ s : Shelf X, s.act = op) ↔ ∀ x y z : X, op x (op y z) = op (op x y) (op x z) :=
  ⟨fun ⟨s, hs⟩ x y z ↦ hs ▸ @Shelf.self_distrib X s x y z,
    fun h ↦ ⟨{ act := op, self_distrib := fun {x y z} ↦ h x y z }, rfl⟩⟩

/-- Upgrade a `Shelf X` whose left translations `Shelf.leftMul x` are all bijective to a `Rack X`
with the same underlying `Shelf` (`arXiv:2512.04215v2`, Definition 1.6, line 478). -/
@[instance_reducible] noncomputable def rackOfBijectiveLeftMul [Shelf X]
    (hbij : ∀ x : X, Function.Bijective (Shelf.leftMul x)) : Rack X where
  toShelf := ‹Shelf X›
  invAct x := (Equiv.ofBijective (Shelf.leftMul x) (hbij x)).symm
  left_inv x y := (Equiv.ofBijective (Shelf.leftMul x) (hbij x)).left_inv y
  right_inv x y := (Equiv.ofBijective (Shelf.leftMul x) (hbij x)).right_inv y

@[simp] theorem rackOfBijectiveLeftMul_toShelf [Shelf X]
    (hbij : ∀ x : X, Function.Bijective (Shelf.leftMul x)) :
    (rackOfBijectiveLeftMul hbij).toShelf = ‹Shelf X› := by rfl

/-- A shelf $X$ extends to a `Rack` structure with the same `toShelf` iff every left translation
`Shelf.leftMul x` is bijective (`arXiv:2512.04215v2`, Definition 1.6, line 478). -/
theorem exists_rack_iff_bijective_leftMul [Shelf X] :
    (∃ r : Rack X, r.toShelf = ‹Shelf X›) ↔ ∀ x : X, Function.Bijective (Shelf.leftMul x) := by
  refine ⟨fun ⟨r, hr⟩ x ↦ ?_, fun hbij ↦ ⟨rackOfBijectiveLeftMul hbij, rfl⟩⟩
  have hact : Shelf.leftMul x = @Shelf.act X r.toShelf x := by rw [hr]; rfl
  rw [hact]; exact ⟨(r.left_inv x).injective, (r.right_inv x).surjective⟩

/-- Upgrade a `Shelf X` with bijective left translations and $x \triangleright x = x$ to a
`Quandle X` with the same underlying `Shelf` (`arXiv:2512.04215v2`, Definition 1.6, line 478). -/
@[instance_reducible] noncomputable def quandleOfBijectiveLeftMul [Shelf X]
    (hbij : ∀ x : X, Function.Bijective (Shelf.leftMul x))
    (hfix : ∀ x : X, Shelf.leftMul x x = x) : Quandle X :=
  { rackOfBijectiveLeftMul hbij with fix := fun {x} ↦ hfix x }

/-- A shelf $X$ extends to a `Quandle` structure with the same `toShelf` iff every left translation
`Shelf.leftMul x` is bijective and fixes $x$ (`arXiv:2512.04215v2`, Definition 1.6, line 478). -/
theorem exists_quandle_iff_bijective_leftMul_and_fix [Shelf X] :
    (∃ q : Quandle X, q.toShelf = ‹Shelf X›) ↔
      (∀ x : X, Function.Bijective (Shelf.leftMul x)) ∧ (∀ x : X, Shelf.leftMul x x = x) := by
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨exists_rack_iff_bijective_leftMul.mp ⟨q.toRack, hq⟩, fun x ↦ ?_⟩,
    fun ⟨hbij, hfix⟩ ↦ ⟨quandleOfBijectiveLeftMul hbij hfix, rfl⟩⟩
  change (@Shelf.act X ‹Shelf X›) x x = x; rw [← hq]; exact @Quandle.fix X q x

end LeftMulAndRack

section ShelfDerivedSol
variable {X : Type*} [Shelf X]

variable (X) in
/-- The set-theoretic solution $r_\triangleright(x, y) = (y, y \triangleright x)$ associated to a
left shelf $(X, \triangleright)$ (Proposition 1.7, line 492). -/
def shelfDerivedSol (p : X × X) : X × X := (p.2, p.2 ◃ p.1)

variable (X) in
lemma shelfDerivedSol_def (p : X × X) : shelfDerivedSol X p = (p.2, p.2 ◃ p.1) := by rfl

@[simp, grind =] lemma shelfDerivedSol_apply (x y : X) :
    shelfDerivedSol X (x, y) = (y, y ◃ x) := by rfl

/-- Left component maps of `shelfDerivedSol X` are `id`. -/
@[simp, grind =] theorem ybeLeft_shelfDerivedSol (x : X) :
    ybeLeft (shelfDerivedSol X) x = id := by rfl

/-- Right component maps of `shelfDerivedSol X` are the left translations `Shelf.leftMul y`. -/
@[simp, grind =] theorem ybeRight_shelfDerivedSol (y : X) :
    ybeRight (shelfDerivedSol X) y = Shelf.leftMul y := by rfl

variable (X) in
/-- For every shelf $X$, `shelfDerivedSol X` is a YBE solution. -/
theorem isYBESolution_shelfDerivedSol : IsYBESolution (shelfDerivedSol X) :=
  (isYBESolution_iff_y1_y2_y3 (shelfDerivedSol X)).mpr
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ Shelf.self_distrib⟩

variable (X) in
/-- For every shelf $X$, `shelfDerivedSol X` is left non-degenerate. -/
theorem isLeftNondegenerate_shelfDerivedSol : IsLeftNondegenerate (shelfDerivedSol X) :=
  fun _ ↦ Function.bijective_id

end ShelfDerivedSol

/-- On any rack $X$ viewed as a quasi rack, `QuasiRack.derivedMap X` equals `shelfDerivedSol X`. -/
@[simp, grind =] theorem rack_derivedMap_eq_shelfDerivedSol (X : Type*) [Rack X] :
    QuasiRack.derivedMap X = shelfDerivedSol X :=
  funext fun ⟨x, y⟩ ↦ by
    rw [QuasiRack.derivedMap_apply, QuasiRack.leftMulIdem_eq_id_of_rack, id_eq,
      shelfDerivedSol_apply]

/-! ### 2. Proposition 1.7: Left Non-Degenerate Solutions and Derived Shelves -/

private lemma relInv_coe_equiv {Y : Type*} (e : Y ≃ Y) : Function.relInv ⇑e = ⇑e.symm := by
  have hrel : Function.IsRelInv (⇑e) (⇑e.symm) :=
    ⟨funext fun x ↦ by simp, funext fun x ↦ by simp, funext fun x ↦ by simp⟩
  exact hrel.eq_relInv.symm

section LeftNondegenerateDerivedShelf
variable {X : Type*} {r : X × X → X × X}

/-- In a left non-degenerate map $r$, every `Function.relIdem (ybeLeft r x)` equals `id`. -/
theorem relIdem_ybeLeft_of_isLeftNondegenerate (hlnd : IsLeftNondegenerate r) (x : X) :
    Function.relIdem (ybeLeft r x) = id :=
  (Function.HasRelInv.of_bijective (hlnd x)).2.1

/-- Every left non-degenerate Yang--Baxter solution is quasi left non-degenerate. -/
theorem isQuasiLeftNondegenerate_of_isLeftNondegenerate
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) : IsQuasiLeftNondegenerate r :=
  (isQuasiLeftNondegenerate_iff r).mpr
    ⟨hsol, fun x ↦ (Function.HasRelInv.of_bijective (hlnd x)).1,
      fun x _ ↦ by rw [relIdem_ybeLeft_of_isLeftNondegenerate hlnd]; rfl⟩

/-- Every left non-degenerate map automatically satisfies condition (A). -/
theorem condA_of_isLeftNondegenerate (hlnd : IsLeftNondegenerate r) : CondA r :=
  (condA_iff r).mpr fun _ _ ↦ by simp only [relIdem_ybeLeft_of_isLeftNondegenerate hlnd]; rfl

/-- Every left non-degenerate map automatically satisfies condition (B). -/
theorem condB_of_isLeftNondegenerate (hlnd : IsLeftNondegenerate r) : CondB r :=
  (condB_iff r).mpr fun _ _ ↦ by simp only [relIdem_ybeLeft_of_isLeftNondegenerate hlnd, id_eq]

/-- Every left non-degenerate map automatically satisfies condition (C). -/
theorem condC_of_isLeftNondegenerate (hlnd : IsLeftNondegenerate r) : CondC r :=
  (condC_iff r).mpr fun _ _ ↦ by simp only [relIdem_ybeLeft_of_isLeftNondegenerate hlnd]; rfl

private noncomputable def lndPerm (hlnd : IsLeftNondegenerate r) (x : X) : Equiv.Perm X :=
  Equiv.ofBijective (ybeLeft r x) (hlnd x)

private lemma lndPerm_apply (hlnd : IsLeftNondegenerate r) (x y : X) :
    lndPerm hlnd x y = ybeLeft r x y := rfl

private lemma coe_lndPerm_symm (hlnd : IsLeftNondegenerate r) (x : X) :
    ⇑(lndPerm hlnd x).symm = Function.relInv (ybeLeft r x) :=
  (relInv_coe_equiv (lndPerm hlnd x)).symm

private lemma ybeRight_eq_relInv_derivedShelfOp_of_lnd
    (hlnd : IsLeftNondegenerate r) (x y : X) :
    ybeRight r y x =
      Function.relInv (ybeLeft r (ybeLeft r x y)) (derivedShelfOp r (ybeLeft r x y) x) := by
  set u := ybeLeft r x y
  have h1 : Function.relInv (ybeLeft r x) u = y := by
    rw [← coe_lndPerm_symm hlnd x]; exact (lndPerm hlnd x).symm_apply_apply y
  rw [derivedShelfOp_apply, h1, ← coe_lndPerm_symm hlnd u]
  exact ((lndPerm hlnd u).symm_apply_apply _).symm

private lemma ybeLeft_derivedShelfOp_of_lnd
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) (x a b : X) :
    ybeLeft r x (derivedShelfOp r a b) = derivedShelfOp r (ybeLeft r x a) (ybeLeft r x b) := by
  obtain ⟨hy1, hy2, _⟩ := (isYBESolution_iff_y1_y2_y3 r).mp hsol
  let e := lndPerm hlnd
  set u := (e b).symm a
  have hbu : ybeLeft r b u = a := (e b).apply_symm_apply a
  have hu_eq : Function.relInv (ybeLeft r b) a = u := by rw [← coe_lndPerm_symm hlnd b]
  have hinv_u : Function.relInv (ybeLeft r (ybeLeft r x b)) (ybeLeft r x a) =
      ybeLeft r (ybeRight r b x) u := by
    rw [← coe_lndPerm_symm hlnd (ybeLeft r x b)]
    apply (e (ybeLeft r x b)).injective
    rw [(e (ybeLeft r x b)).apply_symm_apply, lndPerm_apply, ← hy1 x b u, hbu]
  calc ybeLeft r x (derivedShelfOp r a b)
      = ybeLeft r (ybeLeft r x a) (ybeLeft r (ybeRight r a x) (ybeRight r u b)) := by
        rw [derivedShelfOp_apply, hu_eq, hy1 x a (ybeRight r u b)]
    _ = ybeLeft r (ybeLeft r x a) (ybeRight r (ybeLeft r (ybeRight r b x) u) (ybeLeft r x b)) := by
        rw [← hbu, hy2 x b u, hbu]
    _ = derivedShelfOp r (ybeLeft r x a) (ybeLeft r x b) := by rw [derivedShelfOp_apply, hinv_u]

private lemma relInv_derivedShelfOp_of_lnd
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) (x a b : X) :
    Function.relInv (ybeLeft r x) (derivedShelfOp r a b) =
      derivedShelfOp r (Function.relInv (ybeLeft r x) a) (Function.relInv (ybeLeft r x) b) := by
  let e := lndPerm hlnd
  rw [← coe_lndPerm_symm hlnd x]; apply (e x).injective
  have ha : ybeLeft r x ((e x).symm a) = a := (e x).apply_symm_apply a
  have hb : ybeLeft r x ((e x).symm b) = b := (e x).apply_symm_apply b
  rw [(e x).apply_symm_apply, lndPerm_apply, ybeLeft_derivedShelfOp_of_lnd hsol hlnd, ha, hb]

/-- For any left non-degenerate Yang--Baxter solution $r$, `derivedShelfOp r` is left
self-distributive (Proposition 1.7, line 501):
$x \triangleright_r (y \triangleright_r z) =
(x \triangleright_r y) \triangleright_r (x \triangleright_r z)$. -/
theorem derivedShelfOp_self_distrib_of_isLeftNondegenerate
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) (x y z : X) :
    derivedShelfOp r x (derivedShelfOp r y z) =
      derivedShelfOp r (derivedShelfOp r x y) (derivedShelfOp r x z) := by
  obtain ⟨hy1, hy2, hy3⟩ := (isYBESolution_iff_y1_y2_y3 r).mp hsol
  let e := lndPerm hlnd
  have he_symm : ∀ u : X, ⇑(e u).symm = Function.relInv (ybeLeft r u) := coe_lndPerm_symm hlnd
  set a := (e z).symm x; set b := (e z).symm y
  set uz := ybeRight r a z; set uy := ybeRight r ((e y).symm x) y
  set vz := ybeRight r b z; set w := ybeRight r ((e b).symm a) b
  have hza : ybeLeft r z a = x := (e z).apply_symm_apply x
  have hzb : ybeLeft r z b = y := (e z).apply_symm_apply y
  have hxy_def : derivedShelfOp r x y = ybeLeft r x uy := by rw [derivedShelfOp_apply, ← he_symm]
  have hxz_def : derivedShelfOp r x z = ybeLeft r x uz := by rw [derivedShelfOp_apply, ← he_symm]
  have hyz_def : derivedShelfOp r y z = ybeLeft r y vz := by rw [derivedShelfOp_apply, ← he_symm]
  have h2_uz : ybeLeft r uz ((e uz).symm uy) = uy := (e uz).apply_symm_apply uy
  have h_inv_xuz : (e (ybeLeft r x uz)).symm (ybeLeft r x uy) =
      ybeLeft r (ybeRight r uz x) ((e uz).symm uy) := by
    apply (e (ybeLeft r x uz)).injective
    rw [(e (ybeLeft r x uz)).apply_symm_apply, lndPerm_apply, ← hy1 x uz ((e uz).symm uy), h2_uz]
  have h_rhs : derivedShelfOp r (derivedShelfOp r x y) (derivedShelfOp r x z) =
      ybeLeft r x (ybeLeft r uy (ybeRight r ((e uz).symm uy) uz)) := by
    rw [hxy_def, hxz_def, derivedShelfOp_apply, ← he_symm, h_inv_xuz,
      ← hy2 x uz ((e uz).symm uy), h2_uz, ← hy1 x uy _]
  have h_inv_yvz : (e (ybeLeft r y vz)).symm x =
      ybeLeft r (ybeRight r vz y) ((e vz).symm ((e y).symm x)) := by
    apply (e (ybeLeft r y vz)).injective
    rw [(e (ybeLeft r y vz)).apply_symm_apply, lndPerm_apply,
      ← hy1 y vz ((e vz).symm ((e y).symm x)),
      show ybeLeft r vz ((e vz).symm ((e y).symm x)) = (e y).symm x from
        (e vz).apply_symm_apply _,
      show ybeLeft r y ((e y).symm x) = x from (e y).apply_symm_apply x]
  have h_lhs : derivedShelfOp r x (derivedShelfOp r y z) =
      ybeLeft r x (ybeLeft r uy (ybeRight r ((e vz).symm ((e y).symm x)) vz)) := by
    have h2 : ybeLeft r vz ((e vz).symm ((e y).symm x)) = (e y).symm x :=
      (e vz).apply_symm_apply _
    rw [hyz_def, derivedShelfOp_apply, ← he_symm, h_inv_yvz,
      ← hy2 y vz ((e vz).symm ((e y).symm x)), h2]
  have h_uz_uy : (e uz).symm uy = w := by
    apply (e uz).injective; apply (e x).injective
    have hl : (e x) ((e uz) ((e uz).symm uy)) = derivedShelfOp r x y := by
      rw [(e uz).apply_symm_apply, lndPerm_apply, hxy_def]
    have hr : (e x) ((e uz) w) = derivedShelfOp r x y := by
      calc (e x) ((e uz) w) = ybeLeft r (ybeLeft r z a) (ybeLeft r uz w) := by rw [hza]; rfl
        _ = ybeLeft r z (ybeLeft r a w) := (hy1 z a w).symm
        _ = ybeLeft r z (derivedShelfOp r a b) := by rw [derivedShelfOp_apply, ← he_symm b]
        _ = derivedShelfOp r x y := by rw [ybeLeft_derivedShelfOp_of_lnd hsol hlnd z a b, hza, hzb]
    exact hl.trans hr.symm
  have h_vz_yx : (e vz).symm ((e y).symm x) = (e b).symm a := by
    apply (e vz).injective; apply (e y).injective
    have hl : (e y) ((e vz) ((e vz).symm ((e y).symm x))) = x := by
      rw [(e vz).apply_symm_apply, (e y).apply_symm_apply]
    have hr : (e y) ((e vz) ((e b).symm a)) = x := by
      change ybeLeft r y (ybeLeft r vz ((e b).symm a)) = x
      rw [← hzb, ← hy1 z b ((e b).symm a),
        show ybeLeft r b ((e b).symm a) = a from (e b).apply_symm_apply a, hza]
    exact hl.trans hr.symm
  have h_hy3 : ybeRight r ((e b).symm a) vz = ybeRight r w uz := by
    have hba : ybeLeft r b ((e b).symm a) = a := (e b).apply_symm_apply a
    have h := hy3 z b ((e b).symm a); rwa [hba] at h
  rw [h_lhs, h_rhs, h_uz_uy, h_vz_yx, h_hy3]

/-- Type wrapper equipping $X$ with the derived shelf structure of a left non-degenerate YBE
solution $(X, r)$ (Proposition 1.7, line 501). -/
@[ext] structure LndDerivedShelf {X : Type*} (r : X × X → X × X) where
  /-- Wraps an element of `X` into `LndDerivedShelf r`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace LndDerivedShelf
variable {r : X × X → X × X}

/-- Canonical bijection between `LndDerivedShelf r` and `X`. -/
def equiv (r : X × X → X × X) : LndDerivedShelf r ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma equiv_def (r : X × X → X × X) :
    equiv r = ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] lemma equiv_apply (x : LndDerivedShelf r) : equiv r x = x.val := by rfl
@[simp, grind =] lemma equiv_symm_apply (x : X) : (equiv r).symm x = ofVal x := by rfl

/-- `LndDerivedShelf r` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (LndDerivedShelf r) :=
  (equiv r).symm.injective.nontrivial

/-- `LndDerivedShelf r` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (LndDerivedShelf r) :=
  Finite.of_equiv X (equiv r).symm

end LndDerivedShelf

/-- Bundled `Shelf` structure on `LndDerivedShelf r` for any left non-degenerate Yang--Baxter
solution $r$ (Proposition 1.7, line 501). -/
@[instance_reducible] noncomputable def shelfOfLeftNondegenerate
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) : Shelf (LndDerivedShelf r) where
  act x y := LndDerivedShelf.ofVal (derivedShelfOp r x.val y.val)
  self_distrib {x y z} :=
    LndDerivedShelf.ext
      (derivedShelfOp_self_distrib_of_isLeftNondegenerate hsol hlnd x.val y.val z.val)

@[simp, grind =] lemma shelfOfLeftNondegenerate_act
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) (x y : LndDerivedShelf r) :
    (shelfOfLeftNondegenerate hsol hlnd).act x y =
      LndDerivedShelf.ofVal (derivedShelfOp r x.val y.val) := by rfl

/-- The (left) derived map $r_{\triangleright_r}(x, y) = (y, y \triangleright_r x)$ associated to a
map $r : X \times X \to X \times X$ (`arXiv:2512.04215v2`, line 504). -/
noncomputable def leftDerivedSol (r : X × X → X × X) (p : X × X) : X × X :=
  (p.2, derivedShelfOp r p.2 p.1)

lemma leftDerivedSol_def (r : X × X → X × X) (p : X × X) :
    leftDerivedSol r p = (p.2, derivedShelfOp r p.2 p.1) := by rfl

@[simp, grind =] lemma leftDerivedSol_apply (r : X × X → X × X) (x y : X) :
    leftDerivedSol r (x, y) = (y, derivedShelfOp r y x) := by rfl

/-- For any left non-degenerate Yang--Baxter solution $r$, its left derived map `leftDerivedSol r`
is a left non-degenerate Yang--Baxter solution (Proposition 1.7, line 504). -/
theorem isYBESolution_and_isLeftNondegenerate_leftDerivedSol
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) :
    IsYBESolution (leftDerivedSol r) ∧ IsLeftNondegenerate (leftDerivedSol r) :=
  ⟨(isYBESolution_iff_y1_y2_y3 (leftDerivedSol r)).mpr
      ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun x y z ↦ derivedShelfOp_self_distrib_of_isLeftNondegenerate hsol hlnd z y x⟩,
    fun _ ↦ Function.bijective_id⟩

end LeftNondegenerateDerivedShelf

/-! ### 3. Theorem 1.8: Drinfel'd Twists and Left Non-Degenerate Solutions -/

section Twists
variable {X : Type*} [Shelf X]

/-- The map $r_\varphi(x, y) =
(\varphi_x(y), \varphi_{\varphi_x(y)}^{-1}(\varphi_x(y) \triangleright x))$ on $X \times X$
associated with a shelf $(X, \triangleright)$ and a family of permutations
$\varphi : X \to \mathrm{Perm}(X)$ (Theorem 1.8, line 518). -/
def twistMap (φ : X → Equiv.Perm X) (p : X × X) : X × X :=
  (φ p.1 p.2, (φ (φ p.1 p.2)).symm (φ p.1 p.2 ◃ p.1))

lemma twistMap_def (φ : X → Equiv.Perm X) (p : X × X) :
    twistMap φ p = (φ p.1 p.2, (φ (φ p.1 p.2)).symm (φ p.1 p.2 ◃ p.1)) := by rfl

@[simp, grind =] lemma twistMap_apply (φ : X → Equiv.Perm X) (x y : X) :
    twistMap φ (x, y) = (φ x y, (φ (φ x y)).symm (φ x y ◃ x)) := by rfl

/-- Left component maps of `twistMap φ` are the permutations `φ x`. -/
@[simp, grind =] theorem ybeLeft_twistMap (φ : X → Equiv.Perm X) (x : X) :
    ybeLeft (twistMap φ) x = ⇑(φ x) := by rfl

/-- Right component maps of `twistMap φ` are
$x \mapsto \varphi_{\varphi_x(y)}^{-1}(\varphi_x(y) \triangleright x)$. -/
@[simp, grind =] theorem ybeRight_twistMap (φ : X → Equiv.Perm X) (y : X) :
    ybeRight (twistMap φ) y = fun x ↦ (φ (φ x y)).symm (φ x y ◃ x) := by rfl

/-- For every family of permutations $\varphi : X \to \mathrm{Perm}(X)$ on a shelf $X$,
`twistMap φ` is left non-degenerate. -/
theorem isLeftNondegenerate_twistMap (φ : X → Equiv.Perm X) : IsLeftNondegenerate (twistMap φ) :=
  fun x ↦ (φ x).bijective

/-- For every family of permutations $\varphi : X \to \mathrm{Perm}(X)$ on a shelf $X$,
`derivedShelfOp (twistMap φ)` recovers the shelf operation `◃`. -/
theorem derivedShelfOp_twistMap (φ : X → Equiv.Perm X) (x y : X) :
    derivedShelfOp (twistMap φ) x y = x ◃ y := by
  simp only [derivedShelfOp_def, ybeLeft_twistMap, ybeRight_twistMap,
    relInv_coe_equiv, Equiv.apply_symm_apply]

/-- A family of permutations $\varphi : X \to \mathrm{Perm}(X)$ on a shelf $(X, \triangleright)$ is
a *Drinfel'd twist* if every $\varphi_x$ is a shelf automorphism and
$\varphi_x \varphi_y = \varphi_{\varphi_x(y)} \varphi_{\varphi_{\varphi_x(y)}^{-1}(\varphi_x(y)
\triangleright x)}$ for all $x, y \in X$ (Theorem 1.8, line 522). -/
def IsTwist (φ : X → Equiv.Perm X) : Prop :=
  (∀ x y z : X, φ x (y ◃ z) = φ x y ◃ φ x z) ∧
    (∀ x y : X, φ x * φ y = φ (φ x y) * φ ((φ (φ x y)).symm (φ x y ◃ x)))

lemma isTwist_def (φ : X → Equiv.Perm X) :
    IsTwist φ = ((∀ x y z : X, φ x (y ◃ z) = φ x y ◃ φ x z) ∧
      (∀ x y : X, φ x * φ y = φ (φ x y) * φ ((φ (φ x y)).symm (φ x y ◃ x)))) := by rfl

@[simp, grind =] lemma isTwist_iff (φ : X → Equiv.Perm X) :
    IsTwist φ ↔ (∀ x y z : X, φ x (y ◃ z) = φ x y ◃ φ x z) ∧
      (∀ x y : X, φ x * φ y = φ (φ x y) * φ ((φ (φ x y)).symm (φ x y ◃ x))) := by rfl

/-- A permutation $\sigma \in \mathrm{Perm}(X)$ preserves `◃` iff it lies in the image of
`ShelfEquiv.toPermHom X : (X ≃◃ X) →* Equiv.Perm X`. -/
theorem perm_map_act_iff_mem_range_toPermHom (σ : Equiv.Perm X) :
    (∀ y z : X, σ (y ◃ z) = σ y ◃ σ z) ↔ σ ∈ (ShelfEquiv.toPermHom X).range :=
  ⟨fun h ↦ ⟨{ toEquiv := σ, map_act' := fun {y z} ↦ h y z }, rfl⟩,
    fun ⟨α, hα⟩ y z ↦ by rw [← hα]; exact α.map_act y z⟩

/-- In any Drinfel'd twist $\varphi$, each $\varphi_x$ lifts to a shelf automorphism in `X ≃◃ X`. -/
def IsTwist.toShelfEquiv {φ : X → Equiv.Perm X} (hφ : IsTwist φ) (x : X) : X ≃◃ X :=
  { toEquiv := φ x, map_act' := fun {y z} ↦ ((isTwist_iff φ).mp hφ).1 x y z }

@[simp, grind =] lemma IsTwist.toShelfEquiv_apply {φ : X → Equiv.Perm X} (hφ : IsTwist φ)
    (x y : X) : hφ.toShelfEquiv x y = φ x y := by rfl

/-- Characterization of Drinfel'd twists: `twistMap φ` is a set-theoretic
Yang--Baxter solution iff `IsTwist φ` holds. -/
theorem isYBESolution_twistMap_iff (φ : X → Equiv.Perm X) :
    IsYBESolution (twistMap φ) ↔ IsTwist φ := by
  rw [isTwist_iff]
  refine ⟨fun hsol ↦ ⟨fun x y z ↦ ?_, fun x y ↦ Equiv.ext fun z ↦
      ((isYBESolution_iff_y1_y2_y3 (twistMap φ)).mp hsol).1 x y z⟩, fun ⟨haut, htw⟩ ↦ ?_⟩
  · simpa only [ybeLeft_twistMap, derivedShelfOp_twistMap] using
      ybeLeft_derivedShelfOp_of_lnd hsol (isLeftNondegenerate_twistMap φ) x y z
  · have hy1 : ∀ x y z : X, φ x (φ y z) = φ (φ x y) (φ ((φ (φ x y)).symm (φ x y ◃ x)) z) :=
      fun x y z ↦ Equiv.congr_fun (htw x y) z
    have hy2 : ∀ x y z : X,
        ybeLeft (twistMap φ)
          (ybeRight (twistMap φ) (ybeLeft (twistMap φ) y z) x) (ybeRight (twistMap φ) z y) =
        ybeRight (twistMap φ)
          (ybeLeft (twistMap φ) (ybeRight (twistMap φ) y x) z) (ybeLeft (twistMap φ) x y) := by
      intro x y z; simp only [ybeLeft_twistMap, ybeRight_twistMap]
      set t := φ y z; set u := φ x y; set v := φ ((φ u).symm (u ◃ x)) z
      have huv : φ u v = φ x t := (hy1 x y z).symm
      apply (φ (φ x t)).injective
      rw [← hy1 x t ((φ t).symm (t ◃ y)), Equiv.apply_symm_apply, huv, Equiv.apply_symm_apply,
        haut x t y]
    refine (isYBESolution_iff_y1_y2_y3 (twistMap φ)).mpr ⟨hy1, hy2, fun x y z ↦ ?_⟩
    have hy2_val : φ ((φ (φ x (φ y z))).symm (φ x (φ y z) ◃ x)) ((φ (φ y z)).symm (φ y z ◃ y)) =
        (φ (φ (φ x y) (φ ((φ (φ x y)).symm (φ x y ◃ x)) z))).symm
          (φ (φ x y) (φ ((φ (φ x y)).symm (φ x y ◃ x)) z) ◃ φ x y) := hy2 x y z
    simp only [ybeLeft_twistMap, ybeRight_twistMap]
    set u := φ x y; set t := φ y z; set w := φ x t
    set q := (φ w).symm (w ◃ x); set s := (φ t).symm (t ◃ y)
    set r_yx := (φ u).symm (u ◃ x); set v := φ r_yx z
    have huv : φ u v = w := (hy1 x y z).symm
    have hqs : φ q s = (φ w).symm (w ◃ u) := by
      simpa only [u, t, w, q, s, r_yx, v, huv] using hy2_val
    set p := (φ w).symm (w ◃ u)
    have hp_eq : φ u * φ v = φ w * φ p := by have h := htw u v; rwa [huv] at h
    apply (φ w * φ p).injective
    have hlhs : (φ w * φ p) ((φ v).symm (v ◃ r_yx)) = w ◃ (u ◃ x) := by
      rw [← hp_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, haut u v r_yx, huv,
        Equiv.apply_symm_apply]
    have hrhs : (φ w * φ p) ((φ (φ q s)).symm (φ q s ◃ q)) = (w ◃ u) ◃ (w ◃ x) := by
      rw [hqs, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, haut w p q,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hlhs, hrhs, Shelf.self_distrib]

/-- The trivial constant twist $\varphi_x = 1$ yields `shelfDerivedSol X`. -/
@[simp, grind =] theorem twistMap_const_one :
    twistMap (fun _ : X ↦ (1 : Equiv.Perm X)) = shelfDerivedSol X := by rfl

/-- On any shelf $X$, the constant identity family $\varphi_x = 1$ satisfies `IsTwist`. -/
theorem isTwist_const_one : IsTwist (fun _ : X ↦ (1 : Equiv.Perm X)) :=
  (isYBESolution_twistMap_iff _).mp (isYBESolution_shelfDerivedSol X)

end Twists

section TwistRealization
variable {X : Type*} {r : X × X → X × X}

/-- Permutation $\varphi_x \in \mathrm{Perm}(\mathrm{LndDerivedShelf}\ r)$ induced by $\lambda_x$
of a left non-degenerate map $r$ (Theorem 1.8, line 527). -/
noncomputable def leftPerm (hlnd : IsLeftNondegenerate r) (x : LndDerivedShelf r) :
    Equiv.Perm (LndDerivedShelf r) :=
  (LndDerivedShelf.equiv r).trans
    ((Equiv.ofBijective (ybeLeft r x.val) (hlnd x.val)).trans (LndDerivedShelf.equiv r).symm)

lemma leftPerm_def (hlnd : IsLeftNondegenerate r) (x : LndDerivedShelf r) :
    leftPerm hlnd x = (LndDerivedShelf.equiv r).trans
      ((Equiv.ofBijective (ybeLeft r x.val) (hlnd x.val)).trans
        (LndDerivedShelf.equiv r).symm) := by rfl

@[simp, grind =] theorem val_leftPerm_apply (hlnd : IsLeftNondegenerate r)
    (x y : LndDerivedShelf r) : (leftPerm hlnd x y).val = ybeLeft r x.val y.val := by rfl

@[simp, grind =] theorem val_leftPerm_symm_apply (hlnd : IsLeftNondegenerate r)
    (x y : LndDerivedShelf r) :
    ((leftPerm hlnd x).symm y).val = Function.relInv (ybeLeft r x.val) y.val := by
  let e : Equiv.Perm X := Equiv.ofBijective (ybeLeft r x.val) (hlnd x.val)
  change e.symm y.val = Function.relInv ⇑e y.val; rw [relInv_coe_equiv e]

/-- Every left non-degenerate Yang--Baxter solution $(X, r)$ is recovered from its derived shelf
`shelfOfLeftNondegenerate hsol hlnd` via `twistMap` applied to `leftPerm hlnd`
(Theorem 1.8, line 527). -/
theorem eq_twistMap_leftPerm (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) (x y : X) :
    r (x, y) =
      ((@twistMap _ (shelfOfLeftNondegenerate hsol hlnd)
          (leftPerm hlnd) (LndDerivedShelf.ofVal x, LndDerivedShelf.ofVal y)).1.val,
        (@twistMap _ (shelfOfLeftNondegenerate hsol hlnd)
          (leftPerm hlnd) (LndDerivedShelf.ofVal x, LndDerivedShelf.ofVal y)).2.val) := by
  let s := shelfOfLeftNondegenerate hsol hlnd
  refine Prod.ext rfl ?_
  change ybeRight r y x =
    ((leftPerm hlnd (leftPerm hlnd (LndDerivedShelf.ofVal x) (LndDerivedShelf.ofVal y))).symm
      (s.act (leftPerm hlnd (LndDerivedShelf.ofVal x) (LndDerivedShelf.ofVal y))
        (LndDerivedShelf.ofVal x))).val
  rw [val_leftPerm_symm_apply, val_leftPerm_apply, shelfOfLeftNondegenerate_act,
    val_leftPerm_apply]
  exact ybeRight_eq_relInv_derivedShelfOp_of_lnd hlnd x y

/-- For any left non-degenerate Yang--Baxter solution $(X, r)$, the family `leftPerm hlnd` is a
Drinfel'd twist on `shelfOfLeftNondegenerate hsol hlnd` (Theorem 1.8, line 527). -/
theorem isTwist_leftPerm (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) :
    @IsTwist _ (shelfOfLeftNondegenerate hsol hlnd) (leftPerm hlnd) := by
  let s := shelfOfLeftNondegenerate hsol hlnd
  refine (@isYBESolution_twistMap_iff _ s (leftPerm hlnd)).mp (isYBESolution_iff_forall _ |>.mpr ?_)
  intro a b c
  have h := (isYBESolution_iff_forall r).mp hsol a.val b.val c.val
  have htw : ∀ x y : LndDerivedShelf r,
      @twistMap _ s (leftPerm hlnd) (x, y) =
        (LndDerivedShelf.ofVal (r (x.val, y.val)).1,
          LndDerivedShelf.ofVal (r (x.val, y.val)).2) := fun x y ↦ by
    have heq := eq_twistMap_leftPerm hsol hlnd x.val y.val
    exact Prod.ext (LndDerivedShelf.ext (congrArg Prod.fst heq).symm)
      (LndDerivedShelf.ext (congrArg Prod.snd heq).symm)
  simp only [map12_apply, map23_apply, htw]; simp only [map12_apply, map23_apply] at h
  exact Prod.ext (LndDerivedShelf.ext (congrArg (fun t : X × X × X ↦ t.1) h))
    (Prod.ext (LndDerivedShelf.ext (congrArg (fun t : X × X × X ↦ t.2.1) h))
      (LndDerivedShelf.ext (congrArg (fun t : X × X × X ↦ t.2.2) h)))

end TwistRealization

/-! ### 4. Proposition 1.9: Bijectivity, Derived Racks, and Finite Right Non-Degeneracy -/

section BijectiveIffRack
variable {X : Type*} {r : X × X → X × X}

/-- A left non-degenerate map $(X, r)$ is bijective iff every left translation of
`derivedShelfOp r` is bijective (Proposition 1.9, line 532). -/
theorem bijective_iff_bijective_derivedShelfOp
    (hlnd : IsLeftNondegenerate r) :
    Function.Bijective r ↔ ∀ x : X, Function.Bijective (derivedShelfOp r x) := by
  let e : X → Equiv.Perm X := lndPerm hlnd
  let E₁ : (X × X) ≃ (X × X) :=
    { toFun := fun p ↦ (p.1, e p.1 p.2), invFun := fun p ↦ (p.1, (e p.1).symm p.2)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl ((e x).symm_apply_apply y)
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl ((e x).apply_symm_apply y) }
  let H : X × X → X × X := fun p ↦ (p.2, derivedShelfOp r p.2 p.1)
  have hcomp : E₁ ∘ r = H ∘ E₁ := funext fun ⟨x, y⟩ ↦ Prod.ext rfl <| by
    change e (ybeLeft r x y) (ybeRight r y x) = derivedShelfOp r (ybeLeft r x y) x
    rw [ybeRight_eq_relInv_derivedShelfOp_of_lnd hlnd x y, ← coe_lndPerm_symm hlnd]
    exact (e (ybeLeft r x y)).apply_symm_apply _
  have hbij_r_iff_H : Function.Bijective r ↔ Function.Bijective H := by
    rw [← E₁.bijective.of_comp_iff' r, hcomp]
    exact ⟨fun h ↦ (Function.Bijective.of_comp_iff H E₁.bijective).mp h,
      fun h ↦ h.comp E₁.bijective⟩
  rw [hbij_r_iff_H]
  refine ⟨fun hH u ↦ ⟨fun x₁ x₂ hx ↦
      congrArg Prod.fst (hH.1 (Prod.ext rfl hx : H (x₁, u) = H (x₂, u))), fun w ↦ ?_⟩,
    fun hOp ↦ ⟨fun ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h ↦ ?_, fun ⟨u, w⟩ ↦ ?_⟩⟩
  · obtain ⟨⟨x, _⟩, hxu⟩ := hH.2 (u, w); obtain ⟨rfl, hw⟩ := Prod.mk.inj hxu; exact ⟨x, hw⟩
  · obtain ⟨rfl, hx⟩ := Prod.mk.inj h; exact Prod.ext ((hOp u₁).1 hx) rfl
  · obtain ⟨x, hx⟩ := (hOp u).2 w; exact ⟨(x, u), Prod.ext rfl hx⟩

/-- Bundled rack form: a left non-degenerate YBE solution $(X, r)$ is
bijective iff `shelfOfLeftNondegenerate hsol hlnd` extends to a `Rack`. -/
theorem bijective_iff_exists_rack_derivedShelf
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) :
    Function.Bijective r ↔
      ∃ inst : Rack (LndDerivedShelf r), inst.toShelf = shelfOfLeftNondegenerate hsol hlnd := by
  let s := shelfOfLeftNondegenerate hsol hlnd
  rw [bijective_iff_bijective_derivedShelfOp hlnd, @exists_rack_iff_bijective_leftMul _ s]
  refine ⟨fun h x ↦ ⟨fun y₁ y₂ hy ↦
      LndDerivedShelf.ext ((h x.val).1 (congrArg LndDerivedShelf.val hy)), fun z ↦ ?_⟩,
    fun h x ↦ ⟨fun y₁ y₂ hy ↦ congrArg LndDerivedShelf.val
      ((h (LndDerivedShelf.ofVal x)).1 (LndDerivedShelf.ext hy)), fun z ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := (h x.val).2 z.val; exact ⟨LndDerivedShelf.ofVal y, LndDerivedShelf.ext hy⟩
  · obtain ⟨y, hy⟩ := (h (LndDerivedShelf.ofVal x)).2 (LndDerivedShelf.ofVal z)
    exact ⟨y.val, congrArg LndDerivedShelf.val hy⟩

/-- On a finite set $X$, a left non-degenerate Yang--Baxter solution $(X, r)$ is both right
non-degenerate and bijective iff every left translation of `derivedShelfOp r` is bijective
(`arXiv:2512.04215v2`, line 536). -/
theorem isRightNondegenerate_and_bijective_iff_of_finite [Finite X]
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) :
    (IsRightNondegenerate r ∧ Function.Bijective r) ↔
      ∀ x : X, Function.Bijective (derivedShelfOp r x) := by
  refine ⟨fun ⟨_, hbij⟩ ↦ (bijective_iff_bijective_derivedShelfOp hlnd).mp hbij,
    fun hOp ↦ ⟨fun y ↦ ?_, (bijective_iff_bijective_derivedShelfOp hlnd).mpr hOp⟩⟩
  let e : X → Equiv.Perm X := lndPerm hlnd; let σ : X → Equiv.Perm X := fun x ↦ (e x).symm
  have hσ_relInv : ∀ x : X, ⇑(σ x) = Function.relInv (ybeLeft r x) := coe_lndPerm_symm hlnd
  let q : X → X := fun x ↦ σ x x
  let ψ : X → X → X := fun u x ↦ σ u (derivedShelfOp r u x)
  have hψ_bij : ∀ u : X, Function.Bijective (ψ u) := fun u ↦ (σ u).bijective.comp (hOp u)
  have hrho_eq : ∀ a b : X, ybeRight r b a = ψ (ybeLeft r a b) a := fun a b ↦ by
    rw [ybeRight_eq_relInv_derivedShelfOp_of_lnd hlnd a b, ← hσ_relInv]
  have hy1 := ((isYBESolution_iff_y1_y2_y3 r).mp hsol).1
  have hy1_inv : ∀ a b t : X, σ b (σ a t) = σ (ybeRight r b a) (σ (ybeLeft r a b) t) := by
    intro a b t
    have hinv := congrArg Inv.inv (Equiv.ext fun v ↦ hy1 a b v :
      e a * e b = e (ybeLeft r a b) * e (ybeRight r b a))
    rw [mul_inv_rev, mul_inv_rev] at hinv; exact Equiv.congr_fun hinv t
  have hq_step : ∀ a t : X, q (σ a t) = σ (ψ t a) (q t) := fun a t ↦ by
    have h := hy1_inv a (σ a t) t
    have he_app : ybeLeft r a (σ a t) = t := (e a).apply_symm_apply t
    rw [hrho_eq a (σ a t), he_app] at h; exact h
  have hq_maps : ∀ z : X, ∀ w ∈ Set.range q, σ z w ∈ Set.range q := by
    rintro z _ ⟨t, rfl⟩; obtain ⟨a, ha⟩ := (hψ_bij t).2 z
    exact ⟨σ a t, by rw [← ha]; exact hq_step a t⟩
  have hq_surj : Function.Surjective q := fun z ↦ by
    let f : Set.range q → Set.range q := fun w ↦ ⟨σ z w.1, hq_maps z w.1 w.2⟩
    have hf_inj : Function.Injective f :=
      fun w₁ w₂ hw ↦ Subtype.ext ((σ z).injective (congrArg Subtype.val hw))
    obtain ⟨⟨w, hw⟩, hzw⟩ := Finite.injective_iff_surjective.mp hf_inj ⟨q z, ⟨z, rfl⟩⟩
    have hwz : w = z := (σ z).injective (congrArg Subtype.val hzw)
    exact hwz ▸ hw
  have hq_bij : Function.Bijective q := Finite.surjective_iff_bijective.mp hq_surj
  have hq_intertwine : q ∘ ybeRight r y = ψ y ∘ q := funext fun x ↦ by
    simp only [Function.comp_apply]
    set u := ybeLeft r x y; set t := derivedShelfOp r u x
    have ht_eq : t = ybeLeft r u (ybeRight r y x) := by
      have hr_yx := ybeRight_eq_relInv_derivedShelfOp_of_lnd hlnd x y
      rw [← hσ_relInv u] at hr_yx; change t = e u (ybeRight r y x)
      rw [hr_yx, (e u).apply_symm_apply]
    have hlhs : σ (ybeRight r y x) (σ u t) = q (ybeRight r y x) := by
      rw [ht_eq]; change σ (ybeRight r y x) ((e u).symm (e u (ybeRight r y x))) = _
      rw [(e u).symm_apply_apply]
    have hrhs : σ x t = derivedShelfOp r y (q x) := by
      have hhom := relInv_derivedShelfOp_of_lnd hsol hlnd x u x
      rw [← hσ_relInv x] at hhom
      have hux : σ x u = y := (e x).symm_apply_apply y
      change σ x (derivedShelfOp r u x) = _; rw [hhom, hux]
    rw [← hlhs, ← hy1_inv x y t, hrhs]
  exact (hq_bij.of_comp_iff' (ybeRight r y)).mp (hq_intertwine ▸ (hψ_bij y).comp hq_bij)

/-- Bundled rack form on finite sets: for `[Finite X]`, a left non-degenerate Yang--Baxter
solution $(X, r)$ is right non-degenerate and bijective iff its derived shelf
`shelfOfLeftNondegenerate hsol hlnd` extends to a `Rack` (`arXiv:2512.04215v2`, line 536). -/
theorem isRightNondegenerate_and_bijective_iff_exists_rack_of_finite [Finite X]
    (hsol : IsYBESolution r) (hlnd : IsLeftNondegenerate r) :
    (IsRightNondegenerate r ∧ Function.Bijective r) ↔
      ∃ inst : Rack (LndDerivedShelf r), inst.toShelf = shelfOfLeftNondegenerate hsol hlnd :=
  (isRightNondegenerate_and_bijective_iff_of_finite hsol hlnd).trans
    ((bijective_iff_bijective_derivedShelfOp hlnd).symm.trans
      (bijective_iff_exists_rack_derivedShelf hsol hlnd))

end BijectiveIffRack

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section SanityWitness

/-- Non-degenerate intended-domain witness on `Quandle.Dihedral 3`: a finite connected non-trivial
quandle of order $3$ whose shelf solution `shelfDerivedSol` is realized via `twistMap`, is both
left and right non-degenerate and bijective, and is not involutive. -/
theorem exists_nontrivial_twist_rack_witness :
    ∃ (X : Type) (_ : Quandle X) (_ : Finite X) (φ : X → Equiv.Perm X),
      Nontrivial X ∧ (∃ x y : X, x ◃ y ≠ y) ∧
      IsTwist φ ∧ twistMap φ = shelfDerivedSol X ∧
      IsLeftNondegenerate (shelfDerivedSol X) ∧ IsRightNondegenerate (shelfDerivedSol X) ∧
      Function.Bijective (shelfDerivedSol X) ∧ ¬ IsInvolutiveYBESolution (shelfDerivedSol X) := by
  let X := Quandle.Dihedral 3
  have hnt : Nontrivial X := ⟨⟨Quandle.Dihedral.ofZMod 0, Quandle.Dihedral.ofZMod 1, by decide⟩⟩
  have hsol := isYBESolution_shelfDerivedSol X
  have hlnd := isLeftNondegenerate_shelfDerivedSol X
  have hOp : ∀ x : X, Function.Bijective (derivedShelfOp (shelfDerivedSol X) x) := fun x ↦ by
    have heq : derivedShelfOp (shelfDerivedSol X) x = Shelf.leftMul x := by
      rw [← twistMap_const_one]; exact funext (derivedShelfOp_twistMap _ x)
    rw [heq]; exact (Rack.act' x).bijective
  obtain ⟨hrnd, hbij⟩ := (isRightNondegenerate_and_bijective_iff_of_finite hsol hlnd).mpr hOp
  refine ⟨X, inferInstance, inferInstance, fun _ ↦ 1, hnt,
    ⟨Quandle.Dihedral.ofZMod 0, Quandle.Dihedral.ofZMod 1, fun h ↦ by
      have hv := congrArg Quandle.Dihedral.toZMod h
      simp only [Quandle.Dihedral.toZMod_ofZMod] at hv; revert hv; decide⟩,
    isTwist_const_one, twistMap_const_one, hlnd, hrnd, hbij, fun hinv ↦ ?_⟩
  have hv := congrArg (Quandle.Dihedral.toZMod ∘ Prod.fst)
    (hinv.2 (Quandle.Dihedral.ofZMod 0, Quandle.Dihedral.ofZMod 1))
  simp only [Function.comp_apply, shelfDerivedSol_apply, Quandle.Dihedral.toZMod_ofZMod] at hv
  revert hv; decide

end SanityWitness

end Papers.arxiv_2512_04215
