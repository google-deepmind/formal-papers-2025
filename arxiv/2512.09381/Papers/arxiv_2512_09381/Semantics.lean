module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames

/-!
# Kripke Semantics, Product Logics, Frame Correspondence, and Splitting (`arXiv:2512.09381`)

Relational Kripke semantics for the bimodal monadic modal language $\mathcal{L}_{\Diamond\exists}$
on 2-frames (`TwoFrame`) and unimodal Kripke frames (`KripkeFrame`), soundness of the normal
monadic and unimodal Hilbert calculi, semantic bridges for `toMonadicBox` and `toMonadicAll`,
universe lifting preserving frame validity, product logics $\mathbf{L} \times \mathbf{S5}$ and
product matching, validity preservation under surjective p-morphisms, frame correspondence for
$\mathbf{S5}$, $\mathrm{com}^l$, $\mathrm{com}^r$, $\mathrm{T}$, $4$, $\mathrm{GL}$,
$\mathrm{Grz}$, bounded-depth formulas $bd_n$, $\neg \Diamond^n \top$, the Casari formula
(characterizing clean $E$-clusters on $\mathbf{MGrz}$-frames), failure of product matching for
$\mathbf{Grz} \times \mathbf{S5}$ and $\mathbf{Grz}[n] \times \mathbf{S5}$ ($n \ge 2$), and
semantic equivalence of the splitting translation $(-)^+$ with reflexivization.

## Main declarations

- `Formula.Satisfies`, `Formula.truthSet`,
  `Formula.satisfies_subst`, `Formula.ValidOnFrame`,
  `TwoFrame.Validates`, `TwoFrame.SoundFor`,
  `Derives.validOnFrame`.
- `unimodalValidOnFrame`, `KripkeFrame.Validates`,
  `UnimodalDerives.validOnFrame`, `satisfies_toMonadicBox_iff`,
  `validOnFrame_toMonadicBox_iff`, `satisfies_toMonadicAll_iff`,
  `KripkeFrame.ulift`, `TwoFrame.ulift`,
  `IsKripkeComplete`.
- `productLogic`, `IsProductMatching`,
  `productLogic_mono`, `monadicBarcanExt_subset_productLogic`.
- `KripkeFrame.IsPMorphism.frameValid_of_surjective`,
  `TwoFrame.IsPMorphism.validOnFrame_of_surjective`.
- `validOnFrame_S5AllAxioms`, `validOnFrame_comL_iff`,
  `validOnFrame_comR_iff`, `validOnFrame_axT_iff`,
  `validOnFrame_ax4_iff`, `validOnFrame_axGL_iff`,
  `validOnFrame_axGrz_iff`.
- `frameValid_unimodalBd_iff`, `validOnFrame_bd_iff`,
  `frameValid_unimodalNegDiaIterTop_iff`,
  `kripkeFrame_validates_K4_negDiaIterTop_iff`,
  `kripkeFrame_validates_GL_withDepth_iff`.
- `validOnFrame_casariFormula_iff`,
  `validOnFrame_casariFormula_of_prod`,
  `not_validOnFrame_casariFormula_dirtyCluster`,
  `not_isProductMatching_grz`,
  `not_isProductMatching_grz_withDepth`.
- `Formula.satisfies_splitTrans_iff_refl`,
  `Formula.validOnFrame_splitTrans_iff_refl`.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`:

- Section 2 (`\label{sec2}`, lines 305–442): Kripke semantics on 2-frames,
  product logics (`productLogic`), product matching (`IsProductMatching`), universal inclusion
  (`monadicBarcanExt_subset_productLogic`), frame correspondence for $\mathrm{com}^l$,
  $\mathrm{com}^r$, $\mathrm{Grz}$, $\mathrm{GL}$, and bounded-depth formulas $bd_n$
  (`validOnFrame_bd_iff`).
- Section 3 (`\label{sec3}`, lines 521–587, 680–740): Casari formula correspondence
  (`validOnFrame_casariFormula_iff`), non-product-matching for $\mathbf{Grz}$ and
  $\mathbf{Grz}[n]$ ($n \ge 2$) (`not_isProductMatching_grz`,
  `not_isProductMatching_grz_withDepth`), $\neg \Diamond^n \top$ correspondence
  (`frameValid_unimodalNegDiaIterTop_iff`), splitting translation semantics
  (`Formula.validOnFrame_splitTrans_iff_refl`), and p-morphism validity preservation
  (`TwoFrame.IsPMorphism.validOnFrame_of_surjective`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

universe u v w

/-! ### Kripke Semantics on 2-Frames, Substitution, Validity, and Soundness -/

namespace Formula

section Semantics
variable {P : Type v} {Q : Type w}

/-- Kripke satisfaction $x \models_v \varphi$ of a bimodal monadic formula on a 2-frame `F`. -/
def Satisfies (F : TwoFrame.{u}) (v : P → Set F.World) : F.World → Formula P → Prop
  | x, .var p => x ∈ v p
  | _, .bot => False
  | x, .imp φ ψ => φ.Satisfies F v x → ψ.Satisfies F v x
  | x, .box φ => ∀ y : F.World, F.R x y → φ.Satisfies F v y
  | x, .all φ => ∀ y : F.World, F.E x y → φ.Satisfies F v y

/-- Definitional case-split equation for `Formula.Satisfies`. -/
lemma satisfies_def (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World) (φ : Formula P) :
    φ.Satisfies F v x = match φ with
      | .var p => x ∈ v p | .bot => False
      | .imp ψ χ => ψ.Satisfies F v x → χ.Satisfies F v x
      | .box ψ => ∀ y : F.World, F.R x y → ψ.Satisfies F v y
      | .all ψ => ∀ y : F.World, F.E x y → ψ.Satisfies F v y := by cases φ <;> rfl
@[simp, grind =] lemma satisfies_var (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (p : P) : (var p).Satisfies F v x ↔ x ∈ v p := Iff.rfl
@[simp] lemma satisfies_bot (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World) :
    ¬ (bot : Formula P).Satisfies F v x := id
@[simp, grind =] lemma satisfies_imp (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ ψ : Formula P) : (φ.imp ψ).Satisfies F v x ↔ (φ.Satisfies F v x → ψ.Satisfies F v x) :=
  Iff.rfl
@[simp, grind =] lemma satisfies_box (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : Formula P) : (box φ).Satisfies F v x ↔ ∀ y : F.World, F.R x y → φ.Satisfies F v y :=
  Iff.rfl
@[simp, grind =] lemma satisfies_all (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : Formula P) : (all φ).Satisfies F v x ↔ ∀ y : F.World, F.E x y → φ.Satisfies F v y :=
  Iff.rfl
@[simp, grind =] lemma satisfies_neg (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : Formula P) : φ.neg.Satisfies F v x ↔ ¬ φ.Satisfies F v x := by
  rw [neg_def, satisfies_imp]; exact ⟨fun h hφ ↦ h hφ, fun h hφ ↦ False.elim (h hφ)⟩
@[simp] lemma satisfies_top (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World) :
    (top : Formula P).Satisfies F v x := by
  rw [top_def, satisfies_neg]; exact satisfies_bot F v x
@[simp, grind =] lemma satisfies_or (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ ψ : Formula P) : (φ.or ψ).Satisfies F v x ↔ φ.Satisfies F v x ∨ ψ.Satisfies F v x := by
  classical rw [or_def, satisfies_imp, satisfies_neg]; tauto
@[simp, grind =] lemma satisfies_and (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ ψ : Formula P) : (φ.and ψ).Satisfies F v x ↔ φ.Satisfies F v x ∧ ψ.Satisfies F v x := by
  classical rw [and_def, satisfies_neg, satisfies_imp, satisfies_neg]; tauto
@[simp, grind =] lemma satisfies_iff (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ ψ : Formula P) : (φ.iff ψ).Satisfies F v x ↔ (φ.Satisfies F v x ↔ ψ.Satisfies F v x) := by
  rw [iff_def, satisfies_and, satisfies_imp, satisfies_imp]; exact iff_iff_implies_and_implies.symm
@[simp, grind =] lemma satisfies_dia (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : Formula P) : φ.dia.Satisfies F v x ↔ ∃ y : F.World, F.R x y ∧ φ.Satisfies F v y := by
  classical rw [dia_def, satisfies_neg, satisfies_box]; push Not; simp only [satisfies_neg, not_not]
@[simp, grind =] lemma satisfies_ex (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : Formula P) : φ.ex.Satisfies F v x ↔ ∃ y : F.World, F.E x y ∧ φ.Satisfies F v y := by
  classical rw [ex_def, satisfies_neg, satisfies_all]; push Not; simp only [satisfies_neg, not_not]
@[simp, grind =] lemma satisfies_boxPlus (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : Formula P) :
    φ.boxPlus.Satisfies F v x ↔ φ.Satisfies F v x ∧ ∀ y : F.World, F.R x y → φ.Satisfies F v y := by
  rw [boxPlus_def, satisfies_and, satisfies_box]
@[simp, grind =] lemma satisfies_diaPlus (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : Formula P) :
    φ.diaPlus.Satisfies F v x ↔ φ.Satisfies F v x ∨ ∃ y : F.World, F.R x y ∧ φ.Satisfies F v y := by
  rw [diaPlus_def, satisfies_or, satisfies_dia]
@[simp, grind =] lemma satisfies_boxIter (F : TwoFrame.{u}) (v : P → Set F.World) (n : ℕ)
    (x : F.World) (φ : Formula P) : (boxIter n φ).Satisfies F v x ↔
      ∀ y : F.World, F.toKripkeFrame.relIter n x y → φ.Satisfies F v y := by
  induction n generalizing x with
  | zero => exact ⟨fun hx _ hxy ↦ hxy ▸ hx, fun h ↦ h x rfl⟩
  | succ n ih =>
    simp only [boxIter_succ, satisfies_box, ih]
    exact ⟨fun h y ⟨z, hxz, hzy⟩ ↦ h z hxz y hzy, fun h z hxz y hzy ↦ h y ⟨z, hxz, hzy⟩⟩
@[simp, grind =] lemma satisfies_diaIter (F : TwoFrame.{u}) (v : P → Set F.World) (n : ℕ)
    (x : F.World) (φ : Formula P) : (diaIter n φ).Satisfies F v x ↔
      ∃ y : F.World, F.toKripkeFrame.relIter n x y ∧ φ.Satisfies F v y := by
  induction n generalizing x with
  | zero => exact ⟨fun hx ↦ ⟨x, rfl, hx⟩, fun ⟨_, hxy, hy⟩ ↦ hxy.symm ▸ hy⟩
  | succ n ih =>
    simp only [diaIter_succ, satisfies_dia, ih]
    exact ⟨fun ⟨z, hxz, y, hzy, hy⟩ ↦ ⟨y, ⟨z, hxz, hzy⟩, hy⟩,
      fun ⟨y, ⟨z, hxz, hzy⟩, hy⟩ ↦ ⟨z, hxz, y, hzy, hy⟩⟩
@[simp, grind =] lemma satisfies_conjList (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (l : List (Formula P)) :
    (conjList l).Satisfies F v x ↔ ∀ φ ∈ l, φ.Satisfies F v x := by
  induction l <;> simp [*]
@[simp, grind =] lemma satisfies_disjList (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (l : List (Formula P)) :
    (disjList l).Satisfies F v x ↔ ∃ φ ∈ l, φ.Satisfies F v x := by
  induction l <;> simp [*]

/-- Truth set $\{w \in F.\mathrm{World} \mid w \models_v \varphi\}$ of a formula on a 2-frame. -/
def truthSet (F : TwoFrame.{u}) (v : P → Set F.World) (φ : Formula P) : Set F.World :=
  {w | φ.Satisfies F v w}

/-- Definitional expansion of `Formula.truthSet`. -/
lemma truthSet_def (F : TwoFrame.{u}) (v : P → Set F.World) (φ : Formula P) :
    φ.truthSet F v = {w | φ.Satisfies F v w} := rfl

@[simp, grind =] lemma mem_truthSet_iff {F : TwoFrame.{u}} {v : P → Set F.World} {w : F.World}
    {φ : Formula P} : w ∈ φ.truthSet F v ↔ φ.Satisfies F v w := Iff.rfl

/-- Substitution lemma for Kripke satisfaction on 2-frames. -/
theorem satisfies_subst (F : TwoFrame.{u}) (v : Q → Set F.World) (σ : P → Formula Q)
    (x : F.World) (φ : Formula P) :
    (φ.subst σ).Satisfies F v x ↔ φ.Satisfies F (fun p ↦ (σ p).truthSet F v) x := by
  induction φ generalizing x with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp only [subst_imp, satisfies_imp, ih₁, ih₂]
  | box _ ih => simp only [subst_box, satisfies_box, ih]
  | all _ ih => simp only [subst_all, satisfies_all, ih]

/-- Satisfaction under variable renaming `Formula.map` coincides with precomposed valuation. -/
theorem satisfies_map (F : TwoFrame.{u}) (v : Q → Set F.World) (f : P → Q)
    (x : F.World) (φ : Formula P) :
    (φ.map f).Satisfies F v x ↔ φ.Satisfies F (v ∘ f) x := by
  rw [← subst_eq_map, satisfies_subst]
  rfl

/-- Coincidence lemma for Kripke satisfaction: valuations agreeing on `φ.vars` agree on `φ`. -/
theorem satisfies_congr_vars [DecidableEq P] (F : TwoFrame.{u}) {v₁ v₂ : P → Set F.World}
    {φ : Formula P} (h : ∀ p ∈ φ.vars, v₁ p = v₂ p) (x : F.World) :
    φ.Satisfies F v₁ x ↔ φ.Satisfies F v₂ x := by
  induction φ generalizing x with
  | var p => simp [h p (by simp)]
  | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [satisfies_imp]
    rw [ih₁ (fun p hp ↦ h p (by simp [hp])) x, ih₂ (fun p hp ↦ h p (by simp [hp])) x]
  | box _ ih =>
    simp only [satisfies_box]
    exact forall₂_congr fun y _ ↦ ih h y
  | all _ ih =>
    simp only [satisfies_all]
    exact forall₂_congr fun y _ ↦ ih h y

/-- Frame validity $F \models \varphi$: satisfaction at all worlds under all valuations. -/
def ValidOnFrame (F : TwoFrame.{u}) (φ : Formula P) : Prop :=
  ∀ (v : P → Set F.World) (x : F.World), φ.Satisfies F v x

/-- Definitional expansion of `Formula.ValidOnFrame`. -/
lemma validOnFrame_def (F : TwoFrame.{u}) (φ : Formula P) :
    φ.ValidOnFrame F = ∀ (v : P → Set F.World) (x : F.World), φ.Satisfies F v x := rfl

@[simp, grind =] theorem validOnFrame_iff {F : TwoFrame.{u}} {φ : Formula P} :
    φ.ValidOnFrame F ↔ ∀ (v : P → Set F.World) (x : F.World), φ.Satisfies F v x := Iff.rfl

end Semantics
end Formula

namespace TwoFrame

/-- A 2-frame `F` validates a set of formulas `L` (i.e., `F` is an `L`-frame). -/
def Validates (F : TwoFrame.{u}) (L : Set (Formula ℕ)) : Prop := ∀ φ ∈ L, φ.ValidOnFrame F
lemma validates_def (F : TwoFrame.{u}) (L : Set (Formula ℕ)) :
    F.Validates L = ∀ φ ∈ L, φ.ValidOnFrame F := rfl
@[simp, grind =] theorem validates_iff {F : TwoFrame.{u}} {L : Set (Formula ℕ)} :
    F.Validates L ↔ ∀ φ ∈ L, φ.ValidOnFrame F := Iff.rfl

/-- A 2-frame `F` is sound for an axiom set `A` if every `Derives A`-theorem is valid on `F`. -/
def SoundFor (F : TwoFrame.{u}) (A : Set (Formula ℕ)) : Prop :=
  ∀ φ : Formula ℕ, Derives A φ → φ.ValidOnFrame F
lemma soundFor_def (F : TwoFrame.{u}) (A : Set (Formula ℕ)) :
    F.SoundFor A = ∀ φ : Formula ℕ, Derives A φ → φ.ValidOnFrame F := rfl
theorem soundFor_iff {F : TwoFrame.{u}} {A : Set (Formula ℕ)} :
    F.SoundFor A ↔ ∀ φ : Formula ℕ, Derives A φ → φ.ValidOnFrame F := Iff.rfl

end TwoFrame

/-- Soundness of the normal monadic Hilbert calculus `Derives` on 2-frames. -/
theorem Derives.validOnFrame {F : TwoFrame.{u}} {A : Set (Formula ℕ)}
    (hA : F.Validates A) {φ : Formula ℕ} (hd : Derives A φ) : φ.ValidOnFrame F := by
  induction hd with
  | ax h => exact hA _ h
  | k _ _ => exact fun _ _ hφ _ ↦ hφ
  | s _ _ _ => exact fun _ _ h₁ h₂ hφ ↦ h₁ hφ (h₂ hφ)
  | dne _ =>
    intro v x h
    classical
    by_contra hnot
    exact h hnot
  | boxK _ _ => exact fun _ _ h₁ h₂ y hxy ↦ h₁ y hxy (h₂ y hxy)
  | allK _ _ => exact fun _ _ h₁ h₂ y hxy ↦ h₁ y hxy (h₂ y hxy)
  | mp _ _ ih₁ ih₂ => exact fun v x ↦ ih₁ v x (ih₂ v x)
  | subst σ _ ih =>
    intro v x
    rw [Formula.satisfies_subst]
    exact ih _ x
  | necBox _ ih => exact fun v _ y _ ↦ ih v y
  | necAll _ ih => exact fun v _ y _ ↦ ih v y

namespace TwoFrame

/-- A 2-frame is sound for `A` iff it validates `A`. -/
theorem soundFor_iff_validates {F : TwoFrame.{u}} {A : Set (Formula ℕ)} :
    F.SoundFor A ↔ F.Validates A :=
  ⟨fun h φ hφ ↦ h φ (.ax hφ), fun h _ hd ↦ hd.validOnFrame h⟩

/-- A 2-frame validates `NormalLogic A` iff it validates `A`. -/
theorem validates_normalLogic_iff {F : TwoFrame.{u}} {A : Set (Formula ℕ)} :
    F.Validates (NormalLogic A) ↔ F.Validates A :=
  ⟨fun h φ hφ ↦ h φ (.ax hφ), fun h _ hd ↦ hd.validOnFrame h⟩

end TwoFrame

/-! ### Unimodal Kripke Semantics, Embeddings, Universe Lifting, and Completeness -/

section UnimodalSemantics
variable {P : Type v} {Q : Type w}

/-- Frame validity of a unimodal formula on a `KripkeFrame`. -/
def unimodalValidOnFrame (F : KripkeFrame.{u}) (φ : UnimodalFormula P) : Prop :=
  UnimodalFormula.FrameValid F.rel φ
lemma unimodalValidOnFrame_def (F : KripkeFrame.{u}) (φ : UnimodalFormula P) :
    unimodalValidOnFrame F φ = UnimodalFormula.FrameValid F.rel φ := rfl
@[simp, grind =] theorem unimodalValidOnFrame_iff {F : KripkeFrame.{u}} {φ : UnimodalFormula P} :
    unimodalValidOnFrame F φ ↔ UnimodalFormula.FrameValid F.rel φ := Iff.rfl

/-- Substitution lemma for unimodal Kripke satisfaction. -/
theorem satisfies_unimodalSubst {W : Type u} (R : W → W → Prop) (v : Q → Set W)
    (σ : P → UnimodalFormula Q) (x : W) (φ : UnimodalFormula P) :
    UnimodalFormula.satisfies R v x (unimodalSubst σ φ) ↔
      UnimodalFormula.satisfies R (fun p ↦ UnimodalFormula.truthSet R v (σ p)) x φ := by
  induction φ generalizing x with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => simp only [unimodalSubst_imp, UnimodalFormula.satisfies_imp, ih₁, ih₂]
  | box _ ih => simp only [unimodalSubst_box, UnimodalFormula.satisfies_box, ih]

/-- Bridge between `KripkeFrame.relIter` and `_root_.KripkeFrame.relIter`. -/
theorem kripkeFrame_relIter_iff (F : KripkeFrame.{u}) (n : ℕ) (x y : F.World) :
    F.relIter n x y ↔ _root_.KripkeFrame.relIter F.rel n x y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [KripkeFrame.relIter_succ, _root_.KripkeFrame.relIter_succ]
    exact exists_congr fun z ↦ and_congr_right fun _ ↦ ih z

/-- Semantic bridge for `toMonadicBox`: satisfaction agrees with unimodal satisfaction on `F.R`. -/
theorem satisfies_toMonadicBox_iff (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : UnimodalFormula P) :
    (toMonadicBox φ).Satisfies F v x ↔ UnimodalFormula.satisfies F.R v x φ := by
  induction φ generalizing x with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [toMonadicBox_imp, Formula.satisfies_imp, UnimodalFormula.satisfies_imp, ih₁, ih₂]
  | box _ ih =>
    simp only [toMonadicBox_box, Formula.satisfies_box, UnimodalFormula.satisfies_box, ih]

/-- Frame validity of `toMonadicBox φ` on a 2-frame agrees with unimodal validity on `F.R`. -/
theorem validOnFrame_toMonadicBox_iff (F : TwoFrame.{u}) (φ : UnimodalFormula P) :
    (toMonadicBox φ).ValidOnFrame F ↔ UnimodalFormula.FrameValid F.R φ := by
  simp only [Formula.validOnFrame_iff, UnimodalFormula.frameValid_iff, satisfies_toMonadicBox_iff]

/-- Semantic bridge for `toMonadicAll`: satisfaction agrees with unimodal satisfaction on `F.E`. -/
theorem satisfies_toMonadicAll_iff (F : TwoFrame.{u}) (v : P → Set F.World) (x : F.World)
    (φ : UnimodalFormula P) :
    (toMonadicAll φ).Satisfies F v x ↔ UnimodalFormula.satisfies F.E v x φ := by
  induction φ generalizing x with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [toMonadicAll_imp, Formula.satisfies_imp, UnimodalFormula.satisfies_imp, ih₁, ih₂]
  | box _ ih =>
    simp only [toMonadicAll_box, Formula.satisfies_all, UnimodalFormula.satisfies_box, ih]

/-- Frame validity of `toMonadicAll φ` on a 2-frame agrees with unimodal validity on `F.E`. -/
theorem validOnFrame_toMonadicAll_iff (F : TwoFrame.{u}) (φ : UnimodalFormula P) :
    (toMonadicAll φ).ValidOnFrame F ↔ UnimodalFormula.FrameValid F.E φ := by
  simp only [Formula.validOnFrame_iff, UnimodalFormula.frameValid_iff, satisfies_toMonadicAll_iff]

end UnimodalSemantics

namespace KripkeFrame

/-- A unimodal Kripke frame `F` validates a set of unimodal formulas `L` (`F` is an `L`-frame). -/
def Validates (F : KripkeFrame.{u}) (L : Set (UnimodalFormula ℕ)) : Prop :=
  ∀ φ ∈ L, UnimodalFormula.FrameValid F.rel φ
lemma validates_def (F : KripkeFrame.{u}) (L : Set (UnimodalFormula ℕ)) :
    F.Validates L = ∀ φ ∈ L, UnimodalFormula.FrameValid F.rel φ := rfl
@[simp, grind =] theorem validates_iff {F : KripkeFrame.{u}} {L : Set (UnimodalFormula ℕ)} :
    F.Validates L ↔ ∀ φ ∈ L, UnimodalFormula.FrameValid F.rel φ := Iff.rfl

end KripkeFrame

/-- Soundness of the normal unimodal Hilbert calculus `UnimodalDerives` on Kripke frames. -/
theorem UnimodalDerives.validOnFrame {F : KripkeFrame.{u}} {A : Set (UnimodalFormula ℕ)}
    (hA : F.Validates A) {φ : UnimodalFormula ℕ} (hd : UnimodalDerives A φ) :
    UnimodalFormula.FrameValid F.rel φ := by
  induction hd with
  | ax h => exact hA _ h
  | k _ _ => exact fun _ _ hφ _ ↦ hφ
  | s _ _ _ => exact fun _ _ h₁ h₂ hφ ↦ h₁ hφ (h₂ hφ)
  | dne _ => intro v x h; classical by_contra hnot; exact h hnot
  | boxK _ _ => exact UnimodalFormula.frameValid_axiomK F.rel _ _
  | mp _ _ ih₁ ih₂ => exact fun v x ↦ ih₁ v x (ih₂ v x)
  | subst σ _ ih => intro v x; rw [satisfies_unimodalSubst]; exact ih _ x
  | necBox _ ih => exact fun v _ y _ ↦ ih v y

namespace KripkeFrame

/-- A Kripke frame validates `UnimodalLogic A` iff it validates `A`. -/
theorem validates_unimodalLogic_iff {F : KripkeFrame.{u}} {A : Set (UnimodalFormula ℕ)} :
    F.Validates (UnimodalLogic A) ↔ F.Validates A :=
  ⟨fun h φ hφ ↦ h φ (.ax hφ), fun h _ hd ↦ hd.validOnFrame h⟩

/-- Universe-lifted copy of a unimodal Kripke frame `F`. -/
def ulift (F : KripkeFrame.{u}) : KripkeFrame.{max u v} where
  World := ULift.{v} F.World
  rel x y := F.rel x.down y.down
lemma ulift_def (F : KripkeFrame.{u}) :
    F.ulift = ⟨ULift.{v} F.World, fun x y ↦ F.rel x.down y.down⟩ := rfl
/-- Underlying world type of `F.ulift`. -/
theorem ulift_world (F : KripkeFrame.{u}) : (F.ulift.{u, v}).World = ULift.{v} F.World := rfl
@[simp] theorem ulift_rel (F : KripkeFrame.{u}) (x y : ULift.{v} F.World) :
    F.ulift.rel x y ↔ F.rel x.down y.down := Iff.rfl

/-- Unimodal satisfaction on `F.ulift` agrees with satisfaction on `F`. -/
theorem satisfies_ulift_iff {P : Type w} (F : KripkeFrame.{u})
    (v : P → Set (ULift.{v} F.World)) (x : ULift.{v} F.World) (φ : UnimodalFormula P) :
    UnimodalFormula.satisfies F.ulift.rel v x φ ↔
      UnimodalFormula.satisfies F.rel (fun p ↦ ULift.up ⁻¹' v p) x.down φ := by
  induction φ generalizing x with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ x) (ih₂ x)
  | box _ ih =>
    exact ⟨fun h y hxy ↦ (ih ⟨y⟩).mp (h ⟨y⟩ hxy), fun h y hxy ↦ (ih y).mpr (h y.down hxy)⟩

/-- Frame validity is preserved and reflected by `KripkeFrame.ulift`. -/
theorem frameValid_ulift_iff {P : Type w} (F : KripkeFrame.{u}) (φ : UnimodalFormula P) :
    UnimodalFormula.FrameValid (F.ulift.{u, v}).rel φ ↔ UnimodalFormula.FrameValid F.rel φ :=
  ⟨fun h v x ↦ (F.satisfies_ulift_iff (fun p ↦ ULift.down ⁻¹' v p) ⟨x⟩ φ).mp
      (h (fun p ↦ ULift.down ⁻¹' v p) ⟨x⟩),
   fun h v x ↦ (F.satisfies_ulift_iff v x φ).mpr (h (fun p ↦ ULift.up ⁻¹' v p) x.down)⟩

/-- Validation of a unimodal logic is preserved and reflected by `KripkeFrame.ulift`. -/
theorem validates_ulift_iff (F : KripkeFrame.{u}) (L : Set (UnimodalFormula ℕ)) :
    (F.ulift.{u, v}).Validates L ↔ F.Validates L := by
  simp only [validates_iff, frameValid_ulift_iff]

/-- Equivalence of `F.rel` is preserved and reflected by `KripkeFrame.ulift`. -/
theorem equivalence_ulift_iff (F : KripkeFrame.{u}) :
    Equivalence (F.ulift.{u, v}).rel ↔ Equivalence F.rel :=
  ⟨fun h ↦ ⟨fun x ↦ h.refl ⟨x⟩, fun hxy ↦ h.symm hxy, fun hxy hyz ↦ h.trans hxy hyz⟩,
   fun h ↦ ⟨fun x ↦ h.refl x.down, fun hxy ↦ h.symm hxy, fun hxy hyz ↦ h.trans hxy hyz⟩⟩

end KripkeFrame

namespace TwoFrame

/-- Universe-lifted copy of a 2-frame `F`. -/
def ulift (F : TwoFrame.{u}) : TwoFrame.{max u v} where
  World := ULift.{v} F.World
  R x y := F.R x.down y.down
  E x y := F.E x.down y.down
  equiv_E := ⟨fun x ↦ F.E_refl x.down, fun h ↦ F.E_symm h, fun h₁ h₂ ↦ F.E_trans h₁ h₂⟩
lemma ulift_def (F : TwoFrame.{u}) : F.ulift =
    { World := ULift.{v} F.World, R := fun x y ↦ F.R x.down y.down,
      E := fun x y ↦ F.E x.down y.down, equiv_E := (F.ulift.{u, v}).equiv_E } := rfl
/-- Underlying world type of `F.ulift`. -/
theorem ulift_world (F : TwoFrame.{u}) : (F.ulift.{u, v}).World = ULift.{v} F.World := rfl
@[simp] theorem ulift_R (F : TwoFrame.{u}) (x y : ULift.{v} F.World) :
    F.ulift.R x y ↔ F.R x.down y.down := Iff.rfl
@[simp] theorem ulift_E (F : TwoFrame.{u}) (x y : ULift.{v} F.World) :
    F.ulift.E x y ↔ F.E x.down y.down := Iff.rfl

/-- Satisfaction on `F.ulift` agrees with satisfaction on `F`. -/
theorem satisfies_ulift_iff {P : Type w} (F : TwoFrame.{u})
    (v : P → Set (ULift.{v} F.World)) (x : ULift.{v} F.World) (φ : Formula P) :
    φ.Satisfies F.ulift v x ↔ φ.Satisfies F (fun p ↦ ULift.up ⁻¹' v p) x.down := by
  induction φ generalizing x with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ x) (ih₂ x)
  | box _ ih | all _ ih =>
    exact ⟨fun h y hxy ↦ (ih ⟨y⟩).mp (h ⟨y⟩ hxy), fun h y hxy ↦ (ih y).mpr (h y.down hxy)⟩

/-- Frame validity is preserved and reflected by `TwoFrame.ulift`. -/
theorem validOnFrame_ulift_iff {P : Type w} (F : TwoFrame.{u}) (φ : Formula P) :
    φ.ValidOnFrame F.ulift.{u, v} ↔ φ.ValidOnFrame F :=
  ⟨fun h v x ↦ (F.satisfies_ulift_iff (fun p ↦ ULift.down ⁻¹' v p) ⟨x⟩ φ).mp
      (h (fun p ↦ ULift.down ⁻¹' v p) ⟨x⟩),
   fun h v x ↦ (F.satisfies_ulift_iff v x φ).mpr (h (fun p ↦ ULift.up ⁻¹' v p) x.down)⟩

/-- Validation of a monadic logic is preserved and reflected by `TwoFrame.ulift`. -/
theorem validates_ulift_iff (F : TwoFrame.{u}) (L : Set (Formula ℕ)) :
    (F.ulift.{u, v}).Validates L ↔ F.Validates L := by
  simp only [validates_iff, validOnFrame_ulift_iff]

end TwoFrame

/-- Kripke completeness of a unimodal modal logic `L` with respect to frames in `Type u`. -/
def IsKripkeComplete (L : Set (UnimodalFormula ℕ)) : Prop :=
  ∀ φ : UnimodalFormula ℕ,
    φ ∈ L ↔ ∀ (F : KripkeFrame.{u}), F.Validates L → UnimodalFormula.FrameValid F.rel φ
lemma isKripkeComplete_def (L : Set (UnimodalFormula ℕ)) : IsKripkeComplete.{u} L =
    ∀ φ : UnimodalFormula ℕ,
      φ ∈ L ↔ ∀ (F : KripkeFrame.{u}), F.Validates L → UnimodalFormula.FrameValid F.rel φ := rfl
theorem isKripkeComplete_iff {L : Set (UnimodalFormula ℕ)} : IsKripkeComplete.{u} L ↔
    ∀ φ : UnimodalFormula ℕ,
      φ ∈ L ↔ ∀ (F : KripkeFrame.{u}), F.Validates L → UnimodalFormula.FrameValid F.rel φ := Iff.rfl

/-! ### p-Morphism Validity Preservation -/

namespace KripkeFrame

/-- Pullback satisfaction theorem for a Kripke-frame p-morphism `f : F → G`. -/
theorem IsPMorphism.satisfies_iff {P : Type w} {F : KripkeFrame.{u}} {G : KripkeFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (v : P → Set G.World) (x : F.World)
    (φ : UnimodalFormula P) :
    UnimodalFormula.satisfies F.rel (fun p ↦ f ⁻¹' v p) x φ ↔
      UnimodalFormula.satisfies G.rel v (f x) φ := by
  induction φ generalizing x with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp only [UnimodalFormula.satisfies_imp, ih₁, ih₂]
  | box _ ih =>
    simp only [UnimodalFormula.satisfies_box]
    constructor
    · intro h y' hxy'
      obtain ⟨y, hxy, rfl⟩ := hf.back hxy'
      exact (ih y).mp (h y hxy)
    · intro h y hxy
      exact (ih y).mpr (h (f y) (hf.forth hxy))

/-- Surjective Kripke-frame p-morphisms preserve unimodal frame validity. -/
theorem IsPMorphism.frameValid_of_surjective {P : Type w} {F : KripkeFrame.{u}}
    {G : KripkeFrame.{v}} {f : F.World → G.World} (hf : F.IsPMorphism G f)
    (hsurj : Function.Surjective f) {φ : UnimodalFormula P}
    (hF : UnimodalFormula.FrameValid F.rel φ) : UnimodalFormula.FrameValid G.rel φ := by
  intro v y
  obtain ⟨x, rfl⟩ := hsurj y
  exact (hf.satisfies_iff v x φ).mp (hF (fun p ↦ f ⁻¹' v p) x)

/-- Surjective Kripke-frame p-morphisms preserve validation of unimodal logics. -/
theorem IsPMorphism.validates_of_surjective {F : KripkeFrame.{u}} {G : KripkeFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    {L : Set (UnimodalFormula ℕ)} (hF : F.Validates L) : G.Validates L :=
  fun _ hφ ↦ hf.frameValid_of_surjective hsurj (hF _ hφ)

end KripkeFrame

namespace TwoFrame

/-- Pullback satisfaction theorem for a 2-frame p-morphism `f : F → G`. -/
theorem IsPMorphism.satisfies_iff {P : Type w} {F : TwoFrame.{u}} {G : TwoFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (v : P → Set G.World) (x : F.World)
    (φ : Formula P) :
    φ.Satisfies F (fun p ↦ f ⁻¹' v p) x ↔ φ.Satisfies G v (f x) := by
  induction φ generalizing x with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp only [Formula.satisfies_imp, ih₁, ih₂]
  | box _ ih =>
    simp only [Formula.satisfies_box]
    constructor
    · intro h y' hxy'
      obtain ⟨y, hxy, rfl⟩ := hf.back_R hxy'
      exact (ih y).mp (h y hxy)
    · intro h y hxy
      exact (ih y).mpr (h (f y) (hf.forth_R hxy))
  | all _ ih =>
    simp only [Formula.satisfies_all]
    constructor
    · intro h y' hxy'
      obtain ⟨y, hxy, rfl⟩ := hf.back_E hxy'
      exact (ih y).mp (h y hxy)
    · intro h y hxy
      exact (ih y).mpr (h (f y) (hf.forth_E hxy))

/-- Surjective 2-frame p-morphisms preserve bimodal frame validity. -/
theorem IsPMorphism.validOnFrame_of_surjective {P : Type w} {F : TwoFrame.{u}} {G : TwoFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    {φ : Formula P} (hF : φ.ValidOnFrame F) : φ.ValidOnFrame G := by
  intro v y
  obtain ⟨x, rfl⟩ := hsurj y
  exact (hf.satisfies_iff v x φ).mp (hF (fun p ↦ f ⁻¹' v p) x)

/-- Surjective 2-frame p-morphisms preserve validation of monadic modal logics. -/
theorem IsPMorphism.validates_of_surjective {F : TwoFrame.{u}} {G : TwoFrame.{v}}
    {f : F.World → G.World} (hf : F.IsPMorphism G f) (hsurj : Function.Surjective f)
    {L : Set (Formula ℕ)} (hF : F.Validates L) : G.Validates L :=
  fun _ hφ ↦ hf.validOnFrame_of_surjective hsurj (hF _ hφ)

end TwoFrame

/-! ### Product Logics and Product Matching -/

section ProductLogic

/-- Product logic $\mathbf{L} \times \mathbf{S5}$: the set of $\mathcal{L}_{\Diamond\exists}$-
formulas valid on all product frames `F.prod G hE` where `F` validates `L` and `G` is an
`S5`-frame. -/
def productLogic (L : Set (UnimodalFormula ℕ)) : Set (Formula ℕ) :=
  {φ | ∀ (F G : KripkeFrame.{u}) (hE : Equivalence G.rel),
    F.Validates L → φ.ValidOnFrame (F.prod G hE)}

/-- Definitional expansion of `productLogic`. -/
lemma productLogic_def (L : Set (UnimodalFormula ℕ)) :
    productLogic.{u} L =
      {φ | ∀ (F G : KripkeFrame.{u}) (hE : Equivalence G.rel),
        F.Validates L → φ.ValidOnFrame (F.prod G hE)} := rfl

@[simp, grind =] theorem mem_productLogic_iff {L : Set (UnimodalFormula ℕ)} {φ : Formula ℕ} :
    φ ∈ productLogic.{u} L ↔
      ∀ (F G : KripkeFrame.{u}) (hE : Equivalence G.rel),
        F.Validates L → φ.ValidOnFrame (F.prod G hE) := Iff.rfl

/-- A unimodal logic `L` is product matching with $\mathbf{S5}$ when
$\mathbf{L} \times \mathbf{S5} = [\mathbf{L}, \mathbf{S5}]$. -/
def IsProductMatching (L : Set (UnimodalFormula ℕ)) : Prop :=
  productLogic.{u} L = monadicBarcanExt L

/-- Definitional expansion of `IsProductMatching`. -/
lemma isProductMatching_def (L : Set (UnimodalFormula ℕ)) :
    IsProductMatching.{u} L = (productLogic.{u} L = monadicBarcanExt L) := rfl

theorem isProductMatching_iff {L : Set (UnimodalFormula ℕ)} :
    IsProductMatching.{u} L ↔ productLogic.{u} L = monadicBarcanExt L := Iff.rfl

/-- `productLogic` is monotone in the unimodal logic `L`. -/
theorem productLogic_mono {L₁ L₂ : Set (UnimodalFormula ℕ)} (h : L₁ ⊆ L₂) :
    productLogic.{u} L₁ ⊆ productLogic.{u} L₂ :=
  fun _ hφ F G hE hF ↦ hφ F G hE fun ψ hψ ↦ hF ψ (h hψ)

/-- Lifting both factors of a product frame preserves and reflects validity. -/
theorem validOnFrame_prod_ulift_iff {P : Type w} (F : KripkeFrame.{u}) (G : KripkeFrame.{u})
    (hE : Equivalence G.rel) (φ : Formula P) :
    φ.ValidOnFrame ((F.ulift.{u, v}).prod (G.ulift.{u, v})
        ((G.equivalence_ulift_iff).mpr hE)) ↔ φ.ValidOnFrame (F.prod G hE) := by
  let f : ((F.ulift.{u, v}).prod (G.ulift.{u, v}) ((G.equivalence_ulift_iff).mpr hE)).World →
      (F.prod G hE).World := fun p ↦ (p.1.down, p.2.down)
  let g : (F.prod G hE).World →
      ((F.ulift.{u, v}).prod (G.ulift.{u, v}) ((G.equivalence_ulift_iff).mpr hE)).World :=
    fun p ↦ (⟨p.1⟩, ⟨p.2⟩)
  have hf : ((F.ulift.{u, v}).prod (G.ulift.{u, v})
      ((G.equivalence_ulift_iff).mpr hE)).IsPMorphism (F.prod G hE) f := by
    rw [TwoFrame.isPMorphism_iff]
    refine ⟨fun x y ⟨h1, h2⟩ ↦ ⟨h1, congrArg ULift.down h2⟩,
      fun x y' ⟨h1, h2⟩ ↦ ⟨(⟨y'.1⟩, x.2), ⟨h1, rfl⟩, Prod.ext rfl h2⟩,
      fun x y ⟨h1, h2⟩ ↦ ⟨congrArg ULift.down h1, h2⟩,
      fun x y' ⟨h1, h2⟩ ↦ ⟨(x.1, ⟨y'.2⟩), ⟨rfl, h2⟩, Prod.ext h1 rfl⟩⟩
  have hg : (F.prod G hE).IsPMorphism
      ((F.ulift.{u, v}).prod (G.ulift.{u, v}) ((G.equivalence_ulift_iff).mpr hE)) g := by
    rw [TwoFrame.isPMorphism_iff]
    refine ⟨fun x y ⟨h1, h2⟩ ↦ ⟨h1, congrArg ULift.up h2⟩,
      fun x y' ⟨h1, h2⟩ ↦ ⟨(y'.1.down, x.2), ⟨h1, rfl⟩, Prod.ext rfl h2⟩,
      fun x y ⟨h1, h2⟩ ↦ ⟨congrArg ULift.up h1, h2⟩,
      fun x y' ⟨h1, h2⟩ ↦ ⟨(x.1, y'.2.down), ⟨rfl, h2⟩, Prod.ext h1 rfl⟩⟩
  exact ⟨hf.validOnFrame_of_surjective fun p ↦ ⟨g p, rfl⟩,
    hg.validOnFrame_of_surjective fun p ↦ ⟨f p, rfl⟩⟩

/-- Product logic in a higher universe is contained in product logic in a lower universe. -/
theorem productLogic_ulift_subset (L : Set (UnimodalFormula ℕ)) :
    productLogic.{max u v} L ⊆ productLogic.{u} L := by
  intro φ hφ F G hE hF
  exact (validOnFrame_prod_ulift_iff.{u, v} F G hE φ).mp
    (hφ (F.ulift.{u, v}) (G.ulift.{u, v}) ((G.equivalence_ulift_iff).mpr hE)
      ((F.validates_ulift_iff L).mpr hF))

/-- Satisfaction of a `toMonadicBox` formula on a product frame `F × G` depends only on the slice
at the second coordinate `y`. -/
theorem satisfies_toMonadicBox_prod_iff {P : Type w} (F : KripkeFrame.{u}) (G : KripkeFrame.{v})
    (hE : Equivalence G.rel) (v : P → Set (F.prod G hE).World) (x : F.World) (y : G.World)
    (φ : UnimodalFormula P) :
    Formula.Satisfies (F.prod G hE) v (x, y) (toMonadicBox φ) ↔
      UnimodalFormula.satisfies F.rel (fun p ↦ {w | (w, y) ∈ v p}) x φ := by
  induction φ generalizing x with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ x) (ih₂ x)
  | box _ ih =>
    simp only [toMonadicBox_box, UnimodalFormula.satisfies_box]
    constructor
    · intro h x' hxx'
      exact (ih x').mp (h (x', y) ⟨hxx', rfl⟩)
    · rintro h ⟨x', y'⟩ ⟨hxx', hyy'⟩
      dsimp only at hxx' hyy'
      subst hyy'
      exact (ih x').mpr (h x' hxx')

/-- Every unimodal formula valid on `F` lifts via `toMonadicBox` to a valid formula on `F × G`. -/
theorem validOnFrame_toMonadicBox_prod {P : Type w} {F : KripkeFrame.{u}} (G : KripkeFrame.{v})
    (hE : Equivalence G.rel) {φ : UnimodalFormula P}
    (hF : UnimodalFormula.FrameValid F.rel φ) :
    (toMonadicBox φ).ValidOnFrame (F.prod G hE) := by
  rintro v ⟨x, y⟩
  exact (satisfies_toMonadicBox_prod_iff F G hE v x y φ).mpr (hF (fun p ↦ {w | (w, y) ∈ v p}) x)

end ProductLogic

/-! ### Frame Correspondence Theorems ($\mathbf{S5}$, $\mathrm{com}^l$, $\mathrm{com}^r$,
$\mathrm{T}$, $4$, $\mathrm{GL}$, $\mathrm{Grz}$) -/

section FrameCorrespondence

/-- Every 2-frame validates $\forall p \to p$. -/
theorem validOnFrame_axS5T {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (axS5T p).ValidOnFrame F := by
  rw [axS5T_def]
  exact fun _ x h ↦ h x (F.E_refl x)

/-- Every 2-frame validates $\forall p \to \forall\forall p$. -/
theorem validOnFrame_axS54 {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (axS54 p).ValidOnFrame F := by
  rw [axS54_def]
  exact fun _ _ h y hxy z hyz ↦ h z (F.E_trans hxy hyz)

/-- Every 2-frame validates $\exists p \to \forall\exists p$. -/
theorem validOnFrame_axS55 {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (axS55 p).ValidOnFrame F := by
  rw [axS55_def]
  intro v x hx y hxy
  rw [Formula.satisfies_ex] at hx ⊢
  obtain ⟨z, hxz, hz⟩ := hx
  exact ⟨z, F.E_trans (F.E_symm hxy) hxz, hz⟩

/-- Every 2-frame validates `S5AllAxioms`. -/
theorem validOnFrame_S5AllAxioms (F : TwoFrame.{u}) : F.Validates S5AllAxioms := by
  intro φ hφ
  simp only [S5AllAxioms_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact validOnFrame_axS5T F 0
  · exact validOnFrame_axS54 F 0
  · exact validOnFrame_axS55 F 0

/-- Frame correspondence for $\mathrm{com}^l$: `(comL p).ValidOnFrame F ↔ F.LeftComm`. -/
theorem validOnFrame_comL_iff {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (comL p).ValidOnFrame F ↔ F.LeftComm := by
  rw [comL_def, TwoFrame.leftComm_iff]
  constructor
  · intro h a b c hab hbc
    let v : P → Set F.World := fun _ ↦ {c}
    have hex : ((Formula.var p).dia.ex).Satisfies F v a := by
      rw [Formula.satisfies_ex]
      exact ⟨b, hab, (Formula.satisfies_dia F v b _).mpr ⟨c, hbc, rfl⟩⟩
    have hdia := h v a hex
    rw [Formula.satisfies_dia] at hdia
    obtain ⟨d, had, hd⟩ := hdia
    rw [Formula.satisfies_ex] at hd
    obtain ⟨c', hdc', hc'⟩ := hd
    exact ⟨d, had, hc' ▸ hdc'⟩
  · intro hLC v a ha
    rw [Formula.satisfies_ex] at ha
    obtain ⟨b, hab, hb⟩ := ha
    rw [Formula.satisfies_dia] at hb
    obtain ⟨c, hbc, hc⟩ := hb
    obtain ⟨d, had, hdc⟩ := hLC a b c hab hbc
    rw [Formula.satisfies_dia]
    exact ⟨d, had, (Formula.satisfies_ex F v d _).mpr ⟨c, hdc, hc⟩⟩

/-- Frame correspondence for $\mathrm{com}^r$: `(comR p).ValidOnFrame F ↔ F.RightComm`. -/
theorem validOnFrame_comR_iff {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (comR p).ValidOnFrame F ↔ F.RightComm := by
  rw [comR_def, TwoFrame.rightComm_iff]
  constructor
  · intro h a b c hab hbc
    let v : P → Set F.World := fun _ ↦ {c}
    have hdia : ((Formula.var p).ex.dia).Satisfies F v a := by
      rw [Formula.satisfies_dia]
      exact ⟨b, hab, (Formula.satisfies_ex F v b _).mpr ⟨c, hbc, rfl⟩⟩
    have hex := h v a hdia
    rw [Formula.satisfies_ex] at hex
    obtain ⟨d, had, hd⟩ := hex
    rw [Formula.satisfies_dia] at hd
    obtain ⟨c', hdc', hc'⟩ := hd
    exact ⟨d, had, hc' ▸ hdc'⟩
  · intro hRC v a ha
    rw [Formula.satisfies_dia] at ha
    obtain ⟨b, hab, hb⟩ := ha
    rw [Formula.satisfies_ex] at hb
    obtain ⟨c, hbc, hc⟩ := hb
    obtain ⟨d, had, hdc⟩ := hRC a b c hab hbc
    rw [Formula.satisfies_ex]
    exact ⟨d, had, (Formula.satisfies_dia F v d _).mpr ⟨c, hdc, hc⟩⟩

/-- Universal inclusion $\mathbf{MLB} \subseteq \mathbf{L} \times \mathbf{S5}$. -/
theorem monadicBarcanExt_subset_productLogic (L : Set (UnimodalFormula ℕ)) :
    monadicBarcanExt L ⊆ productLogic.{u} L := by
  intro φ hφ F G hE hF
  rw [monadicBarcanExt_def, mem_normalLogic_iff] at hφ
  refine hφ.validOnFrame fun ψ hψ ↦ ?_
  rcases hψ with (⟨χ, hχ, rfl⟩ | hS5) | hcom
  · exact validOnFrame_toMonadicBox_prod G hE (hF χ hχ)
  · exact validOnFrame_S5AllAxioms (F.prod G hE) ψ hS5
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcom
    rcases hcom with rfl | rfl
    · exact (validOnFrame_comL_iff (F.prod G hE) 0).mpr (F.prod_leftComm G hE)
    · exact (validOnFrame_comR_iff (F.prod G hE) 0).mpr (F.prod_rightComm G hE)

/-- Unimodal reflexivity correspondence: `FrameValid F.rel (uAxT p) ↔ F.IsRefl`. -/
theorem frameValid_uAxT_iff {P : Type v} (F : KripkeFrame.{u}) (p : P) :
    UnimodalFormula.FrameValid F.rel (uAxT p) ↔ F.IsRefl := by
  rw [uAxT_def, KripkeFrame.isRefl_iff]
  exact ⟨fun h x ↦ h (fun _ ↦ {y | F.rel x y}) x fun _ hxy ↦ hxy,
    fun h _ x hx ↦ hx x (h x)⟩

/-- Monadic reflexivity correspondence: `(axT p).ValidOnFrame F ↔ F.toKripkeFrame.IsRefl`. -/
theorem validOnFrame_axT_iff {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (axT p).ValidOnFrame F ↔ F.toKripkeFrame.IsRefl := by
  rw [← toMonadicBox_uAxT, validOnFrame_toMonadicBox_iff]
  exact frameValid_uAxT_iff F.toKripkeFrame p

/-- Unimodal transitivity correspondence: `FrameValid F.rel (uAx4 p) ↔ F.IsTrans`. -/
theorem frameValid_uAx4_iff {P : Type v} (F : KripkeFrame.{u}) (p : P) :
    UnimodalFormula.FrameValid F.rel (uAx4 p) ↔ F.IsTrans := by
  rw [uAx4_def, KripkeFrame.isTrans_iff]
  exact ⟨fun h x y z hxy hyz ↦ h (fun _ ↦ {w | F.rel x w}) x (fun _ hxw ↦ hxw) y hxy z hyz,
    fun h _ x hx y hxy z hyz ↦ hx z (h x y z hxy hyz)⟩

/-- Monadic transitivity correspondence: `(ax4 p).ValidOnFrame F ↔ F.toKripkeFrame.IsTrans`. -/
theorem validOnFrame_ax4_iff {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (ax4 p).ValidOnFrame F ↔ F.toKripkeFrame.IsTrans := by
  rw [← toMonadicBox_uAx4, validOnFrame_toMonadicBox_iff]
  exact frameValid_uAx4_iff F.toKripkeFrame p

/-- Unimodal Gödel–Löb correspondence: `FrameValid F.rel (uAxGL p) ↔ F.IsGLFrame`. -/
theorem frameValid_uAxGL_iff {P : Type v} (F : KripkeFrame.{u}) (p : P) :
    UnimodalFormula.FrameValid F.rel (uAxGL p) ↔ F.IsGLFrame := by
  rw [uAxGL_def, KripkeFrame.isGLFrame_iff, KripkeFrame.isTrans_iff,
    UnimodalFormula.frameValid_loebFormula_iff]

/-- Monadic Gödel–Löb correspondence: `(axGL p).ValidOnFrame F ↔ F.toKripkeFrame.IsGLFrame`. -/
theorem validOnFrame_axGL_iff {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (axGL p).ValidOnFrame F ↔ F.toKripkeFrame.IsGLFrame := by
  rw [← toMonadicBox_uAxGL, validOnFrame_toMonadicBox_iff]
  exact frameValid_uAxGL_iff F.toKripkeFrame p

private lemma grzChain_rel_of_lt {F : KripkeFrame.{u}} (hT : F.IsTrans) {a : ℕ → F.World}
    (ha : ∀ n, F.rel (a n) (a (n + 1)) ∧ a n ≠ a (n + 1)) :
    ∀ {m n : ℕ}, m < n → F.rel (a m) (a n)
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | m, n + 1, h => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | rfl
    · exact hT.trans (grzChain_rel_of_lt hT ha hlt) (ha n).1
    · exact (ha m).1

private lemma grzChain_injective {F : KripkeFrame.{u}} (hT : F.IsTrans) (hA : F.IsAntisymm)
    {a : ℕ → F.World} (ha : ∀ n, F.rel (a n) (a (n + 1)) ∧ a n ≠ a (n + 1)) :
    Function.Injective a := by
  have hne : ∀ {m n : ℕ}, m < n → a m ≠ a n := by
    intro m n hmn heq
    have h1 : F.rel (a m) (a (m + 1)) := (ha m).1
    have h2 : F.rel (a (m + 1)) (a m) := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hmn) with hlt | heq'
      · exact heq ▸ grzChain_rel_of_lt hT ha hlt
      · subst heq'
        exact absurd heq (ha m).2
    exact (ha m).2 (hA.antisymm h1 h2)
  intro m n heq
  rcases lt_trichotomy m n with h | rfl | h
  · exact absurd heq (hne h)
  · rfl
  · exact absurd heq.symm (hne h)

/-- Unimodal Grzegorczyk correspondence: `FrameValid F.rel (uAxGrz p) ↔ F.IsGrzFrame`. -/
theorem frameValid_uAxGrz_iff {P : Type v} (F : KripkeFrame.{u}) (p : P) :
    UnimodalFormula.FrameValid F.rel (uAxGrz p) ↔ F.IsGrzFrame := by
  rw [KripkeFrame.isGrzFrame_iff]
  constructor
  · intro hGrz
    have hGrz0 : F.Validates GrzAxioms := by
      intro ψ hψ
      rw [GrzAxioms_def, Set.mem_singleton_iff] at hψ
      subst hψ
      intro v x
      simpa [uAxGrz_def] using hGrz (fun _ ↦ v 0) x
    have hRefl : F.IsRefl :=
      (frameValid_uAxT_iff F 0).mp (unimodalDerives_uAxT_of_grz.validOnFrame hGrz0)
    have hTrans : F.IsTrans :=
      (frameValid_uAx4_iff F 0).mp (unimodalDerives_uAx4_of_grz.validOnFrame hGrz0)
    have hAntisymm : F.IsAntisymm := by
      intro x y hxy hyx
      classical
      by_contra hne
      let v : P → Set F.World := fun _ ↦ {z | z ≠ x}
      have hPrem : UnimodalFormula.satisfies F.rel v x
          (UnimodalFormula.box ((UnimodalFormula.box
            ((UnimodalFormula.var p).imp (UnimodalFormula.box (.var p)))).imp (.var p))) := by
        intro u hxu huBox
        by_cases hux : u = x
        · subst u
          exact False.elim (huBox y hxy (Ne.symm hne) x hyx rfl)
        · exact hux
      rw [uAxGrz_def] at hGrz
      exact hGrz v x hPrem rfl
    refine ⟨hRefl, hTrans, hAntisymm, ?_⟩
    rw [WellFounded.wellFounded_iff_has_min]
    intro S hS
    classical
    by_contra hNoMax
    push Not at hNoMax
    obtain ⟨x₀, hx₀⟩ := hS
    let step : {w // w ∈ S} → {w // w ∈ S} := fun ⟨y, hy⟩ ↦
      ⟨(hNoMax y hy).choose, (hNoMax y hy).choose_spec.1⟩
    let seq : ℕ → {w // w ∈ S} := Nat.rec ⟨x₀, hx₀⟩ fun _ cur ↦ step cur
    let a : ℕ → F.World := fun n ↦ (seq n).1
    have ha : ∀ n, F.rel (a n) (a (n + 1)) ∧ a n ≠ a (n + 1) := fun n ↦ by
      have hspec := (hNoMax (seq n).1 (seq n).2).choose_spec.2
      exact ⟨hspec.1, hspec.2⟩
    have hinj : Function.Injective a := grzChain_injective hTrans hAntisymm ha
    let v : P → Set F.World := fun _ ↦ {w | ∀ k : ℕ, w ≠ a (2 * k)}
    have hPrem : UnimodalFormula.satisfies F.rel v (a 0)
        (UnimodalFormula.box ((UnimodalFormula.box
          ((UnimodalFormula.var p).imp (UnimodalFormula.box (.var p)))).imp (.var p))) := by
      intro u _ huBox
      by_contra huNot
      change ¬ ∀ k : ℕ, u ≠ a (2 * k) at huNot
      push Not at huNot
      obtain ⟨k, rfl⟩ := huNot
      have h1 : F.rel (a (2 * k)) (a (2 * k + 1)) := (ha (2 * k)).1
      have h2 : a (2 * k + 1) ∈ v p := fun m hm ↦ by
        have hm' : 2 * k + 1 = 2 * m := @hinj (2 * k + 1) (2 * m) hm
        omega
      have h3 : F.rel (a (2 * k + 1)) (a (2 * (k + 1))) := by
        simpa [Nat.mul_add] using (ha (2 * k + 1)).1
      exact huBox (a (2 * k + 1)) h1 h2 (a (2 * (k + 1))) h3 (k + 1) rfl
    rw [uAxGrz_def] at hGrz
    exact hGrz v (a 0) hPrem 0 rfl
  · rintro ⟨hRefl, hTrans, hAntisymm, hWf⟩ v x
    rw [uAxGrz_def]
    intro hPrem
    classical
    by_contra hxNot
    rw [WellFounded.wellFounded_iff_has_min] at hWf
    obtain ⟨m, ⟨hxm, hmNot⟩, hmMax⟩ :=
      hWf {y : F.World | F.rel x y ∧ y ∉ v p} ⟨x, hRefl x, hxNot⟩
    have hmBox : UnimodalFormula.satisfies F.rel v m
        (UnimodalFormula.box ((UnimodalFormula.var p).imp (UnimodalFormula.box (.var p)))) := by
      intro u hmu hu z huz
      have hne_mu : m ≠ u := fun h ↦ hmNot (h ▸ hu)
      have hxz : F.rel x z := hTrans.trans hxm (hTrans.trans hmu huz)
      have hmz : F.rel m z := hTrans.trans hmu huz
      have hne_mz : m ≠ z := fun h ↦ hne_mu (hAntisymm.antisymm hmu (h ▸ huz))
      by_contra hzNot
      exact hmMax z ⟨hxz, hzNot⟩ ⟨hmz, hne_mz⟩
    exact hmNot (hPrem m hxm hmBox)

/-- Monadic Grzegorczyk correspondence: `(axGrz p).ValidOnFrame F ↔ F.toKripkeFrame.IsGrzFrame`. -/
theorem validOnFrame_axGrz_iff {P : Type v} (F : TwoFrame.{u}) (p : P) :
    (axGrz p).ValidOnFrame F ↔ F.toKripkeFrame.IsGrzFrame := by
  rw [← toMonadicBox_uAxGrz, validOnFrame_toMonadicBox_iff]
  exact frameValid_uAxGrz_iff F.toKripkeFrame p

/-- `F` validates `NormalLogic MKAxioms` iff `F` is an `MK`-frame. -/
theorem validates_mk_iff (F : TwoFrame.{u}) :
    F.Validates (NormalLogic MKAxioms) ↔ F.IsMKFrame := by
  rw [TwoFrame.validates_normalLogic_iff, MKAxioms_def, TwoFrame.isMKFrame_iff]
  refine ⟨fun h ↦ (validOnFrame_comL_iff F 0).mp (h (comL 0) (Or.inr rfl)), ?_⟩
  rintro hLC φ (hS5 | rfl)
  exacts [validOnFrame_S5AllAxioms F φ hS5, (validOnFrame_comL_iff F 0).mpr hLC]

/-- `F` validates `NormalLogic MKBAxioms` iff `F` is an `MKB`-frame. -/
theorem validates_mkb_iff (F : TwoFrame.{u}) :
    F.Validates (NormalLogic MKBAxioms) ↔ F.IsMKBFrame := by
  rw [TwoFrame.validates_normalLogic_iff, MKBAxioms_def, TwoFrame.isMKBFrame_iff]
  refine ⟨fun h ↦ ⟨(validOnFrame_comL_iff F 0).mp (h (comL 0) (Or.inl (Or.inr rfl))),
    (validOnFrame_comR_iff F 0).mp (h (comR 0) (Or.inr rfl))⟩, ?_⟩
  rintro ⟨hLC, hRC⟩ φ ((hS5 | rfl) | rfl)
  exacts [validOnFrame_S5AllAxioms F φ hS5, (validOnFrame_comL_iff F 0).mpr hLC,
    (validOnFrame_comR_iff F 0).mpr hRC]

/-- `F` validates `NormalLogic MGrzAxioms` iff `F` is an `MGrz`-frame. -/
theorem validates_mgrz_iff (F : TwoFrame.{u}) :
    F.Validates (NormalLogic MGrzAxioms) ↔ F.IsMGrzFrame := by
  rw [TwoFrame.validates_normalLogic_iff, MGrzAxioms_def, TwoFrame.isMGrzFrame_iff,
    TwoFrame.isMKFrame_iff]
  refine ⟨fun h ↦ ⟨(validOnFrame_comL_iff F 0).mp (h (comL 0) (Or.inr (Or.inr rfl))),
    (validOnFrame_axGrz_iff F 0).mp (h (axGrz 0) (Or.inl rfl))⟩, ?_⟩
  rintro ⟨hLC, hGrz⟩ φ (rfl | hS5 | rfl)
  exacts [(validOnFrame_axGrz_iff F 0).mpr hGrz, validOnFrame_S5AllAxioms F φ hS5,
    (validOnFrame_comL_iff F 0).mpr hLC]

/-- `F` validates `NormalLogic MGrzBAxioms` iff `F` is an `MGrzB`-frame. -/
theorem validates_mgrzb_iff (F : TwoFrame.{u}) :
    F.Validates (NormalLogic MGrzBAxioms) ↔ F.IsMGrzBFrame := by
  rw [TwoFrame.validates_normalLogic_iff, MGrzBAxioms_def, TwoFrame.isMGrzBFrame_iff,
    TwoFrame.isMKBFrame_iff]
  refine ⟨fun h ↦ ⟨⟨(validOnFrame_comL_iff F 0).mp (h (comL 0) (Or.inr (Or.inl (Or.inr rfl)))),
      (validOnFrame_comR_iff F 0).mp (h (comR 0) (Or.inr (Or.inr rfl)))⟩,
    (validOnFrame_axGrz_iff F 0).mp (h (axGrz 0) (Or.inl rfl))⟩, ?_⟩
  rintro ⟨⟨hLC, hRC⟩, hGrz⟩ φ (rfl | (hS5 | rfl) | rfl)
  exacts [(validOnFrame_axGrz_iff F 0).mpr hGrz, validOnFrame_S5AllAxioms F φ hS5,
    (validOnFrame_comL_iff F 0).mpr hLC, (validOnFrame_comR_iff F 0).mpr hRC]

/-- `F` validates `NormalLogic MGLAxioms` iff `F` is an `MGL`-frame. -/
theorem validates_mgl_iff (F : TwoFrame.{u}) :
    F.Validates (NormalLogic MGLAxioms) ↔ F.IsMGLFrame := by
  rw [TwoFrame.validates_normalLogic_iff, MGLAxioms_def, TwoFrame.isMGLFrame_iff,
    TwoFrame.isMKFrame_iff]
  refine ⟨fun h ↦ ⟨(validOnFrame_comL_iff F 0).mp (h (comL 0) (Or.inr (Or.inr rfl))),
    (validOnFrame_axGL_iff F 0).mp (h (axGL 0) (Or.inl rfl))⟩, ?_⟩
  rintro ⟨hLC, hGL⟩ φ (rfl | hS5 | rfl)
  exacts [(validOnFrame_axGL_iff F 0).mpr hGL, validOnFrame_S5AllAxioms F φ hS5,
    (validOnFrame_comL_iff F 0).mpr hLC]

/-- `F` validates `NormalLogic MGLBAxioms` iff `F` is an `MGLB`-frame. -/
theorem validates_mglb_iff (F : TwoFrame.{u}) :
    F.Validates (NormalLogic MGLBAxioms) ↔ F.IsMGLBFrame := by
  rw [TwoFrame.validates_normalLogic_iff, MGLBAxioms_def, TwoFrame.isMGLBFrame_iff,
    TwoFrame.isMKBFrame_iff]
  refine ⟨fun h ↦ ⟨⟨(validOnFrame_comL_iff F 0).mp (h (comL 0) (Or.inr (Or.inl (Or.inr rfl)))),
      (validOnFrame_comR_iff F 0).mp (h (comR 0) (Or.inr (Or.inr rfl)))⟩,
    (validOnFrame_axGL_iff F 0).mp (h (axGL 0) (Or.inl rfl))⟩, ?_⟩
  rintro ⟨⟨hLC, hRC⟩, hGL⟩ φ (rfl | (hS5 | rfl) | rfl)
  exacts [(validOnFrame_axGL_iff F 0).mpr hGL, validOnFrame_S5AllAxioms F φ hS5,
    (validOnFrame_comL_iff F 0).mpr hLC, (validOnFrame_comR_iff F 0).mpr hRC]

/-- Unimodal `F` validates `UnimodalLogic GrzAxioms` iff `F` is a `Grz`-frame. -/
theorem kripkeFrame_validates_grz_iff (F : KripkeFrame.{u}) :
    F.Validates (UnimodalLogic GrzAxioms) ↔ F.IsGrzFrame := by
  rw [KripkeFrame.validates_unimodalLogic_iff, GrzAxioms_def]
  simp only [KripkeFrame.validates_iff, Set.mem_singleton_iff, forall_eq, frameValid_uAxGrz_iff]

/-- Unimodal `F` validates `UnimodalLogic GLAxioms` iff `F` is a `GL`-frame. -/
theorem kripkeFrame_validates_gl_iff (F : KripkeFrame.{u}) :
    F.Validates (UnimodalLogic GLAxioms) ↔ F.IsGLFrame := by
  rw [KripkeFrame.validates_unimodalLogic_iff, GLAxioms_def]
  simp only [KripkeFrame.validates_iff, Set.mem_singleton_iff, forall_eq, frameValid_uAxGL_iff]

end FrameCorrespondence

/-! ### Bounded Depth $bd_n$ and Negated Iterated Diamond $\neg \Diamond^n \top$ -/

section BoundedDepthCorrespondence

private lemma satisfies_unimodalBd_congr {F : KripkeFrame.{u}} :
    ∀ {m : ℕ} {v₁ v₂ : ℕ → Set F.World}, (∀ k ≤ m, v₁ k = v₂ k) → ∀ (x : F.World),
      UnimodalFormula.satisfies F.rel v₁ x (unimodalBd m) ↔
        UnimodalFormula.satisfies F.rel v₂ x (unimodalBd m)
  | 0, _, _, _, _ => Iff.rfl
  | 1, v₁, v₂, hv, x => by
    have h1 : v₁ 1 = v₂ 1 := hv 1 (le_refl 1)
    simp only [unimodalBd_one, UnimodalFormula.satisfies_imp, UnimodalFormula.satisfies_diamond,
      UnimodalFormula.satisfies_box, UnimodalFormula.satisfies_var, h1]
  | m + 2, v₁, v₂, hv, x => by
    have ih := fun y ↦ satisfies_unimodalBd_congr (fun k hk ↦ hv k (Nat.le_succ_of_le hk)) y
    have hm2 : v₁ (m + 2) = v₂ (m + 2) := hv (m + 2) (le_refl _)
    simp only [unimodalBd_add_two, UnimodalFormula.satisfies_imp,
      UnimodalFormula.satisfies_diamond, UnimodalFormula.satisfies_and,
      UnimodalFormula.satisfies_box, UnimodalFormula.satisfies_var,
      UnimodalFormula.satisfies_neg, hm2]
    refine imp_congr (exists_congr fun y ↦ and_congr_right fun _ ↦ ?_) Iff.rfl
    exact and_congr Iff.rfl (not_congr (ih y))

private lemma exists_strictChain_of_not_satisfies_bd {F : KripkeFrame.{u}}
    {v : ℕ → Set F.World} :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {x : F.World},
      ¬ UnimodalFormula.satisfies F.rel v x (unimodalBd m) →
        ∃ c : Fin (m + 1) → F.World, c 0 = x ∧ F.IsStrictChain c
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, x, hnot => by
    classical
    simp only [unimodalBd_one, UnimodalFormula.satisfies_imp, UnimodalFormula.satisfies_diamond,
      UnimodalFormula.satisfies_box, UnimodalFormula.satisfies_var] at hnot
    push Not at hnot
    obtain ⟨⟨y, hxy, hyBox⟩, hxNot⟩ := hnot
    have hnyx : ¬ F.rel y x := fun hyx ↦ hxNot (hyBox x hyx)
    refine ⟨fun i ↦ if i.1 = 0 then x else y, rfl, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨hxy, hnyx⟩
  | m + 2, _, x, hnot => by
    classical
    simp only [unimodalBd_add_two, UnimodalFormula.satisfies_imp,
      UnimodalFormula.satisfies_diamond, UnimodalFormula.satisfies_and,
      UnimodalFormula.satisfies_box, UnimodalFormula.satisfies_var,
      UnimodalFormula.satisfies_neg] at hnot
    push Not at hnot
    obtain ⟨⟨y, hxy, hyBox, hyNotBd⟩, hxNot⟩ := hnot
    have hnyx : ¬ F.rel y x := fun hyx ↦ hxNot (hyBox x hyx)
    obtain ⟨c', hc'0, hc'⟩ :=
      exists_strictChain_of_not_satisfies_bd (Nat.succ_pos m) hyNotBd
    let c : Fin (m + 3) → F.World := fun i ↦
      if h : i.1 = 0 then x else c' ⟨i.1 - 1, by omega⟩
    refine ⟨c, rfl, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      have hc0 : c ⟨0, Nat.lt_of_succ_lt hi⟩ = x := rfl
      have hc1 : c ⟨1, hi⟩ = y := by simpa [c] using hc'0
      rw [hc0, hc1]
      exact ⟨hxy, hnyx⟩
    | succ j =>
      have hij : j + 1 < m + 2 := Nat.lt_of_succ_lt_succ hi
      have hcL : c ⟨j + 1, Nat.lt_of_succ_lt hi⟩ = c' ⟨j, Nat.lt_of_succ_lt hij⟩ := by simp [c]
      have hcR : c ⟨j + 2, hi⟩ = c' ⟨j + 1, hij⟩ := by simp [c]
      rw [hcL, hcR]
      exact hc' j hij

private lemma not_satisfies_bd_of_strictChain {F : KripkeFrame.{u}} :
    ∀ (m : ℕ), 1 ≤ m → ∀ (c : Fin (m + 1) → F.World), F.IsStrictChain c →
      ∃ v : ℕ → Set F.World, ¬ UnimodalFormula.satisfies F.rel v (c 0) (unimodalBd m)
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, c, hc => by
    let v : ℕ → Set F.World := fun _ ↦ {z | F.rel (c 1) z}
    refine ⟨v, ?_⟩
    simp only [unimodalBd_one, UnimodalFormula.satisfies_imp, UnimodalFormula.satisfies_diamond,
      UnimodalFormula.satisfies_box, UnimodalFormula.satisfies_var]
    intro h
    have hstep := hc 0 (by omega)
    exact hstep.2 (h ⟨c 1, hstep.1, fun _ h1z ↦ h1z⟩)
  | m + 2, _, c, hc => by
    let cTail : Fin (m + 2) → F.World := fun i ↦ c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    have hcTail : F.IsStrictChain cTail := fun i hi ↦ hc (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨v', hv'⟩ := not_satisfies_bd_of_strictChain (m + 1) (Nat.succ_pos m) cTail hcTail
    let v : ℕ → Set F.World := fun k ↦ if k = m + 2 then {z | F.rel (c 1) z} else v' k
    refine ⟨v, ?_⟩
    have hv_congr : UnimodalFormula.satisfies F.rel v (c 1) (unimodalBd (m + 1)) ↔
        UnimodalFormula.satisfies F.rel v' (c 1) (unimodalBd (m + 1)) :=
      satisfies_unimodalBd_congr (fun k hk ↦ by simp [v, show k ≠ m + 2 by omega]) (c 1)
    have h1NotBd : ¬ UnimodalFormula.satisfies F.rel v (c 1) (unimodalBd (m + 1)) :=
      fun h ↦ hv' (hv_congr.mp h)
    simp only [unimodalBd_add_two, UnimodalFormula.satisfies_imp,
      UnimodalFormula.satisfies_diamond, UnimodalFormula.satisfies_and,
      UnimodalFormula.satisfies_box, UnimodalFormula.satisfies_var,
      UnimodalFormula.satisfies_neg]
    intro h
    have hstep := hc 0 (by omega)
    have h1Box : ∀ z, F.rel (c 1) z → z ∈ v (m + 2) := by
      intro z h1z
      simpa [v] using h1z
    have h0Mem : c 0 ∈ v (m + 2) := h ⟨c 1, hstep.1, h1Box, h1NotBd⟩
    have h10 : F.rel (c 1) (c 0) := by simpa [v] using h0Mem
    exact hstep.2 h10

/-- Unimodal bounded-depth correspondence: on any Kripke frame `F`, `unimodalBd n` is valid iff
`F.DepthLe n`. -/
theorem frameValid_unimodalBd_iff (F : KripkeFrame.{u}) (n : ℕ) :
    UnimodalFormula.FrameValid F.rel (unimodalBd n) ↔ F.DepthLe n := by
  cases n with
  | zero =>
    rw [unimodalBd_zero, KripkeFrame.depthLe_iff]
    constructor
    · intro h k c _
      cases k with
      | zero => exact le_rfl
      | succ k' => exact False.elim (h (fun _ ↦ ∅) (c 0))
    · intro h _ x
      have h10 : 1 ≤ 0 :=
        h 1 (fun _ ↦ x) (fun _ hi ↦ absurd hi (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ))
      omega
  | succ m =>
    rw [KripkeFrame.depthLe_iff]
    constructor
    · intro hValid k c hc
      by_contra hlt
      have hmk : m + 2 ≤ k := by omega
      let cSub : Fin (m + 2) → F.World := fun i ↦ c ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩
      have hcSub : F.IsStrictChain cSub :=
        fun i hi ↦ hc i (Nat.lt_of_lt_of_le hi hmk)
      obtain ⟨v, hv⟩ := not_satisfies_bd_of_strictChain (m + 1) (Nat.succ_pos m) cSub hcSub
      exact hv (hValid v (cSub 0))
    · intro hDepth v x
      by_contra hnot
      obtain ⟨c, -, hc⟩ := exists_strictChain_of_not_satisfies_bd (Nat.succ_pos m) hnot
      exact absurd (hDepth (m + 2) c hc) (Nat.not_succ_le_self (m + 1))

/-- Monadic bounded-depth correspondence: on any 2-frame `F`, `(bd n).ValidOnFrame F ↔ F.DepthLe n`.
-/
theorem validOnFrame_bd_iff (F : TwoFrame.{u}) (n : ℕ) :
    (bd n).ValidOnFrame F ↔ F.DepthLe n := by
  rw [← toMonadicBox_unimodalBd, validOnFrame_toMonadicBox_iff, TwoFrame.depthLe_iff]
  exact frameValid_unimodalBd_iff F.toKripkeFrame n

/-- Correspondence for $\neg \Diamond^n \top$: valid on `F` iff `R^n = ∅`. -/
theorem frameValid_unimodalNegDiaIterTop_iff (F : KripkeFrame.{u}) (n : ℕ) :
    UnimodalFormula.FrameValid F.rel (unimodalNegDiaIterTop n) ↔
      ∀ x y : F.World, ¬ F.relIter n x y := by
  rw [unimodalNegDiaIterTop_def]
  simp only [UnimodalFormula.frameValid_iff, UnimodalFormula.satisfies_neg,
    UnimodalFormula.satisfies_diamondIter_iff, UnimodalFormula.satisfies_top, and_true,
    not_exists]
  constructor
  · intro h x y hxy
    exact h (fun _ ↦ ∅) x y ((kripkeFrame_relIter_iff F n x y).mp hxy)
  · intro h _ x y hxy
    exact h x y ((kripkeFrame_relIter_iff F n x y).mpr hxy)

/-- Monadic correspondence for $\neg \Diamond^n \top$: valid on `F` iff `R^n = ∅`. -/
theorem validOnFrame_negDiaIterTop_iff (F : TwoFrame.{u}) (n : ℕ) :
    (negDiaIterTop n).ValidOnFrame F ↔ ∀ x y : F.World, ¬ F.toKripkeFrame.relIter n x y := by
  rw [← toMonadicBox_unimodalNegDiaIterTop, validOnFrame_toMonadicBox_iff]
  exact frameValid_unimodalNegDiaIterTop_iff F.toKripkeFrame n

/-- A Kripke frame validates $\mathbf{K4} + \neg\Diamond^n\top$ iff it is a $\mathbf{GL}$-frame of
depth at most $n$. -/
theorem kripkeFrame_validates_K4_negDiaIterTop_iff (F : KripkeFrame.{u}) (n : ℕ) :
    F.Validates (UnimodalLogic (K4Axioms ∪ {unimodalNegDiaIterTop n})) ↔
      F.IsGLFrame ∧ F.DepthLe n := by
  rw [KripkeFrame.validates_unimodalLogic_iff, K4Axioms_def]
  constructor
  · intro h
    have hT : F.IsTrans := (frameValid_uAx4_iff F 0).mp (h (uAx4 0) (Or.inl rfl))
    have hEmpty : ∀ x y : F.World, ¬ F.relIter n x y :=
      (frameValid_unimodalNegDiaIterTop_iff F n).mp (h (unimodalNegDiaIterTop n) (Or.inr rfl))
    obtain ⟨hIrrefl, hDepth⟩ := (F.isIrrefl_and_depthLe_iff_relIter_empty hT n).mpr hEmpty
    exact ⟨F.isGLFrame_of_trans_irrefl_depthLe ⟨hT, hIrrefl, hDepth⟩, hDepth⟩
  · rintro ⟨hGL, hDepth⟩ φ (h4 | hIter)
    · rw [Set.mem_singleton_iff] at h4
      subst h4
      exact (frameValid_uAx4_iff F 0).mpr hGL.1
    · rw [Set.mem_singleton_iff] at hIter
      subst hIter
      exact (frameValid_unimodalNegDiaIterTop_iff F n).mpr
        ((F.isIrrefl_and_depthLe_iff_relIter_empty hGL.1 n).mp ⟨hGL.isIrrefl, hDepth⟩)

/-- A Kripke frame validates $\mathbf{GL}[n]$ iff it is a $\mathbf{GL}$-frame of depth $\le n$. -/
theorem kripkeFrame_validates_GL_withDepth_iff (F : KripkeFrame.{u}) (n : ℕ) :
    F.Validates (UnimodalLogic (unimodalWithDepth GLAxioms n)) ↔
      F.IsGLFrame ∧ F.DepthLe n := by
  rw [KripkeFrame.validates_unimodalLogic_iff, unimodalWithDepth_def, GLAxioms_def]
  constructor
  · intro h
    exact ⟨(frameValid_uAxGL_iff F 0).mp (h (uAxGL 0) (Or.inl rfl)),
      (frameValid_unimodalBd_iff F n).mp (h (unimodalBd n) (Or.inr rfl))⟩
  · rintro ⟨hGL, hDepth⟩ φ (rfl | rfl)
    · exact (frameValid_uAxGL_iff F 0).mpr hGL
    · exact (frameValid_unimodalBd_iff F n).mpr hDepth

/-- A Kripke frame validates $\mathbf{Grz}[n]$ iff it is a $\mathbf{Grz}$-frame of depth $\le n$. -/
theorem kripkeFrame_validates_Grz_withDepth_iff (F : KripkeFrame.{u}) (n : ℕ) :
    F.Validates (UnimodalLogic (unimodalWithDepth GrzAxioms n)) ↔
      F.IsGrzFrame ∧ F.DepthLe n := by
  rw [KripkeFrame.validates_unimodalLogic_iff, unimodalWithDepth_def, GrzAxioms_def]
  constructor
  · intro h
    exact ⟨(frameValid_uAxGrz_iff F 0).mp (h (uAxGrz 0) (Or.inl rfl)),
      (frameValid_unimodalBd_iff F n).mp (h (unimodalBd n) (Or.inr rfl))⟩
  · rintro ⟨hGrz, hDepth⟩ φ (rfl | rfl)
    · exact (frameValid_uAxGrz_iff F 0).mpr hGrz
    · exact (frameValid_unimodalBd_iff F n).mpr hDepth

end BoundedDepthCorrespondence

/-! ### Casari Formula Correspondence and Failure of Product Matching for $\mathbf{Grz}$ -/

section CasariCorrespondence

/-- On any $\mathbf{MGrz}$-frame `F`, the Casari formula is valid iff `F` has clean $E$-clusters.
-/
theorem validOnFrame_casariFormula_iff {P : Type v} {F : TwoFrame.{u}} (hMGrz : F.IsMGrzFrame)
    (p : P) : (casariFormula p).ValidOnFrame F ↔ F.HasCleanClusters := by
  obtain ⟨hLC, hRefl, hTrans, hAntisymm, hWf⟩ := hMGrz
  rw [TwoFrame.isMKFrame_iff] at hLC
  constructor
  · intro hCas u₀ v₀ huvE huvR
    classical
    by_contra hne
    let v : P → Set F.World :=
      fun _ ↦ {w | F.E u₀ w → ∀ z : F.World, F.E u₀ z → F.R w z → z = w}
    have hu₀Not : u₀ ∉ v p := fun hm ↦ hne (hm (F.E_refl u₀) v₀ huvE huvR).symm
    have hPrem : (Formula.box (Formula.all
        ((Formula.box ((Formula.box (.var p)).imp (Formula.box (Formula.all (.var p))))).imp
          (Formula.box (Formula.all (.var p)))))).Satisfies F v u₀ := by
      intro y₁ _ z _ hzBox a hza b hab
      by_contra hbNot
      have hub : F.E u₀ b := by
        by_contra hnE
        exact hbNot fun hE ↦ absurd hE hnE
      have hua : F.E u₀ a := F.E_trans hub (F.E_symm hab)
      rw [WellFounded.wellFounded_iff_has_min] at hWf
      obtain ⟨w, ⟨huw, haw⟩, hwMax⟩ :=
        hWf {t : F.World | F.E u₀ t ∧ F.R a t} ⟨a, hua, hRefl a⟩
      have hwInM : ∀ t : F.World, F.E u₀ t → F.R w t → t = w := by
        intro t hut hwt
        by_contra htw
        exact hwMax t ⟨hut, hTrans.trans haw hwt⟩ ⟨hwt, Ne.symm htw⟩
      have hwBoxP : (Formula.box (.var p)).Satisfies F v w := by
        intro t hwt hut z' huz' htz'
        have htw : t = w := hwInM t hut hwt
        subst htw
        exact hwInM z' huz' htz'
      have hzw : F.R z w := hTrans.trans hza haw
      exact hu₀Not (hzBox w hzw hwBoxP w (hRefl w) u₀ (F.E_symm huw))
    rw [casariFormula_def] at hCas
    exact hu₀Not (hCas v u₀ hPrem u₀ (hRefl u₀) u₀ (F.E_refl u₀))
  · intro hClean v x
    rw [casariFormula_def]
    intro hPrem
    classical
    by_contra hxNot
    simp only [Formula.satisfies_box, Formula.satisfies_all, Formula.satisfies_var] at hxNot
    push Not at hxNot
    obtain ⟨a₀, hxa₀, b₀, ha₀b₀, hb₀Not⟩ := hxNot
    rw [WellFounded.wellFounded_iff_has_min] at hWf
    let T : Set F.World :=
      {a : F.World | F.R x a ∧ ¬ (Formula.box (Formula.all (.var p))).Satisfies F v a}
    have ha₀T : a₀ ∈ T := ⟨hxa₀, fun h ↦ hb₀Not (h a₀ (hRefl a₀) b₀ ha₀b₀)⟩
    obtain ⟨a, ⟨hxa, haNotBoxAll⟩, haMax⟩ := hWf T ⟨a₀, ha₀T⟩
    have haNotAll : ¬ (Formula.all (.var p)).Satisfies F v a := by
      intro haAll
      apply haNotBoxAll
      intro u hau
      by_cases hua : u = a
      · subst hua; exact haAll
      · by_contra huNotAll
        have huT : u ∈ T := ⟨hTrans.trans hxa hau, fun h ↦ huNotAll (h u (hRefl u))⟩
        exact haMax u huT ⟨hau, Ne.symm hua⟩
    change ¬ ∀ y : F.World, F.E a y → y ∈ v p at haNotAll
    push Not at haNotAll
    obtain ⟨b, hab, hbNot⟩ := haNotAll
    have hbImp := hPrem a hxa b hab
    have hbBox : (Formula.box ((Formula.box (.var p)).imp
        (Formula.box (Formula.all (.var p))))).Satisfies F v b := by
      intro z hbz hzBoxP
      by_cases hzb : z = b
      · subst hzb
        exact False.elim (hbNot (hzBoxP z (hRefl z)))
      · obtain ⟨w, haw, hwz⟩ := hLC a b z hab hbz
        have hwa : w ≠ a := by
          intro hEq
          subst hEq
          exact hzb (hClean b z (F.E_trans (F.E_symm hab) hwz) hbz).symm
        have hwBoxAll : (Formula.box (Formula.all (.var p))).Satisfies F v w := by
          by_contra hwNot
          exact haMax w ⟨hTrans.trans hxa haw, hwNot⟩ ⟨haw, Ne.symm hwa⟩
        intro z' hzz' z'' hz'z''
        obtain ⟨w', hww', hw'z'⟩ := hLC w z z' hwz hzz'
        exact hwBoxAll w' hww' z'' (F.E_trans hw'z' hz'z'')
    exact hbNot (hbImp hbBox b (hRefl b) b (F.E_refl b))

/-- `F` validates `NormalLogic MPlusGrzAxioms` iff `F` is an `M+Grz`-frame. -/
theorem validates_mplusgrz_iff (F : TwoFrame.{u}) :
    F.Validates (NormalLogic MPlusGrzAxioms) ↔ F.IsMPlusGrzFrame := by
  rw [TwoFrame.validates_normalLogic_iff, MPlusGrzAxioms_def, TwoFrame.isMPlusGrzFrame_iff]
  constructor
  · intro h
    have hMGrz : F.IsMGrzFrame :=
      (validates_mgrz_iff F).mp (TwoFrame.validates_normalLogic_iff.mpr fun φ hφ ↦ h φ (Or.inr hφ))
    exact ⟨hMGrz, (validOnFrame_casariFormula_iff hMGrz 0).mp (h (casariFormula 0) (Or.inl rfl))⟩
  · rintro ⟨hMGrz, hClean⟩ φ (rfl | hφ)
    · exact (validOnFrame_casariFormula_iff hMGrz 0).mpr hClean
    · exact ((validates_mgrz_iff F).mpr hMGrz) φ (.ax hφ)

/-- `F` validates `NormalLogic MPlusGrzBAxioms` iff `F` is an `M+GrzB`-frame. -/
theorem validates_mplusgrzb_iff (F : TwoFrame.{u}) :
    F.Validates (NormalLogic MPlusGrzBAxioms) ↔ F.IsMPlusGrzBFrame := by
  rw [TwoFrame.validates_normalLogic_iff, MPlusGrzBAxioms_def, TwoFrame.isMPlusGrzBFrame_iff]
  constructor
  · intro h
    have hMGrzB : F.IsMGrzBFrame :=
      (validates_mgrzb_iff F).mp
        (TwoFrame.validates_normalLogic_iff.mpr fun φ hφ ↦ h φ (Or.inr hφ))
    exact ⟨hMGrzB,
      (validOnFrame_casariFormula_iff hMGrzB.isMGrzFrame 0).mp (h (casariFormula 0) (Or.inl rfl))⟩
  · rintro ⟨hMGrzB, hClean⟩ φ (rfl | hφ)
    · exact (validOnFrame_casariFormula_iff hMGrzB.isMGrzFrame 0).mpr hClean
    · exact ((validates_mgrzb_iff F).mpr hMGrzB) φ (.ax hφ)

/-- Every product of a `Grz`-frame and an `S5`-frame is an `M+GrzB`-frame. -/
theorem prod_isMPlusGrzBFrame {F : KripkeFrame.{u}} (hGrz : F.IsGrzFrame)
    (G : KripkeFrame.{v}) (hE : Equivalence G.rel) :
    (F.prod G hE).IsMPlusGrzBFrame := by
  have hProdGrz : (F.prod G hE).toKripkeFrame.IsGrzFrame := by
    have hValidGrz : (uAxGrz 0).FrameValid F.rel := (frameValid_uAxGrz_iff F 0).mpr hGrz
    have hValidProd : (axGrz 0).ValidOnFrame (F.prod G hE) := by
      rw [← toMonadicBox_uAxGrz]
      exact validOnFrame_toMonadicBox_prod G hE hValidGrz
    exact (validOnFrame_axGrz_iff (F.prod G hE) 0).mp hValidProd
  exact ⟨⟨F.prod_isMKBFrame G hE, hProdGrz⟩, F.prod_hasCleanClusters G hE⟩

/-- Every `(Grz × S5)`-product frame validates the Casari formula. -/
theorem validOnFrame_casariFormula_of_prod {P : Type w} {F : KripkeFrame.{u}}
    (hGrz : F.IsGrzFrame) (G : KripkeFrame.{v}) (hE : Equivalence G.rel) (p : P) :
    (casariFormula p).ValidOnFrame (F.prod G hE) :=
  (validOnFrame_casariFormula_iff (prod_isMPlusGrzBFrame hGrz G hE).isMPlusGrzFrame.1 p).mpr
    (F.prod_hasCleanClusters G hE)

/-- The Casari formula belongs to $\mathbf{Grz} \times \mathbf{S5}$. -/
theorem casariFormula_mem_productLogic_grz :
    casariFormula 0 ∈ productLogic.{u} (UnimodalLogic GrzAxioms) := by
  intro F G hE hF
  exact validOnFrame_casariFormula_of_prod ((kripkeFrame_validates_grz_iff F).mp hF) G hE 0

/-- `dirtyClusterExample` refutes `casariFormula 0`. -/
theorem not_validOnFrame_casariFormula_dirtyCluster :
    ¬ (casariFormula 0).ValidOnFrame dirtyClusterExample := by
  rw [validOnFrame_casariFormula_iff dirtyClusterExample_isMGrzBFrame.isMGrzFrame 0]
  exact dirtyClusterExample_not_hasCleanClusters

/-- The Casari formula is not derivable in $\mathbf{MGrzB}$. -/
theorem not_derives_mgrzb_casariFormula : ¬ Derives MGrzBAxioms (casariFormula 0) := by
  intro hd
  have hValid : dirtyClusterExample.Validates MGrzBAxioms :=
    fun φ hφ ↦ ((validates_mgrzb_iff dirtyClusterExample).mpr dirtyClusterExample_isMGrzBFrame)
      φ (.ax hφ)
  exact not_validOnFrame_casariFormula_dirtyCluster (hd.validOnFrame hValid)

/-- $\mathbf{Grz} \times \mathbf{S5}$ is not product matching (in any universe `u`). -/
theorem not_isProductMatching_grz : ¬ IsProductMatching.{u} (UnimodalLogic GrzAxioms) := by
  rw [isProductMatching_iff, monadicBarcanExt_grz]
  intro hEq
  have hMem : casariFormula 0 ∈ NormalLogic MGrzBAxioms :=
    hEq ▸ casariFormula_mem_productLogic_grz.{u}
  exact not_derives_mgrzb_casariFormula hMem

/-- For every $n \ge 2$, $\mathbf{Grz}[n] \times \mathbf{S5}$ is not product matching. -/
theorem not_isProductMatching_grz_withDepth {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsProductMatching.{u} (UnimodalLogic (unimodalWithDepth GrzAxioms n)) := by
  rw [isProductMatching_iff, monadicBarcanExt_grz_withDepth]
  intro hEq
  have hSub : UnimodalLogic GrzAxioms ⊆ UnimodalLogic (unimodalWithDepth GrzAxioms n) :=
    fun _ hd ↦ hd.mono Set.subset_union_left
  have hCasProd : casariFormula 0 ∈
      productLogic.{u} (UnimodalLogic (unimodalWithDepth GrzAxioms n)) :=
    productLogic_mono hSub casariFormula_mem_productLogic_grz.{u}
  have hDer : Derives (withDepth MGrzBAxioms n) (casariFormula 0) := by
    rw [← mem_normalLogic_iff, ← hEq]
    exact hCasProd
  have hDepth : dirtyClusterExample.DepthLe n :=
    KripkeFrame.depthLe_mono hn dirtyClusterExample_hasDepth_two.2
  have hValid : dirtyClusterExample.Validates (withDepth MGrzBAxioms n) := by
    rintro φ (hφ | rfl)
    · exact ((validates_mgrzb_iff dirtyClusterExample).mpr dirtyClusterExample_isMGrzBFrame)
        φ (.ax hφ)
    · exact (validOnFrame_bd_iff dirtyClusterExample n).mpr hDepth
  exact not_validOnFrame_casariFormula_dirtyCluster (hDer.validOnFrame hValid)

end CasariCorrespondence

/-! ### Splitting Translation Semantics and Reflexivization -/

namespace Formula

/-- Pointwise equivalence between the splitting translation `φ.splitTrans` on `F` and `φ` on the
reflexivization `F.refl`. -/
theorem satisfies_splitTrans_iff_refl {P : Type v} (F : TwoFrame.{u}) (v : P → Set F.World)
    (x : F.World) (φ : Formula P) :
    φ.splitTrans.Satisfies F v x ↔ φ.Satisfies F.refl v x := by
  induction φ generalizing x with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ x) (ih₂ x)
  | box _ ih =>
    simp only [splitTrans_box, satisfies_boxPlus, ih]
    exact ⟨fun ⟨hx, hR⟩ y hxy ↦ hxy.elim (hR y) fun hEq ↦ hEq ▸ hx,
      fun h ↦ ⟨h x (Or.inr rfl), fun y hxy ↦ h y (Or.inl hxy)⟩⟩
  | all _ ih => exact forall₂_congr fun y _ ↦ ih y

/-- Frame-level splitting equivalence: `φ.splitTrans` is valid on `F` iff `φ` is valid on `F.refl`.
-/
theorem validOnFrame_splitTrans_iff_refl {P : Type v} (F : TwoFrame.{u}) (φ : Formula P) :
    φ.splitTrans.ValidOnFrame F ↔ φ.ValidOnFrame F.refl :=
  ⟨fun h v x ↦ (satisfies_splitTrans_iff_refl F v x φ).mp (h v x),
   fun h v x ↦ (satisfies_splitTrans_iff_refl F v x φ).mpr (h v x)⟩

end Formula

end Papers.arxiv_2512_09381
