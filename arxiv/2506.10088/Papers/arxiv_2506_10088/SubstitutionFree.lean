module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, "Notes on applicative
   matching logic", arXiv:2506.10088 (v3), https://arxiv.org/abs/2506.10088. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2506_10088.Language
public import Papers.arxiv_2506_10088.Subpatterns
public import Papers.arxiv_2506_10088.Variables
public import Papers.arxiv_2506_10088.BinderSpans
public import Papers.arxiv_2506_10088.SubstitutionEVar
public import Papers.arxiv_2506_10088.Substitution

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.Set.Insert

/-!
# Free Substitution and Capture-Avoiding Variable Renaming in AML

This module formalizes deterministic capture-avoiding (free) substitution (`freeSubE`,
`freeSubS`) from Section 2.8 of Laurenţiu Leuştean, *Notes on applicative matching logic*
(`arXiv:2506.10088v3`), under standard Lean axioms:

- **Exact free-variable equalities (`IsFreeForE` / `IsFreeForS`)**:
  `freeEVar_subfE_of_isFreeForE`, `freeSVar_subfE_of_isFreeForE`,
  `freeSVar_subfS_of_isFreeForS`, `freeEVar_subfS_of_isFreeForS`.
- **Computable lists & decidability**: `freeEVarsList`, `freeSVarsList`, `isFreeForEBool`,
  `isFreeForSBool`.
- **Deterministic renaming & free substitution**: `freshBaseE`, `freshBaseS`, `sharedBoundEVars`,
  `sharedBoundSVars`, `renameBoundEVars`, `renameBoundSVars`, `renameBoundVars`, `freeSubE`,
  `freeSubS`, `isFreeForE_renameVars`, `isFreeForS_renameVars`, `freeSubE_of_isFreeForE`,
  `freeSubS_of_isFreeForS`, `renameBoundVars_preserves_rel`.

## Source correspondence

- `AML-substitution-free.tex`
  (`\label{def-free-substitution-element}`, Fact):
  `renameBoundVars`, `freeSubE`, `freeSubS`, `isFreeForE_renameVars`, `isFreeForS_renameVars`.
-/

public section

namespace Papers.arxiv_2506_10088

universe u

section FreeVariableExactness

variable {Sig : Type u}

theorem freeEVar_sdiff_subset_subfE (x : EVar) (δ φ : Pattern Sig) :
    freeEVar φ \ {x} ⊆ freeEVar (subfE x δ φ) := by
  induction φ using Pattern.ind with
  | hevar z =>
    intro y ⟨hy, hyx⟩; simp only [freeEVar_evar, Set.mem_singleton_iff] at hy hyx ⊢
    subst hy; simp [Ne.symm hyx]
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    rw [subfE_appl, freeEVar_appl, freeEVar_appl, Set.union_sdiff_distrib]
    exact Set.union_subset_union ih1 ih2
  | himp _ _ ih1 ih2 =>
    rw [subfE_imp, freeEVar_imp, freeEVar_imp, Set.union_sdiff_distrib]
    exact Set.union_subset_union ih1 ih2
  | hex z _ ih =>
    by_cases hxz : x = z
    · subst hxz; simp only [subfE_ex_self, freeEVar_ex]; exact fun _ h => h.1
    · rintro y ⟨hy, hyx⟩; simp only [freeEVar_ex, Set.mem_sdiff, Set.mem_singleton_iff] at hy
      simp only [subfE_ex_ne hxz, freeEVar_ex, Set.mem_sdiff]; exact ⟨ih ⟨hy.1, hyx⟩, hy.2⟩
  | hmu _ _ ih => simpa using ih

theorem freeSVar_subset_subfE (x : EVar) (δ φ : Pattern Sig) :
    freeSVar φ ⊆ freeSVar (subfE x δ φ) := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    rw [subfE_appl, freeSVar_appl, freeSVar_appl]; exact Set.union_subset_union ih1 ih2
  | himp _ _ ih1 ih2 =>
    rw [subfE_imp, freeSVar_imp, freeSVar_imp]; exact Set.union_subset_union ih1 ih2
  | hex z _ ih =>
    by_cases h : x = z
    · subst h; simp only [subfE_ex_self, freeSVar_ex, Set.Subset.rfl]
    · simpa [h] using ih
  | hmu _ _ ih => simp only [subfE_mu, freeSVar_mu]; exact Set.sdiff_subset_sdiff_left ih

private theorem freeVars_delta_subset_subfE {x : EVar} {δ φ : Pattern Sig}
    (hfree : IsFreeForE x δ φ) (hx : x ∈ freeEVar φ) :
    freeEVar δ ⊆ freeEVar (subfE x δ φ) ∧ freeSVar δ ⊆ freeSVar (subfE x δ φ) := by
  induction φ using Pattern.ind with
  | hevar z => simp only [freeEVar_evar, Set.mem_singleton_iff] at hx; subst hx; simp
  | hsvar _ | hconst _ => simp at hx
  | happl _ _ ih1 ih2 =>
    simp only [isFreeForE_appl, freeEVar_appl, Set.mem_union] at hfree hx
    rcases hx with h | h <;> [have := ih1 hfree.1 h; have := ih2 hfree.2 h] <;>
      exact ⟨this.1.trans (by simp), this.2.trans (by simp)⟩
  | himp _ _ ih1 ih2 =>
    simp only [isFreeForE_imp, freeEVar_imp, Set.mem_union] at hfree hx
    rcases hx with h | h <;> [have := ih1 hfree.1 h; have := ih2 hfree.2 h] <;>
      exact ⟨this.1.trans (by simp), this.2.trans (by simp)⟩
  | hex _ _ ih =>
    simp only [isFreeForE_ex, freeEVar_ex, Set.mem_sdiff, Set.mem_singleton_iff] at hfree hx
    have := ih hfree.2 hx.1; rw [subfE_ex_ne hx.2, freeEVar_ex, freeSVar_ex]
    exact ⟨fun y hy => ⟨this.1 hy, fun heq => hfree.1 (heq ▸ hy) hx.2 hx.1⟩, this.2⟩
  | hmu _ _ ih =>
    simp only [isFreeForE_mu, freeEVar_mu] at hfree hx
    have := ih hfree.2 hx; rw [subfE_mu, freeEVar_mu, freeSVar_mu]
    exact ⟨this.1, fun Y hY => ⟨this.2 hY, fun heq => hfree.1 (heq ▸ hY) hx⟩⟩

theorem freeEVar_subfE_of_isFreeForE {x : EVar} {δ φ : Pattern Sig}
    (hfree : IsFreeForE x δ φ) (hx : x ∈ freeEVar φ) :
    freeEVar (subfE x δ φ) = (freeEVar φ \ {x}) ∪ freeEVar δ :=
  Set.Subset.antisymm (freeEVar_subfE_subset x δ φ) (Set.union_subset
    (freeEVar_sdiff_subset_subfE x δ φ) (freeVars_delta_subset_subfE hfree hx).1)

theorem freeSVar_subfE_of_isFreeForE {x : EVar} {δ φ : Pattern Sig}
    (hfree : IsFreeForE x δ φ) (hx : x ∈ freeEVar φ) :
    freeSVar (subfE x δ φ) = freeSVar φ ∪ freeSVar δ :=
  Set.Subset.antisymm (freeSVar_subfE_subset x δ φ) (Set.union_subset
    (freeSVar_subset_subfE x δ φ) (freeVars_delta_subset_subfE hfree hx).2)

theorem freeSVar_sdiff_subset_subfS (X : SVar) (δ φ : Pattern Sig) :
    freeSVar φ \ {X} ⊆ freeSVar (subfS X δ φ) := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z =>
    intro Y ⟨hY, hYX⟩; simp only [freeSVar_svar, Set.mem_singleton_iff] at hY hYX ⊢
    subst hY; simp [Ne.symm hYX]
  | happl _ _ ih1 ih2 =>
    rw [subfS_appl, freeSVar_appl, freeSVar_appl, Set.union_sdiff_distrib]
    exact Set.union_subset_union ih1 ih2
  | himp _ _ ih1 ih2 =>
    rw [subfS_imp, freeSVar_imp, freeSVar_imp, Set.union_sdiff_distrib]
    exact Set.union_subset_union ih1 ih2
  | hex _ _ ih => simpa using ih
  | hmu Z _ ih =>
    by_cases hXZ : X = Z
    · subst hXZ; simp only [subfS_mu_self, freeSVar_mu]; exact fun _ h => h.1
    · rintro Y ⟨hY, hYX⟩; simp only [freeSVar_mu, Set.mem_sdiff, Set.mem_singleton_iff] at hY
      simp only [subfS_mu_ne hXZ, freeSVar_mu, Set.mem_sdiff]; exact ⟨ih ⟨hY.1, hYX⟩, hY.2⟩

theorem freeEVar_subset_subfS (X : SVar) (δ φ : Pattern Sig) :
    freeEVar φ ⊆ freeEVar (subfS X δ φ) := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    rw [subfS_appl, freeEVar_appl, freeEVar_appl]; exact Set.union_subset_union ih1 ih2
  | himp _ _ ih1 ih2 =>
    rw [subfS_imp, freeEVar_imp, freeEVar_imp]; exact Set.union_subset_union ih1 ih2
  | hex _ _ ih => simp only [subfS_ex, freeEVar_ex]; exact Set.sdiff_subset_sdiff_left ih
  | hmu Z _ ih =>
    by_cases h : X = Z
    · subst h; simp only [subfS_mu_self, freeEVar_mu, Set.Subset.rfl]
    · simpa [h] using ih

private theorem freeVars_delta_subset_subfS {X : SVar} {δ φ : Pattern Sig}
    (hfree : IsFreeForS X δ φ) (hX : X ∈ freeSVar φ) :
    freeSVar δ ⊆ freeSVar (subfS X δ φ) ∧ freeEVar δ ⊆ freeEVar (subfS X δ φ) := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp at hX
  | hsvar Z => simp only [freeSVar_svar, Set.mem_singleton_iff] at hX; subst hX; simp
  | happl _ _ ih1 ih2 =>
    simp only [isFreeForS_appl, freeSVar_appl, Set.mem_union] at hfree hX
    rcases hX with h | h <;> [have := ih1 hfree.1 h; have := ih2 hfree.2 h] <;>
      exact ⟨this.1.trans (by simp), this.2.trans (by simp)⟩
  | himp _ _ ih1 ih2 =>
    simp only [isFreeForS_imp, freeSVar_imp, Set.mem_union] at hfree hX
    rcases hX with h | h <;> [have := ih1 hfree.1 h; have := ih2 hfree.2 h] <;>
      exact ⟨this.1.trans (by simp), this.2.trans (by simp)⟩
  | hex _ _ ih =>
    simp only [isFreeForS_ex, freeSVar_ex] at hfree hX
    have := ih hfree.2 hX; rw [subfS_ex, freeSVar_ex, freeEVar_ex]
    exact ⟨this.1, fun y hy => ⟨this.2 hy, fun heq => hfree.1 (heq ▸ hy) hX⟩⟩
  | hmu _ _ ih =>
    simp only [isFreeForS_mu, freeSVar_mu, Set.mem_sdiff, Set.mem_singleton_iff] at hfree hX
    have := ih hfree.2 hX.1; rw [subfS_mu_ne hX.2, freeSVar_mu, freeEVar_mu]
    exact ⟨fun Y hY => ⟨this.1 hY, fun heq => hfree.1 (heq ▸ hY) hX.2 hX.1⟩, this.2⟩

theorem freeSVar_subfS_of_isFreeForS {X : SVar} {δ φ : Pattern Sig}
    (hfree : IsFreeForS X δ φ) (hX : X ∈ freeSVar φ) :
    freeSVar (subfS X δ φ) = (freeSVar φ \ {X}) ∪ freeSVar δ :=
  Set.Subset.antisymm (freeSVar_subfS_subset X δ φ) (Set.union_subset
    (freeSVar_sdiff_subset_subfS X δ φ) (freeVars_delta_subset_subfS hfree hX).1)

theorem freeEVar_subfS_of_isFreeForS {X : SVar} {δ φ : Pattern Sig}
    (hfree : IsFreeForS X δ φ) (hX : X ∈ freeSVar φ) :
    freeEVar (subfS X δ φ) = freeEVar φ ∪ freeEVar δ :=
  Set.Subset.antisymm (freeEVar_subfS_subset X δ φ) (Set.union_subset
    (freeEVar_subset_subfS X δ φ) (freeVars_delta_subset_subfS hfree hX).2)

end FreeVariableExactness

section ComputableListsAndDecidability

variable {Sig : Type u}

private def occEVarsList (φ : Pattern Sig) : List EVar :=
  Pattern.fold (fun x => [x]) (fun _ => []) (fun _ => []) (fun a b _ _ => a ++ b)
    (fun a b _ _ => a ++ b) (fun a x _ => x :: a) (fun a _ _ => a) φ

private theorem mem_occEVarsList_iff {φ : Pattern Sig} {x : EVar} :
    x ∈ occEVarsList φ ↔ x ∈ occEVar φ := by
  induction φ using Pattern.ind <;> (simp only [occEVarsList] at *; simp [*])

private def occSVarsList (φ : Pattern Sig) : List SVar :=
  Pattern.fold (fun _ => []) (fun X => [X]) (fun _ => []) (fun a b _ _ => a ++ b)
    (fun a b _ _ => a ++ b) (fun a _ _ => a) (fun a X _ => X :: a) φ

private theorem mem_occSVarsList_iff {φ : Pattern Sig} {X : SVar} :
    X ∈ occSVarsList φ ↔ X ∈ occSVar φ := by
  induction φ using Pattern.ind <;> (simp only [occSVarsList] at *; simp [*])

private def boundEVarsList (φ : Pattern Sig) : List EVar :=
  Pattern.fold (fun _ => []) (fun _ => []) (fun _ => []) (fun a b _ _ => a ++ b)
    (fun a b _ _ => a ++ b) (fun a x _ => x :: a) (fun a _ _ => a) φ

private theorem mem_boundEVarsList_iff {φ : Pattern Sig} {x : EVar} :
    x ∈ boundEVarsList φ ↔ BoundEVar φ x := by
  induction φ using Pattern.ind <;> (simp only [boundEVarsList] at *; simp [*])

private def boundSVarsList (φ : Pattern Sig) : List SVar :=
  Pattern.fold (fun _ => []) (fun _ => []) (fun _ => []) (fun a b _ _ => a ++ b)
    (fun a b _ _ => a ++ b) (fun a _ _ => a) (fun a X _ => X :: a) φ

private theorem mem_boundSVarsList_iff {φ : Pattern Sig} {X : SVar} :
    X ∈ boundSVarsList φ ↔ BoundSVar φ X := by
  induction φ using Pattern.ind <;> (simp only [boundSVarsList] at *; simp [*])

/-- Computable list of free element variables occurring in `φ`. -/
def freeEVarsList (φ : Pattern Sig) : List EVar :=
  Pattern.fold (fun x => [x]) (fun _ => []) (fun _ => []) (fun a b _ _ => a ++ b)
    (fun a b _ _ => a ++ b) (fun a x _ => a.filter (fun y => decide (y ≠ x))) (fun a _ _ => a) φ

theorem freeEVarsList_def (φ : Pattern Sig) : freeEVarsList φ = Pattern.fold (fun x => [x])
    (fun _ => []) (fun _ => []) (fun a b _ _ => a ++ b) (fun a b _ _ => a ++ b)
    (fun a x _ => a.filter (fun y => decide (y ≠ x))) (fun a _ _ => a) φ := by rw [freeEVarsList]

@[simp] theorem freeEVarsList_evar (x : EVar) :
    freeEVarsList (Pattern.evar x : Pattern Sig) = [x] := by simp [freeEVarsList]
@[simp] theorem freeEVarsList_svar (X : SVar) :
    freeEVarsList (Pattern.svar X : Pattern Sig) = [] := by simp [freeEVarsList]
@[simp] theorem freeEVarsList_const (σ : Sig) :
    freeEVarsList (Pattern.const σ : Pattern Sig) = [] := by simp [freeEVarsList]
@[simp] theorem freeEVarsList_appl (ψ χ : Pattern Sig) :
    freeEVarsList (Pattern.appl ψ χ) = freeEVarsList ψ ++ freeEVarsList χ := by
  simp [freeEVarsList]
@[simp] theorem freeEVarsList_imp (ψ χ : Pattern Sig) :
    freeEVarsList (Pattern.imp ψ χ) = freeEVarsList ψ ++ freeEVarsList χ := by
  simp [freeEVarsList]
@[simp] theorem freeEVarsList_ex (x : EVar) (ψ : Pattern Sig) :
    freeEVarsList (Pattern.ex x ψ) = (freeEVarsList ψ).filter (fun y => decide (y ≠ x)) := by
  simp [freeEVarsList]
@[simp] theorem freeEVarsList_mu (X : SVar) (ψ : Pattern Sig) :
    freeEVarsList (Pattern.mu X ψ) = freeEVarsList ψ := by simp [freeEVarsList]

theorem mem_freeEVarsList_iff {φ : Pattern Sig} {x : EVar} :
    x ∈ freeEVarsList φ ↔ x ∈ freeEVar φ := by induction φ using Pattern.ind <;> simp [*]

/-- Computable list of free set variables occurring in `φ`. -/
def freeSVarsList (φ : Pattern Sig) : List SVar :=
  Pattern.fold (fun _ => []) (fun X => [X]) (fun _ => []) (fun a b _ _ => a ++ b)
    (fun a b _ _ => a ++ b) (fun a _ _ => a) (fun a X _ => a.filter (fun Y => decide (Y ≠ X))) φ

theorem freeSVarsList_def (φ : Pattern Sig) : freeSVarsList φ = Pattern.fold (fun _ => [])
    (fun X => [X]) (fun _ => []) (fun a b _ _ => a ++ b) (fun a b _ _ => a ++ b)
    (fun a _ _ => a) (fun a X _ => a.filter (fun Y => decide (Y ≠ X))) φ := by rw [freeSVarsList]

@[simp] theorem freeSVarsList_evar (x : EVar) :
    freeSVarsList (Pattern.evar x : Pattern Sig) = [] := by simp [freeSVarsList]
@[simp] theorem freeSVarsList_svar (X : SVar) :
    freeSVarsList (Pattern.svar X : Pattern Sig) = [X] := by simp [freeSVarsList]
@[simp] theorem freeSVarsList_const (σ : Sig) :
    freeSVarsList (Pattern.const σ : Pattern Sig) = [] := by simp [freeSVarsList]
@[simp] theorem freeSVarsList_appl (ψ χ : Pattern Sig) :
    freeSVarsList (Pattern.appl ψ χ) = freeSVarsList ψ ++ freeSVarsList χ := by
  simp [freeSVarsList]
@[simp] theorem freeSVarsList_imp (ψ χ : Pattern Sig) :
    freeSVarsList (Pattern.imp ψ χ) = freeSVarsList ψ ++ freeSVarsList χ := by
  simp [freeSVarsList]
@[simp] theorem freeSVarsList_ex (x : EVar) (ψ : Pattern Sig) :
    freeSVarsList (Pattern.ex x ψ) = freeSVarsList ψ := by simp [freeSVarsList]
@[simp] theorem freeSVarsList_mu (X : SVar) (ψ : Pattern Sig) :
    freeSVarsList (Pattern.mu X ψ) = (freeSVarsList ψ).filter (fun Y => decide (Y ≠ X)) := by
  simp [freeSVarsList]

theorem mem_freeSVarsList_iff {φ : Pattern Sig} {X : SVar} :
    X ∈ freeSVarsList φ ↔ X ∈ freeSVar φ := by induction φ using Pattern.ind <;> simp [*]

/-- Computable Boolean decision procedure for `IsFreeForE x δ φ`. -/
def isFreeForEBool (x : EVar) (δ φ : Pattern Sig) : Bool :=
  let fE := freeEVarsList δ; let fS := freeSVarsList δ
  Pattern.fold (fun _ => true) (fun _ => true) (fun _ => true)
    (fun a b _ _ => a && b) (fun a b _ _ => a && b)
    (fun a w ψ => decide (w ∈ fE → x ≠ w → x ∉ freeEVarsList ψ) && a)
    (fun a W ψ => decide (W ∈ fS → x ∉ freeEVarsList ψ) && a) φ

theorem isFreeForEBool_def (x : EVar) (δ φ : Pattern Sig) : isFreeForEBool x δ φ =
    Pattern.fold (fun _ => true) (fun _ => true) (fun _ => true)
      (fun a b _ _ => a && b) (fun a b _ _ => a && b)
      (fun a w ψ => decide (w ∈ freeEVarsList δ → x ≠ w → x ∉ freeEVarsList ψ) && a)
      (fun a W ψ => decide (W ∈ freeSVarsList δ → x ∉ freeEVarsList ψ) && a) φ := by
  rw [isFreeForEBool]

@[simp] theorem isFreeForEBool_evar (x w : EVar) (δ : Pattern Sig) :
    isFreeForEBool x δ (Pattern.evar w) = true := by simp [isFreeForEBool]
@[simp] theorem isFreeForEBool_svar (x : EVar) (W : SVar) (δ : Pattern Sig) :
    isFreeForEBool x δ (Pattern.svar W) = true := by simp [isFreeForEBool]
@[simp] theorem isFreeForEBool_const (x : EVar) (σ : Sig) (δ : Pattern Sig) :
    isFreeForEBool x δ (Pattern.const σ) = true := by simp [isFreeForEBool]
@[simp] theorem isFreeForEBool_appl (x : EVar) (δ ψ χ : Pattern Sig) :
    isFreeForEBool x δ (Pattern.appl ψ χ) =
      (isFreeForEBool x δ ψ && isFreeForEBool x δ χ) := by simp [isFreeForEBool]
@[simp] theorem isFreeForEBool_imp (x : EVar) (δ ψ χ : Pattern Sig) :
    isFreeForEBool x δ (Pattern.imp ψ χ) =
      (isFreeForEBool x δ ψ && isFreeForEBool x δ χ) := by simp [isFreeForEBool]
@[simp] theorem isFreeForEBool_ex (x w : EVar) (δ ψ : Pattern Sig) :
    isFreeForEBool x δ (Pattern.ex w ψ) = (decide (w ∈ freeEVarsList δ → x ≠ w →
      x ∉ freeEVarsList ψ) && isFreeForEBool x δ ψ) := by simp [isFreeForEBool]
@[simp] theorem isFreeForEBool_mu (x : EVar) (W : SVar) (δ ψ : Pattern Sig) :
    isFreeForEBool x δ (Pattern.mu W ψ) =
      (decide (W ∈ freeSVarsList δ → x ∉ freeEVarsList ψ) && isFreeForEBool x δ ψ) := by
  simp [isFreeForEBool]

theorem isFreeForEBool_eq_true_iff (x : EVar) (δ φ : Pattern Sig) :
    isFreeForEBool x δ φ = true ↔ IsFreeForE x δ φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    simp only [isFreeForEBool_appl, Bool.and_eq_true, ih1, ih2, isFreeForE_appl]
  | himp _ _ ih1 ih2 =>
    simp only [isFreeForEBool_imp, Bool.and_eq_true, ih1, ih2, isFreeForE_imp]
  | hex _ _ ih =>
    simp only [isFreeForEBool_ex, Bool.and_eq_true, decide_eq_true_eq, mem_freeEVarsList_iff,
      ih, isFreeForE_ex]
  | hmu _ _ ih =>
    simp only [isFreeForEBool_mu, Bool.and_eq_true, decide_eq_true_eq, mem_freeSVarsList_iff,
      mem_freeEVarsList_iff, ih, isFreeForE_mu]

/-- Computable Boolean decision procedure for `IsFreeForS X δ φ`. -/
def isFreeForSBool (X : SVar) (δ φ : Pattern Sig) : Bool :=
  let fE := freeEVarsList δ; let fS := freeSVarsList δ
  Pattern.fold (fun _ => true) (fun _ => true) (fun _ => true)
    (fun a b _ _ => a && b) (fun a b _ _ => a && b)
    (fun a w ψ => decide (w ∈ fE → X ∉ freeSVarsList ψ) && a)
    (fun a W ψ => decide (W ∈ fS → X ≠ W → X ∉ freeSVarsList ψ) && a) φ

theorem isFreeForSBool_def (X : SVar) (δ φ : Pattern Sig) : isFreeForSBool X δ φ =
    Pattern.fold (fun _ => true) (fun _ => true) (fun _ => true)
      (fun a b _ _ => a && b) (fun a b _ _ => a && b)
      (fun a w ψ => decide (w ∈ freeEVarsList δ → X ∉ freeSVarsList ψ) && a)
      (fun a W ψ => decide (W ∈ freeSVarsList δ → X ≠ W → X ∉ freeSVarsList ψ) && a) φ := by
  rw [isFreeForSBool]

@[simp] theorem isFreeForSBool_evar (X : SVar) (w : EVar) (δ : Pattern Sig) :
    isFreeForSBool X δ (Pattern.evar w) = true := by simp [isFreeForSBool]
@[simp] theorem isFreeForSBool_svar (X W : SVar) (δ : Pattern Sig) :
    isFreeForSBool X δ (Pattern.svar W) = true := by simp [isFreeForSBool]
@[simp] theorem isFreeForSBool_const (X : SVar) (σ : Sig) (δ : Pattern Sig) :
    isFreeForSBool X δ (Pattern.const σ) = true := by simp [isFreeForSBool]
@[simp] theorem isFreeForSBool_appl (X : SVar) (δ ψ χ : Pattern Sig) :
    isFreeForSBool X δ (Pattern.appl ψ χ) =
      (isFreeForSBool X δ ψ && isFreeForSBool X δ χ) := by simp [isFreeForSBool]
@[simp] theorem isFreeForSBool_imp (X : SVar) (δ ψ χ : Pattern Sig) :
    isFreeForSBool X δ (Pattern.imp ψ χ) =
      (isFreeForSBool X δ ψ && isFreeForSBool X δ χ) := by simp [isFreeForSBool]
@[simp] theorem isFreeForSBool_ex (X : SVar) (w : EVar) (δ ψ : Pattern Sig) :
    isFreeForSBool X δ (Pattern.ex w ψ) =
      (decide (w ∈ freeEVarsList δ → X ∉ freeSVarsList ψ) && isFreeForSBool X δ ψ) := by
  simp [isFreeForSBool]
@[simp] theorem isFreeForSBool_mu (X W : SVar) (δ ψ : Pattern Sig) :
    isFreeForSBool X δ (Pattern.mu W ψ) = (decide (W ∈ freeSVarsList δ → X ≠ W →
      X ∉ freeSVarsList ψ) && isFreeForSBool X δ ψ) := by simp [isFreeForSBool]

theorem isFreeForSBool_eq_true_iff (X : SVar) (δ φ : Pattern Sig) :
    isFreeForSBool X δ φ = true ↔ IsFreeForS X δ φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    simp only [isFreeForSBool_appl, Bool.and_eq_true, ih1, ih2, isFreeForS_appl]
  | himp _ _ ih1 ih2 =>
    simp only [isFreeForSBool_imp, Bool.and_eq_true, ih1, ih2, isFreeForS_imp]
  | hex _ _ ih =>
    simp only [isFreeForSBool_ex, Bool.and_eq_true, decide_eq_true_eq, mem_freeEVarsList_iff,
      mem_freeSVarsList_iff, ih, isFreeForS_ex]
  | hmu _ _ ih =>
    simp only [isFreeForSBool_mu, Bool.and_eq_true, decide_eq_true_eq, mem_freeSVarsList_iff,
      ih, isFreeForS_mu]

end ComputableListsAndDecidability

section FreeSubstitution

variable {Sig : Type u}

theorem boundEVar_subset_occEVar {φ : Pattern Sig} {x : EVar} (h : BoundEVar φ x) :
    x ∈ occEVar φ := by
  rw [boundEVar_def] at h; obtain ⟨k, hk⟩ := h; rw [occursBoundEVarAt_iff] at hk
  exact occEVar_iff_mem_expr.mpr (List.mem_of_getElem? hk.1)

theorem boundSVar_subset_occSVar {φ : Pattern Sig} {X : SVar} (h : BoundSVar φ X) :
    X ∈ occSVar φ := by
  rw [boundSVar_def] at h; obtain ⟨k, hk⟩ := h; rw [occursBoundSVarAt_iff] at hk
  exact occSVar_iff_mem_expr.mpr (List.mem_of_getElem? hk.1)

private def listMax : List ℕ → ℕ
  | [] => 0
  | n :: ns => max n (listMax ns)

private theorem le_listMax {n : ℕ} {ns : List ℕ} (h : n ∈ ns) : n ≤ listMax ns := by
  induction ns with
  | nil => simp at h
  | cons m ms ih =>
    simp only [List.mem_cons] at h; rcases h with rfl | h
    · exact le_max_left n (listMax ms)
    · exact (ih h).trans (le_max_right m (listMax ms))

/-- Maximum element-variable index occurring in `φ` or `δ` (`AML-substitution-free.tex:37`). -/
private def maxEVarBound (φ δ : Pattern Sig) : ℕ :=
  listMax (occEVarsList φ ++ occEVarsList δ)

/-- Maximum set-variable index occurring in `φ` or `δ` (`AML-substitution-free.tex:39`). -/
private def maxSVarBound (φ δ : Pattern Sig) : ℕ :=
  listMax (occSVarsList φ ++ occSVarsList δ)

/-- First fresh element-variable index strictly above all indices in `φ` or `δ`. -/
def freshBaseE (φ δ : Pattern Sig) : ℕ := maxEVarBound φ δ + 1

/-- First fresh set-variable index strictly above all indices in `φ` or `δ`. -/
def freshBaseS (φ δ : Pattern Sig) : ℕ := maxSVarBound φ δ + 1

theorem lt_freshBaseE_left {φ δ : Pattern Sig} {x : EVar} (hx : x ∈ occEVar φ) :
    x < freshBaseE φ δ :=
  Nat.lt_succ_of_le (le_listMax (List.mem_append_left _ (mem_occEVarsList_iff.mpr hx)))

theorem lt_freshBaseE_right {φ δ : Pattern Sig} {x : EVar} (hx : x ∈ occEVar δ) :
    x < freshBaseE φ δ :=
  Nat.lt_succ_of_le (le_listMax (List.mem_append_right _ (mem_occEVarsList_iff.mpr hx)))

theorem lt_freshBaseS_left {φ δ : Pattern Sig} {X : SVar} (hX : X ∈ occSVar φ) :
    X < freshBaseS φ δ :=
  Nat.lt_succ_of_le (le_listMax (List.mem_append_left _ (mem_occSVarsList_iff.mpr hX)))

theorem lt_freshBaseS_right {φ δ : Pattern Sig} {X : SVar} (hX : X ∈ occSVar δ) :
    X < freshBaseS φ δ :=
  Nat.lt_succ_of_le (le_listMax (List.mem_append_right _ (mem_occSVarsList_iff.mpr hX)))

/-- Duplicate-free list of element variables occurring bound in `φ` and occurring in `δ`. -/
def sharedBoundEVars (φ δ : Pattern Sig) : List EVar :=
  ((boundEVarsList φ).filter (fun u => decide (u ∈ occEVarsList δ))).dedup

/-- Duplicate-free list of set variables occurring bound in `φ` and occurring in `δ`. -/
def sharedBoundSVars (φ δ : Pattern Sig) : List SVar :=
  ((boundSVarsList φ).filter (fun U => decide (U ∈ occSVarsList δ))).dedup

theorem nodup_sharedBoundEVars (φ δ : Pattern Sig) : (sharedBoundEVars φ δ).Nodup :=
  List.nodup_dedup _

theorem nodup_sharedBoundSVars (φ δ : Pattern Sig) : (sharedBoundSVars φ δ).Nodup :=
  List.nodup_dedup _

theorem mem_sharedBoundEVars_iff {φ δ : Pattern Sig} {u : EVar} :
    u ∈ sharedBoundEVars φ δ ↔ BoundEVar φ u ∧ u ∈ occEVar δ := by
  simp [sharedBoundEVars, List.mem_dedup, mem_boundEVarsList_iff, mem_occEVarsList_iff]

theorem mem_sharedBoundSVars_iff {φ δ : Pattern Sig} {U : SVar} :
    U ∈ sharedBoundSVars φ δ ↔ BoundSVar φ U ∧ U ∈ occSVar δ := by
  simp [sharedBoundSVars, List.mem_dedup, mem_boundSVarsList_iff, mem_occSVarsList_iff]

/-- Sequential bounded renaming `Subb^{u_1}_{base} ... Subb^{u_k}_{base+k-1} φ`. -/
def renameBoundEVars (base : ℕ) : List EVar → Pattern Sig → Pattern Sig
  | [], φ => φ
  | u :: us, φ => subbE u base (renameBoundEVars (base + 1) us φ)

@[simp] theorem renameBoundEVars_nil (base : ℕ) (φ : Pattern Sig) :
    renameBoundEVars base [] φ = φ := by rw [renameBoundEVars]

@[simp] theorem renameBoundEVars_cons (base : ℕ) (u : EVar) (us : List EVar) (φ : Pattern Sig) :
    renameBoundEVars base (u :: us) φ =
      subbE u base (renameBoundEVars (base + 1) us φ) := by rw [renameBoundEVars]

/-- Sequential bounded renaming `Subb^{U_1}_{base} ... Subb^{U_p}_{base+p-1} φ`. -/
def renameBoundSVars (base : ℕ) : List SVar → Pattern Sig → Pattern Sig
  | [], φ => φ
  | U :: Us, φ => subbS U base (renameBoundSVars (base + 1) Us φ)

@[simp] theorem renameBoundSVars_nil (base : ℕ) (φ : Pattern Sig) :
    renameBoundSVars base [] φ = φ := by rw [renameBoundSVars]

@[simp] theorem renameBoundSVars_cons (base : ℕ) (U : SVar) (Us : List SVar) (φ : Pattern Sig) :
    renameBoundSVars base (U :: Us) φ =
      subbS U base (renameBoundSVars (base + 1) Us φ) := by rw [renameBoundSVars]

/-- Deterministic capture-avoiding renamed pattern `θ`
(`AML-substitution-free.tex:12-14, 27-29, 34-42`). -/
def renameBoundVars (φ δ : Pattern Sig) : Pattern Sig :=
  renameBoundSVars (freshBaseS φ δ) (sharedBoundSVars φ δ)
    (renameBoundEVars (freshBaseE φ δ) (sharedBoundEVars φ δ) φ)

theorem renameBoundVars_def (φ δ : Pattern Sig) : renameBoundVars φ δ =
    renameBoundSVars (freshBaseS φ δ) (sharedBoundSVars φ δ)
      (renameBoundEVars (freshBaseE φ δ) (sharedBoundEVars φ δ) φ) := by rw [renameBoundVars]

private theorem renameBoundEVars_spec (φ : Pattern Sig) (us : List EVar) :
    ∀ (base : ℕ), (∀ v ∈ occEVar φ, v < base) →
      (∀ w, w ∈ occEVar (renameBoundEVars base us φ) → w ∈ occEVar φ ∨ base ≤ w) ∧
      (∀ w, BoundEVar (renameBoundEVars base us φ) w →
        base ≤ w ∨ (w ∉ us ∧ BoundEVar φ w)) ∧
      freeEVar (renameBoundEVars base us φ) = freeEVar φ ∧
      freeSVar (renameBoundEVars base us φ) = freeSVar φ ∧
      occSVar (renameBoundEVars base us φ) = occSVar φ ∧
      (∀ W, BoundSVar (renameBoundEVars base us φ) W ↔ BoundSVar φ W) := by
  induction us with
  | nil =>
    exact fun _ _ => ⟨fun _ h => Or.inl h, fun _ h => Or.inr ⟨by simp, h⟩, rfl, rfl, rfl,
      fun _ => Iff.rfl⟩
  | cons u us ih =>
    intro base hbase
    obtain ⟨hocc, hbnd, hfreeE, hfreeS, hoccS, hbndS⟩ :=
      ih (base + 1) (fun v hv => Nat.lt_succ_of_le (Nat.le_of_lt (hbase v hv)))
    have hbase_free : base ∉ freeEVar (renameBoundEVars (base + 1) us φ) := by
      rw [hfreeE]; exact fun hm => Nat.lt_irrefl base (hbase base (freeEVar_subset_occEVar hm))
    refine ⟨?_, ?_, ?_, by simpa using hfreeS, by simpa using hoccS, by simpa using hbndS⟩
    · intro w hw; simp only [renameBoundEVars_cons] at hw
      rcases occEVar_subbE_subset u base _ hw with rfl | hwψ
      · exact Or.inr (le_refl _)
      · exact (hocc w hwψ).imp_right Nat.le_of_succ_le
    · intro w hw; simp only [renameBoundEVars_cons] at hw
      rcases boundEVar_subbE_imp hw with rfl | ⟨hwu, hwψ⟩
      · exact Or.inl (le_refl _)
      · exact (hbnd w hwψ).imp Nat.le_of_succ_le (fun ⟨hwus, hwφ⟩ => ⟨by simp [hwu, hwus], hwφ⟩)
    · rw [renameBoundEVars_cons, freeEVar_subbE_of_not_mem hbase_free, hfreeE]

private theorem renameBoundSVars_spec (φ : Pattern Sig) (Us : List SVar) :
    ∀ (base : ℕ), (∀ V ∈ occSVar φ, V < base) →
      (∀ W, W ∈ occSVar (renameBoundSVars base Us φ) → W ∈ occSVar φ ∨ base ≤ W) ∧
      (∀ W, BoundSVar (renameBoundSVars base Us φ) W →
        base ≤ W ∨ (W ∉ Us ∧ BoundSVar φ W)) ∧
      freeSVar (renameBoundSVars base Us φ) = freeSVar φ ∧
      freeEVar (renameBoundSVars base Us φ) = freeEVar φ ∧
      occEVar (renameBoundSVars base Us φ) = occEVar φ ∧
      (∀ w, BoundEVar (renameBoundSVars base Us φ) w ↔ BoundEVar φ w) := by
  induction Us with
  | nil =>
    exact fun _ _ => ⟨fun _ h => Or.inl h, fun _ h => Or.inr ⟨by simp, h⟩, rfl, rfl, rfl,
      fun _ => Iff.rfl⟩
  | cons U Us ih =>
    intro base hbase
    obtain ⟨hocc, hbnd, hfreeS, hfreeE, hoccE, hbndE⟩ :=
      ih (base + 1) (fun V hV => Nat.lt_succ_of_le (Nat.le_of_lt (hbase V hV)))
    have hbase_free : base ∉ freeSVar (renameBoundSVars (base + 1) Us φ) := by
      rw [hfreeS]; exact fun hm => Nat.lt_irrefl base (hbase base (freeSVar_subset_occSVar hm))
    refine ⟨?_, ?_, ?_, by simpa using hfreeE, by simpa using hoccE, by simpa using hbndE⟩
    · intro W hW; simp only [renameBoundSVars_cons] at hW
      rcases occSVar_subbS_subset U base _ hW with rfl | hWψ
      · exact Or.inr (le_refl _)
      · exact (hocc W hWψ).imp_right Nat.le_of_succ_le
    · intro W hW; simp only [renameBoundSVars_cons] at hW
      rcases boundSVar_subbS_imp hW with rfl | ⟨hWU, hWψ⟩
      · exact Or.inl (le_refl _)
      · exact (hbnd W hWψ).imp Nat.le_of_succ_le (fun ⟨hWUs, hWφ⟩ => ⟨by simp [hWU, hWUs], hWφ⟩)
    · rw [renameBoundSVars_cons, freeSVar_subbS_of_not_mem hbase_free, hfreeS]

private theorem renameBoundVars_spec (φ δ : Pattern Sig) :
    freeEVar (renameBoundVars φ δ) = freeEVar φ ∧
    freeSVar (renameBoundVars φ δ) = freeSVar φ ∧
    (∀ z ∈ occEVar δ, ¬ BoundEVar (renameBoundVars φ δ) z) ∧
    (∀ Z ∈ occSVar δ, ¬ BoundSVar (renameBoundVars φ δ) Z) := by
  have hE := renameBoundEVars_spec φ (sharedBoundEVars φ δ) (freshBaseE φ δ)
    (fun _ h => lt_freshBaseE_left h)
  have hS := renameBoundSVars_spec (renameBoundEVars (freshBaseE φ δ) (sharedBoundEVars φ δ) φ)
    (sharedBoundSVars φ δ) (freshBaseS φ δ)
    (fun V hV => lt_freshBaseS_left (hE.2.2.2.2.1 ▸ hV))
  refine ⟨by rw [renameBoundVars, hS.2.2.2.1, hE.2.2.1],
    by rw [renameBoundVars, hS.2.2.1, hE.2.2.2.1], fun z hz hb => ?_, fun Z hZ hb => ?_⟩
  · rw [renameBoundVars, hS.2.2.2.2.2] at hb
    rcases hE.2.1 z hb with hge | ⟨hnot, hbφ⟩
    · exact Nat.not_le_of_gt (lt_freshBaseE_right hz) hge
    · exact hnot (mem_sharedBoundEVars_iff.mpr ⟨hbφ, hz⟩)
  · rw [renameBoundVars] at hb
    rcases hS.2.1 Z hb with hge | ⟨hnot, hbψ⟩
    · exact Nat.not_le_of_gt (lt_freshBaseS_right hZ) hge
    · exact hnot (mem_sharedBoundSVars_iff.mpr ⟨(hE.2.2.2.2.2 Z).mp hbψ, hZ⟩)

theorem freeEVar_renameBoundVars (φ δ : Pattern Sig) :
    freeEVar (renameBoundVars φ δ) = freeEVar φ := (renameBoundVars_spec φ δ).1

theorem freeSVar_renameBoundVars (φ δ : Pattern Sig) :
    freeSVar (renameBoundVars φ δ) = freeSVar φ := (renameBoundVars_spec φ δ).2.1

theorem not_boundEVar_renameBoundVars {φ δ : Pattern Sig} {z : EVar} (hz : z ∈ occEVar δ) :
    ¬ BoundEVar (renameBoundVars φ δ) z := (renameBoundVars_spec φ δ).2.2.1 z hz

theorem not_boundSVar_renameBoundVars {φ δ : Pattern Sig} {Z : SVar} (hZ : Z ∈ occSVar δ) :
    ¬ BoundSVar (renameBoundVars φ δ) Z := (renameBoundVars_spec φ δ).2.2.2 Z hZ

theorem isFreeForE_renameVars (x : EVar) (δ φ : Pattern Sig) :
    IsFreeForE x δ (renameBoundVars φ δ) :=
  isFreeForE_of_not_bound
    (fun _ hz => not_boundEVar_renameBoundVars (freeEVar_subset_occEVar hz))
    (fun _ hZ => not_boundSVar_renameBoundVars (freeSVar_subset_occSVar hZ))

theorem isFreeForS_renameVars (X : SVar) (δ φ : Pattern Sig) :
    IsFreeForS X δ (renameBoundVars φ δ) :=
  isFreeForS_of_not_bound
    (fun _ hz => not_boundEVar_renameBoundVars (freeEVar_subset_occEVar hz))
    (fun _ hZ => not_boundSVar_renameBoundVars (freeSVar_subset_occSVar hZ))

theorem renameBoundVars_preserves_rel {P : Pattern Sig → Prop}
    (hE : ∀ (u z : EVar) (ψ : Pattern Sig), z ∉ occEVar ψ → P ψ → P (subbE u z ψ))
    (hS : ∀ (U Z : SVar) (ψ : Pattern Sig), Z ∉ occSVar ψ → P ψ → P (subbS U Z ψ))
    {φ δ : Pattern Sig} (hφ : P φ) : P (renameBoundVars φ δ) := by
  have hstepE : ∀ us base, (∀ v ∈ occEVar φ, v < base) → P (renameBoundEVars base us φ) := by
    intro us; induction us with
    | nil => intro _ _; exact hφ
    | cons u us ih =>
      intro base hbase
      have hb' : ∀ v ∈ occEVar φ, v < base + 1 := fun v hv => Nat.lt_succ_of_lt (hbase v hv)
      exact hE u base _ (fun hm => ((renameBoundEVars_spec φ us (base + 1) hb').1 base hm).elim
        (fun h1 => Nat.lt_irrefl base (hbase base h1)) (by omega)) (ih (base + 1) hb')
  have hEspec := renameBoundEVars_spec φ (sharedBoundEVars φ δ) (freshBaseE φ δ)
    (fun _ h => lt_freshBaseE_left h)
  have hstepS : ∀ (ψ : Pattern Sig) Us base, P ψ → (∀ V ∈ occSVar ψ, V < base) →
      P (renameBoundSVars base Us ψ) := by
    intro ψ Us; induction Us with
    | nil => intro _ hψ _; exact hψ
    | cons U Us ih =>
      intro base hψ hbase
      have hb' : ∀ V ∈ occSVar ψ, V < base + 1 := fun V hV => Nat.lt_succ_of_lt (hbase V hV)
      exact hS U base _ (fun hm => ((renameBoundSVars_spec ψ Us (base + 1) hb').1 base hm).elim
        (fun h1 => Nat.lt_irrefl base (hbase base h1)) (by omega)) (ih (base + 1) hψ hb')
  exact hstepS _ (sharedBoundSVars φ δ) (freshBaseS φ δ)
    (hstepE _ _ (fun _ h => lt_freshBaseE_left h))
    (fun V hV => lt_freshBaseS_left (hEspec.2.2.2.2.1 ▸ hV))

/-- Capture-avoiding (free) element-variable substitution `FSub^x_δ φ`
(`AML-substitution-free.tex`). -/
def freeSubE (x : EVar) (δ φ : Pattern Sig) : Pattern Sig :=
  if isFreeForEBool x δ φ then subfE x δ φ else subfE x δ (renameBoundVars φ δ)

theorem freeSubE_def (x : EVar) (δ φ : Pattern Sig) : freeSubE x δ φ =
    if isFreeForEBool x δ φ then subfE x δ φ else subfE x δ (renameBoundVars φ δ) := by
  rw [freeSubE]

/-- Capture-avoiding (free) set-variable substitution `FSub^X_δ φ`
(`AML-substitution-free.tex`). -/
def freeSubS (X : SVar) (δ φ : Pattern Sig) : Pattern Sig :=
  if isFreeForSBool X δ φ then subfS X δ φ else subfS X δ (renameBoundVars φ δ)

theorem freeSubS_def (X : SVar) (δ φ : Pattern Sig) : freeSubS X δ φ =
    if isFreeForSBool X δ φ then subfS X δ φ else subfS X δ (renameBoundVars φ δ) := by
  rw [freeSubS]

theorem freeSubE_of_isFreeForE {x : EVar} {δ φ : Pattern Sig} (h : IsFreeForE x δ φ) :
    freeSubE x δ φ = subfE x δ φ := by
  rw [freeSubE, (isFreeForEBool_eq_true_iff x δ φ).mpr h]; rfl

theorem freeSubE_of_not_isFreeForE {x : EVar} {δ φ : Pattern Sig} (h : ¬ IsFreeForE x δ φ) :
    freeSubE x δ φ = subfE x δ (renameBoundVars φ δ) := by
  rw [freeSubE, Bool.eq_false_iff.mpr fun hv => h ((isFreeForEBool_eq_true_iff x δ φ).mp hv)]; rfl

theorem freeSubS_of_isFreeForS {X : SVar} {δ φ : Pattern Sig} (h : IsFreeForS X δ φ) :
    freeSubS X δ φ = subfS X δ φ := by
  rw [freeSubS, (isFreeForSBool_eq_true_iff X δ φ).mpr h]; rfl

theorem freeSubS_of_not_isFreeForS {X : SVar} {δ φ : Pattern Sig} (h : ¬ IsFreeForS X δ φ) :
    freeSubS X δ φ = subfS X δ (renameBoundVars φ δ) := by
  rw [freeSubS, Bool.eq_false_iff.mpr fun hv => h ((isFreeForSBool_eq_true_iff X δ φ).mp hv)]; rfl

@[simp] theorem freeSubE_self (x : EVar) (φ : Pattern Sig) :
    freeSubE x (Pattern.evar x) φ = φ := by
  rw [freeSubE_of_isFreeForE (isFreeForE_self x φ), subfE_self]

@[simp] theorem freeSubS_self (X : SVar) (φ : Pattern Sig) :
    freeSubS X (Pattern.svar X) φ = φ := by
  rw [freeSubS_of_isFreeForS (isFreeForS_self X φ), subfS_self]

theorem freeSubE_isPattern (x : EVar) (δ φ : Pattern Sig) : IsPattern (freeSubE x δ φ).expr :=
  (freeSubE x δ φ).isPattern

theorem freeSubS_isPattern (X : SVar) (δ φ : Pattern Sig) : IsPattern (freeSubS X δ φ).expr :=
  (freeSubS X δ φ).isPattern

theorem freeEVar_freeSubE_subset (x : EVar) (δ φ : Pattern Sig) :
    freeEVar (freeSubE x δ φ) ⊆ (freeEVar φ \ {x}) ∪ freeEVar δ := by
  by_cases h : IsFreeForE x δ φ
  · rw [freeSubE_of_isFreeForE h]; exact freeEVar_subfE_subset x δ φ
  · rw [freeSubE_of_not_isFreeForE h, ← freeEVar_renameBoundVars φ δ]
    exact freeEVar_subfE_subset x δ _

theorem freeSVar_freeSubE_subset (x : EVar) (δ φ : Pattern Sig) :
    freeSVar (freeSubE x δ φ) ⊆ freeSVar φ ∪ freeSVar δ := by
  by_cases h : IsFreeForE x δ φ
  · rw [freeSubE_of_isFreeForE h]; exact freeSVar_subfE_subset x δ φ
  · rw [freeSubE_of_not_isFreeForE h, ← freeSVar_renameBoundVars φ δ]
    exact freeSVar_subfE_subset x δ _

theorem freeSVar_freeSubS_subset (X : SVar) (δ φ : Pattern Sig) :
    freeSVar (freeSubS X δ φ) ⊆ (freeSVar φ \ {X}) ∪ freeSVar δ := by
  by_cases h : IsFreeForS X δ φ
  · rw [freeSubS_of_isFreeForS h]; exact freeSVar_subfS_subset X δ φ
  · rw [freeSubS_of_not_isFreeForS h, ← freeSVar_renameBoundVars φ δ]
    exact freeSVar_subfS_subset X δ _

theorem freeEVar_freeSubS_subset (X : SVar) (δ φ : Pattern Sig) :
    freeEVar (freeSubS X δ φ) ⊆ freeEVar φ ∪ freeEVar δ := by
  by_cases h : IsFreeForS X δ φ
  · rw [freeSubS_of_isFreeForS h]; exact freeEVar_subfS_subset X δ φ
  · rw [freeSubS_of_not_isFreeForS h, ← freeEVar_renameBoundVars φ δ]
    exact freeEVar_subfS_subset X δ _

theorem freeEVar_freeSubE_of_mem {x : EVar} {δ φ : Pattern Sig} (hx : x ∈ freeEVar φ) :
    freeEVar (freeSubE x δ φ) = (freeEVar φ \ {x}) ∪ freeEVar δ := by
  by_cases h : IsFreeForE x δ φ
  · rw [freeSubE_of_isFreeForE h]; exact freeEVar_subfE_of_isFreeForE h hx
  · rw [freeSubE_of_not_isFreeForE h, freeEVar_subfE_of_isFreeForE (isFreeForE_renameVars x δ φ)
      ((freeEVar_renameBoundVars φ δ).symm ▸ hx), freeEVar_renameBoundVars]

theorem freeSVar_freeSubE_of_mem {x : EVar} {δ φ : Pattern Sig} (hx : x ∈ freeEVar φ) :
    freeSVar (freeSubE x δ φ) = freeSVar φ ∪ freeSVar δ := by
  by_cases h : IsFreeForE x δ φ
  · rw [freeSubE_of_isFreeForE h]; exact freeSVar_subfE_of_isFreeForE h hx
  · rw [freeSubE_of_not_isFreeForE h, freeSVar_subfE_of_isFreeForE (isFreeForE_renameVars x δ φ)
      ((freeEVar_renameBoundVars φ δ).symm ▸ hx), freeSVar_renameBoundVars]

theorem freeSVar_freeSubS_of_mem {X : SVar} {δ φ : Pattern Sig} (hX : X ∈ freeSVar φ) :
    freeSVar (freeSubS X δ φ) = (freeSVar φ \ {X}) ∪ freeSVar δ := by
  by_cases h : IsFreeForS X δ φ
  · rw [freeSubS_of_isFreeForS h]; exact freeSVar_subfS_of_isFreeForS h hX
  · rw [freeSubS_of_not_isFreeForS h, freeSVar_subfS_of_isFreeForS (isFreeForS_renameVars X δ φ)
      ((freeSVar_renameBoundVars φ δ).symm ▸ hX), freeSVar_renameBoundVars]

theorem freeEVar_freeSubS_of_mem {X : SVar} {δ φ : Pattern Sig} (hX : X ∈ freeSVar φ) :
    freeEVar (freeSubS X δ φ) = freeEVar φ ∪ freeEVar δ := by
  by_cases h : IsFreeForS X δ φ
  · rw [freeSubS_of_isFreeForS h]; exact freeEVar_subfS_of_isFreeForS h hX
  · rw [freeSubS_of_not_isFreeForS h, freeEVar_subfS_of_isFreeForS (isFreeForS_renameVars X δ φ)
      ((freeSVar_renameBoundVars φ δ).symm ▸ hX), freeEVar_renameBoundVars]

end FreeSubstitution

end Papers.arxiv_2506_10088
