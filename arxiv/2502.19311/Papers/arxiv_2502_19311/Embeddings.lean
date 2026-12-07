module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmüller, "Faithful Logic
   Embeddings in HOL -- Deep and Shallow", arXiv:2502.19311 (v3),
   https://arxiv.org/abs/2502.19311. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Logic.NonClassical.KripkeSemantics

/-!
# Deep and Shallow Embeddings of Propositional Modal Logic in HOL

Formalization of the relational preliminaries (`PMLinHOL_preliminaries.thy`), the deep embedding
`PmlFormula` (`PMLinHOL_deep.thy`), the maximal shallow embedding `MaxShallowFormula`
(`PMLinHOL_shallow.thy`), and the minimal shallow embedding `MinShallowFormula`
(`PMLinHOL_shallow_minimal.thy`) of propositional modal logic from Christoph Benzmüller,
*Faithful Logic Embeddings in HOL -- Deep and Shallow* (`arXiv:2502.19311v3`), together with
bridges to the canonical `PaperLib` modal carriers `ModalFormula` and `UnimodalFormula`.

All declarations reside in `namespace Papers.arxiv_2502_19311` and are proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

/-! ### Relational preliminaries -/

section RelationalPreliminaries
variable {w : Type v}

/-- Equivalence relation predicate on `w`: reflexivity, symmetry, and transitivity. -/
def EquivalenceRel (R : w → w → Prop) : Prop := Std.Refl R ∧ Std.Symm R ∧ IsTrans w R
/-- Definitional expansion of `EquivalenceRel`. -/
lemma equivalenceRel_def (R : w → w → Prop) :
    EquivalenceRel R = (Std.Refl R ∧ Std.Symm R ∧ IsTrans w R) := by rfl
/-- Characterization of `EquivalenceRel` via `Std.Refl`, `Std.Symm`, and `IsTrans`. -/
@[simp, grind =] theorem equivalenceRel_iff {R : w → w → Prop} :
    EquivalenceRel R ↔ Std.Refl R ∧ Std.Symm R ∧ IsTrans w R := Iff.rfl
/-- Explicit quantifier characterization of `EquivalenceRel`. -/
theorem equivalenceRel_iff_forall {R : w → w → Prop} :
    EquivalenceRel R ↔
      (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ (∀ x y z, R x y → R y z → R x z) :=
  ⟨fun ⟨hr, hs, ht⟩ ↦ ⟨hr.refl, hs.symm, ht.trans⟩,
    fun ⟨hr, hs, ht⟩ ↦ ⟨⟨hr⟩, ⟨hs⟩, ⟨ht⟩⟩⟩
/-- `EquivalenceRel R` coincides with Lean core's `Equivalence R`. -/
theorem equivalenceRel_iff_equivalence {R : w → w → Prop} :
    EquivalenceRel R ↔ Equivalence R :=
  ⟨fun ⟨hr, hs, ht⟩ ↦
      ⟨hr.refl, fun hxy ↦ hs.symm _ _ hxy, fun hxy hyz ↦ ht.trans _ _ _ hxy hyz⟩,
    fun h ↦ ⟨⟨h.refl⟩, ⟨fun _ _ hxy ↦ h.symm hxy⟩, ⟨fun _ _ _ hxy hyz ↦ h.trans hxy hyz⟩⟩⟩

/-- Euclidean relation predicate on `w`: if `R x y` and `R x z`, then `R y z`. -/
def IsEuclidean (R : w → w → Prop) : Prop := ∀ x y z : w, R x y → R x z → R y z
/-- Definitional expansion of `IsEuclidean`. -/
lemma isEuclidean_def (R : w → w → Prop) :
    IsEuclidean R = ∀ x y z : w, R x y → R x z → R y z := by rfl
/-- Unfolding characterization of `IsEuclidean`. -/
@[simp, grind =] theorem isEuclidean_iff {R : w → w → Prop} :
    IsEuclidean R ↔ ∀ x y z : w, R x y → R x z → R y z := Iff.rfl
/-- `IsEuclidean R` agrees with `SetRel.IsEuclidean` on `{p : w × w | R p.1 p.2}`. -/
theorem isEuclidean_iff_setRel {R : w → w → Prop} :
    IsEuclidean R ↔ SetRel.IsEuclidean {p : w × w | R p.1 p.2} :=
  ⟨fun h _ _ _ hxy hxz ↦ h _ _ _ hxy hxz, fun h _ _ _ hxy hxz ↦ h hxy hxz⟩

/-- Converse well-foundedness of `R`: well-foundedness of `flip R`. -/
def ConverseWf (R : w → w → Prop) : Prop := WellFounded (flip R)
/-- Definitional expansion of `ConverseWf`. -/
lemma converseWf_def (R : w → w → Prop) : ConverseWf R = WellFounded (flip R) := by rfl
/-- Unfolding characterization of `ConverseWf`. -/
@[simp, grind =] theorem converseWf_iff {R : w → w → Prop} :
    ConverseWf R ↔ WellFounded (flip R) := Iff.rfl
/-- `ConverseWf R` holds iff well-founded induction holds along the converse of `R`. -/
theorem converseWf_iff_forall_ind {R : w → w → Prop} :
    ConverseWf R ↔ ∀ P : w → Prop, (∀ x, (∀ y, R x y → P y) → P x) → ∀ x, P x :=
  ⟨fun hwf P hind x ↦ (converseWf_iff.mp hwf).induction (C := P) x hind,
    fun hind ↦ converseWf_iff.mpr
      (WellFounded.intro (hind (Acc (flip R)) fun x hacc ↦ Acc.intro x hacc))⟩
/-- `ConverseWf R` holds iff every nonempty subset of `w` has an `R`-maximal element. -/
theorem converseWf_iff_has_max {R : w → w → Prop} :
    ConverseWf R ↔ ∀ S : Set w, S.Nonempty → ∃ m ∈ S, ∀ z ∈ S, ¬ R m z := by
  rw [converseWf_iff]; exact KripkeFrame.wellFounded_inv_iff_has_max R

end RelationalPreliminaries

/-! ### Deep embedding of propositional modal logic -/

section DeepEmbedding

/-- Deeply embedded propositional modal formulas over a propositional signature `S`. -/
inductive PmlFormula (S : Type u) : Type u
  /-- Atomic proposition $a^d$ for $a \in S$. -/
  | atm (a : S) : PmlFormula S
  /-- Deeply embedded negation $\neg^d \varphi$. -/
  | neg (φ : PmlFormula S) : PmlFormula S
  /-- Deeply embedded material implication $\varphi \supset^d \psi$. -/
  | imp (φ ψ : PmlFormula S) : PmlFormula S
  /-- Deeply embedded necessity $\Box^d \varphi$. -/
  | box (φ : PmlFormula S) : PmlFormula S
  deriving DecidableEq

/-- Inhabited instance for `PmlFormula S` when `S` is inhabited. -/
instance instInhabitedPmlFormula (S : Type u) [Inhabited S] : Inhabited (PmlFormula S) :=
  ⟨.atm default⟩

variable {S : Type u} {w : Type v}

/-- Derived deeply embedded disjunction $\varphi \lor^d \psi := \neg^d \varphi \supset^d \psi$. -/
def orD (φ ψ : PmlFormula S) : PmlFormula S := .imp (.neg φ) ψ
/-- Definitional expansion of `orD`. -/
lemma orD_def (φ ψ : PmlFormula S) : orD φ ψ = .imp (.neg φ) ψ := by rfl

/-- Derived deeply embedded conjunction $\varphi \land^d \psi$. -/
def andD (φ ψ : PmlFormula S) : PmlFormula S := .neg (.imp φ (.neg ψ))
/-- Definitional expansion of `andD`. -/
lemma andD_def (φ ψ : PmlFormula S) : andD φ ψ = .neg (.imp φ (.neg ψ)) := by rfl

/-- Derived deeply embedded possibility $\Diamond^d \varphi := \neg^d \Box^d \neg^d \varphi$. -/
def diaD (φ : PmlFormula S) : PmlFormula S := .neg (.box (.neg φ))
/-- Definitional expansion of `diaD`. -/
lemma diaD_def (φ : PmlFormula S) : diaD φ = .neg (.box (.neg φ)) := by rfl

/-- Derived deeply embedded verum $\top^d := p_0^d \supset^d p_0^d$ from witness `p₀ : S`. -/
def topD (p₀ : S) : PmlFormula S := .imp (.atm p₀) (.atm p₀)
/-- Definitional expansion of `topD`. -/
lemma topD_def (p₀ : S) : topD p₀ = .imp (.atm p₀) (.atm p₀) := by rfl

/-- Derived deeply embedded falsum $\bot^d := \neg^d \top^d$ from witness `p₀ : S`. -/
def botD (p₀ : S) : PmlFormula S := .neg (topD p₀)
/-- Definitional expansion of `botD`. -/
lemma botD_def (p₀ : S) : botD p₀ = .neg (topD p₀) := by rfl

namespace PmlNotation
/-- Scoped prefix notation for deeply embedded negation. -/
scoped prefix:75 "~ᵈ " => PmlFormula.neg
/-- Scoped infix notation for deeply embedded implication. -/
scoped infixr:60 " ⊃ᵈ " => PmlFormula.imp
/-- Scoped prefix notation for deeply embedded necessity. -/
scoped prefix:75 "□ᵈ " => PmlFormula.box
/-- Scoped infix notation for deeply embedded disjunction. -/
scoped infixr:65 " ∨ᵈ " => orD
/-- Scoped infix notation for deeply embedded conjunction. -/
scoped infixr:70 " ∧ᵈ " => andD
/-- Scoped prefix notation for deeply embedded possibility. -/
scoped prefix:75 "◇ᵈ " => diaD
end PmlNotation

/-- Relative truth $\langle W, R, V \rangle, x \models^d \varphi$ of a deeply embedded formula
$\varphi$ at world $x$ in model $\langle W, R, V \rangle$. -/
def relativeTruthD (W : Set w) (R : w → w → Prop) (V : S → Set w) (x : w) :
    PmlFormula S → Prop
  | .atm a => x ∈ V a
  | .neg φ => ¬ relativeTruthD W R V x φ
  | .imp φ ψ => relativeTruthD W R V x φ → relativeTruthD W R V x ψ
  | .box φ => ∀ v ∈ W, R x v → relativeTruthD W R V v φ

/-- Definitional match expansion of `relativeTruthD`. -/
lemma relativeTruthD_def (W : Set w) (R : w → w → Prop) (V : S → Set w) (x : w)
    (φ : PmlFormula S) :
    relativeTruthD W R V x φ = match φ with
      | .atm a => x ∈ V a
      | .neg ψ => ¬ relativeTruthD W R V x ψ
      | .imp ψ χ => relativeTruthD W R V x ψ → relativeTruthD W R V x χ
      | .box ψ => ∀ v ∈ W, R x v → relativeTruthD W R V v ψ := by
  cases φ <;> rfl

/-- Atomic clause for `relativeTruthD`. -/
@[simp, grind =] theorem relativeTruthD_atm {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {a : S} : relativeTruthD W R V x (.atm a) ↔ x ∈ V a := Iff.rfl
/-- Negation clause for `relativeTruthD`. -/
@[simp, grind =] theorem relativeTruthD_neg {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {φ : PmlFormula S} :
    relativeTruthD W R V x (.neg φ) ↔ ¬ relativeTruthD W R V x φ := Iff.rfl
/-- Implication clause for `relativeTruthD`. -/
@[simp, grind =] theorem relativeTruthD_imp {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {φ ψ : PmlFormula S} :
    relativeTruthD W R V x (.imp φ ψ) ↔
      (relativeTruthD W R V x φ → relativeTruthD W R V x ψ) := Iff.rfl
/-- Necessity clause for `relativeTruthD`. -/
@[simp, grind =] theorem relativeTruthD_box {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {φ : PmlFormula S} :
    relativeTruthD W R V x (.box φ) ↔ ∀ v ∈ W, R x v → relativeTruthD W R V v φ := Iff.rfl
/-- Disjunction clause for `relativeTruthD`. -/
@[simp, grind =] theorem relativeTruthD_orD {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {φ ψ : PmlFormula S} :
    relativeTruthD W R V x (orD φ ψ) ↔ relativeTruthD W R V x φ ∨ relativeTruthD W R V x ψ := by
  rw [orD_def, relativeTruthD_imp, relativeTruthD_neg]; exact Classical.or_iff_not_imp_left.symm
/-- Conjunction clause for `relativeTruthD`. -/
@[simp, grind =] theorem relativeTruthD_andD {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {φ ψ : PmlFormula S} :
    relativeTruthD W R V x (andD φ ψ) ↔
      relativeTruthD W R V x φ ∧ relativeTruthD W R V x ψ := by
  rw [andD_def, relativeTruthD_neg, relativeTruthD_imp, relativeTruthD_neg]; push Not; rfl
/-- Possibility clause for `relativeTruthD`. -/
@[simp, grind =] theorem relativeTruthD_diaD {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {φ : PmlFormula S} :
    relativeTruthD W R V x (diaD φ) ↔ ∃ v ∈ W, R x v ∧ relativeTruthD W R V v φ := by
  rw [diaD_def, relativeTruthD_neg, relativeTruthD_box]; simp only [relativeTruthD_neg]
  push Not; rfl
/-- Verum clause for `relativeTruthD`: `topD p₀` holds in every model and world. -/
@[simp] theorem relativeTruthD_topD (W : Set w) (R : w → w → Prop) (V : S → Set w) (x : w)
    (p₀ : S) : relativeTruthD W R V x (topD p₀) := by
  rw [topD_def, relativeTruthD_imp]; exact id
/-- Falsum clause for `relativeTruthD`: `botD p₀` fails in every model and world. -/
@[simp] theorem relativeTruthD_botD (W : Set w) (R : w → w → Prop) (V : S → Set w) (x : w)
    (p₀ : S) : ¬ relativeTruthD W R V x (botD p₀) := by
  rw [botD_def, relativeTruthD_neg]; exact fun h ↦ h (relativeTruthD_topD W R V x p₀)

/-- Deep validity of `φ` on fixed world type `w`: truth for all `W : Set w`, `R`, `V`,
and `x ∈ W`. -/
def ValDOn (w : Type v) (φ : PmlFormula S) : Prop :=
  ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x φ
/-- Definitional expansion of `ValDOn`. -/
lemma valDOn_def (w : Type v) (φ : PmlFormula S) :
    ValDOn w φ =
      ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x φ := by rfl
/-- Unfolding characterization of `ValDOn`. -/
@[simp, grind =] theorem valDOn_iff {w : Type v} {φ : PmlFormula S} :
    ValDOn w φ ↔
      ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x φ := Iff.rfl

/-- Universal deep validity of `φ` across all world types `w : Type v`. -/
def ValD.{u₀, v₀} {S : Type u₀} (φ : PmlFormula S) : Prop := ∀ (w : Type v₀), ValDOn w φ
/-- Definitional expansion of `ValD`. -/
lemma valD_def (φ : PmlFormula S) : ValD.{u, v} φ = ∀ (w : Type v), ValDOn w φ := by rfl
/-- Unfolding characterization of `ValD`. -/
@[simp, grind =] theorem valD_iff {φ : PmlFormula S} :
    ValD.{u, v} φ ↔ ∀ (w : Type v), ValDOn w φ := Iff.rfl
/-- Specializing universal deep validity `ValD` to any world type `w`. -/
theorem valDOn_of_valD {φ : PmlFormula S} (h : ValD.{u, v} φ) (w : Type v) : ValDOn w φ := h w

end DeepEmbedding

/-! ### Maximal shallow embedding of propositional modal logic -/

section MaxShallowEmbedding

/-- Maximal shallow modal formulas over signature `S` and world type `w`, taking all semantic
parameters `(W, R, V, x)` explicitly. -/
abbrev MaxShallowFormula (S : Type u) (w : Type v) : Type (max u v) :=
  Set w → (w → w → Prop) → (S → Set w) → w → Prop

variable {S : Type u} {w : Type v}

/-- Maximal shallow atomic formula $a^s$. -/
def atmS (a : S) : MaxShallowFormula S w := fun _ _ V x ↦ x ∈ V a
/-- Definitional expansion of `atmS`. -/
lemma atmS_def (a : S) : (atmS a : MaxShallowFormula S w) = fun _ _ V x ↦ x ∈ V a := by rfl
/-- Evaluation of `atmS` on `(W, R, V, x)`. -/
@[simp, grind =] theorem atmS_apply {a : S} {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} : (atmS a : MaxShallowFormula S w) W R V x ↔ x ∈ V a := Iff.rfl

/-- Maximal shallow negation $\neg^s \varphi$. -/
def negS (φ : MaxShallowFormula S w) : MaxShallowFormula S w := fun W R V x ↦ ¬ φ W R V x
/-- Definitional expansion of `negS`. -/
lemma negS_def (φ : MaxShallowFormula S w) : negS φ = fun W R V x ↦ ¬ φ W R V x := by rfl
/-- Evaluation of `negS` on `(W, R, V, x)`. -/
@[simp, grind =] theorem negS_apply {φ : MaxShallowFormula S w} {W : Set w} {R : w → w → Prop}
    {V : S → Set w} {x : w} : negS φ W R V x ↔ ¬ φ W R V x := Iff.rfl

/-- Maximal shallow implication $\varphi \supset^s \psi$. -/
def impS (φ ψ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  fun W R V x ↦ φ W R V x → ψ W R V x
/-- Definitional expansion of `impS`. -/
lemma impS_def (φ ψ : MaxShallowFormula S w) :
    impS φ ψ = fun W R V x ↦ φ W R V x → ψ W R V x := by rfl
/-- Evaluation of `impS` on `(W, R, V, x)`. -/
@[simp, grind =] theorem impS_apply {φ ψ : MaxShallowFormula S w} {W : Set w} {R : w → w → Prop}
    {V : S → Set w} {x : w} : impS φ ψ W R V x ↔ (φ W R V x → ψ W R V x) := Iff.rfl

/-- Maximal shallow necessity $\Box^s \varphi$. -/
def boxS (φ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  fun W R V x ↦ ∀ v ∈ W, R x v → φ W R V v
/-- Definitional expansion of `boxS`. -/
lemma boxS_def (φ : MaxShallowFormula S w) :
    boxS φ = fun W R V x ↦ ∀ v ∈ W, R x v → φ W R V v := by rfl
/-- Evaluation of `boxS` on `(W, R, V, x)`. -/
@[simp, grind =] theorem boxS_apply {φ : MaxShallowFormula S w} {W : Set w} {R : w → w → Prop}
    {V : S → Set w} {x : w} : boxS φ W R V x ↔ ∀ v ∈ W, R x v → φ W R V v := Iff.rfl

/-- Maximal shallow disjunction $\varphi \lor^s \psi := \neg^s \varphi \supset^s \psi$. -/
def orS (φ ψ : MaxShallowFormula S w) : MaxShallowFormula S w := impS (negS φ) ψ
/-- Definitional expansion of `orS`. -/
lemma orS_def (φ ψ : MaxShallowFormula S w) : orS φ ψ = impS (negS φ) ψ := by rfl
/-- Evaluation of `orS` on `(W, R, V, x)`. -/
@[simp, grind =] theorem orS_apply {φ ψ : MaxShallowFormula S w} {W : Set w} {R : w → w → Prop}
    {V : S → Set w} {x : w} : orS φ ψ W R V x ↔ φ W R V x ∨ ψ W R V x := by
  rw [orS_def, impS_apply, negS_apply]; exact Classical.or_iff_not_imp_left.symm

/-- Maximal shallow conjunction $\varphi \land^s \psi$. -/
def andS (φ ψ : MaxShallowFormula S w) : MaxShallowFormula S w := negS (impS φ (negS ψ))
/-- Definitional expansion of `andS`. -/
lemma andS_def (φ ψ : MaxShallowFormula S w) : andS φ ψ = negS (impS φ (negS ψ)) := by rfl
/-- Evaluation of `andS` on `(W, R, V, x)`. -/
@[simp, grind =] theorem andS_apply {φ ψ : MaxShallowFormula S w} {W : Set w} {R : w → w → Prop}
    {V : S → Set w} {x : w} : andS φ ψ W R V x ↔ φ W R V x ∧ ψ W R V x := by
  rw [andS_def, negS_apply, impS_apply, negS_apply]; push Not; rfl

/-- Maximal shallow possibility $\Diamond^s \varphi := \neg^s \Box^s \neg^s \varphi$. -/
def diaS (φ : MaxShallowFormula S w) : MaxShallowFormula S w := negS (boxS (negS φ))
/-- Definitional expansion of `diaS`. -/
lemma diaS_def (φ : MaxShallowFormula S w) : diaS φ = negS (boxS (negS φ)) := by rfl
/-- Evaluation of `diaS` on `(W, R, V, x)`. -/
@[simp, grind =] theorem diaS_apply {φ : MaxShallowFormula S w} {W : Set w} {R : w → w → Prop}
    {V : S → Set w} {x : w} : diaS φ W R V x ↔ ∃ v ∈ W, R x v ∧ φ W R V v := by
  rw [diaS_def, negS_apply, boxS_apply]; simp only [negS_apply]; push Not; rfl

/-- Maximal shallow verum $\top^s := p_0^s \supset^s p_0^s$ from witness `p₀ : S`. -/
def topS (p₀ : S) : MaxShallowFormula S w := impS (atmS p₀) (atmS p₀)
/-- Definitional expansion of `topS`. -/
lemma topS_def (p₀ : S) :
    (topS p₀ : MaxShallowFormula S w) = impS (atmS p₀) (atmS p₀) := by rfl
/-- Evaluation of `topS` on `(W, R, V, x)`. -/
@[simp] theorem topS_apply (p₀ : S) (W : Set w) (R : w → w → Prop) (V : S → Set w) (x : w) :
    (topS p₀ : MaxShallowFormula S w) W R V x := by
  rw [topS_def, impS_apply]; exact id

/-- Maximal shallow falsum $\bot^s := \neg^s \top^s$ from witness `p₀ : S`. -/
def botS (p₀ : S) : MaxShallowFormula S w := negS (topS p₀)
/-- Definitional expansion of `botS`. -/
lemma botS_def (p₀ : S) : (botS p₀ : MaxShallowFormula S w) = negS (topS p₀) := by rfl
/-- Evaluation of `botS` on `(W, R, V, x)`. -/
@[simp] theorem botS_apply (p₀ : S) (W : Set w) (R : w → w → Prop) (V : S → Set w) (x : w) :
    ¬ (botS p₀ : MaxShallowFormula S w) W R V x := by
  rw [botS_def, negS_apply]; exact fun h ↦ h (topS_apply p₀ W R V x)

/-- Relative truth $\langle W, R, V \rangle, x \models^s \varphi$ for maximal shallow `φ`. -/
def relativeTruthS (W : Set w) (R : w → w → Prop) (V : S → Set w) (x : w)
    (φ : MaxShallowFormula S w) : Prop := φ W R V x
/-- Definitional expansion of `relativeTruthS`. -/
lemma relativeTruthS_def (W : Set w) (R : w → w → Prop) (V : S → Set w) (x : w)
    (φ : MaxShallowFormula S w) : relativeTruthS W R V x φ = φ W R V x := by rfl
/-- Unfolding characterization of `relativeTruthS`. -/
@[simp, grind =] theorem relativeTruthS_iff {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {φ : MaxShallowFormula S w} : relativeTruthS W R V x φ ↔ φ W R V x := Iff.rfl

/-- Maximal shallow validity of `φ` on a fixed world type `w`. -/
def ValSOn (w : Type v) (φ : MaxShallowFormula S w) : Prop :=
  ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w), ∀ x ∈ W, relativeTruthS W R V x φ
/-- Definitional expansion of `ValSOn`. -/
lemma valSOn_def (w : Type v) (φ : MaxShallowFormula S w) :
    ValSOn w φ =
      ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x φ := by rfl
/-- Unfolding characterization of `ValSOn`. -/
@[simp, grind =] theorem valSOn_iff {w : Type v} {φ : MaxShallowFormula S w} :
    ValSOn w φ ↔
      ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x φ := Iff.rfl

/-- Universal maximal shallow validity across all world types `w : Type v`. -/
def ValS.{u₀, v₀} {S : Type u₀} (φ : ∀ {w : Type v₀}, MaxShallowFormula S w) : Prop :=
  ∀ (w : Type v₀), ValSOn w φ
/-- Definitional expansion of `ValS`. -/
lemma valS_def (φ : ∀ {w : Type v}, MaxShallowFormula S w) :
    ValS.{u, v} φ = ∀ (w : Type v), ValSOn w φ := by rfl
/-- Unfolding characterization of `ValS`. -/
@[simp, grind =] theorem valS_iff {φ : ∀ {w : Type v}, MaxShallowFormula S w} :
    ValS.{u, v} φ ↔ ∀ (w : Type v), ValSOn w φ := Iff.rfl

/-- Specializing universal maximal shallow validity `ValS` to any world type `w`. -/
theorem valSOn_of_valS {φ : ∀ {w : Type v}, MaxShallowFormula S w} (h : ValS.{u, v} φ)
    (w : Type v) : ValSOn w φ := h w

end MaxShallowEmbedding

/-! ### Minimal shallow embedding of propositional modal logic -/

section MinShallowEmbedding

/-- Minimal shallow modal formulas over world type `w`: predicates `w → Prop` with accessibility
`R` and valuation `V` held as external parameters. -/
abbrev MinShallowFormula (w : Type v) : Type v := w → Prop

variable {S : Type u} {w : Type v}

/-- Minimal shallow atomic formula $a^m$ relative to valuation `V`. -/
def atmM (V : S → Set w) (a : S) : MinShallowFormula w := fun x ↦ x ∈ V a
/-- Definitional expansion of `atmM`. -/
lemma atmM_def (V : S → Set w) (a : S) : atmM V a = fun x ↦ x ∈ V a := by rfl
/-- Evaluation of `atmM` at world `x`. -/
@[simp, grind =] theorem atmM_apply {V : S → Set w} {a : S} {x : w} :
    atmM V a x ↔ x ∈ V a := Iff.rfl

/-- Minimal shallow negation $\neg^m \varphi$. -/
def negM (φ : MinShallowFormula w) : MinShallowFormula w := fun x ↦ ¬ φ x
/-- Definitional expansion of `negM`. -/
lemma negM_def (φ : MinShallowFormula w) : negM φ = fun x ↦ ¬ φ x := by rfl
/-- Evaluation of `negM` at world `x`. -/
@[simp, grind =] theorem negM_apply {φ : MinShallowFormula w} {x : w} :
    negM φ x ↔ ¬ φ x := Iff.rfl

/-- Minimal shallow implication $\varphi \supset^m \psi$. -/
def impM (φ ψ : MinShallowFormula w) : MinShallowFormula w := fun x ↦ φ x → ψ x
/-- Definitional expansion of `impM`. -/
lemma impM_def (φ ψ : MinShallowFormula w) : impM φ ψ = fun x ↦ φ x → ψ x := by rfl
/-- Evaluation of `impM` at world `x`. -/
@[simp, grind =] theorem impM_apply {φ ψ : MinShallowFormula w} {x : w} :
    impM φ ψ x ↔ (φ x → ψ x) := Iff.rfl

/-- Minimal shallow necessity $\Box^m \varphi$ relative to accessibility `R`. -/
def boxM (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  fun x ↦ ∀ v : w, R x v → φ v
/-- Definitional expansion of `boxM`. -/
lemma boxM_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    boxM R φ = fun x ↦ ∀ v : w, R x v → φ v := by rfl
/-- Evaluation of `boxM` at world `x`. -/
@[simp, grind =] theorem boxM_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    boxM R φ x ↔ ∀ v : w, R x v → φ v := Iff.rfl

/-- Minimal shallow disjunction $\varphi \lor^m \psi := \neg^m \varphi \supset^m \psi$. -/
def orM (φ ψ : MinShallowFormula w) : MinShallowFormula w := impM (negM φ) ψ
/-- Definitional expansion of `orM`. -/
lemma orM_def (φ ψ : MinShallowFormula w) : orM φ ψ = impM (negM φ) ψ := by rfl
/-- Evaluation of `orM` at world `x`. -/
@[simp, grind =] theorem orM_apply {φ ψ : MinShallowFormula w} {x : w} :
    orM φ ψ x ↔ φ x ∨ ψ x := by
  rw [orM_def, impM_apply, negM_apply]; exact Classical.or_iff_not_imp_left.symm

/-- Minimal shallow conjunction $\varphi \land^m \psi$. -/
def andM (φ ψ : MinShallowFormula w) : MinShallowFormula w := negM (impM φ (negM ψ))
/-- Definitional expansion of `andM`. -/
lemma andM_def (φ ψ : MinShallowFormula w) : andM φ ψ = negM (impM φ (negM ψ)) := by rfl
/-- Evaluation of `andM` at world `x`. -/
@[simp, grind =] theorem andM_apply {φ ψ : MinShallowFormula w} {x : w} :
    andM φ ψ x ↔ φ x ∧ ψ x := by
  rw [andM_def, negM_apply, impM_apply, negM_apply]; push Not; rfl

/-- Minimal shallow possibility $\Diamond^m \varphi$ relative to `R`. -/
def diaM (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  negM (boxM R (negM φ))
/-- Definitional expansion of `diaM`. -/
lemma diaM_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    diaM R φ = negM (boxM R (negM φ)) := by rfl
/-- Evaluation of `diaM` at world `x`. -/
@[simp, grind =] theorem diaM_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    diaM R φ x ↔ ∃ v : w, R x v ∧ φ v := by
  rw [diaM_def, negM_apply, boxM_apply]; simp only [negM_apply]; push Not; rfl

/-- Minimal shallow verum $\top^m := p_0^m \supset^m p_0^m$ from `V` and witness `p₀`. -/
def topM (V : S → Set w) (p₀ : S) : MinShallowFormula w := impM (atmM V p₀) (atmM V p₀)
/-- Definitional expansion of `topM`. -/
lemma topM_def (V : S → Set w) (p₀ : S) :
    topM V p₀ = impM (atmM V p₀) (atmM V p₀) := by rfl
/-- Evaluation of `topM` at world `x`. -/
@[simp] theorem topM_apply (V : S → Set w) (p₀ : S) (x : w) : topM V p₀ x := by
  rw [topM_def, impM_apply]; exact id

/-- Minimal shallow falsum $\bot^m := \neg^m \top^m$ from `V` and witness `p₀`. -/
def botM (V : S → Set w) (p₀ : S) : MinShallowFormula w := negM (topM V p₀)
/-- Definitional expansion of `botM`. -/
lemma botM_def (V : S → Set w) (p₀ : S) : botM V p₀ = negM (topM V p₀) := by rfl
/-- Evaluation of `botM` at world `x`. -/
@[simp] theorem botM_apply (V : S → Set w) (p₀ : S) (x : w) : ¬ botM V p₀ x := by
  rw [botM_def, negM_apply]; exact fun h ↦ h (topM_apply V p₀ x)

/-- Relative truth $x \models^m \varphi$ of a minimal shallow formula `φ` at world `x`. -/
def relativeTruthM (x : w) (φ : MinShallowFormula w) : Prop := φ x
/-- Definitional expansion of `relativeTruthM`. -/
lemma relativeTruthM_def (x : w) (φ : MinShallowFormula w) :
    relativeTruthM x φ = φ x := by rfl
/-- Unfolding characterization of `relativeTruthM`. -/
@[simp, grind =] theorem relativeTruthM_iff {x : w} {φ : MinShallowFormula w} :
    relativeTruthM x φ ↔ φ x := Iff.rfl

/-- Minimal shallow validity $\models^m \varphi$ across all worlds `x : w`. -/
def ValM (φ : MinShallowFormula w) : Prop := ∀ x : w, relativeTruthM x φ
/-- Definitional expansion of `ValM`. -/
lemma valM_def (φ : MinShallowFormula w) : ValM φ = ∀ x : w, relativeTruthM x φ := by rfl
/-- Unfolding characterization of `ValM`. -/
@[simp, grind =] theorem valM_iff {φ : MinShallowFormula w} :
    ValM φ ↔ ∀ x : w, relativeTruthM x φ := Iff.rfl

end MinShallowEmbedding

/-! ### Bridges to canonical `PaperLib` modal carriers -/

section CanonicalModalBridges

variable {S : Type u} {w : Type v}

/-- Translation from deeply embedded formulas `PmlFormula S` to canonical `ModalFormula S`. -/
def toModalFormula : PmlFormula S → ModalFormula S
  | .atm a => .var a
  | .neg φ => .neg (toModalFormula φ)
  | .imp φ ψ => (toModalFormula φ).imp (toModalFormula ψ)
  | .box φ => .box (toModalFormula φ)

/-- Definitional match expansion of `toModalFormula`. -/
lemma toModalFormula_def (φ : PmlFormula S) :
    toModalFormula φ = match φ with
      | .atm a => .var a
      | .neg ψ => .neg (toModalFormula ψ)
      | .imp ψ χ => (toModalFormula ψ).imp (toModalFormula χ)
      | .box ψ => .box (toModalFormula ψ) := by
  cases φ <;> rfl

/-- `toModalFormula` sends atoms to `ModalFormula.var`. -/
@[simp, grind =] theorem toModalFormula_atm (a : S) : toModalFormula (.atm a) = .var a := by rfl
/-- `toModalFormula` commutes with negation. -/
@[simp, grind =] theorem toModalFormula_neg (φ : PmlFormula S) :
    toModalFormula (.neg φ) = .neg (toModalFormula φ) := by rfl
/-- `toModalFormula` sends implication to `ModalFormula.imp`. -/
@[simp, grind =] theorem toModalFormula_imp (φ ψ : PmlFormula S) :
    toModalFormula (.imp φ ψ) = (toModalFormula φ).imp (toModalFormula ψ) := by rfl
/-- `toModalFormula` commutes with necessity. -/
@[simp, grind =] theorem toModalFormula_box (φ : PmlFormula S) :
    toModalFormula (.box φ) = .box (toModalFormula φ) := by rfl

/-- Deep relative truth in $\langle W, R, V \rangle$ at $x \in W$ coincides with `ModalFormula`
satisfaction on the induced `SetRel` frame and restricted valuation. -/
theorem relativeTruthD_iff_modalFormula_satisfies (W : Set w) (R : w → w → Prop)
    (V : S → Set w) (x : W) (φ : PmlFormula S) :
    relativeTruthD W R V x.1 φ ↔
      (toModalFormula φ).Satisfies (SetRel.induce {p : w × w | R p.1 p.2} W)
        (SetRel.restrictVal W V) x := by
  induction φ generalizing x with
  | atm a => simp
  | neg φ ih => simp [ih x]
  | imp φ ψ ihφ ihψ => simp [ihφ x, ihψ x]
  | box φ ih =>
    simp only [relativeTruthD_box, toModalFormula_box, ModalFormula.satisfies_box]
    refine ⟨fun h v hv ↦ (ih v).mp (h v.1 v.2 hv), fun h v hv hxv ↦ ?_⟩
    exact (ih ⟨v, hv⟩).mpr (h ⟨v, hv⟩ hxv)

/-- Deep validity on `w` coincides with `ModalFormula.ValidOnFrame` over all induced subframes
`SetRel.induce {p : w × w | R p.1 p.2} W`. -/
theorem valDOn_iff_modalFormula_validOnFrame (w : Type v) (φ : PmlFormula S) :
    ValDOn w φ ↔
      ∀ (W : Set w) (R : w → w → Prop),
        (toModalFormula φ).ValidOnFrame (SetRel.induce {p : w × w | R p.1 p.2} W) := by
  refine ⟨fun h W R V x ↦ ?_, fun h W R V x hx ↦ ?_⟩
  · let V' : S → Set w := fun a ↦ Subtype.val '' V a
    have hV : SetRel.restrictVal W V' = V := by funext a; ext y; simp [V']
    exact hV ▸ (relativeTruthD_iff_modalFormula_satisfies W R V' x φ).mp (h W R V' x.1 x.2)
  · exact (relativeTruthD_iff_modalFormula_satisfies W R V ⟨x, hx⟩ φ).mpr
      (h W R (SetRel.restrictVal W V) ⟨x, hx⟩)

/-- Translation from deeply embedded formulas `PmlFormula S` to canonical `UnimodalFormula S`. -/
def toUnimodalFormula : PmlFormula S → UnimodalFormula S
  | .atm a => .var a
  | .neg φ => (toUnimodalFormula φ).neg
  | .imp φ ψ => .imp (toUnimodalFormula φ) (toUnimodalFormula ψ)
  | .box φ => .box (toUnimodalFormula φ)

/-- Definitional match expansion of `toUnimodalFormula`. -/
lemma toUnimodalFormula_def (φ : PmlFormula S) :
    toUnimodalFormula φ = match φ with
      | .atm a => .var a
      | .neg ψ => (toUnimodalFormula ψ).neg
      | .imp ψ χ => .imp (toUnimodalFormula ψ) (toUnimodalFormula χ)
      | .box ψ => .box (toUnimodalFormula ψ) := by
  cases φ <;> rfl

/-- `toUnimodalFormula` sends atoms to `UnimodalFormula.var`. -/
@[simp, grind =] theorem toUnimodalFormula_atm (a : S) :
    toUnimodalFormula (.atm a) = .var a := by rfl
/-- `toUnimodalFormula` commutes with negation. -/
@[simp, grind =] theorem toUnimodalFormula_neg (φ : PmlFormula S) :
    toUnimodalFormula (.neg φ) = (toUnimodalFormula φ).neg := by rfl
/-- `toUnimodalFormula` commutes with implication. -/
@[simp, grind =] theorem toUnimodalFormula_imp (φ ψ : PmlFormula S) :
    toUnimodalFormula (.imp φ ψ) = .imp (toUnimodalFormula φ) (toUnimodalFormula ψ) := by rfl
/-- `toUnimodalFormula` commutes with necessity. -/
@[simp, grind =] theorem toUnimodalFormula_box (φ : PmlFormula S) :
    toUnimodalFormula (.box φ) = .box (toUnimodalFormula φ) := by rfl

/-- Deep relative truth on `Set.univ` coincides with `UnimodalFormula.satisfies`. -/
theorem relativeTruthD_univ_iff_unimodal_satisfies (R : w → w → Prop) (V : S → Set w)
    (x : w) (φ : PmlFormula S) :
    relativeTruthD Set.univ R V x φ ↔ UnimodalFormula.satisfies R V x (toUnimodalFormula φ) := by
  induction φ generalizing x with
  | atm a => simp
  | neg φ ih => simp [ih x]
  | imp φ ψ ihφ ihψ => simp [ihφ x, ihψ x]
  | box φ ih => simp [ih]

/-- Deep validity on `w` implies `UnimodalFormula.FrameValid R` for every relation `R` on `w`. -/
theorem valDOn_imp_unimodal_frameValid {w : Type v} {φ : PmlFormula S} (h : ValDOn w φ)
    (R : w → w → Prop) : UnimodalFormula.FrameValid R (toUnimodalFormula φ) :=
  fun V x ↦ (relativeTruthD_univ_iff_unimodal_satisfies R V x φ).mp (h Set.univ R V x trivial)

end CanonicalModalBridges

end Papers.arxiv_2502_19311
