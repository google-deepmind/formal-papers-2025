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

public import PaperLib.Computability.TypeTheory.SimpleType

/-!
# Classical Higher-Order Logic (HOL) Semantics

Syntax, frames, pre-models, Henkin semantics, and standard semantics of Church's classical HOL
over base types `o` and `i` (`final.tex` lines 100–136), under standard Lean
axioms.

- **Types & terms** (`final.tex:102–110`): `HolType` (`⇒ₕ`, `toSimpleType`), `HolSig`,
  `HolTerm`, and derived shorthands (`impConst`, `impTerm`, `forallTerm`, `notTerm`, `orTerm`,
  `eqTerm`).
- **Frames & pre-models** (`final.tex:112–118`): `HolFrame`, `HolAssign`, `HolAssign.update`,
  `HolPreModel`.
- **Denotation & Henkin models** (`final.tex:120–126`): `Denotes`, `denotes_unique`,
  `IsHenkinModel`, `evalHenkin`, `evalHenkin_forallTerm_iff`.
- **Validity & standard models** (`final.tex:123–134`): `ValidInHolModelAt`, `ValidInHolModel`,
  `ValidInAllHenkin`, `IsStandardFrame`, `IsStandardModel`, `ValidInAllStandard`,
  `IsStandardModel.isHenkinModel`, `validInAllHenkin_imp_validInAllStandard`.
- **Canonical models & witnesses**: `standardDom`, `standardFrame`, `standardModel`,
  `validInAllHenkin_imp_self`, `not_validInAllStandard_var_o`, `not_validInAllHenkin_var_o`,
  `exists_infinite_nat_standardModel`.
- **Source discrepancies**: `final.tex:109` prints
  $=_{\alpha\Rightarrow\alpha\Rightarrow\alpha}$ for
  $=_{\alpha\Rightarrow\alpha\Rightarrow o}$ (intended type follows `final.tex:116`).
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

-- ## Simple types, signatures, and HOL terms

/-- Simple types of classical HOL with truth-value type `o`, individual type `i`, and `arr`. -/
inductive HolType : Type
  /-- Truth-value base type $o$. -/
  | o : HolType
  /-- Individual base type $i$. -/
  | i : HolType
  /-- Function type $\alpha \Rightarrow \beta$. -/
  | arr (α β : HolType) : HolType
  deriving Repr, Inhabited, DecidableEq

/-- Scoped right-associative infix arrow notation `α ⇒ₕ β` for `HolType.arr`. -/
scoped infixr:65 " ⇒ₕ " => HolType.arr

namespace HolType

/-- The two base types `o` and `i` are distinct. -/
theorem o_ne_i : HolType.o ≠ HolType.i := fun h ↦ nomatch h

/-- Forgets the distinction between `o` and `i`, projecting `HolType` onto `SimpleType`. -/
def toSimpleType : HolType → SimpleType
  | .o => .base
  | .i => .base
  | .arr α β => .arrow α.toSimpleType β.toSimpleType

/-- The truth-value type `HolType.o` maps to `SimpleType.base`. -/
@[simp, grind =] theorem toSimpleType_o : HolType.o.toSimpleType = .base := by rfl
/-- The individual type `HolType.i` maps to `SimpleType.base`. -/
@[simp, grind =] theorem toSimpleType_i : HolType.i.toSimpleType = .base := by rfl
/-- Function types `HolType.arr α β` map to `SimpleType.arrow`. -/
@[simp, grind =] theorem toSimpleType_arr (α β : HolType) :
    (HolType.arr α β).toSimpleType = .arrow α.toSimpleType β.toSimpleType := by rfl

end HolType

/-- `HolType` is nontrivial, witnessed by the distinct base types `o` and `i`. -/
instance instNontrivialHolType : Nontrivial HolType := ⟨⟨.o, .i, HolType.o_ne_i⟩⟩

/-- Signature of typed constant symbols $S_\alpha$ for classical higher-order logic. -/
structure HolSig : Type (u + 1) where
  /-- Family of constant symbols indexed by simple types $\alpha$. -/
  const : HolType → Type u

/-- Typed terms of classical higher-order logic over signature `S`. -/
inductive HolTerm (S : HolSig.{u}) : HolType → Type u
  /-- Constant symbol $p_\alpha \in S_\alpha$. -/
  | const {α : HolType} (p : S.const α) : HolTerm S α
  /-- Indexed variable $X_\alpha$ of type $\alpha$ with index $n \in \mathbb{N}$. -/
  | var (α : HolType) (n : ℕ) : HolTerm S α
  /-- Primitive propositional negation constant $\neg_{o \Rightarrow o}$. -/
  | notConst : HolTerm S (.arr .o .o)
  /-- Primitive propositional disjunction constant $\vee_{o \Rightarrow o \Rightarrow o}$. -/
  | orConst : HolTerm S (.arr .o (.arr .o .o))
  /-- Primitive equality constant $=^\alpha_{\alpha \Rightarrow \alpha \Rightarrow o}$ (printed
  with range subscript $\alpha$ in the source text where range $o$ is intended). -/
  | eqConst (α : HolType) : HolTerm S (.arr α (.arr α .o))
  /-- Primitive universal quantifier $\Pi^\alpha_{(\alpha \Rightarrow o) \Rightarrow o}$. -/
  | piConst (α : HolType) : HolTerm S (.arr (.arr α .o) .o)
  /-- Lambda abstraction $(\lambda X_\alpha s_\beta)_{\alpha \Rightarrow \beta}$. -/
  | lam {α β : HolType} (x : ℕ) (body : HolTerm S β) : HolTerm S (.arr α β)
  /-- Function application $(f_{\alpha \Rightarrow \beta} a_\alpha)_\beta$. -/
  | app {α β : HolType} (f : HolTerm S (.arr α β)) (a : HolTerm S α) : HolTerm S β

namespace HolTerm
variable {S : HolSig.{u}}

/-- Derived implication constant $\lambda X_o \, \lambda Y_o \, (\neg X_o \vee Y_o)$. -/
def impConst : HolTerm S (.arr .o (.arr .o .o)) :=
  .lam 0 (.lam 1 (.app (.app .orConst (.app .notConst (.var .o 0))) (.var .o 1)))
/-- Definitional unfolding of `HolTerm.impConst`. -/
theorem impConst_def : (impConst : HolTerm S (.arr .o (.arr .o .o))) =
    .lam 0 (.lam 1 (.app (.app .orConst (.app .notConst (.var .o 0))) (.var .o 1))) := by rfl

/-- Derived implication term `s ⟶ t` defined via `HolTerm.impConst`. -/
def impTerm (s t : HolTerm S .o) : HolTerm S .o := .app (.app impConst s) t
/-- Definitional unfolding of `HolTerm.impTerm`. -/
theorem impTerm_def (s t : HolTerm S .o) : impTerm s t = .app (.app impConst s) t := by rfl

/-- Derived universal quantification $\forall X_\alpha \, \varphi_o$. -/
def forallTerm (α : HolType) (x : ℕ) (φ : HolTerm S .o) : HolTerm S .o :=
  .app (.piConst α) (.lam x φ)
/-- Definitional unfolding of `HolTerm.forallTerm`. -/
theorem forallTerm_def (α : HolType) (x : ℕ) (φ : HolTerm S .o) :
    forallTerm α x φ = .app (.piConst α) (.lam x φ) := by rfl

/-- Derived negation term $\neg s_o$. -/
def notTerm (s : HolTerm S .o) : HolTerm S .o := .app .notConst s
/-- Definitional unfolding of `HolTerm.notTerm`. -/
theorem notTerm_def (s : HolTerm S .o) : notTerm s = .app .notConst s := by rfl

/-- Derived disjunction term $s_o \vee t_o$. -/
def orTerm (s t : HolTerm S .o) : HolTerm S .o := .app (.app .orConst s) t
/-- Definitional unfolding of `HolTerm.orTerm`. -/
theorem orTerm_def (s t : HolTerm S .o) : orTerm s t = .app (.app .orConst s) t := by rfl

/-- Derived equality formula $s_\alpha =^\alpha t_\alpha$. -/
def eqTerm {α : HolType} (s t : HolTerm S α) : HolTerm S .o := .app (.app (.eqConst α) s) t
/-- Definitional unfolding of `HolTerm.eqTerm`. -/
theorem eqTerm_def {α : HolType} (s t : HolTerm S α) :
    eqTerm s t = .app (.app (.eqConst α) s) t := by rfl

end HolTerm

-- ## Frames, variable assignments, and pre-models

/-- Frame $\mathcal{D} = \{\mathcal{D}_\alpha\}_{\alpha \in \mathcal{T}}$ for classical HOL. -/
structure HolFrame : Type (v + 1) where
  /-- Domain $\mathcal{D}_\alpha$ for each simple type $\alpha$. -/
  dom : HolType → Type v
  /-- Nonemptiness of every type domain $\mathcal{D}_\alpha$. -/
  nonempty : ∀ α, Nonempty (dom α)
  /-- Bijection identifying the truth-value domain $\mathcal{D}_o$ with `Bool`. -/
  truthVal : dom .o ≃ Bool
  /-- Typed function application on frame domains. -/
  apply : ∀ {α β}, dom (.arr α β) → dom α → dom β
  /-- Function extensionality: `apply` is injective at each arrow type. -/
  apply_inj : ∀ {α β}, Function.Injective (@apply α β)

/-- Extensionality principle for elements of a function domain in a `HolFrame`. -/
theorem HolFrame.apply_ext (F : HolFrame.{v}) {α β : HolType} {f g : F.dom (.arr α β)}
    (h : ∀ x : F.dom α, F.apply f x = F.apply g x) : f = g := F.apply_inj (funext h)

/-- Variable assignment mapping each typed variable `(α, n)` to an element of `F.dom α`. -/
@[expose] def HolAssign (F : HolFrame.{v}) : Type v := ∀ α : HolType, ℕ → F.dom α

namespace HolAssign
variable {F : HolFrame.{v}}

/-- Single-variable update $g[d/X_\alpha]$ replacing variable `(α, x)` with `d`. -/
def update (g : HolAssign F) {α : HolType} (x : ℕ) (d : F.dom α) : HolAssign F :=
  fun β y ↦ if hα : α = β then if _hx : y = x then hα ▸ d else g β y else g β y
/-- Definitional unfolding of `HolAssign.update`. -/
theorem update_def (g : HolAssign F) {α : HolType} (x : ℕ) (d : F.dom α) : g.update x d =
    fun β y ↦ if hα : α = β then if _hx : y = x then hα ▸ d else g β y else g β y := by rfl
/-- Looking up `(α, x)` in `g.update x d` returns `d`. -/
@[simp, grind =] theorem update_self (g : HolAssign F) {α : HolType} (x : ℕ) (d : F.dom α) :
    (g.update x d) α x = d := by simp [update]
/-- Looking up `(α, y)` with `y ≠ x` in `g.update x d` returns `g α y`. -/
@[simp, grind =] theorem update_ne_var (g : HolAssign F) {α : HolType} {x y : ℕ}
    (hxy : y ≠ x) (d : F.dom α) : (g.update x d) α y = g α y := by simp [update, hxy]
/-- Looking up `(β, y)` of a distinct type `α ≠ β` in `g.update x d` returns `g β y`. -/
@[simp, grind =] theorem update_ne_type (g : HolAssign F) {α β : HolType} (hαβ : α ≠ β)
    (x y : ℕ) (d : F.dom α) : (g.update x d) β y = g β y := by simp [update, hαβ]

end HolAssign

/-- Pre-model $\mathcal{M} = \langle \mathcal{D}, I \rangle$ over signature `S` interpreting
constants and standard denotations for $\neg$, $\vee$, $=^\alpha$, and $\Pi^\alpha$. -/
structure HolPreModel (S : HolSig.{u}) : Type (max u (v + 1)) where
  /-- Underlying frame $\mathcal{D}$ of the pre-model. -/
  frame : HolFrame.{v}
  /-- Interpretation $I(p_\alpha) \in \mathcal{D}_\alpha$ of signature constants. -/
  interp : ∀ {α}, S.const α → frame.dom α
  /-- Standard denotation of negation $\neg_{o \Rightarrow o}$. -/
  notDen : frame.dom (.arr .o .o)
  /-- Standard denotation of disjunction $\vee_{o \Rightarrow o \Rightarrow o}$. -/
  orDen : frame.dom (.arr .o (.arr .o .o))
  /-- Standard denotation of equality $=^\alpha_{\alpha \Rightarrow \alpha \Rightarrow o}$. -/
  eqDen : ∀ α, frame.dom (.arr α (.arr α .o))
  /-- Standard denotation of $\Pi^\alpha_{(\alpha \Rightarrow o) \Rightarrow o}$. -/
  piDen : ∀ α, frame.dom (.arr (.arr α .o) .o)
  /-- Truth-table specification for `notDen`: negation flips truth values. -/
  notDen_spec : ∀ x : frame.dom .o, frame.truthVal (frame.apply notDen x) = !(frame.truthVal x)
  /-- Truth-table specification for `orDen`: disjunction computes Boolean `||`. -/
  orDen_spec : ∀ x y : frame.dom .o,
    frame.truthVal (frame.apply (frame.apply orDen x) y) = (frame.truthVal x || frame.truthVal y)
  /-- Semantic specification for `eqDen`: equality holds iff arguments are equal. -/
  eqDen_spec : ∀ {α} (x y : frame.dom α),
    frame.truthVal (frame.apply (frame.apply (eqDen α) x) y) = true ↔ x = y
  /-- Semantic specification for `piDen`: $\Pi^\alpha f$ holds iff $f a$ holds for all $a$. -/
  piDen_spec : ∀ {α} (f : frame.dom (.arr α .o)),
    frame.truthVal (frame.apply (piDen α) f) = true ↔ ∀ a, frame.truthVal (frame.apply f a) = true

-- ## Term denotation and Henkin models

/-- Relational denotation `Denotes M g t d`: term `t` denotes `d` in `M` under assignment `g`. -/
inductive Denotes {S : HolSig.{u}} (M : HolPreModel.{u, v} S) :
    HolAssign M.frame → ∀ {α : HolType}, HolTerm S α → M.frame.dom α → Prop where
  /-- Constant symbols denote their interpretation `M.interp p`. -/
  | const {g} {α} (p : S.const α) : Denotes M g (.const p) (M.interp p)
  /-- Variables denote their assigned value `g α n`. -/
  | var {g} (α : HolType) (n : ℕ) : Denotes M g (.var α n) (g α n)
  /-- Primitive negation denotes `M.notDen`. -/
  | notConst {g} : Denotes M g .notConst M.notDen
  /-- Primitive disjunction denotes `M.orDen`. -/
  | orConst {g} : Denotes M g .orConst M.orDen
  /-- Primitive equality denotes `M.eqDen α`. -/
  | eqConst {g} (α : HolType) : Denotes M g (.eqConst α) (M.eqDen α)
  /-- Primitive universal quantifier denotes `M.piDen α`. -/
  | piConst {g} (α : HolType) : Denotes M g (.piConst α) (M.piDen α)
  /-- `.lam x body` denotes `df` iff `apply df d` denotes `body` under `g.update x d`. -/
  | lam {g} {α β : HolType} (x : ℕ) (body : HolTerm S β) (df : M.frame.dom (.arr α β)) :
      (∀ d : M.frame.dom α, Denotes M (g.update x d) body (M.frame.apply df d)) →
      Denotes M g (.lam x body) df
  /-- Application `.app f a` denotes `apply df da` when `f` denotes `df` and `a` denotes `da`. -/
  | app {g} {α β : HolType} {f : HolTerm S (.arr α β)} {a : HolTerm S α}
      {df : M.frame.dom (.arr α β)} {da : M.frame.dom α} :
      Denotes M g f df → Denotes M g a da → Denotes M g (.app f a) (M.frame.apply df da)

section DenotesInversion
variable {S : HolSig.{u}} {M : HolPreModel.{u, v} S} {g : HolAssign M.frame}

/-- Inversion characterization of `Denotes` for constants. -/
@[simp] theorem denotes_const_iff {α : HolType} (p : S.const α) {d : M.frame.dom α} :
    Denotes M g (.const p) d ↔ d = M.interp p := ⟨fun h ↦ by cases h; rfl, (· ▸ .const p)⟩
/-- Inversion characterization of `Denotes` for variables. -/
@[simp] theorem denotes_var_iff (α : HolType) (n : ℕ) {d : M.frame.dom α} :
    Denotes M g (.var α n) d ↔ d = g α n := ⟨fun h ↦ by cases h; rfl, (· ▸ .var α n)⟩
/-- Inversion characterization of `Denotes` for `.notConst`. -/
@[simp] theorem denotes_notConst_iff {d : M.frame.dom (.arr .o .o)} :
    Denotes M g .notConst d ↔ d = M.notDen := ⟨fun h ↦ by cases h; rfl, (· ▸ .notConst)⟩
/-- Inversion characterization of `Denotes` for `.orConst`. -/
@[simp] theorem denotes_orConst_iff {d : M.frame.dom (.arr .o (.arr .o .o))} :
    Denotes M g .orConst d ↔ d = M.orDen := ⟨fun h ↦ by cases h; rfl, (· ▸ .orConst)⟩
/-- Inversion characterization of `Denotes` for `.eqConst α`. -/
@[simp] theorem denotes_eqConst_iff (α : HolType) {d : M.frame.dom (.arr α (.arr α .o))} :
    Denotes M g (.eqConst α) d ↔ d = M.eqDen α := ⟨fun h ↦ by cases h; rfl, (· ▸ .eqConst α)⟩
/-- Inversion characterization of `Denotes` for `.piConst α`. -/
@[simp] theorem denotes_piConst_iff (α : HolType) {d : M.frame.dom (.arr (.arr α .o) .o)} :
    Denotes M g (.piConst α) d ↔ d = M.piDen α := ⟨fun h ↦ by cases h; rfl, (· ▸ .piConst α)⟩
/-- Inversion characterization of `Denotes` for $\lambda$-abstractions. -/
theorem denotes_lam_iff {α β : HolType} {x : ℕ} {body : HolTerm S β}
    {df : M.frame.dom (.arr α β)} : Denotes M g (.lam x body) df ↔
      ∀ d : M.frame.dom α, Denotes M (g.update x d) body (M.frame.apply df d) :=
  ⟨fun h ↦ by cases h with | lam _ _ _ hb => exact hb, .lam x body df⟩
/-- Inversion characterization of `Denotes` for function applications. -/
theorem denotes_app_iff {α β : HolType} {f : HolTerm S (.arr α β)} {a : HolTerm S α}
    {d : M.frame.dom β} : Denotes M g (.app f a) d ↔
      ∃ df da, Denotes M g f df ∧ Denotes M g a da ∧ M.frame.apply df da = d :=
  ⟨fun h ↦ by cases h with | app hf ha => exact ⟨_, _, hf, ha, rfl⟩,
    fun ⟨_, _, hf, ha, h⟩ ↦ h ▸ .app hf ha⟩

/-- Denotation in a pre-model is functional: any term `t` has at most one denotation under `g`. -/
theorem denotes_unique {α : HolType} {t : HolTerm S α} {d₁ d₂ : M.frame.dom α}
    (h₁ : Denotes M g t d₁) (h₂ : Denotes M g t d₂) : d₁ = d₂ := by
  induction h₁ with
  | const p => exact ((denotes_const_iff p).mp h₂).symm
  | var α n => exact ((denotes_var_iff α n).mp h₂).symm
  | notConst => exact (denotes_notConst_iff.mp h₂).symm
  | orConst => exact (denotes_orConst_iff.mp h₂).symm
  | eqConst α => exact ((denotes_eqConst_iff α).mp h₂).symm
  | piConst α => exact ((denotes_piConst_iff α).mp h₂).symm
  | lam _ _ _ _ ih => exact M.frame.apply_ext fun d ↦ ih d (denotes_lam_iff.mp h₂ d)
  | app _ _ ihf iha =>
    obtain ⟨_, _, hf₂, ha₂, rfl⟩ := denotes_app_iff.mp h₂; rw [ihf hf₂, iha ha₂]

end DenotesInversion

/-- A pre-model `M` is a Henkin model iff every HOL term denotes under every assignment `g`. -/
def IsHenkinModel {S : HolSig.{u}} (M : HolPreModel.{u, v} S) : Prop :=
  ∀ {α} (g : HolAssign M.frame) (t : HolTerm S α), ∃ d, Denotes M g t d
/-- Definitional unfolding of `IsHenkinModel`. -/
theorem isHenkinModel_def {S : HolSig.{u}} (M : HolPreModel.{u, v} S) : IsHenkinModel M =
    (∀ {α} (g : HolAssign M.frame) (t : HolTerm S α), ∃ d, Denotes M g t d) := by rfl
/-- Equivalence characterization of `IsHenkinModel`. -/
@[simp] theorem isHenkinModel_iff {S : HolSig.{u}} {M : HolPreModel.{u, v} S} : IsHenkinModel M ↔
    ∀ {α} (g : HolAssign M.frame) (t : HolTerm S α), ∃ d, Denotes M g t d := Iff.rfl

/-- Total evaluation map $\llbracket t_\alpha \rrbracket^{\mathcal{M}, g}$ in a Henkin model. -/
noncomputable def evalHenkin {S : HolSig.{u}} (M : HolPreModel.{u, v} S) (hM : IsHenkinModel M)
    (g : HolAssign M.frame) {α : HolType} (t : HolTerm S α) : M.frame.dom α :=
  Classical.choose (hM g t)

section EvalHenkinAPI
variable {S : HolSig.{u}} {M : HolPreModel.{u, v} S} {hM : IsHenkinModel M}

/-- `evalHenkin M hM g t` satisfies the relational denotation judgment for `t`. -/
theorem denotes_evalHenkin (M : HolPreModel.{u, v} S) (hM : IsHenkinModel M)
    (g : HolAssign M.frame) {α : HolType} (t : HolTerm S α) :
    Denotes M g t (evalHenkin M hM g t) := Classical.choose_spec (hM g t)
/-- Any element `d` denoted by `t` under `g` equals `evalHenkin M hM g t`. -/
theorem evalHenkin_eq_of_denotes {g : HolAssign M.frame} {α : HolType} {t : HolTerm S α}
    {d : M.frame.dom α} (hd : Denotes M g t d) : evalHenkin M hM g t = d :=
  denotes_unique (denotes_evalHenkin M hM g t) hd

/-- Henkin evaluation of a constant symbol. -/
@[simp] theorem evalHenkin_const (g : HolAssign M.frame) {α : HolType} (p : S.const α) :
    evalHenkin M hM g (.const p) = M.interp p := evalHenkin_eq_of_denotes (.const p)
/-- Henkin evaluation of a variable. -/
@[simp] theorem evalHenkin_var (g : HolAssign M.frame) (α : HolType) (n : ℕ) :
    evalHenkin M hM g (.var α n) = g α n := evalHenkin_eq_of_denotes (.var α n)
/-- Henkin evaluation of `.notConst`. -/
@[simp] theorem evalHenkin_notConst (g : HolAssign M.frame) :
    evalHenkin M hM g .notConst = M.notDen := evalHenkin_eq_of_denotes .notConst
/-- Henkin evaluation of `.orConst`. -/
@[simp] theorem evalHenkin_orConst (g : HolAssign M.frame) :
    evalHenkin M hM g .orConst = M.orDen := evalHenkin_eq_of_denotes .orConst
/-- Henkin evaluation of `.eqConst α`. -/
@[simp] theorem evalHenkin_eqConst (g : HolAssign M.frame) (α : HolType) :
    evalHenkin M hM g (.eqConst α) = M.eqDen α := evalHenkin_eq_of_denotes (.eqConst α)
/-- Henkin evaluation of `.piConst α`. -/
@[simp] theorem evalHenkin_piConst (g : HolAssign M.frame) (α : HolType) :
    evalHenkin M hM g (.piConst α) = M.piDen α := evalHenkin_eq_of_denotes (.piConst α)
/-- Henkin evaluation of a function application. -/
@[simp] theorem evalHenkin_app (g : HolAssign M.frame) {α β : HolType}
    (f : HolTerm S (.arr α β)) (a : HolTerm S α) :
    evalHenkin M hM g (.app f a) = M.frame.apply (evalHenkin M hM g f) (evalHenkin M hM g a) :=
  evalHenkin_eq_of_denotes (.app (denotes_evalHenkin M hM g f) (denotes_evalHenkin M hM g a))
/-- Pointwise evaluation of a $\lambda$-abstraction in a Henkin model. -/
@[simp] theorem evalHenkin_lam (g : HolAssign M.frame) {α β : HolType} (x : ℕ)
    (body : HolTerm S β) (d : M.frame.dom α) :
    M.frame.apply (evalHenkin M hM g (.lam x body)) d = evalHenkin M hM (g.update x d) body :=
  (evalHenkin_eq_of_denotes (denotes_lam_iff.mp (denotes_evalHenkin M hM g _) d)).symm

/-- Boolean truth-value evaluation of `HolTerm.notTerm s` in a Henkin model. -/
theorem evalHenkin_notTerm (g : HolAssign M.frame) (s : HolTerm S .o) :
    M.frame.truthVal (evalHenkin M hM g (HolTerm.notTerm s)) =
      !(M.frame.truthVal (evalHenkin M hM g s)) := by simp [HolTerm.notTerm, M.notDen_spec]
/-- Truth characterization of `HolTerm.notTerm s` in a Henkin model. -/
theorem evalHenkin_notTerm_iff (g : HolAssign M.frame) (s : HolTerm S .o) :
    M.frame.truthVal (evalHenkin M hM g (HolTerm.notTerm s)) = true ↔
      M.frame.truthVal (evalHenkin M hM g s) ≠ true := by
  rw [evalHenkin_notTerm]; cases M.frame.truthVal (evalHenkin M hM g s) <;> simp
/-- Boolean truth-value evaluation of `HolTerm.orTerm s t` in a Henkin model. -/
theorem evalHenkin_orTerm (g : HolAssign M.frame) (s t : HolTerm S .o) :
    M.frame.truthVal (evalHenkin M hM g (HolTerm.orTerm s t)) =
      (M.frame.truthVal (evalHenkin M hM g s) || M.frame.truthVal (evalHenkin M hM g t)) := by
  simp [HolTerm.orTerm, M.orDen_spec]
/-- Truth characterization of `HolTerm.orTerm s t` in a Henkin model. -/
theorem evalHenkin_orTerm_iff (g : HolAssign M.frame) (s t : HolTerm S .o) :
    M.frame.truthVal (evalHenkin M hM g (HolTerm.orTerm s t)) = true ↔
      M.frame.truthVal (evalHenkin M hM g s) = true ∨
        M.frame.truthVal (evalHenkin M hM g t) = true := by rw [evalHenkin_orTerm]; simp
/-- Boolean truth-value evaluation of `HolTerm.impTerm s t` in a Henkin model. -/
theorem evalHenkin_impTerm (g : HolAssign M.frame) (s t : HolTerm S .o) :
    M.frame.truthVal (evalHenkin M hM g (HolTerm.impTerm s t)) =
      (!(M.frame.truthVal (evalHenkin M hM g s)) || M.frame.truthVal (evalHenkin M hM g t)) := by
  simp [HolTerm.impTerm, HolTerm.impConst, M.orDen_spec, M.notDen_spec, Nat.zero_ne_one]
/-- Truth characterization of `HolTerm.impTerm s t` in a Henkin model. -/
theorem evalHenkin_impTerm_iff (g : HolAssign M.frame) (s t : HolTerm S .o) :
    M.frame.truthVal (evalHenkin M hM g (HolTerm.impTerm s t)) = true ↔
      (M.frame.truthVal (evalHenkin M hM g s) = true →
        M.frame.truthVal (evalHenkin M hM g t) = true) := by
  rw [evalHenkin_impTerm]; cases M.frame.truthVal (evalHenkin M hM g s) <;> simp
/-- Truth characterization of `HolTerm.eqTerm s t` in a Henkin model. -/
theorem evalHenkin_eqTerm_iff (g : HolAssign M.frame) {α : HolType} (s t : HolTerm S α) :
    M.frame.truthVal (evalHenkin M hM g (HolTerm.eqTerm s t)) = true ↔
      evalHenkin M hM g s = evalHenkin M hM g t := by simp [HolTerm.eqTerm, M.eqDen_spec]
/-- Truth characterization of `HolTerm.forallTerm α x φ` in a Henkin model. -/
theorem evalHenkin_forallTerm_iff (g : HolAssign M.frame) (α : HolType) (x : ℕ)
    (φ : HolTerm S .o) : M.frame.truthVal (evalHenkin M hM g (HolTerm.forallTerm α x φ)) = true ↔
      ∀ d : M.frame.dom α, M.frame.truthVal (evalHenkin M hM (g.update x d) φ) = true := by
  simp [HolTerm.forallTerm, M.piDen_spec]

end EvalHenkinAPI

-- ## Validity and standard models

section ValidityAndStandard
variable {S : HolSig.{u}}

/-- Validity $\mathcal{M}, g \models^{\mathrm{HOL}} \varphi$ of $\varphi : o$ in `M` under `g`. -/
def ValidInHolModelAt (M : HolPreModel.{u, v} S) (g : HolAssign M.frame)
    (φ : HolTerm S .o) : Prop := Denotes M g φ (M.frame.truthVal.symm true)
/-- Definitional unfolding of `ValidInHolModelAt`. -/
theorem validInHolModelAt_def (M : HolPreModel.{u, v} S) (g : HolAssign M.frame)
    (φ : HolTerm S .o) :
    ValidInHolModelAt M g φ = Denotes M g φ (M.frame.truthVal.symm true) := by rfl

/-- Characterization of `ValidInHolModelAt M g φ` via `M.frame.truthVal` and `evalHenkin`. -/
theorem validInHolModelAt_iff_truthVal_evalHenkin (M : HolPreModel.{u, v} S)
    (hM : IsHenkinModel M) (g : HolAssign M.frame) (φ : HolTerm S .o) :
    ValidInHolModelAt M g φ ↔ M.frame.truthVal (evalHenkin M hM g φ) = true :=
  ⟨fun h ↦ by rw [evalHenkin_eq_of_denotes (hM := hM) h, Equiv.apply_symm_apply], fun h ↦ by
    have heq : evalHenkin M hM g φ = M.frame.truthVal.symm true :=
      M.frame.truthVal.injective (by simpa using h)
    exact (validInHolModelAt_def M g φ).mpr (heq ▸ denotes_evalHenkin M hM g φ)⟩

/-- Validity of negated formulas in a Henkin model. -/
theorem validInHolModelAt_notTerm_iff (M : HolPreModel.{u, v} S) (hM : IsHenkinModel M)
    (g : HolAssign M.frame) (s : HolTerm S .o) :
    ValidInHolModelAt M g (HolTerm.notTerm s) ↔ ¬ ValidInHolModelAt M g s := by
  simp only [validInHolModelAt_iff_truthVal_evalHenkin M hM g]; exact evalHenkin_notTerm_iff g s
/-- Validity of disjunctions in a Henkin model. -/
theorem validInHolModelAt_orTerm_iff (M : HolPreModel.{u, v} S) (hM : IsHenkinModel M)
    (g : HolAssign M.frame) (s t : HolTerm S .o) : ValidInHolModelAt M g (HolTerm.orTerm s t) ↔
      ValidInHolModelAt M g s ∨ ValidInHolModelAt M g t := by
  simp only [validInHolModelAt_iff_truthVal_evalHenkin M hM g]; exact evalHenkin_orTerm_iff g s t
/-- Validity of implications in a Henkin model. -/
theorem validInHolModelAt_impTerm_iff (M : HolPreModel.{u, v} S) (hM : IsHenkinModel M)
    (g : HolAssign M.frame) (s t : HolTerm S .o) : ValidInHolModelAt M g (HolTerm.impTerm s t) ↔
      (ValidInHolModelAt M g s → ValidInHolModelAt M g t) := by
  simp only [validInHolModelAt_iff_truthVal_evalHenkin M hM g]; exact evalHenkin_impTerm_iff g s t
/-- Validity of universally quantified formulas in a Henkin model. -/
theorem validInHolModelAt_forallTerm_iff (M : HolPreModel.{u, v} S) (hM : IsHenkinModel M)
    (g : HolAssign M.frame) (α : HolType) (x : ℕ) (φ : HolTerm S .o) :
    ValidInHolModelAt M g (HolTerm.forallTerm α x φ) ↔
      ∀ d : M.frame.dom α, ValidInHolModelAt M (g.update x d) φ := by
  simp only [validInHolModelAt_iff_truthVal_evalHenkin M hM]
  exact evalHenkin_forallTerm_iff g α x φ

/-- Validity $\mathcal{M} \models^{\mathrm{HOL}} \varphi$ in `M` under all assignments `g`. -/
def ValidInHolModel (M : HolPreModel.{u, v} S) (φ : HolTerm S .o) : Prop :=
  ∀ g : HolAssign M.frame, ValidInHolModelAt M g φ
/-- Definitional unfolding of `ValidInHolModel`. -/
theorem validInHolModel_def (M : HolPreModel.{u, v} S) (φ : HolTerm S .o) :
    ValidInHolModel M φ = ∀ g : HolAssign M.frame, ValidInHolModelAt M g φ := by rfl
/-- Henkin validity $\models^{\mathrm{HOL}} \varphi$ across all Henkin models at `(u, v)`. -/
def ValidInAllHenkin (φ : HolTerm S .o) : Prop :=
  ∀ M : HolPreModel.{u, v} S, IsHenkinModel M → ValidInHolModel M φ
/-- Definitional unfolding of `ValidInAllHenkin`. -/
theorem validInAllHenkin_def (φ : HolTerm S .o) : ValidInAllHenkin.{u, v} φ =
    ∀ M : HolPreModel.{u, v} S, IsHenkinModel M → ValidInHolModel M φ := by rfl
/-- A `HolFrame` is standard iff `@F.apply α β` is surjective for all `α, β`. -/
def IsStandardFrame (F : HolFrame.{v}) : Prop :=
  ∀ α β : HolType, Function.Surjective (@F.apply α β)
/-- Definitional unfolding of `IsStandardFrame`. -/
theorem isStandardFrame_def (F : HolFrame.{v}) :
    IsStandardFrame F = ∀ α β : HolType, Function.Surjective (@F.apply α β) := by rfl
/-- A `HolPreModel` is standard iff its underlying frame is a standard frame. -/
def IsStandardModel (M : HolPreModel.{u, v} S) : Prop := IsStandardFrame M.frame
/-- Definitional unfolding of `IsStandardModel`. -/
theorem isStandardModel_def (M : HolPreModel.{u, v} S) :
    IsStandardModel M = IsStandardFrame M.frame := by rfl
/-- Validity in all standard models at universe level `(u, v)`. -/
def ValidInAllStandard (φ : HolTerm S .o) : Prop :=
  ∀ M : HolPreModel.{u, v} S, IsStandardModel M → ValidInHolModel M φ
/-- Definitional unfolding of `ValidInAllStandard`. -/
theorem validInAllStandard_def (φ : HolTerm S .o) : ValidInAllStandard.{u, v} φ =
    ∀ M : HolPreModel.{u, v} S, IsStandardModel M → ValidInHolModel M φ := by rfl

/-- Every standard model is a Henkin model. -/
theorem IsStandardModel.isHenkinModel {M : HolPreModel.{u, v} S} (hM : IsStandardModel M) :
    IsHenkinModel M := by
  intro α g t; induction t generalizing g with
  | const p => exact ⟨M.interp p, .const p⟩ | var α n => exact ⟨g α n, .var α n⟩
  | notConst => exact ⟨M.notDen, .notConst⟩ | orConst => exact ⟨M.orDen, .orConst⟩
  | eqConst α => exact ⟨M.eqDen α, .eqConst α⟩ | piConst α => exact ⟨M.piDen α, .piConst α⟩
  | @lam α' β' x body ih =>
    obtain ⟨df, hdf⟩ := hM α' β' (fun d ↦ Classical.choose (ih (g.update x d)))
    exact ⟨df, .lam x body df fun d ↦ congrFun hdf d ▸ Classical.choose_spec (ih (g.update x d))⟩
  | app _ _ ihf iha =>
    obtain ⟨df, hdf⟩ := ihf g; obtain ⟨da, hda⟩ := iha g
    exact ⟨M.frame.apply df da, .app hdf hda⟩

/-- Validity in all Henkin models implies validity in all standard models. -/
theorem validInAllHenkin_imp_validInAllStandard {φ : HolTerm S .o}
    (h : ValidInAllHenkin.{u, v} φ) : ValidInAllStandard.{u, v} φ :=
  fun M hM ↦ h M hM.isHenkinModel

end ValidityAndStandard

-- ## Canonical standard model and non-vacuity witnesses

/-- Full set-theoretic type domains over individual domain `I : Type v`. -/
@[expose] def standardDom (I : Type v) : HolType → Type v
  | .o => ULift Bool
  | .i => I
  | .arr α β => standardDom I α → standardDom I β
/-- Canonical standard domain at type `o` is `ULift Bool`. -/
@[simp] theorem standardDom_o (I : Type v) : standardDom I .o = ULift Bool := rfl
/-- Canonical standard domain at type `i` is `I`. -/
@[simp] theorem standardDom_i (I : Type v) : standardDom I .i = I := rfl
/-- Canonical standard domain at `arr α β` is the full function type. -/
@[simp] theorem standardDom_arr (I : Type v) (α β : HolType) :
    standardDom I (.arr α β) = (standardDom I α → standardDom I β) := rfl
/-- Every domain in `standardDom I` is nonempty when `I` is nonempty. -/
theorem nonempty_standardDom (I : Type v) [Nonempty I] : ∀ α : HolType, Nonempty (standardDom I α)
  | .o => ⟨ULift.up false⟩
  | .i => ‹Nonempty I›
  | .arr _ β => let ⟨b⟩ := nonempty_standardDom I β; ⟨fun _ ↦ b⟩

/-- Canonical standard `HolFrame` over any nonempty individual domain `I : Type v`. -/
@[expose] def standardFrame (I : Type v) [Nonempty I] : HolFrame.{v} where
  dom := standardDom I
  nonempty := nonempty_standardDom I
  truthVal := Equiv.ulift
  apply f x := f x
  apply_inj h := h
/-- Domain family of `standardFrame I` is `standardDom I`. -/
theorem standardFrame_dom (I : Type v) [Nonempty I] : (standardFrame I).dom = standardDom I := rfl
/-- Truth-value bijection of `standardFrame I` is `Equiv.ulift`. -/
@[simp] theorem standardFrame_truthVal (I : Type v) [Nonempty I] :
    (standardFrame I).truthVal = Equiv.ulift := rfl
/-- Application in `standardFrame I` is ordinary function application. -/
@[simp] theorem standardFrame_apply (I : Type v) [Nonempty I] {α β : HolType}
    (f : (standardFrame I).dom (.arr α β)) (x : (standardFrame I).dom α) :
    (standardFrame I).apply f x = f x := rfl
/-- Every canonical `standardFrame I` is a standard frame. -/
theorem isStandardFrame_standardFrame (I : Type v) [Nonempty I] :
    IsStandardFrame (standardFrame I) := fun _ _ f ↦ ⟨f, rfl⟩

section CanonicalStandard
variable {S : HolSig.{u}}

/-- Canonical standard HOL model over nonempty `I : Type v` and constant map `interp`. -/
noncomputable def standardModel (I : Type v) [Nonempty I]
    (interp : ∀ {α}, S.const α → (standardFrame I).dom α) : HolPreModel.{u, v} S where
  frame := standardFrame I
  interp := interp
  notDen x := ULift.up (!x.down)
  orDen x y := ULift.up (x.down || y.down)
  eqDen _ x y := ULift.up (@decide (x = y) (Classical.propDecidable _))
  piDen _ f := ULift.up (@decide (∀ a, (f a).down = true) (Classical.propDecidable _))
  notDen_spec _ := rfl
  orDen_spec _ _ := rfl
  eqDen_spec _ _ := @decide_eq_true_iff _ (Classical.propDecidable _)
  piDen_spec _ := @decide_eq_true_iff _ (Classical.propDecidable _)
/-- Underlying frame of `standardModel I interp` is `standardFrame I`. -/
@[simp] theorem standardModel_frame (I : Type v) [Nonempty I]
    (interp : ∀ {α}, S.const α → (standardFrame I).dom α) :
    (standardModel I interp).frame = standardFrame I := by rfl
/-- Every canonical `standardModel I interp` is a standard model. -/
theorem isStandardModel_standardModel (I : Type v) [Nonempty I]
    (interp : ∀ {α}, S.const α → (standardFrame I).dom α) :
    IsStandardModel (standardModel I interp) := isStandardFrame_standardFrame I
/-- Every canonical `standardModel I interp` is a Henkin model. -/
theorem isHenkinModel_standardModel (I : Type v) [Nonempty I]
    (interp : ∀ {α}, S.const α → (standardFrame I).dom α) :
    IsHenkinModel (standardModel I interp) :=
  (isStandardModel_standardModel I interp).isHenkinModel

/-- Positive validity witness: `X₀ → X₀` is valid in all Henkin models over any signature. -/
theorem validInAllHenkin_imp_self :
    ValidInAllHenkin.{u, v} (HolTerm.impTerm (S := S) (.var .o 0) (.var .o 0)) :=
  fun M hM g ↦ (validInHolModelAt_iff_truthVal_evalHenkin M hM g _).mpr
    ((evalHenkin_impTerm_iff g _ _).mpr id)
/-- Positive validity witness: `X₀ → X₀` is valid in all standard models over any signature. -/
theorem validInAllStandard_imp_self :
    ValidInAllStandard.{u, v} (HolTerm.impTerm (S := S) (.var .o 0) (.var .o 0)) :=
  validInAllHenkin_imp_validInAllStandard validInAllHenkin_imp_self

/-- Non-vacuity witness on `ULift ℕ`: `.var .o 0` is not valid in all standard models. -/
theorem not_validInAllStandard_var_o :
    ¬ ValidInAllStandard.{u, v} (HolTerm.var (S := S) .o 0) := by
  intro hvalid
  let M : HolPreModel.{u, v} S := standardModel (ULift.{v} ℕ)
    (fun {α} _ ↦ @Classical.arbitrary _ ((standardFrame _).nonempty α))
  let g : HolAssign M.frame := fun α _ ↦ match α with
    | .o => ULift.up false | .i => ULift.up 0
    | .arr _ β => let _ := nonempty_standardDom (ULift.{v} ℕ) β; fun _ ↦ Classical.arbitrary _
  exact Bool.false_ne_true (congrArg ULift.down
    (denotes_unique (.var .o 0) (hvalid M (isStandardModel_standardModel (ULift.{v} ℕ) _) g)))
/-- Non-vacuity witness: `.var .o 0` is not valid in all Henkin models. -/
theorem not_validInAllHenkin_var_o : ¬ ValidInAllHenkin.{u, v} (HolTerm.var (S := S) .o 0) :=
  fun h ↦ not_validInAllStandard_var_o (validInAllHenkin_imp_validInAllStandard h)

/-- Concrete infinite-domain standard model witness over `ℕ` (at universe `0`). -/
theorem exists_infinite_nat_standardModel : ∃ M : HolPreModel.{u, 0} S,
    IsStandardModel M ∧ IsHenkinModel M ∧ Infinite (M.frame.dom .i) :=
  ⟨standardModel ℕ (fun _ ↦ @Classical.arbitrary _ ((standardFrame ℕ).nonempty _)),
    isStandardModel_standardModel ℕ _, isHenkinModel_standardModel ℕ _,
    SimpleType.infinite_carrier .base⟩

end CanonicalStandard

end Papers.arxiv_2502_19311
