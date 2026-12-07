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

public import Papers.arxiv_2502_19311.Embeddings

/-!
# Hilbert Calculi across Deep and Shallow Modal Embeddings

Formalization of the object-level Hilbert proof systems **K**, **S4**, and **S5** (Section 2,
`final.tex` lines 94–98) and the embedded Hilbert calculi and object-level Sider Ex. 6.10
derivations across the minimal shallow, maximal shallow, and deep embeddings (Section 8 and
Appendix, `PMLinHOL_shallow_minimal_tests`, `PMLinHOL_shallow_tests`, `PMLinHOL_deep_tests`, and
`*_further_tests`) from Christoph Benzmüller, *Faithful Logic Embeddings in HOL -- Deep and
Shallow* (`arXiv:2502.19311v3`), under standard Lean axioms.

## Main declarations

- `HilbertKDeriv`, `HilbertS4Deriv`, `HilbertS5Deriv`: object-level Hilbert calculi for **K**,
  **S4**, and **S5**, with soundness (`hilbertKDeriv_sound_valD`, `hilbertS4Deriv_sound`,
  `hilbertS5Deriv_sound`) and derived schemas (`hilbertKDeriv_self_imp`, `hilbertKDeriv_ex_falso`,
  `hilbertKDeriv_clavius`, `hilbertKDeriv_contraposition`, `hilbertKDeriv_kDia`,
  `hilbertKDeriv_sider610`).
- Embedded Hilbert rules and derivations (`h1_*`, `h2_*`, `h3_*`, `mp_*`, `hcDerived1_*`–`4_*`,
  `nec_*`, `dist_*`, `kDia_*`, `t1a_*`, `t1b_*`) for minimal shallow (`_min`), maximal shallow
  (`_max`), and deep (`_deep`) embeddings.
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

/-! ### Shared Hilbert-calculus combinator helpers -/

section HilbertCombinators

private lemma hilbert_self_imp {F : Type*} (imp : F → F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (φ ψ : F) : Valid (imp φ φ) := by
  have h1 : Valid (imp φ (imp (imp ψ φ) φ)) := hH1 φ (imp ψ φ)
  have h2 : Valid (imp (imp φ (imp (imp ψ φ) φ)) (imp (imp φ (imp ψ φ)) (imp φ φ))) :=
    hH2 φ (imp ψ φ) φ
  have h3 : Valid (imp (imp φ (imp ψ φ)) (imp φ φ)) := hMP h1 h2
  have h4 : Valid (imp φ (imp ψ φ)) := hH1 φ ψ
  exact hMP h4 h3

private lemma hilbert_syllogism {F : Type*} (imp : F → F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    {a b c : F} (hab : Valid (imp a b)) (hbc : Valid (imp b c)) : Valid (imp a c) :=
  hMP hab (hMP (hMP hbc (hH1 (imp b c) a)) (hH2 a b c))

private lemma hilbert_imp_swap {F : Type*} (imp : F → F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    {a b c : F} (h : Valid (imp a (imp b c))) : Valid (imp b (imp a c)) :=
  hilbert_syllogism imp Valid hH1 hH2 hMP (hH1 b a) (hMP h (hH2 a b c))

private lemma hilbert_contract {F : Type*} (imp : F → F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    {a b : F} (h : Valid (imp a (imp a b))) : Valid (imp a b) :=
  hMP (hilbert_self_imp imp Valid hH1 hH2 hMP a a) (hMP h (hH2 a a b))

private lemma hilbert_precompose {F : Type*} (imp : F → F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    {a b : F} (c : F) (hab : Valid (imp a b)) : Valid (imp (imp b c) (imp a c)) :=
  hilbert_imp_swap imp Valid hH1 hH2 hMP
    (hilbert_syllogism imp Valid hH1 hH2 hMP hab
      (hilbert_imp_swap imp Valid hH1 hH2 hMP
        (hilbert_self_imp imp Valid hH1 hH2 hMP (imp b c) (imp b c))))

private lemma hilbert_postcompose {F : Type*} (imp : F → F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (a : F) {b c : F} (hbc : Valid (imp b c)) : Valid (imp (imp a b) (imp a c)) :=
  hMP (hMP hbc (hH1 (imp b c) a)) (hH2 a b c)

private lemma hilbert_ex_falso {F : Type*} (imp : F → F → F) (neg : F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hH3 : ∀ a b, Valid (imp (imp (neg a) (neg b)) (imp b a)))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (φ ψ : F) : Valid (imp φ (imp (neg φ) ψ)) :=
  hilbert_imp_swap imp Valid hH1 hH2 hMP
    (hilbert_syllogism imp Valid hH1 hH2 hMP (hH1 (neg φ) (neg ψ)) (hH3 ψ φ))

private lemma hilbert_dne {F : Type*} (imp : F → F → F) (neg : F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hH3 : ∀ a b, Valid (imp (imp (neg a) (neg b)) (imp b a)))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (φ : F) : Valid (imp (neg (neg φ)) φ) :=
  hilbert_contract imp Valid hH1 hH2 hMP
    (hilbert_syllogism imp Valid hH1 hH2 hMP
      (hilbert_syllogism imp Valid hH1 hH2 hMP
        (hH1 (neg (neg φ)) (neg (neg (neg (neg φ))))) (hH3 (neg (neg (neg φ))) (neg φ)))
      (hH3 φ (neg (neg φ))))

private lemma hilbert_dni {F : Type*} (imp : F → F → F) (neg : F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hH3 : ∀ a b, Valid (imp (imp (neg a) (neg b)) (imp b a)))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (φ : F) : Valid (imp φ (neg (neg φ))) :=
  hMP (hilbert_dne imp neg Valid hH1 hH2 hH3 hMP (neg φ)) (hH3 (neg (neg φ)) φ)

private lemma hilbert_clavius {F : Type*} (imp : F → F → F) (neg : F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hH3 : ∀ a b, Valid (imp (imp (neg a) (neg b)) (imp b a)))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (φ : F) : Valid (imp (imp (neg φ) φ) φ) := by
  let b := neg (imp (neg φ) φ)
  have s1 := hilbert_imp_swap imp Valid hH1 hH2 hMP
    (hilbert_ex_falso imp neg Valid hH1 hH2 hH3 hMP φ b)
  exact hilbert_contract imp Valid hH1 hH2 hMP
    (hilbert_syllogism imp Valid hH1 hH2 hMP (hMP s1 (hH2 (neg φ) φ b)) (hH3 φ (imp (neg φ) φ)))

private lemma hilbert_contraposition {F : Type*} (imp : F → F → F) (neg : F → F)
    (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hH3 : ∀ a b, Valid (imp (imp (neg a) (neg b)) (imp b a)))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (φ ψ : F) : Valid (imp (imp φ ψ) (imp (neg ψ) (neg φ))) :=
  hilbert_syllogism imp Valid hH1 hH2 hMP
    (hilbert_precompose imp Valid hH1 hH2 hMP ψ (hilbert_dne imp neg Valid hH1 hH2 hH3 hMP φ))
    (hilbert_syllogism imp Valid hH1 hH2 hMP
      (hilbert_postcompose imp Valid hH1 hH2 hMP (neg (neg φ))
        (hilbert_dni imp neg Valid hH1 hH2 hH3 hMP ψ))
      (hH3 (neg φ) (neg ψ)))

private lemma hilbert_and_intro {F : Type*} (imp : F → F → F) (neg : F → F) (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hH3 : ∀ a b, Valid (imp (imp (neg a) (neg b)) (imp b a)))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (φ ψ : F) : Valid (imp φ (imp ψ (neg (imp φ (neg ψ))))) :=
  hilbert_syllogism imp Valid hH1 hH2 hMP
    (hilbert_imp_swap imp Valid hH1 hH2 hMP
      (hilbert_self_imp imp Valid hH1 hH2 hMP (imp φ (neg ψ)) (imp φ (neg ψ))))
    (hilbert_syllogism imp Valid hH1 hH2 hMP
      (hilbert_contraposition imp neg Valid hH1 hH2 hH3 hMP (imp φ (neg ψ)) (neg ψ))
      (hilbert_precompose imp Valid hH1 hH2 hMP (neg (imp φ (neg ψ)))
        (hilbert_dni imp neg Valid hH1 hH2 hH3 hMP ψ)))

private lemma hilbert_kDia {F : Type*} (imp : F → F → F) (neg : F → F) (box : F → F)
    (Valid : F → Prop)
    (hH1 : ∀ a b, Valid (imp a (imp b a)))
    (hH2 : ∀ a b c, Valid (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (hH3 : ∀ a b, Valid (imp (imp (neg a) (neg b)) (imp b a)))
    (hMP : ∀ {a b}, Valid a → Valid (imp a b) → Valid b)
    (hDist : ∀ a b, Valid (imp (box (imp a b)) (imp (box a) (box b))))
    (hNec : ∀ {a}, Valid a → Valid (box a))
    (φ ψ : F) : Valid (imp (box (imp φ ψ)) (imp (neg (box (neg φ))) (neg (box (neg ψ))))) :=
  hilbert_syllogism imp Valid hH1 hH2 hMP
    (hilbert_syllogism imp Valid hH1 hH2 hMP
      (hMP (hNec (hilbert_contraposition imp neg Valid hH1 hH2 hH3 hMP φ ψ))
        (hDist (imp φ ψ) (imp (neg ψ) (neg φ))))
      (hDist (neg ψ) (neg φ)))
    (hilbert_contraposition imp neg Valid hH1 hH2 hH3 hMP (box (neg ψ)) (box (neg φ)))

end HilbertCombinators

/-! ### Object-level Hilbert systems K, S4, and S5 -/

section ObjectHilbert

/-- Object-level Hilbert proof system for base modal logic **K** over `PmlFormula S`. -/
inductive HilbertKDeriv {S : Type u} : PmlFormula S → Prop
  /-- Propositional axiom schema H1: $\varphi \supset^d (\psi \supset^d \varphi)$. -/
  | h1 (φ ψ : PmlFormula S) : HilbertKDeriv (.imp φ (.imp ψ φ))
  /-- Propositional axiom schema H2: distribution of implication over implication. -/
  | h2 (φ ψ γ : PmlFormula S) :
      HilbertKDeriv (.imp (.imp φ (.imp ψ γ)) (.imp (.imp φ ψ) (.imp φ γ)))
  /-- Propositional axiom schema H3: contraposition
  $(\neg^d\varphi \supset^d \neg^d\psi) \supset^d (\psi \supset^d \varphi)$. -/
  | h3 (φ ψ : PmlFormula S) :
      HilbertKDeriv (.imp (.imp (.neg φ) (.neg ψ)) (.imp ψ φ))
  /-- Modal distribution axiom K:
  $\Box^d(\varphi \supset^d \psi) \supset^d (\Box^d\varphi \supset^d \Box^d\psi)$. -/
  | dist (φ ψ : PmlFormula S) :
      HilbertKDeriv (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  /-- Modus ponens: from $\varphi$ and $\varphi \supset^d \psi$, derive $\psi$. -/
  | mp {φ ψ : PmlFormula S} :
      HilbertKDeriv φ → HilbertKDeriv (.imp φ ψ) → HilbertKDeriv ψ
  /-- Necessitation: from $\varphi$, derive $\Box^d \varphi$. -/
  | nec {φ : PmlFormula S} : HilbertKDeriv φ → HilbertKDeriv (.box φ)

/-- Object-level Hilbert proof system for modal logic **S4**, extending **K** with `(M)` and
`(4)`. -/
inductive HilbertS4Deriv {S : Type u} : PmlFormula S → Prop
  /-- Embedding of any derivation in base logic **K**. -/
  | ofK {φ : PmlFormula S} : HilbertKDeriv φ → HilbertS4Deriv φ
  /-- Axiom schema M: $\Box^d\varphi \supset^d \varphi$. -/
  | axM (φ : PmlFormula S) : HilbertS4Deriv (.imp (.box φ) φ)
  /-- Axiom schema 4: $\Box^d\varphi \supset^d \Box^d\Box^d\varphi$. -/
  | ax4 (φ : PmlFormula S) : HilbertS4Deriv (.imp (.box φ) (.box (.box φ)))
  /-- Modus ponens in **S4**. -/
  | mp {φ ψ : PmlFormula S} :
      HilbertS4Deriv φ → HilbertS4Deriv (.imp φ ψ) → HilbertS4Deriv ψ
  /-- Necessitation in **S4**. -/
  | nec {φ : PmlFormula S} : HilbertS4Deriv φ → HilbertS4Deriv (.box φ)

/-- Object-level Hilbert proof system for modal logic **S5**, extending **S4** with `(B)`. -/
inductive HilbertS5Deriv {S : Type u} : PmlFormula S → Prop
  /-- Embedding of any derivation in modal logic **S4**. -/
  | ofS4 {φ : PmlFormula S} : HilbertS4Deriv φ → HilbertS5Deriv φ
  /-- Axiom schema B: $\varphi \supset^d \Box^d\Diamond^d\varphi$. -/
  | axB (φ : PmlFormula S) : HilbertS5Deriv (.imp φ (.box (diaD φ)))
  /-- Modus ponens in **S5**. -/
  | mp {φ ψ : PmlFormula S} :
      HilbertS5Deriv φ → HilbertS5Deriv (.imp φ ψ) → HilbertS5Deriv ψ
  /-- Necessitation in **S5**. -/
  | nec {φ : PmlFormula S} : HilbertS5Deriv φ → HilbertS5Deriv (.box φ)

/-- Lift a **K**-derivation into **S5**. -/
theorem HilbertS5Deriv.ofK {S : Type u} {φ : PmlFormula S} (h : HilbertKDeriv φ) :
    HilbertS5Deriv φ :=
  .ofS4 (.ofK h)

/-- Axiom schema M is derivable in **S5**. -/
theorem HilbertS5Deriv.axM {S : Type u} (φ : PmlFormula S) :
    HilbertS5Deriv (.imp (.box φ) φ) :=
  .ofS4 (.axM φ)

/-- Axiom schema 4 is derivable in **S5**. -/
theorem HilbertS5Deriv.ax4 {S : Type u} (φ : PmlFormula S) :
    HilbertS5Deriv (.imp (.box φ) (.box (.box φ))) :=
  .ofS4 (.ax4 φ)

/-- Soundness of `HilbertKDeriv` with respect to universal deep validity `ValD`. -/
theorem hilbertKDeriv_sound_valD {S : Type u} {φ : PmlFormula S} (h : HilbertKDeriv φ) :
    ValD.{u, v} φ := by
  rw [valD_iff]
  induction h with
  | h1 _ _ =>
    exact fun w ↦ valDOn_iff.mpr fun W R V x _ ↦ by
      simp only [relativeTruthD_imp]; exact fun h _ ↦ h
  | h2 _ _ _ =>
    exact fun w ↦ valDOn_iff.mpr fun W R V x _ ↦ by
      simp only [relativeTruthD_imp]; exact fun h1 h2 hφ ↦ h1 hφ (h2 hφ)
  | h3 _ _ =>
    exact fun w ↦ valDOn_iff.mpr fun W R V x _ ↦ by
      simp only [relativeTruthD_imp, relativeTruthD_neg]
      exact fun h hψ ↦ Classical.byContradiction fun hnφ ↦ h hnφ hψ
  | dist _ _ =>
    exact fun w ↦ valDOn_iff.mpr fun W R V x _ ↦ by
      simp only [relativeTruthD_imp, relativeTruthD_box]
      exact fun h1 h2 v hv hxv ↦ h1 v hv hxv (h2 v hv hxv)
  | mp _ _ ih1 ih2 =>
    exact fun w ↦ valDOn_iff.mpr fun W R V x hx ↦
      (relativeTruthD_imp.mp (valDOn_iff.mp (ih2 w) W R V x hx))
        (valDOn_iff.mp (ih1 w) W R V x hx)
  | nec _ ih =>
    exact fun w ↦ valDOn_iff.mpr fun W R V x _ ↦
      relativeTruthD_box.mpr fun v hv _ ↦ valDOn_iff.mp (ih w) W R V v hv

/-- Soundness of `HilbertS4Deriv` on every reflexive and transitive frame. -/
theorem hilbertS4Deriv_sound {S : Type u} {φ : PmlFormula S} (h : HilbertS4Deriv φ) :
    ∀ (w : Type v) (W : Set w) (R : w → w → Prop) (V : S → Set w),
      Std.Refl R → IsTrans w R → ∀ x ∈ W, relativeTruthD W R V x φ := by
  intro w W R V hRefl hTrans
  induction h with
  | ofK hk => exact valDOn_iff.mp (valDOn_of_valD (hilbertKDeriv_sound_valD hk) w) W R V
  | axM _ =>
    exact fun x hx ↦ relativeTruthD_imp.mpr fun hbox ↦
      relativeTruthD_box.mp hbox x hx (hRefl.refl x)
  | ax4 _ =>
    exact fun x _ ↦ by
      simp only [relativeTruthD_imp, relativeTruthD_box]
      exact fun hbox v _ hxv u hu hvu ↦ hbox u hu (hTrans.trans _ _ _ hxv hvu)
  | mp _ _ ih1 ih2 => exact fun x hx ↦ (relativeTruthD_imp.mp (ih2 x hx)) (ih1 x hx)
  | nec _ ih => exact fun x _ ↦ relativeTruthD_box.mpr fun v hv _ ↦ ih v hv

/-- Soundness of `HilbertS5Deriv` on every frame with an equivalence accessibility relation. -/
theorem hilbertS5Deriv_sound {S : Type u} {φ : PmlFormula S} (h : HilbertS5Deriv φ) :
    ∀ (w : Type v) (W : Set w) (R : w → w → Prop) (V : S → Set w),
      EquivalenceRel R → ∀ x ∈ W, relativeTruthD W R V x φ := by
  intro w W R V hEquiv
  obtain ⟨hRefl, hSymm, hTrans⟩ := equivalenceRel_iff.mp hEquiv
  induction h with
  | ofS4 hs4 => exact hilbertS4Deriv_sound hs4 w W R V hRefl hTrans
  | axB _ =>
    exact fun x hx ↦ relativeTruthD_imp.mpr fun hφ ↦ relativeTruthD_box.mpr fun v _ hxv ↦
      relativeTruthD_diaD.mpr ⟨x, hx, hSymm.symm _ _ hxv, hφ⟩
  | mp _ _ ih1 ih2 => exact fun x hx ↦ (relativeTruthD_imp.mp (ih2 x hx)) (ih1 x hx)
  | nec _ ih => exact fun x _ ↦ relativeTruthD_box.mpr fun v hv _ ↦ ih v hv

/-- Derivation of $\varphi \supset^d \varphi$ in `HilbertKDeriv` from `h1`, `h2`, `mp`. -/
theorem hilbertKDeriv_self_imp {S : Type u} (φ : PmlFormula S) :
    HilbertKDeriv (.imp φ φ) :=
  hilbert_self_imp PmlFormula.imp HilbertKDeriv HilbertKDeriv.h1 HilbertKDeriv.h2
    HilbertKDeriv.mp φ φ

/-- Derivation of $\varphi \supset^d (\neg^d\varphi \supset^d \psi)$ in `HilbertKDeriv`. -/
theorem hilbertKDeriv_ex_falso {S : Type u} (φ ψ : PmlFormula S) :
    HilbertKDeriv (.imp φ (.imp (.neg φ) ψ)) :=
  hilbert_ex_falso PmlFormula.imp PmlFormula.neg HilbertKDeriv HilbertKDeriv.h1
    HilbertKDeriv.h2 HilbertKDeriv.h3 HilbertKDeriv.mp φ ψ

/-- Derivation of Clavius's law $(\neg^d\varphi \supset^d \varphi) \supset^d \varphi$ in
`HilbertKDeriv`. -/
theorem hilbertKDeriv_clavius {S : Type u} (φ : PmlFormula S) :
    HilbertKDeriv (.imp (.imp (.neg φ) φ) φ) :=
  hilbert_clavius PmlFormula.imp PmlFormula.neg HilbertKDeriv HilbertKDeriv.h1
    HilbertKDeriv.h2 HilbertKDeriv.h3 HilbertKDeriv.mp φ

/-- Derivation of contraposition
$(\varphi \supset^d \psi) \supset^d (\neg^d\psi \supset^d \neg^d\varphi)$ in
`HilbertKDeriv`. -/
theorem hilbertKDeriv_contraposition {S : Type u} (φ ψ : PmlFormula S) :
    HilbertKDeriv (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ))) :=
  hilbert_contraposition PmlFormula.imp PmlFormula.neg HilbertKDeriv HilbertKDeriv.h1
    HilbertKDeriv.h2 HilbertKDeriv.h3 HilbertKDeriv.mp φ ψ

/-- Derivation of $K_\Diamond$: $\Box^d(\varphi \supset^d \psi) \supset^d (\Diamond^d\varphi
\supset^d \Diamond^d\psi)$ in `HilbertKDeriv`. -/
theorem hilbertKDeriv_kDia {S : Type u} (φ ψ : PmlFormula S) :
    HilbertKDeriv (.imp (.box (.imp φ ψ)) (.imp (diaD φ) (diaD ψ))) := by
  rw [diaD_def, diaD_def]
  exact hilbert_kDia PmlFormula.imp PmlFormula.neg PmlFormula.box HilbertKDeriv
    HilbertKDeriv.h1 HilbertKDeriv.h2 HilbertKDeriv.h3 HilbertKDeriv.mp
    HilbertKDeriv.dist HilbertKDeriv.nec φ ψ

/-- Object-level proof of Sider (2009) Ex. 6.10 in `HilbertKDeriv`:
$\Box^d p \supset^d (\Diamond^d q \supset^d \Diamond^d(p \land^d q))$. -/
theorem hilbertKDeriv_sider610 {S : Type u} (p q : S) :
    HilbertKDeriv
      (.imp (.box (.atm p)) (.imp (diaD (.atm q)) (diaD (andD (.atm p) (.atm q))))) := by
  have h1 : HilbertKDeriv (.imp (.atm p) (.imp (.atm q) (andD (.atm p) (.atm q)))) := by
    rw [andD_def]
    exact hilbert_and_intro PmlFormula.imp PmlFormula.neg HilbertKDeriv HilbertKDeriv.h1
      HilbertKDeriv.h2 HilbertKDeriv.h3 HilbertKDeriv.mp (.atm p) (.atm q)
  have h2 := HilbertKDeriv.nec h1
  have h3 := HilbertKDeriv.mp h2 (HilbertKDeriv.dist _ _)
  have h4 := hilbertKDeriv_kDia (.atm q) (andD (.atm p) (.atm q))
  exact hilbert_syllogism PmlFormula.imp HilbertKDeriv HilbertKDeriv.h1 HilbertKDeriv.h2
    HilbertKDeriv.mp h3 h4

end ObjectHilbert

/-! ### Embedded Hilbert calculi across minimal shallow, maximal shallow, and deep embeddings -/

section EmbeddedHilbert

section MinShallowHilbert
variable {S : Type u} {w : Type v}

/-- Axiom schema H1 is valid in the minimal shallow embedding
(`PMLinHOL_shallow_minimal_tests`). -/
theorem h1_min {φ ψ : MinShallowFormula w} : ValM (impM φ (impM ψ φ)) := by
  simp only [valM_iff, relativeTruthM_iff, impM_apply]
  exact fun _ hφ _ ↦ hφ

/-- Axiom schema H2 is valid in the minimal shallow embedding. -/
theorem h2_min {φ ψ γ : MinShallowFormula w} :
    ValM (impM (impM φ (impM ψ γ)) (impM (impM φ ψ) (impM φ γ))) := by
  simp only [valM_iff, relativeTruthM_iff, impM_apply]
  exact fun _ h1 h2 hφ ↦ h1 hφ (h2 hφ)

/-- Axiom schema H3 is valid in the minimal shallow embedding. -/
theorem h3_min {φ ψ : MinShallowFormula w} :
    ValM (impM (impM (negM φ) (negM ψ)) (impM ψ φ)) := by
  simp only [valM_iff, relativeTruthM_iff, impM_apply, negM_apply]
  exact fun _ h hψ ↦ Classical.byContradiction fun hnφ ↦ h hnφ hψ

/-- Modus ponens preserves minimal shallow validity. -/
theorem mp_min {φ ψ : MinShallowFormula w} (hφ : ValM φ) (himp : ValM (impM φ ψ)) :
    ValM ψ :=
  valM_iff.mpr fun x ↦ relativeTruthM_iff.mpr
    ((impM_apply.mp (relativeTruthM_iff.mp (valM_iff.mp himp x)))
      (relativeTruthM_iff.mp (valM_iff.mp hφ x)))

/-- Derived theorem $\varphi \supset^m \varphi$ proved strictly from `h1_min`, `h2_min`, and
`mp_min`. -/
theorem hcDerived1_min {φ : MinShallowFormula w} : ValM (impM φ φ) :=
  hilbert_self_imp impM ValM (fun _ _ ↦ h1_min) (fun _ _ _ ↦ h2_min) mp_min φ φ

/-- Derived theorem $\varphi \supset^m (\neg^m\varphi \supset^m \psi)$ in minimal shallow HOL. -/
theorem hcDerived2_min {φ ψ : MinShallowFormula w} : ValM (impM φ (impM (negM φ) ψ)) :=
  hilbert_ex_falso impM negM ValM (fun _ _ ↦ h1_min) (fun _ _ _ ↦ h2_min)
    (fun _ _ ↦ h3_min) mp_min φ ψ

/-- Derived theorem $(\neg^m\varphi \supset^m \varphi) \supset^m \varphi$ in minimal shallow
HOL. -/
theorem hcDerived3_min {φ : MinShallowFormula w} : ValM (impM (impM (negM φ) φ) φ) :=
  hilbert_clavius impM negM ValM (fun _ _ ↦ h1_min) (fun _ _ _ ↦ h2_min)
    (fun _ _ ↦ h3_min) mp_min φ

/-- Derived contraposition $(\varphi \supset^m \psi) \supset^m (\neg^m\psi \supset^m
\neg^m\varphi)$ in minimal shallow HOL. -/
theorem hcDerived4_min {φ ψ : MinShallowFormula w} :
    ValM (impM (impM φ ψ) (impM (negM ψ) (negM φ))) :=
  hilbert_contraposition impM negM ValM (fun _ _ ↦ h1_min) (fun _ _ _ ↦ h2_min)
    (fun _ _ ↦ h3_min) mp_min φ ψ

/-- Necessitation preserves minimal shallow validity for any accessibility relation `R`. -/
theorem nec_min (R : w → w → Prop) {φ : MinShallowFormula w} (hφ : ValM φ) :
    ValM (boxM R φ) :=
  valM_iff.mpr fun _ ↦ relativeTruthM_iff.mpr
    (boxM_apply.mpr fun v _ ↦ relativeTruthM_iff.mp (valM_iff.mp hφ v))

/-- Modal distribution axiom K holds in the minimal shallow embedding. -/
theorem dist_min (R : w → w → Prop) {φ ψ : MinShallowFormula w} :
    ValM (impM (boxM R (impM φ ψ)) (impM (boxM R φ) (boxM R ψ))) := by
  simp only [valM_iff, relativeTruthM_iff, impM_apply, boxM_apply]
  exact fun _ h1 h2 v hxv ↦ h1 v hxv (h2 v hxv)

/-- Derived modal principle $K_\Diamond$ in the minimal shallow embedding. -/
theorem kDia_min (R : w → w → Prop) {φ ψ : MinShallowFormula w} :
    ValM (impM (boxM R (impM φ ψ)) (impM (diaM R φ) (diaM R ψ))) := by
  simp only [valM_iff, relativeTruthM_iff, impM_apply, boxM_apply, diaM_apply]
  exact fun _ h1 ⟨v, hxv, hφ⟩ ↦ ⟨v, hxv, h1 v hxv hφ⟩

/-- Sider Ex. 6.10 proved semantically in the minimal shallow embedding (`T1a`). -/
theorem t1a_min (R : w → w → Prop) (V : S → Set w) (p q : S) :
    ValM (impM (boxM R (atmM V p))
      (impM (diaM R (atmM V q)) (diaM R (andM (atmM V p) (atmM V q))))) := by
  simp only [valM_iff, relativeTruthM_iff, impM_apply, boxM_apply, diaM_apply, andM_apply,
    atmM_apply]
  exact fun _ hp ⟨v, hxv, hq⟩ ↦ ⟨v, hxv, hp v hxv, hq⟩

/-- Sider Ex. 6.10 proved interactively in object logic K inside minimal shallow HOL (`T1b`). -/
theorem t1b_min (R : w → w → Prop) (V : S → Set w) (p q : S) :
    ValM (impM (boxM R (atmM V p))
      (impM (diaM R (atmM V q)) (diaM R (andM (atmM V p) (atmM V q))))) := by
  have s1 : ValM (impM (atmM V p) (impM (atmM V q) (andM (atmM V p) (atmM V q)))) := by
    rw [andM_def]
    exact hilbert_and_intro impM negM ValM (fun _ _ ↦ h1_min) (fun _ _ _ ↦ h2_min)
      (fun _ _ ↦ h3_min) mp_min (atmM V p) (atmM V q)
  have s2 := nec_min R s1
  have s3 := mp_min s2 (dist_min R)
  exact hilbert_syllogism impM ValM (fun _ _ ↦ h1_min) (fun _ _ _ ↦ h2_min) mp_min s3 (kDia_min R)

end MinShallowHilbert

section MaxShallowHilbert
variable {S : Type u} {w : Type v}

/-- Axiom schema H1 is valid in the maximal shallow embedding (`PMLinHOL_shallow_tests`). -/
theorem h1_max {φ ψ : MaxShallowFormula S w} : ValSOn w (impS φ (impS ψ φ)) := by
  simp only [valSOn_iff, relativeTruthS_iff, impS_apply]
  exact fun _ _ _ _ _ hφ _ ↦ hφ

/-- Axiom schema H2 is valid in the maximal shallow embedding. -/
theorem h2_max {φ ψ γ : MaxShallowFormula S w} :
    ValSOn w (impS (impS φ (impS ψ γ)) (impS (impS φ ψ) (impS φ γ))) := by
  simp only [valSOn_iff, relativeTruthS_iff, impS_apply]
  exact fun _ _ _ _ _ h1 h2 hφ ↦ h1 hφ (h2 hφ)

/-- Axiom schema H3 is valid in the maximal shallow embedding. -/
theorem h3_max {φ ψ : MaxShallowFormula S w} :
    ValSOn w (impS (impS (negS φ) (negS ψ)) (impS ψ φ)) := by
  simp only [valSOn_iff, relativeTruthS_iff, impS_apply, negS_apply]
  exact fun _ _ _ _ _ h hψ ↦ Classical.byContradiction fun hnφ ↦ h hnφ hψ

/-- Modus ponens preserves maximal shallow validity. -/
theorem mp_max {φ ψ : MaxShallowFormula S w} (hφ : ValSOn w φ) (himp : ValSOn w (impS φ ψ)) :
    ValSOn w ψ :=
  valSOn_iff.mpr fun W R V x hx ↦ relativeTruthS_iff.mpr
    ((impS_apply.mp (relativeTruthS_iff.mp (valSOn_iff.mp himp W R V x hx)))
      (relativeTruthS_iff.mp (valSOn_iff.mp hφ W R V x hx)))

/-- Derived theorem $\varphi \supset^s \varphi$ proved strictly from `h1_max`, `h2_max`, and
`mp_max`. -/
theorem hcDerived1_max {φ : MaxShallowFormula S w} : ValSOn w (impS φ φ) :=
  hilbert_self_imp impS (ValSOn w) (fun _ _ ↦ h1_max) (fun _ _ _ ↦ h2_max) mp_max φ φ

/-- Derived theorem $\varphi \supset^s (\neg^s\varphi \supset^s \psi)$ in maximal shallow HOL. -/
theorem hcDerived2_max {φ ψ : MaxShallowFormula S w} : ValSOn w (impS φ (impS (negS φ) ψ)) :=
  hilbert_ex_falso impS negS (ValSOn w) (fun _ _ ↦ h1_max) (fun _ _ _ ↦ h2_max)
    (fun _ _ ↦ h3_max) mp_max φ ψ

/-- Derived theorem $(\neg^s\varphi \supset^s \varphi) \supset^s \varphi$ in maximal shallow
HOL. -/
theorem hcDerived3_max {φ : MaxShallowFormula S w} : ValSOn w (impS (impS (negS φ) φ) φ) :=
  hilbert_clavius impS negS (ValSOn w) (fun _ _ ↦ h1_max) (fun _ _ _ ↦ h2_max)
    (fun _ _ ↦ h3_max) mp_max φ

/-- Derived contraposition $(\varphi \supset^s \psi) \supset^s (\neg^s\psi \supset^s
\neg^s\varphi)$ in maximal shallow HOL. -/
theorem hcDerived4_max {φ ψ : MaxShallowFormula S w} :
    ValSOn w (impS (impS φ ψ) (impS (negS ψ) (negS φ))) :=
  hilbert_contraposition impS negS (ValSOn w) (fun _ _ ↦ h1_max) (fun _ _ _ ↦ h2_max)
    (fun _ _ ↦ h3_max) mp_max φ ψ

/-- Necessitation preserves maximal shallow validity. -/
theorem nec_max {φ : MaxShallowFormula S w} (hφ : ValSOn w φ) : ValSOn w (boxS φ) :=
  valSOn_iff.mpr fun W R V _ _ ↦ relativeTruthS_iff.mpr
    (boxS_apply.mpr fun v hv _ ↦ relativeTruthS_iff.mp (valSOn_iff.mp hφ W R V v hv))

/-- Modal distribution axiom K holds in the maximal shallow embedding. -/
theorem dist_max {φ ψ : MaxShallowFormula S w} :
    ValSOn w (impS (boxS (impS φ ψ)) (impS (boxS φ) (boxS ψ))) := by
  simp only [valSOn_iff, relativeTruthS_iff, impS_apply, boxS_apply]
  exact fun _ _ _ _ _ h1 h2 v hv hxv ↦ h1 v hv hxv (h2 v hv hxv)

/-- Derived modal principle $K_\Diamond$ in the maximal shallow embedding. -/
theorem kDia_max {φ ψ : MaxShallowFormula S w} :
    ValSOn w (impS (boxS (impS φ ψ)) (impS (diaS φ) (diaS ψ))) := by
  simp only [valSOn_iff, relativeTruthS_iff, impS_apply, boxS_apply, diaS_apply]
  exact fun _ _ _ _ _ h1 ⟨v, hv, hxv, hφ⟩ ↦ ⟨v, hv, hxv, h1 v hv hxv hφ⟩

/-- Sider Ex. 6.10 proved semantically in the maximal shallow embedding (`T1a`). -/
theorem t1a_max (p q : S) :
    ValSOn w (impS (boxS (atmS p))
      (impS (diaS (atmS q)) (diaS (andS (atmS p) (atmS q))))) := by
  simp only [valSOn_iff, relativeTruthS_iff, impS_apply, boxS_apply, diaS_apply, andS_apply,
    atmS_apply]
  exact fun _ _ _ _ _ hp ⟨v, hv, hxv, hq⟩ ↦ ⟨v, hv, hxv, hp v hv hxv, hq⟩

/-- Sider Ex. 6.10 proved interactively in object logic K inside maximal shallow HOL (`T1b`). -/
theorem t1b_max (p q : S) :
    ValSOn w (impS (boxS (atmS p))
      (impS (diaS (atmS q)) (diaS (andS (atmS p) (atmS q))))) := by
  have s1 : ValSOn w (impS (atmS p) (impS (atmS q) (andS (atmS p) (atmS q)))) := by
    rw [andS_def]
    exact hilbert_and_intro impS negS (ValSOn w) (fun _ _ ↦ h1_max) (fun _ _ _ ↦ h2_max)
      (fun _ _ ↦ h3_max) mp_max (atmS p) (atmS q)
  have s2 := nec_max s1
  have s3 := mp_max s2 dist_max
  exact hilbert_syllogism impS (ValSOn w) (fun _ _ ↦ h1_max) (fun _ _ _ ↦ h2_max)
    mp_max s3 kDia_max

end MaxShallowHilbert

section DeepHilbert
variable {S : Type u}

/-- Axiom schema H1 is valid in the deep embedding (`PMLinHOL_deep_tests`). -/
theorem h1_deep (φ ψ : PmlFormula S) : ValD.{u, v} (.imp φ (.imp ψ φ)) :=
  hilbertKDeriv_sound_valD (.h1 φ ψ)

/-- Axiom schema H2 is valid in the deep embedding. -/
theorem h2_deep (φ ψ γ : PmlFormula S) :
    ValD.{u, v} (.imp (.imp φ (.imp ψ γ)) (.imp (.imp φ ψ) (.imp φ γ))) :=
  hilbertKDeriv_sound_valD (.h2 φ ψ γ)

/-- Axiom schema H3 is valid in the deep embedding. -/
theorem h3_deep (φ ψ : PmlFormula S) :
    ValD.{u, v} (.imp (.imp (.neg φ) (.neg ψ)) (.imp ψ φ)) :=
  hilbertKDeriv_sound_valD (.h3 φ ψ)

/-- Modus ponens preserves universal deep validity. -/
theorem mp_deep {φ ψ : PmlFormula S} (hφ : ValD.{u, v} φ) (himp : ValD.{u, v} (.imp φ ψ)) :
    ValD.{u, v} ψ :=
  valD_iff.mpr fun w ↦ valDOn_iff.mpr fun W R V x hx ↦
    (relativeTruthD_imp.mp (valDOn_iff.mp (valDOn_of_valD himp w) W R V x hx))
      (valDOn_iff.mp (valDOn_of_valD hφ w) W R V x hx)

/-- Derived theorem $\varphi \supset^d \varphi$ proved strictly from `h1_deep`, `h2_deep`,
`mp_deep`. -/
theorem hcDerived1_deep (φ : PmlFormula S) : ValD.{u, v} (.imp φ φ) :=
  hilbert_self_imp PmlFormula.imp (ValD.{u, v}) h1_deep h2_deep mp_deep φ φ

/-- Derived theorem $\varphi \supset^d (\neg^d\varphi \supset^d \psi)$ in the deep
embedding. -/
theorem hcDerived2_deep (φ ψ : PmlFormula S) : ValD.{u, v} (.imp φ (.imp (.neg φ) ψ)) :=
  hilbert_ex_falso PmlFormula.imp PmlFormula.neg (ValD.{u, v})
    h1_deep h2_deep h3_deep mp_deep φ ψ

/-- Derived theorem $(\neg^d\varphi \supset^d \varphi) \supset^d \varphi$ in the deep
embedding. -/
theorem hcDerived3_deep (φ : PmlFormula S) : ValD.{u, v} (.imp (.imp (.neg φ) φ) φ) :=
  hilbert_clavius PmlFormula.imp PmlFormula.neg (ValD.{u, v})
    h1_deep h2_deep h3_deep mp_deep φ

/-- Derived contraposition $(\varphi \supset^d \psi) \supset^d (\neg^d\psi \supset^d
\neg^d\varphi)$ in the deep embedding. -/
theorem hcDerived4_deep (φ ψ : PmlFormula S) :
    ValD.{u, v} (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ))) :=
  hilbert_contraposition PmlFormula.imp PmlFormula.neg (ValD.{u, v})
    h1_deep h2_deep h3_deep mp_deep φ ψ

/-- Necessitation preserves universal deep validity. -/
theorem nec_deep {φ : PmlFormula S} (hφ : ValD.{u, v} φ) : ValD.{u, v} (.box φ) :=
  valD_iff.mpr fun w ↦ valDOn_iff.mpr fun W R V _ _ ↦
    relativeTruthD_box.mpr fun v hv _ ↦ valDOn_iff.mp (valDOn_of_valD hφ w) W R V v hv

/-- Modal distribution axiom K holds in the deep embedding. -/
theorem dist_deep (φ ψ : PmlFormula S) :
    ValD.{u, v} (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))) :=
  hilbertKDeriv_sound_valD (.dist φ ψ)

/-- Derived modal principle $K_\Diamond$ in the deep embedding. -/
theorem kDia_deep (φ ψ : PmlFormula S) :
    ValD.{u, v} (.imp (.box (.imp φ ψ)) (.imp (diaD φ) (diaD ψ))) := by
  simp only [valD_iff, valDOn_iff, relativeTruthD_imp, relativeTruthD_box, relativeTruthD_diaD]
  exact fun _ _ _ _ _ _ h1 ⟨v, hv, hxv, hφ⟩ ↦ ⟨v, hv, hxv, h1 v hv hxv hφ⟩

/-- Sider Ex. 6.10 proved semantically in the deep embedding (`T1a`). -/
theorem t1a_deep (p q : S) :
    ValD.{u, v} (.imp (.box (.atm p))
      (.imp (diaD (.atm q)) (diaD (andD (.atm p) (.atm q))))) := by
  simp only [valD_iff, valDOn_iff, relativeTruthD_imp, relativeTruthD_box, relativeTruthD_diaD,
    relativeTruthD_andD, relativeTruthD_atm]
  exact fun _ _ _ _ _ _ hp ⟨v, hv, hxv, hq⟩ ↦ ⟨v, hv, hxv, hp v hv hxv, hq⟩

/-- Sider Ex. 6.10 proved interactively in object logic K inside the deep embedding (`T1b`). -/
theorem t1b_deep (p q : S) :
    ValD.{u, v} (.imp (.box (.atm p))
      (.imp (diaD (.atm q)) (diaD (andD (.atm p) (.atm q))))) := by
  have s1 : ValD.{u, v} (.imp (.atm p) (.imp (.atm q) (andD (.atm p) (.atm q)))) := by
    rw [andD_def]
    exact hilbert_and_intro PmlFormula.imp PmlFormula.neg (ValD.{u, v})
      h1_deep h2_deep h3_deep mp_deep (.atm p) (.atm q)
  have s2 := nec_deep s1
  have s3 := mp_deep s2 (dist_deep _ _)
  exact hilbert_syllogism PmlFormula.imp (ValD.{u, v}) h1_deep h2_deep mp_deep s3 (kDia_deep _ _)

end DeepHilbert

end EmbeddedHilbert

end Papers.arxiv_2502_19311
