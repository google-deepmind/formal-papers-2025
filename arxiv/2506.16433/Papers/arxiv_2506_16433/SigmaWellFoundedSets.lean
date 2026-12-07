module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Coinductive
   well-foundedness", arXiv:2506.16433 (v2), https://arxiv.org/abs/2506.16433v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16433.SumAndLexWellFounded

import Mathlib.Data.Fin.Basic

/-!
# Families of Sets and Sigma-Sets of Existentially Well-Founded Sets

This module formalizes Section 6 Part 3 (`Constructive_LNP2.tex:1785-1925`) of Iosif Petrakis,
*Coinductive well-foundedness* (`arXiv:2506.16433v2`), under standard Lean axioms: indexed
families of sets in `(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})` with proof-relevant
transport maps, constant and `\mathbb{2}`-indexed families, canonical fiber isomorphisms, the
exterior union (Sigma-set) `\sum_{i \in I} \mathcal{X}_i`, the first projection
`\mathrm{pr}_1^{\mathcal{X}}` and its exact `<`-preservation criterion, preservation of
strongness and dichotomy, closure of `\exists\mathbf{WFSet}` under Sigma-sets, and the canonical
isomorphism identifying `\sum_{i \in \mathbb{2}} \mathcal{X}_i` with the ordinal sum
`\mathcal{X} + \mathcal{Y}`.

## Main declarations

- `SetExtIneqRel.diag`, `RelFamily`, `RelFamily.transport_id`, `RelFamily.transport_comp`,
  `RelFamily.transport_hom_id`, `RelFamily.transport_hom_comp`, `RelFamily.transport_symm_left`,
  `RelFamily.transport_symm_right`, `RelFamily.transport_ne`, `RelFamily.fiberIso`,
  `RelFamily.const`, `RelFamily.two`.
- `RelFamily.sigmaSetoid`, `RelFamily.sigma`, `RelFamily.pr₁`,
  `RelFamily.pr₁_preservesLt_iff`, `RelFamily.negNat_pr₁_preservesLt_of_isExistsWF`,
  `RelFamily.not_exists_strExtFunRel_pr₁_of_isExistsWF`,
  `RelFamily.const_nat_nat_pr₁_not_preservesLt`, `unitNat`, `constUnitNatPr₁`,
  `leNat`, `constLeNatNatPr₁`.
- `RelFamily.sigma_isStrong`, `RelFamily.sigma_isDichotomous`,
  `RelFamily.sigma_isExistsWF`, `ExistsWFSet.sigma`, `RelFamily.twoSigmaIsoSum`,
  `ExistsWFSet.twoSigmaIsoSum`, `SetExtIneqRel.sum_isExistsWF_via_sigma`.

## Source correspondence

- `\label{def: famofsets}` (`Constructive_LNP2.tex:1798-1851`): `SetExtIneqRel.diag`,
  `RelFamily`, `RelFamily.transport_hom_id`, `RelFamily.transport_hom_comp`,
  `RelFamily.fiberIso`, `RelFamily.const`, `RelFamily.two`.
- `\label{prp: sigmaset}`(i) (`Constructive_LNP2.tex:1857-1874`, `1884-1904`):
  `RelFamily.sigmaSetoid`, `RelFamily.sigma`, `RelFamily.pr₁`,
  `RelFamily.pr₁_preservesLt_iff`, `RelFamily.negNat_pr₁_preservesLt_of_isExistsWF`,
  `RelFamily.not_exists_strExtFunRel_pr₁_of_isExistsWF`,
  `RelFamily.const_nat_nat_pr₁_not_preservesLt`, `unitNat`, `constUnitNatPr₁`, `leNat`,
  `constLeNatNatPr₁`.
- `\label{prp: sigmaset}`(ii) (`Constructive_LNP2.tex:1875-1876`, `1905-1906`):
  `RelFamily.sigma_isStrong`, `RelFamily.sigma_isDichotomous`.
- `\label{prp: sigmaset}`(iii) (`Constructive_LNP2.tex:1877-1879`, `1907-1921`):
  `RelFamily.sigma_isExistsWF`, `ExistsWFSet.sigma`.
- `Constructive_LNP2.tex:1924-1925`: `RelFamily.twoSigmaToSum`, `RelFamily.sumToTwoSigma`,
  `RelFamily.twoSigmaIsoSum`, `ExistsWFSet.twoSigmaIsoSum`,
  `SetExtIneqRel.sum_isExistsWF_via_sigma`.

## Formalization Notes

- `Constructive_LNP2.tex:1873-1874, 1902-1904` (`\label{prp: sigmaset}`(i)): the proposition
  states without side conditions that `\mathrm{pr}_1^{\mathcal{X}}` is not in
  `\mathbf{StrExtFunRel}`, whereas the proof derives `\bot_{\mathbb{N}}` under `I \in
  \exists\mathbf{WFSet}` from the existence of `i \in I` and `x, y \in \chi_0(i)` with
  `x <_{\chi_0(i)} y` (`RelFamily.pr₁_preservesLt_iff`,
  `RelFamily.negNat_pr₁_preservesLt_of_isExistsWF`,
  `RelFamily.not_exists_strExtFunRel_pr₁_of_isExistsWF`). Within `\exists\mathbf{WFSet}`, for the
  constant `\mathcal{N}`-indexed family with inhabited singleton fiber `unitNat :=
  \mathcal{N}.\mathrm{subset}\,\{0\}` (strong, dichotomous, discrete, and in
  `\exists\mathbf{WFSet}`), `\mathrm{pr}_1^{\mathcal{X}}` lifts to `constUnitNatPr₁` in
  `\mathbf{StrExtFunRel}`; in `\mathbf{SetExtIneqRel}` outside `\exists\mathbf{WFSet}`, for
  `leNat := (\mathbb{N}, =, \neq, \le)` with fiber `\mathcal{N}`, `\mathrm{pr}_1^{\mathcal{X}}`
  lifts to `constLeNatNatPr₁`.
-/

public section

namespace Papers.arxiv_2506_16433

open CategoryTheory

universe u v

/-! ### 1. Indexed families of sets in `(SetExtIneqRel, StrExtFunRel)` -/

namespace SetExtIneqRel

/-- The diagonal extensional subset `D(I) := {(i, j) ∈ I × I | i =_I j}` of `I × I`. -/
def diag (I : SetExtIneqRel.{u}) : ExtSet (I.prod I).toBishopSet where
  carrier := {p : I × I | p.1 ≈ p.2}
  mem_congr' _ _ hpq hp := Setoid.trans (Setoid.symm hpq.1) (Setoid.trans hp hpq.2)

@[simp]
lemma mem_diag (I : SetExtIneqRel.{u}) (p : I.prod I) :
    p ∈ I.diag ↔ p.1 ≈ p.2 := ExtSet.mem_mk _ _ p

end SetExtIneqRel

/-- A family of sets `(\chi_0, \chi_1)` in `(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})`
indexed by `I ∈ \mathbf{SetExtIneqRel}`, consisting of fiber objects `\chi_0(i)` and transport
morphisms `\chi_{ij} ∈ \mathbf{StrExtFunRel}(\chi_0(i), \chi_0(j))` for `i =_I j` satisfying the
identity and commutative-triangle laws up to fiber equality. -/
structure RelFamily (I : SetExtIneqRel.{u}) : Type (max u (v + 1)) where
  /-- Fiber assignment `\chi_0 : I \rightsquigarrow \mathbb{V}_0^{\neq, <}`. -/
  fiber : I → SetExtIneqRel.{v}
  /-- Modulus of function-likeness (transport maps) `\chi_{ij} : \chi_0(i) \to \chi_0(j)`. -/
  transport : ∀ ⦃i j : I⦄, i ≈ j → StrExtFunRel (fiber i) (fiber j)
  /-- Identity transport law: `\chi_{ii}(x) =_{\chi_0(i)} x` for every `i ∈ I`. -/
  transport_id' : ∀ (i : I) (h : i ≈ i) (x : fiber i), transport h x ≈ x
  /-- Triangle transport law: `\chi_{jk}(\chi_{ij}(x)) =_{\chi_0(k)} \chi_{ik}(x)`. -/
  transport_comp' : ∀ ⦃i j k : I⦄ (hij : i ≈ j) (hjk : j ≈ k) (x : fiber i),
    transport hjk (transport hij x) ≈ transport (Setoid.trans hij hjk) x

namespace RelFamily

section General

variable {I : SetExtIneqRel.{u}}

/-- On any reflexive witness `h : i ≈ i`, the transport map `\chi_{ii}` is pointwise equivalent
to the identity on `\chi_0(i)`. -/
lemma transport_id (F : RelFamily.{u, v} I) (i : I) (h : i ≈ i) (x : F.fiber i) :
    F.transport h x ≈ x :=
  F.transport_id' i h x

/-- Composing transport maps `\chi_{ij}` and `\chi_{jk}` agrees pointwise with `\chi_{ik}`. -/
lemma transport_comp (F : RelFamily.{u, v} I) {i j k : I} (hij : i ≈ j) (hjk : j ≈ k)
    (x : F.fiber i) :
    F.transport hjk (F.transport hij x) ≈ F.transport (Setoid.trans hij hjk) x :=
  F.transport_comp' hij hjk x

/-- Categorical identity law for transport morphisms in `\mathbf{SetExtIneqRel}`:
`[\chi_{ii}] = \mathrm{id}_{\chi_0(i)}`. -/
theorem transport_hom_id (F : RelFamily.{u, v} I) (i : I) (h : i ≈ i) :
    StrExtRelHom.ofFun (F.transport h) = 𝟙 (F.fiber i) := by
  refine (StrExtRelHom.ofFun_eq_iff _ _).mpr fun x ↦ ?_
  rw [StrExtFunRel.id_apply]
  exact F.transport_id i h x

/-- Categorical commutative-triangle law for transport morphisms in `\mathbf{SetExtIneqRel}`:
`[\chi_{ij}] \gg [\chi_{jk}] = [\chi_{ik}]`. -/
theorem transport_hom_comp (F : RelFamily.{u, v} I) {i j k : I} (hij : i ≈ j) (hjk : j ≈ k) :
    CategoryStruct.comp (X := F.fiber i) (Y := F.fiber j) (Z := F.fiber k)
        (StrExtRelHom.ofFun (F.transport hij)) (StrExtRelHom.ofFun (F.transport hjk)) =
      StrExtRelHom.ofFun (F.transport (Setoid.trans hij hjk)) := by
  change StrExtRelHom.comp (StrExtRelHom.ofFun (F.transport hij))
    (StrExtRelHom.ofFun (F.transport hjk)) = _
  rw [StrExtRelHom.comp_ofFun]
  refine (StrExtRelHom.ofFun_eq_iff _ _).mpr fun x ↦ ?_
  rw [StrExtFunRel.comp_apply]
  exact F.transport_comp hij hjk x

/-- Left-inverse transport law: `\chi_{ji}(\chi_{ij}(x)) =_{\chi_0(i)} x`. -/
lemma transport_symm_left (F : RelFamily.{u, v} I) {i j : I} (hij : i ≈ j) (x : F.fiber i) :
    F.transport (Setoid.symm hij) (F.transport hij x) ≈ x :=
  Setoid.trans (F.transport_comp hij (Setoid.symm hij) x)
    (F.transport_id i (Setoid.trans hij (Setoid.symm hij)) x)

/-- Right-inverse transport law: `\chi_{ij}(\chi_{ji}(y)) =_{\chi_0(j)} y`. -/
lemma transport_symm_right (F : RelFamily.{u, v} I) {i j : I} (hij : i ≈ j) (y : F.fiber j) :
    F.transport hij (F.transport (Setoid.symm hij) y) ≈ y :=
  F.transport_symm_left (Setoid.symm hij) y

/-- Forward inequality preservation of `\chi_{ij}`, deduced from strong extensionality of the
inverse transport map `\chi_{ji}` and extensionality of `\neq_{\chi_0(i)}`. -/
theorem transport_ne (F : RelFamily.{u, v} I) {i j : I} (hij : i ≈ j) {x x' : F.fiber i}
    (hne : (F.fiber i).ne x x') :
    (F.fiber j).ne (F.transport hij x) (F.transport hij x') :=
  (F.transport (Setoid.symm hij)).strongExt
    ((F.fiber i).ne_congr (Setoid.symm (F.transport_symm_left hij x))
      (Setoid.symm (F.transport_symm_left hij x')) hne)

/-- Canonical isomorphism `(\chi_{ij}, \chi_{ji}) : \chi_0(i) \cong \chi_0(j)` in
`\mathbf{SetExtIneqRel}` associated to an index equality `i =_I j`. -/
def fiberIso (F : RelFamily.{u, v} I) {i j : I} (hij : i ≈ j) : F.fiber i ≅ F.fiber j where
  hom := StrExtRelHom.ofFun (F.transport hij)
  inv := StrExtRelHom.ofFun (F.transport (Setoid.symm hij))
  hom_inv_id := (F.transport_hom_comp hij (Setoid.symm hij)).trans
    (F.transport_hom_id i (Setoid.trans hij (Setoid.symm hij)))
  inv_hom_id := (F.transport_hom_comp (Setoid.symm hij) hij).trans
    (F.transport_hom_id j (Setoid.trans (Setoid.symm hij) hij))

@[simp]
lemma fiberIso_hom (F : RelFamily.{u, v} I) {i j : I} (hij : i ≈ j) :
    (F.fiberIso hij).hom = StrExtRelHom.ofFun (F.transport hij) := by rfl

@[simp]
lemma fiberIso_inv (F : RelFamily.{u, v} I) {i j : I} (hij : i ≈ j) :
    (F.fiberIso hij).inv = StrExtRelHom.ofFun (F.transport (Setoid.symm hij)) := by rfl

end General

/-- The constant `I`-indexed family with constant fiber `X` and identity transport maps. -/
@[expose]
def const (I : SetExtIneqRel.{u}) (X : SetExtIneqRel.{v}) : RelFamily.{u, v} I where
  fiber _ := X
  transport {_ _} _ := StrExtFunRel.id X
  transport_id' _ _ x := by rw [StrExtFunRel.id_apply]
  transport_comp' {_ _ _} _ _ x := by simp only [StrExtFunRel.id_apply]; exact Setoid.refl x

@[simp]
lemma const_fiber (I : SetExtIneqRel.{u}) (X : SetExtIneqRel.{v}) (i : I) :
    (const I X).fiber i = X := by rfl

@[simp]
lemma const_transport (I : SetExtIneqRel.{u}) (X : SetExtIneqRel.{v}) {i j : I} (h : i ≈ j) :
    (const I X).transport h = StrExtFunRel.id X := by rfl

/-- The `\mathbb{2}`-indexed family of `X` and `Y` in `\mathbf{SetExtIneqRel}` with
`\chi_0(0) := X`, `\chi_0(1) := Y`, `\chi_{00} := \mathrm{id}_X`, and
`\chi_{11} := \mathrm{id}_Y`. -/
@[expose]
def two (X Y : SetExtIneqRel.{u}) : RelFamily.{0, u} SetExtIneqRel.bool2 where
  fiber i := Fin.cases X (fun _ ↦ Y) i
  transport {i j} h :=
    @Eq.rec (Fin 2) i (fun k _ ↦ StrExtFunRel (Fin.cases X (fun _ ↦ Y) i)
      (Fin.cases X (fun _ ↦ Y) k))
      (StrExtFunRel.id (Fin.cases X (fun _ ↦ Y) i)) j ((BishopSet.ofEq_rel i j).mp h)
  transport_id' i _ x :=
    (StrExtFunRel.id_apply (Fin.cases X (fun _ ↦ Y) i) x).symm ▸ Setoid.refl x
  transport_comp' {i j k} hij hjk x := by
    have e₁ : (i : Fin 2) = j := (BishopSet.ofEq_rel i j).mp hij
    have e₂ : (j : Fin 2) = k := (BishopSet.ofEq_rel j k).mp hjk
    cases e₁; cases e₂
    have hid := StrExtFunRel.id_apply (Fin.cases X (fun _ ↦ Y) i)
    change (StrExtFunRel.id _) ((StrExtFunRel.id _) x) ≈ (StrExtFunRel.id _) x
    rw [hid x, hid x]

@[simp]
lemma two_fiber_zero (X Y : SetExtIneqRel.{u}) : (two X Y).fiber (0 : Fin 2) = X := by rfl

@[simp]
lemma two_fiber_one (X Y : SetExtIneqRel.{u}) : (two X Y).fiber (1 : Fin 2) = Y := by rfl

@[simp]
lemma two_transport_zero (X Y : SetExtIneqRel.{u})
    (h : @HasEquiv.Equiv SetExtIneqRel.bool2 _ (0 : Fin 2) (0 : Fin 2)) :
    (two X Y).transport h = StrExtFunRel.id X := by rfl

@[simp]
lemma two_transport_one (X Y : SetExtIneqRel.{u})
    (h : @HasEquiv.Equiv SetExtIneqRel.bool2 _ (1 : Fin 2) (1 : Fin 2)) :
    (two X Y).transport h = StrExtFunRel.id Y := by rfl

/-! ### 2. Sigma-sets, the first projection, and `<`-preservation -/

section Sigma

variable {I : SetExtIneqRel.{u}}

/-- Equivalence relation on `(i : I) × F.fiber i`:
`(i, x) = (j, y) :\Leftrightarrow i =_I j \wedge \chi_{ij}(x) =_{\chi_0(j)} y`. -/
@[expose]
def sigmaSetoid (F : RelFamily.{u, v} I) : Setoid ((i : I) × F.fiber i) where
  r w w' := ∃ hij : w.1 ≈ w'.1, F.transport hij w.2 ≈ w'.2
  iseqv :=
    ⟨fun w ↦ ⟨Setoid.refl w.1, F.transport_id w.1 (Setoid.refl w.1) w.2⟩,
     fun ⟨hij, hx⟩ ↦ ⟨Setoid.symm hij,
       Setoid.trans ((F.transport (Setoid.symm hij)).map_rel (Setoid.symm hx))
         (F.transport_symm_left hij _)⟩,
     fun ⟨hij, hx⟩ ⟨hjk, hy⟩ ↦ ⟨Setoid.trans hij hjk,
       Setoid.trans (Setoid.symm (F.transport_comp hij hjk _))
         (Setoid.trans ((F.transport hjk).map_rel hx) hy)⟩⟩

/-- The Sigma-set (exterior union) `\sum_{i \in I} \mathcal{X}_i` in `\mathbf{SetExtIneqRel}`
of an `I`-indexed family `F`. -/
@[expose]
def sigma (F : RelFamily.{u, v} I) : SetExtIneqRel.{max u v} where
  toBishopSet := @BishopSet.of ((i : I) × F.fiber i) F.sigmaSetoid
  ne w w' := I.ne w.1 w'.1 ∨ ∃ hij : w.1 ≈ w'.1, (F.fiber w'.1).ne (F.transport hij w.2) w'.2
  irrefl' _ _ := fun ⟨hij, hx⟩ hne ↦
    hne.elim (I.toSetIneq.irrefl hij) fun ⟨_, hneF⟩ ↦ (F.fiber _).toSetIneq.irrefl hx hneF
  symm' w w' hne :=
    hne.elim (fun hneI ↦ Or.inl (I.toSetIneq.ne_symm hneI)) fun ⟨hij, hneF⟩ ↦
      Or.inr ⟨Setoid.symm hij,
        (F.fiber w.1).ne_congr (Setoid.refl _) (F.transport_symm_left hij w.2)
          (F.transport_ne (Setoid.symm hij) ((F.fiber w'.1).toSetIneq.ne_symm hneF))⟩
  ne_congr' w _ _ z' := fun ⟨hii', hx⟩ ⟨hjj', hy⟩ hne ↦
    hne.elim (fun hneI ↦ Or.inl (I.ne_congr hii' hjj' hneI)) fun ⟨hij, hneF⟩ ↦ by
      let hi'j' : _ ≈ z'.1 := Setoid.trans (Setoid.symm hii') (Setoid.trans hij hjj')
      refine Or.inr ⟨hi'j', (F.fiber z'.1).ne_congr ?_ hy (F.transport_ne hjj' hneF)⟩
      exact Setoid.trans (F.transport_comp hij hjj' w.2)
        (Setoid.trans (Setoid.symm (F.transport_comp hii' hi'j' w.2))
          ((F.transport hi'j').map_rel hx))
  lt w w' := I.lt w.1 w'.1 ∨ ∃ hij : w.1 ≈ w'.1, (F.fiber w'.1).lt (F.transport hij w.2) w'.2
  lt_congr' w _ _ z' := fun ⟨hii', hx⟩ ⟨hjj', hy⟩ hlt ↦
    hlt.elim (fun hltI ↦ Or.inl (I.lt_congr hii' hjj' hltI)) fun ⟨hij, hltF⟩ ↦ by
      let hi'j' : _ ≈ z'.1 := Setoid.trans (Setoid.symm hii') (Setoid.trans hij hjj')
      refine Or.inr ⟨hi'j', (F.fiber z'.1).lt_congr ?_ hy ((F.transport hjj').map_lt hltF)⟩
      exact Setoid.trans (F.transport_comp hij hjj' w.2)
        (Setoid.trans (Setoid.symm (F.transport_comp hii' hi'j' w.2))
          ((F.transport hi'j').map_rel hx))

@[simp]
lemma sigma_rel_iff (F : RelFamily.{u, v} I) (w w' : F.sigma) :
    w ≈ w' ↔ ∃ hij : w.1 ≈ w'.1, F.transport hij w.2 ≈ w'.2 := Iff.rfl

@[simp]
lemma sigma_ne (F : RelFamily.{u, v} I) (w w' : F.sigma) :
    F.sigma.ne w w' ↔
      I.ne w.1 w'.1 ∨ ∃ hij : w.1 ≈ w'.1, (F.fiber w'.1).ne (F.transport hij w.2) w'.2 :=
  Iff.rfl

@[simp]
lemma sigma_lt (F : RelFamily.{u, v} I) (w w' : F.sigma) :
    F.sigma.lt w w' ↔
      I.lt w.1 w'.1 ∨ ∃ hij : w.1 ≈ w'.1, (F.fiber w'.1).lt (F.transport hij w.2) w'.2 :=
  Iff.rfl

/-- First projection `\mathrm{pr}_1^{\mathcal{X}} : \sum_{i \in I} \chi_0(i) \to I` in
`\mathbf{StrExtFun}`. -/
def pr₁ (F : RelFamily.{u, v} I) : StrExtFun F.sigma.toSetIneq I.toSetIneq where
  toBishopFun := ⟨Sigma.fst, fun _ _ ⟨hij, _⟩ ↦ hij⟩
  strongExt' _ _ hne := Or.inl hne

@[simp]
lemma pr₁_apply (F : RelFamily.{u, v} I) (w : F.sigma) : F.pr₁ w = w.1 := by rfl

/-- Exact characterization of when `\mathrm{pr}_1^{\mathcal{X}}` preserves the strict relation:
`w < w' \Rightarrow \mathrm{pr}_1(w) <_I \mathrm{pr}_1(w')` holds if and only if every strict
inequality `x <_{\chi_0(i)} y` in a fiber forces `i <_I i`. -/
theorem pr₁_preservesLt_iff (F : RelFamily.{u, v} I) :
    (∀ w w' : F.sigma, F.sigma.lt w w' → I.lt (F.pr₁ w) (F.pr₁ w')) ↔
      ∀ (i : I) (x y : F.fiber i), (F.fiber i).lt x y → I.lt i i := by
  constructor
  · intro h i x y hxy
    have hlt : F.sigma.lt ⟨i, x⟩ ⟨i, y⟩ :=
      Or.inr ⟨Setoid.refl i,
        (F.fiber i).lt_congr (Setoid.symm (F.transport_id i (Setoid.refl i) x))
          (Setoid.refl y) hxy⟩
    exact h ⟨i, x⟩ ⟨i, y⟩ hlt
  · intro h w w' hlt
    rw [pr₁_apply, pr₁_apply]
    rcases w with ⟨i, x⟩
    rcases w' with ⟨j, y⟩
    rcases hlt with hltI | ⟨hij, hltF⟩
    · exact hltI
    · exact I.lt_congr (Setoid.symm hij) (Setoid.refl j) (h j (F.transport hij x) y hltF)

/-- Minimal-logic refutation of `<`-preservation for `\mathrm{pr}_1^{\mathcal{X}}` when
`I ∈ \exists\mathbf{WFSet}` and some fiber `F.fiber i` contains `x <_{\chi_0(i)} y`, proved
without *ex falso quodlibet*. -/
theorem negNat_pr₁_preservesLt_of_isExistsWF (F : RelFamily.{u, v} I)
    (hI : I.IsExistsWF) (i : I) (x y : F.fiber i) (hxy : (F.fiber i).lt x y) :
    negNat (∀ w w' : F.sigma, F.sigma.lt w w' → I.lt (F.pr₁ w) (F.pr₁ w')) := by
  rw [negNat_def]
  intro hpres
  have hirr := hI.negNat_lt_self i
  rw [negNat_def] at hirr
  exact hirr ((F.pr₁_preservesLt_iff.mp hpres) i x y hxy)

/-- If `I ∈ \exists\mathbf{WFSet}` and some fiber has a strict inequality `x <_{\chi_0(i)} y`,
then `\mathrm{pr}_1^{\mathcal{X}}` admits no lift to
`\mathbf{StrExtFunRel}(F.\mathrm{sigma}, I)`. -/
theorem not_exists_strExtFunRel_pr₁_of_isExistsWF (F : RelFamily.{u, v} I)
    (hI : I.IsExistsWF) (hF : ∃ (i : I) (x y : F.fiber i), (F.fiber i).lt x y) :
    ¬ ∃ g : StrExtFunRel F.sigma I, ∀ w : F.sigma, g w = F.pr₁ w := by
  rcases hF with ⟨i, x, y, hxy⟩
  rintro ⟨g, hg⟩
  refine (not_iff_negNat _).mpr (F.negNat_pr₁_preservesLt_of_isExistsWF hI i x y hxy) ?_
  intro w w' hlt
  rw [← hg w, ← hg w']
  exact g.map_lt hlt

/-- Concrete instance: on the constant `\mathcal{N}`-family with fiber `\mathcal{N}`, the first
projection `\mathrm{pr}_1` does not preserve `<`. -/
theorem const_nat_nat_pr₁_not_preservesLt :
    ¬ (∀ w w' : (const SetExtIneqRel.nat SetExtIneqRel.nat).sigma,
      (const SetExtIneqRel.nat SetExtIneqRel.nat).sigma.lt w w' →
        SetExtIneqRel.nat.lt
          ((const SetExtIneqRel.nat SetExtIneqRel.nat).pr₁ w)
          ((const SetExtIneqRel.nat SetExtIneqRel.nat).pr₁ w')) :=
  (not_iff_negNat _).mpr
    ((const SetExtIneqRel.nat SetExtIneqRel.nat).negNat_pr₁_preservesLt_of_isExistsWF
      SetExtIneqRel.nat_isExistsWF (0 : ℕ) (0 : ℕ) (1 : ℕ)
      ((SetExtIneqRel.nat_lt 0 1).mpr (by decide)))

end Sigma

/-! ### 3. Preservation of strongness, dichotomy, and `\exists`-well-foundedness -/

section WellFoundedness

variable {I : SetExtIneqRel.{u}}

/-- If `I` and every fiber `F.fiber i` are strong, then `F.sigma` is strong. -/
theorem sigma_isStrong (F : RelFamily.{u, v} I) (hI : I.IsStrong)
    (hF : ∀ i : I, (F.fiber i).IsStrong) : F.sigma.IsStrong := by
  rw [SetExtIneqRel.isStrong_iff] at hI ⊢
  intro w w' hlt
  rcases hlt with hltI | ⟨hij, hltF⟩
  · exact Or.inl (hI hltI)
  · exact Or.inr ⟨hij, (SetExtIneqRel.isStrong_iff _).mp (hF w'.1) hltF⟩

/-- If `I` and every fiber `F.fiber i` are dichotomous, then `F.sigma` is dichotomous. -/
theorem sigma_isDichotomous (F : RelFamily.{u, v} I) (hI : I.IsDichotomous)
    (hF : ∀ i : I, (F.fiber i).IsDichotomous) : F.sigma.IsDichotomous := by
  rw [SetExtIneqRel.isDichotomous_iff] at hI ⊢
  intro ⟨i, x⟩ ⟨j, y⟩ hne
  rcases hne with hneI | ⟨hij, hneF⟩
  · exact (hI hneI).elim (fun hlt ↦ Or.inl (Or.inl hlt)) (fun hgt ↦ Or.inr (Or.inl hgt))
  · rcases (SetExtIneqRel.isDichotomous_iff _).mp (hF j) hneF with hltF | hgtF
    · exact Or.inl (Or.inr ⟨hij, hltF⟩)
    · refine Or.inr (Or.inr ⟨Setoid.symm hij, ?_⟩)
      exact (F.fiber i).lt_congr (Setoid.refl _) (F.transport_symm_left hij x)
        ((F.transport (Setoid.symm hij)).map_lt hgtF)

private lemma sigma_fiber_step (F : RelFamily.{u, v} I) (hF : ∀ i : I, (F.fiber i).IsExistsWF)
    {Q P : F.sigma → Prop} (hQ : IsExtPred Q) (hP : IsExtPred P)
    (hstep : CoindStep F.sigma Q P) (i₀ : I) (hx₀ : ∃ x : F.fiber i₀, Q ⟨i₀, x⟩) :
    (∃ x : F.fiber i₀, P ⟨i₀, x⟩) ∨ ∃ i : I, I.lt i i₀ ∧ ∃ x' : F.fiber i, Q ⟨i, x'⟩ := by
  let Q₀ : F.fiber i₀ → Prop := fun x ↦ Q ⟨i₀, x⟩
  let P₀ : F.fiber i₀ → Prop :=
    fun x ↦ P ⟨i₀, x⟩ ∨ ∃ i : I, I.lt i i₀ ∧ ∃ x' : F.fiber i, Q ⟨i, x'⟩
  have hQ₀ : IsExtPred Q₀ := by
    rw [isExtPred_iff]
    intro x y hxy hqx
    have hrel : @HasEquiv.Equiv F.sigma.toBishopSet _ ⟨i₀, x⟩ ⟨i₀, y⟩ :=
      ⟨Setoid.refl i₀, Setoid.trans (F.transport_id i₀ (Setoid.refl i₀) x) hxy⟩
    exact (hQ.iff_of_rel hrel).mp hqx
  have hP₀ : IsExtPred P₀ := by
    rw [isExtPred_iff]
    intro x y hxy hpx
    have hrel : @HasEquiv.Equiv F.sigma.toBishopSet _ ⟨i₀, x⟩ ⟨i₀, y⟩ :=
      ⟨Setoid.refl i₀, Setoid.trans (F.transport_id i₀ (Setoid.refl i₀) x) hxy⟩
    exact hpx.elim (fun hp ↦ Or.inl ((hP.iff_of_rel hrel).mp hp)) Or.inr
  have hstep₀ : CoindStep (F.fiber i₀) Q₀ P₀ := by
    rw [coindStep_iff]
    intro x hqx
    rcases (coindStep_iff F.sigma Q P).mp hstep ⟨i₀, x⟩ hqx with hpx | ⟨⟨i, x'⟩, hlt, hqw'⟩
    · exact Or.inl (Or.inl hpx)
    · rcases hlt with hltI | ⟨hii₀, hltF⟩
      · exact Or.inl (Or.inr ⟨i, hltI, x', hqw'⟩)
      · have hrel : @HasEquiv.Equiv F.sigma.toBishopSet _ ⟨i, x'⟩ ⟨i₀, F.transport hii₀ x'⟩ :=
          ⟨hii₀, Setoid.refl (F.transport hii₀ x')⟩
        exact Or.inr ⟨F.transport hii₀ x', hltF, (hQ.iff_of_rel hrel).mp hqw'⟩
  rcases (SetExtIneqRel.isExistsWF_iff (F.fiber i₀)).mp (hF i₀) hQ₀ hP₀ hstep₀ hx₀ with
    ⟨x, hpx | hex⟩
  · exact Or.inl ⟨x, hpx⟩
  · exact Or.inr hex

/-- If `I` and every fiber `F.fiber i` are existentially well-founded, then `F.sigma` is
existentially well-founded. -/
theorem sigma_isExistsWF (F : RelFamily.{u, v} I) (hI : I.IsExistsWF)
    (hF : ∀ i : I, (F.fiber i).IsExistsWF) : F.sigma.IsExistsWF := by
  rw [SetExtIneqRel.isExistsWF_iff]
  intro Q P hQ hP hstep ⟨⟨i₀, x₀⟩, hq₀⟩
  rcases F.sigma_fiber_step hF hQ hP hstep i₀ ⟨x₀, hq₀⟩ with ⟨x, hpx⟩ | ⟨i₁, _, hx₁⟩
  · exact ⟨⟨i₀, x⟩, hpx⟩
  · let QI : I → Prop := fun i ↦ ∃ x : F.fiber i, Q ⟨i, x⟩
    let PI : I → Prop := fun i ↦ ∃ x : F.fiber i, P ⟨i, x⟩
    have hQI : IsExtPred QI := by
      rw [isExtPred_iff]
      intro i j hij ⟨x, hqx⟩
      have hrel : @HasEquiv.Equiv F.sigma.toBishopSet _ ⟨i, x⟩ ⟨j, F.transport hij x⟩ :=
        ⟨hij, Setoid.refl (F.transport hij x)⟩
      exact ⟨F.transport hij x, (hQ.iff_of_rel hrel).mp hqx⟩
    have hPI : IsExtPred PI := by
      rw [isExtPred_iff]
      intro i j hij ⟨x, hpx⟩
      have hrel : @HasEquiv.Equiv F.sigma.toBishopSet _ ⟨i, x⟩ ⟨j, F.transport hij x⟩ :=
        ⟨hij, Setoid.refl (F.transport hij x)⟩
      exact ⟨F.transport hij x, (hP.iff_of_rel hrel).mp hpx⟩
    have hstepI : CoindStep I QI PI := by
      rw [coindStep_iff]
      exact fun i hqi ↦ F.sigma_fiber_step hF hQ hP hstep i hqi
    rcases (SetExtIneqRel.isExistsWF_iff I).mp hI hQI hPI hstepI ⟨i₁, hx₁⟩ with ⟨i, x, hpx⟩
    exact ⟨⟨i, x⟩, hpx⟩

end WellFoundedness

end RelFamily

namespace ExistsWFSet

/-- Sigma-set `\sum_{i \in I} \mathcal{X}_i` in `\exists\mathbf{WFSet}` of a family of
`\exists`-well-founded sets indexed by `I ∈ \exists\mathbf{WFSet}`. -/
@[expose]
def sigma {I : ExistsWFSet.{u}} (F : RelFamily.{u, v} I.toSetExtIneqRel)
    (hF : ∀ i : I, (F.fiber i).IsExistsWF) : ExistsWFSet.{max u v} :=
  ⟨F.sigma, F.sigma_isExistsWF I.isExistsWF hF⟩

@[simp]
lemma toSetExtIneqRel_sigma {I : ExistsWFSet.{u}} (F : RelFamily.{u, v} I.toSetExtIneqRel)
    (hF : ∀ i : I, (F.fiber i).IsExistsWF) :
    (ExistsWFSet.sigma F hF).toSetExtIneqRel = F.sigma := by rfl

end ExistsWFSet

/-! ### 4. Counterexample for unconditional `<`-non-preservation of `pr₁` -/

/-- The inhabited singleton subset `\{0\} \subseteq \mathcal{N}` in `\mathbf{SetExtIneqRel}`. -/
@[expose]
def unitNat : SetExtIneqRel.{0} := SetExtIneqRel.nat.subset {(0 : ℕ)}

/-- Canonical inhabitant `0` of `unitNat`. -/
def unitNatZero : unitNat := ⟨(0 : ℕ), rfl⟩

/-- `unitNat` is existentially well-founded. -/
theorem unitNat_isExistsWF : unitNat.IsExistsWF :=
  SetExtIneqRel.nat_isExistsWF.subset {(0 : ℕ)}

/-- `unitNat` is strong. -/
theorem unitNat_isStrong : unitNat.IsStrong :=
  SetExtIneqRel.nat_isStrong.subset {(0 : ℕ)}

/-- `unitNat` is dichotomous. -/
theorem unitNat_isDichotomous : unitNat.IsDichotomous := by
  rw [SetExtIneqRel.isDichotomous_iff]
  intro a b hne
  exact (SetExtIneqRel.isDichotomous_iff _).mp SetExtIneqRel.nat_isDichotomous hne

/-- `unitNat` has discrete inequality. -/
theorem unitNat_isDiscrete : unitNat.toSetIneq.IsDiscrete := by
  rw [SetIneq.isDiscrete_iff]
  intro a b
  exact (SetIneq.isDiscrete_iff _).mp SetExtIneq.nat_isDiscrete a.1 b.1

private lemma unitNat_not_lt (a b : unitNat) : ¬ unitNat.lt a b := by
  intro hlt
  let m : ℕ := a.1
  let n : ℕ := b.1
  have ha : m = 0 := a.2
  have hb : n = 0 := b.2
  have hlt' : m < n := (SetExtIneqRel.nat_lt m n).mp hlt
  rw [ha, hb] at hlt'
  exact Nat.lt_irrefl 0 hlt'

/-- On the constant `\mathcal{N}`-family with inhabited singleton fiber `unitNat`, the first
projection `\mathrm{pr}_1` preserves `<` and lifts to `\mathbf{StrExtFunRel}`. -/
def constUnitNatPr₁ :
    StrExtFunRel (RelFamily.const SetExtIneqRel.nat unitNat).sigma SetExtIneqRel.nat where
  toStrExtFun := (RelFamily.const SetExtIneqRel.nat unitNat).pr₁
  map_lt' w w' hlt := by
    rcases hlt with hltI | ⟨hij, hltF⟩
    · exact hltI
    · exact False.elim (unitNat_not_lt _ _ hltF)

@[simp]
lemma constUnitNatPr₁_toStrExtFun :
    constUnitNatPr₁.toStrExtFun =
      (RelFamily.const SetExtIneqRel.nat unitNat).pr₁ := by rfl

@[simp]
lemma constUnitNatPr₁_apply
    (w : (RelFamily.const SetExtIneqRel.nat unitNat).sigma) :
    constUnitNatPr₁ w = w.1 := by rfl

/-- The natural numbers equipped with the reflexive relation `\le` as an object of
`\mathbf{SetExtIneqRel}`. -/
@[expose]
def leNat : SetExtIneqRel.{0} where
  toSetExtIneq := SetExtIneq.nat
  lt (x y : ℕ) := x ≤ y
  lt_congr' _ _ _ _ hx hy hle :=
    (BishopSet.ofEq_rel _ _).mp hx ▸ (BishopSet.ofEq_rel _ _).mp hy ▸ hle

@[simp]
lemma leNat_lt (x y : ℕ) : leNat.lt x y ↔ x ≤ y := Iff.rfl

/-- Over `leNat := (ℕ, =, ≠, ≤)` with nontrivial fiber `\mathcal{N}`, the first projection
`\mathrm{pr}_1` preserves the relation and lifts to `\mathbf{StrExtFunRel}`. -/
def constLeNatNatPr₁ :
    StrExtFunRel (RelFamily.const leNat SetExtIneqRel.nat).sigma leNat where
  toStrExtFun := (RelFamily.const leNat SetExtIneqRel.nat).pr₁
  map_lt' w w' hlt :=
    ((RelFamily.const leNat SetExtIneqRel.nat).pr₁_preservesLt_iff.mpr
      fun (i : ℕ) _ _ _ ↦ (leNat_lt i i).mpr (Nat.le_refl i)) w w' hlt

@[simp]
lemma constLeNatNatPr₁_apply
    (w : (RelFamily.const leNat SetExtIneqRel.nat).sigma) :
    constLeNatNatPr₁ w = w.1 := by rfl

/-! ### 5. Identification of the `2`-indexed Sigma-set with the ordinal sum `X + Y` -/

namespace RelFamily

private def twoSigmaToSumRaw (X Y : SetExtIneqRel.{u}) :
    (RelFamily.two X Y).sigma → X.sum Y := fun w ↦
  Fin.cases (motive := fun i : Fin 2 ↦ (RelFamily.two X Y).fiber i → X.sum Y)
    (fun x : X ↦ (Sum.inl x : X ⊕ Y)) (fun _ (y : Y) ↦ (Sum.inr y : X ⊕ Y)) w.1 w.2

private def sumToTwoSigmaRaw (X Y : SetExtIneqRel.{u}) :
    X.sum Y → (RelFamily.two X Y).sigma
  | Sum.inl x => (⟨(0 : Fin 2), x⟩ : (i : SetExtIneqRel.bool2) × (RelFamily.two X Y).fiber i)
  | Sum.inr y => (⟨(1 : Fin 2), y⟩ : (i : SetExtIneqRel.bool2) × (RelFamily.two X Y).fiber i)

private lemma two_sigma_ind {X Y : SetExtIneqRel.{u}}
    {P : (RelFamily.two X Y).sigma → Prop}
    (h0 : ∀ x : X, P (⟨(0 : Fin 2), x⟩ : (i : SetExtIneqRel.bool2) × (two X Y).fiber i))
    (h1 : ∀ y : Y, P (⟨(1 : Fin 2), y⟩ : (i : SetExtIneqRel.bool2) × (two X Y).fiber i))
    (w : (RelFamily.two X Y).sigma) : P w := by
  rcases w with ⟨i, z⟩
  exact Fin.cases (motive := fun i : Fin 2 ↦ ∀ z : (two X Y).fiber i,
      P (⟨i, z⟩ : (k : SetExtIneqRel.bool2) × (two X Y).fiber k))
    h0 (fun j ↦ Fin.cases (motive := fun j : Fin 1 ↦ ∀ z : (two X Y).fiber j.succ,
      P (⟨j.succ, z⟩ : (k : SetExtIneqRel.bool2) × (two X Y).fiber k))
      h1 (fun k ↦ k.elim0) j) i z

private lemma two_zero_ne_one :
    @HasEquiv.Equiv SetExtIneqRel.bool2 _ (0 : Fin 2) (1 : Fin 2) → False :=
  fun h ↦ absurd (congrArg Fin.val ((BishopSet.ofEq_rel (0 : Fin 2) 1).mp h)) (by decide)

private lemma two_tr0 (X Y : SetExtIneqRel.{u})
    (h : @HasEquiv.Equiv SetExtIneqRel.bool2 _ (0 : Fin 2) (0 : Fin 2)) (x : X) :
    (two X Y).transport h x = x :=
  (congrFun (congrArg DFunLike.coe (two_transport_zero X Y h)) x).trans (StrExtFunRel.id_apply X x)

private lemma two_tr1 (X Y : SetExtIneqRel.{u})
    (h : @HasEquiv.Equiv SetExtIneqRel.bool2 _ (1 : Fin 2) (1 : Fin 2)) (y : Y) :
    (two X Y).transport h y = y :=
  (congrFun (congrArg DFunLike.coe (two_transport_one X Y h)) y).trans (StrExtFunRel.id_apply Y y)

/-- Forward `StrExtFunRel` map `\sum_{i \in \mathbb{2}} \mathcal{X}_i \to \mathcal{X} + \mathcal{Y}`
sending `(0, x)` to `Sum.inl x` and `(1, y)` to `Sum.inr y`. -/
def twoSigmaToSum (X Y : SetExtIneqRel.{u}) :
    StrExtFunRel (RelFamily.two X Y).sigma (X.sum Y) where
  toStrExtFun :=
    { toBishopFun :=
        { toFun := twoSigmaToSumRaw X Y
          map_rel' := two_sigma_ind
            (fun x ↦ two_sigma_ind (fun _ ⟨hij, hz⟩ ↦ two_tr0 X Y hij x ▸ hz)
              fun _ ⟨hij, _⟩ ↦ False.elim (two_zero_ne_one hij))
            (fun y ↦ two_sigma_ind (fun _ ⟨hij, _⟩ ↦ False.elim (two_zero_ne_one (Setoid.symm hij)))
              fun _ ⟨hij, hz⟩ ↦ two_tr1 X Y hij y ▸ hz) }
      strongExt' := two_sigma_ind
        (fun x ↦ two_sigma_ind
          (fun _ hne ↦ Or.inr ⟨rfl, (two_tr0 X Y rfl x).symm ▸ hne⟩)
          fun _ _ ↦ Or.inl ((SetExtIneq.bool2_ne 0 1).mpr (by decide)))
        (fun y ↦ two_sigma_ind
          (fun _ _ ↦ Or.inl ((SetExtIneq.bool2_ne 1 0).mpr (by decide)))
          fun _ hne ↦ Or.inr ⟨rfl, (two_tr1 X Y rfl y).symm ▸ hne⟩) }
  map_lt' := two_sigma_ind
    (fun x ↦ two_sigma_ind
      (fun _ hlt ↦ hlt.elim
        (fun h ↦ False.elim (Nat.lt_irrefl 0 ((SetExtIneqRel.bool2_lt 0 0).mp h)))
        fun ⟨hij, hltF⟩ ↦ two_tr0 X Y hij x ▸ hltF)
      fun _ _ ↦ trivial)
    (fun y ↦ two_sigma_ind
      (fun _ hlt ↦ hlt.elim
        (fun h ↦ False.elim (Nat.not_lt_zero 1 ((SetExtIneqRel.bool2_lt 1 0).mp h)))
        fun ⟨hij, _⟩ ↦ False.elim (two_zero_ne_one (Setoid.symm hij)))
      (fun _ hlt ↦ hlt.elim
        (fun h ↦ False.elim (Nat.lt_irrefl 1 ((SetExtIneqRel.bool2_lt 1 1).mp h)))
        fun ⟨hij, hltF⟩ ↦ two_tr1 X Y hij y ▸ hltF))

@[simp] lemma twoSigmaToSum_zero (X Y : SetExtIneqRel.{u}) (x : X) :
    twoSigmaToSum X Y (⟨(0 : Fin 2), x⟩ : (i : SetExtIneqRel.bool2) × (two X Y).fiber i) =
      (Sum.inl x : X ⊕ Y) := by rfl

@[simp] lemma twoSigmaToSum_one (X Y : SetExtIneqRel.{u}) (y : Y) :
    twoSigmaToSum X Y (⟨(1 : Fin 2), y⟩ : (i : SetExtIneqRel.bool2) × (two X Y).fiber i) =
      (Sum.inr y : X ⊕ Y) := by rfl

/-- Inverse `StrExtFunRel` map `\mathcal{X} + \mathcal{Y} \to \sum_{i \in \mathbb{2}} \mathcal{X}_i`
sending `Sum.inl x` to `(0, x)` and `Sum.inr y` to `(1, y)`. -/
def sumToTwoSigma (X Y : SetExtIneqRel.{u}) :
    StrExtFunRel (X.sum Y) (RelFamily.two X Y).sigma where
  toStrExtFun :=
    { toBishopFun :=
        { toFun := sumToTwoSigmaRaw X Y
          map_rel' := by
            rintro (x | y) (x' | y') h
            · exact ⟨rfl, (two_tr0 X Y rfl x).symm ▸ h⟩
            · exact False.elim h
            · exact False.elim h
            · exact ⟨rfl, (two_tr1 X Y rfl y).symm ▸ h⟩ }
      strongExt' := by
        rintro (x | y) (x' | y') hne
        · exact hne.elim (fun h ↦ False.elim (((SetExtIneq.bool2_ne 0 0).mp h) rfl))
            fun ⟨hij, hneF⟩ ↦ two_tr0 X Y hij x ▸ hneF
        · trivial
        · trivial
        · exact hne.elim (fun h ↦ False.elim (((SetExtIneq.bool2_ne 1 1).mp h) rfl))
            fun ⟨hij, hneF⟩ ↦ two_tr1 X Y hij y ▸ hneF }
  map_lt' := by
    rintro (x | y) (x' | y') hlt
    · exact Or.inr ⟨rfl, (two_tr0 X Y rfl x).symm ▸ hlt⟩
    · exact Or.inl ((SetExtIneqRel.bool2_lt 0 1).mpr (by decide))
    · exact False.elim hlt
    · exact Or.inr ⟨rfl, (two_tr1 X Y rfl y).symm ▸ hlt⟩

@[simp] lemma sumToTwoSigma_inl (X Y : SetExtIneqRel.{u}) (x : X) :
    sumToTwoSigma X Y (Sum.inl x : X ⊕ Y) =
      (⟨(0 : Fin 2), x⟩ : (i : SetExtIneqRel.bool2) × (two X Y).fiber i) := by rfl

@[simp] lemma sumToTwoSigma_inr (X Y : SetExtIneqRel.{u}) (y : Y) :
    sumToTwoSigma X Y (Sum.inr y : X ⊕ Y) =
      (⟨(1 : Fin 2), y⟩ : (i : SetExtIneqRel.bool2) × (two X Y).fiber i) := by rfl

private lemma sumToTwoSigma_comp_twoSigmaToSum (X Y : SetExtIneqRel.{u})
    (w : (RelFamily.two X Y).sigma) :
    (sumToTwoSigma X Y).comp (twoSigmaToSum X Y) w ≈ StrExtFunRel.id (RelFamily.two X Y).sigma w :=
  two_sigma_ind (P := fun z ↦
      (sumToTwoSigma X Y).comp (twoSigmaToSum X Y) z ≈ StrExtFunRel.id (two X Y).sigma z)
    (fun x ↦ by
      let z0 : (two X Y).sigma := ⟨(0 : Fin 2), x⟩
      have heq : (sumToTwoSigma X Y).comp (twoSigmaToSum X Y) z0 =
          StrExtFunRel.id (two X Y).sigma z0 :=
        ((StrExtFunRel.comp_apply _ _ z0).trans
          ((congrArg (sumToTwoSigma X Y) (twoSigmaToSum_zero X Y x)).trans
            (sumToTwoSigma_inl X Y x))).trans (StrExtFunRel.id_apply (two X Y).sigma z0).symm
      exact heq ▸ Setoid.refl (StrExtFunRel.id (two X Y).sigma z0))
    (fun y ↦ by
      let z1 : (two X Y).sigma := ⟨(1 : Fin 2), y⟩
      have heq : (sumToTwoSigma X Y).comp (twoSigmaToSum X Y) z1 =
          StrExtFunRel.id (two X Y).sigma z1 :=
        ((StrExtFunRel.comp_apply _ _ z1).trans
          ((congrArg (sumToTwoSigma X Y) (twoSigmaToSum_one X Y y)).trans
            (sumToTwoSigma_inr X Y y))).trans (StrExtFunRel.id_apply (two X Y).sigma z1).symm
      exact heq ▸ Setoid.refl (StrExtFunRel.id (two X Y).sigma z1))
    w

private lemma twoSigmaToSum_comp_sumToTwoSigma (X Y : SetExtIneqRel.{u}) (w : X.sum Y) :
    (twoSigmaToSum X Y).comp (sumToTwoSigma X Y) w ≈ StrExtFunRel.id (X.sum Y) w := by
  cases w with
  | inl x =>
    let z0 : X.sum Y := (Sum.inl x : X ⊕ Y)
    have heq : (twoSigmaToSum X Y).comp (sumToTwoSigma X Y) z0 = StrExtFunRel.id (X.sum Y) z0 :=
      ((StrExtFunRel.comp_apply _ _ z0).trans
        ((congrArg (twoSigmaToSum X Y) (sumToTwoSigma_inl X Y x)).trans
          (twoSigmaToSum_zero X Y x))).trans (StrExtFunRel.id_apply (X.sum Y) z0).symm
    exact heq ▸ Setoid.refl (StrExtFunRel.id (X.sum Y) z0)
  | inr y =>
    let z1 : X.sum Y := (Sum.inr y : X ⊕ Y)
    have heq : (twoSigmaToSum X Y).comp (sumToTwoSigma X Y) z1 = StrExtFunRel.id (X.sum Y) z1 :=
      ((StrExtFunRel.comp_apply _ _ z1).trans
        ((congrArg (twoSigmaToSum X Y) (sumToTwoSigma_inr X Y y)).trans
          (twoSigmaToSum_one X Y y))).trans (StrExtFunRel.id_apply (X.sum Y) z1).symm
    exact heq ▸ Setoid.refl (StrExtFunRel.id (X.sum Y) z1)

/-- Canonical isomorphism `\sum_{i \in \mathbb{2}} \mathcal{X}_i \cong \mathcal{X} + \mathcal{Y}`
in `(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})`. -/
def twoSigmaIsoSum (X Y : SetExtIneqRel.{u}) : (RelFamily.two X Y).sigma ≅ X.sum Y where
  hom := StrExtRelHom.ofFun (twoSigmaToSum X Y)
  inv := StrExtRelHom.ofFun (sumToTwoSigma X Y)
  hom_inv_id := (StrExtRelHom.comp_ofFun (twoSigmaToSum X Y) (sumToTwoSigma X Y)).trans
    ((StrExtRelHom.ofFun_eq_iff _ _).mpr (sumToTwoSigma_comp_twoSigmaToSum X Y))
  inv_hom_id := (StrExtRelHom.comp_ofFun (sumToTwoSigma X Y) (twoSigmaToSum X Y)).trans
    ((StrExtRelHom.ofFun_eq_iff _ _).mpr (twoSigmaToSum_comp_sumToTwoSigma X Y))

end RelFamily

/-- Specialization recovering existential well-foundedness of the ordinal sum `\mathcal{X} +
\mathcal{Y}` directly from the Sigma-set theorem over `\mathcal{B} = \mathbb{2}`. -/
theorem SetExtIneqRel.sum_isExistsWF_via_sigma {X Y : SetExtIneqRel.{u}}
    (hX : X.IsExistsWF) (hY : Y.IsExistsWF) : (X.sum Y).IsExistsWF := by
  have hfib : ∀ i : SetExtIneqRel.bool2, ((RelFamily.two X Y).fiber i).IsExistsWF :=
    Fin.cases hX fun j ↦ Fin.cases hY (fun k ↦ Fin.elim0 k) j
  exact ((RelFamily.two X Y).sigma_isExistsWF SetExtIneqRel.bool2_isExistsWF hfib).of_strExtFunRel
    (RelFamily.sumToTwoSigma X Y)

/-- Canonical isomorphism `\sum_{i \in \mathbb{2}} \mathcal{X}_i \cong \mathcal{X} + \mathcal{Y}`
in `(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})`. -/
def ExistsWFSet.twoSigmaIsoSum (X Y : ExistsWFSet.{u}) :
    ExistsWFSet.sigma (I := ExistsWFSet.bool2)
      (RelFamily.two X.toSetExtIneqRel Y.toSetExtIneqRel)
      (Fin.cases X.isExistsWF fun j ↦ Fin.cases Y.isExistsWF (fun k ↦ Fin.elim0 k) j) ≅
      X.sum Y where
  hom := ExistsWFSet.homOf (RelFamily.twoSigmaToSum X.toSetExtIneqRel Y.toSetExtIneqRel)
  inv := ExistsWFSet.homOf (RelFamily.sumToTwoSigma X.toSetExtIneqRel Y.toSetExtIneqRel)
  hom_inv_id := (ExistsWFSet.homOf_comp _ _).symm.trans
    (((ExistsWFSet.homOf_eq_iff _ _).mpr
      (RelFamily.sumToTwoSigma_comp_twoSigmaToSum X.toSetExtIneqRel Y.toSetExtIneqRel)).trans
      (ExistsWFSet.homOf_id _))
  inv_hom_id := (ExistsWFSet.homOf_comp _ _).symm.trans
    (((ExistsWFSet.homOf_eq_iff _ _).mpr
      (RelFamily.twoSigmaToSum_comp_sumToTwoSigma X.toSetExtIneqRel Y.toSetExtIneqRel)).trans
      (ExistsWFSet.homOf_id _))

end Papers.arxiv_2506_16433
