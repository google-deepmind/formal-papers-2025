module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18658.DecoratedForests
public import Papers.arxiv_2508_18658.OperatedHopf

import Mathlib.Tactic.Abel

/-!
# Moerdijk Cocycle Bialgebras on Decorated Planar Rooted Forests

This module formalizes in Lean with standard axioms the universal operated monoid and operated
algebra properties of decorated planar rooted forests and the deformed Moerdijk $\Omega$-cocycle
bialgebra $\mathcal{H}_{\mathrm{RT}}(X, \Omega) = (R\mathcal{F}(X, \Omega), m_{\mathrm{RT}}, 1,
\Delta_\mu, \varepsilon_{\mathrm{RT}})$, together with concrete coproduct expansions.

## Main declarations

- `Papers.«arxiv-2508.18658».instOperatedMonoidDecoratedForest`, `freeOperatedMonoidEquiv`,
  `instOperatedAlgebraMoerdijkBialg`, `freeOperatedAlgebraEquiv`: free $\Omega$-operated monoid and
  free $\Omega$-operated algebra universal equivalences on decorated planar rooted forests.
- `Papers.«arxiv-2508.18658».comulMoerdijkAlgHom`, `counitMoerdijkAlgHom`,
  `instCoalgebraMoerdijkBialg`, `instBialgebraMoerdijkBialg`,
  `instIsCocycleBialgebraMoerdijkBialg`, `instIsCocommMoerdijkBialg`: the deformed coproduct
  $\Delta_\mu$, counit $\varepsilon_{\mathrm{RT}}$, and cocommutative $\Omega$-cocycle bialgebra
  structure on `MoerdijkBialg R μ X Ω`.
- `Papers.«arxiv-2508.18658».comul_leafΩForest`, `comul_graftForest_leafXForest`,
  `comul_leafXForest_mul_graftForest_leafXForest`,
  `comul_graftForest_leafXForest_mul_leafΩForest`: concrete coproduct expansions matching
  Example 2.6.
- `Papers.«arxiv-2508.18658».not_isOmegaOperatedCoideal_range_graftOp`,
  `counterexample_range_op_not_omegaOperatedCoideal`: refutations of the literal Proposition 4.5
  `Ω`-operated coideal claim for individual operator ranges `P_ω(H)` when `|Ω| ≥ 2`.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 4.1, Lemma 4.2 (lines 1934–1945):
    `instOperatedMonoidDecoratedForest`, `freeOperatedMonoidEquiv`,
    `instOperatedAlgebraMoerdijkBialg`, `freeOperatedAlgebraEquiv`.
  - Section 2.3 (Example 2.6, Lemma 2.7, Lemma 2.8, Lemma 2.9, Theorem 2.10, Theorem 2.11,
    lines 858–1046): `comulMoerdijkAlgHom`, `comulMoerdijk_mul`,
    `comulMoerdijk_mem_span_basisForest_tmul`, `counitMoerdijkAlgHom`, `counitMoerdijk_mul`,
    `instCoalgebraMoerdijkBialg`, `instBialgebraMoerdijkBialg`,
    `instIsCocycleBialgebraMoerdijkBialg`, `instIsCocommMoerdijkBialg`, `comul_leafΩForest`,
    `comul_graftForest_leafXForest`, `comul_leafXForest_mul_graftForest_leafXForest`,
    `comul_graftForest_leafXForest_mul_leafΩForest`.
  - Section 4.2, Proposition 4.5 (lines 2014–2048):
    `not_isOmegaOperatedCoideal_range_graftOp`, `counterexample_range_op_not_omegaOperatedCoideal`.

## Formalization notes

- Proposition 4.5 (`arXiv:2508.18658v1`, lines 2014–2048) asserts that
  for each `ω ∈ Ω`, `P_ω(H)` is an operated coideal of any `Ω`-cocycle bialgebra `H`. On
  `MoerdijkBialg R μ X Ω` whenever `|Ω| ≥ 2` (`ω₁ ≠ ω₂`), `P_{ω₁}(P_{ω₂}(1)) ∉ P_{ω₂}(H)`
  (`not_isOmegaOperatedCoideal_range_graftOp`, `counterexample_range_op_not_omegaOperatedCoideal` on
  `MoerdijkBialg ℤ 0 PEmpty Bool`).
-/

public section
open scoped TensorProduct

namespace Papers.arxiv_2508_18658

/-! ### 1. Free Operated Monoid and Free Operated Algebra Universal Properties -/

section FreeOperated

/-- Canonical `Ω`-operated monoid structure on `DecoratedForest X Ω` given by `graftForest`. -/
instance instOperatedMonoidDecoratedForest (X Ω : Type*) :
    OperatedMonoid Ω (DecoratedForest X Ω) where
  op := graftForest

@[simp, grind =]
theorem operatedMonoid_op_forest {X Ω : Type*} (ω : Ω) (F : DecoratedForest X Ω) :
    OperatedMonoid.op ω F = graftForest ω F := rfl

/-- Universal property of `DecoratedForest X Ω` as the free `Ω`-operated monoid on `X`: bundled
`Ω`-operated monoid morphisms `DecoratedForest X Ω → M` correspond bijectively to functions
`X → M` via evaluation on `leafXForest`. -/
@[expose] def freeOperatedMonoidEquiv (X Ω M : Type*) [Monoid M] [OperatedMonoid Ω M] :
    OperatedMonoidHom Ω (DecoratedForest X Ω) M ≃ (X → M) where
  toFun φ x := φ (leafXForest x)
  invFun f :=
    { toMonoidHom := evalForestMonoid f OperatedMonoid.op
      map_op' ω F := by simp }
  left_inv φ := by
    ext F
    have huniq : φ.toMonoidHom = evalForestMonoid (fun x ↦ φ (leafXForest x)) OperatedMonoid.op :=
      evalForestMonoid_unique φ.toMonoidHom (fun _ ↦ rfl) (fun ω G ↦ φ.map_op ω G)
    exact (DFunLike.congr_fun huniq F).symm
  right_inv f := by
    funext x
    simp

@[simp, grind =]
theorem freeOperatedMonoidEquiv_apply {X Ω M : Type*} [Monoid M] [OperatedMonoid Ω M]
    (φ : OperatedMonoidHom Ω (DecoratedForest X Ω) M) (x : X) :
    freeOperatedMonoidEquiv X Ω M φ x = φ (leafXForest x) := rfl

@[simp, grind =]
theorem freeOperatedMonoidEquiv_symm_apply {X Ω M : Type*} [Monoid M] [OperatedMonoid Ω M]
    (f : X → M) (F : DecoratedForest X Ω) :
    (freeOperatedMonoidEquiv X Ω M).symm f F = evalForestMonoid f OperatedMonoid.op F := rfl

/-- Canonical `Ω`-operated `R`-algebra structure on `MoerdijkBialg R μ X Ω` given by the linear
grafting operators `graftOp R μ`. -/
noncomputable instance instOperatedAlgebraMoerdijkBialg (R : Type*) (μ : R)
    (X Ω : Type*) [CommSemiring R] : OperatedAlgebra R Ω (MoerdijkBialg R μ X Ω) where
  op := graftOp R μ

@[simp, grind =]
theorem operatedAlgebra_op_moerdijkBialg (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    (ω : Ω) :
    OperatedAlgebra.op (R := R) (A := MoerdijkBialg R μ X Ω) ω = graftOp R μ ω := rfl

/-- Universal property of `MoerdijkBialg R μ X Ω` as the free `Ω`-operated unital `R`-algebra on
`X`: bundled `Ω`-operated `R`-algebra morphisms `MoerdijkBialg R μ X Ω → A` correspond bijectively
to maps `X → A` via evaluation on `jX R μ`. -/
@[expose] noncomputable def freeOperatedAlgebraEquiv (R : Type*) (μ : R) (X Ω A : Type*)
    [CommSemiring R] [Semiring A] [Algebra R A] [OperatedAlgebra R Ω A] :
    OperatedAlgHom R Ω (MoerdijkBialg R μ X Ω) A ≃ (X → A) where
  toFun φ x := φ (jX R μ x)
  invFun f :=
    { toAlgHom := evalForestAlg R μ f (OperatedAlgebra.op (R := R))
      map_op' ω a := by simp }
  left_inv φ := by
    ext a
    have huniq :
        φ.toAlgHom = evalForestAlg R μ (fun x ↦ φ (jX R μ x)) (OperatedAlgebra.op (R := R)) :=
      evalForestAlg_unique φ.toAlgHom (fun _ ↦ rfl) (fun ω b ↦ φ.map_op ω b)
    exact (DFunLike.congr_fun huniq a).symm
  right_inv f := by
    funext x
    simp

@[simp, grind =]
theorem freeOperatedAlgebraEquiv_apply {R : Type*} {μ : R} {X Ω A : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [OperatedAlgebra R Ω A]
    (φ : OperatedAlgHom R Ω (MoerdijkBialg R μ X Ω) A) (x : X) :
    freeOperatedAlgebraEquiv R μ X Ω A φ x = φ (jX R μ x) := rfl

@[simp, grind =]
theorem freeOperatedAlgebraEquiv_symm_apply {R : Type*} {μ : R} {X Ω A : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [OperatedAlgebra R Ω A]
    (f : X → A) (a : MoerdijkBialg R μ X Ω) :
    (freeOperatedAlgebraEquiv R μ X Ω A).symm f a =
      evalForestAlg R μ f (OperatedAlgebra.op (R := R)) a := rfl

end FreeOperated

/-! ### 2. Deformed Moerdijk Coproduct, Counit, and Cocycle Bialgebra -/

section MoerdijkBialgebra

variable {X Ω : Type*}

/-- Deformed Moerdijk coproduct $\Delta_\mu : \mathcal{H}_{\mathrm{RT}}(X, \Omega) \to
\mathcal{H}_{\mathrm{RT}}(X, \Omega) \otimes_R \mathcal{H}_{\mathrm{RT}}(X, \Omega)$ defined as the
unique `R`-algebra morphism sending $\bullet_x \mapsto \bullet_x \otimes 1 + 1 \otimes \bullet_x +
\mu (\bullet_x \otimes \bullet_x)$ and intertwining $B_\omega^+$ with
$B_\omega^+ \otimes \mathrm{id} + \mathrm{id} \otimes B_\omega^+$. -/
@[expose] noncomputable def comulMoerdijkAlgHom (R : Type*) (μ : R) [CommSemiring R] :
    MoerdijkBialg R μ X Ω →ₐ[R] MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω :=
  evalForestAlg R μ
    (fun x ↦ jX R μ x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] jX R μ x + μ • (jX R μ x ⊗ₜ[R] jX R μ x))
    (fun ω ↦ symmetricTensorOp (graftOp R μ ω))

/-- Definitional unfolding of `comulMoerdijkAlgHom`. -/
theorem comulMoerdijkAlgHom_def (R : Type*) (μ : R) [CommSemiring R] :
    comulMoerdijkAlgHom R μ (X := X) (Ω := Ω) =
      evalForestAlg R μ
        (fun x ↦ jX R μ x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] jX R μ x + μ • (jX R μ x ⊗ₜ[R] jX R μ x))
        (fun ω ↦ symmetricTensorOp (graftOp R μ ω)) := rfl

@[simp, grind =]
theorem comulMoerdijkAlgHom_one (R : Type*) (μ : R) [CommSemiring R] :
    comulMoerdijkAlgHom R μ (1 : MoerdijkBialg R μ X Ω) = 1 := by
  have h : comulMoerdijkAlgHom R μ (1 : MoerdijkBialg R μ X Ω) = 1 := map_one _
  exact h

@[simp, grind =]
theorem comulMoerdijkAlgHom_jX (R : Type*) (μ : R) [CommSemiring R] (x : X) :
    comulMoerdijkAlgHom R μ (jX R μ (Ω := Ω) x) =
      jX R μ x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] jX R μ x + μ • (jX R μ x ⊗ₜ[R] jX R μ x) :=
  evalForestAlg_jX _ _ _ _ x

@[simp, grind =]
theorem comulMoerdijkAlgHom_graftOp (R : Type*) (μ : R) [CommSemiring R] (ω : Ω)
    (a : MoerdijkBialg R μ X Ω) :
    comulMoerdijkAlgHom R μ (graftOp R μ ω a) =
      symmetricTensorOp (graftOp R μ ω) (comulMoerdijkAlgHom R μ a) :=
  evalForestAlg_graftOp _ _ _ _ ω a

/-- Multiplicativity of the deformed Moerdijk coproduct $\Delta_\mu(a b) =
\Delta_\mu(a)\Delta_\mu(b)$. -/
theorem comulMoerdijk_mul (R : Type*) (μ : R) [CommSemiring R]
    (a b : MoerdijkBialg R μ X Ω) :
    comulMoerdijkAlgHom R μ (a * b) = comulMoerdijkAlgHom R μ a * comulMoerdijkAlgHom R μ b :=
  map_mul _ a b

/-- Closure of $\mathcal{H}_{\mathrm{RT}}(X, \Omega) \otimes_R \mathcal{H}_{\mathrm{RT}}(X, \Omega)$
under $\Delta_\mu$: every image $\Delta_\mu(a)$ lies in the `R`-linear span of pure tensors
$F_1 \otimes F_2$ of decorated planar rooted forests (`IsInternalOmegaTree` on all trees). -/
theorem comulMoerdijk_mem_span_basisForest_tmul (R : Type*) (μ : R) [CommSemiring R]
    (a : MoerdijkBialg R μ X Ω) :
    comulMoerdijkAlgHom R μ a ∈
      Submodule.span R
        { t : MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω |
          ∃ F₁ F₂ : DecoratedForest X Ω,
            (∀ T ∈ F₁.toList, IsInternalOmegaTree T.toOrderedTree) ∧
            (∀ T ∈ F₂.toList, IsInternalOmegaTree T.toOrderedTree) ∧
            t = basisForest R μ F₁ ⊗ₜ[R] basisForest R μ F₂ } := by
  let S := Submodule.span R
    { t : MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω |
      ∃ F₁ F₂ : DecoratedForest X Ω,
        (∀ T ∈ F₁.toList, IsInternalOmegaTree T.toOrderedTree) ∧
        (∀ T ∈ F₂.toList, IsInternalOmegaTree T.toOrderedTree) ∧
        t = basisForest R μ F₁ ⊗ₜ[R] basisForest R μ F₂ }
  have hpure (F₁ F₂ : DecoratedForest X Ω) :
      basisForest R μ F₁ ⊗ₜ[R] basisForest R μ F₂ ∈ S :=
    Submodule.subset_span ⟨F₁, F₂, fun T _ ↦ T.isInternalOmegaTree_toOrderedTree,
      fun T _ ↦ T.isInternalOmegaTree_toOrderedTree, rfl⟩
  have hmul : ∀ u v : MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω,
      u ∈ S → v ∈ S → u * v ∈ S := by
    intro u v hu hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact S.add_mem hx hy)
      (fun r x _ hx ↦ by rw [smul_mul_assoc]; exact S.smul_mem r hx) hu
    rintro _ ⟨F₁, F₂, _, _, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact S.add_mem hx hy)
      (fun r x _ hx ↦ by rw [mul_smul_comm]; exact S.smul_mem r hx) hv
    rintro _ ⟨G₁, G₂, _, _, rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← basisForest_mul, ← basisForest_mul]
    exact hpure (F₁ * G₁) (F₂ * G₂)
  have hsym (ω : Ω) {u : MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω} (hu : u ∈ S) :
      symmetricTensorOp (graftOp R μ ω) u ∈ S := by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact S.add_mem hx hy)
      (fun r x _ hx ↦ by rw [map_smul]; exact S.smul_mem r hx) hu
    rintro _ ⟨F₁, F₂, _, _, rfl⟩
    rw [symmetricTensorOp_tmul, graftOp_basisForest, graftOp_basisForest]
    exact S.add_mem (hpure (graftForest ω F₁) F₂) (hpure F₁ (graftForest ω F₂))
  let A : Subalgebra R (MoerdijkBialg R μ X Ω) :=
    { carrier := { x | comulMoerdijkAlgHom R μ x ∈ S }
      mul_mem' {x y} hx hy := by
        change comulMoerdijkAlgHom R μ (x * y) ∈ S
        rw [map_mul]
        exact hmul _ _ hx hy
      one_mem' := by
        change comulMoerdijkAlgHom R μ 1 ∈ S
        rw [map_one, Algebra.TensorProduct.one_def, ← basisForest_one R μ]
        exact hpure 1 1
      add_mem' {x y} hx hy := by
        change comulMoerdijkAlgHom R μ (x + y) ∈ S
        rw [map_add]
        exact S.add_mem hx hy
      zero_mem' := by
        change comulMoerdijkAlgHom R μ 0 ∈ S
        rw [map_zero]
        exact S.zero_mem
      algebraMap_mem' r := by
        change comulMoerdijkAlgHom R μ (algebraMap R _ r) ∈ S
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
          ← basisForest_one R μ]
        exact S.smul_mem r (hpure 1 1) }
  have htop : A = ⊤ := MoerdijkBialg.induction_on_operated A
    (fun x ↦ by
      change comulMoerdijkAlgHom R μ (jX R μ x) ∈ S
      rw [comulMoerdijkAlgHom_jX, jX_def, ← basisForest_one R μ]
      exact S.add_mem (S.add_mem (hpure _ 1) (hpure 1 _)) (S.smul_mem μ (hpure _ _)))
    (fun ω b hb ↦ by
      change comulMoerdijkAlgHom R μ (graftOp R μ ω b) ∈ S
      rw [comulMoerdijkAlgHom_graftOp]
      exact hsym ω hb)
  have hmem : a ∈ A := by
    rw [htop]
    trivial
  exact hmem

/-- Counit $\varepsilon_{\mathrm{RT}} : \mathcal{H}_{\mathrm{RT}}(X, \Omega) \to R$ sending the
empty forest $1$ to $1_R$ and every nonempty decorated forest to $0$. -/
@[expose] noncomputable def counitMoerdijkAlgHom (R : Type*) (μ : R) [CommSemiring R] :
    MoerdijkBialg R μ X Ω →ₐ[R] R :=
  evalForestAlg R μ (fun _ ↦ 0) (fun _ ↦ 0)

/-- Definitional unfolding of `counitMoerdijkAlgHom`. -/
theorem counitMoerdijkAlgHom_def (R : Type*) (μ : R) [CommSemiring R] :
    counitMoerdijkAlgHom R μ (X := X) (Ω := Ω) = evalForestAlg R μ (fun _ ↦ 0) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem counitMoerdijkAlgHom_one (R : Type*) (μ : R) [CommSemiring R] :
    counitMoerdijkAlgHom R μ (1 : MoerdijkBialg R μ X Ω) = 1 := by
  have h : counitMoerdijkAlgHom R μ (1 : MoerdijkBialg R μ X Ω) = 1 := map_one _
  exact h

@[simp, grind =]
theorem counitMoerdijkAlgHom_jX (R : Type*) (μ : R) [CommSemiring R] (x : X) :
    counitMoerdijkAlgHom R μ (jX R μ (Ω := Ω) x) = 0 :=
  evalForestAlg_jX _ _ _ _ x

@[simp, grind =]
theorem counitMoerdijkAlgHom_graftOp (R : Type*) (μ : R) [CommSemiring R] (ω : Ω)
    (a : MoerdijkBialg R μ X Ω) :
    counitMoerdijkAlgHom R μ (graftOp R μ ω a) = 0 :=
  evalForestAlg_graftOp _ _ _ _ ω a

/-- The counit `counitMoerdijkAlgHom R μ` vanishes on every nonempty decorated forest `F ≠ 1`. -/
theorem counitMoerdijkAlgHom_basisForest_of_ne_one (R : Type*) (μ : R) [CommSemiring R]
    {F : DecoratedForest X Ω} (hF : F ≠ 1) :
    counitMoerdijkAlgHom R μ (basisForest R μ F) = 0 := by
  rcases F with ⟨ts⟩
  cases ts with
  | nil => exact absurd rfl hF
  | cons T ts =>
    rw [DecoratedForest.mk_cons, basisForest_mul, map_mul]
    cases T with
    | leafX x =>
      change counitMoerdijkAlgHom R μ (jX R μ x) * _ = 0
      rw [counitMoerdijkAlgHom_jX, zero_mul]
    | nodeΩ ω cs =>
      have hg : DecoratedForest.ofTree (.nodeΩ ω cs) = graftForest ω ⟨cs⟩ := rfl
      rw [hg, ← graftOp_basisForest, counitMoerdijkAlgHom_graftOp, zero_mul]

/-- As an `R`-linear functional, `counitMoerdijkAlgHom R μ` extracts the empty-forest coordinate
`coeffForest R μ 1`. -/
theorem counitMoerdijkAlgHom_toLinearMap_eq_coeffForest_one (R : Type*) (μ : R) [CommSemiring R] :
    (counitMoerdijkAlgHom R μ (X := X) (Ω := Ω)).toLinearMap = coeffForest R μ 1 := by
  refine MoerdijkBialg.linearMap_ext fun F ↦ ?_
  by_cases hF : F = 1
  · subst hF
    rw [AlgHom.toLinearMap_apply, basisForest_one, counitMoerdijkAlgHom_one, ← basisForest_one,
      coeffForest_basisForest_self]
  · rw [AlgHom.toLinearMap_apply, counitMoerdijkAlgHom_basisForest_of_ne_one R μ hF,
      coeffForest_basisForest_of_ne' R μ hF]

@[simp, grind =]
theorem counitMoerdijkAlgHom_basisForest (R : Type*) (μ : R) [CommSemiring R]
    [DecidableEq X] [DecidableEq Ω] (F : DecoratedForest X Ω) :
    counitMoerdijkAlgHom R μ (basisForest R μ F) = if F = 1 then 1 else 0 := by
  split_ifs with hF
  · subst hF
    simp
  · exact counitMoerdijkAlgHom_basisForest_of_ne_one R μ hF

/-- Multiplicativity of the counit $\varepsilon_{\mathrm{RT}}(a b) =
\varepsilon_{\mathrm{RT}}(a)\varepsilon_{\mathrm{RT}}(b)$. -/
theorem counitMoerdijk_mul (R : Type*) (μ : R) [CommSemiring R]
    (a b : MoerdijkBialg R μ X Ω) :
    counitMoerdijkAlgHom R μ (a * b) = counitMoerdijkAlgHom R μ a * counitMoerdijkAlgHom R μ b :=
  map_mul _ a b

private lemma comulMoerdijk_coassoc (R : Type*) (μ : R) [CommSemiring R] :
    (Algebra.TensorProduct.assoc R R R
        (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulMoerdijkAlgHom R μ)
        (AlgHom.id R (MoerdijkBialg R μ X Ω))).comp (comulMoerdijkAlgHom R μ)) =
      (Algebra.TensorProduct.map (AlgHom.id R (MoerdijkBialg R μ X Ω))
        (comulMoerdijkAlgHom R μ)).comp (comulMoerdijkAlgHom R μ) := by
  let A := MoerdijkBialg R μ X Ω
  let Δ := comulMoerdijkAlgHom R μ (X := X) (Ω := Ω)
  let lhs := (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
    ((Algebra.TensorProduct.map Δ (.id R A)).comp Δ)
  let rhs := (Algebra.TensorProduct.map (.id R A) Δ).comp Δ
  let T3 (B : A →ₗ[R] A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
    TensorProduct.map B LinearMap.id + TensorProduct.map LinearMap.id (symmetricTensorOp B)
  have hlhs_sym (B : A →ₗ[R] A) (hB : ∀ z, Δ (B z) = symmetricTensorOp B (Δ z)) (t : A ⊗[R] A) :
      (Algebra.TensorProduct.assoc R R R A A A).toAlgHom
          ((Algebra.TensorProduct.map Δ (.id R A)) (symmetricTensorOp B t)) =
        T3 B ((Algebra.TensorProduct.assoc R R R A A A).toAlgHom
          ((Algebra.TensorProduct.map Δ (.id R A)) t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [symmetricTensorOp_tmul, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hB u, T3, LinearMap.add_apply]
      have h1 : ∀ w : A ⊗[R] A,
          (Algebra.TensorProduct.assoc R R R A A A).toAlgHom (symmetricTensorOp B w ⊗ₜ[R] v) =
            TensorProduct.map B LinearMap.id
                ((Algebra.TensorProduct.assoc R R R A A A).toAlgHom (w ⊗ₜ[R] v)) +
              TensorProduct.map LinearMap.id (TensorProduct.map B LinearMap.id)
                ((Algebra.TensorProduct.assoc R R R A A A).toAlgHom (w ⊗ₜ[R] v)) := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul p q => simp [TensorProduct.add_tmul]
        | add z₁ z₂ hz₁ hz₂ =>
          rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add,
            map_add, hz₁, hz₂, add_add_add_comm]
      have h2 : ∀ w : A ⊗[R] A,
          (Algebra.TensorProduct.assoc R R R A A A).toAlgHom (w ⊗ₜ[R] B v) =
            TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id B)
              ((Algebra.TensorProduct.assoc R R R A A A).toAlgHom (w ⊗ₜ[R] v)) := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul p q => simp
        | add z₁ z₂ hz₁ hz₂ => rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add,
            map_add, map_add, hz₁, hz₂]
      rw [h1 (Δ u), h2 (Δ u), symmetricTensorOp_def, TensorProduct.map_add_right,
        LinearMap.add_apply, add_assoc]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, map_add, map_add, hz₁, hz₂]
  have hrhs_sym (B : A →ₗ[R] A) (hB : ∀ z, Δ (B z) = symmetricTensorOp B (Δ z)) (t : A ⊗[R] A) :
      (Algebra.TensorProduct.map (.id R A) Δ) (symmetricTensorOp B t) =
        T3 B ((Algebra.TensorProduct.map (.id R A) Δ) t) := by
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp [symmetricTensorOp_tmul, Algebra.TensorProduct.map_tmul, hB v, T3]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  refine AlgHom.equalizer_eq_top.mp (MoerdijkBialg.induction_on_operated _ (fun x ↦ ?_)
    (fun ω a ha ↦ ?_))
  · change Algebra.TensorProduct.assoc R R R A A A
        ((Algebra.TensorProduct.map Δ (.id R A)) (Δ (jX R μ x))) =
      (Algebra.TensorProduct.map (.id R A) Δ) (Δ (jX R μ x))
    dsimp only [Δ]
    rw [comulMoerdijkAlgHom_jX]
    simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
      Algebra.TensorProduct.one_def, comulMoerdijkAlgHom_jX, TensorProduct.add_tmul,
      TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      Algebra.TensorProduct.assoc_tmul, smul_add]
    abel
  · have ha' : lhs a = rhs a := ha
    change lhs (graftOp R μ ω a) = rhs (graftOp R μ ω a)
    simp only [lhs, rhs, AlgHom.comp_apply]
    rw [show Δ (graftOp R μ ω a) = symmetricTensorOp (graftOp R μ ω) (Δ a) from
        comulMoerdijkAlgHom_graftOp R μ ω a,
      hlhs_sym (graftOp R μ ω) (comulMoerdijkAlgHom_graftOp R μ ω),
      hrhs_sym (graftOp R μ ω) (comulMoerdijkAlgHom_graftOp R μ ω)]
    exact congrArg (T3 (graftOp R μ ω)) ha'

private lemma comulMoerdijk_rTensor_counit (R : Type*) (μ : R) [CommSemiring R] :
    (Algebra.TensorProduct.map (counitMoerdijkAlgHom R μ)
        (AlgHom.id R (MoerdijkBialg R μ X Ω))).comp (comulMoerdijkAlgHom R μ) =
      (Algebra.TensorProduct.lid R (MoerdijkBialg R μ X Ω)).symm.toAlgHom := by
  let A := MoerdijkBialg R μ X Ω
  let Δ := comulMoerdijkAlgHom R μ (X := X) (Ω := Ω)
  let ε := counitMoerdijkAlgHom R μ (X := X) (Ω := Ω)
  have hsym (ω : Ω) (t : A ⊗[R] A) :
      (Algebra.TensorProduct.map ε (.id R A)) (symmetricTensorOp (graftOp R μ ω) t) =
        TensorProduct.map LinearMap.id (graftOp R μ ω)
          ((Algebra.TensorProduct.map ε (.id R A)) t) := by
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp [ε]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  refine AlgHom.equalizer_eq_top.mp (MoerdijkBialg.induction_on_operated _ (fun x ↦ ?_)
    (fun ω a ha ↦ ?_))
  · change (Algebra.TensorProduct.map ε (.id R A)) (Δ (jX R μ x)) =
      (Algebra.TensorProduct.lid R A).symm (jX R μ x)
    simp [Δ, ε]
  · have ha' : (Algebra.TensorProduct.map ε (.id R A)) (Δ a) = 1 ⊗ₜ[R] a := ha
    change (Algebra.TensorProduct.map ε (.id R A)) (Δ (graftOp R μ ω a)) =
      1 ⊗ₜ[R] graftOp R μ ω a
    rw [comulMoerdijkAlgHom_graftOp, hsym, ha', TensorProduct.map_tmul, LinearMap.id_apply]

private lemma comulMoerdijk_lTensor_counit (R : Type*) (μ : R) [CommSemiring R] :
    (Algebra.TensorProduct.map (AlgHom.id R (MoerdijkBialg R μ X Ω))
        (counitMoerdijkAlgHom R μ)).comp (comulMoerdijkAlgHom R μ) =
      (Algebra.TensorProduct.rid R R (MoerdijkBialg R μ X Ω)).symm.toAlgHom := by
  let A := MoerdijkBialg R μ X Ω
  let Δ := comulMoerdijkAlgHom R μ (X := X) (Ω := Ω)
  let ε := counitMoerdijkAlgHom R μ (X := X) (Ω := Ω)
  have hsym (ω : Ω) (t : A ⊗[R] A) :
      (Algebra.TensorProduct.map (.id R A) ε) (symmetricTensorOp (graftOp R μ ω) t) =
        TensorProduct.map (graftOp R μ ω) LinearMap.id
          ((Algebra.TensorProduct.map (.id R A) ε) t) := by
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp [ε]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  refine AlgHom.equalizer_eq_top.mp (MoerdijkBialg.induction_on_operated _ (fun x ↦ ?_)
    (fun ω a ha ↦ ?_))
  · change (Algebra.TensorProduct.map (.id R A) ε) (Δ (jX R μ x)) =
      (Algebra.TensorProduct.rid R R A).symm (jX R μ x)
    simp [Δ, ε]
  · have ha' : (Algebra.TensorProduct.map (.id R A) ε) (Δ a) = a ⊗ₜ[R] 1 := ha
    change (Algebra.TensorProduct.map (.id R A) ε) (Δ (graftOp R μ ω a)) =
      graftOp R μ ω a ⊗ₜ[R] 1
    rw [comulMoerdijkAlgHom_graftOp, hsym, ha', TensorProduct.map_tmul, LinearMap.id_apply]

/-- Deformed Moerdijk `R`-bialgebra structure on `MoerdijkBialg R μ X Ω` constructed via
`Bialgebra.ofAlgHom`. -/
noncomputable instance instBialgebraMoerdijkBialg (R : Type*) (μ : R) (X Ω : Type*)
    [CommSemiring R] : Bialgebra R (MoerdijkBialg R μ X Ω) :=
  Bialgebra.ofAlgHom (comulMoerdijkAlgHom R μ) (counitMoerdijkAlgHom R μ)
    (by exact comulMoerdijk_coassoc R μ) (by exact comulMoerdijk_rTensor_counit R μ)
    (by exact comulMoerdijk_lTensor_counit R μ)

/-- Underlying deformed Moerdijk `R`-coalgebra structure on `MoerdijkBialg R μ X Ω`. -/
noncomputable abbrev instCoalgebraMoerdijkBialg (R : Type*) (μ : R) (X Ω : Type*)
    [CommSemiring R] : Coalgebra R (MoerdijkBialg R μ X Ω) :=
  (instBialgebraMoerdijkBialg R μ X Ω).toCoalgebra

@[simp, grind =]
theorem comul_jX {R : Type*} {μ : R} [CommSemiring R] (x : X) :
    Coalgebra.comul (R := R) (jX R μ (Ω := Ω) x) =
      jX R μ x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] jX R μ x + μ • (jX R μ x ⊗ₜ[R] jX R μ x) :=
  comulMoerdijkAlgHom_jX R μ x

@[simp, grind =]
theorem comul_graftOp {R : Type*} {μ : R} [CommSemiring R] (ω : Ω)
    (a : MoerdijkBialg R μ X Ω) :
    Coalgebra.comul (R := R) (graftOp R μ ω a) =
      symmetricTensorOp (graftOp R μ ω) (Coalgebra.comul a) :=
  comulMoerdijkAlgHom_graftOp R μ ω a

@[simp, grind =]
theorem comul_leafΩForest {R : Type*} {μ : R} [CommSemiring R] (ω : Ω) :
    Coalgebra.comul (R := R) (basisForest R μ (leafΩForest (X := X) ω)) =
      basisForest R μ (leafΩForest ω) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] basisForest R μ (leafΩForest ω) := by
  rw [← graftOp_one, comul_graftOp, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    symmetricTensorOp_tmul, graftOp_one]

@[simp, grind =]
theorem counit_jX {R : Type*} {μ : R} [CommSemiring R] (x : X) :
    Coalgebra.counit (R := R) (jX R μ (Ω := Ω) x) = 0 :=
  counitMoerdijkAlgHom_jX R μ x

@[simp, grind =]
theorem counit_graftOp {R : Type*} {μ : R} [CommSemiring R] (ω : Ω)
    (a : MoerdijkBialg R μ X Ω) :
    Coalgebra.counit (R := R) (graftOp R μ ω a) = 0 :=
  counitMoerdijkAlgHom_graftOp R μ ω a

@[simp, grind =]
theorem counit_basisForest_of_ne_one {R : Type*} {μ : R} [CommSemiring R]
    {F : DecoratedForest X Ω} (hF : F ≠ 1) :
    Coalgebra.counit (R := R) (basisForest R μ F) = 0 :=
  counitMoerdijkAlgHom_basisForest_of_ne_one R μ hF

@[simp, grind =]
theorem counit_basisForest {R : Type*} {μ : R} [CommSemiring R]
    [DecidableEq X] [DecidableEq Ω] (F : DecoratedForest X Ω) :
    Coalgebra.counit (R := R) (basisForest R μ F) = if F = 1 then 1 else 0 :=
  counitMoerdijkAlgHom_basisForest R μ F

/-- `MoerdijkBialg R μ X Ω` is an `Ω`-cocycle bialgebra for every parameter `μ : R`: each grafting
operator `graftOp R μ ω` satisfies the symmetric 1-cocycle equation. -/
instance instIsCocycleBialgebraMoerdijkBialg (R : Type*) (μ : R) (X Ω : Type*)
    [CommSemiring R] : IsCocycleBialgebra R Ω (MoerdijkBialg R μ X Ω) where
  isSymmetric_op ω := (isSymmetricOneCocycle_iff_comul_eq _).mpr (comul_graftOp ω)

/-- Cocommutativity of the deformed Moerdijk coproduct $\Delta_\mu$ for every parameter `μ : R`. -/
instance instIsCocommMoerdijkBialg (R : Type*) (μ : R) (X Ω : Type*)
    [CommSemiring R] : Coalgebra.IsCocomm R (MoerdijkBialg R μ X Ω) where
  comm_comp_comul := congrArg AlgHom.toLinearMap <|
    show (Algebra.TensorProduct.comm R (MoerdijkBialg R μ X Ω)
        (MoerdijkBialg R μ X Ω)).toAlgHom.comp
          (Bialgebra.comulAlgHom R (MoerdijkBialg R μ X Ω)) =
        Bialgebra.comulAlgHom R (MoerdijkBialg R μ X Ω) from by
      have hcomm_sym (ω : Ω)
          (t : MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω) :
          Algebra.TensorProduct.comm R (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω)
              (symmetricTensorOp (graftOp R μ ω) t) =
            symmetricTensorOp (graftOp R μ ω)
              (Algebra.TensorProduct.comm R (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω) t) := by
        induction t using TensorProduct.inductionOn with
        | tmul u v =>
          simp only [symmetricTensorOp_tmul, map_add, Algebra.TensorProduct.comm_tmul]
          exact add_comm _ _
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
      refine AlgHom.equalizer_eq_top.mp (MoerdijkBialg.induction_on_operated _ (fun x ↦ ?_)
        (fun ω a ha ↦ ?_))
      · change Algebra.TensorProduct.comm R (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω)
            (Coalgebra.comul (jX R μ x)) = Coalgebra.comul (jX R μ x)
        rw [comul_jX, map_add, map_add, map_smul, Algebra.TensorProduct.comm_tmul,
          Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul]
        abel
      · have ha' :
            Algebra.TensorProduct.comm R (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω)
              (Coalgebra.comul a) = Coalgebra.comul a := ha
        change Algebra.TensorProduct.comm R (MoerdijkBialg R μ X Ω) (MoerdijkBialg R μ X Ω)
            (Coalgebra.comul (graftOp R μ ω a)) = Coalgebra.comul (graftOp R μ ω a)
        rw [comul_graftOp, hcomm_sym, ha']

/-- Coproduct expansion for $B_\alpha^+(\bullet_x)$ into 6 forest-tensor terms. -/
theorem comul_graftForest_leafXForest (R : Type*) (μ : R) [CommSemiring R] (α : Ω) (x : X) :
    Coalgebra.comul (R := R) (basisForest R μ (graftForest α (leafXForest x))) =
      basisForest R μ (graftForest α (leafXForest x)) ⊗ₜ[R] 1 +
        basisForest R μ (leafΩForest α) ⊗ₜ[R] jX R μ x +
        jX R μ x ⊗ₜ[R] basisForest R μ (leafΩForest α) +
        1 ⊗ₜ[R] basisForest R μ (graftForest α (leafXForest x)) +
        μ • (basisForest R μ (graftForest α (leafXForest x)) ⊗ₜ[R] jX R μ x) +
        μ • (jX R μ x ⊗ₜ[R] basisForest R μ (graftForest α (leafXForest x))) := by
  rw [← graftOp_basisForest, ← jX_def, comul_graftOp, comul_jX, map_add, map_add, map_smul,
    symmetricTensorOp_tmul, symmetricTensorOp_tmul, symmetricTensorOp_tmul, graftOp_one,
    jX_def, graftOp_basisForest, smul_add]
  abel

/-- Coproduct expansion for $\bullet_x B_\alpha^+(\bullet_y)$ into 18 forest-tensor terms. -/
theorem comul_leafXForest_mul_graftForest_leafXForest (R : Type*) (μ : R) [CommSemiring R]
    (x y : X) (α : Ω) :
    Coalgebra.comul (R := R)
        (basisForest R μ (leafXForest x * graftForest α (leafXForest y))) =
      basisForest R μ (leafXForest x * graftForest α (leafXForest y)) ⊗ₜ[R] 1 +
        basisForest R μ (graftForest α (leafXForest y)) ⊗ₜ[R] jX R μ x +
        basisForest R μ (leafXForest x * leafΩForest α) ⊗ₜ[R] jX R μ y +
        basisForest R μ (leafΩForest α) ⊗ₜ[R] basisForest R μ (leafXForest x * leafXForest y) +
        basisForest R μ (leafXForest x * leafXForest y) ⊗ₜ[R] basisForest R μ (leafΩForest α) +
        jX R μ y ⊗ₜ[R] basisForest R μ (leafXForest x * leafΩForest α) +
        jX R μ x ⊗ₜ[R] basisForest R μ (graftForest α (leafXForest y)) +
        1 ⊗ₜ[R] basisForest R μ (leafXForest x * graftForest α (leafXForest y)) +
        μ • (basisForest R μ (leafXForest x * graftForest α (leafXForest y)) ⊗ₜ[R] jX R μ x) +
        μ • (basisForest R μ (leafXForest x * leafΩForest α) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafXForest y)) +
        μ • (basisForest R μ (graftForest α (leafXForest y)) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafXForest y)) +
        μ • (basisForest R μ (leafXForest x * graftForest α (leafXForest y)) ⊗ₜ[R] jX R μ y) +
        (μ ^ 2) • (basisForest R μ (leafXForest x * graftForest α (leafXForest y)) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafXForest y)) +
        μ • (basisForest R μ (leafXForest x * leafXForest y) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafΩForest α)) +
        μ • (jX R μ x ⊗ₜ[R] basisForest R μ (leafXForest x * graftForest α (leafXForest y))) +
        μ • (basisForest R μ (leafXForest x * leafXForest y) ⊗ₜ[R]
          basisForest R μ (graftForest α (leafXForest y))) +
        μ • (jX R μ y ⊗ₜ[R] basisForest R μ (leafXForest x * graftForest α (leafXForest y))) +
        (μ ^ 2) • (basisForest R μ (leafXForest x * leafXForest y) ⊗ₜ[R]
          basisForest R μ (leafXForest x * graftForest α (leafXForest y))) := by
  rw [basisForest_mul, Bialgebra.comul_mul, ← jX_def R μ x, comul_jX,
    comul_graftForest_leafXForest]
  simp only [jX_def, basisForest_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, smul_add, smul_smul]
  simp only [← sq]
  abel

/-- Coproduct expansion for $B_\alpha^+(\bullet_x \bullet_\beta)$ into 12 forest-tensor terms. -/
theorem comul_graftForest_leafXForest_mul_leafΩForest (R : Type*) (μ : R) [CommSemiring R]
    (α β : Ω) (x : X) :
    Coalgebra.comul (R := R)
        (basisForest R μ (graftForest α (leafXForest x * leafΩForest β))) =
      basisForest R μ (graftForest α (leafXForest x * leafΩForest β)) ⊗ₜ[R] 1 +
        basisForest R μ (leafXForest x * leafΩForest β) ⊗ₜ[R] basisForest R μ (leafΩForest α) +
        basisForest R μ (graftForest α (leafΩForest β)) ⊗ₜ[R] jX R μ x +
        basisForest R μ (leafΩForest β) ⊗ₜ[R] basisForest R μ (graftForest α (leafXForest x)) +
        basisForest R μ (graftForest α (leafXForest x)) ⊗ₜ[R] basisForest R μ (leafΩForest β) +
        jX R μ x ⊗ₜ[R] basisForest R μ (graftForest α (leafΩForest β)) +
        basisForest R μ (leafΩForest α) ⊗ₜ[R] basisForest R μ (leafXForest x * leafΩForest β) +
        1 ⊗ₜ[R] basisForest R μ (graftForest α (leafXForest x * leafΩForest β)) +
        μ • (basisForest R μ (graftForest α (leafXForest x * leafΩForest β)) ⊗ₜ[R] jX R μ x) +
        μ • (basisForest R μ (leafXForest x * leafΩForest β) ⊗ₜ[R]
          basisForest R μ (graftForest α (leafXForest x))) +
        μ • (basisForest R μ (graftForest α (leafXForest x)) ⊗ₜ[R]
          basisForest R μ (leafXForest x * leafΩForest β)) +
        μ • (jX R μ x ⊗ₜ[R] basisForest R μ (graftForest α (leafXForest x * leafΩForest β))) := by
  rw [← graftOp_basisForest, basisForest_mul, comul_graftOp, Bialgebra.comul_mul, ← jX_def R μ x,
    comul_jX, comul_leafΩForest]
  simp only [jX_def, add_mul, mul_add, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, ← basisForest_mul, map_add, map_smul, symmetricTensorOp_tmul, graftOp_one,
    graftOp_basisForest, smul_add]
  abel

/-- For distinct labels `ω₁ ≠ ω₂`, the linear map `graftOp R μ ω₂` annihilates the coordinate
`coeffForest R μ (graftForest ω₁ F)` on every element of `MoerdijkBialg R μ X Ω`. -/
theorem coeffForest_graftOp_graftForest_eq_zero (R : Type*) (μ : R) [CommSemiring R]
    {ω₁ ω₂ : Ω} (hne : ω₁ ≠ ω₂) (F : DecoratedForest X Ω) (a : MoerdijkBialg R μ X Ω) :
    coeffForest R μ (graftForest ω₁ F) (graftOp R μ ω₂ a) = 0 := by
  induction a using MoerdijkBialg.induction_on with
  | basis G =>
    rw [graftOp_basisForest]
    exact coeffForest_basisForest_of_ne R μ fun h ↦ hne (graftForest_inj.mp h).1
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul r x hx => rw [map_smul, map_smul, hx, smul_zero]

/-- Whenever `|Ω| ≥ 2` (witnessed by `ω₁ ≠ ω₂ : Ω`) and `R` is a nontrivial commutative ring, the
operator image `P_{ω₂}(MoerdijkBialg R μ X Ω)` fails to be an `Ω`-operated coideal because
`graftOp R μ ω₁ (graftOp R μ ω₂ 1) ∉ LinearMap.range (OperatedAlgebra.op ω₂)`. -/
theorem not_isOmegaOperatedCoideal_range_graftOp (R : Type*) (μ : R) [CommRing R] [Nontrivial R]
    {ω₁ ω₂ : Ω} (hne : ω₁ ≠ ω₂) :
    ¬ IsOmegaOperatedCoideal R Ω
      (LinearMap.range (OperatedAlgebra.op (R := R) (A := MoerdijkBialg R μ X Ω) ω₂)) := by
  rw [isOmegaOperatedCoideal_iff]
  rintro ⟨_, hclosed⟩
  have hmem : OperatedAlgebra.op (R := R) (A := MoerdijkBialg R μ X Ω) ω₁
      (OperatedAlgebra.op (R := R) (A := MoerdijkBialg R μ X Ω) ω₂ 1) ∈
      LinearMap.range (OperatedAlgebra.op (R := R) (A := MoerdijkBialg R μ X Ω) ω₂) :=
    hclosed ω₁ _ ⟨1, rfl⟩
  rcases hmem with ⟨a, ha⟩
  change graftOp R μ ω₂ a = graftOp R μ ω₁ (graftOp R μ ω₂ (1 : MoerdijkBialg R μ X Ω)) at ha
  rw [graftOp_one, graftOp_basisForest] at ha
  have hc := congrArg (coeffForest R μ (graftForest ω₁ (leafΩForest ω₂))) ha
  rw [coeffForest_graftOp_graftForest_eq_zero R μ hne, coeffForest_basisForest_self] at hc
  exact zero_ne_one hc

end MoerdijkBialgebra

/-- Concrete counterexample on `MoerdijkBialg ℤ 0 PEmpty Bool`: `P_true(H)` is not closed under
`P_false`, refuting the unrestricted `Ω`-operated coideal claim when `|Ω| ≥ 2`. -/
theorem counterexample_range_op_not_omegaOperatedCoideal :
    ¬ IsOmegaOperatedCoideal ℤ Bool
      (LinearMap.range
        (OperatedAlgebra.op (R := ℤ) (A := MoerdijkBialg ℤ (0 : ℤ) PEmpty Bool) true)) :=
  not_isOmegaOperatedCoideal_range_graftOp ℤ (0 : ℤ) Bool.false_ne_true

end Papers.arxiv_2508_18658
