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

public import Papers.arxiv_2508_18658.MoerdijkHopf

import Mathlib.Tactic.Abel

/-!
# Free $\Omega$-Cocycle Bialgebras, Free $\Omega$-Cocycle Hopf Algebras, and Scaling Morphisms

This module formalizes Section 4.2 and Corollary 1.2 of Foissy, Peng, Xie, and Zhang in Lean with
standard axioms:

1. **Free $\Omega$-cocycle bialgebras and Hopf algebras**: predicates `IsFreeCocycleBialgebra` and
   `IsFreeCocycleHopfAlgebra`, together with the universal operated bialgebra lift
   `liftCocycleBialg` and uniqueness `liftCocycleBialg_unique`.
2. **Sharp freeness characterization and counit analysis**: `counit_eq_zero_mul_add_one` shows that
   any generator image satisfying $\Delta(f(x)) = 1 \otimes f(x) + f(x) \otimes 1 + \mu f(x) \otimes
   f(x)$ has counit $c = \varepsilon(f(x))$ obeying $c(1 + \mu c) = 0$; `freecocycle_bialgebra_iff`
   characterizes exact freeness of `MoerdijkBialg R μ X Ω` as
   `IsEmpty X ∨ ∀ c : R, c * (1 + μ * c) = 0 → c = 0`; `freecocycle_bialgebra_of_counit_zero`
   establishes the repaired universal property for all $\mu$ when $\varepsilon(f(x)) = 0$; and
   `freecocycle_bialgebra_zero` and `freecocycle_hopfAlgebra` establish unconditional freeness at
   $\mu = 0$.
3. **Initial objects and scaling morphisms**: initiality of `MoerdijkBialg R μ ∅ Ω` among
   $\Omega$-cocycle bialgebras (`initial_cocycleBialgebra`) and Hopf algebras
   (`hopfAlgebraOfIsEmpty`, `initial_cocycleHopfAlgebra`, `initial_cocycleHopfAlgebra_of_isEmpty`),
   undecorated single-operator specializations (`initial_undecorated_cocycleBialgebra`,
   `initial_undecorated_cocycleHopfAlgebra`), the scaling morphism `phiScale` sending
   $F \mapsto s^{d_X(F)} F$, and the exact bijectivity characterization `bijective_phiScale_iff`.

## Main declarations

- `Papers.«arxiv-2508.18658».IsFreeCocycleBialgebra`,
  `Papers.«arxiv-2508.18658».IsFreeCocycleHopfAlgebra`: universal properties of free
  $\Omega$-cocycle bialgebras and Hopf algebras.
- `Papers.«arxiv-2508.18658».liftCocycleBialg`, `liftCocycleBialg_unique`,
  `freecocycle_bialgebra_of_counit_zero`: universal lifting morphism and repaired freeness theorem.
- `Papers.«arxiv-2508.18658».counit_eq_zero_mul_add_one`, `freecocycle_bialgebra_iff`,
  `counterexample_freecocycle_bialgebra_nonzero`, `freecocycle_bialgebra_zero`,
  `freecocycle_hopfAlgebra`: sharp counit equation, characterization, counterexample at $\mu = 1$,
  and unconditional $\mu = 0$ freeness.
- `Papers.«arxiv-2508.18658».initial_cocycleBialgebra`, `initial_cocycleHopfAlgebra`,
  `hopfAlgebraOfIsEmpty`, `initial_cocycleHopfAlgebra_of_isEmpty`,
  `initial_undecorated_cocycleBialgebra`, `initial_undecorated_cocycleHopfAlgebra`: initial objects.
- `Papers.«arxiv-2508.18658».phiScale`, `phiScale_basisForest`, `bijective_phiScale_iff`,
  `phiScaleEquivOfIsUnit`, `counterexample_remark_phiScale_isEmpty`: scaling morphism and
  isomorphism criterion.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 4.2, Definition 4.4(b) (lines 2005–2010):
    `IsFreeCocycleBialgebra`, `IsFreeCocycleHopfAlgebra`.
  - Section 4.2, Theorem 4.6 (lines 2051–2111): `liftCocycleBialg`,
    `liftCocycleBialg_unique`, `freecocycle_bialgebra_of_counit_zero`,
    `counit_eq_zero_mul_add_one`, `freecocycle_bialgebra_iff`,
    `counterexample_freecocycle_bialgebra_nonzero`, `freecocycle_bialgebra_zero`,
    `freecocycle_hopfAlgebra`.
  - Section 4.2, Corollary 4.7 (lines 2125–2131):
    `initial_cocycleBialgebra`, `initial_cocycleHopfAlgebra`, `hopfAlgebraOfIsEmpty`,
    `initial_cocycleHopfAlgebra_of_isEmpty`.
  - Section 4.2, Corollary 4.8 (lines 2137–2145):
    `initial_undecorated_cocycleBialgebra`, `initial_undecorated_cocycleHopfAlgebra`.
  - Introduction Corollary 1.2 and Section 4.2, Corollary 4.9 (lines 618–628,
    2147–2168) and Remark 4.10 (lines 2170–2172): `phiScale`, `phiScale_basisForest`,
    `bijective_phiScale_iff`, `phiScaleEquivOfIsUnit`, `counterexample_remark_phiScale_isEmpty`.

## Formalization notes

- Theorem 4.6(1) (`arXiv:2508.18658v1`, lines 2054, 2078, 2094–2101)
  asserts that `MoerdijkBialg R μ X Ω` is the free $\Omega$-cocycle bialgebra on `X` in the sense
  of Definition 4.4(b) for arbitrary $\lambda = \mu$ without assuming $\varepsilon_H(f(x)) = 0$.
  Lines 2078 and 2094 omit the $+\lambda f(x) \otimes f(x)$ term from the generator cocycle
  condition, and line 2096 wrongly deduces $\varepsilon_H(f(x)) = 0$ from
  $(\varepsilon_H \otimes \mathrm{id})\Delta(f(x)) = f(x)$, which only implies
  $\varepsilon_H(f(x)) \cdot (1_H + \lambda f(x)) = 0$ and hence $c(1 + \lambda c) = 0$ for
  $c = \varepsilon_H(f(x))$ (`counit_eq_zero_mul_add_one`). When $X$ is nonempty and $R$ admits a
  nonzero solution to $c(1 + \mu c) = 0$, Theorem 4.6(1) is false as stated
  (`counterexample_freecocycle_bialgebra_nonzero` at $R = \mathbb{Z}$, $\mu = 1$, $X = \Omega =
  \mathrm{PUnit}$, $H' = \mathbb{Z}$, $f(\star) = -1$). Under Definition 4.4(b), freeness holds iff
  `IsEmpty X ∨ ∀ c : R, c * (1 + μ * c) = 0 → c = 0` (`freecocycle_bialgebra_iff`), while
  requiring $\varepsilon_H(f(x)) = 0$ yields the repaired universal property for all $\mu$
  (`freecocycle_bialgebra_of_counit_zero`), and the $\mu = 0$ statements
  (`freecocycle_bialgebra_zero`, `freecocycle_hopfAlgebra`) hold unconditionally.
- Remark 4.10 (`arXiv:2508.18658v1`, lines 2170–2172) asserts that $\phi_\lambda$ is an isomorphism
  if and only if $\lambda$ is invertible in $\mathbf{k}$. When $X = \emptyset$, every forest has
  $d_X(F) = 0$, so `phiScale` is an operated bialgebra isomorphism for every scalar $s \in R$,
  including $s = 0$ (`bijective_phiScale_iff`, `counterexample_remark_phiScale_isEmpty`).
-/

public section
open scoped TensorProduct

namespace Papers.arxiv_2508_18658

/-! ### 1. Free Cocycle Bialgebra and Hopf Algebra Predicates -/

section Definitions

/-- Universal property defining a free $\Omega$-cocycle bialgebra `(H, j)` on `X` at
deformation parameter `μ : R`, targeting $\Omega$-cocycle `R`-bialgebras in universe `uH'`. -/
def IsFreeCocycleBialgebra.{uH'} (R : Type*) (μ : R) (Ω X H : Type*)
    [CommSemiring R] [Semiring H] [Bialgebra R H] [OperatedAlgebra R Ω H]
    (j : X → H) : Prop :=
  IsCocycleBialgebra R Ω H ∧
    ∀ {H' : Type uH'} [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
      [IsCocycleBialgebra R Ω H'] (f : X → H'),
      (∀ x : X, Coalgebra.comul (R := R) (f x) =
        1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x)) →
      ∃! φ : OperatedBialgHom R Ω H H', ∀ x : X, φ (j x) = f x

/-- Definitional unfolding of `IsFreeCocycleBialgebra`. -/
theorem isFreeCocycleBialgebra_def.{uH'} (R : Type*) (μ : R) (Ω X H : Type*)
    [CommSemiring R] [Semiring H] [Bialgebra R H] [OperatedAlgebra R Ω H] (j : X → H) :
    IsFreeCocycleBialgebra.{uH'} R μ Ω X H j ↔
      IsCocycleBialgebra R Ω H ∧
        ∀ {H' : Type uH'} [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
          [IsCocycleBialgebra R Ω H'] (f : X → H'),
          (∀ x : X, Coalgebra.comul (R := R) (f x) =
            1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x)) →
          ∃! φ : OperatedBialgHom R Ω H H', ∀ x : X, φ (j x) = f x :=
  Iff.rfl

/-- Characterization of `IsFreeCocycleBialgebra` unpacking its two conjuncts. -/
theorem isFreeCocycleBialgebra_iff.{uH'} (R : Type*) (μ : R) (Ω X H : Type*)
    [CommSemiring R] [Semiring H] [Bialgebra R H] [OperatedAlgebra R Ω H] (j : X → H) :
    IsFreeCocycleBialgebra.{uH'} R μ Ω X H j ↔
      IsCocycleBialgebra R Ω H ∧
        ∀ {H' : Type uH'} [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
          [IsCocycleBialgebra R Ω H'] (f : X → H'),
          (∀ x : X, Coalgebra.comul (R := R) (f x) =
            1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x)) →
          ∃! φ : OperatedBialgHom R Ω H H', ∀ x : X, φ (j x) = f x :=
  Iff.rfl

/-- Universal property defining a free $\Omega$-cocycle Hopf algebra `(H, j)` on `X` at
primitive parameter `μ = 0`, targeting $\Omega$-cocycle `R`-Hopf algebras in universe `uH'`
(every `OperatedBialgHom` between Hopf algebras automatically preserves the antipode). -/
def IsFreeCocycleHopfAlgebra.{uH'} (R : Type*) (Ω X H : Type*)
    [CommRing R] [Ring H] [HopfAlgebra R H] [OperatedAlgebra R Ω H]
    (j : X → H) : Prop :=
  IsCocycleHopfAlgebra R Ω H ∧
    ∀ {H' : Type uH'} [Ring H'] [HopfAlgebra R H'] [OperatedAlgebra R Ω H']
      [IsCocycleHopfAlgebra R Ω H'] (f : X → H'),
      (∀ x : X, Coalgebra.comul (R := R) (f x) = 1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1) →
      ∃! φ : OperatedBialgHom R Ω H H', ∀ x : X, φ (j x) = f x

/-- Definitional unfolding of `IsFreeCocycleHopfAlgebra`. -/
theorem isFreeCocycleHopfAlgebra_def.{uH'} (R : Type*) (Ω X H : Type*)
    [CommRing R] [Ring H] [HopfAlgebra R H] [OperatedAlgebra R Ω H] (j : X → H) :
    IsFreeCocycleHopfAlgebra.{uH'} R Ω X H j ↔
      IsCocycleHopfAlgebra R Ω H ∧
        ∀ {H' : Type uH'} [Ring H'] [HopfAlgebra R H'] [OperatedAlgebra R Ω H']
          [IsCocycleHopfAlgebra R Ω H'] (f : X → H'),
          (∀ x : X, Coalgebra.comul (R := R) (f x) = 1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1) →
          ∃! φ : OperatedBialgHom R Ω H H', ∀ x : X, φ (j x) = f x :=
  Iff.rfl

/-- Characterization of `IsFreeCocycleHopfAlgebra` unpacking its two conjuncts. -/
theorem isFreeCocycleHopfAlgebra_iff.{uH'} (R : Type*) (Ω X H : Type*)
    [CommRing R] [Ring H] [HopfAlgebra R H] [OperatedAlgebra R Ω H] (j : X → H) :
    IsFreeCocycleHopfAlgebra.{uH'} R Ω X H j ↔
      IsCocycleHopfAlgebra R Ω H ∧
        ∀ {H' : Type uH'} [Ring H'] [HopfAlgebra R H'] [OperatedAlgebra R Ω H']
          [IsCocycleHopfAlgebra R Ω H'] (f : X → H'),
          (∀ x : X, Coalgebra.comul (R := R) (f x) = 1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1) →
          ∃! φ : OperatedBialgHom R Ω H H', ∀ x : X, φ (j x) = f x :=
  Iff.rfl

end Definitions

/-! ### 2. Universal Lift and Repaired Freeness Theorem -/

section UniversalLift

/-- Two $\Omega$-operated bialgebra homomorphisms out of `MoerdijkBialg R μ X Ω` coincide if and
only if they agree on every generator `jX R μ x`. -/
theorem operatedBialgHom_ext_jX {R : Type*} {μ : R} {X Ω H' : Type*} [CommSemiring R]
    [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
    {φ₁ φ₂ : OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) H'}
    (h : ∀ x : X, φ₁ (jX R μ x) = φ₂ (jX R μ x)) : φ₁ = φ₂ := by
  have hAlg : φ₁.toOperatedAlgHom = φ₂.toOperatedAlgHom :=
    (freeOperatedAlgebraEquiv R μ X Ω H').injective (funext h)
  exact OperatedBialgHom.ext fun a ↦ DFunLike.congr_fun hAlg a

private noncomputable def mkOperatedBialgHom (R : Type*) (μ : R) {X Ω H' : Type*}
    [CommSemiring R] [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
    [IsCocycleBialgebra R Ω H'] (f : X → H')
    (hf : ∀ x : X, Coalgebra.comul (R := R) (f x) =
      1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x))
    (hcounit : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0)
    (hcounit_op : ∀ (ω : Ω) (h : H'),
      Coalgebra.counit (R := R) (OperatedAlgebra.op (R := R) ω h) = 0) :
    OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) H' :=
  let g : OperatedAlgHom R Ω (MoerdijkBialg R μ X Ω) H' :=
    (freeOperatedAlgebraEquiv R μ X Ω H').symm f
  have hcounit_eq :
      (Bialgebra.counitAlgHom R H').comp g.toAlgHom =
        Bialgebra.counitAlgHom R (MoerdijkBialg R μ X Ω) := by
    refine AlgHom.equalizer_eq_top.mp
      (MoerdijkBialg.induction_on_operated _ (fun x ↦ ?_) (fun ω a _ ↦ ?_))
    · change Coalgebra.counit (R := R) (g (jX R μ x)) = Coalgebra.counit (R := R) (jX R μ x)
      have hgx : g (jX R μ x) = f x := (freeOperatedAlgebraEquiv R μ X Ω H').right_inv f ▸ rfl
      rw [hgx, hcounit x, counit_jX]
    · change Coalgebra.counit (R := R) (g (graftOp R μ ω a)) =
        Coalgebra.counit (R := R) (graftOp R μ ω a)
      rw [show g (graftOp R μ ω a) = OperatedAlgebra.op (R := R) ω (g a) from g.map_op ω a,
        hcounit_op ω (g a), counit_graftOp]
  have hcomul_eq :
      (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).comp
          (Bialgebra.comulAlgHom R (MoerdijkBialg R μ X Ω)) =
        (Bialgebra.comulAlgHom R H').comp g.toAlgHom := by
    refine AlgHom.equalizer_eq_top.mp
      (MoerdijkBialg.induction_on_operated _ (fun x ↦ ?_) (fun ω a ha ↦ ?_))
    · change Algebra.TensorProduct.map g.toAlgHom g.toAlgHom (Coalgebra.comul (jX R μ x)) =
        Coalgebra.comul (g (jX R μ x))
      have hgx : g (jX R μ x) = f x := (freeOperatedAlgebraEquiv R μ X Ω H').right_inv f ▸ rfl
      rw [comul_jX, hgx, hf x, map_add, map_add, map_smul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, map_one, OperatedAlgHom.coe_toAlgHom, hgx]
      abel
    · have ha' :
          Algebra.TensorProduct.map g.toAlgHom g.toAlgHom (Coalgebra.comul a) =
            Coalgebra.comul (g a) := ha
      change Algebra.TensorProduct.map g.toAlgHom g.toAlgHom
          (Coalgebra.comul (graftOp R μ ω a)) =
        Coalgebra.comul (g (graftOp R μ ω a))
      rw [show g (graftOp R μ ω a) = OperatedAlgebra.op (R := R) ω (g a) from g.map_op ω a,
        comul_graftOp, comul_op, ← ha']
      have hsym (t : MoerdijkBialg R μ X Ω ⊗[R] MoerdijkBialg R μ X Ω) :
          Algebra.TensorProduct.map g.toAlgHom g.toAlgHom
              (symmetricTensorOp (graftOp R μ ω) t) =
            symmetricTensorOp (OperatedAlgebra.op (R := R) ω)
              (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom t) := by
        induction t using TensorProduct.inductionOn with
        | tmul u v =>
          simp only [symmetricTensorOp_tmul, map_add, Algebra.TensorProduct.map_tmul]
          change OperatedAlgHom.toAlgHom g (graftOp R μ ω u) ⊗ₜ[R] g v +
              g u ⊗ₜ[R] OperatedAlgHom.toAlgHom g (graftOp R μ ω v) =
            OperatedAlgebra.op (R := R) ω (g u) ⊗ₜ[R] g v +
              g u ⊗ₜ[R] OperatedAlgebra.op (R := R) ω (g v)
          rw [show OperatedAlgHom.toAlgHom g (graftOp R μ ω u) =
              OperatedAlgebra.op (R := R) ω (g u) from g.map_op ω u,
            show OperatedAlgHom.toAlgHom g (graftOp R μ ω v) =
              OperatedAlgebra.op (R := R) ω (g v) from g.map_op ω v]
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
      exact hsym (Coalgebra.comul a)
  ⟨BialgHom.ofAlgHom g.toAlgHom hcounit_eq hcomul_eq, g.map_op⟩

/-- Universal $\Omega$-operated bialgebra homomorphism out of `MoerdijkBialg R μ X Ω` induced by a
map `f : X → H'` satisfying the deformed cocycle coproduct identity and `counit (f x) = 0`. -/
noncomputable def liftCocycleBialg (R : Type*) (μ : R) {X Ω H' : Type*} [CommRing R]
    [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H'] [IsCocycleBialgebra R Ω H']
    (f : X → H')
    (hf : ∀ x : X, Coalgebra.comul (R := R) (f x) =
      1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x))
    (hcounit : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0) :
    OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) H' :=
  mkOperatedBialgHom R μ f hf hcounit
    fun ω h ↦ (IsCocycleBialgebra.isSymmetric_op (R := R) ω).counit_apply_eq_zero h

/-- Evaluation of `liftCocycleBialg` on a generator `jX R μ x`. -/
@[simp, grind =]
theorem liftCocycleBialg_jX (R : Type*) (μ : R) {X Ω H' : Type*} [CommRing R]
    [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H'] [IsCocycleBialgebra R Ω H']
    (f : X → H')
    (hf : ∀ x : X, Coalgebra.comul (R := R) (f x) =
      1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x))
    (hcounit : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0) (x : X) :
    liftCocycleBialg R μ (Ω := Ω) f hf hcounit (jX R μ x) = f x := by
  change (freeOperatedAlgebraEquiv R μ X Ω H').symm f (jX R μ x) = f x
  simp

/-- Intertwining property of `liftCocycleBialg` with grafting `graftOp R μ ω`. -/
@[simp, grind =]
theorem liftCocycleBialg_graftOp (R : Type*) (μ : R) {X Ω H' : Type*} [CommRing R]
    [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H'] [IsCocycleBialgebra R Ω H']
    (f : X → H')
    (hf : ∀ x : X, Coalgebra.comul (R := R) (f x) =
      1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x))
    (hcounit : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0)
    (ω : Ω) (a : MoerdijkBialg R μ X Ω) :
    liftCocycleBialg R μ (Ω := Ω) f hf hcounit (graftOp R μ ω a) =
      OperatedAlgebra.op (R := R) ω (liftCocycleBialg R μ (Ω := Ω) f hf hcounit a) :=
  (liftCocycleBialg R μ f hf hcounit).map_op ω a

/-- Underlying $\Omega$-operated algebra morphism of `liftCocycleBialg`. -/
theorem liftCocycleBialg_toOperatedAlgHom (R : Type*) (μ : R) {X Ω H' : Type*} [CommRing R]
    [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H'] [IsCocycleBialgebra R Ω H']
    (f : X → H')
    (hf : ∀ x : X, Coalgebra.comul (R := R) (f x) =
      1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x))
    (hcounit : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0) :
    (liftCocycleBialg R μ (Ω := Ω) f hf hcounit).toOperatedAlgHom =
      (freeOperatedAlgebraEquiv R μ X Ω H').symm f := by
  ext a
  have huniq :
      (liftCocycleBialg R μ (Ω := Ω) f hf hcounit).toOperatedAlgHom =
        (freeOperatedAlgebraEquiv R μ X Ω H').symm f :=
    (freeOperatedAlgebraEquiv R μ X Ω H').injective
      (funext fun x ↦ by simp)
  exact congrArg (· a) huniq

/-- Uniqueness of `liftCocycleBialg` among all $\Omega$-operated bialgebra homomorphisms
extending `f` on `jX R μ`. -/
theorem liftCocycleBialg_unique (R : Type*) (μ : R) {X Ω H' : Type*} [CommRing R]
    [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H'] [IsCocycleBialgebra R Ω H']
    (f : X → H')
    (hf : ∀ x : X, Coalgebra.comul (R := R) (f x) =
      1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x))
    (hcounit : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0)
    (φ : OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) H')
    (hφ : ∀ x : X, φ (jX R μ x) = f x) :
    φ = liftCocycleBialg R μ (Ω := Ω) f hf hcounit :=
  operatedBialgHom_ext_jX fun x ↦ by rw [hφ, liftCocycleBialg_jX]

/-- Repaired universal property of `MoerdijkBialg R μ X Ω` as the free $\Omega$-cocycle
bialgebra on `X` for arbitrary parameter `μ : R` when target generator images satisfy
`counit (f x) = 0`. -/
theorem freecocycle_bialgebra_of_counit_zero.{uH'} (R : Type*) [CommRing R] (μ : R)
    (Ω X : Type*) :
    IsCocycleBialgebra R Ω (MoerdijkBialg R μ X Ω) ∧
      ∀ {H' : Type uH'} [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
        [IsCocycleBialgebra R Ω H'] (f : X → H'),
        (∀ x : X, Coalgebra.comul (R := R) (f x) =
          1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x)) →
        (∀ x : X, Coalgebra.counit (R := R) (f x) = 0) →
        ∃! φ : OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) H',
          ∀ x : X, φ (jX R μ x) = f x :=
  ⟨inferInstance, fun f hf hcounit ↦
    ⟨liftCocycleBialg R μ f hf hcounit, fun x ↦ liftCocycleBialg_jX R μ f hf hcounit x,
      fun φ hφ ↦ liftCocycleBialg_unique R μ f hf hcounit φ hφ⟩⟩

end UniversalLift

/-! ### 3. Counit Identity, Sharp Freeness Characterization, Counterexample, and `μ = 0` Cases -/

section Characterization

/-- For any element `y` in an `R`-bialgebra `H'` satisfying
`Δ y = 1 ⊗ₜ y + y ⊗ₜ 1 + μ • (y ⊗ₜ y)`, its counit `c = ε(y)` satisfies `c * (1 + μ * c) = 0`.
Works over any cancelative commutative semiring `R` and semiring bialgebra `H'`. -/
theorem counit_eq_zero_mul_add_one {R : Type*} [CommSemiring R] [IsCancelAdd R] {μ : R}
    {H' : Type*} [Semiring H'] [Bialgebra R H'] (y : H')
    (hy : Coalgebra.comul (R := R) y = 1 ⊗ₜ[R] y + y ⊗ₜ[R] 1 + μ • (y ⊗ₜ[R] y)) :
    let c : R := Coalgebra.counit (R := R) y
    c * (1 + μ * c) = 0 := by
  intro c
  let g : H' ⊗[R] H' →ₗ[R] R :=
    Coalgebra.counit ∘ₗ (TensorProduct.lid R H').toLinearMap ∘ₗ
      (Coalgebra.counit (R := R)).rTensor H'
  have hg_comul : g (Coalgebra.comul (R := R) y) = c := by
    simp [g, c]
  have hg_rhs :
      g (1 ⊗ₜ[R] y + y ⊗ₜ[R] 1 + μ • (y ⊗ₜ[R] y)) = c + c * (1 + μ * c) := by
    simp only [g, map_add, map_smul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, Bialgebra.counit_one, one_smul,
      smul_eq_mul, mul_one, c]
    ring
  have hadd : c + c * (1 + μ * c) = c + 0 := by
    rw [← hg_rhs, ← hy, hg_comul, add_zero]
  exact add_left_cancel hadd

private structure CocycleRingCopy.{uR, uH'} (R : Type uR) : Type max uR uH' where
  toULift : ULift.{uH'} R

namespace CocycleRingCopy

@[ext]
private theorem ext.{uR, uH'} {R : Type uR} {x y : CocycleRingCopy.{uR, uH'} R}
    (h : x.toULift.down = y.toULift.down) : x = y := by
  rcases x with ⟨⟨_⟩⟩
  rcases y with ⟨⟨_⟩⟩
  congr

private instance instAddCommMonoid.{uR, uH'} {R : Type uR} [CommSemiring R] :
    AddCommMonoid (CocycleRingCopy.{uR, uH'} R) where
  zero := ⟨⟨0⟩⟩
  add x y := ⟨⟨x.toULift.down + y.toULift.down⟩⟩
  nsmul n x := ⟨⟨n • x.toULift.down⟩⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  add_comm _ _ := ext (add_comm _ _)

private instance instSemiring.{uR, uH'} {R : Type uR} [CommSemiring R] :
    Semiring (CocycleRingCopy.{uR, uH'} R) where
  __ := instAddCommMonoid
  one := ⟨⟨1⟩⟩
  mul x y := ⟨⟨x.toULift.down * y.toULift.down⟩⟩
  npow n x := ⟨⟨x.toULift.down ^ n⟩⟩
  natCast n := ⟨⟨n⟩⟩
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  left_distrib _ _ _ := ext (mul_add _ _ _)
  right_distrib _ _ _ := ext (add_mul _ _ _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ _ := ext (Nat.cast_succ _)
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)

private instance instModule.{uR, uH'} {R : Type uR} [CommSemiring R] :
    Module R (CocycleRingCopy.{uR, uH'} R) where
  smul r x := ⟨⟨r * x.toULift.down⟩⟩
  one_smul _ := ext (one_mul _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _)
  smul_zero _ := ext (mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _)
  zero_smul _ := ext (zero_mul _)

private instance instAlgebra.{uR, uH'} {R : Type uR} [CommSemiring R] :
    Algebra R (CocycleRingCopy.{uR, uH'} R) where
  algebraMap :=
    { toFun r := ⟨⟨r⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  commutes' _ _ := ext (mul_comm _ _)
  smul_def' _ _ := ext rfl

private def counitAlgHom.{uR, uH'} {R : Type uR} [CommSemiring R] :
    CocycleRingCopy.{uR, uH'} R →ₐ[R] R where
  toFun x := x.toULift.down
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def comulAlgHom.{uR, uH'} {R : Type uR} [CommSemiring R] :
    CocycleRingCopy.{uR, uH'} R →ₐ[R]
      CocycleRingCopy.{uR, uH'} R ⊗[R] CocycleRingCopy.{uR, uH'} R where
  toFun x := x ⊗ₜ[R] 1
  map_one' := Algebra.TensorProduct.one_def.symm
  map_mul' _ _ := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  map_zero' := TensorProduct.zero_tmul _ _
  map_add' _ _ := TensorProduct.add_tmul _ _ _
  commutes' r := by
    conv_lhs => rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul']
    rw [← Algebra.TensorProduct.one_def, ← Algebra.algebraMap_eq_smul_one]

private noncomputable instance instBialgebra.{uR, uH'} {R : Type uR} [CommSemiring R] :
    Bialgebra R (CocycleRingCopy.{uR, uH'} R) :=
  Bialgebra.ofAlgHom comulAlgHom counitAlgHom
    (AlgHom.ext fun x ↦ by simp [comulAlgHom])
    (AlgHom.ext fun x ↦ by
      have hx : x.toULift.down • (1 : CocycleRingCopy.{uR, uH'} R) = x := ext (mul_one _)
      change x.toULift.down ⊗ₜ[R] (1 : CocycleRingCopy.{uR, uH'} R) = (1 : R) ⊗ₜ[R] x
      rw [← mul_one x.toULift.down, ← smul_eq_mul, TensorProduct.smul_tmul, hx])
    (AlgHom.ext fun x ↦ by
      change x ⊗ₜ[R] (1 : CocycleRingCopy.{uR, uH'} R).toULift.down = x ⊗ₜ[R] (1 : R)
      rfl)

private noncomputable instance instOperatedAlgebra.{uR, uH'} {R : Type uR} {Ω : Type*}
    [CommSemiring R] : OperatedAlgebra R Ω (CocycleRingCopy.{uR, uH'} R) where
  op _ := 0

private instance instIsCocycleBialgebra.{uR, uH'} {R : Type uR} {Ω : Type*} [CommSemiring R] :
    IsCocycleBialgebra R Ω (CocycleRingCopy.{uR, uH'} R) where
  isSymmetric_op _ := isSymmetricOneCocycle_zero

private theorem comul_mk.{uR, uH'} {R : Type uR} [CommSemiring R] (r : R) :
    Coalgebra.comul (R := R) (⟨⟨r⟩⟩ : CocycleRingCopy.{uR, uH'} R) = r • (1 ⊗ₜ[R] 1) := by
  have h1 : (⟨⟨r⟩⟩ : CocycleRingCopy.{uR, uH'} R) = r • (1 : CocycleRingCopy.{uR, uH'} R) :=
    ext (mul_one r).symm
  change comulAlgHom (⟨⟨r⟩⟩ : CocycleRingCopy.{uR, uH'} R) = r • (1 ⊗ₜ[R] 1)
  change (⟨⟨r⟩⟩ : CocycleRingCopy.{uR, uH'} R) ⊗ₜ[R] 1 = r • (1 ⊗ₜ[R] 1)
  rw [h1, TensorProduct.smul_tmul']

end CocycleRingCopy

/-- Exact necessary and sufficient characterization of when `MoerdijkBialg R μ X Ω` satisfies the
unmodified free $\Omega$-cocycle bialgebra universal property over a commutative ring `R`:
either `X` is empty, or `0` is the unique root of `c * (1 + μ * c) = 0` in `R`. -/
theorem freecocycle_bialgebra_iff.{uR, uH'} (R : Type uR) [CommRing R] (μ : R) (Ω X : Type*) :
    IsFreeCocycleBialgebra.{max uR uH'} R μ Ω X (MoerdijkBialg R μ X Ω) (jX R μ) ↔
      IsEmpty X ∨ ∀ c : R, c * (1 + μ * c) = 0 → c = 0 := by
  constructor
  · rintro ⟨_, hfree⟩
    by_cases hX : IsEmpty X
    · exact Or.inl hX
    · right
      rw [not_isEmpty_iff] at hX
      obtain ⟨x₀⟩ := hX
      intro c hc
      let f : X → CocycleRingCopy.{uR, uH'} R := fun _ ↦ ⟨⟨c⟩⟩
      have hf : ∀ x : X, Coalgebra.comul (R := R) (f x) =
          1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + μ • (f x ⊗ₜ[R] f x) := by
        intro _
        have hfc : (⟨⟨c⟩⟩ : CocycleRingCopy.{uR, uH'} R) = c • (1 : CocycleRingCopy R) :=
          CocycleRingCopy.ext (mul_one c).symm
        change Coalgebra.comul (R := R) (⟨⟨c⟩⟩ : CocycleRingCopy.{uR, uH'} R) =
          1 ⊗ₜ[R] (⟨⟨c⟩⟩ : CocycleRingCopy.{uR, uH'} R) +
            (⟨⟨c⟩⟩ : CocycleRingCopy.{uR, uH'} R) ⊗ₜ[R] 1 +
            μ • ((⟨⟨c⟩⟩ : CocycleRingCopy.{uR, uH'} R) ⊗ₜ[R]
              (⟨⟨c⟩⟩ : CocycleRingCopy.{uR, uH'} R))
        rw [CocycleRingCopy.comul_mk, hfc]
        simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
        rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← add_smul, ← add_smul,
          show c + c + μ * (c * c) = c + c * (1 + μ * c) by ring, hc, add_zero]
      obtain ⟨φ, hφ, _⟩ := hfree f hf
      have hε : Coalgebra.counit (R := R) (φ (jX R μ x₀)) =
          Coalgebra.counit (R := R) (jX R μ x₀) :=
        CoalgHomClass.counit_comp_apply φ (jX R μ x₀)
      rw [hφ x₀, counit_jX] at hε
      exact hε
  · rintro (hX | hc)
    · refine ⟨inferInstance, fun f hf ↦ ?_⟩
      have hc0 : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0 := fun x ↦ (hX.false x).elim
      exact (freecocycle_bialgebra_of_counit_zero R μ Ω X).2 f hf hc0
    · refine ⟨inferInstance, fun f hf ↦ ?_⟩
      have hc0 : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0 := fun x ↦
        hc _ (counit_eq_zero_mul_add_one (f x) (hf x))
      exact (freecocycle_bialgebra_of_counit_zero R μ Ω X).2 f hf hc0

/-- Same-universe specialization of `freecocycle_bialgebra_iff` when target cocycle bialgebras lie
in the universe of `R`. -/
theorem freecocycle_bialgebra_iff_self.{uR} (R : Type uR) [CommRing R] (μ : R) (Ω X : Type*) :
    IsFreeCocycleBialgebra.{uR} R μ Ω X (MoerdijkBialg R μ X Ω) (jX R μ) ↔
      IsEmpty X ∨ ∀ c : R, c * (1 + μ * c) = 0 → c = 0 :=
  freecocycle_bialgebra_iff.{uR, uR} R μ Ω X

/-- Explicit counterexample to the unmodified `μ ≠ 0` free cocycle bialgebra claim: over `ℤ` at
`μ = 1` with `X = PUnit` and `Ω = PUnit`, sending the generator to `-1` in `ℤ` satisfies
`Δ(-1) = 1 ⊗ (-1) + (-1) ⊗ 1 + 1 • ((-1) ⊗ (-1))`, yet has counit `-1 ≠ 0`, obstructing any
bialgebra morphism out of `MoerdijkBialg ℤ 1 PUnit PUnit`. -/
theorem counterexample_freecocycle_bialgebra_nonzero :
    ¬ IsFreeCocycleBialgebra.{0} ℤ (1 : ℤ) PUnit PUnit (MoerdijkBialg ℤ 1 PUnit PUnit)
        (jX ℤ 1) := by
  rintro ⟨_, hfree⟩
  let _ : OperatedAlgebra ℤ PUnit ℤ := ⟨fun _ ↦ 0⟩
  let _ : IsCocycleBialgebra ℤ PUnit ℤ := ⟨fun _ ↦ isSymmetricOneCocycle_zero⟩
  let f : PUnit → ℤ := fun _ ↦ (-1 : ℤ)
  have hf : ∀ x : PUnit, Coalgebra.comul (R := ℤ) (f x) =
      1 ⊗ₜ[ℤ] f x + f x ⊗ₜ[ℤ] 1 + (1 : ℤ) • (f x ⊗ₜ[ℤ] f x) := by
    intro _
    change Coalgebra.comul (R := ℤ) (-1 : ℤ) =
      1 ⊗ₜ[ℤ] (-1 : ℤ) + (-1 : ℤ) ⊗ₜ[ℤ] 1 + (1 : ℤ) • ((-1 : ℤ) ⊗ₜ[ℤ] (-1 : ℤ))
    simp only [map_neg, Bialgebra.comul_one, Algebra.TensorProduct.one_def, one_smul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_neg]
    abel
  obtain ⟨φ, hφ, _⟩ := hfree f hf
  have hε : Coalgebra.counit (R := ℤ) (φ (jX ℤ 1 PUnit.unit)) =
      Coalgebra.counit (R := ℤ) (jX ℤ 1 PUnit.unit) :=
    CoalgHomClass.counit_comp_apply φ (jX ℤ 1 PUnit.unit)
  rw [hφ PUnit.unit, counit_jX] at hε
  change (-1 : ℤ) = 0 at hε
  omega

/-- Unconditional freeness at `μ = 0`: `MoerdijkBialg R 0 X Ω` is the free $\Omega$-cocycle
bialgebra on `X` over every commutative ring `R`. -/
theorem freecocycle_bialgebra_zero.{uH'} (R : Type*) [CommRing R] (Ω X : Type*) :
    IsFreeCocycleBialgebra.{uH'} R (0 : R) Ω X (MoerdijkBialg R (0 : R) X Ω) (jX R 0) := by
  refine ⟨inferInstance, fun f hf ↦ ?_⟩
  have hcounit : ∀ x : X, Coalgebra.counit (R := R) (f x) = 0 := fun x ↦ by
    have hc := counit_eq_zero_mul_add_one (f x) (hf x)
    simpa only [zero_mul, add_zero, mul_one] using hc
  exact (freecocycle_bialgebra_of_counit_zero R (0 : R) Ω X).2 f hf hcounit

/-- Unconditional freeness at `μ = 0`: `MoerdijkBialg R 0 X Ω` equipped with its connected graded
antipode (`instHopfAlgebraMoerdijkZero`) is the free $\Omega$-cocycle Hopf algebra on `X`. -/
theorem freecocycle_hopfAlgebra.{uH'} (R : Type*) [CommRing R] (Ω X : Type*) :
    IsFreeCocycleHopfAlgebra.{uH'} R Ω X (MoerdijkBialg R (0 : R) X Ω) (jX R 0) := by
  refine ⟨inferInstance, fun f hf ↦ ?_⟩
  have hf' : ∀ x : X, Coalgebra.comul (R := R) (f x) =
      1 ⊗ₜ[R] f x + f x ⊗ₜ[R] 1 + (0 : R) • (f x ⊗ₜ[R] f x) := fun x ↦ by
    rw [zero_smul, add_zero]
    exact hf x
  exact (freecocycle_bialgebra_zero.{uH'} R Ω X).2 f hf'

end Characterization

/-! ### 4. Initial Objects and Undecorated Specializations -/

section InitialObjects

/-- When `X` is empty, `MoerdijkBialg R μ X Ω` is the initial object in the category of
$\Omega$-cocycle `R`-bialgebras for every parameter `μ : R`. -/
theorem initial_cocycleBialgebra.{uH'} (R : Type*) [CommRing R] (μ : R) (X Ω : Type*)
    [IsEmpty X] :
    ∀ (H' : Type uH') [Semiring H'] [Bialgebra R H'] [OperatedAlgebra R Ω H']
      [IsCocycleBialgebra R Ω H'],
      Nonempty (Unique (OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) H')) := by
  intro H' _ _ _ _
  refine ⟨⟨⟨liftCocycleBialg R μ (fun x ↦ (IsEmpty.false x).elim)
      (fun x ↦ (IsEmpty.false x).elim) (fun x ↦ (IsEmpty.false x).elim)⟩, fun φ ↦ ?_⟩⟩
  exact liftCocycleBialg_unique R μ (fun x ↦ (IsEmpty.false x).elim) _ _ φ
    (fun x ↦ (IsEmpty.false x).elim)

/-- When `X` is empty and `μ = 0`, `MoerdijkBialg R 0 X Ω` is the initial object in the category
of $\Omega$-cocycle `R`-Hopf algebras. -/
theorem initial_cocycleHopfAlgebra.{uH'} (R : Type*) [CommRing R] (X Ω : Type*) [IsEmpty X] :
    ∀ (H' : Type uH') [Ring H'] [HopfAlgebra R H'] [OperatedAlgebra R Ω H']
      [IsCocycleHopfAlgebra R Ω H'],
      Nonempty (Unique (OperatedBialgHom R Ω (MoerdijkBialg R (0 : R) X Ω) H')) := by
  intro H' _ _ _ _
  exact initial_cocycleBialgebra R (0 : R) X Ω H'

/-- When `X` is empty, the homogeneous weight submodules `weightSubmodule R μ X Ω` make
`MoerdijkBialg R μ X Ω` a connected $\mathbb{N}$-graded `R`-bialgebra for every parameter `μ : R`.
-/
theorem isConnectedGraded_weightSubmodule_of_isEmpty (R : Type*) [CommRing R] (μ : R)
    (X Ω : Type*) [IsEmpty X] :
    Bialgebra.IsConnectedGraded R (weightSubmodule R μ X Ω) where
  grade_zero_le_range := (weightSubmodule_zero_eq_range R μ X Ω).le
  counit_eq_zero_of_mem_pos := by
    intro n hn x hx
    rw [weightSubmodule_eq_span] at hx
    refine Submodule.span_induction ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
    rintro _ ⟨F, hFn, rfl⟩
    have hFne : F ≠ 1 := by
      intro hF1
      rw [hF1, DecoratedForest.weight_one] at hFn
      omega
    exact counit_basisForest_of_ne_one hFne
  comul_mem_antidiagonal := by
    intro n x hx
    rw [weightSubmodule_eq_span] at hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
    rintro _ ⟨F, hFn, rfl⟩
    rw [comul_basisForest_eq_sum]
    refine sum_mem fun IJ hIJ ↦ ?_
    have hmem := (Finset.mem_filter.mp hIJ).2
    have hxV : xVertices F = ∅ := by
      ext v
      simp only [mem_xVertices_iff, Finset.notMem_empty, iff_false]
      intro hleft
      cases hdec : forestVertexDecor F v with
      | inl x => exact IsEmpty.false x
      | inr ω => simp [hdec] at hleft
    have hinter : IJ.1 ∩ IJ.2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hvx := hmem.2 hv
      rw [hxV] at hvx
      exact Finset.notMem_empty v hvx
    let i : ℕ := (inducedSubforest F IJ.1).weight
    let j : ℕ := (inducedSubforest F IJ.2).weight
    have hij : (i, j) ∈ Finset.antidiagonal n := by
      rw [Finset.mem_antidiagonal]
      dsimp only [i, j]
      have hcard := Finset.card_union_add_card_inter IJ.1 IJ.2
      rw [hmem.1, hinter, Finset.card_empty, add_zero, Finset.card_univ, Fintype.card_fin] at hcard
      rw [weight_inducedSubforest, weight_inducedSubforest, ← hcard, hFn]
    refine Submodule.smul_mem _ _ <|
      (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
          LinearMap.range (TensorProduct.map (weightSubmodule R μ X Ω kl.1).subtype
            (weightSubmodule R μ X Ω kl.2).subtype))
        (fun _ _ ↦ zero_le) hij) ?_
    exact ⟨⟨basisForest R μ (inducedSubforest F IJ.1),
        basisForest_mem_weightSubmodule R μ (inducedSubforest F IJ.1)⟩ ⊗ₜ[R]
      ⟨basisForest R μ (inducedSubforest F IJ.2),
        basisForest_mem_weightSubmodule R μ (inducedSubforest F IJ.2)⟩, rfl⟩

/-- Canonical connected graded `R`-Hopf algebra structure on `MoerdijkBialg R μ X Ω` for any
parameter `μ : R` when `X` is empty. Kept as a `def` to avoid typeclass diamonds with
`instHopfAlgebraMoerdijkZero` at `μ = 0`. -/
@[expose, instance_reducible]
noncomputable def hopfAlgebraOfIsEmpty (R : Type*) [CommRing R] (μ : R) (X Ω : Type*)
    [IsEmpty X] : HopfAlgebra R (MoerdijkBialg R μ X Ω) :=
  let _ := isConnectedGraded_weightSubmodule_of_isEmpty R μ X Ω
  Bialgebra.hopfAlgebraOfConnectedGraded (weightSubmodule R μ X Ω)

/-- `hopfAlgebraOfIsEmpty` extends `instBialgebraMoerdijkBialg`. -/
theorem hopfAlgebraOfIsEmpty_toBialgebra (R : Type*) [CommRing R] (μ : R) (X Ω : Type*)
    [IsEmpty X] :
    (hopfAlgebraOfIsEmpty R μ X Ω).toBialgebra = instBialgebraMoerdijkBialg R μ X Ω :=
  rfl

/-- When `X` is empty, `MoerdijkBialg R μ X Ω` equipped with `hopfAlgebraOfIsEmpty` is an
$\Omega$-cocycle Hopf algebra and is initial in the category of $\Omega$-cocycle `R`-Hopf algebras
for every parameter `μ : R`. -/
theorem initial_cocycleHopfAlgebra_of_isEmpty.{uH'} (R : Type*) [CommRing R] (μ : R)
    (X Ω : Type*) [IsEmpty X] :
    let _ : HopfAlgebra R (MoerdijkBialg R μ X Ω) := hopfAlgebraOfIsEmpty R μ X Ω
    IsCocycleHopfAlgebra R Ω (MoerdijkBialg R μ X Ω) ∧
      ∀ (H' : Type uH') [Ring H'] [HopfAlgebra R H'] [OperatedAlgebra R Ω H']
        [IsCocycleHopfAlgebra R Ω H'],
        Nonempty (Unique (OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) H')) := by
  let _ : HopfAlgebra R (MoerdijkBialg R μ X Ω) := hopfAlgebraOfIsEmpty R μ X Ω
  exact ⟨instIsCocycleBialgebraMoerdijkBialg R μ X Ω,
    fun H' _ _ _ _ ↦ initial_cocycleBialgebra R μ X Ω H'⟩

/-- Undecorated initiality for bialgebras: when `X` is empty and `Ω` is a singleton,
`MoerdijkBialg R μ X Ω` with single operator `graftOp R μ default` has a unique bialgebra
homomorphism intertwining `P` into any `R`-bialgebra `H'` equipped with a symmetric 1-cocycle
operator `P`. -/
theorem initial_undecorated_cocycleBialgebra.{uH'} (R : Type*) [CommRing R] (μ : R)
    (X Ω : Type*) [IsEmpty X] [Unique Ω] :
    ∀ (H' : Type uH') [Semiring H'] [Bialgebra R H'] (P : H' →ₗ[R] H'),
      IsSymmetricOneCocycle P →
      ∃! φ : MoerdijkBialg R μ X Ω →ₐc[R] H',
        ∀ a : MoerdijkBialg R μ X Ω, φ (graftOp R μ default a) = P (φ a) := by
  intro H' _ _ P hP
  let _ : OperatedAlgebra R Ω H' := ⟨fun _ ↦ P⟩
  let _ : IsCocycleBialgebra R Ω H' := ⟨fun _ ↦ hP⟩
  obtain ⟨u⟩ := initial_cocycleBialgebra R μ X Ω H'
  refine ⟨u.default.toBialgHom, fun a ↦ u.default.map_op default a, fun ψ hψ ↦ ?_⟩
  let ψOp : OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) H' :=
    { toBialgHom := ψ
      map_op' ω a := by
        rw [Subsingleton.elim ω default]
        exact hψ a }
  exact congrArg OperatedBialgHom.toBialgHom (u.uniq ψOp)

/-- Undecorated initiality for Hopf algebras: when `X` is empty and `Ω` is a singleton,
`MoerdijkBialg R 0 X Ω` with single operator `graftOp R 0 default` has a unique bialgebra (hence
Hopf algebra) morphism intertwining `P` into any `R`-Hopf algebra `H'` equipped with a symmetric
1-cocycle operator `P`. -/
theorem initial_undecorated_cocycleHopfAlgebra.{uH'} (R : Type*) [CommRing R]
    (X Ω : Type*) [IsEmpty X] [Unique Ω] :
    ∀ (H' : Type uH') [Ring H'] [HopfAlgebra R H'] (P : H' →ₗ[R] H'),
      IsSymmetricOneCocycle P →
      ∃! φ : MoerdijkBialg R (0 : R) X Ω →ₐc[R] H',
        ∀ a : MoerdijkBialg R (0 : R) X Ω, φ (graftOp R (0 : R) default a) = P (φ a) := by
  intro H' _ _ P hP
  exact initial_undecorated_cocycleBialgebra R (0 : R) X Ω H' P hP

/-- Undecorated initiality for Hopf algebras with arbitrary deformation parameter `μ : R` when `X`
is empty and `Ω` is a singleton, using `hopfAlgebraOfIsEmpty`. -/
theorem initial_undecorated_cocycleHopfAlgebra_of_isEmpty.{uH'} (R : Type*) [CommRing R] (μ : R)
    (X Ω : Type*) [IsEmpty X] [Unique Ω] :
    let _ : HopfAlgebra R (MoerdijkBialg R μ X Ω) := hopfAlgebraOfIsEmpty R μ X Ω
    IsCocycleHopfAlgebra R Ω (MoerdijkBialg R μ X Ω) ∧
      ∀ (H' : Type uH') [Ring H'] [HopfAlgebra R H'] (P : H' →ₗ[R] H'),
        IsSymmetricOneCocycle P →
        ∃! φ : MoerdijkBialg R μ X Ω →ₐc[R] H',
          ∀ a : MoerdijkBialg R μ X Ω, φ (graftOp R μ default a) = P (φ a) := by
  let _ : HopfAlgebra R (MoerdijkBialg R μ X Ω) := hopfAlgebraOfIsEmpty R μ X Ω
  exact ⟨instIsCocycleBialgebraMoerdijkBialg R μ X Ω,
    fun H' _ _ P hP ↦ initial_undecorated_cocycleBialgebra R μ X Ω H' P hP⟩

end InitialObjects

/-! ### 5. Scaling Morphism $\phi_s$ and Bijectivity Criterion -/

section ScalingMorphism

/-- Scaling morphism $\phi_s : \mathcal{H}_{\mathrm{RT}}(X, \Omega)_\mu \to
\mathcal{H}_{\mathrm{RT}}(X, \Omega)_{s\mu}$ of $\Omega$-cocycle `R`-bialgebras sending
$\bullet_x \mapsto s \bullet_x$. Constructed over any commutative semiring `R`. -/
noncomputable def phiScale (R : Type*) [CommSemiring R] (s μ : R) (X Ω : Type*) :
    OperatedBialgHom R Ω (MoerdijkBialg R μ X Ω) (MoerdijkBialg R (s * μ) X Ω) :=
  mkOperatedBialgHom R μ (fun x ↦ s • jX R (s * μ) x)
    (fun x ↦ by
      rw [map_smul, comul_jX]
      simp only [smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
      rw [show s * (s * μ) = μ * (s * s) by ring]
      abel)
    (fun x ↦ by rw [map_smul, counit_jX, smul_zero])
    (fun ω h ↦ counit_graftOp ω h)

/-- Action of `phiScale R s μ X Ω` on generators `jX R μ x`. -/
@[simp, grind =]
theorem phiScale_jX (R : Type*) [CommSemiring R] (s μ : R) {X Ω : Type*} (x : X) :
    phiScale R s μ X Ω (jX R μ x) = s • jX R (s * μ) x := by
  change (freeOperatedAlgebraEquiv R μ X Ω (MoerdijkBialg R (s * μ) X Ω)).symm
      (fun y ↦ s • jX R (s * μ) y) (jX R μ x) =
    s • jX R (s * μ) x
  simp

/-- Action of `phiScale R s μ X Ω` commutes with `graftOp`. -/
@[simp, grind =]
theorem phiScale_graftOp (R : Type*) [CommSemiring R] (s μ : R) {X Ω : Type*} (ω : Ω)
    (a : MoerdijkBialg R μ X Ω) :
    phiScale R s μ X Ω (graftOp R μ ω a) = graftOp R (s * μ) ω (phiScale R s μ X Ω a) :=
  (phiScale R s μ X Ω).map_op ω a

/-- Explicit action of `phiScale R s μ X Ω` on decorated forest basis elements:
$\phi_s(F) = s^{d_X(F)} F$. -/
@[simp, grind =]
theorem phiScale_basisForest (R : Type*) [CommSemiring R] (s μ : R) {X Ω : Type*}
    (F : DecoratedForest X Ω) :
    phiScale R s μ X Ω (basisForest R μ F) = s ^ F.numXLeaves • basisForest R (s * μ) F := by
  induction F using DecoratedForest.operated_induction with
  | one =>
    rw [basisForest_one, map_one, DecoratedForest.numXLeaves_one, pow_zero, one_smul,
      basisForest_one]
  | leafX x =>
    rw [← jX_def, phiScale_jX, DecoratedForest.numXLeaves_leafXForest, pow_one, jX_def]
  | graft ω F ih =>
    rw [← graftOp_basisForest, phiScale_graftOp, ih, map_smul, graftOp_basisForest,
      DecoratedForest.numXLeaves_graftForest]
  | mul F₁ F₂ ih₁ ih₂ =>
    rw [basisForest_mul, map_mul, ih₁, ih₂, smul_mul_smul_comm, ← pow_add,
      ← DecoratedForest.numXLeaves_mul, ← basisForest_mul]

private theorem numXLeaves_eq_zero_of_isEmpty {X Ω : Type*} [IsEmpty X]
    (F : DecoratedForest X Ω) : F.numXLeaves = 0 := by
  induction F using DecoratedForest.operated_induction with
  | one => rfl
  | leafX x => exact (IsEmpty.false x).elim
  | graft ω F ih => rw [DecoratedForest.numXLeaves_graftForest, ih]
  | mul F₁ F₂ ih₁ ih₂ => rw [DecoratedForest.numXLeaves_mul, ih₁, ih₂, zero_add]

/-- When `X` is empty, `phiScale R s μ X Ω` is an $\Omega$-operated bialgebra equivalence for every
scalar `s : R`. -/
noncomputable def phiScaleEquivOfIsEmpty (R : Type*) [CommSemiring R] (s μ : R) (X Ω : Type*)
    [IsEmpty X] :
    OperatedBialgEquiv R Ω (MoerdijkBialg R μ X Ω) (MoerdijkBialg R (s * μ) X Ω) :=
  let g : OperatedBialgHom R Ω (MoerdijkBialg R (s * μ) X Ω) (MoerdijkBialg R μ X Ω) :=
    mkOperatedBialgHom R (s * μ) (fun x ↦ (IsEmpty.false x).elim)
      (fun x ↦ (IsEmpty.false x).elim) (fun x ↦ (IsEmpty.false x).elim)
      (fun ω h ↦ counit_graftOp ω h)
  OperatedBialgEquiv.ofOperatedBialgHom (phiScale R s μ X Ω) g
    (operatedBialgHom_ext_jX fun x ↦ (IsEmpty.false x).elim)
    (operatedBialgHom_ext_jX fun x ↦ (IsEmpty.false x).elim)

/-- Forward evaluation of `phiScaleEquivOfIsEmpty` agrees with `phiScale`. -/
@[simp, grind =]
theorem phiScaleEquivOfIsEmpty_apply (R : Type*) [CommSemiring R] (s μ : R) (X Ω : Type*)
    [IsEmpty X] (a : MoerdijkBialg R μ X Ω) :
    phiScaleEquivOfIsEmpty R s μ X Ω a = phiScale R s μ X Ω a := by
  dsimp only [phiScaleEquivOfIsEmpty]
  exact OperatedBialgEquiv.ofOperatedBialgHom_apply _ _ _ _ a

/-- Inverse evaluation of `phiScaleEquivOfIsEmpty` maps `basisForest R (s * μ) F` to
`basisForest R μ F`. -/
@[simp, grind =]
theorem phiScaleEquivOfIsEmpty_symm_basisForest (R : Type*) [CommSemiring R] (s μ : R)
    {X Ω : Type*} [IsEmpty X] (F : DecoratedForest X Ω) :
    (phiScaleEquivOfIsEmpty R s μ X Ω).symm (basisForest R (s * μ) F) = basisForest R μ F := by
  refine EquivLike.injective (phiScaleEquivOfIsEmpty R s μ X Ω) ?_
  rw [OperatedBialgEquiv.apply_symm_apply, phiScaleEquivOfIsEmpty_apply, phiScale_basisForest,
    numXLeaves_eq_zero_of_isEmpty F, pow_zero, one_smul]

/-- When `u : Rˣ` is a unit, `phiScale R (u : R) μ X Ω` is an $\Omega$-operated bialgebra
equivalence with explicit inverse sending $\bullet_x \mapsto u^{-1} \bullet_x$. -/
noncomputable def phiScaleEquivOfIsUnit (R : Type*) [CommSemiring R] (u : Rˣ) (μ : R)
    (X Ω : Type*) :
    OperatedBialgEquiv R Ω (MoerdijkBialg R μ X Ω) (MoerdijkBialg R ((u : R) * μ) X Ω) :=
  let uinv : R := (u⁻¹ : Rˣ)
  let g : OperatedBialgHom R Ω (MoerdijkBialg R ((u : R) * μ) X Ω) (MoerdijkBialg R μ X Ω) :=
    mkOperatedBialgHom R ((u : R) * μ) (fun x ↦ uinv • jX R μ x)
      (fun x ↦ by
        have hu : (u : R) * uinv = 1 := u.mul_inv
        rw [map_smul, comul_jX]
        simp only [smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
        rw [show uinv * μ = ((u : R) * μ) * (uinv * uinv) by
          calc uinv * μ = ((u : R) * uinv) * (uinv * μ) := by rw [hu, one_mul]
            _ = ((u : R) * μ) * (uinv * uinv) := by ring]
        abel)
      (fun x ↦ by rw [map_smul, counit_jX, smul_zero])
      (fun ω h ↦ counit_graftOp ω h)
  have hg_jX : ∀ x : X, g (jX R ((u : R) * μ) x) = uinv • jX R μ x := fun x ↦ by
    change (freeOperatedAlgebraEquiv R ((u : R) * μ) X Ω (MoerdijkBialg R μ X Ω)).symm
        (fun y ↦ uinv • jX R μ y) (jX R ((u : R) * μ) x) =
      uinv • jX R μ x
    simp
  OperatedBialgEquiv.ofOperatedBialgHom (phiScale R (u : R) μ X Ω) g
    (operatedBialgHom_ext_jX fun x ↦ by
      rw [OperatedBialgHom.comp_apply, hg_jX, map_smul, phiScale_jX, smul_smul,
        u.inv_mul, one_smul, OperatedBialgHom.id_apply])
    (operatedBialgHom_ext_jX fun x ↦ by
      rw [OperatedBialgHom.comp_apply, phiScale_jX, map_smul, hg_jX, smul_smul,
        u.mul_inv, one_smul, OperatedBialgHom.id_apply])

/-- Forward evaluation of `phiScaleEquivOfIsUnit` agrees with `phiScale`. -/
@[simp, grind =]
theorem phiScaleEquivOfIsUnit_apply (R : Type*) [CommSemiring R] (u : Rˣ) (μ : R)
    {X Ω : Type*} (a : MoerdijkBialg R μ X Ω) :
    phiScaleEquivOfIsUnit R u μ X Ω a = phiScale R (u : R) μ X Ω a := by
  dsimp only [phiScaleEquivOfIsUnit]
  exact OperatedBialgEquiv.ofOperatedBialgHom_apply _ _ _ _ a

/-- Inverse evaluation of `phiScaleEquivOfIsUnit` on a generator `jX R ((u : R) * μ) x`. -/
@[simp, grind =]
theorem phiScaleEquivOfIsUnit_symm_jX (R : Type*) [CommSemiring R] (u : Rˣ) (μ : R)
    {X Ω : Type*} (x : X) :
    (phiScaleEquivOfIsUnit R u μ X Ω).symm (jX R ((u : R) * μ) x) =
      ((u⁻¹ : Rˣ) : R) • jX R μ x := by
  refine EquivLike.injective (phiScaleEquivOfIsUnit R u μ X Ω) ?_
  rw [OperatedBialgEquiv.apply_symm_apply, phiScaleEquivOfIsUnit_apply, map_smul, phiScale_jX,
    smul_smul, u.inv_mul, one_smul]

/-- Inverse evaluation of `phiScaleEquivOfIsUnit` on a forest basis element matches the
$u^{-1}$-scaling formula `(u⁻¹ : R) ^ F.numXLeaves • basisForest R μ F`. -/
@[simp, grind =]
theorem phiScaleEquivOfIsUnit_symm_basisForest (R : Type*) [CommSemiring R] (u : Rˣ) (μ : R)
    {X Ω : Type*} (F : DecoratedForest X Ω) :
    (phiScaleEquivOfIsUnit R u μ X Ω).symm (basisForest R ((u : R) * μ) F) =
      ((u⁻¹ : Rˣ) : R) ^ F.numXLeaves • basisForest R μ F := by
  refine EquivLike.injective (phiScaleEquivOfIsUnit R u μ X Ω) ?_
  rw [OperatedBialgEquiv.apply_symm_apply, phiScaleEquivOfIsUnit_apply, map_smul,
    phiScale_basisForest, smul_smul, ← mul_pow, u.inv_mul, one_pow, one_smul]

/-- Exact bijectivity criterion for the scaling morphism `phiScale R s μ X Ω`: it is bijective
(and in fact an $\Omega$-operated bialgebra equivalence) if and only if `X` is empty or `s` is a
unit in `R`. -/
theorem bijective_phiScale_iff (R : Type*) [CommSemiring R] (s μ : R) (X Ω : Type*) :
    Function.Bijective (phiScale R s μ X Ω) ↔ IsEmpty X ∨ IsUnit s := by
  constructor
  · intro hbij
    by_cases hX : IsEmpty X
    · exact Or.inl hX
    · right
      rw [not_isEmpty_iff] at hX
      obtain ⟨x₀⟩ := hX
      obtain ⟨a, ha⟩ := hbij.surjective (jX R (s * μ) (Ω := Ω) x₀)
      have hcoeff :
          coeffForest R (s * μ) (leafXForest (Ω := Ω) x₀) ∘ₗ
            (phiScale R s μ X Ω).toBialgHom.toLinearMap =
            s • coeffForest R μ (leafXForest (Ω := Ω) x₀) := by
        refine MoerdijkBialg.linearMap_ext fun F ↦ ?_
        change coeffForest R (s * μ) (leafXForest x₀) (phiScale R s μ X Ω (basisForest R μ F)) =
          s * coeffForest R μ (leafXForest x₀) (basisForest R μ F)
        rw [phiScale_basisForest, map_smul, smul_eq_mul]
        by_cases hF : F = leafXForest x₀
        · subst hF
          simp
        · rw [coeffForest_basisForest_of_ne R (s * μ) (Ne.symm hF),
            coeffForest_basisForest_of_ne R μ (Ne.symm hF), mul_zero, mul_zero]
      have heval := LinearMap.congr_fun hcoeff a
      change coeffForest R (s * μ) (leafXForest x₀) (phiScale R s μ X Ω a) =
        s * coeffForest R μ (leafXForest x₀) a at heval
      rw [ha, jX_def, coeffForest_basisForest_self] at heval
      exact ⟨⟨s, coeffForest R μ (leafXForest x₀) a, heval.symm,
        mul_comm s _ ▸ heval.symm⟩, rfl⟩
  · rintro (hX | ⟨u, rfl⟩)
    · have _ : IsEmpty X := hX
      exact (phiScaleEquivOfIsEmpty R s μ X Ω).toEquiv.bijective
    · exact (phiScaleEquivOfIsUnit R u μ X Ω).toEquiv.bijective

/-- Explicit counterexample to the unrestricted `IsUnit s` necessity claim when `X` is empty: over
`ℤ` at `s = 0`, `μ = 0`, `X = PEmpty`, `Ω = PUnit`, `0` is not a unit in `ℤ`, yet
`phiScale ℤ 0 0 PEmpty PUnit` is bijective and yields an $\Omega$-operated bialgebra equivalence. -/
theorem counterexample_remark_phiScale_isEmpty :
    ¬ IsUnit (0 : ℤ) ∧
      Function.Bijective (phiScale ℤ (0 : ℤ) 0 (PEmpty : Type) (PUnit : Type)) ∧
      Nonempty (OperatedBialgEquiv ℤ (PUnit : Type)
        (MoerdijkBialg ℤ (0 : ℤ) (PEmpty : Type) (PUnit : Type))
        (MoerdijkBialg ℤ (0 : ℤ) (PEmpty : Type) (PUnit : Type))) :=
  ⟨not_isUnit_zero,
    (bijective_phiScale_iff ℤ (0 : ℤ) 0 (PEmpty : Type) (PUnit : Type)).mpr (Or.inl inferInstance),
    ⟨phiScaleEquivOfIsEmpty ℤ (0 : ℤ) 0 (PEmpty : Type) (PUnit : Type)⟩⟩

end ScalingMorphism

end Papers.arxiv_2508_18658
