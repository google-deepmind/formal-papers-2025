module

/- Source paper attribution (adapted work):
   Adapted from: Mykola Khrypchenko, "Totally compatible structures on the
   radical of an incidence algebra", arXiv:2512.24881 (v4),
   https://arxiv.org/abs/2512.24881 (JoNAS 1(1), 2026, jonas:17219,
   DOI: 10.46298/jonas.17219). Copyright (c) 2026 Mykola Khrypchenko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source paper; no endorsement by the original
   author or licensor is implied.
-/

public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Papers.arxiv_2512_24881.CentroidProper
public import Papers.arxiv_2512_24881.Classification
public import Papers.arxiv_2512_24881.YPosets

/-!
# Properness Criterion and Benchmark Poset Examples for Totally Compatible Structures

Sufficient combinatorial criterion for every totally compatible bilinear structure on the Jacobson
radical $(J(I(X, K)), \cdot)$ of a finite incidence algebra to be proper, together with the
strictly upper triangular matrix algebra specialization $UT_n(K)$ and complete case analyses on
finite linear orders (in particular $\mathrm{Fin}\,4$) and the branching benchmark posets `YPoset6`,
`YPoset5`, and `YPoset4` over an arbitrary field $K$ (formalized under standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` inside `namespace Papers.arxiv_2512_24881`):

1. **Sufficient combinatorial criterion and linear-order instantiation** (Section 5.2,
   Proposition 5.13 & Remark 5.14):
   whenever outer-pair $\sim$-equivalence implies triple $\approx$-equivalence on $X^3_<$
   ($(x, z) \sim (u, w) \implies (x, y, z) \approx (u, v, w)$), every totally compatible structure
   on $(J(I(X, K)), \cdot)$ is proper
   (`forall_isTotallyCompatibleStructure_isProper_of_outerPair_imp_chained`). This holds on every
   finite linear order (`outerPair_imp_chained_of_linearOrder`,
   `forall_isTotallyCompatibleStructure_isProper_of_linearOrder`) and in particular on `Fin 4`
   (`outerPair_imp_chained_fin_four`, `forall_isTotallyCompatibleStructure_isProper_fin_four`),
   whereas standard multiplication $\cdot$ on $J(I(\mathrm{Fin}\,4, K))$ is not annihilator-valued
   (`not_isAnnihilatorValuedStructure_mul_fin_four`).
2. **Non-proper totally compatible structure on `YPoset6`** (Section 5.1 & Example 5.15):
   the eight strict triples of `YPoset6` (`card_strictTriple_yPoset6`) split into two distinct
   $\approx$-classes `yPoset6LeftClass` and `yPoset6RightClass`
   (`yPoset6LeftClass_ne_yPoset6RightClass`, `yPoset6_strictTripleQuot_dichotomy`). The
   left-branch class product `yPoset6NonProperMul` is a totally compatible structure on
   $(J(I(\mathrm{YPoset6}, K)), \cdot)$ (`isTotallyCompatibleStructure_yPoset6NonProperMul`) that
   is not proper (`not_isProperTotallyCompatibleStructure_yPoset6NonProperMul`), yielding
   `exists_isTotallyCompatibleStructure_not_isProper` and refuting decomposition into an
   annihilator-valued structure plus a linear combination of $\sim$-class products
   (`not_exists_annihilatorValued_add_span_pairClassMul_yPoset6NonProperMul`,
   `not_exists_annihilatorValued_add_finsum_pairClassMul_yPoset6NonProperMul`).
3. **Properness without the outer-pair condition on `YPoset5`** (Example 5.16):
   `YPoset5` has five strict triples (`card_strictTriple_yPoset5`) in two $\approx$-classes and
   refutes the outer-pair implication (`not_outerPair_imp_chained_yPoset5`), yet
   $\mathrm{Ann}(J) \subseteq J^2$ (`YPoset5.annihilator_le_squareSubmodule`) forces every totally
   compatible structure on $(J(I(\mathrm{YPoset5}, K)), \cdot)$ to be proper
   (`forall_isTotallyCompatibleStructure_isProper_yPoset5`), while not every totally compatible
   structure is annihilator-valued
   (`not_forall_isTotallyCompatibleStructure_isAnnihilatorValued_yPoset5`).
4. **Annihilator-valuedness and properness on `YPoset4`** (Example 5.17 & Remark 5.18):
   `YPoset4` has two strict triples (`card_strictTriple_yPoset4`), refutes the outer-pair
   implication (`not_outerPair_imp_chained_yPoset4`), and satisfies $\mathrm{Ann}(J) = J^2$
   (`YPoset4.annihilator_eq_squareSubmodule`); poset length $l(\mathrm{YPoset4}) = 2$ forces
   every totally compatible structure on $(J(I(\mathrm{YPoset4}, K)), \cdot)$ to be
   annihilator-valued and hence proper
   (`forall_isTotallyCompatibleStructure_isAnnihilatorValued_yPoset4`,
   `forall_isTotallyCompatibleStructure_isProper_of_posetLength_le_two`,
   `forall_isTotallyCompatibleStructure_isProper_yPoset4`).
5. **Strictly upper triangular matrix algebra $UT_n(K)$** (Section 3, Example 3.13(vii)):
   `strictlyUpperTriangularSubalgebra K n` realizes $UT_n(K)$ as the non-unital $K$-subalgebra of
   strictly upper triangular matrices in `Matrix (Fin n) (Fin n) K`, identified with
   $J(I(\mathrm{Fin}\,n, K))$ via the non-unital $K$-algebra isomorphism
   `jacobsonRadicalFinEquivStrictlyUpperTriangular K n`; transporting structures along this
   equivalence proves that every totally compatible structure on $UT_n(K)$ is proper
   (`forall_isTotallyCompatibleStructure_isProper_strictlyUpperTriangular`).

## Source correspondence & formalization notes

Adapted from Mykola Khrypchenko, *Totally compatible structures on the radical of an incidence
algebra*, `arXiv:2512.24881` (`Matching-R_I_X_K__-05.tex`), Section 3 (Example 3.13(vii)) and
Subsections 4.2, 5.1, and 5.2:
- Example 3.13(vii) (`Matching-R_I_X_K__-05.tex:456`): every totally compatible structure on
  $UT_n(K)$ (`strictlyUpperTriangularSubalgebra`) is proper
  (`forall_isTotallyCompatibleStructure_isProper_strictlyUpperTriangular`) via
  `jacobsonRadicalFinEquivStrictlyUpperTriangular`.
- `\label{proper-str-as-bl+lin-comb}` (Subsection 4.2): the concluding sentence omits the
  qualifier *proper* before "totally compatible structures on $(J(I(X, K)), \cdot)$", refuted on
  `YPoset6` by `yPoset6NonProperMul`
  (`not_exists_annihilatorValued_add_span_pairClassMul_yPoset6NonProperMul`,
  `not_exists_annihilatorValued_add_finsum_pairClassMul_yPoset6NonProperMul`).
- `\label{Y-poset-non-proper}` and `\label{Y-poset-proper}`
  (Subsection 5.2): the displayed enumerations of $X^3_<$ omit the transitive strict triples
  $(1, 3, 5)$ and $(1, 4, 6)$ (`card_strictTriple_yPoset6`, `card_strictTriple_yPoset5`,
  `mk_chainedSetoid_yPoset6_p135`, `mk_chainedSetoid_yPoset6_p146`,
  `mk_chainedSetoid_yPoset5_p135`); on `YPoset6`, $e_{13} *_{\mathcal{C}} e_{35} = e_{15} \ne 0$
  (`yPoset6NonProperMul_radBasis_p13_p35`, `yPoset6NonProperMul_radBasis_p13_p35_ne_zero`).
-/

public section

namespace Papers.arxiv_2512_24881

open Finset IncidenceAlgebra

/-! ### 1. Sufficient combinatorial condition for properness and linear-order instantiation -/

section AnnihilatorProperHelper
variable {K X : Type*} [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

private lemma isProper_of_isAnnihilatorValuedStructure
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hbl : NonAssocAlgebra.IsAnnihilatorValuedStructure K star) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star :=
  (NonAssocAlgebra.isProperTotallyCompatibleStructure_iff K).mpr
    ⟨0, star, NonAssocRing.isCentroidMap_zero, hbl, by simp⟩

end AnnihilatorProperHelper

section SufficientConditionFinite
variable {K X : Type*} [Field K] [PartialOrder X] [Finite X] [LocallyFiniteOrder X]
  [DecidableEq X]

/-- If outer-pair $\sim$-equivalence implies triple $\approx$-equivalence on $X^3_<$ for a finite
poset $X$ ($(x, z) \sim (u, w) \implies (x, y, z) \approx (u, v, w)$), then every totally
compatible structure on $(J(I(X, K)), \cdot)$ over a field $K$ is proper. -/
theorem forall_isTotallyCompatibleStructure_isProper_of_outerPair_imp_chained
    (h : ∀ t₁ t₂ : StrictTriple X,
      (StrictPair.chainSetoid X).r t₁.outerPair t₂.outerPair →
        (StrictTriple.chainedSetoid X).r t₁ t₂)
    (star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star := by
  classical
  obtain ⟨bl, α, hbl, -, hstar_eq⟩ := exists_annihilatorValued_add_finsum_tripleClassMul hstar
  let σ : StrictPair X → K := fun p ↦
    if hex : ∃ t : StrictTriple X, (StrictPair.chainSetoid X).r p t.outerPair then
      α (Quotient.mk (StrictTriple.chainedSetoid X) hex.choose)
    else 0
  have hσ : IsConstantOnChains σ := by
    rw [isConstantOnChains_iff_eq_of_equiv]
    intro p q hpq
    by_cases hexp : ∃ t : StrictTriple X, (StrictPair.chainSetoid X).r p t.outerPair
    · have hexq : ∃ t : StrictTriple X, (StrictPair.chainSetoid X).r q t.outerPair :=
        ⟨hexp.choose, (StrictPair.chainSetoid X).trans
          ((StrictPair.chainSetoid X).symm hpq) hexp.choose_spec⟩
      simp only [σ, hexp, hexq, ↓reduceDIte]
      have hout : (StrictPair.chainSetoid X).r hexp.choose.outerPair hexq.choose.outerPair :=
        (StrictPair.chainSetoid X).trans
          ((StrictPair.chainSetoid X).symm hexp.choose_spec)
          ((StrictPair.chainSetoid X).trans hpq hexq.choose_spec)
      exact congrArg α (Quotient.sound (h hexp.choose hexq.choose hout))
    · have hexq : ¬ ∃ t : StrictTriple X,
          (StrictPair.chainSetoid X).r q t.outerPair := fun ⟨t, hqt⟩ ↦
        hexp ⟨t, (StrictPair.chainSetoid X).trans hpq hqt⟩
      simp only [σ, hexp, hexq, ↓reduceDIte]
  have hσ_triple : ∀ {x y v : X} (hxy : x < y) (hyv : y < v),
      σ ⟨(x, v), hxy.trans hyv⟩ =
        α (Quotient.mk (StrictTriple.chainedSetoid X) ⟨(x, y, v), hxy, hyv⟩) := by
    intro x y v hxy hyv
    let t₀ : StrictTriple X := StrictTriple.mk' hxy hyv
    have ht₀_out : t₀.outerPair = ⟨(x, v), hxy.trans hyv⟩ := by
      rw [StrictTriple.outerPair_mk', StrictPair.mk'_def]
    have hex : ∃ t : StrictTriple X,
        (StrictPair.chainSetoid X).r ⟨(x, v), hxy.trans hyv⟩ t.outerPair :=
      ⟨t₀, by rw [ht₀_out]⟩
    simp only [σ, hex, ↓reduceDIte]
    have hout : (StrictPair.chainSetoid X).r hex.choose.outerPair t₀.outerPair := by
      rw [ht₀_out]; exact (StrictPair.chainSetoid X).symm hex.choose_spec
    have hch : Quotient.mk (StrictTriple.chainedSetoid X) hex.choose =
        Quotient.mk (StrictTriple.chainedSetoid X) ⟨(x, y, v), hxy, hyv⟩ := by
      rw [← StrictTriple.mk'_def hxy hyv]
      exact Quotient.sound (h hex.choose t₀ hout)
    exact congrArg α hch
  rw [isProperTotallyCompatibleStructure_jacobsonRadical_iff]
  refine ⟨σ, bl, hσ, hbl, fun x y u v hxy huv ↦ ?_⟩
  rw [hstar_eq, LinearMap.add_apply, LinearMap.add_apply,
    finsum_tripleClassMul_radBasis α hxy huv, add_comm]
  congr 1
  split_ifs with hyu
  · subst hyu
    rw [hσ_triple hxy huv]
  · rfl

end SufficientConditionFinite

section LinearOrderInstantiation

/-- On any linear order $X$, every two strict triples lie in a common chain and are therefore
$\approx$-equivalent; in particular, outer-pair $\sim$-equivalence implies triple
$\approx$-equivalence. -/
theorem outerPair_imp_chained_of_linearOrder {X : Type*} [LinearOrder X] :
    ∀ t₁ t₂ : StrictTriple X,
      (StrictPair.chainSetoid X).r t₁.outerPair t₂.outerPair →
        (StrictTriple.chainedSetoid X).r t₁ t₂ :=
  fun t₁ t₂ _ ↦
    StrictTriple.chainedSetoid_of_areChained
      ((StrictTriple.areChained_iff_isChain t₁ t₂).mpr fun a _ b _ _ ↦ le_total a b)

/-- Over any field $K$ and any finite linear order $X$ (in particular $X = \mathrm{Fin}\,n$, where
$I(X, K) \cong T_n(K)$ and $J(I(X, K)) \cong UT_n(K)$), every totally compatible structure on
$(J(I(X, K)), \cdot)$ is proper. -/
theorem forall_isTotallyCompatibleStructure_isProper_of_linearOrder
    {K X : Type*} [Field K] [LinearOrder X] [Finite X] [LocallyFiniteOrder X] [DecidableEq X]
    (star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star :=
  forall_isTotallyCompatibleStructure_isProper_of_outerPair_imp_chained
    outerPair_imp_chained_of_linearOrder star hstar

/-- On the four-element linear order `Fin 4` ($0 < 1 < 2 < 3$), any two strict triples with
$\sim$-equivalent outer pairs are $\approx$-equivalent. -/
theorem outerPair_imp_chained_fin_four :
    ∀ t₁ t₂ : StrictTriple (Fin 4),
      (StrictPair.chainSetoid (Fin 4)).r t₁.outerPair t₂.outerPair →
        (StrictTriple.chainedSetoid (Fin 4)).r t₁ t₂ :=
  outerPair_imp_chained_of_linearOrder

/-- Over any field $K$, every totally compatible structure on $(J(I(\mathrm{Fin}\,4, K)), \cdot)$
is proper. -/
theorem forall_isTotallyCompatibleStructure_isProper_fin_four (K : Type*) [Field K]
    (star : jacobsonRadical K (Fin 4) →ₗ[K] jacobsonRadical K (Fin 4) →ₗ[K]
      jacobsonRadical K (Fin 4))
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star :=
  forall_isTotallyCompatibleStructure_isProper_of_linearOrder star hstar

/-- Over any field $K$, standard multiplication $\cdot$ on $J(I(\mathrm{Fin}\,4, K))$ is not an
annihilator-valued structure, witnessing that proper totally compatible structures on
$(J(I(\mathrm{Fin}\,4, K)), \cdot)$ are strictly broader than annihilator-valued structures. -/
theorem not_isAnnihilatorValuedStructure_mul_fin_four (K : Type*) [Field K] :
    ¬ NonAssocAlgebra.IsAnnihilatorValuedStructure K
        (LinearMap.mul K (jacobsonRadical K (Fin 4))) := by
  intro hmul
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have hprod : (radBasis K h01 * radBasis K h12) * radBasis K h23 = radBasis K h03 := by simp
  have hzero : (radBasis K h01 * radBasis K h12) * radBasis K h23 = 0 := by
    simpa only [LinearMap.mul_apply'] using
      ((NonAssocAlgebra.isAnnihilatorValuedBilin_iff K).mp hmul.2
        (radBasis K h01) (radBasis K h12) (radBasis K h23)).1
  exact radBasis_ne_zero h03 (hprod ▸ hzero)

end LinearOrderInstantiation

/-! ### 2. Non-proper totally compatible structure on `YPoset6` -/

section YPoset6NonProper

/-- Left-branch $\approx$-equivalence class $\mathcal{C} = [(1, 2, 3)]_{\approx}$ in
`StrictTripleQuot YPoset6`, supported on the maximal chain $1 < 2 < 3 < 5$. -/
@[expose] def yPoset6LeftClass : StrictTripleQuot YPoset6 :=
  Quotient.mk (StrictTriple.chainedSetoid YPoset6)
    (StrictTriple.mk' (x := YPoset6.p1) (y := .p2) (z := .p3) (by decide) (by decide))

theorem yPoset6LeftClass_def :
    yPoset6LeftClass =
      Quotient.mk (StrictTriple.chainedSetoid YPoset6)
        (StrictTriple.mk' (x := YPoset6.p1) (y := .p2) (z := .p3)
          (by decide) (by decide)) := rfl

/-- Right-branch $\approx$-equivalence class $\mathcal{D} = [(1, 2, 4)]_{\approx}$ in
`StrictTripleQuot YPoset6`, supported on the maximal chain $1 < 2 < 4 < 6$. -/
@[expose] def yPoset6RightClass : StrictTripleQuot YPoset6 :=
  Quotient.mk (StrictTriple.chainedSetoid YPoset6)
    (StrictTriple.mk' (x := YPoset6.p1) (y := .p2) (z := .p4) (by decide) (by decide))

theorem yPoset6RightClass_def :
    yPoset6RightClass =
      Quotient.mk (StrictTriple.chainedSetoid YPoset6)
        (StrictTriple.mk' (x := YPoset6.p1) (y := .p2) (z := .p4)
          (by decide) (by decide)) := rfl

/-- The two $\approx$-classes `yPoset6LeftClass` and `yPoset6RightClass` in
`StrictTripleQuot YPoset6` are distinct. -/
theorem yPoset6LeftClass_ne_yPoset6RightClass :
    yPoset6LeftClass ≠ yPoset6RightClass := by
  intro h
  rw [yPoset6LeftClass_def, yPoset6RightClass_def] at h
  exact YPoset6.not_chainedSetoid_p123_p124 (Quotient.exact h)

/-- Every $\approx$-equivalence class in `StrictTripleQuot YPoset6` equals either
`yPoset6LeftClass` or `yPoset6RightClass`. -/
theorem yPoset6_strictTripleQuot_dichotomy (C : StrictTripleQuot YPoset6) :
    C = yPoset6LeftClass ∨ C = yPoset6RightClass := by
  refine Quotient.inductionOn C fun t ↦ ?_
  cases hb : YPoset6.isLeftBranch t.1.2.2
  · right
    rw [yPoset6RightClass_def]
    exact Quotient.sound ((YPoset6.chainedSetoid_iff _ _).mpr hb)
  · left
    rw [yPoset6LeftClass_def]
    exact Quotient.sound ((YPoset6.chainedSetoid_iff _ _).mpr hb)

/-- `YPoset6` has exactly $8$ strict triples $x < y < z$, including $(1, 3, 5)$ and $(1, 4, 6)$
alongside $(1, 2, 3)$, $(1, 2, 4)$, $(1, 2, 5)$, $(1, 2, 6)$, $(2, 3, 5)$, and $(2, 4, 6)$. -/
theorem card_strictTriple_yPoset6 :
    Fintype.card (StrictTriple YPoset6) = 8 := by decide

/-- In `YPoset6`, the transitive strict triple $(1, 3, 5)$ belongs to `yPoset6LeftClass`. -/
theorem mk_chainedSetoid_yPoset6_p135 :
    Quotient.mk (StrictTriple.chainedSetoid YPoset6)
      (StrictTriple.mk' (x := YPoset6.p1) (y := .p3) (z := .p5)
        (by decide) (by decide)) = yPoset6LeftClass := by
  rw [yPoset6LeftClass_def]
  exact Quotient.sound ((YPoset6.chainedSetoid_iff _ _).mpr rfl)

/-- In `YPoset6`, the transitive strict triple $(1, 4, 6)$ belongs to `yPoset6RightClass`. -/
theorem mk_chainedSetoid_yPoset6_p146 :
    Quotient.mk (StrictTriple.chainedSetoid YPoset6)
      (StrictTriple.mk' (x := YPoset6.p1) (y := .p4) (z := .p6)
        (by decide) (by decide)) = yPoset6RightClass := by
  rw [yPoset6RightClass_def]
  exact Quotient.sound ((YPoset6.chainedSetoid_iff _ _).mpr rfl)

/-- On `YPoset6`, $\sim$-equivalence of outer pairs does not imply $\approx$-equivalence of strict
triples. -/
theorem not_outerPair_imp_chained_yPoset6 :
    ¬ ∀ t₁ t₂ : StrictTriple YPoset6,
      (StrictPair.chainSetoid YPoset6).r t₁.outerPair t₂.outerPair →
        (StrictTriple.chainedSetoid YPoset6).r t₁ t₂ := by
  intro h
  exact YPoset6.not_chainedSetoid_p123_p124
    (h ⟨(.p1, .p2, .p3), by decide⟩ ⟨(.p1, .p2, .p4), by decide⟩
      (YPoset6.chainSetoid_equiv _ _))

/-- Non-proper totally compatible bilinear product $*_{\mathcal{C}}$ on
$J(I(\mathrm{YPoset6}, K))$ determined by the left-branch class `yPoset6LeftClass`. -/
@[expose] noncomputable def yPoset6NonProperMul (K : Type*) [Field K] :
    jacobsonRadical K YPoset6 →ₗ[K] jacobsonRadical K YPoset6 →ₗ[K]
      jacobsonRadical K YPoset6 :=
  tripleClassMul K yPoset6LeftClass

theorem yPoset6NonProperMul_def (K : Type*) [Field K] :
    yPoset6NonProperMul K = tripleClassMul K yPoset6LeftClass := rfl

/-- Basis multiplication formula for `yPoset6NonProperMul K` on $e_{xy}$ and $e_{uv}$. -/
@[simp, grind =] theorem yPoset6NonProperMul_radBasis (K : Type*) [Field K]
    {x y u v : YPoset6} (hxy : x < y) (huv : u < v) :
    yPoset6NonProperMul K (radBasis K hxy) (radBasis K huv) =
      if h : y = u then
        if YPoset6.isLeftBranch v = true then radBasis K (hxy.trans (h ▸ huv)) else 0
      else 0 := by
  rw [yPoset6NonProperMul_def, tripleClassMul_radBasis]
  split_ifs with hyu hmk hb hb
  · rfl
  · exfalso
    rw [yPoset6LeftClass_def] at hmk
    exact hb ((YPoset6.chainedSetoid_iff _ _).mp (Quotient.exact hmk))
  · exfalso
    apply hmk
    rw [yPoset6LeftClass_def]
    exact Quotient.sound ((YPoset6.chainedSetoid_iff _ _).mpr hb)
  · rfl
  · rfl

/-- On `YPoset6`, $e_{12} *_{\mathcal{C}} e_{23} = e_{13}$. -/
theorem yPoset6NonProperMul_radBasis_p12_p23 (K : Type*) [Field K] :
    yPoset6NonProperMul K (radBasis K (x := .p1) (y := .p2) (by decide))
      (radBasis K (x := .p2) (y := .p3) (by decide)) =
    radBasis K (x := .p1) (y := .p3) (by decide) := by
  rw [yPoset6NonProperMul_radBasis]; rfl

/-- On `YPoset6`, $e_{12} *_{\mathcal{C}} e_{25} = e_{15}$. -/
theorem yPoset6NonProperMul_radBasis_p12_p25 (K : Type*) [Field K] :
    yPoset6NonProperMul K (radBasis K (x := .p1) (y := .p2) (by decide))
      (radBasis K (x := .p2) (y := .p5) (by decide)) =
    radBasis K (x := .p1) (y := .p5) (by decide) := by
  rw [yPoset6NonProperMul_radBasis]; rfl

/-- On `YPoset6`, $e_{23} *_{\mathcal{C}} e_{35} = e_{25}$. -/
theorem yPoset6NonProperMul_radBasis_p23_p35 (K : Type*) [Field K] :
    yPoset6NonProperMul K (radBasis K (x := .p2) (y := .p3) (by decide))
      (radBasis K (x := .p3) (y := .p5) (by decide)) =
    radBasis K (x := .p2) (y := .p5) (by decide) := by
  rw [yPoset6NonProperMul_radBasis]; rfl

/-- On `YPoset6`, $e_{13} *_{\mathcal{C}} e_{35} = e_{15}$ via the transitive triple
$(1, 3, 5) \in \mathcal{C}$. -/
theorem yPoset6NonProperMul_radBasis_p13_p35 (K : Type*) [Field K] :
    yPoset6NonProperMul K (radBasis K (x := .p1) (y := .p3) (by decide))
      (radBasis K (x := .p3) (y := .p5) (by decide)) =
    radBasis K (x := .p1) (y := .p5) (by decide) := by
  rw [yPoset6NonProperMul_radBasis]; rfl

/-- On `YPoset6` over any field $K$, the basis product $e_{13} *_{\mathcal{C}} e_{35}$ is
nonzero. -/
theorem yPoset6NonProperMul_radBasis_p13_p35_ne_zero (K : Type*) [Field K] :
    yPoset6NonProperMul K (radBasis K (x := .p1) (y := .p3) (by decide))
      (radBasis K (x := .p3) (y := .p5) (by decide)) ≠ 0 := by
  rw [yPoset6NonProperMul_radBasis_p13_p35]
  exact radBasis_ne_zero _

/-- On `YPoset6`, $e_{12} *_{\mathcal{C}} e_{24} = 0$ since $(1, 2, 4) \notin \mathcal{C}$. -/
theorem yPoset6NonProperMul_radBasis_p12_p24 (K : Type*) [Field K] :
    yPoset6NonProperMul K (radBasis K (x := .p1) (y := .p2) (by decide))
      (radBasis K (x := .p2) (y := .p4) (by decide)) = 0 := by
  rw [yPoset6NonProperMul_radBasis]; rfl

/-- Over any field $K$, `yPoset6NonProperMul K` is a totally compatible structure on
$(J(I(\mathrm{YPoset6}, K)), \cdot)$. -/
theorem isTotallyCompatibleStructure_yPoset6NonProperMul (K : Type*) [Field K] :
    NonAssocAlgebra.IsTotallyCompatibleStructure K (yPoset6NonProperMul K) := by
  rw [yPoset6NonProperMul_def]
  exact isTotallyCompatibleStructure_tripleClassMul yPoset6LeftClass

/-- Over any field $K$, `yPoset6NonProperMul K` is not a proper totally compatible structure on
$(J(I(\mathrm{YPoset6}, K)), \cdot)$. -/
theorem not_isProperTotallyCompatibleStructure_yPoset6NonProperMul (K : Type*) [Field K] :
    ¬ NonAssocAlgebra.IsProperTotallyCompatibleStructure K (yPoset6NonProperMul K) := by
  intro hprop
  obtain ⟨σ, bl, hσ, hbl, hbasis⟩ := isProperTotallyCompatibleStructure_jacobsonRadical_iff.mp hprop
  have hmul_ann := (NonAssocAlgebra.isAnnihilatorValuedBilin_iff_submodules.mp hbl.2).1
  have h12 : YPoset6.p1 < .p2 := by decide
  have h23 : YPoset6.p2 < .p3 := by decide
  have h13 : YPoset6.p1 < .p3 := by decide
  have h24 : YPoset6.p2 < .p4 := by decide
  have h14 : YPoset6.p1 < .p4 := by decide
  have hbl13 : (bl (radBasis K h12) (radBasis K h23)).1 .p1 .p3 = 0 := by
    by_contra hne
    have hann := hmul_ann (LinearMap.mul_mem_mulSpan bl (radBasis K h12) (radBasis K h23))
    have hmax := (mem_annihilator_jacobsonRadical_iff.mp hann .p1 .p3 h13 hne).2
    rw [YPoset6.isMax_iff] at hmax
    revert hmax; decide
  have hbl14 : (bl (radBasis K h12) (radBasis K h24)).1 .p1 .p4 = 0 := by
    by_contra hne
    have hann := hmul_ann (LinearMap.mul_mem_mulSpan bl (radBasis K h12) (radBasis K h24))
    have hmax := (mem_annihilator_jacobsonRadical_iff.mp hann .p1 .p4 h14 hne).2
    rw [YPoset6.isMax_iff] at hmax
    revert hmax; decide
  have hσ13 : σ ⟨(.p1, .p3), h13⟩ = 1 := by
    have heval := congrArg (fun g : jacobsonRadical K YPoset6 ↦ g.1 .p1 .p3) (hbasis h12 h23)
    rw [yPoset6NonProperMul_radBasis_p12_p23] at heval
    simpa [hbl13] using heval.symm
  have hσ14 : σ ⟨(.p1, .p4), h14⟩ = 0 := by
    have heval := congrArg (fun g : jacobsonRadical K YPoset6 ↦ g.1 .p1 .p4) (hbasis h12 h24)
    rw [yPoset6NonProperMul_radBasis_p12_p24] at heval
    simpa [hbl14] using heval.symm
  have hσ_eq : σ ⟨(.p1, .p3), h13⟩ = σ ⟨(.p1, .p4), h14⟩ :=
    isConstantOnChains_iff_eq_of_equiv.mp hσ _ _
      (YPoset6.chainSetoid_equiv ⟨(.p1, .p3), h13⟩ ⟨(.p1, .p4), h14⟩)
  exact one_ne_zero (hσ13.symm.trans (hσ_eq.trans hσ14))

/-- Over any field $K$, there exists a totally compatible structure on
$(J(I(\mathrm{YPoset6}, K)), \cdot)$ that is not proper. -/
theorem exists_isTotallyCompatibleStructure_not_isProper (K : Type*) [Field K] :
    ∃ star : jacobsonRadical K YPoset6 →ₗ[K] jacobsonRadical K YPoset6 →ₗ[K]
        jacobsonRadical K YPoset6,
      NonAssocAlgebra.IsTotallyCompatibleStructure K star ∧
        ¬ NonAssocAlgebra.IsProperTotallyCompatibleStructure K star :=
  ⟨yPoset6NonProperMul K, isTotallyCompatibleStructure_yPoset6NonProperMul K,
    not_isProperTotallyCompatibleStructure_yPoset6NonProperMul K⟩

/-- Over any field $K$, the totally compatible structure `yPoset6NonProperMul K` on
$(J(I(\mathrm{YPoset6}, K)), \cdot)$ cannot be decomposed as $\blacktriangleleft + \mathrm{lin}$
with $\blacktriangleleft$ annihilator-valued and $\mathrm{lin}$ in the $K$-span of the $\sim$-class
products $\{*_{\mathcal{C}} : \mathcal{C} \in X^2_< / {\sim}\}$. -/
theorem not_exists_annihilatorValued_add_span_pairClassMul_yPoset6NonProperMul
    (K : Type*) [Field K] :
    ¬ ∃ bl lin : jacobsonRadical K YPoset6 →ₗ[K]
        jacobsonRadical K YPoset6 →ₗ[K] jacobsonRadical K YPoset6,
      NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
        lin ∈ Submodule.span K (Set.range (pairClassMul K (X := YPoset6))) ∧
        yPoset6NonProperMul K = bl + lin := by
  rw [← isProperTotallyCompatibleStructure_iff_annihilatorValued_add_span_pairClassMul]
  exact not_isProperTotallyCompatibleStructure_yPoset6NonProperMul K

/-- Over any field $K$, the totally compatible structure `yPoset6NonProperMul K` on
$(J(I(\mathrm{YPoset6}, K)), \cdot)$ cannot be decomposed as
$\blacktriangleleft + \sum_{\mathcal{C} \in X^2_< / {\sim}} \alpha_{\mathcal{C}} *_{\mathcal{C}}$
for any annihilator-valued structure $\blacktriangleleft$ and scalars
$\alpha : X^2_< / {\sim} \to K$. -/
theorem not_exists_annihilatorValued_add_finsum_pairClassMul_yPoset6NonProperMul
    (K : Type*) [Field K] :
    ¬ ∃ (bl : jacobsonRadical K YPoset6 →ₗ[K]
          jacobsonRadical K YPoset6 →ₗ[K] jacobsonRadical K YPoset6)
      (α : StrictPairQuot YPoset6 → K),
      NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
        yPoset6NonProperMul K =
          bl + ∑ᶠ C : StrictPairQuot YPoset6, α C • pairClassMul K C := by
  rw [← isProperTotallyCompatibleStructure_iff_annihilatorValued_add_finsum_pairClassMul]
  exact not_isProperTotallyCompatibleStructure_yPoset6NonProperMul K

end YPoset6NonProper

/-! ### 3. All totally compatible structures are proper on `YPoset5` -/

section YPoset5Proper

/-- Left-branch $\approx$-equivalence class $\mathcal{C} = [(1, 2, 3)]_{\approx}$ in
`StrictTripleQuot YPoset5`, consisting of the four strict triples on $1 < 2 < 3 < 5$. -/
@[expose] def yPoset5LeftClass : StrictTripleQuot YPoset5 :=
  Quotient.mk (StrictTriple.chainedSetoid YPoset5)
    (StrictTriple.mk' (x := YPoset5.p1) (y := .p2) (z := .p3) (by decide) (by decide))

theorem yPoset5LeftClass_def :
    yPoset5LeftClass =
      Quotient.mk (StrictTriple.chainedSetoid YPoset5)
        (StrictTriple.mk' (x := YPoset5.p1) (y := .p2) (z := .p3)
          (by decide) (by decide)) := rfl

/-- Singleton right-branch $\approx$-equivalence class $\mathcal{D} = [(1, 2, 4)]_{\approx}$ in
`StrictTripleQuot YPoset5`. -/
@[expose] def yPoset5RightClass : StrictTripleQuot YPoset5 :=
  Quotient.mk (StrictTriple.chainedSetoid YPoset5)
    (StrictTriple.mk' (x := YPoset5.p1) (y := .p2) (z := .p4) (by decide) (by decide))

theorem yPoset5RightClass_def :
    yPoset5RightClass =
      Quotient.mk (StrictTriple.chainedSetoid YPoset5)
        (StrictTriple.mk' (x := YPoset5.p1) (y := .p2) (z := .p4)
          (by decide) (by decide)) := rfl

/-- The two $\approx$-classes `yPoset5LeftClass` and `yPoset5RightClass` in
`StrictTripleQuot YPoset5` are distinct. -/
theorem yPoset5LeftClass_ne_yPoset5RightClass :
    yPoset5LeftClass ≠ yPoset5RightClass := by
  intro h
  rw [yPoset5LeftClass_def, yPoset5RightClass_def] at h
  exact YPoset5.not_chainedSetoid_p123_p124 (Quotient.exact h)

/-- Every $\approx$-equivalence class in `StrictTripleQuot YPoset5` equals either
`yPoset5LeftClass` or `yPoset5RightClass`. -/
theorem yPoset5_strictTripleQuot_dichotomy (C : StrictTripleQuot YPoset5) :
    C = yPoset5LeftClass ∨ C = yPoset5RightClass := by
  refine Quotient.inductionOn C fun t ↦ ?_
  cases hb : YPoset5.isLeftBranch t.1.2.2
  · right
    rw [yPoset5RightClass_def]
    exact Quotient.sound ((YPoset5.chainedSetoid_iff _ _).mpr hb)
  · left
    rw [yPoset5LeftClass_def]
    exact Quotient.sound ((YPoset5.chainedSetoid_iff _ _).mpr hb)

/-- `YPoset5` has exactly $5$ strict triples $x < y < z$, including $(1, 3, 5)$ alongside
$(1, 2, 3)$, $(1, 2, 4)$, $(1, 2, 5)$, and $(2, 3, 5)$. -/
theorem card_strictTriple_yPoset5 :
    Fintype.card (StrictTriple YPoset5) = 5 := by decide

/-- In `YPoset5`, the transitive strict triple $(1, 3, 5)$ belongs to `yPoset5LeftClass`. -/
theorem mk_chainedSetoid_yPoset5_p135 :
    Quotient.mk (StrictTriple.chainedSetoid YPoset5)
      (StrictTriple.mk' (x := YPoset5.p1) (y := .p3) (z := .p5)
        (by decide) (by decide)) = yPoset5LeftClass := by
  rw [yPoset5LeftClass_def]
  exact Quotient.sound ((YPoset5.chainedSetoid_iff _ _).mpr rfl)

/-- On `YPoset5`, $\sim$-equivalence of outer pairs does not imply $\approx$-equivalence of strict
triples, showing that the combinatorial hypothesis of
`forall_isTotallyCompatibleStructure_isProper_of_outerPair_imp_chained` is not necessary for all
totally compatible structures to be proper. -/
theorem not_outerPair_imp_chained_yPoset5 :
    ¬ ∀ t₁ t₂ : StrictTriple YPoset5,
      (StrictPair.chainSetoid YPoset5).r t₁.outerPair t₂.outerPair →
        (StrictTriple.chainedSetoid YPoset5).r t₁ t₂ := by
  intro h
  exact YPoset5.not_chainedSetoid_p123_p124
    (h ⟨(.p1, .p2, .p3), by decide⟩ ⟨(.p1, .p2, .p4), by decide⟩
      (YPoset5.chainSetoid_equiv _ _))

/-- Over any field $K$, $\mathrm{Ann}(J(I(\mathrm{YPoset5}, K))) \subseteq J^2$. -/
theorem YPoset5.annihilator_le_squareSubmodule (K : Type*) [Field K] :
    NonAssocAlgebra.annihilator K (jacobsonRadical K YPoset5) ≤
      NonAssocAlgebra.squareSubmodule K (jacobsonRadical K YPoset5) := by
  rw [annihilator_jacobsonRadical_eq_span, Submodule.span_le]
  rintro _ ⟨x, y, hxy, hmin, hmax, rfl⟩
  rw [SetLike.mem_coe, radBasis_mem_squareSubmodule_iff,
    one_lt_intervalLength_iff_exists_oo hxy]
  rw [YPoset5.isMin_iff] at hmin; rw [YPoset5.isMax_iff] at hmax; subst hmin
  rcases hmax with rfl | rfl <;> exact ⟨.p2, by decide, by decide⟩

private lemma yPoset5_eq_p1_p2_of_lt_p4 {x y : YPoset5} (hxy : x < y) (hy4 : y < .p4) :
    x = .p1 ∧ y = .p2 := by
  revert x y hxy hy4; decide

private lemma yPoset5_not_one_lt_intervalLength_p1_p2 :
    ¬ 1 < intervalLength (X := YPoset5) .p1 .p2 := by
  rw [one_lt_intervalLength_iff_exists_oo (by decide : YPoset5.p1 < .p2)]
  decide

private lemma yPoset5_not_one_lt_intervalLength_p2_p4 :
    ¬ 1 < intervalLength (X := YPoset5) .p2 .p4 := by
  rw [one_lt_intervalLength_iff_exists_oo (by decide : YPoset5.p2 < .p4)]
  decide

/-- Over any field $K$, every totally compatible structure on $(J(I(\mathrm{YPoset5}, K)), \cdot)$
is proper. -/
theorem forall_isTotallyCompatibleStructure_isProper_yPoset5 (K : Type*) [Field K]
    (star : jacobsonRadical K YPoset5 →ₗ[K] jacobsonRadical K YPoset5 →ₗ[K]
      jacobsonRadical K YPoset5)
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star := by
  obtain ⟨bl, α, hbl, -, hstar_eq⟩ := exists_annihilatorValued_add_finsum_tripleClassMul hstar
  obtain ⟨hbl_mul, hbl_sq⟩ := NonAssocAlgebra.isAnnihilatorValuedBilin_iff_submodules.mp hbl.2
  let σ : StrictPair YPoset5 → K := fun _ ↦ α yPoset5LeftClass
  have hσ : IsConstantOnChains σ := isConstantOnChains_const (α yPoset5LeftClass)
  let bl' : jacobsonRadical K YPoset5 →ₗ[K] jacobsonRadical K YPoset5 →ₗ[K]
      jacobsonRadical K YPoset5 :=
    star - chainScaledMul σ
  have hbl'_basis : ∀ {x y u v : YPoset5} (hxy : x < y) (huv : u < v),
      bl' (radBasis K hxy) (radBasis K huv) =
        bl (radBasis K hxy) (radBasis K huv) +
          if h : y = u then
            (α (Quotient.mk (StrictTriple.chainedSetoid YPoset5)
                ⟨(x, y, v), hxy, h ▸ huv⟩) - α yPoset5LeftClass) •
              radBasis K (hxy.trans (h ▸ huv))
          else 0 := by
    intro x y u v hxy huv
    change star (radBasis K hxy) (radBasis K huv) -
        chainScaledMul σ (radBasis K hxy) (radBasis K huv) = _
    rw [hstar_eq, LinearMap.add_apply, LinearMap.add_apply,
      finsum_tripleClassMul_radBasis α hxy huv, chainScaledMul_radBasis]
    split_ifs with hyu
    · subst hyu
      simp only [σ, sub_smul]
      abel
    · simp
  have hbl'_mem_ann : ∀ {x y u v : YPoset5} (hxy : x < y) (huv : u < v),
      bl' (radBasis K hxy) (radBasis K huv) ∈
        NonAssocAlgebra.annihilator K (jacobsonRadical K YPoset5) := by
    intro x y u v hxy huv
    rw [hbl'_basis hxy huv]
    refine Submodule.add_mem _ (hbl_mul (LinearMap.mul_mem_mulSpan bl _ _)) ?_
    split_ifs with hyu
    · subst hyu
      cases hb : YPoset5.isLeftBranch v
      · have hv4 : v = .p4 := by cases v <;> revert hb <;> decide
        subst hv4
        obtain ⟨rfl, rfl⟩ := yPoset5_eq_p1_p2_of_lt_p4 hxy huv
        refine Submodule.smul_mem _ _ ((radBasis_mem_annihilator_iff (hxy.trans huv)).mpr ?_)
        simp
      · have hmk : Quotient.mk (StrictTriple.chainedSetoid YPoset5)
            ⟨(x, y, v), hxy, huv⟩ = yPoset5LeftClass := by
          rw [yPoset5LeftClass_def]
          exact Quotient.sound ((YPoset5.chainedSetoid_iff _ _).mpr hb)
        rw [hmk, sub_self, zero_smul]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  have hbl'_zero_of_one_lt : ∀ {x y u v : YPoset5} (hxy : x < y) (huv : u < v),
      1 < intervalLength x y ∨ 1 < intervalLength u v →
      bl' (radBasis K hxy) (radBasis K huv) = 0 := by
    intro x y u v hxy huv hlen
    have hbl0 : bl (radBasis K hxy) (radBasis K huv) = 0 := by
      rcases hlen with hlx | hlu
      · exact (LinearMap.mem_bilinAnnihilator_iff.mp
          (hbl_sq ((radBasis_mem_squareSubmodule_iff hxy).mpr hlx)) (radBasis K huv)).1
      · exact (LinearMap.mem_bilinAnnihilator_iff.mp
          (hbl_sq ((radBasis_mem_squareSubmodule_iff huv).mpr hlu)) (radBasis K hxy)).2
    rw [hbl'_basis hxy huv, hbl0, zero_add]
    split_ifs with hyu
    · subst hyu
      cases hb : YPoset5.isLeftBranch v
      · have hv4 : v = .p4 := by cases v <;> revert hb <;> decide
        subst hv4
        obtain ⟨rfl, rfl⟩ := yPoset5_eq_p1_p2_of_lt_p4 hxy huv
        rcases hlen with hl12 | hl24
        · exact (yPoset5_not_one_lt_intervalLength_p1_p2 hl12).elim
        · exact (yPoset5_not_one_lt_intervalLength_p2_p4 hl24).elim
      · have hmk : Quotient.mk (StrictTriple.chainedSetoid YPoset5)
            ⟨(x, y, v), hxy, huv⟩ = yPoset5LeftClass := by
          rw [yPoset5LeftClass_def]
          exact Quotient.sound ((YPoset5.chainedSetoid_iff _ _).mpr hb)
        rw [hmk, sub_self, zero_smul]
    · rfl
  have hbl'_bilin : NonAssocAlgebra.IsAnnihilatorValuedBilin K bl' := by
    rw [NonAssocAlgebra.isAnnihilatorValuedBilin_iff_submodules]
    refine ⟨(LinearMap.mulSpan_le_iff bl').mpr fun f g ↦ ?_, ?_⟩
    · rw [eq_sum_radBasis f]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
      rw [eq_sum_radBasis g]
      simp only [map_sum, map_smul]
      exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hbl'_mem_ann p.2 q.2)
    · rw [squareSubmodule_jacobsonRadical_eq_span, Submodule.span_le]
      rintro _ ⟨x, y, hxy, hlen, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_bilinAnnihilator_iff]
      intro g
      rw [eq_sum_radBasis g]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact ⟨Finset.sum_eq_zero fun q _ ↦ by
          rw [hbl'_zero_of_one_lt hxy q.2 (Or.inl hlen), smul_zero],
        Finset.sum_eq_zero fun q _ ↦ by
          rw [hbl'_zero_of_one_lt q.2 hxy (Or.inr hlen), smul_zero]⟩
  have hbl'_assoc : LinearMap.IsAssociative bl' :=
    hbl'_bilin.isAssociative_of_annihilator_le_squareSubmodule
      (YPoset5.annihilator_le_squareSubmodule K)
  exact isProperTotallyCompatibleStructure_jacobsonRadical_iff_eq_add.mpr
    ⟨σ, bl', hσ, ⟨hbl'_assoc, hbl'_bilin⟩, (add_sub_cancel _ _).symm⟩

/-- Over any field $K$, not every totally compatible structure on
$(J(I(\mathrm{YPoset5}, K)), \cdot)$ is annihilator-valued since $l(\mathrm{YPoset5}) = 3 > 2$. -/
theorem not_forall_isTotallyCompatibleStructure_isAnnihilatorValued_yPoset5
    (K : Type*) [Field K] :
    ¬ ∀ star : jacobsonRadical K YPoset5 →ₗ[K] jacobsonRadical K YPoset5 →ₗ[K]
        jacobsonRadical K YPoset5,
      NonAssocAlgebra.IsTotallyCompatibleStructure K star →
        NonAssocAlgebra.IsAnnihilatorValuedStructure K star := by
  rw [forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff, YPoset5.posetLength_eq]
  decide

end YPoset5Proper

/-! ### 4. Annihilator-valued and proper totally compatible structures on `YPoset4` -/

section YPoset4AnnihilatorValued

/-- `YPoset4` has exactly $2$ strict triples: $(1, 2, 3)$ and $(1, 2, 4)$. -/
theorem card_strictTriple_yPoset4 :
    Fintype.card (StrictTriple YPoset4) = 2 := by decide

/-- On `YPoset4`, $\sim$-equivalence of outer pairs does not imply $\approx$-equivalence of strict
triples. -/
theorem not_outerPair_imp_chained_yPoset4 :
    ¬ ∀ t₁ t₂ : StrictTriple YPoset4,
      (StrictPair.chainSetoid YPoset4).r t₁.outerPair t₂.outerPair →
        (StrictTriple.chainedSetoid YPoset4).r t₁ t₂ := by
  intro h
  exact YPoset4.not_chainedSetoid_p123_p124
    (h ⟨(.p1, .p2, .p3), by decide⟩ ⟨(.p1, .p2, .p4), by decide⟩
      (YPoset4.chainSetoid_equiv _ _))

/-- Over any field $K$, $\mathrm{Ann}(J(I(\mathrm{YPoset4}, K))) = J^2$. -/
theorem YPoset4.annihilator_eq_squareSubmodule (K : Type*) [Field K] :
    NonAssocAlgebra.annihilator K (jacobsonRadical K YPoset4) =
      NonAssocAlgebra.squareSubmodule K (jacobsonRadical K YPoset4) := by
  rw [annihilator_jacobsonRadical_eq_span, squareSubmodule_jacobsonRadical_eq_span]
  congr 1; ext e; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, y, hxy, hmin, hmax, he⟩ ↦ ⟨x, y, hxy, ?_, he⟩,
    fun ⟨x, y, hxy, hlt, he⟩ ↦ ⟨x, y, hxy, ?_⟩⟩
  · rw [one_lt_intervalLength_iff_exists_oo hxy]
    rw [YPoset4.isMin_iff] at hmin; rw [YPoset4.isMax_iff] at hmax; subst hmin
    rcases hmax with rfl | rfl <;> exact ⟨.p2, by decide, by decide⟩
  · obtain ⟨z, hxz, hzy⟩ := (one_lt_intervalLength_iff_exists_oo hxy).mp hlt
    rcases YPoset4.strictTriple_cases ⟨(x, z, y), hxz, hzy⟩ with h | h <;>
      simp only [Prod.mk.injEq] at h
    · rcases h with ⟨rfl, -, rfl⟩; exact ⟨by simp, by simp, he⟩
    · rcases h with ⟨rfl, -, rfl⟩; exact ⟨by simp, by simp, he⟩

/-- Over any finite poset $X$ of length $l(X) \le 2$ and any field $K$, every totally compatible
structure on $(J(I(X, K)), \cdot)$ is proper. -/
theorem forall_isTotallyCompatibleStructure_isProper_of_posetLength_le_two
    {K X : Type*} [Field K] [PartialOrder X] [Fintype X] [LocallyFiniteOrder X] [DecidableEq X]
    (hlen : posetLength X ≤ 2)
    (star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star :=
  isProper_of_isAnnihilatorValuedStructure
    ((forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff.mpr hlen) star hstar)

/-- Over any field $K$, every totally compatible structure on $(J(I(\mathrm{YPoset4}, K)), \cdot)$
is annihilator-valued. -/
theorem forall_isTotallyCompatibleStructure_isAnnihilatorValued_yPoset4 (K : Type*) [Field K]
    (star : jacobsonRadical K YPoset4 →ₗ[K] jacobsonRadical K YPoset4 →ₗ[K]
      jacobsonRadical K YPoset4)
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    NonAssocAlgebra.IsAnnihilatorValuedStructure K star :=
  (forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff.mpr
    (by simp [YPoset4.posetLength_eq])) star hstar

/-- Over any field $K$, every totally compatible structure on $(J(I(\mathrm{YPoset4}, K)), \cdot)$
is proper. -/
theorem forall_isTotallyCompatibleStructure_isProper_yPoset4 (K : Type*) [Field K]
    (star : jacobsonRadical K YPoset4 →ₗ[K] jacobsonRadical K YPoset4 →ₗ[K]
      jacobsonRadical K YPoset4)
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star :=
  isProper_of_isAnnihilatorValuedStructure
    (forall_isTotallyCompatibleStructure_isAnnihilatorValued_yPoset4 K star hstar)

end YPoset4AnnihilatorValued

/-! ### 5. Strictly upper triangular matrix algebra $UT_n(K)$ -/

section StrictlyUpperTriangular

/-- The non-unital $K$-subalgebra $UT_n(K)$ of strictly upper triangular $n \times n$ matrices
over a field $K$. -/
@[expose] def strictlyUpperTriangularSubalgebra (K : Type*) (n : ℕ) [Field K] :
    NonUnitalSubalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {M : Matrix (Fin n) (Fin n) K | M.IsStrictlyUpperTriangular}
  zero_mem' := Matrix.isStrictlyUpperTriangular_zero
  add_mem' hM hN := hM.add hN
  mul_mem' hM hN := hM.mul hN
  smul_mem' := fun c _ hM ↦ hM.smul c

theorem strictlyUpperTriangularSubalgebra_def (K : Type*) (n : ℕ) [Field K] :
    (strictlyUpperTriangularSubalgebra K n : Set (Matrix (Fin n) (Fin n) K)) =
      {M : Matrix (Fin n) (Fin n) K | M.IsStrictlyUpperTriangular} := rfl

@[simp, grind =] theorem mem_strictlyUpperTriangularSubalgebra_iff
    {K : Type*} {n : ℕ} [Field K] {M : Matrix (Fin n) (Fin n) K} :
    M ∈ strictlyUpperTriangularSubalgebra K n ↔ M.IsStrictlyUpperTriangular := Iff.rfl

theorem mem_strictlyUpperTriangularSubalgebra_iff_forall
    {K : Type*} {n : ℕ} [Field K] {M : Matrix (Fin n) (Fin n) K} :
    M ∈ strictlyUpperTriangularSubalgebra K n ↔ ∀ ⦃i j : Fin n⦄, ¬ (i < j) → M i j = 0 :=
  Matrix.isStrictlyUpperTriangular_iff

/-- Canonical non-unital $K$-algebra isomorphism between the Jacobson radical
$J(I(\mathrm{Fin}\,n, K))$ and the strictly upper triangular matrix algebra $UT_n(K)$ over a
field $K$. -/
@[expose] def jacobsonRadicalFinEquivStrictlyUpperTriangular (K : Type*) (n : ℕ) [Field K] :
    jacobsonRadical K (Fin n) ≃ₙₐ[K] strictlyUpperTriangularSubalgebra K n where
  toFun f :=
    ⟨IncidenceAlgebra.toMatrixAlgHom f.1,
      mem_strictlyUpperTriangularSubalgebra_iff.mpr <|
        Matrix.isStrictlyUpperTriangular_iff.mpr fun _ _ hij ↦ by
          rw [IncidenceAlgebra.toMatrixAlgHom_apply]
          exact jacobsonRadical_val_apply_eq_zero_of_not_lt f hij⟩
  invFun M :=
    ⟨⟨fun i j ↦ if i < j then M.1 i j else 0,
        fun _ _ hij ↦ ite_eq_right_iff.mpr fun hlt ↦ (hij hlt.le).elim⟩,
      mem_jacobsonRadical_iff.mpr fun x ↦ by
        rw [IncidenceAlgebra.coe_mk, ite_eq_right_iff]
        exact fun h ↦ (lt_irrefl x h).elim⟩
  left_inv f := jacobsonRadical_ext fun i j hij ↦ by
    dsimp only
    rw [IncidenceAlgebra.coe_mk, IncidenceAlgebra.toMatrixAlgHom_apply, ite_eq_left_iff]
    exact fun h ↦ (h hij).elim
  right_inv M := Subtype.ext <| Matrix.ext fun i j ↦ by
    dsimp only
    rw [IncidenceAlgebra.toMatrixAlgHom_apply, IncidenceAlgebra.coe_mk, ite_eq_left_iff]
    intro hij
    exact (Matrix.isStrictlyUpperTriangular_iff.mp
      (mem_strictlyUpperTriangularSubalgebra_iff.mp M.2) hij).symm
  map_mul' f g := Subtype.ext (map_mul IncidenceAlgebra.toMatrixAlgHom f.1 g.1)
  map_add' f g := Subtype.ext (map_add IncidenceAlgebra.toMatrixAlgHom f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul IncidenceAlgebra.toMatrixAlgHom c f.1)

@[simp, grind =] theorem jacobsonRadicalFinEquivStrictlyUpperTriangular_apply
    {K : Type*} {n : ℕ} [Field K] (f : jacobsonRadical K (Fin n)) :
    (jacobsonRadicalFinEquivStrictlyUpperTriangular K n f).1 =
      IncidenceAlgebra.toMatrixAlgHom f.1 := rfl

@[simp, grind =] theorem jacobsonRadicalFinEquivStrictlyUpperTriangular_symm_apply
    {K : Type*} {n : ℕ} [Field K] (M : strictlyUpperTriangularSubalgebra K n) (i j : Fin n) :
    ((jacobsonRadicalFinEquivStrictlyUpperTriangular K n).symm M).1 i j =
      if i < j then M.1 i j else 0 := rfl

/-- Over any field $K$ and any $n \in \mathbb{N}$, every totally compatible structure on the
strictly upper triangular matrix algebra $UT_n(K)$ is proper. -/
theorem forall_isTotallyCompatibleStructure_isProper_strictlyUpperTriangular
    (K : Type*) (n : ℕ) [Field K]
    (star : strictlyUpperTriangularSubalgebra K n →ₗ[K]
      strictlyUpperTriangularSubalgebra K n →ₗ[K] strictlyUpperTriangularSubalgebra K n)
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star := by
  let e := jacobsonRadicalFinEquivStrictlyUpperTriangular K n
  have hstarJ : NonAssocAlgebra.IsTotallyCompatibleStructure K
      (NonAssocAlgebra.mapBilin (NonAssocAlgebra.toLinearEquiv e.symm) star) :=
    NonAssocAlgebra.IsTotallyCompatibleStructure.mapBilin e.symm hstar
  have hpropJ : NonAssocAlgebra.IsProperTotallyCompatibleStructure K
      (NonAssocAlgebra.mapBilin (NonAssocAlgebra.toLinearEquiv e.symm) star) :=
    forall_isTotallyCompatibleStructure_isProper_of_linearOrder _ hstarJ
  have hprop_map := NonAssocAlgebra.IsProperTotallyCompatibleStructure.mapBilin e hpropJ
  have hstar_eq :
      NonAssocAlgebra.mapBilin (NonAssocAlgebra.toLinearEquiv e)
        (NonAssocAlgebra.mapBilin (NonAssocAlgebra.toLinearEquiv e.symm) star) = star :=
    LinearMap.ext₂ fun a b ↦ by
      simp_rw [NonAssocAlgebra.mapBilin_apply, NonAssocAlgebra.toLinearEquiv_apply,
        NonAssocAlgebra.toLinearEquiv_symm_apply, NonUnitalAlgEquiv.symm_symm,
        NonUnitalAlgEquiv.apply_symm_apply]
  exact hstar_eq ▸ hprop_map

end StrictlyUpperTriangular

end Papers.arxiv_2512_24881
