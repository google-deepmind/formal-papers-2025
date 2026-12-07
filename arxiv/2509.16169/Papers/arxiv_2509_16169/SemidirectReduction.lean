module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169v2,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.Extension.Basic
public import TauCeti.Algebra.Lie.SemiDirect.Basic
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Symplectic.Coadjoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Covering.Quotient
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Monoid
import TauCeti.Topology.Homotopy.Covering

/-!
# Hamiltonian Reduction for Semidirect Products and Residual 2-Cocycles

This module formalizes Section 2 (`main.tex`, files `2.1_The_setup.tex`,
`2.2_The_problem.tex`, `2.3.1_Intmed_res.tex`, and `2.3.2_The_theorem.tex`) of Viacheslav
Goncharov, *"An easier way to compute 2-cocycles coming from a reduction for semidirect products"*
(`arXiv:2509.16169v2`).

## Main declarations

* `Papers.arxiv_2509_16169.momentCocycle_eq_of_preconnected` and
  `Papers.arxiv_2509_16169.momentCocycle_mem_twoCocycle`: constancy on preconnected manifolds
  and the `2`-cocycle property of the moment cocycle (Section 2.1).
* `Papers.arxiv_2509_16169.centralExtensionIncl`,
  `Papers.arxiv_2509_16169.centralExtensionProj_surjective`,
  `Papers.arxiv_2509_16169.mem_ker_centralExtensionProj_iff`, and
  `Papers.arxiv_2509_16169.AreCohomologousTwoCocycles`: central extension exactness and
  cohomologous `2`-cocycles (Section 2.1).
* `Papers.arxiv_2509_16169.affineCoadjointStabilizer`: the Lie subalgebra
  `\mathfrak{g}_{(\eta, a)} \le \mathfrak{g}` stabilizing `(\eta, a) \in \widehat{\mathfrak{g}}^*`
  under the affine coadjoint action.
* `Papers.arxiv_2509_16169.extendedFunctional`: the linear functional `(\eta, a)` on the
  central extension `LieAlgebra.ofTwoCocycle γ`.
* `Papers.arxiv_2509_16169.quotientMulAction` and
  `Papers.arxiv_2509_16169.residualMomentMap_isMomentMap`: well-definedness of the residual
  `G ⧸ H`-action on `H`-orbit quotients and descent of the moment map to `\mathcal{M}_\eta`
  (Section 2.2).
* `Papers.arxiv_2509_16169.stabilizerQuotientLieEquiv` and
  `Papers.arxiv_2509_16169.semiDirectSumEquivOfComplement`: under
  `\mathfrak{g}_{(\eta, a)} \oplus \mathfrak{h} = \mathfrak{g}`, the quotient
  `\mathfrak{g} / \mathfrak{h}` is isomorphic to `\mathfrak{g}_{(\eta, a)}` and `\mathfrak{g}`
  decomposes as a semidirect sum of `\mathfrak{h}` and `\mathfrak{g}_{(\eta, a)}`.
* `Papers.arxiv_2509_16169.lieGroupMorphism_bijective_of_lieMap_bijective`,
  `Papers.arxiv_2509_16169.lieGroupFactorization_of_lieMap_bijective`,
  `Papers.arxiv_2509_16169.groupFactorization_of_quotientBijective`, and
  `Papers.arxiv_2509_16169.orbit_eq_of_factorization`: Lie-theoretic and group-theoretic
  factorization `G = G_{(\eta, a)} H = H G_{(\eta, a)}` and equality of coadjoint orbits
  `\mathcal{O}^G_{(\eta, a)} = \mathcal{O}^H_{(\eta, a)}` (Section 2.3.1, Lemma 1).
* `Papers.arxiv_2509_16169.kksSymplecticForm_orbitEquiv`: linear symplectomorphism between the
  KKS symplectic forms on the tangent models of `\mathcal{O}^H_{(\eta, a)}` and
  `\mathcal{O}^G_{(\eta, a)}` (Proposition 1).
* `Papers.arxiv_2509_16169.residualCocycle_eq_stabCocycle_sub`,
  `Papers.arxiv_2509_16169.residualCocycle_cohomologous_stabCocycle`,
  `Papers.arxiv_2509_16169.residualCocycle_eq_stabCocycle`, and
  `Papers.arxiv_2509_16169.residualCocycle_eq_stabCocycle_of_reductionDiagram`: exact comparison,
  cohomology equivalence, and reduction-diagram derivation for Theorem 1.

## Source correspondence

* Section 2.1 (`Paper/Sec2/2.1_The_setup/2.1_The_setup.tex`), Eq. (2.3):
  `realTwoCochainEval`, `momentCocycle_eq_of_preconnected`, `momentCocycle_mem_twoCocycle`,
  `centralExtensionIncl`, `mem_ker_centralExtensionProj_iff`, `AreCohomologousTwoCocycles`.
* Section 2.2 (`Paper/Sec2/2.2_The_problem/2.2_The_problem.tex`):
  `quotientMulAction`, `residualMomentMap_isMomentMap`.
* Section 2.3.1 (`Paper/Sec2/2.3_The_solution/2.3.1_Intmed_res.tex`), Eq. (2.8),
  Lemma 1, and Proposition 1:
  `affineCoadjointStabilizer`, `lieGroupFactorization_of_lieMap_bijective`,
  `groupFactorization_of_quotientBijective`, `orbit_eq_of_factorization`,
  `kksSymplecticForm_orbitEquiv`.
* Section 2.3.2 (`Paper/Sec2/2.3_The_solution/2.3.2_The_theorem.tex`), Theorem 1:
  `residualCocycle_eq_stabCocycle_sub`, `residualCocycle_cohomologous_stabCocycle`,
  `residualCocycle_eq_stabCocycle`, `residualCocycle_eq_stabCocycle_sub_of_reductionDiagram`,
  `residualCocycle_eq_stabCocycle_of_reductionDiagram`.

## Formalization Notes

In Section 2.3.2 (Theorem 1, `2.3.2_The_theorem.tex`, lines 51–66), the diagram
identifies `pr^* \circ \overline{\mu} \circ p` with `\mu \circ i` on `\mu_H^{-1}(\eta)` rather
than `(\mu - \eta) \circ i`, omitting the orbit shift term `-a \gamma_{\mathfrak{g}}(x, y) =
\eta([x, y])`. `residualCocycle_eq_stabCocycle_sub` establishes the exact identity
`c_{res}(pr(x), pr(y)) = c_{stab}(x, y) - a \gamma_{\mathfrak{g}}(x, y)`, and
`residualCocycle_eq_stabCocycle` recovers literal equality `c_{res} = c_{stab}` when
`\gamma_{\mathfrak{g}}` vanishes on `\mathfrak{g}_{(\eta, a)}` (as holds in Section 3).
-/

public section

open LieModule.Cohomology Module TauCeti
open scoped Manifold ContDiff

namespace Papers.arxiv_2509_16169

/-! ### Section 2.1 & 2.2: Affine Coadjoint Stabilizer and Central Extensions -/

section AffineCoadjoint

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- Evaluation of a real-valued `2`-cochain `c` in trivial coefficients `TrivialLieModule ℝ 𝔤 ℝ`
as a real number. -/
@[expose] def realTwoCochainEval (c : twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (x y : 𝔤) : ℝ :=
  TrivialLieModule.equiv ℝ 𝔤 ℝ (c x y)

@[simp]
theorem realTwoCochainEval_apply (c : twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (x y : 𝔤) :
    realTwoCochainEval c x y = TrivialLieModule.equiv ℝ 𝔤 ℝ (c x y) :=
  rfl

theorem realTwoCochainEval_self (c : twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (x : 𝔤) :
    realTwoCochainEval c x x = 0 := by
  simp [realTwoCochainEval]

theorem realTwoCochainEval_skew (c : twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (x y : 𝔤) :
    realTwoCochainEval c x y = -realTwoCochainEval c y x := by
  rw [realTwoCochainEval, ← twoCochain_skew c y x, map_neg, realTwoCochainEval]

theorem realTwoCochainEval_add_left (c : twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (x₁ x₂ y : 𝔤) :
    realTwoCochainEval c (x₁ + x₂) y =
      realTwoCochainEval c x₁ y + realTwoCochainEval c x₂ y := by
  simp [realTwoCochainEval]

theorem realTwoCochainEval_add_right (c : twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (x y₁ y₂ : 𝔤) :
    realTwoCochainEval c x (y₁ + y₂) =
      realTwoCochainEval c x y₁ + realTwoCochainEval c x y₂ := by
  simp [realTwoCochainEval]

theorem realTwoCochainEval_smul_right (c : twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (r : ℝ) (x y : 𝔤) :
    realTwoCochainEval c x (r • y) = r * realTwoCochainEval c x y := by
  simp [realTwoCochainEval]

theorem realTwoCochainEval_cocycle (c : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (x y z : 𝔤) :
    realTwoCochainEval c.1 x ⁅y, z⁆ =
      realTwoCochainEval c.1 ⁅x, y⁆ z + realTwoCochainEval c.1 y ⁅x, z⁆ := by
  have h := (mem_twoCocycle_iff_of_trivial ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) c.1).1 c.2 x y z
  simpa [realTwoCochainEval] using congrArg (TrivialLieModule.equiv ℝ 𝔤 ℝ) h

/-- Exposed linear equivalence `(𝔤 × TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ] LieAlgebra.ofTwoCocycle γ`. -/
@[expose] def cocycleProdLinearEquiv (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :
    (𝔤 × TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ] LieAlgebra.ofTwoCocycle γ where
  toFun := LieAlgebra.ofProd γ
  invFun := (LieAlgebra.ofProd γ).symm
  left_inv := (LieAlgebra.ofProd γ).symm_apply_apply
  right_inv := (LieAlgebra.ofProd γ).apply_symm_apply
  map_add' := LieAlgebra.of_add γ
  map_smul' := LieAlgebra.of_smul γ

/-- The affine coadjoint pairing `\langle \mathrm{ad}^*_y (\eta, a), x \rangle =
\eta([x, y]) + a \gamma(x, y)` for `\eta \in \mathfrak{g}^*`, `a \in \mathbb{R}`, and a
`2`-cocycle `\gamma \in Z^2(\mathfrak{g}, \mathbb{R})` (`2.2_The_problem.tex`, line 3). -/
@[expose] def affineCoadjointPairing (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (η : Dual ℝ 𝔤) (a : ℝ) (y x : 𝔤) : ℝ :=
  η ⁅x, y⁆ + a * realTwoCochainEval γ.1 x y

@[simp]
theorem affineCoadjointPairing_apply (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (η : Dual ℝ 𝔤) (a : ℝ) (y x : 𝔤) :
    affineCoadjointPairing γ η a y x = η ⁅x, y⁆ + a * realTwoCochainEval γ.1 x y :=
  rfl

/-- The affine coadjoint stabilizer `\mathfrak{g}_{(\eta, a)} = \{y \in \mathfrak{g} \mid
\forall x \in \mathfrak{g},\, \eta([x, y]) + a \gamma(x, y) = 0\}` as a Lie subalgebra of
`\mathfrak{g}`. -/
def affineCoadjointStabilizer (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (η : Dual ℝ 𝔤) (a : ℝ) : LieSubalgebra ℝ 𝔤 where
  carrier := {y : 𝔤 | ∀ x : 𝔤, affineCoadjointPairing γ η a y x = 0}
  zero_mem' x := by simp [affineCoadjointPairing]
  add_mem' {y₁ y₂} hy₁ hy₂ x := by
    simp only [Set.mem_ofPred_eq, affineCoadjointPairing, lie_add, map_add,
      realTwoCochainEval_add_right] at hy₁ hy₂ ⊢
    linarith [hy₁ x, hy₂ x]
  smul_mem' c {y} hy x := by
    simp only [Set.mem_ofPred_eq, affineCoadjointPairing, lie_smul, map_smul,
      smul_eq_mul, realTwoCochainEval_smul_right] at hy ⊢
    calc
      c * η ⁅x, y⁆ + a * (c * realTwoCochainEval γ.1 x y) =
          c * (η ⁅x, y⁆ + a * realTwoCochainEval γ.1 x y) := by ring
      _ = c * 0 := by rw [hy x]
      _ = 0 := mul_zero c
  lie_mem' {y₁ y₂} hy₁ hy₂ x := by
    simp only [Set.mem_ofPred_eq, affineCoadjointPairing] at hy₁ hy₂ ⊢
    have hjac : ⁅x, ⁅y₁, y₂⁆⁆ = ⁅⁅x, y₁⁆, y₂⁆ - ⁅⁅x, y₂⁆, y₁⁆ := by
      have h1 := lie_jacobi x y₁ y₂
      have hs1 : ⁅y₁, ⁅y₂, x⁆⁆ = ⁅⁅x, y₂⁆, y₁⁆ := by
        rw [← lie_skew y₂ x, lie_neg, ← lie_skew y₁ ⁅x, y₂⁆, neg_neg]
      have hs2 : ⁅y₂, ⁅x, y₁⁆⁆ = -⁅⁅x, y₁⁆, y₂⁆ := by
        rw [← lie_skew y₂ ⁅x, y₁⁆]
      calc
        ⁅x, ⁅y₁, y₂⁆⁆ =
            (⁅x, ⁅y₁, y₂⁆⁆ + ⁅y₁, ⁅y₂, x⁆⁆ + ⁅y₂, ⁅x, y₁⁆⁆) -
              ⁅y₁, ⁅y₂, x⁆⁆ - ⁅y₂, ⁅x, y₁⁆⁆ := by abel
        _ = 0 - ⁅⁅x, y₂⁆, y₁⁆ - -⁅⁅x, y₁⁆, y₂⁆ := by rw [h1, hs1, hs2]
        _ = ⁅⁅x, y₁⁆, y₂⁆ - ⁅⁅x, y₂⁆, y₁⁆ := by abel
    have hcoc : realTwoCochainEval γ.1 x ⁅y₁, y₂⁆ =
        realTwoCochainEval γ.1 ⁅x, y₁⁆ y₂ - realTwoCochainEval γ.1 ⁅x, y₂⁆ y₁ := by
      rw [realTwoCochainEval_cocycle γ x y₁ y₂, realTwoCochainEval_skew γ.1 y₁ ⁅x, y₂⁆]
      ring
    rw [hjac, map_sub, hcoc, mul_sub]
    have h1 := hy₂ ⁅x, y₁⁆
    have h2 := hy₁ ⁅x, y₂⁆
    linarith

@[simp]
theorem mem_affineCoadjointStabilizer_iff (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (η : Dual ℝ 𝔤) (a : ℝ) (y : 𝔤) :
    y ∈ affineCoadjointStabilizer γ η a ↔
      ∀ x : 𝔤, η ⁅x, y⁆ + a * realTwoCochainEval γ.1 x y = 0 :=
  Iff.rfl

/-- On `\mathfrak{g}_{(\eta, a)}`, `\eta([x, y]) = -a \gamma(x, y)`. -/
theorem apply_lie_eq_neg_mul_of_mem_stabilizer
    {γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)} {η : Dual ℝ 𝔤} {a : ℝ}
    {x y : 𝔤} (hy : y ∈ affineCoadjointStabilizer γ η a) :
    η ⁅x, y⁆ = -(a * realTwoCochainEval γ.1 x y) := by
  have h := (mem_affineCoadjointStabilizer_iff γ η a y).1 hy x
  linarith

/-- The linear functional `(\eta, a) \in \widehat{\mathfrak{g}}^*` on the central extension
`\widehat{\mathfrak{g}} = \mathrm{ofTwoCocycle}\,\gamma` (`2.2_The_problem.tex`, line 3). -/
@[expose] def extendedFunctional (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (η : Dual ℝ 𝔤) (a : ℝ) : Dual ℝ (LieAlgebra.ofTwoCocycle γ) where
  toFun v :=
    η ((cocycleProdLinearEquiv γ).symm v).1 +
      a * TrivialLieModule.equiv ℝ 𝔤 ℝ ((cocycleProdLinearEquiv γ).symm v).2
  map_add' u v := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, mul_add]
    ring
  map_smul' r v := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem extendedFunctional_ofProd (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (η : Dual ℝ 𝔤) (a : ℝ) (x : 𝔤) (t : TrivialLieModule ℝ 𝔤 ℝ) :
    extendedFunctional γ η a (LieAlgebra.ofProd γ (x, t)) =
      η x + a * TrivialLieModule.equiv ℝ 𝔤 ℝ t := by
  simp [extendedFunctional, cocycleProdLinearEquiv]

/-- An element `(y, t)` of the central extension `\widehat{\mathfrak{g}}` lies in the coadjoint
annihilator `TauCeti.lieAnnihilator ℝ \widehat{\mathfrak{g}} (\eta, a)` if and only if
`y \in \mathfrak{g}_{(\eta, a)}`. -/
theorem mem_lieAnnihilator_extendedFunctional_iff
    (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (η : Dual ℝ 𝔤) (a : ℝ)
    (v : LieAlgebra.ofTwoCocycle γ) :
    v ∈ lieAnnihilator ℝ (LieAlgebra.ofTwoCocycle γ) (extendedFunctional γ η a) ↔
      ((LieAlgebra.ofProd γ).symm v).1 ∈ affineCoadjointStabilizer γ η a := by
  rw [mem_lieAnnihilator, mem_affineCoadjointStabilizer_iff]
  constructor
  · intro hv x
    have hx := LinearMap.congr_fun hv (LieAlgebra.ofProd γ (x, 0))
    simp only [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero] at hx
    have hbr : ⁅v, LieAlgebra.ofProd γ (x, 0)⁆ =
        LieAlgebra.ofProd γ (⁅((LieAlgebra.ofProd γ).symm v).1, x⁆,
          γ.1 ((LieAlgebra.ofProd γ).symm v).1 x) := by
      conv_lhs => rw [← (LieAlgebra.ofProd γ).apply_symm_apply v]
      simp [LieAlgebra.bracket_ofTwoCocycle, trivial_lie_zero]
    rw [hbr, extendedFunctional_ofProd, ← lie_skew, map_neg,
      ← twoCochain_skew γ.1 x ((LieAlgebra.ofProd γ).symm v).1, map_neg] at hx
    rw [realTwoCochainEval_apply]
    linarith
  · intro hy
    ext w
    simp only [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero]
    have hbr : ⁅v, w⁆ =
        LieAlgebra.ofProd γ (⁅((LieAlgebra.ofProd γ).symm v).1,
          ((LieAlgebra.ofProd γ).symm w).1⁆,
          γ.1 ((LieAlgebra.ofProd γ).symm v).1 ((LieAlgebra.ofProd γ).symm w).1) := by
      conv_lhs =>
        rw [← (LieAlgebra.ofProd γ).apply_symm_apply v,
          ← (LieAlgebra.ofProd γ).apply_symm_apply w]
      simp [LieAlgebra.bracket_ofTwoCocycle, trivial_lie_zero]
    rw [hbr, extendedFunctional_ofProd, ← lie_skew, map_neg,
      ← twoCochain_skew γ.1 ((LieAlgebra.ofProd γ).symm w).1
        ((LieAlgebra.ofProd γ).symm v).1, map_neg]
    have h := hy ((LieAlgebra.ofProd γ).symm w).1
    rw [realTwoCochainEval_apply] at h
    linarith

/-- Canonical central inclusion `ℝ →ₗ[ℝ] LieAlgebra.ofTwoCocycle γ` sending `t : ℝ` to
`LieAlgebra.ofProd γ (0, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t)` (`2.1_The_setup.tex`,
lines 25–27). -/
@[expose] def centralExtensionIncl (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :
    ℝ →ₗ[ℝ] LieAlgebra.ofTwoCocycle γ where
  toFun t := LieAlgebra.ofProd γ (0, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t)
  map_add' t₁ t₂ := by
    rw [map_add]
    have h : ((0 : 𝔤), (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t₁ +
          (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t₂) =
        ((0 : 𝔤), (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t₁) +
          ((0 : 𝔤), (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t₂) :=
      Prod.ext (add_zero 0).symm rfl
    rw [h, LieAlgebra.of_add]
  map_smul' r t := by
    rw [map_smul]
    have h : ((0 : 𝔤), r • (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t) =
        r • ((0 : 𝔤), (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t) :=
      Prod.ext (smul_zero r).symm rfl
    rw [h, LieAlgebra.of_smul]
    rfl

@[simp]
theorem centralExtensionIncl_apply (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (t : ℝ) :
    centralExtensionIncl γ t =
      LieAlgebra.ofProd γ (0, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t) :=
  rfl

theorem centralExtensionIncl_bracket (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (t₁ t₂ : ℝ) :
    ⁅centralExtensionIncl γ t₁, centralExtensionIncl γ t₂⁆ = 0 := by
  rw [centralExtensionIncl_apply, centralExtensionIncl_apply, LieAlgebra.bracket_ofTwoCocycle,
    (LieAlgebra.ofProd γ).symm_apply_apply, (LieAlgebra.ofProd γ).symm_apply_apply]
  simp only [lie_self, map_zero, trivial_lie_zero, add_zero, sub_self]
  exact (cocycleProdLinearEquiv γ).map_zero

theorem centralExtensionIncl_injective (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :
    Function.Injective (centralExtensionIncl γ) := by
  intro t₁ t₂ h
  have h1 := congrArg
    (fun v ↦ TrivialLieModule.equiv ℝ 𝔤 ℝ ((LieAlgebra.ofProd γ).symm v).2) h
  simpa using h1

/-- **Section 2.1 (`2.1_The_setup.tex`, lines 23–27)**: the projection
`\widehat{\mathfrak{g}} \to \mathfrak{g}` of the central extension is surjective. -/
theorem centralExtensionProj_surjective (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :
    Function.Surjective (LieAlgebra.ofTwoCocycle.proj γ) :=
  LieAlgebra.ofTwoCocycle.proj_surjective γ

/-- **Section 2.1 (`2.1_The_setup.tex`, lines 23–27)**: exactness at `\widehat{\mathfrak{g}}`:
the kernel of `LieAlgebra.ofTwoCocycle.proj γ` is the image of
`t ↦ LieAlgebra.ofProd γ (0, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t)`. -/
theorem mem_ker_centralExtensionProj_iff (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (v : LieAlgebra.ofTwoCocycle γ) :
    v ∈ (LieAlgebra.ofTwoCocycle.proj γ).ker ↔
      ∃ t : ℝ, LieAlgebra.ofProd γ (0, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t) = v := by
  rw [LieAlgebra.ofTwoCocycle.mem_ker_proj]
  constructor
  · intro hv
    refine ⟨TrivialLieModule.equiv ℝ 𝔤 ℝ ((LieAlgebra.ofProd γ).symm v).2, ?_⟩
    rw [LinearEquiv.symm_apply_apply]
    have hp : ((0 : 𝔤), ((LieAlgebra.ofProd γ).symm v).2) = (LieAlgebra.ofProd γ).symm v :=
      Prod.ext hv.symm rfl
    rw [hp, (LieAlgebra.ofProd γ).apply_symm_apply]
  · rintro ⟨t, rfl⟩
    simp

/-- Every element in the image of `centralExtensionIncl γ` lies in the center of
`LieAlgebra.ofTwoCocycle γ`. -/
theorem centralExtensionIncl_mem_center (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (t : ℝ) :
    LieAlgebra.ofProd γ (0, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t) ∈
      LieAlgebra.center ℝ (LieAlgebra.ofTwoCocycle γ) := by
  have h := LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement γ (0 : 𝔤)
    ((TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t)
  have h0 : LieAlgebra.ofProd γ ((0 : 𝔤), (0 : TrivialLieModule ℝ 𝔤 ℝ)) = 0 :=
    (cocycleProdLinearEquiv γ).map_zero
  rw [LinearEquiv.apply_symm_apply, h0, zero_add] at h
  rw [h]
  exact Submodule.smul_mem _ t (LieAlgebra.ofTwoCocycle.centralElement_mem_center γ)

/-- The kernel of `LieAlgebra.ofTwoCocycle.proj γ` is contained in the center of
`LieAlgebra.ofTwoCocycle γ`. -/
theorem ker_centralExtensionProj_le_center (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :
    (LieAlgebra.ofTwoCocycle.proj γ).ker ≤ LieAlgebra.center ℝ (LieAlgebra.ofTwoCocycle γ) := by
  intro v hv
  obtain ⟨t, rfl⟩ := (mem_ker_centralExtensionProj_iff γ v).1 hv
  exact centralExtensionIncl_mem_center γ t

/-- **Section 2.1 (`2.1_The_setup.tex`, Eq. (2.5), line 31)**: explicit Lie bracket formula
`[(x, t_1), (y, t_2)]_{\widehat{\mathfrak{g}}} = ([x, y]_{\mathfrak{g}}, c(x, y))` on the
central extension. -/
theorem bracket_ofProd_real (γ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
    (x y : 𝔤) (t₁ t₂ : ℝ) :
    ⁅LieAlgebra.ofProd γ (x, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t₁),
      LieAlgebra.ofProd γ (y, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm t₂)⁆ =
      LieAlgebra.ofProd γ
        (⁅x, y⁆, (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm (realTwoCochainEval γ.1 x y)) := by
  simp [LieAlgebra.bracket_ofTwoCocycle, trivial_lie_zero, realTwoCochainEval]

/-- **Section 2.1 (`2.1_The_setup.tex`, line 34)**: two `2`-cocycles `c₁, c₂ \in Z^2(\mathfrak{g},
\mathbb{R})` are cohomologous if `c₁(x, y) - c₂(x, y) = \beta([x, y])` for some
`\beta \in \mathfrak{g}^*`. -/
@[expose] def AreCohomologousTwoCocycles
    (c₁ c₂ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) : Prop :=
  ∃ β : Dual ℝ 𝔤, ∀ x y : 𝔤,
    realTwoCochainEval c₁.1 x y - realTwoCochainEval c₂.1 x y = β ⁅x, y⁆

theorem areCohomologousTwoCocycles_refl
    (c : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :
    AreCohomologousTwoCocycles c c :=
  ⟨0, fun x y ↦ by simp⟩

theorem areCohomologousTwoCocycles_symm
    {c₁ c₂ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)}
    (h : AreCohomologousTwoCocycles c₁ c₂) :
    AreCohomologousTwoCocycles c₂ c₁ := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨-β, fun x y ↦ ?_⟩
  simp only [LinearMap.neg_apply]
  linarith [hβ x y]

theorem areCohomologousTwoCocycles_trans
    {c₁ c₂ c₃ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)}
    (h₁₂ : AreCohomologousTwoCocycles c₁ c₂) (h₂₃ : AreCohomologousTwoCocycles c₂ c₃) :
    AreCohomologousTwoCocycles c₁ c₃ := by
  obtain ⟨β₁, hβ₁⟩ := h₁₂
  obtain ⟨β₂, hβ₂⟩ := h₂₃
  refine ⟨β₁ + β₂, fun x y ↦ ?_⟩
  simp only [LinearMap.add_apply]
  linarith [hβ₁ x y, hβ₂ x y]

theorem equivalence_areCohomologousTwoCocycles :
    Equivalence (AreCohomologousTwoCocycles (𝔤 := 𝔤)) where
  refl := areCohomologousTwoCocycles_refl
  symm := areCohomologousTwoCocycles_symm
  trans := areCohomologousTwoCocycles_trans

/-- Characterization of `AreCohomologousTwoCocycles` via the Lie algebra cohomology
coboundary operator `LieModule.Cohomology.d₁₂`. -/
theorem areCohomologousTwoCocycles_iff_exists_d₁₂
    (c₁ c₂ : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :
    AreCohomologousTwoCocycles c₁ c₂ ↔
      ∃ α : oneCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ),
        c₁.1 - c₂.1 = d₁₂ ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) α := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨-((TrivialLieModule.equiv ℝ 𝔤 ℝ).symm.toLinearMap.comp β), ?_⟩
    ext x y
    apply (TrivialLieModule.equiv ℝ 𝔤 ℝ).injective
    change TrivialLieModule.equiv ℝ 𝔤 ℝ (c₁.1 x y - c₂.1 x y) =
      TrivialLieModule.equiv ℝ 𝔤 ℝ (d₁₂ ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)
        (-((TrivialLieModule.equiv ℝ 𝔤 ℝ).symm.toLinearMap.comp β)) x y)
    rw [map_sub, d₁₂_apply_apply_ofTrivial]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, neg_neg,
      LinearEquiv.apply_symm_apply]
    exact hβ x y
  · rintro ⟨α, hα⟩
    refine ⟨-(TrivialLieModule.equiv ℝ 𝔤 ℝ).toLinearMap.comp α, fun x y ↦ ?_⟩
    have hxy : TrivialLieModule.equiv ℝ 𝔤 ℝ (c₁.1 x y - c₂.1 x y) =
        TrivialLieModule.equiv ℝ 𝔤 ℝ (d₁₂ ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) α x y) :=
      congrArg (fun f : twoCochain ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) ↦
        TrivialLieModule.equiv ℝ 𝔤 ℝ (f x y)) hα
    rw [map_sub, d₁₂_apply_apply_ofTrivial] at hxy
    simpa [realTwoCochainEval] using hxy

end AffineCoadjoint

section MomentCocycle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **Section 2.1 (`2.1_The_setup.tex`, line 22)**: on a preconnected manifold `M`, the moment
`2`-cocycle `σ.momentCocycle a μ m` of a closed `2`-form `σ` is independent of `m : M`. -/
theorem momentCocycle_eq_of_preconnected [PreconnectedSpace M]
    {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    (hμ : σ.IsMomentMap a μ) (hσ : σ.IsClosed) (m₁ m₂ : M) :
    σ.momentCocycle a μ m₁ = σ.momentCocycle a μ m₂ :=
  hμ.momentCocycle_eq hσ m₁ m₂

/-- Pointwise real-valued constancy of the moment `2`-cocycle on a preconnected manifold. -/
theorem realTwoCochainEval_momentCocycle_eq [PreconnectedSpace M]
    {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    (hμ : σ.IsMomentMap a μ) (hσ : σ.IsClosed) (m₁ m₂ : M) (x y : 𝔤) :
    realTwoCochainEval (σ.momentCocycle a μ m₁) x y =
      realTwoCochainEval (σ.momentCocycle a μ m₂) x y := by
  rw [hμ.momentCocycle_eq hσ m₁ m₂]

/-- **Section 2.1 (`2.1_The_setup.tex`, line 22)**: for a closed `2`-form `σ`, the moment
`2`-cochain `σ.momentCocycle a μ m` is a Lie algebra `2`-cocycle with trivial coefficients
in `ℝ`. -/
theorem momentCocycle_mem_twoCocycle
    {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    (hμ : σ.IsMomentMap a μ) (hσ : σ.IsClosed) (m : M) :
    σ.momentCocycle a μ m ∈ twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) :=
  hμ.momentCocycle_mem_twoCocycle hσ m

end MomentCocycle

/-! ### Section 2.2: Residual Group Action and Moment Map on the Reduced Space -/

/-- **Section 2.2 (`2.2_The_problem.tex`, line 19)**: when `H \trianglelefteq G` is a normal
subgroup acting on `X`, the quotient action `(gH) \cdot (Hx) = H(g \cdot x)` on `X / H` is
well-defined. -/
theorem quotientMulAction_wellDefined {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) [H.Normal] {g₁ g₂ : G} {x₁ x₂ : X}
    (hg : (g₁ : G ⧸ H) = (g₂ : G ⧸ H))
    (hx : MulAction.orbitRel H X x₁ x₂) :
    Quotient.mk (MulAction.orbitRel H X) (g₁ • x₁) =
      Quotient.mk (MulAction.orbitRel H X) (g₂ • x₂) := by
  rw [QuotientGroup.eq] at hg
  obtain ⟨hx_el, rfl⟩ := hx
  rw [Quotient.eq]
  have hmem : g₁ * (hx_el : G) * g₂⁻¹ ∈ H := by
    have h1 : g₂⁻¹ * g₁ ∈ H := by simpa using inv_mem hg
    have h2 : (g₂⁻¹ * g₁) * (hx_el : G) ∈ H := mul_mem h1 hx_el.2
    simpa [mul_assoc] using ‹H.Normal›.conj_mem ((g₂⁻¹ * g₁) * (hx_el : G)) h2 g₂
  refine ⟨⟨g₁ * (hx_el : G) * g₂⁻¹, hmem⟩, ?_⟩
  change (g₁ * (hx_el : G) * g₂⁻¹) • (g₂ • x₂) = g₁ • ((hx_el : G) • x₂)
  simp only [smul_smul, mul_assoc, inv_mul_cancel, mul_one]

/-- **Section 2.2 (`2.2_The_problem.tex`, line 19)**: the residual action of `G ⧸ H` on the
orbit quotient `MulAction.orbitRel.Quotient H X` (kept as an explicit `def` rather than a
global `instance`). -/
@[instance_reducible, expose] def quotientMulAction {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) [H.Normal] :
    MulAction (G ⧸ H) (MulAction.orbitRel.Quotient H X) where
  smul q y := Quotient.lift₂ (s₁ := QuotientGroup.leftRel H) (s₂ := MulAction.orbitRel H X)
    (fun g x ↦ Quotient.mk (MulAction.orbitRel H X) (g • x))
    (fun _ _ _ _ hg hx ↦ quotientMulAction_wellDefined H (Quotient.sound hg) hx) q y
  one_smul y := by
    induction y using Quotient.ind
    change Quotient.mk (MulAction.orbitRel H X) ((1 : G) • _) = _
    rw [one_smul]
  mul_smul q₁ q₂ y := by
    induction q₁ using Quotient.ind
    induction q₂ using Quotient.ind
    induction y using Quotient.ind
    change Quotient.mk (MulAction.orbitRel H X) ((_ * _) • _) =
      Quotient.mk (MulAction.orbitRel H X) (_ • (_ • _))
    rw [mul_smul]

theorem quotientMulAction_smul_mk {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) [H.Normal] (g : G) (x : X) :
    (quotientMulAction (G := G) (X := X) H).smul (g : G ⧸ H)
        (Quotient.mk (MulAction.orbitRel H X) x) =
      Quotient.mk (MulAction.orbitRel H X) (g • x) :=
  rfl

section ResidualMomentMap

variable {E H M E' H' Q E₀ H₀ Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace Z] [ChartedSpace H₀ Z] [IsManifold I₀ ∞ Z]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (𝔥 : LieIdeal ℝ 𝔤)

/-- **Section 2.2 (Residual Hamiltonian action on `\mathcal{M}_\eta`)**: given a smooth
symplectic reduction diagram `Z \xrightarrow{i} M` and `Z \xrightarrow{p} Q` with
`p^* \omega_{red} = i^* \widetilde{\omega}` and surjective differential `dp`, a moment map
`\widetilde{\mu} : M \to \mathfrak{g}^*` with
`i^* \widetilde{\mu} = pr^* \circ \mu_{res} \circ p`
descends to a moment map `\mu_{res} : Q \to (\mathfrak{g}/\mathfrak{h})^*` for the residual
action of `\mathfrak{g}/\mathfrak{h}` (`2.2_The_problem.tex`, lines 23–36). -/
theorem residualMomentMap_isMomentMap
    {σtilde : SmoothTwoForm I M} {σred : SmoothTwoForm J Q}
    {i : Z → M} {p : Z → Q} (hi : ContMDiff I₀ I ∞ i) (hp : ContMDiff I₀ J ∞ p)
    (hpi : SmoothForm.mpullback p hp σred = SmoothForm.mpullback i hi σtilde)
    {a : InfinitesimalAction 𝔤 I M} {μtilde : M → Dual ℝ 𝔤}
    (hμ : σtilde.IsMomentMap a μtilde)
    {ares : InfinitesimalAction (𝔤 ⧸ 𝔥) J Q} {μres : Q → Dual ℝ (𝔤 ⧸ 𝔥)}
    (hμres_smooth : ∀ ξ : 𝔤 ⧸ 𝔥, ContMDiff J 𝓘(ℝ) ∞ fun q ↦ μres q ξ)
    (hdiag : ∀ (z : Z) (x : 𝔤), μtilde (i z) x = μres (p z) (LieIdeal.mkQ 𝔥 x))
    (hlift : ∀ (x : 𝔤) (z : Z), ∃ Y : TangentSpace I₀ z,
      mfderiv I₀ I i z Y = a x (i z) ∧ mfderiv I₀ J p z Y = ares (LieIdeal.mkQ 𝔥 x) (p z))
    (hp_surj : ∀ z : Z, Function.Surjective (mfderiv I₀ J p z))
    (hp_surj_pt : ∀ q : Q, ∃ z : Z, p z = q) :
    σred.IsMomentMap ares μres where
  contMDiff := hμres_smooth
  isHamiltonianVectorField ξ := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective 𝔥.toSubmodule ξ
    refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun q w ↦ ?_
    obtain ⟨z, rfl⟩ := hp_surj_pt q
    obtain ⟨v, rfl⟩ := hp_surj z w
    obtain ⟨Y, hYi, hYp⟩ := hlift x z
    have hcomm : (fun m ↦ μtilde m x) ∘ i = (fun r ↦ μres r (LieIdeal.mkQ 𝔥 x)) ∘ p := by
      ext z'
      exact hdiag z' x
    have heval := SmoothTwoForm.eval₂_mfderiv_eq_mvfderiv_of_mpullback_eq
      hi hp hpi (hμ.isHamiltonianVectorField x) hcomm
      (hμ.mdifferentiableAt x (i z)) ((hμres_smooth (LieIdeal.mkQ 𝔥 x)).mdifferentiableAt
        (by simp)) hYi v
    rwa [hYp] at heval

end ResidualMomentMap

/-! ### Section 2.3.1: Lie Algebra Splitting, Group Factorization & Orbit Symplectomorphism -/

section IntermediateResults

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (𝔥 : LieIdeal ℝ 𝔤)
  (𝔰 : LieSubalgebra ℝ 𝔤)

/-- When `\mathfrak{g} = \mathfrak{s} \oplus \mathfrak{h}` (`IsCompl 𝔰.toSubmodule 𝔥.toSubmodule`),
the quotient projection `\mathfrak{g} \twoheadrightarrow \mathfrak{g}/\mathfrak{h}` restricts to a
Lie algebra isomorphism `\mathfrak{s} \simeqₗ[ℝ] \mathfrak{g}/\mathfrak{h}` (`2.3.1_Intmed_res.tex`,
line 30). -/
@[expose] noncomputable def stabilizerQuotientLieEquiv
    (hcompl : IsCompl 𝔰.toSubmodule 𝔥.toSubmodule) :
    𝔰 ≃ₗ⁅ℝ⁆ (𝔤 ⧸ 𝔥) :=
  LieEquiv.ofBijective ((LieIdeal.mkQ 𝔥).comp 𝔰.incl)
    ⟨fun x₁ x₂ hx ↦ by
      have hsub : ((LieIdeal.mkQ 𝔥).comp 𝔰.incl) (x₁ - x₂) = 0 := by
        rw [map_sub, hx, sub_self]
      rw [LieHom.comp_apply, LieSubalgebra.coe_incl, LieIdeal.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hsub
      have hmem : ((x₁ - x₂ : 𝔰) : 𝔤) ∈ 𝔰.toSubmodule ⊓ 𝔥.toSubmodule := ⟨(x₁ - x₂).2, hsub⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.1 (Subtype.ext hmem),
    fun q ↦ by
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective 𝔥.toSubmodule q
      have htop : g ∈ 𝔰.toSubmodule ⊔ 𝔥.toSubmodule := by
        rw [hcompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨s, hs, h, hh, rfl⟩ := Submodule.mem_sup.1 htop
      refine ⟨⟨s, hs⟩, ?_⟩
      simp only [LieHom.comp_apply, LieSubalgebra.coe_incl, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero 𝔥.toSubmodule).2 hh, add_zero]
      rfl⟩

@[simp]
theorem stabilizerQuotientLieEquiv_apply
    (hcompl : IsCompl 𝔰.toSubmodule 𝔥.toSubmodule) (x : 𝔰) :
    stabilizerQuotientLieEquiv 𝔥 𝔰 hcompl x = LieIdeal.mkQ 𝔥 (x : 𝔤) :=
  rfl

/-- Under `\mathfrak{s} \oplus \mathfrak{h} = \mathfrak{g}`, `\mathfrak{g}` decomposes as the
semidirect sum `\mathfrak{h} \rtimes \mathfrak{s}` via `TauCeti`'s `LieIdeal.semiDirectSumEquiv`
(`2.3.1_Intmed_res.tex`, line 30). -/
noncomputable def semiDirectSumEquivOfComplement
    (hcompl : IsCompl 𝔰.toSubmodule 𝔥.toSubmodule) :
    (↥𝔥 ⋊⁅(LieIdeal.ad 𝔥).comp 𝔰.incl⁆ ↥𝔰) ≃ₗ⁅ℝ⁆ 𝔤 :=
  LieIdeal.semiDirectSumEquiv 𝔥 𝔰 hcompl.symm

/-- Any smooth homomorphism `φ : S →* F` from a path-connected finite-dimensional real Lie
group `S` to a simply connected finite-dimensional real Lie group `F` whose Lie algebra
differential `lieMap φ` is bijective is a covering map and a bijection (`2.3.1_Intmed_res.tex`,
lines 15–31). -/
theorem lieGroupMorphism_bijective_of_lieMap_bijective
    {ES HS S EF HF F : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    [Group S] [LieGroup IS ∞ S] [FiniteDimensional ℝ ES] [PathConnectedSpace S]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
    {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
    [Group F] [LieGroup IF ∞ F] [FiniteDimensional ℝ EF] [SimplyConnectedSpace F]
    (φ : ContMDiffMonoidMorphism IS IF ∞ S F)
    (hφ : Function.Bijective (lieMap φ)) :
    Function.Bijective φ := by
  have hloc : IsLocalHomeomorph φ :=
    (ContMDiffMonoidMorphism.isLocalDiffeomorph_of_lieMap_bijective φ hφ).isLocalHomeomorph
  have hopen : IsOpenMap φ := hloc.isOpenMap
  let _ : IsTopologicalGroup F := topologicalGroup_of_lieGroup IF ∞
  let R : OpenSubgroup F := ⟨MonoidHom.range φ.toMonoidHom, hopen.isOpen_range⟩
  have hne : (R : Set F).Nonempty := ⟨1, 1, map_one _⟩
  have hsurj : Function.Surjective φ := fun y ↦ by
    have hy : y ∈ (R : Set F) := (R.isClopen.eq_univ hne).symm ▸ Set.mem_univ y
    exact hy
  have hdisc : IsDiscrete (φ.toMonoidHom.ker : Set S) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    refine ⟨(hloc.localInverseAt y).target, (hloc.localInverseAt y).open_target, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzU, hzker⟩
      exact hloc.injOn_localInverseAt_target hzU hloc.self_mem_localInverseAt_target
        (hzker.trans hy.symm)
    · rintro rfl
      exact ⟨hloc.self_mem_localInverseAt_target, hy⟩
  let _ : IsTopologicalGroup S := topologicalGroup_of_lieGroup IS ∞
  have hcov : IsCoveringMap φ :=
    ((hopen.isQuotientMap hloc.continuous
      hsurj).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hdisc).isCoveringMap
  exact ⟨hcov.injective, hsurj⟩

/-- **Section 2.3.1 (Unlabelled Lemma, `2.3.1_Intmed_res.tex`, lines 15–31)**: given finite-
dimensional smooth real Lie groups `S` (path-connected), `G`, and `F` (simply connected), a
smooth group homomorphism `π : G →* F` with kernel `H = ker π`, and a smooth group
homomorphism `ι : S →* G` such that `lieMap (π.comp ι)` is bijective, the composite
`π.comp ι : S →* F` is bijective, `(range ι) ⊓ H = ⊥`, and
`G = (range ι) * H = H * (range ι)`. -/
theorem lieGroupFactorization_of_lieMap_bijective
    {ES HS S EG HG G EF HF F : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    [Group S] [LieGroup IS ∞ S] [FiniteDimensional ℝ ES] [PathConnectedSpace S]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
    [Group G]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
    {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
    [Group F] [LieGroup IF ∞ F] [FiniteDimensional ℝ EF] [SimplyConnectedSpace F]
    (π : ContMDiffMonoidMorphism IG IF ∞ G F)
    (ι : ContMDiffMonoidMorphism IS IG ∞ S G)
    (H : Subgroup G) (hH : π.toMonoidHom.ker = H)
    (hlie : Function.Bijective (lieMap (π.comp ι))) :
    Function.Bijective (π.comp ι) ∧
      Disjoint (MonoidHom.range ι.toMonoidHom) H ∧
      (∀ g : G, ∃ (s : S) (h : G), h ∈ H ∧ g = ι s * h) ∧
      (∀ g : G, ∃ (h : G) (s : S), h ∈ H ∧ g = h * ι s) := by
  have hbij : Function.Bijective (π.comp ι) :=
    lieGroupMorphism_bijective_of_lieMap_bijective (π.comp ι) hlie
  refine ⟨hbij, ?_, ?_, ?_⟩
  · rw [Subgroup.disjoint_def]
    rintro g ⟨s, rfl⟩ hgH
    rw [← hH, MonoidHom.mem_ker] at hgH
    have hs1 : s = 1 := hbij.1 (by
      rw [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply, Function.comp_apply,
        map_one, map_one]
      exact hgH)
    subst hs1
    exact map_one ι
  · intro g
    obtain ⟨s, hs⟩ := hbij.2 (π g)
    refine ⟨s, (ι s)⁻¹ * g, ?_, by simp⟩
    rw [← hH, MonoidHom.mem_ker, map_mul, map_inv]
    have hcomp : π (ι s) = π g := by
      rwa [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply] at hs
    exact inv_mul_eq_one.2 hcomp
  · intro g
    obtain ⟨s, hs⟩ := hbij.2 (π g)
    refine ⟨g * (ι s)⁻¹, s, ?_, by simp⟩
    rw [← hH, MonoidHom.mem_ker, map_mul, map_inv]
    have hcomp : π (ι s) = π g := by
      rwa [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply] at hs
    exact mul_inv_eq_one.2 hcomp.symm

/-- Banach Lie group generalization of `lieGroupMorphism_bijective_of_lieMap_bijective`
(`2.3.1_Intmed_res.tex`, lines 15–31): any smooth homomorphism `φ : S →* F` from a path-connected
Banach real Lie group `S` to a simply connected Banach real Lie group `F` whose tangent Lie
algebra differential `φ.groupLieAlgebraLieHom` is bijective is a covering map and a bijection. -/
theorem lieGroupMorphism_bijective_of_groupLieAlgebraLieHom_bijective
    {ES HS S EF HF F : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    [Group S] [LieGroup IS ∞ S] [PathConnectedSpace S]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [CompleteSpace EF] [TopologicalSpace HF]
    {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
    [Group F] [LieGroup IF ∞ F] [SimplyConnectedSpace F]
    (φ : ContMDiffMonoidMorphism IS IF ∞ S F)
    (hφ : Function.Bijective φ.groupLieAlgebraLieHom) :
    Function.Bijective φ := by
  have : BoundarylessManifold IS S := ContMDiffMul.boundarylessManifold
  let fCLM : ES →L[ℝ] EF :=
    (tangentSpaceCastModel IF (1 : F)).toContinuousLinearMap.comp
      ((φ.toMonoidHom.groupLieAlgebraMap IS IF).comp
        (tangentSpaceCastModel IS (1 : S)).symm.toContinuousLinearMap)
  have hbij_f : Function.Bijective fCLM := by
    have h1 : Function.Bijective (φ.toMonoidHom.groupLieAlgebraMap IS IF) := by
      simpa [ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom] using hφ
    exact (tangentSpaceCastModel IF (1 : F)).bijective.comp
      (h1.comp (tangentSpaceCastModel IS (1 : S)).symm.bijective)
  let e0 : ES ≃L[ℝ] EF :=
    ContinuousLinearEquiv.ofBijective fCLM
      (LinearMap.ker_eq_bot.mpr hbij_f.1) (LinearMap.range_eq_top.mpr hbij_f.2)
  let e : TangentSpace IS (1 : S) ≃L[ℝ] TangentSpace IF (φ 1) :=
    (tangentSpaceCastModel IS (1 : S)).trans
      (e0.trans (tangentSpaceCastModel IF (φ 1)).symm)
  have hmf : (e : TangentSpace IS (1 : S) →L[ℝ] TangentSpace IF (φ 1)) = mfderiv IS IF φ 1 := by
    ext v
    change (tangentSpaceCastModel IF (φ 1)).symm
        (e0 (tangentSpaceCastModel IS (1 : S) v)) = mfderiv IS IF φ 1 v
    dsimp only [e0]
    rw [ContinuousLinearEquiv.coeFn_ofBijective]
    exact φ.toMonoidHom.groupLieAlgebraMap_apply IS v
  have hloc1 : IsLocalDiffeomorphAt IS IF ∞ φ 1 :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq φ.contMDiff_toFun.contMDiffOn isOpen_univ
      (Set.mem_univ 1) BoundarylessManifold.isInteriorPoint (by simp) hmf
  have hloc : IsLocalHomeomorph φ :=
    ((φ.toMonoidHom.isLocalDiffeomorph_iff_isLocalDiffeomorphAt 1).2 hloc1).isLocalHomeomorph
  have hopen : IsOpenMap φ := hloc.isOpenMap
  let _ : IsTopologicalGroup F := topologicalGroup_of_lieGroup IF ∞
  let R : OpenSubgroup F := ⟨MonoidHom.range φ.toMonoidHom, hopen.isOpen_range⟩
  have hne : (R : Set F).Nonempty := ⟨1, 1, map_one _⟩
  have hsurj : Function.Surjective φ := fun y ↦ by
    have hy : y ∈ (R : Set F) := (R.isClopen.eq_univ hne).symm ▸ Set.mem_univ y
    exact hy
  have hdisc : IsDiscrete (φ.toMonoidHom.ker : Set S) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    refine ⟨(hloc.localInverseAt y).target, (hloc.localInverseAt y).open_target, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzU, hzker⟩
      exact hloc.injOn_localInverseAt_target hzU hloc.self_mem_localInverseAt_target
        (hzker.trans hy.symm)
    · rintro rfl
      exact ⟨hloc.self_mem_localInverseAt_target, hy⟩
  let _ : IsTopologicalGroup S := topologicalGroup_of_lieGroup IS ∞
  have hcov : IsCoveringMap φ :=
    ((hopen.isQuotientMap hloc.continuous
      hsurj).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hdisc).isCoveringMap
  exact ⟨hcov.injective, hsurj⟩

/-- Banach Lie group generalization of `lieGroupFactorization_of_lieMap_bijective`
(`2.3.1_Intmed_res.tex`, lines 15–31): given Banach smooth real Lie groups `S` (path-connected),
`G`, and `F` (simply connected), without assuming finite-dimensionality, if
`(π.comp ι).groupLieAlgebraLieHom` is bijective, then `π.comp ι : S →* F` is bijective,
`(range ι) ⊓ H = ⊥`, and `G = (range ι) * H = H * (range ι)`. -/
theorem lieGroupFactorization_of_groupLieAlgebraLieHom_bijective
    {ES HS S EG HG G EF HF F : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    [Group S] [LieGroup IS ∞ S] [PathConnectedSpace S]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
    [Group G]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [CompleteSpace EF] [TopologicalSpace HF]
    {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
    [Group F] [LieGroup IF ∞ F] [SimplyConnectedSpace F]
    (π : ContMDiffMonoidMorphism IG IF ∞ G F)
    (ι : ContMDiffMonoidMorphism IS IG ∞ S G)
    (H : Subgroup G) (hH : π.toMonoidHom.ker = H)
    (hlie : Function.Bijective (π.comp ι).groupLieAlgebraLieHom) :
    Function.Bijective (π.comp ι) ∧
      Disjoint (MonoidHom.range ι.toMonoidHom) H ∧
      (∀ g : G, ∃ (s : S) (h : G), h ∈ H ∧ g = ι s * h) ∧
      (∀ g : G, ∃ (h : G) (s : S), h ∈ H ∧ g = h * ι s) := by
  have hbij : Function.Bijective (π.comp ι) :=
    lieGroupMorphism_bijective_of_groupLieAlgebraLieHom_bijective (π.comp ι) hlie
  refine ⟨hbij, ?_, ?_, ?_⟩
  · rw [Subgroup.disjoint_def]
    rintro g ⟨s, rfl⟩ hgH
    rw [← hH, MonoidHom.mem_ker] at hgH
    have hs1 : s = 1 := hbij.1 (by
      rw [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply, Function.comp_apply,
        map_one, map_one]
      exact hgH)
    subst hs1
    exact map_one ι
  · intro g
    obtain ⟨s, hs⟩ := hbij.2 (π g)
    refine ⟨s, (ι s)⁻¹ * g, ?_, by simp⟩
    rw [← hH, MonoidHom.mem_ker, map_mul, map_inv]
    have hcomp : π (ι s) = π g := by
      rwa [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply] at hs
    exact inv_mul_eq_one.2 hcomp
  · intro g
    obtain ⟨s, hs⟩ := hbij.2 (π g)
    refine ⟨g * (ι s)⁻¹, s, ?_, by simp⟩
    rw [← hH, MonoidHom.mem_ker, map_mul, map_inv]
    have hcomp : π (ι s) = π g := by
      rwa [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply] at hs
    exact mul_inv_eq_one.2 hcomp.symm

/-- **Section 2.3.1 (Unlabelled Lemma, `2.3.1_Intmed_res.tex`, lines 15–31)**: if
`H \trianglelefteq G` is a normal subgroup and `S \le G` is a subgroup whose projection onto
`G/H` is bijective (as obtained by Lie integration of `\mathfrak{g}_{(\eta, a)} \simeq \mathfrak{f}`
when `F` and `G_{(\eta, a)}` are connected and simply connected), then `S \cap H = \{1\}` and
`G = S \cdot H = H \cdot S`. -/
theorem groupFactorization_of_quotientBijective {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (S : Subgroup G)
    (hbij : Function.Bijective (fun s : S ↦ QuotientGroup.mk (s := H) (s : G))) :
    Disjoint S H ∧
      (∀ g : G, ∃ (s : S) (h : H), g = (s : G) * (h : G)) ∧
      (∀ g : G, ∃ (h : H) (s : S), g = (h : G) * (s : G)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Subgroup.disjoint_def]
    intro g hgS hgH
    have heq : QuotientGroup.mk (s := H) ((⟨g, hgS⟩ : S) : G) =
        QuotientGroup.mk (s := H) ((1 : S) : G) := by
      simp [(QuotientGroup.eq_one_iff g).2 hgH]
    exact congrArg Subtype.val (hbij.1 heq)
  · intro g
    obtain ⟨s, hs⟩ := hbij.2 (QuotientGroup.mk (s := H) g)
    have hmem : (s : G)⁻¹ * g ∈ H := (QuotientGroup.eq).1 hs
    exact ⟨s, ⟨(s : G)⁻¹ * g, hmem⟩, by simp⟩
  · intro g
    obtain ⟨s, hs⟩ := hbij.2 (QuotientGroup.mk (s := H) g)
    have hmem : g * (s : G)⁻¹ ∈ H := by
      have h1 : (s : G)⁻¹ * g ∈ H := (QuotientGroup.eq).1 hs
      simpa [mul_assoc] using ‹H.Normal›.conj_mem ((s : G)⁻¹ * g) h1 (s : G)
    exact ⟨⟨g * (s : G)⁻¹, hmem⟩, s, by simp⟩

/-- **Section 2.3.1 (`2.3.1_Intmed_res.tex`, Eq. (2.9), line 36)**: if `G = H \cdot S` and
`S` fixes `x`, then the `G`-orbit of `x` coincides with the `H`-orbit of `x`. -/
theorem orbit_eq_of_factorization {G X : Type*} [Group G] [MulAction G X]
    (H S : Subgroup G) (hfac : ∀ g : G, ∃ (h : H) (s : S), g = (h : G) * (s : G))
    {x : X} (hfix : ∀ s : S, (s : G) • x = x) :
    MulAction.orbit G x = MulAction.orbit H x := by
  ext y
  simp only [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨h, s, rfl⟩ := hfac g
    exact ⟨h, by rw [mul_smul, hfix s]; rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(h : G), rfl⟩

/-! ### Proposition `SympOfOrbs`: Symplectomorphism of Coadjoint Orbits -/

section SympOfOrbs

variable (γg : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))
  (γh : twoCocycle ℝ 𝔥 (TrivialLieModule ℝ 𝔥 ℝ))
  (η : Dual ℝ 𝔤) (a : ℝ)

/-- Restriction of the `2`-cocycle `\gamma_{\mathfrak{g}}` to `\mathfrak{h} \times \mathfrak{h}`
agrees with `\gamma_{\mathfrak{h}}` (`2.3.1_Intmed_res.tex`, Proposition 1). -/
@[expose] def CocycleRestrictsTo : Prop :=
  ∀ x y : 𝔥, realTwoCochainEval γg.1 x y = realTwoCochainEval γh.1 x y

/-- When `\mathfrak{g}_{(\eta, a)} \oplus \mathfrak{h} = \mathfrak{g}` and
`\gamma_{\mathfrak{g}}|_{\mathfrak{h} \times \mathfrak{h}} = \gamma_{\mathfrak{h}}`, the
affine coadjoint stabilizer `\mathfrak{h}_{(\eta, a)}` of `(\eta|_{\mathfrak{h}}, a)` in
`\mathfrak{h}` is trivial (`2.3.1_Intmed_res.tex`, lines 67–69). -/
theorem subalgebraStabilizer_eq_bot
    (hcompl : IsCompl (affineCoadjointStabilizer γg η a).toSubmodule 𝔥.toSubmodule)
    (hres : CocycleRestrictsTo 𝔥 γg γh) :
    affineCoadjointStabilizer γh (η.comp 𝔥.toSubmodule.subtype) a = ⊥ := by
  rw [LieSubalgebra.eq_bot_iff]
  intro y hy
  have hy_mem : (y : 𝔤) ∈ affineCoadjointStabilizer γg η a := by
    rw [mem_affineCoadjointStabilizer_iff]
    intro z
    have hz_top : z ∈ (affineCoadjointStabilizer γg η a).toSubmodule ⊔ 𝔥.toSubmodule := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨s, hs, h, hh, rfl⟩ := Submodule.mem_sup.1 hz_top
    have hs_eq : η ⁅s, (y : 𝔤)⁆ + a * realTwoCochainEval γg.1 s (y : 𝔤) = 0 := by
      rw [← lie_skew, map_neg, realTwoCochainEval_skew γg.1 s (y : 𝔤)]
      have h0 := (mem_affineCoadjointStabilizer_iff γg η a s).1 hs (y : 𝔤)
      linarith
    have hh_eq : η ⁅h, (y : 𝔤)⁆ + a * realTwoCochainEval γg.1 h (y : 𝔤) = 0 := by
      have h0 := (mem_affineCoadjointStabilizer_iff γh (η.comp 𝔥.toSubmodule.subtype) a y).1 hy
        ⟨h, hh⟩
      simp only [LinearMap.comp_apply] at h0
      rw [hres ⟨h, hh⟩ y]
      exact h0
    rw [add_lie, map_add, realTwoCochainEval_add_left, mul_add]
    linarith
  have hinf : (y : 𝔤) ∈ (affineCoadjointStabilizer γg η a).toSubmodule ⊓ 𝔥.toSubmodule :=
    ⟨hy_mem, y.2⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hinf
  exact Subtype.ext hinf

/-- The linear isomorphism `\mathfrak{h} \simeqₗ[ℝ] \widehat{\mathfrak{g}} \⧸
\widehat{\mathfrak{g}}_{(\eta, a)}` identifying the algebraic tangent model of
`\mathcal{O}^H_{(\eta, a)}` with that of `\mathcal{O}^G_{(\eta, a)}` under
`\mathfrak{g}_{(\eta, a)} \oplus \mathfrak{h} = \mathfrak{g}` (`2.3.1_Intmed_res.tex`,
Eq. (2.10), line 68). -/
@[expose] noncomputable def orbitTangentModelEquiv
    (hcompl : IsCompl (affineCoadjointStabilizer γg η a).toSubmodule 𝔥.toSubmodule) :
    𝔥 ≃ₗ[ℝ]
      (LieAlgebra.ofTwoCocycle γg ⧸
        (lieAnnihilator ℝ (LieAlgebra.ofTwoCocycle γg)
          (extendedFunctional γg η a)).toSubmodule) :=
  LinearEquiv.ofBijective
    ((Submodule.mkQ _).comp
      ((cocycleProdLinearEquiv γg).toLinearMap.comp
        ((LinearMap.inl ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)).comp 𝔥.toSubmodule.subtype)))
    ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h ↦ by
      have hsub : Submodule.Quotient.mk
          (p := (lieAnnihilator ℝ (LieAlgebra.ofTwoCocycle γg)
            (extendedFunctional γg η a)).toSubmodule)
          (cocycleProdLinearEquiv γg (y₁ - y₂, 0)) = 0 := by
        have hdiff : cocycleProdLinearEquiv γg (y₁ - y₂, 0) =
            cocycleProdLinearEquiv γg (y₁, 0) - cocycleProdLinearEquiv γg (y₂, 0) := by
          rw [← map_sub, Prod.mk_sub_mk, sub_zero]
        rw [hdiff, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact h
      rw [Submodule.Quotient.mk_eq_zero, LieSubalgebra.mem_toSubmodule,
        mem_lieAnnihilator_extendedFunctional_iff] at hsub
      change ((LieAlgebra.ofProd γg).symm (LieAlgebra.ofProd γg (y₁ - y₂, 0))).1 ∈ _ at hsub
      rw [(LieAlgebra.ofProd γg).symm_apply_apply] at hsub
      have hinf : y₁ - y₂ ∈ (affineCoadjointStabilizer γg η a).toSubmodule ⊓ 𝔥.toSubmodule :=
        ⟨hsub, sub_mem hy₁ hy₂⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hinf
      exact Subtype.ext (sub_eq_zero.1 hinf),
    fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      set x := ((cocycleProdLinearEquiv γg).symm v).1
      set t := ((cocycleProdLinearEquiv γg).symm v).2
      have hx_top : x ∈ (affineCoadjointStabilizer γg η a).toSubmodule ⊔ 𝔥.toSubmodule := by
        rw [hcompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨s, hs, h, hh, hsh⟩ := Submodule.mem_sup.1 hx_top
      refine ⟨⟨h, hh⟩, ?_⟩
      change Submodule.Quotient.mk (cocycleProdLinearEquiv γg (h, 0)) = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, LieSubalgebra.mem_toSubmodule,
        mem_lieAnnihilator_extendedFunctional_iff]
      have hdiff : cocycleProdLinearEquiv γg (h, 0) - v =
          cocycleProdLinearEquiv γg (-s, -t) := by
        conv_lhs => rw [← (cocycleProdLinearEquiv γg).apply_symm_apply v]
        rw [← map_sub, Prod.mk_sub_mk]
        congr 1
        ext <;> simp [x, t, ← hsh]
      rw [hdiff]
      change ((LieAlgebra.ofProd γg).symm (LieAlgebra.ofProd γg (-s, -t))).1 ∈ _
      rw [(LieAlgebra.ofProd γg).symm_apply_apply]
      exact neg_mem hs⟩

@[simp]
theorem orbitTangentModelEquiv_apply
    (hcompl : IsCompl (affineCoadjointStabilizer γg η a).toSubmodule 𝔥.toSubmodule) (y : 𝔥) :
    orbitTangentModelEquiv 𝔥 γg η a hcompl y =
      Submodule.Quotient.mk (LieAlgebra.ofProd γg ((y : 𝔤), 0)) :=
  rfl

/-- Linear isomorphism `\mathfrak{h} \simeqₗ[ℝ] \widehat{\mathfrak{h}} \⧸
\widehat{\mathfrak{h}}_{(\eta, a)}` identifying `\mathfrak{h}` with the tangent model of
`\mathcal{O}^H_{(\eta, a)}`. -/
@[expose] noncomputable def subalgebraOrbitTangentModelEquiv
    (hcompl : IsCompl (affineCoadjointStabilizer γg η a).toSubmodule 𝔥.toSubmodule)
    (hres : CocycleRestrictsTo 𝔥 γg γh) :
    𝔥 ≃ₗ[ℝ]
      (LieAlgebra.ofTwoCocycle γh ⧸
        (lieAnnihilator ℝ (LieAlgebra.ofTwoCocycle γh)
          (extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a)).toSubmodule) :=
  LinearEquiv.ofBijective
    ((Submodule.mkQ _).comp
      ((cocycleProdLinearEquiv γh).toLinearMap.comp
        (LinearMap.inl ℝ 𝔥 (TrivialLieModule ℝ 𝔥 ℝ))))
    ⟨fun y₁ y₂ h ↦ by
      have hsub : Submodule.Quotient.mk
          (p := (lieAnnihilator ℝ (LieAlgebra.ofTwoCocycle γh)
            (extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a)).toSubmodule)
          (cocycleProdLinearEquiv γh (y₁ - y₂, 0)) = 0 := by
        have hdiff : cocycleProdLinearEquiv γh (y₁ - y₂, 0) =
            cocycleProdLinearEquiv γh (y₁, 0) - cocycleProdLinearEquiv γh (y₂, 0) := by
          rw [← map_sub, Prod.mk_sub_mk, sub_zero]
        rw [hdiff, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact h
      rw [Submodule.Quotient.mk_eq_zero, LieSubalgebra.mem_toSubmodule,
        mem_lieAnnihilator_extendedFunctional_iff] at hsub
      change ((LieAlgebra.ofProd γh).symm (LieAlgebra.ofProd γh (y₁ - y₂, 0))).1 ∈ _ at hsub
      rw [(LieAlgebra.ofProd γh).symm_apply_apply,
        subalgebraStabilizer_eq_bot 𝔥 γg γh η a hcompl hres, LieSubalgebra.mem_bot] at hsub
      exact sub_eq_zero.1 hsub,
    fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨((cocycleProdLinearEquiv γh).symm v).1, ?_⟩
      change Submodule.Quotient.mk
          (cocycleProdLinearEquiv γh (((cocycleProdLinearEquiv γh).symm v).1, 0)) =
        Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, LieSubalgebra.mem_toSubmodule,
        mem_lieAnnihilator_extendedFunctional_iff]
      have hdiff : cocycleProdLinearEquiv γh (((cocycleProdLinearEquiv γh).symm v).1, 0) - v =
          cocycleProdLinearEquiv γh (0, -((cocycleProdLinearEquiv γh).symm v).2) := by
        conv_lhs => rw [← (cocycleProdLinearEquiv γh).apply_symm_apply v]
        rw [← map_sub, Prod.mk_sub_mk]
        congr 1
        ext <;> simp
      rw [hdiff]
      change ((LieAlgebra.ofProd γh).symm
        (LieAlgebra.ofProd γh (0, -((cocycleProdLinearEquiv γh).symm v).2))).1 ∈ _
      rw [(LieAlgebra.ofProd γh).symm_apply_apply]
      exact zero_mem _⟩

@[simp]
theorem subalgebraOrbitTangentModelEquiv_apply
    (hcompl : IsCompl (affineCoadjointStabilizer γg η a).toSubmodule 𝔥.toSubmodule)
    (hres : CocycleRestrictsTo 𝔥 γg γh) (y : 𝔥) :
    subalgebraOrbitTangentModelEquiv 𝔥 γg γh η a hcompl hres y =
      Submodule.Quotient.mk (LieAlgebra.ofProd γh (y, 0)) :=
  rfl

/-- **Section 2.3.1, Proposition 1 (`2.3.1_Intmed_res.tex`, lines 41–86)**:
under `\mathfrak{g}_{(\eta, a)} \oplus \mathfrak{h} = \mathfrak{g}` and
`\gamma_{\mathfrak{g}}|_{\mathfrak{h} \times \mathfrak{h}} = \gamma_{\mathfrak{h}}`, the canonical
linear isomorphism between the algebraic tangent model of `\mathcal{O}^H_{(\eta, a)}` and that of
`\mathcal{O}^G_{(\eta, a)}` is a symplectomorphism for the Kirillov–Kostant–Souriau symplectic
forms (`Module.Dual.kksSymplecticForm`). -/
theorem kksSymplecticForm_orbitEquiv
    (hcompl : IsCompl (affineCoadjointStabilizer γg η a).toSubmodule 𝔥.toSubmodule)
    (hres : CocycleRestrictsTo 𝔥 γg γh) :
    SymplecticForm.IsSymplectomorphism
      ((extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a).kksSymplecticForm.transport
        (subalgebraOrbitTangentModelEquiv 𝔥 γg γh η a hcompl hres).symm)
      (extendedFunctional γg η a).kksSymplecticForm
      (orbitTangentModelEquiv 𝔥 γg η a hcompl) := by
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro x y
  simp only [SymplecticForm.transport_apply, LinearEquiv.symm_symm,
    subalgebraOrbitTangentModelEquiv_apply, orbitTangentModelEquiv_apply,
    Module.Dual.kksSymplecticForm_toBilinForm, Module.Dual.kksForm_mk,
    LieAlgebra.bracket_ofTwoCocycle, trivial_lie_zero, extendedFunctional_ofProd,
    (LieAlgebra.ofProd γg).symm_apply_apply, (LieAlgebra.ofProd γh).symm_apply_apply]
  have h1 : η ⁅(x : 𝔤), (y : 𝔤)⁆ = η.comp 𝔥.toSubmodule.subtype ⁅x, y⁆ := rfl
  have h2 := hres x y
  simp only [realTwoCochainEval_apply] at h2
  rw [add_zero, sub_zero, add_zero, sub_zero, h1]
  exact congrArg (fun r ↦ η.comp 𝔥.toSubmodule.subtype ⁅x, y⁆ + a * r) h2

/-- Direct symplectomorphism between
`(extendedFunctional γh (η|_{\mathfrak{h}}) a).kksSymplecticForm` and
`(extendedFunctional γg η a).kksSymplecticForm` along the canonical equivalence of algebraic
tangent models (`2.3.1_Intmed_res.tex`, Proposition 1, lines 41–86). -/
theorem kksSymplecticForm_orbitEquiv_direct
    (hcompl : IsCompl (affineCoadjointStabilizer γg η a).toSubmodule 𝔥.toSubmodule)
    (hres : CocycleRestrictsTo 𝔥 γg γh) :
    SymplecticForm.IsSymplectomorphism
      (extendedFunctional γh (η.comp 𝔥.toSubmodule.subtype) a).kksSymplecticForm
      (extendedFunctional γg η a).kksSymplecticForm
      ((subalgebraOrbitTangentModelEquiv 𝔥 γg γh η a hcompl hres).symm.trans
        (orbitTangentModelEquiv 𝔥 γg η a hcompl)) := by
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro q₁ q₂
  have h := (SymplecticForm.isSymplectomorphism_iff.1
    (kksSymplecticForm_orbitEquiv 𝔥 γg γh η a hcompl hres))
    ((subalgebraOrbitTangentModelEquiv 𝔥 γg γh η a hcompl hres).symm q₁)
    ((subalgebraOrbitTangentModelEquiv 𝔥 γg γh η a hcompl hres).symm q₂)
  simpa using h

end SympOfOrbs

end IntermediateResults

/-! ### Section 2.3.2: Main Theorem -/

section MainTheorem

variable {E H M E' H' Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (𝔥 : LieIdeal ℝ 𝔤)
  (γg : twoCocycle ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) (η : Dual ℝ 𝔤) (a : ℝ)

/-- **Section 2.3.2, Theorem 1 (exact identity with shifting-trick orbit term)**:
let `(\mathcal{M}, \sigma)` carry a Hamiltonian action of `\mathfrak{g}` with moment map
`\mu : \mathcal{M} \to \mathfrak{g}^*`, and let `\mathcal{M}' = \mu_H^{-1}(\eta)/H` carry the
residual Hamiltonian action of `\mathfrak{g}/\mathfrak{h}` with residual moment map
`\overline{\mu} : \mathcal{M}' \to (\mathfrak{g}/\mathfrak{h})^*` satisfying
`\langle \overline{\mu}(p(m)), pr(x) \rangle = \langle \mu(m) - \eta, x \rangle` on the level
`\mu_H^{-1}(\eta)`. Then for any `x, y \in \mathfrak{g}_{(\eta, a)}`, the residual `2`-cocycle
`c_{res}(pr(x), pr(y))` and the restricted stabilizer `2`-cocycle `c_{stab}(x, y)` satisfy
`c_{res}(pr(x), pr(y)) = c_{stab}(x, y) - a\,\gamma_{\mathfrak{g}}(x, y)`. -/
theorem residualCocycle_eq_stabCocycle_sub
    {σ : SmoothTwoForm I M} {aM : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    {σred : SmoothTwoForm J Q} {ares : InfinitesimalAction (𝔤 ⧸ 𝔥) J Q}
    {μres : Q → Dual ℝ (𝔤 ⧸ 𝔥)}
    (m : M) (q : Q)
    (hform : ∀ x y : affineCoadjointStabilizer γg η a,
      SmoothBundleForm.eval₂ σred q (ares (LieIdeal.mkQ 𝔥 (x : 𝔤)) q)
          (ares (LieIdeal.mkQ 𝔥 (y : 𝔤)) q) =
        SmoothBundleForm.eval₂ σ m (aM (x : 𝔤) m) (aM (y : 𝔤) m))
    (hmom : ∀ z : affineCoadjointStabilizer γg η a,
      μres q (LieIdeal.mkQ 𝔥 (z : 𝔤)) = μ m (z : 𝔤) - η (z : 𝔤))
    (x y : affineCoadjointStabilizer γg η a) :
    realTwoCochainEval (σred.momentCocycle ares μres q)
        (LieIdeal.mkQ 𝔥 (x : 𝔤)) (LieIdeal.mkQ 𝔥 (y : 𝔤)) =
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γg η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γg η a).incl.toLinearMap) m)
        x y - a * realTwoCochainEval γg.1 x y := by
  simp only [realTwoCochainEval_apply, SmoothTwoForm.momentCocycle_apply,
    LinearEquiv.apply_symm_apply, InfinitesimalAction.comp_apply,
    LieSubalgebra.coe_incl, LinearMap.comp_apply, LieHom.coe_toLinearMap,
    LieSubalgebra.coe_bracket]
  have hmxy := hmom ⁅x, y⁆
  simp only [LieSubalgebra.coe_bracket] at hmxy
  rw [← LieHom.map_lie (LieIdeal.mkQ 𝔥), hform x y, hmxy]
  have hlie : η (⁅(x : 𝔤), (y : 𝔤)⁆) =
      -(a * TrivialLieModule.equiv ℝ 𝔤 ℝ (γg.1 (x : 𝔤) (y : 𝔤))) :=
    apply_lie_eq_neg_mul_of_mem_stabilizer y.2
  linarith

/-- **Section 2.3.2, Theorem 1 (`2.3.2_The_theorem.tex`, lines 7–24)**:
when the central extension cocycle `\gamma_{\mathfrak{g}}` vanishes on
`\mathfrak{g}_{(\eta, a)} \times \mathfrak{g}_{(\eta, a)}` (as holds in Section 3,
`3.0_Intro_The_gr_and_the_alg.tex`, line 176), the residual `2`-cocycle `c_{res}` on
`\mathcal{M}'` coincides identically with the stabilizer `2`-cocycle `c_{stab}` on
`\mathcal{M}` under the isomorphism `\mathfrak{g}_{(\eta, a)} \simeq \mathfrak{g}/\mathfrak{h}`. -/
theorem residualCocycle_eq_stabCocycle
    {σ : SmoothTwoForm I M} {aM : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    {σred : SmoothTwoForm J Q} {ares : InfinitesimalAction (𝔤 ⧸ 𝔥) J Q}
    {μres : Q → Dual ℝ (𝔤 ⧸ 𝔥)}
    (m : M) (q : Q)
    (hform : ∀ x y : affineCoadjointStabilizer γg η a,
      SmoothBundleForm.eval₂ σred q (ares (LieIdeal.mkQ 𝔥 (x : 𝔤)) q)
          (ares (LieIdeal.mkQ 𝔥 (y : 𝔤)) q) =
        SmoothBundleForm.eval₂ σ m (aM (x : 𝔤) m) (aM (y : 𝔤) m))
    (hmom : ∀ z : affineCoadjointStabilizer γg η a,
      μres q (LieIdeal.mkQ 𝔥 (z : 𝔤)) = μ m (z : 𝔤) - η (z : 𝔤))
    (hγ_vanish : ∀ x y : affineCoadjointStabilizer γg η a,
      realTwoCochainEval γg.1 x y = 0)
    (x y : affineCoadjointStabilizer γg η a) :
    realTwoCochainEval (σred.momentCocycle ares μres q)
        (LieIdeal.mkQ 𝔥 (x : 𝔤)) (LieIdeal.mkQ 𝔥 (y : 𝔤)) =
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γg η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γg η a).incl.toLinearMap) m)
        x y := by
  rw [residualCocycle_eq_stabCocycle_sub 𝔥 γg η a m q hform hmom x y, hγ_vanish x y,
    mul_zero, sub_zero]

/-- **Section 2.3.2 (`2.3.2_The_theorem.tex`, Theorem 1)**: the difference
between `c_{res}(\mathrm{pr}(x), \mathrm{pr}(y))` and `c_{stab}(x, y)` on
`\mathfrak{g}_{(\eta, a)}` is the exact coboundary `\eta([x, y])` of
`\eta|_{\mathfrak{g}_{(\eta, a)}}`. -/
theorem residualCocycle_cohomologous_stabCocycle
    {σ : SmoothTwoForm I M} {aM : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    {σred : SmoothTwoForm J Q} {ares : InfinitesimalAction (𝔤 ⧸ 𝔥) J Q}
    {μres : Q → Dual ℝ (𝔤 ⧸ 𝔥)}
    (m : M) (q : Q)
    (hform : ∀ x y : affineCoadjointStabilizer γg η a,
      SmoothBundleForm.eval₂ σred q (ares (LieIdeal.mkQ 𝔥 (x : 𝔤)) q)
          (ares (LieIdeal.mkQ 𝔥 (y : 𝔤)) q) =
        SmoothBundleForm.eval₂ σ m (aM (x : 𝔤) m) (aM (y : 𝔤) m))
    (hmom : ∀ z : affineCoadjointStabilizer γg η a,
      μres q (LieIdeal.mkQ 𝔥 (z : 𝔤)) = μ m (z : 𝔤) - η (z : 𝔤))
    (x y : affineCoadjointStabilizer γg η a) :
    realTwoCochainEval (σred.momentCocycle ares μres q)
        (LieIdeal.mkQ 𝔥 (x : 𝔤)) (LieIdeal.mkQ 𝔥 (y : 𝔤)) -
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γg η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γg η a).incl.toLinearMap) m)
        x y = η ⁅(x : 𝔤), (y : 𝔤)⁆ := by
  have hsub := residualCocycle_eq_stabCocycle_sub 𝔥 γg η a m q hform hmom x y
  have hlie : η ⁅(x : 𝔤), (y : 𝔤)⁆ = -(a * realTwoCochainEval γg.1 x y) :=
    apply_lie_eq_neg_mul_of_mem_stabilizer y.2
  linarith

/-- Pullback of a real-valued `2`-cocycle along a Lie algebra homomorphism. -/
@[expose] def pullbackTwoCocycle {𝔤₁ 𝔤₂ : Type*} [LieRing 𝔤₁] [LieAlgebra ℝ 𝔤₁]
    [LieRing 𝔤₂] [LieAlgebra ℝ 𝔤₂] (φ : 𝔤₁ →ₗ⁅ℝ⁆ 𝔤₂)
    (c : twoCocycle ℝ 𝔤₂ (TrivialLieModule ℝ 𝔤₂ ℝ)) :
    twoCocycle ℝ 𝔤₁ (TrivialLieModule ℝ 𝔤₁ ℝ) where
  val :=
    { val :=
        { toFun x :=
            { toFun y :=
                (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).symm (realTwoCochainEval c.1 (φ x) (φ y))
              map_add' y₁ y₂ := by
                rw [map_add, realTwoCochainEval_add_right, map_add]
              map_smul' r y := by
                rw [map_smul, realTwoCochainEval_smul_right, ← smul_eq_mul, map_smul]
                rfl }
          map_add' x₁ x₂ := by
            ext y
            change (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).symm
                (realTwoCochainEval c.1 (φ (x₁ + x₂)) (φ y)) =
              (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).symm (realTwoCochainEval c.1 (φ x₁) (φ y)) +
                (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).symm (realTwoCochainEval c.1 (φ x₂) (φ y))
            rw [map_add, realTwoCochainEval_add_left, map_add]
          map_smul' r x := by
            ext y
            change (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).symm
                (realTwoCochainEval c.1 (φ (r • x)) (φ y)) =
              r • (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).symm (realTwoCochainEval c.1 (φ x) (φ y))
            conv_lhs => rw [map_smul]
            rw [realTwoCochainEval_skew c.1 (r • φ x) (φ y),
              realTwoCochainEval_smul_right, ← mul_neg,
              ← realTwoCochainEval_skew c.1 (φ x) (φ y), ← smul_eq_mul, map_smul] }
      property x := by
        change (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).symm (realTwoCochainEval c.1 (φ x) (φ x)) = 0
        rw [realTwoCochainEval_self, map_zero] }
  property := by
    rw [mem_twoCocycle_iff_of_trivial]
    intro x y z
    apply (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).injective
    rw [map_add]
    change realTwoCochainEval c.1 (φ x) (φ ⁅y, z⁆) =
      realTwoCochainEval c.1 (φ ⁅x, y⁆) (φ z) + realTwoCochainEval c.1 (φ y) (φ ⁅x, z⁆)
    rw [LieHom.map_lie, LieHom.map_lie, LieHom.map_lie]
    exact realTwoCochainEval_cocycle c (φ x) (φ y) (φ z)

theorem pullbackTwoCocycle_apply {𝔤₁ 𝔤₂ : Type*} [LieRing 𝔤₁] [LieAlgebra ℝ 𝔤₁]
    [LieRing 𝔤₂] [LieAlgebra ℝ 𝔤₂] (φ : 𝔤₁ →ₗ⁅ℝ⁆ 𝔤₂)
    (c : twoCocycle ℝ 𝔤₂ (TrivialLieModule ℝ 𝔤₂ ℝ)) (x y : 𝔤₁) :
    realTwoCochainEval (pullbackTwoCocycle φ c).1 x y = realTwoCochainEval c.1 (φ x) (φ y) :=
  (TrivialLieModule.equiv ℝ 𝔤₁ ℝ).apply_symm_apply _

/-- The pulled-back residual `2`-cocycle and the stabilizer `2`-cocycle are always cohomologous
in `H^2(\mathfrak{g}_{(\eta, a)}, \mathbb{R})`. -/
theorem residualCocycle_areCohomologousTwoCocycles
    [CompleteSpace E] [CompleteSpace E']
    {σ : SmoothTwoForm I M} {aM : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    (hμ : σ.IsMomentMap (aM.comp (affineCoadjointStabilizer γg η a).incl)
      (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γg η a).incl.toLinearMap))
    (hσ : σ.IsClosed)
    {σred : SmoothTwoForm J Q} {ares : InfinitesimalAction (𝔤 ⧸ 𝔥) J Q}
    {μres : Q → Dual ℝ (𝔤 ⧸ 𝔥)}
    (hμred : σred.IsMomentMap ares μres) (hσred : σred.IsClosed)
    (m : M) (q : Q)
    (hform : ∀ x y : affineCoadjointStabilizer γg η a,
      SmoothBundleForm.eval₂ σred q (ares (LieIdeal.mkQ 𝔥 (x : 𝔤)) q)
          (ares (LieIdeal.mkQ 𝔥 (y : 𝔤)) q) =
        SmoothBundleForm.eval₂ σ m (aM (x : 𝔤) m) (aM (y : 𝔤) m))
    (hmom : ∀ z : affineCoadjointStabilizer γg η a,
      μres q (LieIdeal.mkQ 𝔥 (z : 𝔤)) = μ m (z : 𝔤) - η (z : 𝔤)) :
    AreCohomologousTwoCocycles
      (pullbackTwoCocycle ((LieIdeal.mkQ 𝔥).comp (affineCoadjointStabilizer γg η a).incl)
        ⟨σred.momentCocycle ares μres q, hμred.momentCocycle_mem_twoCocycle hσred q⟩)
      ⟨σ.momentCocycle (aM.comp (affineCoadjointStabilizer γg η a).incl)
        (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γg η a).incl.toLinearMap) m,
        hμ.momentCocycle_mem_twoCocycle hσ m⟩ := by
  refine ⟨η.comp (affineCoadjointStabilizer γg η a).incl.toLinearMap, fun x y ↦ ?_⟩
  rw [pullbackTwoCocycle_apply]
  exact residualCocycle_cohomologous_stabCocycle 𝔥 γg η a m q hform hmom x y

/-- **Section 2.3.2, Theorem 1 via the symplectic reduction diagram**:
deriving the form compatibility `hform` directly from `p^* \sigma_{red} = i^* \sigma`
(`hpi`) and tangent vector lifts `hlift` on the reduction level `Z`. -/
theorem residualCocycle_eq_stabCocycle_sub_of_reductionDiagram
    {E₀ H₀ Z : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace Z] [ChartedSpace H₀ Z]
    [IsManifold I₀ ∞ Z]
    {σ : SmoothTwoForm I M} {aM : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    {σred : SmoothTwoForm J Q} {ares : InfinitesimalAction (𝔤 ⧸ 𝔥) J Q}
    {μres : Q → Dual ℝ (𝔤 ⧸ 𝔥)}
    {i : Z → M} {p : Z → Q} (hi : ContMDiff I₀ I ∞ i) (hp : ContMDiff I₀ J ∞ p)
    (hpi : SmoothForm.mpullback p hp σred = SmoothForm.mpullback i hi σ)
    (z : Z)
    (hlift : ∀ x : affineCoadjointStabilizer γg η a, ∃ Y : TangentSpace I₀ z,
      mfderiv I₀ I i z Y = aM (x : 𝔤) (i z) ∧
        mfderiv I₀ J p z Y = ares (LieIdeal.mkQ 𝔥 (x : 𝔤)) (p z))
    (hmom : ∀ z' : affineCoadjointStabilizer γg η a,
      μres (p z) (LieIdeal.mkQ 𝔥 (z' : 𝔤)) = μ (i z) (z' : 𝔤) - η (z' : 𝔤))
    (x y : affineCoadjointStabilizer γg η a) :
    realTwoCochainEval (σred.momentCocycle ares μres (p z))
        (LieIdeal.mkQ 𝔥 (x : 𝔤)) (LieIdeal.mkQ 𝔥 (y : 𝔤)) =
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γg η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γg η a).incl.toLinearMap) (i z))
        x y - a * realTwoCochainEval γg.1 x y := by
  have hform : ∀ x' y' : affineCoadjointStabilizer γg η a,
      SmoothBundleForm.eval₂ σred (p z) (ares (LieIdeal.mkQ 𝔥 (x' : 𝔤)) (p z))
          (ares (LieIdeal.mkQ 𝔥 (y' : 𝔤)) (p z)) =
        SmoothBundleForm.eval₂ σ (i z) (aM (x' : 𝔤) (i z)) (aM (y' : 𝔤) (i z)) := by
    intro x' y'
    obtain ⟨Yx, hYxi, hYxp⟩ := hlift x'
    obtain ⟨Yy, hYyi, hYyp⟩ := hlift y'
    have heq : (SmoothForm.mpullback p hp σred).1 z ![Yx, Yy] =
        (SmoothForm.mpullback i hi σ).1 z ![Yx, Yy] := by
      rw [hpi]
    rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply] at heq
    simp only [SmoothBundleForm.eval₂_apply]
    have h1 : (fun k : Fin 2 ↦ mfderiv I₀ J p z (![Yx, Yy] k)) =
        ![ares (LieIdeal.mkQ 𝔥 (x' : 𝔤)) (p z),
          ares (LieIdeal.mkQ 𝔥 (y' : 𝔤)) (p z)] := by
      ext k
      fin_cases k <;> simp [hYxp, hYyp]
    have h2 : (fun k : Fin 2 ↦ mfderiv I₀ I i z (![Yx, Yy] k)) =
        ![aM (x' : 𝔤) (i z), aM (y' : 𝔤) (i z)] := by
      ext k
      fin_cases k <;> simp [hYxi, hYyi]
    rwa [h1, h2] at heq
  exact residualCocycle_eq_stabCocycle_sub 𝔥 γg η a (i z) (p z) hform hmom x y

/-- **Section 2.3.2, Theorem 1 via the symplectic reduction diagram (vanishing
central cocycle case)**: when `\gamma_{\mathfrak{g}}` vanishes on
`\mathfrak{g}_{(\eta, a)}`, `c_{res}` and `c_{stab}` coincide along the reduction diagram. -/
theorem residualCocycle_eq_stabCocycle_of_reductionDiagram
    {E₀ H₀ Z : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace Z] [ChartedSpace H₀ Z]
    [IsManifold I₀ ∞ Z]
    {σ : SmoothTwoForm I M} {aM : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
    {σred : SmoothTwoForm J Q} {ares : InfinitesimalAction (𝔤 ⧸ 𝔥) J Q}
    {μres : Q → Dual ℝ (𝔤 ⧸ 𝔥)}
    {i : Z → M} {p : Z → Q} (hi : ContMDiff I₀ I ∞ i) (hp : ContMDiff I₀ J ∞ p)
    (hpi : SmoothForm.mpullback p hp σred = SmoothForm.mpullback i hi σ)
    (z : Z)
    (hlift : ∀ x : affineCoadjointStabilizer γg η a, ∃ Y : TangentSpace I₀ z,
      mfderiv I₀ I i z Y = aM (x : 𝔤) (i z) ∧
        mfderiv I₀ J p z Y = ares (LieIdeal.mkQ 𝔥 (x : 𝔤)) (p z))
    (hmom : ∀ z' : affineCoadjointStabilizer γg η a,
      μres (p z) (LieIdeal.mkQ 𝔥 (z' : 𝔤)) = μ (i z) (z' : 𝔤) - η (z' : 𝔤))
    (hγ_vanish : ∀ x y : affineCoadjointStabilizer γg η a,
      realTwoCochainEval γg.1 x y = 0)
    (x y : affineCoadjointStabilizer γg η a) :
    realTwoCochainEval (σred.momentCocycle ares μres (p z))
        (LieIdeal.mkQ 𝔥 (x : 𝔤)) (LieIdeal.mkQ 𝔥 (y : 𝔤)) =
      realTwoCochainEval
        (σ.momentCocycle (aM.comp (affineCoadjointStabilizer γg η a).incl)
          (fun m' ↦ (μ m').comp (affineCoadjointStabilizer γg η a).incl.toLinearMap) (i z))
        x y := by
  rw [residualCocycle_eq_stabCocycle_sub_of_reductionDiagram 𝔥 γg η a hi hp hpi z hlift hmom x y,
    hγ_vanish x y, mul_zero, sub_zero]

end MainTheorem

end Papers.arxiv_2509_16169
