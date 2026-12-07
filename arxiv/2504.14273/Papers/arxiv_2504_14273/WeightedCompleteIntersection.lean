module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Jinzenji, Ken Kuwata, "Elliptic
   Virtual Structure Constants and Gromov-Witten Invariants for Complete Intersections in
   Weighted Projective Space", arXiv:2504.14273v5, https://arxiv.org/abs/2504.14273, DOI:
   https://doi.org/10.3842/SIGMA.2026.023. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.VirtualDimension
public import PaperLib.AlgebraicGeometry.Threefold.WeightedHypersurface
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weighted Complete Intersections, Toric Singularities, Chern Classes, and Selection Rules

This module formalizes under standard Lean axioms the geometric, toric, cohomological, and
topological structures of weighted projective spaces $P(a_1, \dots, a_N)$ and weighted complete
intersections $P(a_1, \dots, a_N \mid k_1, \dots, k_m)$ from M. Jinzenji and K. Kuwata,
*"Elliptic Virtual Structure Constants and Gromov–Witten Invariants for Complete Intersections in
Weighted Projective Space"*, SIGMA 22 (2026), 023 (`arXiv:2504.14273v5`).

## Main declarations

- **Weighted projective orbit spaces and schemes**: `weightedOrbitSetoid`,
  `WeightedProjOrbitSpace`, `mkWeightedProj`, `nontrivial_weightedProjOrbitSpace`,
  `ambientWeightedProjScheme`, `ambientWeightedProjSchemeHom`.
- **Toric polytope $\Delta^*$, cones, singular strata, and degree-$1$ Chow exact sequence**:
  `toricRayInt`, `sum_weight_smul_toricRayInt`, `toricRayReal`, `toricPolytope`, `toricConeReal`,
  `toricLatticeSpan`, `IsSingularToricStratum`, `coordZeroStratum`, `toricSingularLocus`,
  `weightsP1112`, `isSingularToricStratum_weightsP1112_iff_of_ssubset`,
  `coordZeroStratum_weightsP1112`, `weightsP11125`, `singPtP11125_four`, `singPtP11125_five`,
  `singPtP11125_four_ne_five`, `toricSingularLocus_weightsP11125`, `toricDivisorMap`,
  `weightDegreeMap`, `exact_toricDivisorMap_weightDegreeMap`, `finrank_quotient_toricDivisorMap`.
- **Weighted complete intersection subschemes and explicit Calabi–Yau / Fano models**:
  `IsAdmissibleAmbient`, `IsCalabiYauWCI`, `IsFanoWCI`, `wciDim`, `firstChernCoeff`,
  `WeightedCompleteIntersection`, `WeightedCompleteIntersection.homIdeal`,
  `WeightedCompleteIntersection.subscheme`, `WeightedCompleteIntersection.subschemeι`,
  `WeightedCompleteIntersection.orbitZeroLocus`, `WeightedCompleteIntersection.IsQuasiSmoothOnCone`,
  `cyP11112_6`, `cyP11114_8`, `cyP11125_10`, `wciP11112_22`.
- **Total Chern class power series and Gromov–Witten selection rules**:
  `totalChernSeries`, `chernCoeff`, `chernPowerDiff`, `totalChernSeries_mul_denom`,
  `chernCoeff_zero`, `chernCoeff_one`, `chernCoeff_two`, `chernCoeff_three`,
  `genusOneDegreeZeroConst`, `gwExpectedDim`, `SatisfiesGWSelectionRule`,
  `satisfiesGWSelectionRule_zero_iff`, `satisfiesGWSelectionRule_one_iff`.

## Source correspondence

Source file: `sigma26-023.tex` (`arXiv:2504.14273v5`).

- Section 2, lines 91–102: `weightedOrbitSetoid`, `WeightedProjOrbitSpace`, `mkWeightedProj`,
  `ambientWeightedProjScheme`.
- Section 2, lines 103–121: `toricRayInt`, `toricPolytope`, `toricConeReal`, `toricLatticeSpan`,
  `IsSingularToricStratum`, `coordZeroStratum`,
  `isSingularToricStratum_weightsP1112_iff_of_ssubset`, `coordZeroStratum_weightsP1112`.
- Section 2, lines 122–127: `toricDivisorMap`, `weightDegreeMap`, `injective_toricDivisorMap`,
  `surjective_weightDegreeMap`, `exact_toricDivisorMap_weightDegreeMap`,
  `finrank_quotient_toricDivisorMap`.
- Section 2, lines 128–145: `IsAdmissibleAmbient`, `WeightedCompleteIntersection`, `cyP11112_6`,
  `cyP11114_8`, `cyP11125_10`.
- Section 3, lines 164–173, 225–229, 255–261 & Section 4.2, lines 344–350: `totalChernSeries`,
  `chernCoeff`, `genusOneDegreeZeroConst`, `gwExpectedDim`, `SatisfiesGWSelectionRule`.

## Formalization Notes

1. **Singular locus of $P(1, 1, 1, 2, 5)$ (`sigma26-023.tex`, Section 2, line 120)**:
   Line 120 states that the singular locus of the weighted projective spaces treated in the paper is
   always a single point. On $P(1, 1, 1, 2, 5)$ (line 143 and Section 5.2), criterion (i) produces
   two distinct isolated singular points $(0 : 0 : 0 : 1 : 0)$ and $(0 : 0 : 0 : 0 : 1)$
   (`isSingularToricStratum_weightsP11125_four`, `isSingularToricStratum_weightsP11125_five`,
   `singPtP11125_four_ne_five`, `toricSingularLocus_weightsP11125`), both avoided by `cyP11125_10`.
2. **Expected dimension and selection rules (`sigma26-023.tex`, Section 3, lines 165, 170–171,
   227)**:
   - *Erratum 2a*: Equation `(2.1)` omits $(1 - g)$ before $N - m - 1$; at $g = 1$ it disagrees
     with line 228 iff $N - m - 1 \neq 0$ (`unscaledEq21SelectionRule_one_iff_of_satisfies`,
     `erratum2a_counterexample_P11112_2`).
   - *Erratum 2b*: Line 227 writes $+ N - m - 2$ instead of $+ N - m - 4$ at $g = 0$, failing on
     $P(1, 1, 1, 1, 2 \mid 2)$ at $d = 1$, $n = (0, 0, 0, 2)$ where Table 1 has $N^0_{1, 0, 2} = 1$
     (`not_shiftedLine227GenusZeroRule_of_satisfies`, `erratum2b_counterexample_P11112_2`).
-/

@[expose] public section

namespace Papers.arxiv_2504_14273

open scoped BigOperators

/-! ### 1. Weighted Projective Orbit Space and Ambient Scheme -/

section WeightedProjectiveSpace

/-- Standard basis vector `Pi.single i 1` in $\mathbb{C}^N$ is nonzero. -/
lemma single_one_ne_zero {N : ℕ} (i : Fin N) :
    (Pi.single i (1 : ℂ) : Fin N → ℂ) ≠ 0 := by
  intro h
  have hi := congr_fun h i
  simp at hi

/-- Equivalence relation on $\mathbb{C}^N \setminus \{0\}$ induced by the weighted
$\mathbb{C}^\times$-action $\lambda \cdot x_i = \lambda^{a_i} x_i$. -/
def weightedOrbitSetoid {N : ℕ} (a : Fin N → ℕ) : Setoid {x : Fin N → ℂ // x ≠ 0} where
  r x y := ∃ c : ℂˣ, (fun i ↦ (c : ℂ) ^ (a i) * x.val i) = y.val
  iseqv := by
    refine ⟨fun x ↦ ⟨1, by ext i; simp⟩, fun ⟨c, hc⟩ ↦ ⟨c⁻¹, ?_⟩,
      fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₂ * c₁, ?_⟩⟩
    · ext i; rw [← congr_fun hc i, ← mul_assoc, ← mul_pow]; simp
    · ext i; rw [Units.val_mul, mul_pow, mul_assoc, congr_fun hc₁ i, congr_fun hc₂ i]

/-- Unfolding of the orbit relation in `weightedOrbitSetoid`. -/
lemma weightedOrbitSetoid_rel_iff {N : ℕ} (a : Fin N → ℕ) (x y : {x : Fin N → ℂ // x ≠ 0}) :
    (weightedOrbitSetoid a).r x y ↔ ∃ c : ℂˣ, (fun i ↦ (c : ℂ) ^ (a i) * x.val i) = y.val :=
  Iff.rfl

/-- Complex weighted projective space $P(a_0, \dots, a_{N-1}) = (\mathbb{C}^N \setminus \{0\}) /
\mathbb{C}^\times$. -/
def WeightedProjOrbitSpace {N : ℕ} (a : Fin N → ℕ) : Type :=
  Quotient (weightedOrbitSetoid a)

/-- Homogeneous coordinate projection $(x_0 : \dots : x_{N-1}) \in P(a_0, \dots, a_{N-1})$. -/
def mkWeightedProj {N : ℕ} (a : Fin N → ℕ) (x : Fin N → ℂ) (hx : x ≠ 0) :
    WeightedProjOrbitSpace a :=
  Quotient.mk (weightedOrbitSetoid a) ⟨x, hx⟩

/-- Definitional unfolding of `mkWeightedProj`. -/
lemma mkWeightedProj_def {N : ℕ} (a : Fin N → ℕ) (x : Fin N → ℂ) (hx : x ≠ 0) :
    mkWeightedProj a x hx = Quotient.mk (weightedOrbitSetoid a) ⟨x, hx⟩ := rfl

/-- Orbit equality criterion in `WeightedProjOrbitSpace a`. -/
@[simp, grind =]
theorem mkWeightedProj_eq_iff {N : ℕ} {a : Fin N → ℕ} {x y : Fin N → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    mkWeightedProj a x hx = mkWeightedProj a y hy ↔
      ∃ c : ℂˣ, (fun i ↦ (c : ℂ) ^ (a i) * x i) = y :=
  Quotient.eq

/-- Pointwise coordinate form of `mkWeightedProj_eq_iff`. -/
theorem mkWeightedProj_eq_iff_forall {N : ℕ} {a : Fin N → ℕ} {x y : Fin N → ℂ} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    mkWeightedProj a x hx = mkWeightedProj a y hy ↔
      ∃ c : ℂˣ, ∀ i : Fin N, (c : ℂ) ^ (a i) * x i = y i :=
  (mkWeightedProj_eq_iff hx hy).trans
    ⟨fun ⟨c, hc⟩ ↦ ⟨c, congr_fun hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, funext hc⟩⟩

/-- For $N \ge 2$, the weighted projective orbit space $P(a_0, \dots, a_{N-1})$ is nontrivial. -/
theorem nontrivial_weightedProjOrbitSpace {N : ℕ} (a : Fin N → ℕ) (hN : 2 ≤ N) :
    Nontrivial (WeightedProjOrbitSpace a) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  refine ⟨mkWeightedProj a (Pi.single i₀ 1) (single_one_ne_zero i₀),
    mkWeightedProj a (Pi.single i₁ 1) (single_one_ne_zero i₁), ?_⟩
  rw [ne_eq, mkWeightedProj_eq_iff_forall]
  rintro ⟨_, hc⟩
  have h01 : i₁ ≠ i₀ := by simp [i₀, i₁]
  have h := hc i₁; simp [Pi.single_eq_of_ne h01] at h

/-- Canonical `Nontrivial` instance on `WeightedProjOrbitSpace a` when $N = n + 2 \ge 2$. -/
instance instNontrivialWeightedProjOrbitSpace {n : ℕ} (a : Fin (n + 2) → ℕ) :
    Nontrivial (WeightedProjOrbitSpace a) :=
  nontrivial_weightedProjOrbitSpace a (by omega)

/-- Scheme-theoretic ambient weighted projective space $\mathbb{P}_{\mathbb{C}}(a)$. -/
noncomputable def ambientWeightedProjScheme {N : ℕ} (a : Fin N → ℕ) :
    AlgebraicGeometry.Scheme.{0} :=
  AlgebraicGeometry.weightedProjScheme ℂ a

/-- Definitional unfolding of `ambientWeightedProjScheme`. -/
lemma ambientWeightedProjScheme_def {N : ℕ} (a : Fin N → ℕ) :
    ambientWeightedProjScheme a = AlgebraicGeometry.weightedProjScheme ℂ a := rfl

/-- Structure morphism $\mathbb{P}_{\mathbb{C}}(a) \to \mathrm{Spec}(\mathbb{C})$. -/
noncomputable def ambientWeightedProjSchemeHom {N : ℕ} (a : Fin N → ℕ) :
    ambientWeightedProjScheme a ⟶ AlgebraicGeometry.Spec (.of ℂ) :=
  AlgebraicGeometry.weightedProjSchemeHom ℂ a

end WeightedProjectiveSpace

/-! ### 2. Toric Polytope $\Delta^*$, Cones, Singular Strata, and Degree-$1$ Chow Sequence -/

section ToricGeometryAndChow

/-- Integral ray generators $v_0, \dots, v_n \in \mathbb{Z}^n$ of the toric fan of
$P(a_0, \dots, a_n)$, with $v_0 = (-a_1, \dots, -a_n)$ and $v_{j+1} = e_j$. -/
def toricRayInt {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (j : Fin n) : ℤ :=
  if i = 0 then -(a j.succ : ℤ) else if i = j.succ then 1 else 0

/-- First toric ray $v_0 = (-a_1, \dots, -a_n)$. -/
@[simp, grind =]
lemma toricRayInt_zero {n : ℕ} (a : Fin (n + 1) → ℕ) (j : Fin n) :
    toricRayInt a 0 j = -(a j.succ : ℤ) := rfl

/-- Subsequent toric rays $v_{i+1} = e_i$. -/
@[simp, grind =]
lemma toricRayInt_succ {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin n) :
    toricRayInt a i.succ = Pi.single i (1 : ℤ) := by
  ext j; simp [toricRayInt, Fin.succ_ne_zero, Pi.single_apply, eq_comm]

/-- When $a_0 = 1$, the weighted integral linear relation $\sum_{i=0}^n a_i v_i = 0$ holds. -/
theorem sum_weight_smul_toricRayInt {n : ℕ} {a : Fin (n + 1) → ℕ} (ha0 : a 0 = 1) :
    ∑ i : Fin (n + 1), (a i : ℤ) • toricRayInt a i = 0 := by
  ext j
  rw [Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    toricRayInt_zero, ha0]
  have hsum : ∑ i : Fin n, ((a i.succ : ℤ) • toricRayInt a i.succ) j = (a j.succ : ℤ) := by
    simp [Pi.single_apply]
  rw [hsum]; ring

/-- Real ray generators $v_0, \dots, v_n \in \mathbb{R}^n$ obtained by casting `toricRayInt a`. -/
def toricRayReal {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : Fin n → ℝ :=
  fun j ↦ (toricRayInt a i j : ℝ)

/-- Evaluation formula for `toricRayReal`. -/
@[simp, grind =]
lemma toricRayReal_apply {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (j : Fin n) :
    toricRayReal a i j = (toricRayInt a i j : ℝ) := rfl

/-- Real weighted linear relation $\sum_{i=0}^n a_i v_i = 0$ when $a_0 = 1$. -/
theorem sum_weight_smul_toricRayReal {n : ℕ} {a : Fin (n + 1) → ℕ} (ha0 : a 0 = 1) :
    ∑ i : Fin (n + 1), (a i : ℝ) • toricRayReal a i = 0 := by
  ext j
  have h := congr_fun (sum_weight_smul_toricRayInt ha0) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    toricRayReal_apply] at h ⊢
  exact_mod_cast h

/-- Toric polytope $\Delta^* = \mathrm{conv}\{v_0, \dots, v_n\} \subset \mathbb{R}^n$. -/
def toricPolytope {n : ℕ} (a : Fin (n + 1) → ℕ) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range (toricRayReal a))

/-- Definitional unfolding of `toricPolytope`. -/
lemma toricPolytope_def {n : ℕ} (a : Fin (n + 1) → ℕ) :
    toricPolytope a = convexHull ℝ (Set.range (toricRayReal a)) := rfl

/-- Every ray generator $v_i$ belongs to $\Delta^*$, and $0 \in \Delta^*$ when $a_0 = 1$. -/
theorem zero_mem_toricPolytope {n : ℕ} {a : Fin (n + 1) → ℕ} (ha0 : a 0 = 1) :
    (0 : Fin n → ℝ) ∈ toricPolytope a := by
  rw [toricPolytope_def, convexHull_range_eq_exists_affineCombination]
  let S : ℝ := ∑ i : Fin (n + 1), (a i : ℝ)
  have hS : 0 < S := by
    have h0 := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ (a i : ℝ))
      (fun i _ ↦ Nat.cast_nonneg (a i)) (Finset.mem_univ 0)
    rw [ha0, Nat.cast_one] at h0; linarith
  have h1 : ∑ i : Fin (n + 1), (a i : ℝ) / S = 1 := by
    rw [← Finset.sum_div]; exact div_self hS.ne'
  refine ⟨Finset.univ, fun i ↦ (a i : ℝ) / S, fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hS.le,
    h1, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h1]; ext j
  have h := congr_fun (sum_weight_smul_toricRayReal ha0) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, div_eq_inv_mul,
    mul_assoc, ← Finset.mul_sum] at h ⊢
  rw [h, mul_zero]

/-- Nonnegative real cone $\langle v_i \mid i \in S \rangle_{\mathbb{R}_{\ge 0}} \subset
\mathbb{R}^n$. -/
def toricConeReal {n : ℕ} (a : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) : Set (Fin n → ℝ) :=
  {v | ∃ u : Fin (n + 1) → ℝ, (∀ i ∈ S, 0 ≤ u i) ∧ ∑ i ∈ S, u i • toricRayReal a i = v}

/-- Membership characterization for `toricConeReal`. -/
@[simp, grind =]
lemma mem_toricConeReal_iff {n : ℕ} (a : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1)))
    (v : Fin n → ℝ) :
    v ∈ toricConeReal a S ↔
      ∃ u : Fin (n + 1) → ℝ, (∀ i ∈ S, 0 ≤ u i) ∧ ∑ i ∈ S, u i • toricRayReal a i = v :=
  Iff.rfl

/-- Integral lattice subgroup $\sum_{i \in S} \mathbb{Z} v_i \le \mathbb{Z}^n$. -/
def toricLatticeSpan {n : ℕ} (a : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) :
    AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.closure (toricRayInt a '' (S : Set (Fin (n + 1))))

/-- `z ∈ toricLatticeSpan a S` iff `z` is an integral linear combination of the rays in `S`. -/
theorem mem_toricLatticeSpan_iff {n : ℕ} (a : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1)))
    (z : Fin n → ℤ) :
    z ∈ toricLatticeSpan a S ↔ ∃ c : Fin (n + 1) → ℤ, ∑ i ∈ S, c i • toricRayInt a i = z := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · let H : AddSubgroup (Fin n → ℤ) :=
      { carrier := {w | ∃ c : Fin (n + 1) → ℤ, ∑ i ∈ S, c i • toricRayInt a i = w}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
          ⟨c₁ + c₂, by rw [← hc₁, ← hc₂, ← Finset.sum_add_distrib]; exact
            Finset.sum_congr rfl fun _ _ ↦ add_smul _ _ _⟩
        neg_mem' := fun ⟨c, hc⟩ ↦
          ⟨-c, by rw [← hc, ← Finset.sum_neg_distrib]; exact
            Finset.sum_congr rfl fun _ _ ↦ neg_smul _ _⟩ }
    have hle : toricLatticeSpan a S ≤ H := by
      rw [toricLatticeSpan, AddSubgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hiS ↦ False.elim (hiS hi))]
      simp
    exact hle hz
  · rintro ⟨c, rfl⟩
    refine AddSubgroup.sum_mem _ fun i hi ↦ ?_
    have hmem : toricRayInt a i ∈ toricRayInt a '' (S : Set (Fin (n + 1))) := ⟨i, hi, rfl⟩
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hmem) (c i)

/-- Toric singularity criterion (i): `toricConeReal a S` contains an integral point outside
`toricLatticeSpan a S`. -/
def IsSingularToricStratum {n : ℕ} (a : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) : Prop :=
  ∃ z : Fin n → ℤ, (fun j ↦ (z j : ℝ)) ∈ toricConeReal a S ∧ z ∉ toricLatticeSpan a S

/-- Characterization of `IsSingularToricStratum`. -/
@[grind =]
lemma isSingularToricStratum_iff {n : ℕ} (a : Fin (n + 1) → ℕ) (S : Finset (Fin (n + 1))) :
    IsSingularToricStratum a S ↔
      ∃ z : Fin n → ℤ, (fun j ↦ (z j : ℝ)) ∈ toricConeReal a S ∧ z ∉ toricLatticeSpan a S :=
  Iff.rfl

private lemma sum_erase_zero_toricRay_real {n : ℕ} (a : Fin (n + 1) → ℕ)
    (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ) (j : Fin n) :
    ∑ i ∈ S.erase 0, f i * (toricRayInt a i j : ℝ) = if j.succ ∈ S then f j.succ else 0 := by
  by_cases hj : j.succ ∈ S
  · rw [ite_eq_left hj, Finset.sum_eq_single j.succ]
    · simp [toricRayInt, Fin.succ_ne_zero]
    · intro i hi hij
      have hi0 := (Finset.mem_erase.mp hi).1
      simp [toricRayInt, hi0, hij]
    · intro hj'; exact False.elim (hj' (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩))
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases Finset.mem_erase.mp hi with ⟨hi0, hiS⟩
    have hij : i ≠ j.succ := fun h ↦ hj (h ▸ hiS)
    simp [toricRayInt, hi0, hij]

private lemma sum_erase_zero_toricRay_int {n : ℕ} (a : Fin (n + 1) → ℕ)
    (S : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℤ) (j : Fin n) :
    ∑ i ∈ S.erase 0, f i * toricRayInt a i j = if j.succ ∈ S then f j.succ else 0 := by
  have h := sum_erase_zero_toricRay_real a S (fun i ↦ (f i : ℝ)) j
  have hcast : ((∑ i ∈ S.erase 0, f i * toricRayInt a i j : ℤ) : ℝ) =
      ((if j.succ ∈ S then f j.succ else 0 : ℤ) : ℝ) := by
    push_cast; split_ifs at h ⊢ <;> exact h
  exact_mod_cast hcast

/-- Any cone omitting $v_0$ is unimodular and hence non-singular. -/
theorem not_isSingularToricStratum_of_zero_notMem {n : ℕ} (a : Fin (n + 1) → ℕ)
    {S : Finset (Fin (n + 1))} (h0 : 0 ∉ S) : ¬ IsSingularToricStratum a S := by
  rintro ⟨z, ⟨u, _, hu⟩, hz⟩
  apply hz; rw [mem_toricLatticeSpan_iff]
  refine ⟨Fin.cases 0 z, ?_⟩
  ext j; have huj := congr_fun hu j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toricRayReal_apply] at huj ⊢
  rw [← Finset.erase_eq_of_notMem h0] at huj ⊢
  rw [sum_erase_zero_toricRay_real] at huj
  rw [sum_erase_zero_toricRay_int]
  split_ifs with hj
  · simp
  · rw [ite_eq_right hj] at huj; exact_mod_cast huj

/-- If $a_{j_0 + 1} = 1$ and $j_0 + 1 \notin S$, then `IsSingularToricStratum a S` is false. -/
theorem not_isSingularToricStratum_of_weight_eq_one_notMem {n : ℕ} {a : Fin (n + 1) → ℕ}
    {S : Finset (Fin (n + 1))} (j₀ : Fin n) (haj₀ : a j₀.succ = 1) (hj₀ : j₀.succ ∉ S) :
    ¬ IsSingularToricStratum a S := by
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · rintro ⟨z, ⟨u, _, hu⟩, hz⟩
    apply hz; rw [mem_toricLatticeSpan_iff]
    have hu0 : u 0 = -(z j₀ : ℝ) := by
      have huj₀ := congr_fun hu j₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toricRayReal_apply] at huj₀
      rw [← Finset.add_sum_erase _ _ h0, sum_erase_zero_toricRay_real, ite_eq_right hj₀,
        add_zero, toricRayInt_zero, haj₀] at huj₀
      norm_num at huj₀; linarith
    let c₀ : ℤ := -z j₀
    refine ⟨Fin.cases c₀ (fun j ↦ z j - c₀ * toricRayInt a 0 j), ?_⟩
    ext j; have huj := congr_fun hu j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toricRayReal_apply] at huj ⊢
    rw [← Finset.add_sum_erase _ _ h0, sum_erase_zero_toricRay_real] at huj
    rw [← Finset.add_sum_erase _ _ h0, sum_erase_zero_toricRay_int]
    simp only [Fin.cases_zero, Fin.cases_succ]
    split_ifs with hj
    · ring
    · rw [ite_eq_right hj, add_zero, hu0] at huj
      rw [add_zero]
      have hcast : ((c₀ * toricRayInt a 0 j : ℤ) : ℝ) = (z j : ℝ) := by simpa [c₀] using huj
      exact_mod_cast hcast
  · exact not_isSingularToricStratum_of_zero_notMem a h0

/-- Coordinate vanishing stratum $\{(x_0 : \dots : x_{N-1}) \in P(a) \mid \forall i \in S,\,
x_i = 0\}$. -/
def coordZeroStratum {N : ℕ} (a : Fin N → ℕ) (S : Finset (Fin N)) :
    Set (WeightedProjOrbitSpace a) :=
  {p | Quotient.liftOn p (fun x ↦ ∀ i ∈ S, x.val i = 0) (by
    rintro x y ⟨c, hc⟩
    refine propext (forall₂_congr fun i _ ↦ ?_)
    rw [← congr_fun hc i, mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (pow_ne_zero _ c.ne_zero)⟩)}

/-- Membership of `mkWeightedProj a x hx` in `coordZeroStratum a S`. -/
@[simp, grind =]
lemma mem_coordZeroStratum_mkWeightedProj {N : ℕ} (a : Fin N → ℕ) (S : Finset (Fin N))
    {x : Fin N → ℂ} (hx : x ≠ 0) :
    mkWeightedProj a x hx ∈ coordZeroStratum a S ↔ ∀ i ∈ S, x i = 0 := Iff.rfl

/-- The coordinate vanishing stratum indexed by `Finset.univ` is empty on $P(a)$. -/
@[simp]
theorem coordZeroStratum_univ_eq_empty {N : ℕ} (a : Fin N → ℕ) :
    coordZeroStratum a Finset.univ = ∅ := by
  ext p; refine Quotient.inductionOn p fun ⟨x, hx⟩ ↦ ?_
  change (mkWeightedProj a x hx ∈ coordZeroStratum a Finset.univ) ↔ False
  rw [mem_coordZeroStratum_mkWeightedProj]
  exact ⟨fun hall ↦ hx (funext fun i ↦ hall i (Finset.mem_univ i)), False.elim⟩

/-- Whenever $a_{i_0} > 0$, the stratum where all coordinates outside $\{i_0\}$ vanish is the
singleton coordinate vertex represented by `Pi.single i₀ 1`. -/
theorem coordZeroStratum_erase_singleton {N : ℕ} {a : Fin N → ℕ} (i₀ : Fin N) (hai₀ : 0 < a i₀) :
    coordZeroStratum a (Finset.univ.erase i₀) =
      {mkWeightedProj a (Pi.single i₀ 1) (single_one_ne_zero i₀)} := by
  ext p; refine Quotient.inductionOn p fun ⟨x, hx⟩ ↦ ?_
  change mkWeightedProj a x hx ∈ coordZeroStratum a (Finset.univ.erase i₀) ↔
    mkWeightedProj a x hx ∈ {mkWeightedProj a (Pi.single i₀ 1) (single_one_ne_zero i₀)}
  rw [mem_coordZeroStratum_mkWeightedProj, Set.mem_singleton_iff, mkWeightedProj_eq_iff_forall]
  refine ⟨fun hall ↦ ?_, fun ⟨c, hc⟩ i hi ↦ ?_⟩
  · have hxi₀ : x i₀ ≠ 0 := fun h0 ↦ hx <| funext fun i ↦
      if hi : i = i₀ then hi ▸ h0 else hall i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x i₀) hai₀
    have hz0 : z ≠ 0 := fun h ↦ hxi₀ (by rw [← hz, h, zero_pow hai₀.ne'])
    refine ⟨(Units.mk0 z hz0)⁻¹, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; simp [Units.val_inv_eq_inv_val, inv_pow, hz, inv_mul_cancel₀ hxi₀]
    · simp [hall i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), Pi.single_eq_of_ne hi]
  · have hci := hc i
    simp only [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)] at hci
    exact (mul_eq_zero.mp hci).resolve_left (pow_ne_zero _ c.ne_zero)

/-- Union of all singular coordinate strata of $P(a_0, \dots, a_n)$. -/
def toricSingularLocus {n : ℕ} (a : Fin (n + 1) → ℕ) : Set (WeightedProjOrbitSpace a) :=
  ⋃ (S : Finset (Fin (n + 1))) (_ : IsSingularToricStratum a S), coordZeroStratum a S

/-- Membership characterization for `toricSingularLocus`. -/
lemma mem_toricSingularLocus_iff {n : ℕ} (a : Fin (n + 1) → ℕ) (p : WeightedProjOrbitSpace a) :
    p ∈ toricSingularLocus a ↔
      ∃ S : Finset (Fin (n + 1)), IsSingularToricStratum a S ∧ p ∈ coordZeroStratum a S := by
  simp [toricSingularLocus]

/-- Weights $(1, 1, 1, 2)$ of $P(1, 1, 1, 2)$. -/
def weightsP1112 : Fin 4 → ℕ := ![1, 1, 1, 2]

theorem weightsP1112_def : weightsP1112 = ![1, 1, 1, 2] := rfl

/-- Unique singular point $(0 : 0 : 0 : 1)$ of $P(1, 1, 1, 2)$. -/
def singPtP1112 : WeightedProjOrbitSpace weightsP1112 :=
  mkWeightedProj weightsP1112 ![0, 0, 0, 1] (by simp)

/-- Stratum `{0, 1, 2}` is singular on $P(1, 1, 1, 2)$ with witness $(0, 0, -1)$. -/
theorem isSingularToricStratum_weightsP1112 :
    IsSingularToricStratum weightsP1112 {0, 1, 2} := by
  refine ⟨![0, 0, -1], ⟨![1 / 2, 1 / 2, 1 / 2, 0],
    fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num, ?_⟩, ?_⟩
  · ext j; fin_cases j <;> simp [Finset.sum_insert, toricRayReal, toricRayInt, weightsP1112]
  · rw [mem_toricLatticeSpan_iff]; rintro ⟨c, hc⟩
    have h2 := congr_fun hc 2
    simp [Finset.sum_insert, toricRayInt, weightsP1112] at h2; omega

/-- Among proper subsets $S \subsetneq \{0, 1, 2, 3\}$, `{0, 1, 2}` is the unique singular stratum
of $P(1, 1, 1, 2)$. -/
theorem isSingularToricStratum_weightsP1112_iff_of_ssubset (S : Finset (Fin 4))
    (hS : S ⊂ Finset.univ) :
    IsSingularToricStratum weightsP1112 S ↔ S = {0, 1, 2} := by
  refine ⟨fun hsing ↦ ?_, fun hEq ↦ hEq ▸ isSingularToricStratum_weightsP1112⟩
  have h0 : (0 : Fin 4) ∈ S :=
    Classical.byContradiction fun h ↦ not_isSingularToricStratum_of_zero_notMem _ h hsing
  have h1 : (1 : Fin 4) ∈ S := Classical.byContradiction fun h ↦
    not_isSingularToricStratum_of_weight_eq_one_notMem (a := weightsP1112) 0 rfl h hsing
  have h2 : (2 : Fin 4) ∈ S := Classical.byContradiction fun h ↦
    not_isSingularToricStratum_of_weight_eq_one_notMem (a := weightsP1112) 1 rfl h hsing
  have h3 : (3 : Fin 4) ∉ S := fun h3 ↦ hS.ne (by ext i; fin_cases i <;> simp [h0, h1, h2, h3])
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-- Stratum `{0, 1, 2}` of $P(1, 1, 1, 2)$ equals $\{(0 : 0 : 0 : 1)\}$. -/
theorem coordZeroStratum_weightsP1112 :
    coordZeroStratum weightsP1112 {0, 1, 2} =
      {mkWeightedProj weightsP1112 ![0, 0, 0, 1] (by simp)} := by
  have her : ({0, 1, 2} : Finset (Fin 4)) = Finset.univ.erase 3 := by decide
  have hvec : (Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) = ![0, 0, 0, 1] := by
    ext i; fin_cases i <;> simp
  rw [her, coordZeroStratum_erase_singleton (a := weightsP1112) 3 (by decide)]
  simp only [hvec]

/-- Weights $(1, 1, 1, 2, 5)$ of $P(1, 1, 1, 2, 5)$. -/
def weightsP11125 : Fin 5 → ℕ := ![1, 1, 1, 2, 5]

theorem weightsP11125_def : weightsP11125 = ![1, 1, 1, 2, 5] := rfl

/-- Singular point $(0 : 0 : 0 : 1 : 0) \in P(1, 1, 1, 2, 5)$. -/
def singPtP11125_four : WeightedProjOrbitSpace weightsP11125 :=
  mkWeightedProj weightsP11125 ![0, 0, 0, 1, 0] (by simp)

/-- Singular point $(0 : 0 : 0 : 0 : 1) \in P(1, 1, 1, 2, 5)$. -/
def singPtP11125_five : WeightedProjOrbitSpace weightsP11125 :=
  mkWeightedProj weightsP11125 ![0, 0, 0, 0, 1] (by simp)

/-- Stratum `{0, 1, 2, 4}` is singular in $P(1, 1, 1, 2, 5)$ with witness $(0, 0, -1, 0)$. -/
theorem isSingularToricStratum_weightsP11125_four :
    IsSingularToricStratum weightsP11125 {0, 1, 2, 4} := by
  refine ⟨![0, 0, -1, 0], ⟨![1 / 2, 1 / 2, 1 / 2, 0, 5 / 2],
    fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num, ?_⟩, ?_⟩
  · ext j; fin_cases j <;> simp [Finset.sum_insert, toricRayReal, toricRayInt, weightsP11125];
      norm_num
  · rw [mem_toricLatticeSpan_iff]; rintro ⟨c, hc⟩
    have h2 := congr_fun hc 2
    simp [Finset.sum_insert, toricRayInt, weightsP11125] at h2; omega

/-- Stratum `{0, 1, 2, 3}` is singular in $P(1, 1, 1, 2, 5)$ with witness $(0, 0, 0, -1)$. -/
theorem isSingularToricStratum_weightsP11125_five :
    IsSingularToricStratum weightsP11125 {0, 1, 2, 3} := by
  refine ⟨![0, 0, 0, -1], ⟨![1 / 5, 1 / 5, 1 / 5, 2 / 5, 0],
    fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num, ?_⟩, ?_⟩
  · ext j; fin_cases j <;> simp [Finset.sum_insert, toricRayReal, toricRayInt, weightsP11125];
      norm_num
  · rw [mem_toricLatticeSpan_iff]; rintro ⟨c, hc⟩
    have h3 := congr_fun hc 3
    simp [Finset.sum_insert, toricRayInt, weightsP11125] at h3; omega

/-- Classification of proper singular strata of $P(1, 1, 1, 2, 5)$: $S = \{0, 1, 2, 3\}$ or
$S = \{0, 1, 2, 4\}$. -/
theorem isSingularToricStratum_weightsP11125_iff_of_ssubset (S : Finset (Fin 5))
    (hS : S ⊂ Finset.univ) :
    IsSingularToricStratum weightsP11125 S ↔ S = {0, 1, 2, 3} ∨ S = {0, 1, 2, 4} := by
  refine ⟨fun hsing ↦ ?_, ?_⟩
  · have h0 : (0 : Fin 5) ∈ S :=
      Classical.byContradiction fun h ↦ not_isSingularToricStratum_of_zero_notMem _ h hsing
    have h1 : (1 : Fin 5) ∈ S := Classical.byContradiction fun h ↦
      not_isSingularToricStratum_of_weight_eq_one_notMem (a := weightsP11125) 0 rfl h hsing
    have h2 : (2 : Fin 5) ∈ S := Classical.byContradiction fun h ↦
      not_isSingularToricStratum_of_weight_eq_one_notMem (a := weightsP11125) 1 rfl h hsing
    have hnot34 : ¬ ((3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S) := fun ⟨h3, h4⟩ ↦
      hS.ne (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4])
    by_cases h3 : (3 : Fin 5) ∈ S
    · left; have h4 : (4 : Fin 5) ∉ S := fun h4 ↦ hnot34 ⟨h3, h4⟩
      ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
    · by_cases h4 : (4 : Fin 5) ∈ S
      · right; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
      · exfalso
        have hSeq : S = {0, 1, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
        subst hSeq
        rcases hsing with ⟨z, ⟨u, _, hu⟩, hz⟩
        apply hz; rw [mem_toricLatticeSpan_iff]
        have hu2 : -(u 0 * 2) = (z 2 : ℝ) := by
          simpa [Finset.sum_insert, toricRayReal, toricRayInt, weightsP11125] using congr_fun hu 2
        have hu3 : -(u 0 * 5) = (z 3 : ℝ) := by
          simpa [Finset.sum_insert, toricRayReal, toricRayInt, weightsP11125] using congr_fun hu 3
        have hu0 : u 0 = ((2 * z 2 - z 3 : ℤ) : ℝ) := by push_cast; linarith
        let c₀ : ℤ := 2 * z 2 - z 3
        refine ⟨![c₀, z 0 + c₀, z 1 + c₀, 0, 0], ?_⟩
        ext j; fin_cases j
        · simp [Finset.sum_insert, toricRayInt, weightsP11125]
        · simp [Finset.sum_insert, toricRayInt, weightsP11125]
        · suffices -(c₀ * 2) = z 2 by simpa [Finset.sum_insert, toricRayInt, weightsP11125]
          have hcast : (-(c₀ * 2) : ℝ) = (z 2 : ℝ) := by rw [← hu2, hu0]
          exact_mod_cast hcast
        · suffices -(c₀ * 5) = z 3 by simpa [Finset.sum_insert, toricRayInt, weightsP11125]
          have hcast : (-(c₀ * 5) : ℝ) = (z 3 : ℝ) := by rw [← hu3, hu0]
          exact_mod_cast hcast
  · rintro (rfl | rfl)
    · exact isSingularToricStratum_weightsP11125_five
    · exact isSingularToricStratum_weightsP11125_four

/-- The singular points $(0 : 0 : 0 : 1 : 0)$ and $(0 : 0 : 0 : 0 : 1)$ of $P(1, 1, 1, 2, 5)$ are
distinct. -/
theorem singPtP11125_four_ne_five : singPtP11125_four ≠ singPtP11125_five := by
  rw [ne_eq, singPtP11125_four, singPtP11125_five, mkWeightedProj_eq_iff_forall]
  rintro ⟨_, hc⟩; have h := hc 4; simp at h

/-- The toric singular locus of $P(1, 1, 1, 2, 5)$ equals `{singPtP11125_four, singPtP11125_five}`.
-/
theorem toricSingularLocus_weightsP11125 :
    toricSingularLocus weightsP11125 = {singPtP11125_four, singPtP11125_five} := by
  have hc4 : coordZeroStratum weightsP11125 {0, 1, 2, 4} = {singPtP11125_four} := by
    have her : ({0, 1, 2, 4} : Finset (Fin 5)) = Finset.univ.erase 3 := by decide
    have hvec : (Pi.single (3 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = ![0, 0, 0, 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [her, coordZeroStratum_erase_singleton (a := weightsP11125) 3 (by decide)]
    simp only [hvec, singPtP11125_four]
  have hc5 : coordZeroStratum weightsP11125 {0, 1, 2, 3} = {singPtP11125_five} := by
    have her : ({0, 1, 2, 3} : Finset (Fin 5)) = Finset.univ.erase 4 := by decide
    have hvec : (Pi.single (4 : Fin 5) (1 : ℂ) : Fin 5 → ℂ) = ![0, 0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [her, coordZeroStratum_erase_singleton (a := weightsP11125) 4 (by decide)]
    simp only [hvec, singPtP11125_five]
  ext p; rw [mem_toricSingularLocus_iff]
  refine ⟨fun ⟨S, hsing, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
  · by_cases hSu : S = Finset.univ
    · subst hSu; simp at hp
    · rcases (isSingularToricStratum_weightsP11125_iff_of_ssubset S
        (Finset.ssubset_univ_iff.mpr hSu)).mp hsing with rfl | rfl
      · rw [hc5, Set.mem_singleton_iff] at hp; exact Or.inr hp
      · rw [hc4, Set.mem_singleton_iff] at hp; exact Or.inl hp
  · rcases hp with rfl | rfl
    · exact ⟨{0, 1, 2, 4}, isSingularToricStratum_weightsP11125_four, by rw [hc4]; simp⟩
    · exact ⟨{0, 1, 2, 3}, isSingularToricStratum_weightsP11125_five, by rw [hc5]; simp⟩

/-- The toric singular locus of $P(1, 1, 1, 2, 5)$ is not a subsingleton. -/
theorem not_subsingleton_toricSingularLocus_weightsP11125 :
    ¬ (toricSingularLocus weightsP11125).Subsingleton := fun hsub ↦
  singPtP11125_four_ne_five <| hsub
    (by rw [toricSingularLocus_weightsP11125]; simp)
    (by rw [toricSingularLocus_weightsP11125]; simp)

/-- Toric principal-divisor map $\mathbb{C}^n \to \mathbb{C}^{n+1}$ sending $u$ to
$i \mapsto \sum_{j=0}^{n-1} u_j v_{i, j}$. -/
noncomputable def toricDivisorMap {n : ℕ} (a : Fin (n + 1) → ℕ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun u i := ∑ j : Fin n, u j * (toricRayInt a i j : ℂ)
  map_add' _ _ := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [mul_assoc, Finset.mul_sum]

/-- Evaluation formula for `toricDivisorMap`. -/
@[grind =]
lemma toricDivisorMap_apply {n : ℕ} (a : Fin (n + 1) → ℕ) (u : Fin n → ℂ) (i : Fin (n + 1)) :
    toricDivisorMap a u i = ∑ j : Fin n, u j * (toricRayInt a i j : ℂ) := rfl

/-- Evaluation of `toricDivisorMap a u` at coordinate `0`. -/
@[simp]
lemma toricDivisorMap_apply_zero {n : ℕ} (a : Fin (n + 1) → ℕ) (u : Fin n → ℂ) :
    toricDivisorMap a u 0 = -∑ j : Fin n, u j * (a j.succ : ℂ) := by
  simp [toricDivisorMap_apply, Finset.sum_neg_distrib]

/-- Evaluation of `toricDivisorMap a u` at coordinate `j.succ`. -/
@[simp]
lemma toricDivisorMap_apply_succ {n : ℕ} (a : Fin (n + 1) → ℕ) (u : Fin n → ℂ) (j : Fin n) :
    toricDivisorMap a u j.succ = u j := by
  rw [toricDivisorMap_apply, Finset.sum_eq_single j]
  · simp [toricRayInt, Fin.succ_ne_zero]
  · intro k _ hkj
    have hne : j.succ ≠ k.succ := fun h ↦ hkj (Fin.succ_inj.mp h).symm
    simp [toricRayInt, Fin.succ_ne_zero, hne]
  · simp

/-- Weighted degree linear map $\mathbb{C}^{n+1} \to \mathbb{C}$ sending $w \mapsto \sum_i a_i w_i$.
-/
noncomputable def weightDegreeMap {n : ℕ} (a : Fin (n + 1) → ℕ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ where
  toFun w := ∑ i : Fin (n + 1), (a i : ℂ) * w i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation formula for `weightDegreeMap`. -/
@[simp, grind =]
lemma weightDegreeMap_apply {n : ℕ} (a : Fin (n + 1) → ℕ) (w : Fin (n + 1) → ℂ) :
    weightDegreeMap a w = ∑ i : Fin (n + 1), (a i : ℂ) * w i := rfl

/-- `toricDivisorMap a` is injective. -/
theorem injective_toricDivisorMap {n : ℕ} (a : Fin (n + 1) → ℕ) :
    Function.Injective (toricDivisorMap a) := fun u₁ u₂ h ↦
  funext fun j ↦ by simpa only [toricDivisorMap_apply_succ] using congr_fun h j.succ

/-- When $a_0 = 1$, `weightDegreeMap a` is surjective. -/
theorem surjective_weightDegreeMap {n : ℕ} {a : Fin (n + 1) → ℕ} (ha0 : a 0 = 1) :
    Function.Surjective (weightDegreeMap a) := fun z ↦
  ⟨Pi.single 0 z, by
    rw [weightDegreeMap_apply, Finset.sum_eq_single 0]
    · simp [ha0]
    · intro i _ hi0; simp [Pi.single_eq_of_ne hi0]
    · simp⟩

/-- When $a_0 = 1$, `(toricDivisorMap a, weightDegreeMap a)` is exact at $\mathbb{C}^{n+1}$. -/
theorem exact_toricDivisorMap_weightDegreeMap {n : ℕ} {a : Fin (n + 1) → ℕ} (ha0 : a 0 = 1) :
    Function.Exact (toricDivisorMap a) (weightDegreeMap a) := by
  intro w
  refine ⟨fun hw ↦ ⟨fun j ↦ w j.succ, ?_⟩, ?_⟩
  · ext i
    cases i using Fin.cases with
    | zero =>
      rw [weightDegreeMap_apply, Fin.sum_univ_succ, ha0, Nat.cast_one, one_mul] at hw
      rw [toricDivisorMap_apply_zero]
      have hcomm : ∑ j : Fin n, w j.succ * (a j.succ : ℂ) =
          ∑ j : Fin n, (a j.succ : ℂ) * w j.succ :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]; linear_combination -hw
    | succ j => exact toricDivisorMap_apply_succ a (fun k ↦ w k.succ) j
  · rintro ⟨u, rfl⟩
    rw [weightDegreeMap_apply, Fin.sum_univ_succ, ha0, Nat.cast_one, one_mul,
      toricDivisorMap_apply_zero]
    have hsucc : ∑ i : Fin n, (a i.succ : ℂ) * toricDivisorMap a u i.succ =
        ∑ i : Fin n, u i * (a i.succ : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [toricDivisorMap_apply_succ, mul_comm]
    rw [hsucc, neg_add_cancel]

/-- Linear isomorphism $(\mathbb{C}^{n+1} / \mathrm{im}(\mathrm{toricDivisorMap}\,a))
\simeq_{\mathbb{C}} \mathbb{C}$ when $a_0 = 1$. -/
noncomputable def chowOneLinearEquiv {n : ℕ} {a : Fin (n + 1) → ℕ} (ha0 : a 0 = 1) :
    ((Fin (n + 1) → ℂ) ⧸ LinearMap.range (toricDivisorMap a)) ≃ₗ[ℂ] ℂ :=
  have hker : LinearMap.range (toricDivisorMap a) = LinearMap.ker (weightDegreeMap a) := by
    ext w; exact ((exact_toricDivisorMap_weightDegreeMap ha0) w).symm
  (Submodule.quotEquivOfEq _ _ hker).trans
    ((weightDegreeMap a).quotKerEquivOfSurjective (surjective_weightDegreeMap ha0))

/-- When $a_0 = 1$, $\dim_{\mathbb{C}}(\mathbb{C}^{n+1} / \mathrm{im}(\mathrm{toricDivisorMap}\,a))
= 1$. -/
theorem finrank_quotient_toricDivisorMap {n : ℕ} {a : Fin (n + 1) → ℕ} (ha0 : a 0 = 1) :
    Module.finrank ℂ ((Fin (n + 1) → ℂ) ⧸ LinearMap.range (toricDivisorMap a)) = 1 := by
  rw [(chowOneLinearEquiv ha0).finrank_eq, Module.finrank_self]

end ToricGeometryAndChow

/-! ### 3. Weighted Complete Intersections and Explicit Calabi–Yau / Fano Varieties -/

section WeightedCompleteIntersections

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Standing ambient admissibility conditions on weights $a$ and degrees $k$. -/
def IsAdmissibleAmbient {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) : Prop :=
  0 < m ∧ m + 2 ≤ N ∧ (∀ i, 0 < a i) ∧
    (∃ hN : 0 < N, a ⟨0, hN⟩ = 1 ∧ (Finset.univ.erase ⟨0, hN⟩).gcd a = 1) ∧
    (∀ l, 0 < k l) ∧ (∀ l i, a i ∣ k l)

/-- Characterization of `IsAdmissibleAmbient`. -/
@[grind =]
lemma isAdmissibleAmbient_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    IsAdmissibleAmbient a k ↔
      0 < m ∧ m + 2 ≤ N ∧ (∀ i, 0 < a i) ∧
        (∃ hN : 0 < N, a ⟨0, hN⟩ = 1 ∧ (Finset.univ.erase ⟨0, hN⟩).gcd a = 1) ∧
        (∀ l, 0 < k l) ∧ (∀ l i, a i ∣ k l) := Iff.rfl

/-- Calabi–Yau degree balance condition $\sum_i a_i = \sum_l k_l$. -/
def IsCalabiYauWCI {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) : Prop :=
  ∑ i : Fin N, a i = ∑ l : Fin m, k l

/-- Decidability of `IsCalabiYauWCI`. -/
instance instDecidableIsCalabiYauWCI {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    Decidable (IsCalabiYauWCI a k) :=
  inferInstanceAs (Decidable (∑ i, a i = ∑ l, k l))

/-- Characterization of `IsCalabiYauWCI`. -/
@[simp, grind =]
lemma isCalabiYauWCI_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    IsCalabiYauWCI a k ↔ ∑ i : Fin N, a i = ∑ l : Fin m, k l := Iff.rfl

/-- Fano positivity condition $\sum_l k_l < \sum_i a_i$. -/
def IsFanoWCI {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) : Prop :=
  ∑ l : Fin m, k l < ∑ i : Fin N, a i

/-- Decidability of `IsFanoWCI`. -/
instance instDecidableIsFanoWCI {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    Decidable (IsFanoWCI a k) :=
  inferInstanceAs (Decidable (∑ l, k l < ∑ i, a i))

/-- Characterization of `IsFanoWCI`. -/
@[simp, grind =]
lemma isFanoWCI_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    IsFanoWCI a k ↔ ∑ l : Fin m, k l < ∑ i : Fin N, a i := Iff.rfl

/-- Complex dimension $N - m - 1$ of $P(a \mid k)$. -/
def wciDim (N m : ℕ) : ℕ := N - m - 1

/-- Definitional unfolding of `wciDim`. -/
@[simp, grind =]
lemma wciDim_def (N m : ℕ) : wciDim N m = N - m - 1 := rfl

/-- First Chern class coefficient $c_1 = \sum_i a_i - \sum_l k_l \in \mathbb{Z}$. -/
def firstChernCoeff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) : ℤ :=
  (∑ i : Fin N, (a i : ℤ)) - ∑ l : Fin m, (k l : ℤ)

/-- Definitional unfolding of `firstChernCoeff`. -/
lemma firstChernCoeff_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    firstChernCoeff a k = (∑ i : Fin N, (a i : ℤ)) - ∑ l : Fin m, (k l : ℤ) := rfl

/-- `firstChernCoeff a k = 0` iff `IsCalabiYauWCI a k`. -/
@[simp, grind =]
theorem firstChernCoeff_eq_zero_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    firstChernCoeff a k = 0 ↔ IsCalabiYauWCI a k := by
  rw [firstChernCoeff_def, isCalabiYauWCI_iff, sub_eq_zero]; norm_cast

/-- `0 < firstChernCoeff a k` iff `IsFanoWCI a k`. -/
@[simp, grind =]
theorem firstChernCoeff_pos_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    0 < firstChernCoeff a k ↔ IsFanoWCI a k := by
  rw [firstChernCoeff_def, isFanoWCI_iff, sub_pos]; norm_cast

private lemma isWeightedHomogeneous_rename_ulift {N d : ℕ} {a : Fin N → ℕ}
    {φ : MvPolynomial (Fin N) ℂ} (hφ : φ.IsWeightedHomogeneous a d) :
    (MvPolynomial.rename ULift.up φ).IsWeightedHomogeneous
      (fun i : ULift.{0} (Fin N) ↦ a i.down) d := by
  induction hφ using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ d
  | add _ _ _ _ ihp ihq => rw [map_add]; exact ihp.add ihq
  | monomial s r hs =>
    rw [MvPolynomial.rename_monomial]
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    rw [← hs]
    change Finsupp.linearCombination ℕ (fun i : ULift.{0} (Fin N) ↦ a i.down)
      (s.mapDomain ULift.up) = Finsupp.linearCombination ℕ a s
    rw [Finsupp.linearCombination_mapDomain]; rfl

/-- Weighted scaling law $\varphi(\lambda^{a_0} x_0, \dots, \lambda^{a_{N-1}} x_{N-1}) =
\lambda^d \varphi(x)$. -/
theorem eval_weightedScale_of_isWeightedHomogeneous {N d : ℕ} {a : Fin N → ℕ}
    {φ : MvPolynomial (Fin N) ℂ} (hφ : φ.IsWeightedHomogeneous a d) (c : ℂ) (x : Fin N → ℂ) :
    MvPolynomial.eval (fun i ↦ c ^ (a i) * x i) φ = c ^ d * MvPolynomial.eval x φ := by
  induction hφ using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ ihp ihq => simp [ihp, ihq, mul_add]
  | monomial s r hs =>
    simp only [MvPolynomial.eval_monomial, Finsupp.prod]
    have hprod : ∏ i ∈ s.support, (c ^ a i * x i) ^ s i =
        (∏ i ∈ s.support, c ^ (s i * a i)) * ∏ i ∈ s.support, x i ^ s i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul, mul_comm (a i) (s i)]
    have hpow : ∏ i ∈ s.support, c ^ (s i * a i) = c ^ d := by
      have hsum : ∑ i ∈ s.support, s i * a i = d := by
        simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hs
      rw [Finset.prod_pow_eq_pow_sum, hsum]
    rw [hprod, hpow]; ring

/-- Defining polynomial data of a weighted complete intersection $P(a \mid k)$. -/
@[ext]
structure WeightedCompleteIntersection {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) where
  /-- Defining weighted homogeneous polynomials $F_0, \dots, F_{m-1}$. -/
  polys : Fin m → MvPolynomial (Fin N) ℂ
  /-- Each $F_l$ is weighted homogeneous of degree $k_l$ with respect to $a$. -/
  isWeightedHomogeneous : ∀ l : Fin m, (polys l).IsWeightedHomogeneous a (k l)

namespace WeightedCompleteIntersection

/-- Weighted homogeneous ideal generated by the lifted defining polynomials of `M`. -/
noncomputable def homIdeal {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (M : WeightedCompleteIntersection a k) :
    HomogeneousIdeal (AlgebraicGeometry.weightedGradingSubmodule ℂ a) where
  toSubmodule := Ideal.span (Set.range fun l : Fin m ↦ MvPolynomial.rename ULift.up (M.polys l))
  is_homogeneous' := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨k l, (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ _ (k l) _).mpr
      (isWeightedHomogeneous_rename_ulift (M.isWeightedHomogeneous l))⟩

/-- Closed subscheme $\mathrm{Proj}(\mathbb{C}[X_0, \dots, X_{N-1}] / I_M)$ of `M`. -/
noncomputable def subscheme {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (M : WeightedCompleteIntersection a k) : AlgebraicGeometry.Scheme.{0} :=
  AlgebraicGeometry.Proj M.homIdeal.quotientGrading

/-- Canonical closed immersion $M.\mathrm{subscheme} \hookrightarrow \mathbb{P}_{\mathbb{C}}(a)$. -/
noncomputable def subschemeι {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (M : WeightedCompleteIntersection a k) :
    M.subscheme ⟶ AlgebraicGeometry.weightedProjScheme ℂ a :=
  AlgebraicGeometry.weightedProjQuotientι ℂ M.homIdeal

/-- `M.subschemeι` is a closed immersion of schemes. -/
instance instIsClosedImmersionSubschemeι {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (M : WeightedCompleteIntersection a k) :
    AlgebraicGeometry.IsClosedImmersion M.subschemeι :=
  AlgebraicGeometry.instIsClosedImmersionWeightedProjQuotientι ℂ M.homIdeal

/-- Complex projective zero locus of `M` inside `WeightedProjOrbitSpace a`. -/
def orbitZeroLocus {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (M : WeightedCompleteIntersection a k) : Set (WeightedProjOrbitSpace a) :=
  {p | Quotient.liftOn p (fun x ↦ ∀ l : Fin m, MvPolynomial.eval x.val (M.polys l) = 0) (by
    rintro x y ⟨c, hc⟩
    refine propext (forall_congr' fun l ↦ ?_)
    rw [← hc, eval_weightedScale_of_isWeightedHomogeneous (M.isWeightedHomogeneous l) (c : ℂ) x.val,
      mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (pow_ne_zero _ c.ne_zero)⟩)}

/-- Membership of `mkWeightedProj a x hx` in `M.orbitZeroLocus`. -/
@[simp, grind =]
lemma mem_orbitZeroLocus_mkWeightedProj {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (M : WeightedCompleteIntersection a k) {x : Fin N → ℂ} (hx : x ≠ 0) :
    mkWeightedProj a x hx ∈ M.orbitZeroLocus ↔
      ∀ l : Fin m, MvPolynomial.eval x (M.polys l) = 0 := Iff.rfl

/-- Quasi-smoothness on the punctured affine cone: linear independence of gradients on the affine
zero locus away from $0$. -/
def IsQuasiSmoothOnCone {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (M : WeightedCompleteIntersection a k) : Prop :=
  ∀ x : Fin N → ℂ, x ≠ 0 → (∀ l : Fin m, MvPolynomial.eval x (M.polys l) = 0) →
    LinearIndependent ℂ (fun l : Fin m ↦ fun i : Fin N ↦
      MvPolynomial.eval x (MvPolynomial.pderiv i (M.polys l)))

/-- Characterization of `WeightedCompleteIntersection.IsQuasiSmoothOnCone`. -/
@[grind =]
lemma isQuasiSmoothOnCone_iff {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (M : WeightedCompleteIntersection a k) :
    M.IsQuasiSmoothOnCone ↔
      ∀ x : Fin N → ℂ, x ≠ 0 → (∀ l : Fin m, MvPolynomial.eval x (M.polys l) = 0) →
        LinearIndependent ℂ (fun l : Fin m ↦ fun i : Fin N ↦
          MvPolynomial.eval x (MvPolynomial.pderiv i (M.polys l))) := Iff.rfl

/-- Hypersurface ($m = 1$) criterion for `IsQuasiSmoothOnCone`. -/
theorem isQuasiSmoothOnCone_of_hypersurface {N : ℕ} {a : Fin N → ℕ} {k : Fin 1 → ℕ}
    (M : WeightedCompleteIntersection a k)
    (hgrad : ∀ x : Fin N → ℂ, x ≠ 0 → MvPolynomial.eval x (M.polys 0) = 0 →
      ∃ i : Fin N, MvPolynomial.eval x (MvPolynomial.pderiv i (M.polys 0)) ≠ 0) :
    M.IsQuasiSmoothOnCone := by
  intro x hx hzero; rw [linearIndependent_unique_iff]; intro h0
  obtain ⟨i, hi⟩ := hgrad x hx (hzero 0)
  exact hi (congr_fun h0 i)

end WeightedCompleteIntersection

private lemma isWeightedHomogeneous_C_mul_X_pow {N : ℕ} (a : Fin N → ℕ) (c : ℂ) (i : Fin N)
    (e d : ℕ) (h : e * a i = d) :
    (MvPolynomial.C c * MvPolynomial.X i ^ e).IsWeightedHomogeneous a d := by
  rw [← h]; exact ((MvPolynomial.isWeightedHomogeneous_X ℂ a i).pow e).C_mul c

private lemma isWeightedHomogeneous_X_pow {N : ℕ} (a : Fin N → ℕ) (i : Fin N) (e d : ℕ)
    (h : e * a i = d) :
    (MvPolynomial.X i ^ e : MvPolynomial (Fin N) ℂ).IsWeightedHomogeneous a d := by
  simpa using isWeightedHomogeneous_C_mul_X_pow a 1 i e d h

private lemma eval_pderiv_C_mul_X_pow {N : ℕ} (r : ℂ) (i j : Fin N) (e : ℕ) (x : Fin N → ℂ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.C r * MvPolynomial.X j ^ e)) =
      if j = i then r * (e : ℂ) * x i ^ (e - 1) else 0 := by
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
  by_cases hji : j = i
  · subst hji; simp [mul_assoc]
  · simp [hji]

private lemma eval_pderiv_X_pow {N : ℕ} (i j : Fin N) (e : ℕ) (x : Fin N → ℂ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j ^ e : MvPolynomial (Fin N) ℂ)) =
      if j = i then (e : ℂ) * x i ^ (e - 1) else 0 := by
  simpa using eval_pderiv_C_mul_X_pow 1 i j e x

/-- Weights $(1, 1, 1, 1, 2)$ of $P(1, 1, 1, 1, 2)$. -/
def weightsP11112 : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

theorem weightsP11112_def : weightsP11112 = ![1, 1, 1, 1, 2] := rfl

/-- Weights $(1, 1, 1, 1, 4)$ of $P(1, 1, 1, 1, 4)$. -/
def weightsP11114 : Fin 5 → ℕ := ![1, 1, 1, 1, 4]

theorem weightsP11114_def : weightsP11114 = ![1, 1, 1, 1, 4] := rfl

/-- Calabi–Yau hypersurface threefold $P(1, 1, 1, 1, 2 \mid 6)$ defined by
$\sum_{i=0}^3 X_i^6 + 2 X_4^3 = 0$. -/
noncomputable def cyP11112_6 : WeightedCompleteIntersection weightsP11112 ![6] where
  polys _ := MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 + MvPolynomial.X 2 ^ 6 +
    MvPolynomial.X 3 ^ 6 + MvPolynomial.C 2 * MvPolynomial.X 4 ^ 3
  isWeightedHomogeneous l := by
    fin_cases l
    exact ((((isWeightedHomogeneous_X_pow _ 0 6 6 rfl).add
      (isWeightedHomogeneous_X_pow _ 1 6 6 rfl)).add
      (isWeightedHomogeneous_X_pow _ 2 6 6 rfl)).add
      (isWeightedHomogeneous_X_pow _ 3 6 6 rfl)).add
      (isWeightedHomogeneous_C_mul_X_pow _ 2 4 3 6 rfl)

/-- Ambient admissibility of $P(1, 1, 1, 1, 2 \mid 6)$. -/
theorem isAdmissibleAmbient_cyP11112_6 : IsAdmissibleAmbient weightsP11112 ![6] :=
  ⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide, ⟨by decide, rfl, by decide⟩,
    fun l ↦ by fin_cases l; decide, fun l i ↦ by fin_cases l; fin_cases i <;> decide⟩

/-- $P(1, 1, 1, 1, 2 \mid 6)$ is Calabi–Yau. -/
theorem isCalabiYauWCI_cyP11112_6 : IsCalabiYauWCI weightsP11112 ![6] := by decide

/-- `cyP11112_6` is quasi-smooth on the punctured affine cone. -/
theorem isQuasiSmoothOnCone_cyP11112_6 : cyP11112_6.IsQuasiSmoothOnCone := by
  refine cyP11112_6.isQuasiSmoothOnCone_of_hypersurface fun x hx _ ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨i, ?_⟩
  fin_cases i <;>
    simp only [cyP11112_6, map_add, eval_pderiv_X_pow, eval_pderiv_C_mul_X_pow] <;>
    norm_num <;> exact hi

/-- Calabi–Yau hypersurface threefold $P(1, 1, 1, 1, 4 \mid 8)$ defined by
$\sum_{i=0}^3 X_i^8 + 4 X_4^2 = 0$. -/
noncomputable def cyP11114_8 : WeightedCompleteIntersection weightsP11114 ![8] where
  polys _ := MvPolynomial.X 0 ^ 8 + MvPolynomial.X 1 ^ 8 + MvPolynomial.X 2 ^ 8 +
    MvPolynomial.X 3 ^ 8 + MvPolynomial.C 4 * MvPolynomial.X 4 ^ 2
  isWeightedHomogeneous l := by
    fin_cases l
    exact ((((isWeightedHomogeneous_X_pow _ 0 8 8 rfl).add
      (isWeightedHomogeneous_X_pow _ 1 8 8 rfl)).add
      (isWeightedHomogeneous_X_pow _ 2 8 8 rfl)).add
      (isWeightedHomogeneous_X_pow _ 3 8 8 rfl)).add
      (isWeightedHomogeneous_C_mul_X_pow _ 4 4 2 8 rfl)

/-- Ambient admissibility of $P(1, 1, 1, 1, 4 \mid 8)$. -/
theorem isAdmissibleAmbient_cyP11114_8 : IsAdmissibleAmbient weightsP11114 ![8] :=
  ⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide, ⟨by decide, rfl, by decide⟩,
    fun l ↦ by fin_cases l; decide, fun l i ↦ by fin_cases l; fin_cases i <;> decide⟩

/-- $P(1, 1, 1, 1, 4 \mid 8)$ is Calabi–Yau. -/
theorem isCalabiYauWCI_cyP11114_8 : IsCalabiYauWCI weightsP11114 ![8] := by decide

/-- `cyP11114_8` is quasi-smooth on the punctured affine cone. -/
theorem isQuasiSmoothOnCone_cyP11114_8 : cyP11114_8.IsQuasiSmoothOnCone := by
  refine cyP11114_8.isQuasiSmoothOnCone_of_hypersurface fun x hx _ ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨i, ?_⟩
  fin_cases i <;>
    simp only [cyP11114_8, map_add, eval_pderiv_X_pow, eval_pderiv_C_mul_X_pow] <;>
    norm_num <;> exact hi

/-- Calabi–Yau hypersurface threefold $P(1, 1, 1, 2, 5 \mid 10)$ defined by
$\sum_{i=0}^2 X_i^{10} + 2 X_3^5 + 5 X_4^2 = 0$. -/
noncomputable def cyP11125_10 : WeightedCompleteIntersection weightsP11125 ![10] where
  polys _ := MvPolynomial.X 0 ^ 10 + MvPolynomial.X 1 ^ 10 + MvPolynomial.X 2 ^ 10 +
    MvPolynomial.C 2 * MvPolynomial.X 3 ^ 5 + MvPolynomial.C 5 * MvPolynomial.X 4 ^ 2
  isWeightedHomogeneous l := by
    fin_cases l
    exact ((((isWeightedHomogeneous_X_pow _ 0 10 10 rfl).add
      (isWeightedHomogeneous_X_pow _ 1 10 10 rfl)).add
      (isWeightedHomogeneous_X_pow _ 2 10 10 rfl)).add
      (isWeightedHomogeneous_C_mul_X_pow _ 2 3 5 10 rfl)).add
      (isWeightedHomogeneous_C_mul_X_pow _ 5 4 2 10 rfl)

/-- Ambient admissibility of $P(1, 1, 1, 2, 5 \mid 10)$. -/
theorem isAdmissibleAmbient_cyP11125_10 : IsAdmissibleAmbient weightsP11125 ![10] :=
  ⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide, ⟨by decide, rfl, by decide⟩,
    fun l ↦ by fin_cases l; decide, fun l i ↦ by fin_cases l; fin_cases i <;> decide⟩

/-- $P(1, 1, 1, 2, 5 \mid 10)$ is Calabi–Yau. -/
theorem isCalabiYauWCI_cyP11125_10 : IsCalabiYauWCI weightsP11125 ![10] := by decide

/-- `cyP11125_10` is quasi-smooth on the punctured affine cone. -/
theorem isQuasiSmoothOnCone_cyP11125_10 : cyP11125_10.IsQuasiSmoothOnCone := by
  refine cyP11125_10.isQuasiSmoothOnCone_of_hypersurface fun x hx _ ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨i, ?_⟩
  fin_cases i <;>
    simp only [cyP11125_10, map_add, eval_pderiv_X_pow, eval_pderiv_C_mul_X_pow] <;>
    norm_num <;> exact hi

/-- `cyP11125_10` avoids $(0 : 0 : 0 : 1 : 0) \in P(1, 1, 1, 2, 5)$. -/
theorem singPtP11125_four_notMem_cyP11125_10 :
    singPtP11125_four ∉ cyP11125_10.orbitZeroLocus := by
  rw [singPtP11125_four, cyP11125_10.mem_orbitZeroLocus_mkWeightedProj]
  intro h; have h0 := h 0; simp [cyP11125_10] at h0

/-- `cyP11125_10` avoids $(0 : 0 : 0 : 0 : 1) \in P(1, 1, 1, 2, 5)$. -/
theorem singPtP11125_five_notMem_cyP11125_10 :
    singPtP11125_five ∉ cyP11125_10.orbitZeroLocus := by
  rw [singPtP11125_five, cyP11125_10.mem_orbitZeroLocus_mkWeightedProj]
  intro h; have h0 := h 0; simp [cyP11125_10] at h0

/-- The zero locus of `cyP11125_10` is disjoint from `toricSingularLocus weightsP11125`. -/
theorem disjoint_orbitZeroLocus_cyP11125_10_singularLocus :
    Disjoint cyP11125_10.orbitZeroLocus (toricSingularLocus weightsP11125) := by
  rw [Set.disjoint_iff]
  rintro p ⟨hpZ, hpS⟩
  rw [toricSingularLocus_weightsP11125] at hpS
  rcases hpS with rfl | rfl
  · exact singPtP11125_four_notMem_cyP11125_10 hpZ
  · exact singPtP11125_five_notMem_cyP11125_10 hpZ

/-- Codimension-$2$ Fano weighted complete intersection surface $P(1, 1, 1, 1, 2 \mid 2, 2)$. -/
noncomputable def wciP11112_22 : WeightedCompleteIntersection weightsP11112 ![2, 2] where
  polys := ![
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 +
      MvPolynomial.X 4,
    MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C 3 * MvPolynomial.X 2 ^ 2 + MvPolynomial.C 4 * MvPolynomial.X 3 ^ 2 +
      MvPolynomial.C 5 * MvPolynomial.X 4]
  isWeightedHomogeneous l := by
    fin_cases l
    · exact ((((isWeightedHomogeneous_X_pow _ 0 2 2 rfl).add
        (isWeightedHomogeneous_X_pow _ 1 2 2 rfl)).add
        (isWeightedHomogeneous_X_pow _ 2 2 2 rfl)).add
        (isWeightedHomogeneous_X_pow _ 3 2 2 rfl)).add
        (MvPolynomial.isWeightedHomogeneous_X ℂ weightsP11112 4)
    · exact ((((isWeightedHomogeneous_X_pow _ 0 2 2 rfl).add
        (isWeightedHomogeneous_C_mul_X_pow _ 2 1 2 2 rfl)).add
        (isWeightedHomogeneous_C_mul_X_pow _ 3 2 2 2 rfl)).add
        (isWeightedHomogeneous_C_mul_X_pow _ 4 3 2 2 rfl)).add
        ((MvPolynomial.isWeightedHomogeneous_X ℂ weightsP11112 4).C_mul 5)

/-- `wciP11112_22` is admissible, Fano, and quasi-smooth on the punctured affine cone. -/
theorem isQuasiSmoothOnCone_wciP11112_22 :
    IsAdmissibleAmbient weightsP11112 ![2, 2] ∧
      IsFanoWCI weightsP11112 ![2, 2] ∧
      wciP11112_22.IsQuasiSmoothOnCone := by
  refine ⟨⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide, ⟨by decide, rfl, by decide⟩,
      fun l ↦ by fin_cases l <;> decide, fun l i ↦ by fin_cases l <;> fin_cases i <;> decide⟩,
    by decide, fun x hx hzero ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h4 := congr_fun hc 4; have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
  have h2 := congr_fun hc 2; have h3 := congr_fun hc 3
  simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
    wciP11112_22, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, eval_pderiv_X_pow,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X] at h4 h0 h1 h2 h3
  norm_num at h4 h0 h1 h2 h3
  have hc0 : c 0 = -5 * c 1 := by linear_combination h4
  by_cases hc1 : c 1 = 0
  · intro l; fin_cases l <;> simp [hc0, hc1]
  · exfalso
    have hm0 : (-8 * c 1) * x 0 = 0 := by rw [hc0] at h0; linear_combination h0
    have hm1 : (-6 * c 1) * x 1 = 0 := by rw [hc0] at h1; linear_combination h1
    have hm2 : (-4 * c 1) * x 2 = 0 := by rw [hc0] at h2; linear_combination h2
    have hm3 : (-2 * c 1) * x 3 = 0 := by rw [hc0] at h3; linear_combination h3
    have hx0 : x 0 = 0 := (mul_eq_zero.mp hm0).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hx1 : x 1 = 0 := (mul_eq_zero.mp hm1).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hx2 : x 2 = 0 := (mul_eq_zero.mp hm2).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hx3 : x 3 = 0 := (mul_eq_zero.mp hm3).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hz0 := hzero 0
    simp [wciP11112_22, hx0, hx1, hx2, hx3] at hz0
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

end WeightedCompleteIntersections

/-! ### 4. Total Chern Class Power Series and Gromov–Witten Selection Rules -/

section ChernSeriesAndSelectionRules

open PaperLib

/-- Formal total Chern class series $\frac{\prod_i (1 + a_i X)}{\prod_l (1 + k_l X)} \in
\mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def totalChernSeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) : PowerSeries ℚ :=
  (∏ i : Fin N, (1 + (a i : ℚ) • PowerSeries.X)) *
    (∏ l : Fin m, PowerSeries.invOfUnit (1 + (k l : ℚ) • PowerSeries.X) 1)

/-- Definitional unfolding of `totalChernSeries`. -/
lemma totalChernSeries_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    totalChernSeries a k =
      (∏ i : Fin N, (1 + (a i : ℚ) • PowerSeries.X)) *
        (∏ l : Fin m, PowerSeries.invOfUnit (1 + (k l : ℚ) • PowerSeries.X) 1) := rfl

/-- Degree-$j$ Chern class coefficient $c_j \in \mathbb{Q}$ of `totalChernSeries a k`. -/
noncomputable def chernCoeff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (j : ℕ) : ℚ :=
  PowerSeries.coeff j (totalChernSeries a k)

/-- Definitional unfolding of `chernCoeff`. -/
lemma chernCoeff_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (j : ℕ) :
    chernCoeff a k j = PowerSeries.coeff j (totalChernSeries a k) := rfl

/-- Power-sum difference $P_r(a, k) = \sum_i a_i^r - \sum_l k_l^r \in \mathbb{Q}$. -/
def chernPowerDiff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (r : ℕ) : ℚ :=
  (∑ i : Fin N, (a i : ℚ) ^ r) - ∑ l : Fin m, (k l : ℚ) ^ r

/-- Evaluation formula for `chernPowerDiff`. -/
@[simp, grind =]
lemma chernPowerDiff_apply {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (r : ℕ) :
    chernPowerDiff a k r = (∑ i : Fin N, (a i : ℚ) ^ r) - ∑ l : Fin m, (k l : ℚ) ^ r := rfl

/-- Polynomial relation `(totalChernSeries a k) * ∏ (1 + k_l X) = ∏ (1 + a_i X)`. -/
theorem totalChernSeries_mul_denom {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    totalChernSeries a k * (∏ l : Fin m, ((1 : PowerSeries ℚ) + (k l : ℚ) • PowerSeries.X)) =
      ∏ i : Fin N, ((1 : PowerSeries ℚ) + (a i : ℚ) • PowerSeries.X) := by
  rw [totalChernSeries_def, mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : ∏ l : Fin m,
      (PowerSeries.invOfUnit ((1 : PowerSeries ℚ) + (k l : ℚ) • PowerSeries.X) 1 *
        ((1 : PowerSeries ℚ) + (k l : ℚ) • PowerSeries.X)) = 1 :=
    Finset.prod_eq_one fun l _ ↦ PowerSeries.invOfUnit_mul _ 1 (by simp)
  rw [h1, mul_one]

private lemma coeff_one_add_mul (w : ℚ) (G : PowerSeries ℚ) (r : ℕ) :
    PowerSeries.coeff (r + 1) (((1 : PowerSeries ℚ) + w • PowerSeries.X) * G) =
      PowerSeries.coeff (r + 1) G + w * PowerSeries.coeff r G := by
  rw [add_mul, one_mul, Algebra.smul_mul_assoc, map_add, map_smul, smul_eq_mul,
    PowerSeries.coeff_succ_X_mul]

private lemma coeff_zero_one_two_three_prod_linear {ι : Type*} (s : Finset ι) (w : ι → ℚ) :
    let P := ∏ i ∈ s, ((1 : PowerSeries ℚ) + w i • PowerSeries.X)
    let S₁ := ∑ i ∈ s, w i
    let S₂ := ∑ i ∈ s, w i ^ 2
    let S₃ := ∑ i ∈ s, w i ^ 3
    PowerSeries.coeff 0 P = 1 ∧
      PowerSeries.coeff 1 P = S₁ ∧
      PowerSeries.coeff 2 P = (S₁ ^ 2 - S₂) / 2 ∧
      PowerSeries.coeff 3 P = (S₁ ^ 3 - 3 * S₁ * S₂ + 2 * S₃) / 6 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    simp only [Finset.prod_insert hxs, Finset.sum_insert hxs]
    refine ⟨?_, by rw [coeff_one_add_mul, h1, h0]; ring,
      by rw [coeff_one_add_mul, h2, h1]; ring, by rw [coeff_one_add_mul, h3, h2]; ring⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simp [h0]

private lemma coeff_mul_one_two_three (F G : PowerSeries ℚ) :
    PowerSeries.coeff 1 (F * G) =
      PowerSeries.coeff 0 F * PowerSeries.coeff 1 G +
        PowerSeries.coeff 1 F * PowerSeries.coeff 0 G ∧
    PowerSeries.coeff 2 (F * G) =
      PowerSeries.coeff 0 F * PowerSeries.coeff 2 G +
        PowerSeries.coeff 1 F * PowerSeries.coeff 1 G +
        PowerSeries.coeff 2 F * PowerSeries.coeff 0 G ∧
    PowerSeries.coeff 3 (F * G) =
      PowerSeries.coeff 0 F * PowerSeries.coeff 3 G +
        PowerSeries.coeff 1 F * PowerSeries.coeff 2 G +
        PowerSeries.coeff 2 F * PowerSeries.coeff 1 G +
        PowerSeries.coeff 3 F * PowerSeries.coeff 0 G := by
  have ha1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have ha2 : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha3 : Finset.antidiagonal (3 : ℕ) = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_mul, ha1]; simp
  · rw [PowerSeries.coeff_mul, ha2]; simp [add_assoc]
  · rw [PowerSeries.coeff_mul, ha3]; simp [add_assoc]

/-- Degree-$0$ Chern class coefficient: $c_0 = 1$. -/
@[simp, grind =]
theorem chernCoeff_zero {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    chernCoeff a k 0 = 1 := by
  have hmul := congrArg (PowerSeries.coeff 0) (totalChernSeries_mul_denom a k)
  have hp := (coeff_zero_one_two_three_prod_linear Finset.univ (fun i : Fin N ↦ (a i : ℚ))).1
  have hq := (coeff_zero_one_two_three_prod_linear Finset.univ (fun l : Fin m ↦ (k l : ℚ))).1
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq, mul_one] at hmul
  exact hmul.trans hp

/-- Degree-$1$ Chern class coefficient: $c_1 = \sum_i a_i - \sum_l k_l$. -/
theorem chernCoeff_one {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    chernCoeff a k 1 = (∑ i : Fin N, (a i : ℚ)) - ∑ l : Fin m, (k l : ℚ) := by
  have hmul := congrArg (PowerSeries.coeff 1) (totalChernSeries_mul_denom a k)
  rcases coeff_zero_one_two_three_prod_linear Finset.univ (fun i : Fin N ↦ (a i : ℚ)) with
    ⟨_, hp1, _, _⟩
  rcases coeff_zero_one_two_three_prod_linear Finset.univ (fun l : Fin m ↦ (k l : ℚ)) with
    ⟨hq0, hq1, _, _⟩
  rw [(coeff_mul_one_two_three _ _).1, ← chernCoeff_def, ← chernCoeff_def, chernCoeff_zero, hq1,
    hq0, hp1] at hmul
  linarith

/-- `chernCoeff a k 1` coincides with `(firstChernCoeff a k : ℚ)`. -/
theorem chernCoeff_one_eq_firstChernCoeff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    chernCoeff a k 1 = (firstChernCoeff a k : ℚ) := by
  rw [chernCoeff_one, firstChernCoeff_def]; push_cast; rfl

/-- Closed-form Newton formula for $c_2 = \frac{P_1(a, k)^2 - P_2(a, k)}{2}$. -/
theorem chernCoeff_two {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    chernCoeff a k 2 = (chernPowerDiff a k 1 ^ 2 - chernPowerDiff a k 2) / 2 := by
  have hmul := congrArg (PowerSeries.coeff 2) (totalChernSeries_mul_denom a k)
  rcases coeff_zero_one_two_three_prod_linear Finset.univ (fun i : Fin N ↦ (a i : ℚ)) with
    ⟨_, _, hp2, _⟩
  rcases coeff_zero_one_two_three_prod_linear Finset.univ (fun l : Fin m ↦ (k l : ℚ)) with
    ⟨hq0, hq1, hq2, _⟩
  rw [(coeff_mul_one_two_three _ _).2.1, ← chernCoeff_def, ← chernCoeff_def, ← chernCoeff_def,
    chernCoeff_zero, chernCoeff_one, hq0, hq1, hq2, hp2] at hmul
  simp only [chernPowerDiff_apply, pow_one]; linarith

/-- Expanded sum-and-square formula for the second Chern class coefficient $c_2$. -/
theorem chernCoeff_two_expanded {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    chernCoeff a k 2 =
      ((∑ i : Fin N, (a i : ℚ)) ^ 2 - ∑ i : Fin N, (a i : ℚ) ^ 2) / 2 -
        (∑ i : Fin N, (a i : ℚ)) * (∑ l : Fin m, (k l : ℚ)) +
        ((∑ l : Fin m, (k l : ℚ)) ^ 2 + ∑ l : Fin m, (k l : ℚ) ^ 2) / 2 := by
  rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]; simp only [pow_one]; ring

/-- Closed-form Newton formula for
$c_3 = \frac{P_1(a, k)^3 - 3 P_1(a, k) P_2(a, k) + 2 P_3(a, k)}{6}$. -/
theorem chernCoeff_three {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    chernCoeff a k 3 =
      (chernPowerDiff a k 1 ^ 3 - 3 * chernPowerDiff a k 1 * chernPowerDiff a k 2 +
        2 * chernPowerDiff a k 3) / 6 := by
  have hmul := congrArg (PowerSeries.coeff 3) (totalChernSeries_mul_denom a k)
  rcases coeff_zero_one_two_three_prod_linear Finset.univ (fun i : Fin N ↦ (a i : ℚ)) with
    ⟨_, _, _, hp3⟩
  rcases coeff_zero_one_two_three_prod_linear Finset.univ (fun l : Fin m ↦ (k l : ℚ)) with
    ⟨hq0, hq1, hq2, hq3⟩
  rw [(coeff_mul_one_two_three _ _).2.2, ← chernCoeff_def, ← chernCoeff_def, ← chernCoeff_def,
    ← chernCoeff_def, chernCoeff_zero, chernCoeff_one, chernCoeff_two, hq0, hq1, hq2, hq3,
    hp3] at hmul
  simp only [chernPowerDiff_apply, pow_one] at hmul ⊢; linarith

/-- On any Calabi–Yau complete intersection ($c_1 = 0$), $c_3 = \frac{1}{3}(\sum_i a_i^3 -
\sum_l k_l^3)$. -/
theorem chernCoeff_three_of_isCalabiYau {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hcy : IsCalabiYauWCI a k) :
    chernCoeff a k 3 = ((∑ i : Fin N, (a i : ℚ) ^ 3) - ∑ l : Fin m, (k l : ℚ) ^ 3) / 3 := by
  have hp1 : chernPowerDiff a k 1 = 0 := by
    rw [chernPowerDiff_apply]
    simp only [pow_one, sub_eq_zero]
    exact_mod_cast hcy
  rw [chernCoeff_three, hp1, chernPowerDiff_apply a k 3]; ring

/-- Genus-$1$ degree-$0$ constant $w(\mathcal{O}_h)_{1, 0} = -\frac{\prod_l k_l}{24 \prod_i a_i}
c_{N - m - 2}$. -/
noncomputable def genusOneDegreeZeroConst {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) : ℚ :=
  -((∏ l : Fin m, (k l : ℚ)) / (24 * ∏ i : Fin N, (a i : ℚ))) * chernCoeff a k (N - m - 2)

/-- Definitional unfolding of `genusOneDegreeZeroConst`. -/
lemma genusOneDegreeZeroConst_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) :
    genusOneDegreeZeroConst a k =
      -((∏ l : Fin m, (k l : ℚ)) / (24 * ∏ i : Fin N, (a i : ℚ))) * chernCoeff a k (N - m - 2) :=
  rfl

/-- Evaluation of `genusOneDegreeZeroConst` on the three Calabi–Yau threefolds
($-7/4$, $-11/6$, $-17/12$). -/
theorem genusOneDegreeZeroConst_calabiYau_threefolds :
    genusOneDegreeZeroConst weightsP11112 ![6] = -7 / 4 ∧
      genusOneDegreeZeroConst weightsP11114 ![8] = -11 / 6 ∧
      genusOneDegreeZeroConst weightsP11125 ![10] = -17 / 12 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [genusOneDegreeZeroConst_def]
      change -((∏ l : Fin 1, _) / (24 * ∏ i : Fin 5, _)) * chernCoeff _ _ 2 = _
      rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
      simp [Fin.sum_univ_five, Fin.prod_univ_five, weightsP11112, weightsP11114, weightsP11125]
      norm_num

/-- Expected complex virtual dimension of $\overline{M}_{g, \sum_p n_p}(P(a \mid k), d)$. -/
def gwExpectedDim {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (g d : ℕ)
    (n : Fin (N - m) → ℕ) : ℤ :=
  AlgebraicGeometry.expectedVirtualDim ((N : ℤ) - m - 1) g (∑ p : Fin (N - m), (n p : ℤ))
    (firstChernCoeff a k * d)

/-- Definitional unfolding of `gwExpectedDim`. -/
lemma gwExpectedDim_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (g d : ℕ)
    (n : Fin (N - m) → ℕ) :
    gwExpectedDim a k g d n =
      AlgebraicGeometry.expectedVirtualDim ((N : ℤ) - m - 1) g (∑ p : Fin (N - m), (n p : ℤ))
        (firstChernCoeff a k * d) := rfl

/-- Topological Gromov–Witten selection rule `gwExpectedDim a k g d n = ∑_p p * n_p`. -/
def SatisfiesGWSelectionRule {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (g d : ℕ)
    (n : Fin (N - m) → ℕ) : Prop :=
  gwExpectedDim a k g d n = ∑ p : Fin (N - m), (n p : ℤ) * (p.val : ℤ)

/-- Characterization of `SatisfiesGWSelectionRule` for arbitrary genus $g$. -/
theorem satisfiesGWSelectionRule_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (g d : ℕ)
    (n : Fin (N - m) → ℕ) :
    SatisfiesGWSelectionRule a k g d n ↔
      (1 - (g : ℤ)) * ((N : ℤ) - m - 1) + firstChernCoeff a k * d + (3 * (g : ℤ) - 3) =
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) := by
  rw [SatisfiesGWSelectionRule, gwExpectedDim_def, AlgebraicGeometry.expectedVirtualDim_def]
  have hring : (1 - (g : ℤ)) * ((N : ℤ) - m - 1 - 3) =
      (1 - (g : ℤ)) * ((N : ℤ) - m - 1) + (3 * (g : ℤ) - 3) := by ring
  have hsum : ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) =
      (∑ p : Fin (N - m), (n p : ℤ) * (p.val : ℤ)) - ∑ p : Fin (N - m), (n p : ℤ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hring, hsum]; omega

/-- Exact genus-$0$ Gromov–Witten selection rule $c_1 d + (N - m - 4) = \sum_p n_p (p - 1)$. -/
@[simp, grind =]
theorem satisfiesGWSelectionRule_zero_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) :
    SatisfiesGWSelectionRule a k 0 d n ↔
      firstChernCoeff a k * d + ((N : ℤ) - m - 4) =
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) := by
  rw [satisfiesGWSelectionRule_iff]; simp only [Nat.cast_zero]; omega

/-- Exact genus-$1$ Gromov–Witten selection rule $c_1 d = \sum_p n_p (p - 1)$. -/
@[simp, grind =]
theorem satisfiesGWSelectionRule_one_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) :
    SatisfiesGWSelectionRule a k 1 d n ↔
      firstChernCoeff a k * d = ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) := by
  rw [satisfiesGWSelectionRule_iff]; simp only [Nat.cast_one]; omega

/-- Unscaled selection-rule equation $(N - m - 1) + c_1 d + (3g - 3) = \sum_p n_p (p - 1)$
omitting $(1 - g)$ before $N - m - 1$. -/
def UnscaledEq21SelectionRule {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (g d : ℕ)
    (n : Fin (N - m) → ℕ) : Prop :=
  ((N : ℤ) - m - 1) + firstChernCoeff a k * d + (3 * (g : ℤ) - 3) =
    ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)

/-- At genus $g = 0$, `UnscaledEq21SelectionRule` agrees with `SatisfiesGWSelectionRule`. -/
theorem unscaledEq21SelectionRule_zero_iff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) :
    UnscaledEq21SelectionRule a k 0 d n ↔ SatisfiesGWSelectionRule a k 0 d n := by
  rw [UnscaledEq21SelectionRule, satisfiesGWSelectionRule_zero_iff]
  simp only [Nat.cast_zero]; omega

/-- At genus $g = 1$, for a tuple satisfying `SatisfiesGWSelectionRule`, `UnscaledEq21SelectionRule`
holds iff $(N : \mathbb{Z}) - m - 1 = 0$. -/
theorem unscaledEq21SelectionRule_one_iff_of_satisfies {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {d : ℕ} {n : Fin (N - m) → ℕ} (hsat : SatisfiesGWSelectionRule a k 1 d n) :
    UnscaledEq21SelectionRule a k 1 d n ↔ (N : ℤ) - m - 1 = 0 := by
  rw [satisfiesGWSelectionRule_one_iff] at hsat
  rw [UnscaledEq21SelectionRule, ← hsat]; simp only [Nat.cast_one]; omega

/-- Concrete genus-$1$ counterexample on $P(1, 1, 1, 1, 2 \mid 2)$ at $d = 1$ and
$n = (0, 0, 0, 2)$ separating `SatisfiesGWSelectionRule` from `UnscaledEq21SelectionRule`. -/
theorem erratum2a_counterexample_P11112_2 :
    IsAdmissibleAmbient weightsP11112 ![2] ∧
      IsFanoWCI weightsP11112 ![2] ∧
      SatisfiesGWSelectionRule weightsP11112 ![2] 1 1 ![0, 0, 0, 2] ∧
      ¬ UnscaledEq21SelectionRule weightsP11112 ![2] 1 1 ![0, 0, 0, 2] := by
  refine ⟨⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide,
      ⟨by decide, rfl, by decide⟩, fun l ↦ by fin_cases l; decide,
      fun l i ↦ by fin_cases l; fin_cases i <;> decide⟩,
    by decide, ?_, ?_⟩
  · rw [satisfiesGWSelectionRule_one_iff]
    simp [firstChernCoeff, Fin.sum_univ_five, Fin.sum_univ_four, weightsP11112]
  · rw [UnscaledEq21SelectionRule]
    simp [firstChernCoeff, Fin.sum_univ_five, Fin.sum_univ_four, weightsP11112]

/-- Shifted genus-$0$ equation $c_1 d + (N - m - 2) = \sum_p n_p (p - 1)$ carrying $+ N - m - 2$
in place of $+ N - m - 4$. -/
def ShiftedLine227GenusZeroRule {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) : Prop :=
  firstChernCoeff a k * d + ((N : ℤ) - m - 2) =
    ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)

/-- `SatisfiesGWSelectionRule a k 0 d n` and `ShiftedLine227GenusZeroRule a k d n` are mutually
exclusive. -/
theorem not_shiftedLine227GenusZeroRule_of_satisfies {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {d : ℕ} {n : Fin (N - m) → ℕ} (hsat : SatisfiesGWSelectionRule a k 0 d n) :
    ¬ ShiftedLine227GenusZeroRule a k d n := by
  rw [satisfiesGWSelectionRule_zero_iff] at hsat
  rw [ShiftedLine227GenusZeroRule, ← hsat]; omega

/-- Concrete genus-$0$ counterexample on $P(1, 1, 1, 1, 2 \mid 2)$ at $d = 1$ and
$n = (0, 0, 0, 2)$ ($\langle (\mathcal{O}_{h^3})^2 \rangle_{0, 1} = 1 \neq 0$) separating
`SatisfiesGWSelectionRule` from `ShiftedLine227GenusZeroRule`. -/
theorem erratum2b_counterexample_P11112_2 :
    IsAdmissibleAmbient weightsP11112 ![2] ∧
      SatisfiesGWSelectionRule weightsP11112 ![2] 0 1 ![0, 0, 0, 2] ∧
      ¬ ShiftedLine227GenusZeroRule weightsP11112 ![2] 1 ![0, 0, 0, 2] := by
  have hsat : SatisfiesGWSelectionRule weightsP11112 ![2] 0 1 ![0, 0, 0, 2] := by
    rw [satisfiesGWSelectionRule_zero_iff]
    simp [firstChernCoeff, Fin.sum_univ_five, Fin.sum_univ_four, weightsP11112]
  exact ⟨erratum2a_counterexample_P11112_2.1, hsat,
    not_shiftedLine227GenusZeroRule_of_satisfies hsat⟩

end ChernSeriesAndSelectionRules

end Papers.arxiv_2504_14273

end
