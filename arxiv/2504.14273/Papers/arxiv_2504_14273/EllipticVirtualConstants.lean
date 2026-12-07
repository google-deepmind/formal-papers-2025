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

public import Papers.arxiv_2504_14273.ResidueFoundations
public import Papers.arxiv_2504_14273.WeightedCompleteIntersection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Elliptic Virtual Structure Constant Graphs, Integrands, and Point-Cluster Evaluation

This module formalizes under standard Lean axioms the four graph families (types~(i)–(iv)),
integrands $f_\Gamma$, and sequential residue operators defining the genus-$1$ elliptic virtual
structure constants $w(\prod_{p=0}^{N-m-1} (\mathcal{O}_{h^p})^{n_p})_{1, d}$ of weighted complete
intersections $P(a_1, \dots, a_N \mid k_1, \dots, k_m)$, together with the projective hypersurface
reduction (Remark 3.3), the closed-form evaluation of the Type~(iv) point-cluster contribution, and
the K3 surface $(2, 2, 2)_6$ counterexample demonstrating the exponent $N - m - 1$ in the top Chern
monomial $c_T(z) = c_{N - m - 1} z^{N - m - 1}$.

Selection rules, string/divisor laws, Calabi–Yau Type~(iii) vanishing (Appendix A), the elliptic
mirror generating series $F_1^B$ and $F_1^A$, and BCOV elliptic curve extraction are proved in
`Papers.arxiv_2504_14273.EllipticVirtualStructureProperties` and
`Papers.arxiv_2504_14273.EllipticMirrorBCOV`.

## Main declarations

- **Top Chern monomials, symmetric factor $R(d)$, and graph types**:
  `topChernPoly`, `topChernPolyPrinted`, `symmetricFactorR`, `symmetricFactorR_hypersurface`,
  `typeIIIFactor_hypersurface`, `GraphTypeI`, `GraphTypeIII`.
- **Integrands and sequential residue operators for graph types (i)–(iv)**:
  `armPrevVar`, `armEdgePolyWSum`, `armChainFactor`, `integrandTypeI`, `integrandTypeIPrinted`,
  `cyclicPrev`, `cyclicNext`, `integrandTypeII`, `integrandTypeIII`, `integrandTypeIV`,
  `polyQ_of_forall_eq_one`, `integrandTypeII_projectiveHypersurface`,
  `integrandTypeIV_projectiveHypersurface`, `integrandTypeI_eq_ge_two`, `resTypeI`,
  `resTypeIPrinted`, `resTypeII`, `resTypeIII`, `resTypeIV`, `ellipticVirtualConst`,
  `ellipticVirtualConst_zero`, `ellipticVirtualConst_of_pos`.
- **Type (iv) closed form and K3 $(2, 2, 2)_6$ counterexample**:
  `resTypeIV_eq`, `weightsK3_222`, `degreesK3_222`, `erratum5_counterexample_K3_222_6`.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):

- Section 1, lines 62–79, Section 3, lines 289–291 & Section 4.2, lines 380–382:
  `symmetricFactorR`, `symmetricFactorR_hypersurface`, `typeIIIFactor_hypersurface`,
  `polyQ_of_forall_eq_one`, `integrandTypeII_projectiveHypersurface`,
  `integrandTypeIV_projectiveHypersurface`.
- Section 3, lines 253–257: `ellipticVirtualConst` at $d = 0$, `ellipticVirtualConst_zero`.
- Section 4.1–4.2, lines 313–395: `topChernPoly`, `GraphTypeI`, `GraphTypeIII`,
  `integrandTypeI`, `integrandTypeII`, `integrandTypeIII`, `integrandTypeIV`, `resTypeI`,
  `resTypeII`, `resTypeIII`, `resTypeIV`, `ellipticVirtualConst`, `resTypeIV_eq`.

## Formalization Notes

- **Section 4.2, line 349**: Prints $c_T(z) := c_{N - m - 1} z$ instead of
  $c_T(z) := c_{N - m - 1} z^{N - m - 1}$. On the K3 surface
  $(2, 2, 2)_6 = P(1, 1, 1, 1, 1, 1 \mid 2, 2, 2)$ ($N - m - 1 = 2$) at $d = 1$ with zero
  insertions (`erratum5_counterexample_K3_222_6`), `topChernPoly` ($3 z^2$) gives `resTypeI = 8`
  canceling `resTypeIV = -8` to yield `ellipticVirtualConst = 0` (matching Section 5.3, line 730),
  whereas `topChernPolyPrinted` ($3 z$) has homogeneous degree $1$ and gives
  `resTypeIPrinted = 0`, leaving $-8 \ne 0$.
-/

@[expose] public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Top Chern Monomial, Symmetric Factor, and Graph Types -/

section SetupAndGraphs

/-- Repaired top Chern monomial $c_T(z) = c_{N - m - 1} z^{N - m - 1}$. -/
def topChernPoly {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (z : ℂ) : ℂ :=
  (chernCoeff a k (N - m - 1) : ℂ) * z ^ (N - m - 1)

theorem topChernPoly_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (z : ℂ) :
    topChernPoly a k z = (chernCoeff a k (N - m - 1) : ℂ) * z ^ (N - m - 1) := rfl

/-- Printed linear top Chern monomial $c_{N - m - 1} z$ (linear in $z$ for all dimensions). -/
def topChernPolyPrinted {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (z : ℂ) : ℂ :=
  (chernCoeff a k (N - m - 1) : ℂ) * z

theorem topChernPolyPrinted_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (z : ℂ) :
    topChernPolyPrinted a k z = (chernCoeff a k (N - m - 1) : ℂ) * z := rfl

theorem topChernPoly_smul {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (c z : ℂ) :
    topChernPoly a k (c * z) = c ^ (N - m - 1) * topChernPoly a k z := by
  rw [topChernPoly_def, topChernPoly_def, mul_pow]; ring

theorem topChernPoly_eq_printed_of_dim_eq_one {N m : ℕ} (hdim : N - m - 1 = 1)
    (a : Fin N → ℕ) (k : Fin m → ℕ) (z : ℂ) :
    topChernPoly a k z = topChernPolyPrinted a k z := by
  simp [topChernPoly, topChernPolyPrinted, hdim]

/-- Symmetric factor
$R(d) = (\prod_i a_i) \left(\frac{N - m}{2 d} -
\left(\sum_j \frac{1}{a_j} - \sum_l \frac{1}{k_l}\right) \frac{1}{d^2}\right)$. -/
def symmetricFactorR {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ) : ℚ :=
  (∏ i : Fin N, (a i : ℚ)) *
    ((((N : ℚ) - m) / 2) * (1 / (d : ℚ)) -
      ((∑ j : Fin N, 1 / (a j : ℚ)) - ∑ l : Fin m, 1 / (k l : ℚ)) * (1 / ((d : ℚ) ^ 2)))

theorem symmetricFactorR_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ) :
    symmetricFactorR a k d =
      (∏ i : Fin N, (a i : ℚ)) *
        ((((N : ℚ) - m) / 2) * (1 / (d : ℚ)) -
          ((∑ j : Fin N, 1 / (a j : ℚ)) - ∑ l : Fin m, 1 / (k l : ℚ)) *
            (1 / ((d : ℚ) ^ 2))) := rfl

/-- Projective hypersurface specialization ($m = 1$, $a_i = 1$) of `symmetricFactorR`. -/
theorem symmetricFactorR_hypersurface {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, a i = 1)
    (k : Fin 1 → ℕ) (d : ℕ) :
    symmetricFactorR a k d =
      (((N : ℚ) - 1) / 2) / (d : ℚ) - ((N : ℚ) - 1 / (k 0 : ℚ)) / (d : ℚ) ^ 2 := by
  have hprod : (∏ i : Fin N, (a i : ℚ)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [ha i]
  have hsum : (∑ j : Fin N, 1 / (a j : ℚ)) = (N : ℚ) := by
    simp [ha]
  rw [symmetricFactorR_def, hprod, one_mul, hsum, Fin.sum_univ_one]
  push_cast; ring

/-- Projective hypersurface specialization ($m = 1$) of the Type (iii) rational prefactor. -/
theorem typeIIIFactor_hypersurface (N m : ℕ) (hm : m = 1) (w z₀ : ℂ) :
    -(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N =
      -(((N : ℂ) - 1) / (N : ℂ)) / w ^ N - (((N : ℂ) + 1) / (N : ℂ)) / z₀ ^ N := by
  subst hm; norm_num

/-- Graph index type for Type (i) star graphs of degree $d$. -/
abbrev GraphTypeI (d : ℕ) : Type := Nat.Partition d

/-- Graph index type for Type (iii) star graphs of degree $d$ with a cluster vertex of degree
$f \in [1, d - 1]$ and arm partition $\sigma \in P_{d - f}$. -/
abbrev GraphTypeIII (d : ℕ) : Type := Σ f : Finset.Ico 1 d, Nat.Partition (d - f.val)

end SetupAndGraphs

/-! ### 2. Integrands, Residue Operations, and Elliptic Virtual Structure Constants -/

section IntegrandsAndResidues

/-- Preceding variable along arm `i` at step `j`: `z₀` for `j = 0` and `zs i (j - 1)` for
`j ≥ 1`. -/
def armPrevVar {dims : List ℕ} (z₀ : ℂ) (zs : ArmVars dims) (i : Fin dims.length)
    (j : Fin (dims.get i)) : ℂ :=
  if hj : j.val = 0 then z₀ else zs i ⟨j.val - 1, by omega⟩

theorem armPrevVar_def {dims : List ℕ} (z₀ : ℂ) (zs : ArmVars dims) (i : Fin dims.length)
    (j : Fin (dims.get i)) :
    armPrevVar z₀ zs i j =
      if _hj : j.val = 0 then z₀ else zs i ⟨j.val - 1, by omega⟩ := rfl

@[simp, grind =]
lemma armPrevVar_zero {dims : List ℕ} (z₀ : ℂ) (zs : ArmVars dims) (i : Fin dims.length)
    (h0 : 0 < dims.get i) :
    armPrevVar z₀ zs i ⟨0, h0⟩ = z₀ := rfl

@[simp, grind =]
lemma armPrevVar_succ {dims : List ℕ} (z₀ : ℂ) (zs : ArmVars dims) (i : Fin dims.length)
    {j : ℕ} (hj : j + 1 < dims.get i) :
    armPrevVar z₀ zs i ⟨j + 1, hj⟩ = zs i ⟨j, by omega⟩ := rfl

lemma armPrevVar_smul {dims : List ℕ} (c z₀ : ℂ) (zs : ArmVars dims) (i : Fin dims.length)
    (j : Fin (dims.get i)) :
    armPrevVar (c * z₀) (fun i' j' ↦ c * zs i' j') i j = c * armPrevVar z₀ zs i j := by
  unfold armPrevVar; split_ifs <;> rfl

/-- Total arm edge polynomial factor $\sum_i \sum_j w_p(z_{i, j - 1}, z_{i, j})$. -/
def armEdgePolyWSum {dims : List ℕ} (p : ℕ) (z₀ : ℂ) (zs : ArmVars dims) : ℂ :=
  ∑ i : Fin dims.length, ∑ j : Fin (dims.get i), polyW p (armPrevVar z₀ zs i j) (zs i j)

theorem armEdgePolyWSum_def {dims : List ℕ} (p : ℕ) (z₀ : ℂ) (zs : ArmVars dims) :
    armEdgePolyWSum p z₀ zs =
      ∑ i : Fin dims.length, ∑ j : Fin (dims.get i),
        polyW p (armPrevVar z₀ zs i j) (zs i j) := rfl

@[simp]
lemma armEdgePolyWSum_zero {dims : List ℕ} (z₀ : ℂ) (zs : ArmVars dims) :
    armEdgePolyWSum 0 z₀ zs = 0 := by
  simp [armEdgePolyWSum]

private lemma sum_fin_list_get (dims : List ℕ) :
    ∑ i : Fin dims.length, dims.get i = dims.sum := by
  induction dims with
  | nil => simp
  | cons d ds ih =>
    rw [List.sum_cons]
    have h := Fin.sum_univ_succ (fun i : Fin (d :: ds).length ↦ (d :: ds).get i)
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ] at h ih ⊢
    rw [h, ih]

@[simp]
lemma armEdgePolyWSum_one {dims : List ℕ} (z₀ : ℂ) (zs : ArmVars dims) :
    armEdgePolyWSum 1 z₀ zs = (dims.sum : ℂ) := by
  simp only [armEdgePolyWSum, polyW_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Nat.cast_sum]
  congr 1
  exact sum_fin_list_get dims

lemma armEdgePolyWSum_smul {dims : List ℕ} (p : ℕ) (c z₀ : ℂ) (zs : ArmVars dims) :
    armEdgePolyWSum p (c * z₀) (fun i j ↦ c * zs i j) =
      c ^ ((p : ℤ) - 1) * armEdgePolyWSum p z₀ zs := by
  simp only [armEdgePolyWSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [armPrevVar_smul, polyW_smul_zpow]

/-- Type (i) and (iii) shared arm propagator and vertex product along `dims`. -/
def armChainFactor {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (dims : List ℕ)
    (z₀ : ℂ) (zs : ArmVars dims) : ℂ :=
  (∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / (zs i j) ^ N) *
    (∏ i : Fin dims.length,
      if h0 : 0 < dims.get i then
        (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
          (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀))
      else 1) *
    (∏ i : Fin dims.length,
      ∏ j : Fin (dims.get i - 1),
        (∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)) /
          (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
            (2 * zs i ⟨j.val, by omega⟩ -
              armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
            ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩))

theorem armChainFactor_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (dims : List ℕ)
    (z₀ : ℂ) (zs : ArmVars dims) :
    armChainFactor a k dims z₀ zs =
      (∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / (zs i j) ^ N) *
        (∏ i : Fin dims.length,
          if h0 : 0 < dims.get i then
            (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
              (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀))
          else 1) *
        (∏ i : Fin dims.length,
          ∏ j : Fin (dims.get i - 1),
            (∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)) /
              (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
                (2 * zs i ⟨j.val, by omega⟩ -
                  armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
                ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)) := rfl

lemma armChainFactor_nil {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (z₀ : ℂ) (zs : ArmVars []) :
    armChainFactor a k [] z₀ zs = 1 := by
  simp [armChainFactor]

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {c : ℂ} (hc : c ≠ 0)
    (e : ι → ℤ) :
    (∏ i ∈ s, c ^ (e i)) = c ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hc]

private lemma zpow_sum_univ_get {dims : List ℕ} {c : ℂ} (hc : c ≠ 0) (Δ : ℤ) :
    (∏ i : Fin dims.length, (c ^ Δ) ^ (dims.get i)) = c ^ (Δ * (dims.sum : ℤ)) := by
  have hexp : ∀ i : Fin dims.length, (c ^ Δ) ^ (dims.get i) = c ^ (Δ * (dims.get i : ℤ)) :=
    fun i ↦ by rw [← zpow_natCast, ← zpow_mul]
  simp_rw [hexp, prod_zpow_eq_zpow_sum _ hc, ← Finset.mul_sum]
  congr 2
  exact_mod_cast sum_fin_list_get dims

private lemma zpow_sum_sub_one_of_pos {dims : List ℕ} (hpos : ∀ d ∈ dims, 0 < d)
    {c : ℂ} (hc : c ≠ 0) (Δ : ℤ) :
    (∏ i : Fin dims.length, (c ^ Δ) ^ (dims.get i - 1)) =
      c ^ (Δ * ((dims.sum : ℤ) - (dims.length : ℤ))) := by
  have hle : ∀ i : Fin dims.length, 1 ≤ dims.get i := fun i ↦ hpos _ (List.get_mem _ _)
  have hnat : (∑ i : Fin dims.length, (dims.get i - 1)) + dims.length = dims.sum := by
    calc
      (∑ i : Fin dims.length, (dims.get i - 1)) + dims.length
          = ∑ i : Fin dims.length, ((dims.get i - 1) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
      _ = ∑ i : Fin dims.length, dims.get i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      _ = dims.sum := sum_fin_list_get dims
  have hsum : (∑ i : Fin dims.length, ((dims.get i - 1 : ℕ) : ℤ)) =
      (dims.sum : ℤ) - (dims.length : ℤ) := by
    have hz : ((∑ i : Fin dims.length, (dims.get i - 1) : ℕ) : ℤ) + (dims.length : ℤ) =
        (dims.sum : ℤ) := by exact_mod_cast hnat
    rw [Nat.cast_sum] at hz
    omega
  have hexp : ∀ i : Fin dims.length,
      (c ^ Δ) ^ (dims.get i - 1) = c ^ (Δ * ((dims.get i - 1 : ℕ) : ℤ)) :=
    fun i ↦ by rw [← zpow_natCast, ← zpow_mul]
  simp_rw [hexp, prod_zpow_eq_zpow_sum _ hc, ← Finset.mul_sum, hsum]

private lemma prod_polyE_div_polyQ_smul {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    {c : ℂ} (hc : c ≠ 0) (x y : ℂ) :
    ((∏ l : Fin m, polyE (k l) (c * x) (c * y)) / polyQ a (c * x) (c * y)) =
      c ^ (((∑ l : Fin m, (k l : ℤ)) + (m : ℤ)) - ∑ i : Fin N, ((a i - 1 : ℕ) : ℤ)) *
        ((∏ l : Fin m, polyE (k l) x y) / polyQ a x y) := by
  have hE : (∏ l : Fin m, polyE (k l) (c * x) (c * y)) =
      c ^ (∑ l : Fin m, (k l + 1)) * ∏ l : Fin m, polyE (k l) x y := by
    simp_rw [polyE_smul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hQ := polyQ_smul a c x y
  rw [hE, hQ]
  have hEexp : ((∑ l : Fin m, (k l + 1) : ℕ) : ℤ) = (∑ l : Fin m, (k l : ℤ)) + (m : ℤ) := by
    push_cast [Finset.sum_add_distrib]; simp
  have hQexp : ((∑ i : Fin N, (a i - 1) : ℕ) : ℤ) = ∑ i : Fin N, ((a i - 1 : ℕ) : ℤ) := by
    push_cast; rfl
  rw [← zpow_natCast c (∑ l, (k l + 1)), ← zpow_natCast c (∑ i, (a i - 1)),
    hEexp, hQexp, zpow_sub₀ hc]
  field_simp [zpow_ne_zero _ hc]

private lemma prod_polyE_div_polyQ_smul_of_pos {N m : ℕ} (a : Fin N → ℕ) (ha : ∀ i, 0 < a i)
    (k : Fin m → ℕ) {c : ℂ} (hc : c ≠ 0) (x y : ℂ) :
    ((∏ l : Fin m, polyE (k l) (c * x) (c * y)) / polyQ a (c * x) (c * y)) =
      c ^ ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (m : ℤ) + (N : ℤ)) *
        ((∏ l : Fin m, polyE (k l) x y) / polyQ a x y) := by
  rw [prod_polyE_div_polyQ_smul a k hc x y]
  have hsum : (∑ i : Fin N, ((a i - 1 : ℕ) : ℤ)) = (∑ i : Fin N, (a i : ℤ)) - (N : ℤ) := by
    have hpt : ∀ i : Fin N, ((a i - 1 : ℕ) : ℤ) = (a i : ℤ) - 1 := fun i ↦ by
      have := ha i; omega
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum]; congr 2; ring

private lemma armChainFactor_smul {N m : ℕ} (a : Fin N → ℕ) (ha : ∀ i, 0 < a i)
    (k : Fin m → ℕ) (dims : List ℕ) (hpos : ∀ d ∈ dims, 0 < d)
    {c : ℂ} (hc : c ≠ 0) (z₀ : ℂ) (zs : ArmVars dims) :
    armChainFactor a k dims (c * z₀) (fun i j ↦ c * zs i j) =
      c ^ (((dims.sum : ℤ) * ((∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)))) +
        (m : ℤ) * (dims.length : ℤ) - (dims.sum : ℤ)) *
        armChainFactor a k dims z₀ zs := by
  let D : ℤ := (∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ))
  have h1 : (∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / (c * zs i j) ^ N) =
      c ^ (-(N : ℤ) * (dims.sum : ℤ)) *
        ∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / (zs i j) ^ N := by
    have hpt : ∀ i : Fin dims.length, ∀ j : Fin (dims.get i),
        1 / (c * zs i j) ^ N = c ^ (-(N : ℤ)) * (1 / (zs i j) ^ N) := fun i j ↦ by
      rw [mul_pow, zpow_neg, zpow_natCast]; field_simp [pow_ne_zero N hc]
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      zpow_sum_univ_get hc]
  have h2 : (∏ i : Fin dims.length,
        if h0 : 0 < dims.get i then
          (∏ l : Fin m, polyE (k l) (c * z₀) (c * zs i ⟨0, h0⟩)) /
            (polyQ a (c * z₀) (c * zs i ⟨0, h0⟩) * (c * zs i ⟨0, h0⟩ - c * z₀))
        else 1) =
      c ^ ((dims.length : ℤ) * (D + (m : ℤ) + (N : ℤ) - 1)) *
        (∏ i : Fin dims.length,
          if h0 : 0 < dims.get i then
            (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
              (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀))
          else 1) := by
    have hpt : ∀ i : Fin dims.length,
        (if h0 : 0 < dims.get i then
          (∏ l : Fin m, polyE (k l) (c * z₀) (c * zs i ⟨0, h0⟩)) /
            (polyQ a (c * z₀) (c * zs i ⟨0, h0⟩) * (c * zs i ⟨0, h0⟩ - c * z₀))
        else 1) =
        c ^ (D + (m : ℤ) + (N : ℤ) - 1) *
          (if h0 : 0 < dims.get i then
            (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
              (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀))
          else 1) := fun i ↦ by
      have h0 : 0 < dims.get i := hpos _ (List.get_mem _ _)
      rw [dite_eq_left h0, dite_eq_left h0]
      have hsub : c * zs i ⟨0, h0⟩ - c * z₀ = c * (zs i ⟨0, h0⟩ - z₀) := by ring
      have hPQ := prod_polyE_div_polyQ_smul_of_pos a ha k hc z₀ (zs i ⟨0, h0⟩)
      let E₀ := ∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)
      let Q₀ := polyQ a z₀ (zs i ⟨0, h0⟩)
      let Z₀ := zs i ⟨0, h0⟩ - z₀
      have hE₀ : (∏ l : Fin m, polyE (k l) (c * z₀) (c * zs i ⟨0, h0⟩)) /
            (polyQ a (c * z₀) (c * zs i ⟨0, h0⟩) * (c * zs i ⟨0, h0⟩ - c * z₀)) =
          ((∏ l : Fin m, polyE (k l) (c * z₀) (c * zs i ⟨0, h0⟩)) /
            polyQ a (c * z₀) (c * zs i ⟨0, h0⟩)) / (c * Z₀) := by
        rw [hsub, div_div]
      rw [hE₀, hPQ]
      have hsubD : D + (m : ℤ) + (N : ℤ) - 1 =
          (∑ l : Fin m, (k l : ℤ)) - (∑ i : Fin N, (a i : ℤ)) + (m : ℤ) + (N : ℤ) - 1 := rfl
      rw [hsubD, zpow_sub_one₀ hc]
      change (c ^ (∑ l : Fin m, (k l : ℤ) - ∑ i : Fin N, (a i : ℤ) + (m : ℤ) + (N : ℤ)) *
          (E₀ / Q₀)) / (c * Z₀) =
        (c ^ (∑ l : Fin m, (k l : ℤ) - ∑ i : Fin N, (a i : ℤ) + (m : ℤ) + (N : ℤ)) * c⁻¹) *
          (E₀ / (Q₀ * Z₀))
      rw [div_eq_mul_inv _ (c * Z₀), mul_inv_rev, div_eq_mul_inv E₀ Q₀,
        div_eq_mul_inv E₀ (Q₀ * Z₀), mul_inv_rev]; ring
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← zpow_natCast, ← zpow_mul, mul_comm (D + (m : ℤ) + (N : ℤ) - 1)]
  have h3 : (∏ i : Fin dims.length,
        ∏ j : Fin (dims.get i - 1),
          (∏ l : Fin m, polyE (k l) (c * zs i ⟨j.val, by omega⟩)
              (c * zs i ⟨j.val + 1, by omega⟩)) /
            (polyQ a (c * zs i ⟨j.val, by omega⟩) (c * zs i ⟨j.val + 1, by omega⟩) *
              (2 * (c * zs i ⟨j.val, by omega⟩) -
                armPrevVar (c * z₀) (fun i' j' ↦ c * zs i' j') i ⟨j.val, by omega⟩ -
                c * zs i ⟨j.val + 1, by omega⟩) *
              ∏ l : Fin m, (k l : ℂ) * (c * zs i ⟨j.val, by omega⟩))) =
      c ^ ((D + (N : ℤ) - 1) * ((dims.sum : ℤ) - (dims.length : ℤ))) *
        (∏ i : Fin dims.length,
          ∏ j : Fin (dims.get i - 1),
            (∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩)
                (zs i ⟨j.val + 1, by omega⟩)) /
              (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
                (2 * zs i ⟨j.val, by omega⟩ -
                  armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
                ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)) := by
    have hpt : ∀ (i : Fin dims.length) (j : Fin (dims.get i - 1)),
        ((∏ l : Fin m, polyE (k l) (c * zs i ⟨j.val, by omega⟩)
            (c * zs i ⟨j.val + 1, by omega⟩)) /
          (polyQ a (c * zs i ⟨j.val, by omega⟩) (c * zs i ⟨j.val + 1, by omega⟩) *
            (2 * (c * zs i ⟨j.val, by omega⟩) -
              armPrevVar (c * z₀) (fun i' j' ↦ c * zs i' j') i ⟨j.val, by omega⟩ -
              c * zs i ⟨j.val + 1, by omega⟩) *
            ∏ l : Fin m, (k l : ℂ) * (c * zs i ⟨j.val, by omega⟩))) =
        c ^ (D + (N : ℤ) - 1) *
          ((∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩)
              (zs i ⟨j.val + 1, by omega⟩)) /
            (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
              (2 * zs i ⟨j.val, by omega⟩ -
                armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
              ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)) := fun i j ↦ by
      have hPQ := prod_polyE_div_polyQ_smul_of_pos a ha k hc
        (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)
      have hprop : 2 * (c * zs i ⟨j.val, by omega⟩) -
          armPrevVar (c * z₀) (fun i' j' ↦ c * zs i' j') i ⟨j.val, by omega⟩ -
          c * zs i ⟨j.val + 1, by omega⟩ =
          c * (2 * zs i ⟨j.val, by omega⟩ -
            armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) := by
        rw [armPrevVar_smul]; ring
      have hkprod : (∏ l : Fin m, (k l : ℂ) * (c * zs i ⟨j.val, by omega⟩)) =
          c ^ (m : ℤ) * ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩ := by
        have hptk : ∀ l : Fin m,
            (k l : ℂ) * (c * zs i ⟨j.val, by omega⟩) =
              c * ((k l : ℂ) * zs i ⟨j.val, by omega⟩) :=
          fun _ ↦ by ring
        simp_rw [hptk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, zpow_natCast]
      rw [hprop, hkprod]
      have hpow : c ^ (D + (N : ℤ) - 1) =
          c ^ (D + (m : ℤ) + (N : ℤ)) / (c * c ^ (m : ℤ)) := by
        have hsub' : D + (m : ℤ) + (N : ℤ) - (1 + (m : ℤ)) = D + (N : ℤ) - 1 := by ring
        have hsum1 : c * c ^ (m : ℤ) = c ^ (1 + (m : ℤ)) := by rw [zpow_add₀ hc, zpow_one]
        rw [hsum1, ← zpow_sub₀ hc, hsub']
      let E := ∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)
      let Q := polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)
      let P := 2 * zs i ⟨j.val, by omega⟩ -
        armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩
      let K := ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩
      have hPQ' : (∏ l : Fin m, polyE (k l) (c * zs i ⟨j.val, by omega⟩)
            (c * zs i ⟨j.val + 1, by omega⟩)) /
          polyQ a (c * zs i ⟨j.val, by omega⟩) (c * zs i ⟨j.val + 1, by omega⟩) =
          c ^ (D + (m : ℤ) + (N : ℤ)) * (E / Q) := hPQ
      calc
        (∏ l : Fin m, polyE (k l) (c * zs i ⟨j.val, by omega⟩) (c * zs i ⟨j.val + 1, by omega⟩)) /
            (polyQ a (c * zs i ⟨j.val, by omega⟩) (c * zs i ⟨j.val + 1, by omega⟩) *
              (c * P) * (c ^ (m : ℤ) * K))
            = (((∏ l : Fin m, polyE (k l) (c * zs i ⟨j.val, by omega⟩)
                  (c * zs i ⟨j.val + 1, by omega⟩)) /
                polyQ a (c * zs i ⟨j.val, by omega⟩) (c * zs i ⟨j.val + 1, by omega⟩))) /
              ((c * c ^ (m : ℤ)) * (P * K)) := by
              rw [div_div]; congr 1; ring
        _ = (c ^ (D + (m : ℤ) + (N : ℤ)) * (E / Q)) / ((c * c ^ (m : ℤ)) * (P * K)) := by
              rw [hPQ']
        _ = (c ^ (D + (m : ℤ) + (N : ℤ)) / (c * c ^ (m : ℤ))) * ((E / Q) / (P * K)) := by
              rw [mul_div_mul_comm]
        _ = c ^ (D + (N : ℤ) - 1) * (E / (Q * P * K)) := by
              rw [← hpow, div_div, mul_assoc Q P K]
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      zpow_sum_sub_one_of_pos hpos hc]
  unfold armChainFactor
  rw [h1, h2, h3]
  set A1 := ∏ i : Fin dims.length, ∏ j : Fin (dims.get i), 1 / zs i j ^ N
  set A2 := ∏ i : Fin dims.length,
    if h0 : 0 < dims.get i then
      (∏ l : Fin m, polyE (k l) z₀ (zs i ⟨0, h0⟩)) /
        (polyQ a z₀ (zs i ⟨0, h0⟩) * (zs i ⟨0, h0⟩ - z₀))
    else 1
  set A3 := ∏ i : Fin dims.length,
    ∏ j : Fin (dims.get i - 1),
      (∏ l : Fin m, polyE (k l) (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩)) /
        (polyQ a (zs i ⟨j.val, by omega⟩) (zs i ⟨j.val + 1, by omega⟩) *
          (2 * zs i ⟨j.val, by omega⟩ -
            armPrevVar z₀ zs i ⟨j.val, by omega⟩ - zs i ⟨j.val + 1, by omega⟩) *
          ∏ l : Fin m, (k l : ℂ) * zs i ⟨j.val, by omega⟩)
  have hexp : -(N : ℤ) * (dims.sum : ℤ) + (dims.length : ℤ) * (D + (m : ℤ) + (N : ℤ) - 1) +
      (D + (N : ℤ) - 1) * ((dims.sum : ℤ) - (dims.length : ℤ)) =
      (dims.sum : ℤ) * D + (m : ℤ) * (dims.length : ℤ) - (dims.sum : ℤ) := by ring
  calc
    (c ^ (-(N : ℤ) * (dims.sum : ℤ)) * A1) *
        (c ^ ((dims.length : ℤ) * (D + (m : ℤ) + (N : ℤ) - 1)) * A2) *
        (c ^ ((D + (N : ℤ) - 1) * ((dims.sum : ℤ) - (dims.length : ℤ))) * A3)
        = (c ^ (-(N : ℤ) * (dims.sum : ℤ)) *
            c ^ ((dims.length : ℤ) * (D + (m : ℤ) + (N : ℤ) - 1)) *
            c ^ ((D + (N : ℤ) - 1) * ((dims.sum : ℤ) - (dims.length : ℤ)))) *
            (A1 * A2 * A3) := by ring
    _ = c ^ ((dims.sum : ℤ) * D + (m : ℤ) * (dims.length : ℤ) - (dims.sum : ℤ)) *
          (A1 * A2 * A3) := by rw [← zpow_add₀ hc, ← zpow_add₀ hc, hexp]

/-- Type (i) integrand $f_\Gamma(z_0, z_{i, j})$ associated with $\sigma \in P_d$. -/
def integrandTypeI {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (σ : Nat.Partition d) (z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) : ℂ :=
  ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ N)) *
    (topChernPoly a k z₀ / (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1))) *
    armChainFactor a k (partitionParts σ) z₀ zs *
    ∏ p : Fin (N - m), (armEdgePolyWSum p.val z₀ zs) ^ (n p)

theorem integrandTypeI_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (σ : Nat.Partition d) (z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) :
    integrandTypeI a k d n σ z₀ zs =
      ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ N)) *
        (topChernPoly a k z₀ / (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1))) *
        armChainFactor a k (partitionParts σ) z₀ zs *
        ∏ p : Fin (N - m), (armEdgePolyWSum p.val z₀ zs) ^ (n p) := rfl

/-- Printed Type (i) integrand using $c_{N - m - 1} z_0$ in place of
$c_{N - m - 1} z_0^{N - m - 1}$. -/
def integrandTypeIPrinted {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (σ : Nat.Partition d) (z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) : ℂ :=
  ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ N)) *
    (topChernPolyPrinted a k z₀ / (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1))) *
    armChainFactor a k (partitionParts σ) z₀ zs *
    ∏ p : Fin (N - m), (armEdgePolyWSum p.val z₀ zs) ^ (n p)

/-- Cyclic predecessor index $(i - 1) \bmod d$ in `Fin d`. -/
def cyclicPrev {d : ℕ} (i : Fin d) : Fin d :=
  ⟨(i.val + d - 1) % d, Nat.mod_lt _ (Fin.pos i)⟩

/-- Cyclic successor index $(i + 1) \bmod d$ in `Fin d`. -/
def cyclicNext {d : ℕ} (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ (Fin.pos i)⟩

lemma cyclicPrev_smul {d : ℕ} (c : ℂ) (zs : Fin d → ℂ) (i : Fin d) :
    c * zs (cyclicPrev i) = (fun j ↦ c * zs j) (cyclicPrev i) := rfl

/-- Type (ii) loop integrand $f_{\Gamma^{\mathrm{loop}}_d}(z_1, \dots, z_d)$. -/
def integrandTypeII {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (zs : Fin d → ℂ) : ℂ :=
  (1 / (2 * (d : ℂ) * (∏ i : Fin N, (a i : ℂ)) ^ d)) *
    (∏ i : Fin d,
      (∏ l : Fin m, polyE (k l) (zs i) (zs (cyclicNext i))) /
        (polyQ a (zs i) (zs (cyclicNext i)) *
          (2 * zs i - zs (cyclicPrev i) - zs (cyclicNext i)) *
          ∏ l : Fin m, (k l : ℂ) * zs i)) *
    (∏ i : Fin d, 1 / (zs i) ^ N) *
    ∏ p : Fin (N - m), (∑ i : Fin d, polyW p.val (zs i) (zs (cyclicNext i))) ^ (n p)

theorem integrandTypeII_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (zs : Fin d → ℂ) :
    integrandTypeII a k d n zs =
      (1 / (2 * (d : ℂ) * (∏ i : Fin N, (a i : ℂ)) ^ d)) *
        (∏ i : Fin d,
          (∏ l : Fin m, polyE (k l) (zs i) (zs (cyclicNext i))) /
            (polyQ a (zs i) (zs (cyclicNext i)) *
              (2 * zs i - zs (cyclicPrev i) - zs (cyclicNext i)) *
              ∏ l : Fin m, (k l : ℂ) * zs i)) *
        (∏ i : Fin d, 1 / (zs i) ^ N) *
        ∏ p : Fin (N - m),
          (∑ i : Fin d, polyW p.val (zs i) (zs (cyclicNext i))) ^ (n p) := rfl

/-- Type (iii) star integrand $f_\Gamma(w, z_0, z_{i, j})$ with cluster degree $f \in [1, d - 1]$
and arm partition $\sigma \in P_{d - f}$. -/
def integrandTypeIII {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (f : ℕ) (σ : Nat.Partition (d - f)) (w z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) : ℂ :=
  ((partitionSym σ : ℂ) /
      (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * z₀ ^ (N * (f - 1)))) *
    (-(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N) *
    (1 / ((w - z₀) ^ 2 * polyQ a w z₀ * (polyQ a z₀ z₀) ^ (f - 1))) *
    (∏ l : Fin m,
      (1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
        (polyE (k l) w z₀ * (polyE (k l) z₀ z₀) ^ (f - 1)) /
        (((k l : ℂ) * w) * ((k l : ℂ) * z₀) ^ f)) *
    armChainFactor a k (partitionParts σ) z₀ zs *
    ∏ p : Fin (N - m),
      (polyW p.val w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p.val z₀ z₀ +
        armEdgePolyWSum p.val z₀ zs) ^ (n p)

theorem integrandTypeIII_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (f : ℕ) (σ : Nat.Partition (d - f)) (w z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) :
    integrandTypeIII a k d n f σ w z₀ zs =
      ((partitionSym σ : ℂ) /
          (24 * (∏ i : Fin N, (a i : ℂ)) ^ d * z₀ ^ (N * (f - 1)))) *
        (-(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N) *
        (1 / ((w - z₀) ^ 2 * polyQ a w z₀ * (polyQ a z₀ z₀) ^ (f - 1))) *
        (∏ l : Fin m,
          (1 / ((k l : ℂ) * z₀) ^ (partitionLen σ - 1)) *
            (polyE (k l) w z₀ * (polyE (k l) z₀ z₀) ^ (f - 1)) /
            (((k l : ℂ) * w) * ((k l : ℂ) * z₀) ^ f)) *
        armChainFactor a k (partitionParts σ) z₀ zs *
        ∏ p : Fin (N - m),
          (polyW p.val w z₀ + ((f - 1 : ℕ) : ℂ) * polyW p.val z₀ z₀ +
            armEdgePolyWSum p.val z₀ zs) ^ (n p) := rfl

/-- Type (iv) point-cluster integrand $f_{\Gamma^{\mathrm{point}}_d}(z_0)$. -/
def integrandTypeIV {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (z₀ : ℂ) : ℂ :=
  ((symmetricFactorR a k d : ℂ) /
      (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ (N * d + 1) * (polyQ a z₀ z₀) ^ d)) *
    (∏ l : Fin m, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀)) ^ d) *
    ∏ p : Fin (N - m), ((d : ℂ) * polyW p.val z₀ z₀) ^ (n p)

theorem integrandTypeIV_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (z₀ : ℂ) :
    integrandTypeIV a k d n z₀ =
      ((symmetricFactorR a k d : ℂ) /
          (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ (N * d + 1) *
            (polyQ a z₀ z₀) ^ d)) *
        (∏ l : Fin m, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀)) ^ d) *
        ∏ p : Fin (N - m), ((d : ℂ) * polyW p.val z₀ z₀) ^ (n p) := rfl

/-- On ordinary projective space ($a_i = 1$ for all $i$), the weight-obstruction polynomial
$q(x, y)$ is identically $1$ (Remark 3.3). -/
theorem polyQ_of_forall_eq_one {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, a i = 1) (x y : ℂ) :
    polyQ a x y = 1 := by
  rw [polyQ_def]
  exact Finset.prod_eq_one fun i _ ↦ by simp [ha i]

/-- Projective hypersurface specialization ($a_i = 1$, $m = 1$, Remark 3.3) of the Type (ii)
loop integrand $f_{\Gamma^{\mathrm{loop}}_d}$. -/
theorem integrandTypeII_projectiveHypersurface {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, a i = 1)
    (k : Fin 1 → ℕ) (d : ℕ) (n : Fin (N - 1) → ℕ) (zs : Fin d → ℂ) :
    integrandTypeII a k d n zs =
      (1 / (2 * (d : ℂ))) *
        (∏ i : Fin d,
          polyE (k 0) (zs i) (zs (cyclicNext i)) /
            ((2 * zs i - zs (cyclicPrev i) - zs (cyclicNext i)) * ((k 0 : ℂ) * zs i))) *
        (∏ i : Fin d, 1 / (zs i) ^ N) *
        ∏ p : Fin (N - 1),
          (∑ i : Fin d, polyW p.val (zs i) (zs (cyclicNext i))) ^ (n p) := by
  rw [integrandTypeII_def]
  have hprod : (∏ i : Fin N, (a i : ℂ)) = 1 := Finset.prod_eq_one fun i _ ↦ by simp [ha i]
  simp_rw [hprod, one_pow, mul_one, Fin.prod_univ_one, polyQ_of_forall_eq_one ha, one_mul]

/-- Projective hypersurface specialization ($a_i = 1$, $m = 1$, Remark 3.3) of the Type (iv)
point-cluster integrand $f_{\Gamma^{\mathrm{point}}_d}$. -/
theorem integrandTypeIV_projectiveHypersurface {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, a i = 1)
    (k : Fin 1 → ℕ) (d : ℕ) (n : Fin (N - 1) → ℕ) (z₀ : ℂ) :
    integrandTypeIV a k d n z₀ =
      (((((((N : ℚ) - 1) / 2) / (d : ℚ) - ((N : ℚ) - 1 / (k 0 : ℚ)) / (d : ℚ) ^ 2 : ℚ) : ℂ)) /
          (24 * z₀ ^ (N * d + 1))) *
        (polyE (k 0) z₀ z₀ / ((k 0 : ℂ) * z₀)) ^ d *
        ∏ p : Fin (N - 1), ((d : ℂ) * polyW p.val z₀ z₀) ^ (n p) := by
  rw [integrandTypeIV_def, symmetricFactorR_hypersurface ha k d]
  have hprod : (∏ i : Fin N, (a i : ℂ)) = 1 := Finset.prod_eq_one fun i _ ↦ by simp [ha i]
  rw [hprod, one_pow, mul_one, polyQ_of_forall_eq_one ha, one_pow, mul_one, Fin.prod_univ_one]

private lemma prod_insertions_eq_of_zero_zero_one {N m : ℕ} (n : Fin (N - m) → ℕ)
    (hm : m + 2 ≤ N) (hn0 : n ⟨0, by omega⟩ = 0) (hn1 : n ⟨1, by omega⟩ = 0)
    (g : ℕ → ℂ) :
    (∏ p : Fin (N - m), (g p.val) ^ (n p)) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin (N - m) ↦ 2 ≤ p.val), (g p.val) ^ (n p) := by
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
  have hp2 : p.val = 0 ∨ p.val = 1 := by omega
  rcases hp2 with h0 | h1
  · have : p = ⟨0, by omega⟩ := Fin.ext h0
    rw [this, hn0, pow_zero]
  · have : p = ⟨1, by omega⟩ := Fin.ext h1
    rw [this, hn1, pow_zero]

/-- When $n_0 = n_1 = 0$, the full insertion product $\prod_{p=0}^{N-m-1}$ equals the
restricted product $\prod_{p=2}^{N-m-1}$ appearing in the displayed integrands. -/
theorem integrandTypeI_eq_ge_two {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (hm : m + 2 ≤ N) (hn0 : n ⟨0, by omega⟩ = 0)
    (hn1 : n ⟨1, by omega⟩ = 0) (σ : Nat.Partition d) (z₀ : ℂ)
    (zs : ArmVars (partitionParts σ)) :
    integrandTypeI a k d n σ z₀ zs =
      ((partitionSym σ : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ N)) *
        (topChernPoly a k z₀ / (∏ l : Fin m, ((k l : ℂ) * z₀) ^ (partitionLen σ - 1))) *
        armChainFactor a k (partitionParts σ) z₀ zs *
        ∏ p ∈ Finset.univ.filter (fun p : Fin (N - m) ↦ 2 ≤ p.val),
          (armEdgePolyWSum p.val z₀ zs) ^ (n p) := by
  rw [integrandTypeI]
  congr 1
  exact prod_insertions_eq_of_zero_zero_one n hm hn0 hn1 (fun p ↦ armEdgePolyWSum p z₀ zs)

/-- Sequential residue $\mathrm{Res}(f_\Gamma)$ for a Type (i) star graph $\sigma \in P_d$. -/
def resTypeI {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (σ : Nat.Partition d) : ℂ :=
  seqArmsResidue (partitionParts σ)
    (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ integrandTypeI a k d n σ z₀ zs) 0)

theorem resTypeI_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (σ : Nat.Partition d) :
    resTypeI a k d n σ =
      seqArmsResidue (partitionParts σ)
        (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ integrandTypeI a k d n σ z₀ zs) 0) := rfl

/-- Sequential residue using the printed linear top Chern factor `integrandTypeIPrinted`. -/
def resTypeIPrinted {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (σ : Nat.Partition d) : ℂ :=
  seqArmsResidue (partitionParts σ)
    (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ integrandTypeIPrinted a k d n σ z₀ zs) 0)

/-- Sequential residue $\mathrm{Res}(f_{\Gamma^{\mathrm{loop}}_d})$ for the Type (ii) loop graph. -/
def resTypeII {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) : ℂ :=
  seqLoopResidue d (integrandTypeII a k d n)

theorem resTypeII_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) :
    resTypeII a k d n = seqLoopResidue d (integrandTypeII a k d n) := rfl

/-- Sequential residue $\mathrm{Res}(f_\Gamma)$ for a Type (iii) star graph with cluster degree $f$
and arm partition $\sigma \in P_{d - f}$. -/
def resTypeIII {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (f : ℕ) (σ : Nat.Partition (d - f)) : ℂ :=
  seqArmsResidue (partitionParts σ)
    (fun zs ↦ TauCeti.Contour.residue
      (fun z₀ ↦ TauCeti.Contour.residue
        (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) 0)

theorem resTypeIII_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) (f : ℕ) (σ : Nat.Partition (d - f)) :
    resTypeIII a k d n f σ =
      seqArmsResidue (partitionParts σ)
        (fun zs ↦ TauCeti.Contour.residue
          (fun z₀ ↦ TauCeti.Contour.residue
            (fun w ↦ integrandTypeIII a k d n f σ w z₀ zs) z₀) 0) := rfl

/-- Residue $\mathrm{Res}_{z_0 = 0}(f_{\Gamma^{\mathrm{point}}_d})$ for the Type (iv) graph. -/
def resTypeIV {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) : ℂ :=
  TauCeti.Contour.residue (integrandTypeIV a k d n) 0

theorem resTypeIV_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) :
    resTypeIV a k d n = TauCeti.Contour.residue (integrandTypeIV a k d n) 0 := rfl

/-- Elliptic virtual structure constant $w(\prod_{p=0}^{N-m-1} (\mathcal{O}_{h^p})^{n_p})_{1, d}$
for $d = 0$ and $d \ge 1$. -/
def ellipticVirtualConst {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (d : ℕ)
    (n : Fin (N - m) → ℕ) : ℂ :=
  if d = 0 then
    if ∃ h1 : 1 < N - m, n = Pi.single ⟨1, h1⟩ 1 then (genusOneDegreeZeroConst a k : ℂ) else 0
  else
    (∑ σ : Nat.Partition d, resTypeI a k d n σ) +
      resTypeII a k d n +
      (∑ f ∈ Finset.Ico 1 d, ∑ σ : Nat.Partition (d - f), resTypeIII a k d n f σ) +
      resTypeIV a k d n

theorem ellipticVirtualConst_zero {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (n : Fin (N - m) → ℕ) :
    ellipticVirtualConst a k 0 n =
      if ∃ h1 : 1 < N - m, n = Pi.single ⟨1, h1⟩ 1 then
        (genusOneDegreeZeroConst a k : ℂ) else 0 := by
  simp [ellipticVirtualConst]

theorem ellipticVirtualConst_of_pos {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) {d : ℕ}
    (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) :
    ellipticVirtualConst a k d n =
      (∑ σ : Nat.Partition d, resTypeI a k d n σ) +
        resTypeII a k d n +
        (∑ f ∈ Finset.Ico 1 d, ∑ σ : Nat.Partition (d - f), resTypeIII a k d n f σ) +
        resTypeIV a k d n := by
  have hd0 : d ≠ 0 := by omega
  simp [ellipticVirtualConst, hd0]

end IntegrandsAndResidues

/-! ### 3. Type (iv) Closed Form and Erratum 5 Counterexample on $(2, 2, 2)_6$ -/

section TypeIVAndErratum5

private lemma polyE_div_diag_eq {k : ℕ} (hk : 0 < k) (z₀ : ℂ) :
    polyE k z₀ z₀ / ((k : ℂ) * z₀) =
      if z₀ = 0 then 0 else ((k : ℂ) * z₀) ^ k := by
  rw [polyE_diag]
  by_cases hz : z₀ = 0
  · subst hz; simp [hk.ne']
  · rw [ite_eq_right hz, pow_succ]
    have hkz : (k : ℂ) * z₀ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hz
    exact mul_div_cancel_right₀ _ hkz

private lemma integrandTypeIV_scale {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    {d : ℕ} (hd : 1 ≤ d) (ha : ∀ i, 0 < a i) (hk : ∀ l, 0 < k l)
    (n : Fin (N - m) → ℕ) {c : ℂ} (hc : c ≠ 0) (z₀ : ℂ) :
    integrandTypeIV a k d n (c * z₀) =
      c ^ ((∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (d : ℤ) - 1) * integrandTypeIV a k d n z₀ := by
  let S : ℤ := ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)
  have hd0 : d ≠ 0 := by omega
  have hQ : (polyQ a (c * z₀) (c * z₀)) ^ d =
      c ^ ((d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) * (polyQ a z₀ z₀) ^ d := by
    have hpt : ∀ i : Fin N, ((a i - 1 : ℕ) : ℤ) = (a i : ℤ) - 1 := fun i ↦ by
      have := ha i; omega
    have hsum : ((∑ i : Fin N, (a i - 1) : ℕ) : ℤ) = (∑ i : Fin N, (a i : ℤ)) - (N : ℤ) := by
      push_cast; simp_rw [hpt, Finset.sum_sub_distrib]; simp
    rw [polyQ_smul, mul_pow, ← pow_mul, ← zpow_natCast c, Nat.cast_mul, mul_comm _ (d : ℤ),
      hsum]
  have hE : (∏ l : Fin m, (polyE (k l) (c * z₀) (c * z₀) / ((k l : ℂ) * (c * z₀))) ^ d) =
      c ^ ((d : ℤ) * (∑ l : Fin m, (k l : ℤ))) *
        ∏ l : Fin m, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀)) ^ d := by
    by_cases hz : z₀ = 0
    · subst hz; simp only [mul_zero]
      rcases m with _ | m
      · simp
      · have hzero : (∏ l : Fin (m + 1),
            (polyE (k l) 0 0 / 0) ^ d) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
          simp [hd0]
        rw [hzero, mul_zero]
    · have hcz : c * z₀ ≠ 0 := mul_ne_zero hc hz
      have hpt : ∀ l : Fin m,
          (polyE (k l) (c * z₀) (c * z₀) / ((k l : ℂ) * (c * z₀))) ^ d =
            (c ^ ((d : ℤ) * (k l : ℤ))) *
              (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀)) ^ d := fun l ↦ by
        rw [polyE_div_diag_eq (hk l) (c * z₀), polyE_div_diag_eq (hk l) z₀,
          ite_eq_right hcz, ite_eq_right hz, mul_left_comm, mul_pow, mul_pow, ← pow_mul,
          ← zpow_natCast c, Nat.cast_mul, mul_comm (k l : ℤ) (d : ℤ)]
      simp_rw [hpt, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ hc, ← Finset.mul_sum]
  have hW : (∏ p : Fin (N - m), ((d : ℂ) * polyW p.val (c * z₀) (c * z₀)) ^ (n p)) =
      c ^ S * ∏ p : Fin (N - m), ((d : ℂ) * polyW p.val z₀ z₀) ^ (n p) := by
    have hpt : ∀ p : Fin (N - m),
        ((d : ℂ) * polyW p.val (c * z₀) (c * z₀)) ^ (n p) =
          c ^ ((n p : ℤ) * ((p.val : ℤ) - 1)) *
            ((d : ℂ) * polyW p.val z₀ z₀) ^ (n p) := fun p ↦ by
      rw [polyW_smul_zpow, mul_left_comm, mul_pow, ← zpow_natCast, ← zpow_mul,
        mul_comm ((p.val : ℤ) - 1)]
    simp_rw [hpt, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ hc]; rfl
  have hden : (c * z₀) ^ (N * d + 1) * (polyQ a (c * z₀) (c * z₀)) ^ d =
      c ^ ((N : ℤ) * (d : ℤ) + 1 + (d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) *
        (z₀ ^ (N * d + 1) * (polyQ a z₀ z₀) ^ d) := by
    rw [mul_pow, hQ, ← zpow_natCast c (N * d + 1), Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hmul : c ^ ((N : ℤ) * (d : ℤ) + 1) * z₀ ^ (N * d + 1) *
        (c ^ ((d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) * (polyQ a z₀ z₀) ^ d) =
        (c ^ ((N : ℤ) * (d : ℤ) + 1) *
          c ^ ((d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ)))) *
          (z₀ ^ (N * d + 1) * (polyQ a z₀ z₀) ^ d) := by ring
    rw [hmul, ← zpow_add₀ hc]
  have hpow :
      (c ^ ((d : ℤ) * (∑ l : Fin m, (k l : ℤ))) * c ^ S) /
          c ^ ((N : ℤ) * (d : ℤ) + 1 + (d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) =
        c ^ (S - firstChernCoeff a k * (d : ℤ) - 1) := by
    rw [← zpow_add₀ hc, ← zpow_sub₀ hc]
    congr 1
    rw [firstChernCoeff_def]
    ring
  unfold integrandTypeIV
  have hden' : 24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * (c * z₀) ^ (N * d + 1) *
      (polyQ a (c * z₀) (c * z₀)) ^ d =
      c ^ ((N : ℤ) * (d : ℤ) + 1 + (d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) *
        (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ (N * d + 1) * (polyQ a z₀ z₀) ^ d) := by
    calc
      24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * (c * z₀) ^ (N * d + 1) *
          (polyQ a (c * z₀) (c * z₀)) ^ d
          = 24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) *
              ((c * z₀) ^ (N * d + 1) * (polyQ a (c * z₀) (c * z₀)) ^ d) := by ring
      _ = 24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) *
            (c ^ ((N : ℤ) * (d : ℤ) + 1 + (d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) *
              (z₀ ^ (N * d + 1) * (polyQ a z₀ z₀) ^ d)) := by rw [hden]
      _ = c ^ ((N : ℤ) * (d : ℤ) + 1 + (d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) *
            (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ (N * d + 1) *
              (polyQ a z₀ z₀) ^ d) := by ring
  rw [hden', hE, hW]
  let C₁ := (symmetricFactorR a k d : ℂ) /
    (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ (N * d + 1) * (polyQ a z₀ z₀) ^ d)
  let C₂ := ∏ l : Fin m, (polyE (k l) z₀ z₀ / ((k l : ℂ) * z₀)) ^ d
  let C₃ := ∏ p : Fin (N - m), ((d : ℂ) * polyW p.val z₀ z₀) ^ (n p)
  have hmain : (symmetricFactorR a k d : ℂ) /
        (c ^ ((N : ℤ) * (d : ℤ) + 1 + (d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ))) *
          (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1) * z₀ ^ (N * d + 1) *
            (polyQ a z₀ z₀) ^ d)) *
        (c ^ ((d : ℤ) * (∑ l : Fin m, (k l : ℤ))) * C₂) * (c ^ S * C₃) =
      ((c ^ ((d : ℤ) * (∑ l : Fin m, (k l : ℤ))) * c ^ S) /
          c ^ ((N : ℤ) * (d : ℤ) + 1 + (d : ℤ) * ((∑ i : Fin N, (a i : ℤ)) - (N : ℤ)))) *
        (C₁ * C₂ * C₃) := by
    rw [div_mul_eq_div_div]
    ring
  rw [hmain, hpow]

private lemma polyW_one_eq_zero_or_one_mul (p : ℕ) :
    polyW p 1 1 = if p = 0 then 0 else (p : ℂ) := by
  rcases p with _ | p <;> simp

private lemma residue_eq_zero_of_scale_ne_neg_one {g : ℂ → ℂ} {Δ : ℤ} (hΔ : Δ + 1 ≠ 0)
    (hg : ∀ c : ℂ, c ≠ 0 → ∀ z : ℂ, g (c * z) = c ^ Δ * g z) :
    TauCeti.Contour.residue g 0 = 0 := by
  have h0 : (0 : ℂ) = (2 : ℂ) * 0 := by ring
  have hres : TauCeti.Contour.residue g 0 = (2 : ℂ) ^ (Δ + 1) * TauCeti.Contour.residue g 0 := by
    have hcomp := TauCeti.Contour.residue_comp_const_mul g 2 0
    rw [← h0] at hcomp
    have hfun : (fun z ↦ g (2 * z)) = fun z ↦ (2 : ℂ) ^ Δ * g z := funext (hg 2 two_ne_zero)
    rw [hfun, TauCeti.Contour.residue_const_mul] at hcomp
    have hmul : 2 * ((2 : ℂ) ^ Δ * TauCeti.Contour.residue g 0) =
        2 * ((2 : ℂ)⁻¹ * TauCeti.Contour.residue g 0) := congrArg ((2 : ℂ) * ·) hcomp
    rw [mul_inv_cancel_left₀ two_ne_zero] at hmul
    have hadd : (2 : ℂ) ^ (Δ + 1) = (2 : ℂ) * (2 : ℂ) ^ Δ := by
      rw [add_comm Δ 1, zpow_add₀ two_ne_zero, zpow_one]
    rw [hadd, mul_assoc]
    exact hmul.symm
  have hnorm : (2 : ℂ) ^ (Δ + 1) ≠ 1 := by
    intro h1
    have hn : ‖(2 : ℂ) ^ (Δ + 1)‖ = 1 := by rw [h1, norm_one]
    rw [norm_zpow, Complex.norm_ofNat] at hn
    rcases lt_trichotomy (Δ + 1) 0 with hlt | heq | hgt
    · linarith [zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) hlt]
    · exact hΔ heq
    · linarith [one_lt_zpow₀ (by norm_num : (1 : ℝ) < 2) hgt]
  have hsub : ((2 : ℂ) ^ (Δ + 1) - 1) * TauCeti.Contour.residue g 0 = 0 := by
    linear_combination -hres
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hnorm)

/-- Exact closed-form evaluation of `resTypeIV` (Type (iv) point-cluster contribution):
equals the closed form when `SatisfiesGWSelectionRule a k 1 d n`, and `0` otherwise. -/
theorem resTypeIV_eq {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) {d : ℕ} (hd : 1 ≤ d)
    (ha : ∀ i, 0 < a i) (hk : ∀ l, 0 < k l) (n : Fin (N - m) → ℕ) :
    resTypeIV a k d n =
      @ite ℂ (SatisfiesGWSelectionRule a k 1 d n) (Classical.propDecidable _)
        (((symmetricFactorR a k d : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ (d + 1))) *
          ((∏ l : Fin m, (k l : ℂ) ^ (k l)) / (∏ i : Fin N, (a i : ℂ) ^ (a i - 1))) ^ d *
          ∏ p : Fin (N - m), (if p.val = 0 then 0 else (d : ℂ) * (p.val : ℂ)) ^ (n p))
        0 := by
  classical
  by_cases hsel : SatisfiesGWSelectionRule a k 1 d n
  · rw [ite_eq_left hsel, resTypeIV]
    have hdeg : (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
        firstChernCoeff a k * (d : ℤ) - 1 = -1 := by
      rw [satisfiesGWSelectionRule_one_iff] at hsel; omega
    have hg : ∀ c : ℂ, c ≠ 0 → integrandTypeIV a k d n c = c⁻¹ * integrandTypeIV a k d n 1 := by
      intro c hc
      simpa [hdeg] using integrandTypeIV_scale a k hd ha hk n hc 1
    rw [residue_zero_of_homog_neg_one hg]
    unfold integrandTypeIV
    have hQ1 : (polyQ a 1 1) ^ d = (∏ i : Fin N, (a i : ℂ) ^ (a i - 1)) ^ d := by
      simp [polyQ_diag]
    have hE1 : (∏ l : Fin m, (polyE (k l) 1 1 / ((k l : ℂ) * 1)) ^ d) =
        (∏ l : Fin m, (k l : ℂ) ^ (k l)) ^ d := by
      calc
        (∏ l : Fin m, (polyE (k l) 1 1 / ((k l : ℂ) * 1)) ^ d)
            = (∏ l : Fin m, polyE (k l) 1 1 / ((k l : ℂ) * 1)) ^ d :=
                Finset.prod_pow (Finset.univ : Finset (Fin m)) d
                  (fun l : Fin m ↦ polyE (k l) 1 1 / ((k l : ℂ) * 1))
        _ = (∏ l : Fin m, (k l : ℂ) ^ (k l)) ^ d := by
              refine congrArg (· ^ d) (Finset.prod_congr rfl fun l _ ↦ ?_)
              rw [polyE_div_diag_eq (hk l) 1, ite_eq_right one_ne_zero, mul_one]
    have hW1 : (∏ p : Fin (N - m), ((d : ℂ) * polyW p.val 1 1) ^ (n p)) =
        ∏ p : Fin (N - m), (if p.val = 0 then 0 else (d : ℂ) * (p.val : ℂ)) ^ (n p) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [polyW_one_eq_zero_or_one_mul]
      by_cases hp : p.val = 0
      · rw [ite_eq_left hp, ite_eq_left hp, mul_zero]
      · rw [ite_eq_right hp, ite_eq_right hp]
    rw [one_pow, mul_one, hQ1, hE1, hW1, div_pow]
    ring
  · rw [ite_eq_right hsel, resTypeIV]
    let Δ : ℤ := (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) -
      firstChernCoeff a k * (d : ℤ) - 1
    have hΔ1 : Δ + 1 ≠ 0 := by
      intro h0
      apply hsel
      rw [satisfiesGWSelectionRule_one_iff]
      dsimp only [Δ] at h0
      omega
    exact residue_eq_zero_of_scale_ne_neg_one hΔ1 fun c hc z ↦
      integrandTypeIV_scale a k hd ha hk n hc z

/-- K3 complete intersection $P(1, 1, 1, 1, 1, 1 \mid 2, 2, 2)$ weights $a = (1, 1, 1, 1, 1, 1)$ and
degrees $k = (2, 2, 2)$ used in the Erratum 5 counterexample (`N - m - 1 = 2`). -/
def weightsK3_222 : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 1]

theorem weightsK3_222_def : weightsK3_222 = ![1, 1, 1, 1, 1, 1] := rfl

/-- Degrees $(2, 2, 2)$ of the K3 complete intersection $(2, 2, 2)_6$. -/
def degreesK3_222 : Fin 3 → ℕ := ![2, 2, 2]

theorem degreesK3_222_def : degreesK3_222 = ![2, 2, 2] := rfl

/-- On $P(1, 1, 1, 1, 1, 1 \mid 2, 2, 2)$ at $d = 1$ with zero insertions (`n = 0`),
`topChernPoly` ($3 z^2$) yields `resTypeI = 8` canceling `resTypeIV = -8` so
`ellipticVirtualConst = 0`, whereas `topChernPolyPrinted` ($3 z$) yields `resTypeIPrinted = 0`,
leaving $-8 \ne 0$. -/
theorem erratum5_counterexample_K3_222_6 :
    IsAdmissibleAmbient weightsK3_222 degreesK3_222 ∧
      IsCalabiYauWCI weightsK3_222 degreesK3_222 ∧
      SatisfiesGWSelectionRule weightsK3_222 degreesK3_222 1 1 0 ∧
      resTypeI weightsK3_222 degreesK3_222 1 0 (Nat.Partition.indiscrete 1) = 8 ∧
      resTypeIV weightsK3_222 degreesK3_222 1 0 = -8 ∧
      ellipticVirtualConst weightsK3_222 degreesK3_222 1 0 = 0 ∧
      resTypeIPrinted weightsK3_222 degreesK3_222 1 0 (Nat.Partition.indiscrete 1) = 0 ∧
      (resTypeIPrinted weightsK3_222 degreesK3_222 1 0 (Nat.Partition.indiscrete 1)) +
        resTypeII weightsK3_222 degreesK3_222 1 0 +
        resTypeIV weightsK3_222 degreesK3_222 1 0 ≠ 0 := by
  have hadm : IsAdmissibleAmbient weightsK3_222 degreesK3_222 :=
    ⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide, ⟨by decide, rfl, by decide⟩,
      fun l ↦ by fin_cases l <;> decide, fun l i ↦ by fin_cases l <;> fin_cases i <;> decide⟩
  have hcy : IsCalabiYauWCI weightsK3_222 degreesK3_222 := by decide
  have hsel : SatisfiesGWSelectionRule weightsK3_222 degreesK3_222 1 1 0 := by
    rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_def]
    simp [weightsK3_222, degreesK3_222, Fin.sum_univ_six, Fin.sum_univ_three]
  have ha : ∀ i : Fin 6, 0 < weightsK3_222 i := fun i ↦ by fin_cases i <;> decide
  have hk : ∀ l : Fin 3, 0 < degreesK3_222 l := fun l ↦ by fin_cases l <;> decide
  have hIV : resTypeIV weightsK3_222 degreesK3_222 1 0 = -8 := by
    rw [resTypeIV_eq _ _ le_rfl ha hk 0, ite_eq_left hsel]
    have hR : symmetricFactorR weightsK3_222 degreesK3_222 1 = -3 := by
      rw [symmetricFactorR_def]
      simp [weightsK3_222, degreesK3_222, Fin.prod_univ_six, Fin.sum_univ_six, Fin.sum_univ_three]
      norm_num
    rw [hR]
    simp [weightsK3_222, degreesK3_222, Fin.prod_univ_six, Fin.prod_univ_three]
    norm_num
  have hc2 : chernCoeff weightsK3_222 degreesK3_222 2 = 3 := by
    rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
    simp [weightsK3_222, degreesK3_222, Fin.sum_univ_six, Fin.sum_univ_three]
    norm_num
  have hpart : partitionParts (Nat.Partition.indiscrete 1) = [1] := by
    rw [partitionParts_def]
    simp
  have hsym : partitionSym (Nat.Partition.indiscrete 1) = 1 :=
    partitionSym_indiscrete le_rfl
  have hlen : partitionLen (Nat.Partition.indiscrete 1) = 1 := by
    rw [partitionLen_def]
    simp
  have hQ : ∀ x y : ℂ, polyQ weightsK3_222 x y = 1 := fun x y ↦ by
    simp [polyQ, weightsK3_222, Fin.prod_univ_six]
  have hE : ∀ x y : ℂ,
      (∏ l : Fin 3, polyE (degreesK3_222 l) x y) = 64 * x ^ 3 * y ^ 3 * (x + y) ^ 3 := by
    intro x y
    have h2 : polyE 2 x y = 4 * x * y * (x + y) := by
      simp [polyE, Finset.prod_range_succ]; ring
    simp [Fin.prod_univ_three, degreesK3_222, h2]
    ring
  have hchain_core : ∀ z₀ z₁ : ℂ, z₁ ≠ 0 → z₀ ≠ z₁ →
      armChainFactor weightsK3_222 degreesK3_222 [1] z₀
        (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil) =
        64 * z₀ ^ 3 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀)) := by
    intro z₀ z₁ hz₁ hne
    unfold armChainFactor
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, List.get_eq_getElem, one_div, Finset.prod_inv_distrib,
      Finset.prod_singleton, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
      armVarsCons_zero, Finset.prod_const, Finset.card_singleton, pow_one, Fin.val_eq_zero,
      Order.lt_one_iff, ↓reduceDIte, Finset.prod_div_distrib, Fin.zero_eta, tsub_self,
      Fin.isEmpty_iff, Finset.univ_eq_empty, Finset.prod_empty, ne_eq, one_ne_zero,
      not_false_eq_true, div_self, mul_one, hQ, hE]
    have hsub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hz₁, hsub]
  have hI_integrand : ∀ (z₀ z₁ : ℂ), z₀ ≠ 0 → z₁ ≠ 0 → z₀ ≠ z₁ →
      integrandTypeI weightsK3_222 degreesK3_222 1 0 (Nat.Partition.indiscrete 1) z₀
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil)) =
        8 * (z₀ + z₁) ^ 3 / (z₀ * z₁ ^ 3 * (z₁ - z₀)) := by
    intro z₀ z₁ hz₀ hz₁ hne
    unfold integrandTypeI
    have hpow : (∏ i : Fin 6, (weightsK3_222 i : ℂ)) = 1 := by
      simp [weightsK3_222, Fin.prod_univ_six]
    have htop : topChernPoly weightsK3_222 degreesK3_222 z₀ = 3 * z₀ ^ 2 := by
      rw [topChernPoly_def, hc2]; norm_num
    have hden0 : (∏ l : Fin 3,
        ((degreesK3_222 l : ℂ) * z₀) ^ (partitionLen (Nat.Partition.indiscrete 1) - 1)) = 1 := by
      rw [hlen]; simp
    have hchain : armChainFactor weightsK3_222 degreesK3_222
        (partitionParts (Nat.Partition.indiscrete 1)) z₀
        (cast (congrArg ArmVars hpart.symm)
          (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil)) =
        64 * z₀ ^ 3 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀)) := by
      have hgen : ∀ (l : List ℕ) (hl : l = [1]),
          armChainFactor weightsK3_222 degreesK3_222 l z₀
            (cast (congrArg ArmVars hl.symm)
              (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil)) =
            armChainFactor weightsK3_222 degreesK3_222 [1] z₀
              (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil) := by
        intro l hl; subst hl; rfl
      rw [hgen _ hpart, hchain_core z₀ z₁ hz₁ hne]
    rw [hsym, hpow, htop, hden0, hchain]
    have hprod0 : (∏ p : Fin (6 - 3), (armEdgePolyWSum p.val z₀
        (cast (congrArg ArmVars hpart.symm)
          (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) ^
        ((0 : Fin (6 - 3) → ℕ) p)) = 1 := by
      simp
    rw [hprod0, mul_one]
    have hsub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hz₀, hz₁, hsub]
    ring
  have hI_printed : ∀ (z₀ z₁ : ℂ), z₀ ≠ 0 → z₁ ≠ 0 → z₀ ≠ z₁ →
      integrandTypeIPrinted weightsK3_222 degreesK3_222 1 0 (Nat.Partition.indiscrete 1) z₀
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil)) =
        8 * (z₀ + z₁) ^ 3 / (z₀ ^ 2 * z₁ ^ 3 * (z₁ - z₀)) := by
    intro z₀ z₁ hz₀ hz₁ hne
    unfold integrandTypeIPrinted
    have hpow : (∏ i : Fin 6, (weightsK3_222 i : ℂ)) = 1 := by
      simp [weightsK3_222, Fin.prod_univ_six]
    have htop : topChernPolyPrinted weightsK3_222 degreesK3_222 z₀ = 3 * z₀ := by
      rw [topChernPolyPrinted_def, hc2]; norm_num
    have hden0 : (∏ l : Fin 3,
        ((degreesK3_222 l : ℂ) * z₀) ^ (partitionLen (Nat.Partition.indiscrete 1) - 1)) = 1 := by
      rw [hlen]; simp
    have hchain : armChainFactor weightsK3_222 degreesK3_222
        (partitionParts (Nat.Partition.indiscrete 1)) z₀
        (cast (congrArg ArmVars hpart.symm)
          (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil)) =
        64 * z₀ ^ 3 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀)) := by
      have hgen : ∀ (l : List ℕ) (hl : l = [1]),
          armChainFactor weightsK3_222 degreesK3_222 l z₀
            (cast (congrArg ArmVars hl.symm)
              (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil)) =
            armChainFactor weightsK3_222 degreesK3_222 [1] z₀
              (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil) := by
        intro l hl; subst hl; rfl
      rw [hgen _ hpart, hchain_core z₀ z₁ hz₁ hne]
    rw [hsym, hpow, htop, hden0, hchain]
    have hprod0 : (∏ p : Fin (6 - 3), (armEdgePolyWSum p.val z₀
        (cast (congrArg ArmVars hpart.symm)
          (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) ^
        ((0 : Fin (6 - 3) → ℕ) p)) = 1 := by
      simp
    rw [hprod0, mul_one]
    have hsub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hz₀, hz₁, hsub]
    ring
  have seqArms_congr_single :
      ∀ (F : ArmVars (partitionParts (Nat.Partition.indiscrete 1)) → ℂ),
        seqArmsResidue (partitionParts (Nat.Partition.indiscrete 1)) F =
          TauCeti.Contour.residue (fun z₁ : ℂ ↦
            F (cast (congrArg ArmVars hpart.symm)
              (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) 0 := by
    intro F
    have hgen : ∀ (l : List ℕ) (hl : l = [1]) (G : ArmVars l → ℂ),
        seqArmsResidue l G =
          TauCeti.Contour.residue (fun z₁ : ℂ ↦
            G (cast (congrArg ArmVars hl.symm)
              (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) 0 := by
      intro l hl G; subst hl
      rw [seqArmsResidue_cons, seqArmsResidue_nil]
      simp [seqChainResidue_one]
    exact hgen _ hpart F
  have hI : resTypeI weightsK3_222 degreesK3_222 1 0 (Nat.Partition.indiscrete 1) = 8 := by
    unfold resTypeI
    rw [seqArms_congr_single]
    have hinner : (fun z₁ : ℂ ↦ TauCeti.Contour.residue
        (fun z₀ ↦ integrandTypeI weightsK3_222 degreesK3_222 1 0 (Nat.Partition.indiscrete 1) z₀
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) 0) =ᶠ[𝓝[≠] 0]
        fun z₁ ↦ 8 * (z₁ - 0)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
      have hz₁' : z₁ ≠ 0 := hz₁
      have hfun : (fun z₀ : ℂ ↦ integrandTypeI weightsK3_222 degreesK3_222 1 0
          (Nat.Partition.indiscrete 1) z₀
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) =ᶠ[𝓝[≠] 0]
          fun z₀ ↦ (8 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀))) / (z₀ - 0) ^ (0 + 1) := by
        have hne : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ), z₀ ≠ z₁ :=
          eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hz₁'.symm)
        filter_upwards [self_mem_nhdsWithin, hne] with z₀ hz₀ hne₀
        rw [hI_integrand z₀ z₁ hz₀ hz₁' hne₀, sub_zero, zero_add, pow_one]
        have hsub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hne₀.symm
        field_simp [hz₀, hz₁', hsub]
      have hana : AnalyticAt ℂ
          (fun z₀ ↦ 8 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀))) 0 := by
        refine (analyticAt_const.mul (by fun_prop)).div (by fun_prop) ?_
        simp [hz₁']
      rw [TauCeti.Contour.residue_congr_nhdsNE hfun,
        TauCeti.Contour.residue_div_sub_pow_of_analyticAt (k := 0) hana]
      simp only [zero_add, Nat.factorial_zero, Nat.cast_one, div_one,
        iteratedDeriv_zero, sub_zero]
      field_simp [hz₁']
    rw [TauCeti.Contour.residue_congr_nhdsNE hinner, TauCeti.Contour.residue_const_mul_sub_inv]
  have hI_printed_eq :
      resTypeIPrinted weightsK3_222 degreesK3_222 1 0 (Nat.Partition.indiscrete 1) = 0 := by
    unfold resTypeIPrinted
    rw [seqArms_congr_single]
    have hinner : (fun z₁ : ℂ ↦ TauCeti.Contour.residue
        (fun z₀ ↦ integrandTypeIPrinted weightsK3_222 degreesK3_222 1 0
          (Nat.Partition.indiscrete 1) z₀
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) 0) =ᶠ[𝓝[≠] 0]
        fun z₁ ↦ 32 / (z₁ - 0) ^ (1 + 1) := by
      filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
      have hz₁' : z₁ ≠ 0 := hz₁
      have hfun : (fun z₀ : ℂ ↦ integrandTypeIPrinted weightsK3_222 degreesK3_222 1 0
          (Nat.Partition.indiscrete 1) z₀
          (cast (congrArg ArmVars hpart.symm)
            (armVarsCons (fun _ : Fin 1 ↦ z₁) armVarsNil))) =ᶠ[𝓝[≠] 0]
          fun z₀ ↦ (8 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀))) / (z₀ - 0) ^ (1 + 1) := by
        have hne : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ), z₀ ≠ z₁ :=
          eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hz₁'.symm)
        filter_upwards [self_mem_nhdsWithin, hne] with z₀ hz₀ hne₀
        rw [hI_printed z₀ z₁ hz₀ hz₁' hne₀, sub_zero]
        have hsub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hne₀.symm
        field_simp [hz₀, hz₁', hsub]
      have hana : AnalyticAt ℂ
          (fun z₀ ↦ 8 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀))) 0 := by
        refine (analyticAt_const.mul (by fun_prop)).div (by fun_prop) ?_
        simp [hz₁']
      rw [TauCeti.Contour.residue_congr_nhdsNE hfun,
        TauCeti.Contour.residue_div_sub_pow_of_analyticAt (k := 1) hana]
      have hderiv : deriv (fun z₀ : ℂ ↦ 8 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀))) 0 =
          32 / z₁ ^ 2 := by
        have h1 : HasDerivAt (fun z₀ : ℂ ↦ 8 * (z₀ + z₁) ^ 3)
            (8 * (3 * (0 + z₁) ^ 2 * 1)) 0 :=
          (((hasDerivAt_id' (0 : ℂ)).add_const z₁).pow 3).const_mul 8
        have h2 : HasDerivAt (fun z₀ : ℂ ↦ z₁ ^ 3 * (z₁ - z₀))
            (z₁ ^ 3 * (0 - 1)) 0 :=
          ((hasDerivAt_const (0 : ℂ) z₁).sub (hasDerivAt_id' 0)).const_mul (z₁ ^ 3)
        have hden : z₁ ^ 3 * (z₁ - 0) ≠ 0 := by simp [hz₁']
        have hq : HasDerivAt (fun z₀ : ℂ ↦ 8 * (z₀ + z₁) ^ 3 / (z₁ ^ 3 * (z₁ - z₀)))
            (((8 * (3 * (0 + z₁) ^ 2 * 1)) * (z₁ ^ 3 * (z₁ - 0)) -
              (8 * (0 + z₁) ^ 3) * (z₁ ^ 3 * (0 - 1))) / (z₁ ^ 3 * (z₁ - 0)) ^ 2) 0 :=
          h1.div h2 hden
        rw [hq.deriv]
        field_simp [hz₁']
        ring
      rw [iteratedDeriv_one, hderiv]
      simp only [Nat.factorial_one, Nat.cast_one, div_one, sub_zero]
    rw [TauCeti.Contour.residue_congr_nhdsNE hinner, TauCeti.Contour.residue_const_div_sub_pow]
    simp
  have hII : resTypeII weightsK3_222 degreesK3_222 1 0 = 0 := rfl
  have hpart1 :
      (∑ σ : Nat.Partition 1, resTypeI weightsK3_222 degreesK3_222 1 0 σ) = 8 := by
    have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {Nat.Partition.indiscrete 1} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim σ (Nat.Partition.indiscrete 1)
    rw [huniv, Finset.sum_singleton, hI]
  have hell : ellipticVirtualConst weightsK3_222 degreesK3_222 1 0 = 0 := by
    rw [ellipticVirtualConst_of_pos _ _ le_rfl, hpart1, hII, hIV]
    simp
  refine ⟨hadm, hcy, hsel, hI, hIV, hell, hI_printed_eq, ?_⟩
  rw [hI_printed_eq, hII, hIV]
  norm_num

end TypeIVAndErratum5

end

end Papers.arxiv_2504_14273

end
