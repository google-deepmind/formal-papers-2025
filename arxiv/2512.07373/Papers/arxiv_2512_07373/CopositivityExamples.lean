module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.CopositivityCriterion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Exposed

/-!
# Copositivity Examples and Computational Limitations

Formalization of Examples 2.12, 2.13, and 4.1 from Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`,
`main.tex`, updated 2026-07-07), proved completely under standard
Lean axioms:

- **Theorem 2.9 face-set equivalence** (`main.tex:680-686, 696-705`): `minCarrierFaces`,
  `minCarrierCritParamSet`, `minCarrierCritParamSet_eq_critParamSet`, and
  `critParamSet_eq_allFacesCritParamSet`.
- **Circuit number and full-dimensional circuit copositivity** (Example 2.12, Eq. (2.22),
  `main.tex:791-815`): `isCopositive_singleton_circuit`, `circuitNumber`, `circuitNumber_pos`,
  `normCircuit_viro_crit_iff`, `example_circuit_number_literal_x_erratum`, and
  `isCopositive_fullDim_circuit_iff_le_circuitNumber`.
- **Elimination on the square with barycenter** (Example 2.13, `main.tex:818-853`):
  `squarePosSupport`, `squareNegSupport`, `squareSignomial`, `squareLaurent`,
  `squareElimPoly`, `squareRootSqPlus`, `squareRootSqMinus`, `squareTPlus`, `squareTMinus`,
  critical-parameter elimination, explicit SOS certificate, and exact copositivity bounds.
- **Computational limitations on non-isolated singular zeros** (`main.tex:2000-2007`): formalized
  separately in `Papers.arxiv_2512_07373.LimitationExample`.

## Formalization notes

- In Example 2.12 (`main.tex:808`), the printed formula
  $x_i = c_1 \lambda^b_{a_{i+1}} / \lambda^b_{a_1}$ omits $c_{i+1}$ in the denominator; the
  actual solution is $x_i = c_0 \lambda^b_{a_{i+1}} / (c_{i+1} \lambda^b_{a_0})$
  (`example_circuit_number_literal_x_erratum`, `normCircuit_viro_crit_iff`).
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Example 2.12: The circuit number -/

section CircuitNumber

/-- A singleton positive circuit signomial ($\#\mathcal{A}_+ = 1$, $\mathcal{A}_- = \varnothing$)
is copositive under standard Lean axioms. -/
theorem isCopositive_singleton_circuit {n : ℕ} {f : RealSignomial n} {a : Fin n → ℝ}
    (hf : HasSignedSupport f {a} ∅) : IsCopositive f :=
  isCopositive_of_negSupport_empty ((hasSignedSupport_def f {a} ∅ ▸ hf).2)

/-- The **circuit number**
$\Theta(a, b, c) := \prod_{i : \mathrm{Fin}\,(n+1)} (c_i / \lambda^b_{a_i})^{\lambda^b_{a_i}}$
associated with simplex vertices $a$, interior point $b$, and positive coefficients $c$. -/
noncomputable def circuitNumber {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ))
    (b : Fin n → ℝ) (c : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i : Fin (n + 1), (c i / barycentricCoords a b i) ^ (barycentricCoords a b i)

theorem circuitNumber_def {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ))
    (b : Fin n → ℝ) (c : Fin (n + 1) → ℝ) : circuitNumber a b c =
      ∏ i : Fin (n + 1), (c i / barycentricCoords a b i) ^ (barycentricCoords a b i) := by rfl

/-- Positivity of `circuitNumber a b c` when `a` is affinely independent, `b` lies in the
interior of the simplex `conv(range a)`, and `c` is strictly positive, proved under standard Lean
axioms. -/
theorem circuitNumber_pos {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) {b : Fin n → ℝ}
    (hb : b ∈ interior (convexHull ℝ (Set.range a)))
    {c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 < c i) : 0 < circuitNumber a b c :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (div_pos (hc i)
    ((mem_interior_convexHull_range_iff_barycentricCoords_pos ha).mp hb i)) _

/-- Normalized circuit Viro critical system characterization: for $c_i > 0$, $d > 0$,
$\lambda_i > 0$ with $\sum_i \lambda_i = 1$, and $\gamma_j = \lambda_{j+1}$, a pair
$(t, x) \in \mathbb{R}_{>0} \times \mathbb{R}^n_{>0}$ solves the normalized critical system iff
$x_j = \frac{c_0 \lambda_{j+1}}{c_{j+1} \lambda_0}$ for all $j$ and
$t = \frac{1}{d} \prod_i (c_i / \lambda_i)^{\lambda_i}$, proved under standard Lean axioms. -/
theorem normCircuit_viro_crit_iff {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 < c i)
    {d : ℝ} (hd : 0 < d) {lam : Fin (n + 1) → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_sum : ∑ i : Fin (n + 1), lam i = 1) {t : ℝ} (_ht : 0 < t)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    let gamma : Fin n → ℝ := fun j ↦ lam j.succ
    (c 0 + (∑ j : Fin n, c j.succ * x j) - d * t * Signomial.monomialRpow gamma x = 0 ∧
      ∀ j : Fin n,
        c j.succ * x j - lam j.succ * d * t * Signomial.monomialRpow gamma x = 0) ↔
    (∀ j : Fin n, x j = c 0 * lam j.succ / (c j.succ * lam 0)) ∧
      t = (1 / d) * ∏ i : Fin (n + 1), (c i / lam i) ^ (lam i) := by
  intro gamma; have hlam0 := (hlam_pos 0).ne'
  have hsum_split : lam 0 + ∑ j : Fin n, lam j.succ = 1 := by
    simpa [Fin.sum_univ_succ] using hlam_sum
  have hmon (hxj : ∀ j : Fin n, x j = c 0 * lam j.succ / (c j.succ * lam 0)) :
      d * t * Signomial.monomialRpow gamma x = c 0 / lam 0 ↔
        t = (1 / d) * ∏ i : Fin (n + 1), (c i / lam i) ^ (lam i) := by
    have hc0 : 0 < c 0 / lam 0 := div_pos (hc 0) (hlam_pos 0)
    have hterm (j : Fin n) : (x j) ^ (gamma j) =
        (c 0 / lam 0) ^ (lam j.succ) * (lam j.succ / c j.succ) ^ (lam j.succ) := by
      rw [hxj j, show c 0 * lam j.succ / (c j.succ * lam 0) =
        (c 0 / lam 0) * (lam j.succ / c j.succ) by ring]
      exact Real.mul_rpow hc0.le (div_pos (hlam_pos j.succ) (hc j.succ)).le
    have hpow : Signomial.monomialRpow gamma x =
        (c 0 / lam 0) ^ (1 - lam 0) * ∏ j : Fin n, (lam j.succ / c j.succ) ^ (lam j.succ) := by
      rw [Signomial.monomialRpow_def]; simp_rw [hterm, Finset.prod_mul_distrib]; congr 1
      rw [← show ∑ j : Fin n, lam j.succ = 1 - lam 0 by linarith, ← Real.rpow_sum_of_pos hc0]
    have hpow0 : (c 0 / lam 0) / (c 0 / lam 0) ^ (1 - lam 0) = (c 0 / lam 0) ^ (lam 0) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (c 0 / lam 0)]
      rw [← Real.rpow_sub hc0]; congr 1; ring
    have hinv : (∏ j : Fin n, (lam j.succ / c j.succ) ^ (lam j.succ))⁻¹ =
        ∏ j : Fin n, (c j.succ / lam j.succ) ^ (lam j.succ) := by
      rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.inv_rpow (div_pos (hlam_pos j.succ) (hc j.succ)).le, inv_div]
    rw [← eq_div_iff (Signomial.monomialRpow_pos gamma hx).ne', hpow, div_mul_eq_div_div,
      hpow0, div_eq_mul_inv, hinv, Fin.prod_univ_succ]
    exact ⟨fun h ↦ by rw [← h]; field_simp, fun h ↦ by rw [h]; field_simp⟩
  constructor
  · rintro ⟨h0, hj⟩
    have hsum_eq : ∑ j : Fin n, c j.succ * x j =
        (∑ j : Fin n, lam j.succ) * (d * t * Signomial.monomialRpow gamma x) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by linarith [hj j]
    have hdt : d * t * Signomial.monomialRpow gamma x = c 0 / lam 0 := (eq_div_iff hlam0).mpr (by
      have h1 : lam 0 = 1 - ∑ j : Fin n, lam j.succ := by linarith
      linear_combination (d * t * Signomial.monomialRpow gamma x) * h1 - h0 + hsum_eq)
    have hxj (j : Fin n) : x j = c 0 * lam j.succ / (c j.succ * lam 0) := by
      have hj0 := hj j; have hcj := (hc j.succ).ne'
      rw [mul_assoc (lam j.succ), mul_assoc (lam j.succ), hdt] at hj0
      refine (eq_div_iff (mul_ne_zero hcj hlam0)).mpr ?_
      rw [show x j * (c j.succ * lam 0) = (c j.succ * x j) * lam 0 by ring, sub_eq_zero.mp hj0]
      field_simp
    exact ⟨hxj, (hmon hxj).mp hdt⟩
  · rintro ⟨hxj, ht_eq⟩; have hdt := (hmon hxj).mpr ht_eq
    have hcx (j : Fin n) : c j.succ * x j = lam j.succ * (c 0 / lam 0) := by
      have hcj := (hc j.succ).ne'; rw [hxj j]; field_simp
    refine ⟨?_, fun j ↦ by
      rw [mul_assoc (lam j.succ), mul_assoc (lam j.succ), hdt, hcx j, sub_self]⟩
    have hsum : ∑ j : Fin n, c j.succ * x j = (∑ j : Fin n, lam j.succ) * (c 0 / lam 0) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ hcx j
    rw [hsum, hdt]; calc c 0 + (∑ j : Fin n, lam j.succ) * (c 0 / lam 0) - c 0 / lam 0
        = (lam 0 + ∑ j : Fin n, lam j.succ - 1) * (c 0 / lam 0) := by field_simp
      _ = 0 := by rw [hsum_split, sub_self, zero_mul]

/-- **Source discrepancy witness for `main.tex:808`**: the printed formula
$x_i = c_1 \lambda^b_{a_{i+1}} / \lambda^b_{a_1}$ omits $c_{i+1}$ in the denominator. On the
$n = 1$ circuit with $a_0 = (0)$, $a_1 = (2)$, $b = (1)$, $c = (1, 4)$, and $d = 1$, we have
$\lambda^b = (1/2, 1/2)$ and $\Theta = 4$; the literal formula gives $x_0 = 1$, which fails the
critical equation $c_1 x_0 - \lambda_1 d t x_0^{\lambda_1} = 0$ at $t = \Theta / d = 4$, whereas
the repaired formula $x_0 = c_0 \lambda_1 / (c_1 \lambda_0) = 1/4$ satisfies the entire critical
system, proved under standard Lean axioms. -/
theorem example_circuit_number_literal_x_erratum :
    let a : Fin 2 → (Fin 1 → ℝ) := ![ ![0], ![2] ]; let b : Fin 1 → ℝ := ![1]
    let c : Fin 2 → ℝ := ![1, 4]; let d : ℝ := 1; let lam := barycentricCoords a b
    let t : ℝ := circuitNumber a b c / d
    let xLit : Fin 1 → ℝ := ![c 0 * lam 1 / lam 0]
    let xRep : Fin 1 → ℝ := ![c 0 * lam 1 / (c 1 * lam 0)]
    AffineIndependent ℝ a ∧ b ∈ interior (convexHull ℝ (Set.range a)) ∧
      lam = ![1 / 2, 1 / 2] ∧ circuitNumber a b c = 4 ∧ xLit = ![1] ∧ xRep = ![1 / 4] ∧
      c 1 * xLit 0 - lam 1 * d * t * Signomial.monomialRpow (fun _ : Fin 1 ↦ lam 1) xLit ≠ 0 ∧
      (c 0 + c 1 * xRep 0 - d * t * Signomial.monomialRpow (fun _ : Fin 1 ↦ lam 1) xRep = 0 ∧
        c 1 * xRep 0 -
          lam 1 * d * t * Signomial.monomialRpow (fun _ : Fin 1 ↦ lam 1) xRep = 0) := by
  intro a b c d lam t xLit xRep
  have ha : AffineIndependent ℝ a := by
    rw [affineIndependent_iff]; intro s w hs hcomb i hi
    let u : Fin 2 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hu0_eq : u 0 + u 1 = 0 := by
      have hsub : ∑ x : Fin 2, u x = ∑ x ∈ s, u x :=
        (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ by simp [u, hx]).symm
      rw [Fin.sum_univ_two] at hsub
      exact hsub.trans ((Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]).trans hs)
    have hu1_eq : u 1 * 2 = 0 := by
      have hc0 := congrFun hcomb 0
      rw [Finset.sum_apply] at hc0
      have hsub : ∑ x : Fin 2, u x * a x 0 = ∑ x ∈ s, u x * a x 0 :=
        (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ by simp [u, hx]).symm
      have hfin : ∑ x ∈ s, u x * a x 0 = ∑ x ∈ s, (w x • a x) 0 :=
        Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]
      rw [Fin.sum_univ_two] at hsub
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at hsub
      rw [hsub, hfin]; exact hc0
    have hu1 : u 1 = 0 := by linarith
    have hu0 : u 0 = 0 := by linarith
    simpa [u, hi] using (by fin_cases i <;> [exact hu0; exact hu1] : u i = 0)
  have hlam : lam = ![1 / 2, 1 / 2] := (eq_barycentricCoords_of_sum_eq_one ha
    (by rw [Fin.sum_univ_two]; norm_num)
    (by rw [Fin.sum_univ_two]; ext j; fin_cases j; simp [a, b])).symm
  have hb : b ∈ interior (convexHull ℝ (Set.range a)) :=
    (mem_interior_convexHull_range_iff_barycentricCoords_pos ha).mpr fun i ↦ by
      change 0 < lam i; rw [hlam]; fin_cases i <;> norm_num
  have hcirc : circuitNumber a b c = 4 := by
    rw [circuitNumber_def, Fin.prod_univ_two]
    change (c 0 / lam 0) ^ (lam 0) * (c 1 / lam 1) ^ (lam 1) = 4
    rw [hlam]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, c]; norm_num
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hxLit : xLit = ![1] := by ext i; fin_cases i; simp [xLit, hlam, c]
  have hxRep : xRep = ![1 / 4] := by ext i; fin_cases i; simp [xRep, hlam, c]; norm_num
  have hmonLit : Signomial.monomialRpow (fun _ : Fin 1 ↦ lam 1) xLit = 1 := by
    rw [Signomial.monomialRpow_def, Fin.prod_univ_one, hxLit]; simp
  have hmonRep : Signomial.monomialRpow (fun _ : Fin 1 ↦ lam 1) xRep = 1 / 2 := by
    rw [Signomial.monomialRpow_def, Fin.prod_univ_one, hxRep, hlam]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨ha, hb, hlam, hcirc, hxLit, hxRep, ?_, ?_, ?_⟩
  · dsimp [t]; rw [hmonLit, hxLit, hlam, hcirc]
    simp only [c, d, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · dsimp [t]; rw [hmonRep, hxRep, hcirc]
    simp only [c, d, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · dsimp [t]; rw [hmonRep, hxRep, hlam, hcirc]
    simp only [c, d, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma transformSignomial_single {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (a : Fin n → ℝ) (r : ℝ) :
    transformSignomial ψ (Finsupp.single a r) = Finsupp.single (ψ a) r := by
  ext y; simp [transformSignomial_apply, Finsupp.single_apply, ψ.eq_symm_apply, eq_comm]

/-- **General full-dimensional circuit copositivity characterization**: for affinely independent
vertices $a_0, \dots, a_n \in \mathbb{R}^n$, an interior point $b \in \mathrm{int}(\mathrm{conv}
\{a_0, \dots, a_n\})$, $c_i > 0$, and $d > 0$, the circuit signomial
$\sum_{i=0}^n c_i x^{a_i} - d x^b$ is copositive iff $d \le \Theta(a, b, c)$, proved under
standard Lean axioms. -/
theorem isCopositive_fullDim_circuit_iff_le_circuitNumber {n : ℕ}
    {a : Fin (n + 1) → (Fin n → ℝ)} (ha : AffineIndependent ℝ a)
    {b : Fin n → ℝ} (hb : b ∈ interior (convexHull ℝ (Set.range a)))
    {c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 < c i) {d : ℝ} (hd : 0 < d) :
    IsCopositive ((∑ i : Fin (n + 1), Finsupp.single (a i) (c i)) - Finsupp.single b d) ↔
      d ≤ circuitNumber a b c := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hlam0 : barycentricCoords a b 0 = 1 := by
      have h1 := sum_barycentricCoords ha b; rwa [Fin.sum_univ_one] at h1
    have hcirc : circuitNumber a b c = c 0 := by
      rw [circuitNumber_def, Fin.prod_univ_one, hlam0, div_one, Real.rpow_one]
    have hev (x : Fin 0 → ℝ) : evalSignomial
        ((∑ i : Fin 1, Finsupp.single (a i) (c i)) - Finsupp.single b d) x = c 0 - d := by
      simp [evalSignomial_sub, Signomial.monomialRpow_def]
    rw [hcirc, isCopositive_iff]
    exact ⟨fun h ↦ by linarith [h 1 (Signomial.one_mem_posOrthant 0), hev 1],
      fun hle x _ ↦ by linarith [hev x]⟩
  · let ψ := simplexNormalizeEquiv a ha
    let f : RealSignomial n := (∑ i : Fin (n + 1), Finsupp.single (a i) (c i)) - Finsupp.single b d
    change IsCopositive f ↔ d ≤ circuitNumber a b c; rw [isCopositive_transformSignomial_iff ψ]
    let e : Fin (n + 1) → (Fin n → ℝ) := fun i ↦ ψ (a i)
    let lam := barycentricCoords a b; let γ : Fin n → ℝ := ψ b
    have hlam_pos := (mem_interior_convexHull_range_iff_barycentricCoords_pos ha).mp hb
    have hlam_sum := sum_barycentricCoords ha b
    have he_aff : AffineIndependent ℝ e :=
      (AffineMap.affineIndependent_iff ψ.toAffineMap ψ.injective).mpr ha
    have he_inj : Function.Injective e := ψ.injective.comp ha.injective
    have he0 : e 0 = 0 := simplexNormalizeEquiv_zero a ha
    have he_succ : ∀ j : Fin n, e j.succ = Pi.single j 1 := simplexNormalizeEquiv_succ a ha
    have hγ_eq : γ = fun j ↦ lam j.succ := simplexNormalizeEquiv_apply_eq_barycentric a ha b
    have hγ_not_range : γ ∉ Set.range e := by
      rintro ⟨i₀, hi₀⟩
      have hself : barycentricCoords a b = Pi.single i₀ 1 := by
        rw [ψ.injective hi₀.symm]; exact barycentricCoords_self ha i₀
      let j₀ : Fin (n + 1) := if i₀ = 0 then ⟨1, by omega⟩ else 0
      have hij : j₀ ≠ i₀ := by by_cases h0 : i₀ = 0 <;> simp [j₀, h0, Fin.ext_iff, Ne.symm]
      exact (hlam_pos j₀).ne' (by rw [hself, Pi.single_eq_of_ne hij])
    have hγ_ne (i : Fin (n + 1)) : γ ≠ e i := fun h ↦ hγ_not_range ⟨i, h.symm⟩
    let Apos : Finset (Fin n → ℝ) := Finset.univ.image e; let Aneg : Finset (Fin n → ℝ) := {γ}
    have hdisj : Disjoint Apos Aneg := Finset.disjoint_singleton_right.mpr fun hm ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact hγ_not_range ⟨i, hi⟩
    let g : RealSignomial n := transformSignomial ψ f
    have hg_eq : g = (∑ i : Fin (n + 1), Finsupp.single (e i) (c i)) - Finsupp.single γ d := by
      dsimp [g, f]; rw [sub_eq_add_neg, transformSignomial_add, transformSignomial_finset_sum,
        ← Finsupp.single_neg, transformSignomial_single, sub_eq_add_neg, ← Finsupp.single_neg]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ transformSignomial_single ψ (a i) (c i)
    have hfn_e (r : ℝ) (i : Fin (n + 1)) :
        ((∑ k : Fin (n + 1), Finsupp.single (e k) (c k)) - Finsupp.single γ r) (e i) = c i := by
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single i
        (fun k _ hk ↦ Finsupp.single_eq_of_ne (he_inj.ne hk.symm))
        (fun h ↦ absurd (Finset.mem_univ i) h), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (hγ_ne i).symm, sub_zero]
    have hfn_γ (r : ℝ) :
        ((∑ k : Fin (n + 1), Finsupp.single (e k) (c k)) - Finsupp.single γ r) γ = -r := by
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply,
        Finset.sum_eq_zero (fun k _ ↦ Finsupp.single_eq_of_ne (hγ_ne k)),
        Finsupp.single_eq_same, zero_sub]
    have hg_supp : HasSignedSupport g Apos Aneg := by
      rw [hasSignedSupport_iff]; refine ⟨hdisj, fun u hu ↦ ?_, fun v hv ↦ ?_, fun z hz₁ hz₂ ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; rw [hg_eq, hfn_e]; exact hc i
      · rw [Finset.mem_singleton.mp hv, hg_eq, hfn_γ]; exact neg_neg_of_pos hd
      · rw [hg_eq, Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply,
          Finset.sum_eq_zero (fun k _ ↦ Finsupp.single_eq_of_ne fun h ↦
            hz₁ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩)),
          Finsupp.single_eq_of_ne fun h ↦ hz₂ (Finset.mem_singleton.mpr h), sub_zero]
    let cVec := nonsignedCoeff Apos Aneg g
    have hcVec_e (i : Fin (n + 1)) :
        cVec ⟨e i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ =
          c i := by dsimp [cVec]; rw [nonsignedCoeff_apply, hg_eq, hfn_e, abs_of_pos (hc i)]
    have hcVec_γ : cVec ⟨γ, Finset.mem_union_right _ (Finset.mem_singleton_self γ)⟩ = d := by
      dsimp [cVec]; rw [nonsignedCoeff_apply, hg_eq, hfn_γ, abs_neg, abs_of_pos hd]
    have hcVec : cVec ∈ posCoeffOrthant ↑(Apos ∪ Aneg) := by
      rw [mem_posCoeffOrthant_iff]; rintro ⟨u, hu⟩; rcases Finset.mem_union.mp hu with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; rw [hcVec_e i]; exact hc i
      · have h' := Finset.mem_singleton.mp h; subst h'; rw [hcVec_γ]; exact hd
    have hlam_e : barycentricCoords e γ = lam := (eq_barycentricCoords_of_sum_eq_one he_aff
      hlam_sum (by calc ∑ i : Fin (n + 1), lam i • e i
        = (Finset.univ.affineCombination ℝ e) lam :=
            (Finset.affineCombination_eq_linear_combination Finset.univ e lam hlam_sum).symm
        _ = ψ.toAffineMap ((Finset.univ.affineCombination ℝ a) lam) :=
            (Finset.map_affineCombination Finset.univ a lam hlam_sum ψ.toAffineMap).symm
        _ = γ := by rw [Finset.affineCombination_eq_linear_combination _ a lam hlam_sum]
                    exact congrArg ψ (sum_barycentricCoords_smul ha b))).symm
    have hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos) := by
      intro z hz; rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz; subst hz
      refine interior_subset_intrinsicInterior ?_
      rw [supportHull_def, show (Apos : Set (Fin n → ℝ)) = Set.range e by ext y; simp [Apos],
        mem_interior_convexHull_range_iff_barycentricCoords_pos he_aff, hlam_e]; exact hlam_pos
    obtain ⟨⟨t_star, ht_mem, _, hisLeast, _⟩, hiff⟩ := cor_copositivity_interior_signomial hdisj
      (Finset.singleton_nonempty γ) hrelint hcVec (isLiftingHeight_unitNegHeight Apos Aneg)
    have ht_star_eq : t_star = (1 / d) * circuitNumber a b c := by
      rw [interiorCritParamSet_def] at ht_mem; obtain ⟨ht_pos', x, hx, hcrit⟩ := ht_mem
      rw [critSystem_eq_zero_iff hx, mem_posSingSet_iff] at hcrit
      obtain ⟨_, heval0, hgrad0⟩ := hcrit
      have hviro_eq : viroSignomial Apos Aneg cVec (unitNegHeight Apos Aneg) t_star =
          (∑ i : Fin (n + 1), Finsupp.single (e i) (c i)) - Finsupp.single γ (d * t_star) := by
        ext u; by_cases hu : u ∈ Apos ∪ Aneg
        · rcases Finset.mem_union.mp hu with hup | hun
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hup
            rw [viroSignomial_def, signomialOfNonsigned_apply_of_mem_left _ hup, viroCoeff_apply,
              unitNegHeight_of_notMem (Finset.disjoint_left.mp hdisj hup), Real.rpow_zero,
              mul_one, hcVec_e i, hfn_e]
          · have huγ := Finset.mem_singleton.mp hun; subst huγ
            rw [viroSignomial_def, signomialOfNonsigned_apply_of_mem_right hdisj _ hun,
              viroCoeff_apply, unitNegHeight_of_mem hun, Real.rpow_one, hcVec_γ, hfn_γ]
        · rw [viroSignomial_def, signomialOfNonsigned_apply_of_notMem _ hu, Finsupp.coe_sub,
            Pi.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero (fun k _ ↦
              Finsupp.single_eq_of_ne fun heq ↦ hu (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq.symm⟩))),
            Finsupp.single_eq_of_ne fun heq ↦ hu (Finset.mem_union_right _
              (Finset.mem_singleton.mpr heq)), sub_zero]
      have hviro_eval : evalSignomial (viroSignomial Apos Aneg cVec
          (unitNegHeight Apos Aneg) t_star) x =
            c 0 + (∑ j : Fin n, c j.succ * x j) - d * t_star * Signomial.monomialRpow γ x := by
        rw [hviro_eq, evalSignomial_sub, evalSignomial_finset_sum, Fin.sum_univ_succ]
        simp only [evalSignomial_single, he0, Signomial.monomialRpow_zero_left, mul_one]; congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [he_succ j, Signomial.monomialRpow_def, Finset.prod_eq_single j (fun k _ hk ↦ by
          simp [Pi.single_eq_of_ne hk]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
      have hviro_grad (j : Fin n) : toricGrad (viroSignomial Apos Aneg cVec
          (unitNegHeight Apos Aneg) t_star) x j =
            c j.succ * x j - lam j.succ * d * t_star * Signomial.monomialRpow γ x := by
        rw [hviro_eq, sub_eq_add_neg, ← Finsupp.single_neg, toricGrad_add, toricGrad_finset_sum,
          Fin.sum_univ_succ]
        simp only [toricGrad_single, he0, Pi.zero_apply, mul_zero, zero_mul, zero_add]
        have hpos_j : ∑ k : Fin n, c k.succ * e k.succ j * Signomial.monomialRpow (e k.succ) x =
            c j.succ * x j := by
          rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [he_succ k, Pi.single_eq_of_ne hk.symm])
            (fun hj ↦ absurd (Finset.mem_univ j) hj), he_succ j, Pi.single_eq_same, mul_one,
            Signomial.monomialRpow_def, Finset.prod_eq_single j
            (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
        rw [hpos_j, hγ_eq]; ring
      rw [viroSignomial_def] at hviro_eval hviro_grad; rw [hviro_eval, hγ_eq] at heval0
      have hgrad0' (j : Fin n) :
          c j.succ * x j - lam j.succ * d * t_star * Signomial.monomialRpow γ x = 0 := by
        rw [← hviro_grad j]; exact hgrad0 j
      rw [hγ_eq] at hgrad0'
      rw [(normCircuit_viro_crit_iff hc hd hlam_pos hlam_sum ht_pos' hx).mp ⟨heval0, hgrad0'⟩ |>.2,
        circuitNumber_def]
    change IsCopositive g ↔ d ≤ circuitNumber a b c
    rw [← signomialOfNonsigned_nonsignedCoeff hg_supp, hiff t_star hisLeast, ht_star_eq, one_div,
      inv_mul_eq_div, one_le_div hd]

end CircuitNumber

/-! ### 2. Example 2.13: Elimination on the square with barycenter -/

section SquareElimination

/-- Positive integer exponent support $\mathcal{A}_+ = \{(0,0), (2,0), (0,2), (2,2)\}$ of the
square with barycenter example. -/
def squarePosSupport : Finset (Fin 2 → ℤ) := {![0, 0], ![2, 0], ![0, 2], ![2, 2]}
theorem squarePosSupport_def :
    squarePosSupport = {![0, 0], ![2, 0], ![0, 2], ![2, 2]} := by rfl

/-- Negative integer exponent support $\mathcal{A}_- = \{(1,1)\}$ (the square barycenter). -/
def squareNegSupport : Finset (Fin 2 → ℤ) := {![1, 1]}
theorem squareNegSupport_def : squareNegSupport = {![1, 1]} := by rfl

theorem disjoint_squareSupports : Disjoint squarePosSupport squareNegSupport := by
  rw [squareNegSupport_def, Finset.disjoint_singleton_right, squarePosSupport_def]; decide

/-- Nonsigned coefficient vector on `squarePosSupport ∪ squareNegSupport` indexed by
$c : \mathrm{Fin}\,5 \to \mathbb{R}$ ($c_0, c_1, c_2, c_3$ at $(0,0),(2,0),(0,2),(2,2)$ and
$c_4$ at $(1,1)$). -/
def squareCoeff (c : Fin 5 → ℝ) : ↑(squarePosSupport ∪ squareNegSupport) → ℝ :=
  fun a ↦ if a.1 = ![0, 0] then c 0 else if a.1 = ![2, 0] then c 1 else
    if a.1 = ![0, 2] then c 2 else if a.1 = ![2, 2] then c 3 else c 4

theorem squareCoeff_def (c : Fin 5 → ℝ) : squareCoeff c =
    fun a : ↑(squarePosSupport ∪ squareNegSupport) ↦ if a.1 = ![0, 0] then c 0 else
      if a.1 = ![2, 0] then c 1 else if a.1 = ![0, 2] then c 2 else
      if a.1 = ![2, 2] then c 3 else c 4 := by rfl

@[simp] theorem squareCoeff_apply_00 (c : Fin 5 → ℝ)
    (h : (![0, 0] : Fin 2 → ℤ) ∈ squarePosSupport ∪ squareNegSupport) :
    squareCoeff c ⟨![0, 0], h⟩ = c 0 := by simp [squareCoeff_def]
@[simp] theorem squareCoeff_apply_20 (c : Fin 5 → ℝ)
    (h : (![2, 0] : Fin 2 → ℤ) ∈ squarePosSupport ∪ squareNegSupport) :
    squareCoeff c ⟨![2, 0], h⟩ = c 1 := by simp [squareCoeff_def]
@[simp] theorem squareCoeff_apply_02 (c : Fin 5 → ℝ)
    (h : (![0, 2] : Fin 2 → ℤ) ∈ squarePosSupport ∪ squareNegSupport) :
    squareCoeff c ⟨![0, 2], h⟩ = c 2 := by simp [squareCoeff_def]
@[simp] theorem squareCoeff_apply_22 (c : Fin 5 → ℝ)
    (h : (![2, 2] : Fin 2 → ℤ) ∈ squarePosSupport ∪ squareNegSupport) :
    squareCoeff c ⟨![2, 2], h⟩ = c 3 := by simp [squareCoeff_def]
@[simp] theorem squareCoeff_apply_11 (c : Fin 5 → ℝ)
    (h : (![1, 1] : Fin 2 → ℤ) ∈ squarePosSupport ∪ squareNegSupport) :
    squareCoeff c ⟨![1, 1], h⟩ = c 4 := by simp [squareCoeff_def]

theorem squareCoeff_mem_posCoeffOrthant {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    squareCoeff c ∈ posCoeffOrthant ↑(squarePosSupport ∪ squareNegSupport) := by
  rw [mem_posCoeffOrthant_iff]; rintro ⟨a, ha⟩
  simp only [Finset.mem_union, squarePosSupport_def, squareNegSupport_def, Finset.mem_insert,
    Finset.mem_singleton] at ha
  rcases ha with (rfl | rfl | rfl | rfl) | rfl <;> simp [hc]

/-- Signomial $f(x) = c_0 + c_1 x_1^2 + c_2 x_2^2 + c_3 x_1^2 x_2^2 - c_4 x_1 x_2$. -/
noncomputable def squareSignomial (c : Fin 5 → ℝ) : RealSignomial 2 :=
  Finsupp.single ![0, 0] (c 0) + Finsupp.single ![2, 0] (c 1) +
    Finsupp.single ![0, 2] (c 2) + Finsupp.single ![2, 2] (c 3) - Finsupp.single ![1, 1] (c 4)
theorem squareSignomial_def (c : Fin 5 → ℝ) : squareSignomial c =
    Finsupp.single ![0, 0] (c 0) + Finsupp.single ![2, 0] (c 1) + Finsupp.single ![0, 2] (c 2) +
      Finsupp.single ![2, 2] (c 3) - Finsupp.single ![1, 1] (c 4) := by rfl

/-- Laurent polynomial $c_0 + c_1 x_1^2 + c_2 x_2^2 + c_3 x_1^2 x_2^2 - c_4 x_1 x_2$. -/
noncomputable def squareLaurent (c : Fin 5 → ℝ) : LaurentPoly 2 ℝ :=
  AddMonoidAlgebra.single ![0, 0] (c 0) + AddMonoidAlgebra.single ![2, 0] (c 1) +
    AddMonoidAlgebra.single ![0, 2] (c 2) + AddMonoidAlgebra.single ![2, 2] (c 3) -
    AddMonoidAlgebra.single ![1, 1] (c 4)
theorem squareLaurent_def (c : Fin 5 → ℝ) : squareLaurent c =
    AddMonoidAlgebra.single ![0, 0] (c 0) + AddMonoidAlgebra.single ![2, 0] (c 1) +
      AddMonoidAlgebra.single ![0, 2] (c 2) + AddMonoidAlgebra.single ![2, 2] (c 3) -
      AddMonoidAlgebra.single ![1, 1] (c 4) := by rfl

@[simp] theorem laurentToSignomial_squareLaurent (c : Fin 5 → ℝ) :
    laurentToSignomial (squareLaurent c) = squareSignomial c := by
  have h2 (a b : ℤ) : castExp ![a, b] = ![(a : ℝ), (b : ℝ)] := by ext i; fin_cases i <;> simp
  rw [squareLaurent_def, squareSignomial_def, map_sub, map_add, map_add, map_add]
  simp [laurentToSignomial_single, h2]

@[simp] theorem evalSignomial_squareSignomial (c : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    evalSignomial (squareSignomial c) x =
      c 0 + c 1 * x 0 ^ 2 + c 2 * x 1 ^ 2 + c 3 * x 0 ^ 2 * x 1 ^ 2 - c 4 * x 0 * x 1 := by
  rw [squareSignomial_def, evalSignomial_sub, evalSignomial_add, evalSignomial_add,
    evalSignomial_add]
  simp [evalSignomial_single, Signomial.monomialRpow_def, Fin.prod_univ_two]; ring

@[simp] theorem evalLaurent_squareLaurent (c : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    evalLaurent (squareLaurent c) x =
      c 0 + c 1 * x 0 ^ 2 + c 2 * x 1 ^ 2 + c 3 * x 0 ^ 2 * x 1 ^ 2 - c 4 * x 0 * x 1 := by
  rw [← evalSignomial_laurentToSignomial, laurentToSignomial_squareLaurent,
    evalSignomial_squareSignomial]

private lemma toricGrad_sub {n : ℕ} (f g : RealSignomial n) (x : Fin n → ℝ) (i : Fin n) :
    toricGrad (f - g) x i = toricGrad f x i - toricGrad g x i := by
  have h := toricGrad_add (f - g) g x i; rw [sub_add_cancel] at h; linarith

@[simp] theorem toricGrad_squareSignomial_zero (c : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    toricGrad (squareSignomial c) x 0 =
      2 * c 1 * x 0 ^ 2 + 2 * c 3 * x 0 ^ 2 * x 1 ^ 2 - c 4 * x 0 * x 1 := by
  rw [squareSignomial_def, toricGrad_sub, toricGrad_add, toricGrad_add, toricGrad_add]
  simp [toricGrad_single, Signomial.monomialRpow_def, Fin.prod_univ_two]; ring

@[simp] theorem toricGrad_squareSignomial_one (c : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    toricGrad (squareSignomial c) x 1 =
      2 * c 2 * x 1 ^ 2 + 2 * c 3 * x 0 ^ 2 * x 1 ^ 2 - c 4 * x 0 * x 1 := by
  rw [squareSignomial_def, toricGrad_sub, toricGrad_add, toricGrad_add, toricGrad_add]
  simp [toricGrad_single, Signomial.monomialRpow_def, Fin.prod_univ_two]; ring

@[simp] theorem laurentOfNonsigned_squareCoeff (c : Fin 5 → ℝ) :
    laurentOfNonsigned squarePosSupport squareNegSupport (squareCoeff c) = squareLaurent c := by
  rw [laurentOfNonsigned_def, squareLaurent_def, sub_eq_add_neg]
  let g : (Fin 2 → ℤ) → LaurentPoly 2 ℝ := fun a ↦ AddMonoidAlgebra.single a
    ((if a ∈ squarePosSupport then (1 : ℝ) else -1) * (if a = ![0, 0] then c 0 else
      if a = ![2, 0] then c 1 else if a = ![0, 2] then c 2 else if a = ![2, 2] then c 3 else c 4))
  change ∑ a : ↑(squarePosSupport ∪ squareNegSupport), g a.1 = _
  rw [Finset.sum_coe_sort (squarePosSupport ∪ squareNegSupport),
    Finset.sum_union disjoint_squareSupports, squarePosSupport_def, squareNegSupport_def]
  iterate 3 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, Finset.sum_singleton]
  have hm (a : Fin 2 → ℤ) : (a ∈ squarePosSupport ↔
      a ∈ ({![0, 0], ![2, 0], ![0, 2], ![2, 2]} : Finset _)) := by rw [squarePosSupport_def]
  simp only [g, hm, Finset.mem_insert, Finset.mem_singleton]
  norm_num [one_mul, neg_one_mul, AddMonoidAlgebra.single_neg]; abel

@[simp] theorem viroCoeff_squareCoeff (c : Fin 5 → ℝ) (t : ℝ) :
    viroCoeff (squareCoeff c) (unitNegHeight squarePosSupport squareNegSupport) t =
      squareCoeff ![c 0, c 1, c 2, c 3, c 4 * t] := by
  ext ⟨a, ha⟩; rw [viroCoeff_apply]
  simp only [Finset.mem_union, squarePosSupport_def, squareNegSupport_def, Finset.mem_insert,
    Finset.mem_singleton] at ha
  rcases ha with (rfl | rfl | rfl | rfl) | rfl <;> simp [squareNegSupport_def]

@[simp] theorem viroLaurent_squareCoeff (c : Fin 5 → ℝ) (t : ℝ) :
    viroLaurent squarePosSupport squareNegSupport (squareCoeff c)
        (unitNegHeight squarePosSupport squareNegSupport) t =
      squareLaurent ![c 0, c 1, c 2, c 3, c 4 * t] := by
  rw [viroLaurent_def, viroCoeff_squareCoeff, laurentOfNonsigned_squareCoeff]

theorem squareNegSupport_subset_interior_supportHull :
    (castSupport squareNegSupport : Set (Fin 2 → ℝ)) ⊆
      interior (supportHull (castSupport squarePosSupport)) := by
  have hbox : {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 2} ⊆
      supportHull (castSupport squarePosSupport) := by
    intro x ⟨hx0, hx1⟩; rw [supportHull_def]
    let S : Set (Fin 2 → ℝ) := (castSupport squarePosSupport : Set (Fin 2 → ℝ))
    have hm (v : Fin 2 → ℤ) (hv : v ∈ squarePosSupport) : castExp v ∈ convexHull ℝ S :=
      subset_convexHull ℝ S (mem_castSupport_castExp_iff.mpr hv)
    have hbot := convex_convexHull ℝ S (hm ![0, 0] (by simp [squarePosSupport_def]))
      (hm ![2, 0] (by simp [squarePosSupport_def])) (by linarith [hx0.2])
      (by linarith [hx0.1]) (by ring : 1 - x 0 / 2 + x 0 / 2 = 1)
    have htop := convex_convexHull ℝ S (hm ![0, 2] (by simp [squarePosSupport_def]))
      (hm ![2, 2] (by simp [squarePosSupport_def])) (by linarith [hx0.2])
      (by linarith [hx0.1]) (by ring : 1 - x 0 / 2 + x 0 / 2 = 1)
    have hmid := convex_convexHull ℝ S hbot htop (by linarith [hx1.2]) (by linarith [hx1.1])
      (by ring : 1 - x 1 / 2 + x 1 / 2 = 1)
    rwa [show (1 - x 1 / 2) • ((1 - x 0 / 2) • castExp (![0, 0] : Fin 2 → ℤ) +
        (x 0 / 2) • castExp (![2, 0] : Fin 2 → ℤ)) + (x 1 / 2) • ((1 - x 0 / 2) •
        castExp (![0, 2] : Fin 2 → ℤ) + (x 0 / 2) • castExp (![2, 2] : Fin 2 → ℤ)) = x by
      ext i; fin_cases i <;> simp [castExp_def] <;> ring] at hmid
  intro y hy; obtain ⟨b, hb, rfl⟩ := mem_castSupport_iff.mp hy
  rw [squareNegSupport_def, Finset.mem_singleton] at hb; subst hb
  exact interior_maximal hbox
    ((isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1)))
    (by simp [castExp_def])

/-- Elimination polynomial
$g(c, t) = c_4^4 t^4 - 8(c_0 c_4^2 c_3 + c_4^2 c_1 c_2) t^2 +
16(c_0^2 c_3^2 + c_1^2 c_2^2 - 2 c_0 c_1 c_2 c_3)$
for the square with barycenter critical system (`main.tex:830`). -/
def squareElimPoly (c : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  c 4 ^ 4 * t ^ 4 - 8 * (c 0 * c 4 ^ 2 * c 3 + c 4 ^ 2 * c 1 * c 2) * t ^ 2 +
    16 * (c 0 ^ 2 * c 3 ^ 2 + c 1 ^ 2 * c 2 ^ 2 - 2 * c 0 * c 1 * c 2 * c 3)
theorem squareElimPoly_def (c : Fin 5 → ℝ) (t : ℝ) : squareElimPoly c t =
    c 4 ^ 4 * t ^ 4 - 8 * (c 0 * c 4 ^ 2 * c 3 + c 4 ^ 2 * c 1 * c 2) * t ^ 2 +
      16 * (c 0 ^ 2 * c 3 ^ 2 + c 1 ^ 2 * c 2 ^ 2 - 2 * c 0 * c 1 * c 2 * c 3) := by rfl

/-- Larger squared root
$t_1(c) = \frac{4 c_4^2 (c_0 c_3 + c_1 c_2) + 8 c_4^2 \sqrt{c_0 c_1 c_2 c_3}}{c_4^4}$
of `squareElimPoly` in $t^2$ (matching
$\frac{4(c_0 c_3 + c_1 c_2) + 8\sqrt{c_0 c_1 c_2 c_3}}{c_4^2}$
at `main.tex:834` for $c_4 \neq 0$). -/
noncomputable def squareRootSqPlus (c : Fin 5 → ℝ) : ℝ :=
  (4 * c 4 ^ 2 * (c 0 * c 3 + c 1 * c 2) + 8 * c 4 ^ 2 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) /
    c 4 ^ 4
theorem squareRootSqPlus_def (c : Fin 5 → ℝ) : squareRootSqPlus c =
    (4 * c 4 ^ 2 * (c 0 * c 3 + c 1 * c 2) + 8 * c 4 ^ 2 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) /
      c 4 ^ 4 := by rfl

/-- Smaller squared root
$t_2(c) = \frac{4 c_4^2 (c_0 c_3 + c_1 c_2) - 8 c_4^2 \sqrt{c_0 c_1 c_2 c_3}}{c_4^4}$
of `squareElimPoly` in $t^2$ (matching
$\frac{4(c_0 c_3 + c_1 c_2) - 8\sqrt{c_0 c_1 c_2 c_3}}{c_4^2}$
at `main.tex:834` for $c_4 \neq 0$). -/
noncomputable def squareRootSqMinus (c : Fin 5 → ℝ) : ℝ :=
  (4 * c 4 ^ 2 * (c 0 * c 3 + c 1 * c 2) - 8 * c 4 ^ 2 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) /
    c 4 ^ 4
theorem squareRootSqMinus_def (c : Fin 5 → ℝ) : squareRootSqMinus c =
    (4 * c 4 ^ 2 * (c 0 * c 3 + c 1 * c 2) - 8 * c 4 ^ 2 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) /
      c 4 ^ 4 := by rfl

/-- Upper candidate critical parameter $t_+(c) = \sqrt{t_1(c)}$ (`main.tex:838`). -/
noncomputable def squareTPlus (c : Fin 5 → ℝ) : ℝ := Real.sqrt (squareRootSqPlus c)
theorem squareTPlus_def (c : Fin 5 → ℝ) : squareTPlus c = Real.sqrt (squareRootSqPlus c) := by rfl

/-- Lower candidate critical parameter $t_-(c) = \sqrt{t_2(c)}$ (`main.tex:838`). -/
noncomputable def squareTMinus (c : Fin 5 → ℝ) : ℝ := Real.sqrt (squareRootSqMinus c)
theorem squareTMinus_def (c : Fin 5 → ℝ) :
    squareTMinus c = Real.sqrt (squareRootSqMinus c) := by rfl

private lemma sqrt_c0123_eq {c : Fin 5 → ℝ} (hc0 : 0 ≤ c 0) (hc3 : 0 ≤ c 3) :
    Real.sqrt (c 0 * c 1 * c 2 * c 3) = Real.sqrt (c 0 * c 3) * Real.sqrt (c 1 * c 2) := by
  rw [← Real.sqrt_mul (mul_nonneg hc0 hc3)]; congr 1; ring

/-- Positivity of $t_1(c)$ for $c_i > 0$, proved under standard Lean axioms. -/
theorem squareRootSqPlus_pos {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) : 0 < squareRootSqPlus c := by
  rw [squareRootSqPlus_def]; have := hc 0; have := hc 1; have := hc 2; have := hc 3
  have := hc 4; positivity

/-- Nonnegativity of $t_2(c)$ via AM-GM for $c_i > 0$, proved under standard Lean axioms. -/
theorem squareRootSqMinus_nonneg {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    0 ≤ squareRootSqMinus c := by
  rw [squareRootSqMinus_def, sqrt_c0123_eq (hc 0).le (hc 3).le]
  have hsq := sq_nonneg (Real.sqrt (c 0 * c 3) - Real.sqrt (c 1 * c 2))
  have h03 := Real.sq_sqrt (mul_nonneg (hc 0).le (hc 3).le)
  have h12 := Real.sq_sqrt (mul_nonneg (hc 1).le (hc 2).le)
  have := hc 4; exact div_nonneg (by nlinarith [sq_nonneg (c 4)]) (by positivity)

/-- Closed formula $t_+(c) = \frac{2(\sqrt{c_0 c_3} + \sqrt{c_1 c_2})}{c_4}$ for $c_i > 0$,
proved under standard Lean axioms. -/
theorem squareTPlus_eq {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    squareTPlus c = 2 * (Real.sqrt (c 0 * c 3) + Real.sqrt (c 1 * c 2)) / c 4 := by
  rw [squareTPlus_def, squareRootSqPlus_def, sqrt_c0123_eq (hc 0).le (hc 3).le]
  have hc4 := hc 4; have hc4_ne := hc4.ne'
  have h03 := Real.sq_sqrt (mul_nonneg (hc 0).le (hc 3).le)
  have h12 := Real.sq_sqrt (mul_nonneg (hc 1).le (hc 2).le)
  rw [show (4 * c 4 ^ 2 * (c 0 * c 3 + c 1 * c 2) +
      8 * c 4 ^ 2 * (Real.sqrt (c 0 * c 3) * Real.sqrt (c 1 * c 2))) / c 4 ^ 4 =
      (2 * (Real.sqrt (c 0 * c 3) + Real.sqrt (c 1 * c 2)) / c 4) ^ 2 by
    field_simp; nlinarith [h03, h12, sq_nonneg (c 4)]]
  exact Real.sqrt_sq (by positivity)

/-- Positivity of $t_+(c)$ for $c_i > 0$, proved under standard Lean axioms. -/
theorem squareTPlus_pos {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) : 0 < squareTPlus c :=
  Real.sqrt_pos.mpr (squareRootSqPlus_pos hc)

/-- Closed formula $t_-(c) = \frac{2|\sqrt{c_0 c_3} - \sqrt{c_1 c_2}|}{c_4}$ for $c_i > 0$,
proved under standard Lean axioms. -/
theorem squareTMinus_eq {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    squareTMinus c = 2 * |Real.sqrt (c 0 * c 3) - Real.sqrt (c 1 * c 2)| / c 4 := by
  rw [squareTMinus_def, squareRootSqMinus_def, sqrt_c0123_eq (hc 0).le (hc 3).le]
  have hc4 := hc 4; have hc4_ne := hc4.ne'
  have h03 := Real.sq_sqrt (mul_nonneg (hc 0).le (hc 3).le)
  have h12 := Real.sq_sqrt (mul_nonneg (hc 1).le (hc 2).le)
  have habs := sq_abs (Real.sqrt (c 0 * c 3) - Real.sqrt (c 1 * c 2))
  rw [show (4 * c 4 ^ 2 * (c 0 * c 3 + c 1 * c 2) -
      8 * c 4 ^ 2 * (Real.sqrt (c 0 * c 3) * Real.sqrt (c 1 * c 2))) / c 4 ^ 4 =
      (2 * |Real.sqrt (c 0 * c 3) - Real.sqrt (c 1 * c 2)| / c 4) ^ 2 by
    field_simp; rw [habs]; nlinarith [h03, h12, sq_nonneg (c 4)]]
  exact Real.sqrt_sq (by positivity)

/-- Nonnegativity of $t_-(c)$, proved under standard Lean axioms. -/
theorem squareTMinus_nonneg (c : Fin 5 → ℝ) : 0 ≤ squareTMinus c := Real.sqrt_nonneg _

/-- Ordering $t_-(c) \le t_+(c)$ for $c_i > 0$, proved under standard Lean axioms. -/
theorem squareTMinus_le_squareTPlus {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    squareTMinus c ≤ squareTPlus c := by
  rw [squareTMinus_def, squareTPlus_def, squareRootSqMinus_def, squareRootSqPlus_def]
  have := hc 4; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (by linarith [show 0 ≤ 8 * c 4 ^ 2 * Real.sqrt (c 0 * c 1 * c 2 * c 3) by positivity])
    (by positivity))

/-- Factorization $g(c, t) = c_4^4 (t^2 - t_1(c))(t^2 - t_2(c))$ for $c_i > 0$, proved under
standard Lean axioms. -/
theorem squareElimPoly_eq_mul_roots {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    squareElimPoly c t =
      c 4 ^ 4 * (t ^ 2 - squareRootSqPlus c) * (t ^ 2 - squareRootSqMinus c) := by
  rw [squareElimPoly_def, squareRootSqPlus_def, squareRootSqMinus_def]; have hc4_ne := (hc 4).ne'
  have hsq : Real.sqrt (c 0 * c 1 * c 2 * c 3) ^ 2 = c 0 * c 1 * c 2 * c 3 :=
    Real.sq_sqrt (by have := hc 0; have := hc 1; have := hc 2; have := hc 3; positivity)
  calc c 4 ^ 4 * t ^ 4 - 8 * (c 0 * c 4 ^ 2 * c 3 + c 4 ^ 2 * c 1 * c 2) * t ^ 2 +
        16 * (c 0 ^ 2 * c 3 ^ 2 + c 1 ^ 2 * c 2 ^ 2 - 2 * c 0 * c 1 * c 2 * c 3)
      = (c 4 ^ 2 * t ^ 2 - 4 * (c 0 * c 3 + c 1 * c 2)) ^ 2 -
          64 * Real.sqrt (c 0 * c 1 * c 2 * c 3) ^ 2 := by rw [hsq]; ring
    _ = c 4 ^ 4 * (t ^ 2 - (4 * c 4 ^ 2 * (c 0 * c 3 + c 1 * c 2) +
          8 * c 4 ^ 2 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) / c 4 ^ 4) *
          (t ^ 2 - (4 * c 4 ^ 2 * (c 0 * c 3 + c 1 * c 2) -
          8 * c 4 ^ 2 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) / c 4 ^ 4) := by field_simp; ring

/-- Positive-root characterization of `squareElimPoly`: for $c_i > 0$ and $t > 0$,
`squareElimPoly c t = 0 ↔ t = squareTPlus c ∨ t = squareTMinus c`, proved under standard Lean
axioms. -/
theorem squareElimPoly_eq_zero_iff {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) {t : ℝ} (ht : 0 < t) :
    squareElimPoly c t = 0 ↔ t = squareTPlus c ∨ t = squareTMinus c := by
  rw [squareElimPoly_eq_mul_roots hc t, mul_eq_zero, mul_eq_zero,
    or_iff_right (pow_ne_zero 4 (hc 4).ne'), sub_eq_zero, sub_eq_zero,
    ← Real.sq_sqrt (squareRootSqPlus_pos hc).le, ← Real.sq_sqrt (squareRootSqMinus_nonneg hc),
    ← squareTPlus_def, ← squareTMinus_def]
  exact or_congr ⟨fun h ↦ by nlinarith [squareTPlus_pos hc], fun h ↦ by rw [h]⟩
    ⟨fun h ↦ by nlinarith [squareTMinus_nonneg c], fun h ↦ by rw [h]⟩

/-- Elimination theorem for the Viro square signomial: any positive singular zero $(t, x)$ of
$c_0 + c_1 x_1^2 + c_2 x_2^2 + c_3 x_1^2 x_2^2 - c_4 t x_1 x_2$ satisfies
`squareElimPoly c t = 0` and hence $t \in \{t_+(c), t_-(c)\}$, proved under standard Lean
axioms. -/
theorem squareElimPoly_eq_zero_of_posSingSet {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i)
    {t : ℝ} (ht : 0 < t) {x : Fin 2 → ℝ}
    (hsing : x ∈ posSingSet (squareSignomial ![c 0, c 1, c 2, c 3, c 4 * t])) :
    squareElimPoly c t = 0 ∧ (t = squareTPlus c ∨ t = squareTMinus c) := by
  obtain ⟨hx, heval, hgrad⟩ := mem_posSingSet_iff.mp hsing
  have hg0 := hgrad 0; have hg1 := hgrad 1
  simp only [evalSignomial_squareSignomial, toricGrad_squareSignomial_zero,
    toricGrad_squareSignomial_one, Matrix.cons_val] at heval hg0 hg1
  have hx0 := (Signomial.mem_posOrthant_iff.mp hx 0).ne'
  have hx1 := (Signomial.mem_posOrthant_iff.mp hx 1).ne'
  have hc12 : c 1 * x 0 ^ 2 = c 2 * x 1 ^ 2 := by linarith
  have hc03 : c 0 = c 3 * x 0 ^ 2 * x 1 ^ 2 := by linarith
  have h4 : c 4 * t * x 0 * x 1 = 2 * c 1 * x 0 ^ 2 + 2 * c 0 := by linarith
  have hs1 : c 4 ^ 2 * t ^ 2 * x 0 ^ 2 * x 1 ^ 2 = 4 * (c 1 * x 0 ^ 2 + c 0) ^ 2 := by
    linear_combination (c 4 * t * x 0 * x 1 + 2 * c 1 * x 0 ^ 2 + 2 * c 0) * h4
  have hs2 : c 1 * c 2 * x 0 ^ 2 * x 1 ^ 2 = c 1 ^ 2 * x 0 ^ 4 := by
    linear_combination -(c 1 * x 0 ^ 2) * hc12
  have hs3 : c 0 * c 3 * x 0 ^ 2 * x 1 ^ 2 = c 0 ^ 2 := by linear_combination -c 0 * hc03
  have hmul : x 0 ^ 4 * x 1 ^ 4 * squareElimPoly c t = 0 := by
    rw [squareElimPoly_def]
    calc x 0 ^ 4 * x 1 ^ 4 *
          (c 4 ^ 4 * t ^ 4 - 8 * (c 0 * c 4 ^ 2 * c 3 + c 4 ^ 2 * c 1 * c 2) * t ^ 2 +
            16 * (c 0 ^ 2 * c 3 ^ 2 + c 1 ^ 2 * c 2 ^ 2 - 2 * c 0 * c 1 * c 2 * c 3))
        = (c 4 ^ 2 * t ^ 2 * x 0 ^ 2 * x 1 ^ 2) ^ 2 -
            8 * (c 0 * c 3 * x 0 ^ 2 * x 1 ^ 2 + c 1 * c 2 * x 0 ^ 2 * x 1 ^ 2) *
              (c 4 ^ 2 * t ^ 2 * x 0 ^ 2 * x 1 ^ 2) +
            16 * ((c 0 * c 3 * x 0 ^ 2 * x 1 ^ 2) ^ 2 + (c 1 * c 2 * x 0 ^ 2 * x 1 ^ 2) ^ 2 -
              2 * (c 0 * c 3 * x 0 ^ 2 * x 1 ^ 2) * (c 1 * c 2 * x 0 ^ 2 * x 1 ^ 2)) := by ring
      _ = 0 := by rw [hs1, hs2, hs3]; ring
  have hzero :=
    (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 4 hx0) (pow_ne_zero 4 hx1))
  exact ⟨hzero, (squareElimPoly_eq_zero_iff hc ht).mp hzero⟩

/-- Membership in `laurentInteriorCritParamSet` in terms of positive singular zeros of the
Laurent/Viro polynomial, proved under standard Lean axioms. -/
theorem mem_laurentInteriorCritParamSet_iff_posSingSet {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} {c : ↑(Apos ∪ Aneg) → ℝ}
    {h : ↑(Apos ∪ Aneg) → ℝ} {t : ℝ} :
    t ∈ laurentInteriorCritParamSet Apos Aneg c h ↔
      0 < t ∧ (posSingSet (laurentToSignomial (viroLaurent Apos Aneg c h t))).Nonempty := by
  rw [laurentInteriorCritParamSet_def, mem_interiorCritParamSet_iff_posSingSet,
    ← laurentToSignomial_viroLaurent]

/-- Every $t$ in `laurentInteriorCritParamSet squarePosSupport squareNegSupport (squareCoeff c)`
with unit negative height satisfies `squareElimPoly c t = 0` and $t \in \{t_+(c), t_-(c)\}$,
proved under standard Lean axioms. -/
theorem squareElimPoly_eq_zero_of_mem_critParamSet {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i)
    {t : ℝ} (ht_mem : t ∈ laurentInteriorCritParamSet squarePosSupport squareNegSupport
      (squareCoeff c) (unitNegHeight squarePosSupport squareNegSupport)) :
    0 < t ∧ squareElimPoly c t = 0 ∧ (t = squareTPlus c ∨ t = squareTMinus c) := by
  rw [mem_laurentInteriorCritParamSet_iff_posSingSet, viroLaurent_squareCoeff,
    laurentToSignomial_squareLaurent] at ht_mem
  obtain ⟨ht, _, hsing⟩ := ht_mem; exact ⟨ht, squareElimPoly_eq_zero_of_posSingSet hc ht hsing⟩

/-- Explicit positive critical point $x_+(c) = ((c_0 c_2 / (c_1 c_3))^{1/4},
(c_0 c_1 / (c_2 c_3))^{1/4}) \in \mathbb{R}^2_{>0}$ extending $t_+(c)$. -/
noncomputable def squareCritPointPlus (c : Fin 5 → ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (Real.sqrt (c 0 * c 2 / (c 1 * c 3))),
    Real.sqrt (Real.sqrt (c 0 * c 1 / (c 2 * c 3)))]
theorem squareCritPointPlus_def (c : Fin 5 → ℝ) : squareCritPointPlus c =
    ![Real.sqrt (Real.sqrt (c 0 * c 2 / (c 1 * c 3))),
      Real.sqrt (Real.sqrt (c 0 * c 1 / (c 2 * c 3)))] := by rfl

private lemma squareCritPointPlus_pos {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    squareCritPointPlus c ∈ Signomial.posOrthant 2 := by
  rw [Signomial.mem_posOrthant_iff]; have := hc 0; have := hc 1; have := hc 2; have := hc 3
  intro i; fin_cases i <;> { dsimp [squareCritPointPlus]; positivity }

private lemma squareCritPointPlus_rel {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    let x := squareCritPointPlus c
    Real.sqrt (c 3) * x 0 * x 1 = Real.sqrt (c 0) ∧ Real.sqrt (c 1) * x 0 = Real.sqrt (c 2) * x 1 ∧
      c 1 * x 0 ^ 2 = Real.sqrt (c 0 * c 1 * c 2 / c 3) ∧
      c 2 * x 1 ^ 2 = Real.sqrt (c 0 * c 1 * c 2 / c 3) ∧
      c 3 * x 0 ^ 2 * x 1 ^ 2 = c 0 ∧ x 0 * x 1 = Real.sqrt (c 0 / c 3) := by
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
  have hx_pos := squareCritPointPlus_pos hc; let x := squareCritPointPlus c
  have hx0_pos := Signomial.mem_posOrthant_iff.mp hx_pos 0
  have hx1_pos := Signomial.mem_posOrthant_iff.mp hx_pos 1
  have hx0_sq : x 0 ^ 2 = Real.sqrt (c 0 * c 2 / (c 1 * c 3)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx1_sq : x 1 ^ 2 = Real.sqrt (c 0 * c 1 / (c 2 * c 3)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx01 : x 0 * x 1 = Real.sqrt (c 0 / c 3) := by
    rw [← Real.sqrt_sq (mul_pos hx0_pos hx1_pos).le, mul_pow, hx0_sq, hx1_sq,
      ← Real.sqrt_mul (by positivity),
      show (c 0 * c 2 / (c 1 * c 3)) * (c 0 * c 1 / (c 2 * c 3)) = (c 0 / c 3) ^ 2 by field_simp,
      Real.sqrt_sq (div_pos hc0 hc3).le]
  have hc1_x0 : c 1 * x 0 ^ 2 = Real.sqrt (c 0 * c 1 * c 2 / c 3) := by
    rw [← Real.sqrt_sq (mul_nonneg hc1.le (sq_nonneg _)), mul_pow, hx0_sq,
      Real.sq_sqrt (by positivity),
      show c 1 ^ 2 * (c 0 * c 2 / (c 1 * c 3)) = c 0 * c 1 * c 2 / c 3 by field_simp]
  have hc2_x1 : c 2 * x 1 ^ 2 = Real.sqrt (c 0 * c 1 * c 2 / c 3) := by
    rw [← Real.sqrt_sq (mul_nonneg hc2.le (sq_nonneg _)), mul_pow, hx1_sq,
      Real.sq_sqrt (by positivity),
      show c 2 ^ 2 * (c 0 * c 1 / (c 2 * c 3)) = c 0 * c 1 * c 2 / c 3 by field_simp]
  have hsq : (Real.sqrt (c 1) * x 0) ^ 2 = (Real.sqrt (c 2) * x 1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc1.le, Real.sq_sqrt hc2.le, hc1_x0, hc2_x1]
  refine ⟨by rw [mul_assoc, hx01, ← Real.sqrt_mul hc3.le, mul_div_cancel₀ _ hc3.ne'],
    by nlinarith [mul_nonneg (Real.sqrt_nonneg (c 1)) hx0_pos.le,
      mul_nonneg (Real.sqrt_nonneg (c 2)) hx1_pos.le],
    hc1_x0, hc2_x1, by rw [show c 3 * x 0 ^ 2 * x 1 ^ 2 = c 3 * (x 0 * x 1) ^ 2 by ring, hx01,
      Real.sq_sqrt (div_pos hc0 hc3).le, mul_div_cancel₀ _ hc3.ne'], hx01⟩

/-- For $c_i > 0$, `squareCritPointPlus c` is a positive singular zero of the Viro square
signomial at $t_+(c)$, and hence $t_+(c)$ belongs to the critical parameter set, proved under
standard Lean axioms. -/
theorem squareTPlus_mem_critParamSet {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    squareCritPointPlus c ∈
        posSingSet (squareSignomial ![c 0, c 1, c 2, c 3, c 4 * squareTPlus c]) ∧
      squareTPlus c ∈ laurentInteriorCritParamSet squarePosSupport squareNegSupport
        (squareCoeff c) (unitNegHeight squarePosSupport squareNegSupport) := by
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3; have hc4 := hc 4
  let x := squareCritPointPlus c; have hx_pos := squareCritPointPlus_pos hc
  obtain ⟨_, _, hc1_x0, hc2_x1, hc3_x01, hx01⟩ := squareCritPointPlus_rel hc
  have hc4_term : c 4 * squareTPlus c * x 0 * x 1 =
      2 * c 0 + 2 * Real.sqrt (c 0 * c 1 * c 2 / c 3) := by
    rw [squareTPlus_eq hc, mul_div_cancel₀ _ hc4.ne', mul_assoc, hx01,
      show 2 * (Real.sqrt (c 0 * c 3) + Real.sqrt (c 1 * c 2)) * Real.sqrt (c 0 / c 3) =
        2 * (Real.sqrt (c 0 * c 3) * Real.sqrt (c 0 / c 3)) +
        2 * (Real.sqrt (c 1 * c 2) * Real.sqrt (c 0 / c 3)) by ring,
      ← Real.sqrt_mul (mul_pos hc0 hc3).le, ← Real.sqrt_mul (mul_pos hc1 hc2).le,
      show c 0 * c 3 * (c 0 / c 3) = c 0 ^ 2 by field_simp, Real.sqrt_sq hc0.le,
      show c 1 * c 2 * (c 0 / c 3) = c 0 * c 1 * c 2 / c 3 by ring]
  have hsing : x ∈ posSingSet (squareSignomial ![c 0, c 1, c 2, c 3, c 4 * squareTPlus c]) := by
    refine mem_posSingSet_iff.mpr ⟨hx_pos, ?_, fun i ↦ ?_⟩
    · simp only [evalSignomial_squareSignomial, Matrix.cons_val]; linarith
    · fin_cases i
      · change toricGrad (squareSignomial ![c 0, c 1, c 2, c 3, c 4 * squareTPlus c]) x 0 = 0
        rw [toricGrad_squareSignomial_zero]; simp only [Matrix.cons_val]; linarith
      · change toricGrad (squareSignomial ![c 0, c 1, c 2, c 3, c 4 * squareTPlus c]) x 1 = 0
        rw [toricGrad_squareSignomial_one]; simp only [Matrix.cons_val]; linarith
  refine ⟨hsing, ?_⟩
  rw [mem_laurentInteriorCritParamSet_iff_posSingSet, viroLaurent_squareCoeff,
    laurentToSignomial_squareLaurent]
  exact ⟨squareTPlus_pos hc, x, hsing⟩

/-- Explicit sum-of-squares decomposition on $\mathbb{R}^2$ for $c_0, c_1, c_2, c_3 \ge 0$:
$f(x) = (\sqrt{c_0} - \sqrt{c_3} x_1 x_2)^2 + (\sqrt{c_1} x_1 - \sqrt{c_2} x_2)^2 +
(2\sqrt{c_0 c_3} + 2\sqrt{c_1 c_2} - c_4) x_1 x_2$, proved under standard Lean axioms. -/
theorem evalSignomial_squareSignomial_sos {c : Fin 5 → ℝ}
    (hc0 : 0 ≤ c 0) (hc1 : 0 ≤ c 1) (hc2 : 0 ≤ c 2) (hc3 : 0 ≤ c 3) (x : Fin 2 → ℝ) :
    evalSignomial (squareSignomial c) x =
      (Real.sqrt (c 0) - Real.sqrt (c 3) * x 0 * x 1) ^ 2 +
        (Real.sqrt (c 1) * x 0 - Real.sqrt (c 2) * x 1) ^ 2 +
        (2 * Real.sqrt (c 0 * c 3) + 2 * Real.sqrt (c 1 * c 2) - c 4) * x 0 * x 1 := by
  rw [evalSignomial_squareSignomial, Real.sqrt_mul hc0, Real.sqrt_mul hc1]
  nlinarith [Real.sq_sqrt hc0, Real.sq_sqrt hc1, Real.sq_sqrt hc2, Real.sq_sqrt hc3,
    sq_nonneg (x 0 * x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Equivalence $1 \le t_+(c) \iff c_4^2 \le 4(c_0 c_3 + c_1 c_2) + 8\sqrt{c_0 c_1 c_2 c_3}$ for
$c_i > 0$, proved under standard Lean axioms. -/
theorem one_le_squareTPlus_iff {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) : 1 ≤ squareTPlus c ↔
    c 4 ^ 2 ≤ 4 * (c 0 * c 3 + c 1 * c 2) + 8 * Real.sqrt (c 0 * c 1 * c 2 * c 3) := by
  rw [squareTPlus_eq hc, one_le_div (hc 4), sqrt_c0123_eq (hc 0).le (hc 3).le]
  have hsq : (2 * (Real.sqrt (c 0 * c 3) + Real.sqrt (c 1 * c 2))) ^ 2 =
      4 * (c 0 * c 3 + c 1 * c 2) + 8 * (Real.sqrt (c 0 * c 3) * Real.sqrt (c 1 * c 2)) := by
    nlinarith [Real.sq_sqrt (mul_nonneg (hc 0).le (hc 3).le),
      Real.sq_sqrt (mul_nonneg (hc 1).le (hc 2).le)]
  rw [← hsq]; refine ⟨fun h ↦ ?_, fun h ↦ by_contra fun hlt ↦ ?_⟩
  · have hmul := mul_self_le_mul_self (hc 4).le h; nlinarith
  · push Not at hlt
    have hmul := mul_self_lt_mul_self (by positivity : 0 ≤ 2 * (Real.sqrt (c 0 * c 3) +
      Real.sqrt (c 1 * c 2))) hlt
    nlinarith

/-- Equivalence $1 \le t_-(c) \iff c_4^2 \le 4(c_0 c_3 + c_1 c_2) - 8\sqrt{c_0 c_1 c_2 c_3}$ for
$c_i > 0$, proved under standard Lean axioms. -/
theorem one_le_squareTMinus_iff {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) : 1 ≤ squareTMinus c ↔
    c 4 ^ 2 ≤ 4 * (c 0 * c 3 + c 1 * c 2) - 8 * Real.sqrt (c 0 * c 1 * c 2 * c 3) := by
  rw [squareTMinus_eq hc, one_le_div (hc 4), sqrt_c0123_eq (hc 0).le (hc 3).le]
  have hsq : (2 * |Real.sqrt (c 0 * c 3) - Real.sqrt (c 1 * c 2)|) ^ 2 =
      4 * (c 0 * c 3 + c 1 * c 2) - 8 * (Real.sqrt (c 0 * c 3) * Real.sqrt (c 1 * c 2)) := by
    rw [mul_pow, sq_abs]; nlinarith [Real.sq_sqrt (mul_nonneg (hc 0).le (hc 3).le),
      Real.sq_sqrt (mul_nonneg (hc 1).le (hc 2).le)]
  rw [← hsq]; refine ⟨fun h ↦ ?_, fun h ↦ by_contra fun hlt ↦ ?_⟩
  · have hmul := mul_self_le_mul_self (hc 4).le h; nlinarith
  · push Not at hlt
    have hmul := mul_self_lt_mul_self (by positivity : 0 ≤ 2 * |Real.sqrt (c 0 * c 3) -
      Real.sqrt (c 1 * c 2)|) hlt
    nlinarith

/-- **Exact copositivity characterization for the square with barycenter**: for $c_i > 0$,
`squareSignomial c` is copositive iff $1 \le t_+(c)$, iff
$c_4^2 \le 4(c_0 c_3 + c_1 c_2) + 8\sqrt{c_0 c_1 c_2 c_3}$, proved under standard Lean axioms. -/
theorem isCopositive_squareSignomial_iff {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    (IsCopositive (squareSignomial c) ↔ 1 ≤ squareTPlus c) ∧
      (IsCopositive (squareSignomial c) ↔
        c 4 ^ 2 ≤ 4 * (c 0 * c 3 + c 1 * c 2) + 8 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) := by
  have h1 : IsCopositive (squareSignomial c) ↔ 1 ≤ squareTPlus c := by
    constructor
    · intro hcop; by_contra hlt; push Not at hlt
      let x := squareCritPointPlus c; have hx_pos := squareCritPointPlus_pos hc
      obtain ⟨hsq1, hsq2, _⟩ := squareCritPointPlus_rel hc
      have hx01 : 0 < x 0 * x 1 := mul_pos (Signomial.mem_posOrthant_iff.mp hx_pos 0)
        (Signomial.mem_posOrthant_iff.mp hx_pos 1)
      have hc4_gt : 2 * Real.sqrt (c 0 * c 3) + 2 * Real.sqrt (c 1 * c 2) < c 4 := by
        rw [squareTPlus_eq hc, div_lt_one (hc 4)] at hlt; linarith
      have hev := evalSignomial_squareSignomial_sos (hc 0).le (hc 1).le (hc 2).le (hc 3).le x
      rw [hsq1, sub_self, hsq2, sub_self] at hev
      exact not_lt_of_ge (isCopositive_iff.mp hcop x hx_pos) (by nlinarith [hev, hc4_gt, hx01])
    · intro hle; refine isCopositive_iff.mpr fun x hx ↦ ?_
      rw [evalSignomial_squareSignomial_sos (hc 0).le (hc 1).le (hc 2).le (hc 3).le x]
      rw [squareTPlus_eq hc, one_le_div (hc 4)] at hle
      have hx01 : 0 ≤ x 0 * x 1 := mul_nonneg (Signomial.mem_posOrthant_iff.mp hx 0).le
        (Signomial.mem_posOrthant_iff.mp hx 1).le
      nlinarith [sq_nonneg (Real.sqrt (c 0) - Real.sqrt (c 3) * x 0 * x 1),
        sq_nonneg (Real.sqrt (c 1) * x 0 - Real.sqrt (c 2) * x 1),
        mul_nonneg (by linarith : 0 ≤ 2 * Real.sqrt (c 0 * c 3) +
          2 * Real.sqrt (c 1 * c 2) - c 4) hx01]
  exact ⟨h1, h1.trans (one_le_squareTPlus_iff hc)⟩

/-- **Bounds stated in Example 2.13** (`main.tex:839-847`):
1. The minimum critical parameter $t_*$ of Corollary 2.10 belongs to $\{t_+(c), t_-(c)\}$ and
   satisfies $t_-(c) \le t_* \le t_+(c)$.
2. If $1 \le t_-(c)$ (equivalently $c_4^2 \le 4(c_0 c_3 + c_1 c_2) - 8\sqrt{c_0 c_1 c_2 c_3}$),
   then `squareSignomial c` is copositive.
3. If $t_+(c) < 1$ (equivalently $c_4^2 > 4(c_0 c_3 + c_1 c_2) + 8\sqrt{c_0 c_1 c_2 c_3}$), then
   `squareSignomial c` attains strictly negative values on $\mathbb{R}^2_{>0}$.
Proved under standard Lean axioms. -/
theorem example_elimination_square_bounds {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i) :
    (∃ t_star,
      IsLeast (laurentInteriorCritParamSet squarePosSupport squareNegSupport
        (squareCoeff c) (unitNegHeight squarePosSupport squareNegSupport)) t_star ∧
      (t_star = squareTPlus c ∨ t_star = squareTMinus c) ∧
      squareTMinus c ≤ t_star ∧ t_star ≤ squareTPlus c) ∧
    ((1 ≤ squareTMinus c ∨
        c 4 ^ 2 ≤ 4 * (c 0 * c 3 + c 1 * c 2) - 8 * Real.sqrt (c 0 * c 1 * c 2 * c 3)) →
      IsCopositive (squareSignomial c)) ∧
    ((squareTPlus c < 1 ∨
        4 * (c 0 * c 3 + c 1 * c 2) + 8 * Real.sqrt (c 0 * c 1 * c 2 * c 3) < c 4 ^ 2) →
      ∃ x ∈ Signomial.posOrthant 2, evalSignomial (squareSignomial c) x < 0) := by
  obtain ⟨⟨t_star, ht_mem, _, hisLeast⟩, _⟩ := cor_copositivity_interior disjoint_squareSupports
    ⟨![1, 1], by simp [squareNegSupport_def]⟩
    (squareNegSupport_subset_interior_supportHull.trans interior_subset_intrinsicInterior)
    (squareCoeff_mem_posCoeffOrthant hc)
    (isLiftingHeight_unitNegHeight squarePosSupport squareNegSupport)
  have hor := (squareElimPoly_eq_zero_of_mem_critParamSet hc ht_mem).2.2
  refine ⟨⟨t_star, hisLeast, hor,
      hor.elim (fun h ↦ h ▸ squareTMinus_le_squareTPlus hc) (fun h ↦ h ▸ le_rfl),
      hisLeast.2 (squareTPlus_mem_critParamSet hc).2⟩,
    fun hmin ↦ (isCopositive_squareSignomial_iff hc).1.mpr
      ((hmin.elim id (one_le_squareTMinus_iff hc).mpr).trans (squareTMinus_le_squareTPlus hc)),
    fun hmax ↦ ?_⟩
  have hlt : squareTPlus c < 1 := hmax.elim id fun h ↦ by
    by_contra hge; push Not at hge; exact not_le_of_gt h ((one_le_squareTPlus_iff hc).mp hge)
  have hnot : ¬ IsCopositive (squareSignomial c) := fun hcop ↦
    not_le_of_gt hlt ((isCopositive_squareSignomial_iff hc).1.mp hcop)
  rw [isCopositive_iff] at hnot; push Not at hnot; exact hnot

end SquareElimination

/-! ### 3. Theorem 2.9 face-set equivalence (`main.tex:680-686, 696-705`) -/

section FaceSetEquivalence

/-- Minimal-carrier active face family $\mathcal{F}$ from Theorem 2.9 (`main.tex:681`): faces
$\Gamma$ of $\mathrm{conv}(\mathcal{A})$ meeting $\mathcal{A}_-$ that are minimal among faces
containing $\Gamma \cap \mathcal{A}_-$. -/
def minCarrierFaces {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    Set (Set (Fin n → ℝ)) :=
  {Γ | Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ ∧
    (Γ ∩ (Aneg : Set (Fin n → ℝ))).Nonempty ∧
    Convex.faceCarrier (supportHull (Apos ∪ Aneg)) (Γ ∩ (Aneg : Set (Fin n → ℝ))) = Γ}

theorem minCarrierFaces_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    minCarrierFaces Apos Aneg =
      {Γ | Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ ∧
        (Γ ∩ (Aneg : Set (Fin n → ℝ))).Nonempty ∧
        Convex.faceCarrier (supportHull (Apos ∪ Aneg)) (Γ ∩ (Aneg : Set (Fin n → ℝ))) = Γ} := by
  rfl

/-- Critical parameter set $T$ literally indexed over `minCarrierFaces` (`main.tex:686`). -/
def minCarrierCritParamSet {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) : Set ℝ :=
  ⋃ Γ ∈ minCarrierFaces Apos Aneg, {t : ℝ | 0 < t ∧ ∃ x ∈ Signomial.posOrthant n,
    critSystem (truncSupport Apos Γ) (truncSupport Aneg Γ)
      (restrictSignedCoeff Γ (viroCoeff c h t)) x = 0}

theorem minCarrierCritParamSet_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ) :
    minCarrierCritParamSet Apos Aneg c h = ⋃ Γ ∈ minCarrierFaces Apos Aneg,
      {t : ℝ | 0 < t ∧ ∃ x ∈ Signomial.posOrthant n,
        critSystem (truncSupport Apos Γ) (truncSupport Aneg Γ)
          (restrictSignedCoeff Γ (viroCoeff c h t)) x = 0} := by rfl

theorem minCarrierFaces_subset_negActiveFaces {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    minCarrierFaces Apos Aneg ⊆ negActiveFaces Apos Aneg := by
  intro Γ ⟨hΓ_face, hΓ_ne, hΓ_car⟩
  have hsub : Γ ⊆ negCarrierFace Apos Aneg := by
    rw [← hΓ_car]
    exact Convex.faceCarrier_minimal (isFace_negCarrierFace Apos Aneg)
      (Set.inter_subset_right.trans (subset_negCarrierFace Apos Aneg))
  exact mem_negActiveFaces_iff.mpr
    ⟨hΓ_face.mono (isFace_negCarrierFace Apos Aneg).subset hsub, hΓ_ne⟩

private lemma allFacesCritParamSet_subset_minCarrierCritParamSet {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    (h : ↑(Apos ∪ Aneg) → ℝ) :
    allFacesCritParamSet Apos Aneg c h ⊆ minCarrierCritParamSet Apos Aneg c h := by
  intro t ht_all
  obtain ⟨F, hF_face, hF_ne, ht_pos, x, hx_sing⟩ := mem_allFacesCritParamSet_iff.mp ht_all
  obtain ⟨hx, hx_eval, hx_grad⟩ := mem_posSingSet_iff.mp hx_sing
  obtain ⟨b₀, hb₀_F, hb₀_neg⟩ :=
    face_meets_neg_of_eval_le_zero hvert hc ht_pos hF_face hF_ne hx hx_eval.le
  let P := supportHull (Apos ∪ Aneg)
  let Γ₀ := Convex.faceCarrier P (F ∩ (Aneg : Set (Fin n → ℝ)))
  have hP_poly := isPolytope_supportHull (Apos ∪ Aneg)
  have hΓ₀_face : Convex.IsFace P Γ₀ :=
    Convex.isFace_faceCarrier hP_poly (Set.inter_subset_left.trans hF_face.subset)
  have hΓ₀_sub : Γ₀ ⊆ F := Convex.faceCarrier_minimal hF_face Set.inter_subset_left
  have hb₀_Γ₀ : b₀ ∈ Γ₀ := Convex.subset_faceCarrier _ _ ⟨hb₀_F, hb₀_neg⟩
  obtain ⟨l, hl⟩ := (Convex.isFace_iff.mp hΓ₀_face) ⟨b₀, hb₀_Γ₀⟩
  let w : ℝ := l b₀
  have hl_le {z : Fin n → ℝ} (hz : z ∈ P) : l z ≤ w := by
    rw [hl] at hb₀_Γ₀; exact hb₀_Γ₀.2 z hz
  have hl_eq_mem {y : Fin n → ℝ} (hyP : y ∈ P) (hyw : l y = w) : y ∈ Γ₀ := by
    rw [hl]; exact ⟨hyP, fun z hz ↦ (hl_le hz).trans_eq hyw.symm⟩
  have hl_mem_eq {y : Fin n → ℝ} (hy : y ∈ Γ₀) : l y = w := by
    have hy' := hy; rw [hl] at hy'
    exact le_antisymm (hl_le (hΓ₀_face.subset hy)) (hy'.2 b₀ (hF_face.subset hb₀_F))
  let AposF := truncSupport Apos F
  let AnegF := truncSupport Aneg F
  let cF := restrictSignedCoeff F (viroCoeff c h t)
  have hdisjF : Disjoint AposF AnegF := Finset.disjoint_left.mpr fun a ha hb ↦
    Finset.disjoint_left.mp hdisj (mem_truncSupport_iff.mp ha).1 (mem_truncSupport_iff.mp hb).1
  have htrunc_eq : truncation (viroSignomial Apos Aneg c h t) F =
      signomialOfNonsigned AposF AnegF cF := by
    rw [viroSignomial_def, signomialOfNonsigned_restrictSignedCoeff]
  have hcritF : critSystem AposF AnegF cF x = 0 :=
    (critSystem_eq_zero_iff hx).mpr (htrunc_eq ▸ hx_sing)
  have hevF : evalSignomial (signomialOfNonsigned AposF AnegF cF) x = 0 := by
    simpa [critSystem_zero] using congrFun hcritF 0
  have hgrF (i : Fin n) : toricGrad (signomialOfNonsigned AposF AnegF cF) x i = 0 := by
    simpa [critSystem_succ] using congrFun hcritF i.succ
  have hl_expand (a : Fin n → ℝ) : l a = ∑ i : Fin n, a i * l (Pi.single i 1) := by
    have hsum : ∑ i : Fin n, a i • Pi.single i (1 : ℝ) = a := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hzero_sum : w * evalSignomial (signomialOfNonsigned AposF AnegF cF) x -
      ∑ i : Fin n, l (Pi.single i 1) * toricGrad (signomialOfNonsigned AposF AnegF cF) x i =
      0 := by
    rw [hevF, mul_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hgrF i, mul_zero]
  have hcomb_eq : w * evalSignomial (signomialOfNonsigned AposF AnegF cF) x -
      ∑ i : Fin n, l (Pi.single i 1) * toricGrad (signomialOfNonsigned AposF AnegF cF) x i =
      (∑ a : ↑AposF, (w - l a.1) *
        (cF ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x)) -
      ∑ b : ↑AnegF, (w - l b.1) *
        (cF ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x) := by
    rw [evalSignomial_signomialOfNonsigned hdisjF, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hgrad_sum :
        ∑ i : Fin n, l (Pi.single i 1) * toricGrad (signomialOfNonsigned AposF AnegF cF) x i =
        (∑ a : ↑AposF, l a.1 *
          (cF ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x)) -
        ∑ b : ↑AnegF, l b.1 *
          (cF ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x) := by
      have htg (i : Fin n) : toricGrad (signomialOfNonsigned AposF AnegF cF) x i =
          (∑ a : ↑AposF, a.1 i *
            (cF ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x)) -
          ∑ b : ↑AnegF, b.1 i *
            (cF ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x) := by
        rw [signomialOfNonsigned_def, toricGrad_finset_sum]
        simp_rw [toricGrad_single]
        rw [split_union_sum hdisjF, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ ?_
        · rw [signVec_of_mem_left u.2]; ring
        · rw [signVec_of_mem_right hdisjF u.2]; ring
      simp_rw [htg, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> [rw [Finset.sum_comm]; rw [Finset.sum_comm]] <;>
        refine Finset.sum_congr rfl fun u _ ↦ ?_
      · rw [hl_expand u.1, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [hl_expand u.1, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hgrad_sum]
    have hs1 : (∑ a : ↑AposF, w *
          (cF ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x)) -
        ∑ a : ↑AposF, l a.1 *
          (cF ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x) =
        ∑ a : ↑AposF, (w - l a.1) *
          (cF ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ b : ↑AnegF, w *
          (cF ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x)) -
        ∑ b : ↑AnegF, l b.1 *
          (cF ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x) =
        ∑ b : ↑AnegF, (w - l b.1) *
          (cF ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hneg_zero : ∑ b : ↑AnegF, (w - l b.1) *
      (cF ⟨b.1, Finset.mem_union_right _ b.2⟩ * Signomial.monomialRpow b.1 x) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      have hbΓ : b.1 ∈ Γ₀ := Convex.subset_faceCarrier _ _
        ⟨(mem_truncSupport_iff.mp b.2).2, (mem_truncSupport_iff.mp b.2).1⟩
      rw [hl_mem_eq hbΓ, sub_self, zero_mul]
  have hpos_zero : ∑ a : ↑AposF, (w - l a.1) *
      (cF ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x) = 0 := by
    linarith [hzero_sum, hcomb_eq, hneg_zero]
  have hpos_nn : ∀ a ∈ (Finset.univ : Finset ↑AposF), 0 ≤ (w - l a.1) *
      (cF ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x) := fun a _ ↦
    mul_nonneg (sub_nonneg.mpr (hl_le (hF_face.subset (mem_truncSupport_iff.mp a.2).2)))
      (mul_pos (by
        dsimp [cF]; rw [restrictSignedCoeff_apply, viroCoeff_apply]
        exact mul_pos (mem_posCoeffOrthant_iff.mp hc _) (Real.rpow_pos_of_pos ht_pos _))
        (Signomial.monomialRpow_pos a.1 hx)).le
  have hAposF_sub : ∀ a ∈ AposF, a ∈ Γ₀ := fun a ha ↦ by
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg hpos_nn).mp hpos_zero ⟨a, ha⟩ (Finset.mem_univ _)
    have hprod_pos : 0 < cF ⟨a, Finset.mem_union_left _ ha⟩ * Signomial.monomialRpow a x :=
      mul_pos (by
        dsimp [cF]; rw [restrictSignedCoeff_apply, viroCoeff_apply]
        exact mul_pos (mem_posCoeffOrthant_iff.mp hc _) (Real.rpow_pos_of_pos ht_pos _))
        (Signomial.monomialRpow_pos a hx)
    have hw_eq : l a = w := by linarith [(mul_eq_zero.mp hterm).resolve_right hprod_pos.ne']
    exact hl_eq_mem (hF_face.subset (mem_truncSupport_iff.mp ha).2) hw_eq
  have hF_sub_Γ₀ : F ⊆ Γ₀ := by
    rw [hF_face.eq_convexHull_extremePoints hP_poly]
    exact convexHull_min (fun v ⟨hv_ext, hv_F⟩ ↦
      hAposF_sub v (mem_truncSupport_iff.mpr ⟨hvert (mem_polytopeVertices_iff.mpr hv_ext), hv_F⟩))
      (hΓ₀_face.convex hP_poly.convex)
  have hF_min : F ∈ minCarrierFaces Apos Aneg :=
    ⟨hF_face, ⟨b₀, hb₀_F, hb₀_neg⟩, Set.Subset.antisymm hΓ₀_sub hF_sub_Γ₀⟩
  simp only [minCarrierCritParamSet, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨F, hF_min, ht_pos, x, hx, hcritF⟩

/-- Under Theorem 2.9's hypotheses, the minimal-carrier critical parameter set $T$ of
`main.tex:686` coincides with `critParamSet` (`negActiveFaces`) and `allFacesCritParamSet`,
proved under standard Lean axioms. -/
theorem minCarrierCritParamSet_eq_critParamSet {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    (h : ↑(Apos ∪ Aneg) → ℝ) :
    minCarrierCritParamSet Apos Aneg c h = critParamSet Apos Aneg c h := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [minCarrierCritParamSet_def, critParamSet_def]
    exact Set.iUnion₂_subset fun Γ hΓ ↦
      Set.subset_iUnion_of_subset Γ (Set.subset_iUnion_of_subset
        (minCarrierFaces_subset_negActiveFaces Apos Aneg hΓ) Subset.rfl)
  · refine fun t ht ↦ allFacesCritParamSet_subset_minCarrierCritParamSet hdisj hvert hc h ?_
    obtain ⟨ht_pos, Γ', hΓ', x, hx⟩ := mem_critParamSet_iff_posSingSet.mp ht
    rw [mem_negActiveFaces_iff] at hΓ'
    exact mem_allFacesCritParamSet_iff.mpr
      ⟨Γ', (isFace_negCarrierFace Apos Aneg).trans (isPolytope_supportHull _) hΓ'.1,
        hΓ'.2.mono Set.inter_subset_left, ht_pos, x, hx⟩

/-- Equality of `critParamSet` (`negActiveFaces`) and `allFacesCritParamSet` under Theorem 2.9's
hypotheses, proved under standard Lean axioms. -/
theorem critParamSet_eq_allFacesCritParamSet {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    (h : ↑(Apos ∪ Aneg) → ℝ) :
    critParamSet Apos Aneg c h = allFacesCritParamSet Apos Aneg c h := by
  refine Set.Subset.antisymm ?_ ?_
  · intro t ht
    obtain ⟨ht_pos, Γ', hΓ', x, hx⟩ := mem_critParamSet_iff_posSingSet.mp ht
    rw [mem_negActiveFaces_iff] at hΓ'
    exact mem_allFacesCritParamSet_iff.mpr
      ⟨Γ', (isFace_negCarrierFace Apos Aneg).trans (isPolytope_supportHull _) hΓ'.1,
        hΓ'.2.mono Set.inter_subset_left, ht_pos, x, hx⟩
  · exact (allFacesCritParamSet_subset_minCarrierCritParamSet hdisj hvert hc h).trans
      (minCarrierCritParamSet_eq_critParamSet hdisj hvert hc h).le

/-- **Refutation of the literal closed-interval claim in Theorem 2.9(i)** (`main.tex:690`):
$[t_*, \infty) = \{t > 0 \mid V_{>0}(f_t) \neq \varnothing\}$ fails in dimension $2$, under standard
Lean axioms. -/
theorem not_thm_criterion_copositivity_closed_interval [DecidableEq (Fin 2 → ℝ)] :
    ¬ (∀ (Apos Aneg : Finset (Fin 2 → ℝ)) (_ : Disjoint Apos Aneg) (_ : Aneg.Nonempty)
      (_ : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin 2 → ℝ)))
      (c : ↑(Apos ∪ Aneg) → ℝ) (_ : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
      (h : ↑(Apos ∪ Aneg) → ℝ) (_ : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
      (t_star : ℝ) (_ : IsLeast (critParamSet Apos Aneg c h) t_star),
      Set.Ici t_star = {t : ℝ | 0 < t ∧ (posZeroSet (viroSignomial Apos Aneg c h t)).Nonempty}) :=
  fun hall ↦ let ⟨hd, hn, hv, hc, hh, hl, _, _, _, _, hne⟩ :=
    example_thm_criterion_open_interval_erratum; hne (hall _ _ hd hn hv _ hc _ hh 1 hl).symm

end FaceSetEquivalence

end Papers.arxiv_2512_07373
