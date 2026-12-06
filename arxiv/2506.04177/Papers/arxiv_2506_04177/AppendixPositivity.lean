module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Debarre, Chen Jiang, "Numerical
   invariants of hyper-Kähler manifolds", arXiv:2506.04177v1, https://arxiv.org/abs/2506.04177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.Hyperkahler.CharacteristicSystem
public import Papers.arxiv_2506_04177.Symmetry

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity of the Huybrechts--Riemann--Roch Polynomial (Appendix A)

This module formalizes Appendix A (by Chen Jiang) of Debarre--Jiang (`arXiv:2506.04177v1`,
`\label{secapp}`):
- **Square-root Todd convolution and symplectic wedge-to-sum conversion**:
  $\mathrm{td}_{2m}(X) = \sum_{i=0}^m \mathrm{td}_{2i}^{1/2}(X) \wedge
  \mathrm{td}_{2(m-i)}^{1/2}(X)$ for $m \le n$, and conversion between
  $\int_X \mathrm{td}_{2m}(\sigma \wedge \bar\sigma)^{n-m}$ and
  $\int_X \mathrm{td}_{2m}(\sigma + \bar\sigma)^{2n-2m}$.
- **Lemma A.2 (`\label{lem C independent}`)**: rationality, nonnegativity, deformation invariance,
  and independence of the holomorphic symplectic form $\sigma$ for Jiang's invariants
  $C_k(X) = \lambda_\sigma^{-(n-2k)} \int_X \mathrm{tp}_{2k}(X, \sigma)^2
  (\sigma \wedge \bar\sigma)^{n-2k}$.
- **Proposition A.1 (`\label{propa1}`, `\eqref{eq Q=sum Q}`)**: for $\dim_{\mathbb{C}} X = 2n > 2$,
  there exist nonnegative rational numbers $b_0, \dots, b_{\lfloor n/2 \rfloor} \in \mathbb{Q}$
  with $b_0 = A_X = \int_X \mathrm{td}^{1/2}(X) > 0$ and $b_1 > 0$ such that
  $$Q_{RR, X}(T) = \sum_{i=0}^{\lfloor n/2 \rfloor} b_i \, Q_{n - 2i}(T),$$
  together with strict positivity of all coefficients of $Q_{RR, X}$ and $P_{RR, X}$ in degrees
  $\le n$ and the Appendix A derivation of the involution symmetry
  $Q_{RR, X}(-T - 4) = (-1)^n Q_{RR, X}(T)$.
-/

public section

namespace Papers.arxiv_2506_04177

open ComplexManifold PaperLib PaperLib.ComplexManifold Module Polynomial TauCeti
open scoped ContDiff DirectSum Manifold TauCeti.ComplexManifold TensorProduct

/-! ### 1. Square-root Todd convolution and symplectic Todd conversion -/

section ToddConvolution

private theorem directSum_of_cast4 {A : ℕ → Type*} [∀ d, AddCommMonoid (A d)]
    {a b : ℕ} (hab : a = b) (x : A a) :
    DirectSum.of A a x = DirectSum.of A b (hab ▸ x) := by
  cases hab; rfl

private theorem commute_of_four {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (η : deRhamCohomology 𝓘(ℝ, E) X 4) (r d : ℕ) (y : deRhamCohomology 𝓘(ℝ, E) X d) :
    Commute ((DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) 4 η) ^ r)
      (DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) d y) := by
  refine Commute.pow_left ?_ r
  rw [Commute, SemiconjBy, deRhamAlgebra.of_mul_of_comm,
    show (-1 : ℝ) ^ (4 * d) = 1 by rw [pow_mul]; norm_num, one_smul]

section GradedFiltration

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

private noncomputable def evenFourAbove (k : ℕ) : Submodule ℝ (deRhamAlgebra 𝓘(ℝ, E) X) :=
  Submodule.span ℝ {z | ∃ (q : ℕ) (_ : k ≤ q) (y : deRhamCohomology 𝓘(ℝ, E) X (4 * q)),
    z = DirectSum.of _ (4 * q) y}

private theorem evenFourAbove_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    evenFourAbove (E := E) (X := X) k₂ ≤ evenFourAbove k₁ :=
  Submodule.span_mono fun _ ⟨q, hq, y, hz⟩ ↦ ⟨q, hk.trans hq, y, hz⟩

private theorem one_mem_evenFourAbove_zero :
    (1 : deRhamAlgebra 𝓘(ℝ, E) X) ∈ evenFourAbove (E := E) (X := X) 0 :=
  Submodule.subset_span ⟨0, le_rfl, deRhamCohomology.const 𝓘(ℝ, E) X 1, rfl⟩

private theorem mul_mem_evenFourAbove {a b : deRhamAlgebra 𝓘(ℝ, E) X} {k₁ k₂ : ℕ}
    (ha : a ∈ evenFourAbove (E := E) (X := X) k₁)
    (hb : b ∈ evenFourAbove (E := E) (X := X) k₂) :
    a * b ∈ evenFourAbove (E := E) (X := X) (k₁ + k₂) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q₁, hq₁, y₁, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨q₂, hq₂, y₂, rfl⟩ := hz
      have hdeg : 4 * q₁ + 4 * q₂ = 4 * (q₁ + q₂) := by ring
      rw [DirectSum.of_mul_of, directSum_of_cast4 hdeg]
      exact Submodule.subset_span ⟨q₁ + q₂, add_le_add hq₁ hq₂, _, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r ih

private theorem pow_mem_evenFourAbove {a : deRhamAlgebra 𝓘(ℝ, E) X}
    (ha : a ∈ evenFourAbove (E := E) (X := X) 1) (p : ℕ) :
    a ^ p ∈ evenFourAbove (E := E) (X := X) p := by
  induction p with
  | zero => rw [pow_zero]; exact one_mem_evenFourAbove_zero
  | succ p ih => rw [pow_succ]; exact mul_mem_evenFourAbove ih ha

private theorem toddTotalSum_mem_evenFourAbove_one (n : ℕ)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    toddTotalSum E X n chEven ∈ evenFourAbove (E := E) (X := X) 1 := by
  rw [toddTotalSum_def]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨k, (Finset.mem_Icc.mp hk).1, chEven k, rfl⟩

private theorem truncatedExp_toddScaled_mem_evenFourAbove_zero (N n : ℕ) (s : ℝ)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    truncatedExp N (s • toddTotalSum E X n chEven) ∈ evenFourAbove (E := E) (X := X) 0 := by
  rw [truncatedExp_def]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
  exact evenFourAbove_mono (Nat.zero_le p)
    (pow_mem_evenFourAbove
      (Submodule.smul_mem _ s (toddTotalSum_mem_evenFourAbove_one n chEven)) p)

private theorem component_eq_zero_of_mem_evenFourAbove {k d : ℕ} {z : deRhamAlgebra 𝓘(ℝ, E) X}
    (hz : z ∈ evenFourAbove (E := E) (X := X) k) (hd : d < 4 * k) :
    DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) d z = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, y, rfl⟩ := hx
    rw [← DirectSum.lof_eq_of ℝ, DirectSum.component.of]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul r _ _ ih => simp [ih]

private noncomputable def truncFour (N : ℕ) :
    deRhamAlgebra 𝓘(ℝ, E) X →ₗ[ℝ] deRhamAlgebra 𝓘(ℝ, E) X :=
  ∑ q ∈ Finset.range (N + 1),
    (DirectSum.lof ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * q)).comp
      (DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * q))

private theorem truncFour_apply (N : ℕ) (z : deRhamAlgebra 𝓘(ℝ, E) X) :
    truncFour (E := E) (X := X) N z =
      ∑ q ∈ Finset.range (N + 1),
        DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) (4 * q)
          (DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * q) z) := by
  simp [truncFour, DirectSum.lof_eq_of]

private theorem sub_truncFour_mem_evenFourAbove (N : ℕ) {z : deRhamAlgebra 𝓘(ℝ, E) X}
    (hz : z ∈ evenFourAbove (E := E) (X := X) 0) :
    z - truncFour (E := E) (X := X) N z ∈ evenFourAbove (E := E) (X := X) (N + 1) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, _, y, rfl⟩ := hx
    by_cases hq : q ≤ N
    · have htr : truncFour (E := E) (X := X) N (DirectSum.of _ (4 * q) y) =
          DirectSum.of _ (4 * q) y := by
        rw [truncFour_apply, Finset.sum_eq_single q]
        · simp only [← DirectSum.lof_eq_of ℝ]
          rw [DirectSum.component.lof_self]
        · intro j _ hjq
          simp only [← DirectSum.lof_eq_of ℝ]
          rw [DirectSum.component.of, dite_eq_right_iff.mpr (by omega), map_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)) hmem
      rw [htr, sub_self]
      exact Submodule.zero_mem _
    · have htr : truncFour (E := E) (X := X) N (DirectSum.of _ (4 * q) y) = 0 := by
        rw [truncFour_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [← DirectSum.lof_eq_of ℝ]
        rw [DirectSum.component.of, dite_eq_right_iff.mpr (by omega), map_zero]
      rw [htr, sub_zero]
      exact Submodule.subset_span ⟨q, by omega, y, rfl⟩
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul r x _ ih =>
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ r ih

end GradedFiltration

/-- Convolution identity $\mathrm{td}_{2m}(X) = \sum_{i=0}^m \mathrm{td}_{2i}^{1/2}(X) \wedge
\mathrm{td}_{2(m-i)}^{1/2}(X)$ in `deRhamAlgebra` for $m \le n$. -/
theorem of_toddEvenOfCh_eq_sum_toddHalfEvenOfCh (E X : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    {n m : ℕ} (hm : m ≤ n) (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)) :
    DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) (4 * m) (toddEvenOfCh E X n chEven m) =
      ∑ i ∈ Finset.range (m + 1),
        DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X n chEven i) *
          DirectSum.of _ (4 * (m - i)) (toddHalfEvenOfCh E X n chEven (m - i)) := by
  let u : deRhamAlgebra 𝓘(ℝ, E) X := (1 / 2 : ℝ) • toddTotalSum E X n chEven
  let comp4m := DirectSum.component ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * m)
  have hu_mem : u ∈ evenFourAbove (E := E) (X := X) 1 :=
    Submodule.smul_mem _ (1 / 2) (toddTotalSum_mem_evenFourAbove_one n chEven)
  have hu_add : toddTotalSum E X n chEven = u + u := by
    simp only [u, ← add_smul]; norm_num
  have hsplit : toddEvenOfCh E X n chEven m =
      comp4m (truncatedExp (2 * n) u * truncatedExp (2 * n) u) := by
    rw [toddEvenOfCh_def, hu_add]
    refine linearMap_truncatedExp_add_of_vanish comp4m (2 * n) (Commute.refl u) fun i j hij ↦ ?_
    rw [← pow_add]
    exact component_eq_zero_of_mem_evenFourAbove (pow_mem_evenFourAbove hu_mem (i + j)) (by omega)
  let H := truncatedExp (2 * n) u
  let S := truncFour (E := E) (X := X) n H
  let R := H - S
  have hH0 : H ∈ evenFourAbove (E := E) (X := X) 0 :=
    truncatedExp_toddScaled_mem_evenFourAbove_zero (2 * n) n (1 / 2) chEven
  have hR_mem : R ∈ evenFourAbove (E := E) (X := X) (n + 1) :=
    sub_truncFour_mem_evenFourAbove n hH0
  have hS_eq : S = ∑ i ∈ Finset.range (n + 1),
      DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X n chEven i) := by
    dsimp only [S]
    rw [truncFour_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [toddHalfEvenOfCh_def]
  have hS_mem : S ∈ evenFourAbove (E := E) (X := X) 0 := by
    rw [hS_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, Nat.zero_le i, _, rfl⟩
  have htail_mem : S * R + R * S + R * R ∈ evenFourAbove (E := E) (X := X) (n + 1) := by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · simpa only [zero_add] using mul_mem_evenFourAbove hS_mem hR_mem
    · simpa only [add_zero] using mul_mem_evenFourAbove hR_mem hS_mem
    · exact evenFourAbove_mono (by omega : n + 1 ≤ (n + 1) + (n + 1))
        (mul_mem_evenFourAbove hR_mem hR_mem)
  have hHH : H * H = S * S + (S * R + R * S + R * R) := by
    have hH : H = S + R := (add_sub_cancel S H).symm
    conv_lhs => rw [hH]
    noncomm_ring
  have hcomp_eq : comp4m (H * H) = comp4m (S * S) := by
    rw [hHH, map_add, component_eq_zero_of_mem_evenFourAbove htail_mem (by omega), add_zero]
  rw [hsplit, hcomp_eq, hS_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← DirectSum.lof_eq_of ℝ, map_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      DirectSum.lof ℝ ℕ (deRhamCohomology 𝓘(ℝ, E) X) (4 * m)
        (comp4m (∑ j ∈ Finset.range (n + 1),
          DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X n chEven i) *
            DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X n chEven j))) =
        if i ≤ m then
          DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X n chEven i) *
            DirectSum.of _ (4 * (m - i)) (toddHalfEvenOfCh E X n chEven (m - i))
        else 0 := by
    intro i hi
    rw [map_sum, map_sum]
    split_ifs with him
    · rw [Finset.sum_eq_single (m - i)]
      · have hdeg : 4 * i + 4 * (m - i) = 4 * m := by omega
        rw [DirectSum.of_mul_of, directSum_of_cast4 hdeg, ← DirectSum.lof_eq_of ℝ,
          DirectSum.component.lof_self, DirectSum.lof_eq_of]
      · intro j _ hjne
        have hdeg : 4 * i + 4 * j = 4 * (i + j) := by ring
        rw [DirectSum.of_mul_of, directSum_of_cast4 hdeg, ← DirectSum.lof_eq_of ℝ,
          DirectSum.component.of, dite_eq_right_iff.mpr (by omega), map_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega : m - i < n + 1)) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hdeg : 4 * i + 4 * j = 4 * (i + j) := by ring
      rw [DirectSum.of_mul_of, directSum_of_cast4 hdeg, ← DirectSum.lof_eq_of ℝ,
        DirectSum.component.of, dite_eq_right_iff.mpr (by omega), map_zero]
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hm)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp hi) h
  · intro i _ him
    rw [Finset.mem_range, not_lt] at him
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Symplectic wedge-to-sum conversion for even Todd classes:
$\int_X \mathrm{td}_{2m}(\sigma \wedge \bar\sigma)^{n-m} = \frac{(n-m)!^2}{(2(n-m))!}
\int_X \mathrm{td}_{2m}(\sigma + \bar\sigma)^{2(n-m)}$. -/
theorem toddEven_symplectic_wedge_conversion {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ)
    {m : ℕ} (hm : m ≤ hyperkahlerHalfDim E)
    (hconv : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j)))) :
    let n := hyperkahlerHalfDim E
    deRhamAlgebraTopIntegral E X
      (DirectSum.of _ (4 * m) (toddEvenOfCh E X n chEven m) *
       (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^ (n - m)) =
      (((n - m).factorial : ℝ) ^ 2 / ((2 * (n - m)).factorial : ℝ)) *
        deRhamAlgebraTopIntegral E X
          (DirectSum.of _ (4 * m) (toddEvenOfCh E X n chEven m) *
           (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * (n - m))) := by
  intro n
  rw [of_toddEvenOfCh_eq_sum_toddHalfEvenOfCh E X hm chEven, Finset.sum_mul, Finset.sum_mul,
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have him : i ≤ m := Nat.lt_succ_iff.mp hi
  have hsub : n - i - (m - i) = n - m := by omega
  have hij : i + (m - i) ≤ n := by omega
  have hconv' := hconv i (m - i) hij
  simpa only [n, hsub] using hconv'

end ToddConvolution

/-! ### 2. Lemma A.2 (`\label{lem C independent}`): deformation invariance of $C_k(X)$ -/

section LemmaA2

private def jiangTpRatCoeff (n k i : ℕ) : ℚ :=
  (-1 : ℚ) ^ (k - i) * ((n - 2 * k + 1).factorial : ℚ) /
    (((k - i).factorial : ℚ) * ((n - k - i + 1).factorial : ℚ))

private theorem jiangTpRealCoeff_eq (n k i : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (((n - 2 * k + 1).factorial : ℝ) /
      ((-lam) ^ (k - i) * ((k - i).factorial : ℝ) * ((n - k - i + 1).factorial : ℝ))) =
      (jiangTpRatCoeff n k i : ℝ) / lam ^ (k - i) := by
  have hneg : (-lam) ^ (k - i) = (-1 : ℝ) ^ (k - i) * lam ^ (k - i) := by
    rw [← neg_one_mul lam, mul_pow]
  have h2 : lam ^ (k - i) ≠ 0 := pow_ne_zero _ hlam
  have h3 : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : ((n - k - i + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rcases Nat.even_or_odd (k - i) with hev | hodd
  · rw [hneg, jiangTpRatCoeff]
    push_cast
    rw [hev.neg_one_pow, one_mul, one_mul]
    field_simp
  · rw [hneg, jiangTpRatCoeff]
    push_cast
    rw [hodd.neg_one_pow]
    field_simp

private theorem jiangInvariantC_eq_double_sum {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ)
    {k : ℕ} (hk : k ≤ hyperkahlerHalfDim E / 2)
    (hlam_pos : 0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j)))) :
    let n := hyperkahlerHalfDim E
    let lam := nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)
    jiangInvariantC E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam k =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (jiangTpRatCoeff n k i : ℝ) * (jiangTpRatCoeff n k j : ℝ) *
          (((n - i - j).factorial : ℝ) ^ 2 / ((2 * (n - i - j)).factorial : ℝ)) *
          (deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X n chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X n chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * (n - i - j))) /
            lam ^ (n - i - j)) := by
  intro n lam
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  let ω4 := DirectSum.of (deRhamCohomology 𝓘(ℝ, E) X) 4 (symplecticWedgeConjClass σ hσ.isClosed)
  let th := toddHalfEvenOfCh E X n chEven
  rw [jiangInvariantC_def, of_jiangTpClass, sq, Finset.sum_mul, Finset.sum_mul, map_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hik : i ≤ k := Nat.lt_succ_iff.mp hi
  have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
  have hij_le : i + j ≤ n := by omega
  have hexp_sum : (k - i) + (k - j) + (n - 2 * k) = n - i - j := by omega
  rw [jiangTpRealCoeff_eq n k i hlam_ne, jiangTpRealCoeff_eq n k j hlam_ne]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, smul_smul, map_smul, smul_eq_mul]
  have hprod : (DirectSum.of _ (4 * i) (th i) * ω4 ^ (k - i)) *
      (DirectSum.of _ (4 * j) (th j) * ω4 ^ (k - j)) * ω4 ^ (n - 2 * k) =
      DirectSum.of _ (4 * i) (th i) * DirectSum.of _ (4 * j) (th j) * ω4 ^ (n - i - j) := by
    have hcomm := (commute_of_four (symplecticWedgeConjClass σ hσ.isClosed) (k - i)
      (4 * j) (th j)).eq
    calc (DirectSum.of _ (4 * i) (th i) * ω4 ^ (k - i)) *
            (DirectSum.of _ (4 * j) (th j) * ω4 ^ (k - j)) * ω4 ^ (n - 2 * k)
        = DirectSum.of _ (4 * i) (th i) * (ω4 ^ (k - i) * DirectSum.of _ (4 * j) (th j)) *
            ω4 ^ (k - j) * ω4 ^ (n - 2 * k) := by simp only [mul_assoc]
      _ = DirectSum.of _ (4 * i) (th i) * (DirectSum.of _ (4 * j) (th j) * ω4 ^ (k - i)) *
            ω4 ^ (k - j) * ω4 ^ (n - 2 * k) := by rw [hcomm]
      _ = DirectSum.of _ (4 * i) (th i) * DirectSum.of _ (4 * j) (th j) *
            (ω4 ^ (k - i) * ω4 ^ (k - j) * ω4 ^ (n - 2 * k)) := by simp only [mul_assoc]
      _ = DirectSum.of _ (4 * i) (th i) * DirectSum.of _ (4 * j) (th j) *
            ω4 ^ ((k - i) + (k - j) + (n - 2 * k)) := by rw [← pow_add, ← pow_add]
      _ = DirectSum.of _ (4 * i) (th i) * DirectSum.of _ (4 * j) (th j) *
            ω4 ^ (n - i - j) := by rw [hexp_sum]
  rw [hprod, hconv i j hij_le]
  have hpow_lam : lam ^ (k - i) * lam ^ (k - j) * lam ^ (n - 2 * k) = lam ^ (n - i - j) := by
    rw [← pow_add, ← pow_add, hexp_sum]
  have hli : lam ^ (k - i) ≠ 0 := pow_ne_zero _ hlam_ne
  have hlj : lam ^ (k - j) ≠ 0 := pow_ne_zero _ hlam_ne
  have hl2k : lam ^ (n - 2 * k) ≠ 0 := pow_ne_zero _ hlam_ne
  have hlnij : lam ^ (n - i - j) ≠ 0 := pow_ne_zero _ hlam_ne
  set I := deRhamAlgebraTopIntegral E X
    (DirectSum.of _ (4 * i) (th i) * DirectSum.of _ (4 * j) (th j) *
      (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * (n - i - j)))
  set F := ((n - i - j).factorial : ℝ) ^ 2 / ((2 * (n - i - j)).factorial : ℝ)
  calc (jiangTpRatCoeff n k i : ℝ) / lam ^ (k - i) *
          ((jiangTpRatCoeff n k j : ℝ) / lam ^ (k - j)) * (F * I) / lam ^ (n - 2 * k)
      = (jiangTpRatCoeff n k i : ℝ) * (jiangTpRatCoeff n k j : ℝ) * F *
          (I / (lam ^ (k - i) * lam ^ (k - j) * lam ^ (n - 2 * k))) := by
        field_simp
    _ = (jiangTpRatCoeff n k i : ℝ) * (jiangTpRatCoeff n k j : ℝ) * F *
          (I / lam ^ (n - i - j)) := by rw [hpow_lam]

private theorem jiangInvariantC_eq_rat_const {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    {k : ℕ} (hk : k ≤ hyperkahlerHalfDim E / 2)
    (hlam_pos : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (i j : ℕ),
      i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hfuj : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim E →
      ∃ D : ℚ, ∀ α : deRhamCohomology 𝓘(ℝ, E) X 2,
        deRhamAlgebraTopIntegral E X
          (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
           DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
           (DirectSum.of _ 2 α) ^ (2 * (hyperkahlerHalfDim E - i - j))) =
          (D : ℝ) * (nieperWisskirchenQuotient E X c₂ α) ^ (hyperkahlerHalfDim E - i - j)) :
    ∃ Ck : ℚ, ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      jiangInvariantC E X (hyperkahlerHalfDim E)
        (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven)
        σ hσ.isClosed
        (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) k = (Ck : ℝ) := by
  classical
  set n := hyperkahlerHalfDim E
  let D : ℕ → ℕ → ℚ := fun i j ↦ if hij : i + j ≤ n then (hfuj i j hij).choose else 0
  let Ck : ℚ := ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
    jiangTpRatCoeff n k i * jiangTpRatCoeff n k j *
      (((n - i - j).factorial : ℚ) ^ 2 / ((2 * (n - i - j)).factorial : ℚ)) * D i j
  refine ⟨Ck, fun σ hσ ↦ ?_⟩
  rw [jiangInvariantC_eq_double_sum c₂ chEven σ hσ hk (hlam_pos σ hσ) (hconv σ hσ)]
  simp only [Ck, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hi hj
  have hij : i + j ≤ n := by omega
  have hD_eq : D i j = (hfuj i j hij).choose := by simp only [D, hij, ↓reduceDIte]
  have hD_spec := (hfuj i j hij).choose_spec (symplecticRealSumClass σ hσ.isClosed)
  have hlam_pow_ne : (nieperWisskirchenQuotient E X c₂
      (symplecticRealSumClass σ hσ.isClosed)) ^ (n - i - j) ≠ 0 :=
    pow_ne_zero _ (hlam_pos σ hσ).ne'
  have hquot : deRhamAlgebraTopIntegral E X
      (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X n chEven i) *
       DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X n chEven j) *
       (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * (n - i - j))) /
      (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) ^ (n - i - j) =
      (D i j : ℝ) := by
    rw [hD_eq, hD_spec, mul_div_cancel_right₀ _ hlam_pow_ne]
  rw [hquot]

/-- **Lemma A.2 (`\label{lem C independent}`)**: given deformation-invariant characteristic data
`(c₂, chEven)` satisfying Huybrechts' generalized Fujiki relation (`[H2, Cor. 23.17]`) for
$\mathrm{td}_{2i}^{1/2} \wedge \mathrm{td}_{2j}^{1/2}$, symplectic wedge-to-sum conversion,
positivity of $\lambda(\sigma' + \bar{\sigma}')$, and Jiang's nonnegativity of
$\int_X \mathrm{tp}_{2k}^2 (\sigma \wedge \bar\sigma)^{n - 2k}$, for every
$0 \le k \le \lfloor n / 2 \rfloor$ there exists a nonnegative rational constant
$C_k \in \mathbb{Q}$ that equals $\lambda_{\sigma'}^{-(n - 2k)} \int_{X'}
\mathrm{tp}_{2k}(X', \sigma')^2 (\sigma' \wedge \bar\sigma')^{n - 2k}$ simultaneously for every
deformation-equivalent compact hyper-Kähler manifold $M'$ and every holomorphic symplectic form
$\sigma'$ on $M'$. -/
theorem jiangInvariantC_deformationInvariant_and_independent_of_symplectic
    (M : CompactComplexManifold.{0}) (h : IsCompactHyperkahler M.E M.X)
    (c₂ : (M' : CompactComplexManifold.{0}) → IsCompactHyperkahler M'.E M'.X →
      deRhamCohomology 𝓘(ℝ, M'.E) M'.X 4)
    (chEven : (M' : CompactComplexManifold.{0}) → IsCompactHyperkahler M'.E M'.X →
      (k : ℕ) → deRhamCohomology 𝓘(ℝ, M'.E) M'.X (4 * k))
    {k : ℕ} (hk : k ≤ hyperkahlerHalfDim M.E / 2)
    (hdim_def : ∀ (M' : CompactComplexManifold.{0}) (_ : IsCompactHyperkahler M'.E M'.X),
      IsDeformationEquivalent M M' → hyperkahlerHalfDim M'.E = hyperkahlerHalfDim M.E)
    (hlam_pos : ∀ (M' : CompactComplexManifold.{0}) (h' : IsCompactHyperkahler M'.E M'.X),
      IsDeformationEquivalent M M' →
      ∀ (σ' : HolomorphicTwoForm M'.E M'.X) (hσ' : IsHolomorphicSymplectic σ'),
        0 < nieperWisskirchenQuotient M'.E M'.X (c₂ M' h')
          (symplecticRealSumClass σ' hσ'.isClosed))
    (hconv : ∀ (M' : CompactComplexManifold.{0}) (h' : IsCompactHyperkahler M'.E M'.X),
      IsDeformationEquivalent M M' →
      ∀ (σ' : HolomorphicTwoForm M'.E M'.X) (hσ' : IsHolomorphicSymplectic σ') (i j : ℕ),
        i + j ≤ hyperkahlerHalfDim M'.E →
        deRhamAlgebraTopIntegral M'.E M'.X
          (DirectSum.of _ (4 * i)
            (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h') i) *
           DirectSum.of _ (4 * j)
            (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h') j) *
           (DirectSum.of _ 4 (symplecticWedgeConjClass σ' hσ'.isClosed)) ^
             (hyperkahlerHalfDim M'.E - i - j)) =
          (((hyperkahlerHalfDim M'.E - i - j).factorial : ℝ) ^ 2 /
            ((2 * (hyperkahlerHalfDim M'.E - i - j)).factorial : ℝ)) *
            deRhamAlgebraTopIntegral M'.E M'.X
              (DirectSum.of _ (4 * i)
                (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h') i) *
               DirectSum.of _ (4 * j)
                (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h') j) *
               (DirectSum.of _ 2 (symplecticRealSumClass σ' hσ'.isClosed)) ^
                 (2 * (hyperkahlerHalfDim M'.E - i - j))))
    (hfuj : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim M.E →
      ∃ D : ℚ, ∀ (M' : CompactComplexManifold.{0}) (h' : IsCompactHyperkahler M'.E M'.X),
        IsDeformationEquivalent M M' →
        ∀ α : deRhamCohomology 𝓘(ℝ, M'.E) M'.X 2,
          deRhamAlgebraTopIntegral M'.E M'.X
            (DirectSum.of _ (4 * i)
              (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h') i) *
             DirectSum.of _ (4 * j)
              (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h') j) *
             (DirectSum.of _ 2 α) ^ (2 * (hyperkahlerHalfDim M'.E - i - j))) =
            (D : ℝ) * (nieperWisskirchenQuotient M'.E M'.X (c₂ M' h') α) ^
              (hyperkahlerHalfDim M'.E - i - j))
    (hnonneg : ∀ (σ : HolomorphicTwoForm M.E M.X) (hσ : IsHolomorphicSymplectic σ),
      0 ≤ deRhamAlgebraTopIntegral M.E M.X
        ((DirectSum.of _ (4 * k)
          (jiangTpClass M.E M.X (hyperkahlerHalfDim M.E)
            (toddHalfEvenOfCh M.E M.X (hyperkahlerHalfDim M.E) (chEven M h)) σ hσ.isClosed
            (nieperWisskirchenQuotient M.E M.X (c₂ M h)
              (symplecticRealSumClass σ hσ.isClosed)) k)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim M.E - 2 * k))) :
    ∃ Ck : ℚ, 0 ≤ Ck ∧
      ∀ (M' : CompactComplexManifold.{0}) (h' : IsCompactHyperkahler M'.E M'.X),
        IsDeformationEquivalent M M' →
        ∀ (σ' : HolomorphicTwoForm M'.E M'.X) (hσ' : IsHolomorphicSymplectic σ'),
          jiangInvariantC M'.E M'.X (hyperkahlerHalfDim M'.E)
            (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h'))
            σ' hσ'.isClosed
            (nieperWisskirchenQuotient M'.E M'.X (c₂ M' h')
              (symplecticRealSumClass σ' hσ'.isClosed)) k = (Ck : ℝ) := by
  classical
  set n := hyperkahlerHalfDim M.E
  let D : ℕ → ℕ → ℚ := fun i j ↦
    if hij : i + j ≤ n then (hfuj i j hij).choose else 0
  let Ck : ℚ := ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
    jiangTpRatCoeff n k i * jiangTpRatCoeff n k j *
      (((n - i - j).factorial : ℚ) ^ 2 / ((2 * (n - i - j)).factorial : ℚ)) * D i j
  have hval : ∀ (M' : CompactComplexManifold.{0}) (h' : IsCompactHyperkahler M'.E M'.X),
      IsDeformationEquivalent M M' →
      ∀ (σ' : HolomorphicTwoForm M'.E M'.X) (hσ' : IsHolomorphicSymplectic σ'),
        jiangInvariantC M'.E M'.X (hyperkahlerHalfDim M'.E)
          (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h'))
          σ' hσ'.isClosed
          (nieperWisskirchenQuotient M'.E M'.X (c₂ M' h')
            (symplecticRealSumClass σ' hσ'.isClosed)) k = (Ck : ℝ) := by
    intro M' h' hdef σ' hσ'
    have hn' : hyperkahlerHalfDim M'.E = n := hdim_def M' h' hdef
    have hk' : k ≤ hyperkahlerHalfDim M'.E / 2 := hn' ▸ hk
    rw [jiangInvariantC_eq_double_sum (c₂ M' h') (chEven M' h') σ' hσ' hk'
      (hlam_pos M' h' hdef σ' hσ') (hconv M' h' hdef σ' hσ')]
    simp only [Ck, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hi hj
    have hij : i + j ≤ n := by omega
    have hD_eq : D i j = (hfuj i j hij).choose := by
      simp only [D, hij, ↓reduceDIte]
    have hD_spec := (hfuj i j hij).choose_spec M' h' hdef
      (symplecticRealSumClass σ' hσ'.isClosed)
    have hlam_pow_ne : (nieperWisskirchenQuotient M'.E M'.X
        (c₂ M' h') (symplecticRealSumClass σ' hσ'.isClosed)) ^
          (hyperkahlerHalfDim M'.E - i - j) ≠ 0 :=
      pow_ne_zero _ (hlam_pos M' h' hdef σ' hσ').ne'
    have hquot : deRhamAlgebraTopIntegral M'.E M'.X
        (DirectSum.of _ (4 * i)
          (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h') i) *
         DirectSum.of _ (4 * j)
          (toddHalfEvenOfCh M'.E M'.X (hyperkahlerHalfDim M'.E) (chEven M' h') j) *
         (DirectSum.of _ 2 (symplecticRealSumClass σ' hσ'.isClosed)) ^
           (2 * (hyperkahlerHalfDim M'.E - i - j))) /
        (nieperWisskirchenQuotient M'.E M'.X
          (c₂ M' h') (symplecticRealSumClass σ' hσ'.isClosed)) ^
            (hyperkahlerHalfDim M'.E - i - j) = (D i j : ℝ) := by
      rw [hD_eq, hD_spec, mul_div_cancel_right₀ _ hlam_pow_ne]
    rw [hquot, hn']
  refine ⟨Ck, ?_, hval⟩
  obtain ⟨σ₀, hσ₀, -⟩ := h.exists_holomorphicSymplectic
  have heq₀ := hval M h (IsDeformationEquivalent.refl M) σ₀ hσ₀
  have hnonneg₀ : 0 ≤ jiangInvariantC M.E M.X (hyperkahlerHalfDim M.E)
      (toddHalfEvenOfCh M.E M.X (hyperkahlerHalfDim M.E) (chEven M h))
      σ₀ hσ₀.isClosed
      (nieperWisskirchenQuotient M.E M.X (c₂ M h)
        (symplecticRealSumClass σ₀ hσ₀.isClosed)) k := by
    rw [jiangInvariantC_def]
    exact div_nonneg (hnonneg σ₀ hσ₀)
      (pow_nonneg (hlam_pos M h (IsDeformationEquivalent.refl M) σ₀ hσ₀).le _)
  rw [heq₀] at hnonneg₀
  exact_mod_cast hnonneg₀

/-- Direct consequence of Lemma A.2: on a fixed compact hyper-Kähler manifold, `jiangInvariantC`
takes the same value for any two holomorphic symplectic forms $\sigma_1, \sigma_2$. -/
theorem jiangInvariantC_independent_of_symplectic
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    {k : ℕ} (hk : k ≤ hyperkahlerHalfDim E / 2)
    (hlam_pos : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (i j : ℕ),
      i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hfuj : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim E →
      ∃ D : ℚ, ∀ α : deRhamCohomology 𝓘(ℝ, E) X 2,
        deRhamAlgebraTopIntegral E X
          (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
           DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
           (DirectSum.of _ 2 α) ^ (2 * (hyperkahlerHalfDim E - i - j))) =
          (D : ℝ) * (nieperWisskirchenQuotient E X c₂ α) ^ (hyperkahlerHalfDim E - i - j))
    (σ₁ σ₂ : HolomorphicTwoForm E X)
    (hσ₁ : IsHolomorphicSymplectic σ₁) (hσ₂ : IsHolomorphicSymplectic σ₂) :
    jiangInvariantC E X (hyperkahlerHalfDim E)
      (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven)
      σ₁ hσ₁.isClosed
      (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ₁ hσ₁.isClosed)) k =
    jiangInvariantC E X (hyperkahlerHalfDim E)
      (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven)
      σ₂ hσ₂.isClosed
      (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ₂ hσ₂.isClosed)) k := by
  obtain ⟨Ck, hCk⟩ := jiangInvariantC_eq_rat_const c₂ chEven hk hlam_pos hconv hfuj
  rw [hCk σ₁ hσ₁, hCk σ₂ hσ₂]

end LemmaA2

/-! ### 3. Proposition A.1 (`\label{propa1}`): Chebyshev expansion and positivity of $Q_{RR, X}$ -/

section PropositionA1

private theorem qrr_eval_lam_eq_sum_toddEven {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (α : deRhamCohomology 𝓘(ℝ, E) X 2) :
    let n := hyperkahlerHalfDim E
    (Q_RR.map (algebraMap ℚ ℝ)).eval (nieperWisskirchenQuotient E X c₂ α) =
      ∑ m ∈ Finset.range (n + 1),
        ((2 * (n - m)).factorial : ℝ)⁻¹ *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * m) (toddEvenOfCh E X n chEven m) *
             (DirectSum.of _ 2 α) ^ (2 * (n - m))) := by
  intro n
  have h2n : 2 * n = finrank ℂ E := two_mul_hyperkahlerHalfDim_eq_finrank h
  rw [hc.qRR_eval_lam α, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
  rw [truncatedExp_def, Finset.mul_sum, map_sum, Finset.sum_eq_single (2 * (n - m))]
  · rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  · intro p _ hpne
    rw [Algebra.mul_smul_comm, map_smul, of_deRhamTwoPow, DirectSum.of_mul_of,
      deRhamAlgebraTopIntegral_of_ne E X (by omega), smul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega : 2 * (n - m) < 2 * finrank ℂ E + 1)) hmem

/-- Pointwise evaluation formula (`.tex:1235`): for any holomorphic symplectic form $\sigma$,
$Q_{RR, X}(\lambda_\sigma) = \sum_{i=0}^{\lfloor n/2 \rfloor} \frac{C_i}{(n - 2i)!^2}
Q_{n - 2i}(\lambda_\sigma)$. -/
theorem qrr_eval_lamSigma_eq_sum_chebyshevSecondShift {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ)
    (hlam_pos : 0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hexp : ∀ m : ℕ, m ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - m)) =
        ∑ i ∈ Finset.range (m / 2 + 1),
          (((hyperkahlerHalfDim E - m).factorial : ℝ) ^ 2 /
            ((nieperWisskirchenQuotient E X c₂
              (symplecticRealSumClass σ hσ.isClosed)) ^ (m - 2 * i) *
              ((hyperkahlerHalfDim E - 2 * i).factorial : ℝ) ^ 2)) *
            ((Nat.choose (2 * hyperkahlerHalfDim E - 2 * i - m + 1) (m - 2 * i) : ℕ) : ℝ) *
            deRhamAlgebraTopIntegral E X
              ((DirectSum.of _ (4 * i)
                (jiangTpClass E X (hyperkahlerHalfDim E)
                  (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
                  (nieperWisskirchenQuotient E X c₂
                    (symplecticRealSumClass σ hσ.isClosed)) i)) ^ 2 *
               (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
                 (hyperkahlerHalfDim E - 2 * i))) :
    let n := hyperkahlerHalfDim E
    let lam := nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)
    (Q_RR.map (algebraMap ℚ ℝ)).eval lam =
      ∑ i ∈ Finset.range (n / 2 + 1),
        (jiangInvariantC E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam i /
          ((n - 2 * i).factorial : ℝ) ^ 2) *
          (chebyshevSecondShift ℝ (n - 2 * i)).eval lam := by
  intro n lam
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  rw [qrr_eval_lam_eq_sum_toddEven hc (symplecticRealSumClass σ hσ.isClosed)]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ((2 * (n - m)).factorial : ℝ)⁻¹ *
        deRhamAlgebraTopIntegral E X
          (DirectSum.of _ (4 * m) (toddEvenOfCh E X n chEven m) *
           (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * (n - m))) =
      ∑ i ∈ Finset.range (m / 2 + 1),
        (jiangInvariantC E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam i /
          ((n - 2 * i).factorial : ℝ) ^ 2) *
          (((Nat.choose (2 * n - 2 * i - m + 1) (m - 2 * i) : ℕ) : ℝ) * lam ^ (n - m)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp hm
    have hconv_m := toddEven_symplectic_wedge_conversion chEven σ hσ hmn hconv
    have hexp_m := hexp m hmn
    dsimp only at hconv_m hexp_m
    rw [hconv_m] at hexp_m
    have hfac_nm : ((n - m).factorial : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hfac_2nm : ((2 * (n - m)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlhs : ((2 * (n - m)).factorial : ℝ)⁻¹ *
        deRhamAlgebraTopIntegral E X
          (DirectSum.of _ (4 * m) (toddEvenOfCh E X n chEven m) *
           (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * (n - m))) =
        ((((n - m).factorial : ℝ) ^ 2 / ((2 * (n - m)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * m) (toddEvenOfCh E X n chEven m) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^ (2 * (n - m)))) /
          ((n - m).factorial : ℝ) ^ 2 := by
      field_simp
    rw [hlhs, hexp_m, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi2 : 2 * i ≤ m := by omega
    have htp_eq : deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * i)
          (jiangTpClass E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam i)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^ (n - 2 * i)) =
        jiangInvariantC E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed lam i *
          lam ^ (n - 2 * i) := by
      rw [jiangInvariantC_def, div_mul_cancel₀ _ (pow_ne_zero _ hlam_ne)]
    have hpow_split : lam ^ (n - 2 * i) = lam ^ (m - 2 * i) * lam ^ (n - m) := by
      rw [← pow_add, show (m - 2 * i) + (n - m) = n - 2 * i by omega]
    have hfac_n2i : ((n - 2 * i).factorial : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hlam_m2i : lam ^ (m - 2 * i) ≠ 0 := pow_ne_zero _ hlam_ne
    rw [htp_eq, hpow_split]
    dsimp only [n, lam] at hfac_nm hfac_2nm hpow_split hfac_n2i hlam_m2i ⊢
    field_simp
  rw [Finset.sum_congr rfl hterm]
  simp_rw [eval_chebyshevSecondShift_eq_sum_sub, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - 2 * p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨m₁, i₁⟩ hp₁ ⟨m₂, i₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨rfl, hsub⟩
    have hsub' : m₁ - 2 * i₁ = m₂ - 2 * i₁ := eq_of_heq hsub
    have hm_eq : m₁ = m₂ := by omega
    rw [hm_eq]
  · intro ⟨i, q⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨2 * i + q, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      omega
  · intro ⟨m, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have htop : 2 * n - 2 * i - m + 1 = 2 * (n - 2 * i) - (m - 2 * i) + 1 := by omega
    have hexp' : n - m = n - 2 * i - (m - 2 * i) := by omega
    rw [htop, hexp']

private theorem propA1_qrr_eq_sum_chebyshevSecondShift_nonneg
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hlam_pos : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (i j : ℕ),
      i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hfuj : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim E →
      ∃ D : ℚ, ∀ α : deRhamCohomology 𝓘(ℝ, E) X 2,
        deRhamAlgebraTopIntegral E X
          (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
           DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
           (DirectSum.of _ 2 α) ^ (2 * (hyperkahlerHalfDim E - i - j))) =
          (D : ℝ) * (nieperWisskirchenQuotient E X c₂ α) ^ (hyperkahlerHalfDim E - i - j))
    (hnonneg : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (k : ℕ),
      k ≤ hyperkahlerHalfDim E / 2 →
      0 ≤ deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * k)
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) k)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2 * k)))
    (hexp : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (m : ℕ),
      m ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - m)) =
        ∑ i ∈ Finset.range (m / 2 + 1),
          (((hyperkahlerHalfDim E - m).factorial : ℝ) ^ 2 /
            ((nieperWisskirchenQuotient E X c₂
              (symplecticRealSumClass σ hσ.isClosed)) ^ (m - 2 * i) *
              ((hyperkahlerHalfDim E - 2 * i).factorial : ℝ) ^ 2)) *
            ((Nat.choose (2 * hyperkahlerHalfDim E - 2 * i - m + 1) (m - 2 * i) : ℕ) : ℝ) *
            deRhamAlgebraTopIntegral E X
              ((DirectSum.of _ (4 * i)
                (jiangTpClass E X (hyperkahlerHalfDim E)
                  (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
                  (nieperWisskirchenQuotient E X c₂
                    (symplecticRealSumClass σ hσ.isClosed)) i)) ^ 2 *
               (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
                 (hyperkahlerHalfDim E - 2 * i))) :
    let n := hyperkahlerHalfDim E
    ∃ b : ℕ → ℚ,
      (∀ i ≤ n / 2, 0 ≤ b i) ∧
        b 0 = A_X ∧
        0 < b 0 ∧
        (∀ i ≤ n / 2, ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
          (b i : ℝ) =
            jiangInvariantC E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed
              (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) i /
              ((n - 2 * i).factorial : ℝ) ^ 2) ∧
        Q_RR = ∑ i ∈ Finset.range (n / 2 + 1),
          Polynomial.C (b i) * chebyshevSecondShift ℚ (n - 2 * i) := by
  classical
  intro n
  let C : ℕ → ℚ := fun i ↦
    if hi : i ≤ n / 2 then
      (jiangInvariantC_eq_rat_const c₂ chEven hi hlam_pos hconv hfuj).choose
    else 0
  let b : ℕ → ℚ := fun i ↦ C i / ((n - 2 * i).factorial : ℚ) ^ 2
  have hb_formula : ∀ i ≤ n / 2, ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      (b i : ℝ) =
        jiangInvariantC E X n (toddHalfEvenOfCh E X n chEven) σ hσ.isClosed
          (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) i /
          ((n - 2 * i).factorial : ℝ) ^ 2 := by
    intro i hi σ hσ
    have hCi_eq : C i = (jiangInvariantC_eq_rat_const c₂ chEven hi hlam_pos hconv hfuj).choose := by
      simp only [C, hi, ↓reduceDIte]
    have hCi_spec :=
      (jiangInvariantC_eq_rat_const c₂ chEven hi hlam_pos hconv hfuj).choose_spec σ hσ
    simp only [b, hCi_eq, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, ← hCi_spec]
    rfl
  obtain ⟨σ₀, hσ₀, -⟩ := h.exists_holomorphicSymplectic
  let lam₀ := nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ₀ hσ₀.isClosed)
  have hlam₀_pos : 0 < lam₀ := hlam_pos σ₀ hσ₀
  have hb_nonneg : ∀ i ≤ n / 2, 0 ≤ b i := fun i hi ↦ by
    have hR : (0 : ℝ) ≤ (b i : ℝ) := by
      rw [hb_formula i hi σ₀ hσ₀, jiangInvariantC_def]
      exact div_nonneg (div_nonneg (hnonneg σ₀ hσ₀ i hi) (pow_nonneg hlam₀_pos.le _))
        (sq_nonneg _)
    exact_mod_cast hR
  let QR : ℚ[X] := ∑ i ∈ Finset.range (n / 2 + 1),
    Polynomial.C (b i) * chebyshevSecondShift ℚ (n - 2 * i)
  have hQ_eq : Q_RR = QR := by
    apply Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective (algebraMap ℚ ℝ))
    let f : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ 2 * lam₀
    have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦ by
      have hsq : ((m₁ : ℝ) + 1) ^ 2 = ((m₂ : ℝ) + 1) ^ 2 := mul_right_cancel₀ hlam₀_pos.ne' hm
      have hpos₁ : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
      have hpos₂ : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
      have heqR : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := by nlinarith
      exact_mod_cast add_right_cancel heqR
    have hinf : (f '' Set.univ).Infinite := Set.infinite_univ.image hf_inj.injOn
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun _ hx ↦ ?_)
    obtain ⟨m, -, rfl⟩ := hx
    let t : ℝ := (m : ℝ) + 1
    have ht_pos : 0 < t := by positivity
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    let σt : HolomorphicTwoForm E X := (t : ℂ) • σ₀
    have hσt : IsHolomorphicSymplectic σt := hσ₀.smul htC
    have hsum_smul : symplecticRealSumClass σt hσt.isClosed =
        t • symplecticRealSumClass σ₀ hσ₀.isClosed :=
      symplecticRealSumClass_smul_real t σ₀ hσ₀.isClosed
    have hlam_t : nieperWisskirchenQuotient E X c₂
        (symplecticRealSumClass σt hσt.isClosed) = f m := by
      rw [hsum_smul, hc.lam_smul]
    simp only [Set.mem_ofPred_eq]
    rw [← hlam_t, qrr_eval_lamSigma_eq_sum_chebyshevSecondShift hc σt hσt
      (hlam_pos σt hσt) (hconv σt hσt) (hexp σt hσt)]
    simp only [QR, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      chebyshevSecondShift_map, eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ n / 2 := Nat.lt_succ_iff.mp hi
    congr 1
    exact (hb_formula i hi_le σt hσt).symm
  have hb0_eq : b 0 = A_X := by
    have hcoeff := congrArg (·.coeff n) hQ_eq
    rw [qrrPoly_leadingCoeff hc] at hcoeff
    simp only [QR, finsetSum_coeff] at hcoeff
    rw [Finset.sum_eq_single 0] at hcoeff
    · simp only [Nat.mul_zero, Nat.sub_zero, coeff_C_mul, coeff_chebyshevSecondShift_self,
        mul_one] at hcoeff
      exact hcoeff.symm
    · intro i hi hi0
      rw [Finset.mem_range] at hi
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [natDegree_chebyshevSecondShift]
      omega
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem
  exact ⟨b, hb_nonneg, hb0_eq, hb0_eq ▸ hc.aX_pos, hb_formula, hQ_eq⟩

/-- **Proposition A.1 (`\label{propa1}`, `\eqref{eq Q=sum Q}`)**: on a compact hyper-Kähler
manifold of complex dimension $2n > 2$ (`1 < hyperkahlerHalfDim E`) equipped with a characteristic
package `hc` satisfying Huybrechts' generalized Fujiki relation (`[H2, Cor. 23.17]`) and Jiang's
symplectic $\mathrm{tp}_{2k}$ decomposition and positivity, there exist nonnegative rational
numbers $b_0, \dots, b_{\lfloor n / 2 \rfloor}$ with $b_0 = A_X = \int_X \mathrm{td}^{1/2}(X) > 0$
and $b_1 > 0$ such that
$$Q_{RR, X}(T) = \sum_{i=0}^{\lfloor n / 2 \rfloor} b_i \, Q_{n - 2i}(T).$$ -/
theorem propA1_qrr_eq_sum_chebyshevSecondShift
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hn : 1 < hyperkahlerHalfDim E)
    (hlam_pos : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (i j : ℕ),
      i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hfuj : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim E →
      ∃ D : ℚ, ∀ α : deRhamCohomology 𝓘(ℝ, E) X 2,
        deRhamAlgebraTopIntegral E X
          (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
           DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
           (DirectSum.of _ 2 α) ^ (2 * (hyperkahlerHalfDim E - i - j))) =
          (D : ℝ) * (nieperWisskirchenQuotient E X c₂ α) ^ (hyperkahlerHalfDim E - i - j))
    (hnonneg : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (k : ℕ),
      k ≤ hyperkahlerHalfDim E / 2 →
      0 ≤ deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * k)
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) k)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2 * k)))
    (hexp : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (m : ℕ),
      m ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - m)) =
        ∑ i ∈ Finset.range (m / 2 + 1),
          (((hyperkahlerHalfDim E - m).factorial : ℝ) ^ 2 /
            ((nieperWisskirchenQuotient E X c₂
              (symplecticRealSumClass σ hσ.isClosed)) ^ (m - 2 * i) *
              ((hyperkahlerHalfDim E - 2 * i).factorial : ℝ) ^ 2)) *
            ((Nat.choose (2 * hyperkahlerHalfDim E - 2 * i - m + 1) (m - 2 * i) : ℕ) : ℝ) *
            deRhamAlgebraTopIntegral E X
              ((DirectSum.of _ (4 * i)
                (jiangTpClass E X (hyperkahlerHalfDim E)
                  (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
                  (nieperWisskirchenQuotient E X c₂
                    (symplecticRealSumClass σ hσ.isClosed)) i)) ^ 2 *
               (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
                 (hyperkahlerHalfDim E - 2 * i)))
    (hpos1 : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ 4
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) 1)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2))) :
    let n := hyperkahlerHalfDim E
    ∃ b : ℕ → ℚ,
      (∀ i ≤ n / 2, 0 ≤ b i) ∧
        b 0 = A_X ∧
        0 < b 0 ∧
        0 < b 1 ∧
        Q_RR = ∑ i ∈ Finset.range (n / 2 + 1),
          Polynomial.C (b i) * chebyshevSecondShift ℚ (n - 2 * i) := by
  intro n
  obtain ⟨b, hb_nonneg, hb0_eq, hb0_pos, hb_formula, hQ_eq⟩ :=
    propA1_qrr_eq_sum_chebyshevSecondShift_nonneg hc hlam_pos hconv hfuj hnonneg hexp
  have hb1_pos : 0 < b 1 := by
    obtain ⟨σ₀, hσ₀, -⟩ := h.exists_holomorphicSymplectic
    have h1_le : 1 ≤ n / 2 := by omega
    have hR_pos : (0 : ℝ) < (b 1 : ℝ) := by
      rw [hb_formula 1 h1_le σ₀ hσ₀, jiangInvariantC_def]
      exact div_pos (div_pos (hpos1 σ₀ hσ₀) (pow_pos (hlam_pos σ₀ hσ₀) _))
        (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 2)
    exact_mod_cast hR_pos
  exact ⟨b, hb_nonneg, hb0_eq, hb0_pos, hb1_pos, hQ_eq⟩

/-- Appendix A derivation of Proposition 2.1 (`.tex:446, 478-479`): any polynomial expanding as
$\sum_{i=0}^{\lfloor n/2 \rfloor} b_i \, Q_{n - 2i}(T)$ automatically satisfies the affine
involution symmetry $Q(-T - 4) = (-1)^n Q(T)$. -/
theorem qrr_symm_of_sum_chebyshevSecondShift {n : ℕ} {Q : ℚ[X]} {b : ℕ → ℚ}
    (hQ : Q = ∑ i ∈ Finset.range (n / 2 + 1),
      Polynomial.C (b i) * chebyshevSecondShift ℚ (n - 2 * i)) :
    Q.comp (-Polynomial.X - 4) = (-1 : ℚ) ^ n • Q := by
  rw [hQ, sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hi2 : 2 * i ≤ n := by omega
  rw [mul_comp, C_comp, chebyshevSecondShift_comp_neg_X_sub_four]
  have hpow : (-1 : ℚ) ^ (n - 2 * i) = (-1 : ℚ) ^ n := by
    have hn_split : n = (n - 2 * i) + 2 * i := by omega
    conv_rhs => rw [hn_split, pow_add, pow_mul]
    norm_num
  rw [hpow, mul_smul_comm]

/-- Coefficient positivity refinement of Jiang's theorem (`.tex:1150-1163`): every coefficient of
$Q_{RR, X}$ and of $P_{RR, X}$ in degrees $0 \le j \le n$ is strictly positive. -/
theorem qrr_and_hrr_coeff_pos
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hlam_pos : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ),
      0 < nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed))
    (hconv : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (i j : ℕ),
      i + j ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
         DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - i - j)) =
        (((hyperkahlerHalfDim E - i - j).factorial : ℝ) ^ 2 /
          ((2 * (hyperkahlerHalfDim E - i - j)).factorial : ℝ)) *
          deRhamAlgebraTopIntegral E X
            (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
             DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
             (DirectSum.of _ 2 (symplecticRealSumClass σ hσ.isClosed)) ^
               (2 * (hyperkahlerHalfDim E - i - j))))
    (hfuj : ∀ i j : ℕ, i + j ≤ hyperkahlerHalfDim E →
      ∃ D : ℚ, ∀ α : deRhamCohomology 𝓘(ℝ, E) X 2,
        deRhamAlgebraTopIntegral E X
          (DirectSum.of _ (4 * i) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven i) *
           DirectSum.of _ (4 * j) (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven j) *
           (DirectSum.of _ 2 α) ^ (2 * (hyperkahlerHalfDim E - i - j))) =
          (D : ℝ) * (nieperWisskirchenQuotient E X c₂ α) ^ (hyperkahlerHalfDim E - i - j))
    (hnonneg : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (k : ℕ),
      k ≤ hyperkahlerHalfDim E / 2 →
      0 ≤ deRhamAlgebraTopIntegral E X
        ((DirectSum.of _ (4 * k)
          (jiangTpClass E X (hyperkahlerHalfDim E)
            (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
            (nieperWisskirchenQuotient E X c₂ (symplecticRealSumClass σ hσ.isClosed)) k)) ^ 2 *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - 2 * k)))
    (hexp : ∀ (σ : HolomorphicTwoForm E X) (hσ : IsHolomorphicSymplectic σ) (m : ℕ),
      m ≤ hyperkahlerHalfDim E →
      deRhamAlgebraTopIntegral E X
        (DirectSum.of _ (4 * m) (toddEvenOfCh E X (hyperkahlerHalfDim E) chEven m) *
         (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
           (hyperkahlerHalfDim E - m)) =
        ∑ i ∈ Finset.range (m / 2 + 1),
          (((hyperkahlerHalfDim E - m).factorial : ℝ) ^ 2 /
            ((nieperWisskirchenQuotient E X c₂
              (symplecticRealSumClass σ hσ.isClosed)) ^ (m - 2 * i) *
              ((hyperkahlerHalfDim E - 2 * i).factorial : ℝ) ^ 2)) *
            ((Nat.choose (2 * hyperkahlerHalfDim E - 2 * i - m + 1) (m - 2 * i) : ℕ) : ℝ) *
            deRhamAlgebraTopIntegral E X
              ((DirectSum.of _ (4 * i)
                (jiangTpClass E X (hyperkahlerHalfDim E)
                  (toddHalfEvenOfCh E X (hyperkahlerHalfDim E) chEven) σ hσ.isClosed
                  (nieperWisskirchenQuotient E X c₂
                    (symplecticRealSumClass σ hσ.isClosed)) i)) ^ 2 *
               (DirectSum.of _ 4 (symplecticWedgeConjClass σ hσ.isClosed)) ^
                 (hyperkahlerHalfDim E - 2 * i)))
    {j : ℕ} (hj : j ≤ hyperkahlerHalfDim E) :
    0 < Q_RR.coeff j ∧ 0 < P_RR.coeff j := by
  set n := hyperkahlerHalfDim E
  obtain ⟨b, hb_nonneg, -, hb0_pos, -, hQ_eq⟩ :=
    propA1_qrr_eq_sum_chebyshevSecondShift_nonneg hc hlam_pos hconv hfuj hnonneg hexp
  have hQ_pos : 0 < Q_RR.coeff j := by
    rw [hQ_eq, finsetSum_coeff, Finset.sum_range_succ']
    refine add_pos_of_nonneg_of_pos ?_ ?_
    · refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [coeff_C_mul]
      refine mul_nonneg (hb_nonneg (i + 1) (by omega)) ?_
      rw [coeff_chebyshevSecondShift]
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    · simp only [Nat.mul_zero, Nat.sub_zero, coeff_C_mul]
      exact mul_pos hb0_pos (coeff_chebyshevSecondShift_pos hj)
  refine ⟨hQ_pos, ?_⟩
  have hQ_coeff : Q_RR.coeff j = P_RR.coeff j * mX ^ j := by
    rw [hc.qRR_eq_comp]
    conv_lhs =>
      rw [as_sum_range_C_mul_X_pow' P_RR (Nat.lt_succ_of_le hc.isHyperkahlerHRR.1), sum_comp]
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow]
      simp
    · intro k _ hkj
      simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hmem
  have hm_pow_pos : 0 < mX ^ j := pow_pos hc.mX_pos j
  rw [hQ_coeff] at hQ_pos
  exact pos_of_mul_pos_left hQ_pos hm_pow_pos.le

end PropositionA1

end Papers.arxiv_2506_04177
