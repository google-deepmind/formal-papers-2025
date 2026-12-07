module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible


/-!
# Perron–Frobenius Convergence for Primitive Nonnegative Matrices

This module proves the Perron–Frobenius quasi-stationary power convergence theorem for primitive
nonnegative real matrices on nonempty finite index types, used in Section 3 of Couronné, Gallo,
and Rolla (`arXiv:2510.03922`, lines 728–740) to establish the existence of the Yaglom limit
$\lambda$ and the conditional ratio $r_{p, q} = \lim_i r_i$.

## Main declarations

- `Papers.arxiv_2510_03922.exists_pos_left_right_eigenvector`: positive right and left
  Perron–Frobenius eigenvectors for an irreducible nonnegative matrix with equal eigenvalue $r > 0$.
- `Papers.arxiv_2510_03922.tendsto_primitive_pow_div_rpow`: exponential convergence
  $(A^t)_{ij} / r^t \to \frac{v_i u_j}{u \cdot v}$ for primitive nonnegative matrices.
- `Papers.arxiv_2510_03922.tendsto_primitive_row_ratio`: quasi-stationary row-ratio limit
  $\frac{\sum_{y \in T} (A^t)_{x_0 y}}{\sum_{y \in S} (A^t)_{x_0 y}} \to
  \frac{\sum_{y \in T} u_y}{\sum_{y \in S} u_y}$.

## Source correspondence

- `multirange251208.tex`, Section 3 (lines 727–740,
  quasi-stationary Yaglom limit for finite primitive/irreducible Markov chains).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped Finset Matrix

namespace Papers.arxiv_2510_03922

section PrimitiveConvergence

/-- Positive right and left Perron–Frobenius eigenvectors for an irreducible nonnegative matrix $A$
with common eigenvalue $r > 0$ and normalized left eigenvector $\sum_i u_i = 1$. -/
theorem exists_pos_left_right_eigenvector {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    ∃ (r : ℝ) (u v : n → ℝ), 0 < r ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      (A *ᵥ v = r • v) ∧ (u ᵥ* A = r • u) ∧ (∑ i, u i = 1) := by
  classical
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hA.exists_mulVec_eq_smul
  obtain ⟨s, hs_pos, u₀, hu₀_pos, hAu₀⟩ := hA.transpose.exists_mulVec_eq_smul
  rw [Matrix.mulVec_transpose] at hAu₀
  have hpair := Matrix.dotProduct_mulVec u₀ A v
  rw [hAu₀, hAv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hpair
  have huv_pos : 0 < u₀ ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu₀_pos i) (hv_pos i)) Finset.univ_nonempty
  have hsr : s = r := mul_right_cancel₀ huv_pos.ne' hpair.symm
  let U : ℝ := ∑ i, u₀ i
  have hU_pos : 0 < U := Finset.sum_pos (fun i _ ↦ hu₀_pos i) Finset.univ_nonempty
  let u : n → ℝ := fun i ↦ u₀ i / U
  refine ⟨r, u, v, hr_pos, fun i ↦ div_pos (hu₀_pos i) hU_pos, hv_pos, hAv, ?_, ?_⟩
  · ext i
    have hi := congrFun hAu₀ i
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
    change ∑ j, u j * A j i = r * u i
    simp only [u, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hi, hsr, mul_div_assoc]
  · simp only [u, ← Finset.sum_div]
    exact div_self hU_pos.ne'

private theorem tendsto_primitive_pow_div_rpow_aux {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {r : ℝ} (hr_pos : 0 < r) {u v : n → ℝ} (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) (huA : u ᵥ* A = r • u) :
    let normConst := u ⬝ᵥ v
    ∀ i j : n,
      Tendsto (fun t : ℕ ↦ (A ^ t) i j / r ^ t) atTop (𝓝 (v i * u j / normConst)) := by
  intro normConst
  have hnorm_pos : 0 < normConst :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu_pos i) (hv_pos i)) Finset.univ_nonempty
  let P : Matrix n n ℝ := fun i j ↦ A i j * v j / (r * v i)
  have hP_nonneg : ∀ i j, 0 ≤ P i j := fun i j ↦
    div_nonneg (mul_nonneg (hA.nonneg i j) (hv_pos j).le) (mul_pos hr_pos (hv_pos i)).le
  have hP_row : ∀ i, ∑ j : n, P i j = 1 := fun i ↦ by
    have hi := congrFun hAv i
    change ∑ j : n, A i j * v j = r * v i at hi
    simp only [P, ← Finset.sum_div, hi]
    exact div_self (mul_pos hr_pos (hv_pos i)).ne'
  have hP_pow : ∀ (t : ℕ) (i j : n), (P ^ t) i j = (A ^ t) i j * v j / (r ^ t * v i) := by
    intro t
    induction t with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs with h
      · subst h
        have hv0 : v i ≠ 0 := (hv_pos i).ne'
        field_simp [hv0]
      · simp
    | succ t ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ k : n, (P ^ t) i k * P k j
          = ∑ k : n, ((A ^ t) i k * v k / (r ^ t * v i)) * (A k j * v j / (r * v k)) := by
              refine Finset.sum_congr rfl fun k _ ↦ by rw [ih i k]
        _ = ∑ k : n, ((A ^ t) i k * A k j * v j / (r ^ (t + 1) * v i)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hvk : v k ≠ 0 := (hv_pos k).ne'
              have hvi : v i ≠ 0 := (hv_pos i).ne'
              have hr0 : r ≠ 0 := hr_pos.ne'
              have hrt0 : r ^ t ≠ 0 := pow_ne_zero t hr0
              field_simp [hvk, hvi, hr0, hrt0]
              ring
        _ = (∑ k : n, (A ^ t) i k * A k j) * v j / (r ^ (t + 1) * v i) := by
              rw [← Finset.sum_div, ← Finset.sum_mul]
  let π : n → ℝ := fun j ↦ u j * v j / normConst
  have hπ_pos : ∀ j, 0 < π j := fun j ↦ div_pos (mul_pos (hu_pos j) (hv_pos j)) hnorm_pos
  have hπ_sum : ∑ j : n, π j = 1 := by
    simp only [π, ← Finset.sum_div]
    exact div_self hnorm_pos.ne'
  have hπ_inv : π ᵥ* P = π := by
    ext j
    have hj := congrFun huA j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hj ⊢
    calc ∑ i : n, (u i * v i / normConst) * (A i j * v j / (r * v i))
        = ∑ i : n, (u i * A i j) * (v j / (r * normConst)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hvi : v i ≠ 0 := (hv_pos i).ne'
            have hr0 : r ≠ 0 := hr_pos.ne'
            have hn0 : normConst ≠ 0 := hnorm_pos.ne'
            field_simp [hvi, hr0, hn0]
      _ = (∑ i : n, u i * A i j) * (v j / (r * normConst)) := (Finset.sum_mul _ _ _).symm
      _ = (r * u j) * (v j / (r * normConst)) := by rw [hj]
      _ = u j * v j / normConst := by
            have hr0 : r ≠ 0 := hr_pos.ne'
            field_simp [hr0]
  have hπ_pow : ∀ (t : ℕ), π ᵥ* (P ^ t) = π := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ_inv]
  have hP_pow_row : ∀ (t : ℕ) (i : n), ∑ j : n, (P ^ t) i j = 1 := by
    intro t
    induction t with
    | zero =>
      intro i
      simp [Matrix.one_apply]
    | succ t ih =>
      intro i
      rw [pow_succ']
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ k : n, ∑ j : n, P i k * (P ^ t) k j
          = ∑ k : n, P i k * ∑ j : n, (P ^ t) k j := by
              refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ k : n, P i k * 1 := by
              refine Finset.sum_congr rfl fun k _ ↦ by rw [ih k]
        _ = 1 := by simp [hP_row i]
  obtain ⟨N, hN_pos, hAN⟩ := hA.exists_pos_pow
  have hPN_pos : ∀ i j : n, 0 < (P ^ N) i j := fun i j ↦ by
    rw [hP_pow N i j]
    exact div_pos (mul_pos (hAN i j) (hv_pos j)) (mul_pos (pow_pos hr_pos N) (hv_pos i))
  let S : Finset (n × n) := Finset.univ
  have hS_ne : S.Nonempty := Finset.univ_nonempty
  obtain ⟨⟨i₀, j₀⟩, _, hmin_δ⟩ := S.exists_min_image (fun p : n × n ↦ (P ^ N) p.1 p.2) hS_ne
  let δ : ℝ := (P ^ N) i₀ j₀
  have hδ_pos : 0 < δ := hPN_pos i₀ j₀
  have hPN_ge : ∀ i j : n, δ ≤ (P ^ N) i j := fun i j ↦ hmin_δ (i, j) (Finset.mem_univ _)
  let cardN : ℝ := (Fintype.card n : ℝ)
  have hcardN_pos : 0 < cardN := Nat.cast_pos.mpr Fintype.card_pos
  have hcδ_le1 : cardN * δ ≤ 1 := by
    obtain ⟨i₁⟩ := ‹Nonempty n›
    calc cardN * δ = ∑ _j : n, δ := by simp [cardN]
      _ ≤ ∑ j : n, (P ^ N) i₁ j := Finset.sum_le_sum fun j _ ↦ hPN_ge i₁ j
      _ = 1 := hP_pow_row N i₁
  let θ : ℝ := 1 - cardN * δ
  have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr hcδ_le1
  have hθ_lt1 : θ < 1 := by
    have : 0 < cardN * δ := mul_pos hcardN_pos hδ_pos
    dsimp [θ]
    linarith
  let osc : (n → ℝ) → ℝ := fun w ↦
    (Finset.univ.sup' Finset.univ_nonempty w) - (Finset.univ.inf' Finset.univ_nonempty w)
  have hosc_P : ∀ w, osc (P *ᵥ w) ≤ osc w := by
    intro w
    dsimp [osc]
    obtain ⟨i₁, _, hi₁⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (P *ᵥ w)
    obtain ⟨i₂, _, hi₂⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty (P *ᵥ w)
    rw [hi₁, hi₂]
    have hsup_le : (P *ᵥ w) i₁ ≤ Finset.univ.sup' Finset.univ_nonempty w := by
      calc ∑ k : n, P i₁ k * w k
          ≤ ∑ k : n, P i₁ k * Finset.univ.sup' Finset.univ_nonempty w :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' w (Finset.mem_univ k)) (hP_nonneg i₁ k)
        _ = (∑ k : n, P i₁ k) * Finset.univ.sup' Finset.univ_nonempty w :=
              (Finset.sum_mul _ _ _).symm
        _ = Finset.univ.sup' Finset.univ_nonempty w := by rw [hP_row i₁, one_mul]
    have hinf_ge : Finset.univ.inf' Finset.univ_nonempty w ≤ (P *ᵥ w) i₂ := by
      calc Finset.univ.inf' Finset.univ_nonempty w
          = (∑ k : n, P i₂ k) * Finset.univ.inf' Finset.univ_nonempty w := by
              rw [hP_row i₂, one_mul]
        _ = ∑ k : n, P i₂ k * Finset.univ.inf' Finset.univ_nonempty w := Finset.sum_mul _ _ _
        _ ≤ ∑ k : n, P i₂ k * w k :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (Finset.inf'_le w (Finset.mem_univ k)) (hP_nonneg i₂ k)
    linarith
  have hosc_PN : ∀ w, osc ((P ^ N) *ᵥ w) ≤ θ * osc w := by
    intro w
    dsimp [osc]
    obtain ⟨i₁, _, hi₁⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty ((P ^ N) *ᵥ w)
    obtain ⟨i₂, _, hi₂⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty ((P ^ N) *ᵥ w)
    rw [hi₁, hi₂]
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty w
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
    have hm_le : ∀ k, m ≤ w k := fun k ↦ Finset.inf'_le w (Finset.mem_univ k)
    have hM_ge : ∀ k, w k ≤ M := fun k ↦ Finset.le_sup' w (Finset.mem_univ k)
    have hupper : ((P ^ N) *ᵥ w) i₁ ≤ M - δ * ∑ k : n, (M - w k) := by
      have hdiff_sum : M - ((P ^ N) *ᵥ w) i₁ = ∑ k : n, (P ^ N) i₁ k * (M - w k) := by
        calc M - ∑ k : n, (P ^ N) i₁ k * w k
            = (∑ k : n, (P ^ N) i₁ k) * M - ∑ k : n, (P ^ N) i₁ k * w k := by
                rw [hP_pow_row N i₁, one_mul]
          _ = ∑ k : n, (P ^ N) i₁ k * M - ∑ k : n, (P ^ N) i₁ k * w k := by
                rw [Finset.sum_mul]
          _ = ∑ k : n, (P ^ N) i₁ k * (M - w k) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hge_δ : δ * ∑ k : n, (M - w k) ≤ ∑ k : n, (P ^ N) i₁ k * (M - w k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hPN_ge i₁ k) (sub_nonneg.mpr (hM_ge k))
      linarith
    have hlower : m + δ * ∑ k : n, (w k - m) ≤ ((P ^ N) *ᵥ w) i₂ := by
      have hdiff_sum : ((P ^ N) *ᵥ w) i₂ - m = ∑ k : n, (P ^ N) i₂ k * (w k - m) := by
        calc (∑ k : n, (P ^ N) i₂ k * w k) - m
            = (∑ k : n, (P ^ N) i₂ k * w k) - (∑ k : n, (P ^ N) i₂ k) * m := by
                rw [hP_pow_row N i₂, one_mul]
          _ = (∑ k : n, (P ^ N) i₂ k * w k) - ∑ k : n, (P ^ N) i₂ k * m := by
                rw [Finset.sum_mul]
          _ = ∑ k : n, (P ^ N) i₂ k * (w k - m) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hge_δ : δ * ∑ k : n, (w k - m) ≤ ∑ k : n, (P ^ N) i₂ k * (w k - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hPN_ge i₂ k) (sub_nonneg.mpr (hm_le k))
      linarith
    have hsum_eq : (∑ k : n, (M - w k)) + ∑ k : n, (w k - m) = cardN * (M - m) := by
      rw [← Finset.sum_add_distrib]
      simp only [sub_add_sub_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardN]
    calc ((P ^ N) *ᵥ w) i₁ - ((P ^ N) *ᵥ w) i₂
        ≤ (M - δ * ∑ k : n, (M - w k)) - (m + δ * ∑ k : n, (w k - m)) := by linarith
      _ = (M - m) - δ * ((∑ k : n, (M - w k)) + ∑ k : n, (w k - m)) := by ring
      _ = (M - m) - δ * (cardN * (M - m)) := by rw [hsum_eq]
      _ = θ * (M - m) := by dsimp [θ]; ring
  have hosc_pow_small : ∀ (s : ℕ) (w : n → ℝ), osc ((P ^ s) *ᵥ w) ≤ osc w := by
    intro s
    induction s with
    | zero => intro w; simp
    | succ s ihs =>
      intro w
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hosc_P _).trans (ihs w)
  have hosc_pow_le : ∀ (t : ℕ) (w : n → ℝ), osc ((P ^ t) *ᵥ w) ≤ θ ^ (t / N) * osc w := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro w
      by_cases htN : t < N
      · have hdiv0 : t / N = 0 := Nat.div_eq_of_lt htN
        rw [hdiv0, pow_zero, one_mul]
        exact hosc_pow_small t w
      · push Not at htN
        have hstep := ih (t - N) (Nat.sub_lt_self hN_pos htN) w
        have hpow_eq : P ^ t = P ^ N * P ^ (t - N) := by
          rw [← pow_add, Nat.add_sub_of_le htN]
        have hdiv : t / N = (t - N) / N + 1 := by
          have h1 : t = (t - N) + N := (Nat.sub_add_cancel htN).symm
          conv_lhs => rw [h1, Nat.add_div_right _ hN_pos]
        rw [hpow_eq, ← Matrix.mulVec_mulVec, hdiv, pow_succ]
        calc osc (P ^ N *ᵥ (P ^ (t - N) *ᵥ w))
            ≤ θ * osc (P ^ (t - N) *ᵥ w) := hosc_PN _
          _ ≤ θ * (θ ^ ((t - N) / N) * osc w) := mul_le_mul_of_nonneg_left hstep hθ_nonneg
          _ = θ ^ ((t - N) / N) * θ * osc w := by ring
  have hpi_osc_bound : ∀ (t : ℕ) (w : n → ℝ) (i : n),
      |((P ^ t) *ᵥ w) i - (π ⬝ᵥ w)| ≤ θ ^ (t / N) * osc w := by
    intro t w i
    have h_inv : π ⬝ᵥ ((P ^ t) *ᵥ w) = π ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, hπ_pow t]
    have hsum1 : ∑ a : n, π a * (((P ^ t) *ᵥ w) i - ((P ^ t) *ᵥ w) a) =
        ((P ^ t) *ᵥ w) i - π ⬝ᵥ w := by
      calc ∑ a : n, π a * (((P ^ t) *ᵥ w) i - ((P ^ t) *ᵥ w) a)
          = ∑ a : n, (π a * ((P ^ t) *ᵥ w) i - π a * ((P ^ t) *ᵥ w) a) := by
              refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (∑ a : n, π a) * ((P ^ t) *ᵥ w) i - ∑ a : n, π a * ((P ^ t) *ᵥ w) a := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = ((P ^ t) *ᵥ w) i - π ⬝ᵥ ((P ^ t) *ᵥ w) := by rw [hπ_sum, one_mul]; rfl
        _ = ((P ^ t) *ᵥ w) i - π ⬝ᵥ w := by rw [h_inv]
    rw [← hsum1]
    have hdiff_le : ∀ a : n, |((P ^ t) *ᵥ w) i - ((P ^ t) *ᵥ w) a| ≤ osc ((P ^ t) *ᵥ w) := by
      intro a
      have hi1 := Finset.inf'_le ((P ^ t) *ᵥ w) (Finset.mem_univ i)
      have hi2 := Finset.le_sup' ((P ^ t) *ᵥ w) (Finset.mem_univ i)
      have ha1 := Finset.inf'_le ((P ^ t) *ᵥ w) (Finset.mem_univ a)
      have ha2 := Finset.le_sup' ((P ^ t) *ᵥ w) (Finset.mem_univ a)
      dsimp [osc]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    calc |∑ a : n, π a * (((P ^ t) *ᵥ w) i - ((P ^ t) *ᵥ w) a)|
        ≤ ∑ a : n, |π a * (((P ^ t) *ᵥ w) i - ((P ^ t) *ᵥ w) a)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : n, π a * |((P ^ t) *ᵥ w) i - ((P ^ t) *ᵥ w) a| := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [abs_mul, abs_of_pos (hπ_pos a)]
      _ ≤ ∑ a : n, π a * osc ((P ^ t) *ᵥ w) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hdiff_le a) (hπ_pos a).le
      _ = (∑ a : n, π a) * osc ((P ^ t) *ᵥ w) := (Finset.sum_mul _ _ _).symm
      _ = osc ((P ^ t) *ᵥ w) := by rw [hπ_sum, one_mul]
      _ ≤ θ ^ (t / N) * osc w := hosc_pow_le t w
  intro i j
  let ej : n → ℝ := fun a ↦ if a = j then (1 : ℝ) else 0
  have heq_P : ∀ t : ℕ, (P ^ t) i j = ((P ^ t) *ᵥ ej) i := fun t ↦ by
    simp only [Matrix.mulVec, dotProduct, ej, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have heq_pi : π ⬝ᵥ ej = π j := by
    simp only [dotProduct, ej, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hθ_pow0 : Tendsto (fun t : ℕ ↦ θ ^ (t / N) * osc ej) atTop (𝓝 0) := by
    have hdiv_top : Tendsto (fun t : ℕ ↦ t / N) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b * N, fun t ht ↦ ?_⟩
      exact (Nat.le_div_iff_mul_le hN_pos).mpr ht
    have hpow : Tendsto (fun t : ℕ ↦ θ ^ (t / N)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hθ_lt1).comp hdiv_top
    simpa using hpow.mul_const (osc ej)
  have hP_tendsto : Tendsto (fun t : ℕ ↦ (P ^ t) i j) atTop (𝓝 (π j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hθ_pow0
    rw [heq_P t, ← heq_pi]
    exact hpi_osc_bound t ej i
  have hscale : (fun t : ℕ ↦ (A ^ t) i j / r ^ t) = fun t ↦ (P ^ t) i j * (v i / v j) := by
    ext t
    rw [hP_pow t i j]
    have hvi : v i ≠ 0 := (hv_pos i).ne'
    have hvj : v j ≠ 0 := (hv_pos j).ne'
    have hrt : r ^ t ≠ 0 := (pow_pos hr_pos t).ne'
    field_simp [hvi, hvj, hrt]
  have hlim_eq : π j * (v i / v j) = v i * u j / normConst := by
    have hvj : v j ≠ 0 := (hv_pos j).ne'
    dsimp [π]
    field_simp [hvj]
  rw [hscale, ← hlim_eq]
  exact hP_tendsto.mul_const (v i / v j)

/-- For any primitive nonnegative matrix $A$ on a finite nonempty state space with Perron root
$r > 0$ and positive right and left eigenvectors $v, u$,
$$(A^t)_{ij} / r^t \to \frac{v_i u_j}{u \cdot v} \quad \text{as } t \to \infty.$$ -/
theorem tendsto_primitive_pow_div_rpow {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsPrimitive) {r : ℝ} (hr_pos : 0 < r) {u v : n → ℝ}
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) (huA : u ᵥ* A = r • u) (i j : n) :
    Tendsto (fun t : ℕ ↦ (A ^ t) i j / r ^ t) atTop (𝓝 (v i * u j / (u ⬝ᵥ v))) :=
  tendsto_primitive_pow_div_rpow_aux hA hr_pos hu_pos hv_pos hAv huA i j

/-- Quasi-stationary row ratio convergence for a primitive nonnegative matrix $A$:
if $\sum_z u_z = 1$ with $u \cdot A = r u$ and $S \subseteq n$, then for any initial state
$x_0$ and target subset $T \subseteq n$,
$$\frac{\sum_{y \in T} (A^t)_{x_0 y}}{\sum_{y \in S} (A^t)_{x_0 y}} \to
  \frac{\sum_{y \in T} u_y}{\sum_{y \in S} u_y} \quad \text{as } t \to \infty$$
whenever $S$ is nonempty. -/
theorem tendsto_primitive_row_ratio {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsPrimitive) {r : ℝ} (hr_pos : 0 < r) {u v : n → ℝ}
    (hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) (huA : u ᵥ* A = r • u)
    (x₀ : n) (T S : Finset n) (hS : S.Nonempty) :
    Tendsto (fun t : ℕ ↦ (∑ y ∈ T, (A ^ t) x₀ y) / (∑ y ∈ S, (A ^ t) x₀ y)) atTop
      (𝓝 ((∑ y ∈ T, u y) / (∑ y ∈ S, u y))) := by
  have hnorm_pos : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu_pos i) (hv_pos i)) Finset.univ_nonempty
  have hsum_tendsto : ∀ F : Finset n,
      Tendsto (fun t : ℕ ↦ ∑ y ∈ F, (A ^ t) x₀ y / r ^ t) atTop
        (𝓝 (∑ y ∈ F, v x₀ * u y / (u ⬝ᵥ v))) := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (tendsto_primitive_pow_div_rpow hA hr_pos hu_pos hv_pos hAv huA x₀ a).add ih
  have hnum : Tendsto (fun t : ℕ ↦ (∑ y ∈ T, (A ^ t) x₀ y) / r ^ t) atTop
      (𝓝 (∑ y ∈ T, v x₀ * u y / (u ⬝ᵥ v))) := by
    have hsum_eq : (fun t : ℕ ↦ (∑ y ∈ T, (A ^ t) x₀ y) / r ^ t) =
        fun t ↦ ∑ y ∈ T, (A ^ t) x₀ y / r ^ t := by
      ext t
      rw [Finset.sum_div]
    rw [hsum_eq]
    exact hsum_tendsto T
  have hden : Tendsto (fun t : ℕ ↦ (∑ y ∈ S, (A ^ t) x₀ y) / r ^ t) atTop
      (𝓝 (∑ y ∈ S, v x₀ * u y / (u ⬝ᵥ v))) := by
    have hsum_eq : (fun t : ℕ ↦ (∑ y ∈ S, (A ^ t) x₀ y) / r ^ t) =
        fun t ↦ ∑ y ∈ S, (A ^ t) x₀ y / r ^ t := by
      ext t
      rw [Finset.sum_div]
    rw [hsum_eq]
    exact hsum_tendsto S
  have hden_pos : 0 < ∑ y ∈ S, v x₀ * u y / (u ⬝ᵥ v) :=
    Finset.sum_pos (fun y _ ↦ div_pos (mul_pos (hv_pos x₀) (hu_pos y)) hnorm_pos) hS
  have hdiv_lim := hnum.div hden hden_pos.ne'
  have hrew : ((fun t : ℕ ↦ (∑ y ∈ T, (A ^ t) x₀ y) / r ^ t) /
      fun t : ℕ ↦ (∑ y ∈ S, (A ^ t) x₀ y) / r ^ t) =
      fun t : ℕ ↦ (∑ y ∈ T, (A ^ t) x₀ y) / (∑ y ∈ S, (A ^ t) x₀ y) := by
    ext t
    have hrt : r ^ t ≠ 0 := (pow_pos hr_pos t).ne'
    change ((∑ y ∈ T, (A ^ t) x₀ y) / r ^ t) / ((∑ y ∈ S, (A ^ t) x₀ y) / r ^ t) = _
    exact div_div_div_cancel_right₀ hrt _ _
  have hlim_eq : (∑ y ∈ T, v x₀ * u y / (u ⬝ᵥ v)) / (∑ y ∈ S, v x₀ * u y / (u ⬝ᵥ v)) =
      (∑ y ∈ T, u y) / (∑ y ∈ S, u y) := by
    have hfactor : ∀ F : Finset n,
        ∑ y ∈ F, v x₀ * u y / (u ⬝ᵥ v) = (v x₀ / (u ⬝ᵥ v)) * ∑ y ∈ F, u y := fun F ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hfactor T, hfactor S]
    have hfac_ne : v x₀ / (u ⬝ᵥ v) ≠ 0 := (div_pos (hv_pos x₀) hnorm_pos).ne'
    exact mul_div_mul_left _ _ hfac_ne
  rwa [hrew, hlim_eq] at hdiv_lim

end PrimitiveConvergence

end Papers.arxiv_2510_03922
